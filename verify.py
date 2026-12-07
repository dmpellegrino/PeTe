import hashlib, os, pathlib, re, subprocess, sys, time

# The canonical proof stays intact; generated modules are disposable.
root = pathlib.Path.cwd()
cache = root / ".lake" / "bennett-modules-v1"
modules = cache / "BennettChunks"
modules.mkdir(parents=True, exist_ok=True)
source = (root / "Bennett/Exponents.lean").read_text()
lines = source.splitlines(keepends=True)
if not lines or lines[0].strip() != "import Mathlib":
    sys.exit("Unexpected original import; refusing to split.")
# These are explicit top-level namespace boundaries in the source.
# Never cut a theorem, a tactic block, or a namespace in half.
chunks = []
start = 1
for end, line in enumerate(lines, 1):
    if line.rstrip() == "end Bennett" and (end - start >= 800 or end in (7299, 7491, 7746, 8569)):
        chunks.append((start, end, "".join(lines[start:end])))
        start = end
tail = "".join(lines[start:])
if tail.strip():
    chunks.append((start, len(lines), tail))
if not chunks or any(not body.rstrip().endswith("end Bennett")
                     for _, _, body in chunks):
    sys.exit("Unexpected module boundary; refusing to split.")
assert "".join(body for _, _, body in chunks) == "".join(lines[1:])

def digest(data):
    return hashlib.sha256(data).hexdigest()

# Invalidate all cached proof objects when Lean or dependency
# versions change. Each next digest includes its predecessor.
version = subprocess.check_output(["lean", "--version"])
dep = b"".join((root / p).read_bytes()
               for p in ["lean-toolchain", "lakefile.toml",
                         "lake-manifest.json"] if (root / p).exists())
previous = digest(b"bennett-module-v1:warningAsError:threads=1\n"
                  + version + dep)
env = os.environ.copy()
env["LEAN_PATH"] = str(cache) + os.pathsep + env.get("LEAN_PATH", "")
allowed = {"propext", "Classical.choice", "Quot.sound"}
total = 0
for i, (lo, hi, body) in enumerate(chunks):
    name = f"Part{i:03d}"
    imports = "import Mathlib\n" if i == 0 else f"import BennettChunks.Part{i-1:03d}\n"
    content = imports + body
    key = digest(previous.encode() + content.encode())
    file = modules / (name + ".lean")
    obj = modules / (name + ".olean")
    stamp = modules / (name + ".sha256")
    log = modules / (name + ".log")
    print(f"::group::{name} — source lines {lo+1}–{hi}")
    if (obj.is_file() and log.is_file() and stamp.is_file()
        and stamp.read_text().strip() == key):
        output = log.read_text()
        print("Reusing previously successful Lean module.")
        print(output, end="")
    else:
        stamp.unlink(missing_ok=True)
        obj.unlink(missing_ok=True)
        file.write_text(content)
        print("Compiling with one Lean worker...", flush=True)
        t = time.monotonic()
        args = ["lean", "-j", "1", "-DwarningAsError=true",
                "--root=" + str(cache), "-o", str(obj), str(file)]
        with log.open("w") as out:
            proc = subprocess.Popen(args, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True,
                                    bufsize=1)
            for line in proc.stdout:
                print(line, end="", flush=True)
                out.write(line)
            status = proc.wait()
        output = log.read_text()
        if status or not obj.is_file():
            obj.unlink(missing_ok=True)
            sys.exit(f"{name} failed (exit {status}); original line offset {lo-1}.")
        print(f"Lean finished in {time.monotonic()-t:.1f} seconds.")
    # In addition to compilation, reject unexpected axioms in reports.
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    bad = {a.strip() for report in reports for a in report.split(",")
           if a.strip()} - allowed
    if "sorryAx" in output or bad:
        stamp.unlink(missing_ok=True)
        obj.unlink(missing_ok=True)
        sys.exit(f"{name} has unacceptable axiom reports: {sorted(bad)}")
    stamp.write_text(key + "\n")
    previous = key
    total += len(reports)
    print("::endgroup::")
if not any("Bennett.bennett_conjecture_7_5" in p.read_text() for p in modules.glob("*.log")):
    sys.exit("Missing final endpoint axiom report.")
print(f"All {len(chunks)} modules passed; {total} axiom reports audited.")
