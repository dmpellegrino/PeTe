"""Prepare tc's Slepian solution with narrower imports for this Lean snapshot."""
from pathlib import Path
import hashlib
import urllib.request

rev = '919d330fa98a790175cff0dde487f3b2602b875f'
url = ('https://raw.githubusercontent.com/prove2me/formalpedia/' + rev +
       '/envs/0df444a/Solutions/hex_0d/hex_7b/Sol_GaussianMatrix_slepian_tail_comparison.lean')
data = urllib.request.urlopen(url, timeout=120).read()
blob = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
if blob != 'c46e98a11debbf88e6fec2f7eaba16c8e1833566':
    raise ValueError('Unexpected solution blob')
imports = """import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
"""
body = data.decode().replace('import Definitions.hex_74.hex_a8.Def_GaussianMatrix_basic\n', '')
Path('Slepian.lean').write_text(imports + body + '#print axioms solution\n')
