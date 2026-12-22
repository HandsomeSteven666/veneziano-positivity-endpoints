# Sharp partial-wave positivity endpoints for two Veneziano deformations

**Xiuzhi Yang — 22 December 2026**

This note determines sharp, attained endpoints for the two prescribed deformation
families of Wan, Wang and Zhou, arXiv:2610.27084v1, for every integer dimension
4 through 10. The scalar at mass level five is decisive in every case.

- `manuscript.pdf`: English manuscript.
- `manuscript.tex`: complete LaTeX source.
- `verify_endpoints.py`: standalone Python 3 exact-rational certificate.
- `finite_ratios.csv`: all 2054 active lower-level ratios.
- `verification.txt`: reproduced certificate output.

Run `python verify_endpoints.py` (standard library only). It checks the finite
ratios, analytic tail comparisons and normalization constant bounds. The
argument relies on Eq. (35) of the original preprint; the proof of that input
is not independently re-established here. The result does not settle other
amplitude families or general S-matrix uniqueness.

ChatGPT was used to assist with derivation, computational verification, and
manuscript preparation. This manuscript has not been formally verified or peer reviewed.
