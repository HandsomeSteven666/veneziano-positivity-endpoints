# Sharp positivity endpoints for fixed Veneziano deformations

Lean formalization of Xiuzhi Yang's 22 December 2026 manuscript
[Sharp Partial-Wave Positivity Endpoints for Two Deformations of the Veneziano Amplitude](https://github.com/HandsomeSteven666/veneziano-positivity-endpoints/tree/3cd70bbfc63421b86a287797a3e8790931434573).
Source reference: Wan, Wang, Zhou, [IR extremality and UV softness in string bootstrap](https://arxiv.org/html/2610.27084v1), equations 28, 30, 33, 35 and Appendix A.
This is a distinct project from the finite-depth conjecture counterexample.

## Unconditional kernel-verified endpoints

- `Expansion.lean`, `Residue.lean`, `Basis.lean`: the rational algorithm directly expands the genuine rising-factorial residues in the real normalized Gegenbauer basis, normalized at x=1. All coefficients are unique on the physical interval. No unverified projection identities are needed for the finite part.
- `Support.lean`: exact degree and parity support, including zero coefficients at inactive spin/level pairs.
- `Compute.lean`, `Cert4.lean` through `Cert10.lean`: direct exact rational expansion checks all 2054 active pairs using pure-kernel decision (`decide +kernel`). This is independent of the Python projection implementation and checks the same gap comparisons, positive denominators, and nonnegative deformation coefficients. The seven scalar ratios `a_D,b_D` are verified in `Bridge.lean`.
- `Endpoints.lean`, `Bridge.lean`, `Audit.lean`: all seven analytic tail cutoffs, monotonicity, exact necessary and sufficient positivity conditions for real epsilon>=0, Type I denominator domain and possible sign flip, sharpness and attainment of both endpoint families. For simultaneous dimensions, D=10 is tight.
- `Constants.lean`: the exact normalization formulas and signs follow from the explicitly stated rational zeta enclosures, not from approximate decimal arithmetic.
- `SourceTail.lean`: actual Eq.35 plus the precise positive central-difference and dimension-connection input imply the level-dependent bound via conic order, double central difference, positive normalization and coefficient uniqueness. `Difference.lean` independently proves the double-difference rising-factorial identity.
- `Appendix.lean`: source Eq.84 rational inequalities independently checked by clearing positive denominators and verifying positive polynomial numerators. `UniformAlgebra.lean` independently proves the final uniform inequality in Eq.90 from the recurrence-remainder and Cauchy–Schwarz hypotheses (85),(89).
- `FromSource.lean`: the exact 14 endpoints and common-dimension endpoints as consequences of the explicitly listed WWZ source input and zeta enclosures.

- `ZetaBox.lean`, `ZetaFinite.lean`, `ZetaActual.lean`: actual real zeta values at 2, 3, 4 are defined by their convergent series, independently bounded by rigorous telescoping inequalities and 31,000 exact integer-floor summands. No numerical approximation of pi or zeta is assumed.
- `DerivativePos.lean`, `DeltaPos.lean`: independently prove the derivative identity/positive expansion, finite polynomial Taylor identity, and central second-difference preservation.
- `Nilpotent.lean`, `BasePos.lean`: the finite-degree difference operator is nilpotent. Ordinary D=10 positivity is deduced directly from Eq.35 by a finite positive inverse, then the deformed residues and dimensions are covered using the stated connections.
- `RecurrenceAlgebra.lean`: independently verifies the cleared-polynomial inequalities from WWZ Eq80, Eq85 and Eq88.
- `Reduced.lean`: endpoints with Eq.35 and the positive connection theorem as inputs.
- `Connection.lean`, `ConnectionRec.lean`, `ConnStep.lean`, `ConnGlobal.lean`, `ConnectionExact.lean`: literal Eq.33 coefficient formula, all boundary recurrences, finite-spin expansion induction and positive dimension connection independently kernel-proved.
- `RecurrenceCoeff.lean`, `RecurrenceUniform.lean`, `RecurrenceSmall.lean`: exact WWZ Appendix A.2 recurrence bound Eq42 for every L, including low L; all prefactors and coefficient inequalities, Cauchy–Schwarz and remainder sums verified.
- `Eq35Bridge.lean`: using the precise coefficient representation of Eqs37–41, the verified recurrence bound proves the original Eq.35. It requires only that actual undeformed and first-deformed Gegenbauer coefficients agree with the positive-prefactor recurrence representation.
- `OneInput.lean`: final 14 exact endpoints and common-dimension formulas with only that source representation hypothesis.

- `MonomialProjection.lean`, `MonomialGlobal.lean`: exact all-degree monomial-to-Gegenbauer projection and expansion.
- `PowerSeriesCore.lean`, `PowerSeriesRoots.lean`, `PowerSeriesPolynomial.lean`, `PowerSeriesIdentity.lean`: formal exponential with rational coefficients, derivative of inverse powers, all integer roots and monicity of the generating polynomial, and exact equality with the rising-factorial residue. No analytic contour-integration assumptions.
- `PowerSeriesDelta.lean`, `PowerSeriesPhysical.lean`, `PowerSeriesProjection.lean`: exact central-difference series identity, real physical residue conversion, and all actual normalized partial-wave coefficients as an explicit convolution.
- `BesselSeries.lean`, `BesselConvolution.lean`, `BesselDelta.lean`: exact Bessel series and its differential equation, coefficient representation of the undeformed residue, and first-deformed residue as the WWZ central-difference convolution.
- `SinhSeries.lean`, `BesselODE.lean`, `SinhCoefficients.lean`, `BesselRecurrence.lean`: rational formal hyperbolic identities, exact differential equation for the generating series H, exact coefficient extraction, positive denominator, and the original WWZ recurrence (including all zero/boundary indices).
- `Unconditional.lean`: proves the formerly external exact representation hypothesis Eqs37–41, and hence the original Eq.35 and all 14 exact attained endpoints and common-dimension endpoint theorems. No source assumptions remain.
- `EndpointAttainment.lean`: explicit positivity, all partial-wave nonnegativity, and exact vanishing at the shared N=5, spin-zero coefficient; Type I normalization denominator is strictly positive at its endpoint.

**Result and scope.** The main declarations are `VenezianoEndpoints.endpoint_typeI`, `endpoint_typeII`, `endpoint_commonI` and `endpoint_commonII` in `Unconditional.lean`. They cover the actual D=4..10 normalized Gegenbauer partial-wave coefficients of the two specified deformations, all mass levels and all integer spins. Type I requires the original non-negative real deformation parameter and a nonzero normalization denominator, because the amplitude formula is otherwise undefined; Type II requires a non-negative real deformation parameter. For these domains the endpoints are necessary and sufficient. All inequalities are inclusive, and the endpoints are witnessed by the manuscript's N=5, spin-zero coefficients. The original Eq.35 bound is independently established using formal power series, not imported as a hypothesis. The physical derivation of the specified amplitudes from the general string S-matrix is not a claim in this formalization. No broader string-unitarity or arbitrary-amplitude theorem is asserted. The formalization has been kernel-checked; the research has not been peer reviewed.

## Reproduce from source

Install Elan and use the pinned Lean toolchain. The mathlib dependency is pinned
to commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

From this directory:

```sh
lake update
lake exe cache get
sha256sum -c SHA256SUMS.txt
lake env bash replay.sh
```

The replay uses isolated temporary compiled outputs. It may take several minutes;
the endpoint project checks all 2,054 active finite coefficient pairs using Lean's
kernel. You can also run `bash replay.sh` with the corresponding Lean binary
and mathlib libraries already present in LEAN_PATH. The final theorem statements
print only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
The formalization does not certify the entire text of the manuscript or its peer-review status.
