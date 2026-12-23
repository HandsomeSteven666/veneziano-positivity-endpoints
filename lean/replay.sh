#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$(pwd)"
export LEAN_BIN="${LEAN_BIN:-lean}"
export BUILD="$(mktemp -d)"
trap 'rm -rf "$BUILD"' EXIT
export LEAN_PATH="$BUILD:${LEAN_PATH:-}"
"$LEAN_BIN" --version
for f in Endpoints Compute; do
  "$LEAN_BIN" -o "$BUILD/$f.olean" "$f.lean"
done
# Expensive finite certificates run concurrently with the smaller analytic modules.
printf '%s\n' 4 5 6 7 8 9 10 | xargs -P3 -I '{}' bash -c 'd="$1"; nice -n 8 "$LEAN_BIN" -o "$BUILD/Cert$d.olean" "Cert$d.lean"' _ '{}' &
CERT_PID=$!
for f in Expansion Residue Basis Support Bridge Constants SourceTail Difference Appendix UniformAlgebra RecurrenceAlgebra ZetaBox ZetaFinite ZetaActual BasePos DerivativePos DeltaPos Nilpotent RecurrenceCoeff RecurrenceUniform RecurrenceSmall Eq35Bridge Connection ConnectionRec ConnStep ConnGlobal ConnectionExact; do
  "$LEAN_BIN" -o "$BUILD/$f.olean" "$f.lean"
done
wait "$CERT_PID"
for f in Audit FromSource Final Reduced OneInput MonomialProjection MonomialGlobal PowerSeriesCore PowerSeriesRoots PowerSeriesPolynomial PowerSeriesIdentity PowerSeriesDelta PowerSeriesPhysical PowerSeriesProjection BesselSeries BesselConvolution BesselDelta SinhSeries BesselODE SinhCoefficients BesselRecurrence Unconditional EndpointAttainment; do
  "$LEAN_BIN" -o "$BUILD/$f.olean" "$f.lean"
done
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' *.lean; then
  echo 'Forbidden token found; review before claiming verified endpoints.' >&2
  exit 1
fi
echo 'PASS: clean build from source and source-token audit.'
