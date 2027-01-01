# Lean 4.36.0 Certification for P038 (`cwl-replica-parity`)

- **Toolchain:** `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Mathlib pin:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Compiler host:** `cpu-05-worker` (Linux x86_64, `-DwarningAsError=true -M3840`)
- **Modules compiled:** `Vacuum`, `Obstruction`, `Sharp`, `PulseBase`, `Bright`, `Pulse`, `Quadratures`, `DynamicsModes`, `Projectors`, `Motion`, `HamiltonModes`, `Hamilton`, `Adjustable`, `Blocks`, `Canonical`, `Dynamics`, `Dark`, `MomentRecurrence`, `MixedMoments`, `PolynomialMoments`, `Moments`, `DarkLimit`, `Taylor`, `EndpointBridge`, `Bridge`, `Selection`, `MixedDerivative`, `Labels`, `Limits`, `SectorFlow`, `Replica`, `Assembly`, `Variation`, `LadderVariation`, `FirstVariation`, `PolynomialJets`, `BlockJets`, `Calibration`, `DecimalErrors`, `FockIdentity`, `FourForm`, `GaussianVariation`, `Trajectories`, `JointPulse`, `PairedLabels`, `OccupiedTaylor`, `OccupiedDerivative`, `PhysicalAssembly`, `OccupiedLimits`, `ReplicaReflection`, `Series`
- **Audited public theorems:** 220 (axioms strictly in `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, `admit`, custom axioms, or `native_decide`)
- **Standalone kernel replay:** `leanchecker -v` exited `0` on every module
- **Independent cross-engine audits:**
  - `v1.0.0` (2026-12-17, preserved in `../checks/lean-cert-audits-20261217.md`): `claude_sonnet=GO`, `codex_astra=NO-GO` solely on two literal rounded-decimal manuscript equalities (`M1` in §3, `M2` in §5; zero Lean defects).
  - `v1.0.1` (2026-12-31, recorded in `../checks/v1.0.1-resolution-20261231.md`): Both manuscript equalities separated into exact symbolic asymptotic expansions (`α/e` and `(T d / (4e(1-d)))²`) plus separate `≈` decimal approximations verbatim per `codex_astra`'s resolution specification; zero changes to Lean statements; local `Adjustable.lean` and dependent `JointPulse.lean` re-verified with `lean -DwarningAsError=true -M3840` + `leanchecker -v` on `cpu-05-worker`.

## Reproduce

```sh
set -eu
cert_dir="$(pwd)"
work_dir="$(mktemp -d)"
git clone --quiet --filter=blob:none https://github.com/leanprover-community/mathlib4.git "$work_dir/mathlib4"
cd "$work_dir/mathlib4"
git checkout --quiet --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
grep -h '^import ' "$cert_dir"/*.lean | awk '{print $2}' | grep -E '^(Mathlib|Batteries|Aesop|Qq)' | sort -u | xargs lake exe cache get
out_dir="$(mktemp -d)"
export LEAN_PATH="$out_dir:$(lake env printenv LEAN_PATH)"
for mod in Vacuum Obstruction Sharp PulseBase Bright Pulse Quadratures DynamicsModes Projectors Motion HamiltonModes Hamilton Adjustable Blocks Canonical Dynamics Dark MomentRecurrence MixedMoments PolynomialMoments Moments DarkLimit Taylor EndpointBridge Bridge Selection MixedDerivative Labels Limits SectorFlow Replica Assembly Variation LadderVariation FirstVariation PolynomialJets BlockJets Calibration DecimalErrors FockIdentity FourForm GaussianVariation Trajectories JointPulse PairedLabels OccupiedTaylor OccupiedDerivative PhysicalAssembly OccupiedLimits ReplicaReflection Series; do
  rel="$(echo "$mod" | tr '.' '/')"
  mkdir -p "$(dirname "$out_dir/$rel.olean")"
  lean -DwarningAsError=true -R "$cert_dir" -o "$out_dir/$rel.olean" "$cert_dir/$rel.lean"
  leanchecker -v "$mod"
done
```
