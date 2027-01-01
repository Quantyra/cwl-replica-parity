# A parity obstruction to extending single-sector Fock weights in correlated worldline optomechanics

Daniel Fredriksen · Quantyra Inc. · [ORCID](https://orcid.org/0009-0002-9123-7435)

[Read the manuscript (PDF)](manuscript.pdf) · [Editable Typst source](manuscript.typ) · [Three-lens review and disposition](review/disposition.md) · [Verification script](verify.js) · [Lean 4.36.0 certification suite](lean/REPRODUCE.md) · [v1.0.1 audit resolution](checks/v1.0.1-resolution-20261231.md)

For a shared pulse with an exact centered Schrödinger–Newton return, the CWL joint-vacuum endpoint has zero rooted weight for odd replica counts and a strictly positive subsequential limit for even counts. The distinction concerns the extension of a specific optical probability prescription to the full quadratic model. The normalized physical detection rate remains open.

- **Version 1.0.1 (current):** [10.5281/zenodo.25857319](https://doi.org/10.5281/zenodo.25857319) · [GitHub release v1.0.1](https://github.com/Quantyra/cwl-replica-parity/releases/tag/v1.0.1). Separates the two rounded decimal approximations in Sections 3 and 5 from the exact symbolic asymptotic coefficients (`α/e` and `(T d / (4e(1-d)))²`) so every statement in `manuscript.typ` matches the 51-module, 220-theorem Lean 4.36.0 certification suite (`lean/`, `leanchecker -v` exit `0`, standard axioms only), resolving both `codex_astra` M1/M2 findings without altering any Lean proof.
- **Version 1.0.0:** [10.5281/zenodo.24332848](https://doi.org/10.5281/zenodo.24332848) (Concept DOI: [10.5281/zenodo.24332847](https://doi.org/10.5281/zenodo.24332847)) · [GitHub release v1.0.0](https://github.com/Quantyra/cwl-replica-parity/releases/tag/v1.0.0). The earlier [common-drive Comment](https://doi.org/10.5281/zenodo.24326219) concerns a different pulse and approximation.

## Reproduce the manuscript, arithmetic, and Lean 4.36.0 proofs

With Typst 0.15.1 and Node.js (verified with v26.12.1), run the following commands from this directory.

```sh
typst compile manuscript.typ manuscript.pdf
node verify.js
```

For full machine-checked replay of all 51 Lean 4.36.0 modules (`220` audited public theorems, `lean -DwarningAsError=true -M3840`, `leanchecker -v`), see [`lean/REPRODUCE.md`](lean/REPRODUCE.md).

The script checks the exact cycle counts, first derivatives of the symplectic propagator and finite Gaussian contractions at one through five replicas. The asymptotic proof is in the manuscript and formalized in `lean/`. The script has no external packages. The [2024 optical prescription](https://doi.org/10.1103/PhysRevD.109.064078) and [2022 state propagator](https://doi.org/10.1103/PhysRevD.105.084015) are the primary comparison sources.

The manuscript and accompanying materials use [CC BY 4.0](LICENSE).
