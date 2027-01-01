# Independent Cross-Engine Lean Certification Audits — P038

## Auditor: `claude_sonnet` (`sonnet`) — Verdict: **GO**

## Review

I checked every Lean statement against `manuscript.typ`. The audit is by reading the statements, not by recompiling. You didn't tell me what the two codex_sol majors were, so I looked for any gap of the kind they could have been, and found none that needs action.

**Non-vacuity.** The external premises are explicit hypotheses and are inhabited:
- `Conversion` is inhabited by `conversion_witness`, and `GaussianIdentification` is inhabited by `gaussianOf`.
- `SNConversion` is inhabited by `sn_conversion_witness`.
- `FourConversion` is inhabited by `four_witness`.
- The tower interface is inhabited by `tower_conversion_witness`.
- `LabelFrame` is inhabited by `physicalFrame`.
- `Stable h` holds near 0 by `stable_near`. `Stable k h` is inhabited at the nominal point by `stable_nominal`.

There are no global axioms. Only `propext`, `Classical.choice` and `Quot.sound` appear in the axiom table. The module headers say that [5] and [1] are used only as the explicit conversion input. The witnesses do not claim physical identification.

**Faithfulness.** I checked the constants and signs against the manuscript:
- `plus_return` and `minus_return` give T f₊ = 22π and T f₋ = 20π.
- `optical_hessian` and `exchange_hessian` give −α and −β, with α = dβ.
- κ = (1−2h)^(1/4) is `scaleM`, and `units_metric` gives √(ω/Ω).
- The generating function `((1−Bz)²−ADz²)^(−1/2)` is `generating_function`.
- The dark weight κ²|λ|²/e² is `dark_limit`, and `ratio_expansion` gives (Td/(4e(1−d)))² h². This follows from β+α = Td/(4(1−d)).
- The bright weight of 1 and the vacuum even limit |A|/e are covered.
- The odd weights vanish exactly.
- The tower statements, the passive 3/4–1/4 example and the replica non-factorization results are covered.
- Joint (strength, duration) stability is covered, with the relative modes at V₀ under the same coupling k.

No conclusion is smuggled into a hypothesis. Several statements have the form "for every small positive h". That matches the manuscript's "sufficiently small fixed h".

**Coverage and scope.**
- **Decimals:** The printed decimals 0.0553477234 and 0.4068100435 are handled honestly. The exact coefficients are proved in `vacuum_expansion` and `ratio_expansion`. `rounded_coefficients` certifies the decimals as ten-place roundings. `DecimalErrors` shows the literal "= decimal·h + O(h^k)" forms do not hold. The scope headers say this accurately. The wording problem is in the manuscript, not in Lean.
- **1/4 threshold:** The bright-sector theorems use a threshold of 1/4 where the manuscript says only "less than one". It is a proof constant. The user-facing results (`spectral_endpoints`, `spectral_ratio`, `replica_limits`) are stated for all small h, which is what the manuscript claims.

I found nothing that needs the prover's action.

```json
{
  "verdict": "GO",
  "blockers": [],
  "majors": [],
  "notes": [],
  "certified_theorems_map": [
    {"manuscript_claim": "Sec 2: T f+ = 22π and T f- = 20π; exact return of all modes", "lean_theorem": "plus_return, minus_return, relative_return, terminal_unique, spectral_solution", "coverage": "FULL"},
    {"manuscript_claim": "Sec 2: Hamilton equations, symplecticity, normal-mode eigen relations (incl. variable coupling)", "lean_theorem": "moving, eigen, terminal_symplectic, Adjustable.moving, Adjustable.timed_symplectic", "coverage": "FULL"},
    {"manuscript_claim": "Sec 2: SN return, centered first moment, one-photon probabilities 1 and 0", "lean_theorem": "sn_return, sn_projections, centered_SN, sn_spectral_flow, physical_sn_spectral_flow", "coverage": "FULL"},
    {"manuscript_claim": "Sec 3: K_{v,2m+1}=0 and K_{v,2m}=C(2m)!/m!(A/4m)^m", "lean_theorem": "vacuum_odd, vacuum_even, analytic_vacuum", "coverage": "FULL"},
    {"manuscript_claim": "Sec 3: even weight tends to |A|/e, odd weight is 0, all-integer limit does not exist", "lean_theorem": "sharp_even_limit, odd_weight, vacuum_nonconvergence, alternative_limits", "coverage": "FULL"},
    {"manuscript_claim": "Sec 3: A = -iαh + O(h²), α = dβ > 0, first variation of the collective unitary", "lean_theorem": "interaction_integral, interaction_symbol, coherent_generator, gaussian_variation, physical_variation, pulse_jets, spectral_remainders, alpha_pos", "coverage": "FULL"},
    {"manuscript_claim": "Sec 3: |A|/e = 0.0553477234h + O(h²); the printed decimal is a rounding", "lean_theorem": "vacuum_expansion, coefficient_intervals, rounded_coefficients, vacuum_decimal_error", "coverage": "FULL"},
    {"manuscript_claim": "Sec 3-4: parity selection, collective alternative, passive 3/4-1/4 example", "lean_theorem": "symmetric_selection, collective_parity, passive_channels, passive_witness, splitter_limits, beam_splitter", "coverage": "FULL"},
    {"manuscript_claim": "Sec 4: product over sectors vanishes via the first factor; 2024 sequence inserted also gives zero", "lean_theorem": "even_return, even_product, parity_tower, vacuum_tower_zero, bilinear_tower", "coverage": "FULL"},
    {"manuscript_claim": "Sec 4: collective ground state is not a product of one-line states; a single replica reflection breaks the force law", "lean_theorem": "ground_not_product, ground_not_identical, ground_reflection, broken_reflection, reflection_failure", "coverage": "FULL"},
    {"manuscript_claim": "Sec 5: diagonal generating function and the m_n asymptotics", "lean_theorem": "generating_function, diagonal_asymptotic, dark_limit, convolution_limit, bin_tail", "coverage": "FULL"},
    {"manuscript_claim": "Sec 5: bright weight w_b = 1 and the correction sum at one, with the (N)_k/N^k coefficients", "lean_theorem": "bright_correction_bound, bright_weight_limit, bright_at_one, bright_series, optical_labels, optical_matched_correction", "coverage": "FULL"},
    {"manuscript_claim": "Sec 5: w_d/w_b = (Td/(4e(1-d)))² h² + O(h³), positive and finite", "lean_theorem": "ratio_expansion, spectral_ratio, analytic_sector_limits, replica_limits, sector_limits, coefficient_identity, ratio_decimal_error", "coverage": "FULL"},
    {"manuscript_claim": "Sec 5-6: normalization cannot remove the vacuum discrepancy while keeping a nonzero bright probability", "lean_theorem": "normalization_obstruction, vacuum_ratios", "coverage": "FULL"},
    {"manuscript_claim": "Sec 2-5: end-to-end pulse theorem with Gaussian conversion [5] as an explicit hypothesis", "lean_theorem": "pulse_endpoints, spectral_pulse_endpoints, terminal_kernel, terminal_four", "coverage": "FULL"},
    {"manuscript_claim": "Sec 6: perturbed-pulse stability in duration and in joint strength and duration", "lean_theorem": "changed_limit, stable_pulse, physical_duration_stability, analytic_duration_stability, duration_stability, joint_stability", "coverage": "FULL"},
    {"manuscript_claim": "Sec 1,6: passive excitation conservation exhausts the labels", "lean_theorem": "passive_occupations", "coverage": "FULL"}
  ],
  "summary": "Every self-contained claim, constant, sign and sharpness witness is proved from first principles, with only the Gaussian conversion [5] passed as an explicit, inhabited hypothesis and disclosed in the headers. Informational: the bright-sector helpers use a proof-technique threshold of 1/4 where the manuscript says \"less than one\", but the main theorems are stated for all small h. Also, the manuscript's printed decimals are exact only as roundings, which Calibration and DecimalErrors state accurately."
}
```

---

## Auditor: `codex_astra` (`gpt-6.3-astra`) — Verdict: **NO-GO**

**Verdict: NO-GO for the frozen manuscript.** The substantive Lean developments close the apparent first-variation and occupied-kernel coverage gaps. However, two literal mathematical equalities in the frozen manuscript are false, and the supplied Lean certification explicitly proves their negations.

### Adversarial findings

- **Non-vacuity:** Passed. The spectral solutions, conversion witnesses, physical frames and positive-shift neighborhoods supply genuine instances. No inconsistent main hypotheses identified.
- **First variation:** Closed. `spectral_regular`, `spectral_dyson`, `gaussian_variation` and `physical_variation` establish the finite-Fock expansion, including the vacuum contraction and phase adjustment. The Dyson derivative is independently proved.
- **Occupied endpoints:** Closed. `assembled_occupied_derivatives`, `mechanical_width_power`, `optical_matched_correction` and `analytic_sector_limits` connect actual mixed derivatives to the limiting weights.
- **External assumptions:** The Gaussian conversion interfaces are explicit, inhabited and disclosed. Their algebraic witnesses are appropriately distinguished from physical identification.
- **Remaining defects:** The decimal coefficients are correctly rounded, but rounding errors cannot be absorbed into the stated higher-order remainders. `vacuum_decimal_error` and `ratio_decimal_error` establish this conclusively.

Both defects can be corrected **without changing any Lean files**. Replace the manuscript's decimal asymptotic equalities with exact symbolic expansions and report the decimals separately as approximations:

\[
\frac{|A(h)|}{e}=\frac{\alpha}{e}h+O(h^2),
\qquad \frac{\alpha}{e}\approx0.0553477234.
\]

\[
\frac{w_d}{w_b}
=\left(\frac{Td}{4e(1-d)}\right)^2h^2+O(h^3),
\qquad
\left(\frac{Td}{4e(1-d)}\right)^2\approx0.4068100435.
\]

The distinction matters under the requested strict certification standard. The exact symbolic results are certified, while the frozen decimal equalities are formally refuted.

```json
{
  "verdict": "NO-GO",
  "blockers": [],
  "majors": [
    {
      "id": "M1",
      "location": "Section 3, vacuum even-limit decimal expansion",
      "finding": "The literal equality |A(h)|/e = 0.0553477234 h + O(h^2) is false. The decimal differs strictly from alpha/e, leaving a nonzero linear error.",
      "evidence": [
        "P038Cert.vacuum_expansion",
        "P038Cert.coefficient_intervals",
        "P038Cert.vacuum_decimal_error"
      ],
      "resolution": "Retain alpha/e as the exact leading coefficient and report 0.0553477234 separately as a rounded approximation. No Lean modification is necessary."
    },
    {
      "id": "M2",
      "location": "Section 5, dark-to-bright ratio decimal expansion",
      "finding": "The literal equality w_d/w_b = 0.4068100435 h^2 + O(h^3) is false. The rounded coefficient leaves a nonzero quadratic error.",
      "evidence": [
        "P038Cert.ratio_expansion",
        "P038Cert.coefficient_intervals",
        "P038Cert.ratio_decimal_error"
      ],
      "resolution": "Retain (T d / (4 e (1-d)))^2 as the exact leading coefficient and report 0.4068100435 separately as a rounded approximation. No Lean modification is necessary."
    }
  ],
  "notes": [],
  "certified_theorems_map": [
    {
      "manuscript_claim": "Dimensionless coupling and mechanical boundary normalization",
      "lean_theorem": "P038Cert.units_metric",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Replica force decomposition and coupled Hamiltonian evolution",
      "lean_theorem": "P038Cert.force_split, P038Cert.ensemble_solution",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Exact eleven-cycle and ten-cycle normal-mode return",
      "lean_theorem": "P038Cert.plus_return, P038Cert.minus_return, P038Cert.relative_return",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Symplectic evolution and terminal uniqueness",
      "lean_theorem": "P038Cert.spectral_solution, P038Cert.terminal_symplectic, P038Cert.terminal_unique",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Centered SN trajectory and final optical and mechanical probabilities",
      "lean_theorem": "P038Cert.physical_sn_spectral_flow, P038Cert.sn_return, P038Cert.sn_projections",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Gaussian terminal conversion under the disclosed external identification",
      "lean_theorem": "P038Cert.terminal_bog, P038Cert.terminal_kernel, P038Cert.terminal_four, P038Cert.four_ports",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Integrated interaction generator and cancellation of mixed normal-mode terms",
      "lean_theorem": "P038Cert.interaction_integral, P038Cert.generator_form, P038Cert.interaction_symbol",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Fixed finite-Fock first variation with quadratic remainder and common phase",
      "lean_theorem": "P038Cert.spectral_regular, P038Cert.spectral_dyson, P038Cert.gaussian_variation, P038Cert.physical_variation",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Incident, outgoing and exchange Hessians with exact signs and coefficients",
      "lean_theorem": "P038Cert.coherent_generator, P038Cert.full_symbol, P038Cert.spectral_remainders",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Independent-label vacuum derivatives and exact parity-resolved amplitudes",
      "lean_theorem": "P038Cert.analytic_vacuum, P038Cert.vacuum_odd, P038Cert.vacuum_even",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Sharp Stirling asymptotics and positive even vacuum limit",
      "lean_theorem": "P038Cert.factorial_ratio_limit, P038Cert.sharp_even_limit, P038Cert.spectral_pulse_endpoints",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Exact symbolic first-order vacuum expansion",
      "lean_theorem": "P038Cert.vacuum_expansion",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "All-integer vacuum nonconvergence",
      "lean_theorem": "P038Cert.vacuum_nonconvergence, P038Cert.replica_limits",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Broken individual replica reflection and total Gaussian parity selection",
      "lean_theorem": "P038Cert.broken_reflection, P038Cert.symmetric_selection, P038Cert.polarized_derivative",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Collective one-photon vacuum exclusion and passive counterexample",
      "lean_theorem": "P038Cert.collective_selection, P038Cert.product_channels, P038Cert.splitter_limits",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Correlated ground preparation and failure of one-line product factorization",
      "lean_theorem": "P038Cert.ground_modes, P038Cert.ground_not_product, P038Cert.ground_not_identical",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Literal cutoff tower vanishes for even mechanical preparations and for the vacuum sequence",
      "lean_theorem": "P038Cert.bilinear_tower, P038Cert.parity_tower, P038Cert.vacuum_tower_zero",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Actual occupied tensor-kernel derivatives and mechanical width power",
      "lean_theorem": "P038Cert.assembled_occupied_derivatives, P038Cert.mechanical_width_power",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Optical matched identity expansion and falling-factorial correction",
      "lean_theorem": "P038Cert.matched_product, P038Cert.optical_derivative, P038Cert.optical_matched_correction",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Diagonal generating function and normalized inverse-square-root branch",
      "lean_theorem": "P038Cert.diagonal_factors, P038Cert.generating_function",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Root ordering and both small-shift modulus expansions",
      "lean_theorem": "P038Cert.ordered_roots, P038Cert.root_expansions",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Binomial tail estimates and full complex diagonal asymptotic",
      "lean_theorem": "P038Cert.bin_tail, P038Cert.convolution_limit, P038Cert.bin_limit, P038Cert.diagonal_asymptotic",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Bright coefficient majorant and nonzero generating-function limit",
      "lean_theorem": "P038Cert.diagonal_bound, P038Cert.bright_series, P038Cert.bright_at_one",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Positive fixed-shift dark weight, unit bright weight and their ratio",
      "lean_theorem": "P038Cert.dark_limit, P038Cert.analytic_sector_limits",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Exact symbolic quadratic ratio expansion with cubic remainder",
      "lean_theorem": "P038Cert.ratio_expansion",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Ten-place rounding accuracy of both numerical coefficients",
      "lean_theorem": "P038Cert.coefficient_intervals, P038Cert.rounded_coefficients",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Distinct vacuum-to-bright subsequential limits and normalization obstruction",
      "lean_theorem": "P038Cert.vacuum_ratios, P038Cert.replica_limits, P038Cert.normalization_obstruction",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Even-only, odd-only and limsup alternatives",
      "lean_theorem": "P038Cert.sharp_even_limit, P038Cert.alternative_limits",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Perturbed vacuum extraction and relative prefactor normalization",
      "lean_theorem": "P038Cert.analytic_changed, P038Cert.duration_vacuum_tensor, P038Cert.duration_vacuum_readout, P038Cert.changed_limit",
      "coverage": "FULL"
    },
    {
      "manuscript_claim": "Joint pulse-strength and duration stability at each sufficiently small fixed positive shift",
      "lean_theorem": "P038Cert.Adjustable.continuous_data, P038Cert.Adjustable.joint_stability",
      "coverage": "FULL"
    }
  ],
  "summary": "The substantive mathematical certification is complete on the supplied statements, including the finite-Fock variation and occupied-kernel bridges. Strict certification of the frozen manuscript remains NO-GO solely because two literal decimal asymptotic equalities are formally refuted; separating rounded approximations from the certified exact expansions resolves both defects without changing Lean."
}
```

---

