import Obstruction
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Scope - P038 — Sharp even-sector asymptotics

Section 3. Derivation of the sharp even limit from Mathlib's Stirling
equivalence, with fixed complex coefficients.
-/

-- Elaborate the Stirling proofs sequentially under the 3 GiB limit.
set_option Elab.async false
noncomputable section

open Filter Topology Asymptotics

namespace P038Cert

/-- Section 3, Stirling comparison function. -/
def stirlingTerm (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) * Real.pi) *
    ((n : ℝ) / Real.exp 1) ^ n

/-- Section 3, normalized factorial error in Stirling's formula. -/
def stirlingError (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / stirlingTerm n

/-- Section 3, normalized ratio whose limit is `√2`. -/
def factorialRatio (m : ℕ) : ℝ :=
  ((2 * m).factorial : ℝ) / (m.factorial : ℝ) /
    (4 * (m : ℝ) / Real.exp 1) ^ m

private theorem stirlingTerm_pos (n : ℕ) (hn : 0 < n) :
    0 < stirlingTerm n := by
  unfold stirlingTerm
  have hpi := Real.pi_pos
  positivity

/-- Section 3, Mathlib Stirling equivalence expressed as a quotient limit. -/
theorem stirling_error_limit :
    Tendsto stirlingError atTop (𝓝 1) := by
  have hn : ∀ᶠ n : ℕ in atTop, stirlingTerm n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (stirlingTerm_pos n hn).ne'
  have he : (fun n : ℕ => (n.factorial : ℝ)) ~[atTop] stirlingTerm :=
    Stirling.factorial_isEquivalent_stirling
  exact (Asymptotics.isEquivalent_iff_tendsto_one hn).mp he

private theorem stirling_double (m : ℕ) :
    stirlingTerm (2 * m) =
      Real.sqrt 2 * stirlingTerm m *
        (4 * (m : ℝ) / Real.exp 1) ^ m := by
  have hs :
      Real.sqrt (2 * (2 * (m : ℝ)) * Real.pi) =
        Real.sqrt 2 * Real.sqrt (2 * (m : ℝ) * Real.pi) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply congrArg Real.sqrt
    ring
  have hp :
      (2 * (m : ℝ) / Real.exp 1) ^ (2 * m) =
        ((m : ℝ) / Real.exp 1) ^ m *
          (4 * (m : ℝ) / Real.exp 1) ^ m := by
    rw [pow_mul, ← mul_pow]
    apply congrArg (fun x : ℝ => x ^ m)
    ring
  unfold stirlingTerm
  rw [Nat.cast_mul, Nat.cast_ofNat, hs, hp]
  ring

/-- Section 3, exact reduction of the factorial ratio to two Stirling
errors at positive sector indices. -/
theorem factorial_ratio_identity (m : ℕ) (hm : 0 < m) :
    factorialRatio m =
      Real.sqrt 2 * (stirlingError (2 * m) / stirlingError m) := by
  have hs := (stirlingTerm_pos m hm).ne'
  have hf : (m.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  have hp : (4 * (m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have h₂ : Real.sqrt 2 ≠ 0 := by positivity
  unfold factorialRatio stirlingError
  rw [stirling_double]
  field_simp

/-- Section 3, `(2m)! / m! / (4m/e)^m → √2`. -/
theorem factorial_ratio_limit :
    Tendsto factorialRatio atTop (𝓝 (Real.sqrt 2)) := by
  have hd : Tendsto (fun m : ℕ => 2 * m) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with m hm
    omega
  have h₁ : Tendsto (fun m : ℕ => stirlingError (2 * m)) atTop (𝓝 1) :=
    stirling_error_limit.comp hd
  have h₂ := (h₁.div stirling_error_limit one_ne_zero).const_mul
    (Real.sqrt 2)
  have h₃ : Tendsto
      (fun m : ℕ => Real.sqrt 2 * (stirlingError (2 * m) / stirlingError m))
      atTop (𝓝 (Real.sqrt 2)) := by
    simpa only [Pi.div_apply, div_one, mul_one] using h₂
  apply h₃.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (factorial_ratio_identity m hm).symm

/-- Section 3, positive `1/m`-th root of the normalized factorial ratio
converges to one. -/
theorem factorial_ratio_root_limit :
    Tendsto (fun m : ℕ => factorialRatio m ^ ((m : ℝ)⁻¹))
      atTop (𝓝 1) := by
  have hi : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have h := factorial_ratio_limit.rpow hi
    (Or.inl (show Real.sqrt 2 ≠ 0 by positivity))
  simpa only [Real.rpow_zero] using h

/-- Section 3, exact decomposition of the rooted even weight into the
vacuum prefactor, the Stirling correction and `‖A‖/e`. -/
theorem sharp_weight_identity (A c : ℂ) (m : ℕ) (hm : 0 < m) :
    weight (vacuum A c) (2 * m) =
      ‖c‖ ^ ((m : ℝ)⁻¹) *
        factorialRatio m ^ ((m : ℝ)⁻¹) *
          (‖A‖ / Real.exp 1) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hr : 0 ≤ factorialRatio m := by
    unfold factorialRatio
    positivity
  have hid :
      ‖c‖ * ((2 * m).factorial : ℝ) *
        (‖A‖ / (4 * (m : ℝ))) ^ m / (m.factorial : ℝ) =
      ‖c‖ * factorialRatio m * (‖A‖ / Real.exp 1) ^ m := by
    unfold factorialRatio
    have hp :
        ‖A‖ / (4 * (m : ℝ)) =
          (‖A‖ / Real.exp 1) / (4 * (m : ℝ) / Real.exp 1) := by
      field_simp
    rw [hp, div_pow]
    ring
  rw [even_weight A c m hm, hid,
    Real.mul_rpow (mul_nonneg (norm_nonneg c) hr) (by positivity),
    Real.mul_rpow (norm_nonneg c) hr,
    Real.pow_rpow_inv_natCast (by positivity) hm.ne']

/-- Section 3, sharp fixed-coefficient even limit `‖A‖/exp 1`, including
the degenerate case `A = 0`. -/
theorem sharp_even_limit (A c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun m : ℕ => weight (vacuum A c) (2 * m))
      atTop (𝓝 (‖A‖ / Real.exp 1)) := by
  have hi : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hc₁ : Tendsto (fun m : ℕ => ‖c‖ ^ ((m : ℝ)⁻¹))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := ‖c‖)).rpow hi
      (Or.inl (norm_ne_zero_iff.mpr hc))
    simpa only [Real.rpow_zero] using h
  have h := (hc₁.mul factorial_ratio_root_limit).mul_const
    (‖A‖ / Real.exp 1)
  have h' : Tendsto
      (fun m : ℕ => ‖c‖ ^ ((m : ℝ)⁻¹) *
        factorialRatio m ^ ((m : ℝ)⁻¹) * (‖A‖ / Real.exp 1))
      atTop (𝓝 (‖A‖ / Real.exp 1)) := by
    simpa only [one_mul] using h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (sharp_weight_identity A c m hm).symm

/-- Section 3, the zero-pair case has exactly zero positive even weights. -/
theorem zero_pair_even_weight (c : ℂ) (m : ℕ) (hm : 0 < m) :
    weight (vacuum 0 c) (2 * m) = 0 := by
  unfold weight
  rw [vacuum_even_zero c m hm, norm_zero]
  apply Real.zero_rpow
  positivity

end P038Cert
