import Vacuum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scope - P038 — Vacuum obstruction and literal tower product

Sections 3–4. The vacuum sequence is defined by the finite Gaussian
kernel in Vacuum. Its initial value has no effect on convergence.
-/

noncomputable section

open Filter Topology Finset

namespace P038Cert

private theorem even_cofinal :
    Tendsto (fun m : ℕ => 2 * m) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with m hm
  omega

private theorem odd_cofinal :
    Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with m hm
  omega

private theorem inv_nat_limit :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat

private theorem constant_root_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun m : ℕ => x ^ ((m : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := x)).rpow inv_nat_limit (Or.inl hx)
  simpa only [Real.rpow_zero] using h

/-- Section 1, changing the value at sector zero cannot change convergence. -/
theorem initial_value_irrelevant (f g : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → f n = g n) (L : ℝ) :
    Tendsto f atTop (𝓝 L) ↔ Tendsto g atTop (𝓝 L) := by
  have he : f =ᶠ[atTop] g := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact h n hn
  exact tendsto_congr' he

/-- Section 3, all odd rooted vacuum weights vanish exactly. -/
theorem odd_weight (A c : ℂ) (m : ℕ) :
    weight (vacuum A c) (2 * m + 1) = 0 := by
  unfold weight
  rw [vacuum_odd, norm_zero]
  apply Real.zero_rpow
  positivity

/-- Section 3, rewriting the even rooted squared amplitude as a genuine
`1/m`-th real power. -/
theorem even_weight (A c : ℂ) (m : ℕ) (hm : 0 < m) :
    weight (vacuum A c) (2 * m) =
      (‖c‖ * ((2 * m).factorial : ℝ) *
        (‖A‖ / (4 * (m : ℝ))) ^ m / (m.factorial : ℝ)) ^
          ((m : ℝ)⁻¹) := by
  have he : (2 : ℝ) / ((2 * m : ℕ) : ℝ) = (m : ℝ)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  unfold weight
  rw [vacuum_even, he]
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_ofNat]

/-- Section 3, elementary positive lower bound before Stirling asymptotics. -/
theorem even_weight_lower (A c : ℂ) (m : ℕ) (hm : 0 < m) :
    ‖c‖ ^ ((m : ℝ)⁻¹) * ‖A‖ / 4 ≤
      weight (vacuum A c) (2 * m) := by
  have hfac :
      (m : ℝ) ^ m * (m.factorial : ℝ) ≤ ((2 * m).factorial : ℝ) := by
    exact_mod_cast factorial_lower m
  have hmf : 0 < (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos m
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hbase :
      ‖c‖ * (‖A‖ / 4) ^ m ≤
        ‖c‖ * ((2 * m).factorial : ℝ) *
          (‖A‖ / (4 * (m : ℝ))) ^ m / (m.factorial : ℝ) := by
    apply (le_div_iff₀ hmf).2
    calc
      ‖c‖ * (‖A‖ / 4) ^ m * (m.factorial : ℝ) =
          ‖c‖ * ((m : ℝ) ^ m * (m.factorial : ℝ)) *
            (‖A‖ / (4 * (m : ℝ))) ^ m := by
              have he : ‖A‖ / 4 =
                  (m : ℝ) * (‖A‖ / (4 * (m : ℝ))) := by
                field_simp
              rw [he, mul_pow]
              ring
      _ ≤ ‖c‖ * ((2 * m).factorial : ℝ) *
            (‖A‖ / (4 * (m : ℝ))) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfac (norm_nonneg c))
            (by positivity)
  rw [even_weight A c m hm]
  have h := Real.rpow_le_rpow (by positivity) hbase
    (show 0 ≤ (m : ℝ)⁻¹ by positivity)
  rw [Real.mul_rpow (norm_nonneg c) (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) hm.ne'] at h
  rw [mul_div_assoc]
  exact h

/-- Section 3, limit of the elementary lower bound for nonzero vacuum
prefactor. -/
theorem lower_bound_limit (A c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun m : ℕ => ‖c‖ ^ ((m : ℝ)⁻¹) * ‖A‖ / 4)
      atTop (𝓝 (‖A‖ / 4)) := by
  have h := constant_root_limit (norm_ne_zero_iff.mpr hc)
  simpa only [one_mul] using (h.mul_const ‖A‖).div_const 4

/-- Section 3, nonexistence of the all-integer vacuum weight limit, using
only the elementary factorial estimate and the odd subsequence. -/
theorem vacuum_nonconvergence (A c : ℂ) (hA : A ≠ 0) (hc : c ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (weight (vacuum A c)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have ho : Tendsto (fun m : ℕ => weight (vacuum A c) (2 * m + 1))
      atTop (𝓝 L) := hL.comp odd_cofinal
  have ho₀ : Tendsto (fun m : ℕ => weight (vacuum A c) (2 * m + 1))
      atTop (𝓝 0) := by
    simp only [odd_weight]
    exact tendsto_const_nhds
  have hzero : L = 0 := tendsto_nhds_unique ho ho₀
  subst L
  have he : Tendsto (fun m : ℕ => weight (vacuum A c) (2 * m))
      atTop (𝓝 0) := hL.comp even_cofinal
  have hle : ‖A‖ / 4 ≤ (0 : ℝ) := by
    apply le_of_tendsto_of_tendsto (lower_bound_limit A c hc) he
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact even_weight_lower A c m hm
  have hpos : 0 < ‖A‖ / 4 :=
    div_pos (norm_pos_iff.mpr hA) (by norm_num)
  exact (not_le_of_gt hpos) hle

/-- Section 4, literal cutoff product indexed by positive sectors. -/
def tower (K : ℕ → ℂ) (M : ℕ) : ℂ :=
  ∏ j ∈ range M, K (j + 1)

/-- Section 4, the first vanishing factor forces every positive cutoff
product to vanish, independently of all higher-sector preparations. -/
theorem tower_zero (K : ℕ → ℂ) (hK : K 1 = 0)
    (M : ℕ) (hM : 0 < M) : tower K M = 0 := by
  unfold tower
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hM)
  exact hK

/-- Section 4, any positive real root exponent and finite complex
normalization preserve the zero of the literal tower. -/
theorem normalized_tower_zero (K : ℕ → ℂ) (hK : K 1 = 0)
    (M : ℕ) (hM : 0 < M) (z : ℂ) (p : ℝ) (hp : 0 < p) :
    ‖z * tower K M‖ ^ p = 0 := by
  rw [tower_zero K hK M hM, mul_zero, norm_zero, Real.zero_rpow hp.ne']

/-- Section 4, inserting the Section 3 vacuum sequence into the tower
also gives zero at every positive cutoff. -/
theorem vacuum_tower_zero (A c z : ℂ) (M : ℕ) (hM : 0 < M)
    (p : ℝ) (hp : 0 < p) :
    ‖z * tower (vacuum A c) M‖ ^ p = 0 :=
  normalized_tower_zero _ (vacuum_one A c) M hM z p hp

end P038Cert
