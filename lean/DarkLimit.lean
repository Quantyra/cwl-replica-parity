import Moments
import Dark

/-! Scope — Section 5. Binomial convolution and the fixed-shift dark limit. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Filter Topology Finset
/-- Section 5. The limiting series squares to the geometric series. -/
theorem leading_square (q : ℂ) (hq : ‖q‖ < 1) :
    factorSeries q * factorSeries q = (1-q)⁻¹ := by
  have h : Summable (fun i : ℕ => ‖(bin i:ℂ)*q^i‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _ ) _
      (summable_geometric_of_lt_one (norm_nonneg _) hq)
    intro i
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ bin i by unfold bin; positivity)]
    apply mul_le_of_le_one_left (by positivity)
    unfold bin
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.centralBinom_le_four_pow i
  unfold factorSeries
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h h,← tsum_geometric_of_norm_lt_one hq]
  apply tsum_congr
  intro n
  have e := diagonal_factors 0 q 0 0 (by ring) n
  simp only [sub_zero,add_zero] at e
  rw [← e,diagonal,sum_eq_single 0]
  · simp [Nat.centralBinom]
  · intro i _ hi
    split
    · next he => simp [zero_pow (show i/2 ≠ 0 by omega)]
    · rfl
  · simp

def dark (A B D c κ : ℂ) (n : ℕ) :=
  c*κ^n*n.factorial/(n:ℂ)^n*diagonal A B D n

private theorem scaled (n : ℕ) (hn : 0 < n) :
    (n.factorial:ℂ)/(n:ℂ)^n*(bin n:ℂ) = (factorialRatio n:ℂ)/(Real.exp 1:ℂ)^n := by
  have e := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega] at e
  unfold bin factorialRatio Nat.centralBinom
  rw [← e]
  push_cast
  rw [div_pow,mul_pow]
  have f : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have g : (Real.exp 1:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  field_simp

/-- Section 5. Fixed-shift dark weight, with arbitrary prefactor and source scale. -/
theorem dark_limit (A B D S c κ : ℂ) (hc : c ≠ 0) (hs : S^2=A*D)
    (gap : ‖B-S‖ < ‖B+S‖) :
    Tendsto (weight (dark A B D c κ)) atTop
      (𝓝 (‖κ‖^2*‖B+S‖^2/Real.exp 1^2)) := by
  have hp := (norm_nonneg _).trans_lt gap
  have hl := norm_pos_iff.mp hp
  let q := (B-S)/(B+S)
  have hq : ‖q‖ < 1 := by unfold q; rw [norm_div,div_lt_one hp]; exact gap
  have nz : factorSeries q ≠ 0 := by
    intro hz
    have e := leading_square q hq
    rw [hz,zero_mul] at e
    exact inv_ne_zero (sub_ne_zero.mpr (ne_of_apply_ne norm (by rw [norm_one]; exact hq.ne')) ) e.symm
  have t := ((convolution_limit q hq).norm.const_mul ‖c‖).mul factorial_ratio_limit
  have hi : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u := (t.rpow hi (Or.inl (by positivity))).mul_const ((‖κ‖*‖B+S‖/Real.exp 1)^2)
  rw [Real.rpow_zero,one_mul,div_pow,mul_pow] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have iden : diagonal A B D n = (bin n:ℂ)*correction q n*(B+S)^n := by
    rw [diagonal_factors _ _ _ _ hs,correction,mul_sum,sum_mul]
    apply sum_congr rfl
    intro i hi'
    have b : (bin n:ℂ) ≠ 0 := by exact_mod_cast (show bin n ≠ 0 from div_ne_zero (Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne') (by positivity))
    unfold portion q
    push_cast
    rw [div_pow,pow_sub₀ _ hl (Nat.le_of_lt_succ (mem_range.mp hi'))]
    field_simp
  have am : dark A B D c κ n = c * correction q n * (factorialRatio n:ℂ) *
      (κ*(B+S)/(Real.exp 1:ℂ))^n := by
    rw [dark,iden,div_pow,mul_pow]
    linear_combination c*κ^n*correction q n*(B+S)^n*scaled n hn
  have fr : 0 ≤ factorialRatio n := by unfold factorialRatio; positivity
  simp only [weight,am,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg fr,abs_of_pos (Real.exp_pos 1)]
  symm
  rw [Real.mul_rpow (by positivity) (by positivity),
    show (2:ℝ)/n = (n:ℝ)⁻¹ * (2:ℕ) by push_cast; ring,
    Real.rpow_mul_natCast (x := (_ / Real.exp 1)^n) (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn.ne', div_pow,mul_pow] 
end P038Cert
