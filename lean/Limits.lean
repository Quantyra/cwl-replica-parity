import EndpointBridge
import Labels

/-! Scope — §§3 and 5. Unrooted bright sum, even vacuum expansion and ratios. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Filter Topology Finset Asymptotics
namespace P038Cert

private theorem falling (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℂ)/(n:ℂ)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := (tendsto_const_nhds (x := (k:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have u := (Complex.continuous_ofReal.continuousAt.tendsto.comp t)
    have v := ((tendsto_const_nhds (x := (1:ℂ))).sub u).mul ih
    simp only [Complex.ofReal_zero, sub_zero, one_mul] at v
    apply v.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    have ne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub hn.le, Complex.ofReal_div, Complex.ofReal_natCast, pow_succ]
    field_simp

/-- §5. Convergence to the ordinary generating series at one. -/
theorem bright_series (a : ℕ → ℂ) (a0 : a 0 = 1)
    (ha : ∀ k, ‖a k‖ ≤ (1/4:ℝ)^k) :
    Summable a ∧ (∑' k, a k) ≠ 0 ∧
    Tendsto (brightCorrection a) atTop (𝓝 (∑' k, a k)) := by
  let f (n k : ℕ) := if k ≤ n then (n.descFactorial k : ℂ)/(n:ℂ)^k*a k else 0
  have s := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have t : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (a k)) := by
    intro k
    simpa only [one_mul] using ((falling k).mul_const (a k)).congr'
      (f₂ := fun n => f n k) (by
        filter_upwards [eventually_ge_atTop k] with n hn
        simp [f,hn])
  have b : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ (1/4:ℝ)^k := by
    filter_upwards [eventually_gt_atTop 0] with n hn k
    unfold f
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (falling_multiplier_le_one n k hn)).trans (ha k)
    · rw [norm_zero]; positivity
  have l : Tendsto (brightCorrection a) atTop (𝓝 (∑' k, a k)) := by
    apply (tendsto_tsum_of_dominated_convergence s t b).congr'
    filter_upwards with n
    rw [tsum_eq_sum (s := range (n+1))]
    · apply sum_congr rfl
      intro k hk
      simp [f,Nat.le_of_lt_succ (mem_range.mp hk)]
    · intro k hk
      simp only [mem_range] at hk
      simp [f,show ¬ k ≤ n by omega]
  refine ⟨s.of_norm_bounded ha, ?_, l⟩
  have e := le_of_tendsto ((l.sub_const 1).norm)
    ((eventually_gt_atTop 0).mono fun n hn => bright_correction_bound a a0 ha n hn)
  intro z
  norm_num [z] at e

/-- §3. First-order expansion after the even-sector limit. -/
theorem vacuum_expansion :
    (fun h : ℝ => ‖pairA h‖ / Real.exp 1 - alpha*h / Real.exp 1)
      =O[𝓝[>] 0] (fun h => h^2) := by
  have e : Expansion pairA (-Complex.I * alpha) := spectral_remainders.1
  unfold Expansion at e
  refine IsBigO.trans ?_ ((e.mono nhdsWithin_le_nhds).const_mul_left ((Real.exp 1 : ℂ)⁻¹))
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  have b := abs_norm_sub_norm_le (pairA h) (-Complex.I * alpha * (h:ℂ))
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos alpha_pos,abs_of_pos hh] at b
  rw [one_mul,← sub_div,norm_div,Real.norm_eq_abs,norm_mul,norm_inv,Complex.norm_real,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left b (by positivity)

/-- §5. Distinct vacuum-to-bright limits at fixed shift. -/
theorem vacuum_ratios (A c : ℂ) (hc : c ≠ 0) (b : ℕ → ℂ)
    (hb : Tendsto (weight b) atTop (𝓝 1)) :
    Tendsto (fun m => weight (vacuum A c) (2*m) / weight b (2*m)) atTop
      (𝓝 (‖A‖ / Real.exp 1)) ∧
    Tendsto (fun m => weight (vacuum A c) (2*m+1) / weight b (2*m+1)) atTop (𝓝 0) := by
  constructor
  · have t : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
      tendsto_atTop_mono (fun m => by simp only [id_eq]; omega) tendsto_id
    have l := (sharp_even_limit A c hc).div (hb.comp t) one_ne_zero
    rw [div_one] at l
    exact l
  · simp [odd_weight]
end P038Cert