import Limits

/-! Scope — §5. The square root branch is fixed by its convergent
binomial series, with value one at the origin. -/
set_option Elab.async false
noncomputable section
open Filter Topology Finset
namespace P038Cert

private theorem summableBin (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun i : ℕ => ‖(bin i:ℂ)*z^i‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (summable_geometric_of_lt_one (norm_nonneg _) hz)
  intro i
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ bin i by unfold bin; positivity)]
  apply mul_le_of_le_one_left (by positivity)
  unfold bin
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.centralBinom_le_four_pow i

/-- §5. The diagonal generating function and its normalized branch. -/
theorem generating_function (A B D S z : ℂ) (hs : S^2 = A*D)
    (l : ‖(B-S)*z‖ < 1) (r : ‖(B+S)*z‖ < 1) :
    let F := factorSeries ((B-S)*z) * factorSeries ((B+S)*z)
    HasSum (fun n => diagonal A B D n*z^n) F ∧
    F^2 = ((1-B*z)^2-A*D*z^2)⁻¹ ∧ factorSeries 0 = 1 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have u := summableBin _ l
    have v := summableBin _ r
    unfold factorSeries
    apply (hasSum_sum_range_mul_of_summable_norm u v).congr_fun
    intro n
    rw [diagonal_factors A B D S hs,sum_mul]
    apply sum_congr rfl
    intro i hi
    have e : z^n = z^i*z^(n-i) := by
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [e,mul_pow,mul_pow]
    ring
  · rw [mul_pow,sq,sq (factorSeries _),leading_square _ l,leading_square _ r,
      ← mul_inv,← hs]
    congr 1
    ring
  · simp [factorSeries,zero_pow_eq,bin,Nat.centralBinom]

/-- §5. Central binomial asymptotic in ratio form. -/
theorem bin_limit :
    Tendsto (fun n : ℕ => bin n * Real.sqrt (Real.pi*n)) atTop (𝓝 1) := by
  have t := factorial_ratio_limit.div (stirling_error_limit.mul_const (Real.sqrt 2))
    (by positivity)
  rw [one_mul,div_self (by positivity)] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n _
  have e := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega] at e
  simp only [Pi.div_apply, bin, factorialRatio, stirlingError, stirlingTerm,
    Nat.centralBinom]
  have castE : ((2 * n).factorial : ℝ) =
      ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast e.symm
  have hs : Real.sqrt (2 * (n : ℝ) * Real.pi) =
      Real.sqrt 2 * Real.sqrt (Real.pi * (n : ℝ)) := by
    rw [show (2 : ℝ) * n * Real.pi = 2 * (Real.pi * n) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow : ((4 * (n : ℝ)) / Real.exp 1) ^ n =
      (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ n := by
    rw [mul_div_assoc, mul_pow]
  rw [castE, hs, hpow]
  field_simp

/-- §5. Full complex asymptotic after removing λ^n/√(π n). -/
theorem diagonal_asymptotic (A B D S : ℂ) (hs : S^2=A*D)
    (gap : ‖B-S‖ < ‖B+S‖) :
    let q := (B-S)/(B+S)
    Tendsto (fun n : ℕ => diagonal A B D n * Real.sqrt (Real.pi*n) / (B+S)^n)
      atTop (𝓝 (factorSeries q)) ∧ factorSeries q^2 = (1-q)⁻¹ := by
  have hp := (norm_nonneg _).trans_lt gap
  have hl := norm_pos_iff.mp hp
  let q := (B-S)/(B+S)
  have hq : ‖q‖ < 1 := by unfold q; rw [norm_div,div_lt_one hp]; exact gap
  refine ⟨?_,(sq _).trans (leading_square q hq)⟩
  have t := (Complex.continuous_ofReal.continuousAt.tendsto.comp bin_limit).mul
    (convolution_limit q hq)
  rw [Complex.ofReal_one,one_mul] at t
  apply t.congr'
  filter_upwards with n
  have iden : diagonal A B D n = (bin n:ℂ)*correction q n*(B+S)^n := by
    rw [diagonal_factors _ _ _ _ hs,correction,mul_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    have b : (bin n:ℂ) ≠ 0 := by exact_mod_cast (show bin n ≠ 0 from div_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne') (by positivity))
    unfold portion q
    push_cast
    rw [div_pow,pow_sub₀ _ hl (Nat.le_of_lt_succ (mem_range.mp hi))]
    field_simp
  simp only [Function.comp_apply,iden,Complex.ofReal_mul]
  field_simp
end P038Cert

namespace P038Cert

/-- §5. Nonzero limiting bright correction at z = 1. -/
theorem bright_at_one (A B D S : ℂ) (hs : S^2 = A*D)
    (h : Real.sqrt ‖A * D‖ + ‖B‖ ≤ 1/4) :
    let F := factorSeries (B-S)*factorSeries (B+S)
    Tendsto (brightCorrection (diagonal A B D)) atTop (𝓝 F) ∧
      F ≠ 0 ∧ F^2 = ((1-B)^2-A*D)⁻¹ := by
  have s : ‖S‖ + ‖B‖ ≤ 1/4 := by
    simpa only [← hs,norm_pow,Real.sqrt_sq (norm_nonneg _)] using h
  have l : ‖(B-S)*1‖ < 1 := by rw [mul_one]; linarith [norm_sub_le B S]
  have r : ‖(B+S)*1‖ < 1 := by rw [mul_one]; linarith [norm_add_le B S]
  obtain ⟨g,e,_⟩ := generating_function A B D S 1 hs l r
  simp only [one_pow,mul_one] at g e
  obtain ⟨_,u,v⟩ := bright_series (diagonal A B D) (by simp [diagonal,Nat.centralBinom])
    (fun k => (diagonal_bound A B D k).trans (pow_le_pow_left₀ (by positivity) h k))
  rw [g.tsum_eq] at u v
  exact ⟨v,u,e⟩

/-- §6. The limsup rule selects the even limit. Odd-only extraction gives zero. -/
theorem alternative_limits (A C : ℂ) (hc : C ≠ 0) :
    limsup (weight (vacuum A C)) atTop = ‖A‖/Real.exp 1 ∧
    Tendsto (fun m => weight (vacuum A C) (2*m+1)) atTop (𝓝 0) := by
  refine ⟨?_,by simp [odd_weight]⟩
  let L := ‖A‖/Real.exp 1
  let U := {b : ℝ | ∀ᶠ n in atTop, weight (vacuum A C) n ≤ b}
  have t := sharp_even_limit A C hc
  have low : L ∈ lowerBounds U := by
    intro b hb
    have e : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
      tendsto_atTop_mono (fun m => by simp only [id_eq]; omega) tendsto_id
    exact le_of_tendsto t (e.eventually hb)
  have up (b : ℝ) (hb : L < b) : b ∈ U := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds hb))
    apply eventually_atTop.2
    refine ⟨2*m,?_⟩
    intro n hn
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [show n = 2*k by omega]
      exact (hm k (by omega)).le
    · rw [hk,odd_weight]
      exact (show 0 ≤ L by unfold L; positivity).trans hb.le
  rw [limsup_eq]
  change sInf U = L
  apply le_antisymm
  · exact le_of_forall_gt_imp_ge_of_dense fun b hb => csInf_le ⟨L,low⟩ (up b hb)
  · exact le_csInf ⟨L+1,up _ (by linarith)⟩ low
end P038Cert
