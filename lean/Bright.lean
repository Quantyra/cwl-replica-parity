import PulseBase

/-! Scope — §§3,5. Bright bounds and the normalization obstruction. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Filter Topology Finset
namespace P038Cert

/-- Section 5, finite bright correction with the falling-factorial
coefficient dictated by the matched identity terms. -/
def brightCorrection (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ range (N + 1),
    ((N.descFactorial k : ℂ) / (N : ℂ) ^ k) * a k

/-- Section 5, the falling-factorial multiplier has modulus at most one. -/
theorem falling_multiplier_le_one (N k : ℕ) (hN : 0 < N) :
    ‖(N.descFactorial k : ℂ) / (N : ℂ) ^ k‖ ≤ 1 := by
  rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ k)).2
  rw [one_mul]
  exact_mod_cast Nat.descFactorial_le_pow N k

private theorem geometric_tail_bound (N : ℕ) :
    (∑ k ∈ range N, (1 / 4 : ℝ) ^ (k + 1)) ≤ 1 / 3 := by
  have hid :
      (∑ k ∈ range N, (1 / 4 : ℝ) ^ (k + 1)) =
        (1 - (1 / 4 : ℝ) ^ N) / 3 := by
    induction N with
    | zero => norm_num
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [hid]
  have h : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
  linarith

/-- Section 5, a uniform nonvanishing estimate for the finite bright
correction under a sufficiently small geometric coefficient bound. -/
theorem bright_correction_bound (a : ℕ → ℂ)
    (ha₀ : a 0 = 1)
    (ha : ∀ k : ℕ, ‖a k‖ ≤ (1 / 4 : ℝ) ^ k)
    (N : ℕ) (hN : 0 < N) :
    ‖brightCorrection a N - 1‖ ≤ 1 / 3 := by
  unfold brightCorrection
  rw [Finset.sum_range_succ']
  simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one,
    ha₀, one_mul, add_sub_cancel_right]
  calc
    _ ≤ ∑ k ∈ range N,
        ‖((N.descFactorial (k + 1) : ℂ) / (N : ℂ) ^ (k + 1)) *
          a (k + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range N, (1 / 4 : ℝ) ^ (k + 1) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      calc
        _ ≤ 1 * (1 / 4 : ℝ) ^ (k + 1) :=
          mul_le_mul (falling_multiplier_le_one N (k + 1) hN)
            (ha (k + 1)) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    _ ≤ 1 / 3 := geometric_tail_bound N

/-- Section 5, a sequence whose moduli remain between fixed positive
bounds has rooted squared weights tending to one. -/
theorem bounded_amplitude_weight_limit (K : ℕ → ℂ)
    (l u : ℝ) (hl : 0 < l) (hu : 0 < u)
    (hb : ∀ᶠ n in atTop, l ≤ ‖K n‖ ∧ ‖K n‖ ≤ u) :
    Tendsto (weight K) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have he : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul 2
  have hlow : Tendsto (fun n : ℕ => l ^ ((2 : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := l)).rpow he (Or.inl hl.ne')
  have hupp : Tendsto (fun n : ℕ => u ^ ((2 : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := u)).rpow he (Or.inl hu.ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hb] with n hn
    exact Real.rpow_le_rpow hl.le hn.1 (by positivity)
  · filter_upwards [hb] with n hn
    exact Real.rpow_le_rpow (norm_nonneg _) hn.2 (by positivity)

/-- Section 5, bright rooted weight tends to one from the finite correction
formula and a uniform geometric bound on its coefficients. -/
theorem bright_weight_limit (a : ℕ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (ha₀ : a 0 = 1)
    (ha : ∀ k : ℕ, ‖a k‖ ≤ (1 / 4 : ℝ) ^ k) :
    Tendsto (weight (fun N => c * brightCorrection a N)) atTop (𝓝 1) := by
  have hcp := norm_pos_iff.mpr hc
  apply bounded_amplitude_weight_limit _ (‖c‖ * (2 / 3))
    (‖c‖ * (4 / 3)) (by positivity) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hd := bright_correction_bound a ha₀ ha N hN
  have hrev := abs_norm_sub_norm_le (brightCorrection a N) (1 : ℂ)
  rw [norm_one] at hrev
  have hboth := abs_le.mp (hrev.trans hd)
  rw [norm_mul]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith [hboth.1]) hcp.le
  · exact mul_le_mul_of_nonneg_left (by linarith [hboth.2]) hcp.le

/-- Sections 3 and 5, normalization preserving a positive bright limit
cannot restore convergence of the vacuum weights. -/
theorem normalization_obstruction (A c : ℂ) (hA : A ≠ 0) (hc : c ≠ 0)
    (b s : ℕ → ℝ) (p : ℝ) (hp : 0 < p)
    (hb : Tendsto b atTop (𝓝 1))
    (hsb : Tendsto (fun n => s n * b n) atTop (𝓝 p)) :
    ¬ ∃ q : ℝ, Tendsto
      (fun n => s n * weight (vacuum A c) n) atTop (𝓝 q) := by
  have hbn : ∀ᶠ n in atTop, b n ≠ 0 :=
    hb.eventually_ne one_ne_zero
  have hs : Tendsto s atTop (𝓝 p) := by
    have h := hsb.div hb one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hbn] with n hn
    exact mul_div_cancel_right₀ (s n) hn
  have hsn : ∀ᶠ n in atTop, s n ≠ 0 :=
    hs.eventually_ne hp.ne'
  rintro ⟨q, hq⟩
  apply vacuum_nonconvergence A c hA hc
  refine ⟨q / p, ?_⟩
  apply (hq.div hs hp.ne').congr'
  filter_upwards [hsn] with n hn
  exact mul_div_cancel_left₀ _ hn

end P038Cert
