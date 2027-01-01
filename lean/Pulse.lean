import Bright

/-! Scope — §5. Diagonal bounds and dark root separation. -/
set_option Elab.async false
noncomputable section
open Filter Topology Finset
namespace P038Cert

/-- Section 5, diagonal exponential coefficients with odd indices padded by zero. -/
def diagonal (A B D : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ range (k + 1), if 2 * (i / 2) = i then
    ((i / 2).centralBinom : ℂ) / 4 ^ (i / 2) *
      (A * D) ^ (i / 2) * B ^ (k - i) * k.choose i else 0

/-- Section 5, absolute binomial majorant for every correction coefficient. -/
theorem diagonal_bound (A B D : ℂ) (k : ℕ) :
    ‖diagonal A B D k‖ ≤ (Real.sqrt ‖A * D‖ + ‖B‖) ^ k := by
  rw [add_pow]
  unfold diagonal
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  split
  · next hi =>
      have hb : ‖((i / 2).centralBinom : ℂ) / 4 ^ (i / 2)‖ ≤ 1 := by
        rw [norm_div, norm_pow, Complex.norm_natCast]
        norm_num
        apply (div_le_iff₀ (by positivity)).2
        rw [one_mul]
        exact_mod_cast Nat.centralBinom_le_four_pow (i / 2)
      have he : Real.sqrt ‖A * D‖ ^ i = ‖A * D‖ ^ (i / 2) := by
        calc
          _ = Real.sqrt ‖A * D‖ ^ (2 * (i / 2)) := congrArg _ hi.symm
          _ = _ := by rw [pow_mul, Real.sq_sqrt (norm_nonneg _)]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, he]
      gcongr
      exact mul_le_of_le_one_left (by positivity) hb
  · rw [norm_zero]
    positivity

/-- Section 5, bright limit for the explicit correction at small fixed coefficients. -/
theorem bright_diagonal_limit (A B D c : ℂ) (hc : c ≠ 0)
    (h : Real.sqrt ‖A * D‖ + ‖B‖ ≤ 1 / 4) :
    Tendsto (weight (fun N => c * brightCorrection (diagonal A B D) N))
      atTop (𝓝 1) := by
  apply bright_weight_limit _ _ hc
  · simp [diagonal, Nat.centralBinom]
  · intro k
    exact (diagonal_bound A B D k).trans (pow_le_pow_left₀ (by positivity) h k)

/-- Section 5, strict separation independent of the choice of square root. -/
theorem root_gap (A B D S : ℂ) (hs : S ^ 2 = A * D)
    (h : 0 < (A / B * (D / B)).re) : ‖B + S‖ ≠ ‖B - S‖ := by
  have he : A / B * (D / B) = (S / B) ^ 2 := by
    rw [div_pow, hs, div_mul_div_comm, sq]
  rw [he, sq, Complex.mul_re] at h
  have hb : B ≠ 0 := by
    intro hz
    simp [hz] at h
  intro hn
  have heq : ‖1 + S / B‖ = ‖1 - S / B‖ := by
    rw [← div_self hb, ← add_div, ← sub_div, norm_div, norm_div, hn]
  have ht := congrArg (fun x : ℝ => x ^ 2) heq
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.one_im] at ht
  have hz : (S / B).re = 0 := by linarith
  rw [hz] at h
  nlinarith [sq_nonneg (S / B).im]

/-- Section 5, the three first variations imply a strict modulus gap at fixed
sufficiently small positive shift. -/
theorem dark_gap (A B D : ℝ → ℂ)
    (ha : Tendsto (fun h : ℝ => A h / (h : ℂ)) (𝓝[>] 0) (𝓝 (-Complex.I * (alpha : ℂ))))
    (hb : Tendsto (fun h : ℝ => B h / (h : ℂ)) (𝓝[>] 0) (𝓝 (-Complex.I * (beta : ℂ))))
    (hd : Tendsto (fun h : ℝ => D h / (h : ℂ)) (𝓝[>] 0) (𝓝 (-Complex.I * (alpha : ℂ)))) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ S : ℂ, S ^ 2 = A h * D h → ‖B h + S‖ ≠ ‖B h - S‖ := by
  have bn : beta ≠ 0 := by
    intro he
    have hp := alpha_pos
    simp [alpha, he] at hp
  have bc : (beta : ℂ) ≠ 0 := by exact_mod_cast bn
  have hn := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) bc
  have ht := (ha.div hb hn).mul (hd.div hb hn)
  have hl : -Complex.I * (alpha : ℂ) / (-Complex.I * (beta : ℂ)) = (d : ℂ) := by
    rw [alpha, Complex.ofReal_mul, div_eq_iff hn]
    ring
  rw [hl] at ht
  have hp : 0 < ((d : ℂ) * (d : ℂ)).re := by norm_num [d]
  have hr := (Complex.continuous_re.tendsto _).comp ht
  filter_upwards [hr.eventually (lt_mem_nhds hp), self_mem_nhdsWithin] with h he hh
  have hz : (h : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < h from hh).ne'
  change 0 < ((A h / (h : ℂ) / (B h / (h : ℂ))) *
    (D h / (h : ℂ) / (B h / (h : ℂ)))).re at he
  rw [div_div_div_cancel_right₀ hz, div_div_div_cancel_right₀ hz] at he
  intro S hs
  exact root_gap _ _ _ _ hs he

end P038Cert
