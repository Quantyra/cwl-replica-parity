import Calibration
import Limits

/-! Scope — §§3,5. The exact expansions are vacuum_expansion and
ratio_expansion. The decimal approximations in rounded_coefficients
cannot replace those leading coefficients at the stated orders.
Claim map: the literal decimal equalities in §§3,5 are refuted by
`vacuum_decimal_error` and `ratio_decimal_error`, respectively. -/
set_option Elab.async false
noncomputable section
open Filter Topology Asymptotics
namespace P038Cert

private theorem leading_unique {f : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (ha : (fun h => f h - a*h^n) =O[𝓝[>] 0] (fun h => h^(n+1)))
    (hb : (fun h => f h - b*h^n) =O[𝓝[>] 0] (fun h => h^(n+1))) :
    a = b := by
  by_contra ne
  obtain ⟨C,hC⟩ := (ha.sub hb).bound
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), C*h < |b-a| := by
    have t : Tendsto (fun h : ℝ => C*h) (𝓝[>] 0) (𝓝 (C*0)) :=
      tendsto_const_nhds.mul nhdsWithin_le_nhds
    exact t.eventually (gt_mem_nhds (by rw [mul_zero]; exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))))
  obtain ⟨h,hbnd,hs,hp⟩ := (hC.and (small.and self_mem_nhdsWithin)).exists
  change 0 < h at hp
  change ‖f h - a*h^n - (f h - b*h^n)‖ ≤ C * ‖h^(n+1)‖ at hbnd
  rw [show f h - a*h^n - (f h - b*h^n) = (b-a)*h^n by ring,
    Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hp n),Real.norm_eq_abs,
    abs_of_pos (pow_pos hp _),pow_succ',← mul_assoc] at hbnd
  exact (not_lt_of_ge hbnd) (mul_lt_mul_of_pos_right hs (pow_pos hp _))

/-- §3. The printed vacuum coefficient leaves a linear error. -/
theorem vacuum_decimal_error :
    ¬ (fun h : ℝ => ‖pairA h‖ / Real.exp 1 - 0.0553477234*h)
      =O[𝓝[>] 0] (fun h => h^2) := by
  intro he
  apply coefficient_intervals.1.ne'
  apply leading_unique (f := fun h => ‖pairA h‖ / Real.exp 1) (n := 1)
  · simpa only [pow_one,div_mul_eq_mul_div] using vacuum_expansion
  · simpa only [pow_one] using he

/-- §5. The printed ratio coefficient leaves a quadratic error. -/
theorem ratio_decimal_error :
    ¬ (fun h : ℝ => ratio h - 0.4068100435*h^2)
      =O[𝓝[>] 0] (fun h => h^3) := by
  intro he
  exact coefficient_intervals.2.2.2.ne
    (leading_unique (n := 2) (ratio_expansion.mono nhdsWithin_le_nhds) he)

end P038Cert
