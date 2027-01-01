import Sharp
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Scope - P038 — Normal modes and supporting endpoint results

Sections 2–3. Normal modes, Hessians and the fixed-shift obstruction.
-/

noncomputable section

open Filter Topology Finset

namespace P038Cert

/-- Section 2, dimensionless coupling. -/
def d : ℝ := 21 / 221

/-- Section 2, dimensionless pulse duration. -/
def pulseT : ℝ := 2 * Real.pi * Real.sqrt (221 / 2)

/-- Section 2, upper normal-mode frequency. -/
def fplus : ℝ := Real.sqrt (1 + d)

/-- Section 2, lower normal-mode frequency. -/
def fminus : ℝ := Real.sqrt (1 - d)

/-- Section 3, exchange coefficient. -/
def beta : ℝ := pulseT * d / (4 * (1 - d ^ 2))

/-- Section 3, incident pair slope. -/
def alpha : ℝ := d * beta

/-- Section 2, exact upper normal-mode return after eleven cycles. -/
theorem plus_return : pulseT * fplus = 22 * Real.pi := by
  have h : Real.sqrt (221 / 2) * Real.sqrt (1 + d) = 11 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 221 / 2)]
    rw [show (221 / 2 : ℝ) * (1 + d) = 11 ^ 2 by norm_num [d]]
    exact Real.sqrt_sq (by norm_num)
  unfold pulseT fplus
  rw [mul_assoc, h]
  ring

/-- Section 2, exact lower normal-mode return after ten cycles. -/
theorem minus_return : pulseT * fminus = 20 * Real.pi := by
  have h : Real.sqrt (221 / 2) * Real.sqrt (1 - d) = 10 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 221 / 2)]
    rw [show (221 / 2 : ℝ) * (1 - d) = 10 ^ 2 by norm_num [d]]
    exact Real.sqrt_sq (by norm_num)
  unfold pulseT fminus
  rw [mul_assoc, h]
  ring

/-- Section 3, positivity of the analytic incident-pair slope. -/
theorem alpha_pos : 0 < alpha := by
  have ht : 0 < pulseT := by
    unfold pulseT
    have hpi := Real.pi_pos
    positivity
  have hd : 0 < d := by norm_num [d]
  have hden : 0 < 1 - d ^ 2 := by norm_num [d]
  unfold alpha beta
  exact mul_pos hd
    (div_pos (mul_pos ht hd) (mul_pos (by norm_num) hden))

/-- Section 3, reduction of the incident optical Hessian to `-α`
after removing the common imaginary unit. -/
theorem optical_hessian :
    pulseT * (2 - (fplus ^ 2)⁻¹ - (fminus ^ 2)⁻¹) / 8 = -alpha := by
  have hp : fplus ^ 2 = 1 + d :=
    Real.sq_sqrt (by norm_num [d])
  have hm : fminus ^ 2 = 1 - d :=
    Real.sq_sqrt (by norm_num [d])
  rw [hp, hm]
  unfold alpha beta d
  ring

/-- Section 5, reduction of the exchange Hessian to `-β` after removing
the common imaginary unit. -/
theorem exchange_hessian :
    pulseT * ((fplus ^ 2)⁻¹ - (fminus ^ 2)⁻¹) / 8 = -beta := by
  have hp : fplus ^ 2 = 1 + d :=
    Real.sq_sqrt (by norm_num [d])
  have hm : fminus ^ 2 = 1 - d :=
    Real.sq_sqrt (by norm_num [d])
  rw [hp, hm]
  unfold beta d
  ring

/-- Section 3, a nonzero linear coefficient guarantees a nonzero pair
amplitude throughout a sufficiently small positive interval.
The first-order expansion is an explicit dynamical premise. -/
theorem pair_eventually_nonzero (A : ℝ → ℂ)
    (hfirst : Tendsto (fun h : ℝ => A h / (h : ℂ))
      (𝓝[>] 0) (𝓝 (-Complex.I * (alpha : ℂ)))) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), A h ≠ 0 := by
  have ha : (alpha : ℂ) ≠ 0 := by
    exact_mod_cast alpha_pos.ne'
  have hz : -Complex.I * (alpha : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ha
  filter_upwards [hfirst.eventually_ne hz] with h hh
  intro he
  apply hh
  rw [he, zero_div]

/-- Section 3, conditional local vacuum obstruction from the first-order
pair expansion and continuity of the vacuum prefactor. -/
theorem pulse_obstruction (A c : ℝ → ℂ)
    (hfirst : Tendsto (fun h : ℝ => A h / (h : ℂ))
      (𝓝[>] 0) (𝓝 (-Complex.I * (alpha : ℂ))))
    (hcont : ContinuousAt c 0) (hc : c 0 ≠ 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ¬ ∃ L : ℝ, Tendsto (weight (vacuum (A h) (c h))) atTop (𝓝 L) := by
  have hcn : ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ≠ 0 :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hc
  filter_upwards [pair_eventually_nonzero A hfirst, hcn] with h hA hc'
  exact vacuum_nonconvergence (A h) (c h) hA hc'

end P038Cert
