import Pulse

-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
/-! Scope — Sections 4 and 6. Parity selection for an even mirror and a single
photon, and stability of the vacuum obstruction under changes of pulse. -/

noncomputable section
open Filter Topology
namespace P038Cert

/-- Section 4. Joint reflection acts on optical number components of a
position wavefunction. The one-photon component reverses sign. -/
def reflectState (ψ : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) := (-1 : ℂ)^n * ψ n (-x)

/-- Section 4. One optical photon with an arbitrary even mirror profile. -/
def photon (f : ℝ → ℂ) (n : ℕ) (x : ℝ) := if n = 1 then f x else 0

/-- Section 4. The vacuum projection against any even output width is invariant
under joint reflection. For a parity-preserving evolution the first factor is
therefore zero, with no restriction on the higher sectors. -/
theorem parity_tower (f : ℝ → ℂ) (hf : Function.Even f)
    (U : (ℕ → ℝ → ℂ) →ₗ[ℂ] (ℕ → ℝ → ℂ))
    (hu : ∀ ψ, U (reflectState ψ) = reflectState (U ψ))
    (bra : (ℝ → ℂ) →ₗ[ℂ] ℂ) (he : ∀ g, bra (fun x => g (-x)) = bra g)
    (K : ℕ → ℂ) (hk : K 1 = bra (U (photon f) 0))
    (M : ℕ) (hm : 0 < M) (z : ℂ) (p : ℝ) (hp : 0 < p) :
    ‖z * tower K M‖ ^ p = 0 := by
  apply normalized_tower_zero K _ M hm z p hp
  have h : reflectState (photon f) = -photon f := by
    funext n x
    by_cases hn : n = 1 <;> simp [reflectState, photon, hn, hf x]
  have e := congrArg (fun ψ : ℕ → ℝ → ℂ => bra (ψ 0)) (hu (photon f))
  rw [h, map_neg] at e
  change bra (-(U (photon f) 0)) = bra (fun x => (-1 : ℂ)^0 * U (photon f) 0 (-x)) at e
  simp only [map_neg, pow_zero, one_mul, he] at e
  rw [hk]
  linear_combination -e / 2

/-- Section 6. Relative and collective prefactors after removing local squares. -/
def changed (A a C R : ℂ) (n : ℕ) := R ^ (n - 1) * vacuum (A-a) C n

/-- Section 6. Absorb the relative prefactor into the pair and constant
coefficients on each positive even sector. -/
theorem changed_even (A a C R : ℂ) (hr : R ≠ 0) (m : ℕ) (hm : 0 < m) :
    changed A a C R (2*m) = vacuum (R^2 * (A-a)) (C/R) (2*m) := by
  unfold changed
  rw [vacuum_even, vacuum_even, pow_sub₀ _ hr (by omega : 1 ≤ 2*m), pow_one,
    mul_div_assoc (R^2) (A-a), mul_pow, ← pow_mul]
  ring

/-- Section 6. The even limit includes the squared relative amplitude. -/
theorem changed_limit (A a C R : ℂ) (hc : C ≠ 0) (hr : R ≠ 0) :
    Tendsto (fun m => weight (changed A a C R) (2*m)) atTop
      (𝓝 (‖R‖^2 * ‖A-a‖ / Real.exp 1)) := by
  have t := sharp_even_limit (R^2 * (A-a)) (C/R) (div_ne_zero hc hr)
  rw [norm_mul, norm_pow] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [weight, changed_even A a C R hr m hm]

/-- Section 6. At fixed shift the obstruction persists in a neighborhood
in any topological space of pulse parameters. -/
theorem stable_pulse {X : Type*} [TopologicalSpace X] (x : X) (A a C R : X → ℂ)
    (hA : ContinuousAt A x) (ha : ContinuousAt a x)
    (hc : ContinuousAt C x) (hr : ContinuousAt R x)
    (hd : A x ≠ a x) (hC : C x ≠ 0) (hR : R x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ¬ ∃ L, Tendsto (weight (changed (A y) (a y) (C y) (R y))) atTop (𝓝 L) := by
  filter_upwards [(hA.sub ha).tendsto.eventually_ne (sub_ne_zero.mpr hd),
    hc.tendsto.eventually_ne hC, hr.tendsto.eventually_ne hR] with y hy cy ry
  rintro ⟨L, hl⟩
  apply vacuum_nonconvergence ((R y)^2 * (A y-a y)) (C y/R y)
    (mul_ne_zero (pow_ne_zero _ ry) hy) (div_ne_zero cy ry)
  refine ⟨L, hl.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show n = 2*m by omega, weight, changed_even _ _ _ _ ry m (by omega)]
    rfl
  · simp only [hm, weight, changed, vacuum_odd, mul_zero]

end P038Cert
