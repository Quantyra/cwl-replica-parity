import Motion

/-! Scope — §2. Explicit normal-mode flow and Hamilton equations. -/
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert

private theorem proj_add (h : ℝ) (δ : ℝ) (v : ℝ → ℝ) :
    proj 1 δ v h + proj (-1) δ v h = δ := by
  unfold proj
  ring

/-- §2. The spectral propagator starts at the identity. -/
theorem flow_zero (h : ℝ) (x : PhasePoint) : spectralFlow h 0 x = x := by
  have A : oa 1 h + oa (-1) h = 1 := by simpa [oa] using proj_add h 1 id
  have B : om 1 h + om (-1) h = 0 := by simpa [om] using proj_add h 0 (fun _ => d)
  have C : mm 1 h + mm (-1) h = 1 := by simpa [mm] using proj_add h 1 (fun u => -u)
  have q (s a b : ℝ) : component s h rotQ x a b 0 = a * x.1 + b * x.2.1 := by
    simp [component, rotQ]
  have p (s a b : ℝ) : component s h rotP x a b 0 = a * x.2.2.1 + b * x.2.2.2 := by
    simp [component, rotP]
  simp only [spectralFlow, row]
  apply Prod.ext
  · rw [q 1 (oa 1 h) (om 1 h), q (-1) (oa (-1) h) (om (-1) h)]
    calc
      oa 1 h * x.1 + om 1 h * x.2.1 + (oa (-1) h * x.1 + om (-1) h * x.2.1)
          = (oa 1 h + oa (-1) h) * x.1 + (om 1 h + om (-1) h) * x.2.1 := by ring
      _ = x.1 := by rw [A, B]; ring
  · apply Prod.ext
    · rw [q 1 (om 1 h) (mm 1 h), q (-1) (om (-1) h) (mm (-1) h)]
      calc
        om 1 h * x.1 + mm 1 h * x.2.1 + (om (-1) h * x.1 + mm (-1) h * x.2.1)
            = (om 1 h + om (-1) h) * x.1 + (mm 1 h + mm (-1) h) * x.2.1 := by ring
        _ = x.2.1 := by rw [B, C]; ring
    · apply Prod.ext
      · rw [p 1 (oa 1 h) (om 1 h), p (-1) (oa (-1) h) (om (-1) h)]
        calc
          oa 1 h * x.2.2.1 + om 1 h * x.2.2.2 +
              (oa (-1) h * x.2.2.1 + om (-1) h * x.2.2.2)
              = (oa 1 h + oa (-1) h) * x.2.2.1 + (om 1 h + om (-1) h) * x.2.2.2 := by ring
          _ = x.2.2.1 := by rw [A, B]; ring
      · rw [p 1 (om 1 h) (mm 1 h), p (-1) (om (-1) h) (mm (-1) h)]
        calc
          om 1 h * x.2.2.1 + mm 1 h * x.2.2.2 +
              (om (-1) h * x.2.2.1 + mm (-1) h * x.2.2.2)
              = (om 1 h + om (-1) h) * x.2.2.1 + (mm 1 h + mm (-1) h) * x.2.2.2 := by ring
          _ = x.2.2.2 := by rw [B, C]; ring

/-- §2. Initial identity and all four Hamilton equations, throughout the stable range. -/
theorem spectral_solution {h : ℝ} (hh : Stable h) : PulseODE h (spectralFlow h) := by
  constructor
  · funext x
    exact flow_zero h x
  · exact fun x t _ => moving hh x t

/-- §2. Exact return of all four quadratures for every relative pair and SN. -/
theorem relative_return : spectralFlow 0 pulseT = id := by
  have rad : radius 0 = d := by
    simp [radius, Real.sqrt_sq (show 0 ≤ d by norm_num [d])]
  have p : freq 1 0 = fplus := by simp [freq, rad, fplus]
  have m : freq (-1) 0 = fminus := by simp [freq, rad, fminus, sub_eq_add_neg]
  have cycle (w : ℝ) (n : ℕ) (e : pulseT*w = n*(2*Real.pi)) :
      Real.cos (pulseT*w) = 1 ∧ Real.sin (pulseT*w) = 0 := by
    have c : Real.cos (pulseT*w) = 1 := by rw [e, Real.cos_nat_mul_two_pi]
    refine ⟨c, ?_⟩
    have a := Real.sin_sq_add_cos_sq (pulseT*w)
    rw [c, one_pow] at a
    exact sq_eq_zero_iff.mp (add_right_cancel (a.trans (zero_add (1 : ℝ)).symm))
  obtain ⟨cp,sp⟩ := cycle (freq 1 0) 11 (by rw [p, plus_return]; norm_num; ring)
  obtain ⟨cm,sm⟩ := cycle (freq (-1) 0) 10 (by rw [m, minus_return]; norm_num; ring)
  funext x
  have cQ (s a b : ℝ) (hc : Real.cos (pulseT * freq s 0) = 1)
      (hs : Real.sin (pulseT * freq s 0) = 0) :
      component s 0 rotQ x a b pulseT = component s 0 rotQ x a b 0 := by
    simp [component, rotQ, hc, hs, Real.cos_zero, Real.sin_zero]
  have cP (s a b : ℝ) (hc : Real.cos (pulseT * freq s 0) = 1)
      (hs : Real.sin (pulseT * freq s 0) = 0) :
      component s 0 rotP x a b pulseT = component s 0 rotP x a b 0 := by
    simp [component, rotP, hc, hs, Real.cos_zero, Real.sin_zero]
  calc
    spectralFlow 0 pulseT x = spectralFlow 0 0 x := by
      apply Prod.ext
      · simp only [spectralFlow, row]
        rw [cQ 1 (oa 1 0) (om 1 0) cp sp, cQ (-1) (oa (-1) 0) (om (-1) 0) cm sm]
      · apply Prod.ext
        · simp only [spectralFlow, row]
          rw [cQ 1 (om 1 0) (mm 1 0) cp sp, cQ (-1) (om (-1) 0) (mm (-1) 0) cm sm]
        · apply Prod.ext
          · simp only [spectralFlow, row]
            rw [cP 1 (oa 1 0) (om 1 0) cp sp, cP (-1) (oa (-1) 0) (om (-1) 0) cm sm]
          · simp only [spectralFlow, row]
            rw [cP 1 (om 1 0) (mm 1 0) cp sp, cP (-1) (om (-1) 0) (mm (-1) 0) cm sm]
    _ = x := flow_zero 0 x

end P038Cert
