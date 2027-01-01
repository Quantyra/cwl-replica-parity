import DynamicsModes

/-! Scope — Sections 3 and 5. Coherent Gaussian coefficients from spectral
entries (the terminal flow identification is downstream in EndpointBridge) and their vacuum, bright and dark endpoint consequences. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert

def detU (h : ℝ) : ℂ :=
  optical 1 (-1) h * mechanical 1 (-1) h - cross 1 (-1) h * reverseCross 1 (-1) h
def pairA (h : ℝ) : ℂ :=
  (cross 1 (-1) h * reverseCross (-1) (-1) h - mechanical 1 (-1) h * optical (-1) (-1) h) / detU h
def pairD (h : ℝ) : ℂ :=
  (mechanical (-1) 1 h * optical 1 (-1) h - reverseCross (-1) 1 h * cross 1 (-1) h) / detU h
def swapB (h : ℝ) : ℂ := -cross 1 (-1) h / detU h
def brightB (h : ℝ) : ℂ := mechanical 1 (-1) h / detU h
def brightD (h : ℝ) : ℂ :=
  (optical (-1) 1 h * mechanical 1 (-1) h - cross (-1) 1 h * reverseCross 1 (-1) h) / detU h

private theorem jet_zero_div {n d : ℝ → ℂ} {nl dl : ℂ}
    (hn0 : n 0 = 0) (hn : HasDerivAt n nl 0)
    (hd0 : d 0 = 1) (hd : HasDerivAt d dl 0) :
    Jet (fun h => n h / d h) 0 nl := by
  refine ⟨by simp [hn0, hd0], ?_⟩
  have hdiv : HasDerivAt (fun h => n h / d h) ((nl * d 0 - n 0 * dl) / (d 0) ^ 2) 0 :=
    hn.fun_div hd (by simp [hd0])
  simpa [hn0, hd0] using hdiv

private theorem jet_sub_mul {f g u v : ℝ → ℂ} {fz gz uz vz fl gl ul vl : ℂ}
    (hf : Jet f fz fl) (hg : Jet g gz gl) (hu : Jet u uz ul) (hv : Jet v vz vl) :
    Jet (fun h => f h * g h - u h * v h) (fz * gz - uz * vz)
      ((fl * gz + fz * gl) - (ul * vz + uz * vl)) := by
  refine ⟨by simp [hf.1, hg.1, hu.1, hv.1], ?_⟩
  have h := (hf.2.fun_mul hg.2).fun_sub (hu.2.fun_mul hv.2)
  simpa [hf.1, hg.1, hu.1, hv.1] using h

private theorem jpair (t : ℝ) :
    Jet (optical (-1) t) 0 (Complex.I * (t : ℂ) * ↑(-alpha)) ∧
    Jet (mechanical (-1) t) 0 (Complex.I * (t : ℂ) * ↑(-alpha)) := by
  have h := jdiag (-1) t
  have e : pulseT/8 * (2 + -1 * (fplus^2)⁻¹ + -1 * (fminus^2)⁻¹) = -alpha := by
    rw [← optical_hessian]
    ring
  dsimp only at h
  rw [e] at h
  simpa using h

private theorem jnumber :
    ∃ l, Jet (optical 1 (-1)) 1 l ∧ Jet (mechanical 1 (-1)) 1 l := by
  have h := jdiag 1 (-1)
  dsimp only at h
  rw [show ((1+1)/2 : ℝ) = 1 by norm_num, Complex.ofReal_one] at h
  exact ⟨_, h⟩

/-- Sections 3 and 5. First derivatives of the incident, exchange and outgoing
Gaussian coefficients obtained by inverting the conjugated number block. -/
theorem pulse_jets :
    Jet pairA 0 (-Complex.I * ↑alpha) ∧ Jet swapB 0 (-Complex.I * ↑beta) ∧
    Jet pairD 0 (-Complex.I * ↑alpha) ∧ Jet brightD 0 (-Complex.I * ↑alpha) ∧
    ContinuousAt brightB 0 ∧ brightB 0 = 1 ∧ ContinuousAt detU 0 ∧ detU 0 = 1 := by
  obtain ⟨l, jO, jM⟩ := jnumber
  obtain ⟨jX, jY⟩ := jcross 1 (-1)
  obtain ⟨_, jV⟩ := jcross (-1) (-1)
  obtain ⟨jI, jJ⟩ := jcross (-1) 1
  obtain ⟨jA, _⟩ := jpair (-1)
  obtain ⟨jB, jC⟩ := jpair 1
  have jDet : Jet detU 1 (l + l) := by
    have h := jet_sub_mul jO jM jX jY
    have heq : (l * 1 + 1 * l - (Complex.I * (-1 : ℝ) * (1 : ℝ) * ↑(-beta) * 0 +
        0 * (Complex.I * (-1 : ℝ) * (1 : ℝ) * ↑(-beta)))) = l + l := by
      push_cast; ring
    rw [heq] at h
    exact ⟨by simpa [detU] using h.1, h.2⟩
  have hd : ContinuousAt detU 0 := jDet.2.continuousAt
  have dn : detU 0 ≠ 0 := by simp [jDet.1]
  have hpA : Jet pairA 0 (-Complex.I * ↑alpha) := by
    have hnum := jet_sub_mul jX jV jM jA
    have hq := jet_zero_div (by simpa using hnum.1) hnum.2 jDet.1 jDet.2
    refine ⟨hq.1, ?_⟩
    have heq : (Complex.I * (-1 : ℝ) * (1 : ℝ) * ↑(-beta) * 0 + 0 * (Complex.I * (-1 : ℝ) * (-1 : ℝ) * ↑(-beta)) -
        (l * 0 + 1 * (Complex.I * (-1 : ℝ) * ↑(-alpha)))) = -Complex.I * ↑alpha := by
      push_cast; ring
    rw [heq] at hq
    exact hq.2
  have hpB : Jet swapB 0 (-Complex.I * ↑beta) := by
    have hneg : HasDerivAt (fun h => -cross 1 (-1) h) (-(Complex.I * (-1 : ℝ) * (1 : ℝ) * ↑(-beta))) 0 := jX.2.neg
    have hq := jet_zero_div (by simp [jX.1]) hneg jDet.1 jDet.2
    refine ⟨hq.1, ?_⟩
    have heq : -(Complex.I * (-1 : ℝ) * (1 : ℝ) * ↑(-beta)) = -Complex.I * ↑beta := by
      push_cast; ring
    rw [heq] at hq
    exact hq.2
  have hpD : Jet pairD 0 (-Complex.I * ↑alpha) := by
    have hnum := jet_sub_mul jC jO jJ jX
    have hq := jet_zero_div (by simpa using hnum.1) hnum.2 jDet.1 jDet.2
    refine ⟨hq.1, ?_⟩
    have heq : (Complex.I * (1 : ℝ) * ↑(-alpha) * 1 + 0 * l -
        (Complex.I * (1 : ℝ) * (-1 : ℝ) * ↑(-beta) * 0 + 0 * (Complex.I * (-1 : ℝ) * (1 : ℝ) * ↑(-beta)))) =
        -Complex.I * ↑alpha := by
      push_cast; ring
    rw [heq] at hq
    exact hq.2
  have hbD : Jet brightD 0 (-Complex.I * ↑alpha) := by
    have hnum := jet_sub_mul jB jM jI jY
    have hq := jet_zero_div (by simpa using hnum.1) hnum.2 jDet.1 jDet.2
    refine ⟨hq.1, ?_⟩
    have heq : (Complex.I * (1 : ℝ) * ↑(-alpha) * 1 + 0 * l -
        (Complex.I * (1 : ℝ) * (-1 : ℝ) * ↑(-beta) * 0 + 0 * (Complex.I * (-1 : ℝ) * (1 : ℝ) * ↑(-beta)))) =
        -Complex.I * ↑alpha := by
      push_cast; ring
    rw [heq] at hq
    exact hq.2
  refine ⟨hpA, hpB, hpD, hbD, jM.2.continuousAt.div hd dn, by simp [brightB, jM.1, jDet.1], hd, jDet.1⟩

private theorem slopeJet {f : ℝ → ℂ} {l : ℂ} (h : Jet f 0 l) :
    Tendsto (fun x : ℝ => f x / (x : ℂ)) (𝓝[>] 0) (𝓝 l) := by
  have t := h.2.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  simpa only [zero_add, h.1, sub_zero, Complex.real_smul, Complex.ofReal_inv,
    div_eq_inv_mul] using t

/-- Section 2. Real positive representative of the vacuum prefactor modulo phase. -/
def pref (h : ℝ) : ℂ := ↑(Real.sqrt ‖detU h‖)⁻¹

/-- Sections 3 and 5. The spectral pulse gives the vacuum obstruction, a unit
bright limit and strict dark root separation at every small fixed positive h. -/
theorem spectral_endpoints :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), pref h ≠ 0 ∧ pairA h ≠ 0 ∧
      (¬ ∃ L, Tendsto (weight (vacuum (pairA h) (pref h))) atTop (𝓝 L)) ∧
      Tendsto (weight (fun N => pref h * brightCorrection
        (diagonal (pairA h) (brightB h - 1) (brightD h)) N)) atTop (𝓝 1) ∧
      ∀ S : ℂ, S^2 = pairA h * pairD h → ‖swapB h + S‖ ≠ ‖swapB h - S‖ := by
  obtain ⟨a,b,c,g,u,u0,t,t0⟩ := pulse_jets
  have p : ContinuousAt pref 0 := by
    unfold pref
    exact Complex.continuous_ofReal.continuousAt.comp
      (t.norm.sqrt.inv₀ (by simp [t0]))
  have p0 : pref 0 ≠ 0 := by simp [pref,t0]
  have r := (a.2.continuousAt.mul g.2.continuousAt).norm.sqrt.add
    (u.sub (continuousAt_const (y := (1 : ℂ)))).norm
  have r0 : Real.sqrt ‖pairA 0 * brightD 0‖ + ‖brightB 0 - 1‖ < 1/4 := by
    norm_num [a.1,u0]
  filter_upwards [pair_eventually_nonzero _ (slopeJet a),
    (p.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne p0,
    (r.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds r0),
    dark_gap _ _ _ (slopeJet a) (slopeJet b) (slopeJet c)] with h ha hp hr hd
  exact ⟨hp,ha,vacuum_nonconvergence _ _ ha hp,bright_diagonal_limit _ _ _ _ hp
    (le_of_lt hr),hd⟩

end P038Cert
