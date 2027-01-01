import Adjustable
import Trajectories

/-! Scope — §6. Joint neighborhoods of rectangular pulse strength and
duration at fixed shift and reference frequency. The only readout input
is the same symplectic Gaussian conversion [5] as at exact return. -/
set_option Elab.async false
noncomputable section
open Filter Topology
namespace P038Cert.Adjustable

abbrev Settings := ℝ × ℝ
def nominal : Settings := (d,pulseT)
def propagate (h : ℝ) (p : Settings) := spectralFlow p.1 h p.2
def dataAt (h : ℝ) (p : Settings) := gaussianOf h (propagate h p)

private theorem nearby {h : ℝ} (hh : P038Cert.Stable h) :
    ∀ᶠ p in 𝓝 nominal, Stable p.1 h := by
  have c : Continuous (fun p : Settings => 1-h-radius p.1 h) := by
    unfold radius
    fun_prop
  exact (continuous_fst.continuousAt.eventually
    (lt_mem_nhds (show 0 < nominal.1 by norm_num [nominal,d]))).and
    (c.continuousAt.eventually (lt_mem_nhds (show 0 < 1-h-radius nominal.1 h from hh)))

set_option maxHeartbeats 800000 in
/-- §6. Joint continuity of the four quadratures for each initial state. -/
theorem continuous_propagate {h : ℝ} (hh : P038Cert.Stable h) (x : PhasePoint) :
    ContinuousAt (fun p => propagate h p x) nominal := by
  have hr : radius nominal.1 h ≠ 0 := by
    have hd : 0 < nominal.1 := by norm_num [nominal,d]
    unfold radius
    positivity
  have ep := (eigen nominal.1 1 h (.inl rfl) ((stable_nominal h).2 hh)).1
  have em := (eigen nominal.1 (-1) h (.inr rfl) ((stable_nominal h).2 hh)).1
  unfold freq radius at ep em
  unfold radius at hr
  unfold propagate spectralFlow row component rotQ rotP oa om mm proj freq radius
  fun_prop (disch := assumption)

set_option maxHeartbeats 600000 in
/-- §6. Both vacuum coefficients are continuous in strength and duration. -/
theorem continuous_data (h : ℝ) (hh : P038Cert.Stable h)
    (hs : scaleM h ≠ 0) (hd : detU h ≠ 0) :
    ContinuousAt (fun p => (dataAt h p).A) nominal ∧
    ContinuousAt (fun p => (dataAt h p).C) nominal := by
  have flow := continuous_propagate hh
  have cb (q p : PhasePoint → ℝ) (hq : Continuous q) (hp : Continuous p)
      (u v : PhasePoint) (x y e t : ℝ) :
      ContinuousAt (fun s => bog (sample (propagate h s) q p u v) x y e t) nominal := by
    simp only [bog,sample]
    fun_prop
  have ca (e t : ℝ) : ContinuousAt
      (fun s => bog (aaBlock (propagate h s)) 1 1 e t) nominal :=
    cb _ _ (by fun_prop) (by fun_prop) _ _ _ _ _ _
  have cm : ContinuousAt
      (fun s => bog (mmBlock (propagate h s)) (scaleM h) (scaleM h) 1 (-1)) nominal :=
    cb _ _ (by fun_prop) (by fun_prop) _ _ _ _ _ _
  have cx : ContinuousAt
      (fun s => bog (amBlock (propagate h s)) 1 (scaleM h) 1 (-1)) nominal :=
    cb _ _ (by fun_prop) (by fun_prop) _ _ _ _ _ _
  have cy (e : ℝ) : ContinuousAt
      (fun s => bog (maBlock (propagate h s)) (scaleM h) 1 e (-1)) nominal :=
    cb _ _ (by fun_prop) (by fun_prop) _ _ _ _ _ _
  have d₀ := ((ca 1 (-1)).mul cm).sub (cx.mul (cy 1))
  obtain ⟨a,b,c,m⟩ := terminal_bog hs 1 (-1)
  have det_ne : bog (aaBlock (P038Cert.spectralFlow h pulseT)) 1 1 1 (-1) *
      bog (mmBlock (P038Cert.spectralFlow h pulseT)) (scaleM h) (scaleM h) 1 (-1) -
      bog (amBlock (P038Cert.spectralFlow h pulseT)) 1 (scaleM h) 1 (-1) *
      bog (maBlock (P038Cert.spectralFlow h pulseT)) (scaleM h) 1 1 (-1) ≠ 0 := by
    rw [a,b,c,m]
    exact hd
  constructor
  · exact ((cx.mul (cy (-1))).sub (cm.mul (ca (-1) (-1)))).div d₀ det_ne
  · exact Complex.continuous_ofReal.continuousAt.comp
      (d₀.norm.sqrt.inv₀ (Real.sqrt_pos.mpr (norm_pos_iff.mpr det_ne)).ne')

set_option maxHeartbeats 600000 in
/-- §6. Both physical prefactors, the even limit and all-integer failure
throughout a joint strength and duration neighborhood at each sufficiently small fixed shift. -/
theorem joint_stability {r : Reader} (rule : Conversion r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 nominal,
      let g := r h (propagate h p)
      let z := r 0 (propagate 0 p)
      let v := durationVacuum g z
      g.C ≠ 0 ∧ z.C ≠ 0 ∧ 0 < ‖z.C‖^2 * ‖g.A-z.A‖ / Real.exp 1 ∧
      Tendsto (fun m => weight v (2*m)) atTop (𝓝 (‖z.C‖^2 * ‖g.A-z.A‖ / Real.exp 1)) ∧
      ¬ ∃ L, Tendsto (weight v) atTop (𝓝 L) := by
  have dz := pulse_jets.2.2.2.2.2.2.2
  have dt := pulse_jets.2.2.2.2.2.2.1
  filter_upwards [rule.1,stable_near.filter_mono nhdsWithin_le_nhds,
    spectral_endpoints,
    (dt.tendsto.eventually_ne (show detU 0 ≠ 0 by simp [dz])).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with h ident hh ep hd hl
  have hs : scaleM h ≠ 0 := by
    have : 0 < 1-2*h := by linarith
    unfold scaleM
    positivity
  have z : scaleM 0 ≠ 0 := by simp [scaleM]
  have hz : P038Cert.Stable 0 := stable_near.self_of_nhds
  obtain ⟨a,c⟩ := continuous_data h hh hs hd
  obtain ⟨b,f⟩ := continuous_data 0 hz z (by simp [dz])
  have ne : (dataAt h nominal).A ≠ (dataAt 0 nominal).A := by
    simpa only [dataAt,propagate,nominal,spectralFlow_nominal,terminal_kernel hs,terminal_kernel z,spectralData,pulse_jets.1.1]
      using ep.2.1
  have hc : (dataAt h nominal).C ≠ 0 := by
    simpa only [dataAt,propagate,nominal,spectralFlow_nominal,terminal_kernel hs,spectralData] using ep.1
  have hf : (dataAt 0 nominal).C ≠ 0 := by
    simp [dataAt,propagate,nominal,spectralFlow_nominal,terminal_kernel z,spectralData,pref,dz]
  have nv := stable_pulse _ _ _ _ _ a b c f ne hc hf
  filter_upwards [nv,nearby hh,nearby hz,c.tendsto.eventually_ne hc,f.tendsto.eventually_ne hf,
    (a.sub b).tendsto.eventually_ne (sub_ne_zero.mpr ne)] with p fail sh sz ct ft diff
  have eq : r h (propagate h p) = dataAt h p := ident _ (timed_symplectic p.1 sh p.2)
  have ez : r 0 (propagate 0 p) = dataAt 0 p := rule.2 _ (timed_symplectic p.1 sz p.2)
  dsimp only
  rw [eq,ez,duration_vacuum_readout]
  refine ⟨ct,ft,?_,changed_limit _ _ _ _ ct ft,fail⟩
  exact div_pos (mul_pos (pow_pos (norm_pos_iff.mpr ft) _) (norm_pos_iff.mpr diff))
    (Real.exp_pos _)

end P038Cert.Adjustable
