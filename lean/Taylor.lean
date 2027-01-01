import DarkLimit
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Scope — Sections 2, 3 and 5. Analytic regularity and Taylor errors
for the spectral Gaussian parameters. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Filter Topology ContDiff Asymptotics
namespace P038Cert
private theorem smoothMode (s : ℝ) (hs : 0 < 1+s*d) (u v w : ℝ → ℝ)
    (hu : ContDiffAt ℝ ω u 0) (hv : ContDiffAt ℝ ω v 0) (hw : ContDiffAt ℝ ω w 0) :
    ContDiffAt ℝ ω (block s u v w) 0 := by
  have r : ContDiffAt ℝ ω radius 0 := by
    unfold radius
    apply ContDiffAt.sqrt
    · fun_prop
    · norm_num [d]
  have r0 : radius 0 = d := by simp [radius,Real.sqrt_sq (show 0 ≤ d by norm_num [d])]
  have f : ContDiffAt ℝ ω (freq s) 0 := by
    unfold freq
    apply ContDiffAt.sqrt
    · fun_prop
    · simpa [r0] using hs.ne'
  have f0 : freq s 0 ≠ 0 := by simpa [freq,r0] using (Real.sqrt_pos.mpr hs).ne'
  unfold block
  fun_prop (disch := assumption)

/-- §§2–3. Analyticity of each scaled number or pair block entry. -/
theorem smoothEntry (δ : ℝ) (v x y : ℝ → ℝ) (e t : ℝ)
    (hv : ContDiffAt ℝ ω v 0) (hx : ContDiffAt ℝ ω x 0) (hy : ContDiffAt ℝ ω y 0)
    (xx : x 0 ≠ 0) (yy : y 0 ≠ 0) : ContDiffAt ℝ ω (entry δ v x y e t) 0 := by
  have r : ContDiffAt ℝ ω radius 0 := by
    unfold radius
    apply ContDiffAt.sqrt
    · fun_prop
    · norm_num [d]
  have rr : radius 0 ≠ 0 := by norm_num [radius,d]
  have lift (f : ℝ → ℝ) (h : ContDiffAt ℝ ω f 0) :
      ContDiffAt ℝ ω (fun z => (f z:ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 h
  unfold entry
  refine (contDiffAt_const.add (lift _ ?_)).add (contDiffAt_const.mul (lift _ ?_))
  all_goals
    unfold both
    apply ContDiffAt.add
    all_goals
      apply smoothMode _ (by norm_num [d])
      all_goals
        try unfold cc
        try unfold ff
        try unfold kk
        try unfold proj
        try unfold zeroRow
        fun_prop (disch := first | assumption | positivity | norm_num)


/-- Sections 3 and 5. The spectral coefficients are analytic at return. -/
theorem regularity : AnalyticAt ℝ pairA 0 ∧ AnalyticAt ℝ swapB 0 ∧ AnalyticAt ℝ pairD 0 := by
  have m : ContDiffAt ℝ ω scaleM 0 := by
    unfold scaleM
    fun_prop (disch := norm_num)
  have o (e t : ℝ) : ContDiffAt ℝ ω (optical e t) 0 :=
    smoothEntry _ _ _ _ _ _ contDiffAt_id contDiffAt_const contDiffAt_const one_ne_zero one_ne_zero
  have a (e t : ℝ) : ContDiffAt ℝ ω (mechanical e t) 0 :=
    smoothEntry _ _ _ _ _ _ (by fun_prop) m m (by simp [scaleM]) (by simp [scaleM])
  have b (e t : ℝ) : ContDiffAt ℝ ω (cross e t) 0 :=
    smoothEntry _ _ _ _ _ _ contDiffAt_const contDiffAt_const m one_ne_zero (by simp [scaleM])
  have c (e t : ℝ) : ContDiffAt ℝ ω (reverseCross e t) 0 :=
    smoothEntry _ _ _ _ _ _ contDiffAt_const m contDiffAt_const (by simp [scaleM]) one_ne_zero
  have det : ContDiffAt ℝ ω detU 0 :=
    ((o _ _).mul (a _ _)).sub ((b _ _).mul (c _ _))
  have nz : detU 0 ≠ 0 := by rw [pulse_jets.2.2.2.2.2.2.2]; exact one_ne_zero
  exact ⟨((((b _ _).mul (c _ _)).sub ((a _ _).mul (o _ _))).analyticAt.div det.analyticAt nz),
    ((b _ _).neg.analyticAt.div det.analyticAt nz),
    ((((a _ _).mul (o _ _)).sub ((c _ _).mul (b _ _))).analyticAt.div det.analyticAt nz)⟩

/-- §§2,5. Phase-fixed prefactor and bright corrections. -/
theorem pref_regular : AnalyticAt ℝ pref 0 ∧ (∀ᶠ h in 𝓝 (0:ℝ), pref h ≠ 0) ∧
    (fun h => brightB h - 1) =O[𝓝 0] (fun h : ℝ => h) ∧
    brightD =O[𝓝 0] (fun h : ℝ => h) := by
  have m : ContDiffAt ℝ ω scaleM 0 := by
    unfold scaleM
    fun_prop (disch := norm_num)
  have o (e t : ℝ) : ContDiffAt ℝ ω (optical e t) 0 :=
    smoothEntry _ _ _ _ _ _ contDiffAt_id contDiffAt_const contDiffAt_const one_ne_zero one_ne_zero
  have a (e t : ℝ) : ContDiffAt ℝ ω (mechanical e t) 0 :=
    smoothEntry _ _ _ _ _ _ (by fun_prop) m m (by simp [scaleM]) (by simp [scaleM])
  have b (e t : ℝ) : ContDiffAt ℝ ω (cross e t) 0 :=
    smoothEntry _ _ _ _ _ _ contDiffAt_const contDiffAt_const m one_ne_zero (by simp [scaleM])
  have c (e t : ℝ) : ContDiffAt ℝ ω (reverseCross e t) 0 :=
    smoothEntry _ _ _ _ _ _ contDiffAt_const m contDiffAt_const (by simp [scaleM]) one_ne_zero
  have det : ContDiffAt ℝ ω detU 0 :=
    ((o _ _).mul (a _ _)).sub ((b _ _).mul (c _ _))
  have nz : detU 0 ≠ 0 := by rw [pulse_jets.2.2.2.2.2.2.2]; exact one_ne_zero

  have dz := pulse_jets.2.2.2.2.2.2.2
  have sn : ContDiffAt ℝ ω (fun h => ‖detU h‖) 0 := by
    simp only [Complex.norm_def,Complex.normSq_apply]
    apply ContDiffAt.sqrt
    · have x := Complex.reCLM.contDiff.contDiffAt.comp 0 det
      have y := Complex.imCLM.contDiff.contDiffAt.comp 0 det
      exact (x.mul x).add (y.mul y)
    · simp [dz]
  have p : AnalyticAt ℝ pref 0 :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      ((sn.sqrt (by simp [dz])).inv (by simp [dz]))).analyticAt
  have db : DifferentiableAt ℝ brightB 0 :=
    (a _ _).analyticAt.differentiableAt.div det.analyticAt.differentiableAt nz
  refine ⟨p,p.continuousAt.eventually_ne (by simp [pref,dz]),?_,?_⟩
  · simpa only [pulse_jets.2.2.2.2.2.1,sub_zero] using db.isBigO_sub
  · simpa only [pulse_jets.2.2.2.1.1,sub_zero] using
      pulse_jets.2.2.2.1.2.differentiableAt.isBigO_sub

def Expansion (f : ℝ → ℂ) (z : ℂ) :=
  (fun h : ℝ => f h - z*h) =O[𝓝 0] (fun h => h^2)

private theorem expandJet {f : ℝ → ℂ} {z : ℂ} (a : AnalyticAt ℝ f 0) (j : Jet f 0 z) :
    Expansion f z := by
  have t := (a.dslope 0).differentiableAt.isBigO_sub
  have u := Complex.ofRealCLM.differentiableAt (x := (0:ℝ)) |>.isBigO_sub
  have v := u.mul t
  simp only [sub_zero,dslope_same,j.2.deriv,Complex.ofRealCLM_apply,Complex.ofReal_zero] at v
  apply v.congr _ (fun h => (sq h).symm)
  intro h
  have e := sub_smul_dslope f 0 h
  rw [sub_zero,Complex.real_smul,j.1,sub_zero] at e
  rw [mul_sub,e,mul_comm]

/-- Sections 3 and 5. Quadratic remainders in the three coherent jets. -/
theorem spectral_remainders : Expansion pairA (-Complex.I * alpha) ∧
    Expansion swapB (-Complex.I * beta) ∧ Expansion pairD (-Complex.I * alpha) :=
  ⟨expandJet regularity.1 pulse_jets.1, expandJet regularity.2.1 pulse_jets.2.1,
   expandJet regularity.2.2 pulse_jets.2.2.1⟩
end P038Cert
namespace P038Cert
def slopeRoot (h : ℝ) : ℂ :=
  (-Complex.I * alpha) *
  ((dslope pairA 0 h * dslope pairD 0 h / (-Complex.I * alpha)^2) ^ ((2:ℂ)⁻¹))

def major (h : ℝ) := dslope swapB 0 h + slopeRoot h
def minor (h : ℝ) := dslope swapB 0 h - slopeRoot h

private theorem scaledSlope {f : ℝ → ℂ} {z : ℂ} (j : Jet f 0 z) (h : ℝ) :
    (h:ℂ)*dslope f 0 h = f h := by
  simpa only [sub_zero,Complex.real_smul,j.1] using sub_smul_dslope f 0 h

private theorem an : (-Complex.I * (alpha:ℂ))^2 ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (by exact_mod_cast alpha_pos.ne'))

private theorem root_sq (h : ℝ) : ((h:ℂ)*slopeRoot h)^2 = pairA h*pairD h := by
  unfold slopeRoot
  rw [mul_pow,mul_pow,← Complex.cpow_mul_nat, Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),Complex.cpow_one,
    mul_div_cancel₀ _ an,← scaledSlope pulse_jets.1 h,← scaledSlope pulse_jets.2.2.1 h]
  ring

private theorem rootReg : slopeRoot 0 = -Complex.I * alpha ∧ DifferentiableAt ℝ slopeRoot 0 := by
  let g := fun h => dslope pairA 0 h * dslope pairD 0 h / (-Complex.I * alpha)^2
  have e : g 0 = 1 := by
    simp only [g,dslope_same,pulse_jets.1.2.deriv,pulse_jets.2.2.1.2.deriv,← sq,div_self an]
  have dg : DifferentiableAt ℝ g 0 :=
    (((regularity.1.dslope 0).differentiableAt).mul
      (regularity.2.2.dslope 0).differentiableAt).div_const _
  have dc : DifferentiableAt ℂ (fun z : ℂ => z ^ ((2:ℂ)⁻¹)) (g 0) :=
    (Complex.hasStrictDerivAt_cpow_const (by rw [e]; simp)).hasDerivAt.differentiableAt
  constructor
  · change -Complex.I * alpha * (g 0 ^ ((2:ℂ)⁻¹)) = _
    rw [e,Complex.one_cpow,mul_one]
  · exact differentiableAt_const _ |>.mul ((dc.restrictScalars ℝ).comp 0 dg)

private theorem bpulse : 0 < beta := by unfold beta pulseT d; positivity
private theorem ab : alpha < beta := by
  exact mul_lt_of_lt_one_left bpulse (by norm_num [d])

private theorem major0 : ‖major 0‖ = beta + alpha := by
  rw [major,dslope_same,pulse_jets.2.1.2.deriv,rootReg.1,← mul_add,norm_mul,
      norm_neg,Complex.norm_I,one_mul,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (add_pos bpulse alpha_pos)]

private theorem gapSmall : ∀ᶠ h in 𝓝[>] (0:ℝ), ‖minor h‖ < ‖major h‖ := by
  have t := (regularity.2.1.dslope 0).continuousAt
  have r := rootReg.2.continuousAt
  have m : ‖minor 0‖ = beta-alpha := by
    rw [minor,dslope_same,pulse_jets.2.1.2.deriv,rootReg.1,← mul_sub,norm_mul,
      norm_neg,Complex.norm_I,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ab)]
  have g : ‖minor 0‖ < ‖major 0‖ := by rw [m,major0]; linarith [alpha_pos]
  set mid := (‖minor 0‖ + ‖major 0‖) / 2
  have hm : ‖minor 0‖ < mid := by dsimp [mid]; linarith
  have hM : mid < ‖major 0‖ := by dsimp [mid]; linarith
  have em := (t.sub r).norm.tendsto.eventually (eventually_lt_nhds hm)
  have eM := (t.add r).norm.tendsto.eventually (eventually_gt_nhds hM)
  exact ((em.and eM).mono fun _ hlt => lt_trans hlt.1 hlt.2).filter_mono nhdsWithin_le_nhds

private theorem normError (f : ℝ → ℂ) (hf : DifferentiableAt ℝ f 0) :
    (fun h : ℝ => ‖(h:ℂ)*f h‖ - h*‖f 0‖) =O[𝓝[>] 0] (fun h => h^2) := by
  have b : (fun h => ‖f h‖ - ‖f 0‖) =O[𝓝 (0:ℝ)] (fun h => h) := by
    apply (isBigO_of_le _ (fun h => show ‖‖f h‖ - ‖f 0‖‖ ≤ ‖f h - f 0‖ by
      rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _)).trans
    simpa only [sub_zero] using hf.isBigO_sub
  apply ((isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul b).mono nhdsWithin_le_nhds |>.congr' _
    (Eventually.of_forall fun h => (sq h).symm)
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,mul_sub]

/-- §5. Both inverse-root modulus expansions on the physical side. -/
theorem root_expansions :
    (fun h : ℝ => ‖swapB h + (h:ℂ)*slopeRoot h‖ - h*(beta+alpha)) =O[𝓝[>] 0]
      (fun h => h^2) ∧
    (fun h : ℝ => ‖swapB h - (h:ℂ)*slopeRoot h‖ - h*(beta-alpha)) =O[𝓝[>] 0]
      (fun h => h^2) := by
  have dm := (regularity.2.1.dslope 0).differentiableAt
  have m : ‖minor 0‖ = beta-alpha := by
    rw [minor,dslope_same,pulse_jets.2.1.2.deriv,rootReg.1,← mul_sub,norm_mul,
      norm_neg,Complex.norm_I,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ab)]

  have u := normError major (dm.add rootReg.2)
  have v := normError minor (dm.sub rootReg.2)
  rw [major0] at u
  rw [m] at v
  simpa only [major,minor,mul_add,mul_sub,scaledSlope pulse_jets.2.1] using And.intro u v

def ratioBase (h : ℝ) := scaleM h ^ 2 * ‖major h‖^2 / Real.exp 1^2
def ratio (h : ℝ) := h^2 * ratioBase h

/-- Section 5. The ordered scaled roots for the fixed-shift limit. -/
theorem ordered_roots : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
    ((h:ℂ)*slopeRoot h)^2 = pairA h*pairD h ∧
    (h:ℂ)*dslope swapB 0 h = swapB h ∧ ‖minor h‖ < ‖major h‖ := by
  filter_upwards [gapSmall] with h gap
  exact ⟨root_sq h, scaledSlope pulse_jets.2.1 h, gap⟩

/-- Section 5. Cubic error after the leading quadratic term of the ratio. -/
theorem ratio_expansion :
    (fun h => ratio h - (pulseT*d/(4*Real.exp 1*(1-d)))^2*h^2) =O[𝓝 0]
      (fun h : ℝ => h^3) := by
  have dm : DifferentiableAt ℝ major 0 :=
    (regularity.2.1.dslope 0).differentiableAt.add rootReg.2
  have dn : DifferentiableAt ℝ (fun h => ‖major h‖^2) 0 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have x := Complex.reCLM.differentiableAt.comp 0 dm
    have y := Complex.imCLM.differentiableAt.comp 0 dm
    exact (x.mul x).add (y.mul y)
  have dk : DifferentiableAt ℝ scaleM 0 := by unfold scaleM; fun_prop (disch := norm_num)
  have db : DifferentiableAt ℝ ratioBase 0 := (((dk.pow 2).mul dn).div_const _)
  have e : ratioBase 0 = (pulseT*d/(4*Real.exp 1*(1-d)))^2 := by
    rw [ratioBase,major0]
    have hinv : (Real.exp 2)⁻¹ = (Real.exp 1)⁻¹ ^ 2 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add, pow_two, mul_inv]
    norm_num [scaleM,alpha,beta,d]
    ring_nf
    rw [hinv]
  have t := (isBigO_refl (fun h : ℝ => h^2) (𝓝 0)).mul db.isBigO_sub
  simp only [sub_zero,e] at t
  apply t.congr
  · intro h; unfold ratio; ring
  · intro h; ring
end P038Cert
