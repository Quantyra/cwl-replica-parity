import Assembly
import MixedDerivative

/-! Scope — §§2,4,6. Conversion [5] supplies phase-fixed kernel data
on symplectic maps. SNConversion also identifies the full three-label
coherent function, including the outgoing cross term. Fock readout uses
Bargmann derivatives divided by square roots of factorials. These physical
identifications are external, the mixed derivatives and limits are proved.
Pulse perturbations here vary duration alone. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Filter Topology Finset MvPolynomial

/-- §§2,6. Symplecticity throughout and beyond the pulse. -/
theorem timed_symplectic {h : ℝ} (hh : Stable h) (t : ℝ) (x y : PhasePoint) :
    symp (spectralFlow h t x) (spectralFlow h t y) = symp x y := by
  let f := fun s => symp (spectralFlow h s x) (spectralFlow h s y)
  have df (s : ℝ) : HasDerivAt f 0 s := by
    obtain ⟨a,b,c,g⟩ := moving hh x s
    obtain ⟨i,j,k,l⟩ := moving hh y s
    convert (((a.mul k).add (b.mul l)).sub (c.mul i)).sub (g.mul j) using 1 <;> try rfl
    ring
  have eq (a b : ℝ) (hab : a < b) : f b = f a := by
    obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab
      (fun s _ => (df s).continuousAt.continuousWithinAt) (fun s _ => df s)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr hab.ne'))
  have e : f t = f 0 := by
    rcases lt_trichotomy t 0 with a|a|a
    · exact (eq _ _ a).symm
    · rw [a]
    · exact eq _ _ a
  simpa only [f,flow_zero] using e

private theorem stableZero : Stable 0 := stable_near.self_of_nhds

def readTime (r : Reader) (h t : ℝ) := r h (spectralFlow h t)

def threeKernel (g : KernelData) (E x y z : ℂ) :=
  g.C * Complex.exp (g.A/2*x*x + g.Bo*x*y + g.B*x*z + g.Do/2*y*y + E*y*z + g.D/2*z*z)

abbrev Coherent := (PhasePoint → PhasePoint) → ℂ → ℂ → ℂ → ℂ

def SNConversion (r : Reader) (K : Coherent) := Conversion r ∧
  ∀ M, (∀ x y, symp (M x) (M y) = symp x y) → K M = threeKernel (r 0 M) (outputCross M)

/-- §2. Canonical formula witness for the three-label conversion interface. -/
theorem sn_conversion_witness :
    SNConversion gaussianOf (fun M => threeKernel (gaussianOf 0 M) (outputCross M)) :=
  ⟨conversion_witness, fun _ _ => rfl⟩

def incident {a b : ℕ} (i : Fin (1+a+b)) : ℂ := if i.val = 0 then 1 else 0
def optic {a b : ℕ} (i : Fin (1+a+b)) : ℂ :=
  if i.val = 0 then 0 else if i.val ≤ a then 1 else 0
def mirror {a b : ℕ} (i : Fin (1+a+b)) : ℂ := if i.val ≤ a then 0 else 1

def pull (a b : ℕ) (K : ℂ → ℂ → ℂ → ℂ) (x : Fin (1+a+b) → ℂ) :=
  K (∑ i, incident i*x i) (∑ i, optic i*x i) (∑ i, mirror i*x i)

def fockRead (K : ℂ → ℂ → ℂ → ℂ) (a b : ℕ) :=
  mixed univ.toList (pull a b K) / Real.sqrt (a.factorial * (b.factorial:ℝ))

def slotMatrix (g : KernelData) (E : ℂ) (a b : ℕ) (i j : Fin (1+a+b)) :=
      g.A*incident i*incident j + g.Bo*incident i*optic j + g.Bo*optic i*incident j +
      g.B*incident i*mirror j + g.B*mirror i*incident j + g.Do*optic i*optic j +
      E*optic i*mirror j + E*mirror i*optic j + g.D*mirror i*mirror j

private theorem pull_eq (g : KernelData) (E : ℂ) (a b : ℕ) :
    pull a b (threeKernel g E) =
    fun x => g.C * Complex.exp (eval x (quadratic (slotMatrix g E a b))) := by
  funext x
  unfold pull threeKernel
  apply congrArg (g.C * ·)
  apply congrArg Complex.exp
  have pair (u v : Fin (1+a+b) → ℂ) (c : ℂ) :
      (∑ i, ∑ j, c*u i*v j/2*x i*x j) = c/2*(∑ i, u i*x i)*(∑ i, v i*x i) := by
    rw [sum_comm]
    simp only [sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp only [quadratic,map_sum,map_mul,eval_C,eval_X,slotMatrix,add_div,add_mul,sum_add_distrib,pair]
  ring

/-- §2. The full Fock readout and centered SN equation along the
unrestricted spectral flow. -/
theorem physical_sn_spectral_flow {r : Reader} {K : Coherent} (rule : SNConversion r K)
    (h : ℝ) (x : PhasePoint) (t : ℝ) :
    let ψ := fockRead (K (spectralFlow 0 t))
    (∀ a b, ψ a b = polarized (snSlots t a b) (timedKernel 0 t).C (1+a+b) /
      Real.sqrt (a.factorial * (b.factorial:ℝ))) ∧ ladderMean ψ = 0 ∧
    let y := spectralFlow 0 t x
    HasDerivAt (fun s => (spectralFlow 0 s x).2.2.2)
      (-(d*y.1+y.2.1-2*h*(Real.sqrt 2*(ladderMean ψ).re))) t := by
  have sy := timed_symplectic stableZero t
  have e : fockRead (K (spectralFlow 0 t)) = snState t := by
    rw [rule.2 _ sy,rule.1.2 _ sy]
    funext a b
    change fockRead (threeKernel (timedKernel 0 t) _) a b = _
    have m : slotMatrix (timedKernel 0 t) (outputCross (spectralFlow 0 t)) a b =
        snSlots t a b := by
      funext i j
      unfold slotMatrix incident optic mirror snSlots
      dsimp only
      split_ifs <;> first | omega | ring
    rw [fockRead,pull_eq,polarized_derivative,m]
    rfl
  dsimp only
  rw [e]
  exact ⟨fun _ _ => rfl,sn_spectral_flow h x t⟩

set_option maxHeartbeats 600000 in
/-- §6. Both physical prefactors, the even limit and all-integer failure
throughout a duration neighborhood at each sufficiently small fixed shift. -/
theorem physical_duration_stability {r : Reader} (rule : Conversion r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 pulseT,
      let g := readTime r h t
      let z := readTime r 0 t
      let v := changed g.A z.A g.C z.C
      g.C ≠ 0 ∧ z.C ≠ 0 ∧ 0 < ‖z.C‖^2 * ‖g.A-z.A‖ / Real.exp 1 ∧
      Tendsto (fun m => weight v (2*m)) atTop (𝓝 (‖z.C‖^2 * ‖g.A-z.A‖ / Real.exp 1)) ∧
      ¬ ∃ L, Tendsto (weight v) atTop (𝓝 L) := by
  have dz := pulse_jets.2.2.2.2.2.2.2
  have dt := pulse_jets.2.2.2.2.2.2.1
  filter_upwards [duration_stability,rule.1,stable_near.filter_mono nhdsWithin_le_nhds,
    spectral_endpoints,
    (dt.tendsto.eventually_ne (show detU 0 ≠ 0 by simp [dz])).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with h nv ident hh ep hd hl
  have hs : scaleM h ≠ 0 := by
    have : 0 < 1-2*h := by linarith
    unfold scaleM
    positivity
  have z : scaleM 0 ≠ 0 := by simp [scaleM]
  obtain ⟨a,c⟩ := timedContinuity h hs hd
  obtain ⟨b,f⟩ := timedContinuity 0 z (by simp [dz])
  have ne : (timedKernel h pulseT).A ≠ (timedKernel 0 pulseT).A := by
    simpa only [timedKernel,terminal_kernel hs,terminal_kernel z,spectralData,pulse_jets.1.1]
      using ep.2.1
  have hc : (timedKernel h pulseT).C ≠ 0 := by
    simpa only [timedKernel,terminal_kernel hs,spectralData] using ep.1
  have hf : (timedKernel 0 pulseT).C ≠ 0 := by
    simp [timedKernel,terminal_kernel z,spectralData,pref,dz]
  filter_upwards [nv,c.tendsto.eventually_ne hc,f.tendsto.eventually_ne hf,
    (a.sub b).tendsto.eventually_ne (sub_ne_zero.mpr ne)] with t fail ct ft diff
  have eq : readTime r h t = timedKernel h t := ident _ (timed_symplectic hh t)
  have ez : readTime r 0 t = timedKernel 0 t := rule.2 _ (timed_symplectic stableZero t)
  dsimp only
  rw [eq,ez]
  refine ⟨ct,ft,?_,changed_limit _ _ _ _ ct ft,fail⟩
  exact div_pos (mul_pos (pow_pos (norm_pos_iff.mpr ft) _) (norm_pos_iff.mpr diff))
    (Real.exp_pos _)

/-- §6. The analytic perturbed vacuum amplitude in the original labels. -/
def durationVacuum (g z : KernelData) (n : ℕ) :=
  mixed (univ : Finset (Fin n)).toList
    (fun x => prefactor g z n * Complex.exp
      (z.A/2 * (∑ i, x i^2) + (g.A-z.A)/(2*n) * (∑ i, x i)^2))

/-- §6. Extraction of the perturbed analytic endpoint for every size. -/
theorem duration_vacuum_readout (g z : KernelData) :
    durationVacuum g z = changed g.A z.A g.C z.C := by
  funext n
  exact analytic_changed n g.A z.A g.C z.C

/-- §6. The perturbed vacuum derivative comes from the collective and
relative Gaussian tensor factors with each outgoing label set to zero. -/
theorem duration_vacuum_tensor {n : ℕ} (R : LabelFrame n) (g z : KernelData) :
    mixed univ.toList
      (fun x => modeKernel g.C g.A 0 0 (normalizedLabel x) 0 *
        ∏ j, modeKernel z.C z.A 0 0 (R.row x j) 0) = durationVacuum g z n := by
  unfold durationVacuum
  congr 1
  funext x
  have e := tensor_kernel R x (0 : Fin n → ℂ) g.C g.A 0 0 1 z.C z.A 0 0
  have z0 : normalizedLabel (0 : Fin n → ℂ) = 0 := by simp [normalizedLabel]
  have rx (j : Fin (n-1)) :
      modeKernel z.C z.A 0 0 (R.row x j) (R.row (0 : Fin n → ℂ) j) =
        modeKernel z.C z.A 0 0 (R.row x j) 0 := by simp [modeKernel]
  simp only [z0,mul_zero,rx] at e
  rw [e]
  unfold prefactor
  congr 2
  simp only [pairExponent,relativeExponent,zero_mul,add_zero,complement]
  unfold uniform
  simp only [pow_two]
  ring

/-- §6. The even limit and all-integer obstruction for derivatives of the
perturbed analytic Gaussian in the physically instantiated duration family. -/
theorem analytic_duration_stability {r : Reader} (rule : Conversion r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 pulseT,
      let g := readTime r h t
      let z := readTime r 0 t
      let v := durationVacuum g z
      g.C ≠ 0 ∧ z.C ≠ 0 ∧ 0 < ‖z.C‖^2 * ‖g.A-z.A‖ / Real.exp 1 ∧
      Tendsto (fun m => weight v (2*m)) atTop (𝓝 (‖z.C‖^2 * ‖g.A-z.A‖ / Real.exp 1)) ∧
      ¬ ∃ L, Tendsto (weight v) atTop (𝓝 L) := by
  simpa only [duration_vacuum_readout] using physical_duration_stability rule

-- Here the middle label is incoming mechanical, the last outgoing
-- mechanical. The outgoing optical label is fixed at zero.
def towerKernel (h : ℝ) (M : PhasePoint → PhasePoint) :=
  let g := gaussianOf h M
  let a := bog (aaBlock M) 1 1
  let b := bog (amBlock M) 1 (scaleM h)
  let c := bog (maBlock M) (scaleM h) 1
  let m := bog (mmBlock M) (scaleM h) (scaleM h)
  let Δ := a 1 (-1)*m 1 (-1) - b 1 (-1)*c 1 (-1)
  let pm := (c 1 (-1)*b (-1) (-1) - a 1 (-1)*m (-1) (-1))/Δ
  let px := (b 1 (-1)*m (-1) (-1) - m 1 (-1)*b (-1) (-1))/Δ
  threeKernel ⟨g.A,g.B,g.D,px,pm,g.C⟩ (a 1 (-1)/Δ)

private theorem even_entry (g : KernelData) (E : ℂ) (i j : ℕ) :
    fockRead (threeKernel g E) (2*i) (2*j) = 0 := by
  rw [fockRead,pull_eq,polarized_derivative,odd_gaussian _ _ _ ⟨i+j,by omega⟩,zero_div]

/-- §4. Canonical formula witness for the tower conversion interface. -/
theorem tower_conversion_witness (h : ℝ) :
    ∃ K : Coherent, ∀ M, (∀ x y, symp (M x) (M y) = symp x y) → K M = towerKernel h M :=
  ⟨towerKernel h, fun _ _ => rfl⟩

/-- §4. Parity tower for the bilinear propagator via its actual even-state
Fock overlap. No parity assumption or restriction on later sectors. -/
theorem bilinear_tower {h : ℝ} (hh : Stable h) (t : ℝ) (K : Coherent)
    (conversion : ∀ M, (∀ x y, symp (M x) (M y) = symp x y) → K M = towerKernel h M)
    (u v : ℕ → ℂ) (L : ℕ → ℂ)
    (first : L 1 = ∑' i, ∑' j, u i * star (v j) *
      fockRead (K (spectralFlow h t)) (2*i) (2*j))
    (N : ℕ) (hn : 0 < N) (z : ℂ) (p : ℝ) (hp : 0 < p) :
    ‖z * tower L N‖ ^ p = 0 := by
  apply normalized_tower_zero L _ N hn z p hp
  rw [first,conversion _ (timed_symplectic hh t)]
  simp only [towerKernel,even_entry,mul_zero,tsum_zero]
end P038Cert
