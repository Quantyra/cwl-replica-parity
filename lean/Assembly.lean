import Replica
import Selection

/-! Scope — §§2,3,5. Tensor product of the collective Gaussian with the
returned relative propagator. Exponents are written in the original labels.
Taylor contractions below sum the three indices independently.
Conversion is equality with gaussianOf, not a derivation of [5].
The SN and duration calculations here concern its formula at each time.
Physical trajectory identification is supplied separately in Trajectories. -/
-- Keep simultaneous elaboration below the 3 GiB ceiling.
set_option Elab.async false
noncomputable section
open Finset Filter Topology
namespace P038Cert

def pairExponent {n : ℕ} (A B D κ : ℂ) (x y : Fin n → ℂ) :=
  A/2 * uniform x x + B*κ * uniform x y + D/2*κ^2 * uniform y y

def relativeExponent {n : ℕ} (A B D : ℂ) (x y : Fin n → ℂ) :=
  A/2 * (∑ i, remLabel x i * remLabel x i) +
  B * (∑ i, remLabel x i * remLabel y i) +
  D/2 * (∑ i, remLabel y i * remLabel y i)

/-- §§2,5. Joint exponents for both output channels. Optical identity
terms are local, while no relative mechanical exchange survives. -/
theorem assembled_exponents {r : Reader} (rule : Conversion r) {n : ℕ}
    (x y : Fin n → ℂ) (h : ℝ) :
    let g := endpoint r h
    let z := endpoint r 0
    pairExponent g.A g.Bo g.Do 1 x y + relativeExponent z.A z.Bo z.Do x y =
      (∑ i, x i * y i) + pairExponent g.A (g.Bo-1) g.Do 1 x y ∧
    pairExponent g.A g.B g.D (scaleM h) x y + relativeExponent z.A z.B z.D x y =
      pairExponent g.A g.B g.D (scaleM h) x y := by
  dsimp only
  rw [(sn_return rule).1]
  simp only [relativeExponent, pairExponent, complement]
  constructor <;> ring

/-- Independent Taylor indices for the incident, exchange and outgoing
factors. i counts slots consumed by incident pairs. -/
def contract {n : ℕ} (s : Finset (Fin n)) (A B D κ : ℂ) :=
  ∑ i ∈ range (s.card+1), if 2*(i/2)=i then
    ∑ t ∈ range (s.card+1), ∑ l ∈ range (s.card+1),
      ((A/2)^(i/2)/(i/2).factorial * ((D/2)^l/l.factorial) *
      (B^t/t.factorial)) * (κ^s.card/(n:ℂ)^s.card) *
      (takeLabels s (2*(i/2)+t) * takeLabels s (2*l+t)) else 0

/-- §5. No balancing constraint on the Taylor sum is needed. -/
theorem contract_eq {n : ℕ} (s : Finset (Fin n)) (A B D κ : ℂ) :
    contract s A B D κ = occupied s A B D κ := by
  unfold contract occupied
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  split
  · next he =>
    rw [sum_eq_single (s.card-i)]
    · rw [sum_eq_single (i/2)]
      · rw [show 2*(i/2)+(s.card-i) = s.card by omega,← mul_assoc]
      · intro l _ hl
        have z : takeLabels s (2*(i/2)+(s.card-i)) * takeLabels s (2*l+(s.card-i)) = 0 :=
          Classical.byContradiction fun h => hl (balanced s _ _ _ h).1.symm
        rw [z,mul_zero]
      · simp; omega
    · intro t _ ht
      apply sum_eq_zero
      intro l _
      have z : takeLabels s (2*(i/2)+t) * takeLabels s (2*l+t) = 0 := by
        by_contra h
        have := (balanced s _ _ _ h).2
        omega
      rw [z,mul_zero]
    · simp
  · rfl

def mechanicalSector (r : Reader) (h : ℝ) (n : ℕ) :=
  let g := endpoint r h
  prefactor g (endpoint r 0) n *
    contract (univ : Finset (Fin n)) g.A g.B g.D (scaleM h)

def opticalSector (r : Reader) (h : ℝ) (n : ℕ) :=
  let g := endpoint r h
  prefactor g (endpoint r 0) n *
    ∑ s ∈ (univ : Finset (Fin n)).powerset, contract s g.A (g.Bo-1) g.Do 1

/-- §§3,5. Rooted limits of the product-kernel derivatives, at fixed h. -/
theorem sector_limits {r : Reader} (rule : Conversion r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), let g := endpoint r h
      let v := vacProjection g (endpoint r 0)
      (¬ ∃ L, Tendsto (weight v) atTop (𝓝 L)) ∧
      Tendsto (fun k => weight v (2*k)) atTop (𝓝 (‖g.A‖ / Real.exp 1)) ∧
      0 < ‖g.A‖ / Real.exp 1 ∧ 0 < ratio h ∧
      Tendsto (weight (opticalSector r h)) atTop (𝓝 1) ∧
      Tendsto (weight (mechanicalSector r h)) atTop (𝓝 (ratio h)) ∧
      Tendsto (fun n => weight (mechanicalSector r h) n / weight (opticalSector r h) n)
        atTop (𝓝 (ratio h)) := by
  filter_upwards [replica_limits rule,spectral_pulse_endpoints r rule.1] with h rep ep
  obtain ⟨nv,b,m,pos,q,p,_⟩ := rep
  have me : mechanicalSector r h = mechProjection (endpoint r h) (endpoint r 0) h := by
    funext n
    simp [mechanicalSector,mechProjection,contract_eq,(sn_return rule).1]
  have op : opticalSector r h = optProjection (endpoint r h) (endpoint r 0) := by
    funext n
    simp [opticalSector,optProjection,contract_eq,(sn_return rule).1]
  rw [me,op]
  refine ⟨nv,?_,p,pos,b,m,q⟩
  rw [(projections rule (endpoint r h) h).1]
  exact ep.2.1

/-- §2. One optical derivative and arbitrary output occupations. -/
def snComponent (Q : ∀ a b : ℕ, Fin (1+a+b) → Fin (1+a+b) → ℂ)
    (c : ℂ) (a b : ℕ) :=
  polarized (Q a b) c (1+a+b) / Real.sqrt (a.factorial * (b.factorial:ℝ))

/-- §2. The mechanical ladder expectation vanishes term by term at
every time, hence both position and momentum stay centered. -/
theorem centered_SN (Q : ∀ a b : ℕ, Fin (1+a+b) → Fin (1+a+b) → ℂ) (c : ℂ) :
    (∑' a, ∑' b, star (snComponent Q c a b) * Real.sqrt (b+1:ℝ) *
      snComponent Q c a (b+1)) = 0 := by
  have z (a b : ℕ) (h : Odd (1+a+b)) : snComponent Q c a b = 0 := by
    rw [snComponent,odd_gaussian _ _ _ h,zero_div]
  have term (a b : ℕ) : star (snComponent Q c a b) * Real.sqrt (b+1:ℝ) *
      snComponent Q c a (b+1) = 0 := by
    rcases Nat.even_or_odd (1+a+b) with ⟨l,hl⟩ | ho
    · rw [z a (b+1) ⟨l,by omega⟩,mul_zero]
    · simp [z a b ho]
  simp only [term,tsum_zero]

/-- §2. The actual one-line output coefficients for the zero-shift pulse. -/
theorem sn_projections {r : Reader} (rule : Conversion r) :
    ‖opticalSector r 0 1‖^2 = 1 ∧ ‖mechanicalSector r 0 1‖^2 = 0 := by
  have e := (sn_return rule).1
  have a : opticalSector r 0 = optProjection (endpoint r 0) (endpoint r 0) := by
    funext n
    simp [opticalSector,optProjection,contract_eq,e]
  have b : mechanicalSector r 0 = mechProjection (endpoint r 0) (endpoint r 0) 0 := by
    funext n
    simp [mechanicalSector,mechProjection,contract_eq,e]
  obtain ⟨_,m,o⟩ := projections rule (endpoint r 0) 0
  rw [a,b,m,o,e]
  norm_num [KernelData.bright,KernelData.darkPort,dark,brightCorrection,
    diagonal,Finset.sum_range_succ,Nat.centralBinom,scaleM]
end P038Cert

namespace P038Cert

/-- §§2–5. The conversion premise has a canonical witness. -/
theorem conversion_witness : Conversion gaussianOf :=
  ⟨Eventually.of_forall fun _ _ _ => rfl,fun _ _ => rfl⟩

def modeKernel (C A B D x y : ℂ) :=
  C * Complex.exp (A/2*x*x + B*x*y + D/2*y*y)

/-- §2. Relative label maps satisfying the bilinear complement identity
used in the tensor-kernel calculation. -/
structure LabelFrame (n : ℕ) where
  row : (Fin n → ℂ) → Fin (n-1) → ℂ
  parseval : ∀ x y, (∑ j, row x j * row y j) =
    (∑ i, x i*y i) - uniform x y

def normalizedLabel {n : ℕ} (x : Fin n → ℂ) := (∑ i, x i)/(Real.sqrt n:ℂ)

/-- §§2,5. Pullback of the tensor product using the bilinear complement identity.
The mechanical width acts on the collective outgoing coordinate alone. -/
theorem tensor_kernel {n : ℕ} (R : LabelFrame n) (x y : Fin n → ℂ)
    (C A B D κ c a b d₀ : ℂ) :
    modeKernel C A B D (normalizedLabel x) (κ*normalizedLabel y) *
      (∏ j, modeKernel c a b d₀ (R.row x j) (R.row y j)) =
    C*c^(n-1)*Complex.exp (pairExponent A B D κ x y + relativeExponent a b d₀ x y) := by
  have e (u v : Fin n → ℂ) : uniform u v = normalizedLabel u * normalizedLabel v := by
    unfold uniform normalizedLabel
    rw [div_mul_div_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  have p (u v : Fin n → ℂ) :
      ∑ j, R.row u j*R.row v j = ∑ i, remLabel u i*remLabel v i := by
    rw [R.parseval,complement]
  have rel : (∑ j, (a/2*R.row x j*R.row x j + b*R.row x j*R.row y j +
      d₀/2*R.row y j*R.row y j)) = relativeExponent a b d₀ x y := by
    simp only [mul_assoc,sum_add_distrib,← mul_sum,p,relativeExponent]
  unfold modeKernel
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Complex.exp_sum,rel,
    mul_mul_mul_comm,← Complex.exp_add]
  congr 3
  simp only [pairExponent,e]
  ring

/-- §§3,4. The two-line restriction with all other displacements zero.
One reflection changes the quadratic form, ruling out any identical
diagonal product width. Use δ = 2h or δ = 1−ω/Ω respectively. -/
theorem reflection_failure (n : ℕ) (hn : n ≠ 0) (δ : ℝ) (hd : 0 < δ) :
    let form := fun x y : ℝ => x^2+y^2-δ*(x+y)^2/n
    form 1 1 ≠ form (-1) 1 ∧
    ¬ ∃ w : ℝ, ∀ x y, form x y = w*(x^2+y^2) := by
  intro form
  have h : form 1 1 ≠ form (-1) 1 := by
    intro eq
    norm_num [form] at eq
    exact eq.elim hd.ne' hn
  refine ⟨h,?_⟩
  rintro ⟨w,hw⟩
  apply h
  rw [hw,hw]
  ring

/-- §3. The real beam splitter preserves the Hermitian product, hence
number on the two one-particle modes. Its first column gives the witness. -/
theorem beam_splitter (x y z w : ℂ) :
    let u : ℂ := ↑(Real.sqrt (3/4))
    let v : ℂ := ↑(Real.sqrt (1/4))
    star (u*x-v*y)*(u*z-v*w) + star (v*x+u*y)*(v*z+u*w) =
      star x*z + star y*w := by
  have h : (Real.sqrt (3/4):ℂ)^2 + (Real.sqrt (1/4):ℂ)^2 = 1 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  dsimp only
  simp only [star_sub,star_add,star_mul,Complex.star_def,Complex.conj_ofReal]
  linear_combination ((starRingEnd ℂ) x*z + (starRingEnd ℂ) y*w)*h
end P038Cert

namespace P038Cert

def timedKernel (h t : ℝ) := gaussianOf h (spectralFlow h t)

/-- §6. Continuity along the duration coordinate. -/
theorem timedContinuity (h : ℝ) (hs : scaleM h ≠ 0) (hd : detU h ≠ 0) :
    ContinuousAt (fun t => (timedKernel h t).A) pulseT ∧
    ContinuousAt (fun t => (timedKernel h t).C) pulseT := by
  have flow (x : PhasePoint) : Continuous (fun t => spectralFlow h t x) := by
    unfold spectralFlow row component rotQ rotP
    fun_prop
  have cb (q p : PhasePoint → ℝ) (hq : Continuous q) (hp : Continuous p)
      (u v : PhasePoint) (x y e t : ℝ) :
      ContinuousAt (fun s => bog (sample (spectralFlow h s) q p u v) x y e t) pulseT := by
    simp only [bog,sample]
    fun_prop
  have ca (e t : ℝ) : ContinuousAt
      (fun s => bog (aaBlock (spectralFlow h s)) 1 1 e t) pulseT :=
    cb _ _ (by fun_prop) (by fun_prop) _ _ _ _ _ _
  have cm : ContinuousAt
      (fun s => bog (mmBlock (spectralFlow h s)) (scaleM h) (scaleM h) 1 (-1)) pulseT :=
    cb _ _ (by fun_prop) (by fun_prop) _ _ _ _ _ _
  have cx : ContinuousAt
      (fun s => bog (amBlock (spectralFlow h s)) 1 (scaleM h) 1 (-1)) pulseT :=
    cb _ _ (by fun_prop) (by fun_prop) _ _ _ _ _ _
  have cy (e : ℝ) : ContinuousAt
      (fun s => bog (maBlock (spectralFlow h s)) (scaleM h) 1 e (-1)) pulseT :=
    cb _ _ (by fun_prop) (by fun_prop) _ _ _ _ _ _
  have d₀ := ((ca 1 (-1)).mul cm).sub (cx.mul (cy 1))
  obtain ⟨a,b,c,m⟩ := terminal_bog hs 1 (-1)
  have det_ne : bog (aaBlock (spectralFlow h pulseT)) 1 1 1 (-1) *
      bog (mmBlock (spectralFlow h pulseT)) (scaleM h) (scaleM h) 1 (-1) -
      bog (amBlock (spectralFlow h pulseT)) 1 (scaleM h) 1 (-1) *
      bog (maBlock (spectralFlow h pulseT)) (scaleM h) 1 1 (-1) ≠ 0 := by
    rw [a,b,c,m]
    exact hd
  constructor
  · exact ((cx.mul (cy (-1))).sub (cm.mul (ca (-1) (-1)))).div d₀ det_ne
  · exact Complex.continuous_ofReal.continuousAt.comp
      (d₀.norm.sqrt.inv₀ (Real.sqrt_pos.mpr (norm_pos_iff.mpr det_ne)).ne')

/-- §6. Formula-level pulse-duration stability at each small fixed shift. -/
theorem duration_stability : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 pulseT,
    ¬ ∃ L, Tendsto (weight (changed (timedKernel h t).A (timedKernel 0 t).A
      (timedKernel h t).C (timedKernel 0 t).C)) atTop (𝓝 L) := by
  have dz := pulse_jets.2.2.2.2.2.2.2
  have dt := pulse_jets.2.2.2.2.2.2.1
  filter_upwards [spectral_endpoints,
    (dt.tendsto.eventually_ne (show detU 0 ≠ 0 by simp [dz])).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with h ep hd hl
  have hs : scaleM h ≠ 0 := by
    have : 0 < 1-2*h := by linarith
    unfold scaleM
    positivity
  have z : scaleM 0 ≠ 0 := by simp [scaleM]
  obtain ⟨a,c⟩ := timedContinuity h hs hd
  obtain ⟨b,r⟩ := timedContinuity 0 z (by simp [dz])
  refine stable_pulse _ _ _ _ _ a b c r ?_ ?_ ?_
  · simpa only [timedKernel,terminal_kernel hs,terminal_kernel z,spectralData,pulse_jets.1.1]
      using ep.2.1
  · simpa only [timedKernel,terminal_kernel hs,spectralData] using ep.1
  · simp [timedKernel,terminal_kernel z,spectralData,pref,dz]
end P038Cert

namespace P038Cert

/-- §2. Off-diagonal output pair entry of V times the inverse conjugate
number block, using the same conversion convention as gaussianOf. -/
def outputCross (M : PhasePoint → PhasePoint) :=
  let a := bog (aaBlock M) 1 1
  let b := bog (amBlock M) 1 1
  let c := bog (maBlock M) 1 1
  let m := bog (mmBlock M) 1 1
  (b (-1) 1*a 1 (-1) - a (-1) 1*b 1 (-1)) /
    (a 1 (-1)*m 1 (-1) - b 1 (-1)*c 1 (-1))

/-- §2. Pull back the three-label Gaussian to one input slot, a optical
output slots and b mechanical output slots. -/
def snSlots (t : ℝ) (a b : ℕ) (i j : Fin (1+a+b)) : ℂ :=
  let g := timedKernel 0 t
  if i.val = 0 then
    if j.val = 0 then g.A else if j.val ≤ a then g.Bo else g.B
  else if j.val = 0 then
    if i.val ≤ a then g.Bo else g.B
  else if i.val ≤ a then
    if j.val ≤ a then g.Do else outputCross (spectralFlow 0 t)
  else if j.val ≤ a then outputCross (spectralFlow 0 t) else g.D

def snState (t : ℝ) := snComponent (snSlots t) (timedKernel 0 t).C

def ladderMean (ψ : ℕ → ℕ → ℂ) :=
  ∑' a, ∑' b, star (ψ a b) * Real.sqrt (b+1:ℝ) * ψ a (b+1)

/-- §2. The phase-fixed Gaussian propagated with V₀ has zero first moment
throughout. Reinserting that mean in the SN force gives the same equations. -/
theorem sn_spectral_flow (h : ℝ) (x : PhasePoint) (t : ℝ) :
    ladderMean (snState t) = 0 ∧
    let y := spectralFlow 0 t x
    HasDerivAt (fun s => (spectralFlow 0 s x).2.2.2)
      (-(d*y.1+y.2.1-2*h*(Real.sqrt 2*(ladderMean (snState t)).re))) t := by
  have z : ladderMean (snState t) = 0 := centered_SN (snSlots t) _
  have h0 : Stable 0 := by
    simp [Stable,radius,Real.sqrt_sq (show 0 ≤ d by norm_num [d])]
    norm_num [d]
  refine ⟨z,?_⟩
  simpa [z] using (moving h0 x t).2.2.2

end P038Cert
