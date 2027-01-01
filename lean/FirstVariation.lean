import LadderVariation
import MixedDerivative

/-! Scope — §§3,5. Abstract Taylor implication for an arbitrary family.
The full Gaussian specialization in GaussianVariation proves both
premises by finite coefficient extraction from the terminal flow. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Filter Topology Complex Finset MvPolynomial

abbrev Fock := ℕ × ℕ

def total (o i : Fock) := i.1+i.2+o.1+o.2

def slotLabel (o i : Fock) (j : Fin (total o i)) : Fin 4 :=
  if j.val < i.1 then 0 else if j.val < i.1+i.2 then 1
  else if j.val < i.1+i.2+o.1 then 2 else 3

def liftLabels (o i : Fock) (p : LadderPoly) :=
  eval₂Hom C (fun k => ∑ j : Fin (total o i), if slotLabel o i j = k then X j else 0) p

def normFock (o i : Fock) :=
  Real.sqrt ((i.1.factorial:ℝ)*i.2.factorial*o.1.factorial*o.2.factorial)

/-- §3. Polarization substitutes the sum of slots for each label. -/
theorem liftEval (o i : Fock) (p : LadderPoly) (x : Fin (total o i) → ℂ) :
    eval x (liftLabels o i p) = eval (fun k => ∑ j, if slotLabel o i j = k then x j else 0) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [liftLabels]
  | add p q hp hq => simp only [liftLabels, map_add] at *; rw [hp,hq]
  | mul_X p j hp =>
    simp [liftLabels,apply_ite] at hp ⊢
    exact Or.inl hp

def normalPoly : LadderPoly :=
  C (gq/4 : ℂ) * ((X 0+X 2+X 1+X 3)^2+2) +
  C (gp/4 : ℂ) * (2-(X 0-X 2+X 1-X 3)^2) +
  C (gr/4 : ℂ) * ((X 0+X 2-X 1-X 3)^2+2) +
  C (gs/4 : ℂ) * (2-(X 0-X 2-X 1+X 3)^2)

/-- §3. Evaluation of the four-label integrated symbol. -/
theorem normalEval (x : Fin 4 → ℂ) :
    eval x normalPoly = normalG (x 0) (x 1) (x 2) (x 3) := by
  simp [normalPoly,normalG]
  ring

/-- §3. Readout in a fixed Fock matrix element by polarizing repeated
incident and outgoing occupations into independent derivative slots. -/
def fockGeneratorRead (p : LadderPoly) (o i : Fock) : ℂ :=
  mixed (univ : Finset (Fin (total o i))).toList
    (fun x => eval x (liftLabels o i p) * exp (eval x (liftLabels o i identityPoly))) /
      normFock o i

/-- §3. A finite cutoff of the identity exponential suffices for every
fixed Fock readout, with square-root factorial normalization. -/
theorem generator_truncation (p : LadderPoly) (o i : Fock) (r : ℕ) (hr : total o i ≤ r) :
    fockGeneratorRead p o i =
      (liftLabels o i p * truncExp (liftLabels o i identityPoly) r).coeff (labels univ) /
        normFock o i := by
  unfold fockGeneratorRead
  rw [analytic_slots _ (by rw [liftEval]; simp [identityPoly]) _
    (nodup_toList _) _ r (by simpa using hr),toList_toFinset]

/-- §3. The finite normal-ordered matrix entry at every pair of Fock states. -/
def generatorEntry (out inp : Fock) : ℂ :=
  (liftLabels out inp normalPoly * truncExp (liftLabels out inp identityPoly)
    (total out inp)).coeff (labels univ) / normFock out inp

/-- §3. The readout of the integrated ordered interaction yields the
normal-ordered truncated matrix entry. -/
theorem integrated_entry (o i : Fock) :
    fockGeneratorRead interactionSymbol o i = generatorEntry o i := by
  unfold generatorEntry
  rw [← generator_truncation normalPoly o i _ le_rfl]
  unfold fockGeneratorRead
  simp only [liftEval,interaction_symbol,normalEval]

def FiniteFockRegular (U : ℝ → Fock → Fock → ℂ) :=
  ∀ o i, AnalyticAt ℝ (fun h => U h o i) 0 ∧ U 0 o i = (if o = i then 1 else 0)

def FiniteFockDyson (U : ℝ → Fock → Fock → ℂ) :=
  ∀ o i, HasDerivAt (fun h => U h o i) (I * fockGeneratorRead interactionSymbol o i) 0

/-- §3. Phase-adjusted unitary expansion for every fixed Fock matrix element. -/
theorem finite_variation {U : ℝ → Fock → Fock → ℂ} (regular : FiniteFockRegular U)
    (duhamel : FiniteFockDyson U)
    (o i : Fock) :
    (fun h : ℝ => U h o i - ((if o = i then 1 else 0) + I*h*generatorEntry o i))
      =O[𝓝 0] (fun h => h^2) := by
  obtain ⟨a,e⟩ := regular o i
  have j := duhamel o i
  rw [integrated_entry] at j
  have t := (a.dslope 0).differentiableAt.isBigO_sub
  have u := Complex.ofRealCLM.differentiableAt (x := (0:ℝ)) |>.isBigO_sub
  have v := u.mul t
  simp only [sub_zero,dslope_same,j.deriv,Complex.ofRealCLM_apply,Complex.ofReal_zero] at v
  apply v.congr _ (fun h => (sq h).symm)
  intro h
  have w := sub_smul_dslope (fun s => U s o i) 0 h
  rw [sub_zero,Complex.real_smul,e] at w
  rw [mul_sub,w]
  ring

def diagG : ℂ := I * ↑((gq-gp+gr-gs)/2)
def transferG : ℂ := I * ↑((gq+gp-gr-gs)/2)

/-- §§3,5. Exact coherent quadratic coefficients of iG after vacuum subtraction,
and their agreement with all three independently computed spectral jets. -/
theorem coherent_generator (x y : ℂ) :
    I*(normalG x 0 0 y - normalG 0 0 0 0) =
      diagG*x^2/2 + transferG*x*y + diagG*y^2/2 ∧
    Jet pairA 0 diagG ∧ Jet swapB 0 transferG ∧ Jet pairD 0 diagG := by
  constructor
  · unfold normalG diagG transferG
    push_cast
    ring
  have e (a b c f : ℝ) : integrated a b c f = _ := (interaction_integral a b c f).2
  have hd : diagG = -I*alpha := by
    unfold diagG gq gp gr gs
    rw [e,e,e,e,← neg_neg alpha,← optical_hessian]
    push_cast
    ring
  have ht : transferG = -I*beta := by
    unfold transferG gq gp gr gs
    rw [e,e,e,e,← neg_neg beta,← exchange_hessian]
    push_cast
    ring
  rw [hd,ht]
  exact ⟨pulse_jets.1,pulse_jets.2.1,pulse_jets.2.2.1⟩
end P038Cert
