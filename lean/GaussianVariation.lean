import FockIdentity
import FourForm

/-! Scope — §3. The phase-adjusted propagator for every fixed finite-Fock
matrix element. Only the conversion of a symplectic map to its centered
Bargmann kernel is external, as in §§2,5 ([5], free widths [1]).
The spectral representative requires no hypotheses. The last theorem
transfers it to any physical kernel obeying that conversion on a two-sided
neighborhood. No differentiability or value at return is requested. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Filter Topology Complex MvPolynomial Finset

abbrev FourKernel := (Fin 4 → ℂ) → ℂ

def fourRead (K : FourKernel) (o i : Fock) :=
  mixed (univ : Finset (Fin (total o i))).toList
    (fun x => K (fun k => ∑ j, if slotLabel o i j = k then x j else 0)) / normFock o i

def spectralFour (h : ℝ) : FourKernel :=
  fun x => (restore h * pref h) * exp (eval x (fourQ h))

def spectralFock (h : ℝ) := fourRead (spectralFour h)

private theorem spectral_entry (h : ℝ) (o i : Fock) (r : ℕ) (hr : total o i ≤ r) :
    spectralFock h o i = (restore h * pref h) *
      ((truncExp (fourQ h) r).coeff (occ o i) * fockFactor o i) := by
  let c := restore h * pref h
  have z : eval 0 (liftLabels o i (fourQ h)) = 0 := by
    rw [liftEval]
    simp [fourQ,fourForm,halfSquare]
  have e := analytic_slots _ z univ.toList (nodup_toList _) (C c) r (by simpa using hr)
  simp only [eval_C,liftEval,toList_toFinset,coeff_C_mul] at e
  have t : truncExp (liftLabels o i (fourQ h)) r = polarMap o i (truncExp (fourQ h) r) := by
    simp [polarMap,liftLabels,truncExp]
  unfold spectralFock fourRead spectralFour
  rw [e,t,polar_coeff,fockFactor]
  unfold c
  ring

private theorem slope_entry (o i : Fock) :
    fockGeneratorRead (C ng + slopeQ) o i = I * fockGeneratorRead interactionSymbol o i := by
  have e : fockGeneratorRead (C ng + slopeQ) o i =
      fockGeneratorRead (C I * interactionSymbol) o i := by
    unfold fockGeneratorRead
    simp only [liftEval,full_symbol,map_mul,eval_C]
  rw [e,entryFormula o i _ _ le_rfl,entryFormula o i interactionSymbol _ le_rfl,
    mul_assoc,coeff_C_mul,mul_assoc]

/-- §3. Both analyticity and the identity matrix at zero follow from
the actual four-label derivatives with the free boundary scales. -/
theorem spectral_regular : FiniteFockRegular spectralFock := by
  intro o i
  let r := total o i
  have e := fun h => spectral_entry h o i (r+1) (Nat.le_succ r)
  constructor
  · simp_rw [e]
    exact vacuumJet.reg.mul (((fourJet.exponential r).2 (occ o i)).1.mul analyticAt_const)
  · rw [e,vacuumJet.val,one_mul,fourJet.1,← identity_read o i,
      entryFormula o i _ (r+1) (Nat.le_succ r),one_mul]

/-- §3. First variation of every fixed entry by finite differentiation.
The two Taylor cutoffs are exact for the same polarized readout. -/
theorem spectral_dyson : FiniteFockDyson spectralFock := by
  intro o i
  let r := total o i
  have e := fun h => spectral_entry h o i (r+1) (Nat.le_succ r)
  simp_rw [e]
  have t := vacuumJet.der.fun_mul
    ((((fourJet.exponential r).2 (occ o i)).2).mul_const (fockFactor o i))
  simp only [vacuumJet.val,one_mul,fourJet.1] at t
  rw [← slope_entry,entryFormula o i _ r le_rfl,add_mul,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul]
  have u := identity_read o i
  have v := u
  rw [entryFormula o i _ r le_rfl,one_mul] at u
  rw [entryFormula o i _ (r+1) (Nat.le_succ r),one_mul] at v
  rw [add_mul,mul_assoc,u]
  rw [v] at t
  exact t

/-- §3. Unconditional fixed-Fock expansion of the full spectral Gaussian. -/
theorem gaussian_variation (o i : Fock) :
    (fun h : ℝ => spectralFock h o i - ((if o = i then 1 else 0) + I*h*generatorEntry o i))
      =O[𝓝 0] (fun h => h^2) :=
  finite_variation spectral_regular spectral_dyson o i

def FourConversion (K : ℝ → (PhasePoint → PhasePoint) → FourKernel) :=
  ∀ᶠ h in 𝓝 (0:ℝ), ∀ M : PhasePoint → PhasePoint,
    (∀ x y, symp (M x) (M y) = symp x y) →
      ∀ x, K h M x = (gaussianOf h M).C * exp (eval x (flowQ h M))

/-- §3. Explicit positive-vacuum representative of the conversion rule. -/
theorem four_witness :
    FourConversion (fun h M x => (gaussianOf h M).C * exp (eval x (flowQ h M))) :=
  Eventually.of_forall fun _ _ _ _ => rfl

def physicalFock (K : ℝ → (PhasePoint → PhasePoint) → FourKernel) (h : ℝ) :=
  fourRead (fun x => restore h * K h (spectralFlow h pulseT) x)

/-- §3. Physical specialization under the same Gaussian conversion as
§2 extended to both inputs. The phase is common to all occupations. -/
theorem physical_variation {K : ℝ → (PhasePoint → PhasePoint) → FourKernel}
    (conversion : FourConversion K) (o i : Fock) :
    (fun h : ℝ => physicalFock K h o i - ((if o = i then 1 else 0) + I*h*generatorEntry o i))
      =O[𝓝 0] (fun h => h^2) := by
  apply (gaussian_variation o i).congr' _ EventuallyEq.rfl
  filter_upwards [conversion,stable_near,eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)]
    with h rule hh hu
  have hs : scaleM h ≠ 0 := by
    have : 0 < 1-2*h := by linarith
    unfold scaleM
    positivity
  have e : spectralFour h = fun x => restore h * K h (spectralFlow h pulseT) x := by
    funext x
    rw [rule _ (terminal_symplectic (spectral_solution hh)),terminal_kernel hs,terminal_four hs]
    simp [spectralFour,spectralData,mul_assoc]
  rw [spectralFock,e]
  rfl
end P038Cert
