import FirstVariation

/-! Scope — §3. Polarized four-label coefficient extraction and the
Kronecker normalization of the identity kernel, including empty slots. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open MvPolynomial Finset

def polarMap (o i : Fock) : LadderPoly →+* MvPolynomial (Fin (total o i)) ℂ :=
  eval₂Hom C (fun k => ∑ j, if slotLabel o i j = k then X j else 0)

private theorem chain (o i : Fock) (j : Fin (total o i)) (p : LadderPoly) :
    pderiv j (polarMap o i p) = polarMap o i (pderiv (slotLabel o i j) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polarMap]
  | add p q a b => simp only [map_add,a,b]
  | mul_X p k a =>
    have e : pderiv j (polarMap o i (X k)) =
        polarMap o i (pderiv (slotLabel o i j) (X k)) := by
      simp [polarMap,pderiv_X,apply_ite,Pi.single_apply,eq_comm]
      rw [sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [map_mul,pderiv_mul,a,e,pderiv_mul,map_add,map_mul,map_mul]

private def counts (o i : Fock) (s : Finset (Fin (total o i))) :=
  ∑ j ∈ s, Finsupp.single (slotLabel o i j) (1:ℕ)

private theorem extract (o i : Fock) (s : Finset (Fin (total o i))) (p : LadderPoly) :
    (polarMap o i p).coeff (labels s) =
      p.coeff (counts o i s) * ∏ k, ((counts o i s k).factorial:ℂ) := by
  induction s using Finset.induction generalizing p with
  | empty =>
    change (liftLabels o i p).coeff _ = _
    simp [counts,labels,← constantCoeff_eq,← eval_zero,liftEval]
  | insert j s hj ih =>
    have z : labels s j = 0 := by
      simp [labels,Finsupp.finsetSum_apply,Finsupp.single_apply,hj]
    have e : labels (insert j s) = labels s + Finsupp.single j 1 := by
      simp [labels,hj,add_comm]
    have c : counts o i (insert j s) = counts o i s + Finsupp.single (slotLabel o i j) 1 := by
      simp [counts,hj,add_comm]
    have h := ih (pderiv (slotLabel o i j) p)
    rw [← chain,coeff_pderiv,z,Nat.cast_zero,zero_add,mul_one,coeff_pderiv] at h
    rw [e,h,c,mul_assoc]
    congr 1
    let k := slotLabel o i j
    have f (l : Fin 4) : (((counts o i s + Finsupp.single k 1 : Fin 4 →₀ ℕ) l).factorial:ℂ) =
        (if l = k then (counts o i s k:ℂ)+1 else 1) * (counts o i s l).factorial := by
      by_cases hl : l = k
      · subst l
        simp [Nat.factorial_succ]
      · simp [hl]
    change _ = ∏ l, (((counts o i s + Finsupp.single k 1 : Fin 4 →₀ ℕ) l).factorial:ℂ)
    simp only [f,prod_mul_distrib]
    simp [k]

def occ (o i : Fock) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 i.1 + Finsupp.single 1 i.2 + Finsupp.single 2 o.1 + Finsupp.single 3 o.2

private theorem count_all (o i : Fock) : counts o i univ = occ o i := by
  unfold counts total
  rw [Fin.sum_univ_add,Fin.sum_univ_add,Fin.sum_univ_add]
  have a (j : Fin i.1) : slotLabel o i (((j.castAdd i.2).castAdd o.1).castAdd o.2) = 0 := by
    simp [slotLabel]
  have b (j : Fin i.2) : slotLabel o i (((j.natAdd i.1).castAdd o.1).castAdd o.2) = 1 := by
    simp [slotLabel]
  have c (j : Fin o.1) : slotLabel o i ((j.natAdd (i.1+i.2)).castAdd o.2) = 2 := by
    simp [slotLabel]; omega
  have d' (j : Fin o.2) : slotLabel o i (j.natAdd (i.1+i.2+o.1)) = 3 := by
    simp [slotLabel]; split_ifs <;> omega
  simp only [a,b,c,d',sum_const,card_univ,Fintype.card_fin,occ]
  ext k
  fin_cases k <;> simp

/-- §3. Polarization contributes exactly the four occupation factorials. -/
theorem polar_coeff (o i : Fock) (p : LadderPoly) :
    (polarMap o i p).coeff (labels univ) =
      p.coeff (occ o i) * (i.1.factorial * (i.2.factorial:ℂ) * o.1.factorial * o.2.factorial) := by
  rw [extract,count_all]
  simp [Fin.prod_univ_succ,occ,mul_assoc]

def fockFactor (o i : Fock) : ℂ :=
  i.1.factorial * (i.2.factorial:ℂ) * o.1.factorial * o.2.factorial / normFock o i

private theorem mapTrunc (o i : Fock) (p : LadderPoly) (r : ℕ) :
    polarMap o i (truncExp p r) = truncExp (liftLabels o i p) r := by
  simp [polarMap,liftLabels,truncExp]

/-- §3. Finite coefficient formula for a polynomial times the identity. -/
theorem entryFormula (o i : Fock) (p : LadderPoly) (r : ℕ) (hr : total o i ≤ r) :
    fockGeneratorRead p o i =
      (p * truncExp identityPoly r).coeff (occ o i) * fockFactor o i := by
  rw [generator_truncation p o i r hr,fockFactor,← mul_div_assoc,← polar_coeff,map_mul,mapTrunc]
  rfl

private def monoTerm (j k : ℕ) : LadderPoly :=
  (C ((j.factorial:ℂ)⁻¹) * (X 0 * X 2)^j) *
    (C ((k.factorial:ℂ)⁻¹) * (X 1 * X 3)^k)

private theorem termCoeff (o i : Fock) (j k : ℕ) :
    (monoTerm j k).coeff (occ o i) =
      if o = i ∧ j = i.1 ∧ k = i.2 then (j.factorial:ℂ)⁻¹ * (k.factorial:ℂ)⁻¹ else 0 := by
  unfold monoTerm
  rw [mul_mul_mul_comm,← map_mul,coeff_C_mul,mul_pow,mul_pow]
  simp only [X_pow_eq_monomial,monomial_mul_monomial,one_mul,coeff_monomial]
  split_ifs with e h h
  · simp
  · exfalso
    apply h
    have a := DFunLike.congr_fun e 0
    have b := DFunLike.congr_fun e 1
    have c := DFunLike.congr_fun e 2
    have d' := DFunLike.congr_fun e 3
    simp [occ] at a b c d'
    exact ⟨Prod.ext (by omega) (by omega),by omega,by omega⟩
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact (e (by unfold occ; ac_rfl)).elim
  · simp

/-- §3. The normalized identity exponential is the Kronecker matrix. -/
theorem identity_read (o i : Fock) :
    fockGeneratorRead 1 o i = if o = i then 1 else 0 := by
  let a : LadderPoly := X 0 * X 2
  let b : LadderPoly := X 1 * X 3
  let r := total o i
  have h := split_taylor (liftLabels o i a) (liftLabels o i b)
    (by rw [liftEval]; simp [a]) (by rw [liftEval]; simp [b])
    univ.toList (nodup_toList _) 1 r r r (by simp [r]) (by simp [r]) (by simp [r])
  rw [toList_toFinset,one_mul,one_mul,← mapTrunc,← mapTrunc,← map_mul,polar_coeff] at h
  rw [generator_truncation _ _ _ r le_rfl]
  have e : liftLabels o i identityPoly = liftLabels o i a + liftLabels o i b :=
    map_add (polarMap o i) a b
  rw [e,show liftLabels o i 1 = 1 from map_one (polarMap o i),one_mul,h]
  simp only [truncExp,sum_mul,mul_sum,coeff_sum]
  have t := termCoeff o i
  unfold monoTerm at t
  unfold a b
  simp only [t]
  by_cases hi : o = i
  · subst o
    have u : i.1 < r+1 := by unfold r total; omega
    have v : i.2 < r+1 := by unfold r total; omega
    simp [ite_and,u,v,normFock,show (i.1.factorial:ℝ)*i.2.factorial*i.1.factorial*i.2.factorial =
      ((i.1.factorial:ℝ)*i.2.factorial)^2 by ring,Real.sqrt_sq (by positivity :
      0 ≤ (i.1.factorial:ℝ)*i.2.factorial)]
    field_simp
    exact div_self (mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero i.1))
      (by exact_mod_cast (Nat.factorial_ne_zero i.2)))
  · simp [hi]
end P038Cert
