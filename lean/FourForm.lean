import BlockJets
import EndpointBridge

/-! Scope — §§2–3,5. Full four-label Bargmann exponent. With U the
conjugated number block and V the pair block, the three matrices are
−U⁻¹ conjugate(V), U⁻¹ and V U⁻¹, in input then output order.
Both mechanical labels are canonical in the free width of §2. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Complex MvPolynomial

def halfSquare (k : Fin 4) : LadderPoly := C (1/2:ℂ) * X k ^ 2

def fourForm (a m b c : ℝ → ℝ → ℂ) : LadderPoly :=
  let u := a 1 (-1)
  let v := m 1 (-1)
  let s := b 1 (-1)
  let t := c 1 (-1)
  let z := u*v-s*t
  C ((s*c (-1) (-1)-v*a (-1) (-1))/z) * halfSquare 0 +
  C ((t*b (-1) (-1)-u*m (-1) (-1))/z) * halfSquare 1 +
  C ((s*m (-1) (-1)-v*b (-1) (-1))/z) * (X 0*X 1) +
  C (v/z) * (X 0*X 2) + C (-s/z) * (X 0*X 3) +
  C (-t/z) * (X 1*X 2) + C (u/z) * (X 1*X 3) +
  C ((a (-1) 1*v-b (-1) 1*t)/z) * halfSquare 2 +
  C ((m (-1) 1*u-c (-1) 1*s)/z) * halfSquare 3 +
  C ((b (-1) 1*u-a (-1) 1*s)/z) * (X 2*X 3)

def fourQ (h : ℝ) := fourForm (fun e t => optical e t h) (fun e t => mechanical e t h)
  (fun e t => cross e t h) (fun e t => reverseCross e t h)

def flowQ (h : ℝ) (M : PhasePoint → PhasePoint) :=
  fourForm (bog (aaBlock M) 1 1) (bog (mmBlock M) (scaleM h) (scaleM h))
    (bog (amBlock M) 1 (scaleM h)) (bog (maBlock M) (scaleM h) 1)

/-- §3. The four-label exponent comes from the actual terminal map. -/
theorem terminal_four {h : ℝ} (hs : scaleM h ≠ 0) :
    flowQ h (spectralFlow h pulseT) = fourQ h := by
  unfold flowQ fourQ
  congr 1 <;> funext e t
  · exact (terminal_bog hs e t).1
  · exact (terminal_bog hs e t).2.2.2
  · exact (terminal_bog hs e t).2.1
  · exact (terminal_bog hs e t).2.2.1

/-- §§2,5. Restricting to optical input recovers the two endpoint kernels. -/
theorem four_ports (h : ℝ) (x y : ℂ) :
    eval ![x,0,0,y] (fourQ h) = pairA h/2*x^2 + swapB h*x*y + pairD h/2*y^2 ∧
    eval ![x,0,y,0] (fourQ h) = pairA h/2*x^2 + brightB h*x*y + brightD h/2*y^2 := by
  simp [fourQ,fourForm,halfSquare,pairA,swapB,pairD,brightB,brightD,detU]
  constructor <;> ring

def slopeQ : LadderPoly :=
  C dg * halfSquare 0 + C dg * halfSquare 1 + C (-tg) * (X 0*X 1) +
  C ng * (X 0*X 2) + C tg * (X 0*X 3) + C tg * (X 1*X 2) + C ng * (X 1*X 3) +
  C dg * halfSquare 2 + C dg * halfSquare 3 + C (-tg) * (X 2*X 3)

set_option maxHeartbeats 800000 in
/-- §3. All ten quadratic coefficients are analytic with their exact jets. -/
theorem fourJet : PolyJet fourQ identityPoly slopeQ := by
  obtain ⟨⟨u,v⟩,⟨a,m⟩,⟨A,M⟩⟩ := diagonalJets
  obtain ⟨⟨s,t⟩,⟨b,c⟩,⟨B,D⟩⟩ := crossJets
  have z := detJet
  have p := (((s.mul c).sub (v.mul a)).quot z).term (halfSquare 0)
  have q := (((t.mul b).sub (u.mul m)).quot z).term (halfSquare 1)
  have r := (((s.mul m).sub (v.mul b)).quot z).term (X 0*X 1)
  have i := (v.quot z).term (X 0*X 2)
  have j := (s.neg.quot z).term (X 0*X 3)
  have k := (t.neg.quot z).term (X 1*X 2)
  have l := (u.quot z).term (X 1*X 3)
  have f := (((A.mul v).sub (B.mul t)).quot z).term (halfSquare 2)
  have g := (((M.mul u).sub (D.mul s)).quot z).term (halfSquare 3)
  have w := (((B.mul u).sub (A.mul s)).quot z).term (X 2*X 3)
  have e : -ng - (-ng + -ng) = ng := by ring
  simp only [mul_zero,zero_mul,one_mul,mul_one,sub_zero,zero_sub,neg_zero,neg_neg,
    add_zero,zero_add,e,map_zero,map_one] at p q r i j k l f g w
  have result := (((((((((p.add q).add r).add i).add j).add k).add l).add f).add g).add w)
  simp only [add_zero,zero_add] at result
  exact result

/-- §3. The restored symbol agrees pointwise with the ordered integral. -/
theorem full_symbol (x : Fin 4 → ℂ) :
    eval x (C ng + slopeQ) = I * eval x interactionSymbol := by
  have e (a b c f : ℝ) : integrated a b c f = _ := (interaction_integral a b c f).2
  rw [interaction_symbol]
  simp only [slopeQ,halfSquare,map_add,map_mul,map_pow,eval_C,eval_X,normalG,
    gq,gp,gr,gs,e,ng,numberG,dg,tg]
  rw [← neg_neg alpha,← optical_hessian,← neg_neg beta,← exchange_hessian]
  push_cast
  ring
end P038Cert
