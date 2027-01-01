import PhysicalAssembly

/-! Scope — §§3–4. A single replica reflection changes the force law.
The prepared mechanical Gaussian uses the uniform and orthogonal widths
of [1, Eqs. 76–77]. The nonfactorization test allows arbitrary complex
one-line wave functions, including different functions on each line. -/
set_option Elab.async false
noncomputable section
namespace P038Cert
open Finset

variable {n : ℕ}

def flipLine (i : Fin n) (x : Fin n → PhasePoint) (j : Fin n) :=
  if j = i then -x j else x j

def replicaField (h : ℝ) (x : Fin n → PhasePoint) (i : Fin n) : PhasePoint :=
  let y := x i
  (y.2.2.1,y.2.2.2,-(y.1+d*y.2.1),-(d*y.1+y.2.1-2*h*average (fun j => (x j).2.1)))

/-- §3. None of the individual line reflections commutes with the
Hamiltonian vector field when the mean coupling is nonzero. -/
theorem broken_reflection (hn : 1 < n) (h : ℝ) (hh : h ≠ 0) (i : Fin n) :
    ¬ Function.Commute (flipLine i) (replicaField h) := by
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  obtain ⟨j,hj⟩ := exists_ne i
  let x : Fin n → PhasePoint := fun k => (0,if k = i then 1 else 0,0,0)
  have e (k : Fin n) : (flipLine i x k).2.1 = if k = i then -1 else 0 := by
    by_cases hk : k = i <;> simp [flipLine,x,hk]
  intro hc
  have u := congrArg (fun z => (z j).2.2.2) (hc x)
  change (flipLine i (replicaField h x) j).2.2.2 = (replicaField h (flipLine i x) j).2.2.2 at u
  rw [flipLine,ite_eq_right hj] at u
  simp only [replicaField,average,e] at u
  simp [flipLine,x,hj] at u
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp at u
  exact hh (u.resolve_left (by norm_num))

def groundWidth (h : ℝ) (x : Fin n → ℝ) :=
  Real.sqrt (1-2*h) * ((∑ i, x i)^2/n) + ((∑ i, x i^2) - (∑ i, x i)^2/n)

def preparedGround (h : ℝ) (c : ℂ) (x : Fin n → ℝ) :=
  c * ↑(Real.exp (-groundWidth h x / 2))

/-- §4. Parseval in the actual replica frame turns the collective and
relative ground factors into the line-coordinate Gaussian. -/
theorem ground_modes (hn : 0 < n) (R : LabelFrame n) (h : ℝ) (c : ℂ) (x : Fin n → ℝ) :
    let z := fun i => (x i:ℂ)
    preparedGround h c x = c * Complex.exp (-(↑(Real.sqrt (1-2*h)) * normalizedLabel z ^ 2 +
      ∑ j, R.row z j * R.row z j)/2) := by
  intro z
  have q : normalizedLabel z ^ 2 = uniform z z := by
    rw [normalizedLabel,sq,div_mul_div_comm,← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
    rfl
  rw [q,R.parseval,preparedGround,Complex.ofReal_exp]
  unfold groundWidth uniform z
  push_cast
  simp only [sq]

private def slice (i j : Fin n) (u v : ℝ) (k : Fin n) :=
  if k = i then u else if k = j then v else 0

private theorem widthSlice {i j : Fin n} (hne : j ≠ i) (h u v : ℝ) :
    groundWidth h (slice i j u v) =
      Real.sqrt (1-2*h)*((u+v)^2/n) + (u^2+v^2-(u+v)^2/n) := by
  have e (k : Fin n) : slice i j u v k = (if k = i then u else 0) +
      (if k = j then v else 0) := by
    by_cases hk : k = i <;> simp [slice,hk,Ne.symm hne]
  have f (k : Fin n) : slice i j u v k ^ 2 = (if k = i then u^2 else 0) +
      (if k = j then v^2 else 0) := by
    by_cases hk : k = i <;> by_cases hl : k = j <;> simp [slice,hk,hl,Ne.symm hne]; grind
  simp only [groundWidth,f]
  simp [e,sum_add_distrib]

/-- §4. A nonzero normalization cannot make the prepared state a tensor
product, even with arbitrary separate one-line factors. -/
theorem ground_not_product (hn : 1 < n) (h : ℝ) (hp : 0 < h) (hu : h < 1/2)
    (c : ℂ) (hc : c ≠ 0) :
    ¬ ∃ f : Fin n → ℝ → ℂ, ∀ x, preparedGround h c x = ∏ k, f k (x k) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hj : j ≠ i := by simp [i,j]
  let s := slice i j
  rintro ⟨f,hf⟩
  have e : preparedGround h c (s 1 1) * preparedGround h c (s (-1) (-1)) =
      preparedGround h c (s (-1) 1) * preparedGround h c (s 1 (-1)) := by
    simp only [hf,← prod_mul_distrib]
    apply prod_congr rfl
    intro k _
    unfold s slice
    split_ifs <;> ring
  simp only [preparedGround,s] at e
  rw [mul_mul_mul_comm,mul_mul_mul_comm c _ c, mul_right_inj' (mul_ne_zero hc hc),
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj,
    ← Real.exp_add,← Real.exp_add,Real.exp_injective.eq_iff] at e
  simp only [widthSlice hj] at e
  apply (ground_reflection n hn h hp hu).1
  dsimp only
  have a : ((-1:ℝ)+ -1)^2 = (1+1:ℝ)^2 := by norm_num
  have b : ((1:ℝ)+ -1)^2 = (-1+1:ℝ)^2 := by norm_num
  rw [a,b,neg_sq] at e
  linarith

/-- §4. In particular no identical one-line preparation suffices. -/
theorem ground_not_identical (hn : 1 < n) (h : ℝ) (hp : 0 < h) (hu : h < 1/2)
    (c : ℂ) (hc : c ≠ 0) :
    ¬ ∃ f : ℝ → ℂ, ∀ x : Fin n → ℝ, preparedGround h c x = ∏ k, f (x k) := by
  rintro ⟨f,hf⟩
  exact ground_not_product hn h hp hu c hc ⟨fun _ => f,hf⟩
end P038Cert
