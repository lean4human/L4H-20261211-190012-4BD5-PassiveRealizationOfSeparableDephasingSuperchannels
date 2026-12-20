import EffectiveKraus

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace Passive4

variable {d r : ℕ} {α β : Type} [Fintype α] [Fintype β]

def encBlock (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ)
    (s j : Fin d) : Matrix (Fin r) α ℂ := fun m a => A a (s,m) j

def decBlock (B : β → Matrix (Fin d) (Fin d × Fin r) ℂ)
    (t i : Fin d) : Matrix β (Fin r) ℂ := fun b m => B b t (i,m)

def V (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ) (j : Fin d) :=
  encBlock A j j

def W (B : β → Matrix (Fin d) (Fin d × Fin r) ℂ) (i : Fin d) :=
  decBlock B i i

def classicalProbe (h : Fin d → Fin d) : KrausChannel (Fin d) (Fin d) := by
  refine ⟨d, ⟨fun s => Matrix.single (h s) s 1, ?_⟩⟩
  ext i j
  by_cases hij : i=j
  · subst j
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
      apply_ite, ite_and, eq_comm]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
      apply_ite, ite_and, eq_comm, hij,
      Matrix.one_apply_ne hij]

theorem krausAct_single {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq ι] (A : γ → Matrix κ ι ℂ) (j l : ι) (p q : κ) :
    krausAct A (Matrix.single j l 1) p q = ∑ a, A a p j * star (A a q l) := by
  simp [krausAct, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single, ite_mul, mul_ite, ite_and]

private def probeLift (h : Fin d → Fin d) (s : Fin d) :
    Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  fun (i,m) (j,n) => if i=h s ∧ j=s ∧ m=n then 1 else 0

private theorem classicalProbe_onSystem (h : Fin d → Fin d)
    (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    onSystem (classicalProbe h) X = krausAct (probeLift h) X := by
  ext ⟨i,m⟩ ⟨k,n⟩
  simp only [onSystem, act, classicalProbe, krausAct, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  change (Matrix.single (h s) s (1:ℂ) * (Matrix.of fun j l => X (j,m) (l,n)) *
    (Matrix.single (h s) s (1:ℂ))ᴴ) i k = _
  by_cases hi : i=h s <;> by_cases hk : k=h s <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, probeLift,
      Fintype.sum_prod_type, apply_ite, ite_and, ite_mul, hi, hk, eq_comm]

omit [Fintype α] [Fintype β] in
private theorem probe_composed_apply
    (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ)
    (B : β → Matrix (Fin d) (Fin d × Fin r) ℂ)
    (h : Fin d → Fin d) (t s j : Fin d) (a : α) (b : β) :
    (B b * (probeLift h s * A a : Matrix (Fin d × Fin r) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) t j =
      (decBlock B t (h s) * encBlock A s j : Matrix β α ℂ) b a := by
  have inner (x : Fin d) (y : Fin r) :
      (probeLift h s * A a : Matrix (Fin d × Fin r) (Fin d) ℂ) (x,y) j =
        if x=h s then A a (s,y) j else 0 := by
    change (∑ u : Fin d × Fin r, probeLift h s (x,y) u * A a u j) = _
    by_cases hx : x=h s <;>
      simp [probeLift, Fintype.sum_prod_type, ite_and, ite_mul, hx, eq_comm]
  simp [Matrix.mul_apply, decBlock, encBlock, Fintype.sum_prod_type, inner,
    Finset.sum_ite_irrel, mul_ite]

theorem population_formula
    (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ)
    (B : β → Matrix (Fin d) (Fin d × Fin r) ℂ)
    (h : Fin d → Fin d) (j t : Fin d) :
    krausAct B (onSystem (classicalProbe h) (krausAct A (Matrix.single j j 1))) t t =
      ∑ s : Fin d, ∑ b : β, ∑ a : α,
        ((decBlock B t (h s) * encBlock A s j) b a) *
        star ((decBlock B t (h s) * encBlock A s j) b a) := by
  rw [classicalProbe_onSystem]
  have hp := krausAct_comp (probeLift (r:=r) h) A (Matrix.single j j 1)
  rw [← hp]
  let L (sa : Fin d × α) : Matrix (Fin d × Fin r) (Fin d) ℂ := probeLift h sa.1 * A sa.2
  change krausAct B (krausAct L (Matrix.single j j 1)) t t = _
  rw [← krausAct_comp B L, krausAct_single]
  unfold L
  simp only [Fintype.sum_prod_type, probe_composed_apply]
  exact Finset.sum_comm

theorem classicalProbe_diag (h : Fin d → Fin d) (j t : Fin d) :
    act (classicalProbe h) (Matrix.single j j 1) t t = if t=h j then 1 else 0 := by
  unfold act
  rw [krausAct_single]
  change (∑ a : Fin d, Matrix.single (h a) a (1:ℂ) t j * star (Matrix.single (h a) a (1:ℂ) t j)) = _
  calc
    _ = ∑ a : Fin d, if a=j then (if t=h j then (1:ℂ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a=j
      · subst a; by_cases hh : t=h j <;> simp [hh, eq_comm]
      · simp [ha]
    _ = _ := by simp


/-- The transition probabilities alone suffice to force the controlled blocks. -/
theorem off_label_of_populations
    (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ)
    (B : β → Matrix (Fin d) (Fin d × Fin r) ℂ)
    (hB : (∑ b, (B b)ᴴ * B b : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ)=1)
    (hpop : ∀ (h : Fin d → Fin d) (j t : Fin d),
      krausAct B (onSystem (classicalProbe h) (krausAct A (Matrix.single j j 1))) t t =
        if t=h j then 1 else 0) :
    (∀ s j, s ≠ j → encBlock A s j = 0) ∧
    (∀ t i s j, t ≠ i → decBlock B t i * encBlock A s j = 0) ∧
    (∀ i j, (W B i)ᴴ * W B i * V A j = V A j) := by
  classical
  have sumBlocks (i : Fin d) :
      (∑ t : Fin d, (decBlock B t i)ᴴ * decBlock B t i : Matrix (Fin r) (Fin r) ℂ) = 1 := by
    ext m n
    have he := congrArg (fun M : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ =>
      M (i,m) (i,n)) hB
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, decBlock] at he ⊢
    rw [Finset.sum_comm]
    simpa [Matrix.one_apply] using he
  have kills (h : Fin d → Fin d) (j t : Fin d) (ht : t ≠ h j) (s : Fin d) :
      (decBlock B t (h s) * encBlock A s j : Matrix β α ℂ)=0 := by
    have hz := hpop h j t
    rw [ite_eq_right ht, population_formula] at hz
    have hre : (∑ s : Fin d, ∑ b : β, ∑ a : α,
        Complex.normSq ((decBlock B t (h s) * encBlock A s j : Matrix β α ℂ) b a))=0 := by
      simpa [Complex.re_sum, Complex.mul_conj] using congrArg Complex.re hz
    ext b a
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ =>
        Complex.normSq_nonneg _)).1 hre s (Finset.mem_univ s)
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _)).1 hs0 b (Finset.mem_univ b)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Complex.normSq_nonneg _)).1 hb0 a (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp ha0
  have off (t i s j : Fin d) (hti : t ≠ i) :
      (decBlock B t i * encBlock A s j : Matrix β α ℂ)=0 :=
    kills (fun _ => i) j t hti s
  constructor
  · intro s j hsj
    let h : Fin d → Fin d := fun x => if x=s then s else j
    have hs : h s = s := by simp [h]
    have hj : h j = j := by simp [h, Ne.symm hsj]
    have hd := kills h j s (by rwa [hj]) s
    rw [hs] at hd
    have hzero (t : Fin d) :
        (decBlock B t s * encBlock A s j : Matrix β α ℂ)=0 := by
      by_cases hts : t=s
      · subst t; exact hd
      · exact off t s s j hts
    calc
      encBlock A s j =
          (∑ t, (decBlock B t s)ᴴ * decBlock B t s : Matrix (Fin r) (Fin r) ℂ) *
            encBlock A s j := by rw [sumBlocks,Matrix.one_mul]
      _ = 0 := by
        rw [Matrix.sum_mul]
        apply Finset.sum_eq_zero
        intro t _
        rw [Matrix.mul_assoc,hzero,Matrix.mul_zero]
  · refine ⟨off,?_⟩
    intro i j
    have hsum :
        (∑ t : Fin d, ((decBlock B t i)ᴴ * decBlock B t i) * V A j : Matrix (Fin r) α ℂ) =
          V A j := by rw [← Matrix.sum_mul,sumBlocks,Matrix.one_mul]
    calc
      (W B i)ᴴ * W B i * V A j =
          ∑ t : Fin d, ((decBlock B t i)ᴴ * decBlock B t i) * V A j := by
        symm
        apply Finset.sum_eq_single i
        · intro t _ hti
          rw [Matrix.mul_assoc]
          change (decBlock B t i)ᴴ * (decBlock B t i * encBlock A j j) = 0
          rw [off _ _ _ _ hti,Matrix.mul_zero]
        · simp
      _ = V A j := hsum


def basisDensity (j : Fin d) : Density (Fin d) :=
  ⟨Matrix.single j j 1, by
    refine ⟨?_,by simp [Matrix.trace, Matrix.diag, Matrix.single]⟩
    have he : Matrix.single j j (1:ℂ) =
        Matrix.vecMulVec (Pi.single j 1) (star (Pi.single j 1)) := by
      ext i k
      by_cases hi : i=j <;> by_cases hk : k=j <;>
        simp [Matrix.single, Matrix.vecMulVec_apply, Pi.single, Function.update, hi, hk] <;> grind
    rw [he]
    exact Matrix.posSemidef_vecMulVec_self_star _⟩

/-- All memory blocks of an encoded matrix unit, before applying the off-label zeros. -/
theorem encoded_unit_entry
    (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ) (j l s t : Fin d) (m n : Fin r) :
    krausAct A (Matrix.single j l 1) (s,m) (t,n) =
      (encBlock A s j * (encBlock A t l)ᴴ : Matrix (Fin r) (Fin r) ℂ) m n := by
  rw [krausAct_single, Matrix.mul_apply]
  rfl

theorem traceSystem_basis_of_control
    (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ)
    (hA : ∀ s j, s ≠ j → encBlock A s j = 0) (j : Fin d) :
    traceSystem (krausAct A (basisDensity j).1) = V A j * (V A j)ᴴ := by
  ext m n
  change (∑ s : Fin d, krausAct A (Matrix.single j j 1) (s,m) (s,n)) = _
  simp_rw [encoded_unit_entry]
  apply Finset.sum_eq_single j
  · intro s _ hs
    rw [hA s j hs, Matrix.zero_mul, Matrix.zero_apply]
  · simp

theorem encoded_trace_one
    (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ)
    (hA : (∑ a, (A a)ᴴ * A a : Matrix (Fin d) (Fin d) ℂ)=1)
    (hctl : ∀ s j, s ≠ j → encBlock A s j = 0) (j : Fin d) :
    Matrix.trace (V A j * (V A j)ᴴ)=1 := by
  have he := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M j j) hA
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Fintype.sum_prod_type] at he
  have hz (a : α) (s : Fin d) (hs : s ≠ j) (m : Fin r) : A a (s,m) j = 0 := by
    exact congrArg (fun M : Matrix (Fin r) α ℂ => M m a) (hctl s j hs)
  have hi (a : α) : (∑ s : Fin d, ∑ m : Fin r, star (A a (s,m) j) * A a (s,m) j) =
      ∑ m : Fin r, star (A a (j,m) j) * A a (j,m) j := by
    apply Finset.sum_eq_single j
    · intro s _ hs
      simp [hz a s hs]
    · simp
  simp only [hi] at he
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, V, encBlock]
  rw [Finset.sum_comm]
  simpa only [starRingEnd_apply, mul_comm] using he

theorem controlled_of_effective
    (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ)
    (B : β → Matrix (Fin d) (Fin d × Fin r) ℂ)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hd : 0 < d)
    (hA : (∑ a, (A a)ᴴ * A a : Matrix (Fin d) (Fin d) ℂ)=1)
    (hB : (∑ b, (B b)ᴴ * B b : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ)=1)
    (hdiag : ∀ p, C p p = 1)
    (hpass : ∀ ρ σ : Density (Fin d),
      traceSystem (krausAct A ρ.1) = traceSystem (krausAct A σ.1))
    (himpl : ∀ E : KrausChannel (Fin d) (Fin d),
      choi d (fun X => krausAct B (onSystem E (krausAct A X))) =
        Matrix.hadamard C (choi d (act E))) :
    (∀ s j, s ≠ j → encBlock A s j = 0) ∧
    (∀ t i j, t ≠ i → decBlock B t i * V A j = 0) ∧
    (∀ j l, V A j * (V A j)ᴴ = V A l * (V A l)ᴴ) ∧
    (∀ j, Matrix.trace (V A j * (V A j)ᴴ) = 1) ∧
    (∀ i j, (W B i)ᴴ * W B i * V A j = V A j) := by
  have hpop (h : Fin d → Fin d) (j t : Fin d) :
      krausAct B (onSystem (classicalProbe h) (krausAct A (Matrix.single j j 1))) t t =
      if t=h j then 1 else 0 := by
    have he := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ =>
      M (t,j) (t,j)) (himpl (classicalProbe h))
    simp only [choi, Matrix.hadamard_apply, hdiag, one_mul, classicalProbe_diag] at he
    apply mul_left_cancel₀ _ he
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))
  obtain ⟨henc, hdec, hiso⟩ := off_label_of_populations A B hB hpop
  refine ⟨henc, fun t i j hti => hdec t i j j hti, ?_, encoded_trace_one A hA henc, hiso⟩
  intro j l
  have he := hpass (basisDensity j) (basisDensity l)
  rwa [traceSystem_basis_of_control A henc, traceSystem_basis_of_control A henc] at he

#print axioms population_formula
#print axioms off_label_of_populations
#print axioms controlled_of_effective

end Passive4
