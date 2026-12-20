import Mathlib

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace Passive4

abbrev Density (ι : Type) [Fintype ι] :=
  {ρ : Matrix ι ι ℂ // ρ.PosSemidef ∧ Matrix.trace ρ = 1}

abbrev KrausChannel (ι κ : Type) [Fintype κ] [DecidableEq ι] :=
  Σ n : ℕ, {K : Fin n → Matrix κ ι ℂ // (∑ a, (K a)ᴴ * K a) = 1}

def krausAct {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    (K : α → Matrix κ ι ℂ) (X : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ a, K a * X * (K a)ᴴ

def act {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (E : KrausChannel ι κ) (X : Matrix ι ι ℂ) := krausAct E.2.1 X

def onSystem {d r : ℕ} (E : KrausChannel (Fin d) (Fin d))
    (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  fun (i,a) (k,b) => act E (fun j l => X (j,a) (l,b)) i k

def traceSystem {d r : ℕ} (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := fun a b => ∑ i : Fin d, X (i,a) (i,b)

def traceMemory {d r : ℕ} (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    Matrix (Fin d) (Fin d) ℂ := fun i k => ∑ a : Fin r, X (i,a) (k,a)

noncomputable def choi (d : ℕ) (F : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun (i,j) (k,l) => (d:ℂ)⁻¹ * F (Matrix.single j l 1) i k

theorem krausAct_comp
    {ι κ μ α β : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]
    (K : α → Matrix μ κ ℂ) (L : β → Matrix κ ι ℂ) (X : Matrix ι ι ℂ) :
    krausAct (fun a : α × β => K a.1 * L a.2) X = krausAct K (krausAct L X) := by
  simp only [krausAct, Fintype.sum_prod_type, Matrix.conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

theorem kraus_comp_tp
    {ι κ μ α β : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq κ]
    (K : α → Matrix μ κ ℂ) (L : β → Matrix κ ι ℂ)
    (hK : (∑ a, (K a)ᴴ*K a)=1)
    (hL : (∑ b, (L b)ᴴ*L b)=1) :
    (∑ a : α × β, ((K a.1 * L a.2 : Matrix μ ι ℂ)ᴴ * (K a.1*L a.2)) : Matrix ι ι ℂ)=1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = ∑ b, (L b)ᴴ * (∑ a, (K a)ᴴ * K a) * L b := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hK]; simpa using hL

def appendKraus {d rIn : ℕ} (T : Matrix (Fin rIn) (Fin rIn) ℂ) (c : Fin rIn) :
    Matrix (Fin d × Fin rIn) (Fin d) ℂ :=
  fun (i,a) j => if i=j then T a c else 0

theorem appendKraus_act {d rIn : ℕ} (T : Matrix (Fin rIn) (Fin rIn) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    krausAct (appendKraus T) X = Matrix.kronecker X (T*Tᴴ) := by
  classical
  ext ⟨i,a⟩ ⟨k,b⟩
  simp [krausAct, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    appendKraus, apply_ite, ite_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem appendKraus_tp {d rIn : ℕ} (T : Matrix (Fin rIn) (Fin rIn) ℂ)
    (hT : Matrix.trace (T*Tᴴ)=1) :
    (∑ c, (appendKraus (d:=d) T c)ᴴ * appendKraus T c : Matrix (Fin d) (Fin d) ℂ)=1 := by
  classical
  ext i j
  change (∑ c : Fin rIn, (appendKraus (d:=d) T c)ᴴ * appendKraus T c : Matrix (Fin d) (Fin d) ℂ) i j = _
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, appendKraus, Fintype.sum_prod_type]
  by_cases h : i=j
  · subst j
    simp [apply_ite, ite_mul, Finset.sum_ite_irrel]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply] at hT
    rw [Finset.sum_comm]
    simpa only [mul_comm, starRingEnd_apply] using hT
  · simp [apply_ite, ite_mul, Ne.symm h, Matrix.one_apply_ne h]

def discardKraus {d rOut : ℕ} (b : Fin rOut) :
    Matrix (Fin d) (Fin d × Fin rOut) ℂ :=
  fun i (k,a) => if i=k ∧ a=b then 1 else 0

theorem discardKraus_act {d rOut : ℕ}
    (X : Matrix (Fin d × Fin rOut) (Fin d × Fin rOut) ℂ) :
    krausAct (discardKraus (d:=d)) X = traceMemory X := by
  classical
  ext i k
  simp [krausAct, traceMemory, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    discardKraus, Fintype.sum_prod_type, apply_ite, ite_mul, ite_and, eq_comm]

theorem discardKraus_tp {d rOut : ℕ} :
    (∑ b : Fin rOut, (discardKraus (d:=d) b)ᴴ * discardKraus b : Matrix (Fin d × Fin rOut) (Fin d × Fin rOut) ℂ)=1 := by
  classical
  ext ⟨i,a⟩ ⟨j,b⟩
  change (∑ c : Fin rOut, ((discardKraus (d:=d) c)ᴴ * discardKraus c) : Matrix (Fin d × Fin rOut) (Fin d × Fin rOut) ℂ) (i,a) (j,b) = _
  by_cases hi : i=j <;> by_cases ha : a=b
  · subst j; subst b
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, discardKraus,
      apply_ite, ite_and, eq_comm]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, discardKraus,
      apply_ite, ite_and, eq_comm, hi, ha]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, discardKraus,
      apply_ite, ite_and, eq_comm, hi, ha]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, discardKraus,
      apply_ite, ite_and, eq_comm, hi, ha]

noncomputable def effectiveEncode {d rIn r : ℕ}
    (τ : Density (Fin rIn))
    (encode : KrausChannel (Fin d × Fin rIn) (Fin d × Fin r)) :
    (Fin encode.1 × Fin rIn) → Matrix (Fin d × Fin r) (Fin d) ℂ :=
  fun a => encode.2.1 a.1 * appendKraus (CFC.sqrt τ.1) a.2

def effectiveDecode {d r rOut : ℕ}
    (decode : KrausChannel (Fin d × Fin r) (Fin d × Fin rOut)) :
    (Fin decode.1 × Fin rOut) → Matrix (Fin d) (Fin d × Fin r) ℂ :=
  fun b => discardKraus b.2 * decode.2.1 b.1

private theorem sqrt_factor {n : ℕ} (τ : Density (Fin n)) :
    CFC.sqrt τ.1 * (CFC.sqrt τ.1)ᴴ=τ.1 := by
  rw [(CFC.sqrt_nonneg τ.1).posSemidef.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self τ.1 τ.2.1.nonneg

theorem effectiveEncode_act {d rIn r : ℕ} (τ : Density (Fin rIn))
    (encode : KrausChannel (Fin d × Fin rIn) (Fin d × Fin r))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    krausAct (effectiveEncode τ encode) X = act encode (Matrix.kronecker X τ.1) := by
  unfold effectiveEncode act
  trans krausAct encode.2.1 (krausAct (appendKraus (CFC.sqrt τ.1)) X)
  · exact krausAct_comp _ _ X
  · rw [appendKraus_act, sqrt_factor]

theorem effectiveDecode_act {d r rOut : ℕ}
    (decode : KrausChannel (Fin d × Fin r) (Fin d × Fin rOut))
    (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    krausAct (effectiveDecode decode) X = traceMemory (act decode X) := by
  rw [← discardKraus_act]
  unfold effectiveDecode act
  rw [← krausAct_comp]
  simp only [krausAct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem effectiveEncode_tp {d rIn r : ℕ}
    (τ : Density (Fin rIn))
    (encode : KrausChannel (Fin d × Fin rIn) (Fin d × Fin r)) :
    (∑ a, (effectiveEncode τ encode a)ᴴ * effectiveEncode τ encode a : Matrix (Fin d) (Fin d) ℂ)=1 := by
  unfold effectiveEncode
  have happend := appendKraus_tp (d:=d) (CFC.sqrt τ.1) (by rw [sqrt_factor]; exact τ.2.2)
  exact kraus_comp_tp _ _ encode.2.2 happend

theorem effectiveDecode_tp {d r rOut : ℕ}
    (decode : KrausChannel (Fin d × Fin r) (Fin d × Fin rOut)) :
    (∑ b, (effectiveDecode decode b)ᴴ * effectiveDecode decode b : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ)=1 := by
  have h := kraus_comp_tp _ _ (discardKraus_tp (d:=d) (rOut:=rOut)) decode.2.2
  unfold effectiveDecode
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Fintype.sum_prod_type] at h
  exact h

#print axioms effectiveEncode_act
#print axioms effectiveDecode_act
#print axioms effectiveEncode_tp
#print axioms effectiveDecode_tp

end Passive4
