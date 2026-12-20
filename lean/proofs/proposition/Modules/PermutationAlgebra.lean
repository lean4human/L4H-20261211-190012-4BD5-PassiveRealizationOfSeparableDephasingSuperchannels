import Mathlib

open Matrix
open scoped BigOperators ComplexOrder

namespace Passive4

theorem permProbe_tp {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (π.permMatrix ℂ)ᴴ * π.permMatrix ℂ = 1 := by
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

theorem permProbe_conjugation {d : ℕ} (π : Equiv.Perm (Fin d))
    (X : Matrix (Fin d) (Fin d) ℂ) (i k : Fin d) :
    (π.permMatrix ℂ * X * (π.permMatrix ℂ)ᴴ) i k = X (π i) (π k) := by
  rw [Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix,
    PEquiv.mul_toMatrix_toPEquiv]
  change (π.permMatrix ℂ * X) i (π k) = _
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
  rfl

def singleBlock {d r : ℕ} (s t : Fin d) (X : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  fun (u,a) (v,c) => if u=s ∧ v=t then X a c else 0

def blockRow {d r : ℕ} {β : Type} (B : β → Matrix (Fin d) (Fin d × Fin r) ℂ)
    (i s : Fin d) : Matrix β (Fin r) ℂ :=
  fun b a => B b i (s,a)

theorem decoder_entry
    {d r : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (B : β → Matrix (Fin d) (Fin d × Fin r) ℂ)
    (V T : Matrix (Fin r) α ℂ) (i k s t : Fin d) :
    (∑ b : β, B b * singleBlock s t (V*Tᴴ) * (B b)ᴴ :
        Matrix (Fin d) (Fin d) ℂ) i k =
    Matrix.trace ((blockRow B i s * V) * (blockRow B k t * T)ᴴ) := by
  classical
  have hgram :
      (blockRow B i s * V) * (blockRow B k t * T)ᴴ =
        (blockRow B i s * (V*Tᴴ)) * (blockRow B k t)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hgram]
  simp only [Matrix.sum_apply, Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro b _
  have hrow (v : Fin d) (c : Fin r) :
      (B b * singleBlock s t (V*Tᴴ)) i (v,c) =
        if v=t then ((blockRow B i s) * (V*Tᴴ)) b c else 0 := by
    simp [Matrix.mul_apply, singleBlock, blockRow, Fintype.sum_prod_type, ite_and, mul_ite]
  calc
    _ = ∑ c : Fin r, ((blockRow B i s) * (V*Tᴴ)) b c * star (B b k (t,c)) := by
      rw [Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply, Fintype.sum_prod_type, hrow, ite_mul]
    _ = _ := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro c _
      simp [blockRow, Matrix.conjTranspose_apply]

#print axioms permProbe_tp
#print axioms permProbe_conjugation
#print axioms decoder_entry

end Passive4
