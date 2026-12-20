import EffectiveKraus
import PermutationAlgebra

open Matrix
open scoped BigOperators ComplexOrder

namespace Passive4

def permutationProbe {d : ℕ} (π : Equiv.Perm (Fin d)) : KrausChannel (Fin d) (Fin d) :=
  ⟨1, ⟨fun _ => π.permMatrix ℂ, by
    rw [Fin.sum_univ_one]
    exact permProbe_tp π⟩⟩

theorem act_permutationProbe {d : ℕ} (π : Equiv.Perm (Fin d))
    (X : Matrix (Fin d) (Fin d) ℂ) (i k : Fin d) :
    act (permutationProbe π) X i k = X (π i) (π k) := by
  change (∑ _ : Fin 1, π.permMatrix ℂ * X * (π.permMatrix ℂ)ᴴ :
    Matrix (Fin d) (Fin d) ℂ) i k = _
  simpa using permProbe_conjugation π X i k

theorem onSystem_permutationProbe {d r : ℕ} (π : Equiv.Perm (Fin d))
    (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ)
    (i k : Fin d) (a b : Fin r) :
    onSystem (permutationProbe π) X (i,a) (k,b) = X (π i,a) (π k,b) := by
  exact act_permutationProbe π (fun j l => X (j,a) (l,b)) i k

theorem encoded_single_block
    {d r : ℕ} {α : Type} [Fintype α]
    (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ)
    (v : Fin d → Matrix (Fin r) α ℂ)
    (hv : ∀ s j m a, A a (s,m) j = if s=j then v j m a else 0)
    (j l : Fin d) :
    krausAct A (Matrix.single j l 1) =
      singleBlock j l (v j * (v l)ᴴ) := by
  classical
  ext ⟨s,m⟩ ⟨t,n⟩
  have hentry (a : α) :
      (A a * Matrix.single j l (1 : ℂ) * (A a)ᴴ) (s,m) (t,n) =
        A a (s,m) j * star (A a (t,n) l) := by
    rw [Matrix.mul_apply]
    simp [Matrix.mul_apply, Matrix.single, ite_and, ite_mul, mul_ite, Matrix.conjTranspose_apply]
  simp only [krausAct, Matrix.sum_apply, hentry, hv, singleBlock]
  by_cases hs : s=j <;> by_cases ht : t=l <;>
    simp [hs, ht, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem permuted_single_block {d r : ℕ} (π : Equiv.Perm (Fin d)) (i k : Fin d)
    (X : Matrix (Fin r) (Fin r) ℂ) :
    onSystem (permutationProbe π) (singleBlock (π i) (π k) X) =
      singleBlock i k X := by
  ext ⟨s,m⟩ ⟨t,n⟩
  rw [onSystem_permutationProbe]
  simp [singleBlock]

theorem probe_trace_entry
    {d r : ℕ} {α β : Type} [Fintype α] [Fintype β] (hd : 0 < d)
    (A : α → Matrix (Fin d × Fin r) (Fin d) ℂ)
    (B : β → Matrix (Fin d) (Fin d × Fin r) ℂ)
    (v : Fin d → Matrix (Fin r) α ℂ)
    (hv : ∀ s j m a, A a (s,m) j = if s=j then v j m a else 0)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hC : ∀ E : KrausChannel (Fin d) (Fin d),
      choi d (fun X => krausAct B (onSystem E (krausAct A X))) =
        Matrix.hadamard C (choi d (act E)))
    (π : Equiv.Perm (Fin d)) (i k : Fin d) :
    Matrix.trace ((blockRow B i i * v (π i)) * (blockRow B k k * v (π k))ᴴ) =
      C (i,π i) (k,π k) := by
  have he := congrFun (congrFun (hC (permutationProbe π)) (i,π i)) (k,π k)
  change (d : ℂ)⁻¹ *
      krausAct B (onSystem (permutationProbe π)
        (krausAct A (Matrix.single (π i) (π k) 1))) i k =
    C (i,π i) (k,π k) * ((d : ℂ)⁻¹ *
      act (permutationProbe π) (Matrix.single (π i) (π k) 1) i k) at he
  rw [act_permutationProbe, Matrix.single_apply_same, mul_one, mul_comm (C _ _)] at he
  have hdc : (d : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.ne_of_gt hd))
  have he' := mul_left_cancel₀ hdc he
  rw [encoded_single_block A v hv, permuted_single_block] at he'
  exact (decoder_entry B (v (π i)) (v (π k)) i k i k).symm.trans he'

#print axioms probe_trace_entry

end Passive4
