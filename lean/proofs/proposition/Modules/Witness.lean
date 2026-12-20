import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace Passive4

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
abbrev PairIndex := Fin 4 × Fin 4

def pairVec (x : ℕ) (s : ℂ) (i : Fin 4) : ℂ :=
  if i.val = 2*x then 1 else if i.val = 2*x+1 then s else 0

noncomputable def localState (x : ℕ) (s : ℂ) : Mat4 :=
  (1/2 : ℝ) • Matrix.vecMulVec (pairVec x s) (star (pairVec x s))

theorem localState_psd (x : ℕ) (s : ℂ) : (localState x s).PosSemidef := by
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2)

def x (a : Fin 8) : ℕ := a.val/4
def y (a : Fin 8) : ℕ := (a.val/2)%2
def sign (a : Fin 8) : ℂ := if a.val%2=0 then 1 else -1
def flipSign (a : Fin 8) : ℂ := if x a=1 ∧ y a=1 then -sign a else sign a

noncomputable def P (a : Fin 8) : Mat4 := localState (x a) (sign a)
noncomputable def Q (a : Fin 8) : Mat4 := localState (y a) (flipSign a)

theorem P_trace (a : Fin 8) : Matrix.trace (P a)=1 := by
  fin_cases a <;> norm_num [P,localState,Matrix.trace,Matrix.diag,Matrix.smul_apply,
    Matrix.vecMulVec_apply,pairVec,x,sign,Fin.sum_univ_succ]

theorem Q_trace (a : Fin 8) : Matrix.trace (Q a)=1 := by
  fin_cases a <;> norm_num [Q,localState,Matrix.trace,Matrix.diag,Matrix.smul_apply,
    Matrix.vecMulVec_apply,pairVec,x,y,sign,flipSign,Fin.sum_univ_succ]

noncomputable def C : Matrix PairIndex PairIndex ℂ :=
  (16 : ℝ) • ∑ a : Fin 8, (1/8 : ℝ) • Matrix.kronecker (P a) (Q a)

theorem kronecker_state_psd (a : Fin 8) : (Matrix.kronecker (P a) (Q a)).PosSemidef := by
  let v : PairIndex → ℂ := fun p => pairVec (x a) (sign a) p.1 * pairVec (y a) (flipSign a) p.2
  have h : Matrix.kronecker (P a) (Q a) = (1/4:ℝ) • Matrix.vecMulVec v (star v) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [v,P,Q,localState,Matrix.vecMulVec_apply,Matrix.smul_apply,
      Complex.real_smul]
    ring
  rw [h]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/4)

theorem C_psd : C.PosSemidef := by
  unfold C
  apply Matrix.PosSemidef.smul _ (by norm_num : (0:ℝ) ≤ 16)
  apply Matrix.posSemidef_sum
  intro a _
  exact (kronecker_state_psd a).smul (by norm_num : (0:ℝ) ≤ 1/8)

theorem C_separable :
    ∃ (n : ℕ) (q : Fin n → ℝ)
      (p q' : Fin n → {ρ : Mat4 // ρ.PosSemidef ∧ Matrix.trace ρ=1}),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a)=1 ∧
        (((4 : ℝ)^2)⁻¹ • C) = ∑ a, q a • Matrix.kronecker (p a).1 (q' a).1 := by
  refine ⟨8, fun _ => 1/8, fun a => ⟨P a,localState_psd _ _,P_trace a⟩,
    fun a => ⟨Q a,localState_psd _ _,Q_trace a⟩,fun _ => by norm_num, by norm_num,?_⟩
  unfold C
  rw [smul_smul]
  norm_num

theorem C_flat_diag (i j : Fin 4) : C (i,j) (i,j)=1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
      Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,
      Complex.real_smul]

private theorem row_0 (j l : Fin 4) (h : j≠l) : C (0,j) (0,l)=0 := by
  fin_cases j <;> fin_cases l
  all_goals first | exact (h rfl).elim | norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.real_smul]

private theorem row_1 (j l : Fin 4) (h : j≠l) : C (1,j) (1,l)=0 := by
  fin_cases j <;> fin_cases l
  all_goals first | exact (h rfl).elim | norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.real_smul]

private theorem row_2 (j l : Fin 4) (h : j≠l) : C (2,j) (2,l)=0 := by
  fin_cases j <;> fin_cases l
  all_goals first | exact (h rfl).elim | norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.real_smul]

private theorem row_3 (j l : Fin 4) (h : j≠l) : C (3,j) (3,l)=0 := by
  fin_cases j <;> fin_cases l
  all_goals first | exact (h rfl).elim | norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.real_smul]

private theorem col_0 (i k : Fin 4) (h : i≠k) : C (i,0) (k,0)=0 := by
  fin_cases i <;> fin_cases k
  all_goals first | exact (h rfl).elim | norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.real_smul]

private theorem col_1 (i k : Fin 4) (h : i≠k) : C (i,1) (k,1)=0 := by
  fin_cases i <;> fin_cases k
  all_goals first | exact (h rfl).elim | norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.real_smul]

private theorem col_2 (i k : Fin 4) (h : i≠k) : C (i,2) (k,2)=0 := by
  fin_cases i <;> fin_cases k
  all_goals first | exact (h rfl).elim | norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.real_smul]

private theorem col_3 (i k : Fin 4) (h : i≠k) : C (i,3) (k,3)=0 := by
  fin_cases i <;> fin_cases k
  all_goals first | exact (h rfl).elim | norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.real_smul]

theorem C_row_offdiag (i j l : Fin 4) (h : j≠l) : C (i,j) (i,l)=0 := by
  fin_cases i
  · exact row_0 j l h
  · exact row_1 j l h
  · exact row_2 j l h
  · exact row_3 j l h

theorem C_col_offdiag (i k j : Fin 4) (h : i≠k) : C (i,j) (k,j)=0 := by
  fin_cases j
  · exact col_0 i k h
  · exact col_1 i k h
  · exact col_2 i k h
  · exact col_3 i k h

theorem C_row_condition (i k j l : Fin 4) : C (i,j) (i,l)=C (k,j) (k,l) := by
  by_cases h : j=l
  · subst l
    rw [C_flat_diag,C_flat_diag]
  · rw [C_row_offdiag _ _ _ h,C_row_offdiag _ _ _ h]

theorem C_col_condition (i k j l : Fin 4) (h : i≠k) : C (i,j) (k,j)=C (i,l) (k,l) := by
  rw [C_col_offdiag _ _ _ h,C_col_offdiag _ _ _ h]

theorem C_signs :
    C (0,0) (1,1)=1 ∧ C (2,0) (3,1)=1 ∧
    C (0,2) (1,3)=1 ∧ C (2,2) (3,3)= -1 := by
  norm_num [C,P,Q,localState,pairVec,x,y,sign,flipSign,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.real_smul]

#print axioms C_psd
#print axioms C_separable
#print axioms C_flat_diag
#print axioms C_row_condition
#print axioms C_col_condition
#print axioms C_signs

end Passive4
