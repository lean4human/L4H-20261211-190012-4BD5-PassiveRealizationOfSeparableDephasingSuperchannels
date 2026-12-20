import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace Passive4

theorem mul_eq_zero_of_common_covariance
    {r e f : Type*} [Fintype r] [Fintype e] [Fintype f]
    [DecidableEq r] [DecidableEq e] [DecidableEq f]
    (D : Matrix f r ℂ) (V T : Matrix r e ℂ)
    (hcov : V * Vᴴ = T * Tᴴ) (hzero : D * V = 0) : D*T = 0 := by
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_mul]
  calc
    Matrix.trace (D * T * (Tᴴ * Dᴴ)) =
        Matrix.trace (D * (T*Tᴴ) * Dᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (D * (V*Vᴴ) * Dᴴ) := by rw [← hcov]
    _ = Matrix.trace (D * V * (Vᴴ * Dᴴ)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hzero,Matrix.zero_mul,Matrix.trace_zero]

theorem four_sign_obstruction
    {r e : Type*} [Fintype r] [Fintype e] [DecidableEq r] [DecidableEq e]
    (A B : Matrix r r ℂ) (V0 V1 V2 V3 : Matrix r e ℂ)
    (hcov : V0*V0ᴴ = V2*V2ᴴ)
    (htrace : Matrix.trace (V3*V3ᴴ)=1)
    (h00 : A*V0=V1) (h10 : B*V0=V1)
    (h01 : A*V2=V3) (h11 : B*V2= - V3) : False := by
  have h0 : (A-B)*V0=0 := by rw [Matrix.sub_mul,h00,h10,sub_self]
  have h2 := mul_eq_zero_of_common_covariance (A-B) V0 V2 hcov h0
  rw [Matrix.sub_mul,h01,h11,sub_neg_eq_add] at h2
  have hz : V3=0 := by
    ext i j
    have he := congrArg (fun M : Matrix r e ℂ => M i j) h2
    simp only [Matrix.add_apply,Matrix.zero_apply] at he
    change V3 i j = 0
    linear_combination he/2
  rw [hz,Matrix.zero_mul,Matrix.trace_zero] at htrace
  exact zero_ne_one htrace

theorem saturation_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U V : Matrix m n ℂ) (hU : Matrix.trace (U*Uᴴ)=1)
    (hV : Matrix.trace (V*Vᴴ)=1) (h : Matrix.trace (U*Vᴴ)=1) : U=V := by
  have hh : Matrix.trace (V*Uᴴ) = 1 := by
    have he := congrArg star h
    simpa [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul] using he
  apply sub_eq_zero.mp
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,hU,h,hV,hh]
  norm_num

theorem saturation_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U V : Matrix m n ℂ) (hU : Matrix.trace (U*Uᴴ)=1)
    (hV : Matrix.trace (V*Vᴴ)=1) (h : Matrix.trace (U*Vᴴ)= -1) : U= -V := by
  apply saturation_eq U (-V) hU
  · simp [hV]
  · simp [h]

theorem controlled_obstruction
    {r e f : Type*} [Fintype r] [Fintype e] [Fintype f]
    [DecidableEq r] [DecidableEq e] [DecidableEq f]
    (V : Fin 4 → Matrix r e ℂ) (W : Fin 4 → Matrix f r ℂ)
    (hcov : ∀ j l, V j*(V j)ᴴ=V l*(V l)ᴴ)
    (htrace : ∀ j, Matrix.trace (V j*(V j)ᴴ)=1)
    (hiso : ∀ i j, (W i)ᴴ*W i*V j=V j)
    (h00 : Matrix.trace ((W 0*V 0)*(W 1*V 1)ᴴ)=1)
    (h10 : Matrix.trace ((W 2*V 0)*(W 3*V 1)ᴴ)=1)
    (h01 : Matrix.trace ((W 0*V 2)*(W 1*V 3)ᴴ)=1)
    (h11 : Matrix.trace ((W 2*V 2)*(W 3*V 3)ᴴ)= -1) : False := by
  have hn (i j : Fin 4) : Matrix.trace ((W i*V j)*(W i*V j)ᴴ)=1 := by
    rw [Matrix.conjTranspose_mul, Matrix.trace_mul_comm]
    calc
      Matrix.trace ((V j)ᴴ * (W i)ᴴ * (W i * V j)) =
          Matrix.trace ((V j)ᴴ * ((W i)ᴴ*W i*V j)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hiso,Matrix.trace_mul_comm,htrace]
  have e00 := saturation_eq _ _ (hn 0 0) (hn 1 1) h00
  have e10 := saturation_eq _ _ (hn 2 0) (hn 3 1) h10
  have e01 := saturation_eq _ _ (hn 0 2) (hn 1 3) h01
  have e11 := saturation_neg _ _ (hn 2 2) (hn 3 3) h11
  apply four_sign_obstruction ((W 1)ᴴ*W 0) ((W 3)ᴴ*W 2) (V 0) (V 1) (V 2) (V 3) (hcov 0 2) (htrace 3)
  · rw [Matrix.mul_assoc,e00,← Matrix.mul_assoc,hiso]
  · rw [Matrix.mul_assoc,e10,← Matrix.mul_assoc,hiso]
  · rw [Matrix.mul_assoc,e01,← Matrix.mul_assoc,hiso]
  · rw [Matrix.mul_assoc,e11,Matrix.mul_neg,← Matrix.mul_assoc,hiso]

#print axioms mul_eq_zero_of_common_covariance
#print axioms controlled_obstruction

end Passive4
