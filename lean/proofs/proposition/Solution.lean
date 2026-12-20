import Target
import PhysicalRigidity
import WitnessImpossible

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨rIn, r, rOut, _, _, _, τ, encode, decode, hpass, himpl⟩ :=
    h 4 (by decide) Passive4.C Passive4.C_psd
      (by rintro ⟨i,j⟩; exact Passive4.C_flat_diag i j)
      Passive4.C_row_condition Passive4.C_col_condition Passive4.C_separable
  let A := Passive4.effectiveEncode τ encode
  let B := Passive4.effectiveDecode decode
  have himpl' (E : Passive4.KrausChannel (Fin 4) (Fin 4)) :
      Passive4.choi 4 (fun X => Passive4.krausAct B
        (Passive4.onSystem E (Passive4.krausAct A X))) =
        Matrix.hadamard Passive4.C (Passive4.choi 4 (Passive4.act E)) := by
    dsimp only [A, B]
    simp_rw [Passive4.effectiveEncode_act, Passive4.effectiveDecode_act]
    exact himpl E
  obtain ⟨henc, _, hcov, htrace, hiso⟩ := Passive4.controlled_of_physical
    Passive4.C (by decide) τ encode decode
    (by rintro ⟨i,j⟩; exact Passive4.C_flat_diag i j) hpass himpl
  have hv (s j : Fin 4) (m : Fin r) (a : Fin encode.1 × Fin rIn) :
      A a (s,m) j = if s=j then Passive4.V A j m a else 0 := by
    by_cases hs : s=j
    · subst s
      simp only [ite_true]
      rfl
    · rw [ite_eq_right hs]
      exact congrFun (congrFun (henc s j hs) m) a
  exact Passive4.witness_impossible A B (Passive4.V A) hv himpl' hcov htrace hiso
