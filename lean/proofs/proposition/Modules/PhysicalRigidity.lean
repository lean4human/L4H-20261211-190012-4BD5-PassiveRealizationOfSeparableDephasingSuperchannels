import PopulationRigidity

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace Passive4

/-- Transfer the physical realization assumptions into the effective controlled blocks,
    retaining their original finite Kraus index types. -/
theorem controlled_of_physical {d rIn r rOut : ℕ}
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hd : 0 < d)
    (τ : Density (Fin rIn))
    (encode : KrausChannel (Fin d × Fin rIn) (Fin d × Fin r))
    (decode : KrausChannel (Fin d × Fin r) (Fin d × Fin rOut))
    (hdiag : ∀ p, C p p=1)
    (hpass : ∀ ρ σ : Density (Fin d),
      traceSystem (act encode (Matrix.kronecker ρ.1 τ.1)) =
        traceSystem (act encode (Matrix.kronecker σ.1 τ.1)))
    (himpl : ∀ E : KrausChannel (Fin d) (Fin d),
      choi d (fun X => traceMemory (act decode
        (onSystem E (act encode (Matrix.kronecker X τ.1))))) =
          Matrix.hadamard C (choi d (act E))) :
    let A := effectiveEncode τ encode
    let B := effectiveDecode decode
    (∀ s j, s ≠ j → encBlock A s j = 0) ∧
    (∀ t i j, t ≠ i → decBlock B t i * V A j = 0) ∧
    (∀ j l, V A j * (V A j)ᴴ = V A l * (V A l)ᴴ) ∧
    (∀ j, Matrix.trace (V A j * (V A j)ᴴ) = 1) ∧
    (∀ i j, (W B i)ᴴ * W B i * V A j = V A j) := by
  dsimp only
  apply controlled_of_effective (effectiveEncode τ encode) (effectiveDecode decode)
    C hd (effectiveEncode_tp τ encode) (effectiveDecode_tp decode) hdiag
  · intro ρ σ
    simp only [effectiveEncode_act]
    exact hpass ρ σ
  · intro E
    simp only [effectiveDecode_act, effectiveEncode_act]
    exact himpl E

#print axioms controlled_of_physical

end Passive4
