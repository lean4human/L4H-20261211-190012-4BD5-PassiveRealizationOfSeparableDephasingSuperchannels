import EffectiveKraus
import PermutationProbe
import Obstruction
import Witness

open Matrix
open scoped BigOperators ComplexOrder

namespace Passive4

theorem witness_impossible
    {r : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (A : α → Matrix (Fin 4 × Fin r) (Fin 4) ℂ)
    (B : β → Matrix (Fin 4) (Fin 4 × Fin r) ℂ)
    (v : Fin 4 → Matrix (Fin r) α ℂ)
    (hv : ∀ s j m a, A a (s,m) j = if s=j then v j m a else 0)
    (himpl : ∀ E : KrausChannel (Fin 4) (Fin 4),
      choi 4 (fun X => krausAct B (onSystem E (krausAct A X))) =
        Matrix.hadamard C (choi 4 (act E)))
    (hcov : ∀ j l, v j * (v j)ᴴ = v l * (v l)ᴴ)
    (htrace : ∀ j, Matrix.trace (v j * (v j)ᴴ) = 1)
    (hiso : ∀ i j, (blockRow B i i)ᴴ * blockRow B i i * v j = v j) : False := by
  classical
  let π : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have π0 : π 0 = 2 := by decide
  have π1 : π 1 = 3 := by decide
  have π2 : π 2 = 0 := by decide
  have π3 : π 3 = 1 := by decide
  obtain ⟨h00,h10,h01,h11⟩ := C_signs
  apply controlled_obstruction v (fun i => blockRow B i i) hcov htrace hiso
  · simpa using (probe_trace_entry (by decide) A B v hv C himpl (Equiv.refl _) 0 1).trans h00
  · simpa only [π2,π3] using
      (by simpa only [π2,π3] using probe_trace_entry (by decide) A B v hv C himpl π 2 3 :
      Matrix.trace ((blockRow B 2 2 * v 0) * (blockRow B 3 3 * v 1)ᴴ) = C (2,0) (3,1)).trans h10
  · exact (by simpa only [π0,π1] using probe_trace_entry (by decide) A B v hv C himpl π 0 1 :
      Matrix.trace ((blockRow B 0 0 * v 2) * (blockRow B 1 1 * v 3)ᴴ) = C (0,2) (1,3)).trans h01
  · simpa using (probe_trace_entry (by decide) A B v hv C himpl (Equiv.refl _) 2 3).trans h11

#print axioms witness_impossible

end Passive4
