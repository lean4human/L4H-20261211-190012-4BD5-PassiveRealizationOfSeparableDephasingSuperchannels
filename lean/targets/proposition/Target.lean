import Mathlib

open scoped BigOperators ComplexOrder Kronecker MatrixOrder

def wishpool_target_prop : Prop :=
  let Mat (ι κ : Type) := Matrix ι κ ℂ
  let Density (ι : Type) [Fintype ι] :=
    {ρ : Mat ι ι // ρ.PosSemidef ∧ Matrix.trace ρ = 1}
  let KrausChannel (ι κ : Type) [Fintype κ] [DecidableEq ι] :=
    Σ n : ℕ, {K : Fin n → Mat κ ι // (∑ a, (K a).conjTranspose * K a) = 1}
  let act {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (E : KrausChannel ι κ) (X : Mat ι ι) : Mat κ κ :=
    ∑ a : Fin E.1, E.2.1 a * X * (E.2.1 a).conjTranspose
  let onSystem {d r : ℕ} (E : KrausChannel (Fin d) (Fin d))
      (X : Mat (Fin d × Fin r) (Fin d × Fin r)) : Mat (Fin d × Fin r) (Fin d × Fin r) :=
    fun (i, a) (k, b) => act E (fun j l => X (j, a) (l, b)) i k
  let traceSystem {d r : ℕ}
      (X : Mat (Fin d × Fin r) (Fin d × Fin r)) : Mat (Fin r) (Fin r) :=
    fun a b => ∑ i : Fin d, X (i, a) (i, b)
  let traceMemory {d r : ℕ}
      (X : Mat (Fin d × Fin r) (Fin d × Fin r)) : Mat (Fin d) (Fin d) :=
    fun i k => ∑ a : Fin r, X (i, a) (k, a)
  let choi (d : ℕ) (F : Mat (Fin d) (Fin d) → Mat (Fin d) (Fin d)) :
      Mat (Fin d × Fin d) (Fin d × Fin d) :=
    fun (i, j) (k, l) => (d : ℂ)⁻¹ * F (Matrix.single j l 1) i k
  ∀ d : ℕ, 3 ≤ d → ∀ C : Mat (Fin d × Fin d) (Fin d × Fin d),
    C.PosSemidef → (∀ p, C p p = 1) →
    (∀ i k j l : Fin d, C (i, j) (i, l) = C (k, j) (k, l)) →
    (∀ i k j l : Fin d, i ≠ k → C (i, j) (k, j) = C (i, l) (k, l)) →
    (∃ (n : ℕ) (q : Fin n → ℝ) (P Q : Fin n → Density (Fin d)),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a) = 1 ∧
        (((d : ℝ) ^ 2)⁻¹ • C) =
          ∑ a, q a • Matrix.kronecker (P a).1 (Q a).1) →
    ∃ (rIn r rOut : ℕ), 0 < rIn ∧ 0 < r ∧ 0 < rOut ∧
      ∃ (τ : Density (Fin rIn))
        (encode : KrausChannel (Fin d × Fin rIn) (Fin d × Fin r))
        (decode : KrausChannel (Fin d × Fin r) (Fin d × Fin rOut)),
        (∀ ρ σ : Density (Fin d),
          traceSystem (act encode (Matrix.kronecker ρ.1 τ.1)) =
            traceSystem (act encode (Matrix.kronecker σ.1 τ.1))) ∧
        (∀ E : KrausChannel (Fin d) (Fin d),
          choi d (fun X => traceMemory (act decode (onSystem E
            (act encode (Matrix.kronecker X τ.1))))) =
              Matrix.hadamard C (choi d (act E)))
