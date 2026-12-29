import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SquareHamiltonExpansion

namespace JointExpansions.AN19.SquareUniformCancellation.Expected
open Commutator TopologicalSpace Set CommutatorSquare CompactComposition RealPrincipal.Geometry

def finite_remainder : Prop :=
  ∀ {n : ℕ} {m g : ℝ} {X : Set (E n)} {O : Opens (E n)}
    {r rstar : Sym n} {q c : Phase n → ℝ} {χ : E n → ℂ}
    {a f : ℝ → Phase n → ℝ} {P : ℝ → Sym n},
    IsCompact X → X ⊆ (O : Set _) →
    UniformSymbol univ 1 r → UniformSymbol univ 1 rstar →
    SymbolCutoff χ →
    IsSymbol O 1 (fun z => χ z.2 * q z) →
    IsSymbol O 0 (fun z => r z - χ z.2 * q z) →
    IsSymbol O 0 (fun z => (c z : ℂ)) →
    IsSymbol O (-1) (fun z => -Complex.I * (rstar z - r z) - c z) →
    (∀ z : Phase n, z.1 ∈ O → z.2 ≠ 0 → DifferentiableAt ℝ q z) →
    Bounds m g P → Bounds m g (fun ε z => (a ε z : ℂ)) →
    Bounds m g (fun ε z => (f ε z : ℂ)) →
    Bounds (m-1) g (fun ε z => P ε z - a ε z) →
    (∀ ε ∈ Icc (0:ℝ) 1, Base X (P ε) ∧ Base X (fun z => (a ε z : ℂ)) ∧
      Base X (fun z => (f ε z : ℂ))) →
    (∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n, z.1 ∈ O → 2 ≤ ‖z.2‖ →
      f ε z = -hamiltonAction q (a ε) z + c z * a ε z) →
    Bounds (m-1) g (fun ε z => -Complex.I *
      (expansion rstar (P ε) 2 z - expansion (P ε) r 2 z) - f ε z)

end JointExpansions.AN19.SquareUniformCancellation.Expected
