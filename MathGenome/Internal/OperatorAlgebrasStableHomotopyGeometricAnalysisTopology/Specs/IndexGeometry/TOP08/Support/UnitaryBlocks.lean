import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Unitary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.QuadraticAlgebra

noncomputable section
namespace IndexGeometry.TOP08.Unitary
open Quadratic KTheoryFoundations ElementaryBlockFactorization
open scoped Matrix
universe u
abbrev Sq (G : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) (Lambda G)
variable {G : Type u} [Group G] {n : ℕ}

def adj (M : Sq G n) : Sq G n := Matrix.of fun i j => bar (M j i)

def H (P : FiniteGL (Lambda G) n) : Sq G (n+n) :=
  blockMatrix P.val 0 0 (adj (P⁻¹).val)

def J (G : Type u) [Group G] (n : ℕ) : Sq G (n+n) :=
  blockMatrix 1 0 0 (-1 : Sq G n)

def interleave (x y : Columns G (n+n)) : Columns G ((n+n)+(n+n)) :=
  Fin.append (Fin.append (x ∘ Fin.castAdd n) (y ∘ Fin.castAdd n))
    (Fin.append (x ∘ Fin.natAdd n) (y ∘ Fin.natAdd n))

namespace BlockSpec
def factor : Prop := ∀ {G : Type u} [Group G] {k n : ℕ} (A : finiteSU G k n),
  simpleStabilizer A ↔ ∃ (P : FiniteGL (Lambda G) n) (D : Sq G n),
    Simple P ∧ A.val.val = H P * (upperBlock (D - epsilon G k • adj D)).val

def swap : Prop := ∀ (G : Type u) [Group G] (k n : ℕ),
  ∃ S : finiteSU G k n, toSU S ∈ RU G k ∧
    S.val.val = blockMatrix 0 1 (epsilon G k • (1 : Sq G n)) 0

def graph : Prop := ∀ {G : Type u} [Group G] {k n : ℕ} (A : finiteSU G k n),
  ∃ (B : finiteSU G k n) (C : finiteSU G k (n+n)),
    B.val.val = J G n * A.val.val * J G n ∧ toSU C ∈ RU G k ∧
    ∀ x y, C.val.val *ᵥ interleave x y =
      interleave (A.val.val *ᵥ x) (B.val.val *ᵥ y)
end BlockSpec
end IndexGeometry.TOP08.Unitary
