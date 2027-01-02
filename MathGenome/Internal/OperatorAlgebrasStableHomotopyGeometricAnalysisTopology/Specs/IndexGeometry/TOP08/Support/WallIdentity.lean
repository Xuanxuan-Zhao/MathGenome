import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.UnitaryBlocks

noncomputable section
namespace IndexGeometry.TOP08.Unitary.Wall
open Quadratic KTheoryFoundations ElementaryBlockFactorization
open scoped Matrix
universe u
variable {G : Type u} [Group G] {n : ℕ}

def diag (a b : Sq G n) := blockMatrix a 0 0 b

def mat (k : ℕ) (a b c d : Sq G n) :=
  blockMatrix (blockMatrix (-b) a (-d) c) (diag (epsilon G k • a) d)
    0 (blockMatrix (-(epsilon G k • c)) d (-a) (epsilon G k • b))

def prime (k : ℕ) (a b c d : Sq G n) :=
  blockMatrix (blockMatrix 1 (adj d) (-a) (epsilon G k • (b * adj c)))
    (diag (-(adj d * b)) (b * adj a)) 0
    (blockMatrix (epsilon G k • (adj c * b)) (adj a) (-d) 1)

def identitySpec : Prop := ∀ {G : Type u} [Group G] {k n : ℕ}
    (A : finiteSU G k n) (a b c d : Sq G n), A.val.val = blockMatrix a b c d →
    ∃ (T T' : finiteSU G k (n+n)) (S B : finiteSU G k n)
      (L R : finiteSU G k (n+n)),
      T.val.val = mat k a b c d ∧ T'.val.val = prime k a b c d ∧
      simpleStabilizer T ∧ simpleStabilizer T' ∧
      S.val.val = blockMatrix 0 1 (epsilon G k • (1 : Sq G n)) 0 ∧
      B.val.val = J G n * A.val.val * J G n ∧
      (∀ x y, L.val.val *ᵥ interleave x y =
        interleave (S.val.val *ᵥ x) ((A⁻¹).val.val *ᵥ y)) ∧
      (∀ x y, R.val.val *ᵥ interleave x y =
        interleave (B.val.val *ᵥ x) (S.val.val *ᵥ y)) ∧
      T * L = R * T'

def stableSpec : Prop := ∀ {G : Type u} [Group G] {k n : ℕ} (A : finiteSU G k n),
  ∃ C : finiteSU G k (n+n), toSU C ∈ RU G k ∧
    ∀ x y, C.val.val *ᵥ interleave x y =
      interleave (A.val.val *ᵥ x) ((A⁻¹).val.val *ᵥ y)

end IndexGeometry.TOP08.Unitary.Wall
