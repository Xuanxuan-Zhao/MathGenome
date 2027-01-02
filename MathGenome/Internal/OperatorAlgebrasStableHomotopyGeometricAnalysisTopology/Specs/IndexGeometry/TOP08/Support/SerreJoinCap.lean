import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SerreJoin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickCap

noncomputable section
namespace IndexGeometry.TOP08.SerreJoinCap
open DualCells SerreJoin ThickCap
variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
  {R : C(P,Y)} {B : Set P} {k p : ℕ}

abbrev Family (R : C(P,Y)) (B : Set P) (p : ℕ) :=
  ∀ i j, J R B i j →+ ZChain Y p

def horizontal (H : Family R B p) : ∀ i j, J R B i j →+ ZChain Y p
  | 0, _ => 0
  | i+1, j => (H i j).comp (h R B i j)

def vertical (H : Family R B p) : ∀ i j, J R B i j →+ ZChain Y p
  | _, 0 => 0
  | i, j+1 => (H i j).comp (v R B i j)

def aug (V : Co (integers P) k) (p : ℕ) (i j : ℕ) (z : J R B i j) : ZChain Y p :=
  if a : i = 0 then
    if b : k+p = j then integralImage R b V (ε R B j (a ▸ z)) else 0
  else 0

def row (E : ∀ i, J R B i k →+ ZChain Y i) (p i j : ℕ) (z : J R B i j) : ZChain Y p :=
  if a : i = p then
    if b : j = k then (-1 : ℤ)^(p*k) • E p (a ▸ b ▸ z) else 0
  else 0

def Expected : Prop :=
  ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (R : C(P,Y)) (B : Set P) {k : ℕ} (V : Co (integers P) k),
    cocycle (integers P) B V →
    ∃ E : ∀ i, J R B i k →+ ZChain Y i,
      (∀ i (s : Simplex R i k), E i (gen B s) = Finsupp.single s.σ (V s.τ)) ∧
      ∀ p, ∃ H : Family R B p, ∀ i j, i+j = p+k → i ≤ p → ∀ z : J R B i j,
        ∃ w : ZChain Y (p+1), SerreJoin.bd Y p w =
          aug V p i j z - row E p i j z - horizontal H i j z - vertical H i j z
end IndexGeometry.TOP08.SerreJoinCap
