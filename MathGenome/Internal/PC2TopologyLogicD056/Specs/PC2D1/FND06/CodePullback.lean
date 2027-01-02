import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FastCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_04

namespace PC2D1.FND06.CodePullback
open FND05 SequenceTrees Lightface BorelSyntax Presented FND04.PairData
noncomputable section
universe u
variable {X : Type u} [TopologicalSpace X]

/-- In a point expression a word carries the integer index of a basic ball. -/
def balls (D : Data X) (x : X) (w : Word ℕ) : Prop :=
  x ∈ @MetricNames.basic X D.metric D.centers (StringCodes.code w)

def evalRule (T : SequenceTrees.Tree ℕ) (P : Word ℕ → Prop)
    (A : Set (Word ℕ)) (s : Word ℕ) : Label → Prop
  | .test w => P w
  | .avoid w => ¬ P w
  | .yes => True
  | .no => False
  | .union => ∃ i : ℕ, s ++ [i] ∈ T.val ∧ s ++ [i] ∈ A
  | .inter => ∀ i : ℕ, s ++ [i] ∈ T.val → s ++ [i] ∈ A

def holds (T : SyntaxTree) (P : Word ℕ → Prop) : Prop :=
  ∃ A : Set (Word ℕ), (A ⊆ T.tree.val ∧
    ∀ s ∈ T.tree.val, s ∈ A ↔ evalRule T.tree P A s (T.label s)) ∧ [] ∈ A

def points (D : Data X) {z : Base} (T : Code z) : Set X :=
  {x | holds T.val (balls D x)}

def indices (z : Base) (T : SyntaxTree) (e d : ℕ) (b : Bool) : Prop :=
  Oracle.computes e (oracle z) (Oracle.characteristic (StringCodes.code '' T.tree.val)) ∧
  ∀ s ∈ T.tree.val, encode b (T.label s) ∈ Oracle.phi d (oracle z) (StringCodes.code s)

def center (z : Base) (D : Data X) (c : ℕ) : Prop :=
  ∀ a : Numbers 3, Oracle.characteristic {_t : ℕ |
    @dist X D.metric.toDist (D.centers (a 0)) (D.centers (a 1)) <
      (RationalCodes.rat (a 2) : ℝ)} 0 ∈
    Oracle.phi c (inputOracle z (Fin.elim0 : Reals 0)) (tupleT (List.ofFn a))

def pack (e d : ℕ) (b : Bool) (c : ℕ) := pairT (pairT e d) (pairT b.toNat c)

namespace Expected
def forward : Prop :=
  ∃ k l : ℕ → ℕ, Primrec k ∧ Primrec l ∧
  ∀ {z : Base} (T : Code z) e d b, indices z T.val e d b →
    ∃ U : Code z, indices z U.val (k (pack e d b 0)) (l (pack e d b 0)) false ∧
      ∀ {X : Type u} [TopologicalSpace X] (D : Data X) x,
        x ∈ points D U ↔ canonical D x ∈ denotes T

def backward : Prop :=
  ∃ k l : ℕ → ℕ, Primrec k ∧ Primrec l ∧
  ∀ {X : Type u} [TopologicalSpace X] {z : Base} (D : Data X) c, center z D c →
    ∀ (T : Code z) e d b, indices z T.val e d b →
    ∃ U : Code z, indices z U.val (k (pack e d b c)) (l (pack e d b c)) false ∧
      ∀ x p, Strict D p x → (p ∈ denotes U ↔ x ∈ points D T)

def translation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {z : Base} (D : Data X), Recursive z D →
    ∀ T : Code z, (∃ U : Code z, points D U = canonical D ⁻¹' denotes T) ∧
      ∃ U : Code z, ∀ x p, Strict D p x → (p ∈ denotes U ↔ x ∈ points D T)
end Expected
end
end PC2D1.FND06.CodePullback
