import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Factor
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WoodinSize

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u w
namespace PC2D1.FND06.D01_09c1
noncomputable section
variable {V : Type u} [Nonempty V] {B : Base V V}

/-- A transitive presentation of the actual extender quotient.
The commuting equation identifies the embedding on every constant. -/
def Collapsed (E : Short B) (rank : Rep B → Ordinal.{w}) (M : Set V) (h : V → M) :=
  Core.classEmbedding B.r M h ∧ Core.criticalPoint B.r M h B.κ ∧
  ∃ c : Ult E rank ≃ M,
    (∀ x y, edge E rank x y ↔ B.r (c x).val (c y).val) ∧
    ∀ q (f : Fn B), (∀ i, value f i = q) → ∀ b, c (name E rank (f,b)) = h q

def size : Prop := WoodinSize.Expected.size.{u}

def moving : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
  ∀ δ, Woodin.IsWoodin r δ → ∀ H κ, Woodin.StrongBelow r δ H κ →
  ∀ l, r κ l → r l δ → Core.satisfies r (Core.stronglyInaccessible ()) (fun _ => l) →
  ∃ B : Base V V, B.r = r ∧ UniverseBase B ∧ B.κ = κ ∧ B.support = l ∧
  ∃ E : Extender B,
    (∀ R T, Core.hierarchy r R T → Reflection.Def₂ r R → ∀ D, T δ D → r E.graph D) ∧
    ∀ rank : Rep B → Ordinal.{w}, ∃ M h, Collapsed E.toShort rank M h ∧
      (l = (h κ).val ∨ r l (h κ).val) ∧
      (∃ A, (∀ i, r i A ↔ r i H ∧ r i κ) ∧ ∀ i, r i l → (r i (h A).val ↔ r i H)) ∧
      (∀ R T, Core.hierarchy r R T → Reflection.Def₂ r R → ∀ L, T l L → ∀ x, r x L → x ∈ M) ∧
      (∀ ξ, r ξ l → ∀ X, Core.setIncl r X ξ → X ∈ M) ∧
      ∃ X, Core.setIncl r X l ∧ X ∉ M

def fixation : Prop :=
  ∀ {V : Type u} [Nonempty V] {B : Base V V}, UniverseBase B →
  SetTheory.models B.r Core.ZFC → ∀ δ, Woodin.IsWoodin B.r δ →
  ∀ R T, Core.hierarchy B.r R T → Reflection.Def₂ B.r R → ∀ D, T δ D →
  ∀ E : Extender B, B.r E.graph D → ∀ rank : Rep B → Ordinal.{w},
    ∃ M h, Collapsed E.toShort rank M h ∧ (h δ).val = δ
end
end PC2D1.FND06.D01_09c1
