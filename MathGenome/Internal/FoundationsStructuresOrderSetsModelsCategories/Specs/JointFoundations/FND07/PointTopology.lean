import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Frames

universe u
namespace Specs.JointFoundations.FND07.PointTopology
open Specs.JointFoundations.FND07.Frames TopologicalSpace

variable {L : Type u} [Order.Frame L]

def CompletelyPrimeFilter (F : Set L) : Prop :=
  ⊤ ∈ F ∧ ⊥ ∉ F ∧
  (∀ a b : L, a ∈ F → a ≤ b → b ∈ F) ∧
  (∀ a b : L, a ∈ F → b ∈ F → a ⊓ b ∈ F) ∧
  ∀ S : Set L, sSup S ∈ F → ∃ a ∈ S, a ∈ F

@[instance_reducible] def pointTopology (L : Type u) [Order.Frame L] : TopologicalSpace (Point L) :=
  generateFrom (Set.range sigma)

def pointJoinType : Prop :=
  ∀ {L : Type u} [Order.Frame L] (p : Point L) (S : Set L),
    p (sSup S) ↔ ∃ a ∈ S, p a

def pointFiltersType : Prop :=
  ∀ (L : Type u) [Order.Frame L],
    ∃ e : Point L ≃ {F : Set L // CompletelyPrimeFilter F},
      (∀ p a, a ∈ (e p).val ↔ p a) ∧
      (∀ F a, e.symm F a ↔ a ∈ F.val)

def sigmaUnionType : Prop :=
  ∀ {L : Type u} [Order.Frame L] (V : Set (Set (Point L))),
    V ⊆ Set.range sigma → ⋃₀ V = sigma (sSup (sigma ⁻¹' V))

def sigmaOpenType : Prop :=
  ∀ {L : Type u} [Order.Frame L] (U : Set (Point L)),
    @IsOpen _ (pointTopology L) U ↔ ∃ a : L, sigma a = U

def sigmaSurjectionType : Prop :=
  ∀ (L : Type u) [Order.Frame L],
    letI := pointTopology L
    ∃ f : FrameHom L (Opens (Point L)), Function.Surjective f ∧
      ∀ a, (f a : Set (Point L)) = sigma a

end Specs.JointFoundations.FND07.PointTopology
