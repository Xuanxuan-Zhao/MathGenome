import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiSupports

open GeoVolumeTwo.Betti P202Specs.RelativeFundamentalClass
namespace Specs.GeoVolumeTwo.BettiBoundaryVanishing

def sandwich : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {B : Set T},
    Polyhedral (boundaryPair T B) → ∀ {S W : Set T}, IsClosed S → IsOpen W → S ⊆ W →
    ∃ V : Set T, S ⊆ V ∧ V ⊆ W ∧ Polyhedral (boundaryPair T V)

def inside : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {B : Set T},
    Polyhedral (boundaryPair T B) → ∀ {S W : Set B}, IsClosed S → IsOpen W → S ⊆ W →
    ∃ V : Set B, S ⊆ V ∧ V ⊆ W ∧ Polyhedral (boundaryPair B V)

def vanishing : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {A B : Set T},
    A ⊆ B → Polyhedral (boundaryPair T A) → Polyhedral (boundaryPair T B) →
    ∀ n : ℕ, (∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U.Nonempty →
      ∀ f : U → T, Continuous f → Function.Injective f → (∀ x, f x ∈ B \ A) → False) →
    Subsingleton (H (Triple.subspacePair A B) n)

end Specs.GeoVolumeTwo.BettiBoundaryVanishing
