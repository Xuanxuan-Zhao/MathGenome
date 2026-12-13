import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiSupports

noncomputable section
open CategoryTheory Set P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass
namespace GeoVolumeTwo.Betti.CompactGluing

variable {T : Type} [TopologicalSpace T]

def atPoint {V : Set T} {x : T} (hx : x ∉ V) :
    boundaryPair T V ⟶ localPair T x :=
  ⟨𝟙 _, fun _ hy he => hx (he ▸ hy)⟩

def Detects (A R : Set T) (n : ℕ) : Prop :=
  ∀ V : Set T, A ⊆ V → Polyhedral (boundaryPair T V) →
    ∀ u v : H (boundaryPair T V) n, (∀ x ∈ R, ∀ hx : x ∉ V,
      push (atPoint hx) n u = push (atPoint hx) n v) → u = v

def Realizes {R : Set T} {n : ℕ} (o : ∀ x : T, x ∈ R → H (localPair T x) n)
    (K : Set T) : Prop :=
  ∃ u : H (supportedPair T K) n, ∀ (x : T) (hx : x ∈ K) (hr : x ∈ R),
    push (pointMap hx) n u = o x hr

def gluing : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {A R : Set T},
    Polyhedral (boundaryPair T A) → IsOpen R → Disjoint R A →
    ∀ (n : ℕ) (o : ∀ x : T, x ∈ R → H (localPair T x) n), Detects A R n →
    (∀ x ∉ A, ∃ W : Set T, IsOpen W ∧ x ∈ W ∧ Disjoint W A ∧
      ∀ K : Set T, IsCompact K → K ⊆ W → Realizes o K) →
    ∃ u : H (boundaryPair T A) n, ∀ (x : T) (hr : x ∈ R) (hx : x ∉ A),
      push (atPoint hx) n u = o x hr

end GeoVolumeTwo.Betti.CompactGluing
