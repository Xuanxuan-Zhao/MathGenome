import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace GeoVolumeTwo.MotDensity
open MotSite

def Chain (X : Scheme.{u}) : ℕ → X → Prop
  | 0, _ => True
  | n+1, x => ∃ y : X, y ⤳ x ∧ y ≠ x ∧ Chain X n y

def D (X : Scheme.{u}) (r : ℕ) (B : X.Opens) : Prop :=
  ∀ x : X, x ∉ B → Chain X r x

abbrev part {k : Type u} [Field k] (X : SchemeOverRing k) (B : X.left.Opens) :
    SchemeOverRing k := Over.mk (B.ι ≫ X.hom)

end GeoVolumeTwo.MotDensity

namespace Specs.GeoVolumeTwo.MotDensity
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.MotDensity _root_.GeoVolumeTwo.MotSite

def densityType := ∀ X : Scheme.{u}, ℕ → X.Opens → Prop
def densityValue : densityType.{u} := D

def composition : Prop := ∀ {X Y Z : Scheme.{u}} (i : Z ⟶ Y) (j : Y ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (r : ℕ),
    D X r j.opensRange → D Y r i.opensRange → D X r (i ≫ j).opensRange

def triviality : Prop := ∀ (X : Scheme.{u}) (r : ℕ) (B : X.Opens),
    topologicalKrullDim X < (r : WithBot ℕ∞) → D X r B → B = ⊤

/-- Restrict the base to B, the open side by base change and the étale side
by first taking A and then changing base. The last three conditions ensure
factorization of both projections and of the induced map on overlaps. -/
def refinement : Prop := ∀ {k : Type u} [Field k] {X U V : SchemeOverRing k}
    (j : U ⟶ X) (p : V ⟶ X), smProperty k X → smProperty k U → smProperty k V →
    Elementary j.left p.left → ∀ (n : ℕ) (U₀ : U.left.Opens) (V₀ : V.left.Opens)
    (W₀ : (pullback j.left p.left).Opens),
    D U.left (n+1) U₀ → D V.left (n+1) V₀ → D _ n W₀ →
    ∃ (B : X.left.Opens) (A : V.left.Opens),
      D X.left (n+1) B ∧ smProperty k (part X B) ∧ smProperty k (part V A) ∧
      Elementary (pullback.snd j.left B.ι) (pullback.snd (A.ι ≫ p.left) B.ι) ∧
      (∀ x : U.left, j.left x ∈ B → x ∈ U₀) ∧
      (∀ y : V.left, p.left y ∈ B → y ∈ A → y ∈ V₀) ∧
      (∀ w : ↥(pullback j.left p.left), p.left (pullback.snd j.left p.left w) ∈ B →
        pullback.snd j.left p.left w ∈ A → w ∈ W₀)

end Specs.GeoVolumeTwo.MotDensity
