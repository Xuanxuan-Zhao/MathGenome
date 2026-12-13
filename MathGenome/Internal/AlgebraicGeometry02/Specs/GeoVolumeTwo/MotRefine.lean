import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v
namespace GeoVolumeTwo.MotRefine
open MotSite

/-- The complements of the opens in the chain are the closed filtration.
Each successive difference has its reduced structure and a section. -/
inductive Splits {ι : Type v} {X : Scheme.{u}} {Y : ι → Scheme.{u}}
    (p : ∀ i, Y i ⟶ X) : Set X → Prop
  | empty : Splits p ∅
  | step {U V : Set X} (prev : Splits p U) (lt : U ⊂ V) (op : IsOpen V)
      {Z : Scheme.{u}} (z : Z ⟶ X) (red : IsReduced Z) (imm : IsImmersion z)
      (image : Set.range z = V \ U) (i : ι) (s : Z ⟶ Y i) (sec : s ≫ p i = z) :
      Splits p V

/-- A finite binary tree in the slice. Every nonempty leaf factors
through an original member, and the two branches come from an elementary square. -/
inductive Refines {k : Type u} [Field k] {ι : Type v} {X : SchemeOverRing k}
    {Y : ι → SchemeOverRing k} (p : ∀ i, Y i ⟶ X) :
    {T : Scheme.{u}} → (T ⟶ X.left) → Prop
  | empty {T} (t : T ⟶ X.left) (h : IsEmpty T) : Refines p t
  | leaf {T} (t : T ⟶ X.left) (i : ι) (a : T ⟶ (Y i).left)
      (fac : a ≫ (p i).left = t) : Refines p t
  | square {T U V : Scheme.{u}} (t : T ⟶ X.left) (j : U ⟶ T) (q : V ⟶ T)
      (elem : Elementary j q)
      (hu : smProperty k (Over.mk ((j ≫ t) ≫ X.hom)))
      (hv : smProperty k (Over.mk ((q ≫ t) ≫ X.hom)))
      (left : Refines p (j ≫ t)) (right : Refines p (q ≫ t)) : Refines p t
end GeoVolumeTwo.MotRefine

namespace Specs.GeoVolumeTwo.MotRefine
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.MotSite _root_.GeoVolumeTwo.MotRefine

def filtration : Prop := ∀ {ι : Type v} {X : Scheme.{u}} [IsNoetherian X]
  {Y : ι → Scheme.{u}} (p : ∀ i, Y i ⟶ X), Cover p → Splits p Set.univ

def refineOpen : Prop := ∀ {k : Type u} [Field k] {ι : Type v}
  {X : SchemeOverRing k} {Y : ι → SchemeOverRing k} (p : ∀ i, Y i ⟶ X),
  smProperty k X → (∀ i, smProperty k (Y i)) → (∀ i, Etale (p i).left) →
  ∀ {T : Scheme.{u}} (t : T ⟶ X.left), IsOpenImmersion t →
  Splits (fun i => (p i).left) (Set.range t) → Refines p t

def refinement : Prop := ∀ {k : Type u} [Field k] {ι : Type v}
  {X : SchemeOverRing k} {Y : ι → SchemeOverRing k} (p : ∀ i, Y i ⟶ X),
  smProperty k X → (∀ i, smProperty k (Y i)) → Cover (fun i => (p i).left) →
  Refines p (𝟙 X.left) ∧ ∀ {T : SchemeOverRing k} (f : T ⟶ X), smProperty k T →
    Refines (fun i => changedMap (p i) f) (𝟙 T.left)
end Specs.GeoVolumeTwo.MotRefine
