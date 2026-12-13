import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDay
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverse
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtension
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Inversion
open Extension Relations CompactSmash MotYonedaFree MotYonedaFree.Transport

variable {A P : SSet.{u+1}}

/-- Project an arrow of cocones from a colimit to the image cocone. -/
def comparisons (j : A ⟶ P) : Set (Arrow P) :=
  {a | ∃ (J : SSet.{u+1}), Filtered.Below Cardinal.aleph0.{u} J ∧
    ∃ (f : J ⟶ A) (c : Vertex (cocones f)) (d b : Vertex (cocones (f ≫ j))),
      IsColimit f c ∧ Diagram.imageCocone j f c d ∧ IsColimit _ b ∧
      ∃ e : SSet.Edge b d, (e.map (first _ _)).edge = a}

def relations {B : SSet.{u+1}} (i : A ⟶ B) (y : B ⟶ P) (t : P ⊗ P ⟶ P) :
    Set (Arrow P) :=
  comparisons (i ≫ y) ∪ {a | ∃ (b : Vertex B) (r : Arrow P), r ∈ comparisons (i ≫ y) ∧
    (lift (𝟙 P) (SSet.const (y.app _ b)) ≫ t).app _ r = a}

variable {C D E : SM.{u}}

def Restricts (j : Vertex (strong C D)) (E : SM.{u})
    (X : (strong D E).Subcomplex) (Y : (strong C E).Subcomplex) : Prop :=
  ∃ (r : X.toSSet ⟶ Y.toSSet) (h : X.toSSet ⟶ Mapping Δ[2] diagrams),
    WeakEquivalence r ∧
    h ≫ edgeRestriction _ 2 = SSet.const j.val.2 ∧
    h ≫ edgeRestriction _ 0 = X.ι ≫ forgetEndpoints _ _ ∧
    h ≫ edgeRestriction _ 1 = r ≫ Y.ι ≫ forgetEndpoints _ _

def Universal (T : Vertex (base C)) (j : Vertex (strong C D)) : Prop :=
  ∀ E : SM.{u}, Presentable.{u+1,u} (base E) → Day.Compatible.{u,u+1} E →
    Restricts j E (Day.leftMaps.{u,u+1} D E)
      (selected C E fun f => Preserves.{u+1,u} f ∧ Inverse.Invertible E.val (f.app _ T))

def Reflects (S : Set (Arrow P)) (L : P ⟶ A) : Prop :=
  Presentable.{u+1,u} A ∧ Preserves.{u+1,u} L ∧ Inverts S L ∧
    Relations.Universal.{u+1,u} S L ∧ ∃ r, LocalImage S r ∧ UnitProperty S L r

/-- Compare the two composites on compacts inside the category of
finite-pointed-set diagrams, retaining all monoidal structure. -/
def Square {K B H : SM.{u}} (a : Vertex (strong K C)) (i : Vertex (strong K B))
    (y : Vertex (strong B H)) (l : Vertex (strong H D)) (j : Vertex (strong C D)) : Prop :=
  ∃ x z w : diagrams.{u} _⦋2⦌,
    diagrams.δ 2 x = SSet.yonedaEquiv (unname i.val.2) ∧
    diagrams.δ 0 x = SSet.yonedaEquiv (unname y.val.2) ∧
    diagrams.δ 2 z = diagrams.δ 1 x ∧
    diagrams.δ 0 z = SSet.yonedaEquiv (unname l.val.2) ∧
    diagrams.δ 2 w = SSet.yonedaEquiv (unname a.val.2) ∧
    diagrams.δ 0 w = SSet.yonedaEquiv (unname j.val.2) ∧ diagrams.δ 1 z = diagrams.δ 1 w

structure Presentation (C D : SM.{u}) (T : Vertex (base C)) (j : Vertex (strong C D)) where
  K : SM.{u}
  B : SM.{u}
  H : SM.{u}
  smallK : Small.{u} (base K).N
  smallB : Small.{u} (base B).N
  a : Vertex (strong K C)
  k : base K ⟶ base C
  underlying : Underlying a k
  compact : ∃ b : base K ⟶ (compacts (base C)).toSSet, CategoricalEquivalence b ∧
    NaturallyEquivalent k (b ≫ (compacts (base C)).ι)
  t : Vertex (base K)
  representsT : Inverse.Same (k.app _ t) T
  i : Vertex (strong K B)
  f : base K ⟶ base B
  inclusion : Underlying i f
  inverse : Inverse.Invertible B.val (f.app _ t)
  free : ∀ E : SM.{u}, Restricts i E ⊤
    (selected K E fun g => Inverse.Invertible E.val (g.app _ t))
  y : Vertex (strong B H)
  h : base B ⟶ base H
  yoneda : Underlying y h
  presheaf : ∃ (p : base B ⟶ Yoneda.presheaves (base B))
      (q : Yoneda.presheaves (base B) ⟶ base H),
    Yoneda.represents p ∧ CategoricalEquivalence q ∧ NaturallyEquivalent h (p ≫ q)
  presentable : Presentable.{u+1,u} (base H)
  tensor : base H ⊗ base H ⟶ base H
  day : Day.Tensor H tensor
  separate : Day.Separately.{u,u+1} tensor
  extension : Day.Universal.{u,u+1} (F := B) (G := H) y
  l : Vertex (strong H D)
  L : base H ⟶ base D
  descends : Underlying l L
  reflection : Reflects (relations f h tensor) L
  finite : FinitePreserving (f ≫ h ≫ L)
  square : Square a i y l j

/-- Uniform in the compact object, including every cofiber of a pointed
representable section by Result.pointed, in particular infinity in P¹. -/
def Expected.inversion : Prop :=
  ∀ (k : Type u) [Field k], ∃ (M : Motivic.Model k) (p : Pointed.Construction M),
    Result p ∧ ∃ (C : SM.{u}) (e : base C ⟶ category p),
      Extension.Tensor C p.sm e ∧
      ∀ T : Vertex (category p), Compact.{u+1,u} T →
        ∃ (x : Vertex (base C)) (D : SM.{u}) (j : Vertex (strong C D))
          (F : base C ⟶ base D) (σ : category p ⟶ base D),
          Inverse.Same (e.app _ x) T ∧ Presentable.{u+1,u} (base D) ∧
          Day.Compatible.{u,u+1} D ∧ Underlying j F ∧ Preserves.{u+1,u} F ∧
          NaturallyEquivalent (e ≫ σ) F ∧ Preserves.{u+1,u} σ ∧
          Inverse.Invertible D.val (σ.app _ T) ∧ Nonempty (Presentation C D x j) ∧
          Universal x j
end GeoVolumeTwo.Mot.Inversion
