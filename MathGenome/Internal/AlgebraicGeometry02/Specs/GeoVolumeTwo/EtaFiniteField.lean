import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.FieldTheory.KrullTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFiniteField
variable (K : Type u) [Field K]
abbrev G := SeparableClosure K ≃ₐ[K] SeparableClosure K

def onPoint (g : G K) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) ⟶
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toAlgHom.toRingHom)) (by
    simp only [Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : K →+* SeparableClosure K => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext g.commutes))

abbrev Fiber (X : SchemeOverRing K) := FieldPoint X (SeparableClosure K)

def act {X : SchemeOverRing K} (g : G K) (x : Fiber K X) : Fiber K X :=
  onPoint K g ≫ x
end GeoVolumeTwo.EtaFiniteField

namespace Specs.GeoVolumeTwo.EtaFiniteField
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.EtaFiniteField

/-- Continuity for the discrete topology amounts to open stabilizers. -/
def finiteContinuous : Prop :=
  ∀ (K : Type u) [Field K],
  ∀ (X : SchemeOverRing K) [IsFinite X.hom] [Etale X.hom],
    Finite (Fiber K X) ∧
    (∀ x : Fiber K X, act K 1 x = x) ∧
    (∀ (g h : G K) (x : Fiber K X), act K (g * h) x = act K g (act K h x)) ∧
    ∀ x : Fiber K X, IsOpen {g : G K | act K g x = x}

/-- Postcomposition on geometric fibres. -/
def fullyFaithful : Prop :=
  ∀ (K : Type u) [Field K],
  ∀ (X Y : SchemeOverRing K) [IsFinite X.hom] [Etale X.hom] [IsFinite Y.hom] [Etale Y.hom],
    (∀ (f : X ⟶ Y) (g : G K) (x : Fiber K X), act K g x ≫ f = act K g (x ≫ f)) ∧
    ∀ F : Fiber K X → Fiber K Y, (∀ g x, F (act K g x) = act K g (F x)) →
      ∃! f : X ⟶ Y, ∀ x, x ≫ f = F x

def essentiallySurjective : Prop :=
  ∀ (K : Type u) [Field K],
  ∀ (S : Type u) [Finite S] [MulAction (G K) S],
    (∀ s : S, IsOpen {g : G K | g • s = s}) →
    ∃ (X : SchemeOverRing K) (_ : IsFinite X.hom) (_ : Etale X.hom)
      (e : S ≃ Fiber K X), ∀ g s, e (g • s) = act K g (e s)

def decomposition : Prop :=
  ∀ (K : Type u) [Field K],
  ∀ (X : SchemeOverRing K) [Etale X.hom],
    ∃ (I : Type u) (L : I → Type u) (_ : ∀ i, Field (L i)) (_ : ∀ i, Algebra K (L i))
      (_ : ∀ i, Module.Finite K (L i) ∧ Algebra.IsSeparable K (L i))
      (e : (∐ fun i => Spec (CommRingCat.of (L i))) ≅ X.left),
      ∀ i, Sigma.ι _ i ≫ e.hom ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K (L i)))

def split : Prop :=
  ∀ (K : Type u) [Field K],
  ∀ [IsSepClosed K], (∀ (A : Type u) [CommRing A] [Algebra K A] [Algebra.Etale K A],
      ∃ (I : Type u) (_ : Finite I), Nonempty (A ≃ₐ[K] (I → K))) ∧
    ∀ (X : SchemeOverRing K) [IsFinite X.hom] [Etale X.hom],
      ∃ (I : Type u) (_ : Finite I) (e : (∐ fun _ : I => Spec (CommRingCat.of K)) ≅ X.left),
        ∀ i, Sigma.ι _ i ≫ e.hom ≫ X.hom = 𝟙 _
end Specs.GeoVolumeTwo.EtaFiniteField
