import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaParamFiniteScalars

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.GeoVolumeTwo.EtaParamFiniteScalars

universe u
noncomputable section
namespace GeoVolumeTwo.EtaParamFiniteScalars
set_option backward.isDefEq.respectTransparency false

theorem finiteProjective {P Z V : Scheme.{u}} (z : Z ⟶ P) [IsFinite z] [Flat z]
    [LocallyOfFinitePresentation z] [IsAffine V] (p : V ⟶ P) :
    letI := (pullback.snd z p).appTop.hom.toAlgebra
    Module.Finite Γ(V, ⊤) Γ(pullback z p, ⊤) ∧ Module.Projective Γ(V, ⊤) Γ(pullback z p, ⊤) := by
  let d := pullback.snd z p
  let := d.appTop.hom.toAlgebra
  have : Module.Finite Γ(V, ⊤) Γ(pullback z p, ⊤) := d.finite_appTop
  have : Module.Flat Γ(V, ⊤) Γ(pullback z p, ⊤) := d.flat_appTop
  have : Algebra.FinitePresentation Γ(V, ⊤) Γ(pullback z p, ⊤) := d.finitePresentation_appTop
  have := Module.FinitePresentation.of_finite_of_finitePresentation Γ(V, ⊤) Γ(pullback z p, ⊤)
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

private theorem changeOfRings {A B C D : CommRingCat.{u}} (a : A ⟶ B) (b : A ⟶ C)
    (c : B ⟶ D) (d : C ⟶ D) (H : IsPushout a b c d) :
    letI := a.hom.toAlgebra
    letI := b.hom.toAlgebra
    letI := c.hom.toAlgebra
    letI := (c.hom.comp a.hom).toAlgebra
    letI : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∃ L : C →ₗ[A] D, (∀ x, L x = d x) ∧ IsBaseChange B L := by
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  let := c.hom.toAlgebra
  let := (c.hom.comp a.hom).toAlgebra
  let : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let := d.hom.toAlgebra
  have : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom H.w)
  have hp : Algebra.IsPushout A B C D := CommRingCat.isPushout_iff_isPushout.mp H
  exact ⟨_, fun _ => rfl, hp.out⟩

theorem baseChange {P Z V W : Scheme.{u}} (z : Z ⟶ P) [IsFinite z] [IsAffine V] [IsAffine W]
    (p : V ⟶ P) (q : W ⟶ P) (f : W ⟶ V) (h : f ≫ p = q) :
    letI := f.appTop.hom.toAlgebra
    letI := (pullback.snd z p).appTop.hom.toAlgebra
    letI := (pullback.snd z q).appTop.hom.toAlgebra
    letI := ((pullback.snd z q).appTop.hom.comp f.appTop.hom).toAlgebra
    letI : IsScalarTower Γ(V, ⊤) Γ(W, ⊤) Γ(pullback z q, ⊤) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∃ L : Γ(pullback z p, ⊤) →ₗ[Γ(V, ⊤)] Γ(pullback z q, ⊤),
      (∀ x, L x = (induced z p q f h).appTop x) ∧ IsBaseChange Γ(W, ⊤) L := by
  have hs : IsPullback (pullback.fst z q) (pullback.snd z q) z (f ≫ p) := by
    rw [h]
    exact .of_hasPullback _ _
  have ht : IsPullback (induced z p q f h) (pullback.snd z q) (pullback.snd z p) f :=
    by
      apply IsPullback.of_right _ (by simp [induced]) (IsPullback.of_hasPullback z p)
      simpa only [induced, pullback.lift_fst] using hs
  exact changeOfRings _ _ _ _ (isPushout_appTop_of_isPullback ht.flip)

theorem identity {P Z V : Scheme.{u}} (z : Z ⟶ P) (p : V ⟶ P) (h : 𝟙 V ≫ p = p) :
    (induced z p p (𝟙 V) h).appTop = 𝟙 _ := by
  have he : induced z p p (𝟙 V) h = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [induced]
  rw [he, Scheme.Hom.id_appTop]

theorem composition {P Z V W U : Scheme.{u}} (z : Z ⟶ P) (p : V ⟶ P) (q : W ⟶ P) (r : U ⟶ P)
    (f : W ⟶ V) (g : U ⟶ W) (h : f ≫ p = q) (k : g ≫ q = r) (l : (g ≫ f) ≫ p = r) :
    (induced z p r (g ≫ f) l).appTop =
      (induced z p q f h).appTop ≫ (induced z q r g k).appTop := by
  rw [← Scheme.Hom.comp_appTop]
  congr 1
  apply pullback.hom_ext <;> simp [induced]

end GeoVolumeTwo.EtaParamFiniteScalars
