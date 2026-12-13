import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Category.Ring.Constructions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaParamFiniteScalars

variable {P Z V W U : Scheme.{u}} (z : Z ⟶ P) (p : V ⟶ P) (q : W ⟶ P)

abbrev induced (f : W ⟶ V) (h : f ≫ p = q) : pullback z q ⟶ pullback z p :=
  pullback.lift (pullback.fst z q) (pullback.snd z q ≫ f)
    (by rw [Category.assoc, h, pullback.condition])

def finiteProjective : Prop :=
  ∀ {P Z V : Scheme.{u}} (z : Z ⟶ P) [IsFinite z] [Flat z]
    [LocallyOfFinitePresentation z] [IsAffine V] (p : V ⟶ P),
    letI := (pullback.snd z p).appTop.hom.toAlgebra
    Module.Finite Γ(V, ⊤) Γ(pullback z p, ⊤) ∧ Module.Projective Γ(V, ⊤) Γ(pullback z p, ⊤)

def baseChange : Prop :=
  ∀ {P Z V W : Scheme.{u}} (z : Z ⟶ P) [IsFinite z] [IsAffine V] [IsAffine W]
    (p : V ⟶ P) (q : W ⟶ P) (f : W ⟶ V) (h : f ≫ p = q),
    letI := f.appTop.hom.toAlgebra
    letI := (pullback.snd z p).appTop.hom.toAlgebra
    letI := (pullback.snd z q).appTop.hom.toAlgebra
    letI := ((pullback.snd z q).appTop.hom.comp f.appTop.hom).toAlgebra
    letI : IsScalarTower Γ(V, ⊤) Γ(W, ⊤) Γ(pullback z q, ⊤) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∃ L : Γ(pullback z p, ⊤) →ₗ[Γ(V, ⊤)] Γ(pullback z q, ⊤),
      (∀ x, L x = (induced z p q f h).appTop x) ∧ IsBaseChange Γ(W, ⊤) L

def identity : Prop :=
  ∀ {P Z V : Scheme.{u}} (z : Z ⟶ P) (p : V ⟶ P) (h : 𝟙 V ≫ p = p),
    (induced z p p (𝟙 V) h).appTop = 𝟙 _

def composition : Prop :=
  ∀ {P Z V W U : Scheme.{u}} (z : Z ⟶ P) (p : V ⟶ P) (q : W ⟶ P) (r : U ⟶ P)
    (f : W ⟶ V) (g : U ⟶ W) (h : f ≫ p = q) (k : g ≫ q = r) (l : (g ≫ f) ≫ p = r),
    (induced z p r (g ≫ f) l).appTop =
      (induced z p q f h).appTop ≫ (induced z q r g k).appTop

end Specs.GeoVolumeTwo.EtaParamFiniteScalars
