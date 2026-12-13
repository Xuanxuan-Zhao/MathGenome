import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData
import MathGenome.Internal.RepresentationTheoryDeepening.Specs.RepTheorySurvey.Invariants.Actions
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Opposite
open LinearAlgebraicGroups WithConv
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GIT

abbrev representation {k : Type u} [Field k] (H : HopfAlgebraCategory k) (V : Type u) [AddCommGroup V] [Module k V] := RightComodule k H V
abbrev algebraAction := @RepTheorySurvey.Invariants.Specs.RationalAlgebraAction.{u}
abbrev fixedSpace := @RationalRepresentations.invariants.{u}
abbrev fixedRing := @RepTheorySurvey.Invariants.Specs.rationalFixedSubalgebra.{u}
abbrev linearlyReductive := @RepTheorySurvey.Invariants.Specs.rationalLinearlyReductive.{u}

variable {k : Type u} [Field k]

def smoothAffineGroup (G : Grp (SchemeOver k)) : Prop :=
  IsAffine G.X.left ∧ Smooth G.X.hom ∧ LocallyOfFiniteType G.X.hom ∧ QuasiCompact G.X.hom

section
open MonoidalCategory
variable {S : Scheme.{u}} (G : Over S) [GrpObj G] {X Y : Over S} [ModObj G X]

def invariantMap (p : X ⟶ Y) : Prop :=
  leftMap G X ≫ p = snd G X ≫ p

def invariantSet (Z : Set X.left) : Prop :=
  (leftMap G X).left ⁻¹' Z = (snd G X).left ⁻¹' Z

/-- Equalizer on every open, with the canonical pullback as the inclusion. -/
def invariantSheaf (p : X ⟶ Y) (hp : invariantMap G p) : Prop :=
  ∀ U : Y.left.Opens, Function.Injective (p.left.app U) ∧
    ∀ s : Γ(X.left, p.left ⁻¹ᵁ U), (∃ t, p.left.app U t = s) ↔
      (leftMap G X).left.app (p.left ⁻¹ᵁ U) s =
        (snd G X).left.appLE (p.left ⁻¹ᵁ U) ((leftMap G X).left ⁻¹ᵁ (p.left ⁻¹ᵁ U))
          (by
            change ((leftMap G X ≫ p).left ⁻¹ᵁ U) ≤ ((snd G X ≫ p).left ⁻¹ᵁ U)
            rw [show leftMap G X ≫ p = _ from hp]) s

def goodQuotient (p : X ⟶ Y) : Prop :=
  (∃ hp : invariantMap G p, invariantSheaf G p hp) ∧ IsAffineHom p.left ∧
  Surjective p.left ∧
  (∀ Z, IsClosed Z → invariantSet G Z → IsClosed (p.left '' Z)) ∧
  ∀ Z W, IsClosed Z → invariantSet G Z → IsClosed W → invariantSet G W →
    Disjoint Z W → Disjoint (p.left '' Z) (p.left '' W)

/-- Range in X_T, retaining nonclosed scheme points of the orbit. -/
def orbit {T : Over S} (x : T ⟶ X) : Set (T ⊗ X).left :=
  Set.range (lift (fst T G) (lift (snd T G) (fst T G ≫ x) ≫ leftMap G X)).left

/-- Scheme-theoretic equalizer over the field of the point (also for general T). -/
def stabilizer {T : Over S} (x : T ⟶ X) : Over T.left :=
  let a := (lift (snd T G) (fst T G ≫ x) ≫ leftMap G X).left
  let b := (fst T G ≫ x).left
  Over.mk (Limits.equalizer.ι a b ≫ (fst T G).left)
end

variable {A R : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
  {H : HopfAlgebraCategory k}

def pair (x : A →ₐ[k] R) (g : H →ₐ[k] R) : A ⊗[k] H →ₐ[k] R :=
  (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map x g)

def point {X : SchemeOver k} {B : TestAlgebra k}
    (i : (testSpec k).obj (op B) ≅ X) {D : TestAlgebra k} (x : B →ₐ[k] D) :
    Points X D :=
  (testSpec k).map (CommAlgCat.ofHom x).op ≫ i.hom

end GeoVolumeTwo.GIT
namespace Specs.GeoVolumeTwo.GitData
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.GIT
open RepTheorySurvey.Invariants.Specs
def representationType := ∀ {k : Type u} [Field k] (_ : HopfAlgebraCategory k)
  (V : Type u) [AddCommGroup V] [Module k V], Type u
def algebraActionType := ∀ {k : Type u} [Field k] (_ : HopfAlgebraCategory k)
  (A : Type u) [Ring A] [Algebra k A], Type u
def fixedSpaceType := ∀ {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (H : HopfAlgebraCategory k), RightComodule k H V → Submodule k V
def fixedRingType := ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k} {A : Type u}
  [Ring A] [Algebra k A], RationalAlgebraAction H A → Subalgebra k A
def linearlyReductiveType := ∀ {k : Type u} [Field k], HopfAlgebraCategory k → Prop
def smoothAffineGroupType := ∀ {k : Type u} [Field k], Grp (SchemeOver k) → Prop
section
open MonoidalCategory
def invariantMapType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] {X Y : Over S}
  [ModObj G X], (X ⟶ Y) → Prop
def invariantSetType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] {X : Over S}
  [ModObj G X], Set X.left → Prop
def invariantSheafType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] {X Y : Over S}
  [ModObj G X] (p : X ⟶ Y), invariantMap G p → Prop
def goodQuotientType := invariantMapType.{u}
def orbitType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] {X : Over S}
  [ModObj G X] {T : Over S}, (T ⟶ X) → Set (T ⊗ X).left
def stabilizerType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] {X : Over S}
  [ModObj G X] {T : Over S}, (T ⟶ X) → Over T.left
end

def coordinates : Prop := ∀ {k : Type u} [Field k] (G : Grp (SchemeOver k))
    (X : SchemeOver k), IsAffine G.X.left → IsAffine X.left →
    (∃ H : HopfAlgebraCategory k, Nonempty (convolutionPoints H ≅ (groupPointsFunctor k).obj G)) ∧
    ∃ A : TestAlgebra k, Nonempty ((testSpec k).obj (op A) ≅ X)

/-- Test on all algebras including nonreduced ones. On K-algebras the
scalar extension is expressed by restriction of the test algebra along k → K. -/
def affineCoaction : Prop := ∀ {k : Type u} [Field k] (G : Grp (SchemeOver k))
    (X : SchemeOver k) [ModObj G.X X] (H : HopfAlgebraCategory k) (A : TestAlgebra k)
    (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)
    (i : (testSpec k).obj (op A) ≅ X),
    ∃ ρ : RationalAlgebraAction H A,
      (∀ (R : TestAlgebra k) (x : A →ₐ[k] R) (g : H →ₐ[k] R),
        point i (D := R) ((pair (H := H) x g).comp ρ.coaction) =
          lift (point i (D := R) x) (e.hom.app R (toConv g)) ≫ rightMap G.X X) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (R : TestAlgebra K),
        let D := (restrictTestAlgebra k K).obj R
        let F := LinearAlgebraicGroups.baseChange k K
        letI := changeGroup G.X (fieldSpecMap k K)
        letI := changeAction G.X X (fieldSpecMap k K)
        ∀ (x : A →ₐ[k] D) (g : H →ₐ[k] D)
          (y : Points (F.obj X) R) (h : Points (F.obj G.X) R),
          baseChangePoint k K X R y = point i (D := D) x →
          baseChangePoint k K G.X R h = e.hom.app D (toConv g) →
          baseChangePoint k K X R (lift y h ≫ rightMap (F.obj G.X) (F.obj X)) =
            point i (D := D) ((pair (H := H) x g).comp ρ.coaction)
end Specs.GeoVolumeTwo.GitData
