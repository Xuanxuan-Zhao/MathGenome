import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Flag.ProjectiveSpaces
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.MovingProjectionGoodCentre

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Coordinates (k : Type u) [Field k] (N : ℕ) :=
  MvPolynomial (ULift.{u} (Fin (N + 1))) k

abbrev grading (k : Type u) [Field k] (N : ℕ) :=
  MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1))) k

abbrev projectiveSpace (k : Type u) [Field k] (N : ℕ) :=
  LinearAlgebraicGroups.Specs.ProjectiveSpaces.coordinateProjectiveSpace k
    (ULift.{u} (Fin (N + 1)))

abbrev P (k : Type u) [Field k] (N : ℕ) : Scheme.{u} :=
  (projectiveSpace k N).left

abbrev coordinate (k : Type u) [Field k] {N : ℕ} (j : Fin (N + 1)) : Coordinates k N :=
  MvPolynomial.X (ULift.up j)

/-- A graded substitution by independent linear forms over the ground field. -/
structure Projection {k : Type u} [Field k] (N n : ℕ) where
  forms : grading k n →+*ᵍ grading k N
  map_C : ∀ a : k, forms (MvPolynomial.C a) = MvPolynomial.C a
  linearIndependent : LinearIndependent k (fun j : Fin (n + 1) => forms (coordinate k j))

/-- The complement of the common zero locus of the forms. -/
abbrev Projection.domain {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n) :
    (P k N).Opens :=
  ⨆ j : Fin (n + 1), Proj.basicOpen _ (L.forms (coordinate k j))

/-- On each distinguished chart the projection is given by the degree-zero
localization of the graded substitution. -/
def Projection.IsMap {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n)
    (p : L.domain.toScheme ⟶ P k n) : Prop :=
  ∀ j : Fin (n + 1),
    let t := coordinate k j
    let ht : t ∈ grading k n 1 := MvPolynomial.isHomogeneous_X _ _
    ∃ (e : Spec (.of (HomogeneousLocalization.Away (grading k N) (L.forms t))) ⟶
        L.domain.toScheme),
      e ≫ L.domain.ι = Proj.awayι _ (L.forms t) (L.forms.2 ht) Nat.one_pos ∧
      e ≫ p = Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map L.forms t)) ≫
        Proj.awayι _ t ht Nat.one_pos

/-- Closure in the ambient embedded variety of the closed points of a test
that collide under projection with a different closed point of the source cycle. -/
def collisionClosure {X Y Z : Scheme.{u}} (f : X ⟶ Y) (z : Z ⟶ X)
    (T : Set X) : Set X :=
  closure {t | t ∈ T ∧ IsClosed ({t} : Set X) ∧
    ∃ s : Z, IsClosed ({z s} : Set X) ∧ z s ≠ t ∧ f (z s) = f t}

/-- The centre misses the embedded variety. Every morphism given by the
projection formulas obeys the collision and singleton-fibre bounds, and its
finite flat restriction is étale near the prescribed sample points. -/
def goodCentreType : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (N n d : ℕ) (_ : n < N) (_ : d < n)
    {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (i : X ⟶ P k N) [IsClosedImmersion i] [Smooth (i ≫ (projectiveSpace k N).hom)]
    (z : Z ⟶ X) [IsClosedImmersion z]
    (_ : topologicalKrullDim X = (n : WithBot ℕ∞))
    (_ : topologicalKrullDim Z = (d : WithBot ℕ∞))
    {ι : Type u} [Finite ι] {T : ι → Scheme.{u}} [∀ j, IsIntegral (T j)]
    (t : ∀ j, T j ⟶ X) [∀ j, IsClosedImmersion (t j)]
    (tdim : ι → ℕ) (_ : ∀ j, topologicalKrullDim (T j) = (tdim j : WithBot ℕ∞))
    (S : Finset X) (_ : ∀ x ∈ S, IsClosed ({x} : Set X) ∧ x ∈ Set.range z),
    ∃ (L : Projection (k := k) N n) (i' : X ⟶ L.domain.toScheme),
      i' ≫ L.domain.ι = i ∧
      ∀ (p : L.domain.toScheme ⟶ P k n), L.IsMap p →
        let π := i' ≫ p
        (∀ j, topologicalKrullDim (collisionClosure π z (Set.range (t j))) ≤
          SchemeFoundations.ChowCycleSpecs.dimBound ((d : ℤ) + tdim j - n)) ∧
        (∀ x ∈ S, ∀ s : Z, π (z s) = π x → z s = x) ∧
        (IsFinite π → Flat π → ∀ x ∈ S, ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ π))

end

end Specs.SchemeFoundations.MovingProjectionGoodCentre
