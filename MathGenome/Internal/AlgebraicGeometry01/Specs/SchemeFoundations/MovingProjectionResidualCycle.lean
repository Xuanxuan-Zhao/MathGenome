import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Flag.ProjectiveSpaces
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.MovingProjectionResidualCycle

open _root_.SchemeFoundations.ChowCycleSpecs
open ProperIntersectionTorCycle (ProperIn IntersectionSupport intersectionCycle intersectionι stalkTor)

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Coordinates (k : Type u) [Field k] (N : ℕ) :=
  MvPolynomial (ULift.{u} (Fin (N + 1))) k

abbrev grading (k : Type u) [Field k] (N : ℕ) :=
  MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N + 1))) k

abbrev projectiveSpace (k : Type u) [Field k] (N : ℕ) :=
  LinearAlgebraicGroups.Specs.ProjectiveSpaces.coordinateProjectiveSpace k
    (ULift.{u} (Fin (N + 1)))

abbrev P (k : Type u) [Field k] (N : ℕ) : Scheme.{u} := (projectiveSpace k N).left

private instance finiteTypeOverDegreeZero (k : Type u) [Field k] (N : ℕ) :
    Algebra.FiniteType (grading k N 0) (Coordinates k N) := by
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType
    (f := LinearAlgebraicGroups.Specs.ProjectiveSpaces.constants k _)
  exact RingHom.finiteType_algebraMap.mpr inferInstanceAs (Algebra.FiniteType k (Coordinates k N))

private instance projNoetherian (k : Type u) [Field k] (N : ℕ) :
    IsNoetherian (P k N) := by
  let p := (projectiveSpace k N).hom
  let : IsIso (CommRingCat.ofHom
      (LinearAlgebraicGroups.Specs.ProjectiveSpaces.constants k (ULift.{u} (Fin (N + 1))))) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro a b h
      exact MvPolynomial.C_injective _ _ (congrArg Subtype.val h)
    · intro q
      have hq : (q : Coordinates k N) ∈ MvPolynomial.homogeneousSubmodule _ k 0 := q.property
      rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hq
      obtain ⟨a, ha⟩ := hq
      exact ⟨a, Subtype.ext ha⟩
  let : IsProper p := show IsProper (Proj.toSpecZero (grading k N) ≫
    Spec.map (CommRingCat.ofHom (LinearAlgebraicGroups.Specs.ProjectiveSpaces.constants k _)))
      from inferInstance
  exact { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
          toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }

private theorem embeddingNoetherian {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (i : X ⟶ P k N) [IsClosedImmersion i] : IsNoetherian X :=
  { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian i
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace i }

abbrev coordinate (k : Type u) [Field k] {N : ℕ} (j : Fin (N + 1)) : Coordinates k N :=
  MvPolynomial.X (ULift.up j)

/-- The dimension bound for a proper closed subset of a finite dimensional set.
In particular the predecessors of the empty dimension and of zero are both bottom. -/
def dimensionPred (d : WithBot ℕ∞) : WithBot ℕ∞ :=
  ⨆ m : ℕ, if (m : WithBot ℕ∞) < d then (m : WithBot ℕ∞) else ⊥

/-- Linear forms defining a projection and the domain on which they do not
vanish simultaneously. The kernel of the forms defines the centre. -/
structure Projection {k : Type u} [Field k] (N n : ℕ) where
  forms : grading k n →+*ᵍ grading k N
  map_C : ∀ a : k, forms (MvPolynomial.C a) = MvPolynomial.C a
  linearIndependent : LinearIndependent k (fun j : Fin (n + 1) => forms (coordinate k j))

abbrev Projection.domain {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n) :
    (P k N).Opens :=
  ⨆ j : Fin (n + 1), Proj.basicOpen _ (L.forms (coordinate k j))

/-- The projection on every source chart is the map on degree-zero localizations
given by the same linear forms. -/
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

/-- Off-diagonal collisions with the closed points of the specified subvariety. -/
def collisionClosure {X Y Z : Scheme.{u}} (f : X ⟶ Y) (z : Z ⟶ X)
    (T : Set X) : Set X :=
  closure {t | t ∈ T ∧ IsClosed ({t} : Set X) ∧
    ∃ s : Z, IsClosed ({z s} : Set X) ∧ z s ≠ t ∧ f (z s) = f t}

/-- Data produced by projection in positive codimension. Its intersection
with the source is the actual inverse image of the reduced image of the cycle. -/
def ProjectionConclusion {k : Type u} [Field k] {N n d : ℕ} {X Z C : Scheme.{u}}
    {ι : Type u} {T : ι → Scheme.{u}} (i : X ⟶ P k N) (z : Z ⟶ X)
    (t : ∀ j, T j ⟶ X) (tdim : ι → ℕ) (c : C ⟶ P k N)
    [IsClosedImmersion i] [IsClosedImmersion c] (r : Cycles X d) : Prop :=
  ∃ (L : Projection (k := k) N n) (p : L.domain.toScheme ⟶ P k n)
    (i' : X ⟶ L.domain.toScheme) (W : Scheme.{u}) (w : W ⟶ P k n),
    let π := i' ≫ p
    L.IsMap p ∧ i' ≫ L.domain.ι = i ∧
    p ≫ (projectiveSpace k n).hom = L.domain.ι ≫ (projectiveSpace k N).hom ∧
    IsFinite π ∧ Flat π ∧ Function.Surjective π ∧
    IsIntegral W ∧ IsClosedImmersion w ∧
    Set.range w = Set.range (z ≫ π) ∧
    Set.range c = closure (L.domain.ι '' (p ⁻¹' Set.range w)) ∧
    (∃ f : pullback i c ⟶ W, IsPullback (pullback.fst i c) f π w) ∧
    (∀ x ∈ genericPointsIn (IntersectionSupport i c), ∀ q : ℕ, 0 < q →
      Subsingleton (stalkTor (closedModule i) (closedModule c) x q)) ∧
    (∀ j, topologicalKrullDim (collisionClosure π z (Set.range (t j))) ≤
      dimBound ((d : ℤ) + tdim j - n)) ∧
    ∃ S : Finset X,
      (∃ x ∈ S, x ∈ Set.range z) ∧
      (∀ j (D : irreducibleComponents ↥(Set.range z ∩ Set.range (t j))),
        ∃ x : ↥(Set.range z ∩ Set.range (t j)), x ∈ D.1 ∧ x.1 ∈ S) ∧
      ∀ x ∈ S, IsClosed ({x} : Set X) ∧ x ∈ Set.range z ∧
        (∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ π)) ∧
        (∀ s : Z, π (z s) = π x → z s = x) ∧
        ∀ y ∈ r.support, x ∉ closure ({y.1} : Set X)

/-- The cone and the residual cycle of a smooth projective embedding, including
the excess bound for every residual component and every member of the finite family. -/
def ResidualConeStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (N n d : ℕ) (_ : n ≤ N) (_ : d < n)
    {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (i : X ⟶ P k N) [IsClosedImmersion i] [Smooth (i ≫ (projectiveSpace k N).hom)]
    (z : Z ⟶ X) [IsClosedImmersion z]
    (_ : topologicalKrullDim X = (n : WithBot ℕ∞))
    (_ : topologicalKrullDim Z = (d : WithBot ℕ∞))
    {ι : Type u} [Finite ι] {T : ι → Scheme.{u}} [∀ j, IsIntegral (T j)]
    (t : ∀ j, T j ⟶ X) [∀ j, IsClosedImmersion (t j)]
    (tdim : ι → ℕ) (_ : ∀ j, topologicalKrullDim (T j) = (tdim j : WithBot ℕ∞)),
    letI := embeddingNoetherian i
    ∃ (C : Scheme.{u}) (_ : IsIntegral C) (c : C ⟶ P k N) (_ : IsClosedImmersion c)
      (r : Cycles X d),
      topologicalKrullDim C = ((d + N - n : ℕ) : WithBot ℕ∞) ∧
      ProperIn (IntersectionSupport i c) d ∧
      intersectionCycle d c i = closedCycle d (intersectionι i c) ∧
      closedCycle d (pullback.fst i c) = closedCycle d z + r ∧
      (∀ y ∈ r.support, 0 < r y ∧ y.1 ≠ z (genericPoint Z) ∧
        ∀ j, topologicalKrullDim ↥(closure ({y.1} : Set X) ∩ Set.range (t j)) ≤
          max (dimBound ((d : ℤ) + tdim j - n))
            (dimensionPred (topologicalKrullDim ↥(Set.range z ∩ Set.range (t j))))) ∧
      (N = n → Set.range c = Set.range (z ≫ i) ∧ r = 0) ∧
      (n < N → ProjectionConclusion (n := n) i z t tdim c r)

end

end Specs.SchemeFoundations.MovingProjectionResidualCycle
