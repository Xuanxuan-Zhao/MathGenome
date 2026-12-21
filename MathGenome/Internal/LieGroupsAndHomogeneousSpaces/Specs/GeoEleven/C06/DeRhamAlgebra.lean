import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.ExteriorAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.LinearAlgebra.Quotient.Basic

open scoped ContDiff Manifold

namespace Specs.GeoEleven.DeRhamAlgebra

open Specs.GeoEleven.Forms

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- The empty set of maps gives the full complex. For an action, use the range of
its translations. Invariance is required for every map in the set. -/
def IsFixedSmooth (S : Set (M → M)) {q : ℕ} (α : FormValue (M := M) I q ℝ) : Prop :=
  IsSmoothValue I α ∧ ∀ f ∈ S, pullbackValue I I f α = α

def actionMaps (G : Type*) [Group G] [MulAction G M] : Set (M → M) :=
  Set.range (fun g : G => fun x : M => g • x)

abbrev formUnit : FormValue (M := M) I 0 ℝ := ofFunctionValue I (fun _ => 1)

/-- The complex of smooth forms fixed by the designated maps, with its wedge algebra. -/
structure FormComplex (S : Set (M → M)) where
  forms : ∀ q : ℕ, Submodule ℝ (FormValue (M := M) I q ℝ)
  mem_forms : ∀ {q} (α : FormValue (M := M) I q ℝ), α ∈ forms q ↔ IsFixedSmooth I S α
  d : ∀ q, forms q →ₗ[ℝ] forms (q + 1)
  d_apply : ∀ {q} (α : forms q), (d q α).val = exteriorDerivativeValue I α.val
  d_sq : ∀ {q} (α : forms q), d (q + 1) (d q α) = 0
  gradedRing : DirectSum.GRing (fun q => forms q)
  gradedAlgebra : letI := gradedRing
    DirectSum.GAlgebra ℝ (fun q => forms q)
  one_eq : letI := gradedRing
    (GradedMonoid.GOne.one (A := fun q => forms q)).val = formUnit I
  mul_eq : letI := gradedRing
    ∀ {p q} (α : forms p) (β : forms q),
      (GradedMonoid.GMul.mul (A := fun q => forms q) α β).val = wedgeValue I α.val β.val

variable {I} {S T : Set (M → M)}

abbrev FormComplex.cycles (C : FormComplex I S) (q : ℕ) : Submodule ℝ (C.forms q) :=
  LinearMap.ker (C.d q)

def FormComplex.boundaries (C : FormComplex I S) : ∀ q, Submodule ℝ (C.cycles q)
  | 0 => ⊥
  | q + 1 => LinearMap.range ((C.d q).codRestrict (C.cycles (q + 1)) fun α => C.d_sq α)

section QuotientGrade

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A quotient of a real vector space by a submodule. Keeping the quotient
as a type constructor makes instance search independent of the space of forms. -/
def QuotientGrade (W : Submodule ℝ V) := V ⧸ W

instance quotientGradeAddCommGroup (W : Submodule ℝ V) : AddCommGroup (QuotientGrade W) :=
  inferInstanceAs (AddCommGroup (V ⧸ W))

instance quotientGradeModule (W : Submodule ℝ V) : Module ℝ (QuotientGrade W) :=
  inferInstanceAs (Module ℝ (V ⧸ W))

def QuotientGrade.mk (W : Submodule ℝ V) : V →ₗ[ℝ] QuotientGrade W := W.mkQ

end QuotientGrade

def FormComplex.Cohomology (C : FormComplex I S) (q : ℕ) :=
  @QuotientGrade ↥(C.cycles q) (C.cycles q).addCommGroup (C.cycles q).module
    (C.boundaries q)

instance (C : FormComplex I S) (q : ℕ) : AddCommGroup (C.Cohomology q) :=
  @quotientGradeAddCommGroup ↥(C.cycles q) (C.cycles q).addCommGroup (C.cycles q).module
    (C.boundaries q)

instance (C : FormComplex I S) (q : ℕ) : Module ℝ (C.Cohomology q) :=
  @quotientGradeModule ↥(C.cycles q) (C.cycles q).addCommGroup (C.cycles q).module
    (C.boundaries q)

def FormComplex.classOf (C : FormComplex I S) {q : ℕ} :
    C.cycles q →ₗ[ℝ] C.Cohomology q :=
  @QuotientGrade.mk ↥(C.cycles q) (C.cycles q).addCommGroup (C.cycles q).module
    (C.boundaries q)

/-- Graded real cohomology on the canonical quotient of closed forms by exact forms. -/
structure CohomologyAlgebra (C : FormComplex I S) where
  gradedRing : DirectSum.GRing C.Cohomology
  gradedAlgebra : letI := gradedRing
    DirectSum.GAlgebra ℝ C.Cohomology
  one_eq : letI := gradedRing
    ∃ α : C.cycles 0, α.val.val = formUnit I ∧
      GradedMonoid.GOne.one (A := C.Cohomology) = C.classOf α
  mul_eq : letI := gradedRing
    ∀ {p q} (α : C.cycles p) (β : C.cycles q),
      ∃ γ : C.cycles (p + q), γ.val.val = wedgeValue I α.val.val β.val ∧
        GradedMonoid.GMul.mul (A := C.Cohomology) (C.classOf α) (C.classOf β) = C.classOf γ


/-- The inclusion on forms and on cohomology, with the latter bundled as an
algebra homomorphism on the direct sums and required to preserve degrees. -/
structure Inclusion (C : FormComplex I S) (D : FormComplex I T)
    (A : CohomologyAlgebra C) (B : CohomologyAlgebra D) where
  forms : ∀ q, C.forms q →ₗ[ℝ] D.forms q
  forms_eq : ∀ q (α : C.forms q), (forms q α).val = α.val
  chain : ∀ q (α : C.forms q), forms (q + 1) (C.d q α) = D.d q (forms q α)
  grades : ∀ q, C.Cohomology q →ₗ[ℝ] D.Cohomology q
  grades_eq : ∀ q (α : C.cycles q),
    ∃ β : D.cycles q, β.val = forms q α.val ∧ grades q (C.classOf α) = D.classOf β
  algebraMap : letI := A.gradedRing
    letI := A.gradedAlgebra
    letI := B.gradedRing
    letI := B.gradedAlgebra
    (DirectSum ℕ C.Cohomology) →ₐ[ℝ] (DirectSum ℕ D.Cohomology)
  algebraMap_apply : ∀ q (x : C.Cohomology q), algebraMap (DirectSum.of C.Cohomology q x) =
    DirectSum.of D.Cohomology q (grades q x)

structure Construction (I : ModelWithCorners ℝ E H) (S : Set (M → M)) where
  full : FormComplex (M := M) I ∅
  invariant : FormComplex I S
  fullCohomology : CohomologyAlgebra full
  invariantCohomology : CohomologyAlgebra invariant
  inclusion : Inclusion invariant full invariantCohomology fullCohomology

/-- Full and invariant de Rham algebras for any smooth Lie group action. The group
need not be compact or connected for this construction. -/
def exists_deRhamAlgebraType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) ∞ G]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] (I : ModelWithCorners ℝ F H) [IsManifold I ∞ M]
    [ContMDiffSMul 𝓘(ℝ, E) I ∞ G M],
    Nonempty (Construction I (actionMaps (M := M) G))

end

end Specs.GeoEleven.DeRhamAlgebra
