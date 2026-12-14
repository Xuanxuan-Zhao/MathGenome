import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpGaps
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter
open scoped BigOperators ContDiff

namespace LocalUniformity.SpInvariantSpec

universe w u v

noncomputable section

/-- The ambient model and the labelled root data are held fixed in a descent.
The scale is the real normalization N, and root is the ordinary coordinate y₀. -/
structure RootData (ι : Type w) where
  group : ι → NilpotentLieGroup.{u,v}
  filtrationDegree : ℕ
  dimension : ℕ
  model : (i : ι) → FilteredNilmanifold (group i) filtrationDegree
  basis : (i : ι) → AdaptedIntegralBasis (model i) dimension
  scale : ι → ℝ
  radius : ι → ℝ
  root : ι → ℝ
  primeScale : ι → ℝ
  vertices : ι → ℕ
  positions : (i : ι) → Fin (vertices i) → ℝ
  records : (i : ι) → Finset (SpGapsSpec.Record (vertices i))
  trajectory : (i : ι) → ℝ → (group i).G

variable {ι : Type w} {l : Filter ι} {R : RootData.{w,u,v} ι}

def IsRootScale (l : Filter ι) (R : RootData.{w,u,v} ι) : Prop :=
  Tendsto R.scale l atTop ∧
  (∃ C : ℝ, ∀ᶠ i in l,
    SpGapsSpec.IsRetainedList C (R.scale i) (R.primeScale i) (R.radius i)
      (R.positions i) (R.records i) ∧
    R.scale i / C ≤ R.root i ∧ R.root i ≤ C * R.scale i) ∧
  ∃ b : ℕ, ∀ᶠ i in l,
    (R.basis i).structureConstantsHeightAtMost (Real.log (R.scale i) ^ b)

def window (R : RootData.{w,u,v} ι) (i : ι) (C : ℝ) : Set ℝ :=
  {t | |t - R.root i| ≤ C * R.radius i}

/-- Logarithmic control uniform in all current labels. Order zero includes
the log size. Each fixed enlargement and derivative order has a fixed exponent. -/
def Controlled (l : Filter ι) (R : RootData.{w,u,v} ι)
    {J : ι → Type*} (A : (i : ι) → J i → ℝ → (R.group i).G) : Prop :=
  ∀ (C : ℝ), 0 < C → ∀ j : ℕ, ∃ b : ℕ, ∀ᶠ i in l,
    ∀ a : J i, ∀ t ∈ window R i C, ∀ m : Fin R.dimension,
      let f := fun s => ChartSpec.logCoords (R.basis i).basis (A i a s) m
      ContDiffAt ℝ j f t ∧ |iteratedDeriv j f t| ≤ Real.log (R.scale i) ^ b

/-- A bound for the coefficients of the ordinary log polynomial in the variable t.
The coefficients have no filtration-layer restrictions. -/
def BoundedLogPolynomial (l : Filter ι) (R : RootData.{w,u,v} ι)
    (g : (i : ι) → ℝ → (R.group i).G) : Prop :=
  ∃ k b : ℕ, ∀ᶠ i in l,
    ∃ X : Fin (k + 1) → (R.group i).Algebra,
      (∀ j, ‖(R.basis i).basis.equivFun (X j)‖ ≤ R.scale i ^ b) ∧
      ∀ t : ℝ, (R.group i).log (g i t) = ∑ j : Fin (k + 1), t ^ (j : ℕ) • X j

def BoundedRootValue (l : Filter ι) (R : RootData.{w,u,v} ι)
    (g : (i : ι) → ℝ → (R.group i).G) : Prop :=
  ∃ b : ℕ, ∀ᶠ i in l,
    ‖ChartSpec.logCoords (R.basis i).basis (g i (R.root i))‖ ≤ Real.log (R.scale i) ^ b

def dilation (R : RootData.{w,u,v} ι) (i : ι) (c ε : ℝ)
    (e : SpGapsSpec.Record (R.vertices i)) : ℝ :=
  Real.exp (ε * (SpGapsSpec.gap (R.scale i) (R.positions i) e - c) / R.scale i)

structure DescentData (R : RootData.{w,u,v} ι) where
  subgroup : (i : ι) → Subgroup (R.group i).G
  g : (i : ι) → ℝ → (R.group i).G
  factorCount : ℕ
  factor : (i : ι) → Fin factorCount → ℝ → (R.group i).G
  center : ι → ℝ
  sign : ι → ℝ
  retained : (i : ι) → Finset (SpGapsSpec.Record (R.vertices i))
  error : (i : ι) → SpGapsSpec.Record (R.vertices i) → ℝ → (R.group i).G
  latticeConstant : (i : ι) → SpGapsSpec.Record (R.vertices i) → (R.group i).G

/-- The lattice in the current subgroup, viewed inside the ambient group. -/
def intersectionLattice (A : DescentData R) (i : ι) : Subgroup (R.group i).G :=
  (R.model i).lattice ⊓ A.subgroup i

/-- A rational basis in ambient log coordinates and a controlled realization of
the current subgroup with its actual intersection lattice. The coordinate change
compares the realized reference basis with the rational basis in the ambient
Lie algebra. -/
def ControlledIntersection (l : Filter ι) (R : RootData.{w,u,v} ι)
    (H : (i : ι) → Subgroup (R.group i).G) : Prop :=
  ∃ b : ℕ, ∀ᶠ i in l,
    ∃ (M : ℕ) (S : LieSubalgebra ℝ (R.group i).Algebra)
      (e : ℕ) (a : Module.Basis (Fin e) ℝ S),
      (M : ℝ) ≤ Real.log (R.scale i) ^ b ∧
      (H i : Set (R.group i).G) = (R.group i).exp '' (S : Set (R.group i).Algebra) ∧
      (∀ j m, RationalEntryHeightAtMost ((R.basis i).basis.repr (a j : (R.group i).Algebra) m) M) ∧
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P R.filtrationDegree)
        (f : P.G ≃* H i) (L : P.Algebra ≃ₗ⁅ℝ⁆ S)
        (a' : Module.Basis (Fin e) ℝ P.Algebra),
        Continuous f ∧ Continuous f.symm ∧
        (∀ z, (f (P.exp z) : (R.group i).G) = (R.group i).exp (L z : S)) ∧
        Y.lattice.map f.toMonoidHom = (R.model i).lattice.subgroupOf (H i) ∧
        GridsSpec.BoundedChange a (a'.map L.toLinearEquiv) M ∧
        GridsSpec.ControlledLattice Y a' M

def intersectionGeometryStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι)
    (H : (i : ι) → Subgroup (R.group i).G),
    IsRootScale l R →
    (∃ b : ℕ, ∀ᶠ i in l,
      (R.basis i).subgroupHeightAtMost (H i) (Real.log (R.scale i) ^ b)) →
    ControlledIntersection l R H

def IsDescentState (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R) : Prop :=
  IsRootScale l R ∧
  ((∃ b : ℕ, ∀ᶠ i in l,
    (R.basis i).subgroupHeightAtMost (A.subgroup i) (Real.log (R.scale i) ^ b)) ∧
    ControlledIntersection l R A.subgroup) ∧
  BoundedLogPolynomial l R A.g ∧ BoundedRootValue l R A.g ∧
  Controlled l R A.factor ∧
  Controlled l R (fun i (e : ↥(A.retained i)) => A.error i e) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, |A.center i| ≤ C * R.radius i) ∧
  ∀ᶠ i in l,
    (A.sign i = 1 ∨ A.sign i = -1) ∧ A.retained i ⊆ R.records i ∧
    (∀ t, A.g i t ∈ A.subgroup i ∧
      R.trajectory i t = (List.ofFn (fun j => A.factor i j t)).prod * A.g i t) ∧
    ∀ e ∈ A.retained i, A.latticeConstant i e ∈ intersectionLattice A i ∧
      ∀ t, A.error i e t ∈ A.subgroup i ∧
        A.g i (dilation R i (A.center i) (A.sign i) e * t) =
          A.error i e t * A.g i t * A.latticeConstant i e

def initialData (R : RootData.{w,u,v} ι)
    (E : (i : ι) → SpGapsSpec.Record (R.vertices i) → ℝ → (R.group i).G)
    (η : (i : ι) → SpGapsSpec.Record (R.vertices i) → (R.group i).G) : DescentData R where
  subgroup _ := ⊤
  g := R.trajectory
  factorCount := 0
  factor _ j := Fin.elim0 j
  center _ := 0
  sign _ := 1
  retained := R.records
  error := E
  latticeConstant := η

def initializationStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι)
    (E : (i : ι) → SpGapsSpec.Record (R.vertices i) → ℝ → (R.group i).G)
    (η : (i : ι) → SpGapsSpec.Record (R.vertices i) → (R.group i).G),
    IsRootScale l R → BoundedLogPolynomial l R R.trajectory →
    BoundedRootValue l R R.trajectory →
    Controlled l R (fun i (e : ↥(R.records i)) => E i e) →
    (∀ᶠ i in l, ∀ e ∈ R.records i, η i e ∈ (R.model i).lattice ∧
      ∀ t, R.trajectory i (dilation R i 0 1 e * t) =
        E i e t * R.trajectory i t * η i e) →
    IsDescentState l R (initialData R E η)

/-- Restrict to the selected records and change the common orientation.
Evaluation at the inverse dilation precedes inversion of the left error. -/
def selectedData {R : RootData.{w,u,v} ι} (A : DescentData R)
    (ε : ι → ℝ) (F : (i : ι) → Finset (SpGapsSpec.Record (R.vertices i))) :
    DescentData R :=
  { A with
    retained := F
    sign := ε
    error := fun i e t =>
      if ε i = A.sign i then A.error i e t
      else (A.error i e (dilation R i (A.center i) (ε i) e * t))⁻¹
    latticeConstant := fun i e =>
      if ε i = A.sign i then A.latticeConstant i e else (A.latticeConstant i e)⁻¹ }

def selectionStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι)
    (A : DescentData R) (D : ℕ) (ε U : ι → ℝ)
    (F : (i : ι) → Finset (SpGapsSpec.Record (R.vertices i))),
    IsDescentState l R A →
    (∃ C : ℝ, ∀ᶠ i in l,
      SpGapsSpec.IsSelectionScale D C (R.scale i) (R.radius i) (A.center i) (ε i) (U i) ∧
      F i ⊆ A.retained i ∧
      ∀ e ∈ F i,
        SpGapsSpec.normalizedGap (R.scale i) (R.positions i) (A.center i) (ε i) (U i) e
          ∈ Set.Icc (1 : ℝ) 2) →
    IsDescentState l R (selectedData A ε F) ∧
    (∀ᶠ i in l, ∀ e ∈ F i,
      dilation R i (A.center i) (ε i) e =
        Real.exp (U i *
          SpGapsSpec.normalizedGap (R.scale i) (R.positions i) (A.center i) (ε i) (U i) e /
          R.scale i)) ∧
    ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
      ∀ e ∈ F i, ∀ t ∈ window R i C,
        |dilation R i (A.center i) (ε i) e * t - t| ≤ K * R.radius i

set_option linter.checkUnivs false

def rootDataType := type_of% @RootData
def isRootScaleType := type_of% @IsRootScale
def windowType := type_of% @window
def controlledType := type_of% @Controlled
def boundedLogPolynomialType := type_of% @BoundedLogPolynomial
def boundedRootValueType := type_of% @BoundedRootValue
def dilationType := type_of% @dilation
def descentDataType := type_of% @DescentData
def intersectionLatticeType := type_of% @intersectionLattice
def controlledIntersectionType := type_of% @ControlledIntersection
def isDescentStateType := type_of% @IsDescentState
def initialDataType := type_of% @initialData
def selectedDataType := type_of% @selectedData

abbrev rootDataValue := RootData
abbrev descentDataValue := @DescentData

end

end LocalUniformity.SpInvariantSpec
