import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.FormIntegrals
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.Normed.Module.Alternating.Curry

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.FormCylinder

open Specs.GeoEleven.Forms Specs.GeoEleven.FormIntegrals
open _root_.GeoEleven

noncomputable section

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

variable {E F H L M N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace L N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F L)
  {q : ℕ}

/-- First-slot contraction by positive unit time, evaluated on a spatial slice. -/
def timeContractionValue
    (η : FormValue (M := FormTime × M) ((𝓡∂ 1).prod I) (q + 1) V)
    (t : FormTime) : FormValue (M := M) I q V :=
  fun x =>
    letI := Specs.GeoEleven.Manifolds.tangentNormedAddCommGroupValue ((𝓡∂ 1).prod I) (t, x)
    letI := Specs.GeoEleven.Manifolds.tangentNormedSpaceValue ((𝓡∂ 1).prod I) (t, x)
    ((η (t, x)).curryLeft
      (mfderiv (𝓡∂ 1) ((𝓡∂ 1).prod I) (fun s : FormTime => (s, x)) t 1)
      ).compContinuousLinearMap
        (mfderiv I ((𝓡∂ 1).prod I) (fun y : M => (t, y)) x)

/-- In positive degree integrate the sliced contraction of the pullback. -/
def homotopyOperatorValue (f : FormTime × M → N)
    (η : FormValue (M := N) J (q + 1) V) : FormValue (M := M) I q V :=
  integralTimeFormValue I (timeContractionValue I (pullbackValue ((𝓡∂ 1).prod I) J f η))

/-- The degree minus one term of the complex is the zero space. -/
def homotopyOperatorZeroValue (_ : FormTime × M → N)
    (_ : FormValue (M := N) J 0 V) : PUnit :=
  PUnit.unit

set_option linter.checkUnivs false
def timeContractionType := type_of% @timeContractionValue
def homotopyOperatorType := type_of% @homotopyOperatorValue
def homotopyOperatorZeroType := type_of% @homotopyOperatorZeroValue

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [IsManifold J ∞ N] [FiniteDimensional ℝ F]

local notation "timeZero" => (Subtype.mk 0 (left_mem_Icc.mpr zero_le_one) : FormTime)
local notation "timeOne" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : FormTime)

/-- The cylinder homotopy formula in positive degree, with smoothness of its output. -/
def homotopyFormulaStatement : Prop :=
  ∀ (f : FormTime × M → N) (η : FormValue (M := N) J (q + 1) V),
    HasAmbientSmoothAtlas I M → AmbientSmooth ((𝓡∂ 1).prod I) J f → IsSmoothValue J η →
    IsSmoothValue I (homotopyOperatorValue I J f η) ∧
      exteriorDerivativeValue I (homotopyOperatorValue I J f η) +
        homotopyOperatorValue I J f (exteriorDerivativeValue J η) =
      pullbackValue I J (fun x => f (timeOne, x)) η -
        pullbackValue I J (fun x => f (timeZero, x)) η

/-- In degree zero, only the term obtained by applying the operator to the derivative remains. -/
def homotopyFormulaZeroStatement : Prop :=
  ∀ (f : FormTime × M → N) (η : FormValue (M := N) J 0 V),
    HasAmbientSmoothAtlas I M → AmbientSmooth ((𝓡∂ 1).prod I) J f → IsSmoothValue J η →
    homotopyOperatorValue I J f (exteriorDerivativeValue J η) =
      pullbackValue I J (fun x => f (timeOne, x)) η -
        pullbackValue I J (fun x => f (timeZero, x)) η

variable {A K P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
  (D : ModelWithCorners ℝ A K) [IsManifold D ∞ P] [FiniteDimensional ℝ A]

/-- Applying the operator to a jointly smooth parameterized homotopy gives jointly
smooth coefficients in the parameter and spatial chart coordinates. -/
def homotopyOperator_smoothFamilyStatement : Prop :=
  ∀ (f : P × (FormTime × M) → N) (η : FormValue (M := N) J (q + 1) V),
    HasAmbientSmoothAtlas D P → HasAmbientSmoothAtlas I M →
    AmbientSmooth (D.prod ((𝓡∂ 1).prod I)) J f → IsSmoothValue J η →
    IsSmoothFormFamilyValue D I (fun p => homotopyOperatorValue I J (fun tx => f (p, tx)) η)


def homotopyFormulaType : Prop :=
  ∀ {E F H L M N V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace L N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F L}
    [IsManifold I ∞ M] [IsManifold J ∞ N] {q : ℕ},
    homotopyFormulaStatement (M := M) (N := N) (V := V) (q := q) I J

def homotopyFormulaZeroType : Prop :=
  ∀ {E F H L M N V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace L N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F L}
    [IsManifold I ∞ M] [IsManifold J ∞ N],
    homotopyFormulaZeroStatement (M := M) (N := N) (V := V) I J

def homotopyOperator_smoothFamilyType : Prop :=
  ∀ {E F H L M N V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace L N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F L}
    [IsManifold I ∞ M] [IsManifold J ∞ N] {q : ℕ}
    {A K P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
    {D : ModelWithCorners ℝ A K} [IsManifold D ∞ P],
    homotopyOperator_smoothFamilyStatement (M := M) (N := N) (V := V) (P := P) (q := q) I J D
end

end Specs.GeoEleven.FormCylinder
