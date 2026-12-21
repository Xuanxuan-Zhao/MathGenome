import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Alternating.DomCoprod

open Set Filter
open scoped ContDiff Manifold Topology TensorProduct

namespace Specs.GeoEleven.Forms

noncomputable section

variable {E F H K M N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
  {p q : ℕ}

open Specs.GeoEleven.Manifolds

/-- The bundle of continuous alternating maps on the full tangent fibers. -/
abbrev FiberValue (x : M) (q : ℕ) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  letI := tangentNormedAddCommGroupValue I x
  letI := tangentNormedSpaceValue I x
  TangentSpace I x [⋀^Fin q]→L[ℝ] V

/-- A section of the alternating cotangent bundle, with fixed value space. -/
abbrev FormValue (q : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ∀ x : M, FiberValue I x q V

/-- Coefficients in an extended chart. The within derivative of the inverse chart uses the
model range and acts on the full model vector space. -/
def coefficientsValue (η : FormValue (M := M) I q V) (a : M) (z : E) :
    E [⋀^Fin q]→L[ℝ] V :=
  let c := extChartAt I a
  (η (c.symm z)).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) z)

abbrev IsSmoothValue (η : FormValue (M := M) I q V) : Prop :=
  ∀ a : M, ∀ z ∈ (extChartAt I a).target,
    _root_.GeoEleven.HasSmoothExtensionAt (coefficientsValue I η a) (extChartAt I a).target z

abbrev SmoothFormValue (q : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  {η : FormValue (M := M) I q V // IsSmoothValue I η}

/-- The coordinate expression for a map on a source and target extended chart overlap. -/
def chartMapValue (f : M → N) (a : M) (b : N) : E → F :=
  extChartAt J b ∘ f ∘ (extChartAt I a).symm

/-- The value of a pullback at a point uses the same differential in every slot. -/
def pullbackValue (f : M → N) (η : FormValue (M := N) J q V) : FormValue (M := M) I q V :=
  fun x => (η (f x)).compContinuousLinearMap (mfderiv I J f x)

/-- The exterior product is the signed sum over the quotient of permutations by the
two block permutation groups, with the two scalar outputs multiplied. -/
def wedgeFiberValue {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] (α : X [⋀^Fin p]→L[ℝ] ℝ) (β : X [⋀^Fin q]→L[ℝ] ℝ) :
    X [⋀^Fin (p + q)]→L[ℝ] ℝ where
  toAlternatingMap :=
    (LinearMap.mul' ℝ ℝ).compAlternatingMap
      ((α.toAlternatingMap.domCoprod β.toAlternatingMap).domDomCongr finSumFinEquiv)
  cont := by
    change Continuous (fun v =>
      LinearMap.mul' ℝ ℝ ((α.toAlternatingMap.domCoprod β.toAlternatingMap)
        (v ∘ finSumFinEquiv)))
    simp only [AlternatingMap.domCoprod_apply, sum_apply, map_sum]
    refine continuous_finsetSum _ fun σ _ => ?_
    induction σ using Quotient.inductionOn' with
    | _ σ =>
      simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
        MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
        map_zsmul_unit, LinearMap.mul'_apply]
      apply Continuous.const_smul _ _
      apply Continuous.mul
      · exact α.cont.comp (continuous_pi fun i => continuous_apply
          (A := fun _ : Fin (p + q) => X) (finSumFinEquiv (σ (Sum.inl i))))
      · exact β.cont.comp (continuous_pi fun i => continuous_apply
          (A := fun _ : Fin (p + q) => X) (finSumFinEquiv (σ (Sum.inr i))))

def wedgeValue (α : FormValue (M := M) I p ℝ) (β : FormValue (M := M) I q ℝ) : FormValue (M := M) I (p + q) ℝ :=
  fun x => wedgeFiberValue (α x) (β x)

/-- The pointwise exterior derivative is computed in the extended chart centered at the
point. The chart target retains the model restriction at an ordinary boundary. -/
def exteriorDerivativeValue (η : FormValue (M := M) I q V) : FormValue (M := M) I (q + 1) V :=
  fun x => (extDerivWithin (coefficientsValue I η x) (extChartAt I x).target
    (extChartAt I x x)).compContinuousLinearMap (mvfderiv I (extChartAt I x) x)

/-- The zero-form with the prescribed value on the empty tuple. -/
def ofFunctionValue (f : M → V) : FormValue (M := M) I 0 V :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)

def toFunctionValue (η : FormValue (M := M) I 0 V) (x : M) : V :=
  η x Fin.elim0

def exteriorDerivative_extensionType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {q : ℕ}
    (η : FormValue (M := M) I q V) (x : M) {g : E → E [⋀^Fin q]→L[ℝ] V},
    DifferentiableAt ℝ g (extChartAt I x x) →
    g =ᶠ[𝓝[(extChartAt I x).target] (extChartAt I x x)] coefficientsValue I η x →
    exteriorDerivativeValue I η x =
      (extDeriv g (extChartAt I x x)).compContinuousLinearMap (mvfderiv I (extChartAt I x) x)

def toFunction_ofFunctionType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (f : M → V),
    toFunctionValue I (ofFunctionValue I f) = f

def ofFunction_toFunctionType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (η : FormValue (M := M) I 0 V),
    ofFunctionValue I (toFunctionValue I η) = η

/-- Smooth zero-forms have exactly the ordinary local smoothness of their functions. -/
def isSmooth_ofFunction_iffType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (f : M → V),
    IsSmoothValue I (ofFunctionValue I f) ↔
      ∀ a : M, ∀ z ∈ (extChartAt I a).target,
        _root_.GeoEleven.HasSmoothExtensionAt (f ∘ (extChartAt I a).symm)
          (extChartAt I a).target z

/-- In a boundaryless manifold, degree-zero forms correspond to smooth maps in the
ordinary manifold sense. -/
def isSmooth_ofFunction_iff_contMDiffType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M] (f : M → V),
    IsSmoothValue I (ofFunctionValue I f) ↔ ContMDiff I 𝓘(ℝ, V) ∞ f

def isSmooth_wedgeType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {p q : ℕ}
    {α : FormValue (M := M) I p ℝ} {β : FormValue (M := M) I q ℝ},
    IsSmoothValue I α → IsSmoothValue I β → IsSmoothValue I (wedgeValue I α β)

def coefficients_pullbackType : Prop :=
  ∀ {E F H K M N V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] {q : ℕ}
    {f : M → N} {a : M} {b : N} {z : E} (η : FormValue (M := N) J q V),
    z ∈ (extChartAt I a).target →
    f ((extChartAt I a).symm z) ∈ (extChartAt J b).source →
    MDifferentiableAt I J f ((extChartAt I a).symm z) →
    coefficientsValue I (pullbackValue I J f η) a z =
      (coefficientsValue J η b (chartMapValue I J f a b z)).compContinuousLinearMap
        (fderivWithin ℝ (chartMapValue I J f a b) (extChartAt I a).target z)

def isSmooth_pullback_of_chartExtensionsType : Prop :=
  ∀ {E F H K M N V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] {q : ℕ}
    {f : M → N} (η : FormValue (M := N) J q V),
    IsSmoothValue J η → MDifferentiable I J f →
    (∀ a : M, ∀ z ∈ (extChartAt I a).target,
      _root_.GeoEleven.HasSmoothExtensionAt
        (extChartAt J (f ((extChartAt I a).symm z)) ∘ f ∘ (extChartAt I a).symm)
        (extChartAt I a).target z) →
    IsSmoothValue I (pullbackValue I J f η)

def isSmooth_pullback_boundarylessType : Prop :=
  ∀ {E F H K M N V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] {q : ℕ}
    {f : M → N} [I.Boundaryless] {η : FormValue (M := N) J q V},
    IsSmoothValue J η → ContMDiff I J ∞ f → IsSmoothValue I (pullbackValue I J f η)

def isSmooth_pullback_ambientType : Prop :=
  ∀ {E F H K M N V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N] {q : ℕ} {f : M → N},
    _root_.GeoEleven.HasAmbientSmoothAtlas I M → _root_.GeoEleven.AmbientSmooth I J f →
    ∀ {η : FormValue (M := N) J q V},
      IsSmoothValue J η → IsSmoothValue I (pullbackValue I J f η)

def exteriorDerivative_ofFunctionType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    {f : M → V} {x : M}, MDifferentiableAt I 𝓘(ℝ, V) f x →
    ∀ v : Fin 1 → TangentSpace I x,
      exteriorDerivativeValue I (ofFunctionValue I f) x v = mvfderiv I f x (v 0)

set_option linter.checkUnivs false

def FiberType := type_of% @FiberValue
def FormType := type_of% @FormValue
def coefficientsType := type_of% @coefficientsValue
def IsSmoothType := type_of% @IsSmoothValue
def SmoothFormType := type_of% @SmoothFormValue
def chartMapType := type_of% @chartMapValue
def pullbackType := type_of% @pullbackValue
def wedgeFiberType := type_of% @wedgeFiberValue
def wedgeType := type_of% @wedgeValue
def exteriorDerivativeType := type_of% @exteriorDerivativeValue
def ofFunctionType := type_of% @ofFunctionValue
def toFunctionType := type_of% @toFunctionValue

end

end Specs.GeoEleven.Forms
