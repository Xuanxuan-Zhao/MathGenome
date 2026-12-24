import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace YeChenII.CoefficientSpec

open DiskSpec
open D12Complex (SphereCoordinate sphereCoordinate)

/-- A measurable coefficient on a plane open set, modulo Euclidean area-a.e. equality. -/
abbrev PlaneCoefficient (U : Set ℂ) := AEEqFun ℂ ℂ (planeArea.restrict U)

/-- Finite-coordinate coefficients indexed by sphere points. The omitted point of the
finite chart has spherical area zero. -/
abbrev SphereCoefficient (U : Set S) := AEEqFun S ℂ (sphericalArea.restrict U)

/-- Change the coefficient at a point to the coordinate whose derivative is `a`.
All coordinate transitions use nonzero `a`. -/
def beltramiChange (a v : ℂ) : ℂ := v * (a / (star a))

/-- Pullback at a point with complex derivative `a`, extended by zero at critical points. -/
def beltramiPullValue (a v : ℂ) : ℂ := v * ((star a) / a)

/-- Pullback at a point with complex derivative `a`, extended by zero at critical points. -/
def vectorPullValue (a v : ℂ) : ℂ := v / a

/-- Coordinate pullback on the domain where `f` is defined and lands in the field's domain. -/
def planeBeltramiPull (f ν : ℂ → ℂ) : ℂ → ℂ :=
  fun z => beltramiPullValue (deriv f z) (ν (f z))

def planeVectorPull (f X : ℂ → ℂ) : ℂ → ℂ :=
  fun z => vectorPullValue (deriv f z) (X (f z))

/-- Express a sphere coefficient in one of the two standard charts. For the reciprocal
chart, pull the finite-coordinate representative back by inversion. Its value at zero
can be assigned arbitrarily. -/
def sphereCoefficientIn (c : SphereCoordinate) (ν : S → ℂ) : ℂ → ℂ :=
  match c with
  | .finite => ν ∘ sphereFinite
  | .reciprocal => fun w => beltramiPullValue (- (w ^ 2)⁻¹) (ν (sphereFinite w⁻¹))

/-- A vector field along the two standard sphere charts is determined by its finite
coefficient and its reciprocal-coordinate value at infinity. -/
structure SphereVectorField where
  finite : ℂ → ℂ
  atInfinity : ℂ

def sphereVectorIn (c : SphereCoordinate) (X : SphereVectorField) : ℂ → ℂ :=
  match c with
  | .finite => X.finite
  | .reciprocal => fun w =>
      if w = 0 then X.atInfinity else -(w ^ 2) * X.finite w⁻¹

/-- The derivative factor in the finite target coordinate. At a pole use the zero
representative value of the coefficient in the reciprocal chart. -/
def planeSphereBeltramiFactor (f : ℂ → S) : ℂ → ℂ := by
  classical
  exact fun z =>
    if f z = sphereInfty then 0
    else beltramiPullValue (deriv (finiteChart ∘ f) z) 1

/-- Pullback by a plane-to-sphere map, using the finite representative up to the pole. -/
def planeSphereBeltramiPull (f : ℂ → S) (ν : S → ℂ) : ℂ → ℂ :=
  fun z => ν (f z) * planeSphereBeltramiFactor f z

def planeSphereVectorPull (f : ℂ → S) (X : SphereVectorField) : ℂ → ℂ := by
  classical
  exact fun z =>
    let c : SphereCoordinate := if f z = sphereInfty then .reciprocal else .finite
    planeVectorPull (sphereCoordinate c ∘ f) (sphereVectorIn c X) z

/-- The resulting vector field on the sphere. The reciprocal source chart supplies the
value at infinity. On open domains only the indicated source points are used. -/
def sphereVectorPull (f : S → S) (X : SphereVectorField) : SphereVectorField :=
  ⟨planeSphereVectorPull (f ∘ sphereFinite) X,
    planeSphereVectorPull (f ∘ (sphereCoordinate .reciprocal).symm) X 0⟩

/-- Express the derivative factor in finite source and target coordinates. -/
def sphereBeltramiFactor (f : S → S) : S → ℂ :=
  fun p => OnePoint.elim p 0 (planeSphereBeltramiFactor (f ∘ sphereFinite))

/-- Sphere pullback represented in the finite chart. The source pole is area null. -/
def sphereBeltramiPull (f : S → S) (ν : S → ℂ) : S → ℂ :=
  fun p => ν (f p) * sphereBeltramiFactor f p

/-- Package a measurable weighted composition as a coefficient class. The raw
representative is the displayed weighted composition. For arbitrary representatives,
null-set transport is needed only on the nonzero-weight locus. -/
def weightedCoefficientPull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {m : Measure A} {n : Measure B} (f : A → B) (a : A → ℂ)
    (hf : AEMeasurable f m) (ha : AEMeasurable a m) (ν : AEEqFun B ℂ n) :
    AEEqFun A ℂ m :=
  AEEqFun.mk (fun z => ν (f z) * a z)
    ((ν.measurable.comp_aemeasurable hf).mul ha).aestronglyMeasurable

/-- Plane pullback on coefficient classes when the coordinate map and its direction
factor are a.e. measurable. -/
def planeCoefficientPull {U W : Set ℂ} (f : ℂ → ℂ)
    (hf : AEMeasurable f (planeArea.restrict U))
    (ha : AEMeasurable (fun z => beltramiPullValue (deriv f z) 1) (planeArea.restrict U))
    (ν : PlaneCoefficient W) : PlaneCoefficient U :=
  weightedCoefficientPull f (fun z => beltramiPullValue (deriv f z) 1) hf ha ν

def planeSphereCoefficientPull {U : Set ℂ} {W : Set S} (f : ℂ → S)
    (hf : AEMeasurable f (planeArea.restrict U))
    (ha : AEMeasurable (planeSphereBeltramiFactor f) (planeArea.restrict U))
    (ν : SphereCoefficient W) : PlaneCoefficient U :=
  weightedCoefficientPull f (planeSphereBeltramiFactor f) hf ha ν

def sphereCoefficientPull {U W : Set S} (f : S → S)
    (hf : AEMeasurable f (sphericalArea.restrict U))
    (ha : AEMeasurable (sphereBeltramiFactor f) (sphericalArea.restrict U))
    (ν : SphereCoefficient W) : SphereCoefficient U :=
  weightedCoefficientPull f (sphereBeltramiFactor f) hf ha ν

/-- Evaluate the class pullback using any a.e.-equal input representative when null
sets pull back to null sets on the support of the weight. -/
def weightedCoefficientPull_ae_type : Prop :=
  ∀ {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {m : Measure A} {n : Measure B} (f : A → B) (a : A → ℂ)
    (hf : AEMeasurable f m) (ha : AEMeasurable a m)
    (_hs : MeasurableSet {z | a z ≠ 0})
    (_h : QuasiMeasurePreserving f (m.restrict {z | a z ≠ 0}) n)
    (ν : AEEqFun B ℂ n) (v : B → ℂ), (ν : B → ℂ) =ᵐ[n] v →
      (weightedCoefficientPull f a hf ha ν : A → ℂ) =ᵐ[m] (fun z => v (f z) * a z)

def planeCoefficientInvariant {U : Set ℂ} (f : ℂ → ℂ) (ν : PlaneCoefficient U) : Prop :=
  planeBeltramiPull f ν =ᵐ[planeArea.restrict U] ν

def sphereCoefficientInvariant {U : Set S} (f : S → S) (ν : SphereCoefficient U) : Prop :=
  sphereBeltramiPull f ν =ᵐ[sphericalArea.restrict U] ν

/-- The normalized field condition on any of the coefficient spaces. -/
def CoefficientNormalized {A : Type*} [MeasurableSpace A] {m : Measure A}
    (ν : AEEqFun A ℂ m) : Prop :=
  ∀ᵐ z ∂m, ‖ν z‖ = 0 ∨ ‖ν z‖ = 1

/-- Locally a pullback of a unit constant by a conformal coordinate. -/
def PlaneCoefficientRegular {U : Set ℂ} (ν : PlaneCoefficient U) : Prop :=
  IsOpen U ∧ ∀ p ∈ U, ∃ (V : Set ℂ) (g : ℂ → ℂ) (u : UnitPhase),
    p ∈ V ∧ V ⊆ U ∧ UnivalentOn V g ∧
    ν =ᵐ[planeArea.restrict V] planeBeltramiPull g (fun _ => (u : ℂ))

/-- Local conformal coordinates on a sphere open set, including at the pole. -/
def SphereCoefficientRegular {U : Set S} (ν : SphereCoefficient U) : Prop :=
  IsOpen U ∧ ∀ p ∈ U, ∃ (V : Set S) (g : S → ℂ) (u : UnitPhase),
    p ∈ V ∧ V ⊆ U ∧ SpherePlaneUnivalentOn V g ∧
    ν =ᵐ[sphericalArea.restrict V] sphereBeltramiPull (sphereFinite ∘ g) (fun _ => (u : ℂ))

/-- Strong local L¹ convergence, checked on each compact set in the limit domain. -/
def CoefficientTendstoLocallyL1 {ι : Type*} (l : Filter ι) (domains : ι → Set ℂ)
    (f : ι → ℂ → ℂ) (U : Set ℂ) (ν : ℂ → ℂ) : Prop :=
  LimitSpec.EventuallyContainsCompacts l domains U ∧
  ∀ K : Set ℂ, IsCompact K → K ⊆ U →
    IntegrableOn ν K planeArea ∧ (∀ᶠ i in l, IntegrableOn (f i) K planeArea) ∧
    Tendsto (fun i => ∫ z in K, ‖f i z - ν z‖ ∂planeArea) l (𝓝 0)

/-- A fixed open disk with a regular strong local limit in plane-source charts. -/
def PlaneRegularPatch {ι : Type*} {W : Set ℂ} (l : Filter ι)
    (domains : ι → Set ℂ) (P : ι → ℂ → ℂ) (μ : PlaneCoefficient W) (D : Set ℂ) : Prop :=
  (∃ c r, 0 < r ∧ D = disk c r) ∧
  (∀ᶠ i in l, UnivalentOn (domains i) (P i) ∧ Set.MapsTo (P i) (domains i) W) ∧
  ∃ ν : PlaneCoefficient D, PlaneCoefficientRegular ν ∧
    CoefficientTendstoLocallyL1 l domains (fun i => planeBeltramiPull (P i) μ) D ν

/-- A fixed open disk with a regular strong local limit in charts into the sphere. -/
def SphereRegularPatch {ι : Type*} {W : Set S} (l : Filter ι)
    (domains : ι → Set ℂ) (P : ι → ℂ → S) (μ : SphereCoefficient W) (D : Set ℂ) : Prop :=
  (∃ c r, 0 < r ∧ D = disk c r) ∧
  (∀ᶠ i in l, PlaneSphereUnivalentOn (domains i) (P i) ∧ Set.MapsTo (P i) (domains i) W) ∧
  ∃ ν : PlaneCoefficient D, PlaneCoefficientRegular ν ∧
    CoefficientTendstoLocallyL1 l domains (fun i => planeSphereBeltramiPull (P i) μ) D ν

section BindingTypes

set_option linter.checkUnivs false

abbrev PlaneCoefficient_type := Set ℂ → Type

abbrev SphereCoefficient_type := Set S → Type

abbrev beltramiChange_type := ℂ → ℂ → ℂ

abbrev beltramiPullValue_type := ℂ → ℂ → ℂ

abbrev vectorPullValue_type := ℂ → ℂ → ℂ

abbrev planeBeltramiPull_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ

abbrev planeVectorPull_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ

abbrev sphereCoefficientIn_type := SphereCoordinate → (S → ℂ) → ℂ → ℂ

abbrev SphereVectorField_type := Type

abbrev SphereVectorField_value : SphereVectorField_type := SphereVectorField

abbrev sphereVectorIn_type := SphereCoordinate → SphereVectorField → ℂ → ℂ

abbrev planeSphereBeltramiFactor_type := (ℂ → S) → ℂ → ℂ

abbrev planeSphereBeltramiPull_type := (ℂ → S) → (S → ℂ) → ℂ → ℂ

abbrev planeSphereVectorPull_type := (ℂ → S) → SphereVectorField → ℂ → ℂ

abbrev sphereVectorPull_type := (S → S) → SphereVectorField → SphereVectorField

abbrev sphereBeltramiFactor_type := (S → S) → S → ℂ

abbrev sphereBeltramiPull_type := (S → S) → (S → ℂ) → S → ℂ

abbrev weightedCoefficientPull_type := ∀ {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {m : Measure A} {n : Measure B} (f : A → B) (a : A → ℂ),
    AEMeasurable f m → AEMeasurable a m → AEEqFun B ℂ n → AEEqFun A ℂ m

abbrev planeCoefficientPull_type := ∀ {U W : Set ℂ} (f : ℂ → ℂ),
    AEMeasurable f (planeArea.restrict U) →
    AEMeasurable (fun z => beltramiPullValue (deriv f z) 1) (planeArea.restrict U) →
    PlaneCoefficient W → PlaneCoefficient U

abbrev planeSphereCoefficientPull_type := ∀ {U : Set ℂ} {W : Set S} (f : ℂ → S),
    AEMeasurable f (planeArea.restrict U) →
    AEMeasurable (planeSphereBeltramiFactor f) (planeArea.restrict U) →
    SphereCoefficient W → PlaneCoefficient U

abbrev sphereCoefficientPull_type := ∀ {U W : Set S} (f : S → S),
    AEMeasurable f (sphericalArea.restrict U) →
    AEMeasurable (sphereBeltramiFactor f) (sphericalArea.restrict U) →
    SphereCoefficient W → SphereCoefficient U

abbrev planeCoefficientInvariant_type := ∀ {U : Set ℂ}, (ℂ → ℂ) → PlaneCoefficient U → Prop

abbrev sphereCoefficientInvariant_type := ∀ {U : Set S}, (S → S) → SphereCoefficient U → Prop

abbrev CoefficientNormalized_type := ∀ {A : Type*} [MeasurableSpace A] {m : Measure A}, AEEqFun A ℂ m → Prop

abbrev PlaneCoefficientRegular_type := ∀ {U : Set ℂ}, PlaneCoefficient U → Prop

abbrev SphereCoefficientRegular_type := ∀ {U : Set S}, SphereCoefficient U → Prop

abbrev CoefficientTendstoLocallyL1_type := ∀ {ι : Type*}, Filter ι → (ι → Set ℂ) → (ι → ℂ → ℂ) →
    Set ℂ → (ℂ → ℂ) → Prop

abbrev PlaneRegularPatch_type := ∀ {ι : Type*} {W : Set ℂ}, Filter ι → (ι → Set ℂ) → (ι → ℂ → ℂ) →
    PlaneCoefficient W → Set ℂ → Prop

abbrev SphereRegularPatch_type := ∀ {ι : Type*} {W : Set S}, Filter ι → (ι → Set ℂ) → (ι → ℂ → S) →
    SphereCoefficient W → Set ℂ → Prop

end BindingTypes

end YeChenII.CoefficientSpec
