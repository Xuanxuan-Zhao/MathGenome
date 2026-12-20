import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Lines
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.RealProjectiveHomology
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.OpenQuotient

set_option autoImplicit false
set_option linter.checkUnivs false

noncomputable section

namespace Specs.Geo0702.Spin.Projectivization

open Bundle Set Topology
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.ModelData (Euclidean)
open scoped Bundle

universe u v w
variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

/-- Rank `m + 1` positive definite topological bundle data on the original fibers
and total space. Linear charts need only have a continuous metric matrix. -/
structure MetricBundle (m : ℕ) (ι : Type v) (E : Y → Type w)
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] where
  chart : ι → Trivialization (Euclidean (m + 1))
    (TotalSpace.proj (F := Euclidean (m + 1)) (E := E))
  covers : ∀ y, ∃ i, y ∈ (chart i).baseSet
  linear : ∀ i, (chart i).IsLinear ℝ
  metric : ∀ y, LinearMap.BilinForm ℝ (E y)
  symmetric : ∀ y a b, metric y a b = metric y b a
  positive : ∀ y (a : E y), a ≠ 0 → 0 < metric y a a
  continuousMetric : ∀ i, Continuous fun p :
      (chart i).baseSet × Euclidean (m + 1) × Euclidean (m + 1) =>
    metric p.1 ((chart i).symm p.1 p.2.1) ((chart i).symm p.1 p.2.2)

namespace MetricBundle

variable (B : MetricBundle m ι E)

abbrev Ambient := TotalSpace (Euclidean (m + 1)) E

/-- The actual unit vectors, with their topology as a subspace of the given bundle. -/
def UnitVectors := {v : Ambient (m := m) (E := E) // B.metric v.proj v.2 v.2 = 1}

instance : TopologicalSpace B.UnitVectors := inferInstanceAs (TopologicalSpace (Subtype _))

/-- The antipodal involution acts within each fiber. -/
def antipodal (v : B.UnitVectors) : B.UnitVectors :=
  ⟨⟨v.1.proj, -v.1.2⟩, by simpa using v.2⟩

theorem antipodal_involutive : Function.Involutive B.antipodal := by
  intro v
  apply Subtype.ext
  cases v with
  | mk v hv =>
    cases v
    exact congrArg (fun x => (⟨_, x⟩ : Ambient (m := m) (E := E))) (neg_neg _)

/-- The two unit generators of a line define one point. -/
def antipodalSetoid : Setoid B.UnitVectors where
  r a b := a = b ∨ a = B.antipodal b
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (by rw [h, B.antipodal_involutive])
    · rintro a b c (rfl | h) (rfl | k)
      · exact Or.inl rfl
      · exact Or.inr k
      · exact Or.inr h
      · exact Or.inl (by rw [h, k, B.antipodal_involutive])

abbrev Space := Quotient B.antipodalSetoid

def quotient : B.UnitVectors → B.Space := Quotient.mk _

def projection : B.Space → Y :=
  Quotient.lift (fun v : B.UnitVectors => v.1.proj) (by
    rintro a b (rfl | h)
    · rfl
    · rw [h]
      rfl)

def unitGenerator (l : B.Space) : E (B.projection l) :=
  cast (congrArg E (show B.projection (B.quotient l.out) = B.projection l from
    congrArg B.projection (Quotient.out_eq l))) l.out.1.2

/-- The tautological line is a submodule of the actual pullback fiber. -/
def tautological (l : B.Space) : Submodule ℝ (E (B.projection l)) :=
  ℝ ∙ B.unitGenerator l

def tautologicalMetric (l : B.Space) :
    LinearMap.BilinForm ℝ (B.tautological l) :=
  (B.metric (B.projection l)).compl₁₂ (B.tautological l).subtype (B.tautological l).subtype

/-- The ordinary linear dual of the tautological line in each fiber. -/
abbrev tautologicalDual (l : B.Space) := Module.Dual ℝ (B.tautological l)

/-- Orthogonality is taken in the original metric on the pullback fiber. -/
def orthogonalComplement (l : B.Space) : Submodule ℝ (E (B.projection l)) :=
  (B.metric (B.projection l) (B.unitGenerator l)).ker

/-- The orthogonal summand has the restricted metric of the pullback. -/
def orthogonalComplementMetric (l : B.Space) :
    LinearMap.BilinForm ℝ (B.orthogonalComplement l) :=
  (B.metric (B.projection l)).compl₁₂
    (B.orthogonalComplement l).subtype (B.orthogonalComplement l).subtype

/-- The pullback topology is induced by the projective point and the original
bundle vector. This applies also to each subbundle of the pullback. -/
@[instance_reducible] def subbundleTopology (F : ∀ l, Submodule ℝ (E (B.projection l))) :
    TopologicalSpace (TotalSpace (Euclidean (m + 1)) fun l => F l) :=
  .induced (fun p : TotalSpace (Euclidean (m + 1)) (fun l => F l) =>
    (p.proj, (⟨B.projection p.proj, p.2.1⟩ : Ambient (m := m) (E := E)))) inferInstance

/-- The metric duality sends a line vector to its pairing with line vectors. -/
def toDual (l : B.Space) :
    B.tautological l →ₗ[ℝ] B.tautologicalDual l := B.tautologicalMetric l

/-- The dual metric is transported by the fiberwise metric duality. -/
def duality (l : B.Space) :=
  { e : B.tautological l ≃ₗ[ℝ] B.tautologicalDual l // e.toLinearMap = B.toDual l }

def dualMetric (l : B.Space) (e : B.duality l) :
    LinearMap.BilinForm ℝ (B.tautologicalDual l) :=
  (B.tautologicalMetric l).compl₁₂ e.1.symm.toLinearMap e.1.symm.toLinearMap

def unitGenerator_unit : Prop :=
  ∀ l, B.metric (B.projection l) (B.unitGenerator l) (B.unitGenerator l) = 1

def tautological_at_quotient : Prop :=
  ∀ v : B.UnitVectors, B.tautological (B.quotient v) = ℝ ∙ v.1.2

/-- Lines in a single fiber, in their linear-algebraic description. -/
def FiberLines (_B : MetricBundle m ι E) (y : Y) :=
  { L : Submodule ℝ (E y) // Module.finrank ℝ L = 1 }

def RepresentsFiberLines : Prop :=
  ∀ y, ∃ e : {l : B.Space // B.projection l = y} ≃ B.FiberLines y,
    ∀ l, (e l).1 = l.2 ▸ B.tautological l.1

abbrev StandardProjective (m : ℕ) := P202Specs.RealProjectiveHomology.projective m

/-- The first coordinate of the local product is the original projection.
In each fiber the second coordinate represents the chart image of the line. -/
def ProjectiveChart (i : ι) :=
  { e : (B.projection ⁻¹' (B.chart i).baseSet : Set B.Space) ≃ₜ
      (B.chart i).baseSet × StandardProjective m //
    (∀ l, (e l).1.val = B.projection l.val) ∧
    ∀ (v : B.UnitVectors) (h : v.1.proj ∈ (B.chart i).baseSet),
      ∃ s : P202Specs.SpheresDisks.sphere m,
        (e ⟨B.quotient v, h⟩).2 = P202Specs.RealProjectiveHomology.quotientMap m s ∧
        ℝ ∙ (WithLp.ofLp s.val) = ℝ ∙ ((B.chart i) v.1).2 }

/-- A frame of the tautological line is a local section of the unit vector quotient. -/
def LocalUnitFrames : Prop :=
  ∀ l : B.Space, ∃ (U : Set B.Space) (_ : IsOpen U) (_ : l ∈ U)
    (s : U → B.UnitVectors), Continuous s ∧ ∀ q : U, B.quotient (s q) = q.val

def OrthogonalSplitting : Prop :=
  ∀ l, IsCompl (B.tautological l) (B.orthogonalComplement l) ∧
    Module.finrank ℝ (B.orthogonalComplement l) = m

/-- Forgetting smoothness preserves the trivializations and the metric on the
same fibers and on the same total-space topology. -/
def UnderlyingMetricBundle {n : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    (D : SmoothVectorBundle S (m + 1) ι E) (g : SmoothFiberMetric D) :=
  { T : MetricBundle m ι E // T.chart = D.trivialization ∧ T.metric = g.form }

/-- The topology of the dual line bundle, using the isometric identification
with the tautological bundle given by the positive definite metric. -/
@[instance_reducible] def dualTopology (e : ∀ l, B.duality l) :
    TopologicalSpace (TotalSpace (Euclidean (m + 1)) B.tautologicalDual) :=
  TopologicalSpace.induced
    (Y := TotalSpace (Euclidean (m + 1)) (fun l => ↥(B.tautological l)))
    (fun p => TotalSpace.mk p.proj ((e p.proj).val.symm p.2))
    (B.subbundleTopology B.tautological)

/-- The line charts, and the complement charts also in rank zero, are local
products whose coordinate maps are linear on fibers. -/
def HasLinearCharts (F : B.Space → Type w)
    [∀ l, AddCommGroup (F l)] [∀ l, Module ℝ (F l)]
    (T : TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)) (V : Type)
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] : Prop :=
  letI := T
  ∀ l, ∃ (U : Set B.Space) (_ : IsOpen U) (_ : l ∈ U)
      (e : ∀ q : U, F q.val ≃ₗ[ℝ] V),
    Continuous (fun p : {p : TotalSpace (Euclidean (m + 1)) F // p.proj ∈ U} =>
      e ⟨p.val.proj, p.property⟩ p.val.2) ∧
    Continuous (fun q : U × V => (⟨q.1.val, (e q.1).symm q.2⟩ :
      TotalSpace (Euclidean (m + 1)) F))

def TautologicalCharts : Prop :=
  B.HasLinearCharts (fun l => B.tautological l) (B.subbundleTopology B.tautological) ℝ

def ComplementCharts : Prop :=
  B.HasLinearCharts (fun l => B.orthogonalComplement l)
    (B.subbundleTopology B.orthogonalComplement) (Euclidean m)

def DualCharts (e : ∀ l, B.duality l) : Prop :=
  B.HasLinearCharts B.tautologicalDual (B.dualTopology e) ℝ

/-- A sign-transition presentation of the same tautological metric line.
The given frames are unit sections of the actual subbundle. -/
structure TautologicalPresentation (κ : Type (max u v w)) where
  transitions : _root_.Specs.Geo0702.Spin.Lines.RealMetricLine B.Space κ
  frame : ∀ i (p : (transitions.baseSet i)), B.tautological p.val
  unit : ∀ i p, B.tautologicalMetric p.val (frame i p) (frame i p) = 1
  continuous_frame : ∀ i,
    letI := B.subbundleTopology B.tautological
    Continuous (fun p : transitions.baseSet i =>
      (TotalSpace.mk' (Euclidean (m + 1)) p.val (frame i p) :
        TotalSpace (Euclidean (m + 1)) (fun l => ↥(B.tautological l))))
  change_frame : ∀ i j l (hi : l ∈ transitions.baseSet i) (hj : l ∈ transitions.baseSet j),
    frame j ⟨l, hj⟩ = (transitions.g i j l : ℝ) • frame i ⟨l, hi⟩

abbrev FiberHomeomorphism (y : Y) :=
  {l : B.Space // B.projection l = y} ≃ₜ StandardProjective m

end MetricBundle
/-- The dot product on the same coordinates used by the transition core. -/
def standardMetric (m : ℕ) : LinearMap.BilinForm ℝ (Euclidean (m + 1)) :=
  let e := (WithLp.linearEquiv 2 ℝ (Euclidean (m + 1))).symm.toLinearMap
  (innerₗ (EuclideanSpace ℝ (Fin (m + 1)))).compl₁₂ e e

/-- Orthogonal transitions on an arbitrary topological base have the usual
metric in every local frame. -/
def FromOrthogonalTransitions (Z : VectorBundleCore ℝ Y (Euclidean (m + 1)) ι) :=
  letI := Z.toTopologicalSpace
  letI := Z.addCommGroupFiber
  letI := Z.moduleFiber
  { B : MetricBundle m ι Z.Fiber //
    B.chart = Z.localTriv ∧ ∀ y, B.metric y = standardMetric m }

def OrthogonalTransitions (Z : VectorBundleCore ℝ Y (Euclidean (m + 1)) ι) : Prop :=
  ∀ i j y, y ∈ Z.baseSet i → y ∈ Z.baseSet j → ∀ a b,
    standardMetric m (Z.coordChange i j y a) (Z.coordChange i j y b) = standardMetric m a b

namespace Expected

abbrev MetricBundleType := type_of% (@MetricBundle)
abbrev MetricBundleValue : MetricBundleType := @MetricBundle

abbrev UnitVectorsType := type_of% (@MetricBundle.UnitVectors)
abbrev UnitVectorsValue : UnitVectorsType := @MetricBundle.UnitVectors

abbrev antipodalType := type_of% (@MetricBundle.antipodal)
abbrev antipodalValue : antipodalType := @MetricBundle.antipodal

abbrev SpaceType := type_of% (@MetricBundle.Space)
abbrev SpaceValue : SpaceType := @MetricBundle.Space

abbrev quotientType := type_of% (@MetricBundle.quotient)
abbrev quotientValue : quotientType := @MetricBundle.quotient

abbrev projectionType := type_of% (@MetricBundle.projection)
abbrev projectionValue : projectionType := @MetricBundle.projection

abbrev tautologicalType := type_of% (@MetricBundle.tautological)
abbrev tautologicalValue : tautologicalType := @MetricBundle.tautological

abbrev tautologicalMetricType := type_of% (@MetricBundle.tautologicalMetric)
abbrev tautologicalMetricValue : tautologicalMetricType := @MetricBundle.tautologicalMetric

abbrev tautologicalDualType := type_of% (@MetricBundle.tautologicalDual)
abbrev tautologicalDualValue : tautologicalDualType := @MetricBundle.tautologicalDual

abbrev orthogonalComplementType := type_of% (@MetricBundle.orthogonalComplement)
abbrev orthogonalComplementValue : orthogonalComplementType := @MetricBundle.orthogonalComplement

abbrev orthogonalComplementMetricType := type_of% (@MetricBundle.orthogonalComplementMetric)
abbrev orthogonalComplementMetricValue : orthogonalComplementMetricType := @MetricBundle.orthogonalComplementMetric

abbrev subbundleTopologyType := type_of% (@MetricBundle.subbundleTopology)
abbrev subbundleTopologyValue : subbundleTopologyType := @MetricBundle.subbundleTopology

abbrev dualMetricType := type_of% (@MetricBundle.dualMetric)
abbrev dualMetricValue : dualMetricType := @MetricBundle.dualMetric

abbrev dualTopologyType := type_of% (@MetricBundle.dualTopology)
abbrev dualTopologyValue : dualTopologyType := @MetricBundle.dualTopology

abbrev unitGenerator_unitType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E), B.unitGenerator_unit

abbrev tautological_at_quotientType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E), B.tautological_at_quotient

abbrev representsFiberLinesType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E), B.RepresentsFiberLines

abbrev localUnitFramesType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E), B.LocalUnitFrames

abbrev orthogonalSplittingType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E), B.OrthogonalSplitting

abbrev tautologicalChartsType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E), B.TautologicalCharts

abbrev complementChartsType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E), B.ComplementCharts

abbrev fiberHomeomorphismType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E) (y : Y), B.FiberHomeomorphism y

abbrev tautologicalPresentationType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E), Σ κ : Type (max u v w), B.TautologicalPresentation κ

abbrev projectiveChartType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E) (i : ι), B.ProjectiveChart i

abbrev metricDualityType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E) (l : B.Space), B.duality l

abbrev underlyingMetricBundleType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] {n : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  (D : SmoothVectorBundle S (m + 1) ι E) (g : SmoothFiberMetric D), MetricBundle.UnderlyingMetricBundle D g

abbrev dualChartsType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E)
  (e : ∀ l, B.duality l), B.DualCharts e

abbrev fromOrthogonalTransitionsType := ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v}
  {m : ℕ} (Z : VectorBundleCore ℝ Y (Euclidean (m + 1)) ι),
  OrthogonalTransitions Z → FromOrthogonalTransitions Z

end Expected
end Specs.Geo0702.Spin.Projectivization
