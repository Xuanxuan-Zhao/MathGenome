import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0104
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.PathIntegration

set_option autoImplicit false

namespace Specs.Geo0702.Core.TransportData

open Set Filter
open scoped Topology
open _root_.Geo0702
open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
open SmoothManifolds.TangentData (curveParameterSet)
open SmoothManifolds.PathIntegration
open P202.CurveData P202.ParallelData

universe u v w

variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {a b : ℝ}

private theorem coordinateC1 {γ : ℝ → M} {l r : ℝ}
    (hγ : SmoothOnInterval S γ l r) (hlr : l < r) :
    CoordinateC1On S γ (Icc l r) := by
  intro t ht
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (γ t)
  obtain ⟨U, hU, hzero, F, hF, hagree⟩ := (hγ.2.2 t ht hlr).2.2 e he hp
  let shift : ℝ → ℝ := fun x => x - t
  have hshift : ContDiff ℝ 1 shift := contDiff_id.sub contDiff_const
  have hside : Tendsto shift (𝓝[Icc l r] t) (𝓝[curveParameterSet (sideAt l r t)] 0) := by
    have hc := hshift.continuous.continuousWithinAt (s := Icc l r) (x := t)
    have heq : shift t = 0 := sub_self t
    rw [ContinuousWithinAt, heq] at hc
    exact tendsto_nhdsWithin_iff.mpr ⟨hc, Filter.eventually_mem_set.mpr
      (mem_of_superset self_mem_nhdsWithin (fun x hx => sub_mapsTo_side ht hx))⟩
  have hcoords : (fun x => (e (γ x)).val) =ᶠ[𝓝[Icc l r] t] (F ∘ shift) := by
    simpa [shift, Function.comp_def] using hagree.comp_tendsto hside
  have hF' : ContDiffAt ℝ 1 F (shift t) := by
    simpa [shift] using (hF.contDiffAt (hU.mem_nhds hzero)).of_le
      (by simp)
  exact ⟨e, he, hp, F ∘ shift, hF'.comp t hshift.contDiffAt,
    (hcoords.eq_of_nhdsWithin ht).symm, hcoords⟩

/-- The C¹ curve uses the actual clamped path and its smooth subdivision. -/
noncomputable def representative (γ : PiecewiseSmoothPath S a b) :
    PiecewiseC1Curve S a b :=
  let d := γ.piecewiseSmooth.2.2.choose
  { ordered := γ.ordered
    toFun := IccExtend γ.ordered γ.toFun
    continuousOn := γ.piecewiseSmooth.2.1
    pieces := d.count
    node := fun i => d.point i.val
    monotone_node := by
      intro i j hij
      exact Subdivision.point_le_point d (Nat.le_of_lt_succ i.isLt)
        (Nat.le_of_lt_succ j.isLt) hij
    first_node := d.first
    last_node := d.last
    regular := fun i => coordinateC1 (γ.piecewiseSmooth.2.2.choose_spec i.val i.isLt)
      (Subdivision.start_lt_end d i.isLt) }

theorem representative_apply (γ : PiecewiseSmoothPath S a b) (t : Icc a b) :
    representative γ t = γ t :=
  IccExtend_val γ.ordered γ.toFun t

set_option linter.checkUnivs false in
def FiberCastType :=
  {M : Type u} → {E : M → Type w} → {p q : M} → p = q → E p → E q

def fiberCastValue : FiberCastType.{u, w} :=
  fun {_ _ _ _} h x => h ▸ x

def TransportAtType :=
  {n r : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n kind M} → {ι : Type v} → {E : M → Type w} →
  [∀ p, AddCommGroup (E p)] → [∀ p, Module ℝ (E p)] →
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)] →
  {B : SmoothVectorBundle S r ι E} → BundleData.BundleConnection B →
  {a b : ℝ} → (γ : PiecewiseSmoothPath S a b) → (s t : Icc a b) → E (γ s) → E (γ t)

noncomputable def transportAtValue : TransportAtType.{u, v, w} :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _} C {_ _} γ s t x =>
    fiberCastValue (representative_apply γ t)
      (transport C (representative γ) s t (fiberCastValue (representative_apply γ s).symm x))

def TransportType :=
  {n r : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n kind M} → {ι : Type v} → {E : M → Type w} →
  [∀ p, AddCommGroup (E p)] → [∀ p, Module ℝ (E p)] →
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)] →
  {B : SmoothVectorBundle S r ι E} → BundleData.BundleConnection B →
  {a b : ℝ} → (γ : PiecewiseSmoothPath S a b) → E γ.start → E γ.finish

noncomputable def transportValue : TransportType.{u, v, w} :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _} C {_ _} γ =>
    transportAtValue C γ ⟨_, left_mem_Icc.mpr γ.ordered⟩ ⟨_, right_mem_Icc.mpr γ.ordered⟩

def BasedTransportType :=
  {n r : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n kind M} → {ι : Type v} → {E : M → Type w} →
  [∀ p, AddCommGroup (E p)] → [∀ p, Module ℝ (E p)] →
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)] →
  {B : SmoothVectorBundle S r ι E} → BundleData.BundleConnection B →
  {a b : ℝ} → {p q : M} → BasedPath S a b p q → E p → E q

noncomputable def basedTransportValue : BasedTransportType.{u, v, w} :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _} C {_ _ _ _} γ x =>
    fiberCastValue γ.property.2 (transportValue C γ.val (fiberCastValue γ.property.1.symm x))

/-- Transport has the values of the unique parallel solution on the interval. -/
def TransportRealizesParallelField : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : BundleData.BundleConnection B)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s : Icc a b) (x : E (γ s)),
    let c := representative γ
    let ξ := fiberCastValue (representative_apply γ s).symm x
    ∃ f : (t : ℝ) → E (c t), ParallelField C c f ∧ f s = ξ ∧
      (∀ t : Icc a b, transportAtValue C γ s t x = fiberCastValue (representative_apply γ t) (f t)) ∧
      ∀ g : (t : ℝ) → E (c t), ParallelField C c g → g s = ξ →
        ∀ t ∈ Icc a b, g t = f t

end Specs.Geo0702.Core.TransportData
