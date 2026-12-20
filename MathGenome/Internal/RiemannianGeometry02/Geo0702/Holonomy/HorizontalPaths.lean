import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Horizontal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.HorizontalPaths
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Holonomy.HorizontalPaths

open Set Filter Bundle
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.LieBracketData SmoothManifolds.PathIntegrationData
open P202.ConnectionData P202.CurveConnectionData P202.CurveData P202.ParallelData
open Geo0702.FrameData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat dim)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.HorizontalPaths
open Specs.Geo0702.Core.TransportData (transportAtValue fiberCastValue representative_apply)
open Specs.Geo0702.Core.Transport (HasSmoothExtensionAt)
open scoped ContDiff Topology Matrix

universe u v z

section Geometry

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}

open private evaluatedMetricFrame evaluatedMetricFrame_apply
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm

theorem horizontalVelocity (F : FramePrincipal A g carrier L H)
    {C : Connection B} (conn : FrameConnection F C) : HorizontalVelocity F conn := by
  letI := F.topology
  intro c J t ht hJ w hw
  let ξ := principalOneForm F.bundle conn.connection.form (c t) w
  change ξ = 0 ↔ _
  constructor
  · intro hξ j
    rw [conn.curve_formula ht hJ hw j]
    change evaluateFrame F (c t) (fun i => (conn.lieMatrix ξ : Mat r) i j) = 0
    rw [hξ, map_zero, ← evaluatedMetricFrame_apply]
    exact map_zero (evaluatedMetricFrame F (c t)).val
  · intro h
    apply conn.lieMatrix.injective
    rw [map_zero]
    apply Subtype.ext
    ext i j
    have hj := (conn.curve_formula ht hJ hw j).symm.trans (h j)
    change evaluateFrame F (c t) (fun i => (conn.lieMatrix ξ : Mat r) i j) = 0 at hj
    rw [← evaluatedMetricFrame_apply] at hj
    have hcol := (evaluatedMetricFrame F (c t)).val.injective
      (hj.trans (map_zero (evaluatedMetricFrame F (c t)).val).symm)
    exact congrFun hcol i

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
private theorem fiberCastValue_trans {p q y : M} (h : p = q) (k : q = y) (x : E p) :
    fiberCastValue k (fiberCastValue h x) = fiberCastValue (h.trans k) x := by
  cases h
  cases k
  rfl

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
private theorem fiberCastValue_eq_cast {p q : M} (h : p = q) (x : E p) :
    fiberCastValue h x = cast (congrArg E h) x := by
  cases h
  rfl

theorem liftFrameChange {C : Connection B} (F : FramePrincipal A g carrier L H) {l h : ℝ} :
    LiftFrameChange (C := C) (l := l) (h := h) F := by
  letI := F.topology
  intro γ s c hc he k
  let c' := fun t => F.bundle.action.act (c t) k
  have hc' (t : Icc l h) : (c' t).val.1 = γ t :=
    (F.projection (c' t)).symm.trans
      ((F.bundle.proj_act (c t) k).trans ((F.projection (c t)).trans (hc t)))
  change ∃ hc' : ∀ t, (c' t).val.1 = γ t, _
  refine ⟨hc', ?_⟩
  have hr (t : Icc l h) (x : Euclidean r) :
      evalOver γ c' hc' t x = evalOver γ c hc t (A k *ᵥ x) := by
    have hact := F.action (c t) k x
    let p := (F.projection (c' t)).symm.trans
      ((F.bundle.proj_act (c t) k).trans (F.projection (c t)))
    change cast (congrArg E p) ((c' t).val.2.val x) = _ at hact
    rw [← fiberCastValue_eq_cast p] at hact
    have hcast := congrArg (fiberCastValue (hc t)) hact
    rw [fiberCastValue_trans] at hcast
    exact hcast
  intro t x
  rw [hr t, hr s, he]

open SmoothManifolds.FrameData (VectorSmoothAt totalize totalize_of_mem)
open P202.Geometry.CurveCovariantDerivative (coefficientsAlong_of_mem scalar_chain)
open P202.Geometry.ParallelTransport

private theorem columnCoefficientsWithin
    (F : FramePrincipal A g carrier L H)
    {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU) :
    letI := F.topology
    ∀ {c : ℝ → {p : FrameTotal g // carrier p}} {J : Set ℝ} {t : ℝ},
      ContinuousWithinAt c J t → F.bundle.proj (c t) ∈ U →
      ∀ j : Fin r, ∀ i : Fin r,
        (fun s => coefficientsAlong b (F.bundle.proj ∘ c) (fun s => frameColumn F (c s) j) s i)
          =ᶠ[𝓝[J] t]
        (fun s => totalize (fun q => frameCoordinates F b q i j) (c s)) := by
  letI := F.topology
  intro c J t hc ht j i
  have hmem := (F.bundle.continuous_proj.continuousAt.comp_continuousWithinAt hc)
    (hU.mem_nhds ht)
  filter_upwards [hmem] with s hs
  rw [coefficientsAlong_of_mem b (F.bundle.proj ∘ c)
    (fun s => frameColumn F (c s) j) s hs]
  exact (totalize_of_mem (U := F.bundle.proj ⁻¹' U)
    (fun q => frameCoordinates F b q i j) (c s) hs).symm

/-- A continuous frame curve gives continuous columns in the original
vector bundle, using the actual total-space topology. -/
theorem frameColumn_continuousOn
    (F : FramePrincipal A g carrier L H)
    (hA : ∀ k i j, VectorSmoothAt L.smoothStructure.val (fun k' => A k' i j) k) :
    letI := F.topology
    ∀ {c : ℝ → {p : FrameTotal g // carrier p}} {J : Set ℝ},
      ContinuousOn c J → ∀ j : Fin r,
      ContinuousOn (fun s => (⟨F.bundle.proj (c s), frameColumn F (c s) j⟩ :
        TotalSpace (Euclidean r) E)) J := by
  letI := F.topology
  intro c J hc j t ht
  let p := F.bundle.proj (c t)
  obtain ⟨U, hU, hpt, ⟨b⟩⟩ := SmoothManifolds.ConstantRankBundles.exists_localFrame B p
  have hbase := F.bundle.continuous_proj.continuousAt.comp_continuousWithinAt (hc t ht)
  apply field_continuousWithinAt_of_coefficients b hpt hbase
  apply continuousWithinAt_pi.mpr
  intro i
  let qi := totalize (fun q => frameCoordinates F b q i j)
  have hsm : VectorSmoothAt F.bundle.totalManifold.smoothStructure.val qi (c t) :=
    FrameConnectionForm.frameCoordinates_smoothAt F hA b ⟨c t, hpt⟩ i j
  have hcont := hsm.1.comp_continuousWithinAt (hc t ht)
  have heq := columnCoefficientsWithin F b (hc t ht) hpt j i
  exact hcont.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin ht)

/-- Horizontality of a velocity implies the actual parallel equation for
each column, with its derivative taken on the same parameter set. -/
theorem frameColumn_hasDerivative_zero
    (F : FramePrincipal A g carrier L H)
    (hA : ∀ k i j, VectorSmoothAt L.smoothStructure.val (fun k' => A k' i j) k)
    {C : Connection B} (conn : FrameConnection F C) :
    letI := F.topology
    ∀ {c : ℝ → {p : FrameTotal g // carrier p}} {J : Set ℝ} {t : ℝ},
      t ∈ J → UniqueDiffWithinAt ℝ J t →
      ∀ {w : TangentSpace F.bundle.totalManifold (c t)},
        HasVelocityWithinAt F.bundle.totalManifold c J t w →
        w ∈ horizontalSpace F.bundle conn.connection (c t) →
        ∀ j : Fin r, HasCovariantDerivativeWithinAt C (F.bundle.proj ∘ c)
          (fun s => frameColumn F (c s) j) J t 0 := by
  letI := F.topology
  intro c J t ht hJ w hw hhor j
  let p := F.bundle.proj (c t)
  obtain ⟨U, hU, hpt, ⟨b⟩⟩ := SmoothManifolds.ConstantRankBundles.exists_localFrame B p
  let df (i : Fin r) := frameCoordinateDerivative F b ⟨c t, hpt⟩ w i j
  have hsm (i : Fin r) :=
    FrameConnectionForm.frameCoordinates_smoothAt F hA b ⟨c t, hpt⟩ i j
  have hcoeff : HasDerivWithinAt
      (coefficientsAlong b (F.bundle.proj ∘ c) (fun s => frameColumn F (c s) j)) df J t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hd := scalar_chain hw _ (hsm i)
    have heq := columnCoefficientsWithin F b hw.1 hpt j i
    exact hd.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin ht)
  refine ⟨_, FrameConnectionForm.withinVelocity_comp F.bundle.smooth_proj ht hw,
    U, hU, b, hpt, df, hcoeff, ?_⟩
  have hzero := (horizontalVelocity F conn ht hJ hw).mp hhor j
  change covariantDerivativeWithin C (F.bundle.proj ∘ c)
    (fun s => frameColumn F (c s) j) J t = 0 at hzero
  rw [FrameConnectionForm.curveDerivativeFrameColumn F C b ht hJ hpt hw j hsm] at hzero
  rw [frameDerivative, coefficientsAlong_of_mem b (F.bundle.proj ∘ c)
    (fun s => frameColumn F (c s) j) t hpt]
  exact hzero.symm

open SmoothManifolds.PathIntegration (Subdivision.point_le_point Subdivision.point_mem
  Subdivision.start_lt_end)
open private coordinateC1 from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData

private theorem subdivision_piece_subset {l h : ℝ} (d : Subdivision l h) (i : Fin d.count) :
    Icc (d.point i.val) (d.point (i.val + 1)) ⊆ Icc l h :=
  Icc_subset_Icc (Subdivision.point_mem d i.isLt.le).1
    (Subdivision.point_mem d (Nat.succ_le_of_lt i.isLt)).2

private def curveOnSubdivision {l h : ℝ} (γ : PiecewiseSmoothPath S l h)
    (d : Subdivision l h)
    (hd : ∀ i < d.count, SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
      (d.point i) (d.point (i + 1)))
    (proj : ℝ → M)
    (hbase : EqOn proj (Specs.Geo0702.Core.TransportData.representative γ) (Icc l h)) :
    PiecewiseC1Curve S l h :=
  { ordered := γ.ordered
    toFun := proj
    continuousOn := (Specs.Geo0702.Core.TransportData.representative γ).continuousOn.congr hbase
    pieces := d.count
    node := fun i => d.point i.val
    monotone_node := fun i j hij =>
      Subdivision.point_le_point d (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij
    first_node := d.first
    last_node := d.last
    regular := fun i =>
      P202.Geometry.PiecewiseCurves.CoordinateC1On.congr
        (coordinateC1 (hd i.val i.isLt) (Subdivision.start_lt_end d i.isLt))
        (hbase.mono (subdivision_piece_subset d i)) }

private theorem projectedPath_eq
    (F : FramePrincipal A g carrier L H)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h)
    (c : Icc l h → {p : FrameTotal g // carrier p}) (hc : ∀ t, (c t).val.1 = γ t) :
    letI := F.topology
    EqOn (F.bundle.proj ∘ IccExtend γ.ordered c) (Specs.Geo0702.Core.TransportData.representative γ)
      (Icc l h) := by
  letI := F.topology
  intro x hx
  let y : Icc l h := ⟨x, hx⟩
  change F.bundle.proj (IccExtend γ.ordered c y) = _
  rw [IccExtend_val γ.ordered c y, representative_apply γ y]
  exact (F.projection (c y)).trans (hc y)

private theorem cast_projectedColumn
    (F : FramePrincipal A g carrier L H)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h)
    (c : Icc l h → {p : FrameTotal g // carrier p}) (hc : ∀ t, (c t).val.1 = γ t) :
    letI := F.topology
    ∀ q : Icc l h, ∀ j : Fin r,
      fiberCastValue (projectedPath_eq F γ c hc q.property)
          (frameColumn F (IccExtend γ.ordered c q) j) =
        fiberCastValue (representative_apply γ q).symm (evalOver γ c hc q (Pi.single j 1)) := by
  letI := F.topology
  intro q j
  let η := Specs.Geo0702.Core.TransportData.representative γ
  have hh (p : {p : FrameTotal g // carrier p}) (e : p = c q)
      (k : F.bundle.proj p = η q) :
      fiberCastValue k
        (cast (congrArg E (F.projection p).symm) (p.val.2.val (Pi.single j 1))) =
      fiberCastValue (representative_apply γ q).symm
        (fiberCastValue (hc q) ((c q).val.2.val (Pi.single j 1))) := by
    subst p
    rw [← fiberCastValue_eq_cast (F.projection (c q)).symm, fiberCastValue_trans,
      fiberCastValue_trans]
  exact hh _ (IccExtend_val γ.ordered c q) (projectedPath_eq F γ c hc q.property)

/-- Every column of a horizontal lift is transported along the base path.
The comparison uses the specified subdivision for the derivatives,
and subdivision independence for the resulting transport. -/
theorem horizontalColumn_transport
    (F : FramePrincipal A g carrier L H)
    (hA : ∀ k i j, VectorSmoothAt L.smoothStructure.val (fun k' => A k' i j) k)
    {C : Connection B} (conn : FrameConnection F C)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (d : Subdivision l h)
    (hd : ∀ i < d.count, SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
      (d.point i) (d.point (i + 1)))
    (c : Icc l h → {p : FrameTotal g // carrier p})
    (hc : ∀ t, (c t).val.1 = γ t)
    (hhor : HorizontalOn F conn γ.ordered d c)
    (s t : Icc l h) (j : Fin r) :
    evalOver γ c hc t (Pi.single j 1) =
      transportAtValue C γ s t (evalOver γ c hc s (Pi.single j 1)) := by
  letI := F.topology
  let f := IccExtend γ.ordered c
  let proj := F.bundle.proj ∘ f
  let col := fun x => frameColumn F (f x) j
  have hcont : ContinuousOn f (Icc l h) :=
    (hhor.1.comp continuous_projIcc).continuousOn
  have hbase := projectedPath_eq F γ c hc
  let β := curveOnSubdivision γ d hd proj hbase
  have hcol := frameColumn_continuousOn F hA hcont j
  have hp (i : Fin d.count) : d.point i.val < d.point (i.val + 1) :=
    Subdivision.start_lt_end d i.isLt
  have hder (i : Fin d.count) :
      ∀ y ∈ Icc (β.node i.castSucc) (β.node i.succ),
        HasCovariantDerivativeWithinAt C β col
          (Icc (β.node i.castSucc) (β.node i.succ)) y 0 := by
    intro y hy
    obtain ⟨w, hvel, hh⟩ := (hhor.2 i.val i.isLt).2 y hy
    exact frameColumn_hasDerivative_zero F hA conn hy (uniqueDiffOn_Icc (hp i) y hy) hvel hh j
  have hpar : ParallelField C β col :=
    ⟨hcol, fun i => c1FieldOn_of_parallel_equation C (hp i) (β.regular i)
      (β.continuousOn.mono (subdivision_piece_subset d i))
        (hcol.mono (subdivision_piece_subset d i)) (hder i),
      fun i _ => hder i⟩
  let η := Specs.Geo0702.Core.TransportData.representative γ
  have hβ := (Geo0701.C0104.selectedField_parallel C β s (col s)).1
  have hβs := selectedField_initial C β s (col s)
  have hcol_t : col t = transport C β s t (col s) :=
    parallel_ext C β hpar hβ s hβs.symm t t.property
  have hre := transport_subdivision_independent C β η hbase s t (col s)
  change transport C η s t (fiberCastValue (hbase s.property) (col s)) =
    fiberCastValue (hbase t.property) (transport C β s t (col s)) at hre
  rw [cast_projectedColumn F γ c hc s j, ← hcol_t, cast_projectedColumn F γ c hc t j] at hre
  change evalOver γ c hc t (Pi.single j 1) =
    fiberCastValue (representative_apply γ t)
      (transport C η s t (fiberCastValue (representative_apply γ s).symm
        (evalOver γ c hc s (Pi.single j 1))))
  rw [hre, fiberCastValue_trans]
  rfl

open private fiberEquiv fiberEquiv_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
open private frame_ext from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

/-- A horizontal frame curve satisfies the transport formula on all vectors,
and hence is determined by its initial frame. -/
theorem horizontalFrame_transport
    (F : FramePrincipal A g carrier L H)
    (hA : ∀ k i j, VectorSmoothAt L.smoothStructure.val (fun k' => A k' i j) k)
    {C : Connection B} (conn : FrameConnection F C)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (d : Subdivision l h)
    (hd : ∀ i < d.count, SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
      (d.point i) (d.point (i + 1)))
    (c : Icc l h → {p : FrameTotal g // carrier p})
    (hc : ∀ t, (c t).val.1 = γ t)
    (hhor : HorizontalOn F conn γ.ordered d c)
    (s t : Icc l h) (x : Euclidean r) :
    evalOver γ c hc t x = transportAtValue C γ s t (evalOver γ c hc s x) := by
  let e (q : Icc l h) := (c q).val.2.val.trans (fiberEquiv (hc q))
  have hEval (q : Icc l h) (x : Euclidean r) : e q x = evalOver γ c hc q x :=
    fiberEquiv_apply (hc q) _
  obtain ⟨T, hT, _⟩ := parallelTransportAt_linearEquiv C γ s t
  have hLinear : (e t).toLinearMap = ((e s).trans T).toLinearMap := by
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro j
    rw [Pi.basisFun_apply]
    change e t (Pi.single j 1) = T (e s (Pi.single j 1))
    rw [hEval, hEval, hT]
    exact horizontalColumn_transport F hA conn γ d hd c hc hhor s t j
  have hx := DFunLike.congr_fun hLinear x
  change e t x = T (e s x) at hx
  rw [hEval, hEval, hT] at hx
  exact hx

open private curve_smooth_comp from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
open SmoothManifolds.PathIntegration (smoothOnInterval_congr)

/-- The lift may use its own subdivision. Smoothness of the base path on
that subdivision follows by projection. -/
theorem horizontalFrame_transport_on_own_subdivision
    (F : FramePrincipal A g carrier L H)
    (hA : ∀ k i j, VectorSmoothAt L.smoothStructure.val (fun k' => A k' i j) k)
    {C : Connection B} (conn : FrameConnection F C)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (d : Subdivision l h)
    (c : Icc l h → {p : FrameTotal g // carrier p})
    (hc : ∀ t, (c t).val.1 = γ t)
    (hhor : HorizontalOn F conn γ.ordered d c)
    (s t : Icc l h) (x : Euclidean r) :
    evalOver γ c hc t x = transportAtValue C γ s t (evalOver γ c hc s x) := by
  letI := F.topology
  let f := IccExtend γ.ordered c
  let proj := F.bundle.proj ∘ f
  have hbase := projectedPath_eq F γ c hc
  refine horizontalFrame_transport F hA conn γ d ?_ c hc hhor s t x
  intro i hi
  have hsm := (hhor.2 i hi).1
  have hproj : SmoothOnInterval S proj (d.point i) (d.point (i + 1)) :=
    ⟨hsm.1, F.bundle.continuous_proj.comp_continuousOn hsm.2.1, fun y hy hlt =>
      curve_smooth_comp F.bundle.totalManifold S F.bundle.proj F.bundle.smooth_proj
        (f y) _ (fun v => f (y + v)) (hsm.2.2 y hy hlt)⟩
  exact smoothOnInterval_congr S proj _ hproj
    (hbase.symm.mono (subdivision_piece_subset d ⟨i, hi⟩))

/-- Comparison with any frame path satisfying the transport formula. -/
theorem horizontalFrame_unique
    (F : FramePrincipal A g carrier L H)
    (hA : ∀ k i j, VectorSmoothAt L.smoothStructure.val (fun k' => A k' i j) k)
    {C : Connection B} (conn : FrameConnection F C)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (d : Subdivision l h)
    (c c' : Icc l h → {p : FrameTotal g // carrier p})
    (hc : ∀ t, (c t).val.1 = γ t) (hc' : ∀ t, (c' t).val.1 = γ t)
    (hhor : HorizontalOn F conn γ.ordered d c') (s : Icc l h)
    (hformula : ∀ t x, evalOver γ c hc t x =
      transportAtValue C γ s t (evalOver γ c hc s x))
    (hinit : ∀ x, evalOver γ c' hc' s x = evalOver γ c hc s x) : c' = c := by
  funext t
  apply Subtype.ext
  apply frame_ext ((hc' t).trans (hc t).symm)
  intro x
  have he := horizontalFrame_transport_on_own_subdivision F hA conn γ d c' hc' hhor s t x
  rw [hinit, ← hformula] at he
  have hcast {p q : M} (h : p = q) (x : E p) : HEq (fiberCastValue h x) x := by
    cases h
    rfl
  exact (hcast (hc' t) _).symm.trans ((heq_of_eq he).trans (hcast (hc t) _))

private theorem withinVelocity_of_smoothOnInterval
    {m : ℕ} {kind : ModelKind} {N : Type u} [TopologicalSpace N]
    (T : SmoothManifold m kind N) {f : ℝ → N} {l h t : ℝ}
    (hsm : SmoothOnInterval T f l h) (hlh : l < h) (ht : t ∈ Icc l h) :
    ∃ w : TangentSpace T (f t), HasVelocityWithinAt T f (Icc l h) t w := by
  obtain ⟨e, he, hp, v, hv, _, heq⟩ := coordinateC1 hsm hlh t ht
  let K := P202.MetricData.tangentStructure T
  let w := (K.fiberCoordinates.equiv e he (f t) hp).symm (deriv v t)
  refine ⟨w, hsm.2.1 t ht, e, he, hp, ?_⟩
  change HasDerivWithinAt (fun s => (e (f s)).val)
    (K.fiberCoordinates.equiv e he (f t) hp w) (Icc l h) t
  rw [LinearEquiv.apply_symm_apply]
  exact ((hv.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt).congr_of_eventuallyEq
    heq (heq.eq_of_nhdsWithin ht)

/-- Once the transported frames form a smooth curve on the indicated pieces,
its velocities are horizontal on those pieces. -/
theorem horizontalOn_of_transport
    (F : FramePrincipal A g carrier L H)
    {C : Connection B} (conn : FrameConnection F C)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (d : Subdivision l h)
    (hd : ∀ i < d.count, SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
      (d.point i) (d.point (i + 1)))
    (c : Icc l h → {p : FrameTotal g // carrier p}) (hc : ∀ t, (c t).val.1 = γ t)
    (s : Icc l h) (hval : ∀ t x,
      evalOver γ c hc t x = transportAtValue C γ s t (evalOver γ c hc s x)) :
    letI := F.topology
    Continuous c →
      (∀ i < d.count, SmoothOnInterval F.bundle.totalManifold (IccExtend γ.ordered c)
        (d.point i) (d.point (i + 1))) →
      HorizontalOn F conn γ.ordered d c := by
  letI := F.topology
  intro hcont hsmooth
  let f := IccExtend γ.ordered c
  let proj := F.bundle.proj ∘ f
  have hbase := projectedPath_eq F γ c hc
  let β := curveOnSubdivision γ d hd proj hbase
  refine ⟨hcont, ?_⟩
  intro i hi
  have hi' := Subdivision.start_lt_end d hi
  refine ⟨hsmooth i hi, fun t ht => ?_⟩
  obtain ⟨w, hw⟩ := withinVelocity_of_smoothOnInterval F.bundle.totalManifold (hsmooth i hi) hi' ht
  refine ⟨w, hw, (horizontalVelocity F conn ht (uniqueDiffOn_Icc hi' t ht) hw).mpr ?_⟩
  intro j
  let col := fun t => frameColumn F (f t) j
  let y := selectedField C β s (col s)
  have hpar := (Geo0701.C0104.selectedField_parallel C β s (col s)).1
  have heq (q : Icc l h) : y q = col q := by
    let η := Specs.Geo0702.Core.TransportData.representative γ
    have ht := transport_subdivision_independent C β η hbase s q (col s)
    change transport C η s q (fiberCastValue (hbase s.property) (col s)) =
      fiberCastValue (hbase q.property) (y q) at ht
    have hv := hval q (Pi.single j 1)
    change evalOver γ c hc q (Pi.single j 1) =
      fiberCastValue (representative_apply γ q)
        (transport C η s q (fiberCastValue (representative_apply γ s).symm
          (evalOver γ c hc s (Pi.single j 1)))) at hv
    rw [cast_projectedColumn F γ c hc s j] at ht
    have hh := congrArg (fiberCastValue (representative_apply γ q).symm) hv
    rw [fiberCastValue_trans] at hh
    have hinv (q₀ q₁ : M) (h : q₀ = q₁) (x : E q₀) : fiberCastValue (h.trans h.symm) x = x := by
      cases h
      rfl
    rw [hinv _ _ (representative_apply γ q), ht, ← cast_projectedColumn F γ c hc q j] at hh
    have inj {p q : M} (h : p = q) : Function.Injective (fiberCastValue (E := E) h) := by
      cases h
      exact fun _ _ h => h
    exact (inj (hbase q.property) hh).symm
  let k : Fin d.count := ⟨i, hi⟩
  have hder := hpar.2.2 k hi' t ht
  have hder' := covariantDerivative_congr ht hder
    (fun q hq => (heq ⟨q, subdivision_piece_subset d k hq⟩).symm)
  exact P202.Geometry.CurveCovariantDerivative.covariantDerivativeWithin_eq C ht
    (uniqueDiffOn_Icc hi' t ht) hder'

end Geometry

section Transport

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}

theorem transportedFrames (g : SmoothFiberMetric B) (C : Connection B) :
    TransportedFrames g C := by
  classical
  intro hc l h γ s e
  choose T hT _ using fun t => parallelTransportAt_linearEquiv C γ s t
  let f := fun t => e.trans (T t)
  have hf (t : Icc l h) (x : Euclidean r) :
      f t x = transportAtValue C γ s t (e x) := hT t (e x)
  refine ⟨f, ⟨hf, ?_, ?_⟩, ?_⟩
  · intro t x y
    rw [hf, hf]
    exact parallelTransportAt_pairing C g.form g.smooth hc γ s t (e x) (e y)
  · intro D t x
    exact hf t (D x)
  · intro f' hf'
    funext t
    ext x
    exact (hf'.1 t x).trans (hf t x).symm

/-- Parallel transport determines the frame above each point of the base path. -/
theorem exists_transportMetricFrame (g : SmoothFiberMetric B) (C : Connection B)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (s : Icc l h)
    (e : MetricFrame (r := r) (g.form (γ s))) :
    ∃! c : (t : Icc l h) → MetricFrame (r := r) (g.form (γ t)),
      ∀ t x, (c t).val x = transportAtValue C γ s t (e.val x) := by
  obtain ⟨f, ⟨hval, hgram, _⟩, _⟩ := transportedFrames g C hC γ s e.val
  refine ⟨fun t => ⟨f t, fun x y => (hgram t x y).trans (e.property x y)⟩, hval, ?_⟩
  intro c hc
  funext t
  apply Subtype.ext
  exact LinearEquiv.ext fun x => (hc t x).trans (hval t x).symm

open private totalSpace_eq from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

/-- A transported vector is continuous across the entire closed interval. -/
theorem transportedVector_continuous (C : Connection B)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (s : Icc l h) (x : E (γ s)) :
    Continuous (fun t : Icc l h =>
      (⟨γ t, transportAtValue C γ s t x⟩ : TotalSpace (Euclidean r) E)) := by
  obtain ⟨f, hf, _, hval, _⟩ := parallelTransportAt_realizesParallelField C γ s x
  apply (hf.1.comp_continuous continuous_subtype_val (fun t => t.property)).congr
  intro t
  have hcast {p q : M} (h : p = q) (z : E p) : HEq z (fiberCastValue h z) := by
    cases h
    rfl
  exact totalSpace_eq (γ.toPiecewiseC1Curve_apply t)
    ((hcast _ (f t)).trans (heq_of_eq (hval t).symm))

end Transport

section MetricFramePaths

open Specs.Geo0702.Core.OrthogonalGroup (O)
open scoped Matrix.Norms.Elementwise

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}

local notation "P" => {p : FrameTotal g // True}

private theorem orthogonalFramePath_continuous
    (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (c : Icc l h → P)
    (hc : ∀ t, (c t).val.1 = γ t)
    (hcol : ∀ j : Fin r, Continuous (fun t : Icc l h =>
      (⟨γ t, evalOver γ c hc t (Pi.single j 1)⟩ : TotalSpace (Euclidean r) E))) :
    letI := F.topology
    Continuous c := by
  letI := F.topology
  have hproj (t : Icc l h) : F.bundle.proj (c t) = γ t :=
    (F.projection (c t)).trans (hc t)
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨b, hb, hbt⟩ := F.bundle.covers (γ t)
  have hOpen : IsOpen (γ.toFun ⁻¹' b.baseSet) := b.isOpen_baseSet.preimage γ.continuous
  have ht : t ∈ γ.toFun ⁻¹' b.baseSet := hbt
  apply ContinuousWithinAt.continuousAt _ (hOpen.mem_nhds ht)
  refine (continuousOn_iff_continuous_domRestrict.mpr ?_) t ht
  obtain ⟨e, he⟩ := F.local_frames b hb
  let V := γ.toFun ⁻¹' b.baseSet
  let p (q : V) : F.bundle.proj ⁻¹' b.baseSet := ⟨c q.val, by
    change F.bundle.proj (c q.val) ∈ b.baseSet
    rw [hproj]
    exact q.property⟩
  let v (q : V) := (b.trivialization (p q)).2
  have hv : Continuous v := by
    apply continuous_uliftUp.comp
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    let col (q : V) := (⟨γ q.val, evalOver γ c hc q.val (Pi.single j 1)⟩ :
      TotalSpace (Euclidean r) E)
    have hcont : Continuous col := (hcol j).comp continuous_subtype_val
    have hana : Continuous (fun q : V => SmoothManifolds.FrameData.frameAnalysis e (col q)) := by
      apply continuous_iff_continuousAt.mpr
      intro q
      exact ((SmoothManifolds.Frames.frameAnalysis_smooth B b.baseSet b.isOpen_baseSet e
        (col q) q.property).1).comp hcont.continuousAt
    have hcoord := (continuous_apply i).comp (continuous_snd.comp hana)
    apply hcoord.congr
    intro q
    change (SmoothManifolds.FrameData.frameAnalysis e (col q)).2 i = ((v q).down : Mat r) i j
    rw [SmoothManifolds.Frames.frameAnalysis_of_mem B b.baseSet b.isOpen_baseSet e (col q) q.property]
    rw [← FrameConnectionForm.frameCoordinates_eq_chartMatrix F b e he (p q)]
    have hval : HEq (frameColumn F (c q.val) j) (evalOver γ c hc q.val (Pi.single j 1)) := by
      change HEq (cast (congrArg E (F.projection (c q.val)).symm)
          ((c q.val).val.2.val (Pi.single j 1)))
        (fiberCastValue (hc q.val) ((c q.val).val.2.val (Pi.single j 1)))
      rw [fiberCastValue_eq_cast (hc q.val)]
      exact (cast_heq _ _).trans (cast_heq _ _).symm
    have aux (x y : M) (h : x = y) (hx : x ∈ b.baseSet) (hy : y ∈ b.baseSet)
        (z : E x) (w : E y) (hw : HEq z w) :
        (e.basis ⟨x, hx⟩).equivFun z i = (e.basis ⟨y, hy⟩).equivFun w i := by
      cases h
      exact congrArg (fun x => (e.basis ⟨_, hx⟩).equivFun x i) (eq_of_heq hw)
    exact (aux _ _ (hproj q.val) (p q).property q.property _ _ hval).symm
  let x (q : V) : b.baseSet := ⟨γ q.val, q.property⟩
  have hx : Continuous x := (γ.continuous.comp continuous_subtype_val).subtype_mk _
  have hs : Continuous (fun q : V => (b.trivialization.symm (x q, v q)).val) :=
    continuous_subtype_val.comp (b.trivialization.symm.continuous.comp (hx.prodMk hv))
  apply hs.congr
  intro q
  have hfst : (b.trivialization (p q)).1 = x q :=
    Subtype.ext ((b.over_base (p q)).trans (hproj q.val))
  change _ = c q.val
  rw [← hfst]
  exact congrArg Subtype.val (b.trivialization.symm_apply_apply (p q))

end MetricFramePaths

section Transport

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}

open private constant_trace_transport from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

theorem constantFrameLift (C : Connection B) : ConstantFrameLift C := by
  intro l h γ s hp e t x
  let η := Specs.Geo0702.Core.TransportData.representative γ
  have heq : EqOn (fun _ => γ s) η (Icc l h) := by
    intro y hy
    exact ((representative_apply γ ⟨y, hy⟩).trans (hp ⟨y, hy⟩)).symm
  have ht := constant_trace_transport C (η := η) subset_rfl (γ s) heq s t (e x)
  change fiberCastValue (hp t) (fiberCastValue (representative_apply γ t)
    (transport C η s t (fiberCastValue (representative_apply γ s).symm (e x)))) = e x
  have hs : (representative_apply γ s).symm = heq s.property := Subsingleton.elim _ _
  rw [hs]
  change fiberCastValue (hp t) (fiberCastValue (representative_apply γ t)
    (transport C η s t (fiberCastValue (heq s.property) (e x)))) = e x
  change transport C η s t (fiberCastValue (heq s.property) (e x)) =
    fiberCastValue (heq t.property) (e x) at ht
  rw [ht, fiberCastValue_trans, fiberCastValue_trans]
  rfl

private theorem smoothExtension_pi_comp
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {k : ℕ} (f : Y → Z) (D : Set X) (x : X) (P : Fin k → X →L[ℝ] Y)
    (h : ∀ i, HasSmoothExtensionAt f (P i '' D) (P i x)) :
    HasSmoothExtensionAt (fun y i => f (P i y)) D x := by
  choose U hu hx F hF heq using h
  let W := ⋂ i, P i ⁻¹' U i
  have hW : IsOpen W := isOpen_iInter_of_finite (fun i => (hu i).preimage (P i).continuous)
  have hxW : x ∈ W := mem_iInter.mpr hx
  refine ⟨W, hW, hxW, fun y i => F i (P i y), contDiffOn_pi.mpr ?_, ?_⟩
  · intro i
    exact (hF i).comp (P i).contDiff.contDiffOn
      (fun y hy => mem_iInter.mp hy i)
  · have hPi (i : Fin k) : Tendsto (P i) (𝓝[D] x) (𝓝[P i '' D] (P i x)) :=
      (P i).continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
        (fun y hy => mem_image_of_mem (P i) hy)
    exact (Filter.eventually_all.mpr (fun i => (heq i).comp_tendsto (hPi i))).mono
      (fun _ ht => funext ht)

theorem smoothFrameLifts (C : Connection B) : SmoothFrameLifts.{u,v,z} C := by
  intro X _ _ _ l h γ U hU hγ m node hmono hl hh hpiece s i j k p hp t ht hj hk D
  let P (b : Fin r) : ((X × ℝ) × (Fin r → Euclidean r)) →L[ℝ] (X × ℝ) × Euclidean r :=
    (ContinuousLinearMap.fst ℝ (X × ℝ) (Fin r → Euclidean r)).prod
      ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ (X × ℝ) (Fin r → Euclidean r)))
  let W := (U ×ˢ Icc (node i.castSucc) (node i.succ)) ×ˢ (univ : Set (Fin r → Euclidean r))
  let f (q : (X × ℝ) × Euclidean r) :=
    let path := γ q.1.1
    let τ := projIcc l h path.ordered q.1.2
    ((B.trivialization k) ⟨path τ, transportAtValue C path s τ
      ((B.trivialization j).symm (path s) q.2)⟩).2
  change HasSmoothExtensionAt (fun q b => f (P b q)) W ((p, (t : ℝ)), D)
  apply smoothExtension_pi_comp
  intro b
  have hsub : P b '' W ⊆ (U ×ˢ Icc (node i.castSucc) (node i.succ)) ×ˢ univ := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hq.1, mem_univ _⟩
  obtain ⟨V, hV, hPt, F, hF, heq⟩ :=
    parallelTransportAt_smooth C γ U hU hγ node hmono hl hh hpiece s i j k p hp t ht hj hk (D b)
  exact ⟨V, hV, hPt, F, hF, heq.filter_mono (nhdsWithin_mono _ hsub)⟩

open Specs.Geo0702.Core.Transport (SmoothFamilyPiece)
open SmoothManifolds.PathIntegration (sub_mapsTo_side add_tendsto_interval smoothOnInterval_const)

private theorem chartExtensionWithin
    {m : ℕ} {kind : ModelKind} {N : Type u} [TopologicalSpace N]
    (T : SmoothManifold m kind N) {f : ℝ → N} {l h t : ℝ}
    (hf : SmoothOnInterval T f l h) (ht : t ∈ Icc l h)
    (e : ModelChart m kind N) (he : e ∈ T.smoothStructure.val) (hp : f t ∈ e.source) :
    HasSmoothExtensionAt (fun x => (e (f x)).val) (Icc l h) t := by
  rcases lt_or_eq_of_le hf.1 with hlt | rfl
  · obtain ⟨U, hU, h0, v, hv, heq⟩ := (hf.2.2 t ht hlt).2.2 e he hp
    let F : ℝ → ℝ := fun x => x - t
    have hF : ContDiff ℝ ∞ F := contDiff_id.sub contDiff_const
    have hlim : Tendsto F (𝓝[Icc l h] t) (𝓝[curveParameterSet (sideAt l h t)] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa [F] using hF.continuous.continuousWithinAt.tendsto (s := Icc l h) (x := t)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_mapsTo_side ht hx
    refine ⟨F ⁻¹' U, hU.preimage hF.continuous, by simpa [F] using h0, v ∘ F,
      hv.comp hF.contDiffOn (fun _ hz => hz), ?_⟩
    simpa [F, Function.comp_def] using (heq.comp_tendsto hlim).symm
  · refine ⟨univ, isOpen_univ, mem_univ t, fun _ => (e (f t)).val, contDiffOn_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Icc_self] at ht hx
    exact congrArg (fun z => (e (f z)).val) (ht.trans hx.symm)

private theorem smoothExtension_comp
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Y → Z} {g : X → Y} {K : Set X} {J : Set Y} {x : X}
    (hf : HasSmoothExtensionAt f J (g x)) (hg : ContDiff ℝ ∞ g)
    (ht : Tendsto g (𝓝[K] x) (𝓝[J] (g x))) :
    HasSmoothExtensionAt (f ∘ g) K x := by
  obtain ⟨W, hW, hx, F, hF, heq⟩ := hf
  exact ⟨g ⁻¹' W, hW.preimage hg.continuous, hx, F ∘ g,
    hF.comp hg.contDiffOn (fun _ hz => hz), heq.comp_tendsto ht⟩

private theorem constantFamilyPiece
    {l h p q : ℝ} (γ : PiecewiseSmoothPath S l h)
    (hγ : SmoothOnInterval S (IccExtend γ.ordered γ.toFun) p q) :
    SmoothFamilyPiece (fun _ : ℝ => γ) univ p q := by
  intro x _ t ht e he hp
  exact smoothExtension_comp (g := Prod.snd) (K := (univ : Set ℝ) ×ˢ Icc p q) (x := (x, t))
    (chartExtensionWithin S hγ ht e he hp) contDiff_snd
    (continuous_snd.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hz => hz.2))

/-- Bundle coordinates of one transported vector extend smoothly at each
point of each prescribed closed piece. -/
theorem transportedVector_piece_coordinates (C : Connection B)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (d : Subdivision l h)
    (hd : ∀ i < d.count, SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
      (d.point i) (d.point (i + 1)))
    (s : Icc l h) (x : E (γ s)) (i : Fin d.count)
    (t : Icc l h) (ht : (t : ℝ) ∈ Icc (d.point i.val) (d.point (i.val + 1)))
    (k : ι) (hkt : γ t ∈ B.baseSet k) :
    HasSmoothExtensionAt (fun v : ℝ =>
      let q := projIcc l h γ.ordered v
      ((B.trivialization k) ⟨γ q, transportAtValue C γ s q x⟩).2)
      (Icc (d.point i.val) (d.point (i.val + 1))) (t : ℝ) := by
  let node (j : Fin (d.count + 2)) := d.point (min j.val d.count)
  have hmono : Monotone node := fun p q hpq =>
    SmoothManifolds.PathIntegration.Subdivision.point_le_point d (min_le_right ..) (min_le_right ..) (min_le_min_right _ hpq)
  have hfirst : node 0 = l := by simp [node, d.first]
  have hlast : node (Fin.last (d.count + 1)) = h := by
    simpa [node, min_eq_right (Nat.le_succ _)] using d.last
  have hpiece (j : Fin (d.count + 1)) :
      SmoothFamilyPiece (fun _ : ℝ => γ) univ (node j.castSucc) (node j.succ) := by
    apply constantFamilyPiece
    by_cases hj : j.val < d.count
    · simpa [node, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)] using hd j.val hj
    · have hJ : j.val = d.count := by have := j.isLt; omega
      have hnode : node j.castSucc = h := by simp [node, hJ, d.last]
      have hnode' : node j.succ = h := by simp [node, hJ, d.last]
      rw [hnode, hnode']
      apply SmoothManifolds.PathIntegration.smoothOnInterval_congr S _ _
        (smoothOnInterval_const S (IccExtend γ.ordered γ.toFun h) le_rfl)
      intro y hy
      rw [Icc_self] at hy
      rw [show y = h from hy]
  obtain ⟨j, hj⟩ := B.covers (γ s)
  let v := B.fiberCoordinates j (γ s) hj x
  have hv : (B.trivialization j).symm (γ s) v = x := by
    rw [← B.fiberCoordinates_symm_apply j (γ s) hj v]
    exact LinearEquiv.symm_apply_apply _ _
  have hti : (t : ℝ) ∈ Icc (node i.castSucc.castSucc) (node i.castSucc.succ) := by
    simpa [node, min_eq_left i.isLt.le, min_eq_left (Nat.succ_le_of_lt i.isLt)] using ht
  have hsmooth := parallelTransportAt_smooth C (fun _ : ℝ => γ) univ isOpen_univ
    (γ.continuous.comp continuous_snd).continuousOn node hmono hfirst hlast hpiece
    s i.castSucc j k 0 (mem_univ 0) t hti hj hkt v
  let embed : ℝ → (ℝ × ℝ) × Euclidean r := fun q => ((0, q), v)
  have hembed : ContDiff ℝ ∞ embed :=
    (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hlim : Tendsto embed (𝓝[Icc (d.point i.val) (d.point (i.val + 1))] (t : ℝ))
      (𝓝[(univ ×ˢ Icc (node i.castSucc.castSucc) (node i.castSucc.succ)) ×ˢ univ] (embed t)) := by
    apply hembed.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    intro q hq
    refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
    simpa [node, min_eq_left i.isLt.le, min_eq_left (Nat.succ_le_of_lt i.isLt)] using hq
  simpa only [embed, Function.comp_def, hv] using smoothExtension_comp (g := embed) hsmooth hembed hlim


private theorem smoothExtension_congr
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {K : Set X} {x : X}
    (hf : HasSmoothExtensionAt f K x) (he : f =ᶠ[𝓝[K] x] g) :
    HasSmoothExtensionAt g K x := by
  obtain ⟨U, hU, hx, F, hF, hagree⟩ := hf
  exact ⟨U, hU, hx, F, hF, hagree.trans he⟩

private theorem smoothExtension_prod {m k : ℕ}
    {f : ℝ → Euclidean m} {g : ℝ → Euclidean k} {J : Set ℝ} {t : ℝ}
    (hf : HasSmoothExtensionAt f J t) (hg : HasSmoothExtensionAt g J t) :
    HasSmoothExtensionAt (fun s => (f s, g s)) J t := by
  obtain ⟨U, hU, htU, F, hF, hEqF⟩ := hf
  obtain ⟨V, hV, htV, G, hG, hEqG⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, ⟨htU, htV⟩, fun s => (F s, G s),
    (hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right),
    hEqF.prodMk hEqG⟩

private theorem smoothExtension_postcomp
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ → Y} {g : Y → Z} {J : Set ℝ} {t : ℝ} {V : Set Y}
    (ht : t ∈ J) (hf : HasSmoothExtensionAt f J t)
    (hV : IsOpen V) (htV : f t ∈ V) (hg : ContDiffOn ℝ ∞ g V) :
    HasSmoothExtensionAt (g ∘ f) J t := by
  obtain ⟨U, hU, htU, F, hF, heq⟩ := hf
  exact ⟨U ∩ F ⁻¹' V, hF.continuousOn.isOpen_inter_preimage hU hV,
    ⟨htU, by change F t ∈ V; rwa [heq.eq_of_nhdsWithin ht]⟩, g ∘ F,
    hg.comp (hF.mono inter_subset_left) (fun _ hz => hz.2), heq.fun_comp g⟩

private theorem smoothExtension_postcomp_global
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ → Y} {g : Y → Z} {J : Set ℝ} {t : ℝ}
    (ht : t ∈ J) (hf : HasSmoothExtensionAt f J t) (hg : ContDiff ℝ ∞ g) :
    HasSmoothExtensionAt (g ∘ f) J t :=
  smoothExtension_postcomp ht hf isOpen_univ (mem_univ _) hg.contDiffOn

/-- Transport a smooth coordinate extension through a smooth map on its
actual germ, with no requirement that the Euclidean extension stay in a chart model. -/
private theorem smoothExtension_chart_map
    {m k : ℕ} {a₁ a₂ : ModelKind} {N : Type u} {Q : Type v}
    [TopologicalSpace N] [TopologicalSpace Q]
    {T : SmoothManifold m a₁ N} {U : SmoothManifold k a₂ Q}
    {f : ℝ → N} {g : N → Q} {J : Set ℝ} {t : ℝ}
    {e : ModelChart m a₁ N} {d : ModelChart k a₂ Q}
    (ht : t ∈ J) (hfc : ContinuousWithinAt f J t)
    (he : e ∈ T.smoothStructure.val) (hep : f t ∈ e.source)
    (hd : d ∈ U.smoothStructure.val) (hdp : g (f t) ∈ d.source)
    (hf : HasSmoothExtensionAt (fun s => (e (f s)).val) J t)
    (hg : IsSmoothMap T U g) :
    HasSmoothExtensionAt (fun s => (d (g (f s))).val) J t := by
  obtain ⟨V, hV, hpV, G, hG, heG⟩ := (hg (f t)).2 e he d hd hep hdp
  exact smoothExtension_congr (smoothExtension_postcomp ht hf hV hpV hG)
    (heG.comp_tendsto hfc)

open SmoothManifolds.ProductData (productChart productAtlas)
open SmoothManifolds.FrameData (frameAnalysis trivialAtlas)
open SmoothManifolds.BundleData (bundleChart)
open SmoothManifolds (productChart_source productChart_val)

private theorem transportedVector_frame_coordinates (C : Connection B)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (d : Subdivision l h)
    (hd : ∀ i < d.count, SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
      (d.point i) (d.point (i + 1)))
    (s : Icc l h) (x : E (γ s)) (i : Fin d.count)
    (t : Icc l h) (ht : (t : ℝ) ∈ Icc (d.point i.val) (d.point (i.val + 1)))
    {W : Set M} {hW : IsOpen W} (b : LocalFrame B W hW) (htW : γ t ∈ W) :
    HasSmoothExtensionAt (fun v : ℝ =>
      let q := projIcc l h γ.ordered v
      (frameAnalysis b ⟨γ q, transportAtValue C γ s q x⟩).2)
      (Icc (d.point i.val) (d.point (i.val + 1))) (t : ℝ) := by
  let base := IccExtend γ.ordered γ.toFun
  let J := Icc (d.point i.val) (d.point (i.val + 1))
  let f (v : ℝ) : TotalSpace (Euclidean r) E :=
    let q := projIcc l h γ.ordered v
    ⟨γ q, transportAtValue C γ s q x⟩
  have hf : Continuous f := (transportedVector_continuous C γ s x).comp continuous_projIcc
  have htbase : base t = γ t := IccExtend_val γ.ordered γ.toFun t
  have htW' : (f t).proj ∈ W := by change base t ∈ W; rwa [htbase]
  obtain ⟨e, he, hte⟩ := S.smoothStructure.property.1.1 (f t).proj
  obtain ⟨k, htk⟩ := B.covers (γ t)
  have htk' : (f t).proj ∈ (B.trivialization k).baseSet := by
    rw [B.trivialization_baseSet]
    change base t ∈ B.baseSet k
    rwa [htbase]
  let eB := bundleChart B.coordinates (B.trivialization k) e
  have heB : eB ∈ B.totalManifold.smoothStructure.val := B.chart_mem k e he
  have htB : f t ∈ eB.source :=
    (SmoothManifolds.BundleData.mem_bundleChart_source _ _ _ _).mpr
      ⟨htk', hte⟩
  have hbase := chartExtensionWithin S (hd i.val i.isLt) ht e he hte
  have hv := transportedVector_piece_coordinates C γ d hd s x i t ht k htk
  have hjoin := smoothExtension_postcomp_global ht (smoothExtension_prod hbase hv) B.coordinates.linearEquiv.contDiff
  have hchart : HasSmoothExtensionAt (fun v => (eB (f v)).val) J t := by
    apply smoothExtension_congr hjoin
    have hmem := (hf.continuousAt (x := (t : ℝ))).preimage_mem_nhds
      ((B.trivialization k).open_baseSet.preimage (continuous_iff_continuousAt.mpr (fun z => (B.projection_smooth z).1))
        |>.mem_nhds htk' )
    filter_upwards [nhdsWithin_le_nhds hmem] with q hq
    exact (SmoothManifolds.BundleData.bundleChart_val B.coordinates (B.trivialization k) e (f q) hq).symm
  let eT := productChart B.coordinates e (SmoothManifolds.BundleData.fiberChart r)
  have heT : eT ∈ trivialAtlas B :=
    ⟨e, he, _, mem_singleton _, rfl⟩
  have htT : frameAnalysis b (f t) ∈ eT.source := by
    rw [show eT.source = e.source ×ˢ (SmoothManifolds.BundleData.fiberChart r).source from
      productChart_source ..]
    exact ⟨hte, mem_univ _⟩
  obtain ⟨U, hU, htU, G, hG, hEq⟩ :=
    (SmoothManifolds.Frames.frameAnalysis_smooth B W hW b (f t) htW').2 eB heB eT heT htB htT
  have hcoord := smoothExtension_congr
    (smoothExtension_postcomp ht hchart hU htU hG)
    (hEq.comp_tendsto hf.continuousAt.continuousWithinAt)
  apply smoothExtension_congr
    (smoothExtension_postcomp_global ht hcoord B.coordinates.linearEquiv.symm.contDiff.snd)
  exact Eventually.of_forall (fun q => by
    change (B.coordinates.linearEquiv.symm ((eT (frameAnalysis b (f q))).val)).2 = _
    rw [productChart_val, ContinuousLinearEquiv.symm_apply_apply]
    rfl)

end Transport

section OrthogonalLift

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}

open Specs.Geo0702.Core.OrthogonalGroup (O CayleyGroupAtlas uncayley)
open scoped Matrix.Norms.Elementwise

private theorem smoothExtension_pi
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
    {f : ℝ → Fin k → Z} {J : Set ℝ} {t : ℝ}
    (hf : ∀ i, HasSmoothExtensionAt (fun s => f s i) J t) :
    HasSmoothExtensionAt f J t := by
  choose U hU htU F hF hEq using hf
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, mem_iInter.mpr htU, fun s i => F i s,
    contDiffOn_pi.mpr (fun i => (hF i).mono (iInter_subset U i)), ?_⟩
  exact (Filter.eventually_all.mpr hEq).mono fun _ hs => funext hs

open private smooth_matrix_mul smooth_uncayley from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup
open private cayleyAtlas_compatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

private theorem orthogonal_chart_extension
    (Oatlas : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ))
    {v : ℝ → O r} {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (hc : ContinuousWithinAt v J t)
    (hf : HasSmoothExtensionAt (fun s => (v s : Mat r)) J t) :
    HasSmoothExtensionAt (fun s => (Oatlas.chart (v t) (v s)).val) J t := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend Oatlas.skewCoordinates.symm.toLinearMap
  let tr (q : Mat r) := (v t : Mat r)ᵀ * q
  let D : Set (Mat r) := {q | (tr q + 1).det ≠ 0}
  have hD : IsOpen D := isOpen_ne.preimage
    (((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det)
  have htD : (v t : Mat r) ∈ D := by
    have hh := Oatlas.center (v t)
    rw [Oatlas.source_eq] at hh
    exact hh
  have hsm : ContDiffOn ℝ ∞ (fun q => L (uncayley (tr q))) D := by
    intro q hq
    have hv : ContDiffAt ℝ ∞ tr q := smooth_matrix_mul contDiffAt_const contDiffAt_id
    exact ((smooth_uncayley hv hq).continuousLinearMap_comp L.toContinuousLinearMap).contDiffWithinAt
  apply smoothExtension_congr (smoothExtension_postcomp ht hf hD htD hsm)
  filter_upwards [hc ((Oatlas.chart (v t)).open_source.mem_nhds (Oatlas.center (v t)))]
    with q hq
  change L (uncayley (tr (v q))) = _
  rw [← Oatlas.coord (v t) (v q) hq]
  exact (LinearMap.congr_fun hL (Oatlas.skewCoordinates (Oatlas.chart (v t) (v q)).val)).trans
    (Oatlas.skewCoordinates.symm_apply_apply _)


open private openChart_mem smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private product_chart_mem from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
open SmoothManifolds (exists_openSubset_smoothManifold)
open SmoothManifolds.PathIntegration (Subdivision.start_lt_end add_tendsto_interval)
open SmoothManifolds.ProductData (productChart)
open SmoothManifolds.FrameData (frameAnalysis)
open SmoothManifolds (productChart_source productChart_val)

variable {g : SmoothFiberMetric B}
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))} {H : LieGroupStructure L}

local notation "P" => {p : FrameTotal g // True}

private theorem transportedMetricPath_smooth
    (Oatlas : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ))
    (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H)
    (hu : IsSmoothMap Oatlas.manifold L ULift.up) (C : Connection B)
    {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (d : Subdivision l h)
    (hd : ∀ i < d.count, SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
      (d.point i) (d.point (i + 1)))
    (s : Icc l h) (c : Icc l h → P) (hc : ∀ t, (c t).val.1 = γ t)
    (hval : ∀ t x, evalOver γ c hc t x = transportAtValue C γ s t (evalOver γ c hc s x)) :
    letI := F.topology
    Continuous c ∧ ∀ i < d.count, SmoothOnInterval F.bundle.totalManifold
      (IccExtend γ.ordered c) (d.point i) (d.point (i + 1)) := by
  classical
  letI := F.topology
  let T := F.bundle.totalManifold
  have hcol (j : Fin r) : Continuous (fun t : Icc l h =>
      (⟨γ t, evalOver γ c hc t (Pi.single j 1)⟩ : TotalSpace (Euclidean r) E)) := by
    apply (transportedVector_continuous C γ s (evalOver γ c hc s (Pi.single j 1))).congr
    intro t
    exact congrArg (fun y => (⟨γ t, y⟩ : TotalSpace (Euclidean r) E)) (hval t _).symm
  have hcont := orthogonalFramePath_continuous F γ c hc hcol
  let f := IccExtend γ.ordered c
  let base := IccExtend γ.ordered γ.toFun
  have hf : Continuous f := hcont.comp continuous_projIcc
  have hproj (x : ℝ) : F.bundle.proj (f x) = base x :=
    (F.projection (f x)).trans (hc (projIcc l h γ.ordered x))
  refine ⟨hcont, fun i hi => ⟨(Subdivision.start_lt_end d hi).le, hf.continuousOn, ?_⟩⟩
  intro t ht hlt
  let J := Icc (d.point i) (d.point (i + 1))
  let t' : Icc l h := ⟨t, subdivision_piece_subset d ⟨i, hi⟩ ht⟩
  let side := sideAt (d.point i) (d.point (i + 1)) t
  have hshift := add_tendsto_interval hlt ht
  refine ⟨by simp, hf.continuousAt.comp_continuousWithinAt_of_eq
    (continuous_const.add continuous_id).continuousAt.continuousWithinAt (add_zero t), ?_⟩
  intro a ha hat
  obtain ⟨b, hb, hbt⟩ := F.bundle.covers (F.bundle.proj (f t))
  obtain ⟨e, he⟩ := F.local_frames b hb
  let W := F.bundle.proj ⁻¹' b.baseSet
  have hW : IsOpen W := b.isOpen_baseSet.preimage F.bundle.continuous_proj
  let pt : W := ⟨f t, hbt⟩
  let p (v : ℝ) : W := if hv : f v ∈ W then ⟨f v, hv⟩ else pt
  have hpt : p t = pt := dite_eq_left hbt
  have hpEq : (fun v => (p v).val) =ᶠ[𝓝[J] t] f := by
    filter_upwards [hf.continuousAt.continuousWithinAt (hW.mem_nhds hbt)] with v hv
    exact congrArg Subtype.val (dite_eq_left hv)
  have hp : ContinuousWithinAt p J t := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun v => (p v).val) (𝓝[J] t) (𝓝 (p t).val)
    rw [hpt]
    exact hf.continuousAt.continuousWithinAt.tendsto.congr' hpEq.symm
  let z := b.trivialization ∘ p
  have hz : ContinuousWithinAt z J t :=
    b.trivialization.continuous.continuousAt.comp_continuousWithinAt hp
  have hxEq : (fun v => (z v).1.val) =ᶠ[𝓝[J] t] base := by
    filter_upwards [hpEq] with v hv
    exact (b.over_base (p v)).trans ((congrArg F.bundle.proj hv).trans (hproj v))
  have hx0 := hxEq.eq_of_nhdsWithin ht
  have hbackEq : (fun v => (b.trivialization.symm (z v)).val) =ᶠ[𝓝[J] t] f := by
    simpa only [z, Function.comp_apply, b.trivialization.symm_apply_apply] using hpEq
  have hbackt := hbackEq.eq_of_nhdsWithin ht
  let U := openManifold S b.baseSet b.isOpen_baseSet
  obtain ⟨Z, _, hZ⟩ := F.bundle.smooth_charts b hb
  have hBack : IsSmoothMap Z.manifold T (fun q => (b.trivialization.symm q).val) :=
    smooth_comp hZ ((exists_openSubset_smoothManifold T W hW).choose_spec.2.2)
  obtain ⟨u, huS, hut⟩ := S.smoothStructure.property.1.1 (base t)
  let u' := u.subtypeRestr (s := ⟨b.baseSet, b.isOpen_baseSet⟩) ⟨(z t).1⟩
  have hu' : u' ∈ U.smoothStructure.val := openChart_mem b.isOpen_baseSet (z t).1 u huS
  have hu't : (z t).1 ∈ u'.source := by
    simpa only [u', OpenPartialHomeomorph.subtypeRestr_source, mem_preimage, hx0] using hut
  have hu_ext : HasSmoothExtensionAt (fun v => (u' (z v).1).val) J t :=
    smoothExtension_congr (chartExtensionWithin S (hd i hi) ht u huS hut)
      ((hxEq.fun_comp (fun x => (u x).val)).symm)
  let v (q : ℝ) := (z q).2.down
  have hv : ContinuousWithinAt v J t :=
    continuous_uliftDown.continuousAt.comp_continuousWithinAt hz.snd
  have hvExt : HasSmoothExtensionAt (fun q => (v q : Mat r)) J t := by
    apply smoothExtension_pi
    intro row
    apply smoothExtension_pi
    intro j
    let x := evalOver γ c hc s (Pi.single j 1)
    have hbt' : γ t' ∈ b.baseSet := by
      rw [← IccExtend_val γ.ordered γ.toFun t']
      change base t ∈ b.baseSet
      rwa [← hproj]
    have hsExt := transportedVector_frame_coordinates C γ d hd s x ⟨i, hi⟩ t' ht e hbt'
    apply smoothExtension_congr (smoothExtension_postcomp_global ht hsExt
      (ContinuousLinearMap.proj row).contDiff)
    filter_upwards [hpEq, hxEq] with q hq hqbase
    let τ := projIcc l h γ.ordered q
    let y : TotalSpace (Euclidean r) E := ⟨γ τ, transportAtValue C γ s τ x⟩
    have hy : y.proj ∈ b.baseSet := by
      change base q ∈ b.baseSet
      rw [← hqbase]
      exact (z q).1.property
    change (frameAnalysis e y).2 row = ((b.trivialization (p q)).2.down : Mat r) row j
    rw [SmoothManifolds.Frames.frameAnalysis_of_mem B _ _ e y hy]
    rw [← FrameConnectionForm.frameCoordinates_eq_chartMatrix F b e he (p q)]
    have hh : HEq (frameColumn F (p q).val j) y.snd := by
      rw [hq]
      change HEq (frameColumn F (c τ) j) (transportAtValue C γ s τ x)
      rw [← hval τ (Pi.single j 1)]
      change HEq (cast (congrArg E (F.projection (c τ)).symm) ((c τ).val.2.val (Pi.single j 1)))
        (fiberCastValue (hc τ) ((c τ).val.2.val (Pi.single j 1)))
      rw [fiberCastValue_eq_cast (hc τ)]
      exact (cast_heq _ _).trans (cast_heq _ _).symm
    have hbaseEq : F.bundle.proj (p q).val = y.proj :=
      (b.over_base (p q)).symm.trans hqbase
    have aux (x y : M) (hxy : x = y) (hx : x ∈ b.baseSet) (hy : y ∈ b.baseSet)
        (z : E x) (w : E y) (hw : HEq z w) :
        (e.basis ⟨x, hx⟩).equivFun z row = (e.basis ⟨y, hy⟩).equivFun w row := by
      cases hxy
      exact congrArg (fun x => (e.basis ⟨_, hx⟩).equivFun x row) (eq_of_heq hw)
    exact (aux _ _ hbaseEq (p q).property hy _ _ hh).symm
  obtain ⟨w, hw, hwt⟩ := L.smoothStructure.property.1.1 (z t).2
  let o := Oatlas.chart (v t)
  have ho : o ∈ Oatlas.manifold.smoothStructure.val := by
    rw [Oatlas.maximal_eq]
    exact SmoothManifolds.subset_maximalExtension
      (cayleyAtlas_compatible Oatlas) (mem_range_self _)
  have hwExt : HasSmoothExtensionAt (fun q => (w (z q).2).val) J t :=
    smoothExtension_chart_map (f := v) (g := ULift.up) ht hv ho (Oatlas.center _) hw hwt
      (orthogonal_chart_extension Oatlas ht hv hvExt) hu
  let eZ := productChart Z.coordinates u' w
  have heZ := product_chart_mem U L Z.coordinates Z.manifold Z.atlas_eq u' w hu' hw
  have heZt : z t ∈ eZ.source := by
    rw [show eZ.source = u'.source ×ˢ w.source from productChart_source ..]
    exact ⟨hu't, hwt⟩
  have hzExt : HasSmoothExtensionAt (fun q => (eZ (z q)).val) J t :=
    smoothExtension_congr
      (smoothExtension_postcomp_global ht (smoothExtension_prod hu_ext hwExt)
        Z.coordinates.linearEquiv.contDiff) (Eventually.of_forall fun q => (productChart_val ..).symm)
  have hExt0 : HasSmoothExtensionAt (fun q => (a ((b.trivialization.symm (z q)).val)).val) J t :=
    smoothExtension_chart_map (f := z) (g := fun q => (b.trivialization.symm q).val)
      ht hz heZ heZt ha (hbackt.symm ▸ hat) hzExt hBack
  have hExt : HasSmoothExtensionAt (fun q => (a (f q)).val) J t :=
    smoothExtension_congr hExt0 (hbackEq.fun_comp fun q => (a q).val)
  have hadd : ContDiff ℝ ∞ (fun v : ℝ => t + v) := contDiff_const.add contDiff_id
  obtain ⟨V, hV, h0, G, hG, heq⟩ :=
    smoothExtension_comp (g := fun v => t + v) (x := 0) (K := curveParameterSet side)
      (by simpa only [add_zero] using hExt) hadd (by simpa only [add_zero] using hshift)
  exact ⟨V, hV, h0, G, hG, heq.symm⟩

theorem horizontalPathLift (g : SmoothFiberMetric B) (C : Connection B) :
    HorizontalPathLift g C := by
  intro Oatlas L H F conn hd hu hC l h γ d hs s e
  obtain ⟨frames, hframe, _⟩ := exists_transportMetricFrame g C hC γ s e
  let c (t : Icc l h) : {p : FrameTotal g // True} := ⟨⟨γ t, frames t⟩, trivial⟩
  have hc (t : Icc l h) : (c t).val.1 = γ t := rfl
  have hval (t : Icc l h) (x : Euclidean r) :
      evalOver γ c hc t x = transportAtValue C γ s t (e.val x) := hframe t x
  have hstart (x : Euclidean r) : evalOver γ c hc s x = e.val x :=
    (hval s x).trans (parallelTransportAt_self C γ s (e.val x))
  have heq (t : Icc l h) (x : Euclidean r) :
      evalOver γ c hc t x = transportAtValue C γ s t (evalOver γ c hc s x) := by
    rw [hstart, hval]
  obtain ⟨hcont, hsmooth⟩ := transportedMetricPath_smooth Oatlas F hu C γ d hs s c hc heq
  refine ⟨c, horizontalOn_of_transport F conn γ d hs c hc s heq hcont hsmooth, hc, hval, ?_⟩
  intro c' hh hc' he'
  exact horizontalFrame_unique F (FrameConnectionForm.cayleyLiftedMatrix_smoothAt Oatlas hd)
    conn γ d c c' hc hc' hh s heq (fun x => (he' x).trans (hstart x).symm)

open private exists_frameConnection from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Horizontal

/-- The canonical frame bundle of a metric connection supplies the two
smooth identifications with the orthogonal group used by the lift theorem. -/
theorem exists_orthogonalFrameConnection (g : SmoothFiberMetric B) (C : Connection B)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form) :
    ∃ (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))) (H : LieGroupStructure L)
      (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H),
      IsSmoothMap L (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold ULift.down ∧
      IsSmoothMap (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold L ULift.up ∧
      Nonempty (FrameConnection F C) := by
  let atlas := Geo0702.OrthogonalGroup.orthogonalAtlas r
  obtain ⟨L, H, F, hd, hu, _, _⟩ := Geo0702.Core.Frames.smoothFrameBundles g atlas
    (Geo0702.OrthogonalGroup.specialOrthogonalAtlas r)
  obtain ⟨J, hJ⟩ := FrameConnectionForm.orthogonalLiftedLieMatrix L hd hu
  obtain ⟨conn, _⟩ := exists_frameConnection F C hC
    (FrameConnectionForm.cayleyLiftedMatrix_smoothAt atlas hd) (fun _ _ => rfl) (fun _ => rfl) J hJ
  exact ⟨L, H, F, hd, hu, ⟨conn⟩⟩

end OrthogonalLift
end Geo0702.Holonomy.HorizontalPaths
