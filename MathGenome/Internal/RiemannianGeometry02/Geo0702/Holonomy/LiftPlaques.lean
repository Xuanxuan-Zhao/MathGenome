import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.UniversalCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FramePullback
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.BasedFibreRestriction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LiftedCoordinateFlows
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ParallelTransport
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.CoordinateCurves

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LiftedCoordinateFlows
set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Geo0702.Holonomy.LiftPlaques

open Set Filter Bundle
open scoped Topology
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.BundleMetricData SmoothManifolds.CoveringData
open P202.ConnectionData
open Specs.Geo0702.Core.Bundles (IsMetricCompatibleValue)
open Geo0701.Specs.UniversalDeck (projection distinguished)
open Specs.Geo0702.Holonomy.LiftPlaques

universe u v

noncomputable section

theorem closedLiftExists_conditional : ClosedLiftExists.{u} := by
  intro n M _ _ S p T hπ a b γ
  constructor
  · rintro ⟨δ, hδ⟩
    exact (UniversalCover.loopCloses S p γ
      ⟨δ.val.toFun, δ.val.continuous⟩ hδ δ.property.1).mp δ.property.2
  · intro hγ
    obtain ⟨L, ⟨hL, hstart⟩, _⟩ := UniversalCover.liftPath hπ γ.val
      (distinguished p).val ((distinguished p).property.trans γ.property.1.symm)
    have hfinish := (UniversalCover.loopCloses S p γ
      ⟨L.toFun, L.continuous⟩ hL hstart).mpr hγ
    exact ⟨⟨L, hstart, hfinish⟩, hL⟩

private theorem smoothOnBase_comp_germ
    {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {proj : N → M} (hπ : IsSmoothMap T S proj) {a : M → ℝ} {b : N → ℝ} {U : Set M}
    (ha : SmoothOnBase S a U) (hU : IsOpen U)
    (heq : EqOn b (a ∘ proj) (proj ⁻¹' U)) :
    SmoothOnBase T b (proj ⁻¹' U) := by
  intro p hp
  have hc := (hπ p).1
  have hba : b =ᶠ[𝓝 p] a ∘ proj := by
    filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds hp)] with q hq
    exact heq hq
  refine ⟨((ha (proj p) hp).1.comp hc).congr hba.symm, ?_⟩
  intro e he hpe
  obtain ⟨d, hd, hpd⟩ := S.smoothStructure.property.1.1 (proj p)
  obtain ⟨V, hV, hpV, A, hA, hAeq⟩ := (ha (proj p) hp).2 d hd hpd
  obtain ⟨W, hW, hpW, F, hF, hFeq⟩ := (hπ p).2 e he d hd hpe hpd
  have hpFV : F (e p).val ∈ V := hFeq.eq_of_nhds.symm ▸ hpV
  have hcont := hF.continuousOn
  refine ⟨W ∩ F ⁻¹' V, ?_, ⟨hpW, hpFV⟩, A ∘ F,
    hA.comp (hF.mono inter_subset_left) (fun _ hz => hz.2), ?_⟩
  · exact hcont.isOpen_inter_preimage hW hV
  · filter_upwards [hFeq, hc.eventually hAeq, hba] with q hFq hAq hbq
    exact ((congrArg A hFq).trans hAq).trans hbq.symm

/-- The bundle metric pulled back by the canonical fibre identity. -/
def pullbackFiberMetric
    {n m r : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) {proj : N → M} (hπ : IsSmoothMap T S proj)
    (P : PullbackBundle B T proj) :
    letI := P.space.topology
    SmoothFiberMetric P.space.bundle := by
  letI := P.space.topology
  refine ⟨fun q => g.form (proj q), fun q => g.symmetric (proj q),
    fun q => g.positive (proj q), ?_⟩
  intro i j k
  rw [P.baseSet i]
  have hU : IsOpen (B.baseSet i) :=
    (B.trivialization_baseSet i) ▸ (B.trivialization i).open_baseSet
  refine smoothOnBase_comp_germ hπ (g.smooth i j k) hU ?_
  intro q hq
  have hq' : q ∈ P.space.bundle.baseSet i := (P.baseSet i).symm ▸ hq
  have hsymm (z : Euclidean r) :
      (P.space.bundle.trivialization i).symm q z = (B.trivialization i).symm (proj q) z := by
    apply (B.fiberCoordinates i (proj q) hq).injective
    change ((B.trivialization i) ⟨proj q, (P.space.bundle.trivialization i).symm q z⟩).2 =
      ((B.trivialization i) ⟨proj q, (B.trivialization i).symm (proj q) z⟩).2
    rw [← P.coordinates i q hq]
    exact ((P.space.bundle.fiberCoordinates i q hq').apply_symm_apply z).trans
      ((B.fiberCoordinates i (proj q) hq).apply_symm_apply z).symm
  exact congrArg₂ (fun x y => g.form (proj q) x y) (hsymm _) (hsymm _)

section PullbackCurves

open SmoothManifolds.TangentData
open P202.CurveConnectionData P202.CurveData P202.ParallelData
open P202.Geometry

variable {n m r : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {proj : N → M} (hπ : IsSmoothMap T S proj) (P : PullbackBundle B T proj)

private theorem coefficientsAlong_pullback {U : Set M} (hU : IsOpen U)
    (e : LocalFrame B U hU) (c : ℝ → N) (z : (s : ℝ) → E (proj (c s))) :
    letI := P.space.topology
    coefficientsAlong (PullbackConnections.pullFrame B proj hπ P hU e) c z =
      coefficientsAlong e (proj ∘ c) z := by
  letI := P.space.topology
  funext s
  classical
  unfold coefficientsAlong
  simp only [mem_preimage, Function.comp_apply]
  split_ifs <;> rfl

/-- A field along a pullback curve has the same covariant derivative when
read as a field along the projected curve. This also holds at one-sided ends. -/
theorem covariantDerivativeWithin_pullback (C : Connection B) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      P202.PullbackData.IsPullback B C proj hπ P D →
      ∀ {c : ℝ → N} {z : (s : ℝ) → E (proj (c s))} {J : Set ℝ} {t : ℝ}
        {w : E (proj (c t))}, t ∈ J → UniqueDiffWithinAt ℝ J t →
        HasCovariantDerivativeWithinAt D c z J t w →
        HasCovariantDerivativeWithinAt C (proj ∘ c) z J t w := by
  letI := P.space.topology
  intro D hD c z J t w ht hJ hz
  have hzCopy := hz
  obtain ⟨v, hv, _⟩ := hzCopy
  obtain ⟨U, hU, hp, ⟨e⟩⟩ :=
    SmoothManifolds.ConstantRankBundles.exists_localFrame B (proj (c t))
  let ep := PullbackConnections.pullFrame B proj hπ P hU e
  have hcoeff : coefficientsAlong ep c z = coefficientsAlong e (proj ∘ c) z :=
    coefficientsAlong_pullback hπ P hU e c z
  obtain ⟨a', ha'⟩ := CurveCovariantDerivative.exists_coefficients_deriv D ht hz ep hp
  have hw := CurveCovariantDerivative.local_formula D ht hJ hz ep hp hv ha'
  have hm : connectionMatrix D ep ⟨c t, hp⟩ v =
      connectionMatrix C e ⟨proj (c t), hp⟩ (SmoothManifolds.differential T S proj hπ (c t) v) := by
    ext i j
    exact PullbackConnections.frame_rule_of_isPullback B proj hπ P C D hD U hU _
      e ep (fun _ _ => rfl) ⟨c t, hp⟩ v i j
  refine ⟨_, GaussLemma.velocity_smooth_postcomposition proj hπ ht hv, U, hU, e, hp, a', ?_, ?_⟩
  · rwa [← hcoeff]
  · rw [hw]
    unfold frameDerivative
    rw [hm, hcoeff]
    rfl

/-- Parallel transport along a projected piecewise C¹ curve uses exactly the
same vectors in the pullback fibres. -/
theorem transport_pullback (C : Connection B) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      P202.PullbackData.IsPullback B C proj hπ P D →
      ∀ {a b : ℝ} (c : PiecewiseC1Curve T a b) (s t : Icc a b) (x : E (proj (c s))),
        transport C (PiecewiseCurves.postcompose proj hπ c) s t x = transport D c s t x := by
  letI := P.space.topology
  intro D hD a b c s t x
  let d := PiecewiseCurves.postcompose proj hπ c
  let z := selectedField D c s x
  have hz : ParallelField D c z :=
    (Geo0701.C0104.selectedField_parallel D c s x).1
  have hcont : ContinuousOn (fun t => (⟨d t, z t⟩ : TotalSpace (Euclidean r) E)) (Icc a b) :=
    (continuous_iff_continuousAt.mpr (fun q => (P.canonical_smooth q).1)).comp_continuousOn hz.1
  have hzero (i : Fin d.pieces) (hi : d.node i.castSucc < d.node i.succ) :
      ∀ t ∈ Icc (d.node i.castSucc) (d.node i.succ),
        HasCovariantDerivativeWithinAt C d z (Icc (d.node i.castSucc) (d.node i.succ)) t 0 := by
    intro t ht
    exact covariantDerivativeWithin_pullback hπ P C D hD ht
      (uniqueDiffOn_Icc hi t ht) (hz.2.2 i hi t ht)
  have hzd : ParallelField C d z := by
    refine ⟨hcont, ?_, hzero⟩
    intro i
    rcases lt_or_ge (d.node i.castSucc) (d.node i.succ) with hi | hi
    · have hsub : Icc (d.node i.castSucc) (d.node i.succ) ⊆ Icc a b := fun t ht =>
        ⟨(PiecewiseCurves.node_mem d i.castSucc).1.trans ht.1,
          ht.2.trans (PiecewiseCurves.node_mem d i.succ).2⟩
      exact ParallelTransport.c1FieldOn_of_parallel_equation C hi (d.regular i)
        (d.continuousOn.mono hsub) (hcont.mono hsub) (hzero i hi)
    · refine ParallelTransport.c1FieldOn_subsingleton z ?_
      intro x hx y hy
      exact le_antisymm (hx.2.trans (hi.trans hy.1)) (hy.2.trans (hi.trans hx.1))
  have hCd : ParallelField C d (selectedField C d s x) :=
    (Geo0701.C0104.selectedField_parallel C d s x).1
  exact ParallelTransport.parallel_ext C d hCd hzd s
    ((ParallelTransport.selectedField_initial C d s x).trans
      (ParallelTransport.selectedField_initial D c s x).symm) t t.property

end PullbackCurves

section ProjectPaths

open SmoothManifolds.TangentData SmoothManifolds.PathIntegrationData

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {proj : N → M} (hproj : IsSmoothMap T S proj)

private theorem curveSmoothAt_postcompose (hproj : IsSmoothMap T S proj) {c : ℝ → N} {side : CurveSide}
    (hc : CurveSmoothAt T (c 0) side c) :
    CurveSmoothAt S (proj (c 0)) side (proj ∘ c) := by
  refine ⟨rfl, (hproj (c 0)).1.comp_continuousWithinAt hc.2.1, ?_⟩
  intro d hd hpd
  obtain ⟨e, he, hpe⟩ := T.smoothStructure.property.1.1 (c 0)
  obtain ⟨U, hU, hzero, F, hF, hFeq⟩ := hc.2.2 e he hpe
  obtain ⟨W, hW, hpW, G, hG, hGeq⟩ := (hproj (c 0)).2 e he d hd hpe hpd
  have h0 : (0 : ℝ) ∈ curveParameterSet side := by cases side <;> simp [curveParameterSet]
  have hF0 : F 0 ∈ W := (hFeq.eq_of_nhdsWithin h0) ▸ hpW
  refine ⟨U ∩ F ⁻¹' W, hF.continuousOn.isOpen_inter_preimage hU hW, ⟨hzero, hF0⟩,
    G ∘ F, hG.comp (hF.mono inter_subset_left) (fun _ ht => ht.2), ?_⟩
  filter_upwards [hc.2.1.eventually hGeq, hFeq] with t ht ht'
  exact ht.symm.trans (congrArg G ht')

/-- Postcomposition by a smooth map preserves the closed smooth pieces,
including singleton intervals. -/
def projectPath {a b : ℝ} (γ : PiecewiseSmoothPath T a b) : PiecewiseSmoothPath S a b := by
  let L : C(Icc a b, M) := ⟨proj ∘ γ.toFun,
    (continuous_iff_continuousAt.mpr (fun q => (hproj q).1)).comp γ.continuous⟩
  have hcont : Continuous (IccExtend γ.ordered L) := L.continuous.comp continuous_projIcc
  refine ⟨γ.ordered, L, γ.ordered, hcont.continuousOn, ?_⟩
  obtain ⟨d, hd⟩ := γ.piecewiseSmooth.2.2
  refine ⟨d, ?_⟩
  intro i hi
  refine ⟨(hd i hi).1, hcont.continuousOn, ?_⟩
  intro x hx hx'
  have hc := (hd i hi).2.2 x hx hx'
  change CurveSmoothAt S (proj (IccExtend γ.ordered γ.toFun x)) _
    (proj ∘ fun t => IccExtend γ.ordered γ.toFun (x + t))
  simpa only [Function.comp_apply, add_zero] using
    curveSmoothAt_postcompose hproj
      (c := fun t => IccExtend γ.ordered γ.toFun (x + t)) (by simpa only [add_zero] using hc)

end ProjectPaths


section MarkedPaths

open P202.Geometry P202.CurveData P202.ParallelData

variable {n m r : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {proj : N → M} (hproj : IsSmoothMap T S proj) (P : PullbackBundle B T proj)

omit [TopologicalSpace M] [TopologicalSpace N] [∀ p, AddCommGroup (E p)]
  [∀ p, Module ℝ (E p)] in
private theorem fiberCast_projection {p q : N} (e : p = q) (x : E (proj p)) :
    fiberCast (E := fun z => E (proj z)) e x = fiberCast (congrArg proj e) x := by
  cases e
  rfl

open private fiberCast_trans from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

/-- Naturality of endpoint transport with both endpoint identifications
specified by the based paths. -/
theorem basedTransport_pullback (C : Connection B) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle), P202.PullbackData.IsPullback B C proj hproj P D →
      ∀ {a b : ℝ} {p q : N} (δ : BasedPath T a b p q) (γ : BasedPath S a b (proj p) (proj q)),
        (∀ t, proj (δ.val t) = γ.val t) →
        ∀ x : E (proj p), γ.parallelTransport C x = δ.parallelTransport D x := by
  letI := P.space.topology
  intro D hD a b p q δ γ hγ x
  let c := δ.val.toPiecewiseC1Curve
  let d := PiecewiseCurves.postcompose proj hproj c
  let s : Icc a b := ⟨a, left_mem_Icc.mpr δ.val.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr δ.val.ordered⟩
  have hpath : EqOn d γ.val.toPiecewiseC1Curve (Icc a b) := by
    intro z hz
    change proj (c z) = γ.val.toPiecewiseC1Curve z
    let w : Icc a b := ⟨z, hz⟩
    exact (congrArg proj (δ.val.toPiecewiseC1Curve_apply w)).trans
      ((hγ w).trans (γ.val.toPiecewiseC1Curve_apply w).symm)
  let a₀ : p = c s := δ.property.1.symm.trans (δ.val.toPiecewiseC1Curve_apply s).symm
  let a₁ : c t = q := (δ.val.toPiecewiseC1Curve_apply t).trans δ.property.2
  let b₀ : proj p = γ.val.toPiecewiseC1Curve s :=
    γ.property.1.symm.trans (γ.val.toPiecewiseC1Curve_apply s).symm
  let b₁ : γ.val.toPiecewiseC1Curve t = proj q :=
    (γ.val.toPiecewiseC1Curve_apply t).trans γ.property.2
  have h := transport_subdivision_independent C d γ.val.toPiecewiseC1Curve hpath s t
    (fiberCast (congrArg proj a₀) x)
  have hs : fiberCast (hpath s.property) (fiberCast (congrArg proj a₀) x) =
      fiberCast b₀ x :=
    fiberCast_trans (E := E) (congrArg proj a₀) (hpath s.property) x
  have ht : transport C d s t (fiberCast (congrArg proj a₀) x) =
      transport D c s t (fiberCast (congrArg proj a₀) x) :=
    transport_pullback hproj P C D hD c s t _
  rw [hs, ht] at h
  change transport C γ.val.toPiecewiseC1Curve s t (fiberCast b₀ x) =
    fiberCast (hpath t.property) (transport D c s t (fiberCast (congrArg proj a₀) x)) at h
  have hsγ := fiberCast_trans (E := E) γ.property.1.symm
    (γ.val.toPiecewiseC1Curve_apply s).symm x
  have htγ (y : E (γ.val.toPiecewiseC1Curve t)) :=
    fiberCast_trans (E := E) (γ.val.toPiecewiseC1Curve_apply t) γ.property.2 y
  have hsδ := fiberCast_trans (E := fun z => E (proj z)) δ.property.1.symm
    (δ.val.toPiecewiseC1Curve_apply s).symm x
  have htδ (y : E (proj (c t))) :=
    fiberCast_trans (E := fun z => E (proj z)) (δ.val.toPiecewiseC1Curve_apply t) δ.property.2 y
  unfold BasedPath.parallelTransport parallelTransport parallelTransportAt
  erw [hsγ, hsδ, htγ, htδ]
  change fiberCast b₁ (transport C γ.val.toPiecewiseC1Curve s t (fiberCast b₀ x)) =
    fiberCast (E := fun z => E (proj z)) a₁
      (transport D c s t (fiberCast (E := fun z => E (proj z)) a₀ x))
  rw [h, fiberCast_projection a₀ x, fiberCast_projection a₁]
  exact fiberCast_trans (E := E) (hpath t.property) b₁ _

end MarkedPaths

section PullbackMetricCompatibility

open SmoothManifolds.TangentData
open P202.CurveConnectionData
open P202.Geometry
open P202.MetricData (tangentStructure)

private theorem field_velocity_realization
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (X : Field S) (p : M) :
    ∃ (c : ℝ → M) (J : Set ℝ), c 0 = p ∧
      0 ∈ J ∧ UniqueDiffWithinAt ℝ J 0 ∧
        HasVelocityWithinAt S c J 0 (X.val (c 0)) := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨J, hJ, c, hc, hcont, hvel, _⟩ :=
    SmoothManifolds.existsCoordinateCurve S p e he hp
      ((tangentStructure S).fiberCoordinates.equiv e he p hp (X.val p))
  have hzero : (0 : ℝ) ∈ J := by rcases hJ with rfl | rfl | rfl <;> simp
  have huniq := SmoothManifolds.uniqueDiffCurveDomain J hJ
  subst p
  exact ⟨c, J, rfl, hzero, huniq, hcont, e, he, hp, hvel⟩

/-- The pullback of a metric connection is compatible with the pullback metric. -/
theorem pullback_isMetricCompatible
    {n m r : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B) (hC : IsMetricCompatibleValue C g.form)
    {proj : N → M} (hproj : IsSmoothMap T S proj) (P : PullbackBundle B T proj) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      P202.PullbackData.IsPullback B C proj hproj P D →
        IsMetricCompatibleValue D (pullbackFiberMetric g hproj P).form := by
  letI := P.space.topology
  intro D hD X Y Z p
  obtain ⟨c, J, hc, ht, hJ, hv⟩ := field_velocity_realization X p
  have hY := GaussLemma.pullback_cov_curve_derivative B C proj hproj P D hD Y X c J 0 ht hJ hv
  have hZ := GaussLemma.pullback_cov_curve_derivative B C proj hproj P D hD Z X c J 0 ht hJ hv
  have hright := ParallelTransport.metric_pairing_deriv C g hC ht hJ hY hZ
  have hleft := CurveCovariantDerivative.scalar_chain hv
    (fun q => g.form (proj q) (Y.val q) (Z.val q))
    (GaussLemma.metric_pullback_pairing_smooth B g proj hproj P Y Z (c 0))
  have heq := (hleft.derivWithin hJ).symm.trans (hright.derivWithin hJ)
  rw [← hc]
  exact heq

end PullbackMetricCompatibility

section LoopHolonomy

open Geo0701.Specs.UniversalDeck (Total)
open Specs.Geo0702.Holonomy.LoopSets

/-- On the distinguished fibre of the universal cover, the transports of
all upstairs loops are exactly the restricted holonomy transports below. -/
theorem restrictedHolonomy_iff_upstairs_transport
    {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {p : M}
    {T : SmoothManifold n .euclidean (Total p)}
    (hproj : IsSmoothCovering T S (projection p))
    {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B) (hC : IsMetricCompatibleValue C g.form)
    (P : PullbackBundle B T (projection p)) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      P202.PullbackData.IsPullback B C (projection p) hproj.2.1 P D →
      ∀ J : fiberOrthogonalGroupValue (g.form p),
        J ∈ restrictedHolonomyValue C g hC p ↔
          ∃ (a b : ℝ) (δ : BasedLoop T a b (distinguished p).val),
            ∀ x : E p, (J : E p ≃ₗ[ℝ] E p) x = δ.parallelTransport D x := by
  letI := P.space.topology
  intro D hD J
  constructor
  · rintro ⟨a, b, γ, hγ, hJ⟩
    obtain ⟨δ, hδ⟩ := (closedLiftExists_conditional hproj γ).mpr hγ
    exact ⟨a, b, δ, fun x => (hJ x).trans
      (basedTransport_pullback hproj.2.1 P C D hD δ γ hδ x)⟩
  · rintro ⟨a, b, δ, hδ⟩
    let γ : BasedLoop S a b p := ⟨projectPath hproj.2.1 δ.val,
      (congrArg (projection p) δ.property.1).trans (distinguished p).property,
      (congrArg (projection p) δ.property.2).trans (distinguished p).property⟩
    have hγ := (closedLiftExists_conditional hproj γ).mp ⟨δ, fun _ => rfl⟩
    exact ⟨a, b, γ, hγ, fun x => (hδ x).trans
      (basedTransport_pullback hproj.2.1 P C D hD δ γ (fun _ => rfl) x).symm⟩

end LoopHolonomy

section FrameProjection

open Geo0701.Specs.UniversalDeck (Total)
open Geo0702.FrameData Specs.Geo0702.Core.Frames

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}

variable {p : M} {T : SmoothManifold n .euclidean (Total p)} {g : SmoothFiberMetric B}
  (hp : IsSmoothMap T S (projection p))

/-- The canonical frame projection is injective whenever the upstairs base
point is fixed. -/
theorem frameProjection_injectiveOn_fibre :
    let P := P202.PullbackData.bundle B T (projection p) hp
    letI := P.space.topology
    ∀ {g' : SmoothFiberMetric P.space.bundle}
      (hg : ∀ q, g'.form q = g.form (projection p q)) (a : Total p),
        InjOn (frameProjection (hp := hp) hg) {q | q.val.1 = a} := by
  intro P g' hg a q₁ h₁ q₂ h₂ h
  rcases q₁ with ⟨⟨a₁, e₁⟩, _⟩
  rcases q₂ with ⟨⟨a₂, e₂⟩, _⟩
  change a₁ = a at h₁
  change a₂ = a at h₂
  subst a₁
  subst a₂
  have he : e₁.val = e₂.val := by
    apply LinearEquiv.ext
    intro z
    have hE := congrArg Subtype.val h
    have hcol := Sigma.ext_iff.mp hE
    exact congrFun (congrArg DFunLike.coe (congrArg Subtype.val (eq_of_heq hcol.2))) z
  have he' : e₁ = e₂ := Subtype.ext he
  subst e₂
  rfl

end FrameProjection

section BasedFibre

open Geo0701.Specs.UniversalDeck (Total)
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (O Mat)
open Specs.Geo0702.Holonomy.OrbitData Specs.Geo0702.Holonomy.LoopSets
open scoped Matrix

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {p : M} {T : SmoothManifold n .euclidean (Total p)}
  {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}

/-- Set-level image of the distinguished upstairs orbit fibre. The local
diffeomorphism assertion requires a separate comparison of the orbit atlases. -/
theorem image_basedFibre
    (hπ : IsSmoothCovering T S (projection p)) [ConnectedSpace (Total p)]
    (g : SmoothFiberMetric B) (C : Connection B) (hC : IsMetricCompatibleValue C g.form)
    (A : OrbitPresentation g C hC) :
    let P := P202.PullbackData.bundle B T (projection p) hπ.2.1
    letI := P.space.topology
    ∀ (g' : SmoothFiberMetric P.space.bundle) (C' : Connection P.space.bundle)
      (hg : ∀ q, g'.form q = g.form (projection p q))
      (hC' : IsMetricCompatibleValue C' g'.form)
      (A' : OrbitPresentation g' C' hC'),
      P202.PullbackData.IsPullback B C (projection p) hπ.2.1 P C' →
      letI := A.frameBundle.topology
      letI := A'.frameBundle.topology
      (∀ q k, frameProjection (hp := hπ.2.1) hg (A'.frameBundle.bundle.action.act q k) =
        A.frameBundle.bundle.action.act (frameProjection (hp := hπ.2.1) hg q) k) →
      ∀ e : MetricFrame (r := r) (g'.form (distinguished p).val),
        let u' : {_frame : FrameTotal g' // True} := ⟨⟨(distinguished p).val, e⟩, trivial⟩
        let proj := frameProjection (hp := hπ.2.1) hg
        let u := proj u'
        proj '' {q | q ∈ orbit A'.generators.field u' ∧ q.val.1 = (distinguished p).val} =
          {q | ∃ k : ULift.{u} (O r), A.frameBundle.bundle.action.act u k = q ∧
            ∃ J : fiberOrthogonalGroupValue (g.form p),
              J ∈ restrictedHolonomyValue C g hC p ∧
              ∀ z : Euclidean r, (J : E p ≃ₗ[ℝ] E p) (e.val z) =
                e.val ((k.down : Mat r) *ᵥ z)} := by
  intro P g' C' hg hC' A' hD hAction e u' proj u
  letI := P.space.topology
  letI := A.frameBundle.topology
  letI := A'.frameBundle.topology
  have hfib := A'.holonomyFibre u'
  unfold Specs.Geo0702.Holonomy.Accessible.HolonomyFiber at hfib
  dsimp only at hfib
  have hbase (q : {q : FrameTotal g' // True}) :
      A'.frameBundle.bundle.proj q = (distinguished p).val ↔
        q.val.1 = (distinguished p).val := by rw [A'.frameBundle.projection]
  have hset : {q | q ∈ orbit A'.generators.field u' ∧ q.val.1 = (distinguished p).val} =
      {q | q ∈ orbit A'.generators.field u' ∧
        A'.frameBundle.bundle.proj q = u'.val.1} := by
    ext q
    exact and_congr_right (fun _ => (hbase q).symm)
  have hform : g'.form (distinguished p).val = g.form p := hg _
  have hact (k : ULift.{u} (O r)) :
      proj (A'.frameBundle.bundle.action.act u' k) = A.frameBundle.bundle.action.act u k :=
    hAction u' k
  rw [hset, hfib]
  ext q
  constructor
  · rintro ⟨q', ⟨k, hk, J', hJ', hcols⟩, rfl⟩
    let J : fiberOrthogonalGroupValue (g.form p) := ⟨J'.val, hform ▸ J'.property⟩
    have hJ : J ∈ restrictedHolonomyValue C g hC p :=
      (restrictedHolonomy_iff_upstairs_transport hπ g C hC P C' hD J).mpr hJ'
    exact ⟨k, (hact k).symm.trans (congrArg proj hk), J, hJ, hcols⟩
  · rintro ⟨k, hk, J, hJ, hcols⟩
    let J' : fiberOrthogonalGroupValue (g'.form (distinguished p).val) :=
      ⟨J.val, hform.symm ▸ J.property⟩
    have hJ' : J' ∈ fullHolonomyValue C' g' hC' (distinguished p).val :=
      (restrictedHolonomy_iff_upstairs_transport hπ g C hC P C' hD J).mp hJ
    exact ⟨A'.frameBundle.bundle.action.act u' k, ⟨k, rfl, J', hJ', hcols⟩,
      (hact k).trans hk⟩

end BasedFibre

section FlowWords

open Specs.Geo0702.Holonomy.OrbitData

universe w z

variable {n m : ℕ} {P : Type u} {N : Type v} [TopologicalSpace P] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean P} {T : SmoothManifold m .euclidean N}
  {ι : Type w} {κ : Type z} {X : ι → LocalField S} {Y : κ → LocalField T}

def projectWord (idx : κ → ι) (w : Word κ) : Word ι :=
  w.map fun (i, t) => (idx i, t)

/-- Flow compatibility at each admissible letter gives domain and endpoint
compatibility for any finite word. -/
theorem project_admissible_word
    (proj : N → P) (idx : κ → ι)
    (hflow : ∀ i t q, (t, q) ∈ flowDomain (Y i) →
      (t, proj q) ∈ flowDomain (X (idx i)) ∧
        proj (flowValue (Y i) t q) = flowValue (X (idx i)) t (proj q)) :
    ∀ (w : Word κ) (q : N), admissible Y w q →
      admissible X (projectWord idx w) (proj q) ∧
        proj (endpoint Y w q) = endpoint X (projectWord idx w) (proj q) := by
  intro w
  induction w with
  | nil => exact fun _ _ => ⟨trivial, rfl⟩
  | cons it w ih =>
    rcases it with ⟨i, t⟩
    intro q h
    obtain ⟨hdom, heq⟩ := hflow i t q h.1
    obtain ⟨hrest, hfinish⟩ := ih _ h.2
    refine ⟨⟨hdom, ?_⟩, ?_⟩
    · exact heq ▸ hrest
    · exact hfinish.trans (congrArg (endpoint X (projectWord idx w)) heq)

/-- A choice of lifted letters at successive starting points lifts any word
without changing its times. -/
theorem lift_admissible_word
    (proj : N → P) (idx : κ → ι)
    (hlift : ∀ i t q, (t, proj q) ∈ flowDomain (X i) →
      ∃ j, idx j = i ∧ (t, q) ∈ flowDomain (Y j) ∧
        proj (flowValue (Y j) t q) = flowValue (X i) t (proj q)) :
    ∀ (w : Word ι) (q : N), admissible X w (proj q) →
      ∃ w' : Word κ, projectWord idx w' = w ∧ admissible Y w' q ∧
        proj (endpoint Y w' q) = endpoint X w (proj q) := by
  intro w
  induction w with
  | nil => exact fun _ _ => ⟨[], rfl, trivial, rfl⟩
  | cons it w ih =>
    rcases it with ⟨i, t⟩
    intro q h
    obtain ⟨j, hj, hdom, heq⟩ := hlift i t q h.1
    obtain ⟨w', hw', hrest, hfinish⟩ := ih (flowValue (Y j) t q) (heq.symm ▸ h.2)
    refine ⟨(j, t) :: w', ?_, ⟨hdom, hrest⟩, ?_⟩
    · simp only [projectWord, List.map_cons]
      exact congrArg₂ List.cons (congrArg (fun k => (k, t)) hj) hw'
    · exact hfinish.trans (congrArg (endpoint X w) heq)

private theorem projectWord_inverse (idx : κ → ι) (w : Word κ) :
    projectWord idx (inverseWord w) = inverseWord (projectWord idx w) := by
  simp only [projectWord, inverseWord, List.map_map, List.map_reverse]
  rfl

/-- Lifting the inverse word provides a lift through a prescribed final
point, with the original forward times in traversal order. -/
theorem lift_admissible_word_to_endpoint
    (proj : N → P) (idx : κ → ι)
    (hlift : ∀ i t q, (t, proj q) ∈ flowDomain (X i) →
      ∃ j, idx j = i ∧ (t, q) ∈ flowDomain (Y j) ∧
        proj (flowValue (Y j) t q) = flowValue (X i) t (proj q))
    (w : Word ι) (q : N) (p : P) (hw : admissible X w p)
    (hq : endpoint X w p = proj q) :
    ∃ (p' : N) (w' : Word κ), proj p' = p ∧ projectWord idx w' = w ∧
      admissible Y w' p' ∧ endpoint Y w' p' = q := by
  obtain ⟨hinv, hback⟩ := Geo0702.Holonomy.OrbitData.reverse_endpoint X w hw
  change admissible X (inverseWord w) (endpoint X w p) at hinv
  change endpoint X (inverseWord w) (endpoint X w p) = p at hback
  rw [hq] at hinv hback
  obtain ⟨v, hv, hvdom, hvend⟩ := lift_admissible_word proj idx hlift (inverseWord w) q hinv
  obtain ⟨hvrev, hvend'⟩ := Geo0702.Holonomy.OrbitData.reverse_endpoint Y v hvdom
  refine ⟨endpoint Y v q, inverseWord v, hvend.trans hback, ?_, hvrev, hvend'⟩
  rw [projectWord_inverse, hv]
  exact Geo0702.Holonomy.OrbitData.inverseWord_inverseWord w

end FlowWords

section OrbitTopology

open Specs.Geo0702.Holonomy.OrbitData Specs.Geo0702.Holonomy.OrbitPlaques

universe w z k

variable {n m : ℕ} {P : Type u} {N : Type v} [TopologicalSpace P] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean P} {T : SmoothManifold m .euclidean N}
  {ι : Type w} {κ : Type z} {X : ι → LocalField S} {Y : κ → LocalField T}

private theorem project_timedWord (idx : κ → ι) (is : List κ)
    (t : Fin is.length → ℝ) :
    projectWord idx (timedWord is t) =
      timedWord (is.map idx) (fun j => t (Fin.cast (List.length_map _) j)) := by
  unfold projectWord timedWord
  rw [List.map_ofFn, List.ofFn_congr (List.length_map (as := is) (f := idx)).symm]
  congr 1
  funext j
  simp

private theorem project_timedWord_cast (idx : κ → ι) (js : List κ) {is : List ι}
    (h : js.map idx = is) (t : Fin is.length → ℝ) :
    projectWord idx (timedWord js (fun j => t (Fin.cast
      ((List.length_map idx).symm.trans (congrArg List.length h)) j))) = timedWord is t := by
  subst is
  rw [project_timedWord]
  rfl

private theorem timedWord_indices {ι : Type*} (is : List ι) (t : Fin is.length → ℝ) :
    (timedWord is t).map Prod.fst = is := by
  unfold timedWord
  rw [List.map_ofFn]
  exact List.ofFn_get is

private theorem projectWord_inj_of_indices (idx : κ → ι) :
    ∀ (a b : Word κ), a.map Prod.fst = b.map Prod.fst →
      projectWord idx a = projectWord idx b → a = b := by
  intro a
  induction a with
  | nil =>
    intro b hb _
    cases b <;> simp_all
  | cons x a ih =>
    intro b hb hp
    cases b with
    | nil => simp at hb
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at hb
      simp only [projectWord, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hp
      exact congrArg₂ List.cons (Prod.ext hb.1 hp.1.2) (ih b hb.2 hp.2)

/-- A lift of one timed word determines a fixed upstairs index list, with
exactly the same admissible time vector at the lifted point. -/
theorem timedWord_of_projectWord (idx : κ → ι) (v : Word κ) (is : List ι)
    (t : Fin is.length → ℝ) (hv : projectWord idx v = timedWord is t) :
    ∃ (js : List κ) (h : js.map idx = is),
      v = timedWord js (fun j => t (Fin.cast
        ((List.length_map idx).symm.trans (congrArg List.length h)) j)) := by
  let js := v.map Prod.fst
  have h : js.map idx = is := by
    have hv' := congrArg (List.map Prod.fst) hv
    rw [timedWord_indices] at hv'
    simpa only [projectWord, List.map_map, Function.comp_def, js] using hv'
  refine ⟨js, h, projectWord_inj_of_indices idx _ _ (timedWord_indices _ _).symm ?_⟩
  rw [hv, project_timedWord]
  subst is
  rfl

private theorem orbit_projection_mapsTo
    (proj : N → P) (idx : κ → ι)
    (hflow : ∀ i t q, (t, q) ∈ flowDomain (Y i) →
      (t, proj q) ∈ flowDomain (X (idx i)) ∧
        proj (flowValue (Y i) t q) = flowValue (X (idx i)) t (proj q))
    (base : N) : MapsTo proj (orbit Y base) (orbit X (proj base)) := by
  rintro q ⟨w, hw, rfl⟩
  obtain ⟨ha, he⟩ := project_admissible_word proj idx hflow w base hw
  exact ⟨projectWord idx w, ha, he.symm⟩

/-- A family of admissible words with continuous times, acting on a fixed
initial point of an immersed orbit, is continuous into the orbit topology. -/
private theorem continuousOrbitEndpoint {Q : Type k} [TopologicalSpace Q]
    {base : P} (D : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas X base)
    (p : orbit X base) (is : List ι) (times : Q → Fin is.length → ℝ)
    (ht : Continuous times) (hA : ∀ q, admissible X (timedWord is (times q)) p.val) :
    letI := D.topology
    ∃ f : Q → orbit X base, Continuous f ∧
      ∀ q, (f q).val = endpoint X (timedWord is (times q)) p.val := by
  letI := D.topology
  obtain ⟨f, hf, hc, _⟩ := D.word_smooth is
  let args (q : Q) :
      {z : (Fin is.length → ℝ) × orbit X base | admissible X (timedWord is z.1) z.2.val} :=
    ⟨(times q, p), hA q⟩
  have hargs : Continuous args := (ht.prodMk continuous_const).subtype_mk _
  exact ⟨f ∘ args, hc.comp hargs, fun q => hf (args q)⟩

/-- Commuting coordinate flow letters give a continuous map of the intrinsic
orbit topologies. The proof tests preimages on the generating plaques. -/
theorem continuousOrbitProjection
    (proj : N → P) (idx : κ → ι)
    (hflow : ∀ i t q, (t, q) ∈ flowDomain (Y i) →
      (t, proj q) ∈ flowDomain (X (idx i)) ∧
        proj (flowValue (Y i) t q) = flowValue (X (idx i)) t (proj q))
    (base : N)
    (D : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas X (proj base))
    (D' : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas Y base) :
    letI := D'.topology
    letI := D.topology
    Continuous (fun q : orbit Y base => (⟨proj q.val,
      orbit_projection_mapsTo proj idx hflow base q.property⟩ : orbit X (proj base))) := by
  letI := D'.topology
  letI := D.topology
  let f : orbit Y base → orbit X (proj base) :=
    fun q => ⟨proj q.val, orbit_projection_mapsTo proj idx hflow base q.property⟩
  refine continuous_def.mpr (fun U hU => (D'.open_iff _).mpr ?_)
  intro q A
  let times (t : A.domain) : Fin (A.indexWord.map idx).length → ℝ :=
    fun j => A.times t.val (Fin.cast (List.length_map _) j)
  have ht : Continuous times :=
    continuous_pi (fun j => (continuous_apply _).comp (A.smooth_times.continuousOn.domRestrict))
  have hword (t : A.domain) :
      admissible X (timedWord (A.indexWord.map idx) (times t)) (f q).val ∧
        (proj (A.param Y t.val)) = endpoint X (timedWord (A.indexWord.map idx) (times t)) (f q).val := by
    rw [← project_timedWord idx A.indexWord (A.times t.val)]
    exact project_admissible_word proj idx hflow _ q.val (A.isAdmissible t.val t.property)
  obtain ⟨g, hg, hge⟩ :=
    continuousOrbitEndpoint D (f q) (A.indexWord.map idx) times ht (fun t => (hword t).1)
  have hopen := A.isOpen_domain.isOpenEmbedding_subtypeVal.isOpenMap (g ⁻¹' U) (hU.preimage hg)
  convert hopen using 1
  ext t
  constructor
  · rintro ⟨ht, z, hz, hzval⟩
    refine ⟨⟨t, ht⟩, ?_, rfl⟩
    have hz' : g ⟨t, ht⟩ = f z := Subtype.ext
      ((hge ⟨t, ht⟩).trans ((hword ⟨t, ht⟩).2.symm.trans (congrArg proj hzval.symm)))
    change g ⟨t, ht⟩ ∈ U
    rw [hz']
    exact hz
  · rintro ⟨x, hx, rfl⟩
    let z : orbit Y base := ⟨A.param Y x.val, by
      obtain ⟨w, hw, he⟩ := q.property
      refine ⟨w ++ timedWord A.indexWord (A.times x.val), ?_, ?_⟩
      · apply (Geo0702.Holonomy.OrbitData.admissible_append Y _ _ _).mpr
        refine ⟨hw, ?_⟩
        change admissible Y _ (endpoint Y w base)
        rw [he]
        exact A.isAdmissible x.val x.property
      · exact (Geo0702.Holonomy.OrbitData.endpoint_append Y _ _ _).trans
          (congrArg (endpoint Y (timedWord A.indexWord (A.times x.val))) he)⟩
    have hz : f z = g x := Subtype.ext ((hword x).2.trans (hge x).symm)
    refine ⟨x.property, z, ?_, rfl⟩
    change f z ∈ U
    rw [hz]
    exact hx

/-- An upstairs word matching the word at the centre of a downstairs plaque
continues to give a lift on an open neighbourhood of that centre. -/
theorem orbitProjection_localSection
    (proj : N → P) (idx : κ → ι)
    (hflow : ∀ i t q, (t, q) ∈ flowDomain (Y i) →
      (t, proj q) ∈ flowDomain (X (idx i)) ∧
        proj (flowValue (Y i) t q) = flowValue (X (idx i)) t (proj q))
    (hlift : ∀ i t q, (t, proj q) ∈ flowDomain (X i) →
      ∃ j, idx j = i ∧ (t, q) ∈ flowDomain (Y j) ∧
        proj (flowValue (Y j) t q) = flowValue (X i) t (proj q))
    (base : N)
    (D : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas X (proj base))
    (D' : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas Y base) :
    letI := D'.topology
    letI := D.topology
    let f : orbit Y base → orbit X (proj base) :=
      fun q => ⟨proj q.val, orbit_projection_mapsTo proj idx hflow base q.property⟩
    ∀ q : orbit Y base, ∃ (V : Set (orbit X (proj base))) (_ : IsOpen V) (hq : f q ∈ V)
      (s : V → orbit Y base), Continuous s ∧ s ⟨f q, hq⟩ = q ∧
        ∀ y : V, f (s y) = y.val := by
  letI := D'.topology
  letI := D.topology
  intro f q
  obtain ⟨A, hA⟩ := D.centered_chart (f q)
  obtain ⟨c, hc, htarg, hcA⟩ := D.plaque_chart (f q) A
  have h0 : (⟨0, mem_univ _⟩ : ModelSpace _ .euclidean) ∈ c.target := by
    rw [htarg]
    exact A.zero_mem
  have hcenter : c.symm ⟨0, mem_univ _⟩ = f q := Subtype.ext ((hcA _ h0).trans hA)
  have hsource : f q ∈ c.source := hcenter ▸ c.map_target h0
  have hcoords : (c (f q)).val = 0 := by
    rw [← hcenter, c.right_inv h0]
  obtain ⟨p', v, hp', hv, hvad, hvend⟩ :=
    lift_admissible_word_to_endpoint proj idx hlift (timedWord A.indexWord (A.times 0))
      q.val (f q).val (A.isAdmissible 0 A.zero_mem) hA
  have hq₀ : p' ∈ orbit Y base := by
    obtain ⟨w, hw, hwend⟩ := q.property
    obtain ⟨ha, he⟩ := Geo0702.Holonomy.OrbitData.reverse_endpoint Y v hvad
    change admissible Y (inverseWord v) (endpoint Y v p') at ha
    change endpoint Y (inverseWord v) (endpoint Y v p') = p' at he
    rw [hvend] at ha he
    refine ⟨w ++ inverseWord v, ?_, ?_⟩
    · apply (Geo0702.Holonomy.OrbitData.admissible_append Y _ _ _).mpr
      refine ⟨hw, ?_⟩
      change admissible Y _ (endpoint Y w base)
      rw [hwend]
      exact ha
    · exact (Geo0702.Holonomy.OrbitData.endpoint_append Y _ _ _).trans
        ((congrArg (endpoint Y (inverseWord v)) hwend).trans he)
  let q₀ : orbit Y base := ⟨p', hq₀⟩
  obtain ⟨js, hjs, hvc⟩ := timedWord_of_projectWord idx v _ _ hv
  let times (x : Euclidean (Module.finrank ℝ (distribution X (proj base))))
      (k : Fin js.length) : ℝ :=
    A.times x (Fin.cast ((List.length_map idx).symm.trans (congrArg List.length hjs)) k)
  let B : Set ((Fin js.length → ℝ) × N) := {z | admissible Y (timedWord js z.1) z.2}
  have hB : IsOpen B := (Geo0702.Holonomy.OrbitData.timedEndpoint_continuous Y js).1
  have htime : ContinuousOn times A.domain :=
    continuousOn_pi.2 fun k => (continuous_apply _).comp_continuousOn A.smooth_times.continuousOn
  let W := A.domain ∩ (fun x => (times x, q₀.val)) ⁻¹' B
  have hW : IsOpen W := (htime.prodMk continuousOn_const).isOpen_inter_preimage A.isOpen_domain hB
  have h0W : 0 ∈ W := by
    refine ⟨A.zero_mem, ?_⟩
    change admissible Y (timedWord js (times 0)) p'
    exact hvc ▸ hvad
  let V := c.source ∩ (fun y => (c y).val) ⁻¹' W
  have hccont : ContinuousOn (fun y => (c y).val) c.source :=
    continuous_subtype_val.comp_continuousOn c.continuousOn
  have hV : IsOpen V := hccont.isOpen_inter_preimage c.open_source hW
  have hqV : f q ∈ V := by
    refine ⟨hsource, ?_⟩
    change (c (f q)).val ∈ W
    rw [hcoords]
    exact h0W
  let args (y : V) : W := ⟨(c y.val).val, y.property.2⟩
  have hargs : Continuous args := ((hccont.mono inter_subset_left).domRestrict).subtype_mk _
  have htimesW : Continuous (fun x : W => times x.val) := (htime.mono inter_subset_left).domRestrict
  obtain ⟨g, hg, hge⟩ := continuousOrbitEndpoint D' q₀ js (fun x : W => times x.val) htimesW
    (fun x => x.property.2)
  let s := g ∘ args
  have hword (x : W) : projectWord idx (timedWord js (times x.val)) =
      timedWord A.indexWord (A.times x.val) :=
    project_timedWord_cast idx js hjs (A.times x.val)
  have hproj (y : V) : proj (s y).val = y.val.val := by
    have he := (project_admissible_word proj idx hflow _ q₀.val (args y).property.2).2
    change proj (endpoint Y (timedWord js (times (args y).val)) q₀.val) = _ at he
    change _ = endpoint X (projectWord idx (timedWord js (times (args y).val))) (proj p') at he
    rw [hword (args y), hp'] at he
    have hy : c y.val ∈ c.target := c.map_source y.property.1
    calc
      proj (s y).val = proj (endpoint Y (timedWord js (times (args y).val)) q₀.val) :=
        congrArg proj (hge (args y))
      _ = (c.symm (c y.val)).val := he.trans (hcA _ hy).symm
      _ = _ := congrArg Subtype.val (c.left_inv y.property.1)
  refine ⟨V, hV, hqV, s, hg.comp hargs, ?_, fun y => Subtype.ext (hproj y)⟩
  apply Subtype.ext
  have hz := hge (args ⟨f q, hqV⟩)
  change (s ⟨f q, hqV⟩).val = endpoint Y (timedWord js (times (c (f q)).val)) p' at hz
  rw [hcoords] at hz
  have hv0 : v = timedWord js (times 0) := hvc
  exact hz.trans ((congrArg (fun w => endpoint Y w p') hv0.symm).trans hvend)

/-- For locally injective projections with compatible flow letters, the
induced map is a local homeomorphism in the immersed orbit topologies. -/
theorem isLocalHomeomorphOrbitProjection
    (proj : N → P) (idx : κ → ι) (hproj : IsLocallyInjective proj)
    (hflow : ∀ i t q, (t, q) ∈ flowDomain (Y i) →
      (t, proj q) ∈ flowDomain (X (idx i)) ∧
        proj (flowValue (Y i) t q) = flowValue (X (idx i)) t (proj q))
    (hlift : ∀ i t q, (t, proj q) ∈ flowDomain (X i) →
      ∃ j, idx j = i ∧ (t, q) ∈ flowDomain (Y j) ∧
        proj (flowValue (Y j) t q) = flowValue (X i) t (proj q))
    (base : N)
    (D : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas X (proj base))
    (D' : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas Y base) :
    letI := D'.topology
    letI := D.topology
    IsLocalHomeomorph (fun q : orbit Y base => (⟨proj q.val,
      orbit_projection_mapsTo proj idx hflow base q.property⟩ : orbit X (proj base))) := by
  letI := D'.topology
  letI := D.topology
  let f : orbit Y base → orbit X (proj base) :=
    fun q => ⟨proj q.val, orbit_projection_mapsTo proj idx hflow base q.property⟩
  have hfc : Continuous f := continuousOrbitProjection proj idx hflow base D D'
  have hfo : IsOpenMap f := by
    intro U hU
    refine isOpen_iff_mem_nhds.2 ?_
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨V, hV, hxV, s, hs, hcenter, hright⟩ :=
      orbitProjection_localSection proj idx hflow hlift base D D' x
    have hopen := hV.isOpenEmbedding_subtypeVal.isOpenMap (s ⁻¹' U) (hU.preimage hs)
    have hmem : f x ∈ (Subtype.val : V → orbit X (proj base)) '' (s ⁻¹' U) := by
      refine ⟨⟨f x, hxV⟩, ?_, rfl⟩
      change s ⟨f x, hxV⟩ ∈ U
      rwa [hcenter]
    exact mem_of_superset (hopen.mem_nhds hmem) (by
      rintro y ⟨z, hz, rfl⟩
      exact ⟨s z, hz, hright z⟩)
  have hi : Continuous (Subtype.val : orbit Y base → N) :=
    continuous_iff_continuousAt.mpr (fun q => (D'.inclusion_smooth q).1)
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨W, hW, hxW, hinj⟩ := hproj x.val
  let U : Set (orbit Y base) := Subtype.val ⁻¹' W
  have hU : IsOpen U := hW.preimage hi
  refine ⟨U, hU.mem_nhds hxW, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hfc.comp continuous_subtype_val) ?_ (hfo.comp hU.isOpenEmbedding_subtypeVal.isOpenMap)⟩
  intro a b hab
  exact Subtype.ext (Subtype.ext (hinj a.property b.property (congrArg Subtype.val hab)))

end OrbitTopology

section SmoothOrbitProjection

open private smooth_into_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.BasedFibreRestriction

open SmoothManifolds.MapClassData
open SmoothManifolds.VectorFieldData (IsLocalDiffeomorphism)

/-- A topological local homeomorphism between two immersed manifolds over a
smooth covering is a local diffeomorphism. Local inverse branches lift the
downstairs immersion and then factor smoothly through the upstairs immersion. -/
theorem localDiffeomorphism_of_smoothCover
    {n k l : ℕ} {N M Q' Q : Type u}
    [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace Q'] [TopologicalSpace Q]
    (T : SmoothManifold n .euclidean N) (S : SmoothManifold n .euclidean M)
    (R' : SmoothManifold k .euclidean Q') (R : SmoothManifold l .euclidean Q)
    (proj : N → M) (hproj : IsSmoothCovering T S proj)
    (i' : Q' → N) (i : Q → M) (hi' : IsSmoothMap R' T i') (hi : IsSmoothMap R S i)
    (himm' : IsImmersion R' T i') (himm : IsImmersion R S i)
    (f : Q' → Q) (hf : IsLocalHomeomorph f) (hcomm : proj ∘ i' = i ∘ f) :
    IsLocalDiffeomorphism R' R f := by
  have hfSmooth : IsSmoothMap R' R f :=
    SmoothManifolds.SubmanifoldRestrictions.lift_through_immersion R' S R i f hi himm
      hf.continuous (hcomm ▸ SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _
        T.smoothStructure.property.1.1 i' proj hi' hproj.2.1)
  refine ⟨hfSmooth, ?_⟩
  intro q
  obtain ⟨e, he, heq⟩ := hf q
  let a := e.toHomeomorphSourceTarget
  have hforward (x : e.source) : (a x).val = f x.val :=
    (e.toHomeomorphSourceTarget_apply_coe x).trans (congrFun heq.symm x.val)
  have htarget : f q ∈ e.target := heq.symm ▸ e.map_source he
  obtain ⟨R₀, _, hR₀, hi₀⟩ :=
    SmoothManifolds.exists_openSubset_smoothManifold R e.target e.open_target
  let i₀ : e.target → M := fun x => i x.val
  let j₀ : e.target → N := fun x => i' (a.symm x).val
  have hj₀ : Continuous j₀ := (continuous_iff_continuousAt.mpr (fun q => (hi' q).1)).comp
    (continuous_subtype_val.comp a.symm.continuous)
  have hcomm₀ : proj ∘ j₀ = i₀ := by
    funext x
    exact (congrFun hcomm (a.symm x).val).trans
      (congrArg i ((hforward (a.symm x)).symm.trans (congrArg Subtype.val (a.apply_symm_apply x))))
  have hi₀' : IsSmoothMap R₀ S i₀ := SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _
    R.smoothStructure.property.1.1 Subtype.val i hi₀ hi
  have hj₀' := SmoothManifolds.CoveringStructure.smooth_lift T S R₀ proj hproj i₀ j₀ hi₀' hj₀ hcomm₀
  have hback : IsSmoothMap R₀ R' (fun x => (a.symm x).val) :=
    SmoothManifolds.SubmanifoldRestrictions.lift_through_immersion R₀ T R' i'
      (fun x => (a.symm x).val) hi' himm' (continuous_subtype_val.comp a.symm.continuous) hj₀'
  have hback' : ManifoldSmooth (openSubsetAtlas R.smoothStructure.val e.target e.open_target)
      R'.smoothStructure.val (fun x => (a.symm x).val) := by
    intro x
    refine ⟨(hback x).1, ?_⟩
    intro c hc
    exact (hback x).2 c (hR₀.symm ▸ SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ R.smoothStructure.property.1 _ _) hc)
  have hforward' : ManifoldSmooth (openSubsetAtlas R'.smoothStructure.val e.source e.open_source)
      R.smoothStructure.val (fun x : e.source => (a x).val) := by
    simpa only [hforward, openSubsetAtlas] using
      (SmoothManifolds.manifoldContDiff_restrict_open ⊤ R'.smoothStructure.val
        R.smoothStructure.val f e.source e.open_source).mp (fun x _ => hfSmooth x)
  let F : Diffeomorph (openSubsetAtlas R'.smoothStructure.val e.source e.open_source)
      (openSubsetAtlas R.smoothStructure.val e.target e.open_target) :=
    ⟨a.toEquiv,
      smooth_into_open e.open_target a hforward',
      smooth_into_open e.open_source a.symm hback'⟩
  exact ⟨e.source, e.target, e.open_source, e.open_target, he, htarget, F, hforward⟩

end SmoothOrbitProjection

section IntrinsicDifferential

open SmoothManifolds.MapClassData SmoothManifolds.TangentData
open P202.MetricData (tangentStructure)

variable {n m : ℕ} {P N : Type u} [TopologicalSpace P] [TopologicalSpace N]
  (S : SmoothManifold n .euclidean P) (T : SmoothManifold m .euclidean N)
  (f : P → N) (hf : IsSmoothMap S T f)

private theorem isImmersion_of_differential_injective
    (h : ∀ p, Function.Injective (SmoothManifolds.differential S T f hf p)) :
    IsImmersion S T f := by
  intro p
  exact (SmoothManifolds.MapClasses.smooth_tangent_invariants S T f hf p _
    (SmoothManifolds.differential_spec S T f hf p)).2.1.mpr (h p)

private theorem isSubmersion_of_differential_surjective
    (h : ∀ p, Function.Surjective (SmoothManifolds.differential S T f hf p)) :
    IsSubmersion S T f := by
  intro p
  exact (SmoothManifolds.MapClasses.smooth_tangent_invariants S T f hf p _
    (SmoothManifolds.differential_spec S T f hf p)).2.2.mpr (h p)

/-- The fibres of the intrinsic orbit projection are regular levels with the
subspace topology in the orbit, and hence have embedded smooth structures. -/
theorem orbitFibre_manifold
    {n m : ℕ} {Q M : Type u} [TopologicalSpace Q] [TopologicalSpace M]
    (R : SmoothManifold m .euclidean Q) (S : SmoothManifold n .euclidean M)
    (q : Q → M) (hq : IsSmoothMap R S q)
    (hsub : ∀ x, Function.Surjective (SmoothManifolds.differential R S q hq x)) (p : M) :
    ∃ F : SmoothManifold (m - n) .euclidean (q ⁻¹' {p}),
      SmoothManifolds.MapClassData.IsSmoothEmbedding F R Subtype.val := by
  obtain ⟨F, hF, _⟩ := SmoothManifolds.RegularLevels.regular_fiber_structure R S q
    (SmoothManifolds.intrinsicBoundary_euclidean R) (SmoothManifolds.intrinsicBoundary_euclidean S)
    hq p (fun x _ => isSubmersion_of_differential_surjective R S q hq hsub x)
  exact ⟨F, hF⟩

end IntrinsicDifferential

section SmoothOrbitWords

open Specs.Geo0702.Holonomy.OrbitData
open SmoothManifolds.VectorFieldData (IsLocalDiffeomorphism)

universe w z

variable {n : ℕ} {P N : Type u} [TopologicalSpace P] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean P} {T : SmoothManifold n .euclidean N}
  {ι : Type w} {κ : Type z} {X : ι → LocalField S} {Y : κ → LocalField T}

/-- A smooth covering that projects and lifts admissible generating
letters induces a local diffeomorphism of the immersed orbit manifolds. -/
theorem localDiffeomorphismOrbitProjection
    (proj : N → P) (idx : κ → ι) (hproj : IsSmoothCovering T S proj)
    (hflow : ∀ i t q, (t, q) ∈ flowDomain (Y i) →
      (t, proj q) ∈ flowDomain (X (idx i)) ∧
        proj (flowValue (Y i) t q) = flowValue (X (idx i)) t (proj q))
    (hlift : ∀ i t q, (t, proj q) ∈ flowDomain (X i) →
      ∃ j, idx j = i ∧ (t, q) ∈ flowDomain (Y j) ∧
        proj (flowValue (Y j) t q) = flowValue (X i) t (proj q))
    (base : N)
    (D : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas X (proj base))
    (D' : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas Y base) :
    letI := D'.topology
    letI := D.topology
    IsLocalDiffeomorphism D'.manifold D.manifold
      (fun q : orbit Y base => (⟨proj q.val,
        orbit_projection_mapsTo proj idx hflow base q.property⟩ : orbit X (proj base))) := by
  letI := D'.topology
  letI := D.topology
  exact localDiffeomorphism_of_smoothCover T S D'.manifold D.manifold proj hproj
    Subtype.val Subtype.val D'.inclusion_smooth D.inclusion_smooth
    (isImmersion_of_differential_injective _ _ _ D'.inclusion_smooth
      (fun q => (D'.inclusion_tangent q).1))
    (isImmersion_of_differential_injective _ _ _ D.inclusion_smooth
      (fun q => (D.inclusion_tangent q).1))
    _ (isLocalHomeomorphOrbitProjection proj idx hproj.1.isLocalHomeomorph.isLocallyInjective
      hflow hlift base D D') rfl

end SmoothOrbitWords

section Assembly

open Geo0701.Specs.UniversalDeck (Total)
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (O Mat dim)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.OrbitData
  Specs.Geo0702.Holonomy.Horizontal
open SmoothManifolds.LieBracketData SmoothManifolds.MapClassData
open SmoothManifolds.VectorFieldData (IsLocalDiffeomorphism)

open private exists_frameConnection from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Horizontal

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B} (hC : IsMetricCompatibleValue C g.form)
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))} {H : LieGroupStructure L}
  (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H)
  (ω : FrameConnection F C) (X : CoordinateLiftFamily F ω)

/-- Install the intrinsic atlas and horizontal path properties for the specified
generators, using the same frame bundle and connection. -/
private def presentOrbit
    (hd : IsSmoothMap L (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold ULift.down)
    (hu : IsSmoothMap (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold L ULift.up) :
    OrbitPresentation g C hC := by
  letI := F.topology
  let atlas := Geo0702.OrthogonalGroup.orthogonalAtlas r
  let D (base : {q : FrameTotal g // True}) : Specs.Geo0702.Holonomy.OrbitAtlas.Atlas X.field base :=
    Classical.choice (OrbitAtlas.orbit_atlas_exists X.field base)
  refine
    { groupManifold := L
      groupStructure := H
      frameBundle := F
      frameConnection := ω
      generators := X
      atlas := D
      horizontalPaths := fun base => Accessible.liftsHorizontalPaths X base (D base)
      endpoints := Accessible.horizontalEndpoints X
      projectionSubmersion := ?_
      holonomyFibre := fun base =>
        Accessible.orbit_holonomyFiber X base hC atlas hd hu (Accessible.horizontalEndpoints X base) }
  intro base
  obtain ⟨hp, hdp⟩ := Accessible.orbitProjection_differential_surjective X base (D base)
  exact ⟨hp, Accessible.orbitProjection_surjective X base hC atlas hd hu, hdp⟩

set_option maxHeartbeats 1000000 in
/-- The underlying frame base function equals the smooth principal projection
on the intrinsic orbit. -/
private theorem rawOrbitProjection (A : OrbitPresentation g C hC)
    (base : {_frame : FrameTotal g // True}) :
    letI := A.frameBundle.topology
    let D := A.atlas base
    letI := D.topology
    ∃ hs : IsSmoothMap D.manifold S (fun q => q.val.val.1),
      ∀ q, Function.Surjective (SmoothManifolds.differential D.manifold S
        (fun q => q.val.val.1) hs q) := by
  letI := A.frameBundle.topology
  let D := A.atlas base
  letI := D.topology
  let HasSurjectiveDifferential (f : orbit A.generators.field base → M) : Prop :=
    ∃ hs : IsSmoothMap D.manifold S f,
      ∀ x, Function.Surjective (SmoothManifolds.differential D.manifold S f hs x)
  obtain ⟨hs, _, hd⟩ := A.projectionSubmersion base
  have h : HasSurjectiveDifferential (fun q => A.frameBundle.bundle.proj q.val) := ⟨hs, hd⟩
  have hproj : (fun q : orbit A.generators.field base => A.frameBundle.bundle.proj q.val) =
      fun q => q.val.val.1 :=
    funext fun q => A.frameBundle.projection q.val
  exact (congrArg HasSurjectiveDifferential hproj).mp h

set_option maxHeartbeats 2000000 in
/-- Compare the immersed accessible orbits and based fibres once matching
coordinate flows on the covering are available. -/
theorem compareAccessibleOrbits_conditional
    (liftedFlows : Specs.Geo0702.Holonomy.LiftedCoordinateFlows.ExistsLiftedCoordinateFlows.{u,v}) :
    CompareAccessibleOrbits.{u,v} := by
  intro n r M _ _ S p ι E _ _ _ B g C hC
  obtain ⟨hsc, _, _, T, hπ, hAtlas, _⟩ := UniversalCover.smoothCover S p
  letI := hsc
  let P := P202.PullbackData.bundle B T (projection p) hπ.2.1
  letI := P.space.topology
  let g' := pullbackFiberMetric g hπ.2.1 P
  let C' := P202.Geometry.PullbackConnections.pullback B (projection p) hπ.2.1 P C
  have hg : ∀ x, g'.form x = g.form (projection p x) := fun _ => rfl
  have hpull := P202.Geometry.PullbackConnections.pullback_isPullback B (projection p) hπ.2.1 P C
  have hC' : IsMetricCompatibleValue C' g'.form :=
    pullback_isMetricCompatible g C hC hπ.2.1 P C' hpull
  obtain ⟨L, H, F, hd, hu, ⟨ω⟩⟩ := HorizontalPaths.exists_orthogonalFrameConnection g C hC
  obtain ⟨F', hcover, hAct⟩ := FramePullback.exists_pullbackFramePrincipal hπ F g' hg
  letI := F.topology
  letI := F'.topology
  have hMatrix := FrameConnectionForm.cayleyLiftedMatrix_smoothAt
    (Geo0702.OrthogonalGroup.orthogonalAtlas r) hd
  obtain ⟨ω', _⟩ := exists_frameConnection F' C' hC' hMatrix
    (fun _ _ => rfl) (fun _ => rfl) ω.lieMatrix ω.lieMatrix_apply
  have hHorizontal := FramePullback.frameProjection_horizontal hg F F' hpull ω ω'
    hMatrix hcover.2.1
  obtain ⟨X, Y, a, _, _, _, _, _, _, hflow, hlift⟩ :=
    liftedFlows hπ hg F F' ω ω' hcover hHorizontal
  let idx : ℕ × Fin n → ℕ × Fin n := fun j => (a j.1, j.2)
  let A := presentOrbit hC F ω X hd hu
  let A' := presentOrbit hC' F' ω' Y hd hu
  refine ⟨T, hπ, hsc, hAtlas, g', C', hg, hC', hpull, A, A', ?_⟩
  intro πF u' hu'
  rcases u' with ⟨⟨x, e⟩, _⟩
  change x = (distinguished p).val at hu'
  subst x
  let base' : {q : FrameTotal g' // True} := ⟨⟨(distinguished p).val, e⟩, trivial⟩
  intro base D D'
  letI := D.topology
  letI := D'.topology
  have hMaps := orbit_projection_mapsTo (X := X.field) (Y := Y.field) πF idx hflow base'
  refine ⟨hMaps, ?_⟩
  intro Q Q' f
  have hLocal : IsLocalDiffeomorphism D'.manifold D.manifold f :=
    localDiffeomorphismOrbitProjection πF idx hcover hflow hlift base' D D'
  refine ⟨hLocal, ?_⟩
  intro V V'
  let q : Q → M := fun x => x.val.val.1
  let q' : Q' → Total p := fun x => x.val.val.1
  have hraw := rawOrbitProjection hC A base
  obtain ⟨hq, hdq⟩ := hraw
  obtain ⟨hq', hdq'⟩ := rawOrbitProjection hC' A' base'
  have hcomm : q ∘ f = projection p ∘ q' := rfl
  have hV : MapsTo f V' V := fun _ hx => congrArg (projection p) hx
  obtain ⟨R, hR⟩ := orbitFibre_manifold D.manifold S q hq hdq p
  obtain ⟨R', hR'⟩ := orbitFibre_manifold D'.manifold T q' hq' hdq' (distinguished p).val
  obtain ⟨hLocalFibre, hOpen⟩ :=
    BasedFibreRestriction.restrictLocalDiffeomorphism T S D'.manifold D.manifold
      (projection p) q' q f hπ
      hq' (isSubmersion_of_differential_surjective _ _ _ hq' hdq')
      hq (isSubmersion_of_differential_surjective _ _ _ hq hdq)
      hLocal hcomm (distinguished p).val R' R hR' hR hV
  let fV : V' → V := fun x => ⟨f x.val, hV x.property⟩
  have hInj : Function.Injective fV := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact frameProjection_injectiveOn_fibre hπ.2.1 hg (distinguished p).val
      x.property y.property (congrArg (fun z : V => z.val.val) h)
  have hRange : IsOpen (range fV) := by
    rw [← image_univ]
    exact hOpen univ isOpen_univ
  refine ⟨hV, R, R', hR, hR', hLocalFibre, hInj, hRange, ?_⟩
  calc
    _ = πF '' {x | x ∈ orbit Y.field base' ∧ x.val.1 = (distinguished p).val} := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact ⟨y.val.val, ⟨y.val.property, y.property⟩, rfl⟩
      · rintro ⟨y, ⟨hOrbit, hBase⟩, rfl⟩
        exact ⟨⟨⟨y, hOrbit⟩, hBase⟩, mem_univ _, rfl⟩
    _ = _ := image_basedFibre hπ g C hC A g' C' hg hC' A' hpull hAct e

end Assembly

end
end Geo0702.Holonomy.LiftPlaques

universe v8_closure_c0ab57a4793aa169_u0 v8_closure_c0ab57a4793aa169_u1
theorem _root_.«Geo0702».«Holonomy».«LiftPlaques».«closedLiftExists» : _root_.«Specs».«Geo0702».«Holonomy».«LiftPlaques».«ClosedLiftExists».{v8_closure_c0ab57a4793aa169_u0} :=
  @_root_.«Geo0702».«Holonomy».«LiftPlaques».«closedLiftExists_conditional».{v8_closure_c0ab57a4793aa169_u0}
theorem _root_.«Geo0702».«Holonomy».«LiftPlaques».«compareAccessibleOrbits» : _root_.«Specs».«Geo0702».«Holonomy».«LiftPlaques».«CompareAccessibleOrbits».{v8_closure_c0ab57a4793aa169_u0, v8_closure_c0ab57a4793aa169_u1} :=
  @_root_.«Geo0702».«Holonomy».«LiftPlaques».«compareAccessibleOrbits_conditional».{v8_closure_c0ab57a4793aa169_u0, v8_closure_c0ab57a4793aa169_u1} (@_root_.«Geo0702».«Holonomy».«LiftedCoordinateFlows».«exists_liftedCoordinateFlows».{v8_closure_c0ab57a4793aa169_u0, v8_closure_c0ab57a4793aa169_u1})
