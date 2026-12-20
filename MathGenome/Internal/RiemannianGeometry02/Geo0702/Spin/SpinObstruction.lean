import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinObstruction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.FlagBundle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussWeingarten
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PullbackConnections

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.FlagBundle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SplitObstruction
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.Spin.SpinObstruction

open CategoryTheory Set Bundle TopologicalSpace
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open P202.MetricData P202.ConnectionData
open P202Specs.CupProduct (hPullback)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)
open Geo0702.CoverComplex.Spec Geo0702.FrameData Geo0702.SpinCoverSpec
open SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Frames (FramePrincipal)
open Specs.Geo0702.Spin.SplitObstruction (liftedSpinCover)
open SmoothManifolds.BundleOperationsData
open Geo0702.DoubleObstruction.Spec
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.StiefelWhitney (w MetricBundleMap)

universe u v z

private theorem connector_contractible {n : ℕ} {X : Type u} [TopologicalSpace X]
    {S : SmoothManifold n .euclidean X} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {V : Set X} {σ : X → X → ℝ → X}
    (h : Specs.Geo0702.Core.GoodCover.IsIntersectionConnector S g C V σ)
    (hn : V.Nonempty) : ContractibleSpace V := by
  obtain ⟨q, hq⟩ := hn
  have hmem (p : unitInterval × V) : σ q p.2.val p.1.val ∈ V :=
    ((h.1 q hq p.2.val p.2.property).2.2.2.2 p.1.val p.1.property).1
  apply (contractible_iff_id_nullhomotopic V).2
  refine ⟨⟨q, hq⟩, ⟨?_⟩⟩
  apply ContinuousMap.Homotopy.symm
  refine ⟨⟨fun p => ⟨σ q p.2.val p.1.val, hmem p⟩, ?_⟩, ?_, ?_⟩
  · have hc : Continuous (fun p : unitInterval × V => (p.1.val, p.2.val)) :=
      continuous_subtype_val.prodMap continuous_subtype_val
    exact ((h.2 q hq).2.comp_continuous hc
      (fun p => ⟨p.1.property, p.2.property⟩)).subtype_mk _
  · intro p
    exact Subtype.ext (h.1 q hq p.val p.property).1
  · intro p
    exact Subtype.ext (h.1 q hq p.val p.property).2.1

private theorem goodCover_refining {n : ℕ} {X : Type u} [TopologicalSpace X]
    (S : SmoothManifold n .euclidean X) (g : RiemannianMetric S)
    {J : Type v} (W : OpenCover (TopCat.of X) J) :
    ∃ (I : Type u) (_ : LinearOrder I) (U : OpenCover (TopCat.of X) I)
      (k : I → J), GoodCover U ∧ ∀ i, U.sets i ⊆ W.sets (k i) := by
  classical
  obtain ⟨C, I, p, U, σ, ρ, _, hcount, hcov, _, hconv, _, hsub, _, _, hconnect, _, _⟩ :=
    Geo0702.exists_goodCover S g W.sets W.isOpen (Set.iUnion_eq_univ_iff.mpr W.covers)
  let : Countable I := hcount
  let : Encodable I := Encodable.ofCountable I
  let : LinearOrder I := LinearOrder.lift' (Encodable.encode : I → ℕ) Encodable.encode_injective
  let V : OpenCover (TopCat.of X) I :=
    ⟨U, fun i => (hconv i).1, Set.iUnion_eq_univ_iff.mp hcov⟩
  choose k hk using hsub
  refine ⟨I, inferInstance, V, k, ?_, hk⟩
  intro l t ht
  let idx : Finset I := Finset.univ.image t
  have he : intersection (P := AbsolutePair (TopCat.of X)) V t = ⋂ j ∈ idx, U j := by
    ext x
    simp [intersection, idx, V]
  rw [he] at ht ⊢
  exact connector_contractible (hconnect idx (t 0) (Finset.mem_image_of_mem t (Finset.mem_univ _))) ht

/-- Refine the preimages of the base cover and the local domains on the
pullback simultaneously. The index map retains the selected base member. -/
private theorem subordinate_goodCover {d : ℕ} {X Y : TopCat.{u}}
    (T : SmoothManifold d .euclidean X) (g : RiemannianMetric T)
    (f : X ⟶ Y) {J : Type u} [LinearOrder J] {K : Type v}
    (V : OpenCover Y J) (W : OpenCover X K) :
    ∃ (I : Type u) (_ : LinearOrder I) (U : OpenCover X I)
      (a : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V)
      (k : I → K), GoodCover U ∧ a.map.map = f ∧ ∀ i, U.sets i ⊆ W.sets (k i) := by
  let R : OpenCover (TopCat.of X) (J × K) :=
    { sets := fun p => f ⁻¹' V.sets p.1 ∩ W.sets p.2
      isOpen := fun p => ((V.isOpen p.1).preimage f.hom.continuous).inter (W.isOpen p.2)
      covers := fun x => by
        obtain ⟨j, hj⟩ := V.covers (f x)
        obtain ⟨k, hk⟩ := W.covers x
        exact ⟨(j, k), hj, hk⟩ }
  obtain ⟨I, ord, U, k, hU, hk⟩ := goodCover_refining T g R
  let a : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V :=
    { map := ⟨f, fun x hx => False.elim (Set.notMem_empty x hx)⟩
      index := fun i => (k i).1
      mapsTo := fun i _ hx => (hk i hx).1 }
  exact ⟨I, ord, U, a, fun i => (k i).2, hU, rfl, fun i _ hx => (hk i hx).2⟩

section TangentPullback

variable {m d : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : SmoothManifold (m + 1) .euclidean Y} {T : SmoothManifold d .euclidean X}
  {f : X → Y} (hf : IsSmoothMap T S f)

/-- The first stage is formed from the metric and the canonical tangent
bundle, with its original smooth structure and total-space topology. -/
private def tangentStage (S : SmoothManifold (m + 1) .euclidean Y)
    (g : RiemannianMetric S) : Specs.Geo0702.Spin.FlagBundle.Stage.{u,u} (m + 1) where
  Base := Y
  topology := inferInstance
  dim := m + 1
  manifold := S
  riemannian := g
  Fiber := SmoothManifolds.TangentData.TangentSpace S
  addCommGroup := inferInstance
  module := inferInstance
  totalTopology := (tangentRealization S).space.topology
  Index := TangentIndex S
  bundle := tangentBundle S
  metric := g

/-- The pulled-back orientation has exactly the same orientation on each
original tangent fiber, witnessed by pulling back local positive frames. -/
private def pullOrientation (o : BundleOrientation (tangentBundle S))
    (P : PullbackBundle (tangentBundle S) T f) :
    letI := P.space.topology; BundleOrientation P.space.bundle := by
  letI := P.space.topology
  refine ⟨fun x => o.fiber (f x), ?_⟩
  intro x
  obtain ⟨U, hU, hx, b, hb⟩ := o.local_positive (f x)
  let hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).1)
  refine ⟨f ⁻¹' U, hU.preimage hc, hx,
    P202.Geometry.PullbackConnections.pullFrame (tangentBundle S) f hf P hU b, ?_⟩
  exact fun q => hb ⟨f q.val, q.property⟩

private def tangentMetricBundleMap
    (g : RiemannianMetric S) (f₀ : C(X, Y)) (he : (f₀ : X → Y) = f)
    (P : PullbackBundle (tangentBundle S) T f)
    (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g) :
    letI := P.space.topology
    ∀ B' : MetricBundle.UnderlyingMetricBundle P.space.bundle
      (P202.Geometry.GaussWeingarten.pullbackMetric g hf P),
      MetricBundleMap B'.val B.val f₀ := by
  subst f
  letI := P.space.topology
  intro B'
  refine ⟨fun _ => LinearEquiv.refl _ _, ?_, ?_⟩
  · intro x a b
    change B.val.metric (f₀ x) a b = B'.val.metric x a b
    rw [B.property.2, B'.property.2]
    rfl
  · exact continuous_iff_continuousAt.mpr (fun p => (P.canonical_smooth p).1)

end TangentPullback

section PrincipalChartPullback

variable {n d r : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : SmoothManifold n .euclidean Y} {T : SmoothManifold d .euclidean X}
  {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {V : SmoothVectorBundle S r ι E} {g : SmoothFiberMetric V}
  {f : X → Y} (hf : IsSmoothMap T S f) (hc : Continuous f)
  {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (MatrixGroup.dim r) .euclidean G} {H : LieGroupStructure L}
  {mat : G → MatrixGroup.Mat r} {carrier : FrameTotal g → Prop}

include hf in
private theorem pulled_principal_chart_frame
    (F : FramePrincipal mat g carrier L H) (P : PullbackBundle V T f) :
    letI := P.space.topology
    letI := F.topology
    ∀ b ∈ (pullback F.bundle.toPrincipalBundle f hc).charts,
      ∃ b₀ : LocalFrame P.space.bundle b.baseSet b.isOpen_baseSet,
        ∀ (x : b.baseSet) (v : Euclidean r),
          HEq (((Specs.Geo0702.Core.Principal.PrincipalChart.section b x).val.2).val.2.val v)
            ((b₀.basis x).equivFun.symm v) := by
  let := P.space.topology
  let := F.topology
  intro b hb
  change b ∈ (pullbackChart F.bundle.toPrincipalBundle f hc) '' F.bundle.toPrincipalBundle.charts at hb
  rcases hb with ⟨base, hbase, rfl⟩
  obtain ⟨frame, hframe⟩ := F.local_frames base hbase
  refine ⟨P202.Geometry.PullbackConnections.pullFrame V f hf P base.isOpen_baseSet frame, ?_⟩
  exact fun x v => hframe ⟨f x.val, x.property⟩ v

end PrincipalChartPullback

section TangentFramePullback

open private pullFrameFiber pullFrameFiber_eq pullFrameFiber_apply
  transportChart transportPrincipal transportIso from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private smooth_pullback_bundle bundleCover bundleCharts transportBundle
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Core.PrincipalGluing (Charts)

open scoped Matrix

private def soMatrix {r : ℕ} (h : ULift.{u} (MatrixGroup.SO r)) : MatrixGroup.Mat r := h.down.val

/-- Realize the principal pullback on the actual positive frames of the
pulled-back vector bundle. The smooth charts are the transported pullback
charts, so their sections come from the pulled-back original local frames. -/
private theorem transported_pulledFramePrincipal
    {n d r : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean Y} {T : SmoothManifold d .euclidean X}
    {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {V : SmoothVectorBundle S r ι E} {g : SmoothFiberMetric V}
    {f : X → Y} (hf : IsSmoothMap T S f) (hc : Continuous f)
    {o : BundleOrientation V}
    {L : SmoothManifold (MatrixGroup.dim r) .euclidean (ULift.{u} (MatrixGroup.SO r))}
    {H : LieGroupStructure L}
    (F : FramePrincipal soMatrix g (IsPositiveFrame o) L H) (P : PullbackBundle V T f) :
    letI := P.space.topology
    letI := F.topology
    ∀ (gp : SmoothFiberMetric P.space.bundle) (op : BundleOrientation P.space.bundle),
      gp.form = (fun x => g.form (f x)) →
      op.fiber = (fun x => o.fiber (f x)) →
    ∀ (B : SmoothPrincipalBundle T L H (PullbackTotal F.bundle.toPrincipalBundle f)),
      B.toPrincipalBundle = pullback F.bundle.toPrincipalBundle f hc →
    ∃ F' : FramePrincipal soMatrix gp (IsPositiveFrame op) L H,
      letI := F'.topology
      Nonempty (PrincipalIso (pullback F.bundle.toPrincipalBundle f hc) F'.bundle.toPrincipalBundle) := by
  let := P.space.topology
  let := F.topology
  intro gp op hg ho B hB
  obtain ⟨form, symm, pos, smooth⟩ := gp
  obtain ⟨orient, loc⟩ := op
  change form = (fun x => g.form (f x)) at hg
  change orient = (fun x => o.fiber (f x)) at ho
  subst form
  subst orient
  let gp : SmoothFiberMetric P.space.bundle := ⟨fun x => g.form (f x), symm, pos, smooth⟩
  let op : BundleOrientation P.space.bundle := ⟨fun x => o.fiber (f x), loc⟩
  let Q := {q : FrameTotal gp // IsPositiveFrame op q}
  let C := pullback F.bundle.toPrincipalBundle f hc
  let equiv : PullbackTotal F.bundle.toPrincipalBundle f ≃ Q :=
    { toFun := fun p =>
        let v := pullFrameFiber (carrier := IsPositiveFrame o) (f p.val.1) p.val.2
          (p.property.trans (F.projection p.val.2))
        ⟨⟨p.val.1, v.val⟩, v.property⟩
      invFun := fun q => ⟨⟨q.val.1, ⟨⟨f q.val.1, q.val.2⟩, q.property⟩⟩,
        (F.projection ⟨⟨f q.val.1, q.val.2⟩, q.property⟩).symm⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (pullFrameFiber_eq _ _ _))
      right_inv := by rintro ⟨⟨x, e⟩, he⟩; rfl }
  let t : TopologicalSpace Q := TopologicalSpace.induced equiv.symm inferInstance
  let := t
  let h : PullbackTotal F.bundle.toPrincipalBundle f ≃ₜ Q :=
    (equiv.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  have eval (p : PullbackTotal F.bundle.toPrincipalBundle f) (v : Euclidean r) :
      HEq ((h p).val.2.val v) (p.val.2.val.2.val v) :=
    pullFrameFiber_apply _ _ _ _
  let D := transportPrincipal B.toPrincipalBundle h
  let iso := transportIso B.toPrincipalBundle h
  let A := bundleCharts B.toPrincipalBundle
  let A' : Charts (bundleCover B.toPrincipalBundle) D :=
    { chart := fun i => transportChart h (A.chart i)
      mem_charts := fun i => ⟨A.chart i, A.mem_charts i, rfl⟩
      baseSet_eq := fun i => A.baseSet_eq i }
  have allCharts : D.charts = range A'.chart := by
    ext c
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact A'.mem_charts i
  have hchart : ∀ i x v, iso.toHomeomorph (A.point i x v) = A'.point i x v := by
    intro i x v
    rfl
  let D' := transportBundle B A A' allCharts iso hchart
  have hProj (p : Q) : D'.proj p = p.val.1 := by
    change B.proj (h.symm p) = p.val.1
    change B.toPrincipalBundle.proj (h.symm p) = p.val.1
    rw [hB]
    exact congrArg (fun q : Q => q.val.1) (h.apply_symm_apply p)
  refine ⟨⟨t, D', hProj, ?_, ?_⟩, ⟨?_⟩⟩
  · intro p a v
    apply eq_of_heq
    apply (cast_heq _ _).trans
    change HEq ((h (B.action.act (h.symm p) a)).val.2.val v)
      (p.val.2.val (soMatrix a *ᵥ v))
    let p₀ := h.symm p
    have he : B.action.act p₀ a = C.action.act p₀ a := by
      change B.toPrincipalBundle.action.act p₀ a = _
      rw [hB]
    rw [he]
    have ha := F.action p₀.val.2 a v
    have heq := (cast_heq _ _).symm.trans (heq_of_eq ha)
    have hp := eval p₀ (soMatrix a *ᵥ v)
    rw [show h p₀ = p from h.apply_symm_apply p] at hp
    exact (eval (C.action.act p₀ a) v).trans (heq.trans hp.symm)
  · intro c hc'
    change c ∈ (transportChart (C := B.toPrincipalBundle) h) '' B.toPrincipalBundle.charts at hc'
    rcases hc' with ⟨b, hb, rfl⟩
    let HasFrames (R : PrincipalBundle (ULift.{u} (MatrixGroup.SO r)) X
        (PullbackTotal F.bundle.toPrincipalBundle f)) : Prop :=
      ∀ b ∈ R.charts, ∃ b₀ : LocalFrame P.space.bundle b.baseSet b.isOpen_baseSet,
        ∀ x v, HEq (((Specs.Geo0702.Core.Principal.PrincipalChart.section b x).val.2).val.2.val v)
          ((b₀.basis x).equivFun.symm v)
    have hC : HasFrames C :=
      pulled_principal_chart_frame hf hc F P
    have hLocal : HasFrames B.toPrincipalBundle := hB.symm ▸ hC
    obtain ⟨frame, hframe⟩ := hLocal b hb
    refine ⟨frame, ?_⟩
    intro x v
    change HEq ((h (Specs.Geo0702.Core.Principal.PrincipalChart.section b x)).val.2.val v) ((frame.basis x).equivFun.symm v)
    exact (eval (Specs.Geo0702.Core.Principal.PrincipalChart.section b x) v).trans (hframe x v)
  · change PrincipalIso C D
    exact Eq.mp (congrArg (fun B₀ => PrincipalIso B₀ D) hB) iso

variable {m d : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : SmoothManifold (m + 1) .euclidean Y} {T : SmoothManifold d .euclidean X}
  {f : X → Y} (hf : IsSmoothMap T S f) (hc : Continuous f)
  (g : RiemannianMetric S) (o : BundleOrientation (tangentBundle S))
  {L : SmoothManifold (MatrixGroup.dim (m + 1)) .euclidean
    (ULift.{u} (MatrixGroup.SO (m + 1)))} {H : LieGroupStructure L}

private theorem exists_pulledFramePrincipal
    (F : FramePrincipal soMatrix g (IsPositiveFrame o) L H)
    (P : PullbackBundle (tangentBundle S) T f) :
    letI := P.space.topology
    letI := F.topology
    ∃ F' : FramePrincipal soMatrix (P202.Geometry.GaussWeingarten.pullbackMetric g hf P)
        (IsPositiveFrame (pullOrientation hf o P)) L H,
      letI := F'.topology
      Nonempty (PrincipalIso (pullback F.bundle.toPrincipalBundle f hc) F'.bundle.toPrincipalBundle) := by
  let := F.topology
  let pulled := smooth_pullback_bundle F.bundle f hc hf
  exact transported_pulledFramePrincipal (V := tangentBundle S) hf hc F P
    (P202.Geometry.GaussWeingarten.pullbackMetric g hf P) (pullOrientation hf o P)
    rfl rfl pulled.bundle pulled.underlying

end TangentFramePullback

/-- The coefficient relating two unit vectors of the same real line
is their metric pairing, and its absolute value is one. -/
private theorem line_unit_transition {V : Type u} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) {L : Submodule ℝ V}
    (hL : Module.finrank ℝ L = 1) (x y : L)
    (hx : g x.val x.val = 1) (hy : g y.val y.val = 1) :
    (g x.val y.val) • x.val = y.val ∧ |g x.val y.val| = 1 := by
  have hne : x ≠ 0 := by
    intro h
    have hx₀ : x.val = 0 := congrArg Subtype.val h
    simp [hx₀] at hx
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hL hne y
  have hv : c • x.val = y.val := congrArg Subtype.val hc
  have hp : g x.val y.val = c := by rw [← hv, map_smul, hx, smul_eq_mul, mul_one]
  refine ⟨hp ▸ hv, ?_⟩
  rw [hp]
  have hs : c * c = 1 := by
    simpa only [← hv, map_smul, LinearMap.smul_apply, hx, smul_eq_mul, mul_one] using hy
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  exact mul_self_eq_mul_self_iff.mp (show c * c = (1 : ℝ) * 1 by simpa using hs)

/-- Local unit sections of the actual line subbundles give the line
transition functions consumed by the split obstruction formula. -/
private def lineSplittingOfUnitFrames {X : Type u} [TopologicalSpace X]
    {m : ℕ} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    {ι : Type v} {I : Type z} (B : MetricBundle m ι E)
    (U : OpenCover (TopCat.of X) I)
    (L : Fin (m + 1) → (x : X) → Submodule ℝ (E x))
    (s : ∀ a i (x : U.sets i), L a x.val)
    (hunit : ∀ a i x, B.metric x.val (s a i x).val (s a i x).val = 1)
    (hcont : ∀ a i, Continuous (fun x : U.sets i =>
      (TotalSpace.mk x.val (s a i x).val : TotalSpace (Euclidean (m + 1)) E)))
    (hpair : ∀ a i j, Continuous (fun x : ↥(U.sets i ∩ U.sets j) =>
      B.metric x.val (s a i ⟨x.val, x.property.1⟩).val (s a j ⟨x.val, x.property.2⟩).val))
    (hrank : ∀ a x, Module.finrank ℝ (L a x) = 1)
    (hortho : ∀ a b, a ≠ b → ∀ x (v : L a x) (w : L b x), B.metric x v.val w.val = 0)
    (hspan : ∀ x, (⨆ a, L a x) = ⊤) :
    Specs.Geo0702.Spin.SplitClasses.LineSplitting B I := by
  classical
  let sign (a : Fin (m + 1)) (i j : I) (x : ↥(U.sets i ∩ U.sets j)) :
      Specs.Geo0702.Spin.Lines.Sign :=
    ⟨B.metric x.val (s a i ⟨x.val, x.property.1⟩).val (s a j ⟨x.val, x.property.2⟩).val, by
      rw [Metric.mem_sphere, dist_zero_right, Real.norm_eq_abs]
      exact (line_unit_transition (B.metric x.val) (hrank a x.val)
        (s a i ⟨x.val, x.property.1⟩) (s a j ⟨x.val, x.property.2⟩)
        (hunit a i ⟨x.val, x.property.1⟩) (hunit a j ⟨x.val, x.property.2⟩)).2⟩
  let changeSign (a : Fin (m + 1)) (i j : I) (x : X) : Specs.Geo0702.Spin.Lines.Sign :=
    if h : x ∈ U.sets i ∩ U.sets j then sign a i j ⟨x, h⟩ else 1
  have hscalar (a : Fin (m + 1)) (i j : I) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
      (changeSign a i j x : ℝ) = B.metric x (s a i ⟨x, hi⟩).val (s a j ⟨x, hj⟩).val := by
    simp only [changeSign, dite_eq_left (show x ∈ U.sets i ∩ U.sets j from ⟨hi, hj⟩)]
    rfl
  have hchange (a : Fin (m + 1)) (i j : I) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
      (changeSign a i j x : ℝ) • (s a i ⟨x, hi⟩).val = (s a j ⟨x, hj⟩).val := by
    rw [hscalar a i j x hi hj]
    exact (line_unit_transition (B.metric x) (hrank a x)
      (s a i ⟨x, hi⟩) (s a j ⟨x, hj⟩) (hunit a i ⟨x, hi⟩) (hunit a j ⟨x, hj⟩)).1
  refine {
    line := fun a => {
      baseSet := U.sets
      isOpen_baseSet := U.isOpen
      covers := U.covers
      g := changeSign a
      continuousOn_g := ?_
      self := ?_
      comp := ?_ }
    frame := fun a i x => (s a i x).val
    unit := hunit
    continuous_frame := hcont
    change_frame := fun a i j x hi hj => (hchange a i j x hi hj).symm
    orthogonal := fun a b hab i j x hi hj => hortho a b hab x (s a i ⟨x, hi⟩) (s b j ⟨x, hj⟩)
    spans := ?_ }
  · rename_i a
    intro i j
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((hpair a i j).subtype_mk (fun x => (sign a i j x).property)).congr
      (fun x => by change sign a i j x = changeSign a i j x.val; simp only [changeSign, dite_eq_left x.property])
  · rename_i a
    intro i x hi
    apply Subtype.ext
    rw [hscalar _ i i x hi hi, hunit _ i ⟨x, hi⟩]
    rfl
  · rename_i a
    intro i j k x hi hj hk
    apply Subtype.ext
    change (changeSign _ i j x : ℝ) * (changeSign _ j k x : ℝ) = (changeSign _ i k x : ℝ)
    rw [hscalar _ i j x hi hj, hscalar _ i k x hi hk, ← hchange _ j k x hj hk,
      map_smul, smul_eq_mul, mul_comm]
  · intro x i hi
    apply top_unique
    rw [← hspan x]
    apply iSup_le
    intro a
    have hn : (s a (i a) ⟨x, hi a⟩).val ≠ 0 := by
      intro h
      have hu := hunit a (i a) ⟨x, hi a⟩
      simp [h] at hu
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (hrank a x)
      (s a (i a) ⟨x, hi a⟩).property hn]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨a, rfl⟩)

section ContinuousFiberOperations

variable {X : Type u} [TopologicalSpace X] {m : ℕ} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  {ι : Type v} (B : MetricBundle m ι E)
  {A : Type z} [TopologicalSpace A] {f : A → X} (hf : Continuous f)
  {s t : ∀ a, E (f a)}
include B hf

private theorem continuous_pairing
    (hs : Continuous (fun a => (⟨f a, s a⟩ : TotalSpace (Euclidean (m + 1)) E)))
    (ht : Continuous (fun a => (⟨f a, t a⟩ : TotalSpace (Euclidean (m + 1)) E))) :
    Continuous (fun a => B.metric (f a) (s a) (t a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨i, hi⟩ := B.covers (f a)
  let c := B.chart i
  let W := f ⁻¹' c.baseSet
  have hW : IsOpen W := c.open_baseSet.preimage hf
  have h : ContinuousOn (fun b => B.metric (f b) (s b) (t b)) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    let base (x : W) : c.baseSet := ⟨f x.val, x.property⟩
    let vs (x : W) : TotalSpace (Euclidean (m + 1)) E := ⟨f x.val, s x.val⟩
    let vt (x : W) : TotalSpace (Euclidean (m + 1)) E := ⟨f x.val, t x.val⟩
    have hbase : Continuous base := (hf.comp continuous_subtype_val).subtype_mk _
    have hvs := (c.continuousOn.comp_continuous (hs.comp continuous_subtype_val)
      (fun x : W => c.mem_source.mpr x.property)).snd
    have hvt := (c.continuousOn.comp_continuous (ht.comp continuous_subtype_val)
      (fun x : W => c.mem_source.mpr x.property)).snd
    apply ((B.continuousMetric i).comp (hbase.prodMk (hvs.prodMk hvt))).congr
    intro x
    change B.metric (f x.val) (c.symm (f x.val) (c (vs x)).2)
      (c.symm (f x.val) (c (vt x)).2) = _
    rw [c.symm_apply_apply_mk x.property, c.symm_apply_apply_mk x.property]
    rfl
  exact (h a hi).continuousAt (hW.mem_nhds hi)

private theorem continuous_fiber_smul
    (hs : Continuous (fun a => (⟨f a, s a⟩ : TotalSpace (Euclidean (m + 1)) E)))
    {k : A → ℝ} (hk : Continuous k) :
    Continuous (fun a => (⟨f a, k a • s a⟩ : TotalSpace (Euclidean (m + 1)) E)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨i, hi⟩ := B.covers (f a)
  let c := B.chart i
  let : c.IsLinear ℝ := B.linear i
  let W := f ⁻¹' c.baseSet
  have hW : IsOpen W := c.open_baseSet.preimage hf
  have h : ContinuousOn (fun b => (⟨f b, k b • s b⟩ : TotalSpace (Euclidean (m + 1)) E)) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    let base (x : W) : c.baseSet := ⟨f x.val, x.property⟩
    let vs (x : W) : TotalSpace (Euclidean (m + 1)) E := ⟨f x.val, s x.val⟩
    let e := c.preimageHomeomorph (Subset.rfl (s := c.baseSet))
    have hbase : Continuous base := (hf.comp continuous_subtype_val).subtype_mk _
    have hvs := (c.continuousOn.comp_continuous (hs.comp continuous_subtype_val)
      (fun x : W => c.mem_source.mpr x.property)).snd
    have hc : Continuous (fun x : W => k x.val • (c (vs x)).2) :=
      (hk.comp continuous_subtype_val).smul hvs
    apply (continuous_subtype_val.comp (e.symm.continuous.comp (hbase.prodMk hc))).congr
    intro x
    change (e.symm (base x, k x.val • (c (vs x)).2)).val = _
    rw [Trivialization.preimageHomeomorph_symm_apply]
    change c.toOpenPartialHomeomorph.symm (f x.val, k x.val • (c (vs x)).2) = _
    rw [← c.mk_symm x.property]
    rw [← c.coe_symmₗ (R := ℝ) x.property, map_smul, c.coe_symmₗ (R := ℝ) x.property,
      c.symm_apply_apply_mk x.property]
    rfl
  exact (h a hi).continuousAt (hW.mem_nhds hi)

end ContinuousFiberOperations

section LocalLineFrames

open SmoothManifolds.ConstantRankData

variable {X : Type u} [TopologicalSpace X] {d m : ℕ}
  {T : SmoothManifold d .euclidean X} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  {ι : Type v} {V : SmoothVectorBundle T (m + 1) ι E}
  (B : MetricBundle m ι E)

private theorem localUnitSection (K : (x : X) → Submodule ℝ (E x))
    (hK : IsSmoothSubbundle V 1 K) (x : X) :
    ∃ (U : Set X) (_ : IsOpen U) (_ : x ∈ U) (s : (y : U) → K y.val),
      (∀ y : U, B.metric y.val (s y).val (s y).val = 1) ∧
      Continuous (fun y : U => (⟨y.val, (s y).val⟩ : TotalSpace (Euclidean (m + 1)) E)) := by
  obtain ⟨_, U, ho, hx, b, hb⟩ := hK x
  let s (y : U) : K y.val := ⟨b.section_ 0 y, by
    apply (hb y _).mpr
    intro j hj
    rw [← b.basis_eq]
    simp [Module.Basis.equivFun_self, show 0 ≠ j by
      intro e
      subst j
      simp at hj]⟩
  have hn (y : U) : (s y).val ≠ 0 := by
    change b.section_ 0 y ≠ 0
    rw [← b.basis_eq]
    exact (b.basis y).ne_zero _
  have hs : Continuous (fun y : U =>
      (⟨y.val, (s y).val⟩ : TotalSpace (Euclidean (m + 1)) E)) :=
    continuous_iff_continuousAt.mpr fun y => (b.smooth 0 y).1
  let len (y : U) := √(B.metric y.val (s y).val (s y).val)
  have hp (y : U) : 0 < len y := Real.sqrt_pos.2 (B.positive y.val _ (hn y))
  have hlen : Continuous len := (continuous_pairing B continuous_subtype_val hs hs).sqrt
  refine ⟨U, ho, hx, fun y => (len y)⁻¹ • s y, ?_,
    continuous_fiber_smul B continuous_subtype_val hs (hlen.inv₀ fun y => (hp y).ne')⟩
  intro y
  change B.metric y.val ((len y)⁻¹ • (s y).val) ((len y)⁻¹ • (s y).val) = 1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, show len y ^ 2 = B.metric y.val (s y).val (s y).val from
    Real.sq_sqrt (B.positive y.val _ (hn y)).le]
  exact inv_mul_cancel₀ (B.positive y.val _ (hn y)).ne'

/-- The domains support simultaneous unit sections of all the line summands. -/
private theorem lineSplittingOfSubbundles
    (K : Fin (m + 1) → (x : X) → Submodule ℝ (E x))
    (hK : ∀ a, IsSmoothSubbundle V 1 (K a))
    (hrank : ∀ a x, Module.finrank ℝ (K a x) = 1)
    (hortho : ∀ a b, a ≠ b → ∀ x (v : K a x) (w : K b x), B.metric x v.val w.val = 0)
    (hspan : ∀ x, (⨆ a, K a x) = ⊤) :
    ∃ (W : OpenCover (TopCat.of X) X) (D : Specs.Geo0702.Spin.SplitClasses.LineSplitting B X),
      ∀ a i, (D.line a).baseSet i = W.sets i := by
  classical
  choose U ho hx s hs using fun (a : Fin (m + 1)) (x : X) =>
    localUnitSection B (K a) (hK a) x
  let W : OpenCover (TopCat.of X) X :=
    ⟨fun x => ⋂ a, U a x, fun x => isOpen_iInter_of_finite (fun a => ho a x),
      fun x => ⟨x, mem_iInter.mpr (fun a => hx a x)⟩⟩
  let incl (a : Fin (m + 1)) (i : X) (x : W.sets i) : U a i :=
    ⟨x.val, mem_iInter.mp x.property a⟩
  have hinc (a : Fin (m + 1)) (i : X) : Continuous (incl a i) :=
    continuous_subtype_val.subtype_mk _
  let t (a : Fin (m + 1)) (i : X) (x : W.sets i) : K a x.val := s a i (incl a i x)
  have hu (a : Fin (m + 1)) (i : X) (x : W.sets i) :
      B.metric x.val (t a i x).val (t a i x).val = 1 := (hs a i).1 (incl a i x)
  have hc (a : Fin (m + 1)) (i : X) : Continuous (fun x : W.sets i =>
      (⟨x.val, (t a i x).val⟩ : TotalSpace (Euclidean (m + 1)) E)) :=
    (hs a i).2.comp (hinc a i)
  have hp (a : Fin (m + 1)) (i j : X) : Continuous (fun x : ↥(W.sets i ∩ W.sets j) =>
      B.metric x.val (t a i ⟨x.val, x.property.1⟩).val (t a j ⟨x.val, x.property.2⟩).val) :=
    continuous_pairing B continuous_subtype_val
      ((hc a i).comp (continuous_subtype_val.subtype_mk _))
      ((hc a j).comp (continuous_subtype_val.subtype_mk _))
  exact ⟨W, lineSplittingOfUnitFrames B W K t hu hc hp hrank hortho hspan, fun _ _ => rfl⟩

end LocalLineFrames

/-- The split calculation applied to the metric bundle and positive frames
on the flag space. Its line principal bundles come from the sign transitions. -/
private theorem obstruction_of_lineSplitting
    (hsplit : Specs.Geo0702.Spin.SplitObstruction.SplitSpinObstruction.{u,v,z})
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {d m : ℕ} {T : SmoothManifold d .euclidean Y}
    {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    {V : SmoothVectorBundle T (m + 1) ι E} (g : SmoothFiberMetric V)
    (B : MetricBundle.UnderlyingMetricBundle V g)
    {I : Type z} (S : Specs.Geo0702.Spin.SplitClasses.LineSplitting B.val I)
    (o : BundleOrientation V)
    {L : SmoothManifold (MatrixGroup.dim (m + 1)) .euclidean
      (ULift.{u} (MatrixGroup.SO (m + 1)))} {H : LieGroupStructure L}
    (F : FramePrincipal (fun h : ULift.{u} (MatrixGroup.SO (m + 1)) =>
      (h.down : MatrixGroup.Mat (m + 1))) g (IsPositiveFrame o) L H)
    (hr : 2 ≤ m + 1) (e : Geo0702.SpinActionSpec.SO (m + 1) ≃* MatrixGroup.SO (m + 1))
    (he : IsFrameEquiv e) (q : CentralDoubleCover (liftedSpinCover.{u} hr e))
    {α : Type u} [LinearOrder α] (U : OpenCover (TopCat.of Y) α) (hU : GoodCover U)
    (c : SingularClass Y) :
    letI := F.topology
    IsObstruction q F.bundle.toPrincipalBundle U c → c = w B.val 2 (by decide) hr := by
  let D (i : Fin (m + 1)) :=
    Geo0702.Spin.Lines.realizeFrames (Specs.Geo0702.Spin.Lines.liftTransitions (S.line i))
  obtain ⟨μ⟩ := P202.CupProduct.cohomologyRing.{0,u} (ZMod 2)
  intro hc
  exact (hsplit g B S (fun i => (D i).val) (fun i => (D i).property)
    o F hr e he q U hU μ c hc).2

/-- The comparison of singular classes after pullback along an injective map
on degree-two cohomology. The two bundle maps are the metric and frame
comparisons over the same subordinate map. -/
private theorem descend_obstruction
    {X Y P P' G H : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    [TopologicalSpace P] [TopologicalSpace P']
    [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    {κ : G →* H} (q : CentralDoubleCover κ)
    (C : PrincipalBundle H Y P) (C' : PrincipalBundle H X P')
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    {U : OpenCover (TopCat.of X) I} {V : OpenCover (TopCat.of Y) J}
    (hU : GoodCover U) (hV : GoodCover V)
    (f : Subordinate (P := AbsolutePair (TopCat.of X)) (Q := AbsolutePair (TopCat.of Y)) U V)
    (e : PrincipalIso (pullback C f.map.map f.map.map.hom.continuous) C')
    {r : ℕ} (hr : 2 ≤ r + 1)
    {ι : Type v} {ι' : Type z} {E : Y → Type u} {E' : X → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
    [TopologicalSpace (TotalSpace (Euclidean (r + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (r + 1)) E')]
    (B : MetricBundle r ι E) (B' : MetricBundle r ι' E')
    (g : MetricBundleMap B' B f.map.map.hom)
    (hinj : Function.Injective (hPullback (ZMod 2) f.map.map 2))
    {c : SingularClass Y} (hc : IsObstruction q C V c)
    (hsplit : ∀ c' : SingularClass X, IsObstruction q C' U c' → c' = w B' 2 (by decide) hr) :
    c = w B 2 (by decide) hr := by
  obtain ⟨c₀, hc₀, _⟩ := Geo0702.DoubleObstruction.obstruction q (pullback C f.map.map f.map.map.hom.continuous) U hU
  obtain ⟨c₁, hc₁, _⟩ := Geo0702.DoubleObstruction.obstruction q C' U hU
  apply hinj
  calc
    hPullback (ZMod 2) f.map.map 2 c = c₀ :=
      Geo0702.DoubleObstruction.naturality q C hU hV f c c₀ hc hc₀
    _ = c₁ := Geo0702.DoubleObstruction.isoInvariant q e U hU c₀ c₁ hc₀ hc₁
    _ = w B' 2 (by decide) hr := hsplit c₁ hc₁
    _ = hPullback (ZMod 2) f.map.map 2 (w B 2 (by decide) hr) :=
      Geo0702.Spin.StiefelWhitney.pullbackNatural B' B f.map.map.hom U V g hU hV 2 (by decide) hr

open private spinTopologicalGroup from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

/-- The flag splitting and split obstruction formula imply the obstruction
identity for the original tangent bundle. -/
theorem spinObstruction_conditional
    (hflag : Specs.Geo0702.Spin.FlagBundle.HasFlagBundle.{u,u})
    (hsplit : Specs.Geo0702.Spin.SplitObstruction.SplitSpinObstruction.{u,u,u}) :
    Specs.Geo0702.Spin.SpinObstruction.SpinObstruction.{u} := by
  intro m Y tY S g o B L H F hr e he q J ord UV hUV c hc
  cases m with
  | zero => omega
  | succ m =>
    let := S.topologicalManifold.hausdorff
    let := S.topologicalManifold.secondCountable
    let := SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
    let : MetrizableSpace Y := inferInstance
    let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
    let := spinTopologicalGroup hr
    let : IsTopologicalGroup (ULift.{u} (Geo0702.CliffordSpec.SpinGroup (m + 1 + 1))) :=
      inferInstance
    let A := tangentStage S g
    obtain ⟨X, f, d, T, gt, hf, K, _, _, hinj, hsmooth, hK⟩ :=
      hflag (m := m) A
    let P := P202.PullbackData.bundle (tangentBundle S) T f hf
    letI := P.space.topology
    let := T.topologicalManifold.hausdorff
    let := T.topologicalManifold.secondCountable
    let := SmoothManifolds.TopologicalManifold.regularSpace T.topologicalManifold
    let : MetrizableSpace X := inferInstance
    let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
    let gp := P202.Geometry.GaussWeingarten.pullbackMetric g hf P
    let B' := Geo0702.Spin.Projectivization.underlyingMetricBundle P.space.bundle gp
    have ho (a b : Fin (m + 1 + 1)) (hab : a ≠ b) (x : X) (v : K a x) (w : K b x) :
        B'.val.metric x v.val w.val = 0 := by
      rw [B'.property.2]
      exact (hK x).2.1 a b hab v w
    obtain ⟨W, D, _⟩ := lineSplittingOfSubbundles B'.val K hsmooth
      (fun a x => (hK x).1 a) ho (fun x => (hK x).2.2)
    obtain ⟨I, ordI, U, a, k, hU, ha, _⟩ := subordinate_goodCover T gt f UV W
    letI := F.topology
    obtain ⟨F', ⟨ep⟩⟩ := exists_pulledFramePrincipal (S := S) hf f.hom.continuous g o F P
    letI := F'.topology
    have ep' : PrincipalIso
        (pullback F.bundle.toPrincipalBundle a.map.map a.map.map.hom.continuous)
        F'.bundle.toPrincipalBundle := by
      rw [ha]
      exact ep
    have hmap : MetricBundleMap B'.val B.val a.map.map.hom :=
      tangentMetricBundleMap (S := S) hf g a.map.map.hom (congrArg (fun p : X ⟶ TopCat.of Y => p.hom.toFun) ha) P B B'
    have hInj : Function.Injective (hPullback (ZMod 2) a.map.map 2) := by
      rw [ha]
      exact hinj
    exact descend_obstruction q F.bundle.toPrincipalBundle F'.bundle.toPrincipalBundle
      hU hUV a ep' hr B.val B'.val hmap hInj hc
      (obstruction_of_lineSplitting hsplit gp B' D (pullOrientation hf o P)
        F' hr e he q U hU)

end Geo0702.Spin.SpinObstruction

universe v8_closure_297e5bb8f47fa1a3_u0
theorem _root_.«Geo0702».«Spin».«SpinObstruction».«spinObstruction» : _root_.«Specs».«Geo0702».«Spin».«SpinObstruction».«SpinObstruction».{v8_closure_297e5bb8f47fa1a3_u0} :=
  @_root_.«Geo0702».«Spin».«SpinObstruction».«spinObstruction_conditional».{v8_closure_297e5bb8f47fa1a3_u0} (@_root_.«Geo0702».«Spin».«FlagBundle».«exists_flagBundle».{v8_closure_297e5bb8f47fa1a3_u0, v8_closure_297e5bb8f47fa1a3_u0}) (@_root_.«Geo0702».«Spin».«SplitObstruction».«splitSpinObstruction».{v8_closure_297e5bb8f47fa1a3_u0, v8_closure_297e5bb8f47fa1a3_u0, v8_closure_297e5bb8f47fa1a3_u0})
