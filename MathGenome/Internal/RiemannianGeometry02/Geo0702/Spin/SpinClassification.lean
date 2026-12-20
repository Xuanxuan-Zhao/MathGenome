import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinClassification
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.D03CWSpin
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.MetricFrames
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmoothCoverLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinStructure
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SignBundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Twisting
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.Action.TransferInstance

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Spin.SpinClassification

open Set TopologicalSpace
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds (transportAtlas_subset_of_maps subset_maximalExtension
  manifoldContDiffAt_iff_oneChart LocalCoordinateExtension manifoldContDiffAt_comp)
open P202.MetricData P202.ConnectionData
open Geo0702.SpinStructureData Geo0702.DoubleObstruction.Spec
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.Twisting
open Specs.Geo0702.Spin.TopologicalSpin Specs.Geo0702.Spin.SignBundles
open Specs.Geo0702.Spin.OrientationClass (w1)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.CoverLift (SmoothLocalInverse)

universe u

local notation "coverHom" => Geo0702.SpinStructureData.SpinCover.hom

theorem metricComparison : Specs.Geo0702.Spin.SpinClassification.MetricComparison.{u} :=
  MetricFrames.tangentMetricFrameIso

open private atlasCompatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinStructure
open private cayleyAtlas_compatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private liftedSignDiscrete from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
open private spinCentralKernel from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.D03TopologicalSpin

private theorem transportedChart_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {d : ℕ} {A : SmoothManifold d .euclidean X} {B : SmoothManifold d .euclidean Y}
    (e : X ≃ₜ Y) (he : IsSmoothMap A B e) (hi : IsSmoothMap B A e.symm)
    {c : ModelChart d .euclidean X} (hc : c ∈ A.smoothStructure.val) :
    e.symm.toOpenPartialHomeomorph.trans c ∈ B.smoothStructure.val :=
  transportAtlas_subset_of_maps B.smoothStructure.property e he hi ⟨c, hc, rfl⟩

private theorem cover_localInverse {n : ℕ} {C : SpinCover n} (D : SmoothSpinCover.{u} C)
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {o : Specs.Geo0702.Spin.FrameTransport.TangentOrientation S}
    (F : OrientedFrames D g o) : SmoothLocalInverse D.manifold F.manifold (coverHom C) := by
  intro s
  let c := Homeomorph.ulift.toOpenPartialHomeomorph.trans (D.spin.chart s.down)
  let d := Homeomorph.ulift.toOpenPartialHomeomorph.trans
    (D.specialOrthogonal.chart ((coverHom C) s).down)
  have hc : c ∈ D.manifold.smoothStructure.val := by
    apply transportedChart_mem Homeomorph.ulift.symm D.up_smooth D.down_smooth
    rw [D.spin.maximal_eq]
    exact subset_maximalExtension
      (atlasCompatible D.spin.manifold D.spin.chart D.spin.center D.spin.maximal_eq) (mem_range_self _)
  have hd : d ∈ F.manifold.smoothStructure.val := by
    apply transportedChart_mem Homeomorph.ulift.symm F.up_smooth F.down_smooth
    rw [D.specialOrthogonal.maximal_eq]
    exact subset_maximalExtension (cayleyAtlas_compatible D.specialOrthogonal) (mem_range_self _)
  have hsource (x) (hx : x ∈ c.source) : (coverHom C) x ∈ d.source :=
    ⟨trivial, D.spin.cover_source s.down x.down hx.2⟩
  have hcoord (x) (hx : x ∈ c.source) : c x = d ((coverHom C) x) :=
    D.spin.cover_coord s.down x.down hx.2
  -- The cover agrees with the change between the two group charts.
  let e := c.trans d.symm
  have hin (x) (hx : x ∈ c.source) : x ∈ e.source := by
    refine ⟨hx, ?_⟩
    change c x ∈ d.target
    rw [hcoord x hx]
    exact d.map_source (hsource x hx)
  refine ⟨e, hin s ⟨trivial, D.spin.center s.down⟩, ?_, ?_⟩
  · intro x hx
    change d.symm (c x) = (coverHom C) x
    rw [hcoord x hx.1, d.left_inv (hsource x hx.1)]
  · intro y hy
    have hyd : y ∈ d.source := hy.1
    have hyc : e.symm y ∈ c.source := (e.map_target hy).1
    apply (manifoldContDiffAt_iff_oneChart _ _ _
      F.manifold.smoothStructure.property.1 D.manifold.smoothStructure.property.1 _ _).2
    refine ⟨e.continuousAt_symm hy, d, hd, c, hc, hyd, hyc, ?_⟩
    apply (LocalCoordinateExtension.self ⊤ (fun z => (d z).val) y).congr
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (congrArg Subtype.val (c.right_inv hz.2)).symm

private theorem cover_smooth {n : ℕ} {C : SpinCover n} (D : SmoothSpinCover.{u} C)
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {o : Specs.Geo0702.Spin.FrameTransport.TangentOrientation S}
    (F : OrientedFrames D g o) : IsSmoothMap D.manifold F.manifold (coverHom C) := by
  intro x
  exact manifoldContDiffAt_comp D.specialOrthogonal.manifold.smoothStructure.property.1.1
    (manifoldContDiffAt_comp D.spin.manifold.smoothStructure.property.1.1
      (D.down_smooth x) (D.cover_smooth x.down)) (F.up_smooth ((coverHom C) x).down)

private theorem smooth_signKernel {n : ℕ} {C : SpinCover n} (D : SmoothSpinCover.{u} C)
    (K : SmoothManifold 0 .euclidean Signs.{u}) (i : Signs.{u} →* Spin.{u} n)
    (hi : CentralKernel i (coverHom C)) : SmoothCentralKernel i (coverHom C) K D.manifold := by
  letI : DiscreteTopology Signs.{u} := liftedSignDiscrete
  refine ⟨hi, ?_, ?_⟩
  · intro x
    refine ⟨continuous_of_discreteTopology.continuousAt, ?_⟩
    intro c hc d hd hxc hxd
    refine ⟨univ, isOpen_univ, mem_univ _, fun _ => (d (i x)).val, contDiffOn_const, ?_⟩
    filter_upwards [(isOpen_discrete ({x} : Set Signs.{u})).mem_nhds (mem_singleton x)] with y hy
    rw [mem_singleton_iff.mp hy]
  · intro X _ j b V f hf x
    have hcont : Continuous f :=
      hi.embedded.isInducing.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun y => (hf y).1)
    refine ⟨hcont.continuousAt, ?_⟩
    intro c hc d hd hxc hxd
    refine ⟨univ, isOpen_univ, mem_univ _, fun _ => (d (f x)).val, contDiffOn_const, ?_⟩
    exact Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _

private theorem smooth_signRepresentatives {m : ℕ} {M I : Type u}
    [TopologicalSpace M] [LinearOrder I] (S : SmoothManifold m .euclidean M)
    (K : SmoothManifold 0 .euclidean Signs.{u}) (J : LieGroupStructure K)
    (W : P202Specs.SmallChainHomology.OpenCover (TopCat.of M) I)
    (hW : Geo0702.Augmentation.Spec.GoodCover W) (k : H1 M) :
    ∃ (E : Type u) (t : TopologicalSpace E), letI := t
      ∃ T : SmoothPrincipalBundle S K J E, w1 T.toPrincipalBundle = k := by
  classical
  obtain ⟨_, e, _, _, he⟩ := SignBundles.smoothPrincipalClassification S K J W hW
  obtain ⟨realize, _, _⟩ := LineBundles.smoothCorrespondence S K J
    (fun V hV f => Lines.signOverlapSmooth S K V hV f)
  obtain ⟨x, hx⟩ := e.surjective (Multiplicative.ofAdd k)
  induction x using Quot.ind with
  | _ T =>
    obtain ⟨E, t, B, hB⟩ := realize T
    letI := t
    let obj : Specs.Geo0702.Spin.LineBundles.SmoothPrincipalObject S K J := ⟨E, t, B⟩
    exact ⟨E, t, B, congrArg Multiplicative.toAdd ((he T obj hB).2.symm.trans hx)⟩

theorem classification : Specs.Geo0702.Spin.SpinClassification.Classification.{u} := by
  classical
  intro m M _ S g o C D F
  dsimp only
  letI := (tangentRealization S).space.topology
  letI := F.frames.topology
  let P := F.frames.bundle
  obtain ⟨q₀, _, _, _, _⟩ := TopologicalSpin.spinDoubleCover.{u} C
  refine ⟨⟨Projectivization.underlyingMetricBundle (tangentBundle S) g⟩, ?_, ?_⟩
  · intro Q _ L
    exact (CoverLift.doubleCover L.toMarkedLift q₀.evenlyCovered).2
  intro B
  obtain ⟨ι, U, _, _, _, _, _, _, _, hcount, _, _, _, _, _, _, f, h, _, hf, hh⟩ :=
    CWEquiv.existsNerveModel S g
  letI := hcount
  obtain ⟨emb⟩ := nonempty_embedding_nat ι
  letI := LinearOrder.lift' emb emb.injective
  obtain ⟨q, i, _, _, _, α, ord, W, hi, _, _, hW, _, _, hex, _, _, _, _, _, a, _, _, ha,
    _, hau, _, _, _, _, _⟩ :=
    CWSpin.classification S g o B F.frames C U f h hf hh
  letI := ord
  have hs := cover_smooth D F
  have hk := cover_localInverse D F
  let forget : SmoothMarkedIsoClass (coverHom C) P D.manifold D.group →
      MarkedIsoClass (coverHom C) P.toPrincipalBundle := Specs.Geo0702.Spin.SmoothCoverLift.forget
  have hforget : Function.Bijective forget := SmoothCoverLift.forgetBijective hs hk q.evenlyCovered
  constructor
  · refine ⟨?_, ?_⟩
    · rintro ⟨Q, t, ⟨L⟩⟩
      letI := t
      exact hex.mp ⟨Q, t, ⟨L.val.toMarkedLift, L.property⟩⟩
    · intro hz
      obtain ⟨Q, t, ⟨L⟩⟩ := hex.mpr hz
      letI := t
      obtain ⟨R, t', A, _⟩ := SmoothCoverLift.smoothModel hs hk q.evenlyCovered L.val
      letI := t'
      exact ⟨R, t', ⟨A, (CoverLift.doubleCover A.toMarkedLift q.evenlyCovered).2⟩⟩
  · intro _
    obtain ⟨K, ⟨J⟩⟩ := (LineBundles.standardFrameLieGroups.{u}).1
    have hker : CentralKernel i (coverHom C) := spinCentralKernel C q i hi
    -- Forgetting smoothness identifies the marked classes and their twists.
    let e := Equiv.ofBijective forget hforget
    letI := a
    let act := e.mulAction (M := Multiplicative (H1 M))
    refine ⟨q, i, K, J, act, hi, smooth_signRepresentatives S K J W hW, ?_, ?_, ?_⟩
    · intro Q E _ _ L T
      exact Twisting.smoothTwistBundle i (smooth_signKernel D K i hker) L T
    · intro Q E _ _ L T A hA
      apply hforget.injective
      change liftClass A.toMarkedLift =
        e (act.smul (Multiplicative.ofAdd (w1 T.toPrincipalBundle)) (smoothLiftClass L))
      change liftClass A.toMarkedLift =
        e (e.symm (a.smul (Multiplicative.ofAdd (w1 T.toPrincipalBundle)) (liftClass L.toMarkedLift)))
      rw [e.apply_symm_apply]
      exact ha L.toMarkedLift T.toPrincipalBundle A.toMarkedLift ⟨hA.1.1, hA.2⟩
    · intro x y
      obtain ⟨k, hxy, hu⟩ := hau (e x) (e y)
      refine ⟨k, e.symm_apply_eq.mpr hxy, ?_⟩
      intro l hl
      exact hu l (e.symm_apply_eq.mp hl)

end Geo0702.Spin.SpinClassification
