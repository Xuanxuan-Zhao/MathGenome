import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.TransverseTransport
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.LocalPrimitiveHomotopy
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Core
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussLemma
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LocalProduct
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PathReplacements
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.UniversalCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Geo0702.Holonomy.TransverseTransport

open Set Filter Function
open scoped Topology ContDiff unitInterval
open _root_.Geo0701.Specs.UniversalDeck (Total projection)
open P202Specs.Topology
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.PathIntegrationData _root_.SmoothManifolds.CoveringData
open _root_.Geo0702.BundleData (SmoothSubbundle)
open P202.ConnectionData
open Specs.Geo0702.Holonomy.TransverseTransport

universe u

variable {n k l : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold k .euclidean N}

/-- Smooth maps preserve the one-sided smooth extensions on every path piece. -/
theorem smoothOnInterval_map {f : N → M} (hf : IsSmoothMap T S f)
    {c : ℝ → N} {a b : ℝ} (hc : SmoothOnInterval T c a b) :
    SmoothOnInterval S (f ∘ c) a b := by
  have hcontinuous : Continuous f :=
    continuous_iff_continuousAt.mpr fun q => (hf q).1
  refine ⟨hc.1, hcontinuous.comp_continuousOn hc.2.1, ?_⟩
  intro t ht hab
  obtain ⟨hzero, hcont, hccharts⟩ := hc.2.2 t ht hab
  let D := curveParameterSet (sideAt a b t)
  let γ : ℝ → N := fun s => c (t + s)
  change γ 0 = c t at hzero
  have hγ : Tendsto γ (𝓝[D] 0) (𝓝 (c t)) := hzero ▸ hcont
  have hfγ : ContinuousWithinAt (f ∘ γ) D 0 :=
    (show ContinuousAt f (γ 0) from hzero.symm ▸ (hf (c t)).1).comp_continuousWithinAt hcont
  refine ⟨congrArg f hzero, hfγ, ?_⟩

  intro d hd hdt
  obtain ⟨e, he, het⟩ := T.smoothStructure.property.1.1 (c t)
  obtain ⟨U, hU, htU, G, hG, hGeq⟩ := (hf (c t)).2 e he d hd het hdt
  obtain ⟨W, hW, h0W, A, hA, hAeq⟩ := hccharts e he het
  have h0D : (0 : ℝ) ∈ D := by
    change 0 ∈ curveParameterSet (sideAt a b t)
    cases sideAt a b t <;> simp [curveParameterSet]
  have hA0 : A 0 = (e (c t)).val := by
    rw [← hzero]
    exact (hAeq.eq_of_nhdsWithin h0D).symm
  have hAU : A 0 ∈ U := hA0 ▸ htU
  refine ⟨W ∩ A ⁻¹' U, hA.continuousOn.isOpen_inter_preimage hW hU,
    ⟨h0W, hAU⟩, G ∘ A, hG.comp (hA.mono inter_subset_left) (fun _ hx => hx.2), ?_⟩
  filter_upwards [hAeq, hGeq.comp_tendsto hγ] with s hsa hsg
  exact hsg.symm.trans (congrArg G hsa)

theorem piecewiseSmoothOn_map {f : N → M} (hf : IsSmoothMap T S f)
    {c : ℝ → N} {a b : ℝ} (hc : PiecewiseSmoothOn T c a b) :
    PiecewiseSmoothOn S (f ∘ c) a b := by
  obtain ⟨hab, hcont, s, hs⟩ := hc
  have hcontinuous : Continuous f :=
    continuous_iff_continuousAt.mpr fun q => (hf q).1
  exact ⟨hab, hcontinuous.comp_continuousOn hcont, s,
    fun j hj => smoothOnInterval_map hf (hs j hj)⟩

/-- Give a path on the leaf its ambient trace without changing its parameter. -/
def imagePath {f : N → M} (hf : IsSmoothMap T S f) {a b : ℝ} {x y : N}
    (α : BasedPath T a b x y) : BasedPath S a b (f x) (f y) :=
  ⟨⟨α.val.ordered, f ∘ α.val.toFun, piecewiseSmoothOn_map hf α.val.piecewiseSmooth⟩,
    congrArg f α.property.1, congrArg f α.property.2⟩

theorem imagePath_spec {f : N → M} (hf : IsSmoothMap T S f) {a b : ℝ} {x y : N}
    (α : BasedPath T a b x y) : IsImagePath f α (imagePath hf α) :=
  fun _ => rfl

theorem eq_imagePath {f : N → M} (hf : IsSmoothMap T S f) {a b : ℝ} {x y : N}
    (α : BasedPath T a b x y) (γ : BasedPath S a b (f x) (f y)) (h : IsImagePath f α γ) :
    γ = imagePath hf α :=
  Subtype.ext (PiecewiseSmoothPath.ext h)

/-- For the trivial subgroup the extra quotient on each endpoint fiber
identifies precisely equal fixed-endpoint path classes. -/
private theorem trivialClass_eq {x y : N} {a b : Path.Homotopic.Quotient x y}
    (h : (SubgroupCover.classSetoid x (⊥ : Subgroup (Pi1 N x)) y).r a b) :
    a = b := by
  change ofClass (a.trans b.symm) ∈ (⊥ : Subgroup (Pi1 N x)) at h
  have h' : a.trans b.symm = Path.Homotopic.Quotient.refl x := by
    exact (congrArg pathClass (Subgroup.mem_bot.mp h)).trans P202.Topology.pathClass_one
  calc
    a = (a.trans b.symm).trans b := by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    _ = b := by rw [h', Path.Homotopic.Quotient.refl_trans]

/-- Extract the fixed-endpoint homotopy class from the pointed cover. -/
def coverPathClass {x : N} (z : Total x) :
    Path.Homotopic.Quotient x (projection x z) :=
  Quotient.liftOn z.2 id (fun _ _ h => trivialClass_eq h)

@[simp] theorem coverPathClass_mkClass {x y : N} (a : Path.Homotopic.Quotient x y) :
    coverPathClass (SubgroupCover.mkClass ⊥ a) = a := rfl

/-- Propagate a concatenation-compatible transport to the cover in local
bundle frames, using its formula for terminal arcs in the chosen sheets. -/
theorem localSmoothTransportFrames_of_pathTransport
    (F : SmoothSubbundle (tangentBundle S) l) {i : N → M} (hi : IsSmoothMap T S i)
    (P : ∀ {x y : N}, Path.Homotopic.Quotient x y → F.fiber (i x) ≃ₗ[ℝ] F.fiber (i y))
    (hconcat : ∀ {x y z : N} (a : Path.Homotopic.Quotient x y)
      (b : Path.Homotopic.Quotient y z), P (a.trans b) = (P a).trans (P b))
    (hlocal : ∀ y : N, ∃ (U : Set M) (hU : IsOpen U), i y ∈ U ∧
      ∃ s : Fin l → LocalSection (tangentBundle S) U hU,
      ∃ B : (q : U) → (Fin l → ℝ) ≃ₗ[ℝ] F.fiber q.val,
      (∀ q : U, LinearIndependent ℝ (fun j => (s j).val q) ∧
        Submodule.span ℝ (range (fun j => (s j).val q)) = F.fiber q.val) ∧
      (∀ (q : U) c, (B q c).val = ∑ j, c j • (s j).val q) ∧
      ∀ {y₁ y₂ : N} (a : Path y₁ y₂) (_ha : ∀ t, i (a t) ∈ U)
        (hy₁ : i y₁ ∈ U) (hy₂ : i y₂ ∈ U),
        P (.mk a) = (B ⟨i y₁, hy₁⟩).symm.trans (B ⟨i y₂, hy₂⟩))
    (x : N) (V : SmoothManifold k .euclidean (Total x))
    (hV : IsSmoothCovering V T (projection x)) :
    HasLocalSmoothTransportFrames F i V (fun z => P (coverPathClass z)) := by
  let : LocallyPathConnectedSpace N :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
  have hsemi := P202.Geometry.BonnetMyers.manifold_semilocallySimplyConnected T
  have hcont : Continuous i := continuous_iff_continuousAt.mpr fun q => (hi q).1
  refine ⟨fun z => SmoothManifolds.manifoldContDiffAt_comp
    T.smoothStructure.property.1.1 (hV.2.1 z) (hi (projection x z)), ?_⟩
  intro z₀
  obtain ⟨a, ha⟩ := P202.Topology.SubgroupCoverConstruction.representatives N x ⊥ z₀
  rw [← ha]
  let A₀ := Path.Homotopic.Quotient.mk a
  obtain ⟨U, hU, hy, s, B, hframe, hB, hP⟩ := hlocal (projection x (SubgroupCover.mk ⊥ a))
  obtain ⟨W, hyW, hsub, hW⟩ := P202.Topology.SubgroupCoverConstruction.neighborhoodBasis
    N hsemi _ (i ⁻¹' U) (hU.preimage hcont) hy
  let O := SubgroupCover.sheet (⊥ : Subgroup (Pi1 N x)) A₀ W
  have hmap : MapsTo (i ∘ projection x) O U := fun _ hz =>
    hsub (P202.Topology.SubgroupCoverConstruction.sheet_endpoint_mem ⊥ A₀ hz)
  refine ⟨O, P202.Topology.SubgroupCoverConstruction.sheet_isOpen ⊥ A₀ hW hyW,
    U, hU, hmap, P202.Topology.SubgroupCoverConstruction.center_mem_sheet ⊥ A₀ hyW,
    s, (P A₀).trans (B ⟨_, hy⟩).symm, hframe, ?_⟩
  intro z w
  obtain ⟨η, hη, hz⟩ := z.property
  have hpz : coverPathClass z.val = A₀.trans (.mk η) := by
    let liftClass (q : Total x) : (y : N) × Path.Homotopic.Quotient x y :=
      ⟨projection x q, coverPathClass q⟩
    exact (eq_of_heq (Sigma.mk.inj (congrArg liftClass hz)).2).symm
  change (P (coverPathClass z.val) w).val = _
  rw [hpz, hconcat A₀ (.mk η), hP η (fun t => hsub (hη t)) hy (hmap z.property)]
  simp only [LinearEquiv.trans_apply]
  exact hB ⟨_, hmap z.property⟩ _

section LocalTransport

open P202.CurveData P202.CurveConnectionData P202.ParallelData
open P202.Geometry P202.Geometry.ParallelTransport
open P202.MetricData P202.LeviCivitaData
open _root_.SmoothManifolds.BundleData
open _root_.Geo0702.BundleData (IsParallelSubbundle)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)

def frameBasis (F : SmoothSubbundle (tangentBundle S) l)
    {U : Set M} {hU : IsOpen U} (s : Fin l → LocalSection (tangentBundle S) U hU)
    (q : U) (hs : LinearIndependent ℝ (fun j => (s j).val q))
    (hspan : Submodule.span ℝ (range (fun j => (s j).val q)) = F.fiber q.val) :
    Module.Basis (Fin l) ℝ (F.fiber q.val) :=
  (Module.Basis.span hs).map (LinearEquiv.ofEq _ _ hspan)

theorem frameBasis_apply (F : SmoothSubbundle (tangentBundle S) l)
    {U : Set M} {hU : IsOpen U} (s : Fin l → LocalSection (tangentBundle S) U hU)
    (q : U) (hs : LinearIndependent ℝ (fun j => (s j).val q))
    (hspan : Submodule.span ℝ (range (fun j => (s j).val q)) = F.fiber q.val)
    (j : Fin l) :
    (frameBasis F s q hs hspan j).val = (s j).val q := by
  simp [frameBasis]

private theorem derivative_localSection_zero
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    {U : Set M} {hU : IsOpen U} (s : LocalSection (tangentBundle S) U hU)
    (hs : ∀ (X : LocalSection (tangentBundle S) U hU) (q : U),
      X.val q ∈ E.fiber q.val → covOn C U hU X s q = 0)
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hq : c t ∈ U)
    {v : TangentSpace S (c t)} (hv : HasVelocityWithinAt S c J t v)
    (hvE : v ∈ E.fiber (c t)) :
    HasCovariantDerivativeWithinAt C c
      (fun r => SmoothManifolds.SectionExtension.totalSection s.val (c r)) J t 0 := by
  let f := SmoothManifolds.SectionExtension.totalSection s.val
  obtain ⟨Z, hZ⟩ := ConnectionForms.exists_section_representative
    (tangentBundle S) U hU f
    (SmoothManifolds.SectionExtension.totalSection_smooth (tangentBundle S) hU _ s.property)
    (c t) hq
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) (c t) v
  let XU := restrictGlobalSection X U hU
  have hz : pointDerivative C f (c t) v = 0 := by
    have hc := hs XU ⟨c t, hq⟩ (by simpa only [XU, restrictGlobalSection, hX] using hvE)
    change ConnectionForms.covOn C U hU XU s ⟨c t, hq⟩ = 0 at hc
    rw [ConnectionForms.covOn_pointDerivative] at hc
    simpa only [XU, restrictGlobalSection, hX, f] using hc
  have hD : (C.cov X Z).val (c t) = 0 := by
    have heq := ConnectionForms.pointDerivative_congr (tangentBundle S) C
      Z.val f (c t) ⟨Z, Eventually.of_forall (fun _ => rfl)⟩ hZ
    rw [← ConnectionForms.pointDerivative_global (tangentBundle S) C Z (c t) X, hX, heq, hz]
  have hevent : ∀ᶠ r in 𝓝[J] t, Z.val (c r) = f (c r) := Filter.Tendsto.eventually hv.1 hZ
  have hd := CurveCovariantDerivative.derivative_section_field C Z X ht (hX.symm ▸ hv)
  rw [hD] at hd
  obtain ⟨V, hV, W, hW, b, hb, v₀, hv₀, hh⟩ := hd
  have heqcoeff : coefficientsAlong b c (fun r => Z.val (c r)) =ᶠ[𝓝[J] t]
      coefficientsAlong b c (fun r => f (c r)) :=
    hevent.mono fun _ he => coefficientsAlong_congr b he
  refine ⟨V, hV, W, hW, b, hb, v₀, hv₀.congr_of_eventuallyEq_of_mem heqcoeff.symm ht, ?_⟩
  change 0 = (b.basis ⟨c t, hb⟩).equivFun.symm
    (v₀ + (connectionMatrix C b ⟨c t, hb⟩ V).mulVec (coefficientsAlong b c (fun r => f (c r)) t))
  rw [← heqcoeff.eq_of_nhdsWithin ht]
  exact hh

/-- Along the first leaf, a local section parallel in first-distribution
directions gives an actual parallel field whenever the curve stays in its domain. -/
theorem parallelField_postcompose_localSection
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {U : Set M} {hU : IsOpen U} (s : LocalSection (tangentBundle S) U hU)
    (hs : ∀ (X : LocalSection (tangentBundle S) U hU) (q : U),
      X.val q ∈ E.fiber q.val → covOn C U hU X s q = 0)
    {a b : ℝ} (α : PiecewiseC1Curve T a b) (hα : MapsTo (i ∘ α) (Icc a b) U) :
    let γ := PiecewiseCurves.postcompose i hi α
    ParallelField C γ (fun t => SmoothManifolds.SectionExtension.totalSection s.val (γ t)) := by
  let γ := PiecewiseCurves.postcompose i hi α
  let f := fun t => SmoothManifolds.SectionExtension.totalSection s.val (γ t)
  have hc (j : Fin γ.pieces) :
      Icc (γ.node j.castSucc) (γ.node j.succ) ⊆ Icc a b :=
    fun _ ht => ⟨(PiecewiseCurves.node_mem γ j.castSucc).1.trans ht.1,
      ht.2.trans (PiecewiseCurves.node_mem γ j.succ).2⟩
  have hcont : ContinuousOn (fun t =>
      (⟨γ t, f t⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) (Icc a b) :=
    (show ContinuousOn (fun q =>
      (⟨q, SmoothManifolds.SectionExtension.totalSection s.val q⟩ :
        Bundle.TotalSpace (Euclidean n) (TangentSpace S))) U from
      fun q hq => ((SmoothManifolds.SectionExtension.totalSection_smooth
        (tangentBundle S) hU _ s.property) q hq).1.continuousWithinAt).comp γ.continuousOn hα
  have hder (j : Fin γ.pieces) (_ : γ.node j.castSucc < γ.node j.succ)
      (t : ℝ) (ht : t ∈ Icc (γ.node j.castSucc) (γ.node j.succ)) :
      HasCovariantDerivativeWithinAt C γ f (Icc (γ.node j.castSucc) (γ.node j.succ)) t 0 := by
    have hv := PiecewiseCurves.withinVelocity_spec (α.regular j)
      (α.continuousOn.mono (hc j)) ht
    have hmap := GaussLemma.velocity_smooth_postcomposition i hi ht hv
    apply derivative_localSection_zero C E s hs ht (hα (hc j ht)) hmap
    exact (htangent (α t)) ▸ LinearMap.mem_range_self _ _
  refine ⟨hcont, ?_, hder⟩
  intro j
  rcases lt_or_eq_of_le (γ.monotone_node (Fin.castSucc_le_succ j)) with hlt | heq
  · exact c1FieldOn_of_parallel_equation C hlt (γ.regular j)
      (γ.continuousOn.mono (hc j)) (hcont.mono (hc j)) (hder j hlt)
  · rw [heq, Icc_self]
    exact c1FieldOn_subsingleton f subsingleton_singleton

/-- A second-distribution frame on a neighborhood gives the endpoint
formula for actual parallel transport on every first-leaf curve in it. -/
theorem transport_postcompose_frame
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    (F : SmoothSubbundle (tangentBundle S) l)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {U : Set M} {hU : IsOpen U} (s : Fin l → LocalSection (tangentBundle S) U hU)
    (hframe : ∀ q : U, LinearIndependent ℝ (fun j => (s j).val q) ∧
      Submodule.span ℝ (range (fun j => (s j).val q)) = F.fiber q.val)
    (hs : ∀ (X : LocalSection (tangentBundle S) U hU) (q : U) (j : Fin l),
      X.val q ∈ E.fiber q.val → covOn C U hU X (s j) q = 0)
    {a b : ℝ} (α : PiecewiseC1Curve T a b) (hα : MapsTo (i ∘ α) (Icc a b) U)
    (t₀ t₁ : Icc a b) (w : F.fiber (i (α t₀))) :
    let γ := PiecewiseCurves.postcompose i hi α
    let q₀ : U := ⟨γ t₀, hα t₀.property⟩
    let q₁ : U := ⟨γ t₁, hα t₁.property⟩
    let B₀ := frameBasis F s q₀ (hframe q₀).1 (hframe q₀).2
    let B₁ := frameBasis F s q₁ (hframe q₁).1 (hframe q₁).2
    transport C γ t₀ t₁ w.val = (B₁.equivFun.symm (B₀.equivFun w)).val := by
  let γ := PiecewiseCurves.postcompose i hi α
  let q₀ : U := ⟨γ t₀, hα t₀.property⟩
  let q₁ : U := ⟨γ t₁, hα t₁.property⟩
  let B₀ := frameBasis F s q₀ (hframe q₀).1 (hframe q₀).2
  let B₁ := frameBasis F s q₁ (hframe q₁).1 (hframe q₁).2
  obtain ⟨L, hL, _⟩ := P202.Geometry.ParallelTransport.transport_equiv C γ t₀ t₁
  have hb (j : Fin l) : L (B₀ j).val = (B₁ j).val := by
    let f := fun t => SmoothManifolds.SectionExtension.totalSection (s j).val (γ t)
    have hf := parallelField_postcompose_localSection C E hi htangent (s j)
      (fun X q => hs X q j) α hα
    have heq := parallel_ext C γ
      (P202.Geometry.ParallelTransport.selectedField_parallel C γ t₀ (f t₀)).1 hf t₀
      (selectedField_initial C γ t₀ (f t₀)) t₁ t₁.property
    change transport C γ t₀ t₁ (f t₀) = f t₁ at heq
    rw [hL]
    dsimp only [B₀, B₁]
    rw [frameBasis_apply, frameBasis_apply]
    have h₀ : f t₀ = (s j).val q₀ :=
      SmoothManifolds.SectionExtension.totalSection_of_mem _ _ q₀.property
    have h₁ : f t₁ = (s j).val q₁ :=
      SmoothManifolds.SectionExtension.totalSection_of_mem _ _ q₁.property
    exact (congrArg (transport C γ t₀ t₁) h₀.symm).trans (heq.trans h₁)
  change transport C γ t₀ t₁ w.val = (B₁.equivFun.symm (B₀.equivFun w)).val
  rw [← hL w.val, Module.Basis.equivFun_symm_apply]
  let a := B₀.equivFun w
  have hw : w = ∑ j, a j • B₀ j := (B₀.sum_equivFun w).symm
  conv_lhs => rw [hw]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, hb, a]

private theorem transport_restrict_postcompose
    (C : Connection (tangentBundle S)) {i : N → M} (hi : IsSmoothMap T S i)
    {a b l r : ℝ} (α : PiecewiseC1Curve T a b) (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b)
    (s t : Icc l r) (w : TangentSpace S (i (α s))) :
    let e : Icc l r → Icc a b := fun t => ⟨t.val, hal.trans t.property.1, t.property.2.trans hrb⟩
    transport C (PiecewiseCurves.postcompose i hi α) (e s) (e t) w =
      transport C (PiecewiseCurves.postcompose i hi (PiecewiseCurves.restrict α l r hal hlr hrb))
        s t w := by
  let c := PiecewiseCurves.postcompose i hi α
  let d := PiecewiseCurves.postcompose i hi (PiecewiseCurves.restrict α l r hal hlr hrb)
  have hmap : MapsTo id (Icc l r) (Icc a b) :=
    fun _ ht => ⟨hal.trans ht.1, ht.2.trans hrb⟩
  have heq : EqOn (c ∘ id) d (Icc l r) := fun _ _ => rfl
  have hdiff : Specs.Geo0702.Core.TransportLaws.PiecewiseDifferentiable id l r :=
    ⟨continuous_id.continuousOn, 1, fun _ => l, fun _ => r, fun _ => subset_rfl,
      fun _ ht => ⟨0, ht⟩, fun _ => differentiable_id.differentiableOn⟩
  exact (transport_reparam C c d id Subset.rfl hmap heq hdiff
    (Or.inl (monotone_id.monotoneOn _)) s t w).symm

/-- The transport formula in a transverse frame is local to the closed time
segment between its two parameters, in either order. -/
theorem transport_segment_frame
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    (F : SmoothSubbundle (tangentBundle S) l)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {U : Set M} {hU : IsOpen U} (s : Fin l → LocalSection (tangentBundle S) U hU)
    (hframe : ∀ q : U, LinearIndependent ℝ (fun j => (s j).val q) ∧
      Submodule.span ℝ (range (fun j => (s j).val q)) = F.fiber q.val)
    (hs : ∀ (X : LocalSection (tangentBundle S) U hU) (q : U) (j : Fin l),
      X.val q ∈ E.fiber q.val → covOn C U hU X (s j) q = 0)
    {a b : ℝ} (α : PiecewiseC1Curve T a b) (t₀ t₁ : Icc a b)
    (hα : MapsTo (i ∘ α) (uIcc t₀.val t₁.val) U)
    (w : F.fiber (i (α t₀))) :
    let B (q : U) := frameBasis F s q (hframe q).1 (hframe q).2
    transport C (PiecewiseCurves.postcompose i hi α) t₀ t₁ w.val =
      ((B ⟨i (α t₁), hα right_mem_uIcc⟩).equivFun.symm
        ((B ⟨i (α t₀), hα left_mem_uIcc⟩).equivFun w)).val := by
  let a' := min t₀.val t₁.val
  let b' := max t₀.val t₁.val
  have ha' : a ≤ a' := le_min t₀.property.1 t₁.property.1
  have hb' : b' ≤ b := max_le t₀.property.2 t₁.property.2
  have hab' : a' ≤ b' := (min_le_left _ _).trans (le_max_left _ _)
  let β := PiecewiseCurves.restrict α a' b' ha' hab' hb'
  let v₀ : Icc a' b' := ⟨t₀.val, left_mem_uIcc⟩
  let v₁ : Icc a' b' := ⟨t₁.val, right_mem_uIcc⟩
  exact (transport_restrict_postcompose C hi α ha' hab' hb' v₀ v₁ w.val).trans
    (transport_postcompose_frame C E F hi htangent s hframe hs β hα v₀ v₁ w)

private theorem mapsTo_uIcc_of_metric_ball {a b : ℝ} {p q : Icc a b} {ε : ℝ}
    (hq : q ∈ Metric.ball p ε) (hε : 0 < ε) {Y : Type*} {U : Set Y} {f : ℝ → Y}
    (h : ∀ r : Icc a b, r ∈ Metric.ball p ε → f r.val ∈ U) :
    MapsTo f (uIcc p.val q.val) U := by
  intro z hz
  let z' : Icc a b := ⟨z, (le_min p.property.1 q.property.1).trans hz.1,
    hz.2.trans (max_le p.property.2 q.property.2)⟩
  apply h z'
  change |z - p.val| < ε
  change |q.val - p.val| < ε at hq
  have hq' := abs_lt.mp hq
  apply abs_lt.mpr
  have hlo : p.val - ε < min p.val q.val := lt_min (by linarith) (by linarith [hq'.1])
  have hhi : max p.val q.val < p.val + ε := max_lt (by linarith) (by linarith [hq'.2])
  exact ⟨by linarith [hlo.trans_le hz.1], by linarith [hz.2.trans_lt hhi]⟩

private theorem locally_constant_interval {a b : ℝ} (Q : Icc a b → Prop)
    (hQ : ∀ p, ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ r ∈ W, Q r ↔ Q p)
    (s : Icc a b) (hs : Q s) (t : Icc a b) : Q t := by
  have hclopen : IsClopen {r : Icc a b | Q r} := by
    constructor
    · apply isOpen_compl_iff.mp
      rw [isOpen_iff_mem_nhds]
      intro p hp
      obtain ⟨W, hW, hpW, heq⟩ := hQ p
      exact Filter.mem_of_superset (hW.mem_nhds hpW) (fun r hr hQr => hp ((heq r hr).mp hQr))
    · rw [isOpen_iff_mem_nhds]
      intro p hp
      obtain ⟨W, hW, hpW, heq⟩ := hQ p
      exact Filter.mem_of_superset (hW.mem_nhds hpW) (fun r hr => (heq r hr).mpr hp)
  let : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have h := IsClopen.eq_univ hclopen ⟨s, hs⟩
  exact show t ∈ {r : Icc a b | Q r} from h.symm ▸ mem_univ t

/-- Transport on a first-leaf curve preserves the second distribution even
when the curve meets many frame neighborhoods. -/
theorem transport_postcompose_mem
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hEF : IsOrthogonalSplitting g E F)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {a b : ℝ} (α : PiecewiseC1Curve T a b)
    (s t : Icc a b) (w : TangentSpace S (i (α s))) (hw : w ∈ F.fiber (i (α s))) :
    transport C (PiecewiseCurves.postcompose i hi α) s t w ∈ F.fiber (i (α t)) := by
  let γ := PiecewiseCurves.postcompose i hi α
  let Q : Icc a b → Prop := fun t => transport C γ s t w ∈ F.fiber (i (α t))
  have hQ (p : Icc a b) : ∃ W : Set (Icc a b), IsOpen W ∧ p ∈ W ∧
      ∀ r ∈ W, Q r ↔ Q p := by
    obtain ⟨U, hU, hp, e, hframe, he⟩ :=
      Geo0702.Holonomy.LocalProduct.parallel_frames_along_plaques g C E F hC hEF hE hF (i (α p))
    let W : Set (Icc a b) := (Icc a b).domRestrict γ ⁻¹' U
    have hW : IsOpen W := hU.preimage γ.continuousOn.domRestrict
    have hWp : p ∈ W := hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW p hWp
    refine ⟨Metric.ball p ε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
    intro r hr
    have hsegment : MapsTo (i ∘ α) (uIcc p.val r.val) U :=
      mapsTo_uIcc_of_metric_ball hr hε (fun _ hz => hball hz)
    have hmove (p r : Icc a b) (hseg : MapsTo (i ∘ α) (uIcc p.val r.val) U)
        (hp : Q p) : Q r := by
      have hloc := transport_segment_frame C E F hi htangent e hframe he α p r hseg
        ⟨transport C γ s p w, hp⟩
      change transport C γ s r w ∈ F.fiber (i (α r))
      rw [← Geo0701.C0104.transport_comp C γ s p r w, hloc]
      exact Subtype.property _
    have hsegment' : MapsTo (i ∘ α) (uIcc r.val p.val) U := by
      rwa [uIcc_comm r.val p.val]
    exact ⟨hmove r p hsegment', hmove p r hsegment⟩
  apply locally_constant_interval Q hQ s _ t
  change transport C γ s s w ∈ F.fiber (i (α s))
  rw [P202.Geometry.ParallelTransport.transport_refl C γ s w]
  exact hw

private theorem fiberCast_mem_submodule {D : (p : M) → Submodule ℝ (TangentSpace S p)}
    {p q : M} (h : p = q) (w : TangentSpace S p) :
    fiberCast h w ∈ D q ↔ w ∈ D p := by
  cases h
  rfl

private theorem fiberCast_compose {p q r : M} (h : p = q) (e : q = r)
    (w : TangentSpace S p) :
    fiberCast e (fiberCast h w) = fiberCast (h.trans e) w := by
  cases h
  cases e
  rfl

/-- On the actual ambient image of an intrinsic first-leaf path, ambient
parallel transport in either direction carries the second distribution. -/
theorem parallelTransportAt_imagePath_mem
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hEF : IsOrthogonalSplitting g E F)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {a b : ℝ} {x y : N} (α : BasedPath T a b x y) (s t : Icc a b)
    (w : TangentSpace S ((imagePath hi α).val s))
    (hw : w ∈ F.fiber ((imagePath hi α).val s)) :
    parallelTransportAt C (imagePath hi α).val s t w ∈ F.fiber ((imagePath hi α).val t) := by
  let γ := (imagePath hi α).val
  let c := PiecewiseCurves.postcompose i hi α.val.toPiecewiseC1Curve
  have hc (v : Icc a b) : c v = γ v :=
    congrArg i (α.val.toPiecewiseC1Curve_apply v)
  have hcd : EqOn c γ.toPiecewiseC1Curve (Icc a b) :=
    fun v hv => (hc ⟨v, hv⟩).trans (γ.toPiecewiseC1Curve_apply ⟨v, hv⟩).symm
  let w' := fiberCast (hc s).symm w
  have hw' : w' ∈ F.fiber (c s) := (fiberCast_mem_submodule (hc s).symm w).mpr hw
  have h := transport_postcompose_mem g C E F hC hEF hE hF hi htangent
    α.val.toPiecewiseC1Curve s t w' hw'
  have he := transport_subdivision_independent C c γ.toPiecewiseC1Curve hcd s t w'
  change fiberCast (γ.toPiecewiseC1Curve_apply t)
    (transport C γ.toPiecewiseC1Curve s t (fiberCast (γ.toPiecewiseC1Curve_apply s).symm w))
      ∈ F.fiber (γ t)
  rw [← fiberCast_compose (hc s).symm (hcd s.property)] at *
  rw [he]
  exact (fiberCast_mem_submodule _ _).mpr ((fiberCast_mem_submodule _ _).mpr h)

/-- Transverse transport also survives a continuous change of parameter if
both traces are piecewise C¹. The proof compares their vectors in a common
parallel frame near each time, so differentiability of the parameter is unnecessary. -/
theorem transverseTransport_continuous_reparam
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hEF : IsOrthogonalSplitting g E F)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {a b d e : ℝ} (α : PiecewiseC1Curve T a b) (β : PiecewiseC1Curve T d e)
    (φ : Icc d e → Icc a b) (hφ : Continuous φ)
    (htrace : ∀ t : Icc d e, α (φ t) = β t) (s t : Icc d e)
    (w : F.fiber (i (α (φ s)))) :
    let c := PiecewiseCurves.postcompose i hi α
    let d' := PiecewiseCurves.postcompose i hi β
    transport C d' s t (fiberCast (congrArg i (htrace s)) w.val) =
      fiberCast (congrArg i (htrace t)) (transport C c (φ s) (φ t) w.val) := by
  let c := PiecewiseCurves.postcompose i hi α
  let d' := PiecewiseCurves.postcompose i hi β
  let w' := fiberCast (congrArg i (htrace s)) w.val
  let A (r : Icc a b) := transport C c (φ s) r w.val
  let B (r : Icc d e) := transport C d' s r w'
  have hA (r : Icc a b) : A r ∈ F.fiber (c r) :=
    transport_postcompose_mem g C E F hC hEF hE hF hi htangent α (φ s) r w.val w.property
  have hB (r : Icc d e) : B r ∈ F.fiber (d' r) :=
    transport_postcompose_mem g C E F hC hEF hE hF hi htangent β s r w'
      ((fiberCast_mem_submodule _ _).mpr w.property)
  let Q : Icc d e → Prop := fun r => B r = fiberCast (congrArg i (htrace r)) (A (φ r))
  have hQ (p : Icc d e) : ∃ W : Set (Icc d e), IsOpen W ∧ p ∈ W ∧ ∀ r ∈ W, Q r ↔ Q p := by
    obtain ⟨U, hU, hp, f, hframe, hf⟩ :=
      Geo0702.Holonomy.LocalProduct.parallel_frames_along_plaques g C E F hC hEF hE hF (d' p)
    have hp' : c (φ p) ∈ U := by
      change i (α (φ p)) ∈ U
      rw [htrace p]
      exact hp
    let V₁ : Set (Icc a b) := (Icc a b).domRestrict c ⁻¹' U
    let V₂ : Set (Icc d e) := (Icc d e).domRestrict d' ⁻¹' U
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.mp
      (hU.preimage c.continuousOn.domRestrict : IsOpen V₁) (φ p) hp'
    obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.mp
      (hU.preimage d'.continuousOn.domRestrict : IsOpen V₂) p hp
    refine ⟨φ ⁻¹' Metric.ball (φ p) ε₁ ∩ Metric.ball p ε₂,
      (Metric.isOpen_ball.preimage hφ).inter Metric.isOpen_ball,
      ⟨Metric.mem_ball_self hε₁, Metric.mem_ball_self hε₂⟩, ?_⟩
    intro r hr
    have hpα : MapsTo (i ∘ α) (uIcc (φ p).val (φ r).val) U :=
      mapsTo_uIcc_of_metric_ball hr.1 hε₁ (fun _ hx => h₁ hx)
    have hpβ : MapsTo (i ∘ β) (uIcc p.val r.val) U :=
      mapsTo_uIcc_of_metric_ball hr.2 hε₂ (fun _ hx => h₂ hx)
    let F' (q : U) := frameBasis F f q (hframe q).1 (hframe q).2
    have congrFrame (u₀ u₁ v₀ v₁ : U) (e₀ : u₀.val = v₀.val) (e₁ : u₁.val = v₁.val)
        (a : F.fiber u₀.val) (b : F.fiber v₀.val)
        (h : b.val = fiberCast e₀ a.val) :
        ((F' v₁).equivFun.symm ((F' v₀).equivFun b)).val =
          fiberCast e₁ ((F' u₁).equivFun.symm ((F' u₀).equivFun a)).val := by
      have e₀' := Subtype.ext e₀
      have e₁' := Subtype.ext e₁
      cases e₀'
      cases e₁'
      have hab : b = a := Subtype.ext h
      rw [hab]
      rfl
    have hstep (p r : Icc d e)
        (hpα : MapsTo (i ∘ α) (uIcc (φ p).val (φ r).val) U)
        (hpβ : MapsTo (i ∘ β) (uIcc p.val r.val) U) (h : Q p) : Q r := by
      have h₁ := transport_segment_frame C E F hi htangent f hframe hf α
        (φ p) (φ r) hpα ⟨A (φ p), hA (φ p)⟩
      have h₂ := transport_segment_frame C E F hi htangent f hframe hf β
        p r hpβ ⟨B p, hB p⟩
      change B r = fiberCast (congrArg i (htrace r)) (A (φ r))
      have he₁ : transport C c (φ p) (φ r) (A (φ p)) = A (φ r) :=
        Geo0701.C0104.transport_comp C c (φ s) (φ p) (φ r) w.val
      have he₂ : transport C d' p r (B p) = B r :=
        Geo0701.C0104.transport_comp C d' s p r w'
      rw [← he₁, ← he₂, h₁, h₂]
      exact congrFrame _ _ _ _ (congrArg i (htrace p)) (congrArg i (htrace r)) _ _ h
    have hpα' : MapsTo (i ∘ α) (uIcc (φ r).val (φ p).val) U := by
      rwa [uIcc_comm (φ r).val (φ p).val]
    have hpβ' : MapsTo (i ∘ β) (uIcc r.val p.val) U := by
      rwa [uIcc_comm r.val p.val]
    exact ⟨hstep r p hpα' hpβ', hstep p r hpα hpβ⟩
  apply locally_constant_interval Q hQ s _ t
  change transport C d' s s w' =
    fiberCast (congrArg i (htrace s)) (transport C c (φ s) (φ s) w.val)
  rw [P202.Geometry.ParallelTransport.transport_refl C d' s w',
    P202.Geometry.ParallelTransport.transport_refl C c (φ s) w.val]

end LocalTransport

section Representatives

open P202.CurveData P202.MetricData P202.GeodesicData
open _root_.SmoothManifolds.TangentBundleData
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Holonomy.PathReplacements

private theorem segment_smoothOnInterval (C : Connection (tangentBundle S))
    {a b : ℝ} (γ : Segment C a b) :
    SmoothOnInterval S (fun t => (γ.phaseRepresentative t).1) a b := by
  obtain ⟨J, q, hsub, hq, heq⟩ := γ.extends_geodesic
  let c : ℝ → M := fun t => (q t).1
  have hc : ContinuousOn c J.carrier := fun t ht =>
    (hq t ht).1.1.mono (subset_univ _)
  apply SmoothManifolds.PathIntegration.smoothOnInterval_congr S c _
  · refine ⟨γ.ordered.le, hc.mono hsub, ?_⟩
    intro t ht hab
    obtain ⟨G, _, hbridge⟩ := P202.Geometry.GeodesicIVP.spray_exists S C
    have hq' := (hbridge J q).mpr hq
    let P := phaseManifold S
    have hp := SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S) (q t)
    let shift : ℝ → ℝ := fun r => t + r
    have hshift := SmoothManifolds.PathIntegration.add_tendsto_interval hab ht
    refine ⟨by simp, ?_, ?_⟩
    · simpa only [ContinuousWithinAt, Function.comp_def, add_zero] using ((hc t (hsub ht)).mono hsub).tendsto.comp hshift
    · intro d hd hdt
      obtain ⟨e, he, het⟩ := P.smoothStructure.property.1.1 (q t)
      let W := J.carrier ∩ q ⁻¹' e.source
      have hW : IsOpen W := hq'.1.isOpen_inter_preimage J.isOpen e.open_source
      have htW : t ∈ W := ⟨hsub ht, het⟩
      have hcoord : ContDiffOn ℝ (⊤ : ℕ∞) (fun r => (e (q r)).val) W :=
        fun r hr => (hq'.2 r hr.1 e he hr.2).1.contDiffWithinAt
      obtain ⟨V, hV, htV, A, hA, hAeq⟩ := hp.2 e he d hd het hdt
      let W' := W ∩ (fun r => (e (q r)).val) ⁻¹' V
      have hW' : IsOpen W' := hcoord.continuousOn.isOpen_inter_preimage hW hV
      have htW' : t ∈ W' := ⟨htW, htV⟩
      have hcd : ContDiff ℝ (⊤ : ℕ∞) shift := contDiff_const.add contDiff_id
      refine ⟨shift ⁻¹' W', hW'.preimage hcd.continuous, by simpa [shift] using htW',
        fun r => A (e (q (shift r))).val, ?_, ?_⟩
      · exact (hA.comp (hcoord.mono inter_subset_left) (fun _ hs => hs.2)).comp
          hcd.contDiffOn (mapsTo_preimage _ _)
      · have hqt := hq'.1.continuousAt (J.isOpen.mem_nhds (hsub ht))
        have hshift' : Tendsto shift (𝓝[curveParameterSet (sideAt a b t)] 0) (𝓝 t) :=
          hshift.trans nhdsWithin_le_nhds
        exact (hAeq.comp_tendsto (hqt.tendsto.comp hshift')).symm
  · intro t ht
    have h := congrArg γ.phase (projIcc_of_mem γ.ordered.le ht)
    exact congrArg Sigma.fst (h.trans (heq ⟨t, ht⟩).symm)

/-- A broken affine geodesic has the original compact-interval smoothness
property, including smooth extensions to each break from either side. -/
theorem brokenPath_piecewiseSmooth {g : RiemannianMetric S} {x y : M}
    {p : Path x y} (hp : BrokenPath g p) : PiecewiseSmoothOn S p.extend 0 1 := by
  obtain ⟨B, hfirst, hlast, htrace⟩ := Geo0702.Holonomy.PathReplacements.brokenPath_has_trace hp
  let s : Subdivision 0 1 :=
    ⟨B.pieces, fun j => B.node ⟨min j B.pieces, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      by simpa using hfirst, by exact (congrArg B.node (Fin.ext (min_self _))).trans hlast, by
        intro i hi j hj hij
        exact B.increasing (show min i B.pieces < min j B.pieces by
          rwa [min_eq_left hi.2, min_eq_left hj.2])⟩
  refine ⟨zero_le_one, p.continuous_extend.continuousOn, s, ?_⟩
  intro j hj
  let j' : Fin B.pieces := ⟨j, hj⟩
  have hj₀ : s.point j = B.node j'.castSucc := by
    simp [s, j', min_eq_left hj.le]
  have hj₁ : s.point (j+1) = B.node j'.succ := by
    simp [s, j', min_eq_left (Nat.succ_le_of_lt hj)]
  rw [hj₀, hj₁]
  apply SmoothManifolds.PathIntegration.smoothOnInterval_congr S _ _
    (segment_smoothOnInterval _ (B.segment j'))
  intro t ht
  have htI : t ∈ I := ⟨by rw [← hfirst]; exact (B.increasing.monotone (Fin.zero_le _)).trans ht.1,
    by rw [← hlast]; exact ht.2.trans (B.increasing.monotone (Fin.le_last _))⟩
  rw [Path.extend_apply _ htI]
  have h := congrArg (B.segment j').phase (projIcc_of_mem (B.segment j').ordered.le ht)
  exact (congrArg Sigma.fst h).trans (htrace j' ⟨t, ht⟩ htI) |>.symm

end Representatives

section CoverTransport

open P202.Geometry

open P202.MetricData P202.LeviCivitaData P202.CurveData P202.ParallelData
open _root_.Geo0702.BundleData (IsParallelSubbundle)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.PathReplacements

private theorem imagePath_toPath {f : N → M} (hf : IsSmoothMap T S f)
    {a b : ℝ} {x y : N} (α : BasedPath T a b x y) :
    (imagePath hf α).toPath = α.toPath.map
      (continuous_iff_continuousAt.mpr fun p => (hf p).1) :=
  Path.ext (funext fun _ => rfl)

private theorem exists_smoothRepresentative (g : RiemannianMetric T)
    {x y : N} (p : Path x y) (U : Set N) (hU : IsOpen U) (hp : range p ⊆ U) :
    ∃ α : BasedPath T 0 1 x y, range α.toPath ⊆ U ∧ Path.Homotopic α.toPath p := by
  obtain ⟨q, hq, hbroken, H, _⟩ :=
    Geo0702.Holonomy.PathReplacements.brokenRepresentative g p U hU hp
  refine ⟨BasedPath.ofPath q (brokenPath_piecewiseSmooth hbroken), ?_, ?_⟩
  · simpa using hq
  · simpa using (show Path.Homotopic q p from ⟨H.symm⟩)

private theorem transport_imagePath_frame
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    (F : SmoothSubbundle (tangentBundle S) l)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {U : Set M} {hU : IsOpen U} (s : Fin l → LocalSection (tangentBundle S) U hU)
    (hframe : ∀ q : U, LinearIndependent ℝ (fun j => (s j).val q) ∧
      Submodule.span ℝ (range (fun j => (s j).val q)) = F.fiber q.val)
    (hs : ∀ (X : LocalSection (tangentBundle S) U hU) (q : U) (j : Fin l),
      X.val q ∈ E.fiber q.val → covOn C U hU X (s j) q = 0)
    {x y : N} (α : BasedPath T 0 1 x y) (hα : ∀ t, i (α.val t) ∈ U)
    (hx : i x ∈ U) (hy : i y ∈ U) (w : F.fiber (i x)) :
    let B (q : U) := frameBasis F s q (hframe q).1 (hframe q).2
    (imagePath hi α).parallelTransport C w.val =
      ((B ⟨i y, hy⟩).equivFun.symm ((B ⟨i x, hx⟩).equivFun w)).val := by
  let γ := imagePath hi α
  let c := PiecewiseCurves.postcompose i hi α.val.toPiecewiseC1Curve
  let t₀ : I := 0
  let t₁ : I := 1
  have e₀ : c t₀ = i x := (congrArg i (α.val.toPiecewiseC1Curve_apply t₀)).trans
    (congrArg i α.property.1)
  have e₁ : c t₁ = i y := (congrArg i (α.val.toPiecewiseC1Curve_apply t₁)).trans
    (congrArg i α.property.2)
  have hcd : EqOn c γ.val.toPiecewiseC1Curve (Icc 0 1) := by
    intro t ht
    exact (congrArg i (α.val.toPiecewiseC1Curve_apply ⟨t, ht⟩)).trans
      (γ.val.toPiecewiseC1Curve_apply ⟨t, ht⟩).symm
  have hcU : MapsTo (i ∘ α.val.toPiecewiseC1Curve) (Icc 0 1) U := by
    intro t ht
    change i (α.val.toPiecewiseC1Curve t) ∈ U
    exact (congrArg i (α.val.toPiecewiseC1Curve_apply ⟨t, ht⟩)).symm ▸ hα ⟨t, ht⟩
  let w' : F.fiber (c t₀) :=
    ⟨fiberCast e₀.symm w.val, (fiberCast_mem_submodule e₀.symm w.val).mpr w.property⟩
  have hb := transport_postcompose_frame C E F hi htangent s hframe hs
    α.val.toPiecewiseC1Curve hcU t₀ t₁ w'
  have h := transport_subdivision_independent C c γ.val.toPiecewiseC1Curve hcd t₀ t₁ w'.val
  change fiberCast γ.property.2
      (fiberCast (γ.val.toPiecewiseC1Curve_apply t₁)
        (transport C γ.val.toPiecewiseC1Curve t₀ t₁
          (fiberCast (γ.val.toPiecewiseC1Curve_apply t₀).symm
            (fiberCast γ.property.1.symm w.val)))) = _
  simp only [fiberCast_compose]
  have h' : transport C γ.val.toPiecewiseC1Curve t₀ t₁
      (fiberCast (γ.property.1.symm.trans (γ.val.toPiecewiseC1Curve_apply t₀).symm) w.val) =
        fiberCast (hcd t₁.property) (transport C c t₀ t₁ w'.val) := by
    simpa only [w', fiberCast_compose] using h
  rw [h', fiberCast_compose, hb]
  let B (q : U) := frameBasis F s q (hframe q).1 (hframe q).2
  have changeBase (u₀ u₁ v₀ v₁ : U) (h₀ : u₀.val = v₀.val) (h₁ : u₁.val = v₁.val)
      (w : F.fiber v₀.val) :
      fiberCast h₁ ((B u₁).equivFun.symm ((B u₀).equivFun
        ⟨fiberCast h₀.symm w.val, (fiberCast_mem_submodule h₀.symm w.val).mpr w.property⟩)).val =
        ((B v₁).equivFun.symm ((B v₀).equivFun w)).val := by
    have h₀' := Subtype.ext h₀
    have h₁' := Subtype.ext h₁
    cases h₀'
    cases h₁'
    rfl
  exact changeBase ⟨c t₀, hcU t₀.property⟩ ⟨c t₁, hcU t₁.property⟩ ⟨i x, hx⟩ ⟨i y, hy⟩ e₀ e₁ w

/-- Once the transport has descended on the leaf, its global smoothness on
the cover follows by replacing terminal arcs inside the frame neighborhoods. -/
theorem smoothCoverTransport_of_homotopy
    (hhomotopy : HomotopyTransport.{u}) : SmoothCoverTransport.{u} := by
  intro n k l M N _ _ S T g C E F hC hEF hE hF i hi htangent x V hV
  classical
  have hex (p q : N) := hhomotopy g C E F hC hEF hE hF i hi htangent p q
  let P {p q : N} := (hex p q).choose
  have hagree {p q : N} {a b : ℝ} (α : BasedPath T a b p q) (w : F.fiber (i p)) :
      (P (.mk α.toPath) w).val = (imagePath hi α).parallelTransport C w.val :=
    ((hex p q).choose_spec α).2 _ (imagePath_spec hi α) w
  obtain ⟨h⟩ := P202.Geometry.SmoothMetrics.exists_metric T
  have hrep {p q : N} (c : Path.Homotopic.Quotient p q) :
      ∃ α : BasedPath T 0 1 p q, Path.Homotopic.Quotient.mk α.toPath = c := by
    induction c using Path.Homotopic.Quotient.ind with
    | mk c =>
      obtain ⟨α, _, ha⟩ := exists_smoothRepresentative h c univ isOpen_univ (subset_univ _)
      exact ⟨α, Path.Homotopic.Quotient.eq.mpr ha⟩
  have hconcat {p q r : N} (a : Path.Homotopic.Quotient p q)
      (b : Path.Homotopic.Quotient q r) : P (a.trans b) = (P a).trans (P b) := by
    obtain ⟨α, rfl⟩ := hrep a
    obtain ⟨β, rfl⟩ := hrep b
    apply LinearEquiv.ext
    intro w
    apply Subtype.ext
    change (P (.mk (α.toPath.trans β.toPath)) w).val =
      (P (.mk β.toPath) (P (.mk α.toPath) w)).val
    rw [← BasedPath.toPath_concat, hagree, hagree β, hagree α]
    apply BasedPath.parallelTransport_concat_of_toPath
    simp only [imagePath_toPath, BasedPath.toPath_concat, Path.map_trans]
  refine ⟨fun z => P (coverPathClass z), ?_, ?_⟩
  · apply localSmoothTransportFrames_of_pathTransport F hi P hconcat _ x V hV
    intro y
    obtain ⟨U, hU, hy, s, hframe, hs⟩ :=
      Geo0702.Holonomy.LocalProduct.parallel_frames_along_plaques g C E F hC hEF hE hF (i y)
    let B (q : U) := frameBasis F s q (hframe q).1 (hframe q).2
    refine ⟨U, hU, hy, s, fun q => (B q).equivFun.symm, hframe, ?_, ?_⟩
    · intro q c
      simp only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul,
        B, frameBasis_apply]
    · intro y₁ y₂ a ha hy₁ hy₂
      have hcont : Continuous i := continuous_iff_continuousAt.mpr fun p => (hi p).1
      obtain ⟨α, hα, hh⟩ := exists_smoothRepresentative h a (i ⁻¹' U) (hU.preimage hcont)
        (Set.range_subset_iff.mpr ha)
      rw [← Path.Homotopic.Quotient.eq.mpr hh]
      apply LinearEquiv.ext
      intro w
      apply Subtype.ext
      rw [hagree]
      have hα' (t : I) : i (α.val t) ∈ U := hα ⟨t, by
        change α.val (BasedPath.unitParameter α.val.ordered t) = α.val t
        congr 1
        exact Subtype.ext (by simp [BasedPath.unitParameter])⟩
      exact transport_imagePath_frame C E F hi htangent s hframe hs α hα' hy₁ hy₂ w
  · intro y a b α γ hγ w
    rw [eq_imagePath hi α γ hγ]
    exact hagree α w

end CoverTransport

section HomotopyDescent

open P202.Geometry P202.MetricData P202.LeviCivitaData P202.CurveData
  P202.ParallelData
open _root_.Geo0702.BundleData (IsParallelSubbundle)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.PathReplacements

private theorem basedTransport_imagePath_eq
    (C : Connection (tangentBundle S)) {i : N → M} (hi : IsSmoothMap T S i)
    {a b : ℝ} {x y : N} (α : BasedPath T a b x y) (w : TangentSpace S (i x)) :
    let c := PiecewiseCurves.postcompose i hi α.val.toPiecewiseC1Curve
    let s : Icc a b := ⟨a, left_mem_Icc.mpr α.val.ordered⟩
    let t : Icc a b := ⟨b, right_mem_Icc.mpr α.val.ordered⟩
    let hx : c s = i x := congrArg i ((α.val.toPiecewiseC1Curve_apply s).trans α.property.1)
    let hy : c t = i y := congrArg i ((α.val.toPiecewiseC1Curve_apply t).trans α.property.2)
    (imagePath hi α).parallelTransport C w =
      fiberCast hy (transport C c s t (fiberCast hx.symm w)) := by
  let γ := imagePath hi α
  let c := PiecewiseCurves.postcompose i hi α.val.toPiecewiseC1Curve
  let s : Icc a b := ⟨a, left_mem_Icc.mpr α.val.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr α.val.ordered⟩
  have hx : c s = i x := congrArg i ((α.val.toPiecewiseC1Curve_apply s).trans α.property.1)
  have hy : c t = i y := congrArg i ((α.val.toPiecewiseC1Curve_apply t).trans α.property.2)
  have hcd : EqOn c γ.val.toPiecewiseC1Curve (Icc a b) :=
    fun z hz => (congrArg i (α.val.toPiecewiseC1Curve_apply ⟨z, hz⟩)).trans
      (γ.val.toPiecewiseC1Curve_apply ⟨z, hz⟩).symm
  have h := transport_subdivision_independent C c γ.val.toPiecewiseC1Curve hcd s t
    (fiberCast hx.symm w)
  change fiberCast γ.property.2
      (fiberCast (γ.val.toPiecewiseC1Curve_apply t)
        (transport C γ.val.toPiecewiseC1Curve s t
          (fiberCast (γ.val.toPiecewiseC1Curve_apply s).symm
            (fiberCast γ.property.1.symm w)))) = _
  simp only [fiberCast_compose] at h ⊢
  rw [h, fiberCast_compose]

/-- In normalized path parameters any continuous reparametrization that
preserves both endpoints gives the same second-distribution transport. -/
theorem basedTransport_imagePath_reparam
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hEF : IsOrthogonalSplitting g E F)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {d e : ℝ} {x y : N} (α : BasedPath T 0 1 x y) (β : BasedPath T d e x y)
    (f : Icc d e → I) (hf : Continuous f)
    (hf₀ : f ⟨d, left_mem_Icc.mpr β.val.ordered⟩ = 0)
    (hf₁ : f ⟨e, right_mem_Icc.mpr β.val.ordered⟩ = 1)
    (htrace : ∀ t : Icc d e, α.val (f t) = β.val t) (w : F.fiber (i x)) :
    (imagePath hi β).parallelTransport C w.val = (imagePath hi α).parallelTransport C w.val := by
  let c := α.val.toPiecewiseC1Curve
  let d' := β.val.toPiecewiseC1Curve
  have htrace' (t : Icc d e) : c (f t) = d' t :=
    (α.val.toPiecewiseC1Curve_apply (f t)).trans ((htrace t).trans
      (β.val.toPiecewiseC1Curve_apply t).symm)
  let s : Icc d e := ⟨d, left_mem_Icc.mpr β.val.ordered⟩
  let t : Icc d e := ⟨e, right_mem_Icc.mpr β.val.ordered⟩
  let hx : i (c (f s)) = i x :=
    congrArg i ((congrArg (fun t : I => c t) hf₀).trans
      ((α.val.toPiecewiseC1Curve_apply 0).trans α.property.1))
  let w' : F.fiber (i (c (f s))) :=
    ⟨fiberCast hx.symm w.val, (fiberCast_mem_submodule hx.symm w.val).mpr w.property⟩
  have h := transverseTransport_continuous_reparam g C E F hC hEF hE hF hi htangent
    c d' f hf htrace' s t w'
  rw [basedTransport_imagePath_eq, basedTransport_imagePath_eq]
  dsimp only [w'] at h
  simp only [fiberCast_compose] at h
  let c' := PiecewiseCurves.postcompose i hi c
  let d'' := PiecewiseCurves.postcompose i hi d'
  change transport C d'' s t _ = fiberCast _ (transport C c' (f s) (f t) _) at h
  change fiberCast _ (transport C d'' s t _) = fiberCast _ (transport C c' 0 1 _)
  rw [h, fiberCast_compose]
  have marked_eq (u v u' v' : I) (eu : u = u') (ev : v = v')
      (hu : c' u = i x) (hv : c' v = i y) (hu' : c' u' = i x) (hv' : c' v' = i y) :
      fiberCast hv (transport C c' u v (fiberCast hu.symm w.val)) =
        fiberCast hv' (transport C c' u' v' (fiberCast hu'.symm w.val)) := by
    cases eu
    cases ev
    rfl
  have hx₀ : c' (0 : I) = i x :=
    congrArg i ((α.val.toPiecewiseC1Curve_apply 0).trans α.property.1)
  exact marked_eq (f s) (f t) 0 1 hf₀ hf₁ hx _ hx₀ _

/-- Actual endpoint transport restricted to the two marked second fibers. -/
def transversePathEquiv
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hEF : IsOrthogonalSplitting g E F)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {a b : ℝ} {x y : N} (α : BasedPath T a b x y) : F.fiber (i x) ≃ₗ[ℝ] F.fiber (i y) := by
  let γ := imagePath hi α
  let A (p q : M) (e : p = q) : TangentSpace S p ≃ₗ[ℝ] TangentSpace S q := by
    cases e
    exact LinearEquiv.refl _ _
  have hA {p q : M} (e : p = q) (v : TangentSpace S p) : A p q e v = fiberCast e v := by
    cases e
    rfl
  have hAs {p q : M} (e : p = q) (v : TangentSpace S q) : (A p q e).symm v = fiberCast e.symm v := by
    cases e
    rfl
  let l₀ : Icc a b := ⟨_, left_mem_Icc.mpr γ.val.ordered⟩
  let l₁ : Icc a b := ⟨_, right_mem_Icc.mpr γ.val.ordered⟩
  let L := (parallelTransportAt_linearEquiv C γ.val l₀ l₁).choose
  have hL : ∀ v, L v = parallelTransportAt C γ.val l₀ l₁ v :=
    (parallelTransportAt_linearEquiv C γ.val l₀ l₁).choose_spec.1
  have hLs : ∀ v, L.symm v = parallelTransportAt C γ.val l₁ l₀ v :=
    (parallelTransportAt_linearEquiv C γ.val l₀ l₁).choose_spec.2
  let P := ((A _ _ γ.property.1).symm.trans L).trans (A _ _ γ.property.2)
  have hP (w : TangentSpace S (i x)) :
      P w = γ.parallelTransport C w := by
    simp only [P, LinearEquiv.trans_apply, hA, hAs,
      BasedPath.parallelTransport, parallelTransport]
    exact congrArg (fiberCast γ.property.2) (hL _)
  have hmem (w : TangentSpace S (i x)) (hw : w ∈ F.fiber (i x)) :
      P w ∈ F.fiber (i y) := by
    rw [hP]
    exact (fiberCast_mem_submodule _ _).mpr
      (parallelTransportAt_imagePath_mem g C E F hC hEF hE hF hi htangent α l₀ l₁ _
        ((fiberCast_mem_submodule _ _).mpr hw))
  have hmem' (w : TangentSpace S (i y)) (hw : w ∈ F.fiber (i y)) :
      P.symm w ∈ F.fiber (i x) := by
    change (A _ _ γ.property.1)
      (L.symm ((A _ _ γ.property.2).symm w)) ∈ F.fiber (i x)
    rw [hA, hLs, hAs]
    exact (fiberCast_mem_submodule _ _).mpr
      (parallelTransportAt_imagePath_mem g C E F hC hEF hE hF hi htangent α l₁ l₀ _
        ((fiberCast_mem_submodule _ _).mpr hw))
  exact {
    toFun := fun w => ⟨γ.parallelTransport C w.val, hP w.val ▸ hmem w.val w.property⟩
    invFun := fun w => ⟨P.symm w.val, hmem' w.val w.property⟩
    left_inv := fun w => Subtype.ext (by
      change P.symm (γ.parallelTransport C w.val) = w.val
      rw [← hP, P.symm_apply_apply])
    right_inv := fun w => Subtype.ext (by
      change γ.parallelTransport C (P.symm w.val) = w.val
      rw [← hP, P.apply_symm_apply])
    map_add' := fun a b => Subtype.ext (by
      change γ.parallelTransport C (a.val + b.val) =
        γ.parallelTransport C a.val + γ.parallelTransport C b.val
      simp only [← hP, map_add])
    map_smul' := fun r a => Subtype.ext (by
      change γ.parallelTransport C (r • a.val) = r • γ.parallelTransport C a.val
      simp only [← hP, map_smul]) }


open private piecewiseSmoothOn_comp_affine from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base
open private reflect_piecewiseSmoothOn from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

private theorem smoothPath_refl (x : N) :
    PiecewiseSmoothOn T (Path.refl x).extend 0 1 := by
  rw [Path.refl_extend]
  exact constant_piecewiseSmooth T x zero_le_one

private theorem smoothPath_subpath {x y : N}
    (p : Path x y) (hp : PiecewiseSmoothOn T p.extend 0 1) (s t : I) :
    PiecewiseSmoothOn T (p.subpath s t).extend 0 1 := by
  have hforward (s t : I) (hle : s ≤ t) :
      PiecewiseSmoothOn T (p.subpath s t).extend 0 1 := by
    have hcut := SmoothManifolds.LocalPrimitiveHomotopy.piecewiseSmoothOn_mono T
      p.extend hp hle s.property.1 t.property.2
    have hs := piecewiseSmoothOn_comp_affine (S := T) (γ := p.extend)
      (k := s.val) (m := t.val - s.val) (c := 0) (d := 1)
      (sub_nonneg.mpr hle) zero_lt_one (by convert hcut using 1 <;> ring)
    apply piecewiseSmoothOn_congr hs
    intro r hr
    rw [Path.extend_apply _ hr]
    change p (Icc.convexComb s t ⟨r, hr⟩) = p.extend (s.val + (t.val - s.val) * r)
    have heq : (Icc.convexComb s t ⟨r, hr⟩).val = s.val + (t.val - s.val) * r := by
      rw [Icc.coe_convexComb]
      ring
    rw [← heq]
    exact (Path.extend_extends' p _).symm
  rcases le_total s t with h | h
  · exact hforward s t h
  · rw [← Path.symm_subpath, Path.extend_symm]
    simpa only [zero_add, Function.comp_def] using reflect_piecewiseSmoothOn (hforward t s h)

private theorem smoothPath_affine {x y : N} (g : RiemannianMetric T) (p : Path x y)
    (hp : AffinePath g p) : PiecewiseSmoothOn T p.extend 0 1 := by
  obtain ⟨γ, hγ⟩ := hp
  let s : Subdivision 0 1 :=
    ⟨1, fun j => if j = 0 then 0 else 1, rfl, by simp, by
      intro i hi j hj hij
      have ei : i = 0 := by have := hj.2; omega
      have ej : j ≠ 0 := by omega
      simp [ei, ej]⟩
  refine ⟨zero_le_one, p.continuous_extend.continuousOn, s, ?_⟩
  intro j hj
  have hj' : j = 0 := by change j < 1 at hj; omega
  subst j
  change SmoothOnInterval T p.extend 0 1
  apply SmoothManifolds.PathIntegration.smoothOnInterval_congr T _ _
    (segment_smoothOnInterval _ γ)
  intro t ht
  exact (Path.extend_apply p ht).trans ((hγ ⟨t, ht⟩).trans
    (congrArg Sigma.fst (congrArg γ.phase (projIcc_of_mem γ.ordered.le ht))).symm)

open CategoryTheory

private abbrev transportObject (F : SmoothSubbundle (tangentBundle S) l) (i : N → M)
    (x : N) : Core (ModuleCat ℝ) :=
  ⟨ModuleCat.of ℝ (F.fiber (i x))⟩

private def transversePathAssignment
    (g : RiemannianMetric S) (h : RiemannianMetric T) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hEF : IsOrthogonalSplitting g E F)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    (U : N → Set M) (hU : ∀ j, IsOpen (U j))
    (s : (j : N) → Fin l → LocalSection (tangentBundle S) (U j) (hU j))
    (hframe : ∀ j (q : U j), LinearIndependent ℝ (fun r => (s j r).val q) ∧
      Submodule.span ℝ (range (fun r => (s j r).val q)) = F.fiber q.val)
    (hs : ∀ j (X : LocalSection (tangentBundle S) (U j) (hU j)) (q : U j) (r : Fin l),
      X.val q ∈ E.fiber q.val → covOn C (U j) (hU j) X (s j r) q = 0) :
    PathAssignment h (fun j => i ⁻¹' U j) (transportObject F i) := by
  let L {x y : N} (p : Path x y) (hp : PiecewiseSmoothOn T p.extend 0 1) :=
    transversePathEquiv g C E F hC hEF hE hF hi htangent (BasedPath.ofPath p hp)
  have hL {x y : N} (p : Path x y) (hp : PiecewiseSmoothOn T p.extend 0 1)
      (w : F.fiber (i x)) :
      (L p hp w).val = (imagePath hi (BasedPath.ofPath p hp)).parallelTransport C w.val := rfl
  have hext {x y : N} {a b : transportObject F i x ⟶ transportObject F i y}
      (h : ∀ w : F.fiber (i x), (a.iso.hom w : F.fiber (i y)).val = (b.iso.hom w).val) :
      a = b := by
    apply Core.hom_ext
    exact ModuleCat.hom_ext (LinearMap.ext (fun w => Subtype.ext (h w)))
  refine {
    admissible := fun p => PiecewiseSmoothOn T p.extend 0 1
    affine := fun p hp => smoothPath_affine h p hp
    constant := smoothPath_refl
    subpath := smoothPath_subpath
    concat := fun p q hp hq => by
      simpa only [BasedPath.toPath_ofPath] using
        BasedPath.concat_piecewiseSmooth (BasedPath.ofPath p hp) (BasedPath.ofPath q hq)
    value := fun p hp => ⟨(L p hp).toModuleIso⟩
    value_constant := ?_
    value_concat := ?_
    value_reverse := ?_
    value_reparam := ?_
    local_value := ?_ }
  · intro x
    apply hext
    intro w
    change (L (Path.refl x) _ w).val = w.val
    rw [hL]
    exact BasedPath.parallelTransport_constant C _ (fun _ => rfl) w.val
  · intro x y z p q hp hq
    apply hext
    intro w
    change (L (p.trans q) _ w).val = (L q hq (L p hp w)).val
    rw [hL, hL q, hL p]
    apply BasedPath.parallelTransport_concat_of_toPath
    simp only [imagePath_toPath, BasedPath.toPath_ofPath, Path.map_trans]
  · intro x y p hp hr
    apply hext
    intro w
    rw [← Groupoid.inv_eq_inv, coreCategory_inv_iso]
    change (L p.symm hr w).val = ((L p hp).symm w).val
    have hinv := (BasedPath.parallelTransport_reverse_of_toPath C
      (imagePath hi (BasedPath.ofPath p hp)) (imagePath hi (BasedPath.ofPath p.symm hr))
      (by simp only [imagePath_toPath, BasedPath.toPath_ofPath, Path.map_symm])).1
    have heq := hinv ((L p hp).symm w).val
    rw [← hL p, LinearEquiv.apply_symm_apply, ← hL p.symm hr] at heq
    exact heq
  · intro x y p hp f hc _ h₀ h₁ hr
    apply hext
    intro w
    change (L (p.reparam f hc h₀ h₁) hr w).val = (L p hp w).val
    rw [hL, hL]
    exact basedTransport_imagePath_reparam g C E F hC hEF hE hF hi htangent
      (BasedPath.ofPath p hp) (BasedPath.ofPath (p.reparam f hc h₀ h₁) hr)
      f hc h₀ h₁ (fun _ => rfl) w
  · intro x y p q hp hq j hpU hqU
    apply hext
    intro w
    change (L p hp w).val = (L q hq w).val
    rw [hL, hL]
    have hx : i x ∈ U j := by
      have hm : i (p 0) ∈ U j := hpU (mem_range_self 0)
      simpa only [Path.source] using hm
    have hy : i y ∈ U j := by
      have hm : i (p 1) ∈ U j := hpU (mem_range_self 1)
      simpa only [Path.target] using hm
    rw [transport_imagePath_frame C E F hi htangent (s j) (hframe j) (hs j)
      (BasedPath.ofPath p hp) (fun t => hpU (mem_range_self t)) hx hy,
      transport_imagePath_frame C E F hi htangent (s j) (hframe j) (hs j)
        (BasedPath.ofPath q hq) (fun t => hqU (mem_range_self t)) hx hy]

private theorem basedTransport_imagePath_normalize
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hEF : IsOrthogonalSplitting g E F)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    {i : N → M} (hi : IsSmoothMap T S i)
    (htangent : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {a b : ℝ} {x y : N} (α : BasedPath T a b x y) (w : F.fiber (i x)) :
    (imagePath hi (BasedPath.ofPath α.toPath α.toPath_piecewiseSmooth)).parallelTransport C w.val =
      (imagePath hi α).parallelTransport C w.val := by
  rcases α.val.ordered.eq_or_lt with hab | hab
  · subst b
    have hxy : x = y := α.property.1.symm.trans α.property.2
    subst y
    have hconst (t : Icc a a) : α.val t = x := by
      have ht : t = ⟨a, left_mem_Icc.mpr le_rfl⟩ :=
        Subtype.ext (le_antisymm t.property.2 t.property.1)
      rw [ht]
      exact α.property.1
    rw [BasedPath.parallelTransport_constant C _ (fun t => congrArg i (hconst _)),
      BasedPath.parallelTransport_constant C _ (fun t => congrArg i (hconst t))]
  · let f (t : Icc a b) : I :=
      ⟨(t.val - a) / (b - a), div_nonneg (sub_nonneg.mpr t.property.1) (by linarith),
        (div_le_one (by linarith)).mpr (sub_le_sub_right t.property.2 _)⟩
    have hf : Continuous f :=
      ((continuous_subtype_val.sub continuous_const).div_const (b - a)).subtype_mk _
    have h₀ : f ⟨a, left_mem_Icc.mpr α.val.ordered⟩ = 0 := Subtype.ext (by simp [f])
    have h₁ : f ⟨b, right_mem_Icc.mpr α.val.ordered⟩ = 1 := Subtype.ext
      (by simp [f, sub_ne_zero.mpr hab.ne.symm])
    have hh (t : Icc a b) : α.toPath (f t) = α.val t := by
      change α.val (BasedPath.unitParameter α.val.ordered (f t)) = α.val t
      congr 1
      apply Subtype.ext
      change a + (b - a) * ((t.val - a) / (b - a)) = t.val
      field_simp [sub_ne_zero.mpr hab.ne.symm]; ring
    exact (basedTransport_imagePath_reparam g C E F hC hEF hE hF hi htangent
      (BasedPath.ofPath α.toPath α.toPath_piecewiseSmooth) α f hf h₀ h₁ hh w).symm

theorem homotopyTransport : HomotopyTransport.{u} := by
  intro n k l M N _ _ S T g C E F hC hEF hE hF i hi htangent x y
  classical
  obtain ⟨h⟩ := P202.Geometry.SmoothMetrics.exists_metric T
  have hcont : Continuous i := continuous_iff_continuousAt.mpr fun p => (hi p).1
  have hframes (j : N) :=
    Geo0702.Holonomy.LocalProduct.parallel_frames_along_plaques g C E F hC hEF hE hF (i j)
  choose U hU hmem s hframe hs using hframes
  let A := transversePathAssignment g h C E F hC hEF hE hF hi htangent U hU s hframe hs
  obtain ⟨P, hP⟩ := Geo0702.Holonomy.PathReplacements.pathAssignment_descends h
    (fun j : N => i ⁻¹' U j) (fun j => (hU j).preimage hcont) (fun j => ⟨j, hmem j⟩)
    (transportObject F i) A x y
  refine ⟨fun z => (P z).iso.toLinearEquiv, ?_⟩
  intro a b α
  refine ⟨⟨imagePath hi α, imagePath_spec hi α⟩, ?_⟩
  intro γ hγ w
  rw [eq_imagePath hi α γ hγ]
  have hp := hP α.toPath α.toPath_piecewiseSmooth
  exact (congrArg (fun f : transportObject F i x ⟶ transportObject F i y =>
    (f.iso.toLinearEquiv w : F.fiber (i y)).val) hp).trans
      (basedTransport_imagePath_normalize g C E F hC hEF hE hF hi htangent α w)

theorem smoothCoverTransport : SmoothCoverTransport.{u} :=
  smoothCoverTransport_of_homotopy homotopyTransport

end HomotopyDescent

end Geo0702.Holonomy.TransverseTransport
