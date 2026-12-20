import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LiftedCoordinateFlows
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FramePullback
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.CoveringStructure
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Holonomy.LiftedCoordinateFlows

open Set Bundle Filter Function
open scoped Topology
open Geo0701.Specs.UniversalDeck (Total projection distinguished)
open SmoothManifolds (differential differential_spec)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.CoveringData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open SmoothManifolds.DifferentialData (IsChartCoordinates)
open P202.ConnectionData
open P202.MetricData (tangentStructure)
open Geo0702.FrameData Specs.Geo0702.Core.Frames
open Specs.Geo0702.Core.Principal hiding openManifold
open Specs.Geo0702.Core.OrthogonalGroup (O dim)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.Accessible
open Specs.Geo0702.Holonomy.FramePullback (orthogonalMatrix)
open Specs.Geo0702.Holonomy.LiftPlaques (frameProjection)
open Specs.Geo0702.Holonomy.LiftedCoordinateFlows
open Geo0702.Holonomy.OrbitData

universe u v

open private sheetDiffeomorph from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.CoveringStructure
open private localFieldOfSection localFieldOfSection_projects openInclusion_differential_bijective
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible

private def branchOfBijOn {N M : Type u} [TopologicalSpace N] [TopologicalSpace M]
    (f : N → M) {W : Set N} {U : Set M} (hW : IsOpen W) (hbij : BijOn f W U)
    (hf : Continuous f) (ho : IsOpenMap f) (defaultPoint : N) :
    OpenPartialHomeomorph N M := by
  classical
  let e := hbij.equiv f
  let inv (x : M) : N := if hx : x ∈ U then (e.symm ⟨x, hx⟩).val else defaultPoint
  let j : PartialEquiv N M :=
    { toFun := f
      invFun := inv
      source := W
      target := U
      map_source' := fun _ hx => hbij.1 hx
      map_target' := by intro x hx; simp [inv, hx]
      left_inv' := by
        intro x hx
        simp only [inv, dite_eq_left (hbij.1 hx)]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
      right_inv' := by
        intro x hx
        simp only [inv, dite_eq_left hx]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩) }
  exact OpenPartialHomeomorph.ofContinuousOpen j hf.continuousOn ho hW

section Charts

open SmoothManifolds.CoveringStructure (exists_canonical_smooth_covering smooth_covering_unique
  liftedAtlas_isContDiffAtlas)

variable {n : ℕ} {N M : Type u} [TopologicalSpace N] [TopologicalSpace M]
  {T : SmoothManifold n .euclidean N} {S : SmoothManifold n .euclidean M} {f : N → M}

/-- The sheets of one base chart, indexed by a fibre of the covering. -/
private structure ChartSheets (x : M) where
  chart : ModelChart n .euclidean M
  chart_mem : chart ∈ S.smoothStructure.val
  center_mem : x ∈ chart.source
  branch : (f ⁻¹' {x}) → OpenPartialHomeomorph N M
  target : ∀ k, (branch k).target = chart.source
  projects : ∀ k, EqOn (branch k) f (branch k).source
  covers : ∀ q, f q ∈ chart.source → ∃ k, q ∈ (branch k).source
  disjoint : ∀ k l, k ≠ l → Disjoint (branch k).source (branch l).source

private theorem chartSheets_at (h : IsSmoothCovering T S f) (q₀ : N) (x : M) :
    Nonempty (ChartSheets (S := S) (f := f) x) := by
  classical
  obtain ⟨hd, U, hx, hU, hV, H, hH⟩ := h.1 x
  letI := hd
  obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 x
  let d := c.restrOpen U hU
  have hdmem : d ∈ S.smoothStructure.val := by
    have hA := S.smoothStructure.property
    have hmax := hA.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hA.1)
      (SmoothManifolds.subset_maximalExtension hA.1)
    rw [← hmax]
    intro e he
    obtain ⟨h₁, h₂⟩ := hA.1.2 c hc e he
    exact ⟨SmoothManifolds.contDiffOnModel_mono h₁ (fun _ hz => ⟨hz.1.1, hz.2⟩),
      SmoothManifolds.contDiffOnModel_mono h₂ (fun _ hz => ⟨hz.1, hz.2.1⟩)⟩
  let W (k : f ⁻¹' {x}) := {q : N | ∃ hq : f q ∈ U,
    f q ∈ c.source ∧ (H ⟨q, hq⟩).2 = k}
  have hW (k : f ⁻¹' {x}) : IsOpen (W k) := by
    have hV' : IsOpen {q : f ⁻¹' U | f q.val ∈ c.source ∧ (H q).2 = k} :=
      (c.open_source.preimage (h.1.continuous.comp continuous_subtype_val)).inter
        ((isOpen_discrete {k}).preimage (continuous_snd.comp H.continuous))
    convert hV.isOpenMap_subtype_val _ hV' using 1
    ext q
    exact ⟨fun ⟨hq, hcq, hk⟩ => ⟨⟨q, hq⟩, ⟨hcq, hk⟩, rfl⟩,
      fun ⟨z, hz, hzq⟩ => hzq ▸ ⟨z.property, hz.1, hz.2⟩⟩
  have hbij (k : f ⁻¹' {x}) : BijOn f (W k) d.source := by
    refine ⟨fun q ⟨hq, hcq, _⟩ => ⟨hcq, hq⟩, ?_, ?_⟩
    · intro q hq z hz heq
      obtain ⟨hqU, _, hqk⟩ := hq
      obtain ⟨hzU, _, hzk⟩ := hz
      apply congrArg Subtype.val (H.injective (Prod.ext (Subtype.ext ?_) (hqk.trans hzk.symm)))
      exact (hH ⟨q, hqU⟩).trans (heq.trans (hH ⟨z, hzU⟩).symm)
    · intro y hy
      let z := H.symm (⟨y, hy.2⟩, k)
      have he := H.apply_symm_apply (⟨y, hy.2⟩, k)
      have hfz : f z.val = y := (hH z).symm.trans (congrArg (fun w : U × (f ⁻¹' {x}) => w.1.val) he)
      exact ⟨z.val, ⟨z.property, hfz.symm ▸ hy.1, congrArg Prod.snd he⟩, hfz⟩
  refine ⟨⟨d, hdmem, ⟨hxc, hx⟩, fun k => branchOfBijOn f (hW k) (hbij k)
    h.1.continuous h.1.isLocalHomeomorph.isOpenMap q₀, fun _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩⟩
  · intro q hq
    exact ⟨(H ⟨q, hq.2⟩).2, hq.2, hq.1, rfl⟩
  · intro k l hkl
    exact Set.disjoint_left.mpr (fun q ⟨_, _, hk⟩ ⟨_, _, hl⟩ => hkl (hk.symm.trans hl))

private theorem countable_chartSheets (h : IsSmoothCovering T S f) (q₀ : N) :
    ∃ (c : ℕ → ModelChart n .euclidean M) (a : ℕ → ℕ)
      (b : ℕ → OpenPartialHomeomorph N M),
      (∀ i, c i ∈ S.smoothStructure.val) ∧ (∀ x, ∃ i, x ∈ (c i).source) ∧
      (∀ j, (b j).target = (c (a j)).source) ∧
      (∀ j, EqOn (b j) f (b j).source) ∧
      (∀ i q, f q ∈ (c i).source → ∃ j, a j = i ∧ q ∈ (b j).source) ∧
      (∀ j k, a j = a k → (b j).source = (b k).source ∨ Disjoint (b j).source (b k).source) := by
  classical
  letI := S.topologicalManifold.secondCountable
  letI := T.topologicalManifold.secondCountable
  let B (x : M) := Classical.choice (chartSheets_at h q₀ x)
  obtain ⟨U, hU, hc⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (B x).chart.source) (fun x => (B x).chart.open_source)
    (by intro x _; exact mem_iUnion.mpr ⟨x, (B x).center_mem⟩)
  obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hc (mem_univ (f q₀)))
  obtain ⟨g, hg⟩ := hU.exists_eq_range ⟨x, hx⟩
  let I := Σ i : ℕ, f ⁻¹' {g i}
  letI (i : ℕ) : Countable (f ⁻¹' {g i}) := by
    letI := (h.1 (g i)).1
    exact countable_of_Lindelof_of_discrete
  have cover : ∀ y, ∃ i, y ∈ (B (g i)).chart.source := by
    intro y
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.mp (hc (mem_univ y))
    rw [hg] at hz
    obtain ⟨i, rfl⟩ := hz
    exact ⟨i, hy⟩
  obtain ⟨i, hi⟩ := cover (f q₀)
  obtain ⟨k, _⟩ := (B (g i)).covers q₀ hi
  letI : Nonempty I := ⟨⟨i, k⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat I
  let a (j : ℕ) := (enum j).1
  let b (j : ℕ) := (B (g (a j))).branch (enum j).2
  refine ⟨fun i => (B (g i)).chart, a, b, fun i => (B (g i)).chart_mem, cover,
    fun j => (B (g (a j))).target _, fun j => (B (g (a j))).projects _, ?_, ?_⟩
  · intro i q hq
    obtain ⟨k, hk⟩ := (B (g i)).covers q hq
    obtain ⟨j, hj⟩ := henum ⟨i, k⟩
    use j
    change (enum j).1 = i ∧ q ∈ ((B (g (enum j).1)).branch (enum j).2).source
    rw [hj]
    exact ⟨rfl, hk⟩
  · intro j k hjk
    change (enum j).1 = (enum k).1 at hjk
    unfold b a
    generalize enum j = ij at hjk ⊢
    generalize enum k = ik at hjk ⊢
    rcases ij with ⟨i, j⟩
    rcases ik with ⟨l, k⟩
    dsimp only at hjk ⊢
    subst l
    by_cases h : j = k
    · exact Or.inl (congrArg (fun z => ((B (g i)).branch z).source) h)
    · exact Or.inr ((B (g i)).disjoint j k h)

private theorem lifted_chart_mem (h : IsSmoothCovering T S f)
    (b : OpenPartialHomeomorph N M) (hb : EqOn b f b.source)
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val) :
    b.trans c ∈ T.smoothStructure.val := by
  letI := T.topologicalManifold.secondCountable
  have hcount (x : M) : (f ⁻¹' {x}).Countable := by
    letI := (h.1 x).1
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  obtain ⟨T', hA, hT', _, _⟩ := exists_canonical_smooth_covering S f h.1 (Or.inl hcount)
  rw [smooth_covering_unique T T' S f h hT', hA]
  exact SmoothManifolds.subset_maximalExtension
    (liftedAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 h.1.isLocalHomeomorph)
    ⟨b, hb, c, hc, rfl⟩

private theorem lifted_source (b : OpenPartialHomeomorph N M) (c : ModelChart n .euclidean M)
    (hb : b.target = c.source) : (b.trans c).source = b.source := by
  ext q
  exact ⟨fun h => h.1, fun h => ⟨h, hb ▸ b.map_source h⟩⟩

end Charts

section FlowConjugacy

open SmoothManifolds.IntegralCurveData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
open P202.MetricData (tangentStructure)

variable {n m : ℕ} {P N : Type u} [TopologicalSpace P] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean P} {T : SmoothManifold m .euclidean N}
  {B : TangentBundleStructure S} {B' : TangentBundleStructure T}
  {X : SmoothField B} {Y : SmoothField B'}

/-- Postcomposition by a smooth map relating the fields carries integral
curves to integral curves on the whole original interval. -/
theorem integralCurve_postcompose (f : N → P) (hf : IsSmoothMap T S f)
    (hrel : ∀ p, SmoothManifolds.differential T S f hf p (Y.val p) = X.val (f p))
    {I : Set ℝ} (hI : IsOpen I) {γ : ℝ → N} (hγ : IsIntegralCurveOn Y I γ) :
    IsIntegralCurveOn X I (f ∘ γ) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun q => (hf q).1)
  refine ⟨hfc.comp_continuousOn hγ.1, ?_⟩
  intro t ht d hd hpd
  obtain ⟨c, hc, hpc⟩ := T.smoothStructure.property.1.1 (γ t)
  obtain ⟨U, hU, hpU, G, hG, heq⟩ := (hf (γ t)).2 c hc d hd hpc hpd
  have hcont : ContinuousAt γ t := hγ.1.continuousAt (hI.mem_nhds ht)
  have heq' := heq.comp_tendsto hcont
  have hG' := hG.contDiffAt (hU.mem_nhds hpU)
  let A := B'.fiberCoordinates.equiv c hc (γ t) hpc
  let D := B.fiberCoordinates.equiv d hd (f (γ t)) hpd
  have hJ := SmoothManifolds.differential_jacobian T S f hf (γ t)
    (SmoothManifolds.differential T S f hf (γ t))
    (SmoothManifolds.differential_spec T S f hf (γ t))
    c d hc hd hpc hpd A D
    (B'.fiberCoordinates.isCoordinates c hc (γ t) hpc)
    (B.fiberCoordinates.isCoordinates d hd (f (γ t)) hpd)
    U G hU hpU hG heq (Y.val (γ t))
  have hchain := ((hG'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hγ.2 t ht c hc hpc).2).congr_of_eventuallyEq heq'.symm
  rw [hrel] at hJ
  have hSmooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => G (c (γ s)).val) t :=
    hG'.comp t (hγ.2 t ht c hc hpc).1
  refine ⟨hSmooth.congr_of_eventuallyEq heq'.symm, ?_⟩
  change HasDerivAt _ (D (X.val (f (γ t)))) t
  rw [hJ]
  exact hchain

/-- Relating the vector fields by a smooth equivalence in both directions
identifies the full maximal intervals as well as the curves themselves. -/
theorem maximalCurves_conjugate (f : N ≃ P)
    (hf : IsSmoothMap T S f) (hf' : IsSmoothMap S T f.symm)
    (hrel : ∀ p, SmoothManifolds.differential T S f hf p (Y.val p) = X.val (f p))
    (hrel' : ∀ p, SmoothManifolds.differential S T f.symm hf' p (X.val p) = Y.val (f.symm p))
    {q : N} {I J : D13Unified.OpenTimeInterval} {γ : ℝ → N} {η : ℝ → P}
    (hγ : IsMaximalThrough Y q I γ) (hη : IsMaximalThrough X (f q) J η) :
    I.carrier = J.carrier ∧ EqOn (f ∘ γ) η I.carrier := by
  have hγf := integralCurve_postcompose f hf hrel I.isOpen hγ.2.2.1
  have hηf := integralCurve_postcompose f.symm hf' hrel' J.isOpen hη.2.2.1
  obtain ⟨hinc, heq⟩ := hη.2.2.2 I (f ∘ γ) hγ.1 (congrArg f hγ.2.1) hγf
  have hstart : (f.symm ∘ η) 0 = q := (congrArg f.symm hη.2.1).trans (f.symm_apply_apply q)
  obtain ⟨hinc', _⟩ := hγ.2.2.2 J (f.symm ∘ η) hη.1 hstart hηf
  exact ⟨Subset.antisymm hinc hinc', fun t ht => (heq ht).symm⟩

end FlowConjugacy

section LocalFlowConjugacy

open SmoothManifolds.MaximalFlowData (CurveFamily)
open Specs.Geo0702.Holonomy.OrbitData (maximalFlow_isMaximal)

variable {n m : ℕ} {P N : Type u} [TopologicalSpace P] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean P} {T : SmoothManifold m .euclidean N}
  {X : LocalField S} {Y : LocalField T}

private theorem flowDomain_at_point {d : ℕ} {M : Type u} [TopologicalSpace M]
    {R : SmoothManifold d .euclidean M} (A : LocalField R) (p : A.domain) (t : ℝ) :
    (t, p.val) ∈ flowDomain A ↔ t ∈ ((maximalFlow A).interval p).carrier := by
  constructor
  · rintro ⟨⟨s, q⟩, h, hq⟩
    have ht : s = t := congrArg Prod.fst hq
    have hp : q = p := Subtype.ext (congrArg Prod.snd hq)
    subst s
    subst q
    exact h
  · intro h
    exact ⟨(t, p), h, rfl⟩

/-- On two open domains with conjugate fields, the maximal flows agree for
every admissible time, and their domains of admissible times are equal. -/
theorem localFlow_conjugate (proj : N → P) (e : Y.domain ≃ X.domain)
    (he : ∀ p, (e p).val = proj p.val)
    (hf : IsSmoothMap (Specs.Geo0702.Holonomy.OrbitData.openManifold T Y.domain)
      (Specs.Geo0702.Holonomy.OrbitData.openManifold S X.domain) e)
    (hf' : IsSmoothMap (Specs.Geo0702.Holonomy.OrbitData.openManifold S X.domain)
      (Specs.Geo0702.Holonomy.OrbitData.openManifold T Y.domain) e.symm)
    (hrel : ∀ p, SmoothManifolds.differential _ _ e hf p (Y.field.val p) = X.field.val (e p))
    (hrel' : ∀ p, SmoothManifolds.differential _ _ e.symm hf' p (X.field.val p) =
      Y.field.val (e.symm p))
    (p : Y.domain) (t : ℝ) :
    ((t, p.val) ∈ flowDomain Y ↔ (t, proj p.val) ∈ flowDomain X) ∧
      ((t, p.val) ∈ flowDomain Y → proj (flowValue Y t p.val) = flowValue X t (proj p.val)) := by
  obtain ⟨hdom, hval⟩ := maximalCurves_conjugate e hf hf' hrel hrel'
    (maximalFlow_isMaximal Y p) (maximalFlow_isMaximal X (e p))
  have hd :
      (t, p.val) ∈ flowDomain Y ↔ (t, (e p).val) ∈ flowDomain X := by
    rw [flowDomain_at_point Y p, flowDomain_at_point X (e p), hdom]
  refine ⟨he p ▸ hd, ?_⟩
  intro ht
  have ht' := (flowDomain_at_point Y p t).mp ht
  calc
    proj (flowValue Y t p.val) = proj (((maximalFlow Y).curve p t).val) :=
      congrArg proj (Geo0702.Holonomy.OrbitData.flowValue_coe Y t p)
    _ = (e ((maximalFlow Y).curve p t)).val := (he _).symm
    _ = ((maximalFlow X).curve (e p) t).val := congrArg Subtype.val (hval ht')
    _ = flowValue X t (proj p.val) :=
      (Geo0702.Holonomy.OrbitData.flowValue_coe X t (e p)).symm.trans
        (congrArg (flowValue X t) (he p))

end LocalFlowConjugacy



private theorem smoothSheetEquiv {n : ℕ} {N M : Type u}
    [TopologicalSpace N] [TopologicalSpace M]
    {T : SmoothManifold n .euclidean N} {S : SmoothManifold n .euclidean M}
    (f : N → M) (hf : IsSmoothCovering T S f)
    (W : TopologicalSpace.Opens N) (U : TopologicalSpace.Opens M)
    (hbij : BijOn f W U) (q₀ : N) :
    ∃ e : W ≃ U, (∀ q, (e q).val = f q.val) ∧
      IsSmoothMap (Specs.Geo0702.Holonomy.OrbitData.openManifold T W) (Specs.Geo0702.Holonomy.OrbitData.openManifold S U) e ∧
      IsSmoothMap (Specs.Geo0702.Holonomy.OrbitData.openManifold S U) (Specs.Geo0702.Holonomy.OrbitData.openManifold T W) e.symm := by
  let b := branchOfBijOn f W.isOpen hbij hf.1.continuous hf.1.isLocalHomeomorph.isOpenMap q₀
  let D := sheetDiffeomorph T S f hf b (fun _ _ => rfl)
  have hA := SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
    T.smoothStructure.property.1 W W.isOpen
  have hB := SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
    S.smoothStructure.property.1 U U.isOpen
  refine ⟨D.toEquiv, fun _ => rfl, ?_, ?_⟩
  · unfold IsSmoothMap
    rw [Specs.Geo0702.Holonomy.OrbitData.openManifold_atlas,
      Specs.Geo0702.Holonomy.OrbitData.openManifold_atlas]
    exact (SmoothManifolds.manifoldContDiff_maximalExtension_iff _ _ _ hA hB _).mpr D.contDiff_toFun
  · unfold IsSmoothMap
    rw [Specs.Geo0702.Holonomy.OrbitData.openManifold_atlas,
      Specs.Geo0702.Holonomy.OrbitData.openManifold_atlas]
    exact (SmoothManifolds.manifoldContDiff_maximalExtension_iff _ _ _ hB hA _).mpr D.contDiff_invFun

private theorem chartCoordinate_related {n : ℕ} {N M : Type u}
    [TopologicalSpace N] [TopologicalSpace M]
    {T : SmoothManifold n .euclidean N} {S : SmoothManifold n .euclidean M}
    {f : N → M} (hf : IsSmoothMap T S f)
    (c : ModelChart n .euclidean M) (d : ModelChart n .euclidean N)
    {q : N} {x : M} (hx : x = f q)
    (E : TangentSpace S x ≃ₗ[ℝ] Euclidean n) (E' : TangentSpace T q ≃ₗ[ℝ] Euclidean n)
    (hE : IsChartCoordinates S x c E) (hE' : IsChartCoordinates T q d E')
    (hgerm : (fun y => (d y).val) =ᶠ[𝓝 q] (fun y => (c (f y)).val))
    (v : Euclidean n) :
    differential T S f hf q (E'.symm v) = (hx ▸ E.symm v) := by
  subst x
  obtain ⟨a, ha, haE⟩ := hE
  obtain ⟨a', ha', haE'⟩ := hE'
  apply E.injective
  rw [E.apply_symm_apply]
  have heq (w : TangentSpace T q) : E (differential T S f hf q w) = E' w := by
    ext j
    rw [haE, haE']
    exact differential_spec T S f hf q w (a j) (a' j) (fun y => (c y).val j)
      (ha j).symm ((ha' j).trans (Germ.coe_eq.mpr (hgerm.fun_comp fun z => z j))).symm
  rw [heq, E'.apply_symm_apply]

private theorem inverse_related {m n : ℕ} {P N : Type u}
    [TopologicalSpace P] [TopologicalSpace N]
    {S : SmoothManifold m .euclidean P} {T : SmoothManifold n .euclidean N}
    {X : LocalField S} {Y : LocalField T} (e : Y.domain ≃ X.domain)
    (he : IsSmoothMap (Specs.Geo0702.Holonomy.OrbitData.openManifold T Y.domain) (Specs.Geo0702.Holonomy.OrbitData.openManifold S X.domain) e)
    (he' : IsSmoothMap (Specs.Geo0702.Holonomy.OrbitData.openManifold S X.domain) (Specs.Geo0702.Holonomy.OrbitData.openManifold T Y.domain) e.symm)
    (hrel : ∀ p, differential _ _ e he p (Y.field.val p) = X.field.val (e p)) :
    ∀ p, differential _ _ e.symm he' p (X.field.val p) = Y.field.val (e.symm p) := by
  intro p
  obtain ⟨q, rfl⟩ := e.surjective p
  let R := Specs.Geo0702.Holonomy.OrbitData.openManifold T Y.domain
  let W := Specs.Geo0702.Holonomy.OrbitData.openManifold S X.domain
  have hi : IsSmoothMap R R id := SmoothManifolds.manifoldContDiff_id _ _ R.smoothStructure.property.1
  have h := Geo0702.Holonomy.FramePullback.differential_commutes he hi he' hi
    (fun q => e.symm_apply_apply q) q (Y.field.val q)
  have hid (q : Y.domain) (v : TangentSpace R q) : differential R R id hi q v = v := by
    have hh := (SmoothManifolds.differential_exists R R id hi q).unique
      (differential_spec R R id hi q) (SmoothManifolds.differential_id R q)
    exact DFunLike.congr_fun hh v
  rw [hid, hid, hrel] at h
  have hfield (a b : Y.domain) (hab : a = b) : HEq (Y.field.val a) (Y.field.val b) := by
    subst b
    rfl
  exact eq_of_heq ((eqRec_heq _ _).symm.trans
    ((heq_of_eq h).trans (hfield _ _ (e.symm_apply_apply q).symm)))

section Families

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L} {C : Connection B}

local notation "FP(" g ")" => (FramePrincipal (@orthogonalMatrix r) g (fun _ => True) L H)

private def coordinateFamily (F : FP(g)) (ω : FrameConnection F C)
    (c : ℕ → ModelChart n .euclidean M) (hc : ∀ i, c i ∈ S.smoothStructure.val)
    (hcover : ∀ x, ∃ i, x ∈ (c i).source) : CoordinateLiftFamily F ω := by
  letI := F.topology
  let U (i : ℕ) : TopologicalSpace.Opens {p : FrameTotal g // True} :=
    ⟨F.bundle.proj ⁻¹' (c i).source, (c i).open_source.preimage F.bundle.continuous_proj⟩
  let field (i : ℕ) (j : Fin n) := Accessible.chartCoordinateSection (c i) (hc i) j
  let lift (i : ℕ) (j : Fin n) :
      LocalSection (tangentBundle F.bundle.totalManifold) (U i) (U i).isOpen :=
    ⟨fun p => (ω.horizontalLift p.val ((field i j).val ⟨F.bundle.proj p.val, p.property⟩)).val,
      ω.horizontalLift_smooth (field i j)⟩
  refine ⟨c, hc, hcover, fun ij => localFieldOfSection F.bundle.totalManifold
    (U ij.1) (lift ij.1 ij.2), fun _ _ => rfl, ?_⟩
  intro i j p E₀ hE₀
  refine (localFieldOfSection_projects F.bundle.totalManifold (U i) (lift i j) p).trans ?_
  have hcoord : (tangentStructure S).fiberCoordinates.equiv (c i) (hc i)
      (F.bundle.proj p.val) p.property = E₀ :=
    SmoothManifolds.TangentBundle.chartCoordinates_unique
      ((tangentStructure S).fiberCoordinates.isCoordinates (c i) (hc i) _ p.property) hE₀
  change (ω.horizontalLift p.val
      (((tangentStructure S).fiberCoordinates.equiv (c i) (hc i)
        (F.bundle.proj p.val) p.property).symm (Pi.single j 1))).val = _
  rw [hcoord]

end Families

section Pullback

open private pullFrameFiber pullFrameFiber_eq from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

private theorem horizontal_eq_of_projection {Q M : Type u}
    {V : Q → Type u} {W : M → Type u}
    [∀ q, AddCommGroup (V q)] [∀ q, Module ℝ (V q)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    (proj : Q → M) (H : ∀ q, Submodule ℝ (V q))
    (L : ∀ q, W (proj q) ≃ₗ[ℝ] H q)
    (D : ∀ q, V q →ₗ[ℝ] W (proj q))
    (hD : ∀ q w, D q (L q w).val = w)
    {q z : Q} (he : q = z) (w : W (proj q)) (v : V z) (hv : v ∈ H z)
    (hw : HEq w (D z v)) : HEq (L q w).val v := by
  subst z
  let v' : H q := ⟨v, hv⟩
  have hl := (L q).apply_symm_apply v'
  have hproj := congrArg (fun s : H q => D q s.val) hl
  rw [hD] at hproj
  have hcoord : (L q).symm v' = w := hproj.trans (eq_of_heq hw).symm
  exact heq_of_eq (congrArg (fun s : H q => s.val) ((congrArg (L q) hcoord).symm.trans hl))

theorem exists_liftedCoordinateFlows : ExistsLiftedCoordinateFlows.{u,v} := by
  classical
  intro n r M _ S p T ι E _ _ _ B g L H hπ P g' hg F F' C C' ω ω'
  letI := P.space.topology
  letI := F.topology
  letI := F'.topology
  intro f hf hhorizontal
  let R := F.bundle.totalManifold
  let R' := F'.bundle.totalManifold
  let Q := {q : FrameTotal g // True}
  let Q' := {q : FrameTotal g' // True}
  have hbase (q : Q') : F.bundle.proj (f q) = projection p (F'.bundle.proj q) :=
    FramePullback.frameProjection_base hg F F' q
  obtain ⟨c, a, sheet, hc, hcover, htarget, hsheet, hall, hdisj⟩ :=
    countable_chartSheets hπ (distinguished p).val
  let d (j : ℕ) := (sheet j).trans (c (a j))
  have hd (j : ℕ) : d j ∈ T.smoothStructure.val :=
    lifted_chart_mem hπ (sheet j) (hsheet j) (c (a j)) (hc (a j))
  have hsource (j : ℕ) : (d j).source = (sheet j).source := lifted_source _ _ (htarget j)
  have hcover' (q : Total p) : ∃ j, q ∈ (d j).source := by
    obtain ⟨i, hi⟩ := hcover (projection p q)
    obtain ⟨j, _, hj⟩ := hall i q hi
    exact ⟨j, (hsource j).symm ▸ hj⟩
  let X := coordinateFamily F ω c hc hcover
  let Y := coordinateFamily F' ω' d hd hcover'
  have bijectiveOnFrames (i : ℕ) (j : Fin n) :
      BijOn f (Y.field (i,j)).domain (X.field (a i,j)).domain := by
    rw [Y.domain, X.domain]
    change BijOn f (F'.bundle.proj ⁻¹' (d i).source) (F.bundle.proj ⁻¹' (c (a i)).source)
    rw [hsource]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      change F.bundle.proj (f q) ∈ (c (a i)).source
      rw [hbase, ← htarget i, ← hsheet i hq]
      exact (sheet i).map_source hq
    · intro q hq z hz he
      have hbqz : F'.bundle.proj q = F'.bundle.proj z := by
        apply (sheet i).injOn hq hz
        rw [hsheet i hq, hsheet i hz, ← hbase q, ← hbase z, he]
      have hqz : q.val.1 = z.val.1 := (F'.projection q).symm.trans (hbqz.trans (F'.projection z))
      rcases q with ⟨⟨x, e⟩, _⟩
      rcases z with ⟨⟨y, e'⟩, _⟩
      change x = y at hqz
      subst y
      have hh := (Sigma.ext_iff.mp (congrArg Subtype.val he)).2
      have hframe : e.val = e'.val := by
        have hEq := eq_of_heq hh
        have hval := congrArg (fun t : MetricFrame (r := r) (g.form (projection p x)) => t.val) hEq
        exact hval
      rw [show e = e' from Subtype.ext hframe]
    · intro q hq
      have hq' : F.bundle.proj q ∈ (sheet i).target := (htarget i).symm ▸ hq
      let x := (sheet i).symm (F.bundle.proj q)
      have hx : x ∈ (sheet i).source := (sheet i).map_target hq'
      have hxq : projection p x = q.val.1 :=
        (hsheet i hx).symm.trans (((sheet i).right_inv hq').trans (F.projection q))
      let e := pullFrameFiber (projection p x) q hxq
      let z : Q' := ⟨⟨x, ⟨e.val.val, by rw [hg x]; exact e.val.property⟩⟩, trivial⟩
      refine ⟨z, ?_, ?_⟩
      · change F'.bundle.proj z ∈ (sheet i).source
        rw [F'.projection z]
        exact hx
      · exact pullFrameFiber_eq (projection p x) q hxq
  have compare (i : ℕ) (j : Fin n) (q : (Y.field (i,j)).domain) (t : ℝ) :
      ((t, q.val) ∈ flowDomain (Y.field (i,j)) ↔ (t, f q.val) ∈ flowDomain (X.field (a i,j))) ∧
      ((t, q.val) ∈ flowDomain (Y.field (i,j)) →
        f (flowValue (Y.field (i,j)) t q.val) = flowValue (X.field (a i,j)) t (f q.val)) := by
    let A := Y.field (i,j)
    let D := X.field (a i,j)
    obtain ⟨e, he, hes, hes'⟩ := smoothSheetEquiv f hf A.domain D.domain
      (bijectiveOnFrames i j) q.val
    have rel (z : A.domain) :
        differential (Specs.Geo0702.Holonomy.OrbitData.openManifold R' A.domain) (Specs.Geo0702.Holonomy.OrbitData.openManifold R D.domain) e hes z (A.field.val z) =
          D.field.val (e z) := by
      let z' := e z
      have hez : z'.val = f z.val := he z
      have hz : F'.bundle.proj z.val ∈ (d i).source := z.property
      have hz' : F.bundle.proj z'.val ∈ (c (a i)).source := z'.property
      let J := (tangentStructure T).fiberCoordinates.equiv (d i) (hd i) _ hz
      let K := (tangentStructure S).fiberCoordinates.equiv (c (a i)) (hc (a i)) _ hz'
      let v := J.symm (Pi.single j 1)
      let w := K.symm (Pi.single j 1)
      let I' := Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion R' A.domain
      let I := Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion R D.domain
      have hY := Y.lifts i j z J ((tangentStructure T).fiberCoordinates.isCoordinates _ _ _ hz)
      have hX := X.lifts (a i) j z' K ((tangentStructure S).fiberCoordinates.isCoordinates _ _ _ hz')
      have hhorizontal' := hhorizontal z.val (ω'.horizontalLift z.val v).val
        (ω'.horizontalLift z.val v).property
      have hbp : F.bundle.proj z'.val = projection p (F'.bundle.proj z.val) :=
        (congrArg F.bundle.proj hez).trans (hbase z.val)
      have hcoords : differential T S (projection p) hπ.2.1 (F'.bundle.proj z.val) v = (hbp ▸ w) :=
        chartCoordinate_related hπ.2.1 (c (a i)) (d i) hbp K J
          ((tangentStructure S).fiberCoordinates.isCoordinates _ _ _ hz')
          ((tangentStructure T).fiberCoordinates.isCoordinates _ _ _ hz)
          (SmoothManifolds.CoveringStructure.lifted_chart_germ (projection p) (hsheet i) (c (a i))
            ((hsource i) ▸ hz)) _
      have hbSquare := FramePullback.differential_commutes hf.2.1 F'.bundle.smooth_proj
        F.bundle.smooth_proj hπ.2.1 hbase z.val (ω'.horizontalLift z.val v).val
      change (hbase z.val ▸ projectionDifferential F (f z.val)
        (differential R' R f hf.2.1 z.val (ω'.horizontalLift z.val v).val)) =
        differential T S (projection p) hπ.2.1 (F'.bundle.proj z.val)
          (projectionDifferential F' z.val (ω'.horizontalLift z.val v).val) at hbSquare
      rw [ω'.horizontalLift_projects] at hbSquare
      have hprojected : HEq w (projectionDifferential F (f z.val)
          (differential R' R f hf.2.1 z.val (ω'.horizontalLift z.val v).val)) :=
        (eqRec_heq hbp w).symm.trans
          ((heq_of_eq (hcoords.symm.trans hbSquare.symm)).trans (eqRec_heq (hbase z.val) _))
      have hlift : HEq (ω.horizontalLift z'.val w).val
          (differential R' R f hf.2.1 z.val (ω'.horizontalLift z.val v).val) :=
        horizontal_eq_of_projection (V := TangentSpace R) (W := TangentSpace S)
          F.bundle.proj (fun q => horizontalSpace F.bundle ω.connection q)
          (fun q => ω.horizontalLift q) (projectionDifferential F)
          ω.horizontalLift_projects hez w _ hhorizontal' hprojected
      have hsquare := FramePullback.differential_commutes hes I' I hf.2.1 he z (A.field.val z)
      have hpushed := congrArg (differential R' R f hf.2.1 z.val) hY
      apply (openInclusion_differential_bijective R D.domain z').1
      apply eq_of_heq
      exact (eqRec_heq hez _).symm.trans
        ((heq_of_eq (hsquare.trans hpushed)).trans (hlift.symm.trans (heq_of_eq hX.symm)))
    exact localFlow_conjugate f e he hes hes' rel (inverse_related e hes hes' rel) q t
  refine ⟨X, Y, a, sheet, htarget, hsheet, fun _ => rfl, hall, hdisj, ?_, ?_⟩
  · rintro ⟨i,j⟩ t q ht
    have hm := ht
    obtain ⟨⟨s,z⟩, _, hz⟩ := hm
    have hzq : z.val = q := congrArg Prod.snd hz
    have hq : q ∈ (Y.field (i,j)).domain := hzq ▸ z.property
    exact ⟨(compare i j ⟨q,hq⟩ t).1.mp ht, (compare i j ⟨q,hq⟩ t).2 ht⟩
  · rintro ⟨i,j⟩ t q ht
    have hm := ht
    obtain ⟨⟨s,z⟩, _, hz⟩ := hm
    have hzq : z.val = f q := congrArg Prod.snd hz
    have hq : f q ∈ (X.field (i,j)).domain := hzq ▸ z.property
    have hbaseq : projection p (F'.bundle.proj q) ∈ (c i).source :=
      hbase q ▸ (show F.bundle.proj (f q) ∈ (c i).source from hq)
    obtain ⟨k, hk, hqk⟩ := hall i (F'.bundle.proj q) hbaseq
    have hqy : q ∈ (Y.field (k,j)).domain := by
      change F'.bundle.proj q ∈ (d k).source
      rw [hsource k]
      exact hqk
    have hx : (t, f q) ∈ flowDomain (X.field (a k,j)) := hk.symm ▸ ht
    have hy := (compare k j ⟨q,hqy⟩ t).1.mpr hx
    exact ⟨(k,j), by simp [hk], hy, hk ▸ (compare k j ⟨q,hqy⟩ t).2 hy⟩

end Pullback

end Geo0702.Holonomy.LiftedCoordinateFlows
