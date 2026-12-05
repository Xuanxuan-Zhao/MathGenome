import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FrobeniusCoordinates
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DistributionInvolutivity
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.Frobenius

/-! Adapted product charts and integral plaques for GEO-06 C06.08. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.FrobeniusCoordinates

open _root_.SmoothManifolds (ModelKind differential differential_spec differential_jacobian
  manifoldContDiffAt_iff_oneChart)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.DistributionData
  _root_.SmoothManifolds.FrobeniusData Set Filter
open _root_.SmoothManifolds.Frobenius
open Specs.Geo06.FrobeniusCoordinates
open scoped Topology

universe u

theorem adapted_coordinates : adapted_coordinatesType.{u} :=
  _root_.SmoothManifolds.Frobenius.adapted_coordinates

private def splitCoordinates {n k : ℕ} (hk : k ≤ n) (x : ModelSpace n .euclidean) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k)) :=
  (WithLp.toLp 2 (longitudinalProjection hk x.val),
    WithLp.toLp 2 (transverseCoordinates k x.val))

private def joinCoordinates {n k : ℕ} (hk : k ≤ n)
    (v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k))) :
    ModelSpace n .euclidean :=
  modelPoint (sliceInsertion hk (WithLp.ofLp v.2) (WithLp.ofLp v.1))

private theorem continuous_splitCoordinates {n k : ℕ} (hk : k ≤ n) :
    Continuous (splitCoordinates hk) := by
  have ht : Continuous (transverseCoordinates (n := n) k) :=
    continuous_pi fun i => continuous_apply (⟨k + i.val, by omega⟩ : Fin n)
  exact ((PiLp.continuous_toLp 2 _).comp
    ((longitudinalProjection hk).continuous.comp continuous_subtype_val)).prodMk
    ((PiLp.continuous_toLp 2 _).comp (ht.comp continuous_subtype_val))

private theorem continuous_joinCoordinates {n k : ℕ} (hk : k ≤ n) :
    Continuous (joinCoordinates hk) := by
  apply (continuous_modelPoint n).comp
  apply continuous_pi
  intro j
  by_cases h : j.val < k
  · simp only [sliceInsertion, dite_eq_left h]
    exact (PiLp.continuous_apply 2 _ (⟨j.val, h⟩ : Fin k)).comp continuous_fst
  · simp only [sliceInsertion, dite_eq_right h]
    exact (PiLp.continuous_apply 2 _ (⟨j.val-k, by omega⟩ : Fin (n-k))).comp continuous_snd

private theorem join_splitCoordinates {n k : ℕ} (hk : k ≤ n)
    (x : ModelSpace n .euclidean) : joinCoordinates hk (splitCoordinates hk x) = x := by
  apply Subtype.ext
  exact sliceInsertion_projection hk _ x.val rfl

theorem adapted_product_coordinates : adapted_product_coordinatesType.{u} := by
  intro n k M _ S C D hD p
  obtain ⟨e, he, hp, hAdapt⟩ := (adapted_coordinates D).mp hD p
  have hk := (D.smooth p).1
  let v := splitCoordinates hk (e p)
  let W := joinCoordinates hk ⁻¹' e.target
  have hW : IsOpen W := e.open_target.preimage (continuous_joinCoordinates hk)
  have hv : v ∈ W := by
    change joinCoordinates hk (splitCoordinates hk (e p)) ∈ e.target
    rw [join_splitCoordinates]
    exact e.map_source hp
  obtain ⟨V₁, hV₁, V₂, hV₂, hVW⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds hv)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV₁
  obtain ⟨s, hs, hsV⟩ := Metric.mem_nhds_iff.mp hV₂
  let B := splitCoordinates hk ⁻¹' (Metric.ball v.1 r ×ˢ Metric.ball v.2 s)
  have hB : IsOpen B :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage (continuous_splitCoordinates hk)
  have hBe : B ⊆ e.target := by
    intro x hx
    have hx' : joinCoordinates hk (splitCoordinates hk x) ∈ e.target :=
      hVW ⟨hrV hx.1, hsV hx.2⟩
    rwa [join_splitCoordinates] at hx'
  let U := e.source ∩ e ⁻¹' B
  have hU : IsOpen U := e.isOpen_inter_preimage hB
  let d := e.restr U
  have hd := chart_restr_mem S e he U
  have hpB : e p ∈ B := ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hs⟩
  refine ⟨d, hd, hk, ?_, ?_, r, s, hr, hs, ?_⟩
  · rw [e.restr_source' U hU]
    exact ⟨hp, hp, hpB⟩
  · intro q hq w
    rw [fiberCoordinates_restr C.tangent e he U q hq]
    exact hAdapt q hq.1 w
  · intro x
    change x ∈ d.target ↔ x ∈ B
    change (x ∈ e.target ∧ e.symm x ∈ interior U) ↔ x ∈ B
    rw [hU.interior_eq]
    constructor
    · rintro ⟨hx, _, hxB⟩
      change e (e.symm x) ∈ B at hxB
      rwa [e.right_inv hx] at hxB
    · intro hx
      have hxe := hBe hx
      refine ⟨hxe, e.map_target hxe, ?_⟩
      change e (e.symm x) ∈ B
      rwa [e.right_inv hxe]

theorem integral_slices : integral_slicesType.{u} := by
  classical
  intro n k M _ S C D e he hAdapt z
  let A := coordinateSlice e k z
  change ∃ T : SmoothManifold k .euclidean A, _
  cases isEmpty_or_nonempty A with
  | inl hempty =>
    let := hempty
    obtain ⟨T⟩ := smoothManifold_of_isEmpty (d := k) (P := A)
    have hSmooth : IsSmoothMap T S (Subtype.val : A → M) := fun q => isEmptyElim q
    refine ⟨T, hSmooth, ?_, fun h => isEmptyElim (Classical.choice h)⟩
    exact (DistributionInvolutivity.smooth_integral_immersion_iff T D _ hSmooth).2
      (fun q => isEmptyElim q)
  | inr hnonempty =>
    let := hnonempty
    let := S.topologicalManifold.hausdorff
    let := S.topologicalManifold.secondCountable
    have hk : k ≤ n := (D.smooth (Classical.choice hnonempty).val).1
    let c : ModelChart k .euclidean A := sliceChart e hk z
    have hcFull : c.source = univ := sliceChart_source e hk z
    obtain ⟨T, hc⟩ := smoothManifold_of_fullChart c hcFull
    have hcAt (q : A) : q ∈ c.source := hcFull.symm ▸ mem_univ q
    have hcoord (q : A) : sliceInsertion hk z (c q).val = (e q.val).val :=
      sliceInsertion_projection hk z _ q.property.2
    have hSmooth : IsSmoothMap T S (Subtype.val : A → M) := by
      intro q
      apply (manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
        T.smoothStructure.property.1 S.smoothStructure.property.1 _ q).mpr
      exact ⟨continuous_subtype_val.continuousAt, c, hc, e, he, hcAt q, q.property.1,
        univ, isOpen_univ, mem_univ _, sliceInsertion hk z,
        (contDiff_sliceInsertion hk z).contDiffOn, Eventually.of_forall hcoord⟩
    refine ⟨T, hSmooth, ?_, fun _ => ⟨hk, c, hc, hcFull, fun _ => rfl⟩⟩
    apply (DistributionInvolutivity.smooth_integral_immersion_iff T D _ hSmooth).2
    intro q
    let L := differential T S Subtype.val hSmooth q
    change Function.Injective L ∧ LinearMap.range L = D.fiber q.val
    obtain ⟨E, hE⟩ := _root_.SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates T q c hc (hcAt q)
    let F := C.tangent.fiberCoordinates.equiv e he q.val q.property.1
    have hsquare (w : TangentSpace T q) : F (L w) = longitudinalInclusion hk (E w) := by
      have h := differential_jacobian T S Subtype.val hSmooth q L
        (differential_spec T S Subtype.val hSmooth q) c e hc he (hcAt q) q.property.1 E F hE
        (C.tangent.fiberCoordinates.isCoordinates e he q.val q.property.1)
        univ (sliceInsertion hk z) isOpen_univ (mem_univ _)
        (contDiff_sliceInsertion hk z).contDiffOn (Eventually.of_forall hcoord) w
      rwa [(hasFDerivAt_sliceInsertion hk z (c q).val).fderiv] at h
    constructor
    · intro v w hvw
      apply E.injective
      have h := congrArg (fun x => longitudinalProjection hk (F x)) hvw
      simpa only [hsquare, longitudinalProjection_inclusion] using h
    · ext v
      rw [hAdapt q.val q.property.1 v, ← range_longitudinalInclusion hk]
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨E w, (hsquare w).symm⟩
      · rintro ⟨w, hw⟩
        refine ⟨E.symm w, F.injective ?_⟩
        rwa [hsquare, LinearEquiv.apply_symm_apply]

theorem integral_immersions_through : integral_immersions_throughType.{u} := by
  intro n k M _ S C D h p
  obtain ⟨e, he, hp, hAdapt⟩ := h p
  let z := transverseCoordinates k (e p).val
  let A := coordinateSlice e k z
  have hpA : p ∈ A := ⟨hp, rfl⟩
  obtain ⟨T, _, hIntegral, _⟩ := integral_slices D e he hAdapt z
  exact ⟨A, inferInstance, .euclidean, T.smoothStructure.val, Subtype.val, ⟨p, hpA⟩,
    hIntegral, rfl⟩

end Geo06.FrobeniusCoordinates
