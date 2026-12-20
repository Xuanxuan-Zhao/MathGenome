import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.RoughOperator
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Divergence
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCalculus
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.RoughLaplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

noncomputable section

open SmoothManifolds (ModelKind scalarContDiffAt_iff)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.ModelData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.FrameData
  SmoothManifolds.SectionExtensionData SmoothManifolds.BundleOperationsData SmoothManifolds.MapData
open SmoothManifolds.SectionExtension SmoothManifolds.ConstantRankBundles
open SmoothManifolds.MetricSplittings (metricEquiv metricIso metric_map_smooth)
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.Geometry.ConnectionForms (pointDerivative_global section_zero_apply
  local_frame_representative locality_section)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis orthonormal_repr trace_basis
  sharp_pairing)
open P202.Geometry.InducedConnections (dual_smooth_of_evaluations)
open P202.ScalarData (divergence)
open Specs.Geo0702.Core.RoughLaplacian
open scoped Topology
open Filter MeasureTheory

namespace Geo0702

universe u v w z

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

private theorem trace_apply (g : RiemannianMetric S) (p : M)
    {W : Type z} [AddCommGroup W] [Module ℝ W]
    (A : TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] W) (f : W →ₗ[ℝ] ℝ) :
    f (RoughData.metricTrace g p A) = P202.RicciData.metricTrace g p (A.compr₂ f) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
  rw [bundleMetricTrace_orthonormal g p A b hb, map_sum,
    P202.Geometry.RicciScalarBianchi.metricTrace_orthonormal g p b hb]
  rfl

private theorem trace_coordinates (g : RiemannianMetric S) (c : TangentIndex S) (p : M)
    (hp : p ∈ (tangentBundle S).baseSet c)
    {W : Type z} [AddCommGroup W] [Module ℝ W]
    (A : TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] W) :
    RoughData.metricTrace g p A =
      ∑ i, ∑ j, (metricMatrix g c p)⁻¹ i j •
        A (coordinateVector c i p) (coordinateVector c j p) := by
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext
  intro f
  change f (RoughData.metricTrace g p A) = f _
  rw [trace_apply, P202.Geometry.RicciScalarBianchi.metricTrace_coordinates g c p hp]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem connectionCodifferential_frame : CodifferentialFrameType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B g L C T p b e hb he
  unfold RoughData.connectionCodifferential
  rw [bundleMetricTrace_orthonormal g p _ b hb]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← he i, bundleFormDerivativeAt_rule L C T p (e i) (e i)]

theorem bundleOneFormPairing_frame : PairingFrameType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B g h T U p b hb
  exact P202.Geometry.RicciScalarBianchi.metricTrace_orthonormal g p b hb _

private theorem local_coordinate_fields (p : M) (c : TangentIndex S)
    (hp : p ∈ (tangentBundle S).baseSet c) :
    ∃ e : Fin n → Field S,
      ∀ᶠ q in 𝓝 p, ∀ j, (e j).val q = coordinateVector c j q := by
  let b := trivializationFrame (tangentBundle S) c
  obtain ⟨e, he⟩ := local_frame_representative (tangentBundle S) b ⟨p, hp⟩
  have ho : IsOpen ((tangentBundle S).baseSet c) :=
    (tangentBundle S).trivialization_baseSet c ▸ ((tangentBundle S).trivialization c).open_baseSet
  refine ⟨e, ?_⟩
  filter_upwards [ho.mem_nhds hp, Filter.eventually_all.mpr he] with q hq heq
  intro j
  rw [heq j, totalSection_of_mem _ q hq]
  exact P202.Geometry.LeviCivita.trivializationFrame_section c j ⟨q, hq⟩

theorem connectionCodifferential_smooth : CodifferentialSmoothType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B g L C T p
  obtain ⟨c, hp⟩ := (tangentBundle S).covers p
  obtain ⟨e, he⟩ := local_coordinate_fields p c hp
  have ho : IsOpen ((tangentBundle S).baseSet c) :=
    (tangentBundle S).trivialization_baseSet c ▸ ((tangentBundle S).trivialization c).open_baseSet
  let D (i j : Fin n) := RoughData.derivativeEvaluation L C T (e i) (e j)
  let A (i j : Fin n) (q : M) := (metricMatrix g c q)⁻¹ i j
  let SmoothAt (s : (q : M) → E q) :=
    ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun q => (⟨q, s q⟩ : Bundle.TotalSpace (Euclidean r) E)) p
  have term (i j : Fin n) :
      SmoothAt (fun q => A i j q • (D i j).val q) :=
    section_smul_smoothAt B
      ((scalarContDiffAt_iff _ _ _ _).mpr
        (P202.Geometry.ScalarCalculus.inverse_metric_smooth g c ⟨p, hp⟩ i j)) ((D i j).property p)
  have sum_smooth (s : Finset (Fin n × Fin n)) :
      SmoothAt (fun q => ∑ ij ∈ s, A ij.1 ij.2 q • (D ij.1 ij.2).val q) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using smoothSection_zero B p
    | insert ij s hij hs =>
      simpa only [Finset.sum_insert hij] using section_add_smoothAt B (term ij.1 ij.2) hs
  have hsum := sum_smooth Finset.univ
  apply section_smoothAt_congr B
    (section_smul_smoothAt B ((scalarContDiffAt_iff _ _ _ _).mpr
      (VectorSmoothAt.const S.smoothStructure.val (-1 : ℝ) p)) hsum)
  filter_upwards [ho.mem_nhds hp, he] with q hq heq
  unfold RoughData.connectionCodifferential
  rw [trace_coordinates g c q hq]
  rw [neg_one_smul, neg_inj, ← Finset.univ_product_univ, Finset.sum_product]
  unfold A D
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← heq i, ← heq j, bundleFormDerivativeAt_rule L C T q (e i) (e j)]

theorem roughLaplacian_smooth : LaplacianSmoothType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B g L C s
  exact connectionCodifferential_smooth g L C (sectionDerivative C s)

private theorem metric_pair_smooth (h : SmoothFiberMetric B) (s t : Section B) :
    VectorSmooth S.smoothStructure.val (fun p => h.form p (s.val p) (t.val p)) := by
  obtain ⟨D⟩ := Geo0702.BundleCalculus.dual_bundle_exists B
  letI := D.space.topology
  let lam : Section D.space.bundle :=
    ⟨fun p => metricEquiv B h p (s.val p), fun p =>
      SmoothManifolds.manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
        (s.property p) (metric_map_smooth B h D ⟨p, s.val p⟩)⟩
  exact P202.Geometry.InducedConnections.pairing_smooth B D lam t

private theorem pairingField_exists (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (s : Section B) (T : BundleOneForm B) :
    ∃ V : Field S, IsPairingField g h s T V := by
  let lam (p : M) : Module.Dual ℝ (TangentSpace S p) :=
    (h.form p (s.val p)).comp (T.val p)
  let D := P202.ConnectionData.cotangentDual S
  have hl : SmoothSection (P202.ConnectionData.cotangentBundle S) lam :=
    dual_smooth_of_evaluations (tangentBundle S) D lam
      (fun X => metric_pair_smooth h s (T.evaluate X))
  let e := metricIso (tangentBundle S) g D
  refine ⟨⟨fun p => (metricEquiv (tangentBundle S) g p).symm (lam p), ?_⟩, ?_⟩
  · intro p
    exact SmoothManifolds.manifoldContDiffAt_comp
      (P202.ConnectionData.cotangentBundle S).totalManifold.smoothStructure.property.1.1
      (hl p) (e.inverse_smooth ⟨p, lam p⟩)
  · intro p x
    exact sharp_pairing g p (lam p) x

theorem pairing_divergence : DivergenceIdentityType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B g h L C s T hL hC
  obtain ⟨V, hV⟩ := pairingField_exists g h s T
  refine ⟨V, hV, fun p => ?_⟩
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
  let e (i : Fin n) := fieldLift (S := S) p (b i)
  have he (i : Fin n) : (e i).val p = b i := fieldLift_value p (b i)
  rw [bundleOneFormPairing_frame g h (sectionDerivative C s) T p b hb,
    connectionCodifferential_frame g L C T p b e hb he]
  unfold divergence
  rw [trace_basis b]
  simp only [orthonormal_repr g p b hb, map_neg, map_sum, sub_neg_eq_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hsym (x : TangentSpace S p) : pairing g p (b i) x = pairing g p x (b i) :=
    g.symmetric p _ _
  rw [hsym, ← he i, pointDerivative_global (tangentBundle S) L V p (e i)]
  change pairing g p ((L.cov (e i) V).val p) ((e i).val p) =
      h.form p (pointDerivative C s.val p ((e i).val p)) (T.val p ((e i).val p)) +
        h.form p (s.val p) ((RoughData.derivativeEvaluation L C T (e i) (e i)).val p)
  rw [pointDerivative_global B C s p (e i)]
  have hd := hL.2 (e i) V (e i) p
  rw [show (fun q => pairing g q (V.val q) ((e i).val q)) =
      (fun q => h.form q (s.val q) ((T.evaluate (e i)).val q)) from
    funext fun q => hV q ((e i).val q)] at hd
  rw [hC (e i) s (T.evaluate (e i)) p, hV] at hd
  change _ = _ + h.form p (s.val p)
    ((C.cov (e i) (T.evaluate (e i))).val p - T.val p ((L.cov (e i) (e i)).val p))
  simp only [map_sub]
  simp only [RoughData.evaluate_apply] at hd
  linarith

private theorem oneFormPairing_smooth (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (T U : BundleOneForm B) :
    VectorSmooth S.smoothStructure.val (fun p => RoughData.oneFormPairing g h p (T.val p) (U.val p)) := by
  intro p
  obtain ⟨c, hp⟩ := (tangentBundle S).covers p
  obtain ⟨e, he⟩ := local_coordinate_fields p c hp
  have ho : IsOpen ((tangentBundle S).baseSet c) :=
    (tangentBundle S).trivialization_baseSet c ▸ ((tangentBundle S).trivialization c).open_baseSet
  have hs : VectorSmoothAt S.smoothStructure.val (fun q =>
    ∑ i : Fin n, ∑ j : Fin n, (metricMatrix g c q)⁻¹ i j *
      h.form q ((T.evaluate (e i)).val q) ((U.evaluate (e j)).val q)) p := by
    apply VectorSmoothAt.sum
    intro i
    apply VectorSmoothAt.sum
    intro j
    exact ((P202.Geometry.ScalarCalculus.inverse_metric_smooth g c ⟨p, hp⟩ i j).prod
      (metric_pair_smooth h (T.evaluate (e i)) (U.evaluate (e j)) p)).postcomp
      (contDiff_fst.mul contDiff_snd)
  apply hs.congr
  filter_upwards [ho.mem_nhds hp, he] with q hq heq
  change _ = P202.RicciData.metricTrace g q ((h.form q).compl₁₂ (T.val q) (U.val q))
  rw [P202.Geometry.RicciScalarBianchi.metricTrace_coordinates g c q hq]
  simp only [RoughData.evaluate_apply, heq, LinearMap.compl₁₂_apply]

omit [∀ p, Module ℝ (E p)] in
private theorem eventually_zero_off_support {p : M} (s : (q : M) → E q)
    (hp : p ∉ sectionSupport s) : ∀ᶠ q in 𝓝 p, s q = 0 := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with q hq
  by_contra hnz
  exact hq (subset_closure hnz)

private theorem sectionDerivative_zero (C : Connection B) (s : Section B) (p : M)
    (hp : p ∉ sectionSupport s.val) : (sectionDerivative C s).val p = 0 := by
  ext x
  have hz : ∀ᶠ q in 𝓝 p, s.val q = (0 : Section B).val q := by
    simpa only [section_zero_apply] using eventually_zero_off_support s.val hp
  have hd := locality_section B C (fieldLift (S := S) p x) s 0 p hz
  rw [map_zero, section_zero_apply, ← pointDerivative_global B C s p, fieldLift_value] at hd
  exact hd

private theorem codifferential_zero (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (C : Connection B) (T : BundleOneForm B) (p : M)
    (hp : p ∉ formSupport T) : connectionCodifferential g L C T p = 0 := by
  have hT := eventually_zero_off_support T.val hp
  have hEval (X : Field S) : ∀ᶠ q in 𝓝 p, (T.evaluate X).val q = (0 : Section B).val q :=
    hT.mono (fun q hq => by simp [RoughData.evaluate_apply, hq, section_zero_apply])
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
  change RoughData.connectionCodifferential g L C T p = 0
  rw [connectionCodifferential_frame g L C T p b (fun i => fieldLift (S := S) p (b i)) hb
    (fun i => fieldLift_value p (b i))]
  have hz (X : Field S) : (RoughData.derivativeEvaluation L C T X X).val p = 0 := by
    have hd := locality_section B C X (T.evaluate X) 0 p (hEval X)
    rw [map_zero, section_zero_apply] at hd
    change (C.cov X (T.evaluate X)).val p - (T.evaluate (L.cov X X)).val p = 0
    rw [hd, (hEval (L.cov X X)).self_of_nhds, section_zero_apply, sub_self]
  simp only [hz, Finset.sum_const_zero, neg_zero]

private theorem pairingField_support (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (s : Section B) (T : BundleOneForm B) (V : Field S)
    (hV : IsPairingField g h s T V) :
    sectionSupport V.val ⊆ sectionSupport s.val ∩ formSupport T := by
  apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
  intro p hp
  constructor
  · by_contra hs
    have hzero := (eventually_zero_off_support s.val hs).self_of_nhds
    have hdiag := hV p (V.val p)
    rw [hzero, map_zero, LinearMap.zero_apply] at hdiag
    exact (ne_of_gt (g.positive p (V.val p) hp)) hdiag
  · by_contra ht
    have hzero := (eventually_zero_off_support T.val ht).self_of_nhds
    have hdiag := hV p (V.val p)
    rw [hzero, LinearMap.zero_apply, map_zero] at hdiag
    exact (ne_of_gt (g.positive p (V.val p) hp)) hdiag

theorem connection_formalAdjoint : FormalAdjointType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B g h L C s T hL hC hCompact hInterior
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : IsFiniteMeasureOnCompacts (Volume.measure g) :=
    ⟨fun K hK => (Volume.measure_regular g).2.1 K hK⟩
  let f (p : M) := RoughData.oneFormPairing g h p ((sectionDerivative C s).val p) (T.val p)
  let k (p : M) := h.form p (s.val p) (connectionCodifferential g L C T p)
  let U := sectionSupport s.val ∩ formSupport T
  have hU : IsClosed U := isClosed_closure.inter isClosed_closure
  have hf : tsupport f ⊆ U := by
    apply closure_minimal _ hU
    intro p hp
    constructor
    · by_contra hs
      obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
      apply hp
      unfold f
      rw [bundleOneFormPairing_frame g h (sectionDerivative C s) T p b hb]
      simp [sectionDerivative_zero C s p hs]
    · by_contra ht
      have hz := (eventually_zero_off_support T.val ht).self_of_nhds
      obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
      apply hp
      unfold f
      rw [bundleOneFormPairing_frame g h (sectionDerivative C s) T p b hb]
      simp [hz]
  have hk : tsupport k ⊆ U := by
    apply closure_minimal _ hU
    intro p hp
    constructor
    · by_contra hs
      have hz := (eventually_zero_off_support s.val hs).self_of_nhds
      exact hp (by simp [k, hz])
    · by_contra ht
      exact hp (by simp [k, codifferential_zero g L C T p ht])
  let t : Section B := ⟨connectionCodifferential g L C T, connectionCodifferential_smooth g L C T⟩
  have cf : Continuous f := continuous_iff_continuousAt.mpr
    (fun p => (oneFormPairing_smooth g h (sectionDerivative C s) T p).1)
  have ck : Continuous k := continuous_iff_continuousAt.mpr
    (fun p => (metric_pair_smooth h s t p).1)
  have fi := cf.integrable_of_hasCompactSupport (μ := Volume.measure g)
    (hCompact.of_isClosed_subset isClosed_closure hf)
  have ki := ck.integrable_of_hasCompactSupport (μ := Volume.measure g)
    (hCompact.of_isClosed_subset isClosed_closure hk)
  obtain ⟨V, hV, hdiv⟩ := pairing_divergence g h L C s T hL hC
  have hVS := pairingField_support g h s T V hV
  have hzero := (Geo0702.Divergence.integral_divergence_zero g L hL V
    (hCompact.of_isClosed_subset isClosed_closure hVS) (hVS.trans hInterior)).2
  have heq : divergence L V = fun p => f p - k p := funext hdiv
  rw [heq, integral_sub fi ki] at hzero
  exact ⟨fi, ki, sub_eq_zero.mp hzero⟩

theorem roughLaplacian_energy : ClosedEnergyType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B g h L C s hL hC hClosed
  letI : MeasurableSpace M := borel M
  let T := sectionDerivative C s
  have hc : IsCompact (sectionSupport s.val ∩ formSupport T) :=
    hClosed.1.of_isClosed_subset (isClosed_closure.inter isClosed_closure) (Set.subset_univ _)
  have hi : sectionSupport s.val ∩ formSupport T ⊆
      (SmoothManifolds.BoundaryData.intrinsicBoundary S)ᶜ := by rw [hClosed.2]; simp
  have he := (connection_formalAdjoint g h L C s T hL hC hc hi).2.2.symm
  convert he using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => h.symmetric p _ _)

end Geo0702
