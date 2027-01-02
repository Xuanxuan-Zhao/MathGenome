import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.IndexMinimizer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.IndexCutoff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.IndexPaths
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GrowthIndex

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength
namespace IndexGeometry.GEO12.GrowthIndex

def ends (b H : ℝ) (t : ℝ) :=
  (Icc 0 b).indicator (fun _ => H) t + (Icc (1-b) 1).indicator (fun _ => H) t

theorem ends_integral {b : ℝ} (hb : 0 < b) (hb' : b < 1) (H : ℝ) :
    IntegrableOn (ends b H) Geometry.unitInterval ∧
    (∫ t in Geometry.unitInterval, ends b H t) = 2*b*H := by
  have l : IntegrableOn (fun _ => H) (Icc 0 b) := continuousOn_const.integrableOn_Icc
  have r : IntegrableOn (fun _ => H) (Icc (1-b) 1) := continuousOn_const.integrableOn_Icc
  have u := (l.integrable_indicator measurableSet_Icc).integrableOn (s := Geometry.unitInterval)
  have v := (r.integrable_indicator measurableSet_Icc).integrableOn (s := Geometry.unitInterval)
  refine ⟨u.add v, ?_⟩
  unfold ends
  rw [integral_add u v, setIntegral_indicator measurableSet_Icc,
    setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right (show Icc 0 b ⊆ Geometry.unitInterval from
      Icc_subset_Icc le_rfl hb'.le),
    inter_eq_self_of_subset_right (show Icc (1-b) 1 ⊆ Geometry.unitInterval from
      Icc_subset_Icc (by linarith) le_rfl)]
  simp [Real.volume_real_Icc, hb.le, smul_eq_mul]
  ring

theorem remainder {b H t : ℝ} (hb : 0 < b) (hH : 0 ≤ H)
    (ht : t ∈ Geometry.unitInterval) {R : ℝ} (hR : R ≤ H) :
    R - IndexCutoff.cut b t ^ 2 * R ≤ ends b H t := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hr : 0 ≤ IndexCutoff.cut b t := le_min zero_le_one (le_min (div_nonneg ht0 hb.le)
    (div_nonneg (sub_nonneg.mpr ht1) hb.le))
  have hs : IndexCutoff.cut b t ≤ 1 := min_le_left _ _
  have hk : R - IndexCutoff.cut b t ^ 2 * R ≤ H := by
    have h := mul_le_mul_of_nonneg_left hR (show 0 ≤ 1 - IndexCutoff.cut b t ^ 2 by nlinarith)
    nlinarith [mul_nonneg (sq_nonneg (IndexCutoff.cut b t)) hH]
  unfold ends
  by_cases hl : t ∈ Icc 0 b
  · rw [indicator_of_mem hl]
    exact hk.trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hH) _))
  rw [indicator_of_notMem hl, zero_add]
  by_cases h : t ∈ Icc (1-b) 1
  · rwa [indicator_of_mem h]
  have h1 : b ≤ t := le_of_not_ge fun he => hl ⟨ht0, he⟩
  have h2 : t ≤ 1-b := le_of_not_ge fun he => h ⟨he, ht1⟩
  simp [indicator_of_notMem h, IndexCutoff.middle hb h1 h2]

def Weighted (n : ℕ) (R : ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → 2*b < 1 →
    (∫ t in Geometry.unitInterval, IndexCutoff.cut b t ^ 2 * R t) ≤ 2*n/b

theorem remove_weight {R : ℝ → ℝ} {n : ℕ} (hw : Weighted n R)
    {b H : ℝ} (hb : 0 < b) (hb' : 2*b < 1) (hH : 0 ≤ H)
    (hR : ∀ t ∈ Geometry.unitInterval, R t ≤ H)
    (hi : IntegrableOn R Geometry.unitInterval) :
    (∫ t in Geometry.unitInterval, R t) ≤ 2*n/b + 2*b*H := by
  obtain ⟨he,heq⟩ := ends_integral hb (by linarith) H
  have hc : Continuous (fun t => IndexCutoff.cut b t ^ 2) :=
    (IndexCutoff.cut_cont b).pow 2
  have hj : IntegrableOn (fun t => IndexCutoff.cut b t ^ 2 * R t) Geometry.unitInterval :=
    hi.continuousOn_mul hc.continuousOn isCompact_Icc
  have h := setIntegral_mono_on hi (hj.add he) measurableSet_Icc (fun t ht =>
    sub_le_iff_le_add'.mp (remainder hb hH ht (hR t ht)))
  refine h.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hj he, heq]
  exact add_le_add_left (hw b hb hb') _

theorem scalar_bound {R : ℝ → ℝ} {n : ℕ} (hw : Weighted n R)
    {d D a : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D) (ha : 0 < a)
    (hR : ∀ t ∈ Geometry.unitInterval, R t ≤ D / a^2 * d^2) :
    (∫ t in Geometry.unitInterval, R t) ≤ (2*n + 2*D + 1) / a * d := by
  by_cases hi : IntegrableOn R Geometry.unitInterval
  · by_cases hl : 2*a < d
    · have hd' : 0 < d := by linarith
      have hb : 0 < a/d := by positivity
      have hb' : 2*(a/d) < 1 := by rw [← mul_div_assoc, div_lt_iff₀ hd']; linarith
      refine (remove_weight hw hb hb' (by positivity : 0 ≤ D / a^2 * d^2) hR hi).trans ?_
      calc
        _ = (2*n + 2*D) / a * d := by field_simp
        _ ≤ _ := by gcongr ?_ / a * d; linarith
    · have hc : IntegrableOn (fun _ => D / a^2 * d^2) Geometry.unitInterval :=
        continuousOn_const.integrableOn_Icc
      refine (setIntegral_mono_on hi hc measurableSet_Icc hR).trans ?_
      rw [setIntegral_const]
      simp only [Geometry.unitInterval, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, one_smul]
      calc
        _ = (D * (d/a)) / a * d := by ring
        _ ≤ _ := by
          have hh : d/a ≤ 2 := (div_le_iff₀ ha).mpr (le_of_not_gt hl)
          gcongr
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [integral_undef hi]
    positivity

variable {M : Manifold}

def along (k : RiemannianMetric M) (c : ℝ → M) (t : ℝ) :=
  ricci k (c t) (velocity c Geometry.unitInterval t) (velocity c Geometry.unitInterval t)

theorem constant (N : Manifold) (k : RiemannianMetric N) (p : N) :
    distance k p p = 0 ∧ ∀ r ∈ Geometry.unitInterval,
      speedSq k (fun _ => p) Geometry.unitInterval r = 0 := by
  have hv (t : ℝ) : velocity (fun _ => p) Geometry.unitInterval t = 0 := by
    unfold velocity
    rw [mfderivWithin_const]
    rfl
  constructor
  · apply le_antisymm _ bot_le
    refine iInf_le_of_le (fun _ => p) (iInf_le_of_le contMDiffOn_const
      (iInf_le_of_le rfl (iInf_le_of_le rfl ?_)))
    simp [length, hv]
  · intros
    simp [speedSq, hv]

theorem assemble
    (segments : ∀ (N : Manifold), Closed N → ∀ (k : RiemannianMetric N)
      (p x : N), x ∈ connectedComponent p → p ≠ x →
      ∃ c : ℝ → N, ContMDiffOn 𝓘(ℝ, ℝ) N.model ∞ c Geometry.unitInterval ∧
        c 0 = p ∧ c 1 = x ∧ (∀ r ∈ Geometry.unitInterval,
          speedSq k c Geometry.unitInterval r = (distance k p x).toReal^2) ∧
        Weighted N.dim (along k c)) :
    Specs.IndexGeometry.GEO12.GrowthIndex.segment := by
  intro N D hN hD
  refine ⟨2*N.dim + 2*D + 1, by positivity, ?_⟩
  intro k a ha hRic p x hx
  by_cases he : p = x
  · subst x
    obtain ⟨hz,hs⟩ := constant N k p
    simp only [hz, ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    refine ⟨fun _ => p, contMDiffOn_const, rfl, rfl, hs, integral_nonpos_of_ae ?_⟩
    filter_upwards [ae_restrict_mem (show MeasurableSet Geometry.unitInterval from
      measurableSet_Icc)] with t ht
    have hb := hRic p (velocity (fun _ => p) Geometry.unitInterval t)
    unfold speedSq at hs
    rw [hs t ht, mul_zero] at hb
    exact (le_abs_self _).trans hb
  obtain ⟨c,hc,hp,hx',hs,hw⟩ := segments N hN k p x hx he
  refine ⟨c,hc,hp,hx',hs,scalar_bound hw ENNReal.toReal_nonneg hD ha ?_⟩
  intro t ht
  rw [← hs t ht]
  exact (le_abs_self _).trans (hRic _ _)

open SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.TangentData (TangentSpace)
open P202.ConnectionData P202.LeviCivitaData
open P202.CurvatureData (CurvatureTensor RepresentsCurvature)
open P202.SecondVariationData (segmentTangent)
open Atlas

set_option maxHeartbeats 1200000

open scoped Topology
open Filter P202.Geometry SmoothManifolds.BundleOperationsData
set_option backward.isDefEq.respectTransparency false

/-- Ricci contraction commutes with changing the atlas by the identity.
The two atlas models need not have the same kind. -/
theorem change_atlas : ∀ (N : Manifold) (k : RiemannianMetric N), Closed N →
      ∀ (S : SmoothManifold N.dim .euclidean N) (m : P202.MetricData.RiemannianMetric S)
      (C : Connection (tangentBundle S)) (T : CurvatureTensor S)
      (e : ∀ p, TangentSpace S p ≃ₗ[ℝ] TangentSpace N.presentation p),
      IsSmoothMap N.presentation S id → IsSmoothMap S N.presentation id →
      (∀ p, SmoothManifolds.DifferentialData.IsDifferential S N.presentation id p
        (e p).toLinearMap) →
      (∀ p v w, P202.MetricData.pairing m p v w =
        k.g p ((tangentEquiv N p).symm (e p v)) ((tangentEquiv N p).symm (e p w))) →
      IsLeviCivita m C → RepresentsCurvature C T →
      ∀ p v, P202.RicciData.ricci T p v v =
        ricci k p ((tangentEquiv N p).symm (e p v)) ((tangentEquiv N p).symm (e p v)) := by
  intro N k _ S m C T e hto hfrom he hm hC hT
  obtain ⟨g,K,R,hg,hK,hR,_,_⟩ := Support.Geodesics.realization N k
  let L := fun p => (e p).toLinearMap
  have hi : SmoothManifolds.TensorData.IsLocalDiffeomorphism S N.presentation id :=
    ⟨hfrom, fun p => ⟨id,hto p,rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩⟩
  have hmet : P202.MetricData.IsMetricPreserving m g id L := by
    intro p v w
    rw [hm, ← hg]
    simp [L]
  intro p v
  have natural (u : TangentSpace S p) :
      e p (T.val p u v v) = R.val p (e p u) (e p v) (e p v) := by
    let X := CurvatureAlgebra.fieldLift (S := S) p u
    let Y := CurvatureAlgebra.fieldLift (S := S) p v
    obtain ⟨A,hA⟩ := LeviCivita.exists_related_germ id hi L he X p
    obtain ⟨B,hB⟩ := LeviCivita.exists_related_germ id hi L he Y p
    have cov (U V : Field S) (U' V' : Field N.presentation)
        (hu : ∀ᶠ q in 𝓝 p, L q (U.val q) = U'.val q)
        (hv : ∀ᶠ q in 𝓝 p, L q (V.val q) = V'.val q) :
        ∀ᶠ q in 𝓝 p, L q ((C.cov U V).val q) = (K.cov U' V').val q := by
      filter_upwards [hu.eventually_nhds,hv.eventually_nhds] with q h₁ h₂
      exact LeviCivita.connection_related_at TorsionAndMetric.torsion_apply id hi L
        he m g hmet C K hC hK U V U' V' q h₁ h₂
    have br : ∀ᶠ q in 𝓝 p, L q ((P202.TorsionMetricData.bracket X Y).val q) =
        (P202.TorsionMetricData.bracket A B).val q := by
      filter_upwards [hA.eventually_nhds,hB.eventually_nhds] with q h₁ h₂
      exact LeviCivita.bracket_related_at id hfrom L he X Y A B q h₁ h₂
    have h₁ := (cov _ _ _ _ hA (cov _ _ _ _ hB hB)).self_of_nhds
    have h₂ := (cov _ _ _ _ hB (cov _ _ _ _ hA hB)).self_of_nhds
    have h₃ := (cov _ _ _ _ br hB).self_of_nhds
    have hf : L p ((P202.CurvatureData.curvature C X Y Y).val p) =
        (P202.CurvatureData.curvature K A B B).val p := by
      simp only [P202.CurvatureData.curvature, ConnectionForms.section_add_apply,
        ConnectionForms.section_smul_apply, map_add, map_smul, h₁, h₂, h₃]
    rw [← hT X Y Y p, ← hR A B B p] at hf
    have ha : L p (X.val p) = A.val p := hA.self_of_nhds
    have hb : L p (Y.val p) = B.val p := hB.self_of_nhds
    rw [← ha, ← hb, show X.val p = u from CurvatureAlgebra.fieldLift_value p u,
      show Y.val p = v from CurvatureAlgebra.fieldLift_value p v] at hf
    exact hf
  rw [← Transport.ricci_eq k g K hg hK R hR, LinearEquiv.apply_symm_apply]
  let : AddCommGroup (TangentSpace S p) := Module.addCommMonoidToAddCommGroup ℝ
  let : AddCommGroup (TangentSpace N.presentation p) := Module.addCommMonoidToAddCommGroup ℝ
  let A : Module.End ℝ (TangentSpace S p) :=
    { toFun := fun u => T.val p u v v
      map_add' := by intros; simp only [map_add, LinearMap.add_apply]
      map_smul' := by intros; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let B : Module.End ℝ (TangentSpace N.presentation p) :=
    { toFun := fun u => R.val p u (e p v) (e p v)
      map_add' := by intros; simp only [map_add, LinearMap.add_apply]
      map_smul' := by intros; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hab : (e p).conj A = B := by
    apply LinearMap.ext
    intro w
    change e p (T.val p ((e p).symm w) v v) = R.val p w (e p v) (e p v)
    rw [natural, LinearEquiv.apply_symm_apply]
  change LinearMap.trace ℝ _ A = LinearMap.trace ℝ _ B
  rw [← hab]
  exact (LinearMap.trace_conj' A (e p)).symm

/-- A constant-speed minimizer on the unit interval satisfies the unweighted
Ricci bound, uniformly over all metrics and scales in the hypothesis. -/
theorem segment : Specs.IndexGeometry.GEO12.GrowthIndex.segment := by
  apply assemble
  intro N hN k p x hx hne
  let : CompactSpace N := hN.1
  obtain ⟨S,m,C,T,F,e,hto,hfrom,he,hm,hC,hT,hF⟩ :=
    Support.Geodesics.boundaryless N k hN.2
  obtain ⟨c,hp,hx',hc,hmin⟩ :=
    Support.IndexMinimizer.segment S m C F hC hF p x hx hne
  obtain ⟨hsm,hs,hv⟩ :=
    IndexPaths.paths N k hN S m C e hto hfrom he hm hC c hc hmin
  rw [hp,hx'] at hs
  refine ⟨c,hsm,hp,hx',hs,?_⟩
  have hw : Weighted N.dim (fun t => P202.RicciData.ricci T (c t)
      (segmentTangent S c 0 1 t) (segmentTangent S c 0 1 t)) :=
    IndexCutoff.weighted S m C T hC hT c hc hmin
  intro b hb hb'
  refine le_trans (le_of_eq ?_) (hw b hb hb')
  apply setIntegral_congr_fun (show MeasurableSet Geometry.unitInterval from measurableSet_Icc)
  intro t ht
  dsimp only [along]
  rw [change_atlas N k hN S m C T e hto hfrom he hm hC hT, hv t ht]

end IndexGeometry.GEO12.GrowthIndex
