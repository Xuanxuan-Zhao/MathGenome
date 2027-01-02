import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDModuliBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSectionSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSlice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceParallel

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Distributions
namespace IndexGeometry.GEO12.ASD.Moduli
open Geometry Gauge GaugeSpaces GaugeBundleAtlas ASDSlice Obstruction
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
  {dim : M.dim = 4} {A : Loc M r 1}


section
open Obstruction.Localization Obstruction.LocalTensor
local instance meas (M : Manifold) : MeasurableSpace M := borel M
local instance bor (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- The global comparison needs only local bounds, with constants
depending on the patch and no assumptions on the overlap multiplicity. -/
theorem patchBoundsOfLocal (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
    (Z : Presentation B q) (ν : Volume g)
    (localEst : ∀ i, ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (b : forms B 1) (v : Forms Z), (∀ i k, value (v i k) =ᵐ[ASDSlice.μ] localCoefficient b.val (Z.patch i) k) →
        let m := ν.μ.restrict (Z.patch i).region
        let t := lpNorm (Obstruction.Localization.length g b) q m + lpNorm (speed g A b) q m
        ‖v i‖ ≤ C * t ∧ t ≤ D * ‖v i‖) :
    ∃ C D : ℝ, ∀ b : Loc M r 1, (AdjointForm B b ∧ ∀ j x, x ∉ B.patch j → b j x = 0) →
      ∀ v : Forms Z, (∀ i k, value (v i k) =ᵐ[ASDSlice.μ] localCoefficient b (Z.patch i) k) →
        ‖v‖ ≤ C * wOne g A P (q : ℝ) G b ∧ wOne g A P (q : ℝ) G b ≤ D * ‖v‖ := by
  haveI := hc.1
  let R := fun i => (Z.patch i).region
  have hR (i) : MeasurableSet (R i) := (Z.opened i).measurableSet
  choose C D hC hD h using localEst
  refine ⟨∑ i, C i,∑ i, D i,fun u hu v hv => ?_⟩
  let b : forms B 1 := ⟨u,hu⟩
  change ‖v‖ ≤ _ * wOne g A P q G b.val ∧ wOne g A P q G b.val ≤ _ * ‖v‖
  have m : MemLp (Obstruction.Localization.length g b) q ν.μ :=
    (lengthContinuous hc o dim b).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have n : MemLp (speed g A b) q ν.μ :=
    (derivativePair_cont g asd.1 b b).sqrt.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [ν.wOne_eq hc asd P (by positivity : 0 < q) b]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => hC j) (add_nonneg lpNorm_nonneg lpNorm_nonneg))).mpr
    intro i
    refine (h i b v hv).1.trans (mul_le_mul ?_ ?_ (add_nonneg lpNorm_nonneg lpNorm_nonneg)
      (Finset.sum_nonneg fun j _ => hC j))
    · exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
    · exact add_le_add (ENNReal.toReal_mono m.ne (eLpNorm_mono_measure _ Measure.restrict_le_self))
        (ENNReal.toReal_mono n.ne (eLpNorm_mono_measure _ Measure.restrict_le_self))
  · refine (add_le_add (coverLp Fact.out R hR Z.cover m (fun _ => Real.sqrt_nonneg _))
      (coverLp Fact.out R hR Z.cover n (fun _ => Real.sqrt_nonneg _))).trans ?_
    rw [← Finset.sum_add_distrib,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (h i b v hv).2.trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (hD i))
end


open Obstruction.Localization Obstruction.LocalTensor
abbrev Slot (r : ℕ) := I × Fin r × Fin r
abbrev Order := SobolevIndex 4 1

def component (d : GaugeBundleAtlas.Patch B) (b : forms B 1) (j : Slot r) (x : X) :=
  localCoefficient b.val d j.1 x j.2.1 j.2.2

lemma componentSmooth (d : GaugeBundleAtlas.Patch B) (b : forms B 1) (j : Slot r) :
    ContDiffOn ℝ ∞ (component d b j) d.D := by
  let Y : TangentField M := fun y =>
    mfderiv 𝓘(ℝ,X) M.model d.param (d.coord y) (coordinateVector 4 j.1)
  have h := (b.property.1.1 d.frame).1 d.W d.openW d.sub
    (fun _ => Y) (fun _ => chartVector d _) j.2.1 j.2.2
  apply (h.comp d.smooth d.forward).contDiffOn.congr
  intro x hx
  simp only [component,localCoefficient,part,Function.comp_apply,Y]
  exact congrArg (fun t => part (b.val d.frame) (d.param x)
    (mfderiv 𝓘(ℝ,X) M.model d.param t (coordinateVector 4 j.1)) j.2.1 j.2.2) (d.left hx).symm

def entryJet (d : GaugeBundleAtlas.Patch B) (b : forms B 1) (j : Slot r × Order) :=
  multiPartial (component d b j.1) j.2.val

lemma jetMem (d : GaugeBundleAtlas.Patch B) (b : forms B 1) (j : Slot r × Order)
    (q : ℝ≥0∞) : MemLp (entryJet d b j) q ASDSlice.μ := by
  have h : ContinuousOn (entryJet d b j) d.D := by
    have hf := componentSmooth d b j.1
    rcases j with ⟨j,α,ha⟩
    change α.card ≤ 1 at ha
    by_cases hz : α.card = 0
    · obtain rfl := Multiset.card_eq_zero.mp hz
      simpa only [entryJet,multiPartial,Multiset.sort_zero,partialWord] using hf.continuousOn
    obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (by omega : α.card = 1)
    simp only [entryJet,multiPartial,Multiset.sort_singleton,partialWord]
    exact (hf.fderiv_of_isOpen (m := 1) d.openD (by simp)).continuousOn.clm_apply continuousOn_const
  obtain ⟨C,hC⟩ := (isCompact_closedBall 0 1).exists_bound_of_continuousOn (h.mono d.large)
  haveI : IsFiniteMeasure ASDSlice.μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact MemLp.of_bound ((h.mono (Metric.ball_subset_closedBall.trans d.large)).aestronglyMeasurable
    Ω.isOpen.measurableSet) C ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      hC x (Metric.ball_subset_closedBall hx))

lemma sampleNorm {q : ℝ≥0∞} [Fact (1 ≤ q)] (d : GaugeBundleAtlas.Patch B)
    (b : forms B 1) (v : I → Coeff Ω q r 1)
    (hv : ∀ k, value (v k) =ᵐ[ASDSlice.μ] localCoefficient b.val d k) (j : Slot r) :
    ‖v j.1 j.2.1 j.2.2‖ = ∑ α : Order, lpNorm (entryJet d b (j,α)) q ASDSlice.μ := by
  obtain ⟨u,hu,he⟩ := classicalLift (Ω := Ω) (component d b j)
    ((componentSmooth d b j).mono (Metric.ball_subset_closedBall.trans d.large))
    (fun α => jetMem d b (j,α) q)
  have eq : v j.1 j.2.1 j.2.2 = u := by
    apply sobolevUnderlying_injective Ω 1 q
    apply Lp.ext
    filter_upwards [hv j.1,hu] with x hx heq
    exact (congrArg (fun m : Mat r => m j.2.1 j.2.2) hx).trans heq.symm
  rw [eq]
  exact he


open Set
local instance measM (M : Manifold) : MeasurableSpace M := borel M
local instance borM (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma restrict_eq_of_tests (hc : Closed M) (m n : Measure M)
    [IsFiniteMeasure m] [IsFiniteMeasure n] {U : Set M} (hu : IsOpen U)
    (test : ∀ f : M → ℝ, Continuous f → (∀ x, x ∉ U → f x = 0) →
      ∫ x, f x ∂m = ∫ x, f x ∂n) :
    m.restrict U = n.restrict U := by
  have := hc.1
  letI := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨w,hw,_,_,bw⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    hu.isClosed_compl.isCompact hu.isClosed_compl.isGδ isClosed_empty (disjoint_empty _)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let F (k : ℕ) (x : M) := (1 - w x ^ k) * f x
  have cf (k) : Continuous (F k) := (continuous_const.sub (w.continuous.pow k)).mul f.continuous
  have hz (x) (hx : x ∉ U) : w x = 1 := Set.ext_iff.mp hw x |>.mp hx
  have lim (μ : Measure M) [IsFiniteMeasure μ] :
      Tendsto (fun k => ∫ x, F k x ∂μ) atTop (𝓝 (∫ x in U, f x ∂μ)) := by
    rw [← integral_indicator hu.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun k => (cf k).aestronglyMeasurable) (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm _
    · filter_upwards with x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        have hw' : w x < 1 := (bw x).2.lt_of_ne (fun h =>
          (show x ∉ U from (Set.ext_iff.mp hw x).mpr h) hx)
        simpa [F] using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (bw x).1 hw')).mul_const (f x)
      · simp [F,hz x hx,hx]
    · intro k
      filter_upwards with x
      unfold F
      rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (bw x).1 (bw x).2))]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (pow_nonneg (bw x).1 _))
  apply tendsto_nhds_unique (lim m)
  exact (lim n).congr' (Eventually.of_forall fun k =>
    (test _ (cf k) (fun x hx => by simp [F,hz x hx])).symm)

open private det_regular from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint

lemma param_measurable (d : GaugeBundleAtlas.Patch B) :
    AEMeasurable d.param ASDSlice.μ :=
  (d.smooth.continuousOn.mono (Metric.ball_subset_closedBall.trans d.large)).aemeasurable
    Ω.isOpen.measurableSet

lemma patchVolume (hc : Closed M) (dim : M.dim = 4) (R : ChartPartition M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (Z : Presentation B q) (i : Fin Z.n) (ν : Volume g) :
    let d := Z.patch i
    Dominated (ASDSlice.μ.map d.param) (ν.μ.restrict d.region) ∧
    Dominated (ν.μ.restrict d.region) (ASDSlice.μ.map d.param) := by
  let d := Z.patch i
  let w (x : X) := Real.sqrt (metric Z g i x).det
  have cw : ContinuousOn w d.D :=
    (det_regular _ (metricSmooth g i)).continuousOn.sqrt
  have pw : ∀ x ∈ d.D, 0 < w x :=
    fun _ hx => Real.sqrt_pos.2 (metricPositive g i hx).det_pos
  let m := ASDSlice.μ
  let n := m.withDensity (fun x => ENNReal.ofReal (w x))
  have sub : (Ω : Set X) ⊆ d.D := Metric.ball_subset_closedBall.trans d.large
  have db : Dominated m n ∧ Dominated n m :=
    densityBounds Ω.isOpen.measurableSet (isCompact_closedBall 0 1)
      ⟨0,Metric.mem_closedBall_self (by norm_num)⟩ Metric.ball_subset_closedBall w
      (cw.mono d.large) (fun _ hx => pw _ (d.large hx))
  obtain ⟨c,hc'⟩ := db.2
  have hm := param_measurable d
  have hn : AEMeasurable d.param n := (hm.smul_measure c).mono_measure hc'
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure n := isFiniteMeasure_of_le (c • m) hc'
  have eq : ν.μ.restrict d.region = n.map d.param := by
    have he : ∀ᵐ y ∂n.map d.param, y ∈ d.region := by
      apply (ae_map_iff hn (Z.opened i).measurableSet).mpr
      apply (show n ≪ m from withDensity_absolutelyContinuous _ _).ae_le
      exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => ⟨x,hx,rfl⟩
    refine (restrict_eq_of_tests hc _ _ (Z.opened i) ?_).trans
      (Measure.restrict_eq_self_of_ae_mem he)
    intro f hf hz
    have hi : IntegrableOn (fun x => f (d.param x) * w x) Ω :=
      (((hf.comp_continuousOn d.smooth.continuousOn).mul cw).mono d.large |>.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
    have hw : AEMeasurable (fun x => ENNReal.ofReal (w x)) m :=
      ((cw.mono sub).aemeasurable Ω.isOpen.measurableSet).ennreal_ofReal
    rw [← ν.integrate R f hf, patch_integral Z dim g R i f hz hi,
      integral_map hn hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [ENNReal.toReal_ofReal (pw _ (sub hx)).le,smul_eq_mul,mul_comm]
  change Dominated (m.map d.param) (ν.μ.restrict d.region) ∧
    Dominated (ν.μ.restrict d.region) (m.map d.param)
  rw [eq]
  exact ⟨db.1.map hn,db.2.map hm⟩

def jetSize (d : GaugeBundleAtlas.Patch B) (b : forms B 1) : X → ℝ :=
  ∑ j : Slot r × Order, fun x => ‖entryJet d b j x‖

lemma jetSize_mem (d : GaugeBundleAtlas.Patch B) (b : forms B 1) (q : ℝ≥0∞) :
    MemLp (jetSize d b) q ASDSlice.μ := by
  unfold jetSize
  let W := fun j x => ‖entryJet d b j x‖
  change MemLp (∑ j, W j) q ASDSlice.μ
  simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ
    (f := W) (fun j _ => (jetMem d b j q).norm)

lemma sizeComparison {q : ℝ≥0∞} [Fact (1 ≤ q)] (d : GaugeBundleAtlas.Patch B)
    (b : forms B 1) (v : I → Coeff Ω q r 1)
    (hv : ∀ k, value (v k) =ᵐ[ASDSlice.μ] localCoefficient b.val d k) :
    ‖v‖ ≤ Fintype.card Order * lpNorm (jetSize d b) q ASDSlice.μ ∧
    lpNorm (jetSize d b) q ASDSlice.μ ≤ Fintype.card (Slot r) * ‖v‖ := by
  constructor
  · have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Order))
      (show 0 ≤ lpNorm (jetSize d b) q ASDSlice.μ from lpNorm_nonneg)
    refine (pi_norm_le_iff_of_nonneg hn).mpr fun k =>
      (pi_norm_le_iff_of_nonneg hn).mpr fun l =>
      (pi_norm_le_iff_of_nonneg hn).mpr fun m => ?_
    let j : Slot r := (k,l,m)
    rw [show ‖v k l m‖ = _ from sampleNorm d b v hv j, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun α _ => lpNorm_mono_real (jetSize_mem d b q) fun x => ?_
    rw [jetSize,Finset.sum_apply]
    exact Finset.single_le_sum (f := fun a => ‖entryJet d b a x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (j,α))
  · refine (lpNorm_sum_le (f := fun j x => ‖entryJet d b j x‖)
      (fun j _ => (jetMem d b j q).norm) Fact.out).trans ?_
    rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => ?_
    refine le_trans ?_ (((norm_le_pi_norm (v j.1 j.2.1) j.2.2).trans
      (norm_le_pi_norm (v j.1) j.2.1)).trans (norm_le_pi_norm v j.1))
    rw [sampleNorm d b v hv j]
    exact Finset.sum_le_sum fun α _ =>
      (lpNorm_norm (jetMem d b (j,α) q).aestronglyMeasurable _).le

private lemma lpBound {q : ℝ≥0∞} {u w : X → ℝ} (hu : MemLp u q ASDSlice.μ)
    (hw : MemLp w q ASDSlice.μ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x ∈ Ω, ‖u x‖ ≤ C * w x) :
    lpNorm u q ASDSlice.μ ≤ C * lpNorm w q ASDSlice.μ := by
  have le : lpNorm u q ASDSlice.μ ≤ lpNorm (C • w) q ASDSlice.μ :=
    ENNReal.toReal_mono (hw.const_smul C).ne
      (eLpNorm_mono_ae_real hu.aestronglyMeasurable
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono h))
  rwa [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc] at le

def JetComparison (g : RiemannianMetric M) (A : Loc M r 1) (d : GaugeBundleAtlas.Patch B) :=
  ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ b : forms B 1, ∀ x ∈ Ω,
    let L := Localization.length g b (d.param x)
    let S := speed g A b (d.param x)
    jetSize d b x ≤ C * (L + S) ∧ L + S ≤ D * jetSize d b x

theorem samplingBoundsOfJets
    (compare : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
      ∀ d : GaugeBundleAtlas.Patch B, JetComparison g A d) :
    samplingBoundsStatement := by
  intro M hc r G B g o dim A asd P q inst hq _ Z a ha
  have := hc.1
  have : IsFiniteMeasure ASDSlice.μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨ν⟩ := volumeExists hc g
  apply patchBoundsOfLocal hc asd P hq Z ν
  intro i
  let d := Z.patch i
  obtain ⟨C,D,hC,hD,h⟩ := compare hc B g o dim A asd d
  obtain ⟨x,y⟩ := patchVolume hc dim P Z i ν
  obtain ⟨s,hs,H⟩ := x.lp q
  obtain ⟨t,ht,T⟩ := y.lp q
  refine ⟨Fintype.card Order * (C*s), t * (D * Fintype.card (Slot r)) +
    t * (D * Fintype.card (Slot r)), by positivity, by positivity, ?_⟩
  intro b v hv
  let L := Localization.length g b
  let S := speed g A b
  let J := jetSize d b
  let m := ASDSlice.μ.map d.param
  let n := ν.μ.restrict d.region
  have cl : Continuous L := lengthContinuous hc o dim b
  have cs : Continuous S := (derivativePair_cont g asd.1 b b).sqrt
  have mem (f : M → ℝ) (hf : Continuous f) (μ : Measure M) [IsFiniteMeasure μ] :
      MemLp f q μ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (f : M → ℝ) (hf : Continuous f) :
      lpNorm (f ∘ d.param) q ASDSlice.μ = lpNorm f q m :=
    congrArg ENNReal.toReal (eLpNorm_map_measure (mem f hf m).aestronglyMeasurable
      (param_measurable d)).symm
  have mj := jetSize_mem d b q
  obtain ⟨upper,lower⟩ := sizeComparison d b (v i) (hv i)
  have ln (z) : 0 ≤ L z := Real.sqrt_nonneg _
  have sn (z) : 0 ≤ S z := Real.sqrt_nonneg _
  constructor
  · have le := lpBound mj ((mem (L + S) (cl.add cs) m).comp_of_map (param_measurable d)) hC
      (fun z hz => by
        rw [Real.norm_of_nonneg (show 0 ≤ jetSize d b z by
          rw [jetSize,Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        exact (h b z hz).1)
    rw [eq _ (cl.add cs)] at le
    rw [mul_assoc,mul_assoc]
    exact upper.trans (mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_left
      ((H _ (mem _ (cl.add cs) n)).trans (mul_le_mul_of_nonneg_left
        (lpNorm_add_le (mem L cl n) inst.out) hs)) hC)) (by positivity))
  · have bound (f : M → ℝ) (cf : Continuous f) (nf : ∀ z, 0 ≤ f z)
        (lf : ∀ z, f z ≤ L z + S z) :
        lpNorm f q n ≤ t * (D * Fintype.card (Slot r)) * ‖v i‖ := by
      have le := lpBound ((mem f cf m).comp_of_map (param_measurable d)) mj hD
        (fun z hz => by
          rw [Function.comp_apply, Real.norm_of_nonneg (nf _)]
          exact (lf _).trans (h b z hz).2)
      rw [eq f cf] at le
      rw [mul_assoc,mul_assoc]
      exact (T _ (mem f cf m)).trans (mul_le_mul_of_nonneg_left
        (le.trans (mul_le_mul_of_nonneg_left lower hD)) ht)
    rw [add_mul]
    exact add_le_add (bound L cl ln fun z => le_add_of_nonneg_right (sn z))
      (bound S cs sn fun z => le_add_of_nonneg_left (ln z))

open scoped Matrix.Norms.Elementwise
open C601 TensorCalculus Support.HodgeSquare
local notation "𝓧" => 𝓘(ℝ,X)
variable (d : GaugeBundleAtlas.Patch B)

def direction (k : I) : TangentField M := fun y =>
  mfderiv 𝓧 M.model d.param (d.coord y) (coordinateVector 4 k)

lemma dirSmooth (k : I) : VectorFieldOn M d.W (direction d k) := chartVector d _

lemma direction_param {z : X} (hz : z ∈ d.D) (k : I) :
    direction d k (d.param z) =
      mfderiv 𝓧 M.model d.param z (coordinateVector 4 k) :=
  congrArg (fun t => (mfderiv 𝓧 M.model d.param t (coordinateVector 4 k) :
    Tangent M (d.param z))) (d.left hz)

lemma component_deriv (b : forms B 1) (j : Slot r) {z : X} (hz : z ∈ d.D) (k : I) :
    fderiv ℝ (component d b j) z (coordinateVector 4 k) =
      dir (direction d k) (ev (b.val d.frame) (direction d j.1)) (d.param z) j.2.1 j.2.2 := by
  let f := fun y => ev (b.val d.frame) (direction d j.1) y j.2.1 j.2.2
  have hf : ContMDiffOn M.model 𝓘(ℝ,ℂ) ∞ f d.W :=
    (b.property.1.1 d.frame).1 d.W d.openW d.sub _ (fun _ => dirSmooth d j.1) _ _
  have eq : component d b j =ᶠ[𝓝 z] f ∘ d.param := by
    filter_upwards [d.openD.mem_nhds hz] with t ht
    simp only [Function.comp_apply,f,ev,direction_param d ht]
    rfl
  rw [eq.fderiv_eq]

  have fe : fderiv ℝ (f ∘ d.param) z (coordinateVector 4 k) =
      mfderiv 𝓧 𝓘(ℝ,ℂ) (f ∘ d.param) z (coordinateVector 4 k) := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [fe]
  rw [mfderiv_comp z
    ((hf.contMDiffAt (d.openW.mem_nhds (d.forward hz))).mdifferentiableAt (by simp))
    ((d.smooth.contMDiffAt (d.openD.mem_nhds hz)).mdifferentiableAt (by simp))]
  change _ = mfderiv M.model 𝓘(ℝ,ℂ) f (d.param z) (direction d k (d.param z))
  rw [direction_param d hz]
  rfl

def Controls {r : ℕ} {ι : Type} {x : M} (E : ι → Tangent M x) (v : Tangent M x) (K : ℝ) :=
  ∀ (T : Tangent M x →ₗ[ℝ] Mat r) (R : ℝ), 0 ≤ R →
    (∀ i, ‖T (E i)‖ ≤ R) → ‖T v‖ ≤ K * R

lemma controls_sum {ι : Type} [Fintype ι] {x : M} (E : ι → Tangent M x)
    (a : ι → ℝ) : Controls (r := r) E (∑ i, a i • E i) (∑ i, ‖a i‖) := by
  intro T R _ h
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

def coeff (Z : TangentField M) (x : M) (j : I) : ℝ :=
  (EuclideanSpace.basisFun I ℝ).toBasis.repr
    (mfderiv M.model 𝓧 d.coord x (Z x)) j

lemma coeffCont {U : Set M} (sub : U ⊆ d.W) {Z : TangentField M}
    (hZ : VectorFieldOn M U Z) (j : I) : ContinuousOn (fun x => coeff d Z x j) U := by
  let Q : M → TangentBundle M.model M := fun x => ⟨x,Z x⟩
  have h : ContMDiffOn M.model (𝓧).tangent ∞ (tangentMap M.model 𝓧 d.coord ∘ Q) U :=
    fun x hx => ((d.inverse.contMDiffAt (d.openW.mem_nhds (sub hx))).contMDiffAt_tangentMap
      (X := Q x) (m := ∞) (by simp)).comp_contMDiffWithinAt x (hZ x hx)
  have e : ContinuousOn (fun x => (mfderiv M.model 𝓧 d.coord x (Z x) : X)) U :=
    ((tangentBundleModelSpaceHomeomorph 𝓧).continuous.comp_continuousOn h.continuousOn).snd
  exact ((EuclideanSpace.basisFun I ℝ).toBasis.coord j).continuous_of_finiteDimensional.comp_continuousOn e

lemma expandDirection (Z : TangentField M) {x : M} (hx : x ∈ d.W) :
    ∑ j, coeff d Z x j • direction d j x = Z x := by
  have he : d.param ∘ d.coord =ᶠ[𝓝 x] id :=
    (d.openW.eventually_mem hx).mono fun _ h => d.right h
  have eq := he.mfderiv_eq (I := M.model) (I' := M.model)
  rw [mfderiv_comp x ((d.smooth.contMDiffAt (d.openD.mem_nhds (d.backward hx))).mdifferentiableAt
    (by simp)) ((d.inverse.contMDiffAt (d.openW.mem_nhds hx)).mdifferentiableAt (by simp)),
    mfderiv_id] at eq
  have h := congrArg (fun L => L (Z x)) eq
  have es := (EuclideanSpace.basisFun I ℝ).toBasis.sum_repr
    (mfderiv M.model 𝓧 d.coord x (Z x))
  let L : X →L[ℝ] Tangent M x := mfderiv 𝓧 M.model d.param (d.coord x)
  have u := congrArg L es
  rw [map_sum] at u
  simp only [map_smul] at u
  exact u.trans h


lemma Controls.mono {ι : Type} {x : M} {E : ι → Tangent M x} {v : Tangent M x}
    {C D : ℝ} (h : Controls (r := r) E v C) (le : C ≤ D) : Controls (r := r) E v D :=
  fun T R hn ht => (h T R hn ht).trans (mul_le_mul_of_nonneg_right le hn)

private lemma uniform {ι : Type} [Fintype ι] {K : Set M} (hk : IsCompact K)
    (f : ι → M → ℝ) (h : ∀ i, ContinuousOn (f i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ i, f i x ≤ C := by
  choose c hc using fun i => hk.exists_bound_of_continuousOn (h i)
  refine ⟨∑ i, ‖c i‖,Finset.sum_nonneg fun _ _ => norm_nonneg _,fun x hx i =>
    (Real.le_norm_self _).trans ((hc i x hx).trans ((Real.le_norm_self _).trans ?_))⟩
  exact Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

abbrev axes (x : M) := fun i => direction d i x

lemma controlInChart {ι : Type} [Fintype ι] {U K : Set M} (hk : IsCompact K)
    (sub : K ⊆ U) (hw : U ⊆ d.W) (Z : ι → TangentField M) (hZ : ∀ i, VectorFieldOn M U (Z i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ i, Controls (r := r) (axes d x) (Z i x) C := by
  obtain ⟨C,hC,H⟩ := uniform hk (fun i x => ∑ j, ‖coeff d (Z i) x j‖)
    (fun i => continuousOn_finsetSum _ fun j _ => ((coeffCont d hw (hZ i) j).mono sub).norm)
  refine ⟨C,hC,fun x hx i => ?_⟩
  have le := controls_sum (r := r) (axes d x) (coeff d (Z i) x)
  unfold axes at le
  rw [expandDirection d _ (hw (sub hx))] at le
  exact le.mono (H x hx i)

def FrameBounds (g : RiemannianMetric M) (x : M) (C : ℝ) :=
  ∃ (e : Frame M x) (E : Fin M.dim → TangentField M), orthonormal g x e ∧
    (∀ i, e i = E i x) ∧ (∀ i, ∀ᶠ y in 𝓝 x, VF y (E i)) ∧
    (∀ i, Controls (r := r) (axes d x) (e i) C) ∧
    (∀ i, Controls (r := r) (fun j => e j) (direction d i x) C)

lemma FrameBounds.mono {x : M} {C D : ℝ} (h : FrameBounds d g x C) (le : C ≤ D) :
    FrameBounds d g x D := by
  obtain ⟨e,E,o,a,b,c,f⟩ := h
  exact ⟨e,E,o,a,b,fun i => (c i).mono le,fun i => (f i).mono le⟩

lemma frameBoundsCompact (hc : Closed M) (g : RiemannianMetric M) {K : Set M}
    (hk : IsCompact K) (sub : K ⊆ d.W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, FrameBounds d g x C := by
  have := hc.1
  refine hk.induction_on (p := fun S => ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, FrameBounds d g x C)
    ⟨0,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro s t st ⟨C,c,h⟩
    exact ⟨C,c,fun x hx => h x (st hx)⟩
  · rintro s t ⟨C,c,h⟩ ⟨D,u,k⟩
    exact ⟨max C D,c.trans (le_max_left _ _),fun x hx =>
      hx.elim (fun hs => (h x hs).mono d (le_max_left _ _))
        (fun ht => (k x ht).mono d (le_max_right _ _))⟩
  intro z hz
  obtain ⟨V,op,hv,e,sm,onb⟩ := Support.HodgeAdjoint.localFrameON g z
  let U := V ∩ d.W
  have hu := op.inter d.openW
  obtain ⟨S,hs,hz',su⟩ := exists_compact_subset hu ⟨hv,sub hz⟩
  let E (i : Fin M.dim) : TangentField M := fun x => e x i
  have se (i) : VectorFieldOn M U (E i) := (sm i).mono inter_subset_left
  obtain ⟨C,c,h⟩ := controlInChart d hs su inter_subset_right E se
  obtain ⟨D,u,k⟩ := uniform hs (fun i x => ∑ j, ‖g.g x (E j x) (direction d i x)‖)
    (fun i => continuousOn_finsetSum _ fun j _ =>
      ((g.smooth U hu _ _ (se j) ((dirSmooth d i).mono inter_subset_right)).continuousOn.mono su).norm)
  refine ⟨S,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz'),
    max C D,c.trans (le_max_left _ _),fun x hx =>
    ⟨e x,E,onb x (su hx).1,fun _ => rfl,fun i => vf_near hu (su hx) (se i),
      fun i => (h x hx i).mono (le_max_left _ _),fun i => ?_⟩⟩
  have le := controls_sum (r := r) (fun j => e x j) ((e x).repr (direction d i x))
  rw [(e x).sum_repr] at le
  apply le.mono
  simp_rw [Support.HodgeSquare.coord (onb x (su hx).1)]
  exact (k x hx i).trans (le_max_right _ _)


set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
lemma bracketCompact (hA : PrincipalConnection B A) {K : Set M}
    (hk : IsCompact K) (sub : K ⊆ d.W) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x ∈ K, ∀ i, ∀ u : Mat r,
      ‖ev (A d.frame) (direction d i) x * u - u * ev (A d.frame) (direction d i) x‖ ≤ H * ‖u‖ := by
  let bracket : Mat r →ₗ[ℝ] Mat r →ₗ[ℝ] Mat r :=
    LinearMap.mul ℝ (Mat r) - (LinearMap.mul ℝ (Mat r)).flip
  let F : Mat r →L[ℝ] Mat r →L[ℝ] Mat r :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp bracket).toContinuousLinearMap
  have cont (i) : ContinuousOn (ev (A d.frame) (direction d i)) d.W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_matrix
    intro l m
    exact continuousOn_iff_continuous_domRestrict.mp
      (((hA.1 d.frame).1 d.W d.openW d.sub _ (fun _ => dirSmooth d i) l m).continuousOn)
  choose c hc using fun i => hk.exists_bound_of_continuousOn
    ((F.continuous.comp_continuousOn (cont i)).mono sub)
  refine ⟨∑ i, ‖c i‖,Finset.sum_nonneg fun _ _ => norm_nonneg _,fun x hx i u =>
    ((F (ev (A d.frame) (direction d i) x)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hc i x hx).trans ((Real.le_norm_self _).trans ?_))
        (norm_nonneg _))⟩
  exact Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma covTransfer {ι κ : Type} {x a : M} (b : forms B 1) (ha : x ∈ B.patch a)
    (E : ι → TangentField M) (Y : κ → TangentField M)
    (he : ∀ i, DF x (E i)) (hy : ∀ j, DF x (Y j))
    {C R : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R)
    (ctrl : ∀ j, Controls (r := r) (fun i => E i x) (Y j x) C)
    (bound : ∀ i j, ‖covOne g (A a) (b.val a) x (E i) (E j)‖ ≤ R) (i j : κ) :
    ‖covOne g (A a) (b.val a) x (Y i) (Y j)‖ ≤ C * (C * R) := by
  let T := covOneTensor g (A a) (B.opened a) (b.property.1.1 a).1 ha
  have eq (U V : TangentField M) (u : DF x U) (v : DF x V) :
      T (U x) (V x) = covOne g (A a) (b.val a) x U V :=
    covOne_apply g (A a) (B.opened a) (b.property.1.1 a).1 ha u v
  rw [← eq _ _ (hy i) (hy j)]
  refine ctrl j (T (Y i x)).toLinearMap _ (mul_nonneg hc hr) fun l => ?_
  let U : Tangent M x →ₗ[ℝ] Mat r :=
    { toFun := fun v => T v (E l x)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  refine ctrl i U _ hr fun k => ?_
  change ‖T (E k x) (E l x)‖ ≤ R
  rw [eq _ _ (he k) (he l)]
  exact bound k l

abbrev valAt (b : forms B 1) (x : M) (i : I) :=
  ev (b.val d.frame) (direction d i) x

abbrev derAt (b : forms B 1) (x : M) (i j : I) :=
  dir (direction d j) (ev (b.val d.frame) (direction d i)) x

lemma jetNonneg (b : forms B 1) (z : X) : 0 ≤ jetSize d b z := by
  rw [jetSize,Finset.sum_apply]
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma readJet (b : forms B 1) {z : X} (hz : z ∈ d.D) :
    (∀ i, ‖valAt d b (d.param z) i‖ ≤ jetSize d b z) ∧
    (∀ i j, ‖derAt d b (d.param z) i j‖ ≤ jetSize d b z) := by
  have h (j : Slot r × Order) : ‖entryJet d b j z‖ ≤ jetSize d b z := by
    rw [jetSize,Finset.sum_apply]
    exact Finset.single_le_sum (f := fun k => ‖entryJet d b k z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  constructor
  · intro i
    refine (Matrix.norm_le_iff (jetNonneg d b z)).mpr fun l m => ?_
    unfold valAt ev
    rw [direction_param d hz]
    have e := h ((i,l,m),zeroSobolevIndex 4 1)
    simp only [entryJet,zeroSobolevIndex,multiPartial,Multiset.sort_zero,partialWord] at e
    exact e
  · intro i j
    refine (Matrix.norm_le_iff (jetNonneg d b z)).mpr fun l m => ?_
    have e := h ((i,l,m),⟨{j},by simp⟩)
    simp only [entryJet,multiPartial,Multiset.sort_singleton,partialWord] at e
    rw [component_deriv d b _ hz] at e
    exact e

lemma boundJet (b : forms B 1) {z : X} (hz : z ∈ d.D) {R S : ℝ}
    (hr : 0 ≤ R) (hs : 0 ≤ S)
    (v : ∀ i, ‖valAt d b (d.param z) i‖ ≤ R)
    (w : ∀ i j, ‖derAt d b (d.param z) i j‖ ≤ S) :
    jetSize d b z ≤ Fintype.card (Slot r × Order) * (R + S) := by
  rw [jetSize,Finset.sum_apply,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  rintro ⟨j,α,ha⟩ _
  change α.card ≤ 1 at ha
  by_cases he : α.card = 0
  · obtain rfl := Multiset.card_eq_zero.mp he
    simp only [entryJet,multiPartial,Multiset.sort_zero,partialWord]
    have h := Matrix.norm_entry_le_entrywise_sup_norm (i := j.2.1) (j := j.2.2)
      (valAt d b (d.param z) j.1) |>.trans ((v _).trans (le_add_of_nonneg_right hs))
    unfold valAt ev at h
    rw [direction_param d hz] at h
    exact h
  obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (by omega : α.card = 1)
  simp only [entryJet,multiPartial,Multiset.sort_singleton,partialWord]
  rw [component_deriv d b _ hz]
  exact (Matrix.norm_entry_le_entrywise_sup_norm (i := j.2.1) (j := j.2.2)
    (derAt d b (d.param z) j.1 k)).trans ((w _ _).trans (le_add_of_nonneg_left hr))

abbrev covAt (g : RiemannianMetric M) (A : Loc M r 1) (b : forms B 1) (x : M) (i j : I) :=
  covOne g (A d.frame) (b.val d.frame) x (direction d i) (direction d j)

lemma geometricUpper (hA : PrincipalConnection B A) {x : M} (hx : x ∈ d.W)
    {C c : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (comp : ∀ u ∈ G.lie, ‖u‖ ≤ c * Real.sqrt (G.inner u u))
    (fr : FrameBounds d g x C) (b : forms B 1) :
    let W := Localization.length g b x + speed g A b x
    (∀ i, ‖valAt d b x i‖ ≤ C * (c * W)) ∧
    (∀ i j, ‖covAt d g A b x i j‖ ≤ C * (C * (c * W))) := by
  obtain ⟨e,E,he,eq,vf,_,h⟩ := fr
  have ha := d.sub hx
  have vn : 0 ≤ Localization.length g b x := Real.sqrt_nonneg _
  have sn : 0 ≤ speed g A b x := Real.sqrt_nonneg _
  constructor
  · intro i
    refine h i (L (b.val d.frame) x) _ (mul_nonneg hc (add_nonneg vn sn)) fun j => ?_
    have hm (k) : L (b.val d.frame) x (e k) ∈ G.lie := (b.property.1.1 _).2 x ha _
    refine (comp _ (hm j)).trans (mul_le_mul_of_nonneg_left
      (le_trans (Real.sqrt_le_sqrt ?_) (le_add_of_nonneg_right sn)) hc)
    rw [diagPair,value_local b ha he]
    exact Finset.single_le_sum (fun k _ => inner_nonneg (G := G) (hm k)) (Finset.mem_univ j)
  · have hy (i) := vf_near d.openW hx (dirSmooth d i)
    refine covTransfer b ha E (direction d)
      (fun i => (vf i).self_of_nhds.mdifferentiableAt (by simp))
      (fun i => (hy i).self_of_nhds.mdifferentiableAt (by simp))
      hC (mul_nonneg hc (add_nonneg vn sn)) (fun i => by simp_rw [← eq]; exact h i) ?_
    intro i j
    have hm (k l) := cov_mem g hA b ha (E l) (vf k)
    refine (comp _ (hm i j)).trans (mul_le_mul_of_nonneg_left
      (le_trans (Real.sqrt_le_sqrt ?_) (le_add_of_nonneg_left vn)) hc)
    rw [derivative_local hA b ha E vf he eq]
    have hn (k l) := inner_nonneg (G := G) (hm k l)
    exact (Finset.single_le_sum (fun l _ => hn i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hn k l) (Finset.mem_univ i))

lemma geometricLower (hA : PrincipalConnection B A) {x : M} (hx : x ∈ d.W)
    {C c R S : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hr : 0 ≤ R) (hs : 0 ≤ S)
    (comp : ∀ u ∈ G.lie, Real.sqrt (G.inner u u) ≤ c * ‖u‖)
    (fr : FrameBounds d g x C) (b : forms B 1)
    (v : ∀ i, ‖valAt d b x i‖ ≤ R)
    (w : ∀ i j, ‖covAt d g A b x i j‖ ≤ S) :
    Localization.length g b x + speed g A b x ≤
      Real.sqrt M.dim * (c * (C * R)) + M.dim * (c * (C * (C * S))) := by
  obtain ⟨e,E,he,eq,vf,h,_⟩ := fr
  have ha := d.sub hx
  apply add_le_add
  · have bound (i) : G.inner (L (b.val d.frame) x (e i)) (L (b.val d.frame) x (e i)) ≤
        (c * (C * R)) ^ 2 :=
      (Real.sqrt_le_iff.mp ((comp _ ((b.property.1.1 _).2 x ha _)).trans
        (mul_le_mul_of_nonneg_left (h i (L (b.val d.frame) x) _ hr v) hc))).2
    unfold Localization.length
    rw [diagPair,value_local b ha he]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i)
  · have hy (i) := vf_near d.openW hx (dirSmooth d i)
    have le := covTransfer (g := g) (A := A) b ha (direction d) E
      (fun i => (hy i).self_of_nhds.mdifferentiableAt (by simp))
      (fun i => (vf i).self_of_nhds.mdifferentiableAt (by simp))
      hC hs (fun i => by rw [← eq]; exact h i) w
    let u (i j) := covOne g (A d.frame) (b.val d.frame) x (E i) (E j)
    have bound (i j) : G.inner (u i j) (u i j) ≤ (c * (C * (C * S))) ^ 2 :=
      (Real.sqrt_le_iff.mp ((comp _ (cov_mem g hA b ha (E j) (vf i))).trans
        (mul_le_mul_of_nonneg_left (le i j) hc))).2
    unfold speed
    rw [derivative_local hA b ha E vf he eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => bound i j).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)

lemma compareJets (hc : Closed M) (g : RiemannianMetric M)
    (hA : PrincipalConnection B A) : JetComparison g A d := by
  let K := d.param '' Metric.closedBall 0 1
  have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (d.smooth.continuousOn.mono d.large)
  have sub : K ⊆ d.W := image_subset_iff.mpr (fun _ hz => d.forward (d.large hz))
  obtain ⟨C,hC,fr⟩ := frameBoundsCompact d hc g hk sub
  obtain ⟨H,hH,br⟩ := bracketCompact d hA hk sub
  obtain ⟨N,hN,nb⟩ := controlInChart d hk sub (Subset.rfl : d.W ⊆ d.W)
    (fun ij : I × I => nabla g (direction d ij.2) (direction d ij.1))
    (fun ij => TensorCalculus.nabla_smooth g d.openW (dirSmooth d _) (dirSmooth d _))
  obtain ⟨c,hc',comp⟩ := lieComparison G
  refine ⟨Fintype.card (Slot r × Order) *
    (C*c + ((C*(C*c) + H*(C*c)) + N*(C*c))),
    Real.sqrt M.dim * (c*C) + M.dim * (c * (C * (C * ((1+H)+N)))),
    by positivity,by positivity,?_⟩
  intro b z hz
  have hd := d.large (Metric.ball_subset_closedBall hz)
  let x := d.param z
  have hx : x ∈ K := mem_image_of_mem _ (Metric.ball_subset_closedBall hz)
  have hw := sub hx
  let W := Localization.length g b x + speed g A b x
  have wn : 0 ≤ W := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let J := jetSize d b z
  have jn : 0 ≤ J := jetNonneg d b z
  let Bkt (i j : I) := ev (A d.frame) (direction d j) x * valAt d b x i -
    valAt d b x i * ev (A d.frame) (direction d j) x
  let Rem (i j : I) := L (b.val d.frame) x (nabla g (direction d j) (direction d i) x)
  have rest {R : ℝ} (hr : 0 ≤ R) (v : ∀ i, ‖valAt d b x i‖ ≤ R) (i j) :
      ‖Bkt i j‖ ≤ H * R ∧ ‖Rem i j‖ ≤ N * R :=
    ⟨(br x hx j _).trans (mul_le_mul_of_nonneg_left (v i) hH),
      nb x hx (i,j) (L (b.val d.frame) x) R hr v⟩
  have eq (i j) : derAt d b x i j = covAt d g A b x i j - Bkt i j + Rem i j :=
    frameDerivative (g := g) A b x _ _
  constructor
  · obtain ⟨v,w⟩ := geometricUpper d hA hw hc'.le hC (fun u hu => (comp u hu).1) (fr x hx) b
    have diff (i j) : ‖derAt d b x i j‖ ≤
        (C * (C * (c * W)) + H * (C * (c * W))) + N * (C * (c * W)) := by
      obtain ⟨p,q⟩ := rest (R := C * (c * W)) (by positivity) v i j
      rw [eq]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (w i j) p)) q)
    refine (boundJet d b hd (R := C * (c * W)) (S :=
      (C * (C * (c * W)) + H * (C * (c * W))) + N * (C * (c * W)))
      (by positivity) (by positivity) v diff).trans ?_
    dsimp only [W,x]
    exact le_of_eq (by ring)
  · obtain ⟨v,w⟩ := readJet d b hd
    have cov (i j) : ‖covAt d g A b x i j‖ ≤ (J + H * J) + N * J := by
      obtain ⟨p,q⟩ := rest jn v i j
      have e : covAt d g A b x i j = derAt d b x i j + Bkt i j - Rem i j := by
        rw [eq]; abel
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (w i j) p)) q)
    refine (geometricLower d hA hw hc'.le hC jn (S := (J + H * J) + N * J)
      (by positivity) (fun u hu => (comp u hu).2) (fr x hx) b v cov).trans ?_
    dsimp only [J]
    exact le_of_eq (by ring)

theorem samplingBounds : samplingBoundsStatement := by
  apply samplingBoundsOfJets
  intro M hc r G B g o dim A asd d
  exact compareJets d hc g asd.1

end IndexGeometry.GEO12.ASD.Moduli
