import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.RellichEmbeddings
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskRellich
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureWeakYM
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
open MeasureTheory Filter Set TopologicalSpace P102.U4
open scoped Matrix ENNReal ContDiff Topology Matrix.Norms.L2Operator
namespace IndexGeometry.GEO12.YM.Puncture.Limit
open Gauge GaugeSpaces GaugeClosed GaugeBounds CurvatureRegularityD0202
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace PunctureWeakYM
local notation "ν" => BoundaryHodge.μ
local notation "U" => (BoundaryHodge.ball : Set X)
local notation "K" => Metric.closedBall (0 : X) 1
variable {n : ℕ} {G : StructureGroup n} {p : Patch} {R : ℝ}

/-- Summable L² errors give both a pointwise limit and a common L² majorant. -/
lemma dominated {f : ℕ → Lp ℂ 2 ν} {z : Lp ℂ 2 ν}
    (h : Summable fun j => ‖f j - z‖) :
    ∃ B : X → ℝ, MemLp B 2 ν ∧ ∀ᵐ x ∂ν,
      Tendsto (fun j => f j x) atTop (𝓝 (z x)) ∧ ∀ j, ‖f j x‖ ≤ B x := by
  let w (j : ℕ) := f j - z
  let t (j : ℕ) := (Lp.memLp (w j)).norm.toLp _
  have ht : Summable fun j => ‖t j‖ := by
    have eq (j : ℕ) : ‖t j‖ = ‖w j‖ := by
      unfold t
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    simp_rw [eq]
    exact h
  have he : ∀ᵐ x ∂ν, ∀ j, t j x = ‖f j x - z x‖ := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [(Lp.memLp (w j)).norm.coeFn_toLp,Lp.coeFn_sub (f j) z] with x hx hy
    exact hx.trans (congrArg norm hy)
  refine ⟨_, (Lp.memLp (∑' j, t j)).add (Lp.memLp z).norm, ?_⟩
  filter_upwards [he,Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr ht)]
    with x hx hs
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact hs.summable.tendsto_atTop_zero.congr hx
  intro j
  apply (norm_le_norm_sub_add (f j x) (z x)).trans
  exact add_le_add_left (by
    rw [← hx j, ← hs.tsum_eq]
    exact hs.summable.le_tsum j (fun k _ => (hx k).symm ▸ norm_nonneg _)) _

abbrev One (n : ℕ) := I → Mat n
abbrev Two (n : ℕ) := I → I → Mat n
def vals (a : Forms n 2) (x : X) : One n := fun i => value (a i) x
def curv (a : Forms n 2) (x : X) : Two n := fun i j => strength a i j x

def matEquiv (n : ℕ) : (Fin n → Fin n → ℂ) ≃L[ℝ] Mat n :=
  (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv

lemma subseq {b : ℕ → Forms n 2} {a : Forms n 2}
    (hl : ∀ i u v, Tendsto (fun j => sobolevUnderlying (b j i u v)) atTop
      (𝓝 (sobolevUnderlying (a i u v)))) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ∃ B : X → ℝ, MemLp B 2 ν ∧
      ∀ᵐ x ∂ν, Tendsto (fun j => vals (b (σ j)) x) atTop (𝓝 (vals a x)) ∧
        ∀ j, ‖vals (b (σ j)) x‖ ≤ B x := by
  let w (a : Forms n 2) := fun i u v => sobolevUnderlying (a i u v)
  have h : Tendsto (fun j => w (b j)) atTop (𝓝 (w a)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr (hl i u)
  have H (j : ℕ) : ∃ k : ℕ, j ≤ k ∧ dist (w (b k)) (w a) < (1/2 : ℝ)^j :=
    ((eventually_ge_atTop j).and (Metric.tendsto_nhds.mp h _ (by positivity))).exists
  choose σ hs hd using H
  have he (i : I) (u v : Fin n) := dominated (f := fun j => w (b (σ j)) i u v)
    (z := w a i u v) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by
        have hj := hd j; rw [dist_eq_norm] at hj
        exact (norm_le_pi_norm ((w (b (σ j)) - w a) i u) v).trans
          ((norm_le_pi_norm ((w (b (σ j)) - w a) i) u).trans
            ((norm_le_pi_norm _ i).trans hj.le)))
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
  choose C hC eC using he
  let c := fun x i u v => C i u v x
  have hc : MemLp c 2 ν := MemLp.of_eval fun i => MemLp.of_eval fun u => MemLp.of_eval (hC i u)
  refine ⟨σ,tendsto_atTop_mono hs tendsto_id,_,hc.norm.const_mul ‖(matEquiv n).toContinuousLinearMap‖,?_⟩
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => ae_all_iff.mpr (eC i u)]
    with x hx
  constructor
  · refine tendsto_pi_nhds.mpr fun i => ((matEquiv n).continuous.tendsto
      (fun u v => w a i u v x)).comp (f := fun j u v => w (b (σ j)) i u v x) ?_
    exact tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr fun v => (hx i u v).1
  intro j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    ((matEquiv n).toContinuousLinearMap.le_opNorm (fun u v => w (b (σ j)) i u v x)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun u =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun v => ((hx i u v).2 j).trans ?_
  exact (le_abs_self _).trans ((norm_le_pi_norm (c x i u) v).trans
    ((norm_le_pi_norm (c x i) u).trans (norm_le_pi_norm (c x) i)))

def ev (i j : I) : Two n →L[ℝ] Mat n :=
  (ContinuousLinearMap.proj j : One n →L[ℝ] Mat n).comp
    (ContinuousLinearMap.proj i : Two n →L[ℝ] One n)

def ip (G : StructureGroup n) : Mat n →L[ℝ] Mat n →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp G.inner).toContinuousLinearMap

def pair (G : StructureGroup n) (m : MetricField) (x : X) : Two n →L[ℝ] Two n →L[ℝ] ℝ :=
  (Real.sqrt (m x).det / 2) • ∑ i, ∑ k, ∑ s, ∑ t,
    ((m x)⁻¹ i s * (m x)⁻¹ k t) •
      (ip G).bilinearComp (ev i k) (ev s t - ev t s)

def cov (a : Forms n 2) (φ : I → X → Mat n) (x : X) : Two n :=
  fun s t => covTest a (φ t) s x

def testFun (G : StructureGroup n) (m : MetricField) (a : Forms n 2)
    (φ : I → X → Mat n) (x : X) := pair G m x (curv a x) (cov a φ x)

lemma test_eq (G : StructureGroup n) (m : MetricField) (a : Forms n 2)
    (φ : I → X → Mat n) : testFun G m a φ = fun x =>
    Real.sqrt (m x).det / 2 * ∑ i, ∑ k, ∑ s, ∑ t,
      (m x)⁻¹ i s * (m x)⁻¹ k t * G.inner (strength a i k x)
        (covTest a (φ t) s x - covTest a (φ s) t x) := by
  funext x
  simp only [testFun,pair,smul_apply,sum_apply,
    smul_eq_mul]
  rfl

lemma mat_mem {f : X → Mat n} {q : ℝ≥0∞}
    (h : ∀ u v, MemLp (fun x => f x u v) q ν) : MemLp f q ν :=
  (show MemLp (fun x u v => f x u v) q ν from
    MemLp.of_eval fun i => MemLp.of_eval (h i)).continuousLinearMap_comp
      (matEquiv n).toContinuousLinearMap

lemma vals_mem (a : Forms n 2) : MemLp (vals a) 2 ν :=
  MemLp.of_eval fun i => mat_mem fun u v => Lp.memLp (sobolevUnderlying (a i u v))

open P102.Sobolev in
lemma curv_mem (a : Forms n 2) : MemLp (curv a) 2 ν := by
  let disk : A056.Disk (3+1) := ⟨by decide, 0, 1, one_pos⟩
  obtain ⟨_,H⟩ := subcritical_lipschitz 3 (by decide) (P102.Fractional.geometryCoordinates 3)
    BoundaryHodge.ball disk.isBoundedLipschitzOpen 2 (by norm_num) (by norm_num)
  have he : criticalExponent 4 2 = 4 := by
    norm_num [criticalExponent]; apply NNReal.eq; norm_num
  have hv (i : I) : MemLp (value (a i)) 4 ν := by
    refine mat_mem fun u v => ?_
    let : Fact (1 ≤ ((2 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
    have h := ((H ℂ).1 (a i u v)).1
    rw [show criticalExponent (3+1) 2 = 4 from he] at h
    norm_num only [ENNReal.coe_ofNat] at h
    exact h
  have hd (i j : I) : MemLp (partialAt (a i) j) 2 ν :=
    mat_mem fun u v => Lp.memLp (sobolevDerivative (a i u v) (firstIndex j))
  have hp (i j : I) : MemLp (fun x => value (a i) x * value (a j) x) 2 ν := by
    let : ENNReal.HolderTriple 4 4 2 := by
      constructor
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    exact (hv i).mul (hv j)
  exact MemLp.of_eval fun i => MemLp.of_eval fun j =>
    ((hd j i).sub (hd i j)).add ((hp i j).sub (hp j i))

variable {φ : I → X → Mat n} {m : MetricField}

lemma smooth_test (hφ : ∀ i, Test BoundaryHodge.ball G (φ i)) :
    (∀ i, Continuous (φ i)) ∧ (∀ i j, Continuous (dTest (φ i) j)) := by
  refine ⟨fun i => continuous_matrix fun u v => ((hφ i).2.2.2 u v).continuous,?_⟩
  exact fun i j => continuous_matrix fun u v =>
    (((hφ i).2.2.2 u v).continuous_fderiv (by simp)).clm_apply continuous_const

lemma test_bound (hφ : ∀ i, Test BoundaryHodge.ball G (φ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, (∀ i, ‖φ i x‖ ≤ C) ∧
      ∀ i j, ‖dTest (φ i) j x‖ ≤ C := by
  obtain ⟨hf,hd⟩ := smooth_test hφ
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn
    ((show Continuous (fun x => ((fun i => φ i x),fun i j => dTest (φ i) j x)) from
      (continuous_pi hf).prodMk (continuous_pi fun i => continuous_pi (hd i))).continuousOn)
  refine ⟨max 0 C,le_max_left _ _,fun x hx => ?_⟩
  have e := (hC x hx).trans (le_max_right 0 C)
  rw [Prod.norm_def] at e
  exact ⟨fun i => (norm_le_pi_norm _ i).trans (max_le_iff.mp e).1,
    fun i j => (norm_le_pi_norm _ j).trans
      ((norm_le_pi_norm _ i).trans (max_le_iff.mp e).2)⟩

lemma cov_bound {C : ℝ} {x : X} (hc : 0 ≤ C)
    (hx : (∀ i, ‖φ i x‖ ≤ C) ∧ ∀ i j, ‖dTest (φ i) j x‖ ≤ C)
    (a : Forms n 2) {B : ℝ} (hb : ‖vals a x‖ ≤ B) :
    ‖cov a φ x‖ ≤ C + (B*C+C*B) := by
  have : 0 ≤ B := (norm_nonneg _).trans hb
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have ha : ‖value (a i) x‖ ≤ B := (norm_le_pi_norm (vals a x) i).trans hb
  exact (norm_add_le _ _).trans (add_le_add (hx.2 j i)
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ha (hx.1 j) (norm_nonneg _) this))
      ((norm_mul_le _ _).trans (mul_le_mul (hx.1 j) ha (norm_nonneg _) hc)))))


local instance finite : IsFiniteMeasure ν :=
  isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne

lemma cov_cont (hφ : ∀ i, Test BoundaryHodge.ball G (φ i)) :
    Continuous (fun z : X × One n => fun i j : I =>
      dTest (φ j) i z.1 + (z.2 i * φ j z.1 - φ j z.1 * z.2 i)) := by
  obtain ⟨hf,hd⟩ := smooth_test hφ
  exact continuous_pi fun i => continuous_pi fun j =>
    ((hd j i).comp continuous_fst).add
      ((((continuous_apply i).comp continuous_snd).mul ((hf j).comp continuous_fst)).sub
        (((hf j).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)))


lemma pair_cont (G : StructureGroup n) (hm : ContinuousOn m K)
    (hi : ContinuousOn (fun x => (m x)⁻¹) K) : ContinuousOn (pair G m) K := by
  let : NormedAddCommGroup (Two n →L[ℝ] Two n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (E := Two n) (F := Two n →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
  have e (i j : I) : ContinuousOn (fun x => (m x)⁻¹ i j) K :=
    (show Continuous (fun a : Matrix I I ℝ => a i j) from
      (continuous_apply j).comp (continuous_apply i)).comp_continuousOn hi
  have d := (continuous_id.matrix_det.comp_continuousOn hm).sqrt
  exact (d.div_const 2).smul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun s _ =>
      continuousOn_finsetSum _ fun t _ => ((e i s).mul (e k t)).smul continuousOn_const)

lemma eval_cont : Continuous (fun z : (Two n →L[ℝ] Two n →L[ℝ] ℝ) × Two n × Two n =>
    z.1 z.2.1 z.2.2) :=
  (continuous_fst.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd

lemma test_mem (hp : ContinuousOn (pair G m) K) (a : Forms n 2)
    (hφ : ∀ i, Test BoundaryHodge.ball G (φ i)) : Integrable (testFun G m a φ) ν := by
  have us : U ⊆ K := Metric.ball_subset_closedBall
  have hu : MeasurableSet U := Metric.isOpen_ball.measurableSet
  let : NormedAddCommGroup (Two n →L[ℝ] Two n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (E := Two n) (F := Two n →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
  have pc : AEStronglyMeasurable (pair G m) ν :=
    (hp.mono us).aestronglyMeasurable (μ := volume) hu
  have cv : AEStronglyMeasurable (cov a φ) ν := by
    have e := (cov_cont hφ).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (vals_mem a).aestronglyMeasurable)
    exact e
  have hm := (eval_cont (n := n)).comp_aestronglyMeasurable
    (pc.prodMk ((curv_mem a).aestronglyMeasurable.prodMk cv))
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn (f := pair G m) hp
  obtain ⟨C,hc,hC⟩ := test_bound hφ
  have ha := (vals_mem a).norm
  have hv := (memLp_const (μ := ν) (p := 2) C).add ((ha.mul_const C).add (ha.const_mul C))
  have hi : Integrable (fun x => D * ‖curv a x‖ *
      (C + (‖vals a x‖*C+C*‖vals a x‖))) ν :=
    ((curv_mem a).norm.const_mul D).integrable_mul hv
  refine Integrable.mono' (f := testFun G m a φ) (μ := ν) hi hm ?_
  filter_upwards [show ∀ᵐ x ∂ν, x ∈ U from ae_restrict_mem hu] with x hx
  have hd := hD x (us hx)
  unfold testFun
  exact ((pair G m x).le_opNorm₂ (curv a x) (cov a φ x)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
      (cov_bound hc (hC x (us hx)) a le_rfl) (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans hd) (norm_nonneg _)))

variable {b : ℕ → Forms n 2} {a : Forms n 2} {r : ℕ → ℝ}

lemma conj_norm (Z : Two n) {u : Mat n} (hu : u ∈ G.carrier) :
    ‖(fun i j => uᴴ * Z i j * u : Two n)‖ = ‖Z‖ := by
  have h : u ∈ unitary (Mat n) := G.unitary _ hu
  have hd : uᴴ ∈ unitary (Mat n) := G.unitary _ (G.inv _ hu)
  have eq (i j : I) : ‖uᴴ * Z i j * u‖ = ‖Z i j‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ h,CStarRing.norm_mem_unitary_mul _ hd]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact (eq i j).le.trans ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i))
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact (eq i j).ge.trans ((norm_le_pi_norm (fun k => uᴴ * Z i k * u) j).trans (norm_le_pi_norm (fun l k => uᴴ * Z l k * u) i))

/-- Unitary invariance gives equality of the curvature norms wherever the
exterior identity holds, even before taking the limit. -/
lemma curv_limit {A : Form p.M n 1} {F : Form p.M n 2}
    {h : ℕ → X → Mat n} {g : X → Mat n}
    (hr : Tendsto r atTop (𝓝 0)) (hb : ∀ j, approx G p R (r j) A (b j) (h j))
    (hf : ∀ j, ∀ᵐ x ∂volume.restrict (shell (r j) 1 : Set X), ∀ i k,
      strength (b j) i k x = (h j x)ᴴ * pullF p R F i k x * h j x)
    (hg : ∀ᵐ x ∂ν, Tendsto (fun j => h j x) atTop (𝓝 (g x)))
    (ha : ∀ᵐ x ∂ν, ∀ i k, strength a i k x = (g x)ᴴ * pullF p R F i k x * g x) :
    ∀ᵐ x ∂ν, Tendsto (fun j => curv (b j) x) atTop (𝓝 (curv a x)) ∧
      ∀ j, x ∈ shell (r j) 1 → ‖curv (b j) x‖ = ‖curv a x‖ := by
  have H := ae_all_iff.mpr fun j =>
    (ae_restrict_iff' (shell (r j) 1).isOpen.measurableSet).mp (hf j)
  have hn : ∀ᵐ x ∂ν, x ≠ (0 : X) := ae_restrict_of_ae (volume.ae_ne _)
  filter_upwards [hg,ha,hn,ae_restrict_of_ae H,
    show ∀ᵐ x ∂ν, x ∈ U from ae_restrict_mem Metric.isOpen_ball.measurableSet]
    with x hx ax nx fx ux
  let Z : Two n := fun i k => pullF p R F i k x
  let T := fun u : Mat n => fun i k => uᴴ * Z i k * u
  have ct : Continuous T := continuous_pi fun i => continuous_pi fun k =>
    (continuous_id.matrix_conjTranspose.mul continuous_const).mul continuous_id
  have evs : ∀ᶠ j in atTop, x ∈ shell (r j) 1 := by
    filter_upwards [hr.eventually (gt_mem_nhds (norm_pos_iff.mpr nx))] with j hj
    exact ⟨hj,by simpa [Metric.mem_ball] using (show x ∈ Metric.ball (0 : X) 1 from ux)⟩
  have e (j) (hj : x ∈ shell (r j) 1) : curv (b j) x = T (h j x) := funext fun i =>
    funext (fx j hj i)
  have t : Tendsto (fun j => curv (b j) x) atTop (𝓝 (curv a x)) := by
    rw [show curv a x = T (g x) from funext fun i => funext (ax i)]
    exact ((ct.tendsto _).comp hx).congr' (evs.mono fun j hj => (e j hj).symm)
  have eq (j) (hj : x ∈ shell (r j) 1) : ‖curv (b j) x‖ = ‖Z‖ :=
    (congrArg norm (e j hj)).trans (conj_norm Z ((hb j).2.2.2.2.1 x hj))
  exact ⟨t,fun j hj => (eq j hj).trans (tendsto_nhds_unique
    (tendsto_const_nhds.congr' (evs.mono fun k hk => (eq k hk).symm)) t.norm)⟩

lemma cov_zero (a : Forms n 2) {x : X} (hx : ∀ i, x ∉ tsupport (φ i)) :
    cov a φ x = 0 := by
  funext i j
  have h := notMem_tsupport_iff_eventuallyEq.mp (hx j)
  have hd : dTest (φ j) i x = 0 := by
    ext u v : 1
    have he : (fun y => φ j y u v) =ᶠ[𝓝 x] (fun _ => (0:ℂ)) :=
      h.mono fun y hy => congrArg (fun z : Mat n => z u v) hy
    simp [dTest,he.fderiv_eq]
  simp [cov,covTest,hd,show φ j x = 0 from h.self_of_nhds]

/-- The test and its derivatives vanish off the exterior. On it the common
majorant times the limiting curvature is integrable by Hölder. -/
lemma annulus (hp : ContinuousOn (pair G m) K)
    (hc : ∀ᵐ x ∂ν, Tendsto (fun j => curv (b j) x) atTop (𝓝 (curv a x)) ∧
      ∀ j, x ∈ shell (r j) 1 → ‖curv (b j) x‖ = ‖curv a x‖)
    (hl : ∀ i u v, Tendsto (fun j => sobolevUnderlying (b j i u v)) atTop
      (𝓝 (sobolevUnderlying (a i u v))))
    (hφ : ∀ i, Test BoundaryHodge.ball G (φ i))
    (hs : ∀ᶠ j in atTop, ∀ i, tsupport (φ i) ⊆ (shell (r j) 1 : Set X))
    (ht : ∀ᶠ j in atTop, vanishes BoundaryHodge.ball (testFun G m (b j) φ)) :
    (∫ x, testFun G m a φ x ∂ν) = 0 := by
  obtain ⟨σ,hσ,B,hB,he⟩ := subseq hl
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn (f := pair G m) hp
  obtain ⟨C,hcC,hC⟩ := test_bound hφ
  have hv := (memLp_const (μ := ν) (p := 2) C).add ((hB.mul_const C).add (hB.const_mul C))
  have hi := ((curv_mem a).norm.const_mul D).integrable_mul hv
  let f := fun j => testFun G m (b (σ j)) φ
  have hlim : Tendsto (fun j => ∫ x, f j x ∂ν) atTop (𝓝 (∫ x, testFun G m a φ x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact (hσ.eventually ht).mono fun j hj => hj.1.aestronglyMeasurable
    · filter_upwards [hσ.eventually hs] with j hj
      filter_upwards [he,hc,show ∀ᵐ x ∂ν, x ∈ U from
        ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx cx ux
      have kx : x ∈ K := Metric.ball_subset_closedBall ux
      have hd := hD x kx
      have hn := (norm_nonneg _).trans hd
      have hb := hx.2 j
      have hb' := (norm_nonneg _).trans hb
      change ‖pair G m x (curv (b (σ j)) x) (cov (b (σ j)) φ x)‖ ≤
        D * ‖curv a x‖ * (C + (B x*C+C*B x))
      by_cases ex : x ∈ shell (r (σ j)) 1
      · apply ((pair G m x).le_opNorm₂ _ _).trans
        rw [cx.2 _ ex]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
          (cov_bound hcC (hC x kx) _ hb) (norm_nonneg _) (by positivity)
      · rw [cov_zero _ (fun i hi => ex (hj i hi)),map_zero,norm_zero]
        positivity
    · filter_upwards [he,hc] with x hx cx
      have ht' : Tendsto (fun j => cov (b (σ j)) φ x) atTop (𝓝 (cov a φ x)) :=
        ((cov_cont hφ).tendsto (x,vals a x)).comp (tendsto_const_nhds.prodMk_nhds hx.1)
      change Tendsto (fun j => pair G m x (curv (b (σ j)) x) (cov (b (σ j)) φ x)) atTop
        (𝓝 (pair G m x (curv a x) (cov a φ x)))
      have H := ((pair G m x).continuous₂.tendsto (curv a x,cov a φ x)).comp
        ((cx.1.comp hσ).prodMk_nhds ht')
      exact H
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' ((hσ.eventually ht).mono fun j hj => hj.2.symm))

def cut (χ : X → ℝ) (φ : I → X → Mat n) (i : I) (x : X) := χ x • φ i x
def extra (χ : X → ℝ) (φ : I → X → Mat n) (x : X) : Two n :=
  fun i j => fderiv ℝ χ x (EuclideanSpace.single i 1) • φ j x

lemma cut_test (hφ : ∀ i, Test BoundaryHodge.ball G (φ i))
    {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (i : I) : Test BoundaryHodge.ball G (cut χ φ i) := by
  have hs : tsupport (cut χ φ i) ⊆ tsupport (φ i) := tsupport_smul_subset_right _ _
  exact ⟨HasCompactSupport.of_support_subset_isCompact (hφ i).1 (subset_tsupport _ |>.trans hs),
    hs.trans (hφ i).2.1,fun x => G.lie.smul_mem _ ((hφ i).2.2.1 x),
    fun u v => hχ.smul ((hφ i).2.2.2 u v)⟩

lemma cut_cov (a : Forms n 2) (hφ : ∀ i, Test BoundaryHodge.ball G (φ i))
    {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (x : X) :
    cov a (cut χ φ) x = χ x • cov a φ x + extra χ φ x := by
  funext i j
  have hd : dTest (cut χ φ j) i x = χ x • dTest (φ j) i x + extra χ φ x i j := by
    apply Matrix.ext
    intro u v
    change fderiv ℝ (χ • fun y => φ j y u v) x _ = _
    rw [fderiv_smul (hχ.differentiable (by simp) x)
      (((hφ j).2.2.2 u v).differentiable (by simp) x)]
    rfl
  simp only [cov,covTest,hd,cut,Pi.add_apply,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,
    smul_add,smul_sub]
  abel

lemma extra_bound {χ : X → ℝ} {C : ℝ} (hc : 0 ≤ C) {x : X}
    (hx : ∀ j, ‖φ j x‖ ≤ C) :
    ‖extra χ φ x‖ ≤ C * ‖gradient χ x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  unfold extra
  rw [norm_smul,mul_comm]
  apply mul_le_mul (hx j) _ (norm_nonneg _) hc
  exact ((fderiv ℝ χ x).le_opNorm _).trans (by simp [gradient])

/-- Zero extension by indicators puts the integrals in the whole-space
form used by the scalar removal principle. -/
lemma extend_test (hp : ContinuousOn (pair G m) K) (a : Forms n 2)
    (hφ : ∀ i, Test BoundaryHodge.ball G (φ i))
    (remove : ∀ {f B : X → ℝ}, Integrable f → Integrable (fun x => B x ^ 2) →
      (∀ χ : X → ℝ, ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
        (∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball 0 r, χ x = 0) →
        ∃ e : X → ℝ, (∫ x, χ x * f x) = ∫ x, e x ∧
          ∀ᵐ x, ‖e x‖ ≤ B x * ‖gradient χ x‖) → (∫ x, f x) = 0)
    (hcut : ∀ χ : X → ℝ, ContDiff ℝ ∞ χ →
      (∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball 0 r, χ x = 0) →
      (∫ x, testFun G m a (cut χ φ) x ∂ν) = 0) :
    vanishes BoundaryHodge.ball (testFun G m a φ) := by
  have hu : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hi : IntegrableOn (testFun G m a φ) U := test_mem hp a hφ
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn (f := pair G m) hp
  obtain ⟨C,hc,hC⟩ := test_bound hφ
  let B := (U).indicator (fun x => D * ‖curv a x‖ * C)
  have hb : MemLp B 2 volume := (memLp_indicator_iff_restrict hu.nullMeasurableSet).mpr
    (((curv_mem a).norm.const_mul D).mul_const C)
  refine ⟨hi,?_⟩
  rw [← integral_indicator hu]
  apply remove (B := B) (hi.integrable_indicator hu)
  · simp only [sq]
    exact hb.integrable_mul hb
  intro χ hχ h01 hz
  let f := (U).indicator (testFun G m a φ)
  let z := (U).indicator (testFun G m a (cut χ φ))
  have hif : Integrable (fun x => χ x * f x) := (hi.integrable_indicator hu).bdd_mul
    hχ.continuous.aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2)
  have hiz : Integrable z :=
    (show IntegrableOn (testFun G m a (cut χ φ)) U volume from
      test_mem hp a (cut_test hφ hχ)).integrable_indicator hu
  refine ⟨fun x => χ x * f x - z x,?_,Eventually.of_forall fun x => ?_⟩
  · have hz' : (∫ x, z x) = 0 := (integral_indicator hu).trans (hcut χ hχ hz)
    rw [integral_sub hif hiz,hz',sub_zero]
  by_cases hx : x ∈ U
  · have kx : x ∈ K := Metric.ball_subset_closedBall hx
    have hd := hD x kx
    have hn := (norm_nonneg _).trans hd
    simp only [f,z,B,indicator_of_mem hx,testFun,cut_cov a hφ hχ,map_add,map_smul,
      smul_eq_mul,sub_add_cancel_left,norm_neg]
    apply ((pair G m x).le_opNorm₂ _ _).trans
    rw [mul_assoc (D * _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
      (extra_bound hc (hC x kx).1) (norm_nonneg _) (by positivity)
  · simp [B,z,f,hx]
open scoped _root_.Manifold

/-- Push constant coordinate vectors to the target. The fields need only
be smooth there and their values elsewhere may be arbitrary. -/
theorem pushed_field (p : Patch) (v : V) :
    ∃ Y : ∀ x : p.M, Tangent p.M x, VectorFieldOn p.M p.e.target Y ∧
      ∀ z ∈ p.e.source, Y (p.e z) = p.push z v := by
  classical
  have lift (x : p.M) : ∃ w : Tangent p.M x,
      ∀ z ∈ p.e.source, ∀ h : p.e z = x, h ▸ p.push z v = w := by
    by_cases hx : x ∈ p.e '' p.e.source
    · obtain ⟨y,hy,rfl⟩ := hx
      refine ⟨p.push y v,fun z hz h => ?_⟩
      have := p.e.injOn hz hy h
      subst z
      rfl
    exact ⟨0,fun z hz h => (hx ⟨z,hz,h⟩).elim⟩
  choose Y hY using lift
  have eq (z : V) (hz : z ∈ p.e.source) : Y (p.e z) = p.push z v :=
    (hY (p.e z) z hz rfl).symm
  refine ⟨Y,?_,eq⟩
  intro x hx
  let c := fun y => (⟨p.e.symm y,v⟩ : TangentBundle 𝓘(ℝ,V) V)
  have sc : ContMDiffAt p.M.model (𝓘(ℝ,V).prod 𝓘(ℝ,V)) ∞ c x :=
    (contMDiff_vectorSpace_iff_contDiff.mpr
      (show ContDiff ℝ ∞ (fun _ : V => v) from contDiff_const)).contMDiffAt.comp x
      (p.invSmooth.contMDiffAt (p.e.open_target.mem_nhds hx))
  have t := (p.smooth.contMDiffAt (p.e.open_source.mem_nhds
    (p.e.map_target hx))).contMDiffAt_tangentMap (X := c x) (m := ∞) (by simp)
  apply ContMDiffAt.contMDiffWithinAt
  apply (t.comp x sc).congr_of_eventuallyEq
  filter_upwards [p.e.open_target.mem_nhds hx] with y hy
  obtain ⟨z,hz,rfl⟩ := p.e.image_source_eq_target.symm.subset hy
  have ce : c (p.e z) = (⟨z,v⟩ : TangentBundle 𝓘(ℝ,V) V) := by
    unfold c
    rw [p.e.left_inv hz]
  rw [Function.comp_apply,ce,eq z hz]
  rfl

lemma metric_regular (hr : 0 < R) (hRp : R < p.R) :
    ContinuousOn (metricField p R) K ∧ ContinuousOn (fun x => (metricField p R x)⁻¹) K := by
  have inc : MapsTo (fun x => R • x) K p.e.source := by
    intro x hx
    rw [p.src,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (by simpa [Metric.mem_closedBall] using hx)).trans_lt hRp
  have pos (x : V) (hx : x ∈ K) : (metricField p R x).PosDef := by
    have e : metricField p R x = NormalGauge.Coordinates.pullGram p.g 1 p.e (R • x) := by
      apply Matrix.ext
      intro i j
      simp [metricField,Patch.metric,Patch.push,unitVec,NormalGauge.Coordinates.pullGram,
        NormalGauge.Coordinates.pullPair]
      rfl
    rw [e]
    exact NormalGauge.Coordinates.gram_positive p.g 1 one_pos p.e p.smooth p.invSmooth (inc hx)
  have smooth (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => metricField p R x i j) K := by
    obtain ⟨Y,hu,eu⟩ := pushed_field p (unitVec i)
    obtain ⟨W,hw,ew⟩ := pushed_field p (unitVec j)
    have q := (p.g.smooth _ p.e.open_target _ _ hu hw).comp p.smooth p.e.mapsTo
    have H : ContDiffOn ℝ ∞ (fun y => p.metric y (unitVec i) (unitVec j)) p.e.source := by
      apply (contMDiffOn_iff_contDiffOn.mp q).congr
      intro x hx
      simp [Patch.metric,eu _ hx,ew _ hx]
    exact H.comp (f := fun x => R • x) (by fun_prop) inc
  have hm : ContinuousOn (metricField p R) K :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j =>
      continuousOn_iff_continuous_domRestrict.mp (smooth i j).continuousOn)
  refine ⟨hm,fun x hx => (continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (hm x hx)⟩
  simp only [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (pos x hx).det_pos.ne'

end PunctureWeakYM
open PunctureWeakYM

theorem weak_tests_limit : Specs.IndexGeometry.GEO12.weakTestsLimit := by
  intro _ remove n G p d R A F b a r h g hR hRp _ hr _ hb hf _ hl hw hg ha htests
  obtain ⟨hm,hi⟩ := metric_regular hR hRp
  have hp := pair_cont G hm hi
  have hc := curv_limit hr hb hf hg ha
  refine ⟨hw.1,?_⟩
  intro φ hφ
  rw [← test_eq]
  apply extend_test hp a hφ remove
  rintro χ hχ ⟨l,hl',hz⟩
  have hψ := cut_test hφ hχ
  have hs : ∀ᶠ j in atTop, ∀ i, tsupport (cut χ φ i) ⊆ (shell (r j) 1 : Set X) := by
    filter_upwards [hr.eventually (gt_mem_nhds hl')] with j hj
    intro i x hx
    have hu : x ∈ Metric.ball (0 : X) 1 := (hψ i).2.1 hx
    refine ⟨?_,by simpa [Metric.mem_ball] using hu⟩
    by_contra! hle
    have hx' : x ∈ Metric.ball (0 : X) l := by simpa [Metric.mem_ball] using hle.trans_lt hj
    apply (notMem_tsupport_iff_eventuallyEq.mpr
      (show χ =ᶠ[𝓝 x] 0 from by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
        exact hz y hy))
    exact tsupport_smul_subset_left χ (φ i) hx
  apply annulus hp hc hl hψ hs
  filter_upwards [hs] with j hj
  rw [test_eq]
  exact htests j _ hψ hj

end IndexGeometry.GEO12.YM.Puncture.Limit
