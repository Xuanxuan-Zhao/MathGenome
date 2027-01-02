import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Isothermal
import Mathlib.MeasureTheory.Measure.Portmanteau
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.StrongMaximum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HarmonicRemoval
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BubbleBase
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.Urysohn
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD03_01

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal
noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase

theorem finite_atoms {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) (h : μ univ ≠ ⊤) {δ : ℝ} (hd : 0 < δ) :
    {x | ENNReal.ofReal δ ≤ μ {x}}.Finite := by
  apply μ.finite_const_le_meas_of_disjoint_iUnion (ENNReal.ofReal_pos.mpr hd)
    (fun x => measurableSet_singleton x)
  · intro x y hxy
    exact disjoint_singleton.mpr hxy
  · exact ne_top_of_le_ne_top h (measure_mono (subset_univ _))

theorem good_radius {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    {x : X} {δ : ℝ≥0∞} (hx : μ {x} < δ) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Ioo 0 R, μ (ball x r) < δ ∧ μ (frontier (ball x r)) = 0 := by
  obtain ⟨U,hU,ho,hm⟩ := Set.exists_isOpen_lt_of_lt _ _ hx
  obtain ⟨s,hs,hi⟩ := Metric.isOpen_iff.mp ho x (hU (mem_singleton x))
  obtain ⟨r,hr,hb⟩ := exists_null_frontier_thickening μ {x} (lt_min hR hs)
  rw [thickening_singleton] at hb
  exact ⟨r, ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩,
    (measure_mono ((ball_subset_ball (hr.2.le.trans (min_le_right _ _))).trans hi)).trans_lt hm, hb⟩

theorem weak_subsequence {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology (OnePoint X)]
    (ν : ℕ → Measure X) {B : ℝ≥0∞} (hf : B ≠ ⊤) (hb : ∀ j, ν j univ ≤ B) :
    ∃ (φ : ℕ → ℕ) (μ : Measure X), StrictMono φ ∧ μ univ ≤ B ∧
      ∀ U, MeasurableSet U → IsCompact (closure U) → μ (frontier U) = 0 →
        Tendsto (fun j => ν (φ j) U) atTop (𝓝 (μ U)) := by
  by_cases hz : B = 0
  · subst B
    refine ⟨id, 0, strictMono_id, by simp, fun U _ _ _ => ?_⟩
    have he (j) : ν j U = 0 := nonpos_iff_eq_zero.mp
      ((measure_mono (subset_univ U)).trans (hb j))
    simp [he]
  let : MeasurableSpace (OnePoint X) := borel _
  have : BorelSpace (OnePoint X) := ⟨rfl⟩
  let i : X → OnePoint X := OnePoint.some
  have hi : IsOpenEmbedding i := OnePoint.isOpenEmbedding_coe
  have he := hi.measurableEmbedding
  let m (j : ℕ) := (ν j).map i + (B - ν j univ) • Measure.dirac (OnePoint.infty : OnePoint X)
  have hm (j) : m j univ = B := by
    simp [m, Measure.map_apply he.measurable, add_tsub_cancel_of_le (hb j)]
  let p (j : ℕ) : ProbabilityMeasure (OnePoint X) :=
    ⟨B⁻¹ • m j, ⟨by rw [Measure.smul_apply, smul_eq_mul, hm, ENNReal.inv_mul_cancel hz hf]⟩⟩
  obtain ⟨q,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq p
  let Q := (q : Measure (OnePoint X))
  refine ⟨φ, B • Q.comap i, hφ, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, he.comap_apply]
    exact mul_le_of_le_one_right' (prob_le_one)
  intro U hU hK hnull
  rw [Measure.smul_apply, smul_eq_mul, he.comap_apply] at hnull ⊢
  have hzero := (mul_eq_zero.mp hnull).resolve_left hz
  have hfront : Q (frontier (i '' U)) = 0 := by
    apply measure_mono_null _ hzero
    intro y hy
    have hsub := closure_minimal (image_mono (f := i) (subset_closure (s := U)))
      (hK.image hi.continuous).isClosed
    obtain ⟨x,_,rfl⟩ := hsub (frontier_subset_closure hy)
    refine ⟨x, ?_, rfl⟩
    change x ∈ i ⁻¹' frontier (i '' U) at hy
    rwa [hi.isOpenMap.preimage_frontier_eq_frontier_preimage hi.continuous,
      preimage_image_eq _ hi.injective] at hy
  have ht' := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht hfront
  refine (ENNReal.Tendsto.const_mul ht' (Or.inr hf)).congr' (Eventually.of_forall fun j => ?_)
  change B * (B⁻¹ • m (φ j)) (i '' U) = _
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.mul_inv_cancel_left hz hf]
  have hout : OnePoint.infty ∉ i '' U := OnePoint.infty_notMem_image_coe
  simp [m, Measure.map_apply he.measurable (he.measurableSet_image.mpr hU),
    preimage_image_eq _ hi.injective, Measure.dirac_apply, hout]

open HarmonicDisk Extrinsic
variable {N : Manifold} (h : RiemannianMetric N)

theorem plane_weak (u : ℕ → Plane → N) (D : ℕ → Set Plane)
    {B : ℝ≥0∞} (hf : B ≠ ⊤) (hb : ∀ j, mass h (u j) (D j) ≤ B) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Plane), StrictMono φ ∧ μ univ ≤ B ∧
      ∀ U, MeasurableSet U → IsCompact (closure U) → μ (frontier U) = 0 →
        Tendsto (fun j => mass h (u (φ j)) (U ∩ D (φ j))) atTop (𝓝 (μ U)) := by
  let e := onePointEquivSphereOfFinrankEq (V := Plane) (ι := Fin 3) (by simp [Plane, Extrinsic.Ambient])
  have : SecondCountableTopology (OnePoint Plane) := e.isEmbedding.secondCountableTopology
  let ν (j : ℕ) := (volume.restrict (D j)).withDensity
    (fun x => ENNReal.ofReal (density h (u j) x))
  have eq (j : ℕ) (U : Set Plane) (hU : MeasurableSet U) :
      ν j U = mass h (u j) (U ∩ D j) := by
    rw [show ν j = _ from rfl, withDensity_apply _ hU, Measure.restrict_restrict hU]
    rfl
  obtain ⟨φ,μ,hφ,hm,ht⟩ := weak_subsequence ν hf (fun j => by
    rw [eq j _ MeasurableSet.univ, univ_inter]; exact hb j)
  refine ⟨φ,μ,hφ,hm,fun U hU hK hz => ?_⟩
  simpa only [fun j => eq j U hU] using ht U hU hK hz

lemma onePoint_countable (X : Type) [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] : SecondCountableTopology (OnePoint X) := by
  let i : X → OnePoint X := OnePoint.some
  let p := (OnePoint.infty : OnePoint X)
  have hp : IsOpen ({p} : Set (OnePoint X)) := by
    rw [show ({p} : Set (OnePoint X)) = (i '' univ)ᶜ by
      rw [image_univ]; exact OnePoint.compl_range_coe.symm]
    exact OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_univ,isCompact_univ⟩
  apply IsTopologicalBasis.secondCountableTopology _
    (((countable_countableBasis X).image (image i)).insert {p})
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ (rfl | ⟨s,hs,rfl⟩)
    · exact hp
    exact OnePoint.isOpen_image_coe.mpr (isOpen_of_mem_countableBasis hs)
  intro x U hx hU
  induction x using OnePoint.rec with
  | infty => exact ⟨{p}, mem_insert _ _, rfl, singleton_subset_iff.mpr hx⟩
  | coe x =>
    obtain ⟨V,hV,hxV,hs⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show x ∈ i ⁻¹' U from hx) (hU.preimage OnePoint.continuous_coe)
    exact ⟨i '' V, mem_insert_of_mem _ (mem_image_of_mem _ hV),
      mem_image_of_mem i hxV, image_subset_iff.mpr hs⟩

open Geometry MapEnergy
attribute [local instance] baseMeas
local instance baseBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma surface_measure {M : Manifold} (g : RiemannianMetric M) (P : ChartPartition M)
    (v : M → N) :
    ∃ μ : Measure M, ∀ U, MeasurableSet U → μ U = energyIntegral g h v P U := by
  let e := fun i => extChartAt M.model (P.center i)
  let f (i : P.indices) (z : Model M) :=
    let x := (e i).symm z
    let b := chartFrame (P.center i) x
    ENNReal.ofReal (energyDensity g h v x *
      Real.sqrt (Matrix.of fun i j => g.g x (b i) (b j)).det)
  let ν (i : P.indices) := ((volume.withDensity (f i)).restrict (e i).target)
  refine ⟨Measure.sum (fun i => ((ν i).map (e i).symm).restrict (P.piece i)), ?_⟩
  intro U hU
  rw [Measure.sum_apply _ hU]
  unfold energyIntegral integrateDensity
  apply tsum_congr
  intro i
  have hm : MeasurableSet (e i).target := by
    unfold e
    rw [extChartAt_target]
    exact (((chartAt _ _).open_target.preimage M.model.continuous_symm).measurableSet).inter
      M.model.isClosed_range.measurableSet
  have ha : AEMeasurable (e i).symm (ν i) :=
    (continuousOn_extChartAt_symm _).aemeasurable hm
  rw [Measure.restrict_apply hU, inter_comm U,
    Measure.map_apply_of_aemeasurable ha ((P.borel i).inter hU)]
  unfold ν
  rw [Measure.restrict_apply' hm, inter_comm,
    ← (e i).image_eq_target_inter_inv_preimage (inter_subset_left.trans (P.subordinate i)),
    withDensity_apply']

theorem surface_weak {M : Manifold} [CompactSpace M]
    (g : RiemannianMetric M) (P : ChartPartition M) (u : ℕ → M → N)
    {B : ℝ≥0∞} (hf : B ≠ ⊤) (hb : ∀ j, energyIntegral g h (u j) P univ ≤ B) :
    ∃ (φ : ℕ → ℕ) (μ : Measure M), StrictMono φ ∧ μ univ ≤ B ∧
      ∀ U, MeasurableSet U → IsCompact (closure U) → μ (frontier U) = 0 →
        Tendsto (fun j => energyIntegral g h (u (φ j)) P U) atTop (𝓝 (μ U)) := by
  have := onePoint_countable M
  choose ν he using fun j => surface_measure h g P (u j)
  obtain ⟨φ,μ,hφ,hm,ht⟩ := weak_subsequence ν hf (fun j => by
    rw [he j _ MeasurableSet.univ]; exact hb j)
  refine ⟨φ,μ,hφ,hm,fun U hU hK hz => ?_⟩
  simpa only [fun j => he j U hU] using ht U hU hK hz

lemma mass_mono (u : Plane → N) {U V : Set Plane} (hs : U ⊆ V) :
    mass h u U ≤ mass h u V := lintegral_mono_set hs

lemma disk_small {u : Plane → N} {U : Set Plane} (hu : FlatHarmonic h u U)
    (ho : IsOpen U) {c : Plane} {r ε : ℝ} (hr : 0 < r)
    (hs : closedBall c r ⊆ U) (hm : mass h u (ball c r) < ENNReal.ofReal ε) :
    Small h u c r ε := by
  have hsub := ball_subset_closedBall.trans hs
  have hi : IntegrableOn (density h u) (ball c r) :=
    (((densitySmooth h ho hu.1).continuousOn.mono hs).integrableOn_compact
      (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  refine ⟨hr, hu.1.mono hsub, fun x hx => hu.2 x (hsub hx), hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (density_nonneg h u)) hi.aestronglyMeasurable]
  exact (ENNReal.toReal_lt_toReal (hm.trans_le le_top |>.ne) ENNReal.ofReal_ne_top).mpr hm
    |>.trans_le (le_of_eq (ENNReal.toReal_ofReal
      (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hm)).le))

lemma entire_constant [CompactSpace N] {ε : ℝ} (ht : GradientThreshold h ε)
    {u : Plane → N} (hu : FlatHarmonic h u univ) (hm : mass h u univ < ENNReal.ofReal ε)
    (a b : Plane) : u a = u b := by
  obtain ⟨he,C,hC,hg⟩ := ht
  have hz (x : Plane) : Real.sqrt (2 * density h u x) = 0 := by
    by_contra! hn
    have hp := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)
    obtain ⟨r,hr⟩ := exists_gt (C * Real.sqrt ε / Real.sqrt (2 * density h u x))
    have hr' : 0 < r := lt_of_le_of_lt (by positivity) hr
    have hs := disk_small h hu isOpen_univ hr' (subset_univ (closedBall x r))
      ((mass_mono h u (subset_univ _)).trans_lt hm)
    exact (not_le.mpr ((div_lt_iff₀ hp).mp hr)) ((hg u x r hs x
      (mem_ball_self (half_pos hr'))).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2.2.2.2.le) hC.le))
  obtain ⟨n,e,he',hc,hi⟩ := Support.existsEuclideanEmbedding N
  obtain ⟨D,hd,hcomp⟩ := comparison N h n e he' hi
  have hs := contMDiffOn_univ.mp hu.1
  apply hc.injective
  apply is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := e ∘ u) _ _ a b
  · intro x
    exact ((he' _).comp x (hs x)).contDiffAt.differentiableAt (by simp)
  · intro x
    have hb := embeddedBound h he' hd (fun y v => (hcomp y v).1) u x (hs x)
    rw [hz x, mul_zero, mul_zero] at hb
    exact norm_le_zero_iff.mp hb

theorem sphereGap : gap := by
  intro N _ h ε ht u hu hn
  obtain ⟨x,y,hxy⟩ := hn
  exact le_of_not_gt fun hm => hxy (entire_constant h ht hu.1 hm x y)


/- The same extracted subsequence works at every good center. The radius
may be taken smaller than any prescribed positive bound. -/
theorem plane_disks (u : ℕ → Plane → N) (c : ℕ → Plane) (r : ℕ → ℝ)
    {B : ℝ≥0∞} (hf : B ≠ ⊤)
    (hex : ∀ K : Set Plane, IsCompact K → ∀ᶠ j in atTop, K ⊆ ball (c j) (r j))
    (hu : ∀ j, FlatHarmonic h (u j) (ball (c j) (r j)) ∧ mass h (u j) (ball (c j) (r j)) ≤ B)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Plane), StrictMono φ ∧ μ univ ≤ B ∧
      (∀ U, MeasurableSet U → IsCompact (closure U) → μ (frontier U) = 0 →
        Tendsto (fun j => mass h (u (φ j)) (U ∩ ball (c (φ j)) (r (φ j)))) atTop (𝓝 (μ U))) ∧
      {x | ENNReal.ofReal δ ≤ μ {x}}.Finite ∧
      ∀ x, μ {x} < ENNReal.ofReal δ → ∀ R : ℝ, 0 < R →
        ∃ s ∈ Ioo 0 R, ∀ᶠ j in atTop, Small h (u (φ j)) x s δ := by
  obtain ⟨φ,μ,hφ,hm,ht⟩ := plane_weak h u (fun j => ball (c j) (r j)) hf
    (fun j => (hu j).2)
  have hfin := ne_top_of_le_ne_top hf hm
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  refine ⟨φ,μ,hφ,hm,ht,finite_atoms μ hfin hd,?_⟩
  intro x hx R hR
  obtain ⟨s,hs,hm',hz⟩ := good_radius μ hx hR
  refine ⟨s,hs,?_⟩
  have hk := isCompact_closedBall x s
  have hc := hk.of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  filter_upwards [hφ.tendsto_atTop.eventually (hex _ hk),
    (ht _ measurableSet_ball hc hz).eventually (gt_mem_nhds hm')] with j hj hj'
  rw [inter_eq_self_of_subset_left (ball_subset_closedBall.trans hj)] at hj'
  exact disk_small h (hu _).1 isOpen_ball hs.1 hj hj'

section Jets
open BoundedContinuousFunction
abbrev halfDisk := closedBall (0 : Plane) (1/2)
abbrev JetSpace (n k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => Plane) (Ambient n)
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
lemma jet_finite (n k : ℕ) : FiniteDimensional ℝ (JetSpace n k) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Plane (Ambient n)).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Plane)
      (Ambient n)).symm.toLinearEquiv.finiteDimensional

theorem jet_compact {n : ℕ} (f : ℕ → Plane → Ambient n) (k : ℕ)
    (hs : ∀ᶠ j in atTop, ∀ x ∈ halfDisk, ContDiffAt ℝ ∞ (f j) x)
    (hb : ∀ l : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ halfDisk,
      ‖iteratedFDeriv ℝ l (f j) x‖ ≤ C) :
    ∃ (F : ℕ → (↥halfDisk →ᵇ JetSpace n k)), IsCompact (closure (range F)) ∧
      ∀ᶠ j in atTop, ∀ x : ↥halfDisk, F j x = iteratedFDeriv ℝ k (f j) x.val := by
  obtain ⟨A,ha⟩ := hb k
  obtain ⟨B,hb'⟩ := hb (k+1)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hs.and (ha.and hb'))
  let g (j : ℕ) := iteratedFDeriv ℝ k (f (max m j))
  have hd (j) (x) (hx : x ∈ halfDisk) : DifferentiableAt ℝ (g j) x :=
    ((hm _ (le_max_left _ j)).1 x hx).differentiableAt_iteratedFDeriv (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
  have hl (j) : LipschitzOnWith B.toNNReal (g j) halfDisk := by
    apply (convex_closedBall (0 : Plane) (1/2)).lipschitzOnWith_of_nnnorm_fderiv_le (hd j)
    intro x hx
    change ‖fderiv ℝ (iteratedFDeriv ℝ k (f (max m j))) x‖ ≤ (B.toNNReal : ℝ)
    rw [norm_fderiv_iteratedFDeriv]
    exact ((hm _ (le_max_left _ j)).2.2 x hx).trans (Real.le_coe_toNNReal _)
  let F (j) : ↥halfDisk →ᵇ JetSpace n k :=
    mkOfCompact ⟨fun x => g j x.val,(hl j).to_restrict.continuous⟩
  refine ⟨F, ?_, ?_⟩
  have hfd : FiniteDimensional ℝ (JetSpace n k) := jet_finite n k
  have hp := FiniteDimensional.proper ℝ (JetSpace n k)
  · apply arzela_ascoli _ (isCompact_closedBall (0 : JetSpace n k) A)
    · rintro _ x ⟨j,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      exact (hm _ (le_max_left _ j)).2.1 _ x.property
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ B.toNNReal
      rintro ⟨_,j,rfl⟩
      exact (hl j).to_restrict
  · filter_upwards [eventually_ge_atTop m] with j hj
    intro x
    change iteratedFDeriv ℝ k (f (max m j)) x.val = _
    rw [max_eq_right hj]

theorem jet_diagonal {ι : Type} [Countable ι] {n : ℕ} (f : ι → ℕ → Plane → Ambient n)
    (hs : ∀ i, ∀ᶠ j in atTop, ∀ x ∈ halfDisk, ContDiffAt ℝ ∞ (f i j) x)
    (hb : ∀ i (k : ℕ), ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ halfDisk,
      ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i (k : ℕ), ∃ v : Plane → JetSpace n k,
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f i (φ j))) v atTop halfDisk := by
  classical
  choose F hc he using fun a : ι × ℕ => jet_compact (f a.1) a.2 (hs a.1) (hb a.1)
  let G (j : ℕ) := fun a => F a j
  obtain ⟨g,_,φ,hφ,ht⟩ := (isCompact_pi_infinite hc).tendsto_subseq (x := G)
    (fun j a => subset_closure (mem_range_self j))
  refine ⟨φ,hφ,fun i k => ⟨fun x => if hx : x ∈ halfDisk then g (i,k) ⟨x,hx⟩ else 0,?_⟩⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hd := Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp ht (i,k)) ε hε
  filter_upwards [hd,hφ.tendsto_atTop.eventually (he (i,k))] with j hj hj'
  intro x hx
  rw [dite_eq_left hx, dist_comm, ← hj' ⟨x,hx⟩]
  exact (dist_coe_le_dist _).trans_lt hj

theorem scaled_compactness
    {N : Manifold} [CompactSpace N] (h : RiemannianMetric N) :
    ∃ ε : ℝ, GradientThreshold h ε ∧
    ∀ (n : ℕ) (e : N → Ambient n), ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e →
      IsClosedEmbedding e → (∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x)) →
    ∀ (ι : Type) [Countable ι] (u : ι → ℕ → Plane → N) (c : ι → Plane) (r : ι → ℝ),
      (∀ i, ∀ᶠ j in atTop, Small h (u i j) (c i) (r i) ε) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i (k : ℕ), ∃ v : Plane → JetSpace n k,
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k
          (fun z : Plane => e (u i (φ j) (c i + r i • z)))) v atTop halfDisk := by
  obtain ⟨ε,C,hε,hC,hg,ha⟩ := HarmonicDisk.estimates N h
  refine ⟨ε,⟨hε,C,hC,hg⟩,?_⟩
  intro n e he hc hi ι _ u c r hu
  apply jet_diagonal (fun i j z => e (u i j (c i + r i • z)))
  · intro i
    filter_upwards [hu i] with j hj
    intro x hx
    have hz : c i + r i • x ∈ ball (c i) (r i) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hj.1]
      apply mul_lt_of_lt_one_right hj.1
      have h₁ : ‖x‖ ≤ 1/2 := by simpa [halfDisk] using hx
      linarith
    have hd : ContDiff ℝ ∞ (fun y : Plane => c i + r i • y) := by fun_prop
    have ht := (hj.2.1 _ hz).contMDiffAt (isOpen_ball.mem_nhds hz)
    exact ((he _).comp x (ht.comp x hd.contDiffAt.contMDiffAt)).contDiffAt
  intro i k
  cases k with
  | zero =>
    obtain ⟨A,hA⟩ := (isCompact_range he.continuous).isBounded.exists_norm_le
    refine ⟨A,Eventually.of_forall fun j x _ => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact hA _ (mem_range_self _)
  | succ k =>
    obtain ⟨A,hA,ht⟩ := ha n e he hc hi (3/4) (by norm_num) (by norm_num) k
    refine ⟨A * Real.sqrt ε, ?_⟩
    filter_upwards [hu i] with j hj
    intro x hx
    exact (ht _ _ _ hj x (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 3/4) hx)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj.2.2.2.2.le) hA.le)

lemma jet_limit {n : ℕ} {f : ℕ → Plane → Ambient n} {v : Plane → Ambient n}
    {U : Set Plane} (ho : IsOpen U)
    (hs : ∀ᶠ j in atTop, ∀ x ∈ U, ContDiffAt ℝ ∞ (f j) x)
    (ht : ∀ k, ∃ g, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j)) g atTop U)
    (hv : ∀ x ∈ U, Tendsto (fun j => f j x) atTop (𝓝 (v x))) :
    ContDiffOn ℝ ∞ v U ∧ ∀ k, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j))
      (iteratedFDeriv ℝ k v) atTop U := by
  choose g hg using ht
  obtain ⟨m,hm⟩ := eventually_atTop.mp hs
  let F := fun j => f (max m j)
  have hg' (k) : TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (F j)) (g k) atTop U := by
    apply (hg k).congr
    filter_upwards [eventually_ge_atTop m] with j hj
    simp [F,max_eq_right hj,EqOn]
  let L (k : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Plane) (Ambient n)
  have step (k : ℕ) (hk : EqOn (g k) (iteratedFDeriv ℝ k v) U) (x) (hx : x ∈ U) :
      HasFDerivAt (iteratedFDeriv ℝ k v) (L k (g (k+1) x)) x := by
    have hd := (L k).isometry.uniformContinuous.comp_tendstoUniformlyOn (hg' (k+1))
    apply hasFDerivAt_of_tendstoUniformlyOn (f := fun j => iteratedFDeriv ℝ k (F j))
      ho hd _ (fun y hy => ((hg' k).congr_right hk).tendsto_at hy) hx
    intro j y hy
    have h := (hm _ (le_max_left m j) y hy).differentiableAt_iteratedFDeriv
      (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    have hh := h.hasFDerivAt
    rw [fderiv_iteratedFDeriv] at hh
    exact hh
  have eq (k) : EqOn (g k) (iteratedFDeriv ℝ k v) U := by
    induction k with
    | zero =>
      intro x hx
      apply tendsto_nhds_unique ((hg 0).tendsto_at hx)
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ Plane (Ambient n)).symm.continuous.continuousAt.tendsto.comp
        (hv x hx)
    | succ k ih =>
      intro x hx
      apply (L k).injective
      have e := (step k ih x hx).fderiv
      rw [fderiv_iteratedFDeriv] at e
      exact e.symm
  refine ⟨?_,fun k => (hg k).congr_right (eq k)⟩
  apply contDiffOn_of_differentiableOn
  intro k _
  have hd : DifferentiableOn ℝ (iteratedFDeriv ℝ k v) U :=
    fun x hx => (step k (eq k) x hx).differentiableAt.differentiableWithinAt
  exact hd.congr (iteratedFDerivWithin_of_isOpen k ho)

theorem embedded_limit {N : Manifold} {n : ℕ} {e : N → Ambient n}
    (hc : IsClosedEmbedding e) {u : ℕ → Plane → N} {U : Set Plane} (ho : IsOpen U)
    (hs : ∀ᶠ j in atTop, ∀ x ∈ U, ContDiffAt ℝ ∞ (e ∘ u j) x)
    (ht : ∀ k, ∃ g, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (e ∘ u j)) g atTop U) :
    ∃ v : Plane → N, ContDiffOn ℝ ∞ (e ∘ v) U ∧
      (∀ x ∈ U, Tendsto (fun j => u j x) atTop (𝓝 (v x))) ∧
      ∀ k, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (e ∘ u j))
        (iteratedFDeriv ℝ k (e ∘ v)) atTop U := by
  classical
  obtain ⟨g,hg⟩ := ht 0
  let L := continuousMultilinearCurryFin0 ℝ Plane (Ambient n)
  have he (x) (hx : x ∈ U) : Tendsto (fun j => e (u j x)) atTop (𝓝 (L (g x))) := by
    have ht' := (L.continuous.tendsto (g x)).comp (hg.tendsto_at hx)
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,L,
      LinearIsometryEquiv.apply_symm_apply] using ht'
  have hm (x) (hx : x ∈ U) : L (g x) ∈ range e :=
    hc.isClosed_range.mem_of_tendsto (he x hx) (Eventually.of_forall fun j => mem_range_self _)
  let v := fun x => if hx : x ∈ U then (hm x hx).choose else u 0 x
  have hv (x) (hx : x ∈ U) : Tendsto (fun j => e (u j x)) atTop (𝓝 (e (v x))) := by
    simp only [v,dite_eq_left hx,(hm x hx).choose_spec]
    exact he x hx
  obtain ⟨hd,hd'⟩ := jet_limit (f := fun j => e ∘ u j) (v := e ∘ v) ho hs ht hv
  exact ⟨v,hd,fun x hx => hc.isInducing.tendsto_nhds_iff.mpr (hv x hx),hd'⟩

end Jets
section PlaneExtraction
set_option maxHeartbeats 800000

lemma jet_dilation {n : ℕ} (f : Plane → Ambient n) (r : ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun x => f (r • x)) =
      r ^ k • (fun x => iteratedFDeriv ℝ k f (r • x)) := by
  induction k with
  | zero => ext; simp
  | succ k ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih]
    simp only [Function.comp_apply, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_comp_smul, smul_smul, ← pow_succ, map_smul]

lemma unscale {n k : ℕ} (f : ℕ → Plane → Ambient n) (c : Plane) {r : ℝ} (hr : 0 < r)
    {v : Plane → JetSpace n k}
    (ht : TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k
      (fun z : Plane => f j (c + r • z))) v atTop halfDisk) :
    ∃ w, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j)) w atTop (ball c (r/2)) := by
  let L := fun x : Plane => r⁻¹ • (x - c)
  have hs : ball c (r/2) ⊆ L ⁻¹' halfDisk := by
    intro x hx
    change dist (r⁻¹ • (x-c)) 0 ≤ 1/2
    rw [dist_zero_right, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr, ← dist_eq_norm]
    linarith [mem_ball.mp hx]
  have hc : UniformContinuous (fun z : JetSpace n k => (r^k)⁻¹ • z) :=
    ((r^k)⁻¹ • ContinuousLinearMap.id ℝ (JetSpace n k)).uniformContinuous
  refine ⟨_, (hc.comp_tendstoUniformlyOn ((ht.comp L).mono hs)).congr ?_⟩
  exact Eventually.of_forall fun j x _ => by
    change (r^k)⁻¹ • iteratedFDeriv ℝ k (fun z => f j (c + r • z)) (L x) = _
    have he := congrFun (jet_dilation (fun z => f j (c + z)) r k) (L x)
    rw [he, Pi.smul_apply,
      inv_smul_smul₀ (pow_ne_zero k hr.ne'), iteratedFDeriv_comp_add_left]
    simp [L,smul_inv_smul₀ hr.ne']

lemma glue_limits {N : Manifold} {n : ℕ} {e : N → Ambient n}
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (hc : IsClosedEmbedding e)
    (u : ℕ → Plane → N) {ι : Type} (U : ι → Set Plane) (ho : ∀ i, IsOpen (U i))
    (hs : ∀ i, ∀ᶠ j in atTop, ∀ x ∈ U i, ContDiffAt ℝ ∞ (e ∘ u j) x)
    (ht : ∀ i k, ∃ g, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (e ∘ u j)) g atTop (U i)) :
    ∃ v : Plane → N, (∀ K ⊆ ⋃ i, U i, IsCompact K → ∀ k : ℕ, TendstoUniformlyOn
      (fun j => iteratedFDeriv ℝ k (e ∘ u j)) (iteratedFDeriv ℝ k (e ∘ v)) atTop K) ∧
      ContDiffOn ℝ ∞ (e ∘ v) (⋃ i, U i) ∧
      ∀ x ∈ ⋃ i, U i, Tendsto (fun j => u j x) atTop (𝓝 (v x)) := by
  classical
  have hx (x : Plane) : ∃ y : N, x ∈ ⋃ i, U i → Tendsto (fun j => u j x) atTop (𝓝 y) := by
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
      obtain ⟨v,_,hv,_⟩ := embedded_limit hc (ho i) (hs i) (ht i)
      exact ⟨v x,fun _ => hv x hxi⟩
    exact ⟨u 0 x,fun h => (hx h).elim⟩
  choose v hv using hx
  have hd (i) := jet_limit (v := e ∘ v) (f := fun j => e ∘ u j) (ho i) (hs i) (ht i)
    (fun x h => (he.continuous.tendsto _).comp (hv x (mem_iUnion.mpr ⟨i,h⟩)))
  refine ⟨v,?_,?_,hv⟩
  · intro K hK hk k
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    exact (tendstoLocallyUniformlyOn_iUnion ho
      (fun i => ((hd i).2 k).tendstoLocallyUniformlyOn)).mono hK
  · intro x hx'
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx'
    exact ((hd i).1.contDiffAt ((ho i).mem_nhds hxi)).contDiffWithinAt

theorem plane_smooth_extraction {N : Manifold} [CompactSpace N] (h : RiemannianMetric N) :
    ∃ ε : ℝ, GradientThreshold h ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
    ∀ (u : ℕ → Plane → N) (c : ℕ → Plane) (r : ℕ → ℝ) (B : ℝ≥0∞), B ≠ ⊤ →
    (∀ K : Set Plane, IsCompact K → ∀ᶠ j in atTop, K ⊆ ball (c j) (r j)) →
    (∀ j, FlatHarmonic h (u j) (ball (c j) (r j)) ∧ mass h (u j) (ball (c j) (r j)) ≤ B) →
    ∃ (φ : ℕ → ℕ) (μ : Measure Plane) (v : Plane → N), StrictMono φ ∧ μ univ ≤ B ∧
      (∀ U, MeasurableSet U → IsCompact (closure U) → μ (frontier U) = 0 →
        Tendsto (fun j => mass h (u (φ j)) (U ∩ ball (c (φ j)) (r (φ j)))) atTop (𝓝 (μ U))) ∧
      {x | ENNReal.ofReal δ ≤ μ {x}}.Finite ∧
      (∃ (n : ℕ) (e : N → Ambient n), ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e ∧
        IsClosedEmbedding e ∧ (∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x)) ∧
        ContDiffOn ℝ ∞ (e ∘ v) {x | ENNReal.ofReal δ ≤ μ {x}}ᶜ ∧
        ∀ K ⊆ {x | ENNReal.ofReal δ ≤ μ {x}}ᶜ, IsCompact K → ∀ k : ℕ, TendstoUniformlyOn
          (fun j => iteratedFDeriv ℝ k (e ∘ u (φ j))) (iteratedFDeriv ℝ k (e ∘ v)) atTop K) ∧
      ∀ x, μ {x} < ENNReal.ofReal δ → Tendsto (fun j => u (φ j) x) atTop (𝓝 (v x)) := by
  obtain ⟨ε,hε,hsc⟩ := scaled_compactness h
  refine ⟨ε,hε,?_⟩
  intro δ hd hde u c r B hf hex hu
  obtain ⟨ψ,μ,hψ,hm,ht,hfin,hgood⟩ := plane_disks h u c r hf hex hu hd
  let G := {x : Plane | μ {x} < ENNReal.ofReal δ}
  choose R hR hsmall using fun x : G => hgood x x.property 1 zero_lt_one
  let V (x : G) := ball x.val (R x / 2)
  obtain ⟨T,hT,hcov⟩ := isOpen_iUnion_countable V (fun _ => isOpen_ball)
  have : Countable T := hT.to_subtype
  let U (i : T) := V i.val
  have hsub : G ⊆ ⋃ i, U i := by
    intro x hx
    have hh : x ∈ ⋃ i, V i := mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (hR _).1)⟩
    rw [← hcov] at hh
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hh
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨n,e,he,hc,hi⟩ := Support.existsEuclideanEmbedding N
  have hs (i : T) : ∀ᶠ j in atTop, Small h (u (ψ j)) i.val.val (R i.val) ε :=
    (hsmall i.val).mono (fun _ hj => hj.mono hde.le)
  obtain ⟨σ,hσ,hk⟩ := hsc n e he hc hi T (fun _ j => u (ψ j)) (fun i => i.val.val)
    (fun i => R i.val) hs
  let φ := ψ ∘ σ
  have ht' (i : T) (k : ℕ) : ∃ g, TendstoUniformlyOn
      (fun j => iteratedFDeriv ℝ k (e ∘ u (φ j))) g atTop (U i) := by
    obtain ⟨v,hv⟩ := hk i k
    exact unscale (fun j => e ∘ u (φ j)) i.val.val (hR i.val).1 hv
  have hs' (i : T) : ∀ᶠ j in atTop, ∀ x ∈ U i, ContDiffAt ℝ ∞ (e ∘ u (φ j)) x := by
    filter_upwards [hσ.tendsto_atTop.eventually (hs i)] with j hj
    intro x hx
    have hy := ball_subset_ball (half_le_self (hR i.val).1.le) hx
    exact ((he _).comp x ((hj.2.1 _ hy).contMDiffAt (isOpen_ball.mem_nhds hy))).contDiffAt
  obtain ⟨v,hl,hdv,hv⟩ := glue_limits he hc (u ∘ φ) U (fun _ => isOpen_ball) hs' ht'
  refine ⟨φ,μ,v,hψ.comp hσ,hm,fun A ha hK hz => (ht A ha hK hz).comp hσ.tendsto_atTop,
    hfin,?_,fun x hx => hv x (hsub hx)⟩
  have hsub' : {x | ENNReal.ofReal δ ≤ μ {x}}ᶜ ⊆ ⋃ i, U i := by
    intro x hx
    exact hsub (show μ {x} < ENNReal.ofReal δ from
      lt_of_not_ge (show ¬ ENNReal.ofReal δ ≤ μ {x} from hx))
  exact ⟨n,e,he,hc,hi,hdv.mono hsub',fun K hK => hl K (hK.trans hsub')⟩

end PlaneExtraction

/-- Good neighborhoods can be chosen inside any given surface chart. -/
theorem surface_neighborhoods {N M : Manifold} [CompactSpace M]
    (g : RiemannianMetric M) (h : RiemannianMetric N) (P : ChartPartition M)
    (u : ℕ → M → N) {B : ℝ≥0∞} (hf : B ≠ ⊤)
    (hb : ∀ j, energyIntegral g h (u j) P univ ≤ B) {δ : ℝ} (hd : 0 < δ) :
    ∃ (φ : ℕ → ℕ) (μ : Measure M), StrictMono φ ∧ μ univ ≤ B ∧
      (∀ U, MeasurableSet U → μ (frontier U) = 0 →
        Tendsto (fun j => energyIntegral g h (u (φ j)) P U) atTop (𝓝 (μ U))) ∧
      {x | ENNReal.ofReal δ ≤ μ {x}}.Finite ∧
      ∀ x, μ {x} < ENNReal.ofReal δ → ∀ V ∈ 𝓝 x,
        ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ closure U ⊆ V ∧ μ (frontier U) = 0 ∧
          ∀ᶠ j in atTop, energyIntegral g h (u (φ j)) P U < ENNReal.ofReal δ := by
  obtain ⟨φ,μ,hφ,hm,ht⟩ := surface_weak h g P u hf hb
  have hfin := ne_top_of_le_ne_top hf hm
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  refine ⟨φ,μ,hφ,hm,fun U hU => ht U hU isClosed_closure.isCompact,
    finite_atoms μ hfin hd,?_⟩
  let : MetricSpace M := metrizableSpaceMetric M
  intro x hx V hV
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r,hr,hlt,hz⟩ := good_radius μ hx hR
  exact ⟨ball x r,isOpen_ball,mem_ball_self hr.1,
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball hr.2).trans hsub),hz,
    (ht _ measurableSet_ball isClosed_closure.isCompact hz).eventually (gt_mem_nhds hlt)⟩

end IndexGeometry.GEO12.BubbleBase

section
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk Geometry Extrinsic
section Equality
variable {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

lemma continuity_neighborhood (μ : Measure X) [IsFiniteMeasure μ]
    {K V : Set X} (hk : IsCompact K) (hv : IsOpen V) (hs : K ⊆ V) :
    ∃ U : Set X, K ⊆ U ∧ IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ V ∧ μ (frontier U) = 0 := by
  obtain ⟨r,hr,hi⟩ := hk.exists_cthickening_subset_open hv hs
  obtain ⟨s,hs',hz⟩ := exists_null_frontier_thickening μ K hr
  have ha := closure_thickening_subset_cthickening s K
  exact ⟨_,self_subset_thickening hs'.1 K,isOpen_thickening,
    hk.cthickening.of_isClosed_subset isClosed_closure ha,
    ha.trans ((cthickening_mono hs'.2.le K).trans hi),hz⟩

theorem measure_eq_off {μ ν : Measure X} [IsFiniteMeasure μ] {G : Set X} (ho : IsOpen G)
    (he : ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ G → μ (frontier U) = 0 →
      μ U = ν U) (U : Set X) (hu : MeasurableSet U) (hs : U ⊆ G) :
    μ U = ν U := by
  have hf : ν G ≤ μ univ := by
    have : LocallyCompactSpace G := ho.locallyCompactSpace
    let K := CompactExhaustion.choice G
    let L := fun n => (Subtype.val : G → X) '' K n
    have hm : Monotone L := fun _ _ h => image_mono (K.subset h)
    have eq : G = ⋃ n, L n := by simp [L,← image_iUnion,K.iUnion_eq]
    rw [eq, hm.measure_iUnion]
    apply iSup_le
    intro n
    obtain ⟨V,hV,hv,hk,hi,hz⟩ := continuity_neighborhood μ
      ((K.isCompact n).image continuous_subtype_val) ho (fun _ ⟨x,_,hx⟩ => hx ▸ x.property)
    apply (measure_mono hV).trans
    rw [← he V hv hk hi hz]
    exact measure_mono (subset_univ _)
  have : IsFiniteMeasure (ν.restrict G) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hf.trans_lt (measure_lt_top _ _)⟩
  have cmp (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
      (heq : ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ G → μ (frontier W) = 0 →
        a W = b W) : a U ≤ b U := by
    by_contra! hlt
    obtain ⟨K,hK,hk,hl⟩ := hu.exists_lt_isCompact hlt
    obtain ⟨V,hV,hv,hb⟩ := U.exists_isOpen_lt_of_lt _ hl
    obtain ⟨W,hW,hw,hc,hi,hz⟩ := continuity_neighborhood μ hk (hv.inter ho)
      (hK.trans (subset_inter hV hs))
    apply (not_le.mpr hb)
    calc
      a K ≤ a W := measure_mono hW
      _ = b W := heq W hw hc (hi.trans inter_subset_right) hz
      _ ≤ b V := measure_mono (subset_closure.trans (hi.trans inter_subset_left))
  have eq (W) (hw : IsOpen W) (hk : IsCompact (closure W)) (hi : closure W ⊆ G)
      (hz : μ (frontier W) = 0) : μ W = ν.restrict G W := by
    rw [Measure.restrict_apply hw.measurableSet, inter_eq_self_of_subset_left
      (subset_closure.trans hi), he W hw hk hi hz]
  have h := le_antisymm (cmp μ _ eq) (cmp _ μ (fun W a b c d => (eq W a b c d).symm))
  rwa [Measure.restrict_apply hu, inter_eq_self_of_subset_left hs] at h
end Equality

section DensityLimit
variable {N : Manifold} (h : RiemannianMetric N) {u : ℕ → Plane → N} {v : Plane → N}

lemma mass_tendsto {U : Set Plane} (ho : IsOpen U) (hc : IsCompact (closure U))
    (hv : ContinuousOn (density h v) (closure U))
    (hu : ∀ᶠ j in atTop, ContinuousOn (density h (u j)) U)
    (ht : TendstoUniformlyOn (fun j => density h (u j)) (density h v) atTop (closure U)) :
    Tendsto (fun j => mass h (u j) U) atTop (𝓝 (mass h v U)) := by
  obtain ⟨C,hC⟩ := hc.bddAbove_image hv
  apply tendsto_lintegral_filter_of_dominated_convergence' (fun _ => ENNReal.ofReal (C + 1))
  · filter_upwards [hu] with j hj
    exact (hj.aemeasurable ho.measurableSet).ennreal_ofReal
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with j hj
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hh := hj x (subset_closure hx)
    rw [Real.dist_eq, abs_lt] at hh
    have hl : density h v x ≤ C := hC (mem_image_of_mem _ (subset_closure hx))
    apply ENNReal.ofReal_le_ofReal
    linarith
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hc.measure_lt_top.ne (measure_mono subset_closure))
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact (ENNReal.continuous_ofReal.tendsto _).comp (ht.tendsto_at (subset_closure hx))

lemma energy_identification {G : Set Plane} (ho : IsOpen G) {μ : Measure Plane}
    [IsFiniteMeasure μ] (D : ℕ → Set Plane)
    (hex : ∀ K, IsCompact K → ∀ᶠ j in atTop, K ⊆ D j)
    (hw : ∀ U, MeasurableSet U → IsCompact (closure U) → μ (frontier U) = 0 →
      Tendsto (fun j => mass h (u j) (U ∩ D j)) atTop (𝓝 (μ U)))
    (hu : ∀ j, ContinuousOn (density h (u j)) (D j))
    (hv : ContinuousOn (density h v) G)
    (ht : ∀ K ⊆ G, IsCompact K →
      TendstoUniformlyOn (fun j => density h (u j)) (density h v) atTop K)
    (A : Set Plane) (hA : MeasurableSet A) (hs : A ⊆ G) : μ A = mass h v A := by
  unfold mass
  rw [← withDensity_apply _ hA]
  apply measure_eq_off ho _ A hA hs
  intro U hU hk hi hz
  rw [withDensity_apply _ hU.measurableSet]
  have he := (hex _ hk).mono fun j hj => subset_closure.trans hj
  apply tendsto_nhds_unique (hw U hU.measurableSet hk hz)
  apply (mass_tendsto h hU hk (hv.mono hi) (he.mono fun j hj => (hu j).mono hj)
    (ht _ hi hk)).congr'
  filter_upwards [he] with j hj
  rw [inter_eq_self_of_subset_left hj]
end DensityLimit
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk Geometry Extrinsic
section Patching
variable {N : Manifold} (h : RiemannianMetric N) {u v : Plane → N}

lemma partial_eq {x : Plane} (he : v =ᶠ[𝓝 x] u) (i : Fin 2) :
    @Eq (Model N) (partialMap v i x) (partialMap u i x) := by
  unfold partialMap
  rw [he.mfderiv_eq]
  rfl

lemma density_eq {x : Plane} (he : v =ᶠ[𝓝 x] u) :
    density h v x = density h u x := by
  unfold density
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  generalize hv : partialMap v i x = a
  have ha := partial_eq he i
  rw [hv] at ha
  rw [ha, he.self_of_nhds]

lemma tension_zero {x : Plane} (he : v =ᶠ[𝓝 x] u) (hu : tension h u x = 0) :
    tension h v x = 0 := by
  have eq (a : N) (i : Fin 2) :
      (fun y => components a (v y) (partialMap v i y)) =ᶠ[𝓝 x]
        (fun y => components a (u y) (partialMap u i y)) := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    have hy' : v =ᶠ[𝓝 y] u := hy
    rw [partial_eq hy' i, hy'.self_of_nhds]
  have ht : @Eq (Model N) (tension h v x) (tension h u x) := by
    unfold tension
    dsimp only
    apply Finset.sum_congr rfl
    intro i _
    rw [(eq (v x) i).fderiv_eq,partial_eq he i,he.self_of_nhds]
  exact ht.trans hu

lemma mass_eq {G : Set Plane} (ho : IsOpen G) (he : EqOn v u G)
    {U : Set Plane} (hm : MeasurableSet U) (hs : U ⊆ G) : mass h v U = mass h u U := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [density_eq h (he.eventuallyEq_of_mem (ho.mem_nhds (hs hx)))]

lemma smoothLimit_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → N} {G : Set E} (ho : IsOpen G) (he : EqOn v u G)
    {w : ℕ → E → N} (hl : SmoothLimit G w u) : SmoothLimit G w v := by
  obtain ⟨n,e,hs,hc,hi,ht⟩ := hl
  refine ⟨n,e,hs,hc,hi,fun K hk hK k => (ht K hk hK k).congr_right ?_⟩
  have he' : EqOn (e ∘ u) (e ∘ v) G := fun x hx => congrArg e (he hx).symm
  intro x hx
  rw [← iteratedFDerivWithin_of_isOpen k ho (hk hx),
    ← iteratedFDerivWithin_of_isOpen k ho (hk hx)]
  exact he'.iteratedFDerivWithin k (hk hx)

theorem patch_finite [CompactSpace N] (rem : removal) {S : Set Plane} (hs : S.Finite)
    (hu : FlatHarmonic h u Sᶜ) (hi : IntegrableOn (density h u) Sᶜ) :
    ∃ v : Plane → N, EqOn v u Sᶜ ∧ FlatHarmonic h v univ ∧ mass h v univ = mass h u Sᶜ := by
  classical
  have localExt (x : S) : ∃ r : ℝ, ∃ w : Plane → N, 0 < r ∧
      ball x.val r \ {x.val} ⊆ Sᶜ ∧ EqOn w u (ball x.val r \ {x.val}) ∧
      FlatHarmonic h w (ball x.val r) := by
    have ho := (hs.sdiff (t := {x.val})).isClosed.isOpen_compl
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho x.val (by simp)
    have hsub : ball x.val r \ {x.val} ⊆ Sᶜ :=
      fun y hy h => hb hy.1 ⟨h,hy.2⟩
    obtain ⟨w,he,hw,ht⟩ := rem N h u x.val r hr (hu.1.mono hsub)
      (fun y hy => hu.2 y (hsub hy)) (hi.mono_set hsub)
    exact ⟨r,w,hr,hsub,he,hw,ht⟩
  choose r w hr hb he hw using localExt
  let v (x : Plane) := if hx : x ∈ S then w ⟨x,hx⟩ x else u x
  have hv : EqOn v u Sᶜ := fun x hx => dite_eq_right hx
  have good (x : Plane) :
      ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ v x ∧ tension h v x = 0 := by
    by_cases hx : x ∈ S
    · let a : S := ⟨x,hx⟩
      have eq : v =ᶠ[𝓝 x] w a := by
        filter_upwards [ball_mem_nhds x (hr a)] with y hy
        by_cases hyx : y = x
        · subst y; exact dite_eq_left hx
        have hm : y ∈ ball a.val (r a) \ {a.val} := ⟨hy,hyx⟩
        exact (hv (hb a hm)).trans (he a hm).symm
      exact ⟨((hw a).1.contMDiffAt (ball_mem_nhds x (hr a))).congr_of_eventuallyEq eq,
        tension_zero h eq ((hw a).2 _ (mem_ball_self (hr a)))⟩
    have hh := hs.isClosed.isOpen_compl.mem_nhds (show x ∈ Sᶜ from hx)
    have eq := hv.eventuallyEq_of_mem hh
    exact ⟨(hu.1.contMDiffAt hh).congr_of_eventuallyEq eq,tension_zero h eq (hu.2 x hx)⟩
  refine ⟨v,hv,⟨fun x _ => (good x).1.contMDiffWithinAt,fun x _ => (good x).2⟩,?_⟩
  rw [← mass_eq h hs.isClosed.isOpen_compl hv hs.measurableSet.compl Subset.rfl]
  unfold mass
  have hae : ∀ᵐ x ∂(volume : Measure Plane), x ∈ Sᶜ := by
    rw [ae_iff]; simpa using hs.countable.measure_zero (volume : Measure Plane)
  rw [Measure.restrict_univ, Measure.restrict_eq_self_of_ae_mem hae]
end Patching
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk Geometry Extrinsic
section Joint
variable {N : Manifold} {n : ℕ} {e : N → Ambient n}
  {G : Set Plane} {u : ℕ → Plane → N} {v : Plane → N}

abbrev joint (x : Plane) := (atTop : Filter ℕ) ×ˢ 𝓝 x

structure LocalLimit (e : N → Ambient n) (G : Set Plane)
    (u : ℕ → Plane → N) (v : Plane → N) : Prop where
  opened : IsOpen G
  emb : IsClosedEmbedding e
  regular : ContDiffOn ℝ ∞ (e ∘ v) G
  jets : ∀ K ⊆ G, IsCompact K → ∀ k : ℕ, TendstoUniformlyOn
    (fun j => iteratedFDeriv ℝ k (e ∘ u j)) (iteratedFDeriv ℝ k (e ∘ v)) atTop K
  smooth : ∀ x ∈ G, ∀ᶠ p in joint x, ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ (u p.1) p.2

namespace LocalLimit
variable (H : LocalLimit e G u v)
include H

lemma cont : ContinuousOn v G := H.emb.isInducing.continuousOn_iff.mpr H.regular.continuousOn

lemma jet (k : ℕ) {x : Plane} (hx : x ∈ G) :
    Tendsto (fun p : ℕ × Plane => iteratedFDeriv ℝ k (e ∘ u p.1) p.2)
      (joint x) (𝓝 (iteratedFDeriv ℝ k (e ∘ v) x)) := by
  have hl := (tendstoLocallyUniformlyOn_iff_forall_isCompact H.opened
    (F := fun j => iteratedFDeriv ℝ k (e ∘ u j)) (f := iteratedFDeriv ℝ k (e ∘ v)) (p := atTop)).mpr
    (fun K hk hc => H.jets K hk hc k)
  have hc := (H.regular.contDiffAt (H.opened.mem_nhds hx)).continuousAt_iteratedFDeriv
    (k := k) (WithTop.coe_le_coe.mpr le_top)
  exact (hc.tendsto.comp tendsto_snd).congr_uniformity
    ((H.opened.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hl) x hx)

lemma values {x : Plane} (hx : x ∈ G) :
    Tendsto (fun p : ℕ × Plane => u p.1 p.2) (joint x) (𝓝 (v x)) := by
  apply H.emb.isInducing.tendsto_nhds_iff.mpr
  have hd := ((continuousMultilinearCurryFin0 ℝ Plane (Ambient n)).continuous.tendsto _).comp
    (H.jet 0 hx)
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using hd

lemma value_at {x : Plane} (hx : x ∈ G) :
    Tendsto (fun j => u j x) atTop (𝓝 (v x)) :=
  (H.values hx).comp (tendsto_id.prodMk (tendsto_const_nhds))

omit H in
lemma deriv_from_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : ℕ → Plane → F} {g : Plane → F} {x : Plane}
    (ht : Tendsto (fun p : ℕ × Plane => iteratedFDeriv ℝ (k+1) (f p.1) p.2)
      (joint x) (𝓝 (iteratedFDeriv ℝ (k+1) g x))) :
    Tendsto (fun p : ℕ × Plane => iteratedFDeriv ℝ k (fderiv ℝ (f p.1)) p.2)
      (joint x) (𝓝 (iteratedFDeriv ℝ k (fderiv ℝ g) x)) := by
  have h := ((continuousMultilinearCurryRightEquiv' ℝ k Plane F).continuous.tendsto _).comp ht
  simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h

omit H in
lemma from_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → Plane → F} {g : Plane → F} {x : Plane}
    (ht : Tendsto (fun p : ℕ × Plane => iteratedFDeriv ℝ 0 (f p.1) p.2)
      (joint x) (𝓝 (iteratedFDeriv ℝ 0 g x))) :
    Tendsto (fun p : ℕ × Plane => f p.1 p.2) (joint x) (𝓝 (g x)) := by
  have h := ((continuousMultilinearCurryFin0 ℝ Plane F).continuous.tendsto _).comp ht
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h

lemma first {x : Plane} (hx : x ∈ G) :
    Tendsto (fun p : ℕ × Plane => fderiv ℝ (e ∘ u p.1) p.2)
      (joint x) (𝓝 (fderiv ℝ (e ∘ v) x)) :=
  from_zero (f := fun j => fderiv ℝ (e ∘ u j)) (g := fderiv ℝ (e ∘ v))
    (deriv_from_jet (f := fun j => e ∘ u j) (g := e ∘ v) (k := 0) (H.jet 1 hx))

lemma second {x : Plane} (hx : x ∈ G) :
    Tendsto (fun p : ℕ × Plane => fderiv ℝ (fderiv ℝ (e ∘ u p.1)) p.2)
      (joint x) (𝓝 (fderiv ℝ (fderiv ℝ (e ∘ v)) x)) :=
  from_zero (f := fun j => fderiv ℝ (fderiv ℝ (e ∘ u j))) (g := fderiv ℝ (fderiv ℝ (e ∘ v)))
    (deriv_from_jet (f := fun j => fderiv ℝ (e ∘ u j)) (g := fderiv ℝ (e ∘ v)) (k := 0)
      (deriv_from_jet (f := fun j => e ∘ u j) (g := e ∘ v) (k := 1) (H.jet 2 hx)))

end LocalLimit

/-- A smooth family of vectors dual to the differentials of the ambient
components, with redundancy allowed. -/
structure Resolution {N : Manifold} {n : ℕ} (e : N → Ambient n) where
  smooth : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e
  frame : Fin n → TangentField N
  regular : ∀ i, VectorFieldOn N univ (frame i)
  expand : ∀ y (z : Tangent N y),
    ∑ i, (mvfderiv N.model e y z i) • frame i y = z

namespace Resolution
variable (E : Resolution e)

lemma expand_deriv {w : Plane → N} {x : Plane}
    (hw : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ w x) (z : Plane) :
    ∑ i, fderiv ℝ (e ∘ w) x z i • E.frame i (w x) = mfderiv 𝓘(ℝ, Plane) N.model w x z := by
  have h := mfderiv_comp_apply x ((E.smooth _).mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp)) z
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (e ∘ w) x z = mvfderiv N.model e (w x) (mfderiv 𝓘(ℝ, Plane) N.model w x z) at h
  rw [h]
  exact E.expand _ _

def scalarD (b : N → ℝ) (w : Plane → N) (x : Plane) : Plane →L[ℝ] ℝ :=
  ∑ i, d b (w x) (E.frame i (w x)) •
    (EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ).comp (fderiv ℝ (e ∘ w) x)

lemma scalar_deriv {w : Plane → N} {x : Plane}
    (hw : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ w x)
    {b : N → ℝ} (hb : ContMDiffAt N.model 𝓘(ℝ, ℝ) ∞ b (w x)) :
    HasFDerivAt (b ∘ w) (E.scalarD b w x) x := by
  have he : fderiv ℝ (b ∘ w) x = E.scalarD b w x := by
    ext z
    have h := mfderiv_comp_apply x (hb.mdifferentiableAt (by simp))
      (hw.mdifferentiableAt (by simp)) z
    rw [mfderiv_eq_fderiv] at h
    refine h.trans ?_
    rw [← E.expand_deriv hw z]
    simp only [map_sum,map_smul,scalarD,sum_apply,
      smul_apply,ContinuousLinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (e ∘ w) x z i * d b (w x) (E.frame i (w x)) = d b (w x) (E.frame i (w x)) * fderiv ℝ (e ∘ w) x z i
    rw [mul_comm]
  rw [← he]
  exact ((hb.comp x hw).contDiffAt.differentiableAt (by simp)).hasFDerivAt

open Transport.Native

lemma scalar_limit (H : LocalLimit e G u v) {W : Set N} (ho : IsOpen W)
    {b : N → ℝ} (hb : ScalarOn N W b) {x : Plane} (hx : x ∈ G) (hy : v x ∈ W) :
    HasFDerivAt (b ∘ v) (E.scalarD b v x) x := by
  have hB (i) : ContinuousAt (fun y => d b y (E.frame i y)) (v x) :=
    (directional_smooth ho hb ((E.regular i).mono (subset_univ W))).continuousOn.continuousAt
      (ho.mem_nhds hy)
  have step (w : ℕ × Plane → Plane → N)
      (hw : Tendsto (fun p => w p p.2) (joint x) (𝓝 (v x)))
      (hd : Tendsto (fun p => fderiv ℝ (e ∘ w p) p.2) (joint x) (𝓝 (fderiv ℝ (e ∘ v) x))) :
      Tendsto (fun p => E.scalarD b (w p) p.2) (joint x) (𝓝 (E.scalarD b v x)) := by
    unfold scalarD
    apply tendsto_finsetSum
    intro i _
    let P := ContinuousLinearMap.compL ℝ Plane (Ambient n) ℝ (EuclideanSpace.proj i)
    exact ((hB i).tendsto.comp hw).smul ((P.continuous.tendsto _).comp hd)
  have h₁ := step (fun _ => v)
    ((H.cont.continuousAt (H.opened.mem_nhds hx)).tendsto.comp tendsto_snd)
    (((H.regular.continuousOn_fderiv_of_isOpen H.opened (by simp)).continuousAt
      (H.opened.mem_nhds hx)).tendsto.comp tendsto_snd)
  have h₂ := step (fun p => u p.1) (H.values hx) (H.first hx)
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (l := atTop) (f := fun j => b ∘ u j)
    (f' := fun j => E.scalarD b (u j)) (g' := E.scalarD b v)
  · exact tendstoUniformlyOnFilter_iff_tendsto.mpr
      ((h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _))
  · filter_upwards [H.smooth x hx,(H.values hx).eventually (ho.mem_nhds hy)] with p hp hp'
    exact E.scalar_deriv hp (hb.contMDiffAt (ho.mem_nhds hp'))
  · filter_upwards [H.opened.mem_nhds hx,
      (H.cont.continuousAt (H.opened.mem_nhds hx)).preimage_mem_nhds (ho.mem_nhds hy)] with y hy' hyw
    exact (hb.continuousOn.continuousAt (ho.mem_nhds hyw)).tendsto.comp (H.value_at hy')

include E in
lemma scalar_smooth (H : LocalLimit e G u v) {W : Set N} (ho : IsOpen W)
    {b : N → ℝ} (hb : ScalarOn N W b) : ContDiffOn ℝ ∞ (b ∘ v) (G ∩ v ⁻¹' W) := by
  have hi := H.cont.isOpen_inter_preimage H.opened ho
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing b with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hb.continuousOn.comp (H.cont.mono inter_subset_left) (fun _ hy => hy.2)
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hi]
    have hd (x) (hx : x ∈ G ∩ v ⁻¹' W) := E.scalar_limit H ho hb hx.1 hx.2
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply ContDiffOn.congr (f := E.scalarD b v) _ (fun x hx => (hd x hx).fderiv)
    unfold scalarD
    apply ContDiffOn.sum
    intro i _
    have hB := ih (directional_smooth ho hb ((E.regular i).mono (subset_univ W)))
    have hD := (H.regular.fderiv_of_isOpen H.opened (m := ∞) (by simp)).mono
      (inter_subset_left (s := G) (t := v ⁻¹' W))
    exact hB.smul (contDiffOn_const.clm_comp (hD.of_le (WithTop.coe_le_coe.mpr le_top)))

include E in
theorem intrinsic (H : LocalLimit e G u v) : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v G := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_target,contMDiffAt_iff_contDiffAt]
  have hc := H.cont.continuousAt (H.opened.mem_nhds hx)
  refine ⟨hc,?_⟩
  let φ := extChartAt N.model (v x)
  have ho : IsOpen φ.source := isOpen_extChartAt_source _
  have ha : v x ∈ φ.source := mem_extChartAt_source _
  apply ContDiffOn.contDiffAt _ (inter_mem (H.opened.mem_nhds hx)
    (hc.preimage_mem_nhds (ho.mem_nhds ha)))
  apply contDiffOn_pi.mpr
  intro j
  apply E.scalar_smooth H ho (b := fun y => φ y j)
  intro y hy
  exact (((ContinuousLinearMap.proj j : Model N →L[ℝ] ℝ).contMDiff _).comp y
    (contMDiffAt_extChartAt' (by simpa [φ] using hy))).contMDiffWithinAt

def energyForm (h : RiemannianMetric N) (y : N) (L : Plane →L[ℝ] Ambient n) : ℝ :=
  (∑ a : Fin 2, ∑ i, ∑ j, L (EuclideanSpace.single a 1) i *
      (L (EuclideanSpace.single a 1) j * h.g y (E.frame i y) (E.frame j y))) / 2

lemma energy_formula (h : RiemannianMetric N) {w : Plane → N} {x : Plane}
    (hw : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ w x) :
    density h w x = E.energyForm h (w x) (fderiv ℝ (e ∘ w) x) := by
  unfold density energyForm partialMap
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← E.expand_deriv hw]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.symm (w x) (E.frame j _) (E.frame i _)]

lemma energy_tendsto (h : RiemannianMetric N) {α : Type} {l : Filter α}
    {y : α → N} {z : N} {L : α → Plane →L[ℝ] Ambient n} {D : Plane →L[ℝ] Ambient n}
    (hy : Tendsto y l (𝓝 z)) (hL : Tendsto L l (𝓝 D)) :
    Tendsto (fun t => E.energyForm h (y t) (L t)) l (𝓝 (E.energyForm h z D)) := by
  have ht (a : Plane) (i : Fin n) : Tendsto (fun t => L t a i) l (𝓝 (D a i)) :=
    ((EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (Ambient n) a).continuous.tendsto _).comp hL)
  unfold energyForm
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro a _
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have hc := (h.smooth _ isOpen_univ _ _ (E.regular i) (E.regular j)).continuousOn
  exact (ht _ _).mul ((ht _ _).mul ((hc.continuousAt univ_mem).tendsto.comp hy))

include E in
lemma density_limit (h : RiemannianMetric N) (H : LocalLimit e G u v) :
    TendstoLocallyUniformlyOn (fun j => density h (u j)) (density h v) atTop G := by
  rw [H.opened.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have hz := (E.intrinsic H).contMDiffAt (H.opened.mem_nhds hx)
  have h₁ : Tendsto (fun p : ℕ × Plane => density h v p.2) (joint x) (𝓝 (density h v x)) := by
    rw [E.energy_formula h hz]
    apply (E.energy_tendsto h
      ((H.cont.continuousAt (H.opened.mem_nhds hx)).tendsto.comp tendsto_snd)
      (((H.regular.continuousOn_fderiv_of_isOpen H.opened (by simp)).continuousAt
        (H.opened.mem_nhds hx)).tendsto.comp tendsto_snd)).congr'
    filter_upwards [tendsto_snd.eventually (H.opened.mem_nhds hx)] with p hp
    exact (E.energy_formula h ((E.intrinsic H).contMDiffAt (H.opened.mem_nhds hp))).symm
  have h₂ : Tendsto (fun p : ℕ × Plane => density h (u p.1) p.2) (joint x) (𝓝 (density h v x)) := by
    rw [E.energy_formula h hz]
    apply (E.energy_tendsto h (H.values hx) (H.first hx)).congr'
    filter_upwards [H.smooth x hx] with p hp
    exact (E.energy_formula h hp).symm
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)

end Resolution
end Joint
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Manifold ContDiff InnerProductSpace
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk Geometry Extrinsic P201Specs P201Specs.Elliptic
section Inversion
open EuclideanGeometry
abbrev ax (i : Fin 2) : Plane := EuclideanSpace.single i 1
def invChart (x : Plane) := (‖x‖ ^ 2)⁻¹ • x
lemma inv_eq : invChart = inversion (0 : Plane) 1 := by
  ext x
  simp [invChart,inversion,inv_pow]
lemma inv_smooth {x : Plane} (hx : x ≠ 0) : ContDiffAt ℝ ∞ invChart x := by
  rw [inv_eq]
  exact contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx

lemma inv_deriv {x : Plane} (hx : x ≠ 0) (i j : Fin 2) :
    fderiv ℝ invChart x (ax i) j =
      (‖x‖^2)⁻¹ * (if j = i then 1 else 0) - 2 * x i * x j / (‖x‖^2)^2 := by
  have hd := hasFDerivAt_id (𝕜 := ℝ) x
  have ha := ((hasDerivAt_inv (by simpa using hx)).comp_hasFDerivAt x hd.norm_sq).smul hd
  change HasFDerivAt invChart _ x at ha
  rw [ha.fderiv]
  simp [ax,div_eq_mul_inv,EuclideanSpace.inner_single_right]
  ring

lemma inv_coords {x : Plane} (hx : x ≠ 0) :
    let L := fderiv ℝ invChart x
    L (ax 0) 0 = - L (ax 1) 1 ∧ L (ax 0) 1 = L (ax 1) 0 := by
  have h : ‖x‖ ^ 2 = (x 0)^2 + (x 1)^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  dsimp only
  simp only [inv_deriv hx]
  constructor
  · simp only [↓reduceIte]
    have hn := norm_ne_zero_iff.mpr hx
    field_simp
    nlinarith
  · simp; ring


lemma inv_det {x : Plane} (hx : x ≠ 0) :
    let L := fderiv ℝ invChart x
    |L.det| = (L (ax 0) 0)^2 + (L (ax 0) 1)^2 := by
  let L := fderiv ℝ invChart x
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have mat (i j : Fin 2) : LinearMap.toMatrix b b L.toLinearMap i j = L (ax j) i := by
    rw [LinearMap.toMatrix_apply]
    simp [b,ax]
  change |L.toLinearMap.det| = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, mat, mat, mat, mat]
  obtain ⟨hd,hs⟩ := inv_coords hx
  change L (ax 0) 0 = -L (ax 1) 1 at hd
  change L (ax 0) 1 = L (ax 1) 0 at hs
  change _ = (L (ax 0) 0)^2 + (L (ax 0) 1)^2
  rw [hd,hs,abs_of_nonpos (by nlinarith [sq_nonneg (L (ax 1) 1),sq_nonneg (L (ax 1) 0)])]
  ring

lemma inv_split {x : Plane} (hx : x ≠ 0) :
    let L := fderiv ℝ invChart x
    L (ax 0) = L (ax 0) 0 • ax 0 + L (ax 0) 1 • ax 1 ∧
    L (ax 1) = L (ax 0) 1 • ax 0 - L (ax 0) 0 • ax 1 := by
  obtain ⟨hd,hs⟩ := inv_coords hx
  dsimp only
  constructor <;> ext i <;> fin_cases i <;> simp [ax] at hd hs ⊢
  · exact hs.symm
  · linarith

lemma inv_lap {x : Plane} (hx : x ≠ 0) :
    let D := fderiv ℝ (fderiv ℝ invChart) x
    D (ax 0) (ax 0) + D (ax 1) (ax 1) = 0 := by
  let L := fderiv ℝ invChart
  let D := fderiv ℝ L x
  let P := fun i j => (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Plane (ax i))
  have hd (i j) : HasFDerivAt (fun y => L y (ax i) j) ((P i j).comp D) x :=
    (P i j).hasFDerivAt.comp x (((inv_smooth hx).fderiv_right
      (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he : (fun y => L y (ax 0) 0) =ᶠ[𝓝 x] -(fun y => L y (ax 1) 1) :=
    (eventually_ne_nhds hx).mono fun _ h => (inv_coords h).1
  have he' : (fun y => L y (ax 0) 1) =ᶠ[𝓝 x] fun y => L y (ax 1) 0 :=
    (eventually_ne_nhds hx).mono fun _ h => (inv_coords h).2
  have h₁ := he.fderiv_eq (𝕜 := ℝ)
  have h₂ := he'.fderiv_eq (𝕜 := ℝ)
  rw [(hd 0 0).fderiv,(hd 1 1).neg.fderiv] at h₁
  rw [(hd 0 1).fderiv,(hd 1 0).fderiv] at h₂
  have a (i) : D (ax i) (ax 0) 0 = -D (ax i) (ax 1) 1 :=
    DFunLike.congr_fun h₁ (ax i)
  have b (i) : D (ax i) (ax 0) 1 = D (ax i) (ax 1) 0 :=
    DFunLike.congr_fun h₂ (ax i)
  have hs : D (ax 0) (ax 1) = D (ax 1) (ax 0) :=
    ((inv_smooth hx).isSymmSndFDerivAt (by simp)).eq _ _
  change D (ax 0) (ax 0) + D (ax 1) (ax 1) = 0
  ext i
  fin_cases i
  · change D (ax 0) (ax 0) 0 + D (ax 1) (ax 1) 0 = 0
    rw [a 0,hs,b 1,neg_add_cancel]
  · change D (ax 0) (ax 0) 1 + D (ax 1) (ax 1) 1 = 0
    rw [b 0,hs,a 1,neg_add_cancel]

lemma ax_eq (i : Fin 2) : coordinate 2 i = ax i := by
  simp [coordinate,P102.U4.coordinateVector,ax]

lemma first_comp {f : Plane → ℝ} {x : Plane} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ ∞ f (invChart x)) (a : Fin 2) :
    firstPartial (f ∘ invChart) a x = fderiv ℝ f (invChart x) (fderiv ℝ invChart x (ax a)) := by
  rw [firstPartial, ax_eq, fderiv_comp _ (hf.differentiableAt (by simp))
    ((inv_smooth hx).differentiableAt (by simp))]
  rfl

lemma second_scalar {f : Plane → ℝ} {x : Plane} (hf : ContDiffAt ℝ ∞ f x)
    (a : Fin 2) :
    secondPartial f a a x = fderiv ℝ (fderiv ℝ f) x (ax a) (ax a) := by
  unfold secondPartial firstPartial
  rw [ax_eq,fderiv_clm_apply ((hf.fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)) (differentiableAt_const (ax a))]
  simp

lemma second_comp {f : Plane → ℝ} {x : Plane} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ ∞ f (invChart x)) (a : Fin 2) :
    let L := fderiv ℝ invChart x
    secondPartial (f ∘ invChart) a a x =
      fderiv ℝ f (invChart x) (fderiv ℝ (fderiv ℝ invChart) x (ax a) (ax a)) +
      fderiv ℝ (fderiv ℝ f) (invChart x) (L (ax a)) (L (ax a)) := by
  have hs := inv_smooth hx
  have hsu := hs.differentiableAt (by simp)
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have he : firstPartial (f ∘ invChart) a =ᶠ[𝓝 x]
      fun y => (fderiv ℝ f ∘ invChart) y (fderiv ℝ invChart y (ax a)) := by
    filter_upwards [eventually_ne_nhds hx, hs.continuousAt.eventually
      ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp))] with y hy hy'
    rw [firstPartial,ax_eq,fderiv_comp _ (hy'.differentiableAt (by simp))
      ((inv_smooth hy).differentiableAt (by simp))]
    rfl
  have hi := (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [secondPartial,firstPartial,he.fderiv_eq,ax_eq,
    fderiv_clm_apply (hd.comp x hsu) (hi.clm_apply (differentiableAt_const (ax a))),
    fderiv_comp _ hd hsu, fderiv_clm_apply hi (differentiableAt_const (ax a))]
  simp

lemma lap_comp {f : Plane → ℝ} {x : Plane} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ ∞ f (invChart x)) :
    (∑ a, secondPartial (f ∘ invChart) a a x) =
      |(fderiv ℝ invChart x).det| * ∑ a, secondPartial f a a (invChart x) := by
  simp only [Fin.sum_univ_two,second_comp hx hf,second_scalar hf]
  rw [add_add_add_comm, ← map_add, inv_lap hx,map_zero,zero_add,inv_det hx]
  obtain ⟨h₀,h₁⟩ := inv_split hx
  generalize fderiv ℝ invChart x = L at *
  let D := fderiv ℝ (fderiv ℝ f) (invChart x)
  have aux (a b : ℝ) :
      D (a • ax 0 + b • ax 1) (a • ax 0 + b • ax 1) +
      D (b • ax 0 - a • ax 1) (b • ax 0 - a • ax 1) =
      (a^2+b^2)*(D (ax 0) (ax 0) + D (ax 1) (ax 1)) := by
    simp only [map_add,map_sub,map_smul,add_apply,
      sub_apply,smul_apply,smul_eq_mul]
    ring
  exact (congrArg₂ (· + ·) (congrArg₂ (fun y z => D y z) h₀ h₀)
    (congrArg₂ (fun y z => D y z) h₁ h₁)).trans (aux _ _)

lemma pair_comp {f g : Plane → ℝ} {x : Plane} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ ∞ f (invChart x)) (hg : ContDiffAt ℝ ∞ g (invChart x)) :
    (∑ a, firstPartial (f ∘ invChart) a x * firstPartial (g ∘ invChart) a x) =
      |(fderiv ℝ invChart x).det| *
        ∑ a, firstPartial f a (invChart x) * firstPartial g a (invChart x) := by
  simp only [Fin.sum_univ_two,first_comp hx hf,first_comp hx hg]
  rw [inv_det hx]
  obtain ⟨h₀,h₁⟩ := inv_split hx
  generalize fderiv ℝ invChart x = L at *
  generalize ha : L (ax 0) 0 = a at *
  generalize hb : L (ax 0) 1 = b at *
  rw [h₀,h₁]
  simp only [firstPartial,ax_eq,map_add,map_sub,map_smul,smul_eq_mul]
  ring

variable {N : Manifold} (h : RiemannianMetric N)

lemma inv_density {u : Plane → N} {x : Plane} (hx : x ≠ 0)
    (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u (invChart x)) :
    density h (u ∘ invChart) x = |(fderiv ℝ invChart x).det| * density h u (invChart x) := by
  have he (a) : partialMap (u ∘ invChart) a x =
      mfderiv 𝓘(ℝ, Plane) N.model u (invChart x) (fderiv ℝ invChart x (ax a)) := by
    have h' := mfderiv_comp_apply x (hu.mdifferentiableAt (by simp))
      ((inv_smooth hx).contMDiffAt.mdifferentiableAt (by simp)) (ax a)
    rw [mfderiv_eq_fderiv] at h'
    exact h'
  unfold density
  simp only [Fin.sum_univ_two,he, Function.comp_apply]
  rw [inv_det hx]
  obtain ⟨h₀,h₁⟩ := inv_split hx
  generalize fderiv ℝ invChart x = L at *
  generalize ha : L (ax 0) 0 = a at *
  generalize hb : L (ax 0) 1 = b at *
  rw [h₀,h₁]
  let A : Plane →L[ℝ] Tangent N (u (invChart x)) := mfderiv 𝓘(ℝ, Plane) N.model u (invChart x)
  let B := h.g (u (invChart x))
  change (B (A (a • ax 0 + b • ax 1)) (A (a • ax 0 + b • ax 1)) +
    B (A (b • ax 0 - a • ax 1)) (A (b • ax 0 - a • ax 1))) / 2 =
    (a^2 + b^2) * ((B (A (ax 0)) (A (ax 0)) + B (A (ax 1)) (A (ax 1))) / 2)
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

lemma inv_mass {u : Plane → N} (hu : ContMDiff 𝓘(ℝ, Plane) N.model ∞ u)
    {U : Set Plane} (hm : MeasurableSet U) (hs : ∀ x ∈ U, x ≠ 0) :
    mass h (u ∘ invChart) U = mass h u (invChart '' U) := by
  have hi : Function.Injective invChart := by
    rw [inv_eq]
    exact (inversion_involutive 0 (one_ne_zero : (1 : ℝ) ≠ 0)).injective
  unfold mass
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (f' := fderiv ℝ invChart)
    (fun x hx => ((inv_smooth (hs x hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    hi.injOn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [inv_density h (hs x hx) (hu _),ENNReal.ofReal_mul (abs_nonneg _)]
end Inversion
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk Geometry Extrinsic P201Specs P201Specs.Elliptic
section Equations
variable {N : Manifold} {n : ℕ} {e : N → Ambient n}
  {G : Set Plane} {u : ℕ → Plane → N} {v : Plane → N}

def component (e : N → Ambient n) (w : Plane → N) (i : Fin n) (x : Plane) := e (w x) i

lemma component_one {f : Plane → Ambient n} {x : Plane} (hf : ContDiffAt ℝ ∞ f x)
    (i : Fin n) (a : Fin 2) :
    firstPartial (fun y => f y i) a x = fderiv ℝ f x (ax a) i := by
  let P : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (P ∘ f) x (coordinate 2 a) = _
  rw [ax_eq, fderiv_comp _ P.differentiable.differentiableAt
    (hf.differentiableAt (by simp)), P.fderiv]
  rfl

lemma component_two {f : Plane → Ambient n} {x : Plane} (hf : ContDiffAt ℝ ∞ f x)
    (i : Fin n) (a : Fin 2) :
    secondPartial (fun y => f y i) a a x = fderiv ℝ (fderiv ℝ f) x (ax a) (ax a) i := by
  let P : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  let A := ContinuousLinearMap.apply ℝ (Ambient n) (ax a)
  have he : firstPartial (fun y => f y i) a =ᶠ[𝓝 x] (P.comp A) ∘ fderiv ℝ f := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually
      (by simp)] with y hy
    change fderiv ℝ (P ∘ f) y (coordinate 2 a) = _
    rw [ax_eq,fderiv_comp _ P.differentiable.differentiableAt
      (hy.differentiableAt (by simp)),P.fderiv]
    rfl
  rw [secondPartial,firstPartial,he.fderiv_eq,ax_eq,
    fderiv_comp _ (P.comp A).differentiable.differentiableAt
      ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)), (P.comp A).fderiv]
  rfl

def componentEquation (e : N → Ambient n) (Q : Fin n → Fin n → Fin n → N → ℝ)
    (v : Plane → N) (x : Plane) :=
  ∀ i, (∑ a, secondPartial (component e v i) a a x) =
    ∑ a, ∑ j, ∑ k, firstPartial (component e v j) a x *
      (firstPartial (component e v k) a x * Q i j k (v x))

lemma equation_limit (H : LocalLimit e G u v) (E : Resolution e)
    {Q : Fin n → Fin n → Fin n → N → ℝ} (hQ : ∀ i j k, Continuous (Q i j k))
    {x : Plane} (hx : x ∈ G)
    (ht : ∀ᶠ j in atTop, componentEquation e Q (u j) x) :
    componentEquation e Q v x := by
  have hd : Tendsto (fun j => (j,x)) atTop (joint x) := tendsto_id.prodMk tendsto_const_nhds
  have hs := hd.eventually (H.smooth x hx)
  have hv := H.regular.contDiffAt (H.opened.mem_nhds hx)
  have ha (i : Fin n) (a) :
      Tendsto (fun j => firstPartial (component e (u j) i) a x) atTop
        (𝓝 (firstPartial (component e v i) a x)) := by
    let P : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
    let A := ContinuousLinearMap.apply ℝ (Ambient n) (ax a)
    have hh : firstPartial (component e v i) a x = P (A (fderiv ℝ (e ∘ v) x)) :=
      component_one hv i a
    rw [hh]
    apply (((P.comp A).continuous.tendsto _).comp ((H.first hx).comp hd)).congr'
    filter_upwards [hs] with j hj
    exact (component_one (((E.smooth _).comp x hj).contDiffAt) i a).symm
  have hb (i : Fin n) (a) :
      Tendsto (fun j => secondPartial (component e (u j) i) a a x) atTop
        (𝓝 (secondPartial (component e v i) a a x)) := by
    let P : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
    let A := ContinuousLinearMap.apply ℝ (Ambient n) (ax a)
    let B := ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Ambient n) (ax a)
    have hh : secondPartial (component e v i) a a x =
        P (A (B (fderiv ℝ (fderiv ℝ (e ∘ v)) x))) := component_two hv i a
    rw [hh]
    apply ((((P.comp A).comp B).continuous.tendsto _).comp ((H.second hx).comp hd)).congr'
    filter_upwards [hs] with j hj
    exact (component_two (((E.smooth _).comp x hj).contDiffAt) i a).symm
  intro i
  apply tendsto_nhds_unique ((tendsto_finsetSum Finset.univ (fun a _ => hb i a)).congr'
    (ht.mono (fun j hj => hj i)))
  apply tendsto_finsetSum
  intro a _
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro k _
  exact (ha j a).mul ((ha k a).mul (((hQ i j k).tendsto _).comp (H.value_at hx)))

lemma equation_inv (E : Resolution e) {Q : Fin n → Fin n → Fin n → N → ℝ}
    {x : Plane} (hx : x ≠ 0) (hs : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ v (invChart x))
    (he : componentEquation e Q v (invChart x)) :
    componentEquation e Q (v ∘ invChart) x := by
  have hc (i : Fin n) : ContDiffAt ℝ ∞ (component e v i) (invChart x) :=
    (EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ).contDiff.contDiffAt.comp _
      (((E.smooth _).comp _ hs).contDiffAt)
  have shift (j k : Fin n) (b : ℝ) :
      (∑ a, firstPartial (component e (v ∘ invChart) j) a x *
        (firstPartial (component e (v ∘ invChart) k) a x * b)) =
      |(fderiv ℝ invChart x).det| * ∑ a, firstPartial (component e v j) a (invChart x) *
        (firstPartial (component e v k) a (invChart x) * b) := by
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [← mul_assoc]
    exact congrArg (· * b) (pair_comp hx (hc j) (hc k))
  intro i
  refine (lap_comp hx (hc i)).trans ?_
  rw [he i, Finset.sum_comm, Finset.sum_comm (f := fun a j =>
    ∑ k, firstPartial (component e (v ∘ invChart) j) a x *
      (firstPartial (component e (v ∘ invChart) k) a x * Q i j k ((v ∘ invChart) x)))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => (shift j k _).symm
end Equations
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk Geometry Extrinsic
section PlaneLimit
variable {N : Manifold} {n : ℕ} (h : RiemannianMetric N)

def resolution (e : Imm N n) : Resolution e.val where
  smooth := e.smooth
  frame := e.frame
  regular := e.smoothFrame
  expand y z := by simpa only [e.form_eq] using e.resolve y z

def EquationIff (h : RiemannianMetric N) (e : Imm N n) : Prop :=
  ∀ (w : Plane → N) (s : Set Plane), IsOpen s →
    ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ w s → ∀ x ∈ s,
    tension h w x = 0 ↔ componentEquation e.val (e.Q h) w x

lemma harmonic_limit {e : Imm N n} (he : EquationIff h e)
    {G : Set Plane} {u : ℕ → Plane → N} {v : Plane → N} (H : LocalLimit e.val G u v)
    {D : ℕ → Set Plane} (ho : ∀ j, IsOpen (D j))
    (hex : ∀ K, IsCompact K → ∀ᶠ j in atTop, K ⊆ D j)
    (hu : ∀ j, FlatHarmonic h (u j) (D j)) : FlatHarmonic h v G := by
  have hs := (resolution e).intrinsic H
  refine ⟨hs,fun x hx => (he v G H.opened hs x hx).mpr ?_⟩
  apply equation_limit H (resolution e) (fun i j k => (e.smoothQ h i j k).continuous) hx
  filter_upwards [hex {x} isCompact_singleton] with j hj
  exact (he (u j) (D j) (ho j) (hu j).1 x (hj rfl)).mp ((hu j).2 x (hj rfl))

lemma inv_harmonic {e : Imm N n} (he : EquationIff h e)
    {v : Plane → N} (hv : FlatHarmonic h v univ) :
    FlatHarmonic h (v ∘ invChart) {0}ᶜ := by
  have ho : IsOpen ({0}ᶜ : Set Plane) := isClosed_singleton.isOpen_compl
  have hs := contMDiffOn_univ.mp hv.1
  have hc : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ (v ∘ invChart) {0}ᶜ :=
    fun x hx => ((hs _).comp x (inv_smooth hx).contMDiffAt).contMDiffWithinAt
  refine ⟨hc, fun x hx => (he _ _ ho hc x hx).mpr ?_⟩
  exact equation_inv (resolution e) hx (hs _) ((he v _ isOpen_univ hv.1 _ (mem_univ _)).mp
    (hv.2 _ (mem_univ _)))

lemma finite_energy_integrable {u : Plane → N} {G : Set Plane} (ho : IsOpen G)
    (hu : FlatHarmonic h u G) (hm : mass h u G ≠ ⊤) :
    IntegrableOn (density h u) G := by
  refine ⟨(densitySmooth h ho hu.1).continuousOn.aestronglyMeasurable ho.measurableSet, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (density_nonneg h u))).mpr
    (lt_top_iff_ne_top.mpr hm)

lemma sphere_of_entire [CompactSpace N] (rem : removal) {e : Imm N n}
    (he : EquationIff h e) {v : Plane → N} (hv : FlatHarmonic h v univ)
    (hm : mass h v univ ≠ ⊤) : Sphere h v := by
  have ht := inv_harmonic h he hv
  have ho : IsOpen ({0}ᶜ : Set Plane) := isClosed_singleton.isOpen_compl
  have hi := finite_energy_integrable h ho ht (by
    rw [inv_mass h (contMDiffOn_univ.mp hv.1) ho.measurableSet (fun _ hx => hx)]
    exact ne_top_of_le_ne_top hm (mass_mono h v (subset_univ _)))
  obtain ⟨w,hw,hs,_⟩ := patch_finite h rem (finite_singleton _) ht hi
  exact ⟨hv,w,hs,fun x hx => hw hx⟩

theorem plane_conclusion [CompactSpace N] (rem : removal)
    (he : ∀ {m} (e : Imm N m), EquationIff h e) :
    ∃ ε : ℝ, GradientThreshold h ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → PlaneCase h δ := by
  obtain ⟨ε,hε,hs⟩ := plane_smooth_extraction h
  refine ⟨ε,hε,?_⟩
  intro δ hd hde u c r B hf hex hu
  obtain ⟨φ,μ,v,hφ,hm,hw,hfin,⟨m,e,hes,hec,hei,hv,hjets⟩,_⟩ :=
    hs δ hd hde u c r B hf hex hu
  let E : Imm N m := ⟨e,hes,hei⟩
  let S := {x | ENNReal.ofReal δ ≤ μ {x}}
  let D := fun j => ball (c (φ j)) (r (φ j))
  have ho : IsOpen Sᶜ := hfin.isClosed.isOpen_compl
  have hD (K : Set Plane) (hK : IsCompact K) : ∀ᶠ j in atTop, K ⊆ D j :=
    hφ.tendsto_atTop.eventually (hex K hK)
  have H : LocalLimit E.val Sᶜ (u ∘ φ) v := by
    refine ⟨ho,hec,hv,hjets,?_⟩
    intro x _
    have hh : ∀ᶠ p in joint x, p.2 ∈ D p.1 := by
      filter_upwards [tendsto_fst.eventually (hD _ (isCompact_closedBall x 1)),
        tendsto_snd.eventually (closedBall_mem_nhds x one_pos)] with p hp hx
      exact hp hx
    exact hh.mono fun p hp =>
      ((hu _).1.1 _ hp).contMDiffAt (isOpen_ball.mem_nhds hp)
  have hv' := harmonic_limit h (he E) H (fun _ => isOpen_ball) hD (fun j => (hu (φ j)).1)
  have : IsFiniteMeasure μ := ⟨hm.trans_lt (lt_top_iff_ne_top.mpr hf)⟩
  have hdens := (resolution E).density_limit h H
  have hid : ∀ U, MeasurableSet U → U ⊆ Sᶜ → μ U = mass h v U :=
    energy_identification h (u := u ∘ φ) ho D hD hw
      (fun j => (densitySmooth h isOpen_ball (hu (φ j)).1.1).continuousOn)
      (densitySmooth h ho hv'.1).continuousOn
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hdens)
  have hb : mass h v Sᶜ ≤ B := by
    rw [← hid _ ho.measurableSet Subset.rfl]
    exact (measure_mono (subset_univ _)).trans hm
  obtain ⟨w,hwv,hw',hwm⟩ := patch_finite h rem hfin hv'
    (finite_energy_integrable h ho hv' (ne_top_of_le_ne_top hf hb))
  have hwb := hwm.le.trans hb
  refine ⟨φ,w,S,hφ,sphere_of_entire h rem (he E) hw' (ne_top_of_le_ne_top hf hwb),
    hwb,smoothLimit_eq ho hwv ⟨m,e,hes,hec,hei,hjets⟩,hfin,μ,hm,rfl,hw,?_⟩
  intro U hU hdis
  have hi : U ⊆ Sᶜ := disjoint_left.mp hdis
  exact (hid U hU hi).trans (mass_eq h ho hwv hU hi).symm
end PlaneLimit
end IndexGeometry.GEO12.BubbleBase
end

section
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk

theorem plane_compactness {N : Manifold} [CompactSpace N] (h : RiemannianMetric N) :
    ∃ ε : ℝ, GradientThreshold h ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → PlaneCase h δ := by
  apply plane_conclusion h harmonicRemoval
  intro m e w s ho hw x hx
  exact e.harmonicIff h ho hw hx

end IndexGeometry.GEO12.BubbleBase
end

section
open Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk Geometry Extrinsic
section Change
variable {E F L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]

lemma comp_bound {x : E} {g : F → L} {f : E → F} {k : ℕ}
    (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x)
    {C D : ℝ} (hC : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ k.factorial * C * D ^ k := by
  obtain ⟨t,ht,ot,hxt⟩ := _root_.mem_nhds_iff.mp (hg.eventually (by simp))
  obtain ⟨s,hs,os,hxs⟩ := _root_.mem_nhds_iff.mp
    ((hf.eventually (by simp)).and (hf.continuousAt.eventually (ot.mem_nhds hxt)))
  have a : ContDiffOn ℝ k g t := fun _ hy => (show ContDiffAt ℝ k g _ from ht hy).contDiffWithinAt
  have b : ContDiffOn ℝ k f s := fun _ hy => (hs hy).1.contDiffWithinAt
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv os.uniqueDiffOn (hg.comp x hf) hxs]
  apply norm_iteratedFDerivWithin_comp_le a b le_rfl ot.uniqueDiffOn os.uniqueDiffOn
    (fun _ hy => (hs hy).2) hxs
  · intro i hi
    rw [iteratedFDerivWithin_eq_iteratedFDeriv ot.uniqueDiffOn (hg.of_le (by exact_mod_cast hi)) hxt]
    exact hC i hi
  · intro i hi hi'
    rw [iteratedFDerivWithin_eq_iteratedFDeriv os.uniqueDiffOn (hf.of_le (by exact_mod_cast hi')) hxs]
    exact hD i hi hi'

lemma change_jets {α : Type} {l : Filter α} {x : E} {y : α → E}
    {g : α → F → L} {v : F → L} {f : E → F} (k : ℕ)
    (hy : Tendsto y l (𝓝 x)) (hf : ContDiffAt ℝ k f x) (hv : ContDiffAt ℝ k v (f x))
    (hg : ∀ᶠ a in l, ContDiffAt ℝ k (g a) (f (y a)))
    (ht : ∀ i : ℕ, i ≤ k → Tendsto (fun a => iteratedFDeriv ℝ i (g a) (f (y a))) l
      (𝓝 (iteratedFDeriv ℝ i v (f x)))) :
    Tendsto (fun a => dist (iteratedFDeriv ℝ k (v ∘ f) (y a))
      (iteratedFDeriv ℝ k (g a ∘ f) (y a))) l (𝓝 0) := by
  let C (i : ℕ) (a : α) := dist (iteratedFDeriv ℝ i v (f (y a)))
    (iteratedFDeriv ℝ i (g a) (f (y a)))
  let D (i : ℕ) (z : E) := ‖iteratedFDeriv ℝ i f z‖
  let I := Finset.range (k+1)
  have bound (i : ℕ) (hi : i ∈ I) : (i : ℕ∞ω) ≤ k := by
    have := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact_mod_cast this
  have hfy := hf.continuousAt.tendsto.comp hy
  have hC : Tendsto (fun a => ∑ i ∈ I, C i a) l (𝓝 0) := by
    have h : ∀ i ∈ I, Tendsto (C i) l (𝓝 0) := by
      intro i hi
      have t := ((hv.continuousAt_iteratedFDeriv (bound i hi)).tendsto.comp hfy).dist
        (ht i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      simpa only [C,Function.comp_def,dist_self] using t
    simpa using tendsto_finsetSum I h
  have hD : Tendsto (fun a => 1 + ∑ i ∈ I, D i (y a)) l (𝓝 (1 + ∑ i ∈ I, D i x)) :=
    tendsto_const_nhds.add (tendsto_finsetSum I fun i hi =>
      ((hf.continuousAt_iteratedFDeriv (bound i hi)).tendsto.comp hy).norm)
  have h := (hC.const_mul (k.factorial : ℝ)).mul (hD.pow k)
  rw [mul_zero,zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun a => dist_nonneg) ?_ h
  filter_upwards [hg,hy.eventually (hf.eventually (by simp)),
    hfy.eventually (hv.eventually (by simp))] with a ha hb hc
  change ContDiffAt ℝ k v (f (y a)) at hc
  rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (hc.comp _ hb) (ha.comp _ hb)]
  apply comp_bound (g := v - g a) (hc.sub ha) hb
  · intro i hi
    rw [iteratedFDeriv_sub_apply (i := i) (hc.of_le (by exact_mod_cast hi)) (ha.of_le (by exact_mod_cast hi)),
      ← dist_eq_norm]
    exact Finset.single_le_sum (f := fun i => C i a) (fun _ _ => dist_nonneg)
      (show i ∈ I from Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · intro i hi hi'
    have hn : 0 ≤ ∑ j ∈ I, D j (y a) := Finset.sum_nonneg fun _ _ => norm_nonneg _
    apply le_trans _ (le_self_pow₀ (le_add_of_nonneg_right hn : (1 : ℝ) ≤ _) (by omega))
    exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f := fun j => D j (y a))
      (fun _ _ => norm_nonneg _) (show i ∈ I from Finset.mem_range.mpr (Nat.lt_succ_of_le hi')))

lemma LocalLimit.precompose {N : Manifold} {n : ℕ} {e : N → Ambient n}
    {G : Set Plane} {u : ℕ → Plane → N} {v : Plane → N} (H : LocalLimit e G u v)
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    {U : Set E} (ho : IsOpen U) {f : E → Plane} (hf : ContDiffOn ℝ ∞ f U)
    (hm : MapsTo f U G) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ k (e ∘ u j ∘ f))
      (iteratedFDeriv ℝ k (e ∘ v ∘ f)) atTop U := by
  apply ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hs := hf.contDiffAt (ho.mem_nhds hx)
  have h : Tendsto (fun p : ℕ × E => (p.1, f p.2)) (atTop ×ˢ 𝓝 x) (joint (f x)) :=
    tendsto_fst.prodMk (hs.continuousAt.tendsto.comp tendsto_snd)
  have hk : (k : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  apply change_jets (y := Prod.snd) (g := fun p : ℕ × E => e ∘ u p.1)
    (v := e ∘ v) k tendsto_snd (hs.of_le hk)
    ((H.regular.contDiffAt (H.opened.mem_nhds (hm hx))).of_le hk)
  · filter_upwards [h.eventually (H.smooth _ (hm hx))] with p hp
    exact (contMDiffAt_iff_contDiffAt.mp ((he _).comp _ hp)).of_le hk
  · exact fun i _ => (H.jet i (hm hx)).comp h
end Change
end IndexGeometry.GEO12.BubbleBase
end
open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk Geometry Extrinsic

lemma LocalLimit.flat {N : Manifold} {n : ℕ} {e : Imm N n}
    {G : Set Plane} {u : ℕ → Plane → N} {v : Plane → N}
    (h : RiemannianMetric N) (H : LocalLimit e.val G u v)
    (hu : ∀ᶠ j in atTop, FlatHarmonic h (u j) G) : FlatHarmonic h v G := by
  have hs := (resolution e).intrinsic H
  refine ⟨hs,fun x hx => (e.harmonicIff h H.opened hs hx).mpr ?_⟩
  apply equation_limit H (resolution e) (fun i j k => (e.smoothQ h i j k).continuous) hx
  filter_upwards [hu] with j hj
  exact (e.harmonicIff h H.opened hj.1 hx).mp (hj.2 x hx)

/-- One subsequence and one limit on the underlying set, even for overlapping charts. -/
theorem chart_subsequence {N : Manifold} [CompactSpace N] (h : RiemannianMetric N) :
    ∃ ε : ℝ, GradientThreshold h ε ∧
    ∀ (M ι : Type) [Countable ι] (u : ℕ → M → N) (F : ι → Plane → M) (r : ι → ℝ),
      (∀ i, ∀ᶠ j in atTop, Small h (u j ∘ F i) 0 (r i) ε) →
      ∃ (φ : ℕ → ℕ) (v : M → N) (n : ℕ) (e : Imm N n), StrictMono φ ∧
        IsClosedEmbedding e.val ∧ ∀ i,
        LocalLimit e.val (ball 0 (r i / 2)) (fun j => u (φ j) ∘ F i) (v ∘ F i) ∧
        FlatHarmonic h (v ∘ F i) (ball 0 (r i / 2)) := by
  classical
  obtain ⟨ε,hε,hsc⟩ := scaled_compactness h
  refine ⟨ε,hε,?_⟩
  intro M ι _ u F r hu
  obtain ⟨n,e,he,hc,hi⟩ := Support.existsEuclideanEmbedding N
  obtain ⟨φ,hφ,hjet⟩ := hsc n e he hc hi ι (fun i j => u j ∘ F i) (fun _ => 0) r hu
  let E : Imm N n := ⟨e,he,hi⟩
  let U (i : ι) := ball (0 : Plane) (r i / 2)
  let w (i : ι) (j : ℕ) := u (φ j) ∘ F i
  have hr (i) : 0 < r i := (hu i).exists.choose_spec.1
  have ht (i : ι) (k : ℕ) : ∃ g, TendstoUniformlyOn
      (fun j => iteratedFDeriv ℝ k (e ∘ w i j)) g atTop (U i) := by
    obtain ⟨v,hv⟩ := hjet i k
    exact unscale (fun j => e ∘ w i j) 0 (hr i) hv
  have hs (i) : ∀ᶠ j in atTop, FlatHarmonic h (w i j) (U i) := by
    filter_upwards [hφ.tendsto_atTop.eventually (hu i)] with j hj
    have hsub : U i ⊆ ball (0 : Plane) (r i) := ball_subset_ball (half_le_self (hr i).le)
    exact ⟨hj.2.1.mono hsub,fun x hx => hj.2.2.1 x (hsub hx)⟩
  have hd (i) : ∀ᶠ j in atTop, ∀ x ∈ U i, ContDiffAt ℝ ∞ (e ∘ w i j) x := by
    filter_upwards [hs i] with j hj
    intro x hx
    exact ((he _).comp x ((hj.1 _ hx).contMDiffAt (isOpen_ball.mem_nhds hx))).contDiffAt
  have ex (x : M) : ∃ y : N, ∀ i z, z ∈ U i → F i z = x →
      Tendsto (fun j => u (φ j) x) atTop (𝓝 y) := by
    by_cases hx : ∃ i z, z ∈ U i ∧ F i z = x
    · obtain ⟨i,z,hz,rfl⟩ := hx
      obtain ⟨v,_,hv,_⟩ := embedded_limit hc isOpen_ball (hd i) (ht i)
      exact ⟨v z,fun _ _ _ _ => hv z hz⟩
    exact ⟨u 0 x,fun i z hz heq => (hx ⟨i,z,hz,heq⟩).elim⟩
  choose v hv using ex
  refine ⟨φ,v,n,E,hφ,hc,fun i => ?_⟩
  obtain ⟨ha,hb⟩ := jet_limit (v := e ∘ v ∘ F i) (f := fun j => e ∘ w i j)
    isOpen_ball (hd i) (ht i) (fun z hz => (he.continuous.tendsto _).comp (hv _ i z hz rfl))
  have H : LocalLimit E.val (U i) (w i) (v ∘ F i) := by
    refine ⟨isOpen_ball,hc,ha,fun K hK _ k => (hb k).mono hK,?_⟩
    intro x hx
    filter_upwards [tendsto_fst.eventually (hs i),
      tendsto_snd.eventually (isOpen_ball.mem_nhds hx)] with p hp hp'
    exact (hp.1 _ hp').contMDiffAt (isOpen_ball.mem_nhds hp')
  exact ⟨H,H.flat (e := E) h (hs i)⟩

end IndexGeometry.GEO12.BubbleBase

section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal Matrix
namespace IndexGeometry.GEO12.BubbleBase
open Geometry
abbrev DiskSpace := EuclideanSpace ℝ (Fin 2)
abbrev diskEquiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
def volumeFactor {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] DiskSpace) : ℝ :=
  Real.sqrt (Matrix.of fun i j =>
    ∑ k, L (Pi.basisFun ℝ (Fin n) i) k * L (Pi.basisFun ℝ (Fin n) j) k).det

lemma volumeFactor_eq (L : (Fin 2 → ℝ) →L[ℝ] DiskSpace) :
    volumeFactor L = |(diskEquiv.toContinuousLinearMap.comp L).det| := by
  let A := LinearMap.toMatrix' (diskEquiv.toContinuousLinearMap.comp L).toLinearMap
  have h : (Matrix.of fun i j =>
      ∑ k, L (Pi.basisFun ℝ (Fin 2) i) k * L (Pi.basisFun ℝ (Fin 2) j) k) = Aᵀ * A := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, A,
      LinearMap.toMatrix'_apply, Pi.basisFun_apply]
    rfl
  unfold volumeFactor
  rw [h,Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  unfold A
  rw [LinearMap.det_toMatrix']

lemma chart_area {n : ℕ} (hn : n = 2) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s)
    {f : (Fin n → ℝ) → DiskSpace} (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hi : InjOn f s) (d : DiskSpace → ℝ) :
    (∫⁻ z in f '' s, ENNReal.ofReal (d z)) =
      ∫⁻ x in s, ENNReal.ofReal (volumeFactor (fderiv ℝ f x) * d (f x)) := by
  subst n
  let g := diskEquiv ∘ f
  have he : f '' s = diskEquiv.symm '' (g '' s) := by
    rw [image_image]; simp [g,Function.comp_def]
  have hp : MeasurePreserving diskEquiv.symm := PiLp.volume_preserving_toLp (Fin 2)
  rw [he, ← hp.setLIntegral_comp_emb diskEquiv.symm.toHomeomorph.measurableEmbedding]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (f' := fun x => diskEquiv.toContinuousLinearMap.comp (fderiv ℝ f x))
    (fun x hx => (diskEquiv.hasFDerivAt.comp x (hd x hx).hasFDerivAt).hasFDerivWithinAt)
    (diskEquiv.injective.injOn.comp hi (mapsTo_univ _ _))]
  apply lintegral_congr
  intro x
  simp [volumeFactor_eq,ENNReal.ofReal_mul (abs_nonneg _)]
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open Geometry
variable {M N : Manifold} {g : RiemannianMetric M}

structure ConformalChart (g : RiemannianMetric M) where
  e : OpenPartialHomeomorph M DiskSpace
  forward : ContMDiffOn M.model 𝓘(ℝ, DiskSpace) ∞ e e.source
  back : ContMDiffOn 𝓘(ℝ, DiskSpace) M.model ∞ e.symm e.target
  scale : M → ℝ
  positive : ∀ x ∈ e.source, 0 < scale x
  metric : ∀ x ∈ e.source, ∀ v w : Tangent M x,
    let L : Tangent M x →L[ℝ] DiskSpace := mfderiv M.model 𝓘(ℝ, DiskSpace) e x
    g.g x v w = scale x * ∑ i, L v i * L w i

lemma target_open (hc : Closed M) (a : M) : IsOpen (extChartAt M.model a).target := by
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
  let c := extChartAt M.model a
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hsrc := c.map_target hz
  unfold c at hsrc
  rw [extChartAt_source] at hsrc
  have ht := (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ a) hsrc).mp BoundarylessManifold.isInteriorPoint
  change c (c.symm z) ∈ interior c.target at ht
  rw [c.right_inv hz] at ht
  exact mem_interior_iff_mem_nhds.mp ht

lemma chartFrame_deriv (hc : Closed M) (a : M) {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) (i : Fin M.dim) :
    mfderiv 𝓘(ℝ, Model M) M.model (extChartAt M.model a).symm z (Pi.basisFun ℝ _ i) =
      chartFrame a ((extChartAt M.model a).symm z) i := by
  have hr : range M.model ∈ 𝓝 z :=
    mem_of_superset ((target_open hc a).mem_nhds hz) (by
      rw [extChartAt_target]; exact inter_subset_right)
  have he := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz
  rw [mfderivWithin_of_mem_nhds hr] at he
  unfold chartFrame Geometry.extend components
  rw [mfderiv_extChartAt_self]
  apply Eq.symm
  apply (isInvertible_mfderiv_extChartAt ((extChartAt M.model a).map_target hz)).inverse_apply_eq.mpr
  exact (DFunLike.congr_fun he (Pi.basisFun ℝ _ i)).symm

namespace ConformalChart
variable (C : ConformalChart g)
def J (a : M) := C.e ∘ (extChartAt M.model a).symm

lemma derivative (hc : Closed M) (a : M) {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target)
    (hx : (extChartAt M.model a).symm z ∈ C.e.source) :
    DifferentiableAt ℝ (C.J a) z ∧ ∀ i,
      fderiv ℝ (C.J a) z (Pi.basisFun ℝ _ i) =
      mfderiv M.model 𝓘(ℝ, DiskSpace) C.e ((extChartAt M.model a).symm z)
        (chartFrame a ((extChartAt M.model a).symm z) i) := by
  have he := (C.forward.contMDiffAt (C.e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf := ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt
    ((target_open hc a).mem_nhds hz)).mdifferentiableAt (by simp)
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp (he.comp z hf),fun i => ?_⟩
  have H := mfderiv_comp z he hf
  rw [mfderiv_eq_fderiv] at H
  have hh := DFunLike.congr_fun H (Pi.basisFun ℝ (Fin M.dim) i)
  rw [← chartFrame_deriv hc a hz]
  exact hh

lemma jacobian (hc : Closed M) (hn : M.dim = 2) (a : M) {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target)
    (hx : (extChartAt M.model a).symm z ∈ C.e.source) :
    let x := (extChartAt M.model a).symm z
    let b := chartFrame a x
    Real.sqrt (Matrix.of fun i j => g.g x (b i) (b j)).det =
      C.scale x * volumeFactor (fderiv ℝ (C.J a) z) := by
  intro x b
  let A := Matrix.of fun i j => ∑ k,
    fderiv ℝ (C.J a) z (Pi.basisFun ℝ _ i) k * fderiv ℝ (C.J a) z (Pi.basisFun ℝ _ j) k
  have hA : Matrix.of (fun i j => g.g x (b i) (b j)) = C.scale x • A := by
    ext i j
    simp only [A, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, (C.derivative hc a hz hx).2]
    exact C.metric x hx _ _
  rw [hA, Matrix.det_smul, (Fintype.card_fin M.dim).trans hn, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (C.positive x hx).le]
  rfl
end ConformalChart
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.BubbleBase
open Geometry MapEnergy
attribute [local instance] baseMeas
local instance sBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma chart_preimage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {s : Set X} {f : X → Y} {t : Set Y} (hs : MeasurableSet s) (hf : ContinuousOn f s)
    (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
  have h := (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
    (ht.preimage (continuousOn_iff_continuous_domRestrict.mp hf).measurable)
  convert h using 1
  ext x
  simp [and_comm]

namespace ConformalChart
variable {M N : Manifold} {g : RiemannianMetric M} (C : ConformalChart g)

lemma image_meas {s : Set M} (hs : MeasurableSet s) (hi : s ⊆ C.e.source) :
    MeasurableSet (C.e '' s) := by
  rw [C.e.image_eq_target_inter_inv_preimage hi]
  exact chart_preimage C.e.open_target.measurableSet C.e.continuousOn_symm hs

lemma integral (hc : Closed M) (hn : M.dim = 2) (h : RiemannianMetric N)
    (P : ChartPartition M) (u : M → N) {s : Set M} (hs : MeasurableSet s)
    (hi : s ⊆ C.e.source) (d : DiskSpace → ℝ)
    (hd : ∀ x ∈ s, d (C.e x) = C.scale x * energyDensity g h u x) :
    energyIntegral g h u P s = ∫⁻ z in C.e '' s, ENNReal.ofReal (d z) := by
  let T := fun i => P.piece i ∩ s
  have hm i : MeasurableSet (C.e '' T i) :=
    C.image_meas ((P.borel i).inter hs) (inter_subset_right.trans hi)
  have hp : Pairwise (Function.onFun Disjoint (fun i => C.e '' T i)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hyx := C.e.injOn (hi hy.2) (hi hx.2) he
    subst y
    exact disjoint_left.mp (P.disjoint hij) hx.1 hy.1
  have hcov : C.e '' s = ⋃ i, C.e '' T i := by
    rw [← image_iUnion]
    simp [T,← iUnion_inter,P.covers]
  rw [hcov, lintegral_iUnion hm hp]
  unfold energyIntegral integrateDensity
  apply tsum_congr
  intro i
  let a := P.center i
  let c := extChartAt M.model a
  have ht : T i ⊆ c.source := inter_subset_left.trans (P.subordinate i)
  have hz : MeasurableSet (c '' T i) := by
    rw [c.image_eq_target_inter_inv_preimage ht]
    exact chart_preimage (target_open hc a).measurableSet (continuousOn_extChartAt_symm _)
      ((P.borel i).inter hs)
  have hy {z} (h : z ∈ c '' T i) : z ∈ c.target ∧ c.symm z ∈ T i := by
    rwa [c.image_eq_target_inter_inv_preimage ht] at h
  have hj : C.J a '' (c '' T i) = C.e '' T i := by
    rw [image_image]
    exact EqOn.image_eq (fun x hx => congrArg C.e (c.left_inv (ht hx)))
  have hinj : InjOn (C.J a) (c '' T i) := by
    intro z hz w hw he
    exact c.symm.injOn (hy hz).1 (hy hw).1 (C.e.injOn (hi (hy hz).2.2) (hi (hy hw).2.2) he)
  rw [← hj, chart_area hn hz (fun z h => (C.derivative hc a (hy h).1
    (hi (hy h).2.2)).1) hinj d]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hz] with z hZ
  have hzx := hy hZ
  change ENNReal.ofReal (energyDensity g h u (c.symm z) * _) =
    ENNReal.ofReal (_ * d (C.e (c.symm z)))
  rw [hd _ hzx.2.2,C.jacobian hc hn a hzx.1 (hi hzx.2.2)]
  congr 1
  ring
end ConformalChart
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open Geometry DiskDirichlet
variable {M N : Manifold} {g : RiemannianMetric M}

lemma centered (hc : Closed M) (hn : M.dim = 2) (g : RiemannianMetric M) (p : M) :
    ∃ C : ConformalChart g, p ∈ C.e.source ∧ C.e p = 0 := by
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
  obtain ⟨e,hp,h0,he,hb,r,_,hr⟩ := Support.Isothermal.exists_coordinates M hn g none p
    BoundarylessManifold.isInteriorPoint
  let E := e.trans diskEquiv.symm.toHomeomorph.toOpenPartialHomeomorph
  have hf : ContMDiffOn M.model 𝓘(ℝ, DiskSpace) ∞ E E.source :=
    (contMDiff_iff_contDiff.mpr diskEquiv.symm.contDiff).comp_contMDiffOn
      (he.mono (fun _ hx => hx.1))
  have hi : ContMDiffOn 𝓘(ℝ, DiskSpace) M.model ∞ E.symm E.target :=
    hb.comp (contMDiff_iff_contDiff.mpr diskEquiv.contDiff).contMDiffOn (fun _ hx => hx.2)
  refine ⟨⟨E,hf,hi,r,fun x hx => (hr x hx.1).1,?_⟩,⟨hp,mem_univ _⟩,?_⟩
  · intro x hx v w
    have hd := (he.contMDiffAt (e.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
    have hh := mfderiv_comp x
      ((contMDiff_iff_contDiff.mpr (diskEquiv.symm.contDiff (n := ∞))).mdifferentiable (by simp) (e x)) hd
    rw [mfderiv_eq_fderiv, diskEquiv.symm.fderiv] at hh
    dsimp only
    rw [show mfderiv M.model 𝓘(ℝ, DiskSpace) E x = _ from hh]
    exact (hr x hx.1).2.1 v w
  · change diskEquiv.symm (e p) = 0
    rw [h0,map_zero]

namespace ConformalChart
variable (C : ConformalChart g)
def param : Param M where
  toPartialEquiv := C.e.toPartialEquiv
  open_source := C.e.open_source
  open_target := C.e.open_target
  contMDiffOn_toFun := C.forward
  contMDiffOn_invFun := C.back

abbrev X := axes C.param

lemma ax_smooth (i : Fin 2) : VectorFieldOn M C.e.source (C.X i) := axes_smooth C.param i

lemma axis_eq {x : M} (hx : x ∈ C.e.source) (i : Fin 2) :
    de C.param x (C.X i x) = EuclideanSpace.single i 1 := by
  have eq := (de_inv C.param hx).inverse_apply_eq.mp
    (show (de C.param x).inverse (P201Specs.coordinate 2 i) = C.X i x from rfl)
  simpa [P201Specs.coordinate,P102.U4.coordinateVector] using eq.symm

lemma metric_axes {x : M} (hx : x ∈ C.e.source) (i j : Fin 2) :
    g.g x (C.X i x) (C.X j x) = if i = j then C.scale x else 0 := by
  rw [C.metric x hx]
  change C.scale x * (∑ k, de C.param x (C.X i x) k * de C.param x (C.X j x) k) = _
  rw [C.axis_eq hx, C.axis_eq hx]
  fin_cases i <;> fin_cases j <;> simp

lemma orth_frame (hn : M.dim = 2) {x : M} (hx : x ∈ C.e.source) :
    ∃ b : Frame M x, orthonormal g x b ∧ ∀ i : Fin 2,
      b (finCongr hn.symm i) = (Real.sqrt (C.scale x))⁻¹ • C.X i x := by
  obtain ⟨b,hb⟩ := axis_basis C.param hx
  let a := (Units.mk0 (Real.sqrt (C.scale x)) (Real.sqrt_pos.mpr (C.positive x hx)).ne')⁻¹
  let B := (b.unitsSMul (fun _ => a)).reindex (finCongr hn.symm)
  have hB (i : Fin 2) : B (finCongr hn.symm i) = (Real.sqrt (C.scale x))⁻¹ • C.X i x := by
    unfold B
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply,Module.Basis.unitsSMul_apply,hb]
    rfl
  refine ⟨B,?_,hB⟩
  unfold orthonormal
  ext i j
  obtain ⟨i,rfl⟩ := (finCongr hn.symm).surjective i
  obtain ⟨j,rfl⟩ := (finCongr hn.symm).surjective j
  simp only [gram, Matrix.of_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq,hB,
    map_smul,LinearMap.smul_apply,smul_eq_mul,C.metric_axes hx]
  split
  · rw [← mul_assoc,←sq,inv_pow,Real.sq_sqrt (C.positive x hx).le,inv_mul_cancel₀ (C.positive x hx).ne']
  · simp
end ConformalChart
end IndexGeometry.GEO12.BubbleBase
end

section
open Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase.ConformalChart
open Geometry HarmonicDisk DiskDirichlet VectorField
variable {M N : Manifold} {g : RiemannianMetric M} (C : ConformalChart g)
  {z : DiskSpace} {u : M → N}

lemma back_axis (hz : z ∈ C.e.target) (i : Fin 2) :
    mfderiv 𝓘(ℝ, DiskSpace) M.model C.e.symm z (EuclideanSpace.single i 1) =
    C.X i (C.e.symm z) := by
  have hx := C.e.map_target hz
  have H : C.e ∘ C.e.symm =ᶠ[𝓝 z] id :=
    (C.e.open_target.eventually_mem hz).mono (fun _ hy => C.e.right_inv hy)
  have h := H.mfderiv_eq (I := 𝓘(ℝ, DiskSpace)) (I' := 𝓘(ℝ, DiskSpace))
  rw [mfderiv_comp z ((C.forward.contMDiffAt (C.e.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)) ((C.back.contMDiffAt (C.e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)),
    mfderiv_id] at h
  apply (de_inv C.param hx).injective
  rw [C.axis_eq hx]
  exact DFunLike.congr_fun h (EuclideanSpace.single i 1)

lemma pull_differential (hz : z ∈ C.e.target)
    (hu : MDifferentiableAt M.model N.model u (C.e.symm z)) (i : Fin 2) :
    partialMap (u ∘ C.e.symm) i z =
    MapEnergy.differential u (C.e.symm z) (C.X i (C.e.symm z)) := by
  unfold partialMap MapEnergy.differential
  rw [mfderiv_comp z hu ((C.back.contMDiffAt
    (C.e.open_target.mem_nhds hz)).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv M.model N.model u (C.e.symm z)) (C.back_axis hz i)

lemma commute {x : M} (hx : x ∈ C.e.source) (i j : Fin 2) :
    bracket (C.X i) (C.X j) x = 0 := by
  let V (l : Fin 2) : ∀ p : DiskSpace, TangentSpace 𝓘(ℝ, DiskSpace) p :=
    fun _ => P201Specs.coordinate 2 l
  have hv (l : Fin 2) : ContMDiffAt 𝓘(ℝ, DiskSpace)
      (𝓘(ℝ, DiskSpace).prod 𝓘(ℝ, DiskSpace)) ∞
      (fun y => (⟨y,V l y⟩ : TangentBundle 𝓘(ℝ, DiskSpace) DiskSpace)) (C.e x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  have H := mpullback_mlieBracket ((hv i).mdifferentiableAt (by simp))
    ((hv j).mdifferentiableAt (by simp)) (C.forward.contMDiffAt
      (C.e.open_source.mem_nhds hx)) (by simp)
  refine H.symm.trans ?_
  have hb : mlieBracket 𝓘(ℝ, DiskSpace) (V i) (V j) (C.e x) = 0 := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    change lieBracketWithin ℝ (fun _ : DiskSpace => P201Specs.coordinate 2 i)
      (fun _ : DiskSpace => P201Specs.coordinate 2 j) univ (C.e x) = 0
    simp [lieBracketWithin]
  unfold mpullback
  rw [hb,map_zero]
end IndexGeometry.GEO12.BubbleBase.ConformalChart
end

section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase.ConformalChart
open Geometry MapEnergy HarmonicDisk
attribute [local instance] baseMeas
variable {M N : Manifold} {g : RiemannianMetric M} (C : ConformalChart g)

lemma trace_scale (hn : M.dim = 2) {x : M} (hx : x ∈ C.e.source)
    (B : Tangent M x →ₗ[ℝ] Cotangent M x) (q : ℝ)
    (ht : ∀ b : Frame M x, orthonormal g x b → q = ∑ i, B (b i) (b i)) :
    ∑ i, B (C.X i x) (C.X i x) = C.scale x * q := by
  obtain ⟨b,hb,he⟩ := C.orth_frame hn hx
  rw [ht b hb,← Equiv.sum_comp (finCongr hn.symm),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [he,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc _ _ (B _ _), ← sq,inv_pow,Real.sq_sqrt (C.positive x hx).le,
    ← mul_assoc,mul_inv_cancel₀ (C.positive x hx).ne',one_mul]

lemma disk_density (hn : M.dim = 2) (h : RiemannianMetric N) {u : M → N}
    {z : DiskSpace} (hz : z ∈ C.e.target)
    (hu : MDifferentiableAt M.model N.model u (C.e.symm z))
    (hf : ∀ (x : M) (b : Frame M x), orthonormal g x b → 2 * energyDensity g h u x =
      ∑ i, h.g (u x) (differential u x (b i)) (differential u x (b i))) :
    density h (u ∘ C.e.symm) z =
      C.scale (C.e.symm z) * energyDensity g h u (C.e.symm z) := by
  let x := C.e.symm z
  let B := (h.g (u x)).compl₁₂ (differential u x).toLinearMap (differential u x).toLinearMap
  unfold density
  have hh := C.trace_scale hn (C.e.map_target hz) B _ (hf x)
  simp_rw [C.pull_differential hz hu]
  change (∑ i, B (C.X i x) (C.X i x)) / 2 = _
  rw [hh]
  unfold x
  ring

lemma energy_change_aux (hc : Closed M) (hn : M.dim = 2) (h : RiemannianMetric N)
    (P : ChartPartition M) (u : M → N) {s : Set M} (hs : MeasurableSet s)
    (hi : s ⊆ C.e.source) (hu : ∀ x ∈ s, MDifferentiableAt M.model N.model u x)
    (hf : ∀ (x : M) (b : Frame M x), orthonormal g x b → 2 * energyDensity g h u x =
      ∑ i, h.g (u x) (differential u x (b i)) (differential u x (b i))) :
    energyIntegral g h u P s = mass h (u ∘ C.e.symm) (C.e '' s) := by
  apply C.integral hc hn h P u hs hi (density h (u ∘ C.e.symm))
  intro x hx
  have hh := C.e.left_inv (hi hx)
  rw [C.disk_density hn h (C.e.map_source (hi hx)) (hh.symm ▸ hu x hx) hf, hh]
end IndexGeometry.GEO12.BubbleBase.ConformalChart
end

section
open Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase.ConformalChart
open Geometry DiskDirichlet TensorCalculus
variable {M N : Manifold} {g : RiemannianMetric M} (C : ConformalChart g)

lemma connection_zero (hc : Specs.IndexGeometry.GEO12.TensorCalculus.compatible)
    (ht : Specs.IndexGeometry.GEO12.TensorCalculus.torsionFree)
    {x : M} (hx : x ∈ C.e.source) :
    ∑ i, nabla g (C.X i) (C.X i) x = 0 := by
  let A := fun i j => nabla g (C.X i) (C.X j) x
  let b := fun i => C.X i x
  have symm (i j) : A i j = A j i := sub_eq_zero.mp
    ((ht M g _ C.e.open_source _ _ (C.ax_smooth i) (C.ax_smooth j) x hx).trans (C.commute hx i j))
  have diag (i j) :
      d C.scale x (b i) = 2 * g.g x (A i j) (b j) := by
    have he : C.scale =ᶠ[𝓝 x] (fun y => g.g y (C.X j y) (C.X j y)) :=
      (C.e.open_source.eventually_mem hx).mono fun y hy => by simp [C.metric_axes hy]
    unfold Geometry.d
    rw [he.mfderiv_eq]
    change d _ x (C.X i x) = _
    rw [hc M g _ C.e.open_source _ _ _ (C.ax_smooth i) (C.ax_smooth j) (C.ax_smooth j) x hx]
    change g.g x (A i j) (b j) + g.g x (b j) (A i j) = _
    rw [g.symm x (b j),two_mul]
  have off (i j) (hne : i ≠ j) :
      g.g x (A j j) (b i) + g.g x (A i j) (b j) = 0 := by
    have he : (fun y => g.g y (C.X j y) (C.X i y)) =ᶠ[𝓝 x] (fun _ => 0) :=
      (C.e.open_source.eventually_mem hx).mono fun y hy => by simp [C.metric_axes hy,hne.symm]
    have h := hc M g _ C.e.open_source _ _ _ (C.ax_smooth j) (C.ax_smooth j) (C.ax_smooth i) x hx
    unfold Geometry.d at h
    rw [he.mfderiv_eq,mfderiv_const] at h
    rw [symm i j, g.symm x (A j i)]
    exact h.symm
  let V := ∑ i, A i i
  have orth (i) : g.g x V (b i) = 0 := by
    simp only [V,Fin.sum_univ_two,map_add,LinearMap.add_apply]
    fin_cases i
    · linarith! only [diag 0 0,diag 0 1,off 0 1 (by decide)]
    · linarith! only [diag 1 0,diag 1 1,off 1 0 (by decide)]
  have hv : g.g x V V = 0 := by
    conv_lhs => rhs; rw [← expansion C.param hx V]
    simp only [map_sum,map_smul]
    apply Finset.sum_eq_zero
    intro i _
    rw [show g.g x V (axes C.param i x) = 0 from orth i,smul_zero]
  exact Classical.byContradiction fun hn => (g.positive x V hn).ne' hv
end IndexGeometry.GEO12.BubbleBase.ConformalChart
end

section
open Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase.ConformalChart
open Geometry TensorCalculus HarmonicDisk
open MapEnergy (differential pullbackDerivative mapHessian)
variable {M N : Manifold} {g : RiemannianMetric M} (C : ConformalChart g)
variable (h : RiemannianMetric N) {u : M → N}

lemma cartesian_sum (hu : Smooth M N u) {z : DiskSpace} (hz : z ∈ C.e.target)
    (hd : ∀ i, MDifferentiableAt M.model 𝓘(ℝ, Model N)
      (fun y => components (u (C.e.symm z)) (u y) (push u (C.X i) y)) (C.e.symm z)) :
    tension h (u ∘ C.e.symm) z =
      ∑ i, pullbackDerivative h u (push u (C.X i)) (C.e.symm z) (C.X i (C.e.symm z)) := by
  let x := C.e.symm z
  have hu' (y : M) := (hu y).mdifferentiableAt (by simp)
  have hh (i : Fin 2) (t : DiskSpace) (ht : t ∈ C.e.target) :
      partialMap (u ∘ C.e.symm) i t = push u (C.X i) (C.e.symm t) :=
    C.pull_differential ht (hu' _) i
  unfold tension
  apply Finset.sum_congr rfl
  intro i _
  let b (y : M) := components (u x) (u y) (push u (C.X i) y)
  have he : (fun t => components ((u ∘ C.e.symm) z) ((u ∘ C.e.symm) t)
      (partialMap (u ∘ C.e.symm) i t)) =ᶠ[𝓝 z] b ∘ C.e.symm := by
    filter_upwards [C.e.open_target.mem_nhds hz] with t ht
    rw [hh i t ht]
    rfl
  have hb : MDifferentiableAt M.model 𝓘(ℝ, Model N) b (C.e.symm z) := hd i
  have eq := mfderiv_comp z hb ((C.back.contMDiffAt
    (C.e.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  have hs : fderiv ℝ (b ∘ C.e.symm) z (EuclideanSpace.single i 1) =
      mfderiv M.model 𝓘(ℝ, Model N) b x (C.X i x) := by
    unfold x
    rw [← C.back_axis hz]
    exact DFunLike.congr_fun eq (EuclideanSpace.single i 1)
  rw [he.fderiv_eq, hs,hh i z hz]
  rfl
end IndexGeometry.GEO12.BubbleBase.ConformalChart
end

section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase.ConformalChart
open Geometry TensorCalculus HarmonicDisk Bochner.MapFormula
open MapEnergy (differential pullbackDerivative mapHessian energyIntegral)
attribute [local instance] baseMeas
variable {M N : Manifold} {g : RiemannianMetric M} (C : ConformalChart g)
variable (hn : M.dim = 2) (h : RiemannianMetric N) {u : M → N}
include hn

lemma energy_change (hc : Closed M) (P : ChartPartition M) {s : Set M}
    (hs : MeasurableSet s) (hi : s ⊆ C.e.source)
    (hu : ∀ x ∈ s, MDifferentiableAt M.model N.model u x) :
    energyIntegral g h u P s = mass h (u ∘ C.e.symm) (C.e '' s) :=
  C.energy_change_aux hc hn h P u hs hi hu (fun _ _ hb => energy_frame g h u hb)

lemma hessian_trace (hu : Smooth M N u) {x : M} (hx : x ∈ C.e.source) :
    ∑ i, mapHessian g h u x (C.X i x) (C.X i x) =
      C.scale x • MapEnergy.tension g h u x := by
  let V := ∑ i, mapHessian g h u x (C.X i x) (C.X i x)
  let W := C.scale x • MapEnergy.tension g h u x
  have eq (v : Tangent N (u x)) : h.g (u x) v V = h.g (u x) v W := by
    let B := (H g h hu x).compr₂ (h.g (u x) v)
    have ht (b : Frame M x) (hb : orthonormal g x b) :
        h.g (u x) v (MapEnergy.tension g h u x) = ∑ i, B (b i) (b i) := by
      rw [← trace_frame g hb B]
      change _ = traceMetric g x (fun a b => h.g (u x) v (mapHessian g h u x b a))
      rw [trace_swap g (fun a b => h.g (u x) v (mapHessian g h u x a b))]
      simp only [MapEnergy.tension,traceMetric,map_sum,map_smul,smul_eq_mul]
    unfold V W
    rw [map_sum,map_smul,smul_eq_mul]
    exact C.trace_scale hn hx B _ ht
  apply sub_eq_zero.mp
  by_contra he
  exact (h.positive (u x) (V-W) he).ne' (by rw [map_sub,eq,sub_self])

lemma tension_change (hu : Smooth M N u) {z : DiskSpace} (hz : z ∈ C.e.target) :
    tension h (u ∘ C.e.symm) z =
      C.scale (C.e.symm z) • MapEnergy.tension g h u (C.e.symm z) := by
  let x := C.e.symm z
  have hx := C.e.map_target hz
  have ha (i) := along_push hu C.e.open_source (C.ax_smooth i)
  have hd (i) : MDifferentiableAt M.model 𝓘(ℝ, Model N)
      (fun y => components (u x) (u y) (push u (C.X i) y)) x :=
    mdifferentiableAt_pi_space.mpr fun j => coeff_diff hu C.e.open_source hx (ha i) j
  rw [C.cartesian_sum h hu hz hd,← C.hessian_trace hn h hu hx]
  have H (i) : pullbackDerivative h u (push u (C.X i)) x (C.X i x) =
      mapHessian g h u x (C.X i x) (C.X i x) + differential u x (nabla g (C.X i) (C.X i) x) := by
    rw [derivative_eq h hu C.e.open_source hx (ha i),
      ← second_eq g h hu C.e.open_source hx (C.ax_smooth i) (C.ax_smooth i)]
    exact (sub_add_cancel _ _).symm
  change (∑ i, pullbackDerivative h u (push u (C.X i)) x (C.X i x)) = _
  simp_rw [H]
  rw [Finset.sum_add_distrib, ← map_sum, C.connection_zero compatible torsionFree hx, map_zero, add_zero]

lemma harmonic_at (hu : Smooth M N u) {z : DiskSpace} (hz : z ∈ C.e.target) :
    tension h (u ∘ C.e.symm) z = 0 ↔ MapEnergy.tension g h u (C.e.symm z) = 0 := by
  rw [C.tension_change hn h hu hz,smul_eq_zero, or_iff_right (C.positive _ (C.e.map_target hz)).ne']

lemma flat_chart (hu : MapEnergy.harmonic g h u) :
    FlatHarmonic h (u ∘ C.e.symm) C.e.target :=
  ⟨ContMDiff.comp_contMDiffOn hu.1 C.back,fun _ hz =>
    (C.harmonic_at hn h hu.1 hz).mpr (hu.2 _)⟩
end IndexGeometry.GEO12.BubbleBase.ConformalChart
end

section
open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleBase
open Geometry HarmonicDisk Extrinsic
variable {M N : Manifold} {g : RiemannianMetric M} {n : ℕ}
  {e : N → Ambient n} {G : Set M} {u : ℕ → M → N} {v : M → N}

def GoodCover (g : RiemannianMetric M) (e : N → Ambient n)
    (G : Set M) (u : ℕ → M → N) (v : M → N) : Prop :=
  ∀ x ∈ G, ∃ (C : ConformalChart g) (D : Set Plane), IsOpen D ∧ D ⊆ C.e.target ∧
    x ∈ C.e.source ∧ C.e x ∈ D ∧
    LocalLimit e D (fun j => u j ∘ C.e.symm) (v ∘ C.e.symm) ∧
    ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ (v ∘ C.e.symm) D

namespace GoodCover
variable (H : GoodCover g e G u v)
include H

lemma smooth (x : M) (hx : x ∈ G) : ContMDiffAt M.model N.model ∞ v x := by
  obtain ⟨C,D,ho,_,hs,hx,_,hv⟩ := H x hx
  apply ((hv.contMDiffAt (ho.mem_nhds hx)).comp x
    (C.forward.contMDiffAt (C.e.open_source.mem_nhds hs))).congr_of_eventuallyEq
  filter_upwards [C.e.open_source.mem_nhds hs] with y hy
  simp only [Function.comp_apply,C.e.left_inv hy]

lemma jets (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (ho : IsOpen s) {f : E → M}
    (hf : ContMDiffOn 𝓘(ℝ,E) M.model ∞ f s) (hg : MapsTo f s G)
    (K : Set E) (hk : K ⊆ s) (hc : IsCompact K) (k : ℕ) :
    TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (e ∘ u j ∘ f))
      (iteratedFDeriv ℝ k (e ∘ v ∘ f)) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
  apply TendstoLocallyUniformlyOn.mono _ hk
  apply ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  obtain ⟨C,D,hd,_,hs,hx,hl,_⟩ := H (f z) (hg hz)
  let U := s ∩ f ⁻¹' (C.e.source ∩ C.e ⁻¹' D)
  have hU : IsOpen U := hf.continuousOn.isOpen_inter_preimage ho
    (C.e.continuousOn.isOpen_inter_preimage C.e.open_source hd)
  have hm : MapsTo f U C.e.source := fun _ h => h.2.1
  have hu : ContDiffOn ℝ ∞ (C.e ∘ f) U :=
    contMDiffOn_iff_contDiffOn.mp (C.forward.comp (hf.mono inter_subset_left) hm)
  have hJ := hl.precompose he hU hu (fun _ h => h.2.2) k
  have eq (w : M → N) : EqOn (iteratedFDeriv ℝ k (e ∘ (w ∘ C.e.symm) ∘ C.e ∘ f))
      (iteratedFDeriv ℝ k (e ∘ w ∘ f)) U := by
    intro y hy
    have h : e ∘ (w ∘ C.e.symm) ∘ C.e ∘ f =ᶠ[𝓝 y] e ∘ w ∘ f := by
      filter_upwards [hU.mem_nhds hy] with t ht
      simp only [Function.comp_apply,C.e.left_inv (hm ht)]
    exact (h.iteratedFDeriv ℝ k).self_of_nhds
  exact hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
    ((hJ.congr (fun j => eq (u j))).congr_right (eq v)) z ⟨hz,hs,hx⟩

lemma local_chart (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e) (hc : IsClosedEmbedding e)
    (hu : ∀ j, Smooth M N (u j)) (C : ConformalChart g)
    {D : Set Plane} (ho : IsOpen D) (ht : D ⊆ C.e.target) (hg : MapsTo C.e.symm D G) :
    LocalLimit e D (fun j => u j ∘ C.e.symm) (v ∘ C.e.symm) := by
  refine ⟨ho,hc,?_,H.jets he ho (C.back.mono ht) hg,?_⟩
  · apply contMDiffOn_iff_contDiffOn.mp
    intro z hz
    exact ((he _).comp z ((H.smooth _ (hg hz)).comp z
      (C.back.contMDiffAt (C.e.open_target.mem_nhds (ht hz))))).contMDiffWithinAt
  · intro z hz
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hz)] with p hp
    exact (hu p.1 _).comp _ (C.back.contMDiffAt (C.e.open_target.mem_nhds (ht hp)))
end GoodCover
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.BubbleBase
open Geometry HarmonicDisk
attribute [local instance] baseMeas
local instance cBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M N : Manifold} {g : RiemannianMetric M}

lemma measure_eq_charts (hc : Closed M) (hn : M.dim = 2) (g : RiemannianMetric M)
    {μ ν : Measure M} [IsFiniteMeasure μ] {G : Set M} (ho : IsOpen G)
    (he : ∀ (C : ConformalChart g) (U : Set M), IsOpen U → closure U ⊆ C.e.source ∩ G →
      μ (frontier U) = 0 → μ U = ν U) (U : Set M) (hu : MeasurableSet U) (hs : U ⊆ G) :
    μ U = ν U := by
  let : CompactSpace M := hc.1
  let : MetricSpace M := metrizableSpaceMetric M
  choose C hC _ using centered hc hn g
  let V (x : M) := (C x).e.source ∩ G
  have hv x : IsOpen (V x) := (C x).e.open_source.inter ho
  obtain ⟨T,hT,hcov⟩ := isOpen_iUnion_countable V hv
  have : Countable T := hT.to_subtype
  have heq : G = ⋃ i : T, V i := by
    rw [iUnion_subtype, hcov]
    exact Subset.antisymm (fun x hx => mem_iUnion.mpr ⟨x,hC x,hx⟩)
      (iUnion_subset fun _ => inter_subset_right)
  have hr : μ.restrict G = ν.restrict G := by
    rw [heq, Measure.restrict_iUnion_congr]
    intro i
    ext W hW
    rw [Measure.restrict_apply hW,Measure.restrict_apply hW]
    exact measure_eq_off (hv i) (fun S hS _ => he (C i) S hS) _
      (hW.inter (hv i).measurableSet) inter_subset_right
  have h := DFunLike.congr_fun hr U
  rwa [Measure.restrict_apply hu,Measure.restrict_apply hu,inter_eq_self_of_subset_left hs] at h

lemma image_closure (C : ConformalChart g) {U : Set M} (hk : IsCompact (closure U))
    (hi : closure U ⊆ C.e.source) :
    closure (C.e '' U) ⊆ C.e '' closure U ∧ IsCompact (closure (C.e '' U)) := by
  have h := hk.image_of_continuousOn (C.e.continuousOn.mono hi)
  have hs := closure_minimal (image_mono (subset_closure (s := U)) (f := C.e)) h.isClosed
  exact ⟨hs,h.of_isClosed_subset isClosed_closure hs⟩

lemma small_chart (hc : Closed M) (hn : M.dim = 2) (g : RiemannianMetric M)
    {x : M} {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ (C : ConformalChart g) (r : ℝ), 0 < r ∧ x ∈ C.e.source ∧ C.e x = 0 ∧
      closedBall 0 r ⊆ C.e.target ∧ MapsTo C.e.symm (closedBall 0 r) V := by
  obtain ⟨C,hs,hx⟩ := centered hc hn g x
  have hz := C.e.map_source hs
  have ht := C.e.open_target.mem_nhds hz
  have hh := (C.e.continuousOn_symm.continuousAt ht).preimage_mem_nhds
    (show V ∈ 𝓝 (C.e.symm (C.e x)) by rwa [C.e.left_inv hs])
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem ht hh)
  rw [hx] at hsub
  exact ⟨C,r,hr,hs,hx,hsub.trans inter_subset_left,hsub.trans inter_subset_right⟩
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.BubbleBase
open Geometry HarmonicDisk
open MapEnergy (energyIntegral)
attribute [local instance] baseMeas
local instance patchBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M N : Manifold} {g : RiemannianMetric M} (h : RiemannianMetric N)
  {P : ChartPartition M} {v w : M → N} {S : Set M}

lemma energy_mono (g : RiemannianMetric M) (P : ChartPartition M) (v : M → N)
    {A B : Set M} (hs : A ⊆ B) :
    energyIntegral g h v P A ≤ energyIntegral g h v P B := by
  unfold energyIntegral MapEnergy.integrateDensity
  exact ENNReal.tsum_le_tsum fun i => lintegral_mono_set (image_mono
    (inter_subset_inter_right _ hs))

lemma energy_congr (hn : M.dim = 2) (g : RiemannianMetric M) (P : ChartPartition M) (hs : S.Finite)
    (he : EqOn w v Sᶜ) (U : Set M) :
    energyIntegral g h w P U = energyIntegral g h v P (U ∩ Sᶜ) := by
  unfold energyIntegral MapEnergy.integrateDensity
  apply tsum_congr
  intro i
  let c := extChartAt M.model (P.center i)
  let : Nonempty (Fin M.dim) := ⟨⟨0,by omega⟩⟩
  have hz := (hs.image c).countable.measure_zero (volume : Measure (Model M))
  have ha : ∀ᵐ z ∂(volume : Measure (Model M)), z ∉ c '' S := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hz
  have hset : c '' (P.piece i ∩ U) =ᵐ[(volume : Measure (Model M))]
      c '' (P.piece i ∩ (U ∩ Sᶜ)) := by
    filter_upwards [ha] with z hz'
    apply propext
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,⟨hx.1,hx.2,fun hxS => hz' ⟨x,hxS,rfl⟩⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,⟨hx.1,hx.2.1⟩,rfl⟩
  dsimp only
  rw [Measure.restrict_congr_set hset]
  apply lintegral_congr_ae
  have hm : MeasurableSet c.target := by
    unfold c
    rw [extChartAt_target]
    exact (((chartAt _ _).open_target.preimage M.model.continuous_symm).measurableSet).inter
      M.model.isClosed_range.measurableSet
  have hsub : c '' (P.piece i ∩ (U ∩ Sᶜ)) ⊆ c.target :=
    image_subset_iff.mpr fun x hx => c.map_source (P.subordinate i hx.1)
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_of_ae_restrict_of_subset hsub
    (ae_restrict_mem hm)] with z hz' ht
  · have hx : c.symm z ∈ Sᶜ := fun hh => hz' ⟨_,hh,c.right_inv ht⟩
    have hh := he.eventuallyEq_of_mem (hs.isClosed.isOpen_compl.mem_nhds hx)
    have hE : MapEnergy.energyDensity g h w (c.symm z) =
        MapEnergy.energyDensity g h v (c.symm z) := by
      unfold MapEnergy.energyDensity MapEnergy.differential
      rw [hh.mfderiv_eq,hh.self_of_nhds]
      rfl
    rw [hE]
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.BubbleBase.GoodCover
open Geometry HarmonicDisk
open MapEnergy (energyIntegral)
attribute [local instance] baseMeas
local instance idBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M N : Manifold} {g : RiemannianMetric M} {h : RiemannianMetric N}
  {n : ℕ} {E : Imm N n} {G : Set M} {u : ℕ → M → N} {v : M → N}
  (H : GoodCover g E.val G u v) (he : IsClosedEmbedding E.val)
  (hn : M.dim = 2) (hu : ∀ j, MapEnergy.harmonic g h (u j))
include H he hn hu

lemma flat (C : ConformalChart g) {D : Set Plane} (ho : IsOpen D)
    (ht : D ⊆ C.e.target) (hg : MapsTo C.e.symm D G) :
    FlatHarmonic h (v ∘ C.e.symm) D := by
  have L := H.local_chart E.smooth he (fun j => (hu j).1) C ho ht hg
  apply L.flat (e := E) h
  refine Eventually.of_forall fun j => ?_
  have hj := C.flat_chart hn h (hu j)
  exact ⟨hj.1.mono ht,fun x hx => hj.2 _ (ht hx)⟩

lemma identify (hc : Closed M) (P : ChartPartition M) (ho : IsOpen G)
    {μ : Measure M} [IsFiniteMeasure μ]
    (hw : ∀ U, MeasurableSet U → μ (frontier U) = 0 →
      Tendsto (fun j => energyIntegral g h (u j) P U) atTop (𝓝 (μ U)))
    (U : Set M) (hU : MeasurableSet U) (hi : U ⊆ G) :
    μ U = energyIntegral g h v P U := by
  let : CompactSpace M := hc.1
  obtain ⟨ν,hν⟩ := surface_measure h g P v
  rw [← hν U hU]
  refine measure_eq_charts hc hn g ho ?_ U hU hi
  intro C W hW hsub hz
  let D := C.e.target ∩ C.e.symm ⁻¹' G
  have hd : IsOpen D := C.e.isOpen_inter_preimage_symm ho
  have L := H.local_chart E.smooth he (fun j => (hu j).1) C hd inter_subset_left
    (fun _ hx => hx.2)
  have hv := H.flat he hn hu C hd inter_subset_left (fun _ hx => hx.2)
  have hs : closure W ⊆ C.e.source := hsub.trans inter_subset_left
  have hs' := subset_closure.trans hs
  obtain ⟨ha,hk⟩ := image_closure C (U := W) isClosed_closure.isCompact hs
  have hD : closure (C.e '' W) ⊆ D := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := ha hz
    exact ⟨C.e.map_source (hs hx), by
      change C.e.symm (C.e x) ∈ G
      rw [C.e.left_inv (hs hx)]
      exact (hsub hx).2⟩
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact hd).mp
    ((resolution E).density_limit h L) _ hD hk
  have hl := mass_tendsto h (u := fun j => u j ∘ C.e.symm)
    (C.e.isOpen_image_of_subset_source hW hs') hk
    ((densitySmooth h hd hv.1).continuousOn.mono hD)
    (Eventually.of_forall fun j => (densitySmooth h C.e.open_target
      (C.flat_chart hn h (hu j)).1).continuousOn.mono
        ((subset_closure.trans hD).trans inter_subset_left)) ht
  rw [hν W hW.measurableSet,C.energy_change hn h hc P hW.measurableSet hs'
    (fun x hx => (H.smooth x (hsub (subset_closure hx)).2).mdifferentiableAt (by simp))]
  apply tendsto_nhds_unique (hw W hW.measurableSet hz)
  apply hl.congr'
  exact Eventually.of_forall fun j => (C.energy_change hn h hc P hW.measurableSet hs'
    (fun x _ => ((hu j).1 x).mdifferentiableAt (by simp))).symm
end IndexGeometry.GEO12.BubbleBase.GoodCover
end

section
open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.BubbleBase
open Geometry HarmonicDisk
open MapEnergy (energyIntegral)
attribute [local instance] baseMeas
local instance extBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M N : Manifold} {g : RiemannianMetric M} {h : RiemannianMetric N}
  {P : ChartPartition M} {v : M → N} {S : Set M}

lemma harmonic_of_charts
    (hn : M.dim = 2)
    (hl : ∀ x : M, ∃ (C : ConformalChart g) (D : Set Plane), IsOpen D ∧
      D ⊆ C.e.target ∧ x ∈ C.e.source ∧ C.e x ∈ D ∧ FlatHarmonic h (v ∘ C.e.symm) D) :
    MapEnergy.harmonic g h v := by
  have hv : Smooth M N v := by
    intro x
    obtain ⟨C,D,ho,_,hs,hx,hv⟩ := hl x
    apply ((hv.1.contMDiffAt (ho.mem_nhds hx)).comp x
      (C.forward.contMDiffAt (C.e.open_source.mem_nhds hs))).congr_of_eventuallyEq
    filter_upwards [C.e.open_source.mem_nhds hs] with y hy
    simp only [Function.comp_apply,C.e.left_inv hy]
  refine ⟨hv,fun x => ?_⟩
  obtain ⟨C,D,_,_,hs,hx,hh⟩ := hl x
  have ht := (C.harmonic_at hn h hv (C.e.map_source hs)).mp (hh.2 _ hx)
  rwa [C.e.left_inv hs] at ht

lemma extend_surface [CompactSpace N] (hc : Closed M) (hn : M.dim = 2)
    (hs : S.Finite) (hb : energyIntegral g h v P Sᶜ ≠ ⊤)
    (hv : ∀ x ∈ Sᶜ, ContMDiffAt M.model N.model ∞ v x)
    (hl : ∀ (C : ConformalChart g) (D : Set Plane), IsOpen D → D ⊆ C.e.target →
      MapsTo C.e.symm D Sᶜ → FlatHarmonic h (v ∘ C.e.symm) D) :
    ∃ w : M → N, EqOn w v Sᶜ ∧ MapEnergy.harmonic g h w := by
  classical
  have he (x : M) : ∃ (C : ConformalChart g) (r : ℝ) (f : Plane → N), 0 < r ∧
      x ∈ C.e.source ∧ C.e x = 0 ∧ ball 0 r ⊆ C.e.target ∧
      MapsTo C.e.symm (ball 0 r \ {0}) Sᶜ ∧ FlatHarmonic h f (ball 0 r) ∧
      EqOn f (v ∘ C.e.symm) (ball 0 r \ {0}) ∧ (x ∈ Sᶜ → f 0 = v x) := by
    let V := if x ∈ S then (S \ {x})ᶜ else Sᶜ
    have hnV : V ∈ 𝓝 x := by
      unfold V
      split
      · exact (hs.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
      · exact hs.isClosed.isOpen_compl.mem_nhds (by assumption)
    obtain ⟨C,r,hr,hx,h0,ht,hm⟩ := small_chart hc hn g hnV
    have ht' := ball_subset_closedBall.trans ht
    by_cases hxS : x ∈ S
    · let D := ball (0 : Plane) r \ {0}
      have hd : IsOpen D := isOpen_ball.sdiff isClosed_singleton
      have hsub : D ⊆ C.e.target := sdiff_subset.trans ht'
      have hg : MapsTo C.e.symm D Sᶜ := by
        intro z hz hzs
        have hm' := hm (ball_subset_closedBall hz.1)
        simp only [V,ite_eq_left hxS] at hm'
        apply hm'
        refine ⟨hzs,?_⟩
        intro heq
        have heq' : C.e.symm z = x := heq
        exact hz.2 ((C.e.right_inv (hsub hz)).symm.trans ((congrArg C.e heq').trans h0))
      have hu := hl C D hd hsub hg
      have hfin : mass h (v ∘ C.e.symm) D ≠ ⊤ := by
        have hI : C.e.symm '' D ⊆ Sᶜ := image_subset_iff.mpr hg
        have hJ : C.e.symm '' D ⊆ C.e.source :=
          image_subset_iff.mpr fun _ hz => C.e.map_target (hsub hz)
        have H := ne_top_of_le_ne_top hb (energy_mono h g P v hI)
        rw [C.energy_change hn h hc P (C.e.isOpen_image_symm_of_subset_target hd hsub).measurableSet
          hJ (fun y hy => (hv y (hI hy)).mdifferentiableAt (by simp)),
          show C.e '' (C.e.symm '' D) = D from C.e.toPartialEquiv.image_symm_image_of_subset_target hsub] at H
        exact H
      obtain ⟨f,hef,hf,hf'⟩ := harmonicRemoval N h _ 0 r hr hu.1 hu.2
        (finite_energy_integrable h hd hu hfin)
      exact ⟨C,r,f,hr,hx,h0,ht',hg,⟨hf,hf'⟩,hef,fun hn => (hn hxS).elim⟩
    · have hg : MapsTo C.e.symm (ball 0 r) Sᶜ := by
        simp only [V,ite_eq_right hxS] at hm
        exact hm.mono_left ball_subset_closedBall
      refine ⟨C,r,v ∘ C.e.symm,hr,hx,h0,ht',hg.mono_left sdiff_subset,
        hl C _ isOpen_ball ht' hg,fun _ _ => rfl,fun _ => ?_⟩
      rw [Function.comp_apply,← h0,C.e.left_inv hx]
  choose C r f hr hx h0 ht hg hf heq hval using he
  let w := fun x => f x 0
  have hw : EqOn w v Sᶜ := fun x hy => hval x hy
  refine ⟨w,hw,harmonic_of_charts hn fun x => ?_⟩
  let D := ball (0 : Plane) (r x)
  have hew : EqOn (w ∘ (C x).e.symm) (f x) D := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      have hh := (C x).e.left_inv (hx x)
      rw [h0 x] at hh
      rw [Function.comp_apply,hh]
    · exact (hw (hg x (show z ∈ D \ {0} from ⟨hz,hz0⟩))).trans (heq x ⟨hz,hz0⟩).symm
  refine ⟨C x,D,isOpen_ball,ht x,hx x,by rw [h0]; exact mem_ball_self (hr x),
    (hf x).1.congr hew,fun z hz => ?_⟩
  exact tension_zero h (hew.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)) ((hf x).2 z hz)
end IndexGeometry.GEO12.BubbleBase
end

section
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.BubbleBase
open Geometry HarmonicDisk
open MapEnergy (energyIntegral)
attribute [local instance] baseMeas
local instance finishBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 1200000 in
theorem surface_compactness {N : Manifold} [CompactSpace N] (h : RiemannianMetric N) :
    ∃ ε : ℝ, GradientThreshold h ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → SurfaceCase h δ := by
  obtain ⟨ε,hε,hsc⟩ := chart_subsequence h
  refine ⟨ε,hε,?_⟩
  intro δ hd hde M hc hn g P u B hf hu
  let : CompactSpace M := hc.1
  obtain ⟨ψ,μ,hψ,hμ,hw,hs,hgood⟩ := surface_neighborhoods g h P u hf (fun j => (hu j).2) hd
  let S := {x | ENNReal.ofReal δ ≤ μ {x}}
  have ho : IsOpen Sᶜ := hs.isClosed.isOpen_compl
  have small (x : ↥(Sᶜ : Set M)) : ∃ (C : ConformalChart g) (r : ℝ),
      0 < r ∧ x.val ∈ C.e.source ∧ C.e x.val = 0 ∧ closedBall 0 r ⊆ C.e.target ∧
      ∀ᶠ j in atTop, Small h (u (ψ j) ∘ C.e.symm) 0 r ε := by
    obtain ⟨V,hV,hx,_,_,hsmall⟩ := hgood x.val (lt_of_not_ge x.property)
      univ univ_mem
    obtain ⟨C,r,hr,hsrc,h0,ht,hm⟩ := small_chart hc hn g (hV.mem_nhds hx)
    refine ⟨C,r,hr,hsrc,h0,ht,?_⟩
    let D := ball (0 : Plane) r
    have hD : D ⊆ C.e.target := ball_subset_closedBall.trans ht
    have hi : C.e.symm '' D ⊆ C.e.source :=
      image_subset_iff.mpr fun _ hz => C.e.map_target (hD hz)
    have hv : C.e.symm '' D ⊆ V := image_subset_iff.mpr (hm.mono_left ball_subset_closedBall)
    filter_upwards [hsmall] with j hj
    apply disk_small h (C.flat_chart hn h (hu (ψ j)).1) C.e.open_target hr ht
    have hbound := (energy_mono h g P (u (ψ j)) hv).trans_lt hj
    rw [C.energy_change hn h hc P (C.e.isOpen_image_symm_of_subset_target isOpen_ball hD).measurableSet
      hi (fun y _ => ((hu (ψ j)).1.1 y).mdifferentiableAt (by simp)),
      show C.e '' (C.e.symm '' D) = D from C.e.toPartialEquiv.image_symm_image_of_subset_target hD]
      at hbound
    exact hbound.trans_le (ENNReal.ofReal_le_ofReal hde.le)
  choose C r hr hsrc h0 ht hsmall using small
  let D (x : ↥(Sᶜ : Set M)) := ball (0 : Plane) (r x / 2)
  have hD (x) : D x ⊆ (C x).e.target :=
    (ball_subset_ball (half_le_self (hr x).le)).trans (ball_subset_closedBall.trans (ht x))
  let V (x : ↥(Sᶜ : Set M)) := (C x).e.source ∩ (C x).e ⁻¹' D x
  have hV x : IsOpen (V x) := (C x).e.isOpen_inter_preimage isOpen_ball
  obtain ⟨T,hT,hcov⟩ := isOpen_iUnion_countable V hV
  have : Countable T := hT.to_subtype
  obtain ⟨σ,v,n,E,hσ,he,hl⟩ := hsc M T (u ∘ ψ) (fun i => (C i.val).e.symm)
    (fun i => r i.val) (fun i => hsmall i.val)
  let φ := ψ ∘ σ
  have H : GoodCover g E.val Sᶜ (u ∘ φ) v := by
    intro x hx
    let a : ↥(Sᶜ : Set M) := ⟨x,hx⟩
    have hx' : x ∈ ⋃ i, V i := mem_iUnion.mpr ⟨a,hsrc a,by
      change (C a).e a.val ∈ D a
      rw [h0]
      exact mem_ball_self (half_pos (hr a))⟩
    rw [← hcov] at hx'
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx'
    exact ⟨C i,D i,isOpen_ball,hD i,hxi.1,hxi.2,(hl ⟨i,hi⟩).1,(hl ⟨i,hi⟩).2.1⟩
  have hφ (j) : MapEnergy.harmonic g h ((u ∘ φ) j) := (hu _).1
  have hw' (U) (hU : MeasurableSet U) (hz : μ (frontier U) = 0) :
      Tendsto (fun j => energyIntegral g h ((u ∘ φ) j) P U) atTop (𝓝 (μ U)) :=
    (hw _ hU hz).comp hσ.tendsto_atTop
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt (lt_top_iff_ne_top.mpr hf)⟩
  have hid := H.identify (E := E) he hn hφ hc P ho hw'
  have hb : energyIntegral g h v P Sᶜ ≤ B := by
    rw [← hid _ ho.measurableSet Subset.rfl]
    exact (measure_mono (subset_univ _)).trans hμ
  obtain ⟨w,hwv,hh⟩ := extend_surface hc hn hs (ne_top_of_le_ne_top hf hb)
    H.smooth (fun C _ => H.flat (E := E) he hn hφ C)
  refine ⟨φ,w,S,hψ.comp hσ,hh,?_,?_,hs,μ,hμ,rfl,fun U hU _ => hw' U hU,?_⟩
  · rw [energy_congr h hn g P hs hwv,univ_inter]
    exact hb
  · intro a
    let c := extChartAt M.model a
    let A := c.target ∩ c.symm ⁻¹' Sᶜ
    have ha : IsOpen A := (continuousOn_extChartAt_symm _).isOpen_inter_preimage (target_open hc a) ho
    have hm : MapsTo c.symm A Sᶜ := fun _ hx => hx.2
    apply smoothLimit_eq ha (u := v ∘ c.symm) (fun _ hx => hwv (hm hx))
    exact ⟨n,E.val,E.smooth,he,E.inj,H.jets E.smooth ha
      ((contMDiffOn_extChartAt_symm a).mono inter_subset_left) hm⟩
  · intro U hU hdis
    have hi : U ⊆ Sᶜ := disjoint_left.mp hdis
    rw [energy_congr h hn g P hs hwv,inter_eq_self_of_subset_left hi]
    exact hid _ hU hi

theorem extract : compactness := by
  intro N _ h
  obtain ⟨ε,hε,hp⟩ := plane_compactness h
  obtain ⟨η,hη,hs⟩ := surface_compactness h
  obtain ⟨δ,hd,hl⟩ := exists_between (lt_min hε.1 hη.1)
  exact ⟨ε,δ,hε,hd,(lt_min_iff.mp hl).1,hs δ hd (lt_min_iff.mp hl).2,
    hp δ hd (lt_min_iff.mp hl).1⟩
end IndexGeometry.GEO12.BubbleBase
end
