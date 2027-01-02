import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SheetExtraction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Surface.C0513
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RicciScalarBianchi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_06
import Mathlib.Tactic.Linarith
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace IndexGeometry.GEO12.D03_06
open GraphPeak SheetExtraction Geometry
open Set TopologicalSpace Filter MeasureTheory
open scoped Topology ENNReal _root_.Manifold ContDiff
attribute [local instance] GraphPeak.meas

section Surface
open P202.RicciData P202.CurvatureData P202.ConnectionData
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis orthonormal_contractions)
open Specs.Geo0702.Core.Volume P202Specs.EulerPoincare
open SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
open P202Specs.GlobalGaussBonnet

/-- Apply surface Gauss–Bonnet after computing the two nonzero summands
of scalar curvature in an orthonormal basis. -/
theorem surfaceGB {n : ℕ} {a : SmoothManifolds.ModelKind} {X : Type}
    [TopologicalSpace X] [CompactSpace X] (S : SmoothManifold n a X)
    (dim : n = 2) (cl : intrinsicBoundary S = ∅)
    (G : P202.MetricData.RiemannianMetric S) (C : Connection (tangentBundle S))
    (hc : P202.LeviCivitaData.IsLeviCivita G C) (T : CurvatureTensor S)
    (ht : RepresentsCurvature C T) :
    letI : MeasurableSpace X := borel X
    Integrable (scalarCurvature G T) (measureValue G) ∧
      (∫ x, scalarCurvature G T x ∂measureValue G) =
        4 * Real.pi * (homologicalEuler ℚ X : ℝ) := by
  subst n
  let : MeasurableSpace X := borel X
  obtain ⟨_,hi,_,hq,_,formula,_⟩ := Geo0702.Surface.C0513.gaussBonnet S G C hc T ht
  have eq : scalarCurvature G T = fun x => 2 * gaussianCurvature G T x := by
    funext x
    obtain ⟨b,hb⟩ := exists_orthonormal_basis G x
    obtain ⟨hr,hs⟩ := orthonormal_contractions G T x b hb
    have sym := Geo0701.C0201.curvature_and_commutators.2.2.2.1 G C hc T ht x
    have diag (v) : curvatureForm G T x v v v v = 0 := by
      have h₁ := (sym v v v v).1
      exact CharZero.eq_neg_self_iff.mp h₁
    rw [P202.GlobalGaussBonnet.gaussianCurvature_eq_basis G C hc T ht x b,hs]
    simp only [Fin.sum_univ_two,hr,diag,hb 0 0,hb 1 1,hb 0 1]
    rw [(sym (b 1) (b 0) (b 0) (b 1)).2.2]
    norm_num
    ring
  rw [eq]
  have he : ∫ x, gaussianCurvature G T x ∂measureValue G =
      2 * Real.pi * (homologicalEuler ℚ X : ℝ) := formula cl
  refine ⟨hi.const_mul 2,?_⟩
  rw [integral_const_mul,he]
  ring
end Surface

section Volume
open Specs.Geo0702.Core.Volume Atlas Transport
open private measurable_preimage_on from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GraphPeak
variable {M : Manifold}

theorem imageBorel (hc : Closed M) (a : M) {U : Set M} (hm : MeasurableSet U)
    (sub : U ⊆ (openChart hc a).source) :
    MeasurableSet (openChart hc a '' U) := by
  have : BorelSpace M := ⟨rfl⟩
  let e := openChart hc a
  rw [e.image_eq_target_inter_inv_preimage sub]
  exact measurable_preimage_on e.continuousOn_symm e.open_target.measurableSet hm

set_option maxHeartbeats 1200000 in
theorem chartMass (hc : Closed M) (g : RiemannianMetric M) (a : M)
    {U : Set M} (hm : MeasurableSet U) (sub : U ⊆ (openChart hc a).source) :
    measureValue (metric g) U =
      ∫⁻ z in openChart hc a '' U, ENNReal.ofReal (chartDensity g a z) := by
  let G := metric g
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  let c := chart M a
  let e := openChart hc a
  have hc' := M.compatible (chart_mem_atlas _ a)
  have hu : U ⊆ c.source := by
    change U ⊆ (extChartAt M.model a).source at sub
    rw [extChartAt_source] at sub
    exact sub
  have ev (x : M) : e x = (c x).val := Support.AtlasComparison.extValue M a x
  have h := (Geo0702.Volume.measure_chart G K c hc').1 (U.indicator 1)
    (measurable_one.indicator hm) (fun x hx => hu (by
      by_contra hn
      exact hx (indicator_of_notMem hn _)))
  rw [← lintegral_indicator_one hm, h, ← lintegral_indicator (imageBorel hc a hm sub)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ e '' U
  · obtain ⟨x,hx,rfl⟩ := hz
    rw [indicator_of_mem (mem_image_of_mem e hx)]
    have w : chartDensity g a (e x) =
        Real.sqrt (P202.VolumeData.gramMatrix G K c hc' ⟨x,hu hx⟩).det := by
      change density g (e.symm (e x)) (chartFrame a (e.symm (e x))) = _
      rw [e.left_inv (sub hx)]
      have hg := pairing_eq g
      unfold Matches at hg
      simp only [density,P202.VolumeData.gramMatrix,c,G,Support.Integration.frameCoords,hg]
    rw [w,ev]
    simp [P202.VolumeData.chartLIntegrand,(c x).property,c.map_source (hu hx),c.left_inv (hu hx),hx]
  · rw [indicator_of_notMem hz]
    unfold P202.VolumeData.chartLIntegrand
    split
    · split
      · rename_i hZ ht
        have hn : c.symm ⟨z,hZ⟩ ∉ U := fun hy =>
          hz ⟨_,hy,(ev _).trans (congrArg Subtype.val (c.right_inv ht))⟩
        rw [indicator_of_notMem hn,zero_mul]
      · rfl
    · rfl

theorem area_eq {N : Manifold} {h : RiemannianMetric N} (s : Sheet h) (P : ChartPartition s.S) :
    area s P = measureValue (metric s.g) := by
  have : BorelSpace s.S := ⟨rfl⟩
  ext V hv
  let μ := measureValue (metric s.g)
  have dec : μ V = ∑' i, μ (V ∩ P.piece i) := by
    have hd : Pairwise (Function.onFun Disjoint fun i => V ∩ P.piece i) :=
      fun i j hij => (P.disjoint hij).mono inter_subset_right inter_subset_right
    rw [← measure_iUnion hd (fun i => hv.inter (P.borel i)),← inter_iUnion,P.covers, inter_univ]
  unfold area
  rw [Measure.sum_apply _ hv,dec]
  apply tsum_congr
  intro i
  let a := P.center i
  let e := openChart s.closed a
  let W := e '' P.piece i
  have hw := imageBorel s.closed a (P.borel i) (P.subordinate i)
  have ha : AEMeasurable e.symm (volume.restrict W) :=
    (e.continuousOn_symm.mono (image_subset_iff.mpr
      (fun _ hx => e.map_source (P.subordinate i hx)))).aemeasurable hw
  have eq : e.symm ⁻¹' V ∩ W = e '' (V ∩ P.piece i) := by
    ext z
    constructor
    · rintro ⟨hv',x,hx,rfl⟩
      change e.symm (e x) ∈ V at hv'
      rw [e.left_inv (P.subordinate i hx)] at hv'
      exact ⟨x,⟨hv',hx⟩,rfl⟩
    · rintro ⟨x,⟨hv',hx⟩,rfl⟩
      exact ⟨show e.symm (e x) ∈ V by rwa [e.left_inv (P.subordinate i hx)],x,hx,rfl⟩
  change Measure.map e.symm ((volume.restrict W).withDensity
    (fun z => ENNReal.ofReal (chartDensity s.g a z))) V = measureValue (metric s.g) _
  rw [Measure.map_apply_of_aemeasurable (ha.mono_ac (withDensity_absolutelyContinuous _ _))
    hv, withDensity_apply', Measure.restrict_restrict' hw,eq]
  exact (chartMass s.closed s.g a (hv.inter (P.borel i))
    (inter_subset_right.trans (P.subordinate i))).symm

end Volume

/-- Extract limits of masses on a countable basis. Disjoint open sets around
any finite collection of bad points force a lower bound on total mass. -/
theorem smallOutside {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (m : ℕ → Set X → ℝ≥0∞) (B ε : ℝ) (he : 0 < ε)
    (bound : ∀ (n : ℕ) (t : Finset X) (U : X → Set X), (∀ x, IsOpen (U x)) →
      (↑t : Set X).PairwiseDisjoint U → ∑ x ∈ t, m n (U x) ≤ ENNReal.ofReal B)
    (mono : ∀ n, Monotone (m n)) :
    ∃ (σ : ℕ → ℕ) (F : Set X), StrictMono σ ∧ F.Finite ∧
      ∀ x ∉ F, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
        ∀ᶠ n in atTop, m (σ n) U < ENNReal.ofReal ε := by
  classical
  let v : ℕ → countableBasis X → ℝ≥0∞ := fun n U => m n U.val
  obtain ⟨l,σ,hs,hl⟩ := CompactSpace.tendsto_subseq v
  let F : Set X := {x | ∀ U : countableBasis X, x ∈ U.val → ENNReal.ofReal ε ≤ l U}
  refine ⟨σ,F,hs,?_,?_⟩
  · by_contra hinf
    obtain ⟨k,hk⟩ := exists_nat_gt (max B 0 / (ε/2))
    obtain ⟨t,ht,htk⟩ := Set.Infinite.exists_subset_card_eq hinf k
    obtain ⟨U,hu,hd⟩ := t.finite_toSet.t2_separation
    have ev : ∀ᶠ n in atTop, ∀ x ∈ t, ENNReal.ofReal (ε/2) ≤ m (σ n) (U x) := by
      refine (eventually_all_finset t).mpr ?_
      intro x hx
      obtain ⟨W,hw,hxw,sub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
        (hu x).1 (hu x).2
      let w : countableBasis X := ⟨W,hw⟩
      have hlt := lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff he |>.mpr (half_lt_self he))
        (ht hx w hxw)
      exact ((tendsto_pi_nhds.mp hl w).eventually (lt_mem_nhds hlt)).mono fun n hn =>
        le_trans (le_of_lt hn) (mono _ sub)
    obtain ⟨n,hn⟩ := ev.exists
    have hb := (Finset.sum_le_sum hn).trans (bound (σ n) t U (fun x => (hu x).2) hd)
    rw [Finset.sum_const,htk,nsmul_eq_mul] at hb
    have bad := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (half_pos he).le,
      ENNReal.toReal_ofReal'] at bad
    exact (not_lt.mpr bad) ((div_lt_iff₀ (half_pos he)).mp hk)
  · intro x hx
    simp only [F,mem_ofPred_eq,not_forall,not_le] at hx
    obtain ⟨U,hxU,hU⟩ := hx
    exact ⟨U.val,hxU,isOpen_of_mem_countableBasis U.property,
      (tendsto_pi_nhds.mp hl U).eventually (gt_mem_nhds hU)⟩

variable {N : Manifold} {h : RiemannianMetric N}

def mass (s : Sheet h) (P : ChartPartition s.S) (U : Set N) :=
  ∫⁻ p in s.f ⁻¹' U, ENNReal.ofReal (A s p ^ 2) ∂area s P

theorem disjoint_mass (s : Sheet h) (P : ChartPartition s.S)
    (t : Finset N) (U : N → Set N) (ho : ∀ x, IsOpen (U x))
    (hd : (↑t : Set N).PairwiseDisjoint U) :
    ∑ x ∈ t, mass s P (U x) ≤ mass s P univ := by
  have : BorelSpace s.S := ⟨rfl⟩
  have hd' : (↑t : Set N).PairwiseDisjoint (fun x => s.f ⁻¹' U x) :=
    fun _ hx _ hy ne => (hd hx hy ne).preimage _
  have hm (x : N) (_ : x ∈ t) : MeasurableSet (s.f ⁻¹' U x) :=
    ((ho x).preimage s.embedded.2.continuous).measurableSet
  unfold mass
  rw [← lintegral_biUnion_finset hd' hm]
  exact lintegral_mono_set (by simp)

def Shrinks (h : RiemannianMetric N) : Prop :=
  ∀ x : N, ∀ U : Set N, x ∈ U → IsOpen U →
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ y, distance h x y < ENNReal.ofReal r → y ∈ U

theorem fromEnergy
    (dim : N.dim = 3) (hc : Closed N) (small : Shrinks h)
    (s : ℕ → Sheet h) (ha : BoundedArea s)
    (P : ∀ n, ChartPartition (s n).S) (B : ℝ)
    (hb : ∀ n, mass (s n) (P n) univ ≤ ENNReal.ofReal B) :
    ∃ (F : Set N) (σ : ℕ → ℕ), F.Finite ∧ StrictMono σ ∧
      ∀ x ∈ Fᶜ, LocalSheets (s ∘ σ) Fᶜ x := by
  obtain ⟨ε,he,hpeak⟩ := Support.peak N dim hc h
  obtain ⟨σ,F,hs,hF,good⟩ := smallOutside (fun n => mass (s n) (P n)) B ε he
    (fun n t U ho hd => (disjoint_mass _ _ t U ho hd).trans (hb n))
    (fun n _ _ sub => lintegral_mono_set (preimage_mono sub))
  have loc : LocalBounds (s ∘ σ) Fᶜ := by
    intro x hx
    obtain ⟨U,hxU,ho,ev⟩ := good x hx
    obtain ⟨r,hr,hr1,sub⟩ := small x U hxU ho
    refine ⟨r/2, 4/r, half_pos hr, ?_⟩
    filter_upwards [ev] with n hn p hp
    change A (s (σ n)) p ≤ _
    by_contra! big
    apply hn.not_ge
    have inside : portion (s (σ n)) x r ⊆ (s (σ n)).f ⁻¹' U := fun z hz => sub _ hz
    refine le_trans (hpeak _ (P (σ n)) x r hr hr1 ⟨p,?_,?_⟩) (lintegral_mono_set inside)
    · exact lt_trans hp (ENNReal.ofReal_lt_ofReal_iff hr |>.mpr (half_lt_self hr))
    · have d := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (le_of_lt (show distance h x ((s (σ n)).f p) < ENNReal.ofReal (r/2) from hp))
      rw [ENNReal.toReal_ofReal (half_pos hr).le] at d
      have pos := lt_trans (div_pos (by norm_num : (0:ℝ) < 4) hr) big
      nlinarith [(div_lt_iff₀ hr).mp big, mul_le_mul_of_nonneg_right d pos.le]
  obtain ⟨C,ha⟩ := ha
  obtain ⟨τ,ht,hg⟩ := Support.sheetExtraction N dim hc h (s ∘ σ) Fᶜ hF.isClosed.isOpen_compl
    ⟨C,fun n => ha (σ n)⟩ loc
  exact ⟨F,σ ∘ τ,hF,hs.comp ht,hg⟩

theorem cs (x : N) (v w : Tangent N x) :
    |h.g x v w| ≤ Real.sqrt (h.g x w w) * Real.sqrt (h.g x v v) := by
  by_cases hv : v = 0
  · simp [hv]
  have pos := h.positive x v hv
  have nn (z : Tangent N x) : 0 ≤ h.g x z z := by
    by_cases hz : z = 0
    · simp [hz]
    exact (h.positive x z hz).le
  have p := nn (h.g x v v • w - h.g x v w • v)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, h.symm x w v] at p
  rw [← Real.sqrt_mul (nn w), ← Real.sqrt_sq_eq_abs (h.g x v w)]
  apply Real.sqrt_le_sqrt
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [p]

open scoped Bundle
/-- A smooth cutoff separates a point from the complement of an open set.
Its variation along a path is bounded by length times the gradient bound. -/
theorem shrink_of_gradient (hc : Closed N)
    (grad : ∀ f : N → ℝ, ContMDiff N.model 𝓘(ℝ, ℝ) ∞ f →
      ∃ C : ℝ, 0 < C ∧ ∀ x : N, ∀ v : Tangent N x,
        |d f x v| ≤ C * Real.sqrt (h.g x v v)) : Shrinks h := by
  have : CompactSpace N := hc.1
  intro x U hx ho
  obtain ⟨f,hf,_,hs,h1⟩ := exists_contMDiff_support_eq_eq_one_iff N.model
    (n := ⊤) ho isClosed_singleton (singleton_subset_iff.mpr hx)
  obtain ⟨C,hC,bnd⟩ := grad f hf
  refine ⟨min (1/C) 1, by positivity, min_le_right _ _, ?_⟩
  intro y hy
  by_contra hny
  have hz : f y = 0 := by
    by_contra ne
    exact hny (hs ▸ (show y ∈ Function.support f from ne))
  simp only [distance,iInf_lt_iff] at hy
  obtain ⟨c,reg,h0,he,hl⟩ := hy
  have sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (f ∘ c) (Icc (0:ℝ) 1) :=
    (hf.of_le (by simp)).comp_contMDiffOn reg
  have low : (1 : ℝ≥0∞) ≤ _root_.Manifold.pathELength 𝓘(ℝ, ℝ) (f ∘ c) 0 1 := by
    have hh := _root_.Manifold.riemannianEDist_le_pathELength sm
      (show (f ∘ c) 0 = 1 by simp [h0,(h1 x).mp rfl])
      (show (f ∘ c) 1 = 0 by simp [he,hz]) zero_le_one
    rw [← IsRiemannianManifold.out] at hh
    simpa [edist_dist] using hh
  have upper : _root_.Manifold.pathELength 𝓘(ℝ, ℝ) (f ∘ c) 0 1 ≤
      ENNReal.ofReal C * length h c Geometry.unitInterval := by
    rw [_root_.Manifold.pathELength_eq_lintegral_mfderivWithin_Icc, length,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have uniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) Geometry.unitInterval t := by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one _ ht
    unfold Geometry.unitInterval at reg uniq
    rw [mfderiv_comp_mfderivWithin t ((hf _).mdifferentiableAt (by simp))
      (reg.mdifferentiableOn one_ne_zero t ht) uniq, enorm_tangentSpace_vectorSpace,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (bnd _ _)
  have bad := lt_of_le_of_lt (low.trans upper) (ENNReal.mul_lt_mul_right
    (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top
    (hl.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
  rw [← ENNReal.ofReal_mul hC.le,mul_one_div, div_self hC.ne', ENNReal.ofReal_one] at bad
  exact lt_irrefl _ bad

open Transport.Native TensorCalculus

theorem shrink (hc : Closed N) (h : RiemannianMetric N) : Shrinks h := by
  apply shrink_of_gradient hc
  intro f hf
  have : CompactSpace N := hc.1
  have iden (x : N) (v : Tangent N x) : h.g x v (gradient h f x) = d f x v :=
    metricDual N h x (mfderiv N.model 𝓘(ℝ, ℝ) f x).toLinearMap v
  have hg : VectorFieldOn N univ (gradient h f) := by
    apply smooth_of_metric h isOpen_univ
    intro U ho _ Z hZ
    simp only [iden]
    exact directional_smooth ho hf.contMDiffOn hZ
  have hh := (h.smooth _ isOpen_univ _ _ hg hg).continuousOn
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.sqrt
  refine ⟨max C 1, by positivity, fun x v => ?_⟩
  rw [← iden]
  apply (cs x v (gradient h f x) (h := h)).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (le_abs_self _).trans ((hC x (mem_univ x)).trans (le_max_left _ _))

section Ambient
variable (g : RiemannianMetric N) {a : N} {K : Set N}

/-- Bound one linear slot in a compact subset of a coordinate chart. -/
theorem slotBound (hc : IsCompact K) (hs : K ⊆ (extChartAt N.model a).source)
    {ι : N → Type} (L : ∀ x : N, ι x → Cotangent N x) (W : ∀ x : N, ι x → ℝ)
    (b : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ i, |L x i (coordField a j x)| ≤ C * W x i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ i v,
      |L x i v| ≤ C * (Real.sqrt (g.g x v v) * W x i) := by
  have bound (j : Fin N.dim) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K, ∀ v : Tangent N x,
      |coframe a j x v| ≤ D * Real.sqrt (g.g x v v) := by
    have ho := isOpen_extChartAt_source (I := N.model) a
    have hv := raised_smooth g ho (coframe_smooth j)
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
      ((g.smooth _ ho _ _ hv hv).continuousOn.mono hs).sqrt
    refine ⟨max C 0, le_max_right _ _, fun x hx v => ?_⟩
    rw [← metricDual N g x (coframe a j x) v]
    refine (cs (h := g) _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))
  choose D hd e using bound
  choose C hc' l using b
  refine ⟨∑ j, D j * C j, Finset.sum_nonneg fun j _ => mul_nonneg (hd j) (hc' j),
    fun x hx i v => ?_⟩
  conv_lhs => rw [← coframe_span (hs hx) v]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, mul_mul_mul_comm (D j) (C j)]
  exact mul_le_mul (e j x hx v) (l j x hx i) (abs_nonneg _)
    (mul_nonneg (hd j) (Real.sqrt_nonneg _))

def slot (x : N) (v w z : Tangent N x) : Cotangent N x where
  toFun u := rm g x u v w z
  map_add' u t := rm_add g u t v w z
  map_smul' c u := rm_smul g c u v w z

theorem localRm (hc : IsCompact K) (hs : K ⊆ (extChartAt N.model a).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ u v w z : Tangent N x,
      |rm g x u v w z| ≤ C * (speed g x u * (speed g x v * (speed g x w * speed g x z))) := by
  let T := Tangent N
  let e := coordField a
  have b1 (i j k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ z,
      |rm g x (e i x) (e j x) (e k x) z| ≤ C * speed g x z := by
    let L : ∀ x : N, Unit → Cotangent N x := fun x _ =>
      g.g x (curvature g (extend x (e i x)) (extend x (e j x)) (extend x (e k x)) x)
    suffices ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ t z,
        |L x t z| ≤ C * (Real.sqrt (g.g x z z) * 1) by
      obtain ⟨C,hC,hb⟩ := this
      refine ⟨C,hC,fun x hx z => ?_⟩
      have hz := hb x hx () z
      rw [mul_one] at hz
      exact hz
    apply slotBound g hc hs L (fun _ _ => 1)
    intro l
    have ho := isOpen_extChartAt_source (I := N.model) a
    have he (m) : VectorFieldOn N (extChartAt N.model a).source (e m) :=
      extend_smooth a _
    have con := slice_smooth g (he j) (he k) _ ho Subset.rfl _ _ (he i) (he l)
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (con.continuousOn.mono hs)
    refine ⟨max C 0,le_max_right _ _,fun x hx _ => ?_⟩
    rw [mul_one]
    exact (hC x hx).trans (le_max_left _ _)
  have b2 (i j) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ z w,
      |rm g x (e i x) (e j x) w z| ≤ C * (speed g x w * speed g x z) := by
    have eq (x : N) (w z : T x) : rm g x (e i x) (e j x) w z =
        slot g x z (e i x) (e j x) w :=
      (curvatureIdentities N g x _ _ w z).2.1
    simp_rw [eq]
    apply slotBound g hc hs (fun x (z : T x) => slot g x z (e i x) (e j x))
      (speed g)
    intro k
    simpa only [eq] using b1 i j k
  have b3 (i) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ t : T x × T x, ∀ v,
      |rm g x (e i x) v t.1 t.2| ≤ C * (speed g x v * (speed g x t.1 * speed g x t.2)) := by
    have eq (x : N) (v w z : T x) : |rm g x (e i x) v w z| =
        |slot g x (e i x) w z v| := by rw [firstSkew,abs_neg]; rfl
    simp_rw [eq]
    apply slotBound g hc hs (fun x (t : T x × T x) => slot g x (e i x) t.1 t.2)
      (fun x t => speed g x t.1 * speed g x t.2)
    intro j
    obtain ⟨C,hC,hb⟩ := b2 i j
    refine ⟨C,hC,fun x hx t => ?_⟩
    rw [← eq]
    exact hb x hx t.2 t.1
  obtain ⟨C,hC,hb⟩ := slotBound g hc hs
    (fun x (t : T x × T x × T x) => slot g x t.1 t.2.1 t.2.2)
    (fun x t => speed g x t.1 * (speed g x t.2.1 * speed g x t.2.2))
    (fun i => by
      obtain ⟨C,hC,hb⟩ := b3 i
      exact ⟨C,hC,fun x hx t => hb x hx t.2 t.1⟩)
  exact ⟨C,hC,fun x hx u v w z => hb x hx (v,w,z) u⟩

theorem uniformRm (hc : Closed N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : N, ∀ u v w z : Tangent N x,
      |rm g x u v w z| ≤ C * (speed g x u * (speed g x v * (speed g x w * speed g x z))) := by
  have : CompactSpace N := hc.1
  let P (U : Set N) := ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ u v w z : Tangent N x,
      |rm g x u v w z| ≤ C * (speed g x u * (speed g x v * (speed g x w * speed g x z)))
  suffices P univ by
    obtain ⟨C,hC,b⟩ := this
    exact ⟨C,hC,fun x => b x (mem_univ _)⟩
  refine isCompact_univ.induction_on (p := P) ⟨0,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro U V hs ⟨C,hC,b⟩
    exact ⟨C,hC,fun x hx => b x (hs hx)⟩
  · rintro U V ⟨C,hC,b⟩ ⟨D,hD,d⟩
    refine ⟨max C D,hC.trans (le_max_left _ _),fun x hx u v w z => ?_⟩
    rcases hx with hx|hx
    · exact (b x hx u v w z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold speed; positivity))
    · exact (d x hx u v w z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold speed; positivity))
  · intro x _
    obtain ⟨U,hU,hcl,hs⟩ := exists_mem_nhds_isClosed_subset
      (extChartAt_source_mem_nhds (I := N.model) x)
    exact ⟨U,nhdsWithin_le_nhds hU,localRm g hcl.isCompact hs⟩

end Ambient

variable (s : Sheet h) (p : s.S)

def tangentScalar : ℝ :=
  let D := mfderiv s.S.model N.model s.f p
  traceMetric s.g p fun u v => traceMetric s.g p fun w z =>
    rm h (s.f p) (D w) (D u) (D v) (D z)

theorem traceAdd (B C : Tangent s.S p → Tangent s.S p → ℝ) :
    traceMetric s.g p (fun u v => B u v + C u v) =
    traceMetric s.g p B + traceMetric s.g p C := by
  simp only [traceMetric,mul_add,Finset.sum_add_distrib]

theorem traceGauss :
    tangentScalar s p = scalar s.g p +
      traceMetric s.g p (fun u v => traceMetric s.g p fun w z =>
        h.g (s.f p) (II s p u w) (II s p v z)) := by
  let D := mfderiv s.S.model N.model s.f p
  have pt (u v w z : Tangent s.S p) :
      rm h (s.f p) (D w) (D u) (D v) (D z) =
      rm s.g p w u v z + h.g (s.f p) (II s p w v) (II s p u z) -
        h.g (s.f p) (II s p u v) (II s p w z) := by
    have eq := (gaussCodazzi _ _ _ h s.g s.induced _ (isOpen_extChartAt_source p)
      _ _ _ (extend_smooth p w) (extend_smooth p u) (extend_smooth p v) p
      (mem_extChartAt_source p)).2 _ (extend_smooth p z)
    simp only [push,Transport.pushed,extend_self,alongPair] at eq
    exact eq
  have eq (u v : Tangent s.S p) :
      traceMetric s.g p (fun w z => rm h (s.f p) (D w) (D u) (D v) (D z)) =
      ricci s.g p u v + traceMetric s.g p (fun w z =>
        h.g (s.f p) (II s p u w) (II s p v z)) := by
    have zero : traceMetric s.g p (fun w z =>
        h.g (s.f p) (II s p u v) (II s p w z)) = 0 := by
      have hz := congrArg (h.g (s.f p) (II s p u v)) (s.minimal p)
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hz
      exact hz
    simp_rw [pt]
    rw [trace_sub,zero,sub_zero,traceAdd]
    congr 1
    rw [← trace_swap]
    apply congrArg (traceMetric s.g p)
    funext w z
    rw [II_symm s p z v, h.symm]
  unfold tangentScalar
  dsimp only
  change traceMetric s.g p (fun u v => traceMetric s.g p (fun w z =>
    rm h (s.f p) (D w) (D u) (D v) (D z))) = _
  simp_rw [eq]
  exact traceAdd s p _ _

theorem gauss :
    tangentScalar s p = scalar s.g p + A s p ^ 2 := by
  rw [traceGauss, A, Real.sq_sqrt]
  obtain ⟨n,b,hb⟩ := frame_resolution s.g p
  simp_rw [← outer_apply]
  rw [trace_resolution s.g p hb]
  apply Finset.sum_nonneg
  intro i _
  rw [outer_apply]
  let B := ((h.g (s.f p)).comp (IIlinear s p (b i))).compl₂ (IIlinear s p (b i))
  have eq (v w) : h.g (s.f p) (II s p (b i) v) (II s p (b i) w) = B v w := by
    simp only [B,LinearMap.compl₂_apply,LinearMap.comp_apply,IIlinear_apply]
    rw [II_symm s p v (b i),II_symm s p w (b i)]
  simp_rw [eq]
  rw [trace_resolution s.g p hb]
  exact Finset.sum_nonneg fun j _ => (eq _ _).symm ▸ metric_nonneg _ _ _

set_option maxHeartbeats 1200000 in
theorem tangentBound (C : ℝ)
    (hb : ∀ x : N, ∀ u v w z : Tangent N x,
      |rm h x u v w z| ≤ C * (speed h x u * (speed h x v * (speed h x w * speed h x z)))) :
    tangentScalar s p ≤ C * (2 * 2) := by
  obtain ⟨n,b,res⟩ := frame_resolution s.g p
  let D := (mfderiv s.S.model N.model s.f p).toLinearMap
  let R := fun u v w z => rm h (s.f p) (D w) (D u) (D v) (D z)
  let B := fun u v => ((curvatureSlice h (fun x => extend (s.f p) (D u) x)
    (extend (s.f p) (D v)) (s.f p)).comp D).compl₂ D
  have be (u v w z) : B u v w z = R u v w z := by
    change rm h (s.f p) (D w) (extend (s.f p) (D u) (s.f p)) (extend (s.f p) (D v) (s.f p)) (D z) = _
    rw [extend_self,extend_self]
  have tr (u v) : traceMetric s.g p (R u v) = ∑ i, B (b i) (b i) u v := by
    have eq : R u v = fun w z => B u v w z := by funext w z; exact (be _ _ _ _).symm
    rw [eq,trace_resolution s.g p res]
    apply Finset.sum_congr rfl
    intro i _
    rw [be,be]
    unfold R
    rw [firstSkew, lastSkew h (D u) (D (b i)) (D v) (D (b i)),neg_neg]
  have form : tangentScalar s p = ∑ j, ∑ i, R (b i) (b i) (b j) (b j) := by
    let L := ∑ i, B (b i) (b i)
    have eq (u v) : traceMetric s.g p (R u v) = L u v := by
      simp only [tr,L,LinearMap.sum_apply]
    change traceMetric s.g p (fun u v => traceMetric s.g p (R u v)) = _
    simp_rw [eq]
    rw [trace_resolution s.g p res]
    simp only [L,LinearMap.sum_apply,be]
  have total : ∑ i, s.g.g p (b i) (b i) = 2 := by
    rw [← trace_resolution s.g p res (s.g.g p)]
    have eq := trace_chart s.g (mem_extChartAt_source (I := s.S.model) p)
      (LinearMap.id : Tangent s.S p →ₗ[ℝ] Tangent s.S p)
    simp only [LinearMap.id_apply,coframe_basis (mem_extChartAt_source (I := s.S.model) p),
      ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,s.dim] at eq
    simpa using eq
  rw [form,← total,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  apply (le_abs_self _).trans
  apply (hb _ _ _ _ _).trans_eq
  have iso (v) : speed h (s.f p) (D v) ^ 2 = s.g.g p v v := by
    unfold speed
    rw [Real.sq_sqrt (metric_nonneg _ _ _)]
    exact s.induced.2 _ _ _
  rw [← iso,← iso]
  ring

theorem ambient (M : Manifold) (_ : M.dim = 3) (hc : Closed M) (g : RiemannianMetric M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : Sheet g) (q : t.S), tangentScalar t q ≤ K := by
  obtain ⟨C,hC,b⟩ := uniformRm g hc
  exact ⟨_,by positivity,fun t q => tangentBound t q C b⟩

open P202Specs.EulerPoincare

theorem energyBound (P : ChartPartition s.S) (B K G : ℝ) (hk : 0 ≤ K)
    (ha : area s P univ ≤ ENNReal.ofReal B) (hg : totalGenus s.S ≤ G)
    (ht : ∀ p, tangentScalar s p ≤ K)
    (hi : Integrable (scalar s.g) (area s P))
    (gb : ∫ p, scalar s.g p ∂area s P =
      4 * Real.pi * (homologicalEuler ℚ s.S : ℝ)) :
    mass s P univ ≤ ENNReal.ofReal (K * max B 0 + 8 * Real.pi * G) := by
  have : IsFiniteMeasure (area s P) := ⟨ha.trans_lt ENNReal.ofReal_lt_top⟩
  have bound (x : s.S) : A s x ^ 2 ≤ K - scalar s.g x := by
    linarith [gauss s x,ht x]
  have int : Integrable (fun x => K - scalar s.g x) (area s P) :=
    (integrable_const K).sub hi
  have pos : 0 ≤ᵐ[area s P] (fun x => K - scalar s.g x) :=
    Eventually.of_forall fun x => (sq_nonneg _).trans (bound x)
  unfold mass
  rw [preimage_univ, Measure.restrict_univ]
  refine le_trans (b := ∫⁻ x, ENNReal.ofReal (K - scalar s.g x) ∂area s P)
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (bound x)) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal int pos, integral_sub (integrable_const K) hi,
    integral_const, smul_eq_mul,gb]
  apply ENNReal.ofReal_le_ofReal
  have vol := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  rw [ENNReal.toReal_ofReal'] at vol
  unfold totalGenus at hg
  have e : -(homologicalEuler ℚ s.S : ℝ) ≤ 2 * G := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.card (ConnectedComponents s.S))]
  unfold Measure.real
  linarith [mul_le_mul_of_nonneg_left vol hk, mul_le_mul_of_nonneg_left e Real.pi_pos.le]

open Transport in
theorem sheetScalarIntegral (P : ChartPartition s.S) :
    Integrable (scalar s.g) (area s P) ∧
    ∫ p, scalar s.g p ∂area s P = 4 * Real.pi * (homologicalEuler ℚ s.S : ℝ) := by
  have : CompactSpace s.S := s.closed.1
  obtain ⟨T,ht,_⟩ := canonical_representative s.g
  have eq := scalar_eq s.g (metric s.g) (connection s.g) (pairing_eq s.g)
    (isLeviCivita s.g) T ht
  rw [area_eq,← eq]
  exact surfaceGB s.S.presentation s.dim ((Support.Integration.boundary_eq s.S).trans s.closed.2)
    (metric s.g) (connection s.g) (isLeviCivita s.g) T ht

/-- D03.06. The Euler formula for total genus is used only for oriented
surfaces. The curvature estimates require no choice of ambient orientation. -/
theorem smoothCompactness : compactness := by
  intro M dim hc g t _orient ha hg
  obtain ⟨K,hK,ht⟩ := ambient M dim hc g
  obtain ⟨G,hG⟩ := hg
  obtain ⟨B,hB⟩ := ha
  choose P hP using hB
  apply fromEnergy dim hc (shrink hc g) t ⟨B,fun n => ⟨P n,hP n⟩⟩ P
    (K * max B 0 + 8 * Real.pi * G)
  intro n
  obtain ⟨hi,gb⟩ := sheetScalarIntegral (t n) (P n)
  exact energyBound (t n) (P n) B K G hK (hP n) (hG n) (ht _) hi gb

end IndexGeometry.GEO12.D03_06
