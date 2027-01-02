import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.MetricVolume
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Convex.Measure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakEmbedding
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletSpectrum
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.CompactSpectral.CompactNormalClassification

/-!
# Weak Dirichlet spectrum on a compact Riemannian manifold

The form space is constructed by completing the smooth interior core in
the shifted energy. Compact support in the interior includes every smooth
function when the boundary is empty. The construction works for any
smooth positive density, hence for the metric density in C04.03.

The proof first isolates the Hilbert space argument, then establishes the
geometric inputs. Chart integration by parts gives closability. Euclidean
Rellich on the finitely many localized tests gives compactness.
-/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace
open ExpandedFA.CompactSpectral.CompactNormalClassification
namespace IndexGeometry.GEO12.Dirichlet
variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

/-- The shifted solution operator is the adjoint of the form inclusion.
Diagonalize its composition with the inclusion and lift each eigenvector back to H. -/
theorem expansion_of_embedding (J : H →L[ℝ] L) (hi : Function.Injective J)
    (hd : DenseRange J) (hk : IsCompactOperator J) (c : ℝ) : Expansion J c := by
  let T := J.comp (adjoint J)
  have hc : IsCompactOperator T := hk.comp_clm (adjoint J)
  have hs : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [T, adjoint_comp]
  have hker : T.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hz : adjoint J x = 0 := hi (by rw [map_zero]; exact hx)
    have he : (fun y : L => inner ℝ y x) = fun _ => (0 : ℝ) := by
      apply hd.equalizer (continuous_id.inner continuous_const) continuous_const
      funext y
      simp only [Function.comp_apply, id_eq, ← adjoint_inner_right, hz, inner_zero_right]
    exact (inner_self_eq_zero.mp (congrFun he x) : x = 0)
  obtain ⟨I, hI, e, a, ho, ha, hspan, _, _, _, hf⟩ :=
    selfAdjoint_expansion ℝ L T hs
      ((ExpandedFA.Compactness.compact_iff_isCompactOperator T.toLinearMap).mpr hc)
  rw [hker, Submodule.bot_orthogonal_eq_top] at hspan
  have heig (i : I) : J (adjoint J (e i)) = a i • e i := (ha i).2
  have hp (i : I) : 0 < a i := by
    have h : 0 ≤ inner ℝ (adjoint J (e i)) (adjoint J (e i)) := real_inner_self_nonneg
    rw [adjoint_inner_left, heig, inner_smul_right, real_inner_self_eq_norm_sq,
      ho.norm_eq_one i, one_pow, mul_one] at h
    exact lt_of_le_of_ne h (ha i).1.symm
  let u := fun i => (a i)⁻¹ • adjoint J (e i)
  have hu (i : I) : J (u i) = e i := by
    simp only [u, map_smul, heig, inv_smul_smul₀ (hp i).ne']
  have hw (i : I) (v : H) : inner ℝ (u i) v = (a i)⁻¹ * inner ℝ (e i) (J v) := by
    rw [show u i = _ from rfl, real_inner_smul_left, adjoint_inner_left]
  have he : J ∘ u = e := funext hu
  refine ⟨I, hI, u, fun i => (a i)⁻¹ - c, he.symm ▸ ho, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [he]
  · rw [← Submodule.orthogonal_orthogonal_eq_closure]
    suffices h : (Submodule.span ℝ (range u)).orthogonal = ⊥ by
      rw [h, Submodule.bot_orthogonal_eq_top]
    apply eq_bot_iff.mpr
    intro v hv
    have hj : J v ∈ (Submodule.span ℝ (range e)).orthogonal := by
      apply (orthogonal_span_range_iff e _).mpr
      intro i
      have h := hv (u i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [hw] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (hp i).ne')
    rw [← Submodule.orthogonal_closure, hspan, Submodule.top_orthogonal_eq_bot] at hj
    exact hi (by rw [map_zero]; exact hj)
  · intro i j hij
    rw [hw, hu, ho.2 hij, mul_zero]
  · intro i
    constructor
    · exact neg_lt_sub_iff_lt_add.mpr (by simpa using inv_pos.mpr (hp i))
    · intro v
      rw [hw, hu, sub_mul]
  · intro R
    apply (hf (|R+c| + 1)⁻¹ (by positivity)).subset
    intro i hi'
    change (a i)⁻¹ - c ≤ R at hi'
    change _ ≤ |a i|
    rw [abs_of_pos (hp i), inv_le_comm₀ (by positivity) (hp i)]
    linarith [le_abs_self (R+c)]

open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A Green identity on the core rules out a nonzero vector in the
completion whose image in L² vanishes. -/
theorem injective_completion (j : E →L[ℝ] L)
    (h : ∀ x : E, ∃ w : L, ∀ y, inner ℝ x y = inner ℝ w (j y)) :
    Function.Injective j.fromCompletion := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have ha (x : E) : inner ℝ (x : Completion E) y = 0 := by
    obtain ⟨w, hw⟩ := h x
    have he : (fun z : Completion E => inner ℝ (x : Completion E) z) =
        fun z => inner ℝ w (j.fromCompletion z) := by
      apply Completion.denseRange_coe.equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner j.fromCompletion.continuous)
      funext t
      simpa only [Function.comp_apply, id_eq, Completion.inner_coe,
        fromCompletion_apply_coe] using hw t
    simpa [hy] using congrFun he y
  have he : (fun z : Completion E => inner ℝ z y) = fun _ => (0 : ℝ) := by
    apply Completion.denseRange_coe.equalizer (continuous_id.inner continuous_const) continuous_const
    exact funext ha
  exact inner_self_eq_zero.mp (congrFun he y)

theorem compact_completion (j : E →L[ℝ] L) (hk : IsCompactOperator j) :
    IsCompactOperator j.fromCompletion := by
  obtain ⟨K, hc, hK⟩ := hk.image_ball_subset_compact 1
  apply (isCompactOperator_iff_image_ball_subset_compact _ zero_lt_one).mpr
  refine ⟨K, hc, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hclosed : IsClosed {z : Completion E | z ∈ Metric.ball (0 : Completion E) 1 →
      j.fromCompletion z ∈ K} := by
    rw [show {z : Completion E | z ∈ Metric.ball (0 : Completion E) 1 →
        j.fromCompletion z ∈ K} = (Metric.ball (0 : Completion E) 1)ᶜ ∪
          j.fromCompletion ⁻¹' K by ext; simp [imp_iff_not_or]]
    exact Metric.isOpen_ball.isClosed_compl.union (hc.isClosed.preimage j.fromCompletion.continuous)
  refine Completion.induction_on y hclosed ?_ hy
  intro x hx
  change j.fromCompletion (x : Completion E) ∈ K
  rw [fromCompletion_apply_coe]
  apply hK
  exact ⟨x, by simpa only [Metric.mem_ball, dist_zero_right, Completion.norm_coe] using hx, rfl⟩

attribute [local instance] baseMeas

theorem spectrum_of_core {M : Manifold} (g : RiemannianMetric M) (μ : Measure M)
    (V : M → ℝ) (c : ℝ) (j : E →L[ℝ] Lp ℝ 2 μ) (lift : Core M → E)
    (hl : Function.Surjective lift) (hd : DenseRange j) (hk : IsCompactOperator j)
    (hparts : ∀ x, ∃ w : Lp ℝ 2 μ, ∀ y, inner ℝ x y = inner ℝ w (j y))
    (ha : ∀ f, ⇑(j (lift f)) =ᵐ[μ] f.val)
    (hb : ∀ f h, inner ℝ (lift f) (lift h) =
      ∫ x, g.g x (Geometry.gradient g f.val x) (Geometry.gradient g h.val x) +
        (V x + c) * f.val x * h.val x ∂μ)
    (hn : ∃ C : ℝ, 0 < C ∧ ∀ f,
      let A := ∫ x, g.g x (Geometry.gradient g f.val x) (Geometry.gradient g f.val x) +
        (f.val x)^2 ∂μ
      A ≤ ‖lift f‖^2 ∧ ‖lift f‖^2 ≤ C * A) :
    Realization g μ V c j.fromCompletion ∧ Expansion j.fromCompletion c := by
  have hi := injective_completion j hparts
  have hc := compact_completion j hk
  have hdc : DenseRange j.fromCompletion := by
    apply Dense.mono _ hd
    rintro _ ⟨x, rfl⟩
    exact ⟨x, j.fromCompletion_apply_coe x⟩
  refine ⟨⟨hi, hdc, hc, fun f => (lift f : Completion E), ?_, ?_, ?_, ?_⟩,
    expansion_of_embedding _ hi hdc hc c⟩
  · exact Completion.denseRange_coe.comp hl.denseRange (Completion.continuous_coe E)
  · simpa only [fromCompletion_apply_coe] using ha
  · simpa only [Completion.inner_coe] using hb
  · simpa only [Completion.norm_coe] using hn

def tests (M : Manifold) : Submodule ℝ (M → ℝ) where
  carrier := {f | ScalarOn M univ f ∧ tsupport f ⊆ M.model.interior M}
  zero_mem' := ⟨contMDiffOn_const, by simp⟩
  add_mem' := fun {f h} hf hh => ⟨ContMDiffOn.add hf.1 hh.1,
    (tsupport_add f h).trans (union_subset hf.2 hh.2)⟩
  smul_mem' := fun a f hf => ⟨(contDiff_const.mul contDiff_id : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => a * x)).contMDiff.comp_contMDiffOn hf.1,
    (tsupport_smul_subset_right (fun _ => a) f).trans hf.2⟩

variable {M : Manifold}
def energy (g : RiemannianMetric M) (μ : Measure M) (V : M → ℝ) (c : ℝ)
    (f h : tests M) : ℝ :=
  ∫ x, g.g x (Geometry.gradient g f.val x) (Geometry.gradient g h.val x) +
    (V x + c) * f.val x * h.val x ∂μ

def sizeSq (g : RiemannianMetric M) (μ : Measure M) (f : tests M) : ℝ :=
  ∫ x, g.g x (Geometry.gradient g f.val x) (Geometry.gradient g f.val x) +
    (f.val x)^2 ∂μ

theorem energy_symm (g : RiemannianMetric M) (μ : Measure M) (V : M → ℝ) (c : ℝ)
    (f h : tests M) : energy g μ V c f h = energy g μ V c h f := by
  apply integral_congr_ae
  filter_upwards with x
  rw [g.symm, mul_right_comm]

set_option maxHeartbeats 800000 in
theorem spectrum_of_estimates (g : RiemannianMetric M) (μ : Measure M)
    (V : M → ℝ) (c : ℝ) (j : tests M →ₗ[ℝ] Lp ℝ 2 μ)
    (hi : Function.Injective j) (hd : DenseRange j)
    (hk : ∃ K : Set (Lp ℝ 2 μ), IsCompact K ∧ ∀ f, sizeSq g μ f ≤ 1 → j f ∈ K)
    (hparts : ∀ x, ∃ w : Lp ℝ 2 μ, ∀ y, energy g μ V c x y = inner ℝ w (j y))
    (ha : ∀ f, ⇑(j f) =ᵐ[μ] f.val)
    (hb : ∀ f, ‖j f‖ ^ 2 ≤ sizeSq g μ f)
    (hn : ∃ C : ℝ, 0 < C ∧ ∀ f,
      sizeSq g μ f ≤ energy g μ V c f f ∧ energy g μ V c f f ≤ C * sizeSq g μ f) :
    ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
      (_ : CompleteSpace D) (J : D →L[ℝ] Lp ℝ 2 μ),
      Realization g μ V c J ∧ Expansion J c := by
  obtain ⟨C, hC, hN⟩ := hn
  have hle (f) := (hb f).trans (hN f).1
  let q : InnerProductSpace.Core ℝ (tests M) := {
    inner := energy g μ V c
    conj_inner_symm := fun x y => energy_symm g μ V c y x
    re_inner_nonneg := fun x => (sq_nonneg _).trans (hle x)
    add_left := by
      intro x y z
      obtain ⟨w, hw⟩ := hparts z
      rw [energy_symm _ _ _ _ (x+y), energy_symm _ _ _ _ x z,
        energy_symm _ _ _ _ y z, hw, hw, hw, map_add, inner_add_right]
    smul_left := by
      intro x y r
      obtain ⟨w, hw⟩ := hparts y
      rw [energy_symm _ _ _ _ (r • x), energy_symm _ _ _ _ x y, hw, hw,
        map_smul, inner_smul_right]
      rfl
    definite := by
      intro x hx
      apply hi
      rw [map_zero, ← norm_eq_zero]
      have h := hle x
      rw [hx] at h
      nlinarith }
  let : NormedAddCommGroup (tests M) := q.toNormedAddCommGroup
  let : InnerProductSpace ℝ (tests M) := InnerProductSpace.ofCore q.toCore
  let : UniformSpace (tests M) := PseudoMetricSpace.toUniformSpace
  let : TopologicalSpace (tests M) := UniformSpace.toTopologicalSpace
  have eq (x : tests M) : energy g μ V c x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  let J := j.mkContinuous 1 (by
    intro x
    rw [one_mul]
    have h := hle x
    rw [eq] at h
    nlinarith [norm_nonneg x])
  have hc : IsCompactOperator J := by
    obtain ⟨K, hK, hsub⟩ := hk
    apply (isCompactOperator_iff_image_ball_subset_compact J.toLinearMap zero_lt_one).mpr
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    apply hsub
    apply (hN x).1.trans
    rw [eq]
    rw [Metric.mem_ball, dist_zero_right] at hx
    nlinarith [norm_nonneg x]
  refine ⟨Completion (tests M), inferInstance, inferInstance, inferInstance, J.fromCompletion,
    spectrum_of_core g μ V c J (fun f => f) (fun x => ⟨x,rfl⟩) hd hc hparts ha
      (fun _ _ => rfl) ⟨C, hC, ?_⟩⟩
  intro f
  have hh := hN (show tests M from f)
  rw [eq] at hh
  exact hh

theorem energy_bounds (g : RiemannianMetric M) (μ : Measure M) (V : M → ℝ)
    (B c : ℝ) (hB : 0 ≤ B) (hv : ∀ x, |V x| ≤ B) (hc : B + 1 < c)
    (f : tests M)
    (hgrad : Integrable (fun x => g.g x (Geometry.gradient g f.val x)
      (Geometry.gradient g f.val x)) μ)
    (hsq : Integrable (fun x => (f.val x)^2) μ)
    (hpot : Integrable (fun x => (V x + c) * f.val x * f.val x) μ) :
    (∫ x, (f.val x)^2 ∂μ) ≤ sizeSq g μ f ∧
    sizeSq g μ f ≤ energy g μ V c f f ∧ energy g μ V c f f ≤ (B+c) * sizeSq g μ f := by
  have hpos (x : M) (v : Tangent M x) : 0 ≤ g.g x v v := by
    by_cases h : v = 0
    · simp [h]
    · exact (g.positive x v h).le
  unfold sizeSq energy
  refine ⟨integral_mono hsq (hgrad.add hsq) ?_, integral_mono (hgrad.add hsq)
    (hgrad.add hpot) ?_, ?_⟩
  · intro x
    exact le_add_of_nonneg_left (hpos x _)
  · intro x
    apply add_le_add_right
    rw [mul_assoc, ← sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [(abs_le.mp (hv x)).1])
  · rw [← integral_const_mul]
    apply integral_mono (hgrad.add hpot) ((hgrad.add hsq).const_mul _)
    intro x
    simp only [Pi.add_apply, mul_add]
    apply add_le_add
    · exact le_mul_of_one_le_left (hpos x _) (by linarith)
    · rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hv x)).2]) (sq_nonneg _)

variable [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]
local instance borelSpace : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
theorem test_continuous (f : tests M) : Continuous f.val :=
  continuousOn_univ.mp (ContMDiffOn.continuousOn f.property.1)

theorem test_mem (f : tests M) : MemLp f.val 2 μ :=
  (test_continuous f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def includeTest : tests M →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (test_mem μ f).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem includeTest_ae (f : tests M) : ⇑(includeTest μ f) =ᵐ[μ] f.val :=
  (test_mem μ f).coeFn_toLp

theorem includeTest_injective [μ.IsOpenPosMeasure] : Function.Injective (includeTest μ) := by
  intro f h he
  apply Subtype.ext
  apply Measure.eq_of_ae_eq (μ := μ) _ (test_continuous f) (test_continuous h)
  exact (includeTest_ae μ f).symm.trans (by rw [he]; exact includeTest_ae μ h)

theorem includeTest_sq (f : tests M) :
    ‖includeTest μ f‖ ^ 2 = ∫ x, (f.val x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [includeTest_ae μ f] with x hx
  simp [hx, sq]

theorem spectrum_of_geometric_inputs [μ.IsOpenPosMeasure] (g : RiemannianMetric M)
    (V : M → ℝ) (hs : ScalarOn M univ V) (B c : ℝ) (hB : 0 ≤ B)
    (hv : ∀ x, |V x| ≤ B) (hc : B + 1 < c)
    (hd : DenseRange (includeTest μ))
    (hk : ∃ K : Set (Lp ℝ 2 μ), IsCompact K ∧
      ∀ f, sizeSq g μ f ≤ 1 → includeTest μ f ∈ K)
    (hparts : ∀ x, ∃ w : Lp ℝ 2 μ, ∀ y, energy g μ V c x y = inner ℝ w (includeTest μ y))
    (hgrad : ∀ f : tests M, Integrable (fun x => g.g x (Geometry.gradient g f.val x)
      (Geometry.gradient g f.val x)) μ) :
    ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
      (_ : CompleteSpace D) (J : D →L[ℝ] Lp ℝ 2 μ),
      Realization g μ V c J ∧ Expansion J c := by
  have hb (f : tests M) := energy_bounds g μ V B c hB hv hc f (hgrad f)
    (test_mem μ f).integrable_sq (by
      have hv' : Continuous V := continuousOn_univ.mp hs.continuousOn
      exact (((hv'.add continuous_const).mul (test_continuous f)).mul
        (test_continuous f)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  apply spectrum_of_estimates g μ V c (includeTest μ) (includeTest_injective μ) hd hk hparts
    (includeTest_ae μ)
  · intro f
    rw [includeTest_sq]
    exact (hb f).1
  · exact ⟨B+c, by linarith, fun f => (hb f).2⟩

end IndexGeometry.GEO12.Dirichlet

namespace IndexGeometry.GEO12.Dirichlet
open Sobolev Filter
open scoped ENNReal ContDiff Topology
attribute [local instance] baseMeas borelSpace
variable {M : Manifold} {d : PositiveDensity M} (ν : DensityMeasure d)

theorem chart_meas (a : M) : MeasurableSet (chart a).target := by
  unfold chart
  rw [extChartAt_target]
  exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
    M.model.isClosed_range.measurableSet

theorem chart_measure (a : M) {S : Set (X M)} (hs : MeasurableSet S) :
    ν.μ ((chart a) ⁻¹' S ∩ (chart a).source) =
      ∫⁻ y in S, ENNReal.ofReal (rho d a ((chart a).symm y))
        ∂(volume.restrict (chart a).target) := by
  have hm := (continuousOn_extChartAt (I := M.model) a).aemeasurable
    (μ := ν.μ) (isOpen_extChartAt_source a).measurableSet
  have h := congrArg (fun m => m S) (ν.formula a)
  rwa [Measure.map_apply_of_aemeasurable hm hs, Measure.restrict_apply'
    (isOpen_extChartAt_source a).measurableSet, withDensity_apply _ hs] at h

theorem volume_finite [CompactSpace M] : IsFiniteMeasure ν.μ := by
  have : IsLocallyFiniteMeasure ν.μ := by
    constructor
    intro a
    obtain ⟨K,hK,hs,hc⟩ := local_compact_nhds
      ((isOpen_extChartAt_source (I := M.model) a).mem_nhds (mem_extChartAt_source a))
    let S := chart a '' K
    have hS : IsCompact S := hc.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)
    have ht : S ⊆ (chart a).target := image_subset_iff.mpr fun x hx =>
      (chart a).map_source (hs hx)
    refine ⟨K, hK, lt_of_le_of_lt (measure_mono
      (show K ⊆ (chart a) ⁻¹' S ∩ (chart a).source from
        fun x hx => ⟨mem_image_of_mem _ hx, hs hx⟩)) ?_⟩
    rw [chart_measure ν a hS.measurableSet, Measure.restrict_restrict hS.measurableSet,
      inter_eq_left.mpr ht]
    have hcont := (WeakEmbedding.rho_smooth d a).continuousOn.comp
      (continuousOn_extChartAt_symm a) (chart a).mapsTo_symm
    have hi := (hcont.mono ht).integrableOn_compact hS (μ := volume)
    exact lt_of_le_of_lt (lintegral_mono (fun y => Real.ofReal_le_enorm _)) hi.2
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem volume_positive : ν.μ.IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨a,ha⟩ hz
  let c := chart a
  have ht : c a ∈ c.target := mem_extChartAt_target a
  have hs : c.symm ⁻¹' U ∈ 𝓝 (c a) :=
    (continuousAt_extChartAt_symm'' ht).preimage_mem_nhds
      (ho.mem_nhds (by rw [c.left_inv (mem_extChartAt_source a)]; exact ha))
  obtain ⟨V,hV,hvo,hva⟩ := mem_nhds_iff.mp hs
  obtain ⟨y,hy,hyt⟩ := mem_closure_iff_nhds.mp (extChartAt_target_subset_closure_interior ht)
    V (hvo.mem_nhds hva)
  have hzero : (Measure.map c (ν.μ.restrict c.source)) V = 0 := by
    have hm : AEMeasurable c (ν.μ.restrict c.source) :=
      (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
    rw [Measure.map_apply_of_aemeasurable hm hvo.measurableSet,
      Measure.restrict_apply' (isOpen_extChartAt_source a).measurableSet]
    apply measure_mono_null _ hz
    rintro x ⟨hx,hsx⟩
    have := hV hx
    rwa [mem_preimage, c.left_inv hsx] at this
  rw [ν.formula a] at hzero
  have hr : volume.restrict c.target ≪ Measure.map c (ν.μ.restrict c.source) := by
    rw [ν.formula a]
    apply withDensity_absolutelyContinuous'
    · apply ContinuousOn.aemeasurable _ (chart_meas a)
      exact ENNReal.continuous_ofReal.comp_continuousOn
        ((WeakEmbedding.rho_smooth d a).continuousOn.comp (continuousOn_extChartAt_symm a)
          c.mapsTo_symm)
    · filter_upwards [ae_restrict_mem (chart_meas a)] with z hz'
      exact (ENNReal.ofReal_pos.mpr (WeakEmbedding.rho_positive d a _ (c.map_target hz'))).ne'
  rw [ν.formula a] at hr
  have hn := hr hzero
  rw [Measure.restrict_apply hvo.measurableSet] at hn
  exact (hvo.inter isOpen_interior).measure_ne_zero volume ⟨y,hy,hyt⟩
    (measure_mono_null (inter_subset_inter_right _ interior_subset) hn)

/-- In each extended chart the boundary is carried into the null
frontier of the convex range of the model. -/
theorem volume_interior [CompactSpace M] : ∀ᵐ x ∂ν.μ, x ∈ M.model.interior M := by
  rw [ae_iff]
  change ν.μ (M.model.interior M)ᶜ = 0
  rw [ModelWithCorners.compl_interior]
  apply (M.model.isClosed_boundary (n := ∞) (M := M) (by simp)).isCompact.measure_zero_of_nhdsWithin
  intro a _
  refine ⟨(chart a).source ∩ M.model.boundary M,
    by rw [inter_comm]; exact inter_mem_nhdsWithin _ ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a)), ?_⟩
  have hsub : (chart a).source ∩ M.model.boundary M ⊆
      (chart a) ⁻¹' frontier (range M.model) ∩ (chart a).source := by
    rintro x ⟨hx,hb⟩
    refine ⟨⟨subset_closure (extChartAt_target_subset_range _ ((chart a).map_source hx)), ?_⟩,hx⟩
    intro h
    have hs : x ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) a).source := by
      rw [← extChartAt_source M.model]
      exact hx
    apply (M.model.isBoundaryPoint_iff_not_isInteriorPoint x).mp hb
    apply (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ a) hs).mpr
    exact (chartAt _ a).mem_interior_extend_target ((chartAt _ a).map_source hs) h
  apply measure_mono_null hsub
  rw [chart_measure ν a isClosed_frontier.measurableSet, Measure.restrict_restrict
    isClosed_frontier.measurableSet, Measure.restrict_eq_zero.mpr
      (measure_mono_null inter_subset_left (M.model.convex_range.addHaar_frontier volume))]
  simp

theorem dense_tests [CompactSpace M] [IsFiniteMeasure ν.μ] :
    DenseRange (includeTest ν.μ) := by
  let S := LinearMap.range (includeTest ν.μ)
  have ho : S.orthogonal = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    have hU : IsOpen (M.model.interior M) := M.model.isOpen_interior (n := ∞) (by simp)
    have hf : LocallyIntegrableOn (⇑u) (M.model.interior M) ν.μ :=
      ((Lp.memLp u).integrable (by norm_num)).integrableOn.locallyIntegrableOn
    have hzero : ∀ᵐ x ∂ν.μ, x ∈ M.model.interior M → u x = 0 := by
      apply hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero M.model hf
      intro f hs _ ht
      let t : tests M := ⟨f,hs.contMDiffOn,ht⟩
      have h := hu (includeTest ν.μ t) ⟨t,rfl⟩
      rw [L2.inner_def] at h
      refine Eq.trans (integral_congr_ae ?_) h
      filter_upwards [includeTest_ae ν.μ t] with x hx
      simp [hx, t, mul_comm]
    change u = 0
    apply Lp.ext
    filter_upwards [hzero, volume_interior ν, Lp.coeFn_zero ℝ 2 ν.μ] with x hx hi hz
    exact (hx hi).trans hz.symm
  have he : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ho, Submodule.bot_orthogonal_eq_top]
  intro u
  change u ∈ S.topologicalClosure
  rw [he]
  trivial

end IndexGeometry.GEO12.Dirichlet

namespace IndexGeometry.GEO12.Dirichlet
open Geometry WeakEmbedding
open scoped ContDiff Topology
variable {M : Manifold}

theorem gram_positive (g : RiemannianMetric M) (x : M) (b : Frame M x) :
    (gram g x b).PosDef :=
  SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x) (g.positive x) b

def solve (g : RiemannianMetric M) (x : M) (b : Frame M x)
    (f : M → ℝ) : Tangent M x :=
  ∑ i, (((gram g x b)⁻¹).mulVec (fun j => Geometry.d f x (b j)) i) • b i

theorem solve_eq (g : RiemannianMetric M) (x : M) (b : Frame M x)
    (f : M → ℝ) (v : Tangent M x) :
    g.g x v (solve g x b f) = Geometry.d f x v := by
  let A := gram g x b
  let t := fun j => Geometry.d f x (b j)
  have h : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (gram_positive g x b).det_pos.ne')
  have he (i) : g.g x (b i) (solve g x b f) = Geometry.d f x (b i) := by
    have hl := congrFun (congrArg (fun B : Matrix _ _ ℝ => B.mulVec t) h) i
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hl
    unfold solve
    simp only [map_sum, map_smul, smul_eq_mul]
    conv_lhs => arg 2; ext j; rw [mul_comm]
    exact hl
  rw [← b.sum_repr v]
  simp only [Geometry.d, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (he i)

theorem gradient_pair (g : RiemannianMetric M) (f : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x v (gradient g f x) = Geometry.d f x v := by
  have he : gradient g f x = solve g x (basis x) f := by
    simp only [Geometry.gradient, sharp, solve, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [he, solve_eq]

theorem gradient_solve (g : RiemannianMetric M) (f : M → ℝ) (x : M) (b : Frame M x) :
    gradient g f x = solve g x b f := by
  by_contra h
  have hp := g.positive x _ (sub_ne_zero.mpr h)
  rw [map_sub, gradient_pair, solve_eq, sub_self] at hp
  exact lt_irrefl _ hp

theorem scalar_derivative_smooth (f : M → ℝ) (hf : ScalarOn M univ f) {U : Set M} {Y : TangentField M}
    (hY : VectorFieldOn M U Y) : ScalarOn M U (fun x => Geometry.d f x (Y x)) := by
  have ht := (contMDiffOn_univ.mp hf).contMDiff_tangentMap
    (m := ∞) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ
    (modelWithCornersSelf ℝ ℝ)).comp ht).comp_contMDiffOn hY

theorem differential_smooth (f : tests M) {U : Set M} {Y : TangentField M}
    (hY : VectorFieldOn M U Y) : ScalarOn M U (fun x => Geometry.d f.val x (Y x)) :=
  scalar_derivative_smooth f.val f.property.1 hY

private theorem smul_real {U : Set M} {p q : M → ℝ}
    (hp : ScalarOn M U p) (hq : ScalarOn M U q) : ScalarOn M U (fun x => p x * q x) := by
  have hm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  exact hm.contMDiff.comp_contMDiffOn (hp.prodMk_space hq)

private theorem smooth_prod {I : Type} (s : Finset I) {U : Set M}
    (p : I → M → ℝ) (hp : ∀ i, ScalarOn M U (p i)) :
    ScalarOn M U (fun x => ∏ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contMDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact smul_real (hp i) ih

theorem smooth_det {U : Set M} (A : M → Matrix (Fin M.dim) (Fin M.dim) ℝ)
    (ha : ∀ i j, ScalarOn M U (fun x => A x i j)) :
    ScalarOn M U (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  apply contMDiffOn_finsetSum
  intro σ _
  apply smul_real contMDiffOn_const
  exact smooth_prod _ (fun i x => A x (σ i) i) (fun i => ha _ _)

theorem smooth_inverse {U : Set M} (A : M → Matrix (Fin M.dim) (Fin M.dim) ℝ)
    (ha : ∀ i j, ScalarOn M U (fun x => A x i j)) (hn : ∀ x ∈ U, (A x).det ≠ 0)
    (i j : Fin M.dim) : ScalarOn M U (fun x => (A x)⁻¹ i j) := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  apply smul_real
  · exact ContMDiffOn.inv₀ (smooth_det A ha) hn
  apply smooth_det
  intro k l
  by_cases h : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contMDiffOn_const
  · simp only [Matrix.updateRow_ne h]
    exact ha k l

theorem pairing_smooth (g : RiemannianMetric M) (f h : tests M) (a : M) :
    ScalarOn M (Sobolev.chart a).source (fun x =>
      g.g x (Geometry.gradient g f.val x) (Geometry.gradient g h.val x)) := by
  let b := coordinateFrame a
  let A := fun x => gram g x (b x)
  have hm (i j) : ScalarOn M (Sobolev.chart a).source (fun x => A x i j) :=
    g.smooth _ (isOpen_extChartAt_source a) _ _ (coordinateFrame_smooth a i)
      (coordinateFrame_smooth a j)
  have hd (p : tests M) (i) : ScalarOn M (Sobolev.chart a).source
      (fun x => Geometry.d p.val x (b x i)) :=
    differential_smooth p (coordinateFrame_smooth a i)
  have hs : ScalarOn M (Sobolev.chart a).source (fun x =>
      ∑ i, (∑ j, (A x)⁻¹ i j * Geometry.d f.val x (b x j)) * Geometry.d h.val x (b x i)) := by
    apply contMDiffOn_finsetSum
    intro i _
    apply smul_real _ (hd h i)
    apply contMDiffOn_finsetSum
    intro j _
    exact smul_real (smooth_inverse A hm (fun x _ => (gram_positive g x _).det_pos.ne') i j)
      (hd f j)
  apply hs.congr
  intro x _
  rw [gradient_pair, gradient_solve g f.val x (b x)]
  simp only [Geometry.d, solve, map_sum, map_smul, Matrix.mulVec, dotProduct, A]
  rfl

theorem pairing_continuous (g : RiemannianMetric M) (f h : tests M) :
    Continuous (fun x => g.g x (Geometry.gradient g f.val x) (Geometry.gradient g h.val x)) :=
  continuous_iff_continuousAt.mpr fun a => (pairing_smooth g f h a).continuousOn.continuousAt
    (extChartAt_source_mem_nhds a)

end IndexGeometry.GEO12.Dirichlet

open scoped Manifold
namespace IndexGeometry.GEO12.Dirichlet
open Sobolev WeakEmbedding Filter Bundle
open scoped ContDiff Topology ENNReal
attribute [local instance] baseMeas borelSpace
variable {M : Manifold} {d : PositiveDensity M}

theorem frame_image (a x : M) (hx : x ∈ (chart a).source) (i : Fin M.dim) :
    Geometry.components a x (coordinateFrame a x i) = Pi.basisFun ℝ (Fin M.dim) i := by
  classical
  let e := trivializationAt (X M) (TangentSpace M.model) a
  have he : x ∈ e.baseSet := by rwa [chart, extChartAt_source] at hx
  have hm := mdifferentiableAt_extChartAt (I := M.model) (x := a) (y := x) (by rw [← extChartAt_source M.model]; exact hx)
  unfold Geometry.components
  rw [mfderiv, ite_eq_left hm]
  change e.linearEquivAt (R := ℝ) x he (coordinateFrame a x i) = _
  unfold coordinateFrame
  dsimp only
  erw [dite_eq_left he, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

theorem chart_derivative (a : M) (h : tests M) (i : Fin M.dim) {y : X M}
    (hy : y ∈ interior (chart a).target) :
    fderiv ℝ (h.val ∘ (chart a).symm) y (Pi.basisFun ℝ (Fin M.dim) i) =
      Geometry.d h.val ((chart a).symm y) (coordinateFrame a ((chart a).symm y) i) := by
  let c := chart a
  let x := c.symm y
  let H := h.val ∘ c.symm
  have hx : x ∈ c.source := c.map_target (interior_subset hy)
  have he : c x = y := c.right_inv (interior_subset hy)
  have hd : ContMDiffOn (modelWithCornersSelf ℝ (X M)) (modelWithCornersSelf ℝ ℝ) ∞ H c.target :=
    (contMDiffOn_univ.mp h.property.1).comp_contMDiffOn (contMDiffOn_extChartAt_symm a)
  have hh := (hd.contMDiffAt (mem_interior_iff_mem_nhds.mp
    (show c x ∈ interior c.target by rwa [he]))).mdifferentiableAt (by simp)
  have hc : H ∘ c =ᶠ[𝓝 x] h.val := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hx] with z hz
    simp only [H,Function.comp_apply,c.left_inv hz]
  have eq := mfderiv_comp_apply x hh (mdifferentiableAt_extChartAt (I := M.model) (x := a) (y := x) (by rw [← extChartAt_source M.model]; exact hx))
    (coordinateFrame a x i)
  rw [hc.mfderiv_eq, mfderiv_eq_fderiv] at eq
  change Geometry.d h.val x (coordinateFrame a x i) =
    fderiv ℝ H (c x) (Geometry.components a x (coordinateFrame a x i)) at eq
  rw [frame_image a x hx, he] at eq
  exact eq.symm

theorem chart_integral (ν : DensityMeasure d) (a : M) {F : M → ℝ} (hf : Continuous F)
    (hs : Function.support F ⊆ (chart a).source) :
    (∫ x, F x ∂ν.μ) = ∫ y in (chart a).target,
      rho d a ((chart a).symm y) * F ((chart a).symm y) := by
  let c := chart a
  let H := F ∘ c.symm
  have hm : AEMeasurable c (ν.μ.restrict c.source) :=
    (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  have hH : AEStronglyMeasurable H (Measure.map c (ν.μ.restrict c.source)) := by
    rw [ν.formula a]
    exact ((hf.comp_continuousOn (continuousOn_extChartAt_symm a)).aestronglyMeasurable
      (chart_meas a)).mono_ac (withDensity_absolutelyContinuous _ _)
  have he : H ∘ c =ᵐ[ν.μ.restrict c.source] F := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source a).measurableSet] with x hx
    simp only [H, Function.comp_apply, c.left_inv hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (Function.support_subset_iff'.mp hs),
    ← integral_congr_ae he]
  refine (integral_map hm hH).symm.trans ?_
  rw [ν.formula a]
  have hr : AEMeasurable (fun y => ENNReal.ofReal (rho d a (c.symm y))) (volume.restrict c.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((rho_smooth d a).continuousOn.comp (continuousOn_extChartAt_symm a)
        c.mapsTo_symm)).aemeasurable (chart_meas a)
  refine (integral_withDensity_eq_integral_toReal_smul₀ hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) H).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (chart_meas a)] with y hy
  rw [ENNReal.toReal_ofReal (rho_positive d a _ (c.map_target hy)).le]
  rfl

open scoped Classical in
def localize (a : M) (q : M → ℝ) : X M → ℝ :=
  (chart a).target.indicator (q ∘ (chart a).symm)

theorem localize_support [CompactSpace M] (a : M) {q : M → ℝ}
    (hs : tsupport q ⊆ (chart a).source) :
    tsupport (localize a q) ⊆ chart a '' tsupport q := by
  apply closure_minimal _ ((isClosed_tsupport q).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt a).mono hs)).isClosed
  intro y hy
  have ht : y ∈ (chart a).target := by
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  exact ⟨(chart a).symm y, subset_tsupport q (fun hz => hy
    ((indicator_of_mem ht _).trans hz)), (chart a).right_inv ht⟩

theorem localize_smooth [CompactSpace M] (a : M) {q : M → ℝ}
    (hq : ScalarOn M (chart a).source q)
    (hs : tsupport q ⊆ (chart a).source ∩ M.model.interior M) :
    ContDiff ℝ ∞ (localize a q) ∧ HasCompactSupport (localize a q) ∧
    tsupport (localize a q) ⊆ interior (chart a).target := by
  have hs' := hs.trans inter_subset_left
  have hsub := localize_support a hs'
  have hi : tsupport (localize a q) ⊆ interior (chart a).target := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hsub hy
    exact (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ a) (by rw [← extChartAt_source M.model]; exact hs' hx)).mp (hs hx).2
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, ((isClosed_tsupport q).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt a).mono hs')).of_isClosed_subset (isClosed_tsupport _) hsub, hi⟩
  intro y
  by_cases hy : y ∈ tsupport (localize a q)
  · have hd := hq.comp (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a)
      (chart a).mapsTo_symm
    have ht := mem_interior_iff_mem_nhds.mp (hi hy)
    apply ((contMDiffOn_iff_contDiffOn.mp hd).contDiffAt ht).congr_of_eventuallyEq
    filter_upwards [ht] with z hz using indicator_of_mem hz _
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hy)

theorem local_parts (a : M) (h : tests M) {Q : X M → ℝ}
    (hq : ContDiff ℝ ∞ Q) (hc : HasCompactSupport Q)
    (ht : tsupport Q ⊆ interior (chart a).target) (i : Fin M.dim) :
    (∫ y in (chart a).target, Q y *
      Geometry.d h.val ((chart a).symm y) (coordinateFrame a ((chart a).symm y) i)) =
    -(∫ y in (chart a).target, fderiv ℝ Q y (Pi.basisFun ℝ (Fin M.dim) i) *
      h.val ((chart a).symm y)) := by
  let v := Pi.basisFun ℝ (Fin M.dim) i
  let H := h.val ∘ (chart a).symm
  have hd : ContDiffOn ℝ ∞ H (chart a).target := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_univ.mp h.property.1).comp_contMDiffOn (contMDiffOn_extChartAt_symm a))
  have hh := hd.continuousOn.mono (ht.trans interior_subset)
  have hD := ((hd.mono interior_subset).continuousOn_fderiv_of_isOpen
    isOpen_interior (by simp)).mono ht
  have hq' : Continuous (fun y => fderiv ℝ Q y v) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have h0 (y) (hy : y ∉ tsupport Q) : fderiv ℝ Q y v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hy]; rfl
  have hh' : ∀ y ∈ tsupport Q, DifferentiableAt ℝ H y :=
    fun y hy => (hd.contDiffAt (mem_interior_iff_mem_nhds.mp (ht hy))).differentiableAt (by simp)
  have hi : ∀ F : X M → ℝ, ContinuousOn F (tsupport Q) →
      (∀ y ∉ tsupport Q, F y = 0) → Integrable F volume :=
    fun F hf hz => (integrableOn_iff_integrable_of_support_subset
      (Function.support_subset_iff'.mpr hz)).mp (hf.integrableOn_compact hc)
  have hIB := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := Q) (g := H) (v := v)
    (hi _ (hq'.continuousOn.mul hh) (fun y hy => by rw [h0 y hy, zero_mul]))
    (hi _ (hq.continuous.continuousOn.mul (hD.clm_apply continuousOn_const))
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]))
    (hi _ (hq.continuous.continuousOn.mul hh)
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]))
    (fun y _ => hq.differentiable (by simp) y) hh'
  have hn (y) (hy : y ∉ (chart a).target) : y ∉ tsupport Q :=
    fun h => hy (interior_subset (ht h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (hn y hy), zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [show fderiv ℝ Q y (Pi.basisFun ℝ (Fin M.dim) i) = 0 from
        h0 y (hn y hy), zero_mul])]
  refine Eq.trans (integral_congr_ae ?_) hIB
  filter_upwards with y
  by_cases hy : y ∈ tsupport Q
  · exact congrArg (Q y * ·) (chart_derivative a h i (ht hy)).symm
  · simp [image_eq_zero_of_notMem_tsupport hy]

theorem continuous_of_local {U : Set M} (ho : IsOpen U) {f : M → ℝ}
    (hs : tsupport f ⊆ U) (hf : ContinuousOn f U) : Continuous f :=
  continuous_of_tsupport fun _ hx => hf.continuousAt (ho.mem_nhds (hs hx))

variable [CompactSpace M]

set_option maxHeartbeats 900000 in
theorem chart_parts (ν : DensityMeasure d) (a : M) (i : Fin M.dim) {q : M → ℝ}
    (hq : ScalarOn M (chart a).source q)
    (hs : tsupport q ⊆ (chart a).source ∩ M.model.interior M) :
    ∃ R : M → ℝ, Continuous R ∧ ∀ h : tests M,
      (∫ x, q x * Geometry.d h.val x (coordinateFrame a x i) ∂ν.μ) =
        ∫ x, R x * h.val x ∂ν.μ := by
  classical
  let c := chart a
  let v := Pi.basisFun ℝ (Fin M.dim) i
  let Q := localize a (fun x => rho d a x * q x)
  let D := fun y => fderiv ℝ Q y v
  let R := c.source.indicator (fun x => -D (c x) / rho d a x)
  have hq' : tsupport (fun x => rho d a x * q x) ⊆ tsupport q :=
    closure_mono (Function.support_mul_subset_right _ _)
  obtain ⟨hsQ,hcQ,htQ⟩ := localize_smooth a (smul_real (rho_smooth d a) hq) (hq'.trans hs)
  have hD : Continuous D := (hsQ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsR : tsupport R ⊆ tsupport q := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    have hx' : x ∈ c.source := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    have hz : c x ∈ tsupport Q := by
      by_contra hn
      apply hx
      simp only [R, indicator_of_mem hx', D, fderiv_of_notMem_tsupport ℝ hn,
        zero_apply, neg_zero, zero_div]
    obtain ⟨z,hz',he⟩ := localize_support a (hq'.trans (hs.trans inter_subset_left)) hz
    have hzx : z = x := c.injOn (hs (hq' hz')).1 hx' he
    exact hzx ▸ (hq' hz')
  have hcR : Continuous R := by
    apply continuous_of_local (isOpen_extChartAt_source a) (hsR.trans (hs.trans inter_subset_left))
    apply (((hD.comp_continuousOn (continuousOn_extChartAt a)).neg).div
      (rho_smooth d a).continuousOn (fun x hx => (rho_positive d a x hx).ne')).congr
    intro x hx
    exact indicator_of_mem hx _
  refine ⟨R,hcR,?_⟩
  intro h
  have hl : tsupport (fun x => q x * Geometry.d h.val x (coordinateFrame a x i)) ⊆ c.source :=
    (closure_mono (Function.support_mul_subset_left _ _)).trans (hs.trans inter_subset_left)
  have hcl := continuous_of_local (isOpen_extChartAt_source a) hl
    (hq.continuousOn.mul (differential_smooth h (coordinateFrame_smooth a i)).continuousOn)
  have hr : Function.support (fun x => R x * h.val x) ⊆ c.source :=
    (Function.support_mul_subset_left _ _).trans ((subset_tsupport R).trans
      (hsR.trans (hs.trans inter_subset_left)))
  rw [chart_integral ν a hcl ((subset_tsupport _).trans hl),
      chart_integral ν a (F := fun x => R x * h.val x) (hcR.mul (test_continuous h)) hr]
  refine Eq.trans (setIntegral_congr_fun (chart_meas a) ?_) ((local_parts a h hsQ hcQ htQ i).trans ?_)
  · intro y hy
    change _ = Q y * _
    rw [show Q y = rho d a (c.symm y) * q (c.symm y) from indicator_of_mem hy _, mul_assoc]
  · rw [← integral_neg]
    apply setIntegral_congr_fun (chart_meas a)
    intro y hy
    change -(D y * _) = rho d a (c.symm y) * (R (c.symm y) * _)
    rw [show R (c.symm y) = -D (c (c.symm y)) / rho d a (c.symm y) from
      indicator_of_mem (c.map_target hy) _, c.right_inv hy, ← mul_assoc,
      mul_div_cancel₀ _ (rho_positive d a _ (c.map_target hy)).ne', neg_mul]

theorem finite_partition (M : Manifold) [CompactSpace M] :
    ∃ (I : Type) (_ : Fintype I) (a : I → M) (χ : I → M → ℝ),
      (∀ i, ScalarOn M univ (χ i)) ∧ (∀ i, tsupport (χ i) ⊆ (chart (a i)).source) ∧
      ∀ x, ∑ i, χ i x = 1 := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun a : M => (chart a).source)
    (fun a => isOpen_extChartAt_source a)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun a : s => (chart a.val).source) (fun a => isOpen_extChartAt_source a.val)
    (by
      intro x hx
      obtain ⟨a,ha,hax⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨a,ha⟩,hax⟩)
  refine ⟨s,inferInstance,Subtype.val,fun i => p i,fun i => (p i).contMDiff.contMDiffOn,hp,?_⟩
  intro x
  simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one (mem_univ x)

def flux (g : RiemannianMetric M) (f : tests M) (a : M) (i : Fin M.dim) (x : M) :=
  ∑ j, (Geometry.gram g x (coordinateFrame a x))⁻¹ i j *
    Geometry.d f.val x (coordinateFrame a x j)

omit [CompactSpace M] in
theorem flux_smooth (g : RiemannianMetric M) (f : tests M) (a : M) (i : Fin M.dim) :
    ScalarOn M (chart a).source (flux g f a i) := by
  let A := fun x => Geometry.gram g x (coordinateFrame a x)
  have hm (i j) : ScalarOn M (chart a).source (fun x => A x i j) :=
    g.smooth _ (isOpen_extChartAt_source a) _ _ (coordinateFrame_smooth a i)
      (coordinateFrame_smooth a j)
  unfold flux
  apply contMDiffOn_finsetSum
  intro j _
  exact smul_real (smooth_inverse A hm (fun x _ => (gram_positive g x _).det_pos.ne') i j)
    (differential_smooth f (coordinateFrame_smooth a j))

omit [CompactSpace M] in
theorem flux_support (g : RiemannianMetric M) (f : tests M) (a : M) (i : Fin M.dim) :
    tsupport (flux g f a i) ⊆ M.model.interior M := by
  refine Subset.trans (closure_minimal ?_ (isClosed_tsupport _)) f.property.2
  intro x hx
  by_contra h
  apply hx
  have he : f.val =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp h
  have hz : mfderiv M.model 𝓘(ℝ, ℝ) f.val x = 0 := by
    rw [he.mfderiv_eq, mfderiv_const]; simp
  unfold flux
  apply Finset.sum_eq_zero
  intro j _
  rw [show Geometry.d f.val x (coordinateFrame a x j) = 0 by unfold Geometry.d; rw [hz]; rfl, mul_zero]

omit [CompactSpace M] in
theorem flux_pair (g : RiemannianMetric M) (f h : tests M) (a x : M) :
    g.g x (Geometry.gradient g f.val x) (Geometry.gradient g h.val x) =
      ∑ i, flux g f a i x * Geometry.d h.val x (coordinateFrame a x i) := by
  rw [gradient_pair, gradient_solve g f.val x (coordinateFrame a x)]
  simp only [solve, Geometry.d, map_sum, map_smul]
  rfl

variable (ν : DensityMeasure d) [IsFiniteMeasure ν.μ]

theorem int_of_cont {p : M → ℝ} (hp : Continuous p) : Integrable p ν.μ :=
  hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 900000 in
theorem cutoff_parts (g : RiemannianMetric M) (f : tests M) (a : M)
    (χ : M → ℝ) (hc : ScalarOn M univ χ) (ht : tsupport χ ⊆ (chart a).source) :
    ∃ R : M → ℝ, Continuous R ∧ ∀ h : tests M,
      (∫ x, χ x * g.g x (Geometry.gradient g f.val x) (Geometry.gradient g h.val x) ∂ν.μ) =
        ∫ x, R x * h.val x ∂ν.μ := by
  let q := fun (i : Fin M.dim) x => χ x * flux g f a i x
  have hq (i) : ScalarOn M (chart a).source (q i) :=
    smul_real (hc.mono (subset_univ _)) (flux_smooth g f a i)
  have hs (i) : tsupport (q i) ⊆ (chart a).source ∩ M.model.interior M :=
    subset_inter ((closure_mono (Function.support_mul_subset_left _ _)).trans ht)
      ((closure_mono (Function.support_mul_subset_right _ _)).trans (flux_support g f a i))
  choose R hr he using fun i => chart_parts ν a i (hq i) (hs i)
  refine ⟨fun x => ∑ i, R i x, continuous_finsetSum _ (fun i _ => hr i), ?_⟩
  intro h
  have hi (i) : Integrable (fun x => q i x * Geometry.d h.val x (coordinateFrame a x i)) ν.μ := by
    apply int_of_cont
    exact continuous_of_local (isOpen_extChartAt_source a)
      ((closure_mono (Function.support_mul_subset_left _ _)).trans
        ((hs i).trans inter_subset_left))
      ((hq i).continuousOn.mul (differential_smooth h (coordinateFrame_smooth a i)).continuousOn)
  simp_rw [flux_pair g f h a, Finset.mul_sum, ← mul_assoc, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _
    (fun i _ => int_of_cont ν (p := fun x => R i x * h.val x) ((hr i).mul (test_continuous h)))]
  exact Finset.sum_congr rfl fun i _ => he i h

/-- Integrate each localized flux against the coordinate derivative of
the second test. Its support stays away from both chart edges and the boundary. -/
theorem green_core (g : RiemannianMetric M) (f : tests M) :
    ∃ R : M → ℝ, Continuous R ∧ ∀ h : tests M,
      (∫ x, g.g x (Geometry.gradient g f.val x) (Geometry.gradient g h.val x) ∂ν.μ) =
        ∫ x, R x * h.val x ∂ν.μ := by
  obtain ⟨I,hI,a,χ,hχ,ht,hu⟩ := finite_partition M
  choose r hr he using fun i => cutoff_parts ν g f (a i) (χ i) (hχ i) (ht i)
  refine ⟨fun x => ∑ i, r i x, continuous_finsetSum _ (fun i _ => hr i), ?_⟩
  intro h
  let A := fun x => g.g x (Geometry.gradient g f.val x) (Geometry.gradient g h.val x)
  have hA : Continuous A := pairing_continuous g f h
  calc
    _ = ∫ x, ∑ i, χ i x * A x ∂ν.μ := by
      simp_rw [← Finset.sum_mul, hu, one_mul, A]
    _ = ∑ i, ∫ x, χ i x * A x ∂ν.μ :=
      integral_finsetSum _ fun i _ => int_of_cont ν
        ((continuousOn_univ.mp (hχ i).continuousOn).mul hA)
    _ = ∑ i, ∫ x, r i x * h.val x ∂ν.μ := Finset.sum_congr rfl fun i _ => he i h
    _ = _ := by
      simp_rw [Finset.sum_mul]
      exact (integral_finsetSum _ (fun i _ => int_of_cont ν
        (p := fun x => r i x * h.val x) ((hr i).mul (test_continuous h)))).symm

theorem energy_representative (g : RiemannianMetric M) (V : M → ℝ) (hs : ScalarOn M univ V)
    (c : ℝ) (f : tests M) :
    ∃ w : Lp ℝ 2 ν.μ, ∀ h, energy g ν.μ V c f h = inner ℝ w (includeTest ν.μ h) := by
  obtain ⟨R,hr,he⟩ := green_core ν g f
  let P := fun x => (V x + c) * f.val x
  have hp : Continuous P :=
    ((continuousOn_univ.mp hs.continuousOn).add continuous_const).mul (test_continuous f)
  have hw : MemLp (R + P) 2 ν.μ :=
    (hr.add hp).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hw.toLp _, ?_⟩
  intro h
  have hi := int_of_cont ν (p := fun x => P x * h.val x) (hp.mul (test_continuous h))
  unfold energy
  rw [integral_add (int_of_cont ν (pairing_continuous g f h)) hi, he,
    ← integral_add (int_of_cont ν (p := fun x => R x * h.val x) (hr.mul (test_continuous h))) hi,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp, includeTest_ae ν.μ h] with x hx hy
  simp [hx,hy,add_mul,mul_comm]

theorem spectrum_of_rellich (g : RiemannianMetric M) (V : M → ℝ) (hs : ScalarOn M univ V)
    (B c : ℝ) (hB : 0 ≤ B) (hv : ∀ x, |V x| ≤ B) (hc : B + 1 < c)
    (hk : ∃ K : Set (Lp ℝ 2 ν.μ), IsCompact K ∧
      ∀ f, sizeSq g ν.μ f ≤ 1 → includeTest ν.μ f ∈ K) :
    ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
      (_ : CompleteSpace D) (J : D →L[ℝ] Lp ℝ 2 ν.μ),
      Realization g ν.μ V c J ∧ Expansion J c := by
  have := volume_positive ν
  exact spectrum_of_geometric_inputs ν.μ g V hs B c hB hv hc (dense_tests ν) hk
    (energy_representative ν g V hs c) (fun f => int_of_cont ν (pairing_continuous g f f))

end IndexGeometry.GEO12.Dirichlet

namespace IndexGeometry.GEO12.Dirichlet
open Sobolev WeakEmbedding Filter
open scoped ContDiff Topology ENNReal
attribute [local instance] baseMeas borelSpace
variable {M : Manifold} {d : PositiveDensity M}

theorem metric_nonneg (g : RiemannianMetric M) (x : M) (v : Tangent M x) :
    0 ≤ g.g x v v := by
  by_cases h : v = 0
  · simp [h]
  · exact (g.positive x v h).le

theorem metric_schwarz (g : RiemannianMetric M) (x : M) (v w : Tangent M x) :
    g.g x v w ^ 2 ≤ g.g x v v * g.g x w w := by
  by_cases hv : v = 0
  · simp [hv]
  apply le_of_mul_le_mul_left _ (g.positive x v hv)
  have h := metric_nonneg g x ((g.g x v v) • w - (g.g x v w) • v)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    g.symm x w v] at h
  linarith

def densitySq (g : RiemannianMetric M) (f : tests M) (x : M) :=
  g.g x (Geometry.gradient g f.val x) (Geometry.gradient g f.val x) + f.val x ^ 2

theorem densitySq_cont (g : RiemannianMetric M) (f : tests M) :
    Continuous (densitySq g f) :=
  (pairing_continuous g f f).add ((test_continuous f).pow 2)

theorem densitySq_nonneg (g : RiemannianMetric M) (f : tests M) (x : M) :
    0 ≤ densitySq g f x := add_nonneg (metric_nonneg g x _) (sq_nonneg _)

def cut (χ : M → ℝ) (hc : ScalarOn M univ χ) (f : tests M) : tests M :=
  ⟨fun x => χ x * f.val x, smul_real hc f.property.1,
   (closure_mono (Function.support_mul_subset_right _ _)).trans f.property.2⟩

theorem cut_support (χ : M → ℝ) (hc : ScalarOn M univ χ) (f : tests M) :
    tsupport (cut χ hc f).val ⊆ tsupport χ :=
  closure_mono (Function.support_mul_subset_left _ _)

theorem cut_derivative (χ : M → ℝ) (hc : ScalarOn M univ χ) (f : tests M)
    (x : M) (v : Tangent M x) :
    Geometry.d (cut χ hc f).val x v = χ x * Geometry.d f.val x v +
      f.val x * Geometry.d χ x v := by
  have h := mvfderiv_mul ((contMDiffOn_univ.mp hc x).mdifferentiableAt (by simp))
    ((contMDiffOn_univ.mp f.property.1 x).mdifferentiableAt (by simp))
  exact DFunLike.congr_fun h v

theorem cut_derivative_bound (g : RiemannianMetric M)
    (χ : M → ℝ) (hc : ScalarOn M univ χ) (f : tests M) (x : M) (v : Tangent M x) :
    (Geometry.d (cut χ hc f).val x v)^2 ≤
      (2 * χ x ^ 2 * g.g x v v + 2 * (Geometry.d χ x v)^2) * densitySq g f x := by
  rw [cut_derivative]
  have hm := metric_schwarz g x v (Geometry.gradient g f.val x)
  rw [gradient_pair] at hm
  have hn := metric_nonneg g x v
  have ht := metric_nonneg g x (Geometry.gradient g f.val x)
  let A := Geometry.d f.val x v
  let B := Geometry.d χ x v
  have h1 : A ^ 2 ≤ g.g x v v * densitySq g f x :=
    hm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hn)
  have h2 : f.val x ^ 2 ≤ densitySq g f x := le_add_of_nonneg_left ht
  change (χ x * A + f.val x * B)^2 ≤ (2 * χ x ^ 2 * g.g x v v + 2 * B^2) * _
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (χ x)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg B), sq_nonneg (χ x * A - f.val x * B)]

variable [CompactSpace M] (ν : DensityMeasure d) [IsFiniteMeasure ν.μ]

set_option maxHeartbeats 800000 in
theorem local_sq_bound (a : M) {K : Set M} (hk : IsCompact K) (hs : K ⊆ (chart a).source)
    (g : RiemannianMetric M) (f : tests M) (hf : sizeSq g ν.μ f ≤ 1)
    (Q : X M → ℝ) (hq : Continuous Q) (ht : tsupport Q ⊆ chart a '' K)
    (B : ℝ) (hb : 0 ≤ B)
    (he : ∀ x ∈ K, (Q (chart a x))^2 ≤ B * rho d a x * densitySq g f x) :
    (∫ y, (Q y)^2) ≤ B := by
  classical
  let c := chart a
  let R := c.source.indicator (fun x => Q (c x)^2 / rho d a x)
  have hsR : Function.support R ⊆ K := by
    intro x hx
    have hx' : x ∈ c.source := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    have hn : Q (c x) ≠ 0 := by
      intro h
      apply hx
      simp [R,hx',h]
    obtain ⟨z,hz,heq⟩ := ht (subset_tsupport _ hn)
    exact c.injOn (hs hz) hx' heq ▸ hz
  have hcR : Continuous R := by
    apply continuous_of_local (isOpen_extChartAt_source a) ((closure_minimal hsR hk.isClosed).trans hs)
    apply (((hq.comp_continuousOn (continuousOn_extChartAt a)).pow 2).div
      (rho_smooth d a).continuousOn (fun x hx => (rho_positive d a x hx).ne')).congr
    intro x hx
    exact indicator_of_mem hx _
  have hI : (∫ x, R x ∂ν.μ) = ∫ y, (Q y)^2 := by
    rw [chart_integral ν a hcR (hsR.trans hs), ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := c.target) (f := fun y => (Q y)^2) (by
        intro y hy
        have hny : y ∉ tsupport Q := by
          intro h
          obtain ⟨x,hx,rfl⟩ := ht h
          exact hy (c.map_source (hs hx))
        simp [image_eq_zero_of_notMem_tsupport hny])]
    apply setIntegral_congr_fun (chart_meas a)
    intro y hy
    change rho d a (c.symm y) * R (c.symm y) = Q y ^ 2
    simp only [R, indicator_of_mem (c.map_target hy), c.right_inv hy]
    exact mul_div_cancel₀ _ (rho_positive d a _ (c.map_target hy)).ne'
  rw [← hI]
  have hi := int_of_cont ν (densitySq_cont g f)
  calc
    _ ≤ ∫ x, B * densitySq g f x ∂ν.μ := by
      apply integral_mono (int_of_cont ν hcR) (hi.const_mul _)
      intro x
      by_cases h : x ∈ K
      · change R x ≤ _
        rw [show R x = _ from indicator_of_mem (hs h) _, div_le_iff₀ (rho_positive d a x (hs h))]
        exact (he x h).trans_eq (by ring)
      · rw [show R x = 0 from Function.support_subset_iff'.mp hsR x h]
        exact mul_nonneg hb (densitySq_nonneg g f x)
    _ ≤ B := by rw [integral_const_mul]; exact mul_le_of_le_one_right hb hf


open ExpandedFA.Distributions ExpandedFA.Sobolev TopologicalSpace

def cutTest (a : M) (χ : M → ℝ) (hc : ScalarOn M univ χ)
    (ht : tsupport χ ⊆ (chart a).source) (f : tests M) :
    Tests ℝ (⊤ : Opens (X M)) :=
  let h := localize_smooth a ((cut χ hc f).property.1.mono (subset_univ _))
    (subset_inter ((cut_support χ hc f).trans ht) (cut χ hc f).property.2)
  ⟨_,h.1,h.2.1,subset_univ _⟩

theorem cutTest_apply (a : M) (χ : M → ℝ) (hc : ScalarOn M univ χ)
    (ht : tsupport χ ⊆ (chart a).source) (f : tests M) (x : M)
    (hx : x ∈ (chart a).source) : cutTest a χ hc ht f (chart a x) = χ x * f.val x := by
  change localize a (cut χ hc f).val _ = _
  rw [localize, indicator_of_mem ((chart a).map_source hx), Function.comp_apply,
    (chart a).left_inv hx]
  rfl

theorem cutTest_support (a : M) (χ : M → ℝ) (hc : ScalarOn M univ χ)
    (ht : tsupport χ ⊆ (chart a).source) (f : tests M) :
    tsupport (cutTest a χ hc ht f) ⊆ chart a '' tsupport χ :=
  (localize_support a ((cut_support χ hc f).trans ht)).trans (image_mono (cut_support χ hc f))

theorem test_norm_sq {n : ℕ} (φ : Tests ℝ (⊤ : Opens (Domain n))) :
    ‖testToDomainLp (p := 2) φ‖ ^ 2 = ∫ y, (φ y)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h := testToDomainLp_coe (p := 2) φ
  simp only [Opens.coe_top, Measure.restrict_univ] at h ⊢
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp [hx,sq]

theorem test_bound (a : M) {K : Set M} (hk : IsCompact K) (hs : K ⊆ (chart a).source)
    (g : RiemannianMetric M) (ψ : tests M → Tests ℝ (⊤ : Opens (X M)))
    (ht : ∀ f, tsupport (ψ f) ⊆ chart a '' K)
    (A : M → ℝ) (ha : ContinuousOn A K)
    (he : ∀ f x, x ∈ K → (ψ f (chart a x))^2 ≤ A x * densitySq g f x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f, sizeSq g ν.μ f ≤ 1 → ‖testToDomainLp (p := 2) (ψ f)‖ ≤ B := by
  obtain ⟨C,hC⟩ := hk.bddAbove_image (ha.div ((rho_smooth d a).continuousOn.mono hs)
    (fun x hx => (rho_positive d a x (hs hx)).ne'))
  refine ⟨|C|+1,by positivity,?_⟩
  intro f hf
  have hn : ‖testToDomainLp (p := 2) (ψ f)‖ ^ 2 ≤ |C| := by
    rw [test_norm_sq]
    apply local_sq_bound ν a hk hs g f hf _ (ψ f).continuous (ht f) _ (abs_nonneg _)
    intro x hx
    apply (he f x hx).trans
    apply mul_le_mul_of_nonneg_right _ (densitySq_nonneg g f x)
    exact (div_le_iff₀ (rho_positive d a x (hs hx))).mp
      ((hC (mem_image_of_mem _ hx)).trans (le_abs_self C))
  nlinarith [sq_nonneg (‖testToDomainLp (p := 2) (ψ f)‖ - 1)]

theorem cutTest_value_bound (g : RiemannianMetric M) (a : M) (χ : M → ℝ)
    (hc : ScalarOn M univ χ) (ht : tsupport χ ⊆ (chart a).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f, sizeSq g ν.μ f ≤ 1 →
      ‖testToDomainLp (p := 2) (cutTest a χ hc ht f)‖ ≤ B := by
  apply test_bound ν a (isClosed_tsupport χ).isCompact ht g _ (cutTest_support a χ hc ht)
    (fun x => χ x ^ 2) ((hc.continuousOn.mono (subset_univ _)).pow 2)
  intro f x hx
  rw [cutTest_apply _ _ _ _ _ _ (ht hx), mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (metric_nonneg g x _)) (sq_nonneg _)

set_option maxHeartbeats 800000 in
theorem cutTest_deriv_bound (g : RiemannianMetric M) (a : M) (χ : M → ℝ)
    (hc : ScalarOn M univ χ) (ht : tsupport χ ⊆ (chart a).source) (i : Fin M.dim) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f, sizeSq g ν.μ f ≤ 1 →
      ‖testToDomainLp (p := 2) (testPartialCLM [i] (cutTest a χ hc ht f))‖ ≤ B := by
  let b := fun x => coordinateFrame a x i
  let A := fun x => 2 * χ x ^ 2 * g.g x (b x) (b x) + 2 * (Geometry.d χ x (b x))^2
  have hb := coordinateFrame_smooth a i
  have hA : ContinuousOn A (tsupport χ) :=
    ((continuousOn_const.mul ((hc.continuousOn.mono (subset_univ _)).pow 2)).mul
      ((g.smooth _ (isOpen_extChartAt_source a) _ _ hb hb).continuousOn.mono ht)).add
        (continuousOn_const.mul (((scalar_derivative_smooth χ hc hb).continuousOn.mono ht).pow 2))
  let ψ := fun f => testPartialCLM [i] (cutTest a χ hc ht f)
  let v := Pi.basisFun ℝ (Fin M.dim) i
  have hd (f) : ⇑(ψ f) = fun y => fderiv ℝ (cutTest a χ hc ht f) y v :=
    funext fun y => by simpa only [ψ, v, Pi.basisFun_apply, coordinateVector] using testPartial_single_apply i (cutTest a χ hc ht f) y
  apply test_bound ν a (isClosed_tsupport χ).isCompact ht g ψ _ A hA
  · intro f x hx
    rw [hd f]
    dsimp only
    by_cases hy : chart a x ∈ tsupport (cutTest a χ hc ht f)
    · have hi := (localize_smooth a ((cut χ hc f).property.1.mono (subset_univ _))
        (subset_inter ((cut_support χ hc f).trans ht) (cut χ hc f).property.2)).2.2 hy
      have he : ⇑(cutTest a χ hc ht f) =ᶠ[𝓝 (chart a x)] (cut χ hc f).val ∘ (chart a).symm := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y h using indicator_of_mem h _
      rw [he.fderiv_eq, chart_derivative a (cut χ hc f) i hi, (chart a).left_inv (ht hx)]
      exact cut_derivative_bound g χ hc f x (b x)
    · rw [fderiv_of_notMem_tsupport ℝ hy]
      change (0 : ℝ)^2 ≤ _
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) (metric_nonneg g x _))
        (by positivity)) (densitySq_nonneg g f x)
  · intro f
    rw [hd f]
    exact (tsupport_fderiv_apply_subset ℝ v).trans (cutTest_support a χ hc ht f)


theorem cutTest_bounded (g : RiemannianMetric M) (a : M) (χ : M → ℝ)
    (hc : ScalarOn M univ χ) (ht : tsupport χ ⊆ (chart a).source) :
    Bornology.IsBounded ((fun f => testToSobolev (p := 2) 1 (cutTest a χ hc ht f)) ''
      {f | sizeSq g ν.μ f ≤ 1}) := by
  obtain ⟨C,hC,h0⟩ := cutTest_value_bound ν g a χ hc ht
  choose B hB h1 using cutTest_deriv_bound ν g a χ hc ht
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨(Fintype.card (DerivativeIndex M.dim 1) : ℝ) * (C + ∑ i, B i), ?_⟩
  rintro _ ⟨f,hf,rfl⟩
  apply Rellich.testToSobolev_norm_le_first_order
  · exact (h0 f hf).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB i))
  · intro i
    exact (h1 i f hf).trans ((Finset.single_le_sum (fun j _ => hB j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left hC))

def onPatch (a : M) (χ : M → ℝ) (hc : ScalarOn M univ χ)
    (ht : tsupport χ ⊆ (chart a).source) (f : tests M) :=
  lpRestrict 2 volume (chart a '' tsupport χ)
    (Rellich.wholeUnderlying (testToSobolev (p := 2) 1 (cutTest a χ hc ht f)))

theorem onPatch_ae (a : M) (χ : M → ℝ) (hc : ScalarOn M univ χ)
    (ht : tsupport χ ⊆ (chart a).source) (f : tests M) :
    ⇑(onPatch a χ hc ht f) =ᵐ[volume.restrict (chart a '' tsupport χ)] ⇑(cutTest a χ hc ht f) := by
  let φ := cutTest a χ hc ht f
  let u := testToSobolev (p := 2) 1 φ
  refine (lpRestrict_representative _ (Rellich.wholeUnderlying u)).trans (ae_restrict_of_ae ?_)
  apply (Rellich.wholeUnderlying_coe u).trans
  simp only [u,testToSobolev_underlying]
  simpa only [Opens.coe_top, Measure.restrict_univ] using testToDomainLp_coe (p := 2) φ

theorem dist_sq_repr {Y : Type} [MeasurableSpace Y] {m : Measure Y}
    (u v : Lp ℝ 2 m) {F G : Y → ℝ} (hu : ⇑u =ᵐ[m] F) (hv : ⇑v =ᵐ[m] G) :
    dist u v ^ 2 = ∫ x, (F x - G x)^2 ∂m := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv, Lp.coeFn_sub u v] with x hx hy h
  rw [h, Pi.sub_apply, hx, hy]
  simp [sq]

theorem cut_dist_bound (a : M) (χ : M → ℝ) (hc : ScalarOn M univ χ)
    (ht : tsupport χ ⊆ (chart a).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ f h : tests M,
      dist (includeTest ν.μ (cut χ hc f)) (includeTest ν.μ (cut χ hc h)) ^ 2 ≤
        C * dist (onPatch a χ hc ht f) (onPatch a χ hc ht h) ^ 2 := by
  let S := chart a '' tsupport χ
  have hS : IsCompact S :=
    (isClosed_tsupport χ).isCompact.image_of_continuousOn ((continuousOn_extChartAt a).mono ht)
  have hst : S ⊆ (chart a).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (chart a).map_source (ht hx)
  let r := rho d a ∘ (chart a).symm
  have hr : ContinuousOn r S := ((rho_smooth d a).continuousOn.comp
    (continuousOn_extChartAt_symm a) (chart a).mapsTo_symm).mono hst
  obtain ⟨B,hB⟩ := hS.bddAbove_image hr
  let C := |B|+1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro f h
  let F := fun x => ((cut χ hc f).val x - (cut χ hc h).val x)^2
  have hf : Continuous F := ((test_continuous (cut χ hc f)).sub
    (test_continuous (cut χ hc h))).pow 2
  have hs : Function.support F ⊆ tsupport χ := by
    intro x hx
    by_contra hn
    exact hx (by simp [F,cut,image_eq_zero_of_notMem_tsupport hn])
  rw [dist_sq_repr _ _ (includeTest_ae ν.μ _) (includeTest_ae ν.μ _),
      dist_sq_repr _ _ (onPatch_ae a χ hc ht f) (onPatch_ae a χ hc ht h),
      chart_integral ν a hf (hs.trans ht)]
  let G := fun y => r y * F ((chart a).symm y)
  have he : (∫ y in (chart a).target, G y) = ∫ y in S, G y := by
    calc
      _ = ∫ y in (chart a).target, S.indicator G y := by
        apply setIntegral_congr_fun (chart_meas a)
        intro y hy
        by_cases h : y ∈ S
        · exact (indicator_of_mem h _).symm
        · have hn : (chart a).symm y ∉ tsupport χ := fun h1 => h ⟨_, h1, (chart a).right_inv hy⟩
          rw [indicator_of_notMem h]
          unfold G
          rw [Function.support_subset_iff'.mp hs _ hn, mul_zero]
      _ = _ := by rw [setIntegral_indicator hS.measurableSet, inter_eq_right.mpr hst]
  change (∫ y in (chart a).target, G y) ≤ C * _
  rw [he, ← integral_const_mul]
  apply setIntegral_mono_on (hs := hS.measurableSet)
  · exact (hr.mul (hf.comp_continuousOn ((continuousOn_extChartAt_symm a).mono hst))).integrableOn_compact hS
  · exact (continuous_const.mul (((cutTest a χ hc ht f).continuous.sub
      (cutTest a χ hc ht h).continuous).pow 2)).continuousOn.integrableOn_compact hS
  · rintro y hy
    have hr' : r y ≤ C := (hB (mem_image_of_mem _ hy)).trans
      ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
    apply (mul_le_mul_of_nonneg_right hr' (show 0 ≤ F ((chart a).symm y) from sq_nonneg _)).trans
    apply le_of_eq
    obtain ⟨x,hx,rfl⟩ := hy
    rw [cutTest_apply _ _ _ _ _ _ (ht hx),cutTest_apply _ _ _ _ _ _ (ht hx),
        (chart a).left_inv (ht hx)]
    rfl


/-- A subsequence converges in L² on the compact chart image. The upper
bound on the coordinate density makes the corresponding cutoffs Cauchy in L² on M. -/
theorem cutoff_rellich (g : RiemannianMetric M) (a : M) (χ : M → ℝ)
    (hc : ScalarOn M univ χ) (ht : tsupport χ ⊆ (chart a).source) :
    ∃ K : Set (Lp ℝ 2 ν.μ), IsCompact K ∧
      ∀ f, sizeSq g ν.μ f ≤ 1 → includeTest ν.μ (cut χ hc f) ∈ K := by
  let E := {f : tests M | sizeSq g ν.μ f ≤ 1}
  let S := chart a '' tsupport χ
  have hS : IsCompact S :=
    (isClosed_tsupport χ).isCompact.image_of_continuousOn ((continuousOn_extChartAt a).mono ht)
  let j := fun f => includeTest ν.μ (cut χ hc f)
  let P := onPatch a χ hc ht
  have hP : IsCompact (closure (P '' E)) := by
    have h := Rellich.local_lp_compactness ℝ M.dim 2 (by simp) _
      (cutTest_bounded ν g a χ hc ht) S hS.measurableSet hS.isBounded
    rw [image_image] at h
    exact h
  refine ⟨closure (j '' E), ?_, fun f hf => subset_closure ⟨f,hf,rfl⟩⟩
  apply Rellich.compact_closure_of_subsequences
  intro u hu
  choose f hf he using hu
  obtain ⟨z,_,σ,hσ,hz⟩ := hP.tendsto_subseq (x := fun n => P (f n))
    (fun n => subset_closure ⟨f n,hf n,rfl⟩)
  obtain ⟨C,hC,hb⟩ := cut_dist_bound ν a χ hc ht
  have hcu : CauchySeq (u ∘ σ) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε / Real.sqrt C) (by positivity)
    refine ⟨N,?_⟩
    intro m hm n hn
    simp only [Function.comp_apply, ← he]
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    apply (hb _ _).trans_lt
    have ht' := (lt_div_iff₀ (Real.sqrt_pos.mpr hC)).mp (hN m hm n hn)
    have hsq := (sq_lt_sq₀ (mul_nonneg dist_nonneg (Real.sqrt_nonneg C)) hε.le).mpr ht'
    rw [mul_pow, Real.sq_sqrt hC.le, mul_comm] at hsq
    exact hsq
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hcu
  exact ⟨l,σ,hσ,hl⟩

/-- The image of the energy unit ball lies in the sum of finitely many
compact subsets of L², one for each term of a partition of unity. -/
theorem metric_rellich (g : RiemannianMetric M) :
    ∃ K : Set (Lp ℝ 2 ν.μ), IsCompact K ∧
      ∀ f, sizeSq g ν.μ f ≤ 1 → includeTest ν.μ f ∈ K := by
  obtain ⟨I,hI,a,χ,hχ,ht,hu⟩ := finite_partition M
  choose K hK hm using fun i => cutoff_rellich ν g (a i) (χ i) (hχ i) (ht i)
  let S := fun z : I → Lp ℝ 2 ν.μ => ∑ i, z i
  have hS : Continuous S := continuous_finsetSum _ fun i _ => continuous_apply i
  refine ⟨_,(isCompact_pi_infinite hK).image hS,?_⟩
  intro f hf
  refine ⟨fun i => includeTest ν.μ (cut (χ i) (hχ i) f), fun i => hm i f hf, ?_⟩
  unfold S
  rw [← map_sum]
  apply congrArg (includeTest ν.μ)
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum, Finset.sum_apply]
  change (∑ i, χ i x * f.val x) = f.val x
  rw [← Finset.sum_mul, hu, one_mul]

/-- The weak spectral expansion, including the case of empty boundary. -/
theorem spectrum : spectrumType := by
  intro M _ g d _ ν V hs B hB hv c hc
  have := volume_finite ν
  exact spectrum_of_rellich ν g V hs B c hB hv hc (metric_rellich ν g)

end IndexGeometry.GEO12.Dirichlet
