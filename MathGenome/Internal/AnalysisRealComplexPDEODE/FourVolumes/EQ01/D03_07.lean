import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GraphWindow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GraphZero
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.LaplaceResolvent

noncomputable section
open ExpandedFA ExpandedFA.Unbounded ExpandedFA.Semigroups Filter Topology MeasureTheory Set
open LaplaceResolventSpec SelfAdjointSmoothing
open scoped NNReal
namespace FourVolumes.EQ01.D03_07
open PositiveOperators.Expected Expected
universe u
variable {𝕜 : Type} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

private def Smooth (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : Operator 𝕜 X X), NonnegativeSelfAdjoint A →
    ∃ T : C0Semigroup 𝕜 X, SmoothingConclusion A T


private lemma identify (A : Operator 𝕜 H H) (T : C0Semigroup 𝕜 H)
    (ht : SmoothingConclusion A T) : heatValue A = T.operators := by
  obtain ⟨U, hu, he⟩ := PositiveOperators.heat_realization A
    ⟨T, ht.1, fun t => (ht.2.1 t).2⟩
  exact he.trans (funext (GeneratorDeterminesSemigroup.generator_determines_semigroup U T
    (hu.1.trans ht.1.symm)))

section
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
local instance : IsScalarTower ℝ 𝕜 H := IsScalarTower.restrictScalars ℝ 𝕜 H

private def weighted (K : ClosedSubmodule 𝕜 H) (A : Operator 𝕜 K K)
    (r : {r : ℝ // 0 < r}) (x : H) (t : ℝ) :=
  kernel (r.val : 𝕜) t • projectedHeatValue K A t.toNNReal x

private lemma transform (hs : Smooth.{u} 𝕜) (K : ClosedSubmodule 𝕜 H)
    (A : Operator 𝕜 K K) (ha : NonnegativeSelfAdjoint A)
    (r : {r : ℝ // 0 < r}) (x : H) :
    projectedResolventValue K A r x = (∫ t in Ioi (0 : ℝ), weighted K A r x t) ∧
    Continuous (weighted K A r x) ∧
    ∀ t, ‖weighted K A r x t‖ ≤ Real.exp (-r.val * t) * ‖x‖ := by
  obtain ⟨T, ht⟩ := hs A ha
  let : CompleteSpace K.toSubmodule := inferInstanceAs (CompleteSpace K)
  let y := K.toSubmodule.orthogonalProjectionOnto x
  have he : weighted K A r x = fun t => K.toSubmodule.subtypeL (orbit T (r.val : 𝕜) y t) := by
    funext t
    unfold weighted projectedHeatValue orbit
    rw [identify A T ht, map_smul]
    rfl
  have hl := SemigroupFacts.laplace_resolvent T 1 0 r.val
    (fun t => by simpa using (ht.2.1 t).2) r.property
  rw [he]
  refine ⟨?_, K.toSubmodule.subtypeL.continuous.comp (LaplaceResolvent.continuous_orbit _ _ _), ?_⟩
  · change K.toSubmodule.subtypeL (OperatorDomainsSpec.resolventValue
      (r.val : 𝕜) (-A) y) = _
    rw [← ht.1, hl.2.2.2.1 y]
    exact (K.toSubmodule.subtypeL.integral_comp_comm (hl.2.2.1 y)).symm
  · intro t
    change ‖orbit T (r.val : 𝕜) y t‖ ≤ _
    rw [orbit, norm_smul, LaplaceResolvent.norm_kernel, RCLike.ofReal_re]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact ((T.operators _).le_opNorm y).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ht.2.1 _).2).trans
        (K.toSubmodule.norm_orthogonalProjectionOnto_apply_le x))

private theorem criteria (hs : Smooth.{u} 𝕜) (fw : GraphWindow.Expected.Window.{u} 𝕜) :
    Criteria.{u} 𝕜 := by
  intro X _ _ _ K L A B ha hb r
  have forward := fw L B K A hb ha r
  refine ⟨⟨forward, ?_⟩, fun h => GraphZero.projectionCriterion K L A B ha hb r h (forward h)⟩
  intro h x
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hn := fun n => transform hs (K n) (A n) (ha n) r x
  have hl := transform hs L B hb r x
  simp_rw [fun n => (hn n).1, hl.1]
  refine tendsto_integral_of_dominated_convergence (fun t : ℝ => Real.exp (-r.val * t) * ‖x‖)
    (fun n => (hn n).2.1.aestronglyMeasurable)
    ?_ (fun n => Eventually.of_forall (hn n).2.2) ?_
  · have hi : IntegrableOn (fun t : ℝ => Real.exp (-r.val * t)) (Ioi 0) := by
      simpa using LaplaceResolvent.scalar_moment_integrable 0 r.property
    exact hi.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := Real.toNNReal_pos.mpr (show 0 < t from ht)
    have hw := h _ (t.toNNReal + 1) hp (lt_add_of_pos_right _ one_pos) x
    exact tendsto_const_nhds.smul (hw.tendsto_at (show t.toNNReal ∈ Icc _ _ from
      ⟨le_rfl, le_self_add⟩))
end

private theorem realSmooth : Smooth.{u} ℝ := selfadjoint_smoothing.1
private theorem complexSmooth : Smooth.{u} ℂ := by
  intro X _ _ _ A ha
  obtain ⟨T, h, _⟩ := selfadjoint_smoothing.2 A ha
  exact ⟨T, h⟩

theorem realCriteria : Expected.realCriteria.{u} := criteria realSmooth GraphWindow.realWindow
theorem complexCriteria : Expected.complexCriteria.{u} := criteria complexSmooth GraphWindow.complexWindow

private lemma scalarPos (K : ClosedSubmodule 𝕜 H) (n : ℕ) :
    NonnegativeSelfAdjoint (scalar K n) := by
  have hd : Dense ((⊤ : Submodule 𝕜 K) : Set K) := by simp
  refine ⟨hd, ?_, ?_⟩
  · let D := n • ContinuousLinearMap.id 𝕜 K
    change (D.toLinearMap.toPMap ⊤).adjoint = D.toLinearMap.toPMap ⊤
    rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense D hd]
    simp only [D, map_nsmul, ContinuousLinearMap.adjoint_id]
  · intro x
    change 0 ≤ RCLike.re (inner 𝕜 (x.val : K) (n • (x.val : K)))
    rw [← Nat.cast_smul_eq_nsmul 𝕜, inner_smul_right]
    simp [RCLike.natCast_re, inner_self_eq_norm_sq_to_K]
    positivity

private lemma scalarHeat (hs : Smooth.{u} 𝕜) (K : ClosedSubmodule 𝕜 H) (n : ℕ)
    (t : ℝ≥0) (x : K) :
    heatValue (scalar K n) t x = (Real.exp (-(n : ℝ) * (t : ℝ)) : 𝕜) • x := by
  obtain ⟨T, ht⟩ := hs _ (scalarPos K n)
  rw [identify _ T ht]
  let : NormedSpace ℝ K := NormedSpace.restrictScalars ℝ 𝕜 K
  let : IsScalarTower ℝ 𝕜 K := IsScalarTower.restrictScalars ℝ 𝕜 K
  let f := fun s : ℝ => Real.exp (-(n : ℝ) * s) • x
  have hc : ClassicalSolution (scalar K n) x f := by
    refine ⟨by simp [f], (show Continuous f by unfold f; fun_prop).continuousWithinAt, ?_⟩
    intro s _
    refine ⟨Submodule.mem_top, ?_⟩
    change HasDerivAt f (-(n • f s)) s
    have h := (((hasDerivAt_id' s).const_mul (-(n : ℝ))).exp).smul_const x
    simpa only [f, mul_one, mul_comm (Real.exp _) _, mul_smul, neg_smul, Nat.cast_smul_eq_nsmul] using h
  have h := ht.2.2.2.2.2.1 x f hc t t.2
  rw [Real.toNNReal_coe] at h
  exact h.symm.trans (RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _)

private lemma supremum (n : ℕ) (b : ℝ) (hb : 0 < b) :
    sSup ((fun t : ℝ => Real.exp (-(n : ℝ) * t)) '' Ioc 0 b) = 1 := by
  have hu : ∀ y ∈ ((fun t : ℝ => Real.exp (-(n : ℝ) * t)) '' Ioc 0 b), y ≤ 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) ht.1.le)
  refine le_antisymm (csSup_le ((nonempty_Ioc.mpr hb).image _) hu) ?_
  have ht : Tendsto (fun t : ℝ => Real.exp (-(n : ℝ) * t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => Real.exp (-(n : ℝ) * t)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT hb] with t h
  exact le_csSup ⟨1, hu⟩ ⟨t, h, rfl⟩

private theorem exampleProof (hs : Smooth.{u} 𝕜) (hc : Criteria.{u} 𝕜) :
    Example.{u} 𝕜 := by
  intro X _ _ _ _
  let K : ClosedSubmodule 𝕜 X := ⊤
  let L : ClosedSubmodule 𝕜 X := ⊥
  let S := fun n => projectedHeatValue K (scalar K n)
  let T := projectedHeatValue L (scalar L 0)
  have pk : projectionValue K = ContinuousLinearMap.id 𝕜 X := Submodule.starProjection_top
  have pl : projectionValue L = 0 := Submodule.starProjection_bot
  have formula : ∀ n t x, S n t x = (Real.exp (-(n : ℝ) * (t : ℝ)) : 𝕜) • x := by
    intro n t x
    change K.toSubmodule.subtypeL (heatValue (scalar K n) t
      (K.toSubmodule.orthogonalProjectionOnto x)) = _
    rw [scalarHeat hs, map_smul]
    exact congrArg (fun z : X => (Real.exp (-(n : ℝ) * (t : ℝ)) : 𝕜) • z)
      (DFunLike.congr_fun pk x)
  have zero : ∀ t, T t = 0 := by
    intro t
    ext x
    exact (show T t x ∈ L from (heatValue (scalar L 0) t
      (L.toSubmodule.orthogonalProjectionOnto x)).property)
  have away : StrongAwayFromZeroValue S T := by
    intro d b hd _ x
    have hd' : 0 < (d : ℝ) := hd
    have ht : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * (d : ℝ)) * ‖x‖)
        atTop (𝓝 0) := by
      have hn : Tendsto (fun n : ℕ => -(n : ℝ) * (d : ℝ)) atTop atBot := by
        simp only [neg_mul]
        exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd')
      simpa using (Real.tendsto_exp_atBot.comp hn).mul_const ‖x‖
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
    intro t h
    rw [zero, zero_apply, dist_zero_left, formula, norm_smul,
      RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (show (d : ℝ) ≤ t from h.1) (by simp))) (norm_nonneg _)) hn
  have cc := hc (fun _ => K) L (scalar K) (scalar L 0) (scalarPos K) (scalarPos L 0)
  refine ⟨scalarPos K, scalarPos L 0, formula, zero, away, fun r => (cc r).1.mpr away,
    ?_, supremum⟩
  intro hu
  let r : {r : ℝ // 0 < r} := ⟨1, one_pos⟩
  have hp := ((cc r).2 ((cc r).1.mpr away)).mp hu
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  have hx' := hp x
  simp only [pk, pl, ContinuousLinearMap.id_apply, zero_apply] at hx'
  exact hx (tendsto_nhds_unique tendsto_const_nhds hx')

theorem realExample : Expected.realExample.{u} := exampleProof realSmooth realCriteria
theorem complexExample : Expected.complexExample.{u} := exampleProof complexSmooth complexCriteria

end FourVolumes.EQ01.D03_07
