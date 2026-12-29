import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_12
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletGraph
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MoscoProjection
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D03_07

noncomputable section
open P102.U4 Filter Topology Set
open scoped NNReal Classical
namespace FourVolumes.EQ01.D03_12
open Spatial.Spec OperatorForm.Spec PositiveOperators.Expected DirichletGraph.Spec
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private lemma nestedProjection {X : Type} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [CompleteSpace X] (V : ℕ → ClosedSubmodule 𝕜 X) (W : ClosedSubmodule 𝕜 X)
    (sub : ∀ j, V j ≤ W) (dense : (W : Set X) ⊆ closure {v | ∀ᶠ j in atTop, v ∈ V j}) :
    StrongConvergenceValue (fun j => projectionValue (V j)) (projectionValue W) := by
  intro x
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp
    (dense (W.toSubmodule.starProjection_apply_mem x)) ε he
  filter_upwards [show ∀ᶠ j in atTop, y ∈ V j from hy] with j hj
  have h := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
    (show (V j).toSubmodule ≤ W.toSubmodule from sub j)) x
  change dist ((V j).toSubmodule.starProjection x) (W.toSubmodule.starProjection x) < ε
  rw [← h, ContinuousLinearMap.comp_apply, dist_comm,
    (V j).toSubmodule.dist_starProjection_eq_infDist]
  exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hj) hd

private lemma extendedTest {Ω : Domain n} (φ : Test 𝕜 Ω) :
    ⇑(lpZeroExtension Ω 2 (testToDomainLp Ω 2 φ)) =ᵐ[MeasureTheory.volume] ⇑φ := by
  have h := (lpZeroExtension_ae Ω 2 (testToDomainLp Ω 2 φ)).trans
    (indicator_ae_eq Ω (testToDomainLp_ae Ω 2 φ))
  rwa [Set.indicator_eq_self.mpr (subset_tsupport _ |>.trans φ.tsupport_subset)] at h

private lemma moveTest {Ω U : Domain n} {v : Energy 𝕜 n} (φ : Test 𝕜 Ω)
    (hv : P201.hUnderlying ⊤ 1 v = lpZeroExtension Ω 2 (testToDomainLp Ω 2 φ))
    (h : tsupport φ ⊆ U) : v ∈ core 𝕜 U := by
  let ψ : Test 𝕜 U := ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩
  refine ⟨ψ, hv.trans ?_⟩
  apply MeasureTheory.Lp.ext
  exact MeasureTheory.ae_restrict_of_ae ((extendedTest φ).trans (extendedTest ψ).symm)

private lemma exhaustion (D : ∀ Ω : Domain n, Dirichlet 𝕜 Ω)
    (hk : ∀ Ω, ((D Ω).K : Set (Pivot 𝕜 n)) =
      closure (P201.hUnderlying ⊤ 1 '' ((D Ω).V : Set (Energy 𝕜 n))))
    (O : ℕ → Domain n) (Ω : Domain n) (hm : Monotone O)
    (hu : (⋃ j, (O j : Set (Spatial.Spec.Space n))) = (Ω : Set (Spatial.Spec.Space n))) :
    StrongConvergenceValue (fun j => projectionValue (D (O j)).V) (projectionValue (D Ω).V) ∧
    StrongConvergenceValue (fun j => projectionValue (D (O j)).K) (projectionValue (D Ω).K) := by
  have sub : ∀ j, (D (O j)).V ≤ (D Ω).V := by
    intro j
    change ((D (O j)).V : Set (Energy 𝕜 n)) ⊆ ((D Ω).V : Set (Energy 𝕜 n))
    rw [(D _).energy, (D _).energy]
    apply closure_mono
    rintro v ⟨φ, hv⟩
    apply moveTest φ hv
    rw [← hu]
    exact φ.tsupport_subset.trans (subset_iUnion (fun k => (O k : Set (Spatial.Spec.Space n))) j)
  have hd : ((D Ω).V : Set (Energy 𝕜 n)) ⊆
      closure {v | ∀ᶠ j in atTop, v ∈ (D (O j)).V} := by
    rw [(D Ω).energy]
    apply closure_mono
    rintro v ⟨φ, hv⟩
    obtain ⟨j, hj⟩ := IsCompact.elim_directed_cover φ.hasCompactSupport
      (fun j => (O j : Set (Spatial.Spec.Space n))) (fun j => (O j).isOpen)
      (hu.symm ▸ φ.tsupport_subset) (Monotone.directed_le (fun _ _ h => hm h))
    change ∀ᶠ k in atTop, v ∈ (D (O k)).V
    filter_upwards [eventually_ge_atTop j] with k h
    change v ∈ ((D (O k)).V : Set (Energy 𝕜 n))
    rw [(D _).energy]
    exact subset_closure (moveTest φ hv (hj.trans (hm h)))
  refine ⟨nestedProjection _ _ sub hd, nestedProjection _ _ ?_ ?_⟩
  · intro j
    change ((D (O j)).K : Set (Pivot 𝕜 n)) ⊆ ((D Ω).K : Set (Pivot 𝕜 n))
    rw [hk, hk]
    exact closure_mono (image_mono (sub j))
  · rw [hk]
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨v, hv, rfl⟩
    apply map_mem_closure (P201.hUnderlying (𝕜 := 𝕜) (⊤ : Domain n) 1).continuous (hd hv)
    intro w hw
    change ∀ᶠ j in atTop, _ ∈ (D (O j)).K
    filter_upwards [show ∀ᶠ j in atTop, w ∈ (D (O j)).V from hw] with j hj
    change _ ∈ ((D (O j)).K : Set (Pivot 𝕜 n))
    rw [hk]
    exact subset_closure ⟨w, hj, rfl⟩

private theorem moving (hc : D03_07.Expected.Criteria.{0} 𝕜) : Expected 𝕜 := by
  intro n
  let U := P201.hUnderlying (𝕜 := 𝕜) (⊤ : Domain n) 1
  have build : ∀ Ω : Domain n, ∃ D : Dirichlet 𝕜 Ω,
      (D.K : Set (Pivot 𝕜 n)) = closure (U '' (D.V : Set (Energy 𝕜 n))) ∧
      NonnegativeSelfAdjointValue (part D.i D.a) ∧
      ∀ f : Pivot 𝕜 n, projectedResolventValue D.K (part D.i D.a) ⟨1, one_pos⟩ f =
        U (projectionValue D.V (U.adjoint f)) := by
    intro Ω
    obtain ⟨V, K, i, a, hv, hk, hd, hi, ha, hp, _, _, hr⟩ :=
      DirichletGraph.construction 𝕜 Ω
    exact ⟨⟨V, K, i, a, hv, hk, hi, ha⟩, hd, hp, fun f => (hr f).2⟩
  choose D hd hp hr using build
  refine ⟨D, ?_⟩
  intro O Ω
  let A := fun Ω : Domain n => part (D Ω).i (D Ω).a
  let r : {r : ℝ // 0 < r} := ⟨1, one_pos⟩
  have crit := hc (fun j => (D (O j)).K) (D Ω).K (fun j => A (O j)) (A Ω)
    (fun j => hp (O j)) (hp Ω) r
  have resolvent (h : StrongConvergenceValue (fun j => projectionValue (D (O j)).V)
      (projectionValue (D Ω).V)) :
      StrongConvergenceValue (fun j => projectedResolventValue (D (O j)).K (A (O j)) r)
        (projectedResolventValue (D Ω).K (A Ω) r) := by
    intro f
    simp only [A, r, hr]
    exact (U.continuous.tendsto _).comp (h (U.adjoint f))
  constructor
  · intro h₁ h₂
    exact crit.1.mp (resolvent (@moscoProjection 𝕜 (Energy 𝕜 n) _ _ _ _ (fun j => (D (O j)).V.toSubmodule)
      (D Ω).V.toSubmodule (fun j => inferInstanceAs (CompleteSpace (D (O j)).V))
      (inferInstanceAs (CompleteSpace (D Ω).V)) h₁ h₂))
  · intro hm hu b x
    obtain ⟨hv, hk⟩ := exhaustion D hd O Ω hm hu
    have down := (crit.2 (resolvent hv)).mpr hk (b + 1) (by positivity) x
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp down ε he,
      Metric.tendsto_nhds.mp (hk x) ε he] with j hj hz
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      have z (Ω : Domain n) : flow (D Ω) 0 = projectionValue (D Ω).K :=
        PositiveOperators.projectedHeat_zero _ _
      rw [z, z, dist_comm]
      exact hz
    · exact hj t ⟨h, ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem realHeat : realStatement := moving D03_07.realCriteria
theorem complexHeat : complexStatement := moving D03_07.complexCriteria

end FourVolumes.EQ01.D03_12
