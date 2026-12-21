import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.KillingComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.KillingFlow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryFrames

open Set Filter
open scoped Manifold ContDiff Topology
open SmoothManifolds.MaximalFlowData
open Specs.GeoEleven.KillingComplete Specs.GeoEleven.LengthDistance

namespace GeoEleven.KillingComplete

section Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem smoothSegment_piecewiseC1 {U : D13Unified.OpenTimeInterval}
    {γ : ℝ → M} (hγ : ContMDiffOn IR IE ∞ γ U.carrier)
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ U.carrier) (hb : b ∈ U.carrier) :
    piecewiseC1Def (E := E) a b γ := by
  have hsub := U.ordConnected.out ha hb
  let node : Fin 2 → ℝ := Fin.cases a (fun _ => b)
  refine ⟨hab, hγ.continuousOn.mono hsub, 1, node, ?_, rfl, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hab
    · exact False.elim (((by decide) : ¬ (1 : Fin 2) ≤ 0) hij)
    · exact le_rfl
  · intro i
    fin_cases i
    change coordinateC1OnDef (E := E) γ (Icc a b)
    intro t ht
    refine ⟨chartAt E (γ t), IsManifold.chart_mem_maximalAtlas _, mem_chart_source E (γ t),
      fun r => chartAt E (γ t) (γ r), ?_, rfl, Filter.EventuallyEq.rfl⟩
    have hAt := (hγ t (hsub ht)).contMDiffAt (U.isOpen.mem_nhds (hsub ht))
    have hChart : ContMDiffAt IE IE ∞ (chartAt E (γ t)) (γ t) := by
      exact (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := IE) (n := ∞) (γ t)) _
        (mem_chart_source E (γ t))).contMDiffAt
          ((chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E (γ t)))
    have hOne : (1 : ℕ∞ω) ≤ ∞ := by simp
    exact ((hChart.comp t hAt).of_le hOne).contDiffAt

private theorem distance_le_length (g : RiemannianMetricData (M := M) IE)
    {γ : ℝ → M} {a b : ℝ} (hγ : piecewiseC1Def (E := E) a b γ) :
    distanceDef g (γ a) (γ b) ≤ lengthDef g a b γ := by
  unfold Specs.GeoEleven.LengthDistance.distanceDef
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro L ⟨s, t, c, hc, _, _, rfl⟩
    exact intervalIntegral.integral_nonneg_of_forall hc.1 (fun _ => Real.sqrt_nonneg _)
  · exact ⟨a, b, γ, hγ, rfl, rfl, rfl⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]

private theorem trajectory_distance_le (g : RiemannianMetricData (M := M) IE)
    {X : (p : M) → TangentSpace IE p} (hX : KillingFlow.isKilling g X)
    {F : CurveFamily M} (hF : Specs.GeoEleven.SmoothFlows.MaximalFamily X F) (p : M)
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ (F.interval p).carrier) (hb : b ∈ (F.interval p).carrier) :
    distanceDef g (F.curve p a) (F.curve p b) ≤
      (b - a) * Real.sqrt (g.inner p (X p) (X p)) := by
  let U := F.interval p
  let γ := F.curve p
  have hPair : ContMDiff IR ((IR).prod IE) ∞ (fun t : ℝ => (t, p)) :=
    contMDiff_id.prodMk contMDiff_const
  have hγ : ContMDiffOn IR IE ∞ γ U.carrier :=
    (SmoothFlows.domain_open_smooth X hX.1 F hF).2.comp hPair.contMDiffOn (fun _ ht => ht)
  apply (distance_le_length g (smoothSegment_piecewiseC1 hγ hab ha hb)).trans_eq
  have hSpeed : ∀ t ∈ Icc a b, speedDef g γ t =
      Real.sqrt (g.inner p (X p) (X p)) := by
    intro t ht
    have hmem := U.ordConnected.out ha hb ht
    have hd := (((hF p).2.2.1 t hmem).hasMFDerivAt (U.isOpen.mem_nhds hmem)).mfderiv
    have hvel : mfderiv IR IE (F.curve p) t (1 : ℝ) = X (F.curve p t) := by
      rw [hd]
      change ((1 : ℝ →L[ℝ] ℝ).smulRight (X (F.curve p t))) (1 : ℝ) = _
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    dsimp only [speedDef, γ]
    rw [hvel]
    have hConstant := KillingFlow.speed_constant g X hX U (F.curve p)
      (hF p).2.2.1 t hmem 0 (hF p).1
    have hInitial : F.curve p 0 = p := (hF p).2.1
    rwa [hInitial] at hConstant
  unfold Specs.GeoEleven.LengthDistance.lengthDef
  rw [intervalIntegral.integral_congr (g := fun _ => Real.sqrt (g.inner p (X p) (X p)))
    (by rwa [uIcc_of_le hab]), intervalIntegral.integral_const, smul_eq_mul]

end Geometry

private theorem exists_limit_of_dist_bound {M : Type*} [MetricSpace M] [CompleteSpace M]
    {U : Set ℝ} {γ : ℝ → M} {b K : ℝ} (hb : b ∈ closure U) (hK : 0 ≤ K)
    (hbound : ∀ s ∈ U, ∀ t ∈ U, dist (γ s) (γ t) ≤ dist s t * K) :
    ∃ q : M, Tendsto γ (𝓝[U] b) (𝓝 q) := by
  have : (𝓝[U] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  let δ := ε / (2 * (K + 1))
  have hden : 0 < 2 * (K + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  refine ⟨γ '' (U ∩ Metric.ball b δ), ?_, ?_⟩
  · exact image_mem_map (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hδ))
  · rintro _ ⟨s, ⟨hs, hsNear⟩, rfl⟩ _ ⟨t, ⟨ht, htNear⟩, rfl⟩
    have hst : dist s t < 2 * δ := by
      have hs' := Metric.mem_ball.mp hsNear
      have ht' := Metric.mem_ball.mp htNear
      have := dist_triangle_right s t b
      linarith
    calc
      dist (γ s) (γ t) ≤ dist s t * K := hbound s hs t ht
      _ ≤ dist s t * (K + 1) := by gcongr; linarith
      _ < 2 * δ * (K + 1) := mul_lt_mul_of_pos_right hst (by positivity)
      _ = ε := by
        dsimp [δ]
        field_simp

theorem maximalFlow_global : maximalFlow_globalType := by
  intro E M _ _ _ _ _ _ _ _ _ g hg X hX F hF p
  let U := F.interval p
  let γ := F.curve p
  by_contra hproper
  obtain ⟨b, hb⟩ := nonempty_frontier_iff.mpr ⟨U.nonempty, hproper⟩
  obtain ⟨d, htop, hd, hcomplete⟩ := hg
  let : MetricSpace M := d
  let : CompleteSpace M := hcomplete
  let K := Real.sqrt (g.inner p (X p) (X p))
  have hbound (s : ℝ) (hs : s ∈ U.carrier) (t : ℝ) (ht : t ∈ U.carrier) :
      dist (γ s) (γ t) ≤ dist s t * K := by
    rcases le_total s t with hst | hts
    · rw [hd, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      exact trajectory_distance_le g hX hF p hst hs ht
    · rw [dist_comm (γ s) (γ t), hd, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact trajectory_distance_le g hX hF p hts ht hs
  obtain ⟨q, hq⟩ := exists_limit_of_dist_bound (frontier_subset_closure hb)
    (Real.sqrt_nonneg _) hbound
  change Tendsto γ (𝓝[U.carrier] b) (@nhds M d.toUniformSpace.toTopologicalSpace q) at hq
  rw [htop] at hq
  obtain ⟨W, η, hUW, hbW, hη, hEq, _⟩ :=
    SmoothFlows.extend_at_endpoint X hX.1 U γ (hF p).2.2.1 b q hb hq
  have h0 := (hF p).1
  have hη0 := (hEq h0).trans (hF p).2.1
  have hbU := ((hF p).2.2.2 W η (hUW h0) hη0 hη).1 hbW
  exact hb.2 (U.isOpen.interior_eq.symm ▸ hbU)

theorem globalIsometricFlow_exists : globalIsometricFlow_existsType := by
  intro E M _ _ _ _ _ _ _ _ _ g hg X hX
  obtain ⟨F, hF⟩ := SmoothFlows.maximalFamily_exists X hX.1
  have hU := maximalFlow_global g hg X hX F hF
  have hmem (p : M) (t : ℝ) : t ∈ (F.interval p).carrier := by
    rw [hU p]
    exact mem_univ t
  have hD : flowDomain F = univ := eq_univ_of_forall fun z => hmem z.2 z.1
  have hSmooth := (SmoothFlows.domain_open_smooth X hX.1 F hF).2
  rw [hD, contMDiffOn_univ] at hSmooth
  have hLaw (s t : ℝ) (p : M) : F.curve (F.curve p s) t = F.curve p (s + t) :=
    (SmoothFlows.lifespan_flow_law X hX.1 F hF p s (hmem p s)).2 t (hmem p (s + t))
  have hInv (t : ℝ) (p : M) : F.curve (F.curve p t) (-t) = p := by
    simpa only [add_neg_cancel, (hF p).2.1] using hLaw t (-t) p
  have hSlice (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun p => F.curve p t) :=
    hSmooth.comp (contMDiff_const.prodMk contMDiff_id)
  let f (t : ℝ) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞ :=
    ⟨⟨fun p => F.curve p t, fun p => F.curve p (-t), hInv t,
      fun p => by simpa only [neg_neg] using hInv (-t) p⟩, hSlice t, hSlice (-t)⟩
  have hPres := (KillingFlow.isKilling_iff_preservesMetric g X hX.1 F hF).mp hX
  let φ (t : ℝ) : isometryGroup g := ⟨f t, funext fun p => hPres p t (hmem p t)⟩
  exact ⟨F, φ, hF, hU, hSmooth, fun _ _ => rfl, fun p => (hF p).2.1,
    fun s t p => (hLaw s t p).symm⟩

end GeoEleven.KillingComplete
