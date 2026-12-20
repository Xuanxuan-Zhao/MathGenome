import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Flow
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.MaximalFlow
import MathGenome.Internal.ODEDynamics.D13Unified.Ch04.CompactEscape

open Set Filter
open scoped Topology ContDiff

namespace Geo0702.Flow

open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MapData SmoothManifolds.TangentBundleData
open SmoothManifolds.MaximalFlowData SmoothManifolds.MaximalFlow
open Geo0702.FlowData D13Unified

universe u v

theorem autonomous_flow : Specs.Geo0702.Core.Flow.AutonomousFlow.{u} :=
  ⟨maximal_family_exists, IntegralCurves.maximal_unique, domain_open_smooth,
    lifespan_flow_law, time_diffeomorph⟩

theorem compact_manifold_continuation :
    Specs.Geo0702.Core.Flow.CompactManifoldContinuation.{u} := by
  intro n M _ S B X F hF x b K hK hb
  have hOpen := (domain_open_smooth S B X F hF).1
  have hZero : ({0} : Set ℝ) ×ˢ K ⊆ flowDomain F := by
    rintro ⟨s, p⟩ ⟨hs, _⟩
    obtain rfl : s = 0 := mem_singleton_iff.mp hs
    exact (hF p).1
  obtain ⟨U, V, hU, _, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hOpen hZero
  have hNear : IsOpen {s : ℝ | b - s ∈ U} :=
    hU.preimage (continuous_const.sub continuous_id)
  obtain ⟨s, hsU, hsI, hsK⟩ := mem_closure_iff.mp hb _ hNear
    (show b - b ∈ U by simpa only [sub_self] using h0U (mem_singleton 0))
  have hRestart : b - s ∈ (F.interval (F.curve x s)).carrier :=
    hUV (show (b - s, F.curve x s) ∈ U ×ˢ V from ⟨hsU, hKV hsK⟩)
  rw [(lifespan_flow_law S B X F hF x s hsI).1] at hRestart
  change s + (b - s) ∈ (F.interval x).carrier at hRestart
  simpa only [add_sub_cancel] using hRestart

open Specs.D13Unified.Ch01.SolutionConcepts
open Specs.D13Unified.Ch04.MaximalSolutionMap

theorem compact_ode_continuation :
    Specs.Geo0702.Core.Flow.CompactODEContinuation.{u} := by
  intro E _ _ _ F hF I x hx b K hK hKD hb
  obtain ⟨s, hs⟩ := I.nonempty
  obtain ⟨hy, _, _, hMax, _, hExt, _⟩ := ODE.canonical_solution F hF s (x s) (hx.2.1 s hs)
  obtain ⟨hIJ, heq⟩ := hExt I x ⟨hx, hs, rfl⟩
  refine ⟨maximalIntervalValue F s (x s), solutionCurveValue F s (x s), ?_, hIJ, heq, hy⟩
  by_contra hbJ
  let A : Set ℝ := {t | t ∈ I.carrier ∧ (t, x t) ∈ K}
  let l := 𝓝[A] b
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb
  have hA : A ∈ l := self_mem_nhdsWithin
  have hJ : (maximalIntervalValue F s (x s)).carrier ∈ l :=
    mem_of_superset hA (fun _ ht => hIJ ht.1)
  have hEsc := Ch04.CompactEscape.maximal_compact_escape F hF
    ⟨maximalIntervalValue F s (x s), solutionCurveValue F s (x s), hy⟩
    hMax b hbJ l nhdsWithin_le_nhds hJ K hK hKD
  have hFalse : ∀ᶠ t in l, False := by
    filter_upwards [hEsc, hA] with t ht htA
    apply ht
    change (t, (maximalDataValue F s (x s)).curve t) ∈ K
    rw [heq htA.1]
    exact htA.2
  exact hFalse.exists.choose_spec

open D13Unified.Ch06.C1Dependence
open Specs.D13Unified.Ch01.AutonomousParameters

theorem local_time_dependent_flow : Specs.Geo0702.Core.Flow.LocalTimeDependentFlow.{u,v} := by
  intro n M _ P _ _ _ S B X e he t₀ x₀ p₀ hx₀ h₀
  obtain ⟨f, hf, hCoeff⟩ := X.smooth e he
  let Ω : Set ((ℝ × ModelData.Euclidean n) × P) :=
    {q | euclideanModelPoint q.1.2 ∈ e.target ∧
      ((q.1.1, e.symm (euclideanModelPoint q.1.2)), q.2) ∈ X.domain}
  have hTarget : IsOpen {q : (ℝ × ModelData.Euclidean n) × P |
      euclideanModelPoint q.1.2 ∈ e.target} :=
    (chartStateDomain_isOpen e).preimage (continuous_snd.comp continuous_fst)
  have hLift : ContinuousOn
      (fun q : (ℝ × ModelData.Euclidean n) × P =>
        ((q.1.1, e.symm (euclideanModelPoint q.1.2)), q.2))
      {q | euclideanModelPoint q.1.2 ∈ e.target} := by
    refine (continuous_fst.fst.continuousOn.prodMk ?_).prodMk continuous_snd.continuousOn
    exact e.continuousOn_symm.comp
      (((continuous_euclideanModelPoint n).comp (continuous_snd.comp continuous_fst)).continuousOn)
      (fun _ hq => hq)
  have hΩ : IsOpen Ω :=
    hLift.isOpen_inter_preimage hTarget X.isOpen_domain
  let F : ParameterODE (ModelData.Euclidean n) P :=
    ⟨Ω, hΩ, fun q => f q, hf.continuousOn.domRestrict⟩
  have hEval {q : (ℝ × ModelData.Euclidean n) × P} (hq : q ∈ F.domain) : field F q = f q := by
    rcases q with ⟨⟨t, x⟩, p⟩
    exact dite_eq_left hq
  have hSmooth : ContDiffOn ℝ ∞ (field F) F.domain :=
    hf.congr (fun _ hq => hEval hq)
  have hLip := F.locallyLipschitzInState_of_contDiffOn (hSmooth.of_le (by simp))
  let q₀ : (ℝ × ModelData.Euclidean n) × P := ((t₀, (e x₀).val), p₀)
  have hq₀ : q₀ ∈ F.domain :=
    ⟨e.map_source hx₀, by
      change ((t₀, e.symm (e x₀)), p₀) ∈ X.domain
      simpa only [e.left_inv hx₀] using h₀⟩
  have hDiag : (t₀, q₀) ∈ parameterSolutionDomainValue F :=
    ⟨hq₀, (ParameterODE.solutionValue_ivp F hLip t₀ (e x₀).val p₀ hq₀).2.1⟩
  obtain ⟨hOpen, hCD⟩ := Ch06.CkDependence.joint_smooth F hSmooth
  obtain ⟨V, W, hV, htV, hW, hqW, hVW⟩ :=
    mem_nhds_prod_iff'.mp (hOpen.mem_nhds hDiag)
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds htV)
  let T := Ioo a b
  let U := W ∩ (fun q : (ℝ × ModelData.Euclidean n) × P => q.1.1) ⁻¹' T
  have hTU : T ×ˢ U ⊆ parameterSolutionDomainValue F :=
    fun _ hz => hVW ⟨hab hz.1, hz.2.1⟩
  refine ⟨T, U, isOpen_Ioo, ⟨ha, hb⟩, ordConnected_Ioo,
    hW.inter (isOpen_Ioo.preimage continuous_fst.fst), ⟨hqW, ha, hb⟩,
    solution F, hCD.mono hTU, ?_⟩
  intro q hq
  have hsT : q.1.1 ∈ T := hq.2
  have hqF : q ∈ F.domain := (hTU (show (q.1.1, q) ∈ T ×ˢ U from ⟨hsT, hq⟩)).1
  have hivp := ParameterODE.solutionValue_ivp F hLip q.1.1 q.1.2 q.2 hqF
  let y : ℝ → ModelData.Euclidean n := fun t => solution F (t, q)
  let γ : ℝ → M := fun t => e.symm (euclideanModelPoint (y t))
  have hmem (t : ℝ) (ht : t ∈ T) : (t, q) ∈ parameterSolutionDomainValue F :=
    hTU (show (t, q) ∈ T ×ˢ U from ⟨ht, hq⟩)
  have hGraph (t : ℝ) (ht : t ∈ T) : ((t, y t), q.2) ∈ F.domain :=
    (ParameterODE.solutionValue_on_domain F hLip t q.1.1 q.1.2 q.2 (hmem t ht)).2
  have hStay (t : ℝ) (ht : t ∈ T) : euclideanModelPoint (y t) ∈ e.target :=
    (hGraph t ht).1
  have hy (t : ℝ) (ht : t ∈ T) : ContDiffAt ℝ ∞ y t :=
    (hCD.contDiffAt (hOpen.mem_nhds (hmem t ht))).comp t
      (contDiffAt_id.prodMk contDiffAt_const)
  have hCont : ContinuousOn γ T := by
    intro t ht
    have hPoint : ContinuousAt (fun s => euclideanModelPoint (y s)) t :=
      (continuous_euclideanModelPoint n).continuousAt.comp (hy t ht).continuousAt
    exact (ContinuousAt.comp (f := fun s => euclideanModelPoint (y s))
      (e.continuousAt_symm (hStay t ht)) hPoint).continuousWithinAt
  refine ⟨hsT, hivp.2.2, hStay, hCont, fun t ht => (hGraph t ht).2, ?_⟩
  intro t ht d hd hpd
  change γ t ∈ d.source at hpd
  change ContDiffAt ℝ ∞ (fun s => (d (γ s)).val) t ∧
    HasDerivAt (fun s => (d (γ s)).val)
      (B.fiberCoordinates.equiv d hd (γ t) hpd (X.val t (γ t) q.2)) t
  have hp : γ t ∈ e.source := e.map_target (hStay t ht)
  have hCoord : (fun s => (e (γ s)).val) =ᶠ[𝓝 t] y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact congrArg Subtype.val (e.right_inv (hStay s hs))
  have hVel : field F ((t, y t), q.2) =
      B.fiberCoordinates.equiv e he (γ t) hp (X.val t (γ t) q.2) := by
    rw [hEval (hGraph t ht)]
    have hEq : (e (γ t)).val = y t := congrArg Subtype.val (e.right_inv (hStay t ht))
    rw [← hEq]
    exact hCoeff t (γ t) q.2 hp (hGraph t ht).2
  have hDer : HasDerivAt (fun s => (e (γ s)).val)
      (B.fiberCoordinates.equiv e he (γ t) hp (X.val t (γ t) q.2)) t :=
    ((Ch06.C1Dependence.terminal_derivative F (hSmooth.of_le (by simp))
      t q.1.1 q.1.2 q.2 (hmem t ht)).congr_of_eventuallyEq hCoord).congr_deriv hVel
  obtain ⟨O, hO, hpO, G, hG, hRep⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 e he d hd) hp hpd
  have hGAt := hG.contDiffAt (hO.mem_nhds hpO)
  have hEq := hRep.comp_tendsto (hCont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hJac := TangentBundle.transition_jacobian S B.fiberCoordinates e d he hd
    (γ t) hp hpd O G hO hpO hG hRep (X.val t (γ t) q.2)
  refine ⟨(hGAt.comp t ((hy t ht).congr_of_eventuallyEq hCoord)).congr_of_eventuallyEq hEq.symm, ?_⟩
  rw [hJac]
  exact ((hGAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hDer)
    |>.congr_of_eventuallyEq hEq.symm

end Geo0702.Flow
