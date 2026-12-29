import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ChartFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ChartPaths
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.SmoothData
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
open IsManifold
open Set Filter D13Unified
open scoped Manifold Topology ContDiff
namespace FourVolumes.EQ02.ChartFlow
universe u w
set_option backward.isDefEq.respectTransparency false
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
variable (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))

include hv
private lemma coord (a : M) :
    ContDiffOn ℝ ∞ (fun z => tangentCoordChange 𝓘(ℝ,E) ((chartAt E a).symm z) a
      ((chartAt E a).symm z) (v ((chartAt E a).symm z))) (chartAt E a).target := by
  let V := fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)
  intro z hz
  have h₁ := contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) a) hz
  have hm := (TangentBundle.mem_chart_source_iff (V ((chartAt E a).symm z)) (V a)).mpr
    ((chartAt E a).map_target hz)
  have h₂ := contMDiffAt_extChartAt' (I := (𝓘(ℝ,E)).prod 𝓘(ℝ,E)) (n := ∞) (x := V a) hm
  exact (contMDiffAt_iff_contDiffAt.mp
    (h₂.comp z (hv.contMDiffAt.comp z h₁))).snd.contDiffWithinAt


private structure Family (v : (x : M) → TangentSpace 𝓘(ℝ,E) x) where
  I : M → Set ℝ
  γ : M → ℝ → M
  op : ∀ x, IsOpen (I x)
  ord : ∀ x, OrdConnected (I x)
  zero : ∀ x, 0 ∈ I x
  init : ∀ x, γ x 0 = x
  sol : ∀ x, IsMIntegralCurveOn (γ x) v (I x)
  max : ∀ x (J : Set ℝ) (η : ℝ → M), OrdConnected J → 0 ∈ J → η 0 = x →
    IsMIntegralCurveOn η v J → J ⊆ I x ∧ EqOn (γ x) η J

variable (A : Family v)

private def Good (A : Family v) (z : ℝ × M) : Prop :=
  {p : ℝ × M | p.1 ∈ A.I p.2} ∈ 𝓝 z ∧
  ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun p => A.γ p.2 p.1) z

private lemma restart (x : M) {s t : ℝ} (hs : s ∈ A.I x)
    (ht : t - s ∈ A.I (A.γ x s)) :
    t ∈ A.I x ∧ A.γ x t = A.γ (A.γ x s) (t - s) := by
  obtain ⟨J, η, _, hj, _, _, he, hm⟩ := ChartPaths.maximal hv s (A.γ x s)
  obtain ⟨h₁, h₂⟩ := hm _ _ (A.ord x) hs rfl (A.sol x)
  obtain ⟨h₃, h₄⟩ := hm _ _ ((A.ord (A.γ x s)).preimage_mono
    (show Monotone (fun u : ℝ => u - s) from fun _ _ h => sub_le_sub h le_rfl))
    (by change s - s ∈ A.I (A.γ x s); rw [sub_self]; exact A.zero _)
    (by simp [A.init]) (isMIntegralCurveOn_comp_sub (dt := s) |>.mpr (A.sol (A.γ x s)))
  obtain ⟨h₅, h₆⟩ := A.max x J η hj (h₁ (A.zero x)) ((h₂ (A.zero x)).trans (A.init x)) he
  exact ⟨h₅ (h₃ ht), (h₆ (h₃ ht)).trans (h₄ ht)⟩

set_option maxHeartbeats 1000000 in
private lemma short (a : M) : ∀ᶠ z in 𝓝 ((0 : ℝ), a), Good A z := by
  let c := chartAt E a
  let f : E → E := fun z => tangentCoordChange 𝓘(ℝ,E) (c.symm z) a
    (c.symm z) (v (c.symm z))
  have hf : ContDiffOn ℝ ∞ f c.target := coord hv a
  let F : ParameterODE E ℝ := {
    domain := {q | q.1.2 ∈ c.target}
    isOpen_domain := c.open_target.preimage continuous_fst.snd
    field := fun q => f q.val.1.2
    continuous_field := hf.continuousOn.comp_continuous continuous_subtype_val.fst.snd
      (fun q => q.property) }
  have hF : ContDiffOn ℝ ∞ (fun z => F.eval z.1.1 z.1.2 z.2) F.domain := by
    apply (hf.comp contDiffOn_fst.snd (fun _ h => h)).congr
    exact fun z hz => Canonical.parameter_eval_mem F _ _ _ hz
  obtain ⟨hl, ho, hd, ht, _⟩ := SmoothData.smooth F hF
  have hL := (Canonical.parameter_lipschitz_iff F).mp hl
  let Q := fun p : ℝ × M => (p.1, (((0 : ℝ), c p.2), (0 : ℝ)))
  let U := fun p : ℝ × M => solutionValue F p.1 0 (c p.2) 0
  have hQ (p : ℝ × M) (hp : p.2 ∈ c.source) :
      ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ × ((ℝ × E) × ℝ)) ∞ Q p :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_const.prodMk_space
      ((contMDiffAt_of_mem_maximalAtlas
        (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) a) hp).comp p
          contMDiffAt_snd)).prodMk_space contMDiffAt_const)
  have mem (p : ℝ × M) (hp : Q p ∈ solutionDomain F) : U p ∈ c.target :=
    (F.solutionValue_on_domain hL p.1 0 (c p.2) 0 hp).2
  have agree (p : ℝ × M) (hc : p.2 ∈ c.source) (hp : Q p ∈ solutionDomain F) :
      p.1 ∈ A.I p.2 ∧ A.γ p.2 p.1 = c.symm (U p) := by
    let J := F.maximalInterval 0 (c p.2) 0
    let u := fun t => U (t, p.2)
    have hi := F.solutionValue_ivp hL 0 (c p.2) 0 hp.1
    have hmem (t : ℝ) (h : t ∈ J.carrier) : u t ∈ c.target :=
      mem (t, p.2) ⟨hp.1, h⟩
    have hs : IsMIntegralCurveOn (c.symm ∘ u) v J.carrier := by
      apply (ChartPaths.chart_iff a (fun t h => c.map_target (hmem t h))).mpr
      intro t h
      have H : HasDerivAt u (F.eval t (u t) 0) t := ht (Q (t, p.2)) ⟨hp.1, h⟩
      rw [Canonical.parameter_eval_mem F t (u t) 0 (hmem t h)] at H
      exact H.hasDerivWithinAt.congr (fun s hs => c.right_inv (hmem s hs))
        (c.right_inv (hmem t h))
    have he : u 0 = c p.2 := hi.2.2
    obtain ⟨h₁, h₂⟩ := A.max p.2 _ _ J.ordConnected hi.2.1
      (show (c.symm ∘ u) 0 = p.2 by rw [Function.comp_apply, he, c.left_inv hc]) hs
    exact ⟨h₁ hp.2, h₂ hp.2⟩
  have ha : a ∈ c.source := mem_chart_source _ _
  have h0 : Q (0, a) ∈ solutionDomain F :=
    ⟨c.map_source ha, (F.solutionValue_ivp hL 0 (c a) 0 (c.map_source ha)).2.1⟩
  have near (p : ℝ × M) (hc : p.2 ∈ c.source) (hp : Q p ∈ solutionDomain F) :
      ∀ᶠ q in 𝓝 p, q.2 ∈ c.source ∧ Q q ∈ solutionDomain F :=
    (continuousAt_snd.eventually (c.open_source.eventually_mem hc)).and
      ((hQ p hc).continuousAt.eventually (ho.eventually_mem hp))
  filter_upwards [near (0,a) ha h0] with p h
  have H := (near p h.1 h.2).mono fun q hq => agree q hq.1 hq.2
  have hu : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ U p :=
    (hd.contDiffAt (ho.mem_nhds h.2)).contMDiffAt.comp p (hQ p h.1)
  exact ⟨H.mono (fun _ h => h.1), ((contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) a) (mem p h.2)).comp p hu
      ).congr_of_eventuallyEq (H.mono fun _ h => h.2)⟩

private lemma step (x : M) (s t : ℝ) (hs : Good A (s,x))
    (ht : Good A (t-s, A.γ x s)) : Good A (t,x) := by
  let K := fun p : ℝ × M => (s, p.2)
  let R := fun p : ℝ × M => (p.1 - s, A.γ p.2 s)
  have hk : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) ∞ K (t,x) :=
    contMDiffAt_const.prodMk contMDiffAt_snd
  have hsub : ContDiffAt ℝ ∞ (fun z : ℝ => z - s) t :=
    contDiffAt_id.sub contDiffAt_const
  have hr : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) ∞ R (t,x) :=
    (hsub.contMDiffAt.comp (t,x) contMDiffAt_fst).prodMk (hs.2.comp (t,x) hk)
  have H : ∀ᶠ p in 𝓝 (t,x), p.1 ∈ A.I p.2 ∧ A.γ p.2 p.1 = A.γ (A.γ p.2 s) (p.1-s) := by
    filter_upwards [hk.continuousAt.preimage_mem_nhds hs.1,
      hr.continuousAt.preimage_mem_nhds ht.1] with p hp hq
    exact restart hv A p.2 (s := s) hp hq
  have hc : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      ((fun p : ℝ × M => A.γ p.2 p.1) ∘ R) (t,x) := ht.2.comp (t,x) hr
  exact ⟨H.mono fun _ h => h.1, hc.congr_of_eventuallyEq (H.mono fun _ h => h.2)⟩

private lemma propagate (x : M) (t : ℝ) (ht : t ∈ A.I x) : Good A (t,x) := by
  have hi := isPreconnected_iff_ordConnected.mpr (A.ord x)
  have H := hi.induction₂ (fun s u => Good A (s,x) ↔ Good A (u,x))
    (by
      intro s hs
      have hc := (A.sol x).continuousWithinAt hs
      have h₁ : ContinuousWithinAt (fun u => (u-s, A.γ x s)) (A.I x) s :=
        (continuousWithinAt_id.sub continuousWithinAt_const).prodMk continuousWithinAt_const
      have h₂ : ContinuousWithinAt (fun u => (s-u, A.γ x u)) (A.I x) s :=
        (continuousWithinAt_const.sub continuousWithinAt_id).prodMk hc
      have h := short hv A (A.γ x s)
      rw [← sub_self s] at h
      filter_upwards [h₁.eventually h, h₂.eventually h] with u hu hv'
      exact ⟨fun h => step hv A x s u h hu, fun h => step hv A x u s h hv'⟩)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (A.zero x) ht
  exact H.mp (short hv A x).self_of_nhds

omit hv in
private lemma family_exists
    (h : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    Nonempty (Family v) := by
  choose I γ ho hi hz he hs hm using ChartPaths.maximal h 0
  exact ⟨⟨I, γ, ho, hi, hz, he, hs, hm⟩⟩

omit hv in
theorem flow : ChartFlowSpec.flow.{u,w} := by
  intro E _ _ _ M _ _ _ _ v hv
  obtain ⟨A⟩ := family_exists hv
  let D := {p : ℝ × M | p.1 ∈ A.I p.2}
  have ho : IsOpen D := isOpen_iff_mem_nhds.mpr fun p hp => (propagate hv A p.2 p.1 hp).1
  refine ⟨D, fun p => A.γ p.2 p.1, ho,
    fun p hp => (propagate hv A p.2 p.1 hp).2.contMDiffWithinAt,
    fun x => ⟨A.ord x, A.zero x, A.init x, A.sol x, A.max x⟩, ?_⟩
  intro hM
  obtain ⟨U, V, hu, _, h₀, hV, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := M)) ho
    (by rintro ⟨t,x⟩ ⟨ht,_⟩; change t = 0 at ht; subst t; exact A.zero x)
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h₀ (mem_singleton _)))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hU
  have localSol : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε) :=
    fun x => ⟨A.γ x, A.init x, (A.sol x).mono
      (fun t ht => hsub (a := (t,x)) ⟨hU ht, hV (mem_univ x)⟩)⟩
  apply eq_univ_of_forall
  rintro ⟨t,x⟩
  obtain ⟨γ, he, hs⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn
    (hv.of_le (by simp)) hε localSol x
  exact (A.max x univ γ ordConnected_univ (mem_univ _) he
    (hs.isMIntegralCurveOn _)).1 (mem_univ t)

end FourVolumes.EQ02.ChartFlow
