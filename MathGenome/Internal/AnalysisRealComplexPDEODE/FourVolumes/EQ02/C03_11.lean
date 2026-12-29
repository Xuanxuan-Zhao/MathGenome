import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_11
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ChartFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
open Set Filter IsManifold
open scoped Manifold Topology ContDiff
namespace FourVolumes.EQ02.FlowBox
universe u w
set_option backward.isDefEq.respectTransparency false
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}

private lemma transverse {e : E} (he : e ≠ 0) :
    ∃ (K : Submodule ℝ E) (A : (ℝ × K) ≃L[ℝ] E), ∀ t y, A (t,y) = t • e + y.val := by
  obtain ⟨l, _, hl⟩ := exists_dual_vector ℝ e (norm_ne_zero_iff.mpr he)
  let f : E →L[ℝ] ℝ := ‖e‖⁻¹ • l
  have h : f e = 1 := by simp [f, hl, he]
  let K := LinearMap.ker f.toLinearMap
  let L : (ℝ × K) →ₗ[ℝ] E := (LinearMap.id.smulRight e).coprod K.subtype
  have aux (t : ℝ) (y : K) : f (L (t,y)) = t := by
    change f (t • e + y.val) = t
    simp [map_add, map_smul, h, show f y.val = 0 from y.property]
  have hb : Function.Bijective L := by
    constructor
    · rintro ⟨t,y⟩ ⟨s,z⟩ H
      have ht := congrArg f H
      rw [aux, aux] at ht
      subst s
      change t • e + y.val = t • e + z.val at H
      rw [show y = z from Subtype.ext (add_left_cancel H)]
    · intro x
      refine ⟨(f x, ⟨x - f x • e, ?_⟩), ?_⟩
      · change f (x - f x • e) = 0
        simp [h]
      · change f x • e + (x - f x • e) = x
        abel
  exact ⟨K, (LinearEquiv.ofBijective L hb).toContinuousLinearEquiv, fun _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma derivative {K : Submodule ℝ E} {g : ℝ × K → E} {e b : E}
    (A : (ℝ × K) ≃L[ℝ] E) (hA : ∀ t y, A (t,y) = t • e + y.val)
    (hg : ContDiffAt ℝ ∞ g 0) (ht : HasDerivAt (fun t => g (t,0)) e 0)
    (hy : ∀ᶠ y : K in 𝓝 0, g (0,y) = b + y.val) :
    HasFDerivAt g (A : (ℝ × K) →L[ℝ] E) 0 := by
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt
  have ht' := (hd.comp (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) (0 : K))).unique
    ht.hasFDerivAt
  have hy' := (hd.comp (0 : K) (hasFDerivAt_prodMk_right (0 : ℝ) (0 : K))).unique
    ((K.subtypeL.hasFDerivAt.const_add b).congr_of_eventuallyEq hy)
  convert hd using 1
  apply ContinuousLinearMap.ext
  rintro ⟨t,y⟩
  have h₁ := DFunLike.congr_fun ht' t
  have h₂ := DFunLike.congr_fun hy' y
  change fderiv ℝ g 0 (t,0) = t • e at h₁
  change fderiv ℝ g 0 (0,y) = y.val at h₂
  change A (t,y) = _
  rw [hA, ← h₁, ← h₂, ← map_add]
  simp

private lemma inverse {K : Submodule ℝ E} {g : ℝ × K → E}
    {A : (ℝ × K) ≃L[ℝ] E} (Q : ℝ × K → Prop)
    (hg : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ g z ∧ Q z)
    (hd : HasFDerivAt g (A : (ℝ × K) →L[ℝ] E) 0) :
    ∃ d : OpenPartialHomeomorph (ℝ × K) E, (d : ℝ × K → E) = g ∧
      0 ∈ d.source ∧ (∀ z ∈ d.source, Q z) ∧ (∀ z ∈ d.source, ContDiffAt ℝ ∞ g z) ∧
      ∀ y ∈ d.target, ContDiffAt ℝ ∞ d.symm y := by
  let := FiniteDimensional.complete ℝ (ℝ × K)
  have h := hg.self_of_nhds.1
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := h.toOpenPartialHomeomorph g hd hn
  have ho := (h.continuousAt_fderiv hn)
  rw [ContinuousAt, hd.fderiv] at ho
  obtain ⟨U, hU, hu, h0⟩ := mem_nhds_iff.mp (hg.and (ho A.nhds))
  let d := e.restrOpen U hu
  refine ⟨d, rfl, ⟨h.mem_toOpenPartialHomeomorph_source hd hn,h0⟩,
    fun z hz => (hU hz.2).1.2, fun z hz => (hU hz.2).1.1, ?_⟩
  intro y hy
  obtain ⟨⟨hs,_⟩, B, hb⟩ := hU (d.map_target hy).2
  apply d.contDiffAt_symm (f₀' := B) hy _ hs
  rw [hb]
  exact (hs.differentiableAt (by simp)).hasFDerivAt

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
private lemma velocity {K : Submodule ℝ E} {d : OpenPartialHomeomorph (ℝ × K) M}
    {P : ℝ × K → M} (heq : EqOn d P d.source)
    (hs : ∀ x ∈ d.target, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ × K) ∞ d.symm x)
    (h : ∀ z ∈ d.source, IsMIntegralCurveAt (fun t => P (t,z.2)) v z.1)
    (x : M) (hx : x ∈ d.target) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ × K) d.symm x (v x) = (1,0) := by
  obtain ⟨⟨s,y⟩, hz, rfl⟩ : ∃ z ∈ d.source, P z = x :=
    ⟨_, d.map_target hx, (heq (d.map_target hx)).symm.trans (d.right_inv hx)⟩
  have ht := (h _ hz).self_of_nhds
  have hd := ((hs _ hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := hasMFDerivAt_iff_hasFDerivAt.mp (hd.comp s ht)
  have he : (fun t : ℝ => (t,y)) =ᶠ[𝓝 s] d.symm ∘ (fun t => P (t,y)) := by
    filter_upwards [(continuous_id.prodMk (continuous_const (y := y))).continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds hz)] with t ht
    exact (d.left_inv ht).symm.trans (congrArg d.symm (heq ht))
  have eq := (hc.congr_of_eventuallyEq he).unique (hasFDerivAt_prodMk_left s y)
  have H := congrArg (fun L : ℝ →L[ℝ] ℝ × K => L 1) eq
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ × K) d.symm (P (s,y))
    ((1 : ℝ) • v (P (s,y))) = (1,0) at H
  rw [one_smul] at H
  exact H

set_option maxHeartbeats 1200000 in
theorem straightening : FlowBoxSpec.straightening.{u,w} := by
  intro E _ _ _ M _ _ _ _ v hv a
  constructor
  swap
  · rintro ⟨K,c,ha,_,_,h⟩ hzero
    have eq := h a ha
    rw [hzero, map_zero] at eq
    exact zero_ne_one (congrArg (fun p : ℝ × K => p.1) eq)
  intro ha
  obtain ⟨K,A,hA⟩ := transverse (E := E) (e := v a) ha
  obtain ⟨D, Φ, ho, hs, hsol, _⟩ := ChartFlow.flow hv
  let c := chartAt E a
  have hca : a ∈ c.source := mem_chart_source E a
  have hat := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) a
  let Y := fun y : K => c a + y.val
  let X := c.symm ∘ Y
  let R := fun z : ℝ × K => (z.1, X z.2)
  let P := Φ ∘ R
  let g := c ∘ P
  have y0 : Y 0 = c a := by simp [Y]
  have x0 : X 0 = a := by simp only [X, Function.comp_apply, y0, c.left_inv hca]
  have p0 : P 0 = a := by
    change Φ (0, X 0) = a
    rw [x0]
    exact (hsol a).2.2.1
  have hY : ContDiff ℝ ∞ Y := contDiff_const.add K.subtypeL.contDiff
  have nearY := hY.continuous.continuousAt.eventually
    (c.open_target.eventually_mem (show Y 0 ∈ c.target by rw [y0]; exact c.map_source hca))
  have smR (z : ℝ × K) (hz : Y z.2 ∈ c.target) :
      ContMDiffAt 𝓘(ℝ,ℝ × K) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) ∞ R z :=
    contDiffAt_fst.contMDiffAt.prodMk (((contMDiffAt_symm_of_mem_maximalAtlas hat hz).comp _
      hY.contDiffAt.contMDiffAt).comp z contDiffAt_snd.contMDiffAt)
  have smP (z : ℝ × K) (hz : Y z.2 ∈ c.target) (hD : R z ∈ D) :
      ContMDiffAt 𝓘(ℝ,ℝ × K) 𝓘(ℝ,E) ∞ P z :=
    (hs.contMDiffAt (ho.mem_nhds hD)).comp z (smR z hz)
  have hD0 : R 0 ∈ D := by
    change ((0 : ℝ), X 0) ∈ D
    rw [x0]
    exact (hsol a).2.1
  have near : ∀ᶠ z in 𝓝 (0 : ℝ × K), ContDiffAt ℝ ∞ g z ∧ P z ∈ c.source ∧ R z ∈ D := by
    filter_upwards [continuousAt_snd.eventually nearY,
      (smR 0 nearY.self_of_nhds).continuousAt.eventually (ho.eventually_mem hD0),
      (smP 0 nearY.self_of_nhds hD0).continuousAt.eventually
        (c.open_source.eventually_mem (show P 0 ∈ c.source by rw [p0]; exact hca))] with z hy hd hp
    exact ⟨contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hat hp).comp z (smP z hy hd)), hp, hd⟩
  have ht : HasDerivAt (fun t => g (t,0)) (show E from v a) 0 := by
    let J := {t : ℝ | P (t,0) ∈ c.source ∧ R (t,0) ∈ D}
    have hj : J ∈ 𝓝 (0 : ℝ) :=
      (continuous_id.prodMk (continuous_const (y := (0 : K)))).continuousAt.preimage_mem_nhds
        (near.mono (fun _ h => h.2))
    have sol : IsMIntegralCurveOn (fun t => P (t,0)) v J :=
      (hsol (X 0)).2.2.2.1.mono (fun _ h => h.2)
    have hd := ((ChartPaths.chart_iff a (fun _ h => h.1)).mp sol 0
      (mem_of_mem_nhds hj)).hasDerivAt hj
    have H : tangentCoordChange 𝓘(ℝ,E) (P 0) a (P 0) (v (P 0)) = (show E from v a) := by
      rw [p0, tangentCoordChange_self (mem_extChartAt_source ..)]
    exact H ▸ hd
  have hy : ∀ᶠ y : K in 𝓝 0, g (0,y) = c a + y.val := by
    filter_upwards [nearY] with y hy
    change c (Φ (0,X y)) = Y y
    rw [show Φ (0, X y) = X y from (hsol (X y)).2.2.1]
    exact c.right_inv hy
  have hd := derivative A hA near.self_of_nhds.1 ht hy
  obtain ⟨e, he, he0, heQ, heg, hei⟩ := inverse (fun z => P z ∈ c.source ∧ R z ∈ D) near hd
  let d := e.trans c.symm
  have eq : EqOn d P d.source := by
    intro z hz
    change c.symm (e z) = P z
    rw [he]
    exact c.left_inv (heQ z hz.1).1
  have hd0 : (0 : ℝ × K) ∈ d.source := by
    refine ⟨he0, ?_⟩
    change e 0 ∈ c.target
    rw [he]
    exact c.map_source (heQ 0 he0).1
  have hda : a ∈ d.target := (eq hd0 |>.trans p0) ▸ d.map_source hd0
  have hinv : ∀ x ∈ d.target, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ × K) ∞ d.symm x := by
    intro x hx
    exact (hei (c x) hx.2).contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hat hx.1)
  refine ⟨K,d.symm,hda,fun x hx => (hinv x hx).contMDiffWithinAt, ?_,
    velocity eq hinv ?_⟩
  · intro z hz
    have hgz : ContDiffAt ℝ ∞ g z := by
      exact heg z hz.1
    have hes : ContDiffAt ℝ ∞ e z := he.symm ▸ hgz
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hat hz.2).comp z
      hes.contMDiffAt).contMDiffWithinAt
  · intro z hz
    apply (hsol (X z.2)).2.2.2.1.isMIntegralCurveAt
    exact (continuous_id.prodMk (continuous_const (y := X z.2))).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (heQ z hz.1).2)

theorem leavingChart : FlowBoxSpec.leavingChart.{u,w} :=
  ⟨ChartPaths.maximal, ChartFlow.flow, straightening⟩

end FourVolumes.EQ02.FlowBox
