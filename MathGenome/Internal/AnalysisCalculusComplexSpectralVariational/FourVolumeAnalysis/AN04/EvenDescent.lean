import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.EvenDescent
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Branching
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereRationality
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.ScalarSphereBridge
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Batteries.Tactic.OpenPrivate

open Filter Set D12Complex D12Complex.Surfaces D12Complex.TorusSurface
open scoped Topology

namespace FourVolumeAnalysis.AN04.EvenDescent
open private coordinate_open coordinate_inverse_continuous coordinate_continuousAt
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem regular {f g : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hn : deriv f a ≠ 0) (hg : DifferentiableAt ℂ (g ∘ f) a) :
    DifferentiableAt ℂ g (f a) := by
  have hd := hf.hasStrictDerivAt
  let v := hd.localInverse f _ a hn
  have hv : v (f a) = a := (hd.eventually_left_inverse hn).self_of_nhds
  have h : DifferentiableAt ℂ (g ∘ f) (v (f a)) := by rw [hv]; exact hg
  have hc : DifferentiableAt ℂ ((g ∘ f) ∘ v) (f a) :=
    h.comp _ (hd.to_localInverse hn).hasDerivAt.differentiableAt
  exact hc.congr_of_eventuallyEq ((hd.eventually_right_inverse hn).mono
    fun x hx => congrArg g hx.symm)

/-- Analyticity descends through a nonconstant holomorphic germ, including
at its critical point. Openness transfers continuity and the punctured
neighborhood consists of regular points upstairs. -/
theorem descendGerm {f g : ℂ → ℂ} {a : ℂ} (hf : HolomorphicGermAt f a)
    (hn : ¬ ∀ᶠ x in 𝓝 a, f x = f a) (hg : HolomorphicGermAt (g ∘ f) a) :
    HolomorphicGermAt g (f a) := by
  have ha := hf.analyticAt
  have ho := ha.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  have hc : ContinuousAt g (f a) :=
    (tendsto_map'_iff.mpr hg.differentiableAt.continuousAt.tendsto).mono_left ho
  have hd : ∀ᶠ x in 𝓝[≠] a, deriv f x ≠ 0 := by
    apply ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hz
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
      (hz.and ((holomorphicGermAt_iff_eventually _ _).mp hf))
    apply hn
    filter_upwards [Metric.ball_mem_nhds a hr] with x hx
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
      (fun y hy => (h hy).2.differentiableWithinAt) (fun _ hy => (h hy).1)
      hx (Metric.mem_ball_self hr)
  have hp : ∀ᶠ y in 𝓝[≠] f a, DifferentiableAt ℂ g y := by
    rw [eventually_nhdsWithin_iff]
    apply Eventually.filter_mono ho
    rw [eventually_map]
    filter_upwards [eventually_nhdsWithin_iff.mp hd, ha.eventually_analyticAt,
      (holomorphicGermAt_iff_eventually _ _).mp hg] with x hx hx' hgx
    intro hne
    exact regular hx' (hx (fun he => hne (congrArg f he))) hgx
  exact (holomorphicGermAt_iff_eventually _ _).mpr
    ((Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hp hc
      ).eventually_analyticAt.mono fun _ h => h.differentiableAt)

theorem descendSphereGerm {F : ℂ → RiemannSphere} {G : RiemannSphere → RiemannSphere}
    {a : ℂ} (hf : PlaneSphereHolomorphicAt F a)
    (hn : ¬ ∀ᶠ x in 𝓝 a, F x = F a)
    (hg : PlaneSphereHolomorphicAt (G ∘ F) a) : SphereHolomorphicAt G (F a) := by
  obtain ⟨hF, c, hc, hf⟩ := hf
  let f := fun x => sphereCoordinate c (F x)
  let H := G ∘ (sphereCoordinate c).symm
  have he : ∀ᶠ x in 𝓝 a, (sphereCoordinate c).symm (f x) = F x := by
    filter_upwards [hF ((coordinate_open c).mem_nhds hc)] with x hx
    exact (sphereCoordinate c).left_inv hx
  have hn' : ¬ ∀ᶠ x in 𝓝 a, f x = f a := by
    intro h
    apply hn
    filter_upwards [he, h] with x hx hx'
    exact hx.symm.trans ((congrArg _ hx').trans he.self_of_nhds)
  have hh : PlaneSphereHolomorphicAt (H ∘ f) a :=
    hg.congr (he.mono fun x hx => congrArg G hx.symm)
  obtain ⟨hH, d, hd, h⟩ := hh
  apply planeSphereHolomorphicAt_of_sphere_chart c hc
  have ho : 𝓝 (f a) ≤ map f (𝓝 a) :=
    hf.analyticAt.eventually_constant_or_nhds_le_map_nhds.resolve_left hn'
  have ht : Tendsto H (map f (𝓝 a)) (𝓝 (H (f a))) := tendsto_map'_iff.mpr hH
  exact ⟨ht.mono_left ho, d, hd,
    descendGerm (f := f) (g := fun w => sphereCoordinate d (H w)) hf hn' h⟩

theorem descent : Specs.FourVolumeAnalysis.AN04.EvenDescent.descent_type := by
  intro a b hab d hd S hS
  obtain ⟨_, F, _, _, _, _, _, _, fin, inf, sur, fib, _, hatlas⟩ :=
    Branching.branching a b hab
  obtain ⟨hF, orders⟩ := hatlas d hd S hS
  refine ⟨F, fin, inf, sur, ?_⟩
  intro g hg even
  let G := g ∘ Function.surjInv sur
  have eq : g = G ∘ F := by
    funext q
    have h := (fib q (Function.surjInv sur (F q))).mp (Function.surjInv_eq sur _).symm
    change g q = g (Function.surjInv sur (F q))
    rcases h with h | h
    · rw [h]
    · rw [h, even]
  have hm : ScalarMeromorphicOnSphere univ G := by
    apply sphere_scalarMeromorphic_of_not_const isOpen_univ isPreconnected_univ
    · refine ⟨isOpen_univ, ?_⟩
      intro p _
      obtain ⟨q, rfl⟩ := sur p
      obtain ⟨e, he, hq⟩ := S.isAtlas.1 q
      have hx := e.val.map_source hq
      have hf := (hF.2 e he).2 _ hx
      have h := (scalarMeromorphic_planeSphereHolomorphic (hg e he)).2 _ hx
      rw [eq] at h
      have hn : ¬ ∀ᶠ x in 𝓝 (e.val q), (F ∘ e.val.symm) x = (F ∘ e.val.symm) (e.val q) := by
        simp only [Function.comp_apply, e.val.left_inv hq]
        intro hc
        obtain ⟨hfin, hinf⟩ := orders e he q hq
        by_cases hi : F q = sphereInfty
        · have ht := (hinf hi).symm.trans (analyticOrderAt_eq_top.mpr (hc.mono
            fun x h' => by rw [h', hi, infinityCoordinate_sphereInfty]))
          simp at ht
        · have ht := (hfin hi).symm.trans (analyticOrderAt_eq_top.mpr (hc.mono
            fun x h' => by rw [h', sub_self]))
          simp at ht
      have hp := descendSphereGerm (G := G) hf hn h
      simpa only [Function.comp_apply, e.val.left_inv hq] using hp
    · intro hall
      obtain ⟨e, he, hq⟩ := S.isAtlas.1 0
      apply scalarMeromorphicOn_not_identicallyInfty _ _ (hg e he) _ (e.val.map_source hq)
      intro x _
      rw [eq]
      exact hall (mem_univ _)
  exact ⟨G, eq, hm, SphereRationality.rationality G hm⟩

end FourVolumeAnalysis.AN04.EvenDescent
