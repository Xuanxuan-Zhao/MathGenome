import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.DegenerateIII
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LinearContinuation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

noncomputable section
open Filter Topology Metric Set NormedSpace
namespace JointExpansions.AN14.Painleve

private theorem extendAffine (J c b : ℂ) (f g : ℂ → ℂ)
    (h : ∀ᶠ t in 𝓝 b, HasDerivAt f (g t) t ∧ HasDerivAt g (J*f t+c) t) :
    ∃ u v : ℂ → ℂ, (∀ᶠ t in 𝓝 b, u t = f t ∧ v t = g t) ∧
      ∀ t, HasDerivAt u (v t) t ∧ HasDerivAt v (J*u t+c) t := by
  let X := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let R := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)
  let Y := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp R
  let Z := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp R
  let L : (ℂ × ℂ × ℂ) →L[ℂ] (ℂ × ℂ × ℂ) := Y.prod (((J • X) + (c • Z)).prod 0)
  let F := fun t => (f t, g t, (1 : ℂ))
  let G := fun t : ℂ => (exp ((t-b) • L)) (F b)
  have hG : ∀ t, HasDerivAt G (L (G t)) t := by
    intro t
    have hd := (hasDerivAt_exp_smul_const' L (t-b)).scomp t
      ((hasDerivAt_id' t).sub_const b)
    simpa [Function.comp_def, G] using hd.clm_apply (hasDerivAt_const t (F b))
  have init : G b = F b := by
    have ez : (0 : ℂ) • L = 0 := by ext v <;> simp
    unfold G
    rw [sub_self, ez, exp_zero]
    rfl
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  have he : EqOn G F (ball b r) := by
    apply Linear.unique (A := fun _ => L) isOpen_ball
      (convex_ball b r).isPreconnected continuousOn_const (mem_ball_self hr)
      (fun t _ => hG t) _ init
    intro t ht
    obtain ⟨hf,hg⟩ := hball (show dist t b < r from ht)
    simpa [F,L,X,Y,Z,R,smul_eq_mul] using hf.prodMk (hg.prodMk (hasDerivAt_const t (1 : ℂ)))
  have hz : ∀ t, HasDerivAt (fun s => Z (G s)) 0 t :=
    fun t => Z.hasFDerivAt.comp_hasDerivAt t (hG t)
  have one (t : ℂ) : Z (G t) = 1 := by
    have hh := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) t b
    rw [init] at hh
    exact hh
  refine ⟨fun t => X (G t), fun t => Y (G t), ?_, fun t => ⟨?_, ?_⟩⟩
  · filter_upwards [ball_mem_nhds b hr] with t ht
    rw [he ht]
    exact ⟨rfl,rfl⟩
  · exact X.hasFDerivAt.comp_hasDerivAt t (hG t)
  · have hh : HasDerivAt (fun s => Y (G s)) (J*X (G t)+c*Z (G t)) t :=
      Y.hasFDerivAt.comp_hasDerivAt t (hG t)
    rwa [one, mul_one] at hh

private def coverIII (t : ℂ) := Complex.exp (t/2)

private theorem dcoverIII (t : ℂ) : HasDerivAt coverIII (coverIII t/2) t := by
  unfold coverIII; simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).div_const 2).cexp

private theorem localIII (p : Parameters) (a : ℂ) (y : ℂ → ℂ)
    (hβ : p.β = 0) (hδ : p.δ = 0) (hy : RegularAt .III p a y)
    (b : ℂ) (hb : coverIII b = a) :
    let w := fun t => coverIII t * y (coverIII t)
    let q := fun t => (1 + coverIII t * deriv y (coverIII t) / y (coverIII t))/2
    ∀ᶠ t in 𝓝 b, w t ≠ 0 ∧ HasDerivAt w (q t * w t) t ∧
      HasDerivAt q ((p.α * w t + p.γ * w t ^ 2)/4) t := by
  have ht : Tendsto coverIII (𝓝 b) (𝓝 a) := hb ▸ (dcoverIII b).continuousAt
  filter_upwards [ht.eventually (hy.1.eventually_analyticAt.and hy.2)] with t h
  obtain ⟨ha, ho, he⟩ := h
  have hn : y (coverIII t) ≠ 0 := by simpa [ordinary,base,exceptional,coverIII] using ho
  have hx : coverIII t ≠ 0 := Complex.exp_ne_zero _
  have dy := ha.differentiableAt.hasDerivAt.comp t (dcoverIII t)
  have dz := ha.deriv.differentiableAt.hasDerivAt.comp t (dcoverIII t)
  rw [he] at dz
  simp only [rhs,A,B,C,hβ,hδ,zero_div,add_zero] at dz
  refine ⟨mul_ne_zero hx hn, ?_, ?_⟩
  · convert (dcoverIII t).mul dy using 1
    all_goals try rfl
    simp only [Function.comp_apply, Pi.mul_apply]
    field_simp
    <;> ring
  · convert ((((dcoverIII t).mul dz).div dy hn).const_add 1).div_const 2 using 1
    all_goals try rfl
    simp only [Function.comp_apply, Pi.mul_apply]
    field_simp
    <;> ring

private theorem integralIII (α γ b : ℂ) (w q : ℂ → ℂ)
    (h : ∀ᶠ t in 𝓝 b, w t ≠ 0 ∧ HasDerivAt w (q t * w t) t ∧
      HasDerivAt q ((α * w t + γ * w t ^ 2)/4) t) :
    ∃ J : ℂ, ∀ᶠ t in 𝓝 b, J = q t ^ 2 - α * w t / 2 - γ * w t ^ 2 / 4 := by
  let E := fun t => q t ^ 2 - α * w t / 2 - γ * w t ^ 2 / 4
  have hd : ∀ᶠ t in 𝓝 b, HasDerivAt E 0 t := by
    filter_upwards [h] with t ht
    obtain ⟨_, hw, hq⟩ := ht
    convert ((hq.pow 2).sub ((hw.const_mul α).div_const 2)).sub
      (((hw.pow 2).const_mul γ).div_const 4) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp hd
  refine ⟨E b, ?_⟩
  filter_upwards [ball_mem_nhds b hr] with t ht
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball b r).isPreconnected
    (f := E) (fun s h' => (hs h').differentiableAt.differentiableWithinAt)
    (fun s h' => (hs h').deriv) (mem_ball_self hr) ht

theorem degenerateIII : Spec.degenerateIII := by
  intro p a y hβ hδ hy b hb
  let w := fun t => coverIII t * y (coverIII t)
  let q := fun t => (1 + coverIII t * deriv y (coverIII t) / y (coverIII t))/2
  have h : ∀ᶠ t in 𝓝 b, w t ≠ 0 ∧ HasDerivAt w (q t * w t) t ∧
      HasDerivAt q ((p.α * w t + p.γ * w t ^ 2)/4) t :=
    localIII p a y hβ hδ hy b hb
  obtain ⟨J,hJ⟩ := integralIII p.α p.γ b w q h
  -- Differentiate the reciprocal using q, with no cancellation of its velocity.
  let f := fun t => 1 / w t
  let g := fun t => -q t / w t
  have hg : ∀ᶠ t in 𝓝 b, HasDerivAt f (g t) t ∧
      HasDerivAt g (J*f t+p.α/4) t := by
    filter_upwards [h,hJ] with t ht hj
    obtain ⟨hn, hw, hq⟩ := ht
    constructor
    · convert (hasDerivAt_const t (1 : ℂ)).div hw hn using 1 <;> try rfl
      unfold g
      field_simp
      <;> ring
    · convert hq.neg.div hw hn using 1 <;> try rfl
      rw [hj]
      simp only [f, Pi.neg_apply]
      field_simp
      <;> ring
  obtain ⟨u,v,hu,hd⟩ := extendAffine J (p.α/4) b f g hg
  have du : deriv u = v := funext fun t => (hd t).1.deriv
  have diff : Differentiable ℂ u := fun t => (hd t).1.differentiableAt
  refine ⟨J,u,?_,hu.mono (fun _ ht => ht.1),diff,?_,?_,?_,?_⟩
  · filter_upwards [h,hJ] with t ht hj
    change J = (deriv w t / w t)^2 - p.α * w t / 2 - p.γ * w t ^ 2 / 4
    rwa [ht.2.1.deriv, mul_div_cancel_right₀ _ ht.1]
  · rw [du]
    let H := fun t => v t ^ 2 - J * u t ^ 2 - p.α * u t / 2
    have dH (t : ℂ) : HasDerivAt H 0 t := by
      obtain ⟨h₁,h₂⟩ := hd t
      convert ((h₂.pow 2).sub ((h₁.pow 2).const_mul J)).sub
        ((h₁.const_mul p.α).div_const 2) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    have init : H b = p.γ / 4 := by
      have hn := h.self_of_nhds.1
      unfold H
      rw [hu.self_of_nhds.1, hu.self_of_nhds.2, hJ.self_of_nhds]
      unfold f g
      field_simp
      <;> ring
    intro t
    have eq := (is_const_of_deriv_eq_zero (fun s => (dH s).differentiableAt)
      (fun s => (dH s).deriv) t b).trans init
    unfold H at eq
    rw [← eq]
    ring
  · rw [du]
    exact fun t => (hd t).2.deriv
  · intro t
    have dx : Differentiable ℂ coverIII := fun s => (dcoverIII s).differentiableAt
    exact (analyticAt_const (v := (1 : ℂ))).meromorphicAt.div
      (((dx.analyticAt t).mul (diff.analyticAt t)).meromorphicAt)
  · filter_upwards [hu,h] with t ht hw
    change 1 / (coverIII t * u t) = y (coverIII t)
    rw [ht.1]
    have hx : coverIII t ≠ 0 := Complex.exp_ne_zero _
    have hy' : y (coverIII t) ≠ 0 := (mul_ne_zero_iff.mp hw.1).2
    unfold f w
    field_simp

end JointExpansions.AN14.Painleve
