import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PenaltyEuler
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.AffineBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Obstacle
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C01_01
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17.Penalty

private lemma scalar_bound (x y : ℝ) :
    0 ≤ max y 0 * max y 0 - max x 0 * max x 0 - 2 * (max x 0 * (y-x)) ∧
    max y 0 * max y 0 - max x 0 * max x 0 - 2 * (max x 0 * (y-x)) ≤ (y-x)*(y-x) := by
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy <;>
    simp only [max_eq_left, max_eq_right, hx, hy] <;>
    constructor <;> nlinarith [sq_nonneg (x-y)]

private lemma remainder {α : Type} [MeasurableSpace α] {μ : Measure α}
    (x y : Lp ℝ 2 μ) :
    let r := ‖Lp.posPart y‖^2 / 2 - ‖Lp.posPart x‖^2 / 2 -
      inner ℝ (Lp.posPart x) (y-x)
    0 ≤ r ∧ r ≤ ‖y-x‖^2 / 2 := by
  let a := Lp.posPart x
  let b := Lp.posPart y
  let z := y-x
  let R := fun t => inner ℝ (b t) (b t) - inner ℝ (a t) (a t) - 2 * inner ℝ (a t) (z t)
  have h : ∀ᵐ t ∂μ, 0 ≤ R t ∧ R t ≤ inner ℝ (z t) (z t) := by
    filter_upwards [Lp.coeFn_posPart x, Lp.coeFn_posPart y, Lp.coeFn_sub y x] with t hx hy hz
    simp only [R, a, b, z, hx, hy, hz, Pi.sub_apply, Real.inner_apply]
    exact scalar_bound _ _
  have ha := L2.integrable_inner (𝕜 := ℝ) a a
  have hb := L2.integrable_inner (𝕜 := ℝ) b b
  have hc := (L2.integrable_inner (𝕜 := ℝ) a z).const_mul 2
  have hl : 0 ≤ ∫ t, R t ∂μ := integral_nonneg_of_ae (h.mono fun _ ht => ht.1)
  have hu := integral_mono_ae ((hb.sub ha).sub hc) (L2.integrable_inner (𝕜 := ℝ) z z)
    (h.mono fun _ ht => ht.2)
  change (∫ t, R t ∂μ) ≤ inner ℝ z z at hu
  have he : (∫ t, R t ∂μ) = ‖b‖^2 - ‖a‖^2 - 2 * inner ℝ a z := by
    unfold R
    have hab : Integrable (fun t => inner ℝ (b t) (b t) - inner ℝ (a t) (a t)) μ := hb.sub ha
    rw [integral_sub hab hc, integral_sub hb ha, integral_const_mul,
      ← L2.inner_def, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  rw [he] at hl hu
  rw [real_inner_self_eq_norm_sq] at hu
  dsimp only [a,b,z] at hl hu
  constructor <;> linarith

private lemma quadratic_deriv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y)
    (f : X → ℝ) (L : X →L[ℝ] ℝ) (x : X) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ y, 0 ≤ f y - f x - L (y-x) ∧ f y - f x - L (y-x) ≤ k * (‖A (y-x)‖^2 / 2)) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun y => k * ‖A‖^2 / 2 * ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y => k * ‖A‖^2 / 2 * ‖y-x‖) by fun_prop).tendsto x
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (h y).1]
  apply (h y).2.trans
  calc
    _ ≤ k * ((‖A‖ * ‖y-x‖)^2 / 2) := by gcongr; exact A.le_opNorm _
    _ = k * ‖A‖^2 / 2 * ‖y-x‖ * ‖y-x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg _)

variable {d : ℕ} (Ω : Opens (Domain d)) (ψ : H1Zero Ω 1) (ε : ℝ)

private lemma cost_bound (he : 0 < ε) (u v : H1Zero Ω 1) :
    let r := cost Ω ψ ε v - cost Ω ψ ε u - (-load Ω (multiplier Ω ψ ε u)) (v-u)
    0 ≤ r ∧ r ≤ ε⁻¹ * (‖valueTwo Ω (v-u)‖^2 / 2) := by
  have h := remainder (valueTwo Ω ψ - valueTwo Ω u) (valueTwo Ω ψ - valueTwo Ω v)
  rw [sub_sub_sub_cancel_left, ← map_sub (valueTwo Ω) u v, ← neg_sub v u, map_neg, norm_neg, inner_neg_right] at h
  simp only [cost, violation, neg_apply, load, multiplier,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left]
  have hp := (inv_pos.mpr he).le
  constructor <;> linarith only [mul_nonneg hp h.1, mul_le_mul_of_nonneg_left h.2 hp]


theorem derivative : Spec.Derivative := by
  intro d Ω ψ ε he u
  exact @quadratic_deriv (H1Zero Ω 1) (Lp ℝ 2 (domainMeasure Ω)) inferInstance (inferInstanceAs (NormedSpace ℝ (H1Zero Ω 1))) inferInstance inferInstance (valueTwo Ω) _ _ _ _ (inv_pos.mpr he).le (cost_bound Ω ψ ε he u)

open Obstacle.Spec in
private lemma dirichlet_rem (u v : H1Zero Ω 1) :
    ‖gradTwo Ω v‖^2 / 2 - ‖gradTwo Ω u‖^2 / 2 - negLaplacian Ω u (v-u) =
      ‖gradTwo Ω (v-u)‖^2 / 2 := by
  change _ - inner ℝ (gradTwo Ω u) (gradTwo Ω (v-u)) = _
  rw [map_sub, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

private theorem attain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hr : Existence.Specs.IsReflexive X) (J : X → ℝ)
    (B : ℝ) (hb : ∀ x, ‖x‖ - B ≤ J x)
    (hs : ∀ x, ∃ L : X →L[ℝ] ℝ, ∀ y, J x + L (y-x) ≤ J y) :
    ∃ x, ∀ y, J x ≤ J y := by
  let F := fun x => (J x : WithTop ℝ)
  have hc : Existence.Specs.CoerciveOn F Set.univ := by
    intro r
    refine isBounded_iff_forall_norm_le.mpr ⟨r+B, ?_⟩
    intro x hx
    have h : J x ≤ r := WithTop.coe_le_coe.mp hx.2
    linarith [hb x]
  have hl : Existence.Specs.WeakSequentialLowerSemicontinuousOn F Set.univ := by
    intro a x _ _ ht
    obtain ⟨L,hL⟩ := hs x
    have ht' := (weakTendsto_iff a x).mp ht L
    have h : Tendsto (fun i => ((J x + (L (a i) - L x) : ℝ) : EReal)) atTop (𝓝 (J x : EReal)) := by
      apply EReal.tendsto_coe.mpr
      simpa using (tendsto_const_nhds (x := J x)).add (ht'.sub_const (L x))
    change (J x : EReal) ≤ liminf (fun i => (J (a i) : EReal)) atTop
    rw [← h.liminf_eq]
    refine liminf_le_liminf ?_
    exact Eventually.of_forall fun i => EReal.coe_le_coe_iff.mpr (by simpa only [map_sub] using hL (a i))
  obtain ⟨m,hi,⟨x,_,hx⟩,_⟩ := weakDirectMethod hr F Set.univ
    (fun _ _ _ _ => Set.mem_univ _) ⟨⟨0,Set.mem_univ _⟩,WithTop.coe_lt_top _⟩
    ⟨-B,fun x _ => WithTop.coe_le_coe.mpr (by change -B ≤ J x; linarith [hb x, norm_nonneg x])⟩ hc hl
  refine ⟨x,fun y => ?_⟩
  have he : J x = m := WithTop.coe_injective hx
  rw [he, ← EReal.coe_le_coe_iff, ← hi]
  exact iInf₂_le_of_le y (Set.mem_univ _) le_rfl

open Obstacle.Spec
variable (f : H1Zero Ω 1 →L[ℝ] ℝ)

private def slope (u : H1Zero Ω 1) :=
  negLaplacian Ω u - f + (-load Ω (multiplier Ω ψ ε u))

private lemma support (he : 0 < ε) (u v : H1Zero Ω 1) :
    energy Ω f ψ ε u + slope Ω ψ ε f u (v-u) + ‖gradTwo Ω (v-u)‖^2 / 2 ≤ energy Ω f ψ ε v := by
  change _ + (negLaplacian Ω u (v-u) - f (v-u) + (-load Ω (multiplier Ω ψ ε u)) (v-u)) + _ ≤ _
  unfold energy
  rw [map_sub f]
  linarith only [dirichlet_rem Ω u v, (cost_bound Ω ψ ε he u v).1]

private lemma at_min {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J P : X → ℝ) (D f L : X →L[ℝ] ℝ) (x : X)
    (h : ∀ y, J x - f x + P x ≤ J y - f y + P y)
    (hd : HasFDerivAt J D x) (hp : HasFDerivAt P L x) : D - f + L = 0 := by
  have hm : IsLocalMin (fun y => J y - f y + P y) x := Eventually.of_forall h
  exact hm.hasFDerivAt_eq_zero ((hd.sub f.hasFDerivAt).add hp)

private lemma dual_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X →L[ℝ] ℝ) (x : X) : f x ≤ ‖f‖ * ‖x‖ :=
  (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.le_opNorm x)

private lemma stationary (he : 0 < ε) (u : H1Zero Ω 1)
    (hu : ∀ v, energy Ω f ψ ε u ≤ energy Ω f ψ ε v) :
    slope Ω ψ ε f u = 0 := by
  refine @at_min (H1Zero Ω 1) inferInstance inferInstance
    (fun v => ‖gradTwo Ω v‖^2 / 2) (cost Ω ψ ε) (negLaplacian Ω u) f
    (-load Ω (multiplier Ω ψ ε u)) u hu ?_ (derivative Ω ψ ε he u)
  refine @quadratic_deriv (H1Zero Ω 1) (Lp (Gradient 1 d) 2 (domainMeasure Ω))
    inferInstance inferInstance inferInstance inferInstance (gradTwo Ω) _ _ _ 1 zero_le_one ?_
  intro v
  rw [dirichlet_rem, one_mul]
  exact ⟨by positivity, le_rfl⟩

theorem euler : Spec.Euler := by
  intro d hd Ω hΩ f ψ ε he
  have hp : 1 < Exponent.two.real := by norm_num [Exponent.two]
  obtain ⟨C,_,hC⟩ := AffineBounds.zero_estimate hd Ω hΩ 1 Exponent.two hp
  have control (v : H1Zero Ω 1) : ‖v‖ ≤ C * ‖gradTwo Ω v‖ := by
    have hn : ‖gradTwo Ω v‖ = ‖gradient Ω 1 Exponent.two v.val‖ :=
      (lpExponentEquiv (domainMeasure Ω)
        (show Exponent.two.ennreal = 2 by norm_num [Exponent.two, Exponent.ennreal])).norm_map
        (gradient Ω 1 Exponent.two v.val)
    rw [hn]
    exact hC v
  have hb (v : H1Zero Ω 1) : ‖v‖ - ((‖f‖+1)*C)^2 / 2 ≤ energy Ω f ψ ε v := by
    have hf := @dual_bound (H1Zero Ω 1) inferInstance inferInstance f v
    have hc : 0 ≤ cost Ω ψ ε v := by unfold cost; positivity
    unfold energy
    linarith! only [hf,hc,mul_le_mul_of_nonneg_left (control v) (show 0 ≤ ‖f‖+1 by positivity),
      sq_nonneg (‖gradTwo Ω v‖ - (‖f‖+1)*C)]
  obtain ⟨hcomplete,hr⟩ := Sobolev.zero_structure (m := 1) Ω Exponent.two
  let : CompleteSpace (H1Zero Ω 1) := hcomplete
  obtain ⟨u,hu⟩ := attain (hr hp) (energy Ω f ψ ε) _ hb (fun x =>
    ⟨slope Ω ψ ε f x, fun y => (le_add_of_nonneg_right (by positivity)).trans
      (support Ω ψ ε f he x y)⟩)
  refine ⟨⟨u,hu,?_⟩,?_⟩
  · intro v hv
    have h := support Ω ψ ε f he u v
    rw [stationary Ω ψ ε f he u hu, zero_apply, add_zero] at h
    have hz : ‖gradTwo Ω (v-u)‖ = 0 := by nlinarith only [h,hv u]
    have hc := control (v-u)
    rw [hz,mul_zero] at hc
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hc)
  · intro x hx
    have hs := stationary Ω ψ ε f he x hx
    ext v
    have hz := DFunLike.congr_fun hs v
    change negLaplacian Ω x v - f v + -(load Ω (multiplier Ω ψ ε x) v) = 0 at hz
    change negLaplacian Ω x v = f v + load Ω (multiplier Ω ψ ε x) v
    linarith

end FourVolumeAnalysis.AN17.Penalty
