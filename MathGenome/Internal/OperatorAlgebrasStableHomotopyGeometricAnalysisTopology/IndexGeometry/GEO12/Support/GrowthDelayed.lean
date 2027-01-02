import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GrowthDelayed
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Manifold ContDiff Topology
open Filter MeasureTheory Set IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
open IndexGeometry.GEO12.RicciFlow IndexGeometry.GEO12.ReducedLength
open IndexGeometry.GEO12.ActionMinimum
namespace IndexGeometry.GEO12.GrowthDelayed
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T D u t : ℝ}

private theorem compareMetric (hg : IsFlow g (Ico 0 T)) (hD : 0 ≤ D)
    (hR : ∀ s ∈ Ico 0 T, ∀ y : M, ∀ v : Tangent M y,
      |ricci (g s) y v v| ≤ D / (T-s) * (g s).g y v v)
    (hu : 0 ≤ u) (hut : u ≤ t) (ht : t < T) (hgap : T-u ≤ 4*(T-t))
    (x : M) (v : Tangent M x) :
    (g t).g x v v ≤ Real.exp (8*D) * (g u).g x v v := by
  let f := fun a => (g a).g x v v
  let F := fun a => -2 * ricci (g a) x v v
  have hp (a) : 0 ≤ f a := by
    by_cases h : v = 0
    · simp [f,h]
    exact ((g a).positive _ _ h).le
  have hs : Icc u t ⊆ Ico 0 T := fun _ ha => ⟨hu.trans ha.1, ha.2.trans_lt ht⟩
  have hc : ContinuousOn f (Icc u t) := fun a ha =>
    ((hg.2 a (hs ha) x v v).mono hs).continuousWithinAt
  have hd : ∀ a ∈ Ico u t, HasDerivWithinAt f (F a) (Ici a) a := by
    intro a ha
    have ha' := hs (Ico_subset_Icc_self ha)
    apply (hg.2 a ha' x v v).mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Ico_mem_nhdsGE ha'.2) (Ico_subset_Ico_left ha'.1)
  have hpos := sub_pos.mpr (hut.trans_lt ht)
  have hb : ∀ a ∈ Ico u t, ‖F a‖ ≤ 8*D/(T-u) * ‖f a‖ + 0 := by
    intro a ha
    have ha' := hs (Ico_subset_Icc_self ha)
    simp only [F, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hp a), add_zero,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left (hR a ha' x v) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc, ← mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ (hp a)
    rw [div_le_div_iff₀ (sub_pos.mpr ha'.2) hpos]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show T-u ≤ 4*(T-a) by linarith [ha.2]) hD]
  have H := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
    (le_refl ‖f u‖) hb t (right_mem_Icc.mpr hut)
  rw [gronwallBound_ε0, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp u),
    abs_of_nonneg (hp t), mul_comm (f u)] at H
  refine H.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hp u))
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem speed_comp {η : ℝ → M}
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ η Geometry.unitInterval)
    {b r a : ℝ} (hb : 0 < b) (hr : r ∈ Icc 0 b)
    {f : ℝ → ℝ} (hm : MapsTo f (Icc 0 b) Geometry.unitInterval)
    (hf : HasDerivAt f a r) (k : RiemannianMetric M) :
    speedSq k (η ∘ f) (Icc 0 b) r = a^2 * speedSq k η Geometry.unitInterval (f r) := by
  have hu := uniqueDiffOn_Icc hb r hr
  have hd := hη.mdifferentiableOn (by simp) _ (hm hr)
  have hv : velocity (η ∘ f) (Icc 0 b) r =
      a • velocity η Geometry.unitInterval (f r) := by
    unfold velocity
    have hf' := hf.hasDerivWithinAt (s := Icc 0 b)
    rw [mfderivWithin_comp r hd hf'.differentiableWithinAt.mdifferentiableWithinAt hm
      hu.uniqueMDiffWithinAt]
    have he : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (Icc 0 b) r (1 : ℝ) =
        a • (1 : ℝ) := by
      rw [← hf'.derivWithin hu]
      simp only [mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin, smul_eq_mul, mul_one]
      rfl
    exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) M.model η Geometry.unitInterval (f r)) he).trans
      (map_smul _ a (1 : ℝ))
  unfold speedSq
  rw [hv]
  simp only [Function.comp_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private def delay (x : ℝ) := Real.smoothTransition (2*x-1)

private theorem smooth_delay : ContDiff ℝ ∞ delay :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2*x-1))

private theorem delay_flat {x : ℝ} (hx : 2*x < 1) : deriv delay x = 0 := by
  have he : delay =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous (fun y : ℝ => 2*y))
      continuous_const).mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy))
  rw [he.deriv_eq, deriv_const]

theorem delayed : Specs.IndexGeometry.GEO12.GrowthDelayed.delayed := by
  intro M g T D hM _ hg hD hR
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smooth_delay.continuous_deriv (by simp)).continuousOn
  let E := K^2 * Real.exp (8*D)
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨E,hE,?_⟩
  intro s y u z hu η hη hy hz hspeed
  let b := Real.sqrt (backwardTime s u)
  let J := Icc 0 b
  let d := (distance (g u) y z).toReal
  have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hu.2.1)
  have hbs : b^2 = s-u := Real.sq_sqrt (sub_nonneg.mpr hu.2.1.le)
  let f := fun r : ℝ => delay (r / b)
  let c := η ∘ f
  have hm : MapsTo f J Geometry.unitInterval := fun _ _ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_iff_contDiff.mpr (smooth_delay.comp (contDiff_id.div_const b))
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c J := hη.comp hf.contMDiffOn hm
  have h0 : c 0 = y := by
    have h : f 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
    exact (congrArg η h).trans hy
  have h1 : c b = z := by
    have h : f b = 1 := Real.smoothTransition.one_of_one_le (by rw [div_self hb.ne']; norm_num)
    exact (congrArg η h).trans hz
  have ha : RootAdmissible g s y u z c := by
    refine ⟨h0,h1,curveAC_of_smooth hc,?_⟩
    exact (continuous_speedSq hg.1 (u := fun _ => s) continuousOn_const
      (fun _ _ => ⟨hu.1.trans hu.2.1.le,hu.2.2.1⟩) hc (uniqueDiffOn_Icc hb)).integrableOn_Icc
  refine ⟨c,ha,?_⟩
  let L := E*d^2/b^2
  have hL : 0 ≤ L := by unfold L; positivity
  have hi : IntegrableOn (fun r => speedSq (g (s-r^2)) c J r / 2) J :=
    (root_terms_integrable hM hg hu ha).1
  have hi' : IntegrableOn (fun _ => L) J := continuousOn_const.integrableOn_Icc
  have bound : ∀ r ∈ J, speedSq (g (s-r^2)) c J r / 2 ≤ L := by
    intro r hr
    have hder : HasDerivAt f (deriv delay (r/b) / b) r := by
      have H := ((smooth_delay.differentiable (by simp)) (r/b)).hasDerivAt.comp r
        ((hasDerivAt_id' r).div_const b)
      simpa only [f, div_eq_mul_inv, one_mul] using! H
    change speedSq _ (η ∘ f) (Icc 0 b) r / 2 ≤ L
    rw [speed_comp hη hb hr hm hder]
    by_cases h : 2*(r/b) < 1
    · rw [delay_flat h, zero_div, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div]
      exact hL
    have hhalf : b ≤ 2*r := by
      rw [← mul_div_assoc] at h
      exact (one_le_div hb).mp (le_of_not_gt h)
    have hut : u ≤ s-r^2 := by nlinarith [hr.1,hr.2]
    have ht : s-r^2 < T := by linarith [hu.2.2.1, sq_nonneg r]
    have hgap : T-u ≤ 4*(T-(s-r^2)) := by
      nlinarith [hu.2.2.1, sq_le_sq₀ hb.le (by linarith : 0 ≤ 2*r) |>.mpr hhalf]
    have hs : speedSq (g (s-r^2)) η Geometry.unitInterval (f r) ≤ Real.exp (8*D)*d^2 := by
      rw [show d^2 = speedSq (g u) η Geometry.unitInterval (f r) from (hspeed _ (hm hr)).symm]
      exact compareMetric hg hD hR hu.1 hut ht hgap _ _
    have hk := hK (r/b) ⟨div_nonneg hr.1 hb.le, (div_le_one hb).mpr hr.2⟩
    rw [Real.norm_eq_abs] at hk
    have hk' : (deriv delay (r/b) / b)^2 ≤ K^2 / b^2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) hk 2)
        (sq_nonneg _)
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ Real.exp (8*D)*d^2)).trans ?_
    calc
      _ = L := by unfold L E; ring
      _ ≤ L*2 := by linarith
  have H := setIntegral_mono_on hi hi' measurableSet_Icc bound
  unfold J at H
  rw [setIntegral_const, Real.volume_real_Icc_of_le hb.le, sub_zero, smul_eq_mul] at H
  refine H.trans_eq ?_
  change b * (E*d^2/b^2) = E*d^2/b
  field_simp

end IndexGeometry.GEO12.GrowthDelayed
