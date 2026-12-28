import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SmallPerturbation
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Contracting

open scoped NNReal
open Complex
namespace FourVolumeAnalysis.AN04

private theorem windingHomotopy (H : unitInterval × unitInterval → ℂ)
    (hc : Continuous H) (hn : ∀ p, H p ≠ 0)
    (hl : ∀ s, H (s, 0) = H (s, 1))
    (hw : WindsOncePositively (fun t => H (0, t))) :
    WindsOncePositively (fun t => H (1, t)) := by
  obtain ⟨_, _, l, cl, el, dl⟩ := hw
  let G : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨H p, hn p⟩, hc.subtype_mk _⟩
  let L : C(unitInterval, ℂ) := ⟨l, cl⟩
  have h0 : ∀ t, G (0, t) = ⟨exp (L t), exp_ne_zero _⟩ :=
    fun t => Subtype.ext (el t).symm
  let F := isCoveringMap_exp.liftHomotopy G L h0
  have he (s t : unitInterval) : exp (F (s,t)) = H (s,t) :=
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts G L h0) (s,t))
  have hz (t : unitInterval) : F (0,t) = l t :=
    isCoveringMap_exp.liftHomotopy_zero G L h0 t
  let d := fun s : unitInterval => F (s,1) - F (s,0)
  have hd (s : unitInterval) : exp (d s) = 1 := by
    unfold d
    rw [exp_sub, he, he, hl s, div_self (hn _)]
  refine ⟨hc.comp (continuous_const.prodMk continuous_id), hl 1,
    fun t => F (1,t), F.continuous.comp (continuous_const.prodMk continuous_id), he 1, ?_⟩
  have cd : Continuous d := by unfold d; fun_prop
  refine (isCoveringMap_exp.const_of_comp cd
    (fun a b => Subtype.ext ((hd a).trans (hd b).symm)) 1 0).trans ?_
  unfold d
  rw [hz, hz, dl]

private theorem bounds {v : ℂ → ℂ} (hv : LipschitzWith (1/2 : ℝ≥0) v) (z w : ℂ) :
    (1/2 : ℝ) * dist z w ≤ dist (z + v z) (w + v w) ∧
    dist (z + v z) (w + v w) ≤ (3/2 : ℝ) * dist z w := by
  have h := hv.dist_le_mul z w
  push_cast at h
  simp only [dist_eq_norm] at h ⊢
  rw [show z + v z - (w + v w) = (z-w) + (v z-v w) by abel]
  constructor
  · linarith [
      show ‖z-w‖ ≤ ‖z-w + (v z-v w)‖ + ‖v z-v w‖ by
        simpa using norm_sub_le ((z-w) + (v z-v w)) (v z-v w)]
  · linarith [norm_add_le (z-w) (v z-v w)]

private theorem orientation_of_small {v : ℂ → ℂ} (hv : LipschitzWith (1/2 : ℝ≥0) v) :
    PreservesPlaneOrientation Set.univ (fun z => z + v z) := by
  intro z _
  refine ⟨1, one_pos, fun r hr _ => ⟨Set.subset_univ _, ?_⟩⟩
  let a := 2 * (Real.pi : ℂ) * I
  let u := fun t : unitInterval => (r : ℂ) * exp (a * (t.val : ℂ))
  have cu : Continuous u := by unfold u; fun_prop
  have eu : u 0 = u 1 := by simp [u, a, exp_two_pi_mul_I]
  let H := fun p : unitInterval × unitInterval =>
    u p.2 + (p.1.val : ℂ) * (v (z + u p.2) - v z)
  have cv := hv.continuous
  have ch : Continuous H := by unfold H; fun_prop
  have loop (s : unitInterval) : H (s,0) = H (s,1) := by simp only [H, eu]
  have hn : ∀ p, H p ≠ 0 := by
    rintro ⟨s,t⟩ h
    have hp : 0 < ‖u t‖ :=
      norm_pos_iff.mpr (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _))
    have hb := hv.dist_le_mul (z + u t) z
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hb
    push_cast at hb
    have hs : ‖(s.val : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg s.property.1]
      exact s.property.2
    change u t + (s.val : ℂ) * (v (z + u t) - v z) = 0 at h
    have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_mul (s.val : ℂ)] at he
    linarith [mul_le_of_le_one_left (norm_nonneg (v (z + u t) - v z)) hs]
  have init : WindsOncePositively (fun t => H (0,t)) := by
    simp [H]
    refine ⟨cu, eu, fun t => log (r : ℂ) + a * (t.val : ℂ), by fun_prop, ?_, ?_⟩
    · intro t
      rw [exp_add, exp_log (ofReal_ne_zero.mpr hr.ne')]
    · simp [a]
  have hw := windingHomotopy H ch hn loop init
  have e : (fun t => H (1,t)) =
      fun t => z + u t + v (z + u t) - (z + v z) := by
    funext t
    simp [H]
    abel
  rw [e] at hw
  exact hw

theorem smallPerturbation :
    ∀ v : ℂ → ℂ, ContDiff ℝ 1 v → (∀ z, ‖fderiv ℝ v z‖ ≤ 1 / 2) →
    let f := fun z => z + v z
    ContDiff ℝ 1 f ∧
    (∀ z w, (1 / 2 : ℝ) * dist z w ≤ dist (f z) (f w) ∧
      dist (f z) (f w) ≤ (3 / 2 : ℝ) * dist z w) ∧
    IsPlaneHomeomorph Set.univ Set.univ f ∧ PreservesPlaneOrientation Set.univ f := by
  intro v hv h
  let f := fun z => z + v z
  have cf : ContDiff ℝ 1 f := contDiff_id.add hv
  have lip : LipschitzWith (1/2 : ℝ≥0) v :=
    lipschitzWith_of_nnnorm_fderiv_le (hv.differentiable one_ne_zero) fun z => by
      apply NNReal.coe_le_coe.mp
      simpa using h z
  refine ⟨cf, bounds lip, ?_, orientation_of_small lip⟩
  have anti : AntilipschitzWith 2 f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro z w
    push_cast
    unfold f
    linarith [(bounds lip z w).1]
  have surj : Function.Surjective f := by
    intro y
    have hc : ContractingWith (1/2 : ℝ≥0) (fun z => y - v z) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
      rw [dist_sub_left]
      exact lip.dist_le_mul z w
    let z := ContractingWith.fixedPoint _ hc
    have hz : y - v z = z := hc.fixedPoint_isFixedPt
    exact ⟨z, (sub_eq_iff_eq_add.mp hz).symm⟩
  have hh : IsHomeomorph f :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨anti.isEmbedding cf.continuous, surj⟩
  let e := Homeomorph.Set.univ ℂ
  exact ⟨isOpen_univ, isConnected_univ, isOpen_univ, isConnected_univ,
    (e.trans (hh.homeomorph f)).trans e.symm, fun _ => rfl⟩

end FourVolumeAnalysis.AN04
