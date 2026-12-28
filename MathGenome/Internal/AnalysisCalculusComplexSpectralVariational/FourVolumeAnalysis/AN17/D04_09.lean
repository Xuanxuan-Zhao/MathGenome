import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D04_06
import Batteries.Tactic.OpenPrivate

open Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace FourVolumeAnalysis.AN17.D04_09
local notation "V" => EuclideanSpace ℝ (Fin 1)
open private ray from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LimitingClarke

private def f (x : V) : ℝ := -|x 0|
private def F (x : V) : EReal := f x
private def v (r : ℝ) : V := WithLp.toLp 2 (fun _ => r)
@[simp] private lemma coord (r : ℝ) : v r 0 = r := rfl
private lemma inj : Function.Injective (fun p : V => p 0) := by
  intro x y h
  ext i
  fin_cases i
  exact h

private lemma norm_eq (x : V) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma dot (p h : V) : ⟪p,h⟫ = p 0 * h 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma necessary {x p : V} (hp : p ∈ regularSubdiff univ isOpen_univ F x)
    (s : ℝ) (hs : s = -1 ∨ s = 1) (hx : f x = s * x 0) : p 0 = s := by
  by_contra h
  let d := v (p 0 - s)
  have hd : d ≠ 0 := fun e => sub_ne_zero.mpr h (congrArg (fun z : V => z 0) e)
  have hn := norm_pos_iff.mpr hd
  let r := (s * d 0 - ⟪p,d⟫) / ‖d‖
  have hr : (r : EReal) < 0 := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    apply div_neg_of_neg_of_pos _ hn
    rw [dot]
    simp only [d, coord]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
  have low := eventually_lt_of_lt_liminf (hr.trans_le hp.2.2.2)
  have ev := (ray d).eventually (eventually_nhdsWithin_iff.mp low)
  obtain ⟨t, hl, ht⟩ := (ev.and self_mem_nhdsWithin).exists
  change 0 < t at ht
  specialize hl ⟨smul_ne_zero ht.ne' hd, mem_univ _⟩
  unfold F at hl
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_lt_coe_iff,
    inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    lt_div_iff₀ (mul_pos ht hn), mul_left_comm,
    show r * ‖d‖ = _ from div_mul_cancel₀ _ hn.ne', hx] at hl
  have hu : f (x + t • d) ≤ s * (x 0 + t * d 0) := by
    change -|x 0 + t * d 0| ≤ _
    rcases hs with rfl | rfl
    · simpa using neg_le_neg (le_abs_self (x 0 + t * d 0))
    · simpa using neg_abs_le (x 0 + t * d 0)
  linarith

private lemma sufficient (x p : V) (hs : p 0 = -1 ∨ p 0 = 1)
    (hx : p 0 * x 0 < 0) : p ∈ regularSubdiff univ isOpen_univ F x := by
  refine ⟨mem_univ _, EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  have he (y : V) (hy : p 0 * y 0 < 0) : f y = p 0 * y 0 := by
    unfold f
    rcases hs with h|h
    · rw [h] at hy
      rw [h, abs_of_pos (by linarith)]
      ring
    · rw [h] at hy
      rw [h, abs_of_neg (by linarith)]
      ring
  have hc : Continuous (fun h : V => p 0 * (x + h) 0) := by fun_prop
  apply le_liminf_of_le
  · isBoundedDefault
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show p 0 * (x + (0 : V)) 0 < 0 by simpa))] with h hh _
  unfold F
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div, he _ hh, he x hx, dot,
    PiLp.add_apply, mul_add, add_sub_cancel_left, sub_self, zero_div, EReal.coe_zero]

private lemma lip : LipschitzWith 1 f := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm, norm_eq]
  unfold f
  rw [neg_sub_neg]
  simpa [abs_sub_comm] using abs_abs_sub_abs_le_abs_sub (y 0) (x 0)

private lemma limits :
    limitingSubdiff univ isOpen_univ F 0 = {p : V | p 0 ∈ ({-1, 1} : Set ℝ)} := by
  ext p
  constructor
  · rintro ⟨_, _, _, a, q, hq, _, _, ht⟩
    have hc : Continuous (fun y : V => y 0) := by fun_prop
    apply (show IsClosed ({-1,1} : Set ℝ) from (finite_singleton _ |>.insert _).isClosed).mem_of_tendsto
      ((hc.tendsto p).comp ht)
    filter_upwards with j
    rcases le_total 0 (a j 0) with h|h
    · exact Or.inl (necessary (hq j) (-1) (Or.inl rfl) (by simp [f, abs_of_nonneg h]))
    · exact Or.inr (necessary (hq j) 1 (Or.inr rfl) (by simp [f, abs_of_nonpos h]))
  · intro hp
    change p 0 = -1 ∨ p 0 = 1 at hp
    let t (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha : Tendsto (fun j => t j • (-p)) atTop (𝓝 (0 : V)) := by
      simpa using ht.smul (tendsto_const_nhds (x := -p))
    refine ⟨mem_univ _, EReal.coe_ne_bot _, EReal.coe_ne_top _, _, fun _ => p,
      ?_, ha, (continuous_coe_real_ereal.tendsto _).comp
        ((lip.continuous.tendsto _).comp ha), tendsto_const_nhds⟩
    intro j
    apply sufficient _ _ hp
    change p 0 * (t j * -p 0) < 0
    have h : 0 < t j := by unfold t; positivity
    rcases hp with e|e <;> rw [e] <;> linarith

theorem falseCandidates : falseCandidatesStatement := by
  refine ⟨?_, limits, ?_, ?_⟩
  · apply eq_empty_of_forall_notMem
    intro p hp
    have h := necessary hp (-1) (Or.inl rfl) (by simp [f])
    have k := necessary hp 1 (Or.inr rfl) (by simp [f])
    linarith
  · have hf : LocallyLipschitzOn univ f :=
      fun _ _ => ⟨1, univ, univ_mem, lip.lipschitzOnWith⟩
    refine ⟨hf, ?_⟩
    have rep := gradientRepresentation univ isOpen_univ f hf 0 (mem_univ _)
    have eq : clarkeSubdiff univ isOpen_univ f hf 0 (mem_univ _) =
        {p : V | p 0 ∈ Icc (-1 : ℝ) 1} := by
      rw [rep.1.trans rep.2.1]
      change convexHull ℝ (limitingSubdiff univ isOpen_univ F 0) = _
      rw [limits]
      let L : V →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap
      have hi : Function.Injective L := inj
      have sur : Function.Surjective L := fun r => ⟨v r, rfl⟩
      apply image_injective.mpr hi
      change L '' convexHull ℝ (L ⁻¹' ({-1,1} : Set ℝ)) = L '' (L ⁻¹' Icc (-1 : ℝ) 1)
      rw [L.image_convexHull, image_preimage_eq _ sur, image_preimage_eq _ sur,
        convexHull_pair, segment_eq_Icc (by norm_num)]
    exact ⟨eq, eq.symm ▸ (show (0 : V) ∈ {p : V | p 0 ∈ Icc (-1 : ℝ) 1} by
      change (0 : ℝ) ∈ Icc (-1) 1
      norm_num)⟩
  · intro x hx
    have h : x 0 ≠ 0 := fun e => hx (inj e)
    simpa using neg_neg_of_pos (abs_pos.mpr h)

end FourVolumeAnalysis.AN17.D04_09
