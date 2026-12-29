import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.BallGlueVariation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
namespace A056
namespace GlueVar
open BV
variable {n : ℕ} {U W s G : Set (E n)} {z : E n} {r : ℝ}
  {X Y : E n → E n} {p : E n → ℝ}

def mix (s G : Set (E n)) (p : E n → ℝ) (x : E n) :=
  p x * characteristic G x + (1 - p x) * characteristic s x

def cost (s G : Set (E n)) (p : E n → ℝ) :=
  ∫⁻ x, ENNReal.ofReal ‖fderiv ℝ p x‖ *
    ENNReal.ofReal |characteristic s x - characteristic G x| ∂euclideanVolume n

lemma divMul (hp : ContDiff ℝ 1 p) (hx : ContDiff ℝ 1 X) (x : E n) :
    divergence (p • X) x = p x * divergence X x + fderiv ℝ p x (X x) := by
  unfold divergence
  rw [fderiv_smul (hp.differentiable one_ne_zero x) (hx.differentiable one_ne_zero x),
    ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight (fderiv ℝ p x).toLinearMap (X x))

lemma actLe {u : E n → ℝ} (hx : IsBVTest W X) (bx : ∀ x, ‖X x‖ ≤ 1) :
    ENNReal.ofReal (action u X) ≤ bvVariation u W := by
  rw [← action_eq u hx.2.2]
  exact le_iSup_of_le X (le_iSup_of_le hx (le_iSup_of_le bx le_rfl))

lemma varAdd {u : E n → ℝ} {a b : ℝ≥0∞}
    (h : ∀ X, IsBVTest W X → (∀ x, ‖X x‖ ≤ 1) → 0 ≤ action u X →
      ENNReal.ofReal (action u X) + a ≤ b) : bvVariation u W + a ≤ b := by
  have ha : a ≤ b := by
    have hz : action u 0 = 0 := by simp [action,divergence]
    simpa [hz] using h 0 ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
      (by simp) hz.ge
  by_cases ht : a = ∞
  · simp [top_unique (ht ▸ ha : ∞ ≤ b)]
  refine le_trans (add_le_add_left (show bvVariation u W ≤ b - a from ?_) a)
    (tsub_add_cancel_of_le ha).le
  refine iSup_le fun X => iSup_le fun hx => iSup_le fun bx => ?_
  rw [action_eq u hx.2.2]
  rcases le_total 0 (action u X) with h'|h'
  · apply ENNReal.le_of_add_le_add_right ht
    rw [tsub_add_cancel_of_le ha]
    exact h X hx bx h'
  · simp [ENNReal.ofReal_of_nonpos h']

lemma mixLoc (hs : L1Loc U (characteristic s)) (hg : L1Loc U (characteristic G))
    (hp : ContDiff ℝ 1 p) (bp : ∀ x, p x ∈ Icc (0 : ℝ) 1) : L1Loc U (mix s G p) := by
  intro K hk hu
  exact ((hg K hk hu).bdd_mul hp.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (bp x).1]; exact (bp x).2)).add
    ((hs K hk hu).bdd_mul (continuous_const.sub hp.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (bp x).2)]
        exact sub_le_self _ (bp x).1))

lemma boundAction (hs : L1Loc U (characteristic s)) (hg : L1Loc U (characteristic G))
    (hp : ContDiff ℝ 1 p) (bp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hx : IsBVTest U X) (bx : ∀ x, ‖X x‖ ≤ 1) (hy : IsBVTest U Y) :
    ENNReal.ofReal (action (mix s G p) X + action (characteristic s) Y) ≤
    ENNReal.ofReal (action (characteristic s) (X - p • X + Y)) +
      (ENNReal.ofReal (action (characteristic G) (p • X)) + cost s G p) := by
  have hP : IsBVTest U (p • X) :=
    ⟨hp.smul hx.1,hx.2.1.smul_left,(tsupport_smul_subset_right p X).trans hx.2.2⟩
  have hQ : IsBVTest U (X - p • X + Y) :=
    ⟨(hx.1.sub hP.1).add hy.1,(hx.2.1.sub hP.2.1).add hy.2.1,
      (tsupport_add _ _).trans (union_subset
        ((tsupport_sub _ _).trans (union_subset hx.2.2 hP.2.2)) hy.2.2)⟩
  let a := action (mix s G p) X + action (characteristic s) Y
  let b := action (characteristic s) (X - p • X + Y)
  let c := action (characteristic G) (p • X)
  have he : ENNReal.ofReal (a - b - c) ≤ cost s G p := by
    unfold a b c action
    rw [← integral_add' (intTest (mixLoc hs hg hp bp) hx) (intTest hs hy),
      ← integral_sub' ((intTest (mixLoc hs hg hp bp) hx).add (intTest hs hy)) (intTest hs hQ),
      ← integral_sub (((intTest (mixLoc hs hg hp bp) hx).add (intTest hs hy)).sub
        (intTest hs hQ)) (intTest hg hP)]
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    rw [← Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans
      (ENNReal.ofReal_toReal_le.trans (lintegral_mono fun x => ?_))
    have e : divergence (X - p • X + Y) x =
        divergence X x - divergence (p • X) x + divergence Y x := by
      unfold divergence
      rw [fderiv_add ((show ContDiff ℝ 1 (X - p • X) from hx.1.sub hP.1).differentiable one_ne_zero x)
        (hy.1.differentiable one_ne_zero x), fderiv_sub (hx.1.differentiable one_ne_zero x)
        (hP.1.differentiable one_ne_zero x), ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_sub,map_add,map_sub]
    simp only [Pi.sub_apply,Pi.add_apply,e,divMul hp hx.1,mix]
    rw [show p x * characteristic G x + (1 - p x) * characteristic s x =
      mix s G p x from rfl]
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ‖fderiv ℝ p x (X x) * (characteristic s x - characteristic G x)‖ := by
        congr 1
        unfold mix
        ring
      _ ≤ _ := by
        rw [norm_mul, Real.norm_eq_abs (characteristic s x - characteristic G x)]
        exact mul_le_mul_of_nonneg_right
          (((fderiv ℝ p x).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (bx x)))
          (abs_nonneg _)
  change ENNReal.ofReal a ≤ ENNReal.ofReal b + (ENNReal.ofReal c + _)
  calc
    _ = ENNReal.ofReal (b + (c + (a - b - c))) := by congr 1; ring
    _ ≤ _ := ENNReal.ofReal_add_le.trans
      (add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add le_rfl he)))

lemma boundMix (hs : L1Loc U (characteristic s)) (hg : L1Loc U (characteristic G))
    (hw : W ⊆ U) (hb : closedBall z r ⊆ W) {d : ℝ} (hd : 0 < d)
    (hp : ContDiff ℝ 1 p) (bp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hi : ∀ x ∈ closedBall z r, p x = 1) (ho : ∀ x ∉ ball z (r + d), p x = 0) :
    bvVariation (mix s G p) W + perimeter s (ball z r) ≤
      perimeter s W + (perimeter G (ball z (r + 2*d)) + cost s G p) := by
  have hbw := ball_subset_closedBall.trans hb
  apply varAdd
  intro X hx bx ax
  rw [add_comm]
  apply varAdd
  intro Y hy by' ay
  have hP : IsBVTest (ball z (r + 2*d)) (p • X) := by
    refine ⟨hp.smul hx.1,hx.2.1.smul_left,(tsupport_smul_subset_left p X).trans ?_⟩
    refine (closure_minimal (t := closedBall z (r+d)) ?_ isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
    exact fun x h => ball_subset_closedBall (by_contra fun he => h (ho x he))
  have hQ : IsBVTest W (X - p • X + Y) :=
    ⟨(hx.1.sub hP.1).add hy.1,(hx.2.1.sub hP.2.1).add hy.2.1,
      (tsupport_add _ _).trans (union_subset
        ((tsupport_sub _ _).trans (union_subset hx.2.2
          ((tsupport_smul_subset_right p X).trans hx.2.2))) (hy.2.2.trans hbw))⟩
  have bP : ∀ x, ‖(p • X) x‖ ≤ 1 := by
    intro x
    change ‖p x • X x‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (bp x).1]
    exact mul_le_one₀ (bp x).2 (norm_nonneg _) (bx x)
  have bQ : ∀ x, ‖(X - p • X + Y) x‖ ≤ 1 := by
    intro x
    change ‖X x - p x • X x + Y x‖ ≤ 1
    by_cases h : x ∈ closedBall z r
    · simpa [hi x h] using by' x
    have he : Y x = 0 := by
      by_contra hn
      exact h (ball_subset_closedBall (hy.2.2 (subset_closure (show x ∈ Function.support Y from hn))))
    rw [he,add_zero,← one_smul ℝ (X x)]
    simp only [smul_smul,mul_one,← sub_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (bp x).2)]
    exact mul_le_one₀ (sub_le_self _ (bp x).1) (norm_nonneg _) (bx x)
  rw [add_comm,← ENNReal.ofReal_add ax ay]
  exact (boundAction hs hg hp bp ⟨hx.1,hx.2.1,hx.2.2.trans hw⟩ bx
    ⟨hy.1,hy.2.1,hy.2.2.trans (hbw.trans hw)⟩).trans
      (add_le_add (actLe hQ bQ) (add_le_add (actLe hP bP) le_rfl))

lemma mixLimit (hs : L1Loc U (characteristic s)) (hg : L1Loc U (characteristic G))
    {δ : ℕ → ℝ} {φ : ℕ → E n → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ j, ContDiff ℝ 1 (φ j) ∧ (∀ x, φ j x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closedBall z r, φ j x = 1) ∧ (∀ x ∉ ball z (r + δ j), φ j x = 0)) :
    TendstoL1Loc U (fun j => mix s G (φ j))
      (characteristic ((G ∩ closedBall z r) ∪ (s \ closedBall z r))) := by
  let t := (G ∩ closedBall z r) ∪ (s \ closedBall z r)
  have ht : L1Loc U (characteristic t) := by
    intro K hk hu
    have e : characteristic t = (closedBall z r).indicator (characteristic G) +
        ((closedBall z r)ᶜ).indicator (characteristic s) := by
      funext x
      by_cases hx : x ∈ closedBall z r <;> simp [characteristic,indicator,t,hx] <;> split_ifs <;> simp_all only [mem_union,mem_inter_iff,Set.mem_sdiff] <;> tauto
    rw [e]
    exact ((hg K hk hu).indicator measurableSet_closedBall).add
      ((hs K hk hu).indicator measurableSet_closedBall.compl)
  have hm := fun j => mixLoc hs hg (hp j).1 (hp j).2.1
  refine ⟨hm,ht,?_⟩
  intro K hk hu
  let μ := (euclideanVolume n).restrict K
  have he (x : E n) : ∀ᶠ j in atTop, mix s G (φ j) x = characteristic t x := by
    by_cases hx : x ∈ closedBall z r
    · exact Eventually.of_forall fun j => by
        simp [mix,(hp j).2.2.1 x hx,characteristic,indicator,t,hx] <;> split_ifs <;> simp_all only [mem_union,mem_inter_iff,Set.mem_sdiff] <;> tauto
    have hxr : r < dist x z := lt_of_not_ge hx
    filter_upwards [hd.eventually (gt_mem_nhds (sub_pos.mpr hxr))] with j hj
    have ho : x ∉ ball z (r + δ j) := by
      rw [mem_ball]
      change δ j < dist x z - r at hj
      linarith
    simp [mix,(hp j).2.2.2 x ho,characteristic,indicator,t,hx] <;> split_ifs <;> simp_all only [mem_union,mem_inter_iff,Set.mem_sdiff] <;> tauto
  have hi : Integrable (fun x => ‖characteristic G x‖ + ‖characteristic s x‖ +
      ‖characteristic t x‖) μ :=
    (((hg K hk hu).norm.add (hs K hk hu).norm).add (ht K hk hu).norm)
  have hzero : (∫ _ : E n, (0 : ℝ) ∂μ) = 0 := by simp
  rw [← hzero]
  refine
    tendsto_integral_of_dominated_convergence (F := fun j x =>
      ‖mix s G (φ j) x - characteristic t x‖) _
      (fun j => ((hm j K hk hu).sub (ht K hk hu)).norm.aestronglyMeasurable)
      hi ?_ ?_
  · intro j
    apply Eventually.of_forall
    intro x
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    unfold mix
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Real.norm_of_nonneg ((hp j).2.1 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hp j).2.1 x).2
    · rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr ((hp j).2.1 x).2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ((hp j).2.1 x).1)
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [he x] with j hj
    simp [hj]

end GlueVar
open GlueVar

theorem ballGlueVariation : ballGlueVariationSpec := by
  intro n U s G z r C hu _ _ hs hg hr hB hc hC hcut
  obtain ⟨δ,φ,hpos,hd,hp,ht⟩ := hcut
  let t := (G ∩ closedBall z r) ∪ (s \ closedBall z r)
  have hlim := mixLimit hs.1 hg.1 hd hp
  have hrad : Tendsto (fun j => r + 2 * δ j) atTop (𝓝 r) := by
    simpa using (hd.const_mul 2).const_add r
  have hbound (W : Set (E n)) (hw : W ⊆ U) (hb : closedBall z r ⊆ W) :
      perimeter t W + perimeter s (ball z r) ≤ perimeter s W + (perimeter G (ball z r) + C) := by
    have hconv : Tendsto (fun j => perimeter s W +
        (perimeter G (ball z (r + 2 * δ j)) + cost s G (φ j))) atTop
        (𝓝 (perimeter s W + (perimeter G (ball z r) + C))) :=
      tendsto_const_nhds.add ((hc.tendsto.comp hrad).add ht)
    refine (add_le_add (BV.lsc hlim hw) (le_refl (perimeter s (ball z r)))).trans ?_
    rw [← liminf_add_const _ _ _ (isCoboundedUnder_ge_of_le atTop fun _ => le_top)
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => bot_le)),
      ← hconv.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun j =>
      boundMix hs.1 hg.1 hw hb (hpos j) (hp j).1 (hp j).2.1 (hp j).2.2.1 (hp j).2.2.2)
  refine ⟨⟨hlim.2.1,?_⟩,fun W _ _ hwu => hbound W (subset_closure.trans hwu)⟩
  intro V _ hv hvu
  obtain ⟨W,hw,hi,hwu,hk⟩ := exists_open_between_and_isCompact_closure
    (hv.union (isCompact_closedBall z r)) hu (union_subset hvu hB)
  have hvw : V ⊆ W := subset_closure.trans (subset_union_left.trans hi)
  have hbw : closedBall z r ⊆ W := subset_union_right.trans hi
  have hmono : bvVariation (characteristic t) V ≤ perimeter t W := by
    refine iSup_le fun X => iSup_le fun hx => iSup_le fun bx => ?_
    rw [BV.action_eq _ hx.2.2]
    exact actLe ⟨hx.1,hx.2.1,hx.2.2.trans hvw⟩ bx
  have hcl : closure (ball z r) ⊆ closedBall z r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hfin : perimeter G (ball z r) < ∞ :=
    hg.2 _ isOpen_ball ((isCompact_closedBall z r).of_isClosed_subset isClosed_closure hcl)
      (hcl.trans hB)
  exact lt_of_le_of_lt (hmono.trans ((le_self_add).trans
    (hbound W (subset_closure.trans hwu) hbw)))
      (ENNReal.add_lt_top.mpr ⟨hs.2 W hw hk hwu,ENNReal.add_lt_top.mpr ⟨hfin,hC⟩⟩)

end A056
