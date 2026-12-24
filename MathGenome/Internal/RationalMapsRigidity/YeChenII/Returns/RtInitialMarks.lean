import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtInitialMarks
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOppData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.OpStraight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseGood
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Function
open scoped Topology ENNReal

noncomputable section

namespace YeChenII

open RtRectangleDefSpec (trimmedRectangle RectangleSmallStep)
open LimitSpec (chartInverse)
open GermSpec (Model Holomorphic ComponentwiseNonconstant)
open private rectangle_open rectangle_convex rectangle_margin
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRectangleAverage
open private horizontal from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.OpStraight
open private inverse_holomorphic componentwiseNonconstant_of_injOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private iterate_holo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract

private abbrev square (r : ℝ) := trimmedRectangle r r 0

private theorem square_subset_closed {r R : ℝ} (h : r ≤ R) :
    square r ⊆ closedCoordinateSquare R := by
  intro z hz
  change |z.re| < r - 0 ∧ |z.im| < r - 0 at hz
  exact ⟨(by linarith [hz.1]), (by linarith [hz.2])⟩

private theorem closed_subset_square {r R : ℝ} (h : r < R) :
    closedCoordinateSquare r ⊆ square R := by
  intro z hz
  change |z.re| < R - 0 ∧ |z.im| < R - 0
  exact ⟨(by linarith [hz.1]), (by linarith [hz.2])⟩

private theorem closed_square_compact (r : ℝ) : IsCompact (closedCoordinateSquare r) := by
  have hclosed : IsClosed (closedCoordinateSquare r) :=
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  refine (isCompact_closedBall (0 : ℂ) (2 * r)).of_isClosed_subset hclosed ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2])

/-- Select a single witness at each index with an error tending to zero along
the given filter, using an available positive vanishing scale. -/
private theorem choose_vanishing {ι X : Type*} [Nonempty X] {l : Filter ι}
    {p : ι → X → Prop} {cost : ι → X → ℝ} {s : ι → ℝ}
    (hs : Tendsto s l (𝓝 0)) (hspos : ∀ᶠ i in l, 0 < s i)
    (hnonneg : ∀ i x, p i x → 0 ≤ cost i x)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∃ x, p i x ∧ cost i x < ε) :
    ∃ w : ι → X, (∀ᶠ i in l, p i (w i)) ∧
      Tendsto (fun i => cost i (w i)) l (𝓝 0) := by
  classical
  let C (i : ι) := {v : ℝ | ∃ x, p i x ∧ cost i x = v}
  have hC (i : ι) : BddBelow (C i) := ⟨0, fun _ ⟨x, hx, he⟩ => he ▸ hnonneg i x hx⟩
  have he : ∀ᶠ i in l, ∃ x, p i x ∧ cost i x < sInf (C i) + s i := by
    filter_upwards [hspos, h 1 zero_lt_one] with i hi ⟨x, hx, _⟩
    obtain ⟨v, ⟨y, hy, rfl⟩, hv⟩ := exists_lt_of_csInf_lt
      (show (C i).Nonempty from ⟨_, x, hx, rfl⟩)
      (show sInf (C i) < sInf (C i) + s i by linarith)
    exact ⟨y, hy, hv⟩
  obtain ⟨w, hw⟩ : ∃ w : ι → X, ∀ᶠ i in l, p i (w i) ∧
      cost i (w i) < sInf (C i) + s i := by
    let w (i : ι) := if hi : ∃ x, p i x ∧ cost i x < sInf (C i) + s i
      then hi.choose else Classical.choice ‹Nonempty X›
    exact ⟨w, he.mono fun i hi => by simpa [w, dite_eq_left hi] using hi.choose_spec⟩
  refine ⟨w, hw.mono fun i hi => hi.1, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hw, h (ε / 2) (half_pos hε),
    (tendsto_order.mp hs).2 (ε / 2) (half_pos hε)] with i hi ⟨x, hx, hcost⟩ hsmall
  have hb := csInf_le (hC i) (show cost i x ∈ C i from ⟨x, hx, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg i (w i) hi.1)]
  linarith [hi.2]

private structure InitialMarkChoice where
  error : ℝ := 0
  bad : Set ℂ := ∅
  star : ℂ := 0
  minus : ℂ := 0
  plus : ℂ := 0
  deriving Inhabited

private def InitialMarkChoice.Valid {d : ℕ} (f : RatdefsSpec.Rat d)
    (μ : CoefficientSpec.SphereCoefficient univ) (P : ℂ → DiskSpec.S)
    (ν : DiskSpec.UnitPhase) (m : InitialMarkChoice) : Prop :=
  let Q := square 5
  0 ≤ m.error ∧ MeasurableSet m.bad ∧ m.bad ⊆ Q ∧
  (∀ z ∈ Q \ m.bad, GoodCentersSpec.IsGoodCenter f μ Q P (fun _ => (ν : ℂ)) m.error z) ∧
  m.star ∈ DiskSpec.disk 0 (1 / 100) ∩ (Q \ m.bad) ∧
  m.minus ∈ DiskSpec.disk (-Complex.I) (1 / 100) ∩ (Q \ m.bad) ∧
  m.plus ∈ DiskSpec.disk Complex.I (1 / 100) ∩ (Q \ m.bad) ∧
  GoodCentersSpec.HasSmallExceptionalDensity m.bad (1 / 10^6) m.minus ∧
  GoodCentersSpec.HasSmallExceptionalDensity m.bad (1 / 10^6) m.plus

private theorem mark_disk_subset {c : ℂ} (hc : ‖c‖ ≤ 1) :
    DiskSpec.disk c (1 / 100) ⊆ square 5 := by
  intro z hz
  have hz : ‖z - c‖ < 1 / 100 := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz
  have hn := norm_add_le (z - c) c
  rw [sub_add_cancel] at hn
  change |z.re| < 5 - 0 ∧ |z.im| < 5 - 0
  exact ⟨by linarith [Complex.abs_re_le_norm z], by linarith [Complex.abs_im_le_norm z]⟩

private theorem choose_mark {B C : Set ℂ} (h : DiskSpec.planeArea (B ∪ C) <
    ENNReal.ofReal (Real.pi * (1 / 100 : ℝ)^2)) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∃ z ∈ DiskSpec.disk c (1 / 100) ∩ (square 5 \ B), z ∉ C := by
  by_contra! hnone
  have hsub : DiskSpec.disk c (1 / 100) ⊆ B ∪ C := by
    intro z hz
    by_cases hb : z ∈ B
    · exact Or.inl hb
    · exact Or.inr (hnone z ⟨hz, mark_disk_subset hc hz, hb⟩)
  have hm := measure_mono (μ := DiskSpec.planeArea) hsub
  change volume (Metric.ball c (1 / 100)) ≤ _ at hm
  rw [Complex.volume_ball] at hm
  apply (not_le_of_gt h)
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi] at hm
  rw [ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 / 100 : ℝ)), mul_comm]
  exact hm

private theorem eventually_mark_choices {d : ℕ} {hd : 2 ≤ d} {f : RatdefsSpec.Rat d}
    {μ : CoefficientSpec.SphereCoefficient univ} {l : Filter ℕ} {ν : DiskSpec.UnitPhase}
    {P : ℕ → ℂ → DiskSpec.S}
    (hμ : FieldsSpec.NormalizedJuliaField hd f μ)
    (hP : ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn (square 5) (P n))
    (hInt : ∀ᶠ n in l, IntegrableOn
      (fun z => ‖CoefficientSpec.planeSphereBeltramiPull (P n) μ z - (ν : ℂ)‖)
      (square 5) DiskSpec.planeArea)
    (hlim : Tendsto (fun n => ∫ z in square 5,
      ‖CoefficientSpec.planeSphereBeltramiPull (P n) μ z - (ν : ℂ)‖ ∂DiskSpec.planeArea)
      l (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∃ m : InitialMarkChoice, m.Valid f μ (P n) ν ∧
      max m.error (DiskSpec.planeArea.real m.bad) < ε := by
  classical
  intro ε hε
  by_contra h
  have hbad := Filter.not_eventually.mp h
  let E (n : ℕ) := ∫ z in square 5,
      ‖CoefficientSpec.planeSphereBeltramiPull (P n) μ z - (ν : ℂ)‖ ∂DiskSpec.planeArea
  have hs (k : ℕ) : ∃ n, DiskSpec.PlaneSphereUnivalentOn (square 5) (P n) ∧
      IntegrableOn (fun z => ‖CoefficientSpec.planeSphereBeltramiPull (P n) μ z - (ν : ℂ)‖)
        (square 5) DiskSpec.planeArea ∧
      E n < 1 / ((k : ℝ) + 1) ∧ ¬ ∃ m : InitialMarkChoice, m.Valid f μ (P n) ν ∧
        max m.error (DiskSpec.planeArea.real m.bad) < ε := by
    have hsmall := (tendsto_order.mp hlim).2 (1 / ((k : ℝ) + 1)) (by positivity)
    exact (hbad.and_eventually (hP.and (hInt.and hsmall))).exists.imp (fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩)
  choose n hn using hs
  have he : Tendsto (E ∘ n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun k => (hn k).2.2.1.le)
  have hbounded : Bornology.IsBounded (square 5) :=
    (closed_square_compact 5).isBounded.subset (square_subset_closed le_rfl)
  obtain ⟨err, B, herr, herrlim, hB, hBlim, hgood, hdensity⟩ :=
    centers_good hd f μ (square 5) (P ∘ n) (fun _ => (ν : ℂ)) (rectangle_open 5 5 0)
      hbounded (fun k => (hn k).1) continuousOn_const (fun _ _ => ν.property)
      hμ (fun k => (hn k).2.1) he
  obtain ⟨C, _, hClim, hsmall⟩ := hdensity (1 / 10^6) (by positivity)
  have harea : Tendsto (fun k => DiskSpec.planeArea.real (B k)) atTop (𝓝 0) := by
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hBlim
  have hunion : Tendsto (fun k => DiskSpec.planeArea (B k ∪ C k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hBlim.add hClim) (fun _ => zero_le) (fun _ => measure_union_le _ _)
  have hball := (tendsto_order.mp hunion).2 (ENNReal.ofReal (Real.pi * (1 / 100 : ℝ)^2))
    (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨k, hk, he, hb⟩ :=
    (hball.and (((tendsto_order.mp herrlim).2 ε hε).and ((tendsto_order.mp harea).2 ε hε))).exists
  obtain ⟨z₀, hz₀, _⟩ := choose_mark hk (c := 0) (by simp)
  obtain ⟨zMinus, hzMinus, hzMinusC⟩ := choose_mark hk (c := -Complex.I) (by simp)
  obtain ⟨zPlus, hzPlus, hzPlusC⟩ := choose_mark hk (c := Complex.I) (by simp)
  exact (hn k).2.2.2 ⟨⟨err k, B k, z₀, zMinus, zPlus⟩,
    ⟨(herr k).le, (hB k).1, (hB k).2, hgood k, hz₀, hzMinus, hzPlus,
      hsmall k zMinus hzMinusC, hsmall k zPlus hzPlusC⟩, max_lt he hb⟩


open RatdefsSpec (Rat)
local notation "ratItr" => RatdefsSpec.ratIterate
open DiskSpec (S)
open RtOppDataSpec (ChartPowerOn ChartPowerNearTranslation)

private theorem similarity_injective {c : ℂ} {s : ℝ} (hs : 0 < s) :
    Injective (fun z : ℂ => c + (s : ℂ) * z) := by
  intro x y h
  exact mul_left_cancel₀ (by exact_mod_cast hs.ne') (add_left_cancel h)

private theorem similarity_holomorphic {c : ℂ} {s : ℝ} {U : Set ℂ}
    (hU : IsOpen U) : Holomorphic (M := .plane) (N := .plane) U
      (fun z : ℂ => c + (s : ℂ) * z) := by
  exact ⟨hU, fun z _ => (differentiableAt_const _).add
    ((differentiableAt_const _).mul differentiableAt_id)⟩

private theorem similarity_normalizes {d : ℕ} {f : Rat d} {j : ℕ}
    {D : Set ℂ} {P : ℂ → S} {c : ℂ} {s ε : ℝ} {v : ℂ}
    (hs : 0 < s) (hA : MapsTo (fun z : ℂ => c + (s : ℂ) * z) (closedCoordinateSquare 8) D)
    (h : ChartPowerNearTranslation f j D P
      ((fun z : ℂ => c + (s : ℂ) * z) '' closedCoordinateSquare 8) v ε) :
    ChartPowerNearTranslation f j ((fun z : ℂ => c + (s : ℂ) * z) ⁻¹' D)
      (fun z => P (c + (s : ℂ) * z)) (closedCoordinateSquare 8) (v / (s : ℂ)) (ε / s) := by
  refine ⟨hA, fun z hz => ?_⟩
  obtain ⟨w, hw, he, hn⟩ := h.2 _ ⟨z, hz, rfl⟩
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let u := (w - c) / (s : ℂ)
  have hu : c + (s : ℂ) * u = w := by dsimp [u]; field_simp; ring
  refine ⟨u, by simpa only [mem_preimage, hu] using hw, by simpa only [hu] using he, ?_⟩
  have heq : u - z - v / (s : ℂ) = (w - (c + (s : ℂ) * z) - v) / (s : ℂ) := by
    dsimp [u]
    field_simp
    ring
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hn hs.le

/-- Iterating eight times uses only starts in the larger square. -/
private theorem repeat_eight {d : ℕ} {f : Rat d} {j : ℕ} {U : Set ℂ} {P : ℂ → S}
    {v : ℂ} {ε : ℝ} (_he : 0 ≤ ε) (he₁ : ε ≤ 1) (hv : 16 * ‖v‖ ≤ 1)
    (h : ChartPowerNearTranslation f j U P (closedCoordinateSquare 8) v (ε * ‖v‖)) :
    ChartPowerNearTranslation f (8 * j) U P (square 7) (8 * v) (ε * (8 * ‖v‖)) := by
  have h78 := square_subset_closed (by norm_num : (7 : ℝ) ≤ 8)
  refine ⟨h78.trans h.1, fun z hz => ?_⟩
  have iter : ∀ k : ℕ, k ≤ 8 → ∃ w ∈ U, ratItr f (k * j) (P z) = P w ∧
      ‖w - z - (k : ℂ) * v‖ ≤ (k : ℝ) * ε * ‖v‖ ∧
      ‖w - z‖ ≤ (k : ℝ) * (2 * ‖v‖) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨z, h.1 (h78 hz), by simp [RatdefsSpec.ratIterate], by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨w, hw, heq, herr, hdist⟩ := ih (by omega)
      have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
      have hdist₁ : ‖w - z‖ ≤ 1 := hdist.trans (by
        calc
          (k : ℝ) * (2 * ‖v‖) ≤ 8 * (2 * ‖v‖) :=
            mul_le_mul_of_nonneg_right hkR (by positivity)
          _ ≤ 1 := by linarith)
      have hw8 : w ∈ closedCoordinateSquare 8 := by
        have hmem := rectangle_margin hz (w := w) (t := -1) (by simpa using hdist₁)
        apply square_subset_closed (r := 8) le_rfl
        change |w.re| < 7 - (-1) ∧ |w.im| < 7 - (-1) at hmem
        change |w.re| < 8 - 0 ∧ |w.im| < 8 - 0
        norm_num at hmem ⊢
        exact hmem
      obtain ⟨u, hu, huEq, huErr⟩ := h.2 w hw8
      have hincr : ‖u - w‖ ≤ 2 * ‖v‖ := by
        have hn := norm_add_le (u - w - v) v
        rw [sub_add_cancel] at hn
        have ht := mul_le_mul_of_nonneg_right he₁ (norm_nonneg v)
        linarith
      refine ⟨u, hu, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]
        change ((f.val)^[k * j + j]) (P z) = P u
        rw [add_comm, Function.iterate_add_apply]
        exact (congrArg (ratItr f j) heq).trans huEq
      · rw [Nat.cast_succ, Nat.cast_succ]
        have hsplit : u - z - ((k : ℂ) + 1) * v =
            (u - w - v) + (w - z - (k : ℂ) * v) := by ring
        rw [hsplit]
        exact (norm_add_le _ _).trans (by linarith [mul_nonneg _he (norm_nonneg v)])
      · rw [Nat.cast_succ]
        have hsplit : u - z = (u - w) + (w - z) := by ring
        rw [hsplit]
        exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨w, hw, heq, herr, _⟩ := iter 8 le_rfl
  exact ⟨w, hw, heq, by push_cast at herr; simpa [mul_assoc, mul_comm, mul_left_comm] using herr⟩

private theorem exact_coordinate {d : ℕ} {f : Rat d} {j : ℕ} {U : Set ℂ}
    {P : ℂ → S} {V : Set ℂ} (hV : IsOpen V)
    (hP : DiskSpec.PlaneSphereUnivalentOn U P)
    {v : ℂ} {e : ℝ} (h : ChartPowerNearTranslation f j U P V v e) :
    ∃ M, DiskSpec.HolomorphicOn V M ∧ ChartPowerOn f j U P V M ∧
      ∀ z ∈ V, ‖M z - z - v‖ ≤ e := by
  let F := ratItr f j ∘ P
  let M := chartInverse U P ∘ F
  have hmaps : MapsTo F V (P '' U) := by
    intro z hz
    obtain ⟨w, hw, heq, _⟩ := h.2 z hz
    exact ⟨w, hw, heq.symm⟩
  have hM : Holomorphic (M := .plane) (N := .plane) V M :=
    Germs.holomorphic_comp
      (Germs.holomorphic_comp (holomorphic_restrict (M := .plane) (N := .sphere) hP.1 hV h.1)
        (iterate_holo f j) (mapsTo_univ ..))
      (inverse_holomorphic (M := .plane) (N := .sphere) hP.1 hP.2) hmaps
  have hcoord (z : ℂ) (hz : z ∈ V) : ∃ w ∈ U,
      F z = P w ∧ ‖w - z - v‖ ≤ e ∧ M z = w := by
    obtain ⟨w, hw, heq, herr⟩ := h.2 z hz
    exact ⟨w, hw, heq, herr,
      (congrArg (chartInverse U P) heq).trans (hP.2.leftInvOn_invFunOn hw)⟩
  refine ⟨M, hM, ⟨h.1, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨w, hw, _, _, heq⟩ := hcoord z hz
    rwa [heq]
  · intro z hz
    obtain ⟨w, _, hF, _, heq⟩ := hcoord z hz
    simpa only [heq, F, Function.comp_apply] using hF
  · intro z hz
    obtain ⟨w, _, _, herr, heq⟩ := hcoord z hz
    simpa only [heq] using herr


private theorem straightened_steps {d : ℕ} {f : Rat d} {j k : ℕ}
    {U : Set ℂ} {P : ℂ → S} {r v t ε δ : ℝ} {Ψ M : ℂ → ℂ}
    (hr : 0 < r) (hr' : r < 1 / 20)
    (_he : 0 ≤ ε) (he' : ε ≤ 1) (_ht : 0 < |t|) (ht' : 2 * |t| ≤ 1 / 4)
    (hδ : 0 ≤ δ)
    (hM : ChartPowerOn f j U P (square 7) M)
    (hB : ChartPowerNearTranslation f k U P (square 7) (t : ℂ) (ε * |t|))
    (hΨ : DiskSpec.UnivalentOn (trimmedRectangle 7 7 (4 * r)) Ψ)
    (hcover : trimmedRectangle 7 7 (5 * r) ⊆ Ψ '' trimmedRectangle 7 7 (4 * r))
    (hmaps : MapsTo M (trimmedRectangle 7 7 (5 * r)) (trimmedRectangle 7 7 (4 * r)))
    (hid : ∀ z ∈ trimmedRectangle 7 7 (5 * r), Ψ (M z) = Ψ z + (v : ℂ))
    (hbound : ∀ z ∈ trimmedRectangle 7 7 (4 * r),
      ‖Ψ z - z‖ ≤ 1 / 4 ∧ ‖deriv Ψ z - 1‖ ≤ δ) :
    let V := trimmedRectangle 7 7 (4 * r)
    let W := Ψ '' V
    let Q := P ∘ chartInverse V Ψ
    square 6 ⊆ W ∧
    ChartPowerOn f j W Q (square 6) (fun z => z + (v : ℂ)) ∧
    ChartPowerNearTranslation f k W Q (square 6) (t : ℂ) ((ε + 2 * δ) * |t|) := by
  let V := trimmedRectangle 7 7 (4 * r)
  let W := Ψ '' V
  let G := chartInverse V Ψ
  have h6 : square 6 ⊆ trimmedRectangle 7 7 (5 * r) := by
    intro z hz
    change |z.re| < 6 - 0 ∧ |z.im| < 6 - 0 at hz
    change |z.re| < 7 - 5 * r ∧ |z.im| < 7 - 5 * r
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hV7 : trimmedRectangle 7 7 (5 * r) ⊆ square 7 := by
    intro z hz
    exact rectangle_margin hz (by simpa using (show 0 ≤ 5 * r by positivity))
  have hpre (z : ℂ) (hz : z ∈ square 6) :
      G z ∈ trimmedRectangle 7 7 (5 * r) ∧ Ψ (G z) = z := by
    obtain ⟨x, hx, hzx⟩ := hcover (h6 hz)
    have heq : G z = x := by
      rw [← hzx]
      exact hΨ.2.leftInvOn_invFunOn hx
    rw [heq]
    refine ⟨?_, hzx⟩
    have hnorm : ‖x - z‖ ≤ 1 / 4 := by
      rw [norm_sub_rev, ← hzx]
      exact (hbound x hx).1
    have hz' : z ∈ trimmedRectangle 7 7 1 := by
      change |z.re| < (7 : ℝ) - 1 ∧ |z.im| < (7 : ℝ) - 1
      change |z.re| < (6 : ℝ) - 0 ∧ |z.im| < (6 : ℝ) - 0 at hz
      norm_num at hz ⊢
      exact hz
    exact rectangle_margin hz' (hnorm.trans (by linarith))
  refine ⟨h6.trans hcover, ⟨h6.trans hcover, ?_, ?_⟩, h6.trans hcover, ?_⟩
  · intro z hz
    exact ⟨M (G z), hmaps (hpre z hz).1, (hid _ (hpre z hz).1).trans
      (congrArg (fun w => w + (v : ℂ)) (hpre z hz).2)⟩
  · intro z hz
    have hx := (hpre z hz).1
    change ratItr f j (P (G z)) = P (G (z + (v : ℂ)))
    have hG : G (z + (v : ℂ)) = M (G z) := by
      have heq := (hid _ hx).trans (congrArg (fun w => w + (v : ℂ)) (hpre z hz).2)
      rw [← heq]
      exact hΨ.2.leftInvOn_invFunOn (hmaps hx)
    simpa only [hG] using hM.2.2 _ (hV7 hx)
  · intro z hz
    have hx := (hpre z hz).1
    obtain ⟨y, _, hyEq, hyErr⟩ := hB.2 (G z) (hV7 hx)
    have hdist : ‖y - G z‖ ≤ 2 * |t| := by
      have hb := norm_add_le (y - G z - (t : ℂ)) (t : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at hb
      linarith [mul_le_mul_of_nonneg_right he' (abs_nonneg t)]
    have hx' : G z ∈ V := rectangle_margin hx (by simp; linarith)
    have hy : y ∈ V := by
      have hzdist : ‖G z - z‖ ≤ 1 / 4 := by
        rw [norm_sub_rev, show z - G z = Ψ (G z) - G z by rw [(hpre z hz).2]]
        exact (hbound _ hx').1
      have hdy := norm_add_le (y - G z) (G z - z)
      have hzy : ‖y - z‖ ≤ 1 / 2 := by
        rw [sub_add_sub_cancel] at hdy
        linarith
      have hz' : z ∈ trimmedRectangle 7 7 1 := by
        change |z.re| < (7 : ℝ) - 1 ∧ |z.im| < (7 : ℝ) - 1
        change |z.re| < (6 : ℝ) - 0 ∧ |z.im| < (6 : ℝ) - 0 at hz
        norm_num at hz ⊢
        exact hz
      exact rectangle_margin hz' (hzy.trans (by linarith))
    refine ⟨Ψ y, mem_image_of_mem _ hy, ?_, ?_⟩
    · change ratItr f k (P (G z)) = P (G (Ψ y))
      rw [show G (Ψ y) = y from hΨ.2.leftInvOn_invFunOn hy]
      exact hyEq
    let F : ℂ → ℂ := fun x => Ψ x - x
    have hdiff : ∀ x ∈ V, DifferentiableAt ℂ F x :=
      fun x hx => (hΨ.1.2 x hx).sub differentiableAt_id
    have hder : ∀ x ∈ V, ‖deriv F x‖ ≤ δ := by
      intro x hx
      have hhas : HasDerivAt F (deriv Ψ x - 1) x :=
        (hΨ.1.2 x hx).hasDerivAt.sub (hasDerivAt_id x)
      rw [hhas.deriv]
      exact (hbound x hx).2
    have hdiffBound := (rectangle_convex 7 7 (4 * r)).norm_image_sub_le_of_norm_deriv_le
      hdiff hder hx' hy
    rw [← (hpre z hz).2]
    have heq : Ψ y - Ψ (G z) - (t : ℂ) =
        (F y - F (G z)) + (y - G z - (t : ℂ)) := by dsimp [F]; ring
    rw [heq]
    exact (norm_add_le _ _).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hdist hδ])


open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1)
local notation "pullSphereField" => CoefficientSpec.planeSphereBeltramiPull
open BaseTransportSpec (ModelCoefficientTendstoLocallyL1)
open CompactConvergenceSpec (HolomorphicConvergence)

private theorem transport_similarity {l : Filter ℕ} [l.NeBot]
    {D V : Set ℂ} {P : ℕ → ℂ → S} {μ : SphereCoefficient univ} {ν : DiskSpec.UnitPhase}
    {c : ℂ} {s : ℝ} {Ψ : ℕ → ℂ → ℂ} {W : Set ℂ}
    (hs : 0 < s) (hD : IsOpen D) (hW : IsOpen W)
    (hP : ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn D (P n))
    (hμ : CoefficientSpec.CoefficientNormalized μ)
    (hA : MapsTo (fun z : ℂ => c + (s : ℂ) * z) V D)
    (hAW : MapsTo (fun z : ℂ => c + (s : ℂ) * z) W D)
    (hΨ : ∀ᶠ n in l, DiskSpec.UnivalentOn V (Ψ n) ∧ W ⊆ Ψ n '' V)
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z ∈ V, ‖Ψ n z - z‖ < ε)
    (hL : CoefficientTendstoLocallyL1 l (fun _ => D)
      (fun n => pullSphereField (P n) μ) D (fun _ => (ν : ℂ))) :
    CoefficientTendstoLocallyL1 l (fun n => Ψ n '' V)
      (fun n => pullSphereField
        (fun z => P n (c + (s : ℂ) * chartInverse V (Ψ n) z)) μ) W (fun _ => (ν : ℂ)) := by
  classical
  let A (z : ℂ) := c + (s : ℂ) * z
  let U (n : ℕ) := Ψ n '' V
  let G (n : ℕ) := A ∘ chartInverse V (Ψ n)
  have hG : ∀ᶠ n in l, Holomorphic (M := .plane) (N := .plane) (U n) (G n) ∧
      MapsTo (G n) (U n) D ∧ InjOn (G n) (U n) := by
    filter_upwards [hΨ] with n hn
    have hm : MapsTo (chartInverse V (Ψ n)) (U n) V := fun _ hx => invFunOn_mem hx
    exact ⟨Germs.holomorphic_comp (inverse_holomorphic (M := .plane) (N := .plane) hn.1.1 hn.1.2)
      (similarity_holomorphic hn.1.1.1) hm, hA.comp hm,
      (similarity_injective hs).injOn.comp
        ((show SurjOn (Ψ n) V (U n) from fun _ hx => hx).rightInvOn_invFunOn.injOn) hm⟩
  have hconv : HolomorphicConvergence (M := .plane) (N := .plane) l U G W A := by
    refine ⟨hW, hG.mono fun _ h => h.1, ?_, ?_⟩
    · intro K _ hK
      exact hΨ.mono fun n hn => hK.trans hn.2
    · intro K _ hK ε hε
      filter_upwards [hΨ, hclose (ε / s) (div_pos hε hs)] with n hn hc z hz
      obtain ⟨x, hx, hzx⟩ := hn.2 (hK hz)
      have he : chartInverse V (Ψ n) z = x := by
        rw [← hzx]
        exact hn.1.2.leftInvOn_invFunOn hx
      change dist (A (chartInverse V (Ψ n) z)) (A z) < ε
      rw [he, dist_eq_norm, show A x - A z = (s : ℂ) * (x - z) by dsimp [A]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_sub_rev, ← hzx]
      exact (by simpa [mul_comm] using (lt_div_iff₀ hs).mp (hc x hx))
  let v (n : ℕ) : AEEqFun ℂ ℂ (DiskSpec.planeArea.restrict D) :=
    if hp : DiskSpec.PlaneSphereUnivalentOn D (P n) then
      let hm := coefficientPull_measurable (M := .plane) (N := .sphere) hp.1
      CoefficientSpec.weightedCoefficientPull (P n) _ hm.1 hm.2 μ
    else 0
  let ω : AEEqFun ℂ ℂ (DiskSpec.planeArea.restrict D) := AEEqFun.const _ (ν : ℂ)
  have hω : (ω : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict D] (fun _ => (ν : ℂ)) :=
    AEEqFun.coeFn_const ..
  have hrep : ∀ᶠ n in l, (v n : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict D]
      pullSphereField (P n) μ := by
    filter_upwards [hP] with n hp
    rw [show v n = _ from dite_eq_left hp]
    have hm := coefficientPull_measurable (M := .plane) (N := .sphere) hp.1
    exact (coefficientClassPull_ae hm.1 hm.2 μ (μ : S → ℂ) hp.1
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hD hp.2)
      isOpen_univ (mapsTo_univ ..) EventuallyEq.rfl).trans
        (EventuallyEq.of_eq (coefficientPull_coordinates.2.1 (P n) μ))
  have hnorm : ∀ᶠ n in l, ∀ᵐ z ∂DiskSpec.planeArea.restrict D, ‖v n z‖ ≤ 1 := by
    filter_upwards [hP, hrep] with n hp heq
    have hb : ∀ᵐ y ∂DiskSpec.sphericalArea.restrict univ, ‖μ y‖ ≤ 1 :=
      hμ.mono fun y hy => by rcases hy with h | h <;> simp [h]
    have h := (coefficientPull_norm (M := .plane) (N := .sphere) μ hp.1
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hD hp.2) isOpen_univ (mapsTo_univ ..)).2 1 hb
    have h' : ∀ᵐ x ∂DiskSpec.planeArea.restrict D,
        ‖pullSphereField (P n) μ x‖ ≤ 1 := by
      change ∀ᵐ x ∂DiskSpec.planeArea.restrict D,
        ‖CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (P n) μ x‖ ≤ 1 at h
      rwa [coefficientPull_coordinates.2.1] at h
    filter_upwards [h', heq] with z hz he
    simpa [he] using hz
  have hLv : ModelCoefficientTendstoLocallyL1 (M := .plane) l (fun _ => D)
      (fun n z => v n z) D ω := by
    refine ⟨hL.1, fun K hK hKD => ?_⟩
    obtain ⟨hconst, hint, hlim⟩ := hL.2 K hK hKD
    have hωK := ae_restrict_of_ae_restrict_of_subset hKD hω
    refine ⟨hconst.congr (EventuallyEq.symm hωK), ?_, hlim.congr' ?_⟩
    · filter_upwards [hint, hrep] with n hn he
      exact hn.congr (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hKD he))
    · filter_upwards [hrep] with n he
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hKD he, hωK] with z hz hw
      rw [hz, hw]
  have hnc := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hW
    (similarity_injective (c := c) hs).injOn
  have htrans := baseTransport (M := .plane) (N := .plane) v ω hconv hnc hD hAW
    ⟨1, zero_le_one, hnorm⟩ hLv
  have hlimit : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) A (ω : ℂ → ℂ)
      =ᵐ[DiskSpec.planeArea.restrict W] (fun _ => (ν : ℂ)) := by
    have hh := coefficientPull_ae (similarity_holomorphic (s := s) (c := c) hW)
      hnc hD hAW hω
    apply hh.trans
    rw [coefficientPull_coordinates.1]
    apply Eventually.of_forall
    intro z
    have hd : HasDerivAt A (s : ℂ) z := by
      simpa [A] using (((hasDerivAt_id z).const_mul (s : ℂ)).const_add c)
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    change (ν : ℂ) * (star (deriv A z) / deriv A z) = (ν : ℂ)
    simp [hd.deriv, hs']
  have hpull : ∀ᶠ n in l, CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (G n) (v n)
      =ᵐ[DiskSpec.planeArea.restrict (U n)] pullSphereField (P n ∘ G n) μ := by
    filter_upwards [hG, hP, hrep] with n ⟨hg, hmap, hinj⟩ hp he
    have hn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane)
      (((Germs.holomorphic_iff _ _).mp hg).1) hinj
    have hcomp := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
      (μ : S → ℂ) hg hn hp.1 hmap
    change CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (P n ∘ G n) μ
      =ᵐ[DiskSpec.planeArea.restrict (U n)]
        CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (G n)
          (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (P n) μ) at hcomp
    rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1] at hcomp
    exact (coefficientPull_ae (M := .plane) (N := .plane) hg hn hD hmap he).trans
      (EventuallyEq.symm hcomp)
  refine ⟨fun K _ hK => hΨ.mono (fun n hn => hK.trans hn.2), fun K hK hKW => ?_⟩
  obtain ⟨hvi, hvn, hvl⟩ := htrans.2 K hK hKW
  have hlimK := ae_restrict_of_ae_restrict_of_subset hKW hlimit
  have hpullK : ∀ᶠ n in l, CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (G n) (v n)
      =ᵐ[DiskSpec.planeArea.restrict K] pullSphereField (P n ∘ G n) μ := by
    filter_upwards [hΨ, hpull] with n hn he
    exact ae_restrict_of_ae_restrict_of_subset (hKW.trans hn.2) he
  refine ⟨hvi.congr hlimK, ?_, hvl.congr' ?_⟩
  · filter_upwards [hvn, hpullK] with n hi he
    exact hi.congr he
  · filter_upwards [hpullK] with n he
    apply integral_congr_ae
    filter_upwards [he, hlimK] with z hz hw
    change ‖CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (G n) (v n) z -
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) A ω z‖ =
      ‖pullSphereField (P n ∘ G n) μ z - (ν : ℂ)‖
    rw [hz, hw]

theorem initialMarks : RtInitialMarksSpec.initialMarks_type := by
  classical
  intro d hd f μ l D P ν jMinus jPlus a b h
  obtain ⟨hl, hμ, ⟨c, ρ, hρ, rfl⟩, hP, hfield, ha, hb, hpair⟩ := h
  let _ : l.NeBot := hl
  let D := DiskSpec.disk c ρ
  let s := ρ / 32
  have hs : 0 < s := by dsimp [s]; positivity
  let A (z : ℂ) := c + (s : ℂ) * z
  let U := A ⁻¹' D
  let P' (n : ℕ) := P n ∘ A
  have hA : MapsTo A (closedCoordinateSquare 8) D := by
    intro z hz
    change dist (A z) c < ρ
    rw [dist_eq_norm, show A z - c = (s : ℂ) * z by simp [A],
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hn : ‖z‖ ≤ 16 := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2])
    exact (mul_le_mul_of_nonneg_left hn hs.le).trans_lt (by dsimp [s]; linarith)
  have hDo : IsOpen D := Metric.isOpen_ball
  have hU : IsOpen U := hDo.preimage (continuous_const.add (continuous_const.mul continuous_id))
  let a₀ (n : ℕ) := min (a n) (b n) / s
  let m (n : ℕ) := max (a n) (b n) / s
  let b₀ (n : ℕ) := 8 * m n
  let σ (n : ℕ) : ℝ := if a n ≤ b n then -1 else 1
  let j (n : ℕ) := if a n ≤ b n then jMinus n else jPlus n
  let k (n : ℕ) := if a n ≤ b n then jPlus n else jMinus n
  have halim : Tendsto a₀ l (𝓝 0) := by simpa [a₀] using (ha.min hb).div_const s
  have hmlim : Tendsto m l (𝓝 0) := by simpa [m] using (ha.max hb).div_const s
  have hblim : Tendsto b₀ l (𝓝 0) := by simpa [b₀] using hmlim.const_mul 8
  have hpos : ∀ᶠ n in l, 0 < a₀ n ∧ 0 < m n ∧ a₀ n ≤ m n ∧ 0 < j n ∧ 0 < k n := by
    filter_upwards [hP] with n ⟨_, hjm, hjp, hap, hbp⟩
    by_cases h : a n ≤ b n
    · simp [a₀, m, j, k, h, div_pos hap hs,
        div_pos hbp hs, div_le_div_of_nonneg_right h hs.le, hjm, hjp]
    · have hh := (le_of_not_ge h)
      simp [a₀, m, j, k, h, min_eq_right hh, max_eq_left hh, div_pos hap hs,
        div_pos hbp hs, div_le_div_of_nonneg_right hh hs.le, hjm, hjp]
  have hσ (n : ℕ) : |σ n| = 1 := by by_cases h : a n ≤ b n <;> simp [σ, h]
  have hunit (n : ℕ) : σ n = 1 ∨ σ n = -1 := by by_cases h : a n ≤ b n <;> simp [σ, h]
  have hP' : ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn U (P' n) := by
    filter_upwards [hP] with n ⟨hp, _⟩
    exact ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere) (similarity_holomorphic hU) hp.1 (mapsTo_preimage ..),
      hp.2.comp (similarity_injective hs).injOn (mapsTo_preimage ..)⟩
  let steps (n : ℕ) (e : ℝ) : Prop := 0 ≤ e ∧
    ChartPowerNearTranslation f (j n) U (P' n) (closedCoordinateSquare 8)
      ((σ n * a₀ n : ℝ) : ℂ) (e * a₀ n) ∧
    ChartPowerNearTranslation f (k n) U (P' n) (closedCoordinateSquare 8)
      ((-σ n * m n : ℝ) : ℂ) (e * m n)
  have hsteps (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l, steps n ε := by
    have hK := (closed_square_compact 8).image
      (show Continuous A from continuous_const.add (continuous_const.mul continuous_id))
    filter_upwards [hpair _ hK (image_subset_iff.mpr hA) ε hε] with n ⟨hm, hp⟩
    have hm' := similarity_normalizes hs hA hm
    have hp' := similarity_normalizes hs hA hp
    by_cases h : a n ≤ b n
    · refine ⟨hε.le, ?_, ?_⟩
      · simpa [a₀, j, σ, h, min_eq_left h, Complex.ofReal_div, neg_div, mul_div_assoc, U, P', A, D, Function.comp_def] using hm'
      · simpa [m, k, σ, h, max_eq_right h, Complex.ofReal_div, neg_div, mul_div_assoc, U, P', A, D, Function.comp_def] using hp'
    · have hh := (le_of_not_ge h)
      refine ⟨hε.le, ?_, ?_⟩
      · simpa [a₀, j, σ, h, min_eq_right hh, Complex.ofReal_div, neg_div, mul_div_assoc, U, P', A, D, Function.comp_def] using hp'
      · simpa [m, k, σ, h, max_eq_left hh, Complex.ofReal_div, neg_div, mul_div_assoc, U, P', A, D, Function.comp_def] using hm'
  obtain ⟨ε, hεsteps, hεlim⟩ := choose_vanishing (p := steps) (cost := fun _ e => e)
    halim (hpos.mono fun _ h => h.1) (fun _ _ h => h.1) (fun t ht =>
      (hsteps (t / 2) (half_pos ht)).mono fun n hn => ⟨t / 2, hn, half_lt_self ht⟩)
  obtain ⟨r₀, C, hr₀, hC, hstraight⟩ := horizontal 7 7 (by norm_num) le_rfl
  let r := min (r₀ / 2) (1 / 40)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrr : r < r₀ := (min_le_left ..).trans_lt (half_lt_self hr₀)
  have hr' : r < 1 / 20 := (min_le_right ..).trans_lt (by norm_num)
  let V := trimmedRectangle 7 7 (4 * r)
  have hV7 : V ⊆ square 7 := by
    intro z hz
    exact rectangle_margin hz (by simpa using (show 0 ≤ 4 * r by positivity))
  have hVA : MapsTo A V D := (hV7.trans (square_subset_closed (by norm_num))).trans hA
  let δ (n : ℕ) := C * ε n / r ^ 3
  let valErr (n : ℕ) := C * ε n / r ^ 2
  have hδlim : Tendsto δ l (𝓝 0) := by simpa [δ] using (hεlim.const_mul C).div_const (r^3)
  have hvallim : Tendsto valErr l (𝓝 0) := by simpa [valErr] using (hεlim.const_mul C).div_const (r^2)
  have hstraightened : ∀ᶠ n in l, ∃ Ψ : ℂ → ℂ,
      DiskSpec.UnivalentOn V Ψ ∧
      (∀ z ∈ V, ‖Ψ z - z‖ ≤ valErr n) ∧
      let W := Ψ '' V
      let Q := P' n ∘ chartInverse V Ψ
      square 6 ⊆ W ∧
      ChartPowerOn f (j n) W Q (square 6) (fun z => z + ((σ n * a₀ n : ℝ) : ℂ)) ∧
      ChartPowerNearTranslation f (8 * k n) W Q (square 6)
        ((-σ n * b₀ n : ℝ) : ℂ) ((ε n + 2 * δ n) * b₀ n) := by
    filter_upwards [hεsteps, hpos, hP',
      (tendsto_order.mp halim).2 (r^2) (by positivity),
      (tendsto_order.mp hmlim).2 (1/64) (by norm_num),
      (tendsto_order.mp hεlim).2 (min 1 (r^5)) (by positivity),
      (tendsto_order.mp hvallim).2 (1/4) (by norm_num)] with
      n ⟨he, hS, hB⟩ ⟨hap, hmp, _, _, _⟩ hPn ha₂ hm₂ he₁ hv₁
    have hva : |σ n * a₀ n| = a₀ n := by rw [abs_mul, hσ, abs_of_pos hap, one_mul]
    have hvb : |(-σ n) * m n| = m n := by rw [abs_mul, abs_neg, hσ, abs_of_pos hmp, one_mul]
    have hvB : |(-σ n) * b₀ n| = b₀ n := by
      rw [abs_mul, abs_neg, hσ, abs_of_pos (show 0 < b₀ n by dsimp [b₀]; positivity), one_mul]
    have hele := le_of_lt (he₁.trans_le (min_le_left ..))
    have h78 := square_subset_closed (by norm_num : (7 : ℝ) ≤ 8)
    have hS' : ChartPowerNearTranslation f (j n) U (P' n) (square 7)
        ((σ n * a₀ n : ℝ) : ℂ) (ε n * a₀ n) :=
      ⟨h78.trans hS.1, fun z hz => hS.2 z (h78 hz)⟩
    obtain ⟨M, hMh, hM, hMerr⟩ := exact_coordinate (rectangle_open 7 7 0) hPn hS'
    obtain ⟨Ψ, hΨ, hcov, hmap, hid, hbd⟩ := hstraight 7 7 r (σ n * a₀ n) (ε n) M
      ⟨⟨by norm_num, le_rfl, le_rfl, le_rfl, le_rfl⟩,
        ⟨hr, hrr, by rwa [hva], by simpa only [hva] using ha₂.le, he, (he₁.trans_le (min_le_right ..)).le⟩,
        hMh, by simpa only [hva] using hMerr⟩
    have hvnorm : ‖((-σ n * m n : ℝ) : ℂ)‖ = m n := by
      rw [Complex.norm_real, Real.norm_eq_abs, hvb]
    have h8 := repeat_eight he hele (show 16 * ‖((-σ n * m n : ℝ) : ℂ)‖ ≤ 1 by
      rw [hvnorm]; linarith) (by rwa [hvnorm])
    have heq : (8 : ℂ) * ((-σ n * m n : ℝ) : ℂ) = ((-σ n * b₀ n : ℝ) : ℂ) := by
      dsimp [b₀]; push_cast; ring
    rw [heq, hvnorm] at h8
    have h8' : ChartPowerNearTranslation f (8 * k n) U (P' n) (square 7)
        ((-σ n * b₀ n : ℝ) : ℂ) (ε n * |(-σ n) * b₀ n|) := by
      rw [hvB]
      exact h8
    have hδn : 0 ≤ δ n := by dsimp [δ]; positivity
    refine ⟨Ψ, hΨ, fun z hz => (hbd z hz).1, ?_⟩
    simpa only [hvB] using straightened_steps hr hr' he hele
      (show 0 < |(-σ n) * b₀ n| by rw [hvB]; dsimp [b₀]; positivity)
      (show 2 * |(-σ n) * b₀ n| ≤ 1 / 4 by rw [hvB]; dsimp [b₀]; linarith)
      hδn hM h8' hΨ hcov hmap hid
      (fun z hz => ⟨(hbd z hz).1.trans hv₁.le, (hbd z hz).2⟩)
  let Ψ (n : ℕ) : ℂ → ℂ := if hn : ∃ Ψ : ℂ → ℂ,
      DiskSpec.UnivalentOn V Ψ ∧
      (∀ z ∈ V, ‖Ψ z - z‖ ≤ valErr n) ∧
      let W := Ψ '' V
      let Q := P' n ∘ chartInverse V Ψ
      square 6 ⊆ W ∧
      ChartPowerOn f (j n) W Q (square 6) (fun z => z + ((σ n * a₀ n : ℝ) : ℂ)) ∧
      ChartPowerNearTranslation f (8 * k n) W Q (square 6)
        ((-σ n * b₀ n : ℝ) : ℂ) ((ε n + 2 * δ n) * b₀ n)
      then hn.choose else id
  let W (n : ℕ) := Ψ n '' V
  let Q (n : ℕ) := P' n ∘ chartInverse V (Ψ n)
  have hΨ : ∀ᶠ n in l, DiskSpec.UnivalentOn V (Ψ n) ∧
      (∀ z ∈ V, ‖Ψ n z - z‖ ≤ valErr n) ∧
      square 6 ⊆ W n ∧
      ChartPowerOn f (j n) (W n) (Q n) (square 6) (fun z => z + ((σ n * a₀ n : ℝ) : ℂ)) ∧
      ChartPowerNearTranslation f (8 * k n) (W n) (Q n) (square 6)
        ((-σ n * b₀ n : ℝ) : ℂ) ((ε n + 2 * δ n) * b₀ n) :=
    hstraightened.mono fun n hn => by simpa only [W, Q, Ψ, dite_eq_left hn] using hn.choose_spec
  have hQ : ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn (W n) (Q n) := by
    filter_upwards [hΨ, hP'] with n hn hp
    have hm : MapsTo (chartInverse V (Ψ n)) (W n) V := fun _ hx => invFunOn_mem hx
    have hi : InjOn (chartInverse V (Ψ n)) (W n) :=
      (show SurjOn (Ψ n) V (W n) from fun _ hx => hx).rightInvOn_invFunOn.injOn
    exact ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      (inverse_holomorphic (M := .plane) (N := .plane) hn.1.1 hn.1.2) hp.1 (hVA.comp hm),
      hp.2.comp hi (hVA.comp hm)⟩
  have hQfield : CoefficientTendstoLocallyL1 l W
      (fun n => pullSphereField (Q n) μ) (square 6) (fun _ => (ν : ℂ)) :=
    transport_similarity hs hDo (rectangle_open 6 6 0)
      (hP.mono fun _ h => h.1) hμ.2 hVA (hA.mono_left (square_subset_closed (by norm_num)))
      (hΨ.mono fun _ h => ⟨h.1, h.2.2.1⟩)
      (fun ε hε => by
        filter_upwards [hΨ, (tendsto_order.mp hvallim).2 ε hε] with n hn he z hz
        exact (hn.2.1 z hz).trans_lt he) hfield
  have h5 := closed_subset_square (by norm_num : (5 : ℝ) < 6)
  have h5field : CoefficientTendstoLocallyL1 l W
      (fun n => pullSphereField (Q n) μ) (closedCoordinateSquare 5) (fun _ => (ν : ℂ)) :=
    ⟨fun K hK hsub => hQfield.1 K hK (hsub.trans h5),
      fun K hK hsub => hQfield.2 K hK (hsub.trans h5)⟩
  obtain ⟨hconst, hInt, hIntlim⟩ := h5field.2 _ (closed_square_compact 5) Subset.rfl
  have h5sub := square_subset_closed (r := 5) le_rfl
  have hInt' : ∀ᶠ n in l, IntegrableOn
      (fun z => ‖pullSphereField (Q n) μ z - (ν : ℂ)‖) (closedCoordinateSquare 5)
      DiskSpec.planeArea :=
    hInt.mono fun n hi => (hi.sub hconst).norm
  have hsInt := hInt'.mono fun _ hn => hn.mono_set h5sub
  have hsIntlim : Tendsto (fun n => ∫ z in square 5,
      ‖pullSphereField (Q n) μ z - (ν : ℂ)‖ ∂DiskSpec.planeArea) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hIntlim
      (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    filter_upwards [hInt'] with n hn
    exact setIntegral_mono_set hn (Eventually.of_forall fun _ => norm_nonneg _) h5sub.eventuallyLE
  have hQ5 : ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn (square 5) (Q n) := by
    filter_upwards [hQ, hΨ] with n hq hp
    have hsub := h5sub.trans (h5.trans hp.2.2.1)
    exact ⟨holomorphic_restrict (M := .plane) (N := .sphere) hq.1 (rectangle_open 5 5 0) hsub,
      hq.2.mono hsub⟩
  obtain ⟨marks, hmarks, hmarklim⟩ := choose_vanishing
    (cost := fun _ (m : InitialMarkChoice) => max m.error (DiskSpec.planeArea.real m.bad))
    halim (hpos.mono fun _ h => h.1) (fun _ _ hm => hm.1.trans (le_max_left ..))
    (eventually_mark_choices hμ hQ5 hsInt hsIntlim)
  have hmarkerr : Tendsto (fun n => (marks n).error) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmarklim
      (hmarks.mono fun _ h => h.1) (Eventually.of_forall fun _ => le_max_left ..)
  have hmarkarea : Tendsto (fun n => DiskSpec.planeArea.real (marks n).bad) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmarklim
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall fun _ => le_max_right ..)
  let e (n : ℕ) := ε n + 2 * δ n
  let η (n : ℕ) := max (a₀ n) (e n)
  have helim : Tendsto e l (𝓝 0) := by simpa [e] using hεlim.add (hδlim.const_mul 2)
  have hηlim : Tendsto η l (𝓝 0) := by simpa [η] using halim.max helim
  let I (n : ℕ) : OppositeInitialData :=
    ⟨W n, Q n, a₀ n, b₀ n, η n, σ n, j n, 8 * k n,
      (marks n).star, (marks n).minus, (marks n).plus, (marks n).error, (marks n).bad⟩
  have hdata : ∀ᶠ n in l, IsOppositeInitialData f μ ν (I n) := by
    filter_upwards [hQ, hΨ, hpos, hmarks] with n hq hp ⟨ha, hm, hab, hj, hk⟩ hmark
    refine ⟨hq, ha, by dsimp [I, b₀]; linarith, le_max_left .., hunit n, hj,
      Nat.mul_pos (by decide) hk, ?_, ?_, hmark⟩
    · refine ⟨1, zero_lt_one, ?_⟩
      have hdom : trimmedRectangle 5 5 (-1) ⊆ square 6 := by
        intro z hz
        change |z.re| < (5 : ℝ) - (-1) ∧ |z.im| < (5 : ℝ) - (-1) at hz
        change |z.re| < (6 : ℝ) - 0 ∧ |z.im| < (6 : ℝ) - 0
        norm_num at hz ⊢
        exact hz
      have hT := hp.2.2.2.1
      exact ⟨hdom.trans hT.1, hT.2.1.mono_left hdom, fun z hz => hT.2.2 z (hdom hz)⟩
    · have hdom := closed_subset_square (by norm_num : (4 : ℝ) < 6)
      have hB := hp.2.2.2.2
      refine ⟨hdom.trans hB.1, fun z hz => ?_⟩
      obtain ⟨y, hy, heq, herr⟩ := hB.2 z (hdom hz)
      refine ⟨y, hy, heq, ?_⟩
      change ‖y - z - (-((σ n * b₀ n : ℝ) : ℂ))‖ ≤ η n * b₀ n
      rw [← Complex.ofReal_neg, ← neg_mul]
      exact herr.trans (mul_le_mul_of_nonneg_right (le_max_right (a₀ n) (e n))
        (by dsimp [b₀]; positivity))
  refine ⟨c, s, fun _ => V, Ψ, I, hs, hA, ⟨hl, hμ, hdata, hblim, hηlim, hmarkerr,
    hmarkarea, h5field⟩, ?_, ?_⟩
  · filter_upwards [hΨ] with n hn
    refine ⟨hVA, hn.1, rfl, fun _ _ => rfl, rfl, ?_, ?_⟩
    · dsimp [I, b₀, m]; ring
    · by_cases h : a n ≤ b n <;> simp [I, j, k, σ, h]
  · intro t ht
    filter_upwards [hΨ, hpos, (tendsto_order.mp helim).2 t ht] with n hn hp he
    have hB := hn.2.2.2.2
    refine ⟨hB.1, fun z hz => ?_⟩
    obtain ⟨y, hy, heq, herr⟩ := hB.2 z hz
    refine ⟨y, hy, heq, ?_⟩
    change ‖y - z - (-((σ n * b₀ n : ℝ) : ℂ))‖ ≤ t * b₀ n
    rw [← Complex.ofReal_neg, ← neg_mul]
    exact herr.trans (mul_le_mul_of_nonneg_right he.le (by dsimp [b₀]; exact mul_nonneg (by norm_num) hp.2.1.le))

end YeChenII
