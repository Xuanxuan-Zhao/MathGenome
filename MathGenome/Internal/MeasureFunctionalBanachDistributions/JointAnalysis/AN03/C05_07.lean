import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C05_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.LocalDecomposition
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C05_05

noncomputable section
universe u
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace JointAnalysis.AN03.C05_07
open D11.Ch03 D11.Ch13.RegularMeasureDifferentiation D11.Ch13.RegularShrinking
open D11.Ch13.MeasureDifferentiation
open Specs.D11.Ch03.LebesgueMeasures Specs.D11.Ch14.ExtendedSignedVariant
open Specs.JointAnalysis.AN03.C05_07

variable {n : ℕ} [hn : NeZero n] {K : Type} [RCLike K]

/-- Select a counterexample at each radius where one exists. This handles
different cubes of equal size even when the index filter is arbitrary. -/
private lemma limits_of_nice {v : Set (Point n) → K} {a : K} {x : Point n}
    (h : ScalarNiceLimit v a x) : Limits.{u} v a x := by
  classical
  refine ⟨h, ?_⟩
  intro ι l e s hs hx ht
  let Q := fun i => closedCube (e i) (s i)
  let r := fun i => 2 * Real.sqrt n * s i
  let c : ℝ := ((4 * Real.sqrt n) ^ n)⁻¹
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn.out
  have hc : 0 < c := by unfold c; positivity
  have hr (i) : 0 < r i := mul_pos (by positivity) (hs i)
  have hq (i) : Q i ⊆ ball x (r i) ∧
      ENNReal.ofReal c * lebesgue_value n (ball x (r i)) ≤ lebesgue_value n (Q i) := by
    apply (C05_05.cube_fraction (e i) (s i) (hs i) (Q i) _ Subset.rfl x (hx i)).2
    exact image_mono (fun y hy j => (hy j).le)
  constructor
  · intro i
    have hb := Averages.ball_measure x (r i) (hr i)
    exact ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hb.1.ne').trans_le (hq i).2,
      (measure_mono (hq i).1).trans_lt hb.2.1⟩
  have tr : Tendsto r l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using ht.const_mul (2 * Real.sqrt n),
      Eventually.of_forall hr⟩
  intro U hU
  let F := fun E : Set (Point n) => (lebesgue_value n E).toReal⁻¹ • v E
  let bad := fun t => ∃ i, r i = t ∧ F (Q i) ∉ U
  let E := fun t => if b : bad t then Q b.choose else ball x t
  have nice : NiceFamily x (min c 1) E := by
    refine ⟨lt_min hc zero_lt_one, ?_⟩
    intro t _
    dsimp only [E]
    split
    · next b =>
        have hsel := hq b.choose
        rw [b.choose_spec.1] at hsel
        exact ⟨(closedCube_isClosed (e b.choose) (s b.choose)).measurableSet, hsel.1,
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (min_le_left c 1)) zero_le).trans hsel.2⟩
    · refine ⟨measurableSet_ball, Subset.rfl, ?_⟩
      exact mul_le_of_le_one_left' (by simp)
  have ev : ∀ᶠ i in l, F (E (r i)) ∈ U := ((h _ E nice).2.comp tr) hU
  change ∀ᶠ i in l, F (Q i) ∈ U
  filter_upwards [ev] with i hi
  by_contra hi'
  have b : bad (r i) := ⟨i, rfl, hi'⟩
  rw [show E (r i) = Q b.choose from dite_eq_left b] at hi
  exact b.choose_spec.2 hi

private lemma finishLimits {v w : Set (Point n) → K} {a : K} {x : Point n}
    (σ : Measure (Point n)) [IsFiniteMeasureOnCompacts σ]
    (hb : Tendsto (fun r => measureRatio σ (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hv : ScalarNiceLimit v a x) (hw : ScalarNiceLimit w 0 x) :
    Limits.{u} v a x ∧ Limits.{u} w 0 x ∧ Limits.{u} (fun E => (σ E).toReal) 0 x :=
  ⟨limits_of_nice hv, limits_of_nice hw, limits_of_nice (singular_nice_of_balls σ hb)⟩

theorem positive : Specs.JointAnalysis.AN03.C05_07.positive.{u} := by
  intro n _ ν _ _
  obtain ⟨hex, hall⟩ := LocalDecomposition.positive ν
  refine ⟨hex, ?_⟩
  intro f σ hd
  have := positive_singular_compact_finite ν σ f hd
  obtain ⟨hi, _, N, hm, hz, h⟩ := hall f σ hd
  refine ⟨hi, this, N, hm, hz, ?_⟩
  intro x hx
  obtain ⟨_, hb, hv, hw⟩ := h x hx
  exact finishLimits σ hb hv hw

theorem signed_given : Specs.JointAnalysis.AN03.C05_07.signed_given.{u} := by
  intro n _ ν a s _ _ he ha hs f g hf hg hfg
  obtain ⟨_, hfin, hi, hν, hsf, N, hm, hz, h⟩ :=
    LocalDecomposition.signed_given ν a s he ha hs f g hf hg hfg
  refine ⟨hν, hsf, hi, hfin, N, hm, hz, ?_⟩
  intro x hx
  obtain ⟨_, hb, hv, hw⟩ := h x hx
  exact finishLimits (variation_value s) hb hv hw

theorem signed : Specs.JointAnalysis.AN03.C05_07.signed.{u} := by
  intro n _ ν _ _
  obtain ⟨a, s, f, hd, hf, hi, _⟩ := LocalDecomposition.signed ν
  have hs : variation_value s ⟂ₘ volume := by
    obtain ⟨A, hA, hsA, hmA⟩ := hd.2.2.2.2.2
    exact ⟨Aᶜ, hA.compl, hsA, by rw [compl_compl]; exact hmA⟩
  exact ⟨a, s, f, hd, hf, signed_given ν a s hd.2.2.2.1 hd.2.2.2.2.1 hs f f hf hi.1
    (EventuallyEq.refl _ _)⟩

theorem complex_given : Specs.JointAnalysis.AN03.C05_07.complex_given.{u} := by
  intro n _ ν a s _ _ he ha hs g hg hi hv
  obtain ⟨hfin, hloc, N, hm, hz, h⟩ :=
    LocalDecomposition.complex_given ν a s he ha hs g hg hi hv
  refine ⟨hloc, inferInstance, N, hm, hz, ?_⟩
  intro x hx
  obtain ⟨_, hb, hv', hw⟩ := h x hx
  exact finishLimits s.variation hb hv' hw

theorem complex : Specs.JointAnalysis.AN03.C05_07.complex.{u} := by
  intro n _ ν hν ho
  have : IsFiniteMeasureOnCompacts (Specs.D11.Ch14.TotalVariation.totalVariation_value ν) := hν
  have : Measure.OuterRegular (Specs.D11.Ch14.TotalVariation.totalVariation_value ν) := ho
  obtain ⟨a, s, f, hd, hf, hi, N, hm, hz, h⟩ := LocalDecomposition.complex ν
  have : IsFiniteMeasure s.variation := hd.2.1
  refine ⟨a, s, f, hd, hf, hi, inferInstance, N, hm, hz, ?_⟩
  intro x hx
  obtain ⟨_, hb, hv, hw⟩ := h x hx
  exact finishLimits s.variation hb hv hw

end JointAnalysis.AN03.C05_07
