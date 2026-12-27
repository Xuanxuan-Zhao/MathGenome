import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.RealConverse
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.UnionFunctional
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.SemifiniteOrder

open MeasureTheory D11.Ch20.PairingNormEndpoint D11.Ch20.IntegralPairing
open Specs.JointAnalysis.AN03.D02_01
open scoped ENNReal
universe u v
namespace JointAnalysis.AN03.RealConverse

private theorem bounded_density {X : Type u} [MeasurableSpace X] {μ : Measure X}
    (onto : Function.Surjective (pairing (𝕜 := ℝ) μ 1 ∞))
    (L : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ g : X → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧
      ∀ f, L f = ∫ x, f x * g x ∂μ := by
  obtain ⟨G, rfl⟩ := onto L
  have hm := (Lp.stronglyMeasurable G).measurable
  let E := {x | ‖G x‖ ≤ ‖G‖}
  have hE : MeasurableSet E := measurableSet_le hm.norm measurable_const
  refine ⟨E.indicator (⇑G), hm.indicator hE, ⟨‖G‖, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact hx
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  · intro f
    refine (pairing_eq_integral μ 1 ∞ G f).2.trans (integral_congr_ae ?_)
    filter_upwards [ae_norm_le G] with x hx
    rw [Set.indicator_of_mem (show x ∈ E from hx)]

theorem union_density : Specs.JointAnalysis.AN03.RealConverse.union_density.{u,v} := by
  classical
  intro X _ μ hμ onto ι A hA
  obtain ⟨L, _, hL, _, _⟩ := UnionFunctional.exists_functional μ A hA
  obtain ⟨g, mg, bg, rep⟩ := bounded_density onto L
  let χ (B : Set X) := B.indicator (fun _ => (1 : ℝ))
  have mc (B : Set X) (hB : MeasurableSet B) : Measurable (χ B) :=
    measurable_const.indicator hB
  have bc (B : Set X) : ∃ C : ℝ, ∀ x, ‖χ B x‖ ≤ C := by
    refine ⟨1, fun x => ?_⟩
    by_cases hx : x ∈ B <;> simp [χ, hx]
  have test (B : Set X) (hB : MeasurableSet B) (f : Lp ℝ 1 μ) :
      (∫ x, f x * χ B x ∂μ) = ∫ x in B, f x ∂μ := by
    rw [← integral_indicator hB]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ B <;> simp [χ, hx]
  have lower (i : ι) : ∀ᵐ x ∂μ, χ (A i) x ≤ g x := by
    refine SemifiniteOrder.ae_le_of_L1_tests hμ (mc _ (hA i)) mg (bc _) bg ?_
    intro f hf
    rw [test _ (hA i), ← rep, (hL f hf).1]
    have hb : BddAbove (Set.range (fun t : Finset ι => ∫ x in ⋃ j ∈ t, A j, f x ∂μ)) :=
      ⟨∫ x, f x ∂μ, Set.forall_mem_range.mpr fun _ =>
        setIntegral_le_integral (L1.integrable_coeFn f) hf⟩
    simpa using le_ciSup hb ({i} : Finset ι)
  have upper (H : Set X) (mH : MeasurableSet H)
      (hH : ∀ i, essentialLEValue μ (A i) H) : ∀ᵐ x ∂μ, g x ≤ χ H x := by
    refine SemifiniteOrder.ae_le_of_L1_tests hμ mg (mc _ mH) bg (bc _) ?_
    intro f hf
    rw [test _ mH, ← rep, (hL f hf).1]
    refine ciSup_le fun t => setIntegral_mono_set (L1.integrable_coeFn f).integrableOn
      (ae_restrict_of_ae hf) ?_
    -- Only the finitely many exceptional sets indexed by t need to be combined.
    have hall : ∀ᵐ x ∂μ, ∀ i ∈ (↑t : Set ι), x ∈ A i → x ∈ H :=
      (ae_ball_iff t.countable_toSet).mpr fun i _ => ae_le_set.mpr (hH i)
    filter_upwards [hall] with x hx
    intro h
    obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp h
    exact hx i hi hi'
  have nn : ∀ᵐ x ∂μ, (0 : ℝ) ≤ g x := by
    refine SemifiniteOrder.ae_le_of_L1_tests hμ (u := fun _ => 0) measurable_const mg
      ⟨0, fun _ => le_of_eq norm_zero⟩ bg ?_
    intro f hf
    rw [← rep]
    simpa using (hL f hf).2.1
  refine ⟨L, g, fun f hf => (hL f hf).1, mg, bg, rep, ?_, lower, upper,
    measurableSet_lt measurable_const mg, ?_, ?_⟩
  · have top := upper Set.univ MeasurableSet.univ (fun i => by
      simp [essentialLEValue])
    filter_upwards [nn, top] with x hx hy
    exact ⟨hx, by simpa [χ] using hy⟩
  · rintro _ ⟨i, rfl⟩
    apply ae_le_set.mp
    filter_upwards [lower i] with x hx
    intro hi
    change 1 / 2 < g x
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1)
      (by simpa [χ, hi] using hx)
  · intro H mH hH
    apply ae_le_set.mp
    filter_upwards [upper H mH (fun i => hH _ (Set.mem_range_self i))] with x hx
    intro hi
    change 1 / 2 < g x at hi
    by_contra hn
    have hz : g x ≤ 0 := by simpa [χ, hn] using hx
    exact (not_lt_of_ge hz) (lt_trans (by norm_num) hi)

theorem localizable_of_surjective :
    Specs.JointAnalysis.AN03.RealConverse.localizable_of_surjective.{u} := by
  intro X _ μ hμ onto
  refine ⟨hμ, fun A hA => ?_⟩
  obtain ⟨_, g, _, _, _, _, _, _, _, hG⟩ :=
    union_density hμ onto (fun i : A => i.val) (fun i => hA _ i.property)
  rw [Subtype.range_coe] at hG
  exact ⟨_, hG⟩

end JointAnalysis.AN03.RealConverse
