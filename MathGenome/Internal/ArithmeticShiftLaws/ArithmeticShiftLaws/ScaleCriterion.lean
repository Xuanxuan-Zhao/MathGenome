import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleCriterion
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ClippedScale
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleGauge
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Instances.ENNReal.Lemmas

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.OneSiteData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEstimate
namespace ArithmeticShiftLaws.ScaleCriterion

open Filter MeasureTheory
open CoreSpec PhaseClassSpec ScaleCriterionSpec ScaleEstimateSpec StableSpanSpec
open scoped ComplexOrder ENNReal Topology

universe u

open private finite_family_tight from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoverDilates

private theorem tight_pi_iff {r : ℕ} (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (X : ℕ → ℕ → Fin r → ℂ) :
    IsTight N hN X ↔ ∀ i, IsTight N hN (fun j n => X j n i) := by
  constructor
  · intro h i ε hε
    obtain ⟨K, hK⟩ := h ε hε
    exact ⟨K, fun j => (measure_mono (fun n hn =>
      lt_of_lt_of_le hn (norm_le_pi_norm (X j n) i))).trans_lt (hK j)⟩
  · intro h ε hε
    obtain ⟨K, hK⟩ := finite_family_tight hN (Finset.univ : Finset (Fin r))
      (fun i j n => X j n i) (fun i _ => h i) ε hε
    refine ⟨max K 0, fun j => (measure_mono ?_).trans_lt (hK j)⟩
    intro n hn
    change ∃ i ∈ Finset.univ, K < ‖X j n i‖
    by_contra! hgood
    have hle (i : Fin r) : ‖X j n i‖ ≤ max K 0 :=
      (hgood i (Finset.mem_univ i)).trans (le_max_left _ _)
    exact (not_lt_of_ge ((pi_norm_le_iff_of_nonneg (le_max_right K 0)).2 hle)) hn

private theorem clippedScale_le_one
    {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} {m : ℕ} (B : SupportedValueBasis V Q)
    (e : Fin m → W) (G : ℕ → W) (N : ℕ) (L : ScaleForm A) :
    clippedScale B e G N L ≤ 1 := by
  refine (clippedScale_le_iff B e G N L 1).2 ⟨zero_le_one, fun i j => ?_⟩
  unfold scaleMean ScaleDataSpec.scaleMean CoreSpec.prefixAverage
  calc
    _ ≤ (∑ _n ∈ Finset.Icc 1 N, (1 : ℝ)) / N :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun _ _ => min_le_left _ _) (Nat.cast_nonneg N)
    _ ≤ 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
      by_cases h : N = 0
      · simp [h]
      · rw [div_self (Nat.cast_ne_zero.mpr h)]

private theorem tendsto_ennreal_limsup_iff {x : ℝ → ℕ → ℝ}
    (hx₀ : ∀ a j, 0 ≤ x a j) (hx₁ : ∀ a j, x a j ≤ 1) :
    Tendsto (fun a => limsup (fun j => ENNReal.ofReal (x a j)) atTop) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun a => limsup (x a) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hbound (a : ℝ) : IsBoundedUnder (· ≤ ·) atTop (x a) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall (hx₁ a))⟩
  have heq (a : ℝ) : limsup (fun j => ENNReal.ofReal (x a j)) atTop =
      ENNReal.ofReal (limsup (x a) atTop) :=
    (ENNReal.ofReal_limsup (isCoboundedUnder_le_of_le atTop (hx₀ a)) (hbound a)).symm
  simp only [heq]
  refine ⟨fun h => ?_, fun h => by simpa using ENNReal.tendsto_ofReal h⟩
  have hreal := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h
  have hlim (a : ℝ) : 0 ≤ limsup (x a) atTop :=
    le_limsup_of_le (hbound a) fun b hb =>
      let ⟨j, hj⟩ := hb.exists
      (hx₀ a j).trans hj
  simpa only [Function.comp_def, ENNReal.toReal_zero, fun a => ENNReal.toReal_ofReal (hlim a)]
    using hreal

private theorem exists_eulerScaleData
    (hEstimate : scaleEstimateStatement.{u})
    {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} [FiniteDimensional ℂ W] {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W)
    (he : ∀ j, ∃ (D : LocalFactorDecomposition W) (l : Fin D.count), e j = D.idempotent l)
    (labels : ℕ → ℕ → W) :
    ∃ data : ℕ → EulerScaleData A B.count m,
      (∀ k, 0 < k → (data k).IsValid) ∧
      ∀ (G : ℕ → W), IsMultiplicative G →
        (∀ p a, p.Prime → 0 < a → G (p ^ a) = labels p a) →
        ∀ k, 0 < k → ∀ N ≥ (data k).start,
          ScaleGaugeSpec.scaleEstimateAccurate B e G (EulerScaleData.estimate data) N k := by
  classical
  have hex (k : ℕ) : ∃ d : EulerScaleData A B.count m, 0 < k →
      d.IsValid ∧ ∀ N ≥ d.start, ∀ L : ScaleForm A,
        ∀ (G : ℕ → W), IsMultiplicative G →
          (∀ p a, p.Prime → 0 < a → G (p ^ a) = labels p a) →
          |eulerScale N d.window d.terms (d.coefficient N L) (d.phase N L) -
            clippedScale B e G N L| ≤ ((2 : ℝ) ^ k)⁻¹ / 4 := by
    by_cases hk : 0 < k
    · obtain ⟨M, δ, w, N₀, hδ, hδ', hw, hN₀, h⟩ := hEstimate B e he labels k hk
      choose c v hcv using h
      let d : EulerScaleData A B.count m :=
        ⟨M, δ, w, N₀, fun N L => if hN : N₀ ≤ N then c N hN L else 0,
          fun N L => if hN : N₀ ≤ N then v N hN L else fun _ _ _ _ => 1⟩
      refine ⟨d, fun _ => ⟨⟨hδ, hδ', hw, hN₀, ?_⟩, ?_⟩⟩
      · intro N hN L
        simpa only [d, dite_eq_left hN] using
          ⟨(hcv N hN L).1, (hcv N hN L).2.1⟩
      · intro N hN L G hG hlabels
        simpa only [d, dite_eq_left hN] using (hcv N hN L).2.2 G hG hlabels
    · exact ⟨⟨fun _ => 0, 0, 0, 1, 0, fun _ _ _ _ _ _ => 1⟩,
        fun hk' => (hk hk').elim⟩
  choose data hdata using hex
  refine ⟨data, fun k hk => (hdata k hk).1, ?_⟩
  intro G hG hlabels k hk N hN L
  have h := (hdata k hk).2 N hN L G hG hlabels
  simpa only [EulerScaleData.estimate, ite_eq_left (And.intro hk hN), scaleTolerance,
    ScaleGaugeSpec.scaleTolerance, one_div, inv_pow] using h

theorem scaleCriterion_conditional (hEstimate : scaleEstimateStatement.{u}) :
    scaleCriterionStatement.{u} := by
  intro A _ _ _ V hV Q hQ W hW B m e hsum he labels
  obtain ⟨data, hvalid, haccurate⟩ := exists_eulerScaleData hEstimate B e he labels
  refine ⟨data, hvalid, fun G hG hreduce hlabels => ?_⟩
  let estimate := EulerScaleData.estimate data
  have hacc := haccurate G hG hlabels
  refine ⟨hacc, ?_, scaleGauge_isSeminorm B e G estimate, ?_⟩
  · intro N k
    classical
    change ScaleGaugeSpec.scaleHull B e G estimate N k =
      absConvexHull ℂ (ScaleGaugeSpec.scaleAccepted estimate N k)
    by_cases hkN : 0 < k ∧ (data k).start ≤ N
    · have h : ScaleGaugeSpec.scaleEstimateAccurate B e G estimate N k :=
        hacc k hkN.1 N hkN.2
      simp only [ScaleGaugeSpec.scaleHull, ite_eq_left h]
    · have hAll : ScaleGaugeSpec.scaleAccepted estimate N k = Set.univ := by
        ext L
        simp only [ScaleGaugeSpec.scaleAccepted, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        simp only [estimate, EulerScaleData.estimate, ite_eq_right hkN]
        unfold ScaleGaugeSpec.scaleTolerance
        positivity
      by_cases h : ScaleGaugeSpec.scaleEstimateAccurate B e G estimate N k
      · simp only [ScaleGaugeSpec.scaleHull, ite_eq_left h]
      · simp only [ScaleGaugeSpec.scaleHull, ite_eq_right h, hAll, Set.univ_union]
  · intro N hN
    have htail (k : ℕ) (hk : 0 < k) :
        ∀ᶠ j in atTop, ScaleGaugeSpec.scaleEstimateAccurate B e G estimate (N j) k :=
      (hN.2.eventually_ge_atTop (data k).start).mono (fun j hj => hacc k hk (N j) hj)
    have hscalar (L : ℕ → ScaleForm A) :
        (IsTight N hN (fun j => observe V (L j)) ↔ SmallClippedScale B e G N L) ∧
        (SmallClippedScale B e G N L ↔ BoundedScaleGauges B e G estimate N L) := by
      refine ⟨clippedScaleCriterion V hV Q hQ W hW B e hsum G hreduce N hN L, ?_⟩
      have h := tendsto_ennreal_limsup_iff
        (x := fun a j => clippedScale B e G (N j) ((a : ℂ) • L j))
        (fun a j => clippedScale_nonneg B e G (N j) ((a : ℂ) • L j))
        (fun a j => clippedScale_le_one B e G (N j) ((a : ℂ) • L j))
      exact h.symm.trans (scaleGauge_criterion B e G estimate N L htail)
    refine ⟨hscalar, fun r L => ?_⟩
    constructor
    · exact (tight_pi_iff N hN (fun j => observe V (L j))).trans
        (forall_congr' fun i => (hscalar (fun j => (LinearMap.proj i).comp (L j))).1)
    · exact forall_congr' fun i => (hscalar (fun j => (LinearMap.proj i).comp (L j))).2

theorem jointOneSite_conditional (hOneSite : OneSiteDataSpec.oneSiteDataStatement.{u}) :
    jointOneSiteStatement.{u} :=
  hOneSite

end ArithmeticShiftLaws.ScaleCriterion

universe v8_closure_c2dcec41cc6e61e5_u0
theorem _root_.«ArithmeticShiftLaws».«ScaleCriterion».«jointOneSite» : _root_.«ArithmeticShiftLaws».«ScaleCriterionSpec».«jointOneSiteStatement».{v8_closure_c2dcec41cc6e61e5_u0} :=
  @_root_.«ArithmeticShiftLaws».«ScaleCriterion».«jointOneSite_conditional».{v8_closure_c2dcec41cc6e61e5_u0} (@_root_.«ArithmeticShiftLaws».«OneSiteData».«oneSiteData».{v8_closure_c2dcec41cc6e61e5_u0})
theorem _root_.«ArithmeticShiftLaws».«ScaleCriterion».«scaleCriterion» : _root_.«ArithmeticShiftLaws».«ScaleCriterionSpec».«scaleCriterionStatement».{v8_closure_c2dcec41cc6e61e5_u0} :=
  @_root_.«ArithmeticShiftLaws».«ScaleCriterion».«scaleCriterion_conditional».{v8_closure_c2dcec41cc6e61e5_u0} (@_root_.«ArithmeticShiftLaws».«ScaleEstimate».«scaleEstimate».{v8_closure_c2dcec41cc6e61e5_u0})
