import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcInjection
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.EntropyEquality
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators

namespace ShiftLimits

set_option maxHeartbeats 1200000

noncomputable section

open private letterEntropy_map_id from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.EntropyEquality
open private measurableSet_translatedArc from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity

private theorem entropy_map {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : Measure X) {f : X → Y} {g : Y → A} (hf : Measurable f) (hg : Measurable g) :
    EntropySpec.letterEntropyBits (μ.map f) g = EntropySpec.letterEntropyBits μ (g ∘ f) := by
  calc
    _ = EntropySpec.letterEntropyBits ((μ.map f).map g) id := letterEntropy_map_id _ hg
    _ = EntropySpec.letterEntropyBits (μ.map (g ∘ f)) id := by rw [Measure.map_map hg hf]
    _ = _ := (letterEntropy_map_id _ (hg.comp hf)).symm

private theorem arcbits_measurable {α : ℝ} (hα : IsArcLength α) {m : ℕ}
    (u : Fin m → Circle) : Measurable (ArcSpec.arcWordBits α u) :=
  (measurable_arc_word_bits α hα m).comp (measurable_const.prodMk measurable_id)

private instance wordHaar_probability (m : ℕ) : IsProbabilityMeasure (ArcSpec.arcWordHaar m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin m => (circleHaar : Measure Circle)))

private theorem wordIntegrand_bounds {α : ℝ} (hα : IsArcLength α) {m : ℕ}
    (μ : ProbabilityMeasure (Fin m → Circle)) (u : Fin m → Circle) :
    0 ≤ EntropySpec.letterEntropyBits (μ : Measure _) (ArcSpec.arcWordBits α u) ∧
      EntropySpec.letterEntropyBits (μ : Measure _) (ArcSpec.arcWordBits α u) ≤ (m : ℝ) := by
  have h := letterEntropyRangeBound (μ : Measure _) (arcbits_measurable hα u)
  refine ⟨h.1, h.2.trans ?_⟩
  have hc : (Set.range (ArcSpec.arcWordBits α u)).ncard ≤ 2 ^ m := by
    simpa using Set.ncard_le_card (s := Set.range (ArcSpec.arcWordBits α u))
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  by_cases hz : (Set.range (ArcSpec.arcWordBits α u)).ncard = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]
    positivity
  calc
    _ ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
      (by exact_mod_cast hc)
    _ = _ := by rw [Real.log_pow]

private theorem wordIntegrand_integrable {α : ℝ} (hα : IsArcLength α) {m : ℕ}
    (μ : ProbabilityMeasure (Fin m → Circle)) :
    Integrable (fun u => EntropySpec.letterEntropyBits (μ : Measure _) (ArcSpec.arcWordBits α u)) (ArcSpec.arcWordHaar m) := by
  have hfull : Measurable (fun p : (Fin m → Circle) × ProbabilityMeasure (Fin m → Circle) =>
      EntropySpec.letterEntropyBits (p.2 : Measure _) (ArcSpec.arcWordBits α p.1)) :=
    measurable_arc_word_entropy_integrand α hα m
  have hp : Measurable (fun u : Fin m → Circle => (u, μ)) :=
    measurable_id.prodMk measurable_const
  have hm := hfull.comp hp
  refine Integrable.of_bound hm.aestronglyMeasurable (m : ℝ) (.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (wordIntegrand_bounds hα μ u).1]
  exact (wordIntegrand_bounds hα μ u).2

private theorem wordEntropy_bounds {α : ℝ} (hα : IsArcLength α) {m : ℕ}
    (μ : ProbabilityMeasure (Fin m → Circle)) :
    0 ≤ ArcSpec.arcWordEntropy α μ ∧ ArcSpec.arcWordEntropy α μ ≤ (m : ℝ) := by
  constructor
  · exact integral_nonneg fun u => (wordIntegrand_bounds hα μ u).1
  · simpa [ArcSpec.arcWordEntropy] using integral_mono (wordIntegrand_integrable hα μ) (integrable_const (m : ℝ))
      (fun u => (wordIntegrand_bounds hα μ u).2)

private theorem arc_projection_measurable {m n : ℕ} (e : Fin m → Fin n) :
    Measurable (fun x : Fin n → Circle => fun i => x (e i)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)

private theorem haar_projection {m n : ℕ} {e : Fin m → Fin n} (he : Function.Injective e) :
    MeasurePreserving (fun x : Fin n → Circle => fun i => x (e i)) (ArcSpec.arcWordHaar n) (ArcSpec.arcWordHaar m) := by
  refine ⟨arc_projection_measurable e, ?_⟩
  have hi : iIndepFun (fun (i : Fin n) (x : Fin n → Circle) => id (x i)) (ArcSpec.arcWordHaar n) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  rw [(hi.precomp he).map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)]
  apply congrArg Measure.pi
  funext i
  exact (measurePreserving_eval (fun _ : Fin n => (circleHaar : Measure Circle)) (e i)).map_eq

theorem arcWordEntropy_subadditive : ArcRateSpec.arcWordEntropySubadditiveStatement := by
  intro α hα m n μ
  let l (x : Fin (m + n) → Circle) (i : Fin m) := x (Fin.castAdd n i)
  let r (x : Fin (m + n) → Circle) (i : Fin n) := x (Fin.natAdd m i)
  let L := (μ.map l : ProbabilityMeasure (Fin m → Circle))
  let R := (μ.map r : ProbabilityMeasure (Fin n → Circle))
  have hl := arc_projection_measurable (Fin.castAdd n : Fin m → _)
  have hr := arc_projection_measurable (Fin.natAdd m : Fin n → _)
  have hpl : MeasurePreserving l (ArcSpec.arcWordHaar (m + n)) (ArcSpec.arcWordHaar m) :=
    haar_projection (by intro i j hij; apply Fin.ext; exact congrArg (Fin.val : Fin (m+n) → ℕ) hij)
  have hpr : MeasurePreserving r (ArcSpec.arcWordHaar (m + n)) (ArcSpec.arcWordHaar n) :=
    haar_projection (by intro i j hij; apply Fin.ext; have h := congrArg (Fin.val : Fin (m+n) → ℕ) hij; simpa using h)
  let f (u : Fin (m + n) → Circle) := EntropySpec.letterEntropyBits (μ : Measure _) (ArcSpec.arcWordBits α u)
  let g (u : Fin m → Circle) := EntropySpec.letterEntropyBits (L : Measure _) (ArcSpec.arcWordBits α u)
  let h (u : Fin n → Circle) := EntropySpec.letterEntropyBits (R : Measure _) (ArcSpec.arcWordBits α u)
  have key (u : Fin (m + n) → Circle) : f u ≤ g (l u) + h (r u) := by
    let A := ArcSpec.arcWordBits α (l u) ∘ l
    let B := ArcSpec.arcWordBits α (r u) ∘ r
    let split (b : Fin (m + n) → Bool) := (fun i : Fin m => b (Fin.castAdd n i),
      fun i : Fin n => b (Fin.natAdd m i))
    have hs : Function.Injective split := by
      intro x y hxy
      funext i
      refine Fin.addCases (fun j => congrFun (congrArg Prod.fst hxy) j)
        (fun j => congrFun (congrArg Prod.snd hxy) j) i
    have hf := arcbits_measurable hα u
    have hA : Measurable A := (arcbits_measurable hα (l u)).comp hl
    have hB : Measurable B := (arcbits_measurable hα (r u)).comp hr
    have he : EntropySpec.letterEntropyBits (μ : Measure _) (fun x => (A x, B x)) = f u := by
      have t := conditionalEntropyLossless (μ : Measure _) bot_le hf hs.injOn
      change EntropySpec.conditionalEntropyBits (μ : Measure _) ⊥ (fun x => (A x, B x)) = _ at t
      rwa [conditionalEntropyBot _ (hA.prodMk hB), conditionalEntropyBot _ hf] at t
    have ht := conditionalEntropySubadditive (μ : Measure _) bot_le hA hB
    rw [conditionalEntropyBot _ (hA.prodMk hB), conditionalEntropyBot _ hA,
      conditionalEntropyBot _ hB, he] at ht
    rwa [show g (l u) = EntropySpec.letterEntropyBits (μ : Measure _) A from
      entropy_map _ hl (arcbits_measurable hα _),
      show h (r u) = EntropySpec.letterEntropyBits (μ : Measure _) B from
      entropy_map _ hr (arcbits_measurable hα _)]
  have hg : Integrable g (ArcSpec.arcWordHaar m) := wordIntegrand_integrable hα L
  have hh : Integrable h (ArcSpec.arcWordHaar n) := wordIntegrand_integrable hα R
  have hg' := (hpl.integrable_comp hg.aestronglyMeasurable).2 hg
  have hh' := (hpr.integrable_comp hh.aestronglyMeasurable).2 hh
  change (∫ u, f u ∂ArcSpec.arcWordHaar (m+n)) ≤
    (∫ u, g u ∂ArcSpec.arcWordHaar m) + (∫ u, h u ∂ArcSpec.arcWordHaar n)
  have ipl : (∫ u, g (l u) ∂ArcSpec.arcWordHaar (m+n)) = ∫ u, g u ∂ArcSpec.arcWordHaar m := by
    rw [← hpl.map_eq] at hg ⊢
    exact (integral_map hpl.measurable.aemeasurable hg.aestronglyMeasurable).symm
  have ipr : (∫ u, h (r u) ∂ArcSpec.arcWordHaar (m+n)) = ∫ u, h u ∂ArcSpec.arcWordHaar n := by
    rw [← hpr.map_eq] at hh ⊢
    exact (integral_map hpr.measurable.aemeasurable hh.aestronglyMeasurable).symm
  rw [← ipl, ← ipr]
  exact (integral_mono (wordIntegrand_integrable hα μ) (hg'.add hh') key).trans_eq (integral_add hg' hh')

private theorem map_word_comp {X : Type*} [MeasurableSpace X] (μ : ProcessLaw Circle)
    {m : ℕ} {f : (Fin m → Circle) → X} (hf : Measurable f) :
    (ProcessSpec.wordLaw m μ).map f = μ.map (f ∘ word m) := by
  apply Subtype.ext
  exact Measure.map_map hf (measurable_word m)

private theorem shift_iterate_apply (n : ℕ) (x : Path Circle) (i : ℤ) :
    (shift^[n]) x i = x (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[n]) x (i + 1) = _
    rw [ih]
    congr 1
    push_cast
    omega

theorem arcBlockEntropy_subadditive : ArcRateSpec.arcBlockEntropySubadditiveStatement := by
  intro α hα μ hμ m n
  have hp := (stationary_iff_measurePreserving μ).mp hμ
  have h := arcWordEntropy_subadditive α hα m n (ProcessSpec.wordLaw (m + n) μ)
  have hl : (ProcessSpec.wordLaw (m+n) μ).map (fun x (i : Fin m) => x (Fin.castAdd n i)) = ProcessSpec.wordLaw m μ :=
    map_word_comp μ (arc_projection_measurable _)
  have hr : (ProcessSpec.wordLaw (m+n) μ).map (fun x (i : Fin n) => x (Fin.natAdd m i)) = ProcessSpec.wordLaw n μ := by
    rw [map_word_comp μ (arc_projection_measurable _)]
    apply Subtype.ext
    change (μ : Measure (Path Circle)).map _ = (μ : Measure (Path Circle)).map (word n)
    have he : (fun (x : Fin (m + n) → Circle) (i : Fin n) => x (Fin.natAdd m i)) ∘ word (m+n) =
        word n ∘ (shift^[m]) := by
      funext x i
      change x ((m + (i : ℕ) : ℕ) : ℤ) = (shift^[m]) x (i : ℕ)
      rw [shift_iterate_apply]
      push_cast
      rw [add_comm]
    rw [he, ← Measure.map_map (measurable_word n) (hp.iterate m).measurable, (hp.iterate m).map_eq]
  rwa [hl, hr] at h

private theorem block_one {α : ℝ} (hα : IsArcLength α) (μ : ProcessLaw Circle) :
    ArcSpec.arcBlockEntropy α μ 1 = ArcSpec.arcEntropy α (ProcessSpec.marginal 0 μ) := by
  rw [ArcSpec.arcBlockEntropy, arc_word_entropy_one α hα, map_word_comp μ (measurable_pi_apply 0)]
  rfl

private theorem rate_bdd {α : ℝ} (hα : IsArcLength α) (μ : ProcessLaw Circle) :
    BddBelow (range (fun m : ℕ => ArcSpec.arcBlockEntropy α μ m / (m : ℝ))) :=
  ⟨0, by
    rintro _ ⟨m, rfl⟩
    exact div_nonneg (wordEntropy_bounds hα (ProcessSpec.wordLaw m μ)).1 (Nat.cast_nonneg m)⟩

private theorem rate_le_block_ratio {α : ℝ} (hα : IsArcLength α) (μ : ProcessLaw Circle)
    (m : ℕ+) : ArcSpec.arcEntropyRate α μ ≤ ArcSpec.arcBlockEntropy α μ m / (m : ℕ) := by
  exact ciInf_le ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact div_nonneg (wordEntropy_bounds hα (ProcessSpec.wordLaw k μ)).1 (Nat.cast_nonneg _)⟩ m

theorem arcBlockEntropy_limit : ArcRateSpec.arcBlockEntropyLimitStatement := by
  intro α hα μ hμ
  have hs : Subadditive (ArcSpec.arcBlockEntropy α μ) := arcBlockEntropy_subadditive α hα μ hμ
  have he : ArcSpec.arcEntropyRate α μ = hs.lim := by
    unfold ArcSpec.arcEntropyRate Subadditive.lim
    rw [iInf]
    apply congrArg sInf
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, m.property, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, hm⟩, rfl⟩
  rw [he]
  exact hs.tendsto_lim (rate_bdd hα μ)

theorem arcEntropyRate_bounds : ArcRateSpec.arcEntropyRateBoundsStatement := by
  intro α hα μ _
  refine ⟨le_ciInf (fun m => div_nonneg (wordEntropy_bounds hα (ProcessSpec.wordLaw m μ)).1
    (Nat.cast_nonneg _)), ?_, ?_⟩
  · simpa [block_one hα μ] using rate_le_block_ratio hα μ 1
  · rw [← block_one hα μ]
    simpa [ArcSpec.arcBlockEntropy] using (wordEntropy_bounds hα (ProcessSpec.wordLaw 1 μ)).2

open private letterEntropyBits_sum from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity

private def siteBit (α : ℝ) (u z : Circle) : Bool := by
  classical
  exact decide (z ∈ translatedArc α u)

private theorem siteBit_measurable {α : ℝ} (hα : IsArcLength α) (u : Circle) :
    Measurable (siteBit α u) := by
  classical
  apply measurable_to_countable'
  intro b
  cases b
  · have he : siteBit α u ⁻¹' {false} = (translatedArc α u)ᶜ := by ext z; simp [siteBit]
    rw [he]
    exact (measurableSet_translatedArc hα u).compl
  · have he : siteBit α u ⁻¹' {true} = translatedArc α u := by ext z; simp [siteBit]
    rw [he]
    exact measurableSet_translatedArc hα u

private theorem siteBit_entropy {α : ℝ} (hα : IsArcLength α)
    (ν : ProbabilityMeasure Circle) (u : Circle) :
    EntropySpec.letterEntropyBits (ν : Measure Circle) (siteBit α u) = EntropySpec.binaryEntropy (ArcSpec.arcProbability α ν u) := by
  classical
  have ht : siteBit α u ⁻¹' {true} = translatedArc α u := by ext z; simp [siteBit]
  have hf : siteBit α u ⁻¹' {false} = (translatedArc α u)ᶜ := by ext z; simp [siteBit]
  rw [letterEntropyBits_sum ν, Fintype.sum_bool, ht, hf,
    measureReal_compl (measurableSet_translatedArc hα u), probReal_univ]
  rfl

private def wordCoordinate {m : ℕ} (μ : ProbabilityMeasure (Fin m → Circle)) (i : Fin m) :
    ProbabilityMeasure Circle := μ.map (fun x => x i)

private def wordProduct {m : ℕ} (ν : Fin m → ProbabilityMeasure Circle) :
    ProbabilityMeasure (Fin m → Circle) :=
  ⟨Measure.pi fun i => (ν i : Measure Circle), inferInstance⟩

private theorem wordCoordinate_product {m : ℕ} (ν : Fin m → ProbabilityMeasure Circle) (i : Fin m) :
    wordCoordinate (wordProduct ν) i = ν i :=
  Subtype.ext ((measurePreserving_eval (fun j => (ν j : Measure Circle)) i).map_eq)

private def entropySum {m : ℕ} (α : ℝ) (μ : ProbabilityMeasure (Fin m → Circle))
    (u : Fin m → Circle) : ℝ :=
  ∑ i, EntropySpec.binaryEntropy (ArcSpec.arcProbability α (wordCoordinate μ i) (u i))

private theorem entropySum_eq {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (μ : ProbabilityMeasure (Fin m → Circle)) (u : Fin m → Circle) :
    entropySum α μ u = ∑ i, EntropySpec.letterEntropyBits (μ : Measure (Fin m → Circle)) (fun x => siteBit α (u i) (x i)) := by
  unfold entropySum
  apply Finset.sum_congr rfl
  intro i _
  rw [← siteBit_entropy hα, wordCoordinate]
  exact entropy_map _ (measurable_pi_apply i) (siteBit_measurable hα _)

private theorem singleIntegrand_measurable {α : ℝ} (hα : IsArcLength α)
    (ν : ProbabilityMeasure Circle) :
    Measurable (fun u => EntropySpec.binaryEntropy (ArcSpec.arcProbability α ν u)) := by
  have hf : Measurable (fun p : Circle × ProbabilityMeasure Circle =>
      EntropySpec.binaryEntropy (ArcSpec.arcProbability α p.2 p.1)) :=
    measurable_arc_entropy_integrand α hα
  have hp : Measurable (fun u : Circle => (u, ν)) := measurable_id.prodMk measurable_const
  exact hf.comp hp

private theorem singleIntegrand_integrable {α : ℝ} (hα : IsArcLength α)
    (ν : ProbabilityMeasure Circle) :
    Integrable (fun u => EntropySpec.binaryEntropy (ArcSpec.arcProbability α ν u))
      (circleHaar : Measure Circle) := by
  refine Integrable.of_bound (singleIntegrand_measurable hα ν).aestronglyMeasurable 1
    (.of_forall fun u => ?_)
  rw [EntropySpec.binaryEntropy, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hp : ArcSpec.arcProbability α ν u ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg (div_nonneg (Real.binEntropy_nonneg hp.1 hp.2) hl.le)]
  exact (div_le_one hl).2 Real.binEntropy_le_log_two

private theorem projectedIntegrand_integrable {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (ν : ProbabilityMeasure Circle) (i : Fin m) :
    Integrable (fun u : Fin m → Circle => EntropySpec.binaryEntropy (ArcSpec.arcProbability α ν (u i)))
      (ArcSpec.arcWordHaar m) :=
  ((measurePreserving_eval (fun _ : Fin m => (circleHaar : Measure Circle)) i).integrable_comp
    (singleIntegrand_integrable hα ν).aestronglyMeasurable).2 (singleIntegrand_integrable hα ν)

private theorem entropySum_integrable {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (μ : ProbabilityMeasure (Fin m → Circle)) :
    Integrable (entropySum α μ) (ArcSpec.arcWordHaar m) :=
  integrable_finsetSum _ (fun i _ => projectedIntegrand_integrable hα (wordCoordinate μ i) i)

private theorem integral_entropySum {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (μ : ProbabilityMeasure (Fin m → Circle)) :
    ∫ u, entropySum α μ u ∂ArcSpec.arcWordHaar m = ∑ i, ArcSpec.arcEntropy α (wordCoordinate μ i) := by
  unfold entropySum
  rw [integral_finsetSum _ (fun i _ => projectedIntegrand_integrable hα (wordCoordinate μ i) i)]
  apply Finset.sum_congr rfl
  intro i _
  have hp := measurePreserving_eval (fun _ : Fin m => (circleHaar : Measure Circle)) i
  have hm := (singleIntegrand_measurable hα (wordCoordinate μ i)).aestronglyMeasurable
    (μ := (ArcSpec.arcWordHaar m).map (Function.eval i))
  exact (integral_map hp.measurable.aemeasurable hm).symm.trans
    (congrArg (fun M => ∫ u, EntropySpec.binaryEntropy (ArcSpec.arcProbability α (wordCoordinate μ i) u) ∂M) hp.map_eq)

private theorem wordEntropy_le_sum_pointwise {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (μ : ProbabilityMeasure (Fin m → Circle)) (u : Fin m → Circle) :
    EntropySpec.letterEntropyBits (μ : Measure _) (ArcSpec.arcWordBits α u) ≤ entropySum α μ u := by
  let A (i : Fin m) (x : Fin m → Circle) := siteBit α (u i) (x i)
  have ha (i : Fin m) : Measurable (A i) := (siteBit_measurable hα _).comp (measurable_pi_apply i)
  have h := conditionalEntropyBlockSubadditive (μ : Measure _) (A := A) bot_le ha
  rw [conditionalEntropyBot _ (measurable_pi_iff.mpr ha)] at h
  simp_rw [conditionalEntropyBot _ (ha _)] at h
  rw [entropySum_eq hα]
  exact h

private theorem wordEntropy_le_sum {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (μ : ProbabilityMeasure (Fin m → Circle)) :
    ArcSpec.arcWordEntropy α μ ≤ ∑ i, ArcSpec.arcEntropy α (wordCoordinate μ i) := by
  rw [← integral_entropySum hα]
  exact integral_mono (wordIntegrand_integrable hα μ) (entropySum_integrable hα μ)
    (wordEntropy_le_sum_pointwise hα μ)

private theorem product_bits_indep {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (ν : Fin m → ProbabilityMeasure Circle) (u : Fin m → Circle) :
    iIndepFun (fun i x => siteBit α (u i) (x i)) (wordProduct ν : Measure (Fin m → Circle)) :=
  iIndepFun_pi (fun _ => (siteBit_measurable hα _).aemeasurable)

private theorem wordEntropy_product {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (ν : Fin m → ProbabilityMeasure Circle) :
    ArcSpec.arcWordEntropy α (wordProduct ν) = ∑ i, ArcSpec.arcEntropy α (ν i) := by
  have he : (∑ i, ArcSpec.arcEntropy α (wordCoordinate (wordProduct ν) i)) =
      ∑ i, ArcSpec.arcEntropy α (ν i) := by simp_rw [wordCoordinate_product]
  rw [← he, ← integral_entropySum hα]
  apply integral_congr_ae
  exact .of_forall fun u => by
    rw [entropySum_eq hα]
    exact (letterEntropyWordEqIff (wordProduct ν : Measure (Fin m → Circle))
      (fun i => (siteBit_measurable hα (u i)).comp (measurable_pi_apply i))).2
      (product_bits_indep hα ν u)

private theorem allHit_eq_prod {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (μ : ProbabilityMeasure (Fin m → Circle)) (u : Fin m → Circle)
    (h : iIndepFun (fun i x => siteBit α (u i) (x i)) (μ : Measure (Fin m → Circle))) :
    ArcInjectionSpec.arcWordHitProbability α μ u = ∏ i, ArcSpec.arcProbability α (wordCoordinate μ i) (u i) := by
  classical
  have hh := h.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ => {true}) (fun _ _ => measurableSet_singleton _)
  have hs : (⋂ i ∈ (Finset.univ : Finset (Fin m)),
      (fun x : Fin m → Circle => siteBit α (u i) (x i)) ⁻¹' {true}) =
      {x | ∀ i, x i ∈ translatedArc α (u i)} := by ext x; simp [siteBit]
  unfold ArcInjectionSpec.arcWordHitProbability
  rw [measureReal_def, ← hs, hh, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  unfold ArcSpec.arcProbability wordCoordinate
  have hm := μ.map_apply' (f := fun x => x i) (measurable_pi_apply i).aemeasurable
    (measurableSet_translatedArc hα (u i))
  rw [measureReal_def, hm]
  congr 2
  ext x
  simp [siteBit]

private theorem wordEntropy_eq_sum_imp_product {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (μ : ProbabilityMeasure (Fin m → Circle))
    (h : ArcSpec.arcWordEntropy α μ = ∑ i, ArcSpec.arcEntropy α (wordCoordinate μ i)) :
    μ = wordProduct (wordCoordinate μ) := by
  let f (u : Fin m → Circle) := EntropySpec.letterEntropyBits (μ : Measure _) (ArcSpec.arcWordBits α u)
  have hz : ∫ u, entropySum α μ u - f u ∂ArcSpec.arcWordHaar m = 0 := by
    rw [integral_sub (entropySum_integrable hα μ) (wordIntegrand_integrable hα μ),
      integral_entropySum hα]
    exact sub_eq_zero.mpr h.symm
  have hn (u : Fin m → Circle) : 0 ≤ entropySum α μ u - f u :=
    sub_nonneg.mpr (wordEntropy_le_sum_pointwise hα μ u)
  have hint : Integrable (fun u => entropySum α μ u - f u) (ArcSpec.arcWordHaar m) :=
    (entropySum_integrable hα μ).sub (wordIntegrand_integrable hα μ)
  have he : ∀ᵐ u ∂ArcSpec.arcWordHaar m, entropySum α μ u - f u = 0 :=
    (integral_eq_zero_iff_of_nonneg hn hint).mp hz
  apply arcWordHit_injective α hα
  change ArcInjectionSpec.arcWordHitProbability α μ =ᵐ[ArcSpec.arcWordHaar m]
    ArcInjectionSpec.arcWordHitProbability α (wordProduct (wordCoordinate μ))
  filter_upwards [he] with u hu
  have hf : f u = entropySum α μ u := (sub_eq_zero.mp hu).symm
  rw [entropySum_eq hα] at hf
  let A (i : Fin m) (x : Fin m → Circle) := siteBit α (u i) (x i)
  have hA (i : Fin m) : Measurable (A i) :=
    (siteBit_measurable hα (u i)).comp (measurable_pi_apply i)
  have hi : iIndepFun A (μ : Measure (Fin m → Circle)) :=
    (letterEntropyWordEqIff (μ : Measure (Fin m → Circle)) hA).1 hf
  rw [allHit_eq_prod hα μ u hi,
    allHit_eq_prod hα _ u (product_bits_indep hα (wordCoordinate μ) u)]
  simp_rw [wordCoordinate_product]

private theorem iid_wordLaw (ν : ProbabilityMeasure Circle) (m : ℕ) :
    ProcessSpec.wordLaw m (iid ν) = wordProduct (fun _ => ν) := by
  have hi : iIndepFun (fun (i : ℤ) (x : Path Circle) => id (x i)) (iid ν : Measure _) :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have he : Function.Injective (fun i : Fin m => ((i : ℕ) : ℤ)) :=
    fun _ _ h => Fin.ext (Int.ofNat.inj h)
  apply Subtype.ext
  change (iid ν : Measure (Path Circle)).map (word m) = _
  have hcoord (i : Fin m) :
      AEMeasurable (fun x : Path Circle => x ((i : ℕ) : ℤ)) (iid ν : Measure (Path Circle)) :=
    (measurable_pi_apply ((i : ℕ) : ℤ)).aemeasurable
  exact (hi.precomp he).map_fun_eq_pi_map hcoord |>.trans (by
    apply congrArg Measure.pi
    funext i
    exact Measure.infinitePi_map_eval (fun _ : ℤ => (ν : Measure Circle)) _)

private theorem marginal_shift_nat (μ : ProcessLaw Circle) (hμ : Stationary μ) (n : ℕ) :
    ProcessSpec.marginal (n : ℤ) μ = ProcessSpec.marginal 0 μ := by
  have hp := (stationary_iff_measurePreserving μ).mp hμ
  apply Subtype.ext
  change (μ : Measure _).map (fun x : Path Circle => x (n : ℤ)) =
    (μ : Measure _).map (fun x : Path Circle => x 0)
  have he : (fun x : Path Circle => x (n : ℤ)) = (fun x : Path Circle => x 0) ∘ (shift^[n]) := by
    funext x
    simp [shift_iterate_apply]
  rw [he, ← Measure.map_map (measurable_pi_apply 0) (hp.iterate n).measurable, (hp.iterate n).map_eq]

private theorem wordCoordinate_stationary (μ : ProcessLaw Circle) (hμ : Stationary μ)
    {m : ℕ} (i : Fin m) : wordCoordinate (ProcessSpec.wordLaw m μ) i = ProcessSpec.marginal 0 μ := by
  rw [wordCoordinate, map_word_comp μ (measurable_pi_apply i)]
  exact marginal_shift_nat μ hμ i

theorem arcEntropyRate_iid : ArcRateSpec.arcEntropyRateIidStatement := by
  intro α hα ν
  unfold ArcSpec.arcEntropyRate
  have h (m : ℕ+) : ArcSpec.arcBlockEntropy α (iid ν) m / (m : ℕ) = ArcSpec.arcEntropy α ν := by
    unfold ArcSpec.arcBlockEntropy
    rw [iid_wordLaw, wordEntropy_product hα]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (by exact_mod_cast m.ne_zero)]
  simp_rw [h, ciInf_const]

private theorem law_eq_iid_of_words (μ : ProcessLaw Circle) (ν : ProbabilityMeasure Circle)
    (hμ : Stationary μ)
    (hw : ∀ m, ProcessSpec.wordLaw m μ = wordProduct (fun _ => ν)) :
    μ = iid ν := by
  classical
  apply Subtype.ext
  change (μ : Measure (Path Circle)) = Measure.infinitePi (fun _ : ℤ => (ν : Measure Circle))
  apply Measure.eq_infinitePi
  intro s t ht
  obtain ⟨a, ha⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  let k := (-a).toNat
  let m := (b + k + 1).toNat
  let e (i : s) : Fin m :=
    ⟨((i : ℤ) + k).toNat, by
      have h1 := ha i.property
      have h2 := hb i.property
      dsimp [k, m]
      omega⟩
  have he (i : s) : ((e i : ℕ) : ℤ) = (i : ℤ) + k := by
    have h1 := ha i.property
    dsimp [e, k]
    omega
  have hei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    have hv := congrArg (fun z : Fin m => ((z : ℕ) : ℤ)) hij
    rw [he, he] at hv
    omega
  let p (x : Fin m → Circle) (i : s) := x (e i)
  let W : Set (Path Circle) := (↑s : Set ℤ).pi t
  let U : Set (s → Circle) := Set.univ.pi (fun i => t i)
  have hW : MeasurableSet W := MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  have hU : MeasurableSet U := MeasurableSet.univ_pi (fun i => ht i)
  have hmp : Measurable p := measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have hpre : (shift^[k]) ⁻¹' W = (p ∘ word m) ⁻¹' U := by
    ext x
    simp only [W, U, mem_preimage, Set.mem_pi, Function.comp_apply, mem_univ, true_implies, p]
    change (∀ i ∈ (↑s : Set ℤ), (shift^[k]) x i ∈ t i) ↔ (∀ i : s, word m x (e i) ∈ t i)
    simp only [shift_iterate_apply, ProcessSpec.word, he]
    exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩
  have hp := ((stationary_iff_measurePreserving μ).mp hμ).iterate k
  have hmap : (wordProduct (fun _ : Fin m => ν) : Measure (Fin m → Circle)).map p =
      Measure.pi (fun _ : s => (ν : Measure Circle)) := by
    have hi : iIndepFun (fun (i : Fin m) (x : Fin m → Circle) => id (x i))
        (wordProduct (fun _ : Fin m => ν) : Measure (Fin m → Circle)) :=
      iIndepFun_pi (μ := fun _ : Fin m => (ν : Measure Circle))
        (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    have hcoord (i : s) : AEMeasurable (fun x : Fin m → Circle => x (e i))
        (wordProduct (fun _ : Fin m => ν) : Measure (Fin m → Circle)) :=
      (measurable_pi_apply (e i)).aemeasurable
    have h' := (hi.precomp hei).map_fun_eq_pi_map hcoord
    change Measure.map p (wordProduct (fun _ : Fin m => ν) : Measure (Fin m → Circle)) = _ at h'
    rw [h']
    apply congrArg Measure.pi
    funext i
    exact (measurePreserving_eval (fun _ : Fin m => (ν : Measure Circle)) (e i)).map_eq
  change (μ : Measure (Path Circle)) W = _
  calc
    _ = (μ : Measure (Path Circle)) ((shift^[k]) ⁻¹' W) := by
      rw [← Measure.map_apply hp.measurable hW, hp.map_eq]
    _ = ((μ : Measure (Path Circle)).map (word m)).map p U := by
      rw [hpre, Measure.map_map hmp (measurable_word m), Measure.map_apply
        (hmp.comp (measurable_word m)) hU]
    _ = ∏ i : s, (ν : Measure Circle) (t i) := by
      rw [← show (ProcessSpec.wordLaw m μ : Measure (Fin m → Circle)) =
          (μ : Measure (Path Circle)).map (word m) from rfl, hw m, hmap,
        Measure.pi_pi]
    _ = _ := by
      simpa only [Finset.univ_eq_attach] using
        (Finset.prod_attach s (fun i => (ν : Measure Circle) (t i)))

theorem arcEntropyRate_eq_iff : ArcRateSpec.arcEntropyRateEqIffStatement := by
  intro α hα μ hμ
  constructor
  · intro h
    let ν := ProcessSpec.marginal 0 μ
    apply law_eq_iid_of_words μ ν hμ
    intro m
    have hu : ArcSpec.arcBlockEntropy α μ m ≤ (m : ℝ) * ArcSpec.arcEntropy α ν := by
      have ht := wordEntropy_le_sum hα (ProcessSpec.wordLaw m μ)
      simp_rw [wordCoordinate_stationary μ hμ] at ht
      simpa [Finset.sum_const, nsmul_eq_mul, ArcSpec.arcBlockEntropy, ν] using ht
    have hl : (m : ℝ) * ArcSpec.arcEntropy α ν ≤ ArcSpec.arcBlockEntropy α μ m := by
      by_cases hm : m = 0
      · simpa [hm, ArcSpec.arcBlockEntropy] using (wordEntropy_bounds hα (ProcessSpec.wordLaw m μ)).1
      · have ht := rate_le_block_ratio hα μ (⟨m, Nat.pos_of_ne_zero hm⟩ : ℕ+)
        rw [h] at ht
        have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
        exact (mul_comm _ _).le.trans ((le_div_iff₀ hm').mp ht)
    apply (wordEntropy_eq_sum_imp_product hα (ProcessSpec.wordLaw m μ) ?_).trans
    · congr 1
      funext i
      exact wordCoordinate_stationary μ hμ i
    · simp_rw [wordCoordinate_stationary μ hμ]
      simpa [Finset.sum_const, nsmul_eq_mul, ArcSpec.arcBlockEntropy, ν] using le_antisymm hu hl
  · intro h
    exact (congrArg (ArcSpec.arcEntropyRate α) h).trans (arcEntropyRate_iid α hα _)

end

end ShiftLimits
