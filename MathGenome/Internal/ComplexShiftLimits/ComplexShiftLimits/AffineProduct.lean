import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineProduct
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineIndependence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineLocal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineOscillation
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits

open AffineProductSpec AffineIndependenceSpec AffineLocalSpec AffineOscillationSpec
open AffineSplitSpec
open ShiftSpec (Positive Path)
open ResidueSpec (ProfiniteInt ModelCharacter residue residueHaar characterStar)
open FourierTestsSpec (UnitDisc)
open ShiftLimits.ProcessSpec (iid shiftedRow)

noncomputable section

local instance : CompactSpace (UnitDisc : Type) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
local instance (k : ℕ) : BorelSpace (ResidualAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (TwistAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (ResidualAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (TwistAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (ℝ × Path (TwistAlphabet k)) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Background k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Sample k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (ResidualAlphabet k × Background k) := Prod.borelSpace
local instance : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1

open private integral_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
open private norm_prod_difference circle_mul_star_self from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineSplit
open private prefix_sum_eq_range from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineLocal
open private untwisted_mul untwisted_norm untwisted_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineExtraction

private def prefixAverage (N : Positive) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N.val, f n) / (N.val : ℂ)

private def prefixError (N : Positive) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N.val, f n) / (N.val : ℝ)

private theorem norm_prefix_sub_le (N : Positive) {f g : ℕ → ℂ} {e : ℕ → ℝ}
    (h : ∀ n ∈ Finset.Icc 1 N.val, ‖f n - g n‖ ≤ e n) :
    ‖prefixAverage N f - prefixAverage N g‖ ≤ prefixError N e := by
  simp only [prefixAverage, prefixError, ← sub_div, ← Finset.sum_sub_distrib,
    norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((norm_sum_le _ _).trans (Finset.sum_le_sum h)) (Nat.cast_nonneg _)

private theorem prefixAverage_mul_left (N : Positive) (c : ℂ) (f : ℕ → ℂ) :
    prefixAverage N (fun n => c * f n) = c * prefixAverage N f := by
  simp only [prefixAverage, ← Finset.mul_sum, mul_div_assoc]

private theorem integral_prefix (N : Positive) (f : ℕ → ℂ) :
    (∫ n, f n ∂(ShiftSpec.uniformPrefix N : Measure ℕ)) = prefixAverage N f := by
  rw [integral_uniformPrefix, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

private theorem tendsto_zero_mul_of_bound {f g : ℕ → ℂ} {B : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ i, ‖g i‖ ≤ B) :
    Tendsto (fun i => f i * g i) atTop (𝓝 0) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ g) := ⟨B, eventually_map.mpr (Eventually.of_forall hg)⟩
  simpa only [mul_comm] using Filter.isBoundedUnder_le_mul_tendsto_zero hb hf

private theorem norm_siteMeans_le {k : ℕ} (ν : ProbabilityMeasure (ResidualAlphabet k)) (j : Fin k) :
    ‖siteMeans ν j‖ ≤ 1 := by
  simpa [siteMeans] using (norm_integral_le_of_norm_le_const
    (μ := (ν : Measure (ResidualAlphabet k))) (f := fun v => (v j : ℂ)) (C := 1)
    (ae_of_all _ fun v => mem_closedBall_zero_iff.mp (v j).property))

private def backgroundTwist {k : ℕ} (forms : AffineForms k) (D : Positive)
    (b : Background k) : ℂ :=
  ∏ j, (b.2.2 (affineTime forms D j) j : ℂ)

private def twistCorrection {k : ℕ} (forms : AffineForms k) (D : Positive)
    (hD : ∀ j, (forms.slope j).val ∣ D.val) (t : Fin k → ℝ) : ℂ :=
  ∏ j, (ShiftSpec.twist (-t j) (slopeQuotient forms D hD j).val : ℂ)

private def rawTwist {k : ℕ} (forms : AffineForms k) (D : Positive)
    (hD : ∀ j, (forms.slope j).val ∣ D.val) (t : Fin k → ℝ) (n : ℕ) : ℂ :=
  twistCorrection forms D hD t *
    ∏ j, (shiftedRow (twistRow t) (D.val * n) (affineTime forms D j) j : ℂ)

private def twistTerm {k : ℕ} (forms : AffineForms k) (t : Fin k → ℝ) (n : ℤ) : ℂ :=
  if ∀ j, 0 < affineArgument forms j n then
    ∏ j, (ShiftSpec.twist (t j) (affineArgument forms j n).toNat : ℂ)
  else 0

private def cutoffTwist {k : ℕ} (forms : AffineForms k) (N : Positive) (t : Fin k → ℝ) : ℂ :=
  ∏ j, (ShiftSpec.twist (t j) ((forms.slope j).val * N.val) : ℂ)

private theorem norm_rawTwist {k : ℕ} (forms : AffineForms k) (D : Positive)
    (hD : ∀ j, (forms.slope j).val ∣ D.val) (t : Fin k → ℝ) (n : ℕ) :
    ‖rawTwist forms D hD t n‖ = 1 := by
  simp [rawTwist, twistCorrection, norm_prod]

private theorem twistTerm_eq_raw {k : ℕ} (forms : AffineForms k) (D : Positive)
    (hD : ∀ j, (forms.slope j).val ∣ D.val) (t : Fin k → ℝ) (n : ℕ)
    (hn : ∀ j, 0 < affineArgument forms j (n : ℤ)) :
    twistTerm forms t n = rawTwist forms D hD t n := by
  rw [twistTerm, ite_eq_left hn, rawTwist, twistCorrection, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ =>
    congrArg (fun z : Circle => (z : ℂ)) ((affineReadings forms D hD).2.2 t n j (hn j))

private theorem norm_cutoffTwist {k : ℕ} (forms : AffineForms k) (N : Positive) (t : Fin k → ℝ) :
    ‖cutoffTwist forms N t‖ = 1 := by
  simp [cutoffTwist, norm_prod]

private theorem integral_residue_test (q : Positive) (G : ZMod q.val → ℂ) :
    (∫ z, G (residue q.val z) ∂residueHaar) = ∑ a, (1 / (q.val : ℂ)) * G a := by
  let : NeZero q.val := ⟨q.ne_zero⟩
  have hm := (OrdinaryV89.ProfiniteInt.continuous_residue q.val).measurable
  let μ := residueHaar.map (residue q.val)
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.2 inferInstance
  have hi : Integrable G μ := Integrable.of_finite
  rw [← integral_map hm.aemeasurable (measurable_of_countable G).aestronglyMeasurable,
    integral_fintype hi]
  apply Finset.sum_congr rfl
  intro a _
  have ha := (ResidueHaar.haarCharacterization.2.2 residueHaar).mp rfl q.val a
  rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton a)]
  change (residueHaar {z | residue q.val z = a}).toReal • G a = _
  rw [ha, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, one_div]

private theorem prefix_class_twist {k : ℕ} (forms : AffineForms k) (q : Positive)
    (a : ZMod q.val) (N : Positive) (t : Fin k → ℝ) :
    (∑ n ∈ (Finset.Icc 1 N.val).filter (fun n : ℕ => (n : ZMod q.val) = a),
        twistTerm forms t n) / (N.val : ℂ) =
      cutoffTwist forms N t * affineTwistMean forms q (a.val : ℤ) N t := by
  let : NeZero q.val := ⟨q.ne_zero⟩
  have he :
      (∑ n ∈ (Finset.Icc 1 N.val).filter (fun n : ℕ => (n : ZMod q.val) = a),
        twistTerm forms t n) =
      ∑ m ∈ residueIndices q (a.val : ℤ) 0 N.val,
        twistTerm forms t ((q.val : ℤ) * m + a.val) := by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num,
      show (N.val : ℝ) = ((N.val : ℤ) : ℝ) by norm_num, sum_residueIndices]
    apply Finset.sum_nbij (fun n : ℕ => (n : ℤ))
    · intro n hn
      obtain ⟨hn, ha⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by exact_mod_cast hn₁, by exact_mod_cast hn₂⟩, ?_⟩
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa using ha.symm
    · intro n _ m _ he
      exact Int.ofNat_inj.mp he
    · intro z hz
      obtain ⟨hz, ha⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hz
      have hc : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz₁)
      refine ⟨z.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, hc⟩
      · omega
      · omega
      · have hcast := (ZMod.intCast_eq_intCast_iff _ _ q.val).2 ha
        rw [← hc, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
        exact hcast.symm
    · intros
      rfl
  rw [he, affineTwistMean]
  change _ = cutoffTwist forms N t * (_ / ((N.val : ℂ) * cutoffTwist forms N t))
  have hc : cutoffTwist forms N t ≠ 0 := by
    intro h
    simpa [h] using norm_cutoffTwist forms N t
  field_simp
  rfl

/-- Sum the progression estimates over the fibres of a single finite residue test. -/
private theorem residue_twist_error {k K : ℕ} (forms : AffineForms k) (C : ℝ)
    (q : Positive) (G : ZMod q.val → ℂ) (N : ℕ → Positive) (t : ℕ → Fin k → ℝ)
    (hN : Tendsto (fun i => (N i).val) atTop atTop) (hk : k ≤ K) (hC : 0 ≤ C)
    (ht : ∀ i j, |t i j| ≤ C * ((N i).val : ℝ) ^ K) :
    Tendsto (fun i =>
      prefixAverage (N i) (fun n => G (n : ZMod q.val) * twistTerm forms (t i) n) -
        cutoffTwist forms (N i) (t i) * AffineFactorsSpec.affineOscillatoryIntegral forms (N i) K (t i) *
          (∫ z, G (residue q.val z) ∂residueHaar)) atTop (𝓝 0) := by
  let E (i : ℕ) (a : ZMod q.val) :=
    affineTwistMean forms q (a.val : ℤ) (N i) (t i) -
      (1 / (q.val : ℂ)) * AffineFactorsSpec.affineOscillatoryIntegral forms (N i) K (t i)
  have hE (a : ZMod q.val) : Tendsto (fun i => E i a) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨B, hB⟩ := affineTwistAsymptotic forms K C q (a.val : ℤ) hk hC ε hε
    filter_upwards [hN.eventually_ge_atTop B] with i hi
    simpa [E, dist_eq_norm] using hB (N i) hi (t i) (ht i)
  have hsum : Tendsto (fun i => ∑ a, G a * E i a) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun a _ => (hE a).const_mul (G a))
  have hlim := tendsto_zero_mul_of_bound hsum (fun i => (norm_cutoffTwist forms (N i) (t i)).le)
  refine hlim.congr fun i => ?_
  let f (n : ℕ) := G (n : ZMod q.val) * twistTerm forms (t i) n
  have hsum' : (∑ n ∈ Finset.Icc 1 (N i).val, f n) =
      ∑ a : ZMod q.val, ∑ n ∈ (Finset.Icc 1 (N i).val).filter
        (fun n : ℕ => (n : ZMod q.val) = a), f n :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f).symm
  rw [prefixAverage, hsum', Finset.sum_div, integral_residue_test]
  have hclass (a : ZMod q.val) :
      (∑ n ∈ (Finset.Icc 1 (N i).val).filter (fun n : ℕ => (n : ZMod q.val) = a), f n) /
        ((N i).val : ℂ) =
      G a * (cutoffTwist forms (N i) (t i) * affineTwistMean forms q (a.val : ℤ) (N i) (t i)) := by
    rw [← prefix_class_twist, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun n hn => by simp [f, (Finset.mem_filter.mp hn).2])
  simp only [hclass, E, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> { apply Finset.sum_congr rfl; intro a _; ring }

private def residualProduct {k : ℕ} (forms : AffineForms k) (r : Fin k → Positive → ℂ)
    (n : ℕ) : ℂ :=
  ∏ j, ShiftSpec.extend (r j) (affineArgument forms j (n : ℤ))

private theorem norm_residualProduct_le {k : ℕ} (forms : AffineForms k) (r : Fin k → Positive → ℂ)
    (hr : ∀ j m, ‖r j m‖ ≤ 1) (n : ℕ) : ‖residualProduct forms r n‖ ≤ 1 := by
  rw [residualProduct, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
  exact mem_closedBall_zero_iff.mp (residualLetter (r j) (hr j) _).property

/-- Condition on multiples of the common dilation and test the resulting weak
limit with the residual product and the marked twists. -/
private theorem residue_residual_error {k : ℕ} (forms : AffineForms k) (D : Positive)
    (hD : ∀ j, (forms.slope j).val ∣ D.val)
    (N : ℕ → Positive) (r : ℕ → Fin k → Positive → ℂ) (t : ℕ → Fin k → ℝ)
    (hr : ∀ i j n, ‖r i j n‖ ≤ 1)
    (ν : ProbabilityMeasure (ResidualAlphabet k)) (ρ : ProbabilityMeasure (Background k))
    (hm : ∀ i j, ShiftSpec.IsCompletelyMultiplicative (r i j))
    (he : ∀ j, ∀ᶠ i in atTop, r i j (slopeQuotient forms D hD j) = 1)
    (hlim : Tendsto (fun i => (ShiftSpec.uniformPrefix (D * N i)).map
        (fullSample (D * N i) (r i) (hr i) (t i))) atTop (𝓝 (productLaw (iid ν) ρ)))
    (hρ : ρ.map (fun b => (b.1, b.2.1)) = ResidueSamplingSpec.residuePositionLaw)
    (q : Positive) (G : ZMod q.val → ℂ) (hG : ∀ a, ‖G a‖ ≤ 1) :
    Tendsto (fun i =>
      prefixAverage (N i) (fun n => residualProduct forms (r i) n *
        (G (n : ZMod q.val) * rawTwist forms D hD (t i) n)) -
      (∏ j, siteMeans ν j) *
        prefixAverage (N i) (fun n => G (n : ZMod q.val) * rawTwist forms D hD (t i) n))
      atTop (𝓝 0) := by
  obtain ⟨ρD, _, _, hweak⟩ := affineResidualLimit forms D hD N r t hr ν ρ hm he hlim hρ
  let V := ResidualAlphabet k × Background k
  let γ := ∏ j, siteMeans ν j
  let g (b : Background k) := G (residue q.val b.1) * backgroundTwist forms D b
  have hgc : Continuous g := by
    apply Continuous.mul
    · exact (continuous_of_discreteTopology (f := G)).comp
        ((OrdinaryV89.ProfiniteInt.continuous_residue q.val).comp continuous_fst)
    · exact continuous_finsetProd _ fun j _ => continuous_subtype_val.comp
        ((continuous_apply j).comp ((continuous_apply (affineTime forms D j)).comp
          (continuous_snd.comp continuous_snd)))
  have hgb b : ‖g b‖ ≤ 1 := by
    simpa [g, backgroundTwist, norm_mul, norm_prod] using hG (residue q.val b.1)
  let v (x : V) : ℂ := ∏ j, (x.1 j : ℂ)
  have hvc : Continuous v :=
    continuous_finsetProd _ fun j _ =>
      continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
  have hvb x : ‖v x‖ ≤ 1 := by
    change ‖∏ j, (x.1 j : ℂ)‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ =>
      mem_closedBall_zero_iff.mp (x.1 j).property)
  let f : BoundedContinuousFunction V ℂ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => v x * g x.2, hvc.mul (hgc.comp continuous_snd)⟩ 2 (by
        intro x y
        rw [dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        change ‖v x * g x.2‖ + ‖v y * g y.2‖ ≤ 2
        simp only [norm_mul]
        have hx := (mul_le_of_le_one_left (norm_nonneg (g x.2)) (hvb x)).trans (hgb x.2)
        have hy := (mul_le_of_le_one_left (norm_nonneg (g y.2)) (hvb y)).trans (hgb y.2)
        change ‖v x‖ * ‖g x.2‖ + ‖v y‖ * ‖g y.2‖ ≤ 2
        linarith)
  let f₀ : BoundedContinuousFunction V ℂ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => g x.2, hgc.comp continuous_snd⟩ 2 (by
        intro x y
        exact (dist_le_norm_add_norm (g x.2) (g y.2)).trans (by linarith [hgb x.2, hgb y.2]))
  let μ : ProbabilityMeasure V := productLaw
    (⟨Measure.pi (fun j : Fin k => (ν.map (fun v => v j) : Measure UnitDisc)), inferInstance⟩) ρD
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hweak f
  have hf₀ := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hweak f₀
  have hfactor : (∫ x, f x ∂(μ : Measure V)) = γ * ∫ x, f₀ x ∂(μ : Measure V) := by
    change (∫ x : V, v x * g x.2 ∂(μ : Measure V)) =
      γ * ∫ x : V, g x.2 ∂(μ : Measure V)
    rw [affineResidualProductMean ν ρD g]
    congr 1
    let μ₀ : ProbabilityMeasure (ResidualAlphabet k) :=
      ⟨Measure.pi (fun j : Fin k => (ν.map (fun v => v j) : Measure UnitDisc)), inferInstance⟩
    change _ = ∫ x : V, g x.2 ∂((μ₀ : Measure (ResidualAlphabet k)).prod (ρD : Measure (Background k)))
    symm
    simpa using (integral_prod_mul (μ := (μ₀ : Measure (ResidualAlphabet k)))
      (ν := (ρD : Measure (Background k))) (fun _ : ResidualAlphabet k => (1 : ℂ)) g)
  have hdiff := hf.sub (hf₀.const_mul γ)
  rw [hfactor, sub_self] at hdiff
  have hmult := tendsto_zero_mul_of_bound hdiff
    (g := fun i => twistCorrection forms D hD (t i))
    (B := 1) (fun i => by simp [twistCorrection, norm_prod])
  refine hmult.congr fun i => ?_
  let s (n : ℕ) : V :=
    ((fun j => residualLetter (r i j) (hr i j) (affineArgument forms j n)),
      (n : ProfiniteInt), (n : ℝ) / ((N i).val : ℝ), shiftedRow (twistRow (t i)) (D.val * n))
  change ((∫ x, f x ∂(((ShiftSpec.uniformPrefix (N i)).map s : ProbabilityMeasure V) : Measure V)) -
      γ * (∫ x, f₀ x ∂(((ShiftSpec.uniformPrefix (N i)).map s : ProbabilityMeasure V) : Measure V))) *
        twistCorrection forms D hD (t i) = _
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable s).aemeasurable
    f.continuous.aestronglyMeasurable, integral_map (measurable_of_countable s).aemeasurable
    f₀.continuous.aestronglyMeasurable, integral_prefix, integral_prefix]
  have ei₁ :
      prefixAverage (N i) (fun n => f (s n)) * twistCorrection forms D hD (t i) =
        prefixAverage (N i) (fun n => residualProduct forms (r i) n *
          (G (n : ZMod q.val) * rawTwist forms D hD (t i) n)) := by
    rw [mul_comm, ← prefixAverage_mul_left]
    apply congrArg (prefixAverage (N i))
    funext n
    change twistCorrection forms D hD (t i) * (v (s n) * g (s n).2) = _
    simp only [g, s, map_natCast, v, residualProduct, residualLetter, backgroundTwist, rawTwist]
    ring
  have ei₂ :
      prefixAverage (N i) (fun n => f₀ (s n)) * twistCorrection forms D hD (t i) =
        prefixAverage (N i) (fun n => G (n : ZMod q.val) * rawTwist forms D hD (t i) n) := by
    rw [mul_comm, ← prefixAverage_mul_left]
    apply congrArg (prefixAverage (N i))
    funext n
    change twistCorrection forms D hD (t i) * g (s n).2 = _
    simp only [g, s, map_natCast, backgroundTwist, rawTwist]
    ring
  rw [sub_mul, mul_assoc, ei₁, ei₂]

private theorem norm_affineIntegral_le {k : ℕ} (forms : AffineForms k) (N : Positive)
    (K : ℕ) (t : Fin k → ℝ) :
    ‖AffineFactorsSpec.affineOscillatoryIntegral forms N K t‖ ≤ 1 := by
  unfold AffineFactorsSpec.affineOscillatoryIntegral Specs.combinationIntegralValue
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (fun x _ => ?_)).trans (by norm_num)
  rw [Complex.norm_exp, Complex.mul_re]
  simp

/-- Transfer the estimates for finite residue tests to the centred arithmetic
factor by mean approximation. On invalid readings that factor is zero, so the
same approximation also bounds the cost of omitting those twist summands. -/
private theorem combine_residue_estimates {k K : ℕ} (forms : AffineForms k) (C : ℝ)
    (D : Positive) (hD : ∀ j, (forms.slope j).val ∣ D.val)
    (N : ℕ → Positive) (t : ℕ → Fin k → ℝ)
    (hN : Tendsto (fun i => (N i).val) atTop atTop) (hk : k ≤ K) (hC : 0 ≤ C)
    (ht : ∀ i j, |t i j| ≤ C * ((N i).val : ℝ) ^ K)
    (R A : ℕ → ℕ → ℂ) (γ : ℂ) (F : ProfiniteInt → ℂ)
    (hR : ∀ i n, ‖R i n‖ ≤ 1) (hγ : ‖γ‖ ≤ 1)
    (hF : Measurable F) (hFb : ∀ z, ‖F z‖ ≤ 1)
    (hA : ∀ (i n : ℕ), (¬ ∀ j, 0 < affineArgument forms j (n : ℤ)) → A i n = 0)
    (happrox : ∀ ε > (0 : ℝ), ∃ (q : Positive) (G : ZMod q.val → ℂ),
      (∀ a, ‖G a‖ ≤ 1) ∧
      (∫ z, ‖F z - G (residue q.val z)‖ ∂residueHaar) < ε ∧
      ∀ᶠ i in atTop, prefixError (N i) (fun n => ‖A i n - G (n : ZMod q.val)‖) < ε)
    (hsep : ∀ (q : Positive) (G : ZMod q.val → ℂ), (∀ a, ‖G a‖ ≤ 1) →
      Tendsto (fun i =>
        prefixAverage (N i) (fun n => R i n * (G (n : ZMod q.val) * rawTwist forms D hD (t i) n)) -
          γ * prefixAverage (N i) (fun n => G (n : ZMod q.val) * rawTwist forms D hD (t i) n))
        atTop (𝓝 0)) :
    Tendsto (fun i => prefixAverage (N i) (fun n => R i n * (A i n * rawTwist forms D hD (t i) n)) -
        γ * (cutoffTwist forms (N i) (t i) * AffineFactorsSpec.affineOscillatoryIntegral forms (N i) K (t i) *
          (∫ z, F z ∂residueHaar))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨q, G, hG, hH, hNat⟩ := happrox δ hδ
  have hsep' := Metric.tendsto_nhds.mp (hsep q G hG) δ hδ
  have hosc := Metric.tendsto_nhds.mp (residue_twist_error forms C q G N t hN hk hC ht) δ hδ
  filter_upwards [hsep', hosc, hNat] with i hsepI hoscI hNatI
  simp only [dist_eq_norm, sub_zero] at hsepI hoscI ⊢
  let Gₙ (n : ℕ) := G (n : ZMod q.val)
  let T := rawTwist forms D hD (t i)
  let L := cutoffTwist forms (N i) (t i) *
    AffineFactorsSpec.affineOscillatoryIntegral forms (N i) K (t i)
  have hL : ‖L‖ ≤ 1 := by
    rw [norm_mul, norm_cutoffTwist, one_mul]
    exact norm_affineIntegral_le forms (N i) K (t i)
  have e₁ := (norm_prefix_sub_le (N i)
    (f := fun n => R i n * (A i n * T n)) (g := fun n => R i n * (Gₙ n * T n))
    (e := fun n => ‖A i n - Gₙ n‖) (fun n _ => by
      rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, norm_rawTwist, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (hR i n))).trans_lt hNatI
  have e₂ := (norm_prefix_sub_le (N i)
    (f := fun n => Gₙ n * T n) (g := fun n => Gₙ n * twistTerm forms (t i) n)
    (e := fun n => ‖A i n - Gₙ n‖) (fun n _ => by
      by_cases hn : ∀ j, 0 < affineArgument forms j (n : ℤ)
      · rw [twistTerm_eq_raw forms D hD (t i) n hn]
        change ‖Gₙ n * T n - Gₙ n * T n‖ ≤ _
        simpa only [sub_self, norm_zero] using norm_nonneg (A i n - Gₙ n)
      · rw [hA i n hn, twistTerm, ite_eq_right hn, mul_zero, sub_zero, norm_mul, norm_rawTwist,
          mul_one, zero_sub, norm_neg])).trans_lt hNatI
  let G' (z : ProfiniteInt) := G (residue q.val z)
  have hmG : Measurable G' :=
    (measurable_of_countable G).comp (OrdinaryV89.ProfiniteInt.continuous_residue q.val).measurable
  have hiF : Integrable F residueHaar :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable (ae_of_all _ hFb)
  have hiG : Integrable G' residueHaar :=
    (integrable_const (1 : ℝ)).mono' hmG.aestronglyMeasurable (ae_of_all _ fun z => hG _)
  have e₃ : ‖(∫ z, G' z ∂residueHaar) - ∫ z, F z ∂residueHaar‖ < δ := by
    rw [← norm_neg, neg_sub, ← integral_sub hiF hiG]
    exact (norm_integral_le_integral_norm _).trans_lt hH
  let a := prefixAverage (N i) (fun n => R i n * (A i n * T n))
  let b := prefixAverage (N i) (fun n => R i n * (Gₙ n * T n))
  let c := prefixAverage (N i) (fun n => Gₙ n * T n)
  let d := prefixAverage (N i) (fun n => Gₙ n * twistTerm forms (t i) n)
  let g := ∫ z, G' z ∂residueHaar
  let f := ∫ z, F z ∂residueHaar
  change ‖a - γ * (L * f)‖ < ε
  have he : a - γ * (L * f) =
      (a - b) + (b - γ * c) + γ * ((c - d) + (d - L * g) + L * (g - f)) := by ring
  rw [he]
  have e₄ : ‖L * (g - f)‖ < δ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans_lt e₃
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul]
  refine (add_le_add (norm_add_le _ _) (mul_le_of_le_one_left (norm_nonneg _) hγ)).trans_lt ?_
  have htri : ‖(c - d) + (d - L * g) + L * (g - f)‖ ≤
      ‖c - d‖ + ‖d - L * g‖ + ‖L * (g - f)‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  refine (add_le_add_right htri _).trans_lt ?_

  change ‖a - b‖ < δ at e₁
  change ‖c - d‖ < δ at e₂
  change ‖b - γ * c‖ < δ at hsepI
  change ‖d - L * g‖ < δ at hoscI
  dsimp [δ] at *
  linarith

private theorem periodic_val_cast {q : Positive} {ψ : ℤ → ℂ}
    (hψ : Function.Periodic ψ (q.val : ℤ)) (n : ℤ) :
    ψ ((n : ZMod q.val).val : ℤ) = ψ n := by
  let : NeZero q.val := ⟨q.ne_zero⟩
  rw [ZMod.val_intCast, Int.emod_def, mul_comm]
  exact hψ.sub_zsmul_eq (n / (q.val : ℤ))

private theorem untwisted_restore {k : ℕ} {q : Positive} (row : AffineRow k q)
    (χ : Fin k → ModelCharacter) (t : Fin k → ℝ) (j : Fin k) (m : Positive) :
    row.functions j m =
      (characterStar (χ j) m.val : ℂ) * (ShiftSpec.twist (t j) m.val : ℂ) *
        AffineFactorsSpec.affineUntwisted row χ t j m := by
  have h₂ : (ShiftSpec.twist (t j) m.val : ℂ) * (ShiftSpec.twist (-t j) m.val : ℂ) = 1 := by
    rw [← Circle.coe_mul]
    change (↑(Circle.exp (t j * Real.log (m.val : ℝ)) *
      Circle.exp (-t j * Real.log (m.val : ℝ))) : ℂ) = 1
    rw [neg_mul, Circle.exp_neg, mul_inv_cancel, Circle.coe_one]
  unfold AffineFactorsSpec.affineUntwisted
  linear_combination -(row.functions j m * (ShiftSpec.twist (t j) m.val : ℂ) *
    (ShiftSpec.twist (-t j) m.val : ℂ)) * circle_mul_star_self (characterStar (χ j) m.val) -
    row.functions j m * h₂

private theorem norm_split_summand_error {k Y : ℕ} {q : Positive} (forms : AffineForms k)
    (D : Positive) (hD : ∀ j, (forms.slope j).val ∣ D.val)
    (N : Positive) (row : AffineRow k q) (χ : Fin k → ModelCharacter) (t : Fin k → ℝ)
    (ψ : ℤ → ℂ) (h u r : Fin k → Positive → ℂ) (w : Fin k → ShiftSpec.Phase)
    (hψ : ∀ n, ‖ψ n‖ ≤ 1) (hh : ∀ j m, ‖h j m‖ ≤ 1)
    (hum : ∀ j, ShiftSpec.IsMultiplicative (u j)) (hu₁ : ∀ j, u j 1 = 1)
    (hr : ∀ j m, ‖r j m‖ ≤ 1)
    (hsplit : ∀ j m, h j m = (w j m.val : ℂ) * u j m) (n : ℕ) :
    ‖affineSummand forms row n -
        (∏ j, (largePrimeCentre (w j) Y N.val : ℂ)) *
          (residualProduct forms r n *
            (centredArithmeticFactor forms ψ χ h w Y N.val n * rawTwist forms D hD t n))‖ ≤
      ‖row.weight (n : ℤ) - ψ (n : ℤ)‖ +
        ∑ j, if hp : 0 < affineArgument forms j (n : ℤ) then
          splitError 0 (AffineFactorsSpec.affineUntwisted row χ t j) (w j) (u j) (r j)
            ⟨(affineArgument forms j (n : ℤ)).toNat, Int.pos_iff_toNat_pos.mp hp⟩
        else 0 := by
  classical
  by_cases hn : ∀ j, 0 < affineArgument forms j (n : ℤ)
  · let m (j : Fin k) : Positive :=
      ⟨(affineArgument forms j (n : ℤ)).toNat, Int.pos_iff_toNat_pos.mp (hn j)⟩
    let f (j : Fin k) := row.functions j (m j)
    let g (j : Fin k) := (characterStar (χ j) (m j).val : ℂ) *
      (ShiftSpec.twist (t j) (m j).val : ℂ) * (h j (m j) * r j (m j))
    have hf (j : Fin k) : ‖f j‖ ≤ 1 := row.bounded j _
    have hg (j : Fin k) : ‖g j‖ ≤ 1 := by
      simpa [g] using (mul_le_of_le_one_left (norm_nonneg (r j (m j))) (hh j (m j))).trans (hr j (m j))
    have he : (∏ j, (largePrimeCentre (w j) Y N.val : ℂ)) *
          (residualProduct forms r n *
            (centredArithmeticFactor forms ψ χ h w Y N.val n * rawTwist forms D hD t n)) =
        ψ (n : ℤ) * ∏ j, g j := by
      rw [← twistTerm_eq_raw forms D hD t n hn]
      rw [centredArithmeticFactor, dite_eq_left hn, twistTerm, ite_eq_left hn]
      simp only [residualProduct, ShiftSpec.extend, dite_eq_left (hn _)]
      change _ * ((∏ j, r j (m j)) *
        (ψ n * (∏ j, (characterStar (χ j) (m j).val : ℂ) * h j (m j) /
          (largePrimeCentre (w j) Y N.val : ℂ)) *
          ∏ j, (ShiftSpec.twist (t j) (m j).val : ℂ))) = _
      rw [show (∏ j, (largePrimeCentre (w j) Y N.val : ℂ)) * ((∏ j, r j (m j)) *
        (ψ n * (∏ j, (characterStar (χ j) (m j).val : ℂ) * h j (m j) /
          (largePrimeCentre (w j) Y N.val : ℂ)) *
          ∏ j, (ShiftSpec.twist (t j) (m j).val : ℂ))) =
          ψ n * (((∏ j, (largePrimeCentre (w j) Y N.val : ℂ)) * ∏ j,
            (characterStar (χ j) (m j).val : ℂ) * h j (m j) /
              (largePrimeCentre (w j) Y N.val : ℂ)) *
            (∏ j, (ShiftSpec.twist (t j) (m j).val : ℂ)) * ∏ j, r j (m j)) by ring]
      simp only [← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      dsimp [g]
      field_simp [Circle.coe_ne_zero]
    rw [he]
    change ‖(if hp : ∀ j, 0 < affineArgument forms j (n : ℤ) then _ else 0) - _‖ ≤ _
    rw [dite_eq_left hn]
    change ‖row.weight n * (∏ j, f j) - ψ n * (∏ j, g j)‖ ≤ _
    rw [show row.weight n * (∏ j, f j) - ψ n * (∏ j, g j) =
        (row.weight n - ψ n) * (∏ j, f j) + ψ n * ((∏ j, f j) - ∏ j, g j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    apply add_le_add
    · exact mul_le_of_le_one_right (norm_nonneg _)
        (by rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hf j))
    · refine (mul_le_of_le_one_left (norm_nonneg _) (hψ _)).trans ?_
      refine (norm_prod_difference Finset.univ f g (fun j _ => hf j) (fun j _ => hg j)).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [dite_eq_left (hn j)]
      change ‖f j - g j‖ ≤ splitError 0 (affineUntwisted row χ t j) (w j) (u j) (r j) (m j)
      rw [splitError_zero _ _ _ _ (untwisted_mul row χ t j)
        (untwisted_one row χ t j) (hum j) (hu₁ j)]
      change ‖f j - g j‖ ≤ ‖AffineFactorsSpec.affineUntwisted row χ t j (m j) -
        (w j (m j).val : ℂ) * u j (m j) * r j (m j)‖
      rw [← hsplit]
      rw [show f j = _ from untwisted_restore row χ t j (m j)]
      simp only [g, ← mul_sub, norm_mul, Circle.norm_coe, mul_one, one_mul, le_refl]
  · simp only [affineSummand, AffineDataSpec.affineSummand, dite_eq_right hn,
      centredArithmeticFactor, zero_mul, mul_zero, sub_zero, norm_zero]
    exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => by
      split_ifs <;> first | exact norm_nonneg _ | exact le_rfl)

set_option maxHeartbeats 1200000 in
/-- Factorization on a convergent extraction, with the centres and the
one-site residual means appearing multiplicatively. -/
theorem affineProduct : affineProductStatement := by
  classical
  intro k K Y q C forms D hD hY N row χ t ψ h u w r hr ν ρ hN hmodels hψp hψ hweight
    hH hhm hh₁ hh hum hu₁ hu hsplit hdir hrad hw hrm hrD hweak hρ herror
  let H i := AffineFactorsSpec.affineUntwisted (row i) χ (t i)
  let A i := centredArithmeticFactor forms ψ χ h w Y (N i).val
  let R i := residualProduct forms (r i)
  let T i := rawTwist forms D hD (t i)
  let c i := ∏ j, (largePrimeCentre (w j) Y (N i).val : ℂ)
  let γ := ∏ j, siteMeans ν j
  let L i := cutoffTwist forms (N i) (t i) *
    AffineFactorsSpec.affineOscillatoryIntegral forms (N i) K (t i)
  let S i := AffineFactorsSpec.affineSmallPrimeMean forms (row i) χ (t i) Y
  let Slimit := ∫ z, smallFactor (q₀ := q) forms ψ χ h Y z ∂residueHaar
  let P i := AffineFactorsSpec.affineSingularProduct (H i) Y
  let Plimit := AffineFactorsSpec.affineSingularProduct h Y
  let B := ∏ j, centredLargePrimeMean (h j) (w j) Y
  have hC : 0 ≤ C := by
    obtain ⟨j⟩ := (Fin.pos_iff_nonempty.mp forms.positiveArity)
    exact (Nat.cast_nonneg _).trans (hmodels 0 j).1
  have hχ (j : Fin k) : (χ j).level.val ≤ Y := by
    have hprim : (χ j).character.conductor = (χ j).level.val := (χ j).primitive
    rw [← hprim]
    exact_mod_cast ((hmodels 0 j).1.trans hY.2.2.1 : ((χ j).character.conductor : ℝ) ≤ (Y : ℝ))
  obtain ⟨F, hF, hFb, _, hIF, happrox⟩ :=
    AffineLocal.affineLocalApproximation forms hY ψ χ h u w hψp hψ hχ hhm hh₁ hh hum hu₁ hu hsplit hdir hrad hw
  have hγ : ‖γ‖ ≤ 1 := by
    change ‖∏ j, siteMeans ν j‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_siteMeans_le ν j)
  have hc i : ‖c i‖ ≤ 1 := by simp [c, norm_prod]
  have hL i : ‖L i‖ ≤ 1 := by
    change ‖cutoffTwist forms (N i) (t i) *
      AffineFactorsSpec.affineOscillatoryIntegral forms (N i) K (t i)‖ ≤ 1
    rw [norm_mul, norm_cutoffTwist, one_mul]
    exact norm_affineIntegral_le forms (N i) K (t i)
  have hsep := residue_residual_error forms D hD N r t hr ν ρ hrm hrD hweak hρ
  have hcombined := combine_residue_estimates forms C D hD N t hN hY.1 hC
    (fun i j => (hmodels i j).2.2) R A γ F (fun i => norm_residualProduct_le forms _ (hr i))
    hγ hF hFb (fun i n hn => by simp [A, centredArithmeticFactor, hn])
    (fun ε hε => by
      obtain ⟨p, G, hG, hFG, hG'⟩ := happrox ε hε
      exact ⟨p, G, hG, hFG, hN.eventually hG'⟩) hsep
  have hwBound (i : ℕ) (n : ℤ) :
      ‖(row i).weight n - ψ n‖ ≤
      ⨆ a : ZMod q.val, ‖(row i).weight (a.val : ℤ) - ψ (a.val : ℤ)‖ := by
    rw [← periodic_val_cast (row i).periodic n, ← periodic_val_cast hψp n]
    exact le_ciSup (Finite.bddAbove_range (fun a : ZMod q.val =>
      ‖(row i).weight (a.val : ℤ) - ψ (a.val : ℤ)‖)) (n : ZMod q.val)
  have hs : Tendsto S atTop (𝓝 Slimit) := by
    apply AffineLocal.smallPrimeLimit forms row ψ χ t h Y _ hH
    intro a
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hweight
    exact fun i => le_ciSup (Finite.bddAbove_range (fun a : ZMod q.val =>
      ‖(row i).weight (a.val : ℤ) - ψ (a.val : ℤ)‖)) a
  have hp : Tendsto P atTop (𝓝 Plimit) :=
    AffineLocal.singularProductLimit H h (fun i j => untwisted_one (row i) χ (t i) j)
      (fun i j n => (untwisted_norm (row i) χ (t i) j n).trans_le ((row i).bounded j n))
      hH Y hY.2.1
  let E (i n : ℕ) (j : Fin k) :=
    if hp : 0 < affineArgument forms j (n : ℤ) then
      splitError 0 (H i j) (w j) (u j) (r i j)
        ⟨(affineArgument forms j (n : ℤ)).toNat, Int.pos_iff_toNat_pos.mp hp⟩
    else 0
  have hE (j : Fin k) : Tendsto (fun i => prefixError (N i) (fun n => E i n j)) atTop (𝓝 0) := by
    simpa only [prefixError, prefix_sum_eq_range] using herror j
  have hE' : Tendsto (fun i => ∑ j, prefixError (N i) (fun n => E i n j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hE j)
  have hsplitAvg : Tendsto (fun i => AffineDataSpec.affineCorrelation forms (row i) (N i) -
      c i * prefixAverage (N i) (fun n => R i n * (A i n * T i n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa only [add_zero] using hweight.add hE')
    intro i
    rw [← prefixAverage_mul_left]
    have he := norm_prefix_sub_le (N i) (f := AffineDataSpec.affineSummand forms (row i))
      (g := fun n => c i * (R i n * (A i n * T i n)))
      (e := fun n => (⨆ a : ZMod q.val, ‖(row i).weight (a.val : ℤ) - ψ (a.val : ℤ)‖) +
        ∑ j, E i n j) (fun n _ =>
          (norm_split_summand_error (Y := Y) forms D hD (N i) (row i) χ (t i) ψ h u (r i) w
            hψ hh hum hu₁ (hr i) hsplit n).trans (add_le_add_left (hwBound i n) _))
    refine he.trans_eq ?_
    simp only [prefixError, Finset.sum_add_distrib, add_div, Finset.sum_const, nsmul_eq_mul,
      Nat.card_Icc, Nat.add_sub_cancel, Finset.sum_div]
    rw [Finset.sum_comm]
    have hn : ((N i).val : ℝ) ≠ 0 := by exact_mod_cast (N i).ne_zero
    rw [mul_div_cancel_left₀ _ hn]
  have hcenter := tendsto_zero_mul_of_bound hcombined hc
  have hchange : Tendsto (fun i => (Slimit * Plimit - S i * P i) * B * (c i * (γ * L i)))
      atTop (𝓝 0) := by
    have hsp : Tendsto (fun i => Slimit * Plimit - S i * P i) atTop (𝓝 0) := by
      simpa only [sub_self] using (hs.mul hp).const_sub (Slimit * Plimit)
    apply tendsto_zero_mul_of_bound (B := 1) (by simpa using hsp.mul_const B)
    intro i
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hc i)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hγ).trans (hL i))
  have htotal := (hsplitAvg.add hcenter).add hchange
  simp only [add_zero] at htotal
  refine htotal.congr fun i => ?_
  change (_ - c i * _) + (_ - γ * (L i * (∫ z, F z ∂residueHaar))) * c i +
    (Slimit * Plimit - S i * P i) * B * (c i * (γ * L i)) = _
  rw [hIF]
  change _ = AffineDataSpec.affineCorrelation forms (row i) (N i) -
     L i * S i * P i * ∏ j, (largePrimeCentre (w j) Y (N i).val : ℂ) *
       siteMeans ν j * centredLargePrimeMean (h j) (w j) Y
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  change _ = AffineDataSpec.affineCorrelation forms (row i) (N i) -
    L i * S i * P i * (c i * γ * B)
  change (_ - c i * _) + (_ - γ * (L i * (Slimit * (Plimit * B)))) * c i + _ = _
  ring

end
end ComplexShiftLimits
