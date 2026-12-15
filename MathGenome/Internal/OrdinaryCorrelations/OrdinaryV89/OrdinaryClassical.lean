import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryClassical
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NearNegative
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineTruncate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SixConditions
open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.OrdinaryClassical

open OrdinaryClassicalSpec

universe v

open private boundedPeriodic_mul from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineTruncate
open private punit_zeroEntropy from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle

private theorem classicalArithmetic {b : ArithmeticSequence} (hb : b = liouville ∨ b = moebius) :
    OneBounded b ∧ Multiplicative b ∧ (∀ p : ℕ, p.Prime → b p = -1) := by
  rcases hb with rfl | rfl
  · obtain ⟨hone, hmul⟩ := liouville_completelyMultiplicative
    exact ⟨LocalUniformity.Arith.liouville_one_bounded,
      ⟨hone, fun m n hm hn _ => hmul m n hm hn⟩, LocalUniformity.Arith.liouville_prime⟩
  · exact ⟨LocalUniformity.Arith.moebius_one_bounded,
      moebius_multiplicative, LocalUniformity.Arith.moebius_prime⟩

private theorem allSixOfD (characterization : SixConditionsSpec.sixConditionsStatement.{v})
    {b : ArithmeticSequence} (hb : OneBounded b) (hm : Multiplicative b) (hd : D b) :
    AllSix.{v} b := by
  obtain ⟨hu, hc, ho, hm', he, _⟩ := characterization b hb hm
  exact ⟨hd, hu.mp hd, hc.mp hd, ho.mp hd, hm'.mp hd, he.mp hd⟩

theorem classicalConditions_conditional (characterization : SixConditionsSpec.sixConditionsStatement.{v}) :
    classicalConditionsStatement.{v} := by
  have classicalSix (b : ArithmeticSequence) (hb : b = liouville ∨ b = moebius) :
      AllSix.{v} b := by
    obtain ⟨hbound, hmul, hprime⟩ := classicalArithmetic hb
    exact allSixOfD characterization hbound hmul (negativePrimes b hprime 1 zero_lt_one)
  exact ⟨classicalSix liouville (Or.inl rfl), classicalSix moebius (Or.inr rfl)⟩

theorem nearNegativeConditions_conditional (characterization : SixConditionsSpec.sixConditionsStatement.{v}) :
    nearNegativeConditionsStatement.{v} := by
  intro b hb hm q _ ψ β hsum
  exact allSixOfD characterization hb hm (d_of_nearNegative b hb hm q ψ β hsum)

theorem radialDefectConditions_conditional (characterization : SixConditionsSpec.sixConditionsStatement.{v}) :
    radialDefectConditionsStatement.{v} := by
  intro b hb hm hdiv
  exact allSixOfD characterization hb hm (d_of_divergentRadialDefects b hb hm hdiv)

private theorem uniformWeightedOrbit {B : ArithmeticSequence} (hB : M.{v} B)
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (hzero : LocalUniformity.HasZeroOrbitBallEntropy T)
    (f : C(Y, ℂ)) (a : ArithmeticSequence) (ha : BoundedPeriodic a) :
    Tendsto (fun N : ℕ => ⨆ y : Y, ‖orbitAverage T (fun n => a n * B n) f y N‖)
      atTop (𝓝 0) := by
  have hweighted : M.{v} (fun n => a n * B n) := by
    intro Z _ _ _ S hS hz g w hw P hP
    have h := hB Z S hS hz g (fun n => w n * a n) (boundedPeriodic_mul hw ha) P hP
    simpa only [piecewiseAverage, mul_assoc] using h
  -- The single-interval estimate evaluates the row at the point `T y`.
  exact uniformOrbit_of_piecewise _ hweighted T hT hzero f

private theorem productConclusionOfPiecewise {B : ArithmeticSequence} (hB : M.{v} B) :
    ProductConclusion.{v} B := by
  refine ⟨?_, hB⟩
  intro a ha
  have h := uniformWeightedOrbit hB (id : PUnit.{v + 1} → PUnit.{v + 1}) continuous_id
    punit_zeroEntropy (ContinuousMap.const _ (1 : ℂ)) a ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [ciSup_unique, orbitAverage, ContinuousMap.const_apply, mul_one,
    prefixAverage, prefixIndices, Nat.floor_natCast, Complex.ofReal_natCast] using h

private theorem classicalPowerArithmetic {b : ArithmeticSequence}
    (hb : b = liouville ∨ b = moebius) (e : ℕ) :
    OneBounded (fun n => b n ^ e) ∧ Multiplicative (fun n => b n ^ e) := by
  obtain ⟨hbound, ⟨hone, hmul⟩, _⟩ := classicalArithmetic hb
  constructor
  · intro n hn
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hbound n hn)
  · refine ⟨by simp [hone], ?_⟩
    intro m n hm hn hcoprime
    simp only [hmul m n hm hn hcoprime, mul_pow]

theorem mixedAffinePowers_conditional (characterization : SixConditionsSpec.sixConditionsStatement.{v}) :
    mixedAffinePowersStatement.{v} := by
  intro k L g j f e hL hf _ he hg hbound hmul
  have hpower := classicalPowerArithmetic hf e
  have hboundAll (i : Fin k) : OneBounded (g i) := by
    by_cases hi : i = j
    · simpa only [hi, hg] using hpower.1
    · exact hbound i hi
  have hmulAll (i : Fin k) : Multiplicative (g i) := by
    by_cases hi : i = j
    · simpa only [hi, hg] using hpower.2
    · exact hmul i hi
  have hd : D (g j) := by
    apply negativePrimes (g j) _ 1 zero_lt_one
    intro p hp
    rw [hg]
    change f p ^ e = -1
    rw [(classicalArithmetic hf).2.2 p hp, he.neg_one_pow]
  obtain ⟨_, _, _, _, _, hJ, _⟩ := characterization (g j) (hboundAll j) (hmulAll j)
  -- Swap both the factor and the form into the distinguished slot.
  let first : Fin k := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap first j
  let F : MixedAffineFamily (g j) k :=
    { arity_pos := Nat.zero_lt_of_lt j.isLt
      forms := L ∘ σ
      factors := g ∘ σ
      first_factor := congrArg g (Equiv.swap_apply_left first j)
      oneBounded := fun i => hboundAll (σ i)
      multiplicative := fun i => hmulAll (σ i)
      distinct_ratios := hL.comp σ.injective }
  have hproduct (n : ℕ) :
      affineProduct F.forms F.factors (n : ℤ) = affineProduct L g (n : ℤ) :=
    Equiv.prod_comp σ (fun i => zeroExtend (g i) ((L i).eval n))
  refine productConclusionOfPiecewise ?_
  simpa only [hproduct] using hJ.mp hd k F

theorem affinePowers_conditional (characterization : SixConditionsSpec.sixConditionsStatement.{v}) :
    affinePowersStatement.{v} := by
  intro k _ L f e hL hf hpos hodd
  obtain ⟨j, hj⟩ := hodd
  exact mixedAffinePowers_conditional characterization k L (fun i n => f i n ^ e i)
    j (f j) (e j) hL (hf j) (hpos j) hj rfl
    (fun i _ => (classicalPowerArithmetic (hf i) (e i)).1)
    (fun i _ => (classicalPowerArithmetic (hf i) (e i)).2)

theorem uniformSarnak_conditional (characterization : SixConditionsSpec.sixConditionsStatement.{v}) :
    uniformSarnakStatement.{v} := by
  intro b hb Y _ _ _ T hT hzero f a ha
  obtain ⟨hbound, hmul, hprime⟩ := classicalArithmetic hb
  obtain ⟨_, _, _, _, hM, _⟩ :=
    allSixOfD characterization hbound hmul (negativePrimes b hprime 1 zero_lt_one)
  exact uniformWeightedOrbit hM T hT hzero f a ha

end OrdinaryV89.OrdinaryClassical

universe v8_closure_bef3f5ab4360f5f4_u0
theorem _root_.«OrdinaryV89».«OrdinaryClassical».«affinePowers» : _root_.«OrdinaryV89».«OrdinaryClassicalSpec».«affinePowersStatement».{v8_closure_bef3f5ab4360f5f4_u0} :=
  @_root_.«OrdinaryV89».«OrdinaryClassical».«affinePowers_conditional».{v8_closure_bef3f5ab4360f5f4_u0} (@_root_.«OrdinaryV89».«SixConditions».«sixConditions».{v8_closure_bef3f5ab4360f5f4_u0})
theorem _root_.«OrdinaryV89».«OrdinaryClassical».«classicalConditions» : _root_.«OrdinaryV89».«OrdinaryClassicalSpec».«classicalConditionsStatement».{v8_closure_bef3f5ab4360f5f4_u0} :=
  @_root_.«OrdinaryV89».«OrdinaryClassical».«classicalConditions_conditional».{v8_closure_bef3f5ab4360f5f4_u0} (@_root_.«OrdinaryV89».«SixConditions».«sixConditions».{v8_closure_bef3f5ab4360f5f4_u0})
theorem _root_.«OrdinaryV89».«OrdinaryClassical».«mixedAffinePowers» : _root_.«OrdinaryV89».«OrdinaryClassicalSpec».«mixedAffinePowersStatement».{v8_closure_bef3f5ab4360f5f4_u0} :=
  @_root_.«OrdinaryV89».«OrdinaryClassical».«mixedAffinePowers_conditional».{v8_closure_bef3f5ab4360f5f4_u0} (@_root_.«OrdinaryV89».«SixConditions».«sixConditions».{v8_closure_bef3f5ab4360f5f4_u0})
theorem _root_.«OrdinaryV89».«OrdinaryClassical».«nearNegativeConditions» : _root_.«OrdinaryV89».«OrdinaryClassicalSpec».«nearNegativeConditionsStatement».{v8_closure_bef3f5ab4360f5f4_u0} :=
  @_root_.«OrdinaryV89».«OrdinaryClassical».«nearNegativeConditions_conditional».{v8_closure_bef3f5ab4360f5f4_u0} (@_root_.«OrdinaryV89».«SixConditions».«sixConditions».{v8_closure_bef3f5ab4360f5f4_u0})
theorem _root_.«OrdinaryV89».«OrdinaryClassical».«radialDefectConditions» : _root_.«OrdinaryV89».«OrdinaryClassicalSpec».«radialDefectConditionsStatement».{v8_closure_bef3f5ab4360f5f4_u0} :=
  @_root_.«OrdinaryV89».«OrdinaryClassical».«radialDefectConditions_conditional».{v8_closure_bef3f5ab4360f5f4_u0} (@_root_.«OrdinaryV89».«SixConditions».«sixConditions».{v8_closure_bef3f5ab4360f5f4_u0})
theorem _root_.«OrdinaryV89».«OrdinaryClassical».«uniformSarnak» : _root_.«OrdinaryV89».«OrdinaryClassicalSpec».«uniformSarnakStatement».{v8_closure_bef3f5ab4360f5f4_u0} :=
  @_root_.«OrdinaryV89».«OrdinaryClassical».«uniformSarnak_conditional».{v8_closure_bef3f5ab4360f5f4_u0} (@_root_.«OrdinaryV89».«SixConditions».«sixConditions».{v8_closure_bef3f5ab4360f5f4_u0})
