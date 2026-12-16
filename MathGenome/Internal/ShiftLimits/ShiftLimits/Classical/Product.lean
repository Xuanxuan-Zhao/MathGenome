import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Product
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SixConditions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators NNReal Topology

namespace ShiftLimits.Classical.Product

open OrdinaryV89
open private wordPrefixAverage_limsup_le_of_cover from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.EToWords

open private norm_wordCorrelation_le_one from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductDefs

universe u

theorem mixed_iff_product : ProductSpec.mixedIffProduct.{u} :=
  fun b _ _ => e_iff_j b

theorem prime_iff_product : ProductSpec.primeIffProduct.{u} := by
  intro b hb hm
  obtain ⟨_, _, _, _, _, hDJ, _⟩ := SixConditions.sixConditions.{u} b hb hm
  exact hDJ

theorem six_iff_product : ProductSpec.sixIffProduct.{u} := by
  intro b hb hm
  obtain ⟨hDU, hDC, hDO, hDM, _, hDJ, _⟩ := SixConditions.sixConditions.{u} b hb hm
  exact ⟨hDJ, hDU.symm.trans hDJ, hDC.symm.trans hDJ, hDO.symm.trans hDJ,
    hDM.symm.trans hDJ, mixed_iff_product b hb hm⟩

theorem mixed_to_product : ProductSpec.mixedToProduct.{u} := e_to_j

theorem product_to_mixed : ProductSpec.productToMixed.{u} := j_to_e

theorem product_to_piecewise : ProductSpec.productToPiecewise.{u} := j_to_m

theorem product_to_pointwise : ProductSpec.productToPointwise.{u} := by
  intro b hb hm hJ
  exact (PointPiece.pointwise_iff_piecewise.{u} b hb).mpr (j_to_m b hb hm hJ)

theorem three_shifts : ProductSpec.threeShifts.{u} := by
  intro b f g hb hbm hf hfm hg hgm hD
  let F : MixedAffineFamily b 3 :=
    { arity_pos := by decide
      forms := fun i => ⟨1, (i.val : ℤ), Nat.one_pos⟩
      factors := ![b, f, g]
      first_factor := rfl
      oneBounded := by intro i; fin_cases i <;> assumption
      multiplicative := by intro i; fin_cases i <;> assumption
      distinct_ratios := by
        intro i j hij
        apply Fin.ext
        change ((i.val : ℤ) : ℚ) / 1 = ((j.val : ℤ) : ℚ) / 1 at hij
        simpa using hij }
  let B : ArithmeticSequence := fun n => b n * f (n + 1) * g (n + 2)
  have hagree (n : ℕ) (hn : 0 < n) :
      affineProduct F.forms F.factors (n : ℤ) = B n := by
    have h₀ : 0 < (n : ℤ) := by exact_mod_cast hn
    have hval (j : Fin 3) :
        zeroExtend (F.factors j) ((F.forms j).eval (n : ℤ)) =
          F.factors j (n + j.val) := by
      change zeroExtend (F.factors j) ((1 : ℤ) * (n : ℤ) + (j.val : ℤ)) = _
      rw [one_mul, zeroExtend_positive _ _ (by omega), ← Int.natCast_add, Int.toNat_natCast]
    unfold affineProduct
    simp only [hval, Fin.prod_univ_three]
    change b n * f (n + 1) * g (n + 2) = B n
    rfl
  have hJ : J.{u} b := (prime_iff_product b hb hbm).mp hD
  have hE := product_to_mixed b hJ
  constructor
  · refine ((prefixAverage_tendsto_iff_nat _).mp (hE 3 (by decide) F)).congr fun N => ?_
    unfold prefixAverage
    congr 1
    exact Finset.sum_congr rfl fun n hn => hagree n ((mem_prefixIndices _ _).mp hn).1
  · intro Y _ _ _ T hT hzero φ a ha P hP
    refine (hJ 3 F Y T hT hzero φ a ha P hP).congr fun N => ?_
    unfold piecewiseAverage
    congr 1
    refine Finset.sum_congr rfl fun I hI => ?_
    congr 1
    funext y
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmem : n ∈ LocalUniformity.initialSegment N := by
      rw [← (P N).cover]
      exact Finset.mem_biUnion.mpr ⟨I, hI, hn⟩
    dsimp only
    rw [hagree n (Finset.mem_Icc.mp hmem).1]

theorem translated_overlap : ProductSpec.translatedOverlap := by
  dsimp only [ProductSpec.translatedOverlap]
  constructor
  · norm_num [AffineForm.ratio]
  · intro n
    simp [AffineForm.eval]

theorem residue_moment : ProductSpec.residueMoment := moment_bound

theorem normalized_orbit_cover_bound : ProductSpec.normalizedOrbitCoverBound.{u} := by
  intro Y _ T a f ha hf b k m r d Kₘ F hE hr hrm hd hratio ε C W B hsub hcover hcard bound
  have hW : W.Nonempty :=
    ⟨_, Set.mem_range_self (⟨1, Nat.one_pos⟩, Classical.choice ‹Nonempty Y›)⟩
  have hw : ∀ w ∈ W, ∀ t, w t ∈ K := by
    rintro _ ⟨⟨⟨n, hn⟩, y⟩, rfl⟩ t
    change ‖a (n + t.val) * f ((T^[t.val]) y)‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ (by omega))).trans (hf _)
  have hcover_le : Metric.coveringNumber ε W ≤ (Kₘ : ℕ∞) := by
    refine (hcover.coveringNumber_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hcard
  have hfin : Metric.coveringNumber ε W ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcover_le
  have hcount : ((Metric.coveringNumber ε W).toNat : ℝ) ≤ (Kₘ : ℝ) := by
    exact_mod_cast (show (Metric.coveringNumber ε W).toNat ≤ Kₘ from
      (ENat.toNat_le_toNat hcover_le (ENat.natCast_ne_top Kₘ)).trans_eq (ENat.toNat_natCast Kₘ))
  let q : ℝ := 2 * Real.exp 1 * (r : ℝ) / (m : ℝ)
  let a₀ : ℝ := (Kₘ : ℝ) ^ (1 / ((2 * r : ℕ) : ℝ)) * Real.sqrt q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ha₀ : 0 ≤ a₀ :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)
  have hpow : a₀ ^ (2 * r) = (Kₘ : ℝ) * q ^ r := by
    dsimp only [a₀]
    rw [mul_pow, one_div,
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (Nat.mul_ne_zero (by decide) hr.ne'),
      pow_mul, Real.sq_sqrt hq]
  have hupper : limsup (wordPrefixAverage B W) atTop ≤ (ε : ℝ) + (d : ℝ) * a₀ := by
    by_contra! hlt
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hbetween : a₀ < (limsup (wordPrefixAverage B W) atTop - (ε : ℝ)) / (d : ℝ) :=
      (lt_div_iff₀ hd').2 (by linarith)
    obtain ⟨s, hs, hs'⟩ := exists_between hbetween
    have hmom : ((Metric.coveringNumber ε W).toNat : ℝ) * q ^ r < s ^ (2 * r) := calc
      _ ≤ (Kₘ : ℝ) * q ^ r := mul_le_mul_of_nonneg_right hcount (pow_nonneg hq _)
      _ = a₀ ^ (2 * r) := hpow.symm
      _ < s ^ (2 * r) := pow_lt_pow_left₀ hs ha₀ (Nat.mul_ne_zero (by decide) hr.ne')
    have hbound := wordPrefixAverage_limsup_le_of_cover hE F hr hrm hd hratio W hW hw hfin
      (ha₀.trans_lt hs) hmom
    have hstrict := (lt_div_iff₀ hd').1 hs'
    linarith
  refine ⟨hupper, ?_⟩
  refine (limsup_le_limsup (Eventually.of_forall ?_) ?_ ?_).trans hupper
  · intro N
    unfold wordPrefixAverage
    rw [prefixIndices, Nat.floor_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
    apply ciSup_le
    intro y
    let w : W := ⟨_, Set.mem_range_self (⟨n, hn'⟩, y)⟩
    have hbdd : BddAbove (Set.range fun w : W => ‖wordCorrelation B n w.val‖) :=
      ⟨1, Set.forall_mem_range.mpr fun v =>
        norm_wordCorrelation_le_one B (fun j _ => affineProduct_oneBounded F (j : ℤ))
          (hw v.val v.property) hn'⟩
    exact le_ciSup hbdd w
  · apply isCoboundedUnder_le_of_le atTop
    exact fun N => div_nonneg (Finset.sum_nonneg fun _ _ =>
      Real.iSup_nonneg fun _ => norm_nonneg _) (Nat.cast_nonneg N)
  · exact isBoundedUnder_of ⟨1, fun N =>
      (wordPrefixAverage_mem_Icc B (fun n _ => affineProduct_oneBounded F (n : ℤ)) W hw N).2⟩

theorem orbit_cover_growth : ProductSpec.orbitCoverGrowth.{u} :=
  orbitWordFamily_lowCoveringGrowth

theorem partition_endpoint_bound : ProductSpec.partitionEndpointBound.{u} :=
  piecewiseAverage_le_wordPrefixAverage

end ShiftLimits.Classical.Product
