import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SignPatterns
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SquarefreeDensity

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMoments
open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.SignPatterns

open SignPatternsSpec SquarefreeDensitySpec
open ArithDefs PrimitiveForms WindowDefs
open Classical

noncomputable section

universe v

private theorem affineProduct_powers {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ClassicalFactor) (e : Fin k → ℕ) (he : ∀ i, 0 < e i) (n : ℕ) :
    affineProduct L (fun i m => (f i).sequence m ^ e i) (n : ℤ) =
      ∏ i, zeroExtend (f i).sequence ((L i).eval n) ^ e i := by
  unfold affineProduct
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : 0 < (L i).eval n
  · simp only [zeroExtend_positive _ _ h]
  · simp only [zeroExtend_nonpositive _ _ (le_of_not_gt h), zero_pow (he i).ne']

theorem affineMoments_conditional
    (oddMoments : AffineMomentsSpec.oddAffineMomentsStatement.{v}) :
    affineMomentsStatement.{v} := by
  intro k L f e he
  dsimp only
  have oddConclusion
      (h : ∃ P ∈ primitiveGroups L, Odd (groupedExponent L e P)) :
      let B : ArithmeticSequence := fun n =>
        affineProduct L (fun i m => (f i).sequence m ^ e i) n
      OrdinaryClassicalSpec.ProductConclusion.{v} B ∧
        ∀ a : ArithmeticSequence, BoundedPeriodic a →
          UniformLogConvergence (fun n => a n * B n) 0 := by
    obtain ⟨hprefix, hlog⟩ := oddMoments L f e he h
    refine ⟨hprefix, fun a ha => (uniformLogConvergence_iff _ _).2 ?_⟩
    intro ε hε
    obtain ⟨W₀, hW₀, hw⟩ := hlog a ha ε hε
    exact ⟨W₀, hW₀, fun X W hW hX => by simpa using (hw X W hW hX).1⟩
  refine ⟨oddConclusion, ?_⟩
  intro a D ha hD hp hd
  by_cases h : ∃ P ∈ primitiveGroups L, Odd (groupedExponent L e P)
  · rw [ite_eq_left h]
    exact ⟨(oddConclusion h).1.1 a ha, (oddConclusion h).2 a ha⟩
  · rw [ite_eq_right h]
    have heven P (hP : P ∈ primitiveGroups L) : Even (groupedExponent L e P) :=
      Nat.not_odd_iff_even.mp (fun ho => h ⟨P, hP, ho⟩)
    simpa only [HasMean, affineProduct_powers L f e he] using
      SquarefreeDensity.evenAffineMean L f e a D ha hD hp hd he heven

private theorem one_periodic : BoundedPeriodic (fun _ => (1 : ℂ)) :=
  ⟨⟨1, zero_le_one, fun _ _ => by simp⟩, ⟨1, Nat.one_pos, fun _ _ => rfl⟩⟩

private theorem HasMean.congr_seq {b c : ArithmeticSequence} {z : ℂ}
    (hb : HasMean b z) (h : ∀ n, b n = c n) : HasMean c z := by
  rw [← funext h]
  exact hb

private theorem HasMean.const_mul_seq {b : ArithmeticSequence} {z : ℂ}
    (hb : HasMean b z) (c : ℂ) : HasMean (fun n => c * b n) (c * z) := by
  refine ⟨(hb.1.const_mul c).congr ?_, (hb.2.const_mul c).congr ?_⟩
  · intro N
    simp only [prefixAverage, ← Finset.mul_sum, mul_div_assoc]
  · intro p
    simp only [logAverage, ← mul_div_assoc, Finset.mul_sum]

private theorem HasMean.finset_sum_seq {ι : Type*} (s : Finset ι)
    (b : ι → ArithmeticSequence) (z : ι → ℂ) (h : ∀ i ∈ s, HasMean (b i) (z i)) :
    HasMean (fun n => ∑ i ∈ s, b i n) (∑ i ∈ s, z i) := by
  refine ⟨(tendsto_finsetSum s fun i hi => (h i hi).1).congr ?_,
    (tendsto_finsetSum s fun i hi => (h i hi).2).congr ?_⟩
  · intro N
    simp only [prefixAverage, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_comm
  · intro p
    simp only [logAverage, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm (s := s) (t := logWindow p.1 p.2)]

private theorem HasMean.zero_seq : HasMean (fun _ => 0) 0 := by
  constructor
  · simp [prefixAverage]
  · simpa [UniformLogConvergence, logAverage] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := logWindows))

private theorem active_prod {k : ℕ} (d : Fin k → Fin 3) (x : Fin k → ℂ) :
    (∏ j, x (activeEnum d j).val ^ (d (activeEnum d j).val : ℕ)) =
      ∏ i, x i ^ (d i : ℕ) := by
  let g : Fin k → ℂ := fun i => x i ^ (d i : ℕ)
  change (∏ j, g (activeEnum d j).val) = ∏ i, g i
  rw [Equiv.prod_comp (activeEnum d) (fun i => g i.val)]
  rw [← Finset.prod_subtype (Finset.univ.filter fun i => d i ≠ 0) (by simp) g]
  exact Finset.prod_subset (Finset.filter_subset _ _) (fun i _ hi => by
    have hh : d i = 0 := by simpa using hi
    simp [g, hh])

set_option maxHeartbeats 800000 in
private theorem monomial_hasMean (oddMoments : AffineMomentsSpec.oddAffineMomentsStatement.{v})
    {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor) (d : Fin k → Fin 3) :
    HasMean (monomial L f d) (monomialMean L f d) := by
  let L' := fun j => L (activeEnum d j).val
  let f' := fun j => f (activeEnum d j).val
  let e := fun j => (d (activeEnum d j).val : ℕ)
  let D := ∏ j, (L' j).content
  have he j : 0 < e j := by
    have hj := (activeEnum d j).property
    change 0 < (d (activeEnum d j).val).val
    exact Nat.pos_of_ne_zero (fun hh => hj (Fin.ext hh))
  have hD : 0 < D := Finset.prod_pos fun j _ => AffineForm.content_pos (L' j)
  have hd j : (L' j).content ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hm := (affineMoments_conditional oddMoments L' f' e he).2 (fun _ => 1) D
    one_periodic hD (fun _ _ => rfl) hd
  have hm' : HasMean (fun n => affineProduct L' (fun i m => (f' i).sequence m ^ e i) n)
      (monomialMean L f d) := by
    simpa only [one_mul, monomialMean, L', f', e, D] using hm
  apply HasMean.congr_seq hm'
  intro n
  rw [affineProduct_powers L' f' e he]
  exact active_prod d (fun i => zeroExtend (f i).sequence ((L i).eval n))

private theorem classical_value (f : ClassicalFactor) (m : ℤ) :
    zeroExtend f.sequence m = 0 ∨ zeroExtend f.sequence m = 1 ∨ zeroExtend f.sequence m = -1 := by
  by_cases hm : 0 < m
  · rw [zeroExtend_positive _ _ hm]
    have hn : 0 < m.toNat := by omega
    have hsign := sq_eq_one_iff.mp (LocalUniformity.Arith.liouville_sq _ hn)
    cases f with
    | liouville => exact Or.inr hsign
    | moebius =>
      change moebius m.toNat = 0 ∨ moebius m.toNat = 1 ∨ moebius m.toNat = -1
      rw [moebius_piecewise _ hn]
      split
      · exact Or.inr hsign
      · exact Or.inl rfl
  · exact Or.inl (zeroExtend_nonpositive _ _ (le_of_not_gt hm))

private theorem indicator_polynomial (z : Fin 3) (x : ℂ)
    (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    (∑ d : Fin 3, indicatorCoeff z d * x ^ (d : ℕ)) =
      (if x = indicatorValue z then 1 else 0) := by
  fin_cases z <;> rcases hx with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_three, indicatorCoeff, indicatorValue]

theorem jointAffineLaws_conditional
    (oddMoments : AffineMomentsSpec.oddAffineMomentsStatement.{0}) :
    jointAffineLawsStatement := by
  intro k L f z
  let c : (Fin k → Fin 3) → ℂ := fun d => ∏ i, indicatorCoeff (z i) (d i)
  have hm := HasMean.finset_sum_seq Finset.univ
    (fun d n => c d * monomial L f d n)
    (fun d => c d * monomialMean L f d)
    (fun d _ => HasMean.const_mul_seq (monomial_hasMean oddMoments L f d) (c d))
  apply HasMean.congr_seq hm
  intro n
  simp only [c, monomial, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (d : Fin 3) =>
    indicatorCoeff (z i) d * zeroExtend (f i).sequence ((L i).eval n) ^ (d : ℕ))]
  have hpoly i := indicator_polynomial (z i) _ (classical_value (f i) ((L i).eval n))
  simp only [hpoly]
  by_cases h : ∀ i, zeroExtend (f i).sequence ((L i).eval n) = indicatorValue (z i)
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
    exact (ite_eq_right (fun hh => hi (hh i))).symm

private theorem shift_primitive (h : ℤ) : (shiftForm h).IsPrimitive := by
  simp [AffineForm.IsPrimitive, AffineForm.content, shiftForm]

private theorem shift_primitivePart (h : ℤ) : (shiftForm h).primitivePart = shiftForm h := by
  unfold AffineForm.primitivePart
  have hp := shift_primitive h
  change (shiftForm h).content = 1 at hp
  simp only [hp, Nat.div_one, Nat.cast_one, Int.ediv_one]

private theorem shift_injective : Function.Injective shiftForm :=
  fun _ _ h => congrArg AffineForm.c h

private theorem shift_monomial_odd
    (oddMoments : AffineMomentsSpec.oddAffineMomentsStatement.{v})
    {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h) (f : ClassicalFactor)
    (d : Fin k → Fin 3) (i : Fin k) (hi : d i = 1) :
    HasMean (fun n => ∏ j, shifted f (h j) n ^ (d j : ℕ)) 0 := by
  let L := fun j => shiftForm (h (activeEnum d j).val)
  let e := fun j => (d (activeEnum d j).val : ℕ)
  have he j : 0 < e j := by
    have hj := (activeEnum d j).property
    exact Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
  let a : activeIndex d := ⟨i, by rw [hi]; decide⟩
  let j := (activeEnum d).symm a
  have hj : activeEnum d j = a := (activeEnum d).apply_symm_apply a
  have hfilter : Finset.univ.filter (fun l => (L l).primitivePart = (L j).primitivePart) =
      {j} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, L,
      shift_primitivePart, shift_injective.eq_iff, hh.eq_iff]
    rw [← Subtype.ext_iff, (activeEnum d).injective.eq_iff]
  have he' : e j = 1 := by simp [e, hj, a, hi]
  have hodd : ∃ P ∈ primitiveGroups L, Odd (groupedExponent L e P) := by
    refine ⟨(L j).primitivePart, (primitiveGroups_properties L).1 j, ?_⟩
    unfold groupedExponent
    rw [hfilter, Finset.sum_singleton, he']
    decide
  obtain ⟨⟨hp, _⟩, hl⟩ := oddMoments L (fun _ => f) e he hodd
  have hm : HasMean (fun n => (1 : ℂ) *
      affineProduct L (fun j m => f.sequence m ^ e j) n) 0 := by
    refine ⟨hp _ one_periodic, (uniformLogConvergence_iff _ _).2 ?_⟩
    intro ε hε
    obtain ⟨W₀, hW₀, hw⟩ := hl _ one_periodic ε hε
    exact ⟨W₀, hW₀, fun X W hW hX => by simpa using (hw X W hW hX).1⟩
  exact HasMean.congr_seq hm fun n => by
    rw [one_mul, affineProduct_powers L (fun _ => f) e he]
    exact active_prod d (fun l => shifted f (h l) n)

private theorem HasMean.add_seq {b c : ArithmeticSequence} {y z : ℂ}
    (hb : HasMean b y) (hc : HasMean c z) : HasMean (fun n => b n + c n) (y + z) := by
  refine ⟨(hb.1.add hc.1).congr ?_, (hb.2.add hc.2).congr ?_⟩
  · intro N
    simp [prefixAverage, Finset.sum_add_distrib, add_div]
  · intro p
    simp [logAverage, Finset.sum_add_distrib, add_div]

private theorem shift_polynomial_even
    (oddMoments : AffineMomentsSpec.oddAffineMomentsStatement.{v})
    {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h) (f : ClassicalFactor)
    (c : Fin k → Fin 3 → ℂ) (z : ℂ)
    (heven : HasMean (fun n => ∏ i, ∑ d : Fin 3,
      (if d = 1 then 0 else c i d) * shifted f (h i) n ^ (d : ℕ)) z) :
    HasMean (fun n => ∏ i, ∑ d : Fin 3, c i d * shifted f (h i) n ^ (d : ℕ)) z := by
  let Δ : (Fin k → Fin 3) → ℂ := fun d =>
    (∏ i, c i (d i)) - ∏ i, if d i = 1 then 0 else c i (d i)
  have hzero : ∀ d : Fin k → Fin 3,
      HasMean (fun n => Δ d * ∏ i, shifted f (h i) n ^ (d i : ℕ)) 0 := by
    intro d
    by_cases ho : ∃ i, d i = 1
    · obtain ⟨i, hi⟩ := ho
      simpa only [mul_zero] using
        HasMean.const_mul_seq (shift_monomial_odd oddMoments h hh f d i hi) (Δ d)
    · have hΔ : Δ d = 0 := by
        simp [Δ, show ∀ i, d i ≠ 1 from fun i hi => ho ⟨i, hi⟩]
      simp only [hΔ, zero_mul]
      exact HasMean.zero_seq
  have hsum := HasMean.finset_sum_seq Finset.univ _ (fun _ => 0) (fun d _ => hzero d)
  simp only [Finset.sum_const_zero] at hsum
  have hm := HasMean.add_seq hsum heven
  rw [zero_add] at hm
  apply HasMean.congr_seq hm
  intro n
  simp only [Fintype.prod_sum, ← Finset.prod_mul_distrib, Δ, sub_mul, Finset.sum_sub_distrib,
    sub_add_cancel]

private theorem shift_badResidues_card {k : ℕ} (h : Fin k → ℤ) (I : Finset (Fin k))
    (p : ℕ) (hp : p.Prime) :
    (badResidues (I.image fun i => shiftForm (h i)) p).card =
      (I.image fun i => (h i : ZMod (p ^ 2))).card := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hmem (n : ℕ) :
      n ∈ badResidues (I.image fun i => shiftForm (h i)) p ↔
      n < p ^ 2 ∧ -(n : ZMod (p ^ 2)) ∈ I.image (fun i => (h i : ZMod (p ^ 2))) := by
    simp only [badResidues, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hn, F, ⟨i, hi, rfl⟩, hd⟩
      refine ⟨hn, i, hi, ?_⟩
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd
        ((n : ℤ) + h i) (p ^ 2)).mpr (by
          simpa [AffineForm.eval, shiftForm] using hd)
      simp only [Int.cast_add, Int.cast_natCast] at hzero
      exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    · rintro ⟨hn, i, hi, hi'⟩
      refine ⟨hn, _, ⟨i, hi, rfl⟩, ?_⟩
      have hz : (((n : ℤ) + h i : ℤ) : ZMod (p ^ 2)) = 0 := by simp [hi']
      simpa [AffineForm.eval, shiftForm] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  apply Finset.card_bij (fun (n : ℕ) _ => -(n : ZMod (p ^ 2)))
  · exact fun n hn => ((hmem n).1 hn).2
  · intro n hn m hm heq
    have heq' := congrArg ZMod.val (neg_injective heq)
    simpa only [ZMod.val_natCast_of_lt ((hmem n).1 hn).1,
      ZMod.val_natCast_of_lt ((hmem m).1 hm).1] using heq'
  · intro r hr
    refine ⟨(-r).val, (hmem _).2 ⟨ZMod.val_lt _, ?_⟩, ?_⟩
    · simpa using hr
    · simp

private theorem shift_squarefree_mean {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h)
    (I : Finset (Fin k)) :
    HasMean (fun n => ∏ i ∈ I, shifted .moebius (h i) n ^ 2) (shiftEuler h I) := by
  let J := I.image (fun i => shiftForm (h i))
  have hJ : ∀ L ∈ J, L.IsPrimitive := by
    intro L hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
    exact shift_primitive (h i)
  have hbase : densityBase (fun _ => 1) J 1 = 1 := by
    have he : prefixIndices 1 = {1} := by
      ext n
      rw [mem_prefixIndices, Finset.mem_singleton]
      norm_cast
      omega
    simp [densityBase, prefixAverage, sieveWeight, he]
  have hmean : densityMean (fun _ => 1) J 1 = shiftEuler h I := by
    rw [densityMean, hbase, one_mul]
    unfold shiftEuler
    congr 1
    congr 1
    funext p
    by_cases hp : p.Prime
    · simp [eulerFactor, hp, hp.ne_one, localFactor, J, shift_badResidues_card h I p hp]
    · simp [eulerFactor, hp]
  have hm : HasMean (squarefreeWeight (fun _ => 1) J)
      (densityMean (fun _ => 1) J 1) :=
    (SquarefreeDensity.squarefreeMean (fun _ => 1) J 1 Nat.one_pos (fun _ _ => rfl) hJ).2
  rw [hmean] at hm
  apply HasMean.congr_seq hm
  intro n
  simp only [squarefreeWeight, one_mul, J]
  rw [Finset.prod_image (fun a _ b _ hab => hh (shift_injective hab))]
  rfl

private theorem shift_pattern_polynomial {k : ℕ} (h : Fin k → ℤ) (f : ClassicalFactor)
    (z : Fin k → Fin 3) (n : ℕ) :
    (∏ i, ∑ d : Fin 3, indicatorCoeff (z i) d * shifted f (h i) n ^ (d : ℕ)) =
      (if ∀ i, shifted f (h i) n = indicatorValue (z i) then 1 else 0) := by
  have hpoly i := indicator_polynomial (z i) _ (classical_value f ((shiftForm (h i)).eval n))
  change (∏ i, ∑ d : Fin 3, indicatorCoeff (z i) d *
    zeroExtend f.sequence ((shiftForm (h i)).eval n) ^ (d : ℕ)) = _
  simp only [hpoly]
  change (∏ i, if shifted f (h i) n = indicatorValue (z i) then (1 : ℂ) else 0) = _
  by_cases hp : ∀ i, shifted f (h i) n = indicatorValue (z i)
  · simp [hp]
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
    exact (ite_eq_right (fun hh => hi (hh i))).symm

private def signIndex (s : Bool) : Fin 3 := if s then 1 else 2

private theorem signIndex_value (s : Bool) : indicatorValue (signIndex s) = sign s := by
  cases s <;> rfl

private theorem even_indicator (s : Bool) (x : ℂ) :
    (∑ d : Fin 3, (if d = 1 then 0 else indicatorCoeff (signIndex s) d) *
      x ^ (d : ℕ)) = (2 : ℂ)⁻¹ * x ^ 2 := by
  cases s <;> norm_num [Fin.sum_univ_three, indicatorCoeff, signIndex, one_div]

private theorem even_zero_indicator (x : ℂ) :
    (∑ d : Fin 3, (if d = 1 then 0 else indicatorCoeff 0 d) *
      x ^ (d : ℕ)) = 1 - x ^ 2 := by
  norm_num [Fin.sum_univ_three, indicatorCoeff]
  ring

private theorem shift_liouville_squares {k : ℕ} (h : Fin k → ℤ) :
    HasMean (fun n => ∏ i, shifted .liouville (h i) n ^ 2) 1 := by
  let L : Fin k → AffineForm := fun i => shiftForm (h i)
  have hd i : (L i).content = 1 := shift_primitive (h i)
  have he P (_ : P ∈ primitiveGroups L) : Even (groupedExponent L (fun _ => 2) P) := by
    simp [groupedExponent, even_two]
  have hm := SquarefreeDensity.evenAffineMean L (fun _ => .liouville) (fun _ => 2)
    (fun _ => 1) 1 one_periodic Nat.one_pos (fun _ _ => rfl)
    (fun i => by rw [hd]) (fun _ => by decide) he
  have hind : prefixIndices 1 = {1} := by
    ext n
    rw [mem_prefixIndices, Finset.mem_singleton]
    norm_cast
    omega
  have hj : moebiusGroups L (fun _ => .liouville) = ∅ := by simp [moebiusGroups]
  have hf : eulerFactor ∅ 1 = fun _ => 1 := by
    funext p
    simp [eulerFactor, localFactor, badResidues]
  simpa [HasMean, shifted, L, contentCoefficient, contentWeight,
    ClassicalFactor.sequence, hd, LocalUniformity.Arith.liouville_one, hj,
    densityMean, densityBase, prefixAverage, sieveWeight, hf, hind] using hm

theorem liouvilleFrequency_conditional
    (oddMoments : AffineMomentsSpec.oddAffineMomentsStatement.{0}) :
    liouvilleFrequencyStatement := by
  intro k h hh σ
  let z := fun i => signIndex (σ i)
  have he : HasMean (fun n => ∏ i, ∑ d : Fin 3,
      (if d = 1 then 0 else indicatorCoeff (z i) d) * shifted .liouville (h i) n ^ (d : ℕ))
      ((2 : ℂ)⁻¹ ^ k) := by
    simp only [z, even_indicator, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    simpa only [mul_one] using HasMean.const_mul_seq (shift_liouville_squares h) ((2 : ℂ)⁻¹ ^ k)
  apply HasMean.congr_seq (shift_polynomial_even oddMoments h hh .liouville (fun i => indicatorCoeff (z i)) _ he)
  intro n
  simpa only [z, signIndex_value] using shift_pattern_polynomial h .liouville z n

private theorem inclusion_exclusion {k : ℕ} (A : Finset (Fin k)) (x : Fin k → ℂ) :
    (∏ i ∈ A, x i) * (∏ i ∈ Finset.univ \ A, (1 - x i)) =
      ∑ I ∈ Finset.univ.powerset.filter (fun I => A ⊆ I),
        (-1 : ℂ) ^ (I.card - A.card) * ∏ i ∈ I, x i := by
  rw [Finset.prod_sub, Finset.mul_sum]
  simp only [Finset.prod_const_one, mul_one]
  refine Finset.sum_bij' (fun K _ => A ∪ K) (fun I _ => I \ A) ?_ ?_ ?_ ?_ ?_
  · intro K _
    simp [Finset.subset_union_left]
  · intro I hI
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left A (Finset.subset_univ I))
  · intro K hK
    have hdisj : Disjoint K A := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hK)
      Finset.sdiff_disjoint
    rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.empty_union,
      Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]
  · intro I hI
    exact Finset.union_sdiff_of_subset ((Finset.mem_filter.mp hI).2)
  · intro K hK
    have hdisj : Disjoint A K := (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hK)
      Finset.sdiff_disjoint).symm
    rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left, Finset.prod_union hdisj]
    ring

theorem moebiusFrequency_conditional
    (oddMoments : AffineMomentsSpec.oddAffineMomentsStatement.{0}) :
    moebiusFrequencyStatement := by
  intro k h hh A σ
  let z : Fin k → Fin 3 := fun i => if i ∈ A then signIndex (σ i) else 0
  let S := Finset.univ.powerset.filter (fun I : Finset (Fin k) => A ⊆ I)
  let x := fun i n => shifted .moebius (h i) n ^ 2
  have hsum := HasMean.finset_sum_seq S
    (fun I n => (-1 : ℂ) ^ (I.card - A.card) * ∏ i ∈ I, x i n)
    (fun I => (-1 : ℂ) ^ (I.card - A.card) * shiftEuler h I)
    (fun I _ => HasMean.const_mul_seq (shift_squarefree_mean h hh I) _)
  have he : HasMean (fun n => ∏ i, ∑ d : Fin 3,
      (if d = 1 then 0 else indicatorCoeff (z i) d) * shifted .moebius (h i) n ^ (d : ℕ))
      (((2 : ℂ)⁻¹ ^ A.card) * ∑ I ∈ S,
        (-1 : ℂ) ^ (I.card - A.card) * shiftEuler h I) := by
    apply HasMean.congr_seq (HasMean.const_mul_seq hsum ((2 : ℂ)⁻¹ ^ A.card))
    intro n
    have hf (i : Fin k) :
        (∑ d : Fin 3, (if d = 1 then 0 else indicatorCoeff (z i) d) *
          shifted .moebius (h i) n ^ (d : ℕ)) =
        if i ∈ A then (2 : ℂ)⁻¹ * x i n else 1 - x i n := by
      by_cases hi : i ∈ A
      · simp only [z, ite_eq_left hi, even_indicator, x]
      · simp only [z, ite_eq_right hi, even_zero_indicator, x]
    simp_rw [hf]
    have hA : Finset.univ.filter (fun i => i ∈ A) = A := by ext; simp
    rw [Finset.prod_ite, hA, ← Finset.sdiff_eq_filter,
      Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    rw [inclusion_exclusion A (fun i => x i n)]
  apply HasMean.congr_seq (shift_polynomial_even oddMoments h hh .moebius (fun i => indicatorCoeff (z i)) _ he)
  intro n
  rw [shift_pattern_polynomial]
  have hz (i : Fin k) : indicatorValue (z i) = if i ∈ A then sign (σ i) else 0 := by
    by_cases hi : i ∈ A
    · simp only [z, ite_eq_left hi, signIndex_value]
    · simp only [z, ite_eq_right hi]
      rfl
  simp only [hz]

end
end OrdinaryV89.SignPatterns

universe v8_closure_7aef08fd3eb53da8_u0
theorem _root_.«OrdinaryV89».«SignPatterns».«affineMoments» : _root_.«OrdinaryV89».«SignPatternsSpec».«affineMomentsStatement».{v8_closure_7aef08fd3eb53da8_u0} :=
  @_root_.«OrdinaryV89».«SignPatterns».«affineMoments_conditional».{v8_closure_7aef08fd3eb53da8_u0} (@_root_.«OrdinaryV89».«AffineMoments».«oddAffineMoments».{v8_closure_7aef08fd3eb53da8_u0})
theorem _root_.«OrdinaryV89».«SignPatterns».«jointAffineLaws» : _root_.«OrdinaryV89».«SignPatternsSpec».«jointAffineLawsStatement» :=
  @_root_.«OrdinaryV89».«SignPatterns».«jointAffineLaws_conditional» (@_root_.«OrdinaryV89».«AffineMoments».«oddAffineMoments».{0})
theorem _root_.«OrdinaryV89».«SignPatterns».«liouvilleFrequency» : _root_.«OrdinaryV89».«SignPatternsSpec».«liouvilleFrequencyStatement» :=
  @_root_.«OrdinaryV89».«SignPatterns».«liouvilleFrequency_conditional» (@_root_.«OrdinaryV89».«AffineMoments».«oddAffineMoments».{0})
theorem _root_.«OrdinaryV89».«SignPatterns».«moebiusFrequency» : _root_.«OrdinaryV89».«SignPatternsSpec».«moebiusFrequencyStatement» :=
  @_root_.«OrdinaryV89».«SignPatterns».«moebiusFrequency_conditional» (@_root_.«OrdinaryV89».«AffineMoments».«oddAffineMoments».{0})
