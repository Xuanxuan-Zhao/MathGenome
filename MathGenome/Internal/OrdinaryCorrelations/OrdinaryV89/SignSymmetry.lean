import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SignSymmetry
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SingleSign
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Prediction
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.MeasureTheory.Measure.Prokhorov
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators ENNReal symmDiff

namespace OrdinaryV89.SignSymmetry

open SingleSignSpec SignSymmetrySpec

noncomputable section

universe u

open private continuous_negative continuous_positivePoint zeroExtend_cast_re compactK
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SingleSign
open private partitionSeminorm nullRows piecewise_eq_sum_norm from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PiecePrediction
open private punit_zeroEntropy from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle
open private singleIntervalPartition from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrbitWords
open private piecewisePrediction_to_p from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Prediction

local instance : CompactSpace ↥K := compactK
local instance : CompactSpace Magnitude := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : CompactSpace SignedUnit := isCompact_iff_compactSpace.mp isCompact_Icc

private theorem negative_negative (x : SignedUnit) : negative (negative x) = x :=
  Subtype.ext (neg_neg x.val)

private def flip {r : ℕ} (s : Finset (Fin r)) (x : SignVector r) : SignVector r :=
  fun i => if i ∈ s then negative (x i) else x i

private theorem continuous_flip {r : ℕ} (s : Finset (Fin r)) : Continuous (flip s) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ s
  · simpa [flip, hi, Function.comp_def] using continuous_negative.comp (continuous_apply i)
  · simpa [flip, hi, Function.comp_def] using (continuous_apply (A := fun _ : Fin r => SignedUnit) i)

private theorem flip_insert {r : ℕ} {s : Finset (Fin r)} {i : Fin r}
    (hi : i ∉ s) (x : SignVector r) :
    flip (insert i s) x = flip s (flip {i} x) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, hji]

private theorem continuous_magnitude {r : ℕ} : Continuous (magnitude (r := r)) :=
  continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).abs.subtype_mk _

private theorem continuous_assignSigns {r : ℕ} (s : Finset (Fin r)) :
    Continuous (assignSigns s) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ s
  · simpa [assignSigns, hi, Function.comp_def] using
      continuous_negative.comp (continuous_positivePoint.comp (continuous_apply i))
  · simpa [assignSigns, hi, Function.comp_def] using continuous_positivePoint.comp (continuous_apply i)

private theorem sign_sum_eq {r : ℕ} {D : Type*} (f : SignVector r → D)
    [AddCommMonoid D] (x : SignVector r) :
    (∑ s ∈ (Finset.univ : Finset (Fin r)).powerset, f (flip s x)) =
      ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset, f (assignSigns s (magnitude x)) := by
  classical
  let negs : Finset (Fin r) := Finset.univ.filter fun i => (x i).val < 0
  have hn (i : Fin r) : i ∈ negs ↔ (x i).val < 0 := by simp [negs]
  have hsign (s : Finset (Fin r)) : flip s x = assignSigns (s ∆ negs) (magnitude x) := by
    funext i
    apply Subtype.ext
    by_cases hs : i ∈ s
    · by_cases hx : (x i).val < 0
      · simp [flip, assignSigns, magnitude, positivePoint, negative, Finset.mem_symmDiff,
          hs, hn, hx, abs_of_neg hx]
      · simp [flip, assignSigns, magnitude, positivePoint, negative, Finset.mem_symmDiff,
          hs, hn, hx, abs_of_nonneg (le_of_not_gt hx)]
    · by_cases hx : (x i).val < 0
      · simp [flip, assignSigns, magnitude, positivePoint, negative, Finset.mem_symmDiff,
          hs, hn, hx, abs_of_neg hx]
      · simp [flip, assignSigns, magnitude, positivePoint, Finset.mem_symmDiff,
          hs, hn, hx, abs_of_nonneg (le_of_not_gt hx)]
  simp_rw [hsign]
  refine Finset.sum_bij' (fun s _ => s ∆ negs) (fun s _ => s ∆ negs) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro s _
    ext i
    simp only [Finset.mem_symmDiff]
    tauto
  · intro s _
    ext i
    simp only [Finset.mem_symmDiff]
    tauto
  · simp

private def partialAverage {r : ℕ} {W : Type*} [TopologicalSpace W]
    (s : Finset (Fin r)) (F : C(SignVector r × W, ℂ)) : C(SignVector r × W, ℂ) :=
  ⟨fun p => (∑ t ∈ s.powerset, F (flip t p.1, p.2)) / 2 ^ s.card,
    (continuous_finsetSum _ fun t _ => F.continuous.comp
      (((continuous_flip t).comp continuous_fst).prodMk continuous_snd)).div_const _⟩

private theorem partialAverage_insert {r : ℕ} {W : Type*} [TopologicalSpace W]
    {s : Finset (Fin r)} {i : Fin r} (hi : i ∉ s)
    (F : C(SignVector r × W, ℂ)) (p : SignVector r × W) :
    partialAverage (insert i s) F p =
      (partialAverage s F p + partialAverage s F (flip {i} p.1, p.2)) / 2 := by
  change (∑ t ∈ (insert i s).powerset, F (flip t p.1, p.2)) / (2 : ℂ) ^ (insert i s).card = _
  rw [Finset.sum_powerset_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
  have hsum :
      (∑ t ∈ s.powerset, F (flip (insert i t) p.1, p.2)) =
        ∑ t ∈ s.powerset, F (flip t (flip {i} p.1), p.2) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [flip_insert (fun ht' => hi (Finset.mem_powerset.mp ht ht'))]
  rw [hsum]
  change _ = (_ / (2 : ℂ) ^ s.card + _ / (2 : ℂ) ^ s.card) / 2
  rw [← add_div, div_div]

private def diskToSigned (z : ↥K) : SignedUnit :=
  ⟨z.val.re, abs_le.mp ((Complex.abs_re_le_norm z.val).trans z.property)⟩

private theorem continuous_diskToSigned : Continuous diskToSigned :=
  (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _

open Classical in
/-- Encode a zero observation as a normalized constant for prediction. -/
private def predictionFactor (b : ArithmeticSequence) : ArithmeticSequence :=
  if ZeroOnPositive b then fun _ => 1 else b

private theorem predictionFactor_oneBounded {b : ArithmeticSequence} (hb : OneBounded b) :
    OneBounded (predictionFactor b) := by
  classical
  by_cases h : ZeroOnPositive b
  · intro n hn
    simp [predictionFactor, h]
  · simpa [predictionFactor, h] using hb

private theorem predictionFactor_multiplicative {b : ArithmeticSequence}
    (hb : Multiplicative b ∨ ZeroOnPositive b) : Multiplicative (predictionFactor b) := by
  classical
  by_cases h : ZeroOnPositive b
  · simp [predictionFactor, h, Multiplicative, LocalUniformity.CoprimeMultiplicative]
  · simpa [predictionFactor, h] using hb.resolve_right h

open Classical in
private def restoreObservation (b : ArithmeticSequence) (z : ↥K) : ↥K :=
  if ZeroOnPositive b then ⟨0, by simp [K]⟩ else z

private theorem continuous_restoreObservation (b : ArithmeticSequence) :
    Continuous (restoreObservation b) := by
  classical
  change Continuous (fun z : ↥K => if ZeroOnPositive b then ⟨0, by simp [K]⟩ else z)
  by_cases h : ZeroOnPositive b
  · simpa only [ite_eq_left h] using
      (continuous_const : Continuous (fun _ : ↥K => (⟨0, by simp [K]⟩ : ↥K)))
  · simpa only [ite_eq_right h] using (show Continuous (fun z : ↥K => z) from continuous_id)

private theorem restoreObservation_val (b : ArithmeticSequence) (t : ℤ)
    (z : ↥K) (hz : z.val = zeroExtend (predictionFactor b) t) :
    (restoreObservation b z).val = zeroExtend b t := by
  classical
  by_cases h : ZeroOnPositive b
  · simp [restoreObservation, h, zeroExtend_of_zeroOnPositive b h]
  · simpa [restoreObservation, predictionFactor, h] using hz

private theorem oneCoordinate {r k : ℕ} (B : AffineObservations r)
    (hr : RealTargets B) (hB : Function.Injective (fun i => (B.forms i).ratio))
    (hE : ∀ i, E (B.factors i)) (Z : AffineObservations k)
    (hZ : ∀ i j, (B.forms i).ratio ≠ (Z.forms j).ratio)
    (i : Fin r) (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (hz : LocalUniformity.HasZeroOrbitBallEntropy T)
    (F : C(SignVector r × ((Fin k → ↥K) × Y), ℂ))
    (a : ArithmeticSequence) (ha : BoundedPeriodic a)
    (P : (N : ℕ) → IntervalPartition N) (hP : SublinearPartitionCount P) :
    Tendsto (fun N => piecewiseAverage T a (fun n y =>
      F (targetPoint B n, Z.point n, y) -
        (F (targetPoint B n, Z.point n, y) + F (flip {i} (targetPoint B n), Z.point n, y)) / 2)
      (P N)) atTop (𝓝 0) := by
  classical
  by_cases hi0 : ZeroOnPositive (B.factors i)
  · have hflip (n : ℤ) : flip {i} (targetPoint B n) = targetPoint B n := by
      funext j
      by_cases hj : j = i
      · subst j
        apply Subtype.ext
        simp [flip, targetPoint, signedPoint, negative, zeroExtend_of_zeroOnPositive _ hi0]
      · simp [flip, hj]
    have hrow (n : ℕ) (y : Y) :
        F (targetPoint B n, Z.point n, y) -
          (F (targetPoint B n, Z.point n, y) +
            F (flip {i} (targetPoint B n), Z.point n, y)) / 2 = 0 := by
      rw [hflip]
      ring
    simp [hrow, piecewiseAverage]
  let J := {j : Fin r // j ≠ i} ⊕ Fin k
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let forms : J → AffineForm := Sum.elim (fun j => B.forms j.val) Z.forms
  let factors : J → ArithmeticSequence := Sum.elim (fun j => B.factors j.val) Z.factors
  let A : ExternalObservations (Fintype.card J) :=
    ⟨forms ∘ e.symm, fun j => predictionFactor (factors (e.symm j)),
      fun j => predictionFactor_oneBounded (by
        cases e.symm j with
        | inl j => exact B.oneBounded j.val
        | inr j => exact Z.oneBounded j),
      fun j => predictionFactor_multiplicative (by
        cases e.symm j with
        | inl j => exact B.admissible j.val
        | inr j => exact Z.admissible j)⟩
  have hA (j : Fin (Fintype.card J)) : (B.forms i).ratio ≠ (A.forms j).ratio := by
    change _ ≠ (forms (e.symm j)).ratio
    cases e.symm j with
    | inl j => exact fun h => j.property (hB h).symm
    | inr j => exact hZ i j
  let fill (x : SignedUnit) (z : Fin (Fintype.card J) → ↥K) : SignVector r :=
    fun j => if h : j = i then x else
      diskToSigned (restoreObservation (B.factors j) (z (e (Sum.inl ⟨j, h⟩))))
  let observations (z : Fin (Fintype.card J) → ↥K) : Fin k → ↥K :=
    fun j => restoreObservation (Z.factors j) (z (e (Sum.inr j)))
  let test : C(SignedUnit × ((Fin (Fintype.card J) → ↥K) × Y), ℂ) :=
    ⟨fun p => F (fill p.1 p.2.1, observations p.2.1, p.2.2),
      F.continuous.comp ((continuous_pi fun j => by
        by_cases h : j = i
        · simpa [fill, h] using (continuous_fst : Continuous fun p :
            SignedUnit × ((Fin (Fintype.card J) → ↥K) × Y) => p.1)
        · simpa [fill, h, Function.comp_def] using continuous_diskToSigned.comp
            ((continuous_restoreObservation (B.factors j)).comp
              ((continuous_apply (e (Sum.inl ⟨j, h⟩))).comp
                (continuous_fst.comp continuous_snd)))).prodMk
        ((continuous_pi fun j => (continuous_restoreObservation (Z.factors j)).comp
          ((continuous_apply (e (Sum.inr j))).comp
            (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)))⟩
  have hobs (n : ℤ) (j : Fin k) : observations (A.point n) j = Z.point n j := by
    apply Subtype.ext
    change (restoreObservation (Z.factors j) (A.point n (e (Sum.inr j)))).val = _
    apply restoreObservation_val (Z.factors j) ((Z.forms j).eval n)
    simp [ExternalObservations.point, A, forms, factors]
  have hfill (n : ℤ) (x : SignedUnit) :
      fill x (A.point n) = Function.update (targetPoint B n) i x := by
    funext j
    by_cases h : j = i
    · subst j
      simp [fill]
    · simp only [fill, dite_eq_right h, Function.update_of_ne h]
      apply Subtype.ext
      change (restoreObservation (B.factors j) (A.point n (e (Sum.inl ⟨j, h⟩)))).val.re = _
      exact congrArg Complex.re (restoreObservation_val (B.factors j) ((B.forms j).eval n)
        (A.point n (e (Sum.inl ⟨j, h⟩))) (by simp [ExternalObservations.point, A, forms, factors]))
  have htest (n : ℤ) (y : Y) (x : SignedUnit) :
      test (x, A.point n, y) = F (Function.update (targetPoint B n) i x, Z.point n, y) := by
    change F (fill x (A.point n), _, y) = _
    rw [hfill]
    rw [show observations (A.point n) = Z.point n from funext (hobs n)]
  have hupdate (n : ℤ) :
      Function.update (targetPoint B n) i (negative (targetPoint B n i)) =
        flip {i} (targetPoint B n) := by
    funext j
    by_cases h : j = i <;> simp [flip, Function.update, h]
  have hpoint (n : ℤ) :
      (positivePoint (magnitudePoint (B.factors i) (B.oneBounded i) ((B.forms i).eval n))).val =
        |(targetPoint B n i).val| := by
    change ‖zeroExtend (B.factors i) ((B.forms i).eval n)‖ = _
    rw [← zeroExtend_cast_re (hr i) ((B.forms i).eval n), Complex.norm_real, Real.norm_eq_abs]
    rfl
  have ht := SingleSign.signSymmetry.{u} (B.factors i) (B.oneBounded i)
    ((B.admissible i).resolve_right hi0) (hE i) (hr i) _ A (B.forms i) hA Y T hT hz test a ha P hP
  simp only [htest] at ht
  have heq (n : ℕ) (y : Y) :
      let x := targetPoint B n
      let m := positivePoint (magnitudePoint (B.factors i) (B.oneBounded i) ((B.forms i).eval n))
      F (Function.update x i (x i), Z.point n, y) -
        (F (Function.update x i m, Z.point n, y) +
          F (Function.update x i (negative m), Z.point n, y)) / 2 =
      F (x, Z.point n, y) -
        (F (x, Z.point n, y) + F (flip {i} x, Z.point n, y)) / 2 := by
    dsimp only
    rw [Function.update_eq_self, ← hupdate]
    rcases le_or_gt 0 (targetPoint B n i).val with h | h
    · have hm := Subtype.ext ((hpoint n).trans (abs_of_nonneg h))
      rw [hm, Function.update_eq_self]
    · have hm : positivePoint (magnitudePoint (B.factors i) (B.oneBounded i)
          ((B.forms i).eval n)) = negative (targetPoint B n i) :=
        Subtype.ext ((hpoint n).trans (abs_of_neg h))
      rw [hm, negative_negative, Function.update_eq_self, add_comm]
  have hfirst (n : ℕ) : signedPoint (B.factors i) (B.oneBounded i) ((B.forms i).eval n) =
      targetPoint B n i := rfl
  simpa only [hfirst, heq] using ht

theorem independentSigns : independentSignsStatement.{u} := by
  intro r B hr hB hE k Z hZ Y _ _ _ T hT hz F a ha P hP
  let rows (G : C(SignVector r × ((Fin k → ↥K) × Y), ℂ)) : ℕ → C(Y, ℂ) :=
    fun n => ⟨fun y => G (targetPoint B n, Z.point n, y), G.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
  have step (s : Finset (Fin r)) :
      rows F - rows (partialAverage s F) ∈ nullRows T hT a P := by
    induction s using Finset.induction_on with
    | empty =>
      have h : rows (partialAverage ∅ F) = rows F := by
        ext n y
        have hf (x : SignVector r) : flip ∅ x = x := funext fun j => by simp [flip]
        simp [rows, partialAverage, hf]
      rw [h, sub_self]
      exact (nullRows T hT a P).zero_mem
    | insert i s hi ih =>
      have hc := oneCoordinate B hr hB hE Z hZ i Y T hT hz (partialAverage s F) a ha P hP
      let D : ℕ → C(Y, ℂ) := fun n => ⟨fun y =>
        partialAverage s F (targetPoint B n, Z.point n, y) -
          (partialAverage s F (targetPoint B n, Z.point n, y) +
            partialAverage s F (flip {i} (targetPoint B n), Z.point n, y)) / 2,
        by fun_prop⟩
      have hD : D ∈ nullRows T hT a P := by
        change Tendsto (fun N => partitionSeminorm T hT a (P N) D) atTop (𝓝 0)
        change Tendsto (fun N => piecewiseAverage T a (fun n y => D n y) (P N)) atTop (𝓝 0) at hc
        simpa only [piecewise_eq_sum_norm T hT a D, partitionSeminorm] using hc
      have h := (nullRows T hT a P).add_mem ih hD
      convert h using 1
      ext n y
      change F _ - partialAverage (insert i s) F _ = (F _ - partialAverage s F _) + D n y
      rw [partialAverage_insert hi]
      dsimp [D]
      ring
  let G := rows F - rows (partialAverage Finset.univ F)
  have hG : Tendsto (fun N => partitionSeminorm T hT a (P N) G) atTop (𝓝 0) := step _
  have hG' : Tendsto (fun N => piecewiseAverage T a (fun n y => G n y) (P N)) atTop (𝓝 0) := by
    simpa only [piecewise_eq_sum_norm T hT a G, partitionSeminorm] using hG
  have hrow (n : ℕ) (y : Y) : G n y =
      F (targetPoint B n, Z.point n, y) -
        (∑ s ∈ (Finset.univ : Finset (Fin r)).powerset,
          F (assignSigns s (magnitude (targetPoint B n)), Z.point n, y)) / (2 : ℂ) ^ r := by
    change F _ - (∑ s ∈ (Finset.univ : Finset (Fin r)).powerset,
      F (flip s (targetPoint B n), Z.point n, y)) /
        (2 : ℂ) ^ (Finset.univ : Finset (Fin r)).card = _
    rw [Finset.card_univ, Fintype.card_fin, sign_sum_eq (fun x => F (x, Z.point n, y))]
  simpa only [hrow] using hG'

theorem singleTargetConverse : singleTargetConverseStatement.{u} := by
  intro B hr h
  let b := B.factors 0
  by_cases hzero : ZeroOnPositive b
  · exact (zeroPrediction.{u} b hzero).1
  apply (continuousPrediction.{u} b (B.oneBounded 0)
    ((B.admissible 0).resolve_right hzero)).1.mpr
  apply piecewisePrediction_to_p
  intro k Z L hZ Y _ _ _ T hT hz F a ha P hP
  let test : C(SignVector 1 × ((Fin k → ↥K) × Y), ℂ) :=
    ⟨fun p => ((p.1 0).val : ℂ) * F p.2, by
      exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
        ((continuous_apply (0 : Fin 1)).comp continuous_fst))).mul (F.continuous.comp continuous_snd)⟩
  have havg (x : SignVector 1) (z : (Fin k → ↥K) × Y) :
      (∑ s ∈ (Finset.univ : Finset (Fin 1)).powerset,
        test (assignSigns s (magnitude x), z)) = 0 := by
    have hu : (Finset.univ : Finset (Fin 1)) = insert 0 ∅ := by
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
    rw [hu, Finset.sum_powerset_insert (by simp)]
    simp [test, assignSigns, negative, positivePoint, magnitude]
  have ht := h L k (AffineObservations.ofExternal Z) (fun _ j => hZ j) Y T hT hz test a ha P hP
  have hobs (n : ℤ) : (AffineObservations.ofExternal Z).point n = Z.point n := rfl
  simp only [hobs] at ht
  have heq (n : ℕ) (y : Y) :
      test (targetPoint { B with forms := fun _ => L } n, Z.point n, y) = zeroExtend b (L.eval n) * F (Z.point n, y) := by
    change (((zeroExtend b (L.eval n)).re : ℝ) : ℂ) * _ = _
    rw [zeroExtend_cast_re (hr 0)]
  simpa only [havg, zero_div, sub_zero, heq] using ht

private def signedAverage {r : ℕ} {W : Type*} [TopologicalSpace W]
    (F : C(SignVector r × W, ℂ)) : C(SignVector r × W, ℂ) :=
  ⟨fun p => (∑ s ∈ (Finset.univ : Finset (Fin r)).powerset,
      F (assignSigns s (magnitude p.1), p.2)) / (2 : ℂ) ^ r,
    (continuous_finsetSum _ fun s _ => F.continuous.comp
      (((continuous_assignSigns s).comp (continuous_magnitude.comp continuous_fst)).prodMk
        continuous_snd)).div_const _⟩

private theorem sign_orbit_mean {r k : ℕ} (B : AffineObservations r)
    (hr : RealTargets B) (hB : Function.Injective (fun i => (B.forms i).ratio))
    (hE : ∀ i, E (B.factors i)) (Z : AffineObservations k)
    (hZ : ∀ i j, (B.forms i).ratio ≠ (Z.forms j).ratio)
    (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (hz : LocalUniformity.HasZeroOrbitBallEntropy T)
    (y : Y) (F : C(SignVector r × ((Fin k → ↥K) × Y), ℂ)) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ LocalUniformity.initialSegment N,
        ((F - signedAverage F) (targetPoint B n, Z.point n, (T^[n]) y))) / (N : ℂ))
      atTop (𝓝 0) := by
  let a : ArithmeticSequence := fun _ => 1
  have ha : BoundedPeriodic a :=
    ⟨⟨1, zero_le_one, by simp [a]⟩, 1, Nat.one_pos, by simp [a]⟩
  have hP : SublinearPartitionCount singleIntervalPartition := by
    refine (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).congr ?_
    intro N
    cases N <;> simp [singleIntervalPartition]
  let G : ℕ → C(Y, ℂ) := fun n =>
    ⟨fun z => (F - signedAverage F) (targetPoint B n, Z.point n, z),
      (F - signedAverage F).continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
  have ht : Tendsto (fun N => piecewiseAverage T a (fun n y => G n y)
      (singleIntervalPartition N)) atTop (𝓝 0) :=
    independentSigns.{u} r B hr hB hE k Z hZ Y T hT hz F a ha _ hP
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp only [Complex.norm_div, Complex.norm_natCast, piecewiseAverage, singleIntervalPartition,
    Finset.sum_singleton, a, one_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hterm (n : ℕ) (hn : n ∈ LocalUniformity.initialSegment (N + 1)) :
      (T^[n - 1]) (T y) = (T^[n]) y := by
    have hn' : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    conv_rhs => rw [← Nat.sub_add_cancel hn', Function.iterate_succ_apply]
  have hrow : BddAbove (Set.range fun z : Y =>
      ‖∑ n ∈ (IntegerInterval.indices ⟨1, N + 1, by omega⟩), G n ((T^[n - 1]) z)‖) := by
    apply (isCompact_range _).bddAbove
    exact (continuous_finsetSum _ fun n _ => (G n).continuous.comp (hT.iterate _)).norm
  apply le_trans _ (le_ciSup hrow (T y))
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [hterm n hn]
  rfl

private theorem integral_empiricalLaw {Ω D : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    (x : ℕ → Ω) (f : Ω → D) (N : ℕ) :
    (∫ z, f z ∂(empiricalLaw x N : Measure Ω)) =
      ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ n ∈ LocalUniformity.initialSegment (N + 1), f (x n) := by
  change (∫ z, f z ∂(((N + 1 : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ n ∈ LocalUniformity.initialSegment (N + 1), Measure.dirac (x n))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private def signMap {r : ℕ} {W : Type*} [TopologicalSpace W] (s : Finset (Fin r)) :
    C(SignVector r × W, SignVector r × W) :=
  ⟨fun p => (assignSigns s (magnitude p.1), p.2),
    ((continuous_assignSigns s).comp (continuous_magnitude.comp continuous_fst)).prodMk
      continuous_snd⟩

theorem empiricalSignLaw : empiricalSignLawStatement.{u} := by
  intro r B hr hB hE k Z hZ Y _ _ _ _ _ T hT hz y μ l _ hl hμ
  let Ω := SignVector r × ((Fin k → ↥K) × Y)
  let x (n : ℕ) : Ω := (targetPoint B n, Z.point n, (T^[n]) y)
  let signs := (Finset.univ : Finset (Fin r)).powerset
  let νs (s : Finset (Fin r)) : Measure Ω := Measure.map (signMap s) (μ : Measure Ω)
  let ν : Measure Ω := ((2 : ℝ≥0∞) ^ r)⁻¹ • ∑ s ∈ signs, νs s
  change (μ : Measure Ω) = ν
  have (s : Finset (Fin r)) : IsFiniteMeasure (νs s) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ν := Measure.smul_finite _ (by simp)
  let ν' : FiniteMeasure Ω := ⟨ν, inferInstance⟩
  suffices h : μ.toFiniteMeasure = ν' from congrArg (fun m : FiniteMeasure Ω => (m : Measure Ω)) h
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let F : C(Ω, ℂ) := ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  let H := signedAverage F
  have ht (G : C(Ω, ℂ)) := ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ
    |>.mp hμ (BoundedContinuousFunction.mkOfCompact G)
  have hdiff := (ht F).sub (ht H)
  have hEq (N : ℕ) :
      (∫ z, F z ∂(empiricalLaw x N : Measure Ω)) - (∫ z, H z ∂(empiricalLaw x N : Measure Ω)) =
        (∑ n ∈ LocalUniformity.initialSegment (N + 1), (F - H) (x n)) / ((N + 1 : ℕ) : ℂ) := by
    simp only [integral_empiricalLaw, ContinuousMap.sub_apply, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]
    rw [← mul_sub, Finset.sum_sub_distrib]
  have hzero := ((sign_orbit_mean B hr hB hE Z hZ Y T hT hz y F).comp
    (tendsto_add_atTop_nat 1)).mono_left hl
  have hi : (∫ z, F z ∂(μ : Measure Ω)) = ∫ z, H z ∂(μ : Measure Ω) := by
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique hdiff (hzero.congr fun N => (hEq N).symm)
  have hmid : (∫ z, H z ∂(μ : Measure Ω)) = ∫ z, F z ∂ν := by
    have hiG (s : Finset (Fin r)) : Integrable (fun z => F (signMap s z)) (μ : Measure Ω) :=
      (F.continuous.comp (signMap s).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hif (s : Finset (Fin r)) : Integrable F (νs s) :=
      F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ z, (∑ s ∈ signs, F (signMap s z)) / (2 : ℂ) ^ r ∂(μ : Measure Ω)) = _
    rw [integral_div, integral_finsetSum signs (fun s _ => hiG s)]
    simp only [ν, integral_smul_measure, integral_finsetSum_measure (fun s _ => hif s)]
    have hm (s : Finset (Fin r)) : (∫ z, F z ∂νs s) =
        ∫ z, F (signMap s z) ∂(μ : Measure Ω) :=
      integral_map (signMap s).continuous.measurable.aemeasurable
        F.continuous.aestronglyMeasurable
    simp_rw [hm]
    simp [Complex.real_smul, ENNReal.toReal_inv, ENNReal.toReal_pow, div_eq_inv_mul]
  change (∫ z, f z ∂(μ : Measure Ω)) = ∫ z, f z ∂ν
  exact Complex.ofReal_injective (by
    simpa only [F, ContinuousMap.coe_mk, integral_complex_ofReal] using hi.trans hmid)

open AffineRadialLossSpec
open private periodic_prefix_limit from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRadialLoss

private theorem weakLimit_of_testLimits {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (laws : ℕ → ProbabilityMeasure Ω)
    (h : ∀ f : BoundedContinuousFunction Ω ℝ, ∃ a : ℝ,
      Tendsto (fun N => ∫ x, f x ∂(laws N : Measure Ω)) atTop (𝓝 a)) :
    ∃ μ : ProbabilityMeasure Ω, Tendsto laws atTop (𝓝 μ) := by
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (Filter.map laws atTop)
  have hc : MapClusterPt μ atTop laws := hμ
  obtain ⟨l, hl, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hc
  refine ⟨μ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_⟩
  obtain ⟨a, ha⟩ := h f
  have heq := tendsto_nhds_unique (ha.mono_left hl)
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f)
  simpa only [← heq] using ha

private theorem magnitude_periodic_approx {r : ℕ} (B : AffineObservations r)
    (hr : RealTargets B) (ε : ℝ) (hε : 0 < ε) :
    ∃ (v : ℕ → Fin r → Magnitude) (q : ℕ), 0 < q ∧ Function.Periodic v q ∧
      ∀ᶠ N : ℕ in atTop,
        radialPrefixAverage (fun n => dist (magnitude (targetPoint B n)) (v n)) N < ε := by
  let η := ε / ((r : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have happ (i : Fin r) : ∃ f : ℕ → ℝ, MagnitudeSpec.RealPeriodicUnitInterval f ∧
      ∀ᶠ N : ℕ in atTop,
        radialPrefixAverage (fun n => |‖zeroExtend (B.factors i) ((B.forms i).eval n)‖ - f n|) N < η := by
    rcases B.admissible i with hm | hzero
    · exact Magnitude.affineApproximation (B.factors i) (B.oneBounded i) hm (B.forms i) η hη
    · refine ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl, zero_le_one⟩, ⟨1, Nat.one_pos, fun _ => rfl⟩⟩, ?_⟩
      exact Eventually.of_forall fun N => by
        simpa [radialPrefixAverage, zeroExtend_of_zeroOnPositive _ hzero] using hη
  choose f hf hmean using happ
  choose q hq hper using fun i => (hf i).2
  let Q := ∏ i, q i
  have hQ : 0 < Q := Finset.prod_pos fun i _ => hq i
  let v (n : ℕ) (i : Fin r) : Magnitude := ⟨f i n, (hf i).1 n⟩
  refine ⟨v, Q, hQ, ?_, ?_⟩
  · intro n
    funext i
    apply Subtype.ext
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
    change f i (n + Q) = f i n
    rw [show Q = q i * d from hd, Nat.mul_comm (q i) d]
    exact (hper i).nat_mul d n
  let err (i : Fin r) (n : ℕ) :=
    |‖zeroExtend (B.factors i) ((B.forms i).eval n)‖ - f i n|
  have hdist (n : ℕ) :
      dist (magnitude (targetPoint B n)) (v n) ≤ ∑ i, err i n := by
    apply (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2
    intro i
    have heq : (magnitude (targetPoint B n) i).val =
        ‖zeroExtend (B.factors i) ((B.forms i).eval n)‖ := by
      rw [← zeroExtend_cast_re (hr i) ((B.forms i).eval n), Complex.norm_real, Real.norm_eq_abs]
      rfl
    change |(magnitude (targetPoint B n) i).val - f i n| ≤ _
    rw [heq]
    exact Finset.single_le_sum (f := fun j => err j n) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  filter_upwards [Filter.eventually_all.mpr hmean] with N hN
  calc
    radialPrefixAverage (fun n => dist (magnitude (targetPoint B n)) (v n)) N ≤
        ∑ i : Fin r, radialPrefixAverage (err i) N := by
      unfold radialPrefixAverage
      rw [← Finset.sum_div, Finset.sum_comm]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => hdist n) (Nat.cast_nonneg N)
    _ ≤ ∑ _i : Fin r, η := Finset.sum_le_sum fun i _ => (hN i).le
    _ < ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [η]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

private theorem periodic_real_mean {f : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hp : Function.Periodic f q) {C : ℝ} (hC : 0 < C) (hf : ∀ n, |f n| ≤ C) :
    ∃ a, Tendsto (radialPrefixAverage f) atTop (𝓝 a) := by
  let g (n : ℕ) := (f n + C) / (2 * C)
  have hg (n : ℕ) : 0 ≤ g n ∧ g n ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hf n)
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have hp' : Function.Periodic g q := fun n => by simp [g, hp n]
  refine ⟨2 * C * radialPrefixAverage g q - C, ?_⟩
  refine (((periodic_prefix_limit hq hp' hg).const_mul (2 * C)).sub
    (tendsto_const_nhds (x := C))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  unfold radialPrefixAverage
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : (2 * C) ≠ 0 := by positivity
  have hg' (n : ℕ) : (2 * C) * g n = f n + C := by
    dsimp [g]
    field_simp
  rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [hg', Finset.sum_add_distrib, add_div]
  simp [LocalUniformity.initialSegment, Nat.card_Icc, hN']

theorem magnitudeLawConvergence : magnitudeLawConvergenceStatement := by
  intro r B hr
  let Ω := Fin r → Magnitude
  let x (n : ℕ) : Ω := magnitude (targetPoint B n)
  apply weakLimit_of_testLimits
  intro f
  have hperiod (ε : ℝ) (hε : 0 < ε) :
      ∃ (a : ℝ), ∀ᶠ N : ℕ in atTop, dist (radialPrefixAverage (fun n => f (x n)) N) a < ε := by
    let C := ‖f‖ + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have hfC (z : Ω) : |f z| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact (f.norm_coe_le_norm z).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 3) (by positivity)
    let D := 2 * C / δ
    have hD : 0 < D := by dsimp [D]; positivity
    obtain ⟨v, q, hq, hv, hvmean⟩ :=
      magnitude_periodic_approx B hr (ε / (3 * D)) (by positivity)
    obtain ⟨a, ha⟩ := periodic_real_mean hq (fun n => congrArg f (hv n)) hC fun n => hfC (v n)
    refine ⟨a, ?_⟩
    have hbound (n : ℕ) : |f (x n) - f (v n)| ≤ ε / 3 + D * dist (x n) (v n) := by
      by_cases hd : dist (x n) (v n) < δ
      · have hh := hu hd
        rw [Real.dist_eq] at hh
        exact hh.le.trans (le_add_of_nonneg_right (by positivity))
      · have hdc : 2 * C ≤ D * dist (x n) (v n) := by
          calc
            2 * C = D * δ := (div_mul_cancel₀ _ hδ.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hd) hD.le
        exact (abs_sub _ _).trans ((by linarith [hfC (x n), hfC (v n)] :
          |f (x n)| + |f (v n)| ≤ 2 * C).trans (by linarith))
    filter_upwards [hvmean, (Metric.tendsto_nhds.mp ha) (ε / 3) (by positivity),
      eventually_gt_atTop (0 : ℕ)] with N hvN haN hN
    have hmain : dist (radialPrefixAverage (fun n => f (x n)) N)
        (radialPrefixAverage (fun n => f (v n)) N) ≤
        ε / 3 + D * radialPrefixAverage (fun n => dist (x n) (v n)) N := by
      rw [Real.dist_eq]
      unfold radialPrefixAverage
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ N from Nat.cast_nonneg N)]
      calc
        _ ≤ (∑ n ∈ LocalUniformity.initialSegment N, |f (x n) - f (v n)|) / N := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          simpa only [Real.norm_eq_abs] using
            (norm_sum_le (LocalUniformity.initialSegment N) (fun n => f (x n) - f (v n)))
        _ ≤ (∑ n ∈ LocalUniformity.initialSegment N, (ε / 3 + D * dist (x n) (v n))) / N :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => hbound n) (Nat.cast_nonneg _)
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
          simp [LocalUniformity.initialSegment, Nat.card_Icc, hN.ne']
    have hs : D * radialPrefixAverage (fun n => dist (x n) (v n)) N < ε / 3 := by
      have hh := mul_lt_mul_of_pos_left hvN hD
      change _ < D * (ε / (3 * D)) at hh
      rwa [show D * (ε / (3 * D)) = ε / 3 by field_simp] at hh
    have hb := dist_triangle (radialPrefixAverage (fun n => f (x n)) N)
      (radialPrefixAverage (fun n => f (v n)) N) a
    linarith
  let A (N : ℕ) := radialPrefixAverage (fun n => f (x n)) N
  have hc : CauchySeq A := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨a, h⟩ := hperiod (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.mp h
    refine ⟨M, fun n hn m hm => ?_⟩
    have hnm := dist_triangle (A n) a (A m)
    have hn' : dist (A n) a < ε / 2 := hM n hn
    have hm' : dist a (A m) < ε / 2 := by simpa only [dist_comm] using hM m hm
    linarith
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, ((ha.comp (tendsto_add_atTop_nat 1))).congr fun N => ?_⟩
  rw [integral_empiricalLaw]
  simp only [A, radialPrefixAverage, div_eq_inv_mul, smul_eq_mul, x, Function.comp_apply]

theorem targetLawConvergence : targetLawConvergenceStatement := by
  intro r B hr hB hE
  obtain ⟨μ, hμ⟩ := magnitudeLawConvergence r B hr
  let x (n : ℕ) := targetPoint B n
  apply weakLimit_of_testLimits
  intro f
  let signs := (Finset.univ : Finset (Fin r)).powerset
  let A : C((Fin r → Magnitude), ℝ) :=
    ⟨fun m => (∑ s ∈ signs, f (assignSigns s m)) / (2 : ℝ) ^ r,
      (continuous_finsetSum _ fun s _ => f.continuous.comp (continuous_assignSigns s)).div_const _⟩
  have ha := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.mkOfCompact A)
  let Z : AffineObservations 0 := ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  let F : C(SignVector r × ((Fin 0 → ↥K) × PUnit.{1}), ℂ) :=
    ⟨fun p => (f p.1 : ℂ), Complex.continuous_ofReal.comp (f.continuous.comp continuous_fst)⟩
  have hz := (sign_orbit_mean B hr hB hE Z (fun _ j => j.elim0) PUnit id continuous_id
    punit_zeroEntropy PUnit.unit F).comp (tendsto_add_atTop_nat 1)
  have hz' : Tendsto (fun N : ℕ =>
      (∫ z, f z ∂(empiricalLaw x N : Measure _)) -
        ∫ m, A m ∂(empiricalLaw (fun n : ℕ => magnitude (x n)) N : Measure _)) atTop (𝓝 0) := by
    have ht := Complex.continuous_re.continuousAt.tendsto.comp hz
    change Tendsto _ atTop (𝓝 (0 : ℝ)) at ht
    refine ht.congr fun N => ?_
    rw [integral_empiricalLaw, integral_empiricalLaw]
    simp only [Function.comp_apply, x, F, A, signedAverage, signs, ContinuousMap.sub_apply,
      ContinuousMap.coe_mk, smul_eq_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    push_cast
    rw [div_eq_inv_mul]
    apply Eq.trans _ (Complex.ofReal_re _)
    congr 1
    push_cast
    rfl
  refine ⟨∫ m, A m ∂(μ : Measure _), ?_⟩
  change Tendsto (fun N => ∫ m, A m ∂(empiricalLaw (fun n : ℕ => magnitude (x n)) N : Measure _))
    atTop (𝓝 (∫ m, A m ∂(μ : Measure _))) at ha
  have ht := hz'.add ha
  simpa only [sub_add_cancel, zero_add] using ht

end
end OrdinaryV89.SignSymmetry
