import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDecode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairData
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingReport
open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxHeartbeats 400000

namespace OrdinaryV89.CodingDecode

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingVersionsSpec
open CodingReportSpec CodingDecodeSpec CodingPairDataSpec
open CodingWeightSpec (DivisorLaw weight)

open private prefix_supported phase_mass from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private iterate_z from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
open private measurable_fixed_revealed measurable_tableMean tableMean_bound
  measurable_from_pieces measurable_from_finset measurable_tablePrediction
  prefixCompletion_ae_iff prefixCompletion_probability
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

noncomputable section

universe v
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}

private theorem shift_nat (P : PrefixModel Ω) (i : ℕ) :
    shift P (i : ℤ) = (P.S : Ω → Ω)^[i] := by
  simp only [shift, zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]

private theorem time_shift (P : PrefixModel Ω) (i : ℕ) (y : Ω) :
    P.u (shift P (i : ℤ) y) = P.u y := by
  rw [shift_nat]
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', P.shift_u, ih]

private theorem score_shift (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (w : Marks H C)
    (i : ℕ) (j : ℤ) (y : Ω) :
    positionScore P H C w (shift P (i : ℤ) y) j =
      positionScore P H C w y ((i : ℤ) + j) := by
  unfold positionScore
  rw [shift_nat, iterate_z]
  push_cast
  rw [add_assoc]

private theorem letter_shift (O : Observable P) (i j : ℤ) (y : Ω) :
    letter O j (shift P i y) = letter O (i + j) y := by
  change O.V ((P.S.toEquiv ^ j : Equiv.Perm Ω) ((P.S.toEquiv ^ i : Equiv.Perm Ω) y)) = _
  rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm j i]
  rfl

private theorem reported_slot (H N : ℕ) (C : ℝ) (w : Marks H C) (ξ s : ℝ)
    (hξ : ξ ∈ Ico 0 1) (y : Ω) (i : Fin N) (j : ℤ)
    (hy : (H : ℝ) * P.u y ≤ N)
    (hj : j ∈ revealedIndices P H C w (shift P (i.val : ℤ) y) ξ s) :
    ∃ k ∈ addresses P H N C w s y, address k = (i.val : ℤ) + j := by
  obtain ⟨hmem, hscore⟩ := Finset.mem_filter.mp hj
  have hw := CodingRisk.mem_window P H _ ξ j |>.mp hmem
  rw [time_shift] at hw
  let L := (H : ℝ) * P.u y
  have hL : 0 ≤ L := by dsimp [L]; linarith [hw.1, hw.2]
  have hl : -(N : ℝ) ≤ (j : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hξ.2.le hL
    rw [mul_one] at h
    linarith [hw.1]
  have hu : (j : ℝ) ≤ N := by
    have h := mul_le_mul_of_nonneg_left (show 1 - ξ ≤ 1 by linarith [hξ.1]) hL
    rw [mul_one] at h
    linarith [hw.2]
  have hjl : -(N : ℤ) ≤ j := by exact_mod_cast hl
  have hju : j ≤ (N : ℤ) := by exact_mod_cast hu
  let l : ℤ := (i.val : ℤ) + j + N
  have h0 : 0 ≤ l := by dsimp [l]; omega
  have hN : l.toNat < 3 * N + 1 := by
    have he := Int.toNat_of_nonneg h0
    have hi := i.isLt
    dsimp [l] at *
    omega
  let k : Slot N := ⟨l.toNat, hN⟩
  have hk : address k = (i.val : ℤ) + j := by
    change (l.toNat : ℤ) - (N : ℤ) = _
    rw [Int.toNat_of_nonneg h0]
    dsimp [l]
    omega
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hk⟩
  rw [hk, ← score_shift]
  exact hscore

/-- The rank used for reading a letter depends only on the ordered address set. -/
private def readIndex {N : ℕ} (A : Finset (Slot N)) (k : Slot N) : Slot N :=
  if h : A.sort.idxOf k < 3 * N + 1 then ⟨A.sort.idxOf k, h⟩ else 0

private theorem get_readIndex {N : ℕ} (A : Finset (Slot N)) (k : Slot N) (hk : k ∈ A) :
    A.sort[(readIndex A k).val]? = some k := by
  have hm : k ∈ A.sort := (Finset.mem_sort (· ≤ ·)).mpr hk
  have h := List.idxOf_lt_length_iff.mpr hm
  have hb : A.sort.idxOf k < 3 * N + 1 :=
    h.trans_le (by simpa using A.card_le_univ)
  simpa only [readIndex, dite_eq_left hb] using List.getElem?_idxOf hm

private theorem message_at (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C)
    (s : ℝ) (y : Ω) (k : Slot N) (hk : k ∈ addresses P H N C w s y) :
    ((message O H N C w s y (readIndex (addresses P H N C w s y) k)).map Subtype.val) =
      some (letter O (address k) y) := by
  simp [message, get_readIndex _ _ hk]

private theorem address_injective {N : ℕ} : Function.Injective (@address N) := by
  intro i j h
  apply Fin.ext
  unfold address at h
  omega

private def readAt (O : Observable P) {N : ℕ} (j : ℤ)
    (A : Finset (Slot N)) (msg : Slot N → Option ↥(alphabet O)) :
    Option ↥(alphabet O) :=
  if h : ∃ k ∈ A, address k = j then msg (readIndex A h.choose) else none

private theorem readAt_correct (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C)
    (s : ℝ) (y : Ω) (k : Slot N) (hk : k ∈ addresses P H N C w s y) (j : ℤ)
    (hj : address k = j) :
    (readAt O j (addresses P H N C w s y) (message O H N C w s y)).map Subtype.val =
      some (letter O j y) := by
  have h : ∃ k ∈ addresses P H N C w s y, address k = j := ⟨k, hk, hj⟩
  have he : h.choose = k := address_injective (h.choose_spec.2.trans hj.symm)
  rw [readAt, dif_pos h, he, message_at O H N C w s y k hk, hj]

private theorem prefix_time (P : PrefixData Ω) (t : CodingModelSpec.Cutoff) :
    ∀ᵐ y ∂P.M t, P.u y ≤ t.val := by
  have hm : MeasurableSet (P.cutoffEvent t) := P.measurable_u measurableSet_Iic
  have h := ae_restrict_mem (μ := P.M t) hm
  rw [prefix_supported P t] at h
  exact h

private theorem prediction_bound (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C)
    (ξ s : ℝ) (t : CodingModelSpec.Cutoff) :
    ∀ᵐ y ∂P.M t, |prediction O H C w ξ s y| ≤ 1 := by
  have hall : ∀ᵐ y ∂P.M t, ∀ A : Finset ℤ, ∀ b, |tableMean O H 0 A b y| ≤ 1 := by
    apply ae_all_iff.mpr
    intro A
    exact (CodingModel.prefix_absolutelyContinuous P.toPrefixData t).ae_le
      (tableMean_bound O H 0 A)
  filter_upwards [hall] with y hy
  exact hy _ _

private theorem decoded_eq (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C)
    (ξ s : ℝ) (t : CodingModelSpec.Cutoff) (ht : (H : ℝ) * t.val ≤ N) :
    ∀ᵐ y ∂P.M t, ∀ i : Fin N,
      decoded O H N C w ξ s y i = prediction O H C w ξ s (shift P (i.val : ℤ) y) := by
  apply ae_all_iff.mpr
  intro i
  have hp := ((CodingObservable.shift_preserves P (i.val : ℤ)).1 t).quasiMeasurePreserving.ae
    (prediction_bound O H C w ξ s t)
  filter_upwards [prefix_time P.toPrefixData t, hp] with y hy hb
  have ht' := (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg H)).trans ht
  change |prediction O H C w ξ s (shift P (i.val : ℤ) y)| ≤ 1 at hb
  rw [abs_le] at hb
  rw [decoded, if_pos ht', min_eq_right hb.2, max_eq_right hb.1]

private theorem measurable_shift_initial (P : PrefixModel Ω) (i : ℤ) (H : ℕ) :
    Measurable[initial P H, initial P H] (shift P i) :=
  Measurable.of_comap_le (CodingTransport.shiftInformation P.toPrefixData i H).2.le

theorem decode_conditional (report : ReportStatement.{v}) : DecodeStatement.{v} := by
  classical
  intro Ω mΩ P O H N C w ξ s t hξ hHN hpool ht
  let A := addresses P H N C w s
  let msg := message O H N C w s
  let I := initial P H
  let J := @decoderInformation Ω mΩ P O H N C w s
  letI : MeasurableSpace Ω := mΩ
  have hIJ : I ≤ J := (CodingInvariant.lowPrimeMonotone P.toPrefixData
    (show (H : ℝ) ≤ (N : ℝ) by exact_mod_cast hHN)).trans le_sup_left
  have hA : Measurable[J] A := (report O H N C w s t
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData t) (fun p hp => by
      exact_mod_cast (hpool p hp).trans (show (H : ℝ) ≤ (N : ℝ) by exact_mod_cast hHN))).1.mono
      le_sup_left le_rfl
  have hmsg : Measurable[J] msg := Measurable.of_comap_le le_sup_right
  have bound (y : Ω) (i : Fin N) : |decoded O H N C w ξ s y i| ≤ 1 := by
    unfold decoded
    split
    · rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · norm_num
  refine ⟨bound, ?_, ?_⟩
  · apply (@measurable_pi_iff Ω (Fin N) (fun _ => ℝ) J _ _).mpr
    intro i
    let S := shift P (i.val : ℤ)
    let selected := fun y => revealedIndices P H C w (S y) ξ s
    let gate : Set Ω := {y | (H : ℝ) * P.u y ≤ N}
    have hgate : MeasurableSet[J] gate :=
      measurableSet_le ((CodingInvariant.invariantTime P.toPrefixData).mono
        (le_sup_left.trans hIJ) le_rfl |>.const_mul (H : ℝ)) measurable_const
    have hselected : Measurable[J] selected :=
      ((measurable_fixed_revealed P H C hpool w ξ s).comp
        (measurable_shift_initial P (i.val : ℤ) H)).mono hIJ le_rfl
    have hread (j : ℤ) : Measurable[J] (fun y => readAt O ((i.val : ℤ) + j) (A y) (msg y)) :=
      (measurable_of_countable (fun p : Finset (Slot N) × (Slot N → Option ↥(alphabet O)) =>
        readAt O ((i.val : ℤ) + j) p.1 p.2)).comp (hA.prodMk hmsg)
    let candidate := fun B : Finset ℤ => fun y =>
      fun j : B => readAt O ((i.val : ℤ) + j.val) (A y) (msg y)
    have hcand (B : Finset ℤ) : Measurable[J] (candidate B) :=
      (@measurable_pi_iff Ω B (fun _ => Option ↥(alphabet O)) J _ _).mpr fun j => hread j.val
    have hcorrect {y : Ω} (hy : y ∈ gate) (j : selected y) :
        candidate (selected y) y j = some (pattern O (selected y) (S y) j) := by
      obtain ⟨k, hk, he⟩ := reported_slot H N C w ξ s hξ y i j.val hy j.property
      have hr := readAt_correct O H N C w s y k hk _ he
      rw [← letter_shift O] at hr
      change (candidate (selected y) y j).map Subtype.val = some (letter O j.val (S y)) at hr
      cases hc : candidate (selected y) y j with
      | none => simp [hc] at hr
      | some a =>
        have heq : a.val = (pattern O (selected y) (S y) j).val := by
          simpa only [hc, Option.map_some, Option.some.injEq, pattern] using hr
        exact congrArg some (Subtype.ext heq)
    let E : (Option (Σ B : Finset ℤ, Pattern O B)) → Set Ω
      | none => gateᶜ
      | some ⟨B, b⟩ => gate ∩ (selected ⁻¹' {B}) ∩
          (candidate B ⁻¹' {fun j => some (b j)})
    let f : (Option (Σ B : Finset ℤ, Pattern O B)) → Ω → ℝ
      | none => fun _ => 0
      | some ⟨B, b⟩ => fun y => max (-1) (min 1 (tableMean O H 0 B b (S y)))
    refine @measurable_from_pieces Ω ℝ _ J _ _ _ f E ?_ ?_ ?_ ?_
    · rintro (_ | ⟨B,b⟩)
      · exact measurable_const
      · exact measurable_const.max (measurable_const.min
          (((measurable_tableMean O H 0 B b).comp
            (measurable_shift_initial P (i.val : ℤ) H)).mono hIJ le_rfl))
    · rintro (_ | ⟨B,b⟩)
      · exact hgate.compl
      · exact (hgate.inter (hselected (measurableSet_singleton _))).inter
          (hcand B (measurableSet_singleton _))
    · intro y
      by_cases hy : y ∈ gate
      · refine ⟨some ⟨selected y, pattern O (selected y) (S y)⟩, ⟨⟨hy, rfl⟩, ?_⟩⟩
        exact funext (hcorrect hy)
      · exact ⟨none, hy⟩
    · rintro (_ | ⟨B,b⟩) y hy
      · exact if_neg hy
      · obtain ⟨⟨hg, hB⟩, hb⟩ := hy
        change selected y = B at hB
        subst B
        have hb' : pattern O (selected y) (S y) = b := by
          funext j
          exact Option.some.inj ((hcorrect hg j).symm.trans (congrFun hb j))
        change decoded O H N C w ξ s y i = _
        change (H : ℝ) * P.u y ≤ N at hg
        rw [decoded, if_pos hg]
        change max (-1) (min 1 (tableMean O H 0 (selected y) (pattern O (selected y) (S y)) (S y))) = _
        rw [hb']
  · filter_upwards [decoded_eq O H N C w ξ s t ht, prefix_time P.toPrefixData t] with y he hy i
    refine ⟨he i, fun j hj => ?_⟩
    obtain ⟨k, hk, hkj⟩ := reported_slot H N C w ξ s hξ y i j
      ((mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg H)).trans ht) hj
    refine ⟨k, hk, hkj, readIndex (A y) k, ?_⟩
    rw [message_at O H N C w s y k hk, hkj, letter_shift]

private theorem weight_bound {F : Finset Nat.Primes} (π : DivisorLaw)
    (w : CodingWeightSpec.Cutoff F) (z : ProfiniteInt) :
    |weight π w z| ≤ ∑ a ∈ π.mass.support, (a.val : ℝ) * π.mass a := by
  rw [abs_of_nonneg (CodingBounds.nonnegative π w z)]
  unfold weight
  apply Finset.sum_le_sum
  intro a ha
  split_ifs
  · exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (π.nonneg a)) (w.bounds _).2
  · exact mul_nonneg (Nat.cast_nonneg _) (π.nonneg a)

private theorem weight_coordinates {F : Finset Nat.Primes} (π : DivisorLaw)
    (w : CodingWeightSpec.Cutoff F) (hπ : π.usesPrimes F) {z z' : ProfiniteInt}
    (h : ∀ p ∈ F, z p = z' p) : weight π w z = weight π w z' := by
  classical
  unfold weight
  apply Finset.sum_congr rfl
  intro a ha
  have move {x x' : ProfiniteInt} (he : ∀ p ∈ F, x p = x' p) :
      ProfiniteInt.Divides a.val x → ProfiniteInt.Divides a.val x' := by
    rw [CodingWeight.divides_iff, CodingWeight.divides_iff]
    rintro ⟨q, hq⟩
    have hcoord (p : Nat.Primes) : ∃ r : PrimeIntegers p,
        (a.val : PrimeIntegers p) * r = x' p := by
      by_cases hp : p ∈ F
      · exact ⟨q p, (congrFun hq p).trans (he p hp)⟩
      · have hn : ¬p.val ∣ a.val := fun hd => hp (hπ a ha p hd)
        obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr
          (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd p.prop).mpr hn))
        refine ⟨↑u⁻¹ * x' p, ?_⟩
        rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    choose r hr using hcoord
    exact ⟨r, funext hr⟩
  by_cases hz : ProfiniteInt.Divides a.val z
  · have hz' := move h hz
    rw [if_pos hz, if_pos hz']
    congr 1
    apply w.dependsOn
    intro p hp
    apply congrArg (LocalUniformity.Compatible.valuation p.val)
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr a.ne_zero : (a.val : PrimeIntegers p) ≠ 0)
    exact (congrFun (CodingWeight.mul_quotient a z hz) p).trans
      ((h p hp).trans (congrFun (CodingWeight.mul_quotient a z' hz') p).symm)
  · rw [if_neg hz, if_neg (fun hz' => hz (move (fun p hp => (h p hp).symm) hz'))]

private theorem measurable_weight_initial {F : Finset Nat.Primes} (π : DivisorLaw)
    (w : CodingWeightSpec.Cutoff F) (hπ : π.usesPrimes F) (H : ℕ)
    (hF : ∀ p ∈ F, (p.val : ℝ) ≤ H) :
    Measurable[initial P H] (weight π w ∘ P.z) := by
  classical
  let z' (y : Ω) : ProfiniteInt := fun p => if p ∈ F then P.z y p else 0
  have hz' : Measurable[initial P H] z' := by
    apply (@measurable_pi_iff Ω Nat.Primes PrimeIntegers (initial P H) _ _).mpr
    intro p
    by_cases hp : p ∈ F
    · simp only [z', if_pos hp]
      exact Measurable.of_comap_le (le_sup_of_le_right
        (le_iSup (fun q : {q : Nat.Primes // (q.val : ℝ) ≤ H} =>
          MeasurableSpace.comap (fun x => P.z x q.val) inferInstance) ⟨p, hF p hp⟩))
    · simpa only [z', if_neg hp] using
        (measurable_const : Measurable[initial P H] (fun _ : Ω => (0 : PrimeIntegers p)))
  have he : weight π w ∘ z' = weight π w ∘ P.z := by
    funext y
    exact weight_coordinates π w hπ (fun p hp => if_pos hp)
  rw [← he]
  exact (CodingWeight.measurable_weight π w).comp hz'

private theorem measurable_risk (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C)
    (hpool : PoolReadable H C) (ξ s : ℝ) :
    Measurable[initial P H] (fun y => risk O H C w y ξ s) := by
  exact @measurable_from_finset Ω ℝ (initial P H) _ _
    (measurable_fixed_revealed P H C hpool w ξ s) (finiteRisk O H 0)
    (fun B => (@stronglyMeasurable_condExp Ω ℝ (initial P H) P.toPrefixData.completedSpace
      (reference P) _ _ _).measurable)

private theorem integrable_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hb : ∀ᵐ x ∂μ, |f x| ≤ K) : Integrable f μ :=
  Integrable.mono' (integrable_const K) hf (by simpa only [Real.norm_eq_abs] using hb)

private theorem risk_bounds (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C)
    (ξ s : ℝ) {μ : Measure Ω} (hμ : μ ≪ P.toPrefixData.reference) :
    ∀ᵐ y ∂μ, risk O H C w y ξ s ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [hμ.ae_le (CodingVersions.riskComparisons O H)] with y hy
  exact (hy 0).1 _

private theorem integral_completed (t : CodingModelSpec.Cutoff) {f : Ω → ℝ}
    (hf : Measurable[P.toPrefixData.completedSpace] f) :
    (∫ y, f y ∂CodingInvariantSpec.completedPrefix P.toPrefixData t
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData t)) = ∫ y, f y ∂P.M t := by
  have hm : NullMeasurable f P.toPrefixData.reference := hf
  have ha := hm.aemeasurable.mono_ac
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData t)
  let cm : MeasurableSpace Ω :=
    inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M t)))
  letI : MeasurableSpace Ω := mΩ
  let μ : @Measure Ω cm := (P.M t).completion
  have hle : mΩ ≤ cm := fun _ hA => hA.nullMeasurableSet
  have he : μ.trim hle = P.M t := by
    apply Measure.ext
    intro A hA
    exact trim_measurableSet_eq _ hA
  have hh : AEStronglyMeasurable f (μ.trim hle) := by
    rw [he]
    exact ha.aestronglyMeasurable
  have hi := integral_trim_ae hle hh
  have hn := (integral_trim (μ := μ) (show P.toPrefixData.completedSpace ≤ cm from
    fun _ ⟨B, hB, hEq⟩ => ⟨B, hB, (CodingModel.prefix_absolutelyContinuous
      P.toPrefixData t).ae_le hEq⟩) hf.stronglyMeasurable).symm
  refine hn.trans (hi.trans ?_)
  exact congrArg (fun ν : @Measure Ω mΩ => ∫ y, f y ∂ν) he

private theorem measurable_prediction (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C)
    (hpool : PoolReadable H C) (ξ s : ℝ) :
    Measurable[P.toPrefixData.completedSpace] (prediction O H C w ξ s) := by
  have hI := CodingModel.information_le_completed P.toPrefixData H
  exact @measurable_from_finset Ω ℝ P.toPrefixData.completedSpace _ _
    ((measurable_fixed_revealed P H C hpool w ξ s).mono hI le_rfl)
    (tablePrediction O H 0) (fun B => (measurable_tablePrediction O H 0 B).mono
      (CodingRisk.finiteInformation_le_completed O H B) le_rfl)

private theorem integral_average (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C)
    (ξ s : ℝ) (t : CodingModelSpec.Cutoff) (hN : 0 < N)
    (hpool : PoolReadable H C) (ht : (H : ℝ) * t.val ≤ N)
    (U : ProfiniteInt → ℝ) (hU : Measurable[initial P H] (U ∘ P.z))
    {K : ℝ} (hK : ∀ z, |U z| ≤ K) :
    weightedError O H N C w ξ s t U = ∫ y, U (P.z y) * risk O H C w y ξ s ∂P.M t := by
  let g y := (letter O 0 y - prediction O H C w ξ s y) ^ 2
  let f y := U (P.z y) * g y
  let I := initial P H
  letI : MeasurableSpace Ω := mΩ
  let M := P.toPrefixData.completedSpace
  letI : MeasurableSpace Ω := mΩ
  have hI : I ≤ M := CodingModel.information_le_completed P.toPrefixData H
  let h := CodingModel.prefix_absolutelyContinuous P.toPrefixData t
  let ν := CodingInvariantSpec.completedPrefix P.toPrefixData t h
  letI : @IsProbabilityMeasure Ω M ν := prefixCompletion_probability P t
  have hg : Measurable[M] g :=
    (((CodingObservable.letter_properties O 0).1.measurable').sub
      (measurable_prediction O H C w hpool ξ s)).pow_const 2
  have hf : Measurable[M] f := (hU.mono hI le_rfl).mul hg
  have hgb : ∀ᵐ y ∂P.M t, |g y| ≤ 4 := by
    filter_upwards [prediction_bound O H C w ξ s t] with y hy
    have hb := (abs_sub _ _).trans (add_le_add (O.abs_le_one (shift P 0 y)) hy)
    change |(letter O 0 y - prediction O H C w ξ s y) ^ 2| ≤ 4
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (letter O 0 y - prediction O H C w ξ s y)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
  have hgb' : ∀ᵐ y ∂ν, |g y| ≤ 4 := by
    have hm : Measurable[M] (fun y => |g y|) := continuous_abs.measurable.comp hg
    exact (prefixCompletion_ae_iff P t (measurableSet_le hm measurable_const)).mpr hgb
  have hgi : @Integrable ℝ _ _ Ω M g ν :=
    @integrable_bounded Ω M ν _ g hg.aestronglyMeasurable 4 hgb'
  have hfi : @Integrable ℝ _ _ Ω M f ν :=
    hgi.bdd_mul (hU.mono hI le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hK (P.z y))
  have hpull := @condExp_mul_of_stronglyMeasurable_left Ω I M ν
    (U ∘ P.z) g hU.stronglyMeasurable hfi hgi
  have hrisk : Measurable[M] (fun y => risk O H C w y ξ s) :=
    (measurable_risk O H C w hpool ξ s).mono hI le_rfl
  have hcond : ∀ᵐ y ∂ν, risk O H C w y ξ s = ν[g | I] y := by
    apply (prefixCompletion_ae_iff P t ?_).mpr
    · filter_upwards [CodingVersions.selectedVersions O H C hpool w ξ s t h] with y hy
      exact (hy 0).2
    · exact measurableSet_eq_fun hrisk
        ((@stronglyMeasurable_condExp Ω ℝ I M ν g _ _).measurable.mono hI le_rfl)
  have hEf : (∫ y, f y ∂P.M t) = ∫ y, U (P.z y) * risk O H C w y ξ s ∂P.M t := by
    have hm : Measurable[M] (fun y => U (P.z y) * risk O H C w y ξ s) :=
      (hU.mono hI le_rfl).mul hrisk
    calc
      _ = ∫ y, f y ∂ν := (integral_completed t hf).symm
      _ = ∫ y, ν[f | I] y ∂ν := (integral_condExp hI).symm
      _ = ∫ y, U (P.z y) * ν[g | I] y ∂ν := integral_congr_ae hpull
      _ = ∫ y, U (P.z y) * risk O H C w y ξ s ∂ν :=
        integral_congr_ae (hcond.mono fun y hy => congrArg (fun r => U (P.z y) * r) hy.symm)
      _ = _ := integral_completed t hm
  letI := P.probability t
  have hf' : Integrable f (P.M t) := by
    apply integrable_bounded (((show NullMeasurable f P.toPrefixData.reference from hf).aemeasurable.mono_ac h).aestronglyMeasurable)
    filter_upwards [hgb] with y hy
    rw [show f y = U (P.z y) * g y from rfl, abs_mul]
    exact mul_le_mul (hK (P.z y)) hy (abs_nonneg _) ((abs_nonneg _).trans (hK (P.z y)))
  have hshift (i : Fin N) := (CodingObservable.shift_preserves P (i.val : ℤ)).1 t
  unfold weightedError
  calc
    _ = ∫ y, (∑ i : Fin N, f (shift P (i.val : ℤ) y)) / (N : ℝ) ∂P.M t := by
      apply integral_congr_ae
      filter_upwards [decoded_eq O H N C w ξ s t ht] with y hy
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hy i]
      change _ = U (P.z (shift P (i.val : ℤ) y)) *
        (letter O 0 (shift P (i.val : ℤ) y) - prediction O H C w ξ s (shift P (i.val : ℤ) y)) ^ 2
      rw [letter_shift, add_zero, shift_nat P i.val, iterate_z]
    _ = _ := by
      have hi (i : Fin N) : Integrable (fun y => f (shift P (i.val : ℤ) y)) (P.M t) := by
        have hj : Integrable f (Measure.map (shift P (i.val : ℤ)) (P.M t)) := by
          rw [(hshift i).map_eq]
          exact hf'
        exact hj.comp_measurable (hshift i).measurable
      rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
      have hs (i : Fin N) :
          (∫ y, f (shift P (i.val : ℤ) y) ∂P.M t) = ∫ y, f y ∂P.M t := by
        have hmeas : AEStronglyMeasurable f (Measure.map (shift P (i.val : ℤ)) (P.M t)) := by
          rw [(hshift i).map_eq]
          exact hf'.aestronglyMeasurable
        rw [← integral_map (hshift i).measurable.aemeasurable hmeas, (hshift i).map_eq]
      simp_rw [hs]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne'), hEf]

private theorem integrate_dilation (P : PrefixModel Ω) (t : CodingModelSpec.Cutoff) (a : ℕ+)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f ((P.M t).restrict (P.toPrefixData.phase a))) :
    (∫ x, f (P.D a x) ∂P.M (divCutoff t a)) =
      (a.val : ℝ) * ∫ y in P.toPrefixData.phase a, f y ∂P.M t := by
  have hscale : scaleCutoff a (divCutoff t a) = t := by
    apply Subtype.ext
    change (a.val : ℝ) * (t.val / (a.val : ℝ)) = t.val
    field_simp [show (a.val : ℝ) ≠ 0 by exact_mod_cast a.ne_zero]
  have hd := P.dilation_law a (divCutoff t a)
  rw [hscale, ProbabilityTheory.cond, phase_mass, inv_inv] at hd
  have hmap := integral_map (P.measurable_D a).aemeasurable
    (show AEStronglyMeasurable f (Measure.map (P.D a) (P.M (divCutoff t a))) from
      by rw [hd]; exact hf.mono_ac Measure.smul_absolutelyContinuous)
  rw [hd, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul] at hmap
  exact hmap.symm

private theorem integral_divisor_sum {F G : Finset Nat.Primes}
    (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C) (hpool : PoolReadable H C)
    (ξ s : ℝ) (t : CodingModelSpec.Cutoff) (π₀ π : DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff F) (w₁ : CodingWeightSpec.Cutoff G)
    (hπ₀ : π₀.usesPrimes F) (hπ : π.usesPrimes G) (hFG : Disjoint F G) :
    (∫ y, (weight π₀ wIn (P.z y) * weight π w₁ (P.z y)) *
      risk O H C w y ξ s ∂P.M t) =
      ∑ a ∈ π.mass.support, π.mass a * (∫ x, w₁.toFun (P.z x) *
        weight π₀ wIn (P.z x) * risk O H C w (P.D a x) ξ s ∂P.M (divCutoff t a)) := by
  classical
  letI := P.probability t
  let ρ := weight π₀ wIn
  let R := fun y => risk O H C w y ξ s
  let f (a : ℕ+) (y : Ω) := w₁.toFun (CodingWeightSpec.quotient a (P.z y)) * ρ (P.z y) * R y
  have hr : AEMeasurable R (P.M t) :=
    (show NullMeasurable R P.toPrefixData.reference from
      (measurable_risk O H C w hpool ξ s).mono
        (CodingModel.information_le_completed P.toPrefixData H) le_rfl).aemeasurable.mono_ac
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData t)
  have hf (a : ℕ+) : Integrable (f a) (P.M t) := by
    have hfm : AEMeasurable (f a) (P.M t) :=
      ((w₁.measurable.comp ((CodingWeight.measurable_quotient a).comp
        P.measurable_z)).aemeasurable.mul
        ((CodingWeight.measurable_weight π₀ wIn).comp P.measurable_z).aemeasurable).mul hr
    apply integrable_bounded hfm.aestronglyMeasurable
    filter_upwards [risk_bounds O H C w ξ s
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData t)] with y hy
    rw [show f a y = _ from rfl, abs_mul, abs_mul,
      abs_of_nonneg (w₁.bounds _).1, abs_of_nonneg hy.1]
    exact (mul_le_of_le_one_right (mul_nonneg (w₁.bounds _).1 (abs_nonneg _)) hy.2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (w₁.bounds _).2).trans (weight_bound π₀ wIn _))
  let part (a : ℕ+) := (P.toPrefixData.phase a).indicator (f a)
  have hpart (a : ℕ+) : Integrable (part a) (P.M t) :=
    (hf a).indicator (CodingModel.measurable_phase P.toPrefixData a)
  have hexp (y : Ω) : (ρ (P.z y) * weight π w₁ (P.z y)) * R y =
      ∑ a ∈ π.mass.support, ((a.val : ℝ) * π.mass a) * part a y := by
    unfold weight
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hy : y ∈ P.toPrefixData.phase a
    · rw [if_pos (show ProfiniteInt.Divides a.val (P.z y) from hy),
        show part a y = f a y from indicator_of_mem hy _]
      dsimp [f]
      ring
    · rw [if_neg (show ¬ProfiniteInt.Divides a.val (P.z y) from hy),
        show part a y = 0 from indicator_of_notMem hy _]
      ring
  have hterm (a : ℕ+) (ha : a ∈ π.mass.support) :
      (∫ y, ((a.val : ℝ) * π.mass a) * part a y ∂P.M t) =
      π.mass a * (∫ x, w₁.toFun (P.z x) * ρ (P.z x) *
        R (P.D a x) ∂P.M (divCutoff t a)) := by
    have hprime (p : Nat.Primes) (hp : p ∈ F) : ¬p.val ∣ a.val :=
      fun hd => Finset.disjoint_left.mp hFG hp (hπ a ha p hd)
    have hinv := (CodingBounds.dilation π₀ wIn hπ₀ a hprime).1
    rw [integral_const_mul, show (∫ y, part a y ∂P.M t) =
      ∫ y in P.toPrefixData.phase a, f a y ∂P.M t from
        integral_indicator (CodingModel.measurable_phase P.toPrefixData a)]
    have hd := integrate_dilation P t a ((hf a).restrict (s := P.toPrefixData.phase a)).aestronglyMeasurable
    have he (x : Ω) : f a (P.D a x) =
        w₁.toFun (P.z x) * ρ (P.z x) * R (P.D a x) := by
      dsimp only [f]
      rw [P.dilate_z]
      rw [show CodingWeightSpec.quotient a ((a.val : ProfiniteInt) * P.z x) = P.z x
        from CodingWeight.quotient_mul a (P.z x)]
      exact congrArg (fun r => w₁.toFun (P.z x) * r * R (P.D a x)) (hinv (P.z x))
    simp_rw [he] at hd
    rw [hd]
    ring
  change (∫ y, ρ (P.z y) * weight π w₁ (P.z y) * R y ∂P.M t) = _
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun a _ => (hpart a).const_mul _)]
  exact Finset.sum_congr rfl hterm

private theorem prefix_integral_le (Q : PrefixData Ω) (b : CodingModelSpec.Cutoff)
    (hb : b.val ≤ unitCutoff.val) (K : ℝ) (hK : unitCutoff.val / b.val ≤ K)
    {f : Ω → ℝ} (hf : Integrable f (Q.M unitCutoff)) (hn : 0 ≤ᵐ[Q.M unitCutoff] f) :
    (∫ x, f x ∂Q.M b) ≤ K * ∫ x, f x ∂Q.M unitCutoff := by
  have hk₀ := (div_pos unitCutoff.property b.property).le
  let μ := (Q.M unitCutoff).restrict (Q.cutoffEvent b)
  have hm : Q.M b = ENNReal.ofReal (unitCutoff.val / b.val) • μ :=
    CodingRaw.prefixDensity Q b unitCutoff hb
  calc
    _ = ∫ x, f x ∂(ENNReal.ofReal (unitCutoff.val / b.val) • μ) :=
      congrArg (fun ν : Measure Ω => ∫ x, f x ∂ν) hm
    _ = (unitCutoff.val / b.val) * ∫ x, f x ∂μ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hk₀, smul_eq_mul]
    _ ≤ _ :=
      mul_le_mul hK (integral_mono_measure Measure.restrict_le_self hn hf)
        (integral_nonneg_of_ae (ae_restrict_of_ae hn)) (hk₀.trans hK)

set_option maxHeartbeats 900000 in
private theorem dominated_divisor {F G : Finset Nat.Primes}
    (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C) (hpool : PoolReadable H C)
    (ξ s : ℝ) (t : CodingModelSpec.Cutoff) (K : ℝ) (π₀ : DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff F) (w₁ : CodingWeightSpec.Cutoff G)
    (a : ℕ+) (ha : t.val ≤ (a.val : ℝ)) (ha' : (a.val : ℝ) ≤ t.val * K) :
    (∫ x, w₁.toFun (P.z x) * weight π₀ wIn (P.z x) *
      risk O H C w (P.D a x) ξ s ∂P.M (divCutoff t a)) ≤
      K * ∫ x, weight π₀ wIn (P.z x) * risk O H C w (P.D a x) ξ s ∂P.M unitCutoff := by
  let b := divCutoff t a
  let ρ := weight π₀ wIn
  let R x := risk O H C w (P.D a x) ξ s
  let f x := ρ (P.z x) * R x
  let g x := w₁.toFun (P.z x) * f x
  let ν := P.toPrefixData.reference
  have hD : QuasiMeasurePreserving (P.D a) ν ν := CodingObservable.dilation_nonsingular P a
  have hR₀ : ∀ᵐ y ∂ν, risk O H C w y ξ s ∈ Icc (0 : ℝ) 1 :=
    risk_bounds O H C w ξ s (show ν ≪ P.toPrefixData.reference from .rfl)
  have hR₁ : ∀ᵐ x ∂ν, R x ∈ Icc (0 : ℝ) 1 := hD.ae hR₀
  have hR (u : CodingModelSpec.Cutoff) : ∀ᵐ x ∂P.M u, R x ∈ Icc (0 : ℝ) 1 :=
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData u).ae_le hR₁
  have hmR : NullMeasurable R P.toPrefixData.reference :=
    (show NullMeasurable (fun y => risk O H C w y ξ s) P.toPrefixData.reference from
      (measurable_risk O H C w hpool ξ s).mono
        (CodingModel.information_le_completed P.toPrefixData H) le_rfl).comp_quasiMeasurePreserving hD
  have hf (u : CodingModelSpec.Cutoff) : Integrable f (P.M u) := by
    letI := P.probability u
    have hfm : AEMeasurable f (P.M u) :=
      ((CodingWeight.measurable_weight π₀ wIn).comp P.measurable_z).aemeasurable.mul
        (hmR.aemeasurable.mono_ac (CodingModel.prefix_absolutelyContinuous P.toPrefixData u))
    apply integrable_bounded hfm.aestronglyMeasurable
    filter_upwards [hR u] with x hx
    exact (by
      rw [show f x = _ from rfl, abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans (weight_bound π₀ wIn _))
  have hg (u : CodingModelSpec.Cutoff) : Integrable g (P.M u) :=
    (hf u).bdd_mul (w₁.measurable.comp P.measurable_z).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (w₁.bounds _).1];
                                        exact (w₁.bounds _).2)
  have hfn (u : CodingModelSpec.Cutoff) : 0 ≤ᵐ[P.M u] f := by
    filter_upwards [hR u] with x hx
    exact mul_nonneg (CodingBounds.nonnegative π₀ wIn _) hx.1
  have hgb : (∫ x, g x ∂P.M b) ≤ ∫ x, f x ∂P.M b := by
    apply integral_mono_ae (hg b) (hf b)
    filter_upwards [hfn b] with x hx
    exact mul_le_of_le_one_left hx (w₁.bounds _).2
  have hap : (0 : ℝ) < (a.val : ℝ) := Nat.cast_pos.mpr a.property
  have hbu : b.val ≤ unitCutoff.val := (div_le_iff₀ hap).mpr (by simpa [unitCutoff] using ha)
  have hcoef : unitCutoff.val / b.val ≤ K := by
    change 1 / (t.val / (a.val : ℝ)) ≤ K
    rw [one_div_div]
    exact (div_le_iff₀ t.property).mpr (by simpa only [mul_comm] using ha')
  have hdom := prefix_integral_le P.toPrefixData b hbu K hcoef (hf unitCutoff) (hfn unitCutoff)
  have hg' : (∫ x, w₁.toFun (P.z x) * (ρ (P.z x) * R x) ∂P.M b) ≤
      K * ∫ x, ρ (P.z x) * R x ∂P.M unitCutoff := hgb.trans hdom
  simp only [mul_assoc]
  exact hg'

theorem error_conditional : ErrorStatement.{v} := by
  classical
  intro Ω mΩ P F G O H N C w ξ s t K π₀ π wIn w₁ hN _ hpool ht hπ₀ hπ hFG hpr ha
  dsimp only
  let ρ := weight π₀ wIn
  let U z := ρ z * weight π w₁ z
  have hU : Measurable[initial P H] (U ∘ P.z) :=
    (measurable_weight_initial π₀ wIn hπ₀ H (fun p hp => hpr p (Finset.mem_union_left _ hp))).mul
      (measurable_weight_initial π w₁ hπ H (fun p hp => hpr p (Finset.mem_union_right _ hp)))
  have hbound (z : ProfiniteInt) : |U z| ≤
      (∑ a ∈ π₀.mass.support, (a.val : ℝ) * π₀.mass a) *
        (∑ a ∈ π.mass.support, (a.val : ℝ) * π.mass a) := by
    rw [show U z = _ from rfl, abs_mul]
    exact mul_le_mul (weight_bound π₀ wIn _) (weight_bound π w₁ _)
      (abs_nonneg _) ((abs_nonneg _).trans (weight_bound π₀ wIn z))
  have he := integral_average O H N C w ξ s t hN hpool ht U hU hbound
  have hd := he.trans (integral_divisor_sum O H C w hpool ξ s t π₀ π wIn w₁ hπ₀ hπ hFG)
  refine ⟨hU, he, hd, ?_, ?_⟩
  · rw [he]
    apply integral_nonneg_of_ae
    filter_upwards [risk_bounds O H C w ξ s
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData t)] with y hy
    exact mul_nonneg (mul_nonneg (CodingBounds.nonnegative π₀ wIn _)
      (CodingBounds.nonnegative π w₁ _)) hy.1
  · rw [hd, dilatedMean, Finset.mul_sum]
    refine Finset.sum_le_sum fun a hmem => ?_
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left
      (dominated_divisor O H C w hpool ξ s t K π₀ wIn w₁ a (ha a hmem).1 (ha a hmem).2)
      (π.nonneg a)

theorem diagonal_conditional : DiagonalStatement.{v} := by
  intro Ω mΩ P O H C τ w ξ t F G π₀ π wIn w₁ hH hdata hmean
  have hell : Tendsto (fun n => logLogHeight (H n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hH))
  have hexp : Tendsto (fun n => Real.exp (1 / (2 * logLogHeight (H n)))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n => 1 / (2 * logLogHeight (H n))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hell)
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hinv
  have heb := hexp.mul hmean
  simp only [one_mul] at heb
  have hbounds := hdata.and (hH.eventually_gt_atTop 0)
  have he : ∀ᶠ n in atTop,
      let E := weightedError (O n) (H n) ⌈(H n : ℝ) * (t n).val⌉₊ C (w n) (ξ n)
        (τ * walkLength (H n) C) (t n)
        (fun z => weight (π₀ n) (wIn n) z * weight (π n) (w₁ n) z)
      0 ≤ E ∧ E ≤ Real.exp (1 / (2 * logLogHeight (H n))) *
        dilatedMean (O n) (H n) C (w n) (ξ n)
          (τ * walkLength (H n) C) (π n) (weight (π₀ n) (wIn n)) := by
    filter_upwards [hbounds] with n ⟨⟨ht, hξ, hpool, hπ₀, hπ, hFG, hpr, ha⟩, hn⟩
    exact (error_conditional (O n) (H n) _ C (w n) (ξ n) _ (t n) _
      (π₀ n) (π n) (wIn n) (w₁ n) (Nat.ceil_pos.mpr
        (mul_pos (Nat.cast_pos.mpr hn) (t n).property))
      hξ hpool (Nat.le_ceil _) hπ₀ hπ hFG hpr ha).2.2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heb
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem cellMean_conditional : CellMeanStatement.{v} := by
  classical
  intro Ω mΩ P F O π₀ π wIn H C τ k w ξ hπ
  let A := CodingCellSpec.logCell H k
  let μ := ProbabilityTheory.cond (CodingCellSpec.productLaw H C) A
  let embed : ℕ+ ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let W := π.mass.support.map embed
  have hzero : μ {0} = 0 := by
    change ProbabilityTheory.cond (CodingCellSpec.productLaw H C) A {0} = 0
    rw [ProbabilityTheory.cond_apply (Set.to_countable A).measurableSet]
    have hA : ({0} : Set ℕ) ∩ A = ∅ := by
      ext a
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, ha⟩
      exact lt_irrefl _ ha.1
    simp [show A ∩ ({0} : Set ℕ) = ∅ from (inter_comm A _).trans hA]
  have hμtop (a : ℕ) : μ {a} ≠ ⊤ := by
    have hle := measure_mono (subset_univ ({a} : Set ℕ)) (μ := μ)
    have htot : μ univ ≤ 1 := by
      unfold μ ProbabilityTheory.cond
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans htot)
  have hs : ∀ a : ℕ, a ∉ W → μ {a} = 0 := by
    intro a ha
    rcases a with _ | a
    · exact hzero
    · let a' : ℕ+ := ⟨a + 1, Nat.succ_pos a⟩
      have hm : π.mass a' = 0 :=
        Finsupp.notMem_support_iff.mp (fun h' => ha (Finset.mem_map.mpr ⟨a', h', rfl⟩))
      by_contra hn
      exact (ENNReal.toReal_ne_zero.mpr ⟨hn, hμtop _⟩) ((hπ a').symm.trans hm)
  have hμ : μ = ∑ a ∈ W, μ {a} • Measure.dirac a := by
    ext S hS
    conv_lhs => rw [← Measure.sum_smul_dirac μ]
    rw [Measure.sum_apply _ hS, Measure.finsetSum_apply]
    exact tsum_eq_sum (fun a ha => by simp [hs a ha])
  let f (n : ℕ) : ℝ := if h : 0 < n then
    weightedExpectation P π₀ wIn (fun x =>
      risk O H C w (P.D ⟨n,h⟩ x) ξ (τ * walkLength H C)) else 0
  have hf (a : ℕ+) : f a.val =
      ∫ x, weight π₀ wIn (P.z x) *
        risk O H C w (P.D a x) ξ (τ * walkLength H C) ∂P.M unitCutoff := by
    unfold f
    split
    · exact CodingPairData.weightedExpectation_eq P π₀ wIn _
    · rename_i hn
      exact (hn a.property).elim
  unfold dilatedMean
  change (∫ a, f a ∂μ) = _
  rw [hμ, integral_finsetSum_measure]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a ha
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    change (μ {a.val}).toReal * f a.val = _
    rw [show (μ {a.val}).toReal = π.mass a from (hπ a).symm, hf]
  · intro a ha
    exact (integrable_dirac (by simp)).smul_measure (hμtop a)

end
end OrdinaryV89.CodingDecode

universe v8_closure_7170afe6a05bdd8d_u0
theorem _root_.«OrdinaryV89».«CodingDecode».«cellMean» : _root_.«OrdinaryV89».«CodingDecodeSpec».«CellMeanStatement».{v8_closure_7170afe6a05bdd8d_u0} :=
  @_root_.«OrdinaryV89».«CodingDecode».«cellMean_conditional».{v8_closure_7170afe6a05bdd8d_u0}
theorem _root_.«OrdinaryV89».«CodingDecode».«decode» : _root_.«OrdinaryV89».«CodingDecodeSpec».«DecodeStatement».{v8_closure_7170afe6a05bdd8d_u0} :=
  @_root_.«OrdinaryV89».«CodingDecode».«decode_conditional».{v8_closure_7170afe6a05bdd8d_u0} (@_root_.«OrdinaryV89».«CodingReport».«report».{v8_closure_7170afe6a05bdd8d_u0})
theorem _root_.«OrdinaryV89».«CodingDecode».«diagonal» : _root_.«OrdinaryV89».«CodingDecodeSpec».«DiagonalStatement».{v8_closure_7170afe6a05bdd8d_u0} :=
  @_root_.«OrdinaryV89».«CodingDecode».«diagonal_conditional».{v8_closure_7170afe6a05bdd8d_u0}
theorem _root_.«OrdinaryV89».«CodingDecode».«error» : _root_.«OrdinaryV89».«CodingDecodeSpec».«ErrorStatement».{v8_closure_7170afe6a05bdd8d_u0} :=
  @_root_.«OrdinaryV89».«CodingDecode».«error_conditional».{v8_closure_7170afe6a05bdd8d_u0}
