import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CommonLive
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit

open Filter MeasureTheory Set

namespace ComplexShiftLimits.CommonLive

open ShiftSpec ResidueSpec PowerCorrectionSpec CorrectionLimitSpec CommonLiveSpec

noncomputable section
open Classical

abbrev unitPart := CommonLiveSpec.unitPart
abbrev observe := @CommonLiveSpec.observe

private theorem summable_union {s : ℕ} (B : Fin s → Set Nat.Primes)
    (hB : ∀ i, Summable (fun p : B i => 1 / (p.val.val : ℝ))) :
    Summable (fun p : {p : Nat.Primes | ∃ i, p ∈ B i} => 1 / (p.val.val : ℝ)) := by
  let w (p : Nat.Primes) : ℝ := 1 / p.val
  have hs (i : Fin s) : Summable ((B i).indicator w) :=
    summable_subtype_iff_indicator.mp (hB i)
  refine (summable_subtype_iff_indicator (s := {p | ∃ i, p ∈ B i}) (f := w)).mpr ?_
  refine (summable_sum (s := Finset.univ) fun i _ => hs i).of_nonneg_of_le ?_ ?_
  · exact fun p => indicator_nonneg (fun _ _ => by positivity) p
  · intro p
    by_cases hp : ∃ i, p ∈ B i
    · obtain ⟨i, hi⟩ := hp
      rw [indicator_of_mem (show p ∈ {p | ∃ i, p ∈ B i} from ⟨i, hi⟩)]
      calc
        w p = (B i).indicator w p := (indicator_of_mem hi _).symm
        _ ≤ ∑ j, (B j).indicator w p :=
          Finset.single_le_sum (fun j _ => indicator_nonneg (fun _ _ => by positivity) p)
            (Finset.mem_univ i)
    · rw [indicator_of_notMem (show p ∉ {p | ∃ i, p ∈ B i} from hp)]
      exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => by positivity) p

private theorem residue_live_iff {J : PrimePowerTable} {z : ProfiniteInt}
    (hs : ∃ S : Finset Nat.Primes,
      (∀ p ∉ S, J p (valuation p z) = 1) ∧
      residueCorrection J z = ∏ p ∈ S, J p (valuation p z)) :
    residueCorrection J z ≠ 0 ↔ ∀ p, J p (valuation p z) ≠ 0 := by
  obtain ⟨S, hout, hprod⟩ := hs
  rw [hprod, Finset.prod_ne_zero_iff]
  refine ⟨fun h p => ?_, fun h p _ => h p⟩
  by_cases hp : p ∈ S
  · exact h p hp
  · rw [hout p hp]
    exact one_ne_zero

theorem positive : positiveStatement := by
  intro s B J hJ hB h
  let C : Set Nat.Primes := {p | ∃ i, p ∈ B i}
  let L : PrimePowerTable := fun p ν => ∏ i, J i p ν
  have hC : Summable (fun p : C => 1 / (p.val.val : ℝ)) := summable_union B hB
  have hL : IsPowerCorrection C L := by
    constructor
    · intro p
      simp [L, fun i => (hJ i).1 p]
    · intro p
      by_cases hp : p ∈ C
      · obtain ⟨i, hi⟩ := hp
        rw [ite_eq_left (show p ∈ C from ⟨i, hi⟩)]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [(hJ i).2 p, hi])
      · rw [ite_eq_right hp]
        have hn (i : Fin s) : p ∉ B i := fun hi => hp ⟨i, hi⟩
        simp [L, fun i => (hJ i).2 p, hn]
  have hLprod := CorrectionLimit.finiteProduct C L hL hC
  have hJprod := ae_all_iff.mpr fun i => CorrectionLimit.finiteProduct (B i) (J i) (hJ i) (hB i)
  have hmeas : residueHaar {z | ∀ i, residueCorrection (J i) (translate h z) ≠ 0} =
      residueHaar {z | residueCorrection L (translate h z) ≠ 0} := by
    apply measure_congr
    filter_upwards [hLprod, hJprod] with z hzL hzJ
    apply propext
    rw [residue_live_iff (hzL h)]
    simp only [L, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
    exact ⟨fun hj p i => (residue_live_iff (hzJ i h)).mp (hj i) p,
      fun hl i => (residue_live_iff (hzJ i h)).mpr fun p => hl p i⟩
  obtain ⟨hlive, hmass⟩ := CorrectionLimit.liveDensity C L hL hC
  rw [measureReal_def, hmeas, ← measureReal_def, (hmass h).1]
  exact hlive

theorem reading : readingStatement := by
  intro s J D K
  choose G hG using fun i => CorrectionLimit.cappedCorrectionReading (J i) D K
  let (p : primesThrough D) : NeZero (p.val.val ^ K) :=
    ⟨pow_ne_zero _ p.val.property.ne_zero⟩
  refine ⟨fun r h => observe (fun i => G i (fun p => r p + h)), ?_⟩
  intro z h
  have hr (p : primesThrough D) :
      residue (p.val.val ^ K) z + h = residue (p.val.val ^ K) (translate h z) := by
    change residue (p.val.val ^ K) z + h = residue (p.val.val ^ K) (z + (h : ProfiniteInt))
    rw [map_add, map_intCast]
  simp only [hr, hG]

private theorem mismatch_lt {X : Type*} [MeasurableSpace X] {s : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (H : Finset ℤ)
    (v w : ℤ → X → Fin s → ℂ) {ε η : ℝ} (hsize : (s : ℝ) * η < ε)
    (hbound : ∀ i, μ.real {x | ∃ h ∈ H,
      observation (v h x i) ≠ observation (w h x i)} < η) :
    μ.real {x | ∃ h ∈ H, observe (v h x) ≠ observe (w h x)} < ε := by
  let E (i : Fin s) : Set X := {x | ∃ h ∈ H, observation (v h x i) ≠ observation (w h x i)}
  have hsub : {x | ∃ h ∈ H, observe (v h x) ≠ observe (w h x)} ⊆ ⋃ i, E i := by
    rintro x ⟨h, hh, hne⟩
    by_contra hx
    apply hne
    congr 1
    funext i
    exact congrArg Prod.fst
      (not_ne_iff.mp fun hi => hx (mem_iUnion.mpr ⟨i, h, hh, hi⟩))
  refine ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le E)).trans_lt ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (hbound i).le) ?_
  simpa using hsize

theorem approximation : approximationStatement := by
  intro s B J hJ hB H ε hε
  let η := ε / ((s : ℝ) + 1)
  have hη : 0 < η := by positivity
  have hsize : (s : ℝ) * η < ε := by
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have single := fun i => CorrectionLimit.jointApproximation (B i) (J i) (hJ i) (hB i) H hη
  choose D₀ hD₀ using single
  refine ⟨Finset.univ.sup D₀, fun D hD => ?_⟩
  choose K₀ hK₀ using fun i => hD₀ i D ((Finset.le_sup (Finset.mem_univ i)).trans hD)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  have hsingle (i : Fin s) := hK₀ i K ((Finset.le_sup (Finset.mem_univ i)).trans hK)
  constructor
  · filter_upwards [Filter.eventually_all.mpr fun i => (hsingle i).1] with N hN hpos
    exact mismatch_lt (uniformPrefix ⟨N, hpos⟩ : Measure ℕ) H
      (fun h n i => shiftedCorrection (J i) h n)
      (fun h n i => cappedCorrection (J i) D K (translate h (n : ProfiniteInt)))
      hsize (fun i => hN i hpos)
  · exact mismatch_lt residueHaar H
      (fun h z i => residueCorrection (J i) (translate h z))
      (fun h z i => cappedCorrection (J i) D K (translate h z))
      hsize (fun i => (hsingle i).2)

end
end ComplexShiftLimits.CommonLive
