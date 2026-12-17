import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MixedInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WeightedInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ShiftLaws

open scoped BigOperators

namespace ComplexShiftLimits

open Companion.ArrayDataSpec Companion.AnalyticDataSpec MixedInverseSpec

private theorem mixedCorrelation_boundary {k : ℕ} (hk : 1 ≤ k)
    {h : Fin k → ℤ} (hh : Function.Injective h) {d : ℕ+}
    (N : ℕ+) (ψ : PeriodicWeight d) (f : Fin k → ShiftSpec.Phase) :
    ‖weightedCorrelation (N : ℕ) ψ h (fun j => (f j).toArithmeticSequence) -
      mixedCorrelation N ψ h f‖ ≤
      2 * (↑(Finset.univ.sup fun j => (-h j).toNat) : ℝ) / (N : ℕ) := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let e : Fin k ↪ ℤ := ⟨h, hh⟩
  let H := Finset.univ.map e
  let v (a : ℤ) (n : ℕ+) : ℂ := f (Function.invFun h a) (n : ℕ)
  have hv (j : Fin k) (n : ℕ+) : v (e j) n = (f j (n : ℕ) : ℂ) := by
    exact congrArg (fun i => (f i (n : ℕ) : ℂ)) (Function.leftInverse_invFun hh j)
  have hw (n : ℕ) : ‖weightAt ψ (n : ℤ)‖ ≤ 1 := by
    unfold weightAt
    exact (ψ _).property
  let A (c : ℂ) :=
    (∑ n ∈ Finset.Icc 1 (N : ℕ), weightAt ψ (n : ℤ) * ∏ j : Fin k,
      (if 0 < (n : ℤ) + h j then (f j ((n : ℤ) + h j).toNat : ℂ) else c)) /
      ((N : ℕ) : ℂ)
  let A' (c : ℂ) :=
    (∑ n ∈ Finset.Icc 1 (N : ℕ), weightAt ψ (n : ℤ) * ∏ a ∈ H,
      (if hp : 0 < (n : ℤ) + a then v a ⟨((n : ℤ) + a).toNat, by omega⟩ else c)) /
      ((N : ℕ) : ℂ)
  have hEq (c : ℂ) : A' c = A c := by
    unfold A' A H
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro j _
    rw [show e j = h j from rfl]
    split
    · exact hv j _
    · rfl
  have hA : ‖A 0 - A 1‖ ≤ 2 * (↑(Finset.univ.sup fun j => (-h j).toNat) : ℝ) / (N : ℕ) := by
    have hb := ShiftLaws.productConventionBound H N v (fun n => weightAt ψ (n : ℤ))
      (fun a _ n => (Circle.norm_coe (f (Function.invFun h a) (n : ℕ))).le)
      (fun n _ => hw n)
    change ‖A' 0 - A' 1‖ ≤ 2 * (↑(H.sup fun a => (-a).toNat) : ℝ) / (N : ℕ) at hb
    rw [hEq, hEq] at hb
    simp only [H, Finset.sup_map] at hb
    exact hb
  have hzero : weightedCorrelation (N : ℕ) ψ h (fun j => (f j).toArithmeticSequence) = A 0 :=
    rfl
  have hone : mixedCorrelation N ψ h f = A 1 := by
    unfold mixedCorrelation A
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    unfold ShiftLimits.Phase.circleExtend
    split
    · rfl
    · rename_i hn
      rw [Int.toNat_of_nonpos (le_of_not_gt hn), ShiftLimits.Phase.zero_apply, Circle.coe_one]
  rwa [hzero, hone]

private theorem delta_le_four_mul (N : ℕ) (f g : ShiftSpec.Phase) :
    ShiftSpec.delta N f g ≤ 4 * (N : ℝ) := by
  classical
  unfold ShiftSpec.delta ShiftLimits.Phase.delta
  calc
    _ ≤ ∑ _p ∈ (Finset.Icc 1 N).filter Nat.Prime, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hn : ‖(f p : ℂ) - (g p : ℂ)‖ ≤ 2 := by
        have h := norm_sub_le (f p : ℂ) (g p : ℂ)
        norm_num [Circle.norm_coe] at h
        exact h
      have hsq := pow_le_pow_left₀ (norm_nonneg ((f p : ℂ) - (g p : ℂ))) hn 2
      exact (div_le_self (by positivity) hp').trans (by norm_num at hsq ⊢; exact hsq)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm (4 : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact_mod_cast (Finset.card_filter_le (s := Finset.Icc 1 N) (p := Nat.Prime)).trans
        (by simp)


theorem mixedInverse : MixedInverseSpec.mixedInverseStatement := by
  intro k h d δ hk hh hδ
  obtain ⟨A, N₀, hA, hinv⟩ :=
    Companion.WeightedInverse.weightedInverse k h d (δ / 2) hk hh (by positivity)
  let B : ℕ := Finset.univ.sup fun j => (-h j).toNat
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * (B : ℝ) / δ)
  let T := max (N₀ : ℕ) M
  let C := max A (max 1 (4 * (T : ℝ)))
  have hAC : A ≤ C := le_max_left _ _
  have h1C : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hTC : 4 * (T : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := hA.trans_le hAC
  refine ⟨C, hC, ?_⟩
  intro N ψ f hcorr j
  by_cases hlarge : T ≤ (N : ℕ)
  · have hN : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast N.property
    have hMN : (M : ℝ) ≤ ((N : ℕ) : ℝ) := by
      exact_mod_cast (le_max_right (N₀ : ℕ) M).trans hlarge
    have herror : 2 * (B : ℝ) / ((N : ℕ) : ℝ) ≤ δ / 2 := by
      have hthreshold := (div_le_iff₀ hδ).mp (hM.trans hMN)
      apply (div_le_iff₀ hN).mpr
      nlinarith only [hthreshold]
    let z := weightedCorrelation (N : ℕ) ψ h (fun i => (f i).toArithmeticSequence)
    let w := mixedCorrelation N ψ h f
    have hb : ‖z - w‖ ≤ δ / 2 :=
      (mixedCorrelation_boundary hk hh N ψ f).trans herror
    have hz : δ / 2 ≤ ‖z‖ := by
      have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
        rw [norm_sub_rev z w]
        calc
          ‖w‖ = ‖z + (w - z)‖ := by rw [add_comm z, sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      change δ ≤ ‖w‖ at hcorr
      linarith
    obtain ⟨χ, t, hχ, ht, hd⟩ :=
      hinv (N : ℕ) ψ f ((le_max_left (N₀ : ℕ) M).trans hlarge) hz j
    exact ⟨χ, t, hχ.trans hAC,
      ht.trans (mul_le_mul_of_nonneg_right hAC (by positivity)), hd.trans hAC⟩
  · let χ : ResidueSpec.ModelCharacter := LocalUniformity.ModelSpec.zeroPair.xi
    refine ⟨χ, 0, ?_, by rw [abs_zero]; positivity, ?_⟩
    · rw [show χ.character.conductor = 1 from χ.primitive, Nat.cast_one]
      exact h1C
    · have hNT : ((N : ℕ) : ℝ) ≤ (T : ℝ) :=
        Nat.cast_le.mpr (le_of_lt (lt_of_not_ge hlarge))
      exact (delta_le_four_mul _ _ _).trans ((mul_le_mul_of_nonneg_left hNT (by norm_num)).trans hTC)

end ComplexShiftLimits
