import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.Transfer
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayPrefixLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayLimitTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.TransferBand

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace ComplexShiftLimits.Companion.Transfer

open OrdinaryV89 (ProfiniteInt)
open OrdinaryV89.AffineModelSpec (CorrelationData)
open OrdinaryV89.AffineRecords (residueWeight)
open ArrayDataSpec
open ArrayLimitTestsSpec (periodicResidueWeight)

private theorem weight_norm_le {d : ℕ+} (ψ : PeriodicWeight d) (n : ℤ) :
    ‖weightAt ψ n‖ ≤ 1 := by
  unfold weightAt
  exact (ψ _).property

private theorem residueWeight_eq {d : ℕ+} (ψ : PeriodicWeight d) (z : ProfiniteInt) :
    residueWeight (fun n : ℕ => weightAt ψ (n : ℤ)) d z = periodicResidueWeight ψ z := by
  let : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  let r := ProfiniteInt.residue d z
  change weightAt ψ ((OrdinaryV89.AffineRecords.positiveRepresentative d r : ℕ) : ℤ) =
    weightAt ψ (r.val : ℤ)
  unfold OrdinaryV89.AffineRecords.positiveRepresentative
  split_ifs with hr
  · unfold weightAt
    simp [hr]
  · rfl

private theorem subsequence_array {k : ℕ} {N : ℕ → ℕ}
    {v : ℕ → Fin k → OrdinaryV89.ArithmeticSequence} {α : Fin k → ShiftSpec.Phase}
    (H : ArrayHypothesis N v α) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ArrayHypothesis (N ∘ φ) (v ∘ φ) α :=
  ⟨fun l => H.1 (φ l), H.2.1.comp hφ.tendsto_atTop, fun l => H.2.2.1 (φ l),
    fun j c A hA => (H.2.2.2 j c A hA).comp hφ.tendsto_atTop⟩

private theorem power_bound {e : ℕ} (he : e ≠ 0)
    {a C x : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (hx : 0 ≤ x)
    (h : a ≤ C * x ^ (e⁻¹ : ℝ)) : (a / C) ^ e / 4 ≤ x / 4 := by
  have hdiv : a / C ≤ x ^ (e⁻¹ : ℝ) := (div_le_iff₀ hC).2 (by simpa [mul_comm] using h)
  have hp := pow_le_pow_left₀ (div_nonneg ha hC.le) hdiv e
  rw [Real.rpow_inv_natCast_pow hx he] at hp
  exact div_le_div_of_nonneg_right hp (by norm_num)

private theorem exists_dyadic_between {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : ℕ, n ≤ 2 ^ b ∧ 2 ^ b ≤ 2 * n := by
  have hex : ∃ b : ℕ, n ≤ 2 ^ b := ⟨n, Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hb : Nat.find hex with _ | b
  · simp only [pow_zero]
    omega
  · have hprev : ¬ n ≤ 2 ^ b := Nat.find_min hex (by omega)
    rw [pow_succ]
    omega

private theorem comparable_prefixes {c C : ℝ} {L : ℕ → ℕ → ℝ}
    (hc : 0 < c)
    (h : ∀ m B : ℕ, 1 ≤ m → 4 * m ≤ B → 64 ≤ B → (∃ b : ℕ, B = 2 ^ b) →
      c ≤ L m B + C * (m : ℝ) / (B : ℝ)) :
    ∃ (K : ℕ) (Bₘ : ℕ → ℕ), ∀ m : ℕ, 1 ≤ m →
      64 ≤ Bₘ m ∧ (∃ b : ℕ, Bₘ m = 2 ^ b) ∧
      m ≤ Bₘ m ∧ Bₘ m ≤ K * m ∧ c / 2 ≤ L m (Bₘ m) := by
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (2 * C / c)
  let T := max 64 T₀
  have hT : 64 ≤ T := le_max_left ..
  have hTc : 2 * C / c ≤ (T : ℝ) := hT₀.trans (by exact_mod_cast le_max_right 64 T₀)
  have hchoose (m : ℕ) (hm : 1 ≤ m) :
      ∃ b : ℕ, T * m ≤ 2 ^ b ∧ 2 ^ b ≤ 2 * (T * m) :=
    exists_dyadic_between (Nat.mul_le_mul (by omega : 1 ≤ T) hm)
  classical
  let b (m : ℕ) := if hm : 1 ≤ m then (hchoose m hm).choose else 0
  refine ⟨2 * T, fun m => 2 ^ b m, ?_⟩
  intro m hm
  have hb : T * m ≤ 2 ^ b m ∧ 2 ^ b m ≤ 2 * (T * m) := by
    simpa only [b, dite_eq_left hm] using (hchoose m hm).choose_spec
  have hB : 64 ≤ 2 ^ b m := le_trans (by simpa using Nat.mul_le_mul hT hm) hb.1
  have hmB : 4 * m ≤ 2 ^ b m := le_trans (Nat.mul_le_mul_right m (by omega)) hb.1
  have hmB' : m ≤ 2 ^ b m := by omega
  refine ⟨hB, ⟨b m, rfl⟩, hmB', by simpa only [mul_assoc] using hb.2, ?_⟩
  have hcast : (T : ℝ) * (m : ℝ) ≤ ((2 ^ b m : ℕ) : ℝ) := by exact_mod_cast hb.1
  have hBpos : 0 < ((2 ^ b m : ℕ) : ℝ) := by positivity
  have hcost : C * (m : ℝ) / ((2 ^ b m : ℕ) : ℝ) ≤ c / 2 := by
    apply (div_le_iff₀ hBpos).2
    have hTprod : 2 * C ≤ (T : ℝ) * c := (div_le_iff₀ hc).1 hTc
    have hleft := mul_le_mul_of_nonneg_right hTprod (Nat.cast_nonneg m)
    have hright := mul_le_mul_of_nonneg_right hcast hc.le
    nlinarith only [hleft, hright]
  linarith [h m (2 ^ b m) hm hmB hB ⟨b m, rfl⟩]

theorem transfer : TransferSpec.transferStatement := by
  intro k hk h d hh
  let h' (j : Fin k) := h j - h (firstSite hk)
  have hh' : Function.Injective h' := fun _ _ he => hh (sub_left_injective he)
  have hzero (j : Fin k) (hj : j.val = 0) : h' j = 0 := by
    have he : j = firstSite hk := Fin.ext hj
    simp [h', he]
  obtain ⟨C₁, C₂, hC₁, hC₂, hband⟩ := TransferBand.transferBand k hk
  obtain ⟨C, hC, hband⟩ := hband h' d hh' hzero
  let c₀ (r : ℝ) := (((r / (2 * C)) ^ (2 ^ k : ℕ)) / C₁) ^ (2 ^ k : ℕ) / 4
  have hc₀ (r : ℝ) (hr : 0 < r) : 0 < c₀ r := by
    dsimp [c₀]
    positivity
  refine ⟨c₀, C₂ / 4, hc₀, by positivity, ?_⟩
  intro N v α ψ H hlim
  have Hfull : TransferHypotheses N h v α := ⟨hk, hh, H⟩
  obtain ⟨φ, hφ, γ, L, hγ, hcorr, hcorr', hwin⟩ :=
    ArrayExtraction.commonSubsequence ψ Hfull hlim
  have Hφ := subsequence_array H hφ
  obtain ⟨τ, M, hτ, hprefix⟩ :=
    ArrayPrefixLimits.extraction hk α (v ∘ φ) Hφ.2.2.1 (N ∘ φ) Hφ.1 Hφ.2.1
  let σ := φ ∘ τ
  have hσ := hφ.comp hτ
  have Hσ := subsequence_array H hσ
  let ψ' := ArrayExtractionSpec.translatedWeight ψ (h (firstSite hk))
  have H' : TransferHypotheses (N ∘ σ) h' (v ∘ σ) α := ⟨hk, hh', Hσ⟩
  obtain ⟨e, P, A, _, _, _, _, _, hdecode⟩ := ArrayModel.model hk α (v ∘ σ) (N ∘ σ) Hσ M hprefix
  have hdecoded := ArrayLimitTests.correlation α (v ∘ σ) (N ∘ σ) h' ψ' H' M
    (hzero (firstSite hk) rfl) hprefix e A hdecode γ (hcorr'.comp hτ.tendsto_atTop)
  let data : CorrelationData k :=
    { shifts := h'
      distinct := hh'
      first_zero := hzero
      weight := fun n => weightAt ψ' (n : ℤ)
      oneBounded := fun n _ => weight_norm_le ψ' n
      period := d
      periodic := fun n _ => by
        have he : (((n + (d : ℕ) : ℕ) : ℤ) : ZMod (d : ℕ)) = ((n : ℤ) : ZMod (d : ℕ)) := by
          simp
        unfold weightAt
        simp only [he] }
  have hmodel := (hband e A data γ rfl rfl (by
    simpa only [data, residueWeight_eq] using hdecoded) hγ)
  have hbridge : ∀ m B : ℕ, 1 ≤ m → 4 * m ≤ B → 64 ≤ B → (∃ b : ℕ, B = 2 ^ b) →
      c₀ ‖γ‖ ≤ L m B + (C₂ / 4) * (m : ℝ) / (B : ℝ) := by
    intro m B hm hmB hB hd
    have hL := tendsto_nhds_unique ((hwin m B hm hB hd).comp hτ.tendsto_atTop)
      (ArrayLimitTests.window hk α (v ∘ σ) (N ∘ σ) Hσ M hprefix e A hdecode m B hm hB hd)
    have hb := hmodel.2 B ⟨hB, hd⟩ m hm hmB
    rw [firstSite] at hL
    rw [← hL] at hb
    have hLnonneg : 0 ≤ L m B := by
      rw [hL]
      exact integral_nonneg fun _ => Real.rpow_nonneg
        (LocalUniformity.Box.intervalCube_nonneg (OrdinaryV89.blockInterval m) _
          (by omega : 0 < k)).2 _
    have hx : 0 ≤ 4 * L m B + C₂ * (m : ℝ) / (B : ℝ) := by positivity
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 ^ k : ℝ) := by norm_cast
    have hbound := power_bound (e := 2 ^ k) (by positivity)
      hmodel.1.le hC₁ hx (by simpa only [hcast] using hb)
    dsimp [c₀]
    calc
      _ ≤ (4 * L m B + C₂ * (m : ℝ) / (B : ℝ)) / 4 := hbound
      _ = _ := by ring
  have hc := hc₀ ‖γ‖ (norm_pos_iff.mpr hγ)
  exact ⟨σ, γ, L, hσ, hγ, hcorr.comp hτ.tendsto_atTop,
    fun m B hm hB hd => (hwin m B hm hB hd).comp hτ.tendsto_atTop, hbridge,
    comparable_prefixes hc hbridge⟩

end ComplexShiftLimits.Companion.Transfer
