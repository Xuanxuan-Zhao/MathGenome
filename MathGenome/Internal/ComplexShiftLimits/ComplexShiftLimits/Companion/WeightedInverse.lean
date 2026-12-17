import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.InverseSubsequence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.Transfer
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.InverseWindows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DyadicInverse

open Filter
open scoped Topology

namespace ComplexShiftLimits.Companion.WeightedInverse

open ArrayDataSpec AnalyticDataSpec

private theorem delta_mono {N X : ℕ} (hNX : N ≤ X) (f g : ShiftSpec.Phase) :
    ShiftSpec.delta N f g ≤ ShiftSpec.delta X f g := by
  unfold ShiftSpec.delta ShiftLimits.Phase.delta
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hNX)
  · intro p _ _
    positivity

theorem weightedInverse : WeightedInverseSpec.weightedInverseStatement := by
  classical
  intro k h d δ _ hh hδ
  by_contra hfail
  let s := max 2 k
  let Bound (C : ℝ) (N : ℕ) (f : ShiftSpec.Phase) : Prop :=
    ∃ (χ : ResidueSpec.ModelCharacter) (t : ℝ),
      (χ.character.conductor : ℝ) ≤ C ∧
      |t| ≤ C * (N : ℝ) ^ s ∧ ShiftSpec.delta N f (twistPhase χ t) ≤ C
  -- Increase the proposed bound and the proposed cutoff together.
  have counterexamples (l : ℕ) :
      ∃ (N : ℕ) (ψ : PeriodicWeight d) (f : Fin k → ShiftSpec.Phase) (j : Fin k),
        l + 1 ≤ N ∧
        δ ≤ ‖weightedCorrelation N ψ h (fun i => (f i).toArithmeticSequence)‖ ∧
        ¬ Bound (l + 1 : ℝ) N (f j) := by
    by_contra hnone
    apply hfail
    refine ⟨(l + 1 : ℝ), ⟨l + 1, Nat.succ_pos _⟩, by positivity, ?_⟩
    intro N ψ f hN hcorr j
    by_contra htwist
    exact hnone ⟨N, ψ, f, j, hN, hcorr, htwist⟩
  choose N ψ f mark hN hcorr hbad using counterexamples
  have hNtop : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN (tendsto_add_atTop_nat 1)
  obtain ⟨σ, marked, e, shifts, g, w, α, γ, hσ, hmark, he, _, hg, _, _, _,
      htransfer, _, hγnorm, hγ⟩ :=
    InverseSubsequence.extract N h ψ f mark δ (fun l => by have := hN l; omega)
      hNtop hh hδ hcorr
  obtain ⟨hs, hshifts, harray⟩ := htransfer
  obtain ⟨c₀, _, hc₀, _, transfer⟩ := Transfer.transfer s hs shifts d hshifts
  have hlim : 0 < limsup (fun l => ‖weightedCorrelation ((N ∘ σ) l) w shifts
      (fun j => (g l j).toArithmeticSequence)‖) atTop := by
    simp only [Function.comp_apply, hγ.norm.limsup_eq]
    exact hδ.trans_le hγnorm
  obtain ⟨φ, z, L, hφ, hz, _, hlimits, _, K, B, hB⟩ :=
    transfer (N ∘ σ) (fun l j => (g l j).toArithmeticSequence) α w harray hlim
  let cut (l : ℕ) := N (σ (φ l))
  let phase (l : ℕ) := g (φ l) (firstSite hs)
  have hcutPos (l : ℕ) : 0 < cut l := (Nat.succ_pos _).trans_le (hN (σ (φ l)))
  have hcut : Tendsto cut atTop atTop :=
    hNtop.comp (hσ.comp hφ).tendsto_atTop
  have hc : 0 < c₀ ‖z‖ := hc₀ _ (norm_pos_iff.mpr hz)
  have hK : 0 < K := by
    have := (hB 1 le_rfl).2.2.2.1
    have := (hB 1 le_rfl).1
    omega
  -- Choose the windows after taking all the fixed-window limits.
  obtain ⟨ρ, X, _, b, _, hρ, _, _, _, _, hX⟩ :=
    InverseWindows.select s cut (fun l => (phase l).toArithmeticSequence)
      B (fun m => L m (B m)) (c₀ ‖z‖) hs hcutPos hcut
      (fun l => harray.2.2.1 (φ l) (firstSite hs)) hc
      (fun m hm => ⟨(hB m hm).1, (hB m hm).2.1⟩)
      (by
        refine ⟨1, K, by norm_num, by exact_mod_cast hK, ?_⟩
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
        obtain ⟨_, _, hlo, hhi, _⟩ := hB m hm
        simpa only [one_mul, Nat.cast_mul] using
          And.intro (show (m : ℝ) ≤ (B m : ℝ) by exact_mod_cast hlo)
            (show (B m : ℝ) ≤ ((K * m : ℕ) : ℝ) by exact_mod_cast hhi))
      (fun m hm => ⟨(hB m hm).2.2.2.2,
        hlimits m (B m) hm (hB m hm).1 (hB m hm).2.1⟩)
  let window (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)
  let scale (n : ℕ) : ℝ := (X n : ℝ)
  have hscale : Tendsto scale atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono' atTop (hX.mono fun _ hx => hx.1) (hcut.comp hρ.tendsto_atTop))
  have hwindow : Tendsto window atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hwscale : ∀ᶠ n in atTop, window n ≤ scale n :=
    hX.mono fun n hx => by
      dsimp only [window, scale]
      exact_mod_cast hx.2.1
  have hnonvanishing : ¬ Tendsto (fun n => meanLocalGowers s
      (phase (ρ n)).toArithmeticSequence (scale n) (window n)) atTop (𝓝 0) := by
    intro hzero
    have hsmall := (tendsto_order.mp hzero).2 (c₀ ‖z‖ / 8) (by positivity)
    obtain ⟨_, hlt, hle⟩ := (hsmall.and (hX.mono fun _ hx => hx.2.2.2.2.2)).exists
    exact hle.not_gt hlt
  obtain ⟨ι, hι, Q, A, D, _, hA, _, χ, t, htwist⟩ :=
    DyadicInverse.subsequence s hs (phase ∘ ρ) scale window hscale hwindow hwscale hnonvanishing
  -- Return to the counterexamples with cutoffs below their dyadic scales.
  let index (n : ℕ) := σ (φ (ρ n))
  let C : ℝ := max (Q : ℝ) (max (A * b ^ s) D)
  have hindex : StrictMono (index ∘ ι) := hσ.comp (hφ.comp (hρ.comp hι))
  have hbound : ∀ᶠ l in atTop, C ≤ (index (ι l) + 1 : ℝ) := by
    have htop : Tendsto (fun l => ((index (ι l) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hindex.tendsto_atTop
    exact (htop.eventually_ge_atTop C).mono fun _ hl => hl.trans (by linarith)
  obtain ⟨l, hx, hC⟩ := ((hι.tendsto_atTop.eventually hX).and hbound).exists
  obtain ⟨hQ, ht, hD⟩ := htwist l
  have hCq : (Q : ℝ) ≤ C := le_max_left _ _
  have hCt : A * b ^ s ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCd : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hpos : 0 < window (ι l) := by dsimp [window]; positivity
  have hratio : scale (ι l) / window (ι l) ≤ b * (cut (ρ (ι l)) : ℝ) := by
    apply (div_le_iff₀ hpos).2
    simpa only [scale, window, mul_right_comm] using hx.2.2.2.1
  have ht' : |t l| ≤ (index (ι l) + 1 : ℝ) * (cut (ρ (ι l)) : ℝ) ^ s := by
    calc
      _ ≤ A * (scale (ι l) / window (ι l)) ^ s := ht
      _ ≤ A * (b * (cut (ρ (ι l)) : ℝ)) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
          exact div_nonneg (Nat.cast_nonneg _) hpos.le) hratio _) hA.le
      _ = (A * b ^ s) * (cut (ρ (ι l)) : ℝ) ^ s := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCt.trans hC) (by positivity)
  have hd' : ShiftSpec.delta (cut (ρ (ι l))) (phase (ρ (ι l)))
      (twistPhase (χ l) (t l)) ≤ (index (ι l) + 1 : ℝ) :=
    (delta_mono (Nat.le_floor (by
      dsimp only [scale]
      exact_mod_cast hx.1)) _ _).trans (hD.trans (hCd.trans hC))
  have hmarked : phase (ρ (ι l)) = f (index (ι l)) (mark (index (ι l))) := by
    have hsite : e marked = firstSite hs := Fin.ext he
    simpa only [phase, index, hmark, hsite] using hg (φ (ρ (ι l))) marked
  apply hbad (index (ι l))
  refine ⟨χ l, t l, ?_, ht', ?_⟩
  · exact (Nat.cast_le.mpr hQ).trans (hCq.trans hC)
  · rw [hmarked] at hd'
    exact hd'

end ComplexShiftLimits.Companion.WeightedInverse
