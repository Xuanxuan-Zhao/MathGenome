import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Strength
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProbeUpper
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProbeLower
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits

noncomputable section

open ShiftSpec (Positive Path ProcessLaw IsCompletelyMultiplicative IsOrdinaryShiftLimitAlong
  IsFullShiftLimit extend uniformPrefix empiricalLaw)
open ShiftLimits.ProcessSpec (shiftedRow)
open ComplexModelSpec (zeroComplexLaw IsAdmissibleComplexModel complexModelLaw)
open ConditionalStrengthSpec (strictPast otherSites HasPositiveIndexGCD)
open ComplexNecessitySpec (badPrimeSet goodPrimeLogs)
open StrengthSpec

open private probe_nonneg observedNorm_model from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProbeLower
open private probeScore_le_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe
open private rootedGCD from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
open private integral_uniformPrefix_eq_sum from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

private theorem outerProbeLimits
    {f : Positive → ℂ} {N : ℕ → Positive} {X : ProcessLaw ℂ}
    (hf : IsCompletelyMultiplicative f) (hX : IsOrdinaryShiftLimitAlong f N X)
    (hnz : X ≠ zeroComplexLaw) {b : ℤ} (hb : b ≠ 0) {I : Set ℤ}
    (hI : I ∈ ({strictPast, otherSites} : Set (Set ℤ))) :
    let a := ProbeUpperSpec.observedHarmonicNorm X I b
    Tendsto (lowerProbeProfile b f N) atTop (𝓝 a) ∧
      Tendsto (upperProbeProfile b f N) atTop (𝓝 a) := by
  let a := ProbeUpperSpec.observedHarmonicNorm X I b
  let u (k j : ℕ) := harmonicProbe b k.succPNat f (N j)
  have hUpper (k : ℕ) : IsBoundedUnder (· ≤ ·) atTop (u k) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun j => harmonicProbeLeOne b k.succPNat f (N j))
  have hLower (k : ℕ) : IsBoundedUnder (· ≥ ·) atTop (u k) :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun j => probe_nonneg b k.succPNat (N j) f)
  have hmono : Monotone (lowerProbeProfile b f N) := by
    intro k l hkl
    exact liminf_le_liminf
      (Eventually.of_forall fun j => harmonicProbeMonotone b f (N j)
        (show k.succPNat ≤ l.succPNat from Nat.succ_le_succ hkl))
      (hLower k) (hUpper l).isCoboundedUnder_flip
  have hle (k : ℕ) : lowerProbeProfile b f N k ≤ upperProbeProfile b f N k :=
    liminf_le_limsup (hUpper k) (hLower k)
  have hupper (k : ℕ) : upperProbeProfile b f N k ≤ a :=
    probeUpper f N X b k.succPNat hf hX hnz hb I hI
  -- A persistent deficit gives arbitrarily late bad cutoffs at each order.
  have hnear (c : ℝ) (hc : c < a) : ∃ k, c < lowerProbeProfile b f N k := by
    by_contra! hfail
    obtain ⟨d, hcd, hda⟩ := exists_between hc
    have hbad (k : ℕ) : ∃ j, k ≤ j ∧ u k j < d :=
      frequently_atTop.mp (frequently_lt_of_liminf_lt
        (hUpper k).isCoboundedUnder_flip ((hfail k).trans_lt hcd)) k
    choose σ hσ hscore using hbad
    have hσtop : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
    have hsub : IsOrdinaryShiftLimitAlong f (N ∘ σ) X :=
      ⟨hX.1.comp hσtop, hX.2.comp hσtop⟩
    have hbudget : Tendsto (fun j : ℕ => (j.succPNat : ℕ)) atTop atTop :=
      tendsto_add_atTop_nat 1
    have hl : a ≤ liminf (fun j => u j (σ j)) atTop :=
      probeLower f (N ∘ σ) Nat.succPNat X hf hsub hnz hbudget b hb I hI
    have hl' := eventually_lt_of_lt_liminf (hda.trans_le hl)
      (isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun j => probe_nonneg b j.succPNat (N (σ j)) f))
    obtain ⟨j, hj⟩ := hl'.exists
    exact (not_lt_of_ge (hscore j).le) hj
  have hlim : Tendsto (lowerProbeProfile b f N) atTop (𝓝 a) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨k, hk⟩ := hnear c hc
      exact (eventually_ge_atTop k).mono fun l hl => hk.trans_le (hmono hl)
    · exact Eventually.of_forall fun k => ((hle k).trans (hupper k)).trans_lt hc
  exact ⟨hlim, tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hle hupper⟩

private theorem strengthGCD {B a ℓ phase}
    (hadm : IsAdmissibleComplexModel (.nonzero B a ℓ phase))
    (hδ : 0 < RadialSpec.radialDensity B) (s : ℤ → ℝ)
    (hs : ∀ b, b ≠ 0 → s b = modelStrength B phase b) :
    HasPositiveIndexGCD s (PhaseModelSpec.phaseModelRootOrder phase) := by
  cases phase with
  | haar =>
      intro d
      refine ⟨fun _ n hn hpos => ?_, fun _ => dvd_zero d⟩
      rw [hs _ (by exact_mod_cast hn.ne')] at hpos
      exact (lt_irrefl (0 : ℝ) hpos).elim
  | fixed r χ w t η =>
      exact rootedGCD hδ ComplexShiftLimits.fixedNoise hs
  | moving r χ w d β ρ =>
      exact rootedGCD hδ hadm.2.1.2.2 hs

theorem harmonicPredictionStrength : harmonicPredictionStrengthStatement := by
  intro f N X hf hX hnz
  obtain ⟨hB, _, hδ, ℓ, phase, _, _, _, _, hphase, _, _, _, hmodel⟩ :=
    complexNecessity f N X hf hX hnz
  have hadm : IsAdmissibleComplexModel (.nonzero (badPrimeSet f) (goodPrimeLogs f) ℓ phase) :=
    ⟨hB, hphase⟩
  have hnorm (I : Set ℤ) (hI : I ∈ ({strictPast, otherSites} : Set (Set ℤ)))
      (b : ℤ) (hb : b ≠ 0) :
      ProbeUpperSpec.observedHarmonicNorm X I b = modelStrength (badPrimeSet f) phase b := by
    rw [hmodel]
    have h := observedNorm_model hadm hI hb
    cases phase <;> exact h
  have hp (b : ℤ) (hb : b ≠ 0) := hnorm strictPast (by simp) b hb
  have ho (b : ℤ) (hb : b ≠ 0) := hnorm otherSites (by simp) b hb
  have hlim (b : ℤ) (hb : b ≠ 0) :
      Tendsto (lowerProbeProfile b f N) atTop (𝓝 (modelStrength (badPrimeSet f) phase b)) ∧
      Tendsto (upperProbeProfile b f N) atTop (𝓝 (modelStrength (badPrimeSet f) phase b)) := by
    rw [← hp b hb]
    exact outerProbeLimits hf hX hnz hb (I := strictPast) (by simp)
  refine ⟨ℓ, phase, hadm, hmodel, fun b hb => ⟨(hlim b hb).1, (hlim b hb).2, hp b hb, ho b hb⟩, ?_⟩
  exact strengthGCD hadm hδ _ fun b hb => (hlim b hb).1.liminf_eq

private def reciprocal (n : Positive) : ℂ := ((n : ℕ) : ℂ)⁻¹

private theorem reciprocalRows :
    Tendsto (shiftedRow (extend reciprocal)) atTop (𝓝 (0 : Path ℂ)) := by
  refine tendsto_pi_nhds.mpr fun h => ?_
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + (h : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => Complex.ofReal (((n : ℝ) + (h : ℝ))⁻¹))
      atTop (𝓝 (Complex.ofReal 0)) :=
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp ht)
  rw [Complex.ofReal_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop (h.natAbs + 1)] with n hn
  have hn' : (0 : ℤ) < (n : ℤ) + h := by omega
  have heq : ((((n : ℤ) + h).toNat : ℕ) : ℂ) = (n : ℂ) + (h : ℂ) := by
    calc
      _ = (((((n : ℤ) + h).toNat : ℕ) : ℤ) : ℂ) := (Int.cast_natCast _).symm
      _ = _ := by rw [Int.toNat_of_nonneg hn'.le, Int.cast_add, Int.cast_natCast]
  change Complex.ofReal (((n : ℝ) + (h : ℝ))⁻¹) =
    ShiftSpec.extend reciprocal ((n : ℤ) + h)
  rw [ShiftSpec.extend, dite_eq_left hn']
  simp only [reciprocal, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_intCast]
  change (↑n + ↑h : ℂ)⁻¹ = (↑((n : ℤ) + h).toNat : ℂ)⁻¹
  rw [heq]

private theorem reciprocalFullLimit : IsFullShiftLimit (extend reciprocal) zeroComplexLaw := by
  change Tendsto (empiricalLaw (extend reciprocal)) atTop (𝓝 zeroComplexLaw)
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
  let a := extend reciprocal
  have hN : Tendsto (fun N : Positive => (N : ℕ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun k => ⟨k.succPNat, fun N hN => ?_⟩
    exact (Nat.le_succ k).trans hN
  have hav := ((g.continuous.tendsto (0 : Path ℂ)).comp
    (reciprocalRows.comp (tendsto_add_atTop_nat 1))).cesaro.comp hN
  change Tendsto (fun N : Positive =>
      ∫ x, g x ∂(empiricalLaw a N : Measure (Path ℂ))) atTop
    (𝓝 (∫ x, g x ∂Measure.dirac (0 : Path ℂ)))
  rw [integral_dirac]
  refine hav.congr fun N => ?_
  rw [show (empiricalLaw a N : Measure (Path ℂ)) =
    (uniformPrefix N : Measure ℕ).map (shiftedRow a) from rfl]
  rw [integral_map (measurable_of_countable _).aemeasurable g.continuous.aestronglyMeasurable,
    integral_uniformPrefix_eq_sum, div_eq_inv_mul]
  rfl

private theorem integral_norm_condExp_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (G : MeasurableSpace Ω) {f : Ω → ℂ} (hf : f =ᵐ[P] 0) :
    (∫ x, ‖P[f | G] x‖ ∂P) = 0 := by
  have h := condExp_congr_ae (m := G) hf
  rw [condExp_zero] at h
  calc
    _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae (h.mono fun x hx => by
      rw [hx, Pi.zero_apply, norm_zero])
    _ = 0 := integral_zero _ _

private theorem zeroObservedNorm (I : Set ℤ) (b : ℤ) :
    ProbeUpperSpec.observedHarmonicNorm zeroComplexLaw I b = 0 := by
  let P : Measure (ℤ → ℂ) := Measure.dirac 0
  have hraw : (fun y : ℤ → ℂ => phaseHarmonic b (y 0)) =ᵐ[P] (0 : (ℤ → ℂ) → ℂ) := by
    have h := ae_eq_dirac (a := (0 : ℤ → ℂ)) (fun y : ℤ → ℂ => phaseHarmonic b (y 0))
    have hz : phaseHarmonic b ((0 : ℤ → ℂ) 0) = 0 := by
      simp [phaseHarmonic, ProbeSpec.phaseHarmonic]
    rw [hz] at h
    exact h
  have hAE : ae P.completion = ae P := Measure.ae_completion P
  have hc : ∀ᶠ y : NullMeasurableSpace (ℤ → ℂ) P in ae P.completion,
      phaseHarmonic b ((show ℤ → ℂ from y) 0) = 0 := by
    rw [hAE]
    exact hraw
  exact @integral_norm_condExp_zero (NullMeasurableSpace (ℤ → ℂ) P) _
    P.completion (@EntropySpec.observedField (ℤ → ℂ) ℂ MeasurableSpace.pi _ P id I)
    (fun y => phaseHarmonic b ((show ℤ → ℂ from y) 0)) hc

theorem reciprocalZeroLimit : reciprocalZeroLimitStatement := by
  change IsCompletelyMultiplicative reciprocal ∧ IsFullShiftLimit (extend reciprocal) zeroComplexLaw ∧ _
  refine ⟨?_, reciprocalFullLimit, fun b _ => ⟨?_, zeroObservedNorm strictPast b,
    zeroObservedNorm otherSites b⟩⟩
  · intro m n
    simp [reciprocal, PNat.mul_coe, mul_comm]
  · intro J N
    apply le_antisymm (harmonicProbeLeOne b J reciprocal N)
    have htest : IsProbeTest J N 0 (fun _ => 1) :=
      ⟨by simp, fun _ => rfl, by simp⟩
    have hB (n : Positive) : phaseHarmonic b (reciprocal n) = 1 := by
      have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.pos.ne'
      simp [phaseHarmonic, ProbeSpec.phaseHarmonic, reciprocal, hn, norm_inv]
    have htwist (k : ℕ) : ((ShiftSpec.twist 0) (k + 1) : ℂ) = 1 := by
      change (Circle.exp ((0 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) : ℂ) = 1
      simp
    have hs : probeScore b reciprocal N 0 (fun _ => 1) = 1 := by
      have hN : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.pos.ne'
      simp [probeScore, ProbeSpec.probeScore, hB, htwist, hN]
    unfold ProbeSpec.harmonicProbe
    apply le_csSup (show BddAbove _ from ⟨1, ?_⟩)
    · exact ⟨0, fun _ => 1, htest, hs.symm⟩
    · rintro _ ⟨t, ψ, ht, rfl⟩
      exact probeScore_le_one ht

end
end ComplexShiftLimits
