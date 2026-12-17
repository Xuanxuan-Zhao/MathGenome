import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FullComplete
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FullFixed
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Collapse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TowerHaar
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Order.LiminfLimsup

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Strength
open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.FullComplete

open ShiftSpec ResidueSpec RadialSpec ComplexNecessitySpec ComplexModelSpec
open ApproximationSpec PhaseModelSpec StrengthSpec ConditionalStrengthSpec FullCompleteSpec

noncomputable section

open private phase_reconstruct radial_of_marked_phase from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FullFixed
open private norm_radius_limit radius_mass haarResidues from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
open private continuous_normalizedModulus tendsto_map_parameter from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
open private zero_ne_nonzero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
open private probeScores_nonempty probeScore_le_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe

private theorem cutoff_coe : Tendsto (fun N : Positive => (N : ℕ)) atTop atTop :=
  tendsto_PNat_val_atTop_atTop

private theorem cutoff_tendsto {N : ℕ → Positive}
    (h : Tendsto (fun j => (N j : ℕ)) atTop atTop) : Tendsto N atTop atTop :=
  tendsto_atTop.2 fun ⟨n, _⟩ => h.eventually_ge_atTop n

private theorem succ_cutoff : Tendsto Nat.succPNat atTop atTop :=
  OrderIso.pnatIsoNat.symm.tendsto_atTop

private theorem tendsto_cutoff_iff {E : Type*} [TopologicalSpace E] (u : Positive → E) (x : E) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun j : ℕ => u j.succPNat) atTop (𝓝 x) := by
  refine ⟨fun h => h.comp succ_cutoff, fun h => ?_⟩
  have ht := h.comp OrderIso.pnatIsoNat.tendsto_atTop
  exact ht.congr' (.of_forall fun N => congrArg u (OrderIso.pnatIsoNat.symm_apply_apply N))

private theorem full_zero : fullZeroStatement := by
  refine ⟨Collapse.identicallyZeroCollapse, ?_⟩
  intro f h₁ hf W hW
  have h := Collapse.completelyMultiplicativeCollapse f h₁ hf W hW Nat.succPNat
    (cutoff_coe.comp succ_cutoff)
  constructor
  · intro hfull
    exact (tendsto_cutoff_iff _ _).2 (h.mp
      ⟨cutoff_coe.comp succ_cutoff, hfull.comp succ_cutoff⟩)
  · intro htest
    exact (tendsto_cutoff_iff _ _).2 (h.mpr (htest.comp succ_cutoff)).2

private theorem full_radial : fullRadialNecessityStatement := by
  intro f X hf hX hn
  have h : IsOrdinaryShiftLimitAlong f Nat.succPNat X :=
    ⟨cutoff_coe.comp succ_cutoff, hX.comp succ_cutoff⟩
  obtain ⟨ha, _, _, ℓ, hℓ⟩ := radialNecessity f Nat.succPNat X hf h hn
  exact ⟨ha, ℓ, (tendsto_add_atTop_iff_nat 1).1 hℓ⟩

private theorem forget_complex_marks (f : Positive → ℂ) (N : ℕ → Positive)
    (μ : MarkedLaw ℂ) (h : IsMarkedShiftLimitAlong (fun _ => extend f) N μ) :
    IsOrdinaryShiftLimitAlong f N (μ.map fun x => x.2.2) := by
  refine ⟨h.1, ?_⟩
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 continuous_snd.snd
  exact ht.congr' (.of_forall fun j => ComplexShiftLimits.markedMarginal _ (N j))

-- A finite full radial centre leaves positive mass at live origins in every limit.
private theorem nonzero_radial_limit (f : Positive → ℂ) (N : ℕ → Positive) (ℓ : ℝ)
    (X : ProcessLaw ℂ) (hf : IsCompletelyMultiplicative f)
    (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f))
    (hc : Tendsto (radialCentre (badPrimeSet f) (goodPrimeLogs f)) atTop (𝓝 ℓ))
    (h : IsOrdinaryShiftLimitAlong f N X) : X ≠ zeroComplexLaw := by
  rintro rfl
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  have hn := norm_radius_limit f N hf h.1 ha
  have hm := tendsto_map_parameter h.2 (hc.comp h.1) continuous_normalizedModulus
  have he := tendsto_nhds_unique hm hn
  have hz := congrArg (fun μ : ProcessLaw ℝ => (μ : Measure (Path ℝ)) {x | 0 < x 0}) he
  have hr : (haarResidues.map (radialRadiusPath B a) : Measure (Path ℝ)) {x | 0 < x 0} =
      residueHaar (radialLiveSet B) := by
    rw [show radialRadiusPath B a = (fun z i => Real.exp 0 * radialRadiusPath B a z i) by simp,
      radius_mass]
  have hzero : (zeroComplexLaw.map (DriftSpec.normalizedModulus ℓ) : Measure (Path ℝ))
      {x | 0 < x 0} = 0 := by
    rw [ProbabilityMeasure.toMeasure_map]
    change ((Measure.dirac (0 : Path ℂ)).map (DriftSpec.normalizedModulus ℓ)) _ = 0
    rw [Measure.map_dirac, Measure.dirac_apply]
    simp [DriftSpec.normalizedModulus]
  change _ = (haarResidues.map (radialRadiusPath B a) : Measure (Path ℝ)) _ at hz
  rw [hzero, hr] at hz
  obtain ⟨hd, hp⟩ := RadialSeries.liveDensity B ha.1
  simp [Measure.real, ← hz] at hd
  linarith

private theorem probe_nonnegative (b : ℤ) (J : Positive) (f : Positive → ℂ) (N : Positive) :
    0 ≤ ProbeSpec.harmonicProbe b J f N := by
  obtain ⟨x, hx⟩ := probeScores_nonempty b J N f
  have hb : BddAbove {x | ∃ t ψ, ProbeSpec.IsProbeTest J N t ψ ∧
      x = ProbeSpec.probeScore b f N t ψ} :=
    ⟨1, by rintro _ ⟨_, _, h, rfl⟩; exact probeScore_le_one h⟩
  obtain ⟨t, ψ, ht, rfl⟩ := hx
  exact (norm_nonneg _).trans (le_csSup hb ⟨t, ψ, ht, rfl⟩)

private theorem probe_vanish_of_profile (b : ℤ) (f : Positive → ℂ)
    (h : Tendsto (upperProbeProfile b f Nat.succPNat) atTop (𝓝 0)) (J : Positive) :
    Tendsto (ProbeSpec.harmonicProbe b J f) atTop (𝓝 0) := by
  apply (tendsto_cutoff_iff _ _).2
  let u := fun j : ℕ => ProbeSpec.harmonicProbe b J f j.succPNat
  have hnon j : 0 ≤ u j := probe_nonnegative b J f j.succPNat
  have hu : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of_eventually_ge (.of_forall hnon)
  -- Comparison with every sufficiently large order controls this fixed order.
  have hsup : limsup u atTop ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [succ_cutoff.eventually_ge_atTop J] with k hk
    exact limsup_le_limsup (.of_forall fun j => harmonicProbeMonotone b f j.succPNat hk)
      hu.isCoboundedUnder_le
      (isBoundedUnder_of_eventually_le (.of_forall fun j : ℕ =>
        harmonicProbeLeOne b k.succPNat f j.succPNat))
  exact tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun j =>
      harmonicProbeLeOne b J f j.succPNat)) (.of_forall hnon)) hsup
    (isBoundedUnder_of_eventually_le (.of_forall fun j : ℕ =>
      harmonicProbeLeOne b J f j.succPNat)) hu

private theorem limit_of_marked_phase (f : Positive → ℂ) (g : Phase) (ℓ : ℝ)
    (hf : IsCompletelyMultiplicative f) (hg : IsPhaseExtension f g)
    (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f))
    (hc : Tendsto (radialCentre (badPrimeSet f) (goodPrimeLogs f)) atTop (𝓝 ℓ))
    (N : ℕ → Positive) (p : PhaseModelData)
    (h : IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N (phaseModelMarkedLaw p)) :
    IsOrdinaryShiftLimitAlong f N (complexModelLaw (.nonzero (badPrimeSet f) (goodPrimeLogs f) ℓ p)) :=
  forget_complex_marks f N _ (radial_of_marked_phase f g hf (phase_reconstruct f g hf hg)
    N _ ℓ ha (hc.comp h.1) h)

private theorem phase_eq_haar {p : PhaseModelData} (h : phaseModelRootOrder p = 0) : p = .haar := by
  cases p with
  | haar => rfl
  | fixed r => exact (r.ne_zero h).elim
  | moving r => exact (r.ne_zero h).elim

private theorem limit_eq_haar_of_tests (strength : harmonicPredictionStrengthStatement)
    (f : Positive → ℂ) (ℓ : ℝ) (hf : IsCompletelyMultiplicative f)
    (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f))
    (hc : Tendsto (radialCentre (badPrimeSet f) (goodPrimeLogs f)) atTop (𝓝 ℓ))
    (htest : ∀ b J : Positive, Tendsto (ProbeSpec.harmonicProbe ((b : ℕ) : ℤ) J f) atTop (𝓝 0))
    (N : ℕ → Positive) (X : ProcessLaw ℂ) (hX : IsOrdinaryShiftLimitAlong f N X) :
    X = complexModelLaw (.nonzero (badPrimeSet f) (goodPrimeLogs f) ℓ .haar) := by
  obtain ⟨c, p, hp, heq, _, hgcd⟩ :=
    strength f N X hf hX (nonzero_radial_limit f N ℓ X hf ha hc hX)
  have hp0 : phaseModelRootOrder p = 0 := by
    apply zero_dvd_iff.mp
    apply (hgcd 0).mpr
    intro n hn hpos
    let b : Positive := ⟨n, hn⟩
    have hu (k : ℕ) : lowerProbeProfile (n : ℤ) f N k = 0 :=
      ((htest b k.succPNat).comp (cutoff_tendsto hX.1)).liminf_eq
    have hfun : lowerProbeProfile (n : ℤ) f N = fun _ => 0 := funext hu
    change 0 < liminf (lowerProbeProfile (n : ℤ) f N) atTop at hpos
    rw [hfun, liminf_const] at hpos
    exact (lt_irrefl 0 hpos).elim
  have hph := phase_eq_haar hp0
  subst p
  obtain ⟨M, hM, hMc⟩ := hp.2
  have : c = ℓ := tendsto_nhds_unique hMc (hc.comp hM)
  simpa [this] using heq

private theorem tests_of_full_haar (strength : harmonicPredictionStrengthStatement)
    (f : Positive → ℂ) (ℓ : ℝ) (hf : IsCompletelyMultiplicative f)
    (hadm : IsAdmissibleComplexModel (.nonzero (badPrimeSet f) (goodPrimeLogs f) ℓ .haar))
    (hfull : IsFullShiftLimit (extend f)
      (complexModelLaw (.nonzero (badPrimeSet f) (goodPrimeLogs f) ℓ .haar))) :
    ∀ b J : Positive, Tendsto (ProbeSpec.harmonicProbe ((b : ℕ) : ℤ) J f) atTop (𝓝 0) := by
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  let X := complexModelLaw (.nonzero B a ℓ .haar)
  have hlim : IsOrdinaryShiftLimitAlong f Nat.succPNat X :=
    ⟨cutoff_coe.comp succ_cutoff, hfull.comp succ_cutoff⟩
  obtain ⟨c, p, hp, he, hprofiles, _⟩ := strength f Nat.succPNat X hf hlim
    (zero_ne_nonzero B a ℓ .haar hadm).symm
  have hagree := (Quotient.equalityOfLaws _ _ hadm hp).1 he
  have hroot : phaseModelRootOrder p = 0 := hagree.2.1.symm
  have hph := phase_eq_haar hroot
  subst p
  intro b J
  have hb : ((b : ℕ) : ℤ) ≠ 0 := by exact_mod_cast b.ne_zero
  exact probe_vanish_of_profile _ f (hprofiles _ hb).2.1 J

private theorem full_haar (strength : harmonicPredictionStrengthStatement) : fullHaarStatement := by
  intro f g ℓ hf hg hg0 B a ha hc
  let X := complexModelLaw (.nonzero B a ℓ .haar)
  obtain ⟨⟨M, hM⟩, _⟩ := (TowerHaar.towerHaar g).2.2 hg0
  have hhaar := limit_of_marked_phase f g ℓ hf hg ha hc M .haar hM
  have hadm : IsAdmissibleComplexModel (.nonzero B a ℓ .haar) :=
    ⟨ha, M, hM.1, hc.comp hM.1⟩
  have huniq (Y) (hY : IsFullShiftLimit (extend f) Y) : Y = X :=
    tendsto_nhds_unique (hY.comp (cutoff_tendsto hM.1)) hhaar.2
  refine ⟨hadm, Quotient.trivialInvariant.2 B a ℓ hadm, ⟨?_, ?_⟩, huniq⟩
  · rintro ⟨Y, hY⟩
    rw [huniq Y hY] at hY
    exact tests_of_full_haar strength f ℓ hf hadm hY
  · intro htests
    refine ⟨X, ?_⟩
    by_contra h
    obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
    obtain ⟨N, hN, hbad⟩ := exists_seq_forall_of_frequently hfreq
    obtain ⟨ν, σ, hσ, hν⟩ :=
      probabilityMeasureSubsequence (fun j => empiricalLaw g.circleExtend (N j))
    have hphase : IsShiftLimitAlong (fun _ => g.circleExtend) (N ∘ σ) ν :=
      ⟨cutoff_coe.comp (hN.comp hσ.tendsto_atTop), hν⟩
    obtain ⟨τ, p, _, _, _, _, hp, _⟩ := phaseNecessity g (N ∘ σ) ν hphase
    have hcomplex := limit_of_marked_phase f g ℓ hf hg ha hc ((N ∘ σ) ∘ τ) p hp
    have he := limit_eq_haar_of_tests strength f ℓ hf ha hc htests _ _ hcomplex
    have hconv : Tendsto (fun j => empiricalLaw (extend f) (N (σ (τ j)))) atTop (𝓝 X) := by
      change Tendsto _ _ (𝓝 (complexModelLaw (.nonzero B a ℓ .haar)))
      rw [← he]
      exact hcomplex.2
    have hu : ∀ᶠ j : ℕ in atTop, empiricalLaw (extend f) (N (σ (τ j))) ∈ U :=
      hconv.eventually hU
    obtain ⟨j, hj⟩ := hu.exists
    exact hbad (σ (τ j)) hj

private theorem exact_powers_mono_of_extension (f : Positive → ℂ) (g₁ g₂ : Phase)
    (hB : Summable (fun p : badPrimeSet f => 1 / (p.val.val : ℝ)))
    (h₁ : IsPhaseExtension f g₁) (h₂ : IsPhaseExtension f g₂) :
    ApproximationSpec.exactPowers g₁ ⊆ ApproximationSpec.exactPowers g₂ := by
  classical
  rintro b ⟨χ, w, t, hw, heq⟩
  let v : Phase := (g₂ ^ b) / (characterStar χ * twist t)
  have hv : g₂ ^ b = characterStar χ * v * twist t := by
    calc
      g₂ ^ b = v * (characterStar χ * twist t) := (div_mul_cancel _ _).symm
      _ = characterStar χ * v * twist t := by ac_rfl
  have heval (p : Nat.Primes) (hp : p ∉ badPrimeSet f) : v p.val = w p.val := by
    have hg : g₁ p.val = g₂ p.val := Subtype.ext ((h₁ p hp).trans (h₂ p hp).symm)
    have hpow : (g₁ ^ b) p.val = (g₂ ^ b) p.val := by
      change (g₁ p.val) ^ b = (g₂ p.val) ^ b
      rw [hg]
    have h := congrArg (fun x : Phase => x p.val) heq
    change (g₁ ^ b) p.val = (characterStar χ p.val * w p.val) * twist t p.val at h
    dsimp [v]
    change (g₂ ^ b) p.val / (characterStar χ p.val * twist t p.val) = w p.val
    rw [← hpow, h]
    calc
      _ = (w p.val * (characterStar χ p.val * twist t p.val)) /
          (characterStar χ p.val * twist t p.val) := by congr 1; ac_rfl
      _ = w p.val := mul_div_cancel_right _ _
  refine ⟨χ, v, t, ?_, hv⟩
  have hBad : Summable ((badPrimeSet f).indicator (fun p : Nat.Primes => 1 / (p.val : ℝ))) :=
    summable_subtype_iff_indicator.mp hB
  apply (hw.add (hBad.mul_left (Real.pi ^ 2))).of_nonneg_of_le
  · intro p
    positivity
  · intro p
    change principalAngle v p ^ 2 / (p.val : ℝ) ≤
      principalAngle w p ^ 2 / (p.val : ℝ) +
        Real.pi ^ 2 * (badPrimeSet f).indicator (fun q : Nat.Primes => 1 / (q.val : ℝ)) p
    by_cases hp : p ∈ badPrimeSet f
    · rw [Set.indicator_of_mem hp, mul_one_div]
      have h := (principalAngleSpec v p).1
      have hsq : principalAngle v p ^ 2 ≤ Real.pi ^ 2 := by
        have h' := abs_le.mpr ⟨h.1.le, h.2⟩
        simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h' 2)
      exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem hp, mul_zero, add_zero]
      exact le_of_eq (congrArg (fun z : Circle => (Complex.arg (z : ℂ)) ^ 2 / (p.val : ℝ))
        (heval p hp))

private theorem phase_independence : phaseExtensionIndependenceStatement := by
  intro f g₁ g₂ hB h₁ h₂
  exact Set.Subset.antisymm (exact_powers_mono_of_extension f g₁ g₂ hB h₁ h₂)
    (exact_powers_mono_of_extension f g₂ g₁ hB h₂ h₁)

private theorem support_is_extension (f : Positive → ℂ) : IsPhaseExtension f (supportPhase f) := by
  classical
  intro p hp
  rw [supportPhase, ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property]
  simp [p.property.pos, hp]

private theorem exact_power_cases (g : Phase) : ApproximationSpec.exactPowers g = {0} ∨
    ∃ (e : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ),
      ApproximationSpec.exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) ∧
      IsExactPretence (g ^ (e : ℕ)) χ w t := by
  classical
  by_cases hz : ApproximationSpec.exactPowers g = {0}
  · exact Or.inl hz
  obtain ⟨G, hG⟩ := ApproximationAlgebra.exactPowersSubgroup g
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top G).mp G.isAddCyclic
  have ha0 : a ≠ 0 := by
    intro h
    apply hz
    rw [← hG, ← ha, h]
    simp
  let e : Positive := ⟨a.natAbs, Int.natAbs_pos.mpr ha0⟩
  have he : ApproximationSpec.exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) := by
    rw [← hG, ← ha]
    exact congrArg (fun S : AddSubgroup ℤ => (S : Set ℤ)) (Int.zmultiples_natAbs a).symm
  have hm : ((e : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers g := by
    rw [he]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨χ, w, t, hdata⟩ := hm
  exact Or.inr ⟨e, χ, w, t, he, by simpa only [zpow_natCast] using hdata⟩

/-- The full convergence theorem conditional on the harmonic prediction strength. -/
theorem fullComplete_conditional (strength : harmonicPredictionStrengthStatement) :
    fullCompleteStatement := by
  refine ⟨full_zero, full_radial, FullFixed.fullConvergence, full_haar strength,
    phase_independence, ?_⟩
  intro f X hf hX
  by_cases hz : X = zeroComplexLaw
  · rw [hz]
    exact Quotient.trivialInvariant.1
  obtain ⟨ha, ℓ, hc⟩ := full_radial f X hf hX hz
  let g := supportPhase f
  have hg := support_is_extension f
  rcases exact_power_cases g with hzero | ⟨e, χ, w, t, he, hp⟩
  · obtain ⟨_, hE, _, hu⟩ := full_haar strength f g ℓ hf hg hzero ha hc
    rw [hu X hX]
    exact hE
  · obtain ⟨hiff, hmodel⟩ := FullFixed.fullConvergence f g e χ w t ℓ hf hg he hp ha hc
    obtain ⟨ht, c, hcentre⟩ := hiff.mp ⟨X, hX⟩
    obtain ⟨_, hY, hE⟩ := hmodel c ht hcentre
    rw [tendsto_nhds_unique hX hY]
    exact hE

end
end ComplexShiftLimits.FullComplete

theorem _root_.«ComplexShiftLimits».«FullComplete».«fullComplete» : _root_.«ComplexShiftLimits».«FullCompleteSpec».«fullCompleteStatement» :=
  @_root_.«ComplexShiftLimits».«FullComplete».«fullComplete_conditional» (@_root_.«ComplexShiftLimits».«harmonicPredictionStrength»)
