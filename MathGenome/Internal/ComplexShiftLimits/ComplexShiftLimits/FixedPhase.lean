import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.FixedPhase

open ShiftSpec ResidueSpec ApproximationSpec PhaseModelSpec PolynomialSpec PowerIndexSpec
open ShiftLimits.ProcessSpec (iid)
open private movingPartsLimit liftParts markedObservation retainOrdinary powerExtend
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
open private phaseMarginalPrefix from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord

theorem positiveGenerator : FixedPhaseSpec.positiveGeneratorStatement :=
  ⟨ExactLimits.limitSet, ExactLimits.markedLimit, ExactLimits.fullConvergence⟩

private theorem fullAlong {f : Phase} {X : ProcessLaw Circle}
    (hX : IsFullShiftLimit f.circleExtend X) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    IsShiftLimitAlong (fun _ => f.circleExtend) N X := by
  refine ⟨hN, hX.comp ?_⟩
  exact tendsto_atTop.2 fun b => hN.eventually_ge_atTop (b : ℕ)

private theorem delta_le_of_le {M N : ℕ} (h : M ≤ N) (a b : Phase) :
    delta M a b ≤ delta N a b := by
  change ShiftLimits.Phase.delta M a b ≤ ShiftLimits.Phase.delta N a b
  unfold ShiftLimits.Phase.delta
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans h⟩, hp.2⟩
  · intro p _ _
    positivity

/-- The positive cutoffs agree eventually with the floor of the frequency root. -/
private theorem recut (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ)
    (habs : Tendsto (fun j => |t j|) atTop atTop)
    (hheight : ∀ᶠ j in atTop, |t j| ≤ ((N j : ℕ) : ℝ) ^ C)
    (l : Positive) (hl : C ≤ (l : ℕ)) :
    ∃ M : ℕ → Positive, (∀ j, (M j : ℕ) ≤ (N j : ℕ)) ∧
      Tendsto (fun j => (M j : ℕ)) atTop atTop ∧
      Tendsto (fun j => |t j| / (((M j : ℕ) : ℝ) ^ (l : ℕ))) atTop (𝓝 1) := by
  let x (j : ℕ) := |t j| ^ (1 / ((l : ℕ) : ℝ))
  have hlpos : 0 < ((l : ℕ) : ℝ) := by exact_mod_cast l.pos
  have hx : Tendsto x atTop atTop := (tendsto_rpow_atTop (one_div_pos.mpr hlpos)).comp habs
  have hxpow (j : ℕ) : x j ^ (l : ℕ) = |t j| := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (abs_nonneg _), one_div_mul_cancel (ne_of_gt hlpos),
      Real.rpow_one]
  let M (j : ℕ) : Positive := ⟨min (N j : ℕ) (max 1 ⌊x j⌋₊), by positivity⟩
  have hM : ∀ᶠ j in atTop, (M j : ℕ) = ⌊x j⌋₊ := by
    filter_upwards [hheight, hx.eventually_ge_atTop 1] with j hj hxj
    have hNx : 1 ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast N j |>.pos
    have hb : |t j| ≤ ((N j : ℕ) : ℝ) ^ (l : ℕ) :=
      hj.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hNx hl)
    have hle : x j ≤ ((N j : ℕ) : ℝ) := by
      by_contra! h
      exact (not_lt_of_ge hb) (by
        rw [← hxpow]
        exact pow_lt_pow_left₀ h (by positivity) l.pos.ne')
    have hfloor : ⌊x j⌋₊ ≤ (N j : ℕ) :=
      (Nat.floor_le_floor hle).trans (by simp)
    have hone : 1 ≤ ⌊x j⌋₊ := (Nat.le_floor_iff (by positivity)).2 (by simpa using hxj)
    change min (N j : ℕ) (max 1 ⌊x j⌋₊) = _
    rw [max_eq_right hone, min_eq_right hfloor]
  have hMt : Tendsto (fun j => (M j : ℕ)) atTop atTop :=
    (tendsto_nat_floor_atTop.comp hx).congr' (hM.mono fun _ hj => hj.symm)
  have hRatio : Tendsto (fun j => ((M j : ℕ) : ℝ) / x j) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop.comp hx).congr'
      (hM.mono fun j hj => by simp only [Function.comp_apply, hj])
  have hInv : Tendsto (fun j => x j / ((M j : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hRatio.inv₀ (by norm_num)
  refine ⟨M, fun j => min_le_left _ _, hMt, ?_⟩
  simpa only [div_pow, hxpow, one_pow] using hInv.pow (l : ℕ)

private theorem eventually_signed_subsequence (t : ℕ → ℝ) :
    ∃ (σ : ℕ → ℕ) (s : ℝ), Tendsto σ atTop atTop ∧ (s = 1 ∨ s = -1) ∧
      ∀ᶠ j in atTop, t (σ j) = s * |t (σ j)| := by
  by_cases hp : ∀ᶠ j in atTop, 0 ≤ t j
  · exact ⟨id, 1, tendsto_id, Or.inl rfl, hp.mono fun j hj => by simp [abs_of_nonneg hj]⟩
  · have hn : ∃ᶠ j in atTop, t j < 0 := by simpa only [Filter.Frequently, not_lt] using hp
    obtain ⟨σ, hσ, hneg⟩ := exists_seq_forall_of_frequently hn
    exact ⟨σ, -1, hσ, Or.inr rfl, Eventually.of_forall fun j => by simp [abs_of_neg (hneg j)]⟩

private theorem movingFullImpossible (f : Phase) (X : ProcessLaw Circle)
    (hX : IsFullShiftLimit f.circleExtend X)
    (r : Positive) (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (ρ : ProbabilityMeasure Circle)
    (hadm : IsAdmissiblePhaseModel (.moving r χ w d β ρ))
    (hr : (r : ℕ) = powerIndex X) (hmodel : X = phaseModelLaw (.moving r χ w d β ρ))
    (N : ℕ → Positive) (t : ℕ → ℝ)
    (ha : IsFixedCharacterApproximation (f ^ (r : ℕ)) N χ t)
    (hs : HasPolynomialScale d β N t)
    (hrow : ShiftLimits.Phase.RowConditions (fun j => (N j : ℕ))
      (movingResidual (f ^ (r : ℕ)) χ w t)) : False := by
  let v := f ^ (r : ℕ)
  obtain ⟨C, hC⟩ := ha.2
  have habs : Tendsto (fun j => |t j|) atTop atTop := by
    refine tendsto_atTop_mono' _ (Eventually.of_forall ?_) hs.1
    intro j
    have hN : 1 ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast N j |>.pos
    exact div_le_self (abs_nonneg _) (one_le_pow₀ hN)
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let l : Positive := ⟨max k (d : ℕ) + 1, by positivity⟩
  have hdl : (d : ℕ) < (l : ℕ) := Nat.lt_succ_of_le (le_max_right _ _)
  have hkl : k ≤ (l : ℕ) := (le_max_left k (d : ℕ)).trans (Nat.le_succ _)
  have hCl : C ≤ ((l : ℕ) : ℝ) := hk.le.trans (by exact_mod_cast hkl)
  obtain ⟨M, hMN, hM, hrat⟩ := recut N t C habs (hC.mono fun _ h => h.2) l hCl
  have hMr : Tendsto (fun j => ((M j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hfirst : Tendsto (fun j => |t j| / (((M j : ℕ) : ℝ) ^ ((l : ℕ) - 1))) atTop atTop := by
    refine (hrat.pos_mul_atTop zero_lt_one hMr).congr' (Eventually.of_forall fun j => ?_)
    have hn : ((M j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (M j).pos.ne'
    rw [show (l : ℕ) = (l : ℕ) - 1 + 1 by have := l.pos; omega, pow_succ]
    simp only [Nat.add_one_sub_one]
    field_simp
  have hheight : ∀ᶠ j in atTop, |t j| ≤ ((M j : ℕ) : ℝ) ^ ((l : ℕ) + 1) := by
    filter_upwards [hrat.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
      hMr.eventually_ge_atTop 2] with j hj hMj
    have hp : 0 < ((M j : ℕ) : ℝ) ^ (l : ℕ) := by positivity
    rw [pow_succ]
    exact (le_of_lt ((div_lt_iff₀ hp).1 hj)).trans (by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hMj hp.le)
  have hcut : IsFixedCharacterApproximation v M χ t := by
    let D := max C (((l : ℕ) : ℝ) + 1)
    refine ⟨hM, D, ?_⟩
    filter_upwards [hC, hheight] with j hj hj'
    refine ⟨(delta_le_of_le (hMN j) _ _).trans (hj.1.trans (le_max_left _ _)), ?_⟩
    have hn : 1 ≤ ((M j : ℕ) : ℝ) := by exact_mod_cast M j |>.pos
    exact hj'.trans (by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le hn (le_max_right _ _))
  obtain ⟨σ, s, hσ, _, hsign⟩ := eventually_signed_subsequence t
  let K := M ∘ σ
  let u := t ∘ σ
  let a := movingResidual v χ w u
  have hK : Tendsto (fun j => (K j : ℕ)) atTop atTop := hM.comp hσ
  have haK : IsFixedCharacterApproximation v K χ u := by
    obtain ⟨D, hD⟩ := hcut.2
    exact ⟨hK, D, hσ.eventually hD⟩
  have hsK : HasPolynomialScale l s K u := by
    refine ⟨hfirst.comp hσ, ?_⟩
    have hh := (hrat.comp hσ).const_mul s
    rw [mul_one] at hh
    refine hh.congr' (hsign.mono fun j hj => ?_)
    simp only [Function.comp_apply]
    rw [← mul_div_assoc]
    exact congrArg (fun x : ℝ => x / (((K j : ℕ) : ℝ) ^ (l : ℕ))) hj.symm
  have hpK : ShiftLimits.Phase.PrimeConvergence a :=
    fun p hp => (hrow.2.2.1 p hp).comp hσ
  have hbK : ShiftLimits.Phase.BoundedPrimeDistance (fun j => (K j : ℕ)) a := by
    obtain ⟨D, hD⟩ := hrow.2.2.2
    exact ⟨D, fun j => (delta_le_of_le (hMN (σ j)) _ _).trans (hD (σ j))⟩
  -- Compactness extracts the residual marginal again at the smaller cutoffs.
  obtain ⟨ρ', ψ, hψ, hρ⟩ := probabilityMeasureSubsequence
    (fun j => (uniformPrefix (K j)).map (fun n => a j n))
  have hnoise := noiseRepresentationMemCircleNoise ρ'
    (primeNoiseRepresentation K a hK hpK hbK ρ' ψ hψ hρ)
  obtain ⟨c, ξ, hξ, hc⟩ := CompactSpace.tendsto_subseq
    (fun j => centreRotation w (K (ψ j) : ℕ))
  let η := ψ ∘ ξ
  have hη := (hψ.comp hξ).tendsto_atTop
  let J := K ∘ η
  let z := u ∘ η
  have hJ : IsFixedCharacterApproximation v J χ z := by
    obtain ⟨D, hD⟩ := haK.2
    exact ⟨hK.comp hη, D, hη.eventually hD⟩
  have hsJ : HasPolynomialScale l s J z := ⟨hsK.1.comp hη, hsK.2.comp hη⟩
  have hg := MixedResidual.shiftLimitOfMarginal (a ∘ η) J ρ' hJ.1
    (fun p hp => (hpK p hp).comp hη)
    (by obtain ⟨D, hD⟩ := hbK; exact ⟨D, fun j => hD (η j)⟩)
    (by simp only [phaseMarginalPrefix]; exact hρ.comp hξ.tendsto_atTop)
  have hgc : IsShiftLimitAlong (fun j => (movingResidual v χ w z j).circleExtend) J
      (iid ρ') := by
    have he : (fun j => extend (fun n => (a ∘ η) j (n : ℕ))) =
        (fun j => (movingResidual v χ w z j).circleExtend) :=
      funext fun j => ComplexShiftLimits.phaseExtension ((a ∘ η) j)
    change IsShiftLimitAlong (fun j => extend (fun n => (a ∘ η) j (n : ℕ))) J
      (iid ρ') at hg
    rwa [he] at hg
  have hparts := movingPartsLimit v J χ w z l s ρ' c hJ hsJ hadm.1 hc hgc
  have hXJ := fullAlong hX J hJ.1
  have hpow (i : ℤ) : f.circleExtend i ^ (r : ℕ) = v.circleExtend i :=
    (congrFun (powerExtend f (r : ℕ)) i).trans
      (congrFun (ComplexShiftLimits.phaseExtension v) i)
  obtain ⟨htriv, τ, hτ, hmarked⟩ := liftParts f J X hXJ r hr χ w
    (polynomialPhasePositionLaw l s) ρ' (Or.inr ⟨l, s, rfl⟩) _ hparts
    (fun j i => by rw [hpow]; exact (div_mul_cancel _ _).symm)
  have hnew : phaseModelLaw (.moving r χ w l s ρ') = X :=
    markedObservation _ _ _ X hmarked (retainOrdinary hXJ hτ)
  have hsame := (PhaseUnique.phaseParameters (.moving r χ w d β ρ) (.moving r χ w l s ρ')
    hadm ⟨hadm.1, hnoise, htriv⟩).1 (hmodel.symm.trans hnew.symm)
  exact hdl.ne (congrArg PNat.val hsame.2.2.2.1)

private theorem noExactPositive {f : Phase} (hf : exactPowers f = {0})
    (r : Positive) {χ : ModelCharacter} {w : Phase} {t : ℝ}
    (h : IsExactPretence (f ^ (r : ℕ)) χ w t) : False := by
  have hm : ((r : ℕ) : ℤ) ∈ exactPowers f :=
    ⟨χ, w, t, by simpa only [zpow_natCast] using h⟩
  rw [hf, Set.mem_singleton_iff] at hm
  exact (by exact_mod_cast r.pos.ne' : ((r : ℕ) : ℤ) ≠ 0) hm

private theorem nonexactModel {f : Phase} (hf : exactPowers f = {0})
    {N : ℕ → Positive} {X : ProcessLaw Circle}
    (hX : IsShiftLimitAlong (fun _ => f.circleExtend) N X) :
    (∀ h : ℤ, X.map (fun x => x h) = ShiftLimits.ProcessSpec.circleHaar) ∧
    (∀ v : Circle, X.map (fun x h => v * x h) = X) ∧
    (X = phaseModelLaw .haar ∨
      ∃ r χ w d β ρ, IsAdmissiblePhaseModel (.moving r χ w d β ρ) ∧
        X = phaseModelLaw (.moving r χ w d β ρ)) := by
  obtain ⟨σ, a, _, _, ha, hmodel, _, hdata⟩ := phaseNecessity f N X hX
  subst X
  cases a with
  | haar =>
    exact ⟨fun h => (phaseModelOneSiteHaar .haar ha h).2 trivial,
      haarPhaseRotation, Or.inl rfl⟩
  | fixed r χ w t c =>
    exact (noExactPositive hf r hdata.1).elim
  | moving r χ w d β ρ =>
    exact ⟨fun h => (phaseModelOneSiteHaar _ ha h).2 trivial,
      movingPhaseRotation r χ w d β ρ, Or.inr ⟨r, χ, w, d, β, ρ, ha, rfl⟩⟩

theorem zeroGenerator : FixedPhaseSpec.zeroGeneratorStatement := by
  intro f hf
  refine ⟨?_, ?_⟩
  · rintro X ⟨N, hN, hlim⟩
    exact nonexactModel hf (N := N) ⟨hN, hlim⟩
  · intro X hX
    let N : ℕ → Positive := Nat.succPNat
    have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
    obtain ⟨σ, a, _, hr, ha, hmodel, _, hdata⟩ := phaseNecessity f N X (fullAlong hX N hN)
    cases a with
    | haar => exact hmodel
    | fixed r χ w t c =>
      exact (noExactPositive hf r hdata.1).elim
    | moving r χ w d β ρ =>
      obtain ⟨t, ht, hs, _, hg⟩ := hdata
      exact False.elim (movingFullImpossible f X hX r χ w d β ρ ha hr hmodel
        (N ∘ σ) t ht hs hg)

end ComplexShiftLimits.FixedPhase
