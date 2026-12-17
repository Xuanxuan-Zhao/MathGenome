import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactLimits
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactPowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseMarginals
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Order.Interval.Set.Infinite

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactPowers
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ComplexShiftLimits.ExactLimits

open ShiftSpec ResidueSpec ApproximationSpec PhaseModelSpec PowerIndexSpec PowerLiftSpec
open ShiftLimits.ProcessSpec (circleHaar shiftedRow)
open ShiftLimits.MomentsSpec (processMoment)
open private probabilityMapComp probabilityMapId from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord
open private powerExtend from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
open private fixed_lift singleton_moment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseMarginals
open private processMoment_powerLaw fourierMoment_haar_of_ne_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerLift
open private circleLaw_eq_of_moments from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry

private theorem forgetMarks (f : Phase) (N : ℕ → Positive) (μ : MarkedLaw Circle)
    (h : IsMarkedShiftLimitAlong (fun _ => f.circleExtend) N μ) :
    IsShiftLimitAlong (fun _ => f.circleExtend) N (μ.map fun x => x.2.2) := by
  refine ⟨h.1, ?_⟩
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 continuous_snd.snd
  change Tendsto (fun j => (markedEmpiricalLaw f.circleExtend (N j)).map (fun x => x.2.2))
    atTop (𝓝 (μ.map fun x => x.2.2)) at ht
  have hm (j : ℕ) := ComplexShiftLimits.markedMarginal f.circleExtend (N j)
  simpa only [ShiftLimits.ProcessSpec.WeakConverges, hm] using ht

private theorem powerLimit (f : Phase) (e : ℕ) (N : ℕ → Positive) (X : ProcessLaw Circle)
    (hX : IsShiftLimitAlong (fun _ => f.circleExtend) N X) :
    IsShiftLimitAlong (fun _ => (f ^ e).circleExtend) N (powerLaw e X) := by
  have hc : Continuous (powerPath e) := continuous_pi fun h => (continuous_apply h).pow e
  have he : powerPath e f.circleExtend = (f ^ e).circleExtend :=
    (powerExtend f e).trans (ComplexShiftLimits.phaseExtension _)
  have hm (n : Positive) :
      (empiricalLaw f.circleExtend n).map (powerPath e) = empiricalLaw (f ^ e).circleExtend n := by
    change ((uniformPrefix n).map (shiftedRow f.circleExtend)).map (powerPath e) = _
    rw [probabilityMapComp _ (measurable_of_countable _) hc.measurable]
    exact congrArg (fun F => (uniformPrefix n).map F)
      (funext fun k => funext fun i => congrFun he ((k : ℤ) + i))
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hX.2 hc
  refine ⟨hX.1, ?_⟩
  simpa only [ShiftLimits.ProcessSpec.WeakConverges, hm, powerLaw] using ht

private theorem poweredFixed (f : Phase) (e : Positive) (χ : ModelCharacter)
    (w : Phase) (t : ℝ) (η : Circle) (N : ℕ → Positive)
    (hp : IsExactPretence (f ^ (e : ℕ)) χ w t)
    (hη : Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η))
    (X : ProcessLaw Circle) (hX : IsShiftLimitAlong (fun _ => f.circleExtend) N X) :
    powerLaw (e : ℕ) X = PhaseModelSpec.phaseModelLaw (.fixed 1 χ w t η) := by
  let Y := (poweredPhaseMarkedLaw χ w (PolynomialSpec.fixedPhasePositionLaw t η)
    (diracProba 1)).map (fun x => x.2.2)
  have hmark := ComplexShiftLimits.fixedPoweredWordLimit _ N χ w t η hX.1 hp hη
  let μ := poweredPhaseMarkedLaw χ w (PolynomialSpec.fixedPhasePositionLaw t η) (diracProba 1)
  let v := f ^ (e : ℕ)
  have hrow : (fun _ : ℕ => extend (fun n => v (n : ℕ))) = (fun _ => v.circleExtend) :=
    funext fun _ => ComplexShiftLimits.phaseExtension v
  change IsMarkedShiftLimitAlong (fun _ => extend (fun n => v (n : ℕ))) N μ at hmark
  rw [hrow] at hmark
  have hY := forgetMarks _ _ _ hmark
  have he : powerLaw (e : ℕ) X = Y :=
    tendsto_nhds_unique (powerLimit f e N X hX).2 hY.2
  rw [he, fixed_lift]
  change Y = NoiseSpec.liftProcessLaw 1 Y
  have h := ComplexShiftLimits.PowerLift.liftOfDivisibleExponents Y 1
    (fun a _ => show (1 : ℤ) ∣ a from one_dvd a)
  have hone : powerPath 1 = id := by funext x i; simp [powerPath]
  have h1 : powerLaw 1 Y = Y := by rw [powerLaw, hone, probabilityMapId]
  change Y = NoiseSpec.liftProcessLaw 1 (powerLaw 1 Y) at h
  simpa only [h1] using h

private theorem powerIndex_dvd_of_powerIndex_one (X : ProcessLaw Circle) (e : Positive)
    (h : PowerIndexSpec.powerIndex (powerLaw (e : ℕ) X) = 1) : PowerIndexSpec.powerIndex X ∣ (e : ℕ) := by
  let r := PowerIndexSpec.powerIndex X
  obtain ⟨B, c, _, hB, _, hsum⟩ :=
    ComplexShiftLimits.PowerLift.finiteGcdWitness (powerLaw (e : ℕ) X) (by rw [h]; decide)
  have hb (b : ℤ) (hbB : b ∈ B) : (r : ℤ) ∣ (e : ℤ) * b := by
    obtain ⟨hb, H, a, i, hi, hbi, hm⟩ := hB hbB
    rw [processMoment_powerLaw] at hm
    apply (ComplexShiftLimits.dvd_powerIndex_iff X r).mp dvd_rfl
    exact ⟨mul_ne_zero (by exact_mod_cast e.ne_zero) hb, H,
      fun j => (e : ℤ) * a j, i, hi, congrArg ((e : ℤ) * ·) hbi, hm⟩
  have hd : (r : ℤ) ∣ ∑ b ∈ B, c b * ((e : ℤ) * b) :=
    Finset.dvd_sum fun b hbB => dvd_mul_of_dvd_right (hb b hbB) _
  have hs : (∑ b ∈ B, c b * ((e : ℤ) * b)) = (e : ℤ) := by
    calc
      _ = (e : ℤ) * (∑ b ∈ B, c b * b) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      _ = (e : ℤ) := by rw [hsum, h]; simp
  rw [hs] at hd
  exact_mod_cast hd

private theorem nonhaar_of_power_nonhaar (X : ProcessLaw Circle) (e : Positive)
    (h : (powerLaw (e : ℕ) X).map (fun x => x 0) ≠ circleHaar) :
    X.map (fun x => x 0) ≠ circleHaar := by
  intro hX
  apply h
  apply circleLaw_eq_of_moments
  intro b
  by_cases hb : b = 0
  · change NoiseSpec.fourierMoment _ b = NoiseSpec.fourierMoment _ b
    simp [hb]
  change NoiseSpec.fourierMoment ((powerLaw (e : ℕ) X).map (fun x => x 0)) b =
    NoiseSpec.fourierMoment circleHaar b
  rw [← singleton_moment, processMoment_powerLaw, singleton_moment, hX]
  exact (fourierMoment_haar_of_ne_zero (mul_ne_zero (by exact_mod_cast e.ne_zero) hb)).trans
    (fourierMoment_haar_of_ne_zero hb).symm

private theorem markedSubsequenceForCentre
    (hu : ExactPowersSpec.uniqueParametersStatement)
    (f : Phase) (e : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ)
    (he : exactPowers f = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ))
    (hp : IsExactPretence (f ^ (e : ℕ)) χ w t)
    (N : ℕ → Positive) (η : Circle) (X : ProcessLaw Circle)
    (hX : IsShiftLimitAlong (fun _ => f.circleExtend) N X)
    (hη : Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η)) :
    PowerIndexSpec.powerIndex X = (e : ℕ) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      IsMarkedShiftLimitAlong (fun _ => f.circleExtend) (N ∘ σ)
        (phaseModelMarkedLaw (.fixed e χ w t η)) := by
  have ha : IsAdmissiblePhaseModel (.fixed 1 χ w t η) := ⟨hp.1, ⟨N, hX.1, hη⟩⟩
  have hpow := poweredFixed f e χ w t η N hp hη X hX
  have hr : PowerIndexSpec.powerIndex X ∣ (e : ℕ) :=
    powerIndex_dvd_of_powerIndex_one X e (by rw [hpow]; exact phaseModelPowerIndex _ ha)
  have hn : X.map (fun x => x 0) ≠ circleHaar :=
    nonhaar_of_power_nonhaar X e (by
      rw [hpow]
      exact (phaseModelOneSiteHaar _ ha 0).not.mpr (by simp))
  obtain ⟨σ, a, hσ, hindex, hadm, hEq, hm, hdata⟩ := phaseNecessity f N X hX
  cases a with
  | haar =>
      exfalso
      apply hn
      rw [hEq]
      exact (phaseModelOneSiteHaar _ hadm 0).2 trivial
  | moving r ξ u d β ρ =>
      exfalso
      apply hn
      rw [hEq]
      exact (phaseModelOneSiteHaar _ hadm 0).2 trivial
  | fixed r ξ u s ζ =>
      change (r : ℕ) = PowerIndexSpec.powerIndex X at hindex
      obtain ⟨hex, hζ⟩ := hdata
      have hmem : ((r : ℕ) : ℤ) ∈ exactPowers f :=
        ⟨ξ, u, s, by simpa only [zpow_natCast] using hex⟩
      rw [he] at hmem
      change ((r : ℕ) : ℤ) ∈ AddSubgroup.zmultiples ((e : ℕ) : ℤ) at hmem
      rw [Int.mem_zmultiples_iff] at hmem
      have hed : (e : ℕ) ∣ (r : ℕ) := by exact_mod_cast hmem
      have hrd : (r : ℕ) ∣ (e : ℕ) := hindex.symm ▸ hr
      have hre : r = e := Subtype.ext (Nat.dvd_antisymm hrd hed)
      subst r
      have hparams := hu f ((e : ℕ) : ℤ) ξ χ u w s t
        (by simpa only [zpow_natCast] using hex) (by simpa only [zpow_natCast] using hp)
      obtain ⟨rfl, rfl, rfl⟩ := hparams
      have hz : ζ = η := tendsto_nhds_unique hζ (hη.comp hσ.tendsto_atTop)
      subst ζ
      exact ⟨hindex.symm, σ, hσ, hm⟩

theorem markedLimit_conditional (hu : ExactPowersSpec.uniqueParametersStatement) :
    ExactLimitsSpec.markedLimitStatement := by
  intro f e χ w t he hp N η hN hη
  refine ⟨hN, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨X, σ, hσ, hX⟩ := probabilityMeasureSubsequence
    (fun j => empiricalLaw f.circleExtend (N (ns j)))
  have hsub := hns.comp hσ.tendsto_atTop
  obtain ⟨_, τ, _, hτ⟩ := markedSubsequenceForCentre hu f e χ w t he hp
    (N ∘ ns ∘ σ) η X ⟨hN.comp hsub, hX⟩ (hη.comp hsub)
  exact ⟨σ ∘ τ, hτ.2⟩

theorem limitSet_conditional (hu : ExactPowersSpec.uniqueParametersStatement) :
    ExactLimitsSpec.limitSetStatement := by
  intro f e χ w t he hp
  have hf (X : ProcessLaw Circle) (hX : X ∈ shiftLimitSet f.circleExtend) :
      X ∈ (fun η => PhaseModelSpec.phaseModelLaw (.fixed e χ w t η)) '' cutoffClusterSet (fixedPhaseCentre w t)
      ∧ PowerIndexSpec.powerIndex X = (e : ℕ) := by
    obtain ⟨N, hN, hX⟩ := hX
    obtain ⟨η, σ, hσ, hη⟩ := CompactSpace.tendsto_subseq (fun j => fixedPhaseCentre w t (N j))
    have hNs := hN.comp hσ.tendsto_atTop
    obtain ⟨hr, τ, hτ, hm⟩ := markedSubsequenceForCentre hu f e χ w t he hp
      (N ∘ σ) η X ⟨hNs, hX.comp hσ.tendsto_atTop⟩ hη
    have hobs := forgetMarks _ _ _ hm
    exact ⟨⟨η, ⟨N ∘ σ, hNs, hη⟩,
      tendsto_nhds_unique hobs.2 (hX.comp (hσ.comp hτ).tendsto_atTop)⟩, hr⟩
  refine ⟨Set.Subset.antisymm (fun X hX => (hf X hX).1) ?_, fun X hX => (hf X hX).2⟩
  rintro X ⟨η, ⟨N, hN, hη⟩, rfl⟩
  have hm := markedLimit_conditional hu f e χ w t he hp N η hN hη
  exact ⟨N, (forgetMarks _ _ _ hm).1, (forgetMarks _ _ _ hm).2⟩


/-- A compact metric sequence with vanishing steps cannot have two distinct
limit points in a finite cluster set. -/
private theorem convergesOfFiniteCluster {E : Type*} [MetricSpace E] [CompactSpace E]
    (x : ℕ → E) (S : Set E) (hS : S.Finite)
    (hcluster : ∀ y, (∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧
      Tendsto (x ∘ ns) atTop (𝓝 y)) → y ∈ S)
    (hstep : Tendsto (fun n => dist (x (n + 1)) (x n)) atTop (𝓝 0)) :
    ∃ y, Tendsto x atTop (𝓝 y) := by
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq x
  refine ⟨a, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨b, ψ, hψ, hb⟩ := CompactSpace.tendsto_subseq (x ∘ ns)
  suffices b = a from ⟨ψ, this ▸ hb⟩
  by_contra hne
  have hd : 0 < dist b a := dist_pos.mpr hne
  obtain ⟨R, hR, hRS⟩ := (Set.Ioo_infinite hd).exists_notMem_finite
    (hS.image (fun y => dist y a))
  let d (n : ℕ) := dist (x n) a
  have hda : Tendsto (d ∘ φ) atTop (𝓝 0) := by
    simpa [d, Function.comp_def] using (ha.dist (tendsto_const_nhds (x := a)))
  have hdb : Tendsto (d ∘ ns ∘ ψ) atTop (𝓝 (dist b a)) :=
    hb.dist tendsto_const_nhds
  have cross (j : ℕ) : ∃ k ≥ j, d k < R :=
    by
      obtain ⟨n, hn, hd⟩ := ((hφ.tendsto_atTop.eventually_ge_atTop j).and
        (hda.eventually_lt_const hR.1)).exists
      exact ⟨φ n, hn, hd⟩
  have upper (j : ℕ) : ∃ k ≥ j, R ≤ d k :=
    by
      obtain ⟨n, hn, hd⟩ := (((hns.comp hψ.tendsto_atTop).eventually_ge_atTop j).and
        (hdb.eventually_const_lt hR.2)).exists
      exact ⟨ns (ψ n), hn, hd.le⟩
  let start (j : ℕ) := (cross j).choose
  have hstart (j : ℕ) : j ≤ start j ∧ d (start j) < R := (cross j).choose_spec
  have hit (j : ℕ) : ∃ n, R ≤ d (start j + n + 1) := by
    obtain ⟨k, hk, hdk⟩ := upper (start j + 1)
    exact ⟨k - start j - 1, by rwa [show start j + (k - start j - 1) + 1 = k by omega]⟩
  let k (j : ℕ) := start j + Nat.find (hit j)
  have hnext (j : ℕ) : R ≤ d (k j + 1) := Nat.find_spec (hit j)
  have hprev (j : ℕ) : d (k j) < R := by
    dsimp [k]
    cases h : Nat.find (hit j) with
    | zero => simpa using (hstart j).2
    | succ m =>
      exact lt_of_not_ge (by simpa [Nat.add_assoc] using
        (Nat.find_min (hit j) (show m < Nat.find (hit j) by omega)))
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun j => (hstart j).1.trans (Nat.le_add_right _ _)) tendsto_id
  have hnear : Tendsto (fun j => d (k j + 1) - R) atTop (𝓝 0) := by
    apply tendsto_const_nhds.squeeze (hstep.comp hk)
    · exact fun j => sub_nonneg.mpr (hnext j)
    · intro j
      change dist (x (k j + 1)) a - R ≤ dist (x (k j + 1)) (x (k j))
      have ht := dist_triangle (x (k j + 1)) (x (k j)) a
      have hp := hprev j
      change dist (x (k j)) a < R at hp
      linarith
  obtain ⟨z, θ, hθ, hz⟩ := CompactSpace.tendsto_subseq (fun j => x (k j + 1))
  have hzS := hcluster z ⟨fun j => k (θ j) + 1,
    (tendsto_add_atTop_nat 1).comp (hk.comp hθ.tendsto_atTop), hz⟩
  have hzD : dist z a - R = 0 :=
    tendsto_nhds_unique ((hz.dist tendsto_const_nhds).sub tendsto_const_nhds)
      (hnear.comp hθ.tendsto_atTop)
  exact hRS ⟨z, hzS, sub_eq_zero.mp hzD⟩

private theorem finitePowerFiber (m : ℕ) (hm : 0 < m) (c : Circle) :
    Set.Finite {η : Circle | (η : ℂ) ^ m = (c : ℂ) ^ m} := by
  let P : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C ((c : ℂ) ^ m)
  have hP : P ≠ 0 := by
    intro he
    have h := congrArg (fun p : Polynomial ℂ => p.coeff m) he
    change (Polynomial.X ^ m - Polynomial.C ((c : ℂ) ^ m)).coeff m = _ at h
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_left (show m = m from rfl),
      Polynomial.coeff_C, ite_eq_right hm.ne', sub_zero, Polynomial.coeff_zero] at h
    exact one_ne_zero h
  apply (Polynomial.finite_setOfPred_isRoot hP).of_injOn
    (f := fun η : Circle => (η : ℂ))
  · intro η hη
    simpa [P, Polynomial.IsRoot, sub_eq_zero] using hη
  · exact fun _ _ _ _ h => Subtype.ext h

private theorem centreZero (w : Phase) (N : Positive) :
    fixedPhaseCentre w 0 N = centreRotation w N := by
  change centreRotation w N * Circle.exp (0 * Real.log (N : ℕ)) = _
  rw [zero_mul, Circle.exp_zero, mul_one]

private theorem positiveSequence : Tendsto Nat.succPNat atTop atTop :=
  Nat.succPNat_mono.tendsto_atTop_atTop fun n => ⟨(n : ℕ), by
    change (n : ℕ) ≤ (n : ℕ) + 1
    omega⟩

theorem fullConvergence_conditional (hu : ExactPowersSpec.uniqueParametersStatement) :
    ExactLimitsSpec.fullConvergenceStatement := by
  intro f e χ w t he hp
  constructor
  · rintro ⟨X, hX⟩
    change Tendsto (empiricalLaw f.circleExtend) atTop (𝓝 X) at hX
    let C := cutoffClusterSet (fixedPhaseCentre w t)
    obtain ⟨c, φ, hφ, hc⟩ := CompactSpace.tendsto_subseq
      (fun n => fixedPhaseCentre w t (Nat.succPNat n))
    have hcC : c ∈ C := ⟨Nat.succPNat ∘ φ,
      tendsto_PNat_val_atTop_atTop.comp (positiveSequence.comp hφ.tendsto_atTop), hc⟩
    have hfixed (η : Circle) (hη : η ∈ C) : PhaseModelSpec.phaseModelLaw (.fixed e χ w t η) = X := by
      obtain ⟨N, hN, ht⟩ := hη
      have hM := markedLimit_conditional hu f e χ w t he hp N η hN ht
      have hN' : Tendsto N atTop atTop :=
        tendsto_atTop.mpr fun b => hN.eventually_ge_atTop (b : ℕ)
      exact tendsto_nhds_unique (forgetMarks _ _ _ hM).2 (hX.comp hN')
    let m := orderOf χ.character
    let K := (1 + Complex.I * (m : ℂ) * (t : ℂ))⁻¹ *
      (∏' p, FixedMarginalSpec.primeFactor w m p)
    let M (Y : ProcessLaw Circle) : ℂ :=
      ∫ x : Path Circle, (x 0 : ℂ) ^ ((e : ℕ) * m) ∂(Y : Measure _)
    have hmoment (η : Circle) (hη : η ∈ C) :
        0 < m ∧ M (PhaseModelSpec.phaseModelLaw (.fixed e χ w t η)) = (η : ℂ) ^ m * K ∧
          M (PhaseModelSpec.phaseModelLaw (.fixed e χ w t η)) ≠ 0 := by
      obtain ⟨hm, _, hv, hn⟩ := FixedMarginal.fixedMarginalMoment e χ w t η ⟨hp.1, hη⟩
      exact ⟨hm, by simpa only [M, m, K, div_eq_mul_inv, mul_assoc] using hv, hn⟩
    obtain ⟨hm, hmc, hnc⟩ := hmoment c hcC
    have hK : K ≠ 0 := fun hz => hnc (by rw [hmc, hz, mul_zero])
    have hC : C.Finite := (finitePowerFiber m hm c).subset fun η hη => by
      have hme := (hmoment η hη).2.1
      rw [hfixed η hη, ← hfixed c hcC, hmc] at hme
      exact (mul_right_cancel₀ hK hme).symm
    have ht : t = 0 := by
      by_contra ht
      have hcU := twistedCentreCluster w hp.1 t ht
      change C = Set.univ at hcU
      have hI : (Set.univ : Set Circle).Infinite :=
        ((Set.Icc_infinite Real.pi_pos).image
          (Circle.exp_injOn_Icc (by linarith [Real.pi_pos]))).mono (Set.subset_univ _)
      exact hI (hcU ▸ hC)
    subst t
    refine ⟨rfl, ?_⟩
    let x (n : ℕ) := centreRotation w (n + 1)
    have hsteps : Tendsto (fun n => dist (x (n + 1)) (x n)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hh := (tendsto_add_atTop_nat 1).eventually (centreRotationUniform w hp.1 2 (by norm_num) ε hε)
      filter_upwards [hh] with n hn
      have hbound : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
      have h := hn (n + 1 + 1) (Nat.le_succ _) hbound
      have hdist (u v : Circle) : dist (u / v) 1 = dist u v := by
        change dist ((u / v : Circle) : ℂ) ((1 : Circle) : ℂ) = dist (u : ℂ) (v : ℂ)
        rw [Circle.coe_div, Circle.coe_one, dist_eq_norm, dist_eq_norm,
          div_sub_one (Circle.coe_ne_zero v), norm_div, Circle.norm_coe, div_one]
      rw [hdist] at h
      simpa [x, Real.dist_eq, abs_of_nonneg dist_nonneg] using h
    have hcluster (y : Circle) (hy : ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧
        Tendsto (x ∘ ns) atTop (𝓝 y)) : y ∈ C := by
      obtain ⟨ns, hns, hy⟩ := hy
      have hconv : Tendsto (fun j => fixedPhaseCentre w 0 ((Nat.succPNat ∘ ns) j))
          atTop (𝓝 y) := by
        simp only [centreZero, Function.comp_apply]
        exact hy
      exact ⟨Nat.succPNat ∘ ns,
        tendsto_PNat_val_atTop_atTop.comp (positiveSequence.comp hns), hconv⟩
    obtain ⟨z, hz⟩ := convergesOfFiniteCluster x C hC hcluster hsteps
    refine ⟨z, (hz.comp (tendsto_sub_atTop_nat 1)).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change centreRotation w (n - 1 + 1) = centreRotation w n
    rw [Nat.sub_add_cancel hn]
  · rintro ⟨rfl, c, hc⟩
    refine ⟨PhaseModelSpec.phaseModelLaw (.fixed e χ w 0 c), ?_⟩
    apply tendsto_of_subseq_tendsto
    intro N hN
    have hNat := tendsto_PNat_val_atTop_atTop.comp hN
    have hcentre : Tendsto (fun j => fixedPhaseCentre w 0 (N j)) atTop (𝓝 c) := by
      simp only [centreZero]
      exact hc.comp hNat
    exact ⟨id, (forgetMarks _ _ _ (markedLimit_conditional hu f e χ w 0 he hp N c hNat hcentre)).2⟩

end ComplexShiftLimits.ExactLimits

theorem _root_.«ComplexShiftLimits».«ExactLimits».«fullConvergence» : _root_.«ComplexShiftLimits».«ExactLimitsSpec».«fullConvergenceStatement» :=
  @_root_.«ComplexShiftLimits».«ExactLimits».«fullConvergence_conditional» (@_root_.«ComplexShiftLimits».«ExactPowers».«uniqueParameters»)
theorem _root_.«ComplexShiftLimits».«ExactLimits».«limitSet» : _root_.«ComplexShiftLimits».«ExactLimitsSpec».«limitSetStatement» :=
  @_root_.«ComplexShiftLimits».«ExactLimits».«limitSet_conditional» (@_root_.«ComplexShiftLimits».«ExactPowers».«uniqueParameters»)
theorem _root_.«ComplexShiftLimits».«ExactLimits».«markedLimit» : _root_.«ComplexShiftLimits».«ExactLimitsSpec».«markedLimitStatement» :=
  @_root_.«ComplexShiftLimits».«ExactLimits».«markedLimit_conditional» (@_root_.«ComplexShiftLimits».«ExactPowers».«uniqueParameters»)
