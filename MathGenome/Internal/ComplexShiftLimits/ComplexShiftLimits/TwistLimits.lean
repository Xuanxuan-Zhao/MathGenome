import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TwistLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Oscillation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Nat.Factorial.Basic
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits

open TwistLimitsSpec

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

noncomputable section

private theorem abs_tendsto_atTop_of_no_convergent_subseq (f : ℕ → ℝ)
    (h : ¬ ∃ (a : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (f ∘ σ) atTop (𝓝 a)) :
    Tendsto (fun j => |f j|) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  by_contra hm
  have hf : ∃ᶠ j in atTop, f j ∈ Icc (-M) M :=
    (not_eventually.mp hm).mono fun j hj => abs_le.mp (le_of_lt (lt_of_not_ge hj))
  obtain ⟨a, _, σ, hσ, ha⟩ := tendsto_subseq_of_frequently_bounded
    (isCompact_Icc : IsCompact (Icc (-M) M)).isBounded hf
  exact h ⟨a, σ, hσ, ha⟩

theorem extractTwistScale : extractionStatement := by
  classical
  intro N t C _ hbound
  let f (k j : ℕ) : ℝ := t j / ((N j : ℕ) : ℝ) ^ k
  let P (k : ℕ) := ∃ (a : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (f k ∘ σ) atTop (𝓝 a)
  have hex : ∃ k, P k := by
    obtain ⟨k, hk⟩ := exists_nat_ge C
    have hbound' (j : ℕ) : f k j ∈ Icc (-1 : ℝ) 1 := by
      have hN : (1 : ℝ) ≤ (N j : ℕ) := by
        exact_mod_cast (N j).property
      have hNp : (0 : ℝ) < (N j : ℕ) := zero_lt_one.trans_le hN
      apply abs_le.mp
      dsimp [f]
      rw [abs_div, abs_of_pos (pow_pos hNp _), div_le_one (pow_pos hNp _)]
      exact (hbound j).trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN hk)
    obtain ⟨a, _, σ, hσ, ha⟩ := isCompact_Icc.tendsto_subseq hbound'
    exact ⟨k, a, σ, hσ, ha⟩
  obtain ⟨a, σ, hσ, ha⟩ := Nat.find_spec hex
  cases hk : Nat.find hex with
  | zero =>
    have ht : Tendsto (t ∘ σ) atTop (𝓝 a) := by simpa [hk, f, Function.comp_def] using ha
    obtain ⟨γ, τ, hτ, hγ⟩ := CompactSpace.tendsto_subseq
      (fun j => twist (t (σ j)) (N (σ j) : ℕ))
    exact ⟨σ ∘ τ, hσ.comp hτ, Or.inl ⟨a, γ, ht.comp hτ.tendsto_atTop, hγ⟩⟩
  | succ k =>
    have hkn : k < Nat.find hex := by omega
    have hd := abs_tendsto_atTop_of_no_convergent_subseq (f k) (Nat.find_min hex hkn)
    have habs : ∀ j, |f k j| = |t j| / ((N j : ℕ) : ℝ) ^ k := by
      intro j
      have hN : (0 : ℝ) < (N j : ℕ) := by exact_mod_cast (N j).property
      simp [f, abs_div, abs_of_pos (pow_pos hN _)]
    rw [show (fun j => |f k j|) = _ from funext habs] at hd
    refine ⟨σ, hσ, Or.inr ⟨⟨k + 1, Nat.succ_pos _⟩, a, ?_, ?_⟩⟩
    · simpa [Function.comp_def] using hd.comp hσ.tendsto_atTop
    · simpa [hk, f, Function.comp_def] using ha

open private probability_map_comp prefix_initial_tendsto weak_map_with_boundary
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem map_prod_dirac {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass B] (μ : ProbabilityMeasure A) (x : B) :
    μ.prod (diracProba x) = μ.map (fun a => (a, x)) := by
  apply Subtype.ext
  change (μ : Measure A).prod (Measure.dirac x) = ((μ.map (fun a => (a, x))) : Measure (A × B))
  rw [ProbabilityMeasure.toMeasure_map]
  exact Measure.prod_dirac _

private theorem map_with_constant {A B D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace D] (μ : ProbabilityMeasure A) (x : B) {g : A × B → D}
    (hg : Measurable g) :
    (μ.map (fun a => (a, x))).map g = μ.map (fun a => g (a, x)) :=
  probability_map_comp μ (measurable_id.prodMk measurable_const) hg

private theorem map_sample_with_constant {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure ℕ) (f : ℕ → A) (x : B) :
    (μ.map f).map (fun a => (a, x)) = μ.map (fun n => (f n, x)) :=
  probability_map_comp μ (measurable_of_countable _) (measurable_id.prodMk measurable_const)

private theorem positionMeasure_eq :
    ResidueSamplingSpec.positionMeasure = (unitIntervalUniform : Measure ℝ) := by
  change volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1)
  rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioc_eq_restrict_Icc]

private abbrev FixedInput := (ResidueSpec.ProfiniteInt × ℝ) × (ℝ × ℝ × Circle)

private def fixedReading (x : FixedInput) : Observation :=
  ((x.1.2, fun h =>
    let u := x.1.2 + (h : ℝ) * x.2.1
    if 0 < u then x.2.2.2 * Circle.exp (x.2.2.1 * Real.log u) else 1), x.1.1)

private theorem measurable_fixedReading : Measurable fixedReading := by
  refine (measurable_fst.snd.prodMk (Measurable.of_eval fun h => ?_)).prodMk measurable_fst.fst
  dsimp [fixedReading]
  apply Measurable.ite
  · exact measurableSet_lt measurable_const (measurable_fst.snd.add (measurable_snd.fst.const_mul _))
  · exact measurable_snd.snd.snd.mul (Circle.exp.continuous.measurable.comp
      (measurable_snd.snd.fst.mul (Real.measurable_log.comp
        (measurable_fst.snd.add (measurable_snd.fst.const_mul _)))))
  · exact measurable_const

private theorem continuousAt_fixedReading {x : FixedInput} (hx : 0 < x.1.2)
    (hz : x.2.1 = 0) : ContinuousAt fixedReading x := by
  refine (continuous_fst.snd.continuousAt.prodMk ?_).prodMk continuous_fst.fst.continuousAt
  rw [continuousAt_pi]
  intro h
  let u : FixedInput → ℝ := fun y => y.1.2 + (h : ℝ) * y.2.1
  have hu : Continuous u := continuous_fst.snd.add (continuous_const.mul continuous_snd.fst)
  have hux : 0 < u x := by simpa [u, hz] using hx
  have hlog := (Real.continuousAt_log hux.ne').comp hu.continuousAt
  refine (continuous_snd.snd.snd.continuousAt.mul
    (Circle.exp.continuous.continuousAt.comp (continuous_snd.snd.fst.continuousAt.mul hlog))).congr ?_
  filter_upwards [(isOpen_lt continuous_const hu).mem_nhds hux] with y hy
  exact (ite_eq_left hy).symm

private theorem fixedReading_sample (N : Positive) (t : ℝ) (n : ℕ) :
    fixedReading (((n : ResidueSpec.ProfiniteInt), (n : ℝ) / (N : ℕ)),
      (((N : ℕ) : ℝ)⁻¹, t, twist t (N : ℕ))) = observation N t n := by
  unfold fixedReading observation
  congr 2
  funext h
  let k : ℤ := (n : ℤ) + h
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.property
  have he : (n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹) =
      (k : ℝ) / (N : ℕ) := by push_cast [k]; simp [div_eq_mul_inv, add_mul]
  have hp : 0 < (k : ℝ) / (N : ℕ) ↔ 0 < k := by
    rw [div_pos_iff_of_pos_right hN]
    exact Int.cast_pos
  change (if 0 < (n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹) then
    twist t (N : ℕ) * Circle.exp (t * Real.log ((n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹)))
    else 1) = ShiftSpec.extend (fun m => twist t (m : ℕ)) k
  rw [he]
  by_cases hk : 0 < k
  · rw [ite_eq_left (hp.mpr hk), ShiftSpec.extend, dite_eq_left hk]
    have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk.le
    change Circle.exp (t * Real.log (N : ℕ)) * Circle.exp (t * Real.log ((k : ℝ) / (N : ℕ))) =
      Circle.exp (t * Real.log (k.toNat : ℝ))
    rw [hcast, Real.log_div (by exact_mod_cast hk.ne') hN.ne', ← Circle.exp_add]
    congr 1
    ring
  · rw [ite_eq_right (hp.not.mpr hk), ShiftSpec.extend, dite_eq_right hk]

private theorem fixedReading_model (s : ℝ) (γ : Circle) :
    ((ResidueSamplingSpec.residuePositionLaw.prod (diracProba ((0 : ℝ), s, γ))).map fixedReading) =
      withResidues (fixedPhasePositionLaw s γ) := by
  rw [map_prod_dirac, map_with_constant _ _ measurable_fixedReading]
  let H : ResidueSpec.ProfiniteInt × ℝ → Observation :=
    fun y => ((y.2, fixedPhasePath s γ y.2), y.1)
  have hH : Measurable H :=
    (measurable_snd.prodMk ((measurable_fixedPhasePath s γ).comp measurable_snd)).prodMk measurable_fst
  let R : ProbabilityMeasure ResidueSpec.ProfiniteInt := ⟨ResidueSpec.residueHaar, inferInstance⟩
  have hbase : ResidueSamplingSpec.residuePositionLaw = R.prod unitIntervalUniform := by
    apply Subtype.ext
    change ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure =
      ResidueSpec.residueHaar.prod (unitIntervalUniform : Measure ℝ)
    rw [positionMeasure_eq]
  have ha : ∀ᵐ y ∂(ResidueSamplingSpec.residuePositionLaw : Measure (ResidueSpec.ProfiniteInt × ℝ)),
      0 < y.2 := by
    rw [hbase]
    have hpos : ∀ᵐ u ∂(unitIntervalUniform : Measure ℝ), u ∈ Ioo (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
    exact Eventually.of_forall fun _ => hpos.mono (fun _ hu => hu.1)
  have hmap : ResidueSamplingSpec.residuePositionLaw.map
      (fun a => fixedReading (a, (0, s, γ))) = ResidueSamplingSpec.residuePositionLaw.map H := by
    apply Subtype.ext
    change ((ResidueSamplingSpec.residuePositionLaw.map (fun a => fixedReading (a, (0, s, γ)))) : Measure Observation) =
      ((ResidueSamplingSpec.residuePositionLaw.map H) : Measure Observation)
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    filter_upwards [ha] with y hy
    simp [fixedReading, H, hy]
    rfl
  rw [hmap, hbase]
  let F : ℝ → ℝ × Path Circle := fun u => (u, fixedPhasePath s γ u)
  have hF : Measurable F := measurable_id.prodMk (measurable_fixedPhasePath s γ)
  change (R.prod unitIntervalUniform).map H = (unitIntervalUniform.map F).prod R
  have hid : R.map id = R := by
    apply Subtype.ext
    change ((R.map id : ProbabilityMeasure ResidueSpec.ProfiniteInt) : Measure _) = (R : Measure ResidueSpec.ProfiniteInt)
    exact (ProbabilityMeasure.toMeasure_map R (f := id)).trans Measure.map_id
  rw [← ProbabilityMeasure.prod_swap unitIntervalUniform R,
    probability_map_comp _ measurable_swap hH]
  exact (ProbabilityMeasure.map_prod_map unitIntervalUniform R hF measurable_id).symm.trans
    (congrArg ((unitIntervalUniform.map F).prod) hid)

theorem fixedTwistLimit : fixedStatement := by
  intro N t C s γ hN _ hs
  let c (j : ℕ) : ℝ × ℝ × Circle := ((((N j : ℕ) : ℝ))⁻¹, t j, twist (t j) (N j : ℕ))
  have hc : Tendsto c atTop (𝓝 (0, s, γ)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).prodMk_nhds
      (hs.1.prodMk_nhds hs.2)
  let X (j n : ℕ) : FixedInput :=
    (((n : ResidueSpec.ProfiniteInt), (n : ℝ) / (N j : ℕ)), c j)
  let μ : ProbabilityMeasure FixedInput := ResidueSamplingSpec.residuePositionLaw.prod (diracProba ((0 : ℝ), s, γ))
  have hX : Tendsto (fun j => (uniformPrefix (N j)).map (X j)) atTop (𝓝 μ) := by
    have hh := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((ResidueSampling.residuePosition N hN).prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hc))
    simpa only [Function.comp_def, map_prod_dirac, ResidueSamplingSpec.residuePositionEmpirical,
      map_sample_with_constant, μ, X] using hh
  have hfull : ∀ᵐ x ∂(μ : Measure FixedInput), 0 < x.1.2 ∧ x.2.1 = 0 := by
    have hpos : ∀ᵐ u ∂(ResidueSamplingSpec.positionMeasure), 0 < u := by
      rw [positionMeasure_eq]
      exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun _ (hu : _ ∈ Ioo (0 : ℝ) 1) => hu.1)
    have hright : ∀ᵐ x ∂(Measure.dirac ((0 : ℝ), s, γ)), x.1 = 0 :=
      by rw [ae_dirac_eq]; rfl
    change ∀ᵐ x ∂((ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure).prod
      (Measure.dirac ((0 : ℝ), s, γ))), 0 < x.1.2 ∧ x.2.1 = 0
    letI : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure := ⟨by simp [ResidueSamplingSpec.positionMeasure]⟩
    have hp : ∀ᵐ y ∂(ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure), 0 < y.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
        (Eventually.of_forall fun _ => hpos)
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_fst.snd).inter
      (measurableSet_eq_fun measurable_snd.fst measurable_const))).mpr
    exact hp.mono fun _ hy => hright.mono fun _ hx => ⟨hy, hx⟩
  rw [← fixedReading_model]
  exact weak_map_with_boundary _ μ X (fun j => observation (N j) (t j)) fixedReading
    measurable_fixedReading (G := {x | 0 < x.1.2 ∧ x.2.1 = 0})
    (fun _ hx => continuousAt_fixedReading hx.1 hx.2) hfull hX
    0 (prefix_initial_tendsto N hN 0) (fun j n _ => (fixedReading_sample (N j) (t j) n).symm)

theorem fixedTwistLocalLimit : fixedLocalStatement := by
  intro N t C s γ χ w hN hbound hs hw
  exact CentredLocal.adjoinLocalFactor N (fun j n => (observation (N j) (t j) n).1)
    (withResidues (fixedPhasePositionLaw s γ)) χ w hw hN (fixedTwistLimit N t C s γ hN hbound hs)

private def lowerCoefficient (t x : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then t * Real.log x else
    t * ((-1 : ℝ) ^ (a - 1) / ((a : ℝ) * x ^ a))

private def lowerCoefficients (d : Positive) (t x : ℝ) : Fin (d : ℕ) → Circle :=
  fun a => Circle.exp (lowerCoefficient t x a)

attribute [local instance] Classical.propDecidable

private theorem progression_sum_eq {q : ℕ} [NeZero q] (r : ZMod q) (N : Positive)
    (J : Set ℝ) (hJ : J ⊆ Icc (1 : ℝ) (N : ℕ))
    (hfin : Set.Finite ((fun m : ℤ => OscillationSpec.progression q (r.val : ℤ) m) ⁻¹' J))
    (g : ℝ → ℂ) :
    (∑ m ∈ hfin.toFinset, g (OscillationSpec.progression q (r.val : ℤ) m)) =
      ∑ n ∈ (Finset.Icc 1 N.val).filter
        (fun n : ℕ => (n : ℝ) ∈ J ∧ (n : ZMod q) = r), g n := by
  classical
  let k (m : ℤ) : ℤ := (q : ℤ) * m + r.val
  have h_cast (m : ℤ) : OscillationSpec.progression q (r.val : ℤ) m = (k m : ℝ) := by
    simp [OscillationSpec.progression, k]
  have hk (m : ℤ) (hm : m ∈ hfin.toFinset) : (1 : ℤ) ≤ k m ∧ k m ≤ (N : ℕ) := by
    have hm' := hJ (hfin.mem_toFinset.mp hm)
    change OscillationSpec.progression q (r.val : ℤ) m ∈ _ at hm'
    rw [h_cast] at hm'
    exact ⟨by exact_mod_cast hm'.1, by exact_mod_cast hm'.2⟩
  have h_nat (m : ℤ) (hm : m ∈ hfin.toFinset) : (k m).toNat = (k m : ℤ) := by
    exact Int.toNat_of_nonneg (by have := (hk m hm).1; omega)
  apply Finset.sum_bij (fun m _ => (k m).toNat)
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hn := hk m hm
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · have h := hfin.mem_toFinset.mp hm
      change OscillationSpec.progression q (r.val : ℤ) m ∈ J at h
      have hc : ((k m).toNat : ℝ) = (k m : ℝ) := by exact_mod_cast h_nat m hm
      rwa [hc, ← h_cast]
    · have hc : ((k m).toNat : ZMod q) = ((k m : ℤ) : ZMod q) := by
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod q)) (h_nat m hm)
      rw [hc]
      simp [k]
  · intro a ha b hb hab
    have he : k a = k b := by
      rw [← h_nat a ha, ← h_nat b hb, hab]
    have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
    exact mul_left_cancel₀ hq (add_right_cancel (show (q : ℤ) * a + r.val = _ from he))
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have he : ((n : ℤ) : ZMod q) = ((r.val : ℤ) : ZMod q) := by
      simpa [ZMod.natCast_zmod_val] using hn.2.2
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he.symm)
    have hkn : k m = (n : ℤ) := by dsimp [k]; linarith
    refine ⟨m, hfin.mem_toFinset.mpr ?_, by rw [hkn, Int.toNat_natCast]⟩
    change OscillationSpec.progression q (r.val : ℤ) m ∈ J
    rw [h_cast, hkn]
    simpa using hn.2.1
  · intro m hm
    rw [h_cast]
    congr 1
    exact_mod_cast (h_nat m hm).symm

private theorem taylor_rectangle_cancellation (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ)
    (d : Positive) (β : ℝ) (hN : CutoffsDiverge N) (ht : HasPolynomialHeight N t C)
    (hscale : HasPolynomialScale d β N t) (m : ℕ → ℤ) (a : ℕ)
    (ha : a < (d : ℕ)) (hma : m a ≠ 0) (hm : ∀ b < a, m b = 0)
    {q : ℕ} [NeZero q] (r : ZMod q) {ε : ℝ} (hε : 0 < ε) (J : ℕ → Set ℝ)
    (hJ : ∀ j, (J j).OrdConnected ∧ J j ⊆ Icc (1 : ℝ) (N j : ℕ) ∧
      J j ⊆ Icc (ε * (N j : ℕ)) (N j : ℕ)) :
    Tendsto (fun j => ((N j : ℕ) : ℂ)⁻¹ *
      ∑ n ∈ (Finset.Icc 1 (N j).val).filter (fun n : ℕ => (n : ℝ) ∈ J j ∧ (n : ZMod q) = r),
        Complex.exp ((OscillationSpec.taylorPhase d m (t j) n : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  classical
  have hfreq : Tendsto (fun j => |t j| / ((N j : ℕ) : ℝ) ^ a) atTop atTop := by
    apply tendsto_atTop_mono _ hscale.1
    intro j
    have hNj : (1 : ℝ) ≤ (N j : ℕ) := by exact_mod_cast (N j).property
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ hNj (by omega))
  have hc := taylorTestCancellation q (r.val : ℤ) ε 1 C d a m
    (fun j => (N j : ℕ)) t (Nat.pos_of_ne_zero (NeZero.ne q)) hε zero_lt_one ha hma hm
    (tendsto_natCast_atTop_atTop.comp hN) (Eventually.of_forall (fun j => by simpa only [one_mul] using ht j)) hfreq
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hc η hη] with j hj
  let s := finiteProgressionIndices (r := (r.val : ℤ)) (Nat.pos_of_ne_zero (NeZero.ne q)) (hJ j).2.1
  have h := hj s.toFinset (admissibleProgressionIndices (hJ j).1 (hJ j).2.2 s)
  unfold OscillationSpec.normalizedSum at h
  rw [progression_sum_eq r (N j) _ (hJ j).2.1 s
    (fun x => Complex.exp ((OscillationSpec.taylorPhase d m (t j) x : ℂ) * Complex.I))] at h
  simpa [dist_zero_right, norm_mul, Complex.norm_natCast, div_eq_inv_mul] using h

private def logTaylorRemainder (d : ℕ) (x : ℝ) : ℝ :=
  Real.log (1 + x) -
    ∑ a ∈ Finset.range (d + 1), (-1 : ℝ) ^ (a + 1) * x ^ a / (a : ℝ)

private theorem logTaylorRemainder_bound (d : ℕ) {x : ℝ} (hx : |x| < 1) :
    |logTaylorRemainder d x| ≤ |x| ^ (d + 1) * (1 - |x|)⁻¹ / (d + 1 : ℕ) := by
  have hpos : 0 ≤ 1 + x := by linarith [(abs_lt.mp hx).1]
  have hnorm : ‖(x : ℂ)‖ < 1 := by simpa using hx
  have hc : ((logTaylorRemainder d x : ℝ) : ℂ) =
      Complex.log (1 + (x : ℂ)) - Complex.logTaylor (d + 1) (x : ℂ) := by
    unfold logTaylorRemainder Complex.logTaylor
    push_cast
    rw [Complex.ofReal_log hpos]
    simp
  have h := Complex.norm_log_sub_logTaylor_le d hnorm
  rw [← hc, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  exact_mod_cast h

private theorem tendsto_scaled_logTaylorRemainder {ι : Type*} {l : Filter ι}
    (d : ℕ) {δ w : ι → ℝ} {W : ℝ} (hδ : Tendsto δ l (𝓝 0)) (hw : Tendsto w l (𝓝 W)) :
    Tendsto (fun j => logTaylorRemainder d (δ j * w j) / δ j ^ d) l (𝓝 0) := by
  have hsmall : ∀ᶠ j in l, |δ j * w j| < 1 / 2 :=
    ((hδ.mul hw).abs).eventually (eventually_lt_nhds (by norm_num : |0 * W| < (1 : ℝ) / 2))
  have hb : Tendsto (fun j => |δ j| * |w j| ^ (d + 1) * 2) l (𝓝 0) := by
    simpa using (hδ.abs.mul (hw.abs.pow (d + 1))).mul_const (2 : ℝ)
  apply squeeze_zero_norm' _ hb
  filter_upwards [hsmall] with j hj
  by_cases he : δ j = 0
  · have hz : logTaylorRemainder d 0 = 0 := by
      have hh := logTaylorRemainder_bound d (x := 0) (by norm_num)
      simp at hh
      exact hh
    simp [he, hz]
  have hbound := logTaylorRemainder_bound d (hj.trans (by norm_num))
  have hpow : 0 < |δ j| ^ d := pow_pos (abs_pos.mpr he) _
  have hfac : (1 - |δ j * w j|)⁻¹ ≤ 2 := by
    have hp : 0 < 1 - |δ j * w j| := by linarith
    exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ hpow]
  calc
    |logTaylorRemainder d (δ j * w j)| ≤
        |δ j * w j| ^ (d + 1) * (1 - |δ j * w j|)⁻¹ / (d + 1 : ℕ) := hbound
    _ ≤ |δ j * w j| ^ (d + 1) * 2 := by
      calc
        _ ≤ |δ j * w j| ^ (d + 1) * (1 - |δ j * w j|)⁻¹ := by
          apply div_le_self (mul_nonneg (pow_nonneg (abs_nonneg _) _) (inv_nonneg.mpr (by linarith)))
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)
        _ ≤ _ := by gcongr
    _ = _ := by rw [abs_mul, mul_pow, pow_succ']; ring

private theorem character_lowerCoefficients (d : Positive) (m : ℕ → ℤ)
    (t x : ℝ) :
    (∏ a : Fin (d : ℕ), (lowerCoefficients d t x a : ℂ) ^ m a) =
      Complex.exp ((OscillationSpec.taylorPhase d m t x : ℂ) * Complex.I) := by
  classical
  have h₀ : 0 ∈ Finset.range (d : ℕ) := Finset.mem_range.mpr d.property
  have he :
      (∑ i ∈ Finset.range (d : ℕ), (m i : ℝ) * lowerCoefficient t x i) =
        OscillationSpec.taylorPhase d m t x := by
    rw [← Finset.sum_erase_add _ _ h₀]
    unfold OscillationSpec.taylorPhase
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    · simp only [lowerCoefficient, ite_true]
      ring
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [lowerCoefficient, (Finset.mem_erase.mp hi).1, ite_false]
      ring
  calc
    _ = ∏ i : Fin (d : ℕ), Complex.exp (((((m i : ℤ) : ℝ) * lowerCoefficient t x i : ℝ) : ℂ) *
        Complex.I) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Circle.coe_zpow, lowerCoefficients, ← Circle.exp_intCast_mul, Circle.coe_exp]
    _ = _ := by
      rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum,
        Fin.sum_univ_eq_sum_range (fun i => (m i : ℝ) * lowerCoefficient t x i), he]

private def angleProjection (d : Positive) (a : Fin (d : ℕ) → ℝ) : Fin (d : ℕ) → Circle :=
  fun i => Circle.exp (a i)

private def circleCoefficientLaw (d : Positive) : ProbabilityMeasure (Fin (d : ℕ) → Circle) :=
  (lowerAngleLaw d).map (angleProjection d)

private theorem continuous_angleProjection (d : Positive) : Continuous (angleProjection d) :=
  continuous_pi fun i => Circle.exp.continuous.comp (continuous_apply i)

private theorem uniformAngle_character (m : ℤ) :
    (∫ x : ℝ, (Circle.exp x : ℂ) ^ m ∂(uniformAngle : Measure ℝ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  rw [ite_eq_right hm]
  change (∫ x : ℝ, (Circle.exp x : ℂ) ^ m ∂
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ico 0 (2 * Real.pi))) = _
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hx (x : ℝ) : (Circle.exp x : ℂ) ^ m = Complex.exp ((m * Complex.I) * (x : ℂ)) := by
    rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul, Circle.coe_exp]
    push_cast
    ring_nf
  simp_rw [hx]
  rw [integral_smul_measure, restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hp,
    integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero)]
  have he : Complex.exp (((m : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I m using 2
    ring
  have he' : Complex.exp (((m : ℂ) * Complex.I) * (2 * (Real.pi : ℂ))) = 1 := by
    exact_mod_cast he
  simp [he']

private theorem circleCoefficientLaw_moment (d : Positive)
    (H : Finset (Fin (d : ℕ))) (m : Fin (d : ℕ) → ℤ) :
    ShiftLimits.TorusTestsSpec.moment (circleCoefficientLaw d) H m =
      if ∀ i ∈ H, m i = 0 then 1 else 0 := by
  classical
  let f (i : Fin (d : ℕ)) (y : ℝ) := (Circle.exp y : ℂ) ^ (if i ∈ H then m i else 0)
  unfold ShiftLimits.TorusTestsSpec.moment circleCoefficientLaw
  have hmeas : AEStronglyMeasurable (ShiftLimits.MomentsSpec.circleMonomial H m)
      (Measure.map (angleProjection d) (lowerAngleLaw d : Measure _)) :=
    (FourierTests.cylinderMonomial H m).continuous.aestronglyMeasurable
  rw [ProbabilityMeasure.toMeasure_map, integral_map (continuous_angleProjection d).measurable.aemeasurable hmeas]
  have he (x : Fin (d : ℕ) → ℝ) :
      ShiftLimits.MomentsSpec.circleMonomial H m (angleProjection d x) = ∏ i, f i (x i) := by
    have hf (i : Fin (d : ℕ)) : f i (x i) =
        if i ∈ H then (Circle.exp (x i) : ℂ) ^ m i else 1 := by
      by_cases hi : i ∈ H <;> simp [f, hi]
    simp_rw [hf, ← Finset.prod_filter]
    simp [ShiftLimits.MomentsSpec.circleMonomial, angleProjection]
  simp_rw [he]
  change (∫ x, ∏ i, f i (x i) ∂(Measure.pi fun _ => (uniformAngle : Measure ℝ))) = _
  rw [integral_fintype_prod_eq_prod]
  simp only [f, uniformAngle_character]
  by_cases h : ∀ i ∈ H, m i = 0
  · have h' (i : Fin (d : ℕ)) : (if i ∈ H then m i else 0) = 0 := by
      split_ifs with hi
      · exact h i hi
      · rfl
    rw [ite_eq_left h]
    simp [h']
  · push Not at h
    obtain ⟨i, hi, hm⟩ := h
    rw [ite_eq_right (fun h => hm (h i hi))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hm])

open private fiber fiber_open from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private def residuePositionSample (N : Positive) (n : ℕ) : ResidueSpec.ProfiniteInt × ℝ :=
  ((n : ResidueSpec.ProfiniteInt), (n : ℝ) / (N : ℕ))

private def coefficientSample (N : Positive) (d : Positive) (t : ℝ) (n : ℕ) :
    (ResidueSpec.ProfiniteInt × ℝ) × (Fin (d : ℕ) → Circle) :=
  (residuePositionSample N n, lowerCoefficients d t n)

private theorem nontrivial_rectangle_moment (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ)
    (d : Positive) (β : ℝ) (hN : CutoffsDiverge N) (ht : HasPolynomialHeight N t C)
    (hs : HasPolynomialScale d β N t) {q : ℕ} [NeZero q] (r : ZMod q)
    {a b : ℝ} (ha : 0 < a) (H : Finset (Fin (d : ℕ))) (m : Fin (d : ℕ) → ℤ)
    (hm : ¬ ∀ i ∈ H, m i = 0) :
    Tendsto (fun j => ∫ n in (residuePositionSample (N j)) ⁻¹' (fiber q r ×ˢ Ioc a b),
      ShiftLimits.MomentsSpec.circleMonomial H m (lowerCoefficients d (t j) n)
        ∂(uniformPrefix (N j) : Measure ℕ)) atTop (𝓝 0) := by
  classical
  let k (i : ℕ) : ℤ := if hi : i < (d : ℕ) then
    if ⟨i, hi⟩ ∈ H then m ⟨i, hi⟩ else 0 else 0
  have he : ∃ i, k i ≠ 0 := by
    push Not at hm
    obtain ⟨i, hi, hmi⟩ := hm
    exact ⟨i, by simpa [k, i.isLt, hi] using hmi⟩
  have hfind := Nat.find_spec he
  have hlt : Nat.find he < (d : ℕ) := by
    by_contra h
    exact hfind (dite_eq_right h)
  let J (j : ℕ) : Set ℝ := Icc 1 (N j : ℕ) ∩ (fun x : ℝ => x / (N j : ℕ)) ⁻¹' Ioc a b
  have hpositive (j : ℕ) : (0 : ℝ) < (N j : ℕ) := by exact_mod_cast (N j).property
  have hj (j : ℕ) : (J j).OrdConnected ∧ J j ⊆ Icc (1 : ℝ) (N j : ℕ) ∧
      J j ⊆ Icc (a * (N j : ℕ)) (N j : ℕ) := by
    refine ⟨?_, inter_subset_left, fun x hx => ⟨?_, hx.1.2⟩⟩
    · apply ordConnected_Icc.inter
      exact ordConnected_Ioc.preimage_mono (fun _ _ h => div_le_div_of_nonneg_right h (hpositive j).le)
    · have hh : a < x / (N j : ℕ) := hx.2.1
      exact ((lt_div_iff₀ (hpositive j)).mp hh).le
  have hc := taylor_rectangle_cancellation N t C d β hN ht hs k (Nat.find he)
    hlt hfind (fun i hi => not_not.mp (Nat.find_min he hi)) r ha J hj
  convert hc using 2 with j
  have hsamp : MeasurableSet ((residuePositionSample (N j)) ⁻¹' (fiber q r ×ˢ Ioc a b)) :=
    (measurable_of_countable _ : Measurable (residuePositionSample (N j)))
      ((fiber_open q r).measurableSet.prod measurableSet_Ioc)
  rw [← integral_indicator hsamp, integral_uniformPrefix, Complex.real_smul]
  simp_rw [indicator_apply, ← Finset.sum_filter]
  push_cast
  congr 1
  refine Finset.sum_congr ?_ ?_
  · ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, J, residuePositionSample, mem_preimage,
      mem_prod, mem_inter_iff, mem_Icc]
    rw [show (n : ResidueSpec.ProfiniteInt) ∈ fiber q r ↔ (n : ZMod q) = r by
      change ResidueSpec.residue q (n : ResidueSpec.ProfiniteInt) = r ↔ _
      rw [map_natCast]]
    have hiff : ((1 : ℝ) ≤ n ∧ (n : ℝ) ≤ (N j : ℕ)) ↔ 1 ≤ n ∧ n ≤ (N j : ℕ) := by
      exact_mod_cast Iff.rfl
    rw [hiff]
    tauto
  · intro n hn
    unfold ShiftLimits.MomentsSpec.circleMonomial
    rw [← character_lowerCoefficients]
    symm
    have hf (i : Fin (d : ℕ)) :
        (lowerCoefficients d (t j) n i : ℂ) ^ k i =
        if i ∈ H then (lowerCoefficients d (t j) n i : ℂ) ^ m i else 1 := by
      by_cases hi : i ∈ H <;> simp [k, i.isLt, hi]
    simp_rw [hf, ← Finset.prod_filter]
    simp

private def conditioned {A : Type} [MeasurableSpace A] (μ : ProbabilityMeasure A)
    (s : Set A) : ProbabilityMeasure A :=
  if h : (μ : Measure A) s = 0 then μ
  else ⟨ProbabilityTheory.cond (μ : Measure A) s, ProbabilityTheory.cond_isProbabilityMeasure h⟩

private theorem conditioned_toMeasure {A : Type} [MeasurableSpace A] (μ : ProbabilityMeasure A)
    (s : Set A) (h : (μ : Measure A) s ≠ 0) :
    (conditioned μ s : Measure A) = ((μ : Measure A) s)⁻¹ • (μ : Measure A).restrict s := by
  simp [conditioned, h, ProbabilityTheory.cond]

private theorem coefficient_rectangle_convergence (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ)
    (d : Positive) (β : ℝ) (hN : CutoffsDiverge N) (ht : HasPolynomialHeight N t C)
    (hs : HasPolynomialScale d β N t) {q : ℕ} [NeZero q] (r : ZMod q)
    {a b : ℝ} (ha : 0 < a) {D : Set (Fin (d : ℕ) → Circle)}
    (hD : MeasurableSet D) (hD₀ : (circleCoefficientLaw d : Measure _) (frontier D) = 0) :
    Tendsto (fun j => (((uniformPrefix (N j)).map (coefficientSample (N j) d (t j))) : Measure _)
      ((fiber q r ×ˢ Ioc a b) ×ˢ D)) atTop
      (𝓝 ((ResidueSamplingSpec.residuePositionLaw.prod (circleCoefficientLaw d) : Measure _)
        ((fiber q r ×ˢ Ioc a b) ×ˢ D))) := by
  let B := fiber q r ×ˢ Ioc a b
  let S (j : ℕ) := (residuePositionSample (N j)) ⁻¹' B
  let μ := ResidueSamplingSpec.residuePositionLaw
  let ν := circleCoefficientLaw d
  have hB : MeasurableSet B := (fiber_open q r).measurableSet.prod measurableSet_Ioc
  have hS (j : ℕ) : MeasurableSet (S j) := (measurable_of_countable _) hB
  have hfront : (μ : Measure _) (frontier B) = 0 := by
    letI : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure := ⟨by simp [ResidueSamplingSpec.positionMeasure]⟩
    have hf : IsClopen (fiber q r) := OrdinaryV89.ProfiniteInt.isClopen_residue_fiber q r
    have hi : ResidueSamplingSpec.positionMeasure (frontier (Ioc a b)) = 0 := by
      have hsub : frontier (Ioc a b) ⊆ ({a, b} : Set ℝ) := by
        by_cases hab : a < b
        · rw [frontier_Ioc hab]
        · simp [Ioc_eq_empty hab]
      exact measure_mono_null hsub (by
        rw [ResidueSamplingSpec.positionMeasure, Measure.restrict_apply
          ((measurableSet_singleton b).insert a)]
        exact measure_mono_null inter_subset_left
          (Set.Finite.measure_zero (by simp : ({a, b} : Set ℝ).Finite) volume))
    change (ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure) (frontier B) = 0
    have hleft : frontier (fiber q r) = ∅ := hf.frontier_eq
    rw [show B = fiber q r ×ˢ Ioc a b from rfl, frontier_prod_eq, hleft]
    rw [Set.empty_prod, union_empty, Measure.prod_prod, hi, mul_zero]
  have hmass : Tendsto (fun j => (uniformPrefix (N j) : Measure ℕ) (S j)) atTop
      (𝓝 ((μ : Measure _) B)) := by
    have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (ResidueSampling.residuePosition N hN) hfront
    simp only [ResidueSamplingSpec.residuePositionEmpirical, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_of_countable _) hB] at hh
    exact hh
  rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
  by_cases hzero : (μ : Measure _) B = 0
  · rw [hzero, zero_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hzero ▸ hmass) (fun _ => zero_le) fun j => ?_
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) (hB.prod hD)]
    exact measure_mono (fun _ hx => hx.1)
  let V (j : ℕ) : ProbabilityMeasure (Fin (d : ℕ) → Circle) :=
    (conditioned (uniformPrefix (N j)) (S j)).map (fun n : ℕ => lowerCoefficients d (t j) n)
  have hnonzero : ∀ᶠ j in atTop, (uniformPrefix (N j) : Measure ℕ) (S j) ≠ 0 :=
    (hmass.eventually (eventually_gt_nhds (pos_iff_ne_zero.mpr hzero))).mono (fun _ h => h.ne')
  have hV : Tendsto V atTop (𝓝 ν) := by
    apply (FourierTests.torusLaw_weakConverges_iff_moments V ν).mpr
    intro H m
    change Tendsto (fun j => ShiftLimits.TorusTestsSpec.moment (V j) H m) atTop
      (𝓝 (ShiftLimits.TorusTestsSpec.moment ν H m))
    rw [show ν = circleCoefficientLaw d from rfl, circleCoefficientLaw_moment]
    by_cases hm : ∀ i ∈ H, m i = 0
    · have he (x : Fin (d : ℕ) → Circle) :
          ShiftLimits.MomentsSpec.circleMonomial H m x = 1 := by
        unfold ShiftLimits.MomentsSpec.circleMonomial
        exact Finset.prod_eq_one (fun i hi => by simp [hm i hi])
      rw [ite_eq_left hm]
      simp [ShiftLimits.TorusTestsSpec.moment, he]
    · rw [ite_eq_right hm]
      have hinv : Tendsto (fun j => (((uniformPrefix (N j) : Measure ℕ) (S j))⁻¹).toReal)
          atTop (𝓝 ((((μ : Measure _) B)⁻¹).toReal)) :=
        (ENNReal.continuousAt_toReal (ENNReal.inv_ne_top.mpr hzero)).tendsto.comp
          (tendsto_inv_iff.mpr hmass)
      have hvanish := nontrivial_rectangle_moment N t C d β hN ht hs r (b := b) ha H m hm
      refine (by simpa only [smul_zero] using hinv.smul hvanish : Tendsto _ _ (𝓝 (0 : ℂ))).congr' ?_
      filter_upwards [hnonzero] with j hj
      unfold ShiftLimits.TorusTestsSpec.moment V
      have hm' : Continuous (ShiftLimits.MomentsSpec.circleMonomial H m) :=
        (FourierTests.cylinderMonomial H m).continuous
      rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
        hm'.aestronglyMeasurable, conditioned_toMeasure _ _ hj, integral_smul_measure]
  have hv := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hV hD₀
  refine ((ENNReal.tendsto_mul (Or.inr (measure_ne_top _ _)) (Or.inr (measure_ne_top _ _))).comp
    (hmass.prodMk_nhds hv)).congr' ?_
  filter_upwards [hnonzero] with j hj
  dsimp [V]
  rw [Measure.map_apply (measurable_of_countable _) (hB.prod hD),
    Measure.map_apply (measurable_of_countable _) hD, conditioned_toMeasure _ _ hj,
    Measure.smul_apply, Measure.restrict_apply ((measurable_of_countable _) hD), smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel hj (measure_ne_top _ _), one_mul]
  congr 1
  ext n
  simp [S, coefficientSample, inter_comm]

private theorem tendsto_of_piSystem_on_open_support {X : Type} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (S : Set (Set X)) (hS : IsPiSystem S) (hmeas : ∀ s ∈ S, MeasurableSet s)
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X) (G : Set X)
    (hG : IsOpen G) (hfull : ∀ᵐ x ∂(ν : Measure X), x ∈ G)
    (hbasis : ∀ (U : Set X), IsOpen U → ∀ x ∈ U ∩ G, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ U)
    (h : ∀ s ∈ S, Tendsto (fun j => μ j s) atTop (𝓝 (ν s))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf
  intro U hU
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp))
    (by isBoundedDefault)).mpr fun r hr => ?_
  let V := U ∩ G
  have hUV : ν V = ν U := by
    have he : V =ᵐ[(ν : Measure X)] U := by
      filter_upwards [hfull] with x hx
      simp [V, hx]
    exact ENNReal.coe_injective (by simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      using he.measure_eq)
  have hrV : r < ν V := hUV ▸ hr
  have hcover (x : V) : ∃ s ∈ S, s ∈ 𝓝 x.1 ∧ s ⊆ V :=
    hbasis V (hU.inter hG) x.1 ⟨x.2, x.2.2⟩
  choose s hsS hs_nhds hsV using hcover
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i => interior (s i)) (fun _ => isOpen_interior)
  have hV : ⋃ i ∈ T, s i = V := by
    apply Subset.antisymm (iUnion₂_subset fun i _ => hsV i)
    intro x hx
    have hx' : x ∈ ⋃ i : V, interior (s i) :=
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hs_nhds ⟨x, hx⟩)⟩
    rw [← hT] at hx'
    exact (iUnion₂_mono fun i hi => interior_subset) hx'
  have hne : (s '' T).Nonempty := by
    by_contra hn
    have he : T = ∅ := by simpa [Set.not_nonempty_iff_eq_empty] using hn
    simp [he] at hV
    simp [← hV] at hrV
  obtain ⟨f, hf⟩ := (hTc.image s).exists_eq_range hne
  have hunion : (⋃ i, f i) = V := by
    rw [← hV]
    calc
      _ = ⋃ y ∈ range f, y := (biUnion_range (f := f) (g := id)).symm
      _ = _ := by rw [← hf, biUnion_image]
  have ht : Tendsto (fun i => ν (accumulate f i)) atTop (𝓝 (ν V)) := by
    rw [← hunion]
    exact (ENNReal.tendsto_toNNReal_iff (by simp) (by simp)).mpr tendsto_measure_iUnion_accumulate
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).1 _ hrV).exists
  let L := (Finset.range (n + 1)).image f
  have hL : ∀ t ∈ L, t ∈ S := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    have hi : f i ∈ s '' T := by rw [hf]; exact mem_range_self i
    obtain ⟨i, _, hi⟩ := hi
    rw [← hi]
    exact hsS i
  have hLU : (⋃ t ∈ L, t) ⊆ U := by
    refine iUnion₂_subset fun t ht => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact (subset_iUnion f i).trans (hunion ▸ inter_subset_left)
  have hmeasL : r < ν (⋃ t ∈ L, t) := by
    convert hn using 2
    simp [L, accumulate_def]
  have hlimit := hS.tendsto_probabilityMeasure_biUnion hL hmeas h
  filter_upwards [(tendsto_order.mp hlimit).1 _ hmeasL] with j hj
  exact hj.trans_le (ProbabilityMeasure.apply_mono _ hLU)

open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

private abbrev CoefficientInput (d : Positive) :=
  (ResidueSpec.ProfiniteInt × ℝ) × (Fin (d : ℕ) → Circle)

private theorem coefficient_convergence (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ)
    (d : Positive) (β : ℝ) (hN : CutoffsDiverge N) (ht : HasPolynomialHeight N t C)
    (hs : HasPolynomialScale d β N t) :
    Tendsto (fun j => (uniformPrefix (N j)).map (coefficientSample (N j) d (t j))) atTop
      (𝓝 (ResidueSamplingSpec.residuePositionLaw.prod (circleCoefficientLaw d))) := by
  classical
  let ν := circleCoefficientLaw d
  let S : Set (Set (CoefficientInput d)) := {s | ∃ (k : ℕ) (r : ZMod k.factorial)
    (a b : ℝ) (D : Set (Fin (d : ℕ) → Circle)) (hk : NeZero k.factorial),
      0 < a ∧ MeasurableSet D ∧ (ν : Measure _) (frontier D) = 0 ∧
      s = (@fiber k.factorial hk r ×ˢ Ioc a b) ×ˢ D}
  have hpi : IsPiSystem S := by
    have hcombine (k k' : ℕ) (r : ZMod k.factorial) (r' : ZMod k'.factorial)
        [NeZero k.factorial] [NeZero k'.factorial] (hkk : k ≤ k')
        (z : ResidueSpec.ProfiniteInt) (hz : z ∈ fiber k.factorial r ∩ fiber k'.factorial r') :
        fiber k.factorial r ∩ fiber k'.factorial r' = fiber k'.factorial r' := by
      refine inter_eq_right.mpr fun x hx => ?_
      change ResidueSpec.residue _ x = _ at hx ⊢
      have hh := (OrdinaryV89.ProfiniteInt.residue_compatible _ _ (Nat.factorial_dvd_factorial hkk) x).symm
      rw [hh, hx, ← show ResidueSpec.residue _ z = r' from hz.2, OrdinaryV89.ProfiniteInt.residue_compatible]
      exact hz.1
    rintro _ ⟨k, r, a, b, D, hk, ha, hD, hnD, rfl⟩ _
      ⟨l, r', a', b', D', hl, ha', hD', hnD', rfl⟩ ⟨⟨⟨z,u⟩, v⟩, hz, hz'⟩
    have hbase : ∃ (i : ℕ) (r'' : ZMod i.factorial) (hi : NeZero i.factorial),
      @fiber k.factorial hk r ∩ @fiber l.factorial hl r' = @fiber i.factorial hi r'' := by
      letI := hk
      letI := hl
      rcases le_total k l with hkl | hlk
      · exact ⟨l, r', hl, hcombine k l r r' hkl z ⟨hz.1.1, hz'.1.1⟩⟩
      · exact ⟨k, r, hk, (inter_comm _ _).trans (hcombine l k r' r hlk z ⟨hz'.1.1, hz.1.1⟩)⟩
    obtain ⟨i, r'', hi, hh⟩ := hbase
    refine ⟨i, r'', max a a', min b b', D ∩ D', hi, ha.trans_le (le_max_left ..),
      hD.inter hD', null_frontier_inter hnD hnD', ?_⟩
    rw [prod_inter_prod, prod_inter_prod, hh, Ioc_inter_Ioc]
  let G : Set (CoefficientInput d) := {x | 0 < x.1.2}
  let μ := ResidueSamplingSpec.residuePositionLaw.prod ν
  have hG : IsOpen G := isOpen_lt continuous_const continuous_fst.snd
  have hμ : ∀ᵐ x ∂(μ : Measure _), x ∈ G := by
    change ∀ᵐ x ∂((ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure).prod
      (ν : Measure (Fin (d : ℕ) → Circle))), 0 < x.1.2
    letI : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure := ⟨by simp [ResidueSamplingSpec.positionMeasure]⟩
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst.snd)).mpr
    have hpos : ∀ᵐ u ∂(ResidueSamplingSpec.positionMeasure), 0 < u := by
      rw [positionMeasure_eq]
      exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun _ (hu : _ ∈ Ioo (0 : ℝ) 1) => hu.1)
    have hp := (Measure.ae_prod_iff_ae_ae
      (μ := ResidueSpec.residueHaar) (ν := ResidueSamplingSpec.positionMeasure)
      (measurableSet_lt measurable_const measurable_snd)).mpr (Eventually.of_forall fun _ => hpos)
    exact hp.mono fun _ h => Eventually.of_forall fun _ => h
  refine tendsto_of_piSystem_on_open_support S hpi ?_
    (fun j => (uniformPrefix (N j)).map (coefficientSample (N j) d (t j))) μ G hG hμ ?_ ?_
  · rintro _ ⟨k, r, a, b, D, hk, _, hD, _, rfl⟩
    exact ((fiber_open _ _).measurableSet.prod measurableSet_Ioc).prod hD
  · rintro U hU ⟨⟨z,u⟩, v⟩ ⟨hx, hu⟩
    obtain ⟨W, hW, V, hV, hWV⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hx)
    obtain ⟨B, hB, I, hI, hBI⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨q, hq⟩ := fiber_subset_of_mem_nhds hB
    let k : ℕ := q.val
    letI : NeZero k.factorial := ⟨Nat.factorial_ne_zero _⟩
    have hsub : fiber k.factorial (ResidueSpec.residue k.factorial z) ⊆ B := by
      refine fun x hx => hq ?_
      change ResidueSpec.residue q.val x = ResidueSpec.residue q.val z
      have hdiv : q.val ∣ k.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero q.property) le_rfl
      rw [← OrdinaryV89.ProfiniteInt.residue_compatible _ _ hdiv x,
        show ResidueSpec.residue _ x = ResidueSpec.residue _ z from hx,
        OrdinaryV89.ProfiniteInt.residue_compatible]
    obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
    obtain ⟨a, ha, hau⟩ := exists_between (max_lt hl hu)
    obtain ⟨b, hub, hbr⟩ := exists_between hr
    obtain ⟨ε, hε, heV⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨δ, hδ, hδ₀⟩ := exists_null_frontier_thickening (ν : Measure _) {v} hε
    rw [Metric.thickening_singleton] at hδ₀
    refine ⟨(fiber k.factorial (ResidueSpec.residue k.factorial z) ×ˢ Ioc a b) ×ˢ Metric.ball v δ,
      ⟨k, _, a, b, _, inferInstance, (le_max_right _ _).trans_lt ha, Metric.isOpen_ball.measurableSet,
        hδ₀, rfl⟩, ?_, ?_⟩
    · rw [nhds_prod_eq, nhds_prod_eq]
      exact Filter.prod_mem_prod
        (Filter.prod_mem_prod ((fiber_open _ _).mem_nhds rfl) (Ioc_mem_nhds hau hub))
        (Metric.ball_mem_nhds _ hδ.1)
    · exact (prod_mono ((prod_mono hsub (fun x hx => hlr
        ⟨(le_max_left _ _).trans_lt (ha.trans hx.1), hx.2.trans_lt hbr⟩)).trans hBI)
        ((Metric.ball_subset_ball hδ.2.le).trans heV)).trans hWV
  · rintro _ ⟨k, r, a, b, D, hk, ha, hD, hD₀, rfl⟩
    apply ENNReal.tendsto_coe.mp
    simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      coefficient_rectangle_convergence N t C d β hN ht hs r ha hD hD₀

private abbrev PolynomialInput (d : Positive) := CoefficientInput d × (ℝ × ℝ)

private def polynomialReading (d : Positive) (x : PolynomialInput d) : Observation :=
  let u := x.1.1.2
  let δ := x.2.1
  let β := x.2.2
  ((u, fun h =>
    if 0 < u + (h : ℝ) * δ then
      (∏ a : Fin (d : ℕ), x.1.2 a ^ (h ^ (a : ℕ))) *
        Circle.exp (leadingPhaseCoefficient d β u * (h : ℝ) ^ (d : ℕ) +
          β * (logTaylorRemainder d (δ * ((h : ℝ) / u)) / δ ^ (d : ℕ)))
    else 1), x.1.1.1)

private theorem measurable_logTaylorRemainder (d : ℕ) : Measurable (logTaylorRemainder d) := by
  unfold logTaylorRemainder
  exact (Real.measurable_log.comp (measurable_const.add measurable_id)).sub
    (Finset.measurable_sum _ fun a _ => by fun_prop)

private theorem measurable_polynomialReading (d : Positive) : Measurable (polynomialReading d) := by
  refine (measurable_fst.fst.snd.prodMk (Measurable.of_eval fun h => ?_)).prodMk measurable_fst.fst.fst
  refine Measurable.ite (measurableSet_lt measurable_const
    (measurable_fst.fst.snd.add (measurable_snd.fst.const_mul _))) ?_ measurable_const
  refine Measurable.mul (Finset.measurable_prod _ (fun a _ =>
    (((continuous_apply a).comp continuous_fst.snd).zpow (h ^ (a : ℕ))).measurable)) ?_
  apply Circle.exp.continuous.measurable.comp
  refine Measurable.add ?_ (measurable_snd.snd.mul
    (((measurable_logTaylorRemainder d).comp (measurable_snd.fst.mul
      (measurable_const.div measurable_fst.fst.snd))).div (measurable_snd.fst.pow_const _)))
  unfold leadingPhaseCoefficient PolynomialSpec.leadingPhaseCoefficient
  fun_prop

private theorem continuousAt_polynomialReading (d : Positive) {x : PolynomialInput d}
    (hx : 0 < x.1.1.2) (hδ : x.2.1 = 0) : ContinuousAt (polynomialReading d) x := by
  refine (continuous_fst.fst.snd.continuousAt.prodMk ?_).prodMk continuous_fst.fst.fst.continuousAt
  rw [continuousAt_pi]
  intro h
  have hcoeff : ContinuousAt (fun y : PolynomialInput d =>
      leadingPhaseCoefficient d y.2.2 y.1.1.2 * (h : ℝ) ^ (d : ℕ)) x := by
    unfold leadingPhaseCoefficient PolynomialSpec.leadingPhaseCoefficient
    refine ((continuous_const.continuousAt.mul continuous_snd.snd.continuousAt).div
      (continuous_const.mul (continuous_fst.fst.snd.pow _)).continuousAt ?_).mul continuousAt_const
    exact mul_ne_zero (show ((d : ℕ) : ℝ) ≠ 0 by exact_mod_cast d.property.ne') (pow_ne_zero _ hx.ne')
  have hrem := tendsto_scaled_logTaylorRemainder (d : ℕ)
    (δ := fun y : PolynomialInput d => y.2.1) (w := fun y => (h : ℝ) / y.1.1.2)
    (hδ ▸ continuous_snd.fst.continuousAt.tendsto)
    ((continuousAt_const.div continuous_fst.fst.snd.continuousAt hx.ne').tendsto)
  have hzero (y : PolynomialInput d) (hy : y.2.1 = 0) :
      logTaylorRemainder d (y.2.1 * ((h : ℝ) / y.1.1.2)) / y.2.1 ^ (d : ℕ) = 0 := by
    have hd : (d : ℕ) ≠ 0 := d.property.ne'
    simp [hy, hd]
  have hcontRem : ContinuousAt (fun y : PolynomialInput d =>
      logTaylorRemainder d (y.2.1 * ((h : ℝ) / y.1.1.2)) / y.2.1 ^ (d : ℕ)) x := by
    unfold ContinuousAt
    dsimp only
    rw [hzero x hδ]
    exact hrem
  have hcontExp := Circle.exp.continuous.continuousAt.comp
    (hcoeff.add (continuous_snd.snd.continuousAt.mul hcontRem))
  have hcontProd : Continuous (fun y : PolynomialInput d =>
      ∏ a : Fin (d : ℕ), y.1.2 a ^ (h ^ (a : ℕ))) :=
    continuous_finsetProd _ fun a _ => ((continuous_apply a).comp continuous_fst.snd).zpow _
  refine (hcontProd.continuousAt.mul hcontExp).congr ?_
  have hu : Continuous (fun y : PolynomialInput d => y.1.1.2 + (h : ℝ) * y.2.1) :=
    continuous_fst.fst.snd.add (continuous_const.mul continuous_snd.fst)
  filter_upwards [(isOpen_lt continuous_const hu).mem_nhds (by simpa [hδ] using hx)] with y hy
  exact (ite_eq_left hy).symm

private theorem pow_neg_one_shift {a : ℕ} (ha : a ≠ 0) :
    (-1 : ℝ) ^ (a + 1) = (-1 : ℝ) ^ (a - 1) := by
  rw [show a + 1 = (a - 1) + 2 by omega, pow_add]
  norm_num

private theorem polynomialAngle_identity (d : Positive) {M n : ℝ} (hM : 0 < M) (hn : 0 < n)
    (t : ℝ) (h : ℤ) (hh : 0 < n + (h : ℝ)) :
    (∑ a : Fin (d : ℕ), (h : ℝ) ^ (a : ℕ) * lowerCoefficient t n a) +
      (leadingPhaseCoefficient d (t / M ^ (d : ℕ)) (n / M) * (h : ℝ) ^ (d : ℕ) +
        (t / M ^ (d : ℕ)) *
          (logTaylorRemainder d (M⁻¹ * ((h : ℝ) / (n / M))) / M⁻¹ ^ (d : ℕ))) =
      t * Real.log (n + (h : ℝ)) := by
  have he : M⁻¹ * ((h : ℝ) / (n / M)) = h / n := by field_simp
  have hlead : leadingPhaseCoefficient d (t / M ^ (d : ℕ)) (n / M) * (h : ℝ) ^ (d : ℕ) =
      t * ((-1 : ℝ) ^ ((d : ℕ) + 1) * ((h : ℝ) / n) ^ (d : ℕ) / (d : ℕ)) := by
    unfold leadingPhaseCoefficient PolynomialSpec.leadingPhaseCoefficient
    have hd : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.property
    rw [pow_neg_one_shift (a := (d : ℕ)) d.property.ne', div_pow, div_pow]
    field_simp
  have hrem : (t / M ^ (d : ℕ)) * (logTaylorRemainder d ((h : ℝ) / n) / M⁻¹ ^ (d : ℕ)) =
      t * logTaylorRemainder d ((h : ℝ) / n) := by
    rw [inv_pow]
    field_simp
  rw [he, hlead, hrem, Fin.sum_univ_eq_sum_range
    (fun a => (h : ℝ) ^ a * lowerCoefficient t n a)]
  have htay :
      (∑ a ∈ Finset.range (d : ℕ), (h : ℝ) ^ a * lowerCoefficient t n a) =
        t * Real.log n +
          t * ∑ a ∈ Finset.range (d : ℕ), (-1 : ℝ) ^ (a + 1) * ((h : ℝ) / n) ^ a / (a : ℝ) := by
    have h₀ : 0 ∈ Finset.range (d : ℕ) := Finset.mem_range.mpr d.property
    rw [← Finset.sum_erase_add _ (fun a => (h : ℝ) ^ a * lowerCoefficient t n a) h₀,
      ← Finset.sum_erase_add _ (fun a : ℕ => (-1 : ℝ) ^ (a + 1) * ((h : ℝ) / n) ^ a / (a : ℝ)) h₀]
    simp only [pow_zero, one_mul, lowerCoefficient, ite_true, Nat.cast_zero, div_zero, add_zero]
    rw [add_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have hz := (Finset.mem_erase.mp ha).1
    rw [ite_eq_right hz, pow_neg_one_shift hz, div_pow]
    field_simp
  rw [htay, logTaylorRemainder, Finset.sum_range_succ]
  rw [show n + (h : ℝ) = n * (1 + (h : ℝ) / n) by field_simp]
  have hp : 0 < 1 + (h : ℝ) / n := by
    rw [show 1 + (h : ℝ) / n = (n + (h : ℝ)) / n by field_simp]
    exact div_pos hh hn
  rw [Real.log_mul hn.ne' hp.ne']
  ring

private theorem circle_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, Circle.exp_add]

private theorem polynomialReading_sample (d N : Positive) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    polynomialReading d (coefficientSample N d t n,
      (((N : ℕ) : ℝ)⁻¹, t / ((N : ℕ) : ℝ) ^ (d : ℕ))) = observation N t n := by
  unfold polynomialReading observation coefficientSample residuePositionSample
  dsimp only
  congr 2
  funext h
  let k : ℤ := (n : ℤ) + h
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.property
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹) =
      (k : ℝ) / (N : ℕ) := by push_cast [k]; simp [div_eq_mul_inv, add_mul]
  have hp : 0 < (k : ℝ) / (N : ℕ) ↔ 0 < k := by rw [div_pos_iff_of_pos_right hN]; exact Int.cast_pos
  rw [he]
  change (if 0 < (k : ℝ) / (N : ℕ) then _ else 1) =
    ShiftSpec.extend (fun m => twist t (m : ℕ)) k
  by_cases hk : 0 < k
  · rw [ite_eq_left (hp.mpr hk), ShiftSpec.extend, dite_eq_left hk]
    have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk.le
    change _ = Circle.exp (t * Real.log (k.toNat : ℝ))
    rw [hcast]
    unfold lowerCoefficients
    simp_rw [← Circle.exp_intCast_mul, Int.cast_pow]
    change (∏ a : Fin (d : ℕ), Circle.exp ((h : ℝ) ^ (a : ℕ) * lowerCoefficient t n a)) * _ = _
    rw [← circle_exp_sum, ← Circle.exp_add]
    congr 1
    have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    push_cast [k] at hk' ⊢
    exact polynomialAngle_identity d hN hn' t h hk'
  · rw [ite_eq_right (hp.not.mpr hk), ShiftSpec.extend, dite_eq_right hk]

private theorem probability_map_prodAssoc {A B D : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) (ξ : ProbabilityMeasure D) :
    ((μ.prod ν).prod ξ).map (MeasurableEquiv.prodAssoc : (A × B) × D ≃ᵐ A × (B × D)) =
      μ.prod (ν.prod ξ) := by
  apply Subtype.ext
  change (((μ.prod ν).prod ξ).map
    (MeasurableEquiv.prodAssoc : (A × B) × D ≃ᵐ A × (B × D)) : Measure (A × (B × D))) =
      (μ : Measure A).prod ((ν : Measure B).prod (ξ : Measure D))
  rw [ProbabilityMeasure.toMeasure_map]
  exact (measurePreserving_prodAssoc (μ : Measure A) (ν : Measure B) (ξ : Measure D)).map_eq

private theorem probabilityMap_id {A : Type} [MeasurableSpace A] (μ : ProbabilityMeasure A) :
    μ.map id = μ := by
  apply Subtype.ext
  change (μ.map id : Measure A) = (μ : Measure A)
  exact (ProbabilityMeasure.toMeasure_map μ (f := id)).trans Measure.map_id

private theorem polynomialReading_model (d : Positive) (β : ℝ) :
    (((ResidueSamplingSpec.residuePositionLaw.prod (circleCoefficientLaw d)).prod
      (diracProba ((0 : ℝ), β))).map (polynomialReading d)) =
      withResidues (polynomialPhasePositionLaw d β) := by
  let R : ProbabilityMeasure ResidueSpec.ProfiniteInt := ⟨ResidueSpec.residueHaar, inferInstance⟩
  let L := lowerAngleLaw d
  let A := unitIntervalUniform
  let F : ℝ × (Fin (d : ℕ) → ℝ) → ℝ × Path Circle :=
    fun v => (v.1, polynomialPhasePath d β v.1 v.2)
  let W := (R.prod A).prod L
  let G : (ResidueSpec.ProfiniteInt × ℝ) × (Fin (d : ℕ) → ℝ) → Observation :=
    fun v => (F (v.1.2, v.2), v.1.1)
  have hF : Measurable F := measurable_fst.prodMk (measurable_polynomialPhasePath d β)
  have hG : Measurable G := (hF.comp (measurable_fst.snd.prodMk measurable_snd)).prodMk measurable_fst.fst
  have hbase : ResidueSamplingSpec.residuePositionLaw = R.prod A := by
    apply Subtype.ext
    change ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure =
      ResidueSpec.residueHaar.prod (unitIntervalUniform : Measure ℝ)
    rw [positionMeasure_eq]
  have hproj : ResidueSamplingSpec.residuePositionLaw.prod (circleCoefficientLaw d) =
      W.map (Prod.map id (angleProjection d)) := by
    rw [hbase, circleCoefficientLaw, ← ProbabilityMeasure.map_prod_map _ _ measurable_id
      (continuous_angleProjection d).measurable, probabilityMap_id]
  have he : W.map (fun v => polynomialReading d (Prod.map id (angleProjection d) v, (0, β))) =
      W.map G := by
    apply Subtype.ext
    change ((W.map (fun v => polynomialReading d (Prod.map id (angleProjection d) v, (0, β)))) :
      Measure Observation) = (W.map G : Measure Observation)
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    have hpos : ∀ᵐ u ∂(A : Measure ℝ), 0 < u :=
      (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun _ (hu : _ ∈ Ioo (0 : ℝ) 1) => hu.1)
    have hR : ∀ᵐ x ∂((R.prod A) : Measure (ResidueSpec.ProfiniteInt × ℝ)), 0 < x.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
        (Eventually.of_forall fun _ => hpos)
    have hW : ∀ᵐ x ∂(W : Measure ((ResidueSpec.ProfiniteInt × ℝ) × (Fin (d : ℕ) → ℝ))), 0 < x.1.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst.snd)).mpr
        (hR.mono fun _ hx => Eventually.of_forall fun _ => hx)
    filter_upwards [hW] with x hx
    simp only [polynomialReading, G, F]
    congr 2
    funext h
    have hd : (d : ℕ) ≠ 0 := d.property.ne'
    simp only [Prod.map, id_eq, hx, mul_zero, add_zero, ite_true, zero_mul, zero_pow hd,
      div_zero, angleProjection]
    change _ = Circle.exp ((∑ a : Fin (d : ℕ), x.2 a * (h : ℝ) ^ (a : ℕ)) +
      leadingPhaseCoefficient d β x.1.2 * (h : ℝ) ^ (d : ℕ))
    rw [Circle.exp_add, circle_exp_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro a _
    rw [← Circle.exp_intCast_mul, Int.cast_pow, mul_comm]
  have hconst : Measurable (fun a : CoefficientInput d => polynomialReading d (a, (0, β))) :=
    (measurable_polynomialReading d).comp (measurable_id.prodMk measurable_const)
  rw [map_prod_dirac, map_with_constant _ _ (measurable_polynomialReading d), hproj,
    probability_map_comp _ (measurable_id.prodMap (continuous_angleProjection d).measurable) hconst]
  simp only [Function.comp_def]
  rw [he]
  have hG' : G =
      (Prod.map F id ∘ Prod.swap) ∘ (MeasurableEquiv.prodAssoc :
        (ResidueSpec.ProfiniteInt × ℝ) × (Fin (d : ℕ) → ℝ) ≃ᵐ _) := rfl
  rw [hG', ← probability_map_comp _ MeasurableEquiv.prodAssoc.measurable
    ((hF.prodMap measurable_id).comp measurable_swap)]
  unfold W
  rw [probability_map_prodAssoc, ← probability_map_comp _ measurable_swap (hF.prodMap measurable_id),
    ProbabilityMeasure.prod_swap, ← ProbabilityMeasure.map_prod_map _ _ hF measurable_id,
    probabilityMap_id]
  rfl

theorem polynomialTwistLimit : polynomialStatement := by
  intro N t C d β hN ht hs
  let c (j : ℕ) : ℝ × ℝ := ((((N j : ℕ) : ℝ))⁻¹, t j / ((N j : ℕ) : ℝ) ^ (d : ℕ))
  have hc : Tendsto c atTop (𝓝 (0, β)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).prodMk_nhds hs.2
  let X (j n : ℕ) : PolynomialInput d := (coefficientSample (N j) d (t j) n, c j)
  let ν := ResidueSamplingSpec.residuePositionLaw.prod (circleCoefficientLaw d)
  let μ : ProbabilityMeasure (PolynomialInput d) := ν.prod (diracProba ((0 : ℝ), β))
  have hX : Tendsto (fun j => (uniformPrefix (N j)).map (X j)) atTop (𝓝 μ) := by
    have hh := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((coefficient_convergence N t C d β hN ht hs).prodMk_nhds
        (continuous_diracProba.continuousAt.tendsto.comp hc))
    simpa only [Function.comp_def, map_prod_dirac, map_sample_with_constant, μ, ν, X] using hh
  have hfull : ∀ᵐ x ∂(μ : Measure (PolynomialInput d)), 0 < x.1.1.2 ∧ x.2.1 = 0 := by
    letI : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure := ⟨by simp [ResidueSamplingSpec.positionMeasure]⟩
    have hpos : ∀ᵐ u ∂(ResidueSamplingSpec.positionMeasure), 0 < u := by
      rw [positionMeasure_eq]
      exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun _ (hu : _ ∈ Ioo (0 : ℝ) 1) => hu.1)
    have hR : ∀ᵐ x ∂(ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure), 0 < x.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
        (Eventually.of_forall fun _ => hpos)
    have hν : ∀ᵐ x ∂(ν : Measure (CoefficientInput d)), 0 < x.1.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst.snd)).mpr
        (hR.mono fun _ hx => Eventually.of_forall fun _ => hx)
    have hright : ∀ᵐ x ∂(Measure.dirac ((0 : ℝ), β)), x.1 = 0 := by rw [ae_dirac_eq]; rfl
    exact (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_fst.fst.snd).inter
      (measurableSet_eq_fun measurable_snd.fst measurable_const))).mpr
        (hν.mono fun _ hy => hright.mono fun _ hx => ⟨hy, hx⟩)
  rw [← polynomialReading_model]
  exact weak_map_with_boundary _ μ X (fun j => observation (N j) (t j)) (polynomialReading d)
    (measurable_polynomialReading d) (G := {x | 0 < x.1.1.2 ∧ x.2.1 = 0})
    (fun _ hx => continuousAt_polynomialReading d hx.1 hx.2) hfull hX
    0 (prefix_initial_tendsto N hN 0) (fun j n hn => (polynomialReading_sample d (N j) (t j) hn).symm)

theorem polynomialTwistLocalLimit : polynomialLocalStatement := by
  intro N t C d β χ w hN hbound hs hw
  exact CentredLocal.adjoinLocalFactor N (fun j n => (observation (N j) (t j) n).1)
    (withResidues (polynomialPhasePositionLaw d β)) χ w hw hN
    (polynomialTwistLimit N t C d β hN hbound hs)

end
end ComplexShiftLimits
