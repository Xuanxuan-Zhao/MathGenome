import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MovingRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits

noncomputable section

open ComplexRealizationSpec
open RadialSpec RadialLimitSpec
open PhaseModelSpec (PhaseModelData MarkedPhaseSample phaseModelMarkedLaw fixedPhaseCentre)
open ShiftLimits.ProcessSpec (shiftedRow finiteProjection finiteMarginal)
open private probability_map_comp prefix_initial_tendsto weak_map_with_boundary from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private tendsto_map_parameter from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
open private observation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

private def radialPrimeValue (B : Set Nat.Primes) (a : RadialLogWeights B) (p : ℕ) : ℝ :=
  open Classical in
  if hp : p.Prime then
    if hb : (⟨p, hp⟩ : Nat.Primes) ∈ B then 0 else Real.exp (a ⟨⟨p, hp⟩, hb⟩)
  else 1

private def prescribedRadius (B : Set Nat.Primes) (a : RadialLogWeights B) (n : Positive) : ℝ :=
  n.val.factorization.prod (fun p k => radialPrimeValue B a p ^ k)

private theorem radialPrimeValue_nonneg (B : Set Nat.Primes) (a : RadialLogWeights B) (p : ℕ) :
    0 ≤ radialPrimeValue B a p := by
  unfold radialPrimeValue
  split
  · split <;> positivity
  · positivity

private theorem prescribedRadius_nonneg (B : Set Nat.Primes) (a : RadialLogWeights B) (n : Positive) :
    0 ≤ prescribedRadius B a n := by
  unfold prescribedRadius Finsupp.prod
  exact Finset.prod_nonneg fun p _ => pow_nonneg (radialPrimeValue_nonneg B a p) _

private theorem prescribedRadius_mul (B : Set Nat.Primes) (a : RadialLogWeights B) :
    IsCompletelyMultiplicative (prescribedRadius B a) := by
  intro m n
  simp only [prescribedRadius, PNat.mul_coe, Nat.factorization_mul m.ne_zero n.ne_zero]
  exact Finsupp.prod_add_index' (fun p => pow_zero _) (fun p => pow_add _)

private theorem prescribedRadius_data (B : Set Nat.Primes) (a : RadialLogWeights B) :
    HasRadialData (prescribedRadius B a) B a := by
  rintro ⟨p, hp⟩
  simp [prescribedRadius, radialPrimeValue, hp]
  rfl

theorem adjoinComplexModulus : adjoinModulusStatement := by
  intro B a ℓ g N μ ha hc hg
  obtain ⟨hN, hg⟩ := hg
  let R := prescribedRadius B a
  let f (n : Positive) : ℂ := (R n : ℂ) * (g n.val : ℂ)
  have hnorm (n : Positive) : ‖f n‖ = R n := by
    have hn : 0 ≤ R n := prescribedRadius_nonneg B a n
    simp [f, Complex.norm_real, abs_of_nonneg hn]
  refine ⟨f, ?_, ?_, hN, ?_⟩
  · intro m n
    change (↑(R (m * n)) : ℂ) * ↑(g (m.val * n.val)) = _
    have hR : R (m * n) = R m * R n := prescribedRadius_mul B a m n
    have hg' := congrArg (fun z : Circle => (z : ℂ)) (g.map_mul m.property n.property)
    change (↑(g (m.val * n.val)) : ℂ) = ↑(g m.val * g n.val) at hg'
    calc
      _ = (↑(R m * R n) : ℂ) * ↑(g m.val * g n.val) :=
        congrArg₂ (· * ·) (congrArg Complex.ofReal hR) hg'
      _ = _ := by
        push_cast
        dsimp [f]
        ring
  · simpa only [hnorm] using prescribedRadius_data B a
  let c (j : ℕ) := radialCentre B a (N j : ℕ)
  let P := (ℝ × (ℝ × ShiftSpec.Path Circle)) × ResidueSpec.ProfiniteInt
  let reorder (x : ℝ × MarkedPhaseSample) : P := ((x.1, x.2.2), x.2.1)
  have hreorder : Continuous reorder :=
    (continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst
  let word (n : ℕ) := shiftedRow g.circleExtend n
  let X (j n : ℕ) := (c j, (n : ℝ) / (N j : ℝ), word n)
  let μ' : ProbabilityMeasure P := μ.map (fun x => reorder (ℓ, x))
  have hmreorder : Measurable (fun x => reorder (ℓ, x)) :=
    hreorder.measurable.comp (measurable_const.prodMk measurable_id)
  have hx : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => (X j n, (n : ResidueSpec.ProfiniteInt)))) atTop (𝓝 μ') := by
    have ht := tendsto_map_parameter hg hc hreorder
    change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n : ℕ =>
      ((n : ResidueSpec.ProfiniteInt), (n : ℝ) / (N j : ℝ), word n))).map
        (fun y : MarkedPhaseSample => reorder (c j, y))) atTop (𝓝 μ') at ht
    refine ht.congr fun j => ?_
    exact probability_map_comp _ (measurable_of_countable _)
      (show Measurable (fun y : MarkedPhaseSample => reorder (c j, y)) from
        hreorder.measurable.comp (measurable_const.prodMk measurable_id))
  have hrad := RadialLimit.adjoinRadial N X μ' R B a
    (prescribedRadius_mul B a) (prescribedRadius_data B a) ha hN hx
  let pair (x : ResidueSpec.ProfiniteInt × ℝ × ShiftSpec.Path ℂ) := ((x.1, x.2.1), x.2.2)
  let unpair (x : (ResidueSpec.ProfiniteInt × ℝ) × ShiftSpec.Path ℂ) := (x.1.1, x.1.2, x.2)
  have hpair : Continuous pair := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hunpair : Continuous unpair := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  suffices hh : Tendsto (fun j => (markedEmpiricalLaw (extend f) (N j)).map pair) atTop
      (𝓝 ((radialPhaseMarkedLaw B a ℓ μ).map pair)) by
    have hh' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh hunpair
    have hcancel (ν : ShiftSpec.MarkedLaw ℂ) : (ν.map pair).map unpair = ν := by
      rw [probability_map_comp _ hpair.measurable hunpair.measurable,
        show unpair ∘ pair = id from rfl]
      exact Subtype.ext Measure.map_id
    simpa only [hcancel, Function.comp_apply] using hh'
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let Q := P × ShiftSpec.Path (ℝ × ℝ)
  let proj (x : (ResidueSpec.ProfiniteInt × ℝ) × ShiftSpec.Path ℂ) :=
    (x.1, finiteProjection H x.2)
  let read (x : Q) : (ResidueSpec.ProfiniteInt × ℝ) × (H → ℂ) :=
    ((x.1.2, x.1.1.2.1), fun h =>
      ((Real.exp x.1.1.1 * (x.2 h.val).2 : ℝ) : ℂ) * (x.1.1.2.2 h.val : ℂ))
  have hread : Continuous read := by
    apply Continuous.prodMk
    · exact continuous_fst.snd.prodMk continuous_fst.fst.snd.fst
    · apply continuous_pi
      intro h
      exact (Complex.continuous_ofReal.comp
        ((Real.continuous_exp.comp continuous_fst.fst.fst).mul
          (((continuous_apply h.val).comp continuous_snd).snd))).mul
        (continuous_subtype_val.comp ((continuous_apply h.val).comp continuous_fst.fst.snd.snd))
  let K := H.sup fun h => (-h).toNat
  have ht := weak_map_with_boundary (fun j => uniformPrefix (N j))
    (μ'.map (fun y => (y, radialObservation B a y.2))) _
    (fun j n => (((n : ResidueSpec.ProfiniteInt), (n : ℝ) / (N j : ℝ)), finiteProjection H (shiftedRow (extend f) n)))
    read hread.measurable (G := Set.univ) (fun _ _ => hread.continuousAt)
    (ae_of_all _ fun _ => Set.mem_univ _) hrad K (prefix_initial_tendsto N hN K) (by
      intro j n hn
      refine Prod.ext rfl ?_
      funext h
      have hh : (-h.val).toNat ≤ K :=
        Finset.le_sup (f := fun k : ℤ => (-k).toNat) h.property
      have hpos : 0 < (n : ℤ) + h.val := by omega
      change extend f ((n : ℤ) + h.val) =
        ((Real.exp (c j) * (normalizedObservation R B a (N j) ((n : ℤ) + h.val)).2 : ℝ) : ℂ) *
          (g.circleExtend ((n : ℤ) + h.val) : ℂ)
      simp only [normalizedObservation, ShiftSpec.extend, dite_eq_left hpos,
        ShiftLimits.Phase.circleExtend, f]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rfl)
  have hproj : Measurable proj :=
    measurable_fst.prodMk (Measurable.of_eval fun h => (measurable_pi_apply h.val).comp measurable_snd)
  have hobs : Measurable (fun y : P => (y, radialObservation B a y.2)) :=
    measurable_id.prodMk ((observation_measurable B a).comp measurable_snd)
  change Tendsto (fun j => (((markedEmpiricalLaw (extend f) (N j)).map pair).map proj)) atTop
    (𝓝 (((radialPhaseMarkedLaw B a ℓ μ).map pair).map proj))
  simp_rw [probability_map_comp _ hpair.measurable hproj,
    ShiftSpec.markedEmpiricalLaw, probability_map_comp _ (measurable_of_countable _)
      (hproj.comp hpair.measurable), ComplexModelSpec.radialPhaseMarkedLaw,
    probability_map_comp _ (measurableComplexMarkedWord B a ℓ) (hproj.comp hpair.measurable)]
  rw [probability_map_comp _ hobs hread.measurable,
    probability_map_comp _ hmreorder (hread.measurable.comp hobs)] at ht
  exact ht

theorem complexRealization : realizationStatement := by
  classical
  intro B a ℓ phase hadm
  obtain ⟨ha, hp⟩ := hadm
  have finish (g : Phase) (N : ℕ → Positive)
      (hc : Tendsto (fun j => radialCentre B a (N j : ℕ)) atTop (𝓝 ℓ))
      (hg : IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N (phaseModelMarkedLaw phase)) :
      ∃ (f : Positive → ℂ) (N : ℕ → Positive),
        IsCompletelyMultiplicative f ∧ HasRadialData (fun n => ‖f n‖) B a ∧
          IsMarkedShiftLimitAlong (fun _ => extend f) N
            (radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw phase)) := by
    obtain ⟨f, hf, hdata, hlim⟩ := adjoinComplexModulus B a ℓ g N _ ha hc hg
    exact ⟨f, N, hf, hdata, hlim⟩
  cases phase with
  | haar =>
    obtain ⟨N, hN, hc⟩ := hp
    have : IsProbabilityMeasure (RandomRootsSpec.law none) := by
      unfold RandomRootsSpec.law
      infer_instance
    obtain ⟨v, hv⟩ := almostSureHaar.exists
    have hn : Tendsto N atTop atTop := tendsto_atTop.2 fun K => hN.eventually_ge_atTop K.val
    exact finish (ofPrimeValues v) N hc ⟨hN, hv.comp hn⟩
  | fixed r χ w t η =>
    obtain ⟨hw, ⟨N, hN, hpair⟩, _⟩ := hp
    obtain ⟨hc, hphase⟩ := (Prod.tendsto_iff _ _).mp hpair
    obtain ⟨g, _, hg⟩ := fixedRealization r χ w t η N hw hN hphase
    exact finish g N hc hg
  | moving r χ w d β ρ =>
    obtain ⟨hm, ⟨L, hL, hc⟩, _⟩ := hp
    have hunbounded (K : Positive) : ∃ N ∈ Set.range L, K < N := by
      obtain ⟨j, hj⟩ := (hL.eventually_gt_atTop K.val).exists
      exact ⟨L j, ⟨j, rfl⟩, hj⟩
    obtain ⟨g, N, _, _, hNS, hg⟩ :=
      MovingRealization.realization r χ w d β ρ hm (Set.range L) hunbounded ∅ (fun _ => 1)
    choose k hk using hNS
    have h : Tendsto k atTop atTop := by
      apply tendsto_atTop.2
      intro m
      filter_upwards [hg.1.eventually_gt_atTop ((Finset.range m).sup fun i => (L i).val)]
        with j hj
      by_contra! hkj
      have hle := Finset.le_sup (f := fun i => (L i).val) (Finset.mem_range.mpr hkj)
      exact (not_le_of_gt hj) ((congrArg PNat.val (hk j)) ▸ hle)
    exact finish g N ((hc.comp h).congr fun j => congrArg (fun n : Positive =>
      radialCentre B a n.val) (hk j)) hg

theorem zeroComplexRealization : zeroRealizationStatement := by
  change Tendsto (empiricalLaw (extend (fun _ : Positive => (0 : ℂ)))) atTop
    (𝓝 zeroComplexLaw)
  apply tendsto_iff_seq_tendsto.mpr
  intro N hN
  have hNat := tendsto_PNat_val_atTop_atTop.comp hN
  apply (WindowConvergence.weakConverges_path_iff _ _).mpr
  intro H
  let K := H.sup fun h => (-h).toNat
  let Z : ProbabilityMeasure Unit := diracProba ()
  have hZ : ∀ j, (uniformPrefix (N j)).map (fun _ : ℕ => ()) = Z := by
    intro j
    apply Subtype.ext
    simp [Z, diracProba, ProbabilityMeasure.toMeasure_map, Measure.map_const]
  have hz : Tendsto (fun j => (uniformPrefix (N j)).map (fun _ : ℕ => ())) atTop (𝓝 Z) :=
    tendsto_const_nhds.congr (fun j => (hZ j).symm)
  let F : Unit → H → ℂ := fun _ _ => 0
  have hF : Continuous F := continuous_const
  have ht := weak_map_with_boundary (fun j => uniformPrefix (N j)) Z (fun _ _ => ())
    (fun j n => finiteProjection H (shiftedRow (extend (fun _ : Positive => (0 : ℂ))) n))
    F hF.measurable (G := Set.univ) (fun _ _ => hF.continuousAt)
    (ae_of_all _ fun _ => Set.mem_univ _) hz K (prefix_initial_tendsto N hNat K) (by
      intro j n hn
      funext h
      have hh : (-h.val).toNat ≤ K :=
        Finset.le_sup (f := fun k : ℤ => (-k).toNat) h.property
      have hpos : 0 < (n : ℤ) + h.val := by omega
      simp [finiteProjection, shiftedRow, ShiftSpec.extend, hpos, F])
  have hproj : Measurable (finiteProjection (E := ℂ) H) :=
    Measurable.of_eval fun h => measurable_pi_apply h.val
  have hlim : Z.map F = finiteMarginal H zeroComplexLaw := by
    apply Subtype.ext
    change Measure.map F (Measure.dirac ()) =
      Measure.map (finiteProjection H) (Measure.dirac (0 : ShiftSpec.Path ℂ))
    rw [Measure.map_dirac' hF.measurable, Measure.map_dirac' hproj]
    rfl
  rw [hlim] at ht
  simpa only [Function.comp_apply, ShiftLimits.ProcessSpec.finiteMarginal,
    ShiftLimits.ProcessSpec.empiricalLaw, probability_map_comp _ (measurable_of_countable _)
    hproj, Function.comp_def] using ht

-- Choose a logarithmic increment of the correct sign after one whole turn.
private theorem phase_logIncrement {t : ℝ} (ht : t ≠ 0) (z : Circle) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 3 * Real.pi / |t| ∧ Circle.exp (t * s) = z := by
  let α := (z : ℂ).arg
  have hlo : -Real.pi < α := Complex.neg_pi_lt_arg _
  have hhi : α ≤ Real.pi := Complex.arg_le_pi _
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · refine ⟨(α - 2 * Real.pi) / t, by rw [← neg_div_neg_eq]; exact div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [abs_of_neg hneg, div_neg_eq_neg_div, ← neg_div]
      exact div_le_div_of_nonpos_of_le hneg.le (by linarith)
    · rw [mul_div_cancel₀ _ ht, Circle.exp_sub, Circle.exp_two_pi, div_one]
      exact Circle.exp_arg z
  · refine ⟨(α + 2 * Real.pi) / t, div_nonneg (by linarith) hpos.le, ?_, ?_⟩
    · rw [abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · rw [mul_div_cancel₀ _ ht, Circle.exp_add, Circle.exp_two_pi, mul_one]
      exact Circle.exp_arg z

theorem rescaleFixedCentre : rescaleFixedCentreStatement := by
  classical
  intro B a w t ha hw ht
  let L := 3 * Real.pi / |t|
  let A := Real.exp L
  have hA : 1 < A := Real.one_lt_exp_iff.mpr (by dsimp [L]; positivity)
  refine ⟨A, hA, ?_⟩
  intro N ℓ η hN hc
  choose s hs₀ hsL hphase using fun j : ℕ =>
    phase_logIncrement ht (η / fixedPhaseCentre w t (N j))
  let x (j : ℕ) := (N j : ℝ) * Real.exp (s j)
  have hxlo (j : ℕ) : (N j : ℝ) ≤ x j := by
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (hs₀ j))
  have hxpos (j : ℕ) : 0 < x j := lt_of_lt_of_le (by positivity) (hxlo j)
  let M (j : ℕ) : Positive :=
    ⟨⌊x j⌋₊, (N j).property.trans_le (Nat.le_floor (hxlo j))⟩
  have hNM (j : ℕ) : N j ≤ M j := Nat.le_floor (hxlo j)
  have hfloor (j : ℕ) : (M j : ℝ) ≤ x j := Nat.floor_le (hxpos j).le
  have hMhi (j : ℕ) : (M j : ℝ) ≤ A * (N j : ℝ) := by
    refine (hfloor j).trans ?_
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsL j)) (by positivity)
  have hM : Tendsto (fun j => (M j : ℕ)) atTop atTop := tendsto_atTop_mono hNM hN
  refine ⟨M, fun j => ⟨hNM j, hMhi j⟩, hM, ?_⟩
  apply Tendsto.prodMk_nhds
  · have he : Tendsto (fun j => radialCentre B a (M j : ℕ) - radialCentre B a (N j : ℕ))
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hN.eventually (radialCentreWindow B a ha A hA ε hε)] with j hj
      simpa only [Real.dist_eq, sub_zero] using hj (M j : ℕ) (hNM j) (hMhi j)
    simpa only [sub_add_cancel, zero_add] using he.add hc
  · have hr : Tendsto (fun j => centreRotation w (M j : ℕ) / centreRotation w (N j : ℕ))
        atTop (𝓝 1) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hN.eventually (centreRotationUniform w hw A hA ε hε)] with j hj
      exact hj (M j : ℕ) (hNM j) (hMhi j)
    let e (j : ℕ) := (M j : ℝ) / x j
    have hx : Tendsto x atTop atTop :=
      tendsto_atTop_mono hxlo (tendsto_natCast_atTop_atTop.comp hN)
    have helo (j : ℕ) : 1 - (x j)⁻¹ ≤ e j := by
      have hh := Nat.lt_floor_add_one (x j)
      have heq : 1 - (x j)⁻¹ = (x j - 1) / x j := by
        rw [sub_div, div_self (hxpos j).ne', one_div]
      rw [heq]
      exact div_le_div_of_nonneg_right (by change x j < (M j : ℝ) + 1 at hh; linarith) (hxpos j).le
    have he : Tendsto e atTop (𝓝 1) :=
      (by simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hx) :
        Tendsto (fun j => 1 - (x j)⁻¹) atTop (𝓝 1)).squeeze tendsto_const_nhds helo
          (fun j => (div_le_one (hxpos j)).mpr (hfloor j))
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp he
    rw [Real.log_one] at hl
    have hturn := Circle.exp.continuous.continuousAt.tendsto.comp (hl.const_mul t)
    rw [mul_zero, Circle.exp_zero] at hturn
    have hlim := (hr.mul hturn).mul (tendsto_const_nhds (x := η) (f := atTop))
    simp only [one_mul] at hlim
    apply hlim.congr
    intro j
    change (centreRotation w (M j : ℕ) / centreRotation w (N j : ℕ)) *
      Circle.exp (t * Real.log (e j)) * η = fixedPhaseCentre w t (M j)
    have hlog : Real.log (M j : ℝ) = Real.log (e j) + (Real.log (N j : ℝ) + s j) := by
      have hmul : e j * x j = (M j : ℝ) := div_mul_cancel₀ _ (hxpos j).ne'
      rw [← hmul, Real.log_mul (by dsimp [e]; positivity) (hxpos j).ne']
      congr 1
      exact (Real.log_mul (by positivity) (Real.exp_ne_zero _)).trans
        (by rw [Real.log_exp])
    have heta := (div_eq_iff_eq_mul).mp (hphase j).symm
    have expand (K : Positive) : fixedPhaseCentre w t K =
        centreRotation w K.val * Circle.exp (t * Real.log (K : ℝ)) := rfl
    rw [heta, expand (N j), expand (M j), hlog, mul_add, mul_add, Circle.exp_add, Circle.exp_add]
    calc
      _ = ((centreRotation w (M j : ℕ) / centreRotation w (N j : ℕ)) *
          centreRotation w (N j : ℕ)) *
          (Circle.exp (t * Real.log (e j)) *
            (Circle.exp (t * Real.log (N j : ℝ)) * Circle.exp (t * s j))) := by ac_rfl
      _ = _ := by rw [div_mul_cancel]

theorem allPhasesAtDrift : allPhasesAtDriftStatement := by
  intro B a w t ℓ ha hw ht hℓ η
  obtain ⟨N, hN, hc⟩ := hℓ
  obtain ⟨_, _, h⟩ := rescaleFixedCentre B a w t ha hw ht
  obtain ⟨M, _, hM, hp⟩ := h N ℓ η hN hc
  exact ⟨M, hM, hp⟩

end

end ComplexShiftLimits
