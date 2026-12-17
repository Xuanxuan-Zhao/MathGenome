import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.IidPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ComplexShiftLimits

noncomputable section

open ShiftLimits.ProcessSpec (iid circleHaar firstProcessMarginal secondProcessMarginal)
open IidPhaseSpec (unityMarginal)

local notation "moment" => ShiftLimits.MomentsSpec.fourierMoment

open private iidMarked iidMarked_meas iidMarked_cellMoment marked_empirical_marks
  marked_limit_marks cellMoment empirical_cellMoment cellMoment_of_weak cellMoment_empty
  cell_measurable cell marks iidMarked_marks continuous_marks from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization
open private haarMoment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomRoots
open private primeChoicesProb from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization
open private probability_map_comp fiber from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private continuous_collect continuous_expand collect_expandedEmpiricalLaw continuous_pairPaths
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining

private theorem full_iid_of_marked (f : Phase) (ν : ProbabilityMeasure Circle)
    (h : Tendsto (markedEmpiricalLaw f.circleExtend) atTop (𝓝 (iidMarked ν))) :
    ShiftSpec.IsFullShiftLimit f.circleExtend (iid ν) := by
  have hp : (iidMarked ν).map (fun x => x.2.2) = iid ν := by
    apply ProbabilityMeasure.toMeasure_injective
    have hm : Measurable (fun x : PhaseModelSpec.MarkedPhaseSample => x.2.2) :=
      measurable_snd.comp measurable_snd
    have hr : Measurable (fun x : (ResidueSpec.ProfiniteInt × ℝ) × Path Circle =>
        (x.1.1, x.1.2, x.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    rw [ProbabilityMeasure.toMeasure_map, iidMarked_meas, Measure.map_map hm hr]
    exact Measure.snd_prod
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (continuous_snd.comp continuous_snd)
  change Tendsto (fun N => (markedEmpiricalLaw f.circleExtend N).map (fun x => x.2.2))
    atTop (𝓝 ((iidMarked ν).map (fun x => x.2.2))) at ht
  have heq : (fun N => (markedEmpiricalLaw f.circleExtend N).map (fun x => x.2.2)) =
      empiricalLaw f.circleExtend := funext (markedMarginal f.circleExtend)
  rw [heq, hp] at ht
  exact ht

private theorem realize_iid (ν : ProbabilityMeasure Circle)
    (hν : ν = circleHaar ∨ ∃ r : ℕ+, ν = unityMarginal r) :
    ∃ f : Phase, ShiftSpec.IsFullShiftLimit f.circleExtend (iid ν) := by
  rcases hν with rfl | ⟨r, rfl⟩
  · let := primeChoicesProb none
    obtain ⟨x, hx⟩ := almostSureHaar.exists
    exact ⟨ShiftSpec.ofPrimeValues x, full_iid_of_marked _ _ hx⟩
  · let := primeChoicesProb (some (r, (1 : Phase)))
    obtain ⟨x, hx⟩ := (almostSureUnity r).exists
    exact ⟨ShiftSpec.ofPrimeValues x, full_iid_of_marked _ _ hx⟩

private theorem full_iid_in_shiftLimitSet (f : Phase) (ν : ProbabilityMeasure Circle)
    (h : ShiftSpec.IsFullShiftLimit f.circleExtend (iid ν)) :
    iid ν ∈ ShiftSpec.shiftLimitSet f.circleExtend := by
  let N (j : ℕ) : Positive := ⟨j + 1, Nat.succ_pos _⟩
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone
    · exact fun _ _ hle => Nat.succ_le_succ hle
    · exact fun t => ⟨t.val, Nat.le_succ _⟩
  exact ⟨N, tendsto_add_atTop_nat 1, h.comp hN⟩

private abbrev Sample := PhaseModelSpec.MarkedPhaseSample
private abbrev MarkPair := ResidueSpec.ProfiniteInt × ℝ
private abbrev Word := Path Circle

/-- Adjoin the two sampling marks and pass to a subsequence. Stationarity and
disjointness give the product of their limiting law with the iid word. -/
private theorem iid_marked_subsequence (f : Phase) (ν : ProbabilityMeasure Circle)
    (N : ℕ → Positive) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (h : Tendsto (fun j => empiricalLaw f.circleExtend (N j)) atTop (𝓝 (iid ν))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => markedEmpiricalLaw f.circleExtend (N (φ j))) atTop
        (𝓝 (iidMarked ν)) := by
  let a : Path (Circle × Unit) := fun i => (f.circleExtend i, ())
  let drop (x : ResidueSpec.ProfiniteInt × ℝ × Path (Circle × Unit)) : Sample :=
    (x.1, x.2.1, fun i => (x.2.2 i).1)
  have hd : Continuous drop := by unfold drop; fun_prop
  have he (T : Positive) :
      (markedEmpiricalLaw a T).map drop = markedEmpiricalLaw f.circleExtend T := by
    unfold markedEmpiricalLaw ShiftSpec.markedEmpiricalLaw
    rw [probability_map_comp _ (measurable_of_countable _) hd.measurable]
    rfl
  let : BorelSpace BackgroundJoiningSpec.Marks := Prod.borelSpace
  let : BorelSpace (Unit × BackgroundJoiningSpec.Marks) := Prod.borelSpace
  let : BorelSpace (Circle × (Unit × BackgroundJoiningSpec.Marks)) := Prod.borelSpace
  let : BorelSpace (Path (Circle × (Unit × BackgroundJoiningSpec.Marks))) := Pi.borelSpace
  let : BorelSpace (Circle × Unit) := Prod.borelSpace
  let : BorelSpace (Path (Circle × Unit)) := Pi.borelSpace
  let : BorelSpace (ℝ × Path (Circle × Unit)) := Prod.borelSpace
  let : BorelSpace (ResidueSpec.ProfiniteInt × ℝ × Path (Circle × Unit)) := Prod.borelSpace
  obtain ⟨σ, φ, hφ, hσ⟩ := probabilityMeasureSubsequence
    (fun j => BackgroundJoining.expandedEmpiricalLaw a (N j))
  let μ := σ.map BackgroundJoining.collect
  have hm : ShiftSpec.IsMarkedShiftLimitAlong (fun _ => a) (N ∘ φ) μ := by
    refine ⟨hN.comp hφ.tendsto_atTop, ?_⟩
    simpa only [Function.comp_apply, collect_expandedEmpiricalLaw] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hσ continuous_collect
  have hm₀ : Tendsto (fun j => markedEmpiricalLaw f.circleExtend (N (φ j))) atTop
      (𝓝 (μ.map drop)) := by
    simpa only [Function.comp_apply, he] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm.2 hd
  have hmarks := marked_limit_marks f.circleExtend (N ∘ φ) hm.1 hm₀
  have hf : firstProcessMarginal (BackgroundJoining.expandedLaw μ) = iid ν := by
    have hex := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm.2 continuous_expand
    have hfirst := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hex
      (continuous_pi fun i => (continuous_apply i).fst)
    apply tendsto_nhds_unique _ (h.comp hφ.tendsto_atTop)
    change Tendsto (fun j => firstProcessMarginal
      (BackgroundJoining.expandedEmpiricalLaw a (N (φ j)))) atTop
        (𝓝 (firstProcessMarginal (BackgroundJoining.expandedLaw μ))) at hfirst
    rw [show (fun j => (firstProcessMarginal (BackgroundJoining.expandedEmpiricalLaw a (N (φ j))))) =
      (fun j => empiricalLaw f.circleExtend (N j)) ∘ φ from
        funext fun j => BackgroundJoining.firstExpandedEmpiricalLaw a (N (φ j))] at hfirst
    exact hfirst
  let ρ := secondProcessMarginal (BackgroundJoining.expandedLaw μ)
  have hzero : EntropySpec.processEntropy ρ = 0 := by
    apply BackgroundJoining.backgroundEntropyZero _ _ μ hm
    have hp : firstProcessMarginal ρ = (ρ.map (fun _ => ())).map (fun u _ => u) := by
      change ρ.map (fun x i => (x i).1) = _
      rw [probability_map_comp _ measurable_const (measurable_pi_iff.mpr fun _ => measurable_id)]
    rw [hp]
    exact constantPathEntropyZero _
  have hind := BackgroundJoining.iidLimit _ _ μ ν ρ hm hf rfl hzero
  let g (y : Path (Unit × BackgroundJoiningSpec.Marks)) : MarkPair :=
    ((y 0).2.1, (y 0).2.2.val)
  have hg : Measurable g := by
    exact ((measurable_pi_apply (0 : ℤ)).snd.fst).prodMk
      (measurable_subtype_coe.comp (measurable_pi_apply (0 : ℤ)).snd.snd)
  let attach (p : Word × MarkPair) : Sample := (p.2.1, p.2.2, p.1)
  have ha : Measurable attach := measurable_snd.fst.prodMk
    (measurable_snd.snd.prodMk measurable_fst)
  have hproduct : (μ.map drop : Measure Sample) =
      (((iid ν : ProbabilityMeasure Word) : Measure Word).prod
        ((ρ : Measure _).map g)).map attach := by
    have hj : Measurable (fun p : Word × Path (Unit × BackgroundJoiningSpec.Marks) =>
        BackgroundJoiningSpec.collect (ShiftLimits.ProcessSpec.pairPaths p.1 p.2)) :=
      (continuous_collect.comp continuous_pairPaths).measurable
    have hmap := Measure.map_prod_map (iid ν : Measure Word) (ρ : Measure _) measurable_id hg
    rw [Measure.map_id] at hmap
    rw [ProbabilityMeasure.toMeasure_map, hind, Measure.map_map hd.measurable hj, hmap,
      Measure.map_map ha (measurable_id.prodMap hg)]
    rfl
  have hgρ : (ρ : Measure _).map g = (ResidueSamplingSpec.residuePositionLaw : Measure MarkPair) := by
    have hh' : ((μ.map drop).map marks : Measure MarkPair) =
        (((iid ν : Measure Word).prod ((ρ : Measure _).map g))).snd := by
      rw [ProbabilityMeasure.toMeasure_map, hproduct,
        Measure.map_map (by exact measurable_fst.prodMk measurable_snd.fst) ha]
      rfl
    rw [hmarks, Measure.snd_prod] at hh'
    exact hh'.symm
  have hfinal : μ.map drop = iidMarked ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hproduct, hgρ, iidMarked_meas, ← Measure.prod_swap
      (μ := (ResidueSamplingSpec.residuePositionLaw : Measure MarkPair)) (ν := (iid ν : Measure Word)),
      Measure.map_map ha measurable_swap]
    rfl
  exact ⟨φ, hφ, hfinal ▸ hm₀⟩

private def positionCut (p : Positive) : ℚ := (p.val : ℚ)⁻¹

private theorem prefix_condition (N p : Positive) {n : ℕ} (hn : n ∈ Finset.Icc 1 N.val) :
    (0 : ℝ) < (n : ℝ) / N.val ∧ (n : ℝ) / N.val ≤ (positionCut p : ℝ) ↔
      n ≤ N.val / p.val := by
  have hN : (0 : ℝ) < N.val := by exact_mod_cast N.pos
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  rw [positionCut, Rat.cast_inv, Rat.cast_natCast, inv_eq_one_div, div_le_div_iff₀ hN hp,
    one_mul, Nat.le_div_iff_mul_le p.pos]
  simp only [div_pos hn' hN, true_and]
  exact_mod_cast (Iff.rfl : n * p.val ≤ N.val ↔ n * p.val ≤ N.val)

private theorem multiples_condition (N p : Positive) {n : ℕ} (hn : n ∈ Finset.Icc 1 N.val) :
    RandomRootsSpec.intervalWeight p.val 0 0 1 false true N.val n =
      if p.val ∣ n then 1 else 0 := by
  have hN : (0 : ℝ) < N.val := by exact_mod_cast N.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hle : (n : ℝ) ≤ N.val := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  simp [RandomRootsSpec.intervalWeight, div_pos hn' hN, (div_le_one hN).mpr hle,
    Nat.dvd_iff_mod_eq_zero]

private theorem prefix_weight (N p : Positive) {n : ℕ} (hn : n ∈ Finset.Icc 1 N.val) :
    RandomRootsSpec.intervalWeight 1 0 0 (positionCut p) false true N.val n =
      if n ≤ N.val / p.val then 1 else 0 := by
  simpa [RandomRootsSpec.intervalWeight, Nat.mod_one] using
    (if_congr (prefix_condition N p hn) rfl rfl :
      (if (0 : ℝ) < (n : ℝ) / N.val ∧ (n : ℝ) / N.val ≤ (positionCut p : ℝ)
        then (1 : ℂ) else 0) = _)

private theorem sum_multiples (N p : Positive) (g : ℕ → ℂ) :
    ∑ n ∈ (Finset.Icc 1 N.val).filter (p.val ∣ ·), g n =
      ∑ n ∈ Finset.Icc 1 (N.val / p.val), g (p.val * n) := by
  symm
  apply Finset.sum_bij (fun n _ => p.val * n)
  · intro n hn
    have ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos p.pos hl, by
        rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le p.pos).mp hu⟩, dvd_mul_right _ _⟩
  · intro n _ m _ h
    exact Nat.eq_of_mul_eq_mul_left p.pos h
  · intro n hn
    obtain ⟨hn, k, rfl⟩ := Finset.mem_filter.mp hn
    have ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra! hk
      have : k = 0 := by omega
      simp [this] at hl
    · apply (Nat.le_div_iff_mul_le p.pos).mpr
      rwa [Nat.mul_comm]
  · intros
    rfl

private theorem prefix_filter (N p : Positive) :
    (Finset.Icc 1 N.val).filter (· ≤ N.val / p.val) = Finset.Icc 1 (N.val / p.val) := by
  ext n
  have h := Nat.div_le_self N.val p.val
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- Both marked tests are normalized by the original sample size. Reindexing
the multiples of (p) gives the initial prefix and one factor of (f(p)^b). -/
private theorem cellMoment_dilation (f : Phase) (N p : Positive) (b : ℤ) :
    cellMoment (markedEmpiricalLaw f.circleExtend N) (cell p 0 0 1) {0} (fun _ => b) =
      (f p.val : ℂ) ^ b *
        cellMoment (markedEmpiricalLaw f.circleExtend N)
          (cell 1 0 0 (positionCut p)) {0} (fun _ => b) := by
  rw [empirical_cellMoment, empirical_cellMoment]
  have hsum (q : Positive) (u : ℚ) :
      ShiftLimits.Phase.mean N.val (fun n =>
        RandomRootsSpec.intervalWeight q.val (0 : ZMod q.val).val 0 u false true N.val n *
          ∏ h : ({0} : Finset ℤ), (f.circleExtend ((n : ℤ) + h.val) : ℂ) ^ b) =
      (∑ n ∈ Finset.Icc 1 N.val, RandomRootsSpec.intervalWeight q.val 0 0 u false true N.val n *
        (f n : ℂ) ^ b) / (N.val : ℂ) := by
    unfold ShiftLimits.Phase.mean
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only
    rw [Fintype.prod_subsingleton _ (⟨0, Finset.mem_singleton_self 0⟩ : ({0} : Finset ℤ))]
    simp [ShiftLimits.Phase.circleExtend]
  rw [hsum, hsum]
  have hleft :
      (∑ n ∈ Finset.Icc 1 N.val, RandomRootsSpec.intervalWeight p.val 0 0 1 false true N.val n *
        (f n : ℂ) ^ b) = ∑ n ∈ Finset.Icc 1 (N.val / p.val), (f (p.val * n) : ℂ) ^ b := by
    rw [← sum_multiples N p (fun n => (f n : ℂ) ^ b)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    rw [multiples_condition N p hn]
    split_ifs <;> simp
  have hright :
      (∑ n ∈ Finset.Icc 1 N.val,
        RandomRootsSpec.intervalWeight 1 0 0 (positionCut p) false true N.val n *
          (f n : ℂ) ^ b) = ∑ n ∈ Finset.Icc 1 (N.val / p.val), (f n : ℂ) ^ b := by
    rw [← prefix_filter N p, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    rw [prefix_weight N p hn]
    split_ifs <;> simp
  simp only [PNat.val_ofNat]
  rw [hleft, hright, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [f.map_mul p.pos (Finset.mem_Icc.mp hn).1, Circle.coe_mul, mul_zpow]

private theorem left_cell_mass (ν : ProbabilityMeasure Circle) (p : Positive) (b : ℤ) :
    cellMoment (iidMarked ν) (cell p 0 0 1) ∅ (fun _ => b) = (p.val : ℂ)⁻¹ := by
  rw [cellMoment_empty _ (cell_measurable _ _ _ _)]
  have hp : ((iidMarked ν : Measure Sample) (marks ⁻¹' cell p 0 0 1)) =
      (ResidueSamplingSpec.residuePositionLaw : Measure MarkPair) (cell p 0 0 1) := by
    rw [← iidMarked_marks ν, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply continuous_marks.measurable (cell_measurable _ _ _ _)]
  rw [hp]
  let : NeZero p.val := ⟨p.ne_zero⟩
  change ((((ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure)
    (fiber p.val 0 ×ˢ Ioc (↑(0 : ℚ) : ℝ) (↑(1 : ℚ) : ℝ))).toReal : ℝ) : ℂ) = _
  let : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure := ⟨by simp [ResidueSamplingSpec.positionMeasure]⟩
  rw [Measure.prod_prod, show ResidueSpec.residueHaar (fiber p.val 0) = (p.val : ℝ≥0∞)⁻¹ from
    OrdinaryV89.ProfiniteInt.haar_residue_mass p.val 0]
  have hh : ResidueSamplingSpec.positionMeasure (Ioc (0 : ℝ) 1) = 1 := by
    rw [ResidueSamplingSpec.positionMeasure, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Icc_self, Real.volume_Ioc]
    simp
  simp [hh, ENNReal.toReal_inv]

private theorem iid_cellMoment (ν : ProbabilityMeasure Circle) (q : Positive) (u : ℚ) (k : ℤ) :
    cellMoment (iidMarked ν) (cell q 0 0 u) {0} (fun _ => k) =
      cellMoment (iidMarked ν) (cell q 0 0 u) ∅ (fun _ => (0 : ℤ)) * moment ν k := by
  rw [iidMarked_cellMoment ν (cell_measurable _ _ _ _)]
  simp only [Finset.prod_singleton]
  rw [cellMoment_empty _ (cell_measurable _ _ _ _),
    cellMoment_empty _ (cell_measurable _ _ _ _) (fun _ => (0 : ℤ))]
  rfl

private theorem moment_forces_power (f : Phase) (ν : ProbabilityMeasure Circle)
    (N : ℕ → Positive)
    (h : Tendsto (fun j => markedEmpiricalLaw f.circleExtend (N j)) atTop (𝓝 (iidMarked ν)))
    (b : ℤ) (hb : moment ν b ≠ 0) (p : Positive) : f p.val ^ b = 1 := by
  have hrel (k : ℤ) :
      cellMoment (iidMarked ν) (cell p 0 0 1) {0} (fun _ => k) =
        (f p.val : ℂ) ^ k * cellMoment (iidMarked ν)
          (cell 1 0 0 (positionCut p)) {0} (fun _ => k) := by
    have hl := cellMoment_of_weak _ _ h (iidMarked_marks ν) p 0 0 1 {0} (fun _ => k)
    have hr := cellMoment_of_weak _ _ h (iidMarked_marks ν) 1 0 0 (positionCut p) {0} (fun _ => k)
    exact tendsto_nhds_unique hl
      ((hr.const_mul ((f p.val : ℂ) ^ k)).congr fun j => (cellMoment_dilation f (N j) p k).symm)
  have hzero : moment ν 0 = 1 := ShiftLimits.fourierMoment_zero ν
  have he := hrel 0
  rw [iid_cellMoment, iid_cellMoment, hzero, mul_one, mul_one, zpow_zero, one_mul,
    left_cell_mass] at he
  have hh := hrel b
  rw [iid_cellMoment, iid_cellMoment, left_cell_mass, ← he] at hh
  have hn : (p.val : ℂ)⁻¹ * moment ν b ≠ 0 :=
    mul_ne_zero (inv_ne_zero (by exact_mod_cast p.ne_zero)) hb
  apply Circle.coe_injective
  rw [Circle.coe_zpow, Circle.coe_one]
  apply mul_right_cancel₀ hn
  simpa only [one_mul] using hh.symm

private theorem moment_eq_one_of_power (f : Phase) (ν : ProbabilityMeasure Circle)
    (N : ℕ → Positive)
    (h : Tendsto (fun j => markedEmpiricalLaw f.circleExtend (N j)) atTop (𝓝 (iidMarked ν)))
    (b : ℤ) (hb : ∀ n : ℕ, f n ^ b = 1) : moment ν b = 1 := by
  have ht (k : ℤ) := cellMoment_of_weak _ _ h (iidMarked_marks ν) 1 0 0 1 {0} (fun _ => k)
  have he (j : ℕ) : cellMoment (markedEmpiricalLaw f.circleExtend (N j))
      (cell 1 0 0 1) {0} (fun _ => b) =
      cellMoment (markedEmpiricalLaw f.circleExtend (N j))
      (cell 1 0 0 1) {0} (fun _ => (0 : ℤ)) := by
    rw [empirical_cellMoment, empirical_cellMoment]
    have hb' (n : ℤ) : (f.circleExtend n : ℂ) ^ b = 1 :=
      (Circle.coe_zpow _ _).symm.trans (by rw [ShiftLimits.Phase.circleExtend, hb]; rfl)
    simp only [hb', zpow_zero, Finset.prod_const_one, mul_one]
  have hlim := tendsto_nhds_unique (ht b) ((ht 0).congr fun j => (he j).symm)
  rw [iid_cellMoment, iid_cellMoment, left_cell_mass] at hlim
  simpa only [PNat.val_ofNat, Nat.cast_one, inv_one, one_mul,
    ShiftLimits.fourierMoment_zero] using hlim

private theorem circle_law_ext {ν η : ProbabilityMeasure Circle}
    (h : ∀ b : ℤ, moment ν b = moment η b) : ν = η := by
  have hp := (ShiftLimits.processLaw_eq_iid_iff_moments (iid ν) ν).mp rfl
  have heq : iid ν = iid η :=
    (ShiftLimits.processLaw_eq_iid_iff_moments (iid ν) η).mpr fun H a => by
      rw [hp H a]
      exact Finset.prod_congr rfl fun i _ => h (a i)
  apply ProbabilityMeasure.toMeasure_injective
  have marginal (ρ : ProbabilityMeasure Circle) :
      Measure.map (fun w : Word => w 0) (iid ρ : Measure Word) = (ρ : Measure Circle) :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => (ρ : Measure Circle)) 0).map_eq
  rw [← marginal ν, ← marginal η, heq]

private theorem iid_necessity (ν : ProbabilityMeasure Circle)
    (h : ∃ f : Phase, iid ν ∈ ShiftSpec.shiftLimitSet f.circleExtend) :
    ν = circleHaar ∨ ∃ r : ℕ+, ν = unityMarginal r := by
  classical
  obtain ⟨f, N, hN, hlim⟩ := h
  obtain ⟨φ, _, hmarked⟩ := iid_marked_subsequence f ν N hN hlim
  let A : AddSubgroup ℤ :=
    { carrier := {b | ∀ n : ℕ, f n ^ b = 1}
      zero_mem' := fun n => zpow_zero _
      add_mem' := fun {a b} ha hb n => by
        change f n ^ (a + b) = 1
        rw [zpow_add, ha n, hb n, mul_one]
      neg_mem' := fun {a} ha n => by
        change f n ^ (-a) = 1
        rw [zpow_neg, ha n, inv_one] }
  have hmom (b : ℤ) : moment ν b = if b ∈ A then 1 else 0 := by
    by_cases hb : b ∈ A
    · simpa only [ite_eq_left hb] using moment_eq_one_of_power f ν (N ∘ φ) hmarked b hb
    · rw [ite_eq_right hb]
      by_contra hm
      apply hb
      intro n
      by_cases hn : 0 < n
      · exact moment_forces_power f ν (N ∘ φ) hmarked b hm ⟨n, hn⟩
      · obtain rfl : n = 0 := by omega
        simp
  obtain ⟨a, ha⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one A
  simp only [zsmul_one, Int.cast_id] at ha
  have hA : ∀ b : ℤ, b ∈ A ↔ a ∣ b := by
    intro b
    rw [← ha, Int.mem_zmultiples_iff]
  by_cases ha₀ : a = 0
  · left
    apply circle_law_ext
    intro b
    by_cases hb : b = 0
    · simp [hb, ShiftLimits.fourierMoment_zero]
    · rw [hmom, ite_eq_right (fun hmem => hb (by simpa [ha₀] using (hA b).mp hmem))]
      exact (haarMoment hb).symm
  · let r : Positive := ⟨a.natAbs, Int.natAbs_pos.mpr ha₀⟩
    right
    refine ⟨r, circle_law_ext fun b => ?_⟩
    rw [hmom]
    change _ = ∫ z : Circle, (z : ℂ) ^ b ∂NoiseSpec.rootKernel r 1
    rw [NoiseSymmetry.rootKernel_moment]
    have hd : b ∈ A ↔ (r : ℤ) ∣ b := (hA b).trans Int.natAbs_dvd.symm
    by_cases hb : b ∈ A
    · simp [hb, hd.mp hb]
    · have hn : ¬ (r : ℤ) ∣ b := fun hr => hb (hd.mpr hr)
      simp [hb, hn]

/-- An ordinary iid phase limit has Haar marginal or uniform marginal on a
finite group of roots of unity. Each listed iid law is attained at all cutoffs. -/
theorem iidPhaseClassification : IidPhaseSpec.classification := by
  intro ν
  refine ⟨⟨iid_necessity ν, ?_⟩, realize_iid ν⟩
  intro h
  obtain ⟨f, hf⟩ := realize_iid ν h
  exact ⟨f, full_iid_in_shiftLimitSet f ν hf⟩

end
end ComplexShiftLimits
