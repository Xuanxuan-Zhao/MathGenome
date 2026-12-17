import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FilteredSignLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AmplitudeProduct
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Residues
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AbsoluteTruncation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailLimits
import Mathlib.Probability.Independence.InfinitePi
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators Classical

namespace ArithmeticShiftLaws

open ResidueSpecs FilteredSignLawSpec

noncomputable section

abbrev signRow := FilteredSignLawSpec.signRow
abbrev liftedSignLaw := liftLaw
abbrev liftedSignTarget := liftTarget
abbrev filteredSignLaw := filteredLaw
abbrev filteredSignTarget := filteredTarget

private theorem measurable_sign : Measurable sign :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private theorem continuousAt_sign {x : ℝ} (hx : x ≠ 0) : ContinuousAt sign x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have he : sign =ᶠ[𝓝 x] fun _ => (-1 : ℂ) :=
      (gt_mem_nhds h).mono fun y hy => ite_eq_left hy
    exact continuousAt_const.congr he.symm
  · have he : sign =ᶠ[𝓝 x] fun _ => (1 : ℂ) :=
      (lt_mem_nhds h).mono fun y hy => ite_eq_right (not_lt_of_ge (le_of_lt hy))
    exact continuousAt_const.congr he.symm

private theorem gaussian_zero : gaussianReal 0 1 {0} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)

theorem fairSign : fairSignStatement := by
  let γ := gaussianReal 0 1
  have hneg : γ.map (fun x => -x) = γ := by simp [γ, gaussianReal_map_neg]
  have hsym : γ (Iio 0) = γ (Ioi 0) := by
    have hh := congrArg (fun μ : Measure ℝ => μ (Iio 0)) hneg
    rw [Measure.map_apply (show Measurable (fun x : ℝ => -x) by fun_prop) measurableSet_Iio] at hh
    simpa [preimage, neg_lt_zero, Ioi] using hh.symm
  have hunion : Iio (0 : ℝ) ∪ Ici 0 = univ := by ext x; simp
  have hpos : γ (Ici 0) = γ (Ioi 0) := by
    have hs : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by ext x; simp [le_iff_eq_or_lt, eq_comm]
    apply le_antisymm
    · rw [hs]
      exact (measure_union_le _ _).trans (by simp [γ, gaussian_zero])
    · exact measure_mono Ioi_subset_Ici_self
  have hsum := measure_union (μ := γ)
    (disjoint_left.mpr fun x (hx : x < 0) (hy : 0 ≤ x) => (not_lt_of_ge hy) hx)
    (measurableSet_Ici (a := (0 : ℝ)))
  change γ (Iio 0 ∪ Ici 0) = γ (Iio 0) + γ (Ici 0) at hsum
  rw [hunion, measure_univ, hpos, ← hsym, ← two_mul] at hsum
  have hhalf : γ (Iio 0) = 1 / 2 := by
    have hh := congrArg (fun x : ℝ≥0∞ => x / 2) hsum
    rw [mul_comm (2 : ℝ≥0∞), ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at hh
    exact hh.symm
  constructor
  · rw [signMeasure, Measure.map_apply measurable_sign (measurableSet_singleton _)]
    convert hhalf using 2
    ext x
    by_cases hx : x < 0 <;> norm_num [sign, hx]
  · rw [signMeasure, Measure.map_apply measurable_sign (measurableSet_singleton _)]
    rw [show sign ⁻¹' ({1} : Set ℂ) = Ici 0 by
      ext x
      by_cases hx : x < 0 <;> norm_num [sign, hx, not_lt.mp, not_le.mpr]]
    rw [hpos, ← hsym, hhalf]

private theorem probabilityMap_comp {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : ProbabilityMeasure A)
    {f : A → B} {g : B → C} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

private theorem weak_map_of_ae_continuous {A B : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] [HasOuterApproxClosed A] [TopologicalSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B]
    {μ : ℕ → ProbabilityMeasure A} {ν : ProbabilityMeasure A}
    (h : Tendsto μ atTop (𝓝 ν)) {f : A → B} (hf : Measurable f)
    (hc : ∀ᵐ x ∂ν.toMeasure, ContinuousAt f x) :
    Tendsto (fun j => (μ j).map f) atTop (𝓝 (ν.map f)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  simp only [ProbabilityMeasure.map_apply' _ hf.aemeasurable hF.measurableSet]
  refine (limsup_le_limsup (Eventually.of_forall fun j => measure_mono
    (subset_closure : f ⁻¹' F ⊆ closure (f ⁻¹' F)))).trans
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure).trans ?_)
  apply measure_mono_ae
  filter_upwards [hc] with x hx hxc
  by_contra hn
  have hnh : (f ⁻¹' F)ᶜ ∈ 𝓝 x := hx (hF.isOpen_compl.mem_nhds hn)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hxc _ hnh
  exact hy hy'

private abbrev LiftIndex := ℤ × ℕ+
private abbrev Gate (i : LiftIndex) (z : profiniteIntValue) : Prop :=
  residueValue i.2.val (translateValue i.1 z) = 0

private theorem gate_clopen (i : LiftIndex) : IsClopen {z | Gate i z} :=
  (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber i.2.val 0).preimage
    (continuous_id.add continuous_const)

private theorem gate_diagonal (i : LiftIndex) (n : ℕ) :
    Gate i (diagonalValue n) ↔ (i.2.val : ℤ) ∣ (n : ℤ) + i.1 := by
  rw [show Gate i (diagonalValue n) ↔
    residueValue i.2.val (translateValue i.1 (diagonalValue n)) = 0 from Iff.rfl,
    (show residueTranslateStatement from ArithmeticShiftLaws.residueTranslate), (show residueDiagonalStatement from ArithmeticShiftLaws.residueDiagonal), ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]

private abbrev NormalSource := (profiniteIntValue × ℝ) × (ℚ → ℝ)
private def normalSource : ProbabilityMeasure NormalSource :=
  ⟨residuePositionLawValue.toMeasure.prod (Measure.infinitePi fun _ : ℚ => gaussianReal 0 1),
    inferInstance⟩

private def maskedNormal (x : NormalSource) : Marked (LiftIndex → ℝ) :=
  (x.1.1, x.1.2, fun i => if Gate i x.1.1 then x.2 (i.1 : ℚ) else 0)

private def readSigns (x : Marked (LiftIndex → ℝ)) : Marked (LiftIndex → ℂ) :=
  (x.1, x.2.1, fun i => if Gate i x.1 then sign (x.2.2 i) else 0)

private def signsOfNormal (x : NormalSource) : (profiniteIntValue × ℝ) × (ℤ → ℂ) :=
  (x.1, fun h => sign (x.2 (h : ℚ)))

private theorem measurable_maskedNormal : Measurable maskedNormal :=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_pi_iff.mpr fun i =>
    Measurable.ite ((gate_clopen i).isClosed.measurableSet.preimage measurable_fst.fst)
      ((measurable_pi_apply _).comp measurable_snd) measurable_const))

private theorem measurable_readSigns : Measurable readSigns :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_pi_iff.mpr fun i =>
    Measurable.ite ((gate_clopen i).isClosed.measurableSet.preimage measurable_fst)
      (measurable_sign.comp ((measurable_pi_apply i).comp measurable_snd.snd)) measurable_const))

private theorem measurable_signsOfNormal : Measurable signsOfNormal :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun _ =>
    measurable_sign.comp ((measurable_pi_apply _).comp measurable_snd))

private theorem map_signsOfNormal : normalSource.map signsOfNormal = signSource := by
  apply ProbabilityMeasure.toMeasure_injective
  let g : (ℚ → ℝ) → (ℤ → ℝ) := fun x h => x (h : ℚ)
  let f : (ℤ → ℝ) → (ℤ → ℂ) := fun x h => sign (x h)
  have hg : Measurable g := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hf : Measurable f := measurable_pi_iff.mpr fun h => measurable_sign.comp (measurable_pi_apply h)
  change (residuePositionLawValue.toMeasure.prod _).map (Prod.map id (f ∘ g)) =
    residuePositionLawValue.toMeasure.prod _
  rw [← Measure.map_prod_map _ _ measurable_id (hf.comp hg), Measure.map_id,
    ← Measure.map_map hf hg]
  dsimp only [g]
  rw [Measure.map_infinitePi_infinitePi_of_inj (show Function.Injective (fun h : ℤ => (h : ℚ))
    from Int.cast_injective),
    Measure.infinitePi_map_pi _ (fun _ => measurable_sign)]
  rfl

private theorem maskedNormal_continuity :
    ∀ᵐ y ∂(normalSource.map maskedNormal).toMeasure, ContinuousAt readSigns y := by
  let good (y : Marked (LiftIndex → ℝ)) := ∀ i, Gate i y.1 → y.2.2 i ≠ 0
  have hm : MeasurableSet {y | good y} := by
    rw [show {y | good y} = ⋂ i : LiftIndex, {y : Marked (LiftIndex → ℝ) |
      Gate i y.1 → y.2.2 i ≠ 0} by ext y; simp [good]]
    apply MeasurableSet.iInter
    intro i
    have hmeas := (((gate_clopen i).isClosed.measurableSet.preimage measurable_fst).inter
      ((show Measurable (fun y : Marked (LiftIndex → ℝ) => y.2.2 i) from
        (measurable_pi_apply i).comp measurable_snd.snd) (measurableSet_singleton (0 : ℝ)))).compl
    convert hmeas using 1
    ext y
    simp [not_and]
  have hg : ∀ᵐ y ∂(normalSource.map maskedNormal).toMeasure, good y := by
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff measurable_maskedNormal.aemeasurable hm]
    have hcoord (s : ℚ) : ∀ᵐ x ∂normalSource.toMeasure, x.2 s ≠ 0 := by
      have hp := (measurePreserving_eval_infinitePi (fun _ : ℚ => gaussianReal 0 1) s).comp
        (measurePreserving_snd (μ := residuePositionLawValue.toMeasure)
          (ν := Measure.infinitePi fun _ : ℚ => gaussianReal 0 1))
      have hzero : ∀ᵐ t : ℝ ∂gaussianReal 0 1, t ≠ 0 := by
        rw [ae_iff]
        simpa [← Set.singleton_def] using gaussian_zero
      exact hp.quasiMeasurePreserving.tendsto_ae hzero
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    intro i hi
    change (if Gate i x.1.1 then x.2 (i.1 : ℚ) else 0) ≠ 0
    have hgate : Gate i x.1.1 := hi
    rw [ite_eq_left hgate]
    exact hx (i.1 : ℚ)
  filter_upwards [hg] with x hx
  refine continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk (continuousAt_pi.mpr fun i => ?_))
  by_cases hi : Gate i x.1
  · have he : ∀ᶠ y in 𝓝 x, Gate i y.1 :=
      ((gate_clopen i).isOpen.preimage continuous_fst).mem_nhds hi
    have hn := hx i hi
    have hval : ContinuousAt (fun y : Marked (LiftIndex → ℝ) => y.2.2 i) x :=
      ((continuous_apply i).comp continuous_snd.snd).continuousAt
    exact (ContinuousAt.comp_of_eq (continuousAt_sign hn) hval rfl).congr (he.mono fun y hy => (ite_eq_left hy).symm)
  · have he : ∀ᶠ y in 𝓝 x, ¬ Gate i y.1 :=
      ((gate_clopen i).isClosed.preimage continuous_fst).isOpen_compl.mem_nhds hi
    exact continuousAt_const.congr (he.mono fun y hy => (ite_eq_right hy).symm)

private theorem map_maskedNormal :
    GaussianLawSpec.affineCountTarget (ι := LiftIndex) (fun _ => 1) Prod.snd Prod.fst =
      normalSource.map maskedNormal := by
  change normalSource.map _ = normalSource.map maskedNormal
  congr 1
  funext x
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  have he := (show residueTranslateStatement from ArithmeticShiftLaws.residueTranslate)
    i.2.val i.1 x.1.1
  simp only [GaussianLawSpec.residueGate, maskedNormal, Gate, PNat.val_ofNat,
    Nat.cast_one, one_mul, div_one, he]

private def liftedValues (N : ℕ+) (n : ℕ) : Marked (LiftIndex → ℂ) :=
  (diagonalValue n, (n : ℝ) / (N.val : ℝ), fun i =>
    if (i.2.val : ℤ) ∣ (n : ℤ) + i.1 then
      CoreSpec.signedExtension 1 (fun m => signRow N.val (m / i.2.val)) ((n : ℤ) + i.1)
    else 0)

private def targetLifts (x : (profiniteIntValue × ℝ) × (ℤ → ℂ)) :
    Marked (LiftIndex → ℂ) :=
  (x.1.1, x.1.2, fun i => if Gate i x.1.1 then x.2 i.1 else 0)

private theorem measurable_targetLifts : Measurable targetLifts :=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_pi_iff.mpr fun i =>
    Measurable.ite ((gate_clopen i).isClosed.measurableSet.preimage measurable_fst.fst)
      ((measurable_pi_apply _).comp measurable_snd) measurable_const))

private theorem empirical_map_signs (N : ℕ+) :
    (GaussianLawSpec.affineCountLaw (ι := LiftIndex) (fun _ => 1) (fun _ => 1)
      Prod.snd Prod.fst N).map readSigns = liftLaw N := by
  unfold GaussianLawSpec.affineCountLaw
  rw [probabilityMap_comp _ (measurable_of_countable _) measurable_readSigns]
  change _ = (CoreSpec.uniformPrefix _ N.pos).map (liftedValues N)
  congr 1
  funext n
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  dsimp [Function.comp_def, readSigns, liftedValues]
  simp only [one_mul]
  by_cases hd : (i.2.val : ℤ) ∣ (n : ℤ) + i.1
  · rw [ite_eq_left ((gate_diagonal i n).mpr hd), ite_eq_left hd]
    unfold ScaleReadingsSpec.signedScaleReading CoreSpec.signedExtension
    split_ifs with hp
    · have hh : i.2.val ∣ ((n : ℤ) + i.1).toNat := by
        rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hp.le]
        exact hd
      simp [ScaleReadingsSpec.scaleReading, ShiftLawSpec.divisibilityLift, hh, signRow,
        FilteredSignLawSpec.signRow]
    · simp [sign]
  · rw [ite_eq_right (fun hg => hd ((gate_diagonal i n).mp hg)), ite_eq_right hd]

theorem liftedSignConvergence : liftedSignConvergenceStatement := by
  have hg := affineCountConvergence (ι := LiftIndex) (fun _ => 1) (fun _ => 1)
    Prod.snd Prod.fst
  rw [map_maskedNormal] at hg
  have hs := weak_map_of_ae_continuous hg measurable_readSigns maskedNormal_continuity
  change Tendsto (fun j => (GaussianLawSpec.affineCountLaw _ _ _ _ (cutoff j)).map readSigns) _ _ at hs
  simp only [empirical_map_signs] at hs
  rw [probabilityMap_comp _ measurable_maskedNormal measurable_readSigns] at hs
  have he : readSigns ∘ maskedNormal = targetLifts ∘ signsOfNormal := by
    funext x
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    dsimp [readSigns, maskedNormal, targetLifts, signsOfNormal, Function.comp_def]
    split_ifs <;> rfl
  rw [he, ← probabilityMap_comp _ measurable_signsOfNormal measurable_targetLifts,
    map_signsOfNormal] at hs
  exact hs

open private tendsto_of_truncations finiteErrors from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailLimits

private abbrev Marks := profiniteIntValue × ℝ

private def partialValue (J : ℕ → ℂ) (D : ℕ) (h : ℤ) (x : Marked (LiftIndex → ℂ)) : ℂ :=
  TailLimits.liftSum J D (fun d => x.2.2 (h,d))

private theorem continuous_partialValue (J : ℕ → ℂ) (D : ℕ) (h : ℤ) :
    Continuous (partialValue J D h) :=
  (TailLimits.continuous_liftSum J D).comp
    (continuous_pi fun d => (continuous_apply (h,d)).comp continuous_snd.snd)

private theorem partialValue_pos (J : ℕ → ℂ) (D : ℕ) (N : ℕ+) (h : ℤ) (n : ℕ)
    (hp : 0 < (n : ℤ) + h) :
    partialValue J D h (liftedValues N n) =
      TailCriteriaSpec.truncatedConvolution J (signRow N.val) D ((n : ℤ) + h).toNat := by
  have hn : 0 < ((n : ℤ) + h).toNat := by omega
  have he (d : ℕ+) : (liftedValues N n).2.2 (h,d) =
      ShiftLawSpec.divisibilityLift (1 * d) (signRow N.val) ((n : ℤ) + h).toNat := by
    have hd : (d.val : ℤ) ∣ (n : ℤ) + h ↔ d.val ∣ ((n : ℤ) + h).toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg hp.le]
      exact Int.natCast_dvd_natCast
    simp [liftedValues, ShiftLawSpec.divisibilityLift, CoreSpec.signedExtension, hp, hd]
  unfold partialValue
  simp only [he]
  simpa [ShiftLawSpec.divisibilityLift] using
    TailLimits.liftSum_divisibility J (signRow N.val) 1 D _ hn

private def filteredValue (J : ℕ → ℂ) (N : ℕ+) (h : ℤ) (n : ℕ) : ℂ :=
  CoreSpec.signedExtension 0 (CoreSpec.dirichletConvolution J (signRow N.val)) ((n : ℤ) + h)

private theorem signRow_bound (N n : ℕ) : ‖signRow N n‖ ≤ 1 := by
  unfold signRow FilteredSignLawSpec.signRow sign
  split <;> simp

private theorem prefix_card (N : ℕ+) (S : Set ℕ) :
    (CoreSpec.uniformPrefix N.val N.pos : Measure ℕ).real S =
      ((Finset.Icc 1 N.val).filter (· ∈ S)).card / (N.val : ℝ) := by
  classical
  let I := Finset.Icc 1 N.val
  have h : (↑(I.filter (· ∈ S)) : Set ℕ) = (I : Set ℕ) ∩ S := by ext n; simp
  change (uniformOn (Set.Icc 1 N.val)).real S = _
  rw [measureReal_def, ← Finset.coe_Icc, uniformOn, cond_apply I.measurableSet,
    ← h, Measure.count_apply_finset, Measure.count_apply_finset]
  simp [I, Nat.card_Icc, ENNReal.toReal_mul, div_eq_inv_mul]

private def sample (j : ℕ) : ProbabilityMeasure ℕ :=
  CoreSpec.uniformPrefix (cutoff j).val (cutoff j).pos

private theorem shifted_event_bound (N : ℕ+) (h : ℤ) (S : Set ℕ) :
    (CoreSpec.uniformPrefix N.val N.pos : Measure ℕ).real
      {n | (n : ℤ) + h ≤ 0 ∨ ((n : ℤ) + h).toNat ∈ S} ≤
    (h.natAbs : ℝ) / N.val + ((N.val + h.natAbs : ℕ) : ℝ) / N.val *
      (CoreSpec.uniformPrefix (N.val + h.natAbs) (by positivity) : Measure ℕ).real S := by
  classical
  let L := N.val + h.natAbs
  let I := Finset.Icc 1 N.val
  let A := I.filter (fun n : ℕ => (n : ℤ) + h ≤ 0)
  let B := I.filter (fun n : ℕ => 0 < (n : ℤ) + h ∧ ((n : ℤ) + h).toNat ∈ S)
  let C := (Finset.Icc 1 L).filter (· ∈ S)
  have hA : A.card ≤ h.natAbs := by
    calc
      _ ≤ (Finset.Icc 1 h.natAbs).card := Finset.card_le_card (by
        intro n hn
        obtain ⟨hn, hn'⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
        change (n : ℤ) + h ≤ 0 at hn'
        exact Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
      _ = _ := by simp
  have hB : B.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => ((n : ℤ) + h).toNat)
    · intro n hn
      obtain ⟨hn, hp, hs⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hnN⟩ := Finset.mem_Icc.mp hn
      change 0 < (n : ℤ) + h at hp
      have hmem : 1 ≤ ((n : ℤ) + h).toNat ∧ ((n : ℤ) + h).toNat ≤ L :=
        ⟨by omega, by dsimp [L]; omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hmem, hs⟩
    · intro n hn m hm he
      have hp := (Finset.mem_filter.mp hn).2.1
      have hq := (Finset.mem_filter.mp hm).2.1
      change ((n : ℤ) + h).toNat = ((m : ℤ) + h).toNat at he
      omega
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hcard : (CoreSpec.uniformPrefix L hLpos : Measure ℕ).real S =
      (C.card : ℝ) / L := prefix_card ⟨L, hLpos⟩ S
  change (CoreSpec.uniformPrefix N.val N.pos : Measure ℕ).real _ ≤
    _ + (L : ℝ) / N.val * (CoreSpec.uniformPrefix L hLpos : Measure ℕ).real S
  rw [prefix_card N, hcard]
  let E : Set ℕ := {n | (n : ℤ) + h ≤ 0 ∨ ((n : ℤ) + h).toNat ∈ S}
  have he (decE : DecidablePred (· ∈ E)) :
      @Finset.filter ℕ (· ∈ E) decE I = A ∪ B := by
    ext n
    by_cases hp : 0 < (n : ℤ) + h <;> simp [E, A, B, hp, not_le.mpr, le_of_not_gt]
  rw [show Finset.Icc 1 N.val = I from rfl, he]
  have hL : (L : ℝ) ≠ 0 := by dsimp [L]; positivity
  have hN : (N.val : ℝ) ≠ 0 := by positivity
  have hc : (A ∪ B).card ≤ h.natAbs + C.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hA hB)
  rw [show (L : ℝ) / N.val * ((C.card : ℝ) / L) = C.card / N.val by field_simp]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private theorem vanishing_site_error (J : ℕ → ℂ) (hJ : CoreSpec.IsMultiplicative J)
    (hc : TailCriteriaSpec.PrimeTailCriterion J) (h : ℤ) :
    TailLimits.VanishingErrors sample (fun j => filteredValue J (cutoff j) h)
      (fun D j n => partialValue J D h (liftedValues (cutoff j) n)) := by
  intro ε hε η hη
  by_cases htop : η = ⊤
  · simp [htop]
  let δ := η.toReal
  have hδ : 0 < δ := ENNReal.toReal_pos hη.ne' htop
  obtain ⟨D₀, hD₀⟩ := absolute_divisor_tail_uniform J hJ hc ε hε (δ / 4) (by positivity)
  filter_upwards [eventually_ge_atTop D₀] with D hD
  have hratio : ∀ᶠ j : ℕ in atTop, (h.natAbs : ℝ) / (cutoff j).val < δ / 2 :=
    ((tendsto_const_div_atTop_nhds_zero_nat (h.natAbs : ℝ)).comp
      (tendsto_atTop_mono (fun j : ℕ => Nat.le_succ j) tendsto_id)).eventually
        (gt_mem_nhds (by positivity))
  filter_upwards [hratio, eventually_ge_atTop h.natAbs] with j hj hj'
  let N := cutoff j
  let S := {n | ε < TailCriteriaSpec.absoluteDivisorTail J D n}
  let E : Set ℕ := {n | (n : ℤ) + h ≤ 0 ∨ ((n : ℤ) + h).toNat ∈ S}
  have hsubset : {n | ε < dist (filteredValue J N h n)
      (partialValue J D h (liftedValues N n))} ⊆ E := by
    intro n hn
    by_cases hp : 0 < (n : ℤ) + h
    · right
      change ε < dist (filteredValue J N h n) _ at hn
      rw [partialValue_pos J D N h n hp, filteredValue, CoreSpec.signedExtension,
        ite_eq_left hp, dist_eq_norm] at hn
      exact hn.trans_le (norm_truncationError_le_absoluteDivisorTail J (signRow N.val)
        D _ fun m _ => signRow_bound _ m)
    · exact Or.inl (le_of_not_gt hp)
  apply (measure_mono hsubset).trans
  have htail : (CoreSpec.uniformPrefix (N.val + h.natAbs) (by positivity) : Measure ℕ).real S <
      δ / 4 := by
    simpa only [TailCriteriaSpec.prefixEventProbability, dite_eq_left
      (show 0 < N.val + h.natAbs by positivity)] using
      hD₀ D hD (N.val + h.natAbs) (by positivity)
  have hfactor : ((N.val + h.natAbs : ℕ) : ℝ) / N.val ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hle : h.natAbs ≤ N.val := hj'.trans (Nat.le_succ j)
    push_cast
    linarith [show (h.natAbs : ℝ) ≤ N.val by exact_mod_cast hle]
  have hreal : (sample j : Measure ℕ).real E ≤ δ := by
    have hb := shifted_event_bound N h S
    change (CoreSpec.uniformPrefix N.val N.pos : Measure ℕ).real E ≤ δ
    refine hb.trans ?_
    have hmul := mul_le_mul hfactor htail.le measureReal_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    change (h.natAbs : ℝ) / N.val < δ / 2 at hj
    linarith
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp hreal

private abbrev SignSource := Marks × (ℤ → ℂ)

private theorem partialValue_tendsto (J : ℕ → ℂ) (z : profiniteIntValue) (e : ℂ) (h : ℤ)
    (hs : Summable (fun d : ℕ+ => ‖AmplitudeProductSpec.divisorTerm J (translateValue h z) d‖)) :
    Tendsto (fun D => partialValue J D h (targetLifts ((z, 0), fun _ => e))) atTop
      (𝓝 (AmplitudeProductSpec.amplitude J (translateValue h z) * e)) := by
  let f := AmplitudeProductSpec.divisorTerm J (translateValue h z)
  have hsum : HasSum f (AmplitudeProductSpec.amplitude J (translateValue h z)) :=
    (hs.of_norm_bounded (fun _ => le_rfl)).hasSum
  let s (D : ℕ) := (Finset.range (D + 1)).preimage PNat.val PNat.coe_injective.injOn
  have ht : Tendsto s atTop atTop :=
    (tendsto_finset_preimage_atTop_atTop PNat.coe_injective).comp
      (tendsto_finset_range.comp
        (tendsto_atTop_mono (fun d : ℕ => Nat.le_succ d) tendsto_id))
  have he (D : ℕ) : partialValue J D h (targetLifts ((z, 0), fun _ => e)) =
      (∑ d ∈ s D, f d) * e := by
    rw [Finset.sum_mul]
    let w (d : ℕ) := if hd : 0 < d then f ⟨d, hd⟩ * e else 0
    rw [show (∑ d ∈ s D, f d * e) = ∑ d ∈ s D, w d.val by
      apply Finset.sum_congr rfl
      intro d _
      obtain ⟨d, hd⟩ := d
      simp [w, hd]]
    rw [Finset.sum_preimage PNat.val _ PNat.coe_injective.injOn w]
    · unfold partialValue TailLimits.liftSum
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : 0 < d
      · simp only [w, dite_eq_left hd, f, AmplitudeProductSpec.divisorTerm, targetLifts, Gate]
        split <;> simp
      · simp [hd, w]
    · intro d _ hd
      have hz : ¬ 0 < d := fun hp => hd ⟨⟨d, hp⟩, rfl⟩
      simp [w, hz]
  simp only [he]
  exact (hsum.comp ht).mul tendsto_const_nhds

private def limitValue (J : ℕ → ℂ) (h : ℤ) (x : SignSource) : ℂ :=
  AmplitudeProductSpec.amplitude J (translateValue h x.1.1) * x.2 h

private theorem measurable_limitValue (J : ℕ → ℂ) (h : ℤ) : Measurable (limitValue J h) :=
  ((AmplitudeProduct.measurableAmplitude J).comp ((measurable_id.add measurable_const).comp measurable_fst.fst)).mul
    ((measurable_pi_apply h).comp measurable_snd)

private theorem partialValue_ae (J : ℕ → ℂ) (hJ : CoreSpec.IsMultiplicative J)
    (hc : TailCriteriaSpec.PrimeTailCriterion J) (h : ℤ) :
    ∀ᵐ x ∂signSource.toMeasure, Tendsto (fun D => partialValue J D h (targetLifts x))
      atTop (𝓝 (limitValue J h x)) := by
  let : IsProbabilityMeasure positionMeasureValue := positionMeasureProbability
  have hp : MeasurePreserving (fun x : SignSource => translateValue h x.1.1)
      signSource.toMeasure haarValue := by
    exact (ResidueLimits.translationInvariant (diagonalValue h)).comp
      ((measurePreserving_fst (μ := haarValue) (ν := positionMeasureValue)).comp
        (measurePreserving_fst (μ := residuePositionLawValue.toMeasure)
          (ν := Measure.infinitePi (fun _ : ℤ => signMeasure))))
  have ha := hp.quasiMeasurePreserving.tendsto_ae (AmplitudeProduct.amplitudeProduct J hJ hc)
  filter_upwards [ha] with x hx
  exact partialValue_tendsto J x.1.1 (x.2 h) h hx.1

private def unpack {E : Type*} (x : Marks × E) : Marked E := (x.1.1, x.1.2, x.2)

theorem filteredSignConvergence : filteredSignConvergenceStatement := by
  intro J hJ hc
  let Y (j : ℕ) (n : ℕ) : Marks × (ℤ → ℂ) :=
    ((diagonalValue n, (n : ℝ) / (cutoff j).val), fun h => filteredValue J (cutoff j) h n)
  let L (x : SignSource) : Marks × (ℤ → ℂ) := (x.1, fun h => limitValue J h x)
  have hL : Measurable L := measurable_fst.prodMk (measurable_pi_iff.mpr
    fun h => measurable_limitValue J h)
  have hu : Continuous (unpack (E := ℤ → ℂ)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  suffices hw : Tendsto (fun j => (sample j).map (Y j)) atTop (𝓝 (signSource.map L)) by
    have ht := (ProbabilityMeasure.continuous_map hu).continuousAt.tendsto.comp hw
    simp only [Function.comp_def, probabilityMap_comp _ (measurable_of_countable (Y _))
      hu.measurable, probabilityMap_comp _ hL hu.measurable] at ht
    convert ht using 2 <;> rfl
  apply TailLimits.tendsto_of_finiteProjections
  intro K
  dsimp only
  let R (j : ℕ) (n : ℕ) : Marks × (K → ℂ) := ((Y j n).1, fun i => (Y j n).2 i)
  let Q (x : SignSource) : Marks × (K → ℂ) := (x.1, fun i => limitValue J i x)
  let F (D : ℕ) (x : Marked (LiftIndex → ℂ)) : Marks × (K → ℂ) :=
    ((x.1, x.2.1), fun i => partialValue J D i x)
  have hF D : Continuous (F D) := (continuous_fst.prodMk continuous_snd.fst).prodMk
    (continuous_pi fun i => continuous_partialValue J D i)
  have hQ : Measurable Q := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun i => measurable_limitValue J i)
  have hp : Measurable (fun x : Marks × (ℤ → ℂ) => (x.1, fun i : K => x.2 i)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply i.val).comp measurable_snd)
  simp only [probabilityMap_comp _ (measurable_of_countable (Y _)) hp,
    probabilityMap_comp _ hL hp]
  change Tendsto (fun j => (sample j).map (R j)) atTop (𝓝 (signSource.map Q))
  let : PseudoMetricSpace Marks := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Marks
  have he := finiteErrors sample (fun j n (i : K) => filteredValue J (cutoff j) i n)
    (fun D j n (i : K) => partialValue J D i (liftedValues (cutoff j) n))
    (fun i => vanishing_site_error J hJ hc i)
  have herr : TailLimits.VanishingErrors sample R (fun D j => F D ∘ liftedValues (cutoff j)) := by
    simpa only [TailLimits.VanishingErrors, TailLimitsSpec.VanishingErrors, R, Y, F,
      Function.comp_apply, liftedValues, dist_prod_same_left] using he
  have happrox : TendstoInMeasure signSource.toMeasure (fun D => F D ∘ targetLifts) atTop Q := by
    apply tendstoInMeasure_of_tendsto_ae (fun D =>
      ((hF D).measurable.comp measurable_targetLifts).aestronglyMeasurable)
    filter_upwards [ae_all_iff.mpr (fun i : K => partialValue_ae J hJ hc i)] with x hx
    exact tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr hx)
  apply tendsto_of_truncations sample signSource R (fun D j => F D ∘ liftedValues (cutoff j))
    Q (fun D => F D ∘ targetLifts) (fun _ => measurable_of_countable _)
    (fun _ _ => measurable_of_countable _) hQ
    (fun D => (hF D).measurable.comp measurable_targetLifts) _ herr happrox
  intro D
  have ht := (ProbabilityMeasure.continuous_map (hF D)).continuousAt.tendsto.comp
    (show Tendsto (fun j => liftLaw (cutoff j)) atTop (𝓝 liftTarget) from liftedSignConvergence)
  change Tendsto (fun j => ((sample j).map (liftedValues (cutoff j))).map (F D)) atTop
    (𝓝 ((signSource.map targetLifts).map (F D))) at ht
  simpa only [probabilityMap_comp _ (measurable_of_countable (liftedValues _)) (hF D).measurable,
    probabilityMap_comp _ measurable_targetLifts (hF D).measurable] using ht

end
end ArithmeticShiftLaws
