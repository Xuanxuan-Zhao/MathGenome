import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.EqualityChain
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ArithmeticBase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcModulation
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.JointPower
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcConcavity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.IidJoining
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
import Mathlib.Topology.Instances.EReal.Lemmas

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ArithmeticBase
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcModulation
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ShiftLimits

open EqualityChainSpec

noncomputable section

open private uniformOn_fin_eq from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties

open private probabilityMap_comp probabilityMap_congr from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy

private theorem noiseEntropy_le_rate {α : ℝ} (hα : IsArcLength α)
    {f : Phase} {N : ℕ → ℕ+} (d : PowerData f N) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) {X : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (hX : IsShiftLimitAlong (fun _ => f.circleExtend) (selectedCutoffs d ∘ s) X)
    (hν : WeakConverges atTop (powerNoiseLaw d ∘ s) ν)
    (h : ∀ m, ArithmeticEntropyBound α d m) :
    arcEntropy α ν ≤ arcEntropyRate α X := by
  apply le_ciInf
  intro m
  have hw : Continuous (word (m : ℕ) : Path Circle → Fin (m : ℕ) → Circle) :=
    continuous_pi fun i => continuous_apply ((i : ℕ) : ℤ)
  have hJ := ((continuous_arc_word_entropy α hα (m : ℕ)).tendsto (wordLaw (m : ℕ) X)).comp
    (((ProbabilityMeasure.continuous_map hw).tendsto X).comp hX.2)
  have hF := ((continuous_arc_entropy α hα).tendsto ν).comp hν
  let a : ℕ → EReal := fun j =>
    ((arcWordEntropy α (empiricalWordLaw f.circleExtend (selectedCutoffs d j) (m : ℕ)) /
       (m : ℝ) - arcEntropy α (powerNoiseLaw d j) : ℝ) : EReal)
  have ht : Tendsto (a ∘ s) atTop
      (𝓝 ((arcBlockEntropy α X (m : ℕ) / (m : ℝ) - arcEntropy α ν : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr ((hJ.div_const _).sub hF)
  have ha : (0 : EReal) ≤ liminf a atTop := h m
  have hz := ha.trans (hs.liminf_le_liminf_comp (u := a))
  rw [ht.liminf_eq] at hz
  exact sub_nonneg.mp (EReal.coe_nonneg.mp hz)

private theorem chainConclusion_of_comparison {α : ℝ} (hα : IsArcLength α)
    (X : ProcessLaw Circle) (Q : ProcessLaw (Circle × Circle))
    (ν : ProbabilityMeasure Circle) (lowerBounds : Prop)
    (hQ : Stationary Q) (hY : processEntropy (secondProcessMarginal Q) = 0)
    (hRate : arcEntropyRate α X = arcEntropyRate α (firstProcessMarginal Q))
    (hF : arcEntropy α (marginal 0 (firstProcessMarginal Q)) ≤ arcEntropy α ν)
    (hEq : arcEntropy α ν = arcEntropy α (marginal 0 (firstProcessMarginal Q)) →
      marginal 0 (firstProcessMarginal Q) = ν)
    (hLower : lowerBounds → arcEntropy α ν ≤ arcEntropyRate α X) :
    ChainConclusion α X Q ν lowerBounds := by
  have hZ : Stationary (firstProcessMarginal Q) := stationary_symbolCoding hQ measurable_fst
  have hZF := (arcEntropyRate_bounds α hα _ hZ).2.1
  refine ⟨hQ, hY, hRate, hZF, hF, fun hb => ?_⟩
  have hl := hLower hb
  have hZeq := le_antisymm hZF (hF.trans (hl.trans_eq hRate))
  have hμ := hEq (le_antisymm ((hl.trans_eq hRate).trans hZF) hF)
  have hiid := (arcEntropyRate_eq_iff α hα _ hZ).mp hZeq
  change firstProcessMarginal Q = iid (marginal 0 (firstProcessMarginal Q)) at hiid
  rw [hμ] at hiid
  exact ⟨le_antisymm (hRate.le.trans (hZF.trans hF)) hl, hμ, hiid,
    iidZeroEntropyJoining Q ν _ ⟨hQ, hiid, rfl⟩ hY⟩

private theorem finiteRootAverage_comparison {α : ℝ} (hα : IsArcLength α)
    (r : ℕ+) (μ ν : ProbabilityMeasure Circle)
    (hν : (ν : Measure Circle) = ((r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (r : ℕ),
      (rotateLaw (rootOfUnity r j) μ : Measure Circle)) :
    arcEntropy α μ ≤ arcEntropy α ν ∧ (arcEntropy α ν = arcEntropy α μ → μ = ν) := by
  classical
  let P : ProbabilityMeasure (Fin (r : ℕ)) :=
    ⟨uniformOn Set.univ, isProbabilityMeasure_uniformOn (Set.toFinite _)
      ⟨⟨0, r.pos⟩, trivial⟩⟩
  let Λ := fun j => rotateLaw (rootOfUnity r j) μ
  have hΛ : AEMeasurable Λ (P : Measure (Fin (r : ℕ))) :=
    (measurable_of_countable Λ).aemeasurable
  have hmass (j : Fin (r : ℕ)) : (P : Measure (Fin (r : ℕ))) {j} = ((r : ℕ) : ℝ≥0∞)⁻¹ := by
    change uniformOn Set.univ {j} = _
    rw [uniformOn_fin_eq, Measure.smul_apply, Measure.finsetSum_apply]
    simp
  have hB : ArcSpec.barycentre P Λ hΛ = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [(arcEntropy_finiteMixture_gap α hα P Λ hΛ).1, hν]
    simp only [hmass, Finset.smul_sum, Λ]
  have hGap := arcEntropy_barycentre_gap α hα P Λ hΛ
  dsimp only at hGap
  erw [hB] at hGap
  have hInt : (∫ j, ArcSpec.arcEntropy α (Λ j) ∂(P : Measure (Fin (r : ℕ)))) = arcEntropy α μ := by
    simp [Λ, arc_entropy_rotate α hα]
  erw [hInt] at hGap
  constructor
  · exact sub_nonneg.mp (le_trans
      (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) hGap)
  · intro heq
    have hEqB : ArcSpec.arcEntropy α (ArcSpec.barycentre P Λ hΛ) = ∫ j, ArcSpec.arcEntropy α (Λ j) ∂(P : Measure (Fin (r : ℕ))) := by
      rw [hB, hInt]
      exact heq
    have hv := (arcEntropy_barycentre_eq_iff α hα P Λ hΛ).mp hEqB
    let j : Fin (r : ℕ) := ⟨0, r.pos⟩
    have hpos : (P : Measure (Fin (r : ℕ))) {j} ≠ 0 := by
      rw [hmass]
      simp
    have hj : Λ j = ν := by
      by_contra hn
      have hn' : {j} ⊆ {i | ¬ Λ i = ν} := by simpa using hn
      have hv' : Λ =ᵐ[(P : Measure (Fin (r : ℕ)))] fun _ => ν := by
        simpa only [hB] using hv
      have hnull : (P : Measure (Fin (r : ℕ))) {i | ¬ Λ i = ν} = 0 := ae_iff.mp hv'
      exact hpos (measure_mono_null hn' hnull)
    have hroot : rootOfUnity r j = 1 := by simp [rootOfUnity, LiftingSpec.rootOfUnity, j]
    have hm : μ.map (fun z => z) = ν := by
      simpa [Λ, hroot, rotateLaw, ProcessSpec.rotateLaw] using hj
    exact (Subtype.ext Measure.map_id).symm.trans hm

theorem positiveEqualityChain_conditional
    (base : ArithmeticBaseSpec.arithmeticBaseStatement)
    (modulation : ArcModulationSpec.arcEntropyRateModulationDivStatement) :
    positiveEqualityChainStatement := by
  intro α hα f N hN d s hs L hL
  dsimp only
  obtain ⟨hStat, hRows, hPower, hNoise⟩ := jointPowerLimit d s L hL
  let X := processMarginal 0 L
  let A := processMarginal 1 L
  let G := processMarginal 2 L
  let root := rootSection d.power
  let p : (Fin 3 → Circle) → Circle × Circle := fun x => (x 0, root (x 1))
  let P := L.map (symbolCoding p)
  let Q := residualRootJoining P
  let Z := firstProcessMarginal Q
  let μ := marginal 0 Z
  let ν := liftLaw d.power (marginal 0 G)
  have hr : Measurable root := measurable_rootSection _
  have hp : Measurable p := (measurable_pi_apply 0).prodMk (hr.comp (measurable_pi_apply 1))
  have hP : Stationary P := stationary_symbolCoding hStat hp
  have hQ : Stationary Q := stationary_symbolCoding hP
    ((measurable_fst.div measurable_snd).prodMk measurable_snd)
  have hA : Stationary A := stationary_symbolCoding hStat (measurable_pi_apply 1)
  have hA0 : processEntropy A = 0 := (base hN d).2 s A hs (hRows 1)
  have hY : secondProcessMarginal P = A.map (symbolCoding root) := by
    change (L.map (symbolCoding p)).map (symbolCoding Prod.snd) =
      (L.map (componentPath 1)).map (symbolCoding root)
    exact (probabilityMap_comp L (measurable_symbolCoding hp)
      (measurable_symbolCoding measurable_snd)).trans
      (probabilityMap_comp L (measurable_componentPath 1) (measurable_symbolCoding hr)).symm
  have hY0 : processEntropy (secondProcessMarginal P) = 0 := by
    rw [hY]
    exact le_antisymm
      ((processEntropyFactorLe A hA _ (measurable_symbolCoding hr)
        (Eventually.of_forall fun _ => rfl)).trans_eq hA0) bot_le
  have hPX : firstProcessMarginal P = X :=
    probabilityMap_comp L (measurable_symbolCoding hp)
      (measurable_symbolCoding measurable_fst)
  have hQY : secondProcessMarginal Q = secondProcessMarginal P :=
    probabilityMap_comp P (measurable_symbolCoding
      ((measurable_fst.div measurable_snd).prodMk measurable_snd))
      (measurable_symbolCoding measurable_snd)
  have hQZ : Z = P.map (symbolCoding fun x : Circle × Circle => x.1 / x.2) :=
    probabilityMap_comp P (measurable_symbolCoding
      ((measurable_fst.div measurable_snd).prodMk measurable_snd))
      (measurable_symbolCoding measurable_fst)
  have hRate : arcEntropyRate α X = arcEntropyRate α Z := by
    rw [hQZ, ← hPX]
    exact (modulation α hα P hP hY0).symm
  have hDivPower : ∀ᵐ x ∂(L : Measure (JointPath (fun _ : Fin 3 => Circle))), ∀ h : ℤ,
      (x h 0 / rootSection d.power (x h 1)) ^ (d.power : ℕ) = x h 2 := by
    filter_upwards [hPower] with x hx h
    rw [div_pow, rootSection_pow, hx, mul_comm (x h 1), mul_div_cancel_right]
  have hZL : Z = L.map (symbolCoding fun x : Fin 3 → Circle => x 0 / root (x 1)) := by
    rw [hQZ]
    exact probabilityMap_comp L (measurable_symbolCoding hp)
      (measurable_symbolCoding (measurable_fst.div measurable_snd))
  have hD : Measurable (symbolCoding fun x : Fin 3 → Circle => x 0 / root (x 1)) :=
    measurable_symbolCoding ((measurable_pi_apply 0).div (hr.comp (measurable_pi_apply 1)))
  have hPow : μ.map (fun w => w ^ (d.power : ℕ)) = marginal 0 G := by
    have heval : Measurable (fun x : Path Circle => x 0) := measurable_pi_apply 0
    have hpow : Measurable (fun z : Circle => z ^ (d.power : ℕ)) := measurable_id.pow_const _
    change ((Z.map (fun x => x 0)).map (fun w => w ^ (d.power : ℕ))) =
      (L.map (componentPath 2)).map (fun x => x 0)
    rw [probabilityMap_comp Z heval hpow, hZL, probabilityMap_comp L hD (hpow.comp heval),
      probabilityMap_comp L (measurable_componentPath 2) heval]
    exact probabilityMap_congr L (hDivPower.mono fun x hx => hx 0)
  have hAvg : (ν : Measure Circle) = ((d.power : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ j : Fin (d.power : ℕ), (rotateLaw (rootOfUnity d.power j) μ : Measure Circle) := by
    unfold ν
    rw [← hPow]
    exact liftLaw_map_power _ _
  obtain ⟨hle, heq⟩ := finiteRootAverage_comparison hα d.power μ ν hAvg
  exact ⟨hDivPower, hAvg,
    chainConclusion_of_comparison hα X Q ν _ hQ (by rw [hQY]; exact hY0) hRate hle heq
      (noiseEntropy_le_rate hα (.positive d) hs.tendsto_atTop (hRows 0) hNoise)⟩

theorem noPowerEqualityChain_conditional : noPowerEqualityChainStatement := by
  intro α hα f N hnone s hs X hX
  dsimp only
  let p : Circle → Circle × Circle := fun x => (x, 1)
  let Q := X.map (symbolCoding p)
  let μ := marginal 0 X
  have hp : Measurable p := measurable_id.prodMk measurable_const
  have hStat : Stationary X := stationary_of_isShiftLimitAlong _ _ X hX
  have hQ : Stationary Q := stationary_symbolCoding hStat hp
  have hZX : firstProcessMarginal Q = X := by
    change (X.map (symbolCoding p)).map (symbolCoding Prod.fst) = X
    rw [probabilityMap_comp X (measurable_symbolCoding hp)
      (measurable_symbolCoding measurable_fst)]
    exact Subtype.ext Measure.map_id
  have hY : secondProcessMarginal Q = X.map (symbolCoding (fun _ : Circle => (1 : Circle))) :=
    probabilityMap_comp X (measurable_symbolCoding hp) (measurable_symbolCoding measurable_snd)
  have hY0 : processEntropy (secondProcessMarginal Q) = 0 := by
    have hYs : Stationary (secondProcessMarginal Q) := stationary_symbolCoding hQ measurable_snd
    apply processEntropyPeriodic _ hYs 1
    rw [hY]
    let g := symbolCoding (fun _ : Circle => (1 : Circle))
    have hg : Measurable g := measurable_symbolCoding measurable_const
    have hMeas : MeasurableSet {x : Path Circle | ∀ i : ℤ, x (i + 1) = x i} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter (f := fun i : ℤ => {x : Path Circle | x (i + 1) = x i})
        (fun i => measurableSet_eq_fun (measurable_pi_apply (i + 1)) (measurable_pi_apply i))
    exact (ae_map_iff (f := g) (p := fun x => ∀ i : ℤ, x (i + 1) = x i)
      hg.aemeasurable hMeas).mpr (Eventually.of_forall fun _ _ => rfl)
  have hm := (measurable_rotateLaw μ).aemeasurable (μ := (circleHaar : Measure Circle))
  refine ⟨⟨hm, barycentre_haar_rotations μ hm⟩, hZX, ?_⟩
  apply chainConclusion_of_comparison hα X Q circleHaar _ hQ hY0
  · rw [hZX]
  · rw [hZX]
    exact sub_nonneg.mp (le_trans (by positivity) (arcEntropy_haar_rotation_gap α hα μ))
  · rw [hZX]
    exact (arcEntropy_haar_rotation_eq_iff α hα μ).mp
  · exact noiseEntropy_le_rate hα (.noPower hnone) hs.tendsto_atTop hX tendsto_const_nhds

end

end ShiftLimits

theorem _root_.«ShiftLimits».«noPowerEqualityChain» : _root_.«ShiftLimits».«EqualityChainSpec».«noPowerEqualityChainStatement» :=
  @_root_.«ShiftLimits».«noPowerEqualityChain_conditional»
theorem _root_.«ShiftLimits».«positiveEqualityChain» : _root_.«ShiftLimits».«EqualityChainSpec».«positiveEqualityChainStatement» :=
  @_root_.«ShiftLimits».«positiveEqualityChain_conditional» (@_root_.«ShiftLimits».«arithmeticBase») (@_root_.«ShiftLimits».«arcEntropyRateModulationDiv»)
