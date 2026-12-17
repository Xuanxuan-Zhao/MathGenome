import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactPowers
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseUnique
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.Lifting

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseUnique
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace ComplexShiftLimits.ExactPowers

open ShiftSpec ResidueSpec ApproximationSpec PhaseModelSpec PolynomialSpec TwistLimitsSpec CentredLocalSpec
open private probability_map_comp prefix_initial_tendsto weak_map_with_boundary
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private map_prod_dirac map_sample_with_constant
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

noncomputable section

theorem subgroup_conditional : ExactPowersSpec.subgroupStatement :=
  ApproximationAlgebra.exactPowersSubgroup

private theorem rootKernel_one (z : Circle) :
    ShiftLimits.rootKernel 1 z = Measure.dirac z := by
  have hu : ShiftLimits.uniformRoots 1 = diracProba (1 : Circle) := by
    have he : (ShiftLimits.LiftingSpec.rootOfUnity 1) = fun _ => 1 := by
      funext j
      have hj : (j : ℕ) = 0 := Nat.lt_one_iff.mp j.isLt
      simp [ShiftLimits.LiftingSpec.rootOfUnity, hj]
    have hmap (ν : ProbabilityMeasure (Fin ((1 : Positive) : ℕ))) :
        ν.map (ShiftLimits.LiftingSpec.rootOfUnity 1) = diracProba (1 : Circle) := by
      apply Subtype.ext
      change (ν.map (ShiftLimits.LiftingSpec.rootOfUnity 1) : Measure Circle) = Measure.dirac 1
      rw [ProbabilityMeasure.toMeasure_map, he, Measure.map_const, measure_univ, one_smul]
    exact hmap _
  have hz : ShiftLimits.rootSection 1 z = z := by
    simpa using ShiftLimits.rootSection_pow 1 z
  rw [ShiftLimits.rootKernel_apply, hu, hz]
  rw [ShiftLimits.rotateLaw, ShiftLimits.ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]
  change (Measure.dirac (1 : Circle)).map (fun y => z * y) = _
  rw [Measure.map_dirac' (show Measurable (fun y : Circle => z * y) from by fun_prop), mul_one]

private theorem liftProcessLaw_one (μ : ProcessLaw Circle) :
    NoiseSpec.liftProcessLaw 1 μ = μ := by
  have hk : NoiseSpec.rootProcessKernel 1 = Kernel.id := by
    ext x s hs
    rw [ShiftLimits.rootProcessKernel_eq_infinitePi, Kernel.id_apply]
    simp_rw [rootKernel_one]
    rw [Measure.infinitePi_dirac]
  apply Subtype.ext
  change NoiseSpec.rootProcessKernel 1 ∘ₘ (μ : Measure _) = _
  rw [hk, Measure.id_comp]
  rfl

private abbrev LocalInput := Observation × Path Circle

private def reading (x : LocalInput × Circle) : Path Circle :=
  fun h => x.1.2 h * (x.2 * x.1.1.1.2 h)

private theorem continuous_reading : Continuous reading :=
  continuous_pi fun h => ((continuous_apply h).comp continuous_fst.snd).mul
    (continuous_snd.mul ((continuous_apply h).comp continuous_fst.fst.fst.snd))

-- Read both laws from the same independent pair of uniform position and Haar residue.
private theorem fixed_reading_law (χ : ModelCharacter) (w : Phase) (t : ℝ)
    (c γ : Circle) :
    ((withLocalFactor (withResidues (fixedPhasePositionLaw t γ)) χ w).prod
      (diracProba c)).map reading = phaseModelLaw (.fixed 1 χ w t (c * γ)) := by
  let R : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let l (x : Observation) := (x, localFactorPath χ w x.2)
  let p (η : Circle) (u : ℝ) := (u, fixedPhasePath t η u)
  have hl : Measurable l := measurable_id.prodMk
    ((measurableLocalFactorPath χ w).comp measurable_snd)
  have hp (η : Circle) : Measurable (p η) :=
    measurable_id.prodMk (measurable_fixedPhasePath t η)
  have hid : R.map id = R := by
    apply Subtype.ext
    change (R.map id : Measure ProfiniteInt) = (R : Measure ProfiniteInt)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  have hposition (η : Circle) :
      Measurable (fun x : ℝ × ProfiniteInt => (p η x.1, x.2)) :=
    ((hp η).comp measurable_fst).prodMk measurable_snd
  have hprod (η : Circle) :
      withResidues (fixedPhasePositionLaw t η) =
        (unitIntervalUniform.prod R).map (fun x => (p η x.1, x.2)) := by
    change (unitIntervalUniform.map (p η)).prod R =
      (unitIntervalUniform.prod R).map (Prod.map (p η) id)
    simpa only [hid] using (ProbabilityMeasure.map_prod_map unitIntervalUniform R
      (hp η) (measurable_id : Measurable (id : ProfiniteInt → ProfiniteInt)))
  have hsource (η : Circle) :
      R.prod (fixedPhasePositionLaw t η) =
        (unitIntervalUniform.prod R).map (fun x => (x.2, p η x.1)) := by
    rw [← ProbabilityMeasure.prod_swap (fixedPhasePositionLaw t η) R]
    change ((withResidues (fixedPhasePositionLaw t η)).map Prod.swap) = _
    rw [hprod, probability_map_comp _ (hposition η)
      measurable_swap]
    rfl
  let onePath : Path Circle := fun _ => 1
  have hnoise : ShiftLimits.ProcessSpec.iid (diracProba (1 : Circle)) =
      diracProba onePath := Subtype.ext (Measure.infinitePi_dirac onePath)
  have hbase :
      (⟨residueHaar.prod (((fixedPhasePositionLaw t (c * γ)) : Measure _).prod
        (ShiftLimits.ProcessSpec.iid (diracProba (1 : Circle)) : Measure (Path Circle))),
          inferInstance⟩ : ProbabilityMeasure _) =
        (R.prod (fixedPhasePositionLaw t (c * γ))).map (fun x => (x.1, x.2, onePath)) := by
    change R.prod ((fixedPhasePositionLaw t (c * γ)).prod
      (ShiftLimits.ProcessSpec.iid (diracProba (1 : Circle)))) = _
    rw [hnoise, map_prod_dirac]
    have hiad : Measurable (fun y : ℝ × Path Circle => (y, onePath)) :=
      measurable_id.prodMk measurable_const
    change R.prod ((fixedPhasePositionLaw t (c * γ)).map (fun y => (y, onePath))) =
      (R.prod (fixedPhasePositionLaw t (c * γ))).map (Prod.map id fun y => (y, onePath))
    simpa only [hid] using (ProbabilityMeasure.map_prod_map R (fixedPhasePositionLaw t (c * γ))
      (measurable_id : Measurable (id : ProfiniteInt → ProfiniteInt)) hiad)
  change _ = (PhaseModelSpec.liftMarkedPhase 1
    (PhaseModelSpec.poweredPhaseMarkedLaw χ w (fixedPhasePositionLaw t (c * γ))
      (diracProba 1))).map (fun x => x.2.2)
  rw [ComplexShiftLimits.liftMarkedPhaseObserved, liftProcessLaw_one]
  unfold PhaseModelSpec.poweredPhaseMarkedLaw
  dsimp only
  rw [hbase, hsource, map_prod_dirac]
  change (((withResidues (fixedPhasePositionLaw t γ)).map l).map
    (fun x => (x, c))).map reading = _
  rw [hprod]
  have ha : Measurable (fun x : LocalInput => (x, c)) :=
    measurable_id.prodMk measurable_const
  rw [probability_map_comp _ (hposition γ) hl,
    probability_map_comp _ (hl.comp (hposition γ)) ha,
    probability_map_comp _ (ha.comp (hl.comp (hposition γ))) continuous_reading.measurable]
  have hs : Measurable (fun x : ℝ × ProfiniteInt => (x.2, p (c * γ) x.1)) :=
    measurable_snd.prodMk ((hp _).comp measurable_fst)
  have hi : Measurable (fun x : ProfiniteInt × (ℝ × Path Circle) => (x.1, x.2, onePath)) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hm := ComplexShiftLimits.measurablePoweredPhaseSample χ w
  have ho : Measurable (fun x : MarkedPhaseSample => x.2.2) :=
    measurable_snd.comp measurable_snd
  rw [probability_map_comp _ hs hi, probability_map_comp _ (hi.comp hs) hm,
    probability_map_comp _ (hm.comp (hi.comp hs)) ho]
  congr 1
  funext x h
  change localFactorPath χ w x.2 h * (c * fixedPhasePath t γ x.1 h) =
    localFactorPath χ w x.2 h * fixedPhasePath t (c * γ) x.1 h * 1
  simp [PolynomialSpec.fixedPhasePath, mul_assoc]

private theorem phase_limit_of_exact (v : Phase) (χ : ModelCharacter) (w : Phase) (t : ℝ)
    (hv : IsExactPretence v χ w t) (N : ℕ → Positive) (hN : CutoffsDiverge N)
    (hTwo : ∀ j, 2 ≤ (N j : ℕ)) (c γ : Circle)
    (hc : Tendsto (fun j => centreRotation w (N j : ℕ)) atTop (𝓝 c))
    (hγ : Tendsto (fun j => twist t (N j : ℕ)) atTop (𝓝 γ)) :
    Tendsto (fun j => empiricalLaw (extend (fun n => v (n : ℕ))) (N j)) atTop
      (𝓝 (phaseModelLaw (.fixed 1 χ w t (c * γ)))) := by
  let cN (j : ℕ) := centreRotation w (N j : ℕ)
  let μ := withLocalFactor (withResidues (fixedPhasePositionLaw t γ)) χ w
  let X (j n : ℕ) : LocalInput × Circle :=
    ((observation (N j) t n,
      fun h => integerLocalFactor χ w (N j : ℕ) ((n : ℤ) + h)), cN j)
  obtain ⟨k, hk⟩ := exists_nat_ge |t|
  have hheight : HasPolynomialHeight N (fun _ => t) (k : ℝ) := by
    intro j
    have htwo : (2 : ℝ) ≤ (N j : ℕ) := by exact_mod_cast hTwo j
    rw [Real.rpow_natCast]
    calc
      |t| ≤ (k : ℝ) := hk
      _ ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) htwo _
  have hlocal := fixedTwistLocalLimit N (fun _ => t) k t γ χ w
    hN hheight ⟨tendsto_const_nhds, hγ⟩ hv.1
  have hX : Tendsto (fun j => (uniformPrefix (N j)).map (X j)) atTop
      (𝓝 (μ.prod (diracProba c))) := by
    have hp := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hlocal.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hc))
    simpa only [Function.comp_def, localSampleLaw, map_prod_dirac, map_sample_with_constant,
      X, cN, μ] using hp
  -- On each finite window, the restored factor agrees with the signed extension
  -- once the sampling integer exceeds the absolute values of all the shifts.
  rw [← fixed_reading_law χ w t c γ]
  apply (WindowConvergence.weakConverges_path_iff _ _).mpr
  intro H
  let B := H.sup Int.natAbs
  let F (x : LocalInput × Circle) := ShiftLimits.ProcessSpec.finiteProjection H (reading x)
  have hF : Continuous F := (Finset.continuous_restrict H).comp continuous_reading
  let Y (_ n : ℕ) := ShiftLimits.ProcessSpec.finiteProjection H
    (ShiftLimits.ProcessSpec.shiftedRow (extend (fun m => v (m : ℕ))) n)
  have hY (j n : ℕ) (hn : B < n) : Y j n = F (X j n) := by
    funext h
    have hb : (h.val.natAbs : ℤ) < (n : ℤ) := by
      exact_mod_cast (lt_of_le_of_lt (Finset.le_sup h.property : h.val.natAbs ≤ B) hn)
    have hk : 0 < (n : ℤ) + h.val := by omega
    simp only [Y, F, X, reading, observation, integerLocalFactor, cN,
      ShiftLimits.ProcessSpec.finiteProjection, ShiftLimits.ProcessSpec.shiftedRow, ShiftSpec.extend,
      dite_eq_left hk]
    rw [hv.2]
    change (characterStar χ _ * w _) * twist t _ =
        (characterStar χ _ * w _ / centreRotation w (N j : ℕ)) *
          (centreRotation w (N j : ℕ) * twist t _)
    rw [← mul_assoc, div_mul_cancel]
  have ht := weak_map_with_boundary (fun j => uniformPrefix (N j)) (μ.prod (diracProba c))
    X Y F hF.measurable (G := univ) (fun x _ => hF.continuousAt)
    (Eventually.of_forall fun _ => mem_univ _) hX B (prefix_initial_tendsto N hN B) hY
  let row := ShiftLimits.ProcessSpec.shiftedRow (extend (fun m => v (m : ℕ)))
  have hrow : Measurable row := measurable_of_countable _
  have hproj : Measurable (ShiftLimits.ProcessSpec.finiteProjection (E := Circle) H) :=
    (Finset.continuous_restrict H).measurable
  change Tendsto (fun j => ((uniformPrefix (N j)).map row).map
      (ShiftLimits.ProcessSpec.finiteProjection H)) atTop
    (𝓝 (((μ.prod (diracProba c)).map reading).map (ShiftLimits.ProcessSpec.finiteProjection H)))
  simp_rw [probability_map_comp _ hrow hproj, probability_map_comp _ continuous_reading.measurable hproj]
  exact ht

theorem uniqueParameters_conditional (identify : PhaseUniqueSpec.phaseParametersStatement) :
    ExactPowersSpec.uniqueParametersStatement := by
  intro f a χ₁ χ₂ w₁ w₂ t₁ t₂ h₁ h₂
  let N₀ (j : ℕ) : Positive := ⟨j + 2, by omega⟩
  -- Extract all four rotations together so both representations use identical cutoffs.
  let centres (j : ℕ) : (Circle × Circle) × (Circle × Circle) :=
    ((centreRotation w₁ (N₀ j : ℕ), twist t₁ (N₀ j : ℕ)),
      (centreRotation w₂ (N₀ j : ℕ), twist t₂ (N₀ j : ℕ)))
  obtain ⟨⟨⟨c₁, γ₁⟩, ⟨c₂, γ₂⟩⟩, σ, hσ, hlim⟩ := CompactSpace.tendsto_subseq centres
  let N := N₀ ∘ σ
  have hN : CutoffsDiverge N :=
    (tendsto_atTop_mono (fun j : ℕ => Nat.le_add_right j 2) tendsto_id).comp hσ.tendsto_atTop
  have hTwo (j : ℕ) : 2 ≤ (N j : ℕ) := by change 2 ≤ σ j + 2; omega
  have hproj (g : (Circle × Circle) × (Circle × Circle) → Circle) (hg : Continuous g) :
      Tendsto (fun j => g (centres (σ j))) atTop (𝓝 (g ((c₁, γ₁), (c₂, γ₂)))) :=
    hg.continuousAt.tendsto.comp hlim
  have hc₁ : Tendsto (fun j => centreRotation w₁ (N j : ℕ)) atTop (𝓝 c₁) :=
    hproj (fun x => x.1.1) (continuous_fst.fst)
  have hγ₁ : Tendsto (fun j => twist t₁ (N j : ℕ)) atTop (𝓝 γ₁) :=
    hproj (fun x => x.1.2) (continuous_fst.snd)
  have hc₂ : Tendsto (fun j => centreRotation w₂ (N j : ℕ)) atTop (𝓝 c₂) :=
    hproj (fun x => x.2.1) (continuous_snd.fst)
  have hγ₂ : Tendsto (fun j => twist t₂ (N j : ℕ)) atTop (𝓝 γ₂) :=
    hproj (fun x => x.2.2) (continuous_snd.snd)
  have hA₁ : IsAdmissiblePhaseModel (.fixed 1 χ₁ w₁ t₁ (c₁ * γ₁)) :=
    ⟨h₁.1, N, hN, hc₁.mul hγ₁⟩
  have hA₂ : IsAdmissiblePhaseModel (.fixed 1 χ₂ w₂ t₂ (c₂ * γ₂)) :=
    ⟨h₂.1, N, hN, hc₂.mul hγ₂⟩
  have he := tendsto_nhds_unique
    (phase_limit_of_exact _ χ₁ w₁ t₁ h₁ N hN hTwo c₁ γ₁ hc₁ hγ₁)
    (phase_limit_of_exact _ χ₂ w₂ t₂ h₂ N hN hTwo c₂ γ₂ hc₂ hγ₂)
  have h := (identify _ _ hA₁ hA₂).mp he
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

end
end ComplexShiftLimits.ExactPowers

theorem _root_.«ComplexShiftLimits».«ExactPowers».«subgroup» : _root_.«ComplexShiftLimits».«ExactPowersSpec».«subgroupStatement» :=
  @_root_.«ComplexShiftLimits».«ExactPowers».«subgroup_conditional»
theorem _root_.«ComplexShiftLimits».«ExactPowers».«uniqueParameters» : _root_.«ComplexShiftLimits».«ExactPowersSpec».«uniqueParametersStatement» :=
  @_root_.«ComplexShiftLimits».«ExactPowers».«uniqueParameters_conditional» (@_root_.«ComplexShiftLimits».«PhaseUnique».«phaseParameters»)
