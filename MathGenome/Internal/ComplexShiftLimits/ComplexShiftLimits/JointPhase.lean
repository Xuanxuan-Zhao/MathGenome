import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointInvariants
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPredictionLaw

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits

noncomputable section

open ShiftSpec (Phase Positive Path IsCompletelyMultiplicative IsMarkedShiftLimitAlong
  IsOrdinaryShiftLimitAlong extend jointRow)
open NoiseSpec (Torus)
open JointModelSpec (JointModelData IsAdmissibleJointModel jointModelLaw jointModelMarkedLaw
  jointFixedCentre)

/-- Extend a positive circle-valued completely multiplicative function to the
canonical phase with value one at zero. -/
private def phaseOfPositive (g : Positive → Circle) (hg : IsCompletelyMultiplicative g) :
    Phase :=
  ShiftLimits.Phase.ofFun (fun n => if h : 0 < n then g ⟨n, h⟩ else 1)
    (by simp)
    (by
      have h : g 1 = 1 := mul_left_cancel (show g 1 * g 1 = g 1 * 1 by
        rw [mul_one, ← hg 1 1, mul_one])
      rw [dite_eq_left Nat.zero_lt_one]
      exact h)
    (by
      intro m n hm hn
      rw [dite_eq_left (Nat.mul_pos hm hn), dite_eq_left hm, dite_eq_left hn]
      exact hg ⟨m, hm⟩ ⟨n, hn⟩)

private theorem phaseOfPositive_apply (g : Positive → Circle)
    (hg : IsCompletelyMultiplicative g) (n : Positive) :
    phaseOfPositive g hg (n : ℕ) = g n := by
  change (if h : 0 < (n : ℕ) then g ⟨(n : ℕ), h⟩ else 1) = g n
  exact dite_eq_left n.pos

private theorem realizePhaseTuple {s b l : ℕ} (a : JointModelData s b l)
    (ha : IsAdmissibleJointModel a) :
    ∃ (f : Fin s → Phase) (N : ℕ → Positive),
      IsOrdinaryShiftLimitAlong (fun n i => f i (n : ℕ)) N (jointModelLaw a) ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow (fun i n => f i (n : ℕ))) N
        (jointModelMarkedLaw a) ∧
      Tendsto (fun j => jointFixedCentre a (N j)) atTop (𝓝 a.η) := by
  obtain ⟨M, hM, hcentre⟩ := ha.1.2.1
  obtain ⟨F, φ, hF, hφ, hmarked⟩ := realizeJointModelAlong a M ha hM hcentre
  let N := M ∘ φ
  let f (i : Fin s) : Phase :=
    phaseOfPositive (fun n => F n i) (fun m n => congrFun (hF m n) i)
  have hf : (fun (n : Positive) i => f i (n : ℕ)) = F := by
    funext n i
    exact phaseOfPositive_apply _ _ n
  have hrow : jointRow (fun i n => f i (n : ℕ)) = extend F := by
    exact (ComplexShiftLimits.jointExtension (fun i (n : Positive) => f i (n : ℕ))).trans
      (congrArg (ShiftSpec.extend (E := Torus s)) hf)
  refine ⟨f, N, ?_, by simpa only [hrow] using hmarked, hcentre.comp hφ.tendsto_atTop⟩
  rw [hf]
  refine ⟨hmarked.1, ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmarked.2
    (continuous_snd.snd : Continuous
      (fun x : ResidueSpec.ProfiniteInt × ℝ × Path (Torus s) => x.2.2))
  change Tendsto (fun j => ShiftSpec.empiricalLaw (extend F) (N j))
    atTop (𝓝 (jointModelLaw a))
  have hforget (j : ℕ) : ShiftSpec.empiricalLaw (extend F) (N j) =
      (ShiftSpec.markedEmpiricalLaw (extend F) (N j)).map (fun x => x.2.2) :=
    (ComplexShiftLimits.markedMarginal (extend F) (N j)).symm
  simp_rw [hforget]
  exact h

theorem jointPhase : JointPhaseSpec.jointPhaseStatement := by
  refine ⟨?_, jointNecessity, realizePhaseTuple, jointModelCharacterLattice,
    jointModelIndependentLift, JointInvariants.invariantDescription,
    JointPredictionLaw.observedLaw, JointPredictionLaw.conditionalProduct,
    JointPredictionLaw.prediction, JointPredictionLaw.processEntropy⟩
  intro s X
  constructor
  · rintro ⟨f, N, h⟩
    obtain ⟨_, b, l, a, _, hΛ, ha, hX, _, _, _⟩ := jointNecessity f N X h
    exact ⟨b, l, a, ha, hX, hΛ⟩
  · rintro ⟨b, l, a, ha, rfl, _⟩
    obtain ⟨f, N, h, _⟩ := realizePhaseTuple a ha
    exact ⟨f, N, h⟩

end

end ComplexShiftLimits
