import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorFinite
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorAmbiguity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CommonLive
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskProgression
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskSubgroupFinite
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.VectorFinite

open VectorFiniteSpec
open JointMaskedSpec (JointMaskedModelData jointMaskedRadius jointMaskedMultiplier
  IsAdmissibleJointMaskedModel)
open JointModelSpec (JointModelData jointNoiseLaw jointNoiseEmbedding)
open PowerCorrectionSpec (correctionMultiplier residueCorrection)
open ResidueSpec (ProfiniteInt residueHaar translate)
open NoiseSpec (Torus torusCharacter torusFourierMoment torusStabilizer)
open VectorAmbiguitySpec (admissible ambiguity degrees Pair active signal)
open TopCoordinatesSpec (leadingDifference unitPhaseDifference phaseDifference)

open private measurable_radius from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorAmbiguity
open private character_single character_add character_zero character_smul
  character_continuous from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre
open private finite_circle_power_fiber from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskSubgroupFinite

variable {s b l : ℕ}

private theorem radius_pos_iff (M : JointMaskedModelData s b l) (z : ProfiniteInt) (j : Fin s) :
    0 < jointMaskedRadius M z j ↔ residueCorrection (M.coordinate j).correction z ≠ 0 := by
  change 0 < ‖JointMaskedSpec.jointMaskedMultiplier M z j‖ ↔ _
  rw [norm_pos_iff]
  simp only [JointMaskedSpec.jointMaskedMultiplier, PowerCorrectionSpec.correctionMultiplier,
    mul_ne_zero_iff, Complex.ofReal_ne_zero]
  simp [Real.exp_ne_zero, (unmaskedRadiusPos _ _ _).ne']

theorem commonLivePositive : commonLivePositiveStatement := by
  intro s b l M hM
  have h := CommonLive.positive (fun j => (M.coordinate j).bad)
    (fun j => (M.coordinate j).correction) (fun j => (hM.1 j).2.2.2)
    (fun j => (hM.1 j).1) 0
  have hzero (z : ProfiniteInt) : translate 0 z = z := by
    change z + ((0 : ℤ) : ProfiniteInt) = z
    simp
  simp only [hzero] at h
  simpa only [radius_pos_iff] using (ENNReal.toReal_pos_iff.mp h).1

private theorem noiseMoment_map (a : JointModelData s b l) (u : Fin (b + l) → ℤ) :
    torusFourierMoment (jointNoiseLaw a) u =
      ∫ g, (torusCharacter u (jointNoiseEmbedding b g) : ℂ) ∂(a.ρ : Measure _) := by
  have hc : Continuous fun z : Torus (b + l) => (torusCharacter u z : ℂ) :=
    continuous_subtype_val.comp (character_continuous u)
  have hm := measurableJointNoiseEmbedding b l
  change NoiseSpec.torusFourierMoment (JointModelSpec.jointNoiseLaw a) u = _
  unfold JointModelSpec.jointNoiseLaw NoiseSpec.torusFourierMoment
  rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable hc.aestronglyMeasurable]

private theorem eq_one_of_fourier_support {m : ℕ} (ρ : ProbabilityMeasure (Torus m))
    (hρ : torusStabilizer ρ = {1}) (x : Torus m)
    (hx : ∀ u, torusFourierMoment ρ u ≠ 0 → torusCharacter u x = 1) : x = 1 := by
  have hmem : x ∈ torusStabilizer ρ := by
    change x ∈ NoiseSpec.torusStabilizer ρ
    rw [torusStabilizerAnnihilator ρ]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem u hu => exact hx u hu
    | zero => exact character_zero x
    | add u v _ _ hu hv =>
      have he : NoiseSpec.torusCharacter (u + v) x =
          NoiseSpec.torusCharacter u x * NoiseSpec.torusCharacter v x := character_add u v x
      rw [he, hu, hv, mul_one]
    | smul k u _ hu =>
      have he : NoiseSpec.torusCharacter (k • u) x =
          NoiseSpec.torusCharacter u x ^ k := character_smul k u x
      rw [he, hu, one_zpow]
  simpa [hρ] using hmem

private theorem eq_one_of_joint_support (a : JointModelData s b l)
    (hρ : torusStabilizer a.ρ = {1}) (x : Torus (b + l))
    (hx : ∀ u, torusFourierMoment (jointNoiseLaw a) u ≠ 0 → torusCharacter u x = 1) :
    x = 1 := by
  have hleft (i : Fin b) : x (Fin.castAdd l i) = 1 := by
    have hm : torusFourierMoment (jointNoiseLaw a) (Pi.single (Fin.castAdd l i) 1) = 1 := by
      rw [noiseMoment_map]
      simp [character_single, JointModelSpec.jointNoiseEmbedding]
    have hx' := hx (Pi.single (Fin.castAdd l i) 1) (hm.symm ▸ one_ne_zero)
    rwa [character_single, zpow_one] at hx'
  have hchar (v : Fin l → ℤ) (y : Torus (b + l)) :
      torusCharacter (Fin.append (0 : Fin b → ℤ) v) y =
        torusCharacter v (fun i => y (Fin.natAdd b i)) := by
    simp [torusCharacter, NoiseSpec.torusCharacter, Fin.prod_univ_add]
  have hright : (fun i : Fin l => x (Fin.natAdd b i)) = 1 := by
    apply eq_one_of_fourier_support a.ρ hρ
    intro v hv
    rw [← hchar v x]
    apply hx
    rw [noiseMoment_map]
    simpa only [hchar, JointModelSpec.jointNoiseEmbedding, Fin.append_right,
      torusFourierMoment, NoiseSpec.torusFourierMoment] using hv
  funext i
  induction i using Fin.addCases with
  | left i => exact hleft i
  | right i => exact congrFun hright i

private theorem leadingDifference_one (k : ℕ) : leadingDifference k (1 : ShiftSpec.Path Circle) = 1 := by
  have h : unitPhaseDifference (1 : ShiftSpec.Path Circle) = 1 := by
    funext j
    change (1 : Circle) / 1 = 1
    exact div_self' 1
  exact congrFun (Function.iterate_fixed h k) 0

theorem zeroDisplacementOrders : zeroDisplacementOrdersStatement := by
  intro s b l M hM
  let S : Set ProfiniteInt := {z | ∀ j, 0 < jointMaskedRadius M z j}
  let K := Finset.univ.sup (degrees M)
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_radius M j)
  obtain ⟨d, hd, hprog⟩ := MaskProgression.existsPositiveStep S K hS (commonLivePositive M hM)
  refine ⟨d, hd, ?_⟩
  intro t ht i
  obtain ⟨z, hz, Q, hQ, heq⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hprog.ne' (ae_restrict_of_ae ht.2)
  have hone (n : ℕ) (hn : n ≤ K) : (fun j => Q j ((n * d : ℕ) : ℤ)) = 1 := by
    apply eq_one_of_joint_support M.phase hM.2.1.2
    intro u hu
    have hh := heq ((n * d : ℕ) : ℤ) u ⟨hu, fun j _ => hz n hn j⟩
    change signal M u (translate ((n * d : ℕ) : ℤ) z) =
      signal M u (translate ((n * d : ℕ) : ℤ) (z + (0 : ProfiniteInt))) *
        torusCharacter u (fun j => Q j ((n * d : ℕ) : ℤ)) at hh
    rw [add_zero] at hh
    exact mul_left_cancel (hh.symm.trans (mul_one _).symm)
  let k := degrees M i
  have hk : k ≤ K := Finset.le_sup (f := degrees M) (Finset.mem_univ i)
  have hQi := (phasePolynomialFiberIff k (t i) (Q i)).mp (hQ i)
  have hconst : (fun n : ℤ => Q i (0 + n * (d : ℤ))) = 1 := by
    funext n
    apply phasePolynomialProgressionConstant k (Q i) 0 d 1 hQi.1 _ n
    intro j
    simpa only [zero_add, Nat.cast_mul, Pi.one_apply] using
      congrFun (hone j.val ((Nat.le_of_lt_succ j.isLt).trans hk)) i
  have htop := (phasePolynomialProgression k (Q i) 0 d hQi.1).2
  rw [hconst, leadingDifference_one, hQi.2, ← Nat.cast_pow, zpow_natCast] at htop
  exact htop.symm

theorem finiteAmbiguity : finiteAmbiguityStatement := by
  intro s b l M hM
  obtain ⟨H, hH⟩ := VectorAmbiguity.admissibleSubgroup M
  obtain ⟨d, hd, horders⟩ := zeroDisplacementOrders M hM
  have hfin (i : Fin (b + l)) : {z : Circle | z ^ (d ^ degrees M i) = 1}.Finite :=
    finite_circle_power_fiber (pow_pos hd _) 1
  have htorus : {t : Torus (b + l) | ∀ i, t i ^ (d ^ degrees M i) = 1}.Finite :=
    Set.Finite.pi' hfin
  have hkernel : {p ∈ (H : Set (Pair (b + l))) | p.1 = 1}.Finite := by
    refine ((Set.finite_singleton (1 : Multiplicative ProfiniteInt)).prod htorus).subset ?_
    rintro ⟨a, t⟩ ⟨hp, ha⟩
    change a = 1 at ha
    subst a
    rw [hH] at hp
    exact ⟨rfl, horders t hp⟩
  have hclosed : IsClosed (H : Set (Pair (b + l))) :=
    hH.symm ▸ VectorAmbiguity.admissibleClosed M
  simpa only [ambiguity, ← hH] using MaskSubgroupFinite.finiteTorusProjection (b + l) H hclosed hkernel

end ComplexShiftLimits.VectorFinite
