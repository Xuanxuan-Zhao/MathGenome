import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_TYPE_DEF
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_02
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Normed.Operator.NormedSpace

noncomputable section
open UniformSpace
open scoped ENNReal
namespace JointAnalysis.AN08.TypeCompletion
open Rademacher SignLaw
universe u

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N : ℕ}

private theorem mean_cont :
    Continuous (fun x : Fin N → X => quadraticMean x) := by
  simp only [quadraticMean, moment, expectation_eq, signSum]
  apply Continuous.rpow_const _ (fun _ => Or.inr (by norm_num))
  apply Continuous.div_const
  apply continuous_finsetSum
  intro ω _
  apply Continuous.rpow_const _ (fun _ => Or.inr (by norm_num))
  exact (continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (sign i ω)).norm

omit [NormedSpace ℝ X] in
private theorem list_cont {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun x : Fin N → X => listNorm p x) := by
  unfold listNorm
  apply Continuous.rpow_const _ (fun _ => Or.inr (by positivity))
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).norm.rpow_const fun _ => Or.inr hp

omit [NormedSpace ℝ X] in
private theorem cotype_cont (q : ℝ≥0∞) :
    Continuous (fun x : Fin N → X => cotypeNorm q x) := by
  by_cases h : q = ⊤
  · simp only [cotypeNorm, ite_eq_left h]
    apply NNReal.continuous_coe.comp
    exact Continuous.finset_sup_apply (f := fun i (x : Fin N → X) => ‖x i‖₊)
      fun i _ => (continuous_apply i).nnnorm
  · simp only [cotypeNorm, ite_eq_right h]
    exact list_cont ENNReal.toReal_nonneg

variable (i : X →ₗᵢ[ℝ] Y)

private theorem mean_map (x : Fin N → X) :
    quadraticMean (fun j => i (x j)) = quadraticMean x := by
  have h (ω) : signSum (fun j => i (x j)) ω = i (signSum x ω) := by
    simp [signSum, map_sum]
  simp only [quadraticMean, moment, h, i.norm_map]

private theorem list_map (p : ℝ) (x : Fin N → X) :
    listNorm p (fun j => i (x j)) = listNorm p x := by
  simp [listNorm]

private theorem cotype_map (q : ℝ≥0∞) (x : Fin N → X) :
    cotypeNorm q (fun j => i (x j)) = cotypeNorm q x := by
  simp [cotypeNorm, list_map]


private theorem tuples_dense (hi : DenseRange i) :
    DenseRange (fun x : Fin N → X => fun j => i (x j)) :=
  DenseRange.piMap (X := fun _ : Fin N => X) (Y := fun _ => Y) (f := fun _ => i) fun _ => hi

theorem type_dense (hi : DenseRange i) (p T : ℝ) :
    hasType X p T ↔ hasType Y p T := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, ?_⟩
    intro N y
    refine (tuples_dense i hi).induction_on y ?_ ?_
    · exact isClosed_le mean_cont (continuous_const.mul (list_cont (le_trans zero_le_one hp.1)))
    · intro x
      rw [mean_map, list_map]
      exact h x
  · rintro ⟨hp,h⟩
    refine ⟨hp, ?_⟩
    intro N x
    simpa only [mean_map, list_map] using h (fun j => i (x j))

theorem cotype_dense (hi : DenseRange i) (q : ℝ≥0∞) (C : ℝ) :
    hasCotype X q C ↔ hasCotype Y q C := by
  constructor
  · rintro ⟨hq,h⟩
    refine ⟨hq, ?_⟩
    intro N y
    refine (tuples_dense i hi).induction_on y ?_ ?_
    · exact isClosed_le (cotype_cont q) (continuous_const.mul mean_cont)
    · intro x
      rw [cotype_map, mean_map]
      exact h x
  · rintro ⟨hq,h⟩
    refine ⟨hq, ?_⟩
    intro N x
    simpa only [mean_map, cotype_map] using h (fun j => i (x j))

def restrictionEquiv (hi : DenseRange i) : (Y →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (X →L[ℝ] ℝ) := by
  let r : (Y →L[ℝ] ℝ) →ₗᵢ[ℝ] (X →L[ℝ] ℝ) :=
    { toFun := fun g => g.comp i.toContinuousLinearMap
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      norm_map' := by
        intro g
        obtain ⟨s, _, hn, hu⟩ := JointAnalysis.AN07.C01_02.extension ℝ X Y ℝ i hi
          (g.comp i.toContinuousLinearMap)
        exact hn.symm.trans (congrArg norm (hu g rfl).symm) }
  apply LinearIsometryEquiv.ofSurjective r
  intro f
  obtain ⟨g, hg, _⟩ := JointAnalysis.AN07.C01_02.extension ℝ X Y ℝ i hi f
  exact ⟨g, hg⟩

def bidualEquiv (hi : DenseRange i) :
    ((X →L[ℝ] ℝ) →L[ℝ] ℝ) ≃ₗᵢ[ℝ] ((Y →L[ℝ] ℝ) →L[ℝ] ℝ) := by
  let u := restrictionEquiv i hi
  exact
    { toFun := fun f => f.comp u.toContinuousLinearEquiv.toContinuousLinearMap
      invFun := fun g => g.comp u.symm.toContinuousLinearEquiv.toContinuousLinearMap
      left_inv := by intro f; ext x; simp
      right_inv := by intro g; ext x; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      norm_map' := fun f => ContinuousLinearMap.opNorm_comp_linearIsometryEquiv f u }

theorem hasTypeCompletion (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p T : ℝ) :
    hasType X p T ↔
      hasType (Completion X) p T := by
  exact type_dense Completion.toComplₗᵢ Completion.denseRange_coe _ _

theorem hasCotypeCompletion (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ≥0∞) (C : ℝ) :
    hasCotype X q C ↔
      hasCotype (Completion X) q C := by
  exact cotype_dense Completion.toComplₗᵢ Completion.denseRange_coe _ _

theorem hasTypeBidualCompletion (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p T : ℝ) :
    hasType ((X →L[ℝ] ℝ) →L[ℝ] ℝ) p T ↔
      hasType (((Completion X) →L[ℝ] ℝ) →L[ℝ] ℝ) p T := by
  let e := bidualEquiv (Completion.toComplₗᵢ (𝕜 := ℝ) (E := X)) Completion.denseRange_coe
  exact type_dense e.toLinearIsometry e.surjective.denseRange _ _

theorem hasCotypeBidualCompletion (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ≥0∞) (C : ℝ) :
    hasCotype ((X →L[ℝ] ℝ) →L[ℝ] ℝ) q C ↔
      hasCotype (((Completion X) →L[ℝ] ℝ) →L[ℝ] ℝ) q C := by
  let e := bidualEquiv (Completion.toComplₗᵢ (𝕜 := ℝ) (E := X)) Completion.denseRange_coe
  exact cotype_dense e.toLinearIsometry e.surjective.denseRange _ _

end JointAnalysis.AN08.TypeCompletion
