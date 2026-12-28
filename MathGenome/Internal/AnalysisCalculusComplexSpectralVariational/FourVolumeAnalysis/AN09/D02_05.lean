import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ReverseWaves

noncomputable section
open ExpandedFA.Unbounded
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09
open WaveSpec SymmetricSpec
universe u v

theorem waveSpectralIntertwining : D02_05Spec.general.{u,v} := by
  intro H _ _ _ K _ _ _ plus A h B k J W hw
  obtain ⟨hp, hg⟩ := waveIntertwining plus A h B k J W hw
  exact ⟨hp, waveRangeAC plus A h B k J W hw,
    groupIntertwining B A k h _ _ (realResolution_integral B k)
      (realResolution_integral A h) W hg⟩

theorem ordinaryWaveCriterion : D02_05Spec.ordinary.{u} :=
  ⟨ordinaryWaveInitial, reverseWaves⟩

def scatteringOperator : D02_05Spec.scatteringType.{u} := D02_05Spec.scatteringValue

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem waveLeftInverse (plus : Bool) (A : Operator ℂ H H) (h : selfAdjoint A)
    (B : Operator ℂ H H) (k : selfAdjoint B) (W : H →L[ℂ] H)
    (hw : HasOrdinaryWaveOperatorValue plus A h B k W) (x : acSpaceValue B k) :
    ContinuousLinearMap.adjoint W (W x) = x := by
  letI := (acClosed B k).completeSpace_coe
  exact (DFunLike.congr_fun (ordinaryWaveInitial plus A h B k W hw) x.val).trans
    (Submodule.starProjection_eq_self_iff.mpr x.property)

theorem completeWaveEquiv (plus : Bool) (A : Operator ℂ H H) (h : selfAdjoint A)
    (B : Operator ℂ H H) (k : selfAdjoint B) (W : H →L[ℂ] H)
    (hw : HasOrdinaryWaveOperatorValue plus A h B k W) (hc : WaveCompleteValue A h W) :
    ∃ U : acSpaceValue B k ≃ₗᵢ[ℂ] acSpaceValue A h, ∀ x, (U x : H) = W x := by
  letI := (acClosed B k).completeSpace_coe
  have hr := waveRangeAC plus A h B k (ContinuousLinearMap.id ℂ H) W hw
  let L : acSpaceValue B k →ₗ[ℂ] acSpaceValue A h :=
    (W.toLinearMap.comp (acSpaceValue B k).subtype).codRestrict (acSpaceValue A h)
      (fun x => hr ⟨x.val, rfl⟩)
  have hn : ∀ x, ‖L x‖ = ‖x‖ := by
    apply (LinearMap.norm_map_iff_inner_map_map L).mpr
    intro x y
    change ⟪W x, W y⟫_ℂ = ⟪(x : H), (y : H)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, waveLeftInverse plus A h B k W hw]
  let U : acSpaceValue B k →ₗᵢ[ℂ] acSpaceValue A h := ⟨L, hn⟩
  have hs : Function.Surjective U := by
    intro y
    obtain ⟨x, hx⟩ := (show y.val ∈ Set.range W from
      (show Set.range W = (acSpaceValue A h : Set H) from hc).symm ▸ y.property)
    have hp := (waveIntertwining plus A h B k (ContinuousLinearMap.id ℂ H) W hw).1 x
    exact ⟨⟨acProjectionValue B k x, (acSpaceValue B k).starProjection_apply_mem x⟩,
      Subtype.ext (hp.symm.trans hx)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective U hs, fun _ => rfl⟩

theorem scatteringUnitary : D02_05Spec.scatteringLaw.{u} := by
  intro H _ _ _ A h B k Wp Wm hp hm cp cm
  obtain ⟨P, hP⟩ := completeWaveEquiv true A h B k Wp hp cp
  obtain ⟨M, hM⟩ := completeWaveEquiv false A h B k Wm hm cm
  let S := M.trans P.symm
  have hs (x : acSpaceValue B k) : Wp (S x) = Wm x := by
    rw [← hP, ← hM]
    exact congrArg Subtype.val (P.apply_symm_apply (M x))
  refine ⟨S, ?_, ?_⟩
  · intro x
    change (S x : H) = ContinuousLinearMap.adjoint Wp (Wm x)
    rw [← hs, waveLeftInverse true A h B k Wp hp]
  intro D hd x
  letI := (acClosed B k).completeSpace_coe
  have inv (z : acSpaceValue B k) : realResolutionValue B k D z ∈ acSpaceValue B k := by
    apply Submodule.starProjection_eq_self_iff.mp
    change acProjectionValue B k _ = _
    rw [(acReduction B k).1 D hd, show acProjectionValue B k z = z from
      Submodule.starProjection_eq_self_iff.mpr z.property]
  refine ⟨inv x, ?_⟩
  have ep := (waveSpectralIntertwining true A h B k (ContinuousLinearMap.id ℂ H) Wp hp).2.2.1 D hd
  have em := (waveSpectralIntertwining false A h B k (ContinuousLinearMap.id ℂ H) Wm hm).2.2.1 D hd
  let y : acSpaceValue B k := ⟨_, inv (S x)⟩
  suffices he : P (S ⟨_, inv x⟩) = P y from congrArg Subtype.val (P.injective he)
  apply Subtype.ext
  rw [hP, hP, hs]
  change Wm (realResolutionValue B k D x) = Wp (realResolutionValue B k D (S x))
  rw [← em, ← ep, hs]

end FourVolumeAnalysis.AN09
