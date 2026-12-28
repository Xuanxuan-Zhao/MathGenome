import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_11
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_05

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_10
open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09
open WaveSpec SymmetricSpec
universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem completeWithDomains (plus : Bool)
    (A₀ A : Operator ℂ H H) (h₀ : selfAdjoint A₀) (h : selfAdjoint A)
    (W V : H →L[ℂ] H) (hw : HasOrdinaryWaveOperatorValue plus A h A₀ h₀ W)
    (hv : HasOrdinaryWaveOperatorValue plus A₀ h₀ A h V) :
    WaveCompleteValue A h W ∧
      ∃ U : acSpaceValue A₀ h₀ ≃ₗᵢ[ℂ] acSpaceValue A h,
        (∀ x, (U x : H) = W x) ∧
        (∀ x, (U x : H) ∈ A.domain ↔ (x : H) ∈ A₀.domain) ∧
        ∀ x : acSpaceValue A₀ h₀, ∀ (hx : (x : H) ∈ A₀.domain) (hy : (U x : H) ∈ A.domain),
          A ⟨U x, hy⟩ = W (A₀ ⟨x, hx⟩) := by
  obtain ⟨hadj, _, hc, _⟩ := reverseWaves plus A h A₀ h₀ W V hw hv
  obtain ⟨U, hu⟩ := completeWaveEquiv plus A h A₀ h₀ W hw hc
  have fw := (waveSpectralIntertwining plus A h A₀ h₀ _ W hw).2.2.2.2
  have bw := (waveSpectralIntertwining plus A₀ h₀ A h _ V hv).2.2.2.2
  refine ⟨hc, U, hu, ?_, ?_⟩
  · intro x
    rw [hu]
    constructor
    · intro hx
      let := (acClosed A₀ h₀).completeSpace_coe
      have hi : V (W x) = x := by
        rw [hadj]
        exact (DFunLike.congr_fun (ordinaryWaveInitial plus A h A₀ h₀ W hw) x.val).trans
          (Submodule.starProjection_eq_self_iff.mpr x.property)
      rw [← hi]
      exact (bw ⟨W x, hx⟩).choose
    · intro hx
      exact (fw ⟨x, hx⟩).choose
  · intro x hx hy
    obtain ⟨hz, he⟩ := fw ⟨x, hx⟩
    exact (congrArg A (show (⟨U x, hy⟩ : A.domain) = ⟨W x, hz⟩ from
      Subtype.ext (hu x))).trans he

theorem katoRosenblum_conditional.{w} (pearson : PearsonSpec.criterion.{w,w}) :
    KatoRosenblumSpec.statement.{w} := by
  intro H _ _ _ A₀ A h₀ h hd C hc he
  have forward : DuhamelSpec.domainCondition A₀ A (ContinuousLinearMap.id ℂ H) C := by
    intro x
    let y : A.domain := ⟨x, hd ▸ x.property⟩
    apply A.mem_graph_iff'.mpr
    refine ⟨y, Prod.ext rfl ?_⟩
    change A y = A₀ x + C x
    rw [← he x y rfl, add_comm, sub_add_cancel]
  -- Moving the minus sign to J keeps C unchanged in the reverse commutator.
  have backward : DuhamelSpec.domainCondition A A₀ (-(ContinuousLinearMap.id ℂ H)) C := by
    intro y
    let x : A₀.domain := ⟨y, hd.symm ▸ y.property⟩
    apply A₀.mem_graph_iff'.mpr
    refine ⟨-x, Prod.ext rfl ?_⟩
    change A₀ (-x) = -(A y) + C x
    rw [A₀.map_neg, ← he x y rfl, ← add_sub_assoc, neg_add_cancel, zero_sub]
  obtain ⟨fp, fm⟩ := pearson A₀ A h₀ h _ C forward hc
  obtain ⟨bp, bm⟩ := pearson A A₀ h h₀ _ C backward hc
  intro plus
  obtain ⟨W, hw⟩ : WaveExistsValue plus A h A₀ h₀ (ContinuousLinearMap.id ℂ H) := by
    cases plus
    · exact fm
    · exact fp
  obtain ⟨V, hv⟩ : WaveExistsValue plus A₀ h₀ A h (-(ContinuousLinearMap.id ℂ H)) := by
    cases plus
    · exact bm
    · exact bp
  refine ⟨W, hw, completeWithDomains plus A₀ A h₀ h W (-V) hw ?_⟩
  intro x
  simpa using (hv x).neg

end FourVolumeAnalysis.AN09

universe v8_closure_cd7c4839a8d04432_u0
theorem _root_.«FourVolumeAnalysis».«AN09».«katoRosenblum» : _root_.«FourVolumeAnalysis».«AN09».«KatoRosenblumSpec».«statement».{v8_closure_cd7c4839a8d04432_u0} :=
  @_root_.«FourVolumeAnalysis».«AN09».«katoRosenblum_conditional».{v8_closure_cd7c4839a8d04432_u0} (@_root_.«FourVolumeAnalysis».«AN09».«pearsonCriterion».{v8_closure_cd7c4839a8d04432_u0, v8_closure_cd7c4839a8d04432_u0})
