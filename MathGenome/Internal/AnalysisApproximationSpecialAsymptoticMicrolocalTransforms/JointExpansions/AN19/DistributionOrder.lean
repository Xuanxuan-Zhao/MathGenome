import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DistributionOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C01_02

open TopologicalSpace
open JointAnalysis.AN11 (localize localize_spec compactExtension compactExtension_spec
  localizedExtension)
namespace JointExpansions.AN19

theorem distributionOrder : Expected.distributionOrder := by
  intro n Ω
  obtain ⟨order, D, hD, R, hR, _, h⟩ :=
    JointAnalysis.AN11.localOrderAndCompactDuals n Ω
  exact ⟨order, D, hD, R, hR, fun u => (h u).2⟩

private theorem support_localize {n : ℕ} {Ω : Opens (E n)}
    (u : DistributionSpace Ω) (a : TestSpace Ω) :
    relativeSupport (localize u a) ⊆ relativeSupport u ∩ tsupport a := by
  intro x hx
  have ha : x ∈ tsupport a := by
    by_contra hn
    refine P102.U4.notMem_relativeSupport_of_vanishes (localize u a)
      (isClosed_tsupport a).isOpen_compl (Set.subset_univ _) ?_ hn hx
    intro φ hφ
    refine ((localize_spec u a).2 φ).trans ?_
    have hz : P102.U4.coefficientTestProduct ⟨φ, φ.contDiff.contDiffOn⟩ a = 0 := by
      ext y
      change φ y * a y = 0
      by_cases hy : y ∈ tsupport φ
      · rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport a from hφ hy), mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [hz, map_zero]
  refine ⟨?_, ha⟩
  by_contra hn
  obtain ⟨V, ho, _, hv, hxV⟩ :=
    P102.U4.exists_vanishing_nhds u (a.tsupport_subset ha) hn
  refine P102.U4.notMem_relativeSupport_of_vanishes (localize u a)
    ho (Set.subset_univ _) ?_ hxV hx
  intro φ hφ
  refine ((localize_spec u a).2 φ).trans ?_
  apply hv
  exact Set.Subset.trans (tsupport_mul_subset_left (f := φ) (g := a)) hφ

theorem localizedZeroExtension : Expected.localizedZeroExtension := by
  intro n Ω u a
  obtain ⟨hc, ht⟩ := localize_spec u a
  refine ⟨hc, support_localize u a, ht, ?_, ?_, ?_⟩
  · intro φ
    refine (ht (P102.U4.zeroExtension ℂ le_top φ)).trans ?_
    apply congrArg u
    ext x
    change P102.U4.zeroExtension ℂ le_top φ x * a x = φ x * a x
    simp [P102.U4.zeroExtension, TestFunction.monoCLM_apply]
  · intro f
    have he : localizedExtension u a = compactExtension (localize u a) hc :=
      (compactExtension_spec (localize u a) hc).2.1 _ (fun _ => rfl)
    rw [← he]
    rfl
  · obtain ⟨_, he⟩ := JointAnalysis.AN11.localizedFourier_spec u a
    exact funext fun ξ => congrFun he (frequencyScale n ξ)

theorem changeLocalization : Expected.changeLocalization := by
  intro n Ω u a b
  have agree (U : Opens (E n)) (hU : relativeSupport u ⊆ U)
      (he : Set.EqOn a b U) : localize u a = localize u b := by
    apply ContinuousLinearMap.ext
    intro φ
    refine ((localize_spec u a).2 φ).trans (Eq.trans ?_ ((localize_spec u b).2 φ).symm)
    apply P102.U4.supportLocality n ℂ Ω u _ _ U U.isOpen hU
    intro x hx
    change φ x * a x = φ x * b x
    rw [he hx]
  refine ⟨agree, ?_⟩
  intro ha hb
  obtain ⟨_, _, _, hz, _⟩ := localizedZeroExtension u a
  refine ⟨?_, fun φ => (hz φ).trans (P102.U4.smoothCutoff_agrees u a ha φ),
    P102.U4.smoothCutoff_independent u a b ha hb⟩
  obtain ⟨U, hU, h₁⟩ := ha
  obtain ⟨V, hV, h₂⟩ := hb
  apply agree (U ⊓ V) (Set.subset_inter hU hV)
  intro x hx
  exact (h₁ x hx.1).trans (h₂ x hx.2).symm

end JointExpansions.AN19
