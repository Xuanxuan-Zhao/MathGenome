import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C01.Gelfand
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DeletedCharacter
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.GelfandTransform

namespace IndexGeometry.AN10.Gelfand
open Banach
open scoped ZeroAtInfty
open ExpandedFA.BanachAlgebra
universe u

theorem unital : Specs.IndexGeometry.AN10.Gelfand.unital.{u} := by
  intro A _ _ _ _ _
  have h := Characters.compact_hausdorff A
  exact ⟨Characters.automatic_boundedness A, Characters.weakStar_identification A,
    h.2, h.1, GelfandTransform.gelfandTransform A, GelfandTransform.gelfandTransform_apply A,
    GelfandTransform.norm_contractive A, fun a => (Characters.spectrum_characters A a).symm,
    GelfandTransform.kernel_eq_intersection A, GelfandTransform.norm_eq_spectralRadius A⟩

theorem nonunital : Specs.IndexGeometry.AN10.Gelfand.nonunital.{u} := by
  intro A _ _ _ _ _
  let := characterTopology A
  let := characterTopology (forcedUnitization A)
  obtain ⟨hc, ht, p, hp, _, e, he, hr⟩ := DeletedCharacter.extension A
  have restrictEval (χ : Banach.Character A) (a : A) :
      (e χ).val.val (Specs.IndexGeometry.AN10.Banach.inclusion A a) = χ.val a := by
    rw [← hr, e.symm_apply_apply]
  refine ⟨p, hp, ⟨e, he, hr⟩, ?_, ?_⟩
  · intro χ
    refine ⟨(e χ).val, ⟨(e χ).property, ?_⟩, ?_⟩
    · exact restrictEval χ
    · rintro ψ ⟨hne, hψ⟩
      have h : e.symm ⟨ψ, hne⟩ = χ :=
        Subtype.ext (LinearMap.ext fun a => (hr ⟨ψ, hne⟩ a).trans (hψ a))
      exact congrArg Subtype.val (e.symm_apply_eq.mp h)
  · obtain ⟨E, hE, _⟩ := DeletedCharacter.restriction _ p
    let F (a : A) : {f : C(Banach.Character (forcedUnitization A), ℂ) // f p = 0} :=
      ⟨⟨fun ψ => ψ.val (inclusion A a),
        (continuous_apply (inclusion A a)).comp continuous_induced_dom⟩, hp (inclusion A a)⟩
    refine ⟨fun a => (E (F a)).comp e.toCocompactMap, ?_⟩
    intro a χ
    change E (F a) (e χ) = χ.val a
    rw [hE]
    exact restrictEval χ a

end IndexGeometry.AN10.Gelfand
