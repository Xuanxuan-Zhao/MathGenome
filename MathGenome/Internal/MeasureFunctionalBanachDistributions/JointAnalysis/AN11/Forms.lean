import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Forms
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Tests

/-! Euclidean distributional forms for AN11-C02-08 and the local construction
in AN11-D01-04. These operations work in particular for any Hausdorff locally
convex complex coefficient space. -/
noncomputable section
namespace JointAnalysis.AN11
universe u

abbrev ArrayForm := @Expected.ArrayFormValue
abbrev coefficient := @Expected.coefficientValue
abbrev zeroDegree := @Expected.zeroDegreeValue
abbrev SmoothForm := @Expected.SmoothFormValue
abbrev ScalarForm := @Expected.ScalarFormValue
abbrev DistForm := @Expected.DistFormValue
abbrev coeffPartial := @Expected.coeffPartialValue
abbrev coeffMul := @Expected.coeffMulValue
abbrev exteriorD := @Expected.exteriorDValue
abbrev smoothWedge := @Expected.smoothWedgeValue

theorem aboveDimension : Expected.aboveDimension.{u} := by
  intro d k A _ _ h ω
  apply (Pi.basisFun ℂ (Fin d)).ext_alternating
  intro v hv
  have hkd : k ≤ d := by simpa using Fintype.card_le_of_injective v hv
  exact (Nat.not_le.mpr h hkd).elim

theorem coefficientExt : Expected.coefficientExt.{u} := by
  intro d k A _ _ ω η h
  exact (Pi.basisFun ℂ (Fin d)).ext_alternating fun v _ => h v

theorem exteriorD_coefficient : Expected.exteriorD_coefficient.{u} := by
  intro d k U E _ _ _ _ _ ω I
  unfold Expected.exteriorDValue Expected.coefficientValue
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  simp only [Module.Basis.constr_basis, LinearMap.compAlternatingMap_apply]
  rfl

end JointAnalysis.AN11
