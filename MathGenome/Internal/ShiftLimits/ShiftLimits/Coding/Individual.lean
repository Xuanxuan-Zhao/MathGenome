import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Individual
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCommonWeight
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Coding.Individual

open Filter MeasureTheory
open OrdinaryV89
open CodingBackgroundSpec CodingPropagationSpec CodingTableSpec
open IndividualSpec

universe u

theorem thirdCoupling : thirdCouplingStatement.{u} := CodingThird.thirdCoupling

theorem firstSecond : firstSecondStatement.{u} := CodingThird.firstSecond

theorem firstThird : firstThirdStatement.{u} := CodingThird.firstThird

open private third_properties third_consistency
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingThird

theorem thirdSharesRow : thirdSharesRowStatement.{u} := by
  intro κ hκ hκ₁ B hB E _ Ω mΩ P length O L hcode A d _
  have hlength := hcode.2.2.1.1
  have hsep := hlength.eventually (CodingFamilies.separation κ hκ hκ₁ B hB)
  have hd := hlength.eventually (eventually_ge_atTop d.val)
  filter_upwards [hsep, hd] with n hsep hd
  intro a v ν ξ p hξ
  have hv := (hsep a).2 (Sum.inr (Sum.inr A)) v.val v.property
  have hN : (length n).val ≤ (2 * (length n).val)^3 := by
    calc
      (length n).val ≤ 2 * (length n).val := by omega
      _ ≤ _ := Nat.le_self_pow (by decide) _
  have hcop : d.val.Coprime v.val.val :=
    (v.val.property.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt d.property (hd.trans_lt (hN.trans_lt hv)))).symm
  let μ := longMeasure (P := P) a (L n).T
  let _ : IsProbabilityMeasure μ := P.probability _
  obtain ⟨h₁₂, h₃₂, _, _, _⟩ := third_properties (μ := μ) hξ
  obtain ⟨_, _, hshare, _, _, _⟩ := third_consistency (L n) O a hκ d v.val hd hcop hξ
  refine ⟨h₁₂, h₃₂, ?_⟩
  let project := fun x : (Ω × Ω) × Ω => (x.1.1, x.2)
  have hproj : MeasurePreserving project ξ (ξ.map project) :=
    ⟨(measurable_fst.comp measurable_fst).prodMk measurable_snd, rfl⟩
  exact hproj.quasiMeasurePreserving.ae hshare

theorem individual : individualStatement.{u} := CodingIndividual.individual

theorem selected : selectedStatement.{u} := CodingIndividual.selected

theorem common : commonStatement.{u} := CodingCommonWeight.common

end ShiftLimits.Coding.Individual
