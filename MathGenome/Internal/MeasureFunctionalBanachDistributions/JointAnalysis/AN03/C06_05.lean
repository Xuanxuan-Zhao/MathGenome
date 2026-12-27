import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C06_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.FiniteRadonDual
import MathGenome.Internal.RealAnalysis.D11.Ch19.PositiveRieszMarkov
import MathGenome.Internal.RealAnalysis.D11.Ch19.FinitePositiveCzero

open MeasureTheory D11.Ch19
open scoped CompactlySupported ZeroAtInfty
open Specs.D11.Ch19.FinitePositiveCzero (ExtendsIntegral)

universe u
namespace JointAnalysis.AN03.C06_05

theorem representation : Specs.JointAnalysis.AN03.C06_05.representation.{u} :=
  @PositiveRieszMarkov.real_representation.{u}

theorem extension : Specs.JointAnalysis.AN03.C06_05.extension.{u} := by
  intro X _ _ _ I μ hμ extendsI
  have agree (L : C₀(X, ℝ) →L[ℝ] ℝ) : extendsI L ↔ ExtendsIntegral μ L := by
    constructor
    · intro h f
      exact (h f).trans (hμ.2 f).choose_spec
    · intro h f
      exact (h f).trans (hμ.2 f).choose_spec.symm
  have identify (L : C₀(X, ℝ) →L[ℝ] ℝ) (hL : extendsI L) :=
    FinitePositiveCzero.extension_identification ℝ μ hμ.1 L ((agree L).mp hL)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    exact (identify L hL).1
  · intro hfin
    obtain ⟨L, hL, _⟩ := (FinitePositiveCzero.bounded_extension_iff ℝ μ hμ.1).mpr hfin
    exact ⟨L, (agree L).mpr hL⟩
  · intro L M hL hM
    exact FinitePositiveCzero.extension_unique ℝ μ L M ((agree L).mp hL) ((agree M).mp hM)
  · intro L hL
    obtain ⟨_, hp, hint, hn, _⟩ := identify L hL
    exact ⟨hn, fun f hf => (hp f (fun x => ⟨hf x, rfl⟩)).1, fun f => (hint f).2⟩

private theorem restrict_bijective {A B : Type*} (P : A → Prop) (T : A → B)
    (h : ∀ b, ∃! a, P a ∧ T a = b) :
    Function.Bijective (fun a : {a // P a} => T a.val) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro b
  obtain ⟨a, ⟨ha, he⟩, hu⟩ := h b
  exact ⟨⟨a, ha⟩, he, fun c hc => Subtype.ext (hu c.val ⟨c.property, hc⟩)⟩

theorem signed_pairing : Specs.JointAnalysis.AN03.C06_05.signed_pairing.{u} := by
  intro X _ _ _
  obtain ⟨T, happly, hnorm, hrepr⟩ := FiniteRadonDual.real_duality X
  exact ⟨fun ν => T ν.val, restrict_bijective _ T hrepr,
    fun ν => hnorm ν.val ν.property, fun ν _ => happly ν⟩

theorem complex_pairing : Specs.JointAnalysis.AN03.C06_05.complex_pairing.{u} := by
  intro X _ _ _
  obtain ⟨T, happly, hnorm, hrepr⟩ := FiniteRadonDual.complex_duality X
  exact ⟨fun ν => T ν.val, restrict_bijective _ T hrepr,
    fun ν => hnorm ν.val ν.property, fun ν _ => happly ν⟩

end JointAnalysis.AN03.C06_05
