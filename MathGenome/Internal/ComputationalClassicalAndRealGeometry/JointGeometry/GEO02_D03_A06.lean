import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Encoding
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.BinaryModel

open private forward_iff_reaches from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Encoding

/-- The encoder produces valid restricted instances on every input, including
inputs outside the language. -/
private theorem replacementReduction (L : Language) (hL : ExpSpace L) :
    ∃ f : Bits → Bits, PolyTimeComputable f ∧
      ∀ x, ∃ a : ReplacementInput, f x = encodeReplacement a ∧
        a.HasBoundedSides 5 ∧ (L x ↔ a.Accepts) := by
  obtain ⟨m, p, hm⟩ := hL
  obtain ⟨r, _, Q, finiteStates, compile, f, hf, _, hencode⟩ :=
    CounterEncoding.polynomialEncoding m p
  let (n : ℕ) : Fintype (Q n) := finiteStates n
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨a, hrep, hb, _, _, hcode, _, hrun⟩ := hencode x
  let P := compile x
  let level := r.eval x.length
  let E := Specs.JointGeometry.Amplifier.exponent level
  have hzero : CounterMachine.Spec.bounded (CounterMachine.Spec.initialConfig P) E := by
    simp [CounterMachine.Spec.bounded, CounterMachine.Spec.initialConfig]
  have haccept := CounterEncoding.renamingCorrect level P a hrep
  have hquery := CounterQueries.queryReachability P level
  have hforward := forward_iff_reaches P E _ (CounterMachine.Spec.acceptingConfig P) hzero
  have hcorrect := haccept.trans (hquery.trans (hforward.symm.trans (hrun L hm)))
  exact ⟨a, hcode, hb, hcorrect.symm⟩

theorem replacement_expSpaceHard : ExpSpaceHard replacementLanguage := by
  intro L hL
  obtain ⟨f, hf, h⟩ := replacementReduction L hL
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨a, hcode, _, haccept⟩ := h x
  rw [hcode, replacementLanguage_encode]
  exact haccept

theorem boundedReplacement_expSpaceHard : ExpSpaceHard (boundedReplacementLanguage 5) := by
  intro L hL
  obtain ⟨f, hf, h⟩ := replacementReduction L hL
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨a, hcode, hb, haccept⟩ := h x
  rw [hcode, boundedReplacementLanguage_encode]
  exact haccept.trans ⟨fun ha => ⟨hb, ha⟩, And.right⟩

end JointGeometry.BinaryModel
