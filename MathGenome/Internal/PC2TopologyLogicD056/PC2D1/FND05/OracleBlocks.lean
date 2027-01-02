import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OracleBlocks
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBReductions

namespace PC2D1.FND05.OracleBlocks
open Oracle FND04 FND04.PairData

/-- A uniform program can be used as a subroutine by passing its fixed
index and the input to the interpreter. This preserves the whole partial value. -/
theorem Uniform.generated {f : Family} (hf : Uniform f) : Generated f := by
  obtain ⟨e, he⟩ := hf
  have pack := Generated.pr (fun x => pairT e x) (Pair.pairT_pr.comp (.const e) Primrec.id)
  simpa only [Part.bind_some, Machine.left, Machine.right, he] using
    pack.bind generatedInterpreter

/-- The same family admits a relocatable block at any register. -/
theorem Uniform.block {f : Family} (hf : Uniform f) : Block f :=
  hf.generated.block

/-- Specialize the first coordinate without access to the oracle. -/
theorem Uniform.parameters {f : Family} (hf : Uniform f) :
    ∃ k : ℕ → ℕ, Primrec k ∧ ∀ d X x, phi (k d) X x = f X (pairT d x) :=
  blockParameters f hf.block

theorem basic : Spec.basic :=
  ⟨fun f hf => (Generated.pr f hf).uniform, Generated.ask.uniform⟩

theorem composition : Spec.composition := by
  intro f g hf hg
  exact ⟨(hf.generated.bind hg.generated).uniform, (hf.generated.pair hg.generated).uniform⟩

theorem recursion : Spec.recursion := by
  intro g h hg hh
  exact (generatedIteration g h hg.generated hh.generated).uniform

theorem minimization : Spec.minimization := by
  intro g hg
  exact (generatedSearch g hg.generated).uniform

theorem interpreter : Spec.interpreter := generatedInterpreter.uniform

theorem substitution : Spec.substitution := codeSubstitution

theorem sequences : Spec.sequences := graphConversions

end PC2D1.FND05.OracleBlocks
