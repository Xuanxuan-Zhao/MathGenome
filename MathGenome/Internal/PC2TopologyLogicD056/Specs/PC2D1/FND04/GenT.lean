import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TheoryT

namespace PC2D1.FND04.TheoryT.Expected

/-- FND04-C04-02, generation. Form records the raw annotations only.
The valid ambient context and all argument judgments are recovered. -/
def generationType : Prop :=
  ∀ {Γ : Ctx} {h : Head} {xs : List Arg} {t A B : Expr},
    Form h xs t (some A) → T (tm Γ t B) →
    T (.valid Γ) ∧ (∀ i : Fin xs.length, T (Arg.check Γ xs[i])) ∧
      T (tyEq Γ A B)

end PC2D1.FND04.TheoryT.Expected
