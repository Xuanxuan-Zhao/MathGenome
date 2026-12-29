import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein

open CategoryTheory Opposite
namespace FourVolumes.AN05.Expected

/-- Restriction along the closed immersion, with the full structure sheaves. -/
def closedExtension : Prop :=
  ∀ {X Y : TopCat.{0}} {A : ComplexSpace X} {B : ComplexSpace Y},
    IsStein A → ∀ i : HolomorphicMorphism B A, ClosedImmersion i →
      ∀ t : GlobalHolomorphic B, ∃ s : GlobalHolomorphic A,
        i.pull.hom.app (op ⊤) s = t

/-- A quotient is specified by a morphism surjective on stalks. -/
def quotientExtension : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    ∀ {F G : Modules A.ring} (q : F ⟶ G), coherent F → coherent G → modEpi q →
      ∀ t : Sections G ⊤, ∃ s : Sections F ⊤, q.val.app (op ⊤) s = t

end FourVolumes.AN05.Expected
