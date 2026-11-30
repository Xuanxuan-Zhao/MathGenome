import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PresentedLawvereTheory
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.QuasiIdentityCounterexample

universe s u

namespace UniversalAlgebra.EquationsAndImplicationsSpec

open IdentitySemanticsSpec (contextualIdentityValue satisfiesContextualIdentityValue
  satisfiesIdentitiesValue)
open PresentedLawvereTheorySpec (Arrow ofTerms)
open QuasiIdentitySemanticsSpec (satisfiesQuasiIdentityValue)
open TermSyntaxSpec (evalValue)

def ContextualIdentityIffEvalEq : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (e : contextualIdentityValue S),
    satisfiesContextualIdentityValue M e ↔
      (fun a : Fin e.1 → A => evalValue M a e.2.1) = fun a => evalValue M a e.2.2

/-- Interpret the two arrows in the presentation for the background equations.
The equation being tested is arbitrary. -/
def ContextualIdentityPowerSemantics : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (E : Set (contextualIdentityValue S)),
    satisfiesIdentitiesValue M E →
    ∃ interpret : ∀ n, Arrow S E n 1 → (Fin n → A) → A,
      (∀ n (t : Term S (Fin n)) (a : Fin n → A),
        interpret n (ofTerms (fun _ => t)) a = evalValue M a t) ∧
      ∀ e : contextualIdentityValue S, satisfiesContextualIdentityValue M e ↔
        interpret e.1 (ofTerms (fun _ => e.2.1)) = interpret e.1 (ofTerms (fun _ => e.2.2))

def ZeroContextEvalEq : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (p q : Term S (Fin 0)),
    ((fun a : Fin 0 → A => evalValue M a p) = fun a => evalValue M a q) ↔
      evalValue M Fin.elim0 p = evalValue M Fin.elim0 q

def AddingEquationIdentifies : Prop :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)) (e : contextualIdentityValue S),
    ofTerms (E := insert e E) (fun _ : Fin 1 => e.2.1) = ofTerms (fun _ => e.2.2) ∧
    ∀ n (v : Fin e.1 → Term S (Fin n)),
      ofTerms (E := insert e E) (fun _ : Fin 1 => SubstitutionSpec.substValue v e.2.1) =
        ofTerms (fun _ => SubstitutionSpec.substValue v e.2.2)

def PremiseEqualizerType :=
  ∀ {S : Signature.{s}} {A : Type u} (q : QuasiIdentity S),
    Algebra S A → Set (Fin q.contextSize → A)

def premiseEqualizerValue : PremiseEqualizerType.{s, u} :=
  fun q M => {a | ∀ i : Fin q.premiseCount,
    evalValue M a (q.premises i).1 = evalValue M a (q.premises i).2}

def QuasiIdentityIffEqOn : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (q : QuasiIdentity S),
    satisfiesQuasiIdentityValue M q ↔
      Set.EqOn (fun a => evalValue M a q.conclusion.1) (fun a => evalValue M a q.conclusion.2)
        (premiseEqualizerValue q M)

def NoPremisesEqualizer : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (q : QuasiIdentity S) (M : Algebra S A),
    q.premiseCount = 0 → premiseEqualizerValue q M = Set.univ

def GroupSquareQuasiIdentityNotEquational : Prop :=
  ¬ ∃ E : Set (contextualIdentityValue GroupModuleSignatureSpec.groupSignatureValue.{s}),
    ∀ (G : Type u) [Group G],
      satisfiesIdentitiesValue (GroupModuleSignatureSpec.groupAlgebraValue.{u, s} G) E ↔
        satisfiesQuasiIdentityValue (GroupModuleSignatureSpec.groupAlgebraValue.{u, s} G)
          QuasiIdentityCounterexampleSpec.groupSquareQuasiIdentityValue

end UniversalAlgebra.EquationsAndImplicationsSpec
