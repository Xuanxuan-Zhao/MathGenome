import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language
universe u v
namespace JointFoundations.FND03.Craig
variable {K : Language.{u,v}} {α : Type*}

def termSymbols : K.Term α → Set K.Symbols
  | .var _ => ∅
  | .func f ts => insert (.inl ⟨_, f⟩) (⋃ i, termSymbols (ts i))

def symbols : ∀ {n}, K.BoundedFormula α n → Set K.Symbols
  | _, .falsum => ∅
  | _, .equal t s => termSymbols t ∪ termSymbols s
  | _, .rel r ts => insert (.inr ⟨_, r⟩) (⋃ i, termSymbols (ts i))
  | _, .imp p q => symbols p ∪ symbols q
  | _, .all p => symbols p

def restrict (S : Set K.Symbols) : Language.{u,v} where
  Functions n := {f : K.Functions n // Sum.inl ⟨n, f⟩ ∈ S}
  Relations n := {r : K.Relations n // Sum.inr ⟨n, r⟩ ∈ S}

def inclusion (S : Set K.Symbols) : restrict S →ᴸ K where
  onFunction := fun _ f => f.val
  onRelation := fun _ r => r.val

end JointFoundations.FND03.Craig

open JointFoundations.FND03.Craig
namespace Specs.JointFoundations.FND03

def craig_type : Prop :=
  ∀ {K : Language.{u,v}} (φ ψ : K.Sentence), ({φ} : K.Theory) ⊨ᵇ ψ →
    ∃ θ : (restrict (symbols φ ∩ symbols ψ)).Sentence,
      ({φ} : K.Theory) ⊨ᵇ (inclusion (symbols φ ∩ symbols ψ)).onSentence θ ∧
      ({(inclusion (symbols φ ∩ symbols ψ)).onSentence θ} : K.Theory) ⊨ᵇ ψ

end Specs.JointFoundations.FND03
