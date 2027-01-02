import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Alpha

namespace PC2D1.FND04.Binding.SubstExpected
universe u v

def congruence : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S]
    (t r : Raw S L) (σ τ : Assignment S L), t.Alpha r →
    (∀ x, t.pointers.FV x → (σ.value x).Alpha (τ.value x)) →
    (t.subst σ).Alpha (r.subst τ)

def sorted : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S]
    (t : Raw S L) (σ : Assignment S L), (t.subst σ).sort = t.sort

def free : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S]
    (t : Raw S L) (σ : Assignment S L) (y : Var S),
    (t.subst σ).pointers.FV y ↔ ∃ x, t.pointers.FV x ∧ (σ.value x).pointers.FV y

def identity : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S]
    (t : Raw S L), (t.subst .identity).Alpha t

def composition : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S]
    (σ τ : Assignment S L), ∃ ρ : Assignment S L,
    (∀ x, ρ.value x = (σ.value x).subst τ) ∧
    ∀ t : Raw S L, ((t.subst σ).subst τ).Alpha (t.subst ρ)

/-- Redundant keys do not count towards support or free range. -/
def singleton : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S]
    (t N : Raw S L) (σ : Assignment S L) (x : Var S) (h : N.sort = x.1),
    (σ.value x).Alpha (.var x) →
    (∀ y, ¬ (σ.value y).Alpha (.var y) → ¬ (σ.value y).pointers.FV x) →
    ∃ h' : (N.subst σ).sort = x.1,
      ((t.subst (.single x N h)).subst σ).Alpha
        ((t.subst σ).subst (.single x (N.subst σ) h'))

/-- A single binder scopes over the body only. Both children may be
arbitrary trees, and the binder may have any sort. -/
def annotationBody : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S]
    (s : S) (l : L) (x : Var S) (A B : Raw S L) (σ : Assignment S L),
    let mask := fun (i : Fin 2) (_ : Fin 1) => i.val == 1
    let t := Raw.node s l (fun _ => x) mask (fun i => if i.val = 0 then A else B)
    (t.subst σ).pointers = Ptr.node s l (fun _ => x.1) mask
      (fun i => if i.val = 0 then A.pointers.subst σ else (B.erase [x]).subst σ)

end PC2D1.FND04.Binding.SubstExpected
