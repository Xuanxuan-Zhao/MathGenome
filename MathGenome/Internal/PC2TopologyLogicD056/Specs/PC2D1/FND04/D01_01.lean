import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Kleene

namespace PC2D1.FND04.Programs
open Kleene PairData

/-- The step index is curried. A failed earlier step propagates. -/
def run (h u n : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (Part.some u)
    (fun i prev => prev.bind fun v => (app h i).bind fun e => app e v) n

namespace Spec

def abstraction : Prop := Kleene.Spec.abstraction ∧
  ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧
    (∀ e a b, app (s e a) b = app e (pairT a b)) ∧
    ∃ lam : ℕ → ℕ, Computable lam ∧ ∀ e a, app (lam e) a = Part.some (s e a)

def elementary : Prop :=
  (∀ f : ℕ → ℕ, Primrec f → ∃ e, ∀ x, app e x = Part.some (f x)) ∧
  ∃ l r p z s a m, (∀ x, app l x = Part.some (fstT x)) ∧
    (∀ x, app r x = Part.some (sndT x)) ∧
    (∀ x y, app p (pairT x y) = Part.some (pairT x y)) ∧
    (∀ x, app z x = Part.some 0) ∧ (∀ x, app s x = Part.some (x+1)) ∧
    (∀ x y, app a (pairT x y) = Part.some (x+y)) ∧
    (∀ x y, app m (pairT x y) = Part.some (x*y))

def composition : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧
  ∀ f g x, app (c f g) x = (app g x).bind (app f)

def pairing : Prop := ∃ p : ℕ → ℕ → ℕ, Computable₂ p ∧
  ∀ f g x, app (p f g) x =
    ((app f x).bind fun a => (app g x).bind fun b => Part.some (pairT a b))

def application : Prop := ∃ d : ℕ → ℕ → ℕ, Computable₂ d ∧
  ∀ f g x, app (d f g) x =
    ((app f x).bind fun a => (app g x).bind fun b => app a b)

def branching : Prop := ∃ c : ℕ × ℕ × ℕ → ℕ, Computable c ∧
  ∀ t f g x, app (c (t,f,g)) x =
    ((app t x).bind fun b => app (if b = 0 then f else g) x)

def iteration : Prop := ∃ it : ℕ → ℕ → ℕ, Computable₂ it ∧
  (∀ h u n, app (it h u) n = run h u n) ∧
  (∀ h u, run h u 0 = Part.some u) ∧
  (∀ h u i, run h u (i+1) =
    ((run h u i).bind fun v => (app h i).bind fun e => app e v)) ∧
  ∀ h u n, (∀ i < n, ∀ v ∈ run h u i, ∃ e ∈ app h i, (app e v).Dom) →
    (app (it h u) n).Dom

def combinators : Prop :=
  (∃ K k, Computable k ∧ (∀ a, app K a = Part.some (k a)) ∧
    ∀ a b, app (k a) b = Part.some a) ∧
  ∃ S s t, Computable s ∧ Computable₂ t ∧
    (∀ a, app S a = Part.some (s a)) ∧
    (∀ a b, app (s a) b = Part.some (t a b)) ∧
    ∀ a b c, app (t a b) c =
      ((app a c).bind fun f => (app b c).bind fun x => app f x)

def convergence : Prop := ∀ (p : Part ℕ) (f : ℕ → Part ℕ),
  (p.bind f).Dom ↔ ∃ x ∈ p, (f x).Dom

end Spec
end PC2D1.FND04.Programs
