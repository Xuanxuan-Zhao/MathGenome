import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_07

universe u
namespace PC2D1.FND04.TActuals
open TCodes TInterpret.Internal C04_07.Internal JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection (D)

def Maps {M : Type u} (c : Alphabet M) (E : M → M → Prop) (R : Eval M)
    (one g d xs ys : M) : Prop :=
  (∃ G, ContextSet c R E one g G) ∧
  ∀ G, ContextSet c R E one g G → ∀ δ, E δ G → ∃ ρ,
    (∀ X, ContextSet c R E one d X → E ρ X) ∧
    ListValue c R E δ xs ρ ∧ ListValue c R E δ ys ρ ∧
    Matches c R E (c.repl c.nil xs) ρ δ ∧ Matches c R E (c.repl c.nil ys) ρ δ

namespace Expected

def mapsD : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ R : Eval M, Machine c R →
  Readable E R → Functional R → ∀ one, ∀ {α : Type} (g d xs ys : α),
  D E (fun s => Maps c E R one (s g) (s d) (s xs) (s ys))

def mapsNil : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ R : Eval M, Machine c R →
  Readable E R → Functional R → ∀ one, (∀ x, E x one ↔ x = c.nil) →
  ∀ g, (∃ G, ContextSet c R E one g G) → Maps c E R one g c.nil c.nil c.nil

def mapsCons : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ R : Eval M, Machine c R →
  Readable E R → Functional R → ∀ one, (∀ x, E x one ↔ x = c.nil) →
  ∀ g d xs ys A B x y, Maps c E R one g d xs ys →
  (∃ X, ContextSet c R E one d X ∧ Pointwise c E R X A A c.nil) →
  c.Accepted E (c.instanceOf A xs B) →
  (∃ G, ContextSet c R E one g G ∧ Pointwise c E R G x y (c.someC B)) →
  Maps c E R one g (c.p A d) (c.p x xs) (c.p y ys)

def specialization : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ R : Eval M, Machine c R →
  Readable E R → Functional R → ∀ one, (∀ x, E x one ↔ x = c.nil) →
  ∀ g d xs ys t a b u v, Maps c E R one g d xs ys →
  (∃ X, ContextSet c R E one d X ∧ Pointwise c E R X t t a) →
  c.Accepted E (c.specialize a xs b) →
  (∀ δ ρ z, ListValue c R E δ xs ρ → At c R t ρ z → At c R u δ z) →
  (∀ δ ρ z, ListValue c R E δ ys ρ → At c R t ρ z → At c R v δ z) →
  ∃ G, ContextSet c R E one g G ∧ Pointwise c E R G u v b

def instanceTransport : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ R : Eval M, Machine c R →
  Readable E R → Functional R → ∀ t xs v, c.Accepted E (c.instanceOf t xs v) →
  ∀ δ ρ z, ListValue c R E δ xs ρ → At c R t ρ z → At c R v δ z

end Expected
end PC2D1.FND04.TActuals
