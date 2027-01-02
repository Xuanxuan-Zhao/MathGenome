import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Bernstein

namespace PC2D1.FND06.Bernstein
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible CountableLevels
universe u
namespace History
open Test
structure Forms where
  realF : Form (Fin 1)
  goodF : Form (Fin 1)
  pathF : Form (Fin 2)
  orderF : Form (Fin 3)

def Quantifiers : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
    {V : Fin 7 → M → M → Prop} {s : ℕ → M} {w : ℕ},
    modelsZF E → leastInductive E o → s w = o → ∀ p,
    (holds E o V s (someNat w p) ↔ ∃ k, E k o ∧ holds E o V (push s k) p) ∧
    (holds E o V s (allNat w p) ↔ ∀ k, E k o → holds E o V (push s k) p)

def Compiler : Prop :=
  ∀ (n : ℕ) (φ : Form (Fin n)) (regs : Fin n → ℕ) (w : ℕ),
  ∃ t : Test, ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o d m e : M}
    [Nonempty ↥({z | E z m} : Set M)] {V : Fin 7 → M → M → Prop} {s : ℕ → M},
    modelsZF E → leastInductive E o → Diagram E o d m e → V 2 = graphValue E d →
    s w = o → ∀ z : Fin n → ↥({z | E z m} : Set M), (∀ k, graphValue E e (s (regs k)) (z k).val) →
    (holds E o V s t ↔ Core.satisfies (sub E {z | E z m}) φ z)

structure World (A : Forms) (M : Type u) [Nonempty M] where
  E : M → M → Prop
  o : M
  d : M
  m : M
  e : M
  f : M
  g : M
  r : M
  x : M
  i : M
  j : M
  R : M → M → Prop
  H : modelsZF E
  ho : leastInductive E o
  diag : Diagram E o d m e
  bd : Binary E o d
  bf : Binary E o f
  bg : Binary E o g
  ir : graphValue E e i r
  jx : graphValue E e j x
  dr : setIncl E r o
  dx : setIncl E x o
  atoms : ∀ [Nonempty ↥({z | E z m} : Set M)],
    let J := sub E {z | E z m}
    (∀ u, Core.satisfies J A.realF ![u] ↔ setIncl E u.val o) ∧
    (∀ u : ↥({z | E z m} : Set M), setIncl E u.val o → (Core.satisfies J A.goodF ![u] ↔ Good E o u.val)) ∧
    (∀ u v : ↥({z | E z m} : Set M), setIncl E u.val o → setIncl E v.val o →
      (Core.satisfies J A.pathF ![u,v] ↔ Path E o u.val v.val)) ∧
    (∀ a u v : ↥({z | E z m} : Set M), a.val = r → setIncl E u.val o → setIncl E v.val o →
      (Core.satisfies J A.orderF ![a,u,v] ↔ R u.val v.val))

def Expected : Prop :=
  Quantifiers.{u} → Compiler.{u} → ∀ A : Forms, ∃ body : Bool → Test,
    ∀ {M : Type u} [Nonempty M] (W : World A M) (b : Bool) (a y : M),
    holds W.E W.o (oracles W.E W.r W.x W.d W.f W.g a y) (init W.o W.i W.j) (body b) ↔
      Decoded W.E W.o W.m W.e W.R b W.x W.f W.g
end History
end PC2D1.FND06.Bernstein
