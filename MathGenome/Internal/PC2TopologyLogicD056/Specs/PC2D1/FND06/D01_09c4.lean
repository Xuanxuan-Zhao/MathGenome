import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c2
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ChangeBase

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
open PC2D1.FND06.ExtenderTruth PC2D1.FND06.DomainCopy
universe u v
namespace PC2D1.FND06.D01_09c4
noncomputable section
variable {M : Type u} (W : World M) {n m : ℕ}

/-- Least limit strictly above a record domain. -/
def PlusOmega (τ l : M) :=
  Domain W l ∧ W.r τ l ∧ ∀ t, Domain W t → W.r τ t → l = t ∨ W.r l t

def test (p : Fin n ↪ Fin m) (w : Fields M m) :=
  code W (nameCode W) (.lower p (.param (pack W w)) .delta Name.slot)

/-- Auxiliary external diagram property. It does not determine an internal collapse. -/
def Contains {X : Type v} (s : X → X → Prop) (y : X) (c : M) :=
  ∃ D, Diagram s W.r D ∧ ∃ x, D x c ∧ s x y

/-- Auxiliary property of two constant representatives. -/
def BelowImage {Q : Type v} {B : Base M Q} (F : Short B)
    (κ b : Q) (τ c : M) :=
  ∀ (ρ : ExtenderTruth.Rep B → Ordinal.{0}) (d : Q → Fn B) (j : Q → Ult F ρ),
    (∀ q i, value (d q) i = q) → (∀ q a, j q = name F ρ (d q,a)) →
    Contains W (edge F ρ) (j κ) τ ∧ Contains W (edge F ρ) (j b) c

def links {W : World M} (e : Over W) (ρ : ExtenderTruth.Rep e.B → Ordinal.{0}) (a C : M)
    (x : Ult e.E.toShort ρ) (y : M) :=
  ∃ (f : Fn e.B) (i : e.B.Lg), Within f a ∧ x = name e.E.toShort ρ (f,i) ∧
    Core.graphValue W.r C (W.pair f.val i.val) y

def predVal (W : World M) (e : Over W) (a C f : M) (i : e.B.Lg) (z : M) :=
  ∃ g, TypeRecords.Rep W e.B.κ a g ∧ ∃ j : e.B.Lg, seedMem W e g j f i ∧
    Core.graphValue W.r C (W.pair g j.val) z

def Cover (W : World M) (e : Over W) (a C x : M) :=
  W.r x a ∧ (∀ t, W.r t a → ∀ z, W.r z t → W.r z a) ∧
  ∀ f, TypeRecords.Rep W e.B.κ a f → ∀ i : e.B.Lg,
    (∃! b, Core.graphValue W.r C (W.pair f i.val) b) ∧
    ∀ b, Core.graphValue W.r C (W.pair f i.val) b → ∀ z, W.r z b ↔ predVal W e a C f i z

/-- A predecessor in the changed ultrapower is read through the shared
comparison and the supplying model's internal graph for the indicated field. -/
def Transported {X : Type v} (s : X → X → Prop) (e : Over W)
    (σ : ExtenderTruth.Rep e.B → Ordinal.{0}) (D : X → Ult e.E.toShort σ → Prop)
    (x : X) (u : Ult e.E.toShort σ) (field image member : M) :=
  ∃ a C, Cover W e a C field ∧ Diagram (edge e.E.toShort σ) W.r (links e σ a C) ∧
    links e σ a C u image ∧ ∃ z q, s z x ∧ D z q ∧ links e σ a C q member

/-- Transport both constant representatives through the common rank comparison.
The last clause fixes the comparison on all representatives over this rank. -/
def Changed (e : Over W) (a : Fields M n) (p : Fin n ↪ Fin m)
    (w : Fields M m) (y : Fields M n) :=
  Image W e a.dom y.dom ∧ Image W e a.body y.body ∧ Lower W p w y ∧
  ∀ {Q : Type v} {B : Base M Q} {F : Short B} {R : Q → M → Prop}
    (S : Shared F e.E.toShort R), Fragment B →
    ∀ V U, Tower B V → Tower e.B U → (∀ i, Segment B e.B R (V i) (U i)) →
    (∀ x, e.B.s x (U 0) ↔ inV W x a.dom) →
    ∃ b, R b a.body ∧
    ∀ (ρ : ExtenderTruth.Rep B → Ordinal.{0}) (σ : ExtenderTruth.Rep e.B → Ordinal.{0})
      (d : Q → Fn B) (g : M → Fn e.B) (j : Q → Ult F ρ) (k : M → Ult e.E.toShort σ),
      (∀ q i, value (d q) i = q) → (∀ q i, j q = name F ρ (d q,i)) →
      (∀ q i, value (g q) i = q) → (∀ q i, k q = name e.E.toShort σ (g q,i)) →
      ∃ D, Diagram (edge F ρ) (edge e.E.toShort σ) D ∧
        D (j B.cut) (k a.dom) ∧ D (j b) (k a.body) ∧
        Transported W (edge F ρ) e σ D (j B.cut) (k a.dom) a.dom y.dom w.dom ∧
        Transported W (edge F ρ) e σ D (j b) (k a.body) a.body y.body (test W p w) ∧
        ∀ (f : Fn B) (h : Fn e.B), Within f (V 1) →
          (∀ i, R (value f i) (value h (S.k i))) →
          ∀ i, D (name F ρ (f,i)) (name e.E.toShort σ (h,S.l i))

def Expected.oneStep : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A : {A // Hierarchy W A}, ∀ δ {n m : ℕ} (p : Fin n ↪ Fin m)
      (w : Fields M m) (a : Fields M n), Elastic W a → Exceeds W A δ p w a →
      W.r w.dom δ → ∀ b, W.r b δ →
    ∃ l, PlusOmega W w.dom l ∧ ∃ e : Over W,
      inV W e.E.graph δ ∧ e.B.κ = a.dom ∧ W.r b e.B.support ∧ W.r l e.B.support ∧
      Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
      ∃ y : Fields M n, Image W e a.dom y.dom ∧ Image W e a.body y.body ∧
        (W.r l y.dom ∨ l = y.dom) ∧ Lower W p w y ∧
        Stretch W e l a (pr W l y) ∧ test W p w ∈ pr W l y ∧
        Changed.{u,v} W e a p w y
end
end PC2D1.FND06.D01_09c4
