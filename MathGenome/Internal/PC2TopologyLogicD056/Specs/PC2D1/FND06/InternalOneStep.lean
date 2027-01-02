import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalRecordTests
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c4

open JointFoundations.FND02
namespace PC2D1.FND06.InternalOneStep
open PreExtender TypeRecords ExtenderTruth DomainCopy D01_09c4 InternalRecordTests
universe u v

/-- Compare the two field constants and lift both witnesses of the lower test. -/
def Changed {M : Type u} (W : World M) (e : Over W) (κ b K y τ c : M) : Prop :=
  ∀ {Q : Type v} {B : Base M Q} {F : Short B} {R : Q → M → Prop}
    (S : Shared F e.E.toShort R), Fragment B →
    ∀ V U, Tower B V → Tower e.B U → (∀ i, Segment B e.B R (V i) (U i)) →
    (∀ x, e.B.s x (U 0) ↔ inV W x κ) →
    ∃ b₀, R b₀ b ∧
    ∀ (ρ : ExtenderTruth.Rep B → Ordinal.{0}) (σ : ExtenderTruth.Rep e.B → Ordinal.{0})
      (d : Q → Fn B) (g : M → Fn e.B) (j : Q → Ult F ρ) (k : M → Ult e.E.toShort σ),
      (∀ q i, value (d q) i = q) → (∀ q i, j q = name F ρ (d q,i)) →
      (∀ q i, value (g q) i = q) → (∀ q i, k q = name e.E.toShort σ (g q,i)) →
      ∃ D, Diagram (edge F ρ) (edge e.E.toShort σ) D ∧
        D (j B.cut) (k κ) ∧ D (j b₀) (k b) ∧
        Transported W (edge F ρ) e σ D (j B.cut) (k κ) κ K τ ∧
        Transported W (edge F ρ) e σ D (j b₀) (k b) b y c ∧
        ∀ (f : Fn B) (h : Fn e.B), Within f (V 1) →
          (∀ i, R (value f i) (value h (S.k i))) →
          ∀ i, D (name F ρ (f,i)) (name e.E.toShort σ (h,S.l i))

/-- Uniform in the hierarchy, in particular for the hierarchy of D01_09e1.Defined. -/
def Expected.oneStep : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A : {A // Hierarchy W A}, ∀ δ n m p τ d κ b,
    Internal.Elastic W n b → Internal.Exceeds W A δ n m p τ d κ b →
    W.r τ δ → ∀ a, W.r a δ →
    ∃ l, PlusOmega W τ l ∧ inV W (Internal.pack W n κ b) l ∧
    ∃ e : Over W, inV W e.E.graph δ ∧ e.B.κ = κ ∧ W.r a e.B.support ∧
      W.r l e.B.support ∧ Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
    ∃ k y, Image W e κ k ∧ Image W e b y ∧ (W.r l k ∨ l = k) ∧
      Internal.Lower W n m p τ d k y ∧
    ∃ s, Internal.Record W n l s ∧ {c | W.r c s} = Internal.pr W l n k y ∧
      Internal.Stretch W e l n κ b {c | W.r c s} ∧ Internal.Lower W n m p τ d l s ∧
    ∃ t, Internal.labels W n t ∧ W.r (lowerCode W n m p τ d t) y ∧
      W.r (lowerCode W n m p τ d t) s ∧
      Changed.{u,v} W e κ b k y τ (lowerCode W n m p τ d t)

end PC2D1.FND06.InternalOneStep
