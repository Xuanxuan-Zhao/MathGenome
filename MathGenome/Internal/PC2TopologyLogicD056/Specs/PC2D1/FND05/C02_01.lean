import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EnumConversions

namespace PC2D1.FND05.C02_01
open Enumeration Register FND04 PairData EnumConversions
noncomputable section

def graph (f : ℕ → Part ℕ) : Set ℕ := {u | sndT u ∈ f (fstT u)}

def Computes (e : ℕ) (f : ℕ → ℕ) : Prop := ∀ x, phi e x = Part.some (f x)

def Characteristic (A : Set ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ x, (x ∈ A → b x = 1) ∧ (x ∉ A → b x = 0)

namespace Spec

def conversions : Prop :=
  domainToTest ∧ compileTest ∧ searchTest ∧ rangeToStream ∧ streamToDomain ∧ stages

def presentations : Prop := ∀ A : Set ℕ,
  (CE A ↔ ∃ f, Semidecides f A) ∧
  (CE A ↔ ∃ f : ℕ → Part ℕ, Partrec f ∧ {y | ∃ x, y ∈ f x} = A) ∧
  (CE A ↔ ∃ f, Enumerates f A) ∧
  (CE A ↔ ∃ r : PRScheme 2, (∀ x u, r.eval ![x,u] = 0 ∨ r.eval ![x,u] = 1) ∧
    {x | ∃ u, r.eval ![x,u] = 1} = A)

def totalRanges : Prop :=
  (∃ t : ℕ → ℕ, Computable t ∧ ∀ e, (W e).Nonempty →
    ∃ f, Computes (t e) f ∧ Set.range f = W e) ∧
  ∀ A : Set ℕ, CE A ∧ A.Nonempty ↔ ∃ f : ℕ → ℕ, Computable f ∧ Set.range f = A

def dovetail : Prop :=
  ∃ t : ℕ → ℕ, Computable t ∧ ∀ e x,
    ((phi (t e) x).Dom ↔ ∃ y, pairT x y ∈ W e) ∧
    ∀ y, y ∈ phi (t e) x → pairT x y ∈ W e

def graphs : Prop :=
  (∃ t : ℕ → ℕ, Computable t ∧ ∀ e, W (t e) = graph (phi e)) ∧
  (∃ t : ℕ → ℕ, Computable t ∧ ∀ e f, W e = graph f → phi (t e) = f) ∧
  ∀ f, Partrec f ↔ CE (graph f)

def decisions : Prop :=
  (∃ t : ℕ → ℕ → ℕ, Computable₂ t ∧ ∀ e d, W d = (W e)ᶜ →
    ∃ b, Computes (t e d) b ∧ Characteristic (W e) b) ∧
  (∃ t u : ℕ → ℕ, Computable t ∧ Computable u ∧ ∀ e b A,
    Computes e b → Characteristic A b → W (t e) = A ∧ W (u e) = Aᶜ) ∧
  ∀ A, DecidableSet A ↔ CE A ∧ CE Aᶜ

def operations : Prop :=
  (∃ t u : ℕ → ℕ → ℕ, Computable₂ t ∧ Computable₂ u ∧ ∀ d e f,
    Computes d f → W (t d e) = f ⁻¹' W e ∧ W (u d e) = f '' W e) ∧
  (∀ f : ℕ → ℕ, Computable f → ∀ A, CE A → CE (f ⁻¹' A)) ∧
  (∀ {n m : ℕ} (p : Fin m → Fin n), ∃ t : ℕ → ℕ, Computable t ∧
    ∀ e (R : (Fin n → ℕ) → Prop), W e = relationCode R →
      W (t e) = relationCode (fun y => ∃ x, R x ∧ x ∘ p = y)) ∧
  ∀ {n m : ℕ} (p : Fin m → Fin n) (R : (Fin n → ℕ) → Prop),
    CERelation R → CERelation (fun y => ∃ x, R x ∧ x ∘ p = y)

end Spec
end
end PC2D1.FND05.C02_01
