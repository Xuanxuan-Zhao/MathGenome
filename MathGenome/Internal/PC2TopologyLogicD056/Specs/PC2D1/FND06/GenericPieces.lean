import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelWitness
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Projective
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli

universe u
namespace PC2D1.FND06.GenericPieces
open FND05.SequenceTrees GroundCodes ForceAtomic ForceData MeasureTheory
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open scoped symmDiff
local instance boolPolish : PolishSpace Bool :=
  (Continuous.isClosedEmbedding (continuous_of_discreteTopology (f := Bool.toNat))
    (by intro a b h; cases a <;> cases b <;> simp_all)).polishSpace

noncomputable def coin : Measure Cantor :=
  Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.bernoulliMeasure true false
    ⟨1/2, by constructor <;> norm_num⟩)

def negligible (I : Ideal) (S : Set Cantor) : Prop :=
  match I with
  | .null => coin S = 0
  | .meager => IsMeagre S

def regular (I : Ideal) (A : Set Cantor) :=
  ∃ B : Set Cantor, MeasurableSet B ∧ negligible I (A ∆ B)

def flip (s : Finset ℕ) (x : Cantor) : Cantor :=
  fun i => if i ∈ s then !(x i) else x i

def saturation (B : Set Cantor) := ⋃ s : Finset ℕ, flip s ⁻¹' B

def numeral : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (numeral n) (numeral n)

noncomputable def graph (x : Cantor) : ZFSet.{u} :=
  ZFSet.range (fun i => ZFSet.pair (numeral i) (numeral (x i).toNat))

def generics (I : Ideal) (r : ZFSet.{u}) : Set Cantor :=
  let W := Constructible.relativeL Vmem Absolute.canonical r
  {x | ∃ o a : W, leastInductive (rel W) o ∧ Two (rel W) a ∧
    BorelForcing.Avoids I W o a (graph x)}

namespace Expected
def pieces : Prop :=
  ∀ I A, (∀ B : Set Cantor, MeasurableSet B → ¬ negligible I B →
    ∃ C : Set Cantor, MeasurableSet C ∧ ¬ negligible I C ∧ C ⊆ B ∧ (C ⊆ A ∨ C ⊆ Aᶜ)) →
    regular I A

def flips : Prop :=
  ∀ I B, MeasurableSet B → ¬ negligible I B → negligible I (saturation B)ᶜ

def zeroOne : Prop :=
  ∀ B : Set Cantor, MeasurableSet B → (∀ s, flip s ⁻¹' B = B) →
    coin B = 0 ∨ coin B = 1

def delta : Prop :=
  ∀ I, (∀ r : ZFSet.{u}, r ⊆ ZFSet.omega → (generics I r).Nonempty) →
    ∀ A : Set Cantor, Projective.delta 2 A → regular I A

def sigma : Prop :=
  ∀ I, (∀ r : ZFSet.{u}, r ⊆ ZFSet.omega → negligible I (generics I r)ᶜ) →
    ∀ A : Set Cantor, Projective.sigma 2 A → regular I A
end Expected
end PC2D1.FND06.GenericPieces
