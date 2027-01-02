import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GenericPieces
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BinaryTransport

namespace PC2D1.FND06.D01_06
open FND05.SequenceTrees GenericPieces GroundCodes Projective MeasureTheory

local instance cantorPolish : PolishSpace Cantor := by constructor

def lineRegular (I : Ideal) (A : Set ℝ) : Prop :=
  match I with
  | .null => Binary.nullRegular volume A
  | .meager => Binary.regular IsMeagre A

/-- Each real parameter is a subset of omega in the ambient set universe.
The avoidance test evaluates lifted ground codes at the ambient graph. -/
def someGeneric (I : Ideal) : Prop :=
  ∀ r : ZFSet.{0}, r ⊆ ZFSet.omega → (generics I r).Nonempty

def almostAllGeneric (I : Ideal) : Prop :=
  ∀ r : ZFSet.{0}, r ⊆ ZFSet.omega → negligible I (generics I r)ᶜ

open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open ForceData ForceAtomic BorelForcing
abbrev world (r : ZFSet.{0}) := Constructible.relativeL Vmem Absolute.canonical r

namespace Expected
def forcingTest : Prop :=
  ∀ I (r : ZFSet.{0}), r ⊆ ZFSet.omega →
    ∃ o a : world r, leastInductive (rel (world r)) o ∧ Two (rel (world r)) a ∧
    ∃ B : Data (world r), Presentation (rel (world r)) o a I B ∧
      Cylinders (rel (world r)) o a I B ∧ Correspondence I (world r) o a B ∧
      ∀ x : Cantor, x ∈ generics I r ↔
        ∃! G, generic (world r) B.P.val B.R.val G ∧ Reads (world r) o a B G (graph x)

def transfer : Prop :=
  ∀ I, ((∀ A : Set ℝ, delta 2 A → lineRegular I A) ↔
        (∀ A : Set Cantor, delta 2 A → regular I A)) ∧
       ((∀ A : Set ℝ, sigma 2 A → lineRegular I A) ↔
        (∀ A : Set Cantor, sigma 2 A → regular I A))

def criteria : Prop :=
  ∀ I, ((∀ A : Set Cantor, delta 2 A → regular I A) ↔ someGeneric I) ∧
       ((∀ A : Set Cantor, sigma 2 A → regular I A) ↔ almostAllGeneric I) ∧
       ((∀ A : Set ℝ, delta 2 A → lineRegular I A) ↔ someGeneric I) ∧
       ((∀ A : Set ℝ, sigma 2 A → lineRegular I A) ↔ almostAllGeneric I)
end Expected
end PC2D1.FND06.D01_06
