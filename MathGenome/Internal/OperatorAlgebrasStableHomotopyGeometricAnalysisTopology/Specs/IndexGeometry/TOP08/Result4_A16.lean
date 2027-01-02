import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WallIdentity
import Mathlib.GroupTheory.Commutator.Basic

noncomputable section
namespace IndexGeometry.TOP08.Unitary
open Quadratic KTheoryFoundations
open scoped Matrix
universe u

abbrev Odd (G : Type u) [Group G] (k : ℕ) := Additive (SU G k ⧸ RU G k)

namespace OddSpec
abbrev OddType := ∀ (G : Type u) [Group G], ℕ → Type u

def derived : Prop := ∀ (G : Type u) [Group G] (k : ℕ),
  commutator (SU G k) ≤ RU G k

def normal : Prop := ∀ (G : Type u) [Group G] (k : ℕ), (RU G k).Normal

def abelian : Prop := ∀ (G : Type u) [Group G] (k : ℕ) [h : (RU G k).Normal],
  IsMulCommutative (SU G k ⧸ RU G k)

variable {G : Type u} [Group G] {k n m : ℕ}

def join (x : Columns G (n+n)) (y : Columns G (m+m)) :=
  Fin.append (Fin.append (x ∘ Fin.castAdd n) (y ∘ Fin.castAdd m))
    (Fin.append (x ∘ Fin.natAdd n) (y ∘ Fin.natAdd m))

def IsSum (A : finiteSU G k n) (B : finiteSU G k m) (C : finiteSU G k (n+m)) :=
  ∀ x y, C.val.val *ᵥ join x y = join (A.val.val *ᵥ x) (B.val.val *ᵥ y)

def cls (A : finiteSU G k n) : Odd G k :=
  Additive.ofMul (QuotientGroup.mk (toSU A))

def addition : Prop := ∀ {G : Type u} [Group G] {k n m : ℕ} [h : (RU G k).Normal]
    (A : finiteSU G k n) (B : finiteSU G k m),
    (∃ C, IsSum A B C) ∧ ∀ C, IsSum A B C → cls C = cls A + cls B

/-- Coordinates in the quotient by the meridians. -/
def relative (L : Fin m → Columns G (m+m)) : Prop :=
  ∃ P : FiniteGL (Lambda G) m, Simple P ∧ ∀ i j, L j (Fin.natAdd m i) = P.val i j

def complement : Prop := ∀ {G : Type u} [Group G] {k n m : ℕ}
    (A : finiteSU G k n) (L : Fin m → Columns G (m+m)),
    BasedLagrangian (hyperbolic G k m) L → relative L →
    (∃ B : finiteSU G k m, SameLagrangianBasis L (formation B).2) ∧
    ∀ (B : finiteSU G k m), SameLagrangianBasis L (formation B).2 →
      ∀ C, IsSum A B C → cls C = cls A

end OddSpec
end IndexGeometry.TOP08.Unitary
