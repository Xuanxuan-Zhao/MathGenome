import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.RelativeCofibrations
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRealization

noncomputable section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory Simplicial

universe u

namespace KTheoryFoundations.Waldhausen.FlagFirstTailSpec

open SConstructionSpec
open RelativeCofibrationSpec (IsRelativeStructure)
open TopologyModelSpec (bisimplicialDiagonal realization IsWeakEquivalence)

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

variable {C : Type u} [SmallCategory C]

/-- Include the first two vertices of the flag. -/
abbrev firstVertices (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom ⟨fun i => i.castLE (by omega), fun _ _ h => h⟩

/-- Include the tail, starting at vertex one. -/
abbrev tailVertices (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩

def firstFlagFunctor (W : WaldhausenStructure C) (n : ℕ) : S W (n + 1) ⥤ S W 1 :=
  restrict W (firstVertices n)

def tailFlagFunctor (W : WaldhausenStructure C) (n : ℕ) : S W (n + 1) ⥤ S W n :=
  restrict W (tailVertices n)

theorem restriction_zero (W : WaldhausenStructure C) {a b : SimplexCategory}
    (α : a ⟶ b) {U : WaldhausenStructure (S W b.len)} {V : WaldhausenStructure (S W a.len)}
    (hU : IsRelativeStructure W b.len U) (hV : IsRelativeStructure W a.len V) :
    (restrict W α).obj U.zero = V.zero := by
  rw [hU.1, hV.1]
  rfl

theorem evalOne_zero (W : WaldhausenStructure C) {Q : WaldhausenStructure (S W 1)}
    (hQ : IsRelativeStructure W 1 Q) : (evalOne W).obj Q.zero = W.zero := by
  rw [hQ.1]
  rfl

/-- The first-term projection on the actual diagonal double nerve. -/
def firstFlagMap (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W (n + 1))) (Q : WaldhausenStructure (S W 1))
    (hU : IsRelativeStructure W (n + 1) U) (hQ : IsRelativeStructure W 1 Q)
    (h : Exact U Q (firstFlagFunctor W n)) :
    bisimplicialDiagonal.obj (doubleNerve U) ⟶ bisimplicialDiagonal.obj (doubleNerve Q) :=
  bisimplicialDiagonal.map
    (exactDoubleNerve U Q (firstFlagFunctor W n) h (restriction_zero W (firstVertices n) hU hQ))

/-- The quotient tail projection on the same diagonal double nerve. -/
def tailFlagMap (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W (n + 1))) (T : WaldhausenStructure (S W n))
    (hU : IsRelativeStructure W (n + 1) U) (hT : IsRelativeStructure W n T)
    (h : Exact U T (tailFlagFunctor W n)) :
    bisimplicialDiagonal.obj (doubleNerve U) ⟶ bisimplicialDiagonal.obj (doubleNerve T) :=
  bisimplicialDiagonal.map
    (exactDoubleNerve U T (tailFlagFunctor W n) h (restriction_zero W (tailVertices n) hU hT))

/-- Strict evaluation at the `(0,1)` entry on the actual diagonal double nerve. -/
def evalOneMap (W : WaldhausenStructure C) (Q : WaldhausenStructure (S W 1))
    (hQ : IsRelativeStructure W 1 Q) (h : Exact Q W (evalOne W)) :
    bisimplicialDiagonal.obj (doubleNerve Q) ⟶ bisimplicialDiagonal.obj (doubleNerve W) :=
  bisimplicialDiagonal.map (exactDoubleNerve Q W (evalOne W) h (evalOne_zero W hQ))

/-- The joint comparison is given by the two actual restrictions, including for an empty tail. -/
def FirstTailWeakEquivalence : Prop :=
  ∀ {C : Type u} [SmallCategory C] (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W (n + 1))) (Q : WaldhausenStructure (S W 1))
    (T : WaldhausenStructure (S W n))
    (hU : IsRelativeStructure W (n + 1) U) (hQ : IsRelativeStructure W 1 Q)
    (hT : IsRelativeStructure W n T),
    ∃ (hFirst : Exact U Q (firstFlagFunctor W n)) (hTail : Exact U T (tailFlagFunctor W n)),
      IsWeakEquivalence (realization.map
        (lift (firstFlagMap W n U Q hU hQ hFirst) (tailFlagMap W n U T hU hT hTail))).hom

def EvalOneWeakEquivalence : Prop :=
  ∀ {C : Type u} [SmallCategory C] (W : WaldhausenStructure C)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q),
    ∃ h : Exact Q W (evalOne W), IsWeakEquivalence (realization.map (evalOneMap W Q hQ h)).hom

def firstFlagFunctorType := type_of% (@firstFlagFunctor)
def tailFlagFunctorType := type_of% (@tailFlagFunctor)
def firstFlagMapType := type_of% (@firstFlagMap)
def tailFlagMapType := type_of% (@tailFlagMap)
def evalOneMapType := type_of% (@evalOneMap)

end KTheoryFoundations.Waldhausen.FlagFirstTailSpec
