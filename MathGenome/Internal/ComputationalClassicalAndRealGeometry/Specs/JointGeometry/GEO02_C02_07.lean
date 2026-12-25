import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_07_Reduced
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_07_Check

namespace Specs.JointGeometry.Groebner

open MvPolynomial Specs.GEO02.Division Specs.GEO02.BasisCheck
open _root_.JointGeometry (EffectiveField)
open _root_.JointGeometry.Groebner (DivisionState)

universe u v

/-- Existence and uniqueness up to permutation, with the intrinsic minimal leaders. -/
def canonicalReducedBasis : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)),
    ∃ H : List (MvPolynomial (Fin n) K),
      isReducedGroebnerBasisValue m I H ∧
      (∀ G, isReducedGroebnerBasisValue m I G → G.Perm H) ∧
      (∀ a, (∃ h ∈ H, m.degree h = a) ↔
        Minimal (fun b => monomial b (1 : K) ∈ initialIdealValue m I) a) ∧
      (I = ⊥ → H = [])

variable {n : ℕ} {K : Type u} [Field K]
variable {m : MonomialOrder.{0,v} (Fin n)} (E : EffectiveField K) (c : Comparison m)

local notation "S" => Stored E c.toStorageOrder
local notation "P" => MvPolynomial (Fin n) K

/-- Construction by the certified pair queue and ordered tail division, together
with the finite checks for a supplied basis and for its reducedness. -/
structure ReducedBasisAlgorithms where
  construct : (F : List S) → StoredPairQueue m E c F.length × List S
  construct_correct : ∀ F,
    let (queue, H) := construct F
    let G := queue.entries.map denote
    let I : Ideal P := Ideal.span {p | p ∈ F.map denote}
    Relation.ReflTransGen (divisionQueueStep m) (initialPairQueueValue m (F.map denote))
      (queue.denote (F := F)) ∧
    finishedPairQueue m (queue.denote (F := F)) ∧
    isReducedGroebnerBasisValue m I (H.map denote) ∧
    ∀ h ∈ H.map denote, ∃ g ∈ G,
      Minimal (fun a => monomial a (1 : K) ∈ initialIdealValue m I) (m.degree g) ∧
      ∃ (states : List (DivisionState P G.length)) (q : Fin G.length → P) (r : P),
        isDivisionTraceValue m G (g - leadingMonomialValue m g) states q r ∧
        h = leadingMonomialValue m g + r
  basisCheck : Algorithms E c
  checkReduced : List S → Bool
  checkReduced_exact : ∀ (I : Ideal P) (H : List S), isGroebnerBasisValue m I (H.map denote) →
    (checkReduced H = true ↔ isReducedGroebnerBasisValue m I (H.map denote))

def effectiveReducedBasis : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (E : EffectiveField K) (c : Comparison m), Nonempty (ReducedBasisAlgorithms E c)

end Specs.JointGeometry.Groebner
