import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_04

/-! Exact verification of a supplied Gröbner basis and membership queries. -/

namespace Specs.GEO02.BasisCheck

open _root_.JointGeometry
open _root_.JointGeometry.Groebner (DivisionState)
open _root_.Specs.JointGeometry.Groebner
open Specs.GEO02.Division
open scoped BigOperators

universe u v

variable {n : ℕ} {K : Type u} [Field K] {m : MonomialOrder.{0,v} (Fin n)}
variable {E : EffectiveField K} {c : Comparison m}
local notation "S" => Stored E c.toStorageOrder
local notation "P" => MvPolynomial (Fin n) K

/-- The two matrices are indexed by the supplied lists. Each ordered pair
has a row of multipliers indexed by the candidate list. -/
structure Certificate (F G : List S) where
  candidateInInput : Fin G.length → Fin F.length → S
  inputInCandidate : Fin F.length → Fin G.length → S
  pairs : Fin G.length → Fin G.length → Fin G.length → S

noncomputable def linearCombination (H : List S) (q : Fin H.length → S) : P :=
  ∑ i, denote (q i) * denote (H.get i)

def ValidCertificate (F G : List S) (A : Certificate F G) : Prop :=
  (∀ i : Fin G.length, denote (G.get i) ≠ 0 ∧ m.leadingCoeff (denote (G.get i)) = 1) ∧
  (∀ i, denote (G.get i) = linearCombination F (A.candidateInInput i)) ∧
  (∀ i, denote (F.get i) = linearCombination G (A.inputInCandidate i)) ∧
  ∀ i j, let g := denote (G.get i)
         let h := denote (G.get j)
         criticalPolynomialValue m g h = linearCombination G (A.pairs i j) ∧
         ∀ k, let p := denote (A.pairs i j k) * denote (G.get k)
              p ≠ 0 → m.toSyn (m.degree p) < m.toSyn (m.degree g ⊔ m.degree h)

abbrev QueryResult (F : List S) := S × Option (Fin F.length → S)

def QueryCorrect (F G : List S) (f : S) (out : QueryResult F) : Prop :=
  let I : Ideal P := Ideal.span {p | p ∈ F.map denote}
  let H : List P := G.map denote
  (∃ (states : List (DivisionState P H.length)) (q : Fin H.length → P),
    isDivisionTraceValue m H (denote f) states q (denote out.1)) ∧
  (denote out.1 = 0 ↔ denote f ∈ I) ∧
  (out.2 = none ↔ denote out.1 ≠ 0) ∧
  ∀ q, out.2 = some q → denote f = linearCombination F q

variable (E c) in
/-- Both operations act on finite sparse representations. Query takes only
the fact that the executable checker accepted the supplied record. -/
structure Algorithms where
  check : (F G : List S) → Certificate F G → Bool
  query : (F G : List S) → (A : Certificate F G) → check F G A = true → S → QueryResult F
  check_exact : ∀ F G A, check F G A = true ↔ ValidCertificate F G A
  check_sound : ∀ F G A, check F G A = true →
    isGroebnerBasisValue m (Ideal.span {p | p ∈ F.map denote}) (G.map denote)
  certificate_complete : ∀ F G,
    (∀ g ∈ G, m.leadingCoeff (denote g) = 1) →
    isGroebnerBasisValue m (Ideal.span {p | p ∈ F.map denote}) (G.map denote) →
    ∃ A, check F G A = true
  query_correct : ∀ F G A h f, QueryCorrect F G f (query F G A h f)

def effectiveBasisCheck : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (E : EffectiveField K) (c : Comparison m), Nonempty (Algorithms E c)

end Specs.GEO02.BasisCheck
