import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FailingStrongCaps

/-! The joined-instance and separated-block witnesses in the proof of V212. -/

namespace TopicsUA.CSP.PinAndCrucialTableWitnessSpec

open UniversalAlgebra
open Strong.StepsSpec
open OperationIdentitiesSpec (signature)
open FailingStrongCapsSpec (Meets Subdirect binaryProjection duplicateParent)

universe u v

variable {V : Type v} {D : V → Type u} {n : ℕ}
variable {A : ∀ j, Algebra (signature n) (D j)}

/-- Lower just one coordinate of a domain vector. -/
noncomputable def lower (U : ∀ j, Set (D j)) (z : V) (B : Set (D z)) :
    ∀ j, Set (D j) := by
  classical
  exact Function.update U z B

/-- The primed copy, with the fresh coordinate `none` in place of `x'` in table
`k` alone, and with the least strict saturated extension on `(x', u)`. -/
noncomputable def theta (I : TableInstance D) (k : I.Index) (x : (I.table k).scope)
    (ω : Congruence (A x.val)) : Set (∀ j : Option V, D (duplicateParent x.val j)) := by
  classical
  exact {a | (∀ l : I.Index, l ≠ k → (I.table l).holdsSpec (fun j => a (some j))) ∧
    (I.table k).holdsSpec (Function.update (fun j => a (some j)) x.val (a none)) ∧
    (a (some x.val), a none) ∈ leastExtension ω}

/-- The primed copy and a disjoint original copy, joined by `ω(x,u)`. -/
def joinedParent (x : V) : Option V ⊕ V → V :=
  Sum.elim (duplicateParent x) id

noncomputable def joined (I : TableInstance D) (k : I.Index) (x : (I.table k).scope)
    (ω : Congruence (A x.val)) : Set (∀ j : Option V ⊕ V, D (joinedParent x.val j)) :=
  {a | (fun j => a (.inl j)) ∈ theta I k x ω ∧
    (fun j => a (.inr j)) ∈ I.solutionsSpec ∧
    ω (a (.inr x.val)) (a (.inl none))}

def thetaCaps (x : V) (C : ∀ j, Set (D j)) (E : Set (D x)) :
    ∀ j : Option V, Set (D (duplicateParent x j))
  | none => E
  | some j => C j

def joinedCaps (x : V) (C W : ∀ j, Set (D j)) :
    ∀ j : Option V ⊕ V, Set (D (joinedParent x j))
  | .inl j => thetaCaps x C Set.univ j
  | .inr j => W j

/-- The projection of the joined solutions with the indicated caps onto `u`. -/
def joinedValues (I : TableInstance D) (k : I.Index) (x : (I.table k).scope)
    (ω : Congruence (A x.val)) (C W : ∀ j, Set (D j)) : Set (D x.val) :=
  {b | ∃ a ∈ joined I k x ω, (∀ j, a j ∈ joinedCaps x.val C W j) ∧ a (.inl none) = b}

inductive StepKind
  | BA | C | S | D | L | PC | multiple (t : DividingType)

def stepKind {X : Type u} {M : Algebra (signature n) X} : StepType M → StepKind
  | .BA => .BA
  | .C => .C
  | .S => .S
  | .D _ => .D
  | .L _ => .L
  | .PC _ => .PC
  | .multiple t => .multiple t

def HasPinBridge (I : TableInstance D) {z y : V}
    (T : StepType (A z)) (Lstep : StepType (A y)) : Prop :=
  ∀ ξ ν, dividingCongruence T = some ξ → dividingCongruence Lstep = some ν →
    ∃ Q, Bridges.Spec.IsBridge ξ ν Q ∧
      binaryProjection I.solutionsSpec z y ⊆ Bridges.Spec.diagonal Q

/-- One choice of the lowered coordinate, lower cap and strong row block works in
both branches of V212. All caps and congruences refer to the original ambient algebras. -/
def pinAndCrucialTableWitness : Prop :=
  ∀ {V : Type v} [Finite V] {D : V → Type u} [∀ j, Finite (D j)] [∀ j, Nonempty (D j)]
    {n : ℕ} (I : TableInstance D) (A : ∀ j, Algebra (signature n) (D j))
    (k : I.Index) (U : ∀ j, Set (D j)) (z : V) (B : Set (D z)) (T : StepType (A z)),
    I.CompatibleSpec A → I.SubdirectSolutionsSpec →
    (∀ j, isStrong (A j) () (U j)) → Meets I.solutionsSpec U →
    (∀ t, T ≠ .multiple t) → isStep () T B (U z) →
    let Vcap := lower U z B
    CrucialInstanceSpec.crucialTable I A Vcap k →
    (I.table k).rows ≠ Set.univ →
    (∀ j : (I.table k).scope, (I.table k).RectangularAtSpec j) →
    (∀ j : (I.table k).scope, ∃ σ, CrucialInstanceSpec.isRowCongruence (I.table k) A j σ ∧
      Bridges.Spec.IsIrreducible σ) →
    ∀ (x : (I.table k).scope) (ω : Congruence (A x.val)),
      CrucialInstanceSpec.isRowCongruence (I.table k) A x ω →
      Meets (theta I k x ω) (thetaCaps x.val Vcap Set.univ) ∧
      Subdirect (theta I k x ω) ∧ Subdirect (joined I k x ω) ∧
      ∃ (W : ∀ j, Set (D j)) (y : V) (G : Set (D y)) (Lstep : StepType (A y))
        (q : Quotient ω.toSetoid),
      let Wminus := lower W y G
      let E := ω.quotientMap ⁻¹' {q}
      (∀ j, isStrong (A j) () (W j)) ∧
      (∀ j, isStrongIn (A j) () (U j) (W j)) ∧
      Meets (joined I k x ω) (joinedCaps x.val Vcap W) ∧
      (∀ L : ∀ j, Set (D j),
        (∀ j, isStrong (A j) () (L j)) →
        (∀ j, isStrongIn (A j) () (U j) (L j)) → L ≤ W →
        Meets (joined I k x ω) (joinedCaps x.val Vcap L) → L = W) ∧
      isStep () Lstep G (W y) ∧
      (W ≠ U → W y ≠ U y ∧ isStrongIn (A y) () (U y) G) ∧
      (W = U → y = z ∧ HEq G B ∧ HEq Lstep T) ∧
      (∀ j, isStrong (A j) () (Wminus j)) ∧
      (∀ j, Vcap j ⊆ Wminus j) ∧
      ¬ Meets (joined I k x ω) (joinedCaps x.val Vcap Wminus) ∧
      stepKind T = stepKind Lstep ∧ HasPinBridge I T Lstep ∧
      (joinedValues I k x ω Vcap W).Nonempty ∧
      isStrong (A x.val) () (joinedValues I k x ω Vcap W) ∧
      isSaturated ω (joinedValues I k x ω Vcap W) ∧
      E ⊆ joinedValues I k x ω Vcap W ∧ isStrong (A x.val) () E ∧
      (∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ W j) ∧ a (some x.val) ∈ E ∧ a none ∈ E) ∧
      Meets (theta I k x ω) (thetaCaps x.val Wminus E) ∧
      ¬ (∃ a ∈ theta I k x ω, (∀ j, a (some j) ∈ Wminus j) ∧
        a (some x.val) ∈ E ∧ a none ∈ E)

end TopicsUA.CSP.PinAndCrucialTableWitnessSpec
