import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FGLMDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_IncrementalLinear

namespace JointGeometry.FGLM.Frontier

open Specs.GEO02.FGLMDefs
open scoped BigOperators

universe u v
variable {K : Type u} [Field K] {n D : ℕ} {E : JointGeometry.EffectiveField K}


/-- The given unit and multiplication matrices, with each scalar represented by a valid code. -/
structure CodedInput (E : JointGeometry.EffectiveField K) (n D : ℕ) where
  unit : Vector (JointGeometry.GEO02.IncrementalLinear.Code E) D
  matrix : Fin n → Fin D → Vector (JointGeometry.GEO02.IncrementalLinear.Code E) D

def CodedInput.interpret {E : JointGeometry.EffectiveField K} (data : CodedInput E n D)
    (order : MonomialOrder.{0,v} (Fin n)) : Input.{u,v} K n D :=
  ⟨order, JointGeometry.GEO02.IncrementalLinear.vectorValue data.unit, fun i j => JointGeometry.GEO02.IncrementalLinear.vectorValue (data.matrix i j)⟩

/-- Accumulate a dot product from zero, charging one multiplication and one addition per entry. -/
def dot {E : JointGeometry.EffectiveField K} (row column : Vector (JointGeometry.GEO02.IncrementalLinear.Code E) D) :
    List (Fin D) → JointGeometry.GEO02.IncrementalLinear.Meter (JointGeometry.GEO02.IncrementalLinear.Code E)
  | [] => (JointGeometry.GEO02.IncrementalLinear.zero E, 0)
  | j :: js => (dot row column js).bind fun rest =>
      (JointGeometry.GEO02.IncrementalLinear.mul row[j] column[j]).bind fun term => JointGeometry.GEO02.IncrementalLinear.add term rest

def codedColumn {E : JointGeometry.EffectiveField K} (data : CodedInput E n D)
    {r : ℕ} (s : JointGeometry.GEO02.IncrementalLinear.State E D r) :
    VectorSource n r → JointGeometry.GEO02.IncrementalLinear.Meter (Vector (JointGeometry.GEO02.IncrementalLinear.Code E) D)
  | .unit => (data.unit, 0)
  | .multiple i parent => JointGeometry.GEO02.IncrementalLinear.tabulate fun j =>
      dot (data.matrix i j) (s.columns parent) (List.finRange D)

/-- The echelon state contains the same ordered columns as the accepted list. -/
def Linked {E : JointGeometry.EffectiveField K} (accepted : List (Accepted K n D))
    (s : JointGeometry.GEO02.IncrementalLinear.State E D accepted.length) : Prop :=
  JointGeometry.GEO02.IncrementalLinear.Valid s ∧ ∀ i, JointGeometry.GEO02.IncrementalLinear.vectorValue (s.columns i) = (accepted.get i).coordinates

/-- Retain the actual elimination coefficients in the field's finite representation. -/
structure CodedRelation (E : JointGeometry.EffectiveField K) (n : ℕ) where
  head : Monomial n
  tail : List (Monomial n × JointGeometry.GEO02.IncrementalLinear.Code E)

def CodedRelation.interpret (g : CodedRelation E n) : Relation K n :=
  ⟨g.head, g.tail.map fun (a, c) => (a, JointGeometry.GEO02.IncrementalLinear.value c)⟩

def codedDependence (a : Monomial n) (accepted : List (Accepted K n D))
    (c : Vector (JointGeometry.GEO02.IncrementalLinear.Code E) accepted.length) :
    CodedRelation E n :=
  ⟨a, List.ofFn fun j => ((accepted.get j).monomial, c[j])⟩

structure WorkState (E : JointGeometry.EffectiveField K) (n D : ℕ) where
  frontier : List (Monomial n)
  accepted : List (Accepted K n D)
  relations : List (CodedRelation E n)
  echelon : JointGeometry.GEO02.IncrementalLinear.State E D accepted.length

/-- The shared mathematical state is obtained by interpreting the stored code data. -/
def WorkState.state (s : WorkState E n D) : State K n D :=
  ⟨s.frontier, s.accepted, s.relations.map CodedRelation.interpret⟩

def start (E : JointGeometry.EffectiveField K) (n D : ℕ) : WorkState E n D :=
  ⟨[0], [], [], JointGeometry.GEO02.IncrementalLinear.empty E D⟩

def MeasuredStep {E : JointGeometry.EffectiveField K} {order : MonomialOrder.{0,v} (Fin n)}
    (data : CodedInput E n D) (before after : WorkState E n D)
    (candidate : Monomial n) (cost : ℕ) : Prop :=
  (∃ pending, before.state.frontier = candidate :: pending) ∧
  Linked before.state.accepted before.echelon ∧ Linked after.state.accepted after.echelon ∧
  ∃ outcome : TestOutcome K n before.state.accepted.length,
    stepValue (data.interpret order) before.state outcome after.state ∧
    match outcome with
    | .skip => HEq before.echelon after.echelon ∧ after.relations = before.relations ∧ cost = 0
    | .dependent source coefficients =>
        let w := codedColumn data before.echelon source
        let result := JointGeometry.GEO02.IncrementalLinear.update before.echelon w.1
        (∃ c, result.1 = .dependent c ∧ coefficients = JointGeometry.GEO02.IncrementalLinear.vectorValue c ∧
            after.relations = before.relations ++ [codedDependence candidate before.accepted c]) ∧
          HEq before.echelon after.echelon ∧ cost = w.2 + result.2
    | .independent source =>
        let w := codedColumn data before.echelon source
        let result := JointGeometry.GEO02.IncrementalLinear.update before.echelon w.1
        (∃ s, result.1 = .inserted s ∧ HEq s after.echelon) ∧
          after.relations = before.relations ∧ cost = w.2 + result.2

/-- A finite run, indexed by all popped candidates (including pruned candidates)
and the sum of the measured arithmetic charges. -/
inductive Trace {E : JointGeometry.EffectiveField K} {order : MonomialOrder.{0,v} (Fin n)}
    (data : CodedInput E n D) :
    WorkState E n D → List (Monomial n) → ℕ → WorkState E n D → Prop
  | nil (s) : Trace data s [] 0 s
  | cons {s t out a history cost total} :
      MeasuredStep (order := order) data s t a cost →
      Trace data t history total out →
      Trace data s (a :: history) (cost + total) out

noncomputable def quotientColumn (I : Ideal (MvPolynomial (Fin n) K))
    (coordinates : (MvPolynomial (Fin n) K ⧸ I) ≃ₗ[K] Column K D)
    (a : Monomial n) : Column K D :=
  coordinates (Ideal.Quotient.mk I (MvPolynomial.monomial a 1))

def RelationsCorrect (order : MonomialOrder.{0,v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (s : State K n D) : Prop :=
  ∀ g ∈ s.relations,
    polynomialValue g ∈ I ∧ order.degree (polynomialValue g) = g.head ∧
    order.Monic (polynomialValue g) ∧
    ∀ p ∈ g.tail, order.toSyn p.1 < order.toSyn g.head ∧
      ∃ a ∈ s.accepted, a.monomial = p.1

/-- All hypotheses concern the supplied order, coded old coordinates and quotient.
The returned trace certifies the entire computation from the initial queue. -/
def runSpec : Prop :=
  ∀ {K : Type u} [Field K] {n D : ℕ} (E : JointGeometry.EffectiveField K)
    (order : MonomialOrder.{0,v} (Fin n)) (_comparison : OrderComparison order)
    (data : CodedInput E n D) (I : Ideal (MvPolynomial (Fin n) K))
    (coordinates : (MvPolynomial (Fin n) K ⧸ I) ≃ₗ[K] Column K D),
    representsQuotientValue (data.interpret order) I coordinates →
    ∃ (out : WorkState E n D) (history : List (Monomial n)) (cost : ℕ),
      Trace (order := order) data (start E n D) history cost out ∧
      out.state.frontier = [] ∧ leastFirstValue order history ∧
      Linked out.state.accepted out.echelon ∧
      LinearIndependent K (fun i : Fin out.state.accepted.length =>
        (out.state.accepted.get i).coordinates) ∧
      (∀ a ∈ out.state.accepted, a.coordinates = quotientColumn I coordinates a.monomial) ∧
      RelationsCorrect order I out.state ∧ out.state.accepted.length ≤ D ∧
      history.length ≤ 1 + n * out.state.accepted.length

/-- A uniform arithmetic bound for any measured execution from the initial queue. -/
def costSpec : Prop :=
  ∃ C : ℕ, ∀ {K : Type u} [Field K] {n D : ℕ} {E : JointGeometry.EffectiveField K}
    {order : MonomialOrder.{0,v} (Fin n)} (data : CodedInput E n D)
    {out : WorkState E n D} {history : List (Monomial n)} {cost : ℕ},
    Trace (order := order) data (start E n D) history cost out →
    0 < n → 0 < D → cost ≤ C * n * D ^ 3

end JointGeometry.FGLM.Frontier
