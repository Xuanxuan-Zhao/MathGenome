import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_05

universe u v

namespace Specs.JointGeometry.Groebner

open Specs.GEO02.Division
open _root_.JointGeometry (EffectiveField)
open MvPolynomial

section Coded
variable {n : ℕ} {K : Type u} [Field K]
variable {m : MonomialOrder.{0,v} (Fin n)} {E : EffectiveField K} {c : Comparison m}
local notation "S" => Stored E c.toStorageOrder
local notation "P" => MvPolynomial (Fin n) K
local notation "D" => Specs.GEO02.Division.denote (E := E) (o := c.toStorageOrder)

def codedBounded (G : List S) (i j : Fin G.length) (q : Fin G.length → S) : Prop :=
  isBoundedPairRepresentationValue m (G.map D) (D (G.get i)) (D (G.get j))
    (fun k => D (q (k.cast (List.length_map D))))

noncomputable def productCoefficients (m : MonomialOrder.{0,v} (Fin n)) (G : List P)
    (i j k : Fin G.length) : P :=
  (if k = j then G.get i - leadingMonomialValue m (G.get i) else 0) -
    (if k = i then G.get j - leadingMonomialValue m (G.get j) else 0)

noncomputable def chainCoefficients (m : MonomialOrder.{0,v} (Fin n)) (G : List P)
    (i j k : Fin G.length) (p q : Fin G.length → P) (l : Fin G.length) : P :=
  let a := m.degree (G.get i)
  let b := m.degree (G.get j)
  let d := m.degree (G.get k)
  let L := a ⊔ d
  monomial (L - (a ⊔ b)) 1 * p l + monomial (L - (b ⊔ d)) 1 * q l

end Coded

/-- A finite-code implementation of the explicit two-tail identity. -/
def effectiveProductCriterion : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (E : EffectiveField K) (c : Comparison m),
    Nonempty (∀ (G : List (Stored E c.toStorageOrder)) (i j : Fin G.length),
      let D := denote (E := E) (o := c.toStorageOrder)
      let T := G.map D
      let e := Fin.cast (List.length_map D (as := G)).symm
      m.leadingCoeff (D (G.get i)) = 1 →
      m.leadingCoeff (D (G.get j)) = 1 →
      m.degree (D (G.get i)) ⊓ m.degree (D (G.get j)) = 0 →
      {q : Fin G.length → Stored E c.toStorageOrder //
        codedBounded G i j q ∧ ∀ k, D (q k) = productCoefficients m T (e i) (e j) (e k)})

/-- A finite-code implementation of the scaled sum of the two oriented identities. -/
def effectiveChainCriterion : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (E : EffectiveField K) (c : Comparison m),
    Nonempty (∀ (G : List (Stored E c.toStorageOrder)) (i j k : Fin G.length)
      (p q : Fin G.length → Stored E c.toStorageOrder),
      let D := denote (E := E) (o := c.toStorageOrder)
      let T := G.map D
      let len := List.length_map D (as := G)
      let e := Fin.cast len.symm
      m.leadingCoeff (D (G.get i)) = 1 →
      m.leadingCoeff (D (G.get j)) = 1 →
      m.leadingCoeff (D (G.get k)) = 1 →
      m.degree (D (G.get j)) ≤ m.degree (D (G.get i)) ⊔ m.degree (D (G.get k)) →
      codedBounded G i j p →
      codedBounded G j k q →
      {r : Fin G.length → Stored E c.toStorageOrder //
        codedBounded G i k r ∧ ∀ l, D (r l) =
          chainCoefficients m T (e i) (e j) (e k)
            (fun a => D (p (a.cast len))) (fun a => D (q (a.cast len))) (e l)})

/-- A bounded coefficient vector from either criterion can resolve its pending pair
directly, storing precisely that vector in the verified-identity transition. -/
def effectiveBoundedResolution : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (E : EffectiveField K) (c : Comparison m),
    Nonempty (∀ (F : List (Stored E c.toStorageOrder)) (s : StoredPairQueue m E c F.length)
      (p : CriticalPair s.entries.length),
      p ∈ s.pending →
      ∀ q : Fin s.entries.length → Stored E c.toStorageOrder,
      codedBounded s.entries p.val.1 p.val.2 q →
      {t : StoredPairQueue m E c F.length //
        let D := denote (E := E) (o := c.toStorageOrder)
        let len := List.length_map D (as := s.entries)
        let before := s.denote (F := F)
        let after := t.denote (F := F)
        after = resolvePairValue before (castCriticalPair len.symm p)
          (fun i => D (q (i.cast len))) ∧ pairQueueStepValue m before after})

/-- The shortcut-enabled algorithm returns a queue certified by the same
transition relation and terminal guarantees as certified Buchberger. -/
def effectiveBuchbergerWithCriteria : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (E : EffectiveField K) (c : Comparison m),
    Nonempty ((F : List (Stored E c.toStorageOrder)) →
      {s : StoredPairQueue m E c F.length //
        Relation.ReflTransGen (pairQueueStepValue m)
          (initialPairQueueValue m (F.map (denote (E := E))))
          (s.denote (F := F)) ∧
        finishedPairQueue m (s.denote (F := F))})

end Specs.JointGeometry.Groebner
