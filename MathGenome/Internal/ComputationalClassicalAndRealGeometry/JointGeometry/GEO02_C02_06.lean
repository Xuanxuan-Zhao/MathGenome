import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_06_Identities
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_06
import Batteries.Tactic.OpenPrivate

universe u v

namespace JointGeometry.Groebner

open Specs.GEO02.Division
open Specs.JointGeometry.Groebner
open MvPolynomial

variable {n : ℕ} {K : Type u} [Field K]
variable {m : MonomialOrder.{0,v} (Fin n)} (E : EffectiveField K) (c : Comparison m)
local notation "S" => Stored E c.toStorageOrder
local notation "P" => MvPolynomial (Fin n) K
local notation "D" => Specs.GEO02.Division.denote (E := E) (o := c.toStorageOrder)

namespace CodedCriteria

open private CodedQueue.oneCode CodedQueue.denote_get from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_05_Update

private def monomialOne (a : Exponent n) : S :=
  CodedDivision.single E c a (CodedQueue.oneCode E)

private theorem denote_monomialOne (a : Exponent n) :
    D (monomialOne E c a) = monomial a.toFinsupp 1 := by
  rw [monomialOne, CodedDivision.denote_single]
  congr 1
  exact congrArg (fun o : Option K => o.getD 0) E.one_correct

private def exponent (a : S) : Exponent n := (CodedDivision.leader E c a).1

@[simp] private theorem exponent_value (a : S) :
    (exponent E c a).toFinsupp = m.degree (D a) :=
  CodedDivision.leader_degree E c a

private def lcm (a b : Exponent n) : Exponent n := fun t => max (a t) (b t)

private theorem lcm_value (a b : Exponent n) :
    (lcm a b).toFinsupp = a.toFinsupp ⊔ b.toFinsupp := by
  ext t
  simp [lcm, Exponent.toFinsupp, Finsupp.sup_apply]

private theorem difference_value (a b : Exponent n) :
    (a - b).toFinsupp = a.toFinsupp - b.toFinsupp := by
  ext t
  simp [Exponent.toFinsupp, Finsupp.tsub_apply]

private noncomputable abbrev up (G : List S) : Fin G.length → Fin (G.map D).length :=
  Fin.cast (List.length_map D).symm

@[simp] private theorem get_up (G : List S) (i : Fin G.length) :
    (G.map D).get (up E c G i) = D (G.get i) := by
  simp [List.get_eq_getElem, up]

@[simp] private theorem cast_up (G : List S) (i : Fin G.length) :
    (up E c G i).cast (List.length_map D) = i := rfl

@[simp] private theorem up_cast (G : List S) (i : Fin (G.map D).length) :
    up E c G (i.cast (List.length_map D)) = i := rfl

def productVector (G : List S) (i j : Fin G.length) (k : Fin G.length) : S :=
  CodedDivision.sub E c
    (if k = j then CodedDivision.sub E c (G.get i)
      (monomialOne E c (exponent E c (G.get i))) else CodedDivision.zero E c)
    (if k = i then CodedDivision.sub E c (G.get j)
      (monomialOne E c (exponent E c (G.get j))) else CodedDivision.zero E c)

private theorem productVector_value (G : List S) (i j k : Fin G.length) :
    D (productVector E c G i j k) =
      productCoefficients m (G.map D) (up E c G i) (up E c G j) (up E c G k) := by
  have eq (a b : Fin G.length) : up E c G a = up E c G b ↔ a = b :=
    Fin.cast_inj _
  simp only [productVector, productCoefficients, eq, get_up, CodedDivision.denote_sub]
  congr 1 <;> split <;> simp [denote_monomialOne, leadingMonomialValue]

def chainVector (G : List S) (i j k : Fin G.length) (p q : Fin G.length → S)
    (l : Fin G.length) : S :=
  let a := exponent E c (G.get i)
  let b := exponent E c (G.get j)
  let d := exponent E c (G.get k)
  let L := lcm a d
  CodedDivision.add E c
    (CodedDivision.mul E c (monomialOne E c (L - lcm a b)) (p l))
    (CodedDivision.mul E c (monomialOne E c (L - lcm b d)) (q l))

private theorem chainVector_value (G : List S) (i j k : Fin G.length)
    (p q : Fin G.length → S) (l : Fin G.length) :
    D (chainVector E c G i j k p q l) =
      chainCoefficients m (G.map D) (up E c G i) (up E c G j) (up E c G k)
        (fun a => D (p (a.cast (List.length_map D))))
        (fun a => D (q (a.cast (List.length_map D)))) (up E c G l) := by
  simp [chainVector, chainCoefficients, denote_monomialOne, difference_value, lcm_value]

theorem productVector_bounded (G : List S) (i j : Fin G.length)
    (hi : m.leadingCoeff (D (G.get i)) = 1)
    (hj : m.leadingCoeff (D (G.get j)) = 1)
    (h : m.degree (D (G.get i)) ⊓ m.degree (D (G.get j)) = 0) :
    codedBounded G i j (productVector E c G i j) := by
  unfold codedBounded
  simp only [productVector_value, up_cast]
  rw [← get_up E c G i, ← get_up E c G j]
  exact productCriterion m (G.map D) _ _ (by simpa using hi) (by simpa using hj)
    (by simpa using h)

theorem chainVector_bounded (G : List S) (i j k : Fin G.length)
    (p q : Fin G.length → S)
    (hi : m.leadingCoeff (D (G.get i)) = 1)
    (hj : m.leadingCoeff (D (G.get j)) = 1)
    (hk : m.leadingCoeff (D (G.get k)) = 1)
    (h : m.degree (D (G.get j)) ≤ m.degree (D (G.get i)) ⊔ m.degree (D (G.get k)))
    (hp : codedBounded G i j p) (hq : codedBounded G j k q) :
    codedBounded G i k (chainVector E c G i j k p q) := by
  unfold codedBounded at hp hq ⊢
  simp only [chainVector_value, up_cast]
  rw [← get_up E c G i, ← get_up E c G k]
  exact chainCriterion m (G.map D) (up E c G i) (up E c G j) (up E c G k) _ _
    (by simpa using hi) (by simpa using hj) (by simpa using hk) (by simpa using h)
    (by simpa only [get_up] using hp) (by simpa only [get_up] using hq)

open private CodedQueue.cast_pair_val CodedQueue.cast_pair_inverse
  CodedQueue.pending_denote from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_05_Update
open private firstPending firstPending_empty from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_05

variable {E c}
private abbrev StoredQueue (F : List S) := StoredPairQueue m E c F.length

private theorem monic_at {F : List S} (s : StoredQueue F)
    (hs : isValidPairQueueValue m (s.denote (F := F))) (i : Fin s.entries.length) :
    m.leadingCoeff (D (s.entries.get i)) = 1 := by
  have hi := (hs.1 (up E c s.entries i)).1
  change m.leadingCoeff ((s.entries.map D).get (up E c s.entries i)) = 1 at hi
  rwa [get_up] at hi

private theorem stored_bounded {F : List S} (s : StoredQueue F)
    (hs : isValidPairQueueValue m (s.denote (F := F)))
    (p : CriticalPair s.entries.length) (q : Fin s.entries.length → S)
    (hq : s.resolved p = some q) :
    codedBounded s.entries p.val.1 p.val.2 q := by
  let len := List.length_map D (as := s.entries)
  let t := castCriticalPair len.symm p
  have ht : (s.denote (F := F)).resolved t =
      some (fun a => D (q (a.cast len))) := by
    change (s.resolved (castCriticalPair len t)).map _ = _
    rw [show castCriticalPair len t = p from CodedQueue.cast_pair_inverse len.symm p, hq]
    rfl
  have h := hs.2.2 t _ ht
  rcases CodedQueue.cast_pair_val len.symm p with ⟨ha, hb⟩
  change isBoundedPairRepresentationValue m (s.entries.map D)
    ((s.entries.map D).get t.val.1) ((s.entries.map D).get t.val.2) _ at h
  rw [show t.val.1 = up E c s.entries p.val.1 from ha,
    show t.val.2 = up E c s.entries p.val.2 from hb, get_up, get_up] at h
  exact h

private theorem reverse_bounded {G : List S} {i j : Fin G.length} {q : Fin G.length → S}
    (h : codedBounded G j i q) :
    codedBounded G i j (fun a => CodedDivision.neg E c (q a)) := by
  unfold codedBounded at h ⊢
  simp only [CodedDivision.denote_neg]
  refine ⟨?_, ?_⟩
  · change criticalPolynomialValue m (D (G.get i)) (D (G.get j)) =
      ∑ l, -D (q (l.cast (List.length_map D))) * (G.map D).get l
    rw [show criticalPolynomialValue m (D (G.get i)) (D (G.get j)) =
      -criticalPolynomialValue m (D (G.get j)) (D (G.get i)) from m.sPolynomial_antisymm _ _]
    rw [h.1]
    simp only [neg_mul, Finset.sum_neg_distrib]
  · intro a ha
    simp only [neg_mul, neg_ne_zero] at ha
    simpa only [neg_mul, m.degree_neg, sup_comm] using h.2 a ha

private def storedVector {F : List S} (s : StoredQueue F)
    (hs : isValidPairQueueValue m (s.denote (F := F))) (p : CriticalPair s.entries.length) :
    Option {q : Fin s.entries.length → S // codedBounded s.entries p.val.1 p.val.2 q} :=
  match hq : s.resolved p with
  | none => none
  | some q => some ⟨q, stored_bounded s hs p q hq⟩

private def orientedVector {F : List S} (s : StoredQueue F)
    (hs : isValidPairQueueValue m (s.denote (F := F))) (i j : Fin s.entries.length) :
    Option {q : Fin s.entries.length → S // codedBounded s.entries i j q} :=
  if h : i < j then
    storedVector s hs (⟨(i, j), h⟩ : CriticalPair s.entries.length)
  else if h : j < i then
    match storedVector s hs (⟨(j, i), h⟩ : CriticalPair s.entries.length) with
    | none => none
    | some q =>
      some ⟨fun a => CodedDivision.neg E c (q.val a),
        reverse_bounded (G := s.entries) (i := i) (j := j) (q := q.val) q.property⟩
  else none

private theorem coprime_of_min_zero (a b : Exponent n) (h : ∀ t, min (a t) (b t) = 0) :
    a.toFinsupp ⊓ b.toFinsupp = 0 := by
  ext t
  simpa [Finsupp.inf_apply, Exponent.toFinsupp] using h t

variable (E c)

private def chainAt {F : List S} (s : StoredQueue F)
    (hs : isValidPairQueueValue m (s.denote (F := F))) (i j k : Fin s.entries.length) :
    Option {q : Fin s.entries.length → S // codedBounded s.entries i k q} :=
  if h : CodedDivision.divides (exponent E c (s.entries.get j))
      (lcm (exponent E c (s.entries.get i)) (exponent E c (s.entries.get k))) = true then
    do
      let p ← orientedVector s hs i j
      let q ← orientedVector s hs j k
      have hd : m.degree (D (s.entries.get j)) ≤
          m.degree (D (s.entries.get i)) ⊔ m.degree (D (s.entries.get k)) := by
        simpa only [lcm_value, exponent_value] using (CodedDivision.divides_true _ _).mp h
      pure ⟨chainVector E c s.entries i j k p.val q.val,
        chainVector_bounded E c s.entries i j k p.val q.val
          (monic_at s hs i) (monic_at s hs j) (monic_at s hs k) hd p.property q.property⟩
  else none

/-- Try the product criterion, then try the chain criterion at each list position.
The latter reads certificates in their required orientation from the resolved table. -/
def shortcut {F : List S} (s : StoredQueue F)
    (hs : isValidPairQueueValue m (s.denote (F := F))) (i k : Fin s.entries.length) :
    Option {q : Fin s.entries.length → S // codedBounded s.entries i k q} :=
  let a := exponent E c (s.entries.get i)
  let b := exponent E c (s.entries.get k)
  if h : ∀ t, min (a t) (b t) = 0 then
    have hc : m.degree (D (s.entries.get i)) ⊓ m.degree (D (s.entries.get k)) = 0 := by
      simpa only [exponent_value] using coprime_of_min_zero (exponent E c (s.entries.get i))
        (exponent E c (s.entries.get k)) h
    some ⟨productVector E c s.entries i k,
      productVector_bounded E c s.entries i k (monic_at s hs i) (monic_at s hs k) hc⟩
  else (List.finRange s.entries.length).findSome? fun j => chainAt E c s hs i j k

private theorem resolve_is_step {F : List S} (s : StoredQueue F)
    (p : CriticalPair s.entries.length) (hp : p ∈ s.pending) (q : Fin s.entries.length → S)
    (hq : codedBounded s.entries p.val.1 p.val.2 q) :
    pairQueueStepValue m (s.denote (F := F))
      (((CodedQueue.algorithms E c).resolve F s p q).denote (F := F)) := by
  let len := List.length_map D (as := s.entries)
  let t := castCriticalPair len.symm p
  refine ⟨t, (CodedQueue.pending_denote E c s t).mpr ?_, Or.inl ⟨fun a => D (q (a.cast len)), ?_, ?_⟩⟩
  · exact CodedQueue.cast_pair_inverse len.symm p ▸ hp
  · rcases CodedQueue.cast_pair_val len.symm p with ⟨ha, hb⟩
    change isBoundedPairRepresentationValue m (s.entries.map D)
      ((s.entries.map D).get t.val.1) ((s.entries.map D).get t.val.2) _
    rw [show t.val.1 = up E c s.entries p.val.1 from ha,
      show t.val.2 = up E c s.entries p.val.2 from hb, get_up, get_up]
    exact hq
  · exact (CodedQueue.algorithms E c).resolve_correct F s p q

/-- Record a bounded certificate without dividing or altering the basis entries. -/
def resolveBounded {F : List S} (s : StoredQueue F)
    (p : CriticalPair s.entries.length) (hp : p ∈ s.pending) (q : Fin s.entries.length → S)
    (hq : codedBounded s.entries p.val.1 p.val.2 q) :
    {t : StoredQueue F //
      (t.denote (F := F)) = resolvePairValue (s.denote (F := F))
        (castCriticalPair (List.length_map D).symm p)
        (fun i => D (q (i.cast (List.length_map D)))) ∧
      pairQueueStepValue m (s.denote (F := F)) (t.denote (F := F))} :=
  let A := CodedQueue.algorithms E c
  ⟨A.resolve F s p q, A.resolve_correct F s p q, resolve_is_step E c s p hp q hq⟩

private def processPair {F : List S} (s : StoredQueue F)
    (hs : isValidPairQueueValue m (s.denote (F := F)))
    (p : CriticalPair s.entries.length) (hp : p ∈ s.pending) :
    {t : StoredQueue F // pairQueueStepValue m (s.denote (F := F)) (t.denote (F := F))} :=
  let A := CodedQueue.algorithms E c
  match shortcut E c s hs p.val.1 p.val.2 with
  | some q =>
    let out := resolveBounded E c s p hp q.val q.property
    ⟨out.val, out.property.2⟩
  | none =>
    ⟨A.dividePair F s p hp hs, by
      obtain ⟨hmem, hd⟩ := A.divide_correct F s p hp hs
      exact ⟨_, hmem, Or.inr hd⟩⟩

private abbrev QueueTail {F : List S} (s : StoredQueue F) :=
  {t : StoredQueue F //
    Relation.ReflTransGen (pairQueueStepValue m) (s.denote (F := F)) (t.denote (F := F)) ∧
    (t.denote (F := F)).pending = ∅}

private def runQueue {F : List S} (s : StoredQueue F)
    (hs : isValidPairQueueValue m (s.denote (F := F))) : QueueTail E c s :=
  let wf := (pairQueueTermination m (F.map D)).onFun
    (f := fun t : StoredQueue F => t.denote (F := F))
  wf.fix (C := fun t => isValidPairQueueValue m (t.denote (F := F)) → QueueTail E c t)
    (fun before recur hvalid =>
      match he : firstPending before.pending with
      | none => ⟨before, Relation.ReflTransGen.refl, by
          simp only [StoredPairQueue.denote, firstPending_empty he, Finset.map_empty]
          rfl⟩
      | some ⟨p, hp⟩ =>
          let after := processPair E c before hvalid p hp
          let out := recur after.val ⟨hvalid, after.property⟩
            (pairQueueStepCorrect m hvalid after.property).1
          ⟨out.val, (Relation.ReflTransGen.single after.property).trans out.property.1,
            out.property.2⟩) s hs

/-- Run certified Buchberger with the product and chain criteria before ordered division. -/
def buchbergerWithCriteria (F : List S) :
    {s : StoredQueue F //
      Relation.ReflTransGen (pairQueueStepValue m) (initialPairQueueValue m (F.map D))
        (s.denote (F := F)) ∧ finishedPairQueue m (s.denote (F := F))} := by
  let A := CodedQueue.algorithms E c
  have hinit := A.init_correct F
  have hv : isValidPairQueueValue m ((A.init F).denote (F := F)) := by
    rw [hinit]
    exact (initialQueueCorrect m _).1
  let out := runQueue E c (A.init F) hv
  have hr : Relation.ReflTransGen (pairQueueStepValue m)
      (initialPairQueueValue m (F.map D)) (out.val.denote (F := F)) :=
    hinit ▸ out.property.1
  exact ⟨out.val, hr, pairQueueTerminalCorrect m _ _ hr out.property.2⟩

end CodedCriteria

theorem effectiveProductCriterion : Specs.JointGeometry.Groebner.effectiveProductCriterion.{u,v} :=
  fun _ E c => ⟨fun G i j hi hj h =>
    ⟨CodedCriteria.productVector E c G i j,
      CodedCriteria.productVector_bounded E c G i j hi hj h,
      CodedCriteria.productVector_value E c G i j⟩⟩

theorem effectiveChainCriterion : Specs.JointGeometry.Groebner.effectiveChainCriterion.{u,v} :=
  fun _ E c => ⟨fun G i j k p q hi hj hk h hp hq =>
    ⟨CodedCriteria.chainVector E c G i j k p q,
      CodedCriteria.chainVector_bounded E c G i j k p q hi hj hk h hp hq,
      CodedCriteria.chainVector_value E c G i j k p q⟩⟩

theorem effectiveBoundedResolution :
    Specs.JointGeometry.Groebner.effectiveBoundedResolution.{u,v} :=
  fun _ E c => ⟨fun _ => CodedCriteria.resolveBounded E c⟩

theorem effectiveBuchbergerWithCriteria :
    Specs.JointGeometry.Groebner.effectiveBuchbergerWithCriteria.{u,v} :=
  fun _ E c => ⟨CodedCriteria.buchbergerWithCriteria E c⟩

end JointGeometry.Groebner
