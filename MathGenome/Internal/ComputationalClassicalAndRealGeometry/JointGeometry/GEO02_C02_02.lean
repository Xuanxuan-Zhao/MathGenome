import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_DivisionDescent
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_02
import Mathlib.Data.List.Pairwise

namespace JointGeometry.Groebner

open MvPolynomial Specs.GEO02.Division
open Specs.JointGeometry.Groebner (hasIndivisibleSupportValue isDivisionTraceValue)
open scoped BigOperators
universe u v

theorem orderedDivision : Specs.GEO02.Division.orderedDivision.{u,v} := by
  intro n K _ m G f hG
  obtain ⟨states, q, r, h⟩ := divisionTraceExists m G hG f
  exact ⟨states, q, r, h, divisionTraceCorrect m G h⟩

namespace CodedDivision

open Specs.GEO02.Arithmetic (mulCode isZero)
open private sparse_nodup coeff_mem support_record record_support exponent_apply zero_value
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage
open private mul_value isZero_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01

variable {n : ℕ} {K : Type u} [Field K]
variable (E : EffectiveField K) {m : MonomialOrder.{0,v} (Fin n)} (c : Comparison m)
local notation "S" => Stored E c.toStorageOrder
local notation "Code" => {a // E.toScalarCoding.Valid a}
local notation "R" => E.toEffectiveRing
local notation "P" => MvPolynomial (Fin n) K

def zero : S := ⟨[], by simp [SparseStorage.Valid]⟩

@[simp] theorem denote_zero : denote (zero E c) = 0 := rfl

def add (a b : S) : S :=
  ⟨_, (GEO02.Arithmetic.mergeAddExact R c.toStorageOrder a.val b.val a.property b.property).1⟩

@[simp] theorem denote_add (a b : S) : denote (add E c a b) = denote a + denote b :=
  (GEO02.Arithmetic.mergeAddExact R c.toStorageOrder a.val b.val a.property b.property).2

def mul (a b : S) : S :=
  ⟨_, (GEO02.Arithmetic.convolutionMulExact R c.toStorageOrder a.val b.val a.property b.property).1⟩

@[simp] theorem denote_mul (a b : S) : denote (mul E c a b) = denote a * denote b :=
  (GEO02.Arithmetic.convolutionMulExact R c.toStorageOrder a.val b.val a.property b.property).2

def neg (a : S) : S :=
  ⟨_, (GEO02.Arithmetic.negateExact R c.toStorageOrder a.val a.property).1⟩

@[simp] theorem denote_neg (a : S) : denote (neg E c a) = -denote a :=
  (GEO02.Arithmetic.negateExact R c.toStorageOrder a.val a.property).2

def sub (a b : S) : S := add E c a (neg E c b)

@[simp] theorem denote_sub (a b : S) : denote (sub E c a b) = denote a - denote b := by
  simp [sub, sub_eq_add_neg]

def eqb (a b : S) : Bool := GEO02.Arithmetic.equal R c.toStorageOrder a.val b.val a.property b.property

@[simp] theorem eqb_true (a b : S) : eqb E c a b = true ↔ denote a = denote b :=
  GEO02.Arithmetic.equalExact R c.toStorageOrder a.val b.val a.property b.property

private theorem support_iff (s : S) (a : Fin n →₀ ℕ) :
    a ∈ (denote s).support ↔ ∃ e ∈ s.val, Exponent.toFinsupp e.1 = a := by
  have hn := sparse_nodup s.property
  constructor
  · intro ha
    obtain ⟨e, he, h, _⟩ := support_record R hn ha
    exact ⟨e, he, h⟩
  · rintro ⟨e, he, rfl⟩
    exact record_support R hn he (s.property.2 e he).2

def leader (s : S) : Exponent n × Code :=
  if h : s.val = [] then (0, ⟨E.zeroCode, ⟨0, E.zero_correct⟩⟩)
  else
    let e := s.val.getLast h
    (e.1, ⟨e.2, (s.property.2 e (List.getLast_mem h)).1⟩)

@[simp] theorem leader_degree (s : S) : Exponent.toFinsupp (leader E c s).1 = m.degree (denote s) := by
  classical
  by_cases h : s.val = []
  · simpa [leader, h, denote, SparseStorage.denote] using
      (show Exponent.toFinsupp (0 : Exponent n) = 0 from by ext i; simp [exponent_apply])
  · rw [leader, dite_eq_right h]
    let e := s.val.getLast h
    change Exponent.toFinsupp e.1 = _
    apply m.toSyn.injective
    apply le_antisymm
    · apply m.le_degree
      exact (support_iff E c s _).mpr ⟨e, List.getLast_mem h, rfl⟩
    · apply m.degree_le_iff.mpr
      intro a ha
      obtain ⟨b, hb, rfl⟩ := (support_iff E c s _).mp ha
      have hs : s.val.Pairwise (fun a b => m.toSyn (Exponent.toFinsupp a.1) ≤
          m.toSyn (Exponent.toFinsupp b.1)) :=
        s.property.1.imp fun hab => ((c.exact_lt _ _).mp hab).le
      exact hs.rel_getLast_of_rel_getLast_getLast hb le_rfl

@[simp] theorem leader_coeff (s : S) :
    E.toScalarCoding.value (leader E c s).2.val = m.leadingCoeff (denote s) := by
  rw [MonomialOrder.leadingCoeff, ← leader_degree E c s]
  by_cases h : s.val = []
  · simp [leader, h, denote, SparseStorage.denote, zero_value R]
  · rw [leader, dite_eq_right h]
    exact (coeff_mem R (sparse_nodup s.property) (List.getLast_mem h)).symm

def single (a : Exponent n) (b : Code) : S :=
  if h : isZero R b = true then zero E c
  else ⟨[(a, b.val)], by
    simp [SparseStorage.Valid, b.property, ← isZero_iff b, h]⟩

@[simp] theorem denote_single (a : Exponent n) (b : Code) :
    denote (single E c a b) = monomial (Exponent.toFinsupp a) (E.toScalarCoding.value b.val) := by
  unfold single
  split
  · simp [(isZero_iff b).mp ‹_›]
  · simp [denote, SparseStorage.denote]

def inverse (b : Code) : Code :=
  if h : isZero R b = true then b
  else
    let out := E.inv.run b.val ⟨b.property, fun hb => h ((isZero_iff b).mpr hb)⟩
    ⟨out.val, ⟨_, out.property⟩⟩

theorem inverse_value (b : Code) (hb : E.toScalarCoding.value b.val ≠ 0) :
    E.toScalarCoding.value (inverse E b).val = (E.toScalarCoding.value b.val)⁻¹ := by
  unfold inverse
  rw [dite_eq_right (fun h => hb ((isZero_iff b).mp h))]
  exact congrArg (fun o : Option K => o.getD 0) (E.inv.run b.val ⟨b.property, hb⟩).property

def multiplier (a b : S) : S :=
  let (da, ca) := leader E c a
  let (db, cb) := leader E c b
  single E c (da - db) (mulCode R ca (inverse E cb))

theorem denote_multiplier (a b : S) (hb : denote b ≠ 0) :
    denote (multiplier E c a b) = divisionMultiplier m (denote a) (denote b) := by
  have hexp : ∀ x y : Exponent n, Exponent.toFinsupp (x - y) =
      Exponent.toFinsupp x - Exponent.toFinsupp y := by
    intros
    ext i
    simp [exponent_apply, Finsupp.tsub_apply]
  have hnb : E.toScalarCoding.value (leader E c b).2.val ≠ 0 := by
    rw [leader_coeff]
    exact m.leadingCoeff_ne_zero_iff.mpr hb
  change denote (single E c ((leader E c a).1 - (leader E c b).1)
    (mulCode R (leader E c a).2 (inverse E (leader E c b).2))) = _
  rw [denote_single, hexp, leader_degree, leader_degree, mul_value, inverse_value E _ hnb,
    leader_coeff, leader_coeff]
  simp [divisionMultiplier, Specs.JointGeometry.Groebner.divisionMultiplierValue, div_eq_mul_inv]

def leading (a : S) : S := single E c (leader E c a).1 (leader E c a).2

@[simp] theorem denote_leading (a : S) : denote (leading E c a) = m.leadingTerm (denote a) := by
  simp [leading, MonomialOrder.leadingTerm]

def divides (b a : Exponent n) : Bool :=
  decide (∀ i, b i ≤ a i)

@[simp] theorem divides_true (b a : Exponent n) :
    divides b a = true ↔ Exponent.toFinsupp b ≤ Exponent.toFinsupp a := by
  simp [divides, Finsupp.le_def, exponent_apply]


section Step
set_option autoImplicit false

variable (G : List (Stored E c.toStorageOrder))
local notation "State" => DivisionState S G.length
local notation "divisors" => G.map (denote (E := E) (o := c.toStorageOrder))
local notation "castIndex" => Fin.cast (List.length_map (as := G) (denote (E := E) (o := c.toStorageOrder)))

private theorem get_denote (i : Fin (divisors).length) :
    (divisors).get i = denote (G.get (castIndex i)) := by
  simp [List.get_eq_getElem]

private theorem nonzero_map_iff :
    (∀ g ∈ divisors, g ≠ 0) ↔ (∀ g ∈ G, denote g ≠ 0) := by
  constructor
  · exact fun h g hg => h _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  · intro h g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact h a ha

private theorem all_indices {Q : Fin G.length → Prop} :
    (∀ i : Fin (divisors).length, Q (castIndex i)) ↔ ∀ i, Q i := by
  constructor
  · intro h i
    simpa using h (i.cast (List.length_map _).symm)
  · exact fun h i => h _

private def eligible (a : State) (i : Fin G.length) : Bool :=
  divides (leader E c (G.get i)).1 (leader E c a.pending).1

private theorem eligible_true (a : State) (i : Fin (divisors).length) :
    eligible E c G a (castIndex i) = true ↔ m.degree ((divisors).get i) ≤ m.degree (denote a.pending) := by
  rw [eligible, divides_true, leader_degree, leader_degree, get_denote]

def step (a : State) : Option State :=
  if eqb E c a.pending (zero E c) then none
  else
    some <| match Fin.find? (eligible E c G a) with
    | some i =>
      let v := multiplier E c a.pending (G.get i)
      ⟨sub E c a.pending (mul E c v (G.get i)),
        Function.update a.quotients i (add E c (a.quotients i) v), a.remainder⟩
    | none =>
      let lt := leading E c a.pending
      ⟨sub E c a.pending lt, a.quotients, add E c a.remainder lt⟩

theorem step_terminal (a : State) :
    step E c G a = none ↔ denote a.pending = 0 := by
  unfold step
  split <;> simp_all

private theorem update_cast (q : Fin G.length → S) (i : Fin (divisors).length) (v : S) :
    (fun j => denote (Function.update q (castIndex i) v (castIndex j))) =
      Function.update (fun j => denote (q (castIndex j))) i (denote v) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · rw [Function.update_of_ne hj, Function.update_of_ne (fun hh => hj (Fin.cast_injective _ hh))]

theorem step_sound (a b : State) (hG : ∀ g ∈ G, denote g ≠ 0) (h : step E c G a = some b) :
    divisionStep m divisors (denoteState G a) (denoteState G b) := by
  unfold step at h
  split at h
  · contradiction
  rename_i hz
  have hp : denote a.pending ≠ 0 := by simpa using hz
  refine ⟨hp, ?_⟩
  split at h
  · rename_i i hi
    have hm : i ∈ Fin.find? (eligible E c G a) := by rw [hi]; simp
    obtain ⟨hei, hmin⟩ := Fin.mem_find?_iff.mp hm
    let j : Fin (divisors).length := i.cast (List.length_map _).symm
    have hj : castIndex j = i := rfl
    refine Or.inl ⟨j, (eligible_true E c G a j).mp (hj.symm ▸ hei), ?_, ?_⟩
    · intro k hk he
      exact hmin (castIndex k) (show k.val < i.val from hk) ((eligible_true E c G a k).mpr he)
    · cases h
      have hv := denote_multiplier E c a.pending (G.get i) (hG _ (List.get_mem G i))
      simp only [denoteState, denote_sub, denote_mul, hv, get_denote, hj]
      congr 1
      simpa only [hj, denote_add, hv] using
        update_cast E c G a.quotients j
          (add E c (a.quotients i) (multiplier E c a.pending (G.get i)))
  · rename_i hi
    refine Or.inr ⟨?_, ?_⟩
    · intro i he
      have hei := (eligible_true E c G a i).mpr he
      rw [Fin.find?_eq_dite, dite_eq_left ⟨_, hei⟩] at hi
      contradiction
    · cases h
      simp [denoteState]

private theorem step_unique {a b d : DivisionState P (divisors).length}
    (hb : divisionStep m divisors a b) (hd : divisionStep m divisors a d) : b = d := by
  rcases hb.2 with ⟨i, hi, hfirst, rfl⟩ | ⟨hi, rfl⟩ <;>
    rcases hd.2 with ⟨j, hj, hfirst', rfl⟩ | ⟨hj, rfl⟩
  · have h : i = j := le_antisymm
      (le_of_not_gt fun h => hfirst j h hj) (le_of_not_gt fun h => hfirst' i h hi)
    subst j
    rfl
  · exact (hj i hi).elim
  · exact (hi j hj).elim
  · rfl

def eqState (a b : State) : Bool :=
  eqb E c a.pending b.pending && eqb E c a.remainder b.remainder &&
    decide (∀ i : Fin G.length, eqb E c (a.quotients i) (b.quotients i) = true)

@[simp] theorem eqState_true (a b : State) :
    eqState E c G a b = true ↔ denoteState G a = denoteState G b := by
  simp only [eqState, Bool.and_eq_true, decide_eq_true_eq, eqb_true, denoteState,
    DivisionState.mk.injEq, funext_iff]
  rw [all_indices E c G (Q := fun i => denote (a.quotients i) = denote (b.quotients i))]
  tauto

def checkStep (a b : State) : Bool :=
  ((step E c G a).map fun x => eqState E c G x b).getD false

theorem step_check (a b : State) (hG : ∀ g ∈ G, denote g ≠ 0) :
    checkStep E c G a b = true ↔ divisionStep m divisors (denoteState G a) (denoteState G b) := by
  unfold checkStep
  cases hs : step E c G a with
  | none =>
    have hz := (step_terminal E c G a).mp hs
    exact iff_of_false (by simp) (fun h => h.1 hz)
  | some x =>
    have h := step_sound E c G a x hG hs
    change eqState E c G x b = true ↔ _
    rw [eqState_true]
    exact ⟨fun he => he ▸ h, fun hb => step_unique E c G h hb⟩

def sum (xs : List S) : S := xs.foldr (add E c) (zero E c)

@[simp] theorem denote_sum (xs : List S) : denote (sum E c xs) = (xs.map denote).sum := by
  induction xs <;> simp_all [sum]

private def productAt (q : Fin G.length → S) (i : Fin G.length) : S :=
  mul E c (q i) (G.get i)

private theorem productAt_denote (q : Fin G.length → S) (i : Fin (divisors).length) :
    denote (productAt E c G q (castIndex i)) = denote (q (castIndex i)) * (divisors).get i := by
  simp [productAt]

private theorem sum_products (q : Fin G.length → S) :
    denote (sum E c ((List.finRange G.length).map (productAt E c G q))) =
      ∑ i : Fin (divisors).length, denote (q (castIndex i)) * (divisors).get i := by
  rw [denote_sum, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  exact (Fintype.sum_equiv (finCongr (List.length_map _))
    (fun i => denote (q (castIndex i)) * (divisors).get i) _
    (fun i => (productAt_denote E c G q i).symm)).symm

private def checkSupport (r : S) : Bool :=
  r.val.all fun e => decide (∀ i : Fin G.length, divides (leader E c (G.get i)).1 e.1 = false)

private theorem checkSupport_true (r : S) :
    checkSupport E c G r = true ↔ hasIndivisibleSupportValue m divisors (denote r) := by
  simp only [checkSupport, List.all_eq_true, decide_eq_true_eq, Bool.eq_false_iff, ne_eq, divides_true,
    leader_degree, hasIndivisibleSupportValue]
  constructor
  · intro h a ha i
    obtain ⟨e, he, rfl⟩ := (support_iff E c r a).mp ha
    rw [get_denote]
    exact h e he _
  · intro h e he
    apply (all_indices E c G (Q := fun i =>
      ¬m.degree (denote (G.get i)) ≤ Exponent.toFinsupp e.1)).mp
    intro i
    rw [← get_denote]
    exact h _ ((support_iff E c r _).mpr ⟨e, he, rfl⟩) i

private def checkBound (f p : S) : Bool :=
  eqb E c p (zero E c) || !c.less (leader E c f).1 (leader E c p).1

private theorem checkBound_true (f p : S) : checkBound E c f p = true ↔
    (denote p ≠ 0 → m.toSyn (m.degree (denote p)) ≤ m.toSyn (m.degree (denote f))) := by
  simp only [checkBound, Bool.or_eq_true, eqb_true, denote_zero, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    c.exact_lt, leader_degree, not_lt]
  tauto

def checkOutput (f : S) (q : Fin G.length → S) (r : S) : Bool :=
  eqb E c f (add E c (sum E c ((List.finRange G.length).map (productAt E c G q))) r) &&
  checkSupport E c G r &&
  (eqb E c f (zero E c) ||
    (decide (∀ i : Fin G.length, checkBound E c f (productAt E c G q i) = true) &&
      checkBound E c f r))

theorem output_check (f : S) (q : Fin G.length → S) (r : S) :
    checkOutput E c G f q r = true ↔ outputCorrect m divisors (denote f)
      (fun i => denote (q (castIndex i))) (denote r) := by
  simp only [checkOutput, Bool.and_eq_true, Bool.or_eq_true, eqb_true, denote_zero, denote_add,
    sum_products, checkSupport_true, checkBound_true, decide_eq_true_eq, outputCorrect]
  have aux := all_indices E c G (Q := fun i =>
    denote (productAt E c G q i) ≠ 0 →
      m.toSyn (m.degree (denote (productAt E c G q i))) ≤ m.toSyn (m.degree (denote f)))
  simp_rw [productAt_denote] at aux
  rw [aux]
  tauto

private def checkChain : List State → Bool
  | a :: b :: rest => checkStep E c G a b && checkChain (b :: rest)
  | _ => true

private theorem chain_check (hG : ∀ g ∈ G, denote g ≠ 0) (xs : List State) :
    checkChain E c G xs = true ↔ (xs.map (denoteState G)).IsChain (divisionStep m divisors) := by
  match xs with
  | [] => simp [checkChain]
  | [_] => simp [checkChain]
  | a :: b :: rest =>
      simp only [checkChain, Bool.and_eq_true, step_check E c G a b hG,
        chain_check hG (b :: rest), List.map_cons, List.isChain_cons_cons]

private def start (f : S) : State := ⟨f, fun _ => zero E c, zero E c⟩
private def finish (q : Fin G.length → S) (r : S) : State := ⟨zero E c, q, r⟩
private def checkEndpoint (s : State) (a : Option State) : Bool :=
  (a.map fun x => eqState E c G x s).getD false

private theorem endpoint_check (s : State) (a : Option State) :
    checkEndpoint E c G s a = true ↔ a.map (denoteState G) = some (denoteState G s) := by
  cases a <;> simp [checkEndpoint]

private def checkDivisors : Bool := G.all fun g => !eqb E c g (zero E c)

private theorem divisors_check : checkDivisors E c G = true ↔ ∀ g ∈ G, denote g ≠ 0 := by
  simp only [checkDivisors, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eqb_true, denote_zero]

def checkTrace (f : S) (xs : List State) (q : Fin G.length → S) (r : S) : Bool :=
  checkDivisors E c G && checkEndpoint E c G (start E c G f) xs.head? &&
    checkChain E c G xs && checkEndpoint E c G (finish E c G q r) xs.getLast?

theorem trace_check (f : S) (xs : List State) (q : Fin G.length → S) (r : S) :
    checkTrace E c G f xs q r = true ↔
      isDivisionTrace m divisors (denote f) (xs.map (denoteState G))
        (fun i => denote (q (castIndex i))) (denote r) := by
  change _ ↔ isDivisionTraceValue m divisors (denote f) (xs.map (denoteState G)) _ _
  simp only [checkTrace, Bool.and_eq_true, divisors_check, endpoint_check, isDivisionTraceValue,
    nonzero_map_iff, start, finish, denoteState, denote_zero, List.head?_map, List.getLast?_map]
  -- Retain the nonzero-divisor condition while interpreting the chain.
  by_cases hG : ∀ g ∈ G, denote g ≠ 0
  · rw [chain_check E c G hG]
    tauto
  · tauto

private structure Tail (a : State) where
  states : List State
  q : Fin G.length → S
  r : S
  head_eq : states.head? = some a
  chain_eq : (states.map (denoteState G)).IsChain (divisionStep m divisors)
  last_eq : (states.map (denoteState G)).getLast? = some (denoteState G (finish E c G q r))

set_option maxHeartbeats 1000000 in
private def run (hG : ∀ g ∈ G, denote g ≠ 0) (a : State) : Tail E c G a :=
  match h : step E c G a with
  | none =>
    ⟨[a], a.quotients, a.remainder, rfl, List.IsChain.singleton _, by
      simp only [List.map_cons, List.map_nil, List.getLast?_singleton,
        denoteState, finish, denote_zero, (step_terminal E c G a).mp h]⟩
  | some b =>
    let rest := run hG b
    have hn : rest.states ≠ [] := fun he => by
      simpa [he] using rest.head_eq
    ⟨a :: rest.states, rest.q, rest.r, rfl,
      rest.chain_eq.cons (by
        intro x hx
        rw [List.head?_map, rest.head_eq] at hx
        have he : denoteState G b = x := by simpa using hx
        subst x
        exact step_sound E c G a b hG h),
      by simpa only [List.map_cons, List.getLast?_cons_of_ne_nil (fun he => hn (List.map_eq_nil_iff.mp he))]
        using rest.last_eq⟩
termination_by wellFounded_lt.wrap (m.toWithBotSyn (m.withBotDegree (denote a.pending)))
decreasing_by
  have hs := step_sound _ _ _ a b hG h
  have hd := divisionStepDescends _ _ ((nonzero_map_iff _ _ _).mpr hG) hs
  exact hd

def divide (f : S) (hG : ∀ g ∈ G, denote g ≠ 0) :=
  let out := run E c G hG (start E c G f)
  (out.states, out.q, out.r)

theorem divide_correct (f : S) (hG : ∀ g ∈ G, denote g ≠ 0) :
    let (states, q, r) := divide E c G f hG
    checkTrace E c G f states q r = true ∧ checkOutput E c G f q r = true := by
  let out := run E c G hG (start E c G f)
  change checkTrace E c G f out.states out.q out.r = true ∧
    checkOutput E c G f out.q out.r = true
  have trace : isDivisionTrace m divisors (denote f) (out.states.map (denoteState G))
      (fun i => denote (out.q (castIndex i))) (denote out.r) := by
    refine ⟨(nonzero_map_iff E c G).mpr hG, ?_, out.chain_eq, ?_⟩
    · rw [List.head?_map, out.head_eq]
      simp [denoteState, start]
    · simpa only [denoteState, finish, denote_zero] using out.last_eq
  exact ⟨(trace_check E c G f out.states out.q out.r).mpr trace,
    (output_check E c G f out.q out.r).mpr (divisionTraceCorrect m divisors trace)⟩

end Step

/-- These algorithms run on finite sparse data and use only the supplied coefficient
operations, monomial comparisons, and finite searches, with verified descent for division. -/
def algorithms (E : EffectiveField K) (c : Comparison m) : DivisionAlgorithms m E c where
  step := step E c
  checkStep := checkStep E c
  checkOutput := checkOutput E c
  checkTrace := checkTrace E c
  divide := divide E c
  step_terminal := step_terminal E c
  step_sound := step_sound E c
  step_check := step_check E c
  output_check := fun G f q r _ => output_check E c G f q r
  trace_check := trace_check E c
  divide_correct := divide_correct E c

end CodedDivision

theorem effectiveDivision : Specs.GEO02.Division.effectiveDivision.{u,v} := by
  intro n K _ m E c
  exact ⟨CodedDivision.algorithms E c⟩

end JointGeometry.Groebner
