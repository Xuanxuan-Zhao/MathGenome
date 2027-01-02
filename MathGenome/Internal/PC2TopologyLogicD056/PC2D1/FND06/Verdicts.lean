import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Verdicts
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelLevels

namespace PC2D1.FND06.Verdicts
open Ordinal TopologicalSpace BorelLevels Set
universe u
variable {X : Type u} {P : Set X → Prop} {s t : Set X}

theorem BooleanClosure.inter (hs : BooleanClosure P s) (ht : BooleanClosure P t) :
    BooleanClosure P (s ∩ t) := by
  simpa only [compl_union, compl_compl] using (hs.compl.union ht.compl).compl

private theorem boundedAll (A : ℕ → Set X) (h : ∀ i, BooleanClosure P (A i)) (n : ℕ) :
    BooleanClosure P {x | ∀ i < n, x ∈ A i} := by
  induction n with
  | zero => simpa using (BooleanClosure.empty (P := P)).compl
  | succ n ih =>
    convert ih.inter (h n) using 1
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, Nat.forall_lt_succ_right]

private theorem boundedSome (A : ℕ → Set X) (h : ∀ i, BooleanClosure P (A i)) (n : ℕ) :
    BooleanClosure P {x | ∃ i < n, x ∈ A i} := by
  simpa [Set.compl_ofPred] using (boundedAll (fun i => (A i)ᶜ) (fun i => (h i).compl) n).compl

variable [TopologicalSpace X] [MetrizableSpace X] {ξ η : Ordinal.{0}}

private theorem decompose (h : 1 < ξ) (hs : Additive (ξ + 1) s) :
    ∃ A : ℕ → ℕ → Set X, (∀ i j, Lower ξ (A i j)) ∧
      ∀ x, x ∈ s ↔ ∃ i, ∀ j, x ∈ A i j := by
  obtain ⟨a,ha,rfl⟩ := (additive_iff (h.trans (Order.lt_succ ξ))).mp hs
  have parts (i : ℕ) : ∃ b : ℕ → Set X, (∀ j, Lower ξ (b j)) ∧
      ∀ x, x ∈ a i ↔ ∀ j, x ∈ b j := by
    obtain ⟨k,hk,ek,hak⟩ := ha i
    have hc : Additive ξ (a i)ᶜ := by
      rcases (Order.lt_succ_iff.mp ek).eq_or_lt with rfl | e
      · exact hak
      · exact additive_raise hk e hak
    obtain ⟨b,hb,eb⟩ := (additive_iff h).mp hc
    refine ⟨fun j => (b j)ᶜ,fun j => hb j,fun x => ?_⟩
    have e := Set.ext_iff.mp eb x
    simpa only [mem_iUnion, mem_compl_iff, not_exists, not_not] using (not_congr e).symm
  choose A hA eA using parts
  exact ⟨A,hA,fun x => by simp only [mem_iUnion,eA]⟩

private def survives (A : ℕ → ℕ → Set X) (n i : ℕ) : Set X :=
  {x | ∀ j < n, x ∈ A i j}

omit [TopologicalSpace X] [MetrizableSpace X] in
private theorem eliminated (A : ℕ → ℕ → Set X) (x : X)
    (hx : ¬ ∃ i, ∀ j, x ∈ A i j) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i < k, x ∉ survives A n i := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨j,hj⟩ := not_forall.mp (fun h => hx ⟨k,h⟩ : ¬ ∀ j, x ∈ A k j)
    refine ⟨max N (j+1),fun n hn i hi => ?_⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | e
    · exact fun hi => hj (hi j (le_trans (le_max_right _ _) hn))
    · exact hN n (le_trans (le_max_left _ _) hn) i e

/-- Compare the first surviving indices, breaking ties in favor of membership. -/
theorem approximate : Expected.approximate.{u} := by
  intro X _ _ ξ h _ s hs
  obtain ⟨A,hA,eA⟩ := decompose h hs.1
  obtain ⟨B,hB,eB⟩ := decompose h hs.2
  let win (n i : ℕ) := survives A n i ∩ {x | ∀ j < i, x ∉ survives B n j}
  refine ⟨fun n => {x | ∃ i < n, x ∈ win n i},fun n => boundedSome (win n) ?_ n,?_⟩
  · intro i
    exact (boundedAll (A i) (fun j => .atom (hA i j)) n).inter
      (boundedAll (fun j => (survives B n j)ᶜ)
        (fun j => (boundedAll (B j) (fun k => BooleanClosure.atom (P := Lower ξ) (hB j k)) n).compl) i)
  intro x
  by_cases hx : x ∈ s
  · obtain ⟨i,hi⟩ := (eA x).mp hx
    obtain ⟨N,hN⟩ := eliminated B x (fun hb => (eB x).mpr hb hx) i
    exact ⟨max N (i+1),fun n hn => iff_of_true
      ⟨i,le_trans (le_max_right _ _) hn,fun j _ => hi j,hN n (le_trans (le_max_left _ _) hn)⟩ hx⟩
  · obtain ⟨i,hi⟩ := (eB x).mp hx
    obtain ⟨N,hN⟩ := eliminated A x (fun ha => hx ((eA x).mpr ha)) (i+1)
    refine ⟨N,fun n hn => iff_of_false ?_ hx⟩
    rintro ⟨j,_,hj,hj'⟩
    rcases le_or_gt j i with e | e
    · exact hN n hn j (Nat.lt_succ_of_le e) hj
    · exact hj' i e (fun k _ => hi k)

private theorem ambEmpty (h : 1 ≤ η) : Ambiguous (η+1) (∅ : Set X) :=
  higher (ξ := 1) le_rfl (h.trans_lt (Order.lt_succ η)) (.inl (additive_one.mpr isOpen_empty))

omit [MetrizableSpace X] in
private theorem ambCompl (h : Ambiguous η s) : Ambiguous η sᶜ :=
  ⟨h.2,by simpa [BorelLevels.Multiplicative] using h.1⟩

private theorem ambUnion (h : 1 ≤ η) (hs : Ambiguous (η+1) s) (ht : Ambiguous (η+1) t) :
    Ambiguous (η+1) (s ∪ t) := by
  have e := h.trans (Order.lt_succ η).le
  refine ⟨additive_union e hs.1 ht.1,?_⟩
  unfold BorelLevels.Multiplicative
  rw [compl_union]
  exact additive_inter e hs.2 ht.2

private theorem bound (h : 1 < ξ) (hs : BooleanClosure (Lower ξ) s) :
    ∃ η, 1 ≤ η ∧ η < ξ ∧ ∀ k ≥ η, Ambiguous (k+1) s := by
  induction hs with
  | atom ha =>
    obtain ⟨η,hη,e,a⟩ := ha
    exact ⟨η,hη,e,fun k hk => higher hη (hk.trans_lt (Order.lt_succ k)) (.inl a)⟩
  | empty => exact ⟨1,le_rfl,h,fun _ hk => ambEmpty hk⟩
  | compl _ ih =>
    obtain ⟨η,hη,e,a⟩ := ih
    exact ⟨η,hη,e,fun k hk => ambCompl (a k hk)⟩
  | union _ _ ih it =>
    obtain ⟨i,hi,ei,a⟩ := ih
    obtain ⟨j,hj,ej,b⟩ := it
    refine ⟨max i j,hi.trans (le_max_left _ _),max_lt ei ej,fun k hk => ?_⟩
    obtain ⟨u,v⟩ := max_le_iff.mp hk
    exact ambUnion (hi.trans u) (a k u) (b k v)

theorem simultaneous : Expected.simultaneous.{u} := by
  classical
  intro X _ _ ξ h _ F hF
  have aux : ∃ η, 1 ≤ η ∧ η < ξ ∧ ∀ k ≥ η, ∀ s ∈ F, Ambiguous (k+1) s := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,le_rfl,h,by simp⟩
    | @insert s F _ ih =>
      obtain ⟨i,hi,ei,a⟩ := bound h (hF s (Finset.mem_insert_self _ _))
      obtain ⟨j,hj,ej,b⟩ := ih (fun t ht => hF t (Finset.mem_insert_of_mem ht))
      refine ⟨max i j,hi.trans (le_max_left _ _),max_lt ei ej,fun k hk t ht => ?_⟩
      obtain ⟨u,v⟩ := max_le_iff.mp hk
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact a k u
      · exact b k v t ht
  obtain ⟨η,hη,e,a⟩ := aux
  refine ⟨η,hη,e,fun t ht => ?_⟩
  induction ht with
  | atom ha => exact a η le_rfl _ ha
  | empty => exact ambEmpty hη
  | compl _ ih => exact ambCompl ih
  | union _ _ ih it => exact ambUnion hη ih it

end PC2D1.FND06.Verdicts
