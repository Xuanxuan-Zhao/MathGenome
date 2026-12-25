import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FGLMDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_07_Complement

namespace JointGeometry.FGLM

universe u v

variable {K : Type u} {n D : ℕ}

private def AcceptedMonomial (s : State K n D) (a : Monomial n) : Prop :=
  ∃ b ∈ s.accepted, b.monomial = a

private def DivisibleByHead (s : State K n D) (a : Monomial n) : Prop :=
  ∃ g ∈ s.relations, g.head ≤ a

private def Seen (s : State K n D) (a : Monomial n) : Prop :=
  a ∈ s.frontier ∨ AcceptedMonomial s a ∨ DivisibleByHead s a

/-- The unit and the variable multiples of every acceptance are accounted for.
A multiple of a recorded head counts as accounted for even after pruning. -/
private def CandidatesAccountedFor (s : State K n D) : Prop :=
  Seen s 0 ∧ ∀ b ∈ s.accepted, ∀ i, Seen s (variableMultiple b.monomial i)

private structure QueueInvariant (order : MonomialOrder.{0, v} (Fin n))
    (s : State K n D) : Prop where
  acceptedEarlier : ∀ b ∈ s.accepted, ∀ a ∈ s.frontier,
    order.toSyn b.monomial < order.toSyn a
  headsEarlier : ∀ g ∈ s.relations, ∀ a ∈ s.frontier,
    order.toSyn g.head < order.toSyn a
  acceptedIndivisible : ∀ b ∈ s.accepted, ∀ g ∈ s.relations, ¬ g.head ≤ b.monomial
  headIncomparable : s.relations.Pairwise (fun g h => ¬ g.head ≤ h.head ∧ ¬ h.head ≤ g.head)
  candidates : CandidatesAccountedFor s

private theorem le_variableMultiple (a : Monomial n) (i : Fin n) :
    a ≤ variableMultiple a i := le_self_add

private theorem lt_variableMultiple (order : MonomialOrder.{0, v} (Fin n))
    (a : Monomial n) (i : Fin n) :
    order.toSyn a < order.toSyn (variableMultiple a i) := by
  apply order.toSyn_strictMono
  refine lt_of_le_of_ne (le_variableMultiple a i) ?_
  intro h
  have hi := congrArg (fun b : Monomial n => b i) h
  simp [variableMultiple, Specs.GEO02.FGLMDefs.variableMultipleValue] at hi

private theorem advanceCandidates {before after : State K n D} {a : Monomial n}
    {pending : List (Monomial n)} (hfront : before.frontier = a :: pending)
    (keepPending : ∀ b ∈ pending, b ∈ after.frontier)
    (keepAccepted : ∀ b ∈ before.accepted, b ∈ after.accepted)
    (keepRelations : ∀ g ∈ before.relations, g ∈ after.relations)
    (processed : Seen after a)
    (newMultiples : ∀ b ∈ after.accepted, b ∉ before.accepted →
      ∀ i, Seen after (variableMultiple b.monomial i))
    (accounted : CandidatesAccountedFor before) : CandidatesAccountedFor after := by
  have keepSeen (b : Monomial n) (hs : Seen before b) : Seen after b := by
    rcases hs with hp | ⟨s, hs, hm⟩ | ⟨g, hg, hd⟩
    · rw [hfront, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact processed
      · exact Or.inl (keepPending b hp)
    · exact Or.inr (Or.inl ⟨s, keepAccepted s hs, hm⟩)
    · exact Or.inr (Or.inr ⟨g, keepRelations g hg, hd⟩)
  refine ⟨keepSeen 0 accounted.1, ?_⟩
  intro b hb i
  by_cases h : b ∈ before.accepted
  · exact keepSeen _ (accounted.2 b h i)
  · exact newMultiples b hb h i

private theorem invariantStep [Field K] {input : Input.{u, v} K n D}
    {before after : State K n D} {outcome : TestOutcome K n before.accepted.length}
    (hs : step input before outcome after) (inv : QueueInvariant input.order before) :
    QueueInvariant input.order after := by
  rcases hs with ⟨sorted, a, pending, hfront, hstep⟩
  have earlierPending (b : Monomial n) (hb : b ∈ pending) :
      input.order.toSyn a < input.order.toSyn b := by
    change List.Pairwise (fun x y => input.order.toSyn x < input.order.toSyn y)
      before.frontier at sorted
    rw [hfront, List.pairwise_cons] at sorted
    exact sorted.1 b hb
  have ha : a ∈ before.frontier := by rw [hfront]; exact List.mem_cons_self
  cases outcome with
  | skip =>
      rcases hstep with ⟨pruned, rfl⟩
      refine ⟨?_, ?_, inv.acceptedIndivisible, inv.headIncomparable, ?_⟩
      · exact fun b hb x hx => inv.acceptedEarlier b hb x
          (hfront ▸ List.mem_cons_of_mem a hx)
      · exact fun g hg x hx => inv.headsEarlier g hg x
          (hfront ▸ List.mem_cons_of_mem a hx)
      · exact advanceCandidates hfront (fun _ h => h) (fun _ h => h) (fun _ h => h)
          (Or.inr (Or.inr pruned)) (fun _ h hn => (hn h).elim) inv.candidates
  | dependent source coefficients =>
      rcases hstep with ⟨unpruned, _, _, rfl⟩
      let newRelation := dependenceRelation a before.accepted coefficients
      change ¬ DivisibleByHead before a at unpruned
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro b hb x hx
        exact (inv.acceptedEarlier b hb a ha).trans (earlierPending x hx)
      · intro g hg x hx
        change g ∈ before.relations ++ [newRelation] at hg
        rcases List.mem_append.mp hg with hg | hg
        · exact (inv.headsEarlier g hg a ha).trans (earlierPending x hx)
        · obtain rfl := List.mem_singleton.mp hg
          exact earlierPending x hx
      · intro b hb g hg
        change g ∈ before.relations ++ [newRelation] at hg
        rcases List.mem_append.mp hg with hg | hg
        · exact inv.acceptedIndivisible b hb g hg
        · obtain rfl := List.mem_singleton.mp hg
          exact fun hd => (not_le_of_gt (inv.acceptedEarlier b hb a ha))
            (input.order.toSyn_monotone hd)
      · change (before.relations ++ [newRelation]).Pairwise _
        refine List.pairwise_append.mpr ⟨inv.headIncomparable, by simp, ?_⟩
        intro g hg h hh
        obtain rfl := List.mem_singleton.mp hh
        exact ⟨fun hd => unpruned ⟨g, hg, hd⟩, fun hd =>
          (not_le_of_gt (inv.headsEarlier g hg a ha)) (input.order.toSyn_monotone hd)⟩
      · have processed : Seen (⟨pending, before.accepted, before.relations ++ [newRelation]⟩ :
            State K n D) a :=
          Or.inr (Or.inr ⟨newRelation, List.mem_append_right _ (by simp), le_rfl⟩)
        exact advanceCandidates hfront (fun _ h => h) (fun _ h => h)
          (fun _ h => List.mem_append_left _ h) processed
          (fun _ h hn => (hn h).elim) inv.candidates
  | independent source =>
      rcases hstep with ⟨unpruned, _, _, enqueued, accepted, relations⟩
      let newAcceptance : Accepted K n D := ⟨a, sourceColumn input before.accepted source⟩
      change after.accepted = before.accepted ++ [newAcceptance] at accepted
      change ¬ DivisibleByHead before a at unpruned
      have newPending (b : Monomial n) (hb : b ∈ after.frontier) :
          input.order.toSyn a < input.order.toSyn b := by
        rcases (enqueued.2 b).mp hb with hp | ⟨i, rfl⟩
        · exact earlierPending b hp
        · exact lt_variableMultiple input.order a i
      refine ⟨?_, ?_, ?_, relations ▸ inv.headIncomparable, ?_⟩
      · intro b hb x hx
        rw [accepted, List.mem_append] at hb
        rcases hb with hb | hb
        · exact (inv.acceptedEarlier b hb a ha).trans (newPending x hx)
        · obtain rfl := List.mem_singleton.mp hb
          exact newPending x hx
      · intro g hg x hx
        rw [relations] at hg
        exact (inv.headsEarlier g hg a ha).trans (newPending x hx)
      · intro b hb g hg
        rw [accepted, List.mem_append] at hb
        rw [relations] at hg
        rcases hb with hb | hb
        · exact inv.acceptedIndivisible b hb g hg
        · obtain rfl := List.mem_singleton.mp hb
          exact fun hd => unpruned ⟨g, hg, hd⟩
      · apply advanceCandidates hfront
        · exact fun b hb => (enqueued.2 b).mpr (Or.inl hb)
        · exact fun b hb => accepted ▸ List.mem_append_left [newAcceptance] hb
        · exact fun g hg => relations ▸ hg
        · exact Or.inr (Or.inl ⟨newAcceptance, accepted ▸ List.mem_append_right _ (by simp), rfl⟩)
        · intro b hb hn i
          rw [accepted, List.mem_append] at hb
          rcases hb with hb | hb
          · exact (hn hb).elim
          · obtain rfl := List.mem_singleton.mp hb
            exact Or.inl ((enqueued.2 _).mpr (Or.inr ⟨i, rfl⟩))
        · exact inv.candidates

private theorem allMonomials {P : Monomial n → Prop} (zero : P 0)
    (next : ∀ a i, P a → P (variableMultiple a i)) (a : Monomial n) : P a := by
  refine Finsupp.induction₂ a zero ?_
  intro i k b _ hk hb
  clear hk
  induction k with
  | zero => simpa using hb
  | succ k ih =>
      simpa only [variableMultiple, Specs.GEO02.FGLMDefs.variableMultipleValue,
        Nat.succ_eq_add_one, Finsupp.single_add, add_assoc] using next (b + Finsupp.single i k) i ih

/-- Completion identifies the accepted monomials and gives incomparable relation heads. -/
theorem completedRunComplement [Field K] {input : Input.{u, v} K n D}
    {final : State K n D}
    (run : _root_.Relation.ReflTransGen (fun before after : State K n D =>
      ∃ outcome : TestOutcome K n before.accepted.length, step input before outcome after)
      (initial K n D) final)
    (empty : final.frontier = []) :
    (∀ a : Monomial n, (∃ s ∈ final.accepted, s.monomial = a) ↔
      ∀ g ∈ final.relations, ¬ g.head ≤ a) ∧
    final.relations.Pairwise (fun g h => ¬ g.head ≤ h.head ∧ ¬ h.head ≤ g.head) := by
  revert empty
  have invariant : QueueInvariant input.order final := by
    induction run with
    | refl =>
        refine ⟨?_, ?_, ?_, List.Pairwise.nil, ?_⟩
        · simp [initial, Specs.GEO02.FGLMDefs.initialValue]
        · simp [initial, Specs.GEO02.FGLMDefs.initialValue]
        · simp [initial, Specs.GEO02.FGLMDefs.initialValue]
        · refine ⟨Or.inl (by simp [initial, Specs.GEO02.FGLMDefs.initialValue]), ?_⟩
          simp [initial, Specs.GEO02.FGLMDefs.initialValue]
    | tail _ hs ih =>
        obtain ⟨outcome, hstep⟩ := hs
        exact invariantStep hstep ih
  intro empty
  have dispose {a : Monomial n} (h : Seen final a) :
      AcceptedMonomial final a ∨ DivisibleByHead final a := by
    rcases h with hf | h
    · simp [empty] at hf
    · exact h
  have all (a : Monomial n) : AcceptedMonomial final a ∨ DivisibleByHead final a := by
    refine allMonomials (P := fun b => AcceptedMonomial final b ∨ DivisibleByHead final b)
      (dispose invariant.candidates.1) ?_ a
    intro b i hb
    rcases hb with ⟨s, hs, rfl⟩ | ⟨g, hg, hd⟩
    · exact dispose (invariant.candidates.2 s hs i)
    · exact Or.inr ⟨g, hg, hd.trans (le_variableMultiple b i)⟩
  refine ⟨?_, invariant.headIncomparable⟩
  intro a
  constructor
  · rintro ⟨s, hs, rfl⟩ g hg
    exact invariant.acceptedIndivisible s hs g hg
  · intro h
    rcases all a with ha | ⟨g, hg, hd⟩
    · exact ha
    · exact (h g hg hd).elim

end JointGeometry.FGLM
