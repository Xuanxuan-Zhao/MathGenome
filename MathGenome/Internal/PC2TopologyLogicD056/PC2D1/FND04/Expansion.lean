import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Expansion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.Expansion
open FirstOrder FOL Sequents Structural Function
open private invconj invdisj invimp invall invex moveLeaf chooseFresh from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_01
open private tfree from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
universe u v

namespace Interface
def qf := @Expansion.qf
def Prenex := @Expansion.Prenex
def Ordered := @Expansion.Ordered
def completed := @Expansion.completed
end Interface

variable {L : Language.{u,v}} {A B F : Pure L} {I S T : Finset Nat}
    {l k : List (Pure L)} {Γ Δ Ξ Λ Ω : Context L} {σ : Nat → Term L}

theorem qf_subst (A : Pure L) (σ : Nat → Term L) : qf (A.subst σ) = qf A := by
  induction A <;> simp_all [Formula.subst, qf]

theorem prenex_subst (A : Pure L) (σ : Nat → Term L) (h : Prenex A) :
    Prenex (A.subst σ) := by
  induction A generalizing σ <;> simp_all [Prenex, Formula.subst, qf, qf_subst]

theorem Ordered.pre (d : Ordered F I l S) : ∀ A ∈ l, Prenex A := by
  induction d with
  | start _ p => simpa using p
  | all _ m b _ ih =>
    simp only [List.forall_mem_cons]
    exact ⟨prenex_subst _ _ (by simpa [Prenex] using ih _ m), ih⟩
  | ex _ m t _ ih =>
    simp only [List.forall_mem_cons]
    exact ⟨prenex_subst _ _ (by simpa [Prenex] using ih _ m), ih⟩

private def Flat (Γ : Context L) := ∀ ⦃A⦄, A ∈ Γ → qf A = true

variable [DecidableEq (Pure L)]

private theorem Flat.add (h : Flat Γ) (a : qf A = true) : Flat (insert A Γ) := by
  intro C m
  rcases Finset.mem_insert.mp m with rfl | m
  · exact a
  exact h m

private theorem prior (r : Flat Λ) (m : A ∈ Λ ∪ l.toFinset)
    (h : qf A = false) : A ∈ l := by
  rcases Finset.mem_union.mp m with a | a
  · simp [r a] at h
  exact List.mem_toFinset.mp a

private theorem matrix (d : Ordered F I l S) (r : Flat Λ) (m : A ∈ Λ ∪ l.toFinset)
    (h : Prenex A → qf A = true) : qf A = true := by
  rcases Finset.mem_union.mp m with a | a
  · exact r a
  exact h (d.pre _ (List.mem_toFinset.mp a))

private theorem retain (m : A ∈ Λ ∪ l.toFinset) (a : qf A = true)
    (sub : Λ ⊆ Ω) (c : completed l ⊆ Ω) : A ∈ Ω := by
  rcases Finset.mem_union.mp m with b | b
  · exact sub b
  exact c (Finset.mem_filter.mpr ⟨b,a⟩)

private theorem grow (h : Covers σ Δ (Λ ∪ l.toFinset)) (sub : l.toFinset ⊆ k.toFinset) :
    Covers σ Δ (Λ ∪ k.toFinset) := by
  intro C m
  obtain ⟨D,n,e⟩ := h m
  exact ⟨D, Finset.union_subset_union (Finset.Subset.refl _) sub n,e⟩

private theorem addR (h : Covers σ Δ (Λ ∪ l.toFinset)) (a : (A.subst σ).Alpha B) :
    Covers σ (insert A Δ) (insert B Λ ∪ l.toFinset) := by
  rw [Finset.insert_union]
  exact h.add a

private theorem record (h : Covers σ Δ (Λ ∪ l.toFinset)) (a : (A.subst σ).Alpha B) :
    Covers σ (insert A Δ) (Λ ∪ (B :: l).toFinset) := by
  rw [List.toFinset_cons, Finset.union_insert]
  exact h.add a

private theorem keep (s : l.toFinset ⊆ k.toFinset) (c : completed k ⊆ Ω) :
    completed l ⊆ Ω := by
  intro A a
  obtain ⟨b,e⟩ := Finset.mem_filter.mp a
  exact c (Finset.mem_filter.mpr ⟨s b,e⟩)

private def Uses (σ : Nat → Term L) (S : Finset Nat) :=
  ∀ i, (σ i).varFinset ⊆ S

omit [DecidableEq (Pure L)] in
private theorem Uses.more (h : Uses σ S) (s : S ⊆ T) : Uses σ T :=
  fun i => Finset.Subset.trans (h i) s

omit [DecidableEq (Pure L)] in
private theorem Uses.term (h : Uses σ S) (t : Term L) : (t.subst σ).varFinset ⊆ S := by
  intro i m
  obtain ⟨j,_,e⟩ := (tfree t σ i).mp m
  exact h j e

omit [DecidableEq (Pure L)] in
private theorem Uses.rename (h : Uses σ S) (a b : Nat) :
    Uses (update σ a (.var b)) (insert b S) := by
  intro i
  by_cases e : i = a
  · simp [e]
  rw [update_of_ne e]
  exact (h.more (Finset.subset_insert _ _)) i

private def Result (F : Pure L) (I : Finset Nat) (l : List (Pure L)) (S : Finset Nat)
    (Ξ Λ : Context L) : Prop :=
  ∃ k T, Nonempty (Ordered F I k T) ∧ l.toFinset ⊆ k.toFinset ∧ S ⊆ T ∧
    ∀ Ω : Context L, Λ ⊆ Ω → completed k ⊆ Ω → Nonempty (LKFree Ξ Ω)

private theorem Result.back (h : Result F I (A :: l) T Ξ Λ) (s : S ⊆ T) :
    Result F I l S Ξ Λ := by
  obtain ⟨k,U,o,e,f,g⟩ := h
  rw [List.toFinset_cons] at e
  exact ⟨k,U,o,Finset.Subset.trans (Finset.subset_insert ..) e,Finset.Subset.trans s f,g⟩

set_option maxHeartbeats 1200000 in
private theorem traverse (p : LK false Γ Δ) (d : Ordered F I l S)
    (w : Uses σ S) (gl : Flat Ξ) (gr : Flat Λ)
    (left : Covers σ Γ Ξ) (right : Covers σ Δ (Λ ∪ l.toFinset)) :
    Result F I l S Ξ Λ := by
  induction p generalizing l S σ Ξ Λ with
  | leaf h =>
    refine ⟨l,S,⟨d⟩,Finset.Subset.refl _,Finset.Subset.refl _,?_⟩
    intro Ω sub c
    refine ⟨.leaf ?_⟩
    rcases moveLeaf h left right with b | ⟨A,m,a,n⟩
    · exact .inl b
    exact .inr ⟨A,m,a,retain n (gl m) sub c⟩
  | conjL h p ip =>
    obtain ⟨P,m,e⟩ := left h
    obtain ⟨u,v,rfl,a,b⟩ := invconj e
    have ⟨qa,qb⟩ := Bool.and_eq_true_iff.mp (gl m)
    obtain ⟨k,T,o,s,t,g⟩ := ip d w ((gl.add qb).add qa) gr ((left.add b).add a) right
    refine ⟨k,T,o,s,t,?_⟩
    intro Ω sub c
    obtain ⟨p1⟩ := g Ω sub c
    exact ⟨.conjL m p1⟩
  | conjR h p q ip iq =>
    obtain ⟨P,m,e⟩ := right h
    obtain ⟨u,v,rfl,a,b⟩ := invconj e
    have z := matrix d gr m (by simp [Prenex])
    have ⟨qa,qb⟩ := Bool.and_eq_true_iff.mp z
    obtain ⟨k,T,⟨o⟩,s,t,g⟩ := ip d w gl (gr.add qa) left (addR right a)
    obtain ⟨j,U,o',s',t',f⟩ := iq o (w.more t) gl (gr.add qb) left (addR (grow right s) b)
    have sj := Finset.Subset.trans s s'
    refine ⟨j,U,o',sj,Finset.Subset.trans t t',?_⟩
    intro Ω sub c
    obtain ⟨p1⟩ := g (insert u Ω) (Finset.insert_subset_insert _ sub)
      (Finset.Subset.trans (keep s' c) (Finset.subset_insert ..))
    obtain ⟨q1⟩ := f (insert v Ω) (Finset.insert_subset_insert _ sub)
      (Finset.Subset.trans c (Finset.subset_insert ..))
    exact ⟨.conjR (retain m z sub (keep sj c)) p1 q1⟩
  | disjL h p q ip iq =>
    obtain ⟨P,m,e⟩ := left h
    obtain ⟨u,v,rfl,a,b⟩ := invdisj e
    have ⟨qa,qb⟩ := Bool.and_eq_true_iff.mp (gl m)
    obtain ⟨k,T,⟨o⟩,s,t,g⟩ := ip d w (gl.add qa) gr (left.add a) right
    obtain ⟨j,U,o',s',t',f⟩ := iq o (w.more t) (gl.add qb) gr (left.add b) (grow right s)
    refine ⟨j,U,o',Finset.Subset.trans s s',Finset.Subset.trans t t',?_⟩
    intro Ω sub c
    obtain ⟨p1⟩ := g Ω sub (keep s' c)
    obtain ⟨q1⟩ := f Ω sub c
    exact ⟨.disjL m p1 q1⟩
  | disjR h p ip =>
    obtain ⟨P,m,e⟩ := right h
    obtain ⟨u,v,rfl,a,b⟩ := invdisj e
    have z := matrix d gr m (by simp [Prenex])
    have ⟨qa,qb⟩ := Bool.and_eq_true_iff.mp z
    obtain ⟨k,T,o,s,t,g⟩ := ip d w gl ((gr.add qb).add qa) left (addR (addR right b) a)
    refine ⟨k,T,o,s,t,?_⟩
    intro Ω sub c
    obtain ⟨p1⟩ := g (insert u (insert v Ω))
      (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ sub))
      (Finset.Subset.trans c (Finset.Subset.trans (Finset.subset_insert ..) (Finset.subset_insert ..)))
    exact ⟨.disjR (retain m z sub (keep s c)) p1⟩
  | impL h p q ip iq =>
    obtain ⟨P,m,e⟩ := left h
    obtain ⟨u,v,rfl,a,b⟩ := invimp e
    have ⟨qa,qb⟩ := Bool.and_eq_true_iff.mp (gl m)
    obtain ⟨k,T,⟨o⟩,s,t,g⟩ := ip d w gl (gr.add qa) left (addR right a)
    obtain ⟨j,U,o',s',t',f⟩ := iq o (w.more t) (gl.add qb) gr (left.add b) (grow right s)
    refine ⟨j,U,o',Finset.Subset.trans s s',Finset.Subset.trans t t',?_⟩
    intro Ω sub c
    obtain ⟨p1⟩ := g (insert u Ω) (Finset.insert_subset_insert _ sub)
      (Finset.Subset.trans (keep s' c) (Finset.subset_insert ..))
    obtain ⟨q1⟩ := f Ω sub c
    exact ⟨.impL m p1 q1⟩
  | impR h p ip =>
    obtain ⟨P,m,e⟩ := right h
    obtain ⟨u,v,rfl,a,b⟩ := invimp e
    have z := matrix d gr m (by simp [Prenex])
    have ⟨qa,qb⟩ := Bool.and_eq_true_iff.mp z
    obtain ⟨k,T,o,s,t,g⟩ := ip d w (gl.add qa) (gr.add qb) (left.add a) (addR right b)
    refine ⟨k,T,o,s,t,?_⟩
    intro Ω sub c
    obtain ⟨p1⟩ := g (insert v Ω) (Finset.insert_subset_insert _ sub)
      (Finset.Subset.trans c (Finset.subset_insert ..))
    exact ⟨.impR (retain m z sub (keep s c)) p1⟩
  | allL h t p ip =>
    obtain ⟨P,m,e⟩ := left h
    obtain ⟨u,v,rfl,_⟩ := invall e
    exact Bool.false_ne_true (gl m) |>.elim
  | exL h a ha p ip =>
    obtain ⟨P,m,e⟩ := left h
    obtain ⟨u,v,rfl,_⟩ := invex e
    exact Bool.false_ne_true (gl m) |>.elim
  | exR h t p ip =>
    obtain ⟨P,m,e⟩ := right h
    obtain ⟨u,v,rfl,z⟩ := invex e
    have o := d.ex (prior gr m rfl) (t.subst σ) (w.term t)
    exact (ip o w gl gr left (record right (z t))).back (Finset.Subset.refl _)
  | allR h a ha p ip =>
    obtain ⟨b,hb,_⟩ := chooseFresh S ∅
    have ll := left.change (a := a) (fun m => ha (Finset.mem_union_left _ m)) b
    have rr := right.change (a := a) (fun m => ha (Finset.mem_union_right _ m)) b
    obtain ⟨P,m,e⟩ := rr h
    obtain ⟨u,v,rfl,z⟩ := invall e
    specialize z (.var a)
    simp only [Language.Term.subst,update_self] at z
    have o := d.all (prior gr m rfl) b hb
    exact (ip o (w.rename a b) gl gr ll (record rr z)).back (Finset.subset_insert ..)
  | cut ok _ _ _ _ _ => cases ok

/-- Map all ordinary parameters to one initial letter. Each universal
overrides its own parameter locally, using the stock threaded through both branches. -/
theorem extract {L : Language.{u,v}} [DecidableEq (Pure L)] {F : Pure L} (closed : F.fv = ∅) (pre : Prenex F) (p : LKFree ∅ {F}) :
    ∃ I l S, Nonempty (Ordered F I l S) ∧ Nonempty (LKFree ∅ (completed l)) := by
  let σ : Nat → Term L := fun _ => .var 0
  have w : Uses σ {0} := by intro i; simp [σ]
  have g : Flat (∅ : Context L) := by intro A m; simp at m
  have left : Covers σ ∅ ∅ := by intro A m; simp at m
  have right : Covers σ {F} (∅ ∪ [F].toFinset) := by
    intro A m
    obtain rfl := Finset.mem_singleton.mp m
    refine ⟨A,by simp,?_⟩
    have e := SubProof.congruence A A σ Language.Term.var rfl (by simp [closed])
    rwa [SubProof.identity] at e
  obtain ⟨k,T,o,_,_,f⟩ := traverse p (.start closed pre) w g g left right
  exact ⟨{0},k,T,o,f _ (Finset.empty_subset _) (Finset.Subset.refl _)⟩

end PC2D1.FND04.Expansion
