import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BooleanLK
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PC2D1.FND04.BooleanLK
open FirstOrder FOL Sequents
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)]
variable {Γ Δ X Y : Context L} {A B : Pure L}

private def Every (P : Pure L → Prop) (X : Context L) := ∀ a ∈ X, P a

private theorem Every.add {P : Pure L → Prop} (h : Every P X) (a : P A) :
    Every P (insert A X) := by
  simpa [Every] using And.intro a h

private theorem sound {c : Bool} (p : LK c Γ Δ) (hc : c = false) (w : Pure L → Bool)
    (l : Every (fun a => QF a ∧ Holds w a) Γ)
    (r : Every (fun a => QF a ∧ ¬ Holds w a) Δ) : False := by
  induction p with
  | leaf h =>
    rcases h with h | ⟨a,ha,_,hb⟩
    · simpa [Holds] using (l _ h).2
    · exact (r _ hb).2 (l _ ha).2
  | conjL h _ ih =>
    have t := l _ h
    simp only [QF,Holds] at t
    exact ih ((l.add ⟨t.1.2,t.2.2⟩).add ⟨t.1.1,t.2.1⟩) r
  | conjR h _ _ i j =>
    have t := r _ h
    simp only [QF,Holds] at t
    exact t.2 ⟨Classical.byContradiction fun n => i l (r.add ⟨t.1.1,n⟩),
      Classical.byContradiction fun n => j l (r.add ⟨t.1.2,n⟩)⟩
  | disjL h _ _ i j =>
    have t := l _ h
    simp only [QF,Holds] at t
    exact t.2.elim (fun a => i (l.add ⟨t.1.1,a⟩) r)
      (fun b => j (l.add ⟨t.1.2,b⟩) r)
  | disjR h _ i =>
    have t := r _ h
    simp only [QF,Holds] at t
    exact i l ((r.add ⟨t.1.2,fun b => t.2 (.inr b)⟩).add ⟨t.1.1,fun a => t.2 (.inl a)⟩)
  | impL h _ _ i j =>
    have t := l _ h
    simp only [QF,Holds] at t
    exact i l (r.add ⟨t.1.1,fun a => j (l.add ⟨t.1.2,t.2 a⟩) r⟩)
  | impR h _ i =>
    have t := r _ h
    simp only [QF,Holds] at t
    exact t.2 fun a => Classical.byContradiction fun b => i (l.add ⟨t.1.1,a⟩) (r.add ⟨t.1.2,b⟩)
  | allL h | exL h => simpa [QF] using (l _ h).1
  | allR h | exR h => simpa [QF] using (r _ h).1
  | cut h => exact Bool.noConfusion (hc.symm.trans h)

private def weight (X : Context L) := ∑ a ∈ X, a.rank

private theorem add_le (a : Pure L) (X : Context L) :
    weight (insert a X) ≤ a.rank + weight X := by
  by_cases h : a ∈ X
  · simp [Finset.insert_eq_of_mem h]
  · simp [weight, Finset.sum_insert h]

private theorem splitWeight (h : A ∈ X) :
    A.rank + weight (X.erase A) = weight X := by
  exact Finset.add_sum_erase X Formula.rank h

private theorem Every.erase {P : Pure L → Prop} (h : Every P X) (a : Pure L) :
    Every P (X.erase a) := fun b hb => h b (Finset.mem_of_mem_erase hb)

private theorem restore {P : Pure L → Prop} (h : Every P (X.erase A)) (a : P A) :
    Every P X := by
  intro b hb
  by_cases e : b = A
  · exact e.symm ▸ a
  · exact h b (Finset.mem_erase.mpr ⟨e,hb⟩)

private theorem unpack {P : Pure L → Prop} (h : Every P (insert A X)) :
    P A ∧ Every P X := by simpa [Every] using h

private theorem fork {P Q : Type (max u v)} (h : ¬ Nonempty (LKFree Γ Δ))
    (f : P → Q → LKFree Γ Δ) : ¬ Nonempty P ∨ ¬ Nonempty Q := by
  by_cases p : Nonempty P
  · exact .inr fun q => h ⟨f p.some q.some⟩
  · exact .inl p

private theorem counter (n : Nat) (bound : weight X + weight Y ≤ n)
    (l : Every QF X) (r : Every QF Y) (sx : X ⊆ Γ) (sy : Y ⊆ Δ)
    (bad : ¬ Nonempty (LKFree Γ Δ)) :
    ∃ w : Pure L → Bool, Every (Holds w) X ∧ Every (fun a => ¬ Holds w a) Y := by
  induction n using Nat.strong_induction_on generalizing X Y Γ Δ with
  | h n ih =>
    by_cases left : ∃ a ∈ X, a.rank ≠ 0
    · obtain ⟨a,ha,ne⟩ := left
      have h := sx ha
      have q := l _ ha
      have e := splitWeight ha
      have s := (Finset.erase_subset a X).trans sx
      have u := l.erase a
      cases a <;> simp only [Formula.rank,QF] at ne q e
      case conj A B =>
        have z := add_le A (insert B (X.erase (.conj A B)))
        have y := add_le B (X.erase (.conj A B))
        obtain ⟨w,f,g⟩ := ih _ (show weight (insert A (insert B (X.erase (.conj A B)))) + weight Y < n by omega)
          (le_refl _) ((u.add q.2).add q.1) r
          (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ s)) sy
          (fun ⟨p⟩ => bad ⟨.conjL h p⟩)
        obtain ⟨a,t⟩ := unpack f
        obtain ⟨b,m⟩ := unpack t
        exact ⟨w,restore m (by simp only [Holds]; exact ⟨a,b⟩),g⟩
      case disj A B =>
        rcases fork bad (LK.disjL h) with d | d
        · have z := add_le A (X.erase (.disj A B))
          obtain ⟨w,f,g⟩ := ih _ (show weight (insert A (X.erase (.disj A B))) + weight Y < n by omega)
            (le_refl _) (u.add q.1) r (Finset.insert_subset_insert _ s) sy d
          obtain ⟨a,m⟩ := unpack f
          exact ⟨w,restore m (by rw [Holds]; exact .inl a),g⟩
        · have z := add_le B (X.erase (.disj A B))
          obtain ⟨w,f,g⟩ := ih _ (show weight (insert B (X.erase (.disj A B))) + weight Y < n by omega)
            (le_refl _) (u.add q.2) r (Finset.insert_subset_insert _ s) sy d
          obtain ⟨b,m⟩ := unpack f
          exact ⟨w,restore m (by rw [Holds]; exact .inr b),g⟩
      case imp A B =>
        rcases fork bad (LK.impL h) with d | d
        · have z := add_le A Y
          obtain ⟨w,f,g⟩ := ih _ (show weight (X.erase (.imp A B)) + weight (insert A Y) < n by omega)
            (le_refl _) u (r.add q.1) s (Finset.insert_subset_insert _ sy) d
          obtain ⟨a,m⟩ := unpack g
          exact ⟨w,restore f (by rw [Holds]; exact fun ha => (a ha).elim),m⟩
        · have z := add_le B (X.erase (.imp A B))
          obtain ⟨w,f,g⟩ := ih _ (show weight (insert B (X.erase (.imp A B))) + weight Y < n by omega)
            (le_refl _) (u.add q.2) r (Finset.insert_subset_insert _ s) sy d
          obtain ⟨b,m⟩ := unpack f
          exact ⟨w,restore m (by rw [Holds]; exact fun _ => b),g⟩
      all_goals contradiction
    by_cases right : ∃ a ∈ Y, a.rank ≠ 0
    · obtain ⟨a,ha,ne⟩ := right
      have h := sy ha
      have q := r _ ha
      have e := splitWeight ha
      have s := (Finset.erase_subset a Y).trans sy
      have u := r.erase a
      cases a <;> simp only [Formula.rank,QF] at ne q e
      case conj A B =>
        rcases fork bad (LK.conjR h) with d | d
        · have z := add_le A (Y.erase (.conj A B))
          obtain ⟨w,f,g⟩ := ih _ (show weight X + weight (insert A (Y.erase (.conj A B))) < n by omega)
            (le_refl _) l (u.add q.1) sx (Finset.insert_subset_insert _ s) d
          obtain ⟨a,m⟩ := unpack g
          exact ⟨w,f,restore m (by simp only [Holds]; exact fun t => a t.1)⟩
        · have z := add_le B (Y.erase (.conj A B))
          obtain ⟨w,f,g⟩ := ih _ (show weight X + weight (insert B (Y.erase (.conj A B))) < n by omega)
            (le_refl _) l (u.add q.2) sx (Finset.insert_subset_insert _ s) d
          obtain ⟨b,m⟩ := unpack g
          exact ⟨w,f,restore m (by simp only [Holds]; exact fun t => b t.2)⟩
      case disj A B =>
        have z := add_le A (insert B (Y.erase (.disj A B)))
        have y := add_le B (Y.erase (.disj A B))
        obtain ⟨w,f,g⟩ := ih _ (show weight X + weight (insert A (insert B (Y.erase (.disj A B)))) < n by omega)
          (le_refl _) l ((u.add q.2).add q.1) sx
          (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ s))
          (fun ⟨p⟩ => bad ⟨.disjR h p⟩)
        obtain ⟨a,t⟩ := unpack g
        obtain ⟨b,m⟩ := unpack t
        exact ⟨w,f,restore m (by simp only [Holds]; exact fun t => t.elim a b)⟩
      case imp A B =>
        have z := add_le A X
        have y := add_le B (Y.erase (.imp A B))
        obtain ⟨w,f,g⟩ := ih _ (show weight (insert A X) + weight (insert B (Y.erase (.imp A B))) < n by omega)
          (le_refl _) (l.add q.1) (u.add q.2) (Finset.insert_subset_insert _ sx)
          (Finset.insert_subset_insert _ s) (fun ⟨p⟩ => bad ⟨.impR h p⟩)
        obtain ⟨a,m⟩ := unpack f
        obtain ⟨b,k⟩ := unpack g
        exact ⟨w,m,restore k (by simp only [Holds]; exact fun t => b (t a))⟩
      all_goals contradiction
    refine ⟨fun a => decide (a ∈ X), ?_, ?_⟩
    · intro a ha
      have e : a.rank = 0 := Classical.byContradiction fun ne => left ⟨a,ha,ne⟩
      cases a <;> simp [Formula.rank] at e
      case atom => simpa [Holds] using ha
      case bot => exact (bad ⟨.leaf (.inl (sx ha))⟩).elim
      case equal h => contradiction
    · intro a ha
      have e : a.rank = 0 := Classical.byContradiction fun ne => right ⟨a,ha,ne⟩
      cases a <;> simp [Formula.rank] at e
      case atom =>
        simp only [Holds,decide_eq_true_eq]
        exact fun hx => bad ⟨.leaf (.inr ⟨_,sx hx,rfl,sy ha⟩)⟩
      case bot => simp [Holds]
      case equal h => contradiction

theorem derivable_iff_valid (Γ Δ : Context L) (l : ∀ A ∈ Γ, QF A) (r : ∀ B ∈ Δ, QF B) :
    Nonempty (LKFree Γ Δ) ↔ Valid Γ Δ := by
  constructor
  · rintro ⟨p⟩ w t
    by_contra h
    exact sound p rfl w (fun a ha => ⟨l a ha,t a ha⟩)
      (fun a ha => ⟨r a ha,fun b => h ⟨a,ha,b⟩⟩)
  · intro valid
    by_contra bad
    obtain ⟨w,f,g⟩ := counter _ (le_refl _) l r (Finset.Subset.refl Γ) (Finset.Subset.refl Δ) bad
    obtain ⟨a,ha,t⟩ := valid w f
    exact g a ha t

end PC2D1.FND04.BooleanLK
