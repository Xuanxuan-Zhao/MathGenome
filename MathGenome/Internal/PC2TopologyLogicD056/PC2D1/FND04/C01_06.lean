import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_03

namespace PC2D1.FND04.Extraction
open FirstOrder PC2D1.FND04.FOL Sequents
universe u v
variable {L : Language.{u,v}} {d : Bool} {A B C : Pure L}

private theorem stable (A : Pure L) (σ : Nat → Term L) :
    avoids d (A.subst σ) ↔ avoids d A := by
  induction A generalizing σ <;> simp_all [Formula.subst, avoids]

theorem antecedentExample {P Q R : Pure L} (_ : atomic P = true)
    (_ : atomic Q = true) (r : atomic R = true) :
    avoids true (.imp (.disj P Q) R) := by
  cases R <;> first | contradiction | exact True.intro

variable [DecidableEq (Pure L)] {Γ : Context L}

private theorem restricted.add (h : restricted d Γ) (k : avoids d A) :
    restricted d (insert A Γ) := by
  intro F m
  rcases Finset.mem_insert.mp m with rfl | m
  · exact k
  · exact h F m

private theorem chooseFree (p : LJFree Γ C) :
    restricted true Γ → C = .disj A B →
    Nonempty (LJFree Γ A) ∨ Nonempty (LJFree Γ B) := by
  induction p with
  | leaf h =>
    rintro _ rfl
    rcases h with h | ⟨F, _, a, m⟩
    · exact .inl ⟨.leaf (.inl h)⟩
    · rw [Finset.mem_singleton.mp m] at a
      contradiction
  | conjL m _ ih =>
    intro h e
    have k := h _ m
    rw [avoids] at k
    exact (ih ((h.add k.2).add k.1) e).imp
      (fun ⟨q⟩ => ⟨.conjL m q⟩) (fun ⟨q⟩ => ⟨.conjL m q⟩)
  | disjL m _ _ _ _ =>
    intro h
    have k := h _ m
    simp [avoids] at k
  | impL m p _ _ ih =>
    intro h e
    exact (ih (h.add (by simpa only [avoids] using h _ m)) e).imp
      (fun ⟨q⟩ => ⟨.impL m p q⟩) (fun ⟨q⟩ => ⟨.impL m p q⟩)
  | @allL _ _ y D m t _ ih =>
    intro h e
    have k := h _ m
    rw [avoids] at k
    exact (ih (h.add ((stable D (FOL.single y t)).mpr k)) e).imp
      (fun ⟨q⟩ => ⟨.allL m t q⟩) (fun ⟨q⟩ => ⟨.allL m t q⟩)
  | @exL _ y D _ m a f _ ih =>
    rintro h rfl
    have k := h _ m
    rw [avoids] at k
    simp only [Formula.fv, Finset.mem_union, not_or] at f
    exact (ih (h.add ((stable D (FOL.single y (.var a))).mpr k.2)) rfl).imp
      (fun ⟨q⟩ => ⟨.exL m a (by simp [f.1, f.2.1]) q⟩)
      (fun ⟨q⟩ => ⟨.exL m a (by simp [f.1, f.2.2]) q⟩)
  | disjR₁ p _ => intro _ e; cases e; exact .inl ⟨p⟩
  | disjR₂ p _ => intro _ e; cases e; exact .inr ⟨p⟩
  | cut h _ _ _ _ _ => contradiction
  | _ => intro _ e; cases e

theorem disjunction {A B : Pure L} (h : restricted true Γ) (p : LJ true Γ (.disj A B)) :
    Nonempty (LJFree Γ A) ∨ Nonempty (LJFree Γ B) := by
  obtain ⟨q, _⟩ := CutElim.eliminateJ p
  exact chooseFree q h rfl

variable {x : Nat}

private theorem collectFree (p : LJFree Γ C) :
    restricted false Γ → C = .ex x A →
    ∃ ts : List (Term L), ts ≠ [] ∧ ∃ D, Instances x A ts D ∧ Nonempty (LJFree Γ D) := by
  induction p with
  | leaf h =>
    rintro _ rfl
    rcases h with h | ⟨F, _, a, m⟩
    · exact ⟨[.var 0], by simp, _, .one _, ⟨.leaf (.inl h)⟩⟩
    · rw [Finset.mem_singleton.mp m] at a
      contradiction
  | conjL m _ ih =>
    intro h e
    have k := h _ m
    rw [avoids] at k
    obtain ⟨ts,n,D,i,⟨q⟩⟩ := ih ((h.add k.2).add k.1) e
    exact ⟨ts,n,D,i,⟨.conjL m q⟩⟩
  | disjL m _ _ il ir =>
    intro h e
    have k := h _ m
    rw [avoids] at k
    obtain ⟨ts,n,D,i,⟨p⟩⟩ := il (h.add k.2.1) e
    obtain ⟨us,_,E,j,⟨q⟩⟩ := ir (h.add k.2.2) e
    exact ⟨ts ++ us, by simp [n], .disj D E, .join i j,
      ⟨.disjL m (.disjR₁ p) (.disjR₂ q)⟩⟩
  | impL m p _ _ ih =>
    intro h e
    obtain ⟨ts,n,D,i,⟨q⟩⟩ := ih (h.add (by simpa only [avoids] using h _ m)) e
    exact ⟨ts,n,D,i,⟨.impL m p q⟩⟩
  | @allL _ _ y F m t _ ih =>
    intro h e
    have k := h _ m
    rw [avoids] at k
    obtain ⟨ts,n,D,i,⟨q⟩⟩ := ih (h.add ((stable F (FOL.single y t)).mpr k)) e
    exact ⟨ts,n,D,i,⟨.allL m t q⟩⟩
  | exL m _ _ _ _ =>
    intro h
    have k := h _ m
    simp [avoids] at k
  | exR t p _ =>
    intro _ e
    cases e
    exact ⟨[t], by simp, _, .one t, ⟨p⟩⟩
  | cut h _ _ _ _ _ => contradiction
  | _ => intro _ e; cases e

theorem witnesses {A : Pure L} (h : restricted false Γ) (p : LJ true Γ (.ex x A)) :
    ∃ ts : List (Term L), ts ≠ [] ∧ ∃ D, Instances x A ts D ∧ Nonempty (LJFree Γ D) := by
  obtain ⟨q, _⟩ := CutElim.eliminateJ p
  exact collectFree q h rfl

theorem single {A : Pure L} (h : restricted true Γ) (k : restricted false Γ) (p : LJ true Γ (.ex x A)) :
    ∃ t, Nonempty (LJFree Γ (A.inst x t)) := by
  obtain ⟨ts,n,D,i,q⟩ := witnesses k p
  clear n
  induction i with
  | one t => exact ⟨t,q⟩
  | join _ _ il ir =>
    obtain ⟨r⟩ := q
    exact (chooseFree r h rfl).elim il ir

end PC2D1.FND04.Extraction
