import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaBasic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaStructural

namespace PC2D1.FND04.OmegaBasic
open OmegaCalc OmegaStructural
open scoped Classical
universe u

private theorem numeral (t : Term 0) : ∃ n, t = .inl n := by
  rcases t with n | a
  · exact ⟨n,rfl⟩
  · suffices False from this.elim
    induction a with
    | var i => exact Fin.elim0 i
    | _ => assumption

private theorem closedInduction {M : Closed → Prop}
    (eq : ∀ s m n, M (.eq s (.inl m) (.inl n)))
    (pred : ∀ s n, M (.pred s (.inl n)))
    (node : ∀ {s C I f}, Components s C I f → (∀ i, M (f i)) → M C)
    (A : Closed) : M A := by
  induction A using (measure rank).wf.induction with
  | h A ih =>
    have step : ∀ {s I f}, Components s A I f → M A :=
      fun c => node c fun i => ih _ ((components c).2 i)
    cases A with
    | eq s a b =>
      obtain ⟨m,rfl⟩ := numeral a
      obtain ⟨n,rfl⟩ := numeral b
      exact eq s m n
    | pred s a =>
      obtain ⟨n,rfl⟩ := numeral a
      exact pred s n
    | bin => exact step (.bin _ _ _)
    | quant => exact step (.quant _ _)

theorem xFree_sub {d e} (σ : Fin d → Term e) (A : Form d) :
    XFree (subForm σ A) ↔ XFree A := by
  induction A generalizing e <;> simp_all [subForm, XFree]

private theorem subfree {s C I f} (c : Components s C I f) (h : XFree C) :
    ∀ i, XFree (f i) := by
  cases c with
  | bin =>
    intro i
    dsimp only
    split
    · exact h.1
    · exact h.2
  | quant => simpa [inst, xFree_sub, XFree] using h

private theorem enlarge {P r} {α : Ordinal.{u}} {Γ Δ : Sequent}
    (d : Deriv P r α Γ) (h : Γ ⊆ Δ) : Deriv P r α Δ :=
  weaken d h le_rfl le_rfl (fun _ e => e)

theorem arithmetic (A : Closed) : XFree A → Holds A →
    Deriv.{u} none 0 (rank A : Ordinal) {A} := by
  induction A using closedInduction with
  | eq s m n =>
    intro _ h
    exact .initial (.inl ⟨s,m,n,by simp,by simpa [Holds] using h⟩)
  | pred => intro h; exact False.elim h
  | @node s C I f c ih =>
    intro hx h
    have prem (i : I) (hi : Holds (f i)) :
        Deriv.{u} none 0 (rank (f i) : Ordinal) (insert (f i) {C}) :=
      enlarge (ih i (subfree c hx i) hi) (by simp)
    have lt (i : I) : (rank (f i) : Ordinal.{u}) < rank C :=
      Nat.cast_lt.mpr ((components c).2 i)
    cases s
    · have ex : ∃ i, Holds (f i) := by
        cases c with
        | quant => rw [Holds] at h; exact h
        | bin =>
          rw [Holds] at h
          exact h.elim (fun ha => ⟨0,ha⟩) (fun hb => ⟨1,hb⟩)
      obtain ⟨i,hi⟩ := ex
      exact .disj (by simp) c i (lt i) (prem i hi)
    · apply Deriv.conj (by simp) c _ lt
      intro i
      apply prem
      cases c with
      | quant => rw [Holds] at h; exact h i
      | bin =>
        rw [Holds] at h
        dsimp only
        split
        · exact h.1
        · exact h.2

private theorem pairIn (A : Closed) : ∀ Γ : Sequent, A ∈ Γ → dual A ∈ Γ →
    Deriv.{u} none 0 ((2 * rank A : Nat) : Ordinal) Γ := by
  induction A using closedInduction with
  | eq s m n =>
    intro Γ ha hb
    apply Deriv.initial
    left
    by_cases h : s = true ↔ m = n
    · exact ⟨s,m,n,ha,h⟩
    · exact ⟨!s,m,n,hb,by cases s <;> simp_all⟩
  | pred s n =>
    intro Γ ha hb
    apply Deriv.initial
    right
    cases s
    · exact ⟨n,hb,ha⟩
    · exact ⟨n,ha,hb⟩
  | @node s C I f c ih =>
    intro Γ ha hb
    obtain ⟨dc,low⟩ := components c
    let b (i : I) := 2 * rank (f i)
    have lt (i : I) : ((b i + 1 : Nat) : Ordinal.{u}) < (↑(2 * rank C : Nat)) := by
      apply Nat.cast_lt.mpr
      have := low i
      unfold b
      omega
    have step (i : I) : (b i : Ordinal.{u}) < ((b i + 1 : Nat) : Ordinal) :=
      Nat.cast_lt.mpr (Nat.lt_succ_self _)
    cases s
    · refine .conj hb dc _ lt fun i => ?_
      refine .disj (Finset.mem_insert_of_mem ha) c i (step i) ?_
      exact ih i _ (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    · refine .conj ha c _ lt fun i => ?_
      refine .disj (Finset.mem_insert_of_mem hb) dc i (step i) ?_
      exact ih i _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        (Finset.mem_insert_self ..)

theorem identity (Γ : Sequent) (A : Closed) :
    Deriv.{u} none 0 ((2 * rank A : Nat) : Ordinal) (insert A (insert (dual A) Γ)) :=
  pairIn A _ (by simp) (by simp)

theorem packFamily {P r} {α : Ordinal.{u}} {Γ : Sequent} {C I f}
    (c : Components false C I f) (l : List I) :
    Deriv P r α ((l.map f).toFinset ∪ Γ) →
    Deriv P r (α + l.length) (insert C Γ) := by
  induction l generalizing Γ with
  | nil =>
    simp only [List.map_nil, List.toFinset_nil, Finset.empty_union, List.length_nil,
      Nat.cast_zero, add_zero]
    intro d
    exact enlarge d (Finset.subset_insert ..)
  | cons i l ih =>
    intro d
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc]
    refine .disj (Finset.mem_insert_self ..) c i (lt_add_one _) ?_
    rw [Finset.insert_comm]
    apply ih
    simpa [Finset.union_insert] using d

theorem pack {P r} {α : Ordinal.{u}} {Γ : Sequent} {A B : Closed}
    (d : Deriv P r α (insert A (insert B Γ))) :
    Deriv P r (α + 2) (insert (.bin false A B) Γ) := by
  have h := packFamily (P := P) (r := r) (α := α) (Γ := Γ)
    (.bin false A B) [0,1]
  simpa using h (by simpa using d)

end PC2D1.FND04.OmegaBasic
