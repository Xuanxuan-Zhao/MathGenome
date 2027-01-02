import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MaxModal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_01
import Mathlib.Order.Zorn

namespace PC2D1.FND04.Modal

open Formula
variable {E Γ : Set Formula} {A B : Formula}

theorem finiteSupport (d : LocalProof E Γ A) :
    ∃ s : Finset Formula, (↑s : Set Formula) ⊆ Γ ∧ LocalProof E ↑s A := by
  induction d with
  | @hyp A h => exact ⟨{A}, by simpa using h, .hyp (by simp)⟩
  | thm t => exact ⟨∅, by simp, .thm t⟩
  | mp _ _ i j =>
    obtain ⟨s, hs, p⟩ := i
    obtain ⟨t, ht, q⟩ := j
    refine ⟨s ∪ t, ?_, .mp (p.weaken ?_) (q.weaken ?_)⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hs ht
    · rw [Finset.coe_union]
      exact Set.subset_union_left
    · rw [Finset.coe_union]
      exact Set.subset_union_right

private theorem chainSupport {c : Set (Set Formula)} (hc : IsChain (· ⊆ ·) c)
    (hn : c.Nonempty) (s : Finset Formula) (hs : (↑s : Set Formula) ⊆ ⋃₀ c) :
    ∃ Δ ∈ c, (↑s : Set Formula) ⊆ Δ := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Δ, h⟩ := hn
    exact ⟨Δ, h, by simp⟩
  | @insert a s _ ih =>
    simp only [Finset.coe_insert, Set.insert_subset_iff] at hs ⊢
    obtain ⟨Δ, hΔ, ha⟩ := hs.1
    obtain ⟨Θ, hΘ, ht⟩ := ih hs.2
    obtain ⟨U, hu, h1, h2⟩ := hc.directedOn Δ hΔ Θ hΘ
    exact ⟨U, hu, h1 ha, ht.trans h2⟩

theorem extendMaximal (h : Consistent E Γ) :
    ∃ Δ, Γ ⊆ Δ ∧ MaximalConsistent E Δ := by
  obtain ⟨Δ, inc, hm⟩ := zorn_subset_nonempty {s | Consistent E s} (by
    intro c sub hc hn
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro bad
    obtain ⟨s, hs, d⟩ := finiteSupport bad
    obtain ⟨U, hu, i⟩ := chainSupport hc hn s hs
    exact (show Consistent E U from sub hu) (d.weaken i)) Γ h
  exact ⟨Δ, inc, hm.1, fun _ i c => hm.2 c i⟩

theorem closed (h : MaximalConsistent E Γ) (d : LocalProof E Γ A) : A ∈ Γ :=
  h.2 (insert A Γ) (Set.subset_insert _ _)
    (fun bad => h.1 (.mp (deduction.mp bad) d)) (Set.mem_insert _ _)

theorem MaximalConsistent.neg_mem (h : MaximalConsistent E Γ) (A : Formula) :
    A.neg ∈ Γ ↔ A ∉ Γ := by
  constructor
  · intro n a
    have t : TheoremProof E (.imp (.neg A) (.imp A .bot)) :=
      .boolean (.imp (.neg (.atom 0)) (.imp (.atom 0) .bot))
        ⟨rfl, fun _ f x => f x⟩ (fun _ => A)
    exact h.1 (.mp (.mp (.thm t) (.hyp n)) (.hyp a))
  · intro a
    have bad : LocalProof E (insert A Γ) .bot := by
      by_contra c
      exact a (h.2 _ (Set.subset_insert _ _) c (Set.mem_insert _ _))
    have t : TheoremProof E (.imp (.imp A .bot) (.neg A)) :=
      .boolean (.imp (.imp (.atom 0) .bot) (.neg (.atom 0)))
        ⟨rfl, fun _ f x => f x⟩ (fun _ => A)
    exact closed h (.mp (.thm t) (deduction.mp bad))

theorem decideSign (h : MaximalConsistent E Γ) (A : Formula) :
    (A ∈ Γ ∨ A.neg ∈ Γ) ∧ ¬ (A ∈ Γ ∧ A.neg ∈ Γ) := by
  rw [h.neg_mem]
  exact ⟨Classical.em _, fun p => p.2 p.1⟩

theorem MaximalConsistent.imp_mem (h : MaximalConsistent E Γ) (A B : Formula) :
    A.imp B ∈ Γ ↔ (A ∈ Γ → B ∈ Γ) := by
  constructor
  · exact fun f a => closed h (.mp (.hyp f) (.hyp a))
  · intro f
    by_cases a : A ∈ Γ
    · exact closed h (LocalProof.prefixImp _ (.hyp (f a)))
    have t : TheoremProof E (.imp (.neg A) (.imp A B)) :=
      .boolean (.imp (.neg (.atom 0)) (.imp (.atom 0) (.atom 1)))
        ⟨rfl, fun _ n x => False.elim (n x)⟩ (fun | 0 => A | _ => B)
    exact closed h (.mp (.thm t) (.hyp ((h.neg_mem A).mpr a)))

/-- Transfer Boolean identities on templates to membership after substitution. -/
private theorem transfer (h : MaximalConsistent E Γ) (P Q : Formula)
    (d : P.depth = 0) (e : Q.depth = 0)
    (eqv : ∀ v, P.boolEval v ↔ Q.boolEval v) (σ : Atom → Formula) :
    P.subst σ ∈ Γ ↔ Q.subst σ ∈ Γ := by
  constructor
  · apply (h.imp_mem _ _).mp
    exact closed h (.thm (.boolean (.imp P Q)
      ⟨by simp [depth, d, e], fun v => (eqv v).mp⟩ σ))
  · apply (h.imp_mem _ _).mp
    exact closed h (.thm (.boolean (.imp Q P)
      ⟨by simp [depth, d, e], fun v => (eqv v).mpr⟩ σ))

theorem MaximalConsistent.conj_mem (h : MaximalConsistent E Γ) (A B : Formula) :
    A.conj B ∈ Γ ↔ A ∈ Γ ∧ B ∈ Γ := by
  have k : A.conj B ∈ Γ ↔ (A.imp B.neg).neg ∈ Γ :=
    transfer h (.conj (.atom 0) (.atom 1)) (.neg (.imp (.atom 0) (.neg (.atom 1))))
      rfl rfl (by intro v; simp [boolEval]) (fun | 0 => A | _ => B)
  simp only [k, h.neg_mem, h.imp_mem, not_imp, not_not]

theorem MaximalConsistent.disj_mem (h : MaximalConsistent E Γ) (A B : Formula) :
    A.disj B ∈ Γ ↔ A ∈ Γ ∨ B ∈ Γ := by
  have k : A.disj B ∈ Γ ↔ A.neg.imp B ∈ Γ :=
    transfer h (.disj (.atom 0) (.atom 1)) (.imp (.neg (.atom 0)) (.atom 1))
      rfl rfl (by intro v; simp [boolEval, imp_iff_not_or]) (fun | 0 => A | _ => B)
  rw [k, h.imp_mem, h.neg_mem, imp_iff_not_or, not_not]

theorem MaximalConsistent.iff_mem (h : MaximalConsistent E Γ) (A B : Formula) :
    A.iff B ∈ Γ ↔ (A ∈ Γ ↔ B ∈ Γ) := by
  have k : A.iff B ∈ Γ ↔ (A.imp B).conj (B.imp A) ∈ Γ :=
    transfer h (.iff (.atom 0) (.atom 1))
      (.conj (.imp (.atom 0) (.atom 1)) (.imp (.atom 1) (.atom 0)))
      rfl rfl (fun _ => iff_iff_implies_and_implies) (fun | 0 => A | _ => B)
  rw [k, h.conj_mem, h.imp_mem, h.imp_mem]
  exact iff_iff_implies_and_implies.symm

theorem booleanMembership (h : MaximalConsistent E Γ) :
    Formula.bot ∉ Γ ∧ Formula.top ∈ Γ ∧
    (∀ A : Formula, A.neg ∈ Γ ↔ A ∉ Γ) ∧
    (∀ A B : Formula, A.conj B ∈ Γ ↔ A ∈ Γ ∧ B ∈ Γ) ∧
    (∀ A B : Formula, A.disj B ∈ Γ ↔ A ∈ Γ ∨ B ∈ Γ) ∧
    (∀ A B : Formula, A.imp B ∈ Γ ↔ (A ∈ Γ → B ∈ Γ)) ∧
    (∀ A B : Formula, A.iff B ∈ Γ ↔ (A ∈ Γ ↔ B ∈ Γ))
    := by
  have t : TheoremProof E .top := .boolean .top ⟨rfl, fun _ => True.intro⟩ (fun _ => .top)
  exact ⟨fun b => h.1 (.hyp b), closed h (.thm t), h.neg_mem, h.conj_mem,
    h.disj_mem, h.imp_mem, h.iff_mem⟩

end PC2D1.FND04.Modal
