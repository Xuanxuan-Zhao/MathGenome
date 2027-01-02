import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaSingleton
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D02_04
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.OmegaSingleton
open Arithmetic HilbertSyntax InductionOrders OmegaCalc OmegaBasic OmegaStructural
open scoped Classical Ordinal
open private allComponents from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaInduction
open private nextHeight from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D02_03

local instance : (lang [1]).Structure Nat := standardExpansion [1] (fun _ _ => False)

private theorem freeDual {d : Nat} (a : Form d) : XFree (dual a) ↔ XFree a := by
  induction a <;> simp_all [XFree, dual]

private theorem pureNorm (a : Fm [1]) (ha : IsArithmetic a) {d : Nat}
    (ρ : Nat → Term d) : XFree (nnf ρ a) := by
  induction a generalizing d with
  | atom => exact False.elim ha
  | equal => trivial
  | neg a ih => exact (freeDual _).2 (ih ha ρ)
  | imp a b i j => exact ⟨(freeDual _).2 (i ha.1 ρ), j ha.2 ρ⟩
  | all x a ih => exact ih ha (bindName ρ x)

private theorem truth (a : Fm [1]) (ha : IsArithmetic a) (ρ : Nat → Nat) :
    (Holds (normalize ρ a) ↔ a.toFOL.Realize ρ) ∧
    (Holds (dual (normalize ρ a)) ↔ ¬ a.toFOL.Realize ρ) := by
  induction a generalizing ρ with
  | atom => exact False.elim ha
  | equal s t =>
    simp [normalize, nnf, norm_value, dual, Holds, Formula.toFOL, FOL.Formula.Realize]
  | neg a ih =>
    change (Holds (dual (normalize ρ a)) ↔ ¬ a.toFOL.Realize ρ) ∧
      (Holds (dual (dual (normalize ρ a))) ↔ ¬ ¬ a.toFOL.Realize ρ)
    simp only [dual_dual, not_not, (ih ha ρ).1, (ih ha ρ).2, and_self]
  | imp a b i j =>
    have u := i ha.1 ρ
    have v := j ha.2 ρ
    unfold normalize at *
    simp only [nnf, dual, Bool.not_false, dual_dual, Holds, Formula.toFOL, FOL.Formula.Realize]
    tauto
  | all x a ih =>
    have aux (b : Form 1) (n : Nat) : inst (dual b) n = dual (inst b n) := sub_dual _ _
    unfold normalize
    simp only [nnf, dual, Bool.not_true, Holds, aux, inst_bindName, Formula.toFOL,
      FOL.Formula.Realize, (ih ha _).1, (ih ha _).2, not_forall, and_self]

private def z : Nat → Nat := fun _ => 0
private def dom (p : Presentation) (n : Nat) :=
  normalize (Function.update z p.arg n) p.D
private def rel (p : Presentation) (m n : Nat) :=
  normalize (Function.update (Function.update z p.left m) p.right n) p.R
private def rules (p : Presentation) : Option Progression := some ⟨p.domain, p.precedes⟩
private noncomputable def height (p : Presentation) : Ordinal.{0} :=
  ↑(max (rank (normalize z p.D)) (rank (normalize z p.R)))

private theorem memberEq (p : Presentation) (ρ : Nat → Nat) (i : Nat) :
    normalize ρ (p.member (.var i)) = dom p (ρ i) := by
  rw [Presentation.member, (normalize_inst ..).1]
  apply OmegaNamedSub.nnf_congr
  intro j hj
  have e := Finset.mem_singleton.mp (p.freeD hj)
  subst j
  simp

private theorem beforeEq (p : Presentation) (ρ : Nat → Nat) (i j : Nat) :
    normalize ρ (p.before (.var i) (.var j)) = rel p (ρ i) (ρ j) := by
  unfold normalize Presentation.before rel
  rw [OmegaNamedSub.nnf_subst]
  apply OmegaNamedSub.nnf_congr
  intro k hk
  rcases Finset.mem_insert.mp (p.freeR hk) with h|h
  · subst k
    simp [FOL.single, p.distinct, normTerm]
  · have e := Finset.mem_singleton.mp h
    subst k
    simp [normTerm]

private theorem arithIn {p : Presentation} {Γ : Sequent} {C : Closed}
    (h : C ∈ Γ) (f : XFree C) (t : Holds C) (b : (rank C : Ordinal) ≤ height p) :
    Deriv (rules p) 0 (height p) Γ :=
  weaken (arithmetic _ f t) (by simpa using h) b le_rfl (by simp)

private theorem domIn {p : Presentation} {Γ : Sequent} {n : Nat}
    (hn : n ∈ p.domain) (h : dom p n ∈ Γ) : Deriv (rules p) 0 (height p) Γ := by
  refine arithIn h (pureNorm _ p.pureD _) ((truth _ p.pureD _).1.mpr hn) ?_
  unfold dom normalize height
  rw [rank_nnf _ (d := 0) (e := 0) (fun _ => .inl 0)]
  exact Nat.cast_le.mpr (le_max_left ..)

private theorem andIn {P : Option Progression} {Γ : Sequent} {a b : Closed}
    {α : Ordinal.{0}} (h : Form.bin true a b ∈ Γ)
    (l : Deriv P 0 α (insert a Γ)) (r : Deriv P 0 α (insert b Γ)) :
    Deriv P 0 (α+1) Γ := by
  refine .conj h (.bin true a b) (fun _ => α) (fun _ => lt_add_one _) ?_
  intro i
  split <;> assumption

private def prev (p : Presentation) (k : Nat) : Fm [1] :=
  .all k ((p.member (.var k)).imp ((p.before (.var k) (.var 0)).imp
    ((X (.var 0)).inst 0 (.var k))))

private theorem prevComp (p : Presentation) (k : Nat) (hk : k ≠ 0) (ρ : Nat → Nat) :
    Components false (dual (normalize ρ (prev p k))) Nat
      (fun m => .bin true (dom p m) (.bin true (rel p m (ρ 0)) (atomX false m))) := by
  unfold prev
  have c := (components (allComponents ρ k ((p.member (.var k)).imp
    ((p.before (.var k) (.var 0)).imp ((X (.var 0)).inst 0 (.var k)))))).1
  have imp (a b : Fm [1]) (σ : Nat → Nat) :
      dual (normalize σ (.imp a b)) = Form.bin true (normalize σ a) (dual (normalize σ b)) := by
    simp [normalize, nnf, dual]
  have x (σ : Nat → Nat) :
      dual (normalize σ ((X (.var 0)).inst 0 (.var k))) = atomX false (σ k) := by
    rw [(normalize_inst ..).1]
    change atomX false (Function.update σ 0 (σ k) 0) = _
    simp
  simp only [imp, memberEq, beforeEq, x, Function.update_self, Function.update_of_ne hk.symm] at c
  exact c

private theorem stepProof (p : Presentation) (k : Nat) (hk : k ≠ 0) (ρ : Nat → Nat)
    (Γ : Sequent) (hd : dual (dom p (ρ 0)) ∈ Γ)
    (he : dual (normalize ρ (prev p k)) ∈ Γ) (hx : atomX true (ρ 0) ∈ Γ) :
    Deriv (rules p) 0 (height p + 1 + 1 + 1 + 1) Γ := by
  by_cases hn : ρ 0 ∈ p.domain
  · refine .prog (p := ⟨p.domain,p.precedes⟩) rfl hn hx
      (fun _ => height p + 1 + 1 + 1) (fun _ => lt_add_one _) ?_
    intro m
    refine .disj (Finset.mem_insert_of_mem he) (prevComp p k hk ρ) m.val (lt_add_one _) ?_
    refine andIn (Finset.mem_insert_self ..) ?_ ?_
    · exact weaken (domIn (p := p) m.property.1 (Finset.mem_insert_self ..))
        (Finset.Subset.refl _) (lt_add_one _).le le_rfl (fun _ e => e)
    refine andIn (Finset.mem_insert_self ..) ?_ ?_
    · refine arithIn (Finset.mem_insert_self ..) (pureNorm _ p.pureR _)
        ((truth _ p.pureR _).1.mpr m.property.2) ?_
      unfold rel normalize height
      rw [rank_nnf _ (d := 0) (e := 0) (fun _ => .inl 0)]
      exact Nat.cast_le.mpr (le_max_right ..)
    · exact .initial (.inr ⟨m.val, by simp, by simp⟩)
  · have d : Deriv (rules p) 0 (height p) Γ := by
      refine arithIn hd ((freeDual _).2 (pureNorm _ p.pureD _))
        ((truth _ p.pureD _).2.mpr hn) ?_
      rw [rank_dual]
      unfold dom normalize height
      rw [rank_nnf _ (d := 0) (e := 0) (fun _ => .inl 0)]
      exact Nat.cast_le.mpr (le_max_left ..)
    exact weaken d (Finset.Subset.refl _) ((lt_add_one _).le.trans ((lt_add_one _).le.trans ((lt_add_one _).le.trans (lt_add_one _).le))) le_rfl (fun _ e => e)

private def progBody (p : Presentation) (k : Nat) : Fm [1] :=
  (p.member (.var 0)).imp ((prev p k).imp (X (.var 0)))

private theorem progProof (p : Presentation) (k : Nat) (hk : k ≠ 0) :
    Deriv.{0} (rules p) 0 (height p + 1 + 1 + 1 + 1 + 2 + 2 + 1)
      {normalize z (.all 0 (progBody p k))} := by
  refine .conj (Finset.mem_singleton_self _) (allComponents z 0 (progBody p k))
    (fun _ => height p + 1 + 1 + 1 + 1 + 2 + 2) (fun _ => lt_add_one _) ?_
  intro n
  let ρ := Function.update z 0 n
  change Deriv _ _ _ (insert (.bin false (dual (normalize ρ (p.member (.var 0))))
    (.bin false (dual (normalize ρ (prev p k))) (atomX true (ρ 0)))) _)
  rw [memberEq]
  apply pack
  rw [Finset.insert_comm]
  apply pack
  exact stepProof p k hk ρ _ (by simp) (by simp) (by simp)

private def total (p : Presentation) := allOn p.member 0 (X (.var 0))

private theorem extract (p : Presentation) (n : Nat) (hn : n ∈ p.domain) :
    Deriv.{0} (rules p) 0 (height p + 1 + 1)
      (insert (dual (normalize z (total p))) {atomX true n}) := by
  have c := (components (allComponents z 0 ((p.member (.var 0)).imp (X (.var 0))))).1
  refine .disj (Finset.mem_insert_self ..) c n (lt_add_one _) ?_
  let ρ := Function.update z 0 n
  have e : dual (normalize ρ ((p.member (.var 0)).imp (X (.var 0)))) =
      Form.bin true (dom p n) (atomX false n) := by
    change dual (.bin false (dual (normalize ρ (p.member (.var 0)))) (atomX true (ρ 0))) = _
    simp [dual, memberEq, ρ, atomX]
  rw [e]
  refine andIn (Finset.mem_insert_self ..) (domIn hn (Finset.mem_insert_self ..)) ?_
  exact .initial (.inr ⟨n, by simp, by simp⟩)

private theorem strip (xs : List Nat) (a : Fm [1]) {r : Nat} {α : Ordinal.{0}}
    (d : Deriv none r α {normalize z (allBlock xs a)}) :
    Deriv none r α {normalize z a} := by
  induction xs with
  | nil => exact d
  | cons x xs ih =>
    apply ih
    have t := OmegaInvert.invert (Γ := ∅) (allComponents z x (allBlock xs a)) d 0
    have e : Function.update z x 0 = z := by
      funext i
      by_cases hi : i = x <;> simp [hi, z]
    rw [e] at t
    exact t

private theorem finish (p : Presentation) (k : Nat) (hk : k ≠ 0)
    {r : Nat} {α : Ordinal.{0}} (ha : α < ε₀)
    (major : Deriv none r α {normalize z (.imp (.all 0 (progBody p k)) (total p))}) :
    ∃ β : Ordinal.{0}, β < ε₀ ∧ ∀ n ∈ p.domain,
      Deriv (rules p) 0 β {atomX true n} := by
  let A := normalize z (.all 0 (progBody p k))
  let B := normalize z (total p)
  let C := Form.bin false (dual A) B
  let t := max r (rank C + 1)
  let δ := max ω α
  have low : rank C < t := (Nat.lt_succ_self _).trans_le (le_max_right ..)
  have lowB : rank B < t := by
    apply lt_trans _ low
    unfold C
    rw [rank]
    omega
  have small : height p + 1 + 1 + 1 + 1 + 2 + 2 + 1 < (ω : Ordinal.{0}) := by
    unfold height
    simpa using (Ordinal.natCast_lt_omega0 (max (rank (normalize z p.D))
      (rank (normalize z p.R)) + 1 + 1 + 1 + 1 + 2 + 2 + 1) : _ < (ω : Ordinal.{0}))
  have u : Deriv (rules p) t (max ω δ + 1 + 1) {B} :=
    D02_03.modusPonens (A := A) low
      (weaken major (Finset.Subset.refl _) (le_max_right ..) (le_max_left ..) (by simp))
      (weaken (progProof p k hk) (Finset.Subset.refl _) (small.le.trans (le_max_left ..))
        (Nat.zero_le _) (fun _ e => e))
  have hδ : δ < ε₀ := max_lt (Ordinal.omega0_lt_epsilon _) ha
  have hb := nextHeight (nextHeight (nextHeight (max_lt (Ordinal.omega0_lt_epsilon _) hδ)))
  refine ⟨_, D02_04.bound_lt_epsilon t hb, fun n hn => D02_04.eliminate ?_⟩
  have s : height p + 1 + 1 < (ω : Ordinal.{0}) := by
    unfold height
    simpa using (Ordinal.natCast_lt_omega0 (max (rank (normalize z p.D))
      (rank (normalize z p.R)) + 1 + 1) : _ < (ω : Ordinal.{0}))
  refine .cut B lowB (lt_add_one _) ?_
    (weaken u (by simp) le_rfl le_rfl (fun _ e => e))
    (weaken (extract p n hn) (Finset.Subset.refl _) le_rfl (Nat.zero_le _) (fun _ e => e))
  exact (((s.trans_le (le_max_left ..)).trans (lt_add_one _)).trans (lt_add_one _)).trans
    (lt_add_one _)

theorem singletonBound (p : Presentation) (h : Proves PAX p.test) :
    ∃ α : Ordinal.{0}, α < ε₀ ∧ ∀ n ∈ p.domain,
      Deriv (some ⟨p.domain, p.precedes⟩) 0 α {atomX true n} := by
  obtain ⟨tree⟩ := h
  obtain ⟨r,α,ha,d⟩ := D02_03.embedding.{0} tree
  let k := (insert 0 (X (.var 0)).fv).sup id + 1
  let a := Formula.imp (.all 0 (progBody p k)) (total p)
  exact finish p k (Nat.succ_ne_zero _) ha (strip (a.fv.sort (· ≤ ·)) a (d z))

end PC2D1.FND04.OmegaSingleton
