import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaLogical
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaInduction

namespace PC2D1.FND04.D02_03
open Arithmetic HilbertSyntax OmegaCalc OmegaBasic OmegaStructural
open scoped Classical Ordinal
universe u

private theorem pair {P r} {Γ : Sequent} (A : Closed) (p : A ∈ Γ) (q : dual A ∈ Γ) :
    Deriv.{u} P r ((2 * rank A : Nat) : Ordinal) Γ := by
  have d := identity.{u} Γ A
  rw [Finset.insert_eq_of_mem q, Finset.insert_eq_of_mem p] at d
  exact weaken d (by simp) le_rfl (Nat.zero_le _) (by simp)

theorem modusPonens {P : Option Progression} {r : Nat} {α : Ordinal.{u}} {A B : Closed}
    (low : rank (.bin false (dual A) B) < r)
    (major : Deriv P r α {.bin false (dual A) B}) (minor : Deriv P r α {A}) :
    Deriv P r (max ω α + 1 + 1) {B} := by
  have ha : rank A < r := by simp only [rank, rank_dual] at low; omega
  have h := le_max_right (Ordinal.omega0 : Ordinal.{u}) α
  have l := lt_add_one (max ω α)
  refine .cut A ha ((h.trans l.le).trans_lt (lt_add_one _)) (lt_add_one _)
    (weaken minor (by simp) le_rfl le_rfl (fun _ e => e)) ?_
  refine .cut (.bin false (dual A) B) low (h.trans_lt l) l
    (weaken major (by simp) le_rfl le_rfl (fun _ e => e)) ?_
  rw [dual, dual_dual]
  refine .conj (Finset.mem_insert_self ..) (.bin true A (dual B))
    (fun i => ((2 * rank (if i.val = 0 then A else B) : Nat) : Ordinal))
    (fun _ => (Ordinal.natCast_lt_omega0 _).trans_le (le_max_left ..)) ?_
  intro i
  split
  · exact pair A (by simp) (by simp)
  · exact pair B (by simp) (by simp)

private theorem nextHeight {α : Ordinal.{u}} (h : α < ε₀) : α + 1 < ε₀ := by
  have lim : Order.IsSuccLimit (Ordinal.epsilon 0 : Ordinal.{u}) := by
    rw [← Ordinal.omega0_opow_epsilon]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (Ordinal.epsilon_pos _).ne'
  exact lim.succ_lt h

private def Uniform (a : Fm [1]) : Prop :=
  ∃ (r : Nat) (α : Ordinal.{u}), α < ε₀ ∧ ∀ ρ : Nat → Nat, Deriv none r α {normalize ρ a}

private theorem finiteHeight {a : Fm [1]} (d : ∃ h r : Nat, ∀ ρ : Nat → Nat,
    Deriv.{u} none r (h : Ordinal) {normalize ρ a}) : Uniform.{u} a := by
  obtain ⟨h,r,D⟩ := d
  exact ⟨r,h,Ordinal.natCast_lt_epsilon _ _,D⟩

private theorem generalizeAll (x : Nat) {a : Fm [1]} (d : Uniform.{u} a) :
    Uniform.{u} (.all x a) := by
  obtain ⟨r,α,h,D⟩ := d
  refine ⟨r,α+1,nextHeight h,fun ρ => ?_⟩
  refine .conj (Finset.mem_singleton_self _) (.quant true
    (nnf (bindName (d := 0) (fun i => .inl (ρ i)) x) a)) (fun _ => α)
    (fun _ => lt_add_one _) ?_
  intro n
  rw [inst_bindName]
  exact weaken (D (Function.update ρ x n)) (by simp) le_rfl le_rfl (fun _ e => e)

private theorem qTruth (a : Fm [1]) (ha : a ∈ qBodies [1]) (ρ : Nat → Nat) :
    XFree (normalize ρ a) ∧ Holds (normalize ρ a) := by
  simp only [qBodies, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [normalize, nnf, Formula.ex, dual, XFree, Holds, normTerm, evalOp,
      zero, succ, add, mul, OmegaCalc.next, binary, natOp, bindName, shift,
      inst, subForm, subTerm, subOpen, Nat.mul_succ]
  all_goals omega

private theorem base {s : Sentence (lang [1])} (h : s ∈ Q [1]) : Uniform.{u} s.val := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  change Uniform.{u} (allBlock _ a)
  generalize a.fv.sort (· ≤ ·) = xs
  induction xs with
  | nil =>
    change Uniform.{u} a
    apply finiteHeight
    refine ⟨OmegaInduction.depth a, 0, fun ρ => ?_⟩
    obtain ⟨hf,ht⟩ := qTruth a ha ρ
    have d := arithmetic.{u} _ hf ht
    rw [show rank (normalize ρ a) = OmegaInduction.depth a from
      rank_nnf (d := 0) (e := 0) (fun i => .inl (ρ i)) (fun _ => .inl 0) a] at d
    exact d
  | cons x xs ih => exact generalizeAll x ih

private theorem applyImp {a b : Fm [1]} (major : Uniform.{u} (.imp a b))
    (minor : Uniform.{u} a) : Uniform.{u} b := by
  obtain ⟨r,α,h,D⟩ := major
  obtain ⟨s,β,k,E⟩ := minor
  let t := max (max r s) (OmegaInduction.depth (.imp a b) + 1)
  refine ⟨t,max ω (max α β) + 1 + 1,
    nextHeight (nextHeight (max_lt (Ordinal.omega0_lt_epsilon _) (max_lt h k))),fun ρ => ?_⟩
  have low : rank (normalize ρ (.imp a b)) < t := by
    unfold normalize
    rw [rank_nnf _ (e := 0) (fun _ => .inl 0)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
  exact modusPonens (A := normalize ρ a) (B := normalize ρ b) low
    (weaken (D ρ) (by exact Finset.Subset.refl _) (le_max_left ..)
      ((le_max_left ..).trans (le_max_left ..)) (fun _ e => e))
    (weaken (E ρ) (by simp) (le_max_right ..)
      ((le_max_right ..).trans (le_max_left ..)) (fun _ e => e))

theorem embedding {a : Fm [1]} (d : HilbertTree PAX a) :
    ∃ (r : Nat) (α : Ordinal.{u}), α < ε₀ ∧
      ∀ ρ : Nat → Nat, Deriv none r α {normalize ρ a} := by
  change Uniform.{u} a
  induction d with
  | premise s h =>
    rcases h with h | ⟨x,a,_,rfl⟩
    · exact base h
    obtain ⟨k,D⟩ := OmegaInduction.axiomBound.{u} x a
    refine ⟨_,ω + k,?_,D⟩
    clear D
    induction k with
    | zero => simpa using Ordinal.omega0_lt_epsilon.{u} 0
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact nextHeight ih
  | taut p f h => exact finiteHeight (OmegaLogical.taut p f h)
  | inst x a t b h => exact finiteHeight (OmegaLogical.instantiate x a t b h)
  | dist x a b h => exact finiteHeight (OmegaLogical.dist x a b h)
  | refl t => exact finiteHeight (OmegaLogical.refl t)
  | replace x a s t b c hs ht => exact finiteHeight (OmegaLogical.replace x a s t b c hs ht)
  | mp _ _ major minor => exact applyImp major minor
  | gen x _ ih => exact generalizeAll x ih

end PC2D1.FND04.D02_03
