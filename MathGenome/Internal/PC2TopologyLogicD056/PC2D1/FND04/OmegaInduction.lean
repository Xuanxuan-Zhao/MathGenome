import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaInduction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaBasic

namespace PC2D1.FND04.OmegaInduction
open OmegaCalc Arithmetic OmegaStructural OmegaBasic
open scoped Classical Ordinal
universe u

private theorem fixedRank (ρ : Nat → Nat) (a : Fm [1]) :
    rank (normalize ρ a) = depth a :=
  rank_nnf (d := 0) (e := 0) (fun i => .inl (ρ i)) (fun _ => .inl 0) a

private theorem normSub (ρ : Nat → Nat) (a : Fm [1]) (x : Nat) (t : Tm [1])
    (n : Nat) (h : normTerm (d := 0) (fun i => .inl (ρ i)) t = .inl n) :
    normalize ρ (a.inst x t) = normalize (Function.update ρ x n) a := by
  unfold normalize
  rw [nnf_inst, h]
  congr 1
  funext i
  by_cases he : i = x <;> simp [he]

private theorem allComponents (ρ : Nat → Nat) (x : Nat) (a : Fm [1]) :
    Components true (normalize ρ (.all x a)) Nat
      (fun n => normalize (Function.update ρ x n) a) := by
  simp_rw [← inst_bindName]
  exact .quant _ _

private theorem counterexamples (ρ : Nat → Nat) (x : Nat) (a : Fm [1]) :
    Components false (dual (normalize ρ (step x a))) Nat
      (fun n => .bin true (normalize (Function.update ρ x n) a)
        (dual (normalize (Function.update ρ x (n+1)) a))) := by
  have c := (components (allComponents ρ x (.imp a (a.inst x (succ (.var x)))))).1
  have he (n : Nat) :
      dual (normalize (Function.update ρ x n) (.imp a (a.inst x (succ (.var x))))) =
      Form.bin true (normalize (Function.update ρ x n) a)
        (dual (normalize (Function.update ρ x (n+1)) a)) := by
    have hs := normSub (Function.update ρ x n) a x (succ (.var x)) (n+1)
      (by simp [succ, normTerm, evalOp, OmegaCalc.next])
    rw [Function.update_idem] at hs
    unfold normalize at *
    rw [nnf, dual, dual_dual, hs]
    rfl
  simp_rw [he] at c
  exact c

private theorem idIn {Γ : Sequent} {ρ : Nat → Nat} {a : Fm [1]}
    (p : normalize ρ a ∈ Γ) (q : dual (normalize ρ a) ∈ Γ) :
    Deriv.{u} none (depth a + 1) ((2 * depth a : Nat) : Ordinal) Γ := by
  have d := identity.{u} Γ (normalize ρ a)
  rw [fixedRank, Finset.insert_eq_of_mem q, Finset.insert_eq_of_mem p] at d
  exact weaken d (Finset.Subset.refl _) le_rfl (Nat.zero_le _) (fun _ e => e)

private theorem advance (x : Nat) (a : Fm [1]) (ρ : Nat → Nat) (n : Nat) :
    Deriv.{u} none (depth a + 1) ((2 * depth a + 2 : Nat) : Ordinal)
      (insert (dual (normalize (Function.update ρ x n) a))
        (insert (normalize (Function.update ρ x (n+1)) a) (context x a ρ))) := by
  refine .disj (by simp [context]) (counterexamples ρ x a) n
    (Nat.cast_lt.mpr (Nat.lt_succ_self (2 * depth a + 1))) ?_
  refine .conj (Finset.mem_insert_self ..) (.bin true _ _)
    (fun _ => ((2 * depth a : Nat) : Ordinal))
    (fun _ => Nat.cast_lt.mpr (Nat.lt_succ_self _)) ?_
  intro i
  split
  · exact idIn (ρ := Function.update ρ x n) (a := a) (by simp) (by simp)
  · exact idIn (ρ := Function.update ρ x (n+1)) (a := a) (by simp) (by simp)

theorem instances (x : Nat) (a : Fm [1]) (ρ : Nat → Nat) (n : Nat) :
    Deriv.{u} none (depth a + 1) ((2 * depth a + 2 + n : Nat) : Ordinal)
      (insert (normalize (Function.update ρ x n) a) (context x a ρ)) := by
  induction n with
  | zero =>
    have h := normSub ρ a x zero 0 rfl
    refine weaken (idIn (a := a) (ρ := Function.update ρ x 0)
      (Γ := insert (normalize (Function.update ρ x 0) a) (context x a ρ))
      (by simp) (by simp [context, h])) (Finset.Subset.refl _) ?_ le_rfl (fun _ e => e)
    exact Nat.cast_le.mpr (by omega)
  | succ n ih =>
    refine .cut (normalize (Function.update ρ x n) a) (by rw [fixedRank]; omega)
      (Nat.cast_lt.mpr (Nat.lt_succ_self (2 * depth a + 2 + n)))
      (Nat.cast_lt.mpr (show 2 * depth a + 2 < 2 * depth a + 2 + (n+1) by omega))
      ?_ (advance x a ρ n)
    exact weaken ih (by intro b hb; simp only [Finset.mem_insert] at *; tauto)
      le_rfl le_rfl (fun _ e => e)

theorem universal (x : Nat) (a : Fm [1]) (ρ : Nat → Nat) :
    Deriv.{u} none (depth a + 1) ω
      (insert (normalize ρ (.all x a)) (context x a ρ)) := by
  refine .conj (Finset.mem_insert_self ..) (allComponents ρ x a)
    (fun n => ((2 * depth a + 2 + n : Nat) : Ordinal))
    (fun _ => Ordinal.natCast_lt_omega0 _) ?_
  intro n
  exact weaken (instances x a ρ n)
    (by intro b hb; simp only [Finset.mem_insert] at *; tauto)
    le_rfl le_rfl (fun _ e => e)

private theorem packed (x : Nat) (a : Fm [1]) (ρ : Nat → Nat) :
    Deriv.{u} none (depth a + 1) (ω + 2 + 2) {normalize ρ (body x a)} := by
  let A := dual (normalize ρ (a.inst x zero))
  let B := dual (normalize ρ (step x a))
  let C := normalize ρ (.all x a)
  have d : Deriv.{u} none (depth a + 1) ω (insert A (insert B (insert C ∅))) := by
    refine weaken (universal x a ρ) ?_ le_rfl le_rfl (fun _ e => e)
    intro b hb
    simp only [context, A, B, C, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty] at *
    tauto
  have he : normalize ρ (body x a) = Form.bin false (.bin false A B) C := by
    simp only [body, HilbertSyntax.Formula.conj, normalize, nnf, dual_dual, A, B, C]
  rw [he]
  exact pack (pack d)

theorem closures (x : Nat) (a : Fm [1]) (xs : List Nat) (ρ : Nat → Nat) :
    Deriv.{u} none (depth a + 1) (ω + 2 + 2 + xs.length)
      {normalize ρ (allBlock xs (body x a))} := by
  induction xs generalizing ρ with
  | nil => simpa [allBlock] using packed.{u} x a ρ
  | cons y ys ih =>
    rw [List.length_cons, Nat.cast_succ, ← add_assoc]
    refine .conj (Finset.mem_singleton_self _) (allComponents ρ y (allBlock ys (body x a)))
      (fun _ => ω + 2 + 2 + ys.length) (fun _ => lt_add_one _) ?_
    intro n
    exact weaken (ih (Function.update ρ y n)) (by simp) le_rfl le_rfl (fun _ e => e)

theorem axiomBound (x : Nat) (a : Fm [1]) : ∃ k : Nat, ∀ ρ : Nat → Nat,
    Deriv.{u} none (depth a + 1) (ω + k) {normalize ρ (inductionAxiom x a).val} := by
  let xs := (body x a).fv.sort (· ≤ ·)
  refine ⟨2 + 2 + xs.length, fun ρ => ?_⟩
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, ← add_assoc, ← add_assoc]
  exact closures x a xs ρ

end PC2D1.FND04.OmegaInduction
