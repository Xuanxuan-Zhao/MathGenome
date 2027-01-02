import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.DefinableExpansion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ACA
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.HilbertSyntax
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Arithmetic

namespace PC2D1.FND04.DefinableExpansion
open Arithmetic FirstOrder Function
attribute [local instance] reduct
universe w
variable {M : Type w}

private theorem envUpdate (ρ : Nat → M) (b : Nat → Nat → M) (i : Nat) (m : M) :
    update (env ρ b) (Nat.pair 0 i) m = env (update ρ i m) b := by
  funext n
  obtain ⟨⟨u,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
  change update _ _ _ (Nat.pair u j) = env _ _ (Nat.pair u j)
  cases u <;> simp [update_apply, Nat.pair_eq_pair, env]

variable [I : (lang [1]).Structure M] [Nonempty M]
omit [Nonempty M] in
private theorem termSat (t : Tm []) (ρ : Nat → M) (b : Nat → Nat → M) :
    (liftTerm t).realize (env ρ b) = t.realize ρ := by
  induction t with
  | var => simp [liftTerm, env]
  | func f v ih =>
    simp only [liftTerm, Language.Term.realize, ih]
    rfl

section
variable (S : Set (Set M)) [Nonempty S] (η : Nat → S)
    (B : Nat → Fm [1]) (x : Nat → Nat) (b : Nat → Nat → M)
    (h : ∀ u, Represents (η u).val (B u) (x u) (b u))
include h

omit [Nonempty S] in
private theorem insertSat (u : Nat) (t : Tm [1]) (ρ : Nat → M) :
    (insertDef B x u t).toFOL.Realize (env ρ b) ↔ t.realize (env ρ b) ∈ (η u).val := by
  rw [insertDef, HilbertSyntax.Formula.toFOL_subst, FOL.SubProof.sat, h u]
  apply FOL.SubProof.dep
  intro i _
  by_cases hi : i = x u <;> simp [hi, env]

theorem substitution (a : TwoSort.Formula) (ha : a.IsArithmetic) (ρ : Nat → M) :
    (translate B x a).toFOL.Realize (env ρ b) ↔ a.Realize S ρ η := by
  induction a generalizing ρ with
  | equal s t =>
    simp only [translate, HilbertSyntax.Formula.toFOL, FOL.Formula.Realize,
      TwoSort.Formula.Realize, termSat]
  | mem t u =>
    rw [translate, insertSat S η B x b h, termSat, TwoSort.Formula.Realize]
  | setEq u v =>
    rw [TwoSort.realize_setEq]
    simp only [translate, HilbertSyntax.Formula.toFOL, HilbertSyntax.Formula.conj,
      FOL.Formula.neg, FOL.Formula.Realize, envUpdate, insertSat S η B x b h]
    apply forall_congr'
    intro m
    simp [env, iff_iff_implies_and_implies]
  | neg a ih => exact not_congr (ih ha ρ)
  | imp a c ih jh => exact imp_congr (ih ha.1 ρ) (jh ha.2 ρ)
  | all i a ih =>
    simp only [translate, HilbertSyntax.Formula.toFOL, FOL.Formula.Realize,
      TwoSort.Formula.Realize, envUpdate, ih ha]
  | allSet => contradiction
end

/-- The total assignment used to describe a set can be changed arbitrarily
outside a finite list of parameter positions. -/
theorem Represents.finiteSupport {U : Set M} {B : Fm [1]} {x : Nat} {b : Nat → M}
    (h : Represents U B x b) (c : Nat → M)
    (hc : ∀ j ∈ B.fv.erase x, c j = b j) : Represents U B x c := by
  intro m
  rw [h m]
  apply FOL.SubProof.dep
  intro j hj
  by_cases he : j = x
  · simp [he]
  · simpa only [update_of_ne he] using (hc j (Finset.mem_erase.mpr ⟨he,hj⟩)).symm

private theorem unclose (H : SatisfiesPAX M) (a : Fm [1]) (h : close a ∈ PAX)
    (ρ : Nat → M) : a.toFOL.Realize ρ := by
  suffices ∀ l : List Nat, (allBlock l a).toFOL.Realize ρ → a.toFOL.Realize ρ from
    this _ (H _ h ρ)
  intro l
  induction l with
  | nil => exact id
  | cons i l ih =>
    intro k
    apply ih
    change ∀ m, (allBlock l a).toFOL.Realize (update ρ i m) at k
    simpa only [update_eq_self] using k (ρ i)

private theorem zeroSat {P : List Nat} {D : Type*} [(lang P).Structure D] (r : Nat → D) :
    (zero (P := P)).realize r = Language.Structure.funMap (L := lang P) Op.zero (Fin.elim0 : Fin 0 → D) := by
  simp only [zero, Language.Term.realize]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem qSat (H : SatisfiesPAX M) (a : Fm []) (ha : a ∈ qBodies [])
    (ρ : Nat → M) : a.toFOL.Realize ρ := by
  have he : (qBodies []).map (fun p => p.toFOL.Realize ρ) =
      (qBodies [1]).map (fun p => p.toFOL.Realize ρ) := by
    simp only [qBodies, List.map_cons, List.map_nil, HilbertSyntax.Formula.ex,
      HilbertSyntax.Formula.toFOL, FOL.Formula.neg, FOL.Formula.Realize,
      zeroSat, succ, mul, add, Language.Term.realize, apply_ite]
    rfl
  have hm := List.mem_map_of_mem (f := fun p : Fm [] => p.toFOL.Realize ρ) ha
  rw [he] at hm
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp hm
  rw [← eq]
  exact unclose H p (Or.inl (List.mem_map_of_mem hp)) ρ

private theorem indSat (H : SatisfiesPAX M) (U : sets M) (ρ : Nat → M)
    (hz : (zero (P := [])).realize ρ ∈ U.val)
    (hs : ∀ m : M, m ∈ U.val →
      (succ (.var 0) (P := [])).realize (update ρ 0 m) ∈ U.val) :
    ∀ m, m ∈ U.val := by
  obtain ⟨B,x,b,h⟩ := U.property
  have k := unclose H _ (induction_mem_PAX x B) b
  simp only [HilbertSyntax.Formula.conj, HilbertSyntax.Formula.toFOL,
    FOL.Formula.neg, FOL.Formula.Realize, HilbertSyntax.Formula.toFOL_inst,
    FOL.SubProof.satInst, update_idem] at k
  intro m
  rw [h]
  apply k _ m
  intro hn
  apply hn
  · apply (h _).mp
    rw [zeroSat] at hz ⊢
    exact hz
  intro n hn'
  have ht := hs n ((h n).mpr hn')
  rw [h] at ht
  simp only [succ, Language.Term.realize, update_self] at ht ⊢
  exact ht

private theorem validClose (S : Set (Set M)) [Nonempty S] (a : TwoSort.Formula)
    (h : TwoSort.Valid S a) : TwoSort.Valid S (TwoSort.close a).val := by
  have num (l : List Nat) : TwoSort.Valid S (l.foldr TwoSort.Formula.all a) := by
    induction l with
    | nil => exact h
    | cons x l ih => exact fun ρ η m => ih (update ρ x m) η
  suffices ∀ l : List Nat, TwoSort.Valid S (l.foldr TwoSort.Formula.allSet
      ((a.fv.sort (· ≤ ·)).foldr TwoSort.Formula.all a)) from this _
  intro l
  induction l with
  | nil => exact num _
  | cons u l ih => exact fun ρ η U => ih ρ (update η u U)

private theorem compSat [Nonempty (sets M)] (i u : Nat) (a : TwoSort.Formula)
    (ha : a.IsArithmetic) (hu : u ∉ a.fs) :
    TwoSort.Valid (sets M) (TwoSort.comprehension i u a).val := by
  apply validClose
  intro ρ η
  have defs : ∀ v, ∃ B x b, Represents (η v).val B x b := fun v => (η v).property
  choose B x b h using defs
  let U : Set M := {m | a.Realize (sets M) (update ρ i m) η}
  have hU : U ∈ sets M := by
    refine ⟨translate B x a, Nat.pair 0 i, env ρ b, ?_⟩
    intro m
    rw [envUpdate]
    exact (substitution _ η B x b h a ha _).symm
  let V : sets M := ⟨U,hU⟩
  intro hn
  apply hn V
  intro m
  have eq : a.Realize (sets M) (update ρ i m) (update η u V) ↔ m ∈ U := by
    have e := a.satSub (sets M) Language.Term.var id (update ρ i m) (update ρ i m)
      (update η u V) η (fun _ _ => rfl)
      (fun j hj => update_of_ne (show j ≠ u from fun he => hu (he ▸ hj)) _ _)
    rw [TwoSort.Formula.subst_id] at e
    exact e
  simp only [TwoSort.Formula.iff, TwoSort.Formula.conj, TwoSort.Formula.Realize,
    Language.Term.realize, update_self, eq]
  exact fun k => k id id

theorem predicate_mem (D : Type w) [(lang [1]).Structure D] [Nonempty D] :
    predicate D ∈ sets D := by
  obtain ⟨d⟩ := ‹Nonempty D›
  refine ⟨X (.var 0), 0, fun _ => d, ?_⟩
  intro m
  simp only [X, HilbertSyntax.Formula.toFOL, FOL.Formula.Realize,
    Language.Term.realize, update_self]
  rfl

theorem expansion (D : Type w) [(lang [1]).Structure D] [Nonempty D] (H : SatisfiesPAX D) :
    ∃ h : predicate D ∈ sets D,
      letI : Nonempty (sets D) := ⟨⟨_, h⟩⟩
      TwoSort.Models (sets D) TwoSort.ACA := by
  refine ⟨predicate_mem D, ?_⟩
  let _ : Nonempty (sets D) := ⟨⟨_, predicate_mem D⟩⟩
  intro s hs
  rcases hs with ((hq | he) | ⟨i,u,a,ha,hu,rfl⟩)
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    apply validClose
    intro ρ η
    exact (TwoSort.realize_ofArithmetic _ a ρ η).mpr (qSat H a ha ρ)
  · rcases he with rfl | he
    · apply validClose
      intro ρ η h
      apply (TwoSort.realize_setEq _ 0 1 ρ η).mpr
      intro m
      specialize h m
      simpa [TwoSort.Formula.iff, TwoSort.Formula.conj, TwoSort.Formula.Realize,
        iff_iff_implies_and_implies] using h
    · obtain rfl : s = TwoSort.setInduction := he
      apply validClose
      intro ρ η h
      simp [TwoSort.Formula.conj, TwoSort.Formula.Realize] at h ⊢
      exact indSat H (η 0) ρ h.1 h.2
  · exact compSat i u a ha hu

end PC2D1.FND04.DefinableExpansion
