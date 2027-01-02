import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.DefinableExpansion
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.D02_06
open Arithmetic FirstOrder Function
open TwoSort (Formula HilbertTree ACA)
open HilbertSyntax (Pattern)
open private PC2D1.FND04.TwoSort.InductionProof.unclose from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ACA
open TwoSort.InductionProof
local notation "D" => HilbertTree ACA

private theorem unary {n : Nat} (r : Letter [1] n) : 1 = n := by
  have h : r.val = 0 := Fin.eq_zero (r.val : Fin 1)
  have e := r.property
  rw [h] at e
  exact e

variable {P Q : List Nat}
@[simp] private theorem vars (t : Tm P) :
    (changeTerm (Q := Q) t).varFinset = t.varFinset := by
  induction t <;> simp_all [changeTerm, Language.Term.varFinset]

@[simp] private theorem back (t : Tm P) :
    changeTerm (Q := P) (changeTerm (Q := Q) t) = t := by
  induction t <;> simp_all [changeTerm]

@[simp] private theorem sub (t : Tm P) (σ : Nat → Tm P) :
    changeTerm (Q := Q) (t.subst σ) =
      (changeTerm t).subst (fun i => changeTerm (σ i)) := by
  induction t <;> simp_all [changeTerm]

@[simp] private theorem rel (t : Tm P) (σ : Nat → Nat) :
    changeTerm (Q := Q) (t.relabel σ) = (changeTerm t).relabel σ := by
  induction t <;> simp_all [changeTerm]

variable (u : Nat)
private theorem ar (a : Fm [1]) : (member u a).IsArithmetic := by
  induction a <;> simp_all [member, Formula.IsArithmetic]

private theorem free (a : Fm [1]) : (member u a).fv = a.toFOL.fv := by
  induction a with
  | @atom n r ts =>
    obtain rfl := unary r
    ext i
    simp [member, Formula.fv, HilbertSyntax.Formula.toFOL, FOL.Formula.fv, 
      Fin.eq_zero (firstArg r)]
  | _ => simp_all [member, Formula.fv, HilbertSyntax.Formula.toFOL, FOL.Formula.fv, FOL.Formula.neg]

private theorem substMember (a : Fm [1]) (σ : Nat → Tm [1]) :
    member u (a.subst σ) = (member u a).subst (fun i => changeTerm (σ i)) id := by
  induction a generalizing σ with
  | all x a ih =>
    simp only [HilbertSyntax.Formula.subst, member, Formula.subst, Formula.binder, FOL.Formula.binderName, free, vars, ih]
    congr 2
    funext i
    by_cases e : i = x <;> simp [e, changeTerm]
  | _ => simp_all [member, HilbertSyntax.Formula.subst, Formula.subst]

private theorem instMember (a : Fm [1]) (x : Nat) (t : Tm [1]) :
    member u (a.inst x t) = (member u a).inst x (changeTerm t) := by
  rw [HilbertSyntax.Formula.inst, substMember, Formula.inst]
  congr 1
  funext i
  by_cases e : i = x <;> simp [FOL.single, e, changeTerm]


private def decode (v : Nat) : FOL.WithEq (lang [1]) → Formula
  | .atom r ts => .mem (changeTerm (ts (firstArg r))) v
  | .equal _ s t => .equal (changeTerm s) (changeTerm t)
  | .imp a b =>
    match b with
    | .bot => .neg (decode v a)
    | _ => .imp (decode v a) (decode v b)
  | .all x a => .all x (decode v a)
  | _ => .setEq v v

private theorem code (a : Fm [1]) (l : List Nat) :
    decode (2*u) (a.toFOL.alphaCode l) = (member u a).alphaCode l [] := by
  induction a generalizing l with
  | imp a b ha hb =>
    simp only [HilbertSyntax.Formula.toFOL, FOL.Formula.alphaCode, decode, member, Formula.alphaCode, ha]
    cases b <;> simp_all [HilbertSyntax.Formula.toFOL, FOL.Formula.alphaCode, FOL.Formula.neg, member, Formula.alphaCode]
  | _ => simp_all [HilbertSyntax.Formula.toFOL, FOL.Formula.alphaCode, FOL.Formula.neg, decode, member, Formula.alphaCode, FOL.Formula.leafCode]

private theorem alpha {a b : Fm [1]} (e : a.Alpha b) :
    (member u a).Alpha (member u b) := by
  unfold Formula.Alpha
  rw [← code, ← code, show a.toFOL.alphaCode [] = b.toFOL.alphaCode [] from e]

private theorem instAlpha {a b : Fm [1]} {x : Nat} {t : Tm [1]}
    (e : (a.inst x t).Alpha b) :
    ((member u a).inst x (changeTerm t)).Alpha (member u b) := by
  rw [← instMember]
  exact alpha u e

private theorem z : changeTerm (P := [1]) (Q := []) zero = zero := by
  simp only [zero, changeTerm]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem qs :
    (qBodies [1]).map (member u) = (qBodies []).map TwoSort.ofArithmetic := by
  simp only [qBodies, List.map, member, HilbertSyntax.Formula.ex, TwoSort.ofArithmetic,
    succ, add, mul, changeTerm, z, apply_ite (changeTerm (P := [1]) (Q := []))]

private theorem block (l : List Nat) (a : Fm [1]) :
    member u (allBlock l a) = l.foldr Formula.all (member u a) := by
  induction l <;> simp_all [allBlock, member]

private theorem closeD (a : Fm [1]) (d : D (member u a)) :
    Nonempty (D (member u (close a).val)) := by
  simp only [close, block]
  generalize a.fv.sort (· ≤ ·) = l
  induction l with
  | nil => exact ⟨d⟩
  | cons i l ih => exact ⟨.gen i ih.some⟩

private theorem prem (s : HilbertSyntax.Sentence (lang [1])) (h : s ∈ PAX) :
    Nonempty (D (member u s.val)) := by
  rcases h with h | ⟨x,a,_,rfl⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have k := List.mem_map_of_mem (f := member u) ha
    rw [qs] at k
    obtain ⟨b,hb,e⟩ := List.mem_map.mp k
    apply closeD
    rw [← e]
    exact PC2D1.FND04.TwoSort.InductionProof.unclose _ (.premise _ (Or.inl (Or.inl
      (List.mem_map.mpr ⟨b,hb,rfl⟩))))
  · unfold inductionAxiom
    apply closeD
    simp only [HilbertSyntax.Formula.conj, member, instMember, z, succ, changeTerm]
    exact PC2D1.FND04.TwoSort.InductionProof.unclose (TwoSort.inductionFormula x (member u a))
      (inductionTree x _ (ar u a))

private theorem fill {n : Nat} (p : Pattern n) (f : Fin n → Fm [1]) :
    member u (p.fill f) = TwoSort.fill p (member u ∘ f) := by
  induction p <;> simp_all [Pattern.fill, member, TwoSort.fill]

private theorem liftProof {a : Fm [1]} (d : HilbertSyntax.HilbertTree PAX a) :
    Nonempty (D (member u a)) := by
  induction d with
  | premise s h => exact prem u s h
  | taut p f h => rw [fill]; exact ⟨.taut _ _ h⟩
  | inst x a t b h => exact ⟨.inst x _ _ _ (instAlpha u h)⟩
  | dist x a b h =>
    exact ⟨.dist x (member u a) (member u b) (by rw [free]; exact h)⟩
  | refl t => exact ⟨.refl (changeTerm t)⟩
  | replace x a s t b c hs ht =>
    exact ⟨.replace x _ _ _ _ _ (instAlpha u hs) (instAlpha u ht)⟩
  | mp p q hp hq => exact ⟨.mp hp.some hq.some⟩
  | gen x d ih => exact ⟨.gen x ih.some⟩

open DefinableExpansion
attribute [local instance] reduct

section
variable {M : Type} [I : (lang [1]).Structure M] [Nonempty M]
omit [Nonempty M] in
private theorem termReal (t : Tm [1]) (ρ : Nat → M) :
    (changeTerm (Q := []) t).realize ρ = t.realize ρ := by
  induction t with
  | var => rfl
  | func f v ih =>
    simp only [changeTerm, Language.Term.realize, ih]
    rfl

private theorem real [Nonempty (sets M)] (a : Fm [1]) (ρ : Nat → M)
    (η : Nat → sets M) (h : (η u).val = predicate M) :
    (member u a).Realize (sets M) ρ η ↔ a.toFOL.Realize ρ := by
  induction a generalizing ρ with
  | @atom n r ts =>
    obtain rfl := unary r
    have hr : r = ⟨0,rfl⟩ := Subtype.ext (Fin.eq_zero (r.val : Fin 1))
    subst r
    simp only [member, Formula.Realize, h, termReal, HilbertSyntax.Formula.toFOL,
      FOL.Formula.Realize, predicate, Set.mem_setOf_eq]
    apply iff_of_eq
    congr 1
    funext i
    rw [Subsingleton.elim i (firstArg (n := 1) ⟨0,rfl⟩)]
  | _ => simp_all [member, Formula.Realize, HilbertSyntax.Formula.toFOL,
      FOL.Formula.Realize, FOL.Formula.neg, termReal]
end

theorem sentence (s : HilbertSyntax.Sentence (lang [1])) :
    TwoSort.Derives ACA (.allSet u (member u s.val)) ↔ HilbertSyntax.Proves PAX s := by
  constructor
  · intro d
    apply (Hilbert.complete PAX s).mpr
    intro M I n h ρ
    obtain ⟨hp, hm⟩ := expansion M h
    let U : sets M := ⟨_,hp⟩
    letI : Nonempty (sets M) := ⟨U⟩
    have k := TwoSort.sound (sets M) hm d ρ (fun _ => U)
    rw [Formula.Realize] at k
    exact (real u _ ρ _ (by rw [update_self])).mp (k U)
  · rintro ⟨d⟩
    exact ⟨.genSet u (liftProof u d).some⟩

local notation "L" => Pattern.letter
local infixr:55 " ⇒ₚ " => Pattern.imp
variable {a b c d : Formula}

private def ident (a : Formula) : D (a.imp a) :=
  .taut (n := 1) (L 0 ⇒ₚ L 0) ![a] (by intro v; simp [Pattern.eval])

private def weaken (a : Formula) (p : D b) : D (a.imp b) :=
  .mp (.taut (n := 2) (L 0 ⇒ₚ L 1 ⇒ₚ L 0) ![b,a]
    (by intro v; simp [Pattern.eval]; grind)) p

private def contra (p : D (a.imp b)) : D (b.neg.imp a.neg) :=
  .mp (.taut (n := 2) ((L 0 ⇒ₚ L 1) ⇒ₚ (L 1).neg ⇒ₚ (L 0).neg)
    ![a,b] (by intro v; simp [Pattern.eval]; grind)) p

private def arrow (p : D (c.imp a)) (q : D (b.imp d)) : D ((a.imp b).imp (c.imp d)) :=
  .mp (.mp (.taut (n := 4)
    ((L 2 ⇒ₚ L 0) ⇒ₚ (L 1 ⇒ₚ L 3) ⇒ₚ (L 0 ⇒ₚ L 1) ⇒ₚ L 2 ⇒ₚ L 3)
    ![a,b,c,d] (by intro v; simp [Pattern.eval]; grind)) p) q

private def quantify (x : Nat) (p : D (a.imp b)) : D ((a.all x).imp (b.all x)) := by
  have i : D ((a.all x).imp a) := .inst x a (.var x) a (by
    simp [Formula.inst, FOL.single, Formula.subst_id, Formula.Alpha])
  have k := HilbertTree.mp (arrow i p) (ident a)
  exact .mp (.dist x _ _ (by simp [Formula.fv])) (.gen x k)

private structure EquivProof (a b : Formula) where
  fwd : D (a.imp b)
  rev : D (b.imp a)

private def same (a : Formula) : EquivProof a a := ⟨ident a, ident a⟩

private noncomputable def roundTrip (a : Formula) (ha : a.IsArithmetic) (hs : a.fs ⊆ {u}) :
    EquivProof a (member u (asPredicate a)) := by
  induction a with
  | equal s t => simp only [asPredicate, member, back]; exact same _
  | mem t v =>
    have e : v = u := Finset.mem_singleton.mp (hs (by simp [Formula.fs]))
    subst v
    simp only [asPredicate, X, member, back]
    exact same _
  | setEq v w =>
    have e : v = u := Finset.mem_singleton.mp (hs (by simp [Formula.fs]))
    have f : w = u := Finset.mem_singleton.mp (hs (by simp [Formula.fs]))
    subst v w
    let p := Formula.mem (.var 0) u
    have t : D (member u (asPredicate (.setEq u u))) :=
      .gen 0 (.taut (n := 1) (((L 0 ⇒ₚ L 0) ⇒ₚ (L 0 ⇒ₚ L 0).neg).neg)
        ![p] (by intro v; simp [Pattern.eval]))
    exact ⟨weaken _ t, weaken _ (.reflSet u)⟩
  | neg a ih =>
    let e := ih ha hs
    exact ⟨contra e.rev, contra e.fwd⟩
  | imp a b ia ib =>
    rw [Formula.fs, Finset.union_subset_iff] at hs
    rw [Formula.IsArithmetic] at ha
    let e := ia ha.1 hs.1
    let f := ib ha.2 hs.2
    exact ⟨arrow e.rev f.fwd, arrow e.fwd f.rev⟩
  | all x a ih =>
    let e := ih ha hs
    exact ⟨quantify x e.fwd, quantify x e.rev⟩
  | allSet v a => exact False.elim ha

private theorem freePred (a : Formula) (ha : a.IsArithmetic) :
    (asPredicate a).fv = a.fv := by
  unfold HilbertSyntax.Formula.fv
  induction a <;> simp_all [Formula.IsArithmetic, asPredicate, X,
    HilbertSyntax.Formula.toFOL, HilbertSyntax.Formula.conj, FOL.Formula.neg,
    FOL.Formula.fv, Formula.fv]

private theorem generalization (a : Formula) :
    TwoSort.Derives ACA (.allSet u a) ↔ TwoSort.Derives ACA a := by
  constructor
  · rintro ⟨p⟩
    refine ⟨.mp (.instSet u a u a ?_) p⟩
    have h : update (id : Nat → Nat) u u = id := update_eq_self _ _
    simp [Formula.instSet, h, Formula.subst_id, Formula.Alpha]
  · rintro ⟨p⟩
    exact ⟨.genSet u p⟩

theorem parameter (a : Formula) (ha : a.IsArithmetic) (hn : a.fv = ∅) (hs : a.fs ⊆ {u}) :
    TwoSort.Derives ACA (.allSet u a) ↔ HilbertSyntax.Derives PAX (asPredicate a) := by
  let s : HilbertSyntax.Sentence (lang [1]) := ⟨asPredicate a, (freePred a ha).trans hn⟩
  change _ ↔ HilbertSyntax.Proves PAX s
  rw [← sentence u s, generalization, generalization]
  let e := roundTrip u a ha hs
  exact ⟨fun ⟨p⟩ => ⟨.mp e.fwd p⟩, fun ⟨p⟩ => ⟨.mp e.rev p⟩⟩

end PC2D1.FND04.D02_06
