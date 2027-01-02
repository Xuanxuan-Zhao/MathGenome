import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ACA
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TwoSort
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

namespace PC2D1.FND04.TwoSort
open Function FirstOrder Formula
local notation "V" => Language.Term.var
def Interface.inductionFormula := TwoSort.inductionFormula

private theorem termId (t : Tm) : t.subst V = t := by
  induction t <;> simp_all

private theorem updId (u : Nat) : update (id : Nat → Nat) u u = id := update_eq_self _ _

theorem Formula.subst_id (a : Formula) : a.subst V id = a := by
  induction a <;> simp_all [subst, binder, termId, updId]

section Semantics
variable {M : Type*} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S]

theorem Formula.satSub (a : Formula) (σ : Nat → Tm) (τ : Nat → Nat)
    (ρ r : Nat → M) (η e : Nat → S)
    (h : ∀ i ∈ a.fv, (σ i).realize ρ = r i)
    (k : ∀ i ∈ a.fs, η (τ i) = e i) :
    (a.subst σ τ).Realize S ρ η ↔ a.Realize S r e := by
  induction a generalizing σ τ ρ r η e with
  | equal s t =>
    simp only [subst, Realize, Language.Term.realize_subst]
    rw [FOL.SubProof.termDep s _ r (fun z hz => h z (Finset.mem_union_left _ hz)),
        FOL.SubProof.termDep t _ r (fun z hz => h z (Finset.mem_union_right _ hz))]
  | mem t u =>
    simp only [subst, Realize, Language.Term.realize_subst]
    rw [FOL.SubProof.termDep t _ r h, k u (by simp [fs])]
  | setEq u v =>
    simp only [subst, Realize]
    rw [k u (by simp [fs]), k v (by simp [fs])]
  | neg a ih => exact not_congr (ih σ τ ρ r η e h k)
  | imp a b ia ib =>
    exact imp_congr (ia σ τ ρ r η e (fun i hi => h i (Finset.mem_union_left _ hi))
      (fun i hi => k i (Finset.mem_union_left _ hi)))
      (ib σ τ ρ r η e (fun i hi => h i (Finset.mem_union_right _ hi))
      (fun i hi => k i (Finset.mem_union_right _ hi)))
  | all x a ih =>
    simp only [subst, Realize]
    apply forall_congr'
    intro m
    refine ih _ _ _ _ _ _ ?_ k
    intro i hi
    by_cases hx : i = x
    · simp [hx]
    have hm := Finset.mem_erase.mpr ⟨hx,hi⟩
    rw [update_of_ne hx, update_of_ne hx, ← h i hm]
    apply FOL.SubProof.termDep
    intro z hz
    exact update_of_ne (fun he => binder_fresh x _ (Finset.mem_biUnion.mpr
      ⟨i,hm,he ▸ hz⟩)) _ _
  | allSet u a ih =>
    simp only [subst, Realize]
    apply forall_congr'
    intro U
    refine ih _ _ _ _ _ _ h ?_
    intro i hi
    by_cases hu : i = u
    · simp [hu]
    have hm := Finset.mem_erase.mpr ⟨hu,hi⟩
    rw [update_of_ne hu, update_of_ne hu, ← k i hm]
    exact update_of_ne (fun he => binder_fresh u _ (Finset.mem_image.mpr ⟨i,hm,he⟩)) _ _

open FOL.Formula (leafCode)
private def pushVal {A : Type*} (r : Nat → A) (m : A) (i : Nat) :=
  if i % 2 = 0 then r i else if i = 1 then m else r (i-2)

private theorem pushCode {A : Type*} (r : Nat → A) (m : A) (x : Nat) (l : List Nat) :
    pushVal r m ∘ leafCode (x :: l) = update (r ∘ leafCode l) x m := by
  funext z
  by_cases h : z = x
  · simp [h, leafCode, pushVal]
  by_cases k : z ∈ l <;> simp [h, Ne.symm h, k, leafCode, pushVal]
  congr 1

private def coded : Formula → (Nat → M) → (Nat → S) → Prop
  | .equal s t, r, _ => s.realize r = t.realize r
  | .mem t u, r, e => t.realize r ∈ (e u).val
  | .setEq u v, _, e => e u = e v
  | .neg a, r, e => ¬ coded a r e
  | .imp a b, r, e => coded a r e → coded b r e
  | .all _ a, r, e => ∀ m : M, coded a (pushVal r m) e
  | .allSet _ a, r, e => ∀ U : S, coded a r (pushVal e U)

private theorem codeSat (a : Formula) (l j : List Nat) (r : Nat → M) (e : Nat → S) :
    coded S (a.alphaCode l j) r e ↔ a.Realize S (r ∘ leafCode l) (e ∘ leafCode j) := by
  induction a generalizing l j r e <;>
    simp only [alphaCode, coded, Realize, Language.Term.realize_relabel, *, pushCode] <;> rfl

theorem Formula.satAlpha {a b : Formula} (h : a.Alpha b) (r : Nat → M) (e : Nat → S) :
    a.Realize S r e ↔ b.Realize S r e := by
  have H (c : Formula) := codeSat S c [] [] (fun i => r (i/2)) (fun i => e (i/2))
  simp [comp_def, leafCode] at H
  rw [← H, ← H b, show a.alphaCode [] [] = b.alphaCode [] [] from h]

theorem Formula.satInst {a b : Formula} {x : Nat} {t : Tm}
    (h : (a.inst x t).Alpha b) (r : Nat → M) (e : Nat → S) :
    b.Realize S r e ↔ a.Realize S (update r x (t.realize r)) e := by
  rw [← satAlpha S h]
  apply satSub
  · intro i _
    by_cases hi : i = x <;> simp [FOL.single, hi]
  · intros; rfl

theorem Formula.satInstSet {a b : Formula} {u v : Nat}
    (h : (a.instSet u v).Alpha b) (r : Nat → M) (e : Nat → S) :
    b.Realize S r e ↔ a.Realize S r (update e u (e v)) := by
  rw [← satAlpha S h]
  apply satSub
  · intros; rfl
  · intro i _
    by_cases hi : i = u <;> simp [hi]

private theorem tautSat {n : Nat} (p : HilbertSyntax.Pattern n) (f : Fin n → Formula)
    (r : Nat → M) (e : Nat → S) (h : ∀ v, p.eval v = true) : (fill p f).Realize S r e := by
  classical
  let v := fun i => decide ((f i).Realize S r e)
  suffices ∀ q : HilbertSyntax.Pattern n, (fill q f).Realize S r e ↔ q.eval v = true from
    (this p).mpr (h v)
  intro q
  induction q <;> simp [fill, Realize, HilbertSyntax.Pattern.eval, *, v]; grind

theorem sound {T : Theory} {a : Formula} (H : Models S T) (d : Derives T a) :
    Valid S a := by
  obtain ⟨d⟩ := d
  induction d with
  | premise s hs => exact H s hs
  | taut p f h => exact fun r e => tautSat S p f r e h
  | inst x a t b h =>
    intro r e
    rw [Realize, Realize, satInst S h]
    exact fun k => k _
  | instSet u a v b h =>
    intro r e
    rw [Realize, Realize, satInstSet S h]
    exact fun k => k _
  | dist x a b h =>
    intro r e
    simp only [Realize]
    intro k ha m
    apply k
    rw [← a.subst_id]
    exact (satSub S a V id (update r x m) r e e
      (fun i hi => update_of_ne (fun he : i = x => h (he ▸ hi)) _ _) (fun _ _ => rfl)).mpr ha
  | distSet u a b h =>
    intro r e
    simp only [Realize]
    intro k ha U
    apply k
    rw [← a.subst_id]
    exact (satSub S a V id r r (update e u U) e (fun _ _ => rfl)
      (fun i hi => update_of_ne (fun he : i = u => h (he ▸ hi)) _ _)).mpr ha
  | refl | reflSet => intro r e; simp [Realize]
  | replace x a s t b c hs ht =>
    intro r e
    simp only [Realize, satInst S hs, satInst S ht]
    intro he
    rw [he]
    exact id
  | replaceSet w a u v b c hu hv =>
    intro r e
    simp only [Realize, satInstSet S hu, satInstSet S hv]
    intro he
    rw [he]
    exact id
  | mp _ _ ih ik =>
    intro r e
    have h := ih r e
    rw [Realize] at h
    exact h (ik r e)
  | gen x _ ih => intro r e; rw [Realize]; exact fun _ => ih _ _
  | genSet u _ ih => intro r e; rw [Realize]; exact fun _ => ih _ _
end Semantics

namespace InductionProof

local notation "D" => HilbertTree ACA
local notation "Z" => (Arithmetic.zero : Tm)
local notation "S" => Arithmetic.succ

private def body (x u : Nat) : Formula :=
  .imp (.conj (.mem Z u) (.all x (.imp (.mem (.var x) u) (.mem (S (.var x)) u))))
    (.all x (.mem (.var x) u))

private theorem zeroRel (σ : Nat → Nat) : (Z).relabel σ = Z := by
  simp only [Arithmetic.zero, Language.Term.relabel]
  congr 1
  funext i
  exact Fin.elim0 i

private def unclose (a : Formula) (d : D (close a).val) : D a := by
  have ns (l : List Nat) (b : Formula) (p : D (l.foldr Formula.allSet b)) : D b := by
    induction l with
    | nil => exact p
    | cons u l ih =>
      apply ih
      refine .mp (.instSet u _ u _ ?_) p
      simp [instSet, updId, subst_id, Alpha]
  have nn (l : List Nat) (p : D (l.foldr Formula.all a)) : D a := by
    induction l with
    | nil => exact p
    | cons x l ih =>
      apply ih
      refine .mp (.inst x _ (.var x) _ ?_) p
      simp [inst, FOL.single, subst_id, Alpha]
  exact nn (a.fv.sort (· ≤ ·)) (ns (a.fs.sort (· ≤ ·)) _ d)

private def generalizeAll (a : Formula) (d : D a) : D (close a).val := by
  have ns (l : List Nat) (b : Formula) (p : D b) : D (l.foldr Formula.allSet b) := by
    induction l with
    | nil => exact p
    | cons u l ih => exact .genSet u ih
  have nn (l : List Nat) : D (l.foldr Formula.all a) := by
    induction l with
    | nil => exact d
    | cons x l ih => exact .gen x ih
  exact ns (a.fs.sort (· ≤ ·)) _ (nn (a.fv.sort (· ≤ ·)))

private def setRule (x u : Nat) : D (body x u) := by
  have p : D (close (body 0 0)).val :=
    HilbertTree.premise (T := ACA) setInduction (Or.inl (Or.inr (by simp)))
  have h := HilbertTree.genSet 0 (unclose _ p)
  refine .mp (.instSet 0 (body 0 0) u (body x u) ?_) h
  simp [body, instSet, subst, conj, fv, binder, Arithmetic.succ,
    Alpha, alphaCode, FOL.Formula.leafCode, termId, zeroRel]

private def chain {a b c : Formula} (p : D (a.imp b)) (q : D (b.imp c)) : D (a.imp c) :=
  .mp (.mp (.taut (n := 3)
    (.imp (.imp (.letter 0) (.letter 1)) (.imp (.imp (.letter 1) (.letter 2))
      (.imp (.letter 0) (.letter 2)))) ![a,b,c]
    (by intro v; simp [HilbertSyntax.Pattern.eval]; grind)) p) q

open HilbertSyntax (Pattern)
private def both {n : Nat} (a b : Pattern n) := (a.imp b.neg).neg
local notation "L" => Pattern.letter
local infixr:55 " ⇒ₚ " => Pattern.imp

private def transUnder {e a b c : Formula}
    (p : D (e.imp (a.imp b))) (q : D (e.imp (b.imp c))) : D (e.imp (a.imp c)) :=
  .mp (.mp (.taut (n := 4)
    ((L 0 ⇒ₚ L 1 ⇒ₚ L 2) ⇒ₚ (L 0 ⇒ₚ L 2 ⇒ₚ L 3) ⇒ₚ L 0 ⇒ₚ L 1 ⇒ₚ L 3)
    ![e,a,b,c] (by intro v; simp [Pattern.eval]; grind)) p) q

private def liftAll (x : Nat) {e a b : Formula} (h : x ∉ e.fv)
    (p : D (e.imp (a.imp b))) : D (e.imp ((a.all x).imp (b.all x))) := by
  have q : D ((a.all x).imp a) :=
    .inst x a (.var x) a (by simp [inst, FOL.single, subst_id, Alpha])
  have r : D ((e.conj (a.all x)).imp b) :=
    .mp (.mp (.taut (n := 4)
      ((L 0 ⇒ₚ L 1 ⇒ₚ L 2) ⇒ₚ (L 3 ⇒ₚ L 1) ⇒ₚ both (L 0) (L 3) ⇒ₚ L 2)
      ![e,a,b,a.all x] (by intro v; simp [both, Pattern.eval]; grind)) p) q
  have t := HilbertTree.mp (.dist x (e.conj (a.all x)) b (by simp [conj, fv, h])) (.gen x r)
  exact .mp (.taut (n := 3)
    ((both (L 0) (L 1) ⇒ₚ L 2) ⇒ₚ L 0 ⇒ₚ L 1 ⇒ₚ L 2)
    ![e,a.all x,b.all x] (by intro v; simp [both, Pattern.eval]; grind)) t

private def eliminate {e c : Formula} (u : Nat) (h : u ∉ c.fs)
    (p : D (e.imp c)) (q : D (e.exSet u)) : D c := by
  have r : D (c.neg.imp e.neg) :=
    .mp (.taut (n := 2) ((L 0 ⇒ₚ L 1) ⇒ₚ (L 1).neg ⇒ₚ (L 0).neg)
      ![e,c] (by intro v; simp [Pattern.eval]; grind)) p
  have t := HilbertTree.mp (.distSet u c.neg e.neg h) (.genSet u r)
  exact .mp (.mp (.taut (n := 2)
    (((L 0).neg ⇒ₚ L 1) ⇒ₚ (L 1).neg ⇒ₚ L 0)
    ![c,e.neg.allSet u] (by intro v; simp [Pattern.eval]; grind)) t) q

private def transferStep {e a b m n : Formula}
    (p : D (e.imp (m.imp a))) (q : D (e.imp (b.imp n))) :
    D (e.imp ((a.imp b).imp (m.imp n))) :=
  .mp (.mp (.taut (n := 5)
    ((L 0 ⇒ₚ L 3 ⇒ₚ L 1) ⇒ₚ (L 0 ⇒ₚ L 2 ⇒ₚ L 4) ⇒ₚ
      L 0 ⇒ₚ (L 1 ⇒ₚ L 2) ⇒ₚ L 3 ⇒ₚ L 4)
    ![e,a,b,m,n] (by intro v; simp [Pattern.eval]; grind)) p) q

private def transferPair {e a b m n : Formula}
    (p : D (e.imp (a.imp m))) (q : D (e.imp (b.imp n))) :
    D (e.imp ((a.conj b).imp (m.conj n))) :=
  .mp (.mp (.taut (n := 5)
    ((L 0 ⇒ₚ L 1 ⇒ₚ L 3) ⇒ₚ (L 0 ⇒ₚ L 2 ⇒ₚ L 4) ⇒ₚ
      L 0 ⇒ₚ both (L 1) (L 2) ⇒ₚ both (L 3) (L 4))
    ![e,a,b,m,n] (by intro v; simp [both, Pattern.eval]; grind)) p) q

private def extensionEq (x u : Nat) (a : Formula) :=
  Formula.all x (.iff (.mem (.var x) u) a)

private def toMember (x u : Nat) (a : Formula) (t : Tm) :
    D ((extensionEq x u a).imp ((a.inst x t).imp (.mem t u))) := by
  have p : D ((extensionEq x u a).imp ((Formula.mem t u).iff (a.inst x t))) :=
    .inst x _ t _ (by simp [inst, iff, conj, subst, FOL.single, Alpha])
  exact chain p (.taut (n := 2)
    (both (L 0 ⇒ₚ L 1) (L 1 ⇒ₚ L 0) ⇒ₚ L 1 ⇒ₚ L 0)
    ![.mem t u,a.inst x t] (by intro v; simp [both, Pattern.eval]; grind))

private def fromMember (x u : Nat) (a : Formula) :
    D ((extensionEq x u a).imp ((Formula.mem (.var x) u).imp a)) := by
  have p : D ((extensionEq x u a).imp ((Formula.mem (.var x) u).iff a)) :=
    .inst x _ (.var x) _ (by simp [inst, FOL.single, subst_id, Alpha])
  exact chain p (.taut (n := 2)
    (both (L 0 ⇒ₚ L 1) (L 1 ⇒ₚ L 0) ⇒ₚ L 0 ⇒ₚ L 1)
    ![.mem (.var x) u,a] (by intro v; simp [both, Pattern.eval]; grind))

private def transfer (x u : Nat) (a : Formula) :
    D ((extensionEq x u a).imp (inductionFormula x a)) := by
  have fresh : x ∉ (extensionEq x u a).fv := by simp [extensionEq, fv]
  have back := fromMember x u a
  have step := liftAll x fresh (transferStep back (toMember x u a (S (.var x))))
  have pre := transferPair (toMember x u a Z) step
  have rule : D ((extensionEq x u a).imp (body x u)) :=
    .mp (.taut (n := 2) (L 0 ⇒ₚ L 1 ⇒ₚ L 0)
      ![body x u,extensionEq x u a] (by intro v; simp [Pattern.eval]; grind)) (setRule x u)
  exact transUnder (transUnder pre rule) (liftAll x fresh back)

def inductionTree (x : Nat) (a : Formula) (ha : a.IsArithmetic) :
    HilbertTree ACA (close (inductionFormula x a)).val := by
  let used := a.fs ∪ (inductionFormula x a).fs
  let u := binder 0 used
  have h : u ∉ used := binder_fresh _ _
  have hu : u ∉ a.fs := fun k => h (Finset.mem_union_left _ k)
  have hc : u ∉ (inductionFormula x a).fs := fun k => h (Finset.mem_union_right _ k)
  have comp : D ((extensionEq x u a).exSet u) :=
    unclose _ (.premise _ (comprehension_mem_ACA x u a ha hu))
  exact generalizeAll _ (eliminate u hc (transfer x u a) comp)

end InductionProof

theorem parameterInduction (x : Nat) (a : Formula) (ha : a.IsArithmetic) :
    Proves ACA (close (inductionFormula x a)) :=
  ⟨InductionProof.inductionTree x a ha⟩

end PC2D1.FND04.TwoSort
