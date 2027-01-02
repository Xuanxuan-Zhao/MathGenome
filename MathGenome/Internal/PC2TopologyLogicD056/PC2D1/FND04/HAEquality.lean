import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HAEquality
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion

namespace PC2D1.FND04.HAEquality
open Arithmetic HA Deductions FOL FirstOrder
universe u v

theorem excludedMiddle {L : Language.{u,v}} {e} (A : Formula L e) :
    Derives true ∅ (.disj A A.neg) := by
  exact ⟨[], by simp, ⟨⟨_, by simp [Distinct], Checks.raa (i := 0) rfl
    (by simp [Available]) (.app (A := A.disj A.neg) (.hyp (i := 0) (by simp [Formula.neg]))
      (.inr (.lam (i := 1) (by simp [Available]) (.app (A := A.disj A.neg)
        (.hyp (i := 0) (by simp [Formula.neg])) (.inl (.hyp (i := 1) (by simp [Formula.neg])))))))⟩⟩⟩

theorem reductio {L : Language.{u,v}} {e} (A : Formula L e) :
    Derives false ∅ (.imp (.disj A A.neg) (.imp A.neg.neg A)) := by
  exact ⟨[], by simp, ⟨⟨_, by simp [Distinct], Checks.lam (i := 0) (by simp [Available])
    (.lam (i := 1) (by simp [Available]) (.split (A := A) (B := A.neg) (.hyp (i := 0) (by simp [Formula.neg]))
      (i := 2) (by simp [Available]) (.hyp (i := 2) (by simp [Formula.neg]))
      (j := 2) (by simp [Available]) (.abort (.app (A := A.neg) (.hyp (i := 1) (by simp [Formula.neg]))
        (.hyp (i := 2) (by simp [Formula.neg]))))))⟩⟩⟩

variable {P : List Nat}
private abbrev C (P : List Nat) := Context (lang P) true
private def D (G : C P) (A : Form P) := ∃ p, Checks false G p A
private abbrev E (s t : Tm P) : Form P := .equal rfl s t
private abbrev dec (s t : Tm P) : Form P := .disj (E s t) (E s t).neg
private abbrev predEx (t : Tm P) : Form P := .ex 1 (E t (succ (.var 1)))
private abbrev alt (t : Tm P) : Form P := .disj (E t zero) (predEx t)
private abbrev row (t : Tm P) : Form P := .all 1 (dec t (.var 1))
local notation "X₀" => Language.Term.var 0
local notation "Y₃" => Language.Term.var 3
local notation "Z₂" => Language.Term.var 2
private abbrev ind (F : Tm P → Form P) : Form P :=
  .imp (.conj (F zero) (.all 0 (.imp (F X₀) (F (succ X₀))))) (.all 0 (F X₀))
private def ctx (P : List Nat) : C P :=
  [(0, ind alt), (1, ind row), (2, .all 0 (E (succ X₀) zero).neg),
   (3, .all 0 (.all 1 (.imp (E (succ X₀) (succ (.var 1))) (E X₀ (.var 1)))))]

@[local simp] private theorem subZero (σ : Nat → Tm P) :
    (zero : Tm P).subst σ = zero := by
  simp only [zero, Language.Term.subst]
  congr 1
  funext i
  exact Fin.elim0 i

@[local simp] private theorem subSucc (σ : Nat → Tm P) (t : Tm P) :
    (succ t).subst σ = succ (t.subst σ) := rfl

@[local simp] private theorem fvZero : (zero : Tm P).varFinset = ∅ := by
  ext
  simp [zero]

@[local simp] private theorem fvSucc (t : Tm P) : (succ t).varFinset = t.varFinset := by
  ext
  simp [succ]

set_option maxHeartbeats 1200000
local macro "calcForm" : tactic => `(tactic|
  simp [HA.inductionAxiom, universalClosure, ind, alt, row, predEx, dec, E, Formula.neg,
    Formula.inst, Formula.subst, Formula.binderName, Formula.fv, single, Function.update_apply,
    Finset.erase_insert_of_ne, ctx, Fresh, Available, Distinct])

private theorem finish {A : Form P} (h : D (ctx P) A) : derives false ∅ A := by
  obtain ⟨p,hp⟩ := h
  refine ⟨ctx P, ?_, ⟨⟨p, by simp [Distinct, ctx], hp⟩⟩⟩
  intro i hi
  simp only [ctx, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact Or.inl (Or.inr ⟨0, alt X₀, by calcForm⟩)
  · exact Or.inl (Or.inr ⟨0, row X₀, by calcForm⟩)
  · exact Or.inl (Or.inl (by simp [basic, E]))
  · exact Or.inl (Or.inl (by simp [basic, E]))

variable {G : C P} {A B R : Form P} {i x : Nat}

private theorem hyp (i : Nat) (h : (i,A) ∈ G) : D G A := ⟨_, .hyp h⟩
private theorem mp (h : D G (.imp A B)) (d : D G A) : D G B := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,d⟩ := d
  exact ⟨_, .app h d⟩
private theorem lam (i : Nat) (a : Available i G) (h : D ((i,A)::G) B) :
    D G (.imp A B) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, .lam a h⟩
private theorem casesD (h : D G (.disj A B)) (i : Nat) (a : Available i G)
    (l : D ((i,A)::G) R) (r : D ((i,B)::G) R) : D G R := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,l⟩ := l
  obtain ⟨_,r⟩ := r
  exact ⟨_, .split h a l a r⟩
private theorem gen (a : Nat) (f : Fresh a G) (b : a ∉ (A.all x).fv)
    (h : D G (A.inst x (.var a))) : D G (.all x A) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, .gen f b h⟩
private theorem spec (t : Tm P) (h : D G (.all x A)) : D G (A.inst x t) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, .spec t h⟩
private theorem pairD (l : D G A) (r : D G B) : D G (.conj A B) := by
  obtain ⟨_,l⟩ := l
  obtain ⟨_,r⟩ := r
  exact ⟨_, .pair l r⟩

local macro "avail" : tactic => `(tactic| simp [Available, ctx])
local macro "freshness" : tactic => `(tactic|
  simp [Fresh, ctx, ind, row, dec, predEx, alt, E, Formula.neg, Formula.fv] <;> decide)

private theorem altProof (P : List Nat) : D (ctx P) (.all 0 (alt X₀)) := by
  refine mp (A := .conj (alt zero) (.all 0 (.imp (alt X₀) (alt (succ X₀)))))
    (hyp 0 (by simp [ctx, ind])) (pairD ⟨_, .inl (.refl rfl zero)⟩ ?_)
  refine gen 0 (by freshness) (by freshness) ?_
  change D _ ((Formula.imp (alt X₀) (alt (succ X₀))).subst (single 0 X₀))
  rw [show single (L := lang P) 0 X₀ = Language.Term.var by simp [single], SubProof.identity]
  refine lam 4 (by avail) ?_
  exact ⟨_, .inr (.pack (t := X₀) (.refl rfl (succ X₀)))⟩

theorem alternative (P : List Nat) : derives (P := P) false ∅ (.all 0 (alt X₀)) :=
  finish (altProof P)

private theorem altAt {a : Nat} (ha : a ≠ 1) (h : D G (.all 0 (alt X₀))) :
    D G (alt (.var a)) := by
  have d := spec (.var a) h
  simpa [alt, E, predEx, Formula.inst, Formula.subst, Formula.binderName,
    Formula.fv, Finset.erase_insert_of_ne, single, Ne.symm ha] using d

theorem predecessor (P : List Nat) : derives (P := P) false ∅
    (.all 0 (.imp (E X₀ zero).neg (predEx X₀))) := by
  apply finish
  refine gen 0 (by freshness) (by freshness) ?_
  unfold Formula.inst
  rw [show single (L := lang P) 0 X₀ = Language.Term.var by simp [single], SubProof.identity]
  refine mp (lam 4 (by avail) ?_) (altAt (a := 0) (by decide) (altProof P))
  refine lam 5 (by avail) (casesD (A := E X₀ zero) (B := predEx X₀)
    (hyp 4 (by simp)) 6 (by avail) ?_ (hyp 6 (by simp)))
  exact ⟨_, .abort (.app (A := E X₀ zero) (.hyp (i := 5) (by simp [Formula.neg]))
    (.hyp (i := 6) (by simp)))⟩

private theorem rep {s t : Tm P} (F : Form P) (h : D G (E s t))
    (d : D G (F.inst 4 s)) : D G (F.inst 4 t) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,d⟩ := d
  exact ⟨_, .replace rfl h d⟩

private theorem transfer {s t : Tm P} (h : D G (E Y₃ t))
    (hs : ∀ u, s.subst (single 4 u) = s) (d : D G (dec s t)) : D G (dec s Y₃) := by
  have rev : D G (E t Y₃) :=
    rep (E (.var 4) Y₃) h ⟨_, .refl rfl Y₃⟩
  have eqn (u : Tm P) : (dec s (.var 4)).inst 4 u = dec s u := by
    simp [dec, E, Formula.neg, Formula.inst, Formula.subst, hs]
    <;> rfl
  rw [← eqn Y₃]
  exact rep _ rev ((eqn t).symm ▸ d : D G ((dec s (.var 4)).inst 4 t))

private theorem nz (t : Tm P) (h : (2, Formula.all 0 (E (succ X₀) zero).neg) ∈ G) :
    D G (E (succ t) zero).neg := by
  have d := spec t (hyp 2 h)
  simpa [Formula.neg, E, Formula.inst, Formula.subst, single] using d

private theorem baseS (h : (2, Formula.all 0 (E (succ X₀) zero).neg) ∈ G)
    (a : Available 9 G) : D G (dec zero (succ Z₂)) := by
  suffices d : D G (E zero (succ Z₂)).neg by
    obtain ⟨_,d⟩ := d
    exact ⟨_, .inr d⟩
  refine lam 9 a (mp (nz Z₂ (by exact List.mem_cons_of_mem _ h)) ?_)
  have r := rep (E (.var 4) zero) (hyp 9 (A := E zero (succ Z₂)) (G := (9,E zero (succ Z₂))::G)
    (by simp)) (by simpa [E, Formula.inst, Formula.subst, single] using
      (show D ((9,E zero (succ Z₂))::G) (E zero zero) from ⟨_, .refl rfl zero⟩))
  simpa [E, Formula.inst, Formula.subst, single] using r

private theorem stepS (ih : (5, row X₀) ∈ G)
    (inj : (3, Formula.all 0 (.all 1 (.imp (E (succ X₀) (succ (.var 1)))
      (E X₀ (.var 1))))) ∈ G)
    (a : Available 8 G) (b : Available 9 ((8,(E X₀ Z₂).neg)::G)) :
    D G (dec (succ X₀) (succ Z₂)) := by
  have d : D G (dec X₀ Z₂) := spec Z₂ (hyp 5 ih)
  refine casesD d 8 a ?_ ?_
  · have r := rep (E (succ X₀) (succ (.var 4)))
      (hyp 8 (A := E X₀ Z₂) (G := (8,E X₀ Z₂)::G) (by simp))
      ⟨_, .refl rfl (succ X₀)⟩
    obtain ⟨_,r⟩ := r
    exact ⟨_, .inl r⟩
  · suffices n : D ((8,(E X₀ Z₂).neg)::G) (E (succ X₀) (succ Z₂)).neg by
      obtain ⟨_,n⟩ := n
      exact ⟨_, .inr n⟩
    refine lam 9 b (mp (A := E X₀ Z₂) (hyp 8 (by simp [Formula.neg])) ?_)
    refine mp (A := E (succ X₀) (succ Z₂)) ?_ (hyp 9 (by simp))
    have h := spec X₀ (hyp 3 (List.mem_cons_of_mem (9,E (succ X₀) (succ Z₂))
      (List.mem_cons_of_mem (8,(E X₀ Z₂).neg) inj)))
    unfold Formula.inst at h
    rw [show single (L := lang P) 0 X₀ = Language.Term.var by simp [single], SubProof.identity] at h
    exact spec Z₂ h

private theorem unpackD (d : D G (predEx Y₃)) (a : Fresh 2 G)
    (f : 2 ∉ R.fv) (b : Available 7 G) (h : D ((7,E Y₃ (succ Z₂))::G) R) :
    D G R := by
  obtain ⟨_,d⟩ := d
  obtain ⟨_,h⟩ := h
  exact ⟨_, .unpack d a (by freshness) f b h⟩

private abbrev extCtx (P : List Nat) : C P := (4, Formula.all 0 (alt X₀)) :: ctx P

private theorem baseRow (P : List Nat) : D (extCtx P) (row zero) := by
  unfold extCtx
  refine gen 3 (by freshness) (by freshness) ?_
  have eqn : (dec (zero : Tm P) (.var 1)).inst 1 Y₃ = dec zero Y₃ := by calcForm
  rw [eqn]
  refine casesD (altAt (a := 3) (by decide) (hyp 4 (by simp))) 6 (by avail) ?_ ?_
  · exact transfer (t := zero) (hyp 6 (by simp)) (by simp) ⟨_, .inl (.refl rfl zero)⟩
  · refine unpackD (hyp 6 (by simp)) (by freshness) (by freshness) (by avail) ?_
    exact transfer (t := succ Z₂) (hyp 7 (by simp)) (by simp)
      (baseS (by simp [ctx]) (by avail))

private theorem stepRow (P : List Nat) : D (extCtx P)
    (.all 0 (.imp (row X₀) (row (succ X₀)))) := by
  unfold extCtx
  refine gen 0 (by freshness) (by freshness) ?_
  unfold Formula.inst
  rw [show single (L := lang P) 0 X₀ = Language.Term.var by simp [single], SubProof.identity]
  refine lam 5 (by avail) (gen 3 (by freshness) (by freshness) ?_)
  change D _ (dec (succ X₀) Y₃)
  refine casesD (altAt (a := 3) (by decide) (hyp 4 (by simp))) 6 (by avail) ?_ ?_
  · refine transfer (t := zero) (hyp 6 (by simp)) (fun _ => rfl) ?_
    obtain ⟨_,h⟩ := nz (P := P) (G := (6,E Y₃ zero)::(5,row X₀)::extCtx P)
      X₀ (by simp [extCtx,ctx])
    exact ⟨_, .inr h⟩
  · refine unpackD (hyp 6 (by simp)) (by freshness) (by freshness) (by avail) ?_
    exact transfer (t := succ Z₂) (hyp 7 (by simp)) (fun _ => rfl)
      (stepS (by simp) (by simp [ctx]) (by avail) (by avail))

private theorem decisionProof (P : List Nat) : D (ctx P) (.all 0 (row X₀)) := by
  refine mp (lam 4 (by avail) ?_) (altProof P)
  exact mp (hyp 1 (by simp [ctx, ind])) (pairD (baseRow P) (stepRow P))

theorem equalityDecision (P : List Nat) : derives (P := P) false ∅ (.all 0 (row X₀)) :=
  finish (decisionProof P)

private theorem unchanged (s t : Tm P) (a : Nat) (h : a ∉ s.varFinset) :
    s.subst (single a t) = s := by
  induction s with
  | var x =>
    have hx : x ≠ a := by simpa [eq_comm] using h
    simp [single, hx]
  | func f ts ih =>
    simp only [Language.Term.subst]
    congr 1
    funext i
    apply ih
    intro hi
    exact h (by simp; exact ⟨i,hi⟩)

-- The second binder may be renamed when s contains variable 1.
private theorem atTerms (s t : Tm P) : D (ctx P) (dec s t) := by
  let a := (dec X₀ (.var 1)).binderName 1 (single 0 s)
  have ha : a ∉ s.varFinset := by
    have h := SubProof.fresh (dec X₀ (.var 1)) 1 (single 0 s) 0 (by freshness)
    simpa [single, a] using h
  have d : D (ctx P) (.all a (dec s (.var a))) := by
    have h := spec s (decisionProof P)
    change D _ (.all a ((dec X₀ (.var 1)).subst
      (Function.update (single 0 s) 1 (.var a)))) at h
    simpa [dec, Formula.neg, E, Formula.subst, single] using h
  have h := spec t d
  have he : (Language.Term.var a : Tm P).subst (single a t) = t := by simp [single]
  simpa only [dec, E, Formula.neg, Formula.inst, Formula.subst, unchanged s t a ha, he] using h

theorem stable (s t : Tm P) : derives false ∅ (.imp (E s t).neg.neg (E s t)) := by
  apply finish
  refine casesD (atTerms s t) 4 (by avail) (lam 5 (by avail) (hyp 4 (by simp))) ?_
  refine lam 5 (by avail) ?_
  exact ⟨_, .abort (.app (A := (E s t).neg) (.hyp (i := 5) (by simp [Formula.neg]))
    (.hyp (i := 4) (by simp)))⟩

end PC2D1.FND04.HAEquality
