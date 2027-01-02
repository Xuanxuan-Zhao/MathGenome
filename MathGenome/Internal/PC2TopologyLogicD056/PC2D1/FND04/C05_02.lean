import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C05_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C05_01

namespace PC2D1.FND04.ChosenCCC.Data
open CategoryTheory PC2D1.FND04.Evidence
open PC2D1.FND04.Binding (Ptr Raw Var visible)
open Reading (Stack P)
universe u v w
variable {Atom : Type u} {C : Type w} [Category.{v} C]
  (S : Data C) (ρ : Atom → C) {X Y A B : C}

theorem comp_pair (h : Y ⟶ X) (f : X ⟶ A) (g : X ⟶ B) :
    h ≫ S.pair f g = S.pair (h ≫ f) (h ≫ g) := by
  simpa only [Category.assoc, S.pair_p, S.pair_q] using (S.pair_eta (h ≫ S.pair f g)).symm

theorem comp_curry (h : Y ⟶ X) (k : S.prod X A ⟶ B) :
    h ≫ S.curry k = S.curry (S.pair (S.p Y A ≫ h) (S.q Y A) ≫ k) := by
  conv => lhs; rw [← S.curry_uncurry (h ≫ S.curry k)]
  congr 1
  have e := congrArg (fun z => S.pair (S.p Y A ≫ h) (S.q Y A) ≫ z) (S.uncurry_curry k)
  simpa only [← Category.assoc, S.comp_pair, S.pair_p, S.pair_q] using e

theorem tuple_lookup (l : List (Nat × Ty Atom))
    (f : ∀ x D, (x,D) ∈ l → (X ⟶ S.ty ρ D)) (x : Nat) (D : Ty Atom) (m : (x,D) ∈ l) :
    S.tuple ρ l f ≫ S.lookup ρ x D l m = f x D m := by
  induction l with
  | nil => cases m
  | cons e l ih =>
    by_cases he : (x,D) = e
    · subst e
      simp [tuple, lookup, contextList, S.pair_q]
    · obtain ⟨y,E⟩ := e
      simp only [tuple, lookup, contextList, dite_eq_right he, ← Category.assoc, S.pair_p]
      exact ih (fun z F a => f z F (List.mem_cons_of_mem _ a)) ((List.mem_cons.mp m).resolve_left he)


theorem comp_tuple (h : Y ⟶ X) (l : List (Nat × Ty Atom))
    (f : ∀ x D, (x,D) ∈ l → (X ⟶ S.ty ρ D)) :
    h ≫ S.tuple ρ l f = S.tuple ρ l (fun x D m => h ≫ f x D m) := by
  induction l with
  | nil => exact S.unique _
  | cons e l ih =>
    obtain ⟨y,E⟩ := e
    simp only [tuple, contextList, S.comp_pair, ih]

noncomputable section
variable {Γ Δ : Ctx Atom}

abbrev Val (X : C) := Σ D : Ty Atom, X ⟶ S.ty ρ D

def pull (h : Y ⟶ X) (a : S.Val ρ X) : S.Val ρ Y := ⟨a.1, h ≫ a.2⟩

def unitVal (X : C) : S.Val ρ X := ⟨.one, S.bang X⟩

def freeVal (k : X ⟶ S.context ρ Δ) (x : Nat) : S.Val ρ X := by
  classical
  exact if m : ∃ D, (x,D) ∈ Δ.entries then
    ⟨m.choose, k ≫ S.lookup ρ x _ _ m.choose_spec⟩ else S.unitVal ρ X

def firstVal : S.Val ρ X → S.Val ρ X
  | ⟨.prod D _, f⟩ => ⟨D, f ≫ S.p _ _⟩
  | _ => S.unitVal ρ X

def secondVal : S.Val ρ X → S.Val ρ X
  | ⟨.prod _ E, f⟩ => ⟨E, f ≫ S.q _ _⟩
  | _ => S.unitVal ρ X

open Classical in
def applyVal : S.Val ρ X → S.Val ρ X → S.Val ρ X
  | ⟨.arr D E, f⟩, ⟨F, a⟩ =>
    if e : F = D then ⟨E, S.pair f (a ≫ eqToHom (congrArg (S.ty ρ) e)) ≫ S.ev _ _⟩
    else S.unitVal ρ X
  | _, _ => S.unitVal ρ X

def push (D : Ty Atom) (b : Nat → S.Val ρ X) :
    Nat → S.Val ρ (S.prod X (S.ty ρ D))
  | 0 => ⟨D, S.q _ _⟩
  | i+1 => S.pull ρ (S.p _ _) (b i)

def evalPtr (t : P Atom) {X : C} (k : X ⟶ S.context ρ Δ)
    (b : Nat → S.Val ρ X) : S.Val ρ X :=
  match t with
  | .free x => S.freeVal ρ k x.2
  | .bound _ i => b i
  | .node _ l (n := n) _ _ c =>
    let read := fun {Y : C} (i : Nat) (h : Y ⟶ S.context ρ Δ) (d : Nat → S.Val ρ Y) =>
      if m : i < n then evalPtr (c ⟨i,m⟩) h d else S.unitVal ρ Y
    match l with
    | .star => S.unitVal ρ X
    | .pair =>
      let a := read 0 k b
      let z := read 1 k b
      ⟨.prod a.1 z.1, S.pair a.2 z.2⟩
    | .fst => S.firstVal ρ (read 0 k b)
    | .snd => S.secondVal ρ (read 0 k b)
    | .app => S.applyVal ρ (read 0 k b) (read 1 k b)
    | .lam D =>
      let a := read 0 (S.p X (S.ty ρ D) ≫ k) (S.push ρ D b)
      ⟨.arr D a.1, S.curry a.2⟩

theorem newest (l : List (Nat × Ty Atom)) (x : Nat) (D : Ty Atom) :
    S.lookup ρ x D ((x,D)::l) List.mem_cons_self = S.q (S.contextList ρ l) (S.ty ρ D) := by
  simp [lookup, contextList]

theorem earlier (l : List (Nat × Ty Atom)) (x y : Nat) (D E : Ty Atom)
    (ne : y ≠ x) (m : (y,E) ∈ l) :
    S.lookup ρ y E ((x,D)::l) (List.mem_cons_of_mem _ m) =
      S.p (S.contextList ρ l) (S.ty ρ D) ≫ S.lookup ρ y E l m := by
  simp [lookup, ne]; rfl

theorem tuple_id (l : List (Nat × Ty Atom)) (nd : (l.map Prod.fst).Nodup) :
    S.tuple ρ l (fun x D m => S.lookup ρ x D l m) = 𝟙 _ := by
  induction l with
  | nil => exact (S.unique (𝟙 S.one)).symm
  | cons e l ih =>
    obtain ⟨x,D⟩ := e
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have old : (fun y E (m : (y,E) ∈ l) =>
        S.lookup ρ y E ((x,D)::l) (List.mem_cons_of_mem _ m)) =
        fun y E m => S.p (S.contextList ρ l) (S.ty ρ D) ≫ S.lookup ρ y E l m := by
      funext y E m
      exact S.earlier ρ l x y D E (by rintro rfl; exact a (List.mem_map.mpr ⟨_,m,rfl⟩)) m
    simp only [tuple, old, S.newest, contextList]
    have h := S.comp_tuple ρ (S.p (S.contextList ρ l) (S.ty ρ D)) l
      (fun y E m => S.lookup ρ y E l m)
    rw [ih b, Category.comp_id] at h
    rw [← h]
    simpa using S.pair_eta (𝟙 (S.prod (S.contextList ρ l) (S.ty ρ D)))

-- A free image is tested after arbitrary further changes of source.
def Fits (J : Stack) (f : Var Unit → P Atom) (h : X ⟶ S.context ρ Γ)
    (k : X ⟶ S.context ρ Δ) (b : Nat → S.Val ρ X) : Prop :=
  ∀ x D (m : (x,D) ∈ Γ.entries),
    match Binding.lookup ((),x) J with
    | some i => b i = ⟨D, h ≫ S.lookup ρ x D _ m⟩
    | none => ∀ {Y : C} (g : Y ⟶ X) (d : Nat → S.Val ρ Y),
        S.evalPtr ρ (f ((),x)) (g ≫ k) d = ⟨D, g ≫ h ≫ S.lookup ρ x D _ m⟩

theorem liftFits {J : Stack} {f : Var Unit → P Atom} {h : X ⟶ S.context ρ Γ}
    {k : X ⟶ S.context ρ Δ} {b : Nat → S.Val ρ X}
    (ok : S.Fits ρ J f h k b) (x : Nat) (D : Ty Atom) (a : Γ.Fresh x) :
    S.Fits ρ (Γ := Γ.extend x D a) (((),x)::J) f
      (S.pair (S.p X (S.ty ρ D) ≫ h) (S.q X (S.ty ρ D)))
      (S.p X (S.ty ρ D) ≫ k) (S.push ρ D b) := by
  intro y E m
  rcases List.mem_cons.mp m with e|m
  · cases e
    simp [Binding.lookup, Ctx.extend, S.newest, push, context, contextList, S.pair_q]
  · have ne := Reading.different a m
    have z := ok y E m
    cases l : Binding.lookup ((),y) J with
    | some i =>
      simp only [l] at z
      simp only [Binding.lookup, Prod.mk.injEq, ne, and_false, ite_false, l, Option.map_some, push]
      rw [z]
      simp only [pull, Ctx.extend, context, contextList, S.earlier ρ _ _ _ _ _ ne m, ← Category.assoc, S.pair_p]
      congr 1
      exact (Category.assoc _ _ _).symm
    | none =>
      simp only [l] at z
      simp only [Binding.lookup, Prod.mk.injEq, ne, and_false, ite_false, l, Option.map_none]
      intro Y g d
      have zz := z (g ≫ S.p X (S.ty ρ D)) d
      rw [Category.assoc, Category.assoc] at zz
      refine zz.trans ?_
      congr 1
      simp only [Ctx.extend, context, contextList, S.earlier ρ _ _ _ _ _ ne m, ← Category.assoc (S.pair _ _), S.pair_p]
      erw [Category.assoc (S.p _ _) h]
      rfl

theorem evalGraft {D : Ty Atom} (t : Tm Γ D) {J : Stack} {f : Var Unit → P Atom}
    {h : X ⟶ S.context ρ Γ} {k : X ⟶ S.context ρ Δ} {b : Nat → S.Val ρ X}
    (ok : S.Fits ρ J f h k b) :
    S.evalPtr ρ ((t.expr.raw.erase J).graft f) k b = ⟨D, h ≫ S.term ρ t⟩ := by
  induction t generalizing X J with
  | var x m =>
    have z := ok x _ m
    cases l : Binding.lookup ((),x) J with
    | some i =>
      simp only [l] at z
      simpa only [Tm.expr, Expr.raw, Raw.erase, l, Ptr.graft, evalPtr, term] using z
    | none =>
      simp only [l] at z
      simpa [Tm.expr, Expr.raw, Raw.erase, l, Ptr.graft, evalPtr, term] using z (𝟙 X) b
  | star =>
    change S.unitVal ρ X = ⟨.one, h ≫ S.bang _⟩
    exact congrArg (fun z => Sigma.mk (β := fun D => X ⟶ S.ty ρ D) .one z) (S.unique _).symm
  | pair s t i j =>
    simp [Tm.expr, Expr.raw, binary, Raw.erase, Ptr.graft, evalPtr, visible,
      term, ty, S.comp_pair]
    rw [i ok, j ok]
  | fst t i | snd t i =>
    simp [Tm.expr, Expr.raw, Raw.erase, Ptr.graft, evalPtr, visible, i ok,
      firstVal, secondVal, term, ty]
    all_goals exact Category.assoc _ _ _
  | app s t i j =>
    simp [Tm.expr, Expr.raw, binary, Raw.erase, Ptr.graft, evalPtr, visible, i ok, j ok,
      applyVal, term, ty, ← Category.assoc]
    erw [S.comp_pair]
  | lam x D a t i =>
    have e := i (S.liftFits ρ ok x D a)
    simp [Tm.expr, Expr.raw, Raw.erase, Ptr.graft, evalPtr, visible, term, ty]
    rw [e]
    erw [S.comp_curry]
    rfl

theorem evalTerm {D : Ty Atom} (t : Tm Δ D) (k : X ⟶ S.context ρ Δ)
    (b : Nat → S.Val ρ X) :
    S.evalPtr ρ t.expr.raw.pointers k b = ⟨D, k ≫ S.term ρ t⟩ := by
  have ok : S.Fits ρ [] Ptr.free k k b := by
    intro x E m
    simp only [Binding.lookup]
    intro Y g d
    have q : ∃ F, (x,F) ∈ Δ.entries := ⟨_,m⟩
    have eq := Reading.lookupType (Γ := Δ) m q.choose_spec
    subst E
    simp only [evalPtr, freeVal, dite_eq_left q]
    congr 1
    exact Category.assoc _ _ _
  simpa only [Raw.pointers, Ptr.graft_free] using S.evalGraft ρ t ok

theorem assignment_lookup (σ : Assignment Δ Γ) (x : Nat) (D : Ty Atom)
    (m : (x,D) ∈ Γ.entries) :
    S.assignment ρ σ ≫ S.lookup ρ x D _ m = S.term ρ (σ x D m) :=
  S.tuple_lookup ρ Γ.entries (fun y E a => S.term ρ (σ y E a)) x D m

theorem substitution : EnvExpected.substitution.{u,v,w} := by
  intro Atom C inst S ρ Γ Δ D σ t r e
  let b := fun _ : Nat => S.unitVal ρ (S.context ρ Δ)
  have ok : S.Fits ρ [] σ.image (S.assignment ρ σ) (𝟙 (S.context ρ Δ)) b := by
    intro x E m
    simp only [Binding.lookup]
    intro Y g d
    have q : ∃ F, (x,F) ∈ Γ.entries := ⟨_,m⟩
    have eq := Reading.lookupType (Γ := Γ) m q.choose_spec
    subst E
    simp only [Assignment.image, dite_eq_left q, Category.comp_id, S.evalTerm, S.assignment_lookup]
  have a := S.evalTerm ρ r (𝟙 _) b
  unfold Substitutes at e
  rw [e, Category.id_comp] at a
  have z := a.symm.trans (S.evalGraft ρ t ok)
  exact eq_of_heq (Sigma.mk.inj z).2

theorem identity : EnvExpected.identity.{u,v,w} := by
  intro Atom C inst S ρ Γ
  exact S.tuple_id ρ Γ.entries Γ.distinct

theorem composition : EnvExpected.composition.{u,v,w} := by
  intro Atom C inst S ρ Γ Δ Θ σ τ
  constructor
  · exact ⟨fun x A m => (Reading.substitute τ (σ x A m)).choose,
      fun x A m => (Reading.substitute τ (σ x A m)).choose_spec⟩
  intro υ e
  exact Eq.trans (congrArg (S.tuple ρ Γ.entries (X := S.context ρ Θ))
    (funext fun x => funext fun A => funext fun m =>
      S.substitution ρ τ (σ x A m) (υ x A m) (e x A m)))
    (S.comp_tuple ρ (S.assignment ρ τ) Γ.entries (fun x A m => S.term ρ (σ x A m))).symm

end
end PC2D1.FND04.ChosenCCC.Data
