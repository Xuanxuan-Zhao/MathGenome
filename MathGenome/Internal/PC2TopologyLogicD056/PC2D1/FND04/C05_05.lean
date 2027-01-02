import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C05_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.StrictFunctor
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C05_04

namespace PC2D1.FND04.Freeness
open CategoryTheory Evidence Evidence.Equations SynCCC ChosenCCC
universe u v w
noncomputable section
variable {Atom : Type u} {Γ : Ctx Atom} {X A B : Ty Atom}
local instance : Category.{u} (Ty Atom) := synCategory Atom
local notation "D₀" => synCCC Atom
local notation "S₀" => action Atom

def pack (l : List (Nat × Ty Atom)) (σ : ∀ x A, (x,A) ∈ l → Class Γ A) :
    Class Γ (product l) :=
  match l with
  | [] => cls .star
  | (x,A) :: l => pair (pack l (fun y B m => σ y B (List.mem_cons_of_mem _ m)))
      (σ x A List.mem_cons_self)

theorem unpack (l : List (Nat × Ty Atom)) (σ : ∀ x A, (x,A) ∈ l → Class Γ A)
    (x : Nat) (A : Ty Atom) (m : (x,A) ∈ l) :
    sub (single (pack l σ)) (nested S₀ x A l m) = σ x A m := by
  induction l with
  | nil => cases m
  | cons e l ih =>
    obtain ⟨y,B⟩ := e
    rw [nested]
    by_cases he : (x,A) = (y,B)
    · cases he
      erw [dite_eq_left rfl, subQ, pack, pairQ]
    · rw [dite_eq_right he]
      change sub _ (sub (single (p _ _)) _) = _
      erw [subComp, subP, pack, pairP]
      exact ih _ _

theorem restore (s : Class Γ A) :
    sub (single (pack Γ.entries (vars Γ))) (sub (projections S₀ Γ) s) = s := by
  rw [assoc]
  have e : (fun x B m => sub (single (pack Γ.entries (vars Γ)))
      (projections S₀ Γ x B m)) = vars Γ := by
    funext x B m
    exact unpack Γ.entries (vars Γ) x B m
  rw [e, identity]

theorem complete : Expected.complete.{u,v,w} := by
  intro Atom Γ A s t
  constructor
  · intro h
    have eq := eq_of_heq ((genericTerm s).symm.trans
      ((heq_of_eq (h.1 (synCCC Atom) Ty.atom)).trans (genericTerm t)))
    apply Quotient.exact (s := equationSetoid Γ A)
    change cls s = cls t
    exact (restore (cls s)).symm.trans
      ((congrArg (sub (single (pack Γ.entries (vars Γ)))) eq).trans (restore (cls t)))
  · exact fun h => ⟨fun T ρ => Data.soundness T ρ h, fun T ρ => Data.soundness T ρ h⟩

variable {C : Type w} [Category.{v} C] {T : Data C} {ρ : Atom → C}

/-- Arrow data after identifying the object function by induction on types. -/
structure Mapping (T : Data C) (ρ : Atom → C) where
  map : ∀ {X A : Ty Atom}, SynCCC.Hom X A → (T.ty ρ X ⟶ T.ty ρ A)
  id (X : Ty Atom) : map (cls (z X)) = 𝟙 _
  seq {X A B : Ty Atom} (f : SynCCC.Hom X A) (g : SynCCC.Hom A B) :
    map (comp (action Atom) f g) = map f ≫ map g
  first (A B : Ty Atom) : map (p A B) = T.p (T.ty ρ A) (T.ty ρ B)
  second (A B : Ty Atom) : map (q A B) = T.q (T.ty ρ A) (T.ty ρ B)
  evaluation (A B : Ty Atom) : map (ev A B) = T.ev (T.ty ρ A) (T.ty ρ B)

namespace Mapping
variable (F G : Mapping T ρ)

theorem pairing (f : SynCCC.Hom X A) (g : SynCCC.Hom X B) :
    F.map (pair f g) = T.pair (F.map f) (F.map g) := by
  have a := F.seq (pair f g) (p A B)
  have b := F.seq (pair f g) (q A B)
  rw [(laws Atom).fst, F.first] at a
  rw [(laws Atom).snd, F.second] at b
  rw [a, b]
  exact (T.pair_eta _).symm

theorem transpose (k : SynCCC.Hom (.prod X A) B) :
    F.map (curry S₀ k) = T.curry (X := T.ty ρ X) (A := T.ty ρ A) (F.map k) := by
  have h := congrArg (fun f => F.map f) ((laws Atom).betaArr k)
  dsimp only [uncurry] at h
  rw [F.seq, F.pairing, F.seq, F.first, F.second, F.evaluation] at h
  rw [← h]
  exact (T.curry_uncurry _).symm

theorem agreeLookup (x : Nat) (A : Ty Atom) (l : List (Nat × Ty Atom)) (m : (x,A) ∈ l) :
    F.map ((D₀).lookup Ty.atom x A l m) = G.map ((D₀).lookup Ty.atom x A l m) := by
  induction l with
  | nil => cases m
  | cons e l ih =>
    rw [Data.lookup]
    by_cases he : (x,A) = e
    · subst e
      erw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
      exact (F.second _ _).trans (G.second _ _).symm
    · rw [dite_eq_right he]
      change F.map (comp S₀ (p _ _) _) = G.map (comp S₀ (p _ _) _)
      rw [F.seq, G.seq, F.first, G.first, ih]

theorem agreeTerm (t : Tm Γ A) :
    F.map ((D₀).term Ty.atom t) = G.map ((D₀).term Ty.atom t) := by
  induction t with
  | var x m => exact F.agreeLookup G x _ _ m
  | @star Γ =>
    have h (H : Mapping T ρ) :
        H.map ((D₀).term Ty.atom (Tm.star (Γ := Γ))) = T.bang _ :=
      T.unique _
    exact (h F).trans (h G).symm
  | pair s t i j =>
    rw [Data.term]
    erw [F.pairing, G.pairing, i, j]
  | fst s i =>
    rw [Data.term]
    erw [F.seq, G.seq, F.first, G.first, i]
  | snd s i =>
    rw [Data.term]
    erw [F.seq, G.seq, F.second, G.second, i]
  | app f a i j =>
    rw [Data.term]
    erw [F.seq, G.seq, F.pairing, G.pairing, F.evaluation, G.evaluation, i, j]
  | lam x A h t i =>
    rw [Data.term]
    erw [F.transpose, G.transpose, i]
    rfl

theorem transfer {X' A' : Ty Atom} (i : X = X') (j : A = A')
    {f : SynCCC.Hom X A} {g : SynCCC.Hom X' A'} (e : HEq f g)
    (h : F.map f = G.map f) : F.map g = G.map g := by
  cases i
  cases j
  cases e
  exact h

theorem agree (f : SynCCC.Hom X A) : F.map f = G.map f := by
  refine Quotient.inductionOn f fun t => ?_
  have h := F.transfer G (genericList (input X).entries) (genericTy A)
    (genericTerm t) (F.agreeTerm G t)
  let i : SynCCC.Hom X (.prod .one X) := pair (cls .star) (cls (z X))
  have hi : F.map i = G.map i := by
    unfold i
    rw [F.pairing, G.pairing, F.id, G.id]
    exact congrArg (fun k => T.pair k (𝟙 (T.ty ρ X)))
      ((T.unique _).trans (T.unique _).symm)
  have r : comp S₀ i (sub (projections S₀ (input X)) (cls t)) = cls t := restore (cls t)
  exact (congrArg (fun g => F.map g) r).symm.trans (by
    erw [F.seq, hi, h, ← G.seq, r]
    rfl)
end Mapping

theorem actionUnique (S : Action Atom) : S = S₀ := by
  have e : @S.sub = @(action Atom).sub := by
    funext Γ Δ A σ f
    refine Quotient.inductionOn f fun s => ?_
    obtain ⟨t,ht⟩ := Reading.substitute (reps σ) s
    have h := (S.compute _ ht).trans (compute _ ht).symm
    rw [tupleReps] at h
    exact h
  cases S
  unfold action at *
  dsimp at e
  cases e
  rfl

theorem objects (F : Ty Atom ⥤ C) (h : Strict (synCCC Atom) T F)
    (a : ∀ x, F.obj (.atom x) = ρ x) : F.obj = T.ty ρ := by
  funext A
  induction A with
  | atom x => exact a x
  | one => exact h.one
  | prod A B i j => exact (h.prod A B).trans (congrArg₂ T.prod i j)
  | arr A B i j => exact (h.exp A B).trans (congrArg₂ T.exp i j)

theorem unique (F G : Ty Atom ⥤ C) (h : Strict (synCCC Atom) T F)
    (a : ∀ x, F.obj (.atom x) = ρ x) (k : Strict (synCCC Atom) T G)
    (b : ∀ x, G.obj (.atom x) = ρ x) : F = G := by
  have i := objects F h a
  have j := objects G k b
  cases F with
  | mk f m mi mc =>
    cases G with
    | mk g n ni nc =>
      change f = T.ty ρ at i
      change g = T.ty ρ at j
      subst f g
      let M : Mapping T ρ := {
        map := @m
        id := mi
        seq := @mc
        first := fun A B => (h.p A B).trans (Category.id_comp _)
        second := fun A B => (h.q A B).trans (Category.id_comp _)
        evaluation := fun A B => (h.ev A B).trans (Category.id_comp _) }
      let N : Mapping T ρ := {
        map := @n
        id := ni
        seq := @nc
        first := fun A B => (k.p A B).trans (Category.id_comp _)
        second := fun A B => (k.q A B).trans (Category.id_comp _)
        evaluation := fun A B => (k.ev A B).trans (Category.id_comp _) }
      have e : @m = @n := by
        funext X A f
        exact M.agree N f
      cases e
      rfl

theorem free : Expected.free.{u,v,w} := by
  intro Atom C inst S L T ρ
  have e := actionUnique S
  subst S
  obtain ⟨F,h,d,_⟩ := StrictFunctor.extension (action Atom) L T ρ
  have a : ∀ x, F.obj (.atom x) = ρ x := fun x => d (.atom x)
  exact ⟨F, ⟨h,a⟩, fun G w => unique G F w.1 w.2 h a⟩

end
end PC2D1.FND04.Freeness
