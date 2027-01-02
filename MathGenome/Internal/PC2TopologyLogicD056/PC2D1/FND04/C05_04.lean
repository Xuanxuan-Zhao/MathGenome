import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C05_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SynCCC

namespace PC2D1.FND04.SynCCC
open Evidence Evidence.Equations
universe u
noncomputable section
variable {Atom : Type u} {Γ : Ctx Atom} {X A B : Ty Atom}

theorem liftedProjections {x : Nat} (h : Γ.Fresh x) (A : Ty Atom) :
    let X := product Γ.entries
    let σ := projections (action Atom) Γ
    let τ := projections (action Atom) (Γ.extend x A h)
    asTuple ((envOf (reps σ)).lift h (fresh X) A) =
      fun y D m => sub (single (xy X A)) (τ y D m) := by
  intro X σ τ
  let e := envOf (reps σ)
  funext y D m
  rcases List.mem_cons.mp m with a|a
  · cases a
    have eq : τ x A List.mem_cons_self = q X A := by
      simp [τ, projections, Ctx.extend, nested, X]
      rfl
    rw [eq, subQ]
    refine Eq.trans (b := cls (yVar X A)) ?_ (pairQ (cls (xVar X A)) (cls (yVar X A))).symm
    apply Quotient.sound
    apply Evidence.Equiv.alpha
    change ptr (inst _ _) = ptr _
    erw [varPtr]
    simp [up]
    rfl
  · have ne : (y,D) ≠ (x,A) := fun b => h (List.mem_map.mpr ⟨(y,D), a, congrArg Prod.fst b⟩)
    have eq : τ y D (List.mem_cons_of_mem _ a) =
        sub (single (p X A)) (σ y D a) := by
      simp only [τ, projections, Ctx.extend, nested, dite_eq_right ne]
      rfl
    rw [eq, subComp, subP, show proj₁ (xy X A) = cls (xVar X A) from
      pairP (cls (xVar X A)) (cls (yVar X A))]
    have old : σ y D a = cls (inst e (.var y a)) :=
      (lookupClass σ y D a).symm.trans (eval σ _)
    rw [old, singleEnv (wk (fresh X) A) (xVar X A) rfl]
    exact Quotient.sound (liftVar e h (fresh X) y a)

theorem transposeProjections {x : Nat} (h : Γ.Fresh x) (t : Tm (Γ.extend x A h) B) :
    curry (action Atom) (sub (projections (action Atom) (Γ.extend x A h)) (cls t)) =
      sub (projections (action Atom) Γ) (cls (.lam x A h t)) := by
  change lam (sub (single (xy (product Γ.entries) A)) (sub _ _)) = _
  erw [assoc, ← liftedProjections h A, subEnv, eval]
  exact Quotient.sound (Evidence.Equiv.symm (lamE _ (fresh _) t))

local instance : CategoryTheory.Category.{u} (Ty Atom) := synCategory Atom
local notation "D₀" => synCCC Atom
local notation "S₀" => action Atom

theorem genericTy (A : Ty Atom) : (D₀).ty Ty.atom A = A := by
  induction A with
  | atom | one => rfl
  | prod A B i j => exact congrArg₂ Ty.prod i j
  | arr A B i j => exact congrArg₂ Ty.arr i j

theorem genericList (l : List (Nat × Ty Atom)) :
    (D₀).contextList Ty.atom l = product l := by
  induction l with
  | nil => rfl
  | cons e l i => exact congrArg₂ Ty.prod i (genericTy e.2)

private theorem headEq {X' A' : Ty Atom} (i : X = X') (j : A = A') :
    HEq (q X A) (q X' A') := by cases i; cases j; rfl

private theorem tailEq {X' A' B' : Ty Atom} (i : X = X') (j : A = A') (k : B = B')
    {f : Hom X B} {g : Hom X' B'} (e : HEq f g) :
    HEq (comp S₀ (p X A) f) (comp S₀ (p X' A') g) := by
  cases i; cases j; cases k; cases e; rfl

theorem genericLookup (x : Nat) (A : Ty Atom) (l : List (Nat × Ty Atom)) (m : (x,A) ∈ l) :
    HEq ((D₀).lookup Ty.atom x A l m) (nested S₀ x A l m) := by
  induction l with
  | nil => cases m
  | cons e l ih =>
    rw [ChosenCCC.Data.lookup, nested]
    by_cases he : (x,A) = e
    · subst e
      rw [dite_eq_left rfl, dite_eq_left rfl]
      exact HEq.trans (heq_of_eq ((laws Atom).right _)) (headEq (genericList l) (genericTy A))
    · simp only [dite_eq_right he]
      exact tailEq (genericList l) (genericTy e.2) (genericTy A) (ih _)

private theorem pairHEq {X' A' B' : Ty Atom} (i : X = X') (j : A = A') (k : B = B')
    {f : Hom X A} {f' : Hom X' A'} (hf : HEq f f')
    {g : Hom X B} {g' : Hom X' B'} (hg : HEq g g')
    : HEq (pair f g) (pair f' g') := by
  cases i; cases j; cases k; cases hf; cases hg; rfl

private theorem fstHEq {X' A' B' : Ty Atom} (i : X = X') (j : A = A') (k : B = B')
    {f : Hom X (.prod A B)} {f' : Hom X' (.prod A' B')} (hf : HEq f f')
    : HEq (comp S₀ f (p A B)) (comp S₀ f' (p A' B')) := by
  cases i; cases j; cases k; cases hf; rfl

private theorem sndHEq {X' A' B' : Ty Atom} (i : X = X') (j : A = A') (k : B = B')
    {f : Hom X (.prod A B)} {f' : Hom X' (.prod A' B')} (hf : HEq f f')
    : HEq (comp S₀ f (q A B)) (comp S₀ f' (q A' B')) := by
  cases i; cases j; cases k; cases hf; rfl

private theorem appHEq {X' A' B' : Ty Atom} (i : X = X') (j : A = A') (k : B = B')
    {f : Hom X (.arr A B)} {f' : Hom X' (.arr A' B')} (hf : HEq f f')
    {g : Hom X A} {g' : Hom X' A'} (hg : HEq g g')
    : HEq (comp S₀ (pair f g) (ev A B)) (comp S₀ (pair f' g') (ev A' B')) := by
  cases i; cases j; cases k; cases hf; cases hg; rfl

private theorem lamHEq {X' A' B' : Ty Atom} (i : X = X') (j : A = A') (k : B = B')
    {f : Hom (.prod X A) B} {f' : Hom (.prod X' A') B'} (hf : HEq f f')
    : HEq (curry S₀ f) (curry S₀ f') := by
  cases i; cases j; cases k; cases hf; rfl

theorem genericTerm {Γ : Ctx Atom} {A : Ty Atom} (t : Tm Γ A) :
    HEq ((D₀).term Ty.atom t) (sub (projections S₀ Γ) (cls t)) := by
  induction t with
  | @var Γ A x m =>
    rw [ChosenCCC.Data.term, lookupClass]
    exact genericLookup x A Γ.entries m
  | @star Γ =>
    rw [ChosenCCC.Data.term, (laws Atom).terminal (sub (projections S₀ Γ) (cls .star))]
    exact (show ∀ X Y : Ty Atom, X = Y →
      HEq (cls (Tm.star (Γ := input X))) (cls (Tm.star (Γ := input Y))) from
      fun _ _ e => by cases e; rfl) _ _ (genericList Γ.entries)
  | @pair Γ A B s t i j =>
    rw [ChosenCCC.Data.term]
    exact (pairHEq (genericList Γ.entries) (genericTy A) (genericTy B) i j).trans
      (heq_of_eq (subPair (projections S₀ Γ) (cls s) (cls t)).symm)
  | @fst Γ A B s i =>
    rw [ChosenCCC.Data.term]
    refine (fstHEq (genericList Γ.entries) (genericTy A) (genericTy B) i).trans (heq_of_eq ?_)
    change sub (single (sub _ (cls s))) (p A B) = _
    rw [subP, eval, eval]
    exact Quotient.sound (Evidence.Equiv.symm (fstE _ _))
  | @snd Γ A B s i =>
    rw [ChosenCCC.Data.term]
    refine (sndHEq (genericList Γ.entries) (genericTy A) (genericTy B) i).trans (heq_of_eq ?_)
    change sub (single (sub _ (cls s))) (q A B) = _
    rw [subQ, eval, eval]
    exact Quotient.sound (Evidence.Equiv.symm (sndE _ _))
  | @app Γ A B f a i j =>
    rw [ChosenCCC.Data.term]
    refine (appHEq (genericList Γ.entries) (genericTy A) (genericTy B) i j).trans (heq_of_eq ?_)
    exact (subEv _ _).trans (subApp (projections S₀ Γ) (cls f) (cls a)).symm
  | @lam Γ B x A h t i =>
    rw [ChosenCCC.Data.term]
    exact (lamHEq (genericList Γ.entries) (genericTy A) (genericTy B) i).trans
      (heq_of_eq (transposeProjections h t))

theorem represents (Atom : Type u) : Represents (action Atom) (laws Atom) :=
  ⟨genericTy, fun Γ => genericList Γ.entries, fun t => genericTerm t⟩

theorem classifying : Expected.classifying.{u} :=
  fun Atom => ⟨action Atom, laws Atom, represents Atom⟩
end
end PC2D1.FND04.SynCCC
