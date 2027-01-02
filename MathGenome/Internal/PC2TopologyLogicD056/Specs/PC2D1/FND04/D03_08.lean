import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GInterpret
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GUnivalence
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CircleRules

open CategoryTheory
universe u
namespace PC2D1.FND04.D03_08
open GContext GCodes GInterpret TheoryT TheoryT.Syntax TheoryT.Judgment
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Present the added object constant as the bottom parameter of a telescope.
The interpretation supplies its value in every context by restriction. -/
def Expected.modelExists : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsInaccessible →
  ∃ M : Model κ, Interpretation M ∧
  ∃ A : Ty κ empty, Eval M [] IdToEquiv.univalence (.type A) ∧
  ∃ w : Tm A, ∀ {G : Context.{u+1}} (r : G ⥤ empty),
    Fits M [IdToEquiv.univalence] [⟨A.sub r, pull w r⟩] ∧
    ∀ (Γ : Ctx) (ρ : Env κ G),
      Fits M (Γ ++ [IdToEquiv.univalence]) (ρ ++ [⟨A.sub r, pull w r⟩]) →
      (∀ e C, Provable fragment (has (Γ ++ [IdToEquiv.univalence]) e C) →
        ∃ v, Eval M (ρ ++ [⟨A.sub r, pull w r⟩]) e v ∧
          Classifies M (ρ ++ [⟨A.sub r, pull w r⟩]) C v) ∧
      (∀ e f C, Provable fragment (equal (Γ ++ [IdToEquiv.univalence]) e f C) →
        ∃ v, Eval M (ρ ++ [⟨A.sub r, pull w r⟩]) e v ∧
          Eval M (ρ ++ [⟨A.sub r, pull w r⟩]) f v ∧
          Classifies M (ρ ++ [⟨A.sub r, pull w r⟩]) C v)

def Expected.ordinary : Prop :=
  ∀ {V : Type u} (D : V → Type u) (c : V) (e : D c ≃ Bool),
    let s := (e.trans (Equiv.swap false true)).trans e.symm
    Nonempty (Unique (c = c)) ∧ Equiv.refl (D c) ≠ s ∧
    (∀ f : D c ≃ D c, f = Equiv.refl _ ∨ f = s) ∧
    ¬ Function.Bijective (fun p : c = c => Equiv.cast (congrArg D p))

open GUnivalence in
def Expected.noIntegers : Prop :=
  ∀ {κ : Cardinal.{u}} (X : Code κ) (b : (decoded X).C),
    (∀ p : (paths (decoded X) b b).C, p = Discrete.mk (𝟙 b)) ∧
    IsEmpty (eqvs (paths (decoded X) b b) (disc (ULift.{u+1} (ℕ ⊕ ℕ)))).C

def loopCtx : Ctx := [ident univ (.var 0) (.var 0),univ]
open CircleRules PathOps in
def Expected.recursor : Prop :=
  let s := CircleRules.recursor univ (.var 1) (.var 0)
  Provable rules (tm loopCtx s (arr S univ)) ∧
  Provable rules (tmEq loopCtx (ev S univ s b) (.var 1) univ) ∧
  ∃ w, Provable rules (tm loopCtx w (recLoop univ (.var 1) (.var 0)))

variable {κ : Cardinal.{u}} {G : Context.{u+1}}
def asSection (s : Codes κ G) : Section (universeFamily κ G) where
  obj := s.obj
  map f := s.map f
  map_id := s.map_id
  map_comp f g := (s.map_comp f g).trans (Category.id_comp _).symm

abbrev atBase {X : Codes κ G} (b : Section (El X)) (s : Codes κ (extend (El X))) :=
  asSection (G := G) (GIdentity.graph b ⋙ s)

open GIdentity in
def motive {X : Codes κ G} (b : Section (El X)) (s : Codes κ (extend (El X))) :
    Family (Based b) :=
  identity (restrict (atBase b s) (H := Based b) (forgetPath b))
    (asSection (G := Based b) (proj (paths b) ⋙ s))

open GIdentity in
def action {X : Codes κ G} (b : Section (El X)) (s : Codes κ (extend (El X)))
    (p : Section (identity b b)) : Section (identity (atBase b s) (atBase b s)) :=
  J b (motive b s) (reflTerm (atBase b s)) b p

def AtSwap (D : Code κ) (p : D ⟶ D) : Prop :=
  ∃ M : Model κ, Interpretation M ∧
  ∃ (H : Context.{u+1}) (ρ : Env κ H) (d : Tm (Ty.U κ H))
    (q : Section (GIdentity.identity d d)) (x : H),
    Generic M loopCtx ρ ∧ Eval M ρ (.var 1) (.term (Ty.U κ H) d) ∧
    Eval M ρ (.var 0) (.term _ ((M.path (Ty.U κ H) d d).terms q)) ∧
    (show Code κ from d.obj x) = D ∧ HEq (q.obj x) (Discrete.mk p)

def Expected.noCircle : Prop :=
  ∀ (κ : Cardinal.{u}), κ.IsInaccessible →
  ∃ (D : Code κ) (e : ↥D.set ≃ Bool),
    let swap : D ⟶ D := (e.trans (Equiv.swap false true)).trans e.symm
    AtSwap D swap ∧
    ∀ {G : Context.{u+1}} (X : Codes κ G) (b : Section (El X))
      (p : Section (GIdentity.identity b b)) (s : Codes κ (extend (El X))) (x : G)
      (h : (show Code κ from (atBase b s).obj x) = D),
      p = GIdentity.reflTerm b ∧ action b s p = GIdentity.reflTerm (atBase b s) ∧
      IsEmpty ((action b s p).obj x ⟶
        Discrete.mk (eqToHom h ≫ swap ≫ eqToHom h.symm))
end
end PC2D1.FND04.D03_08
