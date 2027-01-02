import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Equations
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ChosenCCC

namespace PC2D1.FND04.SynCCC
open Evidence Evidence.Equations
universe u
noncomputable section
variable {Atom : Type u} {X A B C : Ty Atom} {Γ : Ctx Atom}

def input (X : Ty Atom) : Ctx Atom := ⟨[(0,X)], by simp⟩
def z (X : Ty Atom) : Tm (input X) X := .var 0 List.mem_cons_self
abbrev Hom (X A : Ty Atom) := Class (input X) A

def single (s : Class Γ X) : Tuple Γ (input X) := by
  intro x D m
  obtain rfl : D = X := congrArg Prod.snd (List.mem_singleton.mp m)
  exact s

def pair (f : Class Γ A) (g : Class Γ B) : Class Γ (.prod A B) :=
  Quotient.liftOn₂ f g (fun s t => cls (.pair s t))
    (fun _ _ _ _ a b => Quotient.sound (Evidence.Equiv.pair a b))

def p (A B : Ty Atom) : Hom (.prod A B) A := cls (.fst (z _))
def q (A B : Ty Atom) : Hom (.prod A B) B := cls (.snd (z _))
def ev (A B : Ty Atom) : Hom (.prod (.arr A B) A) B :=
  cls (.app (.fst (z _)) (.snd (z _)))

theorem fresh (X : Ty Atom) : (input X).Fresh 1 := by simp [Ctx.Fresh, input]
abbrev body (X A : Ty Atom) := (input X).extend 1 A (fresh X)
def xy (X A : Ty Atom) : Class (body X A) (.prod X A) :=
  cls (.pair (.var 0 (List.mem_cons_of_mem _ List.mem_cons_self)) (.var 1 List.mem_cons_self))

def lam (t : Class (body X A) B) : Hom X (.arr A B) :=
  Quotient.liftOn t (fun s => cls (.lam 1 A (fresh X) s))
    (fun _ _ a => Quotient.sound (Evidence.Equiv.lam a))

variable (S : Action Atom)
def comp (f : Hom X A) (g : Hom A B) : Hom X B := S.sub (single f) g
def curry (k : Hom (.prod X A) B) : Hom X (.arr A B) :=
  lam (S.sub (single (xy X A)) k)
def uncurry (g : Hom X (.arr A B)) : Hom (.prod X A) B :=
  comp S (pair (comp S (p X A) g) (q X A)) (ev A B)

structure Laws : Prop where
  left {X A : Ty Atom} (f : Hom X A) : comp S (cls (z X)) f = f
  right {X A : Ty Atom} (f : Hom X A) : comp S f (cls (z A)) = f
  assoc {X A B C : Ty Atom} (f : Hom X A) (g : Hom A B) (h : Hom B C) :
    comp S (comp S f g) h = comp S f (comp S g h)
  terminal {X : Ty Atom} (f : Hom X .one) : f = cls .star
  fst {X A B : Ty Atom} (f : Hom X A) (g : Hom X B) : comp S (pair f g) (p A B) = f
  snd {X A B : Ty Atom} (f : Hom X A) (g : Hom X B) : comp S (pair f g) (q A B) = g
  eta {X A B : Ty Atom} (f : Hom X (.prod A B)) : pair (comp S f (p A B)) (comp S f (q A B)) = f
  betaArr {X A B : Ty Atom} (k : Hom (.prod X A) B) : uncurry S (curry S k) = k
  etaArr {X A B : Ty Atom} (g : Hom X (.arr A B)) : curry S (uncurry S g) = g

@[instance_reducible] def category (L : Laws S) : CategoryTheory.Category.{u} (Ty Atom) where
  Hom := Hom
  id X := cls (z X)
  comp := comp S
  id_comp := L.left
  comp_id := L.right
  assoc := L.assoc

def chosen (L : Laws S) : letI := category S L; ChosenCCC.Data (Ty Atom) := by
  letI := category S L
  exact { 
    one := .one
    bang _ := cls .star
    unique := L.terminal
    prod := Ty.prod
    p := p
    q := q
    pair := pair
    pair_p := L.fst
    pair_q := L.snd
    pair_eta := L.eta
    exp := Ty.arr
    ev := ev
    curry := curry S
    uncurry_curry := L.betaArr
    curry_uncurry := L.etaArr
  }

def Expected.existsLaws : Prop := ∀ (Atom : Type u), ∃ S : Action Atom, Laws S
end
end PC2D1.FND04.SynCCC
