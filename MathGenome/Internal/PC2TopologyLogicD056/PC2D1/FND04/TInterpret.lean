import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TCodes
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TInterpret
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C04_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C04_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SetFamilies

universe u
namespace PC2D1.FND04.TInterpret
open TheoryT SetFamilies SetTrees C04_04 C04_05
noncomputable section
open scoped Classical

def interpretDenote := denote.{u}
def interpretSubstitution := substitution.{u}

theorem existence : Expected.existence.{u} := by
  intro κ h
  exact ⟨⟨κ,h,C04_05.sup,C04_05.treeRec,C04_05.natRec,
    fun B => sup_grafts B,tree_eq,nat_eq⟩,rfl⟩

variable {m : Model.{u}} {h : Head} {rs ss : List Argument.{u}} {z w : ZFSet.{u}}

set_option maxHeartbeats 3000000 in
theorem Step.unique (p : Step m h rs z) (q : Step m h rs w) : z = w := by
  cases p with
  | @pi _ _ A B h0 h1 =>
    cases q
    rename_i A' B' k0 k1
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    rfl
  | @cPi _ _ A B h0 h1 =>
    cases q
    rename_i A' B' k0 k1
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    rfl
  | @sigma _ _ A B h0 h1 =>
    cases q
    rename_i A' B' k0 k1
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    rfl
  | @cSigma _ _ A B h0 h1 =>
    cases q
    rename_i A' B' k0 k1
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    rfl
  | @tree _ _ A B h0 h1 =>
    cases q
    rename_i A' B' k0 k1
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    rfl
  | @cTree _ _ A B h0 h1 =>
    cases q
    rename_i A' B' k0 k1
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    rfl
  | @lam _ _ _ A B t h0 h1 h2 =>
    cases q
    rename_i A' B' t' k0 k1 k2
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    have e : t = t' := by
      funext x
      apply Subtype.ext
      exact Option.some.inj ((h2 x).symm.trans (k2 x))
    subst t'
    rfl
  | @app _ _ _ _ A B f a h0 h1 h2 h3 =>
    cases q
    rename_i A' B' f' a' k0 k1 k2 k3
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    have e : f = f' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst f'
    have e : a = a' := by
      apply Subtype.ext
      exact Option.some.inj ((h3 ).symm.trans (k3 ))
    subst a'
    rfl
  | @pair _ _ _ _ A B a t h0 h1 h2 h3 =>
    cases q
    rename_i A' B' a' t' k0 k1 k2 k3
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    have e : a = a' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst a'
    have e : t = t' := by
      apply Subtype.ext
      exact Option.some.inj ((h3 ).symm.trans (k3 ))
    subst t'
    rfl
  | @fst _ _ _ A B v h0 h1 h2 =>
    cases q
    rename_i A' B' v' k0 k1 k2
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    have e : v = v' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst v'
    rfl
  | @snd _ _ _ A B v h0 h1 h2 =>
    cases q
    rename_i A' B' v' k0 k1 k2
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    have e : v = v' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst v'
    rfl
  | @ident _ _ _ A a b h0 h1 h2 =>
    cases q
    rename_i A' a' b' k0 k1 k2
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : a = a' := by
      apply Subtype.ext
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst a'
    have e : b = b' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst b'
    rfl
  | @cId _ _ _ A a b h0 h1 h2 =>
    cases q
    rename_i A' a' b' k0 k1 k2
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : a = a' := by
      apply Subtype.ext
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst a'
    have e : b = b' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst b'
    rfl
  | @refl _ _ A a h0 h1 =>
    cases q
    rename_i A' a' k0 k1
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : a = a' := by
      apply Subtype.ext
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst a'
    rfl
  | @based _ _ _ _ _ _ A a D d b q h0 h1 h2 h3 h4 h5 =>
    cases q
    rename_i A' a' D' d' b' q' k0 k1 k2 k3 k4 k5
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : a = a' := by
      apply Subtype.ext
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst a'
    have e : D = D' := by
      funext y p
      exact Option.some.inj ((h2 y p).symm.trans (k2 y p))
    subst D'
    have e : d = d' := by
      apply Subtype.ext
      exact Option.some.inj ((h3 ).symm.trans (k3 ))
    subst d'
    have e : b = b' := by
      apply Subtype.ext
      exact Option.some.inj ((h4 ).symm.trans (k4 ))
    subst b'
    have e : q = q' := by
      apply Subtype.ext
      exact Option.some.inj ((h5 ).symm.trans (k5 ))
    subst q'
    rfl
  | void => cases q; rfl
  | cVoid => cases q; rfl
  | unit => cases q; rfl
  | cUnit => cases q; rfl
  | star => cases q; rfl
  | nat => cases q; rfl
  | cNat => cases q; rfl
  | zero => cases q; rfl
  | univ => cases q; rfl
  | @el _ c h0 =>
    cases q
    rename_i c' k0
    have e : c = c' := by
      apply Subtype.ext
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst c'
    rfl
  | @plus _ _ A Y h0 h1 =>
    cases q
    rename_i A' Y' k0 k1
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : Y = Y' := by
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst Y'
    rfl
  | @cPlus _ _ A Y h0 h1 =>
    cases q
    rename_i A' Y' k0 k1
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : Y = Y' := by
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst Y'
    rfl
  | @left _ _ _ A Y a h0 h1 h2 =>
    cases q
    rename_i A' Y' a' k0 k1 k2
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : Y = Y' := by
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst Y'
    have e : a = a' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst a'
    rfl
  | @right _ _ _ A Y y h0 h1 h2 =>
    cases q
    rename_i A' Y' y' k0 k1 k2
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : Y = Y' := by
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst Y'
    have e : y = y' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst y'
    rfl
  | @succ _ n h0 =>
    cases q
    rename_i n' k0
    have e : n = n' := by
      apply Subtype.ext
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst n'
    rfl
  | @abort _ _ D v h0 h1 =>
    cases q
    rename_i D' v' k0 k1
    have e : D = D' := by
      funext x
      exact Option.some.inj ((h0 x).symm.trans (k0 x))
    subst D'
    have e : v = v' := by
      apply Subtype.ext
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst v'
    rfl
  | @unitRec _ _ _ D d v h0 h1 h2 =>
    cases q
    rename_i D' d' v' k0 k1 k2
    have e : D = D' := by
      funext x
      exact Option.some.inj ((h0 x).symm.trans (k0 x))
    subst D'
    have e : d = d' := by
      apply Subtype.ext
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst d'
    have e : v = v' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst v'
    rfl
  | @cases _ _ _ _ _ _ A Y D l r v h0 h1 h2 h3 h4 h5 =>
    cases q
    rename_i A' Y' D' l' r' v' k0 k1 k2 k3 k4 k5
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : Y = Y' := by
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst Y'
    have e : D = D' := by
      funext x
      exact Option.some.inj ((h2 x).symm.trans (k2 x))
    subst D'
    have e : l = l' := by
      funext x
      apply Subtype.ext
      exact Option.some.inj ((h3 x).symm.trans (k3 x))
    subst l'
    have e : r = r' := by
      funext y
      apply Subtype.ext
      exact Option.some.inj ((h4 y).symm.trans (k4 y))
    subst r'
    have e : v = v' := by
      apply Subtype.ext
      exact Option.some.inj ((h5 ).symm.trans (k5 ))
    subst v'
    rfl
  | @natRec _ _ _ _ D z s v h0 h1 h2 h3 =>
    cases q
    rename_i D' z' s' v' k0 k1 k2 k3
    have e : D = D' := by
      funext x
      exact Option.some.inj ((h0 x).symm.trans (k0 x))
    subst D'
    have e : z = z' := by
      apply Subtype.ext
      exact Option.some.inj ((h1 ).symm.trans (k1 ))
    subst z'
    have e : s = s' := by
      funext n t
      apply Subtype.ext
      exact Option.some.inj ((h2 n t).symm.trans (k2 n t))
    subst s'
    have e : v = v' := by
      apply Subtype.ext
      exact Option.some.inj ((h3 ).symm.trans (k3 ))
    subst v'
    rfl
  | @sup _ _ _ _ A B a f h0 h1 h2 h3 =>
    cases q
    rename_i A' B' a' f' k0 k1 k2 k3
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    have e : a = a' := by
      apply Subtype.ext
      exact Option.some.inj ((h2 ).symm.trans (k2 ))
    subst a'
    have e : f = f' := by
      apply Subtype.ext
      exact Option.some.inj ((h3 ).symm.trans (k3 ))
    subst f'
    rfl
  | @treeRec _ _ _ _ _ A B D d v h0 h1 h2 h3 h4 =>
    cases q
    rename_i A' B' D' d' v' k0 k1 k2 k3 k4
    have e : A = A' := by
      exact Option.some.inj ((h0 ).symm.trans (k0 ))
    subst A'
    have e : B = B' := by
      funext x
      exact Option.some.inj ((h1 x).symm.trans (k1 x))
    subst B'
    have e : D = D' := by
      funext x
      exact Option.some.inj ((h2 x).symm.trans (k2 x))
    subst D'
    have e : d = d' := by
      funext x f g
      apply Subtype.ext
      exact Option.some.inj ((h3 x f g).symm.trans (k3 x f g))
    subst d'
    have e : v = v' := by
      apply Subtype.ext
      exact Option.some.inj ((h4 ).symm.trans (k4 ))
    subst v'
    rfl

def Preserves (r s : Argument.{u}) : Prop := ∀ xs v, r xs = some v → s xs = some v

set_option maxHeartbeats 4000000 in
theorem Step.more (p : Step m h rs z) (le : List.Forall₂ Preserves rs ss) :
    Step m h ss z := by
  cases p with
  | @pi _ _ A B h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .pi (A := A) (B := B)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
  | @cPi _ _ A B h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .cPi (A := A) (B := B)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
  | @sigma _ _ A B h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .sigma (A := A) (B := B)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
  | @cSigma _ _ A B h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .cSigma (A := A) (B := B)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
  | @tree _ _ A B h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .tree (A := A) (B := B)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
  | @cTree _ _ A B h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .cTree (A := A) (B := B)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
  | @lam _ _ _ A B t h0 h1 h2 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le
    exact .lam (A := A) (B := B) (t := t)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
      (fun x => e2 _ _ (h2 x))
  | @app _ _ _ _ A B f a h0 h1 h2 h3 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le with | cons e3 le =>
    cases le
    exact .app (A := A) (B := B) (f := f) (a := a)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
      (e2 _ _ (h2 ))
      (e3 _ _ (h3 ))
  | @pair _ _ _ _ A B a t h0 h1 h2 h3 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le with | cons e3 le =>
    cases le
    exact .pair (A := A) (B := B) (a := a) (t := t)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
      (e2 _ _ (h2 ))
      (e3 _ _ (h3 ))
  | @fst _ _ _ A B v h0 h1 h2 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le
    exact .fst (A := A) (B := B) (v := v)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
      (e2 _ _ (h2 ))
  | @snd _ _ _ A B v h0 h1 h2 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le
    exact .snd (A := A) (B := B) (v := v)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
      (e2 _ _ (h2 ))
  | @ident _ _ _ A a b h0 h1 h2 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le
    exact .ident (A := A) (a := a) (b := b)
      (e0 _ _ (h0 ))
      (e1 _ _ (h1 ))
      (e2 _ _ (h2 ))
  | @cId _ _ _ A a b h0 h1 h2 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le
    exact .cId (A := A) (a := a) (b := b)
      (e0 _ _ (h0 ))
      (e1 _ _ (h1 ))
      (e2 _ _ (h2 ))
  | @refl _ _ A a h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .refl (A := A) (a := a)
      (e0 _ _ (h0 ))
      (e1 _ _ (h1 ))
  | @based _ _ _ _ _ _ A a D d b q h0 h1 h2 h3 h4 h5 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le with | cons e3 le =>
    cases le with | cons e4 le =>
    cases le with | cons e5 le =>
    cases le
    exact .based (A := A) (a := a) (D := D) (d := d) (b := b) (q := q)
      (e0 _ _ (h0 ))
      (e1 _ _ (h1 ))
      (fun y p => e2 _ _ (h2 y p))
      (e3 _ _ (h3 ))
      (e4 _ _ (h4 ))
      (e5 _ _ (h5 ))
  | void => cases le; exact .void
  | cVoid => cases le; exact .cVoid
  | unit => cases le; exact .unit
  | cUnit => cases le; exact .cUnit
  | star => cases le; exact .star
  | nat => cases le; exact .nat
  | cNat => cases le; exact .cNat
  | zero => cases le; exact .zero
  | univ => cases le; exact .univ
  | @el _ c h0 =>
    cases le with | cons e0 le =>
    cases le
    exact .el (c := c)
      (e0 _ _ (h0 ))
  | @plus _ _ A Y h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .plus (A := A) (Y := Y)
      (e0 _ _ (h0 ))
      (e1 _ _ (h1 ))
  | @cPlus _ _ A Y h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .cPlus (A := A) (Y := Y)
      (e0 _ _ (h0 ))
      (e1 _ _ (h1 ))
  | @left _ _ _ A Y a h0 h1 h2 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le
    exact .left (A := A) (Y := Y) (a := a)
      (e0 _ _ (h0 ))
      (e1 _ _ (h1 ))
      (e2 _ _ (h2 ))
  | @right _ _ _ A Y y h0 h1 h2 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le
    exact .right (A := A) (Y := Y) (y := y)
      (e0 _ _ (h0 ))
      (e1 _ _ (h1 ))
      (e2 _ _ (h2 ))
  | @succ _ n h0 =>
    cases le with | cons e0 le =>
    cases le
    exact .succ (n := n)
      (e0 _ _ (h0 ))
  | @abort _ _ D v h0 h1 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le
    exact .abort (D := D) (v := v)
      (fun x => e0 _ _ (h0 x))
      (e1 _ _ (h1 ))
  | @unitRec _ _ _ D d v h0 h1 h2 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le
    exact .unitRec (D := D) (d := d) (v := v)
      (fun x => e0 _ _ (h0 x))
      (e1 _ _ (h1 ))
      (e2 _ _ (h2 ))
  | @cases _ _ _ _ _ _ A Y D l r v h0 h1 h2 h3 h4 h5 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le with | cons e3 le =>
    cases le with | cons e4 le =>
    cases le with | cons e5 le =>
    cases le
    exact .cases (A := A) (Y := Y) (D := D) (l := l) (r := r) (v := v)
      (e0 _ _ (h0 ))
      (e1 _ _ (h1 ))
      (fun x => e2 _ _ (h2 x))
      (fun x => e3 _ _ (h3 x))
      (fun y => e4 _ _ (h4 y))
      (e5 _ _ (h5 ))
  | @natRec _ _ _ _ D z s v h0 h1 h2 h3 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le with | cons e3 le =>
    cases le
    exact .natRec (D := D) (z := z) (s := s) (v := v)
      (fun x => e0 _ _ (h0 x))
      (e1 _ _ (h1 ))
      (fun n t => e2 _ _ (h2 n t))
      (e3 _ _ (h3 ))
  | @sup _ _ _ _ A B a f h0 h1 h2 h3 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le with | cons e3 le =>
    cases le
    exact .sup (A := A) (B := B) (a := a) (f := f)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
      (e2 _ _ (h2 ))
      (e3 _ _ (h3 ))
  | @treeRec _ _ _ _ _ A B D d v h0 h1 h2 h3 h4 =>
    cases le with | cons e0 le =>
    cases le with | cons e1 le =>
    cases le with | cons e2 le =>
    cases le with | cons e3 le =>
    cases le with | cons e4 le =>
    cases le
    exact .treeRec (A := A) (B := B) (D := D) (d := d) (v := v)
      (e0 _ _ (h0 ))
      (fun x => e1 _ _ (h1 x))
      (fun x => e2 _ _ (h2 x))
      (fun x f g => e3 _ _ (h3 x f g))
      (e4 _ _ (h4 ))

theorem dispatch_iff : dispatch m h rs = some z ↔ Step m h rs z := by
  unfold dispatch
  split
  next p =>
    constructor
    · intro e
      exact Option.some.inj e ▸ p.choose_spec
    · intro q
      exact congrArg some (p.choose_spec.unique q)
  next p =>
    exact ⟨by simp, fun q => (p ⟨_,q⟩).elim⟩

theorem spine (ρ : Values.{u}) (ts : List Expr) (e : Expr) :
    run m (ts.foldl Expr.join e) ρ [] rs =
    run m e ρ [] (ts.map (fun t xs => run m t ρ xs []) ++ rs) := by
  induction ts generalizing e rs with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, ih, run, List.map_cons, List.cons_append]

theorem constructors : Expected.constructors.{u} := by
  intro m ρ h ts z
  rw [denote, spine, List.append_nil, run, dispatch_iff]

theorem coordinates : Expected.coordinates.{u} := by
  intro m Γ G ρ t
  induction t with
  | nil =>
    intro g
    exact (ZFSet.mem_singleton.mp g.property).symm
  | cons B _ _ ih =>
    intro z
    rw [pack,ih]
    exact congrArg Subtype.val (tag_components B z)

theorem run_rename (e : Expr) {ρ δ xs : Values.{u}} (σ : Nat → Nat)
    (hσ : ∀ i x, ρ[i]? = some x → δ[σ i]? = some x)
    (le : List.Forall₂ Preserves rs ss) (p : run m e ρ xs rs = some z) :
    run m (rename σ e) δ xs ss = some z := by
  induction e generalizing ρ δ xs σ rs ss z with
  | var i =>
    cases xs <;> cases rs <;> simp only [run, reduceCtorEq] at p
    cases le
    exact hσ i z p
  | atom h =>
    cases xs with
    | cons => simp [run] at p
    | nil =>
      rw [run,dispatch_iff] at p
      rw [rename,run,dispatch_iff]
      exact p.more le
  | join e t ie it =>
    cases xs with
    | cons => simp [run] at p
    | nil =>
      rw [run] at p
      rw [rename,run]
      apply ie σ hσ _ p
      exact .cons (fun ys v hv => it σ hσ .nil hv) le
  | scope e ie =>
    cases xs with
    | nil => simp [run] at p
    | cons y ys =>
      cases rs with
      | cons => simp [run] at p
      | nil =>
        cases le
        rw [run] at p
        rw [rename,run]
        apply ie (liftRen σ) _ .nil p
        intro i x h₁
        cases i with
        | zero => exact h₁
        | succ i => exact hσ i x h₁


theorem weaken {ρ : Values.{u}} {t : Expr} (p : denote m ρ t = some z) (y : ZFSet.{u}) :
    denote m (y :: ρ) (up 1 t) = some z :=
  run_rename t (ρ := ρ) (δ := y :: ρ) (· + 1) (fun _ _ e => e) .nil p


theorem run_subst (e : Expr) {ρ δ xs : Values.{u}} (σ : Nat → Expr)
    (hσ : ∀ i x, ρ[i]? = some x → denote m δ (σ i) = some x)
    (le : List.Forall₂ Preserves rs ss) (p : run m e ρ xs rs = some z) :
    run m (subst σ e) δ xs ss = some z := by
  induction e generalizing ρ δ xs σ rs ss z with
  | var i =>
    cases xs <;> cases rs <;> simp only [run, reduceCtorEq] at p
    cases le
    exact hσ i z p
  | atom h =>
    cases xs with
    | cons => simp [run] at p
    | nil =>
      rw [run,dispatch_iff] at p
      rw [subst,run,dispatch_iff]
      exact p.more le
  | join e t ie it =>
    cases xs with
    | cons => simp [run] at p
    | nil =>
      rw [run] at p
      rw [subst,run]
      apply ie σ hσ _ p
      exact .cons (fun ys v hv => it σ hσ .nil hv) le
  | scope e ie =>
    cases xs with
    | nil => simp [run] at p
    | cons y ys =>
      cases rs with
      | cons => simp [run] at p
      | nil =>
        cases le
        rw [run] at p
        rw [subst,run]
        apply ie (liftSub σ) _ .nil p
        intro i x h₁
        cases i with
        | zero => exact h₁
        | succ i => exact weaken (hσ i x h₁) y

theorem simultaneous : Expected.simultaneous.{u} := by
  intro m ρ δ σ hσ e z p
  exact run_subst e σ hσ .nil p

theorem actuals_cons {δ ρ : Values.{u}} {t : Expr} {ts : List Expr} :
    actuals m δ (t :: ts) = some ρ ↔
      ∃ x xs, denote m δ t = some x ∧ actuals m δ ts = some xs ∧ ρ = x :: xs := by
  unfold actuals
  rw [List.mapM_cons]
  cases denote m δ t <;> cases List.mapM (denote m δ) ts <;> simp [eq_comm]

theorem list_data {δ ρ : Values.{u}} {ts : List Expr} (p : actuals m δ ts = some ρ) :
    (∀ i x, ρ[i]? = some x → denote m δ (env 0 ts i) = some x) ∧
    ∀ y, actuals m (y :: δ) (ts.map (up 1)) = some ρ := by
  induction ts generalizing ρ with
  | nil =>
    have e : [] = ρ := Option.some.inj p
    subst ρ
    exact ⟨by simp,fun _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨x,xs,hx,hxs,rfl⟩ := actuals_cons.mp p
    obtain ⟨lookup,shift⟩ := ih hxs
    constructor
    · intro i v hv
      cases i with
      | zero => exact hx.trans hv
      | succ i => exact lookup i v hv
    · intro y
      exact actuals_cons.mpr ⟨x,xs,weaken hx y,shift y,rfl⟩

theorem lists : Expected.lists.{u} := by
  intro m δ ts ρ p
  obtain ⟨lookup,shift⟩ := list_data p
  refine ⟨by rw [substitution,p]; rfl,?_,simultaneous m ρ δ _ lookup⟩
  intro x
  have e : actuals m (x :: δ) (extendSub ts) = some (x :: ρ) :=
    actuals_cons.mpr ⟨x,ρ,rfl,shift x,rfl⟩
  exact ⟨e,by rw [substitution,e]; rfl⟩

theorem numeral_eq (n : ℕ) : (numeral.{u} n).val = (n : Ordinal.{u}).toZFSet := by
  induction n with
  | zero => rw [Nat.cast_zero,Ordinal.toZFSet_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ,Ordinal.toZFSet_add_one,← ih]
    rfl

theorem codes : Expected.codes.{u} := by
  intro m U
  obtain ⟨_,he,hn,ops⟩ := SmallFamily.closure m.κ m.large
  obtain ⟨ho,plus,ident⟩ := C04_06.finiteData m.κ m.large
  refine ⟨he,ho,?_,?_⟩
  · apply (ops _ hn).2.2.2.1
    intro x hx
    obtain ⟨n,en⟩ := numeral_bijective.surjective (⟨x,hx⟩ : N)
    exact Ordinal.mem_toZFSet_iff.mpr ⟨n,Ordinal.natCast_lt_omega0 n,
      (numeral_eq n).symm.trans (congrArg Subtype.val en)⟩
  · intro A ha
    refine ⟨?_,ident A ha,?_⟩
    · intro Y hy
      apply (ops _ (plus A ha Y hy)).2.2.2.1
      intro z hz
      obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
      cases x with
      | inl a => exact ZFSet.mem_union.mpr (.inl (ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.mem_singleton.mpr rfl,a.property⟩))
      | inr y => exact ZFSet.mem_union.mpr (.inr (ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.mem_singleton.mpr rfl,y.property⟩))
    · intro B hb
      obtain ⟨_,_,_,hs,_,_,hp⟩ := SmallFamily.families m.κ m.large A ha B hb
      exact ⟨hp,hs,(C04_06.trees m.κ m.large A ha B hb).2.2.2⟩

end
end PC2D1.FND04.TInterpret

namespace PC2D1.FND04.TInterpret.Internal
open TCodes TCodes.Alphabet JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection (D)
universe v
variable {M : Type v}
open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private merge from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TCodes

variable [Nonempty M] {E : M → M → Prop} {c : Alphabet M} {R : Eval M}
variable (Z : modelsZF E) (hc : Realizes E c)
variable {s ρ δ : M}

private theorem monoLink {S T : M} (p : ∀ i, E i S → E i T)
    (h : Link c R E S s ρ δ) : Link c R E T s ρ δ := by
  rcases h with h|⟨k,d,x,a,b,q⟩|⟨t,r,d,x,a,b,u,q⟩|⟨k,a,q⟩|⟨k,e,l,r,x,a,b,u,q⟩
  · exact .inl h
  · exact .inr (.inl ⟨k,d,x,a,b,p _ q⟩)
  · exact .inr (.inr (.inl ⟨t,r,d,x,a,b,u,p _ q⟩))
  · exact .inr (.inr (.inr (.inl ⟨k,a,p _ q⟩)))
  · exact .inr (.inr (.inr (.inr ⟨k,e,l,r,x,a,b,u,p _ q⟩)))

include Z hc
private theorem addLink {S : M} (ok : ∀ t r d, Entry c E S t r d → Link c R E S t r d)
    (h : Link c R E S s ρ δ) : Matches c R E s ρ δ := by
  let j := c.p s (c.p ρ δ)
  obtain ⟨A,a⟩ := two Z j j
  obtain ⟨B,b⟩ := merge Z S A
  refine ⟨B,(b j).mpr (.inr ((a j).mpr (.inl rfl))),?_⟩
  intro t r d hd
  apply monoLink (S := S) (fun i hi => (b i).mpr (.inl hi))
  rcases (b _).mp hd with u|u
  · exact ok t r d u
  have eq := ((a _).mp u).elim id id
  have inj := ((TCodes.coding E Z).2 c hc).1
  obtain ⟨rfl,eq'⟩ := inj t _ s (c.p ρ δ) eq
  obtain ⟨rfl,rfl⟩ := inj r d ρ δ eq'
  exact h

private theorem shiftBase (h : ρ = δ ∨ ρ = c.nil) :
    Matches c R E (c.shift c.nil) ρ δ :=
  addLink Z hc (S := c.nil) (fun _ _ _ u => (hc.1 _ u).elim) (.inl ⟨rfl,h⟩)

private theorem liftMatch (x : M) (h : Matches c R E s ρ δ) :
    Matches c R E (c.lift s) (c.p ρ x) (c.p δ x) := by
  obtain ⟨S,a,b⟩ := h
  exact addLink Z hc b (.inr (.inr (.inl ⟨s,ρ,δ,x,rfl,rfl,rfl,a⟩)))

private theorem shiftOne (d x : M) : Matches c R E (c.shift (c.n 1)) d (c.p d x) := by
  obtain ⟨S,a,b⟩ := shiftBase (R := R) (ρ := d) Z hc (.inl rfl)
  exact addLink Z hc b (.inr (.inl ⟨c.nil,d,x,rfl,rfl,a⟩))

private theorem unpackMatch (h : Matches c R E s ρ δ) :
    (s = c.shift c.nil ∧ (ρ = δ ∨ ρ = c.nil)) ∨
    (∃ k d x, s = c.shift (c.p c.nil k) ∧ δ = c.p d x ∧ Matches c R E (c.shift k) ρ d) ∨
    (∃ t r d x, s = c.lift t ∧ ρ = c.p r x ∧ δ = c.p d x ∧ Matches c R E t r d) ∨
    (∃ k, s = c.repl k c.nil ∧ Matches c R E (c.shift k) ρ δ) ∨
    (∃ k e l r x, s = c.repl k (c.p e l) ∧ ρ = c.p r x ∧ At c R e δ x ∧
      Matches c R E (c.repl k l) r δ) := by
  obtain ⟨S,a,b⟩ := h
  rcases b _ _ _ a with h|⟨k,d,x,u,v,q⟩|⟨t,r,d,x,u,v,w,q⟩|⟨k,u,q⟩|⟨k,e,l,r,x,u,v,w,q⟩
  · exact .inl h
  · exact .inr (.inl ⟨k,d,x,u,v,S,q,b⟩)
  · exact .inr (.inr (.inl ⟨t,r,d,x,u,v,w,S,q,b⟩))
  · exact .inr (.inr (.inr (.inl ⟨k,u,S,q,b⟩)))
  · exact .inr (.inr (.inr (.inr ⟨k,e,l,r,x,u,v,w,S,q,b⟩)))

private theorem pairEq (i j a b : M) : c.p i j = c.p a b ↔ i = a ∧ j = b :=
  pairEquality E Z _ _ _ _ _ _ (hc.2 i j) (hc.2 a b)

private theorem tagEq (i j : Nat) (xs ys : List M) :
    c.tag i xs = c.tag j ys ↔ i = j ∧ c.seq xs = c.seq ys := by
  have ni : Function.Injective c.n := by
    intro a b
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => exact fun _ => rfl
      | succ b => exact fun e => (((TCodes.coding E Z).2 c hc).2.1 _ _ e.symm).elim
    | succ a ih =>
      cases b with
      | zero => exact fun e => (((TCodes.coding E Z).2 c hc).2.1 _ _ e).elim
      | succ b => exact fun e => congrArg Nat.succ (ih (((pairEq Z hc c.nil (c.n a) c.nil (c.n b)).mp e).2))
  exact (pairEq Z hc _ _ _ _).trans (and_congr_left' ni.eq_iff)

private theorem irrelevant (n : Nat) (l : List M) (h : n ≠ 1) (k : n ≠ 2) :
    Invariant c R E (c.tag n l) := by
  simp [Invariant,applyS,sub,tagEq Z hc,h,k]

private theorem onVar (s i x : M) (p : ∀ ρ δ, Matches c R E s ρ δ →
    ∀ z, At c R (c.v i) ρ z → At c R x δ z) :
    Invariant c R E (c.applyS s i x) := by
  simpa [Invariant,applyS,sub,tagEq Z hc,seq,pairEq Z hc] using p

private theorem onSub (s x y : M) (p : ∀ ρ δ, Matches c R E s ρ δ → More R x ρ y δ) :
    Invariant c R E (c.sub s x y) := by
  simpa [Invariant,applyS,sub,tagEq Z hc,seq,pairEq Z hc] using p

set_option maxHeartbeats 2000000 in
private theorem step (m : Machine c R) (j : M) (ps : List M) (a : c.Clause j ps)
    (ih : ∀ y ∈ ps, Invariant c R E y) : Invariant c R E j := by
  have dis := ((TCodes.coding E Z).2 c hc).2.1
  have rev (i j : M) : c.nil ≠ c.p i j := (dis i j).symm
  cases a with
  | shiftZero i =>
    apply onVar Z hc
    intro r d h z v
    have q := unpackMatch Z hc h
    simp [shift,lift,repl,tagEq Z hc,seq,pairEq Z hc,dis,rev] at q
    rcases q with rfl|rfl
    · exact v
    · exact (m.empty i z v).elim
  | shiftNext i k j =>
    apply onVar Z hc
    intro r d h z v
    have q := unpackMatch Z hc h
    simp [shift,lift,repl,tagEq Z hc,seq,pairEq Z hc,dis,rev] at q
    obtain ⟨d',⟨x,rfl⟩,u⟩ := q
    exact (m.older _ _ _ _).mpr ((ih _ (.head _)).1 _ _ _ rfl _ _ u _ v)
  | liftZero s =>
    apply onVar Z hc
    intro r d h z v
    have q := unpackMatch Z hc h
    simp [shift,lift,repl,tagEq Z hc,seq,pairEq Z hc,dis,rev] at q
    obtain ⟨r',d',x,rfl,rfl,_⟩ := q
    exact (m.newest _ _ _).mpr ((m.newest _ _ _).mp v)
  | liftNext s i x y =>
    apply onVar Z hc
    intro r d h z v
    have q := unpackMatch Z hc h
    simp [shift,lift,repl,tagEq Z hc,seq,pairEq Z hc,dis,rev] at q
    obtain ⟨r',d',w,rfl,rfl,u⟩ := q
    have vx := (ih _ (.head _)).1 _ _ _ rfl _ _ u _ ((m.older _ _ _ _).mp v)
    exact (ih _ (.tail _ (.head _))).2 _ _ _ rfl _ _ (shiftOne Z hc d' w) _ _ _ vx
  | tail k i x =>
    apply onVar Z hc
    intro r d h z v
    have q := unpackMatch Z hc h
    simp [shift,lift,repl,tagEq Z hc,seq,pairEq Z hc,dis,rev] at q
    exact (ih _ (.head _)).1 _ _ _ rfl _ _ q _ v
  | first k x l =>
    apply onVar Z hc
    intro r d h z v
    have q := unpackMatch Z hc h
    simp [shift,lift,repl,tagEq Z hc,seq,pairEq Z hc,dis,rev] at q
    obtain ⟨r',w,rfl,vx,_⟩ := q
    exact (m.newest _ _ _).mp v ▸ vx
  | next k x l i y =>
    apply onVar Z hc
    intro r d h z v
    have q := unpackMatch Z hc h
    simp [shift,lift,repl,tagEq Z hc,seq,pairEq Z hc,dis,rev] at q
    obtain ⟨r',w,rfl,_,u⟩ := q
    exact (ih _ (.head _)).1 _ _ _ rfl _ _ u _ ((m.older _ _ _ _).mp v)
  | var s i x =>
    apply onSub Z hc
    intro r d h b a z v
    obtain ⟨rfl,rfl⟩ := m.variableOnly _ _ _ _ _ v
    exact (ih _ (.head _)).1 _ _ _ rfl _ _ h _ v
  | atom s i => exact onSub Z hc _ _ _ fun r d _ => m.atom i r d
  | join s x y f g =>
    apply onSub Z hc
    intro r d h b a z v
    obtain ⟨rfl,t⟩ := (m.join _ _ _ _ _ _).mp v
    have u := (ih _ (.head _)).2 _ _ _ rfl _ _ h _ _ _ t
    have w := (ih _ (.tail _ (.head _))).2 _ _ _ rfl _ _ h
    exact (m.join _ _ _ _ _ _).mpr ⟨rfl,m.argument _ _ _ _ w _ _ _ _ u⟩
  | scope s x y =>
    apply onSub Z hc
    intro r d h b a z v
    obtain ⟨rfl,w,t,rfl,u⟩ := (m.scope _ _ _ _ _).mp v
    exact (m.scope _ _ _ _ _).mpr ⟨rfl,w,t,rfl,
      (ih _ (.head _)).2 _ _ _ rfl _ _ (liftMatch Z hc w h) _ _ _ u⟩
  | _ => exact irrelevant Z hc _ _ (by decide) (by decide)

omit Z hc
variable {α β : Type}
private def TermD (E : M → M → Prop) (f : (α → M) → M) :=
  ∀ {β : Type} (g : α → β) (i : β), D E (fun s => f (s ∘ g) = s i)

private theorem eqD (E : M → M → Prop) (i j : α) :
    D E (fun s => s i = s j) :=
  ⟨Bool,inferInstance,Core.eq true false,fun b => .inl (if b then i else j),fun _ => Iff.rfl⟩

private theorem varD (i : α) : TermD E (fun s => s i) :=
  fun g j => eqD E (g i) j

private theorem constD (x : M) : TermD E (fun _ : α → M => x) :=
  fun _ j => (eqD E true false).sub (fun b => if b then .inr x else .inl j)

private theorem bindD {f : (α → M) → M} (h : TermD E f) (g : α → β)
    (P : (β → M) → M → Prop)
    (p : D E (fun s : Option β → M => P (s ∘ some) (s none))) :
    D E (fun s => P s (f (s ∘ g))) := by
  refine (D.ex (R := fun s x => f (s ∘ g) = x ∧ P s x)
    ((h (some ∘ g) none).and p)).cong ?_
  intro s
  simp

include Z hc in
private theorem pD {f g : (α → M) → M} (a : TermD E f) (b : TermD E g) :
    TermD E (fun s => c.p (f s) (g s)) := by
  intro β k i
  refine bindD a k (fun s x => c.p x (g (s ∘ k)) = s i) ?_
  refine bindD b (some ∘ k) (fun s y => c.p (s none) y = s (some i)) ?_
  refine (SetOperations.pairD E (some none) none (some (some i))).cong ?_
  intro s
  exact ⟨fun h => (pairExists E Z _ _).unique (hc.2 _ _) h,fun h => by dsimp only [Function.comp_apply] at h; rw [← h]; exact hc.2 _ _⟩

private theorem relD {f g : (α → M) → M} {P : M → M → Prop}
    (p : ∀ {β : Type} (i j : β), D E (fun s => P (s i) (s j)))
    (a : TermD E f) (b : TermD E g) : D E (fun s => P (f s) (g s)) := by
  refine bindD a id (fun s x => P x (g s)) ?_
  exact bindD b some (fun s y => P (s none) y) (p (some none) none)

private theorem evalD (p : Readable E R) {f g h i j : (α → M) → M}
    (a : TermD E f) (b : TermD E g) (d : TermD E h) (e : TermD E i) (l : TermD E j) :
    D E (fun s => R (f s) (g s) (h s) (i s) (j s)) := by
  refine bindD a id (fun s x => R x (g s) (h s) (i s) (j s)) ?_
  refine bindD b some (fun s y => R (s none) y (h (s ∘ some)) (i (s ∘ some)) (j (s ∘ some))) ?_
  refine bindD d (some ∘ some) (fun s z => R (s (some none)) (s none) z
    (i (s ∘ some ∘ some)) (j (s ∘ some ∘ some))) ?_
  refine bindD e (some ∘ some ∘ some) (fun s w => R (s (some (some none))) (s (some none))
    (s none) w (j (s ∘ some ∘ some ∘ some))) ?_
  exact bindD l (some ∘ some ∘ some ∘ some) (fun s t => R (s (some (some (some none))))
    (s (some (some none))) (s (some none)) (s none) t)
    (p (some (some (some (some none)))) (some (some (some none))) (some (some none)) (some none) none)

private theorem orD {P Q : (α → M) → Prop} (p : D E P) (q : D E Q) :
    D E (fun s => P s ∨ Q s) :=
  (p.neg.and q.neg).neg.cong fun _ => by simp [imp_iff_not_or]

include Z hc

local macro "formulaD" z:ident h:ident r:ident : tactic =>
  `(tactic| repeat' first
    | apply D.and
    | apply orD
    | apply D.imp
    | apply D.all
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply evalD $r
    | apply varD
    | apply constD
    | apply pD $z $h)

set_option maxHeartbeats 2000000 in
private theorem matchesD (r : Readable E R) (i j k : α) :
    D E (fun s => Matches c R E (s i) (s j) (s k)) := by
  unfold Matches Link Entry At
  simp only [shift,lift,repl,tag,seq,List.foldr_cons,List.foldr_nil]
  formulaD Z hc r

set_option maxHeartbeats 1000000 in
private theorem invariantD (r : Readable E R) :
    D E (fun s : Unit → M => Invariant c R E (s ())) := by
  unfold Invariant At More
  simp only [v,applyS,sub,tag,seq,List.foldr_cons,List.foldr_nil]
  formulaD Z hc r
  all_goals apply matchesD Z hc r

omit Z hc [Nonempty M] in
theorem transport : structural.{v} := by
  intro M _ E Z c hc R m r
  have d := invariantD Z hc r
  have main := (TCodes.verification E Z c hc).2.2.2 _ d (step Z hc m)
  refine ⟨fun i j k => matchesD Z hc r i j k,main,?_,?_,fun _ _ _ x => liftMatch Z hc x,?_⟩
  · intro δ
    obtain ⟨S,a,b⟩ := shiftBase (R := R) (δ := δ) Z hc (.inr rfl)
    exact addLink Z hc b (.inr (.inr (.inr (.inl ⟨c.nil,rfl,a⟩))))
  · rintro l ρ δ e x ⟨S,a,b⟩ h
    exact addLink Z hc b (.inr (.inr (.inr (.inr ⟨c.nil,e,l,ρ,x,rfl,rfl,h,a⟩))))
  · intro l ρ δ e f z a h v
    exact (main _ h).2 _ _ _ rfl _ _ a _ _ _ v


omit Z hc
variable {F : M → M → Prop}

private theorem supportD (d : Reflection.Def₂ E F) (i : α) :
    D E (fun s => Supports E F (s i)) := by
  unfold Supports
  repeat' first | apply D.and | apply D.neg | apply D.imp | apply D.all | apply D.ex
                | apply D.mem | apply d

include Z
private theorem gather (d : Reflection.Def₂ E F) (A : M)
    (h : ∀ y, E y A → Generated E F y) :
    ∃ S, Supports E F S ∧ ∀ y, E y A → E y S := by
  have defn : D E (fun s : Bool → M => E (s true) (s false) ∧ Supports E F (s false)) :=
    (D.mem E true false).and (supportD d false)
  obtain ⟨n,p,v,hp⟩ := D.binary (R := fun y S => E y S ∧ Supports E F S) defn
  obtain ⟨B,hB⟩ := collectionScheme E Z p v A (by
    intro y hy
    obtain ⟨S,a,b⟩ := h y hy
    exact ⟨S,(hp y S).mpr ⟨a,b⟩⟩)
  obtain ⟨_,q,w,hq⟩ := Reflection.one (P := Supports E F) (supportD d ())
  obtain ⟨C,hC,_⟩ := exactSubset E Z q w B
  have mem (T) : E T C ↔ E T B ∧ Supports E F T := by rw [hC,hq]
  obtain ⟨S,hS⟩ := unionSet Z C
  refine ⟨S,?_,?_⟩
  · rintro U ⟨x,hx,k⟩
    obtain ⟨T,ht,xt⟩ := (hS x).mp hx
    have sub (z) (hz : E z T) := (hS z).mpr ⟨T,ht,hz⟩
    obtain ⟨y,hy,u,L,a,b⟩ := ((mem T).mp ht).2 U ⟨x,xt,k⟩
    exact ⟨y,sub y hy,u,L,a,fun z hz => ⟨sub z (b z hz).1,(b z hz).2⟩⟩
  · intro y hy
    obtain ⟨T,t,a⟩ := hB y hy
    obtain ⟨l,r⟩ := (hp y T).mp a
    exact (hS y).mpr ⟨T,(mem T).mpr ⟨t,r⟩,l⟩

omit Z in
theorem generate : recursion.{v} := by
  intro M _ E Z F d
  refine ⟨?_,?_,?_⟩
  · unfold Generated
    apply D.ex
    exact (D.mem E (some ()) none).and (supportD d none)
  · intro x
    obtain ⟨T,t⟩ := two Z x x
    have tx := (t x).mpr (.inl rfl)
    constructor
    · rintro ⟨S,h,s⟩
      obtain ⟨y,_,u,A,a,b⟩ := s T ⟨x,h,tx⟩
      have e := ((t y).mp u).elim id id
      subst y
      exact ⟨A,a,fun z hz => ⟨S,(b z hz).1,s⟩⟩
    · rintro ⟨A,a,b⟩
      obtain ⟨S,s,k⟩ := gather Z d A b
      obtain ⟨V,hv⟩ := merge Z S T
      have sub (z) (hz : E z S) := (hv z).mpr (.inl hz)
      have xv := (hv x).mpr (.inr tx)
      refine ⟨V,xv,?_⟩
      rintro U ⟨y,hy,u⟩
      by_cases hit : ∃ z, E z S ∧ E z U
      · obtain ⟨w,hw,r,L,l,m⟩ := s U hit
        exact ⟨w,sub w hw,r,L,l,fun z hz => ⟨sub z (m z hz).1,(m z hz).2⟩⟩
      have eq : y = x := by
        rcases (hv y).mp hy with v|v
        · exact (hit ⟨y,v,u⟩).elim
        · exact ((t y).mp v).elim id id
      subst y
      exact ⟨x,xv,u,A,a,fun z hz => ⟨sub z (k z hz),fun r => hit ⟨z,k z hz,r⟩⟩⟩
  · rintro P p step x ⟨S,h,s⟩
    obtain ⟨_,q,w,hq⟩ := Reflection.one (P := fun z => ¬ P z) p.neg
    obtain ⟨B,hB,_⟩ := exactSubset E Z q w S
    have mark (z) : E z B ↔ E z S ∧ ¬ P z := by rw [hB,hq]
    by_contra bad
    obtain ⟨y,_,u,A,a,b⟩ := s B ⟨x,h,(mark x).mpr ⟨h,bad⟩⟩
    exact ((mark y).mp u).2 (step y A a fun z hz => Classical.byContradiction
      fun r => (b z hz).2 ((mark z).mpr ⟨(b z hz).1,r⟩))


omit Z in
theorem graphs : graphLaw.{v} := by
  intro M _ E Z c hc F d
  have read : Readable E (evaluate c E F) := by
    intro α e r b a z
    have t : TermD E (fun s => fact c (s e) (s r) (s b) (s a) (s z)) :=
      by unfold fact; repeat' first | apply varD | apply pD Z hc
    exact bindD (f := fun s : α → M => fact c (s e) (s r) (s b) (s a) (s z)) (@t) id (fun _ x => Generated E F x)
      ((generate E Z F d).1.sub fun _ => .inl none)
  refine ⟨read,?_⟩
  intro e G h
  have p : D E (fun s : Bool → M => At c (evaluate c E F) e (s true) (s false)) :=
    evalD read (constD e) (varD true) (constD c.nil) (constD c.nil) (varD false)
  obtain ⟨f,a,b⟩ := SetOperations.build Z G (fun x y => At c (evaluate c E F) e x y) p h
  refine ⟨f,⟨a,b⟩,?_⟩
  rintro g ⟨u,w⟩
  exact SetOperations.graph_eq Z u a fun i x y hx hy =>
    (h i (SetOperations.dom u hx)).unique (w i x hx) (b i y hy)

variable {H : HeadRule M}
include hc
set_option maxHeartbeats 3000000 in
private theorem ruleD (d : HeadD E H) : Reflection.Def₂ E (Rule c E H) := by
  intro α i j
  unfold Rule Local fact
  simp only [v,atom,join,scope,tag,seq,List.foldr_cons,List.foldr_nil]
  repeat' first
    | apply D.and
    | apply orD
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply d
    | apply varD
    | apply constD
    | apply pD Z hc

private theorem unfoldEval (d : HeadD E H) (e r b a z : M) :
    interpret c E H e r b a z ↔
      ∃ S, Local c E H e r b a z S ∧ ∀ y, E y S → Generated E (Rule c E H) y := by
  refine ((generate E Z _ (ruleD Z hc d)).2.1 (fact c e r b a z)).trans ?_
  constructor
  · rintro ⟨S,⟨x,t,l,k,w,h,m⟩,p⟩
    simp only [fact,pairEq Z hc] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨S,m,p⟩
  · rintro ⟨S,m,p⟩
    exact ⟨S,⟨e,r,b,a,z,rfl,m⟩,p⟩

private theorem atomLaw (d : HeadD E H) (i r b a z : M) :
    interpret c E H (c.atom i) r b a z ↔ b = c.nil ∧ Fires c E H i a z := by
  rw [unfoldEval Z hc d]
  simp [Local,v,atom,join,scope,tagEq Z hc,seq,pairEq Z hc,Fires,and_assoc,← exists_and_left]

private theorem joinLaw (d : HeadD E H) (x y r b a z : M) :
    interpret c E H (c.join x y) r b a z ↔ b = c.nil ∧
      interpret c E H x r c.nil (c.p (c.p y r) a) z := by
  rw [unfoldEval Z hc d]
  constructor
  · rintro ⟨S,m,p⟩
    simp [Local,v,atom,join,scope,tagEq Z hc,seq,pairEq Z hc] at m
    exact ⟨m.1,p _ m.2⟩
  · rintro ⟨rfl,h⟩
    let j := fact c x r c.nil (c.p (c.p y r) a) z
    obtain ⟨S,s⟩ := two Z j j
    refine ⟨S,.inr (.inr (.inr (.inl ⟨x,y,rfl,rfl,(s j).mpr (.inl rfl)⟩))),?_⟩
    intro w hw
    have eq := ((s w).mp hw).elim id id
    subst w
    exact h

private theorem scopeLaw (d : HeadD E H) (x r b a z : M) :
    interpret c E H (c.scope x) r b a z ↔ a = c.nil ∧
      ∃ w t, b = c.p w t ∧ interpret c E H x (c.p r w) t c.nil z := by
  rw [unfoldEval Z hc d]
  constructor
  · rintro ⟨S,m,p⟩
    simp [Local,v,atom,join,scope,tagEq Z hc,seq,pairEq Z hc] at m
    obtain ⟨rfl,w,t,rfl,h⟩ := m
    exact ⟨rfl,w,t,rfl,p _ h⟩
  · rintro ⟨rfl,w,t,rfl,h⟩
    let j := fact c x (c.p r w) t c.nil z
    obtain ⟨S,s⟩ := two Z j j
    refine ⟨S,.inr (.inr (.inr (.inr ⟨x,w,t,rfl,rfl,rfl,(s j).mpr (.inl rfl)⟩))),?_⟩
    intro u hu
    have eq := ((s u).mp hu).elim id id
    subst u
    exact h

private theorem prepend {a a' x r y t : M} (h : Change c R E a a') (m : More R x r y t) :
    Change c R E (c.p (c.p x r) a) (c.p (c.p y t) a') := by
  obtain ⟨S,u,v⟩ := h
  let j := c.p (c.p (c.p x r) a) (c.p (c.p y t) a')
  obtain ⟨T,b⟩ := two Z j j
  obtain ⟨V,k⟩ := merge Z S T
  refine ⟨V,(k j).mpr (.inr ((b j).mpr (.inl rfl))),?_⟩
  intro l n p
  rcases (k _).mp p with e|e
  · rcases v l n e with h|⟨i,w,f,g,s,d,h,q,o,z⟩
    · exact .inl h
    · exact .inr ⟨i,w,f,g,s,d,h,q,o,(k _).mpr (.inl z)⟩
  · have eq := ((b _).mp e).elim id id
    unfold j at eq
    obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp eq
    exact .inr ⟨x,r,y,t,a,a',rfl,rfl,m,(k _).mpr (.inl u)⟩

private theorem nilChange {a : M} (h : Change c R E c.nil a) : c.nil = a := by
  obtain ⟨_,u,v⟩ := h
  rcases v _ _ u with q|⟨_,_,_,_,_,_,q,_⟩
  · exact q
  · exact (((TCodes.coding E Z).2 c hc).2.1 _ _ q.symm).elim

set_option maxHeartbeats 2000000 in
private theorem changeD (r : Readable E R) (i j : α) :
    D E (fun s => Change c R E (s i) (s j)) := by
  unfold Change More
  formulaD Z hc r

private def StableAt (c : Alphabet M) (E : M → M → Prop) (H : HeadRule M) (j : M) :=
  Generated E (Rule c E H) j ∧ ∀ e r b a z, j = fact c e r b a z → ∀ a',
    Change c (interpret c E H) E a a' → interpret c E H e r b a' z

private theorem stableD (d : HeadD E H) :
    D E (fun s : Unit → M => StableAt c E H (s ())) := by
  have r : Readable E (interpret c E H) := (graphs E Z c hc _ (ruleD Z hc d)).1
  unfold StableAt
  apply D.and
  · exact (generate E Z _ (ruleD Z hc d)).1
  unfold fact
  repeat' first
    | apply changeD Z hc r
    | apply evalD r
    | apply D.imp
    | apply D.all
    | apply relD (P := Eq) (eqD _)
    | apply varD
    | apply constD
    | apply pD Z hc

private theorem stable (d : HeadD E H)
    (m : ∀ i a a' z, Change c (interpret c E H) E a a' →
      Fires c E H i a z → Fires c E H i a' z) :
    ∀ j, Generated E (Rule c E H) j → StableAt c E H j := by
  have fixpoint := generate E Z _ (ruleD Z hc d)
  refine fixpoint.2.2 _ (stableD Z hc d) ?_
  intro j S f ih
  have p (y) (hy : E y S) := (ih y hy).1
  have g := (fixpoint.2.1 j).mpr ⟨S,f,p⟩
  refine ⟨g,?_⟩
  rintro e r b a z rfl a' h
  obtain ⟨e',r',b',a₀,z',eq,q⟩ := f
  simp only [fact,pairEq Z hc] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
  by_cases k : a = c.nil
  · subst a
    obtain rfl := nilChange Z hc h
    exact g
  rcases q with ⟨_,_,_,_,u⟩|⟨_,_,_,_,_,_,u,_⟩|⟨i,rfl,rfl,u⟩|⟨x,y,rfl,rfl,u⟩|⟨_,_,_,_,u,_⟩
  · exact (k u).elim
  · exact (k u).elim
  · exact (atomLaw Z hc d _ _ _ _ _).mpr ⟨rfl,m _ _ _ _ h ⟨S,u,p⟩⟩
  · have l : More (interpret c E H) y r y r := fun _ _ _ v => v
    exact (joinLaw Z hc d _ _ _ _ _ _).mpr ⟨rfl,
      (ih _ u).2 _ _ _ _ _ rfl _ (prepend Z hc h l)⟩
  · exact (k u).elim

omit Z hc in
theorem buildEngine : engine.{v} := by
  intro M _ E Z c hc H d
  have dis := ((TCodes.coding E Z).2 c hc).2.1
  have rev (i j : M) : c.nil ≠ c.p i j := (dis i j).symm
  refine ⟨(graphs E Z c hc _ (ruleD Z hc d)).1,atomLaw Z hc d,fun m =>
    ⟨?_,?_,?_,?_,?_,joinLaw Z hc d,?_,scopeLaw Z hc d⟩⟩
  · intro i r b a z h
    obtain ⟨S,l,_⟩ := (unfoldEval Z hc d _ _ _ _ _).mp h
    rcases l with ⟨_,_,_,u,v⟩|⟨_,_,_,_,_,u,v,_⟩|⟨_,u,_⟩|⟨_,_,u,_⟩|⟨_,_,_,u,_⟩
    · exact ⟨u,v⟩
    · exact ⟨u,v⟩
    all_goals simp [v,atom,join,scope,tagEq Z hc] at u
  · intro i z h
    obtain ⟨S,l,_⟩ := (unfoldEval Z hc d _ _ _ _ _).mp h
    simp [Local,v,atom,join,scope,tagEq Z hc,rev] at l
  · intro r x z
    unfold At
    rw [unfoldEval Z hc d]
    constructor
    · rintro ⟨S,l,_⟩
      simpa [Local,v,atom,join,scope,tagEq Z hc,seq,pairEq Z hc,rev] using l
    · rintro rfl
      exact ⟨c.nil,.inl ⟨r,rfl,rfl,rfl,rfl⟩,fun y hy => (hc.1 y hy).elim⟩
  · intro r x i z
    unfold At
    rw [unfoldEval Z hc d]
    constructor
    · rintro ⟨S,l,p⟩
      simp [Local,v,atom,join,scope,tagEq Z hc,seq,pairEq Z hc,dis] at l
      exact p _ l
    · intro h
      let j := fact c (c.v i) r c.nil c.nil z
      obtain ⟨S,s⟩ := two Z j j
      refine ⟨S,.inr (.inl ⟨i,r,x,rfl,rfl,rfl,rfl,(s j).mpr (.inl rfl)⟩),?_⟩
      intro u hu
      have eq := ((s u).mp hu).elim id id
      subst u
      exact h
  · intro i r t b a z h
    exact (atomLaw Z hc d _ _ _ _ _).mpr ((atomLaw Z hc d _ _ _ _ _).mp h)
  · intro x r y t h f g a z p
    obtain ⟨S,s⟩ := two Z (c.p a a) (c.p a a)
    have idc : Change c (interpret c E H) E a a := by
      refine ⟨S,(s _).mpr (.inl rfl),?_⟩
      intro i j u
      have eq := ((s _).mp u).elim id id
      obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp eq
      exact .inl rfl
    exact (stable Z hc d m _ p).2 _ _ _ _ _ rfl _ (prepend Z hc idc h)

private theorem universeD (d : HeadD E H) (U : M) :
    HeadD E (withUniverse c E H U) := by
  intro α i a z S
  unfold withUniverse fact Ne
  repeat' first
    | apply D.and
    | apply orD
    | apply D.neg
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply d
    | apply varD
    | apply constD
    | apply pD Z hc

private theorem apart : c.n 26 ≠ c.n 27 := by
  intro h
  have e : c.tag 26 [] = c.tag 27 [] := congrArg (fun x => c.p x (c.seq [])) h
  exact (by decide : (26 : Nat) ≠ 27) (((tagEq Z hc _ _ _ _).mp e).1)

private theorem univFires (U a z : M) :
    Fires c E (withUniverse c E H U) (c.n 26) a z ↔ a = c.nil ∧ z = U := by
  constructor
  · rintro ⟨S,h,_⟩
    simpa [withUniverse,apart Z hc] using h
  · intro h
    exact ⟨c.nil,.inl ⟨rfl,h⟩,fun y hy => (hc.1 y hy).elim⟩

private theorem elFires (U a z : M) :
    Fires c E (withUniverse c E H U) (c.n 27) a z ↔
      ∃ e r, a = c.p (c.p e r) c.nil ∧ E z U ∧ At c (interpret c E (withUniverse c E H U)) e r z := by
  constructor
  · rintro ⟨S,h,p⟩
    simp [withUniverse,(apart Z hc).symm] at h
    obtain ⟨e,r,k,u,v⟩ := h
    exact ⟨e,r,k,u,p _ v⟩
  · rintro ⟨e,r,rfl,u,v⟩
    let j := fact c e r c.nil c.nil z
    obtain ⟨S,s⟩ := two Z j j
    refine ⟨S,.inr (.inl ⟨rfl,e,r,rfl,u,(s _).mpr (.inl rfl)⟩),?_⟩
    intro x hx
    have eq := ((s x).mp hx).elim id id
    subst x
    exact v

omit Z hc in
theorem universeLaws : decoding.{v} := by
  intro M _ E Z c hc H d U K R
  have dk : HeadD E K := universeD Z hc d U
  obtain ⟨read,atomEq,m⟩ := buildEngine E Z c hc K dk
  refine ⟨dk,read,?_,?_,?_⟩
  · intro r z
    change interpret c E K (c.atom (c.n 26)) r c.nil c.nil z ↔ _
    rw [atomEq,univFires Z hc]
    simp
  · intro r e z
    change interpret c E K (c.join (c.atom (c.n 27)) e) r c.nil c.nil z ↔ _
    rw [joinLaw Z hc dk,atomEq,elFires Z hc]
    simp [pairEq Z hc,R,K]
  · intro rest
    apply m
    intro i a b z h f
    by_cases u : i = c.n 26
    · subst i
      obtain ⟨rfl,rfl⟩ := (univFires Z hc _ _ _).mp f
      exact (univFires Z hc _ _ _).mpr ⟨(nilChange Z hc h).symm,rfl⟩
    by_cases l : i = c.n 27
    · subst i
      obtain ⟨e,r,rfl,v,p⟩ := (elFires Z hc _ _ _).mp f
      obtain ⟨S,s,k⟩ := h
      rcases k _ _ s with eq|⟨x,t,y,w,a',b',eq,q,more,hb⟩
      · exact eq ▸ f
      simp only [pairEq Z hc] at eq
      rcases eq with ⟨⟨rfl,rfl⟩,rfl⟩
      obtain rfl := nilChange Z hc (R := R) (a := b') ⟨S,hb,k⟩
      exact (elFires Z hc _ _ _).mpr ⟨y,w,q,v,more _ _ _ p⟩
    exact rest i u l a b z h f

omit Z hc
open SetFamilies
open private power extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Stage.closure Stage.graphIn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
open private subsetOf iffD from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SetOperations

private theorem onD (E : M → M → Prop) (i j : α) :
    D E (fun s => graphOn E (s i) (s j)) :=
  ⟨Bool,inferInstance,Core.functionGraph true false,fun b => .inl (if b then i else j),
    fun _ => (graphFormulas E _ true false true).2.2.1⟩

local macro "setsD" : tactic =>
  `(tactic| repeat' first
    | apply onD
    | apply Reflection.graphD
    | apply SetOperations.pairD
    | apply iffD
    | apply D.and
    | apply orD
    | apply D.neg
    | apply D.imp
    | apply D.all
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply varD
    | apply constD)

set_option maxHeartbeats 3000000 in
private theorem treeD (E : M → M → Prop) (i j k l m t : α) :
    D E (fun s => TreeGraph E (s i) (s j) (s k) (s l) (s m) (s t)) := by
  unfold TreeGraph NodeAt Edge Word Omega.finiteSeq Omega.appended setIncl
  setsD

private theorem termD (E : M → M → Prop) (a b t : α) :
    D E (fun s => IsTerm E (s a) (s b) (s t)) := by
  unfold IsTerm IsFamily
  setsD

private structure Size (E : M → M → Prop) (P : M → Prop) : Prop where
  sub : ∀ {a b}, P a → setIncl E b a → P b
  pair : ∀ {a b t}, P a → P b → twoSet E a b t → P t
  union : ∀ {a b}, P a → (∀ x, E x b ↔ ∃ y, E y a ∧ E x y) → P b
  pow : ∀ {a b}, P a → (∀ x, E x b ↔ setIncl E x a) → P b
  range : ∀ {a f b}, P a → graphOn E f a → isRange E f b →
    (∀ x y, graphValue E f x y → P y) → P b
  graph : ∀ {a f}, P a → graphOn E f a → (∀ x y, graphValue E f x y → P y) → P f

variable {P : M → Prop} (C : Size E P)
include Z C

private theorem unionBound {a b : M} (ha : P a) (hb : P b) :
    ∃ u, P u ∧ ∀ x, E x u ↔ E x a ∨ E x b := by
  obtain ⟨t,h⟩ := two Z a b
  obtain ⟨u,k⟩ := unionSet Z t
  refine ⟨u,C.union (C.pair ha hb h) k,fun x => (k x).trans ?_⟩
  constructor
  · rintro ⟨y,hy,xv⟩
    rcases (h y).mp hy with rfl|rfl
    · exact .inl xv
    · exact .inr xv
  · rintro (v|v)
    · exact ⟨a,(h a).mpr (.inl rfl),v⟩
    · exact ⟨b,(h b).mpr (.inr rfl),v⟩

private theorem cartesian {a b : M} (ha : P a) (hb : P b) :
    ∃ u, P u ∧ isProduct E a b u := by
  obtain ⟨u,hu,h⟩ := unionBound Z C ha hb
  obtain ⟨s,k⟩ := power Z u
  obtain ⟨v,l⟩ := power Z s
  obtain ⟨p,r,_⟩ := existsProduct E Z a b
  refine ⟨p,C.sub (C.pow (C.pow hu k) l) ?_,r⟩
  intro z hz
  obtain ⟨x,hx,y,hy,t,ht,w,hw,q⟩ := (r z).mp hz
  apply (l z).mpr
  intro i hi
  apply (k i).mpr
  intro j hj
  apply (h j).mpr
  rcases (q i).mp hi with rfl|rfl
  · have eq := ((ht j).mp hj).elim id id
    exact .inl (eq.symm ▸ hx)
  · rcases (hw j).mp hj with rfl|rfl
    · exact .inl hx
    · exact .inr hy

private theorem restrict {a : M} (ha : P a) (Q : M → Prop)
    (d : D E (fun s : Unit → M => Q (s ()))) (h : ∀ z, Q z → E z a) :
    ∃! b, (∀ z, E z b ↔ Q z) ∧ P b := by
  obtain ⟨b,k,u⟩ := subsetOf Z a Q d h
  exact ⟨b,⟨k,C.sub ha fun z v => h z ((k z).mp v)⟩,fun _ l => u _ l.1⟩


private theorem extensionBound {A B : M} (ha : P A) (hb : IsFamily E A B)
    (small : ∀ x Y, graphValue E B x Y → P Y) :
    ∃! Y, IsExtension E A B Y ∧ P Y := by
  obtain ⟨Y,k,u⟩ := SetOperations.extension Z hb
  obtain ⟨r,hr,_⟩ := existsRange E Z B
  obtain ⟨s,hs⟩ := unionSet Z r
  obtain ⟨t,ht,h⟩ := cartesian Z C ha (C.union (C.range ha hb hr small) hs)
  refine ⟨Y,⟨k,C.sub ht ?_⟩,fun _ p => u _ p.1⟩
  intro z hz
  obtain ⟨x,X,y,hx,v,hy,q⟩ := (k.2 z).mp hz
  exact (h z).mpr ⟨x,hx,y,(hs y).mpr ⟨X,(hr X).mpr ⟨x,v⟩,hy⟩,q⟩

private theorem productBound {A B X : M} (hx : P X) (h : IsExtension E A B X) :
    ∃! Y, ProductSet E A B Y ∧ P Y := by
  obtain ⟨s,k⟩ := power Z X
  refine restrict Z C (C.pow hx k) (IsTerm E A B) ?_ ?_
  · exact (termD E (0 : Fin 3) 1 2).sub ![.inr A,.inr B,.inl ()]
  intro f hf
  apply (k f).mpr
  intro z hz
  obtain ⟨x,ax,y,p⟩ := hf.2.1.2 z hz
  obtain ⟨Y,v,_⟩ := h.1.1.2 x ax
  exact (h.2 z).mpr ⟨x,Y,y,ax,v,hf.2.2 x Y y v ⟨z,hz,p⟩,p⟩

private theorem wordBound {o X : M} (ho : Omega.leastInductive E o)
    (so : P o) (hx : P X) : ∃ W, P W ∧ ∀ w, E w W ↔ Word E o X w := by
  obtain ⟨s,k,u⟩ := cartesian Z C so hx
  obtain ⟨t,ht⟩ := power Z s
  obtain ⟨W,h,_⟩ := (finiteSequences E Z o ho X).1
  refine ⟨W,C.sub (C.pow k ht) ?_,h⟩
  intro w hw
  obtain ⟨n,hn,g,r⟩ := (h w).mp hw
  apply (ht w).mpr
  intro z hz
  obtain ⟨i,hi,x,p⟩ := g.2 z hz
  exact (u z).mpr ⟨i,(omegaOrder E Z o ho).1 n hn i hi,x,r _ _ ⟨z,hz,p⟩,p⟩

private theorem treeBound {zero o A B X : M} (ho : Omega.leastInductive E o)
    (so : P o) (ha : P A) (hx : P X) (h : IsExtension E A B X) :
    ∃! Y, TreeSet E zero o A B Y ∧ P Y := by
  obtain ⟨W,sw,w⟩ := wordBound Z C ho so hx
  obtain ⟨s,k,u⟩ := cartesian Z C sw ha
  obtain ⟨t,ht⟩ := power Z s
  have d : D E (fun v : Unit → M => TreeGraph E zero o A B X (v ())) :=
    (treeD E (0 : Fin 6) 1 2 3 4 5).sub ![.inr zero,.inr o,.inr A,.inr B,.inr X,.inl ()]
  have bound (y) (hy : TreeGraph E zero o A B X y) : E y t := by
    apply (ht y).mpr
    intro z hz
    obtain ⟨v,a,hv,aa,p⟩ := hy.1 _ hz
    exact (u z).mpr ⟨v,(w v).mpr hv,a,aa,p⟩
  obtain ⟨Y,⟨y,sy⟩,q⟩ := restrict Z C (C.pow k ht) _ d bound
  refine ⟨Y,⟨⟨X,h,y⟩,sy⟩,?_⟩
  rintro V ⟨⟨T,g,v⟩,sv⟩
  obtain rfl := (SetOperations.extension Z h.1).unique g h
  exact q V ⟨v,sv⟩

private theorem eitherBound {zero one A B : M} (hz : P zero) (hu : P one)
    (ha : P A) (hb : P B) : ∃! Y, EitherSet E zero one A B Y ∧ P Y := by
  obtain ⟨z,tz⟩ := two Z zero zero
  obtain ⟨o,to'⟩ := two Z one one
  obtain ⟨L,l,hl⟩ := cartesian Z C (C.pair hz hz tz) ha
  obtain ⟨R',r,hr⟩ := cartesian Z C (C.pair hu hu to') hb
  obtain ⟨V,sv,v⟩ := unionBound Z C l r
  have spec : EitherSet E zero one A B V := by
    intro i
    rw [v,hl,hr]
    unfold twoSet at tz to'
    simp only [tz,to',or_self,exists_eq_left]
  exact ⟨V,⟨spec,sv⟩,fun _ q => extSet Z fun x => (q.1 x).trans (spec x).symm⟩

private theorem constructions {zero one o : M} (empty : Omega.voidSet E zero)
    (unit : ∀ x, E x one ↔ x = zero) (omega : Omega.leastInductive E o)
    (hz : P zero) (hu : P one) (ho : P o) : Constructions E zero one o P := by
  refine ⟨hz,hu,ho,?_,fun _ _ => eitherBound Z C hz hu,?_⟩
  · intro a b
    have uniq {I J} (i : EqualSet E zero a b I) (j : EqualSet E zero a b J) : J = I :=
      extSet Z fun z => (j z).trans (i z).symm
    by_cases h : a = b
    · have p : EqualSet E zero a b one := fun z => by simp [unit,h]
      exact ⟨one,⟨p,hu⟩,fun _ q => uniq p q.1⟩
    · have p : EqualSet E zero a b zero := fun z => by simp [empty z,h]
      exact ⟨zero,⟨p,hz⟩,fun _ q => uniq p q.1⟩
  · intro A B ha hb small
    have k := extensionBound Z C ha hb small
    obtain ⟨X,h,s⟩ := k.exists
    exact ⟨C.graph ha hb small,k,productBound Z C s h,treeBound Z C omega ho ha s h⟩

omit Z C in
theorem rankTypes : internalTypes.{v} := by
  intro M _ E Z ac α s i hi c hc
  obtain ⟨r,q,h⟩ := cumulativeHierarchy.{v}
  have levels := h E Z Fin.elim0
  obtain ⟨U,v,u⟩ := Stage.closure Z ac s i hi q Fin.elim0 r levels
  obtain ⟨o,so,ho⟩ := u.omega
  obtain ⟨one,p⟩ := two Z c.nil c.nil
  have oneEq (x) : E x one ↔ x = c.nil := (p x).trans or_self_iff
  have sz : E c.nil U := u.sub so fun x hx => (hc.1 x hx).elim
  have all : Size E (fun _ => True) :=
    ⟨fun _ _ => trivial,fun _ _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,
      fun _ _ _ _ => trivial,fun _ _ _ => trivial⟩
  have small : Size E (fun x => E x U) :=
    ⟨u.sub,u.pair,u.union,u.pow,u.range,fun a b f => Stage.graphIn u Z a b f⟩
  exact ⟨U,one,o,⟨r,q,levels,v⟩,u.tr,oneEq,ho,
    constructions Z all hc.1 oneEq ho trivial trivial trivial,
    constructions Z small hc.1 oneEq ho sz (u.pair sz sz p) so⟩

omit C
include hc
variable {Q Q' : M → Prop} {t : Program M} {a z w : M}

omit Z hc [Nonempty M] in
private theorem executeMono (p : ∀ j, Q j → Q' j)
    (h : Execute c E Q t a z) : Execute c E Q' t a z := by
  induction t generalizing a with
  | finish => exact h
  | skip _ ih =>
    rw [Execute] at h ⊢
    obtain ⟨x,r,l,e,k⟩ := h
    exact ⟨x,r,l,e,ih k⟩
  | read _ ih =>
    rw [Execute] at h ⊢
    obtain ⟨x,r,l,y,e,v,k⟩ := h
    exact ⟨x,r,l,y,e,p _ v,ih _ k⟩
  | family _ _ _ ih =>
    rw [Execute] at h ⊢
    obtain ⟨x,r,l,f,e,g,v,k⟩ := h
    exact ⟨x,r,l,f,e,g,fun i y u => p _ (v i y u),ih _ k⟩
  | derive _ _ ih =>
    rw [Execute] at h ⊢
    obtain ⟨y,e,k⟩ := h
    exact ⟨y,e,ih _ k⟩

private theorem collectFamily {f A : M} (x r : M) (u : Bool)
    (g : graphOn E f A) (h : ∀ i y, graphValue E f i y →
      Q (fact c x r (boundInput c u i) c.nil y)) :
    ∃ S, (∀ j, E j S → Q j) ∧ ∀ i y, graphValue E f i y →
      E (fact c x r (boundInput c u i) c.nil y) S := by
  let L (i j : M) := ∃ y, graphValue E f i y ∧ fact c x r (boundInput c u i) c.nil y = j
  have d : D E (fun s : Bool → M => L (s true) (s false)) := by
    unfold L fact boundInput
    cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (apply D.ex; apply D.and (SetOperations.valD E f (some true) none)
       apply relD (P := Eq) (eqD _)
       all_goals repeat' first | apply varD | apply constD | apply pD Z hc)
  obtain ⟨n,p,v,k⟩ := D.binary (R := L) d
  obtain ⟨S,s,_⟩ := exactImage E Z p v A (by
    intro i hi
    obtain ⟨y,hy,uy⟩ := g.1.2 i hi
    simp only [k]
    refine ⟨_,⟨y,hy,rfl⟩,?_⟩
    rintro j ⟨y',u,rfl⟩
    rw [uy y' u])
  refine ⟨S,?_,fun i y h' => (s _).mpr ⟨i,SetOperations.dom g h',(k _ _).mpr ⟨y,h',rfl⟩⟩⟩
  intro j hj
  obtain ⟨i,_,l⟩ := (s j).mp hj
  obtain ⟨y,hy,rfl⟩ := (k i j).mp l
  exact h i y hy

private theorem executeSet (h : Execute c E Q t a z) :
    ∃ S, Execute c E (fun j => E j S) t a z ∧ ∀ j, E j S → Q j := by
  induction t generalizing a with
  | finish => exact ⟨c.nil,h,fun j v => (hc.1 j v).elim⟩
  | skip _ ih =>
    rw [Execute] at h
    obtain ⟨x,r,l,rfl,k⟩ := h
    obtain ⟨S,p,q⟩ := ih k
    exact ⟨S,by rw [Execute]; exact ⟨x,r,l,rfl,p⟩,q⟩
  | derive _ _ ih =>
    rw [Execute] at h
    obtain ⟨y,e,k⟩ := h
    obtain ⟨S,p,q⟩ := ih _ k
    exact ⟨S,by rw [Execute]; exact ⟨y,e,p⟩,q⟩
  | read _ ih =>
    rw [Execute] at h
    obtain ⟨x,r,l,y,rfl,v,k⟩ := h
    obtain ⟨S,p,q⟩ := ih _ k
    let j := fact c x r c.nil c.nil y
    obtain ⟨B,b⟩ := two Z j j
    obtain ⟨V,d⟩ := merge Z B S
    refine ⟨V,?_,?_⟩
    · rw [Execute]
      exact ⟨x,r,l,y,rfl,(d j).mpr (.inl ((b j).mpr (.inl rfl))),
        executeMono (fun i hi => (d i).mpr (.inr hi)) p⟩
    intro i hi
    rcases (d i).mp hi with w|w
    · have e := ((b i).mp w).elim id id
      subst i
      exact v
    · exact q _ w
  | family u A _ ih =>
    rw [Execute] at h
    obtain ⟨x,r,l,f,rfl,g,v,k⟩ := h
    obtain ⟨S,p,q⟩ := ih _ k
    obtain ⟨B,b,hb⟩ := collectFamily Z hc x r u g v
    obtain ⟨V,d⟩ := merge Z B S
    refine ⟨V,?_,fun i hi => ((d i).mp hi).elim (b i) (q i)⟩
    rw [Execute]
    exact ⟨x,r,l,f,rfl,g,fun i y hy => (d _).mpr (.inl (hb i y hy)),
      executeMono (fun i hi => (d i).mpr (.inr hi)) p⟩

private theorem changeCons {x r l b : M} (h : Change c R E (c.p (c.p x r) l) b) :
    ∃ y d k, b = c.p (c.p y d) k ∧ More R x r y d ∧ Change c R E l k := by
  obtain ⟨S,s,p⟩ := h
  rcases p _ _ s with e|⟨x',r',y,d,l',k,e,g,m,w⟩
  · obtain ⟨T,t'⟩ := two Z (c.p l l) (c.p l l)
    refine ⟨x,r,l,e.symm,fun _ _ _ v => v,T,(t' _).mpr (.inl rfl),?_⟩
    intro i j u
    have eq := ((t' _).mp u).elim id id
    obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp eq
    exact .inl rfl
  · simp only [pairEq Z hc] at e
    rcases e with ⟨⟨rfl,rfl⟩,rfl⟩
    exact ⟨y,d,k,g,m,S,w,p⟩

private theorem executeChange {b : M} (h : Change c (interpret c E H) E a b)
    (p : Execute c E (Generated E (Rule c E H)) t a z) :
    Execute c E (Generated E (Rule c E H)) t b z := by
  induction t generalizing a b with
  | finish =>
    rw [Execute] at p ⊢
    obtain ⟨rfl,v⟩ := p
    exact ⟨(nilChange Z hc h).symm,v⟩
  | skip _ ih =>
    rw [Execute] at p ⊢
    obtain ⟨x,r,l,rfl,k⟩ := p
    obtain ⟨y,d,j,e,_,u⟩ := changeCons Z hc h
    exact ⟨y,d,j,e,ih u k⟩
  | read _ ih =>
    rw [Execute] at p ⊢
    obtain ⟨x,r,l,w,rfl,v,k⟩ := p
    obtain ⟨y,d,j,e,m,u⟩ := changeCons Z hc h
    exact ⟨y,d,j,w,e,m _ _ _ v,ih _ u k⟩
  | family _ _ _ ih =>
    rw [Execute] at p ⊢
    obtain ⟨x,r,l,f,rfl,g,v,k⟩ := p
    obtain ⟨y,d,j,e,m,u⟩ := changeCons Z hc h
    exact ⟨y,d,j,f,e,g,fun i w hw => m _ _ _ (v i w hw),ih _ u k⟩
  | derive _ _ ih =>
    rw [Execute] at p ⊢
    obtain ⟨y,e,k⟩ := p
    exact ⟨y,e,ih _ h k⟩

private theorem executeAgree
    (agree : ∀ x r b y y', Q (fact c x r b c.nil y) →
      Q' (fact c x r b c.nil y') → y = y')
    (p : Execute c E Q t a z) (q : Execute c E Q' t a w) : z = w := by
  induction t generalizing a with
  | finish =>
    rw [Execute] at p q
    exact q.2.2 z p.2.1
  | skip _ ih =>
    rw [Execute] at p q
    obtain ⟨x,r,l,rfl,k⟩ := p
    obtain ⟨x',r',l',e,u⟩ := q
    simp only [pairEq Z hc] at e
    rcases e with ⟨⟨rfl,rfl⟩,rfl⟩
    exact ih k u
  | read _ ih =>
    rw [Execute] at p q
    obtain ⟨x,r,l,y,rfl,v,k⟩ := p
    obtain ⟨x',r',l',y',e,v',u⟩ := q
    simp only [pairEq Z hc] at e
    rcases e with ⟨⟨rfl,rfl⟩,rfl⟩
    obtain rfl := agree _ _ _ _ _ v v'
    exact ih _ k u
  | family _ _ _ ih =>
    rw [Execute] at p q
    obtain ⟨x,r,l,f,rfl,g,v,k⟩ := p
    obtain ⟨x',r',l',f',e,g',v',u⟩ := q
    simp only [pairEq Z hc] at e
    rcases e with ⟨⟨rfl,rfl⟩,rfl⟩
    obtain rfl := SetOperations.graph_eq Z g g' fun i y y' h h' =>
      agree _ _ _ _ _ (v i y h) (v' i y' h')
    exact ih _ k u
  | derive _ _ ih =>
    rw [Execute] at p q
    obtain ⟨y,p,k⟩ := p
    obtain ⟨y',q,u⟩ := q
    obtain rfl := q.2 _ p.1
    exact ih _ k u

variable {n : Nat} {T : Nat → Program M}

private theorem numInj : Function.Injective c.n := by
  intro i j e
  exact ((tagEq Z hc i j [] []).mp (congrArg (fun k => c.p k (c.seq [])) e)).1

private theorem runs (i a z : M) :
    Fires c E (instructions c E n T) i a z ↔
      ∃ j : Fin n, i = c.n j.val ∧
        Execute c E (Generated E (Rule c E (instructions c E n T))) (T j.val) a z := by
  constructor
  · rintro ⟨S,⟨j,e,p⟩,h⟩
    exact ⟨j,e,executeMono h p⟩
  · rintro ⟨j,e,p⟩
    obtain ⟨S,k,u⟩ := executeSet Z hc p
    exact ⟨S,⟨j,e,k⟩,u⟩

private def Determinate (c : Alphabet M) (R : Eval M) (j : M) :=
  ∀ x r b a z, j = fact c x r b a z → ∀ w, R x r b a w → z = w

private theorem detD (r : Readable E R) :
    D E (fun s : Unit → M => Determinate c R (s ())) := by
  unfold Determinate fact
  repeat' first
    | apply evalD r
    | apply D.imp
    | apply D.all
    | apply relD (P := Eq) (eqD _)
    | apply varD
    | apply constD
    | apply pD Z hc

private theorem functionalProgram (d : HeadD E (instructions c E n T))
    (m : Machine c (interpret c E (instructions c E n T))) :
    Functional (interpret c E (instructions c E n T)) := by
  let K := instructions c E n T
  let V := interpret c E K
  have r : Readable E V := (buildEngine E Z c hc K d).1
  have ind : ∀ j, Generated E (Rule c E K) j → Determinate c V j := by
    refine (generate E Z _ (ruleD Z hc d)).2.2 _ (detD Z hc r) ?_
    rintro j S ⟨x,r,b,a,z,rfl,h⟩ ih x' r' b' a' z' e w v
    simp only [fact,pairEq Z hc] at e
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl⟩
    rcases h with ⟨t,rfl,rfl,rfl,rfl⟩|⟨i,t,y,rfl,rfl,rfl,rfl,u⟩|
      ⟨i,rfl,rfl,j,e,p⟩|⟨f,y,rfl,rfl,u⟩|⟨f,y,l,rfl,rfl,rfl,u⟩
    · exact (m.newest _ _ _).mp v
    · exact ih _ u _ _ _ _ _ rfl _ ((m.older _ _ _ _).mp v)
    · obtain ⟨_,q⟩ := (atomLaw Z hc d _ _ _ _ _).mp v
      obtain ⟨j',e',k⟩ := (runs Z hc _ _ _).mp q
      have eq : j = j' := Fin.ext (numInj Z hc (e.symm.trans e'))
      subst j'
      exact executeAgree Z hc (fun x r b y y' u p' => ih _ u _ _ _ _ _ rfl _ p') p k
    · exact ih _ u _ _ _ _ _ rfl _ ((m.join _ _ _ _ _ _).mp v).2
    · obtain ⟨_,y',l',e',v'⟩ := (m.scope _ _ _ _ _).mp v
      obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp e'
      exact ih _ u _ _ _ _ _ rfl _ v'
  exact fun _ _ _ _ _ _ p q => ind _ p _ _ _ _ _ rfl _ q

omit Z hc in
theorem programs : programLaw.{v} := by
  intro M _ E Z c hc n T H d R
  obtain ⟨read,atomEq,m⟩ := buildEngine E Z c hc H d
  have machine : Machine c R := by
    apply m
    intro i a b z h p
    obtain ⟨j,e,u⟩ := (runs Z hc _ _ _).mp p
    exact (runs Z hc _ _ _).mpr ⟨j,e,executeChange Z hc h u⟩
  refine ⟨machine,read,functionalProgram Z hc d machine,?_,?_⟩
  · intro j r a z
    change interpret c E (instructions c E n T) _ _ _ _ _ ↔ _
    rw [atomEq,runs Z hc]
    constructor
    · rintro ⟨_,j',e,p⟩
      have eq : j = j' := Fin.ext (numInj Z hc e)
      subst j'
      exact p
    · exact fun p => ⟨rfl,j,rfl,p⟩
  · intro s x y r t h p
    exact ((transport E Z c hc R machine read).2.1 _ h).2 _ _ _ rfl _ _ p

omit Z hc
private theorem treeSetD (E : M → M → Prop) (zero o : M) (a b t : α) :
    D E (fun s => TreeSet E zero o (s a) (s b) (s t)) := by
  unfold TreeSet IsExtension IsFamily
  apply D.ex
  apply D.and
  · setsD
  apply D.all
  apply iffD
  · apply D.mem
  exact (treeD E (0 : Fin 6) 1 2 3 4 5).sub
    ![.inr zero,.inr o,.inl (some (some a)),.inl (some (some b)),.inl (some none),.inl none]

private theorem tripleD {f g h : (α → M) → M} {P : M → M → M → Prop}
    (p : ∀ {β : Type} (i j k : β), D E (fun s => P (s i) (s j) (s k)))
    (a : TermD E f) (b : TermD E g) (d : TermD E h) :
    D E (fun s => P (f s) (g s) (h s)) := by
  refine bindD a id (fun s x => P x (g s) (h s)) ?_
  refine bindD b some (fun s y => P (s none) y (h (s ∘ some))) ?_
  exact bindD d (some ∘ some) (fun s z => P (s (some none)) (s none) z)
    (p (some (some none)) (some none) none)

private def ProgramD (c : Alphabet M) (E : M → M → Prop) (t : Program M) :=
  ∀ {α : Type} (a z S : α), D E (fun s => Execute c E (fun x => E x (s S)) t (s a) (s z))

include Z hc
local macro "programD" z:ident h:ident : tactic =>
  `(tactic| repeat' first
    | apply treeSetD
    | apply tripleD (P := IsTerm _) (termD _)
    | apply tripleD (P := graphValue _) (Reflection.graphD _)
    | apply tripleD (P := kuratowski _) (SetOperations.pairD _)
    | apply relD (P := graphOn _) (onD _)
    | apply onD
    | apply Reflection.graphD
    | apply SetOperations.pairD
    | apply iffD
    | apply D.and
    | apply orD
    | apply D.neg
    | apply D.imp
    | apply D.all
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply varD
    | apply constD
    | apply pD $z $h)


set_option maxHeartbeats 3500000 in
private theorem prog0 (U one o : M) : ProgramD c E (table c E U one o 0) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,fact,boundInput,↓reduceIte,ProductSet]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog1 (U one o : M) : ProgramD c E (table c E U one o 1) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,fact,boundInput,↓reduceIte,IsExtension,IsFamily]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog2 (U one o : M) : ProgramD c E (table c E U one o 2) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,fact,boundInput,↓reduceIte]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog3 (U one o : M) : ProgramD c E (table c E U one o 3) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,constResult,fact,boundInput,↓reduceIte]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog4 (U one o : M) : ProgramD c E (table c E U one o 4) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,fact,boundInput,↓reduceIte]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog5 (U one o : M) : ProgramD c E (table c E U one o 5) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,constResult,fact,boundInput,↓reduceIte]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog6 (U one o : M) : ProgramD c E (table c E U one o 6) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,fact,boundInput,↓reduceIte]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog7 (U one o : M) : ProgramD c E (table c E U one o 7) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,fact,boundInput,↓reduceIte]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog8 (U one o : M) : ProgramD c E (table c E U one o 8) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,fact,EqualSet]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog9 (U one o : M) : ProgramD c E (table c E U one o 9) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,constResult,fact]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog10 (U one o : M) : ProgramD c E (table c E U one o 10) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,fact]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog11 (U one o : M) : ProgramD c E (table c E U one o 11) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,constResult]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog12 (U one o : M) : ProgramD c E (table c E U one o 12) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,constResult]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog14 (U one o : M) : ProgramD c E (table c E U one o 14) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,fact,EitherSet]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog15 (U one o : M) : ProgramD c E (table c E U one o 15) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,constResult,fact]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog16 (U one o : M) : ProgramD c E (table c E U one o 16) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,constResult,fact]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog17 (U one o : M) : ProgramD c E (table c E U one o 17) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,constResult]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog19 (U one o : M) : ProgramD c E (table c E U one o 19) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,fact,Omega.nextSet]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog20 (U one o : M) : ProgramD c E (table c E U one o 20) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,fact]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog21 (U one o : M) : ProgramD c E (table c E U one o 21) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,fact,boundInput,↓reduceIte]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog22 (U one o : M) : ProgramD c E (table c E U one o 22) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,fact,boundInput,↓reduceIte,EitherSet]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog23 (U one o : M) : ProgramD c E (table c E U one o 23) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,fact,boundInput,↓reduceIte,Bool.false_eq_true,NatInputs,NatAnswer,Omega.nextSet]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog24 (U one o : M) : ProgramD c E (table c E U one o 24) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,fact,boundInput,↓reduceIte,Graft,Branches,PrependWord,Omega.nextSet]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog25 (U one o : M) : ProgramD c E (table c E U one o 25) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,dependent,fact,boundInput,↓reduceIte,Bool.false_eq_true,TreeInputs,TreeAnswer,Graft,Branches,PrependWord,Omega.nextSet,isComposite]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog26 (U one o : M) : ProgramD c E (table c E U one o 26) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,constResult]
  programD Z hc

set_option maxHeartbeats 3500000 in
private theorem prog27 (U one o : M) : ProgramD c E (table c E U one o 27) := by
  intro α a z S
  simp only [table,Execute,UniqueAt,fact]
  programD Z hc

private theorem tableD (U one o : M) (j : Fin 36) :
    ProgramD c E (table c E U one o j.val) := by
  fin_cases j
  · exact prog0 Z hc U one o
  · exact prog1 Z hc U one o
  · exact prog2 Z hc U one o
  · exact prog3 Z hc U one o
  · exact prog4 Z hc U one o
  · exact prog5 Z hc U one o
  · exact prog6 Z hc U one o
  · exact prog7 Z hc U one o
  · exact prog8 Z hc U one o
  · exact prog9 Z hc U one o
  · exact prog10 Z hc U one o
  · exact prog11 Z hc U one o
  · exact prog12 Z hc U one o
  · exact prog11 Z hc U one o
  · exact prog14 Z hc U one o
  · exact prog15 Z hc U one o
  · exact prog16 Z hc U one o
  · exact prog17 Z hc U one o
  · exact prog11 Z hc U one o
  · exact prog19 Z hc U one o
  · exact prog20 Z hc U one o
  · exact prog21 Z hc U one o
  · exact prog22 Z hc U one o
  · exact prog23 Z hc U one o
  · exact prog24 Z hc U one o
  · exact prog25 Z hc U one o
  · exact prog26 Z hc U one o
  · exact prog27 Z hc U one o
  · exact prog11 Z hc U one o
  · exact prog12 Z hc U one o
  · exact prog17 Z hc U one o
  · exact prog14 Z hc U one o
  · exact prog0 Z hc U one o
  · exact prog1 Z hc U one o
  · exact prog2 Z hc U one o
  · exact prog8 Z hc U one o

omit Z hc in
private theorem finD (i : α) (P : Fin n → (α → M) → Prop) (p : ∀ j, D E (P j)) :
    D E (fun s => ∃ j, P j s) := by
  induction n with
  | zero =>
    exact (eqD E i i).neg.cong fun _ => by simp
  | succ n ih =>
    exact (orD (p 0) (ih (fun j => P j.succ) (fun j => p j.succ))).cong fun s =>
      (Fin.exists_fin_succ (P := fun j => P j s)).symm

theorem headsD (U one o : M) : HeadD E (heads c E U one o) := by
  intro α i a z S
  apply finD i (fun j : Fin 36 => fun s => s i = c.n j.val ∧
    Execute c E (fun x => E x (s S)) (table c E U one o j.val) (s a) (s z))
  intro j
  apply D.and
  · exact (eqD E true false).sub fun b => if b then .inl i else .inr (c.n j.val)
  · exact tableD Z hc U one o j a z S

omit Z hc in
theorem concrete : semantics.{v} := by
  intro M _ E Z c hc U one o R
  obtain ⟨m,r,f,k,t⟩ := programs E Z c hc 36 (table c E U one o) (headsD Z hc U one o)
  refine ⟨m,r,f,k,t,?_,?_⟩
  · intro d z
    refine (k 26 d c.nil z).trans ?_
    change Execute c E _ (table c E U one o 26) _ _ ↔ _
    simp [table,constResult,Execute,UniqueAt]
    exact Eq.symm
  · intro d e z
    unfold At
    refine (m.join _ _ _ _ _ _).trans ?_
    rw [and_iff_right rfl]
    refine (k 27 d _ z).trans ?_
    change Execute c E _ (table c E U one o 27) _ _ ↔ _
    simp only [table,Execute,UniqueAt,pairEq Z hc]
    constructor
    · rintro ⟨x,r,l,y,⟨⟨rfl,rfl⟩,rfl⟩,v,_,⟨u,rfl⟩,_⟩
      exact ⟨u,v⟩
    · rintro ⟨u,v⟩
      exact ⟨e,d,c.nil,z,⟨⟨rfl,rfl⟩,rfl⟩,v,rfl,⟨u,rfl⟩,fun _ h => h.2⟩

variable {J : HeadRule M} {base d l : M}
private theorem foldStepD (p : HeadD E J) (base d : M) :
    Reflection.Def₂ E (FoldStep c E base J d) := by
  intro α i j
  have pd {β : Type} (i j k : β) : D E (fun s => J d (s i) (s j) (s k)) :=
    (p (0 : Fin 4) 1 2 3).sub ![.inr d,.inl i,.inl j,.inl k]
  unfold FoldStep
  repeat' first
    | apply pd
    | apply D.and
    | apply orD
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply varD
    | apply constD
    | apply pD Z hc

private theorem foldD (p : HeadD E J) (base : M) (i j k : α) :
    D E (fun s => Fold c E base J (s i) (s j) (s k)) := by
  unfold Fold Generated Supports FoldStep
  repeat' first
    | apply p
    | apply D.and
    | apply orD
    | apply D.neg
    | apply D.imp
    | apply D.all
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply varD
    | apply constD
    | apply pD Z hc

private theorem foldNil (p : HeadD E J) (base d z : M) :
    Fold c E base J d c.nil z ↔ z = base := by
  have dis := ((TCodes.coding E Z).2 c hc).2.1
  rw [Fold,(generate E Z _ (foldStepD Z hc p base d)).2.1]
  constructor
  · rintro ⟨S,h,_⟩
    rcases h with e|⟨x,l,y,t,e,_⟩
    · exact ((pairEq Z hc _ _ _ _).mp e).2
    · exact (dis _ _ ((pairEq Z hc _ _ _ _).mp e).1.symm).elim
  · rintro rfl
    exact ⟨c.nil,.inl rfl,fun i h => (hc.1 i h).elim⟩

private theorem foldCons (p : HeadD E J) (base d x l z : M) :
    Fold c E base J d (c.p x l) z ↔ ∃ y, Fold c E base J d l y ∧ J d x y z := by
  rw [Fold,(generate E Z _ (foldStepD Z hc p base d)).2.1]
  constructor
  · rintro ⟨S,h,q⟩
    rcases h with e|⟨x',l',y,t,e,u,v⟩
    · exact (((TCodes.coding E Z).2 c hc).2.1 _ _ ((pairEq Z hc _ _ _ _).mp e).1).elim
    · simp only [pairEq Z hc] at e
      rcases e with ⟨⟨rfl,rfl⟩,rfl⟩
      exact ⟨y,q _ u,v⟩
  · rintro ⟨y,u,v⟩
    obtain ⟨S,h⟩ := two Z (c.p l y) (c.p l y)
    refine ⟨S,.inr ⟨x,l,y,z,rfl,(h _).mpr (.inl rfl),v⟩,?_⟩
    intro i hi
    have e := ((h _).mp hi).elim id id
    subst i
    exact u

private theorem foldInd (p : HeadD E J) (P : M → M → Prop) (q : Reflection.Def₂ E P)
    (e : P c.nil base)
    (k : ∀ x l y z, P l y → J d x y z → P (c.p x l) z)
    (h : Fold c E base J d l z) : P l z := by
  let W (j) := ∀ l z, j = c.p l z → P l z
  have r : D E (fun s : Unit → M => W (s ())) := by
    unfold W
    apply D.all
    apply D.all
    apply D.imp
    · apply relD (P := Eq) (eqD _)
      · apply varD
      · apply pD Z hc <;> apply varD
    · exact q (some none) none
  refine (generate E Z _ (foldStepD Z hc p base d)).2.2 W r ?_ _ h _ _ rfl
  rintro j S a ih l' z' rfl
  rcases a with e'|⟨x,t,y,w,e',u,v⟩
  · obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp e'
    exact e
  · obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp e'
    exact k x t y _ (ih _ u _ _ rfl) v

private theorem foldUniq (p : HeadD E J) (hJ : ∀ d x y z w, J d x y z → J d x y w → z = w)
    (h : Fold c E base J d l z) (u : Fold c E base J d l w) : z = w := by
  have q : Reflection.Def₂ E (fun l z => ∀ w, Fold c E base J d l w → z = w) := by
    intro α i j
    apply D.all
    apply D.imp
    · exact (foldD Z hc p base (0 : Fin 3) 1 2).sub ![.inr d,.inl (some i),.inl none]
    · exact eqD E (some j) none
  refine foldInd Z hc p (fun l z => ∀ w, Fold c E base J d l w → z = w) q ?_ ?_ h w u
  · exact fun y hy => ((foldNil Z hc p _ _ _).mp hy).symm
  · intro x l y z ih v w f
    obtain ⟨t,g,k⟩ := (foldCons Z hc p _ _ _ _ _).mp f
    obtain rfl := ih t g
    exact hJ _ _ _ _ _ v k

private theorem pairByD (r : Readable E R) : HeadD E (PairBy c R) := by
  intro α i j k l
  unfold PairBy At
  apply D.ex
  apply D.and
  · apply evalD r <;> first | apply varD | apply constD
  · apply relD (P := Eq) (eqD _)
    · apply varD
    · apply pD Z hc <;> apply varD

private theorem extendByD (r : Readable E R) : HeadD E (ExtendBy c R E) := by
  intro α i j k l
  unfold ExtendBy IsExtension IsFamily At
  apply D.ex
  apply D.and
  · setsD
  apply D.all
  apply D.all
  apply D.imp
  · apply Reflection.graphD
  · apply evalD r <;> first | apply varD | apply constD

private theorem extendByUnique (f : Functional R) (d x y z w : M)
    (p : ExtendBy c R E d x y z) (q : ExtendBy c R E d x y w) : z = w := by
  obtain ⟨A,h,t⟩ := p
  obtain ⟨B,k,u⟩ := q
  obtain rfl := SetOperations.graph_eq Z h.1 k.1 fun i a b v l =>
    f _ _ _ _ _ _ (t i a v) (u i b l)
  exact (SetOperations.extension Z h.1).unique h k

private theorem pairByUnique (f : Functional R) (d x y z w : M)
    (p : PairBy c R d x y z) (q : PairBy c R d x y w) : z = w := by
  obtain ⟨a,h,rfl⟩ := p
  obtain ⟨b,k,rfl⟩ := q
  exact congrArg (c.p y) (f _ _ _ _ _ _ h k)


omit Z hc in
theorem telescopes : telescopeLaws.{v} := by
  intro M _ E Z c hc U one o R C L
  obtain ⟨m,r,f,_⟩ := concrete E Z c hc U one o
  have pe : HeadD E (ExtendBy c R E) := extendByD Z hc r
  have pp : HeadD E (PairBy c R) := pairByD Z hc r
  have cd : Reflection.Def₂ E C := by
    intro α i j
    exact (foldD Z hc pe one (0 : Fin 3) 1 2).sub ![.inr c.nil,.inl i,.inl j]
  have ld : ∀ {α : Type} (i j k : α), D E (fun s => L (s i) (s j) (s k)) :=
    fun i j k => foldD Z hc pp c.nil i j k
  have cu (g G X) (h : C g G) (v : C g X) : G = X :=
    foldUniq Z hc pe (extendByUnique Z hc f) h v
  have lu (d l x y) (h : L d l x) (v : L d l y) : x = y :=
    foldUniq Z hc pp (pairByUnique Z hc f) h v
  refine ⟨cd,ld,cu,lu,foldNil Z hc pe one c.nil,fun g e X => foldCons Z hc pe one c.nil e g X,
    ?_,fun d r => foldNil Z hc pp c.nil d r,?_,?_,?_⟩
  · intro g G e h p
    have q : ∀ i, E i G → ∃! z, At c R e i z := by
      intro i hi
      obtain ⟨z,v⟩ := p i hi
      exact ⟨z,v,fun _ u => f _ _ _ _ _ _ u v⟩
    have de : D E (fun s : Bool → M => At c R e (s true) (s false)) :=
      evalD r (constD e) (varD true) (constD c.nil) (constD c.nil) (varD false)
    obtain ⟨B,b,w⟩ := SetOperations.build Z G (fun i z => At c R e i z) de q
    obtain ⟨X,x,_⟩ := SetOperations.extension Z b
    have t : C (c.p e g) X := (foldCons Z hc pe _ _ _ _ _).mpr ⟨G,h,B,x,w⟩
    exact ⟨X,t,fun _ v => cu _ _ _ v t⟩
  · intro d l e z
    refine (foldCons Z hc pp c.nil d e l z).trans ?_
    unfold PairBy
    exact exists_congr fun _ => exists_and_left.symm
  · intro H G l h
    have p : D E (fun s : Bool → M => L (s true) l (s false)) :=
      (ld (0 : Fin 3) 1 2).sub ![.inl true,.inr l,.inl false]
    have total : ∀ d, E d H → ∃! r, L d l r := by
      intro d hd
      obtain ⟨x,u,_⟩ := h d hd
      exact ⟨x,u,fun i v => lu _ _ _ _ v u⟩
    obtain ⟨g,b,t⟩ := SetOperations.build Z H (fun d r => L d l r) p total
    refine ⟨g,⟨⟨b,?_⟩,t⟩,?_⟩
    · intro d i v
      obtain ⟨y,u,k⟩ := h d (SetOperations.dom b v)
      exact lu _ _ _ _ u (t _ _ v) ▸ k
    · rintro g' ⟨b',t'⟩
      exact SetOperations.graph_eq Z b'.1 b fun d x y u v => lu _ _ _ _ (t' _ _ u) (t _ _ v)
  · intro d l y p
    obtain ⟨md,_,nil,cons,lift,sub⟩ := transport E Z c hc R m r
    have q : Reflection.Def₂ E (fun l y => Matches c R E (c.repl c.nil l) y d) := by
      intro α i j
      have aux : D E (fun s : Fin 3 → M =>
          Matches c R E (c.repl c.nil (s 0)) (s 1) (s 2)) := by
        refine bindD (f := fun s : Fin 3 → M => c.repl c.nil (s 0)) ?_ id
          (fun s v => Matches c R E v (s 1) (s 2)) (md none (some 1) (some 2))
        simp only [repl,Alphabet.tag,seq,List.foldr_cons,List.foldr_nil]
        repeat' first | apply varD | apply constD | apply pD Z hc
      exact aux.sub ![.inl i,.inl j,.inr d]
    have v : Matches c R E (c.repl c.nil l) y d := by
      refine foldInd Z hc pp (fun l y => Matches c R E (c.repl c.nil l) y d) q (nil d) ?_ p
      rintro e t x z u ⟨i,w,rfl⟩
      exact cons t x d e i u w
    exact ⟨v,fun x => lift _ _ _ x v,fun e y' z h w => sub _ _ _ _ _ _ v h w⟩

def evaluateSyntax := @evalT.{v}
def contexts := @ContextSet.{v}
def lists := @ListValue.{v}

omit Z hc in
private theorem spineEq (m : Machine c R) (e d z : M) (l : List M) :
    At c R (l.foldl c.join e) d z ↔
      R e d c.nil (c.seq (l.map fun x => c.p x d)) z := by
  induction l generalizing e with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons,ih,m.join]
    exact and_iff_right rfl

omit Z hc in
theorem decodeCodes : codeLaws.{v} := by
  intro M _ E Z c hc U one o R i j h r a z
  obtain ⟨m,_,_,k,_,_,el⟩ := concrete E Z c hc U one o
  have eq : table c E U one o i.val = table c E U one o j.val := by
    simp only [codeHeads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have same : R (c.atom (c.n i.val)) r c.nil a z ↔ R (c.atom (c.n j.val)) r c.nil a z := by
    unfold R
    rw [k i,k j,eq]
  refine ⟨same,?_⟩
  rintro l rfl hz
  unfold R
  rw [el,and_iff_right hz,spineEq m,spineEq m]
  exact same

private theorem totalPrograms (U one o : M) (P : (M → Prop) → Prop)
    (op : ∀ Q, P Q → ∃! z, Q z) : TotalFor c E U one o P := by
  let R := evalT c E U one o
  obtain ⟨m,r,f,k,_⟩ := concrete E Z c hc U one o
  have run (t : Program M) (a) (h : Ready c R E P t a) :
      ∃ z, Execute c E (Generated E (Rule c E (heads c E U one o))) t a z := by
    induction t generalizing a with
    | finish out =>
      rw [Ready] at h
      obtain ⟨y,v,u⟩ := op _ h.2
      exact ⟨y,by rw [Execute]; exact ⟨h.1,v,u⟩⟩
    | skip t ih =>
      rw [Ready] at h
      obtain ⟨x,r,l,e,v⟩ := h
      obtain ⟨z,w⟩ := ih l v
      exact ⟨z,by rw [Execute]; exact ⟨x,r,l,e,w⟩⟩
    | read t ih =>
      rw [Ready] at h
      obtain ⟨x,r,l,y,e,v,u⟩ := h
      obtain ⟨z,w⟩ := ih y l u
      exact ⟨z,by rw [Execute]; exact ⟨x,r,l,y,e,v,w⟩⟩
    | derive Q t ih =>
      rw [Ready] at h
      obtain ⟨y,v,u⟩ := op _ h.1
      obtain ⟨z,w⟩ := ih y a (h.2 y v)
      exact ⟨z,by rw [Execute]; exact ⟨y,⟨v,u⟩,w⟩⟩
    | family u A t ih =>
      rw [Ready] at h
      obtain ⟨x,d,l,e,p,q⟩ := h
      let Q (i y : M) := R x d (boundInput c u i) c.nil y
      have defn : D E (fun s : Bool → M => Q (s true) (s false)) := by
        unfold Q
        apply evalD r
        · apply constD
        · apply constD
        · cases u
          · exact varD true
          · apply pD Z hc
            · apply varD
            · apply constD
        · apply constD
        · apply varD
      obtain ⟨g,hg,v⟩ := SetOperations.build Z A Q defn (by
        intro i hi
        obtain ⟨y,v⟩ := p i hi
        exact ⟨y,v,fun z w => f _ _ _ _ _ _ w v⟩)
      obtain ⟨z,w⟩ := ih g l (q g hg v)
      exact ⟨z,by rw [Execute]; exact ⟨x,d,l,g,e,hg,v,w⟩⟩
  intro j d a h
  obtain ⟨z,v⟩ := run _ _ h
  have t := (k j d a z).mpr v
  exact ⟨z,t,fun w u => f _ _ _ _ _ _ u t⟩

private theorem basicOpUnique {one o : M} (unit : ∀ x, E x one ↔ x = c.nil)
    (ho : Omega.leastInductive E o) (Q : M → Prop) (h : BasicOp c E one o Q) :
    ∃! z, Q z := by
  have all : Size E (fun _ => True) :=
    ⟨fun _ _ => trivial,fun _ _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,
      fun _ _ _ _ => trivial,fun _ _ _ => trivial⟩
  obtain ⟨_,_,_,idset,sum,dep⟩ := constructions Z all hc.1 unit ho trivial trivial trivial
  cases h with
  | value x => exact ⟨x,rfl,fun _ p => p⟩
  | pi b => simpa using (dep _ _ trivial b (fun _ _ _ => trivial)).2.2.1
  | sigma b => exact SetOperations.extension Z b
  | trees b => simpa using (dep _ _ trivial b (fun _ _ _ => trivial)).2.2.2
  | application g x => exact g.1.2 _ x
  | first x y =>
    refine ⟨x,⟨y,rfl⟩,?_⟩
    rintro z ⟨w,e⟩
    exact ((pairEq Z hc _ _ _ _).mp e).1.symm
  | second x y =>
    refine ⟨y,⟨x,rfl⟩,?_⟩
    rintro z ⟨w,e⟩
    exact ((pairEq Z hc _ _ _ _).mp e).2.symm
  | identity a b => simpa using idset a b
  | based a b p d e u => exact ⟨d,⟨e,u,rfl⟩,fun _ v => v.2.2⟩
  | sum A B => simpa using sum A B trivial trivial
  | succ n =>
    obtain ⟨s,_,v,_⟩ := (omegaOrder E Z o ho).2 _ n |>.2.2.2.2
    exact ⟨s,v,fun _ w => extSet Z fun z => (w z).trans (v z).symm⟩
  | unit v d e => exact ⟨d,⟨e,rfl⟩,fun _ w => w.2⟩
  | el h => exact ⟨_,⟨h,rfl⟩,fun _ v => v.2⟩
  | @cases A B X l r v k hl hr hv =>
    have dis : c.nil ≠ one := fun e => hc.1 c.nil (e.symm ▸ (unit c.nil).mpr rfl)
    have u : ∀ z w, CaseValue c E one l r v z → CaseValue c E one l r v w → z = w := by
      rintro z w (⟨x,rfl,p⟩|⟨x,rfl,p⟩) (⟨y,q,t⟩|⟨y,q,t⟩)
      · obtain rfl := ((pairEq Z hc _ _ _ _).mp q).2
        exact SetOperations.agree hl p t
      · exact (dis ((pairEq Z hc _ _ _ _).mp q).1).elim
      · exact (dis ((pairEq Z hc _ _ _ _).mp q).1.symm).elim
      · obtain rfl := ((pairEq Z hc _ _ _ _).mp q).2
        exact SetOperations.agree hr p t
    have ex : ∃ z, CaseValue c E one l r v z := by
      rcases (k v).mp hv with ⟨x,hx,p⟩|⟨x,hx,p⟩
      · obtain ⟨z,hz⟩ := (hl.1.2 x hx).exists
        exact ⟨z,.inl ⟨x,(pairExists E Z _ _).unique p (hc.2 _ _),hz⟩⟩
      · obtain ⟨z,hz⟩ := (hr.1.2 x hx).exists
        exact ⟨z,.inr ⟨x,(pairExists E Z _ _).unique p (hc.2 _ _),hz⟩⟩
    obtain ⟨z,hz⟩ := ex
    exact ⟨z,hz,fun w hw => u w z hw hz⟩

omit Z hc in
theorem basicDefined : basicTotality.{v} := by
  intro M _ E Z c hc U one o unit ho
  have q := basicOpUnique Z hc unit ho
  exact ⟨q,totalPrograms Z hc U one o _ q⟩

variable {o D₀ step : M}
omit hc in
private theorem naturalInd (ho : Omega.leastInductive E o)
    (P : M → Prop) (d : D E (fun s : Unit → M => P (s ())))
    (b : ∀ i, Omega.voidSet E i → P i)
    (k : ∀ i j, E i o → Omega.nextSet E i j → P i → P j) :
    ∀ i, E i o → P i := by
  obtain ⟨_,p,v,h⟩ := Reflection.one (P := P) d
  obtain ⟨S,s,_⟩ := exactSubset E Z p v o
  have q (i) : E i S ↔ E i o ∧ P i := by rw [s,h]
  have g : Omega.inductiveSet E S := by
    constructor
    · obtain ⟨i,hi,u⟩ := ho.1.1
      exact ⟨i,(q i).mpr ⟨hi,b i u⟩,u⟩
    intro i hi
    obtain ⟨u,w⟩ := (q i).mp hi
    obtain ⟨j,hj,t⟩ := ho.1.2 i u
    exact ⟨j,(q j).mpr ⟨hj,k _ _ u t w⟩,t⟩
  exact fun i hi => ((q i).mp (ho.2 S g i hi)).2

private def NS (c : Alphabet M) (E : M → M → Prop) (o base step j S : M) :=
  j = c.p c.nil base ∨ ∃ i k x y, E i o ∧ Omega.nextSet E i k ∧
    j = c.p k y ∧ E (c.p i x) S ∧ graphValue E step (c.p i (c.p x c.nil)) y

private def NV (c : Alphabet M) (E : M → M → Prop) (o base step i y : M) :=
  Generated E (NS c E o base step) (c.p i y)

private theorem nsD (o base step : M) : Reflection.Def₂ E (NS c E o base step) := by
  intro α i j
  unfold NS Omega.nextSet
  programD Z hc

private theorem nvD (o base step : M) : Reflection.Def₂ E (NV c E o base step) := by
  intro α i j
  refine bindD (f := fun s : α → M => c.p (s i) (s j)) ?_ id
    (fun _ x => Generated E (NS c E o base step) x)
    ((generate E Z _ (nsD Z hc o base step)).1.sub fun _ => .inl none)
  apply pD Z hc <;> apply varD

private theorem nvZero (o base step y : M) :
    NV c E o base step c.nil y ↔ y = base := by
  rw [NV,(generate E Z _ (nsD Z hc o base step)).2.1]
  constructor
  · rintro ⟨S,h,_⟩
    rcases h with h|⟨i,k,x,z,_,q,e,_⟩
    · exact ((pairEq Z hc _ _ _ _).mp h).2
    obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp e
    exact (hc.1 i ((q i).mpr (.inr rfl))).elim
  · rintro rfl
    exact ⟨c.nil,.inl rfl,fun i h => (hc.1 i h).elim⟩

private theorem nvNext (ho : Omega.leastInductive E o) {i k : M} (hi : E i o)
    (next : Omega.nextSet E i k) (base step y : M) :
    NV c E o base step k y ↔ ∃ x, NV c E o base step i x ∧
      graphValue E step (c.p i (c.p x c.nil)) y := by
  rw [NV,(generate E Z _ (nsD Z hc o base step)).2.1]
  constructor
  · rintro ⟨S,h,p⟩
    rcases h with h|⟨j,l,x,z,hj,q,e,u,v⟩
    · have eq := ((pairEq Z hc _ _ _ _).mp h).1
      exact (hc.1 i (eq ▸ (next i).mpr (.inr rfl))).elim
    obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp e
    have eq : i = j := by
      rcases (next j).mp ((q j).mpr (.inr rfl)) with a|a
      · rcases (q i).mp ((next i).mpr (.inr rfl)) with b|b
        · have g := (omegaOrder E Z o ho).2 i hi
          exact (g.2.1 (g.1 j a i b)).elim
        · exact b
      · exact a.symm
    subst j
    exact ⟨x,p _ u,v⟩
  · rintro ⟨x,u,v⟩
    obtain ⟨S,s⟩ := two Z (c.p i x) (c.p i x)
    refine ⟨S,.inr ⟨i,k,x,y,hi,next,rfl,(s _).mpr (.inl rfl),v⟩,?_⟩
    intro w hw
    have eq := ((s w).mp hw).elim id id
    subst w
    exact u

private theorem natDefined (ho : Omega.leastInductive E o)
    (h : NatStep c E o D₀ base step) {n : M} (hn : E n o) :
    ∃! z, NatAnswer c E o D₀ base step n z := by
  obtain ⟨g,⟨X₀,dx,hx⟩,⟨S,s,gs⟩,into⟩ := h
  let V := NV c E o base step
  let P (i : M) := ∃ x X, V i x ∧ graphValue E D₀ i X ∧ E x X ∧ ∀ y, V i y → y = x
  have dv : Reflection.Def₂ E V := nvD Z hc o base step
  have dp : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    repeat' first | apply SetOperations.valD | apply dv | apply D.and | apply D.imp | apply D.all | apply D.ex
                  | apply D.mem | apply eqD | apply SetOperations.valD
  have ht : ∀ i, E i o → P i := by
    refine naturalInd Z ho P dp ?_ ?_
    · intro i hi
      have e : i = c.nil := extSet Z fun z => iff_of_false (hi z) (hc.1 z)
      subst i
      exact ⟨base,X₀,(nvZero Z hc _ _ _ _).mpr rfl,dx,hx,fun _ v => (nvZero Z hc _ _ _ _).mp v⟩
    · rintro i j hi t ⟨x,X,v,p,hx',u⟩
      have hj : E j o := by
        obtain ⟨k,hk,w⟩ := ho.1.2 i hi
        have e : k = j := extSet Z fun z => (w z).trans (t z).symm
        exact e ▸ hk
      obtain ⟨Y,dY,_⟩ := g.1.2 j hj
      obtain ⟨y,sy,uy⟩ := gs.1.2 _ ((s _).mpr ⟨i,X,x,hi,p,hx',rfl⟩)
      refine ⟨y,Y,(nvNext Z hc ho hi t _ _ _).mpr ⟨x,v,sy⟩,dY,into i j x y Y t dY sy,?_⟩
      intro w hw
      obtain ⟨a,b,c'⟩ := (nvNext Z hc ho hi t _ _ _).mp hw
      obtain rfl := u a b
      exact uy _ c'
  obtain ⟨f,b,v⟩ := SetOperations.build Z o V (dv true false) (by
    intro i hi
    obtain ⟨x,_,p,_,_,u⟩ := ht i hi
    exact ⟨x,p,u⟩)
  have tf : IsTerm E o D₀ f := by
    refine ⟨g,b,?_⟩
    intro i X x w u
    obtain ⟨y,Y,_,p,k,r⟩ := ht i (SetOperations.dom b u)
    obtain rfl := SetOperations.agree g w p
    obtain rfl := r x (v _ _ u)
    exact k
  have zero : graphValue E f c.nil base := by
    obtain ⟨x,p,_⟩ := b.1.2 _ (SetOperations.dom g dx)
    exact (nvZero Z hc _ _ _ _).mp (v _ _ p) ▸ p
  have law : ∀ i j x y, Omega.nextSet E i j → graphValue E f i x → graphValue E f j y →
      graphValue E step (c.p i (c.p x c.nil)) y := by
    intro i j x y t p q
    have hi := SetOperations.dom b p
    obtain ⟨a,u,w⟩ := (nvNext Z hc ho hi t _ _ _).mp (v _ _ q)
    obtain ⟨l,_,_,_,_,k⟩ := ht i hi
    have e := (k a u).trans (k x (v i x p)).symm
    exact e ▸ w
  obtain ⟨z,hz,_⟩ := b.1.2 n hn
  refine ⟨z,⟨f,tf,zero,hz,law⟩,?_⟩
  rintro w ⟨f',tf',zero',hw,law'⟩
  let L (i : M) := ∀ x y, graphValue E f' i x → graphValue E f i y → x = y
  have dl : D E (fun s : Unit → M => L (s ())) := by
    unfold L
    repeat' first | apply D.imp | apply D.all | apply eqD | apply SetOperations.valD
  refine naturalInd Z ho L dl ?_ ?_ n hn w z hw hz
  · intro i hi x y u q
    have e : i = c.nil := extSet Z fun z => iff_of_false (hi z) (hc.1 z)
    subst i
    exact (SetOperations.agree tf'.2.1 u zero').trans (SetOperations.agree b zero q)
  · intro i j hi t ih x y u q
    obtain ⟨a,va,_⟩ := tf'.2.1.1.2 i hi
    obtain ⟨b',vb,_⟩ := b.1.2 i hi
    obtain rfl := ih a b' va vb
    exact SetOperations.agree gs (law' _ _ _ _ t va u) (law _ _ _ _ t vb q)
omit hc in
private theorem cart (a b : M) :
    ∃ t, ∀ x y z, E x a → E y b → kuratowski E x y z → E z t := by
  obtain ⟨t,k,_⟩ := existsProduct E Z a b
  exact ⟨t,fun x y z p q h => (k z).mpr ⟨x,p,y,q,h⟩⟩

omit hc in
private theorem values (B : M) :
    ∃ t, ∀ x Y y, graphValue E B x Y → E y Y → E y t := by
  obtain ⟨r,h,_⟩ := existsRange E Z B
  obtain ⟨t,u⟩ := unionSet Z r
  exact ⟨t,fun x Y y v k => (u y).mpr ⟨Y,(h Y).mpr ⟨x,v⟩,k⟩⟩

private theorem natInputsExist (o D₀ : M) : ∃! S, NatInputs c E o D₀ S := by
  obtain ⟨v,hv⟩ := values Z D₀
  obtain ⟨e,he⟩ := two Z c.nil c.nil
  obtain ⟨t,ht⟩ := cart Z v e
  obtain ⟨u,hu⟩ := cart Z o t
  unfold NatInputs
  apply subsetOf Z u
  · programD Z hc
  rintro _ ⟨i,Y,y,hi,p,q,rfl⟩
  exact hu _ _ _ hi (ht _ _ _ (hv _ _ _ p q) ((he _).mpr (.inl rfl)) (hc.2 _ _)) (hc.2 _ _)

private theorem treeInputsExist {A B W : M} (D₀ : M)
    (g : graphOn E B A) (d : graphOn E D₀ W) :
    ∃! S, TreeInputs c E B W D₀ S := by
  obtain ⟨X,hx⟩ := values Z B
  obtain ⟨V,hv⟩ := values Z D₀
  obtain ⟨f',hf⟩ := cart Z X W
  obtain ⟨g',hg⟩ := cart Z X V
  obtain ⟨fs,pf⟩ := power Z f'
  obtain ⟨gs,pg⟩ := power Z g'
  obtain ⟨e,he⟩ := two Z c.nil c.nil
  obtain ⟨u,hu⟩ := cart Z gs e
  obtain ⟨v,hv'⟩ := cart Z fs u
  obtain ⟨s,hs⟩ := cart Z A v
  unfold TreeInputs
  apply subsetOf Z s
  · unfold Branches
    programD Z hc
  rintro _ ⟨a,f,t,Y,⟨Y',y',b,k⟩,y,h,l,rfl⟩
  obtain rfl := SetOperations.agree g y y'
  have fin : E f fs := by
    apply (pf f).mpr
    intro z hz
    obtain ⟨i,hi,j,p⟩ := b.2 z hz
    exact hf _ _ _ (hx _ _ _ y hi) (k _ _ ⟨z,hz,p⟩) p
  have tin : E t gs := by
    apply (pg t).mpr
    intro z hz
    obtain ⟨i,hi,j,p⟩ := h.2 z hz
    obtain ⟨w,vw,_⟩ := b.1.2 i hi
    obtain ⟨L,vL,_⟩ := d.1.2 w (k _ _ vw)
    exact hg _ _ _ (hx _ _ _ y hi) (hv _ _ _ vL (l _ _ _ _ vw vL ⟨z,hz,p⟩)) p
  exact hs _ _ _ (SetOperations.dom g y) (hv' _ _ _ fin
    (hu _ _ _ tin ((he _).mpr (.inl rfl)) (hc.2 _ _)) (hc.2 _ _)) (hc.2 _ _)
end PC2D1.FND04.TInterpret.Internal

namespace PC2D1.FND04.TInterpret.Internal
open TCodes TCodes.Alphabet JointFoundations.FND02 JointFoundations.FND02.Core SetFamilies
open JointFoundations.FND02.Reflection (D)
open private extSet two unionSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private merge from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TCodes
open private subsetOf iffD from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SetOperations
variable {M : Type v} [Nonempty M] {E : M → M → Prop} {c : Alphabet M}
variable (Z : modelsZF E) (hc : Realizes E c)
variable {o : M}
include Z hc
local macro "pathFormula" z:ident h:ident : tactic =>
  `(tactic| repeat' first
    | apply treeSetD
    | apply tripleD (P := IsTerm _) (termD _)
    | apply tripleD (P := graphValue _) (Reflection.graphD _)
    | apply tripleD (P := kuratowski _) (SetOperations.pairD _)
    | apply relD (P := graphOn _) (onD _)
    | apply onD
    | apply Reflection.graphD
    | apply SetOperations.pairD
    | apply iffD
    | apply D.and
    | apply orD
    | apply D.neg
    | apply D.imp
    | apply D.all
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply varD
    | apply constD
    | apply pD $z $h)
section Paths
variable {X e x y i j k m n t f r a b w u : M}
variable (ho : Omega.leastInductive E o)

omit hc in
private theorem nextUnique (h : Omega.nextSet E i j) (g : Omega.nextSet E i k) : j = k :=
  extSet Z fun z => (h z).trans (g z).symm

omit hc in
private theorem prevUnique (h : Omega.nextSet E i j) (g : Omega.nextSet E k j) : i = k := by
  rcases (g i).mp ((h i).mpr (.inr rfl)) with a|a
  · rcases (h k).mp ((g k).mpr (.inr rfl)) with b|b
    · obtain ⟨s,p⟩ := two Z i k
      obtain ⟨z,hz,q⟩ := (foundationSemantics E).mp (Z _ (by simp [memZF])) s
        ⟨i,(p _).mpr (.inl rfl)⟩
      rcases (p _).mp hz with rfl|rfl
      · exact (q _ b ((p _).mpr (.inr rfl))).elim
      · exact (q _ a ((p _).mpr (.inl rfl))).elim
    · exact b.symm
  · exact a

private theorem zeroSeq (X : M) : Omega.finiteSeq E X c.nil c.nil := by
  have no (x y) : ¬ graphValue E c.nil x y := fun ⟨z,h,_⟩ => hc.1 z h
  exact ⟨⟨⟨fun x => iff_of_false (hc.1 x) (fun ⟨y,h⟩ => no x y h),
    fun x h => (hc.1 x h).elim⟩,fun x h => (hc.1 x h).elim⟩,fun _ _ h => (no _ _ h).elim⟩

omit hc in
private theorem graphIncl {g : M} (p : graphOn E f n)
    (h : ∀ i x, graphValue E f i x → graphValue E g i x) : setIncl E f g := by
  intro z hz
  obtain ⟨i,_,x,r⟩ := p.2 _ hz
  obtain ⟨z',hz',r'⟩ := h i x ⟨z,hz,r⟩
  exact (pairExists E Z _ _).unique r' r ▸ hz'

private theorem preZero (h : PrependWord E c.nil e w u) : graphValue E u c.nil e := by
  obtain ⟨z,p,_⟩ := pairExists E Z c.nil e
  exact ⟨z,(h.2 z).mpr (.inl p),p⟩

private theorem preVal (h : PrependWord E c.nil e w u) (q : Omega.nextSet E i j) :
    graphValue E u j x ↔ graphValue E w i x := by
  constructor
  · rintro ⟨z,hz,p⟩
    rcases (h.2 z).mp hz with k|⟨l,t,y,v,a,k⟩
    · have eq := (SetOperations.coords Z p k).1
      exact (hc.1 i (eq ▸ (q i).mpr (.inr rfl))).elim
    · obtain ⟨rfl,rfl⟩ := SetOperations.coords Z p k
      obtain rfl := prevUnique Z q a
      exact v
  · intro v
    obtain ⟨z,p,_⟩ := pairExists E Z j x
    exact ⟨z,(h.2 z).mpr (.inr ⟨i,j,x,v,q,p⟩),p⟩

omit hc in
private theorem preUnique {zero : M} (h : PrependWord E zero e w u)
    (q : PrependWord E zero e w t) : u = t :=
  extSet Z fun z => (h.2 z).trans (q.2 z).symm

include ho
private theorem zeroNat : E c.nil o := by
  obtain ⟨z,h,v⟩ := ho.1.1
  exact (extSet Z (a := z) (b := c.nil) fun x => iff_of_false (v x) (hc.1 x)) ▸ h

omit hc in
private theorem nextMem (hi : E i o) (hn : E n o)
    (p : Omega.nextSet E i j) (q : Omega.nextSet E n m) :
    E j m ↔ E i n := by
  obtain ⟨t,_,r,h⟩ := ((omegaOrder E Z o ho).2 i hi).2.2.2.2
  obtain rfl := nextUnique Z p r
  rw [q,h n hn,or_comm]

private theorem splitIndex (hn : E n o) (q : Omega.nextSet E n m)
    (hj : E j m) : j = c.nil ∨ ∃ i, E i n ∧ Omega.nextSet E i j := by
  obtain ⟨m',hm',q'⟩ := ho.1.2 n hn
  obtain rfl := nextUnique Z q q'
  have hj' := (omegaOrder E Z o ho).1 m hm' j hj
  rcases ((omegaOrder E Z o ho).2 _ hj').2.2.1 with v|⟨i,hi,p⟩
  · exact .inl (extSet Z fun x => iff_of_false (v x) (hc.1 x))
  exact .inr ⟨i,(nextMem Z ho hi hn p q).mp hj,p⟩

private theorem preOfVals (hn : E n o) (q : Omega.nextSet E n m)
    (hw : graphOn E w n) (hu : graphOn E u m) (z : graphValue E u c.nil e)
    (h : ∀ i j x, Omega.nextSet E i j → graphValue E w i x → graphValue E u j x) :
    PrependWord E c.nil e w u := by
  refine ⟨⟨n,hw⟩,?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨j,hj,x,g⟩ := hu.2 _ hp
    have v : graphValue E u j x := ⟨p,hp,g⟩
    rcases splitIndex Z hc ho hn q hj with rfl|⟨i,hi,r⟩
    · obtain rfl := SetOperations.agree hu v z
      exact .inl g
    obtain ⟨y,hy,_⟩ := hw.1.2 i hi
    obtain rfl := SetOperations.agree hu v (h i j y r hy)
    exact .inr ⟨i,j,x,hy,r,g⟩
  · have pull {i x} (g : kuratowski E i x p) (v : graphValue E u i x) : E p u := by
      obtain ⟨t,ht,k⟩ := v
      exact (pairExists E Z _ _).unique k g ▸ ht
    rintro (g|⟨i,j,x,v,r,g⟩)
    · exact pull g z
    · exact pull g (h _ _ _ r v)

private theorem push (hn : E n o) (q : Omega.nextSet E n m)
    (hw : Omega.finiteSeq E X n w) (he : E e X) :
    ∃ u, Omega.finiteSeq E X m u ∧ PrependWord E c.nil e w u := by
  let L (j y : M) := (j = c.nil ∧ y = e) ∨ ∃ i, Omega.nextSet E i j ∧ graphValue E w i y
  have d : D E (fun s : Bool → M => L (s true) (s false)) := by
    unfold L Omega.nextSet
    pathFormula Z hc
  have un (j x y) (p : L j x) (r : L j y) : x = y := by
    rcases p with ⟨rfl,rfl⟩|⟨i,h,v⟩
    · rcases r with ⟨_,rfl⟩|⟨i,h,_⟩
      · rfl
      · exact (hc.1 i ((h i).mpr (.inr rfl))).elim
    rcases r with ⟨rfl,_⟩|⟨k,s,u⟩
    · exact (hc.1 i ((h i).mpr (.inr rfl))).elim
    obtain rfl := prevUnique Z h s
    exact SetOperations.agree hw.1 v u
  have tot (j) (hj : E j m) : ∃! y, L j y := by
    rcases splitIndex Z hc ho hn q hj with rfl|⟨i,hi,h⟩
    · exact ⟨e,.inl ⟨rfl,rfl⟩,fun _ v => un _ _ _ v (.inl ⟨rfl,rfl⟩)⟩
    obtain ⟨x,v,_⟩ := hw.1.1.2 _ hi
    exact ⟨x,.inr ⟨i,h,v⟩,fun _ u => un _ _ _ u (.inr ⟨i,h,v⟩)⟩
  obtain ⟨u,g,p⟩ := SetOperations.build Z m L d tot
  have val (j y) (hj : E j m) (r : L j y) : graphValue E u j y := by
    obtain ⟨x,v,_⟩ := g.1.2 j hj
    exact un _ _ _ (p _ _ v) r ▸ v
  have zero : E c.nil m := by
    obtain ⟨m',hm,q'⟩ := ho.1.2 _ hn
    obtain rfl := nextUnique Z q q'
    rcases ((omegaOrder E Z o ho).2 _ (zeroNat Z hc ho)).2.2.2.1 m hm with l|l|l
    · exact (hc.1 m l).elim
    · exact (hc.1 n (l.symm ▸ (q n).mpr (.inr rfl))).elim
    · exact l
  refine ⟨u,⟨g,?_⟩,preOfVals Z hc ho hn q hw.1 g (val _ _ zero (.inl ⟨rfl,rfl⟩)) ?_⟩
  · intro j x v
    rcases p _ _ v with ⟨_,rfl⟩|⟨i,_,k⟩
    · exact he
    · exact hw.2 _ _ k
  intro i j x r v
  have hi := SetOperations.dom hw.1 v
  exact val _ _ ((nextMem Z ho ((omegaOrder E Z o ho).1 _ hn _ hi) hn r q).mpr hi) (.inr ⟨i,r,v⟩)

private theorem pushWord (hw : Word E o X w) (he : E e X) :
    ∃ u, Word E o X u ∧ PrependWord E c.nil e w u := by
  obtain ⟨n,hn,h⟩ := hw
  obtain ⟨m,hm,q⟩ := ho.1.2 _ hn
  obtain ⟨u,hu,p⟩ := push Z hc ho hn q h he
  exact ⟨u,⟨m,hm,hu⟩,p⟩

private theorem splitWord (hu : Word E o X u) :
    u = c.nil ∨ ∃ e w, E e X ∧ Word E o X w ∧ PrependWord E c.nil e w u := by
  obtain ⟨m,hm,g,k⟩ := hu
  rcases ((omegaOrder E Z o ho).2 m hm).2.2.1 with a|⟨n,hn,q⟩
  · left
    apply extSet Z
    exact fun z => iff_of_false (fun h => by
      obtain ⟨i,hi,_⟩ := g.2 _ h
      exact a i hi) (hc.1 z)
  right
  have zero : E c.nil m := by
    rcases ((omegaOrder E Z o ho).2 _ (zeroNat Z hc ho)).2.2.2.1 m hm with l|l|l
    · exact (hc.1 m l).elim
    · exact (hc.1 n (l.symm ▸ (q n).mpr (.inr rfl))).elim
    · exact l
  obtain ⟨e,z,_⟩ := g.1.2 _ zero
  let L (i x : M) := ∃ j, Omega.nextSet E i j ∧ graphValue E u j x
  have d : D E (fun s : Bool → M => L (s true) (s false)) := by
    unfold L Omega.nextSet
    pathFormula Z hc
  have tot (i) (hi : E i n) : ∃! x, L i x := by
    have io := (omegaOrder E Z o ho).1 n hn i hi
    obtain ⟨j,_,r⟩ := ho.1.2 i io
    obtain ⟨x,v,t⟩ := g.1.2 _ ((nextMem Z ho io hn r q).mpr hi)
    refine ⟨x,⟨j,r,v⟩,?_⟩
    rintro y ⟨l,s,w⟩
    obtain rfl := nextUnique Z r s
    exact t _ w
  obtain ⟨w,gw,p⟩ := SetOperations.build Z n L d tot
  refine ⟨e,w,k _ _ z,⟨n,hn,gw,?_⟩,preOfVals Z hc ho hn q gw g z ?_⟩
  · intro i x v
    obtain ⟨_,_,h⟩ := p i x v
    exact k _ _ h
  intro i j x h v
  obtain ⟨l,r,y⟩ := p i x v
  obtain rfl := nextUnique Z h r
  exact y

omit ho in
private theorem preIncl (h : PrependWord E c.nil e w u) (k : PrependWord E c.nil e x y)
    (p : setIncl E w x) : setIncl E u y := by
  intro z hz
  apply (k.2 z).mpr
  rcases (h.2 z).mp hz with a|⟨i,j,b,⟨s,v,t⟩,r,g⟩
  · exact .inl a
  exact .inr ⟨i,j,b,⟨s,p _ v,t⟩,r,g⟩

omit ho in
private theorem unpreIncl (h : PrependWord E c.nil e w u) (k : PrependWord E c.nil a x y)
    (p : setIncl E u y) : setIncl E w x := by
  obtain ⟨n,g⟩ := h.1
  apply graphIncl Z g
  intro i b v
  obtain ⟨s,hs⟩ := two Z i i
  obtain ⟨t,ht⟩ := merge Z i s
  have q : Omega.nextSet E i t := fun z => (ht z).trans (by simp [show ∀ x, E x s ↔ x = i ∨ x = i from hs])
  obtain ⟨z,hz,hp⟩ := (preVal Z hc h q).mpr v
  exact (preVal Z hc k q).mp ⟨z,p z hz,hp⟩

omit ho in
private theorem preInj (h : PrependWord E c.nil e w u) (k : PrependWord E c.nil a x u) :
    w = x := extSet Z fun z =>
  ⟨unpreIncl Z hc h k (fun _ v => v) z,unpreIncl Z hc k h (fun _ v => v) z⟩

omit ho in
private theorem graphDomEq {g : M} (a : graphOn E g i) (b : graphOn E g j) : i = j :=
  extSet Z fun z => (a.1.1 z).trans (b.1.1 z).symm

private theorem preEdge {v v' : M} (hw : Word E o X w) (p : PrependWord E c.nil e w u)
    (p' : PrependWord E c.nil e v v') (he : E e X) (q : Edge E w a v) :
    Edge E u a v' := by
  obtain ⟨n,hn,g⟩ := hw
  obtain ⟨i,gi,kv⟩ := q
  obtain rfl := graphDomEq Z hc g.1 gi
  obtain ⟨m,_,h⟩ := ho.1.2 n hn
  obtain ⟨t,gt,r⟩ := push Z hc ho hn h g he
  obtain rfl := preUnique Z p r
  refine ⟨m,gt.1,?_⟩
  intro z
  constructor
  · intro hz
    rcases (p'.2 z).mp hz with s|⟨j,k,b,⟨l,hl,y⟩,d,s⟩
    · exact .inl ((p.2 z).mpr (.inl s))
    rcases (kv l).mp hl with f|f
    · exact .inl ((p.2 z).mpr (.inr ⟨j,k,b,⟨l,f,y⟩,d,s⟩))
    obtain ⟨rfl,rfl⟩ := SetOperations.coords Z f y
    obtain rfl := nextUnique Z h d
    exact .inr s
  · rintro (hz|hz)
    · exact preIncl Z hc p p' (fun l hl => (kv l).mpr (.inl hl)) _ hz
    obtain ⟨l,hl,_⟩ := pairExists E Z n a
    exact (p'.2 z).mpr (.inr ⟨n,m,a,⟨l,(kv l).mpr (.inr hl),hl⟩,h,hz⟩)

omit ho in
private theorem rootEdge (h : PrependWord E c.nil e c.nil u) : Edge E c.nil e u := by
  refine ⟨c.nil,(zeroSeq Z hc e).1,?_⟩
  intro z
  rw [h.2]
  constructor
  · rintro (p|⟨_,_,_,⟨x,v,_⟩,_⟩)
    · exact .inr p
    · exact (hc.1 x v).elim
  · rintro (p|p)
    · exact (hc.1 z p).elim
    · exact .inl p

omit ho in
private theorem edgeUnique (p : Edge E w e u) (q : Edge E w e t) : u = t := by
  obtain ⟨n,g,k⟩ := p
  obtain ⟨m,h,l⟩ := q
  obtain rfl := graphDomEq Z hc g h
  exact extSet Z fun z => (k z).trans (l z).symm

private theorem edgeWord (hw : Word E o X w) (he : E e X) :
    ∃ u, Word E o X u ∧ Edge E w e u := by
  obtain ⟨n,hn,g⟩ := hw
  obtain ⟨m,hm,q⟩ := ho.1.2 _ hn
  obtain ⟨u,⟨k,r⟩,_⟩ := ((finiteSequences E Z o ho X).2 n hn).2 w g |>.2.2 e he m q
  exact ⟨u,⟨m,hm,r⟩,n,g.1,k⟩

omit ho in
private theorem edgeIn (p : Edge E w e u) (h : Word E o X u) : E e X := by
  obtain ⟨n,_,k⟩ := p
  obtain ⟨_,_,_,l⟩ := h
  obtain ⟨z,r,_⟩ := pairExists E Z n e
  exact l _ _ ⟨z,(k z).mpr (.inr r),r⟩

omit ho in
private theorem preNotNil (p : PrependWord E c.nil e w u) : u ≠ c.nil := by
  rintro rfl
  obtain ⟨z,h,_⟩ := preZero Z hc p
  exact hc.1 _ h

omit ho in
private theorem preLabel (h : Word E o X u) (p : PrependWord E c.nil e w u)
    (q : PrependWord E c.nil a t u) : e = a := by
  obtain ⟨_,_,g,_⟩ := h
  exact SetOperations.agree g (preZero Z hc p) (preZero Z hc q)

private theorem tailWord (h : Word E o X u) (p : PrependWord E c.nil e w u) :
    Word E o X w := by
  rcases splitWord Z hc ho h with rfl|⟨_,t,_,ht,q⟩
  · exact (preNotNil Z hc p rfl).elim
  exact preInj Z hc q p ▸ ht

variable {A B W Y : M}
private structure Forest (c : Alphabet M) (E : M → M → Prop) (o A B X W : M) : Prop where
  omega : Omega.leastInductive E o
  ext : IsExtension E A B X
  trees : ∀ t, E t W ↔ TreeGraph E c.nil o A B X t

omit ho
variable (L : Forest c E o A B X W)
include L
private theorem label {t w a : M} (ht : E t W) (p : graphValue E t w a) :
    Word E o X w ∧ E a A := by
  obtain ⟨z,hz,k⟩ := p
  obtain ⟨x,y,u,v,s⟩ := ((L.trees t).mp ht).1 _ hz
  obtain ⟨rfl,rfl⟩ := SetOperations.coords Z k s
  exact ⟨u,v⟩

private theorem extEdge (p : graphValue E B a Y) (h : E b Y) (q : kuratowski E a b e) :
    E e X := (L.ext.2 e).mpr ⟨a,Y,b,SetOperations.dom L.ext.1 p,p,h,q⟩

private theorem labelled (P : M → M → Prop) (d : Reflection.Def₂ E P)
    (h : ∀ w x, P w x → Word E o X w ∧ E x A) :
    ∃ t, (∀ z, E z t → ∃ w a, Word E o X w ∧ E a A ∧ kuratowski E w a z) ∧
      ∀ w a, graphValue E t w a ↔ P w a := by
  obtain ⟨Wds,k,_⟩ := (finiteSequences E Z o L.omega X).1
  obtain ⟨U,u⟩ := cart Z Wds A
  let Q z := ∃ w a, P w a ∧ kuratowski E w a z
  have dq : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply D.ex
    apply D.ex
    exact (d (some none) none).and (SetOperations.pairD E (some none) none (some (some ())))
  obtain ⟨t,r,_⟩ := subsetOf Z U Q dq (by
    rintro z ⟨w,a,p,e⟩
    exact u _ _ _ ((k w).mpr (h _ _ p).1) (h _ _ p).2 e)
  refine ⟨t,?_,?_⟩
  · intro z hz
    obtain ⟨w,a,p,e⟩ := (r z).mp hz
    exact ⟨w,a,(h _ _ p).1,(h _ _ p).2,e⟩
  intro w a
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨i,j,p,v⟩ := (r z).mp hz
    obtain ⟨rfl,rfl⟩ := SetOperations.coords Z e v
    exact p
  · intro p
    obtain ⟨z,e,_⟩ := pairExists E Z w a
    exact ⟨z,(r z).mpr ⟨w,a,p,e⟩,e⟩

private theorem markWords (P : M → Prop) (d : D E (fun s : Unit → M => P (s ()))) :
    ∃ S, ∀ w, E w S ↔ Word E o X w ∧ P w := by
  obtain ⟨n,p,v,k⟩ := Reflection.one (P := P) d
  obtain ⟨T,h,_⟩ := (finiteSequences E Z o L.omega X).1
  obtain ⟨S,r,_⟩ := exactSubset E Z p v T
  exact ⟨S,fun w => (r w).trans (and_congr (h w) (k w))⟩


private def Made (c : Alphabet M) (E : M → M → Prop) (a f v y : M) :=
  (v = c.nil ∧ y = a) ∨ ∃ b s e w,
    graphValue E f b s ∧ kuratowski E a b e ∧ PrependWord E c.nil e w v ∧ graphValue E s w y

omit L in
private theorem madeD (a f : M) : Reflection.Def₂ E (Made c E a f) := by
  intro α i j
  unfold Made PrependWord Omega.nextSet
  pathFormula Z hc

private theorem branchWord (h : Branches E B W a f) (p : graphValue E f b t)
    (k : kuratowski E a b e) : E e X ∧ E t W := by
  obtain ⟨Y,u,g,r⟩ := h
  exact ⟨extEdge Z hc L u (SetOperations.dom g p) k,r _ _ p⟩

private theorem madeBound (h : Branches E B W a f) (w x : M) (p : Made c E a f w x) :
    Word E o X w ∧ E x A := by
  rcases p with ⟨rfl,rfl⟩|⟨b,s,e,u,q,k,l,r⟩
  · exact ⟨⟨_,zeroNat Z hc L.omega,zeroSeq Z hc X⟩,SetOperations.dom L.ext.1 h.choose_spec.1⟩
  obtain ⟨he,hs⟩ := branchWord Z hc L h q k
  obtain ⟨hu,hx⟩ := label Z hc L hs r
  obtain ⟨v,hv,g⟩ := pushWord Z hc L.omega hu he
  obtain rfl := preUnique Z l g
  exact ⟨hv,hx⟩

omit L in
private theorem madeRoot : Made c E a f c.nil x ↔ x = a := by
  constructor
  · rintro (⟨_,e⟩|⟨_,_,_,_,_,_,p,_⟩)
    · exact e
    · exact (preNotNil Z hc p rfl).elim
  exact fun e => .inl ⟨rfl,e⟩

private theorem madeShift (h : Branches E B W a f) (p : graphValue E f b t)
    (k : kuratowski E a b e) (g : PrependWord E c.nil e w u) :
    Made c E a f u x ↔ graphValue E t w x := by
  constructor
  · intro v
    have hu := (madeBound Z hc L h u x v).1
    rcases v with ⟨rfl,_⟩|⟨b',s,e',w',q,l,r,d⟩
    · exact (preNotNil Z hc g rfl).elim
    obtain rfl := preLabel Z hc hu g r
    obtain rfl := (SetOperations.coords Z k l).2
    obtain rfl := SetOperations.agree h.choose_spec.2.1 p q
    obtain rfl := preInj Z hc g r
    exact d
  exact fun d => .inr ⟨b,t,e,w,p,k,g,d⟩

variable {v : M}
private theorem madePrefix (h : Branches E B W a f)
    (p : Made c E a f w x) (hu : Word E o X u) (sub : setIncl E u w) :
    ∃ y, Made c E a f u y := by
  have hw := (madeBound Z hc L h w x p).1
  rcases splitWord Z hc L.omega hu with rfl|⟨e,v,_,hv,g⟩
  · exact ⟨a,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨z,zv,k⟩ := preZero Z hc g
  have vv : graphValue E w c.nil e := ⟨z,sub z zv,k⟩
  rcases p with ⟨rfl,_⟩|⟨b,t,e',w',q,l,r,d⟩
  · exact (hc.1 _ (sub _ zv)).elim
  obtain ⟨_,_,gw,_⟩ := hw
  obtain rfl := SetOperations.agree gw vv (preZero Z hc r)
  have ht := (branchWord Z hc L h q l).2
  obtain ⟨y,py⟩ := ((L.trees _).mp ht).2.2.2.1 w' v ⟨x,d⟩ hv (unpreIncl Z hc g r sub)
  exact ⟨y,.inr ⟨b,t,e,v,q,l,g,py⟩⟩

private theorem madeEdge (h : Branches E B W a f)
    (p : Made c E a f w x) (edge : Edge E w e v) :
    (∃ y, Made c E a f v y) ↔ ∃ Y b, graphValue E B x Y ∧ E b Y ∧ kuratowski E x b e := by
  by_cases he : E e X
  · rcases p with ⟨rfl,rfl⟩|⟨b,t,k,l,q,r,g,z⟩
    · have emp : Word E o X c.nil := ⟨_,zeroNat Z hc L.omega,zeroSeq Z hc X⟩
      obtain ⟨v',hv',s⟩ := pushWord Z hc L.omega emp he
      obtain rfl := edgeUnique Z hc edge (rootEdge Z hc s)
      constructor
      · rintro ⟨y,⟨rfl,_⟩|⟨b,t,k,l,q,r,g,_⟩⟩
        · exact (preNotNil Z hc s rfl).elim
        obtain rfl := preLabel Z hc hv' s g
        exact ⟨_,b,h.choose_spec.1,SetOperations.dom h.choose_spec.2.1 q,r⟩
      · rintro ⟨Y,b,u,d,r⟩
        obtain ⟨Y',u',f',j⟩ := h
        obtain rfl := SetOperations.agree L.ext.1 u u'
        obtain ⟨t,ft,_⟩ := f'.1.2 _ d
        obtain ⟨a',k⟩ := ((L.trees _).mp (j _ _ ft)).2.1
        exact ⟨a',.inr ⟨b,t,e,c.nil,ft,r,s,k⟩⟩
    obtain ⟨hk,ht⟩ := branchWord Z hc L h q r
    have hl := (label Z hc L ht z).1
    obtain ⟨l',hl',u⟩ := edgeWord Z hc L.omega hl he
    obtain ⟨v',_,p'⟩ := pushWord Z hc L.omega hl' hk
    obtain rfl := edgeUnique Z hc edge (preEdge Z hc L.omega hl g p' hk u)
    exact (exists_congr fun _ => madeShift Z hc L h q r p').trans
      (((L.trees _).mp ht).2.2.2.2.1 l x e l' z u)
  constructor
  · rintro ⟨y,q⟩
    exact (he (edgeIn Z hc edge (madeBound Z hc L h v y q).1)).elim
  · rintro ⟨Y,b,r,s,t⟩
    exact (he (extEdge Z hc L r s t)).elim


private theorem madeMin (h : Branches E B W a f) (S : M)
    (hit : ∃ w, E w S ∧ ∃ x, Made c E a f w x) :
    ∃ w, E w S ∧ (∃ x, Made c E a f w x) ∧
      ∀ e v, Edge E w e v → (∃ x, Made c E a f v x) → ¬ E v S := by
  by_cases someNode : ∃ w, E w S ∧ w ≠ c.nil ∧ ∃ x, Made c E a f w x
  · obtain ⟨w,hw,nw,x,p⟩ := someNode
    rcases p with ⟨e,_⟩|⟨b,t,e,l,q,r,g,z⟩
    · exact (nw e).elim
    obtain ⟨he,ht⟩ := branchWord Z hc L h q r
    let P (u : M) := ∃ v, E v S ∧ PrependWord E c.nil e u v
    have d : D E (fun s : Unit → M => P (s ())) := by
      unfold P PrependWord Omega.nextSet
      pathFormula Z hc
    obtain ⟨T,k⟩ := markWords Z hc L P d
    have hl := (label Z hc L ht z).1
    obtain ⟨u,hu,⟨y,py⟩,m⟩ := ((L.trees _).mp ht).2.2.2.2.2 T
      ⟨l,(k _).mpr ⟨hl,w,hw,g⟩,x,z⟩
    obtain ⟨wu,v,hv,pu⟩ := (k _).mp hu
    refine ⟨v,hv,⟨y,(madeShift Z hc L h q r pu).mpr py⟩,?_⟩
    rintro i j ij ⟨d',vd⟩ hj
    have hi := edgeIn Z hc ij (madeBound Z hc L h j d' vd).1
    obtain ⟨u',wu',e'⟩ := edgeWord Z hc L.omega wu hi
    obtain ⟨j',_,p'⟩ := pushWord Z hc L.omega wu' he
    obtain rfl := edgeUnique Z hc ij (preEdge Z hc L.omega wu pu p' he e')
    exact m i u' e' ⟨d',(madeShift Z hc L h q r p').mp vd⟩ ((k _).mpr ⟨wu',j,hj,p'⟩)
  obtain ⟨w,hw,p⟩ := hit
  refine ⟨w,hw,p,?_⟩
  rintro e v ⟨n,_,k⟩ q hv
  refine someNode ⟨v,hv,?_,q⟩
  rintro rfl
  exact hc.1 _ ((k _).mpr (.inr (hc.2 n e)))

private theorem graftExists (h : Branches E B W a f) :
    ∃ t, Graft E c.nil B W a f t := by
  obtain ⟨t,p,k⟩ := labelled Z hc L _ (madeD Z hc a f) (madeBound Z hc L h)
  have root := (k c.nil a).mpr (.inl ⟨rfl,rfl⟩)
  have nodes (w) : NodeAt E t w ↔ ∃ x, Made c E a f w x := exists_congr (k w)
  refine ⟨t,h,(L.trees t).mpr ⟨p,⟨a,root⟩,?_,?_,?_,?_⟩,root,?_⟩
  · intro w x y v u
    have vy := (k _ _).mp u
    rcases (k _ _).mp v with ⟨rfl,rfl⟩|⟨b,s,e,l,q,r,g,d⟩
    · exact ((madeRoot Z hc).mp vy).symm
    have hs := (branchWord Z hc L h q r).2
    exact ((L.trees _).mp hs).2.2.1 _ _ _ d ((madeShift Z hc L h q r g).mp vy)
  · rintro w u ⟨x,v⟩ wu i
    exact (nodes _).mpr (madePrefix Z hc L h ((k _ _).mp v) wu i)
  · intro w x e v z edge
    exact (nodes _).trans (madeEdge Z hc L h ((k _ _).mp z) edge)
  · simp only [nodes]
    exact madeMin Z hc L h
  · intro b s e w v y q r g
    exact (madeShift Z hc L h q r g).symm.trans (k v y).symm

private theorem firstBranch (ht : E t W) (root : graphValue E t c.nil a)
    (p : graphValue E t u x) (g : PrependWord E c.nil e w u) :
    ∃ Y b, graphValue E B a Y ∧ E b Y ∧ kuratowski E a b e := by
  have he := (label Z hc L ht p).1
  obtain ⟨_,_,_,into⟩ := he
  obtain ⟨v,wv,pv⟩ := pushWord Z hc L.omega
    (show Word E o X c.nil from ⟨_,zeroNat Z hc L.omega,zeroSeq Z hc X⟩) (into _ _ (preZero Z hc g))
  have sub := preIncl Z hc pv g (fun z h => (hc.1 z h).elim)
  have ok := (L.trees _).mp ht
  exact (ok.2.2.2.2.1 _ _ _ _ root (rootEdge Z hc pv)).mp (ok.2.2.2.1 _ _ ⟨x,p⟩ wv sub)

private theorem graftLabels (h : Graft E c.nil B W a f t) :
    graphValue E t w x ↔ Made c E a f w x := by
  obtain ⟨⟨Y,v,g,_⟩,ht,r,q⟩ := h
  constructor
  · intro p
    rcases splitWord Z hc L.omega (label Z hc L ht p).1 with rfl|⟨e,u,_,_,k⟩
    · exact .inl ⟨rfl,((L.trees _).mp ht).2.2.1 _ _ _ p r⟩
    obtain ⟨Y',b,v',d,l⟩ := firstBranch Z hc L ht r p k
    obtain rfl := SetOperations.agree L.ext.1 v v'
    obtain ⟨s,z,_⟩ := g.1.2 b d
    exact .inr ⟨b,s,e,u,z,l,k,(q _ _ _ _ _ _ z l k).mpr p⟩
  · rintro (⟨rfl,rfl⟩|⟨b,s,e,u,z,l,k,d⟩)
    · exact r
    exact (q _ _ _ _ _ _ z l k).mp d

private theorem treeIncl (ht : E t W)
    (h : ∀ w a, graphValue E t w a → graphValue E u w a) : setIncl E t u := by
  intro z hz
  obtain ⟨w,a,_,_,k⟩ := ((L.trees _).mp ht).1 z hz
  obtain ⟨z',v,p⟩ := h w a ⟨z,hz,k⟩
  exact (pairExists E Z _ _).unique p k ▸ v

private theorem treeExt (ht : E t W) (hu : E u W)
    (h : ∀ w a, graphValue E t w a ↔ graphValue E u w a) : t = u :=
  extSet Z fun z => ⟨treeIncl Z hc L ht (fun w a => (h w a).mp) z,
    treeIncl Z hc L hu (fun w a => (h w a).mpr) z⟩

private theorem graftUnique (h : Graft E c.nil B W a f t) (q : Graft E c.nil B W a f u) :
    t = u := treeExt Z hc L h.2.1 q.2.1 fun _ _ =>
  (graftLabels Z hc L h).trans (graftLabels Z hc L q).symm


private def Below (c : Alphabet M) (E : M → M → Prop) (t e w x : M) :=
  ∃ v, PrependWord E c.nil e w v ∧ graphValue E t v x

omit L in
private theorem belowD (t e : M) : Reflection.Def₂ E (Below c E t e) := by
  intro α i j
  unfold Below PrependWord Omega.nextSet
  pathFormula Z hc

omit L in
private theorem belowVal (g : PrependWord E c.nil e w u) :
    Below c E t e w x ↔ graphValue E t u x := by
  constructor
  · rintro ⟨v,h,p⟩
    obtain rfl := preUnique Z g h
    exact p
  exact fun p => ⟨u,g,p⟩

private theorem belowBound (ht : E t W) (w x) (h : Below c E t e w x) :
    Word E o X w ∧ E x A := by
  obtain ⟨v,g,p⟩ := h
  obtain ⟨hv,hx⟩ := label Z hc L ht p
  exact ⟨tailWord Z hc L.omega hv g,hx⟩

private theorem cutExists (ht : E t W) (root : graphValue E t c.nil a)
    (y : graphValue E B a Y) (hb : E b Y) (k : kuratowski E a b e) :
    ∃ s, E s W ∧ ∀ w x, graphValue E s w x ↔ Below c E t e w x := by
  have he := extEdge Z hc L y hb k
  have ok := (L.trees _).mp ht
  obtain ⟨s,p,q⟩ := labelled Z hc L _ (belowD Z hc t e) (belowBound Z hc L ht)
  have eq {w v x} (g : PrependWord E c.nil e w v) :
      graphValue E s w x ↔ graphValue E t v x := (q _ _).trans (belowVal Z hc g)
  have dom {w v} (g : PrependWord E c.nil e w v) : NodeAt E s w ↔ NodeAt E t v :=
    exists_congr fun _ => eq g
  refine ⟨s,(L.trees _).mpr ⟨p,?_,?_,?_,?_,?_⟩,q⟩
  · obtain ⟨v,_,g⟩ := pushWord Z hc L.omega
      (show Word E o X c.nil from ⟨_,zeroNat Z hc L.omega,zeroSeq Z hc X⟩) he
    exact (dom g).mpr ((ok.2.2.2.2.1 _ _ _ _ root (rootEdge Z hc g)).mpr ⟨Y,b,y,hb,k⟩)
  · intro w x x' z z'
    obtain ⟨v,g,r⟩ := (q _ _).mp z
    exact ok.2.2.1 _ _ _ r ((eq g).mp z')
  · rintro w u ⟨x,z⟩ wu incl
    obtain ⟨v,g,r⟩ := (q _ _).mp z
    obtain ⟨u',wu',f⟩ := pushWord Z hc L.omega wu he
    exact (dom f).mpr (ok.2.2.2.1 v u' ⟨x,r⟩ wu' (preIncl Z hc f g incl))
  · intro w x i v z edge
    have ww := (belowBound Z hc L ht _ _ ((q _ _).mp z)).1
    obtain ⟨u,g,r⟩ := (q _ _).mp z
    by_cases hi : E i X
    · obtain ⟨v',wv',edge'⟩ := edgeWord Z hc L.omega ww hi
      obtain rfl := edgeUnique Z hc edge edge'
      obtain ⟨j,_,f⟩ := pushWord Z hc L.omega wv' he
      exact (dom f).trans (ok.2.2.2.2.1 _ _ _ _ r (preEdge Z hc L.omega ww g f he edge))
    constructor
    · rintro ⟨x',z'⟩
      exact (hi (edgeIn Z hc edge (belowBound Z hc L ht _ _ ((q _ _).mp z')).1)).elim
    · rintro ⟨T,j,hj,a',b'⟩
      exact (hi (extEdge Z hc L hj a' b')).elim
  · rintro S ⟨w,m,x,z⟩
    obtain ⟨v,g,r⟩ := (q _ _).mp z
    let P (u : M) := ∃ l, E l S ∧ PrependWord E c.nil e l u
    have d : D E (fun s : Unit → M => P (s ())) := by
      unfold P PrependWord Omega.nextSet
      pathFormula Z hc
    obtain ⟨T,hT⟩ := markWords Z hc L P d
    obtain ⟨u,hu,nu,mn⟩ := ok.2.2.2.2.2 T ⟨v,(hT v).mpr
      ⟨(label Z hc L ht r).1,w,m,g⟩,x,r⟩
    obtain ⟨wu,l,ml,f⟩ := (hT u).mp hu
    have wl := tailWord Z hc L.omega wu f
    refine ⟨l,ml,(dom f).mpr nu,?_⟩
    rintro i j ij ⟨a',p'⟩ mj
    have wj := (belowBound Z hc L ht _ _ ((q _ _).mp p')).1
    obtain ⟨j',wj',f'⟩ := pushWord Z hc L.omega wj he
    exact mn i j' (preEdge Z hc L.omega wl f f' he ij) ⟨_,(eq f').mp p'⟩
      ((hT _).mpr ⟨wj',j,mj,f'⟩)

private theorem decompose (ht : E t W) : ∃ a f, Graft E c.nil B W a f t := by
  obtain ⟨a,root⟩ := ((L.trees _).mp ht).2.1
  obtain ⟨Y,y,_⟩ := L.ext.1.1.2 _ (label Z hc L ht root).2
  let P (b s : M) := E s W ∧ ∃ e, kuratowski E a b e ∧
    ∀ w x, graphValue E s w x ↔ Below c E t e w x
  have d : D E (fun v : Bool → M => P (v true) (v false)) := by
    unfold P Below PrependWord Omega.nextSet
    pathFormula Z hc
  have tot (b) (hb : E b Y) : ∃! s, P b s := by
    obtain ⟨s,hs,u⟩ := cutExists Z hc L ht root y hb (hc.2 a b)
    refine ⟨s,⟨hs,_,hc.2 a b,u⟩,?_⟩
    rintro s' ⟨hs',e,k,q⟩
    have eq := (pairExists E Z _ _).unique k (hc.2 a b)
    subst e
    exact treeExt Z hc L hs' hs fun i j => (q i j).trans (u i j).symm
  obtain ⟨f,g,p⟩ := SetOperations.build Z Y P d tot
  refine ⟨a,f,⟨Y,y,g,fun i j h => (p i j h).1⟩,ht,root,?_⟩
  intro b s e w v x h k r
  obtain ⟨_,e',k',q⟩ := p b s h
  obtain rfl := (pairExists E Z _ _).unique k k'
  exact (q _ _).trans (belowVal Z hc r)

private theorem graftInj {a' f' : M} (h : Graft E c.nil B W a f t)
    (q : Graft E c.nil B W a' f' t) : a = a' ∧ f = f' := by
  have eq := ((L.trees _).mp h.2.1).2.2.1 _ _ _ h.2.2.1 q.2.2.1
  subst a'
  obtain ⟨Y,y,g,k⟩ := h.1
  obtain ⟨Y',y',g',k'⟩ := q.1
  obtain rfl := SetOperations.agree L.ext.1 y y'
  refine ⟨rfl,SetOperations.graph_eq Z g g' ?_⟩
  intro b s s' v v'
  have hs := k b s v
  have hs' := k' b s' v'
  have he := extEdge Z hc L y (SetOperations.dom g v) (hc.2 a b)
  have tr (w x) (hw : Word E o X w) : graphValue E s w x ↔ graphValue E s' w x := by
    obtain ⟨u,_,r⟩ := pushWord Z hc L.omega hw he
    exact (h.2.2.2 _ _ _ _ _ _ v (hc.2 a b) r).trans (q.2.2.2 _ _ _ _ _ _ v' (hc.2 a b) r).symm
  exact treeExt Z hc L hs hs' fun w x =>
    ⟨fun p => (tr w x (label Z hc L hs p).1).mp p,
     fun p => (tr w x (label Z hc L hs' p).1).mpr p⟩


/-- Only preservation of edges is needed to pull induction back from
the nodes of a single tree. The graph is total on the internal word set. -/
private def Inside (c : Alphabet M) (E : M → M → Prop) (T t s u : M) :=
  ∃ h, graphOn E h T ∧ graphValue E h c.nil u ∧
    (∀ w x, NodeAt E s w → graphValue E h w x → NodeAt E t x) ∧
    ∀ w v x y e, NodeAt E s w → NodeAt E s v → Edge E w e v →
      graphValue E h w x → graphValue E h v y → Edge E x e y

omit L in
private theorem insideD (T t : M) (i j : α) :
    D E (fun s => Inside c E T t (s i) (s j)) := by
  unfold Inside NodeAt Edge Omega.appended
  pathFormula Z hc

variable {T : M} (words : ∀ w, E w T ↔ Word E o X w)
include words
private theorem insideSelf (t : M) : Inside c E T t t c.nil := by
  obtain ⟨h,g,k⟩ := SetOperations.build Z T (fun x y => y = x) (eqD E false true)
    (fun i _ => ⟨i,rfl,fun _ v => v⟩)
  obtain ⟨z,p,_⟩ := g.1.2 c.nil ((words _).mpr ⟨_,zeroNat Z hc L.omega,zeroSeq Z hc X⟩)
  obtain rfl := k _ _ p
  refine ⟨h,g,p,fun _ _ u v => (k _ _ v).symm ▸ u,?_⟩
  intro w v x y e _ _ edge r s
  obtain rfl := k _ _ r
  obtain rfl := k _ _ s
  exact edge

private theorem insideBranch {s : M} (h : Inside c E T t s u)
    (sup : Graft E c.nil B W a f s) (q : graphValue E f b w) :
    ∃ e v, Edge E u e v ∧ NodeAt E t v ∧ Inside c E T t w v := by
  obtain ⟨g,hg,z,nd,ed⟩ := h
  let e := c.p a b
  have k : kuratowski E a b e := hc.2 a b
  obtain ⟨he,hw⟩ := branchWord Z hc L sup.1 q k
  let P (i j : M) := ∃ l, PrependWord E c.nil e i l ∧ graphValue E g l j
  have d : D E (fun r : Bool → M => P (r true) (r false)) := by
    unfold P PrependWord Omega.nextSet
    pathFormula Z hc
  obtain ⟨g',hg',p⟩ := SetOperations.build Z T P d (by
    intro i hi
    obtain ⟨l,hl,r⟩ := pushWord Z hc L.omega ((words i).mp hi) he
    obtain ⟨j,v,jq⟩ := hg.1.2 _ ((words l).mpr hl)
    refine ⟨j,⟨l,r,v⟩,?_⟩
    rintro j' ⟨l',r',v'⟩
    obtain rfl := preUnique Z r r'
    exact jq _ v')
  have lift (i j) (hi : NodeAt E w i) (v : graphValue E g' i j) :
      ∃ l, PrependWord E c.nil e i l ∧ graphValue E g l j ∧ NodeAt E s l := by
    obtain ⟨l,r,a'⟩ := p _ _ v
    obtain ⟨x,vx⟩ := hi
    exact ⟨l,r,a',x,(sup.2.2.2 _ _ _ _ _ _ q k r).mp vx⟩
  obtain ⟨v,vv,_⟩ := hg'.1.2 _ ((words _).mpr ⟨_,zeroNat Z hc L.omega,zeroSeq Z hc X⟩)
  obtain ⟨l,r,h',m⟩ := lift _ _ (((L.trees _).mp hw).2.1) vv
  refine ⟨e,v,ed _ _ _ _ e ⟨a,sup.2.2.1⟩ m (rootEdge Z hc r) z h',nd _ _ m h',g',hg',vv,?_,?_⟩
  · intro i j hi v
    obtain ⟨_,_,p',m'⟩ := lift _ _ hi v
    exact nd _ _ m' p'
  intro i j x y b' hi hj edge v v'
  obtain ⟨l,r,p',m'⟩ := lift _ _ hi v
  obtain ⟨l',r',p'',m''⟩ := lift _ _ hj v'
  obtain ⟨d',hd⟩ := hi
  exact ed _ _ _ _ _ m' m'' (preEdge Z hc L.omega (label Z hc L hw hd).1 r r' he edge) p' p''

omit words in
private theorem treeInd (P : M → Prop) (d : D E (fun s : Unit → M => P (s ())))
    (step : ∀ a f t, Graft E c.nil B W a f t →
      (∀ b w, graphValue E f b w → P w) → P t) :
    ∀ t, E t W → P t := by
  intro t ht
  obtain ⟨T,ws,_⟩ := (finiteSequences E Z o L.omega X).1
  let Bad (u : M) := ∃ s, E s W ∧ ¬ P s ∧ Inside c E T t s u
  have db : D E (fun s : Unit → M => Bad (s ())) := by
    unfold Bad
    apply D.ex
    exact (SetOperations.inD E W none).and
      ((d.neg.sub fun _ => .inl none).and (insideD Z hc T t none (some ())))
  obtain ⟨S,hS⟩ := markWords Z hc L Bad db
  by_contra bad
  have ok := (L.trees _).mp ht
  obtain ⟨u,hu,_,minimal⟩ := ok.2.2.2.2.2 S
    ⟨c.nil,(hS _).mpr ⟨⟨_,zeroNat Z hc L.omega,zeroSeq Z hc X⟩,t,ht,bad,insideSelf Z hc L ws t⟩,ok.2.1⟩
  obtain ⟨_,s,hs,no,h⟩ := (hS u).mp hu
  obtain ⟨a,f,sup⟩ := decompose Z hc L hs
  apply no
  apply step _ _ _ sup
  intro b w q
  by_contra nw
  obtain ⟨e,v,p,⟨x,r⟩,v'⟩ := insideBranch Z hc L ws h sup q
  exact minimal e v p ⟨x,r⟩ ((hS _).mpr ⟨(label Z hc L ht r).1,w,sup.1.choose_spec.2.2 _ _ q,nw,v'⟩)


omit words L
private def WS (c : Alphabet M) (E : M → M → Prop) (B W step j S : M) :=
  ∃ a f t g Y y, j = c.p t y ∧ Graft E c.nil B W a f t ∧ graphValue E B a Y ∧ graphOn E g Y ∧
    (∀ b w x, graphValue E f b w → graphValue E g b x → E (c.p w x) S) ∧
    graphValue E step (c.p a (c.p f (c.p g c.nil))) y

private def WV (c : Alphabet M) (E : M → M → Prop) (B W step t y : M) :=
  Generated E (WS c E B W step) (c.p t y)

set_option maxHeartbeats 2500000 in
private theorem wsD (B W step : M) : Reflection.Def₂ E (WS c E B W step) := by
  intro α i j
  unfold WS Graft Branches PrependWord Omega.nextSet
  pathFormula Z hc

private theorem wvD (B W step : M) : Reflection.Def₂ E (WV c E B W step) := by
  intro α i j
  refine bindD (f := fun s : α → M => c.p (s i) (s j)) ?_ id
    (fun _ x => Generated E (WS c E B W step) x)
    ((generate E Z _ (wsD Z hc B W step)).1.sub fun _ => .inl none)
  apply pD Z hc <;> apply varD

variable {g D₀ step : M}
private theorem collectPairs (hf : graphOn E f Y) (hg : graphOn E g Y) :
    ∃ S, (∀ j, E j S → ∃ b w x, graphValue E f b w ∧ graphValue E g b x ∧ c.p w x = j) ∧
      ∀ b w x, graphValue E f b w → graphValue E g b x → E (c.p w x) S := by
  let Q (b j : M) := ∃ w x, graphValue E f b w ∧ graphValue E g b x ∧ c.p w x = j
  have d : D E (fun s : Bool → M => Q (s true) (s false)) := by
    unfold Q
    pathFormula Z hc
  obtain ⟨n,p,v,k⟩ := D.binary (R := Q) d
  obtain ⟨S,h,_⟩ := exactImage E Z p v Y (by
    intro b hb
    obtain ⟨w,r,u⟩ := hf.1.2 b hb
    obtain ⟨x,t,l⟩ := hg.1.2 b hb
    simp only [k]
    refine ⟨c.p w x,⟨w,x,r,t,rfl⟩,?_⟩
    rintro j ⟨w',x',r',t',rfl⟩
    rw [u _ r',l _ t'])
  refine ⟨S,?_,fun b w x r t => (h _).mpr ⟨b,SetOperations.dom hf r,(k _ _).mpr ⟨w,x,r,t,rfl⟩⟩⟩
  intro j hj
  obtain ⟨i,_,q⟩ := (h j).mp hj
  exact ⟨i,(k _ _).mp q⟩

include L
private theorem wvIff (h : Graft E c.nil B W a f t) (p : graphValue E B a Y) (step y : M) :
    WV c E B W step t y ↔ ∃ g, graphOn E g Y ∧
      (∀ b w x, graphValue E f b w → graphValue E g b x → WV c E B W step w x) ∧
      graphValue E step (c.p a (c.p f (c.p g c.nil))) y := by
  rw [WV,(generate E Z _ (wsD Z hc _ _ _)).2.1]
  constructor
  · rintro ⟨S,⟨a',f',t',g,Y',y',e,h',p',v,k,q⟩,u⟩
    obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp e
    obtain ⟨rfl,rfl⟩ := graftInj Z hc L h h'
    obtain rfl := SetOperations.agree L.ext.1 p p'
    exact ⟨g,v,fun b w x r s => u _ (k b w x r s),q⟩
  · rintro ⟨g,v,k,q⟩
    obtain ⟨Y',p',hf,_⟩ := h.1
    obtain rfl := SetOperations.agree L.ext.1 p p'
    obtain ⟨S,s,u⟩ := collectPairs Z hc hf v
    refine ⟨S,⟨a,f,t,g,Y,y,rfl,h,p,v,u,q⟩,?_⟩
    intro j hj
    obtain ⟨b,w,x,r,l,rfl⟩ := s j hj
    exact k b w x r l

private theorem wvTotal (d : TreeStep c E B W D₀ step) :
    ∀ t, E t W → ∃ x X, WV c E B W step t x ∧ graphValue E D₀ t X ∧ E x X ∧
      ∀ y, WV c E B W step t y → y = x := by
  obtain ⟨hd,⟨S,s,hs⟩,into⟩ := d
  let V := WV c E B W step
  let P (t : M) := ∃ x X, V t x ∧ graphValue E D₀ t X ∧ E x X ∧ ∀ y, V t y → y = x
  have dv : Reflection.Def₂ E V := wvD Z hc B W step
  have dp : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    repeat' first | apply SetOperations.valD | apply dv | apply D.and | apply D.imp | apply D.all
                  | apply D.ex | apply D.mem | apply eqD
  apply treeInd Z hc L P dp
  intro a f t h ih
  obtain ⟨Y,p,hf,_⟩ := h.1
  let R (b x : M) := ∃ w, graphValue E f b w ∧ V w x
  have dr : D E (fun s : Bool → M => R (s true) (s false)) := by
    unfold R
    apply D.ex
    exact (SetOperations.valD E f (some true) none).and (dv none (some false))
  obtain ⟨g,hg,v⟩ := SetOperations.build Z Y R dr (by
    intro b hb
    obtain ⟨w,fw,uw⟩ := hf.1.2 _ hb
    obtain ⟨x,_,q,_,_,u⟩ := ih b w fw
    refine ⟨x,⟨w,fw,q⟩,?_⟩
    rintro x' ⟨w',fw',r⟩
    obtain rfl := uw _ fw'
    exact u _ r)
  have vals (b w x) (r : graphValue E f b w) (q : graphValue E g b x) : V w x := by
    obtain ⟨w',r',z⟩ := v b x q
    obtain rfl := SetOperations.agree hf r r'
    exact z
  have arg : E (c.p a (c.p f (c.p g c.nil))) S := by
    refine (s _).mpr ⟨a,f,g,Y,h.1,p,hg,?_,rfl⟩
    intro b w X x r q u
    obtain ⟨y,Y',_,k,t',j⟩ := ih _ _ r
    obtain rfl := SetOperations.agree hd q k
    obtain rfl := j _ (vals _ _ _ r u)
    exact t'
  obtain ⟨x,k,ux⟩ := hs.1.2 _ arg
  obtain ⟨X',q,_⟩ := hd.1.2 t h.2.1
  refine ⟨x,X',(wvIff Z hc L h p step x).mpr ⟨g,hg,vals,k⟩,q,into a f g t x X' h q k,?_⟩
  intro y hy
  obtain ⟨g',hg',v',k'⟩ := (wvIff Z hc L h p step y).mp hy
  have eq : g = g' := by
    apply SetOperations.graph_eq Z hg hg'
    intro b i j u r
    obtain ⟨w,fw,_⟩ := hf.1.2 _ (SetOperations.dom hg u)
    obtain ⟨_,_,_,_,_,un⟩ := ih _ _ fw
    exact (un i (vals _ _ _ fw u)).trans (un j (v' _ _ _ fw r)).symm
  subst g'
  exact ux _ k'


omit L hc in
private theorem reindexComposite {G I : M} (h : IsReindex E Y G f I g) :
    isComposite E f I g := by
  intro z
  constructor
  · intro hz
    obtain ⟨b,hb,x,p⟩ := h.2.2.1.2 _ hz
    obtain ⟨t,r,_⟩ := h.1.1.1.2 b hb
    exact ⟨b,t,x,r,(h.2.2.2 _ _ r _).mp ⟨z,hz,p⟩,p⟩
  · rintro ⟨b,t,x,r,s,p⟩
    obtain ⟨u,k,q⟩ := (h.2.2.2 _ _ r _).mpr s
    exact (pairExists E Z _ _).unique q p ▸ k

private theorem treeDefined (d : TreeStep c E B W D₀ step) (ht : E t W) :
    ∃! z, TreeAnswer c E B W D₀ step t z := by
  have total := wvTotal Z hc L d
  let V := WV c E B W step
  have dv : Reflection.Def₂ E V := wvD Z hc B W step
  obtain ⟨I,hI,v⟩ := SetOperations.build Z W V (dv true false) (by
    intro w hw
    obtain ⟨x,_,p,_,_,u⟩ := total w hw
    exact ⟨x,p,u⟩)
  have term : IsTerm E W D₀ I := by
    refine ⟨d.1,hI,?_⟩
    intro w K x k p
    obtain ⟨y,K',_,k',hy,u⟩ := total w (SetOperations.dom hI p)
    obtain rfl := SetOperations.agree d.1 k k'
    obtain rfl := u _ (v _ _ p)
    exact hy
  obtain ⟨z,hz,_⟩ := hI.1.2 t ht
  refine ⟨z,⟨I,term,hz,?_⟩,?_⟩
  · intro a f w y sup p
    obtain ⟨Y,b,hf,into⟩ := sup.1
    obtain ⟨g,hg,k,u⟩ := (wvIff Z hc L sup b step y).mp (v w y p)
    obtain ⟨r,q,_⟩ := SetOperations.reindexGraph Z (show IsMap E Y W f from ⟨hf,into⟩) hI
    have eq : g = r := by
      apply SetOperations.graph_eq Z hg q.2.2.1
      intro i x y hx hy
      obtain ⟨l,fl,_⟩ := hf.1.2 i (SetOperations.dom hg hx)
      obtain ⟨_,_,_,_,_,uniq⟩ := total l (into _ _ fl)
      exact (uniq x (k i l x fl hx)).trans
        (uniq y (v _ _ ((q.2.2.2 _ _ fl _).mp hy))).symm
    subst g
    exact ⟨r,reindexComposite Z q,u⟩
  rintro x ⟨J,hJ,hx,law⟩
  let P (w : M) := ∀ y, graphValue E J w y → V w y
  have dp : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    apply D.all
    exact (SetOperations.valD E J (some ()) none).imp (dv (some ()) none)
  have aux : ∀ w, E w W → P w := by
    apply treeInd Z hc L P dp
    intro a f w sup ih y p
    obtain ⟨Y,b,hf,into⟩ := sup.1
    obtain ⟨g,hg,k⟩ := law _ _ _ _ sup p
    obtain ⟨r,q,_⟩ := SetOperations.reindexGraph Z (show IsMap E Y W f from ⟨hf,into⟩) hJ.2.1
    obtain rfl := (existsComposite E Z _ _).unique hg (reindexComposite Z q)
    exact (wvIff Z hc L sup b step y).mpr
      ⟨g,q.2.2.1,fun i l x fl gx => ih i l fl x ((q.2.2.2 _ _ fl _).mp gx),k⟩
  obtain ⟨_,_,_,_,_,un⟩ := total t ht
  exact (un x (aux t ht x hx)).trans (un z (v _ _ hz)).symm

omit L in
private theorem recursiveDefined (ho : Omega.leastInductive E o)
    (Q : M → Prop) (h : RecursiveOp c E o Q) : ∃! z, Q z := by
  cases h with
  | natDomain h => exact natInputsExist Z hc _ _
  | nat d n => exact natDefined Z hc ho d n
  | @node A B W a f h b =>
    obtain ⟨X,x,w⟩ := h
    have L : Forest c E o A B X W := ⟨ho,x,w⟩
    obtain ⟨t,p⟩ := graftExists Z hc L b
    exact ⟨t,p,fun _ q => graftUnique Z hc L q p⟩
  | treeDomain h d =>
    obtain ⟨X,x,_⟩ := h
    exact treeInputsExist Z hc _ x.1 d
  | @tree A B W D₀ step t h d ht =>
    obtain ⟨X,x,w⟩ := h
    exact treeDefined Z hc (show Forest c E o A B X W from ⟨ho,x,w⟩) d ht

omit L Z hc in
theorem defined : totality.{v} := by
  intro M _ E Z ac α s i hi c hc
  obtain ⟨U,one,o,rank,tr,unit,ho,large,small⟩ := rankTypes E Z ac s i hi c hc
  have op (Q : M → Prop) (h : Admissible c E one o Q) : ∃! z, Q z :=
    h.elim (basicOpUnique Z hc unit ho Q) (recursiveDefined Z hc ho Q)
  exact ⟨U,one,o,rank,tr,unit,ho,large,small,op,totalPrograms Z hc U one o _ op⟩

end Paths
end PC2D1.FND04.TInterpret.Internal
