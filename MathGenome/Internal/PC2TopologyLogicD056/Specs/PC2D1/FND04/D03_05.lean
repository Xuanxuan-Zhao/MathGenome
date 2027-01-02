import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.LiftT
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_04

namespace PC2D1.FND04.TheoryT.D03_05
open Expr Syntax Judgment PathOps D03_01 D03_02 IdToEquiv Hedberg

/-- D is a code in the context extended by a truncation point.
The branch and computation path are open in a fresh variable of A. -/
def Elimination (Γ : Ctx) (A Z i : Expr) : Prop :=
  ∀ {D d}, T (tm (Z :: Γ) D univ) → Holds (Z :: Γ) (propType (el D)) →
    let point := ev (up 1 A) (up 1 Z) (up 1 i) (var 0)
    let F := under 1 1 (el D)
    let P := inst F [point]
    T (tm (A :: Γ) d P) →
    ∃ s, T (tm Γ s (pi Z (el D))) ∧
      Holds (A :: Γ) (ident P (app (up 1 Z) F (up 1 s) point) d)

/-- Local object data for the truncation of a code. Reindexing includes
weakening and all typed substitutions. Outputs are object terms, so a
chosen section and its computation path can themselves be substituted. -/
structure Trunc (Γ : Ctx) (a z i : Expr) : Prop where
  small : T (tm Γ z univ)
  intro : T (tm Γ i (arr (el a) (el z)))
  mere : Holds Γ (propType (el z))
  elim : ∀ {Δ σ}, LiftT.Transport Γ Δ σ →
    Elimination Δ (el (subst σ a)) (el (subst σ z)) (subst σ i)

def restrict (A Z P i : Expr) :=
  lam (arr Z P) (up 1 (arr A P))
    (comp (up 1 A) (up 1 Z) (up 1 P) (up 1 i) (var 0))

def restriction : Prop := ∀ {Γ u a z i p},
  T (tm Γ u univalence) → T (tm Γ a univ) → Trunc Γ a z i →
  T (tm Γ p univ) → Holds Γ (propType (el p)) →
  let X := arr (el z) (el p)
  let Y := arr (el a) (el p)
  let r := restrict (el a) (el z) (el p) i
  T (tm Γ r (arr X Y)) ∧ Holds Γ (isEquiv X Y r) ∧
    ∃ e, T (tm Γ e (arr Y X)) ∧ Holds Γ (roundTrip X Y r e) ∧ Holds Γ (roundTrip Y X e r)

def Sections (Γ : Ctx) (A B Z : Expr) : Prop :=
  (Holds Γ (pi A Z) → Holds Γ (pi A B)) ∧
  ∀ {f g}, T (tm Γ f (pi A B)) → T (tm Γ g (pi A B)) →
    Holds Γ (ident (pi A B) f g)

def uniqueChoice : Prop := ∀ {Γ u a b z i},
  T (tm Γ u univalence) → T (tm Γ a univ) → T (tm (el a :: Γ) b univ) →
  Trunc (el a :: Γ) b z i → Holds (el a :: Γ) (propType (el b)) →
  Sections Γ (el a) (el b) (el z)

/-- In the context of two arbitrary witnesses, their first entries agree. -/
def FirstEqual (Γ : Ctx) (Y R : Expr) : Prop :=
  let S := sigma Y R
  let U := up 1 (up 1 Y)
  let V := under 1 1 (under 1 1 R)
  Holds (up 1 S :: S :: Γ) (ident U (fst U V (var 1)) (fst U V (var 0)))

def witnesses : Prop := ∀ {Γ u a y r z i},
  T (tm Γ u univalence) → T (tm Γ a univ) →
  let Δ := el a :: Γ
  T (tm Δ y univ) → T (tm (el y :: Δ) r univ) →
  Holds Δ (setType (el y)) → Holds (el y :: Δ) (propType (el r)) →
  FirstEqual Δ (el y) (el r) → Trunc Δ (cSigma y r) z i →
  let S := sigma (el y) (el r)
  Holds Δ (propType S) ∧ Holds Δ (Truncation.level 1 S) ∧ Sections Γ (el a) S (el z)


/- Contextual presentation of the extension. The four constants can
be fresh variables. All domains, including U and Z → U, are object
types. Computation needs no extra constant since the motive is mere. -/
def code (t a : Expr) := ev univ univ t a
def introAt (t a : Expr) := arr (el a) (el (code t a))
def pointMap (t j a : Expr) := app univ (introAt (up 1 t) (var 0)) j a
def mereAt (t a : Expr) := propType (el (code t a))
def atPoint (A Z i : Expr) := ev (up 1 A) (up 1 Z) (up 1 i) (var 0)
def along (A Z i B : Expr) := inst (under 1 1 B) [atPoint A Z i]
def motive (Z F : Expr) := el (atPoint Z univ F)
def stepType (A Z i B : Expr) :=
  arr (pi Z (propType B)) (arr (pi A (along A Z i B)) (pi Z B))
def inductionAt (A Z i : Expr) :=
  pi (arr Z univ) (stepType (up 1 A) (up 1 Z) (up 1 i) (motive (up 1 Z) (var 0)))
def elimAt (t j a : Expr) :=
  inductionAt (el a) (el (code t a)) (pointMap t j a)

def introType (t : Expr) := pi univ (introAt (up 1 t) (var 0))
def mereType (t : Expr) := pi univ (mereAt (up 1 t) (var 0))
def elimType (t j : Expr) := pi univ (elimAt (up 1 t) (up 1 j) (var 0))

structure Operations (Γ : Ctx) (t j m e : Expr) : Prop where
  form : T (tm Γ t (arr univ univ))
  points : T (tm Γ j (introType t))
  mere : T (tm Γ m (mereType t))
  inductionOp : T (tm Γ e (elimType t j))

def generic (Γ : Ctx) : Ctx :=
  elimType (var 2) (var 1) :: mereType (var 1) :: introType (var 0) :: arr univ univ :: Γ

def fresh : Prop := ∀ {Γ}, T (valid Γ) →
  Operations (generic Γ) (var 3) (var 2) (var 1) (var 0)

def stable : Prop := ∀ {Γ Δ σ t j m e}, Operations Γ t j m e →
  LiftT.Transport Γ Δ σ →
  Operations Δ (subst σ t) (subst σ j) (subst σ m) (subst σ e)

def specialize : Prop := ∀ {Γ t j m e a}, Operations Γ t j m e →
  T (tm Γ a univ) → Trunc Γ a (code t a) (pointMap t j a)

def restrictionExt : Prop := ∀ {Γ t j m e u a p}, Operations Γ t j m e →
  T (tm Γ u univalence) → T (tm Γ a univ) →
  T (tm Γ p univ) → Holds Γ (propType (el p)) →
  let Z := el (code t a)
  let X := arr Z (el p)
  let Y := arr (el a) (el p)
  let r := restrict (el a) Z (el p) (pointMap t j a)
  T (tm Γ r (arr X Y)) ∧ Holds Γ (isEquiv X Y r) ∧
    ∃ v, T (tm Γ v (arr Y X)) ∧ Holds Γ (roundTrip X Y r v) ∧ Holds Γ (roundTrip Y X v r)

def uniqueChoiceExt : Prop := ∀ {Γ t j m e u a b}, Operations Γ t j m e →
  T (tm Γ u univalence) → T (tm Γ a univ) → T (tm (el a :: Γ) b univ) →
  Holds (el a :: Γ) (propType (el b)) →
  Sections Γ (el a) (el b) (el (code (up 1 t) b))

def witnessesExt : Prop := ∀ {Γ t j m e u a y r}, Operations Γ t j m e →
  T (tm Γ u univalence) → T (tm Γ a univ) →
  let Δ := el a :: Γ
  T (tm Δ y univ) → T (tm (el y :: Δ) r univ) →
  Holds Δ (setType (el y)) → Holds (el y :: Δ) (propType (el r)) →
  FirstEqual Δ (el y) (el r) →
  let S := sigma (el y) (el r)
  Holds Δ (propType S) ∧ Holds Δ (Truncation.level 1 S) ∧
    Sections Γ (el a) S (el (code (up 1 t) (cSigma y r)))
end PC2D1.FND04.TheoryT.D03_05
