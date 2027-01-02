import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PathOps

namespace PC2D1.FND04.TheoryT.CircleRules
open Expr Syntax Judgment PathOps

def code := atom (.extra 4000)
def S := el code
def b := atom (.extra 4001)
def loop := atom (.extra 4002)
def sectionTerm (D d q : Expr) :=
  join (join (join (atom (.extra 4003)) (scope D)) d) q
def loopProof (D d q : Expr) :=
  join (join (join (atom (.extra 4004)) (scope D)) d) q
def over (D d : Expr) := ident (inst D [b]) (tr S D b b loop d) d
def dataPrem (Γ : Ctx) (D d q : Expr) :=
  [valid Γ, ty (S :: Γ) D, tm Γ d (inst D [b]), tm Γ q (over D d)]
def loopType (D d q : Expr) :=
  ident (over D d) (apd S D (sectionTerm D d q) b b loop) q

/-- Additional rules, with structural closure explicit in this presentation. -/
inductive Extra : List Judgment → Judgment → Prop where
  | small (Γ) : Extra [valid Γ] (tm Γ code univ)
  | point (Γ) : Extra [valid Γ] (tm Γ b S)
  | edge (Γ) : Extra [valid Γ] (tm Γ loop (ident S b b))
  | ind (Γ D d q) : Extra (dataPrem Γ D d q) (tm Γ (sectionTerm D d q) (pi S D))
  | baseEq (Γ D d q) : Extra (dataPrem Γ D d q)
      (tmEq Γ (app S D (sectionTerm D d q) b) d (inst D [b]))
  | pathEq (Γ D d q) : Extra (dataPrem Γ D d q)
      (tm Γ (loopProof D d q) (loopType D d q))
  | congr (Γ D d q E e r) (k : Bool) :
      Extra (dataPrem Γ D d q ++ dataPrem Γ E e r ++
        [tyEq (S :: Γ) D E, tmEq Γ d e (inst D [b]), tmEq Γ q r (over D d)])
        (if k then tmEq Γ (sectionTerm D d q) (sectionTerm E e r) (pi S D)
         else tmEq Γ (loopProof D d q) (loopProof E e r) (loopType D d q))
  | weaken (Γ A t C) : Extra [valid Γ, ty Γ A, has Γ t C]
      (has (A :: Γ) (up 1 t) (C.map (up 1)))
  | replace (Γ A u v t C) : Extra [valid Γ, ty Γ A, tm Γ u A, tm Γ v A,
      tmEq Γ u v A, has (A :: Γ) t C]
      (equal Γ (inst t [u]) (inst t [v]) (C.map (fun e => inst e [u])))
  | insert (Γ A u t C) : Extra [valid Γ, ty Γ A, tm Γ u A, has (A :: Γ) t C]
      (has Γ (inst t [u]) (C.map (fun e => inst e [u])))
  | reindex (Γ Δ : Ctx) (σ : Nat → Expr) (t : Expr) (C : Option Expr) :
      Extra ([valid Γ, valid Δ, has Γ t C] ++ (List.finRange Γ.length).map
        (fun i => tm Δ (σ i.val) (subst σ (up (i.val+1) Γ[i]))))
        (has Δ (subst σ t) (C.map (subst σ)))
  | reindexEq (Γ Δ : Ctx) (σ : Nat → Expr) (t u : Expr) (C : Option Expr) :
      Extra ([valid Γ, valid Δ, equal Γ t u C] ++ (List.finRange Γ.length).map
        (fun i => tm Δ (σ i.val) (subst σ (up (i.val+1) Γ[i]))))
        (equal Δ (subst σ t) (subst σ u) (C.map (subst σ)))

def rules : Rules := { base with extension := Extra }
def Includes (R : Rules) := (∀ h, R.formation h) ∧ (∀ h, R.computation h) ∧
  ∀ {ps j}, Extra ps j → R.extension ps j

/-- Transport a path u = v to a path from the constant transport of u to v,
by J with the original path as reflexivity datum. -/
def corrected (A Y x y p u v q : Expr) :=
  based A x (ident (up 2 Y)
    (tr (up 2 A) (up 1 (up 2 Y)) (up 2 x) (var 1) (var 0) (up 2 u))
    (up 2 v)) q y p
def recursor (Y d p : Expr) :=
  sectionTerm (up 1 Y) d (corrected S Y b b loop d d p)
def recLoop (Y d p : Expr) :=
  ident (ident Y d d) (ap S Y (recursor Y d p) b b loop) p

namespace Expected
def extraValue := @Extra
def generators : Prop := ∀ {R Γ}, Includes R → Provable R (valid Γ) →
  Provable R (tm Γ code univ) ∧ Provable R (ty Γ S) ∧ Provable R (tm Γ b S) ∧
  Provable R (tm Γ loop (ident S b b))
def extraType := List Judgment → Judgment → Prop
def rulesType := Rules
def recType := Expr → Expr → Expr → Expr
def extension : Prop := Includes rules
def inductionRule : Prop := ∀ {R}, Includes R → ∀ {Γ D d q},
  Provable R (valid Γ) → Provable R (ty (S :: Γ) D) →
  Provable R (tm Γ d (inst D [b])) → Provable R (tm Γ q (over D d)) →
  Provable R (tm Γ (sectionTerm D d q) (pi S D)) ∧
  Provable R (tmEq Γ (app S D (sectionTerm D d q) b) d (inst D [b])) ∧
  Provable R (tm Γ (loopProof D d q) (loopType D d q))
def recursion : Prop := ∀ {R}, Includes R → ∀ {Γ Y d p},
  Provable R (valid Γ) → Provable R (ty Γ Y) → Provable R (tm Γ d Y) →
  Provable R (tm Γ p (ident Y d d)) →
  Provable R (tm Γ (recursor Y d p) (arr S Y)) ∧
  Provable R (tmEq Γ (ev S Y (recursor Y d p) b) d Y) ∧
  ∃ w, Provable R (tm Γ w (recLoop Y d p))
def stable : Prop := ∀ (σ : Nat → Expr) (D d q Y : Expr),
  let E := subst (liftSub σ) D
  let e := subst σ d
  let r := subst σ q
  subst σ code = code ∧ subst σ S = S ∧ subst σ b = b ∧ subst σ loop = loop ∧
  subst σ (over D d) = over E e ∧
  subst σ (sectionTerm D d q) = sectionTerm E e r ∧
  subst σ (app S D (sectionTerm D d q) b) = app S E (sectionTerm E e r) b ∧
  subst σ (loopProof D d q) = loopProof E e r ∧
  subst σ (loopType D d q) = loopType E e r ∧
  subst σ (recursor Y d q) = recursor (subst σ Y) e r ∧
  subst σ (recLoop Y d q) = recLoop (subst σ Y) e r
end Expected
end PC2D1.FND04.TheoryT.CircleRules
