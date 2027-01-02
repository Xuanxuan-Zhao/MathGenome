import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D03_01

namespace PC2D1.FND04.TheoryT.D03_02
open Expr Syntax Judgment PathOps D03_01 LiftT C04_01 C04_02
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {Γ : Ctx} {A B C D f g h k x y z a b c p q r t u v w : Expr}

theorem spi (σ : Nat → Expr) (A B : Expr) :
    subst σ (pi A B) = pi (subst σ A) (subst (liftSub σ) B) := rfl

theorem s_paths (σ : Nat → Expr) (A x : Expr) :
    subst (liftSub σ) (paths A x) = paths (subst σ A) (subst σ x) := by
  simp only [paths, subId, comm01, subVar, liftZero]

theorem w_paths (A x : Expr) :
    under 1 1 (paths A x) = paths (up 1 A) (up 1 x) := by
  simpa only [shiftB, shiftVar] using s_paths (fun i => var (i+1)) A x

theorem s_ends (σ : Nat → Expr) (A x : Expr) :
    subst (liftSub σ) (ends A x) = ends (subst σ A) (subst σ x) := by
  simp only [ends, subId, comm01, subVar, liftZero]

theorem w_ends (A x : Expr) :
    under 1 1 (ends A x) = ends (up 1 A) (up 1 x) := by
  simpa only [shiftB, shiftVar] using s_ends (fun i => var (i+1)) A x

theorem s_cone (σ : Nat → Expr) (A x : Expr) :
    subst σ (cone A x) = cone (subst σ A) (subst σ x) := by
  simp only [cone, spi, s_paths]

theorem w_cone (A x : Expr) :
    up 1 (cone A x) = cone (up 1 A) (up 1 x) := by
  simpa only [shiftB, shiftVar] using s_cone (fun i => var (i+1)) A x

theorem s_contractions (σ : Nat → Expr) (A : Expr) :
    subst (liftSub σ) (contractions A) = contractions (subst σ A) := by
  simp only [contractions, s_cone, comm01, subVar, liftZero]

theorem w_contractions (A : Expr) :
    under 1 1 (contractions A) = contractions (up 1 A) := by
  simpa only [shiftB, shiftVar] using s_contractions (fun i => var (i+1)) A

theorem s_isContr (σ : Nat → Expr) (A : Expr) :
    subst σ (isContr A) = isContr (subst σ A) := by
  simp only [isContr, s_sigma, s_contractions]

theorem w_isContr (A : Expr) :
    up 1 (isContr A) = isContr (up 1 A) := by
  simpa only [shiftB, shiftVar] using s_isContr (fun i => var (i+1)) A

theorem s_fiberTy (σ : Nat → Expr) (A B f b : Expr) :
    subst σ (fiberTy A B f b) = fiberTy (subst σ A) (subst σ B) (subst σ f) (subst σ b) := by
  simp only [fiberTy, s_sigma, subfib]

theorem w_fiberTy (A B f b : Expr) :
    up 1 (fiberTy A B f b) = fiberTy (up 1 A) (up 1 B) (up 1 f) (up 1 b) := by
  simpa only [shiftB, shiftVar] using s_fiberTy (fun i => var (i+1)) A B f b

theorem s_over (σ : Nat → Expr) (A B f : Expr) :
    subst (liftSub σ) (over A B f) = over (subst σ A) (subst σ B) (subst σ f) := by
  simp only [over, s_isContr, s_fiberTy, comm01, subVar, liftZero]

theorem w_over (A B f : Expr) :
    under 1 1 (over A B f) = over (up 1 A) (up 1 B) (up 1 f) := by
  simpa only [shiftB, shiftVar] using s_over (fun i => var (i+1)) A B f

theorem s_isEquiv (σ : Nat → Expr) (A B f : Expr) :
    subst σ (isEquiv A B f) = isEquiv (subst σ A) (subst σ B) (subst σ f) := by
  simp only [isEquiv, spi, s_over]

theorem w_isEquiv (A B f : Expr) :
    up 1 (isEquiv A B f) = isEquiv (up 1 A) (up 1 B) (up 1 f) := by
  simpa only [shiftB, shiftVar] using s_isEquiv (fun i => var (i+1)) A B f

theorem s_loopMap (σ : Nat → Expr) (A B f g a : Expr) :
    subst σ (loopMap A B f g a) = loopMap (subst σ A) (subst σ B) (subst σ f) (subst σ g) (subst σ a) := by
  simp only [loopMap, subEv]

theorem w_loopMap (A B f g a : Expr) :
    up 1 (loopMap A B f g a) = loopMap (up 1 A) (up 1 B) (up 1 f) (up 1 g) (up 1 a) := by
  simpa only [shiftB, shiftVar] using s_loopMap (fun i => var (i+1)) A B f g a

theorem s_rt (σ : Nat → Expr) (A B f g : Expr) :
    subst (liftSub σ) (rt A B f g) = rt (subst σ A) (subst σ B) (subst σ f) (subst σ g) := by
  simp only [rt, subId, s_loopMap, comm01, subVar, liftZero]

theorem w_rt (A B f g : Expr) :
    under 1 1 (rt A B f g) = rt (up 1 A) (up 1 B) (up 1 f) (up 1 g) := by
  simpa only [shiftB, shiftVar] using s_rt (fun i => var (i+1)) A B f g

theorem s_atPt (σ : Nat → Expr) (A B f g h a : Expr) :
    subst σ (atPt A B f g h a) = atPt (subst σ A) (subst σ B) (subst σ f) (subst σ g) (subst σ h) (subst σ a) := by
  simp only [atPt, subapp, s_rt]

theorem w_atPt (A B f g h a : Expr) :
    up 1 (atPt A B f g h a) = atPt (up 1 A) (up 1 B) (up 1 f) (up 1 g) (up 1 h) (up 1 a) := by
  simpa only [shiftB, shiftVar] using s_atPt (fun i => var (i+1)) A B f g h a

theorem s_corrected (σ : Nat → Expr) (A B f g h k b : Expr) :
    subst σ (corrected A B f g h k b) = corrected (subst σ A) (subst σ B) (subst σ f) (subst σ g) (subst σ h) (subst σ k) (subst σ b) := by
  simp only [corrected, subcat, subinv, subap, s_atPt, s_loopMap, subEv]

theorem w_corrected (A B f g h k b : Expr) :
    up 1 (corrected A B f g h k b) = corrected (up 1 A) (up 1 B) (up 1 f) (up 1 g) (up 1 h) (up 1 k) (up 1 b) := by
  simpa only [shiftB, shiftVar] using s_corrected (fun i => var (i+1)) A B f g h k b

local macro "plug" : tactic => `(tactic| (rw [inst]; simp only [paths, ends, contractions, rt, over, s_corrected, s_atPt, s_rt, s_loopMap, s_isEquiv, s_over, s_fiberTy, s_isContr, s_contractions, s_cone, s_paths, s_ends, subId, subEv, subcat, subap, subinv, subrefl, subapp, subfib, s_sigma, s_fst, s_snd, s_pair, spi, sub2, dropOne, dropB, subVar, env0, env1]))

theorem wkF (d : Y Γ C) (i : M Γ f (arr A B)) :
    M (C :: Γ) (up 1 f) (arr (up 1 A) (up 1 B)) := ret (wkM d.1 i) (upArr ..)

theorem wkH (d : Y Γ C) (i : M Γ h (roundTrip A B f g)) :
    M (C :: Γ) (up 1 h) (roundTrip (up 1 A) (up 1 B) (up 1 f) (up 1 g)) := by
  exact ret (wkM d.1 i) (show up 1 (pi A (rt A B f g)) = _ by rw [upPi,w_rt]; rfl)

theorem coneT (d : Y Γ A) (i : M Γ x A) : Y Γ (cone A x) :=
  relpi (ok d) d (slot d i)

theorem consT (d : Y Γ A) : Y (A :: Γ) (contractions A) :=
  coneT (wk d.1 d) (vz d.1)

theorem contrT (d : Y Γ A) : Y Γ (isContr A) :=
  relsigma (ok d) d (consT d)

theorem fibT (d : Y Γ A) (e : Y Γ B) (i : M Γ f (arr A B)) (j : M Γ b B) :
    Y Γ (fiberTy A B f b) := relsigma (ok d) d (famT d e i j)

theorem overT (d : Y Γ A) (e : Y Γ B) (i : M Γ f (arr A B)) :
    Y (B :: Γ) (over A B f) :=
  contrT (fibT (wk e.1 d) (wk e.1 e) (wkF e i) (vz e.1))

theorem equivT (d : Y Γ A) (e : Y Γ B) (i : M Γ f (arr A B)) :
    Y Γ (isEquiv A B f) := relpi (ok d) e (overT d e i)

theorem formationThm : formation := by
  intro Γ A B d e
  have D := same d
  have E := same e
  have F := relpi (ok D) D (wk d E)
  exact ⟨(contrT D).1, (relsigma (ok D) F (equivT (wk F.1 D) (wk F.1 E)
    (ret (vz F.1) (upArr ..)))).1, fun i =>
    ⟨(equivT D E (same i)).1, fun j => (fibT D E (same i) (same j)).1⟩⟩

theorem point (d : Y Γ A) (e : Y Γ B) (i : M Γ f (arr A B)) (j : M Γ g (arr B A))
    (l : M Γ h (roundTrip A B f g)) (m : M Γ x A) :
    M Γ (atPt A B f g h x) (ident A (loopMap A B f g x) x) := by
  have R : Y (A :: Γ) (rt A B f g) :=
    idT (wk d.1 d) (evalT (wk d.1 e) (wk d.1 d) (wkF d j) (evFresh d e i)) (vz d.1)
  exact ret (relapp (ok d) d R l m) (by plug)

theorem makeContr (d : Y Γ A) (i : M Γ x A) (l : Holds Γ (cone A x)) :
    Holds Γ (isContr A) := by
  obtain ⟨t,ht⟩ := l
  exact ⟨_,(relpair (ok d) d (consT d) i (ret (same ht)
    (show inst (contractions A) [x] = cone A x by plug).symm)).1⟩

theorem runCone (d : Y Γ A) (i : M Γ x A) (l : M Γ h (cone A x)) (m : M Γ y A) :
    M Γ (app A (paths A x) h y) (ident A x y) :=
  ret (relapp (ok d) d (slot d i) l m) (by plug)

theorem center (d : Y Γ A) (l : M Γ h (isContr A)) :
    M Γ (fst A (contractions A) h) A := relfst (ok d) d (consT d) l

theorem witness (d : Y Γ A) (l : M Γ h (isContr A)) :
    M Γ (snd A (contractions A) h) (cone A (fst A (contractions A) h)) :=
  ret (relsnd (ok d) d (consT d) l) (by plug)

theorem retractThm : retract := by
  intro Γ A B f g d e i j l m
  obtain ⟨h,hl⟩ := l
  obtain ⟨k,hk⟩ := m
  have D := same d
  have E := same e
  have X := center E (same hk)
  have Y' := evalT E D (same j) X
  apply makeContr D Y'
  have I := evFresh D E (same i)
  have J := wkF D (same j)
  have U := wk d D
  have V := wk d E
  have W := wkM d X
  have P := runCone V W (ret (wkM d (witness E (same hk))) (w_cone ..)) I
  have Q := point U V (wkF D (same i)) J (wkH D (same hl)) (vz d)
  have R := catRel U (evalT V U J W) (evalT V U J I) (apRel V U J W I P) (vz d) Q
  exact ⟨_,(rellam (ok D) D (slot D Y') (ret R (by rw [upEv]))).1⟩

def pick (A B f h b : Expr) :=
  fst A (fib A B f b) (fst (fiberTy A B f b) (contractions (fiberTy A B f b))
    (app B (over A B f) h b))

def sectionOf (A B f h : Expr) :=
  lam B (up 1 A) (pick (up 1 A) (up 1 B) (up 1 f) (up 1 h) (var 0))

theorem s_pick (σ : Nat → Expr) (A B f h b : Expr) :
    subst σ (pick A B f h b) = pick (subst σ A) (subst σ B) (subst σ f) (subst σ h) (subst σ b) := by
  simp only [pick,s_fst,subfib,s_fiberTy,s_contractions,subapp,s_over]

theorem w_section (A B f h : Expr) : up 1 (sectionOf A B f h) =
    sectionOf (up 1 A) (up 1 B) (up 1 f) (up 1 h) := by
  have S (σ : Nat → Expr) : subst σ (sectionOf A B f h) =
      sectionOf (subst σ A) (subst σ B) (subst σ f) (subst σ h) := by
    simp only [sectionOf,s_lam,comm01,s_pick,subVar,liftZero]
  simpa only [shiftVar] using S (fun i => var (i+1))

section
variable (d : Y Γ A) (e : Y Γ B) (i : M Γ f (arr A B)) (l : M Γ h (isEquiv A B f))
include d e i l

theorem evalOver (m : M Γ b B) :
    M Γ (app B (over A B f) h b) (isContr (fiberTy A B f b)) :=
  ret (relapp (ok d) e (overT d e i) l m) (by plug)

theorem pickT (m : M Γ b B) : M Γ (pick A B f h b) A :=
  relfst (ok d) d (famT d e i m) (center (fibT d e i m) (evalOver d e i l m))

theorem sectionBody :
    M (B :: Γ) (pick (up 1 A) (up 1 B) (up 1 f) (up 1 h) (var 0)) (up 1 A) :=
  pickT (wk e.1 d) (wk e.1 e) (wkF e i) (ret (wkM e.1 l) (w_isEquiv ..)) (vz e.1)

theorem sectionBeta (m : M Γ b B) :
    Tm Γ (ev B A (sectionOf A B f h) b) (pick A B f h b) A :=
  Base.retEval (Base.beta e d (sectionBody d e i l) m)
    (by rw [inst]; simp only [s_pick, dropOne, subVar, env0])

theorem counit (m : M Γ b B) :
    Holds Γ (ident B (loopMap B A (sectionOf A B f h) f b) b) := by
  have C := center (fibT d e i m) (evalOver d e i l m)
  have S := relsnd (ok d) d (famT d e i m) C
  rw [famEval] at S
  have P := relapp (ok d) d (wk d.1 e) i (sectionBeta d e i l m)
  rw [dropUp] at P
  exact via e P m ⟨_,S.1⟩

theorem unitPath (m : M Γ a A) :
    Holds Γ (ident A (loopMap A B f (sectionOf A B f h) a) a) := by
  have b' := evalT d e i m
  have F := fibT d e i b'
  have L := evalOver d e i l b'
  have X := center F L
  have P : Base Γ A (fib A B f (ev A B f a)) a (refl B (ev A B f a)) :=
    ⟨d,famT d e i b',m,ret (rf e b') (famEval ..).symm⟩
  have R := runCone F X (witness F L) P.start
  have Q := apRel F d P.projT X P.start R
  exact via d (chain (sectionBeta d e i l b') (symM (P.projEq X))) (symM P.projStart) ⟨_,Q.1⟩
end

theorem toInverseThm : toInverse := by
  intro Γ A B f d e i l
  obtain ⟨h,hl⟩ := l
  have D := same d
  have E := same e
  have I := same i
  have L := same hl
  have J := rellam (ok D) E (wk e D) (sectionBody D E I L)
  refine ⟨sectionOf A B f h,J.1,?_,?_⟩
  · have p := unitPath (wk d D) (wk d E) (wkF D I)
      (ret (wkM d L) (w_isEquiv ..)) (vz d)
    unfold roundTrip
    rw [w_section]
    have j := wkF D (show M Γ (sectionOf A B f h) (arr B A) from J)
    rw [w_section] at j
    exact bindVia D (wk d D) (evalT (wk d E) (wk d D) j (evFresh D E I)) (vz d) p
  · have p := counit (wk e D) (wk e E) (wkF E I)
      (ret (wkM e L) (w_isEquiv ..)) (vz e)
    unfold roundTrip
    rw [w_section]
    have j := evFresh E D (show M Γ (sectionOf A B f h) (arr B A) from J)
    rw [w_section] at j
    exact bindVia E (wk e E) (evalT (wk e D) (wk e E) (wkF E I) j) (vz e) p

theorem raiseF (d : Y Γ A) (m : M Γ x A) (i : M Γ f (arr B C)) :
    M (JCtx Γ A x) (up 2 f) (arr (up 2 B) (up 2 C)) := ret (liftM d m i) (upArr ..)

theorem raiseH (d : Y Γ C) (m : M Γ x C) (l : M Γ h (roundTrip A B f g)) :
    M (JCtx Γ C x) (up 2 h) (roundTrip (up 2 A) (up 2 B) (up 2 f) (up 2 g)) := by
  simp only [upMore 1]
  exact wkH (slot d m) (wkH d l)

/-- Naturality for a homotopy from a composite to the identity,
with the action of the composite expanded as two successive actions. -/
def square (A B f g h x y p : Expr) :=
  let u := loopMap A B f g x
  let v := loopMap A B f g y
  ident (ident A u y)
    (cat A u v y (ap B A g (ev A B f x) (ev A B f y) (ap A B f x y p)) (atPt A B f g h y))
    (cat A u x y (atPt A B f g h x) p)

section
variable (d : Y Γ A) (e : Y Γ B) (i : M Γ f (arr A B)) (j : M Γ g (arr B A))
    (l : M Γ h (roundTrip A B f g)) (m : M Γ x A) (n : M Γ y A) (t' : M Γ p (ident A x y))
include d e i j l m n t'

theorem squareT : Y Γ (square A B f g h x y p) := by
  have X := evalT d e i m
  have Y' := evalT d e i n
  have U := evalT e d j X
  have V := evalT e d j Y'
  exact idT (idT d U n)
    (catRel d U V (apRel e d j X Y' (apRel d e i m n t')) n (point d e i j l n))
    (catRel d U m (point d e i j l m) n t')

theorem squarePath : Holds Γ (square A B f g h x y p) := by
  have D := squareT (liftY d m d) (liftY d m e) (raiseF d m i) (raiseF d m j)
    (raiseH d m l) (liftM d m m) (endpoint d m) (edge d m)
  have R (a b : Expr) : inst (square (up 2 A) (up 2 B) (up 2 f) (up 2 g) (up 2 h)
      (up 2 x) (var 1) (var 0)) [a,b] = square A B f g h x b a := by
    unfold square
    plug
  rw [← R p y]
  apply Jholds d m n t' D
  rw [R]
  have X := evalT d e i m
  have U := evalT e d j X
  have H := point d e i j l m
  have P := chain (apRel e d j X X (apBeta d e i m)) (apBeta e d j X)
  exact via (idT d U m) (catRel d U U P m H) (catBeta d U m H)
    (leftUnit d.1 U.1 m.1 H.1)
end

theorem mapAction (d : Y Γ A) (e : Y Γ B) (i : M Γ f (arr A B))
    (m : M Γ x A) (n : M Γ y A) (s : M Γ p (ident A x y)) (t' : M Γ q (ident A x y))
    (l : Holds Γ (ident (ident A x y) p q)) :
    Holds Γ (ident (ident B (ev A B f x) (ev A B f y)) (ap A B f x y p) (ap A B f x y q)) := by
  have D := idT d m n
  have U := apRel (wk D.1 d) (wk D.1 e) (wkF D i) (wkM D.1 m) (wkM D.1 n) (vz D.1)
  have R := mapBody D (idT e (evalT d e i m) (evalT d e i n))
    (ret U (by rw [upId,upEv,upEv])) s t' l
  simp only [inst,subap,dropOne,subVar,env0] at R
  exact R

/-- If s · t = r · q, then (r⁻¹ · s) · t = q. -/
theorem solveSquare (d : Y Γ A) (i : M Γ x A) (j : M Γ y A) (k' : M Γ z A)
    (R : M Γ r (ident A x y)) (S : M Γ p (ident A x y))
    (U : M Γ t (ident A y z)) (Q : M Γ q (ident A y z))
    (L : Holds Γ (ident (ident A x z) (cat A x y z p t) (cat A x y z r q))) :
    Holds Γ (ident (ident A y z) (cat A y y z (cat A y x y (inv A x y r) p) t) q) := by
  have I := invRel d i j R
  have D := idT d j k'
  have P := catRel d i j S k' U
  have W := catRel d i j R k' Q
  have V := catRel d j i I j R
  have a₁ := catRel d j j (catRel d j i I j S) k' U
  have a₂ := catRel d j i I k' P
  have a₃ := catRel d j i I k' W
  have a₄ := catRel d j j V k' Q
  have a₅ := catRel d j j (rf d j) k' Q
  exact appendPath D a₁ a₂ Q (assoc d.1 j.1 i.1 j.1 k'.1 I.1 S.1 U.1)
    (appendPath D a₂ a₃ Q (mapSecond d j i k' I P W L)
      (appendPath D a₃ a₄ Q (reversePath D a₄ a₃ (assoc d.1 j.1 i.1 j.1 k'.1 I.1 R.1 Q.1))
        (appendPath D a₄ a₅ Q (mapFirst d j j k' V (rf d j) Q (leftInv d.1 i.1 j.1 R.1))
          (leftUnit d.1 j.1 k'.1 Q.1))))

theorem compatibilityThm : compatibility := by
  intro Γ A B f g h k a d e i j l u m
  have D := same d
  have E := same e
  have I := same i
  have J := same j
  have L := same l
  have K := same u
  have M' := same m
  have X := evalT D E I M'
  have Y' := evalT E D J X
  have Z := evalT D E I Y'
  have W := evalT E D J Z
  have V := evalT D E I W
  have H := point D E I J L M'
  have H' := point D E I J L Y'
  have Q := apRel D E I Y' M' H
  have P := apRel E D J Z X Q
  obtain ⟨_,hs⟩ := squarePath D E I J L Y' M' H
  have C := cancelRight d W.1 Y'.1 m P.1 H.1 H'.1 hs
  have S := apRel D E I W Y' H'
  have S' := apRel D E I W Y' P
  have R := point E D J I K Z
  have U := point E D J I K X
  have T' := mapAction D E I W Y' H' P (reversePath (idT D W Y') P H' C)
  exact solveSquare E V Z X R S U Q
    (appendPath (idT E V X) (catRel E V Z S X U) (catRel E V Z S' X U) (catRel E V Z R X Q)
      (mapFirst E V Z X S S' U T') (squarePath E D J I K Z X Q))

def chosen (A B f g h k b : Expr) :=
  pair A (fib A B f b) (ev B A g b) (corrected A B f g h k b)

def joinType (A B f g h k a b p : Expr) :=
  ident (fiberTy A B f b) (chosen A B f g h k b) (pair A (fib A B f b) a p)

theorem w_fib (A B f b : Expr) :
    under 1 1 (fib A B f b) = fib (up 1 A) (up 1 B) (up 1 f) (up 1 b) := by
  simpa only [shiftVar,shiftB] using subfib (fun i => var (i+1)) A B f b

theorem w_chosen (A B f g h k b : Expr) :
    up 1 (chosen A B f g h k b) =
    chosen (up 1 A) (up 1 B) (up 1 f) (up 1 g) (up 1 h) (up 1 k) (up 1 b) := by
  unfold chosen
  rw [w_pair,w_fib,upEv,w_corrected]

/-- To contract a sum it suffices to contract explicit pairs in the
context extended by one arbitrary element of the sum. -/
theorem conePairs (d : Y Γ A) (e : Y (A :: Γ) B) (i : M Γ c (sigma A B))
    (l : ∀ {x u}, M (sigma A B :: Γ) x (up 1 A) →
      M (sigma A B :: Γ) u (inst (under 1 1 B) [x]) →
      Holds (sigma A B :: Γ) (ident (sigma (up 1 A) (under 1 1 B)) (up 1 c)
        (pair (up 1 A) (under 1 1 B) x u))) :
    Holds Γ (cone (sigma A B) c) := by
  have S := relsigma (ok d) d e
  have D := wk S.1 d
  have E := wkB S.1 e
  have V := ret (vz S.1) (w_sigma ..)
  have X := relfst (ok D) D E V
  have U := relsnd (ok D) D E V
  have H := via (relsigma (ok D) D E) (ret (wkM S.1 i) (w_sigma ..))
    (symM (eta D E V)) (l X U)
  rw [← w_sigma] at H
  obtain ⟨s,hs⟩ := H
  exact ⟨_,(rellam (ok d) S (slot S i) (same hs)).1⟩

section
variable (d : Y Γ A) (e : Y Γ B) (i : M Γ f (arr A B)) (j : M Γ g (arr B A))
    (l : M Γ h (roundTrip A B f g)) (u' : M Γ k (roundTrip B A g f))
include d e i j l u'

theorem correctT (n : M Γ b B) :
    M Γ (corrected A B f g h k b) (ident B (loopMap B A g f b) b) := by
  have X := evalT e d j n
  have Y' := evalT d e i X
  have Z := evalT e d j Y'
  have W := evalT d e i Z
  have R := point e d j i u' Y'
  have S := apRel d e i Z X (point d e i j l X)
  exact catRel e Y' Y' (catRel e Y' W (invRel e W Y' R) Y' S) n (point e d j i u' n)

theorem chosenBase (n : M Γ b B) :
    Base Γ A (fib A B f b) (ev B A g b) (corrected A B f g h k b) :=
  ⟨d,famT d e i n,evalT e d j n,ret (correctT d e i j l u' n) (famEval ..).symm⟩

theorem joinT (m : M Γ a A) (n : M Γ b B) (s : M Γ p (ident B (ev A B f a) b)) :
    Y Γ (joinType A B f g h k a b p) :=
  (chosenBase d e i j l u' n).targets m (ret s (famEval ..).symm)

theorem joinZero (m : M Γ a A) :
    Holds Γ (joinType A B f g h k a (ev A B f a) (refl B (ev A B f a))) := by
  have X := evalT d e i m
  have Y' := evalT e d j X
  have Z := evalT d e i Y'
  have H := point d e i j l m
  have Q := apRel d e i Y' m H
  have R := correctT d e i j l u' X
  have P := chosenBase d e i j l u' X
  have I := invRel e Z X Q
  have C := compatibilityThm d.1 e.1 i.1 j.1 l.1 u'.1 m.1
  have T' := trRel d P.fam Y' P.val m H
  rw [famEval] at T'
  have J := appendPath (idT e X X) T' (catRel e X Z I X R) (rf e X)
    (fiberTransport d.1 e.1 i.1 X.1 Y'.1 m.1 H.1 R.1)
    (appendPath (idT e X X) (catRel e X Z I X R) (catRel e X Z I X Q) (rf e X)
      (mapSecond e X Z X I R Q C) (leftInv e.1 Z.1 X.1 Q.1))
  obtain ⟨q,hq⟩ := J
  exact ⟨_,(P.joinRel m H (ret (rf e X) (famEval ..).symm)
    (ret (same hq) (by rw [famEval]))).1⟩

theorem joinAny (m : M Γ a A) (n : M Γ b B) (s : M Γ p (ident B (ev A B f a) b)) :
    Holds Γ (joinType A B f g h k a b p) := by
  have X := evalT d e i m
  have D := joinT (liftY e X d) (liftY e X e) (raiseF e X i) (raiseF e X j)
    (raiseH e X l) (raiseH e X u') (liftM e X m) (endpoint e X)
    (ret (edge e X) (by rw [upEv]))
  have R (t y : Expr) :
      inst (joinType (up 2 A) (up 2 B) (up 2 f) (up 2 g) (up 2 h) (up 2 k)
        (up 2 a) (var 1) (var 0)) [t,y] = joinType A B f g h k a y t := by
    unfold joinType chosen
    plug
  rw [← R p b]
  apply Jholds e X n s D
  rw [R]
  exact joinZero d e i j l u' m

theorem contractFiber (n : M Γ b B) : Holds Γ (isContr (fiberTy A B f b)) := by
  have P := chosenBase d e i j l u' n
  apply makeContr P.total P.start
  apply conePairs d P.fam P.start
  intro x y X Y'
  rw [w_fib,famEval] at Y'
  change Holds _ (ident _ (up 1 (chosen A B f g h k b)) _)
  rw [w_chosen,w_fib]
  exact joinAny (wk P.total.1 d) (wk P.total.1 e) (wkF P.total i) (wkF P.total j)
    (wkH P.total l) (wkH P.total u') X (wkM P.total.1 n) Y'
end

theorem fromInverseThm : fromInverse := by
  intro Γ A B f g d e i j l u
  obtain ⟨h,hl⟩ := l
  obtain ⟨k,hk⟩ := u
  have D := same d
  have E := same e
  have I := same i
  obtain ⟨t,ht⟩ := contractFiber (wk e D) (wk e E) (wkF E I) (wkF E (same j))
    (wkH E (same hl)) (wkH E (same hk)) (vz e)
  exact ⟨_,(rellam (ok D) E (overT D E I) (same ht)).1⟩

theorem pathsAt (A x y : Expr) : inst (paths A x) [y] = ident A x y := by plug
theorem endsAt (A x y : Expr) : inst (ends A x) [y] = ident A y x := by plug

theorem startBase (d : Y Γ A) (m : M Γ x A) :
    Base Γ A (paths A x) x (refl A x) :=
  ⟨d,slot d m,m,ret (rf d m) (pathsAt ..).symm⟩

theorem endBase (d : Y Γ A) (m : M Γ x A) :
    Base Γ A (ends A x) x (refl A x) :=
  ⟨d,idT (wk d.1 d) (vz d.1) (wkM d.1 m),m,ret (rf d m) (endsAt ..).symm⟩

theorem startPath (d : Y Γ A) (m : M Γ x A) (n : M Γ y A) (s : M Γ p (ident A x y)) :
    Holds Γ (ident (sigma A (paths A x)) (pair A (paths A x) x (refl A x))
      (pair A (paths A x) y p)) := by
  have P := startBase d m
  have D := (startBase (liftY d m d) (liftM d m m)).targets (endpoint d m)
    (ret (edge d m) (pathsAt ..).symm)
  unfold target line at D
  have H := Jholds d m n s D (by
    simp only [inst,subId,s_sigma,s_paths,s_pair,subrefl,sub2,subVar,env0,env1]
    exact ⟨_,(rf P.total P.start).1⟩)
  simp only [inst,subId,s_sigma,s_paths,s_pair,subrefl,sub2,subVar,env0,env1] at H
  exact H

/-- Here the fixed endpoint of the singleton varies in the J motive. -/
theorem endPath (d : Y Γ A) (m : M Γ x A) (n : M Γ y A) (s : M Γ p (ident A x y)) :
    Holds Γ (ident (sigma A (ends A y)) (pair A (ends A y) y (refl A y))
      (pair A (ends A y) x p)) := by
  have P := endBase d m
  have D := (endBase (liftY d m d) (endpoint d m)).targets (liftM d m m)
    (ret (edge d m) (endsAt ..).symm)
  unfold target line at D
  have H := Jholds d m n s D (by
    simp only [inst,subId,s_sigma,s_ends,s_pair,subrefl,sub2,subVar,env0,env1]
    exact ⟨_,(rf P.total P.start).1⟩)
  simp only [inst,subId,s_sigma,s_ends,s_pair,subrefl,sub2,subVar,env0,env1] at H
  exact H

theorem w_refl (A x : Expr) : up 1 (refl A x) = refl (up 1 A) (up 1 x) := rfl

theorem singletonsThm : singletons := by
  intro Γ A x d m
  have D := same d
  have X := same m
  have P := startBase D X
  have Q := endBase D X
  have L : Holds Γ (cone (sigma A (paths A x)) (pair A (paths A x) x (refl A x))) := by
    apply conePairs D P.fam P.start
    intro y p n s
    rw [w_paths,pathsAt] at s
    rw [w_pair,w_paths,w_refl]
    exact startPath (wk P.total.1 D) (wkM P.total.1 X) n s
  have R : Holds Γ (cone (sigma A (ends A x)) (pair A (ends A x) x (refl A x))) := by
    apply conePairs D Q.fam Q.start
    intro y p n s
    rw [w_ends,endsAt] at s
    rw [w_pair,w_ends,w_refl]
    exact endPath (wk Q.total.1 D) n (wkM Q.total.1 X) s
  exact ⟨L,R,makeContr P.total P.start L,makeContr Q.total Q.start R⟩

end PC2D1.FND04.TheoryT.D03_02
