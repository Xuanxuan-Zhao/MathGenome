import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.WeakFunext

namespace PC2D1.FND04.TheoryT.D03_03
open Expr Syntax Judgment LiftT C04_01 C04_02 PathOps D03_01 D03_02 IdToEquiv WeakFunext
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {Γ : Ctx} {A B C a b f g h x y u v p t z : Expr}

-- Normalize the contraction at the chosen left endpoint.
def radial (A x y h : Expr) :=
  let c := fst A (contractions A) h
  let s := snd A (contractions A) h
  cat A x c y (inv A c x (app A (paths A c) s x)) (app A (paths A c) s y)

theorem sRad (σ : Nat → Expr) (A x y h : Expr) :
    subst σ (radial A x y h) = radial (subst σ A) (subst σ x) (subst σ y) (subst σ h) := by
  simp only [radial,subcat,subinv,subapp,s_paths,s_fst,s_snd,s_contractions]

theorem radT (d : Y Γ A) (i : M Γ x A) (j : M Γ y A) (l : M Γ h (isContr A)) :
    M Γ (radial A x y h) (ident A x y) := by
  have c := D03_02.center d l
  have r {z} (m : M Γ z A) := runCone d c (witness d l) m
  exact catRel d i c (invRel d c i (r i)) j (r j)

theorem radUnique (d : Y Γ A) (i : M Γ x A) (j : M Γ y A) (l : M Γ h (isContr A))
    (m : M Γ p (ident A x y)) :
    Holds Γ (ident (ident A x y) (radial A x y h) p) := by
  have D := liftY d i d
  have I := liftM d i i
  have J := endpoint d i
  have L := liftM d i l
  rw [upMore 1 (isContr A),w_isContr,w_isContr,← upMore] at L
  have R := Jholds d i j m (idT (idT D I J) (radT D I J L) (edge d i))
  simp only [inst,subId,sRad,sub2,subVar,env0,env1] at R
  have c := D03_02.center d l
  exact R (leftInv d.1 c.1 i.1 (runCone d c (witness d l) i).1)

theorem pathContr (d : Y Γ A) (i : M Γ x A) (j : M Γ y A) (l : Holds Γ (isContr A)) :
    Holds Γ (isContr (ident A x y)) := by
  obtain ⟨h,H⟩ := l
  have P := idT d i j
  have r := radT d i j (same H)
  apply makeContr P r
  apply WeakFunext.bind P (slot P r)
  rw [← shiftVar (radial ..),sRad,shiftVar,shiftVar,shiftVar,shiftVar,upId]
  exact radUnique (wk P.1 d) (wkM P.1 i) (wkM P.1 j)
    (ret (wkM P.1 (same H)) (w_isContr _)) (ret (vz P.1) (upId ..))

theorem codeContr (d : Base Γ A B x u) (i : M Γ y A) (j : M Γ t (inst B [y]))
    (l : Holds Γ (isContr (sigma A B))) : Holds Γ (isContr (code A B x u y t)) := by
  obtain ⟨r,s,R,S,_,K,_⟩ := pairPathsThm d.tyA.1 d.fam.1 d.pt.1 d.val.1 i.1 j.1
  have w := relpair (ok d.tyA) d.tyA d.fam i j
  exact retractThm (d.codes i j).1 (idT d.total d.start w).1 S R K
    (pathContr d.total d.start w l)

def fam (A B f : Expr) := pointwise (up 1 A) (under 1 1 B) (up 1 f) (var 0)
def E (A B f : Expr) := sigma (pi A B) (fam A B f)
def S (A B f : Expr) := sigma B (paths B (value A B f))
def W (A B f : Expr) := pi A (S A B f)

theorem sFam' (σ : Nat → Expr) (A B f : Expr) :
    subst (liftSub σ) (fam A B f) = fam (subst σ A) (subst (liftSub σ) B) (subst σ f) := by
  simp only [fam,sPoint,comm01,comm11,subVar,liftZero]
theorem wFam' (A B f : Expr) :
    under 1 1 (fam A B f) = fam (up 1 A) (under 1 1 B) (up 1 f) := by
  simpa only [shiftVar,shiftB] using sFam' (fun i => var (i+1)) A B f
theorem iFam (A B f g : Expr) : inst (fam A B f) [g] = pointwise A B f g := by
  simp only [inst,fam,sPoint,dropOne,dropB,subVar,env0]
theorem sS (σ : Nat → Expr) (A B f : Expr) :
    subst (liftSub σ) (S A B f) = S (subst σ A) (subst (liftSub σ) B) (subst σ f) := by
  simp only [S,s_sigma,s_paths,sValue]
theorem wS (A B f : Expr) :
    under 1 1 (S A B f) = S (up 1 A) (under 1 1 B) (up 1 f) := by
  simpa only [shiftVar,shiftB] using sS (fun i => var (i+1)) A B f

theorem wHapply (A B f g : Expr) :
    up 1 (happly A B f g) = happly (up 1 A) (under 1 1 B) (up 1 f) (up 1 g) := by
  rw [← shiftVar]
  simp only [happly,s_lam,subId,spi,comm01,sPoint,sEvaluate,comm11,subVar,liftZero,shiftVar,shiftB]

section
variable (d : Y Γ A) (k : Y (A :: Γ) B) (i : M Γ f (pi A B))
include d k i
theorem famY' : Y (pi A B :: Γ) (fam A B f) := by
  have D := product d k
  exact pointT (wk D.1 d) (wkB D.1 k) (wkM D.1 i) (vz D.1)

theorem fiberContr (j : M Γ g (pi A B)) (m : M Γ t (pointwise A B f g))
    (l : Holds Γ (isContr (E A B f))) :
    Holds Γ (isContr (fiberTy (ident (pi A B) f g) (pointwise A B f g) (happly A B f g) t)) := by
  have D := product d k
  have P := idT D i j
  have X := pointT d k i j
  have H : Base Γ (pi A B) (fam A B f) f (pointRefl A B f) :=
    ⟨D,famY' d k i,i,ret (pointReflT d k i) (iFam ..).symm⟩
  obtain ⟨z,Z⟩ := codeContr H j (ret m (iFam ..).symm) l
  have L := happlyBeta (wk P.1 d) (wkB P.1 k) (wkM P.1 i) (wkM P.1 j) (ret (vz P.1) (upId ..))
  have V : Tm (ident (pi A B) f g :: Γ)
      (ev (up 1 (ident (pi A B) f g)) (up 1 (pointwise A B f g)) (up 1 (happly A B f g)) (var 0))
      (tr (up 1 (pi A B)) (under 1 1 (fam A B f)) (up 1 f) (up 1 g) (var 0) (up 1 (pointRefl A B f)))
      (up 1 (pointwise A B f g)) := by
    rw [wHapply,wPoint,upId,upPi,wFam',← shiftVar (pointRefl ..),sPointRefl,shiftVar,shiftB,shiftVar]
    unfold tr fam
    rw [wPoint,← upMore,← underMore,← upMore]
    exact L
  have F := relident (ok (wk P.1 X)) (wk P.1 X) V (wkM P.1 m)
  unfold code fiber at Z
  rw [iFam] at Z
  exact ⟨z,backTm (contrR (relsigma (ok D) P F)) Z⟩
end

theorem vRel (d : Y Γ A) (k : Y (A :: Γ) B) (l : Tm Γ f g (pi A B)) :
    Tm (A :: Γ) (value A B f) (value A B g) B :=
  ret (relapp (ok k) (wk d.1 d) (wkB d.1 k) (ret (wkM d.1 l) (upPi ..)) (vz d.1)) (etaTy _)

theorem vBeta (d : Y Γ A) (k : Y (A :: Γ) B) (l : M (A :: Γ) t B) :
    Tm (A :: Γ) (value A B (lam A B t)) t B := by
  have w := liftRel (weaken (ok d) d.1 [A]) l
  simp only [telescope,List.cons_append,List.nil_append,List.length_nil,
    List.length_cons,shiftUnder,Option.map] at w
  have R := depBeta (wk d.1 d) (wkB d.1 k) w (vz d.1)
  rw [etaTy,etaTy] at R
  exact R

def left (A B f z : Expr) := fst B (paths B (value A B f)) (value A (S A B f) z)
def right (A B f z : Expr) := snd B (paths B (value A B f)) (value A (S A B f) z)
def split (A B f z : Expr) :=
  pair (pi A B) (fam A B f) (lam A B (left A B f z))
    (lam A (ident B (value A B f) (left A B f z)) (right A B f z))

theorem sSplit (σ : Nat → Expr) (A B f z : Expr) :
    subst σ (split A B f z) = split (subst σ A) (subst (liftSub σ) B) (subst σ f) (subst σ z) := by
  simp only [split,s_pair,spi,sFam',s_lam,left,right,s_fst,s_snd,s_paths,sValue,sS,subId]

theorem wSplit (A B f z : Expr) :
    up 1 (split A B f z) = split (up 1 A) (under 1 1 B) (up 1 f) (up 1 z) := by
  simpa only [shiftVar,shiftB] using sSplit (fun i => var (i+1)) A B f z

theorem iPaths (B x y : Expr) : inst (paths B x) [y] = ident B x y := by
  simp only [inst,paths,subId,dropOne,subVar,env0]

section
variable (d : Y Γ A) (k : Y (A :: Γ) B) (i : M Γ f (pi A B))
include d k i
theorem sty : Y (A :: Γ) (S A B f) := total k (slot k (valueT d k i))
theorem wty : Y Γ (W A B f) := product d (sty d k i)
theorem ety : Y Γ (E A B f) := total (product d k) (famY' d k i)

theorem splitT (m : M Γ z (W A B f)) : M Γ (split A B f z) (E A B f) := by
  have F := valueT d k i
  have P := slot k F
  have V := valueT d (sty d k i) m
  have L := relfst (ok k) k P V
  have R := ret (relsnd (ok k) k P V) (iPaths ..)
  have I := idT k F L
  have H := relpi (ok d) d (relident (ok k) k F (symM (vBeta d k L)))
  exact relpair (ok d) (product d k) (famY' d k i) (rellam (ok d) d k L)
    (ret (changeM H (rellam (ok d) d I R)) (iFam ..).symm)
end

theorem wE (A B f : Expr) : up 1 (E A B f) = E (up 1 A) (under 1 1 B) (up 1 f) := by
  rw [E,w_sigma,wFam',upPi]; rfl
theorem wW (A B f : Expr) : up 1 (W A B f) = W (up 1 A) (under 1 1 B) (up 1 f) := by
  rw [W,upPi,wS]; rfl

section
variable (d : Y Γ A) (k : Y (A :: Γ) B) (i : M Γ f (pi A B))
include d k i
-- Pair pointwise. Both projections recover the original sections by eta.
theorem preimage (j : M Γ g (pi A B)) (m : M Γ t (pointwise A B f g)) :
    ∃ z, M Γ z (W A B f) ∧
      Tm Γ (pair (pi A B) (fam A B f) g t) (split A B f z) (E A B f) := by
  have F := valueT d k i
  have G := valueT d k j
  have P := slot k F
  have I := idT k F G
  have T' := valueT d I m
  have U := ret T' (iPaths ..).symm
  have Q := relpair (ok k) k P G U
  have V := symM (vBeta d (sty d k i) Q)
  have L := chain (symM (D03_01.first k P G U)) (relfst (ok k) k P V)
  have R := ret (chain (symM (second k P G U)) (changeM (sub P (D03_01.first k P G U))
    (relsnd (ok k) k P V))) (iPaths ..)
  have X := chain (symM (funEta d k j)) (rellam (ok d) d k L)
  have Z := chain (symM (funEta d I m)) (rellam (ok d) d (relident (ok k) k F L) R)
  exact ⟨_,rellam (ok d) d (sty d k i) Q,
    relpair (ok d) (product d k) (famY' d k i) X (ret Z (iFam ..).symm)⟩

theorem splitPath (l : M Γ h (isContr (W A B f))) (j : M Γ g (pi A B))
    (m : M Γ t (pointwise A B f g)) :
    Holds Γ (ident (E A B f) (split A B f (fst (W A B f) (contractions (W A B f)) h))
      (pair (pi A B) (fam A B f) g t)) := by
  obtain ⟨z,Z,R⟩ := preimage d k i j m
  have D := wty d k i
  have C := D03_02.center D l
  have Q := splitT (wk D.1 d) (wkB D.1 k) (wkM D.1 i) (ret (vz D.1) (wW ..))
  have H := mapBody D (ety d k i) (ret Q (wE ..).symm) C Z
    ⟨_,(runCone D C (witness D l) Z).1⟩
  simp only [inst,sSplit,dropOne,dropB,subVar,env0] at H
  exact via (ety d k i) (splitT d k i C) R H

theorem retractE (l : Holds Γ (isContr (W A B f))) : Holds Γ (isContr (E A B f)) := by
  obtain ⟨h,H⟩ := l
  have D := ety d k i
  have C := splitT d k i (D03_02.center (wty d k i) (same H))
  apply makeContr D C
  apply conePairs (product d k) (famY' d k i) C
  intro g t j m
  rw [wFam',iFam] at m
  rw [upPi,wFam',wSplit,← shiftVar (fst ..),s_fst,s_contractions,shiftVar,shiftVar,wW]
  have L := wkM D.1 (same H)
  rw [w_isContr,wW] at L
  exact splitPath (wk D.1 d) (wkB D.1 k) (wkM D.1 i) L j m
end

theorem smallSingleton (j : M Γ b univ) (m : M Γ x (el b)) :
    ∃ c, M Γ c univ ∧ Ty Γ (el c) (sigma (el b) (paths (el b) x)) := by
  have D := decoded j
  have J : M (el b :: Γ) (up 1 b) univ := wkM D.1 j
  have X := wkM D.1 m
  have V := vz D.1
  have P := relcId (ok (decoded J)) J X V
  have I := computation (.cId (up 1 b) (up 1 x) (var 0)) (ok (decoded J))
    (Fin.cases J.1 (Fin.cases X.1 (Fin.cases V.1 (fun r => Fin.elim0 r))))
  have R := computation (.cSigma b (cId (up 1 b) (up 1 x) (var 0))) (ok D)
    (Fin.cases j.1 (Fin.cases P.1 (fun r => Fin.elim0 r)))
  have Q := relsigma (ok D) D I
  obtain ⟨r⟩ := R.2.2
  obtain ⟨q⟩ := Q.2.2
  exact ⟨_,relcSigma (ok D) j P, R.1,Q.2.1,⟨.transitive r q⟩⟩

theorem totalContr (H : M Γ u univalence) (r : M Γ a univ)
    (s : M (el a :: Γ) b univ) (i : M Γ f (pi (el a) (el b))) :
    Holds Γ (isContr (E (el a) (el b) f)) := by
  have d := decoded r
  have k := decoded s
  have V := valueT d k i
  obtain ⟨c,C,R⟩ := smallSingleton s V
  obtain ⟨z,Z⟩ := (singletonsThm k.1 V.1).2.2.1
  obtain ⟨w,L⟩ := products H.1 r.1 C.1 ⟨z,backTm (contrR R) Z⟩
  exact retractE d k i ⟨w,castTm (contrR (relpi (ok d) d R)) L⟩

theorem funext : Expected.funext := by
  intro Γ u a b f g H r s m n
  have d := decoded (same r)
  have k := decoded (same s)
  have i := same m
  have j := same n
  have D := product d k
  have P := idT D i j
  have X := pointT d k i j
  have F := happlyT d k i j
  have L := totalContr (same H) (same r) (same s) i
  obtain ⟨z,Z⟩ := L
  have R := wkM X.1 (same Z)
  rw [w_isContr,wE] at R
  apply WeakFunext.bind X (contrT (fibT (wk X.1 P) (wk X.1 X) (wkF X F) (vz X.1)))
  rw [wHapply,wPoint,upId,upPi]
  exact fiberContr (wk X.1 d) (wkB X.1 k) (wkM X.1 i) (wkM X.1 j)
    (ret (vz X.1) (wPoint ..)) ⟨_,R.1⟩

end PC2D1.FND04.TheoryT.D03_03
