import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LoopDecode

namespace PC2D1.FND04.TheoryT.D03_07
open Expr Syntax Judgment PathOps IntSet CircleRules D03_06 LoopDecode LiftT C04_01
open IdToEquiv (univalence codePath)
open Classical (choice)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {R : Rules} {Γ : Ctx} {A B x y z t u v w n m p q f c d : Expr}

local macro "args![" xs:term,* "]" : term => do
  let mut r ← `(fun j => Fin.elim0 j)
  for x in xs.getElems.reverse do
    r ← `(Fin.cases $x $r)
  return r

def act (c p m : Expr) := tr S (family c) b b p m
def rule (c n : Expr) := ident Z (act c loop n) (next n)
def allRule (c : Expr) := pi src (rule (up 1 c) (var 0))

structure Cover (R : Rules) (Γ : Ctx) (c : Expr) : Prop where
  fn : Term R Γ c (arr S univ)
  eq : EqT R Γ (fiber c b) Z
  law : Inh R Γ (allRule c)

theorem subAct (σ : Nat → Expr) (c p m : Expr) :
    subst σ (act c p m) = act (subst σ c) (subst σ p) (subst σ m) := by
  rw [act,subtr,subFam]; rfl
theorem subRule (σ : Nat → Expr) (c n : Expr) :
    subst σ (rule c n) = rule (subst σ c) (subst σ n) := by
  rw [rule,subId,subAct,next,subEv]; rfl

theorem Cover.wk (h : Cover R Γ c) (g : Context R Γ) (a : Typ R Γ A) :
    Cover R (A :: Γ) (up 1 c) := by
  have e := g.weakEq a h.eq
  rw [upF] at e
  obtain ⟨_,k⟩ := h.law
  have s := g.wm a k
  rw [← shiftVar (allRule c),allRule,D03_02.spi,subRule,comm01,shiftVar c] at s
  exact ⟨g.wm a h.fn,e,_,s⟩
theorem move (g : Context R Γ) (h : Cover R Γ c) (i : Term R Γ p loops)
    (j : Term R Γ m Z) : Term R Γ (act c p m) Z :=
  cv (moveF g h.fn (basePt g) (basePt g) i (cv j (rev h.eq))) h.eq
theorem ruleTy (g : Context R Γ) (h : Term R Γ c (arr S univ)) (e : EqT R Γ (fiber c b) Z)
    (j : Term R Γ n Z) : Typ R Γ (rule c n) :=
  g.ids (zz g) (cv (moveF g h (basePt g) (basePt g) (ell g) (cv j (rev e))) e) (nextT g j)
theorem mono (g : Context R Γ) (h : Cover R Γ c) : Monodromy R Γ c := by
  intro n j
  have a := elTy g (zData g).1
  have G := g.ext a
  have H := h.wk g a
  have l := ruleTy G H.fn H.eq (n := var 0) (cv (g.vz a) (closedEq G))
  obtain ⟨w,k⟩ := h.law
  have r := g.form (.app src (rule (up 1 c) (var 0)) w n) args![a,l,k,cv j (rev (closedEq g))]
  simp only [inst,subRule,D03_01.dropOne,subVar,env0] at r
  exact ⟨_,r⟩

section
open C04_02
theorem compose (g : Context R Γ) (h : Cover R Γ c) (i : Term R Γ p loops)
    (j : Term R Γ q loops) (k : Term R Γ m Z) :
    Inh R Γ (ident Z (act c (append p q) m) (act c q (act c p m))) := by
  have U := reluniv (Γ := []) ⟨.empty⟩
  have a := IdToEquiv.decoded (vz U.1)
  have F := IdToEquiv.arrow a (reluniv (ok a))
  have X := wk F.1 a
  have L := idT (wk X.1 X) (vz X.1) (vz X.1)
  have Q := wk L.1 L
  have v := nextValid Q
  have A0 := IdToEquiv.decoded (getVar v 4 univ rfl)
  have C := getVar v 3 (arr (el (var 0)) univ) rfl
  have I := getVar v 2 (el (var 1)) rfl
  have N := IdToEquiv.decoded (evalT A0 (reluniv v) C I)
  have V := nextValid N
  have W := IdToEquiv.decoded (getVar V 5 univ rfl)
  have J := getVar V 3 (el (var 1)) rfl
  have E := getVar V 2 (ident (el (var 2)) (var 0) (var 0)) rfl
  have K := getVar V 1 (ident (el (var 3)) (var 1) (var 1)) rfl
  have H := getVar V 4 (arr (el (var 0)) univ) rfl
  have D := pullTy W H
  have M0 := D03_01.ret (vz N.1) (atPull (el (var 5)) (var 4) (var 3)).symm
  have s : Fits R [el (ev (el (var 4)) univ (var 3) (var 2)),
      ident (el (var 3)) (var 1) (var 1),ident (el (var 2)) (var 0) (var 0),
      el (var 1),arr (el (var 0)) univ,univ] Γ (env 0 [m,q,p,b,c,CircleRules.code]) :=
    args![cv k (rev h.eq),j,i,basePt g,h.fn,(gen g).1]
  have r := trCat W.1 D.1 J.1 J.1 J.1 E.1 K.1 M0.1
  rw [atPull] at r
  exact changeId g (fTy g h.fn (basePt g)) (zz g) h.eq
    (cv (move g h (appT g i j) k) (rev h.eq))
    (cv (move g h j (move g h i k)) (rev h.eq)) (specializeH g V s r)
end

theorem viaEq (g : Context R Γ) (a : Typ R Γ A) (i : Term R Γ x A)
    (j : Term R Γ y A) (k : Term R Γ z A) (l : Term R Γ w A)
    (e : EqM R Γ x z A) (r : EqM R Γ y w A) (s : Inh R Γ (ident A x y)) :
    Inh R Γ (ident A z w) := by
  obtain ⟨_,v⟩ := s
  exact ⟨_,cv v (g.idEq a i j k l e r)⟩

theorem actEq (g : Context R Γ) (h : Cover R Γ c) (i : Term R Γ p loops)
    (j : Term R Γ q loops) (e : EqM R Γ p q loops) (k : Term R Γ m Z) :
    EqM R Γ (act c p m) (act c q m) Z := by
  have t := move (g.ext (ltTy g)) (h.wk g (ltTy g)) (p := var 0) (g.vz (ltTy g)) (g.wm (ltTy g) k)
  have r := g.replaceM (ltTy g) i j e t
  simp only [inst,subAct,D03_01.dropOne,subVar,env0] at r
  exact r


def dir (s : Bool) := if s then backward else forward
def edgeZ (s : Bool) := if s then backwards else loop
def tag (s : Bool) (n : Expr) := if s then neg n else pos n
def stepZ (s : Bool) (m : Expr) := ev Z Z (dir s) m
def startZ (s : Bool) (m : Expr) := if s then stepZ true m else m
def iter (s : Bool) (m n : Expr) := iterateZ (dir s) (startZ s m) n

variable (s : Bool)
theorem dirT (g : Context R Γ) : Term R Γ (dir s) (arr Z Z) := by
  cases s
  · exact (zData g).2.2.1
  · exact (zData g).2.2.2
theorem edgeZT (g : Context R Γ) : Term R Γ (edgeZ s) loops := by
  cases s
  · exact ell g
  · exact bt g
theorem tagT (g : Context R Γ) (i : Term R Γ n nat) : Term R Γ (tag s n) Z := by
  cases s
  · exact pt g i
  · exact mt g i
theorem stepT (g : Context R Γ) (i : Term R Γ m Z) : Term R Γ (stepZ s m) Z :=
  g.eval (zz g) (zz g) (dirT s g) i
theorem stepEq (g : Context R Γ) (i : Term R Γ m Z) (j : Term R Γ n Z)
    (r : EqM R Γ m n Z) : EqM R Γ (stepZ s m) (stepZ s n) Z :=
  g.appEq (zz g) (zz g) (zz g) (zz g) (dirT s g) (dirT s g) i j r (same (zz g))
    (same (zz (g.ext (zz g)))) (same (dirT s g))
theorem iterRules (g : Context R Γ) (k : Term R Γ m Z) (i : Term R Γ n nat) :
    Term R Γ (iter s m n) Z ∧ EqM R Γ (iter s m zero) (startZ s m) Z ∧
    EqM R Γ (iter s m (succ n)) (stepZ s (iter s m n)) Z := by
  have a := g.ext (nn g)
  have d := stepT s (a.ext (zz a)) (m := var 0) (a.vz (zz a))
  have z : Term R Γ (startZ s m) Z := by
    cases s
    · exact k
    · exact stepT true g k
  refine ⟨g.form (.natRec Z (startZ s m) (stepZ s (var 0)) n) args![zz a,z,d,i],
    compute g (.atZero Z (startZ s m) (stepZ s (var 0))) args![zz a,z,d],?_⟩
  have e := compute g (.atSucc Z (startZ s m) (stepZ s (var 0)) n) args![zz a,z,d,i]
  cases s <;> exact e

theorem plusT (g : Context R Γ) (k : Term R Γ m Z) (j : Term R Γ n Z) :
    Term R Γ (plusZ m n) Z := by
  have a := g.ext (nn g)
  have i : Term R _ (var 0) nat := g.vz (nn g)
  exact g.form (.cases nat nat Z (iter false (up 1 m) (var 0)) (iter true (up 1 m) (var 0)) n)
    args![nn g,nn g,zz (g.ext (zz g)),(iterRules false a (g.wm (nn g) k) i).1,
      (iterRules true a (g.wm (nn g) k) i).1,j]

theorem plusBranch (g : Context R Γ) (k : Term R Γ m Z) (j : Term R Γ n nat) :
    EqM R Γ (plusZ m (tag s n)) (iter s m n) Z := by
  have a := g.ext (nn g)
  have i : Term R _ (var 0) nat := g.vz (nn g)
  have l := (iterRules false a (g.wm (nn g) k) i).1
  have r := (iterRules true a (g.wm (nn g) k) i).1
  have e : EqM R Γ (plusZ m (tag s n)) (inst (iter s (up 1 m) (var 0)) [n]) Z := by
    cases s
    · exact compute g (.left nat nat Z _ _ n) args![nn g,nn g,zz (g.ext (zz g)),l,r,j]
    · exact compute g (.right nat nat Z _ _ n) args![nn g,nn g,zz (g.ext (zz g)),l,r,j]
  have h : inst (iter s (up 1 m) (var 0)) [n] = iter s m n := by
    cases s <;> simp only [inst,iter,iterateZ,startZ,stepZ,natRec,ev,app,subst,envUp,envNil,upZero,
      Bool.false_eq_true,ite_false,ite_true] <;> rfl
  rwa [h] at e

theorem tagRules (g : Context R Γ) (i : Term R Γ n nat) :
    EqM R Γ (stepZ true (pos zero)) (neg zero) Z ∧
    EqM R Γ (stepZ s (tag s n)) (tag s (succ n)) Z := by
  have v := nextValid (C04_02.relnat (Γ := []) ⟨.empty⟩)
  have K : Fits R [nat] Γ (env 0 [n]) := args![i]
  obtain ⟨_,_,_,a,h⟩ := maps v
  obtain ⟨_,_,l,_,r,_⟩ := h (n := var 0) ⟨.lookup (i := 0) (A := nat) (choice v) rfl⟩
  refine ⟨spEq g v K a,?_⟩
  cases s
  · exact spEq g v K l
  · exact spEq g v K r

variable (full : Bool)
def initial (full : Bool) (m : Expr) := if full then m else pos zero
def resultZ (full : Bool) (m n : Expr) := if full then plusZ m n else n
theorem initT (g : Context R Γ) (k : Term R Γ m Z) : Term R Γ (initial full m) Z := by
  cases full
  · exact pt g (zt g)
  · exact k
theorem resT (g : Context R Γ) (k : Term R Γ m Z) (i : Term R Γ n Z) :
    Term R Γ (resultZ full m n) Z := by
  cases full
  · exact i
  · exact plusT g k i
theorem resRules (g : Context R Γ) (k : Term R Γ m Z) (i : Term R Γ n nat) :
    EqM R Γ (resultZ full m (tag s zero)) (startZ s (initial full m)) Z ∧
    EqM R Γ (resultZ full m (tag s (succ n))) (stepZ s (resultZ full m (tag s n))) Z := by
  cases full
  · refine ⟨?_,rev (tagRules s g i).2⟩
    cases s
    · exact same (pt g (zt g))
    · exact rev (tagRules true g i).1
  · exact ⟨trans (plusBranch s g k (zt g)) (iterRules s g k i).2.1,
      trans (plusBranch s g k (sn g i)) (trans (iterRules s g k i).2.2
        (rev (stepEq s g (plusT g k (tagT s g i)) (iterRules s g k i).1 (plusBranch s g k i))))⟩


/-- The same signed induction proves the base homotopy (false) and
translation starting from an arbitrary integer (true). -/
def lawZ (full : Bool) (c m n : Expr) :=
  ident Z (act c (power n) (initial full m)) (resultZ full m n)
theorem lawTy (g : Context R Γ) (h : Cover R Γ c) (k : Term R Γ m Z) (i : Term R Γ n Z) :
    Typ R Γ (lawZ full c m n) :=
  g.ids (zz g) (move g h (powT g i) (initT full g k)) (resT full g k i)

theorem baseLaw (g : Context R Γ) (h : Cover R Γ c) (k : Term R Γ m Z) :
    Inh R Γ (lawZ full c m (tag s zero)) := by
  have a := initT full g k
  have i := tagT s g (zt g)
  have j := move g h (powT g i) a
  have l := resT full g k i
  have r := (resRules s full g k (zt g)).1
  cases s
  · have e := moveBeta g (famTy g h.fn) (basePt g) (u := initial full m)
      (by rw [atFam]; exact cv a (rev h.eq))
    rw [atFam] at e
    have v : EqM R Γ (act c (refl S b) (initial full m)) (initial full m) Z :=
      ⟨.convertEq (choice e) (choice h.eq)⟩
    exact ⟨_,g.witness (zz g) j l (trans (actEq g h (powT g i) (rt g) (pzero g) a)
      (trans v (rev r)))⟩
  · exact viaEq g (zz g) (move g h (bt g) a) (stepT true g a) j l
      (rev (actEq g h (powT g i) (bt g) (mzero g) a)) (rev r)
      (reverseLaw g h.fn h.eq (fun m => mono g h m) a)

theorem stepLaw (g : Context R Γ) (h : Cover R Γ c) (k : Term R Γ m Z)
    (i : Term R Γ n nat) (ih : Inh R Γ (lawZ full c m (tag s n))) :
    Inh R Γ (lawZ full c m (tag s (succ n))) := by
  have a := initT full g k
  have j := tagT s g i
  have l := tagT s g (sn g i)
  have r := edgeZT s g
  have t := move g h (powT g j) a
  have v := resT full g k j
  have u0 := appT g (powT g j) r
  have e : EqM R Γ (power (tag s (succ n))) (append (power (tag s n)) (edgeZ s)) loops := by
    cases s
    · exact (steps g i).1
    · exact (steps g i).2
  have u1 : Inh R Γ (ident Z (act c (edgeZ s) (act c (power (tag s n)) (initial full m)))
      (stepZ s (act c (power (tag s n)) (initial full m)))) := by
    cases s
    · exact mono g h t
    · exact reverseLaw g h.fn h.eq (fun m => mono g h m) t
  obtain ⟨_,w0⟩ := ih
  exact viaEq g (zz g) (move g h u0 a) (stepT s g v) (move g h (powT g l) a)
    (resT full g k l) (rev (actEq g h (powT g l) u0 e a)) (rev (resRules s full g k i).2)
    (concatH g (zz g) (move g h u0 a) (move g h r t) (stepT s g v)
      (compose g h (powT g j) r a) (concatH g (zz g) (move g h r t) (stepT s g t)
        (stepT s g v) u1 ⟨_,g.actT (zz g) t (zz g) (dirT s g) v w0⟩))

theorem subPlus (σ : Nat → Expr) (m n : Expr) :
    subst σ (plusZ m n) = plusZ (subst σ m) (subst σ n) := by
  simp only [plusZ,cases,iterateZ,natRec,ev,app,subst,comm01]
  rfl
theorem subLaw (σ : Nat → Expr) (c m n : Expr) :
    subst σ (lawZ full c m n) = lawZ full (subst σ c) (subst σ m) (subst σ n) := by
  cases full <;> simp only [lawZ,subId,subAct,power,subEv,initial,resultZ,
    Bool.false_eq_true,ite_false,ite_true,subPlus] <;> rfl
theorem subTag (σ : Nat → Expr) (n : Expr) : subst σ (tag s n) = tag s (subst σ n) := by
  cases s <;> rfl
theorem branchLaw (g : Context R Γ) (h : Cover R Γ c) (k : Term R Γ m Z)
    (i : Term R Γ n nat) : Inh R Γ (lawZ full c m (tag s n)) := by
  let D := lawZ full (up 1 c) (up 1 m) (tag s (var 0))
  have G := g.ext (nn g)
  have H := h.wk g (nn g)
  have M := g.wm (nn g) k
  have N : Term R _ (var 0) nat := g.vz (nn g)
  have a : Typ R _ D := lawTy full G H M (tagT s G N)
  have ih := G.vz a
  unfold D at ih
  rw [← shiftVar (lawZ ..),subLaw,subTag,shiftVar,shiftVar] at ih
  have J : Term R _ (var 1) nat := G.wm a N
  obtain ⟨z,j⟩ := baseLaw s full g h k
  obtain ⟨w,l⟩ := stepLaw s full (G.ext a) (H.wk G a) (G.wm a M) J ⟨_,by
    exact ih⟩
  have a0 : inst D [zero] = lawZ full c m (tag s zero) := by
    simp only [D,inst,subLaw,subTag,D03_01.dropOne,subVar,env0]
  have a1 : atNew 2 D (succ (var 1)) =
      lawZ full (up 1 (up 1 c)) (up 1 (up 1 m)) (tag s (succ (var 1))) := by
    simp only [D,atNew,subLaw,subTag,envUp,envNil,subVar,← upMore]; rfl
  have r := g.form (.natRec D z w n) args![a,show Term R Γ z (inst D [zero]) by rwa [a0],
    show Term R _ w (atNew 2 D (succ (var 1))) by rwa [a1],i]
  simp only [D,inst,subLaw,subTag,D03_01.dropOne,subVar,env0] at r
  exact ⟨_,r⟩

theorem signedLaw (g : Context R Γ) (h : Cover R Γ c) (k : Term R Γ m Z)
    (i : Term R Γ n Z) : Inh R Γ (lawZ full c m n) := by
  let D := lawZ full (up 1 c) (up 1 m) (var 0)
  have a : Typ R _ D := lawTy full (g.ext (zz g)) (h.wk g (zz g)) (g.wm (zz g) k)
    (n := var 0) (g.vz (zz g))
  have br (s : Bool) : Inh R (nat :: Γ) (atNew 1 D (tag s (var 0))) := by
    simp only [atNew,D,subLaw,envUp,envNil,subVar]
    exact branchLaw s full (g.ext (nn g)) (h.wk g (nn g)) (g.wm (nn g) k)
      (n := var 0) (g.vz (nn g))
  obtain ⟨l,j⟩ := br false
  obtain ⟨r,t⟩ := br true
  have e := g.form (.cases nat nat D l r n) args![nn g,nn g,a,j,t,i]
  simp only [inst,D,subLaw,D03_01.dropOne,subVar,env0] at e
  exact ⟨_,e⟩


structure Decode (R : Rules) (Γ : Ctx) (c d : Expr) : Prop extends Cover R Γ c where
  sec : Term R Γ d (pi S (motive c))
  atB : EqM R Γ (app S (motive c) d b) L (arr (fiber c b) loops)

theorem wkEq (g : Context R Γ) (a : Typ R Γ A) (e : EqM R Γ x y B) :
    EqM R (A :: Γ) (up 1 x) (up 1 y) (up 1 B) := by
  let σ := fun i => var (i+1)
  have v := (g.ext a).ok
  have l : ∀ i : Fin Γ.length,
      Provable R (tm (A :: Γ) (σ i.val) (subst σ (up (i.val+1) Γ[i]))) := by
    intro i
    unfold σ
    rw [shiftVar,← upMore]
    exact ⟨.lookup (choice v) (by simp)⟩
  have t := add g.inc (.reindexEq Γ (A :: Γ) σ x y (some B))
    (Fin.cases g.ok (Fin.cases v (Fin.cases e (by
      intro n
      simp only [List.cons_append,List.nil_append,LiftT.getElem_fin,Fin.val_succ,List.getElem_cons_succ,List.getElem_map]
      apply l))))
  change EqM R _ (subst σ x) (subst σ y) (subst σ B) at t
  simpa only [σ,shiftVar] using t

theorem Decode.lift (h : Decode R Γ c d) (g : Context R Γ) (a : Typ R Γ A) :
    Decode R (A :: Γ) (up 1 c) (up 1 d) := by
  have j := g.wm a h.sec
  rw [upPi,upM] at j
  have k := wkEq g a h.atB
  rw [← shiftVar (app ..),subapp,subMot,shiftVar c,shiftVar d,upArrN,upF] at k
  exact ⟨h.toCover.wk g a,j,k⟩

theorem atPower (g : Context R Γ) (h : Decode R Γ c d) (k : Term R Γ n Z) :
    EqM R Γ (value c d b n) (power n) loops := by
  have a := fTy g h.fn (basePt g)
  have i := cv k (rev h.eq)
  exact g.appEq a (ltTy g) (zz g) (ltTy g) (sectionT g h.fn h.sec (basePt g))
    (funL g) i k (same i) h.eq (same (ltTy (g.ext a))) h.atB

theorem actPath (g : Context R Γ) (h : Cover R Γ c) (i : Term R Γ p loops)
    (j : Term R Γ q loops) (r : Inh R Γ (ident loops p q)) (k : Term R Γ m Z) :
    Inh R Γ (ident Z (act c p m) (act c q m)) := by
  let t := act (up 1 c) (var 0) (up 1 m)
  have a := ltTy g
  have G := g.ext a
  have l : Term R _ t Z := move G (h.wk g a) (p := var 0) (g.vz a) (g.wm a k)
  have f0 : Term R Γ (lam loops Z t) (arr loops Z) :=
    g.form (.lam loops Z t) args![a,zz G,l]
  have beta {x} (b0 : Term R Γ x loops) :
      EqM R Γ (ev loops Z (lam loops Z t) x) (act c x m) Z := by
    have e := compute g (.beta loops Z t x) args![a,zz G,l,b0]
    simp only [inst,t,subAct,subVar,env0,D03_01.dropOne] at e
    exact e
  obtain ⟨_,s0⟩ := r
  exact viaEq g (zz g) (g.eval a (zz g) f0 i) (g.eval a (zz g) f0 j)
    (move g h i k) (move g h j k) (beta i) (beta j) ⟨_,g.actT a i (zz g) f0 j s0⟩

theorem translate (g : Context R Γ) (h : Decode R Γ c d) (j : Term R Γ q loops)
    (k : Term R Γ m Z) : Inh R Γ (ident Z (act c q m) (plusZ m (enc c b q))) := by
  have a := basePt g
  have n := encT g h.fn h.eq a j
  have l := cv n h.eq
  have i := powT g l
  have r := viaEq g (ltTy g) (valT g h.fn h.sec a n) j i j (atPower g h l) (same j)
    (firstHomotopy g h.fn h.eq h.sec h.atB a j)
  exact concatH g (zz g) (move g h.toCover j k) (move g h.toCover i k) (plusT g k l)
    (actPath g h.toCover j i (flipH g (ltTy g) i j r) k) (signedLaw true g h.toCover k l)

theorem addition (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ p loops)
    (j : Term R Γ q loops) :
    Term R Γ (plusZ (enc c b p) (enc c b q)) Z ∧
    Inh R Γ (ident Z (enc c b (append p q)) (plusZ (enc c b p) (enc c b q))) := by
  have a := pt g (zt g)
  have k := move g h.toCover i a
  have l := plusT g k (move g h.toCover j a)
  exact ⟨l,concatH g (zz g) (move g h.toCover (appT g i j) a) (move g h.toCover j k)
    l (compose g h.toCover i j a) (translate g h j k)⟩


def condition (x f n : Expr) := el (cId x (ev (el x) (el x) f n) n)
def predicate (x f : Expr) := condition (up 1 x) (up 1 f) (var 0)
def fixed (x f : Expr) := pi (el x) (predicate x f)
theorem subCond (σ : Nat → Expr) (x f n : Expr) :
    subst σ (condition x f n) = condition (subst σ x) (subst σ f) (subst σ n) := by
  simp only [condition,IdToEquiv.sEl,cId,subst,subEv]
theorem subPred (σ : Nat → Expr) (x f : Expr) :
    subst (liftSub σ) (predicate x f) = predicate (subst σ x) (subst σ f) := by
  rw [predicate,subCond,comm01,comm01]; rfl
theorem subFixed (σ : Nat → Expr) (x f : Expr) :
    subst σ (fixed x f) = fixed (subst σ x) (subst σ f) := by
  rw [fixed,D03_02.spi,subPred]; rfl

section
open C04_02 IdToEquiv
theorem fixedExt (g : Context R Γ) (H : Term R Γ u univalence)
    (a : Term R Γ x univ) (i : Term R Γ f (arr (el x) (el x)))
    (j : Term R Γ p (fixed x f)) (k : Term R Γ q (fixed x f))
    (l : Term R Γ t (pointwise (el x) (predicate x f) p q)) :
    Inh R Γ (ident (fixed x f) p q) := by
  have U := IdToEquiv.formation.2 (Γ := []) ⟨.empty⟩
  have A := reluniv (nextValid (C04_02.same U))
  have D := decoded (vz A.1)
  have F := arrow D D
  have V := nextValid F
  have X := getVar V 1 univ rfl
  have E := decoded X
  have N := vz E.1
  have C := relcId (nextValid E) (wkM E.1 X) (evFresh E E (vz F.1)) N
  have P0 := WeakFunext.product E (decoded C)
  have P1 := wk P0.1 P0
  have W := nextValid P1
  have Y := getVar W 3 univ rfl
  have B := decoded Y
  have L := getVar W 2 (arr (el (var 0)) (el (var 0))) rfl
  have Z0 := relcId (nextValid B) (wkM B.1 Y) (evFresh B B L) (vz B.1)
  have K := decoded Z0
  have I := wkM P1.1 (vz P0.1)
  have J := vz P1.1
  have P := idT (WeakFunext.product B K) I J
  have Q := pointT B K I J
  have T0 := happlyT B K I J
  have h : T (tm _ (var 4) univalence) :=
    (D03_01.ret (getVar W 4 univalence rfl) (upUni 5)).1
  obtain ⟨_,r⟩ := D03_03.funext h Y.1 Z0.1 I.1 J.1
  have e := D03_02.sectionBody P Q T0 (C04_02.same r)
  let Δ := [pointwise (el (var 3)) (predicate (var 3) (var 2)) (var 1) (var 0),
    fixed (var 2) (var 1),fixed (var 1) (var 0),arr (el (var 0)) (el (var 0)),univ,univalence]
  have s0 : Fits R Δ Γ (env 0 [t,q,p,f,x,u]) := by
    intro z
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (fun r => Fin.elim0 r)))))) z
    · change Term R Γ t (subst (env 0 [t,q,p,f,x,u]) (up 1
        (pointwise (el (var 3)) (predicate (var 3) (var 2)) (var 1) (var 0))))
      rw [wPoint,sPoint]
      exact l
    · exact k
    · exact j
    · exact i
    · exact a
    · change Term R Γ u (subst (env 0 [t,q,p,f,x,u]) (up 6 univalence))
      rwa [upUni,subUni]
  exact specializeH g (nextValid Q) s0 ⟨_,e.1⟩

theorem parallelZ (g : Context R Γ) (i : Term R Γ x Z) (j : Term R Γ y Z)
    (a : Term R Γ p (ident Z x y)) (b0 : Term R Γ q (ident Z x y)) :
    Inh R Γ (ident (ident Z x y) p q) := by
  have A := zTy (Γ := []) ⟨.empty⟩
  have B := zTy (nextValid A)
  have P := idT (wk B.1 B) (wkM B.1 (vz A.1)) (vz B.1)
  have Q := wk P.1 P
  have V := nextValid Q
  have X := getVar V 3 Z rfl
  have Y := getVar V 2 Z rfl
  obtain ⟨d0,r⟩ := (decidability V).2.1
  have h := Hedberg.parallel (zTy V) X (Hedberg.fromAt (zTy V) X (C04_02.same r)) Y
    (wkM Q.1 (vz P.1)) (vz Q.1)
  have s0 : Fits R [ident Z (var 2) (var 1),ident Z (var 1) (var 0),Z,Z] Γ
      (env 0 [q,p,y,x]) := args![b0,a,j,i]
  exact specializeH g V s0 h
end

theorem idConvert (g : Context R Γ) (a : Typ R Γ A) (b0 : Typ R Γ B)
    (e : EqT R Γ A B) (i : Term R Γ x A) (j : Term R Γ y A) :
    EqT R Γ (ident A x y) (ident B x y) :=
  ⟨.congr (g.inc.1 _) (.ident A x y) (.ident B x y) rfl (choice g.ok)
    args![choice a,choice i,choice j] args![choice b0,choice (cv i e),choice (cv j e)]
    args![choice e,choice (same i),choice (same j)]⟩

theorem condData (g : Context R Γ) (a : Term R Γ x univ)
    (i : Term R Γ f (arr (el x) (el x))) (j : Term R Γ n (el x)) :
    Typ R Γ (condition x f n) ∧
    EqT R Γ (condition x f n) (ident (el x) (ev (el x) (el x) f n) n) := by
  have e := elTy g a
  have l := g.eval e e i j
  exact ⟨elTy g (g.form (.cId x _ n) args![a,l,j]),compute g (.cId x _ n) args![a,l,j]⟩

theorem predTy (g : Context R Γ) (a : Term R Γ x univ)
    (i : Term R Γ f (arr (el x) (el x))) : Typ R (el x :: Γ) (predicate x f) := by
  have e := elTy g a
  have j := g.wm e i
  rw [upArrN] at j
  exact (condData (g.ext e) (g.wm e a) j (n := var 0) (g.vz e)).1

theorem fixAt (g : Context R Γ) (a : Term R Γ x univ)
    (i : Term R Γ f (arr (el x) (el x))) (j : Term R Γ p (fixed x f))
    (k : Term R Γ n (el x)) : Term R Γ (app (el x) (predicate x f) p n) (condition x f n) := by
  have e := g.form (.app (el x) (predicate x f) p n) args![elTy g a,predTy g a i,j,k]
  simp only [inst,predicate,subCond,D03_01.dropOne,subVar,env0] at e
  exact e


/-- Pointwise uniqueness for the fixed-point proofs follows from Hedberg
on Z. Dependent function extensionality turns it into a path of sections. -/
theorem fixedProp (g : Context R Γ) (H : Term R Γ u univalence)
    (a : Term R Γ x univ) (e : EqT R Γ (el x) Z)
    (i : Term R Γ f (arr (el x) (el x))) (j : Term R Γ p (fixed x f))
    (k : Term R Γ q (fixed x f)) : Inh R Γ (ident (fixed x f) p q) := by
  have d0 := elTy g a
  have G := g.ext d0
  have A := g.wm d0 a
  have B := elTy G A
  have I := g.wm d0 i
  rw [upArrN] at I
  have n0 : Term R _ (var 0) (el (up 1 x)) := g.vz d0
  have h0 {v} (t0 : Term R Γ v (fixed x f)) :
      Term R (el x :: Γ) (IdToEquiv.value (el x) (predicate x f) v) (predicate x f) := by
    have s0 := g.wm d0 t0
    rw [← shiftVar (fixed ..),subFixed,shiftVar x,shiftVar f] at s0
    unfold IdToEquiv.value
    have r : under 1 1 (predicate x f) = predicate (up 1 x) (up 1 f) := by
      rw [← C04_02.shiftUnder]
      exact (subPred (fun i => var (i+1)) x f).trans (by rw [shiftVar,shiftVar])
    rw [r]
    exact fixAt G A I s0 n0
  have l := h0 j
  have r := h0 k
  have m := G.eval B B I n0
  have E := g.weakEq d0 e
  have D0 := condData G A I n0
  have t0 := trans D0.2 (idConvert G B (zz G) E m n0)
  obtain ⟨w0,l0⟩ := changeId G (G.ids (zz G) (cv m E) (cv n0 E)) D0.1 (rev t0)
    (cv l t0) (cv r t0) (parallelZ G (cv m E) (cv n0 E) (cv l t0) (cv r t0))
  exact fixedExt g H a i j k (g.form (.lam (el x)
    (ident (predicate x f) (IdToEquiv.value (el x) (predicate x f) p)
      (IdToEquiv.value (el x) (predicate x f) q)) w0)
    args![d0,G.ids D0.1 l r,l0])

def composite (c d x n : Expr) := enc c x (value c d x n)
def endo (c d x : Expr) := lam (fiber c x) (up 1 (fiber c x))
  (composite (up 1 c) (up 1 d) (up 1 x) (var 0))
def hom (c d x : Expr) := fixed (ev S univ c x) (endo c d x)
def circleMotive (c d : Expr) := hom (up 1 c) (up 1 d) (var 0)

theorem subEnc (σ : Nat → Expr) (c x p : Expr) :
    subst σ (enc c x p) = enc (subst σ c) (subst σ x) (subst σ p) := by
  rw [enc,subtr,subFam]; rfl
theorem subComp (σ : Nat → Expr) (c d x n : Expr) :
    subst σ (composite c d x n) =
      composite (subst σ c) (subst σ d) (subst σ x) (subst σ n) := by
  simp only [composite,subEnc,value,subEv,subapp,subMot,fiber,IdToEquiv.sEl,pathsTo,subId]; rfl
theorem subFiber (σ : Nat → Expr) (c x : Expr) :
    subst σ (fiber c x) = fiber (subst σ c) (subst σ x) := by
  rw [fiber,IdToEquiv.sEl,subEv]; rfl
theorem subHom (σ : Nat → Expr) (c d x : Expr) :
    subst σ (hom c d x) = hom (subst σ c) (subst σ d) (subst σ x) := by
  simp only [hom,subFixed,subEv,endo,D03_01.s_lam,subFiber,comm01,subComp,subVar,liftZero]; rfl
theorem atCircle (c d x : Expr) : inst (circleMotive c d) [x] = hom c d x := by
  simp only [inst,circleMotive,subHom,D03_01.dropOne,subVar,env0]

theorem codeT (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S) :
    Term R Γ (ev S univ c x) univ := g.eval (stype g) (univTy g) h.fn i
theorem compT (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S)
    (j : Term R Γ n (fiber c x)) : Term R Γ (composite c d x n) (fiber c x) :=
  encT g h.fn h.eq i (valT g h.fn h.sec i j)
theorem compBody (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S) :
    Term R (fiber c x :: Γ) (composite (up 1 c) (up 1 d) (up 1 x) (var 0))
      (up 1 (fiber c x)) := by
  have a := fTy g h.fn i
  rw [upF]
  exact compT (g.ext a) (h.lift g a) (g.wm a i) (n := var 0) (by rw [← upF]; exact g.vz a)
theorem endoT (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S) :
    Term R Γ (endo c d x) (arr (fiber c x) (fiber c x)) := by
  have a := fTy g h.fn i
  exact g.form (.lam ..) args![a,g.wk a a,compBody g h i]
theorem endoE (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S)
    (j : Term R Γ n (fiber c x)) :
    EqM R Γ (ev (fiber c x) (fiber c x) (endo c d x) n) (composite c d x n) (fiber c x) := by
  have a := fTy g h.fn i
  have r := compute g (.beta (fiber c x) (up 1 (fiber c x))
    (composite (up 1 c) (up 1 d) (up 1 x) (var 0)) n) args![a,g.wk a a,compBody g h i,j]
  simp only [inst,subComp,D03_01.dropOne,subVar,env0] at r
  exact r

theorem condEq (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S)
    (j : Term R Γ n (fiber c x)) :
    EqT R Γ (condition (ev S univ c x) (endo c d x) n)
      (ident (fiber c x) (composite c d x n) n) := by
  have a := fTy g h.fn i
  exact trans (condData g (codeT g h i) (endoT g h i) j).2
    (g.idEq a (g.eval a a (endoT g h i) j) j (compT g h i j) j (endoE g h i j) (same j))

theorem homTy (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S) :
    Typ R Γ (hom c d x) :=
  g.form (.pi ..) args![fTy g h.fn i,predTy g (codeT g h i) (endoT g h i)]


theorem upEndo (c d x : Expr) :
    up 1 (endo c d x) = endo (up 1 c) (up 1 d) (up 1 x) := by
  rw [← shiftVar (endo ..)]
  simp only [endo,D03_01.s_lam,subFiber,comm01,subComp,subVar,liftZero,shiftVar]

theorem atZeroFiber (g : Context R Γ) (h : Decode R Γ c d) (j : Term R Γ n (fiber c b)) :
    Inh R Γ (condition (baseCode c) (endo c d b) n) := by
  have k := cv j h.eq
  have a := pt g (zt g)
  have i := valT g h.fn h.sec (basePt g) j
  have r := viaEq g (zz g) (move g h.toCover (powT g k) a) k (move g h.toCover i a) k
    (rev (actEq g h.toCover i (powT g k) (atPower g h k) a)) (same k)
    (signedLaw false g h.toCover k k)
  obtain ⟨_,v0⟩ := changeId g (zz g) (fTy g h.fn (basePt g)) (rev h.eq)
    (move g h.toCover i a) k r
  exact ⟨_,cv v0 (rev (condEq g h (basePt g) j))⟩

theorem homBase (g : Context R Γ) (h : Decode R Γ c d) : Inh R Γ (hom c d b) := by
  have a := fTy g h.fn (basePt g)
  have j := g.vz a
  rw [upF] at j
  obtain ⟨w0,k⟩ := atZeroFiber (g.ext a) (h.lift g a) j
  have l : Term R (fiber c b :: Γ) w0 (predicate (baseCode c) (endo c d b)) := by
    rw [predicate,upEndo,baseCode,upEv]
    exact k
  exact ⟨_,g.form (.lam (fiber c b) (predicate (baseCode c) (endo c d b)) w0)
    args![a,predTy g (codeT g h (basePt g)) (endoT g h (basePt g)),l]⟩

theorem globalHom (g : Context R Γ) (H : Term R Γ u univalence) (h : Decode R Γ c d) :
    Inh R Γ (pi S (circleMotive c d)) := by
  have a := stype g
  have m : Typ R (S :: Γ) (circleMotive c d) :=
    homTy (g.ext a) (h.lift g a) (x := var 0) (g.vz a)
  obtain ⟨w0,k⟩ := homBase g h
  have r : Term R Γ w0 (inst (circleMotive c d) [b]) := by rwa [atCircle]
  have v0 := moveT g m (basePt g) (basePt g) (ell g) r
  rw [atCircle] at v0
  obtain ⟨q0,t0⟩ := fixedProp g H (codeT g h (basePt g)) h.eq (endoT g h (basePt g)) v0 k
  have l : Term R Γ q0 (over (circleMotive c d) w0) := by
    rw [over,atCircle]; exact t0
  exact ⟨_,(inductionRule g.inc g.ok m r l).1⟩

theorem secondHomotopy (g : Context R Γ) (H : Term R Γ u univalence) (h : Decode R Γ c d)
    (i : Term R Γ x S) (j : Term R Γ n (fiber c x)) :
    Inh R Γ (ident (fiber c x) (composite c d x n) n) := by
  obtain ⟨w0,k⟩ := globalHom g H h
  have a := stype g
  have m : Typ R (S :: Γ) (circleMotive c d) :=
    homTy (g.ext a) (h.lift g a) (x := var 0) (g.vz a)
  have v0 := g.form (.app S (circleMotive c d) w0 x) args![a,m,k,i]
  rw [atCircle] at v0
  exact ⟨_,cv (fixAt g (codeT g h i) (endoT g h i) v0 j) (condEq g h i j)⟩


open D03_01 (roundTrip)
section
open C04_02 D03_02
theorem tripForm (a : Y Γ A) (b0 : Y Γ B) (i : PathOps.M Γ f (arr A B))
    (j : PathOps.M Γ d (arr B A)) : Y Γ (roundTrip A B f d) :=
  relpi (ok a) a (idT (wk a.1 a) (evalT (wk a.1 b0) (wk a.1 a)
    (wkF a j) (evFresh a b0 i)) (vz a.1))

/-- Substitute the path type, decoded fiber and inverse data into the
base theory's quasi-inverse construction. -/
theorem inverseCriterion (g : Context R Γ) (a : Term R Γ x S) (b0 : Term R Γ y univ)
    (i : Term R Γ f (arr (pathsTo x) (el y))) (j : Term R Γ d (arr (el y) (pathsTo x)))
    (l : Inh R Γ (roundTrip (pathsTo x) (el y) f d))
    (r : Inh R Γ (roundTrip (el y) (pathsTo x) d f)) :
    Typ R Γ (isEquiv (pathsTo x) (el y) f) ∧ Inh R Γ (isEquiv (pathsTo x) (el y) f) := by
  obtain ⟨p0,hp⟩ := l
  obtain ⟨q0,hq⟩ := r
  let A0 (n : Nat) := ident (el (var (n+2))) (var (n+1)) (var n)
  let B0 (n : Nat) := el (var n)
  have U := reluniv (Γ := []) ⟨.empty⟩
  have C := IdToEquiv.decoded (vz U.1)
  have X := wk C.1 C
  have V := reluniv (nextValid X)
  have A1 := idT (wk X.1 X) (wkM X.1 (vz C.1)) (vz X.1)
  have A2 := wk V.1 A1
  have B2 := IdToEquiv.decoded (vz V.1)
  have F := IdToEquiv.arrow A2 B2
  have G := IdToEquiv.arrow (wk F.1 B2) (wk F.1 A2)
  have A3 := wk G.1 (wk F.1 A2)
  have B3 := wk G.1 (wk F.1 B2)
  have I : PathOps.M _ (var 1) (arr (A0 3) (B0 2)) := wkM G.1 (vz F.1)
  have J : PathOps.M _ (var 0) (arr (B0 2) (A0 3)) := vz G.1
  have P0 := tripForm A3 B3 I J
  have Q := tripForm (wk P0.1 B3) (wk P0.1 A3) (wkF P0 J) (wkF P0 I)
  have W := nextValid Q
  have A4 := wk Q.1 (wk P0.1 A3)
  have B4 := wk Q.1 (wk P0.1 B3)
  have I4 := wkF Q (wkF P0 I)
  have J4 := wkF Q (wkF P0 J)
  have h0 := fromInverseThm A4.1 B4.1 I4.1 J4.1 ⟨_,(wkM Q.1 (vz P0.1)).1⟩ ⟨_,(vz Q.1).1⟩
  let Δ := [roundTrip (B0 3) (A0 4) (var 1) (var 2),
    roundTrip (A0 3) (B0 2) (var 1) (var 0),arr (B0 1) (A0 2),arr (A0 1) (B0 0),
    univ,el (var 1),el (var 0),univ]
  let σ := env 0 [q0,p0,d,f,y,x,b,CircleRules.code]
  have s0 : Fits R Δ Γ σ := args![hq,hp,j,i,b0,a,basePt g,(gen g).1]
  have Y0 : T (ty Δ (isEquiv (A0 5) (B0 4) (var 3))) := (equivT A4 B4 I4).1
  have t0 := add g.inc (.reindex Δ Γ σ (isEquiv (A0 5) (B0 4) (var 3)) none)
    (Fin.cases (liftBase g W) (Fin.cases g.ok (Fin.cases (liftBase g Y0) s0)))
  have r0 := specializeH g W s0 (show Holds Δ (isEquiv (A0 5) (B0 4) (var 3)) from h0)
  rw [s_isEquiv] at t0 r0
  exact ⟨t0,r0⟩
end

theorem encBody (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S) :
    Term R (pathsTo x :: Γ) (enc (up 1 c) (up 1 x) (var 0)) (up 1 (fiber c x)) := by
  have a := pathsTy g i
  have j := h.lift g a
  have k := g.vz a
  rw [pathsTo,upId] at k
  rw [upF]
  exact encT (g.ext a) j.fn j.eq (g.wm a i) k

theorem encoderT (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S) :
    Term R Γ (encoder c x) (arr (pathsTo x) (fiber c x)) :=
  g.form (.lam ..) args![pathsTy g i,g.wk (pathsTy g i) (fTy g h.fn i),encBody g h i]
theorem encoderE (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S)
    (j : Term R Γ p (pathsTo x)) :
    EqM R Γ (ev (pathsTo x) (fiber c x) (encoder c x) p) (enc c x p) (fiber c x) := by
  have a := pathsTy g i
  have r := compute g (.beta (pathsTo x) (up 1 (fiber c x))
    (enc (up 1 c) (up 1 x) (var 0)) p) args![a,g.wk a (fTy g h.fn i),encBody g h i,j]
  simp only [inst,subEnc,D03_01.dropOne,subVar,env0] at r
  exact r

def decoder (c d x : Expr) := app S (motive c) d x
theorem upDecoder (c d x : Expr) :
    up 1 (decoder c d x) = decoder (up 1 c) (up 1 d) (up 1 x) := by
  rw [← shiftVar (decoder ..),decoder,subapp,subMot,shiftVar c,shiftVar d,shiftVar x]; rfl
theorem upEncoder (c x : Expr) : up 1 (encoder c x) = encoder (up 1 c) (up 1 x) := by
  rw [← shiftVar (encoder ..)]
  simp only [encoder,D03_01.s_lam,subFiber,comm01,subEnc,subVar,liftZero,shiftVar,pathsTo,subId]
  rfl

def tripAt (A B f d n : Expr) := ident A (D03_02.loopMap A B f d n) n

theorem firstAt (g : Context R Γ) (h : Decode R Γ c d) (i : Term R Γ x S)
    (j : Term R Γ p (pathsTo x)) :
    Inh R Γ (tripAt (pathsTo x) (fiber c x) (encoder c x) (decoder c d x) p) := by
  have a := pathsTy g i
  have l := fTy g h.fn i
  have k := sectionT g h.fn h.sec i
  have m := g.eval a l (encoderT g h i) j
  have n0 := encT g h.fn h.eq i j
  have e := g.appEq l a l a k k m n0 (encoderE g h i j) (same l)
    (same (g.wk l a)) (same k)
  exact viaEq g a (g.eval l a k n0) j (g.eval l a k m) j (rev e) (same j)
    (firstHomotopy g h.fn h.eq h.sec h.atB i j)

theorem secondAt (g : Context R Γ) (H : Term R Γ u univalence) (h : Decode R Γ c d)
    (i : Term R Γ x S) (j : Term R Γ n (fiber c x)) :
    Inh R Γ (tripAt (fiber c x) (pathsTo x) (decoder c d x) (encoder c x) n) := by
  have a := fTy g h.fn i
  have k := valT g h.fn h.sec i j
  exact viaEq g a (compT g h i j) j (g.eval (pathsTy g i) a (encoderT g h i) k) j
    (rev (encoderE g h i k)) (same j) (secondHomotopy g H h i j)


theorem bindTrip (g : Context R Γ) (a : Typ R Γ A) (b0 : Typ R Γ B)
    (i : Term R Γ f (arr A B)) (j : Term R Γ d (arr B A))
    (h : Inh R (A :: Γ) (tripAt (up 1 A) (up 1 B) (up 1 f) (up 1 d) (var 0))) :
    Inh R Γ (roundTrip A B f d) := by
  have G := g.ext a
  have I := g.wm a i
  have J := g.wm a j
  rw [upArrN] at I J
  have A0 := g.wk a a
  have B0 := g.wk a b0
  have n0 := g.vz a
  have k := G.ids A0 (G.eval B0 A0 J (G.eval A0 B0 I n0)) n0
  obtain ⟨w0,l⟩ := h
  exact ⟨_,g.form (.lam A (D03_02.rt A B f d) w0) args![a,k,l]⟩

theorem equivalence (g : Context R Γ) (H : Term R Γ u univalence)
    (h : Decode R Γ c d) (i : Term R Γ x S) :
    Typ R Γ (D03_02.isEquiv (pathsTo x) (fiber c x) (encoder c x)) ∧
    Inh R Γ (D03_02.isEquiv (pathsTo x) (fiber c x) (encoder c x)) := by
  have a := pathsTy g i
  have b0 := fTy g h.fn i
  have j := encoderT g h i
  have k : Term R Γ (decoder c d x) (arr (fiber c x) (pathsTo x)) := sectionT g h.fn h.sec i
  refine inverseCriterion g i (codeT g h i) j k (bindTrip (B := fiber c x) g a b0 j k ?_) (bindTrip (A := fiber c x) g b0 a k j ?_)
  · have v0 := g.vz a
    rw [pathsTo,upId] at v0
    rw [upEncoder,upDecoder,upF,pathsTo,upId]
    exact firstAt (g.ext a) (h.lift g a) (g.wm a i) v0
  · have v0 := g.vz b0
    rw [upF] at v0
    have U := g.wm b0 H
    rw [upUni] at U
    rw [upEncoder,upDecoder,upF,pathsTo,upId]
    exact secondAt (g.ext b0) U (h.lift g b0) (g.wm b0 i) v0

theorem internalAddition (g : Context R Γ) (h : Decode R Γ c d) : Inh R Γ (loopLaw c) := by
  have a := ltTy g
  have G := g.ext a
  have l := ltTy G
  have J := G.ext l
  have H := (h.lift g a).lift G l
  have i : Term R (loops :: loops :: Γ) (var 1) loops := G.wm l (g.vz a)
  have j : Term R (loops :: loops :: Γ) (var 0) loops := G.vz l
  obtain ⟨k,w0,r⟩ := addition J H i j
  let e := enc (up 1 (up 1 c)) b
  let B := ident Z (e (append (var 1) (var 0))) (plusZ (e (var 1)) (e (var 0)))
  have t0 : Typ R _ B := J.ids (zz J) (move J H.toCover (appT J i j) (pt J (zt J))) k
  have m := G.form (.lam loops B w0) args![l,t0,r]
  exact ⟨_,g.form (.lam loops (pi loops B) (lam loops B w0))
    args![a,G.form (.pi loops B) args![l,t0],m]⟩

theorem encoding : Expected.encoding := by
  intro R Γ u inc v H
  let g : Context R Γ := ⟨inc,v⟩
  obtain ⟨p,i,F,W⟩ := stablePath g H
  obtain ⟨h,z,e,K⟩ := classified g i F
  obtain ⟨q,Q⟩ := coherence g H i h e W
  have l := sectionBase g h e
  obtain ⟨j,r,_⟩ := inductionRule inc v (motTy g h) (d := L)
    (by rw [atMot];exact cv (funL g) (rev l)) Q
  rw [atMot] at r
  have law : Inh R Γ (allRule (classifier p)) := by
    have a := elTy g (zData g).1
    have G := g.ext a
    obtain ⟨t0,_,E,M0⟩ := classified G (p := up 1 p) (g.wm a i) W
    have n0 : Term R (src :: Γ) (var 0) Z := cv (g.vz a) (closedEq G)
    obtain ⟨w0,s0⟩ := M0 n0
    rw [allRule,upClassifier]
    exact ⟨_,g.form (.lam src (rule (classifier (up 1 p)) (var 0)) w0)
      args![a,ruleTy G t0 E n0,s0]⟩
  have D0 : Decode R Γ (classifier p) (dec (classifier p) q) := ⟨⟨h,e,law⟩,j,r⟩
  have a := stype g
  have G := g.ext a
  have D1 := D0.lift g a
  have X : Term R (S :: Γ) (var 0) S := g.vz a
  have U := g.wm a H
  rw [upUni] at U
  obtain ⟨Y,w0,k⟩ := equivalence G U D1 X
  refine ⟨p,i,h,z,e,fun m => K m,?_,?_,fun i0 j0 => encoderE g D0 i0 j0,internalAddition g D0,fun t0 s0 => addition g D0 t0 s0⟩
  · exact g.form (.lam ..) args![a,G.funTy (pathsTy G X) (fTy G D1.fn X),encoderT G D1 X]
  · exact ⟨_,g.form (.lam S (D03_02.isEquiv (pathsTo (var 0)) (fiber (up 1 (classifier p)) (var 0))
      (encoder (up 1 (classifier p)) (var 0))) w0) args![a,Y,k]⟩

end PC2D1.FND04.TheoryT.D03_07

