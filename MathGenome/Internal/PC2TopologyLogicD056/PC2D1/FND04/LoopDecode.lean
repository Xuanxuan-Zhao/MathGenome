import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.LoopDecode
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D03_06

namespace PC2D1.FND04.TheoryT.LoopDecode
open Expr Syntax Judgment PathOps IntSet CircleRules D03_06 LiftT C04_01
open IdToEquiv (univalence)
open Classical (choice)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {R : Rules} {Γ : Ctx} {A B x y z t u v w n m p q f c d : Expr}
abbrev Typ := CircleRules.Ty
abbrev EqM := CircleRules.E

local macro "args![" xs:term,* "]" : term => do
  let mut r ← `(fun j => Fin.elim0 j)
  for x in xs.getElems.reverse do
    r ← `(Fin.cases $x $r)
  return r

theorem compute (g : Context R Γ) {h xs K} (r : Compute h xs t u K)
    (a : ∀ i : Fin xs.length, Provable R (Arg.check Γ xs[i])) : Provable R (equal Γ t u K) :=
  ⟨.compute (g.inc.2.1 _) r (choice g.ok) (fun i => choice (a i))⟩
theorem trans {K} (i : Provable R (equal Γ x y K)) (j : Provable R (equal Γ y z K)) :
    Provable R (equal Γ x z K) := ⟨.transitive (choice i) (choice j)⟩

theorem gen (g : Context R Γ) :
    Term R Γ CircleRules.code univ ∧ Typ R Γ S ∧ Term R Γ b S ∧ Term R Γ loop loops :=
  generators g.inc g.ok
theorem stype (g : Context R Γ) : Typ R Γ S := (gen g).2.1
theorem basePt (g : Context R Γ) : Term R Γ b S := (gen g).2.2.1
theorem ell (g : Context R Γ) : Term R Γ loop loops := (gen g).2.2.2
theorem ltTy (g : Context R Γ) : Typ R Γ loops := g.ids (stype g) (basePt g) (basePt g)
theorem zz (g : Context R Γ) : Typ R Γ Z := (zData g).2.1
theorem nn (g : Context R Γ) : Typ R Γ nat := g.form .nat args![]
theorem zt (g : Context R Γ) : Term R Γ zero nat := g.form .zero args![]
theorem sn (g : Context R Γ) (i : Term R Γ n nat) : Term R Γ (succ n) nat :=
  g.form (.succ n) args![i]
theorem pt (g : Context R Γ) (i : Term R Γ n nat) : Term R Γ (pos n) Z :=
  g.form (.left nat nat n) args![nn g,nn g,i]
theorem mt (g : Context R Γ) (i : Term R Γ n nat) : Term R Γ (neg n) Z :=
  g.form (.right nat nat n) args![nn g,nn g,i]
theorem rt (g : Context R Γ) : Term R Γ (refl S b) loops := g.rfT (stype g) (basePt g)
theorem inverseT (g : Context R Γ) (i : Term R Γ x S) (j : Term R Γ y S)
    (k : Term R Γ p (ident S x y)) : Term R Γ (inv S x y p) (ident S y x) := by
  have a := stype g
  have h := (g.jc a i).ids (stype (g.jc a i)) (g.endT a i) (g.lm a i i)
  have e := g.J a i h (t := refl S x) (by
    simp only [inst,subId,sub2,subVar,env1]; exact g.rfT a i) j k
  simp only [inst,subId,sub2,subVar,env1] at e
  exact e
theorem bt (g : Context R Γ) : Term R Γ backwards loops :=
  inverseT g (basePt g) (basePt g) (ell g)
theorem appT (g : Context R Γ) (i : Term R Γ p loops) (j : Term R Γ q loops) :
    Term R Γ (append p q) loops :=
  g.joinPaths (stype g) (basePt g) (basePt g) (basePt g) i j

def ClosedLoop (R : Rules) (q : Expr) :=
  (∀ {Γ}, Context R Γ → Term R Γ q loops) ∧ ∀ σ, subst σ q = q
theorem recRules (g : Context R Γ) (i : ClosedLoop R z) (j : ClosedLoop R q)
    (k : Term R Γ n nat) :
    Term R Γ (powers z q n) loops ∧
    EqM R Γ (powers z q zero) z loops ∧
    EqM R Γ (powers z q (succ n)) (append (powers z q n) q) loops := by
  have h := g.ext (nn g)
  have l := h.ext (ltTy h)
  have a := appT l (p := var 0) (h.vz (ltTy h)) (j.1 l)
  refine ⟨g.form (.natRec loops z (append (var 0) q) n) args![ltTy h,i.1 g,a,k],
    compute g (.atZero loops z (append (var 0) q)) args![ltTy h,i.1 g,a],?_⟩
  have e : EqM R Γ (powers z q (succ n))
      (inst (append (var 0) q) [powers z q n,n]) loops :=
    compute g (.atSucc loops z (append (var 0) q) n) args![ltTy h,i.1 g,a,k]
  simp only [inst,append,subcat,subVar,env0,j.2] at e
  exact e

theorem rp (g : Context R Γ) (k : Term R Γ n nat) :
    Term R Γ (powers (refl S b) loop n) loops ∧
    EqM R Γ (powers (refl S b) loop zero) (refl S b) loops ∧
    EqM R Γ (powers (refl S b) loop (succ n)) (append (powers (refl S b) loop n) loop) loops :=
  recRules g (z := refl S b) (q := loop) ⟨@rt R,fun _ => rfl⟩ ⟨@ell R,fun _ => rfl⟩ k
theorem rm (g : Context R Γ) (k : Term R Γ n nat) :
    Term R Γ (powers backwards backwards n) loops ∧
    EqM R Γ (powers backwards backwards zero) backwards loops ∧
    EqM R Γ (powers backwards backwards (succ n)) (append (powers backwards backwards n) backwards) loops :=
  recRules g (z := backwards) (q := backwards) ⟨@bt R,fun _ => rfl⟩ ⟨@bt R,fun _ => rfl⟩ k

theorem bodyT (g : Context R Γ) (k : Term R Γ m Z) : Term R Γ (body m) loops := by
  have h := g.ext (nn g)
  have v : Term R _ (var 0) nat := g.vz (nn g)
  exact g.form (.cases nat nat loops (powers (refl S b) loop (var 0))
    (powers backwards backwards (var 0)) m)
    args![nn g,nn g,ltTy (g.ext (zz g)),(rp h v).1,(rm h v).1,k]

theorem funL (g : Context R Γ) : Term R Γ L (arr Z loops) :=
  g.form (.lam Z loops (body (var 0))) args![zz g,ltTy (g.ext (zz g)),
    bodyT (g.ext (zz g)) (m := var 0) (g.vz (zz g))]
theorem powT (g : Context R Γ) (k : Term R Γ m Z) : Term R Γ (power m) loops :=
  g.eval (zz g) (ltTy g) (funL g) k
theorem evalL (g : Context R Γ) (k : Term R Γ m Z) : EqM R Γ (power m) (body m) loops :=
  compute g (.beta Z loops (body (var 0)) m) args![zz g,ltTy (g.ext (zz g)),
    bodyT (g.ext (zz g)) (m := var 0) (g.vz (zz g)),k]
theorem branchesL (g : Context R Γ) (k : Term R Γ n nat) :
    EqM R Γ (power (pos n)) (powers (refl S b) loop n) loops ∧
    EqM R Γ (power (neg n)) (powers backwards backwards n) loops := by
  have h := g.ext (nn g)
  have v : Term R _ (var 0) nat := g.vz (nn g)
  exact ⟨trans (evalL g (pt g k)) (compute g (.left nat nat loops
    (powers (refl S b) loop (var 0)) (powers backwards backwards (var 0)) n)
    args![nn g,nn g,ltTy (g.ext (zz g)),(rp h v).1,(rm h v).1,k]),
    trans (evalL g (mt g k)) (compute g (.right nat nat loops
    (powers (refl S b) loop (var 0)) (powers backwards backwards (var 0)) n)
    args![nn g,nn g,ltTy (g.ext (zz g)),(rp h v).1,(rm h v).1,k])⟩


theorem apAppend (g : Context R Γ) (i : Term R Γ x loops) (j : Term R Γ y loops)
    (e : EqM R Γ x y loops) (k : ClosedLoop R q) :
    EqM R Γ (append x q) (append y q) loops := by
  have h := g.ext (ltTy g)
  have r := g.replaceM (ltTy g) i j e (appT h (p := var 0) (g.vz (ltTy g)) (k.1 h))
  simp only [inst,append,subcat,subVar,env0,k.2] at r
  exact r

theorem cl (R : Rules) : ClosedLoop R loop := ⟨@ell R,fun _ => rfl⟩
theorem cb (R : Rules) : ClosedLoop R backwards := ⟨@bt R,fun _ => rfl⟩
theorem pzero (g : Context R Γ) : EqM R Γ (power (pos zero)) (refl S b) loops :=
  trans (branchesL g (zt g)).1 (rp g (zt g)).2.1
theorem mzero (g : Context R Γ) : EqM R Γ (power (neg zero)) backwards loops :=
  trans (branchesL g (zt g)).2 (rm g (zt g)).2.1
theorem steps (g : Context R Γ) (i : Term R Γ n nat) :
    EqM R Γ (power (pos (succ n))) (append (power (pos n)) loop) loops ∧
    EqM R Γ (power (neg (succ n))) (append (power (neg n)) backwards) loops :=
  ⟨trans (branchesL g (sn g i)).1 (trans (rp g i).2.2
    (apAppend g (rp g i).1 (powT g (pt g i)) (rev (branchesL g i).1) (cl R))),
   trans (branchesL g (sn g i)).2 (trans (rm g i).2.2
    (apAppend g (rm g i).1 (powT g (mt g i)) (rev (branchesL g i).2) (cb R)))⟩

/-- Specialize the groupoid laws at the circle to cancel the final inverse pair. -/
theorem strip (g : Context R Γ) (m : Term R Γ p loops) :
    Inh R Γ (ident loops (append backwards loop) (refl S b)) ∧
    Inh R Γ (ident loops (append (append p backwards) loop) p) := by
  have U := C04_02.reluniv (Γ := []) ⟨.empty⟩
  have a := IdToEquiv.decoded (C04_02.vz U.1)
  have l := idT (C04_02.wk a.1 a) (C04_02.vz a.1) (C04_02.vz a.1)
  have d := C04_02.wk l.1 l
  have v := IntSet.nextValid d
  have A := IdToEquiv.decoded (getVar v 3 univ rfl)
  have X := getVar v 2 (el (var 0)) rfl
  have Q := getVar v 1 (ident (el (var 1)) (var 0) (var 0)) rfl
  have P := C04_02.vz d.1
  have I := invRel A X X Q
  have C := catRel A X X I X Q
  have E := leftInv A.1 X.1 X.1 Q.1
  have H := appendPath (idT A X X) (catRel A X X (catRel A X X P X I) X Q)
    (catRel A X X P X C) P (assoc A.1 X.1 X.1 X.1 X.1 P.1 I.1 Q.1)
    (appendPath (idT A X X) (catRel A X X P X C) (catRel A X X P X (rf A X)) P
      (mapSecond A X X X P C (rf A X) E) (rightUnit A.1 X.1 X.1 P.1))
  have K : Fits R [ident (el (var 2)) (var 1) (var 1),
      ident (el (var 1)) (var 0) (var 0),el (var 0),univ] Γ
      (env 0 [p,loop,b,CircleRules.code]) := by
    intro i
    exact Fin.cases m (Fin.cases (ell g) (Fin.cases (basePt g)
      (Fin.cases (gen g).1 (fun j => Fin.elim0 j)))) i
  exact ⟨specializeH g v K E,specializeH g v K H⟩

theorem spEq (g : Context R Γ) {Δ σ} (h : T (valid Δ)) (s : Fits R Δ Γ σ)
    (e : T (tmEq Δ x y A)) : EqM R Γ (subst σ x) (subst σ y) (subst σ A) :=
  add g.inc (.reindexEq Δ Γ σ x y (some A))
    (Fin.cases (liftBase g h) (Fin.cases g.ok (Fin.cases (liftBase g e) s)))

def next (n : Expr) := ev Z Z forward n
theorem nextT (g : Context R Γ) (i : Term R Γ m Z) : Term R Γ (next m) Z :=
  g.eval (zz g) (zz g) (zData g).2.2.1 i
theorem nextE (g : Context R Γ) (i : Term R Γ n nat) :
    EqM R Γ (next (pos n)) (pos (succ n)) Z ∧
    EqM R Γ (next (neg zero)) (pos zero) Z ∧
    EqM R Γ (next (neg (succ n))) (neg n) Z := by
  have v := IntSet.nextValid (C04_02.relnat (Γ := []) ⟨.empty⟩)
  have K : Fits R [nat] Γ (env 0 [n]) := by
    intro j
    exact Fin.cases i (fun k => Fin.elim0 k) j
  obtain ⟨_,_,a,_,h⟩ := maps v
  obtain ⟨_,_,s,t,_⟩ := h (n := var 0) ⟨.lookup (i := 0) (A := nat) (choice v) rfl⟩
  exact ⟨spEq g v K s,spEq g v K a,spEq g v K t⟩

def shiftLaw (m : Expr) := ident loops (power (next m)) (append (power m) loop)
theorem shiftTy (g : Context R Γ) (i : Term R Γ m Z) : Typ R Γ (shiftLaw m) :=
  g.ids (ltTy g) (powT g (nextT g i)) (appT g (powT g i) (ell g))
theorem powEq (g : Context R Γ) (i : Term R Γ m Z) (j : Term R Γ n Z)
    (e : EqM R Γ m n Z) : EqM R Γ (power m) (power n) loops :=
  g.appEq (zz g) (ltTy g) (zz g) (ltTy g) (funL g) (funL g) i j e
    (CircleRules.same (zz g)) (CircleRules.same (ltTy (g.ext (zz g)))) (CircleRules.same (funL g))


theorem negLaw (g : Context R Γ) (i : Term R Γ n nat) :
    Inh R Γ (shiftLaw (neg n)) := by
  let D := shiftLaw (neg (var 0))
  have h := g.ext (nn g)
  have a : Typ R (nat :: Γ) D := shiftTy h (mt h (n := var 0) (g.vz (nn g)))
  have b0 : Inh R Γ (shiftLaw (neg zero)) := by
    have t := mt g (zt g)
    have e := trans (powEq g (nextT g t) (pt g (zt g)) (nextE g i).2.1) (pzero g)
    have r := apAppend g (powT g t) (bt g) (mzero g) (cl R)
    obtain ⟨w,k⟩ := flipH g (ltTy g) (appT g (bt g) (ell g)) (rt g) (strip g (ell g)).1
    exact ⟨w,cv k (g.idEq (ltTy g) (rt g) (appT g (bt g) (ell g))
      (powT g (nextT g t)) (appT g (powT g t) (ell g)) (rev e) (rev r))⟩
  have s : Inh R (D :: nat :: Γ) (shiftLaw (neg (succ (var 1)))) := by
    have l := h.ext a
    have j : Term R _ (var 1) nat := h.wm a (g.vz (nn g))
    have t := mt l (sn l j)
    have u := powT l (mt l j)
    have e := powEq l (nextT l t) (mt l j) (nextE l j).2.2
    have v := appT l u (bt l)
    have r := apAppend l (powT l t) v (steps l j).2 (cl R)
    obtain ⟨w,k⟩ := flipH l (ltTy l) (appT l v (ell l)) u (strip l u).2
    exact ⟨w,cv k (l.idEq (ltTy l) u (appT l v (ell l))
      (powT l (nextT l t)) (appT l (powT l t) (ell l)) (rev e) (rev r))⟩
  obtain ⟨z,j⟩ := b0
  obtain ⟨w,k⟩ := s
  exact ⟨_,g.form (.natRec D z w n) args![a,j,k,i]⟩

theorem shiftH (g : Context R Γ) (i : Term R Γ m Z) : Inh R Γ (shiftLaw m) := by
  have h := g.ext (nn g)
  have v : Term R _ (var 0) nat := g.vz (nn g)
  have t := pt h v
  have e := trans (powEq h (nextT h t) (pt h (sn h v)) (nextE h v).1) (steps h v).1
  have k := h.witness (ltTy h) (powT h (nextT h t)) (appT h (powT h t) (ell h)) e
  obtain ⟨w,l⟩ := negLaw h v
  exact ⟨_,g.form (.cases nat nat (shiftLaw (var 0)) (refl loops (power (next (pos (var 0))))) w m)
    args![nn g,nn g,shiftTy (g.ext (zz g)) (m := var 0) (g.vz (zz g)),k,l,i]⟩

theorem signed : Expected.signed := by
  intro R Γ inc v
  let g : Context R Γ := ⟨inc,v⟩
  exact ⟨funL g,pzero g,mzero g,fun i => steps g i,fun i => shiftH g i⟩


theorem atFam (c x : Expr) : inst (family c) [x] = fiber c x := atPull S c x
theorem atMot (c x : Expr) : inst (motive c) [x] = arr (fiber c x) (pathsTo x) := by
  simp only [inst,motive,subArr,fiber,pathsTo,subId,IdToEquiv.sEl,subEv,
    D03_01.dropOne,subVar,env0]
  rfl
theorem subMot (σ : Nat → Expr) (c : Expr) :
    subst (liftSub σ) (motive c) = motive (subst σ c) := by
  simp only [motive,subArr,fiber,pathsTo,subId,IdToEquiv.sEl,subEv,comm01,subVar,liftZero]
  rfl
theorem subFam (σ : Nat → Expr) (c : Expr) :
    subst (liftSub σ) (family c) = family (subst σ c) := subPull σ S c
theorem upArrN (k : Nat) (A B : Expr) :
    up k (arr A B) = arr (up k A) (up k B) := by
  simp only [arr,pi,up,rename,rr]; rfl
theorem upF (k : Nat) (c x : Expr) : up k (fiber c x) = fiber (up k c) (up k x) := by
  change el (up k (ev S univ c x)) = _
  rw [upEv]; rfl
theorem upM (c : Expr) : under 1 1 (motive c) = motive (up 1 c) := by
  rw [← C04_02.shiftUnder]; exact (subMot (fun i => var (i+1)) c).trans (congrArg motive (shiftVar c))

theorem moveT (g : Context R Γ) (a : Typ R (S :: Γ) A) (i : Term R Γ x S)
    (j : Term R Γ y S) (k : Term R Γ p (ident S x y)) (l : Term R Γ u (inst A [x])) :
    Term R Γ (tr S A x y p u) (inst A [y]) := by
  have h := stype g
  have d := (g.ext h).wk (g.slotT h i) a
  have e := g.J h i d (t := u) (by
    simp only [inst,envUp] at l ⊢; exact l) j k
  simp only [inst,envUp] at e
  exact e
theorem moveBeta (g : Context R Γ) (a : Typ R (S :: Γ) A) (i : Term R Γ x S)
    (l : Term R Γ u (inst A [x])) :
    EqM R Γ (tr S A x x (refl S x) u) u (inst A [x]) := by
  have h := stype g
  have d := (g.ext h).wk (g.slotT h i) a
  have e := g.beta h i d (t := u) (by simp only [inst,envUp] at l ⊢; exact l)
  simp only [inst,envUp] at e
  exact e

theorem fTy (g : Context R Γ) (h : Term R Γ c (arr S univ)) (i : Term R Γ x S) :
    Typ R Γ (fiber c x) := elTy g (g.eval (stype g) (univTy g) h i)
theorem pathsTy (g : Context R Γ) (i : Term R Γ x S) : Typ R Γ (pathsTo x) :=
  g.ids (stype g) (basePt g) i
theorem famTy (g : Context R Γ) (h : Term R Γ c (arr S univ)) :
    Typ R (S :: Γ) (family c) :=
  fTy (g.ext (stype g)) (c := up 1 c) (g.wm (stype g) h) (x := var 0) (g.vz (stype g))
theorem motTy (g : Context R Γ) (h : Term R Γ c (arr S univ)) :
    Typ R (S :: Γ) (motive c) :=
  (g.ext (stype g)).funTy (famTy g h)
    (pathsTy (g.ext (stype g)) (x := var 0) (g.vz (stype g)))
theorem moveF (g : Context R Γ) (h : Term R Γ c (arr S univ)) (i : Term R Γ x S)
    (j : Term R Γ y S) (k : Term R Γ p (ident S x y)) (l : Term R Γ n (fiber c x)) :
    Term R Γ (tr S (family c) x y p n) (fiber c y) := by
  rw [← atFam]; exact moveT g (famTy g h) i j k (by rw [atFam];exact l)
theorem moveD (g : Context R Γ) (h : Term R Γ c (arr S univ)) (i : Term R Γ x S)
    (j : Term R Γ y S) (k : Term R Γ p (ident S x y))
    (l : Term R Γ u (arr (fiber c x) (pathsTo x))) :
    Term R Γ (tr S (motive c) x y p u) (arr (fiber c y) (pathsTo y)) := by
  rw [← atMot]; exact moveT g (motTy g h) i j k (by rw [atMot];exact l)

def formula (c x y p u n : Expr) := ident (pathsTo y)
  (ev (fiber c y) (pathsTo y) (tr S (motive c) x y p u) n)
  (cat S b x y (ev (fiber c x) (pathsTo x) u (tr S (family c) y x (inv S x y p) n)) p)
def allN (c x y p u : Expr) := pi (fiber c y)
  (formula (up 1 c) (up 1 x) (up 1 y) (up 1 p) (up 1 u) (var 0))
theorem subFormula (σ : Nat → Expr) (c x y p u n : Expr) :
    subst σ (formula c x y p u n) =
      formula (subst σ c) (subst σ x) (subst σ y) (subst σ p) (subst σ u) (subst σ n) := by
  simp only [formula,subId,subEv,subtr,subMot,subFam,subcat,subinv,fiber,pathsTo,IdToEquiv.sEl]
  rfl
theorem subAll (σ : Nat → Expr) (c x y p u : Expr) :
    subst σ (allN c x y p u) =
      allN (subst σ c) (subst σ x) (subst σ y) (subst σ p) (subst σ u) := by
  simp only [allN,D03_02.spi,subFormula,comm01,subVar,liftZero,fiber,IdToEquiv.sEl,subEv]
  rfl
theorem formTy (g : Context R Γ) (h : Term R Γ c (arr S univ)) (i : Term R Γ x S)
    (j : Term R Γ y S) (k : Term R Γ p (ident S x y))
    (l : Term R Γ u (arr (fiber c x) (pathsTo x))) (m : Term R Γ n (fiber c y)) :
    Typ R Γ (formula c x y p u n) :=
  g.ids (pathsTy g j) (g.eval (fTy g h j) (pathsTy g j) (moveD g h i j k l) m)
    (g.joinPaths (stype g) (basePt g) i j (g.eval (fTy g h i) (pathsTy g i) l
      (moveF g h j i (inverseT g i j k) m)) k)

theorem bodyTy (g : Context R Γ) (h : Term R Γ c (arr S univ)) (i : Term R Γ x S)
    (j : Term R Γ y S) (k : Term R Γ p (ident S x y))
    (l : Term R Γ u (arr (fiber c x) (pathsTo x))) :
    Typ R (fiber c y :: Γ) (formula (up 1 c) (up 1 x) (up 1 y) (up 1 p) (up 1 u) (var 0)) := by
  have a := fTy g h j
  have e := g.wm a l
  rw [upArrN,upF] at e
  exact formTy (g.ext a) (g.wm a h) (g.wm a i) (g.wm a j) (g.wm a k) e
    (by rw [← upF]; exact g.vz a)


theorem backRefl (g : Context R Γ) (h : Term R Γ c (arr S univ)) (i : Term R Γ x S)
    (m : Term R Γ n (fiber c x)) :
    EqM R Γ (tr S (family c) x x (inv S x x (refl S x)) n) n (fiber c x) := by
  have a := stype g
  have r := g.rfT a i
  have t := g.ids a i i
  have d := (g.jc a i).ids (stype (g.jc a i)) (g.endT a i) (g.lm a i i)
  have e := g.beta a i d (t := refl S x) (by
    simp only [inst,subId,sub2,subVar,env1]; exact r)
  simp only [inst,subId,sub2,subVar,env1] at e
  have l := g.wm t m
  rw [upF] at l
  have z := moveF (g.ext t) (g.wm t h) (g.wm t i) (g.wm t i) (p := var 0) (g.vz t) l
  have s := g.replaceM t (inverseT g i i r) r e z
  simp only [inst,subtr,subFam,subVar,env0,D03_01.dropOne,fiber,IdToEquiv.sEl,subEv] at s
  have b0 := moveBeta g (famTy g h) i (u := n) (by rw [atFam];exact m)
  rw [atFam] at b0
  exact trans s b0

theorem formBase (g : Context R Γ) (h : Term R Γ c (arr S univ)) (i : Term R Γ x S)
    (l : Term R Γ u (arr (fiber c x) (pathsTo x))) (m : Term R Γ n (fiber c x)) :
    Inh R Γ (formula c x x (refl S x) u n) := by
  have a := stype g
  have r := g.rfT a i
  have d := fTy g h i
  have t := pathsTy g i
  have e := moveBeta g (motTy g h) i (u := u) (by rw [atMot];exact l)
  rw [atMot] at e
  have w := moveD g h i i r l
  have v := moveF g h i i (inverseT g i i r) m
  have k := g.appEq d t d t w l m v (rev (backRefl g h i m)) (CircleRules.same d)
    (CircleRules.same (g.wk d t)) e
  have z := g.eval d t l v
  have B := (g.jc a i).ids (g.ly a i a) (g.lm a i (basePt g)) (g.endT a i)
  have s := g.beta a i B (t := ev (fiber c x) (pathsTo x) u (tr S (family c) x x (inv S x x (refl S x)) n))
    (by simp only [inst,subId,sub2,subVar,env1]; exact z)
  simp only [inst,subId,sub2,subVar,env1] at s
  exact ⟨_,g.witness t (g.eval d t w m) (g.joinPaths a (basePt g) i i z r)
    (trans k (rev s))⟩

theorem transport : Expected.transport := by
  intro R Γ c x y p u inc v h i j k l n m
  let g : Context R Γ := ⟨inc,v⟩
  have a := stype g
  have r := g.rfT a i
  have d := fTy g h i
  have w := g.wm d l
  rw [upArrN,upF] at w
  obtain ⟨t,s⟩ := formBase (g.ext d) (g.wm d h) (g.wm d i) w (n := var 0)
    (by rw [← upF];exact g.vz d)
  have z : Inh R Γ (allN c x x (refl S x) u) :=
    ⟨_,g.form (.lam (fiber c x) (formula (up 1 c) (up 1 x) (up 1 x)
      (up 1 (refl S x)) (up 1 u) (var 0)) t) args![d,bodyTy g h i i r l,s]⟩
  have G := g.jc a i
  have W := g.lm a i l
  rw [upArrN,upF] at W
  have H : Term R _ (up 2 c) (arr S univ) := g.lm a i h
  have D : Typ R _ (allN (up 2 c) (up 2 x) (var 1) (var 0) (up 2 u)) :=
    G.form (.pi _ _) args![fTy G H (g.endT a i),
      bodyTy G H (g.lm a i i) (g.endT a i) (g.edgeT a i) W]
  obtain ⟨t0,s0⟩ := z
  have K := g.J a i D (t := t0) (by
    simp only [inst,subAll,sub2,subVar,env0,env1]; exact s0) j k
  simp only [inst,subAll,sub2,subVar,env0,env1] at K
  have F := g.form (.app (fiber c y) (formula (up 1 c) (up 1 x) (up 1 y)
    (up 1 p) (up 1 u) (var 0)) (based S x (allN (up 2 c) (up 2 x)
    (var 1) (var 0) (up 2 u)) t0 y p) n) args![fTy g h j,bodyTy g h i j k l,K,m]
  simp only [inst,subFormula,subVar,env0,D03_01.dropOne] at F
  exact ⟨_,F⟩


section
open C04_02 IdToEquiv
/-- Derive the implication from pointwise paths to a function path in the base
theory, then substitute the small codes and terms of the extended context. -/
theorem codeExt (g : Context R Γ) (H : Term R Γ u univalence)
    (a : Term R Γ x univ) (b0 : Term R Γ y univ)
    (i : Term R Γ f (arr (el x) (el y))) (j : Term R Γ d (arr (el x) (el y)))
    (m : Term R Γ t (pointwise (el x) (up 1 (el y)) f d)) :
    Inh R Γ (ident (arr (el x) (el y)) f d) := by
  have U := IdToEquiv.formation.2 (Γ := []) ⟨.empty⟩
  have A := reluniv (IntSet.nextValid (C04_02.same U))
  have B := reluniv (IntSet.nextValid A)
  have F := arrow (decoded (wkM B.1 (vz A.1))) (decoded (vz B.1))
  have G := wk F.1 F
  have V := IntSet.nextValid G
  have X := getVar V 3 univ rfl
  have Y := getVar V 2 univ rfl
  have D := decoded X
  have K := decoded (wkM D.1 Y)
  have I := wkM G.1 (vz F.1)
  have J := vz G.1
  have P := idT (WeakFunext.product D K) I J
  have Q := pointT D K I J
  have W := happlyT D K I J
  have h : T (tm _ (var 4) univalence) :=
    (D03_01.ret (getVar V 4 univalence rfl) (upUni 5)).1
  obtain ⟨_,l⟩ := D03_03.funext h X.1 (wkM D.1 Y).1 I.1 J.1
  have e := D03_02.sectionBody P Q W (C04_02.same l)
  let Δ := [pointwise (el (var 3)) (el (var 3)) (var 1) (var 0),
    arr (el (var 2)) (el (var 1)),arr (el (var 1)) (el (var 0)),univ,univ,univalence]
  have s : Fits R Δ Γ (env 0 [t,d,f,y,x,u]) := by
    intro z
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (fun r => Fin.elim0 r)))))) z
    · change Term R Γ t (subst (env 0 [t,d,f,y,x,u]) (up 1 (pointwise (el (var 3)) (el (var 3)) (var 1) (var 0))))
      rw [wPoint,sPoint]
      exact m
    · exact j
    · exact i
    · exact b0
    · exact a
    · change Term R Γ u (subst (env 0 [t,d,f,y,x,u]) (up 6 univalence))
      rwa [upUni,subUni]
  exact specializeH g (IntSet.nextValid Q) s ⟨_,e.1⟩
end

def lc := cId CircleRules.code b b
def src := el zCode
def dst := el lc
theorem lcT (g : Context R Γ) : Term R Γ lc univ :=
  g.form (.cId CircleRules.code b b) args![(gen g).1,basePt g,basePt g]
theorem lcE (g : Context R Γ) : EqT R Γ dst loops :=
  compute g (.cId CircleRules.code b b) args![(gen g).1,basePt g,basePt g]
theorem arrConvert (g : Context R Γ) : EqT R Γ (arr src dst) (arr Z loops) :=
  ⟨.congr (g.inc.1 _) (.pi src dst) (.pi Z loops) rfl (choice g.ok)
    args![choice (elTy g (zData g).1),choice (elTy (g.ext (elTy g (zData g).1)) (lcT (g.ext (elTy g (zData g).1))))]
    args![choice (zz g),choice (ltTy (g.ext (zz g)))]
    args![choice (closedEq g),choice (lcE (g.ext (elTy g (zData g).1)))]⟩
theorem changeApp (g : Context R Γ) (i : Term R Γ f (arr Z loops)) (m : Term R Γ n Z) :
    EqM R Γ (ev Z loops f n) (ev src dst f n) loops :=
  g.appEq (zz g) (ltTy g) (elTy g (zData g).1) (elTy g (lcT g)) i
    (cv i (rev (arrConvert g))) m (cv m (rev (closedEq g))) (CircleRules.same m)
    (rev (closedEq g)) (rev (lcE (g.ext (zz g)))) (CircleRules.same i)


theorem loopExt (g : Context R Γ) (H : Term R Γ u univalence)
    (i : Term R Γ f (arr Z loops)) (j : Term R Γ d (arr Z loops))
    (m : Inh R (src :: Γ) (ident loops (ev Z loops (up 1 f) (var 0))
      (ev Z loops (up 1 d) (var 0)))) : Inh R Γ (ident (arr Z loops) f d) := by
  have a := elTy g (zData g).1
  have h := g.ext a
  have n0 : Term R _ (var 0) src := g.vz a
  have n := cv n0 (closedEq h)
  have e := rev (arrConvert g)
  have I := cv i e
  have J := cv j e
  have U := elTy h (zData h).1
  have V := elTy h (lcT h)
  have X := h.eval U V (f := up 1 f) (g.wm a I) n0
  have Y := h.eval U V (f := up 1 d) (g.wm a J) n0
  have A : Term R _ (up 1 f) (arr Z loops) := g.wm a i
  have B : Term R _ (up 1 d) (arr Z loops) := g.wm a j
  obtain ⟨w,r⟩ := m
  have s := cv r (h.idEq (ltTy h) (h.eval (zz h) (ltTy h) A n)
    (h.eval (zz h) (ltTy h) B n) (cv X (lcE h)) (cv Y (lcE h))
    (changeApp h A n) (changeApp h B n))
  obtain ⟨w',r'⟩ := changeId h (ltTy h) V (rev (lcE h)) (cv X (lcE h)) (cv Y (lcE h)) ⟨_,s⟩
  have P := g.form (.lam src (ident dst (ev src dst (up 1 f) (var 0))
    (ev src dst (up 1 d) (var 0))) w') args![a,h.ids V X Y,r']
  exact changeId g (g.funTy a (elTy g (lcT g))) (g.funTy (zz g) (ltTy g))
    (arrConvert g) I J (codeExt g H (zData g).1 (lcT g) I J P)

theorem sectionBase (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (e : EqT R Γ (fiber c b) Z) :
    EqT R Γ (arr (fiber c b) loops) (arr Z loops) :=
  g.arrEq (fTy g h (basePt g)) (zz g) (ltTy g) e

abbrev moved (c : Expr) := tr S (motive c) b b loop L
theorem movedT (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (e : EqT R Γ (fiber c b) Z) : Term R Γ (moved c) (arr Z loops) :=
  cv (moveD g h (basePt g) (basePt g) (ell g)
    (cv (funL g) (rev (sectionBase g h e)))) (sectionBase g h e)

theorem evalBase (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (e : EqT R Γ (fiber c b) Z) (i : Term R Γ f (arr Z loops)) (m : Term R Γ n Z) :
    EqM R Γ (ev (fiber c b) loops f n) (ev Z loops f n) loops :=
  g.appEq (fTy g h (basePt g)) (ltTy g) (zz g) (ltTy g)
    (cv i (rev (sectionBase g h e))) i (cv m (rev e)) m (CircleRules.same (cv m (rev e)))
    e (CircleRules.same (ltTy (g.ext (fTy g h (basePt g)))))
    (CircleRules.same (cv i (rev (sectionBase g h e))))

def Monodromy (R : Rules) (Γ : Ctx) (c : Expr) :=
  ∀ {n}, Term R Γ n Z → Inh R Γ (ident Z (go c n) (next n))
/-- Use forward transport after inverse transport to recover the original integer. -/
theorem overAt (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (e : EqT R Γ (fiber c b) Z) (F : Monodromy R Γ c) (m : Term R Γ n Z) :
    Inh R Γ (ident loops (ev Z loops (moved c) n) (power n)) := by
  have a := fTy g h (basePt g)
  have A := sectionBase g h e
  have N := cv m (rev e)
  have M := movedT g h e
  have L' := cv (funL g) (rev A)
  have l := cv M (rev A)
  obtain ⟨w,t⟩ := transport g.inc g.ok h (basePt g) (basePt g) (ell g) L' N
  have V := moveF g h (basePt g) (basePt g) (bt g) N
  have v := cv V e
  have i := g.eval a (ltTy g) L' V
  have j := powT g v
  have k := appT g j (ell g)
  have s := g.eval (zz g) (ltTy g) M m
  have E := g.idEq (ltTy g) (g.eval a (ltTy g) l N) (appT g i (ell g)) s k
    (evalBase g h e M m) (apAppend g i j (evalBase g h e (funL g) v) (cl R))
  have G := moveF g h (basePt g) (basePt g) (ell g) V
  have r := changeId g a (zz g) e G N (circleCalc g h N).2.2.1
  have y := nextT g v
  obtain ⟨_,p⟩ := concatH g (zz g) y (cv G e) m (flipH g (zz g) (cv G e) y (F v)) r
  have X := powT g y
  exact concatH g (ltTy g) s k (powT g m) ⟨_,cv t E⟩
    (concatH g (ltTy g) k X (powT g m) (flipH g (ltTy g) X k (shiftH g v))
      ⟨_,g.actT (zz g) y (ltTy g) (funL g) m p⟩)


abbrev classifier (p : Expr) := recursor univ zCode p
theorem upClassifier (p : Expr) : up 1 (classifier p) = classifier (up 1 p) := by
  have e := (stable (fun i => var (i+1)) univ zCode p univ).2.2.2.2.2.2.2.2.2.1
  simp only [shiftVar] at e
  exact e
theorem upMoved (c : Expr) : up 1 (moved c) = moved (up 1 c) := by
  unfold moved
  rw [← shiftVar,subtr,subMot,shiftVar c]; rfl

def UniverseAction (R : Rules) (Γ : Ctx) (p : Expr) :=
  ∀ {n}, Term R Γ n Z → Inh R Γ (ident Z (moveU p n) (next n))

/-- Reindex the univalence path together with its evaluation law. The path
is independent of the integer slot, including after weakening. -/
theorem stablePath (g : Context R Γ) (H : Term R Γ u univalence) :
    ∃ p, Term R Γ p P ∧ UniverseAction R Γ p ∧ UniverseAction R (src :: Γ) (up 1 p) := by
  have a := IdToEquiv.formation.2 (Γ := []) ⟨.empty⟩
  have v := IntSet.nextValid (C04_02.same a)
  obtain ⟨p,i,t,j⟩ := uaLoop v (u := var 0) (D03_01.ret (C04_02.vz a) (upUni 1)).1
  have z := zTy v
  have l := C04_02.wkM z.1 (C04_02.same j)
  rw [upId,← shiftVar (IdToEquiv.transportMap _ _ _),IdToEquiv.sMap,shiftVar p] at l
  have r := evalTransport (IntSet.nextValid z) (p := up 1 p)
    (C04_02.wkM z.1 (C04_02.same i)) ⟨_,l.1⟩ (C04_02.vz z.1)
  have action {Δ} (h : Context R Δ) (σ : Nat → Expr) (k : Term R Δ (σ 0) univalence) :
      UniverseAction R Δ (subst σ p) := by
    intro n m
    let τ : Nat → Expr := fun j => Nat.casesOn j n σ
    have s : Fits R [Z,univalence] Δ τ := by
      intro j
      refine Fin.cases ?_ (Fin.cases ?_ (fun b => Fin.elim0 b)) j
      · exact m
      · change Term R Δ (σ 0) (subst τ (up 2 univalence))
        rwa [upUni,subUni]
    have e := specializeH h (IntSet.nextValid z) s r
    have w : subst τ (up 1 p) = subst σ p := by rw [up,sr]
    simp only [subId,subtr,subEv,subVar,w] at e
    exact e
  let σ := env 0 [u]
  have K : Fits R [univalence] Γ σ := by
    intro j
    refine Fin.cases ?_ (fun b => Fin.elim0 b) j
    change Term R Γ u (subst σ (up 1 univalence))
    rwa [upUni,subUni]
  refine ⟨subst σ p,specializeT g v K i,action g σ H,?_⟩
  have d := elTy g (zData g).1
  have h := g.wm d H
  rw [upUni] at h
  rw [up,rs]
  intro n m
  exact action (g.ext d) (fun j => up 1 (σ j)) h m

theorem classified (g : Context R Γ) (i : Term R Γ p P) (r : UniverseAction R Γ p) :
    Term R Γ (classifier p) (arr S univ) ∧
    EqM R Γ (baseCode (classifier p)) zCode univ ∧
    EqT R Γ (fiber (classifier p) b) Z ∧ Monodromy R Γ (classifier p) := by
  have z := (zData g).1
  obtain ⟨c,e,l⟩ := CircleRules.recursion g.inc g.ok (univTy g) z i
  have a := g.eval (stype g) (univTy g) c (basePt g)
  exact ⟨c,e,trans (elEq g a z e) (closedEq g),fun m => forwardLaw g c e i l m (r m)⟩

theorem coherence (g : Context R Γ) (H : Term R Γ u univalence)
    (i : Term R Γ p P) (h : Term R Γ (classifier p) (arr S univ))
    (e : EqT R Γ (fiber (classifier p) b) Z) (r : UniverseAction R (src :: Γ) (up 1 p)) :
    Inh R Γ (over (motive (classifier p)) L) := by
  have a := elTy g (zData g).1
  have G := g.ext a
  obtain ⟨c,_,E,F⟩ := classified G (p := up 1 p) (g.wm a i) r
  have n : Term R _ (var 0) src := g.vz a
  have k := overAt G c E F (cv n (closedEq G))
  have M := movedT g h e
  have v := loopExt g H M (funL g) (by rw [upMoved,upClassifier]; exact k)
  unfold over
  rw [atMot]
  exact changeId g (g.funTy (zz g) (ltTy g)) (g.funTy (fTy g h (basePt g)) (ltTy g))
    (rev (sectionBase g h e)) M (funL g) v


theorem encT (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (e : EqT R Γ (fiber c b) Z) (i : Term R Γ x S) (k : Term R Γ p (pathsTo x)) :
    Term R Γ (enc c x p) (fiber c x) :=
  moveF g h (basePt g) i k (cv (pt g (zt g)) (rev e))
theorem sectionT (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (j : Term R Γ d (pi S (motive c))) (i : Term R Γ x S) :
    Term R Γ (app S (motive c) d x) (arr (fiber c x) (pathsTo x)) := by
  rw [← atMot]
  exact g.form (.app S (motive c) d x) args![stype g,motTy g h,j,i]
theorem valT (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (j : Term R Γ d (pi S (motive c))) (i : Term R Γ x S) (m : Term R Γ n (fiber c x)) :
    Term R Γ (value c d x n) (pathsTo x) :=
  g.eval (fTy g h i) (pathsTy g i) (sectionT g h j i) m

def retractAt (c d x p : Expr) := ident (pathsTo x) (value c d x (enc c x p)) p
theorem subRetract (σ : Nat → Expr) (c d x p : Expr) :
    subst σ (retractAt c d x p) = retractAt (subst σ c) (subst σ d) (subst σ x) (subst σ p) := by
  simp only [retractAt,pathsTo,value,enc,fiber,subId,subEv,subapp,subMot,subtr,
    subFam,IdToEquiv.sEl]
  rfl
theorem retractTy (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (e : EqT R Γ (fiber c b) Z) (j : Term R Γ d (pi S (motive c)))
    (i : Term R Γ x S) (k : Term R Γ p (pathsTo x)) :
    Typ R Γ (retractAt c d x p) :=
  g.ids (pathsTy g i) (valT g h j i (encT g h e i k)) k

theorem retractBase (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (e : EqT R Γ (fiber c b) Z) (j : Term R Γ d (pi S (motive c)))
    (r : EqM R Γ (app S (motive c) d b) L (arr (fiber c b) loops)) :
    Inh R Γ (retractAt c d b (refl S b)) := by
  have a := basePt g
  have n := pt g (zt g)
  have v := encT g h e a (rt g)
  have z := moveBeta g (famTy g h) a (u := pos zero) (by rw [atFam];exact cv n (rev e))
  rw [atFam] at z
  have D := fTy g h a
  have s := g.appEq D (ltTy g) (zz g) (ltTy g) (sectionT g h j a) (funL g) v n z e
    (CircleRules.same (ltTy (g.ext D))) r
  exact ⟨_,g.witness (ltTy g) (valT g h j a v) (rt g) (trans s (pzero g))⟩

theorem firstHomotopy (g : Context R Γ) (h : Term R Γ c (arr S univ))
    (e : EqT R Γ (fiber c b) Z) (j : Term R Γ d (pi S (motive c)))
    (r : EqM R Γ (app S (motive c) d b) L (arr (fiber c b) loops))
    (i : Term R Γ x S) (k : Term R Γ p (pathsTo x)) :
    Inh R Γ (retractAt c d x p) := by
  have a := stype g
  have t := basePt g
  have G := g.jc a t
  have J := g.lm a t j
  rw [upPi,C04_02.underMore 1,upM,upM,← upMore] at J
  have E := (g.ext a).weakEq (g.slotT a t) (g.weakEq a e)
  rw [← upMore,upF] at E
  have D := retractTy G (g.lm a t h) E J (g.endT a t) (g.edgeT a t)
  obtain ⟨w,v⟩ := retractBase g h e j r
  have L0 := g.J a t D (t := w) (by
    simp only [inst,subRetract,subVar,sub2,env0,env1]; exact v) i k
  simp only [inst,subRetract,subVar,sub2,env0,env1] at L0
  exact ⟨_,L0⟩

theorem decoding : Expected.decoding := by
  intro R Γ u inc v H
  let g : Context R Γ := ⟨inc,v⟩
  obtain ⟨p,i,F,W⟩ := stablePath g H
  obtain ⟨h,z,e,K⟩ := classified g i F
  obtain ⟨q,Q⟩ := coherence g H i h e W
  have l := sectionBase g h e
  obtain ⟨j,r,_⟩ := inductionRule inc v (motTy g h) (d := L)
    (by rw [atMot];exact cv (funL g) (rev l)) Q
  rw [atMot] at r
  refine ⟨p,i,h,z,e,fun m => ⟨K m,reverseLaw g h e (fun n => K n) m⟩,
    q,Q,j,⟨.convertEq (choice r) (choice l)⟩,?_⟩
  intro x y a b0
  exact ⟨encT g h e a b0,firstHomotopy g h e j r a b0⟩

end PC2D1.FND04.TheoryT.LoopDecode

