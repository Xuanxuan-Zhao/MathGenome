import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.IntSet
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D03_04

namespace PC2D1.FND04.TheoryT.IntSet
open Expr Syntax Judgment PathOps LiftT C04_01 C04_02 Hedberg D03_01 D03_02
open Classical (choice)
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
variable {Γ : Ctx} {A B x y n t l r z s D f g : Expr}

theorem zTy (v : T (valid Γ)) : Y Γ Z := relplus v (relnat v) (relnat v)
theorem posT (v : T (valid Γ)) (h : M Γ n nat) : M Γ (pos n) Z :=
  relleft v (relnat v) (relnat v) h
theorem negT (v : T (valid Γ)) (h : M Γ n nat) : M Γ (neg n) Z :=
  relright v (relnat v) (relnat v) h

theorem small : Expected.small := by
  intro Γ v
  have a := relcNat v
  have b := computation (.cPlus cNat cNat) v
    (Fin.cases a.1 (Fin.cases a.1 (fun i => Fin.elim0 i)))
  have c := computation .cNat v (fun i => Fin.elim0 i)
  exact ⟨(zTy v).1,(relcPlus v a a).1,
    ⟨.transitive (choice b.2.2) (choice (relplus v c c).2.2)⟩⟩

theorem beta (a : Y Γ A) (b : Y Γ B) (u : M (A :: Γ) t (up 1 B)) (h : M Γ x A) :
    Tm Γ (ev A B (lam A (up 1 B) t) x) (inst t [x]) B := by
  have e := computation (.beta A (up 1 B) t x) (ok a)
    (Fin.cases a.1 (Fin.cases (wk a.1 b).1 (Fin.cases u.1
      (Fin.cases h.1 (fun i => Fin.elim0 i)))))
  rw [dropUp] at e
  exact e

theorem sumRules (v : T (valid Γ)) (d : Y (Z :: Γ) D)
    (a : M (nat :: Γ) l (atNew 1 D (pos (var 0))))
    (b : M (nat :: Γ) r (atNew 1 D (neg (var 0)))) (h : M Γ n nat) :
    Tm Γ (cases nat nat D l r (pos n)) (inst l [n]) (inst D [pos n]) ∧
    Tm Γ (cases nat nat D l r (neg n)) (inst r [n]) (inst D [neg n]) := by
  have k := (relnat v).1
  constructor
  · exact computation (.left nat nat D l r n) v (Fin.cases k (Fin.cases k
      (Fin.cases d.1 (Fin.cases a.1 (Fin.cases b.1 (Fin.cases h.1 (fun i => Fin.elim0 i)))))))
  · exact computation (.right nat nat D l r n) v (Fin.cases k (Fin.cases k
      (Fin.cases d.1 (Fin.cases a.1 (Fin.cases b.1 (Fin.cases h.1 (fun i => Fin.elim0 i)))))))

theorem natRules (v : T (valid Γ)) (d : Y (nat :: Γ) D)
    (a : M Γ z (inst D [zero])) (b : M (D :: nat :: Γ) s (atNew 2 D (succ (var 1))))
    (h : M Γ n nat) :
    Tm Γ (natRec D z s zero) z (inst D [zero]) ∧
    Tm Γ (natRec D z s (succ n)) (inst s [natRec D z s n,n]) (inst D [succ n]) := by
  constructor
  · exact computation (.atZero D z s) v
      (Fin.cases d.1 (Fin.cases a.1 (Fin.cases b.1 (fun i => Fin.elim0 i))))
  · exact computation (.atSucc D z s n) v
      (Fin.cases d.1 (Fin.cases a.1 (Fin.cases b.1 (Fin.cases h.1 (fun i => Fin.elim0 i)))))

theorem nextValid (h : Y Γ A) : T (valid (A :: Γ)) := extendValid (ok h) h.1

def rise := pos (succ (var 0))
def fall := neg (succ (var 0))
def crossP := natRec Z (neg zero) (pos (var 1)) (var 0)
def crossM := natRec Z (pos zero) (neg (var 1)) (var 0)

theorem branches (v : T (valid Γ)) :
    M (nat :: Γ) rise Z ∧ M (nat :: Γ) fall Z ∧
    M (nat :: Γ) crossP Z ∧ M (nat :: Γ) crossM Z := by
  have w := nextValid (relnat v)
  have i := vz (relnat v).1
  have d := zTy (nextValid (relnat w))
  have j := wkM d.1 (vz (relnat w).1)
  exact ⟨posT w (relsucc w i), negT w (relsucc w i),
    relnatRec w d (negT w (relzero w)) (posT (nextValid d) j) i,
    relnatRec w d (posT w (relzero w)) (negT (nextValid d) j) i⟩

theorem functions (v : T (valid Γ)) :
    M Γ forward (arr Z Z) ∧ M Γ backward (arr Z Z) := by
  have w := nextValid (zTy v)
  have k := relnat w
  have d := zTy (nextValid (zTy w))
  obtain ⟨a,b,c,e⟩ := branches w
  exact ⟨rellam v (zTy v) (zTy w) (relcases w k k d a e (vz (zTy v).1)),
    rellam v (zTy v) (zTy w) (relcases w k k d c b (vz (zTy v).1))⟩

theorem equations (v : T (valid Γ)) (i : M Γ n nat) :
    Tm Γ (ev Z Z forward (neg zero)) (pos zero) Z ∧
    Tm Γ (ev Z Z backward (pos zero)) (neg zero) Z ∧
    Tm Γ (ev Z Z forward (pos n)) (pos (succ n)) Z ∧
    Tm Γ (ev Z Z forward (neg (succ n))) (neg n) Z ∧
    Tm Γ (ev Z Z backward (neg n)) (neg (succ n)) Z ∧
    Tm Γ (ev Z Z backward (pos (succ n))) (pos n) Z := by
  have w := nextValid (zTy v)
  have k := relnat w
  have d := zTy (nextValid (zTy w))
  obtain ⟨a,b,c,e⟩ := branches w
  have F {x} (h : M Γ x Z) : Tm Γ (ev Z Z forward x)
      (cases nat nat Z rise crossM x) Z :=
    beta (zTy v) (zTy v) (relcases w k k d a e (vz (zTy v).1)) h
  have G {x} (h : M Γ x Z) : Tm Γ (ev Z Z backward x)
      (cases nat nat Z crossP fall x) Z :=
    beta (zTy v) (zTy v) (relcases w k k d c b (vz (zTy v).1)) h
  obtain ⟨a',b',c',e'⟩ := branches v
  have L {x} (h : M Γ x nat) := sumRules v (zTy w) a' e' h
  have R {x} (h : M Γ x nat) := sumRules v (zTy w) c' b' h
  have u := zTy (nextValid (relnat v))
  have j := wkM u.1 (vz (relnat v).1)
  have p := natRules v u (negT v (relzero v)) (posT (nextValid u) j) i
  have m := natRules v u (posT v (relzero v)) (negT (nextValid u) j) i
  have o := relzero v
  have si := relsucc v i
  exact ⟨chain (F (negT v o)) (chain (L o).2 m.1),
    chain (G (posT v o)) (chain (R o).1 p.1),
    chain (F (posT v i)) (L i).1,
    chain (F (negT v si)) (chain (L si).2 m.2),
    chain (G (negT v i)) (R i).2,
    chain (G (posT v si)) (chain (R si).1 p.2)⟩

theorem maps : Expected.maps := by
  intro Γ v
  have a := equations v (relzero v)
  refine ⟨(functions v).1.1,(functions v).2.1,a.1.2.2,a.2.1.2.2,?_⟩
  intro n h
  obtain ⟨_,_,b,c,d,e⟩ := equations v (same h)
  exact ⟨(posT v (same h)).1,(negT v (same h)).1,b.2.2,c.2.2,d.2.2,e.2.2⟩


theorem abstractH (a : Y Γ A) (b : Y (A :: Γ) B) (h : Holds (A :: Γ) B) :
    Holds Γ (pi A B) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨_,(rellam (ok a) a b (same ht)).1⟩

theorem byNat (v : T (valid Γ)) (d : Y (nat :: Γ) D)
    (a : Holds Γ (inst D [zero])) (b : Holds (D :: nat :: Γ) (atNew 2 D (succ (var 1))))
    (h : M Γ n nat) : Holds Γ (inst D [n]) := by
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  exact ⟨_,(relnatRec v d (same ha) (same hb) h).1⟩

theorem bySign (v : T (valid Γ)) (d : Y (Z :: Γ) D)
    (a : Holds (nat :: Γ) (atNew 1 D (pos (var 0))))
    (b : Holds (nat :: Γ) (atNew 1 D (neg (var 0))))
    (h : M Γ x Z) : Holds Γ (inst D [x]) := by
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  exact ⟨_,(relcases v (relnat v) (relnat v) d (same ha) (same hb) h).1⟩

def law (f g x : Expr) := ident Z (ev Z Z g (ev Z Z f x)) x
theorem lawTy (v : T (valid Γ)) (h : M Γ x Z) :
    Y Γ (law forward backward x) ∧ Y Γ (law backward forward x) := by
  have a := zTy v
  obtain ⟨i,j⟩ := functions v
  exact ⟨idT a (evalT a a j (evalT a a i h)) h,
    idT a (evalT a a i (evalT a a j h)) h⟩

theorem twice (v : T (valid Γ)) (m : M Γ g (arr Z Z))
    (a : Tm Γ (ev Z Z f x) y Z) (b : Tm Γ (ev Z Z g y) x Z) :
    Holds Γ (law f g x) :=
  path (zTy v) (chain (relapp v (zTy v) (zTy (nextValid (zTy v))) m a) b)

theorem difficultSigns (v : T (valid Γ)) (h : M Γ n nat) :
    Holds Γ (law forward backward (neg n)) ∧ Holds Γ (law backward forward (pos n)) := by
  have w := nextValid (relnat v)
  have i := vz (relnat v).1
  obtain ⟨a,b,_⟩ := equations v (relzero v)
  constructor
  · have d := (lawTy w (negT w i)).1
    have u := nextValid d
    obtain ⟨_,_,_,c,e,_⟩ := equations u (wkM d.1 i)
    exact byNat v d (twice v (functions v).2 a b) (twice u (functions u).2 c e) h
  · have d := (lawTy w (posT w i)).2
    have u := nextValid d
    obtain ⟨_,_,c,_,_,e⟩ := equations u (wkM d.1 i)
    exact byNat v d (twice v (functions v).1 b a) (twice u (functions u).1 e c) h

theorem inverseLaws : Expected.inverseLaws := by
  intro Γ v
  have w := nextValid (zTy v)
  have x := vz (zTy v).1
  have j := vz (relnat w).1
  have u := nextValid (relnat w)
  obtain ⟨_,_,a,b,c,d⟩ := equations u j
  have L : Holds Γ (roundTrip Z Z forward backward) :=
    abstractH (zTy v) (lawTy w x).1
      (bySign w (lawTy (nextValid (zTy w)) (vz (zTy w).1)).1
        (twice u (functions u).2 a d) (difficultSigns u j).1 x)
  have R : Holds Γ (roundTrip Z Z backward forward) :=
    abstractH (zTy v) (lawTy w x).2
      (bySign w (lawTy (nextValid (zTy w)) (vz (zTy w).1)).2
        (difficultSigns u j).2 (twice u (functions u).1 c b) x)
  exact ⟨L,R,fromInverseThm (zTy v).1 (zTy v).1 (functions v).1.1 (functions v).2.1 L R⟩


theorem yes (a : Y Γ A) (h : Holds Γ A) : Holds Γ (decision A) := by
  obtain ⟨_,i⟩ := h
  exact ⟨_,(relleft (ok a) a (Hedberg.negT a) (same i)).1⟩

theorem no (a : Y Γ A) (h : Holds (A :: Γ) void) : Holds Γ (decision A) := by
  obtain ⟨_,i⟩ := abstractH a (relvoid (nextValid a)) h
  exact ⟨_,(relright (ok a) a (Hedberg.negT a) (same i)).1⟩

theorem transferDecision (a : Y Γ A) (b : Y Γ B) (d : Holds Γ (decision A))
    (p : Holds (A :: Γ) (up 1 B)) (q : Holds (B :: Γ) (up 1 A)) :
    Holds Γ (decision B) := by
  obtain ⟨t,ht⟩ := d
  obtain ⟨l,hl⟩ := yes (wk a.1 b) p
  have na := Hedberg.negT a
  have nb := wk na.1 b
  obtain ⟨g,hg⟩ := abstractH b (wk b.1 a) q
  have u := wkM nb.1 (wkM na.1 (same hg : M Γ g (arr B A)))
  have i := wk nb.1 (wk na.1 a)
  have j := wk nb.1 nb
  simp only [upArr] at u
  have k := evalT j i u (vz nb.1)
  have m := evalT i (relvoid (nextValid nb)) (wkM nb.1 (vz na.1)) k
  obtain ⟨r,hr⟩ := no nb ⟨_,m.1⟩
  have w := (decisionT a).1
  have e := relcases (l := l) (l' := l) (r := r) (r' := r)
    (ok a) a na (wk w (decisionT b))
    (by rw [fresh]; exact same hl) (by rw [fresh]; exact same hr) (same ht)
  rw [dropUp] at e
  exact ⟨_,e.1⟩

theorem assumePath (h : Y Γ A) : Holds (A :: Γ) (up 1 A) := ⟨_,(vz h.1).1⟩

theorem subFamily (v : T (valid Γ)) (k : Y Γ A) (d : Y (A :: Γ) D)
    (i : M Γ x A) (j : M Γ y A) (h : Holds Γ (ident A x y))
    (a : Ty Γ (inst D [x]) unit) (b : Ty Γ (inst D [y]) void) : Holds Γ void := by
  obtain ⟨_,hp⟩ := h
  have u := backTm a (relstar v).1
  exact ⟨_,castTm b (trRel k d i (same u) j (same hp)).1⟩

theorem decodeTag (v : T (valid Γ)) (h : Tm Γ t cUnit univ) :
    Ty Γ (el t) unit := by
  have a := relel v h
  have b := computation .cUnit v (fun i => Fin.elim0 i)
  exact ⟨a.1,b.2.1,⟨.transitive (choice a.2.2) (choice b.2.2)⟩⟩
theorem decodeOther (v : T (valid Γ)) (h : Tm Γ t cVoid univ) :
    Ty Γ (el t) void := by
  have a := relel v h
  have b := computation .cVoid v (fun i => Fin.elim0 i)
  exact ⟨a.1,b.2.1,⟨.transitive (choice a.2.2) (choice b.2.2)⟩⟩



theorem natApart (v : T (valid Γ)) (i : M Γ n nat)
    (h : Holds Γ (ident nat zero (succ n))) : Holds Γ void := by
  have w := nextValid (relnat v)
  have d := reluniv w
  have e := natRules v d (relcUnit v) (relcVoid (nextValid d)) i
  have k := reluniv (nextValid (relnat w))
  have u := relel w (relnatRec w k (relcUnit w) (relcVoid (nextValid k)) (vz (relnat v).1))
  exact subFamily v (relnat v) u (relzero v) (relsucc v i) h
    (decodeTag v e.1) (decodeOther v e.2)

theorem signApart (v : T (valid Γ)) (i : M Γ x nat) (j : M Γ y nat)
    (h : Holds Γ (ident Z (pos x) (neg y))) : Holds Γ void := by
  have w := nextValid (zTy v)
  have u := nextValid (relnat v)
  have e {n} (m : M Γ n nat) := sumRules v (reluniv w) (relcUnit u) (relcVoid u) m
  have k := nextValid (relnat w)
  have d := relel w (relcases w (relnat w) (relnat w) (reluniv (nextValid (zTy w)))
    (relcUnit k) (relcVoid k) (vz (zTy v).1))
  exact subFamily v (zTy v) d (posT v i) (negT v j) h
    (decodeTag v (e i).1) (decodeOther v (e j).2)

theorem succReflect (v : T (valid Γ)) (i : M Γ x nat) (j : M Γ y nat)
    (h : Holds Γ (ident nat (succ x) (succ y))) : Holds Γ (ident nat x y) := by
  have a := relnat v
  have w := nextValid a
  have d := relnat w
  have k := relnat (nextValid d)
  have u := relnatRec w k (relzero w) (wkM k.1 (vz d.1)) (vz a.1)
  have e {n} (m : M Γ n nat) := (natRules v d (relzero v) (wkM d.1 (vz a.1)) m).2
  exact via a (symM (e i)) (symM (e j))
    (mapBody a a u (relsucc v i) (relsucc v j) h)

theorem succDecision (v : T (valid Γ)) (i : M Γ x nat) (j : M Γ y nat)
    (h : Holds Γ (decision (ident nat x y))) :
    Holds Γ (decision (ident nat (succ x) (succ y))) := by
  have a := idT (relnat v) i j
  have b := idT (relnat v) (relsucc v i) (relsucc v j)
  have k := relnat (nextValid a)
  exact transferDecision a b h
    (mapBody k k (relsucc (nextValid k) (vz k.1)) (wkM a.1 i) (wkM a.1 j) (assumePath a))
    (succReflect (nextValid b) (wkM b.1 i) (wkM b.1 j) (assumePath b))


theorem zeroSucc (v : T (valid Γ)) (i : M Γ n nat) :
    Holds Γ (decision (ident nat zero (succ n))) := by
  have d := idT (relnat v) (relzero v) (relsucc v i)
  exact no d (natApart (nextValid d) (wkM d.1 i) (assumePath d))

theorem succZero (v : T (valid Γ)) (i : M Γ n nat) :
    Holds Γ (decision (ident nat (succ n) zero)) := by
  have d := idT (relnat v) (relsucc v i) (relzero v)
  have w := nextValid d
  exact no d (natApart w (wkM d.1 i) (reversePath (relnat w)
    (relsucc w (wkM d.1 i)) (relzero w) (assumePath d)))

theorem column (a : Y Γ A) (i : M Γ x A) :
    Y (A :: Γ) (decision (ident (up 1 A) (up 1 x) (var 0))) :=
  decisionT (idT (wk a.1 a) (wkM a.1 i) (vz a.1))

theorem row (a : Y Γ A) (i : M Γ x A) : Y Γ (decisionsFrom A x) :=
  relpi (ok a) a (column a i)

theorem zeroRow (v : T (valid Γ)) : Holds Γ (decisionsFrom nat zero) := by
  have a := relnat v
  have w := nextValid a
  have d := column (relnat w) (relzero w)
  have b := idT (relnat w) (relzero w) (relzero w)
  exact abstractH a (column a (relzero v))
    (byNat w d (yes b (path (relnat w) (relzero w)))
      (zeroSucc (nextValid d) (wkM d.1 (vz (relnat w).1))) (vz a.1))

theorem stepRow (v : T (valid Γ)) :
    Holds (decisionsFrom nat (var 0) :: nat :: Γ) (decisionsFrom nat (succ (var 1))) := by
  have a := relnat v
  have r := row (relnat (nextValid a)) (vz a.1)
  have w := nextValid r
  have i := wkM r.1 (vz a.1)
  have k := relnat w
  have u := nextValid k
  have j := wkM k.1 i
  have d := column (relnat u) (relsucc u j)
  have m := wkM d.1 (vz (relnat u).1)
  have l := wkM d.1 (wkM (relnat u).1 j)
  have b := wkM d.1 (wkM (relnat u).1 (wkM k.1 (vz r.1)))
  have p := nextValid d
  have t := relapp p (relnat p) (column (relnat p) l) b m
  exact abstractH k (column k (relsucc w i))
    (byNat u d (succZero u j) (succDecision p l m ⟨_,t.1⟩) (vz k.1))

theorem natDecision (v : T (valid Γ)) : Holds Γ (decEqType nat) := by
  have a := relnat v
  have w := nextValid a
  have k := relnat w
  exact abstractH a (row k (vz a.1))
    (byNat w (row (relnat (nextValid k)) (vz k.1)) (zeroRow w) (stepRow w) (vz a.1))

theorem natAt (v : T (valid Γ)) (i : M Γ x nat) (j : M Γ y nat) :
    Holds Γ (decision (ident nat x y)) := by
  obtain ⟨t,ht⟩ := natDecision v
  have a := relnat v
  have w := nextValid a
  have b := relapp v a (row (relnat w) (vz a.1)) (same ht) i
  have c : M Γ _ (decisionsFrom nat x) := b
  have e := relapp v a (column a i) c j
  simp only [inst,subDecision,subId,envUp,envNil,upZero,subVar,env0] at e
  exact ⟨_,e.1⟩


def forgetBody := cases nat nat nat (var 0) (var 0) (var 0)

theorem forgetT (v : T (valid Γ)) : M (Z :: Γ) forgetBody nat := by
  have w := nextValid (zTy v)
  have a := relnat w
  exact relcases w a a (relnat (nextValid (zTy w))) (vz a.1) (vz a.1) (vz (zTy v).1)

theorem forgetRules (v : T (valid Γ)) (i : M Γ x nat) :
    Tm Γ (inst forgetBody [pos x]) x nat ∧ Tm Γ (inst forgetBody [neg x]) x nat :=
  sumRules v (relnat (nextValid (zTy v))) (vz (relnat v).1) (vz (relnat v).1) i

theorem forgetPath (v : T (valid Γ)) (i : M Γ x Z) (j : M Γ y Z)
    {m n : Expr} (a : Tm Γ (inst forgetBody [x]) m nat)
    (b : Tm Γ (inst forgetBody [y]) n nat) (h : Holds Γ (ident Z x y)) :
    Holds Γ (ident nat m n) :=
  via (relnat v) (symM a) (symM b) (mapBody (zTy v) (relnat v) (forgetT v) i j h)

theorem sameSigns (v : T (valid Γ)) (i : M Γ x nat) (j : M Γ y nat) :
    Holds Γ (decision (ident Z (pos x) (pos y))) ∧
    Holds Γ (decision (ident Z (neg x) (neg y))) := by
  have a := idT (relnat v) i j
  have u := nextValid a
  have w := nextValid (relnat u)
  have k := vz (relnat u).1
  have d := natAt v i j
  constructor
  · have b := idT (zTy v) (posT v i) (posT v j)
    have r := nextValid b
    have l := wkM b.1 i
    have m := wkM b.1 j
    exact transferDecision a b d
      (mapBody (relnat u) (zTy u) (posT w k) (wkM a.1 i) (wkM a.1 j) (assumePath a))
      (forgetPath r (posT r l) (posT r m) (forgetRules r l).1 (forgetRules r m).1 (assumePath b))
  · have b := idT (zTy v) (negT v i) (negT v j)
    have r := nextValid b
    have l := wkM b.1 i
    have m := wkM b.1 j
    exact transferDecision a b d
      (mapBody (relnat u) (zTy u) (negT w k) (wkM a.1 i) (wkM a.1 j) (assumePath a))
      (forgetPath r (negT r l) (negT r m) (forgetRules r l).2 (forgetRules r m).2 (assumePath b))

theorem oppositeSigns (v : T (valid Γ)) (i : M Γ x nat) (j : M Γ y nat) :
    Holds Γ (decision (ident Z (pos x) (neg y))) ∧
    Holds Γ (decision (ident Z (neg x) (pos y))) := by
  have a := idT (zTy v) (posT v i) (negT v j)
  have b := idT (zTy v) (negT v i) (posT v j)
  have r := nextValid b
  exact ⟨no a (signApart (nextValid a) (wkM a.1 i) (wkM a.1 j) (assumePath a)),
    no b (signApart r (wkM b.1 j) (wkM b.1 i)
      (reversePath (zTy r) (negT r (wkM b.1 i)) (posT r (wkM b.1 j)) (assumePath b)))⟩

theorem signRows (v : T (valid Γ)) :
    Holds (nat :: Γ) (decisionsFrom Z (pos (var 0))) ∧
    Holds (nat :: Γ) (decisionsFrom Z (neg (var 0))) := by
  have w := nextValid (relnat v)
  have k := zTy w
  have u := nextValid k
  have i := vz (relnat v).1
  have j := wkM k.1 i
  have r := nextValid (relnat u)
  have l := wkM (relnat u).1 j
  have m := vz (relnat u).1
  have a := sameSigns r l m
  have b := oppositeSigns r l m
  exact ⟨abstractH k (column k (posT w i))
    (bySign u (column (zTy u) (posT u j)) a.1 b.1 (vz k.1)),
    abstractH k (column k (negT w i))
    (bySign u (column (zTy u) (negT u j)) b.2 a.2 (vz k.1))⟩

theorem intDecision (v : T (valid Γ)) : Holds Γ (decEqType Z) := by
  have a := zTy v
  have w := nextValid a
  have k := zTy w
  exact abstractH a (row k (vz a.1))
    (bySign w (row (zTy (nextValid k)) (vz k.1)) (signRows w).1 (signRows w).2 (vz a.1))

theorem decidability : Expected.decidability := by
  intro Γ v
  obtain ⟨t,ht⟩ := intDecision v
  exact ⟨natDecision v,⟨t,ht⟩,Truncation.decidableSetsThm (zTy v).1 ht⟩

end PC2D1.FND04.TheoryT.IntSet

