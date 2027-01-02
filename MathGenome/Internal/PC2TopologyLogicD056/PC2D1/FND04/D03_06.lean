import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.IntSet
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CircleRules
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Univalence

namespace PC2D1.FND04.TheoryT.D03_06
open Expr Syntax Judgment PathOps LiftT C04_01 C04_02 IntSet D03_02
open D03_01 (roundTrip)
open IdToEquiv (decoded arrow codePath transportMap univalence)
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {Γ Δ : Ctx} {A B f g x y z n p q u t : Expr}

theorem arrRel (d : Ty Γ A B) : Ty Γ (arr A A) (arr B B) :=
  relpi (ok (same d.1)) d (wk d.1 d)

theorem evRel (d : Ty Γ A B) (i : M Γ f (arr A A)) (j : Tm Γ x y A) :
    Tm Γ (ev A A f x) (ev B B f y) A := by
  simpa only [dropUp] using! relapp (ok (same d.1)) d (wk d.1 d) i j

theorem trip (d : Ty Γ A B) (i : M Γ f (arr A A)) (j : M Γ g (arr A A))
    (h : Holds Γ (roundTrip A A f g)) : Holds Γ (roundTrip B B f g) := by
  obtain ⟨w,r⟩ := h
  have a := same d.1
  have e := wk d.1 d
  have k := evRel e (wkF a j) (evRel e (wkF a i) (vz d.1))
  exact ⟨w,castTm (relpi (ok a) d (relident (nextValid a) e k (vz d.1))) r⟩

abbrev D := el zCode
theorem decodeZ (v : T (valid Γ)) : Ty Γ Z D :=
  ⟨(small v).1,(decoded (same (small v).2.1)).1,
    ⟨.symmetric (Classical.choice (small v).2.2)⟩⟩

theorem uaLoop (v : T (valid Γ)) (h : T (tm Γ u univalence)) :
    ∃ p, T (tm Γ p (codePath zCode zCode)) ∧
      Holds Γ (ident (arr D D) (transportMap zCode zCode p) forward) := by
  have d := decodeZ v
  have a := same d.2.1
  have i := same (maps v).1
  have j := same (maps v).2.1
  have k := same (castTm (arrRel d) i.1)
  have l := castTm (arrRel d) j.1
  obtain ⟨w,r⟩ := fromInverseThm a.1 a.1 k.1 l
    (trip d i j (inverseLaws v).1) (trip d j i (inverseLaws v).2.1)
  have c := same (small v).2.1
  have H : D03_01.Base Γ (arr D D) (IdToEquiv.eqFam D D) forward w :=
    ⟨arrow a a,IdToEquiv.famY a a,k,by rw [IdToEquiv.instFam]; exact same r⟩
  obtain ⟨s,b⟩ := (Univalence.construction h c.1 c.1).2 H.start.1
  have m := evalT (idT (reluniv v) c c) (IdToEquiv.codesY c c)
    (same (IdToEquiv.codes c.1 c.1).1) (same s)
  have proj := apRel H.total H.tyA H.projT m H.start (same b)
  have e := via H.tyA (symM (H.projEq m)) (symM (chain (H.projEq H.start)
    (D03_01.first H.tyA H.fam k H.val))) ⟨_,proj.1⟩
  have z := IdToEquiv.projected c c m
  have t := IdToEquiv.trMapT c c (same s)
  exact ⟨_,s,appendPath H.tyA t z k
    (reversePath H.tyA z t (IdToEquiv.agrees c c (same s))) e⟩

def pull (A f : Expr) := el (ev (up 1 A) univ (up 1 f) (var 0))
def universal := el (var 0)
def compareTy (A f x y p n : Expr) :=
  ident (el (ev A univ f y)) (tr A (pull A f) x y p n)
    (tr univ universal (ev A univ f x) (ev A univ f y) (ap A univ f x y p) n)

open IdToEquiv (sEl sU)
theorem subPull (σ : Nat → Expr) (A f : Expr) :
    subst (liftSub σ) (pull A f) = pull (subst σ A) (subst σ f) := by
  simp only [pull,sEl,subEv,comm01,sU,subVar,liftZero]
theorem atPull (A f x : Expr) : inst (pull A f) [x] = el (ev A univ f x) := by
  simp only [inst,pull,sEl,subEv,D03_01.dropOne,sU,subVar,env0]
theorem universeFam (v : T (valid Γ)) : Y (univ :: Γ) universal :=
  IdToEquiv.decoded (vz (reluniv v).1)
theorem pullTy (a : Y Γ A) (c : M Γ f (arr A univ)) :
    Y (A :: Γ) (pull A f) := IdToEquiv.decoded (evFresh a (reluniv (ok a)) c)

theorem compareForm (a : Y Γ A) (c : M Γ f (arr A univ))
    (i : M Γ x A) (j : M Γ y A) (k : M Γ p (ident A x y))
    (m : M Γ n (el (ev A univ f x))) : Y Γ (compareTy A f x y p n) := by
  have d := reluniv (ok a)
  have l := evalT a d c i
  have r := evalT a d c j
  have e := trRel a (pullTy a c) i (D03_01.ret m (atPull A f x).symm) j k
  exact idT (IdToEquiv.decoded r) (D03_01.ret e (atPull A f y))
    (trRel d (universeFam (ok a)) l m r (apRel a d c i j k))

theorem compareProof (a : Y Γ A) (c : M Γ f (arr A univ))
    (i : M Γ x A) (j : M Γ y A) (k : M Γ p (ident A x y))
    (m : M Γ n (el (ev A univ f x))) : Holds Γ (compareTy A f x y p n) := by
  have d := reluniv (ok a)
  have l := evalT a d c i
  have e := trBeta a (pullTy a c) i (D03_01.ret m (atPull A f x).symm)
  rw [atPull] at e
  have r := trRel d (universeFam (ok a)) l m l (apBeta a d c i)
  have zero : Holds Γ (compareTy A f x x (refl A x) n) :=
    path (IdToEquiv.decoded l) (chain e (symM (chain r (trBeta d (universeFam (ok a)) l m))))
  have C := liftM a i c
  rw [CircleRules.upArr] at C
  have N := liftM a i m
  change M _ _ (el (up 2 (ev A univ f x))) at N
  rw [upEv] at N
  have mot := compareForm (liftY a i a) C (liftM a i i) (endpoint a i) (edge a i) N
  have ins (p y : Expr) : inst (compareTy (up 2 A) (up 2 f) (up 2 x)
      (var 1) (var 0) (up 2 n)) [p,y] = compareTy A f x y p n := by
    simp only [inst,compareTy,subId,sEl,subEv,subtr,subPull,subap,sU,sub2,subVar,env1,env0]
    rfl
  exact (ins p y) ▸ Jholds a i j k mot (by rw [ins]; exact zero)


variable {R : Rules}
open CircleRules (Context Includes)
abbrev Term := CircleRules.M
abbrev Inh (R : Rules) (Γ : Ctx) (A : Expr) := ∃ t, Term R Γ t A
def slots (Γ Δ : Ctx) (σ : Nat → Expr) :=
  (List.finRange Γ.length).map (fun i => tm Δ (σ i.val) (subst σ (up (i.val+1) Γ[i])))
def Fits (R : Rules) (Γ Δ : Ctx) (σ : Nat → Expr) :=
  ∀ i : Fin (slots Γ Δ σ).length, Provable R (slots Γ Δ σ)[i]

theorem liftBase (g : Context R Δ) {j} (h : T j) : Provable R j :=
  weakenRules g.inc.1 g.inc.2.1 h

theorem specializeT (g : Context R Δ) {σ} (v : T (valid Γ)) (s : Fits R Γ Δ σ)
    (h : T (tm Γ t A)) : Term R Δ (subst σ t) (subst σ A) :=
  CircleRules.add g.inc (.reindex Γ Δ σ t (some A))
    (Fin.cases (liftBase g v) (Fin.cases g.ok (Fin.cases (liftBase g h) s)))

theorem specializeH (g : Context R Δ) {σ} (v : T (valid Γ)) (s : Fits R Γ Δ σ)
    (h : Holds Γ A) : Inh R Δ (subst σ A) := by
  obtain ⟨t,i⟩ := h
  exact ⟨_,specializeT g v s i⟩

theorem closedT (g : Context R Δ) (h : T (tm [] t A)) :
    Term R Δ t A := by
  have r := specializeT g (Γ := []) (σ := var) ⟨.empty⟩ (fun i => Fin.elim0 i) h
  rwa [varSub,varSub] at r

theorem closedEq (g : Context R Δ) : CircleRules.EqT R Δ D Z := by
  have v : T (valid []) := ⟨.empty⟩
  have h := CircleRules.add g.inc (.reindexEq [] Δ var D Z none)
    (Fin.cases (liftBase g v) (Fin.cases g.ok (Fin.cases
      (liftBase g (small v).2.2) (fun i => Fin.elim0 i))))
  rwa [varSub,varSub] at h

theorem evalPath (a : Y Γ A) (i : M Γ f (arr A A)) (j : M Γ g (arr A A))
    (l : Holds Γ (ident (arr A A) f g)) (m : M Γ n A) :
    Holds Γ (ident A (ev A A f n) (ev A A g n)) := by
  have d := arrow a a
  have b := evalT (wk d.1 a) (wk d.1 a) (by rw [← upArr]; exact vz d.1) (wkM d.1 m)
  have e := mapBody d a b i j l
  simp only [inst,subEv,D03_01.dropOne,subVar,env0] at e
  exact e

theorem evalTransport (v : T (valid Γ)) (s : M Γ p (codePath zCode zCode))
    (l : Holds Γ (ident (arr D D) (transportMap zCode zCode p) forward))
    (m : M Γ n Z) :
    Holds Γ (ident Z (tr univ universal zCode zCode p n) (ev Z Z forward n)) := by
  have d := decodeZ v
  have a := same d.2.1
  have c := same (small v).2.1
  have i := same (maps v).1
  have r := evalPath a (IdToEquiv.trMapT c c s) (changeM (arrRel d) i) l (changeM d m)
  have w := nextValid a
  have B := trRel (reluniv w) (universeFam w) (same (small w).2.1)
    (u := var 0) (V := var 0) (vz a.1) (same (small w).2.1) (wkM a.1 s)
  have e := IntSet.beta a a B (changeM d m)
  simp only [inst,subtr,D03_01.dropOne,subVar,env0] at e
  have rev : Ty Γ D Z := ⟨d.2.1,d.1,(small v).2.2⟩
  obtain ⟨t,h⟩ := r
  exact ⟨t,castTm (relident v rev e (evRel rev (changeM (arrRel d) i) (changeM d m))) h⟩


abbrev P := codePath zCode zCode
abbrev moveU (p n : Expr) := tr univ universal zCode zCode p n
theorem subUni (σ : Nat → Expr) : subst σ univalence = univalence := by
  change subst σ (pi univ (pi univ (Univalence.atCodes (var 1) (var 0)))) = _
  simp only [D03_02.spi,sU,Univalence.substCodes,subVar,liftZero,liftSucc]
  rfl
theorem upUni (k : Nat) : up k univalence = univalence := by
  rw [up,← varSub (rename _ _),sr,subUni]


theorem uaAction (g : Context R Δ) (h : Term R Δ u univalence) :
    ∃ p, Term R Δ p P ∧ ∀ {n}, Term R Δ n Z →
      Inh R Δ (ident Z (moveU p n) (ev Z Z forward n)) := by
  have a := IdToEquiv.formation.2 (Γ := []) ⟨.empty⟩
  have v := nextValid (same a)
  obtain ⟨p,s,w,r⟩ := uaLoop v (u := var 0) (D03_01.ret (vz a) (upUni 1)).1
  have L : Fits R [univalence] Δ (env 0 [u]) := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    change Term R Δ u (subst (env 0 [u]) (up 1 univalence))
    rwa [upUni,subUni]
  refine ⟨_,specializeT g v L s,?_⟩
  intro n m
  have d := zTy v
  have e := wkM d.1 (same r)
  rw [upId,← shiftVar (transportMap _ _ _),IdToEquiv.sMap,shiftVar p] at e
  have b := evalTransport (nextValid d) (p := up 1 p) (wkM d.1 (same s)) ⟨_,e.1⟩ (vz d.1)
  have K : Fits R [Z,univalence] Δ (env 0 [n,u]) := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
    · exact m
    · change Term R Δ u (subst (env 0 [n,u]) (up 2 univalence))
      rwa [upUni,subUni]
  have t := specializeH g (nextValid d) K b
  simp only [subId,subtr,subEv,envUp,subVar,env0] at t
  exact t

theorem changeLoop (g : Context R Δ) (i : Term R Δ p P) (j : Term R Δ q P)
    (l : Inh R Δ (ident P p q)) (m : Term R Δ n Z) :
    Term R Δ (moveU p n) Z ∧ Term R Δ (moveU q n) Z ∧
    Inh R Δ (ident Z (moveU p n) (moveU q n)) := by
  obtain ⟨w,r⟩ := l
  have pty {Γ} (v : T (valid Γ)) : Y Γ P :=
    idT (reluniv v) (same (small v).2.1) (same (small v).2.1)
  have a := pty (nextValid (zTy (Γ := []) ⟨.empty⟩))
  have b := pty (nextValid a)
  have d := idT (pty (nextValid b)) (wkM b.1 (vz a.1)) (vz b.1)
  have v := nextValid d
  have K : Fits R [ident P (var 1) (var 0),P,P,Z] Δ (env 0 [w,q,p,n]) := by
    intro k
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) k
    · exact r
    · exact j
    · exact i
    · exact m
  have x : M _ (var 2) P := wkM d.1 (wkM b.1 (vz a.1))
  have y : M _ (var 1) P := wkM d.1 (vz b.1)
  have z : M _ (var 3) D := changeM (decodeZ v) (same ⟨.lookup (i := 3) (A := Z) (Classical.choice v) rfl⟩)
  have c := same (small v).2.1
  have U := reluniv v
  have B := universeFam v
  have F := mapTransport U B c c x y z ⟨_,(vz d.1).1⟩
  have e : Ty _ D Z := ⟨(decodeZ v).2.1,(small v).1,(small v).2.2⟩
  have X := trRel U B c z c x
  have Y' := trRel U B c z c y
  obtain ⟨t,h⟩ := F
  exact ⟨specializeT g v K (castTm e X.1), specializeT g v K (castTm e Y'.1),
    specializeH g v K ⟨t,castTm (relident v e X Y') h⟩⟩


open CircleRules (S b loop)
abbrev baseCode (f : Expr) := ev S univ f b
abbrev go (f n : Expr) := tr S (family f) b b loop n
abbrev back (f n : Expr) := tr S (family f) b b (inv S b b loop) n
abbrev actionCode (f : Expr) := ap S univ f b b loop

theorem getVar (v : T (valid Γ)) (i : Nat) (A : Expr) (h : Γ[i]? = some A) :
    M Γ (var i) (up (i+1) A) := same ⟨.lookup (Classical.choice v) h⟩

/-- Instantiate the pullback calculation and inverse transport in a single
generic context of a small type, a classifier, a point, a loop and a value. -/
theorem circleCalc (g : Context R Δ) (c : Term R Δ f (arr S univ))
    (m : Term R Δ n (el (baseCode f))) :
    Term R Δ (go f n) (el (baseCode f)) ∧
    Term R Δ (back f n) (el (baseCode f)) ∧
    Inh R Δ (ident (el (baseCode f)) (go f (back f n)) n) ∧
    Inh R Δ (compareTy S f b b loop n) := by
  have U := reluniv (Γ := []) ⟨.empty⟩
  have a := IdToEquiv.decoded (vz U.1)
  have F := arrow a (reluniv (ok a))
  have X := wk F.1 a
  have L := idT (wk X.1 X) (vz X.1) (vz X.1)
  have v := nextValid L
  have A := IdToEquiv.decoded (getVar v 3 univ rfl)
  have C := getVar v 2 (arr (el (var 0)) univ) rfl
  have I := getVar v 1 (el (var 1)) rfl
  have N := IdToEquiv.decoded (evalT A (reluniv v) C I)
  have V := nextValid N
  have W := IdToEquiv.decoded (getVar V 4 univ rfl)
  have J := getVar V 2 (el (var 1)) rfl
  have E := getVar V 1 (ident (el (var 2)) (var 0) (var 0)) rfl
  have H := getVar V 3 (arr (el (var 0)) univ) rfl
  have B := pullTy W H
  have M0 := D03_01.ret (vz N.1) (atPull (el (var 4)) (var 3) (var 2)).symm
  obtain ⟨o,_,i,k⟩ := CircleRules.generators g.inc g.ok
  have K : Fits R _ Δ (env 0 [n,loop,b,f,CircleRules.code]) :=
    (show Fits R [el (ev (el (var 3)) univ (var 2) (var 1)),
        ident (el (var 2)) (var 0) (var 0),el (var 1),arr (el (var 0)) univ,univ]
        Δ (env 0 [n,loop,b,f,CircleRules.code]) from by
      intro j
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
        (Fin.cases ?_ (fun l => Fin.elim0 l))))) j
      · exact m
      · exact k
      · exact i
      · exact c
      · exact o)
  exact ⟨specializeT g V K (trRel W B J M0 J E).1,
    specializeT g V K (trRel W B J M0 J (invRel W J J E)).1,
    specializeH g V K (invTr W.1 B.1 J.1 J.1 E.1 M0.1),
    by
      have r := specializeH g V K (compareProof W H J J E (vz N.1))
      simp only [compareTy,subId,subtr,subPull,subap,subEv,sU,sEl,subVar] at r
      exact r⟩


open CircleRules (cv rev)
open Classical (choice)

theorem univTy (g : Context R Δ) : CircleRules.Ty R Δ univ :=
  g.form .univ (fun i => Fin.elim0 i)
theorem elTy (g : Context R Δ) (i : Term R Δ x univ) : CircleRules.Ty R Δ (el x) :=
  g.form (.el x) (Fin.cases i (fun j => Fin.elim0 j))
theorem elEq (g : Context R Δ) (i : Term R Δ x univ) (j : Term R Δ y univ)
    (e : CircleRules.E R Δ x y univ) : CircleRules.EqT R Δ (el x) (el y) :=
  ⟨.congr (g.inc.1 _) (.el x) (.el y) rfl (choice g.ok)
    (Fin.cases (choice i) (fun l => Fin.elim0 l))
    (Fin.cases (choice j) (fun l => Fin.elim0 l))
    (Fin.cases (choice e) (fun l => Fin.elim0 l))⟩

theorem moveEq (g : Context R Δ) (i : Term R Δ x univ) (j : Term R Δ y univ)
    (e : CircleRules.E R Δ x y univ) (m : Term R Δ n (el x)) (l : Term R Δ n (el y))
    (a : Term R Δ p (codePath x x)) (b : Term R Δ p (codePath y y)) :
    CircleRules.E R Δ (tr univ universal x x p n) (tr univ universal y y p n) (el x) ∧
    Term R Δ (tr univ universal x x p n) (el x) := by
  have U := univTy g
  have F : CircleRules.Ty R (univ :: Δ) universal := elTy (g.ext U) (g.vz U)
  have X := (g.ext U).wk (g.slotT U i) F
  have Y' := (g.ext U).wk (g.slotT U j) F
  refine ⟨?_,g.J U i X m i a⟩
  exact ⟨.congr (g.inc.1 _) (.based univ x (up 1 universal) n x p)
    (.based univ y (up 1 universal) n y p) rfl (choice g.ok)
    (Fin.cases (choice U) (Fin.cases (choice i) (Fin.cases (choice X) (Fin.cases (choice m)
      (Fin.cases (choice i) (Fin.cases (choice a) (fun k => Fin.elim0 k)))))))
    (Fin.cases (choice U) (Fin.cases (choice j) (Fin.cases (choice Y') (Fin.cases (choice l)
      (Fin.cases (choice j) (Fin.cases (choice b) (fun k => Fin.elim0 k)))))))
    (Fin.cases (.reflexive (choice U)) (Fin.cases (choice e) (Fin.cases (.reflexive (choice X))
      (Fin.cases (.reflexive (choice m)) (Fin.cases (choice e)
        (Fin.cases (.reflexive (choice a)) (fun k => Fin.elim0 k)))))))⟩

theorem concatH (g : Context R Δ) (d : CircleRules.Ty R Δ A)
    (i : Term R Δ x A) (j : Term R Δ y A) (k : Term R Δ z A)
    (l : Inh R Δ (ident A x y)) (r : Inh R Δ (ident A y z)) :
    Inh R Δ (ident A x z) := by
  obtain ⟨_,a⟩ := l
  obtain ⟨_,b⟩ := r
  exact ⟨_,g.joinPaths d i j k a b⟩

theorem flipH (g : Context R Δ) (d : CircleRules.Ty R Δ A)
    (i : Term R Δ x A) (j : Term R Δ y A) (l : Inh R Δ (ident A x y)) :
    Inh R Δ (ident A y x) := by
  obtain ⟨p,a⟩ := l
  have F := (g.jc d i).ids (g.ly d i d) (g.endT d i) (g.lm d i i)
  have H := g.J d i F (t := refl A x) (by
    simp only [inst,subId,sub2,subVar,env1]; exact g.rfT d i) j a
  simp only [inst,subId,sub2,subVar,env1] at H
  exact ⟨_,H⟩

theorem leftLaw (g : Context R Δ) (m : Term R Δ n Z) :
    Inh R Δ (ident Z (ev Z Z backward (ev Z Z forward n)) n) := by
  have a := zTy (Γ := []) ⟨.empty⟩
  have v := nextValid a
  have d := zTy v
  obtain ⟨h,k⟩ := (inverseLaws v).1
  have e := point d d (same (maps v).1) (same (maps v).2.1) (same k) (vz a.1)
  have L : Fits R [Z] Δ (env 0 [n]) := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    exact m
  exact specializeH g v L ⟨_,e.1⟩


theorem changeId (g : Context R Δ) (d : CircleRules.Ty R Δ A)
    (e : CircleRules.Ty R Δ B) (r : CircleRules.EqT R Δ A B)
    (i : Term R Δ x A) (j : Term R Δ y A) (l : Inh R Δ (ident A x y)) :
    Inh R Δ (ident B x y) := by
  obtain ⟨p,a⟩ := l
  exact ⟨p,cv a ⟨.congr (g.inc.1 _) (.ident A x y) (.ident B x y) rfl (choice g.ok)
    (Fin.cases (choice d) (Fin.cases (choice i) (Fin.cases (choice j) (fun n => Fin.elim0 n))))
    (Fin.cases (choice e) (Fin.cases (choice (cv i r)) (Fin.cases (choice (cv j r)) (fun n => Fin.elim0 n))))
    (Fin.cases (choice r) (Fin.cases (.reflexive (choice i)) (Fin.cases (.reflexive (choice j))
      (fun n => Fin.elim0 n))))⟩⟩

theorem zData (g : Context R Δ) :
    Term R Δ zCode univ ∧ CircleRules.Ty R Δ Z ∧
    Term R Δ forward (arr Z Z) ∧ Term R Δ backward (arr Z Z) := by
  have v : T (valid []) := ⟨.empty⟩
  have c := closedT g (small v).2.1
  have d := CircleRules.add g.inc (.reindex [] Δ var Z none)
    (Fin.cases (liftBase g v) (Fin.cases g.ok (Fin.cases
      (liftBase g (small v).1) (fun i => Fin.elim0 i))))
  rw [varSub] at d
  exact ⟨c,d,closedT g (maps v).1,closedT g (maps v).2.1⟩

theorem forwardLaw (g : Context R Δ) (c : Term R Δ f (arr S univ))
    (e : CircleRules.E R Δ (baseCode f) zCode univ)
    (p0 : Term R Δ p P) (r : Inh R Δ (ident P (actionCode f) p))
    (m : Term R Δ n Z) (l : Inh R Δ (ident Z (moveU p n) (ev Z Z forward n))) :
    Inh R Δ (ident Z (go f n) (ev Z Z forward n)) := by
  obtain ⟨z,d,F,_⟩ := zData g
  obtain ⟨_,a,i,k⟩ := CircleRules.generators g.inc g.ok
  have U := univTy g
  have x := g.eval a U c i
  have E : CircleRules.EqT R Δ (el (baseCode f)) Z :=
    ⟨.transitive (choice (elEq g x z e)) (choice (closedEq g))⟩
  have A := g.actT a i U c i k
  have B := cv A (g.idEq U x x z z e e)
  have N := cv m (rev E)
  obtain ⟨X,Y,H⟩ := changeLoop g B p0 r m
  obtain ⟨W,_,_,Q⟩ := circleCalc g c N
  obtain ⟨L,T0⟩ := moveEq g x z e N (cv m (rev (closedEq g))) A B
  obtain ⟨w,h⟩ := changeId g (elTy g x) d E W T0 Q
  have l0 : CircleRules.E R Δ _ _ Z := ⟨.convertEq (choice L) (choice E)⟩
  have v := cv W E
  have M := cv h (g.idEq d v (cv T0 E) v X (CircleRules.same v) l0)
  exact concatH g d v X (g.eval d d F m) ⟨_,M⟩
    (concatH g d X Y (g.eval d d F m) H l)

theorem reverseLaw (g : Context R Δ) (c : Term R Δ f (arr S univ))
    (E : CircleRules.EqT R Δ (el (baseCode f)) Z)
    (h : ∀ {n}, Term R Δ n Z → Inh R Δ (ident Z (go f n) (ev Z Z forward n)))
    (m : Term R Δ n Z) : Inh R Δ (ident Z (back f n) (ev Z Z backward n)) := by
  obtain ⟨_,d,F,G⟩ := zData g
  have N := cv m (rev E)
  have X := (circleCalc g c N).2.1
  have Y := (circleCalc g c X).1
  have i := cv X E
  have j := g.eval d d F i
  have k := cv Y E
  have a := changeId g (elTy g (g.eval (CircleRules.generators g.inc g.ok).2.1
    (univTy g) c (CircleRules.generators g.inc g.ok).2.2.1)) d E Y N (circleCalc g c N).2.2.1
  obtain ⟨_,r⟩ := concatH g d j k m (flipH g d k j (h i)) a
  have l := g.eval d d G j
  exact concatH g d i l (g.eval d d G m) (flipH g d l i (leftLaw g i))
    ⟨_,g.actT d j d G m r⟩

theorem integerTransport : Expected.integerTransport := by
  refine ⟨small,decidability,maps,inverseLaws,?_⟩
  intro R Γ u inc v h
  let g : Context R Γ := ⟨inc,v⟩
  obtain ⟨p,s,r⟩ := uaAction g h
  obtain ⟨z,_,_,_⟩ := zData g
  obtain ⟨_,a,i,_⟩ := CircleRules.generators inc v
  obtain ⟨c,e,l⟩ := CircleRules.recursion inc v (univTy g) z s
  let f := CircleRules.recursor univ zCode p
  have E : CircleRules.EqT R Γ (el (baseCode f)) Z :=
    ⟨.transitive (choice (elEq g (g.eval a (univTy g) c i) z e)) (choice (closedEq g))⟩
  have t := g.wm a c
  rw [upArr] at t
  have w := (g.ext a).eval (g.wk a a) (univTy (g.ext a)) t (g.vz a)
  have H {n} (m : Term R Γ n Z) := forwardLaw g c e s l m (r m)
  refine ⟨p,s,c,w,elTy (g.ext a) w,e,?_,fun m => ⟨H m,reverseLaw g c E H m⟩⟩
  change CircleRules.EqT R Γ (inst (pull S f) [b]) Z
  rwa [atPull]

end PC2D1.FND04.TheoryT.D03_06

