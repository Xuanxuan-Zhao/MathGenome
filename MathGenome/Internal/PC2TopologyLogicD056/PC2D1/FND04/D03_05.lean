import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D03_04

namespace PC2D1.FND04.TheoryT.D03_05
open Expr Syntax Judgment PathOps LiftT C04_01 C04_02 D03_01 D03_02 IdToEquiv WeakFunext Hedberg
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {Γ : Ctx} {A B C Z P a b z p f g h x y i u : Expr}

theorem subProp (σ : Nat → Expr) (P : Expr) :
    subst σ (propType P) = propType (subst σ P) := by
  simp only [propType, spi, subId, comm01, subVar, liftZero, liftSucc]
  rfl

theorem weakenProp (d : Y Γ C) (m : Holds Γ (propType P)) :
    Holds (C :: Γ) (propType (up 1 P)) := by
  obtain ⟨t,H⟩ := m
  have R := wkM d.1 (same H)
  rw [← shiftVar (propType P), subProp, shiftVar] at R
  exact ⟨_,R.1⟩

theorem identify (d : Y Γ P) (m : Holds Γ (propType P)) (l : M Γ x P) (r : M Γ y P) :
    Holds Γ (ident P x y) := by
  obtain ⟨t,H⟩ := m
  have h := relapp (ok d) d (Truncation.fromTy (wk d.1 d) (vz d.1)) (same H) l
  rw [Truncation.plugPaths] at h
  exact ⟨_,(Truncation.reachT d l h r).1⟩

theorem sectionsEqual (U : M Γ u univalence) (d : M Γ a univ)
    (k : M (el a :: Γ) b univ) (m : Holds (el a :: Γ) (propType (el b)))
    (l : M Γ f (pi (el a) (el b))) (r : M Γ g (pi (el a) (el b))) :
    Holds Γ (ident (pi (el a) (el b)) f g) := by
  have D := decoded d
  have K := decoded k
  have F := valueT D K l
  have G := valueT D K r
  obtain ⟨t,H⟩ := WeakFunext.bind D (idT K F G) (identify K m F G)
  have I := idT (product D K) l r
  have J := pointT D K l r
  obtain ⟨e,E,_⟩ := toInverseThm I.1 J.1 (happlyT D K l r).1
    (D03_03.funext U.1 d.1 k.1 l.1 r.1)
  exact ⟨_,(evalT J I (same E) (same H)).1⟩

theorem raiseUA (d : Y Γ C) (U : M Γ u univalence) :
    M (C :: Γ) (up 1 u) univalence := by
  apply ret (wkM d.1 U)
  rw [← shiftVar]
  simp only [univalence,spi,sU]
  rfl

theorem loops (U : M Γ u univalence) (d : M Γ a univ) (k : M Γ p univ)
    (m : Holds Γ (propType (el p))) (e : Y Γ B)
    (l : M Γ f (arr (arr (el a) (el p)) B)) (r : M Γ g (arr B (arr (el a) (el p)))) :
    Holds Γ (roundTrip (arr (el a) (el p)) B f g) := by
  have D := decoded d
  have K := decoded k
  have X := arrow D K
  have V := ret (vz X.1) (upArr ..)
  have W := ret (evalT (wk X.1 e) (wk X.1 X) (wkF X r) (evFresh X e l)) (upArr ..)
  have H := sectionsEqual (a := up 1 a) (b := up 1 (up 1 p))
    (raiseUA X U) (wkM X.1 d) (wkM (wk X.1 D).1 (wkM X.1 k))
      (weakenProp (wk X.1 D) (weakenProp X m)) W V
  have J := WeakFunext.bind X (idT (arrow (wk X.1 D) (wk X.1 K)) W V) H
  unfold roundTrip
  rw [upArr] at J ⊢
  exact J

theorem extendMap (d : Y Γ A) (k : Y Γ Z) (l : Elimination Γ A Z i)
    (c : M Γ p univ) (m : Holds Γ (propType (el p))) (j : M Γ f (arr A (el p))) :
    Holds Γ (arr Z (el p)) := by
  have L := l (D := up 1 p) (wkM k.1 c).1 (weakenProp k m)
    (d := ev (up 1 A) (up 1 (el p)) (up 1 f) (var 0))
  have E : under 1 1 (el (up 1 p)) = up 1 (up 1 (el p)) := by
    change under 1 1 (up 1 (el p)) = _
    rw [← shiftB,comm01,shiftVar]
  obtain ⟨s,H,_⟩ := L (by rw [E,dropUp]; exact (evFresh d (decoded c) j).1)
  exact ⟨s,H⟩

theorem restrictionThm : restriction := by
  intro Γ u a z i p U d t c m
  have A := decoded (same d)
  have Z := decoded (same t.small)
  have P := decoded (same c)
  have X := arrow Z P
  have Y' := arrow A P
  have R : M Γ (restrict (el a) (el z) (el p) i)
      (arr (arr (el z) (el p)) (arr (el a) (el p))) :=
    rellam (ok X) X (wk X.1 Y') (ret (compT (wk X.1 A) (wk X.1 Z) (wk X.1 P)
      (wkF X (same t.intro)) (ret (vz X.1) (upArr ..))) (upArr ..).symm)
  have L : Elimination _ _ _ _ := t.elim (weaken (ok Y') Y'.1 [])
  change Elimination (_ :: Γ) (el (subst (fun n => var (n+1)) a))
    (el (subst (fun n => var (n+1)) z)) (subst (fun n => var (n+1)) i) at L
  rw [shiftVar,shiftVar,shiftVar] at L
  obtain ⟨s,S⟩ := extendMap (p := up 1 p) (wk Y'.1 A) (wk Y'.1 Z) L
    (wkM Y'.1 (same c)) (weakenProp Y' m) (ret (vz Y'.1) (upArr ..))
  have E := rellam (ok Y') Y' (wk Y'.1 X) (ret (same S) (upArr 1 (el z) (el p)).symm)
  have H := loops (same U) (same t.small) (same c) m Y' R E
  have J := loops (same U) (same d) (same c) m X E R
  exact ⟨R.1,fromInverseThm X.1 Y'.1 R.1 E.1 H J,_,E.1,H,J⟩

theorem uniqueChoiceThm : uniqueChoice := by
  intro Γ u a b z i U d k t m
  have A := decoded (same d)
  have B := decoded (same k)
  have Z := decoded (same t.small)
  refine ⟨?_,fun l r => sectionsEqual (same U) (same d) (same k) m (same l) (same r)⟩
  rintro ⟨s,S⟩
  have I : Transport (el a :: Γ) (el a :: Γ) var := by
    constructor
    · exact id
    · intro e C H
      cases C <;> simpa only [varSub,Option.map] using H
    · intro e f C H
      cases C <;> simpa only [varSub,Option.map] using H
  have L : Elimination _ _ _ _ := t.elim I
  rw [varSub,varSub,varSub] at L
  obtain ⟨e,E⟩ := extendMap B Z L (same k) m (oneT B)
  exact ⟨_,(rellam (ok A) A B (evalT Z B (same E) (valueT A Z (same S)))).1⟩

theorem pairEqual (d : Y Γ A) (k : Y (A :: Γ) B)
    (l : Holds Γ (pi A (propType B))) (m : M Γ x (sigma A B)) (n : M Γ y (sigma A B))
    (h : Holds Γ (ident A (fst A B x) (fst A B y))) :
    Holds Γ (ident (sigma A B) x y) := by
  obtain ⟨p,H⟩ := h
  obtain ⟨s,S⟩ := l
  have X := relfst (ok d) d k m
  have V := relfst (ok d) d k n
  have W := relsnd (ok d) d k n
  have D := relapp (ok d) d (Truncation.propTy k) (same S) V
  rw [inst,subProp] at D
  have R := Base.mk d k X (relsnd (ok d) d k m)
  obtain ⟨q,Q⟩ := identify (sub k V) ⟨_,D.1⟩ (R.moveTr V (same H)) W
  exact via (total d k) (symM (eta d k m)) (symM (eta d k n))
    ⟨_,(R.joinRel V (same H) W (same Q)).1⟩

theorem raiseRelation (d : Y Γ C) (m : Holds Γ (pi A (propType B))) :
    Holds (C :: Γ) (pi (up 1 A) (propType (under 1 1 B))) := by
  obtain ⟨t,H⟩ := m
  have R := wkM d.1 (same H)
  rw [upPi,← shiftB,subProp,shiftB] at R
  exact ⟨_,R.1⟩

theorem pairsProp (d : Y Γ A) (k : Y (A :: Γ) B)
    (l : Holds (A :: Γ) (propType B)) (h : FirstEqual Γ A B) :
    Holds Γ (propType (sigma A B)) := by
  have S := total d k
  have W := wk S.1 S
  have V := wk W.1 W
  have X := wkM W.1 (vz S.1)
  have Z := vz W.1
  have L := raiseRelation W (raiseRelation S (WeakFunext.bind d (Truncation.propTy k) l))
  apply WeakFunext.bind S (Truncation.fromTy W (vz S.1))
  apply WeakFunext.bind W (idT V X Z)
  rw [w_sigma,w_sigma] at X Z ⊢
  exact pairEqual (wk W.1 (wk S.1 d)) (wkB W.1 (wkB S.1 k)) L X Z h

theorem propCongr (d : Ty Γ A B) : Ty Γ (propType A) (propType B) := by
  have K := wk d.1 d
  exact relpi (ok (same d.1)) d (relpi (ok (same K.1)) K
    (relident (ok (same (wk K.1 K).1)) (wk K.1 K) (wkM K.1 (vz d.1)) (vz K.1)))

theorem witnessesThm : witnesses := by
  intro Γ u a y r z i U d Δ e k _set m h t
  have A := decoded (same d)
  have D := decoded (same e)
  have K := decoded (same k)
  have S := total D K
  obtain ⟨v,V⟩ := pairsProp D K m h
  have C := relcSigma (ok D) (same e) (same k)
  have E := computation (.cSigma y r) (ok D)
    (Fin.cases e (Fin.cases k (fun j => Fin.elim0 j)))
  have F := relpi (ok A) A E
  have H := uniqueChoiceThm U d C.1 t ⟨v,backTm (propCongr E) V⟩
  refine ⟨⟨v,V⟩,Truncation.propLevel S.1 V,?_,?_⟩
  · intro L
    obtain ⟨s,J⟩ := H.1 L
    exact ⟨s,castTm F J⟩
  · intro f g l j
    have L := same (backTm F l)
    have J := same (backTm F j)
    obtain ⟨s,Q⟩ := H.2 L.1 J.1
    exact ⟨s,castTm (relident (ok A) F L J) Q⟩

variable {t j m e D F : Expr}

theorem subIntro (σ : Nat → Expr) (t a : Expr) :
    subst σ (introAt t a) = introAt (subst σ t) (subst σ a) := by
  simp only [introAt,code,sArr,sEl,subEv,sU]

theorem subPointMap (σ : Nat → Expr) (t j a : Expr) :
    subst σ (pointMap t j a) = pointMap (subst σ t) (subst σ j) (subst σ a) := by
  simp only [pointMap,subapp,sU,subIntro,comm01,subVar,liftZero]

theorem subMere (σ : Nat → Expr) (t a : Expr) :
    subst σ (mereAt t a) = mereAt (subst σ t) (subst σ a) := by
  simp only [mereAt,code,subProp,sEl,subEv,sU]

theorem subStep (σ : Nat → Expr) (A Z i B : Expr) :
    subst σ (stepType A Z i B) =
      stepType (subst σ A) (subst σ Z) (subst σ i) (subst (liftSub σ) B) := by
  simp only [stepType,along,atPoint,sArr,spi,subProp,subInst,comm11,subEv,comm01,subVar,liftZero]

theorem subInd (σ : Nat → Expr) (A Z i : Expr) :
    subst σ (inductionAt A Z i) = inductionAt (subst σ A) (subst σ Z) (subst σ i) := by
  simp only [inductionAt,spi,sArr,sU,subStep,motive,atPoint,sEl,subEv,comm01,subVar,liftZero]

theorem subElim (σ : Nat → Expr) (t j a : Expr) :
    subst σ (elimAt t j a) = elimAt (subst σ t) (subst σ j) (subst σ a) := by
  simp only [elimAt,subInd,subPointMap,sEl,code,subEv,sU]

theorem stableThm : stable := by
  intro Γ Δ σ t j m e o r
  constructor
  · exact r.has o.form
  · have h : T (tm Δ (subst σ j) (subst σ (introType t))) := r.has o.points
    simpa only [introType,spi,sU,subIntro,comm01,subVar,liftZero] using h
  · have h : T (tm Δ (subst σ m) (subst σ (mereType t))) := r.has o.mere
    simpa only [mereType,spi,sU,subMere,comm01,subVar,liftZero] using h
  · have h : T (tm Δ (subst σ e) (subst σ (elimType t j))) := r.has o.inductionOp
    simpa only [elimType,spi,sU,subElim,comm01,subVar,liftZero] using h

theorem Operations.raise (o : Operations Γ t j m e) (d : Y Γ A) :
    Operations (A :: Γ) (up 1 t) (up 1 j) (up 1 m) (up 1 e) := by
  simp only [← shiftVar]
  exact stableThm o (weaken (ok d) d.1 [])

theorem stepY (d : Y Γ A) (k : Y Γ Z) (l : M Γ i (arr A Z)) (b : Y (Z :: Γ) B) :
    Y Γ (stepType A Z i B) :=
  arrow (product k (Truncation.propTy b))
    (arrow (product d (sub (wkB d.1 b) (evFresh d k l))) (product k b))

theorem indY (d : Y Γ A) (k : Y Γ Z) (l : M Γ i (arr A Z)) :
    Y Γ (inductionAt A Z i) := by
  have U := reluniv (ok d)
  have W := arrow k U
  have G := ret (vz W.1) (upArr ..)
  exact product W (stepY (wk W.1 d) (wk W.1 k) (wkF W l)
    (decoded (evFresh (wk W.1 k) (wk W.1 U) G)))

theorem formM (w : M Γ t (arr univ univ)) (d : M Γ a univ) :
    M Γ (code t a) univ := evalT (univY d) (univY d) w d

theorem introY (w : M Γ t (arr univ univ)) (d : M Γ a univ) :
    Y Γ (introAt t a) := arrow (decoded d) (decoded (formM w d))

theorem pointM (w : M Γ t (arr univ univ)) (l : M Γ j (introType t)) (d : M Γ a univ) :
    M Γ (pointMap t j a) (introAt t a) := by
  have U := univY d
  have h := relapp (ok U) U (introY (wkM U.1 w) (vz U.1)) l d
  simp only [inst,subIntro,dropOne,subVar,env0] at h
  exact h

theorem elimY (w : M Γ t (arr univ univ)) (l : M Γ j (introType t)) (d : M Γ a univ) :
    Y Γ (elimAt t j a) := indY (decoded d) (decoded (formM w d)) (pointM w l d)

theorem wkIntro (k : Y Γ C) (l : M Γ j (introType t)) :
    M (C :: Γ) (up 1 j) (introType (up 1 t)) := by
  apply ret (wkM k.1 l)
  rw [← shiftVar]
  simp only [introType,spi,sU,subIntro,comm01,subVar,liftZero,shiftVar]

theorem freshThm : fresh := by
  intro Γ v
  have U := reluniv v
  have W := arrow U U
  have t : M (arr univ univ :: Γ) (var 0) (arr univ univ) := vz W.1
  have V := wk W.1 U
  have J := product V (introY (wkM V.1 t) (vz V.1))
  have t' := wkM J.1 t
  have j : M (introType (var 0) :: arr univ univ :: Γ) (var 0) (introType (var 1)) := vz J.1
  have V' := wk J.1 V
  have N := product V' (Truncation.propTy (decoded (formM (wkM V'.1 t') (vz V'.1))))
  have V'' := wk N.1 V'
  have t'' := wkM N.1 t'
  have j' := wkIntro N j
  have E := product V'' (elimY (wkM V''.1 t'') (wkIntro V'' j') (vz V''.1))
  exact ⟨(wkM E.1 t'').1,(wkM E.1 j').1,(wkM E.1 (vz N.1)).1,(vz E.1).1⟩

theorem Operations.atCode (o : Operations Γ t j m e) (d : M Γ a univ) :
    Holds Γ (mereAt t a) ∧ Holds Γ (elimAt t j a) := by
  have U := univY d
  have W := same o.form
  have V : M (univ :: Γ) (var 0) univ := vz U.1
  have K : Y (univ :: Γ) (mereAt (up 1 t) (var 0)) :=
    Truncation.propTy (decoded (formM (wkM U.1 W) V))
  have H := relapp (ok U) U K (same o.mere) d
  have L := relapp (ok U) U (elimY (wkM U.1 W) (wkIntro U (same o.points)) V)
    (same o.inductionOp) d
  simp only [inst,subMere,subElim,dropOne,subVar,env0] at H L
  exact ⟨⟨_,H.1⟩,⟨_,L.1⟩⟩

theorem motiveEq (k : Y Γ Z) (c : M (Z :: Γ) D univ) :
    Ty (Z :: Γ) (motive Z (lam Z univ D)) (el D) := by
  have W := liftRel (weaken (ok k) k.1 [Z]) c
  have W' : M (up 1 Z :: Z :: Γ) (under 1 1 D) univ := by
    simp only [telescope,List.cons_append,List.nil_append,List.length_nil,
      List.length_cons,shiftUnder,Option.map] at W
    exact W
  have H := Base.beta (wk k.1 k) (reluniv (contextOf c)) W' (vz k.1)
  rw [etaTy] at H
  exact relel (contextOf c) H

theorem getStep (d : Y Γ A) (k : Y Γ Z) (l : M Γ i (arr A Z))
    (r : M Γ e (inductionAt A Z i)) (c : M (Z :: Γ) D univ) :
    Holds Γ (stepType A Z i (el D)) := by
  have U := reluniv (ok k)
  have W := arrow k U
  have G := ret (vz W.1) (upArr ..)
  have K : Y (arr Z univ :: Γ) (stepType (up 1 A) (up 1 Z) (up 1 i)
      (motive (up 1 Z) (var 0))) :=
    stepY (wk W.1 d) (wk W.1 k) (wkF W l) (decoded (evFresh (wk W.1 k) (wk W.1 U) G))
  have L := relapp (ok k) W K r (rellam (ok k) k (wk k.1 U) c)
  have subMot (σ : Nat → Expr) (Z F : Expr) :
      subst (liftSub σ) (motive Z F) = motive (subst σ Z) (subst σ F) := by
    simp only [motive,atPoint,sEl,subEv,comm01,sU,subVar,liftZero]
  simp only [inst,subStep,subMot,dropOne,subVar,env0] at L
  have E := motiveEq k c
  have R := ar (relpi (ok k) k (propCongr E))
    (ar (relpi (ok d) d (sub (wkB d.1 E) (evFresh d k l))) (relpi (ok k) k E))
  exact ⟨_,castTm R L.1⟩

theorem eliminationOfTerm (d : Y Γ A) (k : Y Γ Z) (l : M Γ i (arr A Z))
    (r : M Γ e (inductionAt A Z i)) : Elimination Γ A Z i := by
  intro D b c n
  dsimp only
  intro h
  obtain ⟨s,S⟩ := getStep d k l r (same c)
  have B := decoded (same c)
  have P := Truncation.propTy B
  have Q := evFresh d k l
  have R := sub (wkB d.1 B) Q
  have N := product k P
  have H := product d R
  have V := product k B
  obtain ⟨w,W⟩ := WeakFunext.bind k P n
  have L := evalT N (arrow H V) (same S) (same W)
  have E := evalT H V L (rellam (ok d) d R (same h))
  refine ⟨_,E.1,?_⟩
  have I := wkM d.1 E
  rw [upPi] at I
  have J := relapp (ok R) (wk d.1 k) (wkB d.1 B) I Q
  have T' := wkM d.1 (same W)
  rw [upPi] at T'
  have M' := relapp (ok R) (wk d.1 k) (wkB d.1 P) T' Q
  rw [inst,← shiftB,subProp,subProp,shiftB] at M'
  exact identify R ⟨_,M'.1⟩ J (same h)

theorem specializeThm : specialize := by
  intro Γ t j m e a o d
  refine ⟨(formM (same o.form) (same d)).1,
    (pointM (same o.form) (same o.points) (same d)).1,(o.atCode (same d)).1,?_⟩
  intro Δ σ R
  have O := stableThm o R
  have A : M Δ (subst σ a) univ := same (R.has d)
  obtain ⟨v,V⟩ := (O.atCode A).2
  rw [subPointMap]
  simp only [code,subEv,sU]
  intro D b
  exact eliminationOfTerm (decoded A) (decoded (formM (same O.form) A))
    (pointM (same O.form) (same O.points) A) (same V)

theorem restrictionExtThm : restrictionExt := by
  intro Γ t j m e u a p o U d c n
  exact restrictionThm U d (specializeThm o d) c n

theorem uniqueChoiceExtThm : uniqueChoiceExt := by
  intro Γ t j m e u a b o U d k n
  exact uniqueChoiceThm U d k (specializeThm (o.raise (decoded (same d))) k) n

theorem witnessesExtThm : witnessesExt := by
  intro Γ t j m e u a y r o U d Δ h k s n H
  have C := relcSigma (contextOf (same h)) (same h) (same k)
  exact witnessesThm U d h k s n H (specializeThm (o.raise (decoded (same d))) C.1)

end PC2D1.FND04.TheoryT.D03_05
