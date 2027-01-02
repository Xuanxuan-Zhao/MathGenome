import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.WeakFunext
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Univalence

namespace PC2D1.FND04.TheoryT.WeakFunext
open Expr Syntax Judgment LiftT C04_01 C04_02 PathOps D03_01 D03_02 IdToEquiv
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {Γ : Ctx} {A B C D X Z a b e f g h i j x y u v p : Expr}

theorem ar (d : Ty Γ A X) (k : Ty Γ B Z) : Ty Γ (arr A B) (arr X Z) :=
  relpi (ok (same d.1)) d (wk d.1 k)

theorem evR (d : Ty Γ A X) (k : Ty Γ B Z) (l : Tm Γ f g (arr A B)) (m : Tm Γ x y A) :
    Tm Γ (ev A B f x) (ev X Z g y) B :=
  ret (relapp (ok (same d.1)) d (wk d.1 k) l m) (dropUp ..)

theorem wf (d : Y Γ C) (l : Tm Γ f g (arr A B)) :
    Tm (C :: Γ) (up 1 f) (up 1 g) (arr (up 1 A) (up 1 B)) :=
  ret (wkM d.1 l) (upArr ..)

theorem contrR (d : Ty Γ A X) : Ty Γ (isContr A) (isContr X) := by
  have D := same d.1
  have k := wk D.1 d
  exact relsigma (ok D) d (relpi (ok (same k.1)) k
    (relident (ok (same (wk k.1 k).1)) (wk k.1 k) (wkM k.1 (vz d.1)) (vz k.1)))

theorem fibR (d : Ty Γ A X) (k : Ty Γ B Z) (l : Tm Γ f g (arr A B)) (m : Tm Γ x y B) :
    Ty Γ (fiberTy A B f x) (fiberTy X Z g y) := by
  have D := same d.1
  exact relsigma (ok D) d (relident (ok (same (wk d.1 k).1)) (wk d.1 k)
    (evR (wk d.1 d) (wk d.1 k) (wf D l) (vz d.1)) (wkM d.1 m))

theorem eqR (d : Ty Γ A X) (k : Ty Γ B Z) (l : Tm Γ f g (arr A B)) :
    Ty Γ (isEquiv A B f) (isEquiv X Z g) :=
  relpi (ok (same d.1)) k (contrR (fibR (wk k.1 d) (wk k.1 k) (wf (same k.1) l) (vz k.1)))

theorem compR (d : Y Γ D) (k : Ty Γ A X) (l : Ty Γ B Z)
    (m : M Γ f (arr D A)) (n : Tm Γ g h (arr A B)) :
    Tm Γ (comp D A B f g) (comp D X Z f h) (arr D B) :=
  rellam (ok d) d (wk d.1 l) (evR (wk d.1 k) (wk d.1 l) (wf d n)
    (evR (wk d.1 d) (wk d.1 k) (wf d m) (vz d.1)))

theorem postR (d : Y Γ D) (k : Ty Γ A X) (l : Ty Γ B Z) (n : Tm Γ g h (arr A B)) :
    Tm Γ (post D A B g) (post D X Z h) (arr (arr D A) (arr D B)) := by
  have F := arrow d (same k.1)
  exact rellam (ok d) (ar d k) (wk F.1 (ar d l))
    (ret (compR (wk F.1 d) (wk F.1 k) (wk F.1 l)
      (ret (vz F.1) (upArr ..)) (wf F n)) (upArr ..).symm)

theorem funEta (d : Y Γ A) (k : Y (A :: Γ) B) (m : M Γ f (pi A B)) :
    Tm Γ (lam A B (value A B f)) f (pi A B) :=
  computation (.eta A B f) (ok d)
    (Fin.cases d.1 (Fin.cases k.1 (Fin.cases m.1 (fun r => Fin.elim0 r))))

theorem oneT (d : Y Γ A) : M Γ (oneMap A) (arr A A) :=
  rellam (ok d) d (wk d.1 d) (vz d.1)

theorem oneBeta (d : Y Γ A) (m : M Γ x A) : Tm Γ (ev A A (oneMap A) x) x A :=
  Base.beta d d (vz d.1) m

theorem compId (d : Y Γ D) (k : Y Γ A) (m : M Γ f (arr D A)) :
    Tm Γ (comp D A A f (oneMap A)) f (arr D A) := by
  unfold comp
  rw [wOne]
  have E := funEta d (wk d.1 k) m
  unfold value at E
  rw [show under 1 1 (up 1 A) = up 1 (up 1 A) from
    (shiftB _).symm.trans ((comm01 _ _).trans (congrArg (up 1) (shiftVar _)))] at E
  exact chain (rellam (ok d) d (wk d.1 k) (oneBeta (wk d.1 k) (evFresh d k m))) E

theorem postId (d : Y Γ D) (k : Y Γ A) :
    Tm Γ (post D A A (oneMap A)) (oneMap (arr D A)) (arr (arr D A) (arr D A)) := by
  have F := arrow d k
  unfold post
  rw [wOne]
  exact rellam (ok d) F (wk F.1 F)
    (ret (compId (wk F.1 d) (wk F.1 k) (ret (vz F.1) (upArr ..))) (upArr ..).symm)

def good (D a b e : Expr) :=
  isEquiv (arr D (el a)) (arr D (el b)) (post D (el a) (el b) (underlying a b e))

theorem sg (σ : Nat → Expr) (D a b e : Expr) :
    subst σ (good D a b e) = good (subst σ D) (subst σ a) (subst σ b) (subst σ e) := by
  simp only [good,s_isEquiv,sArr,sEl,post,s_lam,comm01,subcomp,subVar,liftZero,
    underlying,s_fst,sFam]

theorem goodT (d : Y Γ D) (k : M Γ a univ) (l : M Γ b univ) (m : M Γ e (equivCodes a b)) :
    Y Γ (good D a b e) :=
  eqR (arrow d (decoded k)) (arrow d (decoded l)) (postR d (decoded k) (decoded l) (projected k l m))

theorem base (d : Y Γ D) (k : M Γ a univ) :
    Holds Γ (good D a a (image a a (refl univ a))) := by
  have F := arrow d (decoded k)
  have E := eqR F F (chain (postR d (decoded k) (decoded k) (projectedRefl k)) (postId d (decoded k)))
  exact ⟨_, backTm E (realize (ok F) (proofS (stable F.1)))⟩

theorem byCode (d : Y Γ D) (k : M Γ a univ) (l : M Γ b univ) (s : M Γ p (codePath a b)) :
    Holds Γ (good D a b (image a b p)) := by
  have U := univY k
  have K : M (JCtx Γ univ a) (up 2 a) univ := liftM U k k
  have L : M (JCtx Γ univ a) (var 1) univ := endpoint U k
  have H := goodT (liftY U k d) K L (evalT (idT (univY K) K L) (codesY K L)
    (same (IdToEquiv.codes K.1 L.1).1) (edge U k))
  change Y _ (good (up 2 D) (up 2 a) (var 1) (image (up 2 a) (var 1) (var 0))) at H
  have R := Jholds U k l s H
  simp only [inst,sg,sImage,sub2,subVar,env0,env1] at R
  exact R (base d k)

theorem postcomposition : Expected.postcomposition := by
  intro Γ u D a b e H d k l m
  obtain ⟨s,t⟩ := (Univalence.construction H k l).2 m
  obtain ⟨z,hz⟩ := byCode (same d) (same k) (same l) (same s)
  have E := codesY (same k) (same l)
  have G := goodT (wk E.1 (same d)) (a := up 1 a) (b := up 1 b)
    (wkM E.1 (same k)) (wkM E.1 (same l)) (ret (vz E.1) (wCodes ..))
  have I (x : Expr) : inst (good (up 1 D) (up 1 a) (up 1 b) (var 0)) [x] = good D a b x := by
    simp only [inst,sg,dropOne,subVar,env0]
  have L := evalT (idT (univY (same k)) (same k) (same l)) E
    (same (IdToEquiv.codes k l).1) (same s)
  exact ⟨_,(trRel E G L (ret (same hz) (I _).symm) (same m) (same t) |> fun q => ret q (I _)).1⟩

theorem arbitraryPost (H : M Γ u univalence) (d : Y Γ D)
    (k : M Γ a univ) (l : M Γ b univ) (r : Ty Γ A (el a)) (s : Ty Γ B (el b))
    (m : M Γ f (arr A B)) (t : Holds Γ (isEquiv A B f)) :
    Holds Γ (isEquiv (arr D A) (arr D B) (post D A B f)) := by
  obtain ⟨z,hz⟩ := t
  have F := arrow (decoded k) (decoded l)
  have G := famY (decoded k) (decoded l)
  have M' := changeM (ar r s) m
  have W := ret (changeM (eqR r s m) (same hz)) (instFam _ _ _).symm
  have E := relpair (ok d) F G M' W
  obtain ⟨w,hw⟩ := postcomposition H.1 d.1 k.1 l.1 E.1
  have P := changeM (rev (ar r s)) (symM (D03_01.first F G M' W))
  exact ⟨w,backTm (eqR (ar d r) (ar d s) (postR d r s P)) hw⟩

theorem total (d : Y Γ A) (k : Y (A :: Γ) B) : Y Γ (sigma A B) :=
  relsigma (ok d) d k

theorem product (d : Y Γ A) (k : Y (A :: Γ) B) : Y Γ (pi A B) :=
  relpi (ok d) d k

theorem projBody (d : Y Γ A) (k : Y (A :: Γ) B) :
    M (sigma A B :: Γ) (fst (up 1 A) (under 1 1 B) (var 0)) (up 1 A) :=
  relfst (ok (wk (total d k).1 d)) (wk (total d k).1 d) (wkB (total d k).1 k) (vz (total d k).1)

theorem pr (d : Y Γ A) (k : Y (A :: Γ) B) : M Γ (proj A B) (arr (sigma A B) A) :=
  rellam (ok d) (total d k) (wk (total d k).1 d) (projBody d k)

theorem prBeta (d : Y Γ A) (k : Y (A :: Γ) B) (m : M Γ x (sigma A B)) :
    Tm Γ (ev (sigma A B) A (proj A B) x) (fst A B x) A := by
  have E := Base.beta (total d k) d (projBody d k) m
  simp only [inst,s_fst,dropOne,dropB,subVar,env0] at E
  exact E

def graph (A B f : Expr) :=
  lam A (up 1 (sigma A B)) (pair (up 1 A) (under 1 1 B) (var 0) (value A B f))

theorem sgph (σ : Nat → Expr) (A B f : Expr) :
    subst σ (graph A B f) = graph (subst σ A) (subst (liftSub σ) B) (subst σ f) := by
  simp only [graph,s_lam,s_pair,comm01,comm11,subVar,liftZero,sValue,s_sigma]

theorem wg (A B f : Expr) : up 1 (graph A B f) = graph (up 1 A) (under 1 1 B) (up 1 f) := by
  simpa only [shiftB,shiftVar] using sgph (fun i => var (i+1)) A B f

theorem graphBody (d : Y Γ A) (k : Y (A :: Γ) B) (m : M Γ f (pi A B)) :
    M (A :: Γ) (pair (up 1 A) (under 1 1 B) (var 0) (value A B f)) (up 1 (sigma A B)) :=
  relpair (ok k) (wk d.1 d) (wkB d.1 k) (vz d.1) (ret (valueT d k m) (etaTy _).symm)

theorem graphT (d : Y Γ A) (k : Y (A :: Γ) B) (m : M Γ f (pi A B)) :
    M Γ (graph A B f) (arr A (sigma A B)) :=
  rellam (ok d) d (wk d.1 (total d k)) (graphBody d k m)

theorem graphBeta (d : Y Γ A) (k : Y (A :: Γ) B) (m : M Γ f (pi A B)) (n : M Γ x A) :
    Tm Γ (ev A (sigma A B) (graph A B f) x) (pair A B x (app A B f x)) (sigma A B) := by
  have E := Base.beta d (total d k) (graphBody d k m) n
  simp only [inst,s_pair,value,subapp,dropOne,dropB,subVar,env0] at E
  exact E

theorem depBeta (d : Y Γ A) (k : Y (A :: Γ) B) (m : M (A :: Γ) u B) (n : M Γ x A) :
    Tm Γ (app A B (lam A B u) x) (inst u [x]) (inst B [x]) :=
  computation (.beta A B u x) (ok d)
    (Fin.cases d.1 (Fin.cases k.1 (Fin.cases m.1 (Fin.cases n.1 (fun r => Fin.elim0 r)))))

theorem pairPath (d : Y Γ A) (k : Y (A :: Γ) B) (m : M Γ x A)
    (l : M Γ u (inst B [x])) (n : M Γ v (inst B [x]))
    (t : Holds Γ (ident (inst B [x]) u v)) :
    Holds Γ (ident (sigma A B) (pair A B x u) (pair A B x v)) := by
  have F := sub k m
  have j := relpair (ok (wk F.1 d)) (wk F.1 d) (wkB F.1 k) (wkM F.1 m)
    (ret (vz F.1) (wInst ..))
  have w := mapBody F (total d k) j l n t
  simp only [inst,s_pair,dropOne,dropB,subVar,env0] at w
  exact w

def centers (A B h : Expr) := lam A B (fst B (contractions B) h)

theorem centersT (d : Y Γ A) (k : Y (A :: Γ) B) (m : M (A :: Γ) h (isContr B)) :
    M Γ (centers A B h) (pi A B) :=
  rellam (ok d) d k (D03_02.center k m)

theorem leftLoop (d : Y Γ A) (k : Y (A :: Γ) B) (m : M (A :: Γ) h (isContr B))
    (n : M Γ x (sigma A B)) :
    Holds Γ (ident (sigma A B)
      (loopMap (sigma A B) A (proj A B) (graph A B (centers A B h)) x) x) := by
  have F := relfst (ok d) d k n
  have S := relsnd (ok d) d k n
  have G := sub k F
  have H := depBeta d (contrT k) m F
  rw [show inst (isContr B) [fst A B x] = isContr (inst B [fst A B x]) from s_isContr ..] at H
  have w := same H.2.1
  have c := D03_02.center G w
  have j := depBeta d k (D03_02.center k m) F
  simp only [inst,s_fst,s_contractions] at j
  have r := relpair (ok d) d k F j
  have z := centersT d k m
  exact via (total d k) (chain (evR d (total d k) (graphT d k z) (prBeta d k n))
    (chain (graphBeta d k z F) r)) (symM (eta d k n))
    (pairPath d k F c S ⟨_,(runCone G c (witness G w) S).1⟩)

theorem rightLoop (d : Y Γ A) (k : Y (A :: Γ) B) (m : M Γ f (pi A B)) (n : M Γ x A) :
    Tm Γ (loopMap A (sigma A B) (graph A B f) (proj A B) x) x A :=
  chain (evR (total d k) d (pr d k) (graphBeta d k m n))
    (chain (prBeta d k (same (graphBeta d k m n).2.1))
      (D03_01.first d k n (relapp (ok d) d k m n)))

theorem bind (d : Y Γ A) (k : Y (A :: Γ) B) (m : Holds (A :: Γ) B) : Holds Γ (pi A B) := by
  obtain ⟨t,ht⟩ := m
  exact ⟨_,(rellam (ok d) d k (same ht)).1⟩

theorem projEquiv (d : Y Γ A) (k : Y (A :: Γ) B) (m : M (A :: Γ) h (isContr B)) :
    Holds Γ (isEquiv (sigma A B) A (proj A B)) := by
  have S := total d k
  have z := centersT d k m
  have G := graphT d k z
  have P := pr d k
  apply fromInverseThm S.1 d.1 P.1 G.1
  · refine bind S (idT (wk S.1 S) (evalT (wk S.1 d) (wk S.1 S) (wkF S G)
      (evFresh S d P)) (vz S.1)) ?_
    have W : M (up 1 A :: sigma A B :: Γ) (under 1 1 h) (under 1 1 (isContr B)) := by
      have w := liftRel (weaken (ok d) S.1 [A]) m
      simp only [telescope,List.cons_append,List.nil_append,List.length_nil,
        List.length_cons,shiftUnder,Option.map] at w
      exact w
    have R : under 1 1 (isContr B) = isContr (under 1 1 B) := by
      simpa only [shiftB] using s_isContr (liftSub (fun i => var (i+1))) B
    rw [R] at W
    change Holds _ (ident (up 1 (sigma A B))
      (loopMap (up 1 (sigma A B)) (up 1 A) (up 1 (proj A B)) (up 1 (graph A B (centers A B h))) (var 0)) (var 0))
    have V : up 1 (centers A B h) = centers (up 1 A) (under 1 1 B) (under 1 1 h) := by
      rw [← shiftVar]
      simp only [centers,s_lam,s_fst,s_contractions,shiftVar,shiftB]
    rw [wg,V,w_proj,w_sigma]
    exact leftLoop (wk S.1 d) (wkB S.1 k) W (vz S.1)
  · refine bind d (idT (wk d.1 d) (evalT (wk d.1 S) (wk d.1 d) (wkF d P)
      (evFresh d S G)) (vz d.1)) ?_
    apply path (wk d.1 d)
    rw [wg,w_proj,w_sigma]
    exact rightLoop (wk d.1 d) (wkB d.1 k) (wkM d.1 z) (vz d.1)

def maps (A B : Expr) := arr A (sigma A B)
def pushMap (A B : Expr) := post A (sigma A B) A (proj A B)
def sectionsTy (A B : Expr) := fiberTy (maps A B) (arr A A) (pushMap A B) (oneMap A)
def composite (A B s : Expr) := comp A (sigma A B) A s (proj A B)
def inc (A B f : Expr) := pair (maps A B) (fib (maps A B) (arr A A) (pushMap A B) (oneMap A))
  (graph A B f) (refl (arr A A) (oneMap A))

theorem sPost (σ : Nat → Expr) (A B D f : Expr) :
    subst σ (post D A B f) = post (subst σ D) (subst σ A) (subst σ B) (subst σ f) := by
  simp only [post,s_lam,sArr,comm01,subcomp,subVar,liftZero]

theorem sSec (σ : Nat → Expr) (A B : Expr) :
    subst σ (sectionsTy A B) = sectionsTy (subst σ A) (subst (liftSub σ) B) := by
  simp only [sectionsTy,maps,pushMap,s_fiberTy,sArr,s_sigma,sPost,s_proj,sOne]

theorem sInc (σ : Nat → Expr) (A B f : Expr) :
    subst σ (inc A B f) = inc (subst σ A) (subst (liftSub σ) B) (subst σ f) := by
  simp only [inc,maps,pushMap,s_pair,subfib,sArr,s_sigma,sPost,s_proj,sOne,sgph,subrefl]

theorem wSec (A B : Expr) : up 1 (sectionsTy A B) = sectionsTy (up 1 A) (under 1 1 B) := by
  simpa only [shiftB,shiftVar] using sSec (fun i => var (i+1)) A B

section
variable (d : Y Γ A) (k : Y (A :: Γ) B)
include d k

theorem mapsT : Y Γ (maps A B) := arrow d (total d k)
theorem pushT : M Γ (pushMap A B) (arr (maps A B) (arr A A)) :=
  postR d (total d k) d (pr d k)
theorem secFam : Y (maps A B :: Γ) (fib (maps A B) (arr A A) (pushMap A B) (oneMap A)) :=
  famT (mapsT d k) (arrow d d) (pushT d k) (oneT d)
theorem secT : Y Γ (sectionsTy A B) := total (mapsT d k) (secFam d k)

theorem pushBeta (m : M Γ f (maps A B)) :
    Tm Γ (ev (maps A B) (arr A A) (pushMap A B) f) (composite A B f) (arr A A) := by
  have F := mapsT d k
  have w := compT (wk F.1 d) (wk F.1 (total d k)) (wk F.1 d)
    (ret (vz F.1) (upArr ..)) (wkF F (pr d k))
  have z := Base.beta F (arrow d d) (ret w (upArr ..).symm) m
  simp only [inst,subcomp,dropOne,subVar,env0] at z
  exact z

theorem compGraph (m : M Γ f (pi A B)) :
    Tm Γ (composite A B (graph A B f)) (oneMap A) (arr A A) := by
  unfold composite comp oneMap
  rw [wg,w_proj,w_sigma]
  exact rellam (ok d) d (wk d.1 d) (rightLoop (wk d.1 d) (wkB d.1 k) (wkM d.1 m) (vz d.1))

theorem incPath (m : M Γ f (pi A B)) :
    M Γ (refl (arr A A) (oneMap A))
      (inst (fib (maps A B) (arr A A) (pushMap A B) (oneMap A)) [graph A B f]) := by
  rw [famEval]
  exact changeM (rev (relident (ok d) (arrow d d)
    (chain (pushBeta d k (graphT d k m)) (compGraph d k m)) (oneT d))) (rf (arrow d d) (oneT d))

theorem incT (m : M Γ f (pi A B)) : M Γ (inc A B f) (sectionsTy A B) :=
  relpair (ok d) (mapsT d k) (secFam d k) (graphT d k m) (incPath d k m)
end

-- Pull back the family along an endomorphism of the domain.
def pulled (A B f : Expr) :=
  pi A (inst (under 1 1 B) [ev (up 1 A) (up 1 A) (up 1 f) (var 0)])
def motive (A B : Expr) := pulled (up 1 A) (under 1 1 B) (var 0)
def seconds (A B s : Expr) :=
  let z := ev (up 1 A) (up 1 (sigma A B)) (up 1 s) (var 0)
  lam A (inst (under 1 1 B) [fst (up 1 A) (under 1 1 B) z])
    (snd (up 1 A) (under 1 1 B) z)

theorem sPull (σ : Nat → Expr) (A B f : Expr) :
    subst σ (pulled A B f) = pulled (subst σ A) (subst (liftSub σ) B) (subst σ f) := by
  simp only [pulled,spi,subInst,comm11,subEv,comm01,subVar,liftZero]

theorem pullInst (A B f : Expr) : inst (motive A B) [f] = pulled A B f := by
  simp only [inst,motive,sPull,dropOne,dropB,subVar,env0]

theorem sSeconds (σ : Nat → Expr) (A B f : Expr) :
    subst σ (seconds A B f) = seconds (subst σ A) (subst (liftSub σ) B) (subst σ f) := by
  simp only [seconds,s_lam,subInst,comm11,s_fst,s_snd,subEv,comm01,subVar,liftZero,s_sigma]

section
variable (d : Y Γ A) (k : Y (A :: Γ) B)
include d k
theorem pullT (m : M Γ f (arr A A)) : Y Γ (pulled A B f) :=
  product d (sub (wkB d.1 k) (evFresh d d m))
theorem motiveT : Y (arr A A :: Γ) (motive A B) :=
  pullT (wk (arrow d d).1 d) (wkB (arrow d d).1 k) (ret (vz (arrow d d).1) (upArr ..))
theorem pullId : Ty Γ (inst (motive A B) [oneMap A]) (pi A B) := by
  rw [pullInst,pulled,wOne]
  have E := sub (wkB d.1 k) (oneBeta (wk d.1 d) (vz d.1))
  rw [etaTy] at E
  exact relpi (ok d) d E

theorem secondsR (m : Tm Γ f g (maps A B)) :
    Tm Γ (seconds A B f) (seconds A B g) (inst (motive A B) [composite A B f]) := by
  have D := wk d.1 d
  have K := wkB d.1 k
  have E := evR D (wk d.1 (total d k)) (wf d m) (vz d.1)
  have F := relfst (ok k) D K E
  have R := rellam (ok d) d (sub K F) (relsnd (ok k) D K E)
  have L : up 1 (composite A B f) = composite (up 1 A) (under 1 1 B) (up 1 f) := by
    simpa only [composite,shiftVar,shiftB,s_sigma,s_proj] using subcomp (fun i => var (i+1)) A (sigma A B) A f (proj A B)
  rw [pullInst,pulled,L]
  exact changeM (rev (relpi (ok d) d (sub K (chain
    (compBeta D (total D K) D (wkF d (same m.1)) (pr D K) (vz d.1))
    (prBeta D K (same E.1)))))) R

theorem secondsGraph (m : M Γ f (pi A B)) :
    Tm Γ (seconds A B (graph A B f)) f (pi A B) := by
  have D := wk d.1 d
  have K := wkB d.1 k
  have v := ret (valueT d k m) (etaTy _).symm
  have E := graphBeta D K (wkM d.1 m) (vz d.1)
  have F := chain (relfst (ok k) D K E) (D03_01.first D K (vz d.1) v)
  have P := sub K F
  rw [etaTy] at P
  have S := changeM P (relsnd (ok k) D K E)
  have R := chain S (ret (second D K (vz d.1) v) (etaTy _))
  unfold seconds
  rw [wg,w_sigma]
  exact chain (changeM (relpi (ok d) d P) (rellam (ok d) d P (changeM (rev P) R))) (funEta d k m)
end

def secMap (A B z : Expr) :=
  fst (maps A B) (fib (maps A B) (arr A A) (pushMap A B) (oneMap A)) z
def secEq (A B z : Expr) :=
  snd (maps A B) (fib (maps A B) (arr A A) (pushMap A B) (oneMap A)) z
-- Transport all second components together using the path in the fiber.
def recover (A B z : Expr) :=
  tr (arr A A) (motive A B) (composite A B (secMap A B z)) (oneMap A)
    (secEq A B z) (seconds A B (secMap A B z))

theorem sRecover (σ : Nat → Expr) (A B z : Expr) :
    subst σ (recover A B z) = recover (subst σ A) (subst (liftSub σ) B) (subst σ z) := by
  simp only [recover,subtr,sArr,motive,sPull,comm01,comm11,subVar,liftZero,composite,
    subcomp,s_sigma,s_proj,sOne,sSeconds,secMap,secEq,s_fst,s_snd,maps,subfib,pushMap,sPost]

theorem trChange (d : Y Γ A) (k : Y (A :: Γ) B) (l : Tm Γ x y A)
    (m : Tm Γ u v (inst B [x])) (n : Tm Γ (refl A x) p (ident A x x)) :
    Tm Γ (tr A B y x p v) u (inst B [x]) := by
  have X := same l.1
  have E := relbased (ok d) d l (wk (slot d X).1 k) (d := u) (d' := v)
    (by simp only [inst,envUp,envNil,upZero]; exact m) X n
  simp only [inst,envUp,envNil,upZero] at E
  exact chain (symM E) (trBeta d k X (same m.1))

section
variable (d : Y Γ A) (k : Y (A :: Γ) B)
include d k

theorem recoverT (m : M Γ x (sectionsTy A B)) : M Γ (recover A B x) (pi A B) := by
  have F := relfst (ok d) (mapsT d k) (secFam d k) m
  have S := relsnd (ok d) (mapsT d k) (secFam d k) m
  rw [famEval] at S
  have V := pushBeta d k F
  have H := changeM (relident (ok d) (arrow d d) V (oneT d)) S
  exact changeM (pullId d k) (trRel (arrow d d) (motiveT d k) (same V.2.1)
    (secondsR d k F) (oneT d) H)

theorem recoverInc (m : M Γ f (pi A B)) :
    Tm Γ (recover A B (inc A B f)) f (pi A B) := by
  have G := graphT d k m
  have F := symM (D03_01.first (mapsT d k) (secFam d k) G (incPath d k m))
  have S := symM (second (mapsT d k) (secFam d k) G (incPath d k m))
  rw [famEval] at S
  have I := oneT d
  have D := arrow d d
  have P := compGraph d k m
  have E := pushBeta d k G
  have H := changeM (relident (ok d) D (chain E P) I) S
  have V := chain (symM P) (chain (symM E)
    (chain (evR (mapsT d k) D (pushT d k) F) (pushBeta d k (same F.2.1))))
  have R := changeM (sub (motiveT d k) P) (secondsR d k F)
  have W := chain (changeM (rev (pullId d k)) (symM (secondsGraph d k m))) R
  exact changeM (pullId d k) (trChange D (motiveT d k) V W H)
end

def embed (A B : Expr) :=
  lam (pi A B) (up 1 (sectionsTy A B)) (inc (up 1 A) (under 1 1 B) (var 0))
def project (A B : Expr) :=
  lam (sectionsTy A B) (up 1 (pi A B)) (recover (up 1 A) (under 1 1 B) (var 0))

theorem wEmbed (A B : Expr) : up 1 (embed A B) = embed (up 1 A) (under 1 1 B) := by
  rw [← shiftVar]
  simp only [embed,s_lam,spi,comm01,sSec,sInc,comm11,subVar,liftZero,shiftVar,shiftB]

theorem wProject (A B : Expr) : up 1 (project A B) = project (up 1 A) (under 1 1 B) := by
  rw [← shiftVar]
  simp only [project,s_lam,spi,comm01,sSec,sRecover,comm11,subVar,liftZero,shiftVar,shiftB]

section
variable (d : Y Γ A) (k : Y (A :: Γ) B)
include d k
theorem embedBody :
    M (pi A B :: Γ) (inc (up 1 A) (under 1 1 B) (var 0)) (up 1 (sectionsTy A B)) := by
  rw [wSec]
  exact incT (wk (product d k).1 d) (wkB (product d k).1 k) (vz (product d k).1)

theorem projectBody :
    M (sectionsTy A B :: Γ) (recover (up 1 A) (under 1 1 B) (var 0)) (up 1 (pi A B)) :=
  recoverT (wk (secT d k).1 d) (wkB (secT d k).1 k) (ret (vz (secT d k).1) (wSec ..))

theorem embedT : M Γ (embed A B) (arr (pi A B) (sectionsTy A B)) :=
  rellam (ok d) (product d k) (wk (product d k).1 (secT d k)) (embedBody d k)
theorem projectT : M Γ (project A B) (arr (sectionsTy A B) (pi A B)) :=
  rellam (ok d) (secT d k) (wk (secT d k).1 (product d k)) (projectBody d k)

theorem loop (m : M Γ f (pi A B)) :
    Tm Γ (loopMap (pi A B) (sectionsTy A B) (embed A B) (project A B) f) f (pi A B) := by
  have D := product d k
  have S := secT d k
  have E := Base.beta D S (embedBody d k) m
  have P := Base.beta S D (projectBody d k) (incT d k m)
  simp only [inst,sInc,sRecover,dropOne,dropB,subVar,env0] at E P
  exact chain (evR S D (projectT d k) E) (chain P (recoverInc d k m))

theorem sectionRetract (m : Holds Γ (isContr (sectionsTy A B))) :
    Holds Γ (isContr (pi A B)) := by
  have D := product d k
  have S := secT d k
  have F := embedT d k
  have G := projectT d k
  refine retractThm D.1 S.1 F.1 G.1 (bind D (idT (wk D.1 D)
    (evalT (wk D.1 S) (wk D.1 D) (wkF D G) (evFresh D S F)) (vz D.1)) ?_) m
  apply path (wk D.1 D)
  rw [wEmbed,wProject,wSec,upPi]
  exact loop (wk D.1 d) (wkB D.1 k) (vz D.1)
end

theorem products : Expected.products := by
  intro Γ u a b H i j h
  obtain ⟨c,hc⟩ := h
  have d := decoded (same i)
  have k := decoded (same j)
  have s := relcSigma (ok d) (same i) (same j)
  have r := computation (.cSigma a b) (ok d)
    (Fin.cases i (Fin.cases j (fun w => Fin.elim0 w)))
  obtain ⟨w,hw⟩ := arbitraryPost (same H) d s (same i) (rev r) d (pr d k) (projEquiv d k (same hc))
  exact sectionRetract d k ⟨_,(evalOver (mapsT d k) (arrow d d) (pushT d k) (same hw) (oneT d)).1⟩

end PC2D1.FND04.TheoryT.WeakFunext
