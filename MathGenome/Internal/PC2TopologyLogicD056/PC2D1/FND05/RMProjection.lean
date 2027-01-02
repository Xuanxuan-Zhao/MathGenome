import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMProjection
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMGraphs
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.RMProjection
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function RMLogic.Derivation
open Arithmetic (zero succ add)
open FOL.Formula (leafCode)
open private ren from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMRecords
open private code liftSet unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
open private tid evenLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem renS (a : Formula) (i j : Nat) (hj : j ∉ a.fs) :
    (Formula.allSet j (a.instSet i j)).Alpha (.allSet i a) := by
  have r := code a v v id id [] [] [i] [i] (fun z _ => (evenLift v z).symm)
    (by intro z _; by_cases h : z = i <;> simp [h,leafCode,liftSet])
  rw [show v = (FirstOrder.Language.Term.var : Nat → Tm) from rfl, unchanged] at r
  unfold Formula.Alpha
  simp only [Formula.alphaCode,Formula.instSet]
  congr 1
  refine (code a v v (update id i j) id [] [] [i] [j]
    (fun z _ => (evenLift v z).symm) ?_).trans r.symm
  intro z hz
  have h : z ≠ j := fun e => hj (e ▸ hz)
  by_cases e : z = i <;> simp [e,h,leafCode,liftSet]

structure Full (T : Theory) extends World where
  valid : ∀ {a}, Derives T a → holds a
  sets : ∀ i a, holds (.allSet i a) ↔ ∀ j, holds (a.instSet i j)

section
variable {T : Theory} {p a b : Formula}
private theorem mpT (f : Derives T (.imp a b)) (d : Derives T a) : Derives T b :=
  ⟨.mp f.some d.some⟩

private theorem logic (h : RCA0 ⊆ T) (g : ∀ w : World, w.holds a) : Derives T a :=
  RMLogic.weaken h (complete _ g)

private theorem chain (h : RCA0 ⊆ T) (f : Derives T (.imp a b)) (d : Derives T (.imp p a)) :
    Derives T (.imp p b) := by
  refine mpT (mpT (logic h ?_) f) d
  intro w
  simp only [w.imp]
  exact fun u v x => u (v x)

private def test (p : Formula) : Formula → Formula
  | .all i a => a.inst i (v (fresh (p.fv ∪ a.fv)))
  | .allSet i a => a.instSet i (fresh (p.fs ∪ a.fs))
  | a => a

private theorem checkTest (h : RCA0 ⊆ T) (d : Derives T (.imp p (test p a))) :
    Derives T (.imp p a) := by
  cases a with
  | all i a =>
    let j := fresh (p.fv ∪ a.fv)
    have hj : j ∉ p.fv ∪ a.fv := fun e => lt_irrefl j (freshGt _ _ e)
    simp only [Finset.mem_union,not_or] at hj
    exact chain h (RMLogic.weaken h (alphaImp (ren a i j hj.2)))
      ⟨.mp (.dist j _ _ hj.1) (.gen j d.some)⟩
  | allSet i a =>
    let j := fresh (p.fs ∪ a.fs)
    have hj : j ∉ p.fs ∪ a.fs := fun e => lt_irrefl j (freshGt _ _ e)
    simp only [Finset.mem_union,not_or] at hj
    exact chain h (RMLogic.weaken h (alphaImp (renS a i j hj.2)))
      ⟨.mp (.distSet j _ _ hj.1) (.genSet j d.some)⟩
  | _ => exact d

theorem fullComplete (h : RCA0 ⊆ T) (g : ∀ W : Full T, W.holds a) : Derives T a := by
  classical
  by_contra bad
  let C := {p : Formula // ¬ Derives T p.neg}
  have init : ¬ Derives T a.neg.neg := fun e => bad (mpT (logic h (by
    intro w; simp [w.imp,w.neg])) e)
  have : Nonempty Formula := ⟨a⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Formula
  have nextC (p : C) (b : Formula) : ∃ q : C, Derives T (.imp q.val p.val) ∧
      (Derives T (.imp q.val b) ∨ Derives T (.imp q.val (test p.val b).neg)) := by
    by_cases e : Derives T (.imp p.val b)
    · exact ⟨p,RMLogic.weaken h (assumeD _),.inl e⟩
    have ok : ¬ Derives T (p.val.conj (test p.val b).neg).neg := by
      intro d
      apply e
      apply checkTest h
      refine mpT (logic h ?_) d
      intro w
      simp [w.imp,w.neg,w.conj]
    exact ⟨⟨_,ok⟩,RMLogic.weaken h (leftD ..),.inr (RMLogic.weaken h (rightD ..))⟩
  let c : Nat → C := Nat.rec ⟨_,init⟩ fun n p => (nextC p (f n)).choose
  let H (b : Formula) := ∃ n, Derives T (.imp (c n).val b)
  have up {n m} (l : n ≤ m) : Derives T (.imp (c m).val (c n).val) := by
    induction l with
    | refl => exact RMLogic.weaken h (assumeD _)
    | step _ ih => exact chain h ih (nextC (c _) _).choose_spec.1
  have valid : ∀ {b}, Derives T b → H b := by
    intro b d
    exact ⟨0,mpT (logic h (by intro w; simp only [w.imp]; tauto)) d⟩
  have elimH {b d} : H (.imp b d) → H b → H d := by
    rintro ⟨n,r⟩ ⟨m,s⟩
    refine ⟨max n m,mpT (mpT (logic h ?_) (chain h r (up (le_max_left n m))))
      (chain h s (up (le_max_right n m)))⟩
    intro w
    simp only [w.imp]
    tauto
  have no {b} : H b.neg → ¬ H b := by
    rintro ⟨n,r⟩ ⟨m,s⟩
    apply (c (max n m)).property
    refine mpT (mpT (logic h ?_) (chain h r (up (le_max_left n m))))
      (chain h s (up (le_max_right n m)))
    intro w
    simp only [w.imp,w.neg]
    tauto
  have witness (b) (k : ¬ H b) : ∃ p, H (test p b).neg := by
    obtain ⟨n,rfl⟩ := hf b
    exact ⟨(c n).val,n+1,(nextC (c n) (f n)).choose_spec.2.resolve_left (fun d => k ⟨n+1,d⟩)⟩
  have negH (b) : H b.neg ↔ ¬ H b := by
    refine ⟨no,fun k => ?_⟩
    obtain ⟨p,r⟩ := witness b k
    apply elimH _ r
    apply valid
    apply RMLogic.weaken h
    apply contraposeD
    cases b with
    | all i b => exact ⟨.inst i b (v (fresh (p.fv ∪ b.fv))) _ rfl⟩
    | allSet i b => exact ⟨.instSet i b (fresh (p.fs ∪ b.fs)) _ rfl⟩
    | _ => exact assumeD _
  have impH (b d) : H (.imp b d) ↔ (H b → H d) := by
    refine ⟨elimH,fun e => ?_⟩
    by_cases u : H b
    · exact elimH (valid (logic h (by intro w; simp only [w.imp]; tauto))) (e u)
    exact elimH (valid (logic h (by intro w; simp only [w.imp,w.neg]; tauto))) ((negH _).mpr u)
  apply no (b := a) ⟨0,RMLogic.weaken h (assumeD _)⟩
  refine g ⟨⟨H,fun d => valid (RMLogic.weaken h d),negH,impH,?_⟩,valid,?_⟩
  · intro i b
    refine ⟨fun e t => elimH (valid ⟨.inst i b t _ rfl⟩) e,fun e => ?_⟩
    by_contra k
    obtain ⟨p,r⟩ := witness _ k
    exact no r (e _)
  · intro i b
    refine ⟨fun e j => elimH (valid ⟨.instSet i b j _ rfl⟩) e,fun e => ?_⟩
    by_contra k
    obtain ⟨p,r⟩ := witness _ k
    exact no r (e _)
end

theorem closeD {T : Theory} {a : Formula} (d : Derives T a) : Proves T (close a) := by
  have num (l : List Nat) : Derives T (l.foldr Formula.all a) := by
    induction l with
    | nil => exact d
    | cons x _ ih => exact ⟨.gen x ih.some⟩
  have sets (l k : List Nat) : Derives T (l.foldr Formula.allSet (k.foldr Formula.all a)) := by
    induction l with
    | nil => exact num k
    | cons x _ ih => exact ⟨.genSet x ih.some⟩
  exact sets _ _

variable (w : World)
def belongs (i : Nat) (x : w.Num) := w.holds (.mem (rep w x) i)
def Has (P : w.Num → Prop) := ∃ i, ∀ x, belongs w i x ↔ P x
theorem sMem (r : Env w) (t : Tm) (i : Nat) :
    S w r (.mem t i) ↔ belongs w i (E w r t) := by
  let u := t.subst (rep w ∘ r)
  have e : w.val u = w.val (rep w (E w r t)) := (vr ..).symm
  have sub (x y : Tm) (h : w.val x = w.val y) :
      w.holds (.mem x i) → w.holds (.mem y i) := by
    apply w.elim₂ _ ((w.eq ..).mpr h)
    exact ⟨.replace 0 (.mem (v 0) i) x y _ _ (by simp [Formula.Alpha,Formula.inst,
      Formula.subst,v,FirstOrder.Language.Term.subst,FOL.single])
      (by simp [Formula.Alpha,Formula.inst,Formula.subst,v,FirstOrder.Language.Term.subst,FOL.single])⟩
  exact ⟨sub _ _ e,sub _ _ e.symm⟩

variable {T : Theory} (W : Full T)
theorem sSets (r : Env W.toWorld) (i : Nat) (a : Formula) :
    S W.toWorld r (.allSet i a) ↔ ∀ j, S W.toWorld r (a.instSet i j) := by
  let σ := rep W.toWorld ∘ r
  have fix : Formula.binder i ((a.fs.erase i).image id) = i := by simp [Formula.binder]
  change W.holds ((Formula.allSet i a).subst σ id) ↔ _
  rw [Formula.subst,fix,show update id i i = id from by simp]
  rw [W.sets]
  apply forall_congr'
  intro j
  apply W.toWorld.alpha
  unfold Formula.instSet
  refine Eq.trans (substComp ..) (Eq.trans ?_ (Eq.symm (substComp ..)))
  apply substCongr _ _ _ _ _ _ rfl _ (by intros; rfl)
  intro z _
  change (σ z).subst FirstOrder.Language.Term.var = σ z
  exact tid _

theorem sExistsSet (r : Env W.toWorld) (i : Nat) (a : Formula) :
    S W.toWorld r (.exSet i a) ↔ ∃ j, S W.toWorld r (a.instSet i j) := by
  simp only [Formula.exSet,sNeg,sSets,Formula.instSet,Formula.subst,not_forall,not_not]

def collectSet (x u : Nat) (a : Formula) :=
  Formula.exSet u (.all x (.iff (.mem (v x) u) a))

theorem sCollect (r : Env W.toWorld) (x u : Nat) (a : Formula) (hu : u ∉ a.fs) :
    S W.toWorld r (collectSet x u a) ↔ Has W.toWorld (fun m => S W.toWorld (update r x m) a) := by
  rw [collectSet,sExistsSet]
  apply exists_congr
  intro j
  have fix : Formula.binder x (((Formula.iff (.mem (v x) u) a).fv.erase x).biUnion
      fun i => (v i).varFinset) = x := by
    simp [Formula.binder,v,FirstOrder.Language.Term.varFinset]
  change S _ _ ((Formula.all x _).subst v (update id u j)) ↔ _
  rw [Formula.subst,fix,show update v x (FirstOrder.Language.Term.var x) = v from update_eq_self x v]
  change S _ _ (.all x (.iff (.mem (v x) (update id u j u)) (a.instSet u j))) ↔ _
  have e : (a.instSet u j).Alpha a := by
    have h := substCongr a a v v (update id u j) id rfl (by intros; rfl)
      (fun z hz => update_of_ne (fun (e : z = u) => hu (e ▸ hz)) _ _)
    rw [show v = (FirstOrder.Language.Term.var : Nat → Tm) from rfl,unchanged] at h
    exact h
  simp only [sAll,sIff,sMem,ev,update_self]
  apply forall_congr'
  intro m
  apply iff_congr Iff.rfl
  exact W.alpha (substCongr _ _ _ _ _ _ e (by intros; rfl) (by intros; rfl))

def Closed (w : World) (C : Formula → Prop) :=
  ∀ a, C a → ∀ x r, Has w (fun m => S w (update r x m) a)

theorem ofScheme {C} (h : comprehensionScheme C ⊆ T) : Closed W.toWorld C := by
  intro a d x r
  let u := fresh a.fs
  have hu : u ∉ a.fs := fun e => lt_irrefl u (freshGt _ _ e)
  apply (sCollect W r x u a hu).mp
  apply W.valid
  apply RMLogic.parameters
  apply RMLogic.specializeClosure
  exact ⟨.premise _ (h ⟨x,u,a,d,hu,rfl⟩)⟩

theorem boundedCA : Closed W.toWorld Delta0 := by
  intro a d x r
  let u := fresh a.fs
  have hu : u ∉ a.fs := fun e => lt_irrefl u (freshGt _ _ e)
  have mem : deltaInstance x u a a.neg ∈ RCA0 :=
    Or.inr ⟨x,u,a,a.neg,sd d,sd (.neg d),hu,hu,rfl⟩
  have f : Derives RCA0 (.imp (.all x (.iff a a.neg.neg)) (collectSet x u a)) :=
    RMLogic.specializeClosure ⟨.premise _ mem⟩
  apply (sCollect W r x u a hu).mp
  have k : S W.toWorld r _ := W.satProof _ f
  exact (sImp ..).mp k (by simp [sAll,sIff,sNeg])

theorem viaFull {a : Formula} (h : RCA0 ⊆ T)
    (g : ∀ W : Full T, ∀ r, S W.toWorld r a) : Proves T (close a) := by
  apply closeD
  apply fullComplete h
  intro U
  let V := U.toWorld
  rw [← V.satId,← congSat V a (rep V ∘ (V.val ∘ v)) v (by simp)]
  exact g U _

theorem toScheme {C} (h : RCA0 ⊆ T) (g : ∀ W : Full T, Closed W.toWorld C) :
    provesScheme T (comprehensionScheme C) := by
  rintro _ ⟨x,u,a,d,hu,rfl⟩
  exact viaFull (a := collectSet x u a) h fun U r => (sCollect U r x u a hu).mpr (g U a d x r)

theorem sInst (r : Env w) (a : Formula) (i : Nat) (t : Tm) :
    S w r (a.inst i t) ↔ S w (update r i (E w r t)) a := by
  refine (w.satInst ..).trans (congSat _ _ _ _ ?_)
  intro j _
  by_cases h : j = i <;> simp [h,E,World.E]

theorem induction : Expected.induction := by
  rintro _ ⟨x,a,d,rfl⟩
  unfold inductionInstance
  apply viaFull Set.subset_union_left
  intro U r
  obtain ⟨j,h⟩ := ofScheme U (C := Formula.IsArithmetic) Set.subset_union_right a d x r
  change S _ _ (.imp (.conj (a.inst x zero) (.all x (.imp a (a.inst x (succ (v x)))))) (.all x a))
  simp only [sImp,sAnd,sAll,sInst,ez,es,ev,update_self,update_idem,← h]
  rintro ⟨b,k⟩
  exact inductionS U.toWorld r x (.mem (v x) j) (sd (.mem ..)) (belongs U.toWorld j)
    (by simp [sMem]) b k

theorem sBound (r : Env w) (i j : Nat) (a : Formula) (h : j ≠ i) :
    S w r (boundedEx false i (v j) a) ↔ ∃ x, x ≤ r j ∧ S w (update r i x) a := by
  change S w r (.ex i (.conj (le (v i) (v j)) a)) ↔ _
  simp [sEx,sAnd,sLe,h]

theorem boundD {i j : Nat} (h : j ≠ i) {a} (d : Delta0 a) :
    Delta0 (boundedEx false i (v j) a) :=
  .ex false _ _ (by simp [v,FirstOrder.Language.Term.varFinset,h.symm]) d

theorem moveHas {P Q : w.Num → Prop} (h : Has w P) (e : ∀ x, P x ↔ Q x) : Has w Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

/-- A tuple code determines a finite sequence of environment updates.
Every bounded test can be pulled back through these updates. -/
structure Stack where
  rel : w.Num → (Env w → Env w) → Prop
  used : Finset Nat
  idle : ∀ c f, rel c f → ∀ i ∉ used, ∀ r x, f (update r i x) = update (f r) i x ∧ f r i = r i
  pull : ∀ a, Delta0 a → ∀ L : Finset Nat, ∃ z b, z ∉ L ∧ Delta0 b ∧
    ∀ c f, rel c f → ∀ r, S w (update r z c) b ↔ S w (f r) a

theorem outside (s : Finset Nat) : ∃ z, z ∉ s :=
  ⟨fresh s,fun e => lt_irrefl _ (freshGt _ _ e)⟩

def emptyStack : Stack w where
  rel _ f := f = id
  used := ∅
  idle := by rintro _ _ rfl _ _ _ _; exact ⟨rfl,rfl⟩
  pull := by
    intro a d L
    obtain ⟨z,h⟩ := outside (L ∪ a.fv)
    simp only [Finset.mem_union,not_or] at h
    exact ⟨z,a,h.1,d,by rintro c _ rfl r; exact sIdle w r h.2 c⟩

-- The old test's input slot must be distinct from the new value slot.
def push (s : Stack w) (i : Nat) : Stack w where
  rel n g := ∃ c f y, s.rel c f ∧ n = pairN w c y ∧ g = fun r => update (f r) i y
  used := insert i s.used
  idle := by
    rintro _ _ ⟨c,f,y,h,rfl,rfl⟩ j hj r x
    simp only [Finset.mem_insert,not_or] at hj
    obtain ⟨e,k⟩ := s.idle c f h j hj.2 r x
    simp [e,k,hj.1,update_comm (Ne.symm hj.1)]
  pull := by
    intro a d L
    obtain ⟨j,hj⟩ := outside (insert i (s.used ∪ a.fv))
    simp only [Finset.mem_insert,Finset.mem_union,not_or] at hj
    let t := boundedEx false i (v j) (.conj (.equal (v i) (v j)) a)
    obtain ⟨k,b,hk,db,p⟩ := s.pull t (boundD hj.1 (dc (.equal ..) d)) {j}
    simp only [Finset.mem_singleton] at hk
    obtain ⟨z,hz⟩ := outside (insert k (insert j (L ∪ b.fv)))
    simp only [Finset.mem_insert,Finset.mem_union,not_or] at hz
    refine ⟨z,boundedEx false j (v z) (boundedEx false k (v z)
      (.conj (.equal (v z) (pair (v k) (v j))) b)),hz.2.2.1,
      boundD hz.2.1 (boundD hz.1 (dc (.equal ..) db)),?_⟩
    rintro _ _ ⟨c,f,y,h,rfl,rfl⟩ r
    have q : S w (update (update r j y) k c) b ↔ S w (update (f r) i y) a := by
      rw [p c f h,(s.idle c f h j hj.2.1 r y).1]
      simp [t,sBound _ _ _ _ _ hj.1,sAnd,sEq,Ne.symm hj.1,update_comm hj.1,sIdle w _ hj.2.2]
    simp only [sBound _ _ _ _ _ hz.2.1,sBound _ _ _ _ _ hz.1,sAnd,sEq,ep,ev,
      update_of_ne (Ne.symm hz.1),update_of_ne (Ne.symm hz.2.1),update_of_ne (Ne.symm hk),update_self,
      update_comm hz.2.1,update_comm hz.1,sIdle w _ hz.2.2.2]
    constructor
    · rintro ⟨u,_,v',_,e,g⟩
      obtain ⟨rfl,rfl⟩ := pInj w e
      exact q.mp g
    · exact fun e => ⟨y,(pBound w c y).2,c,(pBound w c y).1,rfl,q.mpr e⟩

theorem atomic (ca : Closed w Sigma1) (s : Stack w) (r : Env w) (b : Formula) (e : Delta0 b) :
      ∃ j, ∀ c f, s.rel c f → (belongs w j c ↔ S w (f r) b) := by
    obtain ⟨z,t,_,dt,h⟩ := s.pull b e ∅
    obtain ⟨j,k⟩ := ca t (sd dt) z r
    exact ⟨j,fun c f g => (k c).trans (h c f g r)⟩
theorem truth (ca : Closed w Sigma1) (a : Formula) (d : a.IsArithmetic)
    (s : Stack w) (r : Env w) :
    ∃ j, ∀ c f, s.rel c f → (belongs w j c ↔ S w (f r) a) := by
  induction a generalizing s with
  | equal _ _ => exact atomic w ca s r _ (.equal ..)
  | mem _ _ => exact atomic w ca s r _ (.mem ..)
  | setEq i j =>
    by_cases h : w.holds (.setEq i j)
    · obtain ⟨k,g⟩ := ca _ (sd (.equal zero zero)) 0 r
      exact ⟨k,fun c f _ => (g c).trans (by dsimp only; rw [sEq]; exact iff_of_true rfl h)⟩
    · obtain ⟨k,g⟩ := ca _ (sd (.neg (.equal zero zero))) 0 r
      exact ⟨k,fun c f _ => (g c).trans (by dsimp only; rw [sNeg,sEq]; exact iff_of_false (by simp) h)⟩
  | allSet _ _ => contradiction
  | neg a ih =>
    obtain ⟨j,g⟩ := ih d s
    obtain ⟨k,q⟩ := ca _ (sd (.neg (.mem (v 0) j))) 0 r
    exact ⟨k,fun c f h => (q c).trans (by simp [sNeg,sMem,g c f h])⟩
  | imp a b ia ib =>
    obtain ⟨j,g⟩ := ia d.1 s
    obtain ⟨k,q⟩ := ib d.2 s
    obtain ⟨l,p⟩ := ca _ (sd (.imp (.mem (v 0) j) (.mem (v 0) k))) 0 r
    exact ⟨l,fun c f h => (p c).trans (by simp [sImp,sMem,g c f h,q c f h])⟩
  | all i a ih =>
    obtain ⟨j,g⟩ := ih d (push w s i)
    obtain ⟨k,q⟩ := ca _ (sx 1 (sd (.neg (.mem (pair (v 0) (v 1)) j)))) 0 r
    obtain ⟨l,p⟩ := ca _ (sd (.neg (.mem (v 0) k))) 0 r
    refine ⟨l,fun c f h => (p c).trans ?_⟩
    have e (y) := g (pairN w c y) (fun r => update (f r) i y) ⟨c,f,y,h,rfl,rfl⟩
    simp [sNeg,sMem,q,sEx,ep,e,sAll]

theorem projection : Expected.projection := by
  apply toScheme Set.subset_union_left
  intro U a d x r
  let V := U.toWorld
  have ca := ofScheme U (C := Sigma1) Set.subset_union_right
  obtain ⟨j,h⟩ := truth V ca a d (push V (emptyStack V) x) r
  apply moveHas V (ca _ (sd (.mem (pair zero (v x)) j)) x r)
  intro y
  simp only [sMem,ep,ez,ev,update_self]
  exact h _ (fun r => update r x y) ⟨0,id,y,rfl,rfl,rfl⟩

theorem paired (ca : Closed w Delta0) (a : Formula) (d : Delta0 a) (x y : Nat)
    (xy : x ≠ y) (r : Env w) :
    ∃ j, ∀ n m, belongs w j (pairN w n m) ↔ S w (update (update r x n) y m) a := by
  obtain ⟨z,h⟩ := outside (insert x (insert y a.fv))
  simp only [Finset.mem_insert,not_or] at h
  obtain ⟨j,k⟩ := ca _ (boundD h.1 (boundD h.2.1 (dc
    (.equal (v z) (pair (v x) (v y))) d))) z r
  refine ⟨j,fun n m => (k _).trans ?_⟩
  simp only [sBound _ _ _ _ _ h.1,sBound _ _ _ _ _ h.2.1,sAnd,sEq,ep,ev,
    update_of_ne (Ne.symm h.1),update_of_ne (Ne.symm h.2.1),update_of_ne xy,update_self,
    update_comm h.1,update_comm h.2.1,sIdle w _ h.2.2]
  constructor
  · rintro ⟨u,_,t,_,e,g⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    exact g
  · exact fun e => ⟨n,(pBound w n m).1,m,(pBound w n m).2,rfl,e⟩

open private standard graft from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
theorem rangeD (g : Nat) : Derives (RCA0 ∪ ranges) (.imp (injection g) (imageExists g)) := by
  have d : Derives (RCA0 ∪ ranges) (.imp (injection 0) (imageExists 0)) :=
    RMLogic.specializeClosure ⟨.premise _ (Or.inr rfl)⟩
  apply RMLogic.instantiateSet 0 g ⟨.genSet 0 d.some⟩
  unfold Formula.Alpha Formula.instSet
  rw [standard,← unchanged (.imp (injection g) (imageExists g)),standard]
  simp only [injection,imageExists,functionOn,graphAt,pairMem,Formula.conj,Formula.iff,
    Formula.exSet,Formula.ex,Formula.alphaCode,graft]
  simp [liftSet,leafCode]

def edge (g : Nat) (x y : w.Num) := belongs w g (pairN w x y)

theorem useRange (U : Full (RCA0 ∪ ranges)) (g : Nat)
    (totalG : ∀ x, ∃ y, edge U.toWorld g x y ∧ ∀ z, edge U.toWorld g x z → z = y)
    (injG : ∀ x y z, edge U.toWorld g x z → edge U.toWorld g y z → x = y) :
    Has U.toWorld (fun y => ∃ x, edge U.toWorld g x y) := by
  let V := U.toWorld
  let r : Env V := fun _ => 0
  have t : S V r (.imp (injection g) (imageExists g)) :=
    U.valid (RMLogic.parameters _ _ (rangeD g))
  rw [sImp] at t
  have e : S V r (injection g) := by
    simp [injection,functionOn,graphAt,pairMem,sAnd,sAll,sEx,sEq,sImp,sMem,ep,
      show ∀ i, (FirstOrder.Language.Term.var i : Tm) = v i from fun _ => rfl]
    exact ⟨totalG,injG⟩
  have u := (sCollect U r 1 (g+1) (.ex 0 (graphAt g (v 0) (v 1)))
    (by simp [Formula.ex,graphAt,pairMem,Formula.fs])).mp (t e)
  apply moveHas V u
  intro y
  simp [sEx,graphAt,pairMem,sMem,ep,edge,V]

def first (j : Nat) (x y : w.Num) :=
  edge w j x y ∧ ∀ z, z < y → ¬ edge w j x z

theorem minimum (j : Nat) (x : w.Num) (h : ∃ y, edge w j x y) : ∃ y, first w j x y := by
  by_contra bad
  let P := fun y : w.Num => ∀ z, z < y → ¬ edge w j x z
  have step (y) (hy : P y) : P (y+1) := by
    intro z hz
    rcases below w hz with l|rfl
    · exact hy z l
    · exact fun e => bad ⟨z,e,hy⟩
  have g : ∀ y, P y := inductionS w (fun _ => x) 1 _
    (sd (dl (show 2 ≠ 1 by decide) (.neg (.mem (pair (v 0) (v 2)) j)))) P
    (by intro y; simp [sLoop _ _ _ _ _ (show 2 ≠ 1 by decide),sNeg,sMem,ep,P,edge])
    (fun z l => ((w.nn z).not_gt l).elim) step
  obtain ⟨y,e⟩ := h
  exact g (y+1) y ((w.discrete ..).mp le_rfl) e

def hit (j : Nat) (s x : w.Num) := ∃ y, s = pairN w x y ∧ first w j x y
def output (j : Nat) (s t : w.Num) :=
  (∃ x, hit w j s x ∧ t = x+x) ∨ ((¬ ∃ x, hit w j s x) ∧ t = s+s+1)

def hitF (j : Nat) := boundedEx false 3 (v 0)
  (.conj (.equal (v 0) (pair (v 2) (v 3)))
    (.conj (.mem (pair (v 2) (v 3)) j)
      (boundedAll true 4 (v 3) (.neg (.mem (pair (v 2) (v 4)) j)))))

theorem hitD (j : Nat) : Delta0 (hitF j) :=
  boundD (by decide) (dc (.equal ..) (dc (.mem ..) (dl (by decide) (.neg (.mem ..)))))

theorem hitSat (j : Nat) (r : Env w) : S w r (hitF j) ↔ hit w j (r 0) (r 2) := by
  simp [hitF,sBound _ _ _ _ _ (show 0 ≠ 3 by decide),sAnd,sEq,sMem,ep,
    sLoop _ _ _ _ _ (show 4 ≠ 3 by decide),sNeg,hit,first,edge]
  constructor
  · rintro ⟨y,_,h⟩
    exact ⟨y,h⟩
  · rintro ⟨y,e,h⟩
    exact ⟨y,e.symm ▸ (pBound w (r 2) y).2,e,h⟩

def outputF (j : Nat) :=
  Formula.disj (boundedEx false 2 (v 0) (.conj (hitF j) (.equal (v 1) (add (v 2) (v 2)))))
    (.conj (.neg (boundedEx false 2 (v 0) (hitF j))) (.equal (v 1) (succ (add (v 0) (v 0)))))

theorem outputD (j : Nat) : Delta0 (outputF j) :=
  .imp (.neg (boundD (by decide) (dc (hitD j) (.equal ..))))
    (dc (.neg (boundD (by decide) (hitD j))) (.equal ..))

theorem ea (r : Env w) (x y) : E w r (add x y) = E w r x + E w r y := w.eAdd ..

theorem hitLe {j : Nat} {s x : w.Num} (h : hit w j s x) : x ≤ s := by
  obtain ⟨y,rfl,_⟩ := h
  exact (pBound w x y).1

theorem outputSat (j : Nat) (r : Env w) : S w r (outputF j) ↔ output w j (r 0) (r 1) := by
  simp only [outputF,sOr,sAnd,sNeg,sBound _ _ _ _ _ (show 0 ≠ 2 by decide),hitSat,sEq,es,ea,ev,
    update_self,update_of_ne (show 0 ≠ 2 by decide),update_of_ne (show 1 ≠ 2 by decide),output]
  apply or_congr
  · exact exists_congr fun x => and_iff_right_of_imp fun e => hitLe w e.1
  · exact and_congr (not_congr (exists_congr fun x => and_iff_right_of_imp (hitLe w))) Iff.rfl

theorem doubleInj {x y : w.Num} (h : x+x = y+y) : x = y := by
  rcases lt_trichotomy x y with l|e|l
  · exact ((add_lt_add l l).ne h).elim
  · exact e
  · exact ((add_lt_add l l).ne h.symm).elim

theorem parity (x y : w.Num) : x+x ≠ y+y+1 := by
  rcases le_or_gt x y with l|l
  · exact ((add_le_add l l).trans_lt ((w.discrete ..).mp le_rfl)).ne
  · have k : y+1 ≤ x := (w.discrete ..).mpr l
    rw [add_assoc]
    exact (add_lt_add_of_lt_of_le l k).ne'

theorem outputTotal (j : Nat) (s : w.Num) :
    ∃ t, output w j s t ∧ ∀ z, output w j s z → z = t := by
  by_cases h : ∃ x, hit w j s x
  · obtain ⟨x,hx⟩ := h
    refine ⟨x+x,.inl ⟨x,hx,rfl⟩,?_⟩
    rintro z (⟨u,hu,rfl⟩|⟨k,_⟩)
    · obtain ⟨y,e,_⟩ := hx
      obtain ⟨v',f,_⟩ := hu
      rw [(pInj w (f.symm.trans e)).1]
    · exact (k ⟨x,hx⟩).elim
  · refine ⟨s+s+1,.inr ⟨h,rfl⟩,?_⟩
    rintro z (⟨u,hu,_⟩|⟨_,e⟩)
    · exact (h ⟨u,hu⟩).elim
    · exact e

theorem outputInj (j : Nat) (s t z : w.Num) :
    output w j s z → output w j t z → s = t := by
  rintro (⟨x,hx,rfl⟩|⟨_,rfl⟩) (⟨u,hu,e⟩|⟨_,e⟩)
  · obtain rfl := doubleInj w e
    obtain ⟨y,rfl,p,k⟩ := hx
    obtain ⟨v',rfl,q,l⟩ := hu
    rcases lt_trichotomy y v' with a|a|a
    · exact (l y a p).elim
    · rw [a]
    · exact (k v' a q).elim
  · exact (parity w _ _ e).elim
  · exact (parity w _ _ e.symm).elim
  · exact doubleInj w (add_right_cancel e)

theorem evenRange (j : Nat) (x : w.Num) :
    (∃ s, output w j s (x+x)) ↔ ∃ y, edge w j x y := by
  constructor
  · rintro ⟨s,⟨u,⟨y,_,hy,_⟩,e⟩|⟨_,e⟩⟩
    · rw [doubleInj w e]
      exact ⟨y,hy⟩
    · exact (parity w _ _ e).elim
  · intro h
    obtain ⟨y,hy⟩ := minimum w j x h
    exact ⟨pairN w x y,.inl ⟨x,⟨y,rfl,hy⟩,rfl⟩⟩

theorem relativeProjection (U : Full (RCA0 ∪ ranges)) (j : Nat) :
    Has U.toWorld (fun x => ∃ y, edge U.toWorld j x y) := by
  let V := U.toWorld
  let r : Env V := fun _ => 0
  obtain ⟨g,h⟩ := paired V (boundedCA U) _ (outputD j) 0 1 (by decide) r
  have e (x y) : edge U.toWorld g x y ↔ output V j x y := by
    exact (h x y).trans (by simp [outputSat])
  have t := useRange U g (by simpa only [e] using outputTotal V j)
    (by simpa only [e] using outputInj V j)
  obtain ⟨k,hk⟩ := t
  apply moveHas V (boundedCA U _ (.mem (add (v 0) (v 0)) k) 0 r)
  intro x
  simp only [sMem,ea,ev,update_self,hk,e]
  exact evenRange V j x

theorem fromRanges : Expected.fromRanges := by
  apply toScheme Set.subset_union_left
  intro U a d x r
  obtain ⟨L,h⟩ := approx (sigma a d)
  obtain ⟨y,hy⟩ := outside (insert x L)
  simp only [Finset.mem_insert,not_or] at hy
  obtain ⟨b,db,k⟩ := h y hy.2
  obtain ⟨j,q⟩ := paired U.toWorld (boundedCA U) b db x y (Ne.symm hy.1) r
  apply moveHas U.toWorld (relativeProjection U j)
  intro n
  exact (exists_congr (q n)).trans (k U.toWorld (update r x n)).1.symm

end
end PC2D1.FND05.RMProjection
