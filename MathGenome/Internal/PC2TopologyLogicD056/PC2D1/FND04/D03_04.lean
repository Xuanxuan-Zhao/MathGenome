import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hedberg

namespace PC2D1.FND04.TheoryT.Truncation
open Expr Syntax Judgment PathOps LiftT C04_01 C04_02 Hedberg
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {Γ : Ctx} {A B x y f p : Expr} {F G : Expr → Expr}

def Forms (F : Expr → Expr) : Prop := ∀ {Γ A}, Y Γ A → Y Γ (F A)

theorem fromTy (h : Y Γ A) (i : M Γ x A) : Y Γ (pathsFrom A x) :=
  relpi (ok h) h (slot h i)

theorem ctrTy : Forms contractible := fun h =>
  relsigma (ok h) h (fromTy (wk h.1 h) (vz h.1))

theorem pathsTy (a : Forms F) : Forms (onPaths F) := by
  intro Γ A h
  have k := wk h.1 h
  exact relpi (ok h) h (relpi (ok k) k (a (slot k (vz h.1))))

theorem levelTy (n : Nat) : Forms (level n) := by
  induction n with
  | zero => exact ctrTy
  | succ n ih => exact pathsTy ih

-- Specialize a dependent function to the variable in the extended context.
theorem specializeFresh (h : Y Γ A) (b : Y (A :: Γ) B) (u : M Γ f (pi A B)) :
    Holds (A :: Γ) B := by
  have v := wkM h.1 u
  change M _ _ (pi (up 1 A) (under 1 1 B)) at v
  have t := relapp (ok (wk h.1 h)) (wk h.1 h) (wkB h.1 b) v (vz h.1)
  have e : inst (under 1 1 B) [var 0] = B := by
    unfold inst under
    rw [sr]
    have eq : (fun i => env 0 [var 0] (Nat.repeat liftRen 1 (· + 1) i)) = var := by
      funext i; cases i <;> rfl
    rw [eq,varSub]
  rw [e] at t
  exact ⟨_,t.1⟩

theorem liftConversion (a : Forms F) (b : Forms G) (c : Converts F G) :
    Converts (onPaths F) (onPaths G) := by
  intro Γ A f h u
  have H : Y Γ A := same h
  have k := wk h H
  have d := slot k (vz h)
  obtain ⟨v,hv⟩ := specializeFresh H (relpi (ok k) k (a d)) (same u)
  obtain ⟨w,hw⟩ := specializeFresh k (a d) (same hv)
  exact (abstractPi H (abstractPi k ⟨b d,c d.1 hw⟩)).2

theorem subPaths (σ : Nat → Expr) (A x : Expr) :
    subst σ (pathsFrom A x) = pathsFrom (subst σ A) (subst σ x) := by
  simp only [pathsFrom,pi,subst,subId,comm01,liftZero]

theorem upPaths (A x : Expr) :
    up 1 (pathsFrom A x) = pathsFrom (up 1 A) (up 1 x) := by
  simpa only [shiftVar] using subPaths (fun i => var (i+1)) A x

theorem plugPaths (A x : Expr) :
    inst (pathsFrom (up 1 A) (var 0)) [x] = pathsFrom A x := by
  simp only [inst,subPaths,envUp,envNil,upZero,subVar,env0]

def reach (A x f y : Expr) := app A (ident (up 1 A) (up 1 x) (var 0)) f y

theorem reachT (h : Y Γ A) (i : M Γ x A) (u : M Γ f (pathsFrom A x)) (j : M Γ y A) :
    M Γ (reach A x f y) (ident A x y) := by
  have t := relapp (ok h) h (slot h i) u j
  simp only [inst,subId,envUp,envNil,upZero,subVar,env0] at t
  exact t

theorem subReach (σ : Nat → Expr) (A x f y : Expr) :
    subst σ (reach A x f y) = reach (subst σ A) (subst σ x) (subst σ f) (subst σ y) := by
  simp only [reach,subapp,subId,comm01,subVar,liftZero]

theorem upCtr (A : Expr) : up 1 (contractible A) = contractible (up 1 A) := by
  rw [← shiftVar]
  simp only [contractible,D03_01.s_sigma,subPaths,comm01,subVar,liftZero,shiftVar]

theorem center : Converts contractible id := by
  intro Γ A t h u
  have H : Y Γ A := same h
  exact ⟨_,(relfst (ok H) H (fromTy (wk h H) (vz h)) (same u)).1⟩

theorem connected (h : Y Γ A) (u : M Γ f (contractible A)) (i : M Γ x A) (j : M Γ y A) :
    Holds Γ (ident A x y) := by
  have b := fromTy (wk h.1 h) (vz h.1)
  have c := relfst (ok h) h b u
  have d := relsnd (ok h) h b u
  rw [plugPaths] at d
  exact ⟨_,(catRel h i c (invRel h c i (reachT h c d i)) j (reachT h c d j)).1⟩

theorem ctrProp : Converts contractible propType := by
  intro Γ A t h u
  have H : Y Γ A := same h
  have k := wk h H
  have v := wkM k.1 (wkM h (same u : M Γ t (contractible A)))
  rw [upCtr,upCtr] at v
  exact (abstractPi H (abstractPi k ⟨slot k (vz h),
    connected (wk k.1 k) v (wkM k.1 (vz h)) (vz k.1)⟩)).2

def canonical (A x f y : Expr) :=
  cat A x x y (inv A x x (reach A x f x)) (reach A x f y)

theorem canonicalT (h : Y Γ A) (i : M Γ x A) (u : M Γ f (pathsFrom A x)) (j : M Γ y A) :
    M Γ (canonical A x f y) (ident A x y) :=
  catRel h i i (invRel h i i (reachT h i u i)) j (reachT h i u j)

theorem uniquePath (h : Y Γ A) (i : M Γ x A) (u : M Γ f (pathsFrom A x))
    (j : M Γ y A) (a : M Γ p (ident A x y)) :
    Holds Γ (ident (ident A x y) (canonical A x f y) p) := by
  have v := liftM h i u
  rw [upMore 1 (pathsFrom A x),upPaths,upPaths,← upMore 1,← upMore 1] at v
  have H := liftY h i h
  have I := liftM h i i
  have J := endpoint h i
  have m := idT (idT H I J) (canonicalT H I v J) (edge h i)
  have t := Jholds h i j a m (by
    simp only [inst,canonical,subId,subcat,subinv,subReach,sub2,subVar,env0,env1]
    exact leftInv h.1 i.1 i.1 (reachT h i u i).1)
  simp only [inst,canonical,subId,subcat,subinv,subReach,sub2,subVar,env0,env1] at t
  exact t

theorem contractPaths (h : Y Γ A) (i : M Γ x A) (u : M Γ f (pathsFrom A x)) (j : M Γ y A) :
    Holds Γ (contractible (ident A x y)) := by
  have d := idT h i j
  have c := canonicalT h i u j
  have v := wkM d.1 u
  rw [upPaths] at v
  have a := vz d.1
  rw [upId] at a
  have e := uniquePath (wk d.1 h) (wkM d.1 i) v (wkM d.1 j) a
  have w : up 1 (canonical A x f y) = canonical (up 1 A) (up 1 x) (up 1 f) (up 1 y) := by
    rw [← shiftVar]
    simp only [canonical,subcat,subinv,subReach,shiftVar]
  have r : Holds Γ (inst (pathsFrom (up 1 (ident A x y)) (var 0)) [canonical A x f y]) := by
    rw [plugPaths]
    refine (abstractPi d ⟨slot d c,?_⟩).2
    rw [w,upId]
    exact e
  obtain ⟨t,ht⟩ := r
  exact ⟨_,(relpair (ok d) d (fromTy (wk d.1 d) (vz d.1)) c (same ht)).1⟩

theorem propLevel : Converts propType (level 1) := by
  intro Γ A t h u
  have H : Y Γ A := same h
  have k := wk h H
  obtain ⟨f,hf⟩ := specializeFresh H (fromTy k (vz h)) (same u)
  have v := wkM k.1 (same hf : M _ f (pathsFrom (up 1 A) (var 0)))
  rw [upPaths] at v
  exact (abstractPi H (abstractPi k ⟨ctrTy (slot k (vz h)),
    contractPaths (wk k.1 k) (wkM k.1 (vz h)) v (vz k.1)⟩)).2

theorem propositionsThm : propositions :=
  ⟨propLevel, liftConversion ctrTy (G := id) (fun h => h) center⟩

theorem propTy : Forms propType := pathsTy (F := id) (fun h => h)

theorem setsThm : sets :=
  ⟨liftConversion propTy (levelTy 1) propositionsThm.1,
   liftConversion (levelTy 1) propTy propositionsThm.2⟩

theorem monotoneThm : monotone := by
  intro n
  induction n with
  | zero =>
    intro Γ A t h u
    obtain ⟨v,hv⟩ := ctrProp h u
    exact propLevel h hv
  | succ n ih => exact liftConversion (levelTy n) (levelTy (n+1)) ih

theorem decidableSetsThm : decidableSets := Hedberg.hedberg

end PC2D1.FND04.TheoryT.Truncation
