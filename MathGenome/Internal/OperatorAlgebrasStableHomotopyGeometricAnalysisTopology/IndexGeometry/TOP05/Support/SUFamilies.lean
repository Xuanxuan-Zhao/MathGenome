import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottInverse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SUFamilies
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP05.SUFamilies
open ClassicalGroups ThomTowerSpec ThomTowerSpec.Bott P202Specs.Topology JointTopology.Homotopy
open BottSpec FamilyLoopsSpec BundleGroup Products
open BundleKSpec (K0 ofBundle)
open scoped Real unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] {k m : ℕ}

theorem onto : Function.Surjective circleParam := by
  intro w
  have hp : 0 < 2 * π := by positivity
  suffices ∃ a ∈ Set.Icc 0 (2 * π), Circle.exp a = w by
    obtain ⟨a,⟨ha,hb⟩,hw⟩ := this
    exact ⟨⟨a / (2 * π),div_nonneg ha hp.le,(div_le_one hp).mpr hb⟩,
      by change Circle.exp (a / _ * _) = _; rwa [div_mul_cancel₀ _ hp.ne']⟩
  have h := Complex.arg_le_pi w
  by_cases hw : 0 ≤ Complex.arg w
  · exact ⟨_,⟨hw,by linarith⟩,Circle.exp_arg w⟩
  · exact ⟨Complex.arg w + 2 * π,⟨by linarith [Complex.neg_pi_lt_arg w],by linarith⟩,
      (Circle.exp_add_two_pi _).trans (Circle.exp_arg w)⟩

private theorem seam (γ : Loops k) {s t : I} (h : circleParam s = circleParam t) :
    γ s = γ t := by
  have rep (r : I) : ∃ u : I, u.val < 1 ∧ circleParam r = circleParam u ∧ γ r = γ u := by
    rcases r.property.2.eq_or_lt with hr|hr
    · have : r = 1 := Subtype.ext hr
      subst r
      exact ⟨0,zero_lt_one,by simp [circleParam],by simp⟩
    exact ⟨r,hr,rfl,rfl⟩
  obtain ⟨u,hu,eu,gu⟩ := rep s
  obtain ⟨v,hv,ev,gv⟩ := rep t
  have hp : 0 < 2 * π := by positivity
  have mem (a : I) (ha : a.val < 1) : a.val * (2 * π) ∈ Set.Ico 0 (2 * π) :=
    ⟨mul_nonneg a.property.1 hp.le, mul_lt_of_lt_one_left hp ha⟩
  have he := Circle.exp_injOn_Ico (by simp : 2 * π - 0 ≤ 2 * π)
    (mem u hu) (mem v hv) (eu.symm.trans (h.trans ev))
  rw [gu,gv,show u = v from Subtype.ext (mul_right_cancel₀ hp.ne' he)]

theorem descend (f : C(X,Loops k)) :
    ∃ A : C(X × Circle,G k), ∀ x t, A (x,circleParam t) = f x t := by
  let q : C(X × I,X × Circle) :=
    ⟨fun p => (p.1,circleParam p.2), by unfold circleParam; fun_prop⟩
  have hq : Topology.IsQuotientMap q := by
    apply q.continuous.isClosedMap.isQuotientMap q.continuous
    rintro ⟨x,w⟩
    obtain ⟨t,rfl⟩ := onto w
    exact ⟨(x,t),rfl⟩
  let g : C(X × I,G k) := ⟨fun p => f p.1 p.2,(f.continuous.comp continuous_fst).eval continuous_snd⟩
  have hg : Function.FactorsThrough g q := by
    rintro ⟨x,s⟩ ⟨y,t⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj (show (x,circleParam s) = (y,circleParam t) from h)
    exact seam _ e
  exact ⟨hq.lift g hg,fun x t => DFunLike.congr_fun (hq.lift_comp g hg) (x,t)⟩

abbrev Tr (X : Type) [TopologicalSpace X] (k : ℕ) := PlaneBundle.trivial ℂ X k

def matrixLoop (A : C(X × Circle,G k)) : LoopIso (Tr X k) := by
  refine isoOf (fun p => Matrix.UnitaryGroup.toLinearEquiv (A p).val) ?_
  intro T _ p hp v
  erw [pulled _ _ p hp,pulled _ _ p hp,trivialGood k _ hp.fst,trivialGood k _ hp.fst]
  have c := continuous_subtype_val.comp (A.continuous.comp hp)
  constructor
  · exact fun h => (continuous_subtype_val.comp c).matrix_mulVec h
  · intro h
    refine ((continuous_subtype_val.comp c.inv).matrix_mulVec h).congr fun t => ?_
    exact (Matrix.UnitaryGroup.toLinearEquiv (A (p t)).val).symm_apply_apply (v t)

theorem realize (f : C(X,Loops k)) :
    ∃ g : LoopIso (Tr X k), normalized _ g ∧
      ∀ x t v, action g x (circleParam t) v = (f x t).val.val.mulVec v := by
  obtain ⟨A,hA⟩ := descend f
  have he (x : X) (t : I) (v : Fin k → ℂ) :
      action (matrixLoop A) x (circleParam t) v = (f x t).val.val.mulVec v :=
    congrArg (fun a : G k => a.val.val.mulVec v) (hA x t)
  refine ⟨matrixLoop A,?_,he⟩
  intro x v
  have h := he x 0 v
  rw [Path.source,show circleParam 0 = 1 by simp [circleParam]] at h
  exact h.trans (Matrix.one_mulVec v)

def pullTr (h : C(Y,X)) (k : ℕ) : ((Tr X k).pullback h).Iso (Tr Y k) := by
  refine isoOf (fun _ => LinearEquiv.refl ℂ (Fin k → ℂ)) ?_
  intro T _ p hp v
  exact (pulled (Tr X k) h p hp v).trans ((trivialGood k _ (h.continuous.comp hp) v).trans
    (trivialGood k p hp v).symm)

private theorem joinedProjection {B : Type} [TopologicalSpace B] {b : B}
    (hs : Subsingleton (HigherPi 1 B b)) (γ : Path b b) : Joined γ (Path.refl b) := by
  have eq := (higherPiOneEquiv b).symm.injective
    (hs.elim ((higherPiOneEquiv b).symm (loopClass γ))
      ((higherPiOneEquiv b).symm (loopClass (Path.refl b))))
  obtain ⟨H⟩ : γ.Homotopic (Path.refl b) := Quotient.exact (congrArg pathClass eq)
  exact ⟨⟨⟨H.eval,Path.continuous_uncurry_iff.mp H.continuous⟩,by simp,by simp⟩⟩

private theorem liftJoined {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    (p : C(E,B)) (hp : diskLifts p) (x : E) (b : B) (h : Joined (p x) b) :
    ∃ y, Joined x y ∧ p y = b := by
  obtain ⟨γ⟩ := h
  let H : C(HCG.Spec.kProd (Disk 0) I,B) :=
    ⟨fun z => γ (HCG.forgetK z).2,γ.continuous.comp HCGMaps.forgetContinuous.snd⟩
  obtain ⟨L,hL,pr⟩ := hp 0 H (ContinuousMap.const _ x) (fun _ => γ.source.symm)
  exact ⟨_,⟨⟨⟨fun t => L (HCG.forgetK.symm (0,t)),L.continuous.comp
    ((HCGMaps.product _ _).comp (continuous_const.prodMk continuous_id))⟩,hL 0,rfl⟩⟩,
    (pr 0 1).trans γ.target⟩

open BottInverse FamilyLoops.Clutch

theorem transferIndex {E F : PlaneBundle ℂ X} {u : LoopIso E} {v : LoopIso F}
    {a : K0 X} (e : E.Iso F) (ha : HasIndex u a)
    (he : ∀ x w z, action v x w (e.hom.linear x z) = e.hom.linear x (action u x w z)) :
    HasIndex v a := by
  intro D hd t ht p r hp hr
  rw [← value_of hd,← value_change e e he,← show ofBundle E = ofBundle F from BundleK.ofBundle_iso e]
  exact ha _ (clutches u) t ht p r hp hr

theorem uniqueIndex (c : classification) (f : C(X,Loops k)) : ∃! a, SUIndex f a := by
  obtain ⟨u,nu,hu⟩ := realize f
  obtain ⟨a,ha,uniq⟩ := (c X).1 _ u
  refine ⟨a,⟨u,nu,hu,ha⟩,?_⟩
  rintro b ⟨v,_,hv,hb⟩
  apply uniq
  apply transferIndex (isoRefl _) hb
  intro x w z
  obtain ⟨t,rfl⟩ := onto w
  exact (hu x t z).trans (hv x t z).symm

variable {f g : C(X,Loops k)} {a b : K0 X}

theorem pullIndex (n : naturality) (ha : SUIndex f a)
    (h : C(Y,X)) (q : K0 X →+ K0 Y) (hq : Pulls h q) : SUIndex (f.comp h) (q a) := by
  obtain ⟨u,_,hu,au⟩ := ha
  obtain ⟨v,hv,av⟩ := n X Y h q hq _ _ a au
  obtain ⟨w,nw,hw⟩ := realize (f.comp h)
  refine ⟨w,nw,hw,transferIndex (pullTr h k) av ?_⟩
  intro y z l
  obtain ⟨t,rfl⟩ := onto z
  change action w y _ l = action v y _ l
  rw [hv]
  exact (hw y t l).trans (hu (h y) t l).symm

theorem homotopyIndex (c : classification) (n : naturality) (ha : SUIndex f a)
    (h : f.Homotopic g) : SUIndex g a := by
  obtain ⟨H⟩ := h
  let L : C(I × X,Loops k) := ⟨H,H.continuous⟩
  let j (t : I) : C(X,I × X) := ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩
  have hj : (j 0).Homotopic (j 1) := ⟨⟨ContinuousMap.id _,fun _ => rfl,fun _ => rfl⟩⟩
  obtain ⟨d,hd,_⟩ := uniqueIndex c L
  have h0 := pullIndex n hd (j 0) _ (pb_of _)
  have h1 := pullIndex n hd (j 1) _ (pb_of _)
  rw [show L.comp (j 0) = f from ContinuousMap.ext H.apply_zero] at h0
  rw [show L.comp (j 1) = g from ContinuousMap.ext H.apply_one,
    ← BundleGroup.homotopy _ _ _ _ hj (pb_of _) (pb_of _),
    (uniqueIndex c f).unique h0 ha] at h1
  exact h1

theorem mulIndex (d : composition) (ha : SUIndex f a) (hb : SUIndex g b)
    (h : C(X,Loops k)) (he : ∀ x t, (h x t).val = (f x t).val * (g x t).val) :
    SUIndex h (a+b) := by
  obtain ⟨u,_,hu,au⟩ := ha
  obtain ⟨v,_,hv,av⟩ := hb
  obtain ⟨w,nw,hw⟩ := realize h
  refine ⟨w,nw,hw,d X _ u v w a b au av ?_⟩
  intro x z l
  obtain ⟨t,rfl⟩ := onto z
  rw [hw,hv,hu,he,Matrix.mulVec_mulVec]
  rfl

def trivialFamily (X : Type) [TopologicalSpace X] (k : ℕ) : C(X,Loops k) :=
  ContinuousMap.const _ (Path.refl _)

theorem trivialIndex (c : classification) (d : composition) :
    SUIndex (trivialFamily X k) 0 := by
  obtain ⟨a,ha,_⟩ := uniqueIndex c (trivialFamily X k)
  have h := mulIndex d ha ha (trivialFamily X k) (fun _ _ => (one_mul (1 : U ℂ k)).symm)
  have he : a + a = a + 0 := ((uniqueIndex c _).unique h ha).trans (add_zero a).symm
  rwa [← add_left_cancel he]

def orderedSum (X : Type) [TopologicalSpace X] (k m : ℕ) :
    ((Tr X k).sum (Tr X m)).Iso (Tr X (k+m)) := by
  let s := (splitVec ℂ k m).symm
  refine isoOf (fun x => (BundleGroup.join _ _ x).symm.trans s) ?_
  intro T _ p hp v
  let w : T → (Fin k → ℂ) × (Fin m → ℂ) :=
    fun t => (BundleGroup.join (Tr X k) (Tr X m) (p t)).symm (v t)
  refine (parts _ _ p hp v).trans ?_
  erw [trivialGood k p hp,trivialGood m p hp,trivialGood (k+m) p hp]
  constructor
  · intro h
    exact s.toLinearMap.continuous_of_finiteDimensional.comp
      (show Continuous w from h.1.prodMk h.2)
  · intro h
    have hw : Continuous w := (s.symm.toLinearMap.continuous_of_finiteDimensional.comp h).congr
      (fun t => s.symm_apply_apply (w t))
    exact ⟨hw.fst,hw.snd⟩

omit [CompactSpace X] [T2Space X] in
theorem ordered_apply (x : X) (u : Fin k → ℂ) (v : Fin m → ℂ) :
    (orderedSum X k m).hom.linear x (PencilSpec.coords (Tr X k) (Tr X m) x (u,v)) =
      (splitVec ℂ k m).symm (u,v) :=
  congrArg (splitVec ℂ k m).symm
    ((BundleGroup.join (Tr X k) (Tr X m) x).symm_apply_apply (u,v))

theorem blockIndex (c : classification) (ha : SUIndex f a)
    {l : C(X,Loops m)} (hb : SUIndex l b) (h : C(X,Loops (k+m)))
    (he : ∀ x t, (h x t).val.val = (diagU (f x t).val (l x t).val).val) :
    SUIndex h (a+b) := by
  obtain ⟨u,_,hu,au⟩ := ha
  obtain ⟨v,_,hv,av⟩ := hb
  obtain ⟨w,nw,hw⟩ := realize h
  obtain ⟨r,hr,ar⟩ := ((c X).2.2 _ _ u v a b au av).1
  refine ⟨w,nw,hw,transferIndex (orderedSum X k m) ar ?_⟩
  intro x z y
  obtain ⟨t,rfl⟩ := onto z
  obtain ⟨⟨i,j⟩,rfl⟩ := (PencilSpec.coords (Tr X k) (Tr X m) x).surjective y
  erw [hr x (circleParam t) i j,ordered_apply (k := k) (m := m) x i j,ordered_apply (k := k) (m := m) x (action u x _ i) (action v x _ j),
    hw,he,hu,hv]
  apply (splitVec ℂ k m).injective
  erw [diag_action,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

open private scalar_one column_conn from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

theorem comparison : SUFamiliesSpec.comparison := by
  intro c n d X _ _ _ k f
  refine ⟨uniqueIndex c f,?_⟩
  intro a ha
  refine ⟨fun _ _ _ _ => pullIndex n ha, fun _ => homotopyIndex c n ha,
    fun _ h _ hb => mulIndex d ha hb h, fun _ _ h _ hb => blockIndex c ha hb h,?_⟩
  intro h he
  rw [← add_zero a]
  apply blockIndex c ha (trivialIndex (k := 1) c d) h
  intro x t
  rw [he,ClassicalGroups.block,scalar_one]
  rfl

theorem loopsJoined (one : first) (col : columns) (fib : loopFiber) (lift : loopLifts)
    (k : ℕ) (γ δ : Loops k) : Joined γ δ := by
  induction k with
  | zero =>
    have e : γ = δ := by
      apply Path.ext
      funext t
      exact Subtype.ext (Subtype.ext (Matrix.ext fun i => Fin.elim0 i))
    rw [e]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      rw [@Subsingleton.elim (Loops 1) one γ δ]
    obtain ⟨j,p,_,_,hp,hj,hr,_⟩ := col k (by omega)
    obtain ⟨_,⟨e,_,_⟩⟩ := fib k j p hj hr
    have conn := column_conn (K := ℂ) (n := k) (2*k+1)
      (by rw [Complex.finrank_real_complex]; omega)
    let q := loopMap p (base (k+1))
    have intoFiber (z : Loops (k+1)) : ∃ y : FiberLoops p, Joined z y.val := by
      obtain ⟨y,h,hy⟩ := liftJoined q (lift p hp _) z _
        (joinedProjection (conn.2.2 0 (by omega) _) (q z))
      exact ⟨⟨y,hy⟩,h⟩
    obtain ⟨y,hy⟩ := intoFiber γ
    obtain ⟨z,hz⟩ := intoFiber δ
    have h := (ih (e.symm y) (e.symm z)).map e.continuous
    rw [e.apply_symm_apply,e.apply_symm_apply] at h
    exact hy.trans ((h.map continuous_subtype_val).trans hz.symm)

theorem rankZero : SUFamiliesSpec.rankZero := by
  intro one col fib lift c n d X _ _ _ k f a ha x q hq
  have hx := pullIndex n ha (ContinuousMap.const Unit x) q hq
  obtain ⟨γ⟩ := loopsJoined one col fib lift k (f x) (Path.refl _)
  have h : (f.comp (ContinuousMap.const Unit x)).Homotopic (trivialFamily Unit k) :=
    ⟨⟨⟨fun p => γ p.1,γ.continuous.comp continuous_fst⟩,fun _ => γ.source,fun _ => γ.target⟩⟩
  exact (uniqueIndex c _).unique (homotopyIndex c n hx h) (trivialIndex c d)

end IndexGeometry.TOP05.SUFamilies
