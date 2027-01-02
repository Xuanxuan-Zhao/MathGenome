import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerCartan
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerCartanBounded
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerCartanProduct

/-!
# Cartan formulas for odd-primary reduced powers

The comparison of the two product diagonals gives a sum over even resolution
indices. Comparing with a bounded diagonal controls the range of each index.
The action of the normalizer of the cyclic group then determines which indices
can contribute. After reindexing, the normalization cancels the Koszul sign.

For the external formula, primitives vanish separately on the two subspaces.
We work on the quotient by the sum of their chains and use the open comparison
to recover equality for the union pair.
-/

noncomputable section
open CategoryTheory HomologicalComplex P202Specs.SingularChains
open P202Specs.RelativeSingularChains (Pair projection)
open P202Specs.RelativeCupProduct (TwoSubspaces sumToUnion sumQuotient sumProjection)
open Top03.Products.Expected (productSubspaces)
universe w
namespace IndexGeometry.TOP05.OddCartan
open ProductSpec OddPowerSpec OddEvaluationSpec OddDiagonalSpec OddEvaluation
open OrdinaryProducts OddDiagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {p n m : ℕ} {T : TwoSubspaces.{w}} {X : TopCat.{w}}

abbrev SZ (T : TwoSubspaces.{w}) (p n : ℕ) := (SC T (ZMod p)).cycles (n : ℤ)

def Vanishes (T : TwoSubspaces.{w}) (a : Co T.space n (ZMod p)) : Prop :=
  pull T.leftPair.inclusion a = 0 ∧ pull T.rightPair.inclusion a = 0

lemma descend {a : Co T.space n (ZMod p)} (ha : Vanishes T a) :
    ∃ c : SumCo T n (ZMod p), c.comp (sumCoord T n) = a := by
  obtain ⟨hs,hk,_⟩ := sumCoordinates T n
  have hc : (sumCoord T n).ker ≤ a.ker := by
    rw [hk]
    apply sup_le
    · rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun ha.1 x
    · rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun ha.2 x
  exact ⟨(sumCoord T n).liftOfSurjective hs ⟨a,hc⟩,
    LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hs hc⟩

lemma vanishes_sum (c : SumCo T n (ZMod p)) : Vanishes T (c.comp (sumCoord T n)) := by
  have h : (sumCoord T n).ker ≤ (c.comp (sumCoord T n)).ker :=
    fun x hx => (congrArg c (LinearMap.mem_ker.mp hx)).trans (map_zero c)
  rw [(sumCoordinates T n).2.1] at h
  exact ⟨LinearMap.ext fun x => h (le_sup_left (a := ((chainMap ℤ ℤ T.leftPair.inclusion).f n).hom.range) ⟨x,rfl⟩),
    LinearMap.ext fun x => h (le_sup_right (b := ((chainMap ℤ ℤ T.rightPair.inclusion).f n).hom.range) ⟨x,rfl⟩)⟩

lemma s_closed (a : SZ T p n) : d (sVal T _ n a) = 0 := by
  let c : SumCo T n (ZMod p) := (SC T (ZMod p)).iCycles _ a
  have h : sumD T n c = 0 := Bockstein.closed (K := sumQuotient ℤ T) a _
  change d (c.comp (sumCoord T n)) = 0
  rw [← sumD_coord,h]; rfl

lemma s_cycle {a : Co T.space n (ZMod p)} (ha : Vanishes T a) (hd : d a = 0) :
    ∃ b : SZ T p n, sVal T _ _ b = a := by
  obtain ⟨c,hc⟩ := descend ha
  have hz : sumD T n c = 0 := by
    apply sum_ext T (n+1) (C := ZMod p)
    rw [sumD_coord,hc,hd]; rfl
  refine ⟨P202.RelativeCupProduct.cycleOfElement ℤ (SC T (ZMod p)) n c hz, ?_⟩
  unfold sVal
  rw [LinearMap.comp_apply]
  change ((sumCoord T n).lcomp ℤ (ZMod p)) ((SC T _).iCycles _ _) = _
  rw [P202.RelativeCupProduct.iCycles_cycleOfElement]
  exact hc

lemma s_primitive (a : SZ T p (n+1)) (h : sClass T _ _ a = 0) :
    ∃ u : Co T.space n (ZMod p), Vanishes T u ∧ sVal T _ _ a = d u := by
  obtain ⟨u,hu,he⟩ := (RelativeLaws.sum_exact sumCoordinates T a h).2 n rfl
  exact ⟨u,⟨hu _ (by simp),hu _ (by simp)⟩,he.symm⟩

lemma union_rep (a : Z T.unionPair p n) :
    ∃ b : SZ T p n, sVal T _ n b = rVal T.unionPair _ n a ∧
      toSum T _ n (rClass T.unionPair _ n a) = sClass T _ n b := by
  refine ⟨Bockstein.pullZ (sumToUnion ℤ T) _ _ a,?_,Bockstein.pull_cl _ _⟩
  change (BocksteinSpec.valZ _ _ _ _).comp (sumCoord T n) = _
  rw [Bockstein.pull_val,LinearMap.comp_assoc]
  have e : sumProjection ℤ T ≫ sumToUnion ℤ T = projection OrdinarySpec.sing T.unionPair :=
    CategoryTheory.Limits.cokernel.π_desc _ _ _
  have h := congrArg (fun f => f.f (n : ℤ)) e
  rw [comp_f] at h
  have he : ((sumToUnion ℤ T).f (n : ℤ)).hom.comp (sumCoord T n) =
      relCoord T.unionPair n := by
    apply LinearMap.ext
    intro x
    change ((ordinaryNonnegativeIso ℤ ℤ T.space n).inv ≫ (sumProjection ℤ T).f (n : ℤ) ≫
      (sumToUnion ℤ T).f (n : ℤ)) x = _
    rw [h]; rfl
  rw [he]; rfl

lemma zero_sum (a : SZ T p 0) (h : sClass T _ 0 a = 0) : a = 0 := by
  apply sVal_inj T _ 0
  rw [map_zero]
  exact (RelativeLaws.sum_exact sumCoordinates T a h).1 rfl

abbrev IProd (X : TopCat.{w}) := TopCat.of (unitInterval × X)
def side (X : TopCat.{w}) (t : unitInterval) : X ⟶ IProd X :=
  TopCat.ofHom ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩
def stretch (T : TwoSubspaces.{w}) : TwoSubspaces.{w} :=
  ⟨IProd T.space,Prod.snd ⁻¹' T.left,Prod.snd ⁻¹' T.right⟩
def slide (X : TopCat.{w}) : TopCat.Homotopy (side X 0) (side X 1) :=
  ⟨⟨id,continuous_id⟩,fun _ => rfl,fun _ => rfl⟩

def prism (a : Co (IProd X) (n+1) (ZMod p)) : Co X n (ZMod p) :=
  a.comp ((P202.PrismHomotopy.chainPrism ℤ ℤ (slide X)).hom n (n+1)).hom

lemma prism_rel (Q : Pair.{w}) (a : Co (IProd Q.space) (n+1) (ZMod p))
    (ha : pull (cyl Q).inclusion a = 0) : pull Q.inclusion (prism a) = 0 := by
  let H : P202Specs.PrismHomotopy.PairHomotopy (edge Q 0) (edge Q 1) :=
    ⟨slide Q.space,fun _ x => x.property⟩
  apply LinearMap.ext
  intro x
  have h := P202.PrismHomotopy.chainPrism_subspace ℤ ℤ H n (n+1)
  exact (congrArg (fun k => a (k x)) h).trans (DFunLike.congr_fun ha _)

lemma prism_d (a : Co (IProd X) (n+1) (ZMod p)) (ha : d a = 0) :
    pull (side X 1) a - pull (side X 0) a = d (prism a) := by
  let H := P202.PrismHomotopy.chainPrism ℤ ℤ (slide X)
  have e := H.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n by simp),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) by simp)] at e
  apply LinearMap.ext
  intro x
  have he := congrArg (fun k => a (k x)) e
  change pull (side X 1) a x = a (_ + _ + _) at he
  rw [map_add,map_add] at he
  have hz : a (boundary ℤ ℤ _ (n+1) ((H.hom (n+1) (n+2)) x)) = 0 :=
    DFunLike.congr_fun ha _
  exact sub_eq_iff_eq_add.mpr (he.trans (congrArg (fun z =>
    d (prism a) x + z + pull (side X 0) a x) hz |>.trans (by rw [add_zero])))

lemma prism_equal (a b : SZ T p (n+1)) (u : Co (IProd T.space) (n+1) (ZMod p))
    (hu : Vanishes (stretch T) u) (hd : d u = 0)
    (ha : pull (side T.space 0) u = sVal T _ _ a)
    (hb : pull (side T.space 1) u = sVal T _ _ b) :
    sClass T _ _ a = sClass T _ _ b := by
  have hv : Vanishes T (prism u) :=
    ⟨prism_rel T.leftPair u hu.1,prism_rel T.rightPair u hu.2⟩
  obtain ⟨v,hv⟩ := descend hv
  apply Eq.symm
  rw [← sub_eq_zero,← map_sub]
  apply primitive_zero T rfl _ v
  change sVal T _ _ (b-a) = _
  rw [map_sub,hv,← prism_d u hd,ha,hb]

def proj (X : TopCat.{w}) : IProd X ⟶ X := TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

lemma cut (u : Co T.space n (ZMod p)) (hu : Vanishes T u) :
    ∃ v : Co (IProd T.space) n (ZMod p), Vanishes (stretch T) v ∧
      pull (side T.space 0) v = 0 ∧ pull (side T.space 1) v = u := by
  classical
  let _ : ContractibleSpace (Model.{w} n) := P202.CupProduct.DiagonalModels.model_contractible n
  let x : Model.{w} n := Classical.choice inferInstance
  let test (s : Simplex (IProd T.space) n) :=
    (show unitInterval × T.space from (show Model n ⟶ IProd T.space from s.down) x).1
  let v : Co (IProd T.space) n (ZMod p) :=
    extend fun s => if test s = 1 then pull (proj T.space) u (gen s) else 0
  have h {Y : TopCat.{w}} (f : Y ⟶ IProd T.space)
      (hf : pull f (pull (proj T.space) u) = 0) : pull f v = 0 := by
    apply on_basis
    intro s
    unfold v
    rw [RelativeLaws.pull_single,extend_single]
    split
    · exact (RelativeLaws.pull_single _ _ s).symm.trans (DFunLike.congr_fun hf _)
    · rfl
  refine ⟨v,⟨h _ (RelativeLaws.restrict_pull _ T.left _ hu.1),
    h _ (RelativeLaws.restrict_pull _ T.right _ hu.2)⟩,?_,?_⟩
  · apply on_basis
    intro s
    unfold v
    rw [RelativeLaws.pull_single,extend_single,ite_eq_right (by exact zero_ne_one)]
    rfl
  · apply on_basis
    intro s
    unfold v
    rw [RelativeLaws.pull_single,extend_single,ite_eq_left (by rfl)]
    unfold gen
    rw [RelativeLaws.pull_single]
    rfl

lemma interpolate (a b : SZ T p (n+1)) (h : sClass T _ _ a = sClass T _ _ b) :
    ∃ u : Co (IProd T.space) (n+1) (ZMod p), Vanishes (stretch T) u ∧ d u = 0 ∧
      pull (side T.space 0) u = sVal T _ _ a ∧ pull (side T.space 1) u = sVal T _ _ b := by
  obtain ⟨c,hc,he⟩ := s_primitive (b-a) (by rw [map_sub,h,sub_self])
  obtain ⟨v,hv,h₀,h₁⟩ := cut c hc
  let z := pull (proj T.space) (sVal T _ _ a)
  have ha : Vanishes T (sVal T _ _ a) := vanishes_sum (T := T) (n := n+1) _
  have hz : Vanishes (stretch T) z :=
    ⟨RelativeLaws.restrict_pull _ T.left _ ha.1, RelativeLaws.restrict_pull _ T.right _ ha.2⟩
  have aux {Y : TopCat.{w}} (f : Y ⟶ IProd T.space)
      (hf : pull f z = 0) (hg : pull f v = 0) : pull f (z + d v) = 0 := by
    change pull f z + pull f (d v) = 0
    rw [hf,← RelativeLaws.d_pull,hg,zero_add]; rfl
  have hs (t : unitInterval) : pull (side T.space t) (z + d v) =
      sVal T _ _ a + d (pull (side T.space t) v) := by
    rw [RelativeLaws.d_pull]
    change pull _ (pull (proj T.space) (sVal T _ _ a)) + pull _ (d v) = _
    rw [RelativeLaws.pull_comp]
    exact congrArg (fun q => q + pull (side T.space t) (d v)) (pull_id _)
  refine ⟨z + d v,⟨aux _ hz.1 hv.1,aux _ hz.2 hv.2⟩,?_,?_,?_⟩
  · have dv : d (d v) = 0 := LinearMap.ext fun x =>
      (congrArg v (RelativeLaws.der_der _ n x)).trans (map_zero v)
    change d z + d (d v) = 0
    rw [dv,add_zero]
    exact pull_closed _ _ (s_closed a)
  · rw [hs,h₀,show d (0 : Co T.space n (ZMod p)) = 0 from rfl,add_zero]
  · rw [hs,h₁,← he,map_sub,add_sub_cancel]

lemma formula_vanishes (hp : p.Prime) (D : Diagonal.{w} p) (i : ℕ)
    (a : Co T.space n (ZMod p)) (ha : Vanishes T a) : Vanishes T (formula D i a) := by
  have aux (Q : Pair.{w}) (z : Co Q.space n (ZMod p)) (hz : pull Q.inclusion z = 0) :
      pull Q.inclusion (formula D i z) = 0 := by
    unfold formula
    split
    · have h := pair_rel (Q := Q) (fun _ => z) (fun _ => hz) hp.pos
        (D.graded ((n-2*i)*(p-1))) (deg p i n)
      rw [pair_const] at h
      unfold pull at *
      rw [LinearMap.smul_comp,h,smul_zero]
    · rfl
  exact ⟨aux T.leftPair a ha.1,aux T.rightPair a ha.2⟩

lemma formula_closed (ho : Odd p) (D : Diagonal.{w} p) (i : ℕ)
    (a : Co X n (ZMod p)) (ha : d a = 0) : d (formula D i a) = 0 := by
  unfold formula
  split
  · have h := eval_closed ho D _ ha ((n-2*i)*(p-1)) (deg p i n)
    unfold ProductSpec.d at *
    rw [LinearMap.smul_comp,h,smul_zero]
  · rfl

lemma sum_independent (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p) (i : ℕ)
    (a b : SZ T p n) (h : sClass T _ _ a = sClass T _ _ b)
    (x y : SZ T p (deg p i n))
    (hx : sVal T _ _ x = formula D i (sVal T _ _ a))
    (hy : sVal T _ _ y = formula D i (sVal T _ _ b)) :
    sClass T _ _ x = sClass T _ _ y := by
  cases n with
  | zero =>
    have he := zero_sum (a-b) (by rw [map_sub,h,sub_self])
    rw [sub_eq_zero.mp he] at hx
    rw [sVal_inj T _ _ (hx.trans hy.symm)]
  | succ n =>
    obtain ⟨u,hu,hd,ha,hb⟩ := interpolate a b h
    have e : deg p i (n+1) = deg p i n + 1 := by unfold deg; omega
    have aux (l : ℕ) (v : Co (IProd T.space) l (ZMod p)) (hv : Vanishes (stretch T) v)
        (hc : d v = 0) (x y : SZ T p l)
        (ex : pull (side T.space 0) v = sVal T _ _ x)
        (ey : pull (side T.space 1) v = sVal T _ _ y) (el : l = deg p i n + 1) :
        sClass T _ _ x = sClass T _ _ y := by
      subst l
      exact prism_equal x y v hv hc ex ey
    refine aux (deg p i (n+1)) (formula D i u)
      (formula_vanishes (T := stretch T) hp D i u hu)
      (formula_closed (X := IProd T.space) ho D i u hd) x y ?_ ?_ e
    · rw [formula_pull,ha,hx]
    · rw [formula_pull,hb,hy]

/-- The sum comparison carries a realized operation to the same cochain formula
on any representative modulo the two subspaces. -/
theorem toSum_power (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p)
    (P : Powers.{w} p) (hP : Realizes D P) (i : ℕ) (x : Coh p T.unionPair n)
    (a : SZ T p n) (ha : toSum T _ n x = sClass T _ _ a) :
    ∃ b : SZ T p (deg p i n), sVal T _ _ b = formula D i (sVal T _ _ a) ∧
      toSum T _ _ (P T.unionPair i n x) = sClass T _ _ b := by
  obtain ⟨z,rfl⟩ := RelativeLaws.reps T.unionPair (ZMod p) n x
  obtain ⟨u,eu,hu⟩ := union_rep (T := T) z
  obtain ⟨w,ew,hw⟩ := hP T.unionPair i n z
  obtain ⟨v,ev,hv⟩ := union_rep (T := T) w
  have h : Vanishes T (sVal T _ _ a) := vanishes_sum (T := T) (n := n) _
  obtain ⟨b,hb⟩ := s_cycle (formula_vanishes hp D i _ h) (formula_closed ho D i _ (s_closed a))
  refine ⟨b,hb,?_⟩
  rw [← hw,hv]
  exact sum_independent hp ho D i u a (hu.symm.trans ha) v b (by rw [ev,ew,eu]) hb

open RelativeLaws (ExactOn move)
variable {Q R W : Pair.{w}}

def terms (D : Diagonal.{w} p) (i : ℕ) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) :
    Co X (deg p i (m+n)) (ZMod p) :=
  ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i, if h : j.1+j.2=i then
    move (by unfold deg; rw [← h]; ring)
      (cup (mult p) rfl (formula D j.1 a) (formula D j.2 b)) else 0

/-- The cochain formula suffices on absolute cochains,
provided the primitive restricts to zero on each of the two subspaces. -/
def CochainLaw (D : Diagonal.{w} p) : Prop :=
  ∀ (X : TopCat.{w}) (U V : Set X) (i m n : ℕ) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)),
    d a = 0 → d b = 0 → pull (Pair.mk X U).inclusion a = 0 →
    pull (Pair.mk X V).inclusion b = 0 →
    ExactOn {U,V} (formula D i (cup (mult p) rfl a b) - terms D i a b)

abbrev Relation (W : Pair.{w}) (p : ℕ) :=
  ∀ n, Coh p W n → Co W.space n (ZMod p) → Prop

def RelativeRep (W : Pair.{w}) (p : ℕ) : Relation W p := fun n x a =>
  ∃ z : Z W p n, rVal W _ _ z = a ∧ rClass W _ _ z = x

def SumRep (T : TwoSubspaces.{w}) (p : ℕ) : Relation T.unionPair p := fun n x a =>
  ∃ z : SZ T p n, sVal T _ _ z = a ∧ toSum T _ n x = sClass T _ _ z

structure Compatible (D : Diagonal.{w} p) (P : Powers.{w} p)
    (U V : Set W.space) (F : Relation W p) : Prop where
  zero : ∀ n, F n 0 0
  add : ∀ n x y a b, F n x a → F n y b → F n (x+y) (a+b)
  power : ∀ n x a, F n x a → ∀ i, F _ (P W i n x) (formula D i a)
  eq : ∀ n x y a b, F n x a → F n y b → ExactOn {U,V} (a-b) → x = y

lemma relative_compatible (D : Diagonal.{w} p) (P : Powers.{w} p) (hP : Realizes D P)
    (W : Pair.{w}) : Compatible D P W.subspace W.subspace (RelativeRep W p) := by
  constructor
  · intro n
    exact ⟨0,map_zero _,map_zero _⟩
  · rintro n x y a b ⟨u,rfl,rfl⟩ ⟨v,rfl,rfl⟩
    exact ⟨u+v,map_add _ _ _,map_add _ _ _⟩
  · rintro n x a ⟨u,rfl,rfl⟩ i
    exact hP W i n u
  · rintro n x y a b ⟨u,rfl,rfl⟩ ⟨v,rfl,rfl⟩ h
    rw [← map_sub] at h
    rw [← sub_eq_zero,← map_sub]
    cases n with
    | zero =>
      have e : u-v = 0 := val_inj ((h.1 rfl).trans (map_zero _).symm)
      rw [e,map_zero]
    | succ n =>
      obtain ⟨c,hc,he⟩ := h.2 n rfl
      exact RelativeLaws.relative_primitive W _ c (hc _ (by simp)) he

lemma sum_compatible (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p)
    (P : Powers.{w} p) (hP : Realizes D P) (T : TwoSubspaces.{w}) (ht : T.IsOpen) :
    Compatible D P T.left T.right (SumRep T p) := by
  constructor
  · intro n
    exact ⟨0,map_zero _,(map_zero _).trans (map_zero _).symm⟩
  · rintro n x y a b ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
    exact ⟨u+v,map_add _ _ _,by rw [map_add,hu,hv,map_add]⟩
  · rintro n x a ⟨u,rfl,hu⟩ i
    exact toSum_power hp ho D P hP i x u hu
  · rintro n x y a b ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩ h
    have := toSum_iso T (ZMod p) n (.inl ht)
    apply (ModuleCat.mono_iff_injective (toSum T (ZMod p) n)).mp inferInstance
    refine hu.trans (Eq.trans ?_ hv.symm)
    change sClass T (ZMod p) n u = sClass T (ZMod p) n v
    rw [← sub_eq_zero,← map_sub]
    rw [← map_sub] at h
    cases n with
    | zero =>
      have e : u-v = 0 := sVal_inj T _ 0 ((h.1 rfl).trans (map_zero _).symm)
      rw [e,map_zero]
    | succ n =>
      obtain ⟨c,hc,he⟩ := h.2 n rfl
      have hv : Vanishes T c := ⟨hc _ (by simp),hc _ (by simp)⟩
      obtain ⟨z,hz⟩ := descend hv
      apply primitive_zero T rfl _ z
      rw [hz]
      exact he.symm

lemma regrade_rep (F : Relation W p) {m n : ℕ} (h : m=n)
    {x : Coh p W m} {a : Co W.space m (ZMod p)} (hx : F _ x a) :
    F n (regrade h x) (move h a) := by subst n; exact hx

lemma sum_rep {D : Diagonal.{w} p} {P : Powers.{w} p} {U V : Set W.space} {F : Relation W p}
    (hf : Compatible D P U V F) (s : Finset (ℕ × ℕ)) (x : ℕ × ℕ → Coh p W n)
    (a : ℕ × ℕ → Co W.space n (ZMod p)) (h : ∀ j ∈ s, F n (x j) (a j)) :
    F n (∑ j ∈ s, x j) (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact hf.zero _
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact hf.add _ _ _ _ _ (h _ (by simp)) (ih fun k hk => h k (by simp [hk]))

lemma product_formula (D : Diagonal.{w} p) (P : Powers.{w} p) (hP : Realizes D P)
    (law : CochainLaw D) (U V : Set W.space) (F : Relation W p)
    (hf : Compatible D P U V F) (f : W.space ⟶ Q.space) (g : W.space ⟶ R.space)
    (lf : ∀ m (a : Z Q p m), pull (Pair.mk W.space U).inclusion (pull f (rVal Q _ m a)) = 0)
    (rg : ∀ n (b : Z R p n), pull (Pair.mk W.space V).inclusion (pull g (rVal R _ n b)) = 0)
    (c : ∀ m n, Coh p Q m → Coh p R n → Coh p W (m+n))
    (hc : ∀ m n (a : Z Q p m) (b : Z R p n),
      F _ (c m n (rClass Q _ m a) (rClass R _ n b))
        (cup (mult p) rfl (pull f (rVal Q _ m a)) (pull g (rVal R _ n b))))
    (i m n : ℕ) (x : Coh p Q m) (y : Coh p R n) :
    P W i (m+n) (c m n x y) =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i, (if h : j.1+j.2=i then
        regrade (by unfold deg; rw [← h]; ring) (c _ _ (P Q j.1 m x) (P R j.2 n y)) else 0) := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps Q (ZMod p) m x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps R (ZMod p) n y
  refine hf.eq _ _ _ _ _ (hf.power _ _ _ (hc m n a b) i) ?_
    (law _ U V i m n _ _ (pull_closed f _ (RelativeLaws.closed Q a))
      (pull_closed g _ (RelativeLaws.closed R b)) (lf m a) (rg n b))
  unfold terms
  apply sum_rep hf
  intro j hj
  have he : j.1+j.2=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [dite_eq_left he,dite_eq_left he]
  apply regrade_rep
  obtain ⟨u,hu,eu⟩ := hP Q j.1 m a
  obtain ⟨v,hv,ev⟩ := hP R j.2 n b
  rw [← eu,← ev,← formula_pull,← formula_pull,← hu,← hv]
  exact hc _ _ u v

open P202Specs.AlexanderWhitney (firstProjection secondProjection)
theorem of_cochain_law
    (law : ∀ p : ℕ, p.Prime → Odd p → ∀ D : Diagonal.{w} p, CochainLaw D) :
    OddCartanSpec.cartan.{w} := by
  intro p hp ho D P hP
  constructor
  · intro Q c hc
    refine product_formula (Q := Q) (R := Q) (W := Q) D P hP (law p hp ho D)
      _ _ _ (relative_compatible D P hP Q) (𝟙 _) (𝟙 _) ?_ ?_ (fun m n x y => c m n x y) ?_
    · intro m a
      rw [pull_id]; exact RelativeLaws.vanishing Q a
    · intro m a
      rw [pull_id]; exact RelativeLaws.vanishing Q a
    · intro m n a b
      rw [pull_id,pull_id]; exact hc m n a b
  · intro Q R hq hr c hc
    let T := productSubspaces Q R
    have ht : T.IsOpen := ⟨hq.preimage continuous_fst,hr.preimage continuous_snd⟩
    refine product_formula (Q := Q) (R := R) (W := T.unionPair) D P hP (law p hp ho D)
      _ _ _ (sum_compatible hp ho D P hP T ht) (firstProjection _ _) (secondProjection _ _)
      ?_ ?_ (fun m n x y => c m n x y) ?_
    · intro m a
      exact RelativeLaws.restrict_pull (firstProjection Q.space R.space) Q.subspace _
        (RelativeLaws.vanishing Q a)
    · intro n b
      exact RelativeLaws.restrict_pull (secondProjection Q.space R.space) R.subspace _
        (RelativeLaws.vanishing R b)
    · intro m n a b
      rw [← RelativeLaws.cross_cup]
      exact hc m n a b

lemma cup_zero_left (b : Co X n (ZMod p)) :
    cup (mult p) rfl (0 : Co X m (ZMod p)) b = 0 := by
  simpa only [sub_self] using RelativeLaws.cup_sub_left (mult p)
    (0 : Co X m (ZMod p)) 0 b

lemma cup_zero_right (a : Co X m (ZMod p)) :
    cup (mult p) rfl a (0 : Co X n (ZMod p)) = 0 := by
  simpa only [sub_self] using RelativeLaws.cup_sub_right (mult p)
    a (0 : Co X n (ZMod p)) 0

lemma terms_unstable (D : Diagonal.{w} p) (i : ℕ) (a : Co X m (ZMod p))
    (b : Co X n (ZMod p)) (h : m+n < 2*i) : terms D i a b = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  split
  next e =>
    have hz : m < 2*j.1 ∨ n < 2*j.2 := by omega
    rcases hz with hl|hr
    · rw [show formula D j.1 a = 0 by simp [formula, Nat.not_le.mpr hl],cup_zero_left]
      exact (show ∀ k l (e : k=l), move e (0 : Co X k (ZMod p)) = 0 by
        rintro _ _ rfl; rfl) _ _ _
    · rw [show formula D j.2 b = 0 by simp [formula, Nat.not_le.mpr hr],cup_zero_right]
      exact (show ∀ k l (e : k=l), move e (0 : Co X k (ZMod p)) = 0 by
        rintro _ _ rfl; rfl) _ _ _
  next => rfl

/-- A nonzero term with the normalizer character of a degree-m input
and resolution index 2r must be an ordinary power index, once bounded. -/
lemma allowed_index (hp : p.Prime) (ho : Odd p) (r m : ℕ)
    (hb : 2*r ≤ m*(p-1))
    (hc : ∀ u : (ZMod p)ˣ, u^r = u^(m*((p-1)/2))) :
    ∃ j, 2*j ≤ m ∧ 2*r = (m-2*j)*(p-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,(Nat.prime_iff_card_units p).mp hp] at hg
  have h := pow_eq_pow_iff_modEq.mp (hc g)
  rw [hg] at h
  have hh : m*(p-1) = 2*(m*((p-1)/2)) := by
    obtain ⟨k,rfl⟩ := ho
    rw [Nat.add_sub_cancel,show 2*k/2=k by omega]; ring
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : r ≤ m*((p-1)/2))).mp h
  rw [hj] at hh
  have eq : m*(p-1) = 2*r + 2*j*(p-1) := by rw [hh]; ring
  have le : 2*j ≤ m := Nat.le_of_mul_le_mul_right (by omega : 2*j*(p-1) ≤ m*(p-1))
    (Nat.sub_pos_of_lt hp.one_lt)
  exact ⟨j,le,by rw [Nat.sub_mul]; omega⟩

lemma indices_add (hp : p.Prime) {r s i j k : ℕ}
    (hi : 2*i ≤ m+n) (hj : 2*j ≤ m) (hk : 2*k ≤ n)
    (h : r+s = (m+n-2*i)*(p-1)) (hr : r = (m-2*j)*(p-1))
    (hs : s = (n-2*k)*(p-1)) : j+k = i := by
  rw [hr,hs,← Nat.add_mul] at h
  have := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) h
  omega

lemma formula_scale (D : Diagonal.{w} p) (i : ℕ) (a : Co X n (ZMod p)) :
    formula D i a = scalar p i n • unscaled D i a := by
  unfold formula unscaled
  split <;> simp

lemma scale_cup (u v : ZMod p) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) :
    cup (mult p) rfl (u • a) (v • b) = (u*v) • cup (mult p) rfl a b := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X (m+n))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne,LinearMap.smul_apply,RelativeLaws.cup_single,
    mult,LinearMap.mul_apply',smul_eq_mul]
  ring

lemma move_scale {k l : ℕ} (e : k=l) (u : ZMod p) (a : Co X k (ZMod p)) :
    move e (u • a) = u • move e a := by subst l; rfl

lemma scale_exact {S : Set (Set X)} {a : Co X n (ZMod p)} (u : ZMod p)
    (ha : ExactOn S a) : ExactOn S (u • a) := by
  refine ⟨fun h => by rw [ha.1 h,smul_zero],fun k e => ?_⟩
  obtain ⟨b,hb,he⟩ := ha.2 k e
  refine ⟨u • b,fun U hU => ?_,?_⟩
  · have h := hb U hU
    unfold pull at *
    rw [LinearMap.smul_comp,h,smul_zero]
  · rw [move_scale,← he]
    exact LinearMap.smul_comp _ _ _

def unscaledTerms (D : Diagonal.{w} p) (i : ℕ) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) :
    Co X (deg p i (m+n)) (ZMod p) :=
  ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i, if h : j.1+j.2=i then
    move (by unfold deg; rw [← h]; ring)
      (cup (mult p) rfl (unscaled D j.1 a) (unscaled D j.2 b)) else 0

lemma terms_scale (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p) (i : ℕ)
    (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) :
    terms D i a b = scalar p i (m+n) • ((-1 : ZMod p)^(p.choose 2*m*n) • unscaledTerms D i a b) := by
  unfold terms unscaledTerms
  rw [smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have e : j.1+j.2=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  subst i
  rw [dite_eq_left rfl,dite_eq_left rfl,formula_scale,formula_scale,scale_cup,move_scale,
    (OddEvaluation.scalars p hp ho).2]

def UnscaledLaw (D : Diagonal.{w} p) : Prop :=
  ∀ (X : TopCat.{w}) (U V : Set X) (i m n : ℕ) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)),
    2*i ≤ m+n → d a = 0 → d b = 0 → pull (Pair.mk X U).inclusion a = 0 →
    pull (Pair.mk X V).inclusion b = 0 →
    ExactOn {U,V} (unscaled D i (cup (mult p) rfl a b) -
      (-1 : ZMod p)^(p.choose 2*m*n) • unscaledTerms D i a b)

lemma normalize (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p)
    (law : UnscaledLaw D) : CochainLaw D := by
  intro X U V i m n a b ha hb ua vb
  by_cases h : 2*i ≤ m+n
  · rw [formula_scale,terms_scale hp ho,← smul_sub]
    exact scale_exact _ (law X U V i m n a b h ha hb ua vb)
  · rw [terms_unstable D i a b (Nat.lt_of_not_ge h),formula,ite_eq_right h,sub_zero]
    exact RelativeLaws.exact_zero

theorem of_unscaled
    (law : ∀ p : ℕ, p.Prime → Odd p → ∀ D : Diagonal.{w} p, UnscaledLaw D) :
    OddCartanSpec.cartan.{w} :=
  of_cochain_law fun p hp ho D => normalize hp ho D (law p hp ho D)

def admissible (p m r : ℕ) : Prop :=
  ∃ j, 2*j ≤ m ∧ r = (m-2*j)*(p-1)

open scoped Classical in
/-- Reindex the surviving full resolution indices, omitting exactly the
unstable powers on each input. -/
lemma reindex (hp : p.Prime) {i : ℕ} (hi : 2*i ≤ m+n)
    {A : Type*} [AddCommMonoid A] (F : ℕ × ℕ → A) :
    (∑ j ∈ (Finset.HasAntidiagonal.antidiagonal i).filter
        (fun j => 2*j.1 ≤ m ∧ 2*j.2 ≤ n),
      F ((m-2*j.1)*(p-1),(n-2*j.2)*(p-1))) =
    ∑ r ∈ (Finset.HasAntidiagonal.antidiagonal ((m+n-2*i)*(p-1))).filter
        (fun r => admissible p m r.1 ∧ admissible p n r.2), F r := by
  classical
  apply Finset.sum_bij (fun j _ => ((m-2*j.1)*(p-1),(n-2*j.2)*(p-1)))
  · rintro ⟨j,k⟩ hj
    obtain ⟨he,hj,hk⟩ := Finset.mem_filter.mp hj
    have eq : j+k=i := Finset.HasAntidiagonal.mem_antidiagonal.mp he
    refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,⟨j,hj,rfl⟩,k,hk,rfl⟩
    change (m-2*j)*(p-1)+(n-2*k)*(p-1) = _
    change 2*j ≤ m at hj
    change 2*k ≤ n at hk
    rw [← Nat.add_mul,show m-2*j+(n-2*k) = m+n-2*i by omega]
  · intro a ha b hb he
    obtain ⟨_,ha,hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,hb,hd⟩ := Finset.mem_filter.mp hb
    have h₁ : (m-2*a.1)*(p-1) = (m-2*b.1)*(p-1) := congrArg Prod.fst he
    have h₂ : (n-2*a.2)*(p-1) = (n-2*b.2)*(p-1) := congrArg Prod.snd he
    have := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) h₁
    have := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) h₂
    exact Prod.ext (by omega) (by omega)
  · intro r hr
    obtain ⟨he,⟨j,hj,ej⟩,⟨k,hk,ek⟩⟩ := Finset.mem_filter.mp hr
    have eq := indices_add hp hi hj hk (Finset.HasAntidiagonal.mem_antidiagonal.mp he) ej ek
    exact ⟨(j,k),Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr eq,hj,hk⟩,
      Prod.ext ej.symm ek.symm⟩
  · intros; rfl

lemma raw_rel (hp : p.Prime) (D : Diagonal.{w} p) (a : Co X m (ZMod p))
    (U : Set X) (ha : pull (Pair.mk X U).inclusion a = 0) (r : ℕ) :
    pull (Pair.mk X U).inclusion (raw D a r) = 0 := by
  have h := pair_rel (Q := Pair.mk X U) (fun _ => a) (fun _ => ha) hp.pos
    (D.graded r) (p*m-r)
  rw [pair_const] at h
  exact h

def Vanishing (D : Diagonal.{w} p) : Prop :=
  ∀ (X : TopCat.{w}) (U : Set X) (m r : ℕ) (a : Co X m (ZMod p)),
    d a = 0 → pull (Pair.mk X U).inclusion a = 0 →
    Even r → ¬ admissible p m r → ExactOn {U} (raw D a r)

lemma move_exact {S : Set (Set X)} {a : Co X m (ZMod p)} (e : m=n)
    (h : ExactOn S a) : ExactOn S (move e a) := by subst n; exact h

lemma discard (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p) (hv : Vanishing D)
    (U V : Set X) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    (ha : d a = 0) (hb : d b = 0) (ua : pull (Pair.mk X U).inclusion a = 0)
    (vb : pull (Pair.mk X V).inclusion b = 0) (l : ℕ) (r : ℕ × ℕ)
    (bad : ¬ (admissible p m r.1 ∧ admissible p n r.2)) :
    ExactOn {U,V} (evenTerm D a b l r) := by
  unfold evenTerm
  split
  next h =>
    apply move_exact
    by_cases e : admissible p m r.1
    · apply RelativeLaws.exact_right OrdinaryProducts.cupLeibniz _ _ _
        (eval_closed ho D a ha _ _) (hv X V n r.2 b hb vb h.2.1 (fun f => bad ⟨e,f⟩))
      intro W hw
      rcases Set.mem_insert_iff.mp hw with rfl|hW
      · exact Or.inl (raw_rel hp D _ _ ua _)
      · exact Or.inr hW
    · apply RelativeLaws.exact_left OrdinaryProducts.cupLeibniz _ _ _
        (hv X U m r.1 a ha ua h.1 e) (eval_closed ho D b hb _ _)
      intro W hw
      rcases Set.mem_insert_iff.mp hw with rfl|hW
      · exact Or.inl rfl
      · obtain rfl := Set.mem_singleton_iff.mp hW
        exact Or.inr (raw_rel hp D _ _ vb _)
  next => exact RelativeLaws.exact_zero

lemma exact_sum {ι : Type*} (s : Finset ι) (f : ι → Co X n (ZMod p)) {S : Set (Set X)}
    (h : ∀ i ∈ s, ExactOn S (f i)) : ExactOn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RelativeLaws.exact_zero (X := X) (n := n) (A := ZMod p) (S := S))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hs := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hn := RelativeLaws.ExactOn.sub RelativeLaws.exact_zero hs
    simpa using RelativeLaws.ExactOn.sub (h i (Finset.mem_insert_self i s)) hn

lemma raw_degree (hp : p.Prime) {j : ℕ} (hj : 2*j ≤ m) :
    p*m - (m-2*j)*(p-1) = deg p j m := by
  unfold deg
  rw [Nat.sub_mul,show p*m = m*(p-1)+m by
    rw [← Nat.mul_succ,show (p-1).succ = p by have := hp.pos; omega, Nat.mul_comm]]
  have := Nat.mul_le_mul_right (p-1) hj
  omega

lemma move_product {l u v : ℕ} (e : u=m) (f : v=n) (h : u+v=l) (g : m+n=l)
    (a : Co X u (ZMod p)) (b : Co X v (ZMod p)) :
    move h (cup (mult p) rfl a b) =
      move g (cup (mult p) rfl (move e a) (move f b)) := by subst m n; rfl

lemma raw_move (D : Diagonal.{w} p) (a : Co X m (ZMod p)) (j : ℕ)
    (hj : 2*j ≤ m) (e : p*m-(m-2*j)*(p-1) = deg p j m) :
    move e (raw D a ((m-2*j)*(p-1))) = unscaled D j a := by
  rw [unscaled,ite_eq_left hj]
  exact (show ∀ u v (h : u=v), move h ((evaluate a).comp
    (realize (D.D ((m-2*j)*(p-1))) X u)) =
      (evaluate a).comp (realize (D.D ((m-2*j)*(p-1))) X v) by
        rintro _ _ rfl; rfl) _ _ e

lemma move_zero {l : ℕ} (e : m=l) : move e (0 : Co X m (ZMod p)) = 0 := by
  subst l; rfl

open scoped Classical in
lemma surviving (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p)
    (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) (i : ℕ) (hi : 2*i ≤ m+n) :
    unscaledTerms D i a b =
      ∑ r ∈ (Finset.HasAntidiagonal.antidiagonal ((m+n-2*i)*(p-1))).filter
        (fun r => admissible p m r.1 ∧ admissible p n r.2),
        evenTerm D a b (deg p i (m+n)) r := by
  rw [← reindex hp hi, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have he : j.1+j.2=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [dite_eq_left he]
  by_cases h : 2*j.1 ≤ m ∧ 2*j.2 ≤ n
  · rw [ite_eq_left h]
    have h1 := raw_degree hp h.1
    have h2 := raw_degree hp h.2
    have h3 : deg p j.1 m + deg p j.2 n = deg p i (m+n) := by
      unfold deg; rw [← he]; ring
    have ev : Even (p-1) := by
      obtain ⟨k,hk⟩ := ho
      exact ⟨k,by omega⟩
    have h4 : p*m-(m-2*j.1)*(p-1) + (p*n-(n-2*j.2)*(p-1)) = deg p i (m+n) := by
      rw [h1,h2,h3]
    unfold evenTerm
    dsimp only
    rw [dite_eq_left ⟨ev.mul_left _, ev.mul_left _,h4⟩,move_product h1 h2 h4 h3,
      raw_move D a _ h.1,raw_move D b _ h.2]
  · rw [ite_eq_right h]
    by_cases e : 2*j.1 ≤ m
    · have f : ¬ 2*j.2 ≤ n := fun f => h ⟨e,f⟩
      rw [show unscaled D j.2 b = 0 by simp [unscaled,f],cup_zero_right,move_zero]
    · rw [show unscaled D j.1 a = 0 by simp [unscaled,e],cup_zero_left,move_zero]

lemma filter_exact (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p) (hv : Vanishing D)
    (U V : Set X) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    (ha : d a = 0) (hb : d b = 0) (ua : pull (Pair.mk X U).inclusion a = 0)
    (vb : pull (Pair.mk X V).inclusion b = 0) (i : ℕ) (hi : 2*i ≤ m+n) :
    ExactOn {U,V} (fullTerms D i a b - unscaledTerms D i a b) := by
  classical
  unfold fullTerms
  rw [surviving hp ho D a b i hi,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply exact_sum
  intro r _
  split
  · rw [sub_self]; exact RelativeLaws.exact_zero
  next h =>
    rw [sub_zero]
    exact discard hp ho D hv U V a b ha hb ua vb _ _ h

theorem of_full
    (law : ∀ p : ℕ, p.Prime → Odd p → ∀ D : Diagonal.{w} p, FullLaw D)
    (vanish : ∀ p : ℕ, p.Prime → Odd p → ∀ D : Diagonal.{w} p, Vanishing D) :
    OddCartanSpec.cartan.{w} := by
  apply of_unscaled
  intro p hp ho D X U V i m n a b hi ha hb ua vb
  apply RelativeLaws.ExactOn.trans (law p hp ho D X U V i m n a b hi ha hb ua vb)
  rw [← smul_sub]
  exact scale_exact _ (filter_exact hp ho D (vanish p hp ho D) U V a b ha hb ua vb i hi)

section Normalizer
variable [Fact p.Prime]

def dilation (u : (ZMod p)ˣ) : Equiv.Perm (Fin p) :=
  let e := (ZMod.finEquiv p).toEquiv
  (e.trans (Equiv.mulLeft₀ (u : ZMod p) u.ne_zero)).trans e.symm

lemma dilation_apply (u : (ZMod p)ˣ) (j : Fin p) :
    ZMod.finEquiv p (dilation u j) = (u : ZMod p) * ZMod.finEquiv p j := by
  simp [dilation]

/-- Vandermonde comparison for the sign of multiplication on residue slots. -/
lemma dilation_sign (ho : Odd p) (u : (ZMod p)ˣ) :
    (((dilation u).sign : ℤ) : ZMod p) = (u : ZMod p)^((p-1)/2) := by
  let e := ZMod.finEquiv p
  let f := fun i j : Fin p => e j - e i
  have hn : (∏ j : Fin p, ∏ i ∈ Finset.Iio j, f i j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (e.injective.ne (Finset.mem_Iio.mp hi).ne.symm)
  apply mul_right_cancel₀ hn
  rw [← (dilation u).prod_Iio_comp_eq_sign_mul_prod (f := f) (by
    intro i j; simp [f])]
  have hf (i j : Fin p) : f (dilation u i) (dilation u j) = (u : ZMod p) * f i j := by
    simp only [f,e,dilation_apply,mul_sub]
  simp_rw [hf,Finset.prod_mul_distrib,Finset.prod_const,Fin.card_Iio]
  rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => i),
    Finset.sum_range_id]
  have he : p*(p-1)/2 = p*((p-1)/2) := by
    obtain ⟨k,hk⟩ := ho
    rw [show p-1 = 2*k by omega,show p*(2*k)=p*k*2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2),show 2*k/2=k by omega]
  rw [he,pow_mul,ZMod.pow_card]

end Normalizer

lemma low_zero (hp : p.Prime) (B : Diagonal.{w} p) (hB : Bounded B)
    (a : Co X m (ZMod p)) (r k : ℕ) (hk : k < m) :
    (evaluate a).comp (realize (B.D r) X k) = 0 := by
  apply on_basis
  intro s
  simp only [LinearMap.comp_apply,realize,extend_single,value,LinearMap.zero_apply]
  rw [← pair_const a 0,pair_push]
  let f := pairing (fun _ => pull (show Model k ⟶ X from s.down) a) 0
  change f (B.D r k) = 0
  have hz : ∀ l ∈ (B.D r k).support, f (Finsupp.single l (B.D r k l)) = 0 := by
    intro l hl
    obtain ⟨hlen,hm⟩ := hB r k l hl
    have h : f (pureWord l) = 0 := by
      cases l with
      | nil => simp at hlen; have := hp.pos; omega
      | cons c l =>
        have hc : c.1 ≠ m := (lt_of_le_of_lt (hm c (by simp)) hk).ne
        simp [f,entry,evalCell,hc]
    rw [show Finsupp.single l (B.D r k l) = (B.D r k l) • pureWord l by
      simp [pureWord,Finsupp.smul_single],map_zsmul,h,smul_zero]
  have he := Finset.sum_eq_zero hz
  rw [← map_sum] at he
  change f ((B.D r k).sum Finsupp.single) = 0 at he
  rwa [Finsupp.sum_single] at he

lemma raw_comparison (hp : p.Prime) (ho : Odd p) (D B : Diagonal.{w} p)
    (U : Set X) (a : Co X m (ZMod p)) (ha : d a = 0)
    (ua : pull (Pair.mk X U).inclusion a = 0) (r k : ℕ) :
    ExactOn {U} ((evaluate a).comp (realize (D.D r) X k) -
      (evaluate a).comp (realize (B.D r) X k)) := by
  constructor
  · rintro rfl
    exact sub_eq_zero.mpr (comparison_zero hp ho D B a ha r)
  · rintro j rfl
    obtain ⟨b,he⟩ := make_cycle (Q := Pair.mk X U) a ua ha
    obtain ⟨c,hc,hd⟩ := OddEvaluation.comparison p hp ho D B (Pair.mk X U) m r j b
    rw [he] at hd
    refine ⟨c,?_,hd⟩
    intro W hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact hc

def Character [Fact p.Prime] (D : Diagonal.{w} p) : Prop :=
  ∀ (X : TopCat.{w}) (U : Set X) (m j : ℕ) (a : Co X m (ZMod p)),
    d a = 0 → pull (Pair.mk X U).inclusion a = 0 →
    2*j ≤ m*(p-1) → ∀ u : (ZMod p)ˣ,
    ExactOn {U} (((((dilation u).sign : ℤ) : ZMod p)^m - (u : ZMod p)^j) • raw D a (2*j))

lemma vanish_of_character [Fact p.Prime] (hp : p.Prime) (ho : Odd p) (D B : Diagonal.{w} p)
    (hB : Bounded B) (hc : Character D) : Vanishing D := by
  intro X U m r a ha ua hr bad
  by_cases h : r ≤ m*(p-1)
  · obtain ⟨j,hj⟩ := hr
    rw [← two_mul] at hj
    subst r
    by_contra hn
    apply bad
    apply allowed_index hp ho j m h
    intro u
    have he := hc X U m j a ha ua h u
    rw [dilation_sign ho,← pow_mul,Nat.mul_comm ((p-1)/2) m] at he
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    by_contra hne
    have nz := sub_ne_zero.mpr (Ne.symm hne)
    have ht := scale_exact ((u.val^(m*((p-1)/2)) - u.val^j)⁻¹) he
    rw [smul_smul,inv_mul_cancel₀ nz,one_smul] at ht
    exact hn ht
  · have e := raw_comparison hp ho D B U a ha ua r (p*m-r)
    have he : p*m = m*(p-1)+m := by
      rw [← Nat.mul_succ,show (p-1).succ = p by have := hp.pos; omega,Nat.mul_comm]
    by_cases hm : m = 0
    · subst m
      have hz : raw D a r = 0 := by
        apply on_basis
        intro s
        simp only [raw,LinearMap.comp_apply,realize,extend_single,LinearMap.zero_apply]
        have hg := value_grade (D.graded r) s
        rw [← pair_const a 0]
        refine piece_induction hg (P := fun z => pairing (fun _ => a) 0 z = 0)
          (by simp) ?_ (fun x y hx hy => by simp [hx,hy]) (fun i x hx => by simp [hx])
        intro l hl hd
        rw [pair_pure]
        by_contra hn
        have := entry_degree _ _ _ hn
        simp at this hd h
        omega
      rw [hz]; exact RelativeLaws.exact_zero
    rw [low_zero hp B hB a r _ (by omega),sub_zero] at e
    exact e

variable {k : ℕ}
variable {V : Type*} [AddCommGroup V]

def arc (T : Module.End ℤ V) (u : ℕ) : Module.End ℤ V :=
  ∑ k ∈ Finset.range u, T^k

lemma arc_left (T : Module.End ℤ V) (u : ℕ) : arc T u * (T-1) = T^u-1 := geom_sum_mul T u

lemma arc_fixed (T : Module.End ℤ V) (u : ℕ) (z : V) (hz : T z = z) :
    arc T u z = u • z := by
  have h (i : ℕ) : (T^i) z = z := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ,Module.End.mul_apply,hz,ih]
  unfold arc
  induction u with
  | zero => simp
  | succ u ih => rw [Finset.sum_range_succ,LinearMap.add_apply,ih,h,succ_nsmul]

lemma arc_period (T : Module.End ℤ V) (p : ℕ) (z : V) (hz : (T^p) z = z) :
    T (arc T p z) = arc T p z := by
  apply sub_eq_zero.mp
  change ((T-1)*arc T p) z = 0
  rw [arc,mul_geom_sum,LinearMap.sub_apply,hz]
  exact sub_self _

lemma arc_norm (T : Module.End ℤ V) (p u : ℕ) (z : V) (hz : (T^p) z = z) :
    arc T p (arc T u z) = u • arc T p z := by
  have he : Commute (arc T p) (arc T u) := by
    unfold arc
    apply Commute.sum_left
    intro i _
    apply Commute.sum_right
    intro j _
    exact (Commute.refl T).pow_pow i j
  rw [← Module.End.mul_apply,he.eq,Module.End.mul_apply,arc_fixed _ _ _ (arc_period T p z hz)]

def rot : Module.End ℤ Family.{w} where
  toFun x n := t _ (x n)
  map_add' x y := by funext n; simp
  map_smul' r x := by funext n; simp

lemma rot_pow (i : ℕ) (x : Family.{w}) (n : ℕ) :
    ((rot^i) x) n = (t _ ^ i) (x n) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih]; rfl

lemma arc_apply (u : ℕ) (x : Family.{w}) (n : ℕ) :
    arc rot u x n = arc (t _) u (x n) := by
  simp only [arc,LinearMap.sum_apply,Finset.sum_apply,rot_pow]

lemma arc_grade {x : Family.{w}} {r : ℕ} (u : ℕ) (h : homogeneous k r x) :
    homogeneous k r (arc rot u x) := by
  intro n
  rw [arc_apply,arc,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  clear hi
  induction i with
  | zero => exact h n
  | succ i ih => rw [pow_succ',Module.End.mul_apply]; exact rotate_piece ih

lemma arc_map {W : Type*} [AddCommGroup W] (T : Module.End ℤ V) (U : Module.End ℤ W)
    (f : V →ₗ[ℤ] W) (h : ∀ z, f (T z) = U (f z)) (u : ℕ) (x : V) :
    f (arc T u x) = arc U u (f x) := by
  exact Cyclic.step_map u 1 T U f h x

lemma arc_diff (r u : ℕ) (x : Family.{w}) :
    diff r (arc rot u x) = arc rot u (diff r x) := by
  funext n
  cases n with
  | zero =>
    simp only [diff,arc_apply]
    exact arc_map _ _ _ d_rotate _ _
  | succ n =>
    simp only [diff,arc_apply,map_sub,map_zsmul]
    rw [arc_map _ _ _ d_rotate,arc_map _ _ _ cofaces_t]

lemma arc_op (p j u : ℕ) (x : Family.{w}) :
    (cyclic p).op j (arc rot u x) = arc rot u ((cyclic p).op j x) := by
  apply arc_map
  intro z
  funext n
  exact (Cyclic.step_map p j (t _) (t _) (t _) (fun _ => rfl) (z n)).symm

def twisted (p u : ℕ) : Resolution.{w} p where
  op j := if j%2 = 0 then arc rot u * (cyclic p).op j else (cyclic p).op j
  grade j r x h := by
    split
    · exact arc_grade _ ((cyclic p).grade j h)
    · exact (cyclic p).grade j h
  commute j r x := by
    split
    · rw [Module.End.mul_apply,arc_diff,(cyclic p).commute,Module.End.mul_apply]
    · exact (cyclic p).commute j r x
  square j r x h := by
    split_ifs with hj hj' hj'
    · omega
    · rw [Module.End.mul_apply,(cyclic p).square j h,map_zero]
    · rw [Module.End.mul_apply,arc_op,(cyclic p).square j h,map_zero]
    · omega

lemma twisted_even (p u j : ℕ) (x : Family.{w}) :
    (twisted p u).op (2*j) x = (rot^u) x - x := by
  change (if (2*j)%2 = 0 then arc rot u * (cyclic p).op (2*j) else _) x = _
  rw [ite_eq_left (by omega)]
  have h : (cyclic p).op (2*j) = rot - 1 := by
    apply LinearMap.ext
    intro z
    funext n
    change step p (2*j) (t _) (z n) = _
    rw [step,ite_eq_left (by omega)]; rfl
  rw [h,arc_left,LinearMap.sub_apply]; rfl

lemma twisted_odd (p u j : ℕ) :
    (twisted.{w} p u).op (2*j+1) = (cyclic p).op (2*j+1) := by
  simp [twisted]

lemma odd_arc (u j : ℕ) {r : ℕ} {x : Family.{w}} (hx : homogeneous p r x) :
    (cyclic p).op (2*j+1) (arc rot u x) = u • (cyclic p).op (2*j+1) x := by
  funext n
  change step p (2*j+1) (t _) (arc rot u x n) = u • step p (2*j+1) (t _) (x n)
  rw [arc_apply,step,ite_eq_right (by omega)]
  exact arc_norm _ _ _ _ (period (hx n))

def rescale (D : Diagonal.{w} p) (u i : ℕ) : Family.{w} :=
  u^(i/2) • (if i%2 = 0 then D.D i else arc rot u (D.D i))

lemma rescale_even (D : Diagonal.{w} p) (u j : ℕ) :
    rescale D u (2*j) = u^j • D.D (2*j) := by
  simp [rescale,show 2*j/2=j by omega]

lemma rescale_odd (D : Diagonal.{w} p) (u j : ℕ) :
    rescale D u (2*j+1) = u^j • arc rot u (D.D (2*j+1)) := by
  simp [rescale,show (2*j+1)/2=j by omega]

lemma rescale_grade (D : Diagonal.{w} p) (u i : ℕ) : homogeneous p i (rescale D u i) := by
  intro n
  unfold rescale
  rw [Pi.smul_apply]
  apply nsmul_mem
  split
  · exact D.graded _ _
  · exact arc_grade _ (D.graded _) _

lemma diff_nsmul (i c : ℕ) (x : Family.{w}) :
    diff i (c • x) = c • diff i x := by
  funext n
  cases n with
  | zero => simp [diff]
  | succ n =>
    simp only [diff,Pi.smul_apply,map_nsmul,smul_sub]
    rw [smul_comm c]

lemma rescale_higher (D : Diagonal.{w} p) (u i : ℕ) :
    diff (i+1) (rescale D u (i+1)) = (twisted p u).op i (rescale D u i) := by
  rcases Nat.even_or_odd i with h|⟨j,rfl⟩
  · obtain ⟨j,e⟩ := h
    rw [← two_mul] at e
    subst i
    rw [rescale_odd,rescale_even,diff_nsmul,arc_diff,D.higher,map_nsmul]
    have eq : (twisted.{w} p u).op (2*j) = arc rot u * (cyclic p).op (2*j) := by
      simp [twisted]
    rw [eq]; rfl
  · rw [show 2*j+1+1 = 2*(j+1) by omega,rescale_even,rescale_odd,
      show 2*(j+1) = 2*j+1+1 by omega,diff_nsmul,D.higher,twisted_odd,map_nsmul,
      odd_arc _ _ (D.graded _),smul_smul,pow_succ]
    rfl

lemma twisted_eval (ho : Odd p) (a : Co X m (ZMod p)) (u j : ℕ)
    {r : ℕ} {x : Family.{w}} (hx : homogeneous p r x) (s : Simplex X n) :
    evaluate a (value ((twisted p u).op j x) s) = 0 := by
  rcases Nat.even_or_odd j with h|⟨i,rfl⟩
  · obtain ⟨i,e⟩ := h
    rw [← two_mul] at e
    subst j
    rw [twisted_even,value,Pi.sub_apply,rot_pow,map_sub,map_sub,sub_eq_zero,
      ← pair_const a 0,pair_push,pair_push,pair_const]
    exact rotate_eval ho _ _ (hx n)
  · rw [twisted_odd]
    exact eval_coeff ho a hx _ s

/-- Properties to check for the Koszul permutation moving slot i to u*i. -/
structure SlotMap [Fact p.Prime] (u : (ZMod p)ˣ) where
  F : Module.End ℤ Family.{w}
  grade : ∀ {i x}, homogeneous p i x → homogeneous p i (F x)
  chain : ∀ i x, diff i (F x) = F (diff i x)
  vertex : F (start p) 0 = start p 0
  shift : ∀ {i x}, homogeneous p i x → F (rot x) = (rot^(u.val.val)) (F x)
  sign : ∀ {i x}, homogeneous p i x → ∀ (X : TopCat.{w}) (m : ℕ)
    (a : Co X m (ZMod p)) (n : ℕ) (s : Simplex X n),
    evaluate a (value (F x) s) =
      (((dilation u).sign : ℤ) : ZMod p)^m * evaluate a (value x s)

lemma norm_units {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ)
    (T : Module.End ℤ V) (x : V) (h : (T^p) x = x) :
    arc (T^u.val.val) p x = arc T p x := by
  have hp (k : ℕ) : (T^(p*k)) x = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,pow_add,Module.End.mul_apply,h,ih]
  have he (k : ℕ) : (T^k) x = (T^((k : ZMod p).val)) x := by
    rw [ZMod.val_natCast]
    conv => lhs; arg 1; rw [← Nat.mod_add_div k p,pow_add]
    rw [Module.End.mul_apply,hp]
  let e := (ZMod.finEquiv p).toEquiv
  have hv (i : Fin p) : e i = (i.val : ZMod p) := by
    cases p with
    | zero => exact Fin.elim0 i
    | succ p => exact (ZMod.natCast_zmod_val (e i)).symm
  have hj (i : Fin p) : (e i).val = i.val := by
    rw [hv,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  let f := fun z : ZMod p => (T^z.val) x
  have eq : (∑ z : ZMod p, f (u.val*z)) = ∑ z : ZMod p, f z :=
    Equiv.sum_comp (Equiv.mulLeft₀ u.val u.ne_zero) f
  rw [← Equiv.sum_comp e (fun z => f (u.val*z)),← Equiv.sum_comp e f] at eq
  unfold arc
  rw [LinearMap.sum_apply,LinearMap.sum_apply,← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  refine Eq.trans (Finset.sum_congr rfl ?_) (eq.trans (Finset.sum_congr rfl ?_))
  · intro i _
    rw [← pow_mul,he]
    simp only [f,hv,Nat.cast_mul,ZMod.natCast_zmod_val]
  · intro i _
    simp only [f,hj]

lemma cyclic_odd (p j : ℕ) (x : Family.{w}) :
    (cyclic p).op (2*j+1) x = arc rot p x := by
  funext n
  rw [arc_apply]
  change step p (2*j+1) (t _) (x n) = _
  rw [step,ite_eq_right (by omega)]; rfl

lemma SlotMap.norm [Fact p.Prime] {u : (ZMod p)ˣ} (F : SlotMap.{w} u)
    (j : ℕ) {i : ℕ} {x : Family.{w}} (hx : homogeneous p i x) :
    F.F ((cyclic p).op (2*j+1) x) = (cyclic p).op (2*j+1) (F.F x) := by
  have h (k : ℕ) : F.F ((rot^k) x) = ((rot^u.val.val)^k) (F.F x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ' (rot^u.val.val),Module.End.mul_apply,Module.End.mul_apply,
        ← ih,F.shift (i := i)]
      intro n
      rw [rot_pow]
      clear ih
      induction k with
      | zero => exact hx n
      | succ k ih => rw [pow_succ',Module.End.mul_apply]; exact rotate_piece ih
  have he : (rot^p) (F.F x) = F.F x := by
    funext n
    rw [rot_pow]
    exact period (F.grade hx n)
  rw [cyclic_odd,cyclic_odd,← norm_units u _ _ he]
  simp only [arc,LinearMap.sum_apply,map_sum,h]

lemma character_of_slots [Fact p.Prime] (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p)
    (slots : ∀ u : (ZMod p)ˣ, Nonempty (SlotMap.{w} u)) : Character D := by
  intro X U m j a ha ua _ u
  obtain ⟨F⟩ := slots u
  let v : ℕ := u.val.val
  let x := fun i => F.F (D.D i) - rescale D v i
  have hg (i : ℕ) : homogeneous p i (x i) :=
    grade_sub (F.grade (D.graded _)) (rescale_grade _ _ _)
  have h0 : x 0 = F.F (D.D 0) - D.D 0 := by simp [x,rescale]
  have hz : x 0 0 = 0 := by rw [h0,D.initial,Pi.sub_apply,F.vertex,sub_self]
  have hc : diff 0 (x 0) = 0 := by rw [h0,diff_sub,F.chain,D.chain,map_zero,sub_zero]
  have hs (i : ℕ) : diff (i+1) (x (i+1)) = (twisted p v).op i (x i) := by
    unfold x
    rw [diff_sub,F.chain,D.higher,rescale_higher,map_sub]
    congr 1
    rcases Nat.even_or_odd i with h|⟨l,rfl⟩
    · obtain ⟨l,e⟩ := h
      rw [← two_mul] at e
      subst i
      have he : coeff p (2*l) (D.D (2*l)) = rot (D.D (2*l)) - D.D (2*l) := by
        funext n
        simp only [coeff,step,ite_eq_left (show 2*l%2 = 0 by omega)]
        rfl
      rw [he,map_sub,F.shift (D.graded _),twisted_even]
    · rw [twisted_odd]
      exact F.norm l (D.graded _)
  have hr {r : ℕ} {y : Family.{w}} (hy : homogeneous p r y) (l : ℕ) :
      ∀ W ∈ ({U} : Set (Set X)), pull (Pair.mk X W).inclusion
        ((evaluate a).comp (realize y X l)) = 0 := by
    intro W hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    have he := pair_rel (Q := Pair.mk X W) (fun _ => a) (fun _ => ua) hp.pos hy l
    rwa [pair_const] at he
  have he := (twisted p v).exact x hg hz hc hs {U} (evaluate a) (eval_d a ha) hr
    (fun i _ _ hy _ s => twisted_eval ho a v i hy s) (2*j) (p*m-2*j)
  convert he using 1
  apply on_basis
  intro s
  have hv : (v : ZMod p) = u.val := ZMod.natCast_zmod_val _
  simp only [LinearMap.smul_apply,LinearMap.comp_apply,raw,realize,extend_single,
    x,rescale_even,value,Pi.sub_apply,Pi.smul_apply,map_sub,map_nsmul,nsmul_eq_mul,
    Nat.cast_pow,hv,smul_eq_mul,sub_mul]
  rw [show evaluate a (push s.down (F.F (D.D (2*j)) _)) = _ from
    F.sign (D.graded (2*j)) X m a _ s]
  rfl

/-- Combine the product comparison, the degree bound and the normalizer action. -/
theorem of_comparisons
    (product : ∀ p : ℕ, p.Prime → Odd p → ∀ D : Diagonal.{w} p, FullLaw D)
    (bounded : ∀ p : ℕ, p.Prime → Odd p → ∃ B : Diagonal.{w} p, Bounded B)
    (permute : ∀ p : ℕ, ∀ [Fact p.Prime], Odd p → ∀ u : (ZMod p)ˣ,
      Nonempty (SlotMap.{w} u)) : OddCartanSpec.cartan.{w} := by
  apply of_full product
  intro p hp ho D
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨B,hB⟩ := bounded p hp ho
  exact vanish_of_character hp ho D B hB (character_of_slots hp ho D (permute p ho))

namespace Koszul
open Equiv

lemma left_pow [NeZero p] (r : ℕ) (i : Fin p) :
    ZMod.finEquiv p ((left p ^ r) i) = ZMod.finEquiv p i - r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Perm.mul_apply,left,finRotate_symm_apply,map_sub,map_one]
    change ZMod.finEquiv p ((left p^r) i) - 1 = _
    rw [ih,Nat.cast_succ,sub_sub]

lemma conjugate [Fact p.Prime] (u : (ZMod p)ˣ) :
    dilation u * left p = left p ^ u.val.val * dilation u := by
  apply Equiv.ext
  intro i
  apply (ZMod.finEquiv p).injective
  rw [Perm.mul_apply,Perm.mul_apply,left_pow,dilation_apply,dilation_apply,
    ZMod.natCast_zmod_val,left,finRotate_symm_apply,map_sub,map_one,mul_sub,mul_one]

lemma perm_shift [Fact p.Prime] (u : (ZMod p)ˣ) {z : Tensor X} (hz : z ∈ piece X p n) :
    permute X (dilation u) (t X z) =
      (t X ^ u.val.val) (permute X (dilation u) z) := by
  refine piece_induction hz (P := fun z => permute X (dilation u) (t X z) =
    (t X ^ u.val.val) (permute X (dilation u) z)) (by simp) ?_
    (fun a b ha hb => by simp [ha,hb]) (fun r a ha => by simp [ha])
  intro l hl _
  obtain ⟨x,rfl⟩ := tuple_of_length l hl
  change permute X (dilation u) (t X (basis x)) = _
  rw [← perm_left,perm_mul,conjugate,← perm_mul,perm_basis (dilation u),map_zsmul,perm_pow]
  change _ = (t X ^ u.val.val) (permute X (dilation u) (basis x))
  rw [perm_basis,map_zsmul]

theorem slotMap [Fact p.Prime] (u : (ZMod p)ˣ) : Nonempty (SlotMap.{w} u) := by
  refine ⟨⟨action (dilation u),fun {_ _} h n => perm_piece _ (h n),
    action_diff _,action_vertex (Fact.out : p.Prime).pos _,?_,?_⟩⟩
  · intro i x h
    funext n
    rw [rot_pow]
    exact perm_shift u (h n)
  · intro i x h X m a n s
    change evaluate a (push s.down (permute _ (dilation u) (x n))) = _
    rw [push_perm]
    exact perm_eval _ _ (value_grade h s)

end Koszul

theorem of_product_and_bound
    (product : ∀ p : ℕ, p.Prime → Odd p → ∀ D : Diagonal.{w} p, FullLaw D)
    (bounded : ∀ p : ℕ, p.Prime → Odd p → ∃ B : Diagonal.{w} p, Bounded B) :
    OddCartanSpec.cartan.{w} :=
  of_comparisons product bounded fun _ _ _ u => Koszul.slotMap u

/-- Internal and external Cartan formulas for every family realizing the given
diagonal. The bounded diagonal is used only to prove vanishing by comparison. -/
theorem cartan : OddCartanSpec.cartan.{w} :=
  of_product_and_bound fullProduct boundedDiagonal

end IndexGeometry.TOP05.OddCartan
