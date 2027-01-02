import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealGluingExact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingCore
import Mathlib.Order.Interval.Set.IsoIoo

noncomputable section
namespace IndexGeometry.TOP05.RealGluing.Sequence
open RealSpec RealGluingSpec Set JointGeometry.Spectra.Specs
open scoped unitInterval
universe u
variable {P Q R : Pointed.{u}}

def interiorIso : Ioo (0 : I) 1 ≃ₜ ℝ :=
  let e : Ioo (0 : I) 1 ≃ₜ Ioo (-1 : ℝ) 1 := {
    toFun := fun x => ⟨2 * x.val.val - 1, by
      have a : 0 < x.val.val := x.property.1
      have b : x.val.val < 1 := x.property.2
      constructor <;> linarith⟩
    invFun := fun y => ⟨⟨(y.val+1)/2,by constructor <;> linarith [y.property.1,y.property.2]⟩, by
      change 0 < (y.val+1)/2 ∧ (y.val+1)/2 < 1
      constructor <;> linarith [y.property.1,y.property.2]⟩
    left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; dsimp; ring
    right_inv := by intro x; apply Subtype.ext; dsimp; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  e.trans (orderIsoIooNegOneOne ℝ).toHomeomorph.symm

open Classical in
def loopFun (x : I) : OnePoint ℝ :=
  if h : x ∈ Ioo (0 : I) 1 then ↑(interiorIso ⟨x,h⟩) else OnePoint.infty

lemma loopInterior (x : Ioo (0 : I) 1) :
    loopFun x.val = ↑(interiorIso x) := dite_eq_left x.property

lemma loopContinuous : Continuous loopFun := by
  rw [continuous_def]
  intro s hs
  by_cases h : OnePoint.infty ∈ s
  · have he : (loopFun ⁻¹' s)ᶜ = Subtype.val '' (interiorIso ⁻¹'
        (((↑) : ℝ → OnePoint ℝ) ⁻¹' sᶜ)) := by
      ext x
      constructor
      · intro hx
        change loopFun x ∉ s at hx
        by_cases k : x ∈ Ioo (0 : I) 1
        · rw [loopInterior ⟨x,k⟩] at hx
          exact ⟨⟨x,k⟩,hx,rfl⟩
        · exact (hx (by rw [loopFun,dite_eq_right k]; exact h)).elim
      · rintro ⟨y,hy,rfl⟩
        change loopFun y.val ∉ s
        rw [loopInterior]
        exact hy
    rw [← isClosed_compl_iff,he]
    exact ((interiorIso.isCompact_preimage.mpr
      ((OnePoint.isOpen_iff_of_mem h).mp hs).2).image continuous_subtype_val).isClosed
  · have he : loopFun ⁻¹' s = Subtype.val '' (interiorIso ⁻¹'
        (((↑) : ℝ → OnePoint ℝ) ⁻¹' s)) := by
      ext x
      constructor
      · intro hx
        change loopFun x ∈ s at hx
        by_cases k : x ∈ Ioo (0 : I) 1
        · rw [loopInterior ⟨x,k⟩] at hx
          exact ⟨⟨x,k⟩,hx,rfl⟩
        · rw [loopFun,dite_eq_right k] at hx
          contradiction
      · rintro ⟨y,hy,rfl⟩
        change loopFun y.val ∈ s
        rw [loopInterior]
        exact hy
    rw [he]
    exact isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap _
      (((OnePoint.isOpen_iff_of_notMem h).mp hs).preimage interiorIso.continuous)

def loop : LoopParam where
  γ := ⟨loopFun,loopContinuous⟩
  start := dite_eq_right (fun h => lt_irrefl _ h.1)
  stop := dite_eq_right (fun h => lt_irrefl _ h.2)
  interior := by
    change BijOn loopFun _ _
    refine ⟨fun x hx => ?_,fun x hx y hy e => ?_,?_⟩
    · rw [loopInterior ⟨x,hx⟩]
      simp
    · rw [loopInterior ⟨x,hx⟩,loopInterior ⟨y,hy⟩] at e
      exact congrArg Subtype.val (interiorIso.injective (OnePoint.coe_injective e))
    · intro y hy
      induction y using OnePoint.rec with
      | infty => exact (hy rfl).elim
      | coe y =>
        refine ⟨_,(interiorIso.symm y).property,?_⟩
        rw [loopInterior,Homeomorph.apply_symm_apply]

abbrev wedge (P : Pointed.{u}) : Set (P.base × OnePoint ℝ) :=
  {x | x.1 = P.base.point ∨ x.2 = OnePoint.infty}

lemma smash_base {x : P.base} {z : OnePoint ℝ} (h : (x,z) ∈ wedge P) :
    smashPt P x z = (susp P).base.point :=
  Quot.sound (r := collapseRel (· ∈ wedge P)) (a := (x,z))
    (b := (P.base.point,OnePoint.infty)) ⟨h,Or.inl rfl⟩

lemma act_smash (x : P.base) (z : OnePoint ℝ) :
    (susp P).action.act (smashPt P x z) = smashPt P (P.action.act x) z := by
  induction z using OnePoint.rec <;> rfl

def cut (P : Pointed.{u}) (c : LoopParam) : Cut P c where
  f := ⟨fun p => smashPt P p.1 (c.γ p.2),
    continuous_quot_mk.comp (continuous_fst.prodMk (c.γ.continuous.comp continuous_snd))⟩
  eqv p := (act_smash p.1 _).symm
  formula _ _ := rfl

def lift (i : Arrow P Q) : Arrow (susp P) (susp Q) := by
  let f : P.base × OnePoint ℝ → Q.base × OnePoint ℝ := Prod.map i.f id
  have h : ∀ a b, collapseRel (· ∈ wedge P) a b → collapseRel (· ∈ wedge Q) (f a) (f b) := by
    have hm : MapsTo f (wedge P) (wedge Q) :=
      fun _ hx => Or.imp (fun e => (congrArg i.f e).trans i.pt) id hx
    exact fun _ _ e => ⟨hm e.1,hm e.2⟩
  refine ⟨⟨⟨Quot.map f h,continuous_quot_map h (i.f.continuous.prodMap continuous_id)⟩,?_⟩,?_⟩
  · rintro ⟨x,z⟩
    change Quot.map f h ((susp P).action.act (smashPt P x z)) =
      (susp Q).action.act (smashPt Q (i.f x) z)
    exact (congrArg (Quot.map f h) (act_smash (P := P) x z)).trans ((congrArg (fun y => smashPt Q y z) (i.eqv x)).trans (act_smash (P := Q) (i.f x) z).symm)
  · exact smash_base (P := Q) (x := i.f P.base.point) (Or.inl i.pt)

lemma lifted (i : Arrow P Q) : Lifted i (lift i) := fun _ _ => rfl

lemma induces (i : Arrow P Q) [CompactSpace Q.base] [T2Space Q.base] :
    ∃ r, Induces i r := by
  have hr (z : reduced Q) : pullKR i.toMap z.val ∈ (rankAt P.action P.base.point).ker := by
    have hz : rankAt Q.action Q.base.point z.val = 0 := z.property
    change rankAt _ _ _ = 0
    obtain ⟨E,n,he⟩ := normal z.val
    rw [he,map_sub,pulls,pulls,map_sub,rank_of,rank_of]
    rw [he,map_sub,rank_of,rank_of,← i.pt] at hz
    exact hz
  exact ⟨((pullKR i.toMap).comp (rankAt Q.action Q.base.point).ker.subtype).codRestrict
    _ hr,pullKR i.toMap,pulls _,fun _ => rfl⟩

lemma compactSusp (P : Pointed.{u}) [CompactSpace P.base] : CompactSpace (susp P).base :=
  inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ wedge P))))

lemma hausSusp (P : Pointed.{u}) [CompactSpace P.base] [T2Space P.base] :
    T2Space (susp P).base :=
  Gluing.hausdorffQuot (A := wedge P)
    ((isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd))

variable {X : Type u} [TopologicalSpace X] {t : Action X}

lemma extendAdded (f : Map t P.action) :
    ∃ i : Arrow (added t) P, ∀ x, i.f ((ins t).f x) = f.f x := by
  let A : Locus t := ⟨∅,isClosed_empty,fun _ h => h.elim⟩
  obtain ⟨l,h,hp⟩ := quotient_lift A f.f P.base.point (fun x => x.property.elim)
  refine ⟨⟨⟨l,?_⟩,hp⟩,h⟩
  intro x
  change l ((quotient A).action.act x) = P.action.act (l x)
  rcases quotient_cover A x with rfl | ⟨y,rfl⟩
  · rw [(quotient A).fixed,hp,P.fixed]
  · rw [← (collapseMap A).eqv,h,h,f.eqv]

lemma baseArrows (A : Locus t) :
    ∃ (i : Arrow (added (subAction A)) (added t)) (q : Arrow (added t) (quotient A)),
    (∀ x : A.set, i.f ((ins _).f x) = (ins t).f x.val) ∧
    (∀ x, q.f ((ins t).f x) = (collapseMap A).f x) := by
  obtain ⟨i,hi⟩ := extendAdded (P := added t) (Descent.compose (ins t) (inclusion A))
  obtain ⟨q,hq⟩ := extendAdded (P := quotient A) (collapseMap A)
  exact ⟨i,q,hi,hq⟩

lemma quot_sep {Y : Type*} {A : Set Y} {x y : Y}
    (e : Quot.mk (collapseRel (· ∈ A)) x = Quot.mk _ y) :
    x = y ∨ x ∈ A ∧ y ∈ A := by
  let f := fun z => x = z ∨ x ∈ A ∧ z ∈ A
  have aux (a b : Y) (ha : a ∈ A) (hb : b ∈ A) : f a → f b := by
    rintro (rfl|h)
    · exact Or.inr ⟨ha,hb⟩
    · exact Or.inr ⟨h.1,hb⟩
  let g := Quot.lift f (r := collapseRel (· ∈ A))
    (fun a b h => propext ⟨aux a b h.1 h.2,aux b a h.2 h.1⟩)
  exact Eq.mp (congrArg g e) (show f x from Or.inl rfl)

structure Cofiber (i : Arrow P Q) (q : Arrow Q R) : Prop where
  inj : Function.Injective i.f
  onto : Function.Surjective q.f
  fiber : ∀ y, q.f y = R.base.point ↔ y ∈ range i.f
  sep : ∀ y z, q.f y = q.f z → y = z ∨ q.f y = R.base.point

section Base
variable [CompactSpace X] [T2Space X]
lemma collapse_fiber (A : Locus t) (x : X) :
    (collapseMap A).f x = (quotient A).base.point ↔ x ∈ A.set := by
  refine ⟨fun e => ?_,fun h => collapse_eq A ⟨x,h⟩⟩
  by_contra hx
  obtain ⟨g,hg,hxg,_⟩ := exists_continuous_zero_one_of_isClosed
    A.closed (isClosed_singleton (x := x)) (by simp [hx])
  obtain ⟨l,h,hp⟩ := quotient_lift A g 0 (fun y => hg y.property)
  exact one_ne_zero ((hxg rfl).symm.trans ((h x).symm.trans ((congrArg l e).trans hp)))

lemma collapse_sep (A : Locus t) (x y : X)
    (e : (collapseMap A).f x = (collapseMap A).f y) : x = y ∨ x ∈ A.set := by
  by_cases hx : x ∈ A.set
  · exact Or.inr hx
  left
  by_contra hxy
  obtain ⟨g,hg,hxg,_⟩ := exists_continuous_zero_one_of_isClosed
    (A.closed.union (isClosed_singleton (x := y))) (isClosed_singleton (x := x))
    (by simp [hx,hxy])
  obtain ⟨l,h,_⟩ := quotient_lift A g 0 (fun z => hg (Or.inl z.property))
  have he := congrArg l e
  rw [h,h,hxg rfl,hg (Or.inr rfl)] at he
  exact one_ne_zero he

lemma ins_inj (t : Action X) : Function.Injective (ins t).f :=
  fun x y e => (collapse_sep (t := t) ⟨∅,isClosed_empty,fun _ h => h.elim⟩ x y e).resolve_right
    (fun h => h.elim)

lemma ins_ne (t : Action X) (x : X) : (ins t).f x ≠ (added t).base.point :=
  fun h => ((collapse_fiber (t := t) ⟨∅,isClosed_empty,fun _ h => h.elim⟩ x).mp h).elim

lemma baseCofiber (A : Locus t)
    (i : Arrow (added (subAction A)) (added t)) (q : Arrow (added t) (quotient A))
    (hi : ∀ x : A.set, i.f ((ins _).f x) = (ins t).f x.val)
    (hq : ∀ x, q.f ((ins t).f x) = (collapseMap A).f x) : Cofiber i q := by
  let : CompactSpace A.set := isCompact_iff_compactSpace.mp A.closed.isCompact
  have cov {Y : Type u} [TopologicalSpace Y] (s : Action Y) (x : (added s).base) :
      x = (added s).base.point ∨ ∃ y, (ins s).f y = x :=
    quotient_cover (t := s) ⟨∅,isClosed_empty,fun _ h => h.elim⟩ x
  have zero (x : (added (subAction A)).base) : q.f (i.f x) = (quotient A).base.point := by
    rcases cov _ x with rfl | ⟨y,rfl⟩
    · rw [i.pt,q.pt]
    · rw [hi,hq,collapse_eq A y]
  constructor
  · intro x y e
    rcases cov _ x with rfl | ⟨a,rfl⟩ <;> rcases cov _ y with rfl | ⟨b,rfl⟩
    · rfl
    · rw [i.pt,hi] at e
      exact (ins_ne t _ e.symm).elim
    · rw [hi,i.pt] at e
      exact (ins_ne t _ e).elim
    · rw [hi,hi] at e
      exact congrArg (ins _).f (Subtype.ext (ins_inj t e))
  · intro y
    rcases quotient_cover A y with rfl | ⟨x,rfl⟩
    · exact ⟨_,q.pt⟩
    · exact ⟨_,hq x⟩
  · intro y
    constructor
    · intro e
      rcases cov _ y with rfl | ⟨x,rfl⟩
      · exact ⟨_,i.pt⟩
      · rw [hq] at e
        exact ⟨_,hi ⟨x,(collapse_fiber A x).mp e⟩⟩
    · rintro ⟨x,rfl⟩
      exact zero x
  · intro y z e
    rcases cov _ y with rfl | ⟨a,rfl⟩
    · exact Or.inr q.pt
    rcases cov _ z with rfl | ⟨b,rfl⟩
    · exact Or.inr (e.trans q.pt)
    rw [hq,hq] at e
    exact (collapse_sep A a b e).imp (congrArg (ins t).f)
      (fun h => (hq a).trans (collapse_eq A ⟨a,h⟩))
end Base

lemma smash_cases (x : (susp P).base) :
    ∃ (y : P.base) (z : OnePoint ℝ), smashPt P y z = x := by
  obtain ⟨y,z⟩ := x
  exact ⟨y,z,rfl⟩

lemma smash_sep {x y : P.base} {z w : OnePoint ℝ}
    (e : smashPt P x z = smashPt P y w) :
    (x = y ∧ z = w) ∨ (x,z) ∈ wedge P ∧ (y,w) ∈ wedge P :=
  (quot_sep (A := wedge P) (x := (x,z)) (y := (y,w)) e).imp_left Prod.mk.inj

lemma smash_zero (x : P.base) (z : OnePoint ℝ) :
    smashPt P x z = (susp P).base.point ↔ x = P.base.point ∨ z = OnePoint.infty := by
  refine ⟨fun e => ?_,smash_base⟩
  rcases smash_sep (P := P) (y := P.base.point) (w := OnePoint.infty) e with h | h
  · exact Or.inl h.1
  · exact h.1

variable {i : Arrow P Q} {q : Arrow Q R}

lemma Cofiber.suspend (h : Cofiber i q) : Cofiber (lift i) (lift q) := by
  have hi (x : P.base) (z : OnePoint ℝ) (e : (i.f x,z) ∈ wedge Q) :
      smashPt P x z = (susp P).base.point :=
    smash_base (Or.imp (fun a => h.inj (a.trans i.pt.symm)) id e)
  have zero (x : (susp P).base) :
      (lift q).f ((lift i).f x) = (susp R).base.point := by
    obtain ⟨a,b,rfl⟩ := smash_cases x
    rw [lifted i,lifted q]
    exact smash_base (Or.inl ((h.fiber _).mpr ⟨a,rfl⟩))
  constructor
  · intro x y e
    obtain ⟨a,b,rfl⟩ := smash_cases x
    obtain ⟨c,d,rfl⟩ := smash_cases y
    rw [lifted i,lifted i] at e
    rcases smash_sep e with ⟨ha,rfl⟩|⟨ha,hc⟩
    · rw [h.inj ha]
    · exact (hi a b ha).trans (hi c d hc).symm
  · intro x
    obtain ⟨a,b,rfl⟩ := smash_cases x
    obtain ⟨y,rfl⟩ := h.onto a
    exact ⟨smashPt Q y b,rfl⟩
  · intro y
    constructor
    · intro e
      obtain ⟨a,b,rfl⟩ := smash_cases y
      rw [lifted q,smash_zero,h.fiber] at e
      rcases e with ⟨x,rfl⟩|rfl
      · exact ⟨smashPt P x b,rfl⟩
      · rw [smash_base (P := Q) (x := a) (z := OnePoint.infty) (Or.inr rfl)]
        exact ⟨_,(lift i).pt⟩
    · rintro ⟨x,rfl⟩
      exact zero x
  · intro x y e
    obtain ⟨a,b,rfl⟩ := smash_cases x
    obtain ⟨c,d,rfl⟩ := smash_cases y
    rw [lifted q,lifted q] at e
    rw [lifted q]
    rcases smash_sep e with ⟨ha,rfl⟩|⟨ha,_⟩
    · exact (h.sep a c ha).imp (fun e => by rw [e]) (fun e => smash_base (Or.inl e))
    · exact Or.inr (smash_base ha)

lemma transportCofiber {P' Q' R' : Pointed.{u}} (e : P' = P) (f : Q' = Q) (g : R' = R)
    (h : Cofiber i q) :
    Cofiber (P := P') (Q := Q') (R := R')
      (cast (congrArg₂ Arrow e.symm f.symm) i) (cast (congrArg₂ Arrow f.symm g.symm) q) := by
  subst P' Q' R'
  exact h

lemma Cofiber.iterate (h : Cofiber i q) (n : ℕ) :
    ∃ (j : Arrow (neg n P) (neg n Q)) (p : Arrow (neg n Q) (neg n R)),
      Iterated i n j ∧ Iterated q n p ∧ Cofiber j p := by
  induction n with
  | zero => exact ⟨i,q,rfl,rfl,h⟩
  | succ n ih =>
    obtain ⟨j,p,hj,hp,hc⟩ := ih
    have e (Y : Pointed.{u}) : neg (n+1) Y = susp (neg n Y) :=
      Function.iterate_succ_apply' _ _ _
    unfold Iterated
    refine ⟨_,_,⟨j,hj,?_⟩,⟨p,hp,?_⟩,transportCofiber (e P) (e Q) (e R) hc.suspend⟩
    · simp only [eq_mp_eq_cast,cast_cast,cast_eq]
      exact lifted j
    · simp only [eq_mp_eq_cast,cast_cast,cast_eq]
      exact lifted p

open Descent Topology
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {s : Action Y} {r : Action Z}

lemma map_eq {f g : Map t s} (e : ∀ x, f.f x = g.f x) : f = g := by
  have he := ContinuousMap.ext e
  cases f
  cases g
  congr

lemma pull_comp [CompactSpace Z] [T2Space Z] (f : Map t s) (g : Map s r) (k : Map t r)
    (e : ∀ x, g.f (f.f x) = k.f x) (z : KR0 r) :
    pullKR f (pullKR g z) = pullKR k z := by
  have he : compose g f = k := map_eq e
  subst k
  obtain ⟨E,n,rfl⟩ := normal z
  rw [map_sub,map_sub,map_sub,pulls,pulls,pulls,pulls,pulls,pulls,
    of_iso (pullComp E g f),of_iso (pullComp (trivial r n) g f)]

lemma pull_const [CompactSpace R.base] [T2Space R.base] (f : Map t R.action)
    (hf : ∀ x, f.f x = R.base.point) (z : reduced R) : pullKR f z.val = 0 := by
  let k : Map t R.action := ⟨ContinuousMap.const X R.base.point,fun _ => R.fixed.symm⟩
  have ek : f = k := map_eq hf
  rw [ek]
  obtain ⟨G,n,h⟩ := normal z.val
  have hz : rankAt R.action R.base.point z.val = 0 := z.property
  rw [h,map_sub,rank_of,rank_of,sub_eq_zero] at hz
  change (_ : ℤ) = (Module.finrank ℂ (Fin n → ℂ) : ℤ) at hz
  obtain ⟨e,he⟩ := pointFrame G R.base.point R.fixed n (by simpa using hz)
  have l : Iso (trivial t n) (pull G k) := {
    e := fun _ => e
    intertwine := fun x v => eq_of_heq ((he v).symm.trans (liftPull_heq G k x (e v)).symm)
    continuous := fun i j v => continuousOn_const (c := (pull G k).get j i (e v))
    inverse := fun i j v => continuousOn_const (c := (trivial t n).get j i (e.symm ((pull G k).put i i v))) }
  rw [h,map_sub,pulls,pulls,of_iso (pullTriv k n),of_iso l,sub_self]

variable [CompactSpace P.base] [T2Space P.base] [CompactSpace Q.base] [T2Space Q.base]
  [CompactSpace R.base] [T2Space R.base]

def imageLocus (i : Arrow P Q) : Locus Q.action where
  set := range i.f
  closed := (isCompact_range i.f.continuous).isClosed
  inv := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,i.eqv x⟩

lemma Cofiber.inverse (h : Cofiber i q) :
    ∃ v : Map (subAction (imageLocus i)) P.action,
      ∀ x, i.f (v.f x) = x.val := by
  let f : C(P.base,(imageLocus i).set) :=
    ⟨fun x => ⟨i.f x,⟨x,rfl⟩⟩,i.f.continuous.subtype_mk _⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => h.inj (congrArg Subtype.val e),?_⟩
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) f.continuous
  have hv (x : (imageLocus i).set) : i.f (e.symm x) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨⟨⟨e.symm,e.symm.continuous⟩,?_⟩,hv⟩
  intro x
  apply h.inj
  exact (hv _).trans ((congrArg Q.action.act (hv x).symm).trans (i.eqv _).symm)

lemma Cofiber.compare (h : Cofiber i q) :
    ∃ b : Arrow R (quotient (imageLocus i)), ∀ y, b.f (q.f y) = (collapseMap (imageLocus i)).f y := by
  let A := imageLocus i
  let m := collapseMap A
  have hq := IsQuotientMap.of_surjective_continuous h.onto q.f.continuous
  have fac : Function.FactorsThrough m.f q.f := by
    intro x y e
    rcases h.sep x y e with rfl|hx
    · rfl
    exact (collapse_eq A ⟨x,(h.fiber x).mp hx⟩).trans
      (collapse_eq A ⟨y,(h.fiber y).mp (e.symm.trans hx)⟩).symm
  let b := hq.lift m.f fac
  have hb (y) : b (q.f y) = m.f y := DFunLike.congr_fun (hq.lift_comp m.f fac) y
  refine ⟨⟨⟨b,?_⟩,?_⟩,hb⟩
  · intro z
    obtain ⟨y,rfl⟩ := h.onto z
    rw [← q.eqv,hb,hb]
    exact m.eqv y
  · rw [← q.pt,hb]
    exact collapse_eq A ⟨_,⟨_,i.pt⟩⟩

lemma induced_val {j : Arrow P Q} {a : reduced Q →+ reduced P} (ha : Induces j a)
    (z : reduced Q) : (a z).val = pullKR j.toMap z.val := by
  obtain ⟨p,hp,hz⟩ := ha
  obtain ⟨E,n,he⟩ := normal z.val
  rw [hz,he,map_sub,map_sub,hp,hp,pulls,pulls]

theorem Cofiber.absolute (h : Cofiber i q) {a : reduced Q →+ reduced P}
    {b : reduced R →+ reduced Q} (ha : Induces i a) (hb : Induces q b) :
    Function.Exact b a := by
  intro z
  constructor
  · intro hz
    let A := imageLocus i
    obtain ⟨v,hv⟩ := h.inverse
    have he : pullKR i.toMap z.val = 0 := by
      rw [← induced_val ha,hz]
      rfl
    have hm : z.val ∈ range (@forget _ _ _ A) := by
      rw [forget_range]
      change pullKR (inclusion A) z.val = 0
      rw [← pull_comp v i.toMap (inclusion A) hv,he,map_zero]
    obtain ⟨c,hc⟩ := hm
    obtain ⟨cl⟩ := gluingCore A
    obtain ⟨G,n,hd,heq⟩ := (cl.descent c (cl.cl c)).mp rfl
    obtain ⟨l,hl⟩ := h.compare
    let : CompactSpace (quotient A).base := quotient_compact A
    let : T2Space (quotient A).base := quotient_haus A
    obtain ⟨k,hk⟩ := induces l
    refine ⟨k (cl.cl c),Subtype.ext ?_⟩
    rw [induced_val hb,induced_val hk,pull_comp q.toMap l.toMap (collapseMap A) hl,
      heq,descent_forget c hd,hc]
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    rw [induced_val ha,induced_val hb,
      pull_comp i.toMap q.toMap (compose q.toMap i.toMap) (fun _ => rfl)]
    exact pull_const (compose q.toMap i.toMap) (fun x => (h.fiber _).mpr ⟨x,rfl⟩) y

lemma loop_zero (c : LoopParam) (x : I) :
    c.γ x = OnePoint.infty ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro e
    by_contra! h
    have hx : x ∈ Ioo (0 : I) 1 :=
      ⟨lt_of_le_of_ne (show (0 : I) ≤ x from x.property.1) (Ne.symm h.1),
        lt_of_le_of_ne (show x ≤ (1 : I) from x.property.2) h.2⟩
    exact c.interior.mapsTo hx e
  · rintro (rfl|rfl)
    · exact c.start
    · exact c.stop

lemma cut_onto (P : Pointed.{u}) (c : LoopParam) : Function.Surjective (cut P c).f := by
  intro x
  obtain ⟨y,z,rfl⟩ := smash_cases x
  by_cases h : z = OnePoint.infty
  · exact ⟨(y,0),congrArg (smashPt P y) (c.start.trans h.symm)⟩
  obtain ⟨a,_,ha⟩ := c.interior.surjOn (show z ∈ {OnePoint.infty}ᶜ from h)
  exact ⟨(y,a),congrArg (smashPt P y) ha⟩

lemma cut_fiber (P : Pointed.{u}) (c : LoopParam) (x : P.base) (u : I) :
    (cut P c).f (x,u) = (susp P).base.point ↔ x = P.base.point ∨ u = 0 ∨ u = 1 := by
  rw [(cut P c).formula,smash_zero,loop_zero]

lemma cut_sep (P : Pointed.{u}) (c : LoopParam) (x y : P.base × I)
    (e : (cut P c).f x = (cut P c).f y) : x = y ∨ (cut P c).f x = (susp P).base.point := by
  obtain ⟨a,b⟩ := x
  obtain ⟨d,f⟩ := y
  by_cases h : c.γ b = OnePoint.infty
  · exact Or.inr (smash_base (P := P) (x := a) (z := c.γ b) (Or.inr h))
  rw [(cut P c).formula,(cut P c).formula] at e
  rcases smash_sep e with ⟨ha,hb⟩|⟨ha,_⟩
  · have aux (t : I) (ht : c.γ t ≠ OnePoint.infty) : t ∈ Ioo (0 : I) 1 := by
      rw [Ne,loop_zero,not_or] at ht
      exact ⟨lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) (Ne.symm ht.1),
        lt_of_le_of_ne (show t ≤ (1 : I) from t.property.2) ht.2⟩
    exact Or.inl (Prod.ext ha (c.interior.injOn (aux b h) (aux f (hb ▸ h)) hb))
  · exact Or.inr (smash_base ha)

/-- Descent without adding a summand when the target of the seam is already trivial. -/
lemma descendFrame [CompactSpace X] [T2Space X] (f : Map t R.action)
    (A : Locus t) (onto : Function.Surjective f.f)
    (fiber : ∀ x, f.f x = R.base.point ↔ x ∈ A.set)
    (sep : ∀ x y, f.f x = f.f y → x = y ∨ f.f x = R.base.point)
    {n : ℕ} (g : Seam (trivial t n) (trivial t n) A) :
    ∃ (G : RealBundle R.action) (l : Iso (trivial t n) (pull G f))
      (e : Vec n ≃ₗ[ℂ] G.F R.base.point),
      ∀ (x : A.set) v, HEq (l.e x.val v) (e (g.e x v)) := by
  obtain ⟨k,S,hi,hp⟩ := modify g
  let m : C(X,Vec (n+k) →L[ℂ] Vec (n+k)) := ⟨projector S,continuous_projector S⟩
  have fac : Function.FactorsThrough m f.f := by
    intro x y e
    rcases sep x y e with rfl|hx
    · rfl
    exact (hp ⟨x,(fiber x).mp hx⟩).trans (hp ⟨y,(fiber y).mp (e.symm.trans hx)⟩).symm
  have hf := IsQuotientMap.of_surjective_continuous onto f.f.continuous
  let d := hf.lift m fac
  have hd (x) : d (f.f x) = projector S x := DFunLike.congr_fun (hf.lift_comp m fac) x
  let D : Image.Projector R.action (n+k) := {
    P := d
    cont := d.continuous
    idem := by
      intro y v
      obtain ⟨x,rfl⟩ := onto y
      rw [hd]
      change S.incl x (S.proj x (S.incl x (S.proj x v))) = _
      rw [S.proj_incl]
      rfl
    real := by
      intro y v
      obtain ⟨x,rfl⟩ := onto y
      rw [← f.eqv,hd,hd]
      exact (Ops.comp S.i S.r).real x v }
  have hb : D.P R.base.point = firstBlock n k := by
    obtain ⟨x,hx⟩ := onto R.base.point
    exact (congrArg d hx.symm).trans ((hd x).trans (hp ⟨x,(fiber x).mp hx⟩))
  obtain ⟨l,hl⟩ := Image.induced D f S (fun x v => by change d _ v = _; rw [hd]; rfl)
  obtain ⟨e,_,hv⟩ := block_frame D R.base.point hb R.fixed
  refine ⟨Image.bundle D,l,e,?_⟩
  intro x v
  apply Image.inc_heq D ((fiber x.val).mpr x.property)
  exact (hl x.val v).trans ((hi x v).trans (hv (g.e x v)).symm)

abbrev Auto (t : Action X) (n : ℕ) := Iso (trivial t n) (trivial t n)

def autoPull {n : ℕ} (f : Map t s) (g : Auto s n) : Auto t n :=
  isoTrans (isoSymm (pullTriv f n)) (isoTrans (pullIso g f) (pullTriv f n))

lemma Cofiber.frame (h : Cofiber i q) {n : ℕ} (g : Auto P.action n)
    (hg : ∀ v, g.e P.base.point v = v) :
    ∃ (G : RealBundle R.action) (k : Iso (trivial Q.action n) (pull G q.toMap)),
      ∀ x v, HEq (k.e (i.f x) v) (k.e Q.base.point (g.e x v)) := by
  obtain ⟨v,hv⟩ := h.inverse
  let A := imageLocus i
  let m := pullTriv (inclusion A) n
  let a := isoSeam (E := trivial Q.action n) (F := trivial Q.action n)
    (isoTrans m (isoTrans (autoPull v g) (isoSymm m)))
  obtain ⟨G,k,e,he⟩ := descendFrame (R := R) q.toMap A h.onto h.fiber h.sep a
  have eq (x : P.base) (w : Vec n) : HEq (k.e (i.f x) w) (e (g.e x w)) := by
    let y : A.set := ⟨_,⟨x,rfl⟩⟩
    have hy : v.f y = x := h.inj (hv y)
    have ha : (show Vec n from a.e y w) = g.e x w := by
      change (show Vec n from g.e (v.f y) w) = _
      rw [hy]
    exact (he y w).trans (heq_of_eq (congrArg e ha))
  refine ⟨G,k,fun x w => (eq x w).trans (HEq.symm ?_)⟩
  have hp := eq P.base.point (g.e x w)
  erw [i.pt,hg] at hp
  exact hp

def rim (P : Pointed.{u}) [T2Space P.base] : Locus (cylinder P.action) where
  set := {x | x.1 = P.base.point ∨ x.2 = 0 ∨ x.2 = 1}
  closed := (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const))
  inv := fun _ h => Or.imp (fun e => (congrArg P.action.act e).trans P.fixed) id h

lemma rimCont {V : Type*} [TopologicalSpace V] (f : (rim P).set → V)
    (b : P.base → V) (hb : Continuous b) (v : V)
    (h₀ : ∀ x : (rim P).set, x.val.1 = P.base.point ∨ x.val.2 = 0 → f x = v)
    (h₁ : ∀ x : (rim P).set, x.val.2 = 1 → f x = b x.val.1) : Continuous f := by
  let L : Set (rim P).set := {x | x.val.1 = P.base.point ∨ x.val.2 = 0}
  let U : Set (rim P).set := {x | x.val.2 = 1}
  have hl : ContinuousOn f L := (continuousOn_const (c := v)).congr h₀
  have hu : ContinuousOn f U :=
    (hb.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr h₁
  apply continuousOn_univ.mp
  refine (hl.union_of_isClosed hu ?_ ?_).mono ?_
  · exact (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).union
      (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
  · exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  · intro x _
    exact or_assoc.mpr x.property

lemma autoCont {n : ℕ} (g : Auto P.action n) (v : Vec n) :
    Continuous (fun x => (show Vec n from g.e x v)) := by
  apply continuousOn_univ.mp
  exact (g.continuous P.base.point P.base.point v).mono (fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩)

def rimSeam {n : ℕ} (g : Auto P.action n) (hg : ∀ v, g.e P.base.point v = v) :
    Seam (trivial (cylinder P.action) n) (trivial (cylinder P.action) n) (rim P) where
  e x := if x.val.2 = 1 then g.e x.val.1 else LinearEquiv.refl ℂ (Vec n)
  real := by
    intro x v
    change (if x.val.2 = 1 then g.e (P.action.act x.val.1) else LinearEquiv.refl ℂ (Vec n))
      (@star (Vec n) _ (show Vec n from v)) = @star (Vec n) _ ((if x.val.2 = 1 then g.e x.val.1 else
        LinearEquiv.refl ℂ (Vec n)) v : Vec n)
    by_cases hx : x.val.2 = 1
    · erw [if_pos hx,if_pos hx]; exact g.intertwine _ _
    · erw [if_neg hx,if_neg hx]; rfl
  cont := by
    intro i j v
    change ContinuousOn (fun x : (rim P).set => ((if x.val.2 = 1 then g.e x.val.1
      else LinearEquiv.refl ℂ (Vec n)) v : Vec n)) _
    refine (rimCont _ _ (autoCont g v) v ?_ ?_).continuousOn
    · intro x h
      by_cases hx : x.val.2 = 1
      · erw [if_pos hx]
        rcases h with h|h
        · erw [h,hg]
        · exact (zero_ne_one (h.symm.trans hx)).elim
      · erw [if_neg hx]; rfl
    · intro x h
      erw [if_pos h]
  back := by
    intro i j v
    change ContinuousOn (fun x : (rim P).set => ((if x.val.2 = 1 then g.e x.val.1
      else LinearEquiv.refl ℂ (Vec n)).symm v : Vec n)) _
    refine (rimCont _ _ (autoCont (isoSymm g) v) v ?_ ?_).continuousOn
    · intro x h
      by_cases hx : x.val.2 = 1
      · erw [if_pos hx]
        rcases h with h|h
        · rw [h]
          exact (g.e _).symm_apply_eq.mpr (hg v).symm
        · exact (zero_ne_one (h.symm.trans hx)).elim
      · erw [if_neg hx]; rfl
    · intro x h
      erw [if_pos h]
      rfl

lemma cutFrame (c : LoopParam) {n : ℕ} (g : Auto P.action n)
    (hg : ∀ v, g.e P.base.point v = v) :
    ∃ (H : RealBundle (susp P).action)
      (l : Iso (trivial (cylinder P.action) n) (pull H (cut P c).toMap)),
      (∀ x v, HEq (l.e (x,1) v) (l.e (x,0) (g.e x v))) ∧
      (∀ x v, HEq (l.e (x,0) v) (l.e (P.base.point,0) v)) := by
  let : T2Space (susp P).base := hausSusp P
  let : CompactSpace (susp P).base := compactSusp P
  obtain ⟨H,l,e,he⟩ := descendFrame (R := susp P) (cut P c).toMap (rim P) (cut_onto P c)
    (fun x => cut_fiber P c x.1 x.2) (cut_sep P c) (rimSeam g hg)
  have h₀ (x : P.base) (v : Vec n) : HEq (l.e (x,0) v) (e v) := by
    have h := he ⟨(x,0),Or.inr (Or.inl rfl)⟩ v
    simp only [rimSeam,zero_ne_one,↓reduceIte,LinearEquiv.refl_apply] at h
    exact h
  refine ⟨H,l,fun x v => HEq.trans ?_ (h₀ x (g.e x v)).symm,
    fun x v => (h₀ x v).trans (h₀ _ v).symm⟩
  have h := he ⟨(x,1),Or.inr (Or.inr rfl)⟩ v
  simp only [rimSeam,↓reduceIte] at h
  exact h

def Represents (i : Arrow P Q) (q : Arrow Q R) (c : LoopParam)
    (z : reduced (susp P)) (w : reduced R) : Prop :=
  ∃ (n : ℕ) (g : Auto P.action n)
      (H : RealBundle (susp P).action) (G : RealBundle R.action)
      (l : Iso (trivial (cylinder P.action) n) (pull H (cut P c).toMap))
      (k : Iso (trivial Q.action n) (pull G q.toMap)),
      (∀ v, g.e P.base.point v = v) ∧
      (∀ x v, HEq (l.e (x,1) v) (l.e (x,0) (g.e x v))) ∧
      (∀ x v, HEq (l.e (x,0) v) (l.e (P.base.point,0) v)) ∧
      (∀ x v, HEq (k.e (i.f x) v) (k.e Q.base.point (g.e x v))) ∧
      z.val = ofBundle _ H - ofBundle _ (trivial _ n) ∧
      w.val = ofBundle _ G - ofBundle _ (trivial _ n)

lemma frameRank {n : ℕ} {G : RealBundle R.action} {f : Map t R.action}
    (k : Iso (trivial t n) (pull G f)) (x : X) (hx : f.f x = R.base.point) :
    ofBundle _ G - ofBundle _ (trivial R.action n) ∈ (rankAt R.action R.base.point).ker := by
  rw [AddMonoidHom.mem_ker,map_sub,rank_of,rank_of,sub_eq_zero,← hx]
  exact congrArg Nat.cast (k.e x).finrank_eq.symm

lemma Represents.zero_pull {c : LoopParam} {z : reduced (susp P)} {w : reduced R}
    (h : Represents i q c z w) {b : reduced R →+ reduced Q} (hb : Induces q b) :
    b w = 0 := by
  obtain ⟨n,g,H,G,l,k,_,_,_,_,_,hw⟩ := h
  apply Subtype.ext
  rw [induced_val hb,hw,map_sub,pulls,pulls,of_iso (pullTriv _ _),of_iso k,sub_self]
  rfl

lemma transition {n : ℕ} {G : RealBundle r} {f : Map s r}
    (k : Iso (trivial s n) (pull G f)) (a b : Map t s)
    (h : ∀ x, f.f (a.f x) = f.f (b.f x)) :
    ∃ g : Auto t n, (∀ x v, HEq (k.e (a.f x) v) (k.e (b.f x) (g.e x v))) ∧
      ∀ x, a.f x = b.f x → ∀ v, g.e x v = v := by
  obtain ⟨l,hl⟩ := rebase G f a f b h
  let u := isoTrans (isoSymm (pullTriv a n)) (pullIso k a)
  let d := isoTrans (isoSymm (pullTriv b n)) (pullIso k b)
  let g := isoTrans u (isoTrans l (isoSymm d))
  have hg (x : X) (v : Vec n) : HEq (k.e (a.f x) v) (k.e (b.f x) (g.e x v)) := by
    refine (hl x (u.e x v)).symm.trans (heq_of_eq ?_)
    exact ((d.e x).apply_symm_apply (l.e x (u.e x v))).symm
  refine ⟨g,hg,fun x hx v => ?_⟩
  have he := hg x v
  rw [hx] at he
  exact (k.e _).injective (eq_of_heq he).symm

lemma kernelFrame [CompactSpace X] [T2Space X] {f : Map t R.action} {w : reduced R} (hw : pullKR f w.val = 0) :
    ∃ (n : ℕ) (G : RealBundle R.action),
      Nonempty (Iso (trivial t n) (pull G f)) ∧
      w.val = ofBundle _ G - ofBundle _ (trivial _ n) := by
  obtain ⟨G,n,h⟩ := normal w.val
  rw [h,map_sub,pulls,pulls,of_iso (pullTriv _ _),sub_eq_zero] at hw
  obtain ⟨m,⟨e⟩⟩ := stableTrivial hw
  let B := trivial R.action m
  let d := isoTrans (pullSum G B f)
    (isoTrans (sumIso (isoRefl _) (pullTriv f m)) (isoTrans e (Ops.merge _ n m)))
  refine ⟨n+m,directSum G B,⟨isoSymm d⟩,?_⟩
  rw [h,← of_iso (Ops.merge R.action n m),of_sum,of_sum]
  unfold B
  abel

def constPt (P Q : Pointed.{u}) : Map P.action Q.action :=
  ⟨ContinuousMap.const P.base Q.base.point,fun _ => Q.fixed.symm⟩

lemma Cofiber.relative (h : Cofiber i q) (c : LoopParam)
    {b : reduced R →+ reduced Q} (hb : Induces q b) (w : reduced R) :
    b w = 0 ↔ ∃ z, Represents i q c z w := by
  refine ⟨fun hw => ?_,fun ⟨_,e⟩ => e.zero_pull hb⟩
  have he : pullKR q.toMap w.val = 0 := by rw [← induced_val hb,hw]; rfl
  obtain ⟨n,G,⟨k⟩,hw'⟩ := kernelFrame (f := q.toMap) he
  obtain ⟨g,hg,hp⟩ := transition k i.toMap (constPt P Q)
    (fun x => ((h.fiber _).mpr ⟨x,rfl⟩).trans q.pt.symm)
  obtain ⟨H,l,h₁,h₀⟩ := cutFrame c g (hp _ i.pt)
  let : CompactSpace (susp P).base := compactSusp P
  let : T2Space (susp P).base := hausSusp P
  have hr := frameRank (R := susp P) l (P.base.point,0)
    ((cut_fiber P c _ _).mpr (Or.inl rfl))
  exact ⟨⟨_,hr⟩,n,g,H,G,l,k,hp _ i.pt,h₁,h₀,hg,rfl,hw'⟩

lemma pull_homotopy [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (F : Map (cylinder t) s) (z : KR0 s) :
    pullKR (compose F (endMap t 0)) z = pullKR (compose F (endMap t 1)) z := by
  rw [← pull_comp (endMap t 0) F _ (fun _ => rfl),
      ← pull_comp (endMap t 1) F _ (fun _ => rfl)]
  obtain ⟨E,n,h⟩ := normal (pullKR F z)
  rw [h,map_sub,map_sub,pulls,pulls,pulls,pulls,of_iso (homotopyCore t E).some,
    of_iso (homotopyCore t (trivial _ n)).some]

lemma cut_zero (c : LoopParam) (z : reduced (susp P)) :
    pullKR (cut P c).toMap z.val = 0 := by
  let : CompactSpace (susp P).base := compactSusp P
  let : T2Space (susp P).base := hausSusp P
  let t := cylinder P.action
  let k : Map (cylinder t) t :=
    ⟨⟨fun x => (x.1.1,x.1.2 * x.2),by fun_prop⟩,fun _ => rfl⟩
  let F := compose (cut P c).toMap k
  have he : compose F (endMap t 1) = (cut P c).toMap := by
    apply map_eq
    intro x
    change (cut P c).f (x.1,x.2 * 1) = _
    rw [mul_one]
  rw [← he,← pull_homotopy F]
  apply pull_const
  intro x
  change (cut P c).f (x.1,x.2 * 0) = _
  rw [mul_zero,cut_fiber]
  exact Or.inr (Or.inl rfl)

lemma suspensionFrame (c : LoopParam) (z : reduced (susp P)) :
    ∃ (n : ℕ) (g : Auto P.action n) (H : RealBundle (susp P).action)
      (l : Iso (trivial (cylinder P.action) n) (pull H (cut P c).toMap)),
      (∀ v, g.e P.base.point v = v) ∧
      (∀ x v, HEq (l.e (x,1) v) (l.e (x,0) (g.e x v))) ∧
      (∀ x v, HEq (l.e (x,0) v) (l.e (P.base.point,0) v)) ∧
      z.val = ofBundle _ H - ofBundle _ (trivial _ n) := by
  let : CompactSpace (susp P).base := compactSusp P
  let : T2Space (susp P).base := hausSusp P
  obtain ⟨n,H,⟨k⟩,hz⟩ := kernelFrame (R := susp P) (w := z) (cut_zero c z)
  let t := cylinder P.action
  let a : Map t t := ⟨ContinuousMap.const _ (P.base.point,0),fun _ => Prod.ext P.fixed.symm rfl⟩
  let b : Map t t := ⟨⟨fun x => (P.base.point,x.2),continuous_const.prodMk continuous_snd⟩,
    fun _ => Prod.ext P.fixed.symm rfl⟩
  have ha : (cut P c).f (P.base.point,0) = (susp P).base.point :=
    (cut_fiber P c _ _).mpr (Or.inl rfl)
  obtain ⟨d,hd,_⟩ := transition k a (freeze P.action 0) (fun x =>
    ha.trans ((cut_fiber P c x.1 0).mpr (Or.inr (Or.inl rfl))).symm)
  let k' := isoTrans d k
  obtain ⟨u,hu,hu₀⟩ := transition k' a b (fun x =>
    ha.trans ((cut_fiber P c _ x.2).mpr (Or.inl rfl)).symm)
  let l := isoTrans u k'
  obtain ⟨g,hg,_⟩ := transition l (endMap P.action 1) (endMap P.action 0) (fun x =>
    ((cut_fiber P c x 1).mpr (Or.inr (Or.inr rfl))).trans
      ((cut_fiber P c x 0).mpr (Or.inr (Or.inl rfl))).symm)
  have atBase (r : I) (v : Vec n) : HEq (l.e (P.base.point,r) v) (k'.e (P.base.point,0) v) :=
    (hu (P.base.point,r) v).symm
  refine ⟨n,g,H,l,?_,hg,?_,hz⟩
  · intro v
    exact (k'.e _).injective (eq_of_heq ((atBase 0 (g.e P.base.point v)).symm.trans
      ((hg P.base.point v).symm.trans (atBase 1 v))))
  · intro x v
    have h : l.e (x,0) v = k'.e (x,0) v :=
      congrArg (k'.e (x,0)) (hu₀ (x,0) rfl v)
    rw [h]
    exact (hd (x,0) v).symm.trans (hd (P.base.point,0) v) |>.trans (atBase 0 v).symm

lemma Cofiber.total (h : Cofiber i q) (c : LoopParam) (z : reduced (susp P)) :
    ∃ w, Represents i q c z w := by
  obtain ⟨n,g,H,l,hg,h₁,h₀,hz⟩ := suspensionFrame c z
  obtain ⟨G,k,hk⟩ := h.frame g hg
  exact ⟨⟨_,frameRank (R := R) k _ q.pt⟩,n,g,H,G,l,k,hg,h₁,h₀,hk,hz,rfl⟩

variable {n m : ℕ}

def blockAuto (g : Auto t n) (h : Auto t m) : Auto t (n+m) :=
  isoTrans (isoSymm (Ops.merge t n m)) (isoTrans (sumIso g h) (Ops.merge t n m))

def blockFrame {f : Map t s} {G H : RealBundle s}
    (l : Iso (trivial t n) (pull G f)) (k : Iso (trivial t m) (pull H f)) :
    Iso (trivial t (n+m)) (pull (directSum G H) f) :=
  isoTrans (isoSymm (Ops.merge t n m))
    (isoTrans (sumIso l k) (isoSymm (pullSum G H f)))

lemma blockFrame_pair {f : Map t s} {G H : RealBundle s}
    (l : Iso (trivial t n) (pull G f)) (k : Iso (trivial t m) (pull H f))
    {x y : X} (ex : f.f x = f.f y) (v : Vec (n+m)) (u : Vec n) (w : Vec m)
    (hl : HEq (l.e x ((concat n m).symm v).1) (l.e y u))
    (hk : HEq (k.e x ((concat n m).symm v).2) (k.e y w)) :
    HEq ((blockFrame l k).e x v) ((blockFrame l k).e y (concat n m (u,w))) := by
  change HEq _ (((l.e y) ((concat n m).symm (concat n m (u,w))).1),
    (k.e y) ((concat n m).symm (concat n m (u,w))).2)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact pair_heq (E := G) (F := H) ex hl hk

lemma blockClass (G H : RealBundle t) (n m : ℕ) :
    (ofBundle _ G - ofBundle _ (trivial t n)) + (ofBundle _ H - ofBundle _ (trivial t m)) =
    ofBundle _ (directSum G H) - ofBundle _ (trivial t (n+m)) := by
  rw [← of_iso (Ops.merge t n m),of_sum,of_sum]
  abel

lemma Cofiber.add (hc : Cofiber i q) {c : LoopParam} {z z' : reduced (susp P)} {w w' : reduced R}
    (a : Represents i q c z w) (b : Represents i q c z' w') :
    Represents i q c (z+z') (w+w') := by
  obtain ⟨n,g,H,G,l,k,hg,h₁,h₀,hk,hz,hw⟩ := a
  obtain ⟨m,d,H',G',l',k',hd,h₁',h₀',hk',hz',hw'⟩ := b
  refine ⟨n+m,blockAuto g d,directSum H H',directSum G G',blockFrame l l',blockFrame k k',
    ?_,?_,?_,?_,?_,?_⟩
  · intro v
    let p := (concat n m).symm v
    change concat n m (g.e _ p.1,d.e _ p.2) = v
    erw [hg,hd]
    exact (concat n m).apply_symm_apply v
  · intro x v
    exact blockFrame_pair l l'
      (((cut_fiber P c x 1).mpr (Or.inr (Or.inr rfl))).trans
        ((cut_fiber P c x 0).mpr (Or.inr (Or.inl rfl))).symm) v _ _ (h₁ x _) (h₁' x _)
  · intro x v
    exact pair_heq (E := H) (F := H')
      (((cut_fiber P c x 0).mpr (Or.inr (Or.inl rfl))).trans
        ((cut_fiber P c P.base.point 0).mpr (Or.inl rfl)).symm)
      (h₀ x ((concat n m).symm v).1) (h₀' x ((concat n m).symm v).2)
  · intro x v
    exact blockFrame_pair k k' (((hc.fiber _).mpr ⟨x,rfl⟩).trans q.pt.symm) v _ _ (hk x _) (hk' x _)
  · change z.val + z'.val = _
    rw [hz,hz',blockClass]
  · change w.val + w'.val = _
    rw [hw,hw',blockClass]

structure Collapse (A : Locus t) (f : Map t R.action) : Prop where
  onto : Function.Surjective f.f
  fiber : ∀ x, f.f x = R.base.point ↔ x ∈ A.set
  sep : ∀ x y, f.f x = f.f y → x = y ∨ f.f x = R.base.point

variable {A : Locus t} {f : Map t R.action}

lemma Collapse.comparison [CompactSpace X] [T2Space X] (h : Collapse A f) :
    ∃ b : Arrow (quotient A) R,
      (∀ x, b.f ((collapseMap A).f x) = f.f x) ∧ Function.Injective (pullKR b.toMap) := by
  obtain ⟨l,hl,hp⟩ := quotient_lift A f.f R.base.point (fun x => (h.fiber _).mpr x.property)
  have he (x) : l ((quotient A).action.act x) = R.action.act (l x) := by
    rcases quotient_cover A x with rfl|⟨y,rfl⟩
    · rw [(quotient A).fixed,hp,R.fixed]
    · rw [← (collapseMap A).eqv,hl,hl,f.eqv]
  let b : Arrow (quotient A) R := ⟨⟨l,he⟩,hp⟩
  have hf := IsQuotientMap.of_surjective_continuous h.onto f.f.continuous
  have fac : Function.FactorsThrough (collapseMap A).f f.f := by
    intro x y e
    rcases h.sep x y e with rfl|hx
    · rfl
    exact (collapse_eq A ⟨x,(h.fiber x).mp hx⟩).trans
      (collapse_eq A ⟨y,(h.fiber y).mp (e.symm.trans hx)⟩).symm
  let d := hf.lift (collapseMap A).f fac
  have hd (x) : d (f.f x) = (collapseMap A).f x :=
    DFunLike.congr_fun (hf.lift_comp (collapseMap A).f fac) x
  let a : Map R.action (quotient A).action := ⟨d,by
    intro y
    obtain ⟨x,rfl⟩ := h.onto y
    rw [← f.eqv,hd,hd]
    exact (collapseMap A).eqv x⟩
  have eq (y) : l (d y) = y := by
    obtain ⟨x,rfl⟩ := h.onto y
    rw [hd,hl]
  let j : Map R.action R.action := ⟨ContinuousMap.id _,fun _ => rfl⟩
  have inv (z : KR0 R.action) : pullKR a (pullKR b.toMap z) = z := by
    rw [pull_comp a b.toMap j eq]
    obtain ⟨G,k,rfl⟩ := normal z
    rw [map_sub,pulls,pulls]
    rfl
  exact ⟨b,hl,fun x y e => (inv x).symm.trans ((congrArg (pullKR a) e).trans (inv y))⟩

def tripleOf (a : Seam (trivial t n) (trivial t n) A) : Triple A := ⟨_,_,a⟩

lemma frameValue [CompactSpace X] [T2Space X] (b : Arrow (quotient A) R)
    (hb : ∀ x, b.f ((collapseMap A).f x) = f.f x)
    (x₀ : A.set) (hx : t.act x₀.val = x₀.val)
    {G : RealBundle R.action} (k : Iso (trivial t n) (pull G f))
    (a : Seam (trivial t n) (trivial t n) A)
    (hk : ∀ (x : A.set) v, HEq (k.e x.val v) (k.e x₀.val (a.e x v)))
    (cl : Classification A) :
    pullKR b.toMap (ofBundle _ G - ofBundle _ (trivial _ n)) = (cl.cl (tripleOf a)).val := by
  rw [map_sub,pulls,pulls,of_iso (pullTriv _ _)]
  have ef : f = compose b.toMap (collapseMap A) := map_eq (fun x => (hb x).symm)
  subst f
  let H := pull G b.toMap
  let l := isoTrans k (isoSymm (pullComp G b.toMap (collapseMap A)))
  let e : Vec n ≃ₗ[ℂ] H.F (quotient A).base.point :=
    (l.e x₀.val).trans (transport H (collapse_eq A x₀))
  have eh (v : Vec n) : HEq (e v) (l.e x₀.val v) := transport_heq H _ _
  have he (v : Vec n) : HEq (H.lift _ (e v)) (e (star v)) := by
    have aux (x y : X) (h : x = y) (v : Vec n) : HEq (l.e x v) (l.e y v) := by
      subst y
      rfl
    exact (lift_heq H (collapse_eq A x₀).symm (eh v)).trans
      ((liftPull_heq H (collapseMap A) _ _).symm.trans
        ((heq_of_eq (l.intertwine x₀.val v).symm).trans
          ((aux _ _ hx (star v)).trans (eh _).symm)))
  have hd : Descends (tripleOf a) H n := by
    refine ⟨trivial t 0,isoTrans (removeZero _) l,removeZero _,e,he,?_⟩
    intro x v
    exact (hk x v.1).trans (eh _).symm
  exact (value ((cl.descent _ _).mp rfl) hd).symm

def Clutch (c : LoopParam) (g : Auto P.action n) (H : RealBundle (susp P).action) : Prop :=
  ∃ l : Iso (trivial (cylinder P.action) n) (pull H (cut P c).toMap),
    (∀ x v, HEq (l.e (x,1) v) (l.e (x,0) (g.e x v))) ∧
    (∀ x v, HEq (l.e (x,0) v) (l.e (P.base.point,0) v))

variable {c : LoopParam} {g : Auto P.action n} {H H' : RealBundle (susp P).action}

lemma Clutch.normalize (h : Clutch c g H) (hg : ∀ v, g.e P.base.point v = v) :
    ∃ l : Iso (trivial (cylinder P.action) n) (pull H (cut P c).toMap),
      ∀ (x : (rim P).set) v,
        HEq (l.e x.val v) (l.e (P.base.point,0) ((rimSeam g hg).e x v)) := by
  obtain ⟨k,hk,ha⟩ := h
  let t := cylinder P.action
  let a : Map t t := ⟨ContinuousMap.const _ (P.base.point,0),fun _ => Prod.ext P.fixed.symm rfl⟩
  let b : Map t t := ⟨⟨fun x => (P.base.point,x.2),continuous_const.prodMk continuous_snd⟩,
    fun _ => Prod.ext P.fixed.symm rfl⟩
  obtain ⟨u,hu,hu₀⟩ := transition k a b (fun x =>
    ((cut_fiber P c P.base.point 0).mpr (Or.inl rfl)).trans
      ((cut_fiber P c _ x.2).mpr (Or.inl rfl)).symm)
  let l := isoTrans u k
  have h₀ (x : P.base) (v : Vec n) : l.e (x,0) v = k.e (x,0) v :=
    congrArg (k.e (x,0)) (hu₀ (x,0) rfl v)
  have h₁ (x : P.base) (v : Vec n) : l.e (x,1) v = k.e (x,1) v := by
    have ht := hk P.base.point v
    erw [hg] at ht
    have eq : u.e (x,1) v = v := (k.e (P.base.point,1)).injective
      (eq_of_heq ((hu (x,1) v).symm.trans ht.symm))
    exact congrArg (k.e (x,1)) eq
  refine ⟨l,?_⟩
  rintro ⟨⟨x,r⟩,hx⟩ v
  change HEq (l.e (x,r) v) (l.e (P.base.point,0)
    ((if r = 1 then g.e x else LinearEquiv.refl ℂ (Vec n)) v))
  erw [h₀]
  by_cases hr : r = 1
  · subst r
    erw [if_pos rfl,h₁]
    exact (hk x v).trans (ha x _)
  erw [if_neg hr]
  rcases (show x = P.base.point ∨ r = 0 ∨ r = 1 from hx) with rfl|rfl|e
  · exact (hu (P.base.point,r) v).symm
  · erw [h₀]
    exact ha x v
  · contradiction

lemma Clutch.equal (a : Clutch c g H) (b : Clutch c g H')
    (hg : ∀ v, g.e P.base.point v = v) : ofBundle _ H = ofBundle _ H' := by
  let : CompactSpace (susp P).base := compactSusp P
  let : T2Space (susp P).base := hausSusp P
  have hc : Collapse (R := susp P) (rim P) (cut P c).toMap :=
    ⟨cut_onto P c,fun x => cut_fiber P c x.1 x.2,cut_sep P c⟩
  obtain ⟨d,hd,inj⟩ := hc.comparison
  obtain ⟨cl⟩ := gluingCore (rim P)
  obtain ⟨l,hl⟩ := a.normalize hg
  obtain ⟨k,hk⟩ := b.normalize hg
  let x₀ : (rim P).set := ⟨(P.base.point,0),Or.inl rfl⟩
  have hx : (cylinder P.action).act x₀.val = x₀.val := Prod.ext P.fixed rfl
  exact sub_left_inj.mp (inj ((frameValue d hd x₀ hx l (rimSeam g hg) hl cl).trans
    (frameValue d hd x₀ hx k (rimSeam g hg) hk cl).symm))

lemma Clutch.restrict {d : Auto Q.action n} {J : RealBundle (susp Q).action}
    (a : Clutch c d J) (he : ∀ x v, d.e (i.f x) v = g.e x v) :
    Clutch c g (pull J (lift i).toMap) := by
  obtain ⟨l,h₁,h₀⟩ := a
  let f : Map (cylinder P.action) (cylinder Q.action) :=
    ⟨⟨Prod.map i.f id,i.f.continuous.prodMap continuous_id⟩,fun x => Prod.ext (i.eqv x.1) rfl⟩
  obtain ⟨L,hL⟩ := rebase J (cut Q c).toMap f (lift i).toMap (cut P c).toMap (fun _ => rfl)
  let k := isoTrans (isoSymm (pullTriv f n)) (isoTrans (pullIso l f) L)
  have hk (x : P.base) (r : I) (v : Vec n) : HEq (k.e (x,r) v) (l.e (i.f x,r) v) :=
    hL (x,r) (l.e (i.f x,r) v)
  refine ⟨k,fun x v => (hk x 1 v).trans ?_,fun x v => (hk x 0 v).trans ?_⟩
  · have hh := h₁ (i.f x) v
    erw [he] at hh
    exact hh.trans (hk x 0 _).symm
  · have hh := hk P.base.point 0 v
    rw [i.pt] at hh
    exact (h₀ (i.f x) v).trans hh.symm

def Framed (i : Arrow P Q) (q : Arrow Q R) (g : Auto P.action n) (G : RealBundle R.action) :=
  ∃ k : Iso (trivial Q.action n) (pull G q.toMap),
    ∀ x v, HEq (k.e (i.f x) v) (k.e Q.base.point (g.e x v))

def stabilize (g : Auto t n) (m : ℕ) := blockAuto g (isoRefl (trivial t m))

lemma stabilize_pt (hg : ∀ v, g.e P.base.point v = v) (m : ℕ) :
    ∀ v, (stabilize g m).e P.base.point v = v := by
  intro v
  let p := (concat n m).symm v
  change concat n m (g.e _ p.1,p.2) = v
  erw [hg]
  exact (concat n m).apply_symm_apply v

lemma Clutch.stable (a : Clutch c g H) (m : ℕ) :
    Clutch c (stabilize g m) (directSum H (trivial _ m)) := by
  obtain ⟨l,h₁,h₀⟩ := a
  let d := isoSymm (pullTriv (cut P c).toMap m)
  refine ⟨blockFrame l d,?_,?_⟩
  · intro x v
    exact blockFrame_pair l d
      (((cut_fiber P c x 1).mpr (Or.inr (Or.inr rfl))).trans
        ((cut_fiber P c x 0).mpr (Or.inr (Or.inl rfl))).symm) v _ ((concat n m).symm v).2
        (h₁ x _) HEq.rfl
  · intro x v
    exact pair_heq (E := H) (F := trivial _ m)
      (((cut_fiber P c x 0).mpr (Or.inr (Or.inl rfl))).trans
        ((cut_fiber P c P.base.point 0).mpr (Or.inl rfl)).symm)
      (h₀ x ((concat n m).symm v).1) (HEq.rfl (a := (show Vec m from ((concat n m).symm v).2)))

variable {G : RealBundle R.action}

lemma Framed.stable (a : Framed i q g G) (h : Cofiber i q) (m : ℕ) :
    Framed i q (stabilize g m) (directSum G (trivial _ m)) := by
  obtain ⟨k,hk⟩ := a
  let d := isoSymm (pullTriv q.toMap m)
  refine ⟨blockFrame k d,fun x v => ?_⟩
  exact blockFrame_pair k d (((h.fiber _).mpr ⟨x,rfl⟩).trans q.pt.symm) v _
    ((concat n m).symm v).2 (hk x _) HEq.rfl

lemma stable_class (E : RealBundle t) (n m : ℕ) :
    ofBundle _ (directSum E (trivial t m)) - ofBundle _ (trivial t (n+m)) =
    ofBundle _ E - ofBundle _ (trivial t n) := by
  rw [← blockClass,sub_self,add_zero]

lemma stable_iso [CompactSpace X] [T2Space X] (E : RealBundle t)
    (he : ofBundle _ E = ofBundle _ (trivial t n)) :
    ∃ m, Nonempty (Iso (directSum E (trivial t m)) (trivial t (n+m))) := by
  obtain ⟨m,⟨e⟩⟩ := stableTrivial he
  exact ⟨m,⟨isoTrans e (Ops.merge _ _ _)⟩⟩

def frameAuto {f : Map t s} {E : RealBundle s}
    (k : Iso (trivial t n) (pull E f)) (e : Iso E (trivial s n)) : Auto t n :=
  isoTrans k (isoTrans (pullIso e f) (pullTriv f n))

lemma frameAuto_eq {f : Map t s} {E : RealBundle s}
    (k : Iso (trivial t n) (pull E f)) (e : Iso E (trivial s n))
    {x y : X} (h : f.f x = f.f y) {v w : Vec n} (he : HEq (k.e x v) (k.e y w)) :
    (frameAuto k e).e x v = (frameAuto k e).e y w := by
  have aux {p q : Y} (h : p = q) {a : E.F p} {b : E.F q} (h' : HEq a b) :
      (show Vec n from e.e p a) = e.e q b := by
    subst q
    rw [eq_of_heq h']
  exact aux h he

lemma Framed.extend (a : Framed i q g G) (h : Cofiber i q) (e : Iso G (trivial R.action n)) :
    ∃ d : Auto Q.action n, ∀ x v, d.e (i.f x) v = g.e x v := by
  obtain ⟨k,hk⟩ := a
  let l := frameAuto k e
  refine ⟨isoTrans l (isoSymm (autoPull (constPt Q Q) l)),fun x v => ?_⟩
  apply (l.e Q.base.point).injective
  change l.e Q.base.point ((l.e Q.base.point).symm (l.e (i.f x) v)) = _
  erw [LinearEquiv.apply_symm_apply]
  exact frameAuto_eq k e (((h.fiber _).mpr ⟨x,rfl⟩).trans q.pt.symm) (hk x v)

lemma Clutch.path (a : Clutch c g H) (e : Iso H (trivial _ n)) :
    ∃ d : Auto (cylinder P.action) n, (∀ x v, d.e (x,0) v = v) ∧
      ∀ x v, d.e (x,1) v = g.e x v := by
  obtain ⟨l,hl,_⟩ := a
  let u := frameAuto l e
  refine ⟨isoTrans u (isoSymm (autoPull (freeze P.action 0) u)),?_,?_⟩
  · intro x v
    exact (u.e (x,0)).symm_apply_apply v
  · intro x v
    apply (u.e (x,0)).injective
    change u.e (x,0) ((u.e (x,0)).symm (u.e (x,1) v)) = _
    erw [LinearEquiv.apply_symm_apply]
    exact frameAuto_eq l e (((cut_fiber P c x 1).mpr (Or.inr (Or.inr rfl))).trans
      ((cut_fiber P c x 0).mpr (Or.inr (Or.inl rfl))).symm) (hl x v)

def via (A : Locus t) (v : Map (subAction A) s) (g : Auto s n) :
    Seam (trivial t n) (trivial t n) A :=
  let m := pullTriv (inclusion A) n
  isoSeam (isoTrans m (isoTrans (autoPull v g) (isoSymm m)))

def cylinderMap (A : Locus t) (v : Map (subAction A) s) :
    Map (subAction (cyl A)) (cylinder s) where
  f := ⟨fun x => (v.f ⟨x.val.1,x.property⟩,x.val.2),
    (v.f.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩
  eqv x := Prod.ext (v.eqv ⟨_,x.property⟩) rfl

lemma Framed.vanish (a : Framed i q g G) (h : Cofiber i q)
    (d : Auto (cylinder P.action) n) (h₀ : ∀ x v, d.e (x,0) v = v)
    (h₁ : ∀ x v, d.e (x,1) v = g.e x v) :
    ofBundle _ G = ofBundle _ (trivial _ n) := by
  obtain ⟨k,hk⟩ := a
  let A := imageLocus i
  have hc : Collapse (R := R) A q.toMap := ⟨h.onto,h.fiber,h.sep⟩
  obtain ⟨b,hb,inj⟩ := hc.comparison
  obtain ⟨v,hv⟩ := h.inverse
  let α := via A v g
  let x₀ : A.set := ⟨_,⟨_,i.pt⟩⟩
  have ha (x : A.set) (w : Vec n) :
      HEq (k.e x.val w) (k.e x₀.val (α.e x w)) := by
    have e := hk (v.f x) w
    rw [hv] at e
    exact e
  obtain ⟨cl⟩ := gluingCore A
  have val := frameValue b hb x₀ Q.fixed k α ha cl
  let B := tripleOf (via (cyl A) (cylinderMap A v) d)
  let N := neutral A (trivial Q.action n)
  have rel : Rel N (tripleOf α) := by
    refine .path B ⟨isoSymm (pullTriv _ _),isoSymm (pullTriv _ _),?_⟩
      ⟨isoSymm (pullTriv _ _),isoSymm (pullTriv _ _),?_⟩
    · intro x w
      exact (h₀ (v.f x) w).symm
    · intro x w
      exact (h₁ (v.f x) w).symm
  have hn : cl.cl N = 0 := (cl.descent N 0).mpr (neutral_graph A _)
  apply sub_eq_zero.mp
  apply inj
  rw [val,← (cl.eq _ _).mpr rel,hn,map_zero]
  rfl

lemma Cofiber.detect (h : Cofiber i q) {w : reduced R} (a : Represents i q c 0 w) : w = 0 := by
  obtain ⟨n,g,H,G,l,k,_,h₁,h₀,hk,hz,hw⟩ := a
  have hc : Clutch c g H := ⟨l,h₁,h₀⟩
  have hf : Framed i q g G := ⟨k,hk⟩
  let : CompactSpace (susp P).base := compactSusp P
  let : T2Space (susp P).base := hausSusp P
  obtain ⟨m,⟨e⟩⟩ := stable_iso H (n := n) (sub_eq_zero.mp hz.symm)
  obtain ⟨d,hd,hd'⟩ := (hc.stable m).path e
  have eq := (hf.stable h m).vanish h d hd hd'
  apply Subtype.ext
  rw [hw,← stable_class G n m,eq,sub_self]
  rfl

lemma Cofiber.range (h : Cofiber i q) {z : reduced (susp P)}
    {a : reduced (susp Q) →+ reduced (susp P)} (ha : Induces (lift i) a) :
    Represents i q c z 0 ↔ z ∈ Set.range a := by
  let : CompactSpace (susp P).base := compactSusp P
  let : T2Space (susp P).base := hausSusp P
  let : CompactSpace (susp Q).base := compactSusp Q
  let : T2Space (susp Q).base := hausSusp Q
  constructor
  · rintro ⟨n,g,H,G,l,k,hg,h₁,h₀,hk,hz,hw⟩
    have hc : Clutch c g H := ⟨l,h₁,h₀⟩
    have hf : Framed i q g G := ⟨k,hk⟩
    obtain ⟨m,⟨e⟩⟩ := stable_iso G (n := n) (sub_eq_zero.mp hw.symm)
    obtain ⟨d,hd⟩ := (hf.stable h m).extend h e
    have hp (v : Vec (n+m)) : d.e Q.base.point v = v := by
      have hh := hd P.base.point v
      rw [i.pt] at hh
      exact hh.trans (stabilize_pt hg m v)
    obtain ⟨J,u,hu,hu'⟩ := cutFrame c d hp
    have hj : Clutch c d J := ⟨u,hu,hu'⟩
    have eq := (hj.restrict (i := i) (g := stabilize g m) hd).equal (hc.stable m) (stabilize_pt hg m)
    have hr := frameRank (R := susp Q) u (Q.base.point,0) ((cut_fiber Q c _ _).mpr (Or.inl rfl))
    refine ⟨⟨_,hr⟩,Subtype.ext ?_⟩
    rw [induced_val ha]
    change pullKR _ (ofBundle _ J - ofBundle _ (trivial _ (n+m))) = _
    rw [map_sub,pulls,pulls,of_iso (pullTriv _ _),eq,stable_class,hz]
  · rintro ⟨y,rfl⟩
    obtain ⟨n,d,J,u,hd,hu,hu',hy⟩ := suspensionFrame c y
    have hj : Clutch c d J := ⟨u,hu,hu'⟩
    let g := autoPull i.toMap d
    have hg (v : Vec n) : g.e P.base.point v = v := by
      change d.e (i.f P.base.point) v = _
      erw [i.pt,hd]
    obtain ⟨l,h₁,h₀⟩ := hj.restrict (i := i) (g := g) (fun _ _ => rfl)
    let k := isoTrans d (isoSymm (pullTriv q.toMap n))
    refine ⟨n,g,_,trivial _ n,l,k,hg,h₁,h₀,?_,?_,?_⟩
    · intro x v
      exact heq_of_eq (hd (d.e (i.f x) v)).symm
    · rw [induced_val ha,hy,map_sub,pulls,pulls,of_iso (pullTriv _ _)]
    · rw [sub_self]; rfl

lemma Cofiber.boundary (h : Cofiber i q) (c : LoopParam) :
    ∃ d : reduced (susp P) →+ reduced R, ∀ z w, d z = w ↔ Represents i q c z w := by
  choose f hf using h.total c
  have unique (z) (w : reduced R) (a : Represents i q c z w) : f z = w := by
    have u := h.add (hf z) (hf (-z))
    have v := h.add a (hf (-z))
    rw [add_neg_cancel] at u v
    exact add_right_cancel ((h.detect u).trans (h.detect v).symm)
  let d : reduced (susp P) →+ reduced R := {
    toFun := f
    map_zero' := h.detect (hf 0)
    map_add' := fun x y => unique _ _ (h.add (hf x) (hf y)) }
  refine ⟨d,fun z w => ⟨?_,unique z w⟩⟩
  rintro rfl
  exact hf z

lemma neg_space (P : Pointed.{u}) [CompactSpace P.base] [T2Space P.base] (n : ℕ) :
    CompactSpace (neg n P).base ∧ T2Space (neg n P).base := by
  induction n with
  | zero => exact ⟨‹CompactSpace P.base›,‹T2Space P.base›⟩
  | succ n ih =>
    have he : neg (n+1) P = susp (neg n P) := Function.iterate_succ_apply' _ _ _
    rw [he]
    obtain ⟨hc,ht⟩ := ih
    exact ⟨compactSusp _,hausSusp _⟩

end IndexGeometry.TOP05.RealGluing.Sequence

namespace IndexGeometry.TOP05.RealGluing
open RealSpec RealGluingSpec Sequence
universe u

theorem exactCore : RealGluingExactSpec.exactType.{u} := by
  intro X _ _ _ t A
  let : CompactSpace A.set := isCompact_iff_compactSpace.mp A.closed.isCompact
  have space {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (s : Action Y) :
      CompactSpace (added s).base ∧ T2Space (added s).base := by
    let B : Locus s := ⟨∅,isClosed_empty,fun _ h => h.elim⟩
    exact ⟨quotient_compact B,quotient_haus B⟩
  obtain ⟨hd,hd'⟩ := space (subAction A)
  obtain ⟨hb,hb'⟩ := space t
  let : CompactSpace (quotient A).base := quotient_compact A
  let : T2Space (quotient A).base := quotient_haus A
  obtain ⟨i,q,hi,hq⟩ := baseArrows A
  refine ⟨i,q,loop,hi,hq,?_⟩
  intro n
  obtain ⟨j,p,hj,hp,h⟩ := (baseCofiber A i q hi hq).iterate n
  obtain ⟨cd,td⟩ := neg_space (added (subAction A)) n
  obtain ⟨cb,tb⟩ := neg_space (added t) n
  obtain ⟨cr,tr⟩ := neg_space (quotient A) n
  let : CompactSpace (susp (neg n (added t))).base := compactSusp _
  let : T2Space (susp (neg n (added t))).base := hausSusp _
  obtain ⟨r,hr⟩ := induces j
  obtain ⟨f,hf⟩ := induces p
  obtain ⟨a,ha⟩ := induces (Sequence.lift j)
  obtain ⟨d,hd⟩ := h.boundary loop
  refine ⟨j,p,Sequence.lift j,r,f,a,d,hj,hp,lifted j,hr,hf,ha,⟨cut _ loop,hd⟩,
    fun z => (hd z 0).trans (h.range ha),?_,h.absolute hr hf⟩
  intro w
  rw [h.relative loop hf]
  exact exists_congr (fun z => (hd z w).symm)

end IndexGeometry.TOP05.RealGluing
