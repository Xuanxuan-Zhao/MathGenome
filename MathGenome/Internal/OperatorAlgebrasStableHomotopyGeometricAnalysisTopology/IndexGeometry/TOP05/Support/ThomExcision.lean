import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExcision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableCones
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Topology Set JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs JointGeometry.StableExcision.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Excision
open StableConesSpec ThomFunctorSpec BottSpaceSpec ThomLevels
open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private piMap_bijective_of_basedInverse from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision
set_option maxHeartbeats 800000

variable {X Y U V : BasedSpace.{0}}

def proj (f : BasedMap X Y) : Y → quotientSpace f := Quot.mk _

theorem projQ (f : BasedMap X Y) : IsQuotientMap (proj f) := isQuotientMap_quot_mk

theorem projEq (f : BasedMap X Y) (x y : Y) :
    proj f x = proj f y ↔ x = y ∨ x ∈ range f.hom ∧ y ∈ range f.hom :=
  eq_collapse _ _ _

/-- A closed subspace covering the complement gives the same strict quotient. -/
theorem strict (f : BasedMap X Y) (g : BasedMap U V) (b : BasedMap Y V)
    (hb : IsClosedEmbedding b.hom) (hg : IsClosedEmbedding g.hom)
    (pre : ∀ y, b y ∈ range g.hom ↔ y ∈ range f.hom)
    (cov : ∀ v, v ∈ range b.hom ∨ v ∈ range g.hom) :
    ∃ m : BasedMap (quotientSpace f) (quotientSpace g), viaHomeo m ∧
      ∀ y, m (proj f y) = proj g (b y) := by
  let m : quotientSpace f → quotientSpace g := Quot.lift (fun y => proj g (b y))
    (fun x y h => (projEq g _ _).mpr (.inr ⟨(pre x).mpr h.1,(pre y).mpr h.2⟩))
  have base : m (quotientSpace f).point = (quotientSpace g).point :=
    congrArg (proj g) b.point_eq
  have cm : Continuous m := (projQ f).continuous_iff.mpr
    ((projQ g).continuous.comp b.hom.continuous)
  have pin (z : V) (h : z ∈ range g.hom) : proj g z = (quotientSpace g).point :=
    (projEq g _ _).mpr (.inr ⟨h,_,g.point_eq⟩)
  have bij : Function.Bijective m := by
    constructor
    · intro x y
      obtain ⟨x,rfl⟩ := (projQ f).surjective x
      obtain ⟨y,rfl⟩ := (projQ f).surjective y
      intro e
      rcases (projEq g (b x) (b y)).mp e with h|⟨h,k⟩
      · exact congrArg (proj f) (hb.injective h)
      exact (projEq f _ _).mpr (.inr ⟨(pre x).mp h,(pre y).mp k⟩)
    · intro z
      obtain ⟨v,rfl⟩ := (projQ g).surjective z
      rcases cov v with ⟨y,rfl⟩|h
      · exact ⟨proj f y,rfl⟩
      exact ⟨(quotientSpace f).point,base.trans (pin v h).symm⟩
  have cl : IsClosedMap m := by
    intro s hs
    apply (projQ g).isClosed_preimage.mp
    let t := b.hom '' (proj f ⁻¹' s)
    have ht : IsClosed t := hb.isClosedMap _ (hs.preimage (projQ f).continuous)
    have sub : t ⊆ proj g ⁻¹' (m '' s) := by
      rintro _ ⟨y,h,rfl⟩
      exact ⟨proj f y,h,rfl⟩
    have aux (v : V) (h : proj g v ∈ m '' s) : v ∈ t ∨ v ∈ range g.hom := by
      obtain ⟨z,hz,e⟩ := h
      obtain ⟨y,rfl⟩ := (projQ f).surjective z
      rcases (projEq g (b y) v).mp e with rfl|k
      · exact .inl ⟨y,hz,rfl⟩
      exact .inr k.2
    by_cases p : (quotientSpace g).point ∈ m '' s
    · rw [show proj g ⁻¹' (m '' s) = t ∪ range g.hom from
        Set.Subset.antisymm (fun v => aux v) (union_subset sub (fun v hv => by
          change proj g v ∈ m '' s
          rwa [pin v hv]))]
      exact ht.union hg.isClosed_range
    rw [show proj g ⁻¹' (m '' s) = t from Set.Subset.antisymm (fun v hv =>
      (aux v hv).resolve_right fun k => p ((pin v k) ▸ (show proj g v ∈ m '' s from hv))) sub]
    exact ht
  exact ⟨⟨⟨m,cm⟩,base⟩,⟨(Equiv.ofBijective m bij).toHomeomorphOfContinuousClosed cm cl,
    fun _ => rfl⟩,fun _ => rfl⟩

theorem collapsePi (f : BasedMap X Y) (hx : IsCGWH X) (hy : IsCGWH Y)
    (hf : hep f) (n : ℕ) : Function.Bijective (piMap (StableCones.collapse f) n) := by
  obtain ⟨m,h,k,i⟩ := StableCones.comparison f hx hy hf
  have e : m = StableCones.collapse f := by
    apply BasedMap.ext
    intro z
    refine Quot.inductionOn z ?_
    rintro (y|⟨s,x⟩)
    · exact h y
    · exact k s x
  subst m
  exact piMap_bijective_of_basedInverse _ i n

theorem conePi (f : BasedMap X Y) (g : BasedMap U V) (a : BasedMap X U) (b : BasedMap Y V)
    (sq : ∀ x, b (f x) = g (a x))
    (hx : IsCGWH X) (hy : IsCGWH Y) (hu : IsCGWH U) (hv : IsCGWH V)
    (hf : hep f) (hg : hep g)
    (eb : IsClosedEmbedding b.hom) (eg : IsClosedEmbedding g.hom)
    (pre : ∀ y, b y ∈ range g.hom ↔ y ∈ range f.hom)
    (cov : ∀ v, v ∈ range b.hom ∨ v ∈ range g.hom) (n : ℕ) :
    Function.Bijective (piMap (coneMap f g a b sq) n) := by
  obtain ⟨m,hm,act⟩ := strict f g b eb eg pre cov
  have inv : HasBasedInverse m := by
    obtain ⟨j,l,r⟩ := invertibleOfHomeo hm
    refine ⟨j,?_,?_⟩
    · rw [show j.comp m = BasedMap.id _ from BasedMap.ext l]
      exact ContinuousMap.HomotopicRel.refl _
    · rw [show m.comp j = BasedMap.id _ from BasedMap.ext r]
      exact ContinuousMap.HomotopicRel.refl _
  have eq : (StableCones.collapse g).comp (coneMap f g a b sq) =
      m.comp (StableCones.collapse f) := by
    apply BasedMap.ext
    intro z
    refine Quot.inductionOn z ?_
    rintro (y|⟨s,x⟩)
    · exact (act y).symm
    · exact m.point_eq.symm
  have comp {A B C : BasedSpace.{0}} (i : BasedMap A B) (j : BasedMap B C) :
      ⇑(piMap j n) ∘ ⇑(piMap i n) = ⇑(piMap (j.comp i) n) := by
    funext z
    refine Quotient.inductionOn z (fun p => ?_)
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => rfl)
  have bj := (piMap_bijective_of_basedInverse _ inv n).comp (collapsePi f hx hy hf n)
  rw [comp,← eq,← comp] at bj
  have k := collapsePi g hu hv hg n
  exact ⟨Function.Injective.of_comp bj.1,fun y => by
    obtain ⟨x,h⟩ := bj.2 (piMap (StableCones.collapse g) n y)
    exact ⟨x,k.1 h⟩⟩

variable {B : BU} {P Q R S : Base B} {A : Utower} {r : ℕ}

theorem memLevel {u : Over P Q} {m : BasedMap (level P A r) (level Q A r)}
    (hm : Acts u m) (x : Q.X) (y : A.level r) (h : Supports Q A r x y) :
    mk Q A r x y h ∈ range m.hom ↔ y = A.pt r ∨ x ∈ range u.g := by
  constructor
  · rintro ⟨z,e⟩
    change m z = _ at e
    rcases levelCases z with rfl|⟨a,b,k,rfl⟩
    · rw [m.point_eq] at e
      exact .inl (((eq_collapse (infinity Q A r) (.inr ()) (.inl ⟨(x,y),h⟩)).mp e).resolve_left
        (by simp)).2
    obtain ⟨l,act⟩ := hm a b k
    rw [act] at e
    rcases (eq_collapse (infinity Q A r) (.inl ⟨(u.g a,b),l⟩) (.inl ⟨(x,y),h⟩)).mp e with eq|k'
    · exact .inr ⟨a,congrArg (fun z => z.val.1) (Sum.inl.inj eq)⟩
    exact .inl k'.2
  · rintro (e|⟨a,rfl⟩)
    · exact ⟨_,m.point_eq.trans (q_pt (z := .inl ⟨(x,y),h⟩) e).symm⟩
    have k := (supports_iff u a y).mp h
    exact ⟨mk P A r a y k,(hm a y k).choose_spec⟩

def Cover (f : BasedMap X Y) (g : BasedMap U V) (b : BasedMap Y V) : Prop :=
  IsClosedEmbedding b.hom ∧ IsClosedEmbedding g.hom ∧
  (∀ y, b y ∈ range g.hom ↔ y ∈ range f.hom) ∧
  (∀ v, v ∈ range b.hom ∨ v ∈ range g.hom)

theorem coverLevel {u : Over P Q} {v : Over R S} {i : Over Q S}
    (hv : IsClosedEmbedding v.g) (hi : IsClosedEmbedding i.g)
    (pre : ∀ y, i.g y ∈ range v.g ↔ y ∈ range u.g)
    (cov : ∀ z, z ∈ range i.g ∨ z ∈ range v.g)
    {f : BasedMap (level P A r) (level Q A r)}
    {g : BasedMap (level R A r) (level S A r)}
    {b : BasedMap (level Q A r) (level S A r)}
    (hf : Acts u f) (hg : Acts v g) (hb : Acts i b) : Cover f g b := by
  refine ⟨closedLevel hi hb (closedQuotient _ _ _),closedLevel hv hg (closedQuotient _ _ _),?_,?_⟩
  · intro z
    rcases levelCases z with rfl|⟨x,y,h,rfl⟩
    · rw [b.point_eq]
      exact iff_of_true ⟨_,g.point_eq⟩ ⟨_,f.point_eq⟩
    rw [(hb x y h).choose_spec,memLevel hg,memLevel hf,pre]
  · intro z
    rcases levelCases z with rfl|⟨x,y,h,rfl⟩
    · exact .inl ⟨_,b.point_eq⟩
    rw [memLevel hb,memLevel hg]
    exact (cov x).imp Or.inr Or.inr

theorem coverCongr {X' Y' U' V' : BasedSpace.{0}}
    {f : BasedMap X Y} {g : BasedMap U V} {b : BasedMap Y V}
    {f' : BasedMap X' Y'} {g' : BasedMap U' V'} {b' : BasedMap Y' V'}
    (ex : X = X') (ey : Y = Y') (eu : U = U') (ev : V = V')
    (ef : HEq f f') (eg : HEq g g') (eb : HEq b b')
    (h : Cover f' g' b' ∧ hep f' ∧ hep g') : Cover f g b ∧ hep f ∧ hep g := by
  subst X Y U V
  cases ef
  cases eg
  cases eb
  exact h

def LevelHEP (M : Realization B) (u : Over P Q) :=
  ∀ r (m : BasedMap (level P M.A r) (level Q M.A r)), Acts u m → hep m

theorem relativeCover (M : Realization B) (u : Over P Q) (v : Over R S)
    (a : Over P R) (i : Over Q S) (sq : ∀ x, i.g (u.g x) = v.g (a.g x))
    (hv : IsClosedEmbedding v.g) (hi : IsClosedEmbedding i.g)
    (pre : ∀ y, i.g y ∈ range v.g ↔ y ∈ range u.g)
    (cov : ∀ z, z ∈ range i.g ∨ z ∈ range v.g)
    (hu' : LevelHEP M u) (hv' : LevelHEP M v) :
    Nonempty (M.relative u ≅ M.relative v) := by
  have e : M.map u ≫ M.map i = M.map a ≫ M.map v := by
    rw [← M.compose,← M.compose,show u.thenMap i = a.thenMap v from overExt sq]
  have h : (M.map u).hom ≫ (M.map i).hom = (M.map a).hom ≫ (M.map v).hom :=
    congrArg (fun k => k.hom) e
  let c : Triangles.raw (M.map u) ⟶ Triangles.raw (M.map v) :=
    ⟨cofiberMap (M.map a).hom (M.map i).hom h⟩
  have w : convenientStableEquivalence c := by
    apply Ambient.evenStable
    intro r n
    obtain ⟨f,ef,_,af⟩ := M.formula u r
    obtain ⟨g,eg,_,ag⟩ := M.formula v r
    obtain ⟨b,eb,_,ab⟩ := M.formula i r
    obtain ⟨⟨bi,gi,p,k⟩,hf,hg⟩ := coverCongr
      ((M.obj P).stages r).1 ((M.obj Q).stages r).1
      ((M.obj R).stages r).1 ((M.obj S).stages r).1 ef eg eb
      ⟨coverLevel hv hi pre cov af ag ab,hu' r f af,hv' r g ag⟩
    exact conePi _ _ ((M.map a).hom.level (2*r)) _
      (fun x => congrArg (fun t => t.level (2*r) x) h)
      ((M.obj P).E.property _) ((M.obj Q).E.property _)
      ((M.obj R).E.property _) ((M.obj S).E.property _) hf hg bi gi p k n
  have iso : IsIso (L.map c) := convenientStableEquivalence.Q_inverts _ w
  exact ⟨(L.mapIso (Triangles.reflCone (M.map u))).symm ≪≫
    asIso (L.map c) ≪≫ L.mapIso (Triangles.reflCone (M.map v))⟩

/-- A cylinder retraction that preserves the classifying map. -/
structure Retraction (u : Over P Q) where
  time : C(I × Q.X,I)
  move : C(I × Q.X,Q.X)
  preserves : ∀ t x, Q.f (move (t,x)) = Q.f x
  lands : ∀ t x, time (t,x) = 0 ∨ move (t,x) ∈ range u.g
  zero : ∀ x, time (0,x) = 0 ∧ move (0,x) = x
  fixed : ∀ t x, time (t,u.g x) = t ∧ move (t,u.g x) = u.g x

theorem onCylinder {Z : BasedSpace.{0}} (f : BasedMap X Y) (hf : IsClosedEmbedding f.hom)
    (g : BasedMap Y Z) (h : C(I × X,Z)) (e : ∀ x, h (0,x) = g (f x)) :
    ∃ F : I × Y → Z, (∀ y, F (0,y) = g y) ∧ (∀ t x, F (t,f x) = h (t,x)) ∧
      ∀ {W : Type} [TopologicalSpace W] (p : W → I × Y), Continuous p →
        (∀ w, (p w).1 = 0 ∨ (p w).2 ∈ range f.hom) → Continuous (F ∘ p) := by
  classical
  let F : I × Y → Z := fun z =>
    if k : z.2 ∈ range f.hom then h (z.1,k.choose) else g z.2
  have side (t : I) (x : X) : F (t,f x) = h (t,x) := by
    have k : f x ∈ range f.hom := ⟨x,rfl⟩
    exact (dite_eq_left k).trans (congrArg (fun y => h (t,y)) (hf.injective k.choose_spec))
  have bot (y : Y) : F (0,y) = g y := by
    by_cases k : y ∈ range f.hom
    · obtain ⟨x,rfl⟩ := k
      exact (side 0 x).trans (e x)
    exact dite_eq_right k
  refine ⟨F,bot,side,?_⟩
  intro W inst p cp land
  apply continuous_iff_isClosed.mpr
  intro s hs
  let j := Prod.map (id : I → I) f.hom
  have cj : IsClosedEmbedding j := IsClosedEmbedding.id.prodMap hf
  have eq : (F ∘ p) ⁻¹' s =
      ({w | (p w).1 = 0} ∩ (Prod.snd ∘ p) ⁻¹' (g.hom ⁻¹' s)) ∪
      p ⁻¹' (j '' (h ⁻¹' s)) := by
    ext w
    change F (p w) ∈ s ↔ ((p w).1 = 0 ∧ g (p w).2 ∈ s) ∨
      ∃ z, h z ∈ s ∧ j z = p w
    have l := land w
    generalize p w = z at *
    obtain ⟨t,y⟩ := z
    constructor
    · intro hw
      rcases l with e'|⟨x,ex⟩
      · change t = 0 at e'
        subst t
        exact .inl ⟨rfl,bot y ▸ hw⟩
      · change f x = y at ex
        subst y
        exact .inr ⟨(t,x),side t x ▸ hw,rfl⟩
    · rintro (⟨ht,hw⟩|⟨⟨s',x⟩,hw,k⟩)
      · change t = 0 at ht
        subst t
        rwa [bot]
      · rw [← k]
        exact (side s' x).symm ▸ hw
  rw [eq]
  exact ((isClosed_eq cp.fst continuous_const).inter
    ((hs.preimage g.hom.continuous).preimage cp.snd)).union
      ((cj.isClosedMap _ (hs.preimage h.continuous)).preimage cp)

/-- The time coordinate need not descend through the infinity section. Evaluate the
extension on the kified representatives first. It is constant on the entire section. -/
theorem levelHEP (M : Realization B) {u : Over P Q} (hu : IsClosedEmbedding u.g)
    (D : Retraction u) : LevelHEP M u := by
  intro r m hm Z _ g h e pt
  obtain ⟨F,bot,side,cont⟩ := onCylinder m (closedLevel hu hm (closedQuotient _ _ _)) g h e
  have fp (t : I) : F (t,(level Q M.A r).point) = Z.point := by
    rw [← m.point_eq,side,pt]
  obtain ⟨l,lp,act⟩ := liftLevel (P := Q) (Q := Q) (A := M.A) (r := r) (s := r)
    D.move .snd (fun _ => rfl) (by
      intro t x y k
      change Supports Q M.A r (D.move (t,x)) y
      unfold Supports at *
      rwa [D.preserves])
  let time : I × Raw Q M.A r → I := fun z =>
    Sum.elim (fun x => D.time (z.1,x.val.1)) (fun _ => 0) z.2
  have ct : Continuous time := by
    apply Homeomorph.prodSumDistrib.symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨D.time.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd).fst),continuous_const⟩
  let p : I × KSpace (Raw Q M.A r) → I × level Q M.A r :=
    fun z => (time (z.1,outK z.2),l (z.1,q Q M.A r z.2))
  have cq : IsQuotientMap (q Q M.A r) := isQuotientMap_quot_mk
  have cp : Continuous p := (ct.comp (continuous_fst.prodMk (forget.comp continuous_snd))).prodMk
    (l.continuous.comp (continuous_fst.prodMk (cq.continuous.comp continuous_snd)))
  have land : ∀ z, (p z).1 = 0 ∨ (p z).2 ∈ range m.hom := by
    rintro ⟨t,z⟩
    change time (t,outK z) = 0 ∨ l (t,q Q M.A r z) ∈ range m.hom
    revert z
    change ∀ b : Raw Q M.A r, time (t,b) = 0 ∨ l (t,q Q M.A r b) ∈ range m.hom
    rintro (⟨⟨x,y⟩,k⟩|b)
    · change D.time (t,x) = 0 ∨ l (t,mk Q M.A r x y k) ∈ range m.hom
      rw [act,memLevel hm]
      exact (D.lands t x).imp_right Or.inr
    exact .inl rfl
  have pin (t : I) (x : Raw Q M.A r) (k : infinity Q M.A r x) :
      F (p (t,inK x)) = Z.point := by
    change F (time (t,x),l (t,q Q M.A r x)) = _
    rw [q_pt k,lp,fp]
  let H : I × level Q M.A r → Z := fun z => Quot.lift
    (fun x => F (p (z.1,inK x))) (fun x y k =>
      (pin _ x k.1).trans (pin _ y k.2).symm) z.2
  have ch : Continuous H := cq.continuous_lift_prod_right (cont p cp land)
  have val (t : I) (x : Q.X) (y : M.A.level r) (k : Supports Q M.A r x y) :
      H (t,mk Q M.A r x y k) = F (D.time (t,x),l (t,mk Q M.A r x y k)) := rfl
  have stay (t : I) (x : Q.X) (y : M.A.level r) (k : Supports Q M.A r x y)
      (ex : D.move (t,x) = x) : l (t,mk Q M.A r x y k) = mk Q M.A r x y k := by
    rw [act]
    exact congrArg (q Q M.A r) (congrArg Sum.inl (Subtype.ext (Prod.ext ex rfl)))
  refine ⟨⟨H,ch⟩,?_,?_⟩
  · intro z
    rcases levelCases z with rfl|⟨x,y,k,rfl⟩
    · exact (pin 0 (.inr ()) trivial).trans g.point_eq.symm
    change H (0,mk Q M.A r x y k) = _
    rw [val,stay _ _ _ _ (D.zero x).2,(D.zero x).1,bot]
  · intro t z
    rcases levelCases z with rfl|⟨x,y,k,rfl⟩
    · rw [m.point_eq,pt]
      exact pin t (.inr ()) trivial
    change H (t,m _) = _
    obtain ⟨k',eq⟩ := hm x y k
    rw [eq,val,stay _ _ _ _ (D.fixed t x).2,(D.fixed t x).1,← eq,side]

open ThomTowerSpec P202.Topology P202Specs.Topology JointTopology.Homotopy

variable {d : ℕ} [NeZero d]

def coord (x : Disk d) (i : Fin d) : ℝ := 2 * (x i : ℝ) - 1
def rad (x : Disk d) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |coord x i|)

@[fun_prop] theorem radCont : Continuous (rad (d := d)) := by
  unfold rad
  apply Continuous.finset_sup'_apply
  intro i _
  unfold coord
  fun_prop

theorem leRad (x : Disk d) (i : Fin d) : |coord x i| ≤ rad x :=
  Finset.le_sup' (fun j => |coord x j|) (Finset.mem_univ i)

theorem attains (x : Disk d) : ∃ i, rad x = |coord x i| := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => |coord x i|)
  exact ⟨i,e⟩

theorem radOne (x : Disk d) : rad x ≤ 1 := by
  obtain ⟨i,e⟩ := attains x
  rw [e,abs_le]
  unfold coord
  constructor <;> linarith [(x i).2.1,(x i).2.2]

theorem rimRad (x : Disk d) : rim x ↔ rad x = 1 := by
  constructor
  · rintro ⟨i,h⟩
    apply le_antisymm (radOne x)
    apply le_trans _ (leRad x i)
    rcases h with h|h <;> norm_num [coord,h]
  intro e
  obtain ⟨i,k⟩ := attains x
  refine ⟨i,?_⟩
  rw [e] at k
  unfold coord at k
  rcases le_total 0 (2 * (x i : ℝ) - 1) with h|h
  · rw [abs_of_nonneg h] at k
    right
    apply Subtype.ext
    change (x i : ℝ) = 1
    linarith
  rw [abs_of_nonpos h] at k
  left
  apply Subtype.ext
  change (x i : ℝ) = 0
  linarith

def scale (x : Disk d) (c : ℝ) (p : 0 < c) (h : rad x ≤ c) : Disk d :=
  fun i => ⟨(coord x i / c + 1) / 2,by
    obtain ⟨a,b⟩ := abs_le.mp ((leRad x i).trans h)
    have l : -1 ≤ coord x i / c := (le_div_iff₀ p).mpr (by linarith)
    have u : coord x i / c ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
    constructor <;> linarith⟩

theorem scaleCoord (x : Disk d) (c p h) (i : Fin d) :
    coord (scale x c p h) i = coord x i / c := by
  change 2 * ((coord x i / c + 1) / 2) - 1 = _
  ring

theorem scaleRad (x : Disk d) (c p h) : rad (scale x c p h) = rad x / c := by
  apply le_antisymm
  · obtain ⟨i,e⟩ := attains (scale x c p h)
    rw [e,scaleCoord,abs_div,abs_of_pos p]
    exact div_le_div_of_nonneg_right (leRad x i) p.le
  obtain ⟨i,e⟩ := attains x
  have k := leRad (scale x c p h) i
  rw [scaleCoord,abs_div,abs_of_pos p] at k
  exact (congrArg (· / c) e).le.trans k

theorem scaleOne (x : Disk d) (c p h) (e : c = 1) : scale x c p h = x := by
  funext i
  apply Subtype.ext
  change (coord x i / c + 1) / 2 = _
  rw [e]
  unfold coord
  ring

theorem scaleCont {W : Type} [TopologicalSpace W] {x : W → Disk d} {c : W → ℝ}
    (hx : Continuous x) (hc : Continuous c) (p : ∀ z, 0 < c z) (h : ∀ z, rad (x z) ≤ c z) :
    Continuous fun z => scale (x z) (c z) (p z) (h z) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact (((((continuous_const.mul ((continuous_apply i).comp hx).subtype_val).sub
    continuous_const).div hc (fun z => (p z).ne')).add continuous_const).div_const _)

/-- Radially expand the cube, fixing its rim. At time one, every ray beyond
radius 1/4 maps to a single rim point. -/
def stretch (t : I) (x : Disk d) := scale x (max (rad x) (1 - 3 * (t : ℝ) / 4))
  (lt_of_lt_of_le (by linarith [t.2.2]) (le_max_right _ _)) (le_max_left _ _)

/-- The cylinder motion divides centered coordinates by this factor. It fixes
radii below 1/4 and above 1/2, so the stretched classifying map is unchanged. -/
def den (t : I) (s : ℝ) := min 1 (max (1 - (t : ℝ)/2) (max (2*s) (2-4*s)))
theorem denPos (t : I) (s : ℝ) : 0 < den t s :=
  lt_min zero_lt_one (lt_of_lt_of_le (by linarith [t.2.2]) (le_max_left _ _))
theorem denLe (t : I) (s : ℝ) (h : s ≤ 1) : s ≤ den t s := by
  refine le_min h (le_trans ?_ (le_max_right _ _))
  rcases le_total 0 s with k|k
  · exact le_trans (by linarith) (le_max_left _ _)
  exact le_trans (by linarith) (le_max_right _ _)

def push (t : I) (x : Disk d) := scale x (den t (rad x)) (denPos _ _) (denLe _ _ (radOne x))
def delay (t : I) (s : ℝ) : I := ⟨max 0 ((t : ℝ) - 6 * max 0 (1/2-s)),
  le_max_left _ _, max_le zero_le_one (by linarith [t.2.2,le_max_left (0:ℝ) (1/2-s)])⟩

theorem pushFixed (t : I) (x : Disk d) (h : 1/2 ≤ rad x) : push t x = x :=
  scaleOne _ _ _ _ (min_eq_left ((show 1 ≤ 2 * rad x by linarith).trans
    ((le_max_left _ _).trans (le_max_right _ _))))

theorem delayFixed (t : I) (s : ℝ) (h : 1/2 ≤ s) : delay t s = t := by
  apply Subtype.ext
  simp only [mul_zero,sub_zero,delay,max_eq_left (sub_nonpos.mpr h),max_eq_right t.2.1]

theorem pushLand (t : I) (x : Disk d) :
    delay t (rad x) = 0 ∨ 1/2 ≤ rad (push t x) := by
  by_cases k : (t : ℝ) ≤ 6 * max 0 (1/2-rad x)
  · left
    exact Subtype.ext (max_eq_left (sub_nonpos.mpr k))
  right
  have g := le_max_right (0:ℝ) (1/2-rad x)
  unfold push
  rw [scaleRad,le_div_iff₀ (denPos _ _)]
  have l : den t (rad x) ≤ 2 * rad x :=
    (min_le_right _ _).trans (max_le (by linarith [t.2.1])
      (max_le le_rfl (by linarith [t.2.2])))
  linarith

theorem pushInner (t : I) (x : Disk d) (h : rad x ≤ 1/2) : rad (push t x) ≤ 1/2 := by
  unfold push
  rw [scaleRad,div_le_iff₀ (denPos _ _)]
  have l : 2 * rad x ≤ den t (rad x) := le_min (by linarith)
    ((le_max_left _ _).trans (le_max_right _ _))
  linarith

theorem stretchPush (t : I) (x : Disk d) : stretch 1 (push t x) = stretch 1 x := by
  by_cases k : rad x ≤ 1/4
  · rw [show push t x = x from scaleOne _ _ _ _ (min_eq_left
      ((show 1 ≤ 2-4*rad x by linarith).trans ((le_max_right _ _).trans (le_max_right _ _))))]
  have a : 1 - 3 * ((1 : I) : ℝ) / 4 ≤ rad x := by norm_num; linarith
  have b : 1 - 3 * ((1 : I) : ℝ) / 4 ≤ rad (push t x) := by
    unfold push
    rw [scaleRad,le_div_iff₀ (denPos _ _)]
    norm_num
    linarith [show den t (rad x) ≤ 1 from min_le_left _ _]
  funext i
  suffices coord (stretch 1 (push t x)) i = coord (stretch 1 x) i by
    unfold coord at this
    exact Subtype.ext (by linarith)
  unfold stretch
  rw [scaleCoord,scaleCoord,max_eq_left a,max_eq_left b]
  unfold push
  rw [scaleCoord,scaleRad,div_div_div_cancel_right₀ (denPos _ _).ne']

theorem stretchZero (x : Disk d) : stretch 0 x = x :=
  scaleOne _ _ _ _ (by simpa using max_eq_right (radOne x))

theorem stretchRim (t : I) (x : Disk d) (h : rim x) : stretch t x = x :=
  scaleOne _ _ _ _ (by rw [(rimRad x).mp h]; exact max_eq_left (by linarith [t.2.1]))

theorem stretchOuter (t : I) (x : Disk d) (h : 1/2 ≤ rad x) :
    1/2 ≤ rad (stretch t x) := by
  unfold stretch
  rw [scaleRad,le_div_iff₀ (by apply lt_of_lt_of_le _ (le_max_left _ _); linarith)]
  have k : max (rad x) (1 - 3 * (t : ℝ) / 4) ≤ 1 :=
    max_le (radOne x) (by linarith [t.2.1])
  linarith

theorem stretchEnd (x : Disk d) (h : 1/2 ≤ rad x) : rim (stretch 1 x) := by
  rw [rimRad]
  unfold stretch
  rw [scaleRad,max_eq_left (by norm_num; linarith : 1 - 3 * ((1:I):ℝ) / 4 ≤ rad x)]
  exact div_self (by linarith)

theorem pushZero (x : Disk d) : push 0 x = x :=
  scaleOne _ _ _ _ (min_eq_left ((show 1 ≤ 1 - ((0:I):ℝ)/2 by norm_num).trans (le_max_left _ _)))

theorem delayZero (s : ℝ) : delay 0 s = 0 := by
  apply Subtype.ext
  change max 0 (0 - 6 * max 0 (1/2-s)) = (0:ℝ)
  exact max_eq_left (by linarith [le_max_left (0:ℝ) (1/2-s)])

theorem stretchCont : Continuous (fun z : I × Disk d => stretch z.1 z.2) := by
  unfold stretch
  apply scaleCont continuous_snd
  fun_prop

theorem pushCont : Continuous (fun z : I × Disk d => push z.1 z.2) := by
  unfold push
  apply scaleCont continuous_snd
  unfold den
  fun_prop

theorem delayCont : Continuous (fun z : I × ℝ => delay z.1 z.2) := by
  unfold delay
  fun_prop

section General
variable {D E F : Type} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace F]

theorem descend (a : C(D,E)) (ha : IsQuotientMap a) (g : C(I × D,F))
    (k : ∀ t x y, a x = a y → g (t,x) = g (t,y)) :
    ∃ G : C(I × E,F), ∀ t x, G (t,a x) = g (t,x) := by
  choose s hs using ha.surjective
  let G : I × E → F := fun z => g (z.1,s z.2)
  have eq (t x) : G (t,a x) = g (t,x) := k t _ _ (hs _)
  have c : Continuous G := by
    apply ha.continuous_lift_prod_right
    simp only [eq]
    exact g.continuous
  exact ⟨⟨G,c⟩,eq⟩

theorem weakSection (i : C(D,E)) (hi : IsEmbedding i) (H : C(I × E,E))
    (z : ∀ x, H (0,x) = x) (l : ∀ x, H (1,x) ∈ range i)
    (f : ∀ x, H (1,i x) = i x) : HPi.Spec.weakEquivalence i := by
  choose r hr using l
  have cr : Continuous r := hi.continuous_iff.mpr (by
    rw [show i ∘ r = fun x => H (1,x) from funext hr]
    exact H.continuous.comp (continuous_const.prodMk continuous_id))
  let j : C(E,D) := ⟨r,cr⟩
  have left (x : D) : j (i x) = x := hi.injective ((hr _).trans (f x))
  have w := weakHomotopyEquivalence_of_deformation j i left ⟨H,z,fun x => (hr x).symm⟩
  apply weakHomotopyEquivalence_of_comp i j w
  rw [show j.comp i = ContinuousMap.id D from ContinuousMap.ext left]
  exact homeomorph_weakHomotopyEquivalence (Homeomorph.refl D)

variable [T2Space D] [T2Space E]

abbrev inc (f : C(E,B.Space)) (s : Set E) :
    Over (⟨s,f.comp ⟨Subtype.val,continuous_subtype_val⟩⟩ : Base B) (⟨E,f⟩ : Base B) :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩

theorem incMem (f : C(E,B.Space)) (s : Set E) (x : E) :
    x ∈ range (inc f s).g ↔ x ∈ s :=
  ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

/-- Change the classifying map by a homotopy and enlarge the subspace by a
deformation retract. Invariance applies to the inclusion into the enlarged subspace. -/
theorem enlarge (M : Realization B) (w : M.Invariance) (u : Over P R)
    (hu : IsClosedEmbedding u.g) (f : C(R.X,B.Space)) (hf : R.f.Homotopic f)
    (s : Set R.X) (sub : ∀ x, u.g x ∈ s) (H : C(I × R.X,R.X))
    (z : ∀ x, H (0,x) = x) (l : ∀ x ∈ s, H (1,x) ∈ range u.g)
    (fixed : ∀ x, H (1,u.g x) = u.g x) (stay : ∀ t x, x ∈ s → H (t,x) ∈ s) :
    Nonempty (M.relative u ≅ M.relative (inc f s)) := by
  let j : C(P.X,s) := ⟨fun x => ⟨u.g x,sub x⟩,u.g.continuous.subtype_mk _⟩
  have ej : IsEmbedding j := IsEmbedding.of_comp j.continuous continuous_subtype_val hu.isEmbedding
  let K : C(I × s,s) := ⟨fun p => ⟨H (p.1,p.2.val),stay _ _ p.2.property⟩,
    (H.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _⟩
  have weak := weakSection j ej K (fun x => Subtype.ext (z _)) (fun x => by
    obtain ⟨y,e⟩ := l _ x.property
    exact ⟨y,Subtype.ext e⟩) (fun x => Subtype.ext (fixed x))
  let v (g : C(R.X,B.Space)) : Over (⟨P.X,g.comp u.g⟩ : Base B) (⟨R.X,g⟩ : Base B) :=
    ⟨u.g,fun _ => rfl⟩
  have first : Nonempty (M.relative u ≅ M.relative (v R.f)) :=
    relativeSquare M w u (v R.f) ⟨.id _,u.over⟩ ⟨.id _,fun _ => rfl⟩
      (homeomorph_weakHomotopyEquivalence (Homeomorph.refl _))
      (homeomorph_weakHomotopyEquivalence (Homeomorph.refl _)) (fun _ => rfl)
  have last := relativeSquare M w (v f) (inc f s) ⟨j,fun _ => rfl⟩ ⟨.id _,fun _ => rfl⟩
    weak (homeomorph_weakHomotopyEquivalence (Homeomorph.refl _)) (fun _ => rfl)
  exact ⟨first.some ≪≫ (relativeHomotopy M w u.g R.f f hf).some ≪≫ last.some⟩

end General

abbrev Inner (d : ℕ) [NeZero d] (Q : Base B) :=
  {z : Disk d × Q.X // rad z.1 ≤ 1/2}
abbrev face (d : ℕ) [NeZero d] (Q : Base B) : Set (Inner d Q) :=
  {z | 1/2 ≤ rad z.val.1}

def centerMap (g : C(Disk d × Q.X,B.Space)) : C(Inner d Q,B.Space) :=
  ⟨fun z => g (stretch 1 z.val.1,z.val.2),g.continuous.comp
    ((stretchCont.comp (continuous_const.prodMk continuous_subtype_val.fst)).prodMk
      continuous_subtype_val.snd)⟩

def innerRet (g : C(Disk d × Q.X,B.Space)) :
    Retraction (inc (centerMap (Q := Q) g) (face d Q)) where
  time := ⟨fun z => delay z.1 (rad z.2.val.1),delayCont.comp
    (continuous_fst.prodMk (radCont.comp continuous_snd.subtype_val.fst))⟩
  move := ⟨fun z => ⟨(push z.1 z.2.val.1,z.2.val.2),pushInner _ _ z.2.property⟩,
    ((pushCont.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)).prodMk
      continuous_snd.subtype_val.snd).subtype_mk _⟩
  preserves := fun t x => congrArg (fun y => g (y,x.val.2)) (stretchPush t x.val.1)
  lands := fun t x => (pushLand t x.val.1).imp_right fun h =>
    (incMem _ _ _).mpr h
  zero := fun x => ⟨delayZero _,Subtype.ext (Prod.ext (pushZero x.val.1) rfl)⟩
  fixed := fun t x => ⟨delayFixed t _ x.property,
    Subtype.ext (Prod.ext (pushFixed t _ x.property) rfl)⟩

theorem innerClosed (a : C(Disk d × Q.X,R.X)) (ha : IsQuotientMap a)
    (hi : ∀ z w, ¬rim z.1 → a z = a w → z = w) :
    IsClosedEmbedding (fun z : Inner d Q => a z.val) := by
  have uniq (z : Inner d Q) (y) (e : a z.val = a y) : z.val = y :=
    hi _ _ (by rw [rimRad]; linarith [z.property]) e
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (a.continuous.comp continuous_subtype_val) (fun x y e => Subtype.ext (uniq x y.val e))
  intro s hs
  apply ha.isClosed_preimage.mp
  rw [show a ⁻¹' ((a ∘ Subtype.val) '' s) = Subtype.val '' s from by
    ext y
    exact ⟨by rintro ⟨z,h,e⟩; exact ⟨z,h,uniq z y e⟩,
      by rintro ⟨z,h,rfl⟩; exact ⟨z,h,rfl⟩⟩]
  exact (isClosed_le (radCont.comp continuous_fst) continuous_const).isClosedMap_subtype_val _ hs

/-- Compare an arbitrary attachment with the inner cube relative to its face.
The outer collar retracts onto the image of the rim. Its intersection with
the inner cube is the face, and both inclusions have retractions over BU. -/
theorem attachment (M : Realization B) (w : M.Invariance) (u : Over P R)
    (hu : IsClosedEmbedding u.g) (Q : Base B) (a : C(Disk d × Q.X,R.X))
    (ha : IsQuotientMap a) (hb : ∀ z, a z ∈ range u.g ↔ rim z.1)
    (hi : ∀ z w, ¬rim z.1 → a z = a w → z = w) :
    Nonempty (M.relative u ≅ M.relative (inc (centerMap (Q := Q) (R.f.comp a)) (face d Q))) := by
  have fiber (x y) (e : a x = a y) : x = y ∨ rim x.1 ∧ rim y.1 := by
    by_cases h : rim x.1
    · exact .inr ⟨h,(hb y).mp (e ▸ (hb x).mpr h)⟩
    exact .inl (hi _ _ h e)
  have high (x : Disk d) (k : rim x) : 1/2 ≤ rad x := by rw [(rimRad x).mp k]; norm_num
  let s : Set R.X := a '' {z | 1/2 ≤ rad z.1}
  have mem (x) : a x ∈ s ↔ 1/2 ≤ rad x.1 := by
    constructor
    · rintro ⟨y,h,e⟩
      rcases fiber y x e with rfl|k
      · exact h
      exact high _ k.2
    exact fun h => ⟨x,h,rfl⟩
  have cs : IsClosed s := by
    apply ha.isClosed_preimage.mp
    rw [show a ⁻¹' s = {x | 1/2 ≤ rad x.1} from Set.ext mem]
    exact isClosed_le continuous_const (radCont.comp continuous_fst)
  have sub (x) : u.g x ∈ s := by
    obtain ⟨y,e⟩ := ha.surjective (u.g x)
    rw [← e,mem]
    exact high _ ((hb y).mp ⟨x,e.symm⟩)
  obtain ⟨H,hH⟩ := descend a ha
    ⟨fun z => a (stretch z.1 z.2.1,z.2.2),a.continuous.comp
      ((stretchCont.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)⟩
    (by
      intro t x y e
      rcases fiber x y e with rfl|k
      · rfl
      change a (stretch t x.1,x.2) = a (stretch t y.1,y.2)
      rw [stretchRim _ _ k.1,stretchRim _ _ k.2]
      exact e)
  have he (t x) : H (t,a x) = a (stretch t x.1,x.2) := hH t x
  have hz (x) : H (0,x) = x := by
    obtain ⟨x,rfl⟩ := ha.surjective x
    rw [he,stretchZero]
  let f : C(R.X,B.Space) := ⟨fun x => R.f (H (1,x)),R.f.continuous.comp
    (H.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hf : R.f.Homotopic f :=
    ⟨⟨R.f.comp H,fun x => congrArg R.f (hz x),fun _ => rfl⟩⟩
  have bigger := enlarge M w u hu f hf s sub H hz (by
    intro x h
    obtain ⟨x,rfl⟩ := ha.surjective x
    rw [he,hb]
    exact stretchEnd _ ((mem x).mp h)) (by
    intro x
    obtain ⟨y,e⟩ := ha.surjective (u.g x)
    rw [← e,he,stretchRim _ _ ((hb y).mp ⟨x,e.symm⟩)]) (by
    intro t x h
    obtain ⟨x,rfl⟩ := ha.surjective x
    rw [he,mem]
    exact stretchOuter _ _ ((mem x).mp h))
  obtain ⟨G,hG⟩ := descend a ha
    ⟨fun z => a (push z.1 z.2.1,z.2.2),a.continuous.comp
      ((pushCont.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)⟩
    (by
      intro t x y e
      rcases fiber x y e with rfl|k
      · rfl
      change a (push t x.1,x.2) = a (push t y.1,y.2)
      rw [pushFixed _ _ (high _ k.1),pushFixed _ _ (high _ k.2)]
      exact e)
  obtain ⟨T,hT⟩ := descend a ha
    ⟨fun z => delay z.1 (rad z.2.1),delayCont.comp
      (continuous_fst.prodMk (radCont.comp continuous_snd.fst))⟩
    (by
      intro t x y e
      rcases fiber x y e with rfl|k
      · rfl
      change delay t (rad x.1) = delay t (rad y.1)
      rw [delayFixed _ _ (high _ k.1),delayFixed _ _ (high _ k.2)])
  have ge (t x) : G (t,a x) = a (push t x.1,x.2) := hG t x
  have te (t x) : T (t,a x) = delay t (rad x.1) := hT t x
  have D : Nonempty (Retraction (inc f s)) := by
    refine ⟨⟨T,G,?_,?_,?_,?_⟩⟩
    · intro t x
      change R.f (H (1,G (t,x))) = R.f (H (1,x))
      obtain ⟨x,rfl⟩ := ha.surjective x
      rw [ge,he,he,stretchPush]
    · intro t x
      change T (t,x) = 0 ∨ G (t,x) ∈ range (inc f s).g
      obtain ⟨x,rfl⟩ := ha.surjective x
      rw [te,ge,incMem,mem]
      exact pushLand _ _
    · intro x
      change T (0,x) = 0 ∧ G (0,x) = x
      obtain ⟨x,rfl⟩ := ha.surjective x
      rw [te,ge,delayZero,pushZero]
      exact ⟨rfl,rfl⟩
    · intro t x
      change T (t,x.val) = t ∧ G (t,x.val) = x.val
      obtain ⟨y,k,e⟩ := x.property
      rw [← e,te,ge,delayFixed _ _ k,pushFixed _ _ k]
      exact ⟨rfl,rfl⟩

  let c := centerMap (Q := Q) (R.f.comp a)
  have eq (x : Inner d Q) : f (a x.val) = c x := congrArg R.f (he 1 x.val)
  let b : Over (⟨Inner d Q,c⟩ : Base B) (⟨R.X,f⟩ : Base B) :=
    ⟨⟨fun x => a x.val,a.continuous.comp continuous_subtype_val⟩,eq⟩
  let j : Over (⟨face d Q,c.comp ⟨Subtype.val,continuous_subtype_val⟩⟩ : Base B)
      (⟨s,f.comp ⟨Subtype.val,continuous_subtype_val⟩⟩ : Base B) :=
    ⟨⟨fun x => ⟨a x.val.val,(mem _).mpr x.property⟩,
      (a.continuous.comp continuous_subtype_val.subtype_val).subtype_mk _⟩,fun x => eq x.val⟩
  have cv : IsClosedEmbedding (inc f s).g := cs.isClosedEmbedding_subtypeVal
  have cu : IsClosedEmbedding (inc c (face d Q)).g :=
    (isClosed_le continuous_const (radCont.comp continuous_subtype_val.fst)).isClosedEmbedding_subtypeVal
  have iso := relativeCover M (inc c (face d Q)) (inc f s) j b (fun _ => rfl)
    cv (innerClosed (Q := Q) (R := R) a ha hi) (by
      intro y
      rw [incMem,incMem]
      exact mem y.val) (by
      intro z
      obtain ⟨x,rfl⟩ := ha.surjective z
      rcases le_total (rad x.1) (1/2) with h|h
      · exact .inl ⟨⟨x,h⟩,rfl⟩
      exact .inr ((incMem _ _ _).mpr ((mem _).mpr h)))
    (levelHEP M cu (innerRet (Q := Q) _)) (levelHEP M cv D.some)
  exact ⟨bigger.some ≪≫ iso.some.symm⟩

end IndexGeometry.TOP05.ThomFunctor.Excision

namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec ThomTowerSpec Excision

/-- Apply the comparison to the attachment and to the identity quotient.
Their inner cubes have definitionally equal classifying maps. -/
theorem excision {B : BU} (M : Realization B) (w : M.Invariance) : M.Excision := by
  apply excisionOfSuccessor M
  intro P R u hu d Q a ha hb hi
  have left := attachment M w u hu Q a ha hb hi
  let f := R.f.comp a
  have cl : IsClosed {z : Disk (d+1) × Q.X | rim z.1} := by
    simp only [rimRad]
    exact isClosed_eq (radCont.comp continuous_fst) continuous_const
  have right := attachment (d := d+1) M w (edge (d+1) Q f) cl.isClosedEmbedding_subtypeVal Q
    (.id _) IsQuotientMap.id (fun z => incMem f {x | rim x.1} z) (fun _ _ _ e => e)
  exact ⟨left.some ≪≫ right.some.symm⟩

end IndexGeometry.TOP05.ThomFunctor

