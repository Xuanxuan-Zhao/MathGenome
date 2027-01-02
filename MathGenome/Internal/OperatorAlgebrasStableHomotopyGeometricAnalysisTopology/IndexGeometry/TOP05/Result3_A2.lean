import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingExact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealPencil

noncomputable section
namespace IndexGeometry.TOP05.Balanced
open RealSpec RealGluingSpec RealPencilSpec RealGluing RealGluing.Sequence
open BalancedSpec JointGeometry.Spectra.Specs
open scoped TensorProduct OnePoint
universe u
set_option maxHeartbeats 800000

section
variable {P W Y T R : Pointed.{u}}
  [CompactSpace P.base] [T2Space P.base] [CompactSpace W.base] [T2Space W.base]
  [CompactSpace Y.base] [T2Space Y.base] [CompactSpace T.base] [T2Space T.base]
  [CompactSpace R.base] [T2Space R.base]

def res (i : Arrow P W) := (induces i).choose

lemma val_res (i : Arrow P W) (x : reduced W) :
    (res i x).val = pullKR i.toMap x.val :=
  induced_val (induces i).choose_spec x

lemma res_comp (i : Arrow P W) (j : Arrow W Y) (k : Arrow P Y)
    (e : ∀ x, j.f (i.f x) = k.f x) (z : reduced Y) :
    res i (res j z) = res k z := by
  apply Subtype.ext
  rw [val_res,val_res,val_res,pull_comp i.toMap j.toMap k.toMap e]

lemma res_id (j : Arrow P W) (i : Arrow W T) (r : Arrow T P)
    (h : ∀ x, r.f (i.f (j.f x)) = x) (z : reduced P) :
    res j (res i (res r z)) = z := by
  let k : Map P.action P.action := ⟨ContinuousMap.id _,fun _ => rfl⟩
  apply Subtype.ext
  rw [val_res,val_res,val_res,pull_comp i.toMap r.toMap (Descent.compose r.toMap i.toMap)
    (fun _ => rfl),pull_comp j.toMap _ k h]
  obtain ⟨E,n,he⟩ := normal z.val
  rw [he,map_sub,pulls,pulls]
  rfl

/-- Extend the vertical restriction by projection. The difference factors through Y. -/
lemma split_onto (j : Arrow P W) (q : Arrow W Y) (i : Arrow W T)
    (r : Arrow T P) (f : Arrow T Y) (h : Cofiber j q)
    (hr : ∀ x, r.f (i.f (j.f x)) = x) (hf : ∀ x, f.f (i.f x) = q.f x) :
    Function.Surjective (res i) := by
  intro z
  let a := res r (res j z)
  have hz : res j (z - res i a) = 0 := by
    rw [map_sub,show res j (res i a) = res j z from res_id j i r hr _,sub_self]
  obtain ⟨y,hy⟩ := (h.absolute (induces j).choose_spec (induces q).choose_spec _).mp hz
  refine ⟨res f y + a,?_⟩
  change res q y = z - res i a at hy
  rw [map_add,res_comp i f q hf,hy,sub_add_cancel]

/-- The same splitting on fixed suspensions kills the preceding boundary. -/
lemma smash_inj (j : Arrow P W) (q : Arrow W Y) (i : Arrow W T)
    (r : Arrow T P) (f : Arrow T Y) (c : Arrow T R)
    (h : Cofiber j q) (hc : Cofiber i c)
    (hr : ∀ x, r.f (i.f (j.f x)) = x) (hf : ∀ x, f.f (i.f x) = q.f x) :
    Function.Injective (res c) := by
  let : CompactSpace (susp P).base := compactSusp _
  let : T2Space (susp P).base := hausSusp _
  let : CompactSpace (susp W).base := compactSusp _
  let : T2Space (susp W).base := hausSusp _
  let : CompactSpace (susp Y).base := compactSusp _
  let : T2Space (susp Y).base := hausSusp _
  let : CompactSpace (susp T).base := compactSusp _
  let : T2Space (susp T).base := hausSusp _
  have sur := split_onto (lift j) (lift q) (lift i) (lift r) (lift f) h.suspend
    (by intro x; obtain ⟨a,b,rfl⟩ := smash_cases x
        rw [lifted j,lifted i,lifted r,hr])
    (by intro x; obtain ⟨a,b,rfl⟩ := smash_cases x
        rw [lifted i,lifted f,lifted q,hf])
  obtain ⟨d,hd⟩ := hc.boundary loop
  intro x y he
  have hz : res c (x-y) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨z,hz'⟩ := (hc.relative loop (induces c).choose_spec _).mp hz
  exact sub_eq_zero.mp (((hd z _).mpr hz').symm.trans ((hd z _).mpr
    ((hc.range (induces (lift i)).choose_spec).mpr (sur z))))
end

def vertical : Pointed.{u} where
  base := based (ULift.{u} S) (ULift.up ∞)
  action := ⟨fun x => ULift.up (balancedSphere.action.act x.down),
    continuous_uliftUp.comp (balancedSphere.action.cont.comp continuous_uliftDown),
    fun x => congrArg ULift.up (balancedSphere.action.square x.down)⟩
  fixed := rfl

instance : CompactSpace vertical.{u}.base := inferInstanceAs (CompactSpace (ULift.{u} S))
instance : T2Space vertical.{u}.base := inferInstanceAs (T2Space (ULift.{u} S))

variable (Y : Pointed.{u})

def cart : Pointed.{u} :=
  ⟨based (Y.base × S) (Y.base.point,∞),prod Y.action,Prod.ext Y.fixed rfl⟩

abbrev axes : Set (Y.base × S) := {p | p.1 = Y.base.point ∨ p.2 = ∞}

def joined : Pointed.{u} where
  base := based (axes Y) ⟨(Y.base.point,∞),Or.inl rfl⟩
  action := by
    have h : Set.MapsTo (prod Y.action).act (axes Y) (axes Y) :=
      fun _ e => e.imp (fun a => (congrArg Y.action.act a).trans Y.fixed)
        (fun a => (congrArg balancedSphere.action.act a).trans balancedSphere.fixed)
    exact ⟨Set.MapsTo.restrict _ _ _ h,
      ((prod Y.action).cont.comp continuous_subtype_val).subtype_mk _,
      fun x => Subtype.ext ((prod Y.action).square _)⟩
  fixed := Subtype.ext (Prod.ext Y.fixed rfl)

def inc : Arrow (joined Y) (cart Y) :=
  ⟨⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩,rfl⟩

def north : Arrow vertical (joined Y) :=
  ⟨⟨⟨fun z => ⟨(Y.base.point,z.down),Or.inl rfl⟩,
    (continuous_const.prodMk continuous_uliftDown).subtype_mk _⟩,
    fun _ => Subtype.ext (Prod.ext Y.fixed.symm rfl)⟩,rfl⟩

def east : Arrow Y (joined Y) :=
  ⟨⟨⟨fun y => ⟨(y,∞),Or.inr rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩,fun _ => rfl⟩,rfl⟩

def first : Arrow (cart Y) Y := ⟨RealPencil.projection Y.action,rfl⟩
def second : Arrow (cart Y) vertical :=
  ⟨⟨⟨fun x => ULift.up x.2,continuous_uliftUp.comp continuous_snd⟩,fun _ => rfl⟩,rfl⟩

def project : Arrow (joined Y) Y :=
  ⟨⟨⟨fun x => x.val.1,continuous_fst.comp continuous_subtype_val⟩,fun _ => rfl⟩,rfl⟩

def crush : Arrow (cart Y) (smash Y) := ⟨collapseSphere Y,rfl⟩

lemma axes_cofiber : Cofiber (north Y) (project Y) where
  inj := fun _ _ e => congrArg (fun p : axes Y => ULift.up p.val.2) e
  onto := fun y => ⟨(east Y).f y,rfl⟩
  fiber := by
    intro p
    constructor
    · intro h
      exact ⟨ULift.up p.val.2,Subtype.ext (Prod.ext h.symm rfl)⟩
    · rintro ⟨z,rfl⟩
      rfl
  sep := by
    intro x y e
    change x.val.1 = y.val.1 at e
    rcases x.property with h|h
    · exact Or.inr h
    rcases y.property with k|k
    · exact Or.inr (e.trans k)
    exact Or.inl (Subtype.ext (Prod.ext e (h.trans k.symm)))

lemma zero_of_axes (x : Y.base × S) (hx : x ∈ axes Y) :
    (crush Y).f x = (smash Y).base.point :=
  Quot.sound (r := collapseRel (· ∈ axes Y)) (a := x)
    (b := (Y.base.point,∞)) ⟨hx,Or.inl rfl⟩

lemma prod_cofiber : Cofiber (inc Y) (crush Y) where
  inj := Subtype.val_injective
  onto := by rintro ⟨p⟩; exact ⟨p,rfl⟩
  fiber := by
    intro x
    constructor
    · intro e
      refine ⟨⟨x,?_⟩,rfl⟩
      rcases quot_sep (A := axes Y) (x := x) (y := (Y.base.point,∞)) e with a|a
      · exact Or.inl (congrArg Prod.fst a)
      exact a.1
    · rintro ⟨p,rfl⟩
      exact zero_of_axes Y _ p.property
  sep := fun x y e => (quot_sep (A := axes Y) (x := x) (y := y) e).imp_right
    (fun h => zero_of_axes Y x h.1)

variable [CompactSpace Y.base] [T2Space Y.base]
omit [CompactSpace Y.base] in
lemma closed_axes : IsClosed (axes Y) :=
  (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)

instance : CompactSpace (cart Y).base := inferInstanceAs (CompactSpace (Y.base × S))
instance : T2Space (cart Y).base := inferInstanceAs (T2Space (Y.base × S))
instance : CompactSpace (joined Y).base := isCompact_iff_compactSpace.mp (closed_axes Y).isCompact
instance : T2Space (joined Y).base := inferInstanceAs (T2Space (axes Y))
instance : CompactSpace (smash Y).base :=
  inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ axes Y))))
instance : T2Space (smash Y).base := Gluing.hausdorffQuot (A := axes Y) (closed_axes Y)

def horiz : Map Y.action (prod Y.action) :=
  ⟨⟨fun y => (y,∞),continuous_id.prodMk continuous_const⟩,fun _ => rfl⟩

def center : Map Y.action Y.action :=
  ⟨ContinuousMap.const _ Y.base.point,fun _ => Y.fixed.symm⟩

def along {X : Type u} [TopologicalSpace X] {t : Action X} (f : Map t t) :
    Map (prod t) (prod t) :=
  ⟨⟨Prod.map f.f id,f.f.continuous.prodMap continuous_id⟩,fun p => Prod.ext (f.eqv p.1) rfl⟩

lemma pull_id {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {t : Action X} (z : KR0 t) :
    pullKR (show Map t t from ⟨ContinuousMap.id X,fun _ => rfl⟩) z = z := by
  obtain ⟨E,n,rfl⟩ := normal z
  rw [map_sub,pulls,pulls]
  rfl

lemma pull_inj :
    Function.Injective (fun z : reduced (smash Y) => pullKR (collapseSphere Y) z.val) := by
  intro x y e
  apply smash_inj (north Y) (project Y) (inc Y) (second Y) (first Y) (crush Y)
    (axes_cofiber Y) (prod_cofiber Y) (fun _ => rfl) (fun _ => rfl)
  apply Subtype.ext
  rw [val_res,val_res]
  exact e

/-- Test the vertical axis by first projecting the product onto that axis. -/
lemma kernel (x : KR0 (prod Y.action)) :
    (∃ z : reduced (smash Y), pullKR (collapseSphere Y) z.val = x) ↔
      pullKR (horiz Y) x = 0 ∧ pullKR (along (center Y)) x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    constructor
    · rw [pull_comp (horiz Y) (collapseSphere Y) (Descent.compose (collapseSphere Y) (horiz Y)) (fun _ => rfl)]
      exact pull_const _ (fun y => zero_of_axes Y (y,∞) (Or.inr rfl)) z
    · rw [pull_comp (along (center Y)) (collapseSphere Y) (Descent.compose (collapseSphere Y) (along (center Y))) (fun _ => rfl)]
      exact pull_const _ (fun p => zero_of_axes Y (Y.base.point,p.2) (Or.inl rfl)) z
  rintro ⟨hx,hy⟩
  have hz : rankAt (prod Y.action) (Y.base.point,∞) x = 0 := by
    have hh := congrArg (rankAt Y.action Y.base.point) hx
    obtain ⟨E,n,rfl⟩ := normal x
    rw [map_sub,pulls,pulls,map_sub,rank_of,rank_of,map_zero] at hh
    rw [map_sub,rank_of,rank_of]
    exact hh
  let z : reduced (cart Y) := ⟨x,hz⟩
  have hj : res (north Y) (res (inc Y) z) = 0 := by
    let v := res (north Y) (res (inc Y) z)
    have hv : res (second Y) v = 0 := by
      apply Subtype.ext
      unfold v
      rw [val_res,val_res,val_res,pull_comp (north Y).toMap (inc Y).toMap
        (Descent.compose (inc Y).toMap (north Y).toMap) (fun _ => rfl),pull_comp (second Y).toMap (Descent.compose (inc Y).toMap (north Y).toMap)
          (along (center Y)) (fun _ => rfl)]
      exact hy
    change v = 0
    rw [← res_id (north Y) (inc Y) (second Y) (fun _ => rfl) v,hv,map_zero,map_zero]
  obtain ⟨a,ha⟩ := ((axes_cofiber Y).absolute (induces (north Y)).choose_spec
    (induces (project Y)).choose_spec _).mp hj
  change res (project Y) a = res (inc Y) z at ha
  have h0 : a = 0 := by
    have h := congrArg (res (east Y)) ha
    rw [← res_comp (inc Y) (first Y) (project Y) (fun _ => rfl),
      res_id (east Y) (inc Y) (first Y) (fun _ => rfl)] at h
    rw [h]
    apply Subtype.ext
    rw [val_res,val_res,pull_comp (east Y).toMap (inc Y).toMap (horiz Y) (fun _ => rfl)]
    exact hx
  rw [h0,map_zero] at ha
  obtain ⟨w,hw⟩ := ((prod_cofiber Y).absolute (induces (inc Y)).choose_spec
    (induces (crush Y)).choose_spec _).mp ha.symm
  exact ⟨w,(val_res (crush Y) w).symm.trans (congrArg Subtype.val hw)⟩

section
variable {X : Type u} [TopologicalSpace X] {t : Action X}
open scoped ComplexConjugate

lemma tensor_cast (E : RealBundle t) (L : RealBundle balancedSphere.action)
    (x y : X) (h : y = t.act x) (z : S) (v : E.F x ⊗[ℂ] L.F z) :
    ((Prod.ext h (rfl : balancedSphere.action.act z = balancedSphere.action.act z) :
      (y,balancedSphere.action.act z) = (t.act x,balancedSphere.action.act z)).symm ▸
      TensorProduct.map (E.lift x) (L.lift z) :
        (E.F x ⊗[ℂ] L.F z) →ₛₗ[starRingEnd ℂ]
        (E.F (y,balancedSphere.action.act z).1 ⊗[ℂ] L.F (y,balancedSphere.action.act z).2)) v =
    TensorProduct.map ((h.symm ▸ E.lift x) : E.F x →ₛₗ[starRingEnd ℂ] E.F y) (L.lift z) v := by
  subst y
  rfl

open RealPencil

def tensor_natural (f : Map t t) (E : RealBundle t) (L : RealBundle balancedSphere.action) :
    Iso (pull (exteriorBundle E L) (along f)) (exteriorBundle (pull E f) L) :=
  { e := fun _ => LinearEquiv.refl _ _
    intertwine := fun p v => tensor_cast E L (f.f p.1) _ (f.eqv p.1) p.2 v
    continuous := (exteriorBundle (pull E f) L).changeChart
    inverse := (exteriorBundle (pull E f) L).changeChart }

lemma natural (f : Map t t) (x : KR0 t) (L : RealBundle balancedSphere.action) :
    pullKR (along f) (exterior t x (ofBundle _ L)) =
      exterior t (pullKR f x) (ofBundle _ L) := by
  refine onGenerators ((pullKR (along f)).comp ((exterior t).flip (ofBundle _ L)))
    (((exterior t).flip (ofBundle _ L)).comp (pullKR f)) ?_ x
  intro E
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.flip_apply,exterior_of]
  exact of_iso (tensor_natural f E L)

lemma natural_b (f : Map t t) (x : KR0 t) :
    pullKR (along f) (exterior t x b.val) = exterior t (pullKR f x) b.val := by
  change pullKR _ (exterior t x (ofBundle _ H - ofBundle _ (one _))) =
    exterior t _ (ofBundle _ H - ofBundle _ (one _))
  rw [map_sub,map_sub,natural,natural,map_sub]

lemma tensor_model (E : RealBundle t) (L : RealBundle balancedSphere.action) :
    Tensor E L (exteriorBundle E L) := by
  refine ⟨fun _ _ => LinearEquiv.refl _ _,fun _ _ _ _ => TensorProduct.map_tmul _ _ _ _,?_⟩
  intro i j k v w
  exact (exteriorBundle E L).changeChart (i,j) k (v ⊗ₜ[ℂ] w)
end

open RealPencil

omit [CompactSpace Y.base] [T2Space Y.base] in
lemma on_axis (x : KR0 Y.action) :
    pullKR (horiz Y) (exterior Y.action x (ofBundle _ H)) = x := by
  refine onGenerators ((pullKR (horiz Y)).comp ((exterior Y.action).flip (ofBundle _ H)))
    (AddMonoidHom.id _) ?_ x
  intro E
  rw [AddMonoidHom.comp_apply,AddMonoidHom.flip_apply,exterior_of,pulls,AddMonoidHom.id_apply]
  symm
  apply of_iso
  refine isoOfBijective (E := E) (F := pull (exteriorBundle E H) (horiz Y))
    ⟨fun y => (TensorProduct.rid ℂ (E.F y)).symm.toLinearMap,?_,?_⟩
    (fun y => (TensorProduct.rid ℂ (E.F y)).symm.bijective)
  · intro y v
    exact congrArg (fun c : ℂ => E.lift y v ⊗ₜ[ℂ] c) (map_one (starRingEnd ℂ)).symm
  · intro i j v
    exact Products.pure_cont (D := E.F j) (H := complexModel)
      ((E.changeChart i j v).mono (fun _ h => ⟨h.1,h.2.1⟩))
      (continuousOn_const (c := H.get ∞ ∞ (1 : ℂ)))

lemma horizontal (x y : KR0 Y.action) :
    pullKR (horiz Y) (pullKR (projection Y.action) x + exterior Y.action y b.val) = x := by
  have hp (a : KR0 Y.action) : pullKR (horiz Y) (pullKR (projection Y.action) a) = a :=
    (pull_comp (horiz Y) (projection Y.action)
      (show Map Y.action Y.action from ⟨ContinuousMap.id _,fun _ => rfl⟩)
      (fun _ => rfl) a).trans (pull_id a)
  change pullKR _ (_ + exterior Y.action y (ofBundle _ H - ofBundle _ (one _))) = x
  rw [map_add,hp,map_sub,exterior_one,map_sub,on_axis,hp,sub_self,add_zero]

lemma centered (y : KR0 Y.action) :
    pullKR (center Y) y = 0 ↔ rankAt Y.action Y.base.point y = 0 := by
  refine ⟨fun h => ?_,fun h => pull_const (center Y) (fun _ => rfl) (⟨y,h⟩ : reduced Y)⟩
  have e := congrArg (rankAt Y.action Y.base.point) h
  obtain ⟨E,n,rfl⟩ := normal y
  rw [map_sub,pulls,pulls,map_sub,rank_of,rank_of,map_zero] at e
  rw [map_sub,rank_of,rank_of]
  exact e

/-- The first coordinate vanishes on the joint kernel. The vertical restriction
then detects precisely the rank of the second coordinate at the fixed point. -/
theorem pointed : periodic Y := by
  refine ⟨pullKR (collapseSphere Y),exterior Y.action,pulls _,
    fun E L => ⟨_,tensor_model E L,exterior_of E L⟩,pull_inj Y,?_⟩
  obtain ⟨e,he,-⟩ := RealPencil.product Y.action
  let m := (exterior Y.action).flip b.val
  have hb (y : KR0 Y.action) : e.symm (0,y) = m y := by
    rw [he,map_zero,zero_add]
    rfl
  have mi : Function.Injective m := by
    intro a c h
    rw [← hb,← hb] at h
    exact congrArg Prod.snd (e.symm.injective h)
  have heast (y : KR0 Y.action) : pullKR (horiz Y) (m y) = 0 := by
    have h := horizontal Y 0 y
    rw [map_zero,zero_add] at h
    exact h
  have hn (y : KR0 Y.action) :
      pullKR (along (center Y)) (m y) = m (pullKR (center Y) y) :=
    natural_b (center Y) y
  let q := pullKR (collapseSphere Y)
  have liftable (y : reduced Y) : ∃ z : reduced (smash Y), q z.val = m y.val := by
    apply (kernel Y _).mpr
    refine ⟨heast _,?_⟩
    rw [hn,(centered Y _).mpr y.property,map_zero]
  choose l hl using liftable
  let a : reduced Y →+ reduced (smash Y) :=
    { toFun := l
      map_zero' := by
        apply pull_inj Y
        change q (l 0).val = q 0
        rw [hl,show (0 : reduced Y).val = 0 from rfl,map_zero,map_zero]
      map_add' := by
        intro x y
        apply pull_inj Y
        change q (l (x+y)).val = q ((l x).val + (l y).val)
        rw [hl,map_add q,hl,hl]
        exact map_add m x.val y.val }
  have ai : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    apply mi
    rw [← hl,← hl,show l x = l y from h]
  have asur : Function.Surjective a := by
    intro z
    obtain ⟨⟨x,y⟩,h⟩ := e.symm.surjective (q z.val)
    obtain ⟨hx,hy⟩ := (kernel Y (q z.val)).mp ⟨z,rfl⟩
    rw [← h,he,horizontal] at hx
    subst x
    rw [hb] at h
    rw [← h,hn] at hy
    have h0 := mi (hy.trans (map_zero m).symm)
    let w : reduced Y := ⟨y,(centered Y y).mp h0⟩
    refine ⟨w,pull_inj Y ?_⟩
    exact (hl w).trans h
  exact ⟨AddEquiv.ofBijective a ⟨ai,asur⟩,hl⟩

theorem periodicity : balancedType.{u} := by
  refine ⟨fun Y _ _ => pointed Y,?_⟩
  intro X _ _ _ t A
  let : CompactSpace (quotient A).base := quotient_compact A
  let : T2Space (quotient A).base := quotient_haus A
  exact pointed (quotient A)

end IndexGeometry.TOP05.Balanced
