import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsSmashComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension

/-! The interval attached at the chosen vertex gives an open pair with a natural
projection to the pointed pair. CW homotopy extension gives a homotopy inverse
for this projection. On the product of two such spaces the fat wedge at the
interval tips has an explicit neighborhood deformation retraction. This lets us
apply the good pair theorem before transferring back along the projections.
The comparison to the ordinary product uses compact probes on both the
ambient space and the subspace. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains P202Specs.PrismHomotopy Top03.Products.Expected
open scoped unitInterval
universe u v
namespace IndexGeometry.TOP05.SmashComparison
open SmashSpec OrdinarySpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private compactlyGenerated_kification compactlyGenerated_interval_prod continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable {X Y X' Y' : BasedSpace.{u}}
abbrev kp (X Y : BasedSpace.{u}) := (kFat X Y).space
instance cg (X Y : BasedSpace.{u}) : UCompactlyGeneratedSpace.{u} (kp X Y) :=
  @compactlyGenerated_kification.{u} (X × Y) instTopologicalSpaceProd

lemma toK {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {f : T → kp X Y} (h : Continuous (fun t => (forgetK X Y).map (f t))) :
    Continuous f := by
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro K g
  exact @continuous_to_kification (X × Y) instTopologicalSpaceProd K ⟨_,h.comp g.continuous⟩

def km (f : BasedMap X X') (g : BasedMap Y Y') : kFat X Y ⟶ kFat X' Y' :=
  ⟨TopCat.ofHom (X := kp X Y) (Y := kp X' Y')
    ⟨fun p => (f p.1,g p.2),toK ((fatMap f g).map.hom.continuous.comp
      (forgetK X Y).map.hom.continuous)⟩,(fatMap f g).mapsTo⟩

abbrev q (X Y : BasedSpace.{u}) := (collapse X Y).map
lemma quot (X Y : BasedSpace.{u}) : Topology.IsQuotientMap (q X Y) := by
  let : TopologicalSpace (X × Y) := TopologicalSpace.compactlyGenerated.{u} (X × Y)
  exact isQuotientMap_quot_mk

def sm (f : BasedMap X X') (g : BasedMap Y Y') :
    BasedMap (smash X Y) (smash X' Y') := by
  let b := km f g ≫ collapse X' Y'
  let r := collapseRel fun p : X × Y => p.1 = X.point ∨ p.2 = Y.point
  have e : ∀ a c, r a c → b.map a = b.map c :=
    fun _ _ h => (show b.map _ = (smash X' Y').point from b.mapsTo h.1).trans
      (show b.map _ = (smash X' Y').point from b.mapsTo h.2).symm
  exact ⟨⟨Quot.lift b.map e,(quot X Y).continuous_iff.mpr b.map.hom.continuous⟩,
    b.mapsTo (show (X.point,Y.point) ∈ (kFat X Y).subspace from Or.inl rfl)⟩

theorem natural : SmashSpec.natural.{u} := by
  intro X Y X' Y' f g
  exact ⟨PairMap.ext _ _ rfl,PairMap.ext _ _ rfl,km f g,sm f g,
    PairMap.ext _ _ rfl,PairMap.ext _ _ rfl⟩

abbrev F := relativeFunctor sing.{u}

lemma isoPair {P Q : Pair.{u}} (f : P ⟶ Q) (g : Q ⟶ P)
    (h : PairHomotopy (𝟙 P) (f ≫ g)) (j : PairHomotopy (𝟙 Q) (g ≫ f))
    (A : Type v) [AddCommGroup A] : isoOnGroups (F.map f) A := by
  obtain ⟨_,_,a,_⟩ := JointTopology.Singular.relative ℤ ℤ h
  obtain ⟨_,_,b,_⟩ := JointTopology.Singular.relative ℤ ℤ j
  change Homotopy (F.map (f ≫ g)) (F.map (𝟙 P)) at a
  change Homotopy (F.map (g ≫ f)) (F.map (𝟙 Q)) at b
  rw [F.map_comp,F.map_id] at a b
  exact Ordinary.isoOfEquiv ⟨F.map f,F.map g,a,b⟩ A

def pm {P Q R S : Pair.{u}} (f : P ⟶ Q) (g : R ⟶ S) :=
  (productPairMap f g).unionMap

def ph {P Q R S : Pair.{u}} {f : P ⟶ Q} {g : Q ⟶ P} {a : R ⟶ S} {b : S ⟶ R}
    (h : PairHomotopy (𝟙 P) (f ≫ g)) (j : PairHomotopy (𝟙 R) (a ≫ b)) :
    PairHomotopy (𝟙 (prod P R)) (pm f a ≫ pm g b) where
  homotopy := {
    toFun := fun p => (h.homotopy (p.1,p.2.1),j.homotopy (p.1,p.2.2))
    continuous_toFun := (h.homotopy.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (j.homotopy.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    map_zero_left := fun _ => Prod.ext (h.homotopy.apply_zero _) (j.homotopy.apply_zero _)
    map_one_left := fun _ => Prod.ext (h.homotopy.apply_one _) (j.homotopy.apply_one _) }
  preserves t x := x.property.imp (fun e => h.preserves t ⟨_,e⟩) (fun e => j.preserves t ⟨_,e⟩)

open P202.WedgeHomology in
lemma retract (X : BasedSpace.{u}) (hc : Nonempty (Spaces.basedCells X)) :
    ∃ r : C(I × X,W X), ∀ p : W X, r p.val = p := by
  obtain ⟨c⟩ := hc
  let := c.val
  let Z : P202Specs.WedgeHomology.BasedSpace := ⟨X.space,X.point⟩
  let B := vertexSubcomplex Z c.property
  have hb : B.carrier = {X.point} := vertexSubcomplex_carrier Z c.property
  let f : C(X,W X) := ⟨fun x => ⟨(0,x),Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let g : C(B,W X) := ContinuousMap.const _ (tip X).point
  let H : (f.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion B)).Homotopy g := {
    toFun := fun p => ⟨(p.1,X.point),Or.inr rfl⟩
    continuous_toFun := (continuous_fst.prodMk continuous_const).subtype_mk _
    map_zero_left := fun x => Subtype.ext (Prod.ext rfl
      (show x.val = X.point from (show B.carrier ⊆ {X.point} from hb.le) x.property).symm)
    map_one_left := fun _ => rfl }
  obtain ⟨_,G,hG⟩ := P202.Topology.cwHomotopyExtensionSelf X (W X) B f g H
  refine ⟨G.toContinuousMap,?_⟩
  rintro ⟨⟨t,x⟩,ht|hx⟩
  · change t = 0 at ht
    subst t
    exact G.apply_zero x
  · change x = X.point at hx
    subst x
    exact hG t ⟨X.point,hb.symm ▸ Set.mem_singleton _⟩

def proj (X : BasedSpace.{u}) : BasedMap (tip X) X :=
  ⟨(down X).map.hom,rfl⟩

structure Ret (X : BasedSpace.{u}) where
  r : C(I × X,W X)
  fix : ∀ p : W X, r p.val = p

namespace Ret
variable (R : Ret X)

lemma base (t : I) : R.r (t,X.point) = (⟨(t,X.point),Or.inr rfl⟩ : W X) :=
  R.fix ⟨_,Or.inr rfl⟩

def up : BasedMap X (tip X) :=
  ⟨⟨fun x => R.r (1,x), R.r.continuous.comp (continuous_const.prodMk continuous_id)⟩,R.base 1⟩

def lift : pt X ⟶ thick X :=
  ⟨TopCat.ofHom R.up.hom,by
    rintro _ rfl
    change R.up X.point ∈ (thick X).subspace
    rw [R.up.point_eq]
    change (1/2 : ℝ) < (1 : I).val
    norm_num⟩

def small : PairHomotopy (𝟙 (pt X)) (R.lift ≫ down X) where
  homotopy := {
    toFun := fun p => (R.r p).val.2
    continuous_toFun := continuous_snd.comp (continuous_subtype_val.comp R.r.continuous)
    map_zero_left := fun x => congrArg (fun p : W X => p.val.2) (R.fix ⟨(0,x),Or.inl rfl⟩)
    map_one_left := fun _ => rfl }
  preserves := by
    rintro t ⟨x,h⟩
    change x = X.point at h
    subst x
    exact congrArg (fun p : W X => p.val.2) (R.base t)

def slide : C(I × W X,W X) :=
  ⟨fun p => R.r (max p.1 p.2.val.1,p.2.val.2),R.r.continuous.comp
    ((continuous_fst.max (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))⟩

lemma start (x : W X) : R.slide (0,x) = x := by
  change R.r (max 0 x.val.1,x.val.2) = _
  rw [max_eq_right (show (0 : I) ≤ x.val.1 from x.val.1.property.1)]
  exact R.fix x

lemma finish (x : W X) : R.slide (1,x) = R.up (proj X x) := by
  change R.r (max 1 x.val.1,x.val.2) = _
  rw [max_eq_left (show x.val.1 ≤ (1 : I) from x.val.1.property.2)]
  rfl

def big : PairHomotopy (𝟙 (thick X)) (down X ≫ R.lift) where
  homotopy := {
    toFun := R.slide
    continuous_toFun := R.slide.continuous
    map_zero_left := R.start
    map_one_left := R.finish }
  preserves := by
    intro t p
    have e : p.val.val.2 = X.point := (down X).mapsTo p.property
    change (1/2 : ℝ) < (R.r (max t p.val.val.1,p.val.val.2)).val.1.val
    rw [e,R.base]
    exact lt_of_lt_of_le (show (1/2 : ℝ) < p.val.val.1.val from p.property)
      (show p.val.val.1 ≤ max t p.val.val.1 from le_max_right _ _)

def tipSlide : PairHomotopy (𝟙 (pt (tip X))) (pointed (proj X) ≫ pointed R.up) where
  homotopy := {
    toFun := R.slide
    continuous_toFun := R.slide.continuous
    map_zero_left := R.start
    map_one_left := R.finish }
  preserves := by
    rintro t ⟨x,h⟩
    change x = (tip X).point at h
    subst x
    change R.r (max t 1,X.point) = (tip X).point
    rw [max_eq_right (show t ≤ (1 : I) from t.property.2)]
    exact R.base 1
end Ret


lemma singIso {B C : TopCat.{u}} (f : B ⟶ C) (i : Function.Injective f)
    (lift : ∀ (K : CompHaus.{u}) (g : C(K,C)), ∃ l : C(K,B), ∀ x, f (l x) = g x) :
    IsIso (sing.map f) := by
  have : IsIso (TopCat.toSSet.map f) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro n
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    constructor
    · intro a b h
      apply (B.toSSetObjEquiv n).injective
      ext t
      apply i
      exact congrArg (fun c => C.toSSetObjEquiv n c t) h
    · intro a
      let T := Convexity.StdSimplex ℝ (Fin (n.unop.len+1))
      let : T2Space T := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
      let K : CompHaus.{u} := CompHaus.of (ULift.{u} T)
      obtain ⟨l,hl⟩ := lift K ⟨fun t => C.toSSetObjEquiv n a t.down,
        (C.toSSetObjEquiv n a).continuous.comp continuous_uliftDown⟩
      let b : C(T,B) := ⟨_,l.continuous.comp continuous_uliftUp⟩
      refine ⟨(B.toSSetObjEquiv n).symm b,?_⟩
      apply (C.toSSetObjEquiv n).injective
      ext t
      change f (B.toSSetObjEquiv n ((B.toSSetObjEquiv n).symm b) t) = _
      rw [Equiv.apply_symm_apply]
      exact hl (ULift.up t)
  dsimp [sing,P202Specs.SingularChains.ordinaryFunctor,P202Specs.SingularChains.chainFunctor]
  infer_instance

theorem forgetIso (X Y : BasedSpace.{u}) : IsIso (F.map (forgetK X Y)) := by
  let f := forgetK X Y
  have a : IsIso (sing.map f.map) := by
    apply singIso _ (fun _ _ h => h)
    intro K g
    exact ⟨⟨g,@continuous_to_kification (X × Y) instTopologicalSpaceProd K g⟩,fun _ => rfl⟩
  have b : IsIso (sing.map f.restrict) := by
    apply singIso _ (fun _ _ h => Subtype.ext (congrArg Subtype.val h))
    intro K g
    let l : K → kp X Y := fun x => (g x).val
    have c : Continuous l :=
      @continuous_to_kification (X × Y) instTopologicalSpaceProd K
        ⟨_,continuous_subtype_val.comp g.continuous⟩
    exact ⟨⟨fun x => ⟨l x,(g x).property⟩,c.subtype_mk _⟩,fun _ => rfl⟩
  exact (cokernel.mapIso _ _ (asIso (sing.map f.restrict)) (asIso (sing.map f.map))
    (inclusion_square sing f)).isIso_hom

def kh {f : BasedMap X X'} {g : BasedMap X' X} {a : BasedMap Y Y'} {b : BasedMap Y' Y}
    (h : PairHomotopy (𝟙 (pt X)) (pointed f ≫ pointed g))
    (j : PairHomotopy (𝟙 (pt Y)) (pointed a ≫ pointed b)) :
    PairHomotopy (𝟙 (kFat X Y)) (km f a ≫ km g b) := by
  let H := ph h j
  letI : UCompactlyGeneratedSpace.{u} (I × kp X Y) := compactlyGenerated_interval_prod
  exact ⟨{
    toFun := fun p => H.homotopy (p.1,(forgetK X Y).map p.2)
    continuous_toFun := toK (X := X) (Y := Y) (H.homotopy.continuous.comp
      (continuous_fst.prodMk ((forgetK X Y).map.hom.continuous.comp continuous_snd)))
    map_zero_left := fun x => H.homotopy.apply_zero x
    map_one_left := fun x => H.homotopy.apply_one x },
    fun t x => H.preserves t ⟨x.val,x.property⟩⟩

def sh {f : BasedMap X X'} {g : BasedMap X' X} {a : BasedMap Y Y'} {b : BasedMap Y' Y}
    (h : PairHomotopy (𝟙 (pt X)) (pointed f ≫ pointed g))
    (j : PairHomotopy (𝟙 (pt Y)) (pointed a ≫ pointed b)) :
    PairHomotopy (𝟙 (pt (smash X Y))) (pointed (sm f a) ≫ pointed (sm g b)) := by
  let H := kh h j
  let L (t : I) (x : kp X Y) := q X Y (H.homotopy (t,x))
  have E (t : I) (x : kp X Y) (hx : x ∈ (kFat X Y).subspace) :
      L t x = (smash X Y).point := (collapse X Y).mapsTo (H.preserves t ⟨x,hx⟩)
  let D : I × smash X Y → smash X Y := fun p => Quot.lift (L p.1)
    (fun x y e => (E _ x e.1).trans (E _ y e.2).symm) p.2
  have c : Continuous D := (quot X Y).continuous_lift_prod_right
    ((q X Y).hom.continuous.comp H.homotopy.continuous)
  refine ⟨⟨⟨D,c⟩,?_,?_⟩,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := (quot X Y).surjective z
    exact congrArg (q X Y) (H.homotopy.apply_zero x)
  · intro z
    obtain ⟨x,rfl⟩ := (quot X Y).surjective z
    exact congrArg (q X Y) (H.homotopy.apply_one x)
  · rintro t ⟨z,hz⟩
    change z = (smash X Y).point at hz
    subst z
    exact E t (X.point,Y.point) (Or.inl rfl)

open P202Specs.GoodPairQuotient

lemma factor (X Y : BasedSpace.{u}) :
    ∃ e : quotientPair (kFat X Y) ≅ pt (smash X Y),
      quotientPairMap (kFat X Y) ≫ e.hom = collapse X Y := by
  let : TopologicalSpace (X × Y) := TopologicalSpace.compactlyGenerated.{u} (X × Y)
  let P := kFat X Y
  let Q := quotientPair P
  let π := quotientProjection P
  let b := collapse X Y
  have hπ := P202.GoodPairQuotient.quotientProjection_isQuotientMap P
  have ht : ∀ x y, (collapseSetoid P).r x y → b.map x = b.map y := by
    rintro x y (rfl|⟨hx,hy⟩)
    · rfl
    exact (show b.map x = (smash X Y).point from b.mapsTo hx).trans
      (show b.map y = (smash X Y).point from b.mapsTo hy).symm
  let a : Q ⟶ pt (smash X Y) :=
    ⟨TopCat.ofHom ⟨Quotient.lift b.map ht,hπ.continuous_iff.mpr b.map.hom.continuous⟩,by
      rintro _ ⟨x,hx,rfl⟩
      exact b.mapsTo hx⟩
  let d : pt (smash X Y) ⟶ Q :=
    ⟨TopCat.ofHom ⟨Quot.lift π (fun x y h =>
      (P202.GoodPairQuotient.quotient_eq_iff P x y).mpr (.inr h)),
      (quot X Y).continuous_iff.mpr π.hom.continuous⟩,by
        rintro _ (rfl : _ = (smash X Y).point)
        exact ⟨(X.point,Y.point),Or.inl rfl,rfl⟩⟩
  refine ⟨⟨a,d,?_,?_⟩,PairMap.ext _ _ rfl⟩
  · apply PairMap.ext
    ext z
    obtain ⟨x,rfl⟩ := hπ.surjective z
    rfl
  · apply PairMap.ext
    ext z
    obtain ⟨x,rfl⟩ := (quot X Y).surjective z
    rfl

/-- Advance both interval coordinates until the larger reaches one. The
increment is bounded by the old coordinate so the attaching end stays put. -/
def advance (t a b : I) : I :=
  ⟨min 1 (a.val + min a.val (min t.val (1-b.val))),
    le_min zero_le_one (add_nonneg a.property.1 (le_min a.property.1
      (le_min t.property.1 (sub_nonneg.mpr b.property.2)))),min_le_left _ _⟩

lemma advance_ge (t a b : I) : a.val ≤ (advance t a b).val :=
  le_min a.property.2 (le_add_of_nonneg_right
    (le_min a.property.1 (le_min t.property.1 (sub_nonneg.mpr b.property.2))))

lemma advance_zero (t b : I) : advance t 0 b = 0 := by
  apply Subtype.ext
  change min 1 ((0:ℝ) + min 0 (min t.val (1-b.val))) = 0
  rw [min_eq_left (le_min t.property.1 (sub_nonneg.mpr b.property.2)),add_zero,
    min_eq_right zero_le_one]

lemma advance_fixed (t a b : I) (h : t = 0 ∨ a = 1 ∨ b = 1) : advance t a b = a := by
  apply Subtype.ext
  apply le_antisymm _ (advance_ge _ _ _)
  change min 1 (a.val + min a.val (min t.val (1-b.val))) ≤ a.val
  rcases h with rfl|rfl|rfl
  · exact (min_le_right _ _).trans (add_le_of_nonpos_right
      ((min_le_right _ _).trans (min_le_left _ _)))
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (add_le_of_nonpos_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))))

lemma advance_end (a b : I) (ha : 1/2 < a.val) (hb : b.val ≤ a.val) :
    advance 1 a b = 1 := by
  apply Subtype.ext
  change min 1 (a.val + min a.val (min 1 (1-b.val))) = (1:ℝ)
  apply min_eq_left
  rw [← sub_le_iff_le_add']
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

def move (t : I) (x : W X) (b : I) : W X :=
  ⟨(advance t x.val.1 b,x.val.2),x.property.imp_left fun e => by rw [e,advance_zero]⟩

lemma atTip (x : W X) : x = (tip X).point ↔ x.val.1 = 1 := by
  constructor
  · rintro rfl; rfl
  · intro h
    exact Subtype.ext (Prod.ext h (x.property.resolve_left (by rw [h]; norm_num)))

lemma move_eq (t : I) (x : W X) (b : I) (h : t = 0 ∨ x.val.1 = 1 ∨ b = 1) :
    move t x b = x := Subtype.ext (Prod.ext (advance_fixed _ _ _ h) rfl)

lemma move_cont : Continuous (fun p : I × W X × I => move p.1 p.2.1 p.2.2) := by
  unfold move
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · unfold advance
    apply Continuous.subtype_mk
    fun_prop
  · fun_prop

abbrev TP (X Y : BasedSpace.{u}) := kp (tip X) (tip Y)
def deform (p : I × TP X Y) : TP X Y :=
  (move p.1 p.2.1 p.2.2.val.1, move p.1 p.2.2 p.2.1.val.1)

lemma deform_cont (X Y : BasedSpace.{u}) :
    Continuous (deform (X := X) (Y := Y)) := by
  let : UCompactlyGeneratedSpace.{u} (I × TP X Y) := compactlyGenerated_interval_prod
  have c : Continuous (fun p : I × TP X Y => (p.2.1,p.2.2) : I × TP X Y → W X × W Y) :=
    (forgetK (tip X) (tip Y)).map.hom.continuous.comp continuous_snd
  have a := continuous_fst.comp c
  have b := continuous_snd.comp c
  apply toK
  exact (move_cont.comp (continuous_fst.prodMk (a.prodMk
    (continuous_fst.comp (continuous_subtype_val.comp b))))).prodMk
      (move_cont.comp (continuous_fst.prodMk (b.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp a)))))

def region (X Y : BasedSpace.{u}) : Set (TP X Y) :=
  {p | 1/2 < p.1.val.1.val ∨ 1/2 < p.2.val.1.val}

lemma remains (t : I) (p : TP X Y) (h : p ∈ region X Y) : deform (t,p) ∈ region X Y :=
  Or.imp (fun e => lt_of_lt_of_le e (advance_ge t p.1.val.1 p.2.val.1))
    (fun e => lt_of_lt_of_le e (advance_ge t p.2.val.1 p.1.val.1)) h

def good (X Y : BasedSpace.{u}) : Data.{u} := by
  have c : Continuous (fun p : TP X Y => (p.1,p.2) : TP X Y → W X × W Y) :=
    (forgetK (tip X) (tip Y)).map.hom.continuous
  have a := continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp c))
  have b := continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp c))
  refine {
    pair := kFat (tip X) (tip Y)
    nonempty := ⟨((tip X).point,(tip Y).point),Or.inl rfl⟩
    closed := ?_
    neighborhood := region X Y
    open_neighborhood := (isOpen_lt continuous_const (continuous_subtype_val.comp a)).union
      (isOpen_lt continuous_const (continuous_subtype_val.comp b))
    subset_neighborhood := ?_
    deformation := ⟨fun p => ⟨deform (p.1,p.2.val),remains _ _ p.2.property⟩,
      ((deform_cont X Y).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    at_zero := fun x => Subtype.ext (Prod.ext (move_eq _ _ _ (.inl rfl))
      (move_eq _ _ _ (.inl rfl)))
    at_one := ?_
    fixes := ?_ }
  · convert (isClosed_eq a (continuous_const (y := (1 : I)))).union
      (isClosed_eq b (continuous_const (y := (1 : I)))) using 1
    ext x
    exact or_congr (atTip x.1) (atTip x.2)
  · intro x hx
    change x.1 = (tip X).point ∨ x.2 = (tip Y).point at hx
    change 1/2 < x.1.val.1.val ∨ 1/2 < x.2.val.1.val
    rcases hx with h|h
    · left; rw [(atTip _).mp h]; norm_num
    · right; rw [(atTip _).mp h]; norm_num
  · rintro ⟨p,h⟩
    change 1/2 < p.1.val.1.val ∨ 1/2 < p.2.val.1.val at h
    change move 1 p.1 p.2.val.1 = (tip X).point ∨ move 1 p.2 p.1.val.1 = (tip Y).point
    rcases le_total p.2.val.1.val p.1.val.1.val with e|e
    · exact Or.inl ((atTip _).mpr (advance_end _ _ (h.elim id (fun l => l.trans_le e)) e))
    · exact Or.inr ((atTip _).mpr (advance_end _ _ (h.elim (fun l => l.trans_le e) id) e))
  · intro t x hx
    have h := (or_congr (atTip x.val.1) (atTip x.val.2)).mp hx
    exact Subtype.ext (Prod.ext (move_eq _ _ _ (.inr h)) (move_eq _ _ _ (.inr h.symm)))

lemma cancel {P Q S : Pair.{u}} (f : P ⟶ Q) (g : Q ⟶ S)
    {A : Type v} [AddCommGroup A] (h : isoOnGroups (F.map f) A) :
    isoOnGroups (F.map (f ≫ g)) A ↔ isoOnGroups (F.map g) A := by
  obtain ⟨a,b⟩ := h
  unfold isoOnGroups
  rw [F.map_comp,CategoryTheory.Functor.map_comp,op_comp,CategoryTheory.Functor.map_comp,
    quasiIso_iff_comp_left,quasiIso_iff_comp_right]

lemma ofIso {P Q : Pair.{u}} (f : P ⟶ Q) [IsIso (F.map f)]
    (A : Type v) [AddCommGroup A] : isoOnGroups (F.map f) A :=
  ⟨inferInstance,inferInstance⟩

lemma tipCollapse (X Y : BasedSpace.{u}) (A : Type v) [AddCommGroup A] :
    isoOnGroups (F.map (collapse (tip X) (tip Y))) A := by
  obtain ⟨e,he⟩ := factor (tip X) (tip Y)
  rw [← he]
  exact (cancel _ _ (Ordinary.goodQuotient (good X Y) A)).mpr (ofIso e.hom A)

lemma smashIso (R : Ret X) (S : Ret Y) (A : Type v) [AddCommGroup A] :
    isoOnGroups (F.map (collapse X Y)) A := by
  have hx : PairHomotopy (𝟙 (pt X)) (pointed R.up ≫ pointed (proj X)) := R.small
  have hy : PairHomotopy (𝟙 (pt Y)) (pointed S.up ≫ pointed (proj Y)) := S.small
  have hk := isoPair (km (proj X) (proj Y)) (km R.up S.up)
    (kh R.tipSlide S.tipSlide) (kh hx hy) A
  have hs := isoPair (pointed (sm (proj X) (proj Y))) (pointed (sm R.up S.up))
    (sh R.tipSlide S.tipSlide) (sh hx hy) A
  apply (cancel _ _ hk).mp
  have eq : km (proj X) (proj Y) ≫ collapse X Y =
      collapse (tip X) (tip Y) ≫ pointed (sm (proj X) (proj Y)) := PairMap.ext _ _ rfl
  rw [eq]
  exact (cancel _ _ (tipCollapse X Y A)).mpr hs

lemma thick_open (X : BasedSpace.{u}) : IsOpen (thick X).subspace :=
  isOpen_lt continuous_const (continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val))

theorem comparison : SmashSpec.comparison.{u,v} := by
  intro X Y cx cy
  obtain ⟨r,hr⟩ := retract X cx
  obtain ⟨s,hs⟩ := retract Y cy
  let R : Ret X := ⟨r,hr⟩
  let S : Ret Y := ⟨s,hs⟩
  refine ⟨thick_open X,thick_open Y,?_⟩
  intro k _
  have := forgetIso X Y
  exact ⟨isoPair _ _ R.big R.small k,isoPair _ _ S.big S.small k,
    isoPair (downProd X Y) (pm R.lift S.lift) (ph R.big S.big) (ph R.small S.small) k,
    ofIso (forgetK X Y) k,smashIso R S k⟩

end IndexGeometry.TOP05.SmashComparison
