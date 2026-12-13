import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotationInverse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStableLimits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotStableLimits
open Mot Mot.Relations MotMappingCore MotMappingCore.Pointwise
open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison SSet
open MotRelations MotRelations.Param
open MotRelationsCells.Param (Hom obj weak_iff compose_cls orth_iff test)
open MotRelationsCells.Transport (onMaps onMaps_forget)
open MotMappingExistence
variable {C D J T : SSet.{u}}

section
variable (T) (f : J ⟶ C) (c : Vertex (cones f))

lemma startLeg : SSet.const (X := T) c.val.2 ≫ src _ = SSet.const (obj J c.val.1) := by
  have k := (barEnds c T).1
  rw [const_comp (g := diagonal J C)] at k
  exact k

lemma endLeg : SSet.const (X := T) c.val.2 ≫ tgt _ = SSet.const (Named f) := by
  have k := (barEnds c T).2
  change _ = SSet.const (X := T) c.val.1 ≫ fixedDiagram f at k
  exact k.trans (congrArg (SSet.const (X := T) c.val.1 ≫ ·) (constName C f).symm)

def coneLeg : Hom T (obj J c.val.1) (Named f) :=
  read _ (startLeg T f c) (endLeg T f c)

variable [C.Quasicategory]

def compareCone (z : Vertex C) (a : Hom T z c.val.1) : Hom T (obj J z) (Named f) :=
  push (diagonal J C) rfl rfl a ≫ coneLeg T f c


lemma triangleCriterion (z : Vertex C)
    (e : mappingSpace z c.val.1 ⟶ mappingSpace (obj J z) (Named f))
    (h : mappingSpace z c.val.1 ⟶ Tri (Mapping J C))
    (l : h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ≫ act (diagonal J C))
    (r : h ≫ edgeRestriction _ 0 = SSet.const c.val.2)
    (d : h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _) :
    Mot.WeakEquivalence e ↔ ∀ U, Function.Bijective (compareCone U f c z) := by
  apply weak_iff
  intro U a
  unfold compareCone coneLeg
  rw [push_cls (diagonal J C) rfl rfl a (b := a ≫ onMaps _ _ _)
    (by rw [Category.assoc,onMaps_forget,Category.assoc])]
  symm
  apply compose_cls _ _ _ (a ≫ h)
  · rw [Category.assoc,l,Category.assoc,onMaps_forget]
  · rw [Category.assoc,r,comp_const]; rfl
  · rw [Category.assoc,d,Category.assoc]

theorem limitCriterion : IsLimit f c ↔ ∀ z U, Function.Bijective (compareCone U f c z) := by
  rw [isLimit_iff]
  constructor
  · intro h z
    obtain ⟨e,v,w,r,l,d⟩ := h z
    exact (triangleCriterion f c z e v l r d).mp w
  intro h z
  let b := forgetEndpoints z c.val.1 ≫ act (diagonal J C)
  have k := MappingUniversal.mem (𝟙 (mappingSpace z c.val.1))
  rw [Category.id_comp] at k
  obtain ⟨v,l,r⟩ := Comparison.compose b (SSet.const c.val.2)
    (by unfold b; rw [startLeg,tgt,ev,k.2,const_comp])
  let e := restrictTo (v ≫ edgeRestriction _ 1)
    (by unfold b at l; rw [(faceEnds _).1,l,src,ev,k.1,const_comp] :
      _ = SSet.const (obj J z))
    (by rw [(faceEnds _).2.1,r,endLeg] : _ = SSet.const (Named f))
  exact ⟨e,v,(triangleCriterion f c z e v l r rfl).mpr (h z),r,l,rfl⟩
end

variable {f : J ⟶ C} {c : Vertex (cones f)}
lemma compareImage [C.Quasicategory] [D.Quasicategory] (i : C ⟶ D)
    {b : Vertex (cones (f ≫ i))} (h : MappingPointwise.imageCone i f c b)
    (z : Vertex C) (a : Hom T z c.val.1) :
    push ((ihom J).map i) (obj_map i J (x := z) rfl) (named_map i f) (compareCone T f c z a) =
      compareCone T (f ≫ i) b (i.app _ z) (push i rfl h.1.symm a) := by
  have e : i.app _ c.val.1 = b.val.1 := h.1.symm
  have k : push ((ihom J).map i) (obj_map i J e) (named_map i f) (coneLeg T f c) =
      coneLeg T _ b := by
    unfold coneLeg
    apply push_read
    rw [const_comp,h.2]
  exact (push_mul _ (obj_map i J (x := z) rfl) (obj_map i J e) (named_map i f)
    (push (diagonal J C) rfl rfl a) (coneLeg T f c)).trans
    (congrArg₂ (fun u v => u ≫ v) (push_diag i J rfl e a) k)

variable {S : Set (Relations.Arrow C)} {i : D ⟶ C}

/-- Lift the apex and the family of legs along the full inclusion.
Full faithfulness on all parameter spaces reflects the comparison. -/
lemma liftLimit [C.Quasicategory] [D.Quasicategory] (hi : LocalImage S i)
    (g : J ⟶ D) (b : Vertex (cones (g ≫ i))) (hb : IsLimit _ b)
    (loc : Local S b.val.1) : ∃ d, IsLimit g d := by
  obtain ⟨x,hx⟩ := Reflection.local_lift hi loc
  have full : Classes.FullFamilies i := fun v => Classes.lift_family hi v
  let P := 𝟙_ SSet.{u}
  obtain ⟨w,e,l,r⟩ := full_diagrams (J := J) full (SSet.const (X := P) b.val.2)
    (SSet.const (obj J x)) (SSet.const (Named g))
    (by rw [startLeg,const_comp,obj_map i J hx])
    (by rw [endLeg,const_comp,named_map])
  let a := pack (f := diagonal J D) (g := fixedDiagram g) (SSet.const x) w
    (by rw [l,const_comp]) (by rw [r,fixedDiagram,← constName,comp_const])
  let d : Vertex (cones g) := a.app _ PUnit.unit
  have hd : MappingPointwise.imageCone i g d b := by
    constructor
    · change b.val.1 = i.app _ ((SSet.const (X := P) x).app (Opposite.op ⦋0⦌) PUnit.unit)
      simpa using hx.symm
    · have he := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit
      simp at he
      exact he.symm
  have := Classes.inclusion_mono hi
  have := mono_diagrams (J := J) (i := i)
  refine ⟨d,(limitCriterion _ _).mpr ?_⟩
  intro z U
  exact (bij_square _ _ _ _ (compareImage (T := U) i hd z) (push_bij full _ _)
    (push_bij (full_diagrams full) _ _)).mpr ((limitCriterion _ _).mp hb _ U)


open SSet.HomotopyCategory

lemma localRetract [C.Quasicategory] {x y : Vertex C} (hy : Local S y)
    (split : ∀ U : SSet.{u}, ∃ (a : Hom U x y) (b : Hom U y x), a ≫ b = 𝟙 _) :
    Local S x := by
  intro v hv
  let e := Edge.mk' v
  apply (orth_iff e x).mpr
  intro U
  obtain ⟨a,b,ab⟩ := split U
  have h := (orth_iff e y).mp (hy v hv) U
  let k := homMk (e.map (diagonal U C))
  constructor
  · intro m n eq
    change k ≫ m = k ≫ n at eq
    have p : m ≫ a = n ≫ a := h.1 (by
      change k ≫ m ≫ a = k ≫ n ≫ a
      rw [← Category.assoc,eq,Category.assoc])
    simpa only [Category.assoc,ab,Category.comp_id] using congrArg (· ≫ b) p
  · intro m
    obtain ⟨n,hn⟩ := h.2 (m ≫ a)
    change k ≫ n = m ≫ a at hn
    refine ⟨n ≫ b,?_⟩
    change k ≫ n ≫ b = m
    rw [← Category.assoc,hn,Category.assoc,ab,Category.comp_id]

lemma localLimit [C.Quasicategory] [D.Quasicategory] (L : C ⟶ D)
    (hi : LocalImage S i) (hu : UnitProperty S L i)
    (hf : ∀ j : Vertex J, Local S (f.app _ j)) (hc : IsLimit f c) :
    Local S c.val.1 := by
  obtain ⟨H,s,t,h⟩ := hu
  let u : UnitData C := ⟨L ≫ i,H,s,t⟩
  have hr (x : Vertex C) : Good (u.R.app _ (component u.H x)) :=
    good_map i (Classes.unit_inversion L hi ⟨H,s,t,h⟩ _ (h x))
  have hf' : Good (component (u.diagram J).H (Named f)) := by
    apply Pointwise.detect
    intro j
    rw [u.diagram_point,MotRotation.Inverse.evalName]
    exact Classes.unit_local H s t (fun y => hi.1 (L.app _ y)) h _ (hf j)
  apply localRetract (hi.1 (L.app _ c.val.1))
  intro U
  let x := c.val.1
  let a := u.η U (x := x) rfl
  have surj := ((u.diagram J).pre_bij (T := U) (obj_map u.R J (x := x) rfl)
    (u.good_post J hr _) hf').2
  obtain ⟨p,hp⟩ := surj (compareCone U f c x (𝟙 _))
  obtain ⟨b,hb⟩ := ((limitCriterion _ _).mp hc (u.atObj x) U).2 p
  refine ⟨a,b,((limitCriterion _ _).mp hc x U).1 ?_⟩
  refine Eq.trans ?_ hp
  rw [← hb]
  unfold compareCone
  rw [push_mul _ _ rfl,Category.assoc]
  exact congrArg (· ≫ push (diagonal J C) rfl rfl b ≫ coneLeg U f c) (u.diag_η J U rfl)

lemma limitsOfLocal [C.Quasicategory] [D.Quasicategory] (L : C ⟶ D)
    (hi : LocalImage S i) (hu : UnitProperty S L i) (g : J ⟶ D)
    (amb : ∃ b, IsLimit (g ≫ i) b) : ∃ d, IsLimit g d := by
  obtain ⟨b,hb⟩ := amb
  exact liftLimit hi g b hb (localLimit L hi hu (fun j => hi.1 (g.app _ j)) hb)


open MotRelations.Transport
open MotRelationsCells.Transport (equiv_of_good)
open MotRelationsCells.Param (flip_zero)

/-- Read the inverse comparison with the identity as a pointwise invertible unit. -/
lemma unitOfIdentity [C.Quasicategory] {R : C ⟶ C}
    (h : NaturallyEquivalent R (𝟙 C)) :
    ∃ H : C ⟶ Arr C, H ≫ src C = 𝟙 C ∧ H ≫ tgt C = R ∧
      ∀ x, Good (component H x) := by
  obtain ⟨j⟩ := h
  obtain ⟨b,hb⟩ := Pointwise.representative j.inv
  let a := Pointwise.flip C C 1 b.edge
  have ha : (Pointwise.flip C C 1).symm a = b.edge := Equiv.symm_apply_apply _ _
  have := diagZeroMono C
  refine ⟨a,?_,?_,?_⟩
  · have l := flip_ends a 1
    rw [ha,b.src_eq] at l
    change Pointwise.flip C C 0 (Named (𝟙 C)) = a ≫ src C ≫ diagonal Δ[0] C at l
    rw [flip_zero,← Category.assoc a,cancel_mono] at l
    exact l.symm
  · have l := flip_ends a 0
    rw [ha,b.tgt_eq] at l
    change Pointwise.flip C C 0 (Named R) = a ≫ tgt C ≫ diagonal Δ[0] C at l
    rw [flip_zero,← Category.assoc a,cancel_mono] at l
    exact l.symm
  · intro x
    have k : Good b.edge := (good_iff b).mpr (by rw [hb]; exact ⟨j.hom,j.inv_hom_id,j.hom_inv_id⟩)
    have p := good_map (MappingCore.evaluate C x) k
    rw [← ha,eval_flip] at p
    exact p

lemma mapsOfIdentity [C.Quasicategory] {R : C ⟶ C}
    (h : NaturallyEquivalent R (𝟙 C)) (x y : Vertex C) :
    MotKan.SphereIso (onMaps R x y) := by
  obtain ⟨H,s,t,g⟩ := unitOfIdentity h
  rw [← t]
  exact via_unit H s x y (equiv_of_good _ (g x)) (equiv_of_good _ (g y))

lemma pushEquiv [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (h : CategoricalEquivalence q) {x y : Vertex C} {z w : Vertex D}
    (s : q.app _ x = z) (t : q.app _ y = w) :
    Function.Bijective (push (T := T) q s t) := by
  obtain ⟨r,a,b⟩ := h
  have l := mapsOfIdentity a x y
  have k := mapsOfIdentity b (q.app _ x) (q.app _ y)
  rw [onMaps_comp] at l k
  obtain ⟨p,ep,hp⟩ := maps_congr s t (cancel_middle _ _ _ l k)
  exact (weak_iff p (fun _ => push q s t)
    (fun _ d => (push_cls _ _ _ d (by rw [Category.assoc,ep,Category.assoc])).symm)).mp hp T

lemma alongEquivalence [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (h : CategoricalEquivalence q) (hc : IsLimit f c) :
    ∃ b, IsLimit (f ≫ q) b := by
  let b := (MotMappingPointwise.mapCone f q).app _ c
  have im : MappingPointwise.imageCone q f c b := ⟨rfl,rfl⟩
  refine ⟨b,(limitCriterion _ _).mpr ?_⟩
  intro z U
  have image (x : Vertex C) : Function.Bijective (compareCone U _ b (q.app _ x)) :=
    (bij_square _ _ _ _ (compareImage (T := U) q im x) (pushEquiv h _ _)
      (pushEquiv (MotRotation.actionEquivalence J h) _ _)).mp
        ((limitCriterion _ _).mp hc x U)
  obtain ⟨r,_,hr⟩ := h
  obtain ⟨H,s,t,g⟩ := unitOfIdentity hr
  let u : UnitData D := ⟨r ≫ q,H,s,t⟩
  let a := u.η U (x := z) rfl
  let d := (u.diagram J).η U (obj_map u.R J (x := z) rfl)
  have ia : IsIso a := u.iso _ (g z)
  have id' : IsIso d := (u.diagram J).iso _ (u.good_diag J z (g z))
  refine (bij_square (compareCone U _ b (u.atObj z)) (compareCone U _ b z)
    (fun p => a ≫ p) (fun p => d ≫ p) ?_ (bij_pre a _) (bij_pre d _)).mp (image (r.app _ z))
  intro p
  unfold compareCone
  rw [push_mul _ _ rfl,Category.assoc]
  exact congrArg (· ≫ push (diagonal J D) rfl rfl p ≫ coneLeg U _ b) (u.diag_η J U rfl).symm


lemma bijPost {A : Type u} [Category.{u} A] {x y : A} (a : x ⟶ y) [IsIso a] (z : A) :
    Function.Bijective (fun b : z ⟶ x => b ≫ a) :=
  ⟨fun _ _ h => (cancel_mono a).mp h,fun b => ⟨b ≫ inv a,by simp⟩⟩

open MotMappingPointwise (pt readSimplex readGood)

lemma changeLeg [C.Quasicategory] {g : J ⟶ C} (e : NaturallyEquivalent f g)
    (hc : IsLimit f c) : ∃ b, IsLimit g b := by
  obtain ⟨j⟩ := e
  obtain ⟨a,ha⟩ := Pointwise.representative j.hom
  obtain ⟨p,hp,l,r⟩ := MotRotation.realizeEdge a
  change p ≫ src _ = SSet.const (Named f) at l
  change p ≫ tgt _ = SSet.const (Named g) at r
  have good : Good (readSimplex p) := by rw [hp,good_iff,ha]; exact ⟨j.inv,j.hom_inv_id,j.inv_hom_id⟩
  obtain ⟨m,ml,mr⟩ := Comparison.compose (SSet.const c.val.2) p ((endLeg _ f c).trans l.symm)
  let h := m ≫ edgeRestriction _ 1
  have hs : h ≫ src _ = SSet.const (obj J c.val.1) := by
    unfold h; rw [(faceEnds _).1,ml,startLeg]
  have ht : h ≫ tgt _ = SSet.const (Named g) := by
    unfold h; rw [(faceEnds _).2.1,mr,r]
  let w := pack (f := diagonal J C) (g := fixedDiagram g) (SSet.const c.val.1) h
    (by rw [hs,const_comp]) (by rw [ht,show fixedDiagram g = SSet.const (X := C) (Named g) from (constName C g).symm,comp_const])
  let d : Vertex (cones g) := w.app _ PUnit.unit
  have de : d.val.1 = c.val.1 := by
    change (SSet.const (X := pt) c.val.1).app (Opposite.op ⦋0⦌) PUnit.unit = _
    simp
  have dl : SSet.const (X := pt) d.val.2 = h := MotRelationsCells.Classes.decode_const h
  refine ⟨d,(limitCriterion _ _).mpr ?_⟩
  intro z U
  let k := read (toUnit U ≫ p)
    (by rw [Category.assoc,l,comp_const] : _ = SSet.const (Named f))
    (by rw [Category.assoc,r,comp_const] : _ = SSet.const (Named g))
  have ik : IsIso k := (good_iff _).mp (readGood p good U)
  have step (x : Vertex C) (v : U ⟶ Arr (Mapping J C))
      (s : v ≫ src _ = SSet.const (obj J x)) (t : v ≫ tgt _ = SSet.const (Named g))
      (ex : x = c.val.1) (ev : v = toUnit U ≫ h) :
      Function.Bijective (fun b : Hom U z x => push (diagonal J C) rfl rfl b ≫ read v s t) := by
    subst x
    have eq : coneLeg U f c ≫ k = read v s t := by
      unfold coneLeg k
      apply read_triangle (toUnit U ≫ m)
      · rw [Category.assoc,ml,comp_const]
      · rw [Category.assoc,mr]
      · rw [ev,Category.assoc]
    rw [← eq]
    simpa only [Function.comp_def,compareCone,Category.assoc] using
      (bijPost k (mk (obj U (obj J z)))).comp ((limitCriterion _ _).mp hc z U)
  exact step _ _ (startLeg U g d) (endLeg U g d) de (by rw [← dl,comp_const])

lemma limitsEquiv [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (h : CategoricalEquivalence q) (lim : ∀ f : J ⟶ C, ∃ c, IsLimit f c)
    (g : J ⟶ D) : ∃ d, IsLimit g d := by
  obtain ⟨r,a,b⟩ := h
  obtain ⟨c,hc⟩ := lim (g ≫ r)
  obtain ⟨d,hd⟩ := alongEquivalence (q := q) ⟨r,a,b⟩ hc
  exact changeLeg (by simpa only [Category.assoc,Category.comp_id] using
    MotRotation.precompose g b) hd

open Mot.Extension

theorem presentationLimits_conditional : StableLimits.Expected.presentationLimits.{u} := by
  intro C D x j p J hJ f
  obtain ⟨_,q,_,hq,_⟩ := p.presheaf
  obtain ⟨_,_,_,_,i,hi,hu⟩ := p.reflection
  have smallB := p.smallB
  have hop : Small.{u} (Extension.base p.B).op.N :=
    small_of_injective (SSet.N.opEquiv (X := Extension.base p.B)).injective
  have := MotMappingCore.spaces.{u}.1
  have : (Extension.base p.H).Quasicategory := p.presentable.1.choose_spec.1
  have : (Extension.base D).Quasicategory := p.reflection.1.1.choose_spec.1
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin J.N
  have smallJ : Small.{u} J.N := small_of_injective e.injective
  exact limitsOfLocal p.L hi hu f (limitsEquiv hq
    ((MotMappingPointwise.pointwise _ hop).1 J smallJ) (f ≫ i))

end GeoVolumeTwo.MotStableLimits

universe v8_closure_a4a151a4421ffc49_u0
theorem _root_.«GeoVolumeTwo».«MotStableLimits».«presentationLimits» : _root_.«GeoVolumeTwo».«Mot».«StableLimits».«Expected».«presentationLimits».{v8_closure_a4a151a4421ffc49_u0} :=
  @_root_.«GeoVolumeTwo».«MotStableLimits».«presentationLimits_conditional».{v8_closure_a4a151a4421ffc49_u0}
