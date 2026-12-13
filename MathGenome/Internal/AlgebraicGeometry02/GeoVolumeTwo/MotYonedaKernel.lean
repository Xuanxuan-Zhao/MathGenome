import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaKernel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotYoneda
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.KernelInterface

open MonoidalClosed
open GeoVolumeTwo.MotMappingCore
open GeoVolumeTwo.MotMappingExistence SSet
variable {K T B : SSet.{u+1}}

lemma smallN (h : FunctorToTypes.Small.{u} K) : Small.{u} K.N := by
  have hs (n : ℕ) : Small.{u} (K.nonDegenerate n) := by
    have := h (op ⦋n⦌)
    infer_instance
  apply small_of_surjective (f := fun z : Σ n : ℕ, K.nonDegenerate n => N.mk _ z.2.property)
  intro z
  exact ⟨⟨z.dim, z.simplex, z.nonDegenerate⟩, rfl⟩

lemma smallOpposite (h : Small.{u} B.N) : Small.{u} B.op.N :=
  smallN (fun m => by exact smallLevels h m)

lemma smallProduct (h : FunctorToTypes.Small.{u} K) (g : FunctorToTypes.Small.{u} T) :
    FunctorToTypes.Small.{u} (K ⊗ T) := by
  intro m
  have := h m
  have ht := g m
  change Small.{u} (K.obj m × T.obj m)
  infer_instance

lemma smallDelta (n : SimplexCategory) :
    FunctorToTypes.Small.{u} (stdSimplex.{u+1}.obj n) :=
  fun _ => small_of_injective stdSimplex.objEquiv.injective

abbrev families (p q : T ⟶ Mapping K Spaces.{u}) :=
  {e : T ⟶ Mapping Δ[1] (Mapping K Spaces.{u}) //
    e ≫ evalAt _ 1 0 = p ∧ e ≫ evalAt _ 1 1 = q}

set_option maxHeartbeats 650000 in
lemma smallFamilies (h : FunctorToTypes.Small.{u} K) (g : FunctorToTypes.Small.{u} T)
    (p q : T ⟶ Mapping K Spaces.{u}) : Small.{u} (families p q) := by
  let L := K ⊗ (Δ[1] ⊗ T)
  have hs : FunctorToTypes.Small.{u} L := smallProduct h (smallProduct (smallDelta _) g)
  let x : Vertex L → Space.{u} := fun v =>
    if stdSimplex.obj₀Equiv v.2.1 = 0 then ((uncurry p).app _ (v.1,v.2.2)).ob 0
    else ((uncurry q).app _ (v.1,v.2.2)).ob 0
  have endpoint (e : families p q) (i : Fin 2) :
      (K ◁ MappingCore.atEnd i T) ≫ uncurry (uncurry e.val) =
        uncurry (e.val ≫ evalAt _ 1 i) := by
    rw [← uncurry_natural_left, end_uncurry]
  have hx (e : families p q) (v : Vertex L) :
      ((uncurry (uncurry e.val)).app _ v).ob 0 = x v := by
    obtain ⟨a,b,t⟩ := v
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    have eq := endpoint e i
    fin_cases i
    · erw [e.property.1] at eq
      have r := congrArg (fun z : Vertex Spaces.{u} => z.ob 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌)) (show Vertex (K ⊗ T) from (a,t)))
      exact r
    · erw [e.property.2] at eq
      have r := congrArg (fun z : Vertex Spaces.{u} => z.ob 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌)) (show Vertex (K ⊗ T) from (a,t)))
      exact r
  have := smallMaps hs x
  let encode : families p q → {r : L ⟶ Spaces.{u} // ∀ v : Vertex L, (r.app _ v).ob 0 = x v} :=
    fun e => ⟨_, hx e⟩
  exact small_of_injective (f := encode) fun _ _ eq =>
    Subtype.ext (uncurry_injective (uncurry_injective (congrArg Subtype.val eq)))

open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingEnriched
open scoped SSet.modelCategoryQuillen

/-- Turn the space of points in the coherent nerve into the actual Kan complex. -/
lemma points (pt Y : Vertex Spaces.{u}) (h : Diagram.objectSpace pt = 𝟙_ SSet) :
    ∃ r : mappingSpace pt Y ⟶ SSet.uliftFunctor.{u+1,u}.obj (Diagram.objectSpace Y),
      WeakEquivalence r := by
  obtain ⟨e,he⟩ := (homSpaces pt Y).2
  have iso : Mapping (Diagram.objectSpace pt) (Diagram.objectSpace Y) ≅ Diagram.objectSpace Y := by
    rw [h]
    exact MonoidalClosed.unitIsoSelf (X := Diagram.objectSpace Y)
  exact ⟨_, weakPostIso he (SSet.uliftFunctor.mapIso iso)⟩

lemma comparePoints {M : SSet.{u+1}} [M.KanComplex] (pt Y : Vertex Spaces.{u})
    (h : Diagram.objectSpace pt = 𝟙_ SSet) (e : M ⟶ mappingSpace pt Y)
    (he : WeakEquivalence e) :
    ∃ r : mappingSpace pt Y ⟶ SSet.uliftFunctor.{u+1,u}.obj (Diagram.objectSpace Y),
      WeakEquivalence r ∧ WeakEquivalence (e ≫ r) := by
  have := (homSpaces pt Y).1
  have : (Diagram.objectSpace Y).KanComplex := (Y.ob 0).property
  have := liftKan (Diagram.objectSpace Y)
  obtain ⟨r,hr⟩ := points pt Y h
  exact ⟨r,hr,(weakIso _).mpr (((weakIso e).mp he).comp ((weakIso r).mp hr))⟩

open Diagram
/-- The section over twisted arrows is universal if its distinguished
points are initial among presheaves equipped with a point at b. -/
def UniversalSection (j : B ⟶ presheaves B) : Prop :=
  ∃ (pt : Vertex Spaces.{u}), objectSpace pt = 𝟙_ SSet ∧
  ∃ s : ∀ n : ℕ, B _⦋n+n+1⦌ → (Mapping Δ[1] Spaces.{u}) _⦋n⦌,
    (∀ (n m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌) (d : ⦋n+n+1⦌ ⟶ ⦋m+m+1⦌),
      leftHalf n ≫ d = SimplexCategory.rev.map a ≫ leftHalf m →
      rightHalf n ≫ d = a ≫ rightHalf m →
      ∀ z, s n (B.map d.op z) = (Mapping Δ[1] Spaces.{u}).map a.op (s m z)) ∧
    (∀ n z, (evalAt _ 1 0).app _ (s n z) = (SSet.const (X := B) pt).app _ (B.map (rightHalf n).op z)) ∧
    (∀ n z, (evalAt _ 1 1).app _ (s n z) =
      (uncurry (𝟙 (presheaves B))).app _
        (SSet.opObjEquiv.symm (B.map (leftHalf n).op z), j.app _ (B.map (rightHalf n).op z))) ∧
    ∀ b : Vertex B,
      ∃ c : Vertex (paths (SSet.const pt) (evaluate Spaces.{u}
          (SSet.opObjEquiv.symm b))),
        c.val.1 = j.app _ b ∧ c.val.2 = s 0 (B.σ 0 b) ∧
        ∀ d, Contractible (mappingSpace c d)

theorem representsOfUniversal {j : B ⟶ presheaves B} (h : UniversalSection j) :
    represents j := by
  obtain ⟨pt,hpt,s,nat,src,tgt,hi⟩ := h
  refine ⟨pt,hpt,s,nat,src,tgt,?_⟩
  intro b F
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  obtain ⟨c,hc,hs,init⟩ := hi b
  let ev := evaluate Spaces.{u} (SSet.opObjEquiv.symm b)
  have a := MappingUniversal.col pt ev F c init
  unfold MappingUniversal.inc MappingUniversal.fiberAt MappingUniversal.foot MappingUniversal.bar at a
  rw [MappingUniversal.constVertex, hc, hs] at a
  obtain ⟨e,t,he,ht⟩ := a
  have := Pointwise.mappingKan (j.app _ b) F
  obtain ⟨r,hr,hr'⟩ := comparePoints pt (ev.app _ F) hpt e he
  exact ⟨e,t,r,he,hr,hr',ht⟩


end GeoVolumeTwo.MotYoneda

open CategoryTheory MonoidalCategory Opposite MonoidalClosed CartesianMonoidalCategory
namespace GeoVolumeTwo.MotYoneda
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.KernelInterface
open GeoVolumeTwo.MotMappingCore Pointwise Comparison MappingUniversal
open GeoVolumeTwo.MotMappingCopowers GeoVolumeTwo.MotKan
open scoped SSet.modelCategoryQuillen

section
variable {A C D : SSet.{u}}

lemma weakCancelPost [A.KanComplex] [C.KanComplex] [D.KanComplex]
    (f : A ⟶ C) (g : C ⟶ D) (hg : WeakEquivalence g) :
    WeakEquivalence (f ≫ g) ↔ WeakEquivalence f := by
  rw [weakIso,weakIso] at *
  constructor
  · intro h
    constructor
    · have t := h.1
      rwa [compZero,Function.Bijective.of_comp_iff' hg.1] at t
    · intro n x
      have t := h.2 n x
      rwa [groupComp,Function.Bijective.of_comp_iff' (hg.2 _ _)] at t
  · exact fun h => h.comp hg

lemma triangleWeak [A.KanComplex] [C.Quasicategory] {x y : Vertex C}
    {a b : A ⟶ mappingSpace x y} (u v : A ⟶ Tri C)
    (d : u ≫ edgeRestriction C 1 = a ≫ forgetEndpoints _ _)
    (e : v ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _)
    (l : u ≫ edgeRestriction C 2 = v ≫ edgeRestriction C 2)
    (r : u ≫ edgeRestriction C 0 = v ≫ edgeRestriction C 0) :
    WeakEquivalence a ↔ WeakEquivalence b := by
  have := mappingKan x y
  rw [weakIso,weakIso]
  apply moveIso
  apply compareTriangles u v d e r (fst _ _ ≫ u ≫ edgeRestriction C 2)
  · rw [SSet.ι₀_fst_assoc]
  · rw [SSet.ι₁_fst_assoc,l]
  · rw [Category.assoc,← (faceEnds u).1,d,
      (MappingUniversal.mem a).1,SSet.comp_const]
  · rw [Category.assoc,← Category.assoc u,(faceEnds u).2.2,Category.assoc]

def mapBetween (p : A ⟶ C) (x y : Vertex A) :
    mappingSpace x y ⟶ mappingSpace (p.app _ x) (p.app _ y) :=
  restrictTo (forgetEndpoints _ _ ≫ act p)
    (by
      have h := (MappingUniversal.mem (𝟙 (mappingSpace x y))).1
      rw [Category.id_comp] at h
      rw [src,ev,← show src A = evalAt A 1 0 from rfl,h,SSet.const_comp])
    (by
      have h := (MappingUniversal.mem (𝟙 (mappingSpace x y))).2
      rw [Category.id_comp] at h
      rw [tgt,ev,← show tgt A = evalAt A 1 1 from rfl,h,SSet.const_comp])

lemma mapBetween_forget (p : A ⟶ C) (x y : Vertex A) :
    mapBetween p x y ≫ forgetEndpoints _ _ = forgetEndpoints x y ≫ act p := rfl

lemma fullyFaithful_iff (p : A ⟶ C) :
    fullyFaithful p ↔ ∀ x y : Vertex A, WeakEquivalence (mapBetween p x y) := by
  constructor
  · intro h x y
    obtain ⟨e,w,k⟩ := h x y
    rwa [show mapBetween p x y = e from mapExt w.symm]
  · exact fun h x y => ⟨_,mapBetween_forget p x y,h x y⟩
end

section
variable {A C D : SSet.{u}}

def pointAction (q : A ⟶ D) (x y : Vertex A) (v : Vertex D)
    (w : Vertex (Arr D)) : Prop :=
  ∃ (a : mappingSpace x y ⟶ mappingSpace v (q.app _ y))
    (u : mappingSpace x y ⟶ Tri D), WeakEquivalence a ∧
    u ≫ edgeRestriction D 2 = SSet.const w ∧
    u ≫ edgeRestriction D 0 = forgetEndpoints x y ≫ act q ∧
    u ≫ edgeRestriction D 1 = a ≫ forgetEndpoints _ _

lemma pointAction_iff [A.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (p : A ⟶ C) (q : C ⟶ D) (x y : Vertex A) (v : Vertex D) (w : Vertex (Arr D))
    (h : pointAction q (p.app _ x) (p.app _ y) v w) :
    pointAction (p ≫ q) x y v w ↔ WeakEquivalence (mapBetween p x y) := by
  obtain ⟨a,t,ha,hl,hr,hd⟩ := h
  let f := mapBetween p x y
  have := mappingKan x y
  have := mappingKan (p.app _ x) (p.app _ y)
  have := mappingKan v (q.app _ (p.app _ y))
  have l : (f ≫ t) ≫ edgeRestriction D 2 = SSet.const w := by
    rw [Category.assoc,hl,SSet.comp_const]
  have r : (f ≫ t) ≫ edgeRestriction D 0 = forgetEndpoints x y ≫ act (p ≫ q) := by
    rw [Category.assoc,hr,← Category.assoc,mapBetween_forget,Category.assoc]
    unfold act
    rw [CategoryTheory.Functor.map_comp]
  have d : (f ≫ t) ≫ edgeRestriction D 1 = (f ≫ a) ≫ forgetEndpoints _ _ := by
    rw [Category.assoc,hd,Category.assoc]
  rw [← weakCancelPost f a ha]
  constructor
  · rintro ⟨b,u,hb,l',r',d'⟩
    exact (triangleWeak (a := b) (b := f ≫ a) u (f ≫ t) d' d
      (l'.trans l.symm) (r'.trans r.symm)).mp hb
  · exact fun h => ⟨f ≫ a,f ≫ t,h,l,r,d⟩

end

/-- The universal-element criterion for a space-valued functor, before
specializing to either variable of the mapping-space bifunctor. -/
lemma initial_iff_pointAction {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (v : Vertex D) (q : C ⟶ D) (c : Vertex (paths (SSet.const v) q)) :
    (∀ d, Contractible (mappingSpace c d)) ↔
      ∀ y : Vertex C, pointAction q c.val.1 y v c.val.2 := by
  constructor
  · intro h y
    have a := MappingUniversal.col v q y c h
    unfold MappingUniversal.inc fiberAt at a
    rw [constVertex] at a
    exact a
  · intro h
    apply MotMappingExistence.initialOfComparison v q c
    intro y
    unfold MappingUniversal.inc fiberAt
    rw [constVertex]
    exact h y

/-- If the universal element of q at p(x) is still universal after
restriction to A, the hom maps out of x are equivalences, and conversely. -/
lemma fullyFaithfulAt_iff {A C D : SSet.{u}} [A.Quasicategory] [C.Quasicategory]
    [D.Quasicategory] (p : A ⟶ C) (q : C ⟶ D) (v : Vertex D)
    (c : Vertex (paths (SSet.const v) q)) (d : Vertex (paths (SSet.const v) (p ≫ q)))
    (hc : c.val.1 = p.app _ d.val.1) (hd : c.val.2 = d.val.2)
    (hi : ∀ z, Contractible (mappingSpace c z)) :
    (∀ z, Contractible (mappingSpace d z)) ↔
      ∀ y : Vertex A, WeakEquivalence (mapBetween p d.val.1 y) := by
  rw [initial_iff_pointAction]
  have k := (initial_iff_pointAction _ _ c).mp hi
  rw [hc,hd] at k
  exact forall_congr' fun y => pointAction_iff _ _ _ _ _ _ (k (p.app _ y))

/-- Initiality at the same identity section before and after restriction
gives the Yoneda triangles and the equivalence on induced hom maps. -/
theorem bridge : KernelInterface.Expected.bridge.{u} := by
  intro B instB _small j pt s data under universal
  obtain ⟨unit, natural, source, target⟩ := data
  refine ⟨representsOfUniversal ⟨pt, unit, s, natural, source, target, universal⟩,
    (fullyFaithful_iff j).mpr ?_⟩
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  intro b
  obtain ⟨d, db, dt, di⟩ := under b
  obtain ⟨c, cb, ct, ci⟩ := universal b
  have maps := (fullyFaithfulAt_iff j (Diagram.evaluate Spaces.{u} (SSet.opObjEquiv.symm b))
    pt c d (cb.trans (congrArg (j.app _) db.symm)) (ct.trans dt.symm) ci).mp di
  rw [db] at maps
  exact maps

end GeoVolumeTwo.MotYoneda

namespace GeoVolumeTwo.MotYoneda
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.KernelInterface
namespace Twisted

open SimplexCategory
abbrev twice (n : SimplexCategory) := ⦋n.len + n.len + 1⦌

variable {n m l : SimplexCategory}

lemma halves (i : Index (twice n)) :
    (∃ k, i = (leftHalf n.len).toOrderHom k) ∨
    (∃ k, i = (rightHalf n.len).toOrderHom k) := by
  have hi : i.val < n.len + n.len + 1 + 1 := i.isLt
  by_cases h : i.val < n.len+1
  · exact .inl ⟨⟨_,h⟩,Fin.ext rfl⟩
  · refine .inr ⟨⟨i.val - (n.len+1),?_⟩,Fin.ext ?_⟩
    · change _ < n.len + 1
      omega
    · change _ = n.len + 1 + (i.val - (n.len+1))
      omega

lemma ext {a b : twice n ⟶ twice m}
    (hl : leftHalf n.len ≫ a = leftHalf n.len ≫ b)
    (hr : rightHalf n.len ≫ a = rightHalf n.len ≫ b) : a = b := by
  ext : 2
  funext i
  rcases halves (n := n) i with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact congrArg (fun f : n ⟶ twice m => f.toOrderHom k) hl
  · exact congrArg (fun f : n ⟶ twice m => f.toOrderHom k) hr

def pairVal (f g : n ⟶ m) (i : Index (twice n)) : Index (twice m) :=
  if h : i.val < n.len+1 then
    (leftHalf m.len).toOrderHom (f.toOrderHom ⟨i.val,h⟩)
  else
    (rightHalf m.len).toOrderHom (g.toOrderHom ⟨i.val-(n.len+1),by
      have hi : i.val < n.len + n.len + 1 + 1 := i.isLt
      omega⟩)

@[simp] lemma pairVal_left (f g : n ⟶ m) (i : Index n) :
    pairVal f g ((leftHalf n.len).toOrderHom i) =
      (leftHalf m.len).toOrderHom (f.toOrderHom i) := by
  unfold pairVal
  erw [dite_eq_left i.isLt]
  rfl

@[simp] lemma pairVal_right (f g : n ⟶ m) (i : Index n) :
    pairVal f g ((rightHalf n.len).toOrderHom i) =
      (rightHalf m.len).toOrderHom (g.toOrderHom i) := by
  unfold pairVal
  erw [dite_eq_right (show ¬ n.len+1+i.val < n.len+1 from by omega)]
  congr 2
  exact Fin.ext (Nat.add_sub_cancel_left _ _)

lemma separated (i j : Index n) :
    (leftHalf n.len).toOrderHom i < (rightHalf n.len).toOrderHom j := by
  change i.val < n.len+1+j.val
  omega

def pair (f g : n ⟶ m) : twice n ⟶ twice m :=
  Hom.mk ⟨pairVal f g,by
    intro i j h
    rcases halves (n := n) i with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases halves (n := n) j with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp only [pairVal_left,pairVal_right]
    · exact f.toOrderHom.monotone (show i ≤ j from h)
    · exact (separated _ _).le
    · exact False.elim ((separated j i).not_ge h)
    · apply (rightHalf m.len).toOrderHom.monotone
      apply g.toOrderHom.monotone
      exact Nat.le_of_add_le_add_left (show n.len+1+i.val ≤ n.len+1+j.val from h)⟩

lemma left_pair (f g : n ⟶ m) : leftHalf n.len ≫ pair f g = f ≫ leftHalf m.len := by
  ext : 2
  funext i
  exact pairVal_left f g i

lemma right_pair (f g : n ⟶ m) : rightHalf n.len ≫ pair f g = g ≫ rightHalf m.len := by
  ext : 2
  funext i
  exact pairVal_right f g i

lemma pair_id (n : SimplexCategory) : pair (𝟙 n) (𝟙 n) = 𝟙 (twice n) := by
  apply ext <;> simp [left_pair,right_pair]

lemma pair_comp (f g : n ⟶ m) (u v : m ⟶ l) :
    pair (f ≫ u) (g ≫ v) = pair f g ≫ pair u v := by
  apply ext
  · rw [left_pair,← Category.assoc,left_pair,Category.assoc,Category.assoc,left_pair]
  · rw [right_pair,← Category.assoc,right_pair,Category.assoc,Category.assoc,right_pair]

def double : SimplexCategory ⥤ SimplexCategory where
  obj := twice
  map f := pair (rev.map f) f
  map_id n := by rw [rev.map_id]; exact pair_id _
  map_comp f g := by rw [rev.map_comp]; exact pair_comp _ _ _ _

lemma unique (a : n ⟶ m) (d : twice n ⟶ twice m)
    (l : leftHalf n.len ≫ d = rev.map a ≫ leftHalf m.len)
    (r : rightHalf n.len ≫ d = a ≫ rightHalf m.len) : d = double.map a :=
  ext (l.trans (left_pair _ _).symm) (r.trans (right_pair _ _).symm)

def tw (B : SSet.{u}) : SSet.{u} := double.op ⋙ B

def source (B : SSet.{u}) : tw B ⟶ B.op where
  app n := B.map (leftHalf n.unop.len).op
  naturality := by
    intro n m a
    change B.map (pair (rev.map a.unop) a.unop).op ≫ B.map (leftHalf m.unop.len).op =
      B.map (leftHalf n.unop.len).op ≫ B.map (rev.map a.unop).op
    rw [← B.map_comp,← B.map_comp,← op_comp,left_pair,op_comp]
    rfl

def target (B : SSet.{u}) : tw B ⟶ B where
  app n := B.map (rightHalf n.unop.len).op
  naturality := by
    intro n m a
    change B.map (pair (rev.map a.unop) a.unop).op ≫ B.map (rightHalf m.unop.len).op =
      B.map (rightHalf n.unop.len).op ≫ B.map a
    rw [← B.map_comp,← B.map_comp,← op_comp,right_pair,op_comp]
    rfl

def projection (B : SSet.{u}) : tw B ⟶ B.op ⊗ B :=
  CartesianMonoidalCategory.lift (source B) (target B)

def identityAt {B : SSet.{u}} (b : Vertex B) : Vertex (tw B) := B.σ 0 b

lemma source_identityAt {B : SSet.{u}} (b : Vertex B) :
    (source B).app _ (identityAt b) = SSet.opObjEquiv.symm b :=
  by
    change B.map (leftHalf 0).op (B.map (σ 0).op b) = b
    rw [← ConcreteCategory.comp_apply, ← B.map_comp, ← op_comp,
      show leftHalf 0 ≫ σ 0 = 𝟙 _ by subsingleton, op_id, B.map_id]; rfl

lemma target_identityAt {B : SSet.{u}} (b : Vertex B) :
    (target B).app _ (identityAt b) = b :=
  by
    change B.map (rightHalf 0).op (B.map (σ 0).op b) = b
    rw [← ConcreteCategory.comp_apply, ← B.map_comp, ← op_comp,
      show rightHalf 0 ≫ σ 0 = 𝟙 _ by subsingleton, op_id, B.map_id]; rfl

open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence
open Diagram
variable {B : SSet.{u+1}}

lemma small (h : Small.{u} B.N) : Small.{u} (tw B).N :=
  smallN (fun n => smallLevels h (double.op.obj n))

/-- The objects used to specify a candidate mapping-space bifunctor. -/
structure Kernel (B : SSet.{u+1}) where
  hom : B.op ⊗ B ⟶ Spaces.{u}
  pt : Vertex Spaces.{u}
  unit : objectSpace pt = 𝟙_ SSet
  sectionMap : tw B ⟶ Mapping Δ[1] Spaces.{u}
  start : sectionMap ≫ evalAt _ 1 0 = SSet.const pt
  finish : sectionMap ≫ evalAt _ 1 1 = projection B ≫ hom

namespace Kernel
variable (H : Kernel B)

def embed : B ⟶ presheaves B := curry H.hom

lemma uncurry_embed : uncurry H.embed = H.hom := uncurry_curry _

lemma action : (B.op ◁ H.embed) ≫ uncurry (𝟙 (presheaves B)) = H.hom := by
  rw [← uncurry_natural_left,Category.comp_id,H.uncurry_embed]

lemma applyComp {X Y Z : SSet.{v}} {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    (h : p ≫ q = r) {m} (x : X.obj m) : q.app m (p.app m x) = r.app m x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h m) x

lemma value (a b : Vertex B) :
    (evaluate Spaces.{u} (SSet.opObjEquiv.symm a)).app _ (H.embed.app _ b) =
    H.hom.app _ (SSet.opObjEquiv.symm a,b) := by
  refine Eq.trans ?_ (applyComp H.action (m := op ⦋0⦌) (SSet.opObjEquiv.symm a,b))
  change (uncurry (𝟙 (presheaves B))).app _
    ((SSet.const (X := 𝟙_ SSet) (SSet.opObjEquiv.symm a)).app _ PUnit.unit,H.embed.app _ b) = _
  rw [MappingUniversal.constVertex]
  rfl

lemma endpoints (b : Vertex B) :
    (evalAt _ 1 0).app _ (H.sectionMap.app _ (identityAt b)) = H.pt ∧
    (evalAt _ 1 1).app _ (H.sectionMap.app _ (identityAt b)) =
      (evaluate Spaces.{u} (SSet.opObjEquiv.symm b)).app _ (H.embed.app _ b) := by
  constructor
  · exact (applyComp H.start (identityAt b)).trans (MappingUniversal.constVertex _ _)
  · rw [H.value,applyComp H.finish]
    change H.hom.app _ ((source B).app _ (identityAt b), (target B).app _ (identityAt b)) = _
    rw [source_identityAt, target_identityAt]

def pointed (b : Vertex B) :
    Vertex (paths (SSet.const H.pt) (evaluate Spaces.{u} (SSet.opObjEquiv.symm b)
      (J := B.op))) :=
  ⟨(H.embed.app _ b,H.sectionMap.app _ (identityAt b)),by
    apply Prod.ext
    · exact (MappingUniversal.constVertex H.pt _).trans (H.endpoints b).1.symm
    · exact (H.endpoints b).2.symm⟩

def IsUniversal : Prop :=
  ∀ b : Vertex B, ∀ d, Contractible (mappingSpace (H.pointed b) d)

theorem universalSection (h : H.IsUniversal) : UniversalSection H.embed := by
  refine ⟨H.pt,H.unit,fun n z => H.sectionMap.app (op ⦋n⦌) z, ?_,?_,?_,
    fun b => ⟨H.pointed b,rfl,rfl,h b⟩⟩
  · intro n m a d hl hr z
    rw [unique a d hl hr]
    exact NatTrans.naturality_apply H.sectionMap a.op z
  · intro n z
    have e : H.sectionMap ≫ evalAt _ 1 0 = target B ≫ SSet.const H.pt := by
      rw [H.start,SSet.comp_const]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋n⦌)) z
  · intro n z
    exact (applyComp H.finish (m := op ⦋n⦌) z).trans
      (applyComp H.action (m := op ⦋n⦌) ((projection B).app _ z)).symm

/-- Pull back the pointed object along the proposed embedding. -/
def under (b : Vertex B) :
    Vertex (paths (SSet.const H.pt)
      (H.embed ≫ evaluate Spaces.{u} (SSet.opObjEquiv.symm b))) :=
  ⟨(b,H.sectionMap.app _ (identityAt b)),by
    apply Prod.ext
    · exact (MappingUniversal.constVertex H.pt b).trans (H.endpoints b).1.symm
    · exact (H.endpoints b).2.symm⟩

def RepresentsMaps : Prop :=
  ∀ b : Vertex B, ∀ d, Contractible (mappingSpace (H.under b) d)

theorem fullyFaithful_iff [B.Quasicategory] (h : H.IsUniversal) :
    fullyFaithful H.embed ↔ H.RepresentsMaps := by
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  rw [MotYoneda.fullyFaithful_iff]
  exact forall_congr' fun b =>
    (fullyFaithfulAt_iff H.embed _ H.pt (H.pointed b) (H.under b) rfl rfl (h b)).symm

theorem yoneda [B.Quasicategory] (h : H.IsUniversal) (r : H.RepresentsMaps) :
    represents H.embed ∧ fullyFaithful H.embed :=
  ⟨representsOfUniversal (H.universalSection h), (H.fullyFaithful_iff h).mpr r⟩

end Kernel
end Twisted
end GeoVolumeTwo.MotYoneda
namespace GeoVolumeTwo.MotYoneda.Twisted
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.KernelInterface
open SimplexCategory SSet

namespace Filling
variable {n m l : SimplexCategory} {C : SSet.{u}}

abbrev Faces (n : SimplexCategory) := Finset (Index n)
def supp (a : m ⟶ n) : Faces n := Finset.univ.image a.toOrderHom

lemma mem_supp (a : m ⟶ n) (i : Index n) :
    i ∈ supp a ↔ ∃ j, a.toOrderHom j = i := by simp [supp]

lemma supp_pre (a : m ⟶ n) (b : l ⟶ m) : supp (b ≫ a) ⊆ supp a := by
  intro i h
  obtain ⟨j,rfl⟩ := (mem_supp _ _).mp h
  exact (mem_supp _ _).mpr ⟨b.toOrderHom j,rfl⟩

/-- A simplicial map on the union of the faces satisfying D. -/
structure Partial (C : SSet.{u}) (D : Faces n → Prop) where
  get : ∀ {m : SimplexCategory} (a : m ⟶ n), D (supp a) → C.obj (op m)
  pre : ∀ {m l : SimplexCategory} (a : m ⟶ n) (b : l ⟶ m) h k,
    get (b ≫ a) h = C.map b.op (get a k)

def Closed (D : Faces n → Prop) := ∀ ⦃s t⦄, s ⊆ t → D t → D s

variable {D : Faces n → Prop}


/-- Pair a missing face with the face obtained by inserting one vertex.
The choice may depend on the intersection with the control set R. -/
structure Rule (n : SimplexCategory) where
  R : Faces n
  choose : Faces n → Index n
  outside : ∀ t, choose t ∉ R
  outer : Prop

namespace Rule
variable (r : Rule n)
def atFace (s : Faces n) := r.choose (s ∩ r.R)
def rank (s : Faces n) := s.card + (s ∩ r.R).card

lemma erase (s : Faces n) : s.erase (r.atFace s) ∩ r.R = s ∩ r.R := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => r.outside _ (e ▸ h.2),h.1⟩,h.2⟩⟩

lemma sub {s t : Faces n} (h : t ⊆ insert (r.atFace s) s) : t ∩ r.R ⊆ s ∩ r.R := by
  intro i w
  obtain ⟨a,b⟩ := Finset.mem_inter.mp w
  exact Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp (h a)).resolve_left
    (fun e => r.outside _ (e ▸ b)),b⟩
end Rule

structure Match (D : Faces n → Prop) (r : Rule n) : Prop where
  closed : Closed D
  add : ∀ s, D s → D (insert (r.atFace s) s)
  internal : ∀ s, ¬D s →
    (r.outer ∨ ∃ a ∈ s, a < r.atFace s) ∧ (∃ b ∈ s, r.atFace s < b)

variable {r : Rule n}

lemma Match.step (h : Match D r) (s : Faces n) (hs : ¬ D s)
    (mi : ∀ t, ¬D t → r.rank s ≤ r.rank t) :
    r.atFace s ∉ s ∧
    ∀ t, t ⊆ insert (r.atFace s) s → (D t ↔ ¬ s ⊆ t) := by
  have rem (t : Faces n) (ht : ¬ D t) : ¬ D (t.erase (r.atFace t)) := by
    intro w
    have e : r.atFace (t.erase (r.atFace t)) = r.atFace t := congrArg r.choose (r.erase t)
    have z := h.add _ w
    rw [e,Finset.insert_erase_eq_insert] at z
    exact ht (h.closed (Finset.subset_insert _ _) z)
  have out : r.atFace s ∉ s := by
    intro w
    have l := mi _ (rem s hs)
    unfold Rule.rank at l
    rw [Finset.card_erase_of_mem w,r.erase] at l
    have := Finset.card_pos.mpr ⟨_,w⟩
    omega
  refine ⟨out,fun t sub => ⟨fun w a => hs (h.closed a w),fun k => ?_⟩⟩
  by_contra bad
  have st : t ⊂ insert (r.atFace s) s :=
    ⟨sub, fun a => k ((Finset.subset_insert _ _).trans a)⟩
  have ct := Finset.card_lt_card st
  rw [Finset.card_insert_of_notMem out] at ct
  have l := mi _ bad
  unfold Rule.rank at l
  have eq : t ∩ r.R = s ∩ r.R := Finset.eq_of_subset_of_card_le (r.sub sub) (by omega)
  have w : r.atFace t = r.atFace s := congrArg r.choose eq
  have sub' : t.erase (r.atFace t) ⊆ s := by
    rw [w]
    intro a ha
    obtain ⟨u,v⟩ := Finset.mem_erase.mp ha
    exact (Finset.mem_insert.mp (sub v)).resolve_left u
  have lt := Finset.card_lt_card (show t.erase (r.atFace t) ⊂ s from
    ⟨sub', fun v => k (v.trans (Finset.erase_subset _ _))⟩)
  have v := mi _ (rem t bad)
  unfold Rule.rank at v
  rw [r.erase,eq] at v
  omega

lemma Match.grow (h : Match D r) (s : Faces n)
    (cell : ∀ t, t ⊆ insert (r.atFace s) s → (D t ↔ ¬ s ⊆ t)) :
    Match (fun t => D t ∨ t ⊆ insert (r.atFace s) s) r := by
  refine ⟨fun _ _ a w => w.imp (h.closed a) (a.trans ·),?_,
    fun t w => h.internal t (fun e => w (.inl e))⟩
  intro t w
  by_cases ht : D t
  · exact .inl (h.add _ ht)
  have sub := w.resolve_left ht
  have k := not_not.mp (mt (cell t sub).mpr ht)
  have eq : t ∩ r.R = s ∩ r.R := Finset.Subset.antisymm (r.sub sub)
    (Finset.inter_subset_inter k (Finset.Subset.refl _))
  right
  rw [show r.atFace t = r.atFace s from congrArg r.choose eq]
  exact Finset.insert_subset (Finset.mem_insert_self _ _) sub
lemma Partial.add (a : Partial C D) (h : Closed D) (s : Faces n)
    (f : ∀ {m : SimplexCategory} (b : m ⟶ n), supp b ⊆ s → C.obj (op m))
    (nat : ∀ {m l : SimplexCategory} (b : m ⟶ n) (c : l ⟶ m) u v,
      f (c ≫ b) u = C.map c.op (f b v))
    (agree : ∀ {m : SimplexCategory} (b : m ⟶ n) u v, f b u = a.get b v) :
    ∃ z : Partial C (fun t => D t ∨ t ⊆ s),
      (∀ {m : SimplexCategory} (b : m ⟶ n) (v : D (supp b)), z.get b (.inl v) = a.get b v) ∧
      ∀ {m : SimplexCategory} (b : m ⟶ n) (v : supp b ⊆ s), z.get b (.inr v) = f b v := by
  classical
  let g {m : SimplexCategory} (b : m ⟶ n) (w : D (supp b) ∨ supp b ⊆ s) :=
    if v : D (supp b) then a.get b v else f b (w.resolve_left v)
  have old {m : SimplexCategory} (b : m ⟶ n) (v : D (supp b)) : g b (.inl v) = a.get b v :=
    dite_eq_left v
  have new {m : SimplexCategory} (b : m ⟶ n) (u : supp b ⊆ s) : g b (.inr u) = f b u := by
    unfold g
    split
    · exact (agree _ _ _).symm
    · rfl
  refine ⟨⟨g,?_⟩,old,new⟩
  intro m l b c u v
  rcases v with v|v
  · exact (old _ (h (supp_pre b c) v)).trans
      ((a.pre b c _ v).trans (congrArg (C.map c.op) (old b v).symm))
  · exact (new _ ((supp_pre b c).trans v)).trans
      ((nat b c _ v).trans (congrArg (C.map c.op) (new b v).symm))

variable {B : SSet.{u}}

def Over (a : Partial C D) (p : C ⟶ B) (x : B.obj (op n)) :=
  ∀ {m : SimplexCategory} (b : m ⟶ n) (w : D (supp b)), p.app _ (a.get b w) = B.map b.op x

def Lifts (p : C ⟶ B) (outer : Prop) :=
  ∀ {d : ℕ} (i : Fin (d+1)), (outer ∨ 0 < i) → i < Fin.last d →
    HasLiftingProperty Λ[d,i].ι p

lemma Partial.horn (a : Partial C D) {p : C ⟶ B} {x : B.obj (op n)}
    (w : Over a p x) {d : ℕ} (f : ⦋d⦌ ⟶ n)
    (i : Fin (d+1)) (lift : HasLiftingProperty Λ[d,i].ι p)
    (dom : ∀ {m : SimplexCategory} (g : m ⟶ ⦋d⦌),
      D (supp (g ≫ f)) ↔ stdSimplex.objEquiv.{u}.symm g ∈ (Λ[d,i]).obj (op m)) :
    ∃ y : C _⦋d⦌, p.app _ y = B.map f.op x ∧
      ∀ {m : SimplexCategory} (g : m ⟶ ⦋d⦌) (h : D (supp (g ≫ f))),
        C.map g.op y = a.get (g ≫ f) h := by
  let r : (Λ[d,i] : SSet) ⟶ C := {
    app m := ↾fun x => a.get (stdSimplex.objEquiv x.val ≫ f)
      ((dom _).mpr (by rw [Equiv.symm_apply_apply]; exact x.property))
    naturality := by
      intro k m b
      ext x
      exact a.pre (stdSimplex.objEquiv x.val ≫ f) b.unop _ _ }
  let b := SSet.yonedaEquiv.symm (B.map f.op x)
  have sq : CommSq r Λ[d,i].ι p b := by
    constructor
    ext m g
    change p.app _ (a.get _ _) = b.app m g.val
    rw [w,op_comp,B.map_comp]
    rfl
  have e := sq.fac_right
  rw [← SSet.yonedaEquiv.symm_apply_apply sq.lift,SSet.yonedaEquiv_symm_comp] at e
  refine ⟨SSet.yonedaEquiv sq.lift,SSet.yonedaEquiv.symm.injective e,?_⟩
  intro m g h
  let t : (Λ[d,i] : SSet.{u}).obj (op m) := ⟨_, (dom g).mp h⟩
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op m)) t
  have v := NatTrans.naturality_apply sq.lift g.op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))
  rw [stdSimplex.map_apply,Equiv.apply_symm_apply,Quiver.Hom.unop_op,Category.comp_id] at v
  exact v.symm.trans k
def cover {s : Faces n} {d : ℕ} (e : Fin (d+1) ≃o s) : ⦋d⦌ ⟶ n :=
  Hom.mk ((OrderHom.Subtype.val _).comp e.toOrderEmbedding.toOrderHom)

def factor {s : Faces n} {d : ℕ} (e : Fin (d+1) ≃o s) (b : m ⟶ n)
    (h : supp b ⊆ s) : m ⟶ ⦋d⦌ :=
  Hom.mk ⟨fun i => e.symm ⟨b.toOrderHom i,h ((mem_supp b _).mpr ⟨i,rfl⟩)⟩,
    fun _ _ k => e.symm.monotone (b.toOrderHom.monotone k)⟩

lemma factor_spec {s : Faces n} {d : ℕ} (e : Fin (d+1) ≃o s) (b : m ⟶ n)
    (h : supp b ⊆ s) : factor e b h ≫ cover e = b := by
  ext : 2
  funext i
  exact congrArg Subtype.val (e.apply_symm_apply
    ⟨b.toOrderHom i,h ((mem_supp b _).mpr ⟨i,rfl⟩)⟩)

lemma cover_mem {s : Faces n} {d : ℕ} (e : Fin (d+1) ≃o s) (b : m ⟶ ⦋d⦌)
    (j : Fin (d+1)) :
    (e j).val ∈ supp (b ≫ cover e) ↔ j ∈ Set.range b.toOrderHom := by
  rw [mem_supp]
  exact exists_congr fun i => ⟨fun h => e.injective (Subtype.ext h),fun h =>
    congrArg (fun x => (e x).val) h⟩

lemma horn_domain {t : Faces n} {z : Index n} (out : z ∉ t)
    (cell : ∀ s, s ⊆ insert z t → (D s ↔ ¬ t ⊆ s))
    {d : ℕ} (e : Fin (d+1) ≃o (insert z t : Faces n))
    (i : Fin (d+1)) (hi : (e i).val = z) (g : m ⟶ ⦋d⦌) :
    D (supp (g ≫ cover e)) ↔ stdSimplex.objEquiv.{u}.symm g ∈ (Λ[d,i]).obj (op m) := by
  have sub : supp (g ≫ cover e) ⊆ insert z t := by
    intro a ha
    obtain ⟨j,rfl⟩ := (mem_supp _ _).mp ha
    exact (e (g.toOrderHom j)).property
  rw [cell _ sub, mem_horn_iff]
  apply not_congr
  change t ⊆ _ ↔ Set.range g.toOrderHom ∪ {i} = Set.univ
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro k j
    rcases Finset.mem_insert.mp (e j).property with a|a
    · exact .inr (e.injective (Subtype.ext (a.trans hi.symm)))
    · exact .inl ((cover_mem e g j).mp (k a))
  · intro k a ha
    obtain ⟨j,hj⟩ := e.surjective ⟨a,Finset.mem_insert_of_mem ha⟩
    have eq : (e j).val = a := congrArg Subtype.val hj
    rw [← eq,cover_mem]
    exact (k j).resolve_right (fun h => out (by rw [← hi,← show j = i from h,eq]; exact ha))

lemma Partial.attach (a : Partial C D) (h : Closed D)
    {p : C ⟶ B} {x : B.obj (op n)} (w : Over a p x) {outer : Prop} (hp : Lifts p outer)
    {t : Faces n} {z : Index n} (out : z ∉ t)
    (cell : ∀ s, s ⊆ insert z t → (D s ↔ ¬ t ⊆ s))
    (lo : outer ∨ ∃ i ∈ t, i < z) (hi : ∃ j ∈ t, z < j) :
    ∃ b : Partial C (fun s => D s ∨ s ⊆ insert z t), Over b p x ∧
      ∀ {m : SimplexCategory} (g : m ⟶ n) (v : D (supp g)), b.get g (.inl v) = a.get g v := by
  let e : Fin (t.card+1) ≃o (insert z t : Faces n) :=
    Finset.orderIsoOfFin _ (Finset.card_insert_of_notMem out)
  obtain ⟨i,eq⟩ := e.surjective ⟨z, Finset.mem_insert_self _ _⟩
  have l : outer ∨ 0 < i := by
    apply lo.imp_right
    intro lo
    obtain ⟨k,hk,lt⟩ := lo
    obtain ⟨j,hj⟩ := e.surjective ⟨k,Finset.mem_insert_of_mem hk⟩
    apply lt_of_le_of_lt (Fin.zero_le j)
    rw [← e.lt_iff_lt,hj,eq]
    exact lt
  have r : i < Fin.last t.card := by
    obtain ⟨k,hk,lt⟩ := hi
    obtain ⟨j,hj⟩ := e.surjective ⟨k,Finset.mem_insert_of_mem hk⟩
    apply lt_of_lt_of_le _ (Fin.le_last j)
    rw [← e.lt_iff_lt,hj,eq]
    exact lt
  obtain ⟨y,py,hy⟩ := a.horn w (cover e) i (hp i l r)
    (horn_domain out cell e i (congrArg Subtype.val eq))
  obtain ⟨b,old,new⟩ := a.add h _ (fun b k => C.map (factor e b k).op y)
    (by
      intro m l b c u v
      have eq : factor e (c ≫ b) u = c ≫ factor e b v := rfl
      rw [eq,op_comp,C.map_comp]
      rfl)
    (by
      intro m b u v
      have k : D (supp (factor e b u ≫ cover e)) := by rw [factor_spec]; exact v
      rw [hy _ k]
      exact (show ∀ (f : m ⟶ n) (w : f = b) (hf : D (supp f)), a.get f hf = a.get b v from
        by rintro _ rfl _; rfl) _ (factor_spec _ _ _) k)
  refine ⟨b,?_,old⟩
  intro m g hg
  rcases hg with k|k
  · rw [old _ k,w _ k]
  · rw [new _ k,NatTrans.naturality_apply,py,← ConcreteCategory.comp_apply,← B.map_comp,
      ← op_comp,factor_spec]

open scoped Classical in
theorem relative {D : Faces n → Prop} (a : Partial C D) (h : Match D r)
    {p : C ⟶ B} {x : B.obj (op n)} (w : Over a p x) (hp : Lifts p r.outer) :
    ∃ y : C.obj (op n), p.app _ y = x ∧ ∀ {m : SimplexCategory} (b : m ⟶ n) (k : D (supp b)),
      C.map b.op y = a.get b k := by
  classical
  by_cases z : D (supp (𝟙 n))
  · refine ⟨a.get _ z,by simpa using w (𝟙 n) z,fun b k => ?_⟩
    have e := (a.pre (𝟙 n) b (h.closed (supp_pre _ _) z) z).symm
    simpa only [Category.comp_id] using e
  let missing := Finset.univ.filter (fun s => ¬D s)
  obtain ⟨s,hs,mi⟩ := Finset.exists_min_image missing r.rank
    ⟨supp (𝟙 n),Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩⟩
  have bad := (Finset.mem_filter.mp hs).2
  obtain ⟨out,cell⟩ := h.step s bad (fun t k => mi t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩))
  obtain ⟨l,r⟩ := h.internal s bad
  obtain ⟨b,wb,hb⟩ := a.attach h.closed w hp out cell l r
  obtain ⟨y,py,hy⟩ := relative b (h.grow s cell) wb hp
  exact ⟨y,py,fun g k => (hy g (.inl k)).trans (hb g k)⟩
termination_by (Finset.univ.filter (fun s => ¬D s)).card
decreasing_by
  apply Finset.card_lt_card
  refine ⟨Finset.monotone_filter_right _ (fun t _ k u => k (.inl u)),fun e => ?_⟩
  exact (Finset.mem_filter.mp (e hs)).2 (.inr (Finset.subset_insert _ _))

theorem extend [C.Quasicategory] (a : Partial C D) (h : Match D r) (hn : ¬r.outer) :
    ∃ y : C.obj (op n), ∀ {m : SimplexCategory} (b : m ⟶ n) (k : D (supp b)),
      C.map b.op y = a.get b k := by
  let p := CartesianMonoidalCategory.toUnit C
  have hp : Lifts p r.outer := by
    intro d i lo hi
    refine ⟨fun {f _} _ => ?_⟩
    obtain ⟨g,hg⟩ := Quasicategory.hornFilling (lo.resolve_left hn) hi f
    exact ⟨⟨g,hg.symm,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  obtain ⟨y,_,e⟩ := relative a h (p := p) (x := PUnit.unit) (fun _ _ => rfl) hp
  exact ⟨y,e⟩

end Filling

namespace Horn
variable {n m : SimplexCategory}

def left (i : Index n) := (leftHalf n.len).toOrderHom i.rev
def right (i : Index n) := (rightHalf n.len).toOrderHom i
lemma lr (i j : Index n) : left i < right j := separated _ _
lemma left_inj {i j : Index n} : left i = left j ↔ i = j := by
  constructor
  · intro h
    have e := congrArg Fin.val h
    exact Fin.rev_injective (Fin.ext e)
  · exact congrArg left
lemma right_inj {i j : Index n} : right i = right j ↔ i = j := by
  constructor
  · intro h
    exact Fin.ext (Nat.add_left_cancel (show n.len+1+i.val = n.len+1+j.val from congrArg Fin.val h))
  · exact congrArg right

lemma left_last (n : SimplexCategory) : left (n := n) (Fin.last n.len) = 0 := by
  apply Fin.ext
  change (Fin.last n.len).rev.val = 0
  simp

lemma casesLR (i : Index (twice n)) : (∃ k : Index n, i = left k) ∨ (∃ k : Index n, i = right k) := by
  rcases halves i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact .inl ⟨j.rev,by rw [left,Fin.rev_rev]⟩
  · exact .inr ⟨j,rfl⟩

lemma double_left (a : n ⟶ m) (i : Index n) :
    (double.map a).toOrderHom (left i) = left (a.toOrderHom i) := by
  change pairVal (rev.map a) a _ = _
  erw [left,pairVal_left (rev.map a) a i.rev,rev_map_apply,Fin.rev_rev]; rfl

lemma double_right (a : n ⟶ m) (i : Index n) :
    (double.map a).toOrderHom (right i) = right (a.toOrderHom i) := pairVal_right _ _ _

def retract (s : Finset (Index n)) (h : s.Nonempty) : n ⟶ n :=
  let t (x : Index n) := insert (s.min' h) (s.filter (· ≤ x))
  Hom.mk ⟨fun x => (t x).max' (Finset.insert_nonempty _ _), by
    intro x y le
    apply Finset.max'_le
    intro j hj
    apply Finset.le_max'
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Finset.mem_insert_self _ _
    obtain ⟨v,w⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨v,le_trans w le⟩)⟩

lemma retract_mem (s : Finset (Index n)) (h : s.Nonempty) (x : Index n) :
    (retract s h).toOrderHom x ∈ s := by
  let t := insert (s.min' h) (s.filter (· ≤ x))
  exact (Finset.insert_subset (s.min'_mem h) (Finset.filter_subset _ _))
    (t.max'_mem (Finset.insert_nonempty _ _))

lemma retract_fixed (s : Finset (Index n)) (h : s.Nonempty) (x : Index n) (hx : x ∈ s) :
    (retract s h).toOrderHom x = x := by
  let t := insert (s.min' h) (s.filter (· ≤ x))
  change t.max' (Finset.insert_nonempty _ _) = x
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact s.min'_le _ hx
    · exact (Finset.mem_filter.mp hj).2
  · exact Finset.le_max' t _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,le_rfl⟩))
end Horn
end GeoVolumeTwo.MotYoneda.Twisted
namespace GeoVolumeTwo.MotYoneda.Twisted
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.KernelInterface
open SimplexCategory SSet
attribute [local implicit_reducible] double
namespace Horn
open Filling
variable {n m l : SimplexCategory}

def Allowed (i : Option (Index n)) (s : Faces (twice n)) : Prop :=
  (i.isSome = true ∧ ∀ j : Index n, left j ∉ s) ∨ (∀ j : Index n, right j ∉ s) ∨
    ∃ j : Index n, some j ≠ i ∧ left j ∉ s ∧ right j ∉ s

lemma allowed_closed (i : Option (Index n)) : Closed (Allowed i) := by
  intro s t h w
  rcases w with ⟨t,w⟩|w|⟨j,u,a,b⟩
  · exact .inl ⟨t,fun k e => w k (h e)⟩
  · exact .inr (.inl (fun k e => w k (h e)))
  · exact .inr (.inr ⟨j,u,fun e => a (h e),fun e => b (h e)⟩)

def rule (i : Index n) (hi : i < Fin.last n.len) : Rule (twice n) where
  R := {0}
  choose s := if 0 ∈ s then left i else right i
  outside := by
    intro t
    have lp : 0 < left i := Nat.sub_pos_of_lt (Nat.succ_lt_succ hi)
    simp only [Finset.mem_singleton]
    split
    · exact lp.ne'
    · exact (lp.trans (lr _ _)).ne'
  outer := False

lemma rule_at (i : Index n) (hi : i < Fin.last n.len) (s : Faces (twice n)) :
    (rule i hi).atFace s = if 0 ∈ s then left i else right i := by
  simp [Rule.atFace,rule]

lemma matchAllowed (i : Index n) (hi : i < Fin.last n.len) :
    Match (Allowed (some i)) (rule i hi) := by
  have lp : 0 < left i := by
    change 0 < i.rev.val
    rw [Fin.val_rev]
    exact Nat.sub_pos_of_lt (Nat.succ_lt_succ hi)
  have rp : 0 < right i := lp.trans (lr _ _)
  refine ⟨allowed_closed _,?_,?_⟩
  · intro s h
    rw [rule_at]
    simp only [Allowed,Option.isSome_some,true_and,ne_eq,Option.some.injEq] at h ⊢
    rcases h with w|w|⟨j,u,a,b⟩
    · have k := w (Fin.last n.len)
      rw [left_last] at k
      rw [ite_eq_right k]
      exact .inl (fun j e => (Finset.mem_insert.mp e).elim (lr j i).ne (w j))
    · by_cases k : 0 ∈ s
      · rw [ite_eq_left k]
        exact .inr (.inl (fun j e => (Finset.mem_insert.mp e).elim (lr i j).ne' (w j)))
      · rw [ite_eq_right k]
        refine .inr (.inr ⟨Fin.last n.len,hi.ne',?_,?_⟩)
        · rw [left_last]
          exact fun e => (Finset.mem_insert.mp e).elim rp.ne k
        · exact fun e => (Finset.mem_insert.mp e).elim (fun z => hi.ne' (right_inj.mp z)) (w _)
    · right; right
      refine ⟨j,u,fun e => ?_,fun e => ?_⟩
      · have k := (Finset.mem_insert.mp e).resolve_right a
        split at k
        · exact u (left_inj.mp k)
        · exact (lr _ _).ne k
      · have k := (Finset.mem_insert.mp e).resolve_right b
        split at k
        · exact (lr _ _).ne' k
        · exact u (right_inj.mp k)
  · intro s w
    rw [rule_at]
    simp only [Allowed,Option.isSome_some,true_and,ne_eq,Option.some.injEq] at w
    have l : ∃ j : Index n, left j ∈ s := by
      by_contra! k
      exact w (.inl k)
    have r : ∃ j : Index n, right j ∈ s := by
      by_contra! k
      exact w (.inr (.inl k))
    obtain ⟨j,hj⟩ := l
    obtain ⟨k,hk⟩ := r
    by_cases z : 0 ∈ s
    · rw [ite_eq_left z]
      exact ⟨.inr ⟨_,z,lp⟩,⟨_,hk,lr _ _⟩⟩
    · rw [ite_eq_right z]
      refine ⟨.inr ⟨_,hj,lr _ _⟩,⟨right (n := n) (Fin.last n.len),?_,?_⟩⟩
      · by_contra y
        exact w (.inr (.inr ⟨_,hi.ne',by rw [left_last]; exact z,y⟩))
      · exact Nat.add_lt_add_left hi _

def used (s : Faces (twice n)) : Faces n :=
  Finset.univ.filter fun j => left j ∈ s ∨ right j ∈ s

lemma mem_used (s : Faces (twice n)) (i : Index n) :
    i ∈ used s ↔ left i ∈ s ∨ right i ∈ s := by simp [used]

lemma nonempty (g : m ⟶ twice n) : (used (n := n) (supp g)).Nonempty := by
  have w := (mem_supp g _).mpr ⟨0,rfl⟩
  rcases casesLR (n := n) (g.toOrderHom 0) with ⟨j,h⟩|⟨j,h⟩
  · exact ⟨j,(mem_used _ _).mpr (.inl (h ▸ w))⟩
  · exact ⟨j,(mem_used _ _).mpr (.inr (h ▸ w))⟩

def trim (g : m ⟶ twice n) : n ⟶ n := retract _ (nonempty (n := n) g)

lemma fixes (g : m ⟶ twice n) (r : n ⟶ n)
    (h : ∀ j ∈ used (n := n) (supp g), r.toOrderHom j = j) :
    g ≫ double.map r = g := by
  ext : 2
  funext i
  change (double.map r).toOrderHom (g.toOrderHom i) = _
  rcases casesLR (n := n) (g.toOrderHom i) with ⟨j,k⟩|⟨j,k⟩
  · rw [k,double_left,h _ ((mem_used _ _).mpr (.inl ((mem_supp _ _).mpr ⟨i,k⟩)))]
  · rw [k,double_right,h _ ((mem_used _ _).mpr (.inr ((mem_supp _ _).mpr ⟨i,k⟩)))]

lemma trim_comp (g : m ⟶ twice n) : g ≫ double.map (trim (n := n) g) = g :=
  fixes g _ (retract_fixed _ _)

lemma used_map (g : m ⟶ twice l) (z : l ⟶ n) (i : Index l)
    (h : i ∈ used (n := l) (supp g)) :
    z.toOrderHom i ∈ used (n := n) (supp (g ≫ double.map z)) := by
  rw [mem_used] at h ⊢
  rcases h with h|h
  · obtain ⟨j,hj⟩ := (mem_supp _ _).mp h
    left
    apply (mem_supp _ _).mpr
    exact ⟨j, (congrArg (double.map z).toOrderHom hj).trans (double_left z i)⟩
  · obtain ⟨j,hj⟩ := (mem_supp _ _).mp h
    right
    apply (mem_supp _ _).mpr
    exact ⟨j, (congrArg (double.map z).toOrderHom hj).trans (double_right z i)⟩

lemma trim_factor (g : m ⟶ twice l) (z : l ⟶ n) :
    (trim (n := l) g ≫ z) ≫ trim (n := n) (g ≫ double.map z) = trim (n := l) g ≫ z := by
  ext : 2
  funext j
  exact retract_fixed _ _ _ (used_map g z _ (retract_mem _ (nonempty (n := l) g) j))

lemma left_strict (n : SimplexCategory) : StrictMono (leftHalf n.len).toOrderHom :=
  fun _ _ h => h

lemma right_strict (n : SimplexCategory) : StrictMono (rightHalf n.len).toOrderHom :=
  fun _ _ h => Nat.add_lt_add_left h _

lemma through {f : l ⟶ n} (hf : StrictMono f.toOrderHom) (g : m ⟶ n)
    (h : ∀ i, ∃ j, f.toOrderHom j = g.toOrderHom i) :
    ∃ a : m ⟶ l, a ≫ f = g := by
  choose b e using h
  refine ⟨Hom.mk ⟨b,fun i j k => hf.le_iff_le.mp ?_⟩,?_⟩
  · rw [e,e]
    exact g.toOrderHom.monotone k
  · ext : 2; exact funext e

lemma left_through (g : m ⟶ twice l) (f : l ⟶ n)
    (h : ∀ j : Index n, right j ∉ supp (g ≫ double.map f)) :
    ∃ a : m ⟶ l, a ≫ leftHalf l.len = g := by
  apply through (left_strict l)
  intro i
  rcases casesLR (n := l) (g.toOrderHom i) with ⟨j,k⟩|⟨j,k⟩
  · exact ⟨_,k.symm⟩
  · exact False.elim (h _ ((mem_supp _ _).mpr ⟨i,
      (congrArg (double.map f).toOrderHom k).trans (double_right f j)⟩))

lemma right_through (g : m ⟶ twice l) (f : l ⟶ n)
    (h : ∀ j : Index n, left j ∉ supp (g ≫ double.map f)) :
    ∃ a : m ⟶ l, a ≫ rightHalf l.len = g := by
  apply through (right_strict l)
  intro i
  rcases casesLR (n := l) (g.toOrderHom i) with ⟨j,k⟩|⟨j,k⟩
  · exact False.elim (h _ ((mem_supp _ _).mpr ⟨i,
      (congrArg (double.map f).toOrderHom k).trans (double_left f j)⟩))
  · exact ⟨_,k.symm⟩

lemma missRight (a : m ⟶ n) (j : Index n) : right j ∉ supp (a ≫ leftHalf n.len) := by
  intro h
  obtain ⟨k,hk⟩ := (mem_supp _ _).mp h
  exact (separated (a.toOrderHom k) j).ne hk

lemma missLeft (a : m ⟶ n) (j : Index n) : left j ∉ supp (a ≫ rightHalf n.len) := by
  intro h
  obtain ⟨k,hk⟩ := (mem_supp _ _).mp h
  exact (separated j.rev (a.toOrderHom k)).ne' hk

def Known (i : Option (Index n)) (f : m ⟶ n) := ∃ j : Index n, some j ≠ i ∧ j ∉ supp f

lemma Known.pre {i : Option (Index n)} {f : m ⟶ n} (h : Known i f) (a : l ⟶ m) : Known i (a ≫ f) := by
  obtain ⟨j,k,r⟩ := h
  exact ⟨j,k,fun v => r (supp_pre f a v)⟩

lemma trim_known {i : Option (Index n)} {g : m ⟶ twice n} (j : Index n) (k : some j ≠ i)
    (u : left j ∉ supp g) (v : right j ∉ supp g) : Known i (trim (n := n) g) := by
  refine ⟨j,k,fun w => ?_⟩
  obtain ⟨b,hb⟩ := (mem_supp _ _).mp w
  have e : j ∈ used (n := n) (supp g) := hb ▸ retract_mem _ (nonempty (n := n) g) b
  exact (mem_used _ _).mp e |>.elim u v

structure Problem (C : SSet.{u}) (i : Option (Index n)) where
  x : C.obj (op n)
  y : C.obj (op n)
  z : ∀ {l : SimplexCategory} (f : l ⟶ n), Known i f → C.obj (op (twice l))
  pre : ∀ {l m : SimplexCategory} (f : l ⟶ n) h (g : m ⟶ l),
    z (g ≫ f) (h.pre g) = C.map (double.map g).op (z f h)
  first : ∀ {l : SimplexCategory} (f : l ⟶ n) (h : Known i f),
    C.map (leftHalf l.len).op (z f h) = C.map (rev.map f).op x
  second : i.isSome = true → ∀ {l : SimplexCategory} (f : l ⟶ n) (h : Known i f),
    C.map (rightHalf l.len).op (z f h) = C.map f.op y

namespace Problem
variable {C : SSet.{u}} {i : Option (Index n)} (P : Problem C i)

lemma restrict {k : SimplexCategory} (f : l ⟶ n) (h : Known i f) (a : k ⟶ l)
    (b : m ⟶ twice k) :
    C.map b.op (P.z (a ≫ f) (h.pre a)) =
      C.map (b ≫ double.map a).op (P.z f h) := by
  rw [P.pre f h a,op_comp,C.map_comp]; rfl

lemma canon (f : l ⟶ n) (h : Known i f) (g : m ⟶ twice l)
    (r : n ⟶ n) (hr : Known i r) (w : (trim (n := l) g ≫ f) ≫ r = trim g ≫ f) :
    C.map g.op (P.z f h) = C.map (g ≫ double.map f).op (P.z r hr) := by
  have v : C.map g.op (P.z ((trim (n := l) g ≫ f) ≫ r) (hr.pre _)) =
      C.map g.op (P.z (trim g ≫ f) (h.pre _)) := by
    congr 2
  rw [P.restrict r hr,P.restrict f h] at v
  rw [double.map_comp,← Category.assoc,trim_comp] at v
  exact v.symm

lemma face_agree (f : l ⟶ n) (h : Known i f) (g : m ⟶ twice l)
    (k : Known i (trim (n := n) (g ≫ double.map f))) :
    C.map g.op (P.z f h) = C.map (g ≫ double.map f).op (P.z _ k) :=
  P.canon _ _ _ _ _ (trim_factor _ _)

lemma key (f : l ⟶ n) (h : Known i f) (g : m ⟶ twice l) :
    Known i (trim (n := n) (g ≫ double.map f)) := by
  obtain ⟨j,k,u⟩ := h
  apply trim_known j k
  · intro v
    obtain ⟨b,hb⟩ := (mem_supp _ _).mp v
    change (double.map f).toOrderHom (g.toOrderHom b) = left j at hb
    rcases casesLR (n := l) (g.toOrderHom b) with ⟨a,ha⟩|⟨a,ha⟩
    · rw [ha,double_left,left_inj] at hb
      exact u ((mem_supp _ _).mpr ⟨a,hb⟩)
    · rw [ha,double_right] at hb
      exact (lr _ _).ne' hb
  · intro v
    obtain ⟨b,hb⟩ := (mem_supp _ _).mp v
    change (double.map f).toOrderHom (g.toOrderHom b) = right j at hb
    rcases casesLR (n := l) (g.toOrderHom b) with ⟨a,ha⟩|⟨a,ha⟩
    · rw [ha,double_left] at hb
      exact (lr _ _).ne hb
    · rw [ha,double_right,right_inj] at hb
      exact u ((mem_supp _ _).mpr ⟨a,hb⟩)

inductive Given {m : SimplexCategory} : (m ⟶ twice n) → C.obj (op m) → Prop
  | left (a : m ⟶ n) : Given (a ≫ leftHalf n.len) (C.map a.op P.x)
  | right (ok : i.isSome = true) (a : m ⟶ n) : Given (a ≫ rightHalf n.len) (C.map a.op P.y)
  | face {l : SimplexCategory} (f : l ⟶ n) (h : Known i f) (g : m ⟶ twice l) :
      Given (g ≫ double.map f) (C.map g.op (P.z f h))

variable {P}

lemma Given.pre {g : m ⟶ twice n} {x : C.obj (op m)} (w : P.Given g x) (b : l ⟶ m) :
    P.Given (b ≫ g) (C.map b.op x) := by
  cases w with
  | left a => rw [← Category.assoc,← ConcreteCategory.comp_apply,← C.map_comp,← op_comp]; exact .left _
  | right ok a => rw [← Category.assoc,← ConcreteCategory.comp_apply,← C.map_comp,← op_comp]; exact .right ok _
  | face f h a =>
    rw [← Category.assoc,← ConcreteCategory.comp_apply,← C.map_comp,← op_comp]
    exact .face _ h _

lemma Given.atLeft {g : m ⟶ twice n} {x : C.obj (op m)} (w : P.Given g x)
    (a : m ⟶ n) (ha : a ≫ leftHalf n.len = g) : x = C.map a.op P.x := by
  have inj (a b : m ⟶ n) (e : a ≫ leftHalf n.len = b ≫ leftHalf n.len) : a = b := by
    ext : 2
    funext j
    exact (left_strict n).injective (congrArg (fun u : m ⟶ twice n => u.toOrderHom j) e)
  cases w with
  | left b => rw [inj a b ha]
  | right ok b => exact False.elim (missLeft b (a.toOrderHom 0).rev (by
      rw [← ha,mem_supp,Horn.left,Fin.rev_rev]; exact ⟨0,rfl⟩))
  | face f h b =>
    obtain ⟨k,rfl⟩ := left_through b f (by rw [← ha]; exact missRight a)
    rw [Category.assoc,show leftHalf _ ≫ double.map f = _ from left_pair (rev.map f) f,
      ← Category.assoc] at ha
    rw [inj _ _ ha,op_comp,C.map_comp,ConcreteCategory.comp_apply,P.first f h,op_comp,C.map_comp]
    rfl

lemma Given.atRight {g : m ⟶ twice n} {x : C.obj (op m)} (ok : i.isSome = true) (w : P.Given g x)
    (a : m ⟶ n) (ha : a ≫ rightHalf n.len = g) : x = C.map a.op P.y := by
  have inj (a b : m ⟶ n) (e : a ≫ rightHalf n.len = b ≫ rightHalf n.len) : a = b := by
    ext : 2
    funext j
    exact (right_strict n).injective (congrArg (fun u : m ⟶ twice n => u.toOrderHom j) e)
  cases w with
  | right ok b => rw [inj a b ha]
  | left b => exact False.elim (missRight b (a.toOrderHom 0) (by
      rw [← ha,mem_supp]; exact ⟨0,rfl⟩))
  | face f h b =>
    obtain ⟨k,rfl⟩ := right_through b f (by rw [← ha]; exact missLeft a)
    rw [Category.assoc,show rightHalf _ ≫ double.map f = _ from right_pair (rev.map f) f,
      ← Category.assoc] at ha
    rw [inj _ _ ha,op_comp,C.map_comp,ConcreteCategory.comp_apply,P.second ok f h,op_comp,C.map_comp]
    rfl

lemma Given.atFace {g : m ⟶ twice n} {x : C.obj (op m)} (w : P.Given g x)
    (h : Known i (trim (n := n) g)) : x = C.map g.op (P.z _ h) := by
  have can : P.Given g (C.map g.op (P.z _ h)) := by
    have z := Given.face (P := P) _ h g
    rw [trim_comp] at z
    exact z
  cases w with
  | left a => exact (can.atLeft _ rfl).symm
  | right ok a => exact (can.atRight ok _ rfl).symm
  | face f v a => exact P.face_agree f v a h

lemma Given.unique {g : m ⟶ twice n} {x y : C.obj (op m)} (w : P.Given g x)
    (v : P.Given g y) : x = y := by
  cases v with
  | left a => exact w.atLeft _ rfl
  | right ok a => exact w.atRight ok _ rfl
  | face f h a =>
    exact (w.atFace (key f h a)).trans (P.face_agree f h a (key f h a)).symm

variable (P)

lemma exists_given (g : m ⟶ twice n) (k : Allowed i (supp g)) : ∃ x, P.Given g x := by
  rcases k with ⟨ok,w⟩|w|⟨j,h,u,v⟩
  · obtain ⟨a,e⟩ := right_through g (𝟙 n) (by rw [double.map_id]; change ∀ j, _ ∉ supp (g ≫ 𝟙 (twice n)); rw [Category.comp_id]; exact w)
    rw [← e]
    exact ⟨_,.right ok _⟩
  · obtain ⟨a,e⟩ := left_through g (𝟙 n) (by rw [double.map_id]; change ∀ j, _ ∉ supp (g ≫ 𝟙 (twice n)); rw [Category.comp_id]; exact w)
    rw [← e]
    exact ⟨_,.left _⟩
  · have e := Given.face (P := P) _ (trim_known j h u v) g
    rw [trim_comp] at e
    exact ⟨_,e⟩

def data : Partial C (Allowed i) where
  get g k := (P.exists_given g k).choose
  pre _a b h k := (P.exists_given _ h).choose_spec.unique ((P.exists_given _ k).choose_spec.pre b)

lemma face_allowed {i : Option (Index n)} (f : m ⟶ n) (h : Known i f) :
    Allowed i (supp (𝟙 (twice m) ≫ double.map f)) := by
      obtain ⟨j,u,v⟩ := h
      refine .inr (.inr ⟨j,u,?_,?_⟩)
      · intro k
        obtain ⟨b,hb⟩ := (mem_supp _ _).mp k
        change (double.map f).toOrderHom b = left j at hb
        rcases casesLR (n := m) b with ⟨c,rfl⟩|⟨c,rfl⟩
        · rw [double_left,left_inj] at hb
          exact v ((mem_supp _ _).mpr ⟨c,hb⟩)
        · rw [double_right] at hb
          exact (lr _ _).ne' hb
      · intro k
        obtain ⟨b,hb⟩ := (mem_supp _ _).mp k
        change (double.map f).toOrderHom b = right j at hb
        rcases casesLR (n := m) b with ⟨c,rfl⟩|⟨c,rfl⟩
        · rw [double_left] at hb
          exact (lr _ _).ne hb
        · rw [double_right,right_inj] at hb
          exact v ((mem_supp _ _).mpr ⟨c,hb⟩)

variable {i : Index n} (P : Problem C (some i))
theorem solve [C.Quasicategory] (hi : i < Fin.last n.len) :
    ∃ z : C.obj (op (twice n)), C.map (leftHalf n.len).op z = P.x ∧
      C.map (rightHalf n.len).op z = P.y ∧
      ∀ {m : SimplexCategory} (f : m ⟶ n) (h : Known (some i) f), C.map (double.map f).op z = P.z f h := by
  obtain ⟨z,hz⟩ := Filling.extend P.data (matchAllowed i hi) (fun h => h)
  have eq {m : SimplexCategory} {g : m ⟶ twice n} {x : C.obj (op m)}
      (w : P.Given g x) (k : Allowed (some i) (supp g)) : C.map g.op z = x :=
    (hz _ k).trans ((P.exists_given _ k).choose_spec.unique w)
  refine ⟨z,?_,?_,?_⟩
  · simpa using eq (.left (𝟙 n)) (.inr (.inl (missRight _)))
  · simpa using eq (.right rfl (𝟙 n)) (.inl ⟨rfl,missLeft _⟩)
  · intro m f h
    have a := face_allowed f h
    simpa using eq (.face f h (𝟙 (twice m))) a

end Problem

lemma known_iff {d : ℕ} (i : Fin (d+1)) (f : m ⟶ ⦋d⦌) :
    Known (n := ⦋d⦌) (some i) f ↔ stdSimplex.objEquiv.{u}.symm f ∈ Λ[d,i].obj (op m) := by
  rw [mem_horn_iff]
  change (∃ j, some j ≠ some i ∧ j ∉ supp f) ↔ Set.range f.toOrderHom ∪ {i} ≠ Set.univ
  simp only [ne_eq,Option.some.injEq,Set.eq_univ_iff_forall,Set.mem_union,Set.mem_range,Set.mem_singleton_iff,
    mem_supp,not_forall,not_or,and_comm]

variable {C : SSet.{u}} {d : ℕ} {i : Fin (d+1)}

def problem (a : (Λ[d,i] : SSet) ⟶ tw C) (b : Δ[d] ⟶ C.op ⊗ C)
    (w : CommSq a Λ[d,i].ι (projection C) b) : Problem (n := ⦋d⦌) C (some i) where
  x := (SSet.yonedaEquiv b).1
  y := (SSet.yonedaEquiv b).2
  z f h := a.app _ ⟨_,(known_iff _ _).mp h⟩
  pre f h g := NatTrans.naturality_apply a g.op ⟨_,(known_iff _ _).mp h⟩
  first := by
    intro l f h
    have z := ConcreteCategory.congr_hom (NatTrans.congr_app w.w (op l))
      (show (Λ[d,i] : SSet.{u}).obj (op l) from ⟨_,(known_iff _ _).mp h⟩)
    have e := NatTrans.naturality_apply b f.op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))
    rw [stdSimplex.map_apply,Equiv.apply_symm_apply,Quiver.Hom.unop_op,Category.comp_id] at e
    exact congrArg Prod.fst (z.trans e)
  second := by
    intro _ l f h
    have z := ConcreteCategory.congr_hom (NatTrans.congr_app w.w (op l))
      (show (Λ[d,i] : SSet.{u}).obj (op l) from ⟨_,(known_iff _ _).mp h⟩)
    have e := NatTrans.naturality_apply b f.op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))
    rw [stdSimplex.map_apply,Equiv.apply_symm_apply,Quiver.Hom.unop_op,Category.comp_id] at e
    exact congrArg Prod.snd (z.trans e)

theorem lifting [C.Quasicategory] (hi : i < Fin.last d) :
    HasLiftingProperty Λ[d,i].ι (projection C) := by
  refine ⟨fun {a b} w => ?_⟩
  obtain ⟨z,x,y,r⟩ := (problem a b w).solve hi
  let c := SSet.yonedaEquiv.symm (show (tw C) _⦋d⦌ from z)
  refine ⟨⟨c,?_,?_⟩⟩
  · ext m t
    obtain ⟨t,ht⟩ := t
    obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    have e := NatTrans.naturality_apply c f.op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))
    rw [stdSimplex.map_apply,Equiv.apply_symm_apply,Quiver.Hom.unop_op,Category.comp_id] at e
    change c.app m _ = (problem a b w).z f ((known_iff i f).mpr ht)
    have ec : SSet.yonedaEquiv c = z := Equiv.apply_symm_apply _ _
    exact e.trans ((congrArg ((tw C).map f.op) ec).trans (r f ((known_iff i f).mpr ht)))
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,show SSet.yonedaEquiv c = _ from Equiv.apply_symm_apply _ _]
    exact Prod.ext x y

end Horn

open GeoVolumeTwo.MotMappingCore Pointwise
open CartesianMonoidalCategory

/-- The twisted arrow projection has every left horn lifting property. -/
theorem leftFibration {C : SSet.{u}} [C.Quasicategory] (d : ℕ)
    (i : Fin (d+1)) (h : i < Fin.last d) :
    HasLiftingProperty Λ[d,i].ι (projection C) := Horn.lifting h

instance projectionInner {C : SSet.{u}} [C.Quasicategory] :
    InnerFibration (projection C) := by
  constructor
  rintro _ _ _ ⟨i,_,h⟩
  exact leftFibration _ _ h

instance twQuasi {C : SSet.{u}} [C.Quasicategory] : (tw C).Quasicategory := by
  have := quasiOp C
  have : (C.op ⊗ C).Quasicategory := productQuasi
  exact quasicategory_of_innerFibration (projection C)

/-- A quasicategory in which all left two-horns extend is a space. -/
lemma kanOfLeftTwo {A : SSet.{u}} [A.Quasicategory]
    (h : HasLiftingProperty Λ[2,0].ι (toUnit A)) : A.KanComplex := by
  apply kanOfGood
  apply all_of_split
  intro f
  let id := A.σ 0 (A.δ 1 f)
  have same : A.δ 1 id = A.δ 1 f := δ_comp_σ_succ_apply 0 _
  obtain ⟨a,l,r⟩ := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm f)
    (SSet.yonedaEquiv.symm id) (by simp only [stdSimplex.δ_comp_yonedaEquiv_symm,same])
  let sq : CommSq a Λ[2,0].ι (toUnit A) (toUnit _) :=
    ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  refine ⟨SSet.yonedaEquiv sq.lift,?_,?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 0 2 (by decide),
      Category.assoc,sq.fac_left,l,Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 0 1 (by decide),
      Category.assoc,sq.fac_left,r,Equiv.apply_symm_apply]

def fiber {C : SSet.{u}} (x y : Vertex C) :=
  fiberProduct (projection C) (SSet.const (X := 𝟙_ SSet) (SSet.opObjEquiv.symm x,y))

lemma fiberKan {C : SSet.{u}} [C.Quasicategory] (x y : Vertex C) :
    (fiber x y).KanComplex := by
  let b := SSet.const (X := 𝟙_ SSet) (Y := C.op ⊗ C) (SSet.opObjEquiv.symm x,y)
  have := unitKan.{u}
  have := leftFibration (C := C) 2 0 (by decide)
  have hin : InnerFibration (second (projection C) b) := by
    constructor
    rintro _ _ _ ⟨j,_,l⟩
    have := leftFibration (C := C) _ j l
    exact (fiberProductSquare (projection C) b).hasLiftingProperty _
  have hq := quasicategory_of_innerFibration (second (projection C) b)
  have : (fiber x y).Quasicategory := hq
  apply kanOfLeftTwo
  rw [show toUnit (fiber x y) = second (projection C) b from
    SemiCartesianMonoidalCategory.toUnit_unique _ _]
  exact (fiberProductSquare (projection C) b).hasLiftingProperty _

open GeoVolumeTwo.MotMappingExistence
variable {B : SSet.{u+1}}

lemma fiberSmall (h : Small.{u} B.N) (x y : Vertex B) :
    FunctorToTypes.Small.{u} (fiber x y) := by
  intro m
  have := smallLevels (small h) m
  apply small_of_injective (f := fun z : (fiber x y).obj m => z.val.1)
  exact fun _ _ w => Subtype.ext (Prod.ext w (Subsingleton.elim (α := PUnit) _ _))

def fiberObject [B.Quasicategory] (h : Small.{u} B.N) (x y : Vertex B) : Vertex Spaces.{u} :=
  letI := fiberKan x y
  spaceSimplex ⟨_,kanOfLiftIso _ (shrinkIso (fiberSmall h x y))⟩ ⦋0⦌

def fiberIso [B.Quasicategory] (h : Small.{u} B.N) (x y : Vertex B) :
    SSet.uliftFunctor.{u+1,u}.obj (Diagram.objectSpace (fiberObject h x y)) ≅ fiber x y :=
  shrinkIso (fiberSmall h x y)

end GeoVolumeTwo.MotYoneda.Twisted

namespace GeoVolumeTwo.MotYoneda.Twisted.Horn
attribute [local implicit_reducible] double
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.KernelInterface
open SimplexCategory SSet Filling
variable {n m : SimplexCategory}

open scoped Classical in
def pick (s : Faces (twice n)) : Index n :=
  if h : ∃ j : Index n, right j ∈ s then h.choose else 0

def boundaryRule (n : SimplexCategory) : Rule (twice n) where
  R := Finset.univ.image (right (n := n))
  choose s := left (pick (n := n) s)
  outside := by
    intro t h
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
    exact (lr _ _).ne' e
  outer := True

lemma pick_right (s : Faces (twice n)) (h : ∃ j : Index n, right j ∈ s) :
    ∃ k : Index n, (boundaryRule n).atFace s = left k ∧ right k ∈ s := by
  let t := s ∩ (boundaryRule n).R
  have ht : ∃ j : Index n, right j ∈ t := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j, Finset.mem_inter.mpr ⟨hj,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩
  refine ⟨pick (n := n) t,rfl,?_⟩
  rw [pick,dite_eq_left ht]
  exact (Finset.mem_inter.mp ht.choose_spec).1

lemma matchBoundary (n : SimplexCategory) :
    Match (Allowed (n := n) none) (boundaryRule n) := by
  refine ⟨allowed_closed _,?_,?_⟩
  · intro s hs
    by_cases h : ∃ j : Index n, right j ∈ s
    · obtain ⟨k,eq,v⟩ := pick_right s h
      rw [eq]
      rcases hs with ⟨g,_⟩|g|⟨j,ne,a,b⟩
      · cases g
      · exact False.elim (g k v)
      · refine .inr (.inr ⟨j,ne,?_,?_⟩)
        · intro w
          have l := left_inj.mp ((Finset.mem_insert.mp w).resolve_right a)
          exact b (l.symm ▸ v)
        · exact fun w => (lr _ _).ne' ((Finset.mem_insert.mp w).resolve_right b)
    · push Not at h
      refine .inr (.inl fun j w => ?_)
      exact (lr _ _).ne' ((Finset.mem_insert.mp w).resolve_right (h j))
  · intro s hs
    have h : ∃ j : Index n, right j ∈ s := by
      by_contra! h
      exact hs (.inr (.inl h))
    obtain ⟨k,eq,v⟩ := pick_right s h
    rw [eq]
    exact ⟨.inl trivial,⟨_,v,lr _ _⟩⟩

variable {E B : SSet.{u}}

lemma Problem.solveOver (P : Problem (n := n) E none) (p : E ⟶ B)
    (hp : Lifts p True) (b : B.obj (op (twice n)))
    (hl : p.app _ P.x = B.map (leftHalf n.len).op b)
    (hz : ∀ {m : SimplexCategory} (f : m ⟶ n) (k : Known none f),
      p.app _ (P.z f k) = B.map (double.map f).op b) :
    ∃ z : E.obj (op (twice n)), p.app _ z = b ∧ E.map (leftHalf n.len).op z = P.x ∧
      ∀ {m : SimplexCategory} (f : m ⟶ n) (h : Known none f), E.map (double.map f).op z = P.z f h := by
  have over : Over P.data p b := by
    intro m g k
    change p.app _ (P.exists_given g k).choose = _
    generalize hx : (P.exists_given g k).choose = x
    have w := (P.exists_given g k).choose_spec
    rw [hx] at w
    cases w with
    | left a => rw [NatTrans.naturality_apply,hl,op_comp,B.map_comp]; rfl
    | right ok a => cases ok
    | face f h a => rw [NatTrans.naturality_apply,hz f h,op_comp,B.map_comp]; rfl
  obtain ⟨z,e,h⟩ := Filling.relative P.data (matchBoundary n) over hp
  have eq {m : SimplexCategory} {g : m ⟶ twice n} {x : E.obj (op m)}
      (w : P.Given g x) (k : Allowed none (supp g)) : E.map g.op z = x :=
    (h _ k).trans ((P.exists_given _ k).choose_spec.unique w)
  refine ⟨z,e,?_,?_⟩
  · simpa using eq (.left (𝟙 n)) (.inr (.inl (missRight _)))
  · intro m f h
    simpa using eq (.face f h (𝟙 (twice m))) (Problem.face_allowed f h)

lemma boundary_iff {d : ℕ} (f : m ⟶ ⦋d⦌) :
    Known (n := ⦋d⦌) none f ↔ stdSimplex.objEquiv.{u}.symm f ∈ ∂Δ[d].obj (op m) := by
  change (∃ j, some j ≠ none ∧ j ∉ supp f) ↔ ¬ Function.Surjective f.toOrderHom
  simp [Function.Surjective,mem_supp]
end GeoVolumeTwo.MotYoneda.Twisted.Horn

namespace GeoVolumeTwo.MotYoneda.Twisted
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open GeoVolumeTwo.Mot.KernelInterface
attribute [local implicit_reducible] double tw
variable {E B : SSet.{u}}

def map (p : E ⟶ B) : tw E ⟶ tw B where
  app _ := p.app _
  naturality _ _ f := p.naturality (double.map f.unop).op

lemma map_source (p : E ⟶ B) : map p ≫ source B = source E ≫ SSet.opFunctor.map p := by
  ext m x
  exact (NatTrans.naturality_apply p (leftHalf m.unop.len).op x).symm

lemma map_target (p : E ⟶ B) : map p ≫ target B = target E ≫ p := by
  ext m x
  exact (NatTrans.naturality_apply p (rightHalf m.unop.len).op x).symm

def relative (p : E ⟶ B) : tw E ⟶ fiberProduct (SSet.opFunctor.map p) (source B) :=
  pairOver (source E) (map p) (map_source p).symm

lemma relative_boundary (p : E ⟶ B) (hp : Filling.Lifts p True) (d : ℕ) :
    HasLiftingProperty ∂Δ[d].ι (relative p) := by
  refine ⟨fun {a b} w => ?_⟩
  let t := SSet.yonedaEquiv b
  have rel {m : SimplexCategory} (f : m ⟶ ⦋d⦌) (h : Horn.Known none f) :
      (relative p).app _ (a.app (op m) ⟨_,(Horn.boundary_iff _).mp h⟩) =
        (fiberProduct (SSet.opFunctor.map p) (source B)).map f.op t := by
    have e := NatTrans.naturality_apply b f.op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))
    rw [stdSimplex.map_apply,Equiv.apply_symm_apply,Quiver.Hom.unop_op,Category.comp_id] at e
    let u : (∂Δ[d] : SSet.{u}).obj (op m) := ⟨stdSimplex.objEquiv.symm f,(Horn.boundary_iff f).mp h⟩
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app w.w (op m)) u
    exact k.trans e
  let P : Horn.Problem (n := ⦋d⦌) E none := {
    x := t.val.1
    y := t.val.1
    z := fun f h => a.app _ ⟨_,(Horn.boundary_iff _).mp h⟩
    pre := fun f h g => NatTrans.naturality_apply a g.op ⟨_,(Horn.boundary_iff _).mp h⟩
    first := fun f h => congrArg (fun z => z.val.1) (rel f h)
    second := by intro h; cases h }
  obtain ⟨z,r,l,v⟩ := P.solveOver p hp t.val.2 t.property
    (fun f h => congrArg (fun z => z.val.2) (rel f h))
  let c := SSet.yonedaEquiv.symm (show (tw E) _⦋d⦌ from z)
  refine ⟨⟨c,?_,?_⟩⟩
  · ext m x
    obtain ⟨x,hx⟩ := x
    obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    have e := NatTrans.naturality_apply c f.op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))
    rw [stdSimplex.map_apply,Equiv.apply_symm_apply,Quiver.Hom.unop_op,Category.comp_id] at e
    have ec : SSet.yonedaEquiv c = z := Equiv.apply_symm_apply _ _
    exact e.trans ((congrArg ((tw E).map f.op) ec).trans (v f ((Horn.boundary_iff _).mpr hx)))
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,show SSet.yonedaEquiv c = _ from Equiv.apply_symm_apply _ _]
    exact Subtype.ext (Prod.ext l r)

theorem relative_trivial (p : E ⟶ B) (hp : Filling.Lifts p True) :
    Kan.Trivial (relative p) :=
  (MotKan.boundary _).mp (relative_boundary p hp)
end GeoVolumeTwo.MotYoneda.Twisted
namespace GeoVolumeTwo.MotYoneda.Twisted
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
variable {C : SSet.{u}}

lemma leftOne {E B : SSet.{u}} (p : E ⟶ B)
    (h : ∀ (x : Vertex E) (y : B _⦋1⦌), p.app _ x = B.δ 1 y →
      ∃ z : E _⦋1⦌, E.δ 1 z = x ∧ p.app _ z = y) :
    HasLiftingProperty Λ[1,0].ι p := by
  refine ⟨fun {a b} sq => ?_⟩
  let f := horn.ι (0 : Fin 2) 1 (by decide) ≫ a
  obtain ⟨z,hz,e⟩ := h (SSet.yonedaEquiv f) (SSet.yonedaEquiv b) (by
    rw [← SSet.yonedaEquiv_comp,← stdSimplex.yonedaEquiv_δ_comp]
    unfold f
    rw [Category.assoc,sq.w,← Category.assoc,horn.ι_ι])
  refine ⟨⟨SSet.yonedaEquiv.symm z,?_,?_⟩⟩
  · apply horn.hom_ext'
    intro j hj
    have : j = 1 := by fin_cases j <;> first | contradiction | rfl
    subst j
    rw [← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,hz,
      Equiv.symm_apply_apply]
  · rw [SSet.yonedaEquiv_symm_comp,e,Equiv.symm_apply_apply]

lemma opDropOne [C.Quasicategory] :
    HasLiftingProperty Λ[1,0].ι (opFunctor.map (Dec.drop C)) := by
  apply leftOne
  intro x y w
  rw [opFunctor_map,op_δ] at w
  have hw : C.δ 1 (opObjEquiv x) = C.δ 0 (opObjEquiv y) := opObjEquiv.symm.injective w
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨z,e,_⟩ := innerLift (toUnit C) (n := 0) 1 (by decide) (by decide)
    ![opObjEquiv x,opObjEquiv y,opObjEquiv y] PUnit.unit (by
      intro j k hj hk l
      have hj' : j = 0 := by grind
      have hk' : k = 2 := by grind
      subst j k
      exact hw) (fun _ _ => rfl)
  refine ⟨opObjEquiv.symm z,?_,?_⟩
  · rw [op_δ,Dec.face]
    exact congrArg opObjEquiv.symm (e 0 (by decide))
  · exact congrArg opObjEquiv.symm (e 2 (by decide))

lemma opDropLift [C.Quasicategory] {d : ℕ} (i : Fin (d+1)) (hi : i < Fin.last d) :
    HasLiftingProperty Λ[d,i].ι (opFunctor.map (Dec.drop C)) := by
  match d with
  | 0 => exact False.elim (by simp at hi)
  | 1 =>
    have : i = 0 := by simp [Fin.lt_def] at hi; omega
    subst i
    exact opDropOne
  | n+2 =>
    apply Dec.hlp
    apply overOp
    exact Dec.dropOver (by grind)

def dropFirst (C : SSet.{u}) : (Dec.dec C.op).op ⟶ C :=
  opFunctor.map (Dec.drop C.op) ≫ opFunctorCompOpFunctorIso.hom.app C

lemma prefixLift [C.Quasicategory] {d : ℕ} (i : Fin (d+1)) (hi : i < Fin.last d) :
    HasLiftingProperty Λ[d,i].ι (dropFirst C) := by
  have := quasiOp C
  have := opDropLift (C := C.op) i hi
  unfold dropFirst
  infer_instance

lemma prefix_app (n : ℕ) (z : (Dec.dec C.op).op _⦋n⦌) :
    (dropFirst C).app _ z = C.δ 0 (opObjEquiv (X := C) (opObjEquiv z)) := by
  change opObjEquiv (C.op.δ (Fin.last (n+1)) (opObjEquiv z)) = _
  rw [op_δ,Fin.rev_last]
  rfl

end GeoVolumeTwo.MotYoneda.Twisted

namespace GeoVolumeTwo.MotYoneda.Twisted
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet Limits
variable {C E T U : SSet.{u}}

/-- Pull a family of arrows up to a left fibration, starting at a prescribed
family of sources and keeping a lift on a given subcomplex. -/
lemma liftFamily (p : E ⟶ C) (hp : Filling.Lifts p True)
    (s : T ⟶ E.op) (f : T ⟶ tw C) (hs : s ≫ opFunctor.map p = f ≫ source C)
    (i : U ⟶ T) [Mono i] (a : U ⟶ tw E)
    (ha : a ≫ source E = i ≫ s) (hb : a ≫ map p = i ≫ f) :
    ∃ b : T ⟶ tw E, i ≫ b = a ∧ b ≫ source E = s ∧ b ≫ map p = f := by
  have : HasLiftingProperty i (relative p) :=
    relative_trivial p hp _ (MorphismProperty.monomorphisms.infer_property _)
  let q : CommSq a i (relative p) (pairOver s f hs) :=
    ⟨over_ext (by rw [Category.assoc,Category.assoc]; exact ha)
      (by rw [Category.assoc,Category.assoc]; exact hb)⟩
  refine ⟨q.lift,q.fac_left,?_,?_⟩
  · exact (Category.assoc _ (relative p) (first _ _)).symm.trans
      (congrArg (fun r => r ≫ first _ _) q.fac_right)
  · exact (Category.assoc _ (relative p) (second _ _)).symm.trans
      (congrArg (fun r => r ≫ second _ _) q.fac_right)

lemma transport (p : E ⟶ C) (hp : Filling.Lifts p True)
    (e : Vertex E) (f : T ⟶ tw C)
    (h : f ≫ source C = SSet.const (opObjEquiv.symm (p.app _ e))) :
    ∃ b : T ⟶ tw E, b ≫ source E = SSet.const (opObjEquiv.symm e) ∧
      b ≫ map p = f ∧ (b ≫ target E) ≫ p = f ≫ target C := by
  obtain ⟨b,_,u,v⟩ := liftFamily p hp (SSet.const (opObjEquiv.symm e)) f
    (by rw [SSet.const_comp,h]; rfl) (initial.to T) (initial.to _) (by simp) (by simp)
  exact ⟨b,u,v,by rw [Category.assoc,← map_target,← Category.assoc,v]⟩

def idEdge (x : Vertex C) : Vertex (Dec.dec C.op).op :=
  opObjEquiv.symm (show Vertex (Dec.dec C.op) from opObjEquiv.symm (C.σ 0 x))

lemma drop_idEdge (x : Vertex C) : (dropFirst C).app _ (idEdge x) = x := by
  rw [prefix_app]
  exact δ_comp_σ_self_apply 0 x

lemma basedTransport [C.Quasicategory] (x : Vertex C)
    (f : T ⟶ tw C) (h : f ≫ source C = SSet.const (opObjEquiv.symm x)) :
    ∃ b : T ⟶ tw (Dec.dec C.op).op,
      b ≫ source _ = SSet.const (opObjEquiv.symm (idEdge x)) ∧
      b ≫ map (dropFirst C) = f ∧
      (b ≫ target _) ≫ dropFirst C = f ≫ target C := by
  apply transport _ (fun i _ hi => prefixLift i hi)
  rw [drop_idEdge,h]

end GeoVolumeTwo.MotYoneda.Twisted

namespace GeoVolumeTwo.MotYoneda.Twisted
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open SimplexCategory GeoVolumeTwo.Mot.KernelInterface
variable {C : SSet.{u}} {m n : SimplexCategory}

abbrev Prefix (C : SSet.{u}) := (Dec.dec C.op).op

def apex (z : (Prefix C).obj (op n)) : Vertex C :=
  opObjEquiv (C.op.map (SimplexCategory.const ⦋0⦌ ⦋n.len+1⦌ (Fin.last _)).op
    (opObjEquiv z))

lemma apex_map (f : m ⟶ n) (z : (Prefix C).obj (op n)) :
    apex ((Prefix C).map f.op z) = apex z := by
  have e : SimplexCategory.const ⦋0⦌ ⦋m.len+1⦌ (Fin.last _) ≫ Dec.append (rev.map f) =
      SimplexCategory.const ⦋0⦌ ⦋n.len+1⦌ (Fin.last _) := by
    ext : 2
    funext i
    exact Dec.append_last _
  unfold apex
  change opObjEquiv (C.op.map _ (C.op.map (Dec.append (rev.map f)).op (opObjEquiv z))) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,e]

lemma apex_id (x : Vertex C) : apex (idEdge x) = x := by
  have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _) = δ 0 := by
    ext : 2
    funext i
    fin_cases i
    rfl
  unfold apex
  rw [e]
  change opObjEquiv (C.op.δ 0 (opObjEquiv.symm (C.σ 0 x))) = _
  rw [op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact δ_comp_σ_succ_apply 0 _

lemma apex_const {T : SSet.{u}} (x : Vertex C) (z : T.obj (op n)) :
    apex (opObjEquiv ((SSet.const (X := T) (opObjEquiv.symm (idEdge x))).app _ z)) = x := by
  change apex ((Prefix C).map (rev.map (SimplexCategory.const n ⦋0⦌ 0)).op (idEdge x)) = x
  rw [apex_map,apex_id]

lemma apex_target (z : (tw (Prefix C)).obj (op n)) :
    apex ((target _).app _ z) = apex (opObjEquiv ((source _).app _ z)) :=
  (apex_map (C := C) (rightHalf n.len) z).trans (apex_map (C := C) (leftHalf n.len) z).symm

def oneSided (x y : Vertex C) : (Prefix C).Subcomplex where
  obj m := { z | apex z = x ∧ (dropFirst C).app _ z = (SSet.const (X := Prefix C) y).app _ z }
  map := by
    intro m n f z hz
    exact ⟨(apex_map f.unop z).trans hz.1, by
      rw [NatTrans.naturality_apply,hz.2,NatTrans.naturality_apply]⟩

lemma compareFamily [C.Quasicategory] {T : SSet.{u}} (x y : Vertex C) (f : T ⟶ tw C)
    (h : f ≫ source C = SSet.const (opObjEquiv.symm x))
    (k : f ≫ target C = SSet.const y) :
    ∃ (b : T ⟶ tw (Prefix C)) (a : T ⟶ (oneSided x y : SSet)),
      b ≫ source _ = SSet.const (opObjEquiv.symm (idEdge x)) ∧
      b ≫ map (dropFirst C) = f ∧ b ≫ target _ = a ≫ (oneSided x y).ι := by
  obtain ⟨b,l,r,v⟩ := basedTransport x f h
  have land (m) (z : T.obj m) : (b ≫ target _).app m z ∈ (oneSided x y).obj m := by
    constructor
    · refine (apex_target (C := C) (n := m.unop) (b.app m z)).trans ?_
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app l m) z
      exact (congrArg (fun t => apex (C := C) (n := m.unop) (opObjEquiv t)) e).trans
        (apex_const (n := m.unop) x z)
    · have e := v.trans k
      rw [← SSet.comp_const (b ≫ target _) y] at e
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) z
  let a : T ⟶ (oneSided x y : SSet) := {
    app m := ↾fun z => ⟨_,land m z⟩
    naturality := by
      intro i j g
      apply ConcreteCategory.hom_ext; intro z
      apply Subtype.ext
      exact NatTrans.naturality_apply (b ≫ target (Prefix C)) g z }
  exact ⟨b,a,l,r,rfl⟩

lemma compareFiber [C.Quasicategory] (x y : Vertex C) :
    ∃ (b : fiber x y ⟶ tw (Prefix C)) (a : fiber x y ⟶ (oneSided x y : SSet)),
      b ≫ source _ = SSet.const (opObjEquiv.symm (idEdge x)) ∧
      b ≫ map (dropFirst C) = first _ _ ∧ b ≫ target _ = a ≫ (oneSided x y).ι := by
  apply compareFamily
  · ext m z
    exact congrArg Prod.fst z.property
  · ext m z
    exact congrArg Prod.snd z.property

lemma oneSided_left [C.Quasicategory] (x y : Vertex C) {d : ℕ}
    (i : Fin (d+1)) (hi : i < Fin.last d) :
    HasLiftingProperty Λ[d,i].ι (toUnit (oneSided x y : SSet)) := by
  have := prefixLift (C := C) i hi
  refine ⟨fun {a b} sq => ?_⟩
  let L := oneSided x y
  let w : CommSq (a ≫ L.ι) Λ[d,i].ι (dropFirst C) (SSet.const y) := by
    constructor
    rw [SSet.comp_const]
    ext m z
    exact (a.app m z).property.2
  let t := SSet.yonedaEquiv w.lift
  have ht : apex (C := C) (n := ⦋d⦌) t = x := by
    cases d with
    | zero => simp at hi
    | succ d =>
      let j := Fin.last (d+1)
      let u := horn.ι i j hi.ne'
      have e : (Prefix C).δ j t = SSet.yonedaEquiv (u ≫ a ≫ L.ι) := by
        rw [← w.fac_left,← Category.assoc,horn.ι_ι, stdSimplex.yonedaEquiv_δ_comp]
      refine (apex_map (C := C) (δ j) t).symm.trans ?_
      exact (congrArg (apex (C := C) (n := ⦋d⦌)) e).trans (SSet.yonedaEquiv (u ≫ a)).property.1
  have land (m) (z : (Δ[d] : SSet.{u}).obj m) : w.lift.app m z ∈ L.obj m := by
    constructor
    · obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective z
      have e := NatTrans.naturality_apply w.lift f.op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))
      rw [stdSimplex.map_apply,Equiv.apply_symm_apply,Quiver.Hom.unop_op,Category.comp_id] at e
      exact (congrArg (apex (C := C) (n := m.unop)) e).trans ((apex_map f t).trans ht)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app w.fac_right m) z
  let g : Δ[d] ⟶ (L : SSet) := {
    app m := ↾fun z => ⟨_,land m z⟩
    naturality := by
      intro m n f
      apply ConcreteCategory.hom_ext; intro z
      apply Subtype.ext
      exact NatTrans.naturality_apply w.lift f z }
  refine ⟨⟨g,?_,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  apply (cancel_mono L.ι).mp
  rw [Category.assoc]
  exact w.fac_left

lemma oneSided_kan [C.Quasicategory] (x y : Vertex C) :
    (oneSided x y : SSet).KanComplex := by
  have : InnerFibration (toUnit (oneSided x y : SSet)) := by
    constructor
    rintro _ _ _ ⟨i,_,h⟩
    exact oneSided_left x y i h
  have := unitKan.{u}
  have := quasicategory_of_innerFibration (toUnit (oneSided x y : SSet))
  exact kanOfLeftTwo (oneSided_left x y 0 (by decide))

def prepend (f : m ⟶ n) := rev.map (Dec.append (rev.map f))

lemma prepend_zero (f : m ⟶ n) : (prepend f).toOrderHom 0 = 0 := by
  unfold prepend
  erw [rev_map_apply,Fin.rev_zero,Dec.append_last,Fin.rev_last]

lemma prepend_succ (f : m ⟶ n) (i : Index m) :
    (prepend f).toOrderHom i.succ = (f.toOrderHom i).succ := by
  unfold prepend
  erw [rev_map_apply,Fin.rev_succ,Dec.append_cast,rev_map_apply,Fin.rev_rev,
    Fin.rev_castSucc,Fin.rev_rev]

def collapse (n : SimplexCategory) : twice n ⟶ ⦋n.len+1⦌ :=
  Hom.mk ⟨fun i => ⟨i.val - n.len, by
    have h : i.val < n.len + n.len + 1 + 1 := i.isLt
    change _ < n.len + 1 + 1
    omega⟩,fun _ _ h => Nat.sub_le_sub_right h _⟩

lemma collapse_left (n : SimplexCategory) (i : Index n) :
    (collapse n).toOrderHom ((leftHalf n.len).toOrderHom i) = 0 :=
  Fin.ext (Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ i.isLt))

lemma collapse_right (n : SimplexCategory) (i : Index n) :
    (collapse n).toOrderHom ((rightHalf n.len).toOrderHom i) = i.succ := by
  apply Fin.ext
  change n.len+1+i.val-n.len = i.val+1
  omega

lemma collapse_natural (f : m ⟶ n) :
    collapse m ≫ prepend f = double.map f ≫ collapse n := by
  ext : 2
  funext i
  change (prepend f).toOrderHom ((collapse m).toOrderHom i) =
    (collapse n).toOrderHom (pairVal (rev.map f) f i)
  rcases halves (n := m) i with ⟨k,rfl⟩|⟨k,rfl⟩
  · erw [collapse_left,prepend_zero,pairVal_left,collapse_left]
  · erw [collapse_right,prepend_succ,pairVal_right,collapse_right]

def duplicate (C : SSet.{u}) : Prefix C ⟶ tw C where
  app n := C.map (collapse n.unop).op
  naturality := by
    intro i j f
    change C.map (prepend f.unop).op ≫ C.map (collapse j.unop).op =
      C.map (collapse i.unop).op ≫ C.map (double.map f.unop).op
    erw [← C.map_comp,← C.map_comp,← op_comp,← op_comp,collapse_natural]
    rfl

lemma duplicate_target : duplicate C ≫ target C = dropFirst C := by
  ext m z
  have e : rightHalf m.unop.len ≫ collapse m.unop = δ 0 := by
    ext : 2
    funext i
    exact (collapse_right _ i).trans (congrFun Fin.succAbove_zero i).symm
  change C.map (rightHalf m.unop.len).op (C.map (collapse m.unop).op z) = _
  erw [← ConcreteCategory.comp_apply,← C.map_comp,← op_comp,e]
  exact (prefix_app m.unop.len z).symm

lemma duplicate_source (z : (Prefix C).obj (op n)) :
    (duplicate C ≫ source C).app _ z =
      (SSet.const (X := Prefix C) (opObjEquiv.symm (apex z))).app _ z := by
  have e : leftHalf n.len ≫ collapse n =
      rev.map (SimplexCategory.const n ⦋0⦌ 0) ≫
      rev.map (SimplexCategory.const ⦋0⦌ ⦋n.len+1⦌ (Fin.last _)) := by
    ext : 2
    funext i
    change (collapse n).toOrderHom ((leftHalf n.len).toOrderHom i) =
      (rev.map _).toOrderHom _
    erw [collapse_left,rev_map_apply,SimplexCategory.const_apply,Fin.rev_last]
  change C.map (leftHalf n.len).op (C.map (collapse n).op z) = _
  erw [← ConcreteCategory.comp_apply,← C.map_comp,← op_comp,e,op_comp,C.map_comp]
  rfl

def toFiber (x y : Vertex C) : (oneSided x y : SSet) ⟶ fiber x y :=
  pairOver ((oneSided x y).ι ≫ duplicate C) (toUnit _) (by
    ext m z
    · have e := duplicate_source (C := C) (n := m.unop) z.val
      rw [show apex z.val = x from z.property.1] at e
      exact e
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app (duplicate_target (C := C)) m) z.val
      exact e.trans z.property.2)

def select (n : SimplexCategory) : ⦋n.len+1⦌ ⟶ twice n :=
  Hom.mk ⟨fun i => ⟨n.len + i.val, by
    have hi : i.val < n.len+1+1 := i.isLt
    change _ < n.len + n.len + 1 + 1
    omega⟩,fun _ _ h => Nat.add_le_add_left h _⟩

lemma select_collapse (n : SimplexCategory) : select n ≫ collapse n = 𝟙 _ := by
  ext : 2
  funext i
  exact Fin.ext (Nat.add_sub_cancel_left _ _)

instance duplicate_mono : Mono (duplicate C) := by
  constructor
  intro Z a b e
  ext m z
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e m) z
  have r (t : (Prefix C).obj m) :
      C.map (select m.unop).op ((duplicate C).app m t) = t := by
    change C.map _ (C.map (collapse m.unop).op t) = _
    erw [← ConcreteCategory.comp_apply,← C.map_comp,← op_comp,select_collapse,op_id,C.map_id]
    rfl
  exact (r _).symm.trans ((congrArg (C.map (select m.unop).op) h).trans (r _))

instance toFiber_mono (x y : Vertex C) : Mono (toFiber x y) := by
  constructor
  intro Z a b e
  apply (cancel_mono ((oneSided x y).ι ≫ duplicate C)).mp
  exact (Category.assoc a (toFiber x y) (first _ _)).symm.trans
    ((congrArg (fun g => g ≫ first _ _) e).trans (Category.assoc b (toFiber x y) (first _ _)))

def repeatFirst (C : SSet.{u}) : Prefix C ⟶ Prefix (Prefix C) where
  app n := C.σ 0
  naturality := by
    intro i j f
    have e : σ 0 ≫ prepend f.unop = prepend (prepend f.unop) ≫ σ 0 := by
      ext : 2
      funext k
      change (prepend f.unop).toOrderHom ((σ 0).toOrderHom k) =
        (σ 0).toOrderHom ((prepend (prepend f.unop)).toOrderHom k)
      have hs {d : ℕ} (k : Fin (d+1)) : (σ 0).toOrderHom k.succ = k := by
        change (0 : Fin (d+1)).predAbove k.succ = k
        simp
      induction k using Fin.cases with
      | zero => erw [prepend_zero,prepend_zero]; rfl
      | succ k => erw [hs,prepend_succ,hs]
    change C.map (prepend f.unop).op ≫ C.map (σ 0).op =
      C.map (σ 0).op ≫ C.map (prepend (prepend f.unop)).op
    erw [← C.map_comp,← C.map_comp,← op_comp,← op_comp,e]

lemma repeat_target : repeatFirst C ≫ dropFirst (Prefix C) = 𝟙 _ := by
  ext m z
  refine (prefix_app m.unop.len ((repeatFirst C).app m z)).trans ?_
  have e : prepend (δ (0 : Fin (m.unop.len+2))) = δ 1 := by
    ext : 2
    funext i
    induction i using Fin.cases with
    | zero => exact prepend_zero _
    | succ i =>
      erw [prepend_succ]
      change ((0 : Fin (m.unop.len+2)).succAbove i).succ = (1 : Fin (m.unop.len+3)).succAbove i.succ
      rw [Fin.succAbove_zero,Fin.succAbove_of_le_castSucc _ _ (by simp; exact Nat.succ_le_succ (Nat.zero_le _))]
  change C.map (prepend (δ (0 : Fin (m.unop.len+2)))).op (C.σ 0 z) = _
  erw [e]
  exact δ_comp_σ_succ_apply 0 _

lemma repeat_apex (z : (Prefix C).obj (op n)) :
    apex (C := Prefix C) (n := n) ((repeatFirst C).app _ z) = idEdge (apex z) := by
  let f := SimplexCategory.const ⦋0⦌ ⦋n.len+1⦌ (Fin.last _)
  have e : prepend (rev.map f) ≫ σ 0 = σ 0 ≫ rev.map f := by
    ext : 2
    funext i
    change (σ 0).toOrderHom ((prepend (rev.map f)).toOrderHom i) =
      (rev.map f).toOrderHom _
    have h (k : Index ⦋0⦌) : (rev.map f).toOrderHom k = 0 := by
      erw [rev_map_apply]
      exact Fin.rev_last _
    induction i using Fin.cases with
    | zero => erw [prepend_zero,h]; rfl
    | succ i =>
      erw [prepend_succ,h]
  change C.map (prepend (rev.map f)).op (C.map (σ 0).op z) =
    C.map (σ 0).op (C.map (rev.map f).op z)
  erw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← C.map_comp,← C.map_comp,
    ← op_comp,← op_comp,e]

lemma repeat_drop : repeatFirst C ≫ duplicate (Prefix C) ≫ map (dropFirst C) =
    duplicate C := by
  ext m z
  have e := prefix_app (C := C) (twice m.unop).len
    ((duplicate (Prefix C)).app m ((repeatFirst C).app m z))
  refine e.trans ?_
  have k : δ 0 ≫ prepend (collapse m.unop) = collapse m.unop ≫ δ 0 := by
    ext : 2
    funext i
    change (prepend (collapse m.unop)).toOrderHom (Fin.succAbove 0 i) =
      Fin.succAbove 0 ((collapse m.unop).toOrderHom i)
    erw [Fin.succAbove_zero,Fin.succAbove_zero,prepend_succ]
  change C.map (δ 0).op (C.map (prepend (collapse m.unop)).op (C.σ 0 z)) =
    C.map (collapse m.unop).op z
  erw [← ConcreteCategory.comp_apply,← C.map_comp,← op_comp,k,op_comp,C.map_comp,
    ConcreteCategory.comp_apply]
  exact congrArg (C.map (collapse m.unop).op) (δ_comp_σ_self_apply 0 _)

end GeoVolumeTwo.MotYoneda.Twisted

namespace GeoVolumeTwo.MotYoneda.Twisted
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open SimplexCategory GeoVolumeTwo.Mot.KernelInterface Horn
variable {C : SSet.{u}} {m n : SimplexCategory}

def slideVal (t : n ⟶ ⦋1⦌) (i : Index (twice n)) : Fin ((twice n).len+2) :=
  if h : i.val < n.len+1 then
    if t.toOrderHom (Fin.rev ⟨i.val,h⟩) = 0 then i.succ else 0 else i.succ

def slide (t : n ⟶ ⦋1⦌) : twice n ⟶ ⦋(twice n).len+1⦌ :=
  Hom.mk ⟨slideVal t,by
      intro i j hij
      unfold slideVal
      split_ifs <;> try exact Fin.zero_le _
      all_goals try exact Nat.succ_le_succ hij
      all_goals try omega
      rename_i hi hti hj htj
      exact False.elim (htj (le_antisymm ((t.toOrderHom.monotone
        (Fin.rev_le_rev.mpr (show (⟨i.val,hi⟩ : Index n) ≤ ⟨j.val,hj⟩ from hij))).trans
          (le_of_eq hti)) (Fin.zero_le _)))⟩
lemma slide_left (t : n ⟶ ⦋1⦌) (i : Index n) :
    (slide t).toOrderHom (left i) = if t.toOrderHom i = 0 then (left i).succ else 0 := by
  change slideVal t (left i) = _
  unfold slideVal
  erw [dite_eq_left i.rev.isLt]
  change (if t.toOrderHom i.rev.rev = 0 then _ else _) = _
  rw [Fin.rev_rev]

lemma slide_right (t : n ⟶ ⦋1⦌) (i : Index n) :
    (slide t).toOrderHom (right i) = (right i).succ := by
  change slideVal t (right i) = _
  unfold slideVal
  erw [dite_eq_right (show ¬ n.len+1+i.val < n.len+1 by omega)]

lemma slide_natural (t : n ⟶ ⦋1⦌) (f : m ⟶ n) :
    slide (f ≫ t) ≫ prepend (double.map f) = double.map f ≫ slide t := by
  ext : 2
  funext i
  change (prepend (double.map f)).toOrderHom ((slide (f ≫ t)).toOrderHom i) =
    (slide t).toOrderHom ((double.map f).toOrderHom i)
  rcases casesLR (n := m) i with ⟨k,rfl⟩|⟨k,rfl⟩
  · erw [slide_left,double_left,slide_left]
    change (prepend _).toOrderHom (if t.toOrderHom (f.toOrderHom k) = 0 then _ else _) = _
    by_cases h : t.toOrderHom (f.toOrderHom k) = 0
    · erw [ite_eq_left h,ite_eq_left h,prepend_succ,double_left]; rfl
    · erw [ite_eq_right h,ite_eq_right h,prepend_zero]; rfl
  · erw [slide_right,double_right,slide_right,prepend_succ,double_right]; rfl

lemma slide_zero (t : n ⟶ ⦋1⦌) (h : ∀ i, t.toOrderHom i = 0) :
    slide t = δ 0 := by
  ext : 2
  funext i
  change (slide t).toOrderHom i = Fin.succAbove 0 i
  rw [Fin.succAbove_zero]
  rcases casesLR i with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [slide_left,h,ite_eq_left rfl]
  · exact slide_right _ _

lemma slide_one (t : n ⟶ ⦋1⦌) (h : ∀ i, t.toOrderHom i = 1) :
    slide t = collapse n ≫ prepend (rightHalf n.len) := by
  ext : 2
  funext i
  change (slide t).toOrderHom i = (prepend (rightHalf n.len)).toOrderHom ((collapse n).toOrderHom i)
  rcases casesLR i with ⟨k,rfl⟩|⟨k,rfl⟩
  · erw [slide_left,h,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),left,collapse_left,prepend_zero]
  · erw [slide_right,right,collapse_right,prepend_succ]

lemma slide_end (t : n ⟶ ⦋1⦌) :
    rightHalf n.len ≫ slide t = rightHalf n.len ≫ δ 0 := by
  ext : 2
  funext i
  exact (slide_right t i).trans (congrFun Fin.succAbove_zero _).symm

lemma slide_fixed (t : n ⟶ ⦋1⦌) :
    slide t ≫ prepend (collapse n) ≫ σ 0 = collapse n := by
  ext : 2
  funext i
  change (σ 0).toOrderHom ((prepend (collapse n)).toOrderHom ((slide t).toOrderHom i)) = _
  have hs (j : Fin (n.len+2)) : (σ 0).toOrderHom j.succ = j := by
    change (0 : Fin (n.len+2)).predAbove j.succ = j
    simp
  rcases casesLR i with ⟨k,rfl⟩|⟨k,rfl⟩
  · erw [slide_left]
    split
    · erw [prepend_succ,hs]
    · erw [prepend_zero,left,collapse_left]; rfl
  · erw [slide_right,prepend_succ,hs]

def sweep (C : SSet.{u}) : tw (Prefix C) ⊗ Δ[1] ⟶ tw C where
  app m := ↾fun z => C.map (slide (stdSimplex.objEquiv z.2)).op z.1
  naturality := by
    intro m n f
    apply ConcreteCategory.hom_ext
    rintro ⟨z,t⟩
    change C.map (slide (stdSimplex.objEquiv ((Δ[1] : SSet).map f t))).op
        (C.map (prepend (double.map f.unop)).op z) =
      C.map (double.map f.unop).op (C.map (slide (stdSimplex.objEquiv t)).op z)
    erw [stdSimplex.map_apply,Equiv.apply_symm_apply,← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply,← C.map_comp,← C.map_comp,← op_comp,← op_comp,slide_natural]
    rfl

def partialSlide (t : n ⟶ ⦋1⦌) : n ⟶ ⦋n.len+1⦌ :=
  Hom.mk ⟨fun i => if t.toOrderHom i.rev = 0 then i.succ else 0,by
    intro i j hij
    dsimp only
    split_ifs with h k
    · exact Nat.succ_le_succ hij
    · exact False.elim (k (le_antisymm ((t.toOrderHom.monotone (Fin.rev_le_rev.mpr hij)).trans
        (le_of_eq h)) (Fin.zero_le _)))
    all_goals exact Fin.zero_le _⟩

lemma slide_start (t : n ⟶ ⦋1⦌) :
    leftHalf n.len ≫ slide t = partialSlide t ≫ prepend (leftHalf n.len) := by
  ext : 2
  funext i
  change (slide t).toOrderHom ((leftHalf n.len).toOrderHom i) =
    (prepend (leftHalf n.len)).toOrderHom (if t.toOrderHom i.rev = 0 then i.succ else 0)
  have e := slide_left t i.rev
  unfold left at e
  erw [Fin.rev_rev] at e
  erw [e]
  split
  · erw [prepend_succ]
  · erw [prepend_zero]

lemma sweep_zero : ι₀ ≫ sweep C = map (dropFirst C) := by
  ext m z
  let t := stdSimplex.objEquiv ((ι₀ (X := tw (Prefix C))).app m z).2
  change C.map (slide t).op z = _
  erw [slide_zero t (fun i => ι₀_app_snd_apply z i)]
  exact (prefix_app (C := C) _ z).symm

lemma sweep_one : ι₁ ≫ sweep C = target (Prefix C) ≫ duplicate C := by
  ext m z
  let t := stdSimplex.objEquiv ((ι₁ (X := tw (Prefix C))).app m z).2
  change C.map (slide t).op z = _
  erw [slide_one t (fun i => ι₁_app_snd_apply z i),op_comp,C.map_comp]
  rfl

lemma sweep_fixed : ((repeatFirst C ≫ duplicate (Prefix C)) ▷ Δ[1]) ≫ sweep C =
    fst _ _ ≫ duplicate C := by
  ext m z
  obtain ⟨z,t⟩ := z
  change C.map (slide (stdSimplex.objEquiv t)).op
    (C.map (prepend (collapse m.unop)).op (C.map (σ 0).op z)) = C.map (collapse m.unop).op z
  erw [← ConcreteCategory.comp_apply (f := C.map (σ 0).op),← ConcreteCategory.comp_apply,
    ← C.map_comp,← C.map_comp,← op_comp,slide_fixed]

lemma sweep_source (z : (tw (Prefix C)).obj (op n)) (x : Vertex C)
    (h : (source _).app _ z = (SSet.const (X := tw (Prefix C))
      (opObjEquiv.symm (idEdge x))).app _ z) (t : (Δ[1] : SSet.{u}).obj (op n)) :
    (source C).app _ ((sweep C).app _ (z,t)) =
      (SSet.const (X := tw (Prefix C)) (opObjEquiv.symm x)).app _ z := by
  let f := stdSimplex.objEquiv t
  change C.map (leftHalf n.len).op (C.map (slide f).op z) = _
  erw [← ConcreteCategory.comp_apply,← C.map_comp,← op_comp,slide_start,op_comp,C.map_comp,
    ConcreteCategory.comp_apply]
  change C.map (partialSlide f).op ((source (Prefix C)).app (op n) z) = _
  rw [h]
  let a := SimplexCategory.const n ⦋0⦌ 0
  change C.map (partialSlide f).op (C.map (prepend (rev.map a)).op (C.map (σ 0).op x)) =
    C.map (rev.map a).op x
  erw [← ConcreteCategory.comp_apply (f := C.map (σ 0).op),← ConcreteCategory.comp_apply,
    ← C.map_comp,← C.map_comp,← op_comp]
  have eq : partialSlide f ≫ prepend (rev.map a) ≫ σ 0 = rev.map a := by
    ext : 2
    funext i
    exact Subsingleton.elim (α := Fin 1) _ _
  erw [eq]

lemma sweep_target (z : (tw (Prefix C)).obj (op n)) (t : (Δ[1] : SSet.{u}).obj (op n)) :
    (target C).app _ ((sweep C).app _ (z,t)) =
      (target C).app _ ((map (dropFirst C)).app _ z) := by
  change C.map (rightHalf n.len).op (C.map (slide (stdSimplex.objEquiv t)).op z) =
    C.map (rightHalf n.len).op ((dropFirst C).app _ z)
  erw [prefix_app,← ConcreteCategory.comp_apply,← C.map_comp,← op_comp,slide_end,
    op_comp,C.map_comp]
  rfl
theorem fiberDeformationData [C.Quasicategory] (x y : Vertex C) :
    ∃ (a : fiber x y ⟶ (oneSided x y : SSet)) (b : fiber x y ⟶ tw (Prefix C)),
      b ≫ source _ = SSet.const (opObjEquiv.symm (idEdge x)) ∧
      b ≫ map (dropFirst C) = first _ _ ∧
      toFiber x y ≫ b = (oneSided x y).ι ≫ repeatFirst C ≫ duplicate (Prefix C) ∧
      b ≫ target _ = a ≫ (oneSided x y).ι ∧ toFiber x y ≫ a = 𝟙 _ := by
  let p := dropFirst C
  let f : fiber x y ⟶ tw C := first _ _
  let s := SSet.const (X := fiber x y) (opObjEquiv.symm (idEdge x))
  let g := (oneSided x y).ι ≫ repeatFirst C ≫ duplicate (Prefix C)
  have hs : s ≫ opFunctor.map p = f ≫ source C := by
    rw [show f ≫ source C = SSet.const (opObjEquiv.symm x) by
          ext m z; exact congrArg Prod.fst z.property]
    unfold s
    rw [SSet.const_comp,opFunctor_map,Equiv.apply_symm_apply]
    unfold p
    rw [drop_idEdge]
  have hl : g ≫ source _ = toFiber x y ≫ s := by
    unfold s
    rw [SSet.comp_const]
    ext m z
    have e := duplicate_source (C := Prefix C) (n := m.unop) ((repeatFirst C).app m z.val)
    erw [repeat_apex,show apex z.val = x from z.property.1] at e
    exact e
  have hr : g ≫ map p = toFiber x y ≫ f := by
    unfold g p
    rw [Category.assoc,Category.assoc,repeat_drop]
    rfl
  obtain ⟨b,hb,l,r⟩ := liftFamily p (fun i _ hi => prefixLift i hi) s f hs _ g hl hr
  have v : (b ≫ target _) ≫ p = SSet.const y := by
    rw [Category.assoc,← map_target,← Category.assoc,r]
    ext m z
    exact congrArg Prod.snd z.property
  have land (m) (z : (fiber x y).obj m) : (b ≫ target _).app m z ∈ (oneSided x y).obj m := by
    constructor
    · refine (apex_target (C := C) (n := m.unop) (b.app m z)).trans ?_
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app l m) z
      exact (congrArg (fun t => apex (C := C) (n := m.unop) (opObjEquiv t)) e).trans
        (apex_const (n := m.unop) x z)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app v m) z
  let a : fiber x y ⟶ (oneSided x y : SSet) := {
    app m := ↾fun z => ⟨_,land m z⟩
    naturality := by
      intro i j u
      apply ConcreteCategory.hom_ext; intro z
      apply Subtype.ext
      exact NatTrans.naturality_apply (b ≫ target (Prefix C)) u z }
  refine ⟨a,b,l,r,hb,rfl,?_⟩
  apply (cancel_mono (oneSided x y).ι).mp
  rw [Category.assoc,Category.id_comp]
  change toFiber x y ≫ b ≫ target _ = _
  rw [← Category.assoc,hb]
  unfold g
  rw [Category.assoc,Category.assoc,duplicate_target,repeat_target,Category.comp_id]


theorem toFiber_weak [C.Quasicategory] (x y : Vertex C) :
    WeakEquivalence (toFiber x y) := by
  have := oneSided_kan x y
  have := fiberKan x y
  obtain ⟨a,b,l,r,hb,ha,hi⟩ := fiberDeformationData x y
  let H := (b ▷ Δ[1]) ≫ sweep C
  let f : fiber x y ⟶ tw C := first _ _
  have w : H ≫ projection C = toUnit _ ≫ SSet.const (opObjEquiv.symm x,y) := by
    ext m z
    · exact sweep_source (C := C) (n := m.unop) (b.app m z.1) x
        (ConcreteCategory.congr_hom (NatTrans.congr_app l m) z.1) z.2
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app r m) z.1
      exact (sweep_target (C := C) (n := m.unop) (b.app m z.1) z.2).trans
        ((congrArg ((target C).app m) e).trans (congrArg Prod.snd z.1.property))
  let K : fiber x y ⊗ Δ[1] ⟶ fiber x y := pairOver H (toUnit _) w
  have hk : K ≫ f = H := rfl
  have mono : Mono f := by
    constructor
    intro Z u v e
    exact over_ext e (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  apply (MotKan.weakIso _).mpr
  refine MotKan.splitIso _ a K hi ?_ ?_ ?_ <;> apply (cancel_mono f).mp
  · rw [Category.assoc,hk,Category.id_comp]
    unfold H
    rw [ι₀_comp_assoc,sweep_zero,r]
  · rw [Category.assoc,hk]
    unfold H
    rw [ι₁_comp_assoc,sweep_one,← Category.assoc,ha,Category.assoc,Category.assoc]
    rfl
  · rw [Category.assoc,hk]
    unfold H
    rw [← Category.assoc,← comp_whiskerRight,hb,comp_whiskerRight,Category.assoc,sweep_fixed,
      ← Category.assoc,whiskerRight_fst,Category.assoc,Category.assoc]
    rfl

end GeoVolumeTwo.MotYoneda.Twisted
namespace GeoVolumeTwo.MotYoneda.Realization
open GeoVolumeTwo.Mot SSet SimplexCategory
open GeoVolumeTwo.MotMappingCore.LongHom GeoVolumeTwo.MotMappingExistence
variable {K : SSet.{u}} {n m l : SimplexCategory}

def atIndex (z : K.obj (op n)) (a : Index n) : Vertex K :=
  K.map (SimplexCategory.const ⦋0⦌ n a).op z

lemma at_map (z : K.obj (op n)) (f : l ⟶ n) (a : Index l) :
    atIndex (K.map f.op z) a = atIndex z (f.toOrderHom a) := by
  unfold atIndex
  rw [← ConcreteCategory.comp_apply,← K.map_comp,← op_comp]
  rfl

abbrev Faces (A : SSet.{u}) {d : ℕ} (i : Fin (d+2)) :=
  ∀ j, j ≠ i → A _⦋d⦌

def Fills (A : SSet.{u}) {d : ℕ} {i : Fin (d+2)} (w : Faces A i) (z : A _⦋d+1⦌) :=
  ∀ j hj, A.δ j z = w j hj

/-- A locally Kan simplicial category equipped with a coherent simplex for
each simplex of K, compatible with restriction, and a choice of horn fillers. -/
structure Model (K : SSet.{u}) where
  hom : Vertex K → Vertex K → Space.{u}
  unit : ∀ (x : Vertex K) (m : SimplexCategory), (hom x x).val.obj (op m)
  comp : ∀ {x y z : Vertex K} {m : SimplexCategory},
    (hom x y).val.obj (op m) → (hom y z).val.obj (op m) → (hom x z).val.obj (op m)
  left : ∀ {x y m} (a : (hom x y).val.obj (op m)), comp (unit x m) a = a
  right : ∀ {x y m} (a : (hom x y).val.obj (op m)), comp a (unit y m) = a
  assoc : ∀ {x y z w m} (a : (hom x y).val.obj (op m)) (b : (hom y z).val.obj (op m))
    (c : (hom z w).val.obj (op m)), comp (comp a b) c = comp a (comp b c)
  unit_map : ∀ x {m l} (f : l ⟶ m), (hom x x).val.map f.op (unit x m) = unit x l
  comp_map : ∀ {x y z m l} (f : l ⟶ m) (a : (hom x y).val.obj (op m))
    (b : (hom y z).val.obj (op m)),
    (hom x z).val.map f.op (comp a b) =
      comp ((hom x y).val.map f.op a) ((hom y z).val.map f.op b)
  gen : ∀ {n} (z : K.obj (op n)) {a b : Index n} {m} {s : Flag n m},
    Admissible a b s → (hom (atIndex z a) (atIndex z b)).val.obj (op m)
  gen_map : ∀ {n} (z : K.obj (op n)) {a b : Index n} {m} {s : Flag n m}
    (h : Admissible a b s) {l} (f : l ⟶ m),
    (hom _ _).val.map f.op (gen z h) = gen z (Crossing.preFlag h f)
  gen_pull : ∀ {n} (z : K.obj (op n)) {l} (f : l ⟶ n) {a b : Index l} {m} {s : Flag l m}
    (h : Admissible a b s), HEq (gen (K.map f.op z) h) (gen z (admissible_image f h))
  gen_unit : ∀ {n} (z : K.obj (op n)) {a : Index n} {m} {s : Flag n m}
    (h : Admissible a a s), gen z h = unit _ _
  gen_comp : ∀ {n} (z : K.obj (op n)) {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r),
    (∀ k, r k = s k ∪ t k) → gen z d = comp (gen z h) (gen z g)
  fill : ∀ {x y d} {i : Fin (d+2)}, Faces (hom x y).val i → (hom x y).val _⦋d+1⦌
  fill_ok : ∀ {x y d} {i : Fin (d+2)} (w : Faces (hom x y).val i),
    (∃ z, Fills _ w z) → Fills _ w (fill w)

inductive Term (K : SSet.{u}) : Vertex K → Vertex K → SimplexCategory → Type u
  | unit (x : Vertex K) (m : SimplexCategory) : Term K x x m
  | comp {x y z : Vertex K} {m : SimplexCategory} : Term K x y m → Term K y z m → Term K x z m
  | res {x y : Vertex K} {m l : SimplexCategory} : (l ⟶ m) → Term K x y m → Term K x y l
  | gen {n : SimplexCategory} (z : K.obj (op n)) {a b : Index n} {m : SimplexCategory} {s : Flag n m} :
      Admissible a b s → Term K (atIndex z a) (atIndex z b) m
  | fill {x y : Vertex K} {d : ℕ} (i : Fin (d+2)) :
      (∀ j, j ≠ i → Term K x y ⦋d⦌) → Term K x y ⦋d+1⦌

variable {x y z w : Vertex K}

def Term.eval (R : Model K) : ∀ {x y m}, Term K x y m → (R.hom x y).val.obj (op m)
  | _,_,_,.unit x m => R.unit x m
  | _,_,_,.comp a b => R.comp (eval R a) (eval R b)
  | _,_,_,.res f a => (R.hom _ _).val.map f.op (eval R a)
  | _,_,_,.gen z h => R.gen z h
  | _,_,_,.fill i a => R.fill (i := i) (fun j hj => eval R (a j hj))

def Term.Good : ∀ {x y m}, Term K x y m → Prop
  | _,_,_,.unit .. => True
  | _,_,_,.comp a b => Good a ∧ Good b
  | _,_,_,.res _ a => Good a
  | _,_,_,.gen .. => True
  | _,_,_,.fill i a => (∀ j hj, Good (a j hj)) ∧ ∀ R : Model K,
      ∃ z, Fills (R.hom _ _).val (i := i) (fun j hj => eval R (a j hj)) z

abbrev Valid (x y : Vertex K) (m : SimplexCategory) := { a : Term K x y m // a.Good }

def rel (x y : Vertex K) (m : SimplexCategory) : Setoid (Valid x y m) where
  r a b := ∀ R : Model K, Term.eval R a.val = Term.eval R b.val
  iseqv := ⟨fun _ _ => rfl,fun e R => (e R).symm,fun e f R => (e R).trans (f R)⟩

abbrev Ar (x y : Vertex K) (m : SimplexCategory) := Quotient (rel x y m)

def read (R : Model K) (a : Ar x y m) : (R.hom x y).val.obj (op m) :=
  Term.eval R a.out.val

lemma read_mk (R : Model K) (a : Valid x y m) :
    read R (Quotient.mk (rel x y m) a) = Term.eval R a.val :=
  (show ∀ R : Model K, Term.eval R (Quotient.mk (rel x y m) a).out.val = Term.eval R a.val
    from Quotient.exact (Quotient.out_eq (Quotient.mk (rel x y m) a))) R

lemma ext {a b : Ar x y m} (h : ∀ R : Model K, read R a = read R b) : a = b := by
  exact (Quotient.out_eq a).symm.trans ((Quotient.sound (s := rel x y m)
    (a := a.out) (b := b.out) h).trans (Quotient.out_eq b))

def ident (x : Vertex K) (m : SimplexCategory) : Ar x x m :=
  Quotient.mk _ ⟨.unit x m, trivial⟩

def mul (a : Ar x y m) (b : Ar y z m) : Ar x z m :=
  Quotient.mk _ ⟨.comp a.out.val b.out.val, a.out.property,b.out.property⟩

def res (f : l ⟶ m) (a : Ar x y m) : Ar x y l :=
  Quotient.mk _ ⟨.res f a.out.val,a.out.property⟩

def gen (q : K.obj (op n)) {a b : Index n} {s : Flag n m}
    (h : Admissible a b s) : Ar (atIndex q a) (atIndex q b) m :=
  Quotient.mk _ ⟨.gen q h,trivial⟩

@[simp] lemma read_ident (R : Model K) (x : Vertex K) (m : SimplexCategory) :
    read R (ident x m) = R.unit x m := by unfold ident; rw [read_mk]; rfl

@[simp] lemma read_mul (R : Model K) (a : Ar x y m) (b : Ar y z m) :
    read R (mul a b) = R.comp (read R a) (read R b) := by unfold mul; rw [read_mk]; rfl

@[simp] lemma read_res (R : Model K) (f : l ⟶ m) (a : Ar x y m) :
    read R (res f a) = (R.hom x y).val.map f.op (read R a) := by unfold res; rw [read_mk]; rfl

@[simp] lemma read_gen (R : Model K) (q : K.obj (op n)) {a b : Index n} {s : Flag n m}
    (h : Admissible a b s) : read R (gen q h) = R.gen q h := by unfold gen; rw [read_mk]; rfl

def paths (x y : Vertex K) : SSet.{u} where
  obj m := Ar x y m.unop
  map f := ↾res f.unop
  map_id := by
    intro m
    apply ConcreteCategory.hom_ext
    intro a
    apply ext
    intro R
    change read R (res (𝟙 m).unop a) = read R a
    rw [read_res,Quiver.Hom.op_unop,CategoryTheory.Functor.map_id]; rfl
  map_comp := by
    intro i j k f g
    apply ConcreteCategory.hom_ext
    intro a
    apply ext
    intro R
    change read R (res (f ≫ g).unop a) = read R (res g.unop (res f.unop a))
    simp only [read_res,Quiver.Hom.op_unop,Functor.map_comp]
    rfl

def project (R : Model K) (x y : Vertex K) : paths x y ⟶ (R.hom x y).val where
  app _ := ↾read R
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro a
    exact read_res R f.unop a

lemma compatible_map {A D : SSet.{u}} {d : ℕ} {i : Fin (d+2)}
    (f : ∀ j, j ≠ i → (Δ[d] ⟶ A)) (h : horn.IsCompatible f) (p : A ⟶ D) :
    horn.IsCompatible (i := i) (fun j hj => f j hj ≫ p) := by
  obtain ⟨a,e⟩ := h.exists_desc
  simpa only [← Category.assoc,e] using horn.IsCompatible.of_hom (i := i) (a ≫ p)

instance pathsKan (x y : Vertex K) : (paths x y).KanComplex := by
  rw [KanComplex.iff]
  intro d i f hf
  let t (j) (hj : j ≠ i) : Ar x y ⦋d⦌ := SSet.yonedaEquiv (f j hj)
  have good (R : Model K) : ∃ z, Fills (R.hom x y).val (i := i)
      (fun j hj => read R (t j hj)) z := by
    obtain ⟨a,ha⟩ := KanComplex.iff.mp (R.hom x y).property _
      (compatible_map f hf (project R x y))
    refine ⟨SSet.yonedaEquiv a,fun j hj => ?_⟩
    rw [← stdSimplex.yonedaEquiv_δ_comp,ha,SSet.yonedaEquiv_comp]
    rfl
  let q : Valid x y ⦋d+1⦌ := ⟨.fill i (fun j hj => (t j hj).out.val),
    fun j hj => (t j hj).out.property,good⟩
  let b : (paths x y) _⦋d+1⦌ := Quotient.mk _ q
  refine ⟨SSet.yonedaEquiv.symm b,fun j hj => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply]
  apply ext
  intro R
  change read R (res (δ j) (Quotient.mk _ q)) = read R (t j hj)
  rw [read_res,read_mk]
  exact R.fill_ok _ (good R) j hj

@[simp] lemma ident_mul (a : Ar x y m) : mul (ident x m) a = a := by
  apply ext; intro R; rw [read_mul,read_ident,R.left]

@[simp] lemma mul_ident (a : Ar x y m) : mul a (ident y m) = a := by
  apply ext; intro R; rw [read_mul,read_ident,R.right]

lemma mul_assoc (a : Ar x y m) (b : Ar y z m) (c : Ar z w m) :
    mul (mul a b) c = mul a (mul b c) := by
  apply ext; intro R; simp only [read_mul,R.assoc]

lemma res_mul (f : l ⟶ m) (a : Ar x y m) (b : Ar y z m) :
    res f (mul a b) = mul (res f a) (res f b) := by
  apply ext; intro R; simp only [read_mul,read_res,R.comp_map]

variable {a b c : Index n} {s t r : Flag n m}

lemma res_gen (f : l ⟶ m) (q : K.obj (op n)) (h : Admissible a b s) :
    res f (gen q h) = gen q (Crossing.preFlag h f) := by
  apply ext; intro R; simp only [read_gen,read_res,R.gen_map]

lemma gen_unit (q : K.obj (op n)) (h : Admissible a a s) :
    gen q h = ident _ _ := by
  apply ext; intro R; rw [read_gen,read_ident,R.gen_unit]

lemma gen_comp (q : K.obj (op n)) (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (e : ∀ k, r k = s k ∪ t k) :
    gen q d = mul (gen q h) (gen q g) := by
  apply ext; intro R; simp only [read_mul,read_gen]; exact R.gen_comp _ h g d e

lemma hext {x' y' : Vertex K} {u : Ar x y m} {v : Ar x' y' m}
    (ex : x = x') (ey : y = y') (h : ∀ R : Model K, HEq (read R u) (read R v)) :
    HEq u v := by
  subst x' y'
  exact heq_of_eq (ext fun R => eq_of_heq (h R))

lemma gen_pull (q : K.obj (op n)) (f : l ⟶ n) {i j : Index l} {w : Flag l m}
    (h : Admissible i j w) :
    HEq (gen (K.map f.op q) h) (gen q (admissible_image f h)) := by
  apply hext (at_map q f i) (at_map q f j)
  intro R
  rw [read_gen,read_gen]
  exact R.gen_pull q f h

def flip (s : Flag n m) : Flag n m := fun i => Fin.rev '' s i

lemma flip_ok (h : Admissible a b s) : Admissible b.rev a.rev (flip s) := by
  refine ⟨fun _ _ p => Set.image_mono (h.1 p),fun i =>
    ⟨Set.mem_image_of_mem _ (h.2 i).2.1,Set.mem_image_of_mem _ (h.2 i).1,?_⟩⟩
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨Fin.rev_le_rev.mpr ((h.2 i).2.2 hj).2,Fin.rev_le_rev.mpr ((h.2 i).2.2 hj).1⟩

lemma flip_image (f : l ⟶ n) (u : Flag l m) :
    imageFlag (rev.map f) (flip u) = flip (imageFlag f u) := by
  funext i
  simp only [imageFlag,flip,Set.image_image]
  congr 1
  funext j
  erw [rev_map_apply,Fin.rev_rev]

lemma gen_congr (q : K.obj (op n)) {a' b' : Index n} (h : Admissible a b s)
    (g : Admissible a' b' t) (p : a = a') (v : b = b') (k : s = t) :
    HEq (gen q h) (gen q g) := by subst_vars; rfl

lemma gen_flip_pull (q : K.obj (op n)) (f : l ⟶ n) {i j : Index l} {w : Flag l m}
    (h : Admissible i j w) :
    HEq (gen (K.map (rev.map f).op q) (flip_ok h))
      (gen q (flip_ok (admissible_image f h))) := by
  refine (gen_pull q (rev.map f) (flip_ok h)).trans ?_
  apply gen_congr
  · erw [rev_map_apply,Fin.rev_rev]
  · erw [rev_map_apply,Fin.rev_rev]
  · exact flip_image f w

def space (x y : Vertex K) : Space.{u} := ⟨paths x y,pathsKan _ _⟩

def act (p q : K.obj (op n)) (h : Admissible a b s) :
    Row (space (atIndex p a.rev) (atIndex q a)) (space (atIndex p b.rev) (atIndex q b)) m :=
  fun v => mul (mul (gen p (flip_ok h)) v) (gen q h)

lemma act_nat (p q : K.obj (op n)) (h : Admissible a b s) (f : l ⟶ m) v :
    act p q (Crossing.preFlag h f) (res f v) = res f (act p q h v) := by
  unfold act
  rw [res_mul,res_mul,res_gen,res_gen]
  rfl

lemma act_comp (p q : K.obj (op n)) (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (e : ∀ i, r i = s i ∪ t i) v :
    act p q d v = act p q g (act p q h v) := by
  have k : ∀ i, flip r i = flip t i ∪ flip s i := by
    intro i; rw [flip,e,Set.image_union,Set.union_comm]; rfl
  unfold act
  rw [gen_comp q h g d e,gen_comp p (flip_ok g) (flip_ok h) (flip_ok d) k]
  change Ar (atIndex p a.rev) (atIndex q a) m at v
  simp only [mul_assoc]
  rfl

def whisker (u : Ar x y m) (v : Ar z w m) : Row (space y z) (space x w) m :=
  fun a => mul (mul u a) v

lemma whisker_heq {x' y' z' w' : Vertex K}
    {u : Ar x y m} {v : Ar z w m} {u' : Ar x' y' m} {v' : Ar z' w' m}
    (e : x = x') (g : y = y') (p : z = z') (k : w = w')
    (h : HEq u u') (j : HEq v v') : HEq (whisker u v) (whisker u' v') := by
  subst_vars
  rfl

lemma at_flip (p : K.obj (op n)) (f : l ⟶ n) (i : Index l) :
    atIndex (K.map (rev.map f).op p) i.rev = atIndex p (f.toOrderHom i).rev := by
  rw [at_map]
  erw [rev_map_apply,Fin.rev_rev]

def actionCube (p q : K.obj (op n)) (a b : Index n) :
    cube.{u} a b ⊗ paths (atIndex p a.rev) (atIndex q a) ⟶
      paths (atIndex p b.rev) (atIndex q b) where
  app _ := ↾fun v => act p q v.1.down.property v.2
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro v
    exact act_nat p q v.1.down.property f.unop v.2

def homSimplex (p q : K.obj (op n)) : Spaces.{u}.obj (op n) where
  ob a := space (atIndex p a.rev) (atIndex q a)
  act i j m s h :=
    (SSet.yonedaEquiv.symm (show (cube.{u} i j).obj (op m) from ⟨⟨s,h⟩⟩) ▷ _) ≫
      actionCube p q i j
  inv _ _ _ _ _ h := by contradiction
  natural _ _ _ _ _ _ _ _ := rfl
  unit i m s h _ := by
    intro v
    change mul (mul (gen p (flip_ok h)) v) (gen q h) = v
    erw [gen_unit,gen_unit,ident_mul,mul_ident]
  comp _ _ _ _ _ _ _ h g d e := act_comp p q h g d e

lemma homSimplex_pull (p q : K.obj (op n)) (f : l ⟶ n) :
    homSimplex (K.map (rev.map f).op p) (K.map f.op q) =
      (homSimplex p q).restrict f := by
  apply row_ext
  · funext i
    change space _ _ = space _ _
    erw [at_flip p f i,at_map q f i]
  · intro i j m s h
    exact whisker_heq (at_flip p f j) (at_flip p f i) (at_map q f i) (at_map q f j)
      (gen_flip_pull p f h) (gen_pull q f h)

variable {B : SSet.{u+1}} (P : B ⟶ SSet.uliftFunctor.{u+1,u}.obj K)

def down (p : B.obj (op n)) : K.obj (op n) := (P.app _ p).down

lemma down_map (p : B.obj (op n)) (f : l ⟶ n) :
    down P (B.map f.op p) = K.map f.op (down P p) :=
  congrArg ULift.down (NatTrans.naturality_apply P f.op p)

/-- The hom diagram for a small model of the source. -/
def hom : B.op ⊗ B ⟶ Spaces.{u} where
  app _ := ↾fun z => homSimplex (down P (opObjEquiv z.1)) (down P z.2)
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    rintro ⟨p,q⟩
    change homSimplex (down P (B.map (rev.map f.unop).op (opObjEquiv p)))
      (down P (B.map f q)) = _
    erw [down_map,down_map P q f.unop]
    exact homSimplex_pull _ _ _

open Twisted Twisted.Horn GeoVolumeTwo.Mot.KernelInterface

/-- For a crossing flag, retain its vertices at time one and put copies on
both sides of the twisted simplex. -/
def joined (e : n ⟶ ⦋1⦌) (s : Flag n m) : Flag (twice n) m :=
  fun j => { k | ∃ i ∈ s j, e.toOrderHom i = 1 ∧ (k = left i ∨ k = right i) }

lemma joined_ok (e : n ⟶ ⦋1⦌) (h : Admissible a b s) (w : e.toOrderHom b = 1) :
    Admissible (left b) (right b) (joined e s) := by
  refine ⟨?_,fun j => ⟨⟨b,(h.2 j).2.1,w,.inl rfl⟩,⟨b,(h.2 j).2.1,w,.inr rfl⟩,?_⟩⟩
  · rintro i j hij k ⟨d,hd,f,g⟩
    exact ⟨d,h.1 hij hd,f,g⟩
  · rintro k ⟨d,hd,_,rfl|rfl⟩
    · exact ⟨(leftHalf n.len).toOrderHom.monotone (Fin.rev_le_rev.mpr ((h.2 j).2.2 hd).2),
        (lr _ _).le⟩
    · exact ⟨(lr _ _).le,(rightHalf n.len).toOrderHom.monotone ((h.2 j).2.2 hd).2⟩

lemma joined_pull (e : n ⟶ ⦋1⦌) (f : l ⟶ n) (w : Flag l m) :
    imageFlag (double.map f) (joined (f ≫ e) w) = joined e (imageFlag f w) := by
  funext j
  ext k
  constructor
  · rintro ⟨_,⟨i,hi,h,rfl|rfl⟩,rfl⟩
    · exact ⟨_,⟨i,hi,rfl⟩,h,.inl (double_left f i)⟩
    · exact ⟨_,⟨i,hi,rfl⟩,h,.inr (double_right f i)⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,h,rfl|rfl⟩
    · exact ⟨left i,⟨i,hi,h,.inl rfl⟩,double_left f i⟩
    · exact ⟨right i,⟨i,hi,h,.inr rfl⟩,double_right f i⟩

lemma joined_before (e : n ⟶ ⦋1⦌) (h : Admissible a b s) (k : e.toOrderHom b = 0)
    (u : ∀ i, r i = s i ∪ t i) : joined e r = joined e t := by
  funext j
  ext v
  constructor
  · rintro ⟨i,hi,he,hv⟩
    rw [u] at hi
    rcases hi with hi | hi
    · have l := e.toOrderHom.monotone ((h.2 j).2.2 hi).2
      rw [k,he] at l
      contradiction
    · exact ⟨i,hi,he,hv⟩
  · rintro ⟨i,hi,he,hv⟩
    exact ⟨i,by rw [u]; exact Or.inr hi,he,hv⟩

lemma joined_after (e : n ⟶ ⦋1⦌) (g : Admissible b c t) (k : e.toOrderHom b = 1)
    (u : ∀ i, r i = s i ∪ t i) (j) :
    joined e r j = (imageFlag (leftHalf n.len) (flip t) j ∪ joined e s j) ∪
      imageFlag (rightHalf n.len) t j := by
  have up (i) (hi : i ∈ t j) : e.toOrderHom i = 1 := by
    have l := e.toOrderHom.monotone ((g.2 j).2.2 hi).1
    rw [k] at l
    exact le_antisymm (Fin.le_last _) l
  ext v
  constructor
  · rintro ⟨i,hi,he,hv⟩
    rw [u] at hi
    rcases hi with hi|hi
    · exact .inl (.inr ⟨i,hi,he,hv⟩)
    · rcases hv with rfl|rfl
      · exact .inl (.inl ⟨_,⟨i,hi,rfl⟩,rfl⟩)
      · exact .inr ⟨i,hi,rfl⟩
  · rintro ((⟨_,⟨i,hi,rfl⟩,rfl⟩|⟨i,hi,he,hv⟩)|⟨i,hi,rfl⟩)
    · exact ⟨i,by rw [u]; exact Or.inr hi,up i hi,.inl rfl⟩
    · exact ⟨i,by rw [u]; exact Or.inl hi,he,hv⟩
    · exact ⟨i,by rw [u]; exact Or.inr hi,up i hi,.inr rfl⟩

lemma join_comp {N : SimplexCategory} {i j k : Index N} {v w : Flag N m}
    (h : Admissible i j v) (g : Admissible j k w) :
    Admissible i k (fun l => v l ∪ w l) := by
  refine ⟨fun _ _ u => Set.union_subset_union (h.1 u) (g.1 u),
    fun l => ⟨Or.inl (h.2 l).1, Or.inr (g.2 l).2.1, ?_⟩⟩
  have p := ((h.2 l).2.2 (h.2 l).1).2
  have q := ((g.2 l).2.2 (g.2 l).1).2
  rintro d (hd|hd)
  · exact ⟨((h.2 l).2.2 hd).1,((h.2 l).2.2 hd).2.trans q⟩
  · exact ⟨p.trans ((g.2 l).2.2 hd).1,((g.2 l).2.2 hd).2⟩

variable (q : B.obj (op (twice n)))

abbrev L := down P (B.map (leftHalf n.len).op q)
abbrev R := down P (B.map (rightHalf n.len).op q)
abbrev start (i : Index n) := atIndex (L P q) i.rev
abbrev finish (i : Index n) := atIndex (R P q) i

lemma start_eq (i : Index n) : start P q i = atIndex (down P q) (left i) := by
  unfold start L
  rw [down_map,at_map]
  rfl

lemma finish_eq (i : Index n) : finish P q i = atIndex (down P q) (right i) := by
  unfold finish R
  rw [down_map,at_map]
  rfl

def move {x' y' : Vertex K} (e : x = x') (g : y = y') (v : Ar x' y' m) : Ar x y m :=
  e.symm ▸ g.symm ▸ v

lemma move_heq {x' y' : Vertex K} (e : x = x') (g : y = y') (v : Ar x' y' m) :
    HEq (move e g v) v := by subst_vars; rfl

lemma mul_heq {x' y' z' : Vertex K} {u : Ar x y m} {v : Ar y z m}
    {u' : Ar x' y' m} {v' : Ar y' z' m}
    (p : x = x') (k : y = y') (e : z = z') (l : HEq u u') (r : HEq v v') :
    HEq (mul u v) (mul u' v') := by subst_vars; rfl

lemma res_heq {x' y' : Vertex K} {u : Ar x y m} {v : Ar x' y' m}
    (p : x = x') (k : y = y') (e : HEq u v) (f : l ⟶ m) :
    HEq (res f u) (res f v) := by subst_vars; rfl

def sectionValue (e : n ⟶ ⦋1⦌) (h : Admissible a b s) (j : e.toOrderHom b = 1) :
    Ar (start P q b) (finish P q b) m :=
  move (start_eq P q b) (finish_eq P q b) (gen (down P q) (joined_ok e h j))

lemma section_heq (e : n ⟶ ⦋1⦌) (h : Admissible a b s) (j : e.toOrderHom b = 1) :
    HEq (sectionValue P q e h j) (gen (down P q) (joined_ok e h j)) :=
  move_heq _ _ _

lemma section_nat (e : n ⟶ ⦋1⦌) (h : Admissible a b s) (j : e.toOrderHom b = 1)
    (f : l ⟶ m) :
    sectionValue P q e (Crossing.preFlag h f) j = res f (sectionValue P q e h j) := by
  apply eq_of_heq
  refine (section_heq P q e _ j).trans (HEq.trans ?_
    (res_heq (start_eq P q b) (finish_eq P q b) (section_heq P q e h j) f).symm)
  rw [res_gen]
  rfl

lemma section_after (e : n ⟶ ⦋1⦌) (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (u : ∀ i, r i = s i ∪ t i)
    (j : e.toOrderHom b = 1) (k : e.toOrderHom c = 1) :
    sectionValue P q e d k = act (L P q) (R P q) g (sectionValue P q e h j) := by
  have gl : HEq (gen (L P q) (flip_ok g))
      (gen (down P q) (admissible_image (leftHalf n.len) (flip_ok g))) := by
    unfold L
    rw [down_map]
    exact gen_pull _ _ _
  have gr : HEq (gen (R P q) g)
      (gen (down P q) (admissible_image (rightHalf n.len) g)) := by
    unfold R
    rw [down_map]
    exact gen_pull _ _ _
  have h₁ := admissible_image (leftHalf n.len) (flip_ok g)
  have h₂ := joined_ok e h j
  have h₃ := admissible_image (rightHalf n.len) g
  have sub := mul_heq (start_eq P q c) (start_eq P q b) (finish_eq P q b) gl
    (section_heq P q e h j)
  have both := mul_heq (start_eq P q c) (finish_eq P q b) (finish_eq P q c) sub gr
  apply eq_of_heq
  refine (section_heq P q e d k).trans (HEq.trans ?_ both.symm)
  exact heq_of_eq ((gen_comp (down P q) (join_comp h₁ h₂) h₃ (joined_ok e d k)
    (joined_after e g j u)).trans (congrArg (fun v => mul v (gen (down P q) h₃))
      (gen_comp (down P q) h₁ h₂ _ (fun _ => rfl))))

lemma section_pull (e : n ⟶ ⦋1⦌) (f : l ⟶ n) {i j : Index l} {w : Flag l m}
    (h : Admissible i j w) (k : (f ≫ e).toOrderHom j = 1) :
    HEq (sectionValue P (B.map (double.map f).op q) (f ≫ e) h k)
      (sectionValue P q e (admissible_image f h) k) := by
  refine (section_heq P _ _ h k).trans (HEq.trans ?_ (section_heq P q _ _ k).symm)
  erw [down_map]
  exact (gen_pull _ (double.map f) (joined_ok (f ≫ e) h k)).trans
    (gen_congr _ _ _ (double_left f j) (double_right f j) (joined_pull e f w))

lemma section_before (e : n ⟶ ⦋1⦌) (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (u : ∀ i, r i = s i ∪ t i)
    (j : e.toOrderHom b = 0) (k : e.toOrderHom c = 1) :
    sectionValue P q e d k = sectionValue P q e g k := by
  apply eq_of_heq
  exact (section_heq P _ _ d k).trans
    ((gen_congr _ _ _ rfl rfl (joined_before e h j u)).trans (section_heq P _ _ g k).symm)

open Crossing
open GeoVolumeTwo.MotMappingCore

lemma const_heq {A : Type u} {X Y : Type u} {x : X} {y : Y} (h : HEq x y) :
    HEq (fun _ : A => x) (fun _ : A => y) := by cases h; rfl

def sections : Crossing.Limit.Sections (projection B ≫ hom P) (𝟙_ SSet) (𝟙_ SSet) where
  send z _ _ _ _ h _ j _ := sectionValue P z.1 (label z) h j
  nat z _ _ _ _ h _ j _ f _ := section_nat P z.1 (label z) h j f
  reindex := by
    intro n z l f i j m w h i₀ j₁
    have e : label (pull z f) = f ≫ label z := by
      change stdSimplex.objEquiv ((Δ[1] : SSet).map f.op z.2.1) = _
      rw [stdSimplex.map_apply,Equiv.apply_symm_apply]; rfl
    change HEq (fun _ : (𝟙_ SSet.{u}).obj (op m) =>
      sectionValue P (B.map (double.map f).op z.1) (label (pull z f)) h j₁) _
    have aux (v : l ⟶ ⦋1⦌) (p : v = f ≫ label z) (jv : v.toOrderHom j = 1) :
        HEq (sectionValue P (B.map (double.map f).op z.1) v h jv)
          (sectionValue P z.1 (label z) (admissible_image f h) j₁) := by
      subst v
      exact section_pull P z.1 (label z) f h jv
    exact const_heq (aux _ e j₁)
  before z _ _ _ _ _ _ _ h g d u _ j k _ := section_before P z.1 (label z) h g d u j k
  after z _ _ _ _ _ _ _ h g d u _ j k _ := section_after P z.1 (label z) h g d u j k

def point : Space.{u} := ⟨𝟙_ SSet,Pointwise.unitKan⟩

def sectionPrism : MappingCore.Prism (𝟙_ SSet) (fixed (tw B) point) (projection B ≫ hom P) :=
  encode (Crossing.Limit.Sections.bridge (X := point) (sections P))

def sectionMap : tw B ⟶ Mapping Δ[1] Spaces.{u} :=
  curry ((β_ _ _).hom ≫ (tw B ◁ (ρ_ Δ[1]).inv) ≫ (sectionPrism P).val)

lemma start_section : sectionMap P ≫ evalAt _ 1 0 = SSet.const (vertex point) := by
  rw [← end_uncurry, sectionMap, uncurry_curry]
  exact (congrArg (fun g => (ρ_ (tw B)).inv ≫ g) (sectionPrism P).property.1).trans
    (SSet.comp_const ((ρ_ (tw B)).inv ≫ fst _ (𝟙_ SSet)) _)

lemma finish_section : sectionMap P ≫ evalAt _ 1 1 = projection B ≫ hom P := by
  rw [← end_uncurry,sectionMap,uncurry_curry]
  refine (congrArg (fun g => (ρ_ (tw B)).inv ≫ g) (sectionPrism P).property.2).trans ?_
  change (ρ_ (tw B)).inv ≫ (ρ_ (tw B)).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]

def kernelOfMap : Kernel B where
  hom := hom P
  pt := vertex point
  unit := rfl
  sectionMap := sectionMap P
  start := start_section P
  finish := finish_section P

def kernel (h : Small.{u} B.N) : Kernel B :=
  kernelOfMap (shrinkIso (smallLevels h)).inv

end GeoVolumeTwo.MotYoneda.Realization
namespace GeoVolumeTwo.MotYoneda.Realization
open GeoVolumeTwo.Mot SSet SimplexCategory
open GeoVolumeTwo.MotMappingCore.LongHom GeoVolumeTwo.MotMappingExistence
open GeoVolumeTwo.MotMappingEnriched
variable {K : SSet.{u}} {n m l : SimplexCategory}
variable {X Y Z : Space.{u}}

/-- The ordinary simplicial exponential displayed using parameter-first maps. -/
def families (X Y : Space.{u}) : SSet.{u} where
  obj m := Family m.unop X.val Y.val
  map f := ↾fun a => (stdSimplex.map f.unop ▷ X.val) ≫ a
  map_id := by intro m; ext a; simp
  map_comp := by intro i j k f g; ext a; simp [comp_whiskerRight]

def familiesIso (X Y : Space.{u}) : Mapping X.val Y.val ≅ families X Y := by
  let e : Mapping X.val Y.val ⟶ families X Y := {
    app _ := ↾family X Y
    naturality := by
      intro i j f
      apply ConcreteCategory.hom_ext
      intro z
      exact family_natural X Y z f.unop }
  let u : families X Y ⟶ Mapping X.val Y.val := {
    app _ := ↾fun a => SSet.yonedaEquiv (curry ((β_ _ _).inv ≫ a))
    naturality := by
      intro i j f
      apply ConcreteCategory.hom_ext
      intro a
      change SSet.yonedaEquiv (curry ((β_ _ _).inv ≫ (stdSimplex.map f.unop ▷ _) ≫ a)) =
        (Mapping _ _).map f (SSet.yonedaEquiv (curry ((β_ _ _).inv ≫ a)))
      apply SSet.yonedaEquiv.symm.injective
      erw [Equiv.symm_apply_apply]
    }
  refine ⟨e,u,?_,?_⟩
  · ext i z
    change SSet.yonedaEquiv (curry ((β_ _ _).inv ≫ family X Y z)) = z
    rw [family,Iso.inv_hom_id_assoc,curry_uncurry,Equiv.apply_symm_apply]
  · apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro a
    change family X Y (SSet.yonedaEquiv (curry ((β_ _ _).inv ≫ a))) = a
    erw [family,Equiv.symm_apply_apply,uncurry_curry,Iso.hom_inv_id_assoc]

lemma familiesKan (X Y : Space.{u}) : (families X Y).KanComplex := by
  have : Y.val.KanComplex := Y.property
  have : (Mapping X.val Y.val).KanComplex := inferInstance
  rw [KanComplex.iff]
  intro d i f hf
  obtain ⟨a,e⟩ := KanComplex.iff.mp this _ (compatible_map f hf (familiesIso X Y).inv)
  exact ⟨a ≫ (familiesIso X Y).hom,fun j hj => by
    rw [← Category.assoc,e,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

def familySpace (X Y : Space.{u}) : Space.{u} := ⟨families X Y,familiesKan _ _⟩

def compose {A D E : SSet.{u}} (f : Family m A D) (g : Family m D E) : Family m A E :=
  CartesianMonoidalCategory.lift (fst _ _) f ≫ g

lemma family_ext {A D : SSet.{u}} {f g : Family m A D}
    (e : ∀ (l : SimplexCategory) (a : l ⟶ m) x,
      run ((stdSimplex.map a ▷ _) ≫ f) x = run ((stdSimplex.map a ▷ _) ≫ g) x) : f = g := by
  ext i z
  obtain ⟨a,x⟩ := z
  obtain ⟨a,rfl⟩ := stdSimplex.objEquiv.symm.surjective a
  have w := e _ a x
  have h : (stdSimplex.map a).app i (stdSimplex.objEquiv.symm (𝟙 _)) =
      stdSimplex.objEquiv.symm a := by
    change stdSimplex.objEquiv.symm (𝟙 _ ≫ a) = _
    rw [Category.id_comp]
  change f.app _ ((stdSimplex.map a).app i (stdSimplex.objEquiv.symm (𝟙 _)),x) =
    g.app _ ((stdSimplex.map a).app i (stdSimplex.objEquiv.symm (𝟙 _)),x) at w
  rw [h] at w
  exact w

lemma compose_map {A D E : SSet.{u}} (f : Family m A D) (g : Family m D E) (a : l ⟶ m) :
    (stdSimplex.map a ▷ _) ≫ compose f g =
      compose ((stdSimplex.map a ▷ _) ≫ f) ((stdSimplex.map a ▷ _) ≫ g) := by
  ext i z
  rfl

def chooseFill (A : SSet.{u}) {d : ℕ} {i : Fin (d+2)} (v : Faces A i) : A _⦋d+1⦌ := by
  classical
  by_cases h : ∃ z, Fills A v z
  · exact h.choose
  · exact A.σ 0 (v (if i = 0 then Fin.last _ else 0) (by split <;> simp_all [ne_comm]))

lemma chooseFill_ok (A : SSet.{u}) {d : ℕ} {i : Fin (d+2)} (v : Faces A i)
    (h : ∃ z, Fills A v z) : Fills A v (chooseFill A v) := by
  unfold chooseFill
  rw [dite_eq_left h]
  exact h.choose_spec

variable {B : SSet.{u+1}} (Q : SSet.uliftFunctor.{u+1,u}.obj K ⟶ B) (F : B.op ⟶ Spaces.{u})

def contra (q : K.obj (op n)) : Spaces.{u}.obj (op n) :=
  F.app _ (opObjEquiv.symm (Q.app _ ⟨q⟩))

lemma contra_pull (q : K.obj (op n)) (f : l ⟶ n) :
    contra Q F (K.map f.op q) = (contra Q F q).restrict (rev.map f) := by
  have e : rev.map (rev.map f) = f := by
    ext : 2
    funext i
    erw [rev_map_apply,rev_map_apply,Fin.rev_rev,Fin.rev_rev]
  refine Eq.trans ?_ (NatTrans.naturality_apply F (rev.map f).op
    (opObjEquiv.symm (Q.app _ ⟨q⟩)))
  rw [op_map,Quiver.Hom.unop_op,e,Equiv.apply_symm_apply]
  exact congrArg (fun z : B.obj (op l) => F.app _ (opObjEquiv.symm z)) (NatTrans.naturality_apply Q f.op ⟨q⟩)

def value (x : Vertex K) := (contra Q F x).ob 0

lemma value_eq (q : K.obj (op n)) (i : Index n) :
    value Q F (atIndex q i) = (contra Q F q).ob i.rev := by
  unfold value atIndex
  rw [contra_pull]
  change (contra Q F q).ob ((rev.map (SimplexCategory.const ⦋0⦌ n i)).toOrderHom 0) = _
  erw [rev_map_apply]
  rfl

variable {a b c : Index n} {s t r : Flag n m}

def moveFamily {X' Y' : Space.{u}} (p : X = X') (q : Y = Y') (v : Family m X'.val Y'.val) :
    Family m X.val Y.val := p.symm ▸ q.symm ▸ v

lemma moveFamily_heq {X' Y' : Space.{u}} (p : X = X') (q : Y = Y') (v : Family m X'.val Y'.val) :
    HEq (moveFamily p q v) v := by subst_vars; rfl

def applyFlag (q : K.obj (op n)) (h : Admissible a b s) :
    Family m (value Q F (atIndex q b)).val (value Q F (atIndex q a)).val :=
  moveFamily (value_eq Q F q b) (value_eq Q F q a) ((contra Q F q).act _ _ _ _ (flip_ok h))

lemma flag_heq (q : K.obj (op n)) (h : Admissible a b s) :
    HEq (applyFlag Q F q h) ((contra Q F q).act _ _ _ _ (flip_ok h)) :=
  moveFamily_heq _ _ _

lemma flag_map (q : K.obj (op n)) (h : Admissible a b s) (f : l ⟶ m) :
    (stdSimplex.map f ▷ _) ≫ applyFlag Q F q h = applyFlag Q F q (Crossing.preFlag h f) := by
  have e := (contra Q F q).natural _ _ _ _ (flip_ok h) _ f (Crossing.preFlag (flip_ok h) f)
  unfold applyFlag
  change _ = moveFamily _ _ ((contra Q F q).act _ _ _ _ (Crossing.preFlag (flip_ok h) f))
  rw [e]
  generalize (contra Q F q).act _ _ _ _ (flip_ok h) = v
  exact (show ∀ {X Y X' Y' : Space.{u}} (p : X = X') (q : Y = Y')
    (g : Family m X'.val Y'.val), (stdSimplex.map f ▷ _) ≫ moveFamily p q g =
      moveFamily p q ((stdSimplex.map f ▷ _) ≫ g) from by intros; subst_vars; rfl) _ _ _

lemma run_heq {X' Y' : Space.{u}} {f : Family m X.val Y.val} {g : Family m X'.val Y'.val}
    (p : X = X') (q : Y = Y') (e : HEq f g) : HEq (run f) (run g) := by subst_vars; rfl

lemma run_flag (q : K.obj (op n)) (h : Admissible a b s) :
    HEq (run (applyFlag Q F q h)) (row (contra Q F q) (flip_ok h)) :=
  run_heq (value_eq Q F q b) (value_eq Q F q a) (flag_heq Q F q h)

lemma flag_unit (q : K.obj (op n)) (h : Admissible a a s) :
    applyFlag Q F q h = snd _ _ := by
  apply family_ext
  intro l f x
  rw [flag_map]
  let d := flip_ok (Crossing.preFlag h f)
  exact moveUnit (value_eq Q F q a) (run_flag Q F q (Crossing.preFlag h f))
    ((contra Q F q).unit _ _ _ d (by
      intro i
      ext j
      exact ⟨fun p => Set.mem_singleton_iff.mpr (le_antisymm ((d.2 i).2.2 p).2
        ((d.2 i).2.2 p).1), by rintro rfl; exact (d.2 i).1⟩)) x

lemma flag_comp (q : K.obj (op n)) (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (e : ∀ i, r i = s i ∪ t i) :
    applyFlag Q F q d = compose (applyFlag Q F q g) (applyFlag Q F q h) := by
  apply family_ext
  intro l f x
  rw [compose_map,flag_map,flag_map,flag_map]
  have u (i) : flip (r ∘ f.toOrderHom) i =
      flip (t ∘ f.toOrderHom) i ∪ flip (s ∘ f.toOrderHom) i := by
    simp only [flip,Function.comp_apply,e,Set.image_union,Set.union_comm]
  exact moveComp (value_eq Q F q c) (value_eq Q F q b) (value_eq Q F q a)
    (run_flag Q F q (Crossing.preFlag g f)) (run_flag Q F q (Crossing.preFlag h f))
    (run_flag Q F q (Crossing.preFlag d f))
    ((contra Q F q).comp _ _ _ _ _ _ _ _ _ _ u) x

lemma act_congr {X Y : Spaces.{u}.obj (op n)} {a' b' : Index n}
    (h : Admissible a b s) (g : Admissible a' b' t) (e : X = Y)
    (p : a = a') (v : b = b') (k : s = t) :
    HEq (X.act _ _ _ _ h) (Y.act _ _ _ _ g) := by subst_vars; rfl

lemma flag_pull (q : K.obj (op n)) (f : l ⟶ n) {i j : Index l} {w : Flag l m}
    (h : Admissible i j w) :
    HEq (applyFlag Q F (K.map f.op q) h) (applyFlag Q F q (admissible_image f h)) := by
  refine (flag_heq Q F _ _).trans (HEq.trans ?_ (flag_heq Q F _ _).symm)
  rw [contra_pull]
  exact act_congr (admissible_image (rev.map f) (flip_ok h)) _ rfl
    (by erw [rev_map_apply,Fin.rev_rev]) (by erw [rev_map_apply,Fin.rev_rev]) (flip_image f w)

def presheafModel : Model K where
  hom x y := familySpace (value Q F y) (value Q F x)
  unit _ _ := snd _ _
  comp a b := compose b a
  left a := by change compose _ _ = _; ext; rfl
  right a := by change compose _ _ = _; ext; rfl
  assoc a b c := by change compose _ _ = compose _ _; ext; rfl
  unit_map _ _ _ _ := rfl
  comp_map f a b := compose_map b a f
  gen q _ _ _ _ h := applyFlag Q F q h
  gen_map q _ _ _ _ h _ f := flag_map Q F q h f
  gen_pull q _ f _ _ _ _ h := flag_pull Q F q f h
  gen_unit q _ _ _ h := flag_unit Q F q h
  gen_comp q _ _ _ _ _ _ _ h g d e := flag_comp Q F q h g d e
  fill := chooseFill _
  fill_ok := chooseFill_ok _

variable {x y z : Vertex K}

def applyArrow (a : Ar x y m) :
    Family m (value Q F y).val (value Q F x).val :=
  read (presheafModel Q F) a

lemma apply_ident (x : Vertex K) (m : SimplexCategory) :
    applyArrow Q F (ident x m) = snd _ _ := read_ident _ _ _

lemma apply_mul (f : Ar x y m) (g : Ar y z m) :
    applyArrow Q F (mul f g) = compose (applyArrow Q F g) (applyArrow Q F f) :=
  read_mul _ _ _

lemma apply_gen (q : K.obj (op n)) (h : Admissible a b s) :
    applyArrow Q F (gen q h) = applyFlag Q F q h := read_gen _ _ _

lemma run_res (f : l ⟶ m) (g : Ar x y m) (v : (value Q F y).val.obj (op m)) :
    run (applyArrow Q F (res f g)) ((value Q F y).val.map f.op v) =
      (value Q F x).val.map f.op (run (applyArrow Q F g) v) := by
  have e : applyArrow Q F (res f g) = (stdSimplex.map f ▷ _) ≫ applyArrow Q F g :=
    read_res _ _ _
  rw [e]
  exact NatTrans.naturality_apply (applyArrow Q F g) f.op
    (show (stdSimplex.obj m ⊗ (value Q F y).val).obj (op m)
      from (stdSimplex.objEquiv.symm (𝟙 m),v))

structure Strict (b : Vertex K) (T : SSet.{u}) where
  component : ∀ x, paths x b ⊗ T ⟶ (value Q F x).val
  comm : ∀ {x y m} (f : Ar x y m) (g : Ar y b m) (t : T.obj (op m)),
    (component x).app _ (mul f g,t) =
      run (applyArrow Q F f) ((component y).app _ (g,t))

variable {d : Vertex K} {T : SSet.{u}}

def extend (v : T ⟶ (value Q F d).val) : Strict Q F d T where
  component x := {
    app m := ↾fun z => run (applyArrow Q F z.1) (v.app m z.2)
    naturality := by
      intro m l f
      apply ConcreteCategory.hom_ext
      rintro ⟨g,t⟩
      change run (applyArrow Q F (res f.unop g)) (v.app _ (T.map f t)) = _
      rw [NatTrans.naturality_apply]
      exact run_res Q F f.unop g _ }
  comm := by
    intro x y m f g t
    change run (applyArrow Q F (mul f g)) (v.app _ t) =
      run (applyArrow Q F f) (run (applyArrow Q F g) (v.app _ t))
    rw [apply_mul]; rfl

def evaluate (p : Strict Q F d T) : T ⟶ (value Q F d).val where
  app m := ↾fun t => (p.component d).app _ (ident d m.unop,t)
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro t
    have e : res f.unop (ident d i.unop) = ident d j.unop := by
      apply ext
      intro R
      rw [read_res,read_ident,read_ident,R.unit_map]
    have u := NatTrans.naturality_apply (p.component d) f (show (paths d d ⊗ T).obj i from (ident d i.unop,t))
    change (p.component d).app _ (res f.unop (ident d i.unop),T.map f t) = _ at u
    rw [e] at u
    exact u

def enrichedYoneda (d : Vertex K) (T : SSet.{u}) :
    Strict Q F d T ≃ (T ⟶ (value Q F d).val) where
  toFun := evaluate Q F
  invFun := extend Q F
  left_inv p := by
    cases p with
    | mk a e =>
      unfold extend
      congr 1
      funext x
      ext m z
      obtain ⟨g,t⟩ := z
      have h := e g (ident d m.unop) t
      erw [mul_ident] at h
      exact h.symm
  right_inv v := by
    ext m t
    change run (applyArrow Q F (ident d m.unop)) (v.app m t) = v.app m t
    rw [apply_ident]; rfl

open Crossing
variable {A : SSet.{u+1}} {G H : A ⟶ Spaces.{u}}

/-- A transformation strictly commuting with each individual flag. -/
structure StrictMap (G H : A ⟶ Spaces.{u}) (T : SSet.{u}) where
  atObj : ∀ {n} (q : A.obj (op n)) (i : Index n),
    ((G.app _ q).ob i).val ⊗ T ⟶ ((H.app _ q).ob i).val
  pull : ∀ {n} (q : A.obj (op n)) {l} (f : l ⟶ n) (i : Index l),
    HEq (atObj (A.map f.op q) i) (atObj q (f.toOrderHom i))
  comm : ∀ {n} (q : A.obj (op n)) {a b : Index n} {m} {s : Flag n m}
    (h : Admissible a b s) x (t : T.obj (op m)),
    (atObj q b).app _ (row (G.app _ q) h x,t) = row (H.app _ q) h ((atObj q a).app _ (x,t))

namespace StrictMap

variable (p : StrictMap G H T)

def send (z : At A (up T) n) (h : Admissible a b s) (i : time z a = 0) :
    Row (obj G z a) (obj H z b) m := fun x =>
  along H z h ((p.atObj z.1 a).app _
    (x,T.map (lastLower (label z) h i).op z.2.2.down))

lemma nat (z : At A (up T) n) (h : Admissible a b s) (i : time z a = 0)
    (f : l ⟶ m) x :
    p.send z (preFlag h f) i ((obj G z a).val.map f.op x) =
      (obj H z b).val.map f.op (p.send z h i x) := by
  have e : lastLower (label z) (preFlag h f) i = f ≫ lastLower (label z) h i := by
    ext j : 3
    exact (last_spec (label z) (preFlag h f) i j).unique (last_spec (label z) h i (f.toOrderHom j))
  unfold send Crossing.along
  rw [e,op_comp,T.map_comp,ConcreteCategory.comp_apply]
  have k := NatTrans.naturality_apply (p.atObj z.1 a) f.op
    (show ((obj G z a).val ⊗ T).obj (op m) from (x,T.map (lastLower (label z) h i).op z.2.2.down))
  refine Eq.trans ?_ (row_nat (H.app _ z.1) h f (preFlag h f) _)
  exact congrArg (row (H.app _ z.1) (preFlag h f)) k

lemma before (z : At A (up T) n) (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (e : ∀ i, r i = s i ∪ t i) (i : time z a = 0)
    (j : time z b = 0) x : p.send z d i x = p.send z g j (along G z h x) := by
  unfold send Crossing.along
  rw [(last_union _ h g d e i).1 j,p.comm z.1 h]
  exact (H.app _ z.1).comp _ _ _ _ _ _ _ h g d e _

lemma after (z : At A (up T) n) (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (e : ∀ i, r i = s i ∪ t i) (i : time z a = 0)
    (j : time z b = 1) x : p.send z d i x = along H z g (p.send z h i x) := by
  unfold send Crossing.along
  rw [(last_union _ h g d e i).2 j]
  exact (H.app _ z.1).comp _ _ _ _ _ _ _ h g d e _

lemma send_congr {X X' Y Y' Z Z' : Space.{u}} (ex : X = X') (ey : Y = Y') (ez : Z = Z')
    {f : X.val ⊗ T ⟶ Y.val} {g : X'.val ⊗ T ⟶ Y'.val}
    {a : Row Y Z m} {b : Row Y' Z' m} (e : HEq f g) (d : HEq a b)
    {t u : T.obj (op m)} (h : t = u) :
    HEq (fun x : X.val.obj (op m) => a (f.app _ (x,t)))
      (fun x : X'.val.obj (op m) => b (g.app _ (x,u))) := by
  subst_vars; rfl

lemma reindex (z : At A (up T) n) (f : l ⟶ n) {i j : Index l} {w : Flag l m}
    (h : Admissible i j w) (u : time (Crossing.pull z f) i = 0) :
    HEq (p.send (Crossing.pull z f) h u) (p.send z (admissible_image f h) u) := by
  apply send_congr (obj_pull G z f i) (obj_pull H z f i) (obj_pull H z f j)
    (p.pull z.1 f i) (along_pull H z f h)
  have e : label (Crossing.pull z f) = f ≫ label z := by
    change stdSimplex.objEquiv ((Δ[1] : SSet).map f.op z.2.1) = _
    rw [stdSimplex.map_apply,Equiv.apply_symm_apply]; rfl
  have v : lastLower (label (Crossing.pull z f)) h u = lastLower (f ≫ label z) h u := by
    exact (show ∀ (v w : l ⟶ ⦋1⦌), v = w → ∀ a b, lastLower v h a = lastLower w h b
      from by rintro v _ rfl a b; rfl) _ _ e _ _
  erw [v,last_image,op_comp,T.map_comp]
  rfl

def bridge : Bridge G H (up T) where
  send z _ _ _ _ h i _ := p.send z h i
  nat z _ _ _ _ h i _ _ f := p.nat z h i f
  reindex z _ f _ _ _ _ h i _ := p.reindex z f h i
  before z _ _ _ _ _ _ _ h g d e i j _ := p.before z h g d e i j
  after z _ _ _ _ _ _ _ h g d e i j _ := p.after z h g d e i j

def coherent : up T ⟶ mappingSpace (Named G) (Named H) :=
  (GeoVolumeTwo.MotMappingCore.prismEquiv _ _ _).symm (encode p.bridge)

end StrictMap

open GeoVolumeTwo.MotMappingCore
variable (e : up K ≅ B) (v : Vertex B)

def representable : B.op ⟶ Spaces.{u} :=
  lift (𝟙 _) (SSet.const v) ≫ hom e.inv

lemma named_representable : Named (representable e v) = (kernelOfMap e.inv).embed.app _ v := by
  have eq : name (representable e v) = SSet.const (X := 𝟙_ SSet) v ≫ curry (hom e.inv) := by
    apply uncurry_injective
    rw [name,uncurry_curry,uncurry_natural_left,uncurry_curry]
    rfl
  unfold Named
  rw [eq]
  change (curry (hom e.inv)).app _ ((SSet.const (X := 𝟙_ SSet) v).app _ PUnit.unit) = _
  rw [MappingUniversal.constVertex]
  rfl

def base (q : B.op.obj (op n)) := down e.inv (opObjEquiv q)
def fixedSimplex (v : Vertex B) (n : SimplexCategory) :=
  down e.inv (B.map (SimplexCategory.const n ⦋0⦌ 0).op v)

def firstIndex (q : B.op.obj (op n)) (i : Index n) := atIndex (base e q) i.rev
def secondIndex (v : Vertex B) (n : SimplexCategory) (i : Index n) :=
  atIndex (fixedSimplex e v n) i

lemma second_eq (i : Index n) : secondIndex e v n i = down e.inv v := by
  unfold secondIndex fixedSimplex
  rw [down_map,at_map]
  unfold atIndex
  erw [SimplexCategory.const_eq_id,op_id,K.map_id]
  rfl

lemma contra_base (q : B.op.obj (op n)) : contra e.hom F (base e q) = F.app _ q := by
  have u := ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op n)) (opObjEquiv q)
  exact congrArg (fun p => F.app _ (opObjEquiv.symm p)) u

lemma first_eq (q : B.op.obj (op n)) (i : Index n) :
    value e.hom F (firstIndex e q i) = (F.app _ q).ob i := by
  unfold firstIndex
  rw [value_eq,contra_base,Fin.rev_rev]

lemma first_pull (q : B.op.obj (op n)) (f : l ⟶ n) (i : Index l) :
    firstIndex e (B.op.map f.op q) i = firstIndex e q (f.toOrderHom i) := by
  unfold firstIndex base
  change atIndex (down e.inv (B.map (rev.map f).op (opObjEquiv q))) _ = _
  rw [down_map]
  exact at_flip _ _ _

lemma second_gen (h : Admissible a b s) :
    HEq (gen (fixedSimplex e v n) h) (ident (down e.inv v) m) := by
  unfold fixedSimplex
  rw [down_map]
  let f := SimplexCategory.const n ⦋0⦌ 0
  refine (gen_pull (down e.inv v) f h).trans ?_
  erw [gen_unit]
  have w : atIndex (down e.inv v) (f.toOrderHom a) = down e.inv v := by
    unfold atIndex
    erw [SimplexCategory.const_eq_id,op_id,K.map_id]
    rfl
  exact (show ∀ {x y : Vertex K}, x = y → HEq (ident x m) (ident y m) from by intros; subst_vars; rfl) w

lemma first_gen (q : B.op.obj (op n)) (h : Admissible a b s) :
    HEq (run (applyArrow e.hom F (gen (base e q) (flip_ok h)))) (row (F.app _ q) h) := by
  rw [apply_gen]
  refine (run_flag e.hom F _ _).trans ?_
  apply row_congr _ h (contra_base F e q) (Fin.rev_rev _) (Fin.rev_rev _)
  funext i
  simp only [flip,Set.image_image,Fin.rev_rev,Set.image_id']

lemma rep_row (q : B.op.obj (op n)) (h : Admissible a b s) :
    HEq (row ((representable e v).app _ q) h)
      (fun g : Ar (firstIndex e q a) (down e.inv v) m => mul (gen (base e q) (flip_ok h)) g) := by
  refine (whisker_heq (u := gen (base e q) (flip_ok h))
    (v := gen (fixedSimplex e v n) h) rfl rfl (second_eq e v a) (second_eq e v b)
    HEq.rfl (second_gen e v h)).trans ?_
  apply heq_of_eq
  funext g
  exact mul_ident _

def transfer {X' Y' : Space.{u}} (u : X = X') (w : Y = Y') (f : X'.val ⊗ T ⟶ Y'.val) :
    X.val ⊗ T ⟶ Y.val := by subst_vars; exact f

lemma transfer_heq {X' Y' : Space.{u}} (u : X = X') (w : Y = Y') (f : X'.val ⊗ T ⟶ Y'.val) :
    HEq (transfer u w f) f := by subst_vars; rfl

lemma move_comm {X' Y' Z' W W' : Space.{u}} (ex : X = X') (ey : Y = Y')
    (ez : Z = Z') (ew : W = W')
    {f : X.val ⊗ T ⟶ Y.val} {f' : X'.val ⊗ T ⟶ Y'.val}
    {g : Z.val ⊗ T ⟶ W.val} {g' : Z'.val ⊗ T ⟶ W'.val}
    {h : Row X Z m} {h' : Row X' Z' m} {k : Row Y W m} {k' : Row Y' W' m}
    (ef : HEq f f') (eg : HEq g g') (eh : HEq h h') (ek : HEq k k')
    (p : ∀ x (t : T.obj (op m)), g'.app _ (h' x,t) = k' (f'.app _ (x,t))) :
    ∀ x (t : T.obj (op m)), g.app _ (h x,t) = k (f.app _ (x,t)) := by
  subst_vars; exact p

lemma rep_obj (q : B.op.obj (op n)) (i : Index n) :
    ((representable e v).app _ q).ob i = space (firstIndex e q i) (down e.inv v) :=
  congrArg (space (firstIndex e q i)) (second_eq e v i)

def restrictStrict (p : Strict e.hom F (down e.inv v) T) :
    StrictMap (representable e v) F T where
  atObj q i := transfer (rep_obj e v q i) (first_eq F e q i).symm (p.component (firstIndex e q i))
  pull := by
    intro n q l f i
    refine (transfer_heq _ _ _).trans (HEq.trans ?_ (transfer_heq _ _ _).symm)
    rw [first_pull]; rfl
  comm := by
    intro n q a b m s h
    refine move_comm (rep_obj e v q a) (first_eq F e q a).symm (rep_obj e v q b)
      (first_eq F e q b).symm (transfer_heq _ _ _) (transfer_heq _ _ _)
      (rep_row e v q h) (first_gen F e q h).symm ?_
    exact p.comm _

def Detects {U V : Space.{u}} (p : U.val ⊗ T ⟶ V.val) (m : SimplexCategory) : Prop :=
  ∀ t u : T.obj (op m), (∀ x : U.val.obj (op m), p.app _ (x,t) = p.app _ (x,u)) → t = u

lemma transfer_detects {U V U' V' : Space.{u}} (p : U = U') (q : V = V')
    (f : U'.val ⊗ T ⟶ V'.val) (h : Detects (U := U') (V := V') f m) :
    Detects (U := U) (V := V) (transfer p q f) m := by subst_vars; exact h

abbrev constantAt (x : Vertex A) (n : SimplexCategory) :=
  A.map (SimplexCategory.const n ⦋0⦌ 0).op x

lemma constant_row (x : Vertex A) (h : Admissible a b s) :
    Function.Injective (row (H.app _ (constantAt x n)) h) := by
  unfold constantAt
  rw [NatTrans.naturality_apply]
  have e : H.app _ x = spaceSimplex ((H.app _ x).ob 0) ⦋0⦌ := vertex_eq _
  rw [e]
  exact Function.injective_id

lemma coherent_mono (p : StrictMap G H T) (x : Vertex A)
    (hp : ∀ d : ℕ, Detects (U := (G.app _ (constantAt x ⦋d+1⦌)).ob 0)
        (V := (H.app _ (constantAt x ⦋d+1⦌)).ob 0)
        (p.atObj (constantAt x ⦋d+1⦌) 0) ⦋d⦌) :
    Mono p.coherent := by
  constructor
  intro D a b eq
  have e : p.bridge.change a = p.bridge.change b := by
    apply (maps G H D).injective
    rw [maps_change,maps_change]
    exact eq
  ext m t
  let d := m.unop.len
  let z : At A D ⦋d+1⦌ :=
    (constantAt x _,stdSimplex.objEquiv.symm (cut d),D.map (collapse d).op t)
  have hz : label z = cut d := Equiv.apply_symm_apply _ _
  have i : time z 0 = 0 := by unfold time; rw [hz,cut_start]
  have j : time z (Fin.last (d+1)) = 1 := by unfold time; rw [hz,cut_end]
  have r (a : D ⟶ up T) :
      T.map (lastLower (label z) (stair_ok d) i).op (a.app _ z.2.2).down = (a.app m t).down := by
    have w : lastLower (label z) (stair_ok d) i = lastLower (cut d) (stair_ok d) (cut_start d) :=
      (show ∀ (v w : ⦋d+1⦌ ⟶ ⦋1⦌), v = w → ∀ l k,
        lastLower v (stair_ok d) l = lastLower w (stair_ok d) k from
          by rintro _ _ rfl l k; rfl) _ _ hz _ _
    have hn := congrArg ULift.down (NatTrans.naturality_apply a (collapse d).op t)
    change (a.app _ z.2.2).down = T.map (collapse d).op (a.app m t).down at hn
    rw [w,hn,← ConcreteCategory.comp_apply,← T.map_comp,← op_comp,recover,op_id,T.map_id]
    rfl
  apply ULift.ext
  apply hp d
  intro v
  have u := congrArg (fun k : Bridge G H D => k.send z (stair_ok d) i j v) e
  apply constant_row (H := H) x (stair_ok d)
  erw [← r a,← r b]
  exact u

lemma first_constant (n : SimplexCategory) (i : Index n) :
    firstIndex e (constantAt (opObjEquiv.symm v) n) i = down e.inv v := by
  unfold firstIndex base constantAt
  rw [op_map,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have w : rev.map (SimplexCategory.const n ⦋0⦌ 0) = SimplexCategory.const n ⦋0⦌ 0 := by
    ext : 2
    funext j
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [Quiver.Hom.unop_op,w]
  exact second_eq e v i.rev

def universalMap : Strict e.hom F (down e.inv v) (value e.hom F (down e.inv v)).val :=
  extend _ _ (𝟙 _)

def comparison : up (value e.hom F (down e.inv v)).val ⟶
    mappingSpace (Named (representable e v)) (Named F) :=
  (restrictStrict F e v (universalMap F e v)).coherent

instance comparisonMono : Mono (comparison F e v) := by
  apply coherent_mono _ (opObjEquiv.symm v)
  intro d
  refine transfer_detects (rep_obj e v _ _) (first_eq F e _ _).symm ((universalMap F e v).component _) ?_
  rw [first_constant]
  intro t u h
  have k := h (ident (down e.inv v) ⦋d⦌)
  change run (applyArrow e.hom F (ident (down e.inv v) ⦋d⦌)) t =
    run (applyArrow e.hom F (ident (down e.inv v) ⦋d⦌)) u at k
  rw [apply_ident] at k
  exact k

lemma comparison_value :
    value e.hom F (down e.inv v) = (F.app _ (opObjEquiv.symm v)).ob 0 := by
  unfold value
  exact congrArg (fun z : Spaces.{u}.obj (op ⦋0⦌) => z.ob 0)
    (contra_base F e (opObjEquiv.symm v))

end GeoVolumeTwo.MotYoneda.Realization
namespace GeoVolumeTwo.MotYoneda.Realization
open GeoVolumeTwo.Mot SSet SimplexCategory
open GeoVolumeTwo.MotMappingCore LongHom GeoVolumeTwo.MotMappingExistence Crossing
open GeoVolumeTwo.MotMappingEnriched
open GeoVolumeTwo.MotMappingCopowers (postChange reverseWeak)
open GeoVolumeTwo.MotMappingColimits (transpose evaluate_transpose raiseProd)
open Pointwise.Comparison
variable {K : SSet.{u}} {n m l : SimplexCategory} {B : SSet.{u+1}}
variable {X Y Z : Space.{u}} {A P : SSet.{u+1}} {T : SSet.{u}}

abbrev Basic (X Y : Space.{u}) (P : SSet.{u+1}) :=
  Bridge (fixed Coend.pt X) (fixed Coend.pt Y) P

def realize (D : Basic X Y P) : P ⟶ Mapping Δ[1] Spaces.{u} :=
  curry ((λ_ _).inv ≫ (encode D).val)

def unitBridge (X : Space.{u}) (P : SSet.{u+1}) : Basic X X P :=
  (identBridge Coend.pt X).change (toUnit P)

def basicMap (X Y : Space.{u}) (f : P ⊗ up X.val ⟶ up Y.val) : Basic X Y P :=
  (unitBridge X P).post f

lemma realize_basic (f : P ⊗ up X.val ⟶ up Y.val) :
    realize (basicMap X Y f) = transpose (X := X) (Y := Y) f ≫
      reverse (vertex X) (vertex Y) ≫ forgetEndpoints _ _ := by
  let g := transpose (X := X) (Y := Y) f
  have e : basicMap X Y f = (postcompose (identBridge Coend.pt X) Y).change g := by
    rw [postChange]
    unfold g
    rw [evaluate_transpose]
    rfl
  rw [e,realize,encode_change]
  apply uncurry_injective
  change _ = uncurry (g ≫ curry (MotMappingEnriched.prism X Y))
  rw [uncurry_curry,uncurry_natural_left,uncurry_curry]
  ext m z
  exact post_ident Y (X := X) (K := Coend.pt) (n := m.unop) (PUnit.unit,z.1,g.app m z.2)

def composeTriangle (D : Basic X Y Coend.pt) (Z : Space.{u})
    (f : P ⊗ up Y.val ⟶ up Z.val) : P ⟶ Tri Spaces.{u} :=
  transpose (X := Y) (Y := Z) f ≫ Crossing.triangle D Z ≫
    (ihom Δ[2]).map (MappingCore.evaluate Spaces.{u} (J := Coend.pt) PUnit.unit)

abbrev evUnit := MappingCore.evaluate Spaces.{u} (J := Coend.pt) PUnit.unit

lemma compose_face (D : Basic X Y Coend.pt) (Z : Space.{u})
    (f : P ⊗ up Y.val ⟶ up Z.val) (i : Fin 3) :
    composeTriangle D Z f ≫ edgeRestriction _ i =
    transpose (X := Y) (Y := Z) f ≫ (Crossing.triangle D Z ≫ edgeRestriction _ i) ≫
      (ihom Δ[1]).map evUnit := by
  rw [composeTriangle,Category.assoc,Category.assoc,edgeRestriction,Category.assoc,
    NatTrans.naturality]
  rfl

lemma eval_realize (D : Basic X Y P) :
    maps _ _ _ D ≫ forgetEndpoints _ _ ≫ (ihom Δ[1]).map evUnit = realize D := by
  apply uncurry_injective
  rw [← Category.assoc,uncurry_natural_right]
  change uncurry (curry (curry (encode D).val)) ≫ _ = _
  rw [uncurry_curry,realize,uncurry_curry,evUnit,MappingCore.evaluate]
  change ((λ_ _).inv ≫ (Coend.pt ◁ curry (encode D).val)) ≫ uncurry (𝟙 _) = _
  rw [Category.assoc,← uncurry_natural_left,Category.comp_id,uncurry_curry]

lemma compose_diag (D : Basic X Y Coend.pt) (Z : Space.{u})
    (f : P ⊗ up Y.val ⟶ up Z.val) :
    composeTriangle D Z f ≫ edgeRestriction _ 1 =
      realize ((D.change (toUnit P)).post f) := by
  rw [compose_face,triangle_diag,← Category.assoc,← Category.assoc]
  change ((transpose _ ≫ maps _ _ _ _) ≫ forgetEndpoints _ _) ≫ _ = _
  rw [← maps_change,postChange,evaluate_transpose,Category.assoc,eval_realize]

lemma compose_base (D : Basic X Y Coend.pt) (Z : Space.{u})
    (f : P ⊗ up Y.val ⟶ up Z.val) :
    composeTriangle D Z f ≫ edgeRestriction _ 2 =
      SSet.const ((realize D).app _ PUnit.unit) := by
  rw [compose_face,triangle_bottom,Category.assoc]
  have u : leg D = maps _ _ _ D ≫ forgetEndpoints _ _ := rfl
  rw [u,Category.assoc]
  rw [eval_realize,show toUnit (lifted Y Z) =
    SSet.const (X := lifted Y Z) (Y := Coend.pt) PUnit.unit from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,SSet.const_comp,SSet.comp_const]

lemma compose_right (D : Basic X Y Coend.pt) (Z : Space.{u})
    (f : P ⊗ up Y.val ⟶ up Z.val) :
    composeTriangle D Z f ≫ edgeRestriction _ 0 = realize (basicMap Y Z f) := by
  have w : diagonal Coend.pt Spaces.{u} ≫ evUnit = 𝟙 _ := by
    rw [diagonal,evUnit,MappingCore.evaluate]
    change ((λ_ _).inv ≫ (Coend.pt ◁ curry (snd Coend.pt Spaces.{u}))) ≫ uncurry (𝟙 _) = _
    rw [Category.assoc,← uncurry_natural_left,Category.comp_id,uncurry_curry]
    rfl
  erw [compose_face,triangle_right,Category.assoc,Category.assoc,MappingUniversal.act,
    ← CategoryTheory.Functor.map_comp,w,CategoryTheory.Functor.map_id,Category.comp_id,
    realize_basic]

def constantMap (X Y : Space.{u}) (g : X.val ⟶ Y.val) : Basic X Y Coend.pt :=
  basicMap X Y (snd _ _ ≫ SSet.uliftFunctor.map g)

lemma compose_constant (g : X.val ⟶ Y.val) (Z : Space.{u}) (f : Y.val ⊗ T ⟶ Z.val) :
    composeTriangle (constantMap X Y g) Z (raiseProd ((β_ _ _).hom ≫ f)) ≫ edgeRestriction _ 1 =
    realize (basicMap X Z (raiseProd ((β_ _ _).hom ≫ (g ▷ _) ≫ f))) := by
  rw [compose_diag]
  congr 1

lemma transpose_unit (Y : Space.{u}) :
    IsIso (transpose (X := point) (Y := Y) (P := up Y.val) (fst _ _)) := by
  let j (A : SSet.{u+1}) : A ⟶ A ⊗ up point.val := lift (𝟙 A) (SSet.const ⟨PUnit.unit⟩)
  let v : lifted point Y ⟶ up Y.val :=
    j _ ≫ evaluateFamily point Y
  refine ⟨v,?_,?_⟩
  · have e := evaluate_transpose (X := point) (Y := Y) (P := up Y.val) (fst _ _)
    change j _ ≫ GeoVolumeTwo.MotMappingColimits.evaluate
      (transpose (X := point) (Y := Y) (P := up Y.val) (fst _ _)) = _
    rw [e]
    rfl
  · apply GeoVolumeTwo.MotMappingColimits.evaluate_inj
    rw [GeoVolumeTwo.MotMappingColimits.evaluate,comp_whiskerRight,Category.assoc]
    change _ ≫ GeoVolumeTwo.MotMappingColimits.evaluate
      (transpose (X := point) (Y := Y) (P := up Y.val) (fst _ _)) = _
    rw [evaluate_transpose]
    ext m z
    obtain ⟨x,⟨⟨⟩⟩⟩ := z
    rfl

variable {G H : A ⟶ Spaces.{u}} {a b : Index n} {s : Flag n m}

lemma constant_cell (D : Bridge G H P) (E : Basic X Y P) (z : At A P n)
    (g : G.app _ z.1 = spaceSimplex X n) (h : H.app _ z.1 = spaceSimplex Y n)
    (k : ∀ {a b : Index n} {m} {s : Flag n m} (w : Admissible a b s) i j,
      HEq (D.send z w i j) (E.send (PUnit.unit,z.2) w i j)) :
    cell D z = cell E (PUnit.unit,z.2) := by
  let v : At Coend.pt P n := (PUnit.unit,z.2)
  apply row_ext
  · funext i
    change Crossing.objects G H z i = choose X Y (time z i)
    unfold Crossing.objects obj
    rw [g,h]
    rfl
  · intro a b m s w
    rcases cuts z w with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
    · exact (low D z w i j).trans ((row_congr w w g rfl rfl rfl).trans (low E v w i j).symm)
    · exact (cross D z w i j).trans ((k w i j).trans (cross E v w i j).symm)
    · exact (high D z w i j).trans ((row_congr w w h rfl rfl rfl).trans (high E v w i j).symm)

lemma constant_simplex (G : A ⟶ Spaces.{u}) (x : Vertex A) (n : SimplexCategory)
    (e : (G.app _ x).ob 0 = X) : G.app _ (constantAt x n) = spaceSimplex X n := by
  subst X
  unfold constantAt
  rw [NatTrans.naturality_apply]
  exact congrArg (CoherentSimplex.restrict (SimplexCategory.const n ⦋0⦌ 0))
    (vertex_eq (G.app _ x))

lemma strict_cell (p : StrictMap G H T) (x : Vertex A)
    (ex : (G.app _ x).ob 0 = X) (ey : (H.app _ x).ob 0 = Y)
    (f : X.val ⊗ T ⟶ Y.val) (e : HEq (p.atObj x 0) f)
    (t : (Interval ⊗ up T).obj (op n)) :
    cell p.bridge (constantAt x n,t) =
      cell (basicMap X Y (raiseProd ((β_ _ _).hom ≫ f))) (PUnit.unit,t) := by
  have g := constant_simplex G x n ex
  have h := constant_simplex H x n ey
  let z : At A (up T) n := (constantAt x n,t)
  apply constant_cell _ _ z g h
  intro a b m s w i j
  have k : HEq (p.atObj z.1 a) f :=
    (p.pull x (SimplexCategory.const n ⦋0⦌ 0) a).trans e
  exact StrictMap.send_congr (congrArg (fun u : Spaces.obj (op n) => u.ob a) g)
    (congrArg (fun u : Spaces.obj (op n) => u.ob a) h)
    (congrArg (fun u : Spaces.obj (op n) => u.ob b) h) k
    (row_congr w w h rfl rfl rfl) (t := (stamp z w i).down) rfl

lemma strict_eval (p : StrictMap G H T) (x : Vertex A)
    (ex : (G.app _ x).ob 0 = X) (ey : (H.app _ x).ob 0 = Y)
    (f : X.val ⊗ T ⟶ Y.val) (e : HEq (p.atObj x 0) f) :
    p.coherent ≫ forgetEndpoints _ _ ≫ (ihom Δ[1]).map (MappingCore.evaluate Spaces x) =
      realize (basicMap X Y (raiseProd ((β_ _ _).hom ≫ f))) := by
  apply uncurry_injective
  rw [← Category.assoc,uncurry_natural_right]
  change uncurry (curry (curry (encode p.bridge).val)) ≫ _ = _
  rw [uncurry_curry,realize,uncurry_curry,MappingCore.evaluate]
  let j := lift (SSet.const (X := Δ[1] ⊗ up T) x) (𝟙 _)
  change (j ≫ (A ◁ curry (encode p.bridge).val)) ≫ uncurry (𝟙 _) = _
  rw [Category.assoc,← uncurry_natural_left,Category.comp_id,uncurry_curry]
  ext m z
  exact strict_cell p x ex ey f e (n := m.unop) z

open Twisted
variable (e : up K ≅ B) (v : Vertex B)

lemma at_zero (x : Vertex K) (i : Index ⦋0⦌) : atIndex x i = x := by
  have eq : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  unfold atIndex
  rw [eq,SimplexCategory.const_eq_id,op_id,K.map_id]
  rfl

lemma first_vertex :
    firstIndex e (opObjEquiv.symm v) 0 = down e.inv v := at_zero _ _

lemma rep_vertex : ((representable e v).app _ (opObjEquiv.symm v)).ob 0 =
    space (down e.inv v) (down e.inv v) := by
  rw [rep_obj,first_vertex]

def unitPoint (x : Vertex K) : point.val ⟶ (space x x).val where
  app m := ↾fun _ => ident x m.unop
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro z
    change ident x j.unop = res f.unop (ident x i.unop)
    apply ext
    intro R
    rw [read_res,read_ident,read_ident,R.unit_map]

lemma twisted_const (n : SimplexCategory) :
    constantAt (identityAt v) n = constantAt v (twice n) := by
  change B.map (double.map (SimplexCategory.const n ⦋0⦌ 0)).op
    (B.map (σ 0).op v) = _
  erw [← ConcreteCategory.comp_apply,← B.map_comp,← op_comp]
  have h : double.map (SimplexCategory.const n ⦋0⦌ 0) ≫ σ 0 =
      SimplexCategory.const (twice n) ⦋0⦌ 0 := by
    ext : 2
    funext i
    exact Subsingleton.elim (α := Fin 1) _ _
  erw [h]
  rfl

lemma section_identity (p : n ⟶ ⦋1⦌) (h : Admissible a b s) (i : p.toOrderHom b = 1) :
    HEq (sectionValue e.inv (constantAt (identityAt v) n) p h i)
      (ident (down e.inv v) m) := by
  refine (section_heq _ _ _ h i).trans ?_
  erw [twisted_const]
  exact second_gen e v _

lemma kernel_vertex :
    ((projection B ≫ hom e.inv).app _ (identityAt v)).ob 0 =
      space (down e.inv v) (down e.inv v) := by
  change ((hom e.inv).app _ ((source B).app _ (identityAt v),(target B).app _ (identityAt v))).ob 0 =
    _
  rw [source_identityAt,target_identityAt]
  change space (atIndex (down e.inv v) _) (atIndex (down e.inv v) _) = _
  rw [at_zero,at_zero]

lemma section_cell (t : (Interval ⊗ Coend.pt).obj (op n)) :
    (sectionPrism e.inv).val.app _ (constantAt (identityAt v) n,t) =
      (encode (constantMap point (space (down e.inv v) (down e.inv v))
        (unitPoint (down e.inv v)))).val.app _ (PUnit.unit,t) := by
  let z : At (tw B) Coend.pt n := (constantAt (identityAt v) n,t)
  apply constant_cell (Crossing.Limit.Sections.bridge (X := point) (sections e.inv))
    _ z rfl (constant_simplex _ _ _ (kernel_vertex e v))
  intro a b m s h i j
  exact const_heq (section_identity e v (label z) h j)

lemma section_unit :
    (sectionMap e.inv).app _ (identityAt v) =
      (realize (constantMap point (space (down e.inv v) (down e.inv v))
        (unitPoint (down e.inv v)))).app _ PUnit.unit := by
  have u : SSet.const (X := Coend.pt) (identityAt v) ≫ sectionMap e.inv =
      realize (constantMap point (space (down e.inv v) (down e.inv v))
        (unitPoint (down e.inv v))) := by
    apply uncurry_injective
    rw [sectionMap,realize,uncurry_natural_left,uncurry_curry,uncurry_curry]
    ext m z
    exact section_cell e v (n := m.unop) z
  rw [SSet.const_comp] at u
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app u (op ⦋0⦌)) PUnit.unit
  rw [MappingUniversal.constVertex] at k
  exact k

open Pointwise GeoVolumeTwo.MotKan
open GeoVolumeTwo.MotMappingCopowers (inverse moveIso post Rel)

lemma cancelPre {U V W : SSet.{u}} [U.KanComplex] [V.KanComplex] [W.KanComplex]
    (f : U ⟶ V) (g : V ⟶ W) (hf : WeakEquivalence f) (h : WeakEquivalence (f ≫ g)) :
    WeakEquivalence g := by
  obtain ⟨r,k,_⟩ := inverse _ hf
  have hr : WeakEquivalence r := by
    rw [← weakCancelPost r f hf,weakIso]
    exact (moveIso (Relation.EqvGen.rel _ _ k)).mp (anodyneIso _ (anodyneExtensions.of_isIso _))
  have ht := ((weakIso r).mp hr).comp ((weakIso _).mp h)
  have e := post (show Rel _ _ from .rel _ _ k) g
  rw [Category.id_comp,Category.assoc] at e
  exact (weakIso g).mpr ((moveIso e).mpr ht)

lemma pointAction_test {A C T : SSet.{u}} [A.Quasicategory] [C.Quasicategory] [T.KanComplex]
    (q : A ⟶ C) (x y : Vertex A) (pt : Vertex C) (w : Vertex (Arr C))
    (s : (evalAt C 1 0).app _ w = pt) (k : (evalAt C 1 1).app _ w = q.app _ x)
    (i : T ⟶ mappingSpace x y) (p : T ⟶ mappingSpace pt (q.app _ y))
    (t : T ⟶ Tri C) (hp : WeakEquivalence p)
    (l : t ≫ edgeRestriction _ 2 = SSet.const w)
    (r : t ≫ edgeRestriction _ 0 = i ≫ forgetEndpoints _ _ ≫ MappingUniversal.act q)
    (d : t ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _) :
    pointAction q x y pt w ↔ WeakEquivalence i := by
  have := mappingKan x y
  have := mappingKan pt (q.app _ y)
  have aux (a : mappingSpace x y ⟶ mappingSpace pt (q.app _ y)) (b : mappingSpace x y ⟶ Tri C)
      (u : b ≫ edgeRestriction _ 2 = SSet.const w)
      (v : b ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ MappingUniversal.act q)
      (z : b ≫ edgeRestriction _ 1 = a ≫ forgetEndpoints _ _) : WeakEquivalence (i ≫ a) := by
    exact (triangleWeak t (i ≫ b) d (by rw [Category.assoc,z,Category.assoc])
      (by rw [Category.assoc,u,SSet.comp_const,l]) (by rw [Category.assoc,v,r])).mp hp
  constructor
  · rintro ⟨a,b,h,u,v,z⟩
    exact (weakCancelPost i a h).mp (aux a b u v z)
  · intro hi
    let g := mapBetween q x y
    obtain ⟨b,u,v⟩ := Pointwise.Comparison.compose
      (SSet.const (X := mappingSpace x y) w) (g ≫ forgetEndpoints _ _) (by
        rw [SSet.const_comp,(MappingUniversal.mem g).1]; exact congrArg SSet.const k)
    have h₀ : (b ≫ edgeRestriction _ 1) ≫ src C = SSet.const pt := by
      rw [(faceEnds b).1,u,SSet.const_comp]
      exact congrArg SSet.const s
    have h₁ : (b ≫ edgeRestriction _ 1) ≫ tgt C = SSet.const (q.app _ y) := by
      rw [(faceEnds b).2.1,v,(MappingUniversal.mem g).2]
    let a := MappingUniversal.restrictTo (b ≫ edgeRestriction _ 1) h₀ h₁
    exact ⟨a,b,cancelPre i a hi (aux a b u v rfl),u,v,rfl⟩

lemma eval_named (x : Vertex A) (G : A ⟶ Spaces.{u}) :
    (MappingCore.evaluate _ x).app _ (Named G) = G.app _ x := by
  have h : name G ≫ MappingCore.evaluate _ x = SSet.const (X := Coend.pt) x ≫ G := by
    rw [MappingCore.evaluate]
    change ((λ_ _).inv ≫ (SSet.const (X := Coend.pt) x ▷ _) ≫ (A ◁ name G)) ≫ uncurry (𝟙 _) = _
    rw [Category.assoc,Category.assoc,← uncurry_natural_left,Category.comp_id,name,uncurry_curry]
    rfl
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
  change _ = G.app _ ((SSet.const (X := Coend.pt) x).app _ PUnit.unit) at k
  rw [MappingUniversal.constVertex] at k
  exact k

lemma strict_test (x : Vertex A) (p : StrictMap G H Y.val)
    (ex : (G.app _ x).ob 0 = X) (ey : (H.app _ x).ob 0 = Y)
    (g : point.val ⟶ X.val) (f : X.val ⊗ Y.val ⟶ Y.val) (e : HEq (p.atObj x 0) f)
    (u : (g ▷ Y.val) ≫ f = snd _ _)
    (w : Vertex (Arr Spaces.{u})) (hw : w = (realize (constantMap point X g)).app _ PUnit.unit)
    (s : (evalAt _ 1 0).app _ w = vertex point)
    (k : (evalAt _ 1 1).app _ w = (MappingCore.evaluate Spaces x).app _ (Named G)) :
    pointAction (MappingCore.evaluate Spaces x) (Named G) (Named H) (vertex point) w ↔
      WeakEquivalence p.coherent := by
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 A Spaces.{u}
  have : Y.val.KanComplex := Y.property
  have := liftKan Y.val
  have v : (MappingCore.evaluate Spaces x).app _ (Named H) = vertex Y := by
    rw [eval_named,vertex_eq (H.app _ x),ey]
  let t := composeTriangle (constantMap point X g) Y (raiseProd ((β_ _ _).hom ≫ f))
  have aux : ∃ a : up Y.val ⟶ mappingSpace (vertex point)
      ((MappingCore.evaluate Spaces x).app _ (Named H)),
      WeakEquivalence a ∧ t ≫ edgeRestriction _ 1 = a ≫ forgetEndpoints _ _ := by
    rw [v]
    let i := transpose (X := point) (Y := Y) (P := up Y.val) (fst _ _)
    refine ⟨i ≫ reverse (vertex point) (vertex Y),?_,?_⟩
    · have : IsIso i := transpose_unit Y
      have := kan (vertex point) (vertex Y)
      have := liftedKan point Y
      exact (weakIso _).mpr ((anodyneIso i (anodyneExtensions.of_isIso _)).comp
        ((weakIso _).mp (reverseWeak point Y)))
    · unfold t
      erw [compose_constant,u,realize_basic,Category.assoc]
      rfl
  obtain ⟨a,ha,da⟩ := aux
  refine pointAction_test _ _ _ _ _ s k _ a t ha ?_ ?_ da
  · rw [hw]
    exact compose_base _ _ _
  · exact (compose_right _ _ _).trans (strict_eval p x ex ey f e).symm

variable (F : B.op ⟶ Spaces.{u})

lemma component_unit :
    (unitPoint (down e.inv v) ▷ _) ≫ (universalMap F e v).component (down e.inv v) =
      snd _ _ := by
  ext m z
  change run (applyArrow e.hom F (ident (down e.inv v) m.unop)) z.2 = z.2
  rw [apply_ident]
  rfl

lemma component_at :
    HEq ((restrictStrict F e v (universalMap F e v)).atObj (opObjEquiv.symm v) 0)
      ((universalMap F e v).component (down e.inv v)) := by
  refine (transfer_heq (rep_obj e v _ _) (first_eq F e _ _).symm
    ((universalMap F e v).component (firstIndex e (opObjEquiv.symm v) 0))).trans ?_
  rw [first_vertex]; rfl

lemma comparison_test :
    pointAction (MappingCore.evaluate Spaces.{u} (opObjEquiv.symm v))
      ((kernelOfMap e.inv).embed.app _ v) (Named F) (kernelOfMap e.inv).pt
        ((kernelOfMap e.inv).sectionMap.app _ (identityAt v)) ↔
      WeakEquivalence (comparison F e v) := by
  rw [← named_representable]
  refine strict_test (opObjEquiv.symm v) (restrictStrict F e v (universalMap F e v))
    (rep_vertex e v) (comparison_value F e v).symm (unitPoint _)
    ((universalMap F e v).component (down e.inv v)) (component_at e v F)
    (component_unit e v F) _ (section_unit e v) ((kernelOfMap e.inv).endpoints v).1 ?_
  rw [named_representable]
  exact ((kernelOfMap e.inv).endpoints v).2

lemma named_surjective {C D : SSet.{u}} (x : Vertex (Mapping C D)) :
    ∃ f : C ⟶ D, Named f = x := by
  let f := (ρ_ C).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) x)
  have h : name f = SSet.const x := by
    unfold name f
    rw [Iso.hom_inv_id_assoc,curry_uncurry]
  exact ⟨f,by rw [Named,h,MappingUniversal.constVertex]⟩

theorem universal_iff :
    (kernelOfMap e.inv).IsUniversal ↔
      ∀ (v : Vertex B) (F : B.op ⟶ Spaces.{u}), WeakEquivalence (comparison F e v) := by
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  apply forall_congr'
  intro v
  rw [initial_iff_pointAction]
  constructor
  · exact fun h F => (comparison_test e v F).mp (h (Named F))
  · intro h x
    obtain ⟨F,rfl⟩ := named_surjective x
    exact (comparison_test e v F).mpr (h F)

end GeoVolumeTwo.MotYoneda.Realization
namespace GeoVolumeTwo.MotYoneda.Realization
open GeoVolumeTwo.Mot SSet SimplexCategory
variable {K : SSet.{u}} {x y : Vertex K} {m : SimplexCategory}
variable {d : ℕ} {i : Fin (d+2)}

def AllFill (w : Faces (paths x y) i) : Prop :=
  ∀ R : Model K, ∃ z, Fills (R.hom x y).val (i := i) (fun j hj => read R (w j hj)) z

lemma allFill_of_fills {w : Faces (paths x y) i} {a} (h : Fills _ w a) : AllFill w := by
  intro R
  refine ⟨read R a,fun j hj => ?_⟩
  exact (read_res R (δ j) a).symm.trans (congrArg (read R) (h j hj))

def fillTerm (w : Faces (paths x y) i) (h : AllFill w) : Valid x y ⦋d+1⦌ :=
  ⟨.fill i (fun j hj => (w j hj).out.val),fun j hj => (w j hj).out.property,h⟩

open scoped Classical in
def freeFill (w : Faces (paths x y) i) : Ar x y ⦋d+1⦌ :=
  if h : AllFill w then Quotient.mk _ (fillTerm w h) else chooseFill _ w

lemma read_fill (R : Model K) {w : Faces (paths x y) i} (h : AllFill w) :
    read R (freeFill w) = R.fill (x := x) (y := y) (i := i) (fun j hj => read R (w j hj)) := by
  erw [freeFill,dite_eq_left h,read_mk]
  rfl

lemma freeFill_ok {w : Faces (paths x y) i} (h : AllFill w) : Fills _ w (freeFill w) := by
  intro j hj
  apply ext
  intro R
  change read R (res (δ j) (freeFill w)) = _
  rw [read_res,read_fill _ h]
  exact R.fill_ok _ (h R) j hj

lemma res_ident (x : Vertex K) {l : SimplexCategory} (f : l ⟶ m) :
    res f (ident x m) = ident x l := by
  apply ext; intro R; rw [read_res,read_ident,read_ident,R.unit_map]

def free (K : SSet.{u}) : Model K where
  hom := space
  unit := ident
  comp := mul
  left := ident_mul
  right := mul_ident
  assoc := mul_assoc
  unit_map x _ _ f := res_ident x f
  comp_map := res_mul
  gen q _ _ _ _ h := Realization.gen q h
  gen_map q _ _ _ _ h _ f := by exact res_gen f q h
  gen_pull q _ f _ _ _ _ h := by exact Realization.gen_pull q f h
  gen_unit q _ _ _ h := by exact Realization.gen_unit q h
  gen_comp q _ _ _ _ _ _ _ h g d e := by exact Realization.gen_comp q h g d e
  fill := freeFill
  fill_ok _ h := freeFill_ok (allFill_of_fills h.choose_spec)

def quoteTerm (a : Term K x y m) (h : a.Good) : Ar x y m := Quotient.mk _ ⟨a,h⟩

lemma read_quote (R : Model K) (a : Term K x y m) (h : a.Good) :
    read R (quoteTerm a h) = Term.eval R a := read_mk _ _

lemma eval_free (a : Term K x y m) (h : a.Good) : Term.eval (free K) a = quoteTerm a h := by
  induction a with
  | unit x m => rfl
  | gen q k => rfl
  | comp a b l r =>
    change mul (Term.eval (free K) a) (Term.eval (free K) b) = _
    erw [l h.1,r h.2]
    apply ext; intro R
    rw [read_mul,read_quote,read_quote,read_quote]
    rfl
  | res f a g =>
    change res f (Term.eval (free K) a) = _
    erw [g h]
    apply ext; intro R
    erw [read_res,read_quote,read_quote]
    rfl
  | @fill x y d i v ih =>
    let w : Faces (paths x y) i := fun j hj => quoteTerm (v j hj) (h.1 j hj)
    have hw : AllFill w := by
      intro R
      have e : (fun j hj => read R (w j hj)) = (fun j hj => Term.eval R (v j hj)) :=
        funext fun _ => funext fun _ => read_quote _ _ _
      rw [e]; exact h.2 R
    have eq : (fun j hj => Term.eval (free K) (v j hj)) = w :=
      funext fun j => funext fun hj => ih j hj (h.1 j hj)
    change freeFill (i := i) (fun j hj => Term.eval (free K) (v j hj)) = _
    erw [eq]
    apply ext; intro R
    rw [read_fill _ hw,read_quote]
    exact congrArg (R.fill (i := i) (x := x) (y := y))
      (funext fun _ => funext fun _ => read_quote _ _ _)

lemma read_free (a : Ar x y m) : read (free K) a = a :=
  (eval_free a.out.val a.out.property).trans (Quotient.out_eq a)

structure IsFunctor (R S : Model K)
    (p : ∀ x y, (R.hom x y).val ⟶ (S.hom x y).val) : Prop where
  unit : ∀ x m, (p x x).app _ (R.unit x m) = S.unit x m
  comp : ∀ {x y z m} (a : (R.hom x y).val.obj (op m)) (b : (R.hom y z).val.obj (op m)),
    (p x z).app _ (R.comp a b) = S.comp ((p x y).app _ a) ((p y z).app _ b)
  gen : ∀ {n} (q : K.obj (op n)) {a b : Index n} {m} {s : Flag n m}
    (h : Admissible a b s), (p _ _).app _ (R.gen q h) = S.gen q h

structure Preserves (R S : Model K)
    (p : ∀ x y, (R.hom x y).val ⟶ (S.hom x y).val) : Prop extends IsFunctor R S p where
  fill : ∀ {x y d} {i : Fin (d+2)} (w : Faces (R.hom x y).val i), (∃ z, Fills _ w z) →
    (p x y).app _ (R.fill w) =
      S.fill (x := x) (y := y) (i := i) (fun j hj => (p x y).app _ (w j hj))

lemma project_preserves (R : Model K) : Preserves (free K) R (project R) where
  unit := read_ident R
  comp := read_mul R
  gen q _ _ _ _ h := read_gen R q h
  fill _w h := read_fill R (allFill_of_fills h.choose_spec)

lemma Preserves.eval {R S : Model K} {p} (H : Preserves R S p)
    (a : Term K x y m) (h : a.Good) : (p x y).app _ (Term.eval R a) = Term.eval S a := by
  induction a with
  | unit x m => exact H.unit x m
  | gen q k => exact H.gen q k
  | comp a b l r =>
    rw [Term.eval,H.comp,l h.1,r h.2]
    rfl
  | @res x y m l f a g =>
    rw [Term.eval,NatTrans.naturality_apply, g h]
    rfl
  | @fill x y d i v ih =>
    rw [Term.eval,H.fill _ (h.2 R)]
    exact congrArg (S.fill (i := i) (x := x) (y := y))
      (funext fun j => funext fun hj => ih j hj (h.1 j hj))

theorem initial (R : Model K) : ∃! p, Preserves (free K) R p := by
  refine ⟨project R,project_preserves R,fun p hp => ?_⟩
  funext x y
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro a
  change (p x y).app _ a = read R a
  have e := hp.eval a.out.val a.out.property
  exact (congrArg ((p x y).app _) (read_free a).symm).trans e

lemma liftFaces {A D : SSet.{u}} (p : A ⟶ D)
    [HasLiftingProperty Λ[d+1,i].ι p] {w : Faces A i} (h : ∃ z, Fills A w z)
    {b : D _⦋d+1⦌} (g : Fills D (i := i) (fun j hj => p.app _ (w j hj)) b) :
    ∃ a, Fills A w a ∧ p.app _ a = b := by
  obtain ⟨z,hz⟩ := h
  have sq : CommSq (Λ[d+1,i].ι ≫ SSet.yonedaEquiv.symm z) Λ[d+1,i].ι p
      (SSet.yonedaEquiv.symm b) := by
    constructor
    apply horn.hom_ext'
    intro j hj
    simp only [← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,
      hz j hj,g j hj,SSet.yonedaEquiv_symm_comp]
  refine ⟨SSet.yonedaEquiv sq.lift,fun j hj => ?_,?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp,← horn.ι_ι i j hj,Category.assoc,
      sq.fac_left,← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply,hz j hj]
  · rw [← SSet.yonedaEquiv_comp,sq.fac_right,Equiv.apply_symm_apply]

variable {R S : Model K} (p : ∀ x y, (R.hom x y).val ⟶ (S.hom x y).val)

def Over (w : Faces (R.hom x y).val i) (a : (R.hom x y).val _⦋d+1⦌) : Prop :=
  Fills _ w a ∧ (p x y).app _ a =
    S.fill (x := x) (y := y) (i := i) (fun j hj => (p x y).app _ (w j hj))

open scoped Classical in
def relFill (w : Faces (R.hom x y).val i) : (R.hom x y).val _⦋d+1⦌ :=
  if h : ∃ a, Over (R := R) (S := S) p w a then h.choose else R.fill w

def adjusted : Model K := { R with
  fill := relFill (R := R) (S := S) p
  fill_ok := by
    intro x y d i w h
    unfold relFill
    split
    · rename_i g
      exact g.choose_spec.1
    · exact R.fill_ok w h }

lemma relFill_over (hp : ∀ x y d (i : Fin (d+2)), HasLiftingProperty Λ[d+1,i].ι (p x y))
    (w : Faces (R.hom x y).val i) (h : ∃ z, Fills _ w z) :
    Over (R := R) (S := S) p w (relFill (R := R) (S := S) p w) := by
  have := hp x y d i
  have e : ∃ a, Over (R := R) (S := S) p w a := by
    apply liftFaces (p x y) h
    apply S.fill_ok
    obtain ⟨z,hz⟩ := h
    refine ⟨(p x y).app _ z,fun j hj => ?_⟩
    dsimp only
    rw [← hz j hj]
    exact (NatTrans.naturality_apply (p x y) (δ j).op z).symm
  rw [relFill,dite_eq_left e]
  exact e.choose_spec

lemma adjust_preserves (H : IsFunctor R S p)
    (hp : ∀ x y d (i : Fin (d+2)), HasLiftingProperty Λ[d+1,i].ι (p x y)) :
    Preserves (adjusted (R := R) (S := S) p) S p where
  toIsFunctor := ⟨H.unit,H.comp,H.gen⟩
  fill w h := (relFill_over (R := R) (S := S) p hp w h).2

theorem split (f : ∀ x y, (R.hom x y).val ⟶ paths x y)
    (H : IsFunctor R (free K) f)
    (hp : ∀ x y d (i : Fin (d+2)), HasLiftingProperty Λ[d+1,i].ι (f x y)) :
    ∃ s, IsFunctor (free K) R s ∧ ∀ x y, s x y ≫ f x y = 𝟙 _ := by
  let T := adjusted (R := R) (S := free K) f
  have h : Preserves T (free K) f := adjust_preserves (R := R) (S := free K) f H hp
  refine ⟨project T,⟨(project_preserves T).unit,(project_preserves T).comp,(project_preserves T).gen⟩,fun x y => ?_⟩
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro a
  exact (h.eval a.out.val a.out.property).trans (read_free a)

end GeoVolumeTwo.MotYoneda.Realization
