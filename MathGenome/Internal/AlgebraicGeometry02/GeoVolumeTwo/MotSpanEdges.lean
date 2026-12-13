import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpanEdges
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFiltered
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSpanEdges
open Mot SSet MotMappingCore MotMappingCore.Pointwise Mot.MappingCore
abbrev line : (Δ[1] : SSet.{u+1}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
namespace Discreteness
open Mot.MappingUniversal
variable {Y Z : SSet.{u}} {n : ℕ}

def At (y : Vertex Y) := ∀ n : ℕ, Subsingleton (homotopyGroup (n+1) y)

lemma move {f : Y ⟶ Z} (h : MotKan.SphereIso f) (y : Vertex Y) :
    At y ↔ At (f.app _ y) := by
  constructor
  · intro e m
    have := e m
    exact (h.2 m y).surjective.subsingleton
  · intro e m
    have := e m
    exact (h.2 m y).injective.subsingleton

lemma endsAt [Y.KanComplex] (p : Vertex (Mapping Δ[1] Y)) :
    At ((evalAt _ 1 0).app _ p) ↔ At ((evalAt _ 1 1).app _ p) :=
  (move (MotKan.trivialIso _ (endTrivial Y 0)) p).symm.trans
    (move (MotKan.trivialIso _ (endTrivial Y 1)) p)

lemma namedEval {A D : SSet.{u}} (p : A ⟶ D) (j : Vertex A) :
    (evaluate D j).app _ (Named p) = p.app _ j := by
  have eq : name p ≫ evaluate D j = SSet.const j ≫ p := by
    unfold evaluate
    change CartesianMonoidalCategory.lift (SSet.const j) (𝟙 (𝟙_ SSet)) ≫ uncurry (name p) = _
    rw [name,uncurry_curry]
    rfl
  simpa [Named] using ConcreteCategory.congr_hom (NatTrans.congr_app eq (Opposite.op ⦋0⦌)) PUnit.unit

lemma alongEdge [Y.KanComplex] {x y : Vertex Y} (e : Edge x y) : At x ↔ At y := by
  let p := SSet.yonedaEquiv.symm e.edge
  have s : (evalAt Y 1 0).app _ (Named p) = x := by
    rw [show evalAt Y 1 0 = evaluate Y (stdSimplex.obj₀Equiv.symm 0) from rfl,namedEval]
    rw [show stdSimplex.obj₀Equiv.symm (0 : Fin 2) = stdSimplex.objEquiv.symm (SimplexCategory.δ 1) by apply stdSimplex.obj₀Equiv.injective; decide]
    exact e.src_eq
  have t : (evalAt Y 1 1).app _ (Named p) = y := by
    rw [show evalAt Y 1 1 = evaluate Y (stdSimplex.obj₀Equiv.symm 1) from rfl,namedEval]
    rw [show stdSimplex.obj₀Equiv.symm (1 : Fin 2) = stdSimplex.objEquiv.symm (SimplexCategory.δ 0) by apply stdSimplex.obj₀Equiv.injective; decide]
    exact e.tgt_eq
  exact (s ▸ t ▸ endsAt (Named p) : At x ↔ At y)

lemma alongComponent [Y.KanComplex] {x y : Vertex Y} (h : π₀.mk x = π₀.mk y) : At x ↔ At y := by
  let test := π₀.lift (X := Y) At (fun _ _ e => propext (alongEdge e))
  exact iff_of_eq (congrArg test h)

lemma ofSurj [Y.KanComplex] (h : ∀ a : π₀ Y, ∃ x, π₀.mk x = a ∧ At x) : Truncated Y := by
  intro y
  obtain ⟨x,e,hx⟩ := h (π₀.mk y)
  exact (alongComponent e).mp hx

lemma ofIso [Z.KanComplex] {f : Y ⟶ Z} (h : MotKan.SphereIso f) (t : Truncated Y) :
    Truncated Z := by
  apply ofSurj
  intro a
  obtain ⟨b,rfl⟩ := h.1.surjective a
  obtain ⟨x,rfl⟩ := π₀.mk_surjective b
  exact ⟨_,(mapπ₀_mk _ _).symm,(move h x).mp (t x)⟩

def base (y : Vertex Y) (n : ℕ) : sphereRep n y := ⟨SSet.const y, SSet.comp_const _ _⟩
def Null {y : Vertex Y} (a : sphereRep n y) : Prop :=
  (Quot.mk _ a : homotopyGroup n y) = Quot.mk _ (base y n)

lemma null_map (f : Y ⟶ Z) {y : Vertex Y} (a : sphereRep n y) (h : Null a) :
    Null (onRep f a) := by
  have e : onRep f (base y n) = base (f.app _ y) n := Subtype.ext (SSet.const_comp _ _)
  unfold Null
  rw [← e]
  exact congrArg (onGroup f n y) h

lemma null_iff {f : Y ⟶ Z} (h : MotKan.SphereIso f) {y : Vertex Y} (a : sphereRep (n+1) y) :
    Null (onRep f a) ↔ Null a := by
  refine ⟨fun he => (h.2 n y).injective ?_,null_map f a⟩
  change (Quot.mk _ (onRep f a) : homotopyGroup _ _) = Quot.mk _ (onRep f (base _ _))
  rwa [show onRep f (base y (n+1)) = base (f.app _ y) (n+1) from Subtype.ext (SSet.const_comp _ _)]

def NullMap (f : Δ[n] ⟶ Y) := ∃ (y : Vertex Y) (a : sphereRep n y), a.val = f ∧ Null a

lemma nullMap_iff {y : Vertex Y} (a : sphereRep (n+1) y) : NullMap a.val ↔ Null a := by
  refine ⟨?_,fun h => ⟨_,a,rfl,h⟩⟩
  rintro ⟨z,b,e,h⟩
  have w : SSet.const (X := ∂Δ[n+1]) z = SSet.const y := by
    rw [← b.property,e,a.property]
  let i : Vertex (∂Δ[n+1] : SSet.{u}) :=
    (boundary.ι (0 : Fin (n+2))).app _ (stdSimplex.obj₀Equiv.symm 0)
  have zy : z = y := by
    simpa only [constVertex] using ConcreteCategory.congr_hom (NatTrans.congr_app w _) i
  subst z
  rwa [← show b = a from Subtype.ext e]

lemma alongNull [Y.KanComplex] {p : Δ[1] ⟶ Y} {z a : Δ[n+1] ⟶ Y}
    (h : Filtered.Along p z a) : NullMap z ↔ NullMap a := by
  obtain ⟨q,rfl,rfl,w⟩ := MotFiltered.Pieces.along_iff.mp h
  let b : sphereRep (n+1) (Named p) := ⟨q,w⟩
  exact (nullMap_iff (onRep (evalAt Y 1 0) b)).trans
    ((null_iff (MotKan.trivialIso _ (endTrivial Y 0)) b).trans
      ((null_iff (MotKan.trivialIso _ (endTrivial Y 1)) b).symm.trans
        (nullMap_iff (onRep (evalAt Y 1 1) b)).symm))

lemma atOfNull (y : Vertex Y) (h : ∀ n (a : sphereRep (n+1) y), Null a) : At y := by
  intro n
  constructor
  intro a b
  obtain ⟨s,rfl⟩ := Quot.exists_rep a
  obtain ⟨t,rfl⟩ := Quot.exists_rep b
  exact (h n s).trans (h n t).symm

theorem filteredTruncated {J : SSet.{u+1}} (s : Small.{u} J.N)
    (h : FilteredAt Cardinal.aleph0.{u} J) (F : J ⟶ Spaces.{u})
    (c : Vertex (cocones F)) (hc : IsColimit F c)
    (ht : ∀ j, Truncated (Filtered.Obj (F.app _ j))) :
    Truncated (Filtered.Obj (apex F c)) := by
  have : (Filtered.Obj (apex F c)).KanComplex := ((apex F c).ob 0).property
  obtain ⟨l,hl,surj,groups⟩ := MotFiltered.groups _ s h F c hc
  apply ofSurj
  intro a
  obtain ⟨j,x,rfl⟩ := surj a
  obtain ⟨v,rfl⟩ := π₀.mk_surjective x
  refine ⟨_,(mapπ₀_mk _ _).symm,atOfNull _ ?_⟩
  intro m d
  obtain ⟨k,e,b,r⟩ := ((groups j).2 v m).2 d
  obtain ⟨z,p,q,_,_,_,_,_,_,u,w⟩ := r
  have hb : Null b := (ht k _ m).elim _ _
  exact (nullMap_iff d).mp ((alongNull u).mp ((alongNull w).mpr
    ((nullMap_iff (onRep (Filtered.action (l k)) b)).mpr (null_map _ b hb))))

lemma constantTruncated (D : Type u) :
    Truncated ((Functor.const SimplexCategoryᵒᵖ).obj D : SSet.{u}) := by
  intro y
  apply atOfNull
  intro m a
  suffices a = base y (m+1) by rw [this]; rfl
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  let i : Vertex (∂Δ[m+1] : SSet.{u}) :=
    (boundary.ι (0 : Fin (m+2))).app _ (stdSimplex.obj₀Equiv.symm 0)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app a.property _) i
  rw [constVertex] at h
  let d := stdSimplex.objEquiv (∂Δ[m+1].ι.app _ i)
  have w := NatTrans.naturality_apply a.val d.op (stdSimplex.objEquiv.symm (𝟙 ⦋m+1⦌))
  rw [stdSimplex.map_objEquiv_symm,Category.comp_id] at w
  unfold d at w
  erw [Equiv.symm_apply_apply] at w
  exact w.symm.trans h

end Discreteness
theorem filteredTruncated : Expected.filteredTruncated.{u} := @Discreteness.filteredTruncated
namespace Components
open Mot.MappingUniversal MotMappingPointwise
open MotMappingEnriched (reverse lifted family coherent)
open MotFiltered.Pieces (arrow_action arrow piTriangle)
open Opposite
variable {C D : SSet.{u+1}} {a b c : Vertex C}

def read (v : Vertex (mappingSpace a b)) : Edge a b :=
  let m := SSet.const (X := 𝟙_ SSet) v
  edgeOf (m ≫ forgetEndpoints _ _) (mem m).1 (mem m).2

open CartesianMonoidalCategory in
lemma arrowFamily (X Y : Space.{u}) (f : Δ[0] ⊗ X.val ⟶ Y.val) :
    MotFiltered.Pieces.arrow (coherent (𝟙 ⦋1⦌) X Y
      (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ▷ X.val ≫ f)) =
      lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 X.val) ≫ f := by
  let q := MotMappingEnriched.lastLower (𝟙 ⦋1⦌) (MotMappingEnriched.edgeFlag ⦋0⦌) rfl
  change lift _ _ ≫ stdSimplex.map q ▷ X.val ≫
    stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ▷ X.val ≫ f = _
  rw [← comp_whiskerRight_assoc,← Functor.map_comp,
    show q ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id,id_whiskerRight,Category.id_comp]

  rfl

lemma reverseArrow (x y : Vertex Spaces.{u}) (v : Vertex (lifted (x.ob 0) (y.ob 0))) :
    (read ((reverse x y).app _ v)).edge =
      coherent (𝟙 ⦋1⦌) (x.ob 0) (y.ob 0)
        (family (x.ob 0) (y.ob 0) ((Mapping (x.ob 0).val (y.ob 0).val).map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v.down)) := by
  change readSimplex (SSet.const ((reverse x y).app _ v) ≫ forgetEndpoints _ _) = _
  rw [← SSet.const_comp,Category.assoc,readSimplex,uncurry_natural_left]
  rw [show reverse x y ≫ forgetEndpoints _ _ = curry (MotMappingEnriched.prism (x.ob 0) (y.ob 0)) from rfl,
    uncurry_curry]
  rfl
def send {x y : Vertex Spaces.{u}} (e : Edge x y) :=
  mapπ₀ (Filtered.action e)

variable {x y : Vertex Spaces.{u}}
section
variable {a' b' c' : Vertex D}

def pair (e : Edge a b) (d : Edge a' b') :
    Edge (X := C ⊗ D) (a,a') (b,b') :=
  ⟨(e.edge,d.edge),Prod.ext e.src_eq d.src_eq,Prod.ext e.tgt_eq d.tgt_eq⟩

def pairTriangle {e : Edge a b} {d : Edge b c} {r : Edge a c}
    {e' : Edge a' b'} {d' : Edge b' c'} {r' : Edge a' c'}
    (h : Edge.CompStruct e d r) (h' : Edge.CompStruct e' d' r') :
    Edge.CompStruct (pair e e') (pair d d') (pair r r') :=
  ⟨(h.simplex,h'.simplex),Prod.ext h.d₂ h'.d₂,Prod.ext h.d₀ h'.d₀,Prod.ext h.d₁ h'.d₁⟩

lemma tensorSquare {v w : Vertex Spaces.{u}} (H : C ⊗ D ⟶ Spaces.{u})
    (e : Edge a b) (d : Edge a' b')
    (l : Edge x y) (r : Edge y v) (u : Edge x w) (t : Edge w v)
    (hl : H.app _ (e.edge,D.σ 0 a') = l.edge)
    (hr : H.app _ (C.σ 0 b,d.edge) = r.edge)
    (hu : H.app _ (C.σ 0 a,d.edge) = u.edge)
    (ht : H.app _ (e.edge,D.σ 0 b') = t.edge)
    (z : π₀ (Filtered.Obj x)) :
    send r (send l z) = send t (send u z) := by
  let p := (pairTriangle (Edge.CompStruct.compId e) (Edge.CompStruct.idComp d)).map H
  let q := (pairTriangle (Edge.CompStruct.idComp e) (Edge.CompStruct.compId d)).map H
  have s : Spaces.δ 2 p.simplex = l.edge := p.d₂.trans hl
  have k : Spaces.δ 0 p.simplex = r.edge := p.d₀.trans hr
  let g : Edge x v := Edge.mk (Spaces.δ 1 p.simplex)
    (by rw [← show Spaces.δ 1 (Spaces.δ 2 p.simplex) = Spaces.δ 1 (Spaces.δ 1 p.simplex)
          from δ_comp_δ_apply (i := 1) (j := 1) (by decide) _,s,l.src_eq])
    (by rw [show Spaces.δ 0 (Spaces.δ 1 p.simplex) = Spaces.δ 0 (Spaces.δ 0 p.simplex)
          from δ_comp_δ_apply (i := 0) (j := 0) (by decide) _,k,r.tgt_eq])
  have α : Edge.CompStruct l r g := ⟨p.simplex,s,k,rfl⟩
  have β : Edge.CompStruct u t g :=
    ⟨q.simplex,q.d₂.trans hu,q.d₀.trans ht,q.d₁.trans p.d₁.symm⟩
  exact (piTriangle α z).symm.trans (piTriangle β z)
end
end Components
open Components
abbrev points (x : Vertex Spaces.{u}) := π₀ (Filtered.Obj x)
open MotFiltered.Pieces MotMappingExistence.Crossing.Coend Opposite Discreteness
abbrev I := (Δ[1] : SSet.{u+1})
abbrev endpoint (i : Fin 2) : Vertex I.{u} := stdSimplex.obj₀Equiv.symm i
def unitEdge : Edge (endpoint.{u} 0) (endpoint 1) :=
  Edge.mk line (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)

lemma alongEnd {C J : SSet.{u+1}} (p : Δ[1] ⊗ J ⟶ C) (i : Fin 2) (q : J ⟶ C)
    (h : atEnd i J ≫ p = q) (z : J _⦋1⦌) :
    p.app _ (I.σ 0 (endpoint i),z) = q.app _ z := by
  subst q
  change p.app _ (_,z) = p.app (op ⦋1⦌) (_,z)
  congr 2

lemma constEdge {C J : SSet.{u+1}} (j : Vertex C) (z : J _⦋1⦌) :
    (SSet.const j).app _ z = (Edge.id j).edge := by
  change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op j = _
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
  rfl

lemma legRelation {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} (c : Vertex (cocones F))
    {j k : Vertex J} (e : Edge j k)
    (l : Edge (F.app _ j) (apex F c)) (r : Edge (F.app _ k) (apex F c))
    (hl : Filtered.Leg c j l) (hr : Filtered.Leg c k r) (z : points (F.app _ j)) :
    send r (send (e.map F) z) = send l z := by
  have h₀ := MotFiltered.legSide c 0 F (congrArg Prod.fst c.property).symm
  have h₁ := MotFiltered.legSide c 1 (SSet.const (X := J) (apex F c))
    ((show (evalAt _ 1 1).app _ c.val.2 = (diagonal J _).app _ c.val.1 from
      (congrArg Prod.snd c.property).symm).trans (MotMappingCore.diagonalNamed _ _))
  have w := tensorSquare (Filtered.prism c) unitEdge e l (.id _) (e.map F) r
    hl.symm ?_ ?_ hr.symm z
  · rw [← w]
    unfold send
    rw [actionId,mapπ₀_id_apply]
  · exact (alongEnd _ _ _ h₁ e.edge).trans (constEdge _ e.edge)
  · exact alongEnd _ _ _ h₀ e.edge
lemma sphereIso {A B : SSet.{u}} (f : A ⟶ B) (a : Truncated A) (b : Truncated B)
    (h : Function.Bijective (mapπ₀ f)) : MotKan.SphereIso f := by
  refine ⟨h,fun n x => ⟨fun _ _ _ => (a x n).elim _ _,fun y => ?_⟩⟩
  exact ⟨Quot.mk _ (Discreteness.base _ _), (b _ n).elim _ _⟩

namespace Sections
open Discreteness Opposite MotFiltered.Pieces Mot.MappingUniversal
abbrev disc (D : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj D

variable {A B C : SSet.{u}} {D : Type u}

def ofVertex (v : D → Vertex A) : disc D ⟶ A where
  app m := ↾fun x => A.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (v x)
  naturality := by
    intro m n f
    ext x
    exact (ConcreteCategory.congr_hom (A.map_comp
      (SimplexCategory.const m.unop ⦋0⦌ 0).op f) (v x))

lemma atVertex (v : D → Vertex A) (x : D) :
    (ofVertex v).app (op ⦋0⦌) x = v x := by
  exact constVertex (A := 𝟙_ SSet) (v x) PUnit.unit

lemma componentEq {n : SimplexCategory} (a : A.obj (op n)) (f g : ⦋0⦌ ⟶ n) :
    π₀.mk (A.map f.op a) = π₀.mk (A.map g.op a) := by
  have h := component_simplex (Y := A) (SSet.yonedaEquiv.symm a)
    (stdSimplex.objEquiv.symm f) (stdSimplex.objEquiv.symm g)
  exact h

def label (A : SSet.{u}) : A ⟶ disc (π₀ A) where
  app n := ↾fun x => π₀.mk (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)
  naturality := by
    intro m n f
    ext x
    change π₀.mk (A.map _ (A.map f x)) = π₀.mk (A.map _ x)
    rw [← ConcreteCategory.comp_apply,← A.map_comp]
    exact componentEq x _ _

lemma label_vertex (a : Vertex A) : (label A).app _ a = π₀.mk a := by
  change π₀.mk (A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,op_id,CategoryTheory.Functor.map_id]
  rfl

lemma disc_ext {f g : A ⟶ disc D} (h : ∀ a : Vertex A, f.app _ a = g.app _ a) : f = g := by
  ext n x
  let j := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  exact (NatTrans.naturality_apply f j x).symm.trans ((h _).trans (NatTrans.naturality_apply g j x))

lemma retractKan [B.KanComplex] (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 _) : A.KanComplex := by
  apply (HomotopicalAlgebra.isFibrant_iff _).mpr
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hi
  obtain ⟨n,⟨j⟩⟩ := hi
  refine ⟨fun {p _} _ => ?_⟩
  obtain ⟨g,e⟩ := extendKan _ (anodyneExtensions.horn_ι j) (p ≫ i)
  exact ⟨⟨g ≫ r,by rw [← Category.assoc,e,Category.assoc,h,Category.comp_id],
    Limits.terminal.hom_ext _ _⟩⟩

lemma labelSplit (v : D → Vertex A) (h : Function.Bijective fun d => π₀.mk (v d)) :
    ∃ r : A ⟶ disc D, ofVertex v ≫ r = 𝟙 _ := by
  let e := Equiv.ofBijective _ h
  let f : π₀ A ⟶ D := ↾e.symm
  refine ⟨label A ≫ (Functor.const SimplexCategoryᵒᵖ).map f,disc_ext ?_⟩
  intro a
  change f ((label A).app _ ((ofVertex v).app _ a)) = a
  rw [atVertex,label_vertex]
  exact e.symm_apply_apply a


end Sections

open HomotopicalAlgebra (Fibration fibrations)
theorem monoAnodyne {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (i : A ⟶ B) [Mono i]
    (a : Truncated A) (b : Truncated B) (h : Function.Bijective (mapπ₀ i)) :
    anodyneExtensions i := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData i
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have e : q.i ≫ q.p = i := q.fac
  have hp := MotKan.liftComposite q.i q.p q.hi (by rw [e]; exact sphereIso i a b h)
  have : HasLiftingProperty i q.p := hp _ inferInstance
  let t : CommSq q.i i q.p (𝟙 B) := ⟨by rw [e,Category.comp_id]⟩
  intro X Y p hp'
  have : HasLiftingProperty q.i p := q.hi _ hp'
  constructor
  intro f g w
  let s : CommSq f q.i p (q.p ≫ g) := ⟨by rw [← Category.assoc,e,w.w]⟩
  exact ⟨⟨t.lift ≫ s.lift,by rw [← Category.assoc,t.fac_left,s.fac_left],
    by rw [Category.assoc,s.fac_right,← Category.assoc,t.fac_right,Category.id_comp]⟩⟩

namespace Sections
variable {A B : SSet.{u}}
def pick (z : π₀ A) := (π₀.mk_surjective z).choose
lemma picked (z : π₀ A) : π₀.mk (pick z) = z := (π₀.mk_surjective z).choose_spec

lemma selection [B.KanComplex] (b : Truncated B) :
    anodyneExtensions (ofVertex (pick (A := B))) := by
  let i := ofVertex (pick (A := B))
  obtain ⟨r,hr⟩ := labelSplit (pick (A := B)) (by
    simp only [picked]; exact Function.bijective_id)
  have : (disc (π₀ B)).KanComplex := retractKan i r hr
  have : Mono i := mono_of_mono_fac (show i ≫ r = 𝟙 _ from hr)
  apply monoAnodyne i (constantTruncated _) b
  have h (z : π₀ B) : mapπ₀ i (π₀.mk (X := disc (π₀ B)) z) = z := by
    rw [mapπ₀_mk,show i.app _ z = pick z from atVertex _ z,picked]
  refine ⟨?_,fun z => ⟨_,h z⟩⟩
  intro x y e
  obtain ⟨s,rfl⟩ := π₀.mk_surjective x
  obtain ⟨t,rfl⟩ := π₀.mk_surjective y
  rw [h,h] at e
  exact congrArg π₀.mk e

lemma same [B.KanComplex] (b : Truncated B)
    (f g : A ⟶ B) (h : ∀ z, mapπ₀ f z = mapπ₀ g z) :
    ∃ (r : B ⟶ disc (π₀ B)) (H : B ⊗ Δ[1] ⟶ B),
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = r ≫ ofVertex pick ∧ f ≫ r = g ≫ r := by
  let i := ofVertex (pick (A := B))
  obtain ⟨s,hs⟩ := labelSplit (pick (A := B)) (by
    simp only [picked]; exact Function.bijective_id)
  have : (disc (π₀ B)).KanComplex := retractKan i s hs
  obtain ⟨r,H,hr,u,v,_⟩ := MotKan.deform i (selection b)
  refine ⟨r,H,u,v,disc_ext ?_⟩
  intro a
  have eq (x : Vertex B) : r.app _ x = π₀.mk x := by
    have w : π₀.mk (r.app _ x) = π₀.mk (r.app _ (pick (π₀.mk x))) :=
      congrArg (mapπ₀ r) (picked (π₀.mk x)).symm
    have q : r.app _ (pick (π₀.mk x)) = π₀.mk x := by
      rw [← atVertex (A := B) pick]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hr _) (π₀.mk x)
    rw [q] at w
    let L := π₀.lift (X := disc (π₀ B)) (fun z => z) (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)
    exact congrArg L w
  rw [NatTrans.comp_app,NatTrans.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,eq,eq]
  exact h (π₀.mk a)
end Sections

open SSet.HomotopyCategory Mot.MappingUniversal MotMappingPointwise
open MotMappingEnriched (reverse lifted family)
open Mot.Filtered (Obj action)
variable {x y z : Vertex Spaces.{u}}

open MotMappingCore.Pointwise.Comparison
lemma readHom {v w : Vertex (mappingSpace x y)} (p : Edge v w) :
    homMk (read v) = homMk (read w) := by
  let a := SSet.const (X := 𝟙_ SSet) v ≫ forgetEndpoints _ _
  let b := SSet.const (X := 𝟙_ SSet) w ≫ forgetEndpoints _ _
  let d := name (SSet.yonedaEquiv.symm p.edge)
  have aux : readSimplex d = p.edge := by
    rw [readSimplex]
    unfold d name
    rw [uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have ends (j : Fin 2) (t : Vertex (mappingSpace x y))
      (h : (mappingSpace x y).δ j.rev p.edge = t) :
      d ≫ evalAt _ 1 j = SSet.const t := by
    obtain ⟨k,hk⟩ : ∃ k : Vertex (mappingSpace x y), d ≫ evalAt _ 1 j = SSet.const k := by
      let m := d ≫ evalAt _ 1 j
      refine ⟨m.app _ PUnit.unit,?_⟩
      change m = SSet.const (m.app _ PUnit.unit)
      rw [← SSet.const_comp,show SSet.const (X := 𝟙_ SSet) (Y := 𝟙_ SSet) PUnit.unit = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    rw [hk,← readEnd d k j hk,aux,h]
  let Z := d ≫ act (forgetEndpoints x y)
  have l : Z ≫ src (Arr Spaces) = a := by
    unfold Z
    rw [src,ev,ends 0 v p.src_eq]
  have r : Z ≫ tgt (Arr Spaces) = b := by
    unfold Z
    rw [tgt,ev,ends 1 w p.tgt_eq]
  have fixed (i : Fin 2) (t : Vertex Spaces.{u})
      (h : forgetEndpoints x y ≫ evalAt Spaces 1 i = SSet.const t) :
      Z ≫ act (evalAt Spaces 1 i) = ident t := by
    unfold Z act
    rw [Category.assoc,← Functor.map_comp,h]
    apply uncurry_injective
    rw [uncurry_natural_right,comp_const,ident,uncurry_curry]
  have m := mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at m
  let B := readSimplex (Square.tri Z 0)
  let D := readSimplex (Square.tri Z 1)
  have s : Spaces.δ 2 B = (read v).edge := by unfold B; rw [readFace,Square.bottom,l]; rfl
  have t : Spaces.δ 0 B = (Edge.id y).edge := by
    unfold B; rw [readFace,Square.right,fixed 1 y m.2,readIdent]; rfl
  have u : Spaces.δ 2 D = (Edge.id x).edge := by
    unfold D; rw [readFace,Square.left,fixed 0 x m.1,readIdent]; rfl
  have k : Spaces.δ 0 D = (read w).edge := by unfold D; rw [readFace,Square.top,r]; rfl
  have j : Spaces.δ 1 B = Spaces.δ 1 D := by unfold B D; rw [readFace,readFace,Square.seam]
  let g : Edge x y := Edge.mk (Spaces.δ 1 B)
    (by rw [← show Spaces.δ 1 (Spaces.δ 2 B) = Spaces.δ 1 (Spaces.δ 1 B)
          from δ_comp_δ_apply (i := 1) (j := 1) (by decide) _,s,(read v).src_eq])
    (by rw [show Spaces.δ 0 (Spaces.δ 1 B) = Spaces.δ 0 (Spaces.δ 0 B)
          from δ_comp_δ_apply (i := 0) (j := 0) (by decide) _,t,(Edge.id y).tgt_eq])
  have P := homMk_comp_homMk (show Edge.CompStruct (read v) (.id y) g from ⟨B,s,t,rfl⟩)
  have Q := homMk_comp_homMk (show Edge.CompStruct (.id x) (read w) g from ⟨D,u,k,j.symm⟩)
  rw [homMk_id,Category.comp_id] at P
  rw [homMk_id,Category.id_comp] at Q
  exact P.trans Q.symm

def realize (x y : Vertex Spaces.{u}) (f : Obj x ⟶ Obj y) : Edge x y :=
  read ((reverse x y).app _ (ULift.up (Named f)))

lemma actionRealize (f : Obj x ⟶ Obj y) : action (realize x y f) = f := by
  have eq := arrow_action _ _ (reverseArrow x y (ULift.up (Named f))) rfl rfl
  unfold realize
  erw [eq,eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  rw [MotMappingEnriched.family_natural,arrowFamily]
  change _ ≫ family _ _ (Named f) = f
  erw [MotMappingEnriched.family,yonedaEquiv_symm_zero,
    constName,uncurry_natural_left,name,uncurry_curry]
  rfl

lemma realizeAction (e : Edge x y) : realize x y (action e) = e := by
  obtain ⟨v,h⟩ := MotMappingEnriched.edge_form (x.ob 0) (y.ob 0) e.edge
    (congrArg (fun z : Vertex Spaces.{u} => z.ob 0) e.src_eq)
    (congrArg (fun z : Vertex Spaces.{u} => z.ob 0) e.tgt_eq)
  obtain ⟨f,rfl⟩ := MotFiltered.namedSurjective v
  have eq : e = realize x y f := Edge.ext (h.trans (reverseArrow x y (ULift.up (Named f))).symm)
  erw [eq,actionRealize]

lemma homotopyRealize (f g : Obj x ⟶ Obj y) (H : Obj x ⊗ Δ[1] ⟶ Obj y)
    (l : ι₀ ≫ H = f) (r : ι₁ ≫ H = g) :
    homMk (realize x y f) = homMk (realize x y g) := by
  have ends (j : Fin 2) (k : Obj x ⟶ Obj y)
      (h : CartesianMonoidalCategory.lift (𝟙 (Obj x))
        (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H = k) :
      (curry H).app _ (stdSimplex.obj₀Equiv.symm j) = Named k := by
    have eq : SSet.const (X := 𝟙_ SSet) (stdSimplex.obj₀Equiv.symm j) ≫ curry H = name k := by
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry,← h,← Category.assoc]
      rfl
    rw [← show _ = _ from constVertex (A := 𝟙_ SSet) (stdSimplex.obj₀Equiv.symm j) PUnit.unit]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eq _) PUnit.unit
  let U : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      (by apply stdSimplex.obj₀Equiv.injective; rfl)
      (by apply stdSimplex.obj₀Equiv.injective; rfl)
  let e : Edge (Named f) (Named g) := Edge.mk (U.map (curry H)).edge
    ((U.map (curry H)).src_eq.trans (ends 0 f l))
    ((U.map (curry H)).tgt_eq.trans (ends 1 g r))
  let d : Edge (X := lifted (x.ob 0) (y.ob 0)) (ULift.up (Named f)) (ULift.up (Named g)) :=
    ⟨ULift.up e.edge,congrArg ULift.up e.src_eq,congrArg ULift.up e.tgt_eq⟩
  exact readHom (d.map (reverse x y))

lemma homOfComponents (e d : Edge x y) (b : Truncated (Obj y))
    (h : ∀ a, send e a = send d a) : homMk e = homMk d := by
  have : (Obj y).KanComplex := (y.ob 0).property
  obtain ⟨r,H,l,t,w⟩ := Sections.same b (action e) (action d) h
  have aux (p : Edge x y) :
      homMk p = homMk (realize x y ((action p ≫ r) ≫ Sections.ofVertex Sections.pick)) := by
    refine (congrArg homMk (realizeAction p).symm).trans ?_
    apply homotopyRealize _ _ (action p ▷ _ ≫ H)
    · rw [ι₀_comp_assoc,l,Category.comp_id]
    · rw [ι₁_comp_assoc,t,Category.assoc]
  exact (aux e).trans (by rw [w,← aux d])

lemma compose (e : Edge x y) (d : Edge y z) :
    ∃ p : Edge x z, homMk e ≫ homMk d = homMk p ∧ ∀ a, send p a = send d (send e a) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  obtain ⟨p,h⟩ := representative (homMk e ≫ homMk d)
  obtain ⟨t⟩ := triangle e d p h.symm
  exact ⟨p,h.symm,piTriangle t⟩

lemma compIdentity (e : Edge x y) (d : Edge y x) (b : Truncated (Obj x))
    (h : ∀ a, send d (send e a) = a) : homMk e ≫ homMk d = 𝟙 _ := by
  obtain ⟨p,hp,w⟩ := compose e d
  refine hp.trans ((homOfComponents p (.id x) b ?_).trans (homMk_id _))
  intro a
  rw [w,h]
  unfold send
  rw [actionId,mapπ₀_id_apply]

theorem edgeIso (e : Edge x y) (a : Truncated (Obj x)) (b : Truncated (Obj y))
    (h : Function.Bijective (mapπ₀ (action e))) : IsIso (homMk e) := by
  let E := Equiv.ofBijective (send e) h
  let v := fun t : points y => Sections.pick (E.symm t)
  let d := realize y x (Sections.label _ ≫ Sections.ofVertex v)
  have k (t : points y) : send d t = E.symm t := by
    obtain ⟨s,rfl⟩ := π₀.mk_surjective t
    unfold send d
    rw [actionRealize,mapπ₀_mk,NatTrans.comp_app,ConcreteCategory.comp_apply,
      Sections.label_vertex,Sections.atVertex]
    exact Sections.picked _
  exact ⟨homMk d,compIdentity e d a (fun t => (k _).trans (E.symm_apply_apply t)),
    compIdentity d e b (fun t => by rw [k]; exact E.apply_symm_apply _)⟩

namespace Envelope
variable {A B C : SSet.{u}}

/-- The product of the cofree presheaves on the pointed sets of simplices. -/
def space (A : SSet.{u}) : SSet.{u} where
  obj n := ∀ m : SimplexCategoryᵒᵖ, (n ⟶ m) → Option (A.obj m)
  map f := ↾fun x m g => x m (f ≫ g)
  map_id := by intros; ext x m g; simp
  map_comp := by intros; ext x m g; simp

def embed (A : SSet.{u}) : A ⟶ space A where
  app n := ↾fun x m g => some (A.map g x)
  naturality := by
    intro m n f
    ext x; funext k g
    change some (A.map g (A.map f x)) = some (A.map (f ≫ g) x)
    rw [Functor.map_comp]
    rfl

lemma monoEmbed (A : SSet.{u}) : Mono (embed A) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  have e : some (A.map (𝟙 n) x) = some (A.map (𝟙 n) y) := congrFun (congrFun h n) (𝟙 n)
  rw [CategoryTheory.Functor.map_id] at e
  exact Option.some.inj e

def extend (i : B ⟶ C) (p : B ⟶ space A) : C ⟶ space A where
  app n := ↾fun x m g => Function.extend (i.app m)
    (fun t => p.app m t m (𝟙 m)) (fun _ => none) (C.map g x)
  naturality := by
    intro m n f
    ext x; funext k g
    dsimp [space]
    rw [Functor.map_comp]
    rfl

lemma extend_eq (i : B ⟶ C) [Mono i] (p : B ⟶ space A) : i ≫ extend i p = p := by
  ext n x; funext m g
  have h := (mono_iff_injective (i.app m)).mp inferInstance
  change Function.extend (i.app m) (fun t => p.app m t m (𝟙 m)) (fun _ => none)
    (C.map g (i.app n x)) = p.app n x m g
  rw [← NatTrans.naturality_apply,h.extend_apply,NatTrans.naturality_apply p]
  change p.app n x m (g ≫ 𝟙 _) = _
  rw [Category.comp_id]

lemma kan (A : SSet.{u}) : (space A).KanComplex := by
  apply (HomotopicalAlgebra.isFibrant_iff _).mpr
  apply MotKan.trivialFib
  intro B C i hi
  have : Mono i := hi
  exact ⟨fun {p _} _ => ⟨⟨extend i p, extend_eq _ _,Limits.terminal.hom_ext _ _⟩⟩⟩

def path (f g : B ⟶ space A) : B ⊗ Δ[1] ⟶ space A where
  app n := ↾fun x m h => if stdSimplex.asOrderHom x.2 (h.unop.toOrderHom 0) = 0
    then f.app _ x.1 m h else g.app _ x.1 m h
  naturality := by
    intro n m h
    ext x; funext k l
    change (if stdSimplex.asOrderHom x.2 (h.unop.toOrderHom (l.unop.toOrderHom 0)) = 0
      then f.app m (B.map h x.1) k l else g.app m (B.map h x.1) k l) = _
    rw [NatTrans.naturality_apply,NatTrans.naturality_apply g]
    rfl

lemma unique (A : SSet.{u}) 
    (e d : Edge x (spaceSimplex (⟨space A,kan A⟩ : Space.{u}) ⦋0⦌ : Vertex Spaces.{u})) :
    homMk e = homMk d := by
  refine (congrArg homMk (realizeAction e).symm).trans
    (Eq.trans ?_ (congrArg homMk (realizeAction d)))
  apply homotopyRealize _ _ (path (action e) (action d))
  · rfl
  · rfl

end Envelope

/-- Collapse the final row of the square onto vertex 2 of the triangle. -/
def collapse : I.{u} ⊗ I ⟶ Δ[2] where
  app n := ↾fun p => stdSimplex.objMk
    ⟨fun j => if stdSimplex.asOrderHom p.2 j = 0 then
      (stdSimplex.asOrderHom p.1 j).castSucc else 2,by
        intro j k h
        have a := (stdSimplex.asOrderHom p.1).monotone h
        have b := (stdSimplex.asOrderHom p.2).monotone h
        dsimp only
        split_ifs with u v w
        · exact a
        · exact Fin.le_last _
        · exact False.elim (u (le_antisymm (b.trans_eq w) (Fin.zero_le _)))
        · exact le_rfl⟩
  naturality := by intros; rfl

lemma rowZero : ι₀ ≫ collapse.{u} = stdSimplex.δ 2 := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  decide

lemma rowOne : ι₁ ≫ collapse.{u} = SSet.const (endpoint 1) ≫ stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  decide

lemma colZero : collapse.{u}.app _ (I.σ 0 (endpoint 0),line) =
    stdSimplex.objEquiv.symm (SimplexCategory.δ 1) := by
  apply stdSimplex.objEquiv.injective
  decide

lemma prismVertex {J C : SSet.{u}} (H : J ⊗ Δ[1] ⟶ C) (j : Fin 2) (g : J ⟶ C)
    (h : CartesianMonoidalCategory.lift (𝟙 J) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H = g) :
    (evalAt _ 1 j).app _ (Named (curry H)) = Named g := by
  change (evaluate _ (stdSimplex.obj₀Equiv.symm j)).app _ (Named (curry H)) = _
  rw [namedEval]
  have eq : SSet.const (X := 𝟙_ SSet) (stdSimplex.obj₀Equiv.symm j) ≫ curry H = name g := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry,← h,← Category.assoc]
    rfl
  rw [← constVertex (A := 𝟙_ SSet) (stdSimplex.obj₀Equiv.symm j) PUnit.unit]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app eq _) PUnit.unit

lemma fromTriangle (F : I ⟶ Spaces.{u}) (l : Edge (F.app _ (endpoint 0)) z)
    (r : Edge (F.app _ (endpoint 1)) z) (t : Edge.CompStruct (unitEdge.map F) r l)
    (m : Mono (action l)) :
    ∃ c : Vertex (cocones F), ∃ d : Edge (F.app _ (endpoint 0)) (apex F c),
      Filtered.Leg c (endpoint 0) d ∧ Mono (action d) := by
  let H := collapse ≫ SSet.yonedaEquiv.symm t.simplex
  have a : ι₀ ≫ H = F := by
    unfold H
    rw [← Category.assoc,rowZero,t.δ_two_yonedaEquiv_symm]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv F
  have b : ι₁ ≫ H = SSet.const z := by
    unfold H
    rw [← Category.assoc,rowOne,Category.assoc,t.δ_one_yonedaEquiv_symm,SSet.const_comp]
    have e : (SSet.yonedaEquiv.symm l.edge).app _ (endpoint 1) = z := by
      rw [show endpoint 1 = stdSimplex.objEquiv.symm (SimplexCategory.δ 0) by
        apply stdSimplex.obj₀Equiv.injective; decide]
      exact l.tgt_eq
    rw [e]
  let c : Vertex (cocones F) := ⟨(z,Named (curry H)),
    Prod.ext (prismVertex H 0 _ a).symm ((diagonalNamed _ z).trans (prismVertex H 1 _ b).symm)⟩
  refine ⟨c,l,?_,m⟩
  have p : Filtered.prism c = (β_ _ _).hom ≫ H := by
    unfold Filtered.prism legs
    rw [uncurry_curry]
    change (β_ _ _).hom ≫ uncurry ((ρ_ _).inv ≫ uncurry (SSet.const (Named (curry H)))) = _
    rw [constName,show SemiCartesianMonoidalCategory.toUnit (𝟙_ SSet.{u+1}) = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,uncurry_curry,
      Iso.inv_hom_id_assoc]
    rw [uncurry_curry]
  unfold Filtered.Leg
  rw [p]
  change l.edge = (SSet.yonedaEquiv.symm t.simplex).app _ (collapse.app _ (I.σ 0 (endpoint 0),line))
  rw [colZero]
  exact t.d₁.symm

theorem testCocone : Expected.testCocone.{u} := by
  intro F
  let A := Obj (F.app _ (endpoint 0))
  let Z : Vertex Spaces.{u} := spaceSimplex ⟨Envelope.space A,Envelope.kan A⟩ ⦋0⦌
  let l := realize (F.app _ (endpoint 0)) Z (Envelope.embed A)
  let v : Vertex (Envelope.space A) := fun _ _ => none
  let r := realize (F.app _ (endpoint 1)) Z (SSet.const v)
  obtain ⟨d,h,_⟩ := compose (unitEdge.map F) r
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  obtain ⟨t⟩ := triangle (unitEdge.map F) r l (h.trans (Envelope.unique A d l))
  apply fromTriangle F l r t
  unfold l
  erw [actionRealize]
  exact Envelope.monoEmbed A

end GeoVolumeTwo.MotSpanEdges
