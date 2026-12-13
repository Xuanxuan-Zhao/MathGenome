import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsCells
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingColimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCopowers
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCellsContract
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCellsAmbient
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFiltered

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotRelationsCells
open Mot Mot.CellTests

variable {C : SSet.{u}}


abbrev Arrow (C : SSet.{u}) := C _⦋1⦌
def Local (S : Set (Arrow C)) (z : Vertex C) : Prop := ∀ a ∈ S, Orthogonal a z

def Restriction (a : Arrow C) (z : Vertex C)
    (p : mappingSpace (C.δ 0 a) z ⟶ mappingSpace (C.δ 1 a) z) : Prop :=
  ∃ h : mappingSpace (C.δ 0 a) z ⟶ Mapping Δ[2] C,
    h ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
    h ≫ edgeRestriction C 0 = forgetEndpoints _ _ ∧
    h ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _

lemma local_iff_extensions [C.Quasicategory] (S : Set (Arrow C)) (z : Vertex C) :
    Local S z ↔ ∀ a ∈ S, ∃ p, Restriction a z p ∧ Kan.HomotopyTest p := by
  unfold Local Orthogonal
  refine forall_congr' fun a => forall_congr' fun _ => exists_congr fun p => ?_
  have := MotMappingCore.Pointwise.mappingKan (C.δ 0 a) z
  have := MotMappingCore.Pointwise.mappingKan (C.δ 1 a) z
  exact and_congr_right fun _ => (MotKan.homotopyTest p).symm
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.MappingUniversal

lemma named_src (a : Arrow C) :
    (src C).app _ (Named (SSet.yonedaEquiv.symm a)) = C.δ 1 a := by
  change ((name (SSet.yonedaEquiv.symm a) ≫ evalAt C 1 0).app (Opposite.op ⦋0⦌) PUnit.unit) = _
  rw [← end_uncurry, name, uncurry_curry]
  change C.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 0 (Opposite.op ⦋0⦌))).op a = _
  have e : SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 0 (Opposite.op ⦋0⦌)) = SimplexCategory.δ (1 : Fin 2) := by
    ext x
    fin_cases x
    rfl
  rw [e]
  rfl

lemma named_tgt (a : Arrow C) :
    (tgt C).app _ (Named (SSet.yonedaEquiv.symm a)) = C.δ 0 a := by
  change ((name (SSet.yonedaEquiv.symm a) ≫ evalAt C 1 1).app (Opposite.op ⦋0⦌) PUnit.unit) = _
  rw [← end_uncurry, name, uncurry_curry]
  change C.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 1 (Opposite.op ⦋0⦌))).op a = _
  have e : SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 1 (Opposite.op ⦋0⦌)) = SimplexCategory.δ (0 : Fin 2) := by
    ext x
    fin_cases x
    rfl
  rw [e]
  rfl

lemma restriction_exists [C.Quasicategory] (a : Arrow C) (z : Vertex C) :
    ∃ p, Restriction a z p := by
  obtain ⟨t, h, k⟩ := Comparison.compose (SSet.const (Named (SSet.yonedaEquiv.symm a)))
    (forgetEndpoints (C.δ 0 a) z) (by
      rw [SSet.const_comp, named_tgt]
      exact (MappingUniversal.mem (𝟙 (mappingSpace (C.δ 0 a) z))).1.symm.trans
        (by rw [Category.id_comp]))
  have h₀ : (t ≫ edgeRestriction C 1) ≫ src C = SSet.const (C.δ 1 a) := by
    rw [(faceEnds t).1, h, SSet.const_comp, named_src]
  have h₁ : (t ≫ edgeRestriction C 1) ≫ tgt C = SSet.const z := by
    rw [(faceEnds t).2.1, k]
    simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (mappingSpace (C.δ 0 a) z))).2
  exact ⟨restrictTo _ h₀ h₁, t, h, k, rfl⟩

open SSet
variable {A B : SSet.{u}}

lemma simplex_connected {n : ℕ} (x y : Vertex (Δ[n] : SSet.{u})) :
    π₀.mk x = π₀.mk y := by
  have h (z : Vertex (Δ[n] : SSet.{u})) :
      π₀.mk (stdSimplex.obj₀Equiv.symm (0 : Fin (n+1))) = π₀.mk z := by
    apply MotKan.pathEq ((SSet.const z ▷ _) ≫ MotKan.shrink n)
    · rw [ι₀_comp_assoc, MotKan.shrink_zero, comp_const]
    · rw [ι₁_comp_assoc, MotKan.shrink_one, Category.comp_id]
  exact (h x).symm.trans (h y)

/-- The union of components hit by a map. -/
def hit (i : A ⟶ B) : B.Subcomplex where
  obj n := {x | ∀ a : n ⟶ Opposite.op ⦋0⦌, π₀.mk (B.map a x) ∈ Set.range (mapπ₀ i)}
  map {n m} f := by
    intro x hx a
    have h := hx (f ≫ a)
    rw [B.map_comp] at h
    exact h

lemma hit_vertex (i : A ⟶ B) (z : Vertex (hit i : SSet)) :
    π₀.mk ((hit i).ι.app _ z) ∈ Set.range (mapπ₀ i) := by
  have h := z.property (𝟙 _)
  rw [B.map_id] at h
  exact h

lemma hit_range (i : A ⟶ B) {T : SSet.{u}} (f : T ⟶ B)
    (hf : ∀ t : Vertex T, π₀.mk (f.app _ t) ∈ Set.range (mapπ₀ i)) :
    Subcomplex.range f ≤ hit i := by
  rintro n _ ⟨x,rfl⟩ a
  rw [← NatTrans.naturality_apply]
  exact hf _

lemma hit_fibration (i : A ⟶ B) : modelCategoryQuillen.J.rlp (hit i).ι := by
  intro X Y j hj
  rw [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  constructor
  intro f g sq
  have pt : Nonempty (Vertex (Λ[n+1,k] : SSet.{u})) := by
    cases n with
    | zero => exact ⟨MotKan.hornPoint k⟩
    | succ n => exact ⟨⟨stdSimplex.const _ 0 _, by rw [horn_obj_zero]; trivial⟩⟩
  obtain ⟨z⟩ := pt
  have h : Subcomplex.range g ≤ hit i := by
    apply hit_range
    intro t
    rw [← mapπ₀_mk, simplex_connected t (Λ[n+1,k].ι.app _ z), mapπ₀_mk]
    change π₀.mk ((Λ[n+1,k].ι ≫ g).app _ z) ∈ _
    rw [← sq.w]
    exact hit_vertex i (f.app _ z)
  exact ⟨⟨Subcomplex.lift g h, (cancel_mono (hit i).ι).mp
    (by rw [Category.assoc, Subcomplex.lift_ι, sq.w]), rfl⟩⟩

lemma anodyne_surjective (i : A ⟶ B) (hi : anodyneExtensions i) :
    Function.Surjective (mapπ₀ i) := by
  have h := hit_range i i (fun t => ⟨π₀.mk t, rfl⟩)
  have : HasLiftingProperty i (hit i).ι := hi _ (hit_fibration i)
  have sq : CommSq (Subcomplex.lift i h) i (hit i).ι (𝟙 B) := ⟨by simp⟩
  intro b
  obtain ⟨y,rfl⟩ := π₀.mk_surjective b
  have e := hit_vertex i (sq.lift.app _ y)
  change π₀.mk ((sq.lift ≫ (hit i).ι).app _ y) ∈ _ at e
  rw [sq.fac_right] at e
  exact e

lemma weak_surjective [B.KanComplex] (p : A ⟶ B) (h : Mot.WeakEquivalence p) :
    Function.Surjective (mapπ₀ p) := by
  obtain ⟨X,Y,i,j,g,hi,hj,w,hg,_⟩ := h
  have : Y.val.KanComplex := Y.property
  intro b
  obtain ⟨x,hx⟩ := hg.2 (mapπ₀ j b)
  obtain ⟨a,rfl⟩ := anodyne_surjective i hi x
  rw [← mapπ₀_comp_apply,w,mapπ₀_comp_apply] at hx
  exact ⟨a, (MotKan.anodyneIso j hj).1.1 hx⟩

/-- A component of maps from a compact object is represented by a triangle
whose last side is an actual leg at a stage of the filtered diagram. -/
lemma factor_at_stage [C.Quasicategory] {κ : Cardinal.{v}} {x : Vertex C}
    (hx : CompactAt κ x) {J : SSet.{u}} (s : Small.{v} J.N) (hj : FilteredAt κ J)
    (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c)
    (b : π₀ (mappingSpace x (apex f c))) :
    ∃ (a : Vertex (mappingSpace x (apex f c))) (j : Vertex J)
      (t : Vertex (Mapping Δ[2] C)),
      π₀.mk a = b ∧ (evalAt C 2 0).app _ t = x ∧
      (edgeRestriction C 0).app _ t = (legs f c).app _ j ∧
      (edgeRestriction C 1).app _ t = (forgetEndpoints _ _).app _ a := by
  obtain ⟨p,w,hp⟩ := hx J s hj f c hc
  have := mappingKan x (apex f c)
  obtain ⟨r,hr⟩ := weak_surjective p hp b
  obtain ⟨t,rfl⟩ := π₀.mk_surjective r
  refine ⟨p.app _ t,t.val.1,t.val.2,hr,?_,?_,?_⟩
  · refine (congrArg Prod.fst t.property).symm.trans ?_
    change (SSet.const (X := J) x).app (Opposite.op ⦋0⦌) t.val.1 = x
    simp
  · exact (congrArg Prod.snd t.property).symm
  · change (compositeEdge x f c).app (Opposite.op ⦋0⦌) t =
      (p ≫ forgetEndpoints x (apex f c)).app (Opposite.op ⦋0⦌) t
    rw [w]

variable {D E : SSet.{u}}
namespace Transport
def rawEdge (a : Vertex (Arr C)) : Arrow C :=
  SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) a))

lemma raw_src (a : Vertex (Arr C)) : C.δ 1 (rawEdge a) = (src C).app _ a := by
  have e : Named (SSet.yonedaEquiv.symm (rawEdge a)) = a := by
    rw [rawEdge,Equiv.symm_apply_apply,Named,name,← Category.assoc,
      Iso.hom_inv_id,Category.id_comp,curry_uncurry]
    simp
  rw [← named_src,e]

lemma raw_tgt (a : Vertex (Arr C)) : C.δ 0 (rawEdge a) = (tgt C).app _ a := by
  have e : Named (SSet.yonedaEquiv.symm (rawEdge a)) = a := by
    rw [rawEdge,Equiv.symm_apply_apply,Named,name,← Category.assoc,
      Iso.hom_inv_id,Category.id_comp,curry_uncurry]
    simp
  rw [← named_tgt,e]

end Transport
namespace Classes
open SSet.HomotopyCategory MappingUniversal.Square
open CartesianMonoidalCategory
variable {x y z : Vertex C}

abbrev pt := 𝟙_ SSet.{u}

def decoder (C : SSet.{u}) (n : ℕ) : (pt ⟶ Mapping Δ[n] C) ≃ C _⦋n⦌ :=
  ((ihom.adjunction Δ[n]).homEquiv _ _).symm.trans
    ((ρ_ Δ[n]).homFromEquiv.trans SSet.yonedaEquiv)

abbrev readSimplex {n : ℕ} (a : pt ⟶ Mapping Δ[n] C) := decoder C n a

lemma readFace (v : pt ⟶ Tri C) (j : Fin 3) :
    C.δ j (readSimplex v) = readSimplex (v ≫ edgeRestriction C j) := by
  change C.δ j (SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry v)) =
    SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (v ≫ edgeRestriction C j))
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    edgeRestriction,uncurry_pre_app,← Category.assoc,← Category.assoc]
  rfl

lemma read_inj {n : ℕ} : Function.Injective
    (readSimplex (C := C) (n := n)) := (decoder C n).injective

def encode {n : ℕ} (a : C _⦋n⦌) : pt ⟶ Mapping Δ[n] C :=
  name (SSet.yonedaEquiv.symm a)

lemma read_encode {n : ℕ} (a : C _⦋n⦌) : readSimplex (encode a) = a :=
  (decoder C n).apply_symm_apply a

lemma decode_const (a : pt ⟶ A) : SSet.const (X := pt) (a.app _ PUnit.unit) = a := by
  rw [← const_comp (X := pt) PUnit.unit a,show SSet.const (X := pt) PUnit.unit = 𝟙 pt from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma readEnd (a : pt ⟶ Arr C) (i : Fin 2) :
    C.δ i.rev (readSimplex a) = (a ≫ evalAt C 1 i).app _ PUnit.unit := by
  have e : readSimplex a = Transport.rawEdge (a.app _ PUnit.unit) := by
    unfold Transport.rawEdge
    rw [decode_const]
    rfl
  rw [e]
  fin_cases i
  · exact Transport.raw_src _
  · exact Transport.raw_tgt _

def edgeOf (a : pt ⟶ Arr C) (p : a ≫ src C = SSet.const x)
    (q : a ≫ tgt C = SSet.const y) : Edge x y := by
  refine Edge.mk (readSimplex a) ?_ ?_
  · simpa [← show a ≫ src C = a ≫ evalAt C 1 0 from rfl, p] using readEnd a 0
  · simpa [← show a ≫ tgt C = a ≫ evalAt C 1 1 from rfl, q] using readEnd a 1

def ident (x : Vertex C) : pt ⟶ Arr C := curry (SSet.const x)

lemma readIdent (x : Vertex C) : readSimplex (ident x) = C.σ 0 x := by
  have h : ident x = encode (C.σ 0 x) := by
    rw [encode,name,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,
      comp_const,comp_const]
    rfl
  rw [h,read_encode]

lemma encode_end (e : Edge x y) :
    encode e.edge ≫ src C = SSet.const x ∧ encode e.edge ≫ tgt C = SSet.const y := by
  have h : encode e.edge = SSet.const (Named (SSet.yonedaEquiv.symm e.edge)) := by
    rw [constName,show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    rfl
  rw [h,const_comp,const_comp,named_src,named_tgt,e.src_eq,e.tgt_eq]
  exact ⟨rfl,rfl⟩

lemma read_square {w : Vertex C} (v : pt ⟶ Arr (Arr C))
    (a : Edge x y) (b : Edge y z) (c : Edge x w) (d : Edge w z)
    (ha : readSimplex (v ≫ src _) = a.edge)
    (hb : readSimplex (v ≫ act (tgt C)) = b.edge)
    (hc : readSimplex (v ≫ act (src C)) = c.edge)
    (hd : readSimplex (v ≫ tgt _) = d.edge) :
    homMk a ≫ homMk b = homMk c ≫ homMk d := by
  let l := readSimplex (tri v 0)
  let r := readSimplex (tri v 1)
  have l₂ : C.δ 2 l = a.edge := by unfold l; rw [readFace,bottom,ha]
  have l₀ : C.δ 0 l = b.edge := by unfold l; rw [readFace,right,hb]
  have r₂ : C.δ 2 r = c.edge := by unfold r; rw [readFace,left,hc]
  have r₀ : C.δ 0 r = d.edge := by unfold r; rw [readFace,top,hd]
  have seam' : C.δ 1 r = C.δ 1 l := by unfold l r; rw [readFace,readFace,seam]
  let g : Edge x z := Edge.mk (C.δ 1 l)
    (by rw [← show C.δ 1 (C.δ 2 l) = C.δ 1 (C.δ 1 l) from
      δ_comp_δ_apply (i := 1) (j := 1) (by decide) l,l₂,a.src_eq])
    (by rw [show C.δ 0 (C.δ 1 l) = C.δ 0 (C.δ 0 l) from
      δ_comp_δ_apply (i := 0) (j := 0) (by decide) l,l₀,b.tgt_eq])
  exact (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := g) l l₂ l₀ rfl)).trans
    (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := g) r r₂ r₀ seam')).symm

abbrev underlyingArrow (a : Vertex (mappingSpace x y)) : pt ⟶ Arr C :=
  SSet.const a ≫ forgetEndpoints _ _

def asEdge (a : Vertex (mappingSpace x y)) : Edge x y :=
  edgeOf (underlyingArrow a) (MappingUniversal.mem (SSet.const a)).1
    (MappingUniversal.mem (SSet.const a)).2

lemma asEdge_rel {a b : Vertex (mappingSpace x y)} (e : Edge a b) :
    homMk (asEdge a) = homMk (asEdge b) := by
  let v := encode e.edge ≫ act (forgetEndpoints x y)
  have h (i : Fin 2) (z : Vertex C) (u : forgetEndpoints x y ≫ evalAt C 1 i = SSet.const z) :
      v ≫ act (evalAt C 1 i) = ident z := by
    unfold v act
    rw [Category.assoc,← CategoryTheory.Functor.map_comp,u]
    apply uncurry_injective
    rw [uncurry_natural_right,comp_const,ident,uncurry_curry]
  have k := MappingUniversal.mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at k
  have j := read_square v (asEdge a) (Edge.id y) (Edge.id x) (asEdge b)
    (by unfold v; rw [src,ev,(encode_end e).1]; rfl)
    (by rw [tgt,h 1 y k.2,readIdent]; rfl)
    (by rw [src,h 0 x k.1,readIdent]; rfl)
    (by unfold v; rw [tgt,ev,(encode_end e).2]; rfl)
  rwa [homMk_id,homMk_id,Category.comp_id,Category.id_comp] at j

def toHom : π₀ (mappingSpace x y) → (mk x ⟶ mk y) :=
  π₀.lift (fun a => homMk (asEdge a)) (fun _ _ e => asEdge_rel e)

lemma toHom_surj [C.Quasicategory] :
    Function.Surjective (toHom (x := x) (y := y)) := by
  intro f
  obtain ⟨e,rfl⟩ := representative f
  let a := restrictTo (encode e.edge) (encode_end e).1 (encode_end e).2
  have q : SSet.const (X := pt) (a.app _ PUnit.unit) = a := by
    rw [← const_comp (X := pt) PUnit.unit a,show SSet.const (X := pt) PUnit.unit = 𝟙 pt from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  refine ⟨π₀.mk (a.app _ PUnit.unit),congrArg homMk ?_⟩
  ext
  change readSimplex (SSet.const (a.app _ PUnit.unit) ≫ forgetEndpoints x y) = e.edge
  rw [q]
  exact read_encode _

lemma toHom_inj [C.Quasicategory] :
    Function.Injective (toHom (x := x) (y := y)) := by
  intro a b
  obtain ⟨a,rfl⟩ := π₀.mk_surjective a
  obtain ⟨b,rfl⟩ := π₀.mk_surjective b
  intro h
  obtain ⟨⟨t,ht,hk,hl⟩⟩ := triangle (asEdge a) (Edge.id y) (asEdge b)
    (by rw [homMk_id,Category.comp_id]; exact h)
  have l : encode t ≫ edgeRestriction C 2 = underlyingArrow a :=
    read_inj (by rw [← readFace,read_encode]; exact ht)
  have r : encode t ≫ edgeRestriction C 0 = ident y :=
    read_inj (by rw [← readFace,read_encode,readIdent]; exact hk)
  have d : encode t ≫ edgeRestriction C 1 = underlyingArrow b :=
    read_inj (by rw [← readFace,read_encode]; exact hl)
  obtain ⟨v,p,q⟩ := Square.glue (encode t) (deg 0 (underlyingArrow b))
    (by rw [d,degId 0 _ 1 (.inr rfl)])
  let m := ident (C := pt) PUnit.unit
  have le : v ≫ act (src C) = m ≫ act (SSet.const x) := by
    rw [← left,q,degConst 0 _ m x 2 (MappingUniversal.mem (SSet.const b)).1 (.inl ⟨rfl,rfl⟩)]
  have ri : v ≫ act (tgt C) = m ≫ act (SSet.const y) := by
    rw [← right,p,r]
    apply uncurry_injective
    rw [ident,uncurry_curry,act,uncurry_natural_right,comp_const]
  obtain ⟨g,_,hg⟩ := bundle m v le ri
  have gs : g ≫ src _ = SSet.const a := by
    apply mapExt
    erw [src,← ev,hg,← bottom,p,l]
  have gt : g ≫ tgt _ = SSet.const b := by
    apply mapExt
    erw [tgt,← ev,hg,← top,q,degId 0 _ 0 (.inl rfl)]
  exact π₀.sound (edgeOf g gs gt)

lemma toHom_restrict (a : Arrow C) {p : mappingSpace (C.δ 0 a) z ⟶
    mappingSpace (C.δ 1 a) z} (hp : Restriction a z p)
    (b : π₀ (mappingSpace (C.δ 0 a) z)) :
    toHom (mapπ₀ p b) = homMk (Edge.mk' a) ≫ toHom b := by
  obtain ⟨b,rfl⟩ := π₀.mk_surjective b
  obtain ⟨t,l,r,d⟩ := hp
  rw [mapπ₀_mk]
  symm
  refine homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := Edge.mk' a)
    (e₁₂ := asEdge b) (e₀₂ := asEdge (p.app _ b)) (readSimplex (SSet.const b ≫ t)) ?_ ?_ ?_)
  · rw [readFace,Category.assoc,l,comp_const,constName,
      show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,
      Category.id_comp]
    exact read_encode a
  · rw [readFace,Category.assoc,r]; rfl
  · rw [readFace,Category.assoc,d,← Category.assoc,const_comp]; rfl

def Tests (e : Edge x y) (w : Vertex C) : Prop :=
  Function.Bijective (fun f : mk y ⟶ mk w => homMk e ≫ f)

lemma tests_of_orthogonal [C.Quasicategory] (e : Edge x y) (h : Orthogonal e.edge z) :
    Tests e z := by
  obtain ⟨a,s,t⟩ := e
  subst x y
  change Orthogonal (C := C) a z at h
  change Tests (Edge.mk' (X := C) a) z
  obtain ⟨p,hp,hw⟩ := h
  have := mappingKan (C.δ 0 a) z
  have := mappingKan (C.δ 1 a) z
  have h₀ := ((MotKan.weakIso p).mp hw).1
  have l := (toHom_surj (x := C.δ 0 a) (y := z))
  constructor
  · intro f g
    obtain ⟨u,rfl⟩ := l f
    obtain ⟨v,rfl⟩ := l g
    intro q
    exact congrArg toHom (h₀.1 (toHom_inj
      ((toHom_restrict a hp u).trans (q.trans (toHom_restrict a hp v).symm))))
  · intro f
    obtain ⟨u,rfl⟩ := toHom_surj f
    obtain ⟨v,rfl⟩ := h₀.2 u
    exact ⟨toHom v,(toHom_restrict a hp v).symm⟩

lemma good_of_tests (e : Edge x y) (hx : Tests e x) (hy : Tests e y) : Good e.edge := by
  obtain ⟨r,w⟩ := hx.2 (𝟙 _)
  change homMk e ≫ r = 𝟙 _ at w
  refine (good_iff e).mpr ⟨r,w,hy.1 ?_⟩
  change homMk e ≫ r ≫ homMk e = homMk e ≫ 𝟙 _
  rw [← Category.assoc,w,Category.id_comp,Category.comp_id]

end Classes
namespace Param
open SSet.HomotopyCategory CartesianMonoidalCategory
open MappingUniversal.Square
variable {T J : SSet.{u}} {x y z : Vertex C}

abbrev obj (T : SSet.{u}) (x : Vertex C) := (diagonal T C).app _ x
abbrev Hom (T : SSet.{u}) (x y : Vertex C) := mk (obj T x) ⟶ mk (obj T y)

lemma flip_zero (a : T ⟶ C) :
    Pointwise.flip T C 0 (Named a) = a ≫ diagonal Δ[0] C := by
  rw [flip_def,yonedaEquiv_symm_zero,constName,name,uncurry_natural_left,
    uncurry_curry,diagonal,← curry_natural_left]
  rfl

lemma atEnd_iff (a : T ⟶ Arr C) (i : Fin 2) (x : Vertex C) :
    (Mapping T C).δ i ((Pointwise.flip T C 1).symm a) = obj T x ↔
      a ≫ evalAt C 1 i.rev = SSet.const x := by
  have := diagZeroMono C
  rw [← (Pointwise.flip T C 0).injective.eq_iff,flip_ends,obj,diagonalNamed,flip_zero,
    ← Category.assoc,cancel_mono]

variable (T) (f : J ⟶ C) (c : Vertex (cocones f))

lemma leg_src : SSet.const (X := T) c.val.2 ≫ src _ = SSet.const (Named f) := by
  have k := (barEnds c T).1
  change _ = SSet.const (X := T) (apex f c) ≫ fixedDiagram f at k
  exact k.trans (congrArg (SSet.const (X := T) (apex f c) ≫ ·) (constName C f).symm)


lemma leg_tgt : SSet.const (X := T) c.val.2 ≫ tgt _ =
    SSet.const ((diagonal J C).app _ (apex f c)) := by
  have k := (barEnds c T).2
  rw [const_comp (g := diagonal J C)] at k
  exact k

end Param
namespace Stages
open Classes SSet.HomotopyCategory Transport
variable {J : SSet.{u}} (f : J ⟶ C) (c : Vertex (cocones f))
lemma legs_ends :
    legs f c ≫ src C = f ∧ legs f c ≫ tgt C = SSet.const (apex f c) := by
  have eq : (Pointwise.flip J C 1).symm (legs f c) = rawEdge c.val.2 := by
    rw [Equiv.symm_apply_eq,flip_def,rawEdge,Equiv.symm_apply_apply]
    rfl
  have s := flip_ends (legs f c) 1
  have h : (src _).app _ c.val.2 = Named f := by
    simpa using ConcreteCategory.congr_hom (NatTrans.congr_app (Param.leg_src pt f c) (Opposite.op ⦋0⦌)) PUnit.unit
  rw [eq,raw_src,h,Param.flip_zero,← Category.assoc] at s
  have := diagZeroMono C
  refine ⟨(cancel_mono (diagonal Δ[0] C)).mp s.symm, ?_⟩
  apply (Param.atEnd_iff (legs f c) 0 _).mp
  rw [eq,raw_tgt]
  simpa using ConcreteCategory.congr_hom
    (NatTrans.congr_app (Param.leg_tgt pt f c) (Opposite.op ⦋0⦌)) PUnit.unit

lemma vertices_small (s : Small.{v} J.N) : Small.{v} (Vertex J) := by
  apply small_of_injective (f := fun x : Vertex J => N.mk x (by simp))
  intro x y h
  have e : S.mk x = S.mk y := congrArg (fun a : J.N => a.toS) h
  exact eq_of_heq (S.mk.inj e).2

def leg (j : Vertex J) : Edge (f.app _ j) (apex f c) :=
  edgeOf (SSet.const j ≫ legs f c)
    (by rw [Category.assoc,(legs_ends f c).1,const_comp])
    (by rw [Category.assoc,(legs_ends f c).2,comp_const])

lemma factor [C.Quasicategory] {κ : Cardinal.{v}} {x : Vertex C}
    (hx : CompactAt κ x) (s : Small.{v} J.N) (hj : FilteredAt κ J)
    (hc : IsColimit f c) (g : mk x ⟶ mk (apex f c)) :
    ∃ j : Vertex J, ∃ a : mk x ⟶ mk (f.app _ j), a ≫ homMk (leg f c j) = g := by
  obtain ⟨b,rfl⟩ := toHom_surj g
  obtain ⟨a,j,t,rfl,_,h,k⟩ := factor_at_stage hx s hj f c hc b
  let v : pt ⟶ Tri C := SSet.const t
  have r : v ≫ edgeRestriction C 0 = SSet.const j ≫ legs f c := by
    rw [show v = SSet.const t from rfl,const_comp,h,const_comp]
  have m : v ≫ edgeRestriction C 1 = underlyingArrow a := by
    rw [show v = SSet.const t from rfl,const_comp,k,underlyingArrow,const_comp]
  let e := edgeOf (v ≫ edgeRestriction C 2)
    (by rw [← (faceEnds v).1,m]; exact (MappingUniversal.mem (SSet.const a)).1 :
      _ = SSet.const x)
    (by rw [(faceEnds v).2.2,r,Category.assoc,(legs_ends f c).1,const_comp] :
      _ = SSet.const (f.app _ j))
  exact ⟨j,homMk e,homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := e)
    (e₁₂ := leg f c j) (e₀₂ := asEdge a) (readSimplex v)
    (readFace v 2) (by rw [readFace,r]; rfl) (by rw [readFace,m]; rfl))⟩

/-- Compact objects split off from a single generator at the supplied rank. -/
lemma retract_generator [C.Quasicategory] {κ : Cardinal.{v}} {x : Vertex C}
    (hx : CompactAt κ x) (G : Set (Vertex C))
    (h : ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
      ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
        ∃ c, IsColimit f c ∧ apex f c = x) :
    ∃ g ∈ G, ∃ (i : mk x ⟶ mk g) (r : mk g ⟶ mk x), i ≫ r = 𝟙 _ := by
  obtain ⟨J,s,hj,f,hf,c,hc,rfl⟩ := h
  obtain ⟨j,i,hi⟩ := factor f c hx s hj hc (𝟙 _)
  exact ⟨_,hf j,i,homMk (leg f c j),hi⟩

lemma small_hom [C.Quasicategory] {κ : Cardinal.{v}} {x : Vertex C}
    (hx : CompactAt κ x) (G : Set (Vertex C))
    (hs : ∀ g ∈ G, ∀ z : Vertex C, SmallMapping.{u,v} g z)
    (h : ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
      ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
        ∃ c, IsColimit f c ∧ apex f c = x) (z : Vertex C) :
    Small.{v} (mk x ⟶ mk z) := by
  obtain ⟨g,hg,i,r,e⟩ := retract_generator hx G h
  have := (hs g hg z).1
  have : Small.{v} (mk g ⟶ mk z) := small_of_surjective toHom_surj
  apply small_of_surjective (f := fun a : mk g ⟶ mk z => i ≫ a)
  exact fun b => ⟨r ≫ b, by dsimp only; rw [← Category.assoc,e,Category.id_comp]⟩

open MappingUniversal.Square

lemma leg_naturality {j k : Vertex J} (e : Edge j k) :
    homMk (e.map f) ≫ homMk (leg f c k) = homMk (leg f c j) := by
  symm
  rw [← Category.comp_id (homMk (leg f c j)), ← homMk_id]
  apply read_square (encode e.edge ≫ act (legs f c))
  · rw [src,ev,(encode_end e).1]; rfl
  · unfold act
    rw [Category.assoc,← CategoryTheory.Functor.map_comp,(legs_ends f c).2]
    have h : encode e.edge ≫ (ihom Δ[1]).map (SSet.const (X := J) (apex f c)) =
        ident (apex f c) := by
      apply uncurry_injective
      rw [uncurry_natural_right,comp_const,ident,uncurry_curry]
    rw [h,readIdent]; rfl
  · unfold act
    rw [Category.assoc,← CategoryTheory.Functor.map_comp,(legs_ends f c).1]
    change SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (encode e.edge ≫ (ihom Δ[1]).map f)) = _
    rw [uncurry_natural_right,← Category.assoc,SSet.yonedaEquiv_comp]
    exact congrArg (f.app _) (read_encode e.edge)
  · rw [tgt,ev,(encode_end e).2]; rfl

/-- Each map from the cell domain extends after some transition. -/
def Kills {x y : Vertex C} (a : Edge x y) : Prop :=
  ∀ (j : Vertex J) (b : mk x ⟶ mk (f.app _ j)),
    ∃ (k : Vertex J) (e : Edge j k) (d : mk y ⟶ mk (f.app _ k)),
      homMk a ≫ d = b ≫ homMk (e.map f)

lemma extends_at_limit [C.Quasicategory] {κ : Cardinal.{v}} {x y : Vertex C}
    (a : Edge x y) (hx : CompactAt κ x) (s : Small.{v} J.N) (hj : FilteredAt κ J)
    (hc : IsColimit f c) (ha : Kills f a) :
    Function.Surjective (fun d : mk y ⟶ mk (apex f c) => homMk a ≫ d) := by
  intro g
  obtain ⟨j,b,rfl⟩ := factor f c hx s hj hc g
  obtain ⟨k,e,d,hd⟩ := ha j b
  exact ⟨d ≫ homMk (leg f c k), by dsimp only; rw [← Category.assoc,hd,Category.assoc,leg_naturality]⟩
end Stages

namespace Boundary
open Classes SSet.HomotopyCategory CartesianMonoidalCategory
variable {J : SSet.{u}}

/-- The indexing cylinder has a full simplex on the source side and only
the boundary on the target side. This includes the empty boundary. -/
def cylinder (n : ℕ) := (boundary.{u} n).unionProd (horn 1 0)

def proj (n : ℕ) : (cylinder.{u} n : SSet) ⟶ Δ[1] :=
  (cylinder n).ι ≫ snd _ _

def diagram (a : Arrow C) (n : ℕ) : (cylinder n : SSet) ⟶ C :=
  proj n ≫ SSet.yonedaEquiv.symm a

lemma compact_vertices {κ : Cardinal.{v}} (a : Arrow C)
    (h : CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a)) (n : ℕ)
    (k : Vertex (cylinder.{u} n : SSet)) : CompactAt κ ((diagram a n).app _ k) := by
  let t := (proj n).app _ k
  change CompactAt κ ((SSet.yonedaEquiv.symm a).app _ t)
  obtain ⟨i,hi⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  rw [← hi]
  fin_cases i
  · rw [← named_src] at h; exact h.1
  · rw [← named_tgt] at h; exact h.2

lemma finite_below (κ : Cardinal.{v}) (h : Cardinal.aleph0 < κ) (n : ℕ) :
    Filtered.Below κ (cylinder.{u} n : SSet) := by
  unfold Filtered.Below
  have l : Cardinal.lift.{v} (Cardinal.mk (cylinder.{u} n : SSet).N) < Cardinal.aleph0 := by simp
  exact l.trans (by simpa using Cardinal.lift_lt.{v,u}.mpr h)

lemma domain (closure : Filtered.Expected.compactClosure.{u,v})
    [C.Quasicategory] (hc : HasSmallColimits.{u,v} C)
    {κ : Cardinal.{v}} (hr : κ.IsRegular) (hk : Cardinal.aleph0 < κ)
    (a : Arrow C) (ha : CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a)) (n : ℕ) :
    ∃ c, IsColimit (diagram a n) c ∧ CompactAt κ (apex _ c) := by
  obtain ⟨c,h⟩ := hc _ (by infer_instance) (diagram a n)
  exact ⟨c,h,closure κ hr C hc _ (finite_below κ hk n) _ (compact_vertices a ha n) c h⟩

def coneEdge (f : J ⟶ C) (c : Vertex (cocones f)) :
    Edge (Named f) ((diagonal J C).app _ (apex f c)) :=
  edgeOf (SSet.const c.val.2) (Param.leg_src pt f c) (Param.leg_tgt pt f c)

def compare (f : J ⟶ C) (c : Vertex (cocones f)) (z : Vertex C)
    (g : mk (apex f c) ⟶ mk z) :
    mk (Named f) ⟶ mk ((diagonal J C).app _ z) :=
  homMk (coneEdge f c) ≫ (mapHomotopyCategory (diagonal J C)).map g

lemma compare_bijective [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f))
    (hc : IsColimit f c) (z : Vertex C) : Function.Bijective (compare f c z) := by
  have := MotMappingCore.exponentials.2 J C
  obtain ⟨p,t,hp,l,r,d⟩ := (universalMaps f z).1 c hc
  have := mappingKan (apex f c) z
  have := mappingKan (Named f) ((diagonal J C).app _ z)
  have h := ((MotKan.weakIso p).mp hp).1
  have eq (b : π₀ (mappingSpace (apex f c) z)) :
      compare f c z (toHom b) = toHom (mapπ₀ p b) := by
    obtain ⟨b,rfl⟩ := π₀.mk_surjective b
    rw [mapπ₀_mk]
    refine homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := coneEdge f c)
      (e₁₂ := (asEdge b).map (diagonal J C)) (e₀₂ := asEdge (p.app _ b))
      (readSimplex (SSet.const b ≫ t)) ?_ ?_ ?_)
    · rw [readFace,Category.assoc,l,comp_const]; rfl
    · rw [readFace,Category.assoc,r,← Category.assoc]
      change SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (underlyingArrow b ≫
        (ihom Δ[1]).map (diagonal J C))) = _
      rw [uncurry_natural_right,← Category.assoc,SSet.yonedaEquiv_comp]
      rfl
    · rw [readFace,Category.assoc,d,← Category.assoc,const_comp]; rfl
  constructor
  · intro a b
    obtain ⟨x,rfl⟩ := toHom_surj a
    obtain ⟨y,rfl⟩ := toHom_surj b
    rw [eq,eq]
    exact fun e => congrArg toHom (h.1 (toHom_inj e))
  · intro a
    obtain ⟨x,rfl⟩ := toHom_surj a
    obtain ⟨y,rfl⟩ := h.2 x
    exact ⟨_,eq y⟩

lemma last_vertex (a : Arrow C) :
    (SSet.yonedaEquiv.symm a).app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)) = C.δ 0 a := by
  rw [← named_tgt]
  rfl

/-- The canonical cocone, given on the interval factor by max. -/
def contraction (a : Arrow C) (n : ℕ) :
    Edge (Named (diagram a n)) ((diagonal _ C).app _ (C.δ 0 a)) := by
  let g := SSet.yonedaEquiv.symm a
  let b := proj n ≫ curry (expand 1 ≫ g)
  refine Edge.mk ((Pointwise.flip _ C 1).symm b) ?_ ?_
  · rw [← (Pointwise.flip _ C 0).injective.eq_iff,flip_ends,Param.flip_zero]
    rw [← Category.assoc]; apply congrArg (· ≫ diagonal Δ[0] C)
    change b ≫ src C = _
    unfold b
    rw [Category.assoc,src,← end_uncurry,uncurry_curry,← Category.assoc (MappingCore.atEnd ..)]
    have eq : MappingCore.atEnd 0 Δ[1] ≫ expand.{u} 1 = 𝟙 _ := by
      ext m y; apply stdSimplex.ext; intro; rfl
    rw [eq,Category.id_comp]
    rfl
  · apply (Param.atEnd_iff b 0 _).mpr
    change b ≫ tgt C = _
    unfold b
    rw [Category.assoc,tgt,← end_uncurry,uncurry_curry,← Category.assoc (MappingCore.atEnd ..)]
    have eq : MappingCore.atEnd 1 Δ[1] ≫ expand.{u} 1 =
        SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := by
      ext m y; apply stdSimplex.ext; intro; rfl
    rw [eq,const_comp,comp_const,last_vertex]

/-- The arrow out of the boundary colimit representing its contraction. -/
structure Cell (a : Arrow C) (n : ℕ) where
  cone : Vertex (cocones (diagram a n))
  colim : IsColimit _ cone
  arrow : Edge (apex _ cone) (C.δ 0 a)
  induces : compare _ cone _ (homMk arrow) = homMk (contraction a n)

lemma exists_cell [C.Quasicategory] (hc : HasSmallColimits.{u,v} C)
    (a : Arrow C) (n : ℕ) : Nonempty (Cell a n) := by
  obtain ⟨c,h⟩ := hc _ (by infer_instance) (diagram a n)
  obtain ⟨g,hg⟩ := (compare_bijective _ c h _).2 (homMk (contraction a n))
  obtain ⟨e,rfl⟩ := representative g
  exact ⟨⟨c,h,e,hg⟩⟩

variable {a : Arrow C} {n : ℕ}

lemma Cell.compact (b : Cell a n) (closure : Filtered.Expected.compactClosure.{u,v})
    [C.Quasicategory] (hc : HasSmallColimits.{u,v} C)
    {κ : Cardinal.{v}} (hr : κ.IsRegular) (hk : Cardinal.aleph0 < κ)
    (ha : CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a)) :
    CompactAt κ (apex _ b.cone) :=
  closure κ hr C hc _ (finite_below κ hk n) _ (compact_vertices a ha n) _ b.colim

def Extension (a : Arrow C) (n : ℕ) (z : Vertex C) : Prop :=
  Function.Surjective (fun d : mk (C.δ 0 a) ⟶ mk z =>
    homMk (contraction a n) ≫ (mapHomotopyCategory (diagonal _ C)).map d)

lemma Cell.extension_iff [C.Quasicategory] (b : Cell a n) (z : Vertex C) :
    Extension a n z ↔ Function.Surjective
      (fun d : HomotopyCategory.mk (C.δ 0 a) ⟶ HomotopyCategory.mk z => homMk b.arrow ≫ d) := by
  have h := compare_bijective _ _ b.colim z
  have eq (d : HomotopyCategory.mk (C.δ 0 a) ⟶ HomotopyCategory.mk z) :
      compare _ b.cone z (homMk b.arrow ≫ d) =
      homMk (contraction a n) ≫ (mapHomotopyCategory (diagonal _ C)).map d := by
    rw [← b.induces]
    unfold compare
    erw [Functor.map_comp,Category.assoc]
    rfl
  constructor
  · intro he g
    obtain ⟨d,hd⟩ := he (compare _ b.cone z g)
    exact ⟨d,h.1 ((eq d).trans hd)⟩
  · intro he g
    obtain ⟨f,rfl⟩ := h.2 g
    obtain ⟨d,rfl⟩ := he f
    exact ⟨d,(eq d).symm⟩

lemma Cell.extension_at_limit (b : Cell a n) (closure : Filtered.Expected.compactClosure.{u,v})
    [C.Quasicategory] (hc : HasSmallColimits.{u,v} C)
    {κ : Cardinal.{v}} (hr : κ.IsRegular) (hk : Cardinal.aleph0 < κ)
    (ha : CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a))
    (s : Small.{v} J.N) (hj : FilteredAt κ J)
    (f : J ⟶ C) (c : Vertex (cocones f)) (h : IsColimit f c)
    (kill : Stages.Kills f b.arrow) : Extension a n (apex _ c) :=
  (b.extension_iff _).mpr (Stages.extends_at_limit f c b.arrow
    (b.compact closure hc hr hk ha) s hj h kill)

set_option maxHeartbeats 500000 in
/-- A homotopy-category solution gives a strict extension of the family
on the cylinder. Lift a triangle with prescribed spine along restriction. -/
lemma strict_extension [C.Quasicategory] (z : Vertex C) (h : Extension a n z)
    (w : (cylinder n : SSet) ⟶ Arr C)
    (s : w ≫ src C = diagram a n) (t : w ≫ tgt C = SSet.const z) :
    ∃ v : Δ[n] ⊗ Δ[1] ⟶ Arr C, (cylinder n).ι ≫ v = w ∧
      v ≫ src C = snd _ _ ≫ SSet.yonedaEquiv.symm a ∧ v ≫ tgt C = SSet.const z := by
  have := MotMappingCore.exponentials.2 (cylinder n : SSet) C
  let k := (cylinder.{u} n).ι
  let I := (Δ[n] ⊗ Δ[1] : SSet.{u})
  let g := SSet.yonedaEquiv.symm a
  let e : Edge (Named (diagram a n)) ((diagonal _ C).app _ z) :=
    Edge.mk ((Pointwise.flip _ C 1).symm w)
      (by rw [← (Pointwise.flip _ C 0).injective.eq_iff,flip_ends,Param.flip_zero,
        ← Category.assoc,show w ≫ evalAt C 1 (Fin.rev 1) = _ from s])
      ((Param.atEnd_iff w 0 _).mpr t)
  obtain ⟨d,hd⟩ := h (homMk e)
  obtain ⟨r,rfl⟩ := representative d
  obtain ⟨⟨y,y₂,y₀,y₁⟩⟩ := triangle (contraction a n) (r.map (diagonal _ C)) e hd
  let b : I ⟶ Arr C := snd _ _ ≫ curry (expand 1 ≫ g)
  let l := (Pointwise.flip I C 1).symm b
  have hb : b ≫ tgt C = SSet.const (C.δ 0 a) := by
    unfold b
    rw [Category.assoc,tgt,← end_uncurry,uncurry_curry,← Category.assoc (MappingCore.atEnd ..)]
    have eq : MappingCore.atEnd 1 Δ[1] ≫ expand.{u} 1 =
        SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := by
      ext m p; apply stdSimplex.ext; intro; rfl
    rw [eq,const_comp,comp_const,last_vertex]
  have hs : b ≫ src C = snd _ _ ≫ g := by
    unfold b
    rw [Category.assoc,src,← end_uncurry,uncurry_curry,← Category.assoc (MappingCore.atEnd ..)]
    have eq : MappingCore.atEnd 0 Δ[1] ≫ expand.{u} 1 = 𝟙 _ := by
      ext m p; apply stdSimplex.ext; intro; rfl
    rw [eq,Category.id_comp]
  let q := r.map (diagonal I C)
  have eq : diagonal I C ≫ (pre k).app C = diagonal (cylinder n : SSet) C := by
    apply uncurry_injective
    rw [diagonal,diagonal,uncurry_pre_app,uncurry_curry,uncurry_curry]; rfl
  change (Mapping (cylinder n : SSet) C).δ 0 y = (diagonal _ C).app _ r.edge at y₀
  change (Mapping (cylinder n : SSet) C).δ 2 y = (contraction a n).edge at y₂
  obtain ⟨u,u₀,u₂,hu⟩ := lift21 ((pre k).app C) y q.edge l
    (q.src_eq.trans ((Param.atEnd_iff b 0 _).mpr hb).symm)
    (by rw [y₀]; change (diagonal I C ≫ (pre k).app C).app _ r.edge = _; rw [eq])
    (by rw [y₂]; unfold l; rw [pre_flip]; unfold b; rw [← Category.assoc]; rfl)
  let v := Pointwise.flip I C 2 u
  have hl : v ≫ edgeRestriction C 2 = b := by
    change _ ≫ (pre (stdSimplex.δ 2)).app C = _
    rw [← flip_face,u₂]; exact Equiv.apply_symm_apply _ _
  have hr : (v ≫ edgeRestriction C 0) ≫ tgt C = SSet.const z := by
    apply (Param.atEnd_iff _ 0 _).mp
    rw [← face_flip,show (Pointwise.flip I C 2).symm v = u from Equiv.symm_apply_apply _ _,u₀]
    exact q.tgt_eq
  refine ⟨v ≫ edgeRestriction C 1,?_,(faceEnds v).1.trans (by rw [hl,hs]),
    (faceEnds v).2.1.trans hr⟩
  apply (Pointwise.flip _ C 1).symm.injective
  rw [← pre_flip,← face_flip,show (Pointwise.flip I C 2).symm v = u from Equiv.symm_apply_apply _ _,
    SimplicialObject.δ,NatTrans.naturality_apply]
  change (Mapping (cylinder n : SSet) C).δ 1 (((pre k).app C).app _ u) = _
  rw [hu]
  exact y₁

end Boundary
namespace Transport
open MappingUniversal.Square Mot.Kan CartesianMonoidalCategory
variable {T U : SSet.{u}}
def onMaps (f : A ⟶ B) (x y : Vertex A) :
    mappingSpace x y ⟶ mappingSpace (f.app _ x) (f.app _ y) :=
  restrictTo (forgetEndpoints x y ≫ act f)
    (by rw [src, ev, show forgetEndpoints x y ≫ evalAt A 1 0 = SSet.const x from
          by simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (mappingSpace x y))).1,
          const_comp])
    (by rw [tgt, ev, show forgetEndpoints x y ≫ evalAt A 1 1 = SSet.const y from
          by simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (mappingSpace x y))).2,
          const_comp])

lemma onMaps_forget (f : A ⟶ B) (x y : Vertex A) :
    onMaps f x y ≫ forgetEndpoints _ _ = forgetEndpoints x y ≫ act f := rfl

def EquivEdge (a : Vertex (Arr C)) : Prop :=
  ∀ T : SSet.{u}, Good ((Pointwise.flip T C 1).symm (SSet.const a))

lemma tgt_trivial [C.Quasicategory] (a b : Vertex (Arr C)) (hb : EquivEdge b) :
    Trivial (onMaps (tgt C) a b) := by
  intro U T j hj
  have : Mono j := hj
  refine ⟨fun {w d} sq => ?_⟩
  let v := w ≫ forgetEndpoints a b
  let e := d ≫ forgetEndpoints _ _
  have l : v ≫ act (tgt C) = j ≫ e := by
    unfold v e
    rw [Category.assoc,← onMaps_forget,← Category.assoc,sq.w,Category.assoc]
  obtain ⟨z,h₂,h₀,hjz⟩ := liftSpine j (SSet.const a) e (tri v 0)
    (by rw [const_comp]; exact (MappingUniversal.mem d).1.symm)
    (by rw [bottom,comp_const]; exact (MappingUniversal.mem w).1) ((right v).trans l)
  obtain ⟨u,k₀,k₁,hju⟩ := liftRight j (SSet.const b) (z ≫ edgeRestriction C 1) (tri v 1)
    (by rw [(faceEnds z).2.1,h₀,const_comp]; exact (MappingUniversal.mem d).2.symm)
    (hb T) (by rw [top,comp_const]; exact (MappingUniversal.mem w).2)
    (by rw [← Category.assoc,hjz,seam])
  obtain ⟨r,p,q⟩ := Square.glue z u k₁.symm
  have jr : j ≫ r = v := by
    apply Square.ext <;> rw [triPre]
    · rw [p,hjz]
    · rw [q,hju]
  let t := restrictTo r (by rw [← bottom,p,h₂] : _ = SSet.const a)
    (by rw [← top,q,k₀] : _ = SSet.const b)
  refine ⟨⟨t,mapExt ?_,mapExt ?_⟩⟩
  · rw [Category.assoc]; exact jr
  · rw [Category.assoc,onMaps_forget,← Category.assoc]
    change r ≫ act (tgt C) = e
    rw [← right,p,h₀]

/-- View a family of squares as an arrow on the parameter times the interval. -/
def turn (e : T ⟶ Arr (Arr C)) : T ⊗ Δ[1] ⟶ Arr C :=
  curry ((Δ[1] ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫
    (α_ _ _ _).hom ≫ uncurry (uncurry e))

lemma turn_onto (d : T ⊗ Δ[1] ⟶ Arr C) : ∃ e, turn e = d := by
  refine ⟨curry (curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫
    (Δ[1] ◁ (β_ _ _).hom) ≫ uncurry d)),?_⟩
  rw [turn,uncurry_curry,uncurry_curry]
  change curry (𝟙 _ ≫ uncurry d) = _
  rw [Category.id_comp,curry_uncurry]

lemma turn_inj {a b : T ⟶ Arr (Arr C)} (e : turn a = turn b) : a = b := by
  apply uncurry_injective; apply uncurry_injective
  have h := congrArg uncurry e
  unfold turn at h
  rw [uncurry_curry,uncurry_curry] at h
  exact (cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp h)))

lemma turn_end (a : T ⟶ Arr (Arr C)) (i : Fin 2) :
    turn a ≫ evalAt C 1 i = (β_ _ _).hom ≫ uncurry (a ≫ evalAt _ 1 i) := by
  rw [← end_uncurry,turn,uncurry_curry,← end_uncurry,uncurry_natural_left]; rfl

lemma turn_pre (j : U ⟶ T) (a : T ⟶ Arr (Arr C)) :
    turn (j ≫ a) = (j ▷ Δ[1]) ≫ turn a := by
  apply uncurry_injective
  rw [uncurry_natural_left,turn,turn,uncurry_curry,uncurry_curry,
    uncurry_natural_left,uncurry_natural_left]; rfl

lemma turn_zero (a : T ⟶ Arr (Arr C)) :
    MotKan.endpoint _ 0 ≫ turn a = a ≫ act (src C) := by
  apply uncurry_injective
  rw [uncurry_natural_left,turn,uncurry_curry,act,uncurry_natural_right,src,← end_uncurry]
  rfl

lemma turn_face (a : T ⟶ Arr (Arr C)) (i : Fin 2) (f : Δ[1] ⟶ C) :
    turn a ≫ evalAt C 1 i = snd _ _ ≫ f ↔ a ≫ evalAt _ 1 i = SSet.const (Named f) := by
  rw [turn_end,← uncurry_injective.eq_iff (a := a ≫ evalAt _ 1 i),constName,name,
    uncurry_natural_left (toUnit T),uncurry_curry]
  conv_rhs => rw [← cancel_epi (β_ T Δ[1]).hom]
  rfl

open Boundary

lemma cylinder_lift [C.Quasicategory] {a : Arrow C} {n : ℕ} {z : Vertex C}
    (h : Extension a n z)
    (v : (∂Δ[n] : SSet) ⟶ Arr (Arr C)) (d : Δ[n] ⟶ Arr C)
    (s : v ≫ src _ = SSet.const (Named (SSet.yonedaEquiv.symm a)))
    (t : v ≫ tgt _ = SSet.const (Named (SSet.const z)))
    (ds : d ≫ src _ = SSet.const (C.δ 1 a)) (dt : d ≫ tgt _ = SSet.const z)
    (e : v ≫ act (src C) = ∂Δ[n].ι ≫ d) :
    ∃ w : Δ[n] ⟶ Arr (Arr C), ∂Δ[n].ι ≫ w = v ∧ w ≫ act (src C) = d ∧
      w ≫ src _ = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
      w ≫ tgt _ = SSet.const (Named (SSet.const z)) := by
  let D := boundary.{u} n
  let H := horn.{u} 1 0
  have eq (Y : SSet.{u}) : Y ◁ H.ι = fst _ _ ≫ MotKan.endpoint Y 0 := by
    ext m p <;> first | rfl | exact MotKan.horn_val 0 p.2
  let q := Subcomplex.unionProd.isPushout D H
  have l : (D.ι ▷ (H : SSet)) ≫ fst _ _ ≫ d = (D : SSet) ◁ H.ι ≫ turn v := by
    rw [eq,Category.assoc,turn_zero,e]
    rfl
  let u := q.desc _ _ l
  have us : u ≫ src C = diagram a n := by
    apply q.hom_ext
    · rw [← Category.assoc,show Subcomplex.unionProd.ι₁ D H ≫ u = _ from q.inl_desc _ _ l,
        Category.assoc,ds,comp_const]
      unfold diagram proj cylinder
      rw [← Category.assoc,← Category.assoc,Subcomplex.unionProd.ι₁_ι,eq]
      rw [← named_src]
      change _ = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.yonedaEquiv.symm a
      rw [const_comp]; rfl
    · rw [← Category.assoc,show Subcomplex.unionProd.ι₂ D H ≫ u = _ from q.inr_desc _ _ l,
        src,(turn_face v 0 _).mpr s]
      unfold diagram proj cylinder
      rw [← Category.assoc,← Category.assoc,Subcomplex.unionProd.ι₂_ι]
      rfl
  have ut : u ≫ tgt C = SSet.const z := by
    apply q.hom_ext
    · rw [← Category.assoc,show Subcomplex.unionProd.ι₁ D H ≫ u = _ from q.inl_desc _ _ l,
        Category.assoc,dt,comp_const,comp_const]
    · rw [← Category.assoc,show Subcomplex.unionProd.ι₂ D H ≫ u = _ from q.inr_desc _ _ l,
        tgt,(turn_face v 1 _).mpr t,comp_const,comp_const]
  obtain ⟨b,hb,bs,bt⟩ := strict_extension z h u us ut
  obtain ⟨w,rfl⟩ := turn_onto b
  refine ⟨w,turn_inj ?_,?_,(turn_face w 0 _).mp bs,(turn_face w 1 _).mp ?_⟩
  · erw [turn_pre,← Subcomplex.unionProd.ι₂_ι D H,Category.assoc,hb]
    exact q.inr_desc _ _ l
  · rw [← turn_zero]
    let j : Δ[n] ⟶ Δ[n] ⊗ (H : SSet) := CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (MotKan.hornPoint 0))
    change (j ≫ Subcomplex.unionProd.ι₁ D H ≫ (D.unionProd H).ι) ≫ turn w = d
    erw [Category.assoc,Category.assoc,hb,show Subcomplex.unionProd.ι₁ D H ≫ u = _ from q.inl_desc _ _ l]
    rfl
  · rw [comp_const]; exact bt

def sideMap {b c : Vertex (Arr C)} {x y : Vertex C} (i : Fin 2)
    (s : (evalAt C 1 i).app _ b = x) (t : (evalAt C 1 i).app _ c = y) :
    mappingSpace b c ⟶ mappingSpace x y :=
  restrictTo (forgetEndpoints b c ≫ act (evalAt C 1 i))
    (by rw [src,ev,show forgetEndpoints b c ≫ evalAt _ 1 0 = SSet.const b from
          by simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (mappingSpace b c))).1,
          const_comp,s])
    (by rw [tgt,ev,show forgetEndpoints b c ≫ evalAt _ 1 1 = SSet.const c from
          by simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (mappingSpace b c))).2,
          const_comp,t])

lemma side_forget {b c : Vertex (Arr C)} {x y : Vertex C} (i : Fin 2)
    (s : (evalAt C 1 i).app _ b = x) (t : (evalAt C 1 i).app _ c = y) :
    sideMap i s t ≫ forgetEndpoints _ _ = forgetEndpoints b c ≫ act (evalAt C 1 i) := rfl

lemma side_tgt [C.Quasicategory] {b c : Vertex (Arr C)} {x y : Vertex C}
    (s : (tgt C).app _ b = x) (t : (tgt C).app _ c = y) (hc : EquivEdge c) :
    Trivial (sideMap 1 s t) := by
  subst x y
  exact tgt_trivial b c hc

lemma side_src [C.Quasicategory] (a : Arrow C) (z : Vertex C)
    (h : ∀ n, Extension a n z)
    (t : (src C).app _ (Named (SSet.const z)) = z) :
    Trivial (sideMap 0 (named_src a) t) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro w d sq
  obtain ⟨v,hv,he,s,r⟩ := cylinder_lift (h n)
    (w ≫ forgetEndpoints _ _) (d ≫ forgetEndpoints _ _)
    (MappingUniversal.mem w).1 (MappingUniversal.mem w).2
    (MappingUniversal.mem d).1 (MappingUniversal.mem d).2
    (by rw [Category.assoc,src,← side_forget 0 (named_src a) t,← Category.assoc,sq.w,Category.assoc])
  refine ⟨⟨restrictTo v s r,mapExt ?_,mapExt ?_⟩⟩
  · rw [Category.assoc]; exact hv
  · rw [Category.assoc,side_forget,← Category.assoc]; exact he

lemma const_side (d : T ⟶ Arr A) (z : Vertex C) :
    d ≫ act (SSet.const z) = SSet.const (Named (SSet.const z)) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,comp_const,constName,name,uncurry_natural_left,uncurry_curry,
    comp_const,comp_const]

lemma id_side (z : Vertex C) (i : Fin 2) :
    (evalAt C 1 i).app _ (Named (SSet.const z)) = z := by
  change (name (SSet.const z) ≫ evalAt C 1 i).app (Opposite.op ⦋0⦌) PUnit.unit = _
  rw [← end_uncurry,name,uncurry_curry,comp_const,comp_const]
  simp

lemma src_trivial [C.Quasicategory] (a b : Vertex (Arr C)) (ha : EquivEdge a) :
    Trivial (onMaps (src C) a b) := by
  intro U T j hj
  have : Mono j := hj
  refine ⟨fun {w d} sq => ?_⟩
  let v := w ≫ forgetEndpoints a b
  let e := d ≫ forgetEndpoints _ _
  have l : v ≫ act (src C) = j ≫ e := by
    unfold v e
    rw [Category.assoc,← onMaps_forget,← Category.assoc,sq.w,Category.assoc]
  obtain ⟨z,h₂,h₀,hjz⟩ := liftSpine j e (SSet.const b) (tri v 1)
    (by rw [const_comp]; exact (MappingUniversal.mem d).2)
    ((left v).trans l) (by rw [top,comp_const]; exact (MappingUniversal.mem w).2)
  obtain ⟨u,k₂,k₁,hju⟩ := liftLeft j (SSet.const a) (z ≫ edgeRestriction C 1) (tri v 0)
    (by rw [(faceEnds z).1,h₂,const_comp]; exact (MappingUniversal.mem d).1.symm)
    (ha T) (by rw [bottom,comp_const]; exact (MappingUniversal.mem w).1)
    (by rw [← Category.assoc,hjz,seam])
  obtain ⟨r,p,q⟩ := Square.glue u z k₁
  have jr : j ≫ r = v := by
    apply Square.ext <;> rw [triPre]
    · rw [p,hju]
    · rw [q,hjz]
  let t := restrictTo r (by rw [← bottom,p,k₂] : _ = SSet.const a)
    (by rw [← top,q,h₀] : _ = SSet.const b)
  refine ⟨⟨t,mapExt ?_,mapExt ?_⟩⟩
  · rw [Category.assoc]; exact jr
  · rw [Category.assoc,onMaps_forget,← Category.assoc]
    change r ≫ act (src C) = e
    rw [← left,q,h₂]

lemma equiv_of_good [C.Quasicategory] (a : Vertex (Arr C)) (h : Good (rawEdge a)) :
    EquivEdge a := by
  intro T
  apply Pointwise.detect
  intro t
  rw [eval_flip]
  rw [show (SSet.const a).app _ t = a by simp]
  exact h


lemma raw_named (a : Arrow C) : rawEdge (Named (SSet.yonedaEquiv.symm a)) = a := by
  change Classes.readSimplex (SSet.const (Named (SSet.yonedaEquiv.symm a))) = a
  rw [Named,Classes.decode_const]
  exact Classes.read_encode a

lemma side_source [C.Quasicategory] {b c : Vertex (Arr C)} {x y : Vertex C}
    (s : (src C).app _ b = x) (t : (src C).app _ c = y) (hb : EquivEdge b) :
    Trivial (sideMap 0 s t) := by
  subst x y
  exact src_trivial b c hb

lemma orthogonal_of_side [C.Quasicategory] (a : Arrow C) (z : Vertex C)
    (h : Trivial (sideMap 0 (named_src a) (id_side z 0))) : Orthogonal a z := by
  obtain ⟨p,hp⟩ := restriction_exists a z
  refine ⟨p,hp,?_⟩
  have := mappingKan (C.δ 0 a) z
  have := mappingKan (C.δ 1 a) z
  apply (MotKan.weakIso p).mpr
  obtain ⟨l,hl,hr,hd⟩ := hp
  let d := p ≫ forgetEndpoints _ _
  have dt : d ≫ tgt C = SSet.const z := (MappingUniversal.mem p).2
  obtain ⟨v,hv,hw⟩ := Square.glue l (deg 1 d)
    (hd.trans (degId 1 d 1 (.inl rfl)).symm)
  let b := Named (SSet.yonedaEquiv.symm a)
  let c := Named (SSet.const (X := Δ[1]) z)
  have s : v ≫ src _ = SSet.const b := by rw [← bottom,hv,hl]
  have t : v ≫ tgt _ = SSet.const c := by
    rw [← top,hw,degConst 1 d d z 0 dt (.inr ⟨rfl,rfl⟩),const_side]
  let m := restrictTo v s t
  have hc : EquivEdge c := by
    intro U
    let q : U ⟶ Arr C := SSet.const c
    rw [show SSet.const (X := U) c = q ≫ act (SSet.const z) from (const_side q z).symm]
    exact fixedGood _ _
  have hm : m ≫ sideMap 1 (named_tgt a) (id_side z 1) = 𝟙 _ := by
    apply mapExt
    rw [Category.assoc,side_forget,← Category.assoc,Category.id_comp]
    change v ≫ act (tgt C) = _
    rw [← right,hv,hr]
  have he : m ≫ sideMap 0 (named_src a) (id_side z 0) = p := by
    apply mapExt
    rw [Category.assoc,side_forget,← Category.assoc]
    change v ≫ act (src C) = _
    rw [← left,hw,degId 1 d 2 (.inr rfl)]
  rw [← he]
  exact MotKan.SphereIso.comp
    (MotKan.sectionIso _ (side_tgt (named_tgt a) (id_side z 1) hc) m hm)
    (MotKan.trivialIso _ h)

theorem orthogonal_of_extensions [C.Quasicategory] (a : Arrow C) (z : Vertex C)
    (h : ∀ n, Extension a n z) : Orthogonal a z :=
  orthogonal_of_side a z (side_src a z h (id_side z 0))

lemma good_iff_orthogonal [C.Quasicategory] (a : Arrow C) :
    Good a ↔ ∀ z : Vertex C, Orthogonal a z := by
  constructor
  · intro ha z
    apply orthogonal_of_side
    apply side_source
    apply equiv_of_good
    rwa [raw_named]
  · intro h
    exact Classes.good_of_tests (Edge.mk' a)
      (Classes.tests_of_orthogonal _ (h _)) (Classes.tests_of_orthogonal _ (h _))

end Transport

open SSet.HomotopyCategory Boundary
variable {J : SSet.{u}}
namespace Wedge
variable (I : Type u) (p : Vertex J)
abbrev Raw (m : SimplexCategoryᵒᵖ) := PUnit.{u+1} ⊕ (I × J.obj m)
def base (p : Vertex J) (m : SimplexCategoryᵒᵖ) :=
  (SSet.const (X := 𝟙_ SSet) p).app m PUnit.unit

inductive Identify (m : SimplexCategoryᵒᵖ) : Raw (J := J) I m → Raw (J := J) I m → Prop
  | glue (i : I) : Identify m (.inl PUnit.unit) (.inr (i,base p m))

def move {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    Raw (J := J) I m → Raw (J := J) I n
  | .inl _ => .inl PUnit.unit
  | .inr (i,x) => .inr (i,J.map a x)

def shape : SSet.{u} where
  obj m := Quot (Identify I p m)
  map {m n} a := ↾Quot.map (move I a) (by
    intro b c h
    cases h with
    | glue i =>
      change Identify I p n (.inl PUnit.unit) (.inr (i,J.map a (base p m)))
      have e : J.map a (base p m) = base p n :=
        (NatTrans.naturality_apply (SSet.const (X := 𝟙_ SSet) p) a PUnit.unit).symm
      rw [e]
      exact .glue _)
  map_id := by
    intro m
    ext x
    refine Quot.inductionOn x ?_
    rintro (_|⟨i,y⟩)
    · rfl
    · change Quot.mk _ (Sum.inr (i,J.map (𝟙 m) y)) = Quot.mk _ (Sum.inr (i,y))
      rw [J.map_id]; rfl
  map_comp := by
    intro m n l a b
    ext x
    refine Quot.inductionOn x ?_
    rintro (_|⟨i,y⟩)
    · rfl
    · change Quot.mk _ (Sum.inr (i,J.map (a ≫ b) y)) =
        Quot.mk _ (Sum.inr (i,J.map b (J.map a y)))
      rw [J.map_comp]; rfl

def center : Vertex (shape I p) := Quot.mk _ (.inl PUnit.unit)
def branch (i : I) : J ⟶ shape I p where
  app _ := ↾fun x => Quot.mk _ (.inr (i,x))
  naturality := by intros; rfl

lemma at_base (i : I) : (branch I p i).app _ p = center I p := by
  have e : base p (Opposite.op ⦋0⦌) = p := by simp [base]
  have h := Quot.sound (Identify.glue (I := I) (p := p) (m := Opposite.op ⦋0⦌) i)
  rw [e] at h
  exact h.symm

def descend (x : Vertex C) (g : I → (J ⟶ C)) (h : ∀ i, (g i).app _ p = x) :
    shape I p ⟶ C where
  app m := ↾Quot.lift (fun a : Raw (J := J) I m =>
    Sum.elim (fun _ => base x m) (fun b => (g b.1).app _ b.2) a) (by
      intro b c w
      cases w with
      | glue i =>
        change base x m = (g i).app m (base p m)
        unfold base
        rw [← h i,← SSet.const_comp]; rfl)
  naturality m n a := by
    ext y
    refine Quot.inductionOn y ?_
    rintro (_|⟨i,z⟩)
    · exact NatTrans.naturality_apply (SSet.const (X := 𝟙_ SSet) x) a PUnit.unit
    · exact NatTrans.naturality_apply (g i) a z

lemma small [Small.{v} I] [J.Finite] : Small.{v} (shape I p).N := by
  have : ∀ n : ℕ, Small.{v} ((shape I p) _⦋n⦌) := by
    intro n
    change Small.{v} (Quot (Identify I p _))
    infer_instance
  apply small_of_injective (f := fun x : (shape I p).N =>
    (⟨x.dim,x.simplex⟩ : Σ n : ℕ, (shape I p) _⦋n⦌))
  rintro ⟨@⟨n,a⟩,ha⟩ ⟨@⟨m,b⟩,hb⟩ e
  change (Sigma.mk n a : Σ n : ℕ, (shape I p) _⦋n⦌) = ⟨m,b⟩ at e
  cases e
  rfl
end Wedge

namespace Attach

abbrev span := (Λ[2,0] : SSet.{u})
abbrev firstLeg : span.{u} _⦋1⦌ := SSet.yonedaEquiv horn₂₀.ι₀₁
abbrev secondLeg : span.{u} _⦋1⦌ := SSet.yonedaEquiv horn₂₀.ι₀₂
abbrev hub : Vertex span.{u} := span.δ 0 firstLeg

lemma common : span.{u}.δ 1 firstLeg = span.δ 1 secondLeg := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,← stdSimplex.δ_comp_yonedaEquiv_symm,
    firstLeg,secondLeg,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact horn₂₀.isPushout.w

variable {I : Type u} {x : Vertex C} {A B : I → Vertex C}

/-- All spans with the specified common vertex. -/
structure Stage (x : Vertex C) (a : ∀ i, Edge (A i) (B i))
    (b : ∀ i, Edge (A i) x) where
  f : Wedge.shape I hub ⟶ C
  center : f.app _ (Wedge.center I hub) = x
  left : ∀ i, f.app _ ((Wedge.branch I hub i).app _ firstLeg) = (b i).edge
  right : ∀ i, f.app _ ((Wedge.branch I hub i).app _ secondLeg) = (a i).edge

lemma stage (a : ∀ i, Edge (A i) (B i)) (b : ∀ i, Edge (A i) x) : Nonempty (Stage x a b) := by
  have arms (i : I) := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm (b i).edge)
    (SSet.yonedaEquiv.symm (a i).edge) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm,
        (b i).src_eq,(a i).src_eq])
  choose g l r using arms
  have hl (i : I) : (g i).app _ firstLeg = (b i).edge := by
    rw [firstLeg,← SSet.yonedaEquiv_comp,l,Equiv.apply_symm_apply]
  have hr (i : I) : (g i).app _ secondLeg = (a i).edge := by
    rw [secondLeg,← SSet.yonedaEquiv_comp,r,Equiv.apply_symm_apply]
  have h (i : I) : (g i).app _ hub = x := by
    unfold hub SimplicialObject.δ
    rw [NatTrans.naturality_apply,hl]; exact (b i).tgt_eq
  refine ⟨⟨Wedge.descend I hub x g h,?_,hl,hr⟩⟩
  change Wedge.base x (Opposite.op ⦋0⦌) = x
  simp [Wedge.base]

def fromVertex (f : J ⟶ C) (c : Vertex (cocones f)) (j : Vertex J)
    (x : Vertex C) (h : f.app _ j = x) : Edge x (apex _ c) :=
  ⟨(Stages.leg f c j).edge,(Stages.leg f c j).src_eq.trans h,(Stages.leg f c j).tgt_eq⟩

lemma commutes (f : J ⟶ C) (c : Vertex (cocones f)) {j k : Vertex J}
    (e : Edge j k) {y : Vertex C} (g : Edge x y)
    (s : f.app _ j = x) (t : f.app _ k = y) (h : f.app _ e.edge = g.edge) :
    homMk g ≫ homMk (fromVertex f c k y t) = homMk (fromVertex f c j x s) := by
  subst x y
  have eq : g = e.map f := by ext; exact h.symm
  subst g
  exact Stages.leg_naturality f c e

variable {a : ∀ i, Edge (A i) (B i)} {b : ∀ i, Edge (A i) x}
def Stage.unit (d : Stage x a b) (c : Vertex (cocones d.f)) : Edge x (apex _ c) :=
  fromVertex d.f c _ _ d.center

lemma Stage.solves (d : Stage x a b) (c : Vertex (cocones d.f)) (i : I) :
    ∃ g : Edge (B i) (apex _ c), homMk (a i) ≫ homMk g = homMk (b i) ≫ homMk (d.unit c) := by
  let j := Wedge.branch I hub i
  let e : Edge (span.δ 1 firstLeg) hub := Edge.mk' firstLeg
  let r : Edge (span.δ 1 firstLeg) (span.δ 0 secondLeg) := ⟨secondLeg,common.symm,rfl⟩
  have s : d.f.app _ (j.app _ (span.δ 1 firstLeg)) = A i := by
    change (j ≫ d.f).app _ (span.δ 1 firstLeg) = _
    unfold SimplicialObject.δ
    rw [NatTrans.naturality_apply]
    exact (congrArg (C.δ 1) (d.left i)).trans (b i).src_eq
  have t : d.f.app _ (j.app _ (span.δ 0 secondLeg)) = B i := by
    change (j ≫ d.f).app _ (span.δ 0 secondLeg) = _
    unfold SimplicialObject.δ
    rw [NatTrans.naturality_apply]
    exact (congrArg (C.δ 0) (d.right i)).trans (a i).tgt_eq
  let l : Edge (j.app _ (span.δ 1 firstLeg)) (Wedge.center I hub) :=
    ⟨(e.map j).edge,(e.map j).src_eq,(e.map j).tgt_eq.trans (Wedge.at_base I hub i)⟩
  exact ⟨_,(commutes d.f c (r.map j) (a i) s t (d.right i)).trans
    (commutes d.f c l (b i) s d.center (d.left i)).symm⟩

end Attach

/-- Rank data used in the construction. -/
structure Rank (S : Set (Arrow C)) (κ : Cardinal.{v}) where
  small : Small.{v} S
  regular : κ.IsRegular
  uncountable : Cardinal.aleph0 < κ
  compact : ∀ a ∈ S, CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a)
  generators : Set (Vertex C)
  maps : ∀ x ∈ generators, ∀ y : Vertex C, SmallMapping.{u,v} x y
  presentations : ∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
    ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ generators) ∧
      ∃ c, IsColimit f c ∧ apex f c = y

namespace Family
variable {S : Set (Arrow C)} {κ : Cardinal.{v}}

abbrev Tests (S : Set (Arrow C)) := ∀ a : S, ∀ n : ℕ, Cell a.val n

lemma exists_tests [C.Quasicategory] (hc : HasSmallColimits.{u,v} C)
    (S : Set (Arrow C)) : Nonempty (Tests S) :=
  ⟨fun a n => Classical.choice (exists_cell hc a.val n)⟩

variable (b : Tests S)
abbrev dom (a : S) (n : ℕ) := apex _ (b a n).cone
abbrev Index (x : Vertex C) :=
  Σ a : S, Σ n : ℕ, (mk (dom b a n) ⟶ mk x)

lemma small_index [C.Quasicategory] (closure : Filtered.Expected.compactClosure.{u,v})
    (hc : HasSmallColimits.{u,v} C) (R : Rank S κ) (x : Vertex C) :
    Small.{v} (Index b x) := by
  have := R.small
  have : ∀ a : S, ∀ n : ℕ, Small.{v} (mk (dom b a n) ⟶ mk x) :=
    fun a n => Stages.small_hom ((b a n).compact closure hc R.regular R.uncountable
      (R.compact a a.property)) R.generators R.maps (R.presentations _) x
  unfold Index
  infer_instance

def Solves {x y : Vertex C} (e : Edge x y) : Prop :=
  ∀ (a : S) (n : ℕ) (f : mk (dom b a n) ⟶ mk x),
    ∃ g : mk (C.δ 0 a.val) ⟶ mk y, homMk (b a n).arrow ≫ g = f ≫ homMk e

/-- A genuine small colimit simultaneously extends every attaching map. -/
lemma attach [C.Quasicategory] (closure : Filtered.Expected.compactClosure.{u,v})
    (hc : HasSmallColimits.{u,v} C) (R : Rank S κ) (x : Vertex C) :
    ∃ (r : ∀ i : Index b x, Edge (dom b i.1 i.2.1) x)
      (d : Attach.Stage x (fun i : Index b x => (b i.1 i.2.1).arrow) r)
      (c : Vertex (cocones d.f)), (∀ i, homMk (r i) = i.2.2) ∧
        IsColimit d.f c ∧ Solves b (d.unit c) := by
  have := small_index b closure hc R x
  have rep (i : Index b x) : ∃ r : Edge (dom b i.1 i.2.1) x, homMk r = i.2.2 :=
    MotMappingCore.Pointwise.representative i.2.2
  choose r hr using rep
  obtain ⟨d⟩ := Attach.stage (fun i : Index b x => (b i.1 i.2.1).arrow) r
  obtain ⟨c,h⟩ := hc _ (Wedge.small _ _) d.f
  refine ⟨r,d,c,hr,h,?_⟩
  intro a n f
  obtain ⟨g,hg⟩ := d.solves c ⟨a,n,f⟩
  rw [hr] at hg
  exact ⟨_,hg⟩

theorem local_limit [C.Quasicategory] (closure : Filtered.Expected.compactClosure.{u,v})
    (hc : HasSmallColimits.{u,v} C) (R : Rank S κ)
    (s : Small.{v} J.N) (hj : FilteredAt κ J)
    (f : J ⟶ C) (c : Vertex (cocones f)) (h : IsColimit f c)
    (step : ∀ j : Vertex J, ∃ (k : Vertex J) (e : Edge j k), Solves b (e.map f)) :
    Local S (apex f c) := by
  intro a ha
  apply Transport.orthogonal_of_extensions
  intro n
  apply (b ⟨a,ha⟩ n).extension_at_limit closure hc R.regular R.uncountable
    (R.compact a ha) s hj f c h
  intro j g
  obtain ⟨k,e,he⟩ := step j
  exact ⟨k,e,he ⟨a,ha⟩ n g⟩
end Family

namespace Iteration
open Transport
variable {S : Set (Arrow C)} {κ : Cardinal.{v}}

def Preserves {Y : SSet.{u}} (F : C ⟶ Y) : Prop :=
  ∀ J : SSet.{u}, Small.{v} J.N → ∀ (f : J ⟶ C) c, IsColimit f c →
    ∃ d, Diagram.imageCocone F f c d ∧ IsColimit _ d

lemma preserves_id : Preserves.{u,v} (𝟙 C) := by
  intro J _ f c hc
  unfold Diagram.imageCocone MappingPointwise.imageCocone
  exact ⟨c,⟨rfl,rfl⟩,hc⟩

/-- One test for both inversion claims. It can be applied to the identity
functor, or to an arbitrary functor inverting the specified relations. -/
def Stable (S : Set (Arrow C)) (e : Arrow C) : Prop :=
  ∀ (Y : SSet.{u}) [Y.Quasicategory] (F : C ⟶ Y), Preserves.{u,v} F →
    ∀ z : Vertex Y, (∀ a ∈ S, Orthogonal (F.app _ a) z) → Orthogonal (F.app _ e) z

lemma Stable.local [C.Quasicategory] {e : Arrow C} (h : Stable.{u,v} S e)
    (z : Vertex C) (hz : Local S z) : Orthogonal e z :=
  h C (𝟙 C) preserves_id z hz

lemma Stable.inverted {e : Arrow C} (h : Stable.{u,v} S e)
    (Y : SSet.{u}) [Y.Quasicategory] (F : C ⟶ Y) (hf : Preserves.{u,v} F)
    (hi : ∀ a ∈ S, Good (F.app _ a)) : Good (F.app _ e) :=
  (good_iff_orthogonal _).mpr fun z => h Y F hf z fun a ha =>
    (good_iff_orthogonal _).mp (hi a ha) z

/-- A small filtered diagram with solving transitions at all vertices and
a stable colimit leg out of the starting object. -/
def Run (κ : Cardinal.{v}) (b : Family.Tests S) (x : Vertex C) : Prop :=
  ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
    ∃ (f : J ⟶ C) (c : Vertex (cocones f)) (j : Vertex J),
      f.app _ j = x ∧ IsColimit f c ∧
      (∀ i : Vertex J, ∃ (k : Vertex J) (e : Edge i k), Family.Solves b (e.map f)) ∧
      Stable.{u,v} S (Stages.leg f c j).edge

theorem cells_of_runs (closure : Filtered.Expected.compactClosure.{u,v})
    (runs : ∀ (C : SSet.{u}), Presentable.{u,v} C →
      ∀ (S : Set (Arrow C)) (κ : Cardinal.{v}) (R : Rank S κ),
      Small.{v} R.generators → (∀ x ∈ R.generators, CompactAt κ x) →
      ∀ (b : Family.Tests S) (x : Vertex C), Run κ b x) :
    RelationsCells.Expected.cells.{u,v} := by
  intro C hc S hs κ hr hk ha G sg mg cg pg x
  obtain ⟨_,hacc⟩ := hc.1
  have : C.Quasicategory := hacc.1
  let R : Rank S κ := ⟨hs,hr,hk,ha,G,mg,pg⟩
  obtain ⟨b⟩ := Family.exists_tests hc.2 S
  obtain ⟨J,s,hj,f,c,j,hx,h,step,stable⟩ := runs C hc S κ R sg cg b x
  let e := Stages.leg f c j
  refine ⟨apex f c,Named (SSet.yonedaEquiv.symm e.edge),
    Family.local_limit b closure hc.2 R s hj f c h step,
    (named_src _).trans (e.src_eq.trans hx),(named_tgt _).trans e.tgt_eq,?_⟩
  change (∀ z : Vertex C, Local S z → Orthogonal (rawEdge (Named (SSet.yonedaEquiv.symm e.edge))) z) ∧
    ∀ (Y : SSet.{u}) [Y.Quasicategory] (F : C ⟶ Y), Preserves.{u,v} F →
      (∀ a ∈ S, Good (F.app _ a)) → Good (F.app _ (rawEdge (Named (SSet.yonedaEquiv.symm e.edge))))
  rw [raw_named]
  exact ⟨stable.local,stable.inverted⟩

end Iteration

open CartesianMonoidalCategory MappingUniversal.Square Mot.Kan Transport
variable {K T U : SSet.{u}}

namespace Families

open MotMappingPointwise.Border (still stillEnd stillPre stillPost)
open MotCellsContract (stillConst)

lemma still_good [C.Quasicategory] (f : T ⟶ C) :
    Good ((Pointwise.flip T C 1).symm (still f)) := by
  apply Pointwise.detect
  intro t
  rw [eval_flip,← const_comp,still,← curry_natural_left,uncurry_curry]
  have e : (ρ_ Δ[1]).inv ≫ Δ[1] ◁ SSet.const t ≫ snd _ _ ≫ f =
      SSet.const (f.app _ t) := by
    rw [← const_comp,← Category.assoc,← Category.assoc]
    rfl
  rw [e]
  have k : SSet.yonedaEquiv (SSet.const (X := Δ[1]) (f.app _ t)) = C.σ 0 (f.app _ t) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
  rw [k]
  exact goodConstant _ _

/-- Extend a homotopy on a subdiagram, keeping both endpoints fixed. -/
lemma adjust [C.Quasicategory] (j : U ⟶ T) [Mono j] (f : T ⟶ Arr C)
    (H : U ⟶ Arr (Arr C))
    (b : H ≫ src _ = j ≫ f)
    (l : H ≫ act (src C) = j ≫ still (f ≫ src C))
    (r : H ≫ act (tgt C) = j ≫ still (f ≫ tgt C)) :
    ∃ g : T ⟶ Arr C, g ≫ src C = f ≫ src C ∧ g ≫ tgt C = f ≫ tgt C ∧
      j ≫ g = H ≫ tgt _ := by
  obtain ⟨a,a₂,a₀,ia⟩ := liftSpine j f (still (f ≫ tgt C)) (tri H 0)
    (by rw [src,stillEnd]) ((bottom H).trans b) ((right H).trans r)
  obtain ⟨v,v₂,v₁,iv⟩ := liftLeft j (still (f ≫ src C)) (a ≫ edgeRestriction C 1)
    (tri H 1) (by rw [(faceEnds a).1,a₂,src,stillEnd]) (still_good _) ((left H).trans l)
    (by rw [← Category.assoc,ia,seam])
  refine ⟨v ≫ edgeRestriction C 0,?_,?_,?_⟩
  · rw [← (faceEnds v).2.2,v₂,tgt,stillEnd]
  · rw [← (faceEnds v).2.1,v₁,(faceEnds a).2.1,a₀,tgt,stillEnd]
  · rw [← Category.assoc,iv,top]

lemma push_adjust [C.Quasicategory] (D : T.Subcomplex) (L : J.Subcomplex)
    (f : T ⊗ J ⟶ Arr C) (k : T ⊗ (L : SSet) ⟶ Arr (Arr C))
    (b : k ≫ src _ = (T ◁ L.ι) ≫ f)
    (s : ∀ i, k ≫ act (evalAt C 1 i) = (T ◁ L.ι) ≫ still (f ≫ evalAt C 1 i))
    (e : (D.ι ▷ (L : SSet)) ≫ k = ((D : SSet) ◁ L.ι) ≫ still ((D.ι ▷ J) ≫ f)) :
    ∃ g : T ⊗ J ⟶ Arr C, g ≫ src C = f ≫ src C ∧ g ≫ tgt C = f ≫ tgt C ∧
      (D.ι ▷ J) ≫ g = (D.ι ▷ J) ≫ f ∧ (T ◁ L.ι) ≫ g = k ≫ tgt _ := by
  let q := Subcomplex.unionProd.isPushout D L
  let w := q.desc _ _ e
  have l : Subcomplex.unionProd.ι₁ D L ≫ w = k := q.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ D L ≫ w = still ((D.ι ▷ J) ≫ f) := q.inr_desc _ _ _
  have bw : w ≫ src _ = (D.unionProd L).ι ≫ f := by
    apply q.hom_ext
    · rw [← Category.assoc,l,b,Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [← Category.assoc,r,src,stillEnd,Subcomplex.unionProd.ι₂_ι_assoc]
  have sides (i : Fin 2) : w ≫ act (evalAt C 1 i) = (D.unionProd L).ι ≫ still (f ≫ evalAt C 1 i) := by
    apply q.hom_ext
    · rw [← Category.assoc,l,s,Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [← Category.assoc,r,stillPost,Category.assoc,Subcomplex.unionProd.ι₂_ι_assoc,stillPre]
  obtain ⟨g,p,t,hg⟩ := adjust _ f w bw (sides 0) (sides 1)
  refine ⟨g,p,t,?_,?_⟩
  · rw [← Subcomplex.unionProd.ι₂_ι D L,Category.assoc,hg,← Category.assoc,r,tgt,stillEnd,
      Subcomplex.unionProd.ι₂_ι]
  · rw [← Subcomplex.unionProd.ι₁_ι D L,Category.assoc,hg,← Category.assoc,l]

lemma zero_adjust [C.Quasicategory] (D : T.Subcomplex) (f : T ⊗ Δ[1] ⟶ Arr C)
    (k : T ⟶ Arr (Arr C)) (b : k ≫ src _ = MotKan.endpoint T 0 ≫ f)
    (s : ∀ i, k ≫ act (evalAt C 1 i) = MotKan.endpoint T 0 ≫ still (f ≫ evalAt C 1 i))
    (e : D.ι ≫ k = D.ι ≫ still (MotKan.endpoint T 0 ≫ f)) :
    ∃ g : T ⊗ Δ[1] ⟶ Arr C, g ≫ src C = f ≫ src C ∧ g ≫ tgt C = f ≫ tgt C ∧
      (D.ι ▷ Δ[1]) ≫ g = (D.ι ▷ Δ[1]) ≫ f ∧ MotKan.endpoint T 0 ≫ g = k ≫ tgt _ := by
  let L := horn.{u} 1 0
  have eq (Y : SSet.{u}) : Y ◁ L.ι = fst _ _ ≫ MotKan.endpoint Y 0 := by
    ext m p <;> first | rfl | exact MotKan.horn_val 0 p.2
  obtain ⟨g,p,t,hg,hk⟩ := push_adjust D L f (fst _ _ ≫ k)
    (by rw [Category.assoc,b,eq,Category.assoc])
    (by intro i; rw [Category.assoc,s,eq,Category.assoc])
    (by
      rw [eq,Category.assoc,stillPre]
      change fst _ _ ≫ D.ι ≫ k = _
      rw [e,stillPre]; rfl)
  refine ⟨g,p,t,hg,?_⟩
  let j : T ⟶ T ⊗ (L : SSet) := CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (MotKan.hornPoint 0))
  change (j ≫ (T ◁ L.ι)) ≫ g = _
  rw [Category.assoc,hk]; rfl


lemma weak_source [C.Quasicategory] (a : Arrow C) (z : Vertex C)
    (h : Orthogonal a z) :
    Mot.WeakEquivalence (sideMap 0 (named_src a) (id_side z 0)) := by
  obtain ⟨p,hp,hwk⟩ := h
  have := mappingKan (C.δ 0 a) z
  have := mappingKan (C.δ 1 a) z
  obtain ⟨l,hl,hr,hd⟩ := hp
  let d := p ≫ forgetEndpoints _ _
  have dt : d ≫ tgt C = SSet.const z := (MappingUniversal.mem p).2
  obtain ⟨v,hv,hw⟩ := Square.glue l (deg 1 d)
    (hd.trans (degId 1 d 1 (.inl rfl)).symm)
  let b := Named (SSet.yonedaEquiv.symm a)
  let c := Named (SSet.const (X := Δ[1]) z)
  have s : v ≫ src _ = SSet.const b := by rw [← bottom,hv,hl]
  have t : v ≫ tgt _ = SSet.const c := by
    rw [← top,hw,degConst 1 d d z 0 dt (.inr ⟨rfl,rfl⟩),const_side]
  let m := restrictTo v s t
  have hc : EquivEdge c := by
    intro U
    let q : U ⟶ Arr C := SSet.const c
    rw [show SSet.const (X := U) c = q ≫ act (SSet.const z) from (const_side q z).symm]
    exact fixedGood _ _
  have hm : m ≫ sideMap 1 (named_tgt a) (id_side z 1) = 𝟙 _ := by
    apply mapExt
    rw [Category.assoc,side_forget,← Category.assoc,Category.id_comp]
    change v ≫ act (tgt C) = _
    rw [← right,hv,hr]
  have he : m ≫ sideMap 0 (named_src a) (id_side z 0) = p := by
    apply mapExt
    rw [Category.assoc,side_forget,← Category.assoc]
    change v ≫ act (src C) = _
    rw [← left,hw,degId 1 d 2 (.inr rfl)]
  exact MotMappingExistence.cancelSection _ (side_tgt (named_tgt a) (id_side z 1) hc)
    m hm _ (he.symm ▸ hwk)

lemma fixedEnds {x y : Vertex C} (k : T ⟶ Arr (mappingSpace x y)) (i : Fin 2) :
    (k ≫ act (forgetEndpoints _ _)) ≫ act (evalAt C 1 i) =
      still (((k ≫ src _) ≫ forgetEndpoints _ _) ≫ evalAt C 1 i) := by
  rw [Category.assoc,act,act,← Functor.map_comp]
  have e := MappingUniversal.mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at e
  rw [Category.assoc (k ≫ src _)]
  fin_cases i
  · erw [show forgetEndpoints x y ≫ evalAt C 1 0 = SSet.const x from e.1,comp_const,stillConst]
    exact const_side k x
  · erw [show forgetEndpoints x y ≫ evalAt C 1 1 = SSet.const y from e.2,comp_const,stillConst]
    exact const_side k y

theorem trivial_source [C.Quasicategory] (a : Arrow C) (z : Vertex C)
    (h : Orthogonal a z) :
    Trivial (sideMap 0 (named_src a) (id_side z 0)) := by
  let p := sideMap 0 (named_src a) (id_side z 0)
  have := mappingKan (C.δ 1 a) z
  have := mappingKan (Named (SSet.yonedaEquiv.symm a)) (Named (SSet.const z))
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro w d sq
  obtain ⟨r,k,l,s,t,u⟩ := MotMappingExistence.straighten p (weak_source a z h) w d sq.w
  let f := turn (r ≫ forgetEndpoints _ _)
  let q := k ≫ act (forgetEndpoints (C.δ 1 a) z)
  have b : q ≫ src _ = MotKan.endpoint _ 0 ≫ f := by
    unfold q f
    rw [src,ev,turn_zero,show k ≫ evalAt _ 1 0 = _ from s,
      Category.assoc,Category.assoc,side_forget]
  have e : ∂Δ[n].ι ≫ q = ∂Δ[n].ι ≫ still (MotKan.endpoint _ 0 ≫ f) := by
    unfold q
    rw [← Category.assoc,u,← b,src,ev,show k ≫ evalAt _ 1 0 = _ from s,stillPre,
      ← Category.assoc ∂Δ[n].ι,← Category.assoc ∂Δ[n].ι,l]
    exact stillPost (w ≫ p) _
  obtain ⟨g,hg,gt,gl,gk⟩ := zero_adjust ∂Δ[n] f q b (by
    intro i
    rw [stillPre,← Category.assoc,← b]
    unfold q
    rw [src,ev]; exact fixedEnds k i) e
  obtain ⟨v,rfl⟩ := turn_onto g
  have p₁ : v ≫ src _ = SSet.const (Named (SSet.yonedaEquiv.symm a)) :=
    (turn_face v 0 _).mp (hg.trans ((turn_face _ 0 _).mpr (MappingUniversal.mem r).1))
  have p₂ : v ≫ tgt _ = SSet.const (Named (SSet.const z)) :=
    (turn_face v 1 _).mp (gt.trans ((turn_face _ 1 _).mpr (MappingUniversal.mem r).2))
  refine ⟨⟨restrictTo v p₁ p₂,mapExt ?_,mapExt ?_⟩⟩
  · rw [Category.assoc]
    change ∂Δ[n].ι ≫ v = w ≫ forgetEndpoints _ _
    apply turn_inj
    unfold f at gl
    rw [turn_pre,gl,← turn_pre,← Category.assoc,l]
  · rw [Category.assoc,side_forget,← Category.assoc]
    change v ≫ act (src C) = _
    rw [← turn_zero,gk]
    unfold q
    rw [tgt,ev,show k ≫ evalAt _ 1 1 = _ from t]

def over (f : J ⟶ C) (z : Vertex C) (w : T ⊗ J ⟶ Arr C) : Prop :=
  w ≫ src C = snd _ _ ≫ f ∧ w ≫ tgt C = SSet.const z

abbrev atPt (T : SSet.{u}) (j : Vertex J) := MotCellsContract.root T j

def AtPoint (f : J ⟶ C) (z : Vertex C) (j : Vertex J) : Prop :=
  ∀ ⦃U T : SSet.{u}⦄ (i : U ⟶ T) [Mono i] (w : U ⊗ J ⟶ Arr C) (d : T ⟶ Arr C),
    over f z w → d ≫ src C = SSet.const (f.app _ j) → d ≫ tgt C = SSet.const z →
    atPt U j ≫ w = i ≫ d →
    ∃ v : T ⊗ J ⟶ Arr C, over f z v ∧ (i ▷ J) ≫ v = w ∧ atPt T j ≫ v = d

def rotate (e : T ⟶ Arr (Mapping J C)) : T ⊗ J ⟶ Arr C :=
  curry ((Δ[1] ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫
    (α_ _ _ _).hom ≫ uncurry (uncurry e))

lemma rotate_onto (d : T ⊗ J ⟶ Arr C) : ∃ e, rotate e = d := by
  refine ⟨curry (curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫
    (Δ[1] ◁ (β_ _ _).hom) ≫ uncurry d)),?_⟩
  rw [rotate,uncurry_curry,uncurry_curry]
  change curry (𝟙 _ ≫ uncurry d) = _
  rw [Category.id_comp,curry_uncurry]

lemma rotate_inj {a b : T ⟶ Arr (Mapping J C)} (e : rotate a = rotate b) : a = b := by
  apply uncurry_injective; apply uncurry_injective
  have h := congrArg uncurry e
  unfold rotate at h
  rw [uncurry_curry,uncurry_curry] at h
  exact (cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp h)))

lemma rotate_end (a : T ⟶ Arr (Mapping J C)) (i : Fin 2) :
    rotate a ≫ evalAt C 1 i = (β_ _ _).hom ≫ uncurry (a ≫ evalAt _ 1 i) := by
  rw [← end_uncurry,rotate,uncurry_curry,← end_uncurry,uncurry_natural_left]; rfl

lemma rotate_pre (j : U ⟶ T) (a : T ⟶ Arr (Mapping J C)) :
    rotate (j ≫ a) = (j ▷ J) ≫ rotate a := by
  apply uncurry_injective
  rw [uncurry_natural_left,rotate,rotate,uncurry_curry,uncurry_curry,
    uncurry_natural_left,uncurry_natural_left]; rfl

lemma rotate_face (a : T ⟶ Arr (Mapping J C)) (i : Fin 2) (f : J ⟶ C) :
    rotate a ≫ evalAt C 1 i = snd _ _ ≫ f ↔ a ≫ evalAt _ 1 i = SSet.const (Named f) := by
  rw [rotate_end,← uncurry_injective.eq_iff (a := a ≫ evalAt _ 1 i),constName,name,
    uncurry_natural_left (toUnit T),uncurry_curry]
  conv_rhs => rw [← cancel_epi (β_ T J).hom]
  rfl

lemma rotate_over (a : T ⟶ Arr (Mapping J C)) (f : J ⟶ C) (z : Vertex C) :
    over f z (rotate a) ↔ a ≫ src _ = SSet.const (Named f) ∧
      a ≫ tgt _ = SSet.const ((diagonal J C).app _ z) := by
  unfold over
  rw [src,src,tgt,tgt,rotate_face,diagonalNamed,← rotate_face a 1,comp_const]

lemma rotate_pt (e : T ⟶ Arr (Mapping J C)) (j : Vertex J) :
    atPt T j ≫ rotate e = e ≫ act (MappingCore.evaluate C j) := by
  apply uncurry_injective
  rw [uncurry_natural_left,rotate,uncurry_curry,act,uncurry_natural_right,MappingCore.evaluate]
  conv_lhs => rw [← Category.comp_id (uncurry e),uncurry_natural_left]
  rfl

lemma evaluate_named (f : J ⟶ C) (j : Vertex J) :
    (MappingCore.evaluate C j).app _ (Named f) = f.app _ j := by
  have e : name f ≫ MappingCore.evaluate C j = SSet.const (f.app _ j) := by
    rw [← const_comp]
    unfold MappingCore.evaluate
    rw [show name f ≫ (λ_ _).inv ≫ SSet.const j ▷ _ ≫ uncurry (𝟙 _) =
      SSet.const j ≫ (ρ_ J).inv ≫ uncurry (name f) by
        rw [← Category.comp_id (name f),uncurry_natural_left,Category.comp_id]; rfl]
    rw [name,uncurry_curry,Iso.inv_hom_id_assoc]
  change (name f ≫ MappingCore.evaluate C j).app (Opposite.op ⦋0⦌) PUnit.unit = _
  rw [e]; simp

lemma diag_eval (j : Vertex J) : diagonal J C ≫ MappingCore.evaluate C j = 𝟙 C := by
  rw [MappingCore.evaluate]
  conv_rhs => change (λ_ C).inv ≫ SSet.const j ▷ _ ≫ snd _ _
  have e : uncurry (diagonal J C) = snd _ _ := by rw [diagonal,uncurry_curry]
  rw [← e]
  conv_rhs => rw [← Category.comp_id (diagonal J C),uncurry_natural_left]
  rfl

lemma eval_trivial (f : J ⟶ C) (z : Vertex C) (j : Vertex J) (h : AtPoint f z j) :
    ∃ p : mappingSpace (Named f) ((diagonal J C).app _ z) ⟶ mappingSpace (f.app _ j) z,
      p ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act (MappingCore.evaluate C j) ∧ Trivial p := by
  let b := forgetEndpoints (Named f) ((diagonal J C).app _ z)
  let e := b ≫ act (MappingCore.evaluate C j)
  have mb := MappingUniversal.mem (𝟙 (mappingSpace (Named f) ((diagonal J C).app _ z)))
  rw [Category.id_comp] at mb
  have s : e ≫ src _ = SSet.const (f.app _ j) := by
    unfold e b
    rw [src,ev,show _ ≫ evalAt _ 1 0 = _ from mb.1,const_comp,evaluate_named]
  have t : e ≫ tgt _ = SSet.const z := by
    unfold e b
    rw [tgt,ev,show _ ≫ evalAt _ 1 1 = _ from mb.2,const_comp]
    exact congrArg SSet.const (show (diagonal J C ≫ MappingCore.evaluate C j).app _ z = z by
      rw [diag_eval]; rfl)
  let p := restrictTo e s t
  have hp : p ≫ forgetEndpoints _ _ = b ≫ act (MappingCore.evaluate C j) := rfl
  refine ⟨p,hp,?_⟩
  intro U T i hi
  have : Mono i := hi
  constructor
  intro w d sq
  obtain ⟨v,hv,vi,vj⟩ := h i (rotate (w ≫ b)) (d ≫ forgetEndpoints _ _)
    ((rotate_over ..).mpr (MappingUniversal.mem w)) (MappingUniversal.mem d).1
    (MappingUniversal.mem d).2 (by rw [rotate_pt,Category.assoc,← hp,← Category.assoc,sq.w,Category.assoc])
  obtain ⟨g,rfl⟩ := rotate_onto v
  obtain ⟨l,r⟩ := (rotate_over ..).mp hv
  refine ⟨⟨restrictTo g l r,mapExt ?_,mapExt ?_⟩⟩
  · rw [Category.assoc]; exact rotate_inj ((rotate_pre i g).trans vi)
  · rw [Category.assoc,hp,← Category.assoc]
    rwa [rotate_pt] at vj

lemma raw_act {D : SSet.{u}} (F : C ⟶ D) (b : Vertex (Arr C)) :
    rawEdge ((act F).app _ b) = F.app _ (rawEdge b) := by
  rw [rawEdge,← const_comp,act,uncurry_natural_right,← Category.assoc,SSet.yonedaEquiv_comp]
  rfl

lemma named_raw (b : Vertex (Arr C)) :
    Named (SSet.yonedaEquiv.symm (rawEdge b)) = b := by
  rw [rawEdge,Equiv.symm_apply_apply,Named,name,← Category.assoc,
    Iso.hom_inv_id,Category.id_comp,curry_uncurry]
  simp

lemma leg_eq (f : J ⟶ C) (c : Vertex (cocones f)) (j : Vertex J) :
    (Stages.leg f c j).edge = (MappingCore.evaluate C j).app _ (rawEdge c.val.2) := by
  have eq : (Pointwise.flip J C 1).symm (legs f c) = rawEdge c.val.2 := by
    rw [Equiv.symm_apply_eq,flip_def,rawEdge,Equiv.symm_apply_apply]
    rfl
  rw [← eq,eval_flip]
  change Classes.readSimplex (SSet.const j ≫ legs f c) = _
  rw [const_comp]; rfl

lemma orth_triangle {x y z : Vertex C} (e : Edge x y)
    (p : mappingSpace y z ⟶ mappingSpace x z) (t : mappingSpace y z ⟶ Tri C)
    (hw : Mot.WeakEquivalence p)
    (l : t ≫ edgeRestriction _ 2 = SSet.const (Named (SSet.yonedaEquiv.symm e.edge)))
    (r : t ≫ edgeRestriction _ 0 = forgetEndpoints _ _)
    (d : t ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _) :
    Orthogonal e.edge z := by
  obtain ⟨a,s,h⟩ := e
  subst x y
  exact ⟨p,⟨t,l,r,d⟩,hw⟩

lemma face_act {D : SSet.{u}} (F : C ⟶ D) (i : Fin 3) :
    (ihom Δ[2]).map F ≫ edgeRestriction D i = edgeRestriction C i ≫ act F := by
  unfold edgeRestriction act
  exact (pre _).naturality F

lemma leg_orthogonal [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f))
    (hc : IsColimit f c) (z : Vertex C) (j : Vertex J) (h : AtPoint f z j) :
    Orthogonal (Stages.leg f c j).edge z := by
  obtain ⟨p,t,hp,l,r,d⟩ := (universalMaps f z).1 c hc
  obtain ⟨q,hq,tr⟩ := eval_trivial f z j h
  have := mappingKan (Named f) ((diagonal J C).app _ z)
  have := mappingKan (apex f c) z
  have := mappingKan (f.app _ j) z
  refine orth_triangle _ (p ≫ q) (t ≫ (ihom Δ[2]).map (MappingCore.evaluate C j))
    ((MotKan.weakIso _).mpr (((MotKan.weakIso _).mp hp).comp (MotKan.trivialIso _ tr))) ?_ ?_ ?_
  · rw [Category.assoc,face_act,← Category.assoc,l,const_comp,leg_eq,← raw_act,named_raw]
  · rw [Category.assoc,face_act,← Category.assoc,r,Category.assoc,act,← Functor.map_comp,
      diag_eval,CategoryTheory.Functor.map_id,Category.comp_id]
  · rw [Category.assoc,face_act,← Category.assoc,d,Category.assoc,Category.assoc,hq]

lemma leg_map {D : SSet.{u}} (F : C ⟶ D) (f : J ⟶ C) (c : Vertex (cocones f))
    (d : Vertex (cocones (f ≫ F))) (h : Diagram.imageCocone F f c d) (j : Vertex J) :
    F.app _ (Stages.leg f c j).edge = (Stages.leg _ d j).edge := by
  have e : (ihom J).map F ≫ MappingCore.evaluate D j = MappingCore.evaluate C j ≫ F := by
    unfold MappingCore.evaluate
    have a : uncurry ((ihom J).map F) = uncurry (𝟙 (Mapping J C)) ≫ F := by
      rw [← uncurry_natural_right,Category.id_comp]
    rw [Category.assoc _ _ F,Category.assoc _ _ F,← a]
    conv_rhs => rw [← Category.comp_id ((ihom J).map F),uncurry_natural_left]
    rfl
  rw [leg_eq,leg_eq,h.2,raw_act]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e _) _).symm


abbrev pt (i : Fin 2) : Vertex (Δ[1] : SSet.{u}) := stdSimplex.obj₀Equiv.symm i

lemma turn_pt (a : T ⟶ Arr (Arr C)) (i : Fin 2) :
    atPt T (pt i) ≫ turn a = a ≫ act (evalAt C 1 i) := by
  apply uncurry_injective
  rw [uncurry_natural_left,turn,uncurry_curry,act,uncurry_natural_right,← end_uncurry]
  rfl

lemma interval_at [C.Quasicategory] (a : Arrow C) (z : Vertex C) (k : Fin 2)
    (h : k = 0 → Orthogonal a z) : AtPoint (SSet.yonedaEquiv.symm a) z (pt k) := by
  let b := Named (SSet.yonedaEquiv.symm a)
  let c := Named (SSet.const (X := Δ[1]) z)
  have ep : (evalAt C 1 k).app _ b = (SSet.yonedaEquiv.symm a).app _ (pt k) := rfl
  let p := sideMap k ep (id_side z k)
  have ht : Trivial p := by
    fin_cases k
    · have eq := named_src a
      have t := trivial_source a z (h rfl)
      have aux {x : Vertex C} (e : (src C).app _ b = x)
          (tr : Trivial (sideMap 0 e (id_side z 0))) :
          Trivial (sideMap 0 (b := b) rfl (id_side z 0)) := by
        subst x; exact tr
      exact aux eq t
    · apply side_tgt
      intro U
      let q : U ⟶ Arr C := SSet.const c
      rw [show SSet.const (X := U) c = q ≫ act (SSet.const z) from (const_side q z).symm]
      exact fixedGood _ _
  intro U T i _ w d hw s t l
  obtain ⟨v,rfl⟩ := turn_onto w
  have hv := (turn_face v 0 _).mp hw.1
  have hv' := (turn_face v 1 (SSet.const z)).mp (by rw [comp_const]; exact hw.2)
  let r := restrictTo v hv hv'
  let q := restrictTo d s t
  have : HasLiftingProperty i p := ht _ (by assumption)
  have sq : CommSq r i p q := by
    constructor
    apply mapExt
    unfold p
    rw [Category.assoc,side_forget,← Category.assoc,Category.assoc i]
    exact (turn_pt v k).symm.trans l
  let g := sq.lift ≫ forgetEndpoints _ _
  refine ⟨turn g,⟨(turn_face g 0 _).mpr (MappingUniversal.mem sq.lift).1,?_⟩,?_,?_⟩
  · rw [(turn_face g 1 _).mpr (MappingUniversal.mem sq.lift).2,comp_const]
  · unfold g
    rw [← turn_pre,← Category.assoc,sq.fac_left]; rfl
  · unfold g
    rw [turn_pt,Category.assoc,← side_forget k ep (id_side z k),← Category.assoc]
    exact congrArg (· ≫ forgetEndpoints _ _) sq.fac_right

lemma interval (f : Δ[1] ⟶ C) [C.Quasicategory] (z : Vertex C) (k : Fin 2)
    (h : k = 0 → Orthogonal (SSet.yonedaEquiv f) z) : AtPoint f z (pt k) := by
  simpa only [Equiv.symm_apply_apply] using interval_at _ _ _ h

lemma pt_map (j : Vertex J) (f : J ⟶ K) :
    atPt T j ≫ (T ◁ f) = atPt T (f.app _ j) := by
  ext m p
  · rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (const_comp (X := T) j f) m) p

lemma pt_snd (j : Vertex J) (f : J ⟶ C) :
    atPt T j ≫ snd _ _ ≫ f = SSet.const (f.app _ j) := by
  rw [← Category.assoc]
  exact const_comp _ _

lemma pt_pre (i : U ⟶ T) (j : Vertex J) :
    atPt U j ≫ (i ▷ J) = i ≫ atPt T j := by
  ext m x
  · rfl
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_const i j) m) x).symm

lemma over.restrict {w : T ⊗ J ⟶ Arr C} {f : J ⟶ C} {z : Vertex C}
    (hw : over f z w) (i : K ⟶ J) : over (i ≫ f) z ((T ◁ i) ≫ w) := by
  constructor
  · rw [Category.assoc,hw.1,← Category.assoc]; rfl
  · rw [Category.assoc,hw.2,comp_const]
end Families


namespace Families
open Attach

lemma pt_edge (f : Δ[1] ⟶ J) (i : Fin 2) :
    f.app _ (pt i) = J.δ i.rev (SSet.yonedaEquiv f) := by
  obtain ⟨a,rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  rw [Equiv.apply_symm_apply]
  fin_cases i
  · exact named_src a
  · exact named_tgt a

lemma extend_arm {f : J ⟶ C} {z : Vertex C} {j : Vertex K}
    (r : K ⟶ J) (h : AtPoint (r ≫ f) z j)
    (i : U ⟶ T) [Mono i] (w : U ⊗ J ⟶ Arr C) (d : T ⟶ Arr C)
    (hw : over f z w) (s : d ≫ src C = SSet.const (f.app _ (r.app _ j)))
    (t : d ≫ tgt C = SSet.const z) (l : atPt U (r.app _ j) ≫ w = i ≫ d) :
    ∃ v : T ⊗ K ⟶ Arr C, over (r ≫ f) z v ∧ (i ▷ K) ≫ v = (U ◁ r) ≫ w ∧
      atPt T j ≫ v = d := by
  apply h i _ d (hw.restrict r) s t
  rw [← Category.assoc,pt_map,l]

lemma span_point [C.Quasicategory] (f : span ⟶ C) (z : Vertex C)
    (h : Orthogonal (f.app _ secondLeg) z) : AtPoint f z hub := by
  intro U T i _ w d hw s t l
  let a := horn₂₀.ι₀₁.{u}
  let b := horn₂₀.ι₀₂.{u}
  have ea : a.app _ (pt 1) = hub := pt_edge a 1
  have eb : b.app _ (pt 0) = a.app _ (pt 0) := by
    rw [pt_edge,pt_edge]; exact common.symm
  obtain ⟨v,hv,iv,pv⟩ := extend_arm a (interval _ z 1 (by intro q; contradiction))
    i w d hw (by rw [ea,s]) t (by rw [ea,l])
  let y := atPt T (pt 0) ≫ v
  have hb : AtPoint (b ≫ f) z (pt 0) := by
    apply interval
    intro _
    rw [SSet.yonedaEquiv_comp]; exact h
  obtain ⟨u,hu,iu,pu⟩ := extend_arm b hb i w y hw
    (by unfold y; rw [Category.assoc,hv.1,pt_snd,eb]; rfl)
    (by unfold y; rw [Category.assoc,hv.2,comp_const])
    (by unfold y; rw [← Category.assoc,← pt_pre,Category.assoc,iv,← Category.assoc,pt_map,eb])
  let q := horn₂₀.isPushout.{u}.map (tensorLeft T)
  have k : T ◁ stdSimplex.δ (1 : Fin 2) ≫ v = T ◁ stdSimplex.δ (1 : Fin 2) ≫ u := by
    rw [stdSimplex.δ_one_eq_const]
    change (fst _ _ ≫ atPt T (pt 0)) ≫ v = (fst _ _ ≫ atPt T (pt 0)) ≫ u
    rw [Category.assoc,Category.assoc,pu]
  let g := q.desc _ _ k
  have ga : (T ◁ a) ≫ g = v := q.inl_desc _ _ _
  have gb : (T ◁ b) ≫ g = u := q.inr_desc _ _ _
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · apply q.hom_ext
    · change (T ◁ a) ≫ _ = (T ◁ a) ≫ _
      rw [← Category.assoc,ga,hv.1,← Category.assoc]; rfl
    · change (T ◁ b) ≫ _ = (T ◁ b) ≫ _
      rw [← Category.assoc,gb,hu.1,← Category.assoc]; rfl
  · apply q.hom_ext
    · change (T ◁ a) ≫ _ = _
      rw [← Category.assoc,ga,hv.2,comp_const]
    · change (T ◁ b) ≫ _ = _
      rw [← Category.assoc,gb,hu.2,comp_const]
  · apply (horn₂₀.isPushout.map (tensorLeft U)).hom_ext
    · change ((i ▷ Δ[1]) ≫ (T ◁ a)) ≫ g = _
      rw [Category.assoc,ga,iv]; rfl
    · change ((i ▷ Δ[1]) ≫ (T ◁ b)) ≫ g = _
      rw [Category.assoc,gb,iu]; rfl
  · rw [← ea,← pt_map,Category.assoc,ga,pv]
open Wedge
variable {I : Type u} {p : Vertex J}

lemma base_value (x : Vertex J) (m : SimplexCategoryᵒᵖ) (t : T.obj m) :
    (SSet.const (X := T) x).app m t = Wedge.base x m := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (comp_const (toUnit T) x) m) t
  exact e.symm

lemma center_value (m : SimplexCategoryᵒᵖ) (t : T.obj m) :
    (SSet.const (X := T) (center I p)).app m t =
      Quot.mk (Identify I p m) (Sum.inl PUnit.unit) := rfl

lemma wedge_glue (d : T ⟶ C) (v : I → (T ⊗ J ⟶ C))
    (h : ∀ i, atPt T p ≫ v i = d) :
    ∃ g : T ⊗ shape I p ⟶ C, atPt T (center I p) ≫ g = d ∧
      ∀ i, (T ◁ branch I p i) ≫ g = v i := by
  let val (m : SimplexCategoryᵒᵖ) (t : T.obj m) : (shape I p).obj m → C.obj m :=
    Quot.lift (fun a : Raw (J := J) I m =>
      Sum.elim (fun _ => d.app m t) (fun b => (v b.1).app m (t,b.2)) a) (by
        intro a b w
        cases w with
        | glue i =>
          change d.app m t = (v i).app m (t,Wedge.base p m)
          rw [← base_value p m t]
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) t).symm)
  let g : T ⊗ shape I p ⟶ C := {
    app m := ↾fun y => val m y.1 y.2
    naturality := by
      intro m n a
      ext x
      obtain ⟨t,y⟩ := x
      refine Quot.inductionOn y ?_
      rintro (_|⟨i,z⟩)
      · exact NatTrans.naturality_apply d a t
      · exact NatTrans.naturality_apply (v i) a ((t,z) : (T ⊗ J).obj m) }
  exact ⟨g,rfl,fun _ => rfl⟩

lemma wedge_ext {g h : T ⊗ shape I p ⟶ C}
    (hc : atPt T (center I p) ≫ g = atPt T (center I p) ≫ h)
    (hb : ∀ i, (T ◁ branch I p i) ≫ g = (T ◁ branch I p i) ≫ h) : g = h := by
  ext m x
  obtain ⟨t,y⟩ := x
  refine Quot.inductionOn y ?_
  rintro (_|⟨i,z⟩)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hc m) t
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (hb i) m) ((t,z) : (T ⊗ J).obj m)

lemma wedge_point (f : shape I p ⟶ C) (z : Vertex C)
    (h : ∀ i, AtPoint (branch I p i ≫ f) z p) : AtPoint f z (center I p) := by
  intro U T j _ w d hw s t l
  have aux (i : I) := extend_arm (branch I p i) (h i) j w d hw
    (by rw [at_base,s]) t (by rw [at_base,l])
  choose v hv vi vp using aux
  obtain ⟨g,gc,gb⟩ := wedge_glue d v vp
  refine ⟨g,⟨wedge_ext ?_ ?_,wedge_ext ?_ ?_⟩,wedge_ext ?_ ?_,gc⟩
  · rw [← Category.assoc,gc,s,pt_snd]
  · intro i
    rw [← Category.assoc,gb,(hv i).1,← Category.assoc]; rfl
  · rw [← Category.assoc,gc,t,comp_const]
  · intro i
    rw [← Category.assoc,gb,(hv i).2,comp_const]
  · rw [← Category.assoc,pt_pre,Category.assoc,gc,l]
  · intro i
    change ((j ▷ J) ≫ (T ◁ branch I p i)) ≫ g = _
    rw [Category.assoc,gb,vi]

theorem stage_stable {S : Set (Arrow C)} {x : Vertex C} {A B : I → Vertex C}
    {a : ∀ i, Edge (A i) (B i)} {b : ∀ i, Edge (A i) x}
    (ha : ∀ i, Iteration.Stable.{u,v} S (a i).edge)
    (hi : Small.{v} I) (d : Stage x a b) (c : Vertex (cocones d.f))
    (h : IsColimit d.f c) : Iteration.Stable.{u,v} S (d.unit c).edge := by
  intro Y _ F hf z hz
  obtain ⟨w,hw,hw'⟩ := hf _ (Wedge.small _ _) d.f c h
  change Orthogonal (F.app _ (Stages.leg d.f c (center I hub)).edge) z
  rw [leg_map F _ _ w hw]
  apply leg_orthogonal _ _ hw'
  apply wedge_point
  intro i
  apply span_point
  change Orthogonal (F.app _ (d.f.app _ ((branch I hub i).app _ secondLeg))) z
  rw [d.right]
  exact ha i Y F hf z hz

end Families

namespace Families

abbrev zero (n : ℕ) : Vertex (Δ[n] : SSet.{u}) := stdSimplex.obj₀Equiv.symm 0

lemma simplex_point [C.Quasicategory] (x z : Vertex C) (n : ℕ) :
    AtPoint (SSet.const x) z (zero n) := by
  intro U T i _ w d hw s t l
  have := mappingKan x z
  have sw : w ≫ src C = SSet.const x := hw.1.trans (comp_const _ _)
  have sd : d ≫ src C = SSet.const x := by simpa using s
  let r := restrictTo w sw hw.2
  let b := restrictTo d sd t
  have e : atPt U (zero n) ≫ r = i ≫ b := by
    apply mapExt
    rw [Category.assoc,Category.assoc]; exact l
  obtain ⟨v,hv,hh⟩ := MotMappingColimits.fillProduct i _ (MotMappingEnriched.Contraction.simplex n)
    r (fst _ _ ≫ b) (by
      change (fst _ _ ≫ atPt U (zero n)) ≫ r = _
      rw [Category.assoc,e]; rfl)
  refine ⟨v ≫ forgetEndpoints _ _,⟨by rw [(MappingUniversal.mem v).1,comp_const],
    (MappingUniversal.mem v).2⟩,by rw [← Category.assoc,hv]; rfl,?_⟩
  let j := atPt T (zero 0)
  have eq : j ≫ T ◁ (SSet.const (X := Δ[0]) (zero n)) = atPt T (zero n) :=
    (pt_map ..).trans (by simp)
  rw [← eq,Category.assoc,← Category.assoc (T ◁ _),hh]
  rfl

variable (n : ℕ)
abbrev footMap : Δ[n] ⟶ (cylinder.{u} n : SSet) :=
  atPt Δ[n] (MotKan.hornPoint 0) ≫ Subcomplex.unionProd.ι₁ (boundary n) (horn 1 0)

abbrev side : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ (cylinder n : SSet) :=
  Subcomplex.unionProd.ι₂ _ _

abbrev corner : Vertex (cylinder.{u} n : SSet) := (footMap n).app _ (zero n)

lemma foot_ι : footMap.{u} n ≫ (cylinder n).ι = atPt _ (pt 0) := by
  unfold footMap cylinder
  rw [Category.assoc,Subcomplex.unionProd.ι₁_ι]; rfl

lemma side_ι : side.{u} n ≫ (cylinder n).ι = ∂Δ[n].ι ▷ Δ[1] :=
  Subcomplex.unionProd.ι₂_ι _ _

lemma foot_proj : footMap.{u} n ≫ proj n = SSet.const (pt 0) := by
  rw [proj,← Category.assoc,foot_ι]; rfl

lemma side_proj : side.{u} n ≫ proj n = snd _ _ := by
  rw [proj,← Category.assoc,side_ι]; rfl

lemma overlap : atPt (∂Δ[n] : SSet.{u}) (pt 0) ≫ side n = ∂Δ[n].ι ≫ footMap n := by
  apply (cancel_mono (cylinder n).ι).mp
  rw [Category.assoc,side_ι,pt_pre,Category.assoc,foot_ι]

lemma cylinder_pushout : IsPushout ∂Δ[n].ι (atPt (∂Δ[n] : SSet.{u}) (pt 0))
    (footMap n) (side n) := by
  let L := horn.{u} 1 0
  let q := Subcomplex.unionProd.isPushout (boundary n) L
  let e (Y : SSet.{u}) : Y ⊗ (L : SSet) ≅ Y :=
    ⟨fst _ _,atPt _ (MotKan.hornPoint 0),by
      ext m x
      · rfl
      · apply Subtype.ext
        exact (MotKan.horn_val 0 x.2).symm, rfl⟩
  exact q.of_iso' (e _).symm (e _).symm (Iso.refl _) (Iso.refl _) rfl rfl rfl rfl

lemma cylinder_point [C.Quasicategory] (f : Δ[1] ⟶ C) (z : Vertex C)
    (h : Orthogonal (SSet.yonedaEquiv f) z) :
    AtPoint (proj n ≫ f) z (corner n) := by
  intro U T i _ w d hw s t l
  have h₀ : AtPoint (footMap n ≫ proj n ≫ f) z (zero n) := by
    rw [← Category.assoc,foot_proj,const_comp]
    exact simplex_point _ _ _
  obtain ⟨v,hv,iv,pv⟩ := extend_arm (footMap n) h₀ i w d hw s t l
  have hs : v ≫ src C = SSet.const (f.app _ (pt 0)) := by
    rw [hv.1,← Category.assoc (footMap n),foot_proj,const_comp,comp_const]
  let A : SSet.{u} := ∂Δ[n]
  let j := (i ▷ A)
  let b := (T ◁ ∂Δ[n].ι) ≫ v
  let r : (U ⊗ A) ⊗ Δ[1] ⟶ Arr C := (α_ _ _ _).hom ≫ (U ◁ side n) ≫ w
  have hr : over f z r := by
    constructor
    · unfold r
      rw [Category.assoc,Category.assoc,hw.1]
      change (α_ U A Δ[1]).hom ≫ snd U (A ⊗ Δ[1]) ≫ side n ≫ proj n ≫ f = _
      rw [← Category.assoc (side n),side_proj]; rfl
    · unfold r
      rw [Category.assoc,Category.assoc,hw.2,comp_const,comp_const]
  have eq : atPt (U ⊗ A) (pt 0) ≫ r = j ≫ b := by
    unfold r b j
    change ((U ◁ (atPt A (pt 0) ≫ side n)) ≫ w) =
      (((U ◁ ∂Δ[n].ι) ≫ (i ▷ Δ[n])) ≫ v)
    rw [overlap,whiskerLeft_comp,Category.assoc,Category.assoc,iv]
  have : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    exact Prod.ext ((mono_iff_injective (i.app m)).mp inferInstance (congrArg Prod.fst e)) (congrArg (fun z : (T ⊗ A).obj m => z.2) e)
  obtain ⟨y,hy,iy,py⟩ := interval f z 0 (fun _ => h) j r b hr
    (by unfold b; rw [Category.assoc,hs,comp_const])
    (by unfold b; rw [Category.assoc,hv.2,comp_const]) eq
  let q := (cylinder_pushout n).map (tensorLeft T)
  have k : (T ◁ ∂Δ[n].ι) ≫ v =
      T ◁ atPt A (pt 0) ≫ (α_ T A Δ[1]).inv ≫ y := py.symm
  let g := q.desc _ _ k
  have ga : (T ◁ footMap n) ≫ g = v := q.inl_desc _ _ _
  have gb : (T ◁ side n) ≫ g = (α_ T A Δ[1]).inv ≫ y := q.inr_desc _ _ _
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · apply q.hom_ext
    · change (T ◁ footMap n) ≫ _ = (T ◁ footMap n) ≫ _
      rw [← Category.assoc,ga,hv.1,← Category.assoc]; rfl
    · change (T ◁ side n) ≫ _ = (T ◁ side n) ≫ _
      rw [← Category.assoc,gb,Category.assoc,hy.1]
      change _ = snd _ _ ≫ side n ≫ proj n ≫ f
      rw [← Category.assoc (side n),side_proj]; rfl
  · apply q.hom_ext
    · change (T ◁ footMap n) ≫ _ = _
      rw [← Category.assoc,ga,hv.2,comp_const]
    · change (T ◁ side n) ≫ _ = _
      rw [← Category.assoc,gb,Category.assoc,hy.2,comp_const,comp_const]
  · apply ((cylinder_pushout n).map (tensorLeft U)).hom_ext
    · change ((i ▷ Δ[n]) ≫ (T ◁ footMap n)) ≫ g = _
      rw [Category.assoc,ga,iv]; rfl
    · change ((i ▷ (A ⊗ Δ[1])) ≫ (T ◁ side n)) ≫ g = _
      rw [Category.assoc,gb,← Category.assoc]
      change ((α_ U A Δ[1]).inv ≫ j ▷ Δ[1]) ≫ y = _
      rw [Category.assoc,iy]; unfold r; rw [Iso.inv_hom_id_assoc]; rfl
  · unfold corner
    rw [← pt_map,Category.assoc,ga,pv]


lemma corner_proj : (proj n).app _ (corner n) = pt 0 := by
  change (footMap n ≫ proj n).app _ (zero n) = _
  rw [foot_proj]; simp

lemma corner_value (a : Arrow C) : (diagram a n).app _ (corner n) = C.δ 1 a := by
  change (SSet.yonedaEquiv.symm a).app _ ((proj n).app _ (corner n)) = _
  rw [corner_proj]
  exact named_src a

lemma contract_at (a : Arrow C) :
    (MappingCore.evaluate C (corner n)).app _ (contraction a n).edge = a := by
  change (MappingCore.evaluate C (corner n)).app _
    ((Pointwise.flip _ C 1).symm (proj n ≫ curry (expand 1 ≫ SSet.yonedaEquiv.symm a))) = _
  rw [eval_flip,← const_comp,← Category.assoc,const_comp,corner_proj,
    uncurry_natural_left,uncurry_curry,← Category.assoc,← Category.assoc]
  let g : Δ[1] ⟶ Δ[1] := (ρ_ _).inv ≫ Δ[1] ◁ (SSet.const (X := 𝟙_ SSet) (pt 0)) ≫ expand 1
  have hg : g = 𝟙 _ := by
    ext m x
    apply stdSimplex.ext
    intro i
    change (if stdSimplex.asOrderHom x i = 0 then (0 : Fin 2) else Fin.last 1) =
      stdSimplex.asOrderHom x i
    exact (show ∀ b : Fin 2, (if b = 0 then (0 : Fin 2) else Fin.last 1) = b by decide) _
  change SSet.yonedaEquiv (g ≫ SSet.yonedaEquiv.symm a) = a
  rw [hg,Category.id_comp,Equiv.apply_symm_apply]

def initialLeg {a : Arrow C} (b : Cell a n) : Edge (C.δ 1 a) (apex _ b.cone) :=
  Attach.fromVertex _ b.cone _ _ (corner_value n a)

lemma cell_triangle [C.Quasicategory] {a : Arrow C} (b : Cell a n) :
    Nonempty (Edge.CompStruct (initialLeg n b) b.arrow (Edge.mk' a)) := by
  have := MotMappingCore.exponentials.2 (cylinder n : SSet) C
  let f := diagram a n
  let g := MappingCore.evaluate C (corner n)
  obtain ⟨⟨t,l,r,d⟩⟩ := triangle (coneEdge f b.cone) (b.arrow.map (diagonal _ C))
    (contraction a n) b.induces
  refine ⟨Edge.CompStruct.mk (g.app (Opposite.op ⦋2⦌) t) ?_ ?_ ?_⟩
  · rw [SimplicialObject.δ,← NatTrans.naturality_apply]
    refine (congrArg (g.app (Opposite.op ⦋1⦌)) l).trans ?_
    exact (leg_eq f b.cone (corner n)).symm
  · rw [SimplicialObject.δ,← NatTrans.naturality_apply]
    refine (congrArg (g.app (Opposite.op ⦋1⦌)) r).trans ?_
    change (diagonal _ C ≫ MappingCore.evaluate C (corner n)).app _ b.arrow.edge = _
    rw [diag_eval]; rfl
  · rw [SimplicialObject.δ,← NatTrans.naturality_apply]
    exact (congrArg (g.app (Opposite.op ⦋1⦌)) d).trans (contract_at n a)

lemma first_stable [C.Quasicategory] {S : Set (Arrow C)} {a : Arrow C}
    (ha : a ∈ S) (b : Cell a n) : Iteration.Stable.{u,v} S (initialLeg n b).edge := by
  intro Y _ F hf z hz
  obtain ⟨w,hw,hw'⟩ := hf _ (by infer_instance) (diagram a n) b.cone b.colim
  change Orthogonal (F.app _ (Stages.leg _ b.cone (corner n)).edge) z
  rw [leg_map F _ _ w hw]
  apply leg_orthogonal _ _ hw'
  rw [diagram,Category.assoc]
  apply cylinder_point
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  exact hz a ha
end Families


namespace Param
open MotMappingCopowers
variable {x y z : Vertex C} {D : SSet.{u}}
def asEdge (a : T ⟶ mappingSpace x y) : Edge (obj T x) (obj T y) :=
  Edge.mk ((Pointwise.flip T C 1).symm (a ≫ forgetEndpoints _ _))
    ((atEnd_iff _ 1 _).mpr (MappingUniversal.mem a).1)
    ((atEnd_iff _ 0 _).mpr (MappingUniversal.mem a).2)

def cls (a : T ⟶ mappingSpace x y) : Hom T x y := homMk (asEdge a)

lemma cls_surj [C.Quasicategory] :
    Function.Surjective (cls (T := T) (x := x) (y := y)) := by
  intro f
  obtain ⟨e,rfl⟩ := representative f
  let a := Pointwise.flip T C 1 e.edge
  have h : (Pointwise.flip T C 1).symm a = e.edge := Equiv.symm_apply_apply _ _
  have s := (atEnd_iff a 1 x).mp (by rw [h]; exact e.src_eq)
  have t := (atEnd_iff a 0 y).mp (by rw [h]; exact e.tgt_eq)
  refine ⟨restrictTo a s t,congrArg homMk ?_⟩
  ext
  exact h

lemma compose_cls (a : T ⟶ mappingSpace x y) (b : T ⟶ mappingSpace y z)
    (c : T ⟶ mappingSpace x z) (t : T ⟶ Tri C)
    (l : t ≫ edgeRestriction C 2 = a ≫ forgetEndpoints _ _)
    (r : t ≫ edgeRestriction C 0 = b ≫ forgetEndpoints _ _)
    (d : t ≫ edgeRestriction C 1 = c ≫ forgetEndpoints _ _) :
    cls a ≫ cls b = cls c := by
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk ((Pointwise.flip T C 2).symm t) ?_ ?_ ?_
  · rw [face_flip,l]; rfl
  · rw [face_flip,r]; rfl
  · rw [face_flip,d]; rfl

def idMap (T : SSet.{u}) (x : Vertex C) : T ⟶ mappingSpace x x :=
  restrictTo (curry (SSet.const x))
    (by rw [src,← end_uncurry,uncurry_curry,comp_const])
    (by rw [tgt,← end_uncurry,uncurry_curry,comp_const])

lemma cls_id (T : SSet.{u}) (x : Vertex C) : cls (idMap T x) = 𝟙 _ := by
  have h : asEdge (idMap T x) = Edge.id _ := by
    ext
    change (Pointwise.flip T C 1).symm (curry (SSet.const x)) =
      (Mapping T C).σ 0 (obj T x)
    rw [Equiv.symm_apply_eq,flip_def,← stdSimplex.σ_comp_yonedaEquiv_symm,
      yonedaEquiv_symm_zero,comp_const,obj,← const_comp,diagonal,
      uncurry_natural_left,uncurry_curry]
    apply congrArg curry
    rfl
  rw [cls,h,homMk_id]

lemma square_cls (v : T ⟶ Arr (Arr C)) (a b : T ⟶ mappingSpace x y)
    (l : v ≫ src _ = a ≫ forgetEndpoints _ _)
    (r : v ≫ tgt _ = b ≫ forgetEndpoints _ _)
    (s : v ≫ act (src C) = curry (SSet.const x))
    (t : v ≫ act (tgt C) = curry (SSet.const y)) : cls a = cls b := by
  let d := restrictTo (tri v 0 ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,bottom,l,(MappingUniversal.mem a).1] : _ = SSet.const x)
    (by rw [seam,(faceEnds _).2.1,top,r,(MappingUniversal.mem b).2] : _ = SSet.const y)
  have p := compose_cls a (idMap T y) d (tri v 0) ((bottom v).trans l)
    ((right v).trans t) rfl
  have q := compose_cls (idMap T x) b d (tri v 1) ((left v).trans s)
    ((top v).trans r) (seam v).symm
  rw [cls_id,Category.comp_id] at p
  rw [cls_id,Category.id_comp] at q
  exact p.trans q.symm

lemma cls_of_rel {a b : T ⟶ mappingSpace x y} (h : Rel a b) : cls a = cls b := by
  induction h with
  | refl => rfl
  | symm _ _ _ e => exact e.symm
  | trans _ _ _ _ _ e d => exact e.trans d
  | rel a b h =>
    obtain ⟨w,l,r⟩ := h
    let v := curry ((β_ Δ[1] T).hom ≫ w ≫ forgetEndpoints x y)
    apply square_cls v
    · rw [src,← end_uncurry,uncurry_curry,← Category.assoc]
      change ι₀ ≫ w ≫ _ = _
      rw [← Category.assoc,l]
    · rw [tgt,← end_uncurry,uncurry_curry,← Category.assoc]
      change ι₁ ≫ w ≫ _ = _
      rw [← Category.assoc,r]
    · apply uncurry_injective
      rw [act,uncurry_natural_right,uncurry_curry]
      rw [uncurry_curry,Category.assoc,(MappingUniversal.mem w).1,comp_const]
    · apply uncurry_injective
      rw [act,uncurry_natural_right,uncurry_curry]
      rw [uncurry_curry,Category.assoc,(MappingUniversal.mem w).2,comp_const]

lemma rel_of_cls [C.Quasicategory] {a b : T ⟶ mappingSpace x y} (h : cls a = cls b) :
    Rel a b := by
  have q : homMk (asEdge a) ≫ homMk (asEdge (idMap T y)) = homMk (asEdge b) := by
    change cls a ≫ cls (idMap T y) = cls b
    rw [cls_id,Category.comp_id,h]
  obtain ⟨⟨t,l,r,d⟩⟩ := triangle _ _ _ q
  let u := Pointwise.flip T C 2 t
  have face (j : Fin 3) {x y : Vertex C} (a : T ⟶ mappingSpace x y)
      (w : (Mapping T C).δ j t = (asEdge a).edge) :
      u ≫ edgeRestriction C j = a ≫ forgetEndpoints x y := by
    apply (Pointwise.flip T C 1).symm.injective
    rw [← face_flip,show (Pointwise.flip T C 2).symm u = t from Equiv.symm_apply_apply _ _]
    exact w
  let e := b ≫ forgetEndpoints x y
  obtain ⟨v,p,k⟩ := Square.glue u (deg 0 e)
    ((face 1 b d).trans (degId 0 e 1 (.inr rfl)).symm)
  have s : v ≫ act (src C) = curry (SSet.const x) := by
    rw [← left,k,degConst 0 e e x 2 (MappingUniversal.mem b).1 (.inl ⟨rfl,rfl⟩)]
    apply uncurry_injective
    rw [act,uncurry_natural_right,comp_const,uncurry_curry]
  have t' : v ≫ act (tgt C) = curry (SSet.const y) := by
    rw [← right,p,face 0 _ r]
    rfl
  let H := restrictTo (uncurry v)
    (by rw [← uncurry_natural_right,s,uncurry_curry] : _ = SSet.const x)
    (by rw [← uncurry_natural_right,t',uncurry_curry] : _ = SSet.const y)
  refine .rel _ _ ⟨(β_ T Δ[1]).hom ≫ H,mapExt ?_,mapExt ?_⟩
  · rw [← Category.assoc,Category.assoc]
    change MappingCore.atEnd 0 T ≫ uncurry v = _
    rw [end_uncurry,← bottom,p,face 2 _ l]
  · rw [← Category.assoc,Category.assoc]
    change MappingCore.atEnd 1 T ≫ uncurry v = _
    rw [end_uncurry,← top,k,degId 0 e 0 (.inl rfl)]

variable {w z' : Vertex D}

/-- The arbitrary parameter T is essential here. Testing just at a point
would only detect the induced map on components. -/
lemma weak_iff [C.Quasicategory] [D.Quasicategory]
    (f : mappingSpace x y ⟶ mappingSpace w z')
    (g : ∀ T : SSet.{u}, Hom T x y → Hom T w z')
    (hg : ∀ T (a : T ⟶ mappingSpace x y), cls (a ≫ f) = g T (cls a)) :
    Mot.WeakEquivalence f ↔ ∀ T, Function.Bijective (g T) := by
  have := mappingKan x y
  have := mappingKan w z'
  constructor
  · intro h T
    constructor
    · intro a b
      obtain ⟨u,rfl⟩ := cls_surj a
      obtain ⟨v,rfl⟩ := cls_surj b
      rw [← hg,← hg]
      exact fun e => cls_of_rel (MotMappingCopowers.detect f h (rel_of_cls e))
    · intro b
      obtain ⟨v,rfl⟩ := cls_surj b
      obtain ⟨u,k⟩ := onto f h v
      exact ⟨cls u, (hg T u).symm.trans (cls_of_rel (.rel _ _ k)).symm⟩
  · intro h
    obtain ⟨b,k⟩ := (h _).2 (cls (𝟙 (mappingSpace w z')))
    obtain ⟨p,rfl⟩ := cls_surj b
    rw [← hg] at k
    have r := rel_of_cls k
    refine isoOfInverse f p (rel_of_cls ((h _).1 ?_)) r
    rw [← hg,← hg,Category.assoc,Category.id_comp]
    simpa using cls_of_rel (preRel f r)

lemma flip_diag (a : Arrow C) (T : SSet.{u}) :
    Pointwise.flip T C 1 ((diagonal T C).app _ a) =
      SSet.const (Named (SSet.yonedaEquiv.symm a)) := by
  rw [flip_def,← SSet.yonedaEquiv_symm_comp,diagonal,← curry_natural_left,uncurry_curry,
    constName,name,← curry_natural_left]
  rfl

def test (e : Edge x y) (z : Vertex C) (T : SSet.{u}) : Hom T y z → Hom T x z :=
  fun d => homMk (e.map (diagonal T C)) ≫ d

lemma restriction_iff [C.Quasicategory] (a : Arrow C)
    (p : mappingSpace (C.δ 0 a) z ⟶ mappingSpace (C.δ 1 a) z) (h : Restriction a z p) :
    Mot.WeakEquivalence p ↔ ∀ T, Function.Bijective (test (Edge.mk' a) z T) := by
  apply weak_iff
  intro U b
  obtain ⟨t,l,r,d⟩ := h
  symm
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk ((Pointwise.flip U C 2).symm (b ≫ t)) ?_ ?_ ?_
  · rw [face_flip,Category.assoc,l,comp_const,← flip_diag,Equiv.symm_apply_apply]
    rfl
  · rw [face_flip,Category.assoc,r]; rfl
  · rw [face_flip,Category.assoc,d,← Category.assoc]; rfl

lemma orth_iff [C.Quasicategory] (e : Edge x y) (z : Vertex C) :
    Orthogonal e.edge z ↔ ∀ T, Function.Bijective (test e z T) := by
  obtain ⟨a,s,t⟩ := e
  subst x y
  constructor
  · rintro ⟨p,h,w⟩
    exact (restriction_iff a p h).mp w
  · intro h
    obtain ⟨p,hp⟩ := restriction_exists a z
    exact ⟨p,hp,(restriction_iff a p hp).mpr h⟩

lemma test_comp {w : Vertex C} {e : Edge x y} {f : Edge y w} {g : Edge x w}
    (h : Edge.CompStruct e f g) (z : Vertex C) (T : SSet.{u}) :
    test g z T = test e z T ∘ test f z T := by
  funext d
  simp only [test,Function.comp_apply,← Category.assoc,homMk_comp_homMk (h.map (diagonal T C))]

lemma cancel [C.Quasicategory] {w : Vertex C} {e : Edge x y} {f : Edge y w} {g : Edge x w}
    (h : Edge.CompStruct e f g) (he : Orthogonal e.edge z) (hg : Orthogonal g.edge z) :
    Orthogonal f.edge z := by
  apply (orth_iff f z).mpr
  intro T
  have a := (orth_iff e z).mp he T
  have b := (orth_iff g z).mp hg T
  rw [test_comp h] at b
  refine ⟨Function.Injective.of_comp b.1,fun t => ?_⟩
  obtain ⟨u,hu⟩ := b.2 (test e z T t)
  exact ⟨u,a.1 hu⟩

lemma comp [C.Quasicategory] {w : Vertex C} {e : Edge x y} {f : Edge y w} {g : Edge x w}
    (h : Edge.CompStruct e f g) (he : Orthogonal e.edge z) (hf : Orthogonal f.edge z) :
    Orthogonal g.edge z := by
  apply (orth_iff g z).mpr
  intro T
  rw [test_comp h]
  exact ((orth_iff e z).mp he T).comp ((orth_iff f z).mp hf T)

end Param
namespace Iteration
open Families
variable {S : Set (Arrow C)} {x y w : Vertex C} {e : Edge x y} {f : Edge y w} {g : Edge x w}

lemma Stable.cancel (h : Edge.CompStruct e f g)
    (he : Stable.{u,v} S e.edge) (hg : Stable.{u,v} S g.edge) : Stable.{u,v} S f.edge :=
  fun Y _ F hf z hz => Param.cancel (h.map F) (he Y F hf z hz) (hg Y F hf z hz)

lemma Stable.comp (h : Edge.CompStruct e f g)
    (he : Stable.{u,v} S e.edge) (hg : Stable.{u,v} S f.edge) : Stable.{u,v} S g.edge :=
  fun Y _ F hf z hz => Param.comp (h.map F) (he Y F hf z hz) (hg Y F hf z hz)

lemma cell_stable [C.Quasicategory] {a : Arrow C} {n : ℕ} (ha : a ∈ S)
    (b : Cell a n) : Stable.{u,v} S b.arrow.edge := by
  obtain ⟨h⟩ := cell_triangle n b
  exact Stable.cancel h (first_stable n ha b) (fun _ _ _ _ _ hz => hz a ha)

set_option maxHeartbeats 800000 in
theorem successor [C.Quasicategory] (closure : Filtered.Expected.compactClosure.{u,v})
    (hc : HasSmallColimits.{u,v} C) {κ : Cardinal.{v}} (R : Rank S κ)
    (b : Family.Tests S) (x : Vertex C) :
    ∃ (y : Vertex C) (e : Edge x y), Family.Solves b e ∧ Stable.{u,v} S e.edge := by
  obtain ⟨r,d,c,_,h,k⟩ := Family.attach b closure hc R x
  exact ⟨_,d.unit c,k,stage_stable (a := fun i : Family.Index b x => (b i.1 i.2.1).arrow) (b := r)
    (fun i => cell_stable i.1.property (b i.1 i.2.1))
    (Family.small_index b closure hc R x) d c h⟩

end Iteration


namespace Chain
variable {κ : Cardinal.{v}}
abbrev Index (κ : Cardinal.{v}) := Set.Iio κ.ord

lemma bound (hr : κ.IsRegular) (A : Index κ → J.Subcomplex) (ha : Monotone A)
    (hk : Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ)
    (f : K ⟶ J) (hf : Subcomplex.range f ≤ ⨆ i, A i) :
    ∃ i, Subcomplex.range f ≤ A i := by
  have hx (x : K.N) : ∃ i, f.app _ x.simplex ∈ (A i).obj _ := by
    have h := hf _ (show f.app _ x.simplex ∈ (Subcomplex.range f).obj _ from ⟨_,rfl⟩)
    simpa only [Subfunctor.iSup_obj,Set.mem_iUnion] using h
  choose b hb using hx
  let t (x : K.N) := (b x).val
  have ht : (⨆ x, t x) < κ.ord :=
    Ordinal.lift_iSup_lt_of_lt_cof (by rw [← Ordinal.lift_cof,hr.cof_ord]; exact hk)
      (fun x => (b x).property)
  let i : Index κ := ⟨_,ht⟩
  have le (x : K.N) : b x ≤ i :=
    le_ciSup (show BddAbove (Set.range t) from ⟨κ.ord,by rintro _ ⟨y,rfl⟩; exact (b y).property.le⟩) x
  refine ⟨i,?_⟩
  rintro m _ ⟨x,rfl⟩
  obtain ⟨n,a,_,y,e⟩ := K.exists_nonDegenerate (n := m.unop.len) x
  change f.app _ x ∈ _
  rw [e,NatTrans.naturality_apply f a.op]
  exact (A i).map a.op (ha (le (SSet.N.mk _ y.property)) _ (hb _))

def Sized (A : J.Subcomplex) : Prop :=
  ∀ m, Small.{v} ((A : SSet).obj m)

lemma Sized.smallN {A : J.Subcomplex} (h : Sized.{u,v} A) : Small.{v} (A : SSet).N := by
  have : ∀ n : ℕ, Small.{v} ((A : SSet) _⦋n⦌) := fun _ => h _
  apply small_of_injective (f := fun x : (A : SSet).N =>
    (⟨x.dim,x.simplex⟩ : Σ n : ℕ, (A : SSet) _⦋n⦌))
  rintro ⟨@⟨n,a⟩,ha⟩ ⟨@⟨m,b⟩,hb⟩ e
  change (Sigma.mk n a : Σ n : ℕ, (A : SSet) _⦋n⦌) = ⟨m,b⟩ at e
  cases e
  rfl

lemma sized_sup {ι : Type*} [Small.{v} ι] (A : ι → J.Subcomplex)
    (h : ∀ i, Sized.{u,v} (A i)) : Sized.{u,v} (⨆ i, A i) := by
  intro m
  have : ∀ i, Small.{v} (((A i) : SSet).obj m) := fun i => h i m
  apply small_of_surjective (f := fun p : Σ i, ((A i) : SSet).obj m =>
    (Subcomplex.homOfLE (le_iSup A p.1)).app _ p.2)
  rintro ⟨x,hx⟩
  simp only [Subfunctor.iSup_obj,Set.mem_iUnion] at hx
  obtain ⟨i,hi⟩ := hx
  exact ⟨⟨i,⟨x,hi⟩⟩,rfl⟩

abbrev Part (J : SSet.{u}) := {A : J.Subcomplex // Sized.{u,v} A}

def build (g : Part.{u,v} J → Part.{u,v} J) (i : Index κ) : Part.{u,v} J :=
  ⟨⨆ j : Set.Iio i, (g (build g j.val)).val,
    sized_sup _ (fun j => (g (build g j.val)).property)⟩
termination_by i.val
decreasing_by all_goals exact j.property

lemma next_le (g : Part.{u,v} J → Part.{u,v} J) {i j : Index κ} (h : i < j) :
    (g (build g i)).val ≤ (build g j).val := by
  conv_rhs => rw [build]
  exact le_iSup (fun k : Set.Iio j => (g (build g k.val)).val) ⟨i,h⟩

/-- Every diagram of rank below κ lands in a small part whose enlargement
is still contained in the union. The ordinal index is external to J. -/
lemma hull (hr : κ.IsRegular) (g : Part.{u,v} J → Part.{u,v} J)
    (hg : ∀ p, p.val ≤ (g p).val) :
    ∃ B : Part.{u,v} J, ∀ (K : SSet.{u}),
      Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ →
      ∀ f : K ⟶ (B.val : SSet), ∃ A : Part.{u,v} J,
      Subcomplex.range (f ≫ B.val.ι) ≤ A.val ∧ (g A).val ≤ B.val := by
  let A (i : Index κ) := (build g i).val
  have ha : Monotone A := by
    intro i j h
    rcases h.eq_or_lt with rfl|l
    · exact le_rfl
    · exact (hg _).trans (next_le g l)
  let B : Part.{u,v} J := ⟨⨆ i, A i,sized_sup A (fun i => (build g i).property)⟩
  refine ⟨B,fun K hk f => ?_⟩
  obtain ⟨i,hi⟩ := bound hr A ha hk (f ≫ B.val.ι) (by
    rintro m _ ⟨x,rfl⟩
    exact (f.app _ x).property)
  let j : Index κ := ⟨Order.succ i.val,(Cardinal.isSuccLimit_ord hr.1).succ_lt i.property⟩
  exact ⟨build g i,hi,(next_le g (show i < j from Order.lt_succ i.val)).trans (le_iSup A j)⟩

lemma cocone (f : K ⟶ J) (a : K ⟶ Arr J) (x : Vertex J)
    (s : a ≫ src J = f) (t : a ≫ tgt J = SSet.const x) :
    Nonempty (Vertex (cocones f)) := by
  let e := (Pointwise.flip K J 1).symm a
  have hs : (Mapping K J).δ 1 e = Named f := by
    apply (Pointwise.flip K J 0).injective
    rw [Param.flip_zero,← s]
    unfold e
    rw [flip_ends,Category.assoc]
    rfl
  have ht : (Mapping K J).δ 0 e = (diagonal K J).app _ x :=
    (Param.atEnd_iff a 0 x).mpr t
  let b := Named (SSet.yonedaEquiv.symm e)
  have l : SSet.const (X := 𝟙_ SSet) b ≫ src _ = SSet.const x ≫ fixedDiagram f := by
    rw [const_comp,show (src _).app _ b = _ from named_src e,hs,fixedDiagram,← constName J f,comp_const]
  have r : SSet.const (X := 𝟙_ SSet) b ≫ tgt _ = SSet.const x ≫ diagonal K J := by
    rw [const_comp,show (tgt _).app _ b = _ from named_tgt e,ht,const_comp]
  exact ⟨(pack _ _ l r).app _ PUnit.unit⟩

structure Covers (A B : Part.{u,v} J) : Prop where
  le : A.val ≤ B.val
  cone : ∃ (a : (A.val : SSet) ⟶ Arr (B.val : SSet)) (x : Vertex (B.val : SSet)),
    a ≫ src _ = Subcomplex.homOfLE le ∧ a ≫ tgt _ = SSet.const x
  fill : ∀ (n : ℕ) (i : Fin (n+3)), 0 < i → i < Fin.last (n+2) →
    ∀ f : (Λ[n+2,i] : SSet) ⟶ (A.val : SSet),
    ∃ d : Δ[n+2] ⟶ (B.val : SSet), f ≫ A.val.ι = Λ[n+2,i].ι ≫ d ≫ B.val.ι

def Closed (κ : Cardinal.{v}) (g : Part.{u,v} J → Part.{u,v} J) (B : Part.{u,v} J) :=
  ∀ (K : SSet.{u}), Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ →
  ∀ f : K ⟶ (B.val : SSet), ∃ A : Part.{u,v} J,
    Subcomplex.range (f ≫ B.val.ι) ≤ A.val ∧ (g A).val ≤ B.val

lemma tiny (hr : κ.IsRegular) (K : SSet.{u}) [K.Finite] :
    Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ := by
  apply lt_of_lt_of_le _ (Cardinal.lift_le.mpr hr.1)
  rw [Cardinal.lift_aleph0,← Cardinal.lift_aleph0.{v,u}]
  exact Cardinal.lift_lt.mpr Cardinal.mk_lt_aleph0

lemma filtered (hr : κ.IsRegular) (g : Part.{u,v} J → Part.{u,v} J)
    (hg : ∀ p, Covers p (g p)) (B : Part.{u,v} J) (h : Closed κ g B) :
    FilteredAt κ (B.val : SSet) := by
  constructor
  · constructor
    intro n i f hi hj
    obtain ⟨A,hA,k⟩ := h _ (tiny hr _) f
    obtain ⟨d,hd⟩ := (hg A).fill n i hi hj (Subcomplex.lift _ hA)
    exact ⟨d ≫ Subcomplex.homOfLE k,(cancel_mono B.val.ι).mp hd⟩
  · intro K hk f
    obtain ⟨A,hA,k⟩ := h K hk f
    obtain ⟨a,x,s,t⟩ := (hg A).cone
    let j := Subcomplex.homOfLE k
    let u := Subcomplex.lift _ hA
    apply cocone f (u ≫ a ≫ act j) (j.app _ x)
    · rw [src,Category.assoc,ev,
        show a ≫ evalAt _ 1 0 = _ from s]
      apply (cancel_mono B.val.ι).mp
      rfl
    · rw [tgt,Category.assoc,ev,
        show a ≫ evalAt _ 1 1 = _ from t,const_comp,comp_const]

variable {S : Set (Arrow C)}
def Steps (b : Family.Tests S) (p : J ⟶ C) (A B : Part.{u,v} J) : Prop :=
  ∀ x : Vertex (A.val : SSet), ∃ (y z : Vertex (B.val : SSet)) (e : Edge y z),
    y.val = x.val ∧ Family.Solves b (e.map (B.val.ι ≫ p))

lemma solving (hr : κ.IsRegular) (g : Part.{u,v} J → Part.{u,v} J)
    (b : Family.Tests S) (p : J ⟶ C) (step : ∀ A, Steps b p A (g A))
    (B : Part.{u,v} J) (h : Closed κ g B) (i : Vertex (B.val : SSet)) :
    ∃ (k : Vertex (B.val : SSet)) (e : Edge i k), Family.Solves b (e.map (B.val.ι ≫ p)) := by
  obtain ⟨A,hA,k⟩ := h Δ[0] (tiny hr _) (SSet.yonedaEquiv.symm i)
  have hi : i.val ∈ A.val.obj _ := hA _ ⟨stdSimplex.objEquiv.symm (𝟙 _),by change ((SSet.yonedaEquiv (SSet.yonedaEquiv.symm i)) : Vertex (B.val : SSet)).val = _; rw [Equiv.apply_symm_apply]⟩
  obtain ⟨y,z,e,l,r⟩ := step A ⟨_,hi⟩
  let j := Subcomplex.homOfLE k
  have eq : j.app _ y = i := Subtype.ext l
  generalize i = i' at eq ⊢
  subst i'
  exact ⟨_,e.map j,r⟩

lemma root (hr : κ.IsRegular) (g : Part.{u,v} J → Part.{u,v} J)
    (o : Vertex J) (ho : ∀ A, o ∈ (g A).val.obj _)
    (B : Part.{u,v} J) (h : Closed κ g B) : o ∈ B.val.obj _ := by
  obtain ⟨A,_,k⟩ := h (∂Δ[0] : SSet) (tiny hr _) (by rw [boundary_zero]; exact Subcomplex.isInitialBot.to _)
  exact k _ (ho A)

def Moves (H : J ⊗ Δ[1] ⟶ J) (A B : Part.{u,v} J) : Prop :=
  Subcomplex.range (A.val.ι ▷ Δ[1] ≫ H) ≤ B.val

lemma moves (hr : κ.IsRegular) (g : Part.{u,v} J → Part.{u,v} J)
    (H : J ⊗ Δ[1] ⟶ J) (hm : ∀ A, Moves H A (g A))
    (B : Part.{u,v} J) (h : Closed κ g B) : Moves H B B := by
  rintro m _ ⟨⟨x,t⟩,rfl⟩
  obtain ⟨A,hA,k⟩ := h Δ[m.unop.len] (tiny hr _) (SSet.yonedaEquiv.symm x)
  have hx : x.val ∈ A.val.obj m := by
    apply hA m
    refine ⟨stdSimplex.objEquiv.symm (𝟙 _),?_⟩
    change ((SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) : (B.val : SSet).obj m).val = _
    rw [Equiv.apply_symm_apply]
  exact k _ (hm A _ ⟨(⟨x.val,hx⟩,t),rfl⟩)

/-- Sufficient geometric data for the transfinite construction. -/
theorem run (hr : κ.IsRegular) (hc : HasSmallColimits.{u,v} C)
    (b : Family.Tests S) (x : Vertex C) (p : J ⟶ C) (o : Vertex J) (hx : p.app _ o = x)
    (H : J ⊗ Δ[1] ⟶ J)
    (grow : ∀ A : Part.{u,v} J, ∃ B : Part.{u,v} J,
      Covers A B ∧ Steps b p A B ∧ o ∈ B.val.obj _ ∧ Moves H A B)
    (stable : ∀ B : Part.{u,v} J, Moves H B B → ∀ (ho : o ∈ B.val.obj _) c,
      IsColimit (B.val.ι ≫ p) c →
      Iteration.Stable.{u,v} S (Stages.leg (B.val.ι ≫ p) c ⟨o,ho⟩).edge) :
    Iteration.Run κ b x := by
  choose g cover step base move using grow
  obtain ⟨B,h⟩ := hull hr g (fun A => (cover A).le)
  have ho := root hr g o base B h
  obtain ⟨c,hc'⟩ := hc _ B.property.smallN (B.val.ι ≫ p)
  exact ⟨_,B.property.smallN,filtered hr g cover B h,_,c,⟨o,ho⟩,hx,hc',
    solving hr g b p step B h,stable B (moves hr g H move B h) ho c hc'⟩

end Chain

namespace Chain
lemma adjoin (A : Part.{u,v} J) {ι : Type*} [Small.{v} ι] {K : ι → SSet.{u}}
    (f : ∀ i, K i ⟶ J) (h : ∀ i m, Small.{v} ((K i).obj m)) :
    ∃ B : Part.{u,v} J, A.val ≤ B.val ∧ ∀ i, Subcomplex.range (f i) ≤ B.val := by
  let D : Option ι → J.Subcomplex := fun i => Option.elim i A.val (fun j => Subcomplex.range (f j))
  have hs (i) : Sized.{u,v} (D i) := by
    cases i with
    | none => exact A.property
    | some j =>
      intro m
      have := h j m
      apply small_of_surjective (f := (Subcomplex.toRange (f j)).app m)
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
  have : Small.{v} (Option ι) := ⟨Option (Shrink.{v} ι),⟨Equiv.optionCongr (equivShrink.{v} ι)⟩⟩
  exact ⟨⟨_,sized_sup.{u,v} D hs⟩,le_iSup D none,fun i => le_iSup D (some i)⟩

lemma one (A : Part.{u,v} J) (f : K ⟶ J) (h : ∀ m, Small.{v} (K.obj m)) :
    ∃ B : Part.{u,v} J, A.val ≤ B.val ∧ Subcomplex.range f ≤ B.val := by
  obtain ⟨B,l,r⟩ := adjoin A (K := fun _ : Unit => K) (fun _ => f) (fun _ => h)
  exact ⟨B,l,r ()⟩

abbrev Horns (A : Part.{u,v} J) :=
  Σ n : ℕ, Σ i : {i : Fin (n+3) // 0 < i ∧ i < Fin.last (n+2)},
    ((Λ[n+2,i.val] : SSet) ⟶ (A.val : SSet))

lemma horns [J.Quasicategory] (A : Part.{u,v} J) :
    ∃ B : Part.{u,v} J, A.val ≤ B.val ∧
    ∀ (n : ℕ) (i : Fin (n+3)), 0 < i → i < Fin.last (n+2) →
    ∀ f : (Λ[n+2,i] : SSet) ⟶ (A.val : SSet),
    ∃ d : Δ[n+2] ⟶ (B.val : SSet), f ≫ A.val.ι = Λ[n+2,i].ι ≫ d ≫ B.val.ι := by
  have : Small.{v} (Horns A) := by
    have := A.property
    unfold Sized at this
    have aux (n : ℕ) (i : Fin (n+3)) :
        Small.{v} ((Λ[n+2,i] : SSet) ⟶ (A.val : SSet)) := by
      apply small_of_injective.{v} (f := fun f : (Λ[n+2,i] : SSet) ⟶ (A.val : SSet) =>
        fun m => (f.app m : (Λ[n+2,i] : SSet).obj m → (A.val : SSet).obj m))
      intro a b e
      apply NatTrans.ext; funext m; ext x
      exact congrFun (congrFun e m) x
    unfold Horns
    infer_instance
  have d (i : Horns A) := Quasicategory.hornFilling' (i.2.2 ≫ A.val.ι) i.2.1.property.1 i.2.1.property.2
  choose f hf using d
  obtain ⟨B,l,r⟩ := adjoin A f (by intros; infer_instance)
  exact ⟨B,l,fun n i hi hj a => ⟨Subcomplex.lift _ (r ⟨n,⟨i,hi,hj⟩,a⟩),hf ⟨n,⟨i,hi,hj⟩,a⟩⟩⟩

variable {S : Set (Arrow C)}
lemma addSteps (A D : Part.{u,v} J) (b : Family.Tests S) (p : J ⟶ C)
    (step : ∀ x : Vertex J, ∃ (y : Vertex J) (e : Edge x y), Family.Solves b (e.map p)) :
    ∃ B : Part.{u,v} J, D.val ≤ B.val ∧ Steps b p A B := by
  have := A.property (Opposite.op ⦋0⦌)
  choose y e he using step
  let f (x : Vertex (A.val : SSet)) := SSet.yonedaEquiv.symm (e x.val).edge
  obtain ⟨B,l,r⟩ := adjoin D f (by intros; infer_instance)
  refine ⟨B,l,fun x => ?_⟩
  let a := SSet.yonedaEquiv (Subcomplex.lift _ (r x))
  have eq : a.val = (e x.val).edge := SSet.yonedaEquiv.apply_symm_apply _
  have sd : ((B.val : SSet).δ 1 a).val = x.val :=
    (congrArg (J.δ 1) eq).trans (e x.val).src_eq
  refine ⟨_,_,Edge.mk' a,sd,?_⟩
  have aux {s t : Vertex J} (d : Edge s t) (hd : Family.Solves b (d.map p))
      (c : Arrow J) (hc : c = d.edge) : Family.Solves b ((Edge.mk' c).map p) := by
    subst c
    rcases d with ⟨w,rfl,rfl⟩
    exact hd
  exact aux _ (he x.val) _ eq

theorem grow [J.Quasicategory] (A : Part.{u,v} J) (b : Family.Tests S) (p : J ⟶ C)
    (o : Vertex J) (H : J ⊗ Δ[1] ⟶ J)
    (step : ∀ x : Vertex J, ∃ (y : Vertex J) (e : Edge x y), Family.Solves b (e.map p))
    (cone : ∃ (a : (A.val : SSet) ⟶ Arr J) (x : Vertex J),
      a ≫ src _ = A.val.ι ∧ a ≫ tgt _ = SSet.const x) :
    ∃ B : Part.{u,v} J, Covers A B ∧ Steps b p A B ∧ o ∈ B.val.obj _ ∧ Moves H A B := by
  obtain ⟨a,x,s,t⟩ := cone
  have h := A.property
  unfold Sized at h
  obtain ⟨D,l,d⟩ := horns A
  obtain ⟨E,m,e⟩ := one D (A.val.ι ▷ Δ[1] ≫ H) (by
    intro n; change Small.{v} (((A.val : SSet).obj n) × (Δ[1] : SSet.{u}).obj n); infer_instance)
  obtain ⟨F,n,f⟩ := one E (uncurry a) (by
    intro n; change Small.{v} ((Δ[1] : SSet.{u}).obj n × ((A.val : SSet).obj n)); infer_instance)
  obtain ⟨G,q,g⟩ := adjoin F (fun i : Bool =>
    SSet.yonedaEquiv.symm (if i then x else o)) (by intros; infer_instance)
  obtain ⟨B,w,r⟩ := addSteps A G b p step
  have mem (i : Bool) : (if i then x else o) ∈ B.val.obj _ := by
    apply w _
    apply g i _
    exact ⟨stdSimplex.objEquiv.symm (𝟙 _),SSet.yonedaEquiv.apply_symm_apply _⟩
  have u := q.trans w
  have v := n.trans u
  have k := m.trans v
  refine ⟨B,⟨l.trans k,?_,?_⟩,r,mem false,e.trans v⟩
  · let a' := curry (Subcomplex.lift _ (f.trans u))
    have eq : a' ≫ act B.val.ι = a := by
      apply uncurry_injective
      rw [act,uncurry_natural_right]
      unfold a'
      rw [uncurry_curry,Subcomplex.lift_ι]
    refine ⟨a',⟨x,mem true⟩,?_,?_⟩
    · apply (cancel_mono B.val.ι).mp
      rw [src,← ev,eq]
      exact s
    · apply (cancel_mono B.val.ι).mp
      rw [tgt,← ev,eq,const_comp]
      exact t
  · intro n i hi hj a
    obtain ⟨z,hz⟩ := d n i hi hj a
    exact ⟨z ≫ Subcomplex.homOfLE k,hz⟩

end Chain

namespace Families

/-- In the arrow category, orthogonality gives relative lifting for the
source projection between the given arrow and the identity of the test object. -/
lemma local_src [C.Quasicategory] (a : Δ[1] ⟶ C) (z : Vertex C)
    (h : Orthogonal (SSet.yonedaEquiv a) z) :
    MotMappingPointwise.Border.Local (src C) (Named a) (Named (SSet.const z)) := by
  have aux {b c : Vertex (Arr C)} {x y : Vertex C} (l : (src C).app _ b = x)
      (r : (src C).app _ c = y) (t : Trivial (sideMap 0 l r)) :
      MotMappingPointwise.Border.Local (src C) b c := by
    subst x y
    intro T U q d s k u v w
    let p := sideMap 0 (b := b) (c := c) rfl rfl
    have : HasLiftingProperty U.ι p := t U.ι (show Mono U.ι from inferInstance)
    have sq : CommSq (restrictTo q s k) U.ι p (restrictTo d u v) := by
      constructor
      apply mapExt
      unfold p
      rw [Category.assoc,side_forget,← Category.assoc,Category.assoc U.ι]
      exact w
    refine ⟨sq.lift ≫ forgetEndpoints _ _,(MappingUniversal.mem sq.lift).1,
      (MappingUniversal.mem sq.lift).2,?_,?_⟩
    · rw [← Category.assoc,sq.fac_left]; rfl
    · rw [Category.assoc,src,← side_forget 0 (b := b) (c := c) rfl rfl,← Category.assoc]
      exact congrArg (· ≫ forgetEndpoints _ _) sq.fac_right
  simpa only [Equiv.symm_apply_apply] using
    aux (named_src (SSet.yonedaEquiv a)) (id_side z 0) (trivial_source _ _ h)

variable {S : Set (Arrow C)}

/-- The leg at the root of a contracted diagram inherits stability from
the tracks. Apply the relative lifting theorem after each test functor. -/
lemma contracted_leg (sk : Small.{v} K.N) (o : Vertex K) (D : K ⊗ Δ[1] ⟶ K)
    (hd : Ambient.contraction o D) (f : K ⟶ C)
    (hw : ∀ j : Vertex K, Iteration.Stable.{u,v} S
      (SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ D ≫ f)))
    (c : Vertex (cocones f)) (hc : IsColimit f c) :
    Iteration.Stable.{u,v} S (Stages.leg f c o).edge := by
  intro Y _ F hf z hz
  obtain ⟨d,hmap,hcol⟩ := hf K sk f c hc
  rw [leg_map F f c d hmap]
  apply leg_orthogonal _ _ hcol
  refine MotCellsContract.contracted o D hd.1 hd.2.1 hd.2.2 (f ≫ F) z ?_
  intro j
  apply local_src
  rw [← Category.assoc D,← Category.assoc,SSet.yonedaEquiv_comp]
  exact hw j Y F hf z hz

lemma contracted_cocone (hc : HasSmallColimits.{u,v} C) (sk : Small.{v} K.N)
    (o : Vertex K) (D : K ⊗ Δ[1] ⟶ K) (hd : Ambient.contraction o D) (f : K ⟶ C)
    (hw : ∀ j : Vertex K, Iteration.Stable.{u,v} S
      (SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ D ≫ f))) :
    ∃ (a : K ⟶ Arr C) (y : Vertex C),
      a ≫ src C = f ∧ a ≫ tgt C = SSet.const y ∧
      Iteration.Stable.{u,v} S (rawEdge (a.app _ o)) := by
  obtain ⟨c,h⟩ := hc K sk f
  refine ⟨legs f c,apex f c,(Stages.legs_ends f c).1,(Stages.legs_ends f c).2,?_⟩
  have e : (Stages.leg f c o).edge = rawEdge ((legs f c).app _ o) := by
    change Classes.readSimplex (SSet.const o ≫ legs f c) = _
    rw [const_comp]
    rfl
  rw [← e]
  exact contracted_leg sk o D hd f hw c h

end Families

namespace Chain
variable {S : Set (Arrow C)}

/-- A contraction restricts to any invariant subcomplex containing its root.
Its pointwise tracks project to the original tracks. -/
lemma restricted_tracks (i : K ⟶ J) [Mono i] (r : Vertex K) (H : J ⊗ Δ[1] ⟶ J)
    (h : Ambient.contraction (i.app _ r) H) (D : K ⊗ Δ[1] ⟶ K)
    (hd : D ≫ i = (i ▷ Δ[1]) ≫ H) :
    Ambient.contraction r D ∧
    ∀ j : Vertex K, lift (SSet.const j) (𝟙 Δ[1]) ≫ D ≫ i =
      lift (SSet.const (i.app _ j)) (𝟙 Δ[1]) ≫ H := by
  have track (j : Vertex K) : lift (SSet.const j) (𝟙 Δ[1]) ≫ D ≫ i =
      lift (SSet.const (i.app _ j)) (𝟙 Δ[1]) ≫ H := by
    rw [hd,← Category.assoc]
    change lift (SSet.const j ≫ i) (𝟙 Δ[1]) ≫ H = _
    rw [const_comp]
  refine ⟨⟨?_,?_,?_⟩,track⟩
  all_goals apply (cancel_mono i).mp
  · rw [Category.assoc,hd,ι₀_comp_assoc,h.1,comp_const,const_comp]
  · rw [Category.assoc,hd,ι₁_comp_assoc,h.2.1,Category.comp_id,Category.id_comp]
  · rw [Category.assoc,track,h.2.2,const_comp]

lemma stable_part (p : J ⟶ C) (o : Vertex J) (H : J ⊗ Δ[1] ⟶ J)
    (h : Ambient.contraction o H)
    (hw : ∀ j : Vertex J, Iteration.Stable.{u,v} S
      (SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H ≫ p)))
    (B : Part.{u,v} J) (hm : Moves H B B) (ho : o ∈ B.val.obj _)
    (c : Vertex (cocones (B.val.ι ≫ p))) (hc : IsColimit (B.val.ι ≫ p) c) :
    Iteration.Stable.{u,v} S (Stages.leg (B.val.ι ≫ p) c ⟨o,ho⟩).edge := by
  let D := Subcomplex.lift _ hm
  obtain ⟨hd,t⟩ := restricted_tracks B.val.ι ⟨o,ho⟩ H h D rfl
  refine Families.contracted_leg B.property.smallN _ D hd _ ?_ c hc
  intro j
  rw [← Category.assoc D,← Category.assoc,t,Category.assoc]
  exact hw _

/-- Work in the ambient category of stable arrows out of x. Enlarge small
parts by solving transitions, cocones, horn fillers and the contraction.
The resulting filtered colimit has a stable leg at the identity of x. -/
theorem exists_run [C.Quasicategory] (hc : HasSmallColimits.{u,v} C)
    {κ : Cardinal.{v}} (R : Rank S κ) (b : Family.Tests S) (x : Vertex C) :
    Iteration.Run κ b x := by
  have wid (y : Vertex C) : Iteration.Stable.{u,v} S (Edge.id y).edge := by
    intro Y _ F _ z _
    exact (good_iff_orthogonal _).mp (good_map F (goodConstant C y)) z
  obtain ⟨J,hJ,p,o,H,hx,h,hw,step,cone⟩ :=
    Ambient.exists_ambient.{u,v} C x (Iteration.Stable.{u,v} S) (Family.Solves b) wid
      (fun t => Iteration.Stable.comp t)
      (Iteration.successor MotFiltered.compactClosure hc R b)
      (fun K sk r D hd f => Families.contracted_cocone hc sk r D hd f)
  exact run R.regular hc b x p o hx H
    (fun A => grow A b p o H step (cone A.val A.property))
    (stable_part p o H h hw)

end Chain

/-- The rank and presentations are inputs of the individual cell construction. -/
theorem cells_conditional : RelationsCells.Expected.cells.{u,v} := by
  apply Iteration.cells_of_runs MotFiltered.compactClosure
  intro C hc S κ R _ _ b x
  obtain ⟨_,hacc⟩ := hc.1
  have : C.Quasicategory := hacc.1
  exact Chain.exists_run hc.2 R b x

end GeoVolumeTwo.MotRelationsCells

universe v8_closure_1de40f1783c1bd9b_u0 v8_closure_1de40f1783c1bd9b_u1
theorem _root_.«GeoVolumeTwo».«MotRelationsCells».«cells» : _root_.«GeoVolumeTwo».«Mot».«RelationsCells».«Expected».«cells».{v8_closure_1de40f1783c1bd9b_u0, v8_closure_1de40f1783c1bd9b_u1} :=
  @_root_.«GeoVolumeTwo».«MotRelationsCells».«cells_conditional».{v8_closure_1de40f1783c1bd9b_u0, v8_closure_1de40f1783c1bd9b_u1}
