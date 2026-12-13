import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsRankModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRankSimplices
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactTower

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotRelationsRankModel
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open MotMappingPointwise MotMappingPointwise.Border MotCompactTransport
variable {A B C D T U K : SSet.{u}}
set_option maxHeartbeats 600000

lemma sourceInner (C : SSet.{u}) [C.Quasicategory] : InnerFibration (src C) := by
  have : Mono (atVertex.{u} 1 0) := ⟨fun _ _ h => SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  refine ⟨fun {a b} sq => ?_⟩
  let q := (pre (atVertex 1 0)).app C
  have : HasLiftingProperty Λ[_,i].ι q := mem_innerFibrations q _ ⟨i,l,r⟩
  have eh {T : SSet.{u}} (v : T ⟶ Arr C) :
      uncurry (v ≫ q) = (λ_ _).hom ≫ v ≫ src C := by
    unfold q
    rw [uncurry_pre_app,src,← end_uncurry,← Category.assoc]; rfl
  have s : CommSq a Λ[_,i].ι q (curry ((λ_ _).hom ≫ b)) := by
    constructor
    apply uncurry_injective
    rw [eh,sq.w,uncurry_natural_left,uncurry_curry]; rfl
  refine ⟨⟨s.lift,s.fac_left,?_⟩⟩
  apply (cancel_epi (λ_ _).hom).mp
  rw [← eh,s.fac_right,uncurry_curry]

lemma frozenEnd (x : Vertex C) (i : Fin 2) :
    (evalAt C 1 i).app _ (frozen Δ[1] x) = x := by
  have e : SSet.const (X := pt) (frozen Δ[1] x) ≫ evalAt C 1 i = SSet.const x := by
    rw [← end_uncurry,frozenEq,comp_const]
  rw [const_comp] at e
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) (PUnit.unit : Vertex pt)
  simpa only [constVertex] using h

lemma frozenGood [C.Quasicategory] (x : Vertex C) (T : SSet.{u}) :
    Good ((Pointwise.flip T C 1).symm (SSet.const (frozen Δ[1] x))) := by
  apply detect
  intro j
  rw [eval_flip,← const_comp,comp_const,frozenEq,comp_const]
  have h := readIdent x
  rw [readSimplex,ident,uncurry_curry,comp_const] at h
  rw [h]
  exact goodConstant _ _

open Square in
/-- At two identity arrows, the source projection has the relative lifting property on mapping spaces. Fill the upper triangle first and use the identity on the bottom edge for the outer horn. -/
lemma localSource [C.Quasicategory] (x y : Vertex C) :
    Local (src C) (frozen Δ[1] x) (frozen Δ[1] y) := by
  intro T U a b l r s t e
  let X := SSet.const (X := T) (frozen Δ[1] x)
  let Y := SSet.const (X := T) (frozen Δ[1] y)
  obtain ⟨v,v₂,v₀,hv⟩ := liftSpine U.ι b Y (tri a 1)
    (by unfold Y; rw [t,src,const_comp]) ((left a).trans e)
    (by unfold Y; rw [top,r,comp_const])
  obtain ⟨w,w₂,w₁,hw⟩ := liftLeft U.ι X (v ≫ edgeRestriction C 1) (tri a 0)
    (by unfold X; rw [(faceEnds v).1,v₂,s,src,const_comp]) (frozenGood _ _)
    (by unfold X; rw [bottom,l,comp_const]) (by rw [← Category.assoc,hv,seam])
  obtain ⟨z,p,q⟩ := Square.glue w v w₁
  refine ⟨z,by rw [← bottom,p,w₂],by rw [← top,q,v₀],?_,by rw [← left,q,v₂]⟩
  apply Square.ext <;> rw [triPre]
  · rw [p,hw]
  · rw [q,hv]

def Sized (D : C.Subcomplex) := ∀ m, Small.{v} (D.obj m)

lemma sizedSup {I : Type*} [Small.{v} I] (D : I → C.Subcomplex)
    (h : ∀ i, Sized.{u,v} (D i)) : Sized.{u,v} (⨆ i, D i) := by
  intro m
  rw [Subfunctor.iSup_obj]
  have : ∀ i, Small.{v} ((D i).obj m) := fun i => h i m
  infer_instance

lemma sizedRange [A.Finite] (f : A ⟶ C) : Sized.{u,v} (Subcomplex.range f) := by
  intro m
  rw [Subfunctor.range_obj]
  infer_instance

abbrev Faces (D : C.Subcomplex) (n : ℕ) (a : (∂Δ[n+1] : SSet) ⟶ C) :=
  ∀ j : Fin (n+2), SSet.yonedaEquiv (boundary.ι j ≫ a) ∈ D.obj _

abbrev Rims (D : C.Subcomplex) (G : Set (Vertex C)) (n : ℕ) :=
  { a : (∂Δ[n+1] : SSet) ⟶ C // Faces D n a ∧ ∀ j : Vertex _, a.app _ j ∈ G }

lemma smallRims (D : C.Subcomplex) (s : Sized.{u,v} D) (G : Set (Vertex C)) (n : ℕ) :
    Small.{v} (Rims D G n) := by
  have := s (Opposite.op ⦋n⦌)
  apply small_of_injective (f := fun a : Rims D G n => fun j : Fin (n+2) =>
    (⟨SSet.yonedaEquiv (boundary.ι j ≫ a.val),a.property.1 j⟩ : D.obj _))
  intro a b h
  exact Subtype.ext (boundary.hom_ext fun j =>
    SSet.yonedaEquiv.injective (congrArg Subtype.val (congrFun h j)))

def CoversRims (G : Set (Vertex C)) (D E : C.Subcomplex) :=
  ∀ n (a : Rims D G n) (f : Δ[n+1] ⟶ C), ∂Δ[n+1].ι ≫ f = a.val →
    ∃ g : Δ[n+1] ⟶ C, Subcomplex.range g ≤ E ∧ ∃ H : Δ[n+1] ⊗ Δ[1] ⟶ C,
      ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ (∂Δ[n+1].ι ▷ _) ≫ H = fst _ _ ≫ a.val

lemma enlarge [C.Quasicategory] (G : Set (Vertex C))
    (loc : ∀ x ∈ G, ∀ y ∈ G, SmallMapping.{u,v} x y)
    (D : C.Subcomplex) (s : Sized.{u,v} D) :
    ∃ E : C.Subcomplex, Sized.{u,v} E ∧ D ≤ E ∧ CoversRims G D E := by
  choose S sm _ rep using fun n (a : Rims D G n) =>
    MotRelationsRankSimplices.representatives C n a.val
      (loc _ (a.property.2 _) _ (a.property.2 _))
  let E := ⨆ n, ⨆ a : Rims D G n, ⨆ g : S n a, Subcomplex.range g.val
  have se : Sized.{u,v} E := by
    apply sizedSup
    intro n
    have := smallRims D s G n
    apply sizedSup
    intro a
    have := sm n a
    exact sizedSup _ fun g => sizedRange g.val
  refine ⟨D ⊔ E,?_,le_sup_left,?_⟩
  · intro m
    have := s m
    have := se m
    change Small.{v} (D.obj m ∪ E.obj m : Set _)
    infer_instance
  intro n a f hf
  obtain ⟨g,hg,h⟩ := rep n a f hf
  exact ⟨g,le_sup_of_le_right (le_iSup_of_le n (le_iSup_of_le a
    (le_iSup_of_le (⟨g,hg⟩ : S n a) le_rfl))),h⟩

/-- Each stage adjoins small families of representatives for all eligible boundaries in the previous stage. A boundary in the union occurs at one stage since its finitely many faces do. -/
lemma hull [C.Quasicategory] (G : Set (Vertex C)) (sG : Small.{v} G)
    (loc : ∀ x ∈ G, ∀ y ∈ G, SmallMapping.{u,v} x y) :
    ∃ D : C.Subcomplex, Sized.{u,v} D ∧ G ⊆ D.obj _ ∧ CoversRims G D D := by
  let L := {D : C.Subcomplex // Sized.{u,v} D}
  let start : L := ⟨⨆ x : G, Subcomplex.range (SSet.const (X := Δ[0]) x.val),
    sizedSup _ fun _ => sizedRange _⟩
  let step (D : L) := enlarge G loc D.val D.property
  let d : ℕ → L := Nat.rec start (fun _ D => ⟨(step D).choose,(step D).choose_spec.1⟩)
  let E (m : ℕ) := (d m).val
  have mono : Monotone E := monotone_nat_of_le_succ fun m => (step (d m)).choose_spec.2.1
  refine ⟨⨆ m, E m,sizedSup _ fun m => (d m).property,?_,?_⟩
  · intro x hx
    apply (le_iSup E 0) _
    change x ∈ (⨆ z : G, Subcomplex.range (SSet.const (X := Δ[0]) z.val)).obj _
    apply (le_iSup (fun z : G => Subcomplex.range (SSet.const (X := Δ[0]) z.val)) ⟨x,hx⟩) _
    exact ⟨stdSimplex.obj₀Equiv.symm 0,constVertex _ _⟩
  intro n a f hf
  have h := a.property.1
  unfold Faces at h
  simp only [Subfunctor.iSup_obj,Set.mem_iUnion] at h
  choose k hk using h
  let m := Finset.univ.sup k
  have ha : Faces (E m) n a.val :=
    fun j => mono (show k j ≤ m from Finset.le_sup (f := k) (Finset.mem_univ j)) _ (hk j)
  obtain ⟨g,hg,H⟩ := (step (d m)).choose_spec.2.2 n ⟨a.val,ha,a.property.2⟩ f hf
  exact ⟨g,hg.trans (le_iSup E (m+1)),H⟩

lemma changeEnd [C.Quasicategory] (i : U ⟶ T) [Mono i] (z : T ⟶ Arr C)
    (g : T ⟶ C) (H : T ⊗ Δ[1] ⟶ C) (l : ι₀ ≫ H = z ≫ tgt C) (r : ι₁ ≫ H = g)
    (k : (i ▷ _) ≫ H = fst _ _ ≫ i ≫ z ≫ tgt C) :
    ∃ w : T ⟶ Arr C, i ≫ w = i ≫ z ∧ w ≫ src C = z ≫ src C ∧ w ≫ tgt C = g := by
  let e := curry ((β_ Δ[1] T).hom ≫ H)
  have he (j : Fin 2) : e ≫ evalAt C 1 j = MappingCore.atEnd j T ≫ (β_ Δ[1] T).hom ≫ H := by
    unfold e; rw [← end_uncurry,uncurry_curry]
  have ie : i ≫ e = still ((i ≫ z) ≫ tgt C) := by
    apply uncurry_injective
    unfold e; rw [uncurry_natural_left,uncurry_curry,still,uncurry_curry,Category.assoc]
    exact congrArg ((β_ Δ[1] U).hom ≫ ·) k
  obtain ⟨t,p,q,h⟩ := liftSpine i z e (deg 1 (i ≫ z))
    (by rw [src,he]; exact l.symm)
    (degId 1 _ _ (.inr rfl)) (by rw [ie]; exact degSide _ 1)
  refine ⟨t ≫ edgeRestriction C 1,?_,by rw [(faceEnds t).1,p],?_⟩
  · rw [← Category.assoc,h,degId 1 _ 1 (.inl rfl)]
  · rw [(faceEnds t).2.1,q,tgt,he]
    exact r

def Fixed (e : Vertex (Arr C)) := e = frozen Δ[1] ((src C).app _ e)

/-- Arrows ending in the chosen subcomplex and restricting to identities at every vertex. -/
def tracks (D : C.Subcomplex) : (Arr C).Subcomplex where
  obj m := {z | (tgt C).app _ z ∈ D.obj m ∧
    ∀ f : ⦋0⦌ ⟶ m.unop, Fixed ((Arr C).map f.op z)}
  map {m n} f := by
    intro z hz
    constructor
    · rw [NatTrans.naturality_apply]
      exact D.map f hz.1
    · intro g
      simpa only [op_comp,Opposite.op_unop,Functor.map_comp_apply] using!
        hz.2 (g ≫ f.unop)

lemma fixedAt {D : C.Subcomplex} (z : Vertex (tracks D : SSet)) : Fixed z.val := by
  simpa using z.property.2 (𝟙 _)

lemma toTracks (D : C.Subcomplex) (w : T ⟶ Arr C)
    (h : Subcomplex.range (w ≫ tgt C) ≤ D) (v : ∀ j : Vertex T, Fixed (w.app _ j)) :
    ∃ a : T ⟶ (tracks D : SSet), a ≫ (tracks D).ι = w := by
  refine ⟨Subcomplex.lift w ?_,rfl⟩
  intro m z hz
  obtain ⟨x,rfl⟩ := hz
  refine ⟨h _ ⟨x,rfl⟩,fun f => ?_⟩
  rw [← NatTrans.naturality_apply]
  exact v _

/-- First extend the given boundary homotopy along the source projection. Then compose with a relative homotopy to a chosen representative, keeping the boundary fixed. -/
lemma normalizeCell [C.Quasicategory] (D : C.Subcomplex) (G : Set (Vertex C))
    (inc : G ⊆ D.obj _) (rep : CoversRims G D D)
    (n : ℕ) (f : Δ[n] ⟶ C) (hf : ∀ j : Vertex _, f.app _ j ∈ G)
    (a : (∂Δ[n] : SSet) ⟶ (tracks D : SSet))
    (ha : a ≫ (tracks D).ι ≫ src C = ∂Δ[n].ι ≫ f) :
    ∃ d : Δ[n] ⟶ (tracks D : SSet), ∂Δ[n].ι ≫ d = a ∧ d ≫ (tracks D).ι ≫ src C = f := by
  cases n with
  | zero =>
    have h : Subcomplex.range (still f ≫ tgt C) ≤ D := by
      rw [tgt,stillEnd,Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff]
      exact inc (hf _)
    obtain ⟨d,hd⟩ := toTracks D (still f) h (by
      intro j
      unfold Fixed
      rw [stillVertex,src,frozenEnd])
    exact ⟨d,boundary.hom_ext₀,by rw [← Category.assoc,hd,src,stillEnd]⟩
  | succ n =>
    let b := a ≫ (tracks D).ι
    have hb (j : Vertex _) : Fixed (b.app _ j) := fixedAt (a.app _ j)
    have : InnerFibration (src C) := sourceInner C
    obtain ⟨z,k,s⟩ := boundaryLift n (src C) b f ((Category.assoc _ _ _).trans ha)
      (by rw [show b.app _ (point 0) = _ from hb (point 0),
              show b.app _ (point (Fin.last _)) = _ from hb (point (Fin.last _))]
          exact localSource _ _)
    have hr : Faces D n (b ≫ tgt C) := by
      intro j
      rw [← Subcomplex.ofSimplex_le_iff,← Subcomplex.range_eq_ofSimplex]
      intro m y hy
      obtain ⟨x,rfl⟩ := hy
      exact (a.app _ ((boundary.ι j).app _ x)).property.1
    have hv (j : Vertex _) : (b ≫ tgt C).app _ j ∈ G := by
      have e : b ≫ src C = ∂Δ[n+1].ι ≫ f := (Category.assoc _ _ _).trans ha
      change (tgt C).app _ (b.app _ j) ∈ G
      rw [show b.app _ j = _ from hb j,tgt,frozenEnd]
      change (b ≫ src C).app _ j ∈ G
      rw [e]
      exact hf _
    obtain ⟨g,hg,H,l,r,w⟩ := rep n ⟨_,hr,hv⟩ (z ≫ tgt C) (by rw [← Category.assoc,k])
    obtain ⟨d,hd,ds,dt⟩ := changeEnd ∂Δ[n+1].ι z g H l r (by rw [← Category.assoc _ z,k]; exact w)
    rw [k] at hd
    obtain ⟨q,hq⟩ := toTracks D d (by rw [dt]; exact hg) (by
      intro j
      let x : Vertex (∂Δ[n+1] : SSet) := ⟨j,by rw [boundary_obj_eq_univ 0 (n+1) (by omega)]; trivial⟩
      change Fixed ((∂Δ[n+1].ι ≫ d).app _ x)
      rw [hd]
      exact hb x)
    exact ⟨q,(cancel_mono (tracks D).ι).mp (by rw [Category.assoc,hq,hd]),
      by rw [← Category.assoc,hq,ds,s]⟩

lemma normalize [C.Quasicategory] (D : C.Subcomplex) (G : Set (Vertex C))
    (inc : G ⊆ D.obj _) (rep : CoversRims G D D)
    (f : K ⟶ C) (hf : ∀ j : Vertex K, f.app _ j ∈ G) :
    ∃ (g : K ⟶ (D : SSet)) (w : K ⟶ Arr C), w ≫ src C = f ∧ w ≫ tgt C = g ≫ D.ι ∧
      ∀ j : Vertex K, Fixed (w.app _ j) := by
  obtain ⟨q,hq⟩ := skeletalLift ((tracks D).ι ≫ src C) f fun n x =>
    normalizeCell D G inc rep n (SSet.yonedaEquiv.symm x.val ≫ f) (fun _ => hf _)
  let w := q ≫ (tracks D).ι
  have h : Subcomplex.range (w ≫ tgt C) ≤ D := by
    intro m z hz
    obtain ⟨x,rfl⟩ := hz
    exact (q.app _ x).property.1
  exact ⟨Subcomplex.lift _ h,w,(Category.assoc _ _ _).trans hq,rfl,fun j => fixedAt (q.app _ j)⟩

open MotCompactTower MotKan in
/-- To extend a boundary in a mapping space, prescribe both ends of the prism and its sides. An extension after projection suffices because the lifting hypothesis only needs to retain the rim. -/
lemma reflectInitial (p : A ⟶ B)
    (lift : ∀ {U T : SSet.{u}} (i : U ⟶ T) [Mono i] (a : U ⟶ A) (b : T ⟶ B),
      a ≫ p = i ≫ b → ∃ d : T ⟶ A, i ≫ d = a)
    (x : Vertex A) (h : ∀ y, Contractible (mappingSpace (p.app _ x) y)) :
    ∀ y, Contractible (mappingSpace x y) := by
  intro y n a
  let e := a ≫ forgetEndpoints x y
  let i := ∂Δ[n].ι
  have es : ι₀ ≫ run e = SSet.const x := (runZero e).trans (mem a).1
  have et : ι₁ ≫ run e = SSet.const y := (runOne e).trans (mem a).2
  obtain ⟨b,l,r,k⟩ := extendFixed (h (p.app _ y)) (e ≫ act p)
    (by rw [src,ev,(mem a).1,const_comp]) (by rw [tgt,ev,(mem a).2,const_comp])
  let q := Subcomplex.unionProd.isPushout ∂Δ[n] ∂Δ[1]
  let w := both (SSet.const (X := Δ[n]) x) (SSet.const (X := Δ[n]) y)
  have comm : (i ▷ (∂Δ[1] : SSet)) ≫ w = (∂Δ[n] : SSet) ◁ ∂Δ[1].ι ≫ run e := by
    apply both_ext
    · exact (comp_const i x).trans es.symm
    · exact (comp_const i y).trans et.symm
  let d := q.desc _ _ comm
  let j := Subcomplex.unionProd.ι₁ ∂Δ[n] ∂Δ[1]
  let u := Subcomplex.unionProd.ι₂ ∂Δ[n] ∂Δ[1]
  have jd : j ≫ d = w := q.inl_desc _ _ _
  have ud : u ≫ d = run e := q.inr_desc _ _ _
  have ji : j ≫ (Rim n).ι = Δ[n] ◁ ∂Δ[1].ι := Subcomplex.unionProd.ι₁_ι _ _
  have ui : u ≫ (Rim n).ι = i ▷ Δ[1] := Subcomplex.unionProd.ι₂_ι _ _
  have dp : d ≫ p = (Rim n).ι ≫ run b := by
    apply q.hom_ext
    · rw [← Category.assoc,jd,← Category.assoc,ji]
      apply both_ext
      · exact (SSet.const_comp x p).trans ((runZero b).trans l).symm
      · exact (SSet.const_comp y p).trans ((runOne b).trans r).symm
    · rw [← Category.assoc,ud,← Category.assoc,ui,← runPre,k,runPost]
  obtain ⟨z,hz⟩ := lift _ d _ dp
  have jz : (Δ[n] ◁ ∂Δ[1].ι) ≫ z = w := by rw [← ji,Category.assoc,hz,jd]
  have uz : (i ▷ Δ[1]) ≫ z = run e := by rw [← ui,Category.assoc,hz,ud]
  let g := curry ((β_ Δ[1] Δ[n]).hom ≫ z)
  have gz : run g = z := by unfold g; rw [MotCompactTransport.run,uncurry_curry,← Category.assoc]; simp
  refine ⟨restrictTo g ?_ ?_,mapExt ?_⟩
  · rw [← runZero,gz]
    exact congrArg (ins _ 0 ≫ ·) jz
  · rw [← runOne,gz]
    exact congrArg (ins _ 1 ≫ ·) jz
  · change i ≫ g = e
    apply uncurry_injective
    apply (cancel_epi (β_ _ _).hom).mp
    change run (i ≫ g) = run e
    rw [runPre,gz,uz]

lemma unitComp (a : T ⟶ A) : a ≫ toUnit A = toUnit T :=
  SemiCartesianMonoidalCategory.toUnit_unique _ _

/-- Transport initial objects between categories of paths from a fixed source to H. Choose the composite at the given object first. Relative outer horn filling then gives a comparison functor taking that composite back to the original object. Inner horn filling supplies the extension property used by reflectInitial. -/
lemma transfer [C.Quasicategory] (F G : pt ⟶ C) (H : A ⟶ C)
    (e : pt ⟶ Arr C) (es : e ≫ src C = F) (et : e ≫ tgt C = G)
    (good : Good (readSimplex e))
    (c : Vertex (paths (toUnit A ≫ G) H)) (hc : ∀ y, Contractible (mappingSpace c y)) :
    ∃ b : Vertex (paths (toUnit A ≫ F) H), (∀ y, Contractible (mappingSpace b y)) ∧
      b.val.1 = c.val.1 := by
  let X := paths (toUnit A ≫ F) H
  let Y := paths (toUnit A ≫ G) H
  let a : pt ⟶ Y := SSet.const c
  let L := leg (toUnit A ≫ F) H
  let R := leg (toUnit A ≫ G) H
  let P := base (toUnit A ≫ F) H
  let Q := base (toUnit A ≫ G) H
  have ls : L ≫ src C = toUnit X ≫ F := by
    have h := (endsOf (𝟙 X)).1
    rw [Category.id_comp,Category.id_comp,← Category.assoc,unitComp] at h
    exact h
  have lt : L ≫ tgt C = P ≫ H := by
    have h := (endsOf (𝟙 X)).2
    rw [Category.id_comp,Category.id_comp] at h
    exact h
  have rs {T : SSet.{u}} (d : T ⟶ Y) : (d ≫ R) ≫ src C = toUnit T ≫ G := by
    rw [(endsOf d).1,← Category.assoc,unitComp]
  have rt {T : SSet.{u}} (d : T ⟶ Y) : (d ≫ R) ≫ tgt C = (d ≫ Q) ≫ H := (endsOf d).2
  have one : toUnit pt.{u} = 𝟙 _ := SemiCartesianMonoidalCategory.toUnit_unique _ _
  obtain ⟨t,t₂,t₀⟩ := Comparison.compose e (a ≫ R) (by rw [rs,one,Category.id_comp,et])
  let b : pt ⟶ X := pack (a ≫ Q) (t ≫ edgeRestriction C 1)
    (by rw [(faceEnds t).1,t₂,es,← Category.assoc,unitComp,one,Category.id_comp])
    (by rw [(faceEnds t).2.1,t₀,rt])
  have bp : b ≫ P = a ≫ Q := rfl
  have bl : b ≫ L = t ≫ edgeRestriction C 1 := rfl
  have : Mono b := ⟨fun _ _ _ => SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  obtain ⟨z,z₂,z₁,bz⟩ := liftLeft b (toUnit X ≫ e) L t
    (by rw [Category.assoc,es,ls]) (readGood e good _)
    (by rw [← Category.assoc,unitComp,one,Category.id_comp,t₂]) bl.symm
  let p : X ⟶ Y := pack P (z ≫ edgeRestriction C 0)
    (by rw [← (faceEnds z).2.2,z₂,Category.assoc,et,← Category.assoc P,unitComp])
    (by rw [← (faceEnds z).2.1,z₁,lt])
  have pq : p ≫ Q = P := rfl
  have pr : p ≫ R = z ≫ edgeRestriction C 0 := rfl
  have eq : b ≫ p = a := by
    apply over_ext
    · change (b ≫ p) ≫ Q = a ≫ Q
      rw [Category.assoc,pq,bp]
    · change (b ≫ p) ≫ R = a ≫ R
      rw [Category.assoc,pr,← Category.assoc,bz,t₀]
  let x : Vertex X := b.app (Opposite.op ⦋0⦌) (PUnit.unit : Vertex pt)
  have xc : p.app _ x = c := by
    change (b ≫ p).app _ (PUnit.unit : Vertex pt) = _
    rw [eq]
    exact constVertex _ _
  refine ⟨x,reflectInitial p ?_ x (by rw [xc]; exact hc),?_⟩
  · intro U T i _ d m dm
    obtain ⟨v,v₂,v₀,iv⟩ := liftSpine i (toUnit T ≫ e) (m ≫ R) (d ≫ z)
      (by rw [Category.assoc,et,rs])
      (by rw [Category.assoc,z₂,← Category.assoc,unitComp,← Category.assoc,unitComp])
      (by rw [Category.assoc,← pr,← Category.assoc,dm,Category.assoc])
    let w : T ⟶ X := pack (m ≫ Q) (v ≫ edgeRestriction C 1)
      (by rw [(faceEnds v).1,v₂,Category.assoc,es,← Category.assoc (m ≫ Q),unitComp])
      (by rw [(faceEnds v).2.1,v₀,rt])
    refine ⟨w,over_ext ?_ ?_⟩
    · change i ≫ m ≫ Q = d ≫ P
      rw [← Category.assoc,← dm,Category.assoc,pq]
    · change i ≫ v ≫ edgeRestriction C 1 = d ≫ L
      rw [← Category.assoc,iv,Category.assoc,z₁]
  · change (b ≫ P).app _ (PUnit.unit : Vertex pt) = _
    rw [bp]
    change Q.app _ (a.app _ (PUnit.unit : Vertex pt)) = _
    unfold a
    rw [constVertex]
    rfl

lemma moveColimit [C.Quasicategory] (f g : K ⟶ C) (w : K ⟶ Arr C)
    (s : w ≫ src C = f) (t : w ≫ tgt C = g) (v : ∀ j : Vertex K, Fixed (w.app _ j))
    (c : Vertex (cocones g)) (hc : IsColimit g c) :
    ∃ b, IsColimit f b ∧ apex f b = apex g c := by
  let a := (Pointwise.flip K C 1).symm w
  let e : pt ⟶ Arr (Mapping K C) := curry ((ρ_ _).hom ≫ SSet.yonedaEquiv.symm a)
  have good : Good (readSimplex e) := by
    unfold readSimplex e
    rw [uncurry_curry,← Category.assoc,Iso.inv_hom_id,Category.id_comp,Equiv.apply_symm_apply]
    apply detect
    intro j
    unfold a
    rw [eval_flip,show w.app _ j = _ from v j,frozenEq,comp_const]
    have h := readIdent ((src C).app _ (w.app _ j))
    rw [readSimplex,ident,uncurry_curry,comp_const] at h
    rw [h]
    exact goodConstant _ _
  have edge (i : Fin 2) : e ≫ evalAt _ 1 i = name (w ≫ evalAt _ 1 i) := by
    have l : w = curry ((β_ Δ[1] K).hom ≫ uncurry (SSet.yonedaEquiv.symm a)) :=
      (Pointwise.flip K C 1).apply_symm_apply w |>.symm
    unfold e name
    rw [← end_uncurry,uncurry_curry,l,← end_uncurry,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left]
    rfl
  exact transfer (name f) (name g) (diagonal K C) e
    ((edge 0).trans (congrArg name s)) ((edge 1).trans (congrArg name t)) good c hc

theorem models (C : SSet.{u}) (h : Presentable.{u,v} C)
    (G : Set (Vertex C)) (sG : Small.{v} G)
    (loc : ∀ x ∈ G, ∀ y ∈ G, SmallMapping.{u,v} x y) :
    MotRelationsRank.ModelFor.{u,v} C G := by
  have : C.Quasicategory := h.1.choose_spec.1
  obtain ⟨D,sD,inc,rep⟩ := hull G sG loc
  refine ⟨D,D.ι,sD,?_⟩
  intro K f hf
  obtain ⟨g,w,s,t,v⟩ := normalize D G inc rep f hf
  exact ⟨g,moveColimit f (g ≫ D.ι) w s t v⟩

end GeoVolumeTwo.MotRelationsRankModel
