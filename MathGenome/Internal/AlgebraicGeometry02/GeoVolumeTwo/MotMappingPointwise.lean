import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingExistence

/-!
# Pointwise limits and colimits

The orientation index is zero for initial cocones and one for terminal cones.
First we reduce detection to finding a universal object which remains universal
at every vertex. The comparison uses reflection of equivalences by evaluation.

For a functor g the total space of arrows between a varying diagram and g
projects to the diagram category. We show that arrows out of an initial
object in a fiber (dually, into a terminal object) lift over this projection
relative to any parameter subcomplex. The argument splits squares into two
triangles and uses a relative tetrahedron to correct the diagonal.

The Border namespace promotes this property to lifting boundaries of arbitrary
dimension with the given first and last vertices. This makes it possible to
assemble universal objects into a section and to fill arbitrary boundaries in
the space of arrows between sections. Family identifies these sections with
the original coherent cones, including the transformation component.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingPointwise Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet
variable {A B C D K J T : SSet.{u}}

lemma diagNat (J : SSet.{u}) (p : C ⟶ D) :
    p ≫ diagonal J D = diagonal J C ≫ (ihom J).map p := by
  apply uncurry_injective
  rw [diagonal,diagonal,uncurry_natural_left,uncurry_natural_right,uncurry_curry,uncurry_curry]
  rfl

lemma fixedNat (f : J ⟶ C) (p : C ⟶ D) :
    p ≫ fixedDiagram (f ≫ p) = fixedDiagram f ≫ (ihom J).map p := by
  unfold fixedDiagram name
  rw [← Category.assoc,show p ≫ toUnit D = toUnit C from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.assoc]
  congr 1

def mapPaths {f g : A ⟶ C} {h k : B ⟶ D} (p : A ⟶ B) (r : C ⟶ D)
    (s : p ≫ h = f ≫ r) (t : p ≫ k = g ≫ r) : paths f g ⟶ paths h k :=
  pack (base f g ≫ p) (leg f g ≫ act r)
    (by
      have w := (endsOf (𝟙 (paths f g))).1
      simp only [Category.id_comp] at w
      rw [src,ev,w,Category.assoc,Category.assoc,s])
    (by
      have w := (endsOf (𝟙 (paths f g))).2
      simp only [Category.id_comp] at w
      rw [tgt,ev,w,Category.assoc,Category.assoc,t])

def mapCone (f : J ⟶ C) (p : C ⟶ D) : cones f ⟶ cones (f ≫ p) :=
  mapPaths p ((ihom J).map p) (diagNat J p) (fixedNat f p)

def mapCocone (f : J ⟶ C) (p : C ⟶ D) : cocones f ⟶ cocones (f ≫ p) :=
  mapPaths p ((ihom J).map p) (fixedNat f p) (diagNat J p)

lemma imageCone_iff (f : J ⟶ C) (p : C ⟶ D) (c : Vertex (cones f)) :
    (∃ d, imageCone p f c d ∧ IsLimit (f ≫ p) d) ↔
      IsLimit (f ≫ p) ((mapCone f p).app _ c) := by
  refine ⟨?_, fun h => ⟨_,⟨rfl,rfl⟩,h⟩⟩
  rintro ⟨d,⟨s,t⟩,h⟩
  rwa [← show d = (mapCone f p).app _ c from Subtype.ext (Prod.ext s t)]

lemma imageCocone_iff (f : J ⟶ C) (p : C ⟶ D) (c : Vertex (cocones f)) :
    (∃ d, imageCocone p f c d ∧ IsColimit (f ≫ p) d) ↔
      IsColimit (f ≫ p) ((mapCocone f p).app _ c) := by
  refine ⟨?_, fun h => ⟨_,⟨rfl,rfl⟩,h⟩⟩
  rintro ⟨d,⟨s,t⟩,h⟩
  rwa [← show d = (mapCocone f p).app _ c from Subtype.ext (Prod.ext s t)]

open SSet.HomotopyCategory

lemma pathsSplit [A.Quasicategory] [C.Quasicategory] {f g : A ⟶ C}
    (e : (paths f g) _⦋1⦌) (h : Good e.val.1) :
    ∃ t : (paths f g) _⦋2⦌, (paths f g).δ 2 t = e ∧
      (paths f g).δ 1 t = (paths f g).σ 0 ((paths f g).δ 1 e) := by
  let p := ends (src C) (tgt C)
  have : InnerFibration p := endsInner _
  have : (C ⊗ C).Quasicategory := productQuasi
  have he : Good e.val.2 := by
    apply detect
    intro j
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases i
    · change Good ((src C).app _ e.val.2)
      rw [show (src C).app _ e.val.2 = f.app _ e.val.1 from congrArg Prod.fst e.property.symm]
      exact good_map f h
    · change Good ((tgt C).app _ e.val.2)
      rw [show (tgt C).app _ e.val.2 = g.app _ e.val.1 from congrArg Prod.snd e.property.symm]
      exact good_map g h
  unfold Good at h
  obtain ⟨b,hb⟩ := representative (inv (homMk (Edge.mk' e.val.1)))
  obtain ⟨a⟩ := triangle (Edge.mk' e.val.1) b (.id _) (by erw [hb,IsIso.hom_inv_id,homMk_id])
  let z := (paths f g).σ 0 ((paths f g).δ 1 e)
  have d : (Arr C).δ 1 z.val.2 = (Arr C).δ 1 e.val.2 :=
    congrArg (fun t => t.val.2) (δ_comp_σ_succ_apply (S := paths f g) 0 ((paths f g).δ 1 e))
  obtain ⟨t,l,r,w⟩ := relativeTwo p _ _ he d ((ends f g).app _ a.simplex)
    (by rw [← δ_naturality_apply,a.d₂]; exact e.property)
    (by rw [← δ_naturality_apply,a.d₁]; exact z.property)
  exact ⟨⟨(a.simplex,t),w.symm⟩,Subtype.ext (Prod.ext a.d₂ l),Subtype.ext (Prod.ext a.d₁ r)⟩

lemma pathsGood [A.Quasicategory] [C.Quasicategory] {f g : A ⟶ C}
    (e : (paths f g) _⦋1⦌) (h : Good e.val.1) : Good e := by
  obtain ⟨t,w,k⟩ := pathsSplit e h
  obtain ⟨d,hd⟩ := splitTriangle (Edge.mk' e) t w k
  let F := mapHomotopyCategory (base f g)
  have : IsIso (F.map (homMk (Edge.mk' e))) :=
    (good_iff ((Edge.mk' e).map (base f g))).mp h
  have u : Good d.edge.val.1 := by
    apply (good_iff (d.map (base f g))).mpr
    change IsIso (F.map (homMk d))
    have eq : F.map (homMk d) = inv (F.map (homMk (Edge.mk' e))) := by
      rw [← cancel_epi (F.map (homMk (Edge.mk' e))),← F.map_comp,hd,F.map_id,IsIso.hom_inv_id]
    rw [eq]
    infer_instance
  obtain ⟨b,l,r⟩ := pathsSplit d.edge u
  rw [d.src_eq] at r
  obtain ⟨a,ha⟩ := splitTriangle d b l r
  have ea : homMk (Edge.mk' e) = homMk a := by
    rw [← Category.comp_id (homMk (Edge.mk' e)),← ha,← Category.assoc,hd,Category.id_comp]
  exact ⟨homMk d,hd,by rw [ea,ha]⟩

abbrev pt := 𝟙_ SSet.{u}

def readSimplex {n : ℕ} (e : pt ⟶ Mapping Δ[n] C) : C _⦋n⦌ :=
  SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry e)

lemma readFace (t : pt ⟶ Tri C) (i : Fin 3) :
    C.δ i (readSimplex t) = readSimplex (t ≫ edgeRestriction C i) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,readSimplex,readSimplex,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply,edgeRestriction,uncurry_pre_app,← Category.assoc,
    ← Category.assoc]
  rfl

lemma readEnd (e : pt ⟶ Arr C) (x : Vertex C) (i : Fin 2)
    (h : e ≫ evalAt C 1 i = SSet.const x) : C.δ i.rev (readSimplex e) = x := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,readSimplex,Equiv.symm_apply_apply,
    yonedaEquiv_symm_zero]
  rw [← end_uncurry] at h
  rw [← Category.assoc,← comp_const (toUnit Δ[0]) x,← h,← Category.assoc]
  fin_cases i
  · change (stdSimplex.δ 1 ≫ _) ≫ uncurry e = _; rw [stdSimplex.δ_one_eq_const]; rfl
  · change (stdSimplex.δ 0 ≫ _) ≫ uncurry e = _; rw [stdSimplex.δ_zero_eq_const]; rfl

lemma readAct (e : pt ⟶ Arr C) (p : C ⟶ D) :
    readSimplex (e ≫ act p) = p.app _ (readSimplex e) := by
  unfold readSimplex act
  rw [uncurry_natural_right,← Category.assoc,SSet.yonedaEquiv_comp]

lemma readGood [C.Quasicategory] (e : pt ⟶ Arr C) (h : Good (readSimplex e)) (T : SSet.{u}) :
    Good ((Pointwise.flip T C 1).symm (toUnit T ≫ e)) := by
  apply detect
  intro j
  rw [eval_flip]
  have w : SSet.const (X := pt) ((toUnit T ≫ e).app _ j) = e := by
    rw [← const_comp,← Category.assoc,show SSet.const j ≫ toUnit T = 𝟙 pt from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  rw [w]
  exact h

def Universal (i : Fin 2) (x : Vertex C) := ∀ y, Contractible (between i x y)

lemma moveInitial [C.Quasicategory] {x y : Vertex C}
    (a : pt ⟶ Arr C) (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y)
    (h : Good (readSimplex a)) (u : Universal 0 x) : Universal 0 y := by
  simp only [Universal,between,chooseEnd, ite_true] at u ⊢
  intro z n d
  let i := ∂Δ[n].ι
  let b := toUnit Δ[n] ≫ a
  have bs : b ≫ src C = SSet.const x := by unfold b; rw [Category.assoc,s,comp_const]
  have bt : b ≫ tgt C = SSet.const y := by unfold b; rw [Category.assoc,t,comp_const]
  obtain ⟨v,l,r⟩ := Comparison.compose (i ≫ b) (d ≫ forgetEndpoints y z)
    (by rw [Category.assoc,bt,comp_const,(mem d).1])
  obtain ⟨g,gs,gt,w⟩ := extendFixed (u z) (v ≫ edgeRestriction C 1)
    (by rw [(faceEnds v).1,l,Category.assoc,bs,comp_const]) (by rw [(faceEnds v).2.1,r,(mem d).2])
  obtain ⟨m,p,q,k⟩ := liftLeft i b g v (bs.trans gs.symm) (readGood a h _) l w.symm
  refine ⟨restrictTo (m ≫ edgeRestriction C 0) ?_ ?_,mapExt ?_⟩
  · rw [← (faceEnds m).2.2,p,bt]
  · rw [← (faceEnds m).2.1,q,gt]
  · change i ≫ m ≫ edgeRestriction C 0 = _
    rw [← Category.assoc,k,r]

lemma moveTerminal [C.Quasicategory] {x y : Vertex C}
    (a : pt ⟶ Arr C) (s : a ≫ src C = SSet.const y) (t : a ≫ tgt C = SSet.const x)
    (h : Good (readSimplex a)) (u : Universal 1 x) : Universal 1 y := by
  simp only [Universal,between,chooseEnd, show (1 : Fin 2) ≠ 0 by decide,ite_false] at u ⊢
  intro z n d
  let i := ∂Δ[n].ι
  let b := toUnit Δ[n] ≫ a
  have bs : b ≫ src C = SSet.const y := by unfold b; rw [Category.assoc,s,comp_const]
  have bt : b ≫ tgt C = SSet.const x := by unfold b; rw [Category.assoc,t,comp_const]
  obtain ⟨v,l,r⟩ := Comparison.compose (d ≫ forgetEndpoints z y) (i ≫ b)
    (by rw [Category.assoc i,bs,comp_const,(mem d).2])
  obtain ⟨g,gs,gt,w⟩ := extendFixed (u z) (v ≫ edgeRestriction C 1)
    (by rw [(faceEnds v).1,l,(mem d).1]) (by rw [(faceEnds v).2.1,r,Category.assoc,bt,comp_const])
  obtain ⟨m,p,q,k⟩ := liftRight i b g v (bt.trans gt.symm) (readGood a h _) r w.symm
  refine ⟨restrictTo (m ≫ edgeRestriction C 2) ?_ ?_,mapExt ?_⟩
  · rw [← (faceEnds m).1,q,gs]
  · rw [(faceEnds m).2.2,p,bs]
  · change i ≫ m ≫ edgeRestriction C 2 = _
    rw [← Category.assoc,k,l]

lemma connect (h : Contractible A) (a b : pt ⟶ A) :
    ∃ e : pt ⟶ Arr A, e ≫ src A = a ∧ e ≫ tgt A = b := by
  obtain ⟨e,w⟩ := h 1 ((λ_ _).inv ≫ MotKan.both a b)
  refine ⟨curry ((ρ_ _).hom ≫ e),?_,?_⟩
  · rw [src,← end_uncurry,uncurry_curry]
    exact (congrArg ((MotKan.ins pt 0 ≫ (λ_ _).hom) ≫ ·) w)
  · rw [tgt,← end_uncurry,uncurry_curry]
    exact (congrArg ((MotKan.ins pt 1 ≫ (λ_ _).hom) ≫ ·) w)

lemma obtainArrow (h : Contractible A) : ∃ _a : pt ⟶ A, True := by
  have h₀ : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]; exact Subcomplex.isInitialBot
  obtain ⟨e,_⟩ := h 0 (h₀.to A)
  exact ⟨SSet.const (SSet.yonedaEquiv e),trivial⟩

def ident (x : Vertex C) : pt ⟶ Arr C := curry (SSet.const x)

lemma readIdent (x : Vertex C) : readSimplex (ident x) = C.σ 0 x := by
  rw [readSimplex,ident,uncurry_curry,comp_const]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]

lemma identEnd (x : Vertex C) (i : Fin 2) : ident x ≫ evalAt C 1 i = SSet.const x := by
  rw [← end_uncurry,ident,uncurry_curry,comp_const]

lemma endoHom {x : Vertex C} (h : Contractible (mappingSpace x x)) (a : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const x)
    (e : Edge x x) (he : readSimplex a = e.edge) : homMk e = 𝟙 _ := by
  obtain ⟨w,l,r⟩ := connect h (restrictTo a s t)
    (restrictTo (ident x) (identEnd x 0) (identEnd x 1))
  let z := w ≫ act (forgetEndpoints x x)
  have h₁ : z ≫ src (Arr C) = a := by unfold z; rw [src,ev,l]; rfl
  have h₂ : z ≫ tgt (Arr C) = ident x := by unfold z; rw [tgt,ev,r]; rfl
  have h₃ (i : Fin 2) : z ≫ act (evalAt C 1 i) = ident x := by
    have u : forgetEndpoints x x ≫ evalAt C 1 i = SSet.const x := by
      have v := mem (𝟙 (mappingSpace x x))
      rw [Category.id_comp] at v
      fin_cases i
      · exact v.1
      · exact v.2
    unfold z act
    rw [Category.assoc,← Functor.map_comp,u]
    apply uncurry_injective
    rw [uncurry_natural_right,comp_const,ident,uncurry_curry]
  let b := readSimplex (Square.tri z 0)
  let d := readSimplex (Square.tri z 1)
  have b₂ : C.δ 2 b = e.edge := by unfold b; rw [readFace,Square.bottom,h₁,he]
  have b₀ : C.δ 0 b = C.σ 0 x := by unfold b; rw [readFace,Square.right,h₃,readIdent]
  have d₂ : C.δ 2 d = C.σ 0 x := by unfold d; rw [readFace,Square.left,h₃,readIdent]
  have d₀ : C.δ 0 d = C.σ 0 x := by unfold d; rw [readFace,Square.top,h₂,readIdent]
  have k : C.δ 1 b = C.δ 1 d := by unfold b d; rw [readFace,readFace,Square.seam]
  let g : Edge x x := Edge.mk (C.δ 1 b)
    (by rw [← show C.δ 1 (C.δ 2 b) = C.δ 1 (C.δ 1 b) from δ_comp_δ_apply (i := 1) (j := 1) (by decide) b,b₂,e.src_eq])
    (by rw [show C.δ 0 (C.δ 1 b) = C.δ 0 (C.δ 0 b) from δ_comp_δ_apply (i := 0) (j := 0) (by decide) b,b₀]; exact δ_comp_σ_self_apply 0 _)
  have p := homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := e) (e₁₂ := Edge.id x)
    (e₀₂ := g) b b₂ b₀ rfl)
  have q := homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := Edge.id x) (e₁₂ := Edge.id x)
    (e₀₂ := g) d d₂ d₀ k.symm)
  rw [homMk_id,Category.comp_id] at p q
  exact p.trans q.symm

def edgeOf {x y : Vertex C} (a : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y) : Edge x y :=
  Edge.mk (readSimplex a) (readEnd a x 0 s) (readEnd a y 1 t)

lemma compId [C.Quasicategory] {x y : Vertex C}
    (h : Contractible (mappingSpace x x)) (a b : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y)
    (p : b ≫ src C = SSet.const y) (q : b ≫ tgt C = SSet.const x) :
    homMk (edgeOf a s t) ≫ homMk (edgeOf b p q) = 𝟙 _ := by
  obtain ⟨v,l,r⟩ := Comparison.compose a b (t.trans p.symm)
  have u := (faceEnds v).1.trans (by rw [l,s] : (v ≫ edgeRestriction C 2) ≫ src C = SSet.const x)
  have w := (faceEnds v).2.1.trans (by rw [r,q] : (v ≫ edgeRestriction C 0) ≫ tgt C = SSet.const x)
  refine (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := edgeOf _ u w) (readSimplex v)
    ?_ ?_ (readFace v 1))).trans (endoHom h _ u w _ rfl)
  · rw [readFace,l]; rfl
  · rw [readFace,r]; rfl

lemma goodBetween [C.Quasicategory] (i : Fin 2) {x y : Vertex C}
    (u : Universal i x) (v : Universal i y) (a : pt ⟶ Arr C)
    (s : a ≫ atI i C = SSet.const x) (t : a ≫ atI i.rev C = SSet.const y) :
    Good (readSimplex a) := by
  obtain ⟨d,_⟩ := obtainArrow (v x)
  obtain ⟨p,q⟩ := endPair i y x d
  fin_cases i
  · exact (good_iff (edgeOf (x := x) (y := y) a s t)).mpr
      ⟨homMk (edgeOf (x := y) (y := x) _ p q),compId (u x) _ _ s t p q,compId (v y) _ _ p q s t⟩
  · exact (good_iff (edgeOf (x := y) (y := x) a t s)).mpr
      ⟨homMk (edgeOf (x := x) (y := y) _ q p),compId (v y) _ _ t s q p,compId (u x) _ _ q p t s⟩

lemma moveUniversal [C.Quasicategory] (i : Fin 2) {x y : Vertex C}
    (a : pt ⟶ Arr C) (s : a ≫ atI i C = SSet.const x)
    (t : a ≫ atI i.rev C = SSet.const y)
    (h : Good (readSimplex a)) (u : Universal i x) : Universal i y := by
  fin_cases i
  · exact moveInitial a s t h u
  · exact moveTerminal a t s h u

lemma detectUniversal [C.Quasicategory] (i : Fin 2)
    {ι : Type u} {Y : ι → SSet.{u}} [∀ j, (Y j).Quasicategory] (p : ∀ j, C ⟶ Y j)
    (hp : ∀ e : C _⦋1⦌, (∀ j, Good ((p j).app _ e)) → Good e)
    (x : Vertex C) (hx : Universal i x) (h : ∀ j, Universal i ((p j).app _ x))
    (y : Vertex C) : Universal i y ↔ ∀ j, Universal i ((p j).app _ y) := by
  obtain ⟨d,_⟩ := obtainArrow (hx y)
  obtain ⟨s,t⟩ := endPair i x y d
  let a := d ≫ incl i x y
  have l (j) : (a ≫ act (p j)) ≫ atI i _ = SSet.const ((p j).app _ x) := by
    unfold a; rw [atI,ev,s,const_comp]
  have r (j) : (a ≫ act (p j)) ≫ atI i.rev _ = SSet.const ((p j).app _ y) := by
    unfold a; rw [atI,ev,t,const_comp]
  constructor
  · intro hy j
    apply moveUniversal i _ (l j) (r j) _ (h j)
    rw [readAct]
    exact good_map _ (goodBetween i hx hy a s t)
  · intro hy
    apply moveUniversal i a s t _ hx
    apply hp
    intro j
    rw [← readAct]
    exact goodBetween i (h j) (hy j) _ (l j) (r j)

lemma limitDetection [C.Quasicategory] (f : J ⟶ Mapping K C)
    (x : Vertex (cones f)) (hx : IsLimit f x)
    (h : ∀ k : Vertex K, IsLimit _ ((mapCone f (evaluate C k)).app _ x))
    (c : Vertex (cones f)) :
    IsLimit f c ↔ ∀ k : Vertex K, ∃ d, imageCone (evaluate _ k) f c d ∧
      IsLimit (f ≫ evaluate _ k) d := by
  simp only [imageCone_iff]
  have : (cones f).Quasicategory := pathsQuasi _ _
  have : ∀ k : Vertex K, (cones (f ≫ evaluate C k)).Quasicategory := fun _ => pathsQuasi _ _
  refine detectUniversal 1 (fun k => mapCone f (evaluate C k)) ?_ x hx h c
  intro e he
  apply pathsGood
  apply detect
  intro k
  exact good_map (base (diagonal J C) (fixedDiagram (f ≫ evaluate C k))) (he k)

lemma colimitDetection [C.Quasicategory] (f : J ⟶ Mapping K C)
    (x : Vertex (cocones f)) (hx : IsColimit f x)
    (h : ∀ k : Vertex K, IsColimit _ ((mapCocone f (evaluate C k)).app _ x))
    (c : Vertex (cocones f)) :
    IsColimit f c ↔ ∀ k : Vertex K, ∃ d, imageCocone (evaluate _ k) f c d ∧
      IsColimit (f ≫ evaluate _ k) d := by
  simp only [imageCocone_iff]
  have : (cocones f).Quasicategory := pathsQuasi _ _
  have : ∀ k : Vertex K, (cocones (f ≫ evaluate C k)).Quasicategory := fun _ => pathsQuasi _ _
  refine detectUniversal 0 (fun k => mapCocone f (evaluate C k)) ?_ x hx h c
  intro e he
  apply pathsGood
  apply detect
  intro k
  exact good_map (base (fixedDiagram (f ≫ evaluate C k)) (diagonal J C)) (he k)

def Joint (f : J ⟶ Mapping K C) : Prop :=
  (∃ c, IsLimit f c ∧ ∀ k : Vertex K, IsLimit _ ((mapCone f (evaluate C k)).app _ c)) ∧
  (∃ c, IsColimit f c ∧ ∀ k : Vertex K, IsColimit _ ((mapCocone f (evaluate C k)).app _ c))

theorem pointwiseOfJoint
    (h : ∀ K : SSet.{u+1}, Small.{u} K.N → ∀ J : SSet.{u+1}, Small.{u} J.N →
      ∀ f : J ⟶ Mapping K Spaces.{u}, Joint f) : MappingPointwise.Expected.pointwise.{u} := by
  have : Spaces.{u}.Quasicategory := spaces.1
  intro K hK
  refine ⟨?_,?_,?_⟩
  · intro J hJ f
    obtain ⟨c,hc,_⟩ := (h K hK J hJ f).1
    exact ⟨c,hc⟩
  · intro J hJ f
    obtain ⟨c,hc,_⟩ := (h K hK J hJ f).2
    exact ⟨c,hc⟩
  · intro J hJ f
    obtain ⟨⟨a,l,r⟩,⟨b,s,t⟩⟩ := h K hK J hJ f
    exact ⟨limitDetection f a l r,colimitDetection f b s t⟩

end GeoVolumeTwo.MotMappingPointwise

namespace GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingPointwise Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet
variable {A C U T : SSet.{u}}

def sideIndex (i : Fin 2) : Fin 3 := if i = 0 then 2 else 0

lemma flipDeg (i : Fin 2) (a : T ⟶ Arr C) :
    (Pointwise.flip T C 2).symm (deg i a) =
      (Mapping T C).σ i ((Pointwise.flip T C 1).symm a) := by
  apply (Pointwise.flip T C 2).injective
  rw [Equiv.apply_symm_apply,Pointwise.flip_def,← stdSimplex.σ_comp_yonedaEquiv_symm,
    uncurry_natural_left]
  obtain ⟨e,rfl⟩ := (Pointwise.flip T C 1).surjective a
  rw [Equiv.symm_apply_apply,deg,Pointwise.flip_def,uncurry_curry]
  rfl

/-- Paste the supplied homotopy of diagonals to a triangle relative to the parameter boundary. -/
lemma rectifyRaw [A.Quasicategory] [C.Quasicategory] (p : A ⟶ C) [InnerFibration p]
    (i : Fin 2) (a b : A _⦋2⦌) (v : C _⦋2⦌)
    (s : A.δ 1 a = A.δ (sideIndex i.rev) b)
    (k : A.δ (sideIndex i) b = A.δ (sideIndex i) (A.σ i (A.δ (sideIndex i) a)))
    (l : p.app _ a = v) (r : p.app _ b = C.σ i (C.δ 1 v)) :
    ∃ d : A _⦋2⦌, A.δ (sideIndex i) d = A.δ (sideIndex i) a ∧
      A.δ (sideIndex i.rev) d = A.δ (sideIndex i.rev) a ∧
      A.δ 1 d = A.δ 1 b ∧ p.app _ d = v := by
  fin_cases i
  · change A.δ 2 b = A.δ 2 (A.σ 0 (A.δ 2 a)) at k
    change p.app _ b = C.σ 0 (C.δ 1 v) at r
    obtain ⟨z,h₀,h₂,h₃,hp⟩ := lift31 p (C.σ 0 v) a b (A.σ 0 (A.δ 2 a))
      s (δ_comp_σ_self_apply 0 _).symm k
      (l.trans (δ_comp_σ_self_apply 0 _).symm)
      (r.trans (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).symm)
      (by rw [σ_naturality_apply,δ_naturality_apply,l]; exact
        (δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) _).symm)
    refine ⟨A.δ 1 z,?_,?_,?_,?_⟩
    · exact (δ_comp_δ_apply (i := 1) (j := 2) (by decide) z).symm.trans
        ((congrArg (A.δ 1) h₃).trans (δ_comp_σ_succ_apply 0 _))
    · exact (δ_comp_δ_apply (i := 0) (j := 0) (by decide) z).trans (congrArg (A.δ 0) h₀)
    · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).symm.trans (congrArg (A.δ 1) h₂)
      -- diagonal is 03
    · rw [δ_naturality_apply,hp]; exact δ_comp_σ_succ_apply 0 _
  · change A.δ 0 b = A.δ 0 (A.σ 1 (A.δ 0 a)) at k
    change p.app _ b = C.σ 1 (C.δ 1 v) at r
    obtain ⟨z,h₀,h₁,h₃,hp⟩ := lift32 p (C.σ 2 v) (A.σ 1 (A.δ 0 a)) b a
      k.symm (δ_comp_σ_succ_apply 1 _) s.symm
      (by rw [σ_naturality_apply,δ_naturality_apply,l]; exact
        (δ_comp_σ_of_le_apply (i := 0) (j := 1) (by decide) _).symm)
      (r.trans (δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) _).symm)
      (l.trans (δ_comp_σ_succ_apply 2 _).symm)
    refine ⟨A.δ 2 z,?_,?_,?_,?_⟩
    · exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) z).trans
        ((congrArg (A.δ 1) h₀).trans (δ_comp_σ_self_apply 1 _))
    · exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) z).symm.trans (congrArg (A.δ 2) h₃)
    · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).trans (congrArg (A.δ 1) h₁)
    · rw [δ_naturality_apply,hp]; exact δ_comp_σ_self_apply 2 _

/-- Reverse a homotopy that fixes the relevant endpoint by filling a tetrahedron. -/
lemma reverseRaw [A.Quasicategory] [C.Quasicategory] (p : A ⟶ C) [InnerFibration p]
    (i : Fin 2) (b : A _⦋2⦌) (v : C _⦋1⦌)
    (k : A.δ (sideIndex i) b = A.σ 0 (A.δ i.rev (A.δ (sideIndex i.rev) b)))
    (r : p.app _ b = C.σ i v) :
    ∃ d : A _⦋2⦌, A.δ (sideIndex i) d = A.δ (sideIndex i) b ∧
      A.δ (sideIndex i.rev) d = A.δ 1 b ∧
      A.δ 1 d = A.δ (sideIndex i.rev) b ∧ p.app _ d = C.σ i v := by
  fin_cases i
  · change A.δ 2 b = A.σ 0 (A.δ 1 (A.δ 0 b)) at k
    change p.app _ b = C.σ 0 v at r
    have hv : p.app _ (A.δ 0 b) = v := by rw [δ_naturality_apply,r]; exact δ_comp_σ_self_apply 0 _
    have hv' : p.app _ (A.δ 2 b) = C.δ 2 (C.σ 0 v) := by rw [δ_naturality_apply,r]
    obtain ⟨z,h₀,h₁,h₃,hp⟩ := lift32 p (C.σ 0 (C.σ 0 v)) b (A.σ 0 (A.δ 0 b))
      (A.σ 0 (A.δ 2 b)) (δ_comp_σ_self_apply 0 _).symm (δ_comp_σ_self_apply 0 _).symm
      ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) (A.δ 0 b)).trans
        (k.symm.trans (δ_comp_σ_succ_apply 0 _).symm))
      (r.trans (δ_comp_σ_self_apply 0 _).symm)
      (by rw [σ_naturality_apply,hv]; exact (δ_comp_σ_succ_apply 0 _).symm)
      (by rw [σ_naturality_apply,hv']; exact
        (δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) _).symm)
    refine ⟨A.δ 2 z,?_,?_,?_,?_⟩
    · exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) z).symm.trans
        ((congrArg (A.δ 2) h₃).trans ((δ_comp_σ_of_gt_apply (i := 1) (j := 0)
          (by decide) (A.δ 2 b)).trans (by rw [k]; rw [show A.δ 1 (A.σ 0 (A.δ 1 (A.δ 0 b))) =
            A.δ 1 (A.δ 0 b) from δ_comp_σ_succ_apply 0 _]; exact k.symm)))
    · exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) z).trans (congrArg (A.δ 1) h₀)
    · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).trans
        ((congrArg (A.δ 1) h₁).trans (δ_comp_σ_succ_apply 0 _))
    · rw [δ_naturality_apply,hp]
      exact (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) (C.σ 0 v)).trans
        (congrArg (C.σ 0) (δ_comp_σ_succ_apply 0 _))
  · change A.δ 0 b = A.σ 0 (A.δ 0 (A.δ 2 b)) at k
    change p.app _ b = C.σ 1 v at r
    have hv : p.app _ (A.δ 2 b) = v := by rw [δ_naturality_apply,r]; exact δ_comp_σ_succ_apply 1 _
    have hv' : p.app _ (A.δ 0 b) = C.δ 0 (C.σ 1 v) := by rw [δ_naturality_apply,r]
    obtain ⟨z,h₀,h₂,h₃,hp⟩ := lift31 p (C.σ 2 (C.σ 1 v)) (A.σ 1 (A.δ 0 b))
      (A.σ 1 (A.δ 2 b)) b ((δ_comp_σ_self_apply 1 _).trans
        (k.trans (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) (A.δ 2 b)).symm))
      (δ_comp_σ_succ_apply 1 _) (δ_comp_σ_succ_apply 1 _)
      (by rw [σ_naturality_apply,hv']; exact
        (δ_comp_σ_of_le_apply (i := 0) (j := 1) (by decide) _).symm)
      (by rw [σ_naturality_apply,hv]; exact (δ_comp_σ_self_apply 2 _).symm)
      (r.trans (δ_comp_σ_succ_apply 2 _).symm)
    refine ⟨A.δ 1 z,?_,?_,?_,?_⟩
    · exact (δ_comp_δ_apply (i := 0) (j := 0) (by decide) z).trans
        ((congrArg (A.δ 0) h₀).trans ((δ_comp_σ_of_le_apply (i := 0) (j := 0)
          (by decide) (A.δ 0 b)).trans (by rw [k]; rw [show A.δ 0 (A.σ 0 (A.δ 0 (A.δ 2 b))) =
            A.δ 0 (A.δ 2 b) from δ_comp_σ_self_apply 0 _]; exact k.symm)))
    · exact (δ_comp_δ_apply (i := 1) (j := 2) (by decide) z).symm.trans (congrArg (A.δ 1) h₃)
    · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).symm.trans
        ((congrArg (A.δ 1) h₂).trans (δ_comp_σ_self_apply 1 _))
    · rw [δ_naturality_apply,hp]
      exact (δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) (C.σ 1 v)).trans
        (congrArg (C.σ 1) (δ_comp_σ_self_apply 1 _))

lemma rectify [C.Quasicategory] (j : U ⟶ T) [Mono j] (i : Fin 2)
    (a b : T ⟶ Tri C) (v : U ⟶ Tri C)
    (s : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1)
    (k : b ≫ edgeRestriction C (sideIndex i) =
      deg i (a ≫ edgeRestriction C (sideIndex i)) ≫ edgeRestriction C (sideIndex i))
    (l : j ≫ a = v) (r : j ≫ b = deg i (v ≫ edgeRestriction C 1)) :
    ∃ d : T ⟶ Tri C, d ≫ edgeRestriction C (sideIndex i) = a ≫ edgeRestriction C (sideIndex i) ∧
      d ≫ edgeRestriction C (sideIndex i.rev) = a ≫ edgeRestriction C (sideIndex i.rev) ∧
      d ≫ edgeRestriction C 1 = b ≫ edgeRestriction C (sideIndex i.rev) ∧ j ≫ d = v := by
  let p := (pre j).app C
  let X := Mapping T C
  let a' := (Pointwise.flip T C 2).symm a
  let b' := (Pointwise.flip T C 2).symm b
  let v' := (Pointwise.flip U C 2).symm v
  have hs : X.δ 1 a' = X.δ 1 b' := by unfold X a' b'; rw [face_flip,face_flip,s]
  have hk : X.δ (sideIndex i) b' = X.δ (sideIndex i) (X.σ i (X.δ (sideIndex i) a')) := by
    unfold X a' b'
    rw [face_flip,face_flip,← flipDeg,face_flip,k]
  have hl : p.app _ a' = v' := by unfold p a' v'; rw [pre_flip,l]
  have hr : p.app _ b' = (Mapping U C).σ i ((Mapping U C).δ 1 v') := by
    unfold p b' v'
    rw [pre_flip,r,flipDeg,face_flip]
  have hk' : X.δ (sideIndex i) b' = X.σ 0 (X.δ i.rev (X.δ (sideIndex i.rev) b')) := by
    fin_cases i
    · change X.δ 2 b' = X.δ 2 (X.σ 0 (X.δ 2 a')) at hk
      have u : X.δ 0 (X.δ 2 b') = X.δ 1 (X.δ 0 b') :=
        δ_comp_δ_apply (i := 0) (j := 1) (by decide) b'
      change X.δ 2 b' = X.σ 0 (X.δ 1 (X.δ 0 b'))
      rw [← u,hk,show X.δ 2 (X.σ 0 (X.δ 2 a')) = X.σ 0 (X.δ 1 (X.δ 2 a')) from
        δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _]
      exact congrArg (X.σ 0) (δ_comp_σ_self_apply 0 _).symm
    · change X.δ 0 b' = X.δ 0 (X.σ 1 (X.δ 0 a')) at hk
      have u : X.δ 0 (X.δ 2 b') = X.δ 1 (X.δ 0 b') :=
        δ_comp_δ_apply (i := 0) (j := 1) (by decide) b'
      change X.δ 0 b' = X.σ 0 (X.δ 0 (X.δ 2 b'))
      rw [u,hk,show X.δ 0 (X.σ 1 (X.δ 0 a')) = X.σ 0 (X.δ 0 (X.δ 0 a')) from
        δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) _]
      exact congrArg (X.σ 0) (δ_comp_σ_succ_apply 0 _).symm
  obtain ⟨b₁,e,f,g,h⟩ := reverseRaw p i b' _ hk' hr
  obtain ⟨d,m,n,o,w⟩ := rectifyRaw p i a' b₁ v' (hs.trans f.symm) (e.trans hk) hl h
  refine ⟨Pointwise.flip T C 2 d,?_,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,← face_flip]; exact m
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,← face_flip]; exact n
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,← face_flip]; exact o.trans g
  · rw [← flip_pre,w,Equiv.apply_symm_apply]

open Square
variable {f g : A ⟶ C}

lemma extendSquare [A.Quasicategory] [C.Quasicategory] (j : U ⟶ T) [Mono j] (i : Fin 2)
    (c : Vertex (paths f g)) (hc : Universal i c) (x : Vertex A)
    (d : U ⟶ between i (foot c) x) (w : U ⟶ Arr (Arr C))
    (l : w ≫ act (src C) = (d ≫ incl i (foot c) x) ≫ act f)
    (r : w ≫ act (tgt C) = (d ≫ incl i (foot c) x) ≫ act g)
    (s : w ≫ atI i _ = SSet.const (bar c))
    (z : T ⟶ fiberAt f g x)
    (t : w ≫ atI i.rev _ = j ≫ z ≫ inc f g x) :
    ∃ (d' : T ⟶ between i (foot c) x) (w' : T ⟶ Arr (Arr C)), j ≫ d' = d ∧ j ≫ w' = w ∧
      w' ≫ act (src C) = (d' ≫ incl i (foot c) x) ≫ act f ∧
      w' ≫ act (tgt C) = (d' ≫ incl i (foot c) x) ≫ act g ∧
      w' ≫ atI i _ = SSet.const (bar c) ∧ w' ≫ atI i.rev _ = z ≫ inc f g x := by
  have : (paths f g).Quasicategory := pathsQuasi _ _
  have : (fiberAt f g x).KanComplex := mappingKan _ _
  have hq : Mot.Kan.Trivial (q i c x) := by
    fin_cases i
    · exact qColim (intoPaths f g x) c hc
    · exact qLim (intoPaths f g x) c hc
  obtain ⟨p,hp⟩ := projection i c x
  obtain ⟨a,u,v⟩ := realize (show Projects p from hp) d w l r s
  have sq : CommSq a j (q i c x) z := by
    constructor
    apply mapExt
    change (a ≫ q i c x) ≫ inc f g x = (j ≫ z) ≫ inc f g x
    rw [Category.assoc,Category.assoc,← (wEnds i c x).2,← Category.assoc,v,t]
  have : HasLiftingProperty j (q i c x) := hq _ (show Mono j by infer_instance)
  refine ⟨sq.lift ≫ p,sq.lift ≫ W i c x,by rw [← Category.assoc,sq.fac_left,u],
    by rw [← Category.assoc,sq.fac_left,v],?_,?_,?_,?_⟩
  · rw [Category.assoc,Category.assoc sq.lift p,hp,Category.assoc sq.lift]; exact congrArg (sq.lift ≫ ·) (arrSides (arrow i c x)).1
  · rw [Category.assoc,Category.assoc sq.lift p,hp,Category.assoc sq.lift]; exact congrArg (sq.lift ≫ ·) (arrSides (arrow i c x)).2
  · rw [Category.assoc,(wEnds i c x).1,comp_const]
  · rw [Category.assoc,(wEnds i c x).2,← Category.assoc,sq.fac_right]

lemma triangleCol [A.Quasicategory] [C.Quasicategory] (j : U ⟶ T) [Mono j]
    (y : Vertex C) (g : A ⟶ C)
    (c : Vertex (paths (SSet.const y) g)) (hc : Universal 0 c) (x : Vertex A)
    (d : U ⟶ mappingSpace (foot c) x) (v : U ⟶ Tri C)
    (l : v ≫ edgeRestriction C 2 = SSet.const (bar c))
    (r : v ≫ edgeRestriction C 0 = (d ≫ forgetEndpoints _ _) ≫ act g)
    (z : T ⟶ fiberAt (SSet.const y) g x)
    (t : v ≫ edgeRestriction C 1 = j ≫ z ≫ inc (SSet.const y) g x) :
    ∃ (d' : T ⟶ mappingSpace (foot c) x) (a : T ⟶ Tri C), j ≫ d' = d ∧ j ≫ a = v ∧
      a ≫ edgeRestriction C 2 = SSet.const (bar c) ∧
      a ≫ edgeRestriction C 0 = (d' ≫ forgetEndpoints _ _) ≫ act g ∧
      a ≫ edgeRestriction C 1 = z ≫ inc (SSet.const y) g x := by
  let b := v ≫ edgeRestriction C 1
  have bs : b ≫ src C = SSet.const y := by
    unfold b; rw [(faceEnds v).1,l,(barEnds c _).1,comp_const]
  obtain ⟨w,h₀,h₁⟩ := Square.glue v (deg 0 b) (degId 0 b 1 (.inr rfl)).symm
  obtain ⟨d',w',u,m,L,R,S,H⟩ := extendSquare j 0 c hc x d w
    (by rw [← left,h₁]; exact degConst 0 b _ y 2 bs (.inl ⟨rfl,rfl⟩))
    (by rw [← right,h₀]; exact r) (by change w ≫ src _ = _; rw [← bottom,h₀,l])
    z (by change w ≫ tgt _ = _; rw [← top,h₁,degId 0 b 0 (.inl rfl)]; exact t)
  have B : tri w' 0 ≫ edgeRestriction C 2 = SSet.const (bar c) := (bottom w').trans S
  have E : tri w' 1 ≫ edgeRestriction C 2 = deg 0 (tri w' 0 ≫ edgeRestriction C 2) ≫ edgeRestriction C 2 := by
    rw [left,L,B]
    exact (degConst 0 _ _ y 2 (by rw [atI,(barEnds c _).1,comp_const]) (.inl ⟨rfl,rfl⟩)).symm
  obtain ⟨a,a₂,a₀,a₁,ja⟩ := rectify j 0 (tri w' 0) (tri w' 1) v (seam w') E
    (by rw [← triPre,m,h₀]) (by rw [← triPre,m,h₁])
  exact ⟨d',a,u,ja,a₂.trans B,a₀.trans ((right w').trans R),a₁.trans ((top w').trans H)⟩

lemma triangleLim [A.Quasicategory] [C.Quasicategory] (j : U ⟶ T) [Mono j]
    (y : Vertex C) (f : A ⟶ C)
    (c : Vertex (paths f (SSet.const y))) (hc : Universal 1 c) (x : Vertex A)
    (d : U ⟶ mappingSpace x (foot c)) (v : U ⟶ Tri C)
    (l : v ≫ edgeRestriction C 0 = SSet.const (bar c))
    (r : v ≫ edgeRestriction C 2 = (d ≫ forgetEndpoints _ _) ≫ act f)
    (z : T ⟶ fiberAt f (SSet.const y) x)
    (t : v ≫ edgeRestriction C 1 = j ≫ z ≫ inc f (SSet.const y) x) :
    ∃ (d' : T ⟶ mappingSpace x (foot c)) (a : T ⟶ Tri C), j ≫ d' = d ∧ j ≫ a = v ∧
      a ≫ edgeRestriction C 0 = SSet.const (bar c) ∧
      a ≫ edgeRestriction C 2 = (d' ≫ forgetEndpoints _ _) ≫ act f ∧
      a ≫ edgeRestriction C 1 = z ≫ inc f (SSet.const y) x := by
  let b := v ≫ edgeRestriction C 1
  have bt : b ≫ tgt C = SSet.const y := by
    unfold b; rw [(faceEnds v).2.1,l,(barEnds c _).2,comp_const]
  obtain ⟨w,h₀,h₁⟩ := Square.glue (deg 1 b) v (degId 1 b 1 (.inl rfl))
  obtain ⟨d',w',u,m,L,R,S,H⟩ := extendSquare j 1 c hc x d w
    (by rw [← left,h₁]; exact r)
    (by rw [← right,h₀]; exact degConst 1 b _ y 0 bt (.inr ⟨rfl,rfl⟩))
    (by change w ≫ tgt _ = _; rw [← top,h₁,l])
    z (by change w ≫ src _ = _; rw [← bottom,h₀,degId 1 b 2 (.inr rfl)]; exact t)
  have B : tri w' 1 ≫ edgeRestriction C 0 = SSet.const (bar c) := (top w').trans S
  have E : tri w' 0 ≫ edgeRestriction C 0 = deg 1 (tri w' 1 ≫ edgeRestriction C 0) ≫ edgeRestriction C 0 := by
    rw [right,R,B]
    exact (degConst 1 _ _ y 0 (by rw [atI,(barEnds c _).2,comp_const]) (.inr ⟨rfl,rfl⟩)).symm
  obtain ⟨a,a₀,a₂,a₁,ja⟩ := rectify j 1 (tri w' 1) (tri w' 0) v (seam w').symm E
    (by rw [← triPre,m,h₁]) (by rw [← triPre,m,h₀])
  exact ⟨d',a,u,ja,a₀.trans B,a₂.trans ((left w').trans L),a₁.trans ((bottom w').trans H)⟩

/-- A relative family of arrows over a family in the diagram category.
The cocone at the source is initial, and the other cocone is arbitrary. -/
lemma edgeCol [A.Quasicategory] [C.Quasicategory] (j : U ⟶ T) [Mono j]
    (g : A ⟶ C) {y z : Vertex C}
    (c : Vertex (paths (SSet.const y) g)) (hc : Universal 0 c)
    (b : Vertex (paths (SSet.const z) g))
    (e : T ⟶ Arr C) (s : e ≫ src C = SSet.const y) (t : e ≫ tgt C = SSet.const z)
    (d : U ⟶ mappingSpace (foot c) (foot b)) (w : U ⟶ Arr (Arr C))
    (l : w ≫ act (src C) = j ≫ e)
    (r : w ≫ act (tgt C) = (d ≫ forgetEndpoints _ _) ≫ act g)
    (m : w ≫ src (Arr C) = SSet.const (bar c))
    (n : w ≫ tgt (Arr C) = SSet.const (bar b)) :
    ∃ (d' : T ⟶ mappingSpace (foot c) (foot b)) (w' : T ⟶ Arr (Arr C)),
      j ≫ d' = d ∧ j ≫ w' = w ∧ w' ≫ act (src C) = e ∧
      w' ≫ act (tgt C) = (d' ≫ forgetEndpoints _ _) ≫ act g ∧
      w' ≫ src (Arr C) = SSet.const (bar c) ∧ w' ≫ tgt (Arr C) = SSet.const (bar b) := by
  obtain ⟨a,u,v,h⟩ := liftSpine j e (SSet.const (bar b)) (tri w 1)
    (by rw [t,(barEnds b _).1,comp_const]) ((left w).trans l)
    (by rw [top,n,comp_const])
  let p := restrictTo (x := (SSet.const y).app _ (foot b)) (y := g.app _ (foot b))
    (a ≫ edgeRestriction C 1)
    (by rw [(faceEnds a).1,u,s,constVertex])
    (by rw [(faceEnds a).2.1,v,(barEnds b _).2,const_comp])
  obtain ⟨d',a',k,k',u',v',h'⟩ := triangleCol j y g c hc (foot b) d (tri w 0)
    ((bottom w).trans m) ((right w).trans r) p
    (by change _ = j ≫ a ≫ edgeRestriction C 1; rw [← Category.assoc,h,seam])
  obtain ⟨w',p₀,p₁⟩ := Square.glue a' a h'
  refine ⟨d',w',k,?_,by rw [← left,p₁,u],by rw [← right,p₀,v'],
    by rw [← bottom,p₀,u'],by rw [← top,p₁,v]⟩
  apply Square.ext
  · rw [triPre,p₀,k']
  · rw [triPre,p₁,h]

/-- The dual lifting property with terminal cone at the target. -/
lemma edgeLim [A.Quasicategory] [C.Quasicategory] (j : U ⟶ T) [Mono j]
    (g : A ⟶ C) {y z : Vertex C}
    (c : Vertex (paths g (SSet.const z))) (hc : Universal 1 c)
    (b : Vertex (paths g (SSet.const y)))
    (e : T ⟶ Arr C) (s : e ≫ src C = SSet.const y) (t : e ≫ tgt C = SSet.const z)
    (d : U ⟶ mappingSpace (foot b) (foot c)) (w : U ⟶ Arr (Arr C))
    (l : w ≫ act (src C) = (d ≫ forgetEndpoints _ _) ≫ act g)
    (r : w ≫ act (tgt C) = j ≫ e)
    (m : w ≫ src (Arr C) = SSet.const (bar b))
    (n : w ≫ tgt (Arr C) = SSet.const (bar c)) :
    ∃ (d' : T ⟶ mappingSpace (foot b) (foot c)) (w' : T ⟶ Arr (Arr C)),
      j ≫ d' = d ∧ j ≫ w' = w ∧ w' ≫ act (src C) = (d' ≫ forgetEndpoints _ _) ≫ act g ∧
      w' ≫ act (tgt C) = e ∧ w' ≫ src (Arr C) = SSet.const (bar b) ∧
      w' ≫ tgt (Arr C) = SSet.const (bar c) := by
  obtain ⟨a,u,v,h⟩ := liftSpine j (SSet.const (bar b)) e (tri w 0)
    (by rw [s,(barEnds b _).2,comp_const]) (by rw [bottom,m,comp_const]) ((right w).trans r)
  let p := restrictTo (x := g.app _ (foot b)) (y := (SSet.const z).app _ (foot b))
    (a ≫ edgeRestriction C 1)
    (by rw [(faceEnds a).1,u,(barEnds b _).1,const_comp])
    (by rw [(faceEnds a).2.1,v,t,constVertex])
  obtain ⟨d',a',k,k',u',v',h'⟩ := triangleLim j z g c hc (foot b) d (tri w 1)
    ((top w).trans n) ((left w).trans l) p
    (by change _ = j ≫ a ≫ edgeRestriction C 1; rw [← Category.assoc,h,seam])
  obtain ⟨w',p₀,p₁⟩ := Square.glue a a' h'.symm
  refine ⟨d',w',k,?_,by rw [← left,p₁,v'],by rw [← right,p₀,v],
    by rw [← bottom,p₀,u],by rw [← top,p₁,u']⟩
  apply Square.ext
  · rw [triPre,p₀,h]
  · rw [triPre,p₁,k']

end GeoVolumeTwo.MotMappingPointwise
namespace GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet SSet.HomotopyCategory Pointwise.Dec
variable {A C D R : SSet.{u}}

lemma dropReflect [C.Quasicategory] (e : (dec C) _⦋1⦌)
    (h : Good ((drop C).app _ e)) : Good e := by
  let p := drop C
  have aux {x y : Vertex (dec C)} (b : Edge x y) (hb : Good (p.app _ b.edge)) :
      ∃ d : Edge y x, homMk d ≫ homMk b = 𝟙 _ := by
    obtain ⟨T,_,u,v,_⟩ := makeInverse hb
    let k := (dec C).σ 0 y
    let a : Fin 3 → (dec C) _⦋1⦌ := ![b.edge,k,b.edge]
    obtain ⟨z,w,_⟩ := dropOver (n := 0) (i := 2) (by decide) a (C.δ 0 T) (by
      intro i j hi hj hij
      fin_cases i <;> fin_cases j <;> try contradiction
      exact b.tgt_eq.trans (δ_comp_σ_self_apply 0 _).symm)
      (by
        intro j hj
        fin_cases j
        · exact u.symm
        · change p.app _ ((dec C).σ 0 y) = C.δ 1 (C.δ 0 T)
          rw [σ_naturality_apply,v,← δ_naturality_apply,b.tgt_eq]
        · contradiction)
    have z₀ : (dec C).δ 0 z = b.edge := w 0 (by decide)
    have z₁ : (dec C).δ 1 z = (dec C).σ 0 y := w 1 (by decide)
    let d : Edge y x := Edge.mk ((dec C).δ 2 z)
      ((δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).trans
        ((congrArg ((dec C).δ 1) z₁).trans (δ_comp_σ_succ_apply 0 _)))
      ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) z).trans
        ((congrArg ((dec C).δ 1) z₀).trans b.src_eq))
    exact ⟨d,(homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := Edge.id y) z rfl z₀ z₁)).trans
      (homMk_id _)⟩
  obtain ⟨d,l⟩ := aux (Edge.mk' e) h
  let F := mapHomotopyCategory p
  have : IsIso (F.map (homMk (Edge.mk' e))) := (good_iff ((Edge.mk' e).map p)).mp h
  have k : Good (p.app _ d.edge) := by
    apply (good_iff (d.map p)).mpr
    change IsIso (F.map (homMk d))
    have w : F.map (homMk d) = inv (F.map (homMk (Edge.mk' e))) := by
      rw [← cancel_mono (F.map (homMk (Edge.mk' e))),← F.map_comp,l,F.map_id,IsIso.inv_hom_id]
    rw [w]; infer_instance
  obtain ⟨a,t⟩ := aux d k
  have eq : homMk a = homMk (Edge.mk' e) := by
    rw [← Category.comp_id (homMk a),← l,← Category.assoc,t,Category.id_comp]
  exact ⟨homMk d,by rw [← eq,t],l⟩

/-- A first outer horn whose last face becomes degenerate at zero under
an equivalence-reflecting projection. -/
lemma zeroLift (n : ℕ) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D)
    [InnerFibration p] (r : C ⟶ R) (hr : ∀ e : C _⦋1⦌, Good (r.app _ e) → Good e)
    (x : Fin (n+3) → C _⦋n+1⦌) (y : D _⦋n+2⦌)
    (k : Compat 0 x) (w : ∀ j, j ≠ 0 → p.app _ (x j) = D.δ j y)
    (u : R _⦋n⦌) (hu : r.app _ (x (Fin.last _)) = R.σ 0 u) :
    ∃ z : C _⦋n+2⦌, (∀ j, j ≠ 0 → C.δ j z = x j) ∧ p.app _ z = y := by
  induction n generalizing C D with
  | zero =>
    have he : Good (x 2) := hr _ (hu.symm ▸ goodConstant R u)
    obtain ⟨z,a,b,c⟩ := relativeTwo p (x 2) (x 1) he
      (k 1 2 (by decide) (by decide) (by decide)) y (w 2 (by decide)).symm (w 1 (by decide)).symm
    exact ⟨z,by intro j hj; fin_cases j; contradiction; exact b; exact a,c⟩
  | succ n ih =>
    let a : Fin (n+3) → (dec C) _⦋n+1⦌ := fun j => x j.castSucc
    let b : (fiberProduct p (drop D)) _⦋n+2⦌ :=
      ⟨(x (Fin.last _),y),w (Fin.last _) (by simp)⟩
    have hw (j : Fin (n+3)) (hj : j ≠ 0) :
        (drop C).app _ (a j) = C.δ j (x (Fin.last _)) :=
      k j.castSucc (Fin.last _) (by simpa) (by simp) (Fin.castSucc_lt_last _)
    have ha : Compat (C := dec C) 0 a := by
      intro j l hj hl e
      rw [face,face]
      exact k j.castSucc l.castSucc (by simpa) (by simpa) (Fin.castSucc_lt_castSucc_iff.mpr e)
    have he : (drop C ≫ r).app _ (a (Fin.last _)) = R.σ 0 (R.δ (Fin.last _) u) := by
      rw [NatTrans.comp_app,ConcreteCategory.comp_apply,hw _ (by simp),δ_naturality_apply,hu]
      exact δ_comp_σ_of_gt_apply (i := Fin.last _) (j := 0) (by change 0 < Fin.last (n+1); exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)) _
    obtain ⟨z,hz,hp⟩ := ih (relative p) (drop C ≫ r)
      (fun e h => dropReflect e (hr _ h)) a b ha (by
        intro j hj
        exact Subtype.ext (Prod.ext (hw j hj) ((w j.castSucc (by simpa)).trans (face D j y).symm))) _ he
    refine ⟨z,?_,congrArg (fun t => t.val.2) hp⟩
    intro j hj
    induction j using Fin.lastCases with
    | last => exact congrArg (fun t => t.val.1) hp
    | cast j => exact (face C j z).symm.trans (hz j (by simpa using hj))

namespace Border
open SimplexCategory
variable {n : ℕ}

def cut (n : ℕ) (i : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ :=
  Hom.mk ⟨fun j => if j.val < i then 0 else 1, by
    intro j k h
    dsimp
    split_ifs <;> omega⟩

abbrev Miss {m : SimplexCategory} (a : m ⟶ ⦋n⦌) := ¬ Function.Surjective a.toOrderHom
abbrev Tube (n : ℕ) (C : SSet.{u}) := (Δ[1] ⊗ (∂Δ[n] : SSet.{u}) ⟶ C)
def value (H : Tube n C) {m : SimplexCategory} (a : m ⟶ ⦋n⦌) (t : m ⟶ ⦋1⦌)
    (h : Miss a) : C.obj (Opposite.op m) :=
  H.app _ (stdSimplex.objEquiv.symm t,⟨stdSimplex.objEquiv.symm a,h⟩)

lemma missPre {m l : SimplexCategory} {a : m ⟶ ⦋n⦌} (h : Miss a) (f : l ⟶ m) :
    Miss (f ≫ a) := fun k => h (Function.Surjective.of_comp (f := a.toOrderHom) (g := f.toOrderHom) k)

lemma valuePre (H : Tube n C) {m l : SimplexCategory} (a : m ⟶ ⦋n⦌)
    (t : m ⟶ ⦋1⦌) (h : Miss a) (f : l ⟶ m) :
    C.map f.op (value H a t h) = value H (f ≫ a) (f ≫ t) (missPre h f) :=
  (NatTrans.naturality_apply H f.op ((stdSimplex.objEquiv.symm t,
    ⟨stdSimplex.objEquiv.symm a,h⟩) : (Δ[1] ⊗ (∂Δ[n] : SSet.{u})).obj (Opposite.op m))).symm

def Fits (H : Tube n C) {m : SimplexCategory} (a : m ⟶ ⦋n⦌) (t : m ⟶ ⦋1⦌)
    (x : C.obj (Opposite.op m)) :=
  ∀ ⦃l : SimplexCategory⦄ (f : l ⟶ m) (h : Miss (f ≫ a)),
    C.map f.op x = value H (f ≫ a) (f ≫ t) h

lemma fitsValue (H : Tube n C) {m : SimplexCategory} (a : m ⟶ ⦋n⦌)
    (t : m ⟶ ⦋1⦌) (h : Miss a) : Fits H a t (value H a t h) :=
  fun {_} f _ => valuePre H a t h f

lemma Fits.pre {H : Tube n C} {m l : SimplexCategory} {a : m ⟶ ⦋n⦌} {t : m ⟶ ⦋1⦌}
    {x : C.obj (Opposite.op m)} (h : Fits H a t x) (f : l ⟶ m) :
    Fits H (f ≫ a) (f ≫ t) (C.map f.op x) := by
  intro k g w
  rw [← ConcreteCategory.comp_apply,← C.map_comp,← op_comp]
  exact h (g ≫ f) w

lemma Fits.eq {H : Tube n C} {m : SimplexCategory} {a : m ⟶ ⦋n⦌} {t : m ⟶ ⦋1⦌}
    {x : C.obj (Opposite.op m)} (h : Fits H a t x) (w : Miss a) : x = value H a t w := by
  have z := h (𝟙 _) w
  rw [op_id,C.map_id] at z
  exact z.trans (congrArg (H.app _) (Prod.ext (congrArg stdSimplex.objEquiv.symm (Category.id_comp t)) (Subtype.ext (congrArg stdSimplex.objEquiv.symm (Category.id_comp a)))))

lemma cutSucc (i : Fin (n+1)) :
    δ i.succ ≫ Prism.time i = cut n (i.val+1) := by
  ext j : 3
  change (if (i.succ.succAbove j).val ≤ i.val then (0 : Fin 2) else 1) =
    (if j.val < i.val + 1 then 0 else 1)
  unfold Fin.succAbove
  split_ifs <;> simp_all <;> try omega

lemma cutCast (i : Fin (n+1)) :
    δ i.castSucc ≫ Prism.time i = cut n i.val := by
  ext j : 3
  change (if (i.castSucc.succAbove j).val ≤ i.val then (0 : Fin 2) else 1) =
    (if j.val < i.val then 0 else 1)
  unfold Fin.succAbove
  split_ifs <;> simp_all
  omega

lemma missFace (i : Fin (n+1)) (j : Fin (n+2)) (h : j ≠ i.castSucc) (g : j ≠ i.succ) :
    Miss (δ j ≫ σ i) := by
  intro surj
  have inj := Finite.injective_iff_surjective.mpr surj
  obtain ⟨a,ha⟩ := (Fin.exists_succAbove_eq_iff).mpr h.symm
  obtain ⟨b,hb⟩ := (Fin.exists_succAbove_eq_iff).mpr g.symm
  have eq : a = b := inj (by
    change i.predAbove (j.succAbove a) = i.predAbove (j.succAbove b)
    rw [ha,hb]; simp)
  subst b; exact Fin.castSucc_lt_succ.ne (ha.symm.trans hb)

lemma smallMiss {m : SimplexCategory} {a : m ⟶ ⦋n⦌} (h : m.len < n) : Miss a := by
  intro k
  have := Fintype.card_le_of_surjective _ k
  simp at this
  omega

lemma compatible {H : Tube (n+1) C} (i : Fin (n+2)) (x : Fin (n+3) → C _⦋n+1⦌)
    (h : ∀ j, j ≠ i.castSucc → Fits H (δ j ≫ σ i) (δ j ≫ Prism.time i) (x j)) :
    Compat i.castSucc x := by
  intro j k hj hk lt
  let a := j.castPred (Fin.ne_last_of_lt lt)
  let b := k.pred (Fin.ne_zero_of_lt lt)
  have e : δ b ≫ δ j = δ a ≫ δ k := by
    have l := (δ_comp_δ (i := a) (j := b) ((Fin.castPred_le_pred_iff _ _).mpr lt)).symm
    unfold a b at *
    rw [Fin.castSucc_castPred,Fin.succ_pred] at l
    exact l
  have l := Fits.pre (h j hj) (δ b)
  have r := Fits.pre (h k hk) (δ a)
  rw [← Category.assoc,← Category.assoc,e,Category.assoc,Category.assoc] at l
  exact (Fits.eq l (smallMiss (by simp))).trans (Fits.eq r (smallMiss (by simp))).symm

lemma fitsOut {H : Tube (n+1) C} (i : Fin (n+2)) (x : C _⦋n+2⦌)
    (h : ∀ j, j ≠ i.castSucc → Fits H (δ j ≫ σ i) (δ j ≫ Prism.time i) (C.δ j x)) :
    Fits H (𝟙 _) (cut _ i.val) (C.δ i.castSucc x) := by
  intro m f w
  rw [Category.comp_id] at w
  obtain ⟨j,hj⟩ := not_forall.mp w
  let k := i.castSucc.succAbove j
  have hk : k ≠ i.castSucc := Fin.succAbove_ne _ _
  obtain ⟨g,e⟩ := eq_comp_δ_of_not_surjective' (f ≫ δ i.castSucc) k (by
    intro a he
    exact hj ⟨a,Fin.succAbove_right_injective (p := i.castSucc) (a₁ := f.toOrderHom a) (a₂ := j) he⟩)
  have l := (h k hk).pre g
  rw [← Category.assoc,← Category.assoc,← e,Category.assoc,Category.assoc,δ_comp_σ_self,cutCast] at l
  change C.map f.op (C.map (δ i.castSucc).op x) = _
  rw [← ConcreteCategory.comp_apply,← C.map_comp,← op_comp,e,op_comp,C.map_comp,
    ConcreteCategory.comp_apply]
  exact l.eq (by rwa [Category.comp_id])

def Covers (H : Tube n C) (p : C ⟶ D) (b : D _⦋n⦌) :=
  ∀ ⦃m : SimplexCategory⦄ (a : m ⟶ ⦋n⦌) (t : m ⟶ ⦋1⦌) (h : Miss a),
    p.app _ (value H a t h) = D.map a.op b

def FixedLast (H : Tube (n+1) C) (x : C _⦋n+1⦌) :=
  ∀ ⦃m : SimplexCategory⦄ (a : m ⟶ ⦋n+1⦌) (t : m ⟶ ⦋1⦌) (h : Miss a),
    (∀ j, a.toOrderHom j ≠ Fin.last _) → value H a t h = C.map a.op x

lemma lastAvoid (n : ℕ) (j : Fin (n+2)) :
    (δ (Fin.last (n+2)) ≫ σ (0 : Fin (n+2))).toOrderHom j ≠ Fin.last _ := by
  change (0 : Fin (n+2)).predAbove ((Fin.last _).succAbove j) ≠ _
  rw [Fin.succAbove_last_apply]
  rw [Fin.predAbove_zero]
  split
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff, Fin.val_pred]; omega

lemma step [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    {H : Tube (n+1) C} {b : D _⦋n+1⦌} (hb : Covers H p b)
    {v : C _⦋n+1⦌} (hv : FixedLast H v)
    (i : Fin (n+2)) (q : C _⦋n+1⦌)
    (hq : Fits H (𝟙 _) (cut _ (i.val+1)) q) (e : p.app _ q = b) :
    ∃ z : C _⦋n+1⦌, Fits H (𝟙 _) (cut _ i.val) z ∧ p.app _ z = b := by
  have hx (j : Fin (n+3)) :
      ∃ a : C _⦋n+1⦌, j ≠ i.castSucc →
        Fits H (δ j ≫ σ i) (δ j ≫ Prism.time i) a ∧ p.app _ a = D.δ j (D.σ i b) := by
    by_cases h : j = i.castSucc
    · exact ⟨q,fun u => False.elim (u h)⟩
    by_cases k : j = i.succ
    · subst j
      refine ⟨q,fun _ => ⟨?_,e.trans (δ_comp_σ_succ_apply i _).symm⟩⟩
      rw [δ_comp_σ_succ,cutSucc]; exact hq
    refine ⟨_,fun _ => ⟨fitsValue _ _ _ (missFace i j h k),?_⟩⟩
    rw [hb _ _ _,op_comp,D.map_comp]; rfl
  choose x hx using hx
  have fill : ∃ z : C _⦋n+2⦌, (∀ j, j ≠ i.castSucc → C.δ j z = x j) ∧
      p.app _ z = D.σ i b := by
    have hc := compatible i x (fun j h => (hx j h).1)
    by_cases hi : i = 0
    · subst i
      apply zeroLift n p (𝟙 C) (fun _ h => h) x _ hc (fun j h => (hx j h).2)
        (C.δ (Fin.last _) v)
      change x (Fin.last _) = _
      have F := (hx (Fin.last _) (Fin.ne_of_gt (Fin.castSucc_lt_last _))).1
      have g := missFace (0 : Fin (n+2)) (Fin.last _) (Fin.castSucc_lt_last _).ne'
        (by simp [Fin.ext_iff])
      rw [F.eq g,hv _ _ _ (lastAvoid n),op_comp,C.map_comp,ConcreteCategory.comp_apply]
      exact δ_comp_σ_of_gt_apply (i := Fin.last _) (j := 0)
        (by change 0 < Fin.last (n+1); exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)) v
    · exact innerLift p _ (by simpa using Fin.pos_of_ne_zero hi) (Fin.castSucc_lt_last _)
        x _ hc (fun j h => (hx j h).2)
  obtain ⟨z,u,w⟩ := fill
  refine ⟨C.δ i.castSucc z,fitsOut i z (fun j h => by rw [u j h]; exact (hx j h).1),?_⟩
  rw [δ_naturality_apply,w]
  exact δ_comp_σ_self_apply i _

/-- Traverse the maximal simplices of the prism in descending order. -/
lemma traverse [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    {H : Tube (n+1) C} {b : D _⦋n+1⦌} (hb : Covers H p b)
    {v : C _⦋n+1⦌} (hv : FixedLast H v)
    (hq : Fits H (𝟙 _) (cut _ (n+2)) v) (e : p.app _ v = b) :
    ∃ z : C _⦋n+1⦌, Fits H (𝟙 _) (cut _ 0) z ∧ p.app _ z = b := by
  suffices ∀ i : ℕ, i ≤ n+2 → ∃ z : C _⦋n+1⦌, Fits H (𝟙 _) (cut _ i) z ∧
      p.app _ z = b from this 0 (by omega)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨v,hq,e⟩
  | of_succ i hi ih =>
    obtain ⟨q,hq',eq⟩ := ih
    exact step p hb hv ⟨i,hi⟩ q hq' eq

lemma tubeLift [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (v : Δ[n+1] ⟶ C) (H : Tube (n+1) C)
    (s : MappingCore.atEnd 0 _ ≫ H = ∂Δ[n+1].ι ≫ v)
    (w : H ≫ p = snd _ _ ≫ ∂Δ[n+1].ι ≫ v ≫ p)
    (l : (Δ[1] ◁ SSet.boundary.ι (Fin.last _)) ≫ H =
      snd _ _ ≫ stdSimplex.δ (Fin.last _) ≫ v) :
    ∃ z : Δ[n+1] ⟶ C, ∂Δ[n+1].ι ≫ z = MappingCore.atEnd 1 _ ≫ H ∧ z ≫ p = v ≫ p := by
  obtain ⟨x,rfl⟩ := SSet.yonedaEquiv.symm.surjective v
  have hb : Covers H p (p.app _ x) := by
    intro m a t h
    rw [← NatTrans.naturality_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op m))
      ((stdSimplex.objEquiv.symm t,⟨stdSimplex.objEquiv.symm a,h⟩) :
        (Δ[1] ⊗ (∂Δ[n+1] : SSet.{u})).obj (Opposite.op m))
  have hv : FixedLast H x := by
    intro m a t h e
    obtain ⟨f,rfl⟩ := eq_comp_δ_of_not_surjective' a _ e
    exact ConcreteCategory.congr_hom (NatTrans.congr_app l (Opposite.op m))
      ((stdSimplex.objEquiv.symm t,stdSimplex.objEquiv.symm f) :
        (Δ[1] ⊗ Δ[n] : SSet.{u}).obj (Opposite.op m))
  have hs : Fits H (𝟙 _) (cut _ (n+2)) x := by
    intro m a h
    have u : a ≫ cut (n+1) (n+2) = m.const ⦋1⦌ 0 := by
      ext j : 3
      exact ite_eq_left (show (a.toOrderHom j).val < n+2 from Fin.isLt _)
    simp only [u,Category.comp_id]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app s (Opposite.op m))
      (⟨stdSimplex.objEquiv.symm a,h⟩ : (∂Δ[n+1] : SSet.{u}).obj (Opposite.op m))).symm
  obtain ⟨z,fit,e⟩ := traverse p hb hv hs rfl
  refine ⟨SSet.yonedaEquiv.symm z,?_,by rw [SSet.yonedaEquiv_symm_comp,e,SSet.yonedaEquiv_symm_comp]⟩
  apply NatTrans.ext; funext m; ext w₁
  rcases w₁ with ⟨a,h⟩
  obtain ⟨a,rfl⟩ := stdSimplex.objEquiv.symm.surjective a
  have u : a ≫ cut (n+1) 0 = m.unop.const ⦋1⦌ 1 := by
    ext j : 3
    exact ite_eq_right (t := (0 : Fin 2)) (show ¬ (a.toOrderHom j).val < 0 from Nat.not_lt_zero _)
  have q := fit a h
  simp only [u,Category.comp_id] at q
  exact q

lemma overlap {m : SimplexCategory} (i j : Fin (n+2)) (h : i ≠ j)
    (a b : m ⟶ ⦋n⦌) (e : a ≫ δ i = b ≫ δ j) : Miss a := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq_iff.mpr h.symm
  intro hs
  obtain ⟨l,hl⟩ := hs k
  have w := congrArg (fun g : m ⟶ ⦋n+1⦌ => g.toOrderHom l) e
  change i.succAbove (a.toOrderHom l) = j.succAbove (b.toOrderHom l) at w
  rw [hl,hk] at w
  exact Fin.ne_succAbove _ _ w

lemma desc (F : Fin (n+2) → (Δ[n] ⟶ C))
    (w : ∀ (m : SimplexCategory) (i j : Fin (n+2)) (a b : m ⟶ ⦋n⦌),
      a ≫ δ i = b ≫ δ j →
      (F i).app _ (stdSimplex.objEquiv.symm a) = (F j).app _ (stdSimplex.objEquiv.symm b)) :
    ∃ f : (∂Δ[n+1] : SSet) ⟶ C, ∀ i, SSet.boundary.ι i ≫ f = F i := by
  have aux (m : SimplexCategoryᵒᵖ) (x : (∂Δ[n+1] : SSet.{u}).obj m) :
      ∃ i, ∃ (a : m.unop ⟶ ⦋n⦌), stdSimplex.objEquiv x.val = a ≫ δ i :=
    eq_comp_δ_of_not_surjective _ x.property
  choose i a h using aux
  let f (m : SimplexCategoryᵒᵖ) (x : (∂Δ[n+1] : SSet.{u}).obj m) :=
    (F (i m x)).app _ (stdSimplex.objEquiv.symm (a m x))
  refine ⟨{app := fun m => ↾(f m), naturality := ?_},?_⟩
  · intro m l p
    ext x
    change f l _ = C.map p (f m x)
    unfold f
    rw [← NatTrans.naturality_apply]
    apply w l.unop _ _ _ (p.unop ≫ a m x)
    rw [← h,Category.assoc,← h]; rfl
  · intro j
    apply NatTrans.ext; funext m; ext x
    obtain ⟨b,rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    exact w m.unop _ _ _ b (h _ _).symm

lemma splice (i : Fin (n+2)) (v : Δ[n+1] ⟶ C) (t : Δ[n] ⟶ C)
    (e : ∂Δ[n].ι ≫ t = ∂Δ[n].ι ≫ stdSimplex.δ i ≫ v) :
    ∃ f : (∂Δ[n+1] : SSet) ⟶ C, SSet.boundary.ι i ≫ f = t ∧
      ∀ j, j ≠ i → SSet.boundary.ι j ≫ f = stdSimplex.δ j ≫ v := by
  let F (j : Fin (n+2)) := if j = i then t else stdSimplex.δ j ≫ v
  have val (m : SimplexCategory) (j : Fin (n+2)) (a : m ⟶ ⦋n⦌) (h : Miss a) :
      (F j).app _ (stdSimplex.objEquiv.symm a) = v.app _ (stdSimplex.objEquiv.symm (a ≫ δ j)) := by
    unfold F; split
    · subst j
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op m))
        (⟨stdSimplex.objEquiv.symm a,h⟩ : (∂Δ[n] : SSet.{u}).obj (Opposite.op m))
    · rfl
  obtain ⟨f,h⟩ := desc F (by
    intro m j k a b u
    by_cases g : j = k
    · subst k
      rw [(cancel_mono (δ j)).mp u]
    rw [val _ _ _ (overlap j k g a b u),val _ _ _ (overlap k j (Ne.symm g) b a u.symm),u])
  exact ⟨f,by rw [h]; simp [F],fun j hji => by rw [h]; simp [F,hji]⟩

def still (a : A ⟶ C) : A ⟶ Arr C := curry (snd _ _ ≫ a)
lemma stillEnd (a : A ⟶ C) (i : Fin 2) : still a ≫ evalAt C 1 i = a := by
  rw [← end_uncurry,still,uncurry_curry]; rfl
lemma stillPre {B : SSet.{u}} (f : B ⟶ A) (a : A ⟶ C) : f ≫ still a = still (f ≫ a) := by
  apply uncurry_injective; rw [uncurry_natural_left,still,still,uncurry_curry,uncurry_curry]; rfl
lemma stillPost (a : A ⟶ C) (p : C ⟶ D) : still a ≫ act p = still (a ≫ p) := by
  apply uncurry_injective; rw [act,uncurry_natural_right,still,still,uncurry_curry,uncurry_curry,Category.assoc]

lemma replaceFace [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (i : Fin (n+2)) (hi : i ≠ Fin.last _) (v : Δ[n+1] ⟶ C) (a : (∂Δ[n+1] : SSet) ⟶ C)
    (e : ∀ j, j ≠ i → stdSimplex.δ j ≫ v = SSet.boundary.ι j ≫ a)
    (t : Δ[n] ⟶ Arr C)
    (ht : ∂Δ[n].ι ≫ t = ∂Δ[n].ι ≫ still (stdSimplex.δ i ≫ v))
    (s : t ≫ src C = stdSimplex.δ i ≫ v) (r : t ≫ tgt C = SSet.boundary.ι i ≫ a)
    (w : t ≫ act p = still (stdSimplex.δ i ≫ v ≫ p)) :
    ∃ z : Δ[n+1] ⟶ C, ∂Δ[n+1].ι ≫ z = a ∧ z ≫ p = v ≫ p := by
  rw [← stillPre] at ht
  obtain ⟨H,u,h⟩ := splice i (still v) t ht
  have l : H ≫ src C = ∂Δ[n+1].ι ≫ v := by
    apply SSet.boundary.hom_ext; intro j
    rw [← Category.assoc,SSet.boundary.ι_ι_assoc]
    by_cases g : j = i
    · subst j; rw [u,s]
    rw [h j g,Category.assoc,src,stillEnd]
  have k : H ≫ tgt C = a := by
    apply SSet.boundary.hom_ext; intro j
    rw [← Category.assoc]
    by_cases g : j = i
    · subst j; rw [u,r]
    rw [h j g,Category.assoc,tgt,stillEnd,e j g]
  have d : H ≫ act p = still (∂Δ[n+1].ι ≫ v ≫ p) := by
    apply SSet.boundary.hom_ext; intro j
    rw [← Category.assoc,stillPre,SSet.boundary.ι_ι_assoc]
    by_cases g : j = i
    · subst j; rw [u,w]
    rw [h j g,Category.assoc,stillPost,stillPre]
  obtain ⟨z,lz,ez⟩ := tubeLift p v (uncurry H) (by rw [end_uncurry]; exact l)
    (by rw [← uncurry_natural_right]; change uncurry (H ≫ act p) = _
        rw [d,still,uncurry_curry])
    (by rw [← uncurry_natural_left,h _ hi.symm,stillPre,still,uncurry_curry])
  rw [end_uncurry] at lz
  exact ⟨z,lz.trans k,ez⟩

end Border
end GeoVolumeTwo.MotMappingPointwise
namespace GeoVolumeTwo.MotMappingPointwise.Border
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet SSet.HomotopyCategory Pointwise.Dec
variable {A B C D J K T U : SSet.{u}}

/-- Relative extension for families of arrows with two fixed endpoints. -/
def Local (p : C ⟶ D) (x y : Vertex C) : Prop :=
  ∀ ⦃T : SSet.{u}⦄ (U : T.Subcomplex) (a : (U : SSet) ⟶ Arr C) (b : T ⟶ Arr D),
  a ≫ src C = SSet.const x → a ≫ tgt C = SSet.const y →
  b ≫ src D = SSet.const (p.app _ x) → b ≫ tgt D = SSet.const (p.app _ y) →
  a ≫ act p = U.ι ≫ b →
  ∃ d : T ⟶ Arr C, d ≫ src C = SSet.const x ∧ d ≫ tgt C = SSet.const y ∧
    U.ι ≫ d = a ∧ d ≫ act p = b

def swap (e : A ⟶ Arr (Mapping J C)) : J ⊗ A ⟶ Arr C :=
  curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ uncurry (uncurry e))

lemma swapSurj (d : J ⊗ A ⟶ Arr C) : ∃ e, swap e = d := by
  refine ⟨curry (curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ uncurry d)),?_⟩
  rw [swap,uncurry_curry,uncurry_curry]
  change curry ((𝟙 _) ≫ uncurry d) = _
  rw [Category.id_comp,curry_uncurry]

lemma swapInj {a b : A ⟶ Arr (Mapping J C)} (e : swap a = swap b) : a = b := by
  apply uncurry_injective; apply uncurry_injective
  have h := congrArg uncurry e
  unfold swap at h
  rw [uncurry_curry,uncurry_curry] at h
  exact (cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp h))

lemma swapEnd (a : A ⟶ Arr (Mapping J C)) (i : Fin 2) :
    swap a ≫ evalAt C 1 i = uncurry (a ≫ evalAt _ 1 i) := by
  rw [← end_uncurry,swap,uncurry_curry,← end_uncurry,uncurry_natural_left]; rfl

lemma swapLeft (a : A ⟶ Arr (Mapping J C)) (f : B ⟶ A) :
    swap (f ≫ a) = (J ◁ f) ≫ swap a := by
  apply uncurry_injective
  rw [uncurry_natural_left,swap,swap,uncurry_curry,uncurry_curry,
    uncurry_natural_left,uncurry_natural_left]
  rfl

lemma swapRight (a : A ⟶ Arr (Mapping J C)) (p : C ⟶ D) :
    swap (a ≫ act ((ihom J).map p)) = swap a ≫ act p := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,swap,swap,uncurry_curry,uncurry_curry,
    uncurry_natural_right,uncurry_natural_right]
  rfl

lemma swapPre (a : A ⟶ Arr (Mapping J C)) (j : K ⟶ J) :
    swap (a ≫ act ((pre j).app C)) = (j ▷ A) ≫ swap a := by
  apply uncurry_injective
  rw [uncurry_natural_left,swap,swap,uncurry_curry,uncurry_curry,
    act,uncurry_natural_right,uncurry_pre_app]
  rfl

def frozen (J : SSet.{u}) (x : Vertex C) := (diagonal J C).app _ x

lemma frozenEq (J T : SSet.{u}) (x : Vertex C) :
    uncurry (SSet.const (X := T) (frozen J x)) = SSet.const x := by
  rw [frozen,← const_comp,diagonal,uncurry_natural_left,uncurry_curry]
  exact comp_const (snd J T) x

abbrev Rel (i : K ⟶ J) (p : C ⟶ D) := internalHom.PullbackObjObj i p

lemma relInner (i : K ⟶ J) [Mono i] (p : C ⟶ D) [C.Quasicategory] [D.Quasicategory]
    [InnerFibration p] (q : Rel i p) : q.pt.Quasicategory := by
  have h : innerFibrations q.fst :=
    MorphismProperty.of_isPullback q.isPullback.flip (mem_innerFibrations ((pre i).app D))
  have : InnerFibration q.fst := (innerFibration_iff _).mpr h
  have : ((internalHom.obj (Opposite.op K)).obj C).Quasicategory := inferInstanceAs (Mapping K C).Quasicategory
  exact quasicategory_of_innerFibration q.fst

lemma extendLocal {p : C ⟶ D} {x y : Vertex C} (h : Local p x y)
    (K : J.Subcomplex) (U : T.Subcomplex) (a : J ⊗ (U : SSet) ⟶ Arr C)
    (b : (K : SSet) ⊗ T ⟶ Arr C) (d : J ⊗ T ⟶ Arr D)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y)
    (u : b ≫ src C = SSet.const x) (v : b ≫ tgt C = SSet.const y)
    (l : d ≫ src D = SSet.const (p.app _ x)) (r : d ≫ tgt D = SSet.const (p.app _ y))
    (w : (K.ι ▷ (U : SSet)) ≫ a = ((K : SSet) ◁ U.ι) ≫ b)
    (m : a ≫ act p = (J ◁ U.ι) ≫ d) (n : b ≫ act p = (K.ι ▷ T) ≫ d) :
    ∃ z : J ⊗ T ⟶ Arr C, z ≫ src C = SSet.const x ∧ z ≫ tgt C = SSet.const y ∧
      (J ◁ U.ι) ≫ z = a ∧ (K.ι ▷ T) ≫ z = b ∧ z ≫ act p = d := by
  let q := Subcomplex.unionProd.isPushout K U
  let g := q.desc _ _ w
  have e : Subcomplex.unionProd.ι₁ K U ≫ g = a := q.inl_desc _ _ _
  have f : Subcomplex.unionProd.ι₂ K U ≫ g = b := q.inr_desc _ _ _
  obtain ⟨z,zs,zt,k,k'⟩ := h (K.unionProd U) g d
    (q.hom_ext (by rw [← Category.assoc,e,s,comp_const]) (by rw [← Category.assoc,f,u,comp_const]))
    (q.hom_ext (by rw [← Category.assoc,e,t,comp_const]) (by rw [← Category.assoc,f,v,comp_const]))
    l r (q.hom_ext (by rw [← Category.assoc,e,m,Subcomplex.unionProd.ι₁_ι_assoc])
      (by rw [← Category.assoc,f,n,Subcomplex.unionProd.ι₂_ι_assoc]))
  exact ⟨z,zs,zt,by rw [← Subcomplex.unionProd.ι₁_ι,Category.assoc,k,e],
    by rw [← Subcomplex.unionProd.ι₂_ι,Category.assoc,k,f],k'⟩

lemma actComp (a : A ⟶ Arr B) (f : B ⟶ C) (g : C ⟶ D) :
    (a ≫ act f) ≫ act g = a ≫ act (f ≫ g) := by rw [Category.assoc,act,act,act,Functor.map_comp]

lemma swappedEnd (a : A ⟶ Arr (Mapping J C)) (i : Fin 2) (x : Vertex C) :
    swap a ≫ evalAt C 1 i = SSet.const x ↔ a ≫ evalAt _ 1 i = SSet.const (frozen J x) := by
  rw [swapEnd,← frozenEq J A x]
  exact uncurry_injective.eq_iff

lemma localRel {p : C ⟶ D} {x y : Vertex C} (h : Local p x y)
    (K : J.Subcomplex) (q : Rel K.ι p) : Local q.π (frozen J x) (frozen J y) := by
  let π : Mapping J C ⟶ q.pt := q.π
  change Local π _ _
  intro T U a b s t l r w
  let g : q.pt ⟶ Mapping K C := q.fst
  let f : q.pt ⟶ Mapping J D := q.snd
  have eg : π ≫ g = (pre K.ι).app C := q.π_fst
  have ef : π ≫ f = (ihom J).map p := q.π_snd
  have comm : g ≫ (ihom K.toSSet).map p = f ≫ (pre K.ι).app D := q.isPullback.w
  have gs (i : Fin 2) (z : Vertex C) (e : b ≫ evalAt _ 1 i = SSet.const (π.app _ (frozen J z))) :
      swap (b ≫ act g) ≫ evalAt C 1 i = SSet.const z := by
    rw [swapEnd,ev,e,← const_comp,Category.assoc,eg,uncurry_pre_app,frozenEq,comp_const]
  have fs (i : Fin 2) (z : Vertex C) (e : b ≫ evalAt _ 1 i = SSet.const (π.app _ (frozen J z))) :
      swap (b ≫ act f) ≫ evalAt D 1 i = SSet.const (p.app _ z) := by
    rw [swapEnd,ev,e,← const_comp,Category.assoc,ef,uncurry_natural_right,frozenEq,const_comp]
  obtain ⟨z,zs,zt,z₁,z₂,zp⟩ := extendLocal h K U (swap a) (swap (b ≫ act g)) (swap (b ≫ act f))
    ((swappedEnd _ _ _).mpr s) ((swappedEnd _ _ _).mpr t)
    (gs 0 x l) (gs 1 y r) (fs 0 x l) (fs 1 y r)
    (by rw [← swapPre,← swapLeft,← Category.assoc,← w,actComp,eg])
    (by rw [← swapRight,← swapLeft,← Category.assoc,← w,actComp,ef])
    (by rw [← swapRight,← swapPre,actComp,actComp,comm])
  obtain ⟨d,rfl⟩ := swapSurj z
  refine ⟨d,(swappedEnd _ _ _).mp zs,(swappedEnd _ _ _).mp zt,
    swapInj (by rw [swapLeft,z₁]),?_⟩
  apply uncurry_injective
  apply q.hom_ext
  · change uncurry _ ≫ g = uncurry b ≫ g
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (swapInj (by rw [actComp,eg,swapPre,z₂]))
  · change uncurry _ ≫ f = uncurry b ≫ f
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (swapInj (by rw [actComp,ef,swapRight,zp]))

open SimplexCategory

def point (i : Fin (n+2)) : Vertex (∂Δ[n+1] : SSet.{u}) :=
  ⟨stdSimplex.obj₀Equiv.symm i,by rw [boundary_obj_eq_univ 0 (n+1) (by omega)]; trivial⟩

lemma endVertex {n : ℕ} (i : Fin (n+3)) (v : Δ[n+2] ⟶ C)
    (a : (∂Δ[n+2] : SSet) ⟶ C) (e : ∀ j, j ≠ i → stdSimplex.δ j ≫ v = SSet.boundary.ι j ≫ a) :
    ∂Δ[n+1].ι ≫ stdSimplex.δ i ≫ v = ∂Δ[n+1].ι ≫ SSet.boundary.ι i ≫ a := by
  apply SSet.boundary.hom_ext
  intro j
  let k := i.succAbove j
  have hk : k ≠ i := Fin.succAbove_ne _ _
  obtain ⟨f,h⟩ := eq_comp_δ_of_not_surjective' (δ j ≫ δ i) k (by
    intro l eq
    exact Fin.succAbove_ne j l (Fin.succAbove_right_injective (p := i)
      (a₁ := j.succAbove l) (a₂ := j) eq))
  have w : stdSimplex.δ j ≫ stdSimplex.δ i = stdSimplex.{u}.map f ≫ stdSimplex.δ k := by
    change stdSimplex.map (δ j) ≫ stdSimplex.map (δ i) = stdSimplex.map f ≫ stdSimplex.map (δ k)
    rw [← Functor.map_comp,← Functor.map_comp,h]
  have u : stdSimplex.δ j ≫ SSet.boundary.ι i = stdSimplex.{u}.map f ≫ SSet.boundary.ι k := by
    apply (cancel_mono ∂Δ[n+2].ι).mp
    rw [Category.assoc,Category.assoc,SSet.boundary.ι_ι,SSet.boundary.ι_ι,w]
  rw [SSet.boundary.ι_ι_assoc,SSet.boundary.ι_ι_assoc,← Category.assoc,w,Category.assoc,e k hk,
    ← Category.assoc _ (SSet.boundary.ι i),u,Category.assoc]

lemma pointByFace {n : ℕ} (i : Fin (n+3)) (j : Fin (n+2)) :
    (∂Δ[n+1].ι ≫ SSet.boundary.ι i).app _ (point j) = point.{u} (i.succAbove j) := by
  apply Subtype.ext
  rfl

lemma localOne {p : C ⟶ D} (a : (∂Δ[1] : SSet) ⟶ C) (b : Δ[1] ⟶ D)
    (w : a ≫ p = ∂Δ[1].ι ≫ b)
    (h : Local p (a.app _ (point 0)) (a.app _ (point 1))) :
    ∃ d : Δ[1] ⟶ C, ∂Δ[1].ι ≫ d = a ∧ d ≫ p = b := by
  let U := (⊥ : (pt.{u}).Subcomplex)
  let g := curry ((ρ_ _).hom ≫ b)
  have ge (i : Fin 2) : g ≫ evalAt D 1 i = SSet.const (p.app _ (a.app _ (point i))) := by
    unfold g
    rw [← end_uncurry,uncurry_curry,← Category.assoc]
    have r := ConcreteCategory.congr_hom (NatTrans.congr_app w _) (point i)
    change p.app _ (a.app _ (point i)) = b.app _ (stdSimplex.obj₀Equiv.symm i) at r
    rw [r,← SSet.const_comp]
    rfl
  obtain ⟨e,s,t,_,l⟩ := h U (Subcomplex.isInitialBot.to _) g
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    (ge 0) (ge 1) (Subcomplex.isInitialBot.hom_ext _ _)
  let d := (ρ_ _).inv ≫ uncurry e
  refine ⟨d,?_,?_⟩
  · apply SSet.boundary.hom_ext
    intro i
    rw [SSet.boundary.ι_ι_assoc]
    have he (k : Fin 2) (eq : stdSimplex.δ i = SSet.const (stdSimplex.obj₀Equiv.symm k))
        (hk : e ≫ evalAt C 1 k = SSet.const (a.app _ (point k))) :
        stdSimplex.δ i ≫ d = SSet.boundary.ι i ≫ a := by
      have q : SSet.boundary.ι i = SSet.const.{u} (X := Δ[0]) (point k) := by
        apply (cancel_mono ∂Δ[1].ι).mp; rw [SSet.boundary.ι_ι,eq,SSet.const_comp]; rfl
      rw [eq,q,SSet.const_comp (point k) a,← SSet.comp_const (toUnit Δ[0]) (a.app _ _),← hk,← end_uncurry]
      rfl
    fin_cases i
    · exact he 1 stdSimplex.δ_zero_eq_const t
    · exact he 0 stdSimplex.δ_one_eq_const s
  · unfold d
    unfold act g at l
    rw [Category.assoc,← uncurry_natural_right,l,uncurry_curry,Iso.inv_hom_id_assoc]

abbrev bd := (∂Δ[1] : SSet.{u})
def pairEnds (a b : A ⟶ C) : A ⟶ Mapping bd C :=
  curry ((β_ _ _).hom ≫ MotKan.both a b)

lemma pairIff (a b : A ⟶ C) (t : A ⟶ Arr C) :
    t ≫ (pre ∂Δ[1].ι).app C = pairEnds a b ↔ t ≫ src C = a ∧ t ≫ tgt C = b := by
  constructor
  · intro h
    have e := congrArg uncurry h
    rw [uncurry_pre_app,pairEnds,uncurry_curry] at e
    rw [src,tgt,← end_uncurry,← end_uncurry]
    exact ⟨congrArg ((MotKan.ins A 0 ≫ (β_ _ _).hom) ≫ ·) e,
      congrArg ((MotKan.ins A 1 ≫ (β_ _ _).hom) ≫ ·) e⟩
  · rintro ⟨l,r⟩
    apply uncurry_injective
    rw [uncurry_pre_app,pairEnds,uncurry_curry]
    apply (cancel_epi (β_ A bd).hom).mp
    rw [src,← end_uncurry] at l
    rw [tgt,← end_uncurry] at r
    exact MotKan.both_ext l r

lemma pairPre (a b : A ⟶ C) (f : B ⟶ A) :
    f ≫ pairEnds a b = pairEnds (f ≫ a) (f ≫ b) := by
  apply uncurry_injective
  rw [uncurry_natural_left,pairEnds,pairEnds,uncurry_curry,uncurry_curry]
  apply (cancel_epi (β_ B bd).hom).mp
  exact MotKan.both_ext rfl rfl

lemma pairPost (a b : A ⟶ C) (p : C ⟶ D) :
    pairEnds a b ≫ (ihom bd).map p = pairEnds (a ≫ p) (b ≫ p) := by
  apply uncurry_injective
  rw [uncurry_natural_right,pairEnds,pairEnds,uncurry_curry,uncurry_curry]
  apply (cancel_epi (β_ A bd).hom).mp
  exact MotKan.both_ext rfl rfl

def BoundaryLift (n : ℕ) : Prop :=
  ∀ {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (a : (∂Δ[n+1] : SSet) ⟶ C) (b : Δ[n+1] ⟶ D),
    a ≫ p = ∂Δ[n+1].ι ≫ b →
    Local p (a.app _ (point 0)) (a.app _ (point (Fin.last _))) →
    ∃ d : Δ[n+1] ⟶ C, ∂Δ[n+1].ι ≫ d = a ∧ d ≫ p = b

lemma stillVertex (a : A ⟶ C) (x : Vertex A) : (still a).app _ x = frozen Δ[1] (a.app _ x) := by
  have w : SSet.const (X := pt) x ≫ still a = SSet.const (frozen Δ[1] (a.app _ x)) := by
    rw [stillPre,SSet.const_comp]
    apply uncurry_injective
    rw [still,uncurry_curry,frozenEq,SSet.comp_const]
  rw [SSet.const_comp] at w
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at k
  exact k

lemma faceHomotopy {n : ℕ} (ih : BoundaryLift.{u} n)
    [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (a b : Δ[n+1] ⟶ C) (w : a ≫ p = b ≫ p) (e : ∂Δ[n+1].ι ≫ a = ∂Δ[n+1].ι ≫ b)
    (h : Local p ((∂Δ[n+1].ι ≫ a).app _ (point 0))
       ((∂Δ[n+1].ι ≫ a).app _ (point (Fin.last _)))) :
    ∃ t : Δ[n+1] ⟶ Arr C, ∂Δ[n+1].ι ≫ t = ∂Δ[n+1].ι ≫ still a ∧
      t ≫ src C = a ∧ t ≫ tgt C = b ∧ t ≫ act p = still (a ≫ p) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[1].ι p
  let π : Arr C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping bd C := q.fst
  let g : q.pt ⟶ Arr D := q.snd
  have hπ : InnerFibration π := SSet.innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner _ p q
  have l : π ≫ f = (pre ∂Δ[1].ι).app C := q.π_fst
  have r : π ≫ g = act p := q.π_snd
  have u : pairEnds a b ≫ (ihom bd).map p = still (a ≫ p) ≫ (pre ∂Δ[1].ι).app D := by
    rw [pairPost,w]
    exact ((pairIff _ _ _).mpr ⟨stillEnd _ _,stillEnd _ _⟩).symm
  let z := q.isPullback.lift _ _ u
  have z₁ : z ≫ f = pairEnds a b := q.isPullback.lift_fst _ _ _
  have z₂ : z ≫ g = still (a ≫ p) := q.isPullback.lift_snd _ _ _
  have s : (∂Δ[n+1].ι ≫ still a) ≫ π = ∂Δ[n+1].ι ≫ z := by
    apply q.hom_ext
    · change _ ≫ f = _ ≫ f
      rw [Category.assoc,l,Category.assoc _ z,z₁,pairPre,← e,stillPre]
      exact (pairIff _ _ _).mpr ⟨stillEnd _ _,stillEnd _ _⟩
    · change _ ≫ g = _ ≫ g
      rw [Category.assoc,r,Category.assoc _ z,z₂,Category.assoc,stillPost]
  obtain ⟨t,ht,kt⟩ := ih π _ z s (by
    rw [stillPre,stillVertex,stillVertex]
    exact localRel h _ q)
  have k : t ≫ (pre ∂Δ[1].ι).app C = pairEnds a b := by
    rw [← l,← Category.assoc,kt,z₁]
  exact ⟨t,ht,((pairIff _ _ _).mp k).1,((pairIff _ _ _).mp k).2,
    by rw [← r,← Category.assoc,kt,z₂]⟩

/-- Fill the inner horn missing face 1. Both extreme vertices belong to that
face, so induction for the relative arrow object supplies a homotopy from
the provisional face to the required one, stationary on its boundary. -/
theorem boundaryLift (n : ℕ) : BoundaryLift.{u} n := by
  induction n with
  | zero => intro C D _ _ p _ a b w h; exact localOne _ _ w h
  | succ n ih =>
    intro C D _ _ p _ a b w h
    let i : Fin (n+3) := 1
    have hi : i < Fin.last _ := by simp [i,Fin.lt_def]
    have le : (Λ[n+2,i] : Δ[n+2].Subcomplex) ≤ ∂Δ[n+2] := by
      intro m z hz surj
      apply hz
      rw [Set.range_eq_univ.mpr surj,Set.univ_union]
    let j := Subcomplex.homOfLE le
    have : HasLiftingProperty Λ[n+2,i].ι p := mem_innerFibrations p _ ⟨i,by simp [i],hi⟩
    have sq : CommSq (j ≫ a) Λ[n+2,i].ι p b := by
      constructor; rw [Category.assoc,w]; rfl
    let v := sq.lift
    have e (k) (hk : k ≠ i) : stdSimplex.δ k ≫ v = SSet.boundary.ι k ≫ a := by
      have s : SSet.horn.ι i k hk ≫ j = SSet.boundary.ι k := by
        apply (cancel_mono ∂Δ[n+2].ι).mp
        rw [Category.assoc,SSet.boundary.ι_ι]
        exact SSet.horn.ι_ι i k hk
      unfold v
      rw [← SSet.horn.ι_ι i k hk,Category.assoc,sq.fac_left,← Category.assoc,s]
    have l := endVertex i v a e
    obtain ⟨t,m,s,r,u⟩ := faceHomotopy ih p (stdSimplex.δ i ≫ v) (SSet.boundary.ι i ≫ a)
      (by unfold v; rw [Category.assoc,Category.assoc,sq.fac_right,w,SSet.boundary.ι_ι_assoc])
      l (by
        rw [l,← Category.assoc,NatTrans.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
          pointByFace,pointByFace,Fin.succAbove_ne_last_last hi.ne]
        exact h)
    obtain ⟨d,k,q⟩ := replaceFace p i hi.ne v a e t m s r (by rw [← Category.assoc]; exact u)
    exact ⟨d,k,q.trans sq.fac_right⟩

end GeoVolumeTwo.MotMappingPointwise.Border
namespace GeoVolumeTwo.MotMappingPointwise.Border
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet
variable {C D K : SSet.{u}}

/-- Simplices over the base respecting the assigned vertices and every
restriction to the prescribed subcomplex. -/
def allowed (b : K ⟶ D) (p : C ⟶ D) (S : K.Subcomplex) (a : (S : SSet) ⟶ C)
    (v : Vertex K → Vertex C) : (fiberProduct b p).Subcomplex where
  obj m := {z | (∀ f : ⦋0⦌ ⟶ m.unop, C.map f.op z.val.2 = v (K.map f.op z.val.1)) ∧
    ∀ {l : SimplexCategory} (f : l ⟶ m.unop) (h : K.map f.op z.val.1 ∈ S.obj _),
      C.map f.op z.val.2 = a.app _ ⟨_,h⟩}
  map {m n} f := by
    intro z hz
    constructor
    · intro g
      simpa only [op_comp,Opposite.op_unop,Functor.map_comp_apply] using! hz.1 (g ≫ f.unop)
    · intro l g h
      simpa only [op_comp,Opposite.op_unop,Functor.map_comp_apply] using!
        hz.2 (g ≫ f.unop) (by simpa only [op_comp,Opposite.op_unop,
          Functor.map_comp_apply] using! h)

lemma hereV {b : K ⟶ D} {p : C ⟶ D} {S : K.Subcomplex} {a : (S : SSet) ⟶ C}
    {v : Vertex K → Vertex C} (z : Vertex (allowed b p S a v : SSet)) :
    z.val.val.2 = v z.val.val.1 := by
  have h := z.property.1 (𝟙 _)
  simpa using h

lemma hereS {b : K ⟶ D} {p : C ⟶ D} {S : K.Subcomplex} {a : (S : SSet) ⟶ C}
    {v : Vertex K → Vertex C} {m} (z : (allowed b p S a v : SSet).obj m)
    (h : z.val.val.1 ∈ S.obj m) : z.val.val.2 = a.app _ ⟨_,h⟩ := by
  have e := z.property.2 (𝟙 _) (by simpa)
  simp only [op_id,Opposite.op_unop,C.map_id,K.map_id,ConcreteCategory.id_apply] at e
  exact e

lemma relativeLift [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (b : K ⟶ D) (S : K.Subcomplex) (a : (S : SSet) ⟶ C) (ha : a ≫ p = S.ι ≫ b)
    (v : Vertex K → Vertex C) (hv : ∀ x, p.app _ (v x) = b.app _ x)
    (hs : ∀ x : Vertex (S : SSet), a.app _ x = v x.val)
    (hl : ∀ (n : ℕ) (x : K _⦋n+1⦌), x ∉ S.obj _ →
      Local p (v ((SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm 0)))
        (v ((SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))))) :
    ∃ z : K ⟶ C, z ≫ p = b ∧ S.ι ≫ z = a ∧ ∀ x : Vertex K, z.app _ x = v x := by
  let L := allowed b p S a v
  let π := L.ι ≫ first b p
  let ρ := L.ι ≫ second b p
  have comm : ρ ≫ p = π ≫ b := by unfold ρ π; rw [Category.assoc,Category.assoc,(fiberProductSquare b p).w]
  suffices H : ∃ q : K ⟶ (L : SSet), q ≫ π = 𝟙 K by
    obtain ⟨q,e⟩ := H
    have eq {m} (x : K.obj m) : (q.app _ x).val.val.1 = x :=
      by have h := ConcreteCategory.congr_hom (NatTrans.congr_app e m) x; exact h
    refine ⟨q ≫ ρ,by rw [Category.assoc,comm,← Category.assoc,e,Category.id_comp],?_,
      fun x => (hereV (q.app _ x)).trans (congrArg v (eq x))⟩
    apply NatTrans.ext; funext m; ext x
    exact (hereS (q.app _ x.val) (by rw [eq]; exact x.property)).trans
      (congrArg (a.app _ ·) (Subtype.ext (eq _)))
  apply skeletalLift π
  intro n x d hd
  let y := SSet.yonedaEquiv.symm x.val
  have e : d ≫ π = ∂Δ[n].ι ≫ y := by simpa using hd
  have de {m} (z : (∂Δ[n] : SSet).obj m) : (d.app _ z).val.val.1 = y.app _ z.val :=
    by have h := ConcreteCategory.congr_hom (NatTrans.congr_app e m) z; exact h
  have bd : (d ≫ ρ) ≫ p = ∂Δ[n].ι ≫ y ≫ b := by
    rw [Category.assoc,comm,← Category.assoc,e,Category.assoc]
  have sol : ∃ g : Δ[n] ⟶ C, ∂Δ[n].ι ≫ g = d ≫ ρ ∧ g ≫ p = y ≫ b ∧
      (∀ z : Vertex Δ[n], g.app _ z = v (y.app _ z)) ∧
      ∀ {m} (z : (Δ[n] : SSet).obj m) (h : y.app _ z ∈ S.obj m),
        g.app _ z = a.app _ ⟨_,h⟩ := by
    by_cases hx : x.val ∈ S.obj _
    · have u : Subcomplex.range y ≤ S := by
        rw [Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff]
        exact (SSet.yonedaEquiv.apply_symm_apply x.val).symm ▸ hx
      let g := Subcomplex.lift y u
      refine ⟨g ≫ a,?_,by rw [Category.assoc,ha,← Category.assoc,Subcomplex.lift_ι],fun z => hs _,fun z _ => rfl⟩
      apply NatTrans.ext; funext m; ext z
      exact ((hereS (d.app _ z) (by rw [de]; exact (g.app _ z.val).property)).trans
        (congrArg (a.app _ ·) (Subtype.ext (de z)))).symm
    have miss {m} (z : (Δ[n] : SSet).obj m) (h : y.app _ z ∈ S.obj m) :
        z ∈ (∂Δ[n]).obj m := by
      obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective z
      intro k
      have : Epi f := SimplexCategory.epi_iff_surjective.mpr k
      change K.map f.op x.val ∈ S.obj _ at h
      exact hx ((Subcomplex.ofSimplex_le_iff _ S).mp (by
        rw [← Subcomplex.ofSimplex_map_of_epi f x.val]
        exact (Subcomplex.ofSimplex_le_iff _ S).mpr h))
    cases n with
    | zero =>
      refine ⟨SSet.const (v x.val),SSet.boundary.hom_ext₀,?_,?_,?_⟩
      · rw [SSet.const_comp,hv]; unfold y; rw [yonedaEquiv_symm_zero,SSet.const_comp]
      · intro z; unfold y; rw [yonedaEquiv_symm_zero,constVertex,constVertex]
      · intro m z h; have u := miss z h; rw [boundary_zero] at u; contradiction
    | succ n =>
      have ptEq (z : Vertex (∂Δ[n+1] : SSet)) : (d ≫ ρ).app _ z = v (y.app _ z.val) :=
        (hereV (d.app _ z)).trans (congrArg v (de z))
      obtain ⟨g,hg,kg⟩ := boundaryLift n p _ _ bd (by rw [ptEq,ptEq]; exact hl n x.val hx)
      refine ⟨g,hg,kg,?_,?_⟩
      · intro z
        let t : Vertex (∂Δ[n+1] : SSet) := ⟨z,by rw [boundary_obj_eq_univ 0 (n+1) (by omega)]; trivial⟩
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg _) t).trans (ptEq t)
      · intro m z h
        let t : (∂Δ[n+1] : SSet).obj m := ⟨z,miss z h⟩
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg _) t).trans
          ((hereS (d.app _ t) (by rw [de]; exact h)).trans (congrArg (a.app _ ·) (Subtype.ext (de t))))
  obtain ⟨g,hg,kg,l,r⟩ := sol
  let z := pairOver y g kg.symm
  have u : Subcomplex.range z ≤ L := by
    intro m w hw
    obtain ⟨t,rfl⟩ := hw
    constructor
    · intro f
      change C.map f.op (g.app _ t) = v (K.map f.op (y.app _ t))
      rw [← NatTrans.naturality_apply,← NatTrans.naturality_apply,l]
    · intro j f h
      change C.map f.op (g.app _ t) = _
      rw [← NatTrans.naturality_apply,r _ (by rw [NatTrans.naturality_apply]; exact h)]
      exact congrArg (a.app _ ·) (Subtype.ext (NatTrans.naturality_apply y _ _))
  refine ⟨Subcomplex.lift z u,?_,(Category.comp_id _).symm⟩
  apply (cancel_mono L.ι).mp
  rw [Category.assoc,Subcomplex.lift_ι]
  exact over_ext e.symm hg

lemma sectionOfLocal [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (b : K ⟶ D) (v : Vertex K → Vertex C) (hv : ∀ x, p.app _ (v x) = b.app _ x)
    (hl : ∀ x y, Local p (v x) (v y)) :
    ∃ z : K ⟶ C, z ≫ p = b ∧ ∀ x : Vertex K, z.app _ x = v x := by
  obtain ⟨z,k,_,e⟩ := relativeLift p b ⊥ (Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _) v hv (fun x => False.elim x.property) (fun _ _ _ => hl _ _)
  exact ⟨z,k,e⟩

variable {A T : SSet.{u}}

lemma relArrowSub [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (f g : T ⟶ C) (h : f ≫ p = g ≫ p)
    (hl : ∀ x y : Vertex T, Local p (f.app _ x) (g.app _ y))
    (S : T.Subcomplex) (a : (S : SSet) ⟶ Arr C)
    (s : a ≫ src C = S.ι ≫ f) (t : a ≫ tgt C = S.ι ≫ g)
    (w : a ≫ act p = S.ι ≫ still (f ≫ p)) :
    ∃ z : T ⟶ Arr C, z ≫ src C = f ∧ z ≫ tgt C = g ∧ z ≫ act p = still (f ≫ p) ∧
      S.ι ≫ z = a := by
  let L := (∂Δ[1]).unionProd S
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] S
  have e : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry a = bd ◁ S.ι ≫ uncurry (pairEnds f g) := by
    rw [← uncurry_pre_app,← uncurry_natural_left,pairPre,(pairIff _ _ a).mpr ⟨s,t⟩]
  let d := q.desc _ _ e
  have l : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry a := q.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds f g) := q.inr_desc _ _ _
  let b := uncurry (still (f ≫ p))
  have k : d ≫ p = L.ι ≫ b := by
    apply q.hom_ext
    · rw [← Category.assoc,l,Subcomplex.unionProd.ι₁_ι_assoc,← uncurry_natural_right]
      change uncurry (a ≫ act p) = _
      rw [w,uncurry_natural_left]
    · rw [← Category.assoc,r,Subcomplex.unionProd.ι₂_ι_assoc,← uncurry_natural_right,
        pairPost,← h]
      unfold b
      rw [← uncurry_pre_app,(pairIff _ _ _).mpr ⟨stillEnd (f ≫ p) 0,stillEnd (f ≫ p) 1⟩]
  have all (x : Vertex (Δ[1] ⊗ T)) : x ∈ L.obj _ :=
    Or.inr ⟨by rw [boundary_obj_eq_univ 0 1]; trivial,Set.mem_univ _⟩
  let v (x : Vertex (Δ[1] ⊗ T)) := d.app _ ⟨x,all x⟩
  have vl (x : Vertex T) : v (stdSimplex.obj₀Equiv.symm 0,x) = f.app _ x := by
    rw [pairEnds,uncurry_curry] at r
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app r (Opposite.op ⦋0⦌))
      ((((MotKan.ins T 0).app _ x).2,x) : Vertex (bd ⊗ T))
    exact eq
  have vr (x : Vertex T) : v (stdSimplex.obj₀Equiv.symm 1,x) = g.app _ x := by
    rw [pairEnds,uncurry_curry] at r
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app r (Opposite.op ⦋0⦌))
      ((((MotKan.ins T 1).app _ x).2,x) : Vertex (bd ⊗ T))
    exact eq
  obtain ⟨z,u,m,_⟩ := relativeLift p b L d k v
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app k _) ⟨x,all x⟩)
    (fun _ => rfl) (by
      intro n x hx
      have sur : Function.Surjective (stdSimplex.asOrderHom x.1) :=
        Classical.byContradiction fun hh => hx (.inr ⟨hh,Set.mem_univ _⟩)
      obtain ⟨i,hi⟩ := sur 0
      obtain ⟨j,hj⟩ := sur 1
      have h₀ : stdSimplex.asOrderHom x.1 0 = 0 :=
        le_antisymm (((stdSimplex.asOrderHom x.1).monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
      have h₁ : stdSimplex.asOrderHom x.1 (Fin.last _) = 1 :=
        le_antisymm (Fin.le_last _) (hj ▸ (stdSimplex.asOrderHom x.1).monotone (Fin.le_last j))
      let y (i : Fin (n+2)) := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm i)
      have ye (i) : y i = (stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom x.1 i),(y i).2) := by
        apply Prod.ext
        · apply stdSimplex.ext; intro k
          have : k = 0 := by omega
          subst k; rfl
        · rfl
      change Local p (v (y 0)) (v (y (Fin.last _)))
      rw [ye 0,ye (Fin.last _),h₀,h₁,vl,vr]
      exact hl _ _)
  have z₁ : (Δ[1] ◁ S.ι) ≫ z = uncurry a := by
    rw [← Subcomplex.unionProd.ι₁_ι,Category.assoc,m,l]
  have z₂ : (∂Δ[1].ι ▷ T) ≫ z = uncurry (pairEnds f g) := by
    rw [← Subcomplex.unionProd.ι₂_ι,Category.assoc,m,r]
  have en := (pairIff f g (curry z)).mp (uncurry_injective (by rw [uncurry_pre_app,uncurry_curry,z₂]))
  exact ⟨_,en.1,en.2,uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,u]),
    uncurry_injective (by rw [uncurry_natural_left,uncurry_curry,z₁])⟩

lemma relArrow [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (f g : T ⟶ C) (h : f ≫ p = g ≫ p)
    (hl : ∀ x y : Vertex T, Local p (f.app _ x) (g.app _ y))
    (j : A ⟶ T) [Mono j] (a : A ⟶ Arr C)
    (s : a ≫ src C = j ≫ f) (t : a ≫ tgt C = j ≫ g)
    (w : a ≫ act p = j ≫ still (f ≫ p)) :
    ∃ z : T ⟶ Arr C, z ≫ src C = f ∧ z ≫ tgt C = g ∧ z ≫ act p = still (f ≫ p) ∧
      j ≫ z = a := by
  let e := asIso (Subcomplex.toRange j)
  have ej : e.inv ≫ j = (Subcomplex.range j).ι := by rw [← cancel_epi e.hom,Iso.hom_inv_id_assoc]; rfl
  obtain ⟨z,u,v,k,l⟩ := relArrowSub p f g h hl (Subcomplex.range j) (e.inv ≫ a)
    (by rw [Category.assoc,s,← Category.assoc,ej])
    (by rw [Category.assoc,t,← Category.assoc,ej])
    (by rw [Category.assoc,w,← Category.assoc,ej])
  exact ⟨z,u,v,k,by rw [← Subcomplex.toRange_ι j,Category.assoc,l]; exact Iso.hom_inv_id_assoc e _⟩
end GeoVolumeTwo.MotMappingPointwise.Border
namespace GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet Border
variable {A C T U : SSet.{u}}

abbrev Span (i : Fin 2) (b g : A ⟶ C) := paths (chooseEnd i b g) (chooseEnd i g b)
namespace Span
variable {i : Fin 2} {b g : A ⟶ C}

abbrev obj : Span i b g ⟶ A := base _ _
abbrev hom : Span i b g ⟶ Arr C := leg _ _

lemma ext {a a' : T ⟶ Span i b g}
    (s : a ≫ obj = a' ≫ obj) (t : a ≫ hom = a' ≫ hom) : a = a' := over_ext s t

lemma sides (a : T ⟶ Span i b g) :
    (a ≫ hom) ≫ atI i C = (a ≫ obj) ≫ b ∧
    (a ≫ hom) ≫ atI i.rev C = (a ≫ obj) ≫ g := by
  fin_cases i
  · exact endsOf a
  · exact ⟨(endsOf a).2,(endsOf a).1⟩

lemma make (i : Fin 2) (b g : A ⟶ C) (x : T ⟶ A) (e : T ⟶ Arr C)
    (s : e ≫ atI i C = x ≫ b) (t : e ≫ atI i.rev C = x ≫ g) :
    ∃ a : T ⟶ Span i b g, a ≫ obj = x ∧ a ≫ hom = e := by
  fin_cases i
  · exact ⟨pack (f := b) (g := g) x e s t,rfl,rfl⟩
  · exact ⟨pack (f := g) (g := b) x e t s,rfl,rfl⟩
end Span

abbrev Frame (i : Fin 2) (g : A ⟶ C) := Span i (fst C A) (snd C A ≫ g)
namespace Frame
variable {i : Fin 2} {g : A ⟶ C}

abbrev proj : Frame i g ⟶ C := Span.obj ≫ fst C A
abbrev tip : Frame i g ⟶ A := Span.obj ≫ snd C A
abbrev line : Frame i g ⟶ Arr C := Span.hom

lemma ext {a b : T ⟶ Frame i g}
    (e : a ≫ proj = b ≫ proj) (x : a ≫ tip = b ≫ tip) (l : a ≫ line = b ≫ line) :
    a = b := Span.ext (CartesianMonoidalCategory.hom_ext _ _ e x) l

lemma vertexExt {a b : Vertex (Frame i g)}
    (e : proj.app _ a = proj.app _ b) (x : tip.app _ a = tip.app _ b)
    (l : line.app _ a = line.app _ b) : a = b :=
  Subtype.ext (Prod.ext (Prod.ext e x) l)

lemma sides (a : T ⟶ Frame i g) :
    (a ≫ line) ≫ atI i C = a ≫ proj ∧ (a ≫ line) ≫ atI i.rev C = (a ≫ tip) ≫ g :=
  Span.sides a

lemma make (i : Fin 2) (g : A ⟶ C) (b : T ⟶ C) (x : T ⟶ A) (e : T ⟶ Arr C)
    (s : e ≫ atI i C = b) (t : e ≫ atI i.rev C = x ≫ g) :
    ∃ a : T ⟶ Frame i g, a ≫ proj = b ∧ a ≫ tip = x ∧ a ≫ line = e := by
  obtain ⟨a,h,k⟩ := Span.make i (fst C A) (snd C A ≫ g)
    (CartesianMonoidalCategory.lift b x) e s t
  exact ⟨a,by rw [proj,← Category.assoc,h]; rfl,by rw [tip,← Category.assoc,h]; rfl,k⟩

def pin (a : Vertex (Frame i g)) : Vertex (Span i (SSet.const (proj.app _ a)) g) :=
  ⟨(tip.app _ a,line.app _ a),by
    fin_cases i
    · change ((SSet.const (X := A) (proj.app _ a)).app _ (tip.app _ a),
        g.app _ (tip.app _ a)) = _
      rw [constVertex]
      exact a.property
    · change (g.app _ (tip.app _ a),
        (SSet.const (X := A) (proj.app _ a)).app _ (tip.app _ a)) = _
      rw [constVertex]
      exact a.property⟩

lemma inner [A.Quasicategory] [C.Quasicategory] (i : Fin 2) (g : A ⟶ C) :
    InnerFibration (proj (i := i) (g := g)) := by
  have h : InnerFibration (fst C A) := by
    constructor
    rintro _ _ _ ⟨j,l,r⟩
    refine ⟨fun {a b} w => ?_⟩
    obtain ⟨z,k⟩ := Quasicategory.hornFilling l r (a ≫ snd C A)
    exact ⟨⟨CartesianMonoidalCategory.lift b z,
      CartesianMonoidalCategory.hom_ext _ _ w.w.symm k.symm,rfl⟩⟩
  have := endsInner C
  have hb : InnerFibration (Span.obj (i := i) (b := fst C A) (g := snd C A ≫ g)) :=
    Dec.baseInner _ _
  rw [innerFibration_iff]
  exact innerFibrations.comp_mem _ _ (mem_innerFibrations _ ) (mem_innerFibrations _)

instance quasi [A.Quasicategory] [C.Quasicategory] : (Frame i g).Quasicategory := by
  have : (C ⊗ A).Quasicategory := productQuasi
  exact pathsQuasi _ _

lemma arrowExt {a b : T ⟶ Arr (Frame i g)}
    (e : a ≫ act proj = b ≫ act proj) (x : a ≫ act tip = b ≫ act tip)
    (l : a ≫ act line = b ≫ act line) : a = b := by
  apply uncurry_injective
  apply Frame.ext <;> rw [← uncurry_natural_right,← uncurry_natural_right] <;>
    first | exact congrArg uncurry e | exact congrArg uncurry x | exact congrArg uncurry l

lemma arrowSides (a : T ⟶ Arr (Frame i g)) :
    (a ≫ act line) ≫ act (atI i C) = a ≫ act proj ∧
    (a ≫ act line) ≫ act (atI i.rev C) = (a ≫ act tip) ≫ act g := by
  have h := sides (𝟙 (Frame i g))
  simp only [Category.id_comp] at h
  rw [actComp,actComp,actComp,h.1,h.2]
  exact ⟨rfl,rfl⟩

lemma arrowMake (i : Fin 2) (g : A ⟶ C) (b : T ⟶ Arr C) (x : T ⟶ Arr A)
    (w : T ⟶ Arr (Arr C)) (s : w ≫ act (atI i C) = b)
    (t : w ≫ act (atI i.rev C) = x ≫ act g) :
    ∃ a : T ⟶ Arr (Frame i g), a ≫ act proj = b ∧ a ≫ act tip = x ∧ a ≫ act line = w := by
  have l := congrArg uncurry s
  have r := congrArg uncurry t
  unfold act at l r
  rw [uncurry_natural_right] at l
  rw [uncurry_natural_right,uncurry_natural_right] at r
  obtain ⟨z,u,v,k⟩ := make i g (uncurry b) (uncurry x) (uncurry w) l r
  refine ⟨curry z,?_,?_,?_⟩ <;> apply uncurry_injective <;>
    rw [act,uncurry_natural_right,uncurry_curry] <;> assumption

lemma localOfUniversal [A.Quasicategory] [C.Quasicategory] (a b : Vertex (Frame i g))
    (h : Universal i (pin (chooseEnd i a b))) : Local proj a b := by
  intro T U e d s t l r w
  let u := tip.app _ a
  let v := tip.app _ b
  let x := restrictTo (x := u) (y := v) (e ≫ act tip)
    (by rw [src,ev,s,const_comp]) (by rw [tgt,ev,t,const_comp])
  let W := e ≫ act line
  have m : W ≫ src (Arr C) = SSet.const (line.app _ a) := by unfold W; rw [src,ev,s,const_comp]
  have n : W ≫ tgt (Arr C) = SSet.const (line.app _ b) := by unfold W; rw [tgt,ev,t,const_comp]
  have k : W ≫ act (atI i C) = U.ι ≫ d := (arrowSides e).1.trans w
  have z : W ≫ act (atI i.rev C) = (x ≫ forgetEndpoints u v) ≫ act g := (arrowSides e).2
  have sol : ∃ (x' : T ⟶ mappingSpace u v) (w' : T ⟶ Arr (Arr C)),
      U.ι ≫ x' = x ∧ U.ι ≫ w' = W ∧ w' ≫ act (atI i C) = d ∧
      w' ≫ act (atI i.rev C) = (x' ≫ forgetEndpoints _ _) ≫ act g ∧
      w' ≫ src (Arr C) = SSet.const (line.app _ a) ∧
      w' ≫ tgt (Arr C) = SSet.const (line.app _ b) := by
    fin_cases i
    · exact edgeCol U.ι g (pin a) h (pin b) d l r x W k z m n
    · obtain ⟨x',w',h₀,h₁,h₂,h₃,h₄,h₅⟩ := edgeLim U.ι g (pin b) h (pin a) d l r x W z k m n
      exact ⟨x',w',h₀,h₁,h₃,h₂,h₄,h₅⟩
  obtain ⟨x',w',hx,hw,hl,hr,hm,hn⟩ := sol
  obtain ⟨q,q₁,q₂,q₃⟩ := arrowMake i g d _ w' hl hr
  refine ⟨q,?_,?_,?_,q₁⟩
  · apply Frame.ext
    · rw [src,← ev,q₁,l,const_comp]
    · rw [src,← ev,q₂,(mem x').1,const_comp]
    · rw [src,← ev,q₃,hm,const_comp]
  · apply Frame.ext
    · rw [tgt,← ev,q₁,r,const_comp]
    · rw [tgt,← ev,q₂,(mem x').2,const_comp]
    · rw [tgt,← ev,q₃,hn,const_comp]
  · apply arrowExt
    · rw [Category.assoc,q₁,w]
    · rw [Category.assoc,q₂,← Category.assoc,hx]; rfl
    · rw [Category.assoc,q₃,hw]

lemma chooseVertex (i : Fin 2) (g : A ⟶ C) (y : Vertex C)
    (h : ∃ c : Vertex (Span i (SSet.const y) g), Universal i c) :
    ∃ a : Vertex (Frame i g), proj.app _ a = y ∧ Universal i (pin a) := by
  obtain ⟨c,hc⟩ := h
  have e : SSet.const (X := pt) (bar c) ≫ atI i C = SSet.const y ∧
      SSet.const (X := pt) (bar c) ≫ atI i.rev C = SSet.const (foot c) ≫ g := by
    have l := Span.sides (i := i) (b := SSet.const y) (g := g) (SSet.const (X := pt) c)
    rw [const_comp,const_comp (g := Span.obj),comp_const] at l
    exact l
  obtain ⟨a,u,v,w⟩ := make i g _ _ _ e.1 e.2
  let z : Vertex (Frame i g) := a.app _ PUnit.unit
  have eq {B : SSet.{u}} (f : Frame i g ⟶ B) (x : Vertex B) (k : a ≫ f = SSet.const x) :
      f.app _ z = x := by
    have d := ConcreteCategory.congr_hom (NatTrans.congr_app k (Opposite.op ⦋0⦌)) PUnit.unit
    rw [constVertex] at d; exact d
  have h₀ := eq proj y u
  have h₁ := eq tip (foot c) v
  have h₂ := eq line (bar c) w
  refine ⟨z,h₀,?_⟩
  -- Transport the type of the fiber along the equality of base vertices.
  have transport (y' : Vertex C) (c' : Vertex (Span i (SSet.const y') g)) (hy : proj.app _ z = y')
      (h₁ : tip.app _ z = foot c') (h₂ : line.app _ z = bar c') (hc' : Universal i c') :
      Universal i (pin z) := by
    subst y'
    rwa [show pin z = c' from Subtype.ext (Prod.ext h₁ h₂)]
  exact transport y c h₀ h₁ h₂ hc

end Frame
end GeoVolumeTwo.MotMappingPointwise
namespace GeoVolumeTwo.MotMappingPointwise.Family
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet Border
variable {C J K T U A B : SSet.{u}}

def inter (A B T : SSet.{u}) : A ⊗ (B ⊗ T) ⟶ B ⊗ (A ⊗ T) :=
  (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom

lemma twice (A B T : SSet.{u}) : inter A B T ≫ inter B A T = 𝟙 _ := rfl

def cross (e : T ⟶ Mapping J (Mapping K C)) : K ⊗ T ⟶ Mapping J C :=
  curry (inter J K T ≫ uncurry (uncurry e))

lemma crossPre (f : U ⟶ T) (e : T ⟶ Mapping J (Mapping K C)) :
    cross (f ≫ e) = (K ◁ f) ≫ cross e := by
  apply uncurry_injective
  rw [uncurry_natural_left,cross,cross,uncurry_curry,uncurry_curry,uncurry_natural_left,uncurry_natural_left]
  rfl

lemma crossInj {e g : T ⟶ Mapping J (Mapping K C)} (h : cross e = cross g) : e = g := by
  have k := congrArg uncurry h
  unfold cross at k
  rw [uncurry_curry,uncurry_curry] at k
  have := congrArg (inter K J T ≫ ·) k
  rw [← Category.assoc,← Category.assoc,twice,Category.id_comp,Category.id_comp] at this
  exact uncurry_injective (uncurry_injective this)

lemma crossSurj (a : K ⊗ T ⟶ Mapping J C) : ∃ e, cross e = a := by
  refine ⟨curry (curry (inter K J T ≫ uncurry a)),?_⟩
  rw [cross,uncurry_curry,uncurry_curry,← Category.assoc,twice,Category.id_comp,curry_uncurry]

def crossLeg (e : T ⟶ Arr (Mapping J (Mapping K C))) : K ⊗ T ⟶ Arr (Mapping J C) :=
  curry (inter Δ[1] K T ≫ cross (uncurry e))

lemma legPre (f : U ⟶ T) (e : T ⟶ Arr (Mapping J (Mapping K C))) :
    crossLeg (f ≫ e) = (K ◁ f) ≫ crossLeg e := by
  apply uncurry_injective
  rw [uncurry_natural_left,crossLeg,crossLeg,uncurry_curry,uncurry_curry,uncurry_natural_left,crossPre]
  rfl

lemma legInj {e g : T ⟶ Arr (Mapping J (Mapping K C))} (h : crossLeg e = crossLeg g) : e = g := by
  have k := congrArg uncurry h
  unfold crossLeg at k
  rw [uncurry_curry,uncurry_curry] at k
  have := congrArg (inter K Δ[1] T ≫ ·) k
  rw [← Category.assoc,← Category.assoc,twice,Category.id_comp,Category.id_comp] at this
  exact uncurry_injective (crossInj this)

lemma legSurj (a : K ⊗ T ⟶ Arr (Mapping J C)) : ∃ e, crossLeg e = a := by
  obtain ⟨e,h⟩ := crossSurj (inter K Δ[1] T ≫ uncurry a)
  refine ⟨curry e,?_⟩
  rw [crossLeg,uncurry_curry,h,← Category.assoc,twice,Category.id_comp,curry_uncurry]

lemma legEnd (e : T ⟶ Arr (Mapping J (Mapping K C))) (i : Fin 2) :
    crossLeg e ≫ atI i _ = cross (e ≫ atI i _) := by
  rw [atI,atI,← end_uncurry,← end_uncurry,crossLeg,uncurry_curry,crossPre]; rfl

def turn (f : J ⟶ Mapping K C) : K ⟶ Mapping J C := curry ((β_ _ _).hom ≫ uncurry f)

lemma crossFixed (f : J ⟶ Mapping K C) (x : T ⟶ Mapping K C) :
    cross (x ≫ fixedDiagram f) = fst K T ≫ turn f := by
  have h : uncurry (x ≫ fixedDiagram f) = fst J T ≫ f := by
    rw [fixedDiagram,name,← Category.assoc,uncurry_natural_left,uncurry_curry]; rfl
  apply uncurry_injective
  rw [cross,uncurry_curry,h,uncurry_natural_left,uncurry_natural_left,turn,uncurry_curry]
  rfl

lemma crossDiag (x : T ⟶ Mapping K C) :
    cross (x ≫ diagonal J _) = uncurry x ≫ diagonal J C := by
  have h : uncurry (x ≫ diagonal J _) = snd J T ≫ x := by
    rw [diagonal,uncurry_natural_left,uncurry_curry]; rfl
  apply uncurry_injective
  rw [cross,uncurry_curry,h,uncurry_natural_left,uncurry_natural_left,diagonal,uncurry_curry]
  rfl

def insert (k : Vertex K) (T : SSet.{u}) : T ⟶ K ⊗ T :=
  CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _)

lemma atK (k : Vertex K) (x : T ⟶ Mapping K C) :
    insert k T ≫ uncurry x = x ≫ evaluate C k := by
  have h := uncurry_natural_left x (𝟙 (Mapping K C))
  rw [Category.comp_id] at h
  rw [h,← Category.assoc,evaluate]
  rfl

lemma atCross (k : Vertex K) (e : T ⟶ Mapping J (Mapping K C)) :
    insert k T ≫ cross e = e ≫ (ihom J).map (evaluate C k) := by
  apply uncurry_injective
  rw [uncurry_natural_left,cross,uncurry_curry,uncurry_natural_right,← atK]
  rfl

lemma atLeg (k : Vertex K) (e : T ⟶ Arr (Mapping J (Mapping K C))) :
    insert k T ≫ crossLeg e = e ≫ act ((ihom J).map (evaluate C k)) := by
  apply uncurry_injective
  rw [uncurry_natural_left,crossLeg,uncurry_curry,act,uncurry_natural_right,← atCross]
  rfl

lemma turnAt (f : J ⟶ Mapping K C) (k : Vertex K) :
    (turn f).app _ k = Named (f ≫ evaluate C k) := by
  have h : SSet.const (X := pt) k ≫ turn f = name (f ≫ evaluate C k) := by
    apply uncurry_injective
    rw [uncurry_natural_left,turn,uncurry_curry,name,uncurry_curry,← atK]; rfl
  rw [const_comp] at h
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex] at e
  exact e

abbrev Cones (i : Fin 2) (f : J ⟶ Mapping K C) := Span i (fixedDiagram f) (diagonal J _)
abbrev Total (i : Fin 2) (J C : SSet.{u}) := Frame i (diagonal J C)
variable {i : Fin 2} {f : J ⟶ Mapping K C}

structure Models (a : T ⟶ Cones i f) (b : K ⊗ T ⟶ Total i J C) : Prop where
  base : b ≫ Frame.proj = fst K T ≫ turn f
  obj : b ≫ Frame.tip = uncurry (a ≫ Span.obj)
  line : b ≫ Frame.line = crossLeg (a ≫ Span.hom)

lemma model (a : T ⟶ Cones i f) : ∃ b, Models a b := by
  obtain ⟨b,s,t,l⟩ := Frame.make i (diagonal J C) (fst K T ≫ turn f)
    (uncurry (a ≫ Span.obj)) (crossLeg (a ≫ Span.hom))
    (by rw [legEnd,(Span.sides a).1,crossFixed])
    (by rw [legEnd,(Span.sides a).2,crossDiag])
  exact ⟨b,s,t,l⟩

lemma realize (b : K ⊗ T ⟶ Total i J C) (s : b ≫ Frame.proj = fst K T ≫ turn f) :
    ∃ a : T ⟶ Cones i f, Models a b := by
  obtain ⟨e,k⟩ := legSurj (b ≫ Frame.line)
  let x := curry (b ≫ Frame.tip)
  obtain ⟨a,l,r⟩ := Span.make i (fixedDiagram f) (diagonal J _) x e
    (crossInj (by rw [crossFixed,← legEnd,k,(Frame.sides b).1,s]))
    (crossInj (by unfold x; rw [crossDiag,uncurry_curry,← legEnd,k,(Frame.sides b).2]))
  exact ⟨a,s,by rw [l]; unfold x; rw [uncurry_curry],by rw [r,k]⟩

namespace Models
variable {a a' : T ⟶ Cones i f} {b b' : K ⊗ T ⟶ Total i J C}

lemma pre (h : Models a b) (p : U ⟶ T) : Models (p ≫ a) ((K ◁ p) ≫ b) := by
  constructor
  · rw [Category.assoc,h.base]; rfl
  · rw [Category.assoc,h.obj,Category.assoc,← uncurry_natural_left]
  · rw [Category.assoc,h.line,Category.assoc,← legPre]

lemma left (h : Models a b) (k : Models a' b) : a = a' :=
  Span.ext (uncurry_injective (h.obj.symm.trans k.obj)) (legInj (h.line.symm.trans k.line))

lemma right (h : Models a b) (k : Models a b') : b = b' :=
  Frame.ext (h.base.trans k.base.symm) (h.obj.trans k.obj.symm) (h.line.trans k.line.symm)

lemma atVertex (h : Models a b) (k : Vertex K) (t : Vertex T) :
    Frame.tip.app _ (b.app _ (k,t)) = (evaluate C k).app _ (a.app _ t).val.1 ∧
    Frame.line.app _ (b.app _ (k,t)) =
      (act ((ihom J).map (evaluate C k))).app _ (a.app _ t).val.2 := by
  have l := congrArg (insert k T ≫ ·) h.obj
  have r := congrArg (insert k T ≫ ·) h.line
  rw [atK] at l
  rw [atLeg] at r
  have x := ConcreteCategory.congr_hom (NatTrans.congr_app l _) t
  have y := ConcreteCategory.congr_hom (NatTrans.congr_app r _) t
  have w : (insert k T).app _ t = (k,t) := Prod.ext (constVertex k t) rfl
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply,w] at x y
  exact ⟨x,y⟩
end Models

structure Represents (c : Vertex (Cones i f)) (b : K ⟶ Total i J C) : Prop where
  witness : Models (SSet.const (X := pt) c) (fst K pt ≫ b)

lemma Represents.const {c : Vertex (Cones i f)} {b : K ⟶ Total i J C} (h : Represents c b)
    (T : SSet.{u}) : Models (SSet.const (X := T) c) (fst K T ≫ b) := by
  have w := h.witness.pre (toUnit T)
  rw [comp_const] at w
  exact w

lemma rep (c : Vertex (Cones i f)) : ∃ b, Represents c b := by
  obtain ⟨b,h⟩ := model (SSet.const (X := pt) c)
  exact ⟨(ρ_ K).inv ≫ b,⟨h⟩⟩

lemma ofRep (b : K ⟶ Total i J C) (s : b ≫ Frame.proj = turn f) :
    ∃ c : Vertex (Cones i f), Represents c b := by
  obtain ⟨a,h⟩ := Family.realize (f := f) (fst K pt ≫ b) (by rw [Category.assoc,s])
  let x : Vertex (Cones i f) := a.app _ PUnit.unit
  have e : SSet.const (X := pt) x = a := by
    unfold x
    rw [← const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  exact ⟨x,by constructor; rw [e]; exact h⟩

lemma Represents.base {c : Vertex (Cones i f)} {b : K ⟶ Total i J C} (h : Represents c b) :
    b ≫ Frame.proj = turn f := by
  have w := h.witness.base
  rw [Category.assoc] at w
  exact (cancel_epi (ρ_ K).hom).mp w

lemma Represents.point {c : Vertex (Cones i f)} {b : K ⟶ Total i J C} (h : Represents c b)
    (k : Vertex K) :
    Frame.tip.app _ (b.app _ k) = (evaluate C k).app _ c.val.1 ∧
    Frame.line.app _ (b.app _ k) =
      (act ((ihom J).map (evaluate C k))).app _ c.val.2 := by
  have e := h.witness.atVertex k PUnit.unit
  rw [constVertex] at e
  exact e

def ArrowModel (a : T ⟶ Arr (Cones i f)) (w : K ⊗ T ⟶ Arr (Total i J C)) : Prop :=
  Models (uncurry a) (inter K Δ[1] T ≫ uncurry w)

lemma arrowModel (a : T ⟶ Arr (Cones i f)) :
    ∃ w, ArrowModel a w := by
  obtain ⟨b,h⟩ := model (uncurry a)
  refine ⟨curry (inter Δ[1] K T ≫ b),?_⟩
  unfold ArrowModel
  rw [uncurry_curry,← Category.assoc,twice,Category.id_comp]
  exact h

lemma arrowOf (w : K ⊗ T ⟶ Arr (Total i J C))
    (k : w ≫ act Frame.proj = still (fst K T ≫ turn f)) :
    ∃ a : T ⟶ Arr (Cones i f), ArrowModel a w := by
  have l := congrArg uncurry k
  rw [act,uncurry_natural_right,still,uncurry_curry] at l
  obtain ⟨a,h⟩ := Family.realize (f := f) (inter K Δ[1] T ≫ uncurry w)
    (by rw [Category.assoc,l]; rfl)
  exact ⟨curry a,by unfold ArrowModel; rw [uncurry_curry]; exact h⟩

namespace ArrowModel
variable {a : T ⟶ Arr (Cones i f)} {w : K ⊗ T ⟶ Arr (Total i J C)}

lemma over (h : ArrowModel a w) :
    w ≫ act Frame.proj = still (fst K T ≫ turn f) := by
  have e := (show Models _ _ from h).base
  rw [Category.assoc] at e
  have l := congrArg (inter Δ[1] K T ≫ ·) e
  rw [← Category.assoc,twice,Category.id_comp] at l
  apply uncurry_injective
  rw [act,uncurry_natural_right,still,uncurry_curry,l]
  rfl

lemma boundaryAt (h : ArrowModel a w) (j : Fin 2) :
    Models (a ≫ atI j _) (w ≫ atI j _) := by
  have u := (show Models _ _ from h).pre (MappingCore.atEnd j T)
  rw [end_uncurry] at u
  rw [atI,atI,← end_uncurry w]
  exact u

lemma pre (h : ArrowModel a w) (j : U ⟶ T) : ArrowModel (j ≫ a) ((K ◁ j) ≫ w) := by
  have e := (show Models _ _ from h).pre (Δ[1] ◁ j)
  unfold ArrowModel
  rw [uncurry_natural_left,uncurry_natural_left]
  exact e

lemma left {a' : T ⟶ Arr (Cones i f)} (h : ArrowModel a w) (l : ArrowModel a' w) : a = a' :=
  uncurry_injective (Models.left h l)
end ArrowModel

/-- Relative extension over the parameter boundary gives contractibility
of the original mapping space between cones. -/
lemma transfer [C.Quasicategory] {x y : Vertex (Cones i f)} {b d : K ⟶ Total i J C}
    (hx : Represents x b) (hy : Represents y d)
    (hl : ∀ k l : Vertex K, Local Frame.proj (b.app _ k) (d.app _ l)) :
    Contractible (mappingSpace x y) := by
  have : InnerFibration (Frame.proj (i := i) (g := diagonal J C)) := Frame.inner _ _
  intro n a
  obtain ⟨w,h⟩ := arrowModel (a ≫ forgetEndpoints x y)
  have e₀ : w ≫ src _ = fst K (∂Δ[n] : SSet) ≫ b := by
    have q := h.boundaryAt 0
    change Models ((a ≫ forgetEndpoints x y) ≫ src _) _ at q
    rw [(mem a).1] at q
    exact q.right (hx.const _)
  have e₁ : w ≫ tgt _ = fst K (∂Δ[n] : SSet) ≫ d := by
    have q := h.boundaryAt 1
    change Models ((a ≫ forgetEndpoints x y) ≫ tgt _) _ at q
    rw [(mem a).2] at q
    exact q.right (hy.const _)
  have : Mono (K ◁ ∂Δ[n].ι) := by
    constructor; intro Z a b e
    apply NatTrans.ext; funext m; ext u
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app e m) u
    have hl := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    exact Prod.ext hl (Subtype.ext hr)
  obtain ⟨z,s,t,k,l⟩ := relArrow Frame.proj (fst K Δ[n] ≫ b) (fst K Δ[n] ≫ d)
    (by rw [Category.assoc,Category.assoc,hx.base,hy.base]) (fun u v => hl u.1 v.1)
    (K ◁ ∂Δ[n].ι) w e₀ e₁ (by rw [Category.assoc _ b,hx.base,stillPre]; exact h.over)
  rw [Category.assoc,hx.base] at k
  obtain ⟨q,hq⟩ := arrowOf z k
  have hs : q ≫ src _ = SSet.const x := by
    have u := hq.boundaryAt 0
    change Models _ (z ≫ src _) at u
    rw [s] at u
    exact u.left (hx.const _)
  have ht : q ≫ tgt _ = SSet.const y := by
    have u := hq.boundaryAt 1
    change Models _ (z ≫ tgt _) at u
    rw [t] at u
    exact u.left (hy.const _)
  have u := hq.pre ∂Δ[n].ι
  rw [l] at u
  exact ⟨restrictTo q hs ht,mapExt (u.left h)⟩

lemma jointOfFamily [C.Quasicategory] (i : Fin 2) (f : J ⟶ Mapping K C)
    (complete : ∀ F : J ⟶ C, ∃ c : Vertex (Span i (fixedDiagram F) (diagonal J C)), Universal i c) :
    ∃ c : Vertex (Cones i f), Universal i c ∧
      ∀ k : Vertex K, ∃ d : Vertex (Span i (fixedDiagram (f ≫ evaluate C k)) (diagonal J C)),
        d.val.1 = (evaluate C k).app _ c.val.1 ∧
        d.val.2 = (act ((ihom J).map (evaluate C k))).app _ c.val.2 ∧ Universal i d := by
  have : InnerFibration (Frame.proj (i := i) (g := diagonal J C)) := Frame.inner _ _
  have choose (k : Vertex K) : ∃ a : Vertex (Total i J C), Frame.proj.app _ a = (turn f).app _ k ∧
      Universal i (Frame.pin a) := by
    apply Frame.chooseVertex
    rw [turnAt,constName]
    exact complete _
  choose v hv hu using choose
  have localV (k l : Vertex K) : Local Frame.proj (v k) (v l) := by
    apply Frame.localOfUniversal
    unfold chooseEnd
    split_ifs
    · rename_i hi; rw [ite_eq_left hi]; exact hu k
    · rename_i hi; rw [ite_eq_right hi]; exact hu l
  obtain ⟨b,s,t⟩ := sectionOfLocal Frame.proj (turn f) v hv localV
  obtain ⟨c,hc⟩ := ofRep b s
  have hb (k : Vertex K) : Universal i (Frame.pin (b.app _ k)) := by rw [t]; exact hu _
  refine ⟨c,?_,?_⟩
  · intro d
    obtain ⟨g,hg⟩ := rep d
    have a : ∀ x y : Vertex K,
        Local Frame.proj ((chooseEnd i b g).app _ x) ((chooseEnd i g b).app _ y) := by
      intro x y
      apply Frame.localOfUniversal
      unfold chooseEnd
      split_ifs
      · rename_i hi; rw [ite_eq_left hi,ite_eq_left hi]; exact hb x
      · rename_i hi; rw [ite_eq_right hi,ite_eq_right hi]; exact hb y
    have run {c' d' : Vertex (Cones i f)} {b' g' : K ⟶ Total i J C}
        (x : Represents c' b') (y : Represents d' g')
        (l : ∀ k m : Vertex K, Local Frame.proj (b'.app _ k) (g'.app _ m)) :
        Contractible (mappingSpace c' d') := transfer x y l
    unfold between chooseEnd
    unfold chooseEnd at a
    split_ifs at a ⊢
    · exact run hc hg a
    · exact run hg hc a
  · intro k
    have eq : fixedDiagram (f ≫ evaluate C k) =
        SSet.const (X := C) (Frame.proj.app _ (b.app _ k)) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app s _) k
      rw [fixedDiagram,← constName,← turnAt]
      exact congrArg (SSet.const (X := C)) h.symm
    rw [eq]
    exact ⟨Frame.pin (b.app _ k),(hc.point k).1,(hc.point k).2,hb k⟩

lemma joint [C.Quasicategory] (f : J ⟶ Mapping K C)
    (l : ∀ F : J ⟶ C, ∃ c, IsLimit F c) (r : ∀ F : J ⟶ C, ∃ c, IsColimit F c) :
    Joint f := by
  constructor
  · obtain ⟨c,hc,k⟩ := jointOfFamily 1 f l
    refine ⟨c,hc,fun j => (imageCone_iff f _ _).mp ?_⟩
    obtain ⟨d,x,y,z⟩ := k j
    exact ⟨d,⟨x,y⟩,z⟩
  · obtain ⟨c,hc,k⟩ := jointOfFamily 0 f r
    refine ⟨c,hc,fun j => (imageCocone_iff f _ _).mp ?_⟩
    obtain ⟨d,x,y,z⟩ := k j
    exact ⟨d,⟨x,y⟩,z⟩

end GeoVolumeTwo.MotMappingPointwise.Family

namespace GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.Mot

/-- Small limits and colimits in a space-valued functor category exist and
are detected by all evaluations, with their full transformations retained. -/
theorem pointwise : MappingPointwise.Expected.pointwise.{u} := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  obtain ⟨l,r⟩ := MotMappingExistence.completeSpaces.{u}
  apply pointwiseOfJoint
  intro K _ J hJ f
  exact Family.joint f (l J hJ) (r J hJ)

end GeoVolumeTwo.MotMappingPointwise
