import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashLocalizedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashLocalizedProducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise
variable {A B C : SSet.{u+1}}

lemma read_inj {n : ℕ} : Function.Injective (readSimplex (n := n) (C := C)) := by
  intro a b h
  exact uncurry_injective ((cancel_epi (ρ_ _).inv).mp (SSet.yonedaEquiv.injective h))

lemma read_name {n : ℕ} (x : C _⦋n⦌) :
    readSimplex (name (SSet.yonedaEquiv.symm x)) = x := by
  rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]

def encode {x y : Vertex C} (e : Edge x y) : pt ⟶ Arr C := name (SSet.yonedaEquiv.symm e.edge)

lemma ptConst (f : pt ⟶ C) : SSet.const (X := pt) (f.app _ PUnit.unit) = f := by
  rw [← SSet.const_comp,show SSet.const (X := pt) PUnit.unit = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma encode_end {x y : Vertex C} (e : Edge x y) (i : Fin 2) :
    encode e ≫ evalAt C 1 i = SSet.const (C.δ i.rev e.edge) := by
  have h := readEnd (encode e) _ i (ptConst _).symm
  rw [encode,read_name] at h
  rw [h,ptConst]; rfl

lemma encode_src {x y : Vertex C} (e : Edge x y) : encode e ≫ src C = SSet.const x :=
  (encode_end e 0).trans (congrArg SSet.const e.src_eq)

lemma encode_tgt {x y : Vertex C} (e : Edge x y) : encode e ≫ tgt C = SSet.const y :=
  (encode_end e 1).trans (congrArg SSet.const e.tgt_eq)

lemma encode_act {x y : Vertex A} (e : Edge x y) (p : A ⟶ C) :
    encode e ≫ act p = encode (e.map p) := by
  apply read_inj
  rw [readAct,encode,encode,read_name,read_name]
  rfl

lemma squared {x y z w : Vertex C} (a : Edge x y) (b : Edge y w) (c : Edge x z) (d : Edge z w)
    (q : pt ⟶ Arr (Arr C)) (h₀ : q ≫ src _ = encode a) (h₁ : q ≫ tgt _ = encode d)
    (hl : q ≫ act (src _) = encode c) (hr : q ≫ act (tgt _) = encode b) :
    homMk a ≫ homMk b = homMk c ≫ homMk d := by
  let t := Square.tri q 0
  let e : Edge x w := edgeOf (t ≫ edgeRestriction C 1)
    (by unfold t; rw [(faceEnds (Square.tri q 0)).1,Square.bottom,h₀,encode_src])
    (by unfold t; rw [(faceEnds (Square.tri q 0)).2.1,Square.right,hr,encode_tgt])
  refine (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := e) (readSimplex t) ?_ ?_
    (readFace t 1))).trans (homMk_comp_homMk (Edge.CompStruct.mk
      (readSimplex (Square.tri q 1)) ?_ ?_ ?_)).symm
  · unfold t; rw [readFace,Square.bottom,h₀,encode,read_name]
  · unfold t; rw [readFace,Square.right,hr,encode,read_name]
  · rw [readFace,Square.left,hl,encode,read_name]
  · rw [readFace,Square.top,h₁,encode,read_name]
  · rw [readFace,← Square.seam]; rfl

lemma squareOfEq [C.Quasicategory] {x y z w : Vertex C}
    (a : Edge x y) (b : Edge y w) (c : Edge x z) (d : Edge z w)
    (h : homMk a ≫ homMk b = homMk c ≫ homMk d) :
    ∃ q : pt ⟶ Arr (Arr C), q ≫ src _ = encode a ∧ q ≫ tgt _ = encode d ∧
      q ≫ act (src _) = encode c ∧ q ≫ act (tgt _) = encode b := by
  obtain ⟨e,he⟩ := representative (homMk a ≫ homMk b)
  obtain ⟨u⟩ := triangle a b e he.symm
  obtain ⟨v⟩ := triangle c d e (h.symm.trans he.symm)
  let r := name (SSet.yonedaEquiv.symm u.simplex)
  let s := name (SSet.yonedaEquiv.symm v.simplex)
  obtain ⟨q,l,k⟩ := Square.glue r s (by
    apply read_inj
    unfold r s
    rw [← readFace,← readFace,read_name,read_name,u.d₁,v.d₁])
  refine ⟨q,?_,?_,?_,?_⟩ <;> apply read_inj
  · rw [← Square.bottom,l,← readFace,encode,read_name]; rw [read_name]; exact u.d₂
  · rw [← Square.top,k,← readFace,encode,read_name]; rw [read_name]; exact v.d₀
  · rw [← Square.left,k,← readFace,encode,read_name]; rw [read_name]; exact v.d₂
  · rw [← Square.right,l,← readFace,encode,read_name]; rw [read_name]; exact u.d₀

lemma encodeOf {x y : Vertex C} (a : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y) :
    encode (edgeOf a s t) = a := by
  apply read_inj
  rw [encode,read_name]
  rfl

lemma contractUnique {x y : Vertex C} (h : Contractible (mappingSpace x y)) (a b : Edge x y) :
    homMk a = homMk b := by
  obtain ⟨w,l,r⟩ := connect h (restrictTo (encode a) (encode_src a) (encode_tgt a))
    (restrictTo (encode b) (encode_src b) (encode_tgt b))
  have k {z : Vertex C} (i : Fin 2) (e : forgetEndpoints x y ≫ evalAt C 1 i = SSet.const z) :
      (w ≫ act (forgetEndpoints x y)) ≫ act (evalAt C 1 i) = encode (Edge.id z) := by
    have j : encode (Edge.id z) = ident z := by
      apply read_inj
      rw [encode,read_name,readIdent]; rfl
    unfold act
    rw [j,Category.assoc,← CategoryTheory.Functor.map_comp,e]
    apply uncurry_injective
    rw [uncurry_natural_right,comp_const,ident,uncurry_curry]
  have m := MappingUniversal.mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at m
  have u := squared a (Edge.id y) (Edge.id x) b (w ≫ act (forgetEndpoints x y))
    (by rw [src,ev,l]; rfl) (by rw [tgt,ev,r]; rfl) (k 0 m.1) (k 1 m.2)
  simpa only [homMk_id,Category.comp_id,Category.id_comp] using u

variable {f g : A ⟶ C}

def component (a : Vertex (paths f g)) : Edge (f.app _ (foot a)) (g.app _ (foot a)) :=
  edgeOf (SSet.const (bar a)) (by rw [(barEnds a _).1,const_comp])
    (by rw [(barEnds a _).2,const_comp])

lemma component_encode (a : Vertex (paths f g)) :
    encode (component a) = SSet.const (bar a) := encodeOf _ _ _

lemma commute {a b : Vertex (paths f g)} (e : Edge a b) :
    homMk (component a) ≫ homMk ((e.map (base f g)).map g) =
      homMk ((e.map (base f g)).map f) ≫ homMk (component b) := by
  refine squared _ _ _ _ (encode e ≫ act (leg f g)) ?_ ?_ ?_ ?_
  · rw [src,ev,encode_src,const_comp,component_encode]; rfl
  · erw [tgt,ev,encode_tgt,const_comp,component_encode]; rfl
  · rw [(arrSides _).1,encode_act,encode_act]
  · rw [(arrSides _).2,encode_act,encode_act]

lemma realize [C.Quasicategory] {a b : Vertex (paths f g)} (e : Edge (foot a) (foot b))
    (h : homMk (component a) ≫ homMk (e.map g) = homMk (e.map f) ≫ homMk (component b)) :
    ∃ u : Edge a b, u.map (base f g) = e := by
  obtain ⟨q,s,t,l,r⟩ := squareOfEq _ _ _ _ h
  rw [component_encode] at s t
  rw [← encode_act] at l r
  obtain ⟨v,hv,kv⟩ := bundle (encode e) q l r
  have p : v ≫ src _ = SSet.const a := by
    apply over_ext
    · erw [src,← ev,hv,encode_src,const_comp]; rfl
    · erw [src,← ev,kv,s,const_comp]; rfl
  have z : v ≫ tgt _ = SSet.const b := by
    apply over_ext
    · erw [tgt,← ev,hv,encode_tgt,const_comp]; rfl
    · erw [tgt,← ev,kv,t,const_comp]; rfl
  refine ⟨edgeOf v p z,?_⟩
  apply Edge.ext
  change (base f g).app _ (readSimplex v) = _
  rw [← readAct,hv,encode,read_name]

lemma uniqueFactor [A.Quasicategory] [C.Quasicategory] (a b : Vertex (paths f g))
    (h : Contractible (mappingSpace a b)) :
    ∃! k : mk (foot a) ⟶ mk (foot b),
      homMk (component a) ≫ (mapHomotopyCategory g).map k =
        (mapHomotopyCategory f).map k ≫ homMk (component b) := by
  obtain ⟨d,_⟩ := obtainArrow h
  let e := edgeOf (d ≫ forgetEndpoints _ _) (MappingUniversal.mem d).1 (MappingUniversal.mem d).2
  refine ⟨homMk (e.map (base f g)),?_,?_⟩
  · exact commute e
  · intro k hk
    obtain ⟨i,hi⟩ := representative k
    rw [← hi] at hk
    obtain ⟨u,hu⟩ := realize (a := a) (b := b) i hk
    have eq := congrArg (mapHomotopyCategory (base f g)).map (contractUnique h u e)
    change homMk (u.map (base f g)) = homMk (e.map (base f g)) at eq
    erw [hu] at eq
    exact hi.symm.trans eq
end GeoVolumeTwo.MotSmashLocalizedProducts
namespace GeoVolumeTwo.MotSmashLocalizedProducts
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

def send (p : A ⟶ C) {x y : Vertex A} (f : mk x ⟶ mk y) :
    mk (p.app _ x) ⟶ mk (p.app _ y) := (mapHomotopyCategory p).map f

lemma send_comp (p : A ⟶ C) {x y z : Vertex A} (f : mk x ⟶ mk y) (g : mk y ⟶ mk z) :
    send p (f ≫ g) = send p f ≫ send p g := (mapHomotopyCategory p).map_comp _ _

def pathVertex {f g : A ⟶ C} (a : Vertex A) (e : Edge (f.app _ a) (g.app _ a)) :
    Vertex (paths f g) :=
  ⟨(a,(encode e).app _ PUnit.unit),Prod.ext
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (encode_src e) _) PUnit.unit).trans
      (constVertex _ _)).symm
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (encode_tgt e) _) PUnit.unit).trans
      (constVertex _ _)).symm⟩

lemma componentPath {f g : A ⟶ C} (a : Vertex A) (e : Edge (f.app _ a) (g.app _ a)) :
    component (pathVertex (f := f) (g := g) a e) = e := by
  apply Edge.ext
  change readSimplex (SSet.const ((encode e).app _ PUnit.unit)) = _
  rw [ptConst,encode,read_name]; rfl

lemma uniqueOf {X : Type*} {P Q : X → Prop} (h : ∃! x, P x)
    (e : ∀ x, P x ↔ Q x) : ∃! x, Q x := by
  obtain ⟨x,hx,k⟩ := h
  exact ⟨x,(e x).mp hx,fun y hy => k y ((e y).mpr hy)⟩

variable [A.Quasicategory] [C.Quasicategory] {v : pt ⟶ C} {g : A ⟶ C}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {z : Vertex C}

omit [A.Quasicategory] [C.Quasicategory] in
def ray {w : Vertex C} (a : Vertex (paths g (SSet.const z)))
    (h : (SSet.const (X := A) z).app _ (foot a) = w) : Edge (g.app _ (foot a)) w :=
  ⟨(component a).edge,(component a).src_eq,(component a).tgt_eq.trans h⟩

def makeRay (g : A ⟶ C) (z : Vertex C) (x : Vertex A) (e : Edge (g.app _ x) z) :
    Vertex (paths g (SSet.const z)) :=
  pathVertex x ⟨e.edge,e.src_eq,e.tgt_eq.trans (constVertex _ _).symm⟩

lemma factor (a : Vertex (paths g (SSet.const z))) (ha : Terminal a) (b : Vertex A)
    {w : Vertex C} (hw : (SSet.const (X := A) z).app _ (foot a) = w)
    (l : mk (g.app _ b) ⟶ mk w) :
    ∃! h : mk b ⟶ mk (foot a), send g h ≫ homMk (ray a hw) = l := by
  subst w
  obtain ⟨e,he⟩ := representative l
  let d := pathVertex (f := g) (g := SSet.const z) b e
  have eq : homMk (component d) = l := by
    unfold d
    erw [componentPath]
    exact he
  apply uniqueOf (uniqueFactor d a (ha d))
  intro h
  have k : (mapHomotopyCategory (SSet.const (X := A) z)).map h =
      𝟙 (mk ((SSet.const (X := A) z).app _ (foot a))) := by
    obtain ⟨u,rfl⟩ := representative h
    have hh : u.map (SSet.const z) = Edge.id ((SSet.const (X := A) z).app _ (foot a)) := by
      apply Edge.ext
      change _ = C.σ 0 _
      exact SSet.σ_naturality_apply (SSet.const z) 0 (foot a)
    exact (congrArg homMk hh).trans (homMk_id _)
  erw [k,Category.comp_id,eq]
  exact eq_comm

omit [A.Quasicategory] [C.Quasicategory] in
lemma send_iso (p : A ⟶ C) {x y : Vertex A} {h : mk x ⟶ mk y} (k : IsIso h) :
    IsIso (send p h) := (mapHomotopyCategory p).map_isIso h

omit [A.Quasicategory] [C.Quasicategory] in
lemma move {x y : Vertex C} [C.Quasicategory] (e : Edge x y)
    (he : IsIso (homMk e)) (hy : Terminal y) : Terminal x := by
  apply moveTerminal (encode e) (encode_src e) (encode_tgt e) _ hy
  rw [encode,read_name]
  exact (good_iff e).mpr he

open Products
abbrev Fan (z : Vertex (C ⊗ C)) := paths (dup C) (SSet.const z)
def image (F : A ⟶ C) {z : Vertex (A ⊗ A)} : Fan z ⟶ Fan ((F ⊗ₘ F).app _ z) :=
  mapPaths F (F ⊗ₘ F) (by rfl) (by rw [SSet.comp_const,SSet.const_comp])

omit [A.Quasicategory] [C.Quasicategory] in
lemma image_component (F : A ⟶ C) {z : Vertex (A ⊗ A)} (a : Vertex (Fan z)) :
    ray ((image F).app _ a) (constVertex _ _) = (ray a (constVertex _ _)).map (F ⊗ₘ F) := by
  apply Edge.ext
  change readSimplex (SSet.const ((act (F ⊗ₘ F)).app _ (bar a))) =
    (F ⊗ₘ F).app _ (readSimplex (SSet.const (bar a)))
  rw [← readAct,SSet.const_comp]

omit [A.Quasicategory] in
lemma carry {x : Vertex (C ⊗ C)} (F : C ⟶ C) (a b : Vertex (Fan x))
    (ha : Terminal a) (hb : Terminal b)
    (h : Terminal ((image F).app _ a)) : Terminal ((image F).app _ b) := by
  have := productQuasi (C := C) (D := C)
  have : (Fan x).Quasicategory := pathsQuasi _ _
  have : (Fan ((F ⊗ₘ F).app _ x)).Quasicategory := pathsQuasi _ _
  obtain ⟨d,_⟩ := obtainArrow (ha b)
  let e := edgeOf (d ≫ forgetEndpoints _ _) (MappingUniversal.mem d).1 (MappingUniversal.mem d).2
  apply move (e.map (image F)) _ h
  apply send_iso (image F) (h := homMk e)
  apply (good_iff e).mp
  exact goodBetween 1 (x := a) (y := b) ha hb _ (MappingUniversal.mem d).2 (MappingUniversal.mem d).1

end GeoVolumeTwo.MotSmashLocalizedProducts
namespace GeoVolumeTwo.MotSmashLocalizedProducts
open Mot Mot.Based Mot.Based.Products SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
open MotRelations.Classes MotRelations.Param
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A C D : SSet.{u+1}}

def both {x y z w : Vertex C} (a : Edge x y) (b : Edge z w) :
    Edge (X := C ⊗ C) (x,z) (y,w) :=
  ⟨(a.edge,b.edge),Prod.ext a.src_eq b.src_eq,Prod.ext a.tgt_eq b.tgt_eq⟩

lemma pairSquare [C.Quasicategory] {x y z w : Vertex (C ⊗ C)}
    (a : Edge x y) (b : Edge y z) (c : Edge x w) (d : Edge w z)
    (h : ∀ p ∈ ({fst C C, snd C C} : Set (C ⊗ C ⟶ C)),
      homMk (a.map p) ≫ homMk (b.map p) = homMk (c.map p) ≫ homMk (d.map p)) :
    homMk a ≫ homMk b = homMk c ≫ homMk d := by
  have : (C ⊗ C).Quasicategory := productQuasi
  obtain ⟨e,he⟩ := representative (homMk a ≫ homMk b)
  obtain ⟨v⟩ := triangle a b e he.symm
  have k (p) (hp : p ∈ ({fst C C, snd C C} : Set (C ⊗ C ⟶ C))) :=
    triangle (c.map p) (d.map p) (e.map p) ((h p hp).symm.trans (homMk_comp_homMk (v.map p)))
  obtain ⟨l⟩ := k (fst C C) (by simp)
  obtain ⟨r⟩ := k (snd C C) (by simp)
  exact he.symm.trans (homMk_comp_homMk (Edge.CompStruct.mk (l.simplex,r.simplex)
    (Prod.ext l.d₂ r.d₂) (Prod.ext l.d₀ r.d₀) (Prod.ext l.d₁ r.d₁))).symm

abbrev η (U : UnitData C) (x : Vertex C) := unitEdge U.H U.s U.t x

lemma naturalPair [C.Quasicategory] (U : UnitData C) {x y z : Vertex C}
    (e : Edge (X := C ⊗ C) (z,z) (x,y)) :
    homMk e ≫ homMk (both (η U x) (η U y)) =
      homMk ((η U z).map (dup C)) ≫ homMk (e.map (U.R ⊗ₘ U.R)) := by
  apply pairSquare
  rintro p (rfl|hp)
  · exact naturality U.H U.s U.t (e.map (fst _ _))
  · obtain rfl := Set.mem_singleton_iff.mp hp
    exact naturality U.H U.s U.t (e.map (snd _ _))

def atTrans {F G : A ⟶ C} (H : A ⟶ Arr C) (s : H ≫ src C = F) (t : H ≫ tgt C = G)
    (x : Vertex A) : Edge (F.app _ x) (G.app _ x) :=
  edgeOf (SSet.const x ≫ H) (by rw [Category.assoc,s,const_comp])
    (by rw [Category.assoc,t,const_comp])

lemma naturalTrans {F G : A ⟶ C} (H : A ⟶ Arr C) (s : H ≫ src C = F) (t : H ≫ tgt C = G)
    {x y : Vertex A} (e : Edge x y) :
    homMk (atTrans H s t x) ≫ homMk (e.map G) =
      homMk (e.map F) ≫ homMk (atTrans H s t y) := by
  apply squared _ _ _ _ (encode e ≫ act H)
  · rw [src,ev,encode_src,atTrans,encodeOf]
  · rw [tgt,ev,encode_tgt,atTrans,encodeOf]
  · rw [Category.assoc,← show act (H ≫ src C) = act H ≫ act (src C) from
      (ihom Δ[1]).map_comp _ _,s,encode_act]
  · rw [Category.assoc,← show act (H ≫ tgt C) = act H ≫ act (tgt C) from
      (ihom Δ[1]).map_comp _ _,t,encode_act]

structure ProductData (p : C ⊗ C ⟶ C) where
  H : C ⊗ C ⟶ Arr (C ⊗ C)
  s : H ≫ src _ = p ≫ dup C
  t : H ≫ tgt _ = 𝟙 _
  best : ∀ z : Vertex (C ⊗ C), ∃ c : Vertex (Fan z),
    c.val.1 = p.app _ z ∧ c.val.2 = H.app _ z ∧ Terminal c

variable {p : C ⊗ C ⟶ C}
def fan (P : ProductData p) (z : Vertex (C ⊗ C)) : Vertex (Fan z) :=
  makeRay (dup C) z (p.app _ z) (atTrans P.H P.s P.t z)

lemma fan_best (P : ProductData p) (z : Vertex (C ⊗ C)) : Terminal (fan P z) := by
  obtain ⟨c,h,k,w⟩ := P.best z
  suffices c = fan P z by rwa [← this]
  apply Subtype.ext
  apply Prod.ext h
  change c.val.2 = (name (SSet.yonedaEquiv.symm (atTrans P.H P.s P.t z).edge)).app _ PUnit.unit
  change c.val.2 = (encode (atTrans P.H P.s P.t z)).app _ PUnit.unit
  rw [atTrans,encodeOf,const_comp,constVertex,k]

lemma fan_component (P : ProductData p) (z : Vertex (C ⊗ C)) :
    ray (fan P z) (constVertex _ _) = atTrans P.H P.s P.t z := by
  apply Edge.ext
  change readSimplex (SSet.const ((encode (atTrans P.H P.s P.t z)).app _ PUnit.unit)) = _
  rw [ptConst,encode,read_name]

variable [C.Quasicategory]

/-- The comparison is an actual arrow of fans. Its composite with the unit
    represents the product of the two units in the homotopy category. -/
lemma compare (P : ProductData p) (U : UnitData C) (x y : Vertex C) :
    ∃ e : Edge ((image U.R).app _ (fan P (x,y))) (fan P (U.R.app _ x,U.R.app _ y)),
      homMk (η U (p.app _ (x,y))) ≫ homMk (e.map (base _ _)) =
        homMk ((both (η U x) (η U y)).map p) := by
  have : (C ⊗ C).Quasicategory := productQuasi
  let a := fan P (x,y)
  let b := fan P (U.R.app _ x,U.R.app _ y)
  let d := (image U.R).app _ a
  obtain ⟨r,_⟩ := obtainArrow (fan_best P _ d)
  let e : Edge d b := edgeOf (r ≫ forgetEndpoints _ _) (MappingUniversal.mem r).1
    (MappingUniversal.mem r).2
  refine ⟨e,?_⟩
  have eq : send (dup C) (homMk (e.map (base _ _))) ≫ homMk (ray b (constVertex _ _)) =
      homMk (ray d (constVertex _ _)) := by
    have aux {z : Vertex (C ⊗ C)} {v w : Vertex (Fan z)} (u : Edge v w)
        {j : Vertex (C ⊗ C)} (h : (SSet.const (X := C) z).app _ (foot w) = j) :
        send (dup C) (homMk (u.map (base _ _))) ≫ homMk (ray w h) = homMk (ray v h) := by
      subst j
      have hh : (u.map (base _ _)).map (SSet.const z) =
          Edge.id ((SSet.const (X := C) z).app _ (foot w)) := by
        apply Edge.ext
        change _ = (C ⊗ C).σ 0 _
        exact SSet.σ_naturality_apply (SSet.const z) 0 (foot w)
      have k := commute u
      erw [hh,homMk_id,Category.comp_id] at k
      exact k.symm
    exact aux e _
  let m := both (η U x) (η U y)
  let l := homMk (ray a (constVertex _ _)) ≫ homMk m
  apply (factor b (fan_best P _) (foot a) (constVertex _ _) l).unique
  · rw [send_comp,Category.assoc,eq]
    unfold d
    rw [image_component]
    exact (naturalPair U (ray a (constVertex _ _))).symm
  · unfold l a b
    rw [fan_component,fan_component]
    exact (naturalTrans P.H P.s P.t m).symm

omit [C.Quasicategory] in
lemma bothIso {x y z w : Vertex C} (a : Edge x y) (b : Edge z w) (F : C ⊗ C ⟶ D)
    (ha : IsIso (homMk (a.map (lift (𝟙 C) (SSet.const z) ≫ F))))
    (hb : IsIso (homMk (b.map (lift (SSet.const y) (𝟙 C) ≫ F)))) :
    IsIso (homMk ((both a b).map F)) := by
  have k : Edge.CompStruct (both a (Edge.id z))
      (both (Edge.id y) b) (both a b) := by
    exact Edge.CompStruct.mk ((Edge.CompStruct.compId a).simplex,(Edge.CompStruct.idComp b).simplex)
      (Prod.ext (Edge.CompStruct.compId a).d₂ (Edge.CompStruct.idComp b).d₂)
      (Prod.ext (Edge.CompStruct.compId a).d₀ (Edge.CompStruct.idComp b).d₀)
      (Prod.ext (Edge.CompStruct.compId a).d₁ (Edge.CompStruct.idComp b).d₁)
  rw [← homMk_comp_homMk (k.map F)]
  apply IsIso.comp_isIso'
  · apply (good_iff _).mp
    have h := (good_iff _).mpr ha
    have e : (a.map (lift (𝟙 C) (SSet.const z))).edge = (both a (Edge.id z)).edge := by
      refine Prod.ext rfl ?_
      exact (SSet.σ_naturality_apply (SSet.const (X := C) z) 0 x).trans
        (congrArg (C.σ 0) (constVertex _ _))
    change Good (F.app _ (a.map (lift (𝟙 C) (SSet.const z))).edge) at h
    rw [e] at h
    exact h
  · apply (good_iff _).mp
    have h := (good_iff _).mpr hb
    have e : (b.map (lift (SSet.const y) (𝟙 C))).edge = (both (Edge.id y) b).edge := by
      refine Prod.ext ?_ rfl
      exact (SSet.σ_naturality_apply (SSet.const (X := C) y) 0 z).trans
        (congrArg (C.σ 0) (constVertex _ _))
    change Good (F.app _ (b.map (lift (SSet.const y) (𝟙 C))).edge) at h
    rw [e] at h
    exact h


lemma firstIso {X : Type*} [Category X] {x y z w : X}
    (a : x ⟶ y) (b : y ⟶ z) (c : z ⟶ w) (l : IsIso (a ≫ b)) (r : IsIso (b ≫ c)) :
    IsIso a := by
  have h : IsIso b := by
    let i := inv (a ≫ b) ≫ a
    have k : i ≫ b = 𝟙 _ := by unfold i; rw [Category.assoc,IsIso.inv_hom_id]
    have m : Mono b := mono_of_mono b c
    exact ⟨i,(cancel_mono b).mp (by rw [Category.assoc,k,Category.comp_id,Category.id_comp]),k⟩
  exact (isIso_comp_right_iff a b).mp l

structure IdempotentUnit (U : UnitData C) : Prop where
  post : ∀ x, IsIso (homMk ((η U x).map U.R))
  atImage : ∀ x, IsIso (homMk (η U (U.R.app _ x)))

variable {U : UnitData C}

omit [C.Quasicategory] in
lemma postFactor (h : IdempotentUnit U) {x y : Vertex C} (e : Edge (U.R.app _ x) y)
    (k : IsIso (send U.R (homMk (η U x) ≫ homMk e))) :
    IsIso (homMk e ≫ homMk (η U y)) := by
  rw [send_comp] at k
  rw [naturality U.H U.s U.t e]
  have hp : IsIso (send U.R (homMk (η U x))) := h.post x
  exact IsIso.comp_isIso' (h.atImage x) ((isIso_comp_left_iff _ _).mp k)

/-- A product of two objects fixed up to equivalence by the unit is again fixed. -/
lemma closed (P : ProductData p) (h : IdempotentUnit U) (x y : Vertex C)
    (hx : IsIso (homMk (η U x))) (hy : IsIso (homMk (η U y))) :
    IsIso (homMk (η U (p.app _ (x,y)))) := by
  obtain ⟨e,k⟩ := compare P U x y
  let q := e.map (base _ _)
  have l : IsIso (homMk (η U (p.app _ (x,y))) ≫ homMk q) := by
    unfold q
    rw [k]
    exact bothIso _ _ _ (send_iso (lift (𝟙 C) (SSet.const y) ≫ p) hx)
      (send_iso (lift (SSet.const (U.R.app _ x)) (𝟙 C) ≫ p) hy)
  exact firstIso _ _ _ l (postFactor h q (send_iso U.R l))

def StableFor (p : C ⊗ C ⟶ C) (R : C ⟶ C) : Prop :=
  ∀ x : Vertex C, ∀ a : Relations.Arrow C, Good (R.app _ a) →
    Good ((lift (SSet.const x) (𝟙 _) ≫ p ≫ R).app _ a) ∧
    Good ((lift (𝟙 _) (SSet.const x) ≫ p ≫ R).app _ a)

/-- Apply stability in each slot to invert the product of the units after
    reflection. The comparison then has invertible apex, so it is an
    equivalence in the fan category. -/
lemma preserveFan (P : ProductData p) (h : IdempotentUnit U) (s : StableFor p U.R)
    {z : Vertex (C ⊗ C)} (a : Vertex (Fan z)) (ha : Terminal a) :
    Terminal ((image U.R).app _ a) := by
  obtain ⟨x,y⟩ := z
  apply carry U.R (fan P (x,y)) a (fan_best P _) ha
  obtain ⟨e,k⟩ := compare P U x y
  have : (C ⊗ C).Quasicategory := productQuasi
  have : (Fan ((U.R ⊗ₘ U.R).app _ (x,y))).Quasicategory := pathsQuasi _ _
  apply move e _ (fan_best P _)
  apply (good_iff e).mp
  apply pathsGood
  apply (good_iff (e.map (base _ _))).mpr
  have hy := closed P h (U.R.app _ x) (U.R.app _ y) (h.atImage x) (h.atImage y)
  apply (isIso_comp_right_iff _ (homMk (η U (p.app _ (U.R.app _ x,U.R.app _ y))))).mp
  apply postFactor h (x := p.app _ (x,y))
  rw [k]
  exact bothIso (η U x) (η U y) (p ≫ U.R)
    ((good_iff _).mp (s y _ ((good_iff _).mpr (h.post x))).2)
    ((good_iff _).mp (s _ _ ((good_iff _).mpr (h.post y))).1)

end GeoVolumeTwo.MotSmashLocalizedProducts
namespace GeoVolumeTwo.MotSmashLocalizedProducts
open Mot Mot.Based Mot.Based.Products SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
open MotRelationsTransfer (Full inclusion_mono lift_family)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A B C D T : SSet.{u+1}}

lemma fullPair {i : A ⟶ C} (h : Full i) : Full (i ⊗ₘ i) := by
  intro T a ha
  obtain ⟨l,hl,ul⟩ := h T (a ≫ fst _ _) (fun t => by
    obtain ⟨z,e⟩ := ha t
    exact ⟨z.1,congrArg Prod.fst e⟩)
  obtain ⟨r,hr,ur⟩ := h T (a ≫ snd _ _) (fun t => by
    obtain ⟨z,e⟩ := ha t
    exact ⟨z.2,congrArg Prod.snd e⟩)
  refine ⟨lift l r,?_,?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · exact hl
    · exact hr
  · intro b hb
    apply CartesianMonoidalCategory.hom_ext
    · exact ul (b ≫ fst _ _) (congrArg (· ≫ fst _ _) hb)
    · exact ur (b ≫ snd _ _) (congrArg (· ≫ snd _ _) hb)

lemma liftPaths {i : A ⟶ B} {j : C ⟶ D} (hi : Full i) (hj : Full j)
    {f g : A ⟶ C} {h k : B ⟶ D} (s : i ≫ h = f ≫ j) (t : i ≫ k = g ≫ j)
    (a : T ⟶ paths h k) (ha : ∀ x : Vertex T, ∃ y : Vertex A,
      i.app _ y = (a ≫ base _ _).app _ x) :
    ∃! b : T ⟶ paths f g, b ≫ mapPaths i j s t = a := by
  obtain ⟨v,e,u⟩ := hi T _ ha
  obtain ⟨w,r,p,q⟩ := lift_family hj (a ≫ leg _ _) (v ≫ f) (v ≫ g)
    (by rw [(endsOf a).1,Category.assoc v,← s,← Category.assoc v,e])
    (by rw [(endsOf a).2,Category.assoc v,← t,← Category.assoc v,e])
  refine ⟨pack v w p q,over_ext e r,?_⟩
  intro b hb
  apply over_ext
  · exact u (b ≫ base _ _) (congrArg (· ≫ base _ _) hb)
  · have : Mono j := inclusion_mono hj
    have : Mono (act j) := by
      constructor
      intro K l m eq
      apply uncurry_injective
      apply (cancel_mono j).mp
      rw [← uncurry_natural_right,← uncurry_natural_right,eq]
    apply (cancel_mono (act j)).mp
    change (b ≫ leg _ _) ≫ act j = w ≫ act j
    rw [r]
    exact congrArg (· ≫ leg _ _) hb

lemma fullFan {i : A ⟶ C} (hi : Full i) (z : Vertex (A ⊗ A)) :
    Full (image (z := z) i) := by
  intro T a ha
  unfold image
  apply liftPaths hi (fullPair hi)
  intro t
  obtain ⟨v,e⟩ := ha t
  exact ⟨foot v,congrArg (fun w => foot w) e⟩

lemma reflectTerminal {i : A ⟶ C} (hi : Full i) (a : Vertex A)
    (h : Terminal (i.app _ a)) : Terminal a := by
  intro b n d
  let f : mappingSpace b a ⟶ mappingSpace (i.app _ b) (i.app _ a) :=
    mapPaths (𝟙 _) i (by rw [comp_const,SSet.const_comp]) (by rw [comp_const,SSet.const_comp])
  obtain ⟨w,e⟩ := h (i.app _ b) n (d ≫ f)
  obtain ⟨v,q,s,t⟩ := lift_family hi (w ≫ forgetEndpoints _ _) (SSet.const b) (SSet.const a)
    (by rw [(MappingUniversal.mem w).1,SSet.const_comp]) (by rw [(MappingUniversal.mem w).2,SSet.const_comp])
  refine ⟨restrictTo v s t,mapExt ?_⟩
  have : Mono i := inclusion_mono hi
  apply uncurry_injective
  apply (cancel_mono i).mp
  rw [← uncurry_natural_right,← uncurry_natural_right]
  apply congrArg uncurry
  change (∂Δ[n].ι ≫ v) ≫ act i = _
  rw [Category.assoc,q,← Category.assoc,e]
  rfl

lemma liftFan {i : A ⟶ C} (hi : Full i) (z : Vertex (A ⊗ A))
    (a : Vertex (Fan ((i ⊗ₘ i).app _ z))) (ha : ∃ y, i.app _ y = foot a) :
    ∃ b : Vertex (Fan z), (image i).app _ b = a := by
  obtain ⟨y,hy⟩ := ha
  obtain ⟨b,hb,_⟩ := liftPaths hi (fullPair hi)
    (f := dup A) (g := SSet.const z) (h := dup C) (k := SSet.const ((i ⊗ₘ i).app _ z))
    rfl (by rw [comp_const,const_comp]) (SSet.const (X := pt) a)
    (fun t => ⟨y,hy.trans (congrArg (fun v => foot v) (constVertex a t).symm)⟩)
  exact ⟨b.app _ PUnit.unit,(ConcreteCategory.congr_hom (NatTrans.congr_app hb (Opposite.op ⦋0⦌)) PUnit.unit).trans
    (constVertex (A := pt) a PUnit.unit)⟩

lemma fullIso (i : A ⟶ C) [IsIso i] : Full i := by
  intro T a _
  exact ⟨a ≫ inv i,by simp,fun b hb => (cancel_mono i).mp (by simp [hb])⟩

lemma terminalIso (i : A ⟶ C) [IsIso i] (a : Vertex A) (ha : Terminal a) :
    Terminal (i.app _ a) := by
  apply reflectTerminal (fullIso (inv i))
  change Terminal ((i ≫ inv i).app _ a)
  rw [IsIso.hom_inv_id]
  exact ha

lemma pairDiagonal (C : SSet.{u+1}) : dup C ≫ pairing C = diagonal bd C := by
  rw [pairing,pairPre,dup,lift_fst,lift_snd]
  apply uncurry_injective
  rw [pairEnds,diagonal,uncurry_curry,uncurry_curry]
  apply (cancel_epi (β_ C bd).hom).mp
  exact MotKan.both_ext rfl rfl

lemma pairRep (f : bd ⟶ C) : ∃ z, (pairing C).app _ z = Named f := by
  refine ⟨(inv (pairing C)).app _ (Named f),?_⟩
  change (inv (pairing C) ≫ pairing C).app _ (Named f) = _
  rw [IsIso.inv_hom_id]
  rfl

def coneOf {z : Vertex (C ⊗ C)} {f : bd ⟶ C} (h : (pairing C).app _ z = Named f) :
    Fan z ⟶ cones f :=
  mapPaths (𝟙 C) (pairing C) (by rw [Category.id_comp,pairDiagonal])
    (by rw [Category.id_comp,const_comp,h,constName]; rfl)

instance coneOfIso {z : Vertex (C ⊗ C)} {f : bd ⟶ C} (h : (pairing C).app _ z = Named f) :
    IsIso (coneOf h) := by
  have liftAll (T : SSet.{u+1}) (a : T ⟶ cones f) : ∃! b, b ≫ coneOf h = a := by
    unfold coneOf
    apply liftPaths (fullIso _) (fullIso _)
    exact fun _ => ⟨_,rfl⟩
  obtain ⟨g,e,_⟩ := liftAll _ (𝟙 _)
  refine ⟨g,?_,e⟩
  apply (liftAll _ (coneOf h)).unique
  · rw [Category.assoc,e,Category.comp_id]
  · exact Category.id_comp _

lemma pairNat (F : A ⟶ C) : (F ⊗ₘ F) ≫ pairing C = pairing A ≫ (ihom bd).map F := by
  rw [pairing,pairing,pairPre,pairPost]
  rfl

lemma pairMap (F : A ⟶ C) {z : Vertex (A ⊗ A)} {f : bd ⟶ A}
    (h : (pairing A).app _ z = Named f) :
    (pairing C).app _ ((F ⊗ₘ F).app _ z) = Named (f ≫ F) := by
  change ((F ⊗ₘ F) ≫ pairing C).app _ z = _
  rw [pairNat]
  change ((ihom bd).map F).app _ ((pairing A).app _ z) = _
  rw [h]
  have e : name f ≫ (ihom bd).map F = name (f ≫ F) := by
    rw [name,name,← curry_natural_right,Category.assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit

lemma pathComp {X Y : SSet.{u+1}} {f g : A ⟶ B} {h k : C ⟶ D} {l m : X ⟶ Y}
    (a : A ⟶ C) (b : B ⟶ D) (p : C ⟶ X) (q : D ⟶ Y)
    (r : a ≫ h = f ≫ b) (t : a ≫ k = g ≫ b)
    (u : p ≫ l = h ≫ q) (v : p ≫ m = k ≫ q) :
    mapPaths a b r t ≫ mapPaths p q u v =
      mapPaths (a ≫ p) (b ≫ q) (f := f) (g := g) (h := l) (k := m)
        (by rw [Category.assoc,u,← Category.assoc,r,Category.assoc])
        (by rw [Category.assoc,v,← Category.assoc,t,Category.assoc]) := by
  apply over_ext
  · rfl
  exact actComp (leg f g) b q

lemma pathEq {f g : A ⟶ B} {h k : C ⟶ D}
    {a a' : A ⟶ C} {b b' : B ⟶ D}
    {r : a ≫ h = f ≫ b} {t : a ≫ k = g ≫ b}
    {u : a' ≫ h = f ≫ b'} {v : a' ≫ k = g ≫ b'}
    (e : a = a') (d : b = b') :
    mapPaths a b r t = mapPaths a' b' u v := by subst a' b'; rfl

/-- Naturality of the fan-to-cone isomorphism on the entire path object. -/
lemma coneNat (F : A ⟶ C) {z : Vertex (A ⊗ A)} {f : bd ⟶ A}
    (h : (pairing A).app _ z = Named f) :
    coneOf h ≫ mapCone f F = image (z := z) F ≫ coneOf (pairMap F h) := by
  unfold coneOf image mapCone
  rw [pathComp,pathComp]
  exact pathEq ((Category.id_comp F).trans (Category.comp_id F).symm) (pairNat F).symm

lemma transfer (F : A ⟶ C)
    (h : ∀ z : Vertex (A ⊗ A), ∀ a : Vertex (Fan z), Terminal a → Terminal ((image F).app _ a))
    (f : bd ⟶ A) (c : Vertex (cones f)) (hc : Mot.IsLimit f c) :
    Mot.IsLimit (f ≫ F) ((mapCone f F).app _ c) := by
  obtain ⟨z,e⟩ := pairRep f
  let a := (inv (coneOf e)).app _ c
  have q : (coneOf e).app _ a = c := by
    change (inv (coneOf e) ≫ coneOf e).app _ c = _
    rw [IsIso.inv_hom_id]; rfl
  have k := terminalIso (coneOf (pairMap F e)) _ (h z a (terminalIso (inv (coneOf e)) c hc))
  rw [← q]
  change Terminal ((coneOf e ≫ mapCone f F).app _ a)
  rw [coneNat]
  exact k

open MotRelations.Classes MotRelations.Param
def ReflectsWith (L : A ⟶ B) (i : B ⟶ A) (U : UnitData A) : Prop :=
  U.R = L ≫ i ∧ (∀ x, IsIso (homMk ((η U x).map L))) ∧
    ∀ y, IsIso (homMk (η U (i.app _ y)))

/-- Compose the units using a triangle. The transformation W compares the
    identity of the intermediate category with inclusion followed by reflection. -/
lemma composeUnits [A.Quasicategory] {L : A ⟶ B} {i : B ⟶ A} {M : B ⟶ C} {j : C ⟶ B}
    {U : UnitData A} {V W : UnitData B}
    (h : ReflectsWith L i U) (k : ReflectsWith M j V)
    (w : W.R = i ≫ L) (hw : ∀ y, IsIso (homMk (η W y))) :
    ∃ R : UnitData A, ReflectsWith (L ≫ M) (j ≫ i) R := by
  obtain ⟨rU,u,us,ut⟩ := U
  obtain ⟨rV,v,vs,vt⟩ := V
  have eU : rU = L ≫ i := h.1
  have eV : rV = M ≫ j := k.1
  subst eU eV
  let U : UnitData A := ⟨L ≫ i,u,us,ut⟩
  let V : UnitData B := ⟨M ≫ j,v,vs,vt⟩
  let G := (L ≫ V.H) ≫ act i
  have gs : G ≫ src A = L ≫ i := by
    unfold G
    rw [src,ev,Category.assoc L,show V.H ≫ evalAt B 1 0 = 𝟙 B from V.s,Category.comp_id]
  have gt : G ≫ tgt A = (L ≫ M) ≫ (j ≫ i) := by
    unfold G
    rw [tgt,ev,Category.assoc L,show V.H ≫ evalAt B 1 1 = V.R from V.t,Category.assoc,Category.assoc,Category.assoc]
  obtain ⟨d,l,r⟩ := Comparison.compose U.H G (by rw [U.t,gs])
  let R : UnitData A := ⟨(L ≫ M) ≫ (j ≫ i),d ≫ edgeRestriction A 1,
    by rw [(faceEnds d).1,l,U.s],by rw [(faceEnds d).2.1,r,gt]⟩
  have eq (x : Vertex A) :
      homMk (η R x) = homMk (η U x) ≫ homMk ((η V (L.app _ x)).map i) := by
    symm
    apply homMk_comp_homMk
    refine Edge.CompStruct.mk (readSimplex (SSet.const x ≫ d)) ?_ ?_ ?_
    · rw [readFace,Category.assoc,l]; rfl
    · rw [readFace,Category.assoc,r]
      change readSimplex (SSet.const x ≫ (L ≫ V.H) ≫ act i) =
        i.app _ (readSimplex (SSet.const (L.app _ x) ≫ V.H))
      rw [← Category.assoc,readAct,← Category.assoc,const_comp]
    · rw [readFace,Category.assoc]; rfl
  refine ⟨R,rfl,?_,?_⟩
  · intro x
    have aux (y : Vertex B) : IsIso (send M (send (i ≫ L) (homMk (η V y)))) := by
      rw [← w]
      have a := naturality W.H W.s W.t (η V y)
      have b := congrArg (send M) a
      rw [send_comp,send_comp] at b
      have hh : IsIso (send M (homMk (η W y))) := send_iso M (hw _)
      apply (isIso_comp_left_iff (send M (homMk (η W y))) _).mp
      erw [← b]
      exact IsIso.comp_isIso' (k.2.1 y) (send_iso M (hw _))
    change IsIso (send (L ≫ M) (homMk (η R x)))
    rw [eq x,send_comp]
    apply IsIso.comp_isIso' (send_iso M (h.2.1 x))
    exact aux (L.app _ x)
  · intro x
    have a (y : Vertex C) : IsIso (homMk (η V ((i ≫ L).app _ (j.app _ y)))) := by
      rw [← w]
      have b := naturality V.H V.s V.t (η W (j.app _ y))
      have hh := hw (j.app _ y)
      apply (isIso_comp_left_iff (homMk (η W (j.app _ y))) _).mp
      rw [b]
      exact IsIso.comp_isIso' (k.2.2 y) (send_iso V.R hh)
    rw [eq _]
    exact IsIso.comp_isIso' (h.2.2 _) (send_iso i (a x))

open Mot.Relations (LocalImage UnitProperty)
variable {S : Set (Relations.Arrow A)} {L : A ⟶ B} {i : B ⟶ A}

lemma unitData [A.Quasicategory] [B.Quasicategory]
    (hi : LocalImage S i) (hu : UnitProperty S L i) :
    ∃ U : UnitData A, ReflectsWith L i U := by
  obtain ⟨H,s,t,h⟩ := hu
  refine ⟨⟨L ≫ i,H,s,t⟩,rfl,?_,?_⟩
  · intro x
    apply (good_iff _).mp
    change Good (L.app _ (unitEdge H s t x).edge)
    rw [unitEdge_eq]
    exact unit_inversion L hi ⟨H,s,t,h⟩ _ (h x)
  · intro y
    apply (good_iff _).mp
    change Good (unitEdge H s t (i.app _ y)).edge
    rw [unitEdge_eq]
    exact unit_local H s t (fun x => hi.1 (L.app _ x)) h _ (hi.1 y)

lemma twoUnits [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {T : Set (Relations.Arrow B)} {M : B ⟶ C} {j : C ⟶ B}
    (hi : LocalImage S i) (hu : UnitProperty S L i)
    (hj : LocalImage T j) (hv : UnitProperty T M j) :
    ∃ U : UnitData A, ReflectsWith (L ≫ M) (j ≫ i) U := by
  obtain ⟨U,h⟩ := unitData hi hu
  obtain ⟨V,k⟩ := unitData hj hv
  obtain ⟨K,s,t,w⟩ := unit_on_image L hi hu
  apply composeUnits (W := ⟨i ≫ L,K,s,t⟩) h k rfl
  intro y
  apply (good_iff _).mp
  change Good (unitEdge K s t y).edge
  rw [unitEdge_eq]
  exact w y

lemma fullComp {j : C ⟶ B} (hi : Full i) (hj : Full j) : Full (j ≫ i) := by
  intro T a ha
  obtain ⟨b,e,u⟩ := hi T a (fun x => by
    obtain ⟨y,r⟩ := ha x
    exact ⟨j.app _ y,r⟩)
  have : Mono i := inclusion_mono hi
  obtain ⟨c,r,v⟩ := hj T b (fun x => by
    obtain ⟨y,h⟩ := ha x
    have k : SSet.const (X := pt) (j.app _ y) = SSet.const (b.app _ x) := by
      apply (cancel_mono i).mp
      rw [const_comp,const_comp]
      exact congrArg SSet.const (h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app e _) x).symm)
    exact ⟨y,by simpa only [constVertex] using ConcreteCategory.congr_hom (NatTrans.congr_app k (Opposite.op ⦋0⦌)) PUnit.unit⟩)
  exact ⟨c,by change c ≫ j ≫ i = a; rw [← Category.assoc,r,e],fun d hd => v d (u _ ((Category.assoc _ _ _).trans hd))⟩

def Replete (i : B ⟶ A) : Prop :=
  ∀ (x : Vertex A) (y : Vertex B), (mk x ≅ mk (i.app _ y)) → ∃ z, i.app _ z = x

lemma replete [A.Quasicategory] [B.Quasicategory]
    {T : Set (Relations.Arrow B)} {j : C ⟶ B}
    (hi : LocalImage S i) (hj : LocalImage T j) : Replete (j ≫ i) := by
  intro x y e
  obtain ⟨z,rfl⟩ := MotRelations.Reflection.local_lift hi (MotLocal.isoLocal e (hi.1 (j.app _ y)))
  obtain ⟨f,hf⟩ := (full_hom hi z (j.app _ y)).2 e.hom
  obtain ⟨g,hg⟩ := (full_hom hi (j.app _ y) z).2 e.inv
  let F := mapHomotopyCategory i
  have a : F.map f = e.hom := hf
  have b : F.map g = e.inv := hg
  let l : mk z ≅ mk (j.app _ y) := ⟨f,g,(full_hom hi _ _).1 (by
    change F.map (f ≫ g) = F.map (𝟙 _)
    rw [F.map_comp,a,b,e.hom_inv_id,F.map_id]; rfl),(full_hom hi _ _).1 (by
    change F.map (g ≫ f) = F.map (𝟙 _)
    rw [F.map_comp,a,b,e.inv_hom_id,F.map_id]; rfl)⟩
  obtain ⟨w,hw⟩ := MotRelations.Reflection.local_lift hj (MotLocal.isoLocal l (hj.1 y))
  exact ⟨w,congrArg (i.app _) hw⟩

lemma image_comp (F : A ⟶ B) (G : B ⟶ C) (z : Vertex (A ⊗ A)) :
    image (z := z) F ≫ image G = image (F ≫ G) := by
  unfold image
  rw [pathComp]
  exact pathEq rfl rfl

lemma descend [A.Quasicategory] {U : UnitData A} (hi : Full i) (hr : Replete i)
    (hu : ReflectsWith L i U)
    {p : A ⊗ A ⟶ A} (P : ProductData p) (s : StableFor p (L ≫ i)) :
    (∀ f : bd ⟶ B, ∃ d, Mot.IsLimit f d) ∧
    ∀ (g : bd ⟶ A) (c : Vertex (cones g)), Mot.IsLimit g c →
      ∃ d, MappingPointwise.imageCone L g c d ∧ Mot.IsLimit (g ≫ L) d := by
  obtain ⟨r,u,us,ut⟩ := U
  have er : r = L ≫ i := hu.1
  subst er
  let U : UnitData A := ⟨L ≫ i,u,us,ut⟩
  have h : IdempotentUnit U := ⟨fun x => send_iso i (hu.2.1 x),fun x => hu.2.2 (L.app _ x)⟩
  constructor
  · intro f
    obtain ⟨⟨x,y⟩,e⟩ := pairRep f
    let a := fan P (i.app _ x,i.app _ y)
    have q : IsIso (homMk (η U (foot a))) :=
      closed P h _ _ (hu.2.2 x) (hu.2.2 y)
    obtain ⟨b,k⟩ := liftFan hi (x,y) a (hr _ (L.app _ (foot a)) (asIso (homMk (η U (foot a)))))
    refine ⟨_,terminalIso (coneOf e) b (reflectTerminal (fullFan hi _) b ?_)⟩
    rw [k]
    exact fan_best P _
  · intro g c hc
    apply (imageCone_iff g L c).mpr
    apply transfer L _ g c hc
    intro z a ha
    apply reflectTerminal (fullFan hi _)
    change Terminal ((image L ≫ image i).app _ a)
    rw [image_comp]
    exact preserveFan P h s a ha

end GeoVolumeTwo.MotSmashLocalizedProducts
namespace GeoVolumeTwo.Mot.Based
open Motivic Relations MotSmashLocalizedProducts MotMappingCore Pointwise
open MotRelations.Classes
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem localizedProducts : Expected.localizedProducts.{u} := by
  intro k _ M p adj _ l stable
  have : (P k).Quasicategory := MotLocal.quasi M.ambient.1
  have : M.nis.D.Quasicategory := MotLocal.quasi M.nis.generated.1
  have : M.line.D.Quasicategory := MotLocal.quasi M.line.generated.1
  have : (P k ⊗ P k).Quasicategory := productQuasi
  obtain ⟨H,s,t,w⟩ := adj.counit
  obtain ⟨U,hu⟩ := twoUnits M.nis.full M.nis.unit M.line.full M.line.unit
  have hi := fullComp (full_of_local M.nis.full) (full_of_local M.line.full)
  have r (a : Arrow M.line.D) (h : Good ((inclusion M).app _ a)) : Good a :=
    reflects M.line.full _ (reflects M.nis.full _ h)
  apply descend (L := l) (i := inclusion M) hi (replete M.nis.full M.line.full) hu
    (p := p) ⟨H,s,t,w⟩
  intro x a h
  have ha : Inverts {a} l := by
    rintro b (hb : b = a)
    subst b
    exact r _ h
  obtain ⟨u,v⟩ := stable x a ha
  exact ⟨good_map (inclusion M) (u a rfl),good_map (inclusion M) (v a rfl)⟩
end GeoVolumeTwo.Mot.Based
