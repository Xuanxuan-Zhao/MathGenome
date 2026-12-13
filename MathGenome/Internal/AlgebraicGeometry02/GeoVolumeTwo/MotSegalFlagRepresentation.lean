import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalFlagRepresentation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalFullyFaithful
open Mot MotCategoriesComparison MotCategoriesQuasi MotMappingCore.Pointwise
variable {A B C D T U : SSet.{u}}
variable [C.Quasicategory] [D.Quasicategory]

open Strict MotMappingCore Mot.MappingCore
open MotMappingEnriched (ordered lastLower last_spec last_image last_union)
variable {n m l : SimplexCategory}
namespace Target

def change (J : Index n ⥤ SimplexCategoryᵒᵖ) (t : Transformation C D (stdSimplex.obj n)) :
    Param.Change.{u} n where
  F := J ⋙ gamma.obj C
  G := J ⋙ gamma.obj D
  left i := coreKan (C := Mapping (stdSimplex.obj (J.obj i).unop) C)
  right i := coreKan (C := Mapping (stdSimplex.obj (J.obj i).unop) D)
  z i := (β_ _ _).hom ≫ t.app (J.obj i)
  nat i j f := by
    exact congrArg (fun f => (β_ _ _).hom ≫ f) (t.natural (J.map f))

def panel (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    simplexIndex.{u}.op ⊗ (Δ[1] ⊗ up.obj (transformations C D)) ⟶ Spaces.{u} where
  app k := ↾fun x => (change (n := k.unop) (C := C) (D := D) (indices x.1) x.2.2.down).diagram
    (stdSimplex.objEquiv x.2.1)
  naturality := by
    intro k j f
    ext x
    change (change (n := j.unop) (indices (simplexIndex.op.map f.unop.op x.1))
      (changeParameter (C := C) (D := D) x.2.2.down (stdSimplex.map f.unop))).diagram
      (f.unop ≫ stdSimplex.objEquiv x.2.1) =
      CoherentSimplex.restrict f.unop ((change (n := k.unop) (C := C) (D := D)
        (indices x.1) x.2.2.down).diagram (stdSimplex.objEquiv x.2.1))
    rw [indices_nat,Param.Change.restrict]
    rfl

def into (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    up.obj (transformations C D) ⟶
      mappingSpace (Coherent.nerveMap.app _ (Coherent.point C))
        (Coherent.nerveMap.app _ (Coherent.point D)) :=
  Hom.wrap (curry (panel C D)) (by
    rw [Coherent.point_map,gammaPoint,constName]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_natural_left,name,uncurry_curry,uncurry_curry]
    rfl) (by
    rw [Coherent.point_map,gammaPoint,constName]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_natural_left,name,uncurry_curry,uncurry_curry]
    rfl)

lemma into_eq : Hom.panel (into C D) = curry (panel C D) := Hom.unwrap _ _ _
end Target
open MotSegalFlagResolution

def testTransport (n : ℕ) : Transport.{u} n where
  simplex := NatIso.ofComponents (fun _ => (Equiv.ulift.trans Equiv.ulift |>.trans Equiv.ulift.symm).toIso) (by intros; rfl)
  bd := NatIso.ofComponents (fun _ => Equiv.toIso
    ⟨fun z => ⟨⟨z.down.val.down⟩,z.down.property⟩,
     fun z => ⟨⟨⟨z.val.down⟩,z.property⟩⟩,fun _ => rfl,fun _ => rfl⟩) (by intros; rfl)
  prism := NatIso.ofComponents (fun _ => Equiv.toIso
    ⟨fun z => (⟨z.down.1.down⟩,⟨z.down.2.down⟩),
     fun z => ⟨⟨z.1.down⟩,⟨z.2.down⟩⟩,fun _ => rfl,fun _ => rfl⟩) (by intros; rfl)
  wall := NatIso.ofComponents (fun _ => Equiv.toIso
    ⟨fun z => (⟨⟨z.down.1.val.down⟩,z.down.1.property⟩,⟨z.down.2.down⟩),
     fun z => ⟨⟨⟨z.1.val.down⟩,z.1.property⟩,⟨z.2.down⟩⟩,fun _ => rfl,fun _ => rfl⟩) (by intros; rfl)
  inc := rfl
  side := rfl
  start := rfl
  stop := rfl
  proj := rfl
  startBd := rfl
  stopBd := rfl
  projBd := rfl

theorem transport : Expected.transport.{u} := fun n => ⟨testTransport n⟩

namespace Represent
variable (f : up.obj T ⟶ up.obj (transformations C D))
def get (t : T.obj (op n)) : Transformation C D (stdSimplex.obj n) :=
  (f.app _ ⟨t⟩).down

omit [C.Quasicategory] [D.Quasicategory] in
lemma get_nat (a : m ⟶ n) (t : T.obj (op n)) :
    get f (T.map a.op t) = changeParameter (get f t) (stdSimplex.map a) :=
  congrArg ULift.down (NatTrans.naturality_apply f a.op ⟨t⟩)

def decode : (tensor (gamma.obj C)).obj T ⟶ gamma.obj D where
  app j :=
    { app m := ↾fun z => ((get f z.2).app j).app m (z.1,stdSimplex.objEquiv.symm (𝟙 m.unop))
      naturality := by
        intro m l a
        ext z : 3
        change ((get f (T.map a.unop.op z.2)).app j).app _ _ = _
        rw [get_nat]
        have H := NatTrans.naturality_apply ((get f z.2).app j) a
          (show ((gamma.obj C).obj j ⊗ stdSimplex.obj m.unop).obj m from (z.1,stdSimplex.objEquiv.symm (𝟙 m.unop)))
        refine Eq.trans ?_ H
        apply congrArg (((get f z.2).app j).app l)
        change (_,stdSimplex.objEquiv.symm (𝟙 _ ≫ a.unop)) =
          (_,stdSimplex.objEquiv.symm (a.unop ≫ 𝟙 _))
        rw [Category.id_comp,Category.comp_id]
        rfl }
  naturality := by
    intro j k b
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    let t := get f z.2
    have H : ((gamma.obj C).map b ▷ stdSimplex.obj m.unop) ≫ t.app k = t.app j ≫ (gamma.obj D).map b := t.natural b
    have E := ConcreteCategory.congr_hom (NatTrans.congr_app H m)
      (show ((gamma.obj C).obj j ⊗ stdSimplex.obj m.unop).obj m from (z.1,stdSimplex.objEquiv.symm (𝟙 m.unop)))
    exact E
def encode (g : (tensor (gamma.obj C)).obj T ⟶ gamma.obj D) :
    up.obj T ⟶ up.obj (transformations C D) where
  app n := ↾fun t => ⟨changeParameter
    (C := C) (D := D) (T := T) ⟨g.app,fun b => g.naturality b⟩
    (SSet.yonedaEquiv.symm t.down)⟩
  naturality := by
    intro n m a
    ext t : 3
    apply congrArg ULift.up
    apply Transformation.ext
    funext j
    change (_ ◁ SSet.yonedaEquiv.symm (T.map a.unop.op t.down)) ≫ g.app j =
      (_ ◁ stdSimplex.map a.unop) ≫ (_ ◁ SSet.yonedaEquiv.symm t.down) ≫ g.app j
    rw [← SSet.yonedaEquiv_symm_naturality_left,MonoidalCategory.whiskerLeft_comp]
    rfl

def strictEquiv : (up.obj T ⟶ up.obj (transformations C D)) ≃
    ((tensor (gamma.obj C)).obj T ⟶ gamma.obj D) where
  toFun := decode
  invFun := encode
  left_inv f := by
    ext n t : 4
    apply congrArg ULift.up
    apply Transformation.ext
    funext j
    ext m x : 4
    change ((get f (T.map (stdSimplex.objEquiv x.2).op t.down)).app j).app _ _ = _
    rw [get_nat]
    change ((get f t.down).app j).app m (x.1,stdSimplex.objEquiv.symm (𝟙 _ ≫ stdSimplex.objEquiv x.2)) = _
    rw [Category.id_comp,Equiv.symm_apply_apply]
    rfl
  right_inv g := by
    ext j m x : 5
    change (g.app j).app m (x.1,T.map (𝟙 m) x.2) = _
    rw [T.map_id]
    rfl

omit [C.Quasicategory] [D.Quasicategory] in
lemma strict_nat (k : U ⟶ T) : strictEquiv (up.map k ≫ f) =
    (tensor (gamma.obj C)).map k ≫ strictEquiv f := rfl

attribute [local instance] uliftCategory
def idx (J : Index n ⥤ SimplexCategoryᵒᵖ) : simplexIndex.{u}.op.obj (op n) :=
  opObjEquiv.symm
    { obj := fun i => ULift.up (J.obj i.rev).unop
      map := fun {i j} f => (J.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f)))).unop
      map_id := by
        intro i
        change (J.map (𝟙 i.rev)).unop = _
        rw [J.map_id]
        rfl
      map_comp := by
        intro i j k f g
        let a := homOfLE (Fin.rev_le_rev.mpr (leOfHom f))
        let b := homOfLE (Fin.rev_le_rev.mpr (leOfHom g))
        change (J.map (b ≫ a)).unop = _
        rw [J.map_comp]
        rfl }

lemma indices_idx (J : Index n ⥤ SimplexCategoryᵒᵖ) :
    indices (idx.{u} J) = J := by
  refine CategoryTheory.Functor.ext (fun i => congrArg J.obj (Fin.rev_rev i)) ?_
  intro i j f
  have aux (r s t u : Index n) (hr : r = t) (hs : s = u) (f : r ⟶ s) (g : t ⟶ u) :
      J.map f = eqToHom (congrArg J.obj hr) ≫ J.map g ≫ eqToHom (congrArg J.obj hs.symm) := by
    subst t u
    rw [Subsingleton.elim f g]
    simp
  exact aux _ _ _ _ (Fin.rev_rev i) (Fin.rev_rev j) (homOfLE
    (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr (leOfHom f)))) f

lemma idx_indices (q : simplexIndex.{u}.op.obj (op n)) :
    idx (indices q) = q := by
  apply opObjEquiv.injective
  let J := opObjEquiv q
  refine CategoryTheory.Functor.ext (fun i => congrArg J.obj (Fin.rev_rev i)) ?_
  intro i j f
  have aux (r s t u : Index n) (hr : r = t) (hs : s = u) (f : r ⟶ s) (g : t ⟶ u) :
      J.map f = eqToHom (congrArg J.obj hr) ≫ J.map g ≫ eqToHom (congrArg J.obj hs.symm) := by
    subst t u
    rw [Subsingleton.elim f g]
    simp
  exact aux _ _ _ _ (Fin.rev_rev i) (Fin.rev_rev j) (homOfLE
    (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr (leOfHom f)))) f

lemma idx_nat (J : Index n ⥤ SimplexCategoryᵒᵖ) (a : m ⟶ n) :
    idx.{u} (a.toOrderHom.toFunctor ⋙ J) = simplexIndex.op.map a.op (idx J) := by
  refine Eq.trans ?_ (idx_indices _)
  rw [indices_nat,indices_idx]

abbrev ptG (C : SSet.{u}) [C.Quasicategory] :=
  Coherent.nerveMap.app _ (Coherent.point C)
abbrev M (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :=
  mappingSpace (ptG C) (ptG D)

variable (R : Resolution (gamma.obj C))
def Matches (k : up.obj T ⟶ M C D) (g : R.W.obj T ⟶ gamma.obj D) : Prop :=
  ∀ {n m : SimplexCategory} (q : simplexIndex.{u}.op.obj (op n)) (p : n ⟶ ⦋1⦌) (t : T.obj (op n))
    {a b : Index n} {s : Flag n m} (h : Admissible a b s)
    (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
    (z : ((gamma.obj C).obj ((indices q).obj a)).obj (op m)),
    let L : CoherentSimplex KanComplex.{u} false n :=
      (readPanel k).app _ (q,stdSimplex.objEquiv.symm p,⟨t⟩)
    ∃ w : (L.ob a).val.obj (op m), HEq w z ∧ HEq (run (L.act a b m s h) w)
      ((g.app _).app _ (R.gen ⟨n,indices q,p,t,a,b,s,h,e,v,z,𝟙 _⟩))

lemma onGenerators {X Y : Diagram.{u}} (P : Resolution X) {g h : P.W.obj T ⟶ Y}
    (eq : ∀ {n m : SimplexCategory} (q : simplexIndex.{u}.op.obj (op n))
      (p : n ⟶ ⦋1⦌) (t : T.obj (op n)) {a b : Index n} {s : Flag n m}
      (w : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
      (z : (X.obj ((indices q).obj a)).obj (op m)),
      (g.app _).app _ (P.gen ⟨n,indices q,p,t,a,b,s,w,e,v,z,𝟙 _⟩) =
      (h.app _).app _ (P.gen ⟨n,indices q,p,t,a,b,s,w,e,v,z,𝟙 _⟩)) : g = h := by
  ext j m x : 5
  obtain ⟨⟨n,J,p,t,a,b,s,w,e,v,z,i⟩,rfl⟩ := P.surj (m := m.unop) x
  obtain ⟨q,rfl⟩ : ∃ q : simplexIndex.{u}.op.obj (op n), indices q = J :=
    ⟨idx J,indices_idx J⟩
  let r : Raw X T ((indices q).obj b) m.unop := ⟨n,indices q,p,t,a,b,s,w,e,v,z,𝟙 _⟩
  have he : (g.app _).app _ (P.gen r) = (h.app _).app _ (P.gen r) := eq q p t w e v z
  have aux (f : P.W.obj T ⟶ Y) :
      (f.app j).app m (P.gen (r.post i)) = (Y.map i).app m ((f.app _).app m (P.gen r)) := by
    rw [P.post]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality i) m) (P.gen r)
  have hh := (aux g).trans ((congrArg ((Y.map i).app m) he).trans (aux h).symm)
  simp only [r,Raw.post,Category.id_comp] at hh
  exact hh

lemma unique {k : up.obj T ⟶ M C D} {g h : R.W.obj T ⟶ gamma.obj D}
    (a : Matches R k g) (b : Matches R k h) : g = h := by
  apply onGenerators R
  intro n m q p t i j s w e v z
  obtain ⟨x,hx,xx⟩ := a q p t w e v z
  obtain ⟨y,hy,yy⟩ := b q p t w e v z
  have : x = y := eq_of_heq (hx.trans hy.symm)
  subst y
  exact eq_of_heq (xx.symm.trans yy)

lemma matches_nat {k : up.obj T ⟶ M C D} {g : R.W.obj T ⟶ gamma.obj D}
    (a : Matches R k g) (b : U ⟶ T) : Matches R (up.map b ≫ k) (R.W.map b ≫ g) := by
  intro n m q p t i j s w e v z
  have H : readPanel (up.map b ≫ k) =
      (simplexIndex.op ◁ (Δ[1] ◁ up.map b)) ≫ readPanel k := by
    unfold readPanel
    rw [Category.assoc,uncurry_natural_left,uncurry_natural_left]
  rw [H]
  obtain ⟨x,hx,xx⟩ := a q p (b.app _ t) w e v z
  refine ⟨x,hx,?_⟩
  let r : Raw (gamma.obj C) U ((indices q).obj j) m :=
    ⟨n,indices q,p,t,i,j,s,w,e,v,z,𝟙 _⟩
  change HEq _ ((g.app _).app _ (((R.W.map b).app _).app _ (R.gen r)))
  rw [← R.param]
  exact xx

lemma selected (J : Index n ⥤ SimplexCategoryᵒᵖ) (t : Transformation C D (stdSimplex.obj n))
    {a b : Index n} (d : a ⟶ b) (i j : Fin 2) (h : i ≤ j)
    (w : Param.Change.Cross (n := n) i j m) (e : i = 0) (v : j = 1)
    (z : ((gamma.obj C).obj (J.obj a)).obj (op m)) :
    ∃ x : ((Target.change J t).side a i).val.obj (op m), HEq x z ∧
      HEq (run ((Target.change J t).select d i j h w) x)
        ((t.app (J.obj b)).app _ (((gamma.obj C).map (J.map d)).app _ z,
          stdSimplex.objEquiv.symm (w e v))) := by
  subst i j
  refine ⟨z,HEq.rfl,heq_of_eq ?_⟩
  have E := ConcreteCategory.congr_hom (NatTrans.congr_app (t.natural (J.map d)) (op m))
    (show ((gamma.obj C).obj (J.obj a) ⊗ stdSimplex.obj n).obj (op m) from
      (z,stdSimplex.objEquiv.symm (w rfl rfl)))
  refine Eq.trans ?_ E.symm
  change ((gamma.obj D).map (J.map d)).app _ ((t.app (J.obj a)).app _
    (z,stdSimplex.objEquiv.symm (𝟙 m ≫ w rfl rfl))) = _
  rw [Category.id_comp]
  rfl

lemma matches_into : Matches R (f ≫ Target.into C D) (R.project.app T ≫ strictEquiv f) := by
  intro n m q p t a b s h e v z
  have H : readPanel (f ≫ Target.into C D) =
      (simplexIndex.op ◁ (Δ[1] ◁ f)) ≫ Target.panel C D := by
    change uncurry (Hom.panel (f ≫ Target.into C D)) = _
    rw [Hom.panel_pre,Target.into_eq,uncurry_natural_left,uncurry_curry]
  rw [H]
  let r : Raw (gamma.obj C) T ((indices q).obj b) m :=
    ⟨n,indices q,p,t,a,b,s,h,e,v,z,𝟙 _⟩
  obtain ⟨x,hx,xx⟩ := selected (indices q) (get f t) (Param.Change.arrow h)
    _ _ (ordered p h) (fun e _ => lastLower p h e) e v z
  refine ⟨x,hx,?_⟩
  change HEq _ (((strictEquiv f).app _).app _ (((R.project.app T).app _).app _ (R.gen r)))
  rw [R.formula r (lastLower p h e) (last_spec p h e)]
  change HEq _ (((get f (T.map (lastLower p h e).op t)).app ((indices q).obj b)).app _
    (((gamma.obj C).map ((indices q).map (Param.Change.arrow h) ≫ 𝟙 _)).app _ z,
      stdSimplex.objEquiv.symm (𝟙 m)))
  rw [get_nat,Category.comp_id]
  refine xx.trans (heq_of_eq ?_)
  symm
  change ((get f t).app _).app _ (_,stdSimplex.objEquiv.symm (𝟙 m ≫ lastLower p h e)) = _
  rw [Category.id_comp]
  rfl

def ofMatches
    (forward : ∀ {T} (k : up.obj T ⟶ M C D), ∃ g, Matches R k g)
    (backward : ∀ {T} (g : R.W.obj T ⟶ gamma.obj D), ∃! k, Matches R k g) :
    Representation C D R (ptG C) (ptG D) (Target.into C D) where
  coherent _ :=
    { toFun := fun k => (forward k).choose
      invFun := fun g => (backward g).exists.choose
      left_inv := fun k => (backward _).unique (Exists.choose_spec (ExistsUnique.exists (backward _)))
        (forward k).choose_spec
      right_inv := fun g => unique R (Exists.choose_spec (forward _)) (backward g).exists.choose_spec }
  strict _ := strictEquiv
  cohNat _ _ := unique R (Exists.choose_spec (forward _))
    (matches_nat R (Exists.choose_spec (forward _)) _)
  strNat k f := strict_nat f k
  square f := unique R (Exists.choose_spec (forward _)) (matches_into f R)
  eval _ _ _ _ _ := rfl
  action f := (forward f).choose_spec

variable {X Y : Diagram.{u}} {a b c : Index n} {s w r : Flag n m}
variable (P : Resolution X) (g : P.W.obj T ⟶ Y)

def value {j} (d : Raw X T j m) := (g.app j).app _ (P.gen d)

lemma val_rel {j} {d d' : Raw X T j m} (e : Rel X T j m d d') :
    value P g d = value P g d' :=
  congrArg ((g.app j).app _) ((P.exact_rel d d').mpr (.rel _ _ e))

lemma val_vert {j} (d : Raw X T j m) (f : l ⟶ m) :
    value P g (d.vert f) = (Y.obj j).map f.op (value P g d) := by
  unfold value
  rw [P.vert]
  exact NatTrans.naturality_apply _ _ _

lemma val_post {j k} (d : Raw X T j m) (f : j ⟶ k) :
    value P g (d.post f) = (Y.map f).app _ (value P g d) := by
  unfold value
  rw [P.post]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality f) _) _

variable (J : Index n ⥤ SimplexCategoryᵒᵖ) (p : n ⟶ ⦋1⦌) (t : T.obj (op n))
def side (X Y : Diagram.{u}) (j : SimplexCategoryᵒᵖ) : Fin 2 → SSet.{u}
  | 0 => X.obj j
  | 1 => Y.obj j

def step (h : Admissible a b s) (i j : Fin 2) (e : p.toOrderHom a = i)
    (v : p.toOrderHom b = j) :
    (side X Y (J.obj a) i).obj (op m) → (side X Y (J.obj b) j).obj (op m) :=
  match i,j with
  | 0,0 => (X.map (J.map (Param.Change.arrow h))).app _
  | 1,1 => (Y.map (J.map (Param.Change.arrow h))).app _
  | 0,1 => fun x => value P g ⟨n,J,p,t,a,b,s,h,e,v,x,𝟙 _⟩
  | 1,0 => False.elim (by have := ordered p h; rw [e,v] at this; contradiction)

lemma step_nat (h : Admissible a b s) (i j : Fin 2) (e : p.toOrderHom a = i)
    (v : p.toOrderHom b = j) (f : l ⟶ m) (d : Admissible a b (s ∘ f.toOrderHom))
    (x : (side X Y (J.obj a) i).obj (op m)) :
    step P g J p t d i j e v ((side X Y _ i).map f.op x) =
    (side X Y _ j).map f.op (step P g J p t h i j e v x) := by
  fin_cases i <;> fin_cases j
  · exact NatTrans.naturality_apply (X.map (J.map (Param.Change.arrow h))) f.op x
  · exact val_vert P g ⟨n,J,p,t,a,b,s,h,e,v,x,𝟙 _⟩ f
  · have := ordered p h
    rw [e,v] at this
    contradiction
  · exact NatTrans.naturality_apply (Y.map (J.map (Param.Change.arrow h))) f.op x

lemma crop_union (h : Admissible a b s) (d : Admissible b c w)
    (u : ∀ i, r i = s i ∪ w i) (i : Index m) :
    s i = r i ∩ Set.Icc a b ∧ w i = r i ∩ Set.Icc b c := by
  rw [u]
  constructor
  · ext x
    refine ⟨fun hx => ⟨Or.inl hx,(h.2 i).2.2 hx⟩,?_⟩
    rintro ⟨hx|hx,hb⟩
    · exact hx
    · rw [le_antisymm hb.2 ((d.2 i).2.2 hx).1]
      exact (h.2 i).2.1
  · ext x
    refine ⟨fun hx => ⟨Or.inr hx,(d.2 i).2.2 hx⟩,?_⟩
    rintro ⟨hx|hx,hb⟩
    · rw [le_antisymm ((h.2 i).2.2 hx).2 hb.1]
      exact (d.2 i).1
    · exact hx

lemma step_comp (h : Admissible a b s) (d : Admissible b c w) (l : Admissible a c r)
    (u : ∀ i, r i = s i ∪ w i) (i j k : Fin 2) (e : p.toOrderHom a = i)
    (v : p.toOrderHom b = j) (o : p.toOrderHom c = k)
    (x : (side X Y (J.obj a) i).obj (op m)) :
    step P g J p t l i k e o x =
      step P g J p t d j k v o (step P g J p t h i j e v x) := by
  have hv := ordered p h
  have ho := ordered p d
  rw [e,v] at hv
  rw [v,o] at ho
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  · change (X.map (J.map (Param.Change.arrow h ≫ Param.Change.arrow d))).app _ x = _
    rw [J.map_comp,X.map_comp]
    rfl
  · let q : Raw X T (J.obj c) m := ⟨n,J,p,t,a,c,r,l,e,o,x,𝟙 _⟩
    have hb : b ∈ r 0 := by rw [u]; exact Or.inl (h.2 0).2.1
    have H := val_rel P g (Rel.trim q b c hb (l.2 0).2.1 v o d
      (fun i => (crop_union h d u i).2))
    have he : J.map (homOfLE ((l.2 0).2.2 (l.2 0).2.1).2) = 𝟙 _ := J.map_id _
    simp only [q,he,Category.comp_id] at H
    exact H
  · let q : Raw X T (J.obj c) m := ⟨n,J,p,t,a,c,r,l,e,o,x,𝟙 _⟩
    have hb : b ∈ r 0 := by rw [u]; exact Or.inl (h.2 0).2.1
    have H := val_rel P g (Rel.trim q a b (l.2 0).1 hb e v h
      (fun i => (crop_union h d u i).1))
    have K := val_post P g (show Raw X T (J.obj b) m from ⟨n,J,p,t,a,b,s,h,e,v,x,𝟙 _⟩)
      (J.map (Param.Change.arrow d))
    simp only [Raw.post,Category.id_comp] at K
    simp only [q,Category.comp_id] at H
    have he : J.map (homOfLE ((l.2 0).2.2 (l.2 0).1).1) = 𝟙 _ := J.map_id _
    rw [he,X.map_id] at H
    exact H.trans K
  · change (Y.map (J.map (Param.Change.arrow h ≫ Param.Change.arrow d))).app _ x = _
    rw [J.map_comp,Y.map_comp]
    rfl

def action (h : Admissible a b s) (i j : Fin 2) (e : p.toOrderHom a = i)
    (v : p.toOrderHom b = j) : Family m (side X Y (J.obj a) i) (side X Y (J.obj b) j) where
  app l := ↾fun z => step P g J p t
    (s := s ∘ (stdSimplex.objEquiv z.1).toOrderHom)
    ⟨h.1.comp (stdSimplex.objEquiv z.1).toOrderHom.monotone,fun _ => h.2 _⟩ i j e v z.2
  naturality := by
    intro l k f
    ext z : 3
    exact step_nat P g J p t (s := s ∘ (stdSimplex.objEquiv z.1).toOrderHom)
      ⟨h.1.comp (stdSimplex.objEquiv z.1).toOrderHom.monotone,fun _ => h.2 _⟩ i j e v f.unop
        ⟨(h.1.comp (stdSimplex.objEquiv z.1).toOrderHom.monotone).comp f.unop.toOrderHom.monotone,
          fun _ => h.2 _⟩ z.2

variable (hx : ∀ j, (X.obj j).KanComplex) (hy : ∀ j, (Y.obj j).KanComplex)

include hx hy in
theorem sideKan (j : SimplexCategoryᵒᵖ) : ∀ i, (side X Y j i).KanComplex
  | 0 => hx j
  | 1 => hy j

lemma step_id (h : Admissible a a s) (i : Fin 2) (e : p.toOrderHom a = i)
    (x : (side X Y (J.obj a) i).obj (op m)) : step P g J p t h i i e e x = x := by
  fin_cases i
  · change (X.map (J.map (𝟙 a))).app _ x = _
    rw [J.map_id,X.map_id]
    rfl
  · change (Y.map (J.map (𝟙 a))).app _ x = _
    rw [J.map_id,Y.map_id]
    rfl

def build : CoherentSimplex KanComplex.{u} false n where
  ob a := ⟨_,sideKan hx hy (J.obj a) (p.toOrderHom a)⟩
  act _ _ _ _ h := action P g J p t h _ _ rfl rfl
  inv _ _ _ _ _ e := by contradiction
  natural _ _ _ _ _ _ _ _ := rfl
  unit _ _ _ h _ x := step_id P g J p t h _ rfl x
  comp _ _ _ _ _ _ _ h d l u x := step_comp P g J p t h d l u _ _ _ rfl rfl rfl x

lemma step_image (f : l ⟶ n) {a b : Index l} {s : Flag l m} (h : Admissible a b s)
    (i j : Fin 2) (e : (f ≫ p).toOrderHom a = i) (v : (f ≫ p).toOrderHom b = j)
    (x : (side X Y (J.obj (f.toOrderHom a)) i).obj (op m)) :
    step P g (f.toOrderHom.toFunctor ⋙ J) (f ≫ p) (T.map f.op t) h i j e v x =
    step P g J p t (admissible_image f h) i j e v x := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact val_rel P g (.image f J p t h e v x (𝟙 _))
  · have H := ordered (f ≫ p) h
    rw [e,v] at H
    contradiction
  · rfl

lemma build_nat (f : l ⟶ n) :
    build P g (f.toOrderHom.toFunctor ⋙ J) (f ≫ p) (T.map f.op t) hx hy =
      CoherentSimplex.restrict f (build P g J p t hx hy) := by
  refine Param.diagram_ext _ _ ?_ ?_
  · rfl
  intro a b m s h
  apply heq_of_eq
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro z
  exact step_image P g J p t f (s := s ∘ (stdSimplex.objEquiv z.1).toOrderHom)
    ⟨h.1.comp (stdSimplex.objEquiv z.1).toOrderHom.monotone,fun _ => h.2 _⟩ _ _ rfl rfl z.2

def spacePanel : simplexIndex.{u}.op ⊗ (Δ[1] ⊗ up.obj T) ⟶ Spaces.{u} where
  app k := ↾fun x => build P g (n := k.unop) (indices x.1)
    (stdSimplex.objEquiv x.2.1) x.2.2.down hx hy
  naturality := by
    intro k j f
    ext x
    change build P g (n := j.unop) (indices (simplexIndex.op.map f.unop.op x.1))
      (f.unop ≫ stdSimplex.objEquiv x.2.1) (T.map f.unop.op x.2.2.down) hx hy =
      CoherentSimplex.restrict f.unop (build P g (n := k.unop) (indices x.1)
        (stdSimplex.objEquiv x.2.1) x.2.2.down hx hy)
    rw [indices_nat,build_nat]

theorem fibrant (C : SSet.{u}) [C.Quasicategory] (j : SimplexCategoryᵒᵖ) :
    ((gamma.obj C).obj j).KanComplex :=
  coreKan (C := Mapping (stdSimplex.obj j.unop) C)

variable (G : R.W.obj T ⟶ gamma.obj D)
def pack : up.obj T ⟶ M C D :=
  Hom.wrap (curry (spacePanel R G (fibrant C) (fibrant D))) (by
    rw [ptG,Coherent.point_map,gammaPoint,constName]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_natural_left,name,uncurry_curry,uncurry_curry]
    rfl) (by
    rw [ptG,Coherent.point_map,gammaPoint,constName]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_natural_left,name,uncurry_curry,uncurry_curry]
    rfl)

lemma unpack : readPanel (pack R G) = spacePanel R G (fibrant C) (fibrant D) := by
  change uncurry (Hom.panel (pack R G)) = _
  unfold pack
  rw [Hom.unwrap,uncurry_curry]

lemma step_cross (h : Admissible a b s) (i j : Fin 2) (e : p.toOrderHom a = i)
    (v : p.toOrderHom b = j) (hi : i = 0) (hj : j = 1)
    (z : (X.obj (J.obj a)).obj (op m)) :
    ∃ x : (side X Y (J.obj a) i).obj (op m), HEq x z ∧
      HEq (step P g J p t h i j e v x)
        (value P g ⟨n,J,p,t,a,b,s,h,e.trans hi,v.trans hj,z,𝟙 _⟩) := by
  revert e v
  subst i j
  intro e v
  exact ⟨z,HEq.rfl,HEq.rfl⟩

lemma pack_matches : Matches R (pack R G) G := by
  intro n m q p t a b s h e v z
  rw [unpack]
  exact step_cross R G (indices q) p t h _ _ rfl rfl e v z

abbrev CS (n : SimplexCategory) := CoherentSimplex KanComplex.{u} false n

def Executes (L : CS.{u} n) (h : Admissible a b s) {A B : SSet.{u}}
    (x : A.obj (op m)) (y : B.obj (op m)) : Prop :=
  ∃ w : (L.ob a).val.obj (op m), HEq w x ∧ HEq (run (L.act a b m s h) w) y

lemma exec_unique {L : CS.{u} n} {h : Admissible a b s}
    {x : A.obj (op m)} {y z : B.obj (op m)}
    (u : Executes L h x y) (v : Executes L h x z) : y = z := by
  obtain ⟨w,e,f⟩ := u
  obtain ⟨w',e',f'⟩ := v
  have : w = w' := eq_of_heq (e.trans e'.symm)
  subst w'
  exact eq_of_heq (f.symm.trans f')

lemma exec_exists (L : CS.{u} n) (h : Admissible a b s)
    (e : (L.ob a).val = A) (v : (L.ob b).val = B)
    (x : A.obj (op m)) : ∃ y : B.obj (op m), Executes L h x y := by
  subst A B
  exact ⟨_,x,HEq.rfl,HEq.rfl⟩

lemma exec_comp {L : CS.{u} n} {h : Admissible a b s} {d : Admissible b c w}
    (l : Admissible a c r) (u : ∀ i, r i = s i ∪ w i)
    {x : A.obj (op m)} {y : B.obj (op m)} {z : T.obj (op m)}
    (e : Executes L h x y) (v : Executes L d y z) : Executes L l x z := by
  obtain ⟨x',hx,hy⟩ := e
  obtain ⟨y',hy',hz⟩ := v
  have E := eq_of_heq (hy.trans hy'.symm)
  refine ⟨x',hx,?_⟩
  rw [L.comp _ _ _ _ _ _ _ h d l u,E]
  exact hz

lemma run_nat (f : Family m A B) (d : l ⟶ m) (x : A.obj (op m)) :
    run ((stdSimplex.map d ▷ A) ≫ f) (A.map d.op x) = B.map d.op (run f x) := by
  refine Eq.trans ?_ (NatTrans.naturality_apply f d.op
    (show (stdSimplex.obj m ⊗ A).obj (op m) from (stdSimplex.objEquiv.symm (𝟙 m),x)))
  change f.app _ (stdSimplex.objEquiv.symm (𝟙 l ≫ d),_) =
    f.app _ (stdSimplex.objEquiv.symm (d ≫ 𝟙 m),_)
  rw [Category.id_comp,Category.comp_id]
  rfl

lemma exec_vert {L : CS.{u} n} {h : Admissible a b s}
    (e : (L.ob a).val = A) (v : (L.ob b).val = B)
    {x : A.obj (op m)} {y : B.obj (op m)} (u : Executes L h x y)
    (f : l ⟶ m) (d : Admissible a b (s ∘ f.toOrderHom)) :
    Executes L d (A.map f.op x) (B.map f.op y) := by
  subst A B
  obtain ⟨z,hz,hy⟩ := u
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hy
  refine ⟨_,HEq.rfl,heq_of_eq ?_⟩
  rw [L.natural _ _ _ _ h _ f d,run_nat]

variable (k : up.obj T ⟶ M C D)
def read (J : Index n ⥤ SimplexCategoryᵒᵖ) (p : n ⟶ ⦋1⦌) (t : T.obj (op n)) :
    CS.{u} n := (readPanel k).app _ (idx J,stdSimplex.objEquiv.symm p,⟨t⟩)

lemma read_nat (f : l ⟶ n) :
    read k (f.toOrderHom.toFunctor ⋙ J) (f ≫ p) (T.map f.op t) =
      CoherentSimplex.restrict f (read k J p t) := by
  unfold read
  rw [idx_nat]
  have H := NatTrans.naturality_apply (readPanel k) f.op
    (show (simplexIndex.{u}.op ⊗ (Δ[1] ⊗ up.obj T)).obj (op n) from
      (idx J,stdSimplex.objEquiv.symm p,⟨t⟩))
  exact H

lemma read_zero : read k J (n.const ⦋1⦌ 0) t =
    fromDiagram (J ⋙ gamma.obj C) (fun _ => fibrant C _) := by
  have H := (Hom.sides (x := ptG C) (y := ptG D) k).1
  replace H := congrArg (fun f => uncurry f) H
  conv at H => rhs; rw [show ptG C = gammaPoint C from Coherent.point_map C,gammaPoint,constName,uncurry_natural_left,name,uncurry_curry]
  rw [uncurry_natural_left] at H
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app H (op n))
    (show (simplexIndex.{u}.op ⊗ up.obj T).obj (op n) from (idx J,⟨t⟩))
  refine h.trans ?_
  change fromDiagram (indices (idx.{u} J) ⋙ gamma.obj C) (fun _ => fibrant C _) = _
  rw [indices_idx]

lemma read_one : read k J (n.const ⦋1⦌ 1) t =
    fromDiagram (J ⋙ gamma.obj D) (fun _ => fibrant D _) := by
  have H := (Hom.sides (x := ptG C) (y := ptG D) k).2
  replace H := congrArg (fun f => uncurry f) H
  conv at H => rhs; rw [show ptG D = gammaPoint D from Coherent.point_map D,gammaPoint,constName,uncurry_natural_left,name,uncurry_curry]
  rw [uncurry_natural_left] at H
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app H (op n))
    (show (simplexIndex.{u}.op ⊗ up.obj T).obj (op n) from (idx J,⟨t⟩))
  refine h.trans ?_
  change fromDiagram (indices (idx.{u} J) ⋙ gamma.obj D) (fun _ => fibrant D _) = _
  rw [indices_idx]

lemma read_ob (a : Index n) (i : Fin 2) (e : p.toOrderHom a = i) :
    ((read k J p t).ob a).val = ((read k J (n.const ⦋1⦌ i) t).ob a).val := by
  let f := n.const n a
  have E : f ≫ p = f ≫ n.const ⦋1⦌ i := by ext : 3; exact e
  have H := read_nat J p t k f
  rw [E,read_nat] at H
  exact congrArg (fun L : CS.{u} n => (L.ob 0).val) H.symm

lemma ob_zero (e : p.toOrderHom a = 0) :
    ((read k J p t).ob a).val = (gamma.obj C).obj (J.obj a) := by
  rw [read_ob J p t k a 0 e,read_zero]; rfl

lemma ob_one (e : p.toOrderHom a = 1) :
    ((read k J p t).ob a).val = (gamma.obj D).obj (J.obj a) := by
  rw [read_ob J p t k a 1 e,read_one]; rfl

lemma fixed_exec (L : CS.{u} n) (f : n ⟶ n) (h : Admissible a b s)
    (ha : f.toOrderHom a = a) (hb : f.toOrderHom b = b) (hs : imageFlag f s = s)
    (x : A.obj (op m)) (y : B.obj (op m)) :
    Executes (CoherentSimplex.restrict f L) h x y ↔ Executes L h x y := by
  change Executes L (admissible_image f h) x y ↔ _
  simp only [ha,hb,hs]

lemma same (h : Admissible a b s) (i : Fin 2) (e : p.toOrderHom a = i)
    (v : p.toOrderHom b = i) (x : A.obj (op m)) (y : B.obj (op m)) :
    Executes (read k J p t) h x y ↔ Executes (read k J (n.const ⦋1⦌ i) t) h x y := by
  let f : n ⟶ n := SimplexCategory.Hom.mk
    ⟨fun u => max a (min b u),fun _ _ d => max_le_max le_rfl (min_le_min le_rfl d)⟩
  have ab := ((h.2 0).2.2 (h.2 0).1).2
  have E : f ≫ p = f ≫ n.const ⦋1⦌ i := by
    ext z : 3
    exact le_antisymm ((p.toOrderHom.monotone (max_le ab (min_le_left b z))).trans v.le)
      (e.ge.trans (p.toOrderHom.monotone (le_max_left _ _)))
  have fix : ∀ j, ∀ u ∈ s j, f.toOrderHom u = u := by
    intro j u hu
    obtain ⟨l,r⟩ := (h.2 j).2.2 hu
    exact (show max a (min b u) = u by rw [min_eq_right r,max_eq_right l])
  have hs : imageFlag f s = s := by
    funext j
    exact Set.image_congr (fix j) |>.trans (Set.image_id _)
  have H := read_nat J p t k f
  rw [E,read_nat] at H
  have aux := fun L : CS.{u} n => fixed_exec L f h (fix 0 a (h.2 0).1)
    (fix 0 b (h.2 0).2.1) hs x y
  rw [← aux,← aux (read k J (n.const ⦋1⦌ i) t),H]

lemma exec_zero (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 0)
    (x : ((gamma.obj C).obj (J.obj a)).obj (op m)) :
    Executes (read k J p t) h x (((gamma.obj C).map (J.map (Param.Change.arrow h))).app _ x) := by
  rw [same J p t k h 0 e v,read_zero]
  exact ⟨x,HEq.rfl,HEq.rfl⟩

lemma exec_one (h : Admissible a b s) (e : p.toOrderHom a = 1) (v : p.toOrderHom b = 1)
    (x : ((gamma.obj D).obj (J.obj a)).obj (op m)) :
    Executes (read k J p t) h x (((gamma.obj D).map (J.map (Param.Change.arrow h))).app _ x) := by
  rw [same J p t k h 1 e v,read_one]
  exact ⟨x,HEq.rfl,HEq.rfl⟩

def output (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
    (x : ((gamma.obj C).obj (J.obj a)).obj (op m)) :=
  (exec_exists (read k J p t) h (ob_zero J p t k e) (ob_one J p t k v) x).choose

lemma output_spec (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
    (x : ((gamma.obj C).obj (J.obj a)).obj (op m)) :
    Executes (read k J p t) h x (output J p t k h e v x) :=
  (exec_exists (read k J p t) h (ob_zero J p t k e) (ob_one J p t k v) x).choose_spec

def out {j} (d : Raw (gamma.obj C) T j m) :=
  ((gamma.obj D).map d.g).app _ (output d.J d.p d.t k d.h d.e d.v d.x)

lemma out_vert {j} (d : Raw (gamma.obj C) T j m) (f : l ⟶ m) :
    out k (d.vert f) = ((gamma.obj D).obj j).map f.op (out k d) := by
  unfold out
  refine Eq.trans ?_ (NatTrans.naturality_apply ((gamma.obj D).map d.g) f.op _)
  apply congrArg (((gamma.obj D).map d.g).app _)
  exact exec_unique (output_spec _ _ _ _ _ _ _ _) (exec_vert
    (ob_zero d.J d.p d.t k d.e) (ob_one d.J d.p d.t k d.v)
    (output_spec d.J d.p d.t k d.h d.e d.v d.x) f (d.vert f).h)

lemma out_post {j j'} (d : Raw (gamma.obj C) T j m) (f : j ⟶ j') :
    out k (d.post f) = ((gamma.obj D).map f).app _ (out k d) := by
  simp only [out,Raw.post,CategoryTheory.Functor.map_comp]
  rfl

lemma crop_adm (h : Admissible a b s) {i j : Index n}
    (hi : i ∈ s 0) (hj : j ∈ s 0) (ij : i ≤ j) :
    Admissible i j (fun u => s u ∩ Set.Icc i j) :=
  ⟨fun _ _ d => fun _ hz => ⟨h.1 d hz.1,hz.2⟩,
    fun u => ⟨⟨h.1 (Fin.zero_le u) hi,le_rfl,ij⟩,⟨h.1 (Fin.zero_le u) hj,ij,le_rfl⟩,
      fun _ hx => hx.2⟩⟩

lemma out_rel {j} {q q' : Raw (gamma.obj C) T j m}
    (e : Rel (gamma.obj C) T j m q q') : out k q = out k q' := by
  cases e with
  | image f J p t h e v x i =>
    unfold out
    apply congrArg (((gamma.obj D).map i).app _)
    have H := output_spec (f.toOrderHom.toFunctor ⋙ J) (f ≫ p) (T.map f.op t) k h e v x
    rw [read_nat] at H
    exact exec_unique (h := admissible_image f h) H (output_spec J p t k _ e v x)
  | @trim _ c d hc hd ec vd w hw eq =>
    have ac := ((q.h.2 0).2.2 hc).1
    have db := ((q.h.2 0).2.2 hd).2
    have cd := ((hw.2 0).2.2 (hw.2 0).1).2
    have L := crop_adm q.h (q.h.2 0).1 hc ac
    have M' := crop_adm q.h (q.h.2 0).1 hd (ac.trans cd)
    have N := crop_adm q.h hd (q.h.2 0).2.1 db
    have u : ∀ i, q.s i ∩ Set.Icc q.a d = (q.s i ∩ Set.Icc q.a c) ∪ w i := by
      intro i
      rw [eq]
      ext x
      simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_Icc]
      grind
    have v : ∀ i, q.s i = (q.s i ∩ Set.Icc q.a d) ∪ (q.s i ∩ Set.Icc d q.b) := by
      intro i
      ext x
      have hx : x ∈ q.s i → q.a ≤ x ∧ x ≤ q.b := fun ex => (q.h.2 i).2.2 ex
      simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_Icc]
      grind
    have A' := exec_zero q.J q.p q.t k L q.e ec q.x
    have B' := output_spec q.J q.p q.t k hw ec vd
      (((gamma.obj C).map (q.J.map (Param.Change.arrow L))).app _ q.x)
    have C' := exec_one q.J q.p q.t k N vd q.v
      (output q.J q.p q.t k hw ec vd (((gamma.obj C).map (q.J.map (Param.Change.arrow L))).app _ q.x))
    have H := exec_unique (output_spec q.J q.p q.t k q.h q.e q.v q.x)
      (exec_comp q.h v (exec_comp M' u A' B') C')
    simp only [out,CategoryTheory.Functor.map_comp]
    rw [H]
    rfl

def data : Data (gamma.obj C) T (gamma.obj D) where
  val r := out k r
  rel := out_rel k
  vert := out_vert k
  post := out_post k

lemma forward : ∃ G, Matches R k G := by
  obtain ⟨g,hg,_⟩ := R.descend (data k)
  refine ⟨g,?_⟩
  intro n m q p t a b s h e v z
  let d : Raw (gamma.obj C) T ((indices q).obj b) m :=
    ⟨n,indices q,p,t,a,b,s,h,e,v,z,𝟙 _⟩
  rw [hg d]
  have H := output_spec (indices q) p t k h e v z
  unfold read at H
  rw [idx_indices] at H
  change Executes _ h z (((gamma.obj D).map (𝟙 ((indices q).obj b))).app _
    (output (indices q) p t k h e v z))
  rw [CategoryTheory.Functor.map_id]
  exact H

lemma match_exec (H : Matches R k G)
    (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
    (x : ((gamma.obj C).obj (J.obj a)).obj (op m)) :
    Executes (read k J p t) h x
      (value R G ⟨n,J,p,t,a,b,s,h,e,v,x,𝟙 _⟩) := by
  obtain ⟨q,rfl⟩ : ∃ q : simplexIndex.{u}.op.obj (op n), indices q = J :=
    ⟨idx J,indices_idx J⟩
  unfold read
  rw [idx_indices]
  exact H q p t h e v x

lemma cs_ext (L L' : CS.{u} n) (ho : L.ob = L'.ob)
    (H : ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s),
      ∃ A : SSet.{u}, (L.ob a).val = A ∧ ∀ x : A.obj (op m),
        ∃ (B : SSet.{u}) (y : B.obj (op m)), Executes L h x y ∧ Executes L' h x y) :
    L = L' := by
  cases L
  cases L'
  simp only at ho
  subst_vars
  rename_i O F _ N _ _ G _ N' _ _
  congr 1
  funext a b m s h
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro z
  let f := stdSimplex.objEquiv z.1
  have d : Admissible a b (s ∘ f.toOrderHom) :=
    ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
  obtain ⟨A,e,U⟩ := H d
  subst A
  obtain ⟨B,y,⟨x,hx,hy⟩,⟨x',hx',hy'⟩⟩ := U z.2
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hx'
  have eq : run (F a b l.unop _ d) z.2 = run (G a b l.unop _ d) z.2 :=
    eq_of_heq (hy'.trans hy.symm)
  rw [N _ _ _ _ h _ f d,N' _ _ _ _ h _ f d] at eq
  change (F a b m s h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
    (G a b m s h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at eq
  rw [Category.id_comp] at eq
  exact eq.symm

lemma two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

lemma read_unique {k' : up.obj T ⟶ M C D} (H : Matches R k G) (H' : Matches R k' G) :
    read k J p t = read k' J p t := by
  apply cs_ext
  · funext a
    apply Subtype.ext
    rcases two_cases (p.toOrderHom a) with e|e
    · exact (ob_zero J p t k e).trans (ob_zero J p t k' e).symm
    · exact (ob_one J p t k e).trans (ob_one J p t k' e).symm
  intro a b m s h
  rcases two_cases (p.toOrderHom a) with e|e
  · refine ⟨_,ob_zero J p t k e,fun x => ?_⟩
    rcases two_cases (p.toOrderHom b) with v|v
    · exact ⟨_,_,exec_zero J p t k h e v x,exec_zero J p t k' h e v x⟩
    · exact ⟨_,_,match_exec R J p t G k H h e v x,match_exec R J p t G k' H' h e v x⟩
  · have v : p.toOrderHom b = 1 := le_antisymm (Fin.le_last _) (e.ge.trans (ordered p h))
    exact ⟨_,ob_one J p t k e,fun x => ⟨_,_,exec_one J p t k h e v x,exec_one J p t k' h e v x⟩⟩

lemma backward : ∃! k, Matches R k G := by
  refine ⟨pack R G,pack_matches R G,?_⟩
  intro k H
  apply Hom.ext
  apply uncurry_injective
  change readPanel k = readPanel (pack R G)
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  have E := read_unique R (indices (n := n.unop) z.1) (stdSimplex.objEquiv z.2.1)
    z.2.2.down G k H (pack_matches R G)
  unfold read at E
  rw [idx_indices] at E
  exact E

def canonical : Representation C D R (ptG C) (ptG D) (Target.into C D) :=
  ofMatches R (fun k => forward R k) (fun g => backward R g)
end Represent

theorem representation : Expected.representation.{u} := by
  intro C D _ _ R x y hx hy
  have ex : x = Represent.ptG C := (gamma_eq hx).trans (Coherent.point_map C).symm
  have ey : y = Represent.ptG D := (gamma_eq hy).trans (Coherent.point_map D).symm
  subst x y
  exact ⟨Target.into C D,⟨Represent.canonical R⟩⟩

end GeoVolumeTwo.MotSegalFullyFaithful
