import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockFiniteDistribution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactReflection
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Calculation
open GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence
open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.Mot.ReductionCompletion
open Transport MappingUniversal Pointwise Pointwise.Comparison Family Contraction Border
set_option backward.isDefEq.respectTransparency false
variable {C : SSet.{u+1}} {n m : ℕ}

section Parametric
variable {A B J : SSet.{u+1}}

lemma cocone_comp (f : J ⟶ A) (g : A ⟶ B) (q : B ⟶ C) (c : Vertex (cocones f)) :
    (mapCocone f (g ≫ q)).app _ c =
      (mapCocone (f ≫ g) q).app _ ((mapCocone f g).app _ c) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change ((ihom Δ[1]).map ((ihom J).map (g ≫ q))).app _ c.val.2 = _
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  rfl

theorem preservesFamily [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (g : B ⟶ Mapping A C)
    (h : ∀ a : Vertex A, Relations.Preserves.{u+1,u} (g ≫ Diagram.evaluate C a)) :
    Relations.Preserves.{u+1,u} g := by
  intro J hj f c t
  obtain ⟨d,v,w⟩ := jointOfFamily 0 (f ≫ g) (hc J hj)
  have r (a : Vertex A) : IsColimit _ ((mapCocone (f ≫ g) (Diagram.evaluate C a)).app _ d) := by
    obtain ⟨b,l,k,e⟩ := w a
    exact (imageCocone_iff _ _ _).mp ⟨b,⟨l,k⟩,e⟩
  apply (imageCocone_iff _ _ _).mpr
  apply (colimitDetection _ d v r _).mpr
  intro a
  apply (imageCocone_iff _ _ _).mpr
  have z := (imageCocone_iff _ _ _).mp (h a J hj f c t)
  rw [cocone_comp] at z
  exact z

def withLeft (prod : C ⊗ C ⟶ C) (a : A ⟶ C) : C ⟶ Mapping A C :=
  curry (lift (fst A C ≫ a) (snd A C) ≫ prod)

def withRight (prod : C ⊗ C ⟶ C) (a : A ⟶ C) : C ⟶ Mapping A C :=
  curry (lift (snd A C) (fst A C ≫ a) ≫ prod)

lemma withLeft_eval (prod : C ⊗ C ⟶ C) (a : A ⟶ C) (i : Vertex A) :
    withLeft prod a ≫ Diagram.evaluate C i =
      lift (SSet.const (a.app _ i)) (𝟙 C) ≫ prod := by
  rw [← atK,withLeft,uncurry_curry,← Category.assoc,← SSet.const_comp]
  rfl

lemma withRight_eval (prod : C ⊗ C ⟶ C) (a : A ⟶ C) (i : Vertex A) :
    withRight prod a ≫ Diagram.evaluate C i =
      lift (𝟙 C) (SSet.const (a.app _ i)) ≫ prod := by
  rw [← atK,withRight,uncurry_curry,← Category.assoc,← SSet.const_comp]
  rfl

/-- Keeping the other diagram as a parameter retains its entire
simplicial action in the colimit, including the cocone transformation. -/
theorem productsInFamilies [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    {prod : C ⊗ C ⟶ C} (hs : Separate prod) (a : A ⟶ C) :
    Relations.Preserves.{u+1,u} (withLeft prod a) ∧
    Relations.Preserves.{u+1,u} (withRight prod a) := by
  constructor
  · apply preservesFamily hc
    intro i
    rw [withLeft_eval]
    exact (hs _).1
  · apply preservesFamily hc
    intro i
    rw [withRight_eval]
    exact (hs _).2

end Parametric

section Iteration
variable {A B : SSet.{u+1}}

/-- The mapping-space universal property of an arrow from z to
R(y). Its second edge in each test is obtained by applying R. -/
def UniversalAlong (R : A ⟶ B) (z : Vertex B) (y : Vertex A)
    (e : Vertex (Arr B)) : Prop :=
  ∀ x : Vertex A,
    ∃ (g : mappingSpace y x ⟶ mappingSpace z (R.app _ x))
      (t : mappingSpace y x ⟶ Tri B),
      WeakEquivalence g ∧ t ≫ edgeRestriction B 2 = SSet.const e ∧
      t ≫ edgeRestriction B 0 = forgetEndpoints _ _ ≫ act R ∧
      t ≫ edgeRestriction B 1 = g ≫ forgetEndpoints _ _

lemma alongDiagonal [C.Quasicategory] (f : A ⟶ C) (c : Vertex (cocones f)) :
    IsColimit f c ↔ UniversalAlong (diagonal A C) (Named f) c.val.1 c.val.2 :=
  isColimit_iff f c

lemma alongComp [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {R : A ⟶ B} {S : B ⟶ C} {u : Vertex A} {v : Vertex B} {w : Vertex C}
    {a : Vertex (Arr B)} {b d : Vertex (Arr C)}
    (ha : UniversalAlong R v u a) (hb : UniversalAlong S w v b)
    (z : Vertex (Tri C))
    (l : (edgeRestriction C 2).app _ z = b)
    (r : (edgeRestriction C 0).app _ z = (act S).app _ a)
    (k : (edgeRestriction C 1).app _ z = d) :
    UniversalAlong (R ≫ S) w u d := by
  intro x
  obtain ⟨g,t,hg,tl,tr,tk⟩ := ha x
  obtain ⟨f,s,hf,sl,sr,sk⟩ := hb (R.app _ x)
  obtain ⟨q,q0,q1,q2⟩ := MotCompact.Reflect.paste
    (t ≫ (ihom Δ[2]).map S) (g ≫ s) (SSet.const z)
    (by rw [postFace,tk,Category.assoc,Category.assoc,sr])
    (by rw [postFace,tl,SSet.const_comp,SSet.const_comp,r])
    (by rw [Category.assoc,sl,SSet.comp_const,SSet.const_comp,l])
  have := mappingKan u x
  have := mappingKan v (R.app _ x)
  have := mappingKan w (S.app _ (R.app _ x))
  have := mappingKan w ((R ≫ S).app _ x)
  refine ⟨g ≫ f,q,(MotKan.weakIso _).mpr
    (((MotKan.weakIso _).mp hg).comp ((MotKan.weakIso _).mp hf)),?_,?_,?_⟩
  · rw [q2,SSet.const_comp,k]
  · rw [q0,postFace,tr,actComp]
  · rw [q1,Category.assoc,sk,Category.assoc]
    rfl

end Iteration

section Fubini
variable {A B J I : SSet.{u+1}}

lemma alongIso [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {R : A ⟶ B} {u : Vertex A} {v : Vertex B} {a : Vertex (Arr B)}
    (h : UniversalAlong R v u a) (i : B ≅ C) :
    UniversalAlong (R ≫ i.hom) (i.hom.app _ v) u ((act i.hom).app _ a) := by
  intro x
  obtain ⟨g,t,w,l,r,k⟩ := h x
  have e := faithful (Change.isoCategorical i) v (R.app _ x)
  have := mappingKan u x
  have := mappingKan v (R.app _ x)
  have := mappingKan (i.hom.app _ v) (i.hom.app _ (R.app _ x))
  have := mappingKan (i.hom.app _ v) ((R ≫ i.hom).app _ x)
  refine ⟨g ≫ onMaps i.hom _ _,t ≫ (ihom Δ[2]).map i.hom,
    (MotKan.weakIso _).mpr (((MotKan.weakIso _).mp w).comp ((MotKan.weakIso _).mp e)),?_,?_,?_⟩
  · rw [postFace,l,SSet.const_comp]
  · rw [postFace,r,actComp]
  · rw [postFace,k,Category.assoc,Category.assoc]
    rfl

lemma flatten_apply (a : A ⟶ Mapping J (Mapping I C)) :
    uncurry (a ≫ ihomUncurry I J C) = (α_ I J A).hom ≫ uncurry (uncurry a) := by
  rw [uncurry_natural_left,uncurry_ihomUncurry,associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [uncurry_eq]

lemma flatten_diagonal (I J C : SSet.{u+1}) :
    (diagonal I C ≫ diagonal J (Mapping I C)) ≫ ihomUncurry I J C =
      diagonal (I ⊗ J) C := by
  apply uncurry_injective
  rw [flatten_apply,uncurry_natural_left,diagonal,diagonal,diagonal,
      uncurry_curry,uncurry_curry]
  change (α_ I J C).hom ≫ uncurry (snd J C ≫ curry (snd I C)) = _
  rw [uncurry_natural_left,uncurry_curry]
  rfl

lemma flatten_named (f : J ⟶ Mapping I C) :
    (ihomUncurry I J C).app _ (Named f) = Named (uncurry f) := by
  have h : name f ≫ ihomUncurry I J C = name (uncurry f) := by
    apply uncurry_injective
    rw [flatten_apply,name,name,uncurry_curry,uncurry_curry,uncurry_natural_left]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma vertexEquation {D : SSet.{u+1}} {a b : Vertex D}
    (e : SSet.const (X := pt) a = SSet.const b) : a = b := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit
  rwa [constVertex,constVertex] at h

lemma postEnds {a : Vertex (Arr B)} (F : B ⟶ C) (i : Fin 2) :
    (evalAt C 1 i).app _ ((act F).app _ a) = F.app _ ((evalAt B 1 i).app _ a) := by
  apply vertexEquation
  rw [← SSet.const_comp,← SSet.const_comp,ev,SSet.const_comp,SSet.const_comp]

lemma coconeEnds {f : A ⟶ C} (c : Vertex (cocones f)) :
    (src _).app _ c.val.2 = Named f ∧
      (tgt _).app _ c.val.2 = (diagonal A C).app _ c.val.1 :=
  ⟨(congrArg Prod.fst c.property).symm,(congrArg Prod.snd c.property).symm⟩

lemma evalPoint {D : SSet.{u+1}} {f : pt ⟶ D} {y : Vertex D} (h : f = SSet.const y) :
    f.app (op ⦋0⦌) PUnit.unit = y := by
  rw [h,constVertex]

lemma composeVertices [C.Quasicategory] (a b : Vertex (Arr C))
    (h : (tgt _).app _ a = (src _).app _ b) :
    ∃ z : Vertex (Tri C), (edgeRestriction C 2).app _ z = a ∧
      (edgeRestriction C 0).app _ z = b ∧
      (src C).app _ ((edgeRestriction C 1).app _ z) = (src C).app _ a ∧
      (tgt C).app _ ((edgeRestriction C 1).app _ z) = (tgt C).app _ b := by
  obtain ⟨t,l,r⟩ := Pointwise.Comparison.compose (SSet.const (X := pt) a) (SSet.const b)
    (by rw [SSet.const_comp,SSet.const_comp,h])
  refine ⟨t.app _ PUnit.unit,?_,?_,?_,?_⟩
  · exact evalPoint l
  · exact evalPoint r
  · have s := (faceEnds t).1
    rw [l,SSet.const_comp] at s
    exact evalPoint s
  · have s := (faceEnds t).2.1
    rw [r,SSet.const_comp] at s
    exact evalPoint s

/-- The inner colimit is taken in the diagram category. The triangle
records the comparison between both stages and the joint cocone. -/
theorem iterated [C.Quasicategory] {f : J ⟶ Mapping I C} {g : I ⟶ C}
    {c : Vertex (cocones f)} {d : Vertex (cocones g)}
    (hc : IsColimit f c) (hd : IsColimit g d) (e : c.val.1 = Named g) :
    ∃ b : Vertex (cocones (uncurry f)), IsColimit _ b ∧ b.val.1 = d.val.1 ∧
      ∃ z : Vertex (Tri (Mapping J (Mapping I C))),
        (edgeRestriction _ 2).app _ z = c.val.2 ∧
        (edgeRestriction _ 0).app _ z = (act (diagonal J (Mapping I C))).app _ d.val.2 ∧
        b.val.2 = (act (ihomUncurry I J C)).app _ ((edgeRestriction _ 1).app _ z) := by
  let S := diagonal J (Mapping I C)
  let P := ihomUncurry I J C
  have := exponentials.2 I C
  have := exponentials.2 J (Mapping I C)
  have := exponentials.2 (I ⊗ J) C
  obtain ⟨z,l,r,s,t⟩ := composeVertices c.val.2 ((act S).app _ d.val.2) (by
    rw [(coconeEnds c).2,e,src,postEnds]
    exact congrArg (S.app _) (coconeEnds d).1.symm)
  let a := (edgeRestriction _ 1).app _ z
  let b : Vertex (cocones (uncurry f)) := ⟨(d.val.1,(act P).app _ a),by
    apply Prod.ext
    · change Named (uncurry f) = (evalAt _ 1 0).app _ ((act P).app _ a)
      rw [postEnds]
      change _ = P.app _ ((src _).app _ ((edgeRestriction _ 1).app _ z))
      rw [s,(coconeEnds c).1]
      exact (flatten_named f).symm
    · change (diagonal _ _).app _ d.val.1 = (evalAt _ 1 1).app _ ((act P).app _ a)
      rw [postEnds]
      change _ = P.app _ ((tgt _).app _ ((edgeRestriction _ 1).app _ z))
      rw [t,tgt,postEnds]
      change _ = P.app _ (S.app _ ((tgt _).app _ d.val.2))
      rw [(coconeEnds d).2]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (flatten_diagonal I J C).symm _) _⟩
  refine ⟨b,?_,rfl,z,l,r,rfl⟩
  have h := (alongDiagonal _ c).mp hc
  rw [e] at h
  have k := alongComp ((alongDiagonal _ d).mp hd) h z l r rfl
  have w := alongIso k (ihomCurryIso I J C).symm
  change UniversalAlong ((diagonal I C ≫ S) ≫ ihomUncurry I J C)
    ((ihomUncurry I J C).app _ (Named f)) d.val.1 (act P |>.app _ a) at w
  unfold S at w
  rw [flatten_diagonal,flatten_named] at w
  exact (alongDiagonal _ b).mpr w

end Fubini

section External
variable {I J : SSet.{u+1}} (prod : C ⊗ C ⟶ C) (f : I ⟶ C) (g : J ⟶ C)

lemma withLeft_at (y : Vertex C) :
    (withLeft prod f).app _ y = Named (f ≫ lift (𝟙 C) (SSet.const y) ≫ prod) := by
  have h : SSet.const (X := pt) y ≫ withLeft prod f =
      name (f ≫ lift (𝟙 C) (SSet.const y) ≫ prod) := by
    apply uncurry_injective
    rw [uncurry_natural_left,withLeft,uncurry_curry,name,uncurry_curry]
    simp only [← Category.assoc]
    congr 1
  rw [SSet.const_comp] at h
  exact (evalPoint h.symm).symm

lemma external_eq :
    uncurry (g ≫ withLeft prod f) = (f ⊗ₘ g) ≫ prod := by
  rw [uncurry_natural_left,withLeft,uncurry_curry]
  rfl

abbrev firstStage (d : Vertex (cocones g)) :=
  (mapCocone g (withLeft prod f)).app _ d

abbrev secondStage (c : Vertex (cocones f)) (d : Vertex (cocones g)) :=
  (mapCocone f (lift (𝟙 C) (SSet.const d.val.1) ≫ prod)).app _ c

/-- Distribution for independent colimits. This also specifies the
joint transformation by a triangle in the curried diagram category. -/
theorem external_colimit [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hs : Separate prod) (hi : Small.{u} I.N) (hj : Small.{u} J.N)
    (c : Vertex (cocones f)) (d : Vertex (cocones g))
    (l : IsColimit f c) (r : IsColimit g d) :
    ∃ b : Vertex (cocones ((f ⊗ₘ g) ≫ prod)), IsColimit _ b ∧
      b.val.1 = prod.app _ (c.val.1,d.val.1) ∧
      ∃ z : Vertex (Tri (Mapping J (Mapping I C))),
        (edgeRestriction _ 2).app _ z = (firstStage prod f g d).val.2 ∧
        (edgeRestriction _ 0).app _ z = (act (diagonal J (Mapping I C))).app _
          (secondStage prod f g c d).val.2 ∧
        b.val.2 = (act (ihomUncurry I J C)).app _ ((edgeRestriction _ 1).app _ z) := by
  have u : IsColimit _ (firstStage prod f g d) :=
    (imageCocone_iff _ _ _).mp ((productsInFamilies hc hs f).1 _ hj g d r)
  have v : IsColimit _ (secondStage prod f g c d) :=
    (imageCocone_iff _ _ _).mp ((hs d.val.1).2 _ hi f c l)
  rw [← external_eq]
  obtain ⟨b,hb,hv,hz⟩ := iterated u v (withLeft_at prod f d.val.1)
  refine ⟨b,hb,hv.trans ?_,hz⟩
  change prod.app _ (c.val.1,(SSet.const (X := C) d.val.1).app _ c.val.1) = _
  rw [constVertex]

end External
section Independent
variable {J K T : SSet.{u+1}} {I : Fin m → SSet.{u+1}}

def Independent (π : ∀ b, J ⟶ I b) : Prop :=
  ∀ l, Function.Bijective (fun x : J.obj l => fun b => (π b).app l x)

lemma independentIso (π : ∀ b, J ⟶ I b) (ρ : ∀ b, K ⟶ I b)
    (h : Independent π) (k : Independent ρ) :
    ∃ i : J ≅ K, ∀ b, i.hom ≫ ρ b = π b := by
  let e (l : SimplexCategoryᵒᵖ) := (Equiv.ofBijective _ (h l)).trans
    (Equiv.ofBijective _ (k l)).symm
  have he (l) (x : J.obj l) (b) : (ρ b).app l (e l x) = (π b).app l x :=
    congrFun ((Equiv.ofBijective _ (k l)).apply_symm_apply
      ((Equiv.ofBijective _ (h l)) x)) b
  let i : J ≅ K := NatIso.ofComponents (fun l => (e l).toIso) (by
    intro l r g
    ext x
    apply (k r).1
    funext b
    change (ρ b).app r (e r (J.map g x)) = (ρ b).app r (K.map g (e l x))
    rw [he, NatTrans.naturality_apply, NatTrans.naturality_apply, he])
  exact ⟨i,fun b => by ext l x; exact he l x b⟩

def extendIndex {I : Fin (m+1) → SSet.{u+1}} (ρ : ∀ b : Fin m, K ⟶ I b.succ) :
    ∀ b, I 0 ⊗ K ⟶ I b :=
  Fin.cases (fst _ _) (fun b => snd _ _ ≫ ρ b)

lemma extendIndependent {I : Fin (m+1) → SSet.{u+1}} (ρ : ∀ b : Fin m, K ⟶ I b.succ)
    (h : Independent (I := fun b : Fin m => I b.succ) ρ) :
    Independent (I := I) (extendIndex (I := I) ρ) := by
  intro l
  constructor
  · intro x y e
    exact Prod.ext (congrFun e 0) ((h l).1 (funext fun b => congrFun e b.succ))
  · intro f
    obtain ⟨x,hx⟩ := (h l).2 (fun b => f b.succ)
    refine ⟨(f 0,x),?_⟩
    funext b
    exact Fin.cases rfl (fun j => congrFun hx j) b

lemma singletonIndependent (I : Fin 1 → SSet.{u+1}) :
    Independent (I := I) (fun b => eqToHom (congrArg I (Subsingleton.elim 0 b))) := by
  refine fun l => ⟨fun x y h => ?_,fun f => ⟨f 0,?_⟩⟩
  · exact congrFun h 0
  · funext b
    rw [Subsingleton.elim b 0]
    rfl

def foldDiagram (prod : C ⊗ C ⟶ C) :
    {r : ℕ} → (Fin (r+1) → (T ⟶ C)) → (T ⟶ C)
  | 0, f => f 0
  | _+1, f => lift (f 0) (foldDiagram prod (fun b => f b.succ)) ≫ prod

def foldVertex (prod : C ⊗ C ⟶ C) :
    {r : ℕ} → (Fin (r+1) → Vertex C) → Vertex C
  | 0, y => y 0
  | _+1, y => prod.app _ (y 0, foldVertex prod (fun b => y b.succ))

lemma foldPre (prod : C ⊗ C ⟶ C) (f : Fin (m+1) → (T ⟶ C)) (p : J ⟶ T) :
    p ≫ foldDiagram prod f = foldDiagram prod (fun b => p ≫ f b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldDiagram,foldDiagram,← Category.assoc,comp_lift,ih]

lemma foldAt (prod : C ⊗ C ⟶ C) (f : Fin (m+1) → (T ⟶ C)) (x : Vertex T) :
    (foldDiagram prod f).app _ x = foldVertex prod (fun b => (f b).app _ x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldDiagram,foldVertex,← ih (fun b => f b.succ)]
    rfl

end Independent
lemma smallTensorIndex {A B : SSet.{u+1}} (ha : Small.{u} A.N) (hb : Small.{u} B.N) :
    Small.{u} (A ⊗ B).N := by
  let idT : Change (A ⊗ B) (A ⊗ B) := ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩
  apply idT.smallN
  intro l
  have := smallLevels ha l
  have := smallLevels hb l
  change Small.{u} (A.obj l × B.obj l)
  infer_instance

lemma colimitPreIso [C.Quasicategory] {J K : SSet.{u+1}} (i : J ≅ K) (f : K ⟶ C)
    (c : Vertex (cocones f)) (h : IsColimit _ c) :
    ∃ a : Vertex (cocones (i.hom ≫ f)), IsColimit _ a ∧ a.val.1 = c.val.1 ∧
      a.val.2 = (act ((MonoidalClosed.pre i.hom).app C)).app _ c.val.2 := by
  let e : Mapping K C ≅ Mapping J C :=
    ⟨(MonoidalClosed.pre i.hom).app C,(MonoidalClosed.pre i.inv).app C,
      by rw [← NatTrans.comp_app,← pre_map,i.inv_hom_id,pre_id]; rfl,
      by rw [← NatTrans.comp_app,← pre_map,i.hom_inv_id,pre_id]; rfl⟩
  have := exponentials.2 J C
  have := exponentials.2 K C
  have v := alongIso ((alongDiagonal f c).mp h) e
  change UniversalAlong (diagonal K C ≫ (MonoidalClosed.pre i.hom).app C)
    (((MonoidalClosed.pre i.hom).app C).app _ (Named f)) _ _ at v
  rw [preDiag,namedPre] at v
  let a : Vertex (cocones (i.hom ≫ f)) := ⟨(c.val.1,(act e.hom).app _ c.val.2),by
    apply Prod.ext
    · change Named _ = (evalAt _ 1 0).app _ ((act e.hom).app _ c.val.2)
      rw [postEnds]
      exact ((congrArg (e.hom.app _) (coconeEnds c).1).trans (namedPre i.hom f)).symm
    · change (diagonal J C).app _ c.val.1 = (evalAt _ 1 1).app _ ((act e.hom).app _ c.val.2)
      rw [postEnds]
      exact ((congrArg (e.hom.app _) (coconeEnds c).2).trans (preDiagApp i.hom _)).symm⟩
  exact ⟨a,(alongDiagonal _ a).mpr v,rfl,rfl⟩

section Sheets
variable {I J D : SSet.{u+1}}

/-- Uncurried form of a simplex in a diagram category. -/
def sheet (a : Vertex (Mapping Δ[n] (Mapping J C))) : J ⊗ Δ[n] ⟶ C :=
  uncurry (unname a)

lemma sheet_named (p : J ⊗ Δ[n] ⟶ C) : sheet (Named (curry p)) = p := by
  rw [sheet,unnameNamed,uncurry_curry]

lemma sheet_injective : Function.Injective (sheet (n := n) (J := J) (C := C)) := by
  intro a b h
  simpa only [sheet,curry_uncurry,namedUnname] using congrArg (fun p => Named (curry p)) h

lemma sheet_pre (p : I ⟶ J) (a : Vertex (Mapping Δ[n] (Mapping J C))) :
    sheet (((ihom Δ[n]).map ((MonoidalClosed.pre p).app C)).app _ a) =
      (p ▷ Δ[n]) ≫ sheet a := by
  rw [sheet,← namedUnname a, namedPost,unnameNamed,uncurry_pre_app,sheet,namedUnname]

lemma sheet_post (p : C ⟶ D) (a : Vertex (Mapping Δ[n] (Mapping J C))) :
    sheet (((ihom Δ[n]).map ((ihom J).map p)).app _ a) = sheet a ≫ p := by
  rw [sheet,← namedUnname a,namedPost,unnameNamed,uncurry_natural_right,sheet,namedUnname]

lemma sheet_face (a : Vertex (Tri (Mapping J C))) (i : Fin 3) :
    sheet ((edgeRestriction _ i).app _ a) = (J ◁ SSet.stdSimplex.δ i) ≫ sheet a := by
  rw [sheet,edgeRestriction,← namedUnname a,namedPre,unnameNamed,uncurry_natural_left,
    sheet,namedUnname]
  rfl

lemma sheet_end (a : Vertex (Arr (Mapping J C))) (i : Fin 2) :
    lift (𝟙 J) (SSet.const (SSet.stdSimplex.const 1 i _)) ≫ sheet a =
      unname ((evalAt _ 1 i).app _ a) := by
  have h : (MappingCore.atEnd i pt ≫ uncurry (SSet.const (X := pt) a)) =
      SSet.const ((evalAt _ 1 i).app _ a) := by rw [end_uncurry,SSet.const_comp]
  rw [sheet,unname,unname,← h,uncurry_natural_left,uncurry_natural_left]
  rfl

lemma sheet_flat (a : Vertex (Mapping Δ[n] (Mapping J (Mapping I C)))) :
    sheet (((ihom Δ[n]).map (ihomUncurry I J C)).app _ a) =
      (α_ I J Δ[n]).hom ≫ uncurry (sheet a) := by
  rw [sheet,← namedUnname a,namedPost,unnameNamed,flatten_apply,sheet,namedUnname]

lemma sheet_diag (a : Vertex (Mapping Δ[n] C)) (J : SSet.{u+1}) :
    sheet (((ihom Δ[n]).map (diagonal J C)).app _ a) = snd J _ ≫ unname a := by
  rw [sheet,← namedUnname a,namedPost,unnameNamed,uncurry_natural_left,
    diagonal,uncurry_curry,namedUnname]
  rfl

end Sheets

section Both
variable {I J : SSet.{u+1}} (prod : C ⊗ C ⟶ C) (f : I ⟶ C) (g : J ⟶ C)
    (c : Vertex (cocones f)) (d : Vertex (cocones g))

abbrev flattenEdge (a : Vertex (Arr (Mapping J (Mapping I C)))) :=
  (act (ihomUncurry I J C)).app _ a

lemma first_flat :
    sheet (flattenEdge (firstStage prod f g d).val.2) =
      lift (fst _ Δ[1] ≫ fst I J ≫ f) ((snd I J ▷ Δ[1]) ≫ sheet d.val.2) ≫ prod := by
  change sheet (((ihom Δ[1]).map _).app _
    (((ihom Δ[1]).map ((ihom J).map (withLeft prod f))).app _ d.val.2)) = _
  rw [sheet_flat,sheet_post,uncurry_natural_left,withLeft,uncurry_curry]
  rfl

lemma second_flat :
    sheet (flattenEdge ((act (diagonal J (Mapping I C))).app _
      (secondStage prod f g c d).val.2)) =
      lift ((fst I J ▷ Δ[1]) ≫ sheet c.val.2) (SSet.const d.val.1) ≫ prod := by
  change sheet (((ihom Δ[1]).map _).app _
    (((ihom Δ[1]).map (diagonal J (Mapping I C))).app _
      (((ihom Δ[1]).map ((ihom I).map (lift (𝟙 C) (SSet.const d.val.1) ≫ prod))).app _
        c.val.2))) = _
  rw [sheet_flat,sheet_diag,uncurry_natural_left]
  change (α_ I J Δ[1]).hom ≫ (I ◁ snd J Δ[1]) ≫
      sheet (((ihom Δ[1]).map ((ihom I).map (lift (𝟙 C) (SSet.const d.val.1) ≫ prod))).app _
        c.val.2) = _
  rw [sheet_post,← Category.assoc,← Category.assoc,← Category.assoc,comp_lift,SSet.comp_const,Category.comp_id]
  rfl

def together (a : Vertex (Arr (Mapping I C))) (b : Vertex (Arr (Mapping J C))) :=
  Named (curry (lift ((fst I J ▷ Δ[1]) ≫ sheet a) ((snd I J ▷ Δ[1]) ≫ sheet b) ≫ prod))

def staircase : Vertex (Tri (Mapping (I ⊗ J) C)) :=
  Named (curry (lift ((fst I J ⊗ₘ SSet.stdSimplex.σ 0) ≫ sheet c.val.2)
    ((snd I J ⊗ₘ SSet.stdSimplex.σ 1) ≫ sheet d.val.2) ≫ prod))

lemma stair_face (i : Fin 3) :
    sheet ((edgeRestriction _ i).app _ (staircase prod f g c d)) =
      lift ((fst I J ⊗ₘ (SSet.stdSimplex.δ i ≫ SSet.stdSimplex.σ 0)) ≫ sheet c.val.2)
        ((snd I J ⊗ₘ (SSet.stdSimplex.δ i ≫ SSet.stdSimplex.σ 1)) ≫ sheet d.val.2) ≫ prod := by
  rw [sheet_face,staircase,sheet_named,← Category.assoc,comp_lift]
  rfl

lemma stair_triangle :
    Triangle (flattenEdge (firstStage prod f g d).val.2)
      (flattenEdge ((act (diagonal J (Mapping I C))).app _ (secondStage prod f g c d).val.2))
      (together prod c.val.2 d.val.2) := by
  refine ⟨staircase prod f g c d,sheet_injective ?_,sheet_injective ?_,sheet_injective ?_⟩
  · have a : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ.{u+1} 0 =
        SSet.const (SSet.stdSimplex.const 1 0 _) := by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective; decide
    have b : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ.{u+1} 1 = 𝟙 _ := by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective; decide
    rw [stair_face,first_flat,a,b]
    have k := sheet_end c.val.2 0
    rw [show (evalAt _ 1 0).app _ c.val.2 = _ from (coconeEnds c).1,unnameNamed] at k
    conv_rhs => rw [← k,← Category.assoc (fst I J),← Category.assoc (fst (I ⊗ J) Δ[1])]
    rfl
  · have a : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ.{u+1} 0 = 𝟙 _ := by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective; decide
    have b : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ.{u+1} 1 =
        SSet.const (SSet.stdSimplex.const 1 1 _) := by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective; decide
    rw [stair_face,second_flat,a,b]
    have k := sheet_end d.val.2 1
    rw [show (evalAt _ 1 1).app _ d.val.2 = _ from (coconeEnds d).2,diagonalNamed,unnameNamed] at k
    have v := congrArg (fun t => (fst (I ⊗ J) Δ[1] ≫ snd I J) ≫ t) k
    dsimp only at v
    rw [SSet.comp_const,← Category.assoc] at v
    rw [← v]
    rfl
  · have a : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ.{u+1} 0 = 𝟙 _ := by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective; decide
    have b : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ.{u+1} 1 = 𝟙 _ := by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective; decide
    rw [stair_face,together,sheet_named,a,b]
    rfl

theorem simultaneous [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hs : Separate prod) (hi : Small.{u} I.N) (hj : Small.{u} J.N)
    (l : IsColimit f c) (r : IsColimit g d) :
    UniversalAlong (diagonal (I ⊗ J) C) (Named ((f ⊗ₘ g) ≫ prod))
      (prod.app _ (c.val.1,d.val.1)) (together prod c.val.2 d.val.2) := by
  have u : IsColimit _ (firstStage prod f g d) :=
    (imageCocone_iff _ _ _).mp ((productsInFamilies hc hs f).1 _ hj g d r)
  have v : IsColimit _ (secondStage prod f g c d) :=
    (imageCocone_iff _ _ _).mp ((hs d.val.1).2 _ hi f c l)
  have := exponentials.2 I C
  have := exponentials.2 J (Mapping I C)
  have := exponentials.2 (I ⊗ J) C
  have hu := alongIso ((alongDiagonal _ _).mp u) (ihomCurryIso I J C).symm
  have hv := (alongDiagonal _ _).mp v
  let D := diagonal J (Mapping I C)
  let P := ihomUncurry I J C
  change UniversalAlong (D ≫ P) (P.app _ (Named (g ≫ withLeft prod f)))
    ((withLeft prod f).app _ d.val.1) (flattenEdge (firstStage prod f g d).val.2) at hu
  unfold P at hu
  rw [flatten_named,external_eq,withLeft_at] at hu
  obtain ⟨z,a,b,e⟩ := stair_triangle prod f g c d
  have eq : (edgeRestriction _ 0).app _ z =
      (act (D ≫ P)).app _ (secondStage prod f g c d).val.2 := by
    rw [b,act,act,CategoryTheory.Functor.map_comp]
    rfl
  have w := alongComp hv hu z a eq e
  have h : (secondStage prod f g c d).val.1 = prod.app _ (c.val.1,d.val.1) := by
    change prod.app _ (c.val.1,(SSet.const (X := C) d.val.1).app _ c.val.1) = _
    rw [constVertex]
  unfold D at w
  rw [← Category.assoc,flatten_diagonal,h] at w
  exact w

end Both

section Exact
variable {I J : SSet.{u+1}}

lemma simultaneousColimit [C.Quasicategory] (prod : C ⊗ C ⟶ C) (f : I ⟶ C) (g : J ⟶ C)
    (hc : HasSmallColimits.{u+1,u} C) (hs : Separate prod)
    (hi : Small.{u} I.N) (hj : Small.{u} J.N)
    (c : Vertex (cocones f)) (d : Vertex (cocones g))
    (l : IsColimit f c) (r : IsColimit g d) :
    ∃ a : Vertex (cocones ((f ⊗ₘ g) ≫ prod)), IsColimit _ a ∧
      a.val.1 = prod.app _ (c.val.1,d.val.1) ∧
      sheet a.val.2 = lift ((fst I J ▷ Δ[1]) ≫ sheet c.val.2)
        ((snd I J ▷ Δ[1]) ≫ sheet d.val.2) ≫ prod := by
  let e := together prod c.val.2 d.val.2
  have endpoints (i : Fin 2) :
      (evalAt _ 1 i).app _ e = Named (lift
        (fst I J ≫ unname ((evalAt _ 1 i).app _ c.val.2))
        (snd I J ≫ unname ((evalAt _ 1 i).app _ d.val.2)) ≫ prod) := by
    rw [← sheet_end,← sheet_end,← namedUnname ((evalAt _ 1 i).app _ e),← sheet_end]
    unfold e together
    rw [sheet_named,← Category.assoc,comp_lift]
    rfl
  let a : Vertex (cocones ((f ⊗ₘ g) ≫ prod)) := ⟨(prod.app _ (c.val.1,d.val.1),e),by
    apply Prod.ext
    · change Named _ = (evalAt _ 1 0).app _ e
      rw [endpoints]
      change _ = Named (lift (fst I J ≫ unname ((src _).app _ c.val.2)) (snd I J ≫ unname ((src _).app _ d.val.2)) ≫ prod)
      rw [(coconeEnds c).1,(coconeEnds d).1,unnameNamed,unnameNamed]
      rfl
    · change (diagonal _ _).app _ _ = (evalAt _ 1 1).app _ e
      rw [endpoints]
      change _ = Named (lift (fst I J ≫ unname ((tgt _).app _ c.val.2)) (snd I J ≫ unname ((tgt _).app _ d.val.2)) ≫ prod)
      rw [(coconeEnds c).2,(coconeEnds d).2,diagonalNamed,
        diagonalNamed,diagonalNamed,unnameNamed,unnameNamed,SSet.comp_const,SSet.comp_const]
      change Named (SSet.const (prod.app _ (c.val.1,d.val.1))) = _
      rw [← SSet.const_comp]
      rfl⟩
  exact ⟨a,(alongDiagonal _ a).mpr (simultaneous prod f g c d hc hs hi hj l r),rfl,
    sheet_named _⟩

end Exact
section Fold
variable [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
  (prod : C ⊗ C ⟶ C) (hs : Separate prod)
include hc hs

theorem independentFold {r : ℕ} (I : Fin (r+1) → SSet.{u+1})
    (hi : ∀ b, Small.{u} (I b).N) (G : ∀ b, I b ⟶ C)
    (d : ∀ b, Vertex (cocones (G b))) (hd : ∀ b, IsColimit _ (d b)) :
    ∃ (K : SSet.{u+1}) (π : ∀ b, K ⟶ I b),
      Independent π ∧ Small.{u} K.N ∧
      ∃ c : Vertex (cocones (foldDiagram prod (fun b => π b ≫ G b))),
        IsColimit _ c ∧ c.val.1 = foldVertex prod (fun b => (d b).val.1) ∧
        sheet c.val.2 = foldDiagram prod (fun b => (π b ▷ Δ[1]) ≫ sheet (d b).val.2) := by
  induction r with
  | zero =>
    let π : ∀ b, I 0 ⟶ I b := fun b => eqToHom (congrArg I (show (0 : Fin 1) = b from Subsingleton.elim _ _))
    refine ⟨I 0,π,singletonIndependent I,hi 0,?_⟩
    rw [foldDiagram,show π 0 = 𝟙 _ from rfl,Category.id_comp]
    refine ⟨d 0,hd 0,rfl,?_⟩
    rw [foldDiagram,show π 0 = 𝟙 _ from rfl,id_whiskerRight,Category.id_comp]
  | succ r ih =>
    obtain ⟨K,ρ,hρ,hK,c,hc',ec,sc⟩ := ih (fun b => I b.succ) (fun b => hi b.succ)
      (fun b => G b.succ) (fun b => d b.succ) (fun b => hd b.succ)
    refine ⟨I 0 ⊗ K, extendIndex (I := I) ρ,extendIndependent (I := I) ρ hρ,
      smallTensorIndex (hi 0) hK,?_⟩
    let g := foldDiagram prod (fun b => ρ b ≫ G b.succ)
    have eq : foldDiagram prod (fun b => extendIndex (I := I) ρ b ≫ G b) =
        ((G 0) ⊗ₘ g) ≫ prod := by
      rw [foldDiagram]
      change lift (fst _ _ ≫ G 0)
        (foldDiagram prod (fun b => (snd _ _ ≫ ρ b) ≫ G b.succ)) ≫ prod = _
      simp only [Category.assoc,← foldPre]
      rfl
    rw [eq]
    obtain ⟨a,ha,ea,sa⟩ := simultaneousColimit prod (G 0) g hc hs (hi 0) hK (d 0) c (hd 0) hc'
    refine ⟨a,ha,?_,?_⟩
    · rw [ea,ec,foldVertex]
    · rw [sa,sc,foldPre,foldDiagram]
      change _ = lift ((fst (I 0) K ▷ Δ[1]) ≫ sheet (d 0).val.2)
        (foldDiagram prod (fun b => ((snd (I 0) K ≫ ρ b) ▷ Δ[1]) ≫ sheet (d b.succ).val.2)) ≫ prod
      simp only [comp_whiskerRight,Category.assoc]

theorem foldedColimit {r : ℕ} (J : SSet.{u+1}) (I : Fin (r+1) → SSet.{u+1})
    (hi : ∀ b, Small.{u} (I b).N) (π : ∀ b, J ⟶ I b) (hπ : Independent π)
    (G : ∀ b, I b ⟶ C) (d : ∀ b, Vertex (cocones (G b))) (hd : ∀ b, IsColimit _ (d b)) :
    ∃ c : Vertex (cocones (foldDiagram prod (fun b => π b ≫ G b))),
      IsColimit _ c ∧ c.val.1 = foldVertex prod (fun b => (d b).val.1) ∧
        sheet c.val.2 = foldDiagram prod (fun b => (π b ▷ Δ[1]) ≫ sheet (d b).val.2) := by
  obtain ⟨K,ρ,hρ,_,c,h,e,s⟩ := independentFold hc prod hs I hi G d hd
  obtain ⟨i,hi'⟩ := independentIso π ρ hπ hρ
  have eq : i.hom ≫ foldDiagram prod (fun b => ρ b ≫ G b) =
      foldDiagram prod (fun b => π b ≫ G b) := by
    simp only [foldPre,← Category.assoc,hi']
  rw [← eq]
  obtain ⟨a,ha,ea,sa⟩ := colimitPreIso i _ c h
  refine ⟨a,ha,ea.trans e,?_⟩
  rw [sa,act,sheet_pre,s,foldPre]
  simp only [← Category.assoc,← comp_whiskerRight,hi']

end Fold

section Transfer
open GeoVolumeTwo.MotCompact GeoVolumeTwo.MotMappingCopowers
open SSet
variable {J T : SSet.{u+1}} [C.Quasicategory]

def IsEquivEdge (a : Vertex (Arr C)) : Prop :=
  Good (readSimplex (SSet.const a))

lemma preEquivEdge {x y : Vertex C} (a : Vertex (Arr C))
    (s : (src _).app _ a = x) (t : (tgt _).app _ a = y) (ha : IsEquivEdge a)
    (z : Vertex C) : Sections.PreEquiv x y z a := by
  have good (U : SSet.{u+1}) : Good ((Pointwise.flip U C 1).symm (SSet.const a)) := by
    have q := readGood (SSet.const a) ha U
    rwa [SSet.comp_const] at q
  let B := mappingSpace x z
  let A := mappingSpace y z
  have iS : forgetEndpoints x z ≫ src C = SSet.const x := (mem (𝟙 _)).1
  have iT : forgetEndpoints x z ≫ tgt C = SSet.const z := (mem (𝟙 _)).2
  have jS : forgetEndpoints y z ≫ src C = SSet.const y := (mem (𝟙 _)).1
  have jT : forgetEndpoints y z ≫ tgt C = SSet.const z := (mem (𝟙 _)).2
  obtain ⟨u,l,r⟩ := Comparison.compose (SSet.const a) (forgetEndpoints y z)
    (by rw [jS,SSet.const_comp,t])
  let p : A ⟶ B := restrictTo (u ≫ edgeRestriction _ 1)
    (by rw [(faceEnds u).1,l,SSet.const_comp,s]) (by rw [(faceEnds u).2.1,r,jT])
  obtain ⟨v,i,k,_⟩ := liftLeft (⊥ : B.Subcomplex).ι (SSet.const a) (forgetEndpoints x z)
    (Subcomplex.isInitialBot.to _) (by rw [iS,SSet.const_comp,s]) (good _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  let q : B ⟶ A := restrictTo (v ≫ edgeRestriction _ 0)
    (by rw [← (faceEnds v).2.2,i,SSet.const_comp,t]) (by rw [← (faceEnds v).2.1,k,iT])
  refine ⟨p,u,(Tests.weak _).mp (Tests.ofInverse p q ?_ ?_),l,r,rfl⟩
  · have := rimMono A
    have vl : (p ≫ v) ≫ edgeRestriction _ 2 = SSet.const a := by rw [Category.assoc,i,SSet.comp_const]
    have vk : (p ≫ v) ≫ edgeRestriction _ 1 = u ≫ edgeRestriction _ 1 := by
      rw [Category.assoc,k]; rfl
    obtain ⟨w,w₂,w₁,j⟩ := liftLeft (A ◁ ∂Δ[1].ι) (SSet.const a)
      (fst A Δ[1] ≫ u ≫ edgeRestriction _ 1) (MotKan.both (p ≫ v) u)
      (by rw [Category.assoc,(faceEnds u).1,l,SSet.const_comp,SSet.const_comp,SSet.comp_const]) (good _)
      (MotKan.both_ext (by exact vl) (by exact l))
      (MotKan.both_ext vk rfl)
    have j₀ : ι₀ ≫ w = p ≫ v := congrArg (MotKan.ins A 0 ≫ ·) j
    have j₁ : ι₁ ≫ w = u := congrArg (MotKan.ins A 1 ≫ ·) j
    refine .rel _ _ ⟨restrictTo (w ≫ edgeRestriction _ 0) ?_ ?_,mapExt ?_,mapExt ?_⟩
    · rw [← (faceEnds w).2.2,w₂,SSet.const_comp,t]
    · rw [← (faceEnds w).2.1,w₁,Category.assoc,(faceEnds u).2.1,r,jT,SSet.comp_const]
    · change ι₀ ≫ w ≫ edgeRestriction _ 0 = _
      rw [← Category.assoc,j₀]; rfl
    · change ι₁ ≫ w ≫ edgeRestriction _ 0 = _
      rw [← Category.assoc,j₁,r]; rfl
  · exact Reflect.same (q ≫ u) v (by rw [Category.assoc]; rfl) (by rw [k,Category.id_comp])
      (by rw [Category.assoc,r]; rfl) (by rw [Category.assoc,l,SSet.comp_const,i])

lemma colimitApexEdge {F : J ⟶ C} {c d : Vertex (cocones F)}
    (hc : IsColimit _ c) (hd : IsColimit _ d)
    (e : Vertex (Arr C)) (s : (src _).app _ e = c.val.1) (t : (tgt _).app _ e = d.val.1)
    (h : Triangle c.val.2 ((act (diagonal J C)).app _ e) d.val.2) :
    IsEquivEdge e := by
  obtain ⟨z,a,b,w⟩ := h
  let E := SSet.const (X := pt) e
  let V := SSet.const (X := pt) d.val.2
  have eq : fixedDiagram F = SSet.const (Named F) := (constName _ _).symm
  have vs : V ≫ atI 0 _ = SSet.const (Named F) := Reflect.barS F d pt
  obtain ⟨q,l,r⟩ := Square.glue (SSet.const z) (deg 0 V) (by
    rw [degId 0 V 1 (.inr rfl),SSet.const_comp,w])
  obtain ⟨p,pa,pb⟩ := MappingUniversal.bundle (f := fixedDiagram F) (g := diagonal J C) E q
    (by rw [← Square.left,r,eq]; exact degConst 0 V E _ 2 vs (.inl ⟨rfl,rfl⟩))
    (by rw [← Square.right,l,SSet.const_comp,b]; exact (SSet.const_comp _ _).symm)
  have ps : p ≫ src _ = SSet.const c := by
    apply over_ext (f := ends (fixedDiagram F) (diagonal J C))
    · change (p ≫ evalAt _ 1 0) ≫ MappingUniversal.base _ _ = _
      rw [← ev,pa,SSet.const_comp,SSet.const_comp]; exact congrArg SSet.const s
    · change (p ≫ evalAt _ 1 0) ≫ leg _ _ = _
      rw [← ev,pb,show evalAt _ 1 0 = src (Arr (Mapping J C)) from rfl,← Square.bottom,l,
        SSet.const_comp,a,SSet.const_comp]; rfl
  have pt' : p ≫ tgt _ = SSet.const d := by
    apply over_ext (f := ends (fixedDiagram F) (diagonal J C))
    · change (p ≫ evalAt _ 1 1) ≫ MappingUniversal.base _ _ = _
      rw [← ev,pa,SSet.const_comp,SSet.const_comp]; exact congrArg SSet.const t
    · change (p ≫ evalAt _ 1 1) ≫ leg _ _ = _
      rw [← ev,pb,show evalAt _ 1 1 = tgt (Arr (Mapping J C)) from rfl,← Square.top,r,
        degId 0 V 0 (.inl rfl),SSet.const_comp]; rfl
  have : (cocones F).Quasicategory := pathsQuasi _ _
  have g := good_map (MappingUniversal.base (fixedDiagram F) (diagonal J C))
    (goodBetween 0 (x := c) (y := d) hc hd p ps pt')
  rw [← readAct,pa] at g
  exact g

/-- A comparison square between colimits detects equivalences on the apices. -/
lemma colimitSquare {F G : J ⟶ C} (c : Vertex (cocones F)) (d : Vertex (cocones G))
    (hc : IsColimit _ c) (hd : IsColimit _ d)
    (a : Vertex (Arr (Mapping J C))) (e : Vertex (Arr C))
    (s : (src _).app _ a = Named F) (t : (tgt _).app _ a = Named G)
    (p : (src _).app _ e = c.val.1) (q : (tgt _).app _ e = d.val.1)
    (ha : IsEquivEdge a)
    (h : ∃ w, Triangle c.val.2 ((act (diagonal J C)).app _ e) w ∧ Triangle a d.val.2 w) :
    IsEquivEdge e := by
  obtain ⟨w,l,z,i,j,k⟩ := h
  have := exponentials.2 J C
  have b : UniversalAlong (𝟙 (Mapping J C)) (Named F) (Named G) a := by
    intro x
    obtain ⟨f,u,g,m,n,o⟩ := preEquivEdge a s t ha x
    exact ⟨f,u,g,m,by rw [act,CategoryTheory.Functor.map_id,Category.comp_id,n],o⟩
  have v := alongComp ((alongDiagonal _ d).mp hd) b z i
    (by rw [j,act,CategoryTheory.Functor.map_id]; rfl) k
  rw [Category.comp_id] at v
  let d' : Vertex (cocones F) := ⟨(d.val.1,w),by
    have u := faceEnds (SSet.const (X := pt) z)
    simp only [SSet.const_comp,i,j,k,s,(coconeEnds d).2] at u
    exact Prod.ext (vertexEquation u.1).symm (vertexEquation u.2.1).symm⟩
  exact colimitApexEdge hc ((alongDiagonal _ d').mpr v) e p q l

end Transfer

section ComparisonEdges
variable {J D : SSet.{u+1}} {r : ℕ}

lemma faceMap (p : C ⟶ D) (a : Vertex (Tri C)) (i : Fin 3) :
    (edgeRestriction _ i).app _ (((ihom Δ[2]).map p).app _ a) =
      (act p).app _ ((edgeRestriction _ i).app _ a) := by
  apply vertexEquation
  rw [← SSet.const_comp,← SSet.const_comp,← SSet.const_comp,postFace,SSet.const_comp,
    SSet.const_comp]

lemma Triangle.map {a b c : Vertex (Arr C)} (h : Triangle a b c) (p : C ⟶ D) :
    Triangle ((act p).app _ a) ((act p).app _ b) ((act p).app _ c) := by
  obtain ⟨z,l,r,k⟩ := h
  exact ⟨((ihom Δ[2]).map p).app _ z,by rw [faceMap,l],by rw [faceMap,r],by rw [faceMap,k]⟩

lemma Triangle.ends {a b c : Vertex (Arr C)} (h : Triangle a b c) :
    (src _).app _ c = (src _).app _ a ∧ (tgt _).app _ c = (tgt _).app _ b := by
  obtain ⟨z,l,r,k⟩ := h
  have e := faceEnds (SSet.const (X := pt) z)
  simp only [SSet.const_comp,l,r,k] at e
  exact ⟨vertexEquation e.1,vertexEquation e.2.1⟩

def foldEdge (prod : C ⊗ C ⟶ C) (e : Fin (r+1) → Vertex (Arr C)) :=
  Named (foldDiagram prod (fun b => unname (e b)))

def foldOver (prod : C ⊗ C ⟶ C) (e : Fin (r+1) → Vertex (Arr (Mapping J C))) :=
  Named (curry (foldDiagram prod (fun b => sheet (e b))))

lemma foldOver_eval (prod : C ⊗ C ⟶ C) (e : Fin (r+1) → Vertex (Arr (Mapping J C))) (x : Vertex J) :
    (act (Diagram.evaluate C x)).app _ (foldOver prod e) =
      foldEdge prod (fun b => (act (Diagram.evaluate C x)).app _ (e b)) := by
  rw [foldOver,act,namedPost,Diagram.evaluate,← atK,uncurry_curry,foldPre,foldEdge]
  congr 1

lemma foldOver_diag (prod : C ⊗ C ⟶ C) (e : Fin (r+1) → Vertex (Arr C)) (J : SSet.{u+1}) :
    foldOver prod (fun b => (act (diagonal J C)).app _ (e b)) =
      (act (diagonal J C)).app _ (foldEdge prod e) := by
  apply sheet_injective
  rw [foldOver,sheet_named,act,sheet_diag,foldEdge,unnameNamed,foldPre]
  simp only [sheet_diag]

lemma foldOver_triangle (prod : C ⊗ C ⟶ C) {a b c : Fin (r+1) → Vertex (Arr (Mapping J C))}
    (h : ∀ i, Triangle (a i) (b i) (c i)) :
    Triangle (foldOver prod a) (foldOver prod b) (foldOver prod c) := by
  unfold Triangle at h
  choose z hz using h
  refine ⟨Named (curry (foldDiagram prod (fun i => sheet (z i)))),sheet_injective ?_,
    sheet_injective ?_,sheet_injective ?_⟩
  all_goals
    rw [sheet_face,sheet_named,foldPre,foldOver,sheet_named]
    apply congrArg (foldDiagram prod)
    funext i
    rw [← sheet_face]
    simp only [(hz i).1,(hz i).2.1,(hz i).2.2]

lemma foldOver_end (prod : C ⊗ C ⟶ C) (a : Fin (r+1) → Vertex (Arr (Mapping J C))) (i : Fin 2) :
    (evalAt _ 1 i).app _ (foldOver prod a) =
      Named (foldDiagram prod (fun b => unname ((evalAt _ 1 i).app _ (a b)))) := by
  rw [← namedUnname ((evalAt _ 1 i).app _ (foldOver prod a)),← sheet_end,foldOver,sheet_named,foldPre]
  simp only [sheet_end]

def repeatProduct (prod : C ⊗ C ⟶ C) (r : ℕ) :=
  foldDiagram prod (fun _ : Fin (r+1) => 𝟙 C)

lemma foldOver_repeat (prod : C ⊗ C ⟶ C) (a : Vertex (Arr (Mapping J C))) :
    foldOver prod (fun _ : Fin (r+1) => a) =
      (act ((ihom J).map (repeatProduct prod r))).app _ a := by
  apply sheet_injective
  rw [foldOver,sheet_named,act,sheet_post,repeatProduct,foldPre]
  simp only [Category.comp_id]

end ComparisonEdges

section Squares
variable {A J : SSet.{u+1}}

/-- The two horizontal arrows are the objects of the arrow category. -/
def Commutes (a b l r : Vertex (Arr C)) : Prop :=
  ∃ w, Triangle a r w ∧ Triangle l b w

lemma readSquare (e : Vertex (Arr (Arr C))) :
    Commutes ((src _).app _ e) ((tgt _).app _ e)
      ((act (src C)).app _ e) ((act (tgt C)).app _ e) := by
  let p := SSet.const (X := pt) e
  refine ⟨(Square.tri p 0 ≫ edgeRestriction _ 1).app _ PUnit.unit,
    ⟨(Square.tri p 0).app _ PUnit.unit,evalPoint (f := Square.tri p 0 ≫ edgeRestriction C 2) ?_,evalPoint (f := Square.tri p 0 ≫ edgeRestriction C 0) ?_,rfl⟩,
    (Square.tri p 1).app _ PUnit.unit,evalPoint (f := Square.tri p 1 ≫ edgeRestriction C 2) ?_,evalPoint (f := Square.tri p 1 ≫ edgeRestriction C 0) ?_,?_⟩
  · rw [Square.bottom,SSet.const_comp]
  · rw [Square.right,SSet.const_comp]
  · rw [Square.left,SSet.const_comp]
  · rw [Square.top,SSet.const_comp]
  · rw [Square.seam]; rfl

lemma naturalSquare (η : C ⟶ Arr C) (e : Vertex (Arr C)) :
    η ≫ src C = 𝟙 C → Commutes e ((act (η ≫ tgt C)).app _ e) (η.app _ ((src _).app _ e)) (η.app _ ((tgt _).app _ e)) := by
  intro h
  have k := readSquare ((act η).app _ e)
  have comp (p : Arr C ⟶ C) :
      (act p).app _ ((act η).app _ e) = (act (η ≫ p)).app _ e := by
    rw [act,act,act,CategoryTheory.Functor.map_comp]; rfl
  rw [comp,comp,h,show act (𝟙 C) = 𝟙 _ from CategoryTheory.Functor.map_id _ _] at k
  obtain ⟨w,a,b⟩ := k
  rw [src,postEnds] at a
  rw [tgt,postEnds] at b
  exact ⟨w,b,a⟩

lemma evalSwap (x : Vertex J) (a : pt ⟶ Arr (Mapping J C)) :
    insert x pt ≫ Border.swap a = a ≫ act (Diagram.evaluate C x) := by
  apply uncurry_injective
  rw [uncurry_natural_left,Border.swap,uncurry_curry,act,uncurry_natural_right,
    Diagram.evaluate,← atK]
  rfl

lemma evalUnit {a : Vertex (Arr (Mapping J C))} (F : J ⟶ C) (η : C ⟶ Arr C)
    (w : Border.swap (SSet.const (X := pt) a) = fst _ _ ≫ F ≫ η) (x : Vertex J) :
    (act (Diagram.evaluate C x)).app _ a = η.app _ (F.app _ x) := by
  apply vertexEquation
  rw [← SSet.const_comp a (act (Diagram.evaluate C x)),← evalSwap,w,
    ← Category.assoc,show insert x pt ≫ fst J pt = SSet.const x from rfl,
    SSet.const_comp]
  rfl

lemma appComp {D : SSet.{u+1}} {a : A ⟶ C} {b : C ⟶ D} {f : A ⟶ D} (h : a ≫ b = f)
    (x : Vertex A) : b.app _ (a.app _ x) = f.app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x

lemma appComp₂ {D T : SSet.{u+1}} {a : A ⟶ C} {b : C ⟶ D} {f : A ⟶ T} {g : T ⟶ D}
    (h : a ≫ b = f ≫ g) (x : Vertex A) : b.app _ (a.app _ x) = g.app _ (f.app _ x) :=
  appComp h x

set_option maxHeartbeats 400000 in
lemma unitSquare {P : C ⟶ C} (η : C ⟶ Arr C)
    (hs : η ≫ src C = 𝟙 C) (ht : η ≫ tgt C = P) (F : J ⟶ C) (c : Vertex (cocones F)) :
    ∃ a : Vertex (Arr (Mapping J C)), (src _).app _ a = Named F ∧
      (tgt _).app _ a = ((ihom J).map P).app _ (Named F) ∧
      (∀ x : Vertex J, (act (Diagram.evaluate C x)).app _ a = η.app _ (F.app _ x)) ∧
      Commutes c.val.2 ((act ((ihom J).map P)).app _ c.val.2)
        a ((act (diagonal J C)).app _ (η.app _ c.val.1)) := by
  obtain ⟨E,l,r,d,w⟩ := MotCompact.Reflect.extendUnit (L := P) η hs ht F
  have k := naturalSquare E c.val.2 l
  simp only [r,(coconeEnds c).1,(coconeEnds c).2] at k
  have u := appComp₂ d c.val.1
  simp only [u] at k
  exact ⟨E.app _ (Named F),appComp l (Named F),
    appComp r (Named F),
    evalUnit F η (w pt),k⟩
end Squares

section Pasting
open Based.Triangle
lemma triangleComp {a b c : Vertex (Arr C)} :
    Triangle a b c ↔ Composite (SSet.const (X := pt) a) (SSet.const b) (SSet.const c) := by
  constructor
  · rintro ⟨z,l,r,k⟩
    exact ⟨SSet.const z,by rw [SSet.const_comp,l],by rw [SSet.const_comp,r],
      by rw [SSet.const_comp,k]⟩
  · rintro ⟨z,l,r,k⟩
    exact ⟨z.app _ PUnit.unit,evalPoint l,evalPoint r,evalPoint k⟩

lemma commutePaste [C.Quasicategory] {a b c p q r s l t : Vertex (Arr C)}
    (h : Commutes a b p q) (k : Commutes b c r s)
    (hl : Triangle p r l) (ht : Triangle q s t) :
    Commutes a c l t := by
  obtain ⟨u,au,pu⟩ := h
  obtain ⟨v,bv,rv⟩ := k
  have eq : (tgt _).app _ a = (src _).app _ t := by
    obtain ⟨z,i,j,_⟩ := au
    have e := (faceEnds (SSet.const (X := pt) z)).2.2
    simp only [SSet.const_comp,i,j] at e
    exact (vertexEquation e).trans ht.ends.1.symm
  obtain ⟨z,i,j,_⟩ := composeVertices a t eq
  have aw : Triangle a t ((edgeRestriction _ 1).app _ z) := ⟨z,i,j,rfl⟩
  refine ⟨_,aw,triangleComp.mpr ?_⟩
  simp only [triangleComp] at au pu bv rv hl ht aw
  exact assocL hl rv (assocR pu bv (assocL au ht aw))

end Pasting

section Reduction
variable {r : ℕ}

/-- The unit of a finite product adjunction detects product cones via their transposes. -/
def FanUnit (prod : C ⊗ C ⟶ C) (r : ℕ) : Prop :=
  ∃ u : C ⟶ Arr C, u ≫ src C = 𝟙 C ∧ u ≫ tgt C = repeatProduct prod r ∧
    ∀ (x : Vertex C) (y : Fin (r+1) → Vertex C) (p : Fin (r+1) → Vertex (Arr C)),
    (∀ b, (src _).app _ (p b) = x ∧ (tgt _).app _ (p b) = y b) →
    ∀ a, Triangle (u.app _ x) (foldEdge prod p) a →
      (FiniteFan x y p ↔ IsEquivEdge a)

lemma foldEdge_end (prod : C ⊗ C ⟶ C) (e : Fin (r+1) → Vertex (Arr C)) (i : Fin 2) :
    (evalAt _ 1 i).app _ (foldEdge prod e) =
      foldVertex prod (fun b => (evalAt _ 1 i).app _ (e b)) := by
  have ev' (a : Vertex (Arr C)) :
      (evalAt _ 1 i).app _ a = (unname a).app _ (SSet.stdSimplex.const 1 i _) := by
    apply vertexEquation
    rw [← SSet.const_comp,← end_uncurry,unname,← SSet.const_comp,← Category.assoc]
    rfl
  rw [ev',foldEdge,unnameNamed,foldAt]
  simp only [ev']

lemma foldedSquare {J : SSet.{u+1}} (prod : C ⊗ C ⟶ C)
    (a : Vertex (Arr (Mapping J C))) (p d : Fin (r+1) → Vertex (Arr (Mapping J C)))
    (e : Fin (r+1) → Vertex (Arr C))
    (h : ∀ b, Commutes a (d b) (p b) ((act (diagonal J C)).app _ (e b))) :
    Commutes ((act ((ihom J).map (repeatProduct prod r))).app _ a)
      (foldOver prod d) (foldOver prod p) ((act (diagonal J C)).app _ (foldEdge prod e)) := by
  choose w l k using h
  rw [← foldOver_repeat,← foldOver_diag]
  exact ⟨foldOver prod w,foldOver_triangle _ l,foldOver_triangle _ k⟩

lemma detectEdge [C.Quasicategory] {J : SSet.{u+1}} (a : Vertex (Arr (Mapping J C)))
    (h : ∀ x : Vertex J, IsEquivEdge ((act (Diagram.evaluate C x)).app _ a)) :
    IsEquivEdge a := by
  apply Pointwise.detect
  intro x
  change Good ((Diagram.evaluate C x).app _ (readSimplex (SSet.const a)))
  rw [← readAct,SSet.const_comp]
  exact h x

set_option maxHeartbeats 500000 in
lemma foldCompare [C.Quasicategory] (prod : C ⊗ C ⟶ C) (hu : FanUnit prod r)
    {J : SSet.{u+1}} (F : J ⟶ C) (B : Fin (r+1) → (J ⟶ C))
    (c : Vertex (cocones F)) (hc : IsColimit _ c)
    (d : Vertex (cocones (foldDiagram prod B))) (hd : IsColimit _ d)
    (y : Fin (r+1) → Vertex C) (dy : d.val.1 = foldVertex prod y)
    (η : Fin (r+1) → Vertex (Arr (Mapping J C)))
    (hη : ∀ b, (src _).app _ (η b) = Named F ∧ (tgt _).app _ (η b) = Named (B b))
    (hf : ∀ x : Vertex J, FiniteFan (F.app _ x) (fun b => (B b).app _ x)
      (fun b => (act (Diagram.evaluate C x)).app _ (η b)))
    (e : Fin (r+1) → Vertex (Arr C))
    (he : ∀ b, (src _).app _ (e b) = c.val.1 ∧ (tgt _).app _ (e b) = y b)
    (hw : Commutes ((act ((ihom J).map (repeatProduct prod r))).app _ c.val.2)
        d.val.2 (foldOver prod η) ((act (diagonal J C)).app _ (foldEdge prod e))) :
    FiniteFan c.val.1 y e := by
  obtain ⟨u,us,ut,hu⟩ := hu
  have := exponentials.2 J C
  obtain ⟨a,sa,ta,ax,ua⟩ := unitSquare u us ut F c
  have eq : (tgt _).app _ a = (src _).app _ (foldOver prod η) := by
    rw [ta,namedPost,src,foldOver_end,repeatProduct,foldPre]
    simp only [show ∀ b, (evalAt _ 1 0).app _ (η b) = Named F from fun b => (hη b).1,
      unnameNamed,Category.comp_id]
  have eq' : (tgt _).app _ (u.app _ c.val.1) = (src _).app _ (foldEdge prod e) := by
    have t : (tgt _).app _ (u.app _ c.val.1) = (repeatProduct prod r).app _ c.val.1 :=
      appComp ut c.val.1
    rw [t,src,foldEdge_end,repeatProduct,foldAt]
    simp only [show ∀ b, (evalAt _ 1 0).app _ (e b) = c.val.1 from fun b => (he b).1]
    rfl
  obtain ⟨v,i,j,s,t⟩ := composeVertices a (foldOver prod η) eq
  obtain ⟨w,l,k,p,q⟩ := composeVertices (u.app _ c.val.1) (foldEdge prod e) eq'
  have left : Triangle a (foldOver prod η) ((edgeRestriction _ 1).app _ v) := ⟨v,i,j,rfl⟩
  have right : Triangle (u.app _ c.val.1) (foldEdge prod e) ((edgeRestriction _ 1).app _ w) :=
    ⟨w,l,k,rfl⟩
  apply (hu _ y e he _ right).mpr
  refine colimitSquare c d hc hd _ _ (s.trans sa) ?_ ?_ ?_ ?_ (commutePaste ua hw left (right.map (diagonal J C)))
  · rw [t,tgt,foldOver_end]
    simp only [show ∀ b, (evalAt _ 1 1).app _ (η b) = Named (B b) from fun b => (hη b).2,
      unnameNamed]
  · exact p.trans (appComp us c.val.1)
  · rw [q,tgt,foldEdge_end,dy]
    simp only [show ∀ b, (evalAt _ 1 1).app _ (e b) = y b from fun b => (he b).2]
  · apply detectEdge
    intro x
    have hx := left.map (Diagram.evaluate C x)
    rw [ax,foldOver_eval] at hx
    refine (hu _ _ _ ?_ _ hx).mp (hf x)
    intro b
    constructor
    · rw [src,postEnds,show (evalAt _ 1 0).app _ (η b) = Named F from (hη b).1,evalNamed]
    · rw [tgt,postEnds,show (evalAt _ 1 1).app _ (η b) = Named (B b) from (hη b).2,evalNamed]

theorem distributionOfFanUnit
    (h : ∀ {C : SSet.{u+1}} [C.Quasicategory] (prod : C ⊗ C ⟶ C),
      Adj (lift (𝟙 C) (𝟙 C)) prod → ∀ r, FanUnit prod r) :
    Expected.finiteDistribution.{u} := by
  intro C hC hc prod hp hs m hm
  cases m with
  | zero => omega
  | succ r =>
    intro J _ I _ hi π hπ F G c d hF hG η hη hf e he hw
    obtain ⟨a,ha,ea,sa⟩ := foldedColimit hc prod hs J I hi π hπ G d hG
    apply foldCompare prod (h prod hp r) F (fun b => π b ≫ G b) c hF a ha
      (fun b => (d b).val.1) ea η hη hf e he
    have eq : a.val.2 = foldOver prod (fun b => (act ((MonoidalClosed.pre (π b)).app C)).app _
        (d b).val.2) := by
      apply sheet_injective
      rw [sa,foldOver,sheet_named]
      simp only [act,sheet_pre]
    rw [eq]
    exact foldedSquare prod c.val.2 η _ e hw

end Reduction

section Transpose
open Based.Triangle GeoVolumeTwo.MotCompact
variable {A D : SSet.{u+1}} {L : A ⟶ C} {R : C ⟶ A}

def UniversalInto (L : A ⟶ C) (x : Vertex A) (y : Vertex C) (a : Vertex (Arr C)) : Prop :=
  ∀ z : Vertex A, ∃ p : mappingSpace z x ⟶ mappingSpace (L.app _ z) y,
    Composite (forgetEndpoints _ _ ≫ act L) (SSet.const a) (p ≫ forgetEndpoints _ _) ∧
    WeakEquivalence p

lemma intoIff [A.Quasicategory] [C.Quasicategory] (L : A ⟶ C) (y : Vertex C)
    (c : Vertex (paths L (SSet.const y))) :
    UniversalInto L c.val.1 y c.val.2 ↔ Terminal c := by
  constructor
  · intro h
    apply terminalOfComparison y L c
    intro z
    obtain ⟨p,⟨t,l,r,k⟩,w⟩ := h z
    unfold inc fiberAt
    rw [constVertex]
    exact ⟨p,t,w,r,l,k⟩
  · intro h z
    have m := MappingUniversal.lim y L z c h
    unfold inc fiberAt at m
    rw [constVertex] at m
    obtain ⟨p,t,w,r,l,k⟩ := m
    exact ⟨p,⟨t,l,r,k⟩,w⟩

lemma stillConst (x : Vertex C) (T : SSet.{u+1}) :
    still (SSet.const (X := T) x) = SSet.const (frozen Δ[1] x) := by
  apply uncurry_injective
  rw [still,uncurry_curry,SSet.comp_const,frozenEq]

lemma frozenEnds (x : Vertex C) (i : Fin 2) :
    (evalAt _ 1 i).app _ (frozen Δ[1] x) = x := by
  apply vertexEquation
  rw [← SSet.const_comp,← stillConst,stillEnd]

lemma identityInto (x : Vertex C) : UniversalInto (𝟙 C) x x (frozen Δ[1] x) := by
  intro z
  refine ⟨𝟙 _,?_,(Tests.weak _).mp (Tests.ofInverse _ (𝟙 _)
    (by rw [Category.id_comp]; exact .refl _) (by rw [Category.id_comp]; exact .refl _))⟩
  rw [act,CategoryTheory.Functor.map_id,Category.comp_id,← stillConst]
  exact (Based.Triangle.identity z x).2

lemma intoGood [C.Quasicategory] {x y : Vertex C} {a : Vertex (Arr C)}
    (s : (src _).app _ a = x) (t : (tgt _).app _ a = y) :
    UniversalInto (𝟙 C) x y a ↔ IsEquivEdge a := by
  let f := 𝟙 C
  let g : C ⟶ C := SSet.const y
  let c : Vertex (paths f g) := ⟨(x,a),Prod.ext s.symm ((constVertex y x).trans t.symm)⟩
  let d : Vertex (paths f g) := ⟨(y,frozen Δ[1] y),Prod.ext (frozenEnds y 0).symm
    ((constVertex y y).trans (frozenEnds y 1).symm)⟩
  have hd : Terminal d := (intoIff f y d).mp (identityInto y)
  let v := SSet.const (X := pt) a
  let z := deg 1 v
  obtain ⟨q,l,r⟩ := Square.glue z z rfl
  have vt : v ≫ atI 1 C = SSet.const y := by rw [SSet.const_comp]; exact congrArg SSet.const t
  obtain ⟨e,ea,eb⟩ := MappingUniversal.bundle (f := f) (g := g) v q
    (by rw [← Square.left,r,degId 1 v 2 (.inr rfl),act,show f = 𝟙 C from rfl,
      CategoryTheory.Functor.map_id,Category.comp_id])
    (by rw [← Square.right,l]; exact degConst 1 v v _ 0 vt (.inr ⟨rfl,rfl⟩))
  have es : e ≫ src _ = SSet.const c := by
    apply over_ext (f := ends f g)
    · change (e ≫ evalAt _ 1 0) ≫ MappingUniversal.base f g = _
      rw [← ev,ea,SSet.const_comp,SSet.const_comp]; exact congrArg SSet.const s
    · change (e ≫ evalAt _ 1 0) ≫ leg f g = _
      rw [← ev,eb,show evalAt _ 1 0 = src (Arr C) from rfl,← Square.bottom,l,
        degId 1 v 2 (.inr rfl),SSet.const_comp]; rfl
  have et : e ≫ tgt _ = SSet.const d := by
    apply over_ext (f := ends f g)
    · change (e ≫ evalAt _ 1 1) ≫ MappingUniversal.base f g = _
      rw [← ev,ea,SSet.const_comp,SSet.const_comp]; exact congrArg SSet.const t
    · change (e ≫ evalAt _ 1 1) ≫ leg f g = _
      rw [← ev,eb,show evalAt _ 1 1 = tgt (Arr C) from rfl,← Square.top,r,
        degOther 1 v 0 (.inr ⟨rfl,rfl⟩),vt,SSet.const_comp]
      exact stillConst y _
  have : (paths f g).Quasicategory := pathsQuasi _ _
  change UniversalInto f c.val.1 y c.val.2 ↔ _
  rw [intoIff f y c]
  constructor
  · intro h
    have k := good_map (MappingUniversal.base f g) (goodBetween 1 (x := d) (y := c) hd h e et es)
    rw [← readAct,ea] at k
    exact k
  · intro h
    apply moveTerminal e es et _ hd
    apply pathsGood
    change Good ((MappingUniversal.base f g).app _ (readSimplex e))
    rw [← readAct,ea]
    exact h

def UnitFor (L : A ⟶ C) (R : C ⟶ A) (η : A ⟶ Arr A) : Prop :=
  η ≫ src _ = 𝟙 _ ∧ η ≫ tgt _ = L ≫ R ∧
    ∀ x : Vertex A, UniversalAlong R x (L.app _ x) (η.app _ x)

lemma unitOfAdj [A.Quasicategory] [C.Quasicategory] (h : Adj L R) :
    ∃ η, UnitFor L R η := by
  obtain ⟨η,s,t,w⟩ := h
  refine ⟨η,s,t,fun x y => ?_⟩
  obtain ⟨c,u,v,i⟩ := w x
  have a := MappingUniversal.col x R y c i
  unfold inc fiberAt foot bar at a
  rw [constVertex,u,v] at a
  exact a

lemma transposeComp [A.Quasicategory] {η : A ⟶ Arr A} (h : UnitFor L R η)
    {x z : Vertex A} {y : Vertex C} {a : Vertex (Arr C)} {b : Vertex (Arr A)}
    (t : Triangle (η.app _ x) ((act R).app _ a) b)
    {p : mappingSpace z x ⟶ mappingSpace (L.app _ z) y}
    {q : mappingSpace (L.app _ z) y ⟶ mappingSpace z (R.app _ y)}
    (hp : Composite (forgetEndpoints _ _ ≫ act L) (SSet.const a) (p ≫ forgetEndpoints _ _))
    (hq : Composite (SSet.const (η.app _ z)) (forgetEndpoints _ _ ≫ act R) (q ≫ forgetEndpoints _ _)) :
    Composite (forgetEndpoints z x) (SSet.const b) ((p ≫ q) ≫ forgetEndpoints _ _) := by
  obtain ⟨d,f,g⟩ := natural η h.1 h.2.1 (𝟙 (mappingSpace z x))
  simp only [Category.id_comp,act,CategoryTheory.Functor.map_id,Category.comp_id] at f g
  have v := hp.post R
  rw [actComp,SSet.const_comp] at v
  have w := hq.pre p
  rw [SSet.comp_const,← Category.assoc,← Category.assoc p q] at w
  have u := (triangleComp.mp t).pre (toUnit (mappingSpace z x))
  rw [SSet.comp_const,SSet.comp_const,SSet.comp_const] at u
  exact assocR f u (assocL g v w)

lemma transposeIff [A.Quasicategory] [C.Quasicategory] {η : A ⟶ Arr A} (h : UnitFor L R η)
    {x : Vertex A} {y : Vertex C} {a : Vertex (Arr C)} {b : Vertex (Arr A)}
    (s : (src _).app _ a = L.app _ x) (e : (tgt _).app _ a = y)
    (t : Triangle (η.app _ x) ((act R).app _ a) b) :
    UniversalInto L x y a ↔ IsEquivEdge b := by
  have sb := t.ends.1.trans (appComp h.1 x)
  have tb : (tgt _).app _ b = R.app _ y := by
    rw [t.ends.2,tgt,postEnds]; exact congrArg (R.app _) e
  rw [← intoGood (x := x) sb tb]
  constructor
  · intro m z
    obtain ⟨p,hp,wp⟩ := m z
    obtain ⟨q,v,wq,i,j,k⟩ := h.2.2 z y
    refine ⟨p ≫ q,?_,(Tests.weak _).mp ((Tests.cancelLeft _ _ ((Tests.weak _).mpr wp)).mpr
      ((Tests.weak _).mpr wq))⟩
    rw [act,CategoryTheory.Functor.map_id,Category.comp_id]
    exact transposeComp h t hp ⟨v,i,j,k⟩
  · intro m z
    obtain ⟨u,hu,wu⟩ := m z
    rw [act,CategoryTheory.Functor.map_id,Category.comp_id] at hu
    obtain ⟨q,v,wq,i,j,k⟩ := h.2.2 z y
    have l := mem (𝟙 (mappingSpace z x))
    rw [Category.id_comp] at l
    obtain ⟨d,dl,dr⟩ := Comparison.compose (forgetEndpoints z x ≫ act L) (SSet.const a)
      (by rw [tgt,ev,show forgetEndpoints z x ≫ evalAt A 1 1 = _ from l.2,
        SSet.const_comp,SSet.const_comp,s])
    let p : mappingSpace z x ⟶ mappingSpace (L.app _ z) y :=
      restrictTo (d ≫ edgeRestriction _ 1)
        (by rw [(faceEnds d).1,dl,src,ev,show forgetEndpoints z x ≫ evalAt A 1 0 = _ from l.1,SSet.const_comp])
        (by rw [(faceEnds d).2.1,dr,SSet.const_comp,e])
    have hp : Composite (forgetEndpoints z x ≫ act L) (SSet.const a) (p ≫ forgetEndpoints _ _) :=
      ⟨d,dl,dr,rfl⟩
    exact ⟨p,hp,(Tests.weak _).mp ((Tests.cancelRight _ _ ((Tests.weak _).mpr wq)).mp
      ((Tests.weak _).mpr (Reflect.weakRelated
        (sameComp (transposeComp h t hp ⟨v,i,j,k⟩) hu) wu)))⟩

end Transpose

section BuildAdj
open Based.Triangle
variable {A B D : SSet.{u+1}}

lemma adjOfUnit [A.Quasicategory] [B.Quasicategory] {L : A ⟶ B} {R : B ⟶ A} {e : A ⟶ Arr A}
    (h : UnitFor L R e) : Adj L R := by
  refine ⟨e,h.1,h.2.1,fun x => ?_⟩
  let c : Vertex (paths (SSet.const x) R) :=
    ⟨(L.app _ x,e.app _ x),Prod.ext ((constVertex x _).trans (appComp h.1 x).symm)
      (appComp h.2.1 x).symm⟩
  refine ⟨c,rfl,rfl,initialOfComparison x R c ?_⟩
  intro y
  unfold inc fiberAt
  rw [constVertex]
  exact h.2.2 x y

lemma isoAdj [A.Quasicategory] [B.Quasicategory] (i : A ≅ B) : Adj i.hom i.inv := by
  apply adjOfUnit (e := still (𝟙 A))
  refine ⟨stillEnd _ 0,by rw [i.hom_inv_id]; exact stillEnd _ 1,fun x y => ?_⟩
  have w := faithful (Change.isoCategorical i.symm) (i.hom.app _ x) y
  have t := onMaps_eq i.inv (i.hom.app _ x) y
  have h : i.inv.app _ (i.hom.app _ x) = x := appComp i.hom_inv_id x
  have aux (z : Vertex A) (p : mappingSpace (i.hom.app _ x) y ⟶ mappingSpace z (i.inv.app _ y))
      (hp : WeakEquivalence p) (e : p ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act i.inv)
      (k : z = x) : ∃ (g : mappingSpace (i.hom.app _ x) y ⟶ mappingSpace x (i.inv.app _ y))
        (a : mappingSpace (i.hom.app _ x) y ⟶ Tri A), WeakEquivalence g ∧
        a ≫ edgeRestriction _ 2 = SSet.const ((still (𝟙 A)).app _ x) ∧
        a ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act i.inv ∧
        a ≫ edgeRestriction _ 1 = g ≫ forgetEndpoints _ _ := by
    subst z
    have v := (Based.Triangle.identity x (i.inv.app _ y)).1.pre p
    rw [stillPre,SSet.comp_const,stillConst,e,Category.id_comp] at v
    obtain ⟨a,l,r,b⟩ := v
    exact ⟨p,a,hp,by rw [stillVertex]; exact l,r,b⟩
  exact aux _ _ w t h

lemma composeAdj [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A} {M : B ⟶ C} {S : C ⟶ B}
    (h : Adj L R) (k : Adj M S) : Adj (L ≫ M) (S ≫ R) := by
  obtain ⟨u,us,ut,hu⟩ := unitOfAdj h
  obtain ⟨v,vs,vt,hv⟩ := unitOfAdj k
  obtain ⟨z,l,r⟩ := Comparison.compose u ((L ≫ v) ≫ act R)
    (by rw [ut,src,ev,Category.assoc L,show v ≫ evalAt _ 1 0 = _ from vs,Category.comp_id])
  apply adjOfUnit (e := z ≫ edgeRestriction _ 1)
  refine ⟨by rw [(faceEnds z).1,l,us],?_,fun x => ?_⟩
  · rw [(faceEnds z).2.1,r,tgt,ev,Category.assoc L,show v ≫ evalAt _ 1 1 = _ from vt]
    simp only [Category.assoc]
  · exact alongComp (hv (L.app _ x)) (hu x) (z.app _ x)
      (appComp l x) (appComp r x) rfl
end BuildAdj

section Pairs
open Based.Strict
variable {A B D E T : SSet.{u+1}}

def PresentsPair (f : E ⟶ A) (g : E ⟶ B) : Prop :=
  (∀ {T : SSet.{u+1}} {p q : T ⟶ E}, p ≫ f = q ≫ f → p ≫ g = q ≫ g → p = q) ∧
  ∀ {T : SSet.{u+1}} (a : T ⟶ A) (b : T ⟶ B), ∃ e : T ⟶ E, e ≫ f = a ∧ e ≫ g = b

lemma pairArrows {f : E ⟶ A} {g : E ⟶ B} (h : PresentsPair f g) :
    PresentsPair (act f) (act g) := by
  constructor
  · intro T p q l r
    apply uncurry_injective
    exact h.1 (by rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry l)
      (by rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry r)
  · intro T a b
    obtain ⟨e,l,r⟩ := h.2 (uncurry a) (uncurry b)
    exact ⟨curry e,uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,l]),
      uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,r])⟩

lemma pairInitial {f : E ⟶ A} {g : E ⟶ B} (h : PresentsPair f g)
    (x : Vertex E) (l : Initial (f.app _ x)) (r : Initial (g.app _ x)) : Initial x := by
  intro y n a
  let v := a ≫ forgetEndpoints x y
  have run {U : SSet.{u+1}} (p : E ⟶ U) (k : Initial (p.app _ x)) :=
    extendFixed (k (p.app _ y)) (v ≫ act p)
      (by rw [src,ev,show v ≫ evalAt _ 1 0 = _ from (mem a).1,SSet.const_comp])
      (by rw [tgt,ev,show v ≫ evalAt _ 1 1 = _ from (mem a).2,SSet.const_comp])
  obtain ⟨b,s,t,i⟩ := run f l
  obtain ⟨c,u,w,j⟩ := run g r
  obtain ⟨d,p,q⟩ := (pairArrows h).2 b c
  refine ⟨restrictTo d (h.1 ?_ ?_) (h.1 ?_ ?_),mapExt ((pairArrows h).1 ?_ ?_)⟩
  · rw [src,← ev,p,SSet.const_comp]; exact s
  · rw [src,← ev,q,SSet.const_comp]; exact u
  · rw [tgt,← ev,p,SSet.const_comp]; exact t
  · rw [tgt,← ev,q,SSet.const_comp]; exact w
  · change (∂Δ[n].ι ≫ d) ≫ act f = _
    rw [Category.assoc,p,i]
  · change (∂Δ[n].ι ≫ d) ≫ act g = _
    rw [Category.assoc,q,j]

lemma tensorPair (A B : SSet.{u+1}) : PresentsPair (fst A B) (snd A B) :=
  ⟨fun {_ _ _} => CartesianMonoidalCategory.hom_ext _ _,
   fun {_} a b => ⟨lift a b,lift_fst _ _,lift_snd _ _⟩⟩

variable (R : A ⟶ C) (S : B ⟶ D) (x : Vertex C) (y : Vertex D)
abbrev pairFst : paths (SSet.const (x,y)) (R ⊗ₘ S) ⟶ paths (SSet.const x) R :=
  mapPaths (fst _ _) (fst _ _) (by rw [SSet.comp_const,SSet.const_comp]; rfl) (by rfl)
abbrev pairSnd : paths (SSet.const (x,y)) (R ⊗ₘ S) ⟶ paths (SSet.const y) S :=
  mapPaths (snd _ _) (snd _ _) (by rw [SSet.comp_const,SSet.const_comp]; rfl) (by rfl)

lemma pairPaths : PresentsPair (pairFst R S x y) (pairSnd R S x y) := by
  constructor
  · intro T a b l r
    apply over_ext
    · exact (tensorPair A B).1 (congrArg (· ≫ first _ _) l) (congrArg (· ≫ first _ _) r)
    · exact (pairArrows (tensorPair C D)).1 (congrArg (· ≫ second _ _) l) (congrArg (· ≫ second _ _) r)
  · intro T a b
    let v := lift (a ≫ first _ _) (b ≫ first _ _)
    let w := joinArr (a ≫ second _ _) (b ≫ second _ _)
    have ws : w ≫ src _ = v ≫ SSet.const (x,y) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [src,← ev,join_fst,SSet.comp_const,SSet.const_comp]
        exact (endsOf a).1.trans (SSet.comp_const _ _)
      · rw [src,← ev,join_snd,SSet.comp_const,SSet.const_comp]
        exact (endsOf b).1.trans (SSet.comp_const _ _)
    have wt : w ≫ tgt _ = v ≫ (R ⊗ₘ S) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [tgt,← ev,join_fst]; exact (endsOf a).2
      · rw [tgt,← ev,join_snd]; exact (endsOf b).2
    exact ⟨MappingUniversal.pack v w ws wt,over_ext rfl (join_fst _ _),over_ext rfl (join_snd _ _)⟩

end Pairs

section TensorAdj
open Based.Strict
variable {A B D : SSet.{u+1}}
lemma tensorAdj {L : C ⟶ A} {R : A ⟶ C} {M : D ⟶ B} {S : B ⟶ D}
    (h : Adj L R) (k : Adj M S) : Adj (L ⊗ₘ M) (R ⊗ₘ S) := by
  obtain ⟨u,us,ut,hu⟩ := h
  obtain ⟨v,vs,vt,hv⟩ := k
  let w := joinArr (fst C D ≫ u) (snd C D ≫ v)
  have ws : w ≫ src _ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [src,← ev,join_fst,Category.assoc,show u ≫ evalAt C 1 0 = _ from us,
        Category.comp_id,Category.id_comp]
    · rw [src,← ev,join_snd,Category.assoc,show v ≫ evalAt D 1 0 = _ from vs,
        Category.comp_id,Category.id_comp]
  have wt : w ≫ tgt _ = (L ⊗ₘ M) ≫ (R ⊗ₘ S) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [tgt,← ev,join_fst,Category.assoc,show u ≫ evalAt C 1 1 = _ from ut]; rfl
    · rw [tgt,← ev,join_snd,Category.assoc,show v ≫ evalAt D 1 1 = _ from vt]; rfl
  refine ⟨w,ws,wt,?_⟩
  rintro ⟨x,y⟩
  let c : Vertex (paths (SSet.const (x,y)) (R ⊗ₘ S)) :=
    ⟨((L ⊗ₘ M).app _ (x,y),w.app _ (x,y)),Prod.ext
      ((constVertex (C := C ⊗ D) (A := A ⊗ B) (x,y) ((L ⊗ₘ M).app _ (x,y))).trans (appComp ws (x,y)).symm) (appComp wt (x,y)).symm⟩
  obtain ⟨a,i,j,p⟩ := hu x
  obtain ⟨b,l,r,q⟩ := hv y
  refine ⟨c,rfl,rfl,pairInitial (pairPaths R S x y) c ?_ ?_⟩
  · have eq : (pairFst R S x y).app _ c = a :=
      Subtype.ext (Prod.ext i.symm ((appComp (join_fst (fst C D ≫ u) (snd C D ≫ v)) (x,y)).trans j.symm))
    rwa [eq]
  · have eq : (pairSnd R S x y).app _ c = b :=
      Subtype.ext (Prod.ext l.symm ((appComp (join_snd (fst C D ≫ u) (snd C D ≫ v)) (x,y)).trans r.symm))
    rwa [eq]

end TensorAdj

namespace Discrete
variable {T : SSet.{u+1}} {r : ℕ}
abbrev pick (C : SSet.{u+1}) (b : Fin m) :=
  Diagram.evaluate C (show Vertex (productIndex m) from ⟨b⟩)

lemma byPick {f g : T ⟶ Mapping (productIndex m) C}
    (h : ∀ b, f ≫ pick C b = g ≫ pick C b) : f = g := by
  apply uncurry_injective
  ext l x
  have a := h x.1.down
  rw [pick,← atK,← atK] at a
  exact ConcreteCategory.congr_hom (NatTrans.congr_app a l) x.2

lemma pickDiag (C : SSet.{u+1}) (b : Fin m) :
    diagonal (productIndex m) C ≫ pick C b = 𝟙 C := by
  rw [pick,← atK,diagonal,uncurry_curry]
  rfl

def one (C : SSet.{u+1}) : C ≅ Mapping (productIndex 1) C where
  hom := diagonal _ _
  inv := pick C 0
  hom_inv_id := pickDiag C _
  inv_hom_id := by
    apply byPick
    intro b
    rw [Subsingleton.elim b 0,Category.assoc,pickDiag,Category.comp_id,Category.id_comp]

def skip (m : ℕ) : productIndex.{u} m ⟶ productIndex (m+1) where
  app _ := ↾fun b => ⟨b.down.succ⟩
  naturality _ _ _ := rfl

abbrev rest (C : SSet.{u+1}) (m : ℕ) := (MonoidalClosed.pre (skip m)).app C

lemma restPick (C : SSet.{u+1}) (b : Fin m) :
    rest C m ≫ pick C b = pick C b.succ := by
  rw [pick,← atK,rest,← Category.id_comp ((MonoidalClosed.pre (skip m)).app C),uncurry_pre_app]
  change _ = 𝟙 _ ≫ pick C b.succ
  rw [pick,← atK]
  rfl

def prepend (C : SSet.{u+1}) (m : ℕ) :
    C ⊗ Mapping (productIndex m) C ⟶ Mapping (productIndex (m+1)) C :=
  let T := C ⊗ Mapping (productIndex m) C
  let v : Fin (m+1) → (T ⟶ C) := Fin.cases (fst _ _) (fun b => snd _ _ ≫ pick C b)
  curry (Y := T) (A := productIndex (m+1)) (X := C)
    { app := fun l => ↾fun x => (v x.1.down).app l x.2
      naturality := by
        intro l k g
        ext x
        exact NatTrans.naturality_apply (v x.1.down) g x.2 }

lemma prependHead (C : SSet.{u+1}) (m : ℕ) :
    prepend C m ≫ pick C 0 = fst _ _ := by
  rw [pick,← atK,prepend]
  dsimp only
  rw [uncurry_curry]
  rfl

lemma prependTail (C : SSet.{u+1}) (b : Fin m) :
    prepend C m ≫ pick C b.succ = snd _ _ ≫ pick C b := by
  rw [pick,← atK,prepend]
  dsimp only
  rw [uncurry_curry]
  rfl

def splitIndex (C : SSet.{u+1}) (m : ℕ) :
    Mapping (productIndex (m+1)) C ≅ C ⊗ Mapping (productIndex m) C where
  hom := lift (pick C 0) (rest C m)
  inv := prepend C m
  hom_inv_id := by
    apply byPick
    intro b
    rw [Category.assoc,Category.id_comp]
    cases b using Fin.cases with
    | zero => rw [prependHead,lift_fst]
    | succ b => rw [prependTail,← Category.assoc,lift_snd,restPick]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,prependHead,Category.id_comp]
    · rw [Category.assoc,lift_snd,Category.id_comp]
      apply byPick
      intro b
      rw [Category.assoc,restPick,prependTail]

abbrev multi (prod : C ⊗ C ⟶ C) (r : ℕ) :=
  foldDiagram prod (fun b : Fin (r+1) => pick C b)

lemma multiAdj [C.Quasicategory] {prod : C ⊗ C ⟶ C} (hp : Adj (lift (𝟙 C) (𝟙 C)) prod)
    (r : ℕ) : Adj (diagonal (productIndex (r+1)) C) (multi prod r) := by
  induction r with
  | zero =>
    have := exponentials.2 (productIndex 1) C
    exact isoAdj (one C)
  | succ r ih =>
    let I := productIndex.{u} (r+1)
    let i := splitIndex C (r+1)
    have : (Mapping I C).Quasicategory := exponentials.2 _ _
    have : (Mapping (productIndex (r+1+1)) C).Quasicategory := exponentials.2 _ _
    have : (C ⊗ C).Quasicategory := productQuasi
    have : (C ⊗ Mapping I C).Quasicategory := productQuasi
    have h := composeAdj (composeAdj hp (tensorAdj (isoAdj (Iso.refl C)) ih)) (isoAdj i.symm)
    have l : (lift (𝟙 C) (𝟙 C) ≫ (𝟙 C ⊗ₘ diagonal I C)) ≫ i.inv =
        diagonal (productIndex (r+1+1)) C := by
      apply (cancel_mono i.hom).mp
      rw [Category.assoc,i.inv_hom_id,Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · change _ = (diagonal _ _ ≫ lift (pick C 0) (rest C (r+1))) ≫ _
        rw [Category.assoc (diagonal _ _),lift_fst,pickDiag]; rfl
      · change _ = (diagonal _ _ ≫ lift (pick C 0) (rest C (r+1))) ≫ _
        rw [Category.assoc (diagonal _ _),lift_snd,rest,preDiag]; rfl
    have k : i.hom ≫ (𝟙 C ⊗ₘ multi prod r) ≫ prod = multi prod (r+1) := by
      change lift (pick C 0) (rest C (r+1) ≫ multi prod r) ≫ prod = _
      unfold multi
      rw [foldPre]
      conv_rhs => rw [foldDiagram]
      simp only [restPick]
    change Adj ((lift (𝟙 C) (𝟙 C) ≫ (𝟙 C ⊗ₘ diagonal I C)) ≫ i.inv)
      (i.hom ≫ (𝟙 C ⊗ₘ multi prod r) ≫ prod) at h
    rwa [l,k] at h

lemma diagMulti (prod : C ⊗ C ⟶ C) (r : ℕ) :
    diagonal (productIndex (r+1)) C ≫ multi prod r = repeatProduct prod r := by
  rw [multi,foldPre,repeatProduct]
  simp only [pickDiag]

def family {D : SSet.{u+1}} (p : Fin m → Vertex D) :=
  productFamily (fun b => SSet.const (p b))

lemma familyPost {D : SSet.{u+1}} (p : Fin m → Vertex C) (f : C ⟶ D) :
    family p ≫ f = family (fun b => f.app _ (p b)) := by
  have eq : family p ≫ f = productFamily (fun b => SSet.const (p b) ≫ f) := rfl
  rw [eq]
  simp only [SSet.const_comp,family]

lemma familyConst (z : Vertex C) :
    family (fun _ : Fin m => z) = SSet.const z := by
  rw [show family (fun _ : Fin m => z) = toUnit _ ≫ SSet.const z from rfl,SSet.comp_const]

def fanEdge (p : Fin m → Vertex (Arr C)) := Named (turn (family p))

lemma fanEdgeMulti (prod : C ⊗ C ⟶ C) (p : Fin (r+1) → Vertex (Arr C)) :
    (act (multi prod r)).app _ (fanEdge p) = foldEdge prod p := by
  rw [fanEdge,act,namedPost,multi,foldPre,foldEdge]
  apply congrArg Named
  apply congrArg (foldDiagram prod)
  funext b
  have e := turnAt (turn (family p)) (show Vertex (productIndex (r+1)) from ⟨b⟩)
  rw [turnTwice] at e
  have k : (family p).app _ (show Vertex (productIndex (r+1)) from ⟨b⟩) = p b :=
    constVertex (A := pt) (p b) PUnit.unit
  rw [k] at e
  exact (unnameNamed _).symm.trans (congrArg unname e.symm)

variable (x : Vertex C) (y : Fin m → Vertex C) (p : Fin m → Vertex (Arr C))
    (h : ∀ b, (src _).app _ (p b) = x ∧ (tgt _).app _ (p b) = y b)
include h

lemma fanEdgeEnds : (src _).app _ (fanEdge p) = (diagonal (productIndex m) C).app _ x ∧
    (tgt _).app _ (fanEdge p) = Named (family y) := by
  constructor
  · rw [fanEdge,src,turnEndpoint,familyPost,diagonalNamed]
    simp only [show ∀ b, (evalAt _ 1 0).app _ (p b) = x from fun b => (h b).1,familyConst]
  · rw [fanEdge,tgt,turnEndpoint,familyPost]
    simp only [show ∀ b, (evalAt _ 1 1).app _ (p b) = y b from fun b => (h b).2]

lemma fanIff [C.Quasicategory] :
    FiniteFan x y p ↔ UniversalInto (diagonal (productIndex m) C) x (Named (family y)) (fanEdge p) := by
  have eq : fixedDiagram (family y) = SSet.const (Named (family y)) := (constName _ _).symm
  have := exponentials.2 (productIndex m) C
  have aux (c : Vertex (cones (family y))) :
      IsLimit _ c ↔ UniversalInto (diagonal (productIndex m) C) c.val.1
        (Named (family y)) c.val.2 := by
    change Terminal c ↔ _
    revert c
    unfold cones
    rw [eq]
    intro c
    exact (intoIff _ _ c).symm
  constructor
  · rintro ⟨c,s,t,v⟩
    have a := (aux c).mp v
    have k : c.val.2 = fanEdge p := by
      change turn (unname c.val.2) = family p at t
      rw [fanEdge,← t,turnTwice,namedUnname]
    rw [s,k] at a
    exact a
  · intro a
    obtain ⟨l,r⟩ := fanEdgeEnds x y p h
    let c : Vertex (cones (family y)) := ⟨(x,fanEdge p),Prod.ext l.symm r.symm⟩
    refine ⟨c,rfl,?_,(aux c).mpr a⟩
    change turn (unname (Named (turn (family p)))) = family p
    rw [unnameNamed,turnTwice]

end Discrete

lemma fanUnitOfAdj [C.Quasicategory] (prod : C ⊗ C ⟶ C)
    (hp : Adj (lift (𝟙 C) (𝟙 C)) prod) (r : ℕ) : FanUnit prod r := by
  have := exponentials.2 (productIndex (r+1)) C
  obtain ⟨u,h⟩ := unitOfAdj (Discrete.multiAdj hp r)
  refine ⟨u,h.1,h.2.1.trans (Discrete.diagMulti _ _),fun x y p k a t => ?_⟩
  obtain ⟨s,e⟩ := Discrete.fanEdgeEnds x y p k
  rw [Discrete.fanIff x y p k]
  rw [← Discrete.fanEdgeMulti] at t
  exact transposeIff h s e t

theorem finiteDistribution_conditional : Expected.finiteDistribution.{u} :=
  distributionOfFanUnit (fun prod hp r => fanUnitOfAdj prod hp r)
end GeoVolumeTwo.Mot.Based.Blocks.Calculation

theorem _root_.«GeoVolumeTwo».«Mot».«Based».«Blocks».«Calculation».«finiteDistribution» : _root_.«GeoVolumeTwo».«Mot».«Based».«Blocks».«Calculation».«Expected».«finiteDistribution» :=
  @_root_.«GeoVolumeTwo».«Mot».«Based».«Blocks».«Calculation».«finiteDistribution_conditional»
