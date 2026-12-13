import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.Algebra.Category.Grp.Zero
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBasis
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCech
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Etale.Cech
universe u
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaCech

theorem inductionAb : Specs.GeoVolumeTwo.EtaCech.inductionAb.{u} := by
  intro X F tests B finiteOnly basis ac U hU q
  induction q using Nat.strong_induction_on generalizing U with
  | h q ih =>
    intro hq
    let P := (classes AddCommGrpCat.{u} X q).obj F
    apply AddCommGrpCat.isZero_iff_subsingleton.mpr
    suffices h : ∀ x : P.obj (op U), x = 0 from
      ⟨fun x y => (h x).trans (h y).symm⟩
    intro x
    obtain ⟨ι,V,hV,hfin,hkill,hB,hint⟩ :=
      basis U hU _ (EtaSlice.vanishing X q hq F U x)
    have hm := tests V hV q hq
      (fun b hb hlt n a => ih b hlt _ (hint n a) hb)
      (ac hU V hV hfin hB hint q hq)
    let t := fun i => P.map (V i).hom.op
    apply (AddCommGrpCat.mono_iff_injective (Pi.lift t)).mp hm
    apply Concrete.limit_ext (Discrete.functor (fun i => P.obj (op (V i).left)))
    rintro ⟨i⟩
    change Pi.π (fun j => P.obj (op (V j).left)) i (Pi.lift t x) = Pi.π (fun j => P.obj (op (V j).left)) i (Pi.lift t 0)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Pi.lift_comp_π]
    exact hkill i

theorem inductionMod : Specs.GeoVolumeTwo.EtaCech.inductionMod.{u} := by
  intro R _ X F tests B finiteOnly basis ac U hU q
  induction q using Nat.strong_induction_on generalizing U with
  | h q ih =>
    intro hq
    let P := (classes (ModuleCat.{u} R) X q).obj F
    apply ModuleCat.isZero_iff_subsingleton.mpr
    suffices h : ∀ x : P.obj (op U), x = 0 from
      ⟨fun x y => (h x).trans (h y).symm⟩
    intro x
    obtain ⟨ι,V,hV,hfin,hkill,hB,hint⟩ :=
      basis U hU _ (EtaSlice.vanishingMod R X q hq F U x)
    have hm := tests V hV q hq
      (fun b hb hlt n a => ih b hlt _ (hint n a) hb)
      (ac hU V hV hfin hB hint q hq)
    let t := fun i => P.map (V i).hom.op
    apply (ModuleCat.mono_iff_injective (Pi.lift t)).mp hm
    apply Concrete.limit_ext (Discrete.functor (fun i => P.obj (op (V i).left)))
    rintro ⟨i⟩
    change Pi.π (fun j => P.obj (op (V j).left)) i (Pi.lift t x) = Pi.π (fun j => P.obj (op (V j).left)) i (Pi.lift t 0)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Pi.lift_comp_π]
    exact hkill i

section
variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  {U : X.Etale}

omit [CompactSpace X] [QuasiSeparatedSpace X] in
private lemma transport {Y Z : X.Etale} (e : Y ≅ Z) (h : qcqs X Z) : qcqs X Y := by
  have : CompactSpace Z.left := h.1
  let t : Y.left ≅ Z.left := ((Scheme.Etale.forget X) ⋙ Over.forget X).mapIso e
  exact ⟨t.inv.homeomorph.compactSpace, (quasiSeparatedSpace_congr t.hom.homeomorph).mpr h.2⟩

lemma qcProduct (hu : qcqs X U) (n : ℕ) (f : Fin n → Over U)
    (hf : ∀ i, qcqs X (f i).left) : qcqs X (∏ᶜ f : Over U).left := by
  induction n with
  | zero =>
    let t := (isLimitEquivIsTerminalOfIsEmpty (Over U) _)
      (limit.isLimit (Discrete.functor f))
    exact transport ((Over.forget U).mapIso (t.uniqueUpToIso Over.mkIdTerminal)) hu
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    let Y := (∏ᶜ g : Over U)
    have hy : qcqs X Y.left := ih g (fun i => hf i.succ)
    let e := (limit.isLimit (Discrete.functor f)).conePointUniqueUpToIso
      (extendFanIsLimit f (limit.isLimit (Discrete.functor g)) (prodIsProd (f 0) Y))
    refine transport (((Over.forget U).mapIso e) ≪≫ Over.prodLeftIsoPullback (f 0) Y) ?_
    exact EtaBasis.qcPullbacks X ⟨_,hf 0⟩ ⟨_,hy⟩ ⟨_,hu⟩
      (ObjectProperty.homMk (f 0).hom) (ObjectProperty.homMk Y.hom)

theorem finiteBasis : Specs.GeoVolumeTwo.EtaCech.finiteBasis.{u} := by
  intro X _ _ U hu S hS
  let W : (qcqs X).FullSubcategory := ⟨U,hu⟩
  let T : Sieve W := Sieve.functorPullback (qcqs X).ι (X := W) S
  have ht : T ∈ qcTopology X W := by
    rw [qcTopology, Functor.mem_inducedTopology_iff_of_isCoverDense]
    exact Functor.LocallyCoverDense.functorPushforward_functorPullback_mem
      (G := (qcqs X).ι) (X := W) ⟨S,hS⟩
  obtain ⟨n,V,f,hf,hcov⟩ := (EtaBasis.finiteCovers X W T).mp ht
  let v := fun i : ULift.{u} (Fin n) => Over.mk (f i.down).hom
  refine ⟨_,v,?_,fun _ => inferInstance,fun i => hf i.down,
    fun i => (V i.down).property,fun m a => qcProduct hu _ (v ∘ a)
      (fun i => (V (a i).down).property)⟩
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcov.ge (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨i⟩,hi⟩
end

section
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
  (Φ : X.smallEtaleTopology.Point.{u})

/-- All lifts in the covering family, mapped to their point in U. -/
abbrev liftArrow : Arrow (Type u) :=
  Arrow.mk (↾fun p : Σ i, Φ.fiber.obj (V i).left => Φ.fiber.map (V p.1).hom p.2)

lemma lift_surjective (h : Covers V) : Function.Surjective (liftArrow V Φ).hom := by
  intro x
  obtain ⟨Y,g,hg,y,rfl⟩ := Φ.jointly_surjective _ h x
  obtain ⟨i,k,hk⟩ := (Sieve.mem_ofArrows_iff ..).mp hg
  refine ⟨⟨i,Φ.fiber.map k y⟩, ?_⟩
  change Φ.fiber.map (V i).hom (Φ.fiber.map k y) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← hk]

def splitLifts (h : Covers V) : SplitEpi (liftArrow V Φ).hom where
  section_ := ↾fun x => (lift_surjective V Φ h x).choose
  id := by
    ext x
    exact (lift_surjective V Φ h x).choose_spec

open SimplicialObject.Augmented
def liftContraction (h : Covers V) :
    ExtraDegeneracy (liftArrow V Φ).augmentedCechNerve :=
  Arrow.AugmentedCechNerve.extraDegeneracy _ (splitLifts V Φ h)

open AlgebraicTopology
lemma lift_resolution (h : Covers V) {A : Type*} [Category* A] [Abelian A]
    (L : Type u ⥤ A) :
    QuasiIso (AlternatingFaceMapComplex.ε.app
      (((SimplicialObject.Augmented.whiskering _ _).obj L).obj
        (liftArrow V Φ).augmentedCechNerve)) := by
  exact HomotopyEquiv.quasiIso_hom ((liftContraction V Φ h).map L).homotopyEquiv

end

open AlgebraicTopology SimplicialObject.Augmented

lemma map_augmentation {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (T : SimplicialObject.Augmented C) (G : C ⥤ D) [G.Additive]
    (h : Nonempty (ExtraDegeneracy (((SimplicialObject.Augmented.whiskering C D).obj G).obj T))) :
    QuasiIso ((G.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app T)) := by
  obtain ⟨s⟩ := h
  let e := (alternatingFaceMapComplexCompMapHomologicalComplexIso G).app T.left
  let d := (HomologicalComplex.singleMapHomologicalComplex G (.down ℕ) 0).app T.right
  refine (quasiIso_iff_of_arrow_mk_iso _ s.homotopyEquiv.hom
    (Arrow.isoMk e d ?_)).mpr (HomotopyEquiv.quasiIso_hom _)
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f,
    ExtraDegeneracy.homotopyEquiv, e, d]
  simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]

section
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
  (Φ : X.smallEtaleTopology.Point.{u})

open Over.ConstructProducts

def fiberProductLimit {J : Type} [Fintype J] (f : J → Over U) :=
  isLimitOfPreserves Φ.fiber (IsLimit.ofRightAdjoint
    (conesEquiv U (Discrete.functor f)).toAdjunction (limit.isLimit _))

lemma point_lift {J : Type} [Fintype J] (f : J → Over U) (b : Φ.fiber.obj U)
    (p : ∀ j, Φ.fiber.obj (f j).left) (h : ∀ j, Φ.fiber.map (f j).hom (p j) = b) :
    ∃ x : Φ.fiber.obj (∏ᶜ f : Over U).left,
      Φ.fiber.map (∏ᶜ f : Over U).hom x = b ∧
      ∀ j, Φ.fiber.map (Pi.π f j).left x = p j := by
  let D := widePullbackDiagramOfDiagramOver U (Discrete.functor f) ⋙ Φ.fiber
  let c : Cone D := WidePullbackShape.mkCone (X := PUnit.{u+1}) (F := D)
    (↾fun _ => b) (fun j => ↾fun _ => p j) (by intro j; ext z; exact h j)
  let t := fiberProductLimit Φ f
  exact ⟨t.lift c PUnit.unit, ConcreteCategory.congr_hom (t.fac c none) PUnit.unit,
    fun j => ConcreteCategory.congr_hom (t.fac c (some j)) PUnit.unit⟩

abbrev liftSpace (n : ℕ) := widePullback (liftArrow V Φ).right
  (fun _ : Fin (n+1) => (liftArrow V Φ).left) (fun _ => (liftArrow V Φ).hom)

def liftIn {n : ℕ} (a : Fin (n+1) → ι) :
    Φ.fiber.obj (intersection V n a) ⟶ liftSpace V Φ n :=
  WidePullback.lift (Φ.fiber.map (∏ᶜ (V ∘ a) : Over U).hom)
    (fun j => ↾fun x => ⟨a j, Φ.fiber.map (Pi.π (V ∘ a) j).left x⟩)
    (by
      intro j
      change Φ.fiber.map (Pi.π (V ∘ a) j).left ≫ Φ.fiber.map ((V ∘ a) j).hom = _
      rw [← Functor.map_comp, Over.w])

lemma in_proj {n : ℕ} (a : Fin (n+1) → ι) (j : Fin (n+1))
    (x : Φ.fiber.obj (intersection V n a)) :
    WidePullback.π (fun _ : Fin (n+1) => (liftArrow V Φ).hom) j (liftIn V Φ a x) =
      ⟨a j, Φ.fiber.map (Pi.π (V ∘ a) j).left x⟩ :=
  by rw [← ConcreteCategory.comp_apply, liftIn, WidePullback.lift_π]; rfl

lemma in_base {n : ℕ} (a : Fin (n+1) → ι)
    (x : Φ.fiber.obj (intersection V n a)) :
    WidePullback.base (fun _ : Fin (n+1) => (liftArrow V Φ).hom) (liftIn V Φ a x) =
      Φ.fiber.map (∏ᶜ (V ∘ a) : Over U).hom x :=
  by rw [← ConcreteCategory.comp_apply, liftIn, WidePullback.lift_base]; rfl

def liftColimit (n : ℕ) :
    IsColimit (Cofan.mk (liftSpace V Φ n) (fun a : Fin (n+1) → ι => liftIn V Φ a)) := by
  apply Classical.choice
  rw [Cofan.nonempty_isColimit_iff_bijective_fromSigma]
  let r := fun _ : Fin (n+1) => (liftArrow V Φ).hom
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ (e : liftIn V Φ a x = liftIn V Φ b y)
    have ee := fun j => congrArg (fun z => WidePullback.π r j z) e
    simp only [r, in_proj] at ee
    have hab : a = b := funext (fun j => congrArg Sigma.fst (ee j))
    subst b
    congr 1
    apply Concrete.isLimit_ext _ (fiberProductLimit Φ (V ∘ a))
    rintro (_|j)
    · simpa only [r,in_base] using! congrArg (fun z => WidePullback.base r z) e
    · exact Sigma.mk.inj_iff.mp (ee j) |>.2 |> eq_of_heq
  · intro z
    let a := fun j => (WidePullback.π r j z).1
    obtain ⟨x,hx,hp⟩ := point_lift Φ (V ∘ a) (WidePullback.base r z)
      (fun j => (WidePullback.π r j z).2)
      (fun j => ConcreteCategory.congr_hom (WidePullback.π_arrow r j) z)
    refine ⟨⟨a,x⟩, ?_⟩
    change liftIn V Φ a x = z
    apply Concrete.limit_ext (WidePullbackShape.wideCospan _ _ r)
    rintro (_|j)
    · exact (in_base V Φ a x).trans hx
    · exact (in_proj V Φ a j x).trans (congrArg (Sigma.mk (a j)) (hp j))

end

section
variable {C D : Type*} [Category* C] [Category* D] {J : Type u}
  (G : C ⥤ D) (f : J → C) [HasCoproduct f] [PreservesColimit (Discrete.functor f) G]
  {g : J → D} (e : ∀ j, G.obj (f j) ≅ g j)
  {Y : D} (k : ∀ j, g j ⟶ Y) (t : IsColimit (Cofan.mk Y k))

def sumIso : G.obj (∐ f) ≅ Y :=
  (isColimitCofanMkObjOfIsColimit G f _ (coproductIsCoproduct f)).coconePointUniqueUpToIso
    ((IsColimit.precomposeHomEquiv
      (Discrete.natIso (F := Discrete.functor (fun j => G.obj (f j)))
        (G := Discrete.functor g) (fun i => e i.as)) _).symm t)

@[reassoc]
lemma sumIso_ι (i : J) :
    G.map (Sigma.ι f i) ≫ (sumIso G f e k t).hom = (e i).hom ≫ k i :=
  by
    unfold sumIso
    exact IsColimit.comp_coconePointUniqueUpToIso_hom
      (isColimitCofanMkObjOfIsColimit G f _ (coproductIsCoproduct f))
      ((IsColimit.precomposeHomEquiv (Discrete.natIso (F := Discrete.functor (fun j => G.obj (f j)))
        (G := Discrete.functor g) (fun i => e i.as)) _).symm t) ⟨i⟩

lemma sum_ext {Z : D} {a b : G.obj (∐ f) ⟶ Z}
    (h : ∀ i, G.map (Sigma.ι f i) ≫ a = G.map (Sigma.ι f i) ≫ b) : a = b :=
  (isColimitCofanMkObjOfIsColimit G f _ (coproductIsCoproduct f)).hom_ext (fun i => h i.as)
end

section
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
  (Φ : X.smallEtaleTopology.Point.{u})
  {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
  [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  [HasCoproducts.{u} (Sh X A)]
  [PreservesColimitsOfSize.{u,u} (Φ.sheafFiber (A := A))]
  (L : Type u ⥤ A) [PreservesColimitsOfSize.{u,u} L]

abbrev linearize : X.Etale ⥤ Sh X A :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙ presheafToSheaf X.smallEtaleTopology A

open CategoryTheory.Functor
def fiberIso : linearize (X := X) L ⋙ Φ.sheafFiber ≅ Φ.fiber ⋙ L :=
  isoWhiskerLeft (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj L)
    (Φ.presheafToSheafCompSheafFiberIso A) ≪≫
  isoWhiskerLeft yoneda (Φ.presheafFiberCompIso L) ≪≫
  isoWhiskerRight (isoWhiskerRight shrinkYonedaIsoYoneda.symm Φ.presheafFiber ≪≫
    Φ.shrinkYonedaCompPresheafFiberIso) L

abbrev summands (n : ℕ) := fun a : Fin (n+1) → ι => (linearize L).obj (intersection V n a)

def degreeIso (n : ℕ) :
    Φ.sheafFiber.obj (∐ summands V L n) ≅ L.obj (liftSpace V Φ n) :=
  sumIso Φ.sheafFiber (summands V L n) (fun a => (fiberIso Φ L).app (intersection V n a))
    (fun a => L.map (liftIn V Φ a))
    (isColimitCofanMkObjOfIsColimit L _ _ (liftColimit V Φ n))
end

section
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
  (Φ : X.smallEtaleTopology.Point.{u})

abbrev face {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (a : Fin (n.unop.len+1) → ι) :=
  Pi.lift (f := V ∘ (a ∘ f.unop.toOrderHom)) (fun j => Pi.π (V ∘ a) (f.unop.toOrderHom j))

lemma lift_natural {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (a : Fin (n.unop.len+1) → ι) :
    liftIn V Φ a ≫ (liftArrow V Φ).cechNerve.map f =
      Φ.fiber.map (face V f a).left ≫ liftIn V Φ (a ∘ f.unop.toOrderHom) := by
  apply WidePullback.hom_ext
  · intro j
    dsimp only [Arrow.cechNerve_map]
    rw [Category.assoc, WidePullback.lift_π, Category.assoc]
    rw [← Category.assoc]
    apply ConcreteCategory.hom_ext
    intro x
    simp only [ConcreteCategory.comp_apply, in_proj, Function.comp_apply]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Over.comp_left, face, Pi.lift_comp_π]
  · dsimp only [Arrow.cechNerve_map]
    rw [Category.assoc, WidePullback.lift_base, Category.assoc, liftIn, liftIn,
      WidePullback.lift_base, WidePullback.lift_base, ← Functor.map_comp, Over.w]
end

section
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
  (Φ : X.smallEtaleTopology.Point.{u})
  {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
  [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  [HasCoproducts.{u} (Sh X A)]
  [PreservesColimitsOfSize.{u,u} (Φ.sheafFiber (A := A))]
  (L : Type u ⥤ A) [PreservesColimitsOfSize.{u,u} L]

@[reassoc]
lemma degree_ι {n : ℕ} (a : Fin (n+1) → ι) :
    Φ.sheafFiber.map (Sigma.ι (summands V L n) a) ≫ (degreeIso V Φ L n).hom =
      (fiberIso Φ L).hom.app _ ≫ L.map (liftIn V Φ a) :=
  sumIso_ι Φ.sheafFiber (summands V L n) (fun a => (fiberIso Φ L).app (intersection V n a))
    (fun a => L.map (liftIn V Φ a))
    (isColimitCofanMkObjOfIsColimit L _ _ (liftColimit V Φ n)) a

lemma chain_ι {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (a : Fin (n.unop.len+1) → ι) :
    Sigma.ι (summands V L n.unop.len) a ≫ (chains V L).left.map f =
      (linearize L).map (face V f a).left ≫
        Sigma.ι (summands V L m.unop.len) (a ∘ f.unop.toOrderHom) := by
  dsimp only [chains, Functor.comp_map, FormalCoproduct.eval_obj_map]
  erw [Sigma.ι_comp_desc]
  rfl

lemma degree_natural {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    Φ.sheafFiber.map ((chains V L).left.map f) ≫ (degreeIso V Φ L m.unop.len).hom =
      (degreeIso V Φ L n.unop.len).hom ≫ L.map ((liftArrow V Φ).cechNerve.map f) := by
  apply sum_ext Φ.sheafFiber (summands V L n.unop.len)
  intro a
  rw [← Category.assoc, ← Functor.map_comp, chain_ι, Functor.map_comp, Category.assoc,
    degree_ι, degree_ι_assoc, ← Functor.map_comp, lift_natural, Functor.map_comp]
  exact (fiberIso Φ L).hom.naturality_assoc (face V f a).left _

lemma degree_aug (n : SimplexCategoryᵒᵖ) :
    (degreeIso V Φ L n.unop.len).hom ≫
        L.map ((liftArrow V Φ).augmentedCechNerve.hom.app n) =
      Φ.sheafFiber.map ((chains V L).hom.app n) ≫ (fiberIso Φ L).hom.app U := by
  apply sum_ext Φ.sheafFiber (summands V L n.unop.len)
  intro a
  rw [degree_ι_assoc, ← Functor.map_comp]
  dsimp only [Arrow.augmentedCechNerve_hom_app, liftIn, chains]
  erw [WidePullback.lift_base, ← Category.assoc (Φ.sheafFiber.map _),
    ← Functor.map_comp, Sigma.ι_comp_desc]
  exact ((fiberIso Φ L).hom.naturality (∏ᶜ (V ∘ a) : Over U).hom).symm

def stalkChainsIso :
    ((SimplicialObject.Augmented.whiskering _ _).obj Φ.sheafFiber).obj (chains V L) ≅
      ((SimplicialObject.Augmented.whiskering _ _).obj L).obj
        (liftArrow V Φ).augmentedCechNerve :=
  Comma.isoMk
    (NatIso.ofComponents (fun n => degreeIso V Φ L n.unop.len)
      (fun f => degree_natural V Φ L f))
    ((fiberIso Φ L).app U) (by
      apply NatTrans.ext
      funext n
      change (degreeIso V Φ L n.unop.len).hom ≫
        (L.map ((liftArrow V Φ).augmentedCechNerve.hom.app n) ≫ 𝟙 _) =
        (Φ.sheafFiber.map ((chains V L).hom.app n) ≫ 𝟙 _) ≫ (fiberIso Φ L).hom.app U
      rw [Category.comp_id, Category.comp_id]
      exact degree_aug V Φ L n)

lemma stalkResolution (h : Covers V) [PreservesFiniteLimits (Φ.sheafFiber (A := A))] :
    QuasiIso ((Φ.sheafFiber.mapHomologicalComplex _).map
      (AlternatingFaceMapComplex.ε.app (chains V L))) :=
  letI := EtaDerived.additiveLex (Φ.sheafFiber (A := A))
  map_augmentation (chains V L) Φ.sheafFiber
    ⟨ExtraDegeneracy.ofIso (stalkChainsIso V Φ L).symm ((liftContraction V Φ h).map L)⟩

end

attribute [local instance] GeoVolumeTwo.Etale.Cech.coproducts
theorem chainsAb : Specs.GeoVolumeTwo.EtaCech.chainsAb.{u} := by
  intro X U ι V h
  have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}
  unfold resolution
  apply (hc.quasiIso_iff _).mpr
  rintro ⟨_, ⟨i⟩⟩
  exact stalkResolution V _ AddCommGrpCat.free h

theorem chainsMod : Specs.GeoVolumeTwo.EtaCech.chainsMod.{u} := by
  intro R _ X U ι V h
  have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    (ModuleCat.{u} R)
  unfold resolution
  apply (hc.quasiIso_iff _).mpr
  rintro ⟨_, ⟨i⟩⟩
  have : (ModuleCat.free R).IsLeftAdjoint := (ModuleCat.adj R).isLeftAdjoint
  exact stalkResolution V _ (ModuleCat.free R) h
end GeoVolumeTwo.EtaCech
namespace GeoVolumeTwo.EtaCech
open AlgebraicTopology Preadditive
section
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
  {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
  [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  [HasCoproducts.{u} (Sh X A)]
  {L : Type u ⥤ A} {D : A ⥤ Type u} (adj : L ⊣ D)
  (F : Sh X A)

abbrev gen (L : Type u ⥤ A) := L.obj PUnit.{u+1}

def elements (M : A) : (gen L ⟶ M) ≃ D.obj M :=
  (adj.homEquiv _ _).trans
    { toFun := fun f => f PUnit.unit
      invFun := fun x => ↾fun _ => x
      left_inv := by intro f; rfl
      right_inv := by intro x; rfl }

lemma elements_comp {M N : A} (f : gen L ⟶ M) (g : M ⟶ N) :
    elements adj N (f ≫ g) = D.map g (elements adj M f) :=
  ConcreteCategory.congr_hom (adj.homEquiv_naturality_right f g) PUnit.unit

abbrev freeAdj (X : Scheme.{u}) :=
  (adj.whiskerRight X.Etaleᵒᵖ).comp (sheafificationAdjunction X.smallEtaleTopology A)

def evalGen (Y : X.Etale) :
    ((linearize L).obj Y ⟶ F) ≃ (gen L ⟶ F.obj.obj (op Y)) :=
  (((freeAdj adj X).homEquiv (yoneda.obj Y) F).trans yonedaEquiv).trans
    (elements adj _).symm

lemma evalGen_left {Y Z : X.Etale} (f : Y ⟶ Z) (t : (linearize L).obj Z ⟶ F) :
    evalGen adj F Y ((linearize L).map f ≫ t) = evalGen adj F Z t ≫ F.obj.map f.op := by
  apply (elements adj _).injective
  rw [elements_comp]
  simp only [evalGen, Equiv.trans_apply]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  erw [(freeAdj adj X).homEquiv_naturality_left (yoneda.map f) t, ← yonedaEquiv_naturality]
  rfl

lemma evalGen_right {G : Sh X A} (Y : X.Etale) (t : (linearize L).obj Y ⟶ F) (g : F ⟶ G) :
    evalGen adj G Y (t ≫ g) = evalGen adj F Y t ≫ g.hom.app (op Y) := by
  apply (elements adj _).injective
  rw [elements_comp]
  simp only [evalGen, Equiv.trans_apply]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  erw [(freeAdj adj X).homEquiv_naturality_right (X := yoneda.obj Y) t g, yonedaEquiv_comp]

def evalAdd (Y : X.Etale) :
    ((linearize L).obj Y ⟶ F) ≃+ (gen L ⟶ F.obj.obj (op Y)) where
  toEquiv := evalGen adj F Y
  map_add' f g := by
    have e (t : (linearize L).obj Y ⟶ F) :
        evalGen adj F Y t = evalGen adj ((linearize L).obj Y) Y (𝟙 _) ≫ t.hom.app (op Y) := by
      simpa only [Category.id_comp] using evalGen_right adj _ Y (𝟙 _) t
    change evalGen adj F Y (f+g) = evalGen adj F Y f + evalGen adj F Y g
    rw [e, e f, e g]
    rw [← comp_add]; rfl

abbrev values (n : ℕ) := fun a : Fin (n+1) → ι => F.obj.obj (op (intersection V n a))

def pair (n : ℕ) :
    ((∐ summands V L n) ⟶ F) ≃+ (gen L ⟶ ∏ᶜ values V F n) where
  toFun t := Pi.lift fun a => evalAdd adj F _ (Sigma.ι (summands V L n) a ≫ t)
  invFun x := Sigma.desc fun a => (evalAdd adj F _).symm (x ≫ Pi.π (values V F n) a)
  left_inv t := by ext a : 1; simp
  right_inv x := by ext a : 1; simp
  map_add' t u := by ext a : 1; simp [comp_add,add_comp]; exact (evalAdd adj F (intersection V n a)).map_add _ _

@[reassoc]
lemma pair_π (n : ℕ) (t : (∐ summands V L n) ⟶ F) (a : Fin (n+1) → ι) :
    pair V adj F n t ≫ Pi.π (values V F n) a =
      evalGen adj F _ (Sigma.ι (summands V L n) a ≫ t) :=
  Pi.lift_comp_π _ _

open scoped Simplicial
abbrev cosimp := (FormalCoproduct.cosimplicialObjectFunctor
  (FormalCoproduct.mk _ V).cech).obj ((Over.forget U).op ⋙ F.obj)

lemma coface_π {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (a : Fin (n.unop.len+1) → ι) :
    (cosimp V F).map f.unop ≫ Pi.π (values V F n.unop.len) a =
      Pi.π (values V F m.unop.len) (a ∘ f.unop.toOrderHom) ≫ F.obj.map (face V f a).left.op := by
  dsimp [cosimp,FormalCoproduct.cosimplicialObjectFunctor]
  erw [Pi.lift_comp_π]

variable [HasColimitsOfSize.{u,u} A]
lemma pair_natural {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (t : (∐ summands V L m.unop.len) ⟶ F) :
    pair V adj F n.unop.len ((chains V L).left.map f ≫ t) =
      pair V adj F m.unop.len t ≫ (cosimp V F).map f.unop := by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  apply Pi.hom_ext
  intro a
  rw [pair_π, ← Category.assoc, chain_ι, Category.assoc, evalGen_left,
    Category.assoc, coface_π, pair_π_assoc]
  rfl

abbrev complex (L : Type u ⥤ A) :=
  (alternatingFaceMapComplex _).obj (chains V L).left

lemma pair_d (n : ℕ) (t : (∐ summands V L n) ⟶ F) :
    pair V adj F (n+1) ((complex V L).d (n+1) n ≫ t) =
      pair V adj F n t ≫ (cochains V F.obj).d n (n+1) := by
  change pair V adj F (n+1) ((complex V L).d (n+1) n ≫ t) =
    _ ≫ (AlternatingCofaceMapComplex.obj (cosimp V F)).d n (n+1)
  have dd : (AlternatingCofaceMapComplex.obj (cosimp V F)).d n (n+1) = AlternatingCofaceMapComplex.objD (cosimp V F) n := by simp [AlternatingCofaceMapComplex.obj]
  rw [dd]
  unfold complex
  erw [ alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
    AlternatingCofaceMapComplex.objD,
    sum_comp, comp_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_comp, comp_zsmul, map_zsmul]
  exact congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z)
    (pair_natural V adj F (SimplexCategory.δ i).op t)

include adj in
lemma row_lift [Injective F] (h : resolution V L) (n : ℕ)
    (x : gen L ⟶ (cochains V F.obj).X (n+1))
    (hx : x ≫ (cochains V F.obj).d (n+1) (n+2) = 0) :
    ∃ y : gen L ⟶ (cochains V F.obj).X n, y ≫ (cochains V F.obj).d n (n+1) = x := by
  unfold resolution at h
  have exactChain : (complex V L).ExactAt (n+1) :=
    (exactAt_iff_of_quasiIsoAt (AlternatingFaceMapComplex.ε.app (chains V L)) (n+1)).mpr
      (ChainComplex.exactAt_succ_single_obj _ _)
  rw [HomologicalComplex.exactAt_iff' _ (n+2) _ n (by simp) (by simp)] at exactChain
  obtain ⟨t,rfl⟩ := (pair V adj F (n+1)).surjective x
  have ht : (complex V L).d (n+2) (n+1) ≫ t = 0 := by
    apply (pair V adj F (n+2)).injective
    rw [pair_d, map_zero]
    exact hx
  refine ⟨pair V adj F n (exactChain.descToInjective t ht), ?_⟩
  erw [← pair_d]
  exact congrArg (pair V adj F (n+1)) (exactChain.comp_descToInjective t ht)

end
attribute [local instance] GeoVolumeTwo.Etale.Cech.coproducts

theorem rowsAb : Specs.GeoVolumeTwo.EtaCech.rowsAb.{u} := by
  intro X F _ U ι V h n hn
  obtain _|n := n
  · exact (Nat.lt_irrefl 0 hn).elim
  let C := cochains V F.obj
  rw [HomologicalComplex.exactAt_iff' _ n _ (n+2) (by simp) (by simp)]
  apply (ShortComplex.ab_exact_iff _).mpr
  intro x hx
  change C.d (n+1) (n+2) x = 0 at hx
  have hz (M : AddCommGrpCat.{u}) : elements AddCommGrpCat.adj M 0 = 0 := by
    have e := elements_comp AddCommGrpCat.adj (0 : _ ⟶ M) (0 : M ⟶ M)
    rw [Limits.comp_zero] at e
    exact e
  obtain ⟨t,ht⟩ := (elements AddCommGrpCat.adj (C.X (n+1))).surjective x
  have ht' : t ≫ C.d (n+1) (n+2) = 0 := by
    apply (elements AddCommGrpCat.adj _).injective
    rw [elements_comp,ht,hz]
    exact hx
  obtain ⟨y,hy⟩ := row_lift V AddCommGrpCat.adj F (chainsAb X V h) n t ht'
  refine ⟨elements AddCommGrpCat.adj _ y, ?_⟩
  exact (elements_comp AddCommGrpCat.adj y (C.d n (n+1))).symm.trans
    ((congrArg (elements AddCommGrpCat.adj _) hy).trans ht)


theorem rowsMod : Specs.GeoVolumeTwo.EtaCech.rowsMod.{u} := by
  intro R _ X F _ U ι V h n hn
  obtain _|n := n
  · exact (Nat.lt_irrefl 0 hn).elim
  let C := cochains V F.obj
  rw [HomologicalComplex.exactAt_iff' _ n _ (n+2) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  change C.d (n+1) (n+2) x = 0 at hx
  have hz (M : ModuleCat.{u} R) : elements (ModuleCat.adj R) M 0 = 0 := by
    have e := elements_comp (ModuleCat.adj R) (0 : _ ⟶ M) (0 : M ⟶ M)
    rw [Limits.comp_zero] at e
    exact e
  obtain ⟨t,ht⟩ := (elements (ModuleCat.adj R) (C.X (n+1))).surjective x
  have ht' : t ≫ C.d (n+1) (n+2) = 0 := by
    apply (elements (ModuleCat.adj R) _).injective
    rw [elements_comp,ht,hz]
    exact hx
  obtain ⟨y,hy⟩ := row_lift V (ModuleCat.adj R) F (chainsMod R X V h) n t ht'
  refine ⟨elements (ModuleCat.adj R) _ y, ?_⟩
  exact (elements_comp (ModuleCat.adj R) y (C.d n (n+1))).symm.trans
    ((congrArg (elements (ModuleCat.adj R) _) hy).trans ht)

end GeoVolumeTwo.EtaCech
namespace GeoVolumeTwo.EtaCech
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (G : C ⥤ D) [G.Additive] {M : C} (I : InjectiveResolution M)

abbrev mapped := (G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex

def compareTerm (i : ℤ) :
    G.obj (I.cochainComplex.X i) ≅
      ((mapped G I).extend ComplexShape.embeddingUpNat).X i := by
  by_cases h : 0 ≤ i
  · exact G.mapIso (I.cochainComplexXIso i i.toNat (by omega)) ≪≫
      ((mapped G I).extendXIso ComplexShape.embeddingUpNat
        (i := i.toNat) (by change (i.toNat : ℤ) = i; omega)).symm
  · exact (G.map_isZero (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 i
      (by omega))).iso ((mapped G I).isZero_extend_X ComplexShape.embeddingUpNat i
        (fun k => by change (k : ℤ) ≠ i; omega))

lemma compareTerm_nat (i : ℕ) :
    compareTerm G I i = G.mapIso (I.cochainComplexXIso i i rfl) ≪≫
      ((mapped G I).extendXIso ComplexShape.embeddingUpNat (i := i) rfl).symm := by
  unfold compareTerm
  simp only [Int.natCast_nonneg, dite_eq_left, Int.toNat_natCast]

def compareComplex :
    (G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ≅
      (mapped G I).extend ComplexShape.embeddingUpNat := by
  refine HomologicalComplex.Hom.isoOfComponents (compareTerm G I) ?_
  intro i j hij
  by_cases h : 0 ≤ i
  · have hj : 0 ≤ j := by change i + 1 = j at hij; omega
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [compareTerm_nat,compareTerm_nat]
    dsimp only [Functor.mapHomologicalComplex_obj_d, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom]
    rw [I.cochainComplex_d i j i j rfl rfl,
      HomologicalComplex.extend_d_eq (mapped G I) ComplexShape.embeddingUpNat (i' := (i : ℤ)) (j' := (j : ℤ)) (i := i) (j := j) rfl rfl]
    simp [mapped]
  · exact (G.map_isZero (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 i
      (by omega))).eq_of_src _ _

variable [EnoughInjectives C]

def resolutionIso (n : ℕ) :
    (higher G n).obj M ≅ (mapped G I).homology n := by
  let K : CochainComplex.Plus C := ⟨I.cochainComplex, 0, inferInstance⟩
  let a : (EtaSlice.singleC C).obj M ⟶ K := ObjectProperty.homMk I.ι'
  have ha : IsIso (Q.map a) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso C)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso I.ι')
  have hi : ∀ i, Injective (K.obj.X i) := fun i =>
    inferInstanceAs (Injective (I.cochainComplex.X i))
  have := EtaDerived.unitIso G K
  exact (homologyFunctor D n).mapIso
      ((derive G).mapIso ((EtaSlice.singleIso C).app M ≪≫ asIso (Q.map a)) ≪≫
        (asIso (G.rightDerivedFunctorPlusUnit.app K)).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app (G.mapCochainComplexPlus.obj K).obj ≪≫
    HomologicalComplex.homologyMapIso (compareComplex G I) n ≪≫
    (mapped G I).extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl

end

section
variable {X : Scheme.{u}} {A : Type (u+1)} [Category.{u} A] [Abelian A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)] {F : Sh X A}
    (I : InjectiveResolution F)

abbrev evalAt (U : X.Etale) := inclusion A X ⋙ atObject A U

def atIso (U : X.Etale) (n : ℕ) :
    ((classes A X n).obj F).obj (op U) ≅ (mapped (evalAt U (A := A)) I).homology n :=
  (atObject A U).mapIso (resolutionIso (inclusion A X) I n) ≪≫
    (((mapped (inclusion A X) I).sc n).mapHomologyIso (atObject A U)).symm

def restrictMap {U W : X.Etale} (f : W ⟶ U) :
    mapped (evalAt U (A := A)) I ⟶ mapped (evalAt W (A := A)) I :=
  (((evaluation _ A).map f.op).mapHomologicalComplex _).app (mapped (inclusion A X) I)

lemma atIso_natural {U W : X.Etale} (f : W ⟶ U) (n : ℕ) :
    ((classes A X n).obj F).map f.op ≫ (atIso I W n).hom =
      (atIso I U n).hom ≫ HomologicalComplex.homologyMap (restrictMap I f) n := by
  let τ := (evaluation X.Etaleᵒᵖ A).map f.op
  let S := (mapped (inclusion A X) I).sc n
  let e := resolutionIso (inclusion A X) I n
  change τ.app _ ≫ (atObject A W).map e.hom ≫ (S.mapHomologyIso (atObject A W)).inv =
    ((atObject A U).map e.hom ≫ (S.mapHomologyIso (atObject A U)).inv) ≫
      ShortComplex.homologyMap (S.mapNatTrans τ)
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (fun g => g ≫ (S.mapHomologyIso (atObject A W)).inv)
    (τ.naturality e.hom).symm
end
end GeoVolumeTwo.EtaCech
namespace GeoVolumeTwo.EtaCech

open Preadditive
section
variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
    {P : A} [Projective P]

lemma liftExact (K : CochainComplex A ℕ) (n : ℕ) (he : K.ExactAt (n+1))
    (x : P ⟶ K.X (n+1)) (hx : x ≫ K.d (n+1) (n+2) = 0) :
    ∃ y : P ⟶ K.X n, y ≫ K.d n (n+1) = x := by
  rw [HomologicalComplex.exactAt_iff' _ n _ (n+2) (by simp) (by simp)] at he
  exact ⟨he.liftFromProjective x hx, he.liftFromProjective_comp x hx⟩

variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
    [HasProducts.{u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)] {F : Sh X A}
    (I : InjectiveResolution F)

abbrev col (p : ℕ) : Sh X A ⥤ A :=
  rows V A ⋙ HomologicalComplex.eval A (.up ℕ) p

abbrev hor (M : Sh X A) (p : ℕ) :
    (col V p).obj M ⟶ (col V (p+1)).obj M :=
  ((rows V A).obj M).d p (p+1)

@[reassoc]
lemma square {M N : Sh X A} (f : M ⟶ N) (p : ℕ) :
    (col V p).map f ≫ hor V N p = hor V M p ≫ (col V (p+1)).map f :=
  ((rows V A).map f).comm _ _

@[reassoc (attr := simp)]
lemma hor_hor (M : Sh X A) (p : ℕ) :
    hor V M p ≫ hor V M (p+1) = 0 :=
  ((rows V A).obj M).d_comp_d _ _ _

@[reassoc]
lemma col_proj {M N : Sh X A} (f : M ⟶ N) (p : ℕ) (a : Fin (p+1) → ι) :
    (col V p).map f ≫ Pi.π (values V N p) a =
      Pi.π (values V M p) a ≫ f.hom.app (op (intersection V p a)) := by
  dsimp [col, rows, cechComplexFunctor]
  simp

instance colZero (p : ℕ) : (col V p (A := A)).PreservesZeroMorphisms := by
  unfold col
  infer_instance

lemma colMono {M N : Sh X A} (f : M ⟶ N) [Mono f] (p : ℕ) :
    Mono ((col V p).map f) := by
  constructor
  intro Z a b e
  apply Pi.hom_ext
  intro i
  have hm := (evalAt (intersection V p i) (A := A)).map_mono f
  apply (cancel_mono ((evalAt (intersection V p i) (A := A)).map f)).mp
  change _ ≫ f.hom.app _ = _ ≫ f.hom.app _
  erw [Category.assoc, Category.assoc, ← col_proj V f p i, ← Category.assoc, e, Category.assoc]

lemma colLift {M N T : Sh X A} (f : M ⟶ N) (g : N ⟶ T) (p : ℕ)
    (h : ∀ a, ∃ w, (ShortComplex.mk
      ((evalAt (intersection V p a) (A := A)).map f)
      ((evalAt (intersection V p a) (A := A)).map g) w).Exact)
    (x : P ⟶ (col V p).obj N) (hx : x ≫ (col V p).map g = 0) :
    ∃ y : P ⟶ (col V p).obj M, y ≫ (col V p).map f = x := by
  choose w hw using h
  have hz (a : Fin (p+1) → ι) :
      (x ≫ Pi.π (values V N p) a) ≫ g.hom.app (op (intersection V p a)) = 0 := by
    rw [Category.assoc, ← col_proj, ← Category.assoc, hx, zero_comp]
  refine ⟨Pi.lift (fun a => (hw a).liftFromProjective _ (hz a)), ?_⟩
  apply Pi.hom_ext
  intro a
  erw [Category.assoc, col_proj V f p a, Pi.lift_comp_π_assoc]
  exact (hw a).liftFromProjective_comp _ (hz a)


abbrev vert (p b : ℕ) := (col V p).map (I.cocomplex.d b (b+1))
abbrev inc (p : ℕ) := (col V p).map (I.ι.f 0)

lemma lift0 (p : ℕ) (x : P ⟶ (col V p).obj (I.cocomplex.X 0))
    (hx : x ≫ vert V I p 0 = 0) :
    ∃ y : P ⟶ (col V p).obj F, y ≫ inc V I p = x := by
  refine colLift V (I.ι.f 0) _ p ?_ x hx
  intro a
  let E := evalAt (intersection V p a) (A := A)
  have he := I.exact₀.map_of_mono_of_preservesKernel E
    (inferInstanceAs (Mono (I.ι.f 0))) (by dsimp [E]; infer_instance)
  exact ⟨_, he⟩

lemma liftPos (p b : ℕ)
    (h : ∀ a, IsZero (((classes A X (b+1)).obj F).obj (op (intersection V p a))))
    (x : P ⟶ (col V p).obj (I.cocomplex.X (b+1))) (hx : x ≫ vert V I p (b+1) = 0) :
    ∃ y : P ⟶ (col V p).obj (I.cocomplex.X b), y ≫ vert V I p b = x := by
  refine colLift V (I.cocomplex.d b (b+1)) _ p ?_ x hx
  intro a
  let K := mapped (evalAt (intersection V p a) (A := A)) I
  have he : K.ExactAt (b+1) := (K.exactAt_iff_isZero_homology _).mpr
    ((h a).of_iso (atIso I _ _).symm)
  rw [HomologicalComplex.exactAt_iff' _ b _ (b+2) (by simp) (by simp)] at he
  exact ⟨_,he⟩

@[reassoc (attr := simp)]
lemma inc_vert (p : ℕ) : inc V I p ≫ vert V I p 0 = 0 := by
  rw [inc, vert, ← Functor.map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero]

@[reassoc (attr := simp)]
lemma vert_vert (p b : ℕ) : vert V I p b ≫ vert V I p (b+1) = 0 := by
  unfold vert
  rw [← Functor.map_comp, HomologicalComplex.d_comp_d, Functor.map_zero]

@[reassoc]
lemma vert_hor (p b : ℕ) : vert V I p b ≫ hor V (I.cocomplex.X (b+1)) p =
    hor V (I.cocomplex.X b) p ≫ vert V I (p+1) b := square V _ _

@[reassoc]
lemma inc_hor (p : ℕ) : inc V I p ≫ hor V (I.cocomplex.X 0) p =
    hor V F p ≫ inc V I (p+1) := square V _ _

/-- Eliminate a cochain in column p+1 and row b on the diagonal of total degree q-1.
Its vertical differential is a horizontal boundary of a vertical boundary. -/
lemma staircase (q : ℕ)
    (low : ∀ b : ℕ, 0 < b → b < q → ∀ n a,
      IsZero (((classes A X b).obj F).obj (op (intersection V n a))))
    (bottom : (cochains V F.obj).ExactAt q)
    (rowsEx : ∀ b p : ℕ, (cochains V (I.cocomplex.X b).obj).ExactAt (p+1))
    (b p : ℕ) (hp : p+b+2 = q)
    (y : P ⟶ (col V (p+1)).obj (I.cocomplex.X b))
    (hy : y ≫ vert V I (p+1) b ≫ hor V (I.cocomplex.X (b+1)) (p+1) = 0) :
    ∃ t : P ⟶ (col V p).obj (I.cocomplex.X b),
      t ≫ hor V (I.cocomplex.X b) p ≫ vert V I (p+1) b = y ≫ vert V I (p+1) b := by
  induction b generalizing p with
  | zero =>
    rw [vert_hor, ← Category.assoc] at hy
    obtain ⟨x,hx⟩ := lift0 V I (p+2) _ hy
    have hz : x ≫ hor V F (p+2) = 0 := by
      have hm : Mono (inc V I (p+3)) := colMono V _ _
      rw [← cancel_mono (inc V I (p+3)), Category.assoc, ← inc_hor, ← Category.assoc, hx,
        Category.assoc, hor_hor, comp_zero, zero_comp]
    subst q
    obtain ⟨z,hz'⟩ := liftExact (cochains V F.obj) (p+1) bottom x hz
    change z ≫ hor V F (p+1) = x at hz'
    have he : (y - z ≫ inc V I (p+1)) ≫ hor V (I.cocomplex.X 0) (p+1) = 0 := by
      rw [sub_comp, Category.assoc, inc_hor, ← Category.assoc, hz', hx, sub_self]
    obtain ⟨t,ht⟩ := liftExact (cochains V (I.cocomplex.X 0).obj) p (rowsEx 0 p) _ he
    change t ≫ hor V (I.cocomplex.X 0) p = _ at ht
    exact ⟨t, by rw [← Category.assoc, ht, sub_comp, Category.assoc, inc_vert, comp_zero, sub_zero]⟩
  | succ b ih =>
    rw [vert_hor, ← Category.assoc] at hy
    obtain ⟨z,hz⟩ := liftPos V I (p+2) b (low _ (by omega) (by omega) _) _ hy
    have hh : z ≫ vert V I (p+2) b ≫ hor V (I.cocomplex.X (b+1)) (p+2) = 0 := by
      rw [← Category.assoc, hz, Category.assoc, hor_hor, comp_zero]
    obtain ⟨w,hw⟩ := ih (p+1) (by omega) z hh
    rw [hz, ← vert_hor, ← Category.assoc] at hw
    have he : (y - w ≫ vert V I (p+1) b) ≫ hor V (I.cocomplex.X (b+1)) (p+1) = 0 := by
      rw [sub_comp, hw, sub_self]
    obtain ⟨t,ht⟩ := liftExact (cochains V (I.cocomplex.X (b+1)).obj) p (rowsEx (b+1) p) _ he
    change t ≫ hor V (I.cocomplex.X (b+1)) p = _ at ht
    exact ⟨t, by rw [← Category.assoc, ht, sub_comp, Category.assoc, vert_vert, comp_zero, sub_zero]⟩

lemma correct (b : ℕ)
    (low : ∀ k : ℕ, 0 < k → k < b+1 → ∀ n a,
      IsZero (((classes A X k).obj F).obj (op (intersection V n a))))
    (bottom : (cochains V F.obj).ExactAt (b+1))
    (rowsEx : ∀ j p : ℕ, (cochains V (I.cocomplex.X j).obj).ExactAt (p+1))
    (y : P ⟶ (col V 0).obj (I.cocomplex.X b))
    (hy : y ≫ vert V I 0 b ≫ hor V (I.cocomplex.X (b+1)) 0 = 0) :
    ∃ t : P ⟶ (col V 0).obj (I.cocomplex.X b),
      t ≫ hor V (I.cocomplex.X b) 0 = 0 ∧ t ≫ vert V I 0 b = y ≫ vert V I 0 b := by
  rw [vert_hor, ← Category.assoc] at hy
  cases b with
  | zero =>
    obtain ⟨x,hx⟩ := lift0 V I 1 _ hy
    have hz : x ≫ hor V F 1 = 0 := by
      have hm : Mono (inc V I 2) := colMono V _ _
      rw [← cancel_mono (inc V I 2), Category.assoc, ← inc_hor, ← Category.assoc, hx,
        Category.assoc, hor_hor, comp_zero, zero_comp]
    obtain ⟨z,hz'⟩ := liftExact (cochains V F.obj) 0 bottom x hz
    change z ≫ hor V F 0 = x at hz'
    refine ⟨y - z ≫ inc V I 0, ?_, ?_⟩
    · rw [sub_comp, Category.assoc, inc_hor, ← Category.assoc, hz', hx, sub_self]
    · rw [sub_comp, Category.assoc, inc_vert, comp_zero, sub_zero]
  | succ b =>
    obtain ⟨z,hz⟩ := liftPos V I 1 b (low _ (by omega) (by omega) _) _ hy
    have hh : z ≫ vert V I 1 b ≫ hor V (I.cocomplex.X (b+1)) 1 = 0 := by
      rw [← Category.assoc, hz, Category.assoc, hor_hor, comp_zero]
    obtain ⟨w,hw⟩ := staircase V I _ low bottom rowsEx b 0 (by omega) z hh
    rw [hz, ← vert_hor, ← Category.assoc] at hw
    refine ⟨y - w ≫ vert V I 0 b, ?_, ?_⟩
    · rw [sub_comp, hw, sub_self]
    · rw [sub_comp, Category.assoc, vert_vert, comp_zero, sub_zero]

abbrev res (M : Sh X A) : M.obj.obj (op U) ⟶ (col V 0).obj M :=
  Pi.lift (f := values V M 0) (fun a : Fin (0+1) → ι => M.obj.map (∏ᶜ (V ∘ a) : Over U).hom.op)

@[reassoc]
lemma res_comp {M N : Sh X A} (f : M ⟶ N) :
    res V M ≫ (col V 0).map f = f.hom.app (op U) ≫ res V N := by
  apply Pi.hom_ext (f := values V N 0)
  intro a
  rw [Category.assoc, col_proj, res, Pi.lift_comp_π_assoc, Category.assoc, res, Pi.lift_comp_π]
  exact f.hom.naturality _

end

open HomologicalComplex ChainComplex

def augCokernel {B : Type*} [Category* B] [Abelian B] {K : ChainComplex B ℕ} {M : B}
    (f : K ⟶ (single₀ B).obj M) [QuasiIso f] :
    IsColimit (CokernelCofork.ofπ (f.f 0) (show K.d 1 0 ≫ f.f 0 = 0 by
      rw [← f.comm, single_obj_d, comp_zero])) := by
  refine IsColimit.ofIsoColimit (K.opcyclesIsCokernel 1 0 (by simp)) ?_
  refine Cofork.ext (K.isoHomologyι₀.symm ≪≫ isoOfQuasiIsoAt f 0 ≪≫
    singleObjHomologySelfIso _ _ _) ?_
  rw [← cancel_mono (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).inv,
    ← cancel_mono (isoHomologyι₀ _).hom]
  dsimp
  simp only [isoHomologyι₀_inv_naturality_assoc, p_opcyclesMap_assoc, single₀_obj_zero,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, isoHomologyι_inv_hom_id,
    singleObjHomologySelfIso_inv_homologyι, singleObjOpcyclesSelfIso_hom, single₀ObjXSelf,
    Iso.refl_inv, Category.id_comp]


open AlgebraicTopology
section
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
  {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
  [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  [HasColimitsOfSize.{u,u} A] [HasCoproducts.{u} (Sh X A)]
  {L : Type u ⥤ A} {D : A ⥤ Type u} (adj : L ⊣ D)
  (F : Sh X A)

abbrev aug (L : Type u ⥤ A) : (∐ summands V L 0) ⟶ (linearize L).obj U :=
  (AlternatingFaceMapComplex.ε.app (chains V L)).f 0

lemma pair_aug (x : (linearize L).obj U ⟶ F) :
    pair V adj F 0 (aug V L ≫ x) = evalGen adj F U x ≫ res V F := by
  apply Pi.hom_ext (f := values V F 0)
  intro a
  rw [pair_π, ← Category.assoc, Category.assoc (evalGen adj F U x), res, Pi.lift_comp_π]
  dsimp only [aug]
  erw [AlternatingFaceMapComplex.ε_app_f_zero]
  dsimp only [chains]
  erw [Sigma.ι_comp_desc]
  exact evalGen_left adj F (∏ᶜ (V ∘ a) : Over U).hom x

include adj in
lemma res_inj (h : resolution V L) {x y : gen L ⟶ F.obj.obj (op U)}
    (e : x ≫ res V F = y ≫ res V F) : x = y := by
  unfold resolution at h
  have hm : Epi (aug V L) :=
    epi_of_isColimit_cofork (augCokernel (AlternatingFaceMapComplex.ε.app (chains V L)))
  obtain ⟨x,rfl⟩ := (evalGen adj F U).surjective x
  obtain ⟨y,rfl⟩ := (evalGen adj F U).surjective y
  rw [← pair_aug, ← pair_aug] at e
  exact congrArg _ ((cancel_epi (aug V L)).mp ((pair V adj F 0).injective e))

include adj in
lemma res_closed (x : gen L ⟶ F.obj.obj (op U)) :
    x ≫ res V F ≫ hor V F 0 = 0 := by
  obtain ⟨x,rfl⟩ := (evalGen adj F U).surjective x
  rw [← Category.assoc, ← pair_aug]
  have hz : (complex V L).d 1 0 ≫ aug V L = 0 := by
    exact ((AlternatingFaceMapComplex.ε.app (chains V L)).comm 1 0).symm.trans
      (by erw [single_obj_d, comp_zero])
  erw [← pair_d, ← Category.assoc, hz, zero_comp, map_zero]

include adj in
lemma glue (h : resolution V L) (t : gen L ⟶ (col V 0).obj F) (ht : t ≫ hor V F 0 = 0) :
    ∃ x : gen L ⟶ F.obj.obj (op U), x ≫ res V F = t := by
  unfold resolution at h
  obtain ⟨t,rfl⟩ := (pair V adj F 0).surjective t
  have ht' : (complex V L).d 1 0 ≫ t = 0 := by
    apply (pair V adj F 1).injective
    rw [map_zero, pair_d]
    exact ht
  let c := augCokernel (AlternatingFaceMapComplex.ε.app (chains V L))
  let x := c.desc (CokernelCofork.ofπ t ht')
  have hx : aug V L ≫ x = t := c.fac _ WalkingParallelPair.one
  exact ⟨evalGen adj F U x, by rw [← pair_aug, hx]⟩
end

section
variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
    {L : Type u ⥤ A} {D : A ⥤ Type u} (adj : L ⊣ D)
    [HasProducts.{u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]

include adj in
lemma projective_gen
    (surj : ∀ {M N : A} (f : M ⟶ N) [Epi f], Function.Surjective (D.map f)) :
    Projective (gen L) where
  factors {M N} f e _ := by
    obtain ⟨x,hx⟩ := surj e (elements adj N f)
    obtain ⟨y,rfl⟩ := (elements adj M).surjective x
    exact ⟨y,(elements adj N).injective ((elements_comp adj y e).trans hx)⟩

include adj in
lemma mono_gen [D.Faithful] {M N : A} (f : M ⟶ N)
    (h : ∀ x : gen L ⟶ M, x ≫ f = 0 → x = 0) : Mono f := by
  constructor
  intro W a b he
  apply D.map_injective
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨t,rfl⟩ := (elements adj W).surjective x
  rw [← elements_comp, ← elements_comp]
  apply congrArg
  apply sub_eq_zero.mp
  apply h
  rw [sub_comp, Category.assoc, Category.assoc, he, sub_self]

variable {P : A} [Projective P]
lemma localBoundary (K : CochainComplex A ℕ) (b : ℕ)
    (x : P ⟶ K.cycles (b+1)) (hx : x ≫ K.homologyπ (b+1) = 0) :
    ∃ y : P ⟶ K.X b, y ≫ K.d b (b+1) = x ≫ K.iCycles (b+1) := by
  have he := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ b (b+1)))
    (K.homologyIsCokernel b (b+1) (by simp))
  refine ⟨he.liftFromProjective x hx, ?_⟩
  rw [← K.toCycles_i b (b+1), ← Category.assoc]
  exact congrArg (fun y => y ≫ K.iCycles (b+1)) (he.liftFromProjective_comp x hx)

variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)] {F : Sh X A}
    (I : InjectiveResolution F)

lemma localPrimitive (b : ℕ)
    (x : P ⟶ (mapped (evalAt U (A := A)) I).cycles (b+1))
    (hx : ∀ i, x ≫ (mapped (evalAt U (A := A)) I).homologyπ (b+1) ≫
      (atIso I U (b+1)).inv ≫ ((classes A X (b+1)).obj F).map (V i).hom.op = 0) :
    ∃ y : P ⟶ (col V 0).obj (I.cocomplex.X b),
      y ≫ vert V I 0 b =
        x ≫ (mapped (evalAt U (A := A)) I).iCycles (b+1) ≫ res V (I.cocomplex.X (b+1)) := by
  let K := mapped (evalAt U (A := A)) I
  let R := (classes A X (b+1)).obj F
  have h (a : Fin (0+1) → ι) :
      ∃ y : P ⟶ (I.cocomplex.X b).obj.obj (op (intersection V 0 a)),
        y ≫ (I.cocomplex.d b (b+1)).hom.app (op (intersection V 0 a)) =
          x ≫ K.iCycles (b+1) ≫ (I.cocomplex.X (b+1)).obj.map (∏ᶜ (V ∘ a) : Over U).hom.op := by
    let r := (∏ᶜ (V ∘ a) : Over U).hom
    let J := mapped (evalAt (intersection V 0 a) (A := A)) I
    let φ : K ⟶ J := restrictMap I r
    have hz : x ≫ K.homologyπ (b+1) ≫ (atIso I U (b+1)).inv ≫ R.map r.op = 0 := by
      have eq : (Pi.π (V ∘ a) 0).left ≫ (V (a 0)).hom = r := Over.w _
      rw [← eq, op_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
        ← Category.assoc]
      exact (congrArg (fun z => z ≫ R.map (Pi.π (V ∘ a) 0).left.op) (by
        simpa only [Category.assoc] using hx (a 0))).trans (zero_comp)
    have hφ : (x ≫ cyclesMap φ (b+1)) ≫ J.homologyπ (b+1) = 0 := by
      rw [Category.assoc, ← homologyπ_naturality]
      have e := atIso_natural I r (b+1)
      have he : homologyMap φ (b+1) =
          (atIso I U (b+1)).inv ≫ R.map r.op ≫ (atIso I _ (b+1)).hom := by
        rw [← cancel_epi (atIso I U (b+1)).hom, Iso.hom_inv_id_assoc]
        exact e.symm
      rw [he, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      simp only [Category.assoc, hz, zero_comp]
    obtain ⟨y,hy⟩ := localBoundary J b _ hφ
    rw [Category.assoc, cyclesMap_i] at hy
    exact ⟨y,hy⟩
  choose y hy using h
  refine ⟨Pi.lift (f := values V (I.cocomplex.X b) 0) y, ?_⟩
  apply Pi.hom_ext (f := values V (I.cocomplex.X (b+1)) 0)
  intro a
  rw [Category.assoc, vert, col_proj, Pi.lift_comp_π_assoc, Category.assoc,
    Category.assoc, res, Pi.lift_comp_π]
  exact hy a

variable [HasColimitsOfSize.{u,u} A] [HasCoproducts.{u} (Sh X A)]

include adj I in
lemma detection [D.Faithful] [Projective (gen L)] (h : resolution V L)
    (rowsEx : ∀ j p : ℕ, (cochains V (I.cocomplex.X j).obj).ExactAt (p+1)) :
    test V F := by
  intro q hq low bottom
  obtain _|b := q
  · exact (Nat.lt_irrefl 0 hq).elim
  let K := mapped (evalAt U (A := A)) I
  let R := (classes A X (b+1)).obj F
  let e := atIso I U (b+1)
  let f := Pi.lift (fun i => R.map (V i).hom.op)
  change Mono f
  apply mono_gen adj
  intro t ht
  let x := Projective.factorThru (t ≫ e.hom) (K.homologyπ (b+1))
  have hx : x ≫ K.homologyπ (b+1) = t ≫ e.hom := Projective.factorThru_comp _ _
  have hk (i : ι) : x ≫ K.homologyπ (b+1) ≫ e.inv ≫ R.map (V i).hom.op = 0 := by
    rw [← Category.assoc, hx, Category.assoc, Iso.hom_inv_id_assoc]
    have hv := congrArg (fun z => z ≫ Pi.π (fun i => R.obj (op (V i).left)) i) ht
    dsimp only [f] at hv
    rwa [Category.assoc, Pi.lift_comp_π, zero_comp] at hv
  obtain ⟨y,hy⟩ := localPrimitive V I b x hk
  have hy' : y ≫ vert V I 0 b ≫ hor V (I.cocomplex.X (b+1)) 0 = 0 := by
    rw [← Category.assoc, hy, ← Category.assoc, Category.assoc]
    exact res_closed V adj _ _
  obtain ⟨s,hs,hs'⟩ := correct V I b low bottom rowsEx y hy'
  obtain ⟨z,hz⟩ := glue V adj _ h s hs
  have he : z ≫ K.d b (b+1) = x ≫ K.iCycles (b+1) := by
    apply res_inj V adj (I.cocomplex.X (b+1)) h
    change (z ≫ (I.cocomplex.d b (b+1)).hom.app (op U)) ≫ _ = _
    rw [Category.assoc, ← res_comp, ← Category.assoc, hz]
    exact (hs'.trans hy).trans (Category.assoc _ _ _).symm
  have hcycle : z ≫ K.toCycles b (b+1) = x := by
    rw [← cancel_mono (K.iCycles (b+1)), Category.assoc, K.toCycles_i, he]
  rw [← cancel_mono e.hom, ← hx, ← hcycle, Category.assoc,
    K.toCycles_comp_homologyπ, comp_zero, zero_comp]
end

attribute [local instance] GeoVolumeTwo.Etale.Cech.coproducts

theorem restrictionAb : Specs.GeoVolumeTwo.EtaCech.restrictionAb.{u} := by
  intro X F U ι V h
  have : Projective (gen AddCommGrpCat.free.{u}) :=
    projective_gen AddCommGrpCat.adj fun f _ => (AddCommGrpCat.epi_iff_surjective f).mp inferInstance
  let I := InjectiveResolution.of F
  exact detection AddCommGrpCat.adj V I (chainsAb X V h)
    (fun j p => rowsAb X (I.cocomplex.X j) V h _ (Nat.succ_pos p))

theorem restrictionMod : Specs.GeoVolumeTwo.EtaCech.restrictionMod.{u} := by
  intro R _ X F U ι V h
  have : Projective (gen (ModuleCat.free R)) :=
    projective_gen (ModuleCat.adj R) fun f _ => (ModuleCat.epi_iff_surjective f).mp inferInstance
  let I := InjectiveResolution.of F
  exact detection (ModuleCat.adj R) V I (chainsMod R X V h)
    (fun j p => rowsMod R X (I.cocomplex.X j) V h _ (Nat.succ_pos p))

theorem acyclicAb : Specs.GeoVolumeTwo.EtaCech.acyclicAb.{u} :=
  fun X F => inductionAb X F (restrictionAb X F)

theorem acyclicMod : Specs.GeoVolumeTwo.EtaCech.acyclicMod.{u} :=
  fun R _ X F => inductionMod R X F (restrictionMod R X F)

end GeoVolumeTwo.EtaCech
namespace GeoVolumeTwo.EtaCech
open HomologicalComplex
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts
section
variable {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    {L : Type u ⥤ A} {D : A ⥤ Type u} (adj : L ⊣ D)

include adj in
lemma freeMono {B C : Type u} (f : B ⟶ C) [Mono f] : Mono (L.map f) := by
  let a := adj.homEquiv B (L.obj B) (𝟙 _)
  let b := adj.homEquiv C (L.obj B) 0
  let c : C ⟶ D.obj (L.obj B) := ↾(Function.extend f a b)
  have he : L.map f ≫ (adj.homEquiv _ _).symm c = 𝟙 _ := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
    ext x
    exact (mono_iff_injective f).mp inferInstance |>.extend_apply a b x
  exact mono_of_mono_fac he

include adj in
lemma injective_restriction {X : Scheme.{u}} {Y Z : X.Etale} (f : Y ⟶ Z) [Mono f]
    [HasCoproducts.{u} (Sh X A)] (J : Sh X A) [Injective J] [D.Faithful] : Epi (J.obj.map f.op) := by
  have hL : L.PreservesMonomorphisms := ⟨fun g _ => freeMono adj g⟩
  have : Mono ((linearize L).map f) := by
    dsimp [linearize]
    apply Functor.map_mono
  have hs : Function.Surjective (D.map (J.obj.map f.op)) := by
    intro x
    obtain ⟨x,rfl⟩ := (elements adj _).surjective x
    obtain ⟨x,rfl⟩ := (evalGen adj J Y).surjective x
    let y := Injective.factorThru x ((linearize L).map f)
    refine ⟨elements adj _ (evalGen adj J Z y), ?_⟩
    rw [← elements_comp, ← evalGen_left, show (linearize L).map f ≫ y = x from
      Injective.comp_factorThru _ _]
  have : Epi (D.map (J.obj.map f.op)) := (epi_iff_surjective _).mpr hs
  exact D.epi_of_epi_map this

end
section
variable {X : Scheme.{u}} {U Y Z : X.Etale} (f : Y ⟶ U) (g : Z ⟶ U)
    [Mono f] [Mono g]
    (h : Set.range f.left ∪ Set.range g.left = Set.univ)

include h in
lemma mvPull {A : Type (u+1)} [Category.{u} A] (J : Sh X A) :
    IsPullback (J.obj.map f.op) (J.obj.map g.op)
      (J.obj.map (pullback.fst f g).op) (J.obj.map (pullback.snd f g).op) := by
  have hc : Sieve.ofTwoArrows f g ∈ X.smallEtaleTopology U := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    apply Set.eq_univ_of_forall
    intro x
    rcases h.ge (Set.mem_univ x) with hx|hx
    · exact Set.mem_iUnion.mpr ⟨WalkingPair.left,hx⟩
    · exact Set.mem_iUnion.mpr ⟨WalkingPair.right,hx⟩
  let sq : Square X.Etale :=
    { f₁₂ := pullback.fst f g, f₁₃ := pullback.snd f g, f₂₄ := f, f₃₄ := g,
      fac := pullback.condition }
  let S := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (J := X.smallEtaleTopology) sq (IsPullback.of_hasPullback f g) hc
  exact S.sheafCondition_of_sheaf J
end


section
variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C]
  {W X Y Z : B} {p : W ⟶ X} {q : W ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ Z}
  (h : CommSq p q r s) (G : B ⥤ C) [G.Additive]
  {W' X' Y' Z' : C} {p' : W' ⟶ X'} {q' : W' ⟶ Y'} {r' : X' ⟶ Z'} {s' : Y' ⟶ Z'}
  (h' : CommSq p' q' r' s')

def mvIso (w : W' ≅ G.obj W) (x : X' ≅ G.obj X) (y : Y' ≅ G.obj Y) (z : Z' ≅ G.obj Z)
    (ep : p' ≫ x.hom = w.hom ≫ G.map p)
    (eq : q' ≫ y.hom = w.hom ≫ G.map q)
    (er : r' ≫ z.hom = x.hom ≫ G.map r)
    (es : s' ≫ z.hom = y.hom ≫ G.map s) :
    h'.shortComplex' ≅ h.shortComplex'.map G := by
  refine ShortComplex.isoMk w (biprod.mapIso x y ≪≫ (G.mapBiprod X Y).symm) z ?_ ?_
  · dsimp only [ShortComplex.map_f, CommSq.shortComplex'_f, Iso.trans_hom, Iso.symm_hom]
    rw [← cancel_mono (G.mapBiprod X Y).hom, Category.assoc, biprod.map_lift_mapBiprod]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    ext <;> simp [biprod.mapIso, ep, eq]
  · dsimp only [ShortComplex.map_g, CommSq.shortComplex'_g, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, biprod.mapBiprod_inv_map_desc, G.map_neg]
    apply biprod.hom_ext' <;> simp [biprod.mapIso, er, es]
end

section
variable {X : Scheme.{u}} {A : Type (u+1)} [Category.{u} A] [Abelian A]
  [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  {U Y Z : X.Etale} (f : Y ⟶ U) (g : Z ⟶ U)
  {F : Sh X A} (I : InjectiveResolution F)

theorem cSquare :
    CommSq (restrictMap I f) (restrictMap I g)
      (restrictMap I (pullback.fst f g)) (restrictMap I (pullback.snd f g)) := by
  constructor
  ext n : 1
  change (I.cocomplex.X n).obj.map f.op ≫ (I.cocomplex.X n).obj.map (pullback.fst f g).op =
    (I.cocomplex.X n).obj.map g.op ≫ (I.cocomplex.X n).obj.map (pullback.snd f g).op
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, pullback.condition]

variable [Mono f] [Mono g] [HasProducts.{u} A] [HasCoproducts.{u} (Sh X A)]
  {L : Type u ⥤ A} {D : A ⥤ Type u} (adj : L ⊣ D) [D.Faithful]
  (h : Set.range f.left ∪ Set.range g.left = Set.univ)

include adj h in
lemma mvSES : (cSquare f g I).shortComplex'.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let J := I.cocomplex.X n
  have hp := mvPull f g h J
  let e := mvIso (cSquare f g I) (eval A (.up ℕ) n) hp.toCommSq
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
  apply ShortComplex.shortExact_of_iso e
  have he := injective_restriction adj (pullback.fst f g) J
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel hp.toCommSq.shortComplex' hp.isLimitKernelFork)
    hp.mono_shortComplex'_f ?_
  exact epi_of_epi_fac (biprod.inl_desc (J.obj.map (pullback.fst f g).op)
    (-(J.obj.map (pullback.snd f g).op)))
end

section
variable {X : Scheme.{u}} {A : Type (u+1)} [Category.{u} A] [Abelian A]
  [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
  {U Y Z : X.Etale} (f : Y ⟶ U) (g : Z ⟶ U)
  {F : Sh X A} (I : InjectiveResolution F)

theorem hSquare (F : Sh X A) (n : ℕ) :
    let P := (classes A X n).obj F
    CommSq (P.map f.op) (P.map g.op) (P.map (pullback.fst f g).op)
      (P.map (pullback.snd f g).op) := by
  intro P
  constructor
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, pullback.condition]

def seqIso (n : ℕ) :
    (hSquare f g F n).shortComplex' ≅
      (cSquare f g I).shortComplex'.map (homologyFunctor A (.up ℕ) n) :=
  mvIso (cSquare f g I) (homologyFunctor A (.up ℕ) n) (hSquare f g F n)
    (atIso I U n) (atIso I Y n) (atIso I Z n) (atIso I _ n)
    (atIso_natural I f n) (atIso_natural I g n)
    (atIso_natural I _ n) (atIso_natural I _ n)

end

section
variable {A : Type*} [Category* A] [Abelian A]
  {S : ShortComplex (CochainComplex A ℕ)} (hs : S.ShortExact)
  (T : ℕ → ShortComplex A)
  (e : ∀ n, T n ≅ S.map (homologyFunctor A (.up ℕ) n))

include hs e in
lemma mvLong :
    Mono (T 0).f ∧ ∀ n, ∃ δ : (T n).X₃ ⟶ (T (n+1)).X₁,
      (∃ h, (ShortComplex.mk (T n).f (T n).g h).Exact) ∧ (∃ h, (ShortComplex.mk (T n).g δ h).Exact) ∧
      (∃ h, (ShortComplex.mk δ (T (n+1)).f h).Exact) := by
  have := hs.mono_f
  constructor
  · have hm := mono_homologyMap_of_mono_of_not_rel S.f 0 (fun i => by change ¬i+1=0; omega)
    have : Mono ((S.map (homologyFunctor A (.up ℕ) 0)).f) := hm
    apply mono_of_mono_fac ((e 0).hom.comm₁₂.symm)
  intro n
  let d := hs.δ n (n+1) rfl
  let δ := (e n).hom.τ₃ ≫ d ≫ (e (n+1)).inv.τ₁
  refine ⟨δ, ⟨(T n).zero, (ShortComplex.exact_iff_of_iso (e n)).mpr (hs.homology_exact₂ n)⟩, ?_, ?_⟩
  · have w : (T n).g ≫ δ = 0 := by
      unfold δ
      rw [← Category.assoc, ← (e n).hom.comm₂₃, Category.assoc]
      change _ ≫ homologyMap S.g n ≫ hs.δ n (n+1) rfl ≫ _ = _
      rw [hs.comp_δ_assoc, zero_comp, comp_zero]
    refine ⟨w, (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      (ShortComplex.π₂.mapIso (e n)) (ShortComplex.π₃.mapIso (e n)) (ShortComplex.π₁.mapIso (e (n+1)))
      (e n).hom.comm₂₃ ?_)).mpr (hs.homology_exact₃ n (n+1) rfl)⟩
    simp [δ, d]
    erw [show (e (n+1)).inv.τ₁ ≫ (e (n+1)).hom.τ₁ = 𝟙 _ from (ShortComplex.π₁.mapIso (e (n+1))).inv_hom_id, Category.comp_id]
  · have w : δ ≫ (T (n+1)).f = 0 := by
      unfold δ
      rw [Category.assoc, Category.assoc, (e (n+1)).inv.comm₁₂]
      change _ ≫ hs.δ n (n+1) rfl ≫ homologyMap S.f (n+1) ≫ _ = _
      rw [hs.δ_comp_assoc, zero_comp, comp_zero]
    refine ⟨w, (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      (ShortComplex.π₃.mapIso (e n)) (ShortComplex.π₁.mapIso (e (n+1))) (ShortComplex.π₂.mapIso (e (n+1)))
      ?_ (e (n+1)).hom.comm₁₂)).mpr (hs.homology_exact₁ n (n+1) rfl)⟩
    simp [δ, d]
    erw [show (e (n+1)).inv.τ₁ ≫ (e (n+1)).hom.τ₁ = 𝟙 _ from (ShortComplex.π₁.mapIso (e (n+1))).inv_hom_id, Category.comp_id]
end

attribute [local instance] GeoVolumeTwo.Etale.Cech.coproducts
theorem mayerVietorisAb : Specs.GeoVolumeTwo.EtaCech.mayerVietorisAb.{u} := by
  intro X F U Y Z f g _ _ h
  let I := InjectiveResolution.of F
  exact mvLong (mvSES f g I AddCommGrpCat.adj h)
    (hSquare f g F · |>.shortComplex') (seqIso f g I)

theorem mayerVietorisMod : Specs.GeoVolumeTwo.EtaCech.mayerVietorisMod.{u} := by
  intro R _ X F U Y Z f g _ _ h
  let I := InjectiveResolution.of F
  exact mvLong (mvSES f g I (ModuleCat.adj R) h)
    (hSquare f g F · |>.shortComplex') (seqIso f g I)

end GeoVolumeTwo.EtaCech
namespace GeoVolumeTwo.EtaCech

open HomologicalComplex HomologicalComplex₂ Preadditive
namespace Total
section
variable {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasCoproducts.{0} A]
    (K : HomologicalComplex₂ A (.up ℕ) (.up ℕ))

abbrev tot := K.total (.up ℕ)
abbrev incl (b p n : ℕ) (e : b+p = n) := K.ιTotal (.up ℕ) b p n e

def proj (b p n : ℕ) : (tot K).X n ⟶ (K.X b).X p :=
  K.totalDesc (c₁₂ := .up ℕ) fun i j _ =>
    if h : i = b ∧ j = p then eqToHom (by rw [h.1,h.2]) else 0

@[reassoc (attr := simp)]
lemma incl_proj (b p n : ℕ) (e : b+p=n) :
    incl K b p n e ≫ proj K b p n = 𝟙 _ := by
  simp [incl,proj]

@[reassoc]
lemma incl_other {i j b p n : ℕ} (e : i+j=n) (h : j ≠ p) :
    incl K i j n e ≫ proj K b p n = 0 := by
  simp [incl,proj,h]

abbrev sign (b : ℕ) := (ComplexShape.up ℕ).ε b

lemma incl_d (b p n : ℕ) (e : b+p=n) :
    incl K b p n e ≫ (tot K).d n (n+1) =
      (K.d b (b+1)).f p ≫ incl K (b+1) p (n+1) (by omega) +
      sign b • ((K.X b).d p (p+1) ≫ incl K b (p+1) (n+1) (by omega)) := by
  change K.ιTotal _ _ _ _ _ ≫ (K.D₁ _ _ _ + K.D₂ _ _ _) = _
  rw [comp_add, ι_D₁, ι_D₂, K.d₁_eq _ (i₁' := b+1) rfl _ _
    (by change b+1+p=n+1; omega), K.d₂_eq _ _ (i₂' := p+1) rfl _
    (by change b+(p+1)=n+1; omega)]
  rw [show ComplexShape.ε₁ (.up ℕ) (.up ℕ) (.up ℕ) (b,p) = 1 from rfl, one_smul]
  rfl

variable {P : A} {n : ℕ}
/-- The map only uses summands with Čech index at most p. -/
def Bound (x : P ⟶ (tot K).X n) (p : ℕ) : Prop :=
  ∀ {Z : A} (f : (tot K).X n ⟶ Z),
    (∀ i j (e : i+j=n), j ≤ p → incl K i j n e ≫ f = 0) → x ≫ f = 0

lemma bound_all (x : P ⟶ (tot K).X n) : Bound K x n := by
  intro Z f h
  have hf : f = 0 := by
    apply HomologicalComplex₂.total.hom_ext
    intro i j e
    change i+j=n at e
    rw [comp_zero]
    exact h i j e (by omega)
  rw [hf,comp_zero]

lemma top_closed {p b : ℕ} (e : b+p=n) (x : P ⟶ (tot K).X n) (hx : Bound K x p)
    (hd : Bound K (x ≫ (tot K).d n (n+1)) 0) :
    (x ≫ proj K b p n) ≫ (K.X b).d p (p+1) = 0 := by
  let f := (tot K).d n (n+1) ≫ proj K b (p+1) (n+1)
  have he : x ≫ f = 0 := by
    unfold f
    rw [← Category.assoc]
    exact hd _ (fun i j he hj => incl_other K he (by omega))
  have eq := hx (f - proj K b p n ≫ (sign b • (K.X b).d p (p+1))) (by
    intro i j h hj
    dsimp only [f]
    rw [comp_sub, ← Category.assoc, incl_d, add_comp, Linear.units_smul_comp,
      Category.assoc, incl_other K _ (by omega), comp_zero, zero_add, Category.assoc]
    by_cases h' : j=p
    · subst j
      obtain rfl : i=b := by omega
      rw [incl_proj, Category.comp_id, incl_proj_assoc, sub_self]
    · rw [incl_other K _ (by omega), comp_zero, smul_zero, incl_other_assoc K _ h',
        zero_comp, sub_self])
  rw [comp_sub, he, zero_sub, neg_eq_zero, ← Category.assoc, Linear.comp_units_smul] at eq
  exact (smul_eq_zero_iff_eq _).mp eq

lemma lower {b p : ℕ} (x : P ⟶ (tot K).X (b+p+1)) (hx : Bound K x (p+1))
    (w : P ⟶ (K.X b).X p) (hw : w ≫ (K.X b).d p (p+1) = x ≫ proj K b (p+1) (b+p+1)) :
    Bound K (x - (sign b • (w ≫ incl K b p (b+p) rfl)) ≫ (tot K).d (b+p) (b+p+1)) p := by
  intro Z f hf
  have eq := hx (f - proj K b (p+1) (b+p+1) ≫ incl K b (p+1) (b+p+1) rfl ≫ f) (by
    intro i j e hj
    rw [comp_sub]
    by_cases h : j=p+1
    · subst j
      obtain rfl : i=b := by omega
      rw [incl_proj_assoc, sub_self]
    · rw [hf i j e (by omega), incl_other_assoc K _ h, zero_comp, sub_self])
  rw [comp_sub, sub_eq_zero, ← Category.assoc, ← hw] at eq
  rw [sub_comp, eq, Linear.units_smul_comp, Category.assoc w (incl K b p _ _), incl_d]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, comp_add, add_comp, Category.assoc,
    hf _ _ _ le_rfl, comp_zero, zero_add, smul_smul, Int.units_mul_self, one_smul, sub_self]

lemma at_zero (x : P ⟶ (tot K).X n) (hx : Bound K x 0) :
    x ≫ proj K n 0 n ≫ incl K n 0 n rfl = x := by
  have e := hx (proj K n 0 n ≫ incl K n 0 n rfl - 𝟙 _) (by
    intro i j hij hj
    obtain rfl : j = 0 := by omega
    obtain rfl : i = n := by omega
    rw [comp_sub, incl_proj_assoc, Category.comp_id, sub_self])
  rwa [comp_sub, Category.comp_id, sub_eq_zero] at e

lemma reduce [Projective P]
    (h : ∀ i j, (K.X i).ExactAt (j+1))
    (x : P ⟶ (tot K).X n) (hd : Bound K (x ≫ (tot K).d n (n+1)) 0) :
    ∃ z : P ⟶ (K.X n).X 0, z ≫ (K.X n).d 0 1 = 0 ∧
      (z ≫ incl K n 0 n rfl) ≫ (tot K).d n (n+1) = x ≫ (tot K).d n (n+1) ∧
      (z ≫ incl K n 0 n rfl) ≫ (tot K).pOpcycles n = x ≫ (tot K).pOpcycles n := by
  let m := n
  have hm : n = m := rfl
  have hx : Bound K x m := hm ▸ bound_all K x
  have hmn : m ≤ n := hm.ge
  clear hm
  clear_value m
  induction m generalizing x with
  | zero =>
    have e := at_zero K x hx
    rw [← Category.assoc] at e
    exact ⟨_,top_closed K (b := n) rfl x hx hd,by erw [e],by erw [e]⟩
  | succ p ih =>
    obtain ⟨b,hb⟩ : ∃ b, n = b+p+1 := ⟨n-(p+1),by omega⟩
    subst n
    obtain ⟨w,hw⟩ := liftExact (K.X b) p (h b p) _ (top_closed K (b := b) rfl x hx hd)
    let u := sign b • (w ≫ incl K b p (b+p) rfl)
    let y := x - u ≫ (tot K).d (b+p) (b+p+1)
    have hy : y ≫ (tot K).d _ (b+p+2) = x ≫ (tot K).d _ (b+p+2) := by
      unfold y
      rw [sub_comp, Category.assoc, d_comp_d, comp_zero, sub_zero]
    obtain ⟨z,hz,hz',hz''⟩ := ih y (hy.symm ▸ hd) (lower K x hx w hw) (by omega)
    refine ⟨z,hz,hz'.trans hy,hz''.trans ?_⟩
    unfold y
    rw [sub_comp, Category.assoc, d_pOpcycles, comp_zero, sub_zero]
end

section
variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
  {P : A} [Projective P] {C T : CochainComplex A ℕ} (a : C ⟶ T)

def Reduction {P : A} : Prop :=
  ∀ (n : ℕ) (x : P ⟶ T.X n) (y : P ⟶ C.X (n+1)),
    x ≫ T.d n (n+1) = y ≫ a.f (n+1) →
    ∃ z : P ⟶ C.X n, z ≫ C.d n (n+1) = y ∧
      (z ≫ a.f n) ≫ T.pOpcycles n = x ≫ T.pOpcycles n

lemma hom_surj (red : Reduction (P := P) a) (n : ℕ) (x : P ⟶ T.homology n) :
    ∃ y : P ⟶ C.homology n, y ≫ homologyMap a n = x := by
  let t := Projective.factorThru x (T.homologyπ n)
  have ht : t ≫ T.homologyπ n = x := Projective.factorThru_comp _ _
  obtain ⟨z,hz,he⟩ := red n (t ≫ T.iCycles n) 0
    (by rw [Category.assoc, iCycles_d, comp_zero, zero_comp])
  refine ⟨C.liftCycles z (n+1) (by simp) hz ≫ C.homologyπ n, ?_⟩
  rw [← cancel_mono (T.homologyι n), Category.assoc, Category.assoc, homologyπ_naturality_assoc,
    homology_π_ι, cyclesMap_i_assoc, liftCycles_i_assoc,
    ← Category.assoc, he, Category.assoc, ← homology_π_ι, ← Category.assoc, ht]

variable [HasProducts.{u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
lemma hom_inj (red : Reduction (P := P) a)
    (inj : ∀ n (x y : P ⟶ C.X n), x ≫ a.f n = y ≫ a.f n → x = y)
    (n : ℕ) (x : P ⟶ C.homology n) (hx : x ≫ homologyMap a n = 0) : x = 0 := by
  let t := Projective.factorThru x (C.homologyπ n)
  have ht : t ≫ C.homologyπ n = x := Projective.factorThru_comp _ _
  have he : (t ≫ cyclesMap a n) ≫ T.homologyπ n = 0 := by
    rw [Category.assoc, ← homologyπ_naturality, ← Category.assoc, ht, hx]
  cases n with
  | zero =>
    have h : t ≫ cyclesMap a 0 = 0 := (cancel_mono (T.homologyπ 0)).mp (by rw [he,zero_comp])
    have h' : t ≫ C.iCycles 0 = 0 := by
      apply inj
      rw [Category.assoc, ← cyclesMap_i, ← Category.assoc, h, zero_comp, zero_comp]
    have h'' : t = 0 := (cancel_mono (C.iCycles 0)).mp (by rw [h',zero_comp])
    exact ht.symm.trans (by rw [h'',zero_comp])
  | succ n =>
    obtain ⟨w,hw⟩ := localBoundary T n _ he
    rw [Category.assoc, cyclesMap_i, ← Category.assoc] at hw
    obtain ⟨z,hz,_⟩ := red n w _ hw
    have hz' : z ≫ C.toCycles n (n+1) = t := by
      rw [← cancel_mono (C.iCycles (n+1)), Category.assoc, toCycles_i, hz]
    exact ht.symm.trans (by rw [← hz', Category.assoc, toCycles_comp_homologyπ, comp_zero])

end

section
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
    {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
    [HasCoproducts.{0} A] [HasColimitsOfSize.{u,u} A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    [HasCoproducts.{u} (Sh X A)] {F : Sh X A} (I : InjectiveResolution F)
    {L : Type u ⥤ A} {D : A ⥤ Type u} (adj : L ⊣ D) [D.Faithful]

include adj in
lemma res_hor (M : Sh X A) : res V M ≫ hor V M 0 = 0 := by
  apply D.map_injective
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨x,rfl⟩ := (elements adj _).surjective x
  rw [← elements_comp, ← elements_comp, res_closed V adj, comp_zero]

abbrev globalComplex := mapped (evalAt U (A := A)) I
abbrev DC := doubleComplex V I
abbrev target := tot (DC V I)
abbrev entry (n : ℕ) : (globalComplex (U := U) I).X n ⟶ (target V I).X n :=
  res V (I.cocomplex.X n) ≫ incl (DC V I) n 0 n rfl

include adj in
lemma entry_comm (n : ℕ) :
    entry V I n ≫ (target V I).d n (n+1) =
      (globalComplex (U := U) I).d n (n+1) ≫ entry V I (n+1) := by
  unfold entry target
  rw [Category.assoc, incl_d, comp_add, Linear.comp_units_smul]
  erw [← Category.assoc, res_comp V (I.cocomplex.d n (n+1)), ← Category.assoc (res V _) ((DC V I).X n |>.d 0 1), res_hor V adj (I.cocomplex.X n),
    zero_comp, smul_zero, add_zero, Category.assoc]
  rfl

def inclusionMap (adj : L ⊣ D) :
    globalComplex (U := U) I ⟶ target V I where
  f := entry V I
  comm' := by
    rintro i _ (rfl : i+1 = _)
    exact entry_comm V I adj i

include adj in
lemma entry_inj (h : resolution V L) (n : ℕ)
    (x y : gen L ⟶ (globalComplex (U := U) I).X n)
    (he : x ≫ entry V I n = y ≫ entry V I n) : x = y := by
  have ht := congrArg (fun z => z ≫ proj (DC V I) n 0 n) he
  simp only [entry,Category.assoc,incl_proj] at ht
  erw [Category.comp_id] at ht
  exact res_inj V adj _ h ht

lemma reduction [Projective (gen L)] (h : resolution V L)
    (rowsEx : ∀ i j, (cochains V (I.cocomplex.X i).obj).ExactAt (j+1)) :
    Reduction (P := gen L) (inclusionMap V I adj) := by
  intro n x y e
  have hd : Bound (DC V I) (x ≫ (target V I).d n (n+1)) 0 := by
    rw [e]
    intro Z f hf
    change (y ≫ res V _ ≫ incl (DC V I) (n+1) 0 (n+1) rfl) ≫ f = 0
    rw [Category.assoc, Category.assoc, hf _ 0 _ le_rfl, comp_zero, comp_zero]
  obtain ⟨z,hz,hdz,hpz⟩ := reduce (DC V I) rowsEx x hd
  obtain ⟨w,hw⟩ := glue V adj (I.cocomplex.X n) h z hz
  subst z
  rw [Category.assoc w] at hdz hpz
  change (w ≫ entry V I n) ≫ (target V I).d n (n+1) = _ at hdz
  refine ⟨w,entry_inj V I adj h (n+1) _ _ ?_,hpz⟩
  rw [Category.assoc, ← entry_comm V I adj, ← Category.assoc, hdz]
  exact e


include adj in
lemma computation [Projective (gen L)] (h : resolution V L)
    (rowsEx : ∀ (J : Sh X A) [Injective J] (p : ℕ), (cochains V J.obj).ExactAt (p+1)) :
    computes V F := by
  intro I n
  let a := inclusionMap V I adj
  have hr := reduction V I adj h (fun i => rowsEx (I.cocomplex.X i))
  have hm : Mono (homologyMap a n) :=
    mono_gen adj _ (hom_inj a hr (entry_inj V I adj h) n)
  have hs : Function.Surjective (D.map (homologyMap a n)) := by
    intro x
    obtain ⟨x,rfl⟩ := (elements adj _).surjective x
    obtain ⟨y,hy⟩ := hom_surj a hr n x
    exact ⟨elements adj _ y, (elements_comp adj y _).symm.trans (congrArg _ hy)⟩
  have he : Epi (homologyMap a n) := D.epi_of_epi_map ((epi_iff_surjective _).mpr hs)
  have := isIso_of_mono_of_epi (homologyMap a n)
  exact ⟨(asIso (homologyMap a n)).symm ≪≫ (atIso I U n).symm⟩

end
end Total
attribute [local instance] GeoVolumeTwo.Etale.Cech.coproducts
theorem totalAb : Specs.GeoVolumeTwo.EtaCech.totalAb.{u} := by
  intro X F U ι V h
  have : Projective (gen AddCommGrpCat.free.{u}) :=
    projective_gen AddCommGrpCat.adj fun f _ => (AddCommGrpCat.epi_iff_surjective f).mp inferInstance
  exact Total.computation V AddCommGrpCat.adj (chainsAb X V h)
    (fun J _ p => rowsAb X J V h _ (Nat.succ_pos p))

theorem totalMod : Specs.GeoVolumeTwo.EtaCech.totalMod.{u} := by
  intro R _ X F U ι V h
  have : Projective (gen (ModuleCat.free R)) :=
    projective_gen (ModuleCat.adj R) fun f _ => (ModuleCat.epi_iff_surjective f).mp inferInstance
  exact Total.computation V (ModuleCat.adj R) (chainsMod R X V h)
    (fun J _ p => rowsMod R X J V h _ (Nat.succ_pos p))
end GeoVolumeTwo.EtaCech
