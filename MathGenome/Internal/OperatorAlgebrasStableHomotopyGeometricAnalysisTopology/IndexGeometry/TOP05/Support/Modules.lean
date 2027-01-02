import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Limits
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Adjunction.Whiskering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Modules
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrthogonalMonoidAxiom
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredBordism
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ModuleStability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredInversion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Localization

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.Modules
open TriangleSpec TelescopeSpec ModulesSpec
open ModuleStabilitySpec (exactTel)
open StructuredInversionSpec (stage tower)
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type v} [Category.{w} C]

theorem shiftedFree [Preadditive C] : ModulesSpec.shiftedFree.{u} (C := C) := by
  intro p F U add adj
  have := adj.left_adjoint_additive
  refine ⟨Triangles.sphereSeq,rfl,fun j => ⟨Triangles.P j,⟨Triangles.πfac j⟩,?_⟩⟩
  obtain ⟨e,h⟩ := DegreeLocalization.represent.{u} j
  refine ⟨fun M => (adj.homAddEquiv (DegreeLocalization.sphere j) M).trans (e (U.obj M)),?_⟩
  intro M N f a
  simp only [AddEquiv.trans_apply,Adjunction.homAddEquiv_apply,adj.homEquiv_naturality_right,h]

variable {T : C ⥤ C} (x : 𝟭 C ⟶ T) (A : C)

lemma transition (i : J.{u}) :
    (tower x A).map (step i) = x.app (stage T A i.down) :=
  Functor.ofSequence_map_homOfLE_succ (X := stage T A) (fun n => x.app (stage T A n)) _

lemma pre (central : ∀ M, T.map (x.app M) = x.app (T.obj M)) [T.Full] [T.Faithful] (Y : C) [IsIso (x.app Y)] (i : J.{u}) :
    Function.Bijective (fun a : (tower x A).obj (next i) ⟶ Y =>
      (tower x A).map (step i) ≫ a) := by
  let X := stage T A i.down
  rw [transition]
  change Function.Bijective (fun a : T.obj X ⟶ Y => x.app X ≫ a)
  have h (a : T.obj X ⟶ Y) : T.map (x.app X ≫ a) = a ≫ x.app Y := by
    rw [T.map_comp,central]
    exact (x.naturality a).symm
  constructor
  · intro a b e
    apply (cancel_mono (x.app Y)).mp
    dsimp only at e
    rw [← h,← h,e]
  · intro b
    refine ⟨T.map b ≫ inv (x.app Y),T.map_injective ?_⟩
    rw [h,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

lemma extend [Preadditive C] {D : J.{u} ⥤ C} {B : C ⥤ C} {c : Cocone D}
    (hc : exactTel B c) (Y : C)
    (h : ∀ i, Function.Bijective (fun f : D.obj (next i) ⟶ Y => D.map (step i) ≫ f))
    (hb : ∀ i, Function.Surjective (fun f : D.obj (next i) ⟶ B.obj Y => D.map (step i) ≫ f)) :
    Function.Bijective (fun f : c.pt ⟶ Y => c.ι.app ⟨0⟩ ≫ f) := by
  obtain ⟨l,e₁,e₂,e₃⟩ := hc Y
  constructor
  · intro f g e
    have legs (i) : c.ι.app i ≫ f = c.ι.app i ≫ g := by
      obtain ⟨i⟩ := i
      induction i with
      | zero => exact e
      | succ i ih =>
        apply (h ⟨i⟩).1
        exact (c.w_assoc (step ⟨i⟩) f).trans (ih.trans (c.w_assoc (step ⟨i⟩) g).symm)
    obtain ⟨v,hv⟩ := (e₂ (f-g)).mp (by
      funext i
      change c.ι.app i ≫ (f-g) = 0
      rw [Preadditive.comp_sub,legs,sub_self])
    choose r hr using hb
    let a : ∀ n : ℕ, D.obj ⟨n⟩ ⟶ B.obj Y :=
      Nat.rec 0 (fun n y => r ⟨n⟩ (y - v ⟨n⟩))
    apply sub_eq_zero.mp
    rw [← hv]
    apply (e₁ v).mpr
    refine ⟨fun i => a i.down,?_⟩
    funext i
    change a i.down - D.map (step i) ≫ r i (a i.down - v i) = v i
    dsimp only at hr
    rw [hr,sub_sub_cancel]
  · intro f
    choose r hr using fun i => (h i).2
    let a : ∀ n : ℕ, D.obj ⟨n⟩ ⟶ Y := Nat.rec f (fun n y => r ⟨n⟩ y)
    obtain ⟨g,hg⟩ := (e₃ (fun i => a i.down)).mp (by
      funext i
      exact sub_eq_zero.mpr (hr i (a i.down)).symm)
    exact ⟨g,congrFun hg ⟨0⟩⟩

lemma invert [Preadditive H.{u}] (central : ∀ M, T.map (x.app M) = x.app (T.obj M))
    (c : Cocone (tower.{u} x A)) {E : Type*} [Category* E] (V : C ⥤ E)
    (a : IsColimit (V.mapCocone c)) (b : IsColimit ((T ⋙ V).mapCocone c)) :
    IsIso (V.map (x.app c.pt)) := by
  let D := tower.{u} x A
  let F := D ⋙ T ⋙ V
  let l : ∀ i, F.obj i ⟶ V.obj c.pt := fun i => V.map (c.ι.app (next i))
  have tr (i : J.{u}) : T.map (D.map (step i)) = D.map (step (next i)) := by
    unfold D
    rw [transition,transition,central]
    rfl
  have hl (i : J.{u}) : F.map (step i) ≫ l (next i) = l i ≫ (𝟭 E).map (𝟙 _) := by
    change V.map (T.map (D.map (step i))) ≫ V.map (c.ι.app (next (next i))) = l i ≫ 𝟙 _
    rw [tr,← V.map_comp,c.w,Category.comp_id]
  let s : Cocone F := { pt := V.obj c.pt
                        ι := { app := l
                               naturality := fun _ _ f => Telescope.natural (F := F)
                                (G := (Functor.const J).obj (V.obj c.pt)) l hl f } }
  have e (i : J.{u}) : V.map (T.map (c.ι.app i)) ≫ b.desc s =
      V.map (c.ι.app (next i)) := b.fac s i
  refine ⟨b.desc s,?_,?_⟩
  · apply a.hom_ext
    intro i
    change V.map (c.ι.app i) ≫ _ = V.map (c.ι.app i) ≫ _
    erw [← Category.assoc,← V.map_comp,Category.comp_id]
    have h : c.ι.app i ≫ x.app c.pt = D.map (step i) ≫ T.map (c.ι.app i) := by
      rw [show D.map (step i) = x.app (D.obj i) from transition x A i]
      exact x.naturality _
    erw [h,V.map_comp,Category.assoc,e,← V.map_comp,c.w]
  · apply b.hom_ext
    intro i
    change V.map (T.map (c.ι.app i)) ≫ _ = V.map (T.map (c.ι.app i)) ≫ _
    erw [← Category.assoc,e,Category.comp_id,← V.map_comp]
    have h : c.ι.app (next i) ≫ x.app c.pt = T.map (D.map (step i)) ≫ T.map (c.ι.app (next i)) := by
      rw [tr,show D.map (step (next i)) = x.app (D.obj (next i)) from transition x A _]
      exact x.naturality _
    erw [h,← T.map_comp,c.w]

theorem inversion [Preadditive C] : ModulesSpec.inversion.{u} (C := C) := by
  intro p U ref T B full faith x central loops A c ex h k
  refine ⟨?_,?_,fun j => ⟨Triangles.P j,⟨Triangles.πfac j⟩,Telescope.piColimit h j⟩⟩
  · refine @isIso_of_reflects_iso _ _ _ _ _ _ _ U ?_ ref
    apply Telescope.detect
    intro j
    exact invert x A central c (U ⋙ Triangles.P j)
      (Telescope.piColimit h j).some (Telescope.piColimit k j).some
  · intro Y hY
    have := loops Y hY
    exact extend ex Y (pre x A central Y) (fun i => (pre x A central (B.obj Y) i).2)

section Strict
open MonoidalCategory MonObj
variable [MonoidalCategory C] (R : C) [MonObj R]

abbrev free := ModuleCofiberTriangles.FreeComparison.induced R

def gen (X : C) : X ⟶ R ⊗ X := (λ_ X).inv ≫ η[R] ▷ X

lemma gen_nat {X Y : C} (f : X ⟶ Y) : gen R X ≫ R ◁ f = f ≫ gen R Y := by
  unfold gen
  rw [Category.assoc,← whisker_exchange,← Category.assoc,← leftUnitor_inv_naturality,Category.assoc]

def equiv (X : C) (M : CategoryTheory.Mod C R) : (free R X ⟶ M) ≃ (X ⟶ M.X) :=
  (ModuleCofiberTriangles.FreeComparison.adj R).homEquiv X M

end Strict
open MonoidalCategory MonObj
theorem strictFree : ModulesSpec.strictFree (C := C) := by
  intro m A a
  exact ⟨ModuleCofiberTriangles.FreeComparison.free A, ModuleCofiberTriangles.FreeComparison.adj A,
    Iso.refl (tensorLeft A), fun X => Category.comp_id _⟩

open HomotopicalAlgebra
theorem preserve : ModulesSpec.Expected.preserve.{u,v,w} := by
  intro D cat model mon sym closed box
  refine ⟨DerivedSmash.exactness box,?_⟩
  intro X hX I ic d hd
  refine ⟨?_,fun c hc => ⟨isColimitOfPreserves (tensorLeft X) hc⟩⟩
  intro A B p hp f
  let a := (ihom.adjunction X).whiskerRight I
  let q := Functor.whiskerRight p (ihom X)
  have hq (i : I) : Fibration (q.app i) ∧ WeakEquivalence (q.app i) := by
    obtain ⟨h,k⟩ := DerivedSmash.rightHom box X hX (p.app i) (hp i).1
    exact ⟨h,k (hp i).2⟩
  obtain ⟨g,hg⟩ := hd q hq (a.homEquiv d B f)
  refine ⟨(a.homEquiv d A).symm g,(a.homEquiv d B).injective ?_⟩
  rw [a.homEquiv_naturality_right,Equiv.apply_symm_apply]
  exact hg

theorem derivedFree : ModulesSpec.Expected.derivedFree.{v,w} := by
  intro D cat model mon A alg flat
  obtain ⟨F,a,e,_⟩ := strictFree A
  let U := Mod.forget (D := D) A
  let S := weakEquivalences D
  let W := S.inverseImage U
  have hu : W.IsInvertedBy (U ⋙ S.Q) := fun _ _ f hf => S.Q_inverts (U.map f) hf
  let V := Localization.lift (U ⋙ S.Q) hu W.Q
  let b : W.Q ⋙ V ≅ U ⋙ S.Q := Localization.fac _ hu _
  have d : (CofibrantObject.localizerMorphism D).Derives (F ⋙ W.Q) := by
    intro X Y f hf
    apply W.Q_inverts
    change S ((F ⋙ U).map f.hom)
    rw [← S.cancel_right_of_respectsIso _ (e.hom.app Y.obj),e.hom.naturality,
      S.cancel_left_of_respectsIso]
    exact (weakEquivalence_iff _).mp (flat f.hom ((weakEquivalence_iff _).mpr hf))
  have := d.hasPointwiseLeftDerivedFunctor
  let G := (F ⋙ W.Q).totalLeftDerived S.Q S
  let c := (F ⋙ W.Q).totalLeftDerivedCounit S.Q S
  have iso (X : CofibrantObject D) : IsIso (c.app X.obj) := d.isIso' c X
  have d' : (CofibrantObject.localizerMorphism D).Derives ((F ⋙ W.Q) ⋙ V) := by
    intro X Y f hf
    have : IsIso ((F ⋙ W.Q).map f.hom) := d f hf
    exact V.map_isIso ((F ⋙ W.Q).map f.hom)
  have lc : (G ⋙ V).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight c V) S :=
    d'.isLeftDerivedFunctor_of_isIso _ fun X => by
      have := iso X
      change IsIso (𝟙 _ ≫ V.map (c.app X.obj))
      infer_instance
  have rb := Functor.isRightDerivedFunctor_of_inverts W V b
  have rb' : (V ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight b.inv G ≫ (Functor.associator _ _ _).hom) W :=
    Functor.isRightDerivedFunctor_of_inverts W _ ((Functor.associator W.Q V G).symm ≪≫
      Functor.isoWhiskerRight b G)
  exact ⟨F,a,e,G,V,c,⟨b⟩,fun X h => iso ⟨X,h⟩,inferInstance,⟨a.derived S W c b.inv⟩⟩

end IndexGeometry.TOP05.Modules

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory
namespace IndexGeometry.TOP05.Modules.Relative
universe v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
  {R : C} [MonObj R] [IsCommMonObj R]
variable (P Q : CategoryTheory.Mod C R)
def left : R ⊗ P.X ⟶ P.X := γ[R,P.X]
def right : P.X ⊗ R ⟶ P.X := (β_ P.X R).hom ≫ left P

lemma mult : μ[R] ▷ P.X ≫ left P =
    (α_ R R P.X).hom ≫ R ◁ left P ≫ left P := ModObj.mul_smul (M := R) P.X

lemma middle : left P ▷ R ≫ right P =
    (α_ R P.X R).hom ≫ R ◁ right P ≫ left P := by
  unfold right
  rw [braiding_naturality_left_assoc, braiding_tensor_left_hom,Category.assoc,Category.assoc,
    Category.assoc,Category.assoc,← mult,← comp_whiskerRight_assoc,IsCommMonObj.mul_comm,
    mult,Iso.inv_hom_id_assoc,whiskerLeft_comp,Category.assoc]

def bim (P : CategoryTheory.Mod C R) : Bimod (Mon.mk R) (Mon.mk R) where
  X := P.X
  actLeft := left P
  actRight := right P
  one_actLeft := ModObj.one_smul (M := R) P.X
  left_assoc := mult P
  middle_assoc := middle P
  actRight_one := by
    change P.X ◁ η[R] ≫ right P = (ρ_ P.X).hom
    have unit : η[R] ▷ P.X ≫ left P = (λ_ P.X).hom := ModObj.one_smul (M := R) P.X
    rw [right,braiding_naturality_right_assoc,unit,braiding_tensorUnit_right,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  right_assoc := by
    change P.X ◁ μ[R] ≫ right P = (α_ P.X R R).inv ≫ right P ▷ R ≫ right P
    conv_lhs => rw [right,braiding_naturality_right_assoc,mult,braiding_tensor_right_hom,
      Category.assoc,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
    conv_rhs => rw [right,comp_whiskerRight,Category.assoc]
    rw [show left P ▷ R ≫ (β_ P.X R).hom ≫ left P = _ from middle P,
      right,whiskerLeft_comp,Category.assoc]

def embed (R : C) [MonObj R] [IsCommMonObj R] :
    CategoryTheory.Mod C R ⥤ Bimod (Mon.mk R) (Mon.mk R) where
  obj := bim
  map {X Y} f := {
    hom := f.hom
    left_act_hom := IsModHom.smul_hom (A := R) (f := f.hom)
    right_act_hom := by
      have e : left X ≫ f.hom = R ◁ f.hom ≫ left Y :=
        IsModHom.smul_hom (A := R) (f := f.hom)
      change right X ≫ f.hom = f.hom ▷ R ≫ right Y
      rw [right,right,Category.assoc,e,braiding_naturality_left_assoc] }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

instance faithful : (embed R).Faithful where
  map_injective h := Mod.hom_ext _ _ (congrArg Bimod.Hom.hom h)

def pull {X Y : CategoryTheory.Mod C R} (f : bim X ⟶ bim Y) : X ⟶ Y :=
  Mod.Hom.mk' f.hom f.left_act_hom

def pullIso {X Y : CategoryTheory.Mod C R} (f : bim X ≅ bim Y) : X ≅ Y where
  hom := pull f.hom
  inv := pull f.inv
  hom_inv_id := Mod.hom_ext _ _ (congrArg Bimod.Hom.hom f.hom_inv_id)
  inv_hom_id := Mod.hom_ext _ _ (congrArg Bimod.Hom.hom f.inv_hom_id)

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

def prod : CategoryTheory.Mod C R where
  X := ((bim P).tensorBimod (bim Q)).X
  mod := {
    smul := ((bim P).tensorBimod (bim Q)).actLeft
    one_smul := ((bim P).tensorBimod (bim Q)).one_actLeft
    mul_smul := ((bim P).tensorBimod (bim Q)).left_assoc }

def π : P.X ⊗ Q.X ⟶ (prod P Q).X :=
  coequalizer.π (right P ▷ Q.X) ((α_ P.X R Q.X).hom ≫ P.X ◁ left Q)

instance epi : Epi (π P Q) := by unfold π; infer_instance

@[reassoc]
lemma bal : right P ▷ Q.X ≫ π P Q = (α_ P.X R Q.X).hom ≫ P.X ◁ left Q ≫ π P Q := by
  rw [← Category.assoc (α_ _ _ _).hom]
  exact coequalizer.condition _ _

@[reassoc]
lemma act : R ◁ π P Q ≫ left (prod P Q) =
    (α_ R P.X Q.X).inv ≫ left P ▷ Q.X ≫ π P Q :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft (bim P) (bim Q)

lemma central : ((bim P).tensorBimod (bim Q)).actRight = right (prod P Q) := by
  have : Epi ((tensorRight R).map (π P Q)) := by unfold π; infer_instance
  refine (cancel_epi ((tensorRight R).map (π P Q))).mp ?_
  have h : π P Q ▷ R ≫ ((bim P).tensorBimod (bim Q)).actRight =
      (α_ P.X Q.X R).hom ≫ P.X ◁ right Q ≫ π P Q :=
    Bimod.TensorBimod.π_tensor_id_actRight (bim P) (bim Q)
  change π P Q ▷ R ≫ _ = π P Q ▷ R ≫ _
  rw [h,right,right,braiding_naturality_left_assoc,act,braiding_tensor_left_hom,
    Category.assoc,Category.assoc,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc,show (β_ P.X R).hom ≫ left P = right P from rfl,
    bal,Iso.inv_hom_id_assoc,whiskerLeft_comp,Category.assoc]

def compare : (bim P).tensorBimod (bim Q) ≅ bim (prod P Q) :=
  Bimod.isoOfIso (Iso.refl _) (by
    simp only [Iso.refl_hom,Category.comp_id,whiskerLeft_id,Category.id_comp]; rfl)
    (by simp only [Iso.refl_hom,Category.comp_id,id_whiskerRight,Category.id_comp]; exact central P Q)

def unitIso : Bimod.regular (Mon.mk R) ≅ bim (Mod.regular R) :=
  Bimod.isoOfIso (Iso.refl _) (by
    simp only [Iso.refl_hom,Category.comp_id,whiskerLeft_id,Category.id_comp]; rfl)
    (by
      simp only [Iso.refl_hom,Category.comp_id,id_whiskerRight,Category.id_comp]
      exact (IsCommMonObj.mul_comm R).symm)

local instance biMon : MonoidalCategory (Bimod (Mon.mk R) (Mon.mk R)) :=
  letI : Bicategory (Mon C) := Bimod.monBicategory
  inferInstanceAs (MonoidalCategory (EndMonoidal (Mon.mk R)))

@[implicit_reducible]
def data : MonoidalCategoryStruct (CategoryTheory.Mod C R) where
  tensorObj P Q := prod P Q
  whiskerLeft P X Y f := pull ((compare P X).inv ≫ bim P ◁ (embed R).map f ≫ (compare P Y).hom)
  whiskerRight {X Y} f Q := pull ((compare X Q).inv ≫ (embed R).map f ▷ bim Q ≫ (compare Y Q).hom)
  tensorHom {X Y Z W} f g := pull ((compare X Z).inv ≫ ((embed R).map f ⊗ₘ (embed R).map g) ≫
    (compare Y W).hom)
  tensorUnit := Mod.regular R
  associator X Y Z := pullIso (((compare (prod X Y) Z).symm ≪≫
    ((compare X Y).symm ⊗ᵢ Iso.refl (bim Z))) ≪≫ α_ (bim X) (bim Y) (bim Z) ≪≫
      ((Iso.refl (bim X) ⊗ᵢ compare Y Z) ≪≫ compare X (prod Y Z)))
  leftUnitor X := pullIso (((compare (Mod.regular R) X).symm ≪≫ ((unitIso (R := R)).symm ⊗ᵢ Iso.refl (bim X))) ≪≫
    λ_ (bim X))
  rightUnitor X := pullIso (((compare X (Mod.regular R)).symm ≪≫ (Iso.refl (bim X) ⊗ᵢ (unitIso (R := R)).symm)) ≪≫
    ρ_ (bim X))

@[implicit_reducible]
def monoidal : MonoidalCategory (CategoryTheory.Mod C R) :=
  letI : MonoidalCategoryStruct (CategoryTheory.Mod C R) := data
  Monoidal.induced (embed R) {
    μIso P Q := compare P Q
    εIso := unitIso (R := R)
    whiskerLeft_eq := by intros; rfl
    whiskerRight_eq := by intros; rfl
    tensorHom_eq := by intros; rfl
    associator_eq := by intros; rfl
    leftUnitor_eq := by intros; rfl
    rightUnitor_eq := by intros; rfl }

lemma swap_linear :
    (α_ R P.X Q.X).inv ≫ left P ▷ Q.X ≫ (β_ P.X Q.X).hom ≫ π Q P =
      R ◁ (β_ P.X Q.X).hom ≫ (α_ R Q.X P.X).inv ≫ left Q ▷ P.X ≫ π Q P := by
  rw [braiding_naturality_left_assoc,braiding_tensor_left_hom,
    Category.assoc,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    ← bal, right,comp_whiskerRight,Category.assoc,← Category.assoc ((β_ R Q.X).hom ▷ P.X),
    ← comp_whiskerRight,SymmetricCategory.symmetry,id_whiskerRight,Category.id_comp]

lemma swap_bal :
    right P ▷ Q.X ≫ (β_ P.X Q.X).hom ≫ π Q P =
      ((α_ P.X R Q.X).hom ≫ P.X ◁ left Q) ≫ (β_ P.X Q.X).hom ≫ π Q P := by
  rw [Category.assoc,braiding_naturality_right_assoc,braiding_tensor_right_hom,
    Category.assoc,Category.assoc,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
    ← swap_linear, Iso.hom_inv_id_assoc,right,comp_whiskerRight,Category.assoc]

def swapMap : (prod P Q).X ⟶ (prod Q P).X :=
  coequalizer.desc _ (swap_bal P Q)

@[reassoc]
lemma swap_fac : π P Q ≫ swapMap P Q = (β_ P.X Q.X).hom ≫ π Q P :=
  coequalizer.π_desc _ _

def swap : prod P Q ⟶ prod Q P :=
  Mod.Hom.mk' (swapMap P Q) (by
    have : Epi (R ◁ π P Q) := by
      change Epi ((tensorLeft R).map (π P Q))
      unfold π
      infer_instance
    change left (prod P Q) ≫ swapMap P Q = R ◁ swapMap P Q ≫ left (prod Q P)
    rw [← cancel_epi (R ◁ π P Q),act_assoc,swap_fac,← whiskerLeft_comp_assoc,
      swap_fac,whiskerLeft_comp,Category.assoc,act,swap_linear])

lemma swap_twice : swap P Q ≫ swap Q P = 𝟙 _ := by
  apply Mod.hom_ext
  change swapMap P Q ≫ swapMap Q P = 𝟙 _
  rw [← cancel_epi (π P Q),swap_fac_assoc,swap_fac,SymmetricCategory.symmetry_assoc,Category.comp_id]

def swapIso : prod P Q ≅ prod Q P :=
  ⟨swap P Q,swap Q P,swap_twice P Q,swap_twice Q P⟩

attribute [local instance] monoidal

lemma pi_wl {A B D : Mon C} (L : Bimod A B) {X Y : Bimod B D} (f : X ⟶ Y) :
    coequalizer.π (L.actRight ▷ X.X) ((α_ _ _ _).hom ≫ L.X ◁ X.actLeft) ≫
      (Bimod.whiskerLeft L f).hom =
      L.X ◁ f.hom ≫ coequalizer.π (L.actRight ▷ Y.X) ((α_ _ _ _).hom ≫ L.X ◁ Y.actLeft) := by
  dsimp [Bimod.whiskerLeft,coequalizer.π]
  rw [ι_colimMap,parallelPairHom_app_one]

lemma pi_wr {A B D : Mon C} {X Y : Bimod A B} (f : X ⟶ Y) (L : Bimod B D) :
    coequalizer.π (X.actRight ▷ L.X) ((α_ _ _ _).hom ≫ X.X ◁ L.actLeft) ≫
      (Bimod.whiskerRight f L).hom =
      f.hom ▷ L.X ≫ coequalizer.π (Y.actRight ▷ L.X) ((α_ _ _ _).hom ≫ Y.X ◁ L.actLeft) := by
  dsimp [Bimod.whiskerRight,coequalizer.π]
  rw [ι_colimMap,parallelPairHom_app_one]

@[reassoc]
lemma wl {Y Z : CategoryTheory.Mod C R} (f : Y ⟶ Z) :
    π P Y ≫ (P ◁ f).hom = P.X ◁ f.hom ≫ π P Z := by
  change π P Y ≫ 𝟙 _ ≫ (Bimod.whiskerLeft (bim P) ((embed R).map f)).hom ≫ 𝟙 _ = _
  erw [Category.id_comp,Category.comp_id]
  exact pi_wl (bim P) ((embed R).map f)

@[reassoc]
lemma wr {Y Z : CategoryTheory.Mod C R} (f : Y ⟶ Z) :
    π Y P ≫ (f ▷ P).hom = f.hom ▷ P.X ≫ π Z P := by
  change π Y P ≫ 𝟙 _ ≫ (Bimod.whiskerRight ((embed R).map f) (bim P)).hom ≫ 𝟙 _ = _
  erw [Category.id_comp,Category.comp_id]
  exact pi_wr ((embed R).map f) (bim P)

variable (L : CategoryTheory.Mod C R)
@[reassoc]
lemma assoc : π P Q ▷ L.X ≫ π (P ⊗ Q) L ≫ (α_ P Q L).hom.hom =
    (α_ P.X Q.X L.X).hom ≫ P.X ◁ π Q L ≫ π P (Q ⊗ L) := by
  change π P Q ▷ L.X ≫ π (P ⊗ Q) L ≫
    (𝟙 _ ≫ ((compare P Q).inv ⊗ₘ 𝟙 (bim L)).hom) ≫
    (Bimod.associatorBimod (bim P) (bim Q) (bim L)).hom.hom ≫
    (𝟙 (bim P) ⊗ₘ (compare Q L).hom).hom ≫ 𝟙 _ = _
  rw [tensorHom_id,id_tensorHom,Category.id_comp,Category.comp_id]
  erw [← Category.assoc (π (P ⊗ Q) L),pi_wr (compare P Q).inv (bim L)]
  erw [show (compare P Q).inv.hom = 𝟙 _ from rfl,id_whiskerRight,Category.id_comp,
    ← Category.assoc _ (Bimod.associatorBimod _ _ _).hom.hom,
    show (Bimod.associatorBimod (bim P) (bim Q) (bim L)).hom.hom = Bimod.AssociatorBimod.hom (bim P) (bim Q) (bim L) from rfl,Bimod.AssociatorBimod.hom,coequalizer.π_desc,
    Bimod.AssociatorBimod.homAux,← Category.assoc (π P Q ▷ L.X),
    π_tensor_id_preserves_coequalizer_inv_desc]
  erw [Category.assoc,Category.assoc,pi_wl (bim P) (compare Q L).hom,
    show (compare Q L).hom.hom = 𝟙 _ from rfl,whiskerLeft_id,Category.id_comp]
  rfl

@[reassoc]
lemma flip_fac : π P Q ≫ (swapIso P Q).hom.hom = (β_ P.X Q.X).hom ≫ π Q P :=
  swap_fac P Q

lemma hex : (α_ P Q L).hom ≫ (swapIso P (Q ⊗ L)).hom ≫ (α_ Q L P).hom =
    (swapIso P Q).hom ▷ L ≫ (α_ Q P L).hom ≫ Q ◁ (swapIso P L).hom := by
  have : Epi (π P Q ▷ L.X) := by
    change Epi ((tensorRight L.X).map (π P Q))
    unfold π
    infer_instance
  apply Mod.hom_ext
  simp only [Mod.comp_hom']
  erw [← cancel_epi (π (P ⊗ Q) L),← cancel_epi (π P Q ▷ L.X),
    assoc_assoc,flip_fac_assoc,braiding_naturality_right_assoc,assoc,
    wr_assoc,← comp_whiskerRight_assoc,flip_fac,comp_whiskerRight,Category.assoc,
    assoc_assoc,wl,← whiskerLeft_comp_assoc,flip_fac,whiskerLeft_comp]
  simp only [Category.assoc,hexagon_forward_assoc]
  rfl

lemma hex' : (α_ P Q L).inv ≫ (swapIso (P ⊗ Q) L).hom ≫ (α_ L P Q).inv =
    P ◁ (swapIso Q L).hom ≫ (α_ P L Q).inv ≫ (swapIso P L).hom ▷ Q := by
  have e : (α_ L P Q) ≪≫ swapIso L (P ⊗ Q) ≪≫ α_ P Q L =
      whiskerRightIso (swapIso L P) Q ≪≫ α_ P L Q ≪≫ whiskerLeftIso P (swapIso L Q) :=
    Iso.ext (hex L P Q)
  simpa only [swapIso,Iso.trans_inv,whiskerRightIso_inv,whiskerLeftIso_inv,Category.assoc] using
    congrArg Iso.inv e

@[instance_reducible] def symmetric : SymmetricCategory (CategoryTheory.Mod C R) where
  braiding := fun X Y => swapIso X Y
  braiding_naturality_right X Y Z f := by
    apply Mod.hom_ext
    simp only [Mod.comp_hom']
    erw [← cancel_epi (π X Y),wl_assoc,flip_fac,flip_fac_assoc,wr,braiding_naturality_right_assoc]
  braiding_naturality_left {X Y} f Z := by
    apply Mod.hom_ext
    simp only [Mod.comp_hom']
    erw [← cancel_epi (π X Z),wr_assoc,flip_fac,flip_fac_assoc,wl,braiding_naturality_left_assoc]
  hexagon_forward := fun X Y Z => hex X Y Z
  hexagon_reverse := fun X Y Z => hex' X Y Z
  symmetry := fun X Y => swap_twice X Y

lemma unitL :
    π (Mod.regular R) P ≫ (λ_ P).hom.hom = left P := by
  change π (Mod.regular R) P ≫ (𝟙 _ ≫
    ((unitIso (R := R)).inv ⊗ₘ 𝟙 (bim P)).hom) ≫ Bimod.LeftUnitorBimod.hom (bim P) = _
  rw [tensorHom_id,Category.id_comp]
  erw [← Category.assoc,pi_wr (unitIso (R := R)).inv (bim P),
    show (unitIso (R := R)).inv.hom = 𝟙 _ from rfl,id_whiskerRight,Category.id_comp,
    Bimod.LeftUnitorBimod.hom,coequalizer.π_desc]
  rfl

lemma unitR :
    π P (Mod.regular R) ≫ (ρ_ P).hom.hom = right P := by
  change π P (Mod.regular R) ≫ (𝟙 _ ≫
    (𝟙 (bim P) ⊗ₘ (unitIso (R := R)).inv).hom) ≫ Bimod.RightUnitorBimod.hom (bim P) = _
  rw [id_tensorHom,Category.id_comp]
  erw [← Category.assoc,pi_wl (bim P) (unitIso (R := R)).inv,
    show (unitIso (R := R)).inv.hom = 𝟙 _ from rfl,whiskerLeft_id,Category.id_comp,
    Bimod.RightUnitorBimod.hom,coequalizer.π_desc]
  rfl

open MonoidalClosed
variable [MonoidalClosed C] [HasEqualizers C]

def linear {X : C} (f : P.X ⊗ X ⟶ Q.X) : Prop :=
  left P ▷ X ≫ f = (α_ R P.X X).hom ≫ R ◁ f ≫ left Q

lemma prelinear {X Y : C} {f : P.X ⊗ Y ⟶ Q.X} (h : linear P Q f) (g : X ⟶ Y) :
    linear P Q (P.X ◁ g ≫ f) := by
  unfold linear at *
  rw [← whisker_exchange_assoc,h,associator_naturality_right_assoc,whiskerLeft_comp,Category.assoc]

abbrev maps := (ihom P.X).obj Q.X
def eval : P.X ⊗ maps P Q ⟶ Q.X := uncurry (𝟙 _)
def preAct : maps P Q ⟶ (ihom (R ⊗ P.X)).obj Q.X :=
  curry (left P ▷ _ ≫ eval P Q)
def postAct : maps P Q ⟶ (ihom (R ⊗ P.X)).obj Q.X :=
  curry ((α_ R P.X _).hom ≫ R ◁ eval P Q ≫ left Q)

lemma linear_iff {X : C} (g : X ⟶ maps P Q) :
    linear P Q (uncurry g) ↔ g ≫ preAct P Q = g ≫ postAct P Q := by
  have e : P.X ◁ g ≫ eval P Q = uncurry g := by
    rw [eval,← uncurry_natural_left,Category.comp_id]
  unfold linear preAct postAct
  rw [← curry_natural_left,← curry_natural_left,whisker_exchange_assoc,e,
    associator_naturality_right_assoc,← whiskerLeft_comp_assoc,e]
  exact (ihom.adjunction (R ⊗ P.X)).homEquiv X Q.X |>.injective.eq_iff.symm

abbrev obj := equalizer (preAct P Q) (postAct P Q)
def inc : obj P Q ⟶ maps P Q := equalizer.ι _ _
def ev : P.X ⊗ obj P Q ⟶ Q.X := uncurry (inc P Q)
lemma ev_linear : linear P Q (ev P Q) :=
  (linear_iff P Q _).mpr (equalizer.condition _ _)

def lift {X : C} (f : P.X ⊗ X ⟶ Q.X) (h : linear P Q f) : X ⟶ obj P Q :=
  equalizer.lift (curry f) ((linear_iff P Q _).mp (by rw [uncurry_curry]; exact h))

@[reassoc]
lemma lift_fac {X : C} (f : P.X ⊗ X ⟶ Q.X) (h : linear P Q f) :
    P.X ◁ lift P Q f h ≫ ev P Q = f := by
  rw [ev,← uncurry_natural_left,inc,lift,equalizer.lift_ι,uncurry_curry]

lemma ext {X : C} {g h : X ⟶ obj P Q} (e : P.X ◁ g ≫ ev P Q = P.X ◁ h ≫ ev P Q) :
    g = h := by
  rw [ev,← uncurry_natural_left,← uncurry_natural_left] at e
  have w : g ≫ inc P Q = h ≫ inc P Q := ((ihom.adjunction P.X).homEquiv _ _).symm.injective e
  exact (cancel_mono (equalizer.ι _ _)).mp w

def move (X : C) := (α_ P.X R X).inv ≫ right P ▷ X

lemma move_linear {X : C} {f : P.X ⊗ X ⟶ Q.X} (h : linear P Q f) :
    linear P Q (move P X ≫ f) := by
  unfold linear move at *
  rw [Category.assoc (α_ _ _ _).inv,associator_inv_naturality_left_assoc,← comp_whiskerRight_assoc,middle,
    comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,h,
    associator_naturality_middle_assoc,whiskerLeft_comp,whiskerLeft_comp,Category.assoc]
  simp only [Category.assoc,pentagon_inv_hom_hom_hom_inv_assoc]

@[reassoc]
lemma move_nat {X Y : C} (f : X ⟶ Y) :
    P.X ◁ R ◁ f ≫ move P Y = move P X ≫ P.X ◁ f := by
  rw [move,move,associator_inv_naturality_right_assoc,whisker_exchange,Category.assoc]

lemma move_unit (X : C) : P.X ◁ η[R] ▷ X ≫ move P X = P.X ◁ (λ_ X).hom := by
  have h : P.X ◁ η[R] ≫ right P = (ρ_ P.X).hom := (bim P).actRight_one
  rw [move,associator_inv_naturality_middle_assoc,← comp_whiskerRight,h,triangle_assoc_comp_right]

lemma move_mul (X : C) :
    P.X ◁ μ[R] ▷ X ≫ move P X =
    P.X ◁ (α_ R R X).hom ≫ move P (R ⊗ X) ≫ move P X := by
  have h : P.X ◁ μ[R] ≫ right P = (α_ P.X R R).inv ≫ right P ▷ R ≫ right P :=
    (bim P).right_assoc
  unfold move
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight,h,
    comp_whiskerRight,comp_whiskerRight,Category.assoc,
    associator_inv_naturality_left_assoc,pentagon_hom_inv_inv_inv_inv_assoc]

def scalar := lift P Q (move P _ ≫ ev P Q) (move_linear P Q (ev_linear P Q))

lemma scalar_fac : P.X ◁ scalar P Q ≫ ev P Q = move P _ ≫ ev P Q :=
  lift_fac P Q _ _

def internal : CategoryTheory.Mod C R where
  X := obj P Q
  mod := {
    smul := scalar P Q
    one_smul := by
      apply ext P Q
      change P.X ◁ (η[R] ▷ _ ≫ scalar P Q) ≫ ev P Q = P.X ◁ (λ_ _).hom ≫ ev P Q
      rw [whiskerLeft_comp,Category.assoc,scalar_fac,← Category.assoc,move_unit]
    mul_smul := by
      apply ext P Q
      change P.X ◁ (μ[R] ▷ _ ≫ scalar P Q) ≫ ev P Q =
        P.X ◁ ((α_ R R _).hom ≫ R ◁ scalar P Q ≫ scalar P Q) ≫ ev P Q
      simp only [whiskerLeft_comp,Category.assoc,scalar_fac,move_nat_assoc]
      rw [← Category.assoc,move_mul,Category.assoc,Category.assoc] }

lemma balanced_iff (f : L.X ⟶ obj P Q) :
    (left L ≫ f = R ◁ f ≫ scalar P Q) ↔
      right P ▷ L.X ≫ P.X ◁ f ≫ ev P Q =
        ((α_ P.X R L.X).hom ≫ P.X ◁ left L) ≫ P.X ◁ f ≫ ev P Q := by
  have t : P.X ◁ (R ◁ f ≫ scalar P Q) ≫ ev P Q =
      move P L.X ≫ P.X ◁ f ≫ ev P Q := by
    rw [whiskerLeft_comp,Category.assoc,scalar_fac,move_nat_assoc]
  constructor
  · intro h
    rw [Category.assoc,← Category.assoc (P.X ◁ left L),← whiskerLeft_comp,h,t,move,
      Category.assoc,Iso.hom_inv_id_assoc]
  · intro h
    apply ext P Q
    rw [t,move,Category.assoc,h,Category.assoc,Iso.inv_hom_id_assoc,
      whiskerLeft_comp,Category.assoc]

lemma linear_desc {f : (prod P L).X ⟶ Q.X} :
    left (prod P L) ≫ f = R ◁ f ≫ left Q ↔ linear P Q (π P L ≫ f) := by
  have : Epi (R ◁ π P L) := by
    change Epi ((tensorLeft R).map (π P L))
    unfold π
    infer_instance
  rw [← cancel_epi (R ◁ π P L),act_assoc,← whiskerLeft_comp_assoc,linear,
    ← cancel_epi (α_ R P.X L.X).hom,Iso.hom_inv_id_assoc]

def curryMap (f : P ⊗ L ⟶ Q) : L ⟶ internal P Q := by
  have h : linear P Q (π P L ≫ f.hom) :=
    (linear_desc P Q L).mp (IsModHom.smul_hom (A := R) (f := f.hom))
  refine Mod.Hom.mk' (lift P Q _ h) ((balanced_iff P Q L _).mpr ?_)
  rw [lift_fac,bal_assoc,Category.assoc]

lemma curry_fac (f : P ⊗ L ⟶ Q) :
    P.X ◁ (curryMap P Q L f).hom ≫ ev P Q = π P L ≫ f.hom :=
  lift_fac P Q _ ((linear_desc P Q L).mp (IsModHom.smul_hom (A := R) (f := f.hom)))

def uncurryMap (f : L ⟶ internal P Q) : P ⊗ L ⟶ Q := by
  have h := (balanced_iff P Q L f.hom).mp (IsModHom.smul_hom (A := R) (f := f.hom))
  refine Mod.Hom.mk' (coequalizer.desc _ h) ((linear_desc P Q L).mpr ?_)
  erw [coequalizer.π_desc]
  exact prelinear P Q (ev_linear P Q) f.hom

lemma uncurry_fac (f : L ⟶ internal P Q) :
    π P L ≫ (uncurryMap P Q L f).hom = P.X ◁ f.hom ≫ ev P Q :=
  coequalizer.π_desc _ _

def adjEquiv : (P ⊗ L ⟶ Q) ≃ (L ⟶ internal P Q) where
  toFun := curryMap P Q L
  invFun := uncurryMap P Q L
  left_inv f := by
    apply Mod.hom_ext
    apply (cancel_epi (π P L)).mp
    rw [uncurry_fac,curry_fac]
  right_inv f := by
    apply Mod.hom_ext
    apply ext P Q
    rw [curry_fac,uncurry_fac]

@[instance_reducible] def closed (P : CategoryTheory.Mod C R) : Closed P := by
  let e : ∀ X Y, ((tensorLeft P).obj X ⟶ Y) ≃ (X ⟶ internal P Y) :=
    fun X Y => adjEquiv P Y X
  have h : ∀ X X' Y f g, e X Y ((tensorLeft P).map f ≫ g) = f ≫ e X' Y g := by
    intro X X' Y f g
    apply Mod.hom_ext
    apply ext P Y
    change P.X ◁ (curryMap P Y X (P ◁ f ≫ g)).hom ≫ ev P Y =
      P.X ◁ (f.hom ≫ (curryMap P Y X' g).hom) ≫ ev P Y
    rw [curry_fac,Mod.comp_hom',wl_assoc,whiskerLeft_comp,Category.assoc,curry_fac]
  exact ⟨_,Adjunction.adjunctionOfEquivRight e h⟩

end IndexGeometry.TOP05.Modules.Relative
namespace IndexGeometry.TOP05.Modules
open MonoidalCategory MonObj

section
attribute [local instance] Relative.monoidal Relative.symmetric
def balanced {D : Type v} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]
    [MonoidalClosed D] [HasCoequalizers D] (A : D) [MonObj A] [IsCommMonObj A] :
    ModulesSpec.Balanced A := by
  refine {
    unit := Iso.refl (Mod.regular A)
    proj := fun X Y => Relative.π X Y
    balance := fun X Y => Relative.bal X Y
    quotient := ?_
    action := fun X Y => Relative.act X Y
    naturalLeft := fun f Z => Relative.wr Z f
    naturalRight := fun X _ _ f => Relative.wl X f
    swap := fun X Y => Relative.flip_fac X Y
    assoc := fun X Y Z => Relative.assoc X Y Z
    unitLeft := ?_
    unitRight := ?_ }
  · intro X Y Z f hf
    rw [← Category.assoc (α_ _ _ _).hom] at hf
    refine ⟨coequalizer.desc f hf,coequalizer.π_desc _ _,?_⟩
    intro g hg
    apply (cancel_epi (Relative.π X Y)).mp
    exact hg.trans (coequalizer.π_desc f hf).symm
  · intro X
    erw [Iso.refl_hom,id_whiskerRight,Category.id_comp]
    exact Relative.unitL X
  · intro X
    erw [Iso.refl_hom,whiskerLeft_id,Category.id_comp]
    exact Relative.unitR X
end

theorem relative : ModulesSpec.Expected.relative.{v,w} := by
  intro D cat mon sym cl co eq A a comm
  let : MonoidalCategory (CategoryTheory.Mod D A) := Relative.monoidal
  let : SymmetricCategory (CategoryTheory.Mod D A) := Relative.symmetric
  let : MonoidalClosed (CategoryTheory.Mod D A) := ⟨fun X => Relative.closed X⟩
  exact ⟨inferInstance,inferInstance,inferInstance,⟨balanced A⟩⟩
end IndexGeometry.TOP05.Modules

namespace IndexGeometry.TOP05.Modules
universe u
theorem orthogonal : ModulesSpec.Expected.orthogonal.{u} := by
  obtain ⟨m,t,s,c,cm,d,e,h₁,h₂,h₃,hw,hc,_,_,desc⟩ := DerivedSmash.result.{u}
  exact ⟨m,t,s,c,cm,d,e,h₁,h₂,h₃,hw,hc,desc,relative⟩
end IndexGeometry.TOP05.Modules
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
namespace IndexGeometry.TOP05.Modules
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] {R : C} [MonObj R]
  {I : Type u} [Category.{t} I] (D : I ⥤ CategoryTheory.Mod C R)

def action (X : CategoryTheory.Mod C R) : R ⊗ X.X ⟶ X.X := γ[R,X.X]
@[reassoc] lemma equivariant {X Y : CategoryTheory.Mod C R} (f : X ⟶ Y) :
    action X ≫ f.hom = R ◁ f.hom ≫ action Y := IsModHom.smul_hom (A := R) (f := f.hom)
lemma action_unit (X : CategoryTheory.Mod C R) : η[R] ▷ X.X ≫ action X = (λ_ X.X).hom :=
  ModObj.one_smul (M := R) X.X
lemma action_mul (X : CategoryTheory.Mod C R) :
    μ[R] ▷ X.X ≫ action X = (α_ R R X.X).hom ≫ R ◁ action X ≫ action X :=
  ModObj.mul_smul (M := R) X.X

@[instance_reducible] def createsLim : CreatesLimit D (Mod.forget (D := C) R) where
  lifts c h := by
    let k : Cone (D ⋙ Mod.forget (D := C) R) := {
      pt := R ⊗ c.pt
      π := {
        app := fun j => R ◁ c.π.app j ≫ action (D.obj j)
        naturality := by
          intro i j f
          change 𝟙 _ ≫ _ = _ ≫ (D.map f).hom
          erw [Category.id_comp,Category.assoc,equivariant,← whiskerLeft_comp_assoc,c.w] } }
    let a := h.lift k
    have ha (i : I) : a ≫ c.π.app i = R ◁ c.π.app i ≫ action (D.obj i) := h.fac k i
    let X : CategoryTheory.Mod C R := {
      X := c.pt
      mod := {
        smul := a
        one_smul := by
          change η[R] ▷ c.pt ≫ a = (λ_ c.pt).hom
          apply h.hom_ext
          intro j
          erw [Category.assoc,ha,← whisker_exchange_assoc,action_unit,leftUnitor_naturality]
        mul_smul := by
          change μ[R] ▷ c.pt ≫ a = (α_ R R c.pt).hom ≫ R ◁ a ≫ a
          apply h.hom_ext
          intro j
          erw [Category.assoc,ha,← whisker_exchange_assoc,action_mul,associator_naturality_right_assoc,
            Category.assoc,Category.assoc (R ◁ a),ha,← whiskerLeft_comp_assoc R a,ha,whiskerLeft_comp,
            Category.assoc] } }
    let m : Cone D := {
      pt := X
      π := {
        app := fun i => Mod.Hom.mk' (c.π.app i) (ha i)
        naturality := by
          intro i j f
          erw [Functor.const_obj_map,Category.id_comp]
          exact Mod.hom_ext _ _ (c.w f).symm } }
    exact ⟨m,Cone.ext (Iso.refl _) (fun _ => (Category.id_comp _).symm)⟩
  reflects {c} h := by
    let U := Mod.forget (D := C) R
    have hl (s : Cone D) (i) : h.lift (U.mapCone s) ≫ (c.π.app i).hom = (s.π.app i).hom :=
      h.fac _ i
    let l (s : Cone D) : s.pt ⟶ c.pt := Mod.Hom.mk' (h.lift (U.mapCone s)) (by
      change action s.pt ≫ _ = R ◁ _ ≫ action c.pt
      apply h.hom_ext
      intro i
      change _ ≫ (c.π.app i).hom = _ ≫ (c.π.app i).hom
      erw [Category.assoc,hl,equivariant,Category.assoc,equivariant,← whiskerLeft_comp_assoc,hl])
    refine ⟨⟨l,fun s i => Mod.hom_ext _ _ (hl s i),?_⟩⟩
    intro s f hf
    apply Mod.hom_ext
    exact h.uniq (U.mapCone s) f.hom (fun i => congrArg Mod.Hom.hom (hf i))

variable [MonoidalClosed C]
@[instance_reducible] def createsColim : CreatesColimit D (Mod.forget (D := C) R) where
  lifts c h := by
    let U := Mod.forget (D := C) R
    let k : Cocone ((D ⋙ U) ⋙ tensorLeft R) := {
      pt := c.pt
      «ι» := {
        app := fun j => action (D.obj j) ≫ c.ι.app j
        naturality := by
          intro i j f
          change R ◁ (D.map f).hom ≫ _ = _ ≫ 𝟙 _
          erw [Category.comp_id,← equivariant_assoc,c.w] } }
    let H := isColimitOfPreserves (tensorLeft R) h
    let a := H.desc k
    have ha (i : I) : R ◁ c.ι.app i ≫ a = action (D.obj i) ≫ c.ι.app i := H.fac k i
    let X : CategoryTheory.Mod C R := {
      X := c.pt
      mod := {
        smul := a
        one_smul := by
          change η[R] ▷ c.pt ≫ a = (λ_ c.pt).hom
          apply (isColimitOfPreserves (tensorLeft (𝟙_ C)) h).hom_ext
          intro i
          change (𝟙_ C) ◁ c.ι.app i ≫ _ = (𝟙_ C) ◁ c.ι.app i ≫ _
          erw [whisker_exchange_assoc,ha,← Category.assoc,action_unit,leftUnitor_naturality]
          rfl
        mul_smul := by
          change μ[R] ▷ c.pt ≫ a = (α_ R R c.pt).hom ≫ R ◁ a ≫ a
          apply (isColimitOfPreserves (tensorLeft (R ⊗ R)) h).hom_ext
          intro i
          change (R ⊗ R) ◁ c.ι.app i ≫ _ = (R ⊗ R) ◁ c.ι.app i ≫ _
          erw [whisker_exchange_assoc,ha,← Category.assoc,action_mul,associator_naturality_right_assoc,
            ← whiskerLeft_comp_assoc,ha,whiskerLeft_comp,Category.assoc,Category.assoc,Category.assoc,ha]
          rfl } }
    let m : Cocone D := {
      pt := X
      «ι» := {
        app := fun i => Mod.Hom.mk' (c.ι.app i) (ha i).symm
        naturality := by
          intro i j f
          erw [Functor.const_obj_map,Category.comp_id]
          exact Mod.hom_ext _ _ (c.w f) } }
    exact ⟨m,Cocone.ext (Iso.refl _) (fun _ => Category.comp_id _)⟩
  reflects {c} h := by
    let U := Mod.forget (D := C) R
    have hd (s : Cocone D) (i) : (c.ι.app i).hom ≫ h.desc (U.mapCocone s) = (s.ι.app i).hom :=
      h.fac _ i
    let l (s : Cocone D) : c.pt ⟶ s.pt := Mod.Hom.mk' (h.desc (U.mapCocone s)) (by
      change action c.pt ≫ _ = R ◁ _ ≫ action s.pt
      apply (isColimitOfPreserves (tensorLeft R) h).hom_ext
      intro i
      change R ◁ (c.ι.app i).hom ≫ _ = R ◁ (c.ι.app i).hom ≫ _
      erw [← equivariant_assoc,hd,equivariant,← whiskerLeft_comp_assoc,hd]
      rfl)
    refine ⟨⟨l,fun s i => Mod.hom_ext _ _ (hd s i),?_⟩⟩
    intro s f hf
    apply Mod.hom_ext
    exact h.uniq (U.mapCocone s) f.hom (fun i => congrArg Mod.Hom.hom (hf i))

theorem created : ModulesSpec.Expected.created.{u,v,w} := by
  intro D cat mon closed A a
  exact ⟨⟨⟨fun {_} _ => ⟨fun {F} => createsLim F⟩⟩⟩,
    ⟨⟨fun {_} _ => ⟨fun {F} => createsColim F⟩⟩⟩⟩

open ConvolutionSpec
theorem complete : ModulesSpec.Expected.complete.{u} := by
  intro mon cl A alg
  have := LevelModel.orthLimits.{u}
  have := LevelModel.orthColimits.{u}
  obtain ⟨⟨a⟩,⟨b⟩⟩ := created.{u} A
  let U := Mod.forget (D := Sp) A
  exact ⟨hasLimits_of_hasLimits_createsLimits U,hasColimits_of_hasColimits_createsColimits U⟩
end IndexGeometry.TOP05.Modules
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
namespace IndexGeometry.TOP05.Modules
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {C : Type v} [Category.{w} C]
namespace Relative
variable [MonoidalCategory C] [SymmetricCategory C] (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [MonoidalClosed C] [HasEqualizers C]
attribute [local instance] monoidal symmetric

variable (X Y : C) (M : CategoryTheory.Mod C R)

lemma lin_free (f : (free R X).X ⊗ Y ⟶ M.X) :
    linear (free R X) M f ↔
    left (free R (X ⊗ Y)) ≫ (α_ R X Y).inv ≫ f =
      R ◁ ((α_ R X Y).inv ≫ f) ≫ left M := by
  have h : left (free R (X ⊗ Y)) ≫ (α_ R X Y).inv =
      R ◁ (α_ R X Y).inv ≫ (α_ R (R ⊗ X) Y).inv ≫ left (free R X) ▷ Y := by
    change ((α_ R R (X ⊗ Y)).inv ≫ μ[R] ▷ (X ⊗ Y)) ≫ _ =
      _ ≫ _ ≫ ((α_ R R X).inv ≫ μ[R] ▷ X) ▷ Y
    rw [Category.assoc,associator_inv_naturality_left,comp_whiskerRight,pentagon_inv_assoc]
  rw [← Category.assoc,h,Category.assoc,Category.assoc,whiskerLeft_comp,
    Category.assoc (R ◁ (α_ R X Y).inv),cancel_epi]
  erw [← cancel_epi (α_ R (R ⊗ X) Y).hom,Iso.hom_inv_id_assoc]
  rfl

def onGenerators (X Y : C) (f : free R X ⊗ free R Y ⟶ M) :=
  gen R X ▷ Y ≫ (free R X).X ◁ gen R Y ≫ π (free R X) (free R Y) ≫ f.hom

def restrictLinear (g : Y ⟶ obj (free R X) M) : free R (X ⊗ Y) ⟶ M :=
  Mod.Hom.mk' ((α_ R X Y).inv ≫ (free R X).X ◁ g ≫ ev (free R X) M)
    ((lin_free R X Y M _).mp (prelinear _ _ (ev_linear _ _) g))

lemma restrict_bij : Function.Bijective (restrictLinear R X Y M) := by
  constructor
  · intro f g e
    apply ext (free R X) M
    apply (cancel_epi (α_ R X Y).inv).mp
    exact congrArg Mod.Hom.hom e
  · intro f
    have h : linear (free R X) M ((α_ R X Y).hom ≫ f.hom) := by
      apply (lin_free R X Y M _).mpr
      erw [Iso.inv_hom_id_assoc]
      exact IsModHom.smul_hom (A := R) (f := f.hom)
    refine ⟨lift _ _ _ h,?_⟩
    apply Mod.hom_ext
    change (α_ R X Y).inv ≫ (free R X).X ◁ lift _ _ _ h ≫ ev _ _ = f.hom
    erw [lift_fac,Iso.inv_hom_id_assoc]

lemma gen_assoc : gen R (X ⊗ Y) ≫ (α_ R X Y).inv = gen R X ▷ Y := by
  rw [gen,gen,Category.assoc,associator_inv_naturality_left,
    comp_whiskerRight,leftUnitor_inv_whiskerRight,Category.assoc]

lemma bothFree : Function.Bijective (onGenerators R M X Y) := by
  have b := (equiv R (X ⊗ Y) M).bijective.comp
    ((restrict_bij R X Y M).comp ((equiv R Y (internal (free R X) M)).bijective.comp
      (adjEquiv (free R X) M (free R Y)).bijective))
  have e : onGenerators R M X Y = (equiv R (X ⊗ Y) M) ∘ restrictLinear R X Y M ∘
      (equiv R Y (internal (free R X) M)) ∘ (adjEquiv (free R X) M (free R Y)) := by
    funext f
    change _ = gen R (X ⊗ Y) ≫ (α_ R X Y).inv ≫
      (free R X).X ◁ (gen R Y ≫ (curryMap (free R X) M (free R Y) f).hom) ≫ ev _ _
    erw [← Category.assoc,gen_assoc,whiskerLeft_comp,Category.assoc,curry_fac]
    rfl
  rw [e]
  exact b

variable {X Y} {A B K L : C} {M N : CategoryTheory.Mod C R}

def fm (i : A ⟶ B) : free R A ⟶ free R B :=
  (equiv R A (free R B)).symm (i ≫ gen R B)

lemma unit_fm (i : A ⟶ B) : gen R A ≫ (fm R i).hom = i ≫ gen R B :=
  (equiv R A (free R B)).apply_symm_apply _

lemma restrict_wr (i : A ⟶ B) (f : free R B ⊗ free R Y ⟶ M) :
    onGenerators R M A Y (fm R i ▷ free R Y ≫ f) =
    i ▷ Y ≫ onGenerators R M B Y f := by
  unfold onGenerators
  erw [Mod.comp_hom',wr_assoc,whisker_exchange_assoc,← comp_whiskerRight_assoc,unit_fm,
    comp_whiskerRight,Category.assoc]

lemma restrict_wl (j : K ⟶ L) (f : free R X ⊗ free R L ⟶ M) :
    onGenerators R M X K (free R X ◁ fm R j ≫ f) =
    X ◁ j ≫ onGenerators R M X L f := by
  unfold onGenerators
  erw [Mod.comp_hom',wl_assoc,← whiskerLeft_comp_assoc,unit_fm,
    whiskerLeft_comp,Category.assoc,whisker_exchange_assoc]
  rfl

lemma restrict_post (f : free R X ⊗ free R Y ⟶ M) (p : M ⟶ N) :
    onGenerators R N X Y (f ≫ p) = onGenerators R M X Y f ≫ p.hom := by
  unfold onGenerators
  simp only [Mod.comp_hom',Category.assoc]

lemma lift_free (i : X ⟶ Y) (p : M ⟶ N) (h : HasLiftingProperty (fm R i) p) :
    HasLiftingProperty i p.hom where
  sq_hasLift {f g} sq := by
    let a := (equiv R X M).symm f
    let b := (equiv R Y N).symm g
    have ha : gen R X ≫ a.hom = f := (equiv R X M).apply_symm_apply _
    have hb : gen R Y ≫ b.hom = g := (equiv R Y N).apply_symm_apply _
    have e : CommSq a (fm R i) p b := by
      constructor
      apply (equiv R X N).injective
      change gen R X ≫ a.hom ≫ p.hom = gen R X ≫ (fm R i).hom ≫ b.hom
      erw [← Category.assoc,ha,← Category.assoc,unit_fm,Category.assoc,hb,sq.w]
    exact CommSq.HasLift.mk' {
      l := gen R Y ≫ e.lift.hom
      fac_left := by
        erw [← Category.assoc,← unit_fm,Category.assoc,← Mod.comp_hom',e.fac_left,ha]
      fac_right := by erw [Category.assoc,← Mod.comp_hom',e.fac_right,hb] }

open Functor.PushoutObjObj
lemma lift_pair (i : A ⟶ B) (j : K ⟶ L) (p : M ⟶ N)
    (s : (curriedTensor C).PushoutObjObj i j)
    (t : (curriedTensor (CategoryTheory.Mod C R)).PushoutObjObj (fm R i) (fm R j))
    (h : HasLiftingProperty s.ι p.hom) : HasLiftingProperty t.ι p where
  sq_hasLift {f g} sq := by
    let a := onGenerators R M B K (t.inl ≫ f)
    let b := onGenerators R M A L (t.inr ≫ f)
    let z := onGenerators R N B L g
    have ab : i ▷ K ≫ a = A ◁ j ≫ b := by
      unfold a b
      erw [← restrict_wr,← restrict_wl,← Category.assoc,t.isPushout.w,Category.assoc]
      rfl
    let d := s.isPushout.desc a b ab
    have dl : s.inl ≫ d = a := s.isPushout.inl_desc ..
    have dr : s.inr ≫ d = b := s.isPushout.inr_desc ..
    have e : CommSq d s.ι p.hom z := by
      constructor
      apply s.hom_ext
      · erw [← Category.assoc,dl,← Category.assoc,s.inl_ι]
        unfold a z
        erw [← restrict_post,Category.assoc,sq.w,t.inl_ι_assoc,restrict_wl]
        rfl
      · erw [← Category.assoc,dr,← Category.assoc,s.inr_ι]
        unfold b z
        erw [← restrict_post,Category.assoc,sq.w,t.inr_ι_assoc,restrict_wr]
        rfl
    obtain ⟨l,hl⟩ := (bothFree R B L M).2 e.lift
    refine CommSq.HasLift.mk' (show sq.LiftStruct from ⟨l,?_,?_⟩)
    · apply t.hom_ext
      · rw [t.inl_ι_assoc]
        apply (bothFree R B K M).1
        erw [restrict_wl,hl,← s.inl_ι_assoc,e.fac_left,dl]
      · rw [t.inr_ι_assoc]
        apply (bothFree R A L M).1
        erw [restrict_wr,hl,← s.inr_ι_assoc,e.fac_left,dr]
    · apply (bothFree R B L N).1
      erw [restrict_post,hl,e.fac_right]

open HomotopicalAlgebra
open MonoidalCategory.Arrow.PushoutProduct
variable [ModelCategory C] [ModelCategory (CategoryTheory.Mod C R)]
  (hf : ∀ {X Y : CategoryTheory.Mod C R} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom)
  (hw : ∀ {X Y : CategoryTheory.Mod C R} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)
  {D E : CategoryTheory.Mod C R}

include hf hw in
lemma reduce (i : D ⟶ E) (q : M ⟶ N) (hi : Cofibration i)
    (h : ∀ {S T : C} (k : S ⟶ T), Cofibration k →
      (WeakEquivalence i → WeakEquivalence k) → HasLiftingProperty (fm R k) q) :
    HasLiftingProperty i q := by
  by_cases a : WeakEquivalence i
  · have f : Fibration q := by
      rw [hf,fibration_iff,← trivialCofibrations_rlp]
      intro S T k hk
      obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff k).mp hk
      exact lift_free R k q (h k c fun _ => w)
    exact ModelCategory.cm4a _ _
  · have fq : trivialFibrations C q.hom := by
      rw [← cofibrations_rlp]
      intro S T k hk
      exact lift_free R k q (h k ((cofibration_iff _).mpr hk) fun e => (a e).elim)
    obtain ⟨f,w⟩ := (mem_trivialFibrations_iff _).mp fq
    have := (hf q).mpr f
    have := (hw q).mpr w
    exact ModelCategory.cm4b _ _

local instance mc : MonoidalClosed (CategoryTheory.Mod C R) := ⟨fun X => closed X⟩

include hf hw in
lemma lifting (h : ModulesSpec.pushoutProduct C) (i : D ⟶ E) (j : M ⟶ N)
    (hi : Cofibration i) (hj : Cofibration j)
    {V W : CategoryTheory.Mod C R} (p : V ⟶ W) (hp : Fibration p)
    (w : WeakEquivalence i ∨ WeakEquivalence j ∨ WeakEquivalence p) :
    HasLiftingProperty (i □ j).hom p := by
  rw [hasLiftingProperty_mk_iff']
  apply reduce R hf hw _ _ hi
  intro S T k ck wk
  rw [← hasLiftingProperty_mk_iff',hasLiftingProperty_mk_iff]
  apply reduce R hf hw _ _ hj
  intro U Z l cl wl
  rw [← hasLiftingProperty_mk_iff]
  let s := ofHasPushout (curriedTensor C) k l
  apply lift_pair R k l p s (ofHasPushout ..)
  obtain ⟨c,acyc⟩ := h k l ck cl s
  have := (hf p).mp hp
  rcases w with w | w | w
  · have := acyc (.inl (wk w))
    exact ModelCategory.cm4a _ _
  · have := acyc (.inr (wl w))
    exact ModelCategory.cm4a _ _
  · have := (hw p).mp w
    exact ModelCategory.cm4b _ _

include hf hw in
theorem transfer (h : ModulesSpec.pushoutProduct C) : ModulesSpec.pushoutProduct (CategoryTheory.Mod C R) := by
  intro D E M N i j hi hj s
  have lift {V W : CategoryTheory.Mod C R} (p : V ⟶ W) (hp : Fibration p)
      (w : WeakEquivalence i ∨ WeakEquivalence j ∨ WeakEquivalence p) :
      HasLiftingProperty s.ι p := by
    exact (ParametrizedAdjunction.hasLiftingProperty_iff MonoidalClosed.internalHomAdjunction₂
      s (Functor.PullbackObjObj.ofHasPullback ..)).mpr
      (hasLiftingProperty_mk_iff.mp (lifting R hf hw h i j hi hj p hp w))
  constructor
  · rw [cofibration_iff,← trivialFibrations_llp]
    intro V W p hp
    obtain ⟨f,w⟩ := (mem_trivialFibrations_iff _).mp hp
    exact lift p f (.inr (.inr w))
  · intro w
    suffices trivialCofibrations (CategoryTheory.Mod C R) s.ι from
      ((mem_trivialCofibrations_iff _).mp this).2
    rw [← fibrations_llp]
    intro V W p hp
    exact lift p ((fibration_iff _).mpr hp) (w.imp_right Or.inl)

def basis : Mod.regular R ⟶ free R (𝟙_ C) :=
  Mod.Hom.mk' (ρ_ R).inv (by
    change μ[R] ≫ (ρ_ R).inv = R ◁ (ρ_ R).inv ≫ (α_ R R _).inv ≫ μ[R] ▷ (𝟙_ C)
    rw [whiskerLeft_rightUnitor_inv,Category.assoc,Iso.hom_inv_id_assoc,
      rightUnitor_inv_naturality])

lemma restrict_basis (f : Mod.regular R ⟶ N) :
    basis R ≫ (equiv R (𝟙_ C) N).symm (η[R] ≫ f.hom) = f := by
  apply Mod.hom_ext
  have e : μ[R] ≫ f.hom = R ◁ f.hom ≫ left N := IsModHom.smul_hom (A := R) (f := f.hom)
  change (ρ_ R).inv ≫ R ◁ (η[R] ≫ f.hom) ≫ left N = f.hom
  erw [whiskerLeft_comp,Category.assoc,← e,← Category.assoc (R ◁ η[R]),MonObj.mul_one,
    Iso.inv_hom_id_assoc]

include hf hw in
lemma cofUnit (co : IsCofibrant (𝟙_ C)) : IsCofibrant (Mod.regular R) := by
  rw [isCofibrant_iff,cofibration_iff,← trivialFibrations_llp]
  intro M N p h
  obtain ⟨a,b⟩ := (mem_trivialFibrations_iff _).mp h
  have := (hf p).mp a
  have := (hw p).mp b
  have := ModelCategory.cm4b (initial.to (𝟙_ C)) p.hom
  constructor
  intro f g sq
  have c : CommSq (initial.to M.X) (initial.to (𝟙_ C)) p.hom (η[R] ≫ g.hom) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let l := (equiv R (𝟙_ C) M).symm c.lift
  have t : l ≫ p = (equiv R (𝟙_ C) N).symm (η[R] ≫ g.hom) := by
    apply (equiv R (𝟙_ C) N).injective
    rw [Equiv.apply_symm_apply]
    have e : gen R (𝟙_ C) ≫ l.hom = c.lift := (equiv R (𝟙_ C) M).apply_symm_apply _
    change gen R (𝟙_ C) ≫ l.hom ≫ p.hom = _
    erw [← Category.assoc,e,c.fac_right]
  exact CommSq.HasLift.mk' {
    l := basis R ≫ l
    fac_left := initialIsInitial.hom_ext _ _
    fac_right := by rw [Category.assoc,t,restrict_basis] }
end Relative

open HomotopicalAlgebra
theorem flat : ModulesSpec.Expected.flat.{v,w} := by
  intro D cat model mon A alg tm tr X Y cx cy f wf
  exact (tr.2 _).mp (ModuleCofiberTriangles.FreeComparison.preservesWeak
    (ModuleCofiberTriangles.FreeComparison.adj A) (fun p => (tr.1 p).mp) f)

theorem descent : ModulesSpec.Expected.descent.{u,v,w} := by
  intro D cat model mon sym cl cu box A alg comm tm tr
  let E := CategoryTheory.Mod D A
  let : MonoidalCategory E := Relative.monoidal
  let : SymmetricCategory E := Relative.symmetric
  let : MonoidalClosed E := Relative.mc A
  have h : DerivedSmash.BoxLaw E := Relative.transfer A tr.1 tr.2 box
  have cm : (cofibrantObjects E).IsMonoidal := {
    prop_unit := Relative.cofUnit A tr.1 tr.2 cu
    prop_tensor X Y hx hy := DerivedSmash.leftObj _ (DerivedSmash.leftTensor h X hx) Y hy }
  obtain ⟨exactness,colims⟩ := preserve.{u} (D := E) h
  exact ⟨inferInstance,inferInstance,inferInstance,cm,⟨balanced A⟩,h,
    DerivedSmash.descend (weakEquivalences E).Q h,exactness,colims⟩

lemma reflect [ModelCategory C] {D : Type*} [Category* D] (Q : C ⥤ D)
    [Q.IsLocalization (weakEquivalences C)] {E : Type*} [Category* E] (V : D ⥤ E)
    (h : ∀ {X Y : C} (f : X ⟶ Y), IsIso (V.map (Q.map f)) → WeakEquivalence f) :
    V.ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    let K := CofibrantObject.ι ⋙ Q
    let := Localization.essSurj K (weakEquivalences (CofibrantObject C))
    let T := FibrantObject.ι ⋙ Q
    let := Localization.essSurj T (weakEquivalences (FibrantObject C))
    let A := K.objPreimage X
    let B := T.objPreimage Y
    let s : Q.obj A.obj ≅ X := K.objObjPreimageIso X
    let t : Q.obj B.obj ≅ Y := T.objObjPreimageIso Y
    obtain ⟨g,hg⟩ := map_surjective_of_isLocalization Q A.obj B.obj (s.hom ≫ f ≫ t.inv)
    have wg := h g (by rw [hg,V.map_comp,V.map_comp]; infer_instance)
    have := Localization.inverts Q (weakEquivalences C) g ((weakEquivalence_iff _).mp wg)
    rw [show f = s.inv ≫ Q.map g ≫ t.hom by simp [hg]]
    infer_instance

open TriangleSpec TelescopeSpec OrthogonalComparison ConvolutionSpec
open OrthogonalSpec (restriction)
open Triangles (P πfac)
theorem maps : ModulesSpec.Expected.maps.{u} := by
  intro model mon hw A alg tm tr
  let U := Mod.forget (D := Sp) A
  let W := (weakEquivalences Sp).inverseImage U
  have comp : ∃ k : H.{u} ≌ (weakEquivalences Sp.{u}).Localization,
      Nonempty ((weakEquivalences Sp).Q ⋙ k.inverse ≅ restriction ⋙ L) := by
    rw [hw]
    obtain ⟨_,_,k,_,_,_,_,hk,_⟩ := OrthogonalComparison.theorem1_8.{u}
    exact ⟨k,hk⟩
  obtain ⟨k,⟨hk⟩⟩ := comp
  obtain ⟨_,_,_,G,V₀,_,⟨b⟩,_,_,⟨adj⟩⟩ := derivedFree A (flat A tr)
  let F := k.functor ⋙ G
  let V := V₀ ⋙ k.inverse
  let a : F ⊣ V := k.toAdjunction.comp adj
  let v : W.Q ⋙ V ≅ U ⋙ restriction ⋙ L :=
    (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight b _ ≪≫
      Functor.associator .. ≪≫ Functor.isoWhiskerLeft U hk
  refine ⟨F,V,⟨a⟩,?_,⟨v⟩,Triangles.sphereSeq,rfl,fun j => ⟨P j,⟨πfac j⟩,?_⟩⟩
  · have hw' : weakEquivalences (CategoryTheory.Mod Sp A) = W := by
      ext X Y f
      rw [← weakEquivalence_iff,tr.2,weakEquivalence_iff]
      rfl
    have : W.Q.IsLocalization (weakEquivalences (CategoryTheory.Mod Sp A)) := by
      rw [hw']
      infer_instance
    apply reflect W.Q
    intro X Y f hf
    apply (tr.2 f).mpr
    rw [weakEquivalence_iff,hw]
    intro j
    let g := restriction.map f.hom
    have eg : L.map g = v.inv.app X ≫ V.map (W.Q.map f) ≫ v.hom.app Y := by
      change (U ⋙ restriction ⋙ L).map f = _ ≫ (W.Q ⋙ V).map f ≫ _
      rw [NatTrans.naturality,Iso.inv_hom_id_app_assoc]
    change IsIso ((Sequential.stableGroupFunctor j).map g)
    have eq : (Sequential.stableGroupFunctor j).map g =
        (πfac j).inv.app _ ≫ (P j).map (L.map g) ≫ (πfac j).hom.app _ := by
      change _ = _ ≫ (L ⋙ P j).map g ≫ _
      rw [NatTrans.naturality,Iso.inv_hom_id_app_assoc]
    rw [eq,eg,Functor.map_comp,Functor.map_comp]
    infer_instance
  · obtain ⟨p,_⟩ := Triangles.additive.{u}
    obtain ⟨e,h⟩ := DegreeLocalization.represent.{u} j
    refine ⟨fun M => (a.homEquiv (DegreeLocalization.sphere j) M).trans (e (V.obj M)).toEquiv,?_⟩
    intro M N f z
    simp only [Equiv.trans_apply,a.homEquiv_naturality_right]
    exact h (V.map f) _
end IndexGeometry.TOP05.Modules

namespace IndexGeometry.TOP05.Modules
open CategoryTheory.MorphismProperty HomotopicalAlgebra ModulesSpec
universe u
namespace Diagram
set_option linter.unusedSectionVars false
variable {C : Type (u+1)} [Category.{u} C]
variable [HasLimitsOfSize.{u,u} C] [HasColimitsOfSize.{u,u} C]
variable (J : Type u) [Category.{u} J] (P : MorphismProperty C)
set_option backward.isDefEq.respectTransparency false

def tests : MorphismProperty (J ⥤ C) :=
  ofHoms (fun t : J × P.toSet => (evaluationLeftAdjoint C t.1).map (P.homFamily t.2))

lemma right : (tests J P).rlp = P.rlp.functorCategory J := by
  ext X Y p
  constructor
  · intro h j A B i hi
    let t : P.toSet := ⟨Arrow.mk i,hi⟩
    have hh : tests J P ((evaluationLeftAdjoint C j).map i) :=
      @ofHoms.mk _ _ (J × P.toSet) _ _ (fun z => (evaluationLeftAdjoint C z.1).map (P.homFamily z.2)) (j,t)
    exact ((evaluationAdjunctionRight C j).hasLiftingProperty_iff i p).mp (h _ hh)
  · rintro h A B i ⟨⟨j,t⟩⟩
    exact ((evaluationAdjunctionRight C j).hasLiftingProperty_iff _ p).mpr (h j _ t.2)

lemma app {X Y : J ⥤ C} (f : X ⟶ Y) (hf : (P.rlp.functorCategory J).llp f) (j : J) :
    P.rlp.llp (f.app j) := by
  intro A B p hp
  apply ((evaluationAdjunctionLeft C j).hasLiftingProperty_iff f p).mpr
  apply hf
  intro k D E i hi
  have : HasLiftingProperty i p := hp i hi
  change HasLiftingProperty i (Limits.Pi.map (fun _ : k ⟶ j => p))
  infer_instance

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType
lemma small (hc : compactSources P) : HasSmallObjectArgument.{u} (tests J P) := by
  have := hc.1
  refine ⟨⟨Cardinal.aleph0.{u},inferInstance,inferInstance,{
    isSmall := by unfold tests; infer_instance
    preservesColimit := ?_ }⟩⟩
  rintro A B X Y i ⟨⟨j,t⟩⟩ f hf
  let V := (evaluation J C).obj j
  have h : PreservesColimit (hf.F ⋙ V) (coyoneda.obj (Opposite.op t.val.left)) := by
    refine hc.2 _ t.2 _ _ (isColimitOfPreserves V hf.isColimit) ?_
    intro k
    refine app J P (hf.incl.app k) ?_ j
    rw [← right]
    let T := tests J P
    have le : (coproducts.{u} (ofHoms T.homFamily)).pushouts ≤ T.rlp.llp := by
      rw [ofHoms_homFamily]
      refine le_trans (pushouts_le_llp_rlp _) ?_
      rw [rlp_coproducts]
    exact ((hf.transfiniteCompositionOfShape T.homFamily).ofLE le).mem_incl_app k
  let e : coyoneda.obj (Opposite.op ((evaluationLeftAdjoint C j).obj t.val.left)) ≅
      V ⋙ coyoneda.obj (Opposite.op t.val.left) :=
    NatIso.ofComponents (fun X => ((evaluationAdjunctionRight C j).homEquiv t.val.left X).toIso)
      (by intro X Y f; ext g; exact (evaluationAdjunctionRight C j).homEquiv_naturality_right g f)
  exact preservesColimit_of_natIso hf.F e.symm

lemma wfs (hc : compactSources P) :
    IsWeakFactorizationSystem (P.rlp.functorCategory J).llp (P.rlp.functorCategory J) := by
  rw [← right]
  have := small J P hc
  exact .mk' _ _ (fun i p hi hp => hi p hp)

lemma model [ModelCategory C] (hc : generated (C := C)) :
    ∃ _ : ModelCategory (J ⥤ C), weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J ∧
      fibrations (J ⥤ C) = (fibrations C).functorCategory J ∧
      cofibrations (J ⥤ C) = ((trivialFibrations C).functorCategory J).llp ∧
      cofibrations (J ⥤ C) ≤ (cofibrations C).functorCategory J := by
  obtain ⟨P,Q,hP,hQ,eP,eQ⟩ := hc
  let F := (fibrations C).functorCategory J
  let W := (weakEquivalences C).functorCategory J
  let T := (trivialFibrations C).functorCategory J
  have wt : W.HasTwoOutOfThreeProperty := by
    refine { comp_mem := ?_, of_precomp := ?_, of_postcomp := ?_ }
    · intro A B D f g hf hg j
      exact (weakEquivalences C).comp_mem _ _ (hf j) (hg j)
    · intro A B D f g hg h j
      exact (weakEquivalences C).of_postcomp (f.app j) (g.app j) (hg j) (h j)
    · intro A B D f g hf h j
      exact (weakEquivalences C).of_precomp (f.app j) (g.app j) (hf j) (h j)
  have a : IsWeakFactorizationSystem T.llp T := by unfold T; rw [← eP]; exact wfs J P hP
  have b : IsWeakFactorizationSystem F.llp F := by unfold F; rw [← eQ]; exact wfs J Q hQ
  have sub : T ≤ F := fun _ _ _ h j => (h j).1
  have ac : F.llp ≤ W := by
    intro A B i hi j
    unfold F at hi
    rw [← eQ] at hi
    have hj := app J Q _ hi j
    rw [eQ,fibrations_llp] at hj
    exact hj.2
  have eq : T.llp ⊓ W = F.llp := by
    apply le_antisymm
    · intro A B i hi
      let d := factorizationData F.llp F i
      have wi := ac _ d.hi
      have hp := W.of_precomp d.i d.p wi (d.fac.symm ▸ hi.2)
      have : HasLiftingProperty i d.p := hi.1 d.p (fun j => ⟨d.hp j,hp j⟩)
      exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi
    · exact le_inf (antitone_llp sub) ac
  let _ : CategoryWithFibrations (J ⥤ C) := ⟨F⟩
  let _ : CategoryWithCofibrations (J ⥤ C) := ⟨T.llp⟩
  let _ : CategoryWithWeakEquivalences (J ⥤ C) := ⟨W⟩
  have a' : IsWeakFactorizationSystem T.llp (F ⊓ W) := by
    rw [show F ⊓ W = T by ext X Y f; exact ⟨fun h j => ⟨h.1 j,h.2 j⟩,fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩⟩]
    exact a
  have b' : IsWeakFactorizationSystem (T.llp ⊓ W) F := by rw [eq]; exact b
  refine ⟨@ModelCategory.mk' _ _ _ _ _ _ _ wt a' b',rfl,rfl,rfl,?_⟩
  change T.llp ≤ _
  unfold T
  rw [← eP,← trivialFibrations_llp,← eP]
  exact fun _ _ i hi j => app J P i hi j

lemma projective_iff [ModelCategory C] [ModelCategory (J ⥤ C)]
    (ht : cofibrations (J ⥤ C) = ((trivialFibrations C).functorCategory J).llp)
    (D : J ⥤ C) : projective D ↔ IsCofibrant D := by
  rw [isCofibrant_iff,cofibration_iff,ht]
  constructor
  · intro hd X Y p hp
    constructor
    intro a b sq
    obtain ⟨g,hg⟩ := hd p (fun j => (mem_trivialFibrations_iff _).mp (hp j)) b
    exact ⟨⟨⟨g,initialIsInitial.hom_ext _ _,hg⟩⟩⟩
  · intro hd X Y p hp f
    have := hd p (fun j => (mem_trivialFibrations_iff _).mpr (hp j))
    let s : CommSq (initial.to X) (initial.to D) p f := ⟨initialIsInitial.hom_ext _ _⟩
    exact ⟨s.lift,s.fac_right⟩

lemma derive [ModelCategory C] (hc : generated (C := C)) : computes (C := C) J := by
  obtain ⟨m,hw,hf,ht,ha⟩ := model J hc
  let W := (weakEquivalences C).functorCategory J
  let Q := (weakEquivalences C).Q
  let L : (J ⥤ C) ⥤ C := colim
  have pr := projective_iff (C := C) J ht
  have ac {X Y : J ⥤ C} (f : X ⟶ Y) [Cofibration f] [WeakEquivalence f] :
      WeakEquivalence (L.map f) := by
    rw [weakEquivalence_iff]
    suffices h : trivialCofibrations C (L.map f) from h.2
    rw [← fibrations_llp]
    intro A B p hp
    apply colimConstAdj.hasLiftingProperty_iff _ _ |>.mpr
    have : Fibration ((Functor.const J).map p) := by
      rw [fibration_iff,hf]
      exact fun _ => hp
    exact ModelCategory.cm4a _ _
  have d : (CofibrantObject.localizerMorphism (J ⥤ C)).Derives (L ⋙ Q) := by
    intro X Y f h
    apply (weakEquivalences C).Q_inverts
    have : WeakEquivalence f.hom := (weakEquivalence_iff _).mpr h
    obtain ⟨r⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f.hom))
    have := ac r.i
    have := ac r.s
    have : WeakEquivalence (L.map r.p) := weakEquivalence_of_precomp_of_fac
      (show L.map r.s ≫ L.map r.p = 𝟙 _ by rw [← L.map_comp,r.s_p,L.map_id])
    change weakEquivalences C (L.map f.hom)
    rw [← weakEquivalence_iff,← r.fac,L.map_comp]
    infer_instance
  have := d.hasPointwiseLeftDerivedFunctor
  have : W.Q.IsLocalization (weakEquivalences (J ⥤ C)) := by rw [hw]; infer_instance
  let G := (L ⋙ Q).totalLeftDerived W.Q (weakEquivalences (J ⥤ C))
  let c := (L ⋙ Q).totalLeftDerivedCounit W.Q (weakEquivalences (J ⥤ C))
  have iso (X : J ⥤ C) (h : IsCofibrant X) : IsIso (c.app X) := d.isIso' c ⟨X,h⟩
  have der : G.IsLeftDerivedFunctor c (weakEquivalences (J ⥤ C)) := inferInstance
  have der' : G.IsLeftDerivedFunctor c W := by
    exact ⟨der.isRightKanExtension⟩
  refine ⟨G,c,der',?_,?_⟩
  · intro D hd
    have h := (pr D).mp hd
    refine ⟨iso D h,fun j => ?_⟩
    have hi := ha _ ((cofibration_iff _).mp h) j
    exact (isCofibrant_iff_of_isInitial _ (IsInitial.isInitialObj ((evaluation J C).obj j)
      _ initialIsInitial)).mpr ((cofibration_iff _).mpr hi)
  · intro D
    let r := factorizationData (cofibrations (J ⥤ C)) (trivialFibrations (J ⥤ C)) (initial.to D)
    have h := (isCofibrant_iff_of_isInitial r.i initialIsInitial).mpr ((cofibration_iff _).mpr r.hi)
    have hp : W r.p := by unfold W; exact hw ▸ r.hp.2
    have hq : (fibrations C).functorCategory J r.p := by exact hf ▸ r.hp.1
    have := W.Q_inverts _ hp
    have := iso r.Z h
    exact ⟨r.Z,r.p,(pr _).mpr h,fun j => (mem_trivialFibrations_iff _).mp ⟨hq j,hp j⟩,
      ⟨(G.mapIso (asIso (W.Q.map r.p))).symm ≪≫ asIso (c.app r.Z)⟩⟩

end Diagram

theorem hocolim : ModulesSpec.Expected.hocolim.{u} := by
  intro D cat lim col model gen I ic
  exact Diagram.derive I gen
end IndexGeometry.TOP05.Modules

namespace IndexGeometry.TOP05.Modules
open CategoryTheory.MorphismProperty HomotopicalAlgebra ModulesSpec
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj MonoidalClosed

namespace Cofree
universe u v
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C] (R : C) [MonObj R]
def move (X : C) := (α_ R R X).inv ≫ μ[R] ▷ X
@[reassoc]
lemma move_nat {X Y : C} (f : X ⟶ Y) :
    R ◁ R ◁ f ≫ move R Y = move R X ≫ R ◁ f := by
  rw [move,move,associator_inv_naturality_right_assoc,whisker_exchange,Category.assoc]

lemma move_unit (X : C) : R ◁ η[R] ▷ X ≫ move R X = R ◁ (λ_ X).hom := by
  rw [move,associator_inv_naturality_middle_assoc,← comp_whiskerRight,MonObj.mul_one,triangle_assoc_comp_right]

lemma move_mul (X : C) :
    R ◁ μ[R] ▷ X ≫ move R X =
    R ◁ (α_ R R X).hom ≫ move R (R ⊗ X) ≫ move R X := by
  have h : R ◁ μ[R] ≫ μ[R] = (α_ R R R).inv ≫ μ[R] ▷ R ≫ μ[R] := by
    rw [MonObj.mul_assoc,Iso.inv_hom_id_assoc]
  unfold move
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight,h,
    comp_whiskerRight,comp_whiskerRight,Category.assoc,
    associator_inv_naturality_left_assoc,pentagon_hom_inv_inv_inv_inv_assoc]

variable (Y : C)
abbrev maps := (ihom R).obj Y
def ev : R ⊗ maps R Y ⟶ Y := uncurry (𝟙 _)
def scalar := curry (move R _ ≫ ev R Y)
lemma fac : R ◁ scalar R Y ≫ ev R Y = move R _ ≫ ev R Y := by
  rw [ev,← uncurry_natural_left,Category.comp_id,scalar,uncurry_curry,ev]
lemma ext {X : C} {g h : X ⟶ maps R Y} (e : R ◁ g ≫ ev R Y = R ◁ h ≫ ev R Y) :
    g = h := by
  rw [ev,← uncurry_natural_left,← uncurry_natural_left,Category.comp_id,Category.comp_id] at e
  exact ((ihom.adjunction R).homEquiv _ _).symm.injective e

def obj : CategoryTheory.Mod C R where
  X := maps R Y
  mod := {
    smul := scalar R Y
    one_smul := by
      apply ext R Y
      change R ◁ (η[R] ▷ _ ≫ scalar R Y) ≫ ev R Y = R ◁ (λ_ _).hom ≫ ev R Y
      rw [whiskerLeft_comp,Category.assoc,fac,← Category.assoc,move_unit]
    mul_smul := by
      apply ext R Y
      change R ◁ (μ[R] ▷ _ ≫ scalar R Y) ≫ ev R Y =
        R ◁ ((α_ R R _).hom ≫ R ◁ scalar R Y ≫ scalar R Y) ≫ ev R Y
      simp only [whiskerLeft_comp,Category.assoc,fac,move_nat_assoc]
      rw [← Category.assoc,move_mul,Category.assoc,Category.assoc] }

variable (M : CategoryTheory.Mod C R)
def act : R ⊗ M.X ⟶ M.X := γ[R,M.X]
lemma unc (f : M.X ⟶ Y) : R ◁ curry (act R M ≫ f) ≫ ev R Y = act R M ≫ f := by
  rw [ev,← uncurry_natural_left,Category.comp_id,uncurry_curry]
def lift (f : M.X ⟶ Y) : M ⟶ obj R Y := by
  let g := curry (act R M ≫ f)
  have e : act R M ≫ g = R ◁ g ≫ scalar R Y := by
    apply ext R Y
    have h : μ[R] ▷ M.X ≫ act R M = (α_ R R M.X).hom ≫ R ◁ act R M ≫ act R M :=
      ModObj.mul_smul (M := R) M.X
    unfold g
    rw [whiskerLeft_comp,Category.assoc,unc,whiskerLeft_comp,Category.assoc,fac,
      move_nat_assoc,unc,move,Category.assoc,← Category.assoc (μ[R] ▷ M.X),h,
      Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  exact Mod.Hom.mk' g e
def atUnit (g : M ⟶ obj R Y) := gen R M.X ≫ R ◁ g.hom ≫ ev R Y
lemma inv (g : M ⟶ obj R Y) : lift R Y M (atUnit R Y M g) = g := by
  apply Mod.hom_ext
  apply ext R Y
  change R ◁ curry (act R M ≫ atUnit R Y M g) ≫ ev R Y = _
  have h : act R M ≫ g.hom = R ◁ g.hom ≫ scalar R Y := IsModHom.smul_hom (A := R) (f := g.hom)
  have hu : gen R (R ⊗ M.X) ≫ move R M.X = 𝟙 _ := by
    rw [gen,move,Category.assoc,associator_inv_naturality_left_assoc,← comp_whiskerRight,MonObj.one_mul,
      leftUnitor_whiskerRight,Iso.inv_hom_id_assoc,Iso.inv_hom_id]
  rw [unc,atUnit,← Category.assoc,← gen_nat,Category.assoc,← whiskerLeft_comp_assoc,h,
    whiskerLeft_comp,Category.assoc,fac,move_nat_assoc (Y := maps R Y) R g.hom,← Category.assoc,hu,Category.id_comp]
def equiv : (M.X ⟶ Y) ≃ (M ⟶ obj R Y) where
  toFun := lift R Y M
  invFun := atUnit R Y M
  left_inv f := by
    change gen R M.X ≫ R ◁ curry (act R M ≫ f) ≫ ev R Y = f
    have h : η[R] ▷ M.X ≫ act R M = (λ_ M.X).hom := ModObj.one_smul (M := R) M.X
    rw [unc,gen,Category.assoc,← Category.assoc (η[R] ▷ _),h,Iso.inv_hom_id_assoc]
  right_inv := inv R Y M
lemma adj : (Mod.forget (D := C) R).IsLeftAdjoint := by
  let e : ∀ X Y, ((Mod.forget (D := C) R).obj X ⟶ Y) ≃ (X ⟶ obj R Y) :=
    fun X Y => equiv R Y X
  have h : ∀ X X' Y f g, e X Y ((Mod.forget (D := C) R).map f ≫ g) = f ≫ e X' Y g := by
    intro X X' Y f g
    apply Mod.hom_ext
    apply ext R Y
    have w : act R X ≫ f.hom = R ◁ f.hom ≫ act R X' := IsModHom.smul_hom (A := R) (f := f.hom)
    change R ◁ curry (act R X ≫ f.hom ≫ g) ≫ ev R Y =
      R ◁ (f.hom ≫ curry (act R X' ≫ g)) ≫ ev R Y
    rw [unc,whiskerLeft_comp,Category.assoc,unc,← Category.assoc,w,Category.assoc]
  exact ⟨_,⟨Adjunction.adjunctionOfEquivRight e h⟩⟩

end Cofree
universe u v w
theorem cofree : ModulesSpec.Expected.cofree.{v,w} := by
  intro D cat mon cl A alg
  exact Cofree.adj A

namespace Transfer
variable {C : Type (u+1)} [Category.{u} C]
variable {E : Type (u+1)} [Category.{u} E] [HasLimitsOfSize.{u,u} E] [HasColimitsOfSize.{u,u} E]
variable {F : C ⥤ E} {U : E ⥤ C} (a : F ⊣ U) (P : MorphismProperty C)
include a in
lemma right : (imageTests F P).rlp = P.rlp.inverseImage U := by
  ext X Y p
  constructor
  · intro h A B i hi
    have hh : imageTests F P (F.map i) :=
      @ofHoms.mk _ _ P.toSet _ _ (fun z => F.map (P.homFamily z)) ⟨Arrow.mk i,hi⟩
    exact (a.hasLiftingProperty_iff i p).mp (h _ hh)
  · rintro h A B i ⟨t⟩
    exact (a.hasLiftingProperty_iff _ p).mpr (h _ t.2)

variable [U.IsLeftAdjoint]
include a in
lemma under (L : C ⥤ C) (e : F ⋙ U ≅ L) :
    (imageTests F P).rlp.llp ≤ (imageTests L P).rlp.llp.inverseImage U := by
  intro X Y i hi A B p hp
  let b := Adjunction.ofIsLeftAdjoint U
  apply (b.hasLiftingProperty_iff i p).mpr
  apply hi
  rintro Z W f ⟨t⟩
  apply (b.hasLiftingProperty_iff (F.map (P.homFamily t)) p).mp
  change HasLiftingProperty ((F ⋙ U).map (P.homFamily t)) p
  have hh : imageTests L P (L.map (P.homFamily t)) :=
    @ofHoms.mk _ _ P.toSet _ _ (fun z => L.map (P.homFamily z)) t
  have h : (imageTests L P).rlp.llp (L.map (P.homFamily t)) := le_llp_rlp _ _ hh
  rw [← (imageTests L P).rlp.llp.cancel_left_of_respectsIso (e.hom.app _),
    ← e.hom.naturality,(imageTests L P).rlp.llp.cancel_right_of_respectsIso] at h
  exact h p hp

include a in
lemma compact (L : C ⥤ C) (e : F ⋙ U ≅ L)
    (hc : compactAlong P (imageTests L P).rlp.llp) : compactSources (imageTests F P) := by
  have := hc.1
  refine ⟨by unfold imageTests; infer_instance,?_⟩
  rintro A B i ⟨t⟩ D c h hi
  have : PreservesColimit (D ⋙ U) (coyoneda.obj (Opposite.op t.val.left)) :=
    hc.2 _ t.2 _ _ (isColimitOfPreserves U h) (fun j => under a P L e _ (hi j))
  let eq : coyoneda.obj (Opposite.op (F.obj t.val.left)) ≅
      U ⋙ coyoneda.obj (Opposite.op t.val.left) :=
    NatIso.ofComponents (fun X => (a.homEquiv t.val.left X).toIso)
      (by intro X Y f; ext g; exact a.homEquiv_naturality_right g f)
  exact preservesColimit_of_natIso D eq.symm

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType
lemma wfs (T : MorphismProperty E) (hc : compactSources T) :
    IsWeakFactorizationSystem T.rlp.llp T.rlp := by
  have := hc.1
  have sm : HasSmallObjectArgument.{u} T := by
    refine ⟨⟨Cardinal.aleph0.{u},inferInstance,inferInstance,{
      preservesColimit := ?_ }⟩⟩
    intro A B X Y i hi f hf
    refine hc.2 i hi _ _ hf.isColimit ?_
    intro k
    have le : (coproducts.{u} (ofHoms T.homFamily)).pushouts ≤ T.rlp.llp := by
      rw [ofHoms_homFamily]
      refine le_trans (pushouts_le_llp_rlp _) ?_
      rw [rlp_coproducts]
    exact ((hf.transfiniteCompositionOfShape T.homFamily).ofLE le).mem_incl_app k
  exact .mk' _ _ (fun i p hi hp => hi p hp)
include a in
lemma transfer [ModelCategory C] (L : C ⥤ C) (e : F ⋙ U ≅ L)
    (Q : MorphismProperty C)
    (hp : compactAlong P (imageTests L P).rlp.llp)
    (hq : compactAlong Q (imageTests L Q).rlp.llp)
    (ep : P.rlp = trivialFibrations C) (eq : Q.rlp = fibrations C)
    (ac : (imageTests L Q).rlp.llp ≤ weakEquivalences C) :
    ∃ _ : ModelCategory E, fibrations E = (fibrations C).inverseImage U ∧
      weakEquivalences E = (weakEquivalences C).inverseImage U ∧ generated (C := E) := by
  let B := (fibrations C).inverseImage U
  let W := (weakEquivalences C).inverseImage U
  let T := (trivialFibrations C).inverseImage U
  have p : (imageTests F P).rlp = T := by rw [right a,ep]
  have q : (imageTests F Q).rlp = B := by rw [right a,eq]
  have ip := compact a P L e hp
  have iq := compact a Q L e hq
  have wt : W.HasTwoOutOfThreeProperty := by unfold W; infer_instance
  have a₁ : IsWeakFactorizationSystem T.llp T := by rw [← p]; exact wfs _ ip
  have a₂ : IsWeakFactorizationSystem B.llp B := by rw [← q]; exact wfs _ iq
  have sub : T ≤ B := fun _ _ _ h => h.1
  have acy : B.llp ≤ W := by
    rw [← q]
    exact fun _ _ i hi => ac _ (under a Q L e i hi)
  have r : T.llp ⊓ W = B.llp := by
    apply le_antisymm
    · intro A D i hi
      let d := factorizationData B.llp B i
      have hw := W.of_precomp d.i d.p (acy _ d.hi) (d.fac.symm ▸ hi.2)
      have : HasLiftingProperty i d.p := hi.1 d.p ⟨d.hp,hw⟩
      exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi
    · exact le_inf (antitone_llp sub) acy
  let _ : CategoryWithFibrations E := ⟨B⟩
  let _ : CategoryWithCofibrations E := ⟨T.llp⟩
  let _ : CategoryWithWeakEquivalences E := ⟨W⟩
  have b : IsWeakFactorizationSystem (T.llp ⊓ W) B := by rw [r]; exact a₂
  exact ⟨@ModelCategory.mk' _ _ _ _ _ _ _ wt a₁ b,rfl,rfl,_,_,ip,iq,p,q⟩

end Transfer

theorem transfer : ModulesSpec.Expected.transfer.{u} := by
  intro D cat lim col model mon cl A alg P Q ep eq hp hq ac
  let U := Mod.forget (D := D) A
  obtain ⟨⟨l⟩,⟨c⟩⟩ := created.{u} A
  have := hasLimits_of_hasLimits_createsLimits U
  have := hasColimits_of_hasColimits_createsColimits U
  have := cofree A
  obtain ⟨F,a,e,_⟩ := strictFree A
  obtain ⟨m,hf,hw,g⟩ := Transfer.transfer a P (tensorLeft A) e Q hp hq ep eq ac
  refine ⟨m,⟨?_,?_⟩,g⟩
  · intro X Y f
    rw [fibration_iff,hf,fibration_iff]
    rfl
  · intro X Y f
    rw [weakEquivalence_iff,hw,weakEquivalence_iff]
    rfl
end IndexGeometry.TOP05.Modules

namespace IndexGeometry.TOP05.Modules
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra
open ModulesSpec
universe u v w r t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section
variable {C : Type v} [Category.{w} C] [ModelCategory C]
    {E : Type t} [Category.{r} E] (Q : C ⥤ E)

lemma cofiberObjects {A B D : C} {i : A ⟶ B} {q : B ⟶ D} (h : SmashSpec.cofiber i q) :
    IsCofibrant A ∧ IsCofibrant B ∧ IsCofibrant D := by
  obtain ⟨ha,hi,O,ho,f,g,s⟩ := h
  exact ⟨ha,isCofibrant_of_cofibration i,(isCofibrant_iff_of_isInitial g ho).mpr
    ((cofibration_iff g).mpr ((cofibrations C).of_isPushout s.flip ((cofibration_iff _).mp hi)))⟩

lemma mapPair {T : C ⥤ C} {G : E ⥤ E} (c : Q ⋙ G ⟶ T ⋙ Q)
    (hc : ∀ K : C, IsCofibrant K → IsIso (c.app K))
    (hT : ∀ {A B D : C} (i : A ⟶ B) (q : B ⟶ D), SmashSpec.cofiber i q →
      SmashSpec.cofiber (T.map i) (T.map q))
    {X Y Z : E} {f : X ⟶ Y} {g : Y ⟶ Z} (h : cofiberPair Q f g) :
    cofiberPair Q (G.map f) (G.map g) := by
  obtain ⟨A,B,D,i,q,a,b,d,h,hi,hq⟩ := h
  obtain ⟨ca,cb,cd⟩ := cofiberObjects h
  have := hc A ca
  have := hc B cb
  have := hc D cd
  refine ⟨_,_,_,_,_,G.mapIso a ≪≫ asIso (c.app A),G.mapIso b ≪≫ asIso (c.app B),
    G.mapIso d ≪≫ asIso (c.app D),hT i q h,?_,?_⟩
  · change G.map f ≫ G.map b.hom ≫ c.app B = (G.map a.hom ≫ c.app A) ≫ (T ⋙ Q).map i
    rw [← Category.assoc,← G.map_comp,hi,G.map_comp,Category.assoc,Category.assoc,
      ← c.naturality]
    rfl
  · change G.map g ≫ G.map d.hom ≫ c.app D = (G.map b.hom ≫ c.app B) ≫ (T ⋙ Q).map q
    rw [← Category.assoc,← G.map_comp,hq,G.map_comp,Category.assoc,Category.assoc,
      ← c.naturality]
    rfl

variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    [(cofibrantObjects C).IsMonoidal] [Q.IsLocalization (weakEquivalences C)]
    [MonoidalCategory E] [(CofibrantObject.ι ⋙ Q).Monoidal]

lemma tensorComparison (h : DerivedSmash.BoxLaw C) (K : CofibrantObject C)
    {G : E ⥤ E} (e : G ≅ tensorLeft (Q.obj K.obj)) :
    ∃ c : Q ⋙ G ⟶ tensorLeft K.obj ⋙ Q, ∀ X, IsCofibrant X → IsIso (c.app X) := by
  refine ⟨Functor.whiskerLeft Q e.hom ≫ DerivedSmash.comparison Q K,fun X hx => ?_⟩
  have : IsIso ((DerivedSmash.comparison Q K).app X) := DerivedSmash.compIso Q h K ⟨X,hx⟩
  change IsIso (e.hom.app (Q.obj X) ≫ (DerivedSmash.comparison Q K).app X)
  infer_instance

lemma exactTensor [SymmetricCategory E] (h : DerivedSmash.BoxLaw C) :
    preservesCofibers Q := by
  intro M X Y Z f g hg
  let L := CofibrantObject.ι ⋙ Q
  let := Localization.essSurj L (weakEquivalences (CofibrantObject C))
  let K := L.objPreimage M
  let e : Q.obj K.obj ≅ M := L.objObjPreimageIso M
  have go (G : E ⥤ E) (i : G ≅ tensorLeft M) : cofiberPair Q (G.map f) (G.map g) := by
    obtain ⟨c,hc⟩ := tensorComparison Q h K (i ≪≫ (tensoringLeft E).mapIso e.symm)
    exact mapPair Q c hc (fun i q a => ((DerivedSmash.exactness h).1 _ K.property i q a).1) hg
  exact ⟨go _ (Iso.refl _), go _ (BraidedCategory.tensorLeftIsoTensorRight M).symm⟩
end
end
end IndexGeometry.TOP05.Modules

namespace IndexGeometry.TOP05.Modules
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra
open ModulesSpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

namespace Diagram
section
variable {C : Type (u+1)} [Category.{u} C]
    [HasLimitsOfSize.{u,u} C] [HasColimitsOfSize.{u,u} C] [ModelCategory C]
    (J : Type u) [Category.{u} J]

lemma cofibrantColimit [ModelCategory (J ⥤ C)]
    (ht : cofibrations (J ⥤ C) = ((trivialFibrations C).functorCategory J).llp)
    (D : J ⥤ C) (h : IsCofibrant D) : IsCofibrant (colimit D) := by
  let L : (J ⥤ C) ⥤ C := colim
  change IsCofibrant (L.obj D)
  rw [isCofibrant_iff_of_isInitial (L.map (initial.to D))
    (IsInitial.isInitialObj L _ initialIsInitial),cofibration_iff,← trivialFibrations_llp]
  intro X Y p hp
  apply colimConstAdj.hasLiftingProperty_iff _ _ |>.mpr
  rw [isCofibrant_iff,cofibration_iff,ht] at h
  exact h ((Functor.const J).map p) (fun _ => hp)

end

/-- An isomorphism on the cofibrant objects suffices to compare functors
on the localization. -/
lemma restrictedIso {K E F : Type*} [Category* K] [Category* E] [Category* F]
    (i : K ⥤ E) {A B : E ⥤ F} (c : A ⟶ B) (hc : ∀ X, IsIso (c.app (i.obj X))) :
    Nonempty (i ⋙ A ≅ i ⋙ B) := by
  have : ∀ X, IsIso ((Functor.whiskerLeft i c).app X) := hc
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft i c)
  exact ⟨asIso (Functor.whiskerLeft i c)⟩

section
variable {C : Type (u+1)} [Category.{u} C] [ModelCategory C]
    [HasLimitsOfSize.{u,u} C] [HasColimitsOfSize.{u,u} C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    [(cofibrantObjects C).IsMonoidal]
    (W : MorphismProperty C) [MonoidalCategory W.Localization]
    [(CofibrantObject.ι ⋙ W.Q).Monoidal]

/-- Compare the two composites by restricting to projective cofibrant
diagrams. Their colimits are cofibrant, so all the comparison maps
restrict to natural isomorphisms. -/
lemma commutes (he : weakEquivalences C = W) (hc : generated (C := C))
    (box : DerivedSmash.BoxLaw C) : ModulesSpec.preservesColimits W := by
  subst W
  intro J cat
  let W := weakEquivalences C
  let D := W.functorCategory J
  obtain ⟨G,c,derived,iso,res⟩ := derive J hc
  refine ⟨G,c,derived,iso,res,?_⟩
  obtain ⟨m,hw,_,ht,_⟩ := model J hc
  have pr := projective_iff (C := C) J ht
  have : D.Q.IsLocalization (weakEquivalences (J ⥤ C)) := by rw [hw]; infer_instance
  let i := CofibrantObject.ι (C := J ⥤ C)
  let L := i ⋙ D.Q
  let P := CofibrantObject.ι ⋙ W.Q
  let := Localization.essSurj P (weakEquivalences (CofibrantObject C))
  intro M
  let K := P.objPreimage M
  let e : W.Q.obj K.obj ≅ M := P.objObjPreimageIso M
  refine ⟨K,e,?_⟩
  let T := (Functor.whiskeringRight J C C).obj (tensorLeft K.obj)
  have hT (d : J ⥤ C) (hd : projective d) : projective (T.obj d) :=
    (preserve.{u} (D := C) box).2 K.obj K.property d hd |>.1
  have d : (CofibrantObject.localizerMorphism (J ⥤ C)).Derives (T ⋙ D.Q) := by
    intro X Y f hf
    apply D.Q_inverts
    have a := (iso X.obj ((pr _).mpr X.property)).2
    have b := (iso Y.obj ((pr _).mpr Y.property)).2
    have h : weakEquivalences (J ⥤ C) f.hom := hf
    rw [hw] at h
    intro j
    exact (weakEquivalence_iff _).mp
      (DerivedSmash.brownLeft _ (DerivedSmash.leftTensor box _ K.property)
        (f.hom.app j) ((weakEquivalence_iff _).mpr (h j)))
  have := d.hasPointwiseLeftDerivedFunctor
  let B := (T ⋙ D.Q).totalLeftDerived D.Q (weakEquivalences (J ⥤ C))
  let b := (T ⋙ D.Q).totalLeftDerivedCounit D.Q (weakEquivalences (J ⥤ C))
  have db : B.IsLeftDerivedFunctor b (weakEquivalences (J ⥤ C)) := inferInstance
  have ib (X : CofibrantObject (J ⥤ C)) : IsIso (b.app X.obj) := d.isIso' b X
  refine ⟨B,b,⟨db.isRightKanExtension⟩,fun X h => ⟨ib ⟨X,(pr _).mp h⟩,hT X h⟩,?_⟩
  obtain ⟨k,hk⟩ := tensorComparison W.Q box K ((tensoringLeft W.Localization).mapIso e.symm)
  have pc (X : CofibrantObject (J ⥤ C)) : projective X.obj := (pr _).mpr X.property
  obtain ⟨e₁⟩ := restrictedIso i c (fun X => (iso _ (pc X)).1)
  obtain ⟨e₂⟩ := restrictedIso (i ⋙ colim) k (fun X => hk _ (cofibrantColimit J ht _ X.property))
  obtain ⟨e₃⟩ := restrictedIso (i ⋙ T) c (fun X => (iso _ (hT _ (pc X))).1)
  obtain ⟨e₄⟩ := restrictedIso i b ib
  let mid : colim ⋙ tensorLeft K.obj ≅ T ⋙ colim := preservesColimitNatIso _
  let q : L ⋙ G ⋙ tensorLeft M ≅ L ⋙ B ⋙ G :=
    Functor.isoWhiskerRight e₁ (tensorLeft M) ≪≫ e₂ ≪≫
      Functor.isoWhiskerLeft i (Functor.isoWhiskerRight mid W.Q) ≪≫
      e₃.symm ≪≫ Functor.isoWhiskerRight e₄.symm G
  exact ⟨Localization.liftNatIso L (weakEquivalences (CofibrantObject (J ⥤ C)))
    (L ⋙ G ⋙ tensorLeft M) (L ⋙ B ⋙ G) (G ⋙ tensorLeft M) (B ⋙ G) q⟩
end
end Diagram
end IndexGeometry.TOP05.Modules

namespace IndexGeometry.TOP05.Modules
noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonObj
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open ConvolutionSpec OrthogonalComparison LevelSpec TriangleSpec TelescopeSpec
open ModuleStabilitySpec
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

section
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}] (A : Sp.{u}) [MonObj A]

/-- The two whiskering equations for the quotient give naturality in
the pair of inputs used in the stability and localization constructions. -/
def asRelative [MonoidalCategory (CategoryTheory.Mod Sp A)]
    [SymmetricCategory (CategoryTheory.Mod Sp A)] (b : ModulesSpec.Balanced A) :
    ModuleStabilitySpec.Relative A where
  unit := b.unit
  q := b.proj
  balanced := b.balance
  universal := b.quotient
  linear := b.action
  natural := by
    intro X Y Z T f g
    rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def]
    change b.proj X Z ≫ (f ▷ Z).hom ≫ (Y ◁ g).hom = _
    rw [← Category.assoc,b.naturalLeft,Category.assoc,b.naturalRight,Category.assoc]
  symmetry := b.swap
  left := b.unitLeft
  assoc := b.assoc
end

section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
  (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]

lemma weakEq (he : weakEquivalences Sp.{u} = orthWeak) (tr : ModulesSpec.transferred A) :
    weakEquivalences (CategoryTheory.Mod Sp A) = W A := by
  unfold W
  rw [← he]
  ext X Y f
  rw [← weakEquivalence_iff,tr.2,weakEquivalence_iff]
  rfl

lemma adjunction (he : weakEquivalences Sp.{u} = orthWeak) (tr : ModulesSpec.transferred A) :
    ∃ (F : H.{u} ⥤ (W A).Localization) (V : (W A).Localization ⥤ H.{u}),
      Nonempty (F ⊣ V) ∧ V.ReflectsIsomorphisms ∧ Nonempty ((W A).Q ⋙ V ≅ U A ⋙ underlying) := by
  unfold W
  rw [← he]
  obtain ⟨F,V,a,h,v,_⟩ := maps he A tr
  exact ⟨F,V,a,h,v⟩
end

lemma shiftCalculation [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    [SymmetricCategory Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    [MonoidalCategory (W A).Localization] [SymmetricCategory (W A).Localization]
    [Preadditive (W A).Localization] [Preadditive H.{u}]
    (F : H.{u} ⥤ (W A).Localization) (V : (W A).Localization ⥤ H.{u})
    (adj : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)
    (s : ConvenientSpectrum.{u}) (S : Stable A F V adj v s) :
    ModulesSpec.shiftedMaps A F V adj v s S := by
  have := S.additive
  have := adj.left_adjoint_additive
  intro j
  obtain ⟨P,⟨p⟩,e,he⟩ := S.homotopy j
  let E (M : (W A).Localization) :
      ((S.shifts j).functor.obj (R A) ⟶ M) ≃+ (F.obj (ModuleStabilitySpec.sphere s j) ⟶ M) :=
    { toFun := fun f => (S.free j).hom ≫ f
      invFun := fun f => (S.free j).inv ≫ f
      left_inv := fun f => by simp
      right_inv := fun f => by simp
      map_add' := fun f g => Preadditive.comp_add _ _ _ _ _ _ }
  refine ⟨P,p,e,fun M => (E M).trans ((adj.homAddEquiv _ M).trans (e (V.obj M))),
    he,fun M a => rfl,?_⟩
  intro M N f a
  change e _ (adj.homEquiv _ N ((S.free j).hom ≫ a ≫ f)) =
    P.map (V.map f) (e _ (adj.homEquiv _ M ((S.free j).hom ≫ a)))
  rw [← Category.assoc,adj.homEquiv_naturality_right,he]

lemma preaddUnique : Subsingleton (Preadditive H.{u}) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let : HasFiniteBiproducts H.{u} := JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  have : HasBinaryBiproducts H.{u} := hasBinaryBiproducts_of_finite_biproducts _
  infer_instance
end
end IndexGeometry.TOP05.Modules

namespace IndexGeometry.TOP05.Modules
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj HomotopicalAlgebra
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open TelescopeSpec TriangleSpec ModuleStabilitySpec StructuredInversionSpec
open ModulesSpec (numerators Fractions)
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [Preadditive C]
    [Preadditive H.{u}] (V : C ⥤ H.{u})
    (P : ℤ → C) (p : ∀ i j, P (i+j) ≅ P i ⊗ P j)
    (d : ℤ) (x : P d ⟶ 𝟙_ C) {T : C ⥤ C} {z : 𝟭 C ⟶ T} {M : C}

/-- Forgetting from abelian groups preserves filtered colimits. The
representability equivalences therefore give both the existence and the
equality test for fractions, without any injectivity assumption on x. -/
lemma fractions {c : Cocone (tower.{u} z M)} (h : Groups V P p d x M z c)
    {N : C} (e : c.pt ≅ N) (i : M ⟶ N) (hi : c.ι.app ⟨0⟩ ≫ e.hom = i) :
    Fractions P p d x i := by
  intro j
  let D := numerators P p d x M j
  let Y := tower.{u} z M
  obtain ⟨G,_,⟨hc⟩,r,b,hr,h₀,hb⟩ := h j
  let F := Y ⋙ coyoneda.obj (Opposite.op (P j))
  let a : ∀ n : J.{u}, D.obj n.down ⟶ F.obj n := fun n => TypeCat.ofHom (b n.down)
  have stepEq (n : J.{u}) : (LocalizationSpec.down ⋙ D).map (step n) ≫ a (next n) =
      a n ≫ F.map (step n) := by
    change D.map (homOfLE (Nat.le_succ n.down)) ≫ a (next n) =
      a n ≫ (coyoneda.obj (Opposite.op (P j))).map ((tower z M).map (step n))
    rw [transition]
    unfold D numerators
    rw [Functor.ofSequence_map_homOfLE_succ]
    ext y
    exact (hb n.down y).symm
  have move {n m : J.{u}} (f : n ⟶ m) (y : D.obj n.down) :
      b m.down (D.map (LocalizationSpec.down.map f) y) = b n.down y ≫ Y.map f :=
    ConcreteCategory.congr_hom
      (Telescope.natural (F := LocalizationSpec.down ⋙ D) (G := F) a stepEq f) y
  let q (n : ℕ) : (P (deg d j n) ⟶ M) →+ (P j ⟶ N) :=
    { toFun := fun y => b n y ≫ c.ι.app ⟨n⟩ ≫ e.hom
      map_zero' := by simp
      map_add' := by intros; simp [Preadditive.add_comp] }
  have hc' := isColimitOfPreserves (forget AddCommGrpCat.{u}) hc
  have eval (n : ℕ) (y : D.obj n) :
      G.map (V.map (c.ι.app ⟨n⟩)) (r _ (b n y)) = r c.pt (q n y ≫ e.inv) := by
    rw [← hr]
    change _ = r _ ((b n y ≫ c.ι.app ⟨n⟩ ≫ e.hom) ≫ e.inv)
    simp
  refine ⟨fun n => StructuredInversion.degree_formula d n j,q,?_,?_,?_,?_⟩
  · intro y
    change b 0 y ≫ c.ι.app ⟨0⟩ ≫ e.hom = _
    rw [h₀,hi]
  · intro n y
    change b (n+1) (D.map (homOfLE (Nat.le_succ n)) y) ≫ c.ι.app ⟨n+1⟩ ≫ e.hom =
      b n y ≫ c.ι.app ⟨n⟩ ≫ e.hom
    erw [move (step ⟨n⟩) y,Category.assoc,c.w_assoc]
  · intro y
    obtain ⟨n,t,ht⟩ := Types.jointly_surjective_of_isColimit hc' (r _ (y ≫ e.inv))
    obtain ⟨u,hu⟩ := (r (Y.obj n)).surjective t
    obtain ⟨w,hw⟩ := (b n.down).surjective u
    refine ⟨n.down,w,(cancel_mono e.inv).mp ((r c.pt).injective ?_)⟩
    rw [← eval,hw,hu]
    exact ht
  · intro n m y w
    have eq : q n y = q m w ↔
        G.map (V.map (c.ι.app ⟨n⟩)) (r _ (b n y)) = G.map (V.map (c.ι.app ⟨m⟩)) (r _ (b m w)) := by
      rw [eval,eval,(r c.pt).injective.eq_iff,cancel_mono]
    rw [eq]
    have crit := Types.FilteredColimit.isColimit_eq_iff _ hc' (i := ⟨n⟩) (j := ⟨m⟩)
      (xi := r _ (b n y)) (xj := r _ (b m w))
    have advance {l k : J.{u}} (f : l ⟶ k) (t : D.obj l.down) :
        G.map (V.map (Y.map f)) (r _ (b l.down t)) =
          r _ (b k.down (D.map (LocalizationSpec.down.map f) t)) := by
      rw [move]
      exact (hr (Y.map f) _).symm
    constructor
    · intro h
      obtain ⟨k,f,g,hfg⟩ := crit.mp h
      refine ⟨k.down,LocalizationSpec.down.map f,LocalizationSpec.down.map g,
        (b k.down).injective ((r _).injective ?_)⟩
      erw [← advance f y,← advance g w]
      exact hfg
    · rintro ⟨k,f,g,hfg⟩
      let f' : (⟨n⟩ : J.{u}) ⟶ ⟨k⟩ := homOfLE (show n ≤ k from leOfHom f)
      let g' : (⟨m⟩ : J.{u}) ⟶ ⟨k⟩ := homOfLE (show m ≤ k from leOfHom g)
      apply crit.mpr
      refine ⟨⟨k⟩,f',g',?_⟩
      change G.map (V.map (Y.map f')) (r _ (b n y)) = G.map (V.map (Y.map g')) (r _ (b m w))
      erw [advance f' y,advance g' w]
      exact congrArg (fun t => r _ (b k t)) hfg
end
end
end IndexGeometry.TOP05.Modules

namespace IndexGeometry.TOP05.Modules
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj HomotopicalAlgebra
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open TelescopeSpec TriangleSpec ModuleStabilitySpec StructuredInversionSpec
open ConvolutionSpec (Sp)
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma coefficients [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [(cofibrantObjects Sp.{u}).IsMonoidal]
    (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
    [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]
    [(cofibrantObjects (CategoryTheory.Mod Sp A)).IsMonoidal]
    [MonoidalCategory (W A).Localization] [SymmetricCategory (W A).Localization]
    [(CofibrantObject.ι ⋙ (W A).Q).Braided]
    [Preadditive (W A).Localization] [Preadditive H.{u}]
    (F : H.{u} ⥤ (W A).Localization) (V : (W A).Localization ⥤ H.{u})
    (adj : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)
    (s : ConvenientSpectrum.{u}) (S : Stable A F V adj v s)
    [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
    [(CofibrantObject.ι ⋙ underlying.{u}).Braided] [F.Braided]
    (a : Action A F V adj v s) (loc : Result A F V adj v s S a) :
    ModulesSpec.coefficients A F V adj v s a := by
  let P := fun j => F.obj (ModuleStabilitySpec.sphere s j)
  let p := fun i j => F.mapIso (a.prod i j) ≪≫ (Functor.Monoidal.μIso F _ _).symm
  let Q := CofibrantObject.ι ⋙ (W A).Q
  have := S.additive
  have := adj.left_adjoint_additive
  intro d hd
  obtain ⟨G,⟨g⟩,r,hr⟩ := S.homotopy d
  let e : (P d ⟶ R A) ≃+ (Sequential.stableGroupFunctor d).obj (OrthogonalSpec.restrict A) :=
    (adj.homAddEquiv _ _).trans ((r _).trans
      ((G.mapIso (v.app (Mod.regular A)) ≪≫ g.app _).addCommGroupIsoToAddEquiv))
  refine ⟨G,g,r,e,hr,fun _ => rfl,?_⟩
  intro z
  let x := e.symm z ≫ a.unit.hom
  have : (tensorLeft (P d)).IsEquivalence := Functor.isEquivalence_of_iso (S.tensor d)
  obtain ⟨ad,m,_,_,c,_,_,hg,⟨mb,cb,hi,hm,_⟩,sm,pr,all⟩ := loc d hd (e.symm z)
  have pres : Nonempty (Presentation x Q η[c.pt]) := by rw [hi]; exact pr
  obtain ⟨t⟩ := pres
  refine ⟨c.pt,mb,t,cb,hm,?_,(StructuredInversion.structuredUnit t).2.2,?_,?_,?_⟩
  · rw [hi]
    exact sm
  · apply fractions V P p d x hg (Iso.refl c.pt)
    rw [hi]
    simp
  · intro M
    obtain ⟨c',_,_,h,iso,eq⟩ := all M
    rw [hi]
    exact fractions V P p d x h iso _ eq
  · intro M h j
    exact StructuredInversion.multiplyBijective h (p d j)
end IndexGeometry.TOP05.Modules

namespace IndexGeometry.TOP05.Modules
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonObj
open ConvolutionSpec OrthogonalComparison LevelSpec TelescopeSpec
open ModuleStabilitySpec
universe u
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

/-- Transfer at the ordinary stable weak equivalences, then use the very
same balanced tensor and adjunction for shifts and even localization. -/
theorem theory : ModulesSpec.Expected.theory.{u} := by
  intro m t b cl co d s h₀ h₁ hd he hc A ma comm
  have nat : OrthogonalMonoidAxiomSpec.naturalDay d :=
    fun _ _ _ _ f g => hd f g
  obtain ⟨P,Q,ep,eq,hp,hq,ac⟩ := OrthogonalMonoidAxiom.transferInputs he hc d nat A
  have := LevelModel.orthLimits.{u}
  have := LevelModel.orthColimits.{u}
  obtain ⟨mc,tr,g⟩ := transfer A P Q ep eq hp hq (ac.trans he.ge)
  obtain ⟨lim,col⟩ := complete A
  have w := weakEq A he tr
  have := ModuleCofiberTriangles.FreeComparison.moduleLocalization he A tr.2
  have box : DerivedSmash.BoxLaw Sp := DerivedSmash.boxOfDay he hc d hd
  obtain ⟨tm,bm,cm,cof,⟨r⟩,boxE,desc,exactness,_⟩ :=
    descent.{u} (D := Sp) (cofibrantObjects Sp).prop_unit box A tr
  rw [w] at desc
  obtain ⟨tl,bl,br,_,a,_,_,_,es,_⟩ := desc
  have left (M : (W A).Localization) : (tensorLeft M).IsLeftAdjoint := by
    obtain ⟨X,⟨e⟩⟩ := es M
    exact ((a X).ofNatIsoLeft ((tensoringLeft _).mapIso e)).isLeftAdjoint
  obtain ⟨F,V,⟨adj⟩,ref,⟨v⟩⟩ := adjunction A he tr
  have ip : ∀ [Preadditive (W A).Localization] [Preadditive H.{u}],
      StructuredInversionSpec.inversion V := by
    intro pl ph
    exact inversion V
  obtain ⟨pl,ph,s',S,th,bh,comp,bf,act,loc⟩ :=
    StructuredInversion.localize d s h₀ h₁ hd he hc A tr.1 tr.2 ⟨asRelative A r⟩ F V adj v left ip
  exact ⟨mc,lim,col,tm,bm,cm,cof,r,tl,bl,br,F,V,adj,v,pl,ph,s',S,th,bh,comp,bf,act,
    tr,g,w,boxE,exactness,left,exactTensor (W A).Q boxE,Diagram.commutes (W A) w g boxE,
    ref,shiftCalculation A F V adj v s' S,loc,coefficients A F V adj v s' S act loc⟩

open StructuredBordismSpec
/-- A common orthogonal Day product supports the structured p-local Thom
comparison and the module constructions, for every prime including two. -/
theorem result : ModulesSpec.Expected.result := by
  obtain ⟨_,_,_,_,_,_,_,_,m,he,_,hc,_⟩ := StableModel.both.{0}.2
  obtain ⟨t,b,d,s,h⟩ := Convolution.coherent.{0}
  have day : Coherent d s := h
  have hd : ∀ {X Y Z T : Sp.{0}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g) :=
    fun {X Y Z T} f g => day.2.2.1 X Z Y T f g
  have adj := day.2.2.2.2.2.2
  let cl : MonoidalClosed Sp.{0} := ⟨fun B =>
    ⟨(adj B).choose, (adj B).choose_spec.choose.ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight B).symm⟩⟩
  have box : DerivedSmash.BoxLaw Sp := DerivedSmash.boxOfDay he hc d hd
  have co : (cofibrantObjects Sp.{0}).IsMonoidal := {
    prop_unit := by
      rw [show cofibrantObjects Sp (𝟙_ Sp) = IsCofibrant (𝟙_ Sp) from rfl,
        isCofibrant_iff,cofibration_iff,hc]
      exact PushoutProduct.sphereCofibrant _ s day.1 day.2.1 _ initialIsInitial _
    prop_tensor X Y hx hy := DerivedSmash.leftObj _ (DerivedSmash.leftTensor box X hx) Y hy }
  refine ⟨m,t,b,cl,co,d,s,day,he,hc,?_⟩
  intro p hp
  obtain ⟨ph,_⟩ := Triangles.additive.{0}
  obtain ⟨A,ma,ca,T,B,f,g,hf,hg,lp,products⟩ := StructuredBordism.base d s day p hp
  refine ⟨A,ma,ca,⟨T,B,f,g,hf,hg,?_,products⟩,theory d s day.1 day.2.1 hd he hc A⟩
  intro ph'
  have e : ph' = ph := preaddUnique.allEq _ _
  subst ph'
  exact lp
end IndexGeometry.TOP05.Modules
