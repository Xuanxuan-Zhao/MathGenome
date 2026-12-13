import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.Refinements

import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupFoundation

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
universe u
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] GeoVolumeTwo.Etale.tensorW Sheaf.monoidalCategory Sheaf.symmetricCategory
namespace GeoVolumeTwo.EtaCup

theorem stalkTensor : Specs.GeoVolumeTwo.EtaCup.stalkTensor.{u} := by
  intro X R _ _ Ω _ _ s
  exact ⟨Functor.Monoidal.μNatIso (stalkMod s R)⟩

private theorem leftExact {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [HasFiniteLimits C] [HasFiniteColimits C]
    {I : Type*} (F : I → C ⥤ D) (h : JointlyReflectIsomorphisms F)
    [∀ i, (F i).Monoidal] [∀ i, PreservesFiniteLimits (F i)]
    [∀ i, PreservesFiniteColimits (F i)] [∀ A : D, PreservesFiniteLimits (tensorLeft A)]
    [∀ A : D, PreservesFiniteColimits (tensorLeft A)] (M : C) :
    PreservesFiniteLimits (tensorLeft M) ∧ PreservesFiniteColimits (tensorLeft M) := by
  constructor
  · refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨h.jointlyReflectsLimit fun i => ?_⟩⟩⟩⟩
    have := preservesFiniteLimits_of_natIso (Functor.Monoidal.commTensorLeft (F i) M)
    exact isLimitOfPreserves (tensorLeft M ⋙ F i) hc
  · refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨h.jointlyReflectsColimit fun i => ?_⟩⟩⟩⟩
    have := preservesFiniteColimits_of_natIso (Functor.Monoidal.commTensorLeft (F i) M)
    exact isColimitOfPreserves (tensorLeft M ⋙ F i) hc

theorem tensorExact : Specs.GeoVolumeTwo.EtaCup.tensorExact.{u} := by
  intro X R _ _ M
  have h := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    (ModuleCat.{u} R)
  obtain ⟨l, c⟩ := leftExact _ h M
  let e := BraidedCategory.tensorLeftIsoTensorRight M
  exact ⟨l, c, preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩


private theorem additive {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    (hl : ∀ M : C, PreservesFiniteLimits (tensorLeft M))
    (hr : ∀ M : C, PreservesFiniteLimits (tensorRight M)) : MonoidalPreadditive C := by
  have l (M : C) : (tensorLeft M).Additive := by
    have := hl M
    exact Functor.additive_of_preserves_binary_products _
  have r (M : C) : (tensorRight M).Additive := by
    have := hr M
    exact Functor.additive_of_preserves_binary_products _
  exact {
    whiskerLeft_zero := fun {A _ _} => (tensorLeft A).map_zero _ _
    zero_whiskerRight := fun {A _ _} => (tensorRight A).map_zero _ _
    whiskerLeft_add := fun {A _ _} f g => (tensorLeft A).map_add
    add_whiskerRight := fun {A _ _} f g => (tensorRight A).map_add }

theorem tensorAdditive : Specs.GeoVolumeTwo.EtaCup.tensorAdditive.{u} := by
  intro X R _ _
  exact additive (fun M => (tensorExact X R M).1) (fun M => (tensorExact X R M).2.2.1)

open GeoVolumeTwo.Etale.Cup HomologicalComplex

theorem totalBound : Specs.GeoVolumeTwo.EtaCup.totalBound := by
  intro C _ _ _ _ _ K L m n hm hn
  rw [CochainComplex.isStrictlyGE_iff]
  intro d hd
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 ((tensorObj K.obj L.obj).X d) = 0
  apply mapBifunctor.hom_ext
  intro i j hij
  change i + j = d at hij
  by_cases hi : i < m
  · exact ((tensorRight (L.obj.X j)).map_isZero
      (K.obj.isZero_of_isStrictlyGE m i hi)).eq_of_src _ _
  · exact ((tensorLeft (K.obj.X i)).map_isZero
      (L.obj.isZero_of_isStrictlyGE n j (by omega))).eq_of_src _ _

def boundedTensor (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] :
    CochainComplex.Plus C × CochainComplex.Plus C ⥤ CochainComplex.Plus C :=
  (CochainComplex.plus C).lift (totalTensor C) fun ⟨K,L⟩ => by
    obtain ⟨m, hm⟩ := K.property
    obtain ⟨n, hn⟩ := L.property
    exact ⟨m + n, totalBound K L m n hm hn⟩


theorem exteriorNatural : Specs.GeoVolumeTwo.EtaCup.exteriorNatural := by
  intro A B C D _ _ _ _ _ _ F G _ a U V P T p q X X' Y Y' f g
  unfold exterior
  apply a.homEquiv_naturality_left_square
  rw [← Functor.OplaxMonoidal.δ_natural_assoc, Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← p.naturality, ← q.naturality]
  rfl

theorem productLaws : Specs.GeoVolumeTwo.EtaCup.productLaws := by
  intro C D _ _ _ _ F G _ a
  let := a.rightAdjointLaxMonoidal
  exact ⟨Functor.LaxMonoidal.associativity G, Functor.LaxMonoidal.left_unitality G,
    Functor.LaxMonoidal.right_unitality G⟩

theorem productSymmetry : Specs.GeoVolumeTwo.EtaCup.productSymmetry := by
  intro C D _ _ _ _ _ _ F G _ a X Y
  unfold product exterior
  apply a.homEquiv_naturality_left_square
  rw [Functor.map_braiding, Category.assoc, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  exact congrArg (fun k => Functor.OplaxMonoidal.δ F (G.obj X) (G.obj Y) ≫ k)
    (BraidedCategory.braiding_naturality (a.counit.app X) (a.counit.app Y)).symm


section
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C]

private abbrev tensorAll (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] :=
  Functor.uncurry.obj (curriedTensor C).map₂CochainComplex

private def tensorHomotopy {K L M N : CochainComplex C ℤ}
    {f f' : K ⟶ L} {g g' : M ⟶ N} (h : Homotopy f f') (k : Homotopy g g') :
    Homotopy ((tensorAll C).map (X := (K,M)) (Y := (L,N)) (f,g)) ((tensorAll C).map (X := (K,M)) (Y := (L,N)) (f',g')) :=
  (mapBifunctorMapHomotopy₁ h (𝟙 M) (curriedTensor C) (.up ℤ)).comp
    (mapBifunctorMapHomotopy₂ (𝟙 L) k (curriedTensor C) (.up ℤ))

private def tensorEquiv {K L M N : CochainComplex C ℤ}
    (e : HomotopyEquiv K L) (d : HomotopyEquiv M N) :
    HomotopyEquiv ((tensorAll C).obj (K,M)) ((tensorAll C).obj (L,N)) where
  hom := (tensorAll C).map (e.hom,d.hom)
  inv := (tensorAll C).map (e.inv,d.inv)
  homotopyHomInvId := by
    rw [← Functor.map_comp, ← (tensorAll C).map_id]
    exact tensorHomotopy e.homotopyHomInvId d.homotopyHomInvId
  homotopyInvHomId := by
    rw [← Functor.map_comp, ← (tensorAll C).map_id]
    exact tensorHomotopy e.homotopyInvHomId d.homotopyInvHomId

attribute [local instance] HasDerivedCategory.standard
open DerivedCategory.Plus

def descendTensor (h : ∀ {K L : CochainComplex.Plus C × CochainComplex.Plus C}
    (f : K ⟶ L), QuasiIso f.1.hom → QuasiIso f.2.hom →
      QuasiIso ((totalTensor C).map f)) : Descent C := by
  let W := CochainComplex.Plus.quasiIso C
  have : W.ContainsIdentities := by unfold W CochainComplex.Plus.quasiIso; infer_instance
  have inv : (W.prod W).IsInvertedBy (boundedTensor C ⋙ Q) := by
    intro K L f hf
    apply Localization.inverts Q W
    exact h f hf.1 hf.2
  exact ⟨boundedTensor C, Iso.refl _, Localization.lift _ inv (Q.prod Q),
    Localization.fac _ inv (Q.prod Q)⟩
end

private theorem vectorKInjective {R : Type u} [Field R]
    (K : CochainComplex.Plus (ModuleCat.{u} R)) : K.obj.IsKInjective := by
  obtain ⟨m,hm⟩ := K.property
  have inj (i : ℤ) : Injective (K.obj.X i) :=
    (Module.injective_iff_injective_object R (K.obj.X i)).mp
      (Module.injective_of_isSemisimpleRing _ _)
  exact CochainComplex.isKInjective_of_injective _ m

theorem tensorQuasiIso {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C]
    {K L M N : CochainComplex C ℤ}
    [K.IsKInjective] [L.IsKInjective] [M.IsKInjective] [N.IsKInjective]
    (f : K ⟶ L) (g : M ⟶ N) (hf : QuasiIso f) (hg : QuasiIso g) :
    QuasiIso ((tensorAll C).map (X := (K,M)) (Y := (L,N)) (f,g)) := by
  obtain ⟨e,rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp hf
  obtain ⟨d,rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff g).mp hg
  exact (tensorEquiv e d).quasiIso_hom

theorem vectorDescent : Specs.GeoVolumeTwo.EtaCup.vectorDescent.{u} := by
  intro R _ _
  refine ⟨descendTensor ?_⟩
  intro K L f hf hg
  have := vectorKInjective K.1
  have := vectorKInjective K.2
  have := vectorKInjective L.1
  have := vectorKInjective L.2
  exact tensorQuasiIso f.1.hom f.2.hom hf hg


section Comparison
open Functor.LaxMonoidal Category
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasCoproducts.{0} C] [HasCoproducts.{0} D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesColimitsOfSize.{0,0} F]
    (K L : CochainComplex C ℤ)

private abbrev diagonal (n : ℤ) := {p : ℤ × ℤ // p.1 + p.2 = n}
private abbrev terms (n : ℤ) (p : diagonal n) := K.X p.val.1 ⊗ L.X p.val.2
private abbrev mapped := F.mapHomologicalComplex (.up ℤ)

private def comparisonX (n : ℤ) :
    (tensorObj ((mapped F).obj K) ((mapped F).obj L)).X n ≅
      F.obj ((tensorObj K L).X n) :=
  Sigma.mapIso (f := terms ((mapped F).obj K) ((mapped F).obj L) n)
    (g := fun p => F.obj (terms K L n p))
    (fun p => Functor.Monoidal.μIso F (K.X p.val.1) (L.X p.val.2)) ≪≫
    (PreservesCoproduct.iso F (terms K L n)).symm

@[reassoc]
private lemma ι_comparisonX (i j n : ℤ) (h : i + j = n) :
    ιTensorObj ((mapped F).obj K) ((mapped F).obj L) i j n h ≫
      (comparisonX F K L n).hom =
    μ F (K.X i) (L.X j) ≫ F.map (ιTensorObj K L i j n h) := by
  change Sigma.ι (terms ((mapped F).obj K) ((mapped F).obj L) n) ⟨(i,j),h⟩ ≫ _ = _
  unfold comparisonX
  erw [Iso.trans_hom, Sigma.ι_mapIso_hom_assoc, Iso.symm_hom, PreservesCoproduct.inv_hom,
    ι_comp_sigmaComparison]
  rfl

open mapBifunctor Preadditive

private def comparisonIso :
    tensorObj ((mapped F).obj K) ((mapped F).obj L) ≅ (mapped F).obj (tensorObj K L) :=
  HomologicalComplex.Hom.isoOfComponents (comparisonX F K L) (by
    intro n m h
    change n + 1 = m at h
    subst m
    apply mapBifunctor.hom_ext
    intro i j hij
    change i + j = n at hij
    change ιTensorObj ((mapped F).obj K) ((mapped F).obj L) i j n hij ≫ (comparisonX F K L n).hom ≫
      F.map ((tensorObj K L).d n (n+1)) =
      ιTensorObj ((mapped F).obj K) ((mapped F).obj L) i j n hij ≫ (HomologicalComplex.tensorObj ((mapped F).obj K) ((mapped F).obj L)).d n (n+1) ≫ (comparisonX F K L (n+1)).hom
    rw [ι_comparisonX_assoc, ← F.map_comp, ι_diff, ι_diff_assoc]
    simp only [Functor.map_add, Functor.map_units_smul, add_comp, comp_add,
      Linear.units_smul_comp, Linear.comp_units_smul, assoc, ι_comparisonX, Functor.map_comp]
    congr 2
    · exact (μ_natural_left_assoc F (K.d i (i+1)) (L.X j) _).symm
    · exact (μ_natural_right_assoc F (K.X i) (L.d j (j+1)) _).symm)

variable {K L} {K' L' : CochainComplex C ℤ}

@[reassoc]
private lemma ι_tensorAll (f : K ⟶ K') (g : L ⟶ L') (i j n : ℤ) (h : i + j = n) :
    ιTensorObj K L i j n h ≫
      ((tensorAll C).map (X := (K,L)) (Y := (K',L')) (f,g)).f n =
    (f.f i ⊗ₘ g.f j) ≫ ιTensorObj K' L' i j n h := by
  change ιTensorObj K L i j n h ≫ (tensorHom f (𝟙 L) ≫ tensorHom (𝟙 K') g).f n = _
  unfold ιTensorObj HomologicalComplex.tensorHom
  rw [comp_f, ι_mapBifunctorMap_assoc, ι_mapBifunctorMap, id_f, id_f,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, id_comp, id_comp,
    tensorHom_def, assoc]
  rfl

private lemma comparison_natural (f : K ⟶ K') (g : L ⟶ L') :
    (tensorAll D).map (X := ((mapped F).obj K,(mapped F).obj L))
      (Y := ((mapped F).obj K',(mapped F).obj L')) ((mapped F).map f,(mapped F).map g) ≫
        (comparisonIso F K' L').hom =
    (comparisonIso F K L).hom ≫ (mapped F).map
      ((tensorAll C).map (X := (K,L)) (Y := (K',L')) (f,g)) := by
  ext n : 1
  erw [comp_f]
  conv_rhs => erw [comp_f]
  apply mapBifunctor.hom_ext
  intro i j h
  change i + j = n at h
  erw [← Category.assoc, ι_tensorAll, Category.assoc, ι_comparisonX]
  conv_rhs => erw [ι_comparisonX_assoc, ← F.map_comp,
    ι_tensorAll, F.map_comp]
  exact μ_natural_assoc F (f.f i) (g.f j) _

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem quasiIsoAfter (hD : ∀ K : CochainComplex.Plus D, K.obj.IsKInjective)
    {A B : CochainComplex.Plus C × CochainComplex.Plus C}
    (f : A ⟶ B) (hf : QuasiIso f.1.hom) (hg : QuasiIso f.2.hom) :
    QuasiIso ((mapped F).map ((totalTensor C).map f)) := by
  have ki (K : CochainComplex.Plus C) : CochainComplex.IsKInjective ((mapped F).obj K.obj) :=
    hD (F.mapCochainComplexPlus.obj K)
  have := ki A.1
  have := ki A.2
  have := ki B.1
  have := ki B.2
  have q := tensorQuasiIso ((mapped F).map f.1.hom) ((mapped F).map f.2.hom)
    (by infer_instance) (by infer_instance)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (comparisonIso F A.1.obj A.2.obj) (comparisonIso F B.1.obj B.2.obj)
      (comparison_natural F f.1.hom f.2.hom).symm)).mp q

end Comparison

private theorem byFibers {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasCoproducts.{0} C] [HasCoproducts.{0} D]
    {I : Type*} (F : I → C ⥤ D) (h : JointlyReflectIsomorphisms F)
    [∀ i, (F i).Monoidal] [∀ i, PreservesFiniteLimits (F i)]
    [∀ i, PreservesColimitsOfSize.{0,0} (F i)]
    (hD : ∀ K : CochainComplex.Plus D, K.obj.IsKInjective) : Nonempty (Descent C) := by
  refine ⟨descendTensor ?_⟩
  intro K L f hf hg
  apply (h.quasiIso_iff _).mpr
  intro i
  have := (F i).additive_of_preserves_binary_products
  exact quasiIsoAfter (F i) hD f hf hg

private theorem smallSums {B : Type*} [Category* B] (J : GrothendieckTopology B)
    (A : Type*) [Category* A] [HasWeakSheafify J A] [HasColimitsOfSize.{0,0} A] :
    HasCoproducts.{0} (Sheaf J A) := fun _ =>
  ⟨fun G => HasColimit.mk ⟨Sheaf.sheafifyCocone (colimit.cocone (G ⋙ sheafToPresheaf J A)),
    Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩

theorem sheafDescent : Specs.GeoVolumeTwo.EtaCup.sheafDescent.{u} := by
  intro X R _ _
  have small : HasCoproducts.{0} (ModSheaf X R) := smallSums X.smallEtaleTopology (ModuleCat.{u} R)
  have add := tensorAdditive X R
  refine ⟨add, small, ?_⟩
  have h := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    (ModuleCat.{u} R)
  exact byFibers _ h vectorKInjective


open DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard

theorem tensorComparison : Specs.GeoVolumeTwo.EtaCup.tensorComparison := by
  intro C D _ _ _ _ _ _ _ _ _ _ F _ _ _ T U G e
  let A := F.mapCochainComplexPlus
  let B := A.prod A
  let E : B ⋙ totalTensor D ≅ totalTensor C ⋙ mapped F :=
    NatIso.ofComponents (fun K => comparisonIso F K.1.obj K.2.obj)
      (fun f => comparison_natural F f.1.hom f.2.hom)
  let H : B ⋙ U.bounded ≅ T.bounded ⋙ A :=
    ((CochainComplex.Plus.fullyFaithfulι D).whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft B U.total ≪≫ E ≪≫ Functor.isoWhiskerRight T.total.symm (mapped F))
  let W := CochainComplex.Plus.quasiIso C
  have : W.ContainsIdentities := by unfold W CochainComplex.Plus.quasiIso; infer_instance
  let P : CochainComplex.Plus C × CochainComplex.Plus C ⥤
      DerivedCategory.Plus C × DerivedCategory.Plus C := Q.prod Q
  exact ⟨(Localization.fullyFaithfulWhiskeringLeft P (W.prod W) _).preimageIso
    (Functor.isoWhiskerRight (NatIso.prod e e) U.derived ≪≫ Functor.isoWhiskerLeft B U.comparison ≪≫
      Functor.isoWhiskerRight H Q ≪≫ Functor.isoWhiskerLeft T.bounded e.symm ≪≫
      Functor.isoWhiskerRight T.comparison.symm G)⟩


section Symmetry
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] [BraidedCategory C]
    (K L : CochainComplex C ℤ)

private def braidDouble :
    (((curriedTensor C).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L ≅
    (((curriedTensor C).flip.mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    HomologicalComplex.Hom.isoOfComponents (fun j => β_ (K.X i) (L.X j))
      (fun j k _ => (BraidedCategory.braiding_naturality_right (K.X i) (L.d j k)).symm))
    (by
      intro i k _
      ext j : 1
      exact (BraidedCategory.braiding_naturality_left (K.d i k) (L.X j)).symm)

theorem signedSwap : Specs.GeoVolumeTwo.EtaCup.signedSwap := by
  intro C _ _ _ _ _ _ K L
  refine ⟨HomologicalComplex₂.total.mapIso (braidDouble K L) (.up ℤ) ≪≫
    mapBifunctorFlipIso L K (curriedTensor C) (.up ℤ), ?_⟩
  intro i j n h
  erw [Iso.trans_hom, comp_f, HomologicalComplex₂.total.mapIso_hom,
    HomologicalComplex₂.ιTotal_map_assoc, ι_mapBifunctorFlipIso_hom,
    Linear.comp_units_smul, mul_comm i j]
  rfl

end Symmetry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
@[instance_reducible]
private def constMonoidal (A B : Type*) [Category* A] [Category* B] [MonoidalCategory B] :
    (show B ⥤ A ⥤ B from Functor.const A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun X Y => NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp)
    μIso_hom_natural_left := by intros; ext; simp
    μIso_hom_natural_right := by intros; ext; simp
    associativity := by intros; ext; simp
    left_unitality := by intros; ext; simp
    right_unitality := by intros; ext; simp }

def topTerminal (X : Scheme.{u}) : IsTerminal (EtaDerived.topObj X) := by
  refine IsTerminal.ofUniqueHom (fun U : X.Etale => MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial) ?_
  intro U f
  apply MorphismProperty.Over.Hom.ext
  change f.left = U.hom
  exact (Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f)


open GeoVolumeTwo.Etale.Derived

theorem globalPair : Specs.GeoVolumeTwo.EtaCup.globalPair.{u} := by
  intro X R _ _ _ _ _ _ S T

  let L := constantMod X R
  let a : L ⊣ sections (ModuleCat.{u} R) X :=
    constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) (topTerminal X)
  have left : L.IsLeftAdjoint := a.isLeftAdjoint
  have lim : PreservesFiniteLimits L := by
    unfold L constantMod constantSheaf
    infer_instance
  have add := EtaDerived.additiveLex L
  let : L.Monoidal := by
    letI := constMonoidal X.Etaleᵒᵖ (ModuleCat.{u} R)
    unfold L constantMod constantSheaf
    infer_instance
  obtain ⟨b,hb⟩ := EtaDerived.liftAdj a
  have := hb.1
  obtain ⟨e⟩ := tensorComparison L S T (derive L) (asIso L.rightDerivedFunctorPlusUnit).symm
  refine ⟨add, a, b, hb, e, ?_⟩
  intro K M
  unfold Cup.pair
  erw [Adjunction.homEquiv_unit, NatTrans.comp_app, Adjunction.whiskerRight_unit_app_app]
  rfl


private lemma pair_app {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)
    {S : C × C ⥤ C} {T : D × D ⥤ D} (e : F.prod F ⋙ T ≅ S ⋙ F)
    {U : A ⥤ C} {V : B ⥤ C} {P : A ⥤ D} {Z : B ⥤ D}
    (p : U ⋙ F ⟶ P) (q : V ⋙ F ⟶ Z) (K : A) (L : B) :
    (Cup.pair a e p q).app (K,L) =
      a.homEquiv _ _ (e.inv.app (U.obj K,V.obj L) ≫
        T.map (X := (F.obj (U.obj K),F.obj (V.obj L))) (Y := (P.obj K,Z.obj L))
          (p.app K,q.app L)) := by
  unfold Cup.pair
  erw [Adjunction.homEquiv_unit, NatTrans.comp_app, Adjunction.whiskerRight_unit_app_app]
  rfl

private lemma pulled_app {A C D : Type*} [Category* A] [Category* C] [Category* D]
    {L : C ⥤ A} {U : A ⥤ C} {F : C ⥤ D} {P : A ⥤ D}
    (a : L ⊣ U) (e : F ≅ L ⋙ P) (K : A) :
    (pulledCounit a e).app K = e.hom.app (U.obj K) ≫ P.map (a.counit.app K) := by
  simp [pulledCounit]

theorem globalExterior : Specs.GeoVolumeTwo.EtaCup.globalExterior.{u} := by
  intro X Y Z p q R _ _ _ _ _ _ S T c s _ _ _ a b d e i j
  have := s.inj p
  have := s.inj q
  refine ⟨(EtaDerived.compIso i).1, (EtaDerived.compIso j).1, ?_⟩
  intro l r U V
  refine ⟨Cup.pair d e (pulledCounit a l) (pulledCounit b r), ?_⟩
  intro K L
  rw [pair_app, pulled_app, pulled_app]

end GeoVolumeTwo.EtaCup
namespace GeoVolumeTwo.EtaCup.Pull
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Category Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)
  [F.OplaxMonoidal] [G.LaxMonoidal] [a.IsMonoidal]
  (H : C ⥤ E) [H.Monoidal] (J : D ⥤ E) [J.LaxMonoidal]
  (β : G ⋙ H ⟶ J) [β.IsMonoidal]

private abbrev gamma (X : C) := H.map (a.unit.app X) ≫ β.app (F.obj X)

include a in
private lemma tensorGamma (X Y : C) :
    μ H X Y ≫ gamma a H J β (X ⊗ Y) ≫ J.map (δ F X Y) =
      (gamma a H J β X ⊗ₘ gamma a H J β Y) ≫ μ J (F.obj X) (F.obj Y) := by
  unfold gamma
  rw [assoc, ← β.naturality, Functor.comp_map, ← H.map_comp_assoc,
    a.unit_app_tensor_comp_map_δ, H.map_comp, ← tensorHom_comp_tensorHom,
    assoc, ← μ_natural_assoc, assoc, ← NatTrans.IsMonoidal.tensor (τ := β), comp_μ, assoc]
  rfl

include a in
private lemma unitGamma :
    ε H ≫ gamma a H J β (𝟙_ C) ≫ J.map (η F) = ε J := by
  unfold gamma
  rw [assoc, ← β.naturality, Functor.comp_map, ← H.map_comp_assoc,
    a.unit_app_unit_comp_map_η, ← NatTrans.IsMonoidal.unit (τ := β), comp_ε, assoc]

private lemma isoAfter
    [∀ X, IsIso (gamma a H J β X)] [IsIso (ε J)] [∀ X Y, IsIso (μ J X Y)] :
    IsIso (J.map (η F)) ∧ ∀ X Y, IsIso (J.map (δ F X Y)) := by
  constructor
  · have : IsIso (ε H ≫ gamma a H J β (𝟙_ C) ≫ J.map (η F)) := by
      rw [unitGamma]; infer_instance
    have := IsIso.of_isIso_comp_left (ε H) (gamma a H J β (𝟙_ C) ≫ J.map (η F))
    exact IsIso.of_isIso_comp_left (gamma a H J β (𝟙_ C)) _
  · intro X Y
    have : IsIso (μ H X Y ≫ gamma a H J β (X ⊗ Y) ≫ J.map (δ F X Y)) := by
      rw [tensorGamma]; infer_instance
    have := IsIso.of_isIso_comp_left (μ H X Y) (gamma a H J β (X ⊗ Y) ≫ J.map (δ F X Y))
    exact IsIso.of_isIso_comp_left (gamma a H J β (X ⊗ Y)) _
end

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)
  [F.Monoidal] [G.LaxMonoidal] [a.IsMonoidal] [F.EssSurj]
  (H : C ⥤ E) [H.Monoidal] [∀ X, IsIso (H.map (a.unit.app X))]

include a in
private lemma strongComposite :
    IsIso (ε (G ⋙ H)) ∧ ∀ X Y, IsIso (μ (G ⋙ H) X Y) := by
  let b := 𝟙 (G ⋙ H)
  have gb (X : C) : IsIso (gamma a H (G ⋙ H) b X) := by
    unfold gamma b
    infer_instance
  constructor
  · rw [← unitGamma a H (G ⋙ H) b]
    infer_instance
  · have aux (X Y : C) : IsIso (μ (G ⋙ H) (F.obj X) (F.obj Y)) := by
      have : IsIso ((gamma a H (G ⋙ H) b X ⊗ₘ gamma a H (G ⋙ H) b Y) ≫
          μ (G ⋙ H) (F.obj X) (F.obj Y)) := by
        rw [← tensorGamma]
        infer_instance
      exact IsIso.of_isIso_comp_left (gamma a H (G ⋙ H) b X ⊗ₘ gamma a H (G ⋙ H) b Y) _
    intro X Y
    let f := (F.objObjPreimageIso X).hom
    let g := (F.objObjPreimageIso Y).hom
    have : IsIso (((G ⋙ H).map f ⊗ₘ (G ⋙ H).map g) ≫ μ (G ⋙ H) X Y) := by
      rw [μ_natural]
      infer_instance
    exact IsIso.of_isIso_comp_left ((G ⋙ H).map f ⊗ₘ (G ⋙ H).map g) _
end

open Opposite
section
variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {Φ : GrothendieckTopology.Point.{u} J} {Ψ : GrothendieckTopology.Point.{u} K}
  {f : C ⥤ D} (e : f ⋙ Ψ.fiber ≅ Φ.fiber)
  (A : Type*) [Category* A] [HasColimitsOfSize.{u,u} A]

private abbrev pre (f : C ⥤ D) := (Functor.whiskeringLeft _ _ A).obj f.op

private def germ : pre A f ⋙ Φ.presheafFiber ⟶ Ψ.presheafFiber where
  app P := Φ.presheafFiberDesc (fun U x => Ψ.toPresheafFiber (f.obj U) (e.inv.app U x) P)
    (by
      intro U V g x
      change P.map (f.map g).op ≫ _ = _
      rw [Ψ.toPresheafFiber_w]
      exact congrArg (fun y => Ψ.toPresheafFiber (f.obj V) y P)
        (ConcreteCategory.congr_hom (e.inv.naturality g) x).symm)
  naturality {P Q} g := by
    apply Φ.presheafFiber_hom_ext
    intro U x
    erw [Functor.comp_map, Φ.toPresheafFiber_naturality_assoc,
      Φ.toPresheafFiber_presheafFiberDesc _ _ U x, Φ.toPresheafFiber_presheafFiberDesc_assoc _ _ U x,
      Ψ.toPresheafFiber_naturality]
    rfl

@[reassoc]
private lemma to_germ (P : Dᵒᵖ ⥤ A) (U : C) (x : Φ.fiber.obj U) :
    Φ.toPresheafFiber U x ((pre A f).obj P) ≫ (germ e A).app P =
      Ψ.toPresheafFiber (f.obj U) (e.inv.app U x) P := by
  dsimp only [germ]
  erw [Φ.toPresheafFiber_presheafFiberDesc _ _ U x]

variable [LocallySmall.{u} C] [LocallySmall.{u} D]
  [MonoidalCategory A]
  [∀ X : A, PreservesFilteredColimitsOfSize.{u,u} (tensorLeft X)]
  [∀ X : A, PreservesFilteredColimitsOfSize.{u,u} (tensorRight X)]

private instance germMonoidal : (germ e A).IsMonoidal where
  unit := by
    obtain ⟨z⟩ := (IsCofiltered.nonempty : Nonempty Φ.fiber.Elements)
    let U := z.1
    let x := z.2
    rw [comp_ε, assoc]
    change ε Φ.presheafFiber ≫ Φ.presheafFiber.map (𝟙 _) ≫ _ = _
    erw [CategoryTheory.Functor.map_id, id_comp, Φ.toPresheafFiber_ε U x,
      Ψ.toPresheafFiber_ε (f.obj U) (e.inv.app U x)]
    exact to_germ e A (𝟙_ _) U x
  tensor P Q := by
    rw [comp_μ]
    change (μ Φ.presheafFiber _ _ ≫ Φ.presheafFiber.map (𝟙 _)) ≫ _ = _
    erw [CategoryTheory.Functor.map_id, comp_id]
    apply (cancel_epi (δ Φ.presheafFiber ((pre A f).obj P) ((pre A f).obj Q))).mp
    erw [δ_μ_assoc]
    apply Φ.presheafFiber_hom_ext (P := (pre A f).obj P ⊗ (pre A f).obj Q)
    intro U x
    erw [Φ.toPresheafFiber_δ_assoc, tensorHom_comp_tensorHom_assoc,
      to_germ e A P, to_germ e A Q, Ψ.tensorHom_comp_toPresheafFiber_μ]
    exact to_germ e A (P ⊗ Q) U x

variable [HasProducts.{u} A]

private def reindex (M : A) :
    (pre A f).obj (Ψ.skyscraperPresheaf M) ≅ Φ.skyscraperPresheaf M :=
  Functor.isoWhiskerRight (NatIso.op e.symm) (piConst.obj M)

omit [HasColimitsOfSize.{u,u} A] [LocallySmall.{u} C] [LocallySmall.{u} D]
  [∀ X : A, PreservesFilteredColimitsOfSize.{u,u} (tensorLeft X)]
  [∀ X : A, PreservesFilteredColimitsOfSize.{u,u} (tensorRight X)] in
private lemma reindex_π (M : A) (U : C) (x : Φ.fiber.obj U) :
    (reindex e A M).hom.app (op U) ≫ Pi.π (fun _ : Φ.fiber.obj U => M) x =
      Pi.π (fun _ : Ψ.fiber.obj (f.obj U) => M) (e.inv.app U x) := by
  change Pi.map' (f := fun _ : Ψ.fiber.obj (f.obj U) => M)
    (g := fun _ : Φ.fiber.obj U => M) (e.inv.app U) (fun _ => 𝟙 M) ≫ _ = _
  simp [Pi.map']

variable {L : (Cᵒᵖ ⥤ A) ⥤ Sheaf K A}
  (a : L ⊣ sheafToPresheaf K A ⋙ pre A f)

/-- On mapping into any module, this is the composite of the two adjunction
    bijections and reindexing the skyscraper by the fiber bijection. -/
private lemma germIso (P : Cᵒᵖ ⥤ A) :
    IsIso (Φ.presheafFiber.map (a.unit.app P) ≫ (germ e A).app (L.obj P).obj) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  let k := ((Ψ.skyscraperSheafAdjunction (A := A)).homEquiv (L.obj P) M).trans
    ((a.homEquiv P (Ψ.skyscraperSheaf M)).trans
      ((Iso.homCongr (Iso.refl P) (reindex e A M)).trans Φ.skyscraperPresheafHomEquiv.symm))
  suffices (fun t => (Φ.presheafFiber.map (a.unit.app P) ≫
      (germ e A).app (L.obj P).obj) ≫ t) = (k : _ → _) from this.symm ▸ k.bijective
  funext t
  apply Φ.presheafFiber_hom_ext
  intro U x
  dsimp only [k, Equiv.trans_apply, Iso.homCongr, Equiv.coe_fn_mk, Iso.refl_inv]
  erw [assoc, Φ.toPresheafFiber_naturality_assoc, to_germ_assoc,
    Φ.toPresheafFiber_skyscraperPresheafHomEquiv_symm, id_comp,
    NatTrans.comp_app, assoc, reindex_π]
  rw [a.homEquiv_unit, NatTrans.comp_app, assoc]
  change _ = _ ≫ (((Ψ.skyscraperSheafAdjunction.homEquiv (L.obj P) M) t).hom.app
    (op (f.obj U))) ≫ _
  erw [Ψ.skyscraperSheafAdjunction_homEquiv_apply_hom, Ψ.skyscraperPresheafHomEquiv_app_π]
  rfl

variable [(K.W (A := A)).IsMonoidal] [HasWeakSheafify K A]
  [(sheafToPresheaf K A).LaxMonoidal] [(sheafificationAdjunction K A).IsMonoidal]
  [L.OplaxMonoidal] [a.IsMonoidal]

include e a in
private lemma strongAtPoint :
    IsIso (Ψ.sheafFiber.map (η L)) ∧ ∀ X Y, IsIso (Ψ.sheafFiber.map (δ L X Y)) := by
  let I := sheafToPresheaf K A
  let H := Φ.presheafFiber (A := A)
  let B := Ψ.presheafFiber (A := A)
  have iso (P : Dᵒᵖ ⥤ A) : IsIso (B.map ((sheafificationAdjunction K A).unit.app P)) :=
    inferInstanceAs (IsIso (Ψ.presheafFiber.map (CategoryTheory.toSheafify K P)))
  have := Localization.essSurj (presheafToSheaf K A) K.W
  obtain ⟨u,m⟩ := strongComposite (sheafificationAdjunction K A) B
  let b : (I ⋙ pre A f) ⋙ H ⟶ I ⋙ B :=
    (Functor.associator I (pre A f) H).hom ≫ Functor.whiskerLeft I (germ e A)
  have mb : b.IsMonoidal := by unfold b; infer_instance
  have gi (P : Cᵒᵖ ⥤ A) : IsIso (gamma a H (I ⋙ B) b P) := by
    unfold gamma b
    rw [NatTrans.comp_app, Functor.associator_hom_app, id_comp]
    exact germIso e A a P
  exact isoAfter a H (I ⋙ B) b
end

@[instance_reducible]
private def presheafPullMonoidal {X Y : Scheme.{u}} (R : Type u) [CommRing R]
    (f : X ⟶ Y) (L : (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ModSheaf X R)
    (a : L ⊣ sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} R) ⋙
      pre (ModuleCat.{u} R) (change f)) : L.Monoidal := by
  letI := (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} R)).rightAdjointLaxMonoidal
  letI := a.leftAdjointOplaxMonoidal
  have h (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω) :=
    strongAtPoint (Φ := Scheme.pointSmallEtale (s ≫ f)) (Ψ := Scheme.pointSmallEtale s)
      (f := change f) (EtaImages.fiberIso f s) (ModuleCat.{u} R) a
  have : IsIso (η L) := (EtaStalk.isoMod X R _).2 fun Ω _ _ s => (h Ω s).1
  have (P Q : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} R) : IsIso (δ L P Q) :=
    (EtaStalk.isoMod X R _).2 fun Ω _ _ s => (h Ω s).2 P Q
  exact Functor.Monoidal.ofOplaxMonoidal L

/-- Descend the monoidal structure on the composite with sheafification. -/
@[instance_reducible]
def inverseMonoidal {X Y : Scheme.{u}} (R : Type u) [CommRing R]
    (c : continuousChange.{u}) (f : X ⟶ Y)
    (a : inverseImage (ModuleCat.{u} R) f ⊣ direct (ModuleCat.{u} R) c f) :
    (inverseImage (ModuleCat.{u} R) f).Monoidal := by
  let L := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} R)
  let F := inverseImage (ModuleCat.{u} R) f
  letI := presheafPullMonoidal R f (L ⋙ F)
    ((sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} R)).comp a)
  letI : Localization.Lifting L Y.smallEtaleTopology.W (L ⋙ F) F := ⟨Iso.refl _⟩
  exact Localization.Monoidal.functorMonoidalOfComp L Y.smallEtaleTopology.W F (L ⋙ F)

end GeoVolumeTwo.EtaCup.Pull

namespace GeoVolumeTwo.EtaCup

attribute [local instance] HasDerivedCategory.standard
theorem pullTensor : Specs.GeoVolumeTwo.EtaCup.pullTensor.{u} := by
  intro X Y f R _ _ _ c s
  let F := inverseImage (ModuleCat.{u} R) f
  let mon : F.Monoidal := Pull.inverseMonoidal R c f (s.adj f)
  refine ⟨⟨mon⟩, ?_⟩
  intro _ _ _ _ T U
  have : F.IsLeftAdjoint := (s.adj f).isLeftAdjoint
  have := s.add f
  have := (s.law f).1
  exact tensorComparison F T U (s.pull f) (asIso F.rightDerivedFunctorPlusUnit).symm

end GeoVolumeTwo.EtaCup

section
open GeoVolumeTwo.Etale.Cup
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaCup.Classes
open HomologicalComplex Category DerivedCategory

section
variable {C : Type*} [Category* C] [Abelian C] (P : C) [Projective P] (i : ℤ)
local notation "S" => Functor.obj (CochainComplex.singleFunctor C i) P

private lemma liftMap {K : CochainComplex C ℤ} (f : Q.obj S ⟶ Q.obj K) :
    ∃ g : S ⟶ K, Q.map g = f := by
  obtain ⟨L,_,π,h,g,rfl⟩ := right_fac_of_isStrictlyLE f i
  have : IsSplitEpi π := by
    rw [isIso_Q_map_iff_quasiIso] at h
    exact CochainComplex.isSplitEpi_to_singleFunctor_obj_of_projective π
  refine ⟨section_ π ≫ g, ?_⟩
  have h₁ : inv (Q.map π) = Q.map (section_ π) := by
    rw [← cancel_mono (Q.map π), IsIso.inv_hom_id, ← Q.map_comp, IsSplitEpi.id, Q.map_id]
  rw [Q.map_comp, h₁]

private lemma boundary {K : CochainComplex C ℤ} (g : S ⟶ K)
    (hg : homologyMap g i = 0) : Q.map g = 0 := by
  let z := (singleObjCyclesSelfIso (.up ℤ) i P).inv ≫ cyclesMap g i
  have hz : z ≫ K.homologyπ i = 0 := by
    unfold z
    rw [assoc, ← homologyπ_naturality, hg, comp_zero, comp_zero]
  obtain ⟨B,π,_,t,ht⟩ := (K.comp_homologyπ_eq_zero_iff_up_to_refinements (i-1) i
    (by simp) z).mp hz
  let h := (singleObjXSelf (.up ℤ) i P).hom ≫ Projective.factorThru (𝟙 P) π ≫ t
  have he : h ≫ K.d (i-1) i = g.f i := by
    unfold h
    rw [← K.toCycles_i, assoc, assoc, ← assoc t, ← ht, assoc, Projective.factorThru_comp_assoc, id_comp]
    unfold z
    rw [assoc, cyclesMap_i, singleObjCyclesSelfIso_inv_iCycles_assoc, Iso.hom_inv_id_assoc]
  let H (p q : ℤ) (_ : (ComplexShape.up ℤ).Rel q p) : (S).X p ⟶ K.X q :=
    if hp : p = i then if hq : q = i-1 then
      eqToHom (congrArg (S).X hp) ≫ h ≫ eqToHom (congrArg K.X hq.symm) else 0 else 0
  have hg' : g = Homotopy.nullHomotopicMap' H := by
    apply HomologicalComplex.from_single_hom_ext
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (i-1) i by simp)
      (show (ComplexShape.up ℤ).Rel i (i+1) by simp)]
    simp [H, he, CochainComplex.singleFunctor]
  rw [hg', Q_map_eq_of_homotopy C (Homotopy.nullHomotopy' H), Q.map_zero]

omit [Projective P] in
private lemma ev_map {K : CochainComplex C ℤ} (f : S ⟶ K) :
    evaluate P i (Q.map f) ≫ (homologyFunctorFactors C i).hom.app K =
      (singleObjCyclesSelfIso (.up ℤ) i P).inv ≫ cyclesMap f i ≫ K.homologyπ i := by
  unfold evaluate
  rw [assoc, assoc, homologyFunctorFactors_hom_naturality,
    Iso.inv_hom_id_app_assoc, ← homologyπ_naturality, singleObjCyclesSelfIso_inv_homologyπ_assoc]

private lemma eval_zero {K : CochainComplex C ℤ} (f : Q.obj S ⟶ Q.obj K)
    (h : evaluate P i f = 0) : f = 0 := by
  obtain ⟨g,rfl⟩ := liftMap P i f
  apply boundary
  have he := ev_map P i g
  rw [h, zero_comp, ← homologyπ_naturality, singleObjCyclesSelfIso_inv_homologyπ_assoc] at he
  exact (cancel_epi (singleObjHomologySelfIso (.up ℤ) i P).inv).mp (by rw [← he, comp_zero])

private lemma eval_surj (K : CochainComplex C ℤ)
    (v : P ⟶ (DerivedCategory.homologyFunctor C i).obj (Q.obj K)) :
    ∃ f : Q.obj S ⟶ Q.obj K, evaluate P i f = v := by
  let z := Projective.factorThru (v ≫ (homologyFunctorFactors C i).hom.app K) (K.homologyπ i)
  let g : S ⟶ K := mkHomFromSingle (z ≫ K.iCycles i) (by intros; rw [assoc, iCycles_d, comp_zero])
  refine ⟨Q.map g, ?_⟩
  have h : (singleObjCyclesSelfIso (.up ℤ) i P).inv ≫ cyclesMap g i = z := by
    rw [← cancel_mono (K.iCycles i), assoc, cyclesMap_i, singleObjCyclesSelfIso_inv_iCycles_assoc]
    unfold g
    rw [mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  rw [← cancel_mono ((homologyFunctorFactors C i).hom.app K), ev_map, ← assoc, h]
  exact Projective.factorThru_comp _ _

private lemma eval_bijective (K : DerivedCategory C) :
    Function.Bijective (evaluate P i (K := K)) := by
  let L := Q.objPreimage K
  let e : Q.obj L ≅ K := Q.objObjPreimageIso K
  constructor
  · intro f g h
    suffices (f - g) ≫ e.inv = 0 by
      exact sub_eq_zero.mp ((cancel_mono e.inv).mp (by rw [this, zero_comp]))
    apply eval_zero
    unfold evaluate at *
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_sub,
      Preadditive.sub_comp, Preadditive.comp_sub]
    rw [← assoc, ← assoc, assoc _ _ ((DerivedCategory.homologyFunctor C i).map f), h]
    simp only [assoc, sub_self]
  · intro v
    obtain ⟨f,hf⟩ := eval_surj P i L (v ≫ (DerivedCategory.homologyFunctor C i).map e.inv)
    refine ⟨f ≫ e.hom, ?_⟩
    unfold evaluate at *
    rw [Functor.map_comp, ← assoc, ← assoc, assoc _ _ ((DerivedCategory.homologyFunctor C i).map f), hf,
      assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id, comp_id]
end

end GeoVolumeTwo.EtaCup.Classes

namespace GeoVolumeTwo.EtaCup
theorem projectiveEvaluation : Specs.GeoVolumeTwo.EtaCup.projectiveEvaluation := by
  intro C _ _ P _ i K
  exact Classes.eval_bijective P i K
end GeoVolumeTwo.EtaCup
end

section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaCup
open GeoVolumeTwo.Etale.Cup HomologicalComplex Category
variable (R : Type u) [Field R]
variable {A B : Type*} [Category* A] [Category* B]
    (S : Descent (ModuleCat.{u} R))
    {U : A ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {W : B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {Z : A × B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (t : U.prod W ⋙ S.derived ⟶ Z) (i j : ℤ)

private lemma bij (i : ℤ) (K : DerivedCategory.Plus (ModuleCat.{u} R)) :
    Function.Bijective (evalPlus R i (K := K)) := by
  let M := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K.obj
  have hh : Function.Bijective (fun f : 𝟙_ (ModuleCat.{u} R) ⟶ M => f.hom (1 : R)) := by
    constructor
    · intro f g h
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change f.hom (1 : R) = g.hom (1 : R) at h
      have e : r • (1 : R) = r := mul_one r
      rw [← e, map_smul, map_smul, h]
    · intro v
      exact ⟨ModuleCat.ofHom (LinearMap.id.smulRight v : R →ₗ[R] M), one_smul R v⟩
  have he := GeoVolumeTwo.EtaCup.projectiveEvaluation (𝟙_ (ModuleCat.{u} R)) i K.obj
  exact (hh.comp he).comp ((ObjectProperty.fullyFaithfulι _).homEquiv
    (X := generator R i) (Y := K)).bijective

private lemma eval_map {K L : DerivedCategory.Plus (ModuleCat.{u} R)}
    (f : generator R i ⟶ K) (g : K ⟶ L) :
    ((H R i).map g).hom (evalPlus R i f) = evalPlus R i (f ≫ g) := by
  unfold evalPlus evaluate
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ← assoc, ← assoc]
  rfl

private lemma nc : NaturalCup R S t i j := by
  let e (n : ℤ) (K : DerivedCategory.Plus (ModuleCat.{u} R)) :=
    Equiv.ofBijective _ (bij R n K)
  let c := fun X Y x y => evalPlus R (i+j) (cupHom R S t i j (X := X) (Y := Y)
    ((e i (U.obj X)).symm x) ((e j (W.obj Y)).symm y))
  have hc (X : A) (Y : B) (f : generator R i ⟶ U.obj X) (g : generator R j ⟶ W.obj Y) :
      c X Y (evalPlus R i f) (evalPlus R j g) = evalPlus R (i+j) (cupHom R S t i j f g) := by
    unfold c
    rw [show evalPlus R i (K := U.obj X) = ⇑(e i _) from rfl,
        show evalPlus R j (K := W.obj Y) = ⇑(e j _) from rfl,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨c, hc, ?_⟩
  intro X X' Y Y' p q x y
  obtain ⟨f,rfl⟩ := (bij R i (U.obj X)).surjective x
  obtain ⟨g,rfl⟩ := (bij R j (W.obj Y)).surjective y
  rw [hc, eval_map, eval_map, eval_map, hc]
  congr 1
  unfold cupHom
  rw [assoc, assoc, ← t.naturality, Functor.comp_map, ← S.derived.map_comp_assoc]
  rfl

theorem vectorEvaluation : Specs.GeoVolumeTwo.EtaCup.vectorEvaluation.{u} := by
  intro R _ i K
  exact bij R i K

theorem cohomologyNatural : Specs.GeoVolumeTwo.EtaCup.cohomologyNatural := by
  intro R _ A B _ _ S U W Z t i j
  exact nc R S t i j
end GeoVolumeTwo.EtaCup
end

section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
open GeoVolumeTwo.Etale.Cup HomologicalComplex Category
namespace GeoVolumeTwo.EtaCup
variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] [BraidedCategory C]
private def br (K L : CochainComplex C ℤ) := (signedSwap K L).choose
@[reassoc] private lemma formula (K L : CochainComplex C ℤ) (i j n : ℤ) (h : i+j=n) :
    ιTensorObj K L i j n h ≫ (br C K L).hom.f n =
      (i*j).negOnePow • ((β_ (K.X i) (L.X j)).hom ≫ ιTensorObj L K j i n (by omega)) :=
  (signedSwap K L).choose_spec i j n h

private lemma natural {K L K' L' : CochainComplex C ℤ} (f : K ⟶ K') (g : L ⟶ L') :
    (tensorAll C).map (X := (K,L)) (Y := (K',L')) (f,g) ≫ (br C K' L').hom =
      (br C K L).hom ≫ (tensorAll C).map (X := (L,K)) (Y := (L',K')) (g,f) := by
  ext n : 1
  erw [comp_f]
  conv_rhs => erw [comp_f]
  apply mapBifunctor.hom_ext
  intro i j h
  change i + j = n at h
  erw [← assoc, ι_tensorAll, assoc, formula]
  conv_rhs => erw [formula_assoc, Linear.units_smul_comp, assoc, ι_tensorAll]
  rw [Linear.comp_units_smul, BraidedCategory.braiding_naturality_assoc]

private def brNat : totalTensor C ≅ CategoryTheory.Prod.swap _ _ ⋙ totalTensor C :=
  NatIso.ofComponents (fun K => br C K.1.obj K.2.obj) (fun f => natural C f.1.hom f.2.hom)

open DerivedCategory.Plus
variable (S : Descent C)

private def boundedBr : S.bounded ≅ CategoryTheory.Prod.swap _ _ ⋙ S.bounded :=
  ((CochainComplex.Plus.fullyFaithfulι C).whiskeringRight _).preimageIso
    (S.total ≪≫ brNat C ≪≫ Functor.isoWhiskerLeft (CategoryTheory.Prod.swap _ _) S.total.symm)

private def derivedBr : S.derived ≅ CategoryTheory.Prod.swap _ _ ⋙ S.derived := by
  let W := CochainComplex.Plus.quasiIso C
  have : W.ContainsIdentities := by unfold W CochainComplex.Plus.quasiIso; infer_instance
  let P : CochainComplex.Plus C × CochainComplex.Plus C ⥤
      DerivedCategory.Plus C × DerivedCategory.Plus C := Q.prod Q
  exact (Localization.fullyFaithfulWhiskeringLeft P (W.prod W) _).preimageIso
    (S.comparison ≪≫ Functor.isoWhiskerRight (boundedBr C S) Q ≪≫
      Functor.isoWhiskerLeft (CategoryTheory.Prod.swap _ _) S.comparison.symm)

private lemma compB (X Y : CochainComplex.Plus C) :
    ((boundedBr C S).hom.app (X,Y)).hom = S.total.hom.app (X,Y) ≫
      (br C X.obj Y.obj).hom ≫ S.total.inv.app (Y,X) := by
  let A := (CochainComplex.Plus.fullyFaithfulι C).whiskeringRight
    (CochainComplex.Plus C × CochainComplex.Plus C)
  exact NatTrans.congr_app (A.map_preimage (X := S.bounded) (Y := CategoryTheory.Prod.swap _ _ ⋙ S.bounded) (S.total ≪≫ brNat C ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.Prod.swap _ _) S.total.symm).hom) (X,Y)

private lemma compD (X Y : CochainComplex.Plus C) :
    (derivedBr C S).hom.app (Q.obj X,Q.obj Y) = S.comparison.hom.app (X,Y) ≫
      Q.map ((boundedBr C S).hom.app (X,Y)) ≫ S.comparison.inv.app (Y,X) := by
  let W := CochainComplex.Plus.quasiIso C
  have : W.ContainsIdentities := by unfold W CochainComplex.Plus.quasiIso; infer_instance
  let P : CochainComplex.Plus C × CochainComplex.Plus C ⥤
      DerivedCategory.Plus C × DerivedCategory.Plus C := Q.prod Q
  let A := Localization.fullyFaithfulWhiskeringLeft P (W.prod W) (DerivedCategory.Plus C)
  exact NatTrans.congr_app (A.map_preimage (X := S.derived) (Y := CategoryTheory.Prod.swap _ _ ⋙ S.derived) (S.comparison ≪≫
    Functor.isoWhiskerRight (boundedBr C S) Q ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.Prod.swap _ _) S.comparison.symm).hom) (X,Y)
local notation "G" i => Functor.obj (CochainComplex.singleFunctor C i) (𝟙_ C)
omit [MonoidalPreadditive C] [HasCoproducts.{0} C] [BraidedCategory C] in
private lemma move (n m : ℤ) (h : n = m) {K : CochainComplex C ℤ} (f : (G m) ⟶ K)
    (z : ∀ (k : ℤ), m = k → ((𝟙_ C) ⟶ K.X k))
    (hf : f.f m = (singleObjXSelf (.up ℤ) m (𝟙_ C)).hom ≫ z m rfl) :
    (eqToHom (congrArg (fun k => G k) h) ≫ f).f n =
      (singleObjXSelf (.up ℤ) n (𝟙_ C)).hom ≫ z n h.symm := by
  subst n
  simpa using hf

private lemma swap (i j : ℤ) :
    Cup.insert C i j ≫ (br C (G i) (G j)).hom = (i*j).negOnePow •
      (eqToHom (congrArg (fun k => G k) (add_comm i j)) ≫ Cup.insert C j i) := by
  apply from_single_hom_ext
  have h := move C (i+j) (j+i) (add_comm i j) (Cup.insert C j i)
    (fun k hk => (λ_ (𝟙_ C)).inv ≫
      ((singleObjXSelf (.up ℤ) j (𝟙_ C)).inv ⊗ₘ (singleObjXSelf (.up ℤ) i (𝟙_ C)).inv) ≫
      ιTensorObj (G j) (G i) j i k hk) (by rw [Cup.insert, mkHomFromSingle_f])
  rw [comp_f, Cup.insert, mkHomFromSingle_f, assoc, assoc, assoc, formula]
  simp only [Linear.comp_units_smul, units_smul_f_apply, h, BraidedCategory.braiding_naturality_assoc,
    leftUnitor_inv_braiding_assoc, ← unitors_inv_equal]
private lemma swapD (i j : ℤ) :
    delta C S i j ≫ (derivedBr C S).hom.app (gen C i,gen C j) =
      (i*j).negOnePow • (eqToHom (congrArg (gen C) (add_comm i j)) ≫ delta C S j i) := by
  unfold delta gen
  dsimp only
  rw [compD, assoc, Iso.inv_hom_id_app_assoc, ← Q.map_comp_assoc]
  let X := fun k => singlePlus (𝟙_ C) k
  have he (m n : ℤ) (h : m = n) :
      eqToHom (congrArg (fun k => Q.obj (X k)) h) = Q.map (eqToHom (congrArg X h)) := by
    subst m
    simp
  rw [he _ _ (add_comm i j), ← Q.map_comp_assoc, ← Linear.units_smul_comp, ← Functor.map_units_smul]
  congr 2
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, compB,
    assoc, Iso.inv_hom_id_app_assoc, ← assoc]
  erw [swap, Linear.units_smul_comp, assoc]
  have hm (m n : ℤ) (h : m = n) :
      (eqToHom (congrArg X h)).hom = eqToHom (congrArg (fun k => G k) h) := by
    subst m
    rfl
  rw [← hm (i+j) (j+i) (add_comm i j)]
  rfl

theorem derivedSwap : Specs.GeoVolumeTwo.EtaCup.derivedSwap := by
  intro C _ _ _ _ _ _ S
  exact ⟨brNat C, boundedBr C S, derivedBr C S,
    fun X Y => formula C X.obj Y.obj, compB C S, compD C S, swapD C S⟩
end GeoVolumeTwo.EtaCup
end
