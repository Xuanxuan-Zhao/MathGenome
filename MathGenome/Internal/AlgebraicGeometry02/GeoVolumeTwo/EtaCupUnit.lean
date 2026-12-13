import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupUnit
import Batteries.Tactic.OpenPrivate
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.Cup.Classes DerivedCategory.Plus Category
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

open GeoVolumeTwo.Etale.Cup.Units HomologicalComplex
namespace GeoVolumeTwo.EtaCupUnit
open private GeoVolumeTwo.EtaCup.ι_tensorAll GeoVolumeTwo.EtaCup.eval_map from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
open GeoVolumeTwo.EtaCup

theorem sheafPreservation : Specs.GeoVolumeTwo.EtaCupUnit.sheafPreservation.{u} := by
  intro X R _ _
  constructor
  · intro Y
    have := (tensorExact X R Y).2.1
    exact inferInstanceAs (PreservesColimit (Functor.empty.{0} _) (tensorLeft Y))
  · intro Y
    have := (tensorExact X R Y).2.2.2
    exact inferInstanceAs (PreservesColimit (Functor.empty.{0} _) (tensorRight Y))

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasCoproducts.{0} D]
    [pl : ∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
    [pr : ∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
    (T : Descent D)
local notation "U" => singlePlus (𝟙_ D) 0
local notation "J" i => singlePlus (𝟙_ D) i
local notation "G" i => Functor.obj (CochainComplex.singleFunctor D i) (𝟙_ D)


omit pl in
private lemma leftF (X : CochainComplex.Plus D) (n : ℤ) :
    (HomologicalComplex.leftUnitor X.obj).inv.f n =
      (λ_ (X.obj.X n)).inv ≫
      ((singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv ▷ X.obj.X n) ≫
      ιTensorObj (U).obj X.obj 0 n n (zero_add n) :=
  HomologicalComplex.leftUnitor'_inv X.obj n

private def leftComplex : CochainComplex.Plus.ι D ≅ left U ⋙ totalTensor D :=
  NatIso.ofComponents (fun X => (HomologicalComplex.leftUnitor X.obj).symm) (by
    intro X Y f
    ext n : 1
    erw [comp_f]
    conv_rhs => erw [comp_f]
    erw [leftF Y, leftF X, assoc, assoc, GeoVolumeTwo.EtaCup.ι_tensorAll (𝟙 (U).obj) f.hom]
    erw [id_f, id_tensorHom, leftUnitor_inv_naturality_assoc (f.hom.f n),
      whisker_exchange_assoc]
    rfl)


-- Lift first along the full inclusion of bounded complexes, then along localization.
omit pl in
private lemma leftLift :
    ∃ l : left (gen D 0) ⋙ T.derived ≅ 𝟭 _,
    ∀ X : CochainComplex.Plus D,
    l.inv.app (Q.obj X) = Q.map (X := X) (Y := T.bounded.obj (U,X))
      (ObjectProperty.homMk ((HomologicalComplex.leftUnitor X.obj).inv ≫
        T.total.inv.app (U,X))) ≫ T.comparison.inv.app (U,X) := by
  let A := (CochainComplex.Plus.fullyFaithfulι D).whiskeringRight (CochainComplex.Plus D)
  let m : (𝟭 (CochainComplex.Plus D)) ⋙ CochainComplex.Plus.ι D ≅
      (left U ⋙ T.bounded) ⋙ CochainComplex.Plus.ι D :=
    leftComplex ≪≫ Functor.isoWhiskerLeft (left U) T.total.symm
  let c : 𝟭 _ ≅ left U ⋙ T.bounded := A.preimageIso m
  let B := Localization.fullyFaithfulWhiskeringLeft Q (CochainComplex.Plus.quasiIso D)
    (DerivedCategory.Plus D)
  let v : (left U ⋙ T.bounded) ⋙ Q ≅ Q ⋙ (left (gen D 0) ⋙ T.derived) :=
    NatIso.ofComponents (fun X => (T.comparison.app (U,X)).symm) (by
      intro X Y f
      have hv := T.comparison.inv.naturality ((left U).map f)
      simp only [Functor.comp_map, Functor.prod_map, left, Functor.prod'_map,
        show ((Functor.const _).obj U).map f = 𝟙 U from rfl, Functor.id_map] at hv
      erw [Q.map_id U] at hv
      exact hv)
  let d : Q ⋙ 𝟭 _ ≅ Q ⋙ (left (gen D 0) ⋙ T.derived) :=
    Functor.isoWhiskerRight c Q ≪≫ v
  refine ⟨(B.preimageIso d).symm, fun X => ?_⟩
  have hc : c.hom.app X = ObjectProperty.homMk (X := X) (Y := T.bounded.obj (U,X))
      ((HomologicalComplex.leftUnitor X.obj).inv ≫ T.total.inv.app (U,X)) := by
    apply ObjectProperty.hom_ext
    exact NatTrans.congr_app (A.map_preimage (X := 𝟭 _) (Y := left U ⋙ T.bounded) m.hom) X
  have hd : (B.preimageIso d).hom.app (Q.obj X) =
      Q.map (c.hom.app X) ≫ T.comparison.inv.app (U,X) :=
    NatTrans.congr_app (B.map_preimage (X := 𝟭 _) (Y := left (gen D 0) ⋙ T.derived) d.hom) X
  rw [hc] at hd
  exact hd

omit pr in
private lemma rightF (X : CochainComplex.Plus D) (n : ℤ) :
    (HomologicalComplex.rightUnitor X.obj).inv.f n =
      (ρ_ (X.obj.X n)).inv ≫
      (X.obj.X n ◁ (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv) ≫
      ιTensorObj X.obj (U).obj n 0 n (add_zero n) :=
  HomologicalComplex.rightUnitor'_inv X.obj n

private def rightComplex : CochainComplex.Plus.ι D ≅ right U ⋙ totalTensor D :=
  NatIso.ofComponents (fun X => (HomologicalComplex.rightUnitor X.obj).symm) (by
    intro X Y f
    ext n : 1
    erw [comp_f]
    conv_rhs => erw [comp_f]
    erw [rightF Y, rightF X, assoc, assoc, GeoVolumeTwo.EtaCup.ι_tensorAll f.hom (𝟙 (U).obj)]
    erw [id_f, tensorHom_id, rightUnitor_inv_naturality_assoc (f.hom.f n),
      whisker_exchange_assoc])


omit pr in
private lemma rightLift :
    ∃ l : right (gen D 0) ⋙ T.derived ≅ 𝟭 _,
    ∀ X : CochainComplex.Plus D,
    l.inv.app (Q.obj X) = Q.map (X := X) (Y := T.bounded.obj (X,U))
      (ObjectProperty.homMk ((HomologicalComplex.rightUnitor X.obj).inv ≫
        T.total.inv.app (X,U))) ≫ T.comparison.inv.app (X,U) := by
  let A := (CochainComplex.Plus.fullyFaithfulι D).whiskeringRight (CochainComplex.Plus D)
  let m : (𝟭 (CochainComplex.Plus D)) ⋙ CochainComplex.Plus.ι D ≅
      (right U ⋙ T.bounded) ⋙ CochainComplex.Plus.ι D :=
    rightComplex ≪≫ Functor.isoWhiskerLeft (right U) T.total.symm
  let c : 𝟭 _ ≅ right U ⋙ T.bounded := A.preimageIso m
  let B := Localization.fullyFaithfulWhiskeringLeft Q (CochainComplex.Plus.quasiIso D)
    (DerivedCategory.Plus D)
  let v : (right U ⋙ T.bounded) ⋙ Q ≅ Q ⋙ (right (gen D 0) ⋙ T.derived) :=
    NatIso.ofComponents (fun X => (T.comparison.app (X,U)).symm) (by
      intro X Y f
      have hv := T.comparison.inv.naturality ((right U).map f)
      simp only [Functor.comp_map, Functor.prod_map, right, Functor.prod'_map,
        show ((Functor.const _).obj U).map f = 𝟙 U from rfl, Functor.id_map] at hv
      erw [Q.map_id U] at hv
      exact hv)
  let d : Q ⋙ 𝟭 _ ≅ Q ⋙ (right (gen D 0) ⋙ T.derived) :=
    Functor.isoWhiskerRight c Q ≪≫ v
  refine ⟨(B.preimageIso d).symm, fun X => ?_⟩
  have hc : c.hom.app X = ObjectProperty.homMk (X := X) (Y := T.bounded.obj (X,U))
      ((HomologicalComplex.rightUnitor X.obj).inv ≫ T.total.inv.app (X,U)) := by
    apply ObjectProperty.hom_ext
    exact NatTrans.congr_app (A.map_preimage (X := 𝟭 _) (Y := right U ⋙ T.bounded) m.hom) X
  have hd : (B.preimageIso d).hom.app (Q.obj X) =
      Q.map (c.hom.app X) ≫ T.comparison.inv.app (X,U) :=
    NatTrans.congr_app (B.map_preimage (X := 𝟭 _) (Y := right (gen D 0) ⋙ T.derived) d.hom) X
  rw [hc] at hd
  exact hd

omit pl pr [MonoidalPreadditive D] [HasCoproducts.{0} D] in
private lemma singleTransport (n i : ℤ) (h : n = i) {K : CochainComplex D ℤ}
    (f : (G n) ⟶ K) (g : (G i) ⟶ K)
    (z : ∀ k : ℤ, n = k → (𝟙_ D ⟶ K.X k))
    (hf : f.f n = (singleObjXSelf (.up ℤ) n (𝟙_ D)).hom ≫ z n rfl)
    (hg : g.f i = (singleObjXSelf (.up ℤ) i (𝟙_ D)).hom ≫ z i h) :
    f = (eqToHom (congrArg (fun k => J k) h)).hom ≫ g := by
  subst n
  apply from_single_hom_ext
  simpa using hf.trans hg.symm

omit pl in
private lemma leftInsert (i : ℤ) :
    Cup.insert D 0 i = (eqToHom (congrArg (fun k => J k) (zero_add i))).hom ≫
      (HomologicalComplex.leftUnitor (J i).obj).inv := by
  refine singleTransport (0+i) i (zero_add i) _ _
    (fun k hk => (λ_ (𝟙_ D)).inv ≫
      ((singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv ⊗ₘ (singleObjXSelf (.up ℤ) i (𝟙_ D)).inv) ≫
      ιTensorObj (G 0) (G i) 0 i k hk) (by rw [Cup.insert, mkHomFromSingle_f]) ?_
  erw [leftF (J i), tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc,
    Iso.hom_inv_id_assoc]
  rfl

omit pr in
private lemma rightInsert (i : ℤ) :
    Cup.insert D i 0 = (eqToHom (congrArg (fun k => J k) (add_zero i))).hom ≫
      (HomologicalComplex.rightUnitor (J i).obj).inv := by
  refine singleTransport (i+0) i (add_zero i) _ _
    (fun k hk => (λ_ (𝟙_ D)).inv ≫
      ((singleObjXSelf (.up ℤ) i (𝟙_ D)).inv ⊗ₘ (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv) ≫
      ιTensorObj (G i) (G 0) i 0 k hk) (by rw [Cup.insert, mkHomFromSingle_f]) ?_
  erw [rightF (J i), unitors_inv_equal, tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc,
    Iso.hom_inv_id_assoc]
  rfl

omit pl pr [MonoidalPreadditive D] [HasCoproducts.{0} D] in
private lemma mapDegree (n i : ℤ) (h : n = i) :
    eqToHom (congrArg (gen D) h) = Q.map (eqToHom (congrArg (fun k => J k) h)) := by
  subst n
  simp [gen]

omit pl pr [MonoidalPreadditive D] [HasCoproducts.{0} D] in
private lemma transportEvaluation (R : Type u) [Field R]
    {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
    {F : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (b : L ⊣ F) (s : ∀ i, gen D i ≅ L.obj (generator R i))
    {n i : ℤ} (h : n = i) {K M : DerivedCategory.Plus D}
    (x : generator R n ⟶ F.obj M) (p : M ⟶ K) (f : generator R i ⟶ F.obj K)
    (hx : transpose R b s x ≫ p = eqToHom (congrArg (gen D) h) ≫ transpose R b s f) :
    ((H R n).map (F.map p)).hom (evalPlus R n x) =
      recast R h (K := F.obj K) (evalPlus R i f) := by
  subst n
  rw [GeoVolumeTwo.EtaCup.eval_map]
  have he : x ≫ F.map p = f := by
    apply (b.homEquiv _ _).symm.injective
    apply (cancel_epi (s i).hom).mp
    rw [b.homEquiv_naturality_right_symm, ← assoc]
    simpa only [transpose, eqToHom_refl, id_comp] using hx
  rw [he]
  rfl

theorem unitLaws : Specs.GeoVolumeTwo.EtaCupUnit.unitLaws := by
  intro D _ _ _ _ _ _ _ T
  obtain ⟨l, hl⟩ := leftLift T
  obtain ⟨r, hr⟩ := rightLift T

  have leftLaw (i : ℤ) (K : DerivedCategory.Plus D) (f : gen D i ⟶ K) :
      multiply T (𝟙 (gen D 0)) f ≫ l.hom.app K =
        eqToHom (congrArg (gen D) (zero_add i)) ≫ f := by
    have hd : delta D T 0 i = eqToHom (congrArg (gen D) (zero_add i)) ≫ l.inv.app (gen D i) := by
      rw [mapDegree _ _ (zero_add i)]
      unfold delta gen
      dsimp only
      rw [hl, ← Q.map_comp_assoc]
      congr 2
      apply ObjectProperty.hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
        ObjectProperty.homMk_hom, leftInsert, assoc]
    unfold multiply
    rw [hd, assoc, assoc]
    erw [l.hom.naturality f, Iso.inv_hom_id_app_assoc]
    rfl

  have rightLaw (i : ℤ) (K : DerivedCategory.Plus D) (f : gen D i ⟶ K) :
      multiply T f (𝟙 (gen D 0)) ≫ r.hom.app K =
        eqToHom (congrArg (gen D) (add_zero i)) ≫ f := by
    have hd : delta D T i 0 = eqToHom (congrArg (gen D) (add_zero i)) ≫ r.inv.app (gen D i) := by
      rw [mapDegree _ _ (add_zero i)]
      unfold delta gen
      dsimp only
      rw [hr, ← Q.map_comp_assoc]
      congr 2
      apply ObjectProperty.hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
        ObjectProperty.homMk_hom, rightInsert, assoc]
    unfold multiply
    rw [hd, assoc, assoc]
    erw [r.hom.naturality f, Iso.inv_hom_id_app_assoc]
    rfl

  refine ⟨l, r, hl, leftLaw, hr, rightLaw, ?_⟩
  intro R _ S L F b e s _ ht
  let w := b.homEquiv _ _ (s 0).inv
  have hw : transpose R b s w = 𝟙 _ := by simp [transpose, w]
  refine ⟨w, hw, ?_⟩
  intro i K f
  constructor
  · apply transportEvaluation R b s (zero_add i)
    rw [ht, hw, leftLaw]
  · apply transportEvaluation R b s (add_zero i)
    rw [ht, hw, rightLaw]

end GeoVolumeTwo.EtaCupUnit
