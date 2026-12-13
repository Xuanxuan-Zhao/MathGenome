import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCech
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaStructureDerivedPull

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Etale.QC
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.EtaStructureDerivedPull
open Etale.Derived DerivedCategory.Plus EtaCech Low

section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
  {B : Type (u+1)} [Category.{u} B]
  [Abelian C] [Abelian D] [Abelian B]
  {M : C} {N : D} (I : InjectiveResolution M) (J : InjectiveResolution N)

abbrev K : CochainComplex.Plus C := ⟨I.cochainComplex, 0, inferInstance⟩
abbrev aug : stalkComplex M ⟶ K I := ObjectProperty.homMk I.ι'

local instance augIso : IsIso (Q.map (aug I)) := by
  apply Localization.inverts Q (CochainComplex.Plus.quasiIso C)
  rw [CochainComplex.Plus.quasiIso_iff]
  exact inferInstanceAs (QuasiIso I.ι')

variable (G : C ⥤ B) (H : D ⥤ B) [G.Additive] [H.Additive]
  [EnoughInjectives C] [EnoughInjectives D]

local instance unitK : IsIso (G.rightDerivedFunctorPlusUnit.app (K I)) := by
  have hi : ∀ i, Injective ((K I).obj.X i) := fun i =>
    inferInstanceAs (Injective (I.cochainComplex.X i))
  exact EtaDerived.unitIso G (K I)

def toK : (derive G).obj (one M) ≅ Q.obj (G.mapCochainComplexPlus.obj (K I)) :=
  (derive G).mapIso (asIso (Q.map (aug I))) ≪≫
    (asIso (G.rightDerivedFunctorPlusUnit.app (K I))).symm

/-- Compute the derived category model using the augmentation directly, so its
compatibility with chain maps reduces to naturality of the derived unit. -/
def compute (n : ℕ) : (higher G n).obj M ≅ (mapped G I).homology n :=
  (homologyFunctor B n).mapIso (toK I G) ≪≫
    (DerivedCategory.homologyFunctorFactors B n).app (G.mapCochainComplexPlus.obj (K I)).obj ≪≫
    HomologicalComplex.homologyMapIso (compareComplex G I) n ≪≫
    (mapped G I).extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl

/-- A map between the two derived objects can be computed using any compatible
chain map on the natural-number indexed resolutions. -/
lemma transport (n : ℕ)
    (a : (derive G).obj (one M) ⟶ (derive H).obj (one N))
    (p : G.mapCochainComplexPlus.obj (K I) ⟶ H.mapCochainComplexPlus.obj (K J))
    (g : mapped G I ⟶ mapped H J)
    (ha : a ≫ (toK J H).hom = (toK I G).hom ≫ Q.map p)
    (hp : ∀ i : ℕ, p.hom.f i ≫ H.map (J.cochainComplexXIso i i rfl).hom =
      G.map (I.cochainComplexXIso i i rfl).hom ≫ g.f i) :
    (homologyFunctor B n).map a ≫ (compute J H n).hom =
      (compute I G n).hom ≫ HomologicalComplex.homologyMap g n := by
  have he : p.hom ≫ (compareComplex H J).hom = (compareComplex G I).hom ≫
      HomologicalComplex.extendMap g ComplexShape.embeddingUpNat := by
    ext i
    by_cases hi : 0 ≤ i
    · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      change p.hom.f i ≫ (compareTerm H J i).hom = (compareTerm G I i).hom ≫ _
      erw [compareTerm_nat, compareTerm_nat,
        HomologicalComplex.extendMap_f g ComplexShape.embeddingUpNat (i := i) (i' := (i : ℤ)) rfl]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id_assoc, reassoc_of% (hp i)]
    · exact (G.map_isZero (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 i
        (by omega))).eq_of_src _ _
  have hn := (DerivedCategory.homologyFunctorFactors B n).hom.naturality p.hom
  dsimp only [compute, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyMapIso_hom]
  rw [← Functor.map_comp_assoc, ha, Functor.map_comp, Category.assoc]
  simp only [Category.assoc]
  congr 1
  erw [reassoc_of% hn]
  congr 1
  erw [← HomologicalComplex.homologyMap_comp_assoc, he,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    HomologicalComplex.extendHomologyIso_hom_naturality]

def identify (n : ℕ) : (higher G n).obj M ≅ (G.rightDerived n).obj M :=
  compute I G n ≪≫ (I.isoRightDerivedObj G n).symm

lemma natural {M' : C} (I' : InjectiveResolution M') (n : ℕ) (f : M ⟶ M') :
    (higher G n).map f ≫ (identify I' G n).hom =
      (identify I G n).hom ≫ (G.rightDerived n).map f := by
  let d := InjectiveResolution.desc f I' I
  have hd : I.ι.f 0 ≫ d.f 0 = f ≫ I'.ι.f 0 := InjectiveResolution.desc_commutes_zero ..
  let t : InjectiveResolution.Hom I I' f := ⟨d, by rw [CochainComplex.single₀_map_f_zero]; exact hd⟩
  let p : K I ⟶ K I' := ObjectProperty.homMk t.hom'
  let m : stalkComplex M ⟶ stalkComplex M' :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)
  have hm : m ≫ aug I' = aug I ≫ p := by
    exact ObjectProperty.hom_ext _ (t.ι'_comp_hom').symm
  have ha : (derive G).map (Q.map m) ≫ (toK I' G).hom =
      (toK I G).hom ≫ Q.map (G.mapCochainComplexPlus.map p) := by
    simp only [toK, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv]
    rw [← Functor.map_comp_assoc, ← Q.map_comp, hm, Q.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc]
    congr 1
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (G.rightDerivedFunctorPlusUnit.naturality p).symm
  have hp (i : ℕ) :
      (G.mapCochainComplexPlus.map p).hom.f i ≫ G.map (I'.cochainComplexXIso i i rfl).hom =
      G.map (I.cochainComplexXIso i i rfl).hom ≫ ((G.mapHomologicalComplex _).map d).f i := by
    change G.map (t.hom'.f i) ≫ _ = _ ≫ G.map (t.hom.f i)
    rw [← G.map_comp, t.hom'_f i i rfl, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, G.map_comp]
  have he := transport I I' G G n _ _ _ ha hp
  dsimp only [identify, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, InjectiveResolution.isoRightDerivedObj_inv_naturality f I I' d hd G n]
  erw [← Category.assoc, he, Category.assoc]
  rfl

lemma independent (I' : InjectiveResolution M) (n : ℕ) :
    (identify I G n).hom = (identify I' G n).hom := by
  simpa using (natural I G I' n (𝟙 M)).symm

variable {R : D ⥤ C} [R.Additive] {L : C ⥤ D} [L.Additive]

def lift (d : I.cocomplex ⟶ mapped R J) : K I ⟶ R.mapCochainComplexPlus.obj (K J) :=
  ObjectProperty.homMk (HomologicalComplex.extendMap d ComplexShape.embeddingUpNat ≫
    (compareComplex R J).inv)

omit [EnoughInjectives C] [EnoughInjectives D] in
lemma lift_f (d : I.cocomplex ⟶ mapped R J) (i : ℕ) :
    (lift I J d).hom.f i =
      (I.cochainComplexXIso i i rfl).hom ≫ d.f i ≫ R.map (J.cochainComplexXIso i i rfl).inv := by
  change (HomologicalComplex.extendMap d ComplexShape.embeddingUpNat).f (i : ℤ) ≫
    (compareTerm R J i).inv = _
  erw [compareTerm_nat, HomologicalComplex.extendMap_f d ComplexShape.embeddingUpNat
    (i := i) (i' := (i : ℤ)) rfl]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The derived adjoint of the coefficient map is represented on resolutions by
the extension of the given lift. Its augmentation square only needs degree zero. -/
lemma adjLift (a : L ⊣ R) (b : derive L ⊣ derive R) (hc : compatible a b)
    (f : L.obj M ⟶ N) (d : I.cocomplex ⟶ mapped R J)
    (hd : I.ι.f 0 ≫ d.f 0 = a.homEquiv _ _ f ≫ R.map (J.ι.f 0)) :
    b.homEquiv _ _ ((onSingle L hc.1 M).hom ≫ (singleFunctor _ 0).map f) ≫
      (derive R).map (Q.map (aug J)) =
    Q.map (aug I) ≫ Q.map (lift I J d) ≫ R.rightDerivedFunctorPlusUnit.app (K J) := by
  let m : stalkComplex (L.obj M) ⟶ stalkComplex N :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor D 0).map f)
  let z := (EtaSlice.singleMove L M).hom ≫ m ≫ aug J
  have hz : (EtaDerived.complexAdj a).homEquiv _ _ z = aug I ≫ lift I J d := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.from_single_hom_ext
    change a.unit.app _ ≫ R.map
      (((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M).f 0 ≫
        ((HomologicalComplex.single D (.up ℤ) 0).map f).f 0 ≫ J.ι'.f 0) =
      I.ι'.f 0 ≫ (lift I J d).hom.f 0
    erw [lift_f I J d 0, I.ι'_f_zero, J.ι'_f_zero]
    simp [HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
    erw [R.map_id, R.map_id, Category.id_comp, Category.id_comp, reassoc_of% hd,
      Adjunction.homEquiv_unit, Category.assoc]
    rfl
  have := hc.1
  rw [← Adjunction.homEquiv_naturality_right, ← Q.map_comp_assoc, ← hz]
  change b.homEquiv _ _ (((inv _ ≫ Q.map (EtaSlice.singleMove L M).hom) ≫ Q.map m) ≫ _) = _
  rw [Category.assoc, Category.assoc, ← Q.map_comp, ← Q.map_comp]
  exact EtaSlice.adjOnComplex a b hc z

/-- Pass from the adjoint map to the map on derived sections using the defining
unit equation for the comparison of a composite. -/
lemma square (e : R ⋙ G ≅ H) [IsIso (comparison e)]
    (t : one M ⟶ (derive R).obj (one N)) (p : K I ⟶ R.mapCochainComplexPlus.obj (K J))
    (ht : t ≫ (derive R).map (Q.map (aug J)) =
      Q.map (aug I) ≫ Q.map p ≫ R.rightDerivedFunctorPlusUnit.app (K J)) :
    ((derive G).map t ≫ inv ((comparison e).app (one N))) ≫ (toK J H).hom =
      (toK I G).hom ≫ Q.map (G.mapCochainComplexPlus.map p ≫
        e.hom.mapCochainComplexPlus.app (K J)) := by
  have he : e.hom.mapCochainComplexPlus.app (K J) ≫ e.inv.mapCochainComplexPlus.app (K J) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, e.hom_inv_id,
      NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  dsimp only [toK, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv]
  rw [← Category.assoc, IsIso.comp_inv_eq]
  apply (cancel_mono ((comparison e).app (Q.obj (K J)))).mp
  simp only [Category.assoc]
  rw [(comparison e).naturality (Q.map (aug J))]
  erw [IsIso.inv_hom_id_assoc, Functor.comp_map, ← Functor.map_comp, ht, Functor.map_comp,
    Functor.map_comp, EtaDerived.comparison_app, Q.map_comp (G.mapCochainComplexPlus.map p)]
  simp only [Category.assoc]
  erw [← Q.map_comp_assoc (e.hom.mapCochainComplexPlus.app (K J)), he, Q.map_id, Category.id_comp,
    reassoc_of% (G.rightDerivedFunctorPlusUnit.naturality p), IsIso.inv_hom_id_assoc]

lemma pull (e : R ⋙ G ≅ H) [IsIso (comparison e)]
    (a : L ⊣ R) (b : derive L ⊣ derive R) (hc : compatible a b)
    (f : L.obj M ⟶ N) (d : I.cocomplex ⟶ mapped R J)
    (hd : I.ι.f 0 ≫ d.f 0 = a.homEquiv _ _ f ≫ R.map (J.ι.f 0))
    (g : mapped G I ⟶ mapped H J)
    (hg : ∀ i, g.f i = G.map (d.f i) ≫ e.hom.app (J.cocomplex.X i)) (n : ℕ) :
    (homologyFunctor B n).map
      ((derive G).map (b.homEquiv _ _ ((onSingle L hc.1 M).hom ≫ (singleFunctor _ 0).map f)) ≫
        inv ((comparison e).app (one N))) ≫ (identify J H n).hom =
      (identify I G n).hom ≫ (I.isoRightDerivedObj G n).hom ≫
        HomologicalComplex.homologyMap g n ≫ (J.isoRightDerivedObj H n).inv := by
  have ha := square I J G H e _ _ (adjLift I J a b hc f d hd)
  have hp (i : ℕ) :
      (G.mapCochainComplexPlus.map (lift I J d) ≫ e.hom.mapCochainComplexPlus.app (K J)).hom.f i ≫
        H.map (J.cochainComplexXIso i i rfl).hom =
      G.map (I.cochainComplexXIso i i rfl).hom ≫ g.f i := by
    change (G.map ((lift I J d).hom.f i) ≫ e.hom.app (J.cochainComplex.X i)) ≫ _ = _
    erw [lift_f, hg, Category.assoc, ← e.hom.naturality, Functor.comp_map, ← G.map_comp_assoc,
      Category.assoc, Category.assoc, ← R.map_comp, Iso.inv_hom_id, R.map_id, Category.comp_id,
      G.map_comp, Category.assoc]
  dsimp only [identify, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc (compute I G n).hom, Iso.inv_hom_id_assoc, ← Category.assoc,
    transport I J G H n _ _ _ ha hp, Category.assoc]
end

theorem comparison : Specs.GeoVolumeTwo.EtaStructureDerivedPull.comparison.{u} := by
  let E := Derived.sections AddCommGrpCat.{u}
  refine ⟨fun X h n => identify (InjectiveResolution.of (sheaf X h)) (E X) n,
    fun X h n t => natural _ _ _ n t, ?_⟩
  intro X Y f h k n a ha c s hf m hm
  obtain ⟨I,J,l,g,hl,hd,hg,rfl⟩ := ha
  let R := direct AddCommGrpCat.{u} c f
  let e := sectionsIso AddCommGrpCat.{u} c f
  -- Naturality on the whole site makes the supplied lift a map of sheaf complexes.
  let d : I.cocomplex ⟶ mapped R J := {
    f := fun i => ⟨l i⟩
    comm' := fun i j _ => by
      apply (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).map_injective
      exact hd i j
  }
  let t := ((s.adj f).homEquiv _ _).symm m
  have ht : I.ι.f 0 ≫ d.f 0 = (s.adj f).homEquiv _ _ t ≫ R.map (J.ι.f 0) := by
    unfold t
    rw [Equiv.apply_symm_apply]
    apply (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).map_injective
    ext U : 2
    change (I.ι.f 0).hom.app U ≫ (l 0).app U =
      m.hom.app U ≫ (J.ι.f 0).hom.app (op ((change f).obj U.unop))
    erw [hm U.unop]
    exact hl U.unop
  have hv (i : ℕ) : g.f i = (E X).map (d.f i) ≫ e.hom.app (J.cocomplex.X i) := by
    rw [hg, op_id, (I.cocomplex.X i).obj.map_id, Category.id_comp]
    rfl
  have := s.add f
  rw [independent (InjectiveResolution.of (sheaf X h)) (E X) I n,
    independent (InjectiveResolution.of (sheaf Y k)) (E Y) J n]
  exact pull I J (E X) (E Y) e (s.adj f) (s.derivedAdj f) (s.law f) t d ht g hv n

end GeoVolumeTwo.EtaStructureDerivedPull
