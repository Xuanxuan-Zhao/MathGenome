import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLowEdge
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDerived
open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus Pretriangulated
open GeoVolumeTwo.Etale.Derived.Low
universe u
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaLowEdge
section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
  [Abelian C] [Abelian D]

lemma leMap (L : C ⥤ D) [L.Additive] [EnoughInjectives C]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (h : IsIso L.rightDerivedFunctorPlusUnit) (X : DerivedCategory.Plus C)
    (n : ℤ) [X.IsLE n] : ((derive L).obj X).IsLE n := by
  have := Localization.essSurj (Q (C := C)) (CochainComplex.Plus.quasiIso C)
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  have h0 : IsLE ((L.mapCochainComplexPlus ⋙ Q).obj K) n := by
    have hK : IsLE (Q.obj K) n := TStructure.t.isLE_of_iso e.symm n
    rw [← isLE_ι_obj_iff] at hK ⊢
    change (DerivedCategory.Q.obj K.obj).IsLE n at hK
    change (DerivedCategory.Q.obj ((L.mapHomologicalComplex _).obj K.obj)).IsLE n
    rw [DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff] at hK ⊢
    intro i hi
    exact ShortComplex.Exact.map (hK i hi) L
  exact TStructure.t.isLE_of_iso (asIso (L.rightDerivedFunctorPlusUnit.app K) ≪≫ (derive L).mapIso e) n

lemma geMap {L : C ⥤ D} [L.Additive] [EnoughInjectives C]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (h : IsIso L.rightDerivedFunctorPlusUnit) {R : DerivedCategory.Plus D ⥤ DerivedCategory.Plus C}
    (a : derive L ⊣ R) (X : DerivedCategory.Plus D) (n : ℤ) [X.IsGE n] :
    (R.obj X).IsGE n := by
  apply (TStructure.t.isGE_iff_orthogonal (n-1) n (by omega) _).mpr
  intro Y f hY
  have := leMap L h Y (n-1)
  apply (a.homEquiv Y X).symm.injective
  exact (TStructure.t.zero _ (n-1) n).trans (TStructure.t.zero _ (n-1) n).symm


local instance fullOne : (singleFunctor C 0).Full := by
  have : (singleFunctor C 0 ⋙ ι).Full := inferInstanceAs (DerivedCategory.singleFunctor C 0).Full
  exact Functor.Full.of_comp_faithful _ ι

local instance faithfulOne : (singleFunctor C 0).Faithful := by
  have : (singleFunctor C 0 ⋙ ι).Faithful := inferInstanceAs (DerivedCategory.singleFunctor C 0).Faithful
  exact Functor.Faithful.of_comp _ ι

lemma oneNat (L : C ⥤ D) [L.Additive] [EnoughInjectives C]
    (h : IsIso L.rightDerivedFunctorPlusUnit) {X Y : C} (f : X ⟶ Y) :
    (derive L).map ((singleFunctor C 0).map f) ≫ (onSingle L h Y).hom =
      (onSingle L h X).hom ≫ (singleFunctor D 0).map (L.map f) := by
  let g : stalkComplex X ⟶ stalkComplex Y := ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)
  let k : stalkComplex (L.obj X) ⟶ stalkComplex (L.obj Y) :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor D 0).map (L.map f))
  change (derive L).map (Q.map g) ≫ _ = _ ≫ Q.map k
  unfold onSingle
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  have hn := L.rightDerivedFunctorPlusUnit.naturality g
  dsimp only [Functor.comp_map] at hn
  rw [← cancel_epi (L.rightDerivedFunctorPlusUnit.app (stalkComplex X))]
  simp only [asIso_inv, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  erw [← hn, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, ← Q.map_comp]
  apply congrArg Q.map
  exact (CochainComplex.plus D).ι.map_injective
    ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.naturality f)

lemma bij {L : C ⥤ D} [L.Additive] [EnoughInjectives C]
    (h : IsIso L.rightDerivedFunctorPlusUnit) {R : D ⥤ C} [R.Additive] [EnoughInjectives D]
    (a : L ⊣ R) (b : derive L ⊣ derive R) (X : C) (M : D) :
    Function.Bijective (fun f : one X ⟶ one (R.obj M) =>
      f ≫ b.homEquiv _ _ ((onSingle L h _).hom ≫ (singleFunctor _ 0).map (a.counit.app M))) := by
  let e := (Functor.FullyFaithful.ofFullyFaithful (singleFunctor C 0)).homEquiv (X := X) (Y := R.obj M)
  let d := (Functor.FullyFaithful.ofFullyFaithful (singleFunctor D 0)).homEquiv (X := L.obj X) (Y := M)
  let u := e.symm.trans ((a.homEquiv X M).symm.trans (d.trans
    ((Iso.homCongr (onSingle L h X).symm (Iso.refl (one M))).trans (b.homEquiv _ _))))
  suffices (fun f : one X ⟶ one (R.obj M) =>
      f ≫ b.homEquiv _ _ ((onSingle L h _).hom ≫ (singleFunctor _ 0).map (a.counit.app M))) = u from
    this.symm ▸ u.bijective
  funext f
  obtain ⟨g, rfl⟩ := e.surjective f
  simp only [u, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id, Adjunction.homEquiv_counit]
  change (singleFunctor C 0).map g ≫ _ = b.homEquiv _ _
    (_ ≫ (singleFunctor _ 0).map (L.map g ≫ a.counit.app M))
  rw [← b.homEquiv_naturality_left, ← Category.assoc, oneNat, Category.assoc, Functor.map_comp]

lemma truncIso {X : C} {Y : DerivedCategory.Plus C} [Y.IsGE 0] (r : one X ⟶ Y)
    (h : ∀ Z : C, Function.Bijective (fun f : one Z ⟶ one X => f ≫ r)) :
    IsIso (TStructure.t.liftTruncLE r 0) := by
  let B := (TStructure.t.truncLE 0).obj Y
  have hB : B.IsGE 0 := by
    unfold B Triangulated.TStructure.truncLE
    infer_instance
  have hB' : B.IsLE 0 := by unfold B; infer_instance
  obtain ⟨Z, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (ι.obj B) 0
  let i : B ≅ one Z := ObjectProperty.isoMk _ e
  let j := (TStructure.t.truncLEι 0).app Y
  obtain ⟨g, hg⟩ := (h Z).2 (i.inv ≫ j)
  change g ≫ r = i.inv ≫ j at hg
  have eq : (i.hom ≫ g) ≫ r = j := by rw [Category.assoc, hg, Iso.hom_inv_id_assoc]
  refine ⟨⟨i.hom ≫ g, ?_, ?_⟩⟩
  · apply (h X).1
    dsimp only
    rw [Category.assoc, eq, Category.id_comp]
    exact TStructure.t.liftTruncLE_ι _ _
  · apply TStructure.t.to_truncLE_obj_ext
    rw [Category.assoc, Triangulated.TStructure.liftTruncLE_ι, Category.id_comp]
    exact eq

lemma truncBound (Y : DerivedCategory.Plus C) (n : ℕ)
    (h : ∀ i : ℕ, 0 < i → i < n → IsZero ((homologyFunctor C i).obj Y)) :
    ((TStructure.t.truncGT 0).obj Y).IsGE n := by
  rw [← isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  intro i hi
  by_cases h0 : i < 1
  · exact isZero_homology_of_isGE _ (0+1) i (by omega)
  have hy : IsZero ((homologyFunctor C i).obj Y) := by
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    exact h j (by omega) (by omega)
  let t := (TStructure.t.triangleLEGT 0).obj Y
  have ht := TStructure.t.triangleLEGT_distinguished 0 Y
  let H := homologyFunctor C 0
  have he : Epi ((H.shift i).map t.mor₂) :=
    (H.homologySequence_epi_shift_map_mor₂_iff t ht i (i+1) rfl).mpr
      ((isZero_homology_of_isLE ((TStructure.t.truncLE 0).obj Y) 0 (i+1) (by omega)).eq_of_tgt _ _)
  change IsZero ((H.shift i).obj t.obj₃)
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi ((H.shift i).map t.mor₂)).mp
  exact hy.eq_of_src _ _

lemma edgeBound (F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (hf : ∀ (X : DerivedCategory.Plus C) (n : ℤ), X.IsGE n → (F.obj X).IsGE n)
    {X : C} {Y : DerivedCategory.Plus C} [Y.IsGE 0] (r : one X ⟶ Y)
    (hr : ∀ Z : C, Function.Bijective (fun f : one Z ⟶ one X => f ≫ r))
    (q : ℕ) (h : ∀ i : ℕ, 0 < i → i < q → IsZero ((homologyFunctor C i).obj Y)) :
    Mono ((homologyFunctor D q).map (F.map r)) ∧
    (IsZero ((homologyFunctor C q).obj Y) → IsIso ((homologyFunctor D q).map (F.map r))) := by
  let t := F.mapTriangle.obj ((TStructure.t.triangleLEGT 0).obj Y)
  have ht : t ∈ distTriang _ := F.map_distinguished _ (TStructure.t.triangleLEGT_distinguished 0 Y)
  let H := homologyFunctor D 0
  have hm : Mono ((H.shift (q : ℤ)).map t.mor₁) := by
    have hq : t.obj₃.IsGE q := hf _ _ (truncBound Y q h)
    apply (H.homologySequence_mono_shift_map_mor₁_iff t ht (q-1) q (by omega)).mpr
    exact (isZero_homology_of_isGE t.obj₃ q (q-1) (by omega)).eq_of_src _ _
  have := truncIso r hr
  have he := TStructure.t.liftTruncLE_ι r 0
  rw [← he, F.map_comp, Functor.map_comp]
  change Mono (_ ≫ (H.shift (q : ℤ)).map t.mor₁) ∧
    (_ → IsIso (_ ≫ (H.shift (q : ℤ)).map t.mor₁))
  refine ⟨by infer_instance, fun hq => ?_⟩
  have hb : t.obj₃.IsGE (↑(q+1 : ℕ)) := by
    apply hf
    apply truncBound
    intro i hi il
    by_cases e : i = q
    · exact e.symm ▸ hq
    · exact h i hi (by omega)
  have hep : Epi ((H.shift (q : ℤ)).map t.mor₁) :=
    (H.homologySequence_epi_shift_map_mor₁_iff t ht q).mpr
      ((isZero_homology_of_isGE t.obj₃ (↑(q+1 : ℕ)) q (by omega)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((H.shift (q : ℤ)).map t.mor₁)
  infer_instance

end

variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
    [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)] {c : continuousChange.{u}} (s : System A c)
    {U V W X Y Z : Scheme.{u}}

include s in
lemma pushGE (a : V ⟶ X) (M : DerivedCategory.Plus (Sh V A)) (n : ℤ) (hM : M.IsGE n) :
    ((push A c a).obj M).IsGE n := by
  have := s.exactLeft a
  have := (s.adj a).isLeftAdjoint
  have := s.add a
  exact geMap (s.law a).1 (s.derivedAdj a) M n

lemma rowBij (a : V ⟶ X) (M : Sh V A) (D : Sh X A) :
    Function.Bijective (fun f : one D ⟶ one ((direct A c a).obj M) => f ≫ row s a M) := by
  have := s.add a
  exact bij (s.law a).1 (s.adj a) (s.derivedAdj a) D M

lemma low : bounds s := by
  intro V X Z a f M q _ h
  have := pushGE s a (one M) 0 inferInstance
  obtain ⟨hm, he⟩ := edgeBound (push A c f) (pushGE s f) (row s a M) (rowBij s a M) q h
  unfold edgeMap edge
  rw [Functor.map_comp]
  exact ⟨by infer_instance, fun hq => by have := he hq; infer_instance⟩

lemma rowNat (a : V ⟶ X) {M N : Sh V A} (d : M ⟶ N) :
    (singleFunctor _ 0).map ((direct A c a).map d) ≫ row s a N =
      row s a M ≫ (push A c a).map ((singleFunctor _ 0).map d) := by
  have := s.add a
  unfold row
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  apply congrArg
  unfold pullOne
  rw [← Category.assoc, oneNat, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun u => _ ≫ (singleFunctor _ 0).map u) ((s.adj a).counit.naturality d)

lemma nat : natural s := by
  intro V X Z a f M N d
  unfold edge
  rw [← Functor.map_comp_assoc, rowNat, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (fun u => _ ≫ u) ((s.comp a f _ rfl).hom.naturality
    ((singleFunctor _ 0).map d))

lemma liftRow (g : W ⟶ X) (D : Sh X A) (b : U ⟶ W) (N : Sh U A)
    (u : (s.pull g).obj (one D) ⟶ (push A c b).obj (one N)) :
    ∃! t : (s.pull g).obj (one D) ⟶ one ((direct A c b).obj N), t ≫ row s b N = u := by
  let e := pullOne s g D
  obtain ⟨l, hl⟩ := (rowBij s b N _).2 (e.inv ≫ u)
  change l ≫ row s b N = e.inv ≫ u at hl
  refine ⟨e.hom ≫ l, by dsimp only; rw [Category.assoc, hl, Iso.hom_inv_id_assoc], ?_⟩
  intro y hy
  apply (cancel_epi e.inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply (rowBij s b N _).1
  dsimp only
  rw [Category.assoc, hy, hl]

lemma compareEdges : squares s := by
  intro U V W X Y Z p a b g f k m w v r M
  let N := (inverseImage A p).obj M
  let D := (direct A c a).obj M
  obtain ⟨t, ht, hu⟩ := liftRow s g D b N
    ((s.pull g).map (row s a M) ≫ (s.bc w).app (one M) ≫
      (push A c b).map (pullOne s p M).hom)
  refine ⟨t, ⟨ht, ?_⟩, fun y hy => hu y hy.1⟩
  have h := NatTrans.congr_app ((EtaDerived.rectangles s w v r).1) (one M)
  simp only [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
    Functor.comp_obj] at h
  have hv := (s.bc v).naturality (row s a M)
  have hk := (s.comp b k _ rfl).hom.naturality (pullOne s p M).hom
  dsimp only [Functor.comp_map, Functor.comp_obj] at hv hk
  unfold edge
  rw [← Functor.map_comp_assoc, ht, Functor.map_comp, Functor.map_comp,
    Functor.map_comp]
  simp only [Category.assoc]
  rw [hk, ← Category.assoc, ← hv]
  simp only [Category.assoc]
  rw [← Category.assoc ((s.bc v).app _), h]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

theorem result : Specs.GeoVolumeTwo.EtaLowEdge.result.{u} := by
  intro A _ _ _ _ _ c s
  exact ⟨low s, nat s, compareEdges s⟩

end GeoVolumeTwo.EtaLowEdge
