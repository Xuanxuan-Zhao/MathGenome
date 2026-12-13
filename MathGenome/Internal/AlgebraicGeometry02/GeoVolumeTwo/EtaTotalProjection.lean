import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTotalProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaForget
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Int.Interval

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup DerivedCategory.Plus MonoidalCategory HomologicalComplex
open Category Preadditive
universe u
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory
namespace GeoVolumeTwo.EtaTotalProjection

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasCoproducts.{0} C] [HasCoproducts.{0} D]
  {ι : Type} (f : ι → C) (s : Finset ι) (hs : ∀ i, i ∉ s → IsZero (f i))
include hs in
private lemma supportedId [DecidableEq ι] :
    ∑ i ∈ s, Sigma.π f i ≫ Sigma.ι f i = 𝟙 (∐ f) := by
  apply Sigma.hom_ext
  intro i
  by_cases hi : i ∈ s
  · rw [comp_sum, Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      rw [Sigma.ι_π_of_ne_assoc _ (Ne.symm hj), zero_comp]
  · exact (hs i hi).eq_of_src _ _

include hs in
private lemma supportedComparison (G : C ⥤ D) [G.Additive] :
    IsIso (sigmaComparison G f) := by
  classical
  refine ⟨⟨∑ i ∈ s, G.map (Sigma.π f i) ≫ Sigma.ι (fun i => G.obj (f i)) i, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison_assoc, comp_sum]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi]
      · rw [← assoc, ← G.map_comp, Sigma.ι_π_eq_id, G.map_id, id_comp, comp_id]
      · intro j _ hj
        rw [← assoc, ← G.map_comp, Sigma.ι_π_of_ne _ (Ne.symm hj), G.map_zero, zero_comp]
    · exact (G.map_isZero (hs i hi)).eq_of_src _ _
  · rw [sum_comp]
    simp only [assoc, ι_comp_sigmaComparison, ← G.map_comp, ← G.map_sum,
      supportedId f s hs, G.map_id]
end

private abbrev Diag (n : ℤ) := {p : ℤ × ℤ // p.1 + p.2 = n}
section
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproducts.{0} C]
private abbrev terms (K L : CochainComplex C ℤ) (n : ℤ) (p : Diag n) :=
  K.X p.val.1 ⊗ L.X p.val.2

omit [HasCoproducts.{0} C] in
private lemma support (K L : CochainComplex.Plus C) (n : ℤ) :
    ∃ s : Finset (Diag n), ∀ i, i ∉ s → IsZero (terms K.obj L.obj n i) := by
  obtain ⟨a,ha⟩ := K.property
  obtain ⟨b,hb⟩ := L.property
  refine ⟨(Finset.Icc a (n-b)).image (fun i => ⟨(i,n-i), by dsimp; omega⟩), ?_⟩
  rintro ⟨⟨i,j⟩,h⟩ hn
  change i+j=n at h
  by_cases hi : i < a
  · exact (tensorRight (L.obj.X j)).map_isZero (K.obj.isZero_of_isStrictlyGE a i hi)
  by_cases hj : j < b
  · exact (tensorLeft (K.obj.X i)).map_isZero (L.obj.isZero_of_isStrictlyGE b j hj)
  exact (hn (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr (by omega),
    Subtype.ext (Prod.ext rfl (show n-i=j by omega))⟩)).elim
end

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasCoproducts.{0} C] [HasCoproducts.{0} D]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private lemma totalZero (G : D ⥤ C) [G.Additive] (K L : CochainComplex.Plus D)
    (hz : ∀ i j, IsZero (G.obj (K.obj.X i ⊗ L.obj.X j))) (n : ℤ) :
    IsZero (G.obj ((tensorObj K.obj L.obj).X n)) := by
  obtain ⟨s,hs⟩ := support K L n
  let f := terms K.obj L.obj n
  have := supportedComparison f s hs G
  refine IsZero.of_iso ?_ (asIso (sigmaComparison G f)).symm
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext
  exact fun p => (hz p.val.1 p.val.2).eq_of_src _ _

private lemma totalIso (G : D ⥤ C) [G.Additive] (K L : CochainComplex.Plus D)
    (M N : CochainComplex C ℤ) (n : ℤ)
    (t : (tensorObj M N).X n ⟶ G.obj ((tensorObj K.obj L.obj).X n))
    (e : ∀ i j, M.X i ⊗ N.X j ≅ G.obj (K.obj.X i ⊗ L.obj.X j))
    (he : ∀ i j (h : i+j=n), ιTensorObj M N i j n h ≫ t =
      (e i j).hom ≫ G.map (ιTensorObj K.obj L.obj i j n h)) : IsIso t := by
  obtain ⟨s,hs⟩ := support K L n
  let f := terms K.obj L.obj n
  have := supportedComparison f s hs G
  let d := Sigma.mapIso (f := terms M N n) (g := fun i => G.obj (f i))
    (fun p => e p.val.1 p.val.2)
  suffices t = d.hom ≫ sigmaComparison G f by rw [this]; infer_instance
  apply Sigma.hom_ext
  intro p
  unfold d
  erw [Sigma.ι_mapIso_hom_assoc, ι_comp_sigmaComparison]
  exact he _ _ p.property
end

section
variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {H : D ⥤ C}
private lemma transport (a : F ⊣ H) {X M : C} {Y N : D} (i : X ≅ M) (j : Y ≅ N)
    (g : F.obj X ⟶ Y) (t : F.obj M ⟶ N)
    (h : F.map i.hom ≫ t = g ≫ j.hom) (ht : IsIso (a.homEquiv _ _ t)) :
    IsIso (a.homEquiv _ _ g) := by
  have e := congrArg (a.homEquiv _ _) h
  rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right] at e
  rw [← isIso_comp_right_iff _ (H.map j.hom)]
  rw [← e]
  infer_instance

private lemma summand (a : F ⊣ H) {M P : C} {N Q U : D} (m : U ⟶ F.obj M)
    [IsIso m] (v : Q ≅ F.obj P) (i : M ⟶ P) (k : U ⟶ Q)
    (r : Q ⟶ N) (h : k ≫ v.hom = m ≫ F.map i) :
    i ≫ a.homEquiv _ _ (v.inv ≫ r) = a.homEquiv _ _ (inv m ≫ k ≫ r) := by
  rw [← a.homEquiv_naturality_left, ← assoc, ← assoc]
  have : F.map i ≫ v.inv = inv m ≫ k := by
    rw [← cancel_epi m, IsIso.hom_inv_id_assoc, ← assoc, ← h, assoc, Iso.hom_inv_id, comp_id]
  rw [this]
end

open private ι_tensorAll from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasCoproducts.{0} C] [HasCoproducts.{0} D]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  {F : C ⥤ D} {H : D ⥤ C} [F.Additive] [H.Additive] (a : F ⊣ H)
  (S : Descent C) (T : Descent D)
  (K : CochainComplex.Plus C) (I : CochainComplex.Plus D)

private abbrev counitPair : ((F.mapCochainComplexPlus).obj K,(F.mapCochainComplexPlus).obj (H.mapCochainComplexPlus.obj I)) ⟶ ((F.mapCochainComplexPlus).obj K,I) :=
  (𝟙 _, a.counit.mapCochainComplexPlus.app I)

variable (v : tensorObj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((H.mapCochainComplexPlus.obj I)).obj) ≅ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (tensorObj K.obj ((H.mapCochainComplexPlus.obj I)).obj))
    (w : T.bounded.obj ((F.mapCochainComplexPlus).obj K,(F.mapCochainComplexPlus).obj (H.mapCochainComplexPlus.obj I)) ≅ (F.mapCochainComplexPlus).obj (S.bounded.obj (K,(H.mapCochainComplexPlus.obj I))))

private lemma square
    (hw : w.hom.hom = T.total.hom.app ((F.mapCochainComplexPlus).obj K,(F.mapCochainComplexPlus).obj (H.mapCochainComplexPlus.obj I)) ≫ v.hom ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (S.total.inv.app (K,(H.mapCochainComplexPlus.obj I)))) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (S.total.hom.app (K,(H.mapCochainComplexPlus.obj I))) ≫ v.inv ≫ (totalTensor D).map (counitPair a K I) =
      (w.inv ≫ T.bounded.map (counitPair a K I)).hom ≫ T.total.hom.app ((F.mapCochainComplexPlus).obj K,I) := by
  have hn := T.total.hom.naturality (counitPair a K I)
  change (T.bounded.map (counitPair a K I)).hom ≫ _ = _ at hn
  change _ = (w.inv.hom ≫ (T.bounded.map (counitPair a K I)).hom) ≫ _
  rw [assoc, hn, ← cancel_epi w.hom.hom]
  have e : w.hom.hom ≫ w.inv.hom = 𝟙 _ :=
    (CochainComplex.Plus.ι D).congr_map w.hom_inv_id
  rw [← assoc w.hom.hom w.inv.hom, e, id_comp, hw]
  simp only [assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [(F.mapHomologicalComplex (ComplexShape.up ℤ)).map_id, id_comp, Iso.hom_inv_id_assoc]

private lemma transposeIso
    (m : ∀ i j, F.obj (K.obj.X i) ⊗ F.obj (((H.mapCochainComplexPlus.obj I)).obj.X j) ⟶ F.obj (K.obj.X i ⊗ ((H.mapCochainComplexPlus.obj I)).obj.X j))
    [∀ i j, IsIso (m i j)]
    (ht : ∀ i j, IsIso (a.homEquiv _ _ (inv (m i j) ≫
      (𝟙 _ ⊗ₘ a.counit.app (I.obj.X j)))))
    (hv : ∀ i j n (h : i+j=n),
      ιTensorObj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((H.mapCochainComplexPlus.obj I)).obj) i j n h ≫ v.hom.f n =
        m i j ≫ F.map (ιTensorObj K.obj ((H.mapCochainComplexPlus.obj I)).obj i j n h))
    (hw : w.hom.hom = T.total.hom.app ((F.mapCochainComplexPlus).obj K,(F.mapCochainComplexPlus).obj (H.mapCochainComplexPlus.obj I)) ≫ v.hom ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (S.total.inv.app (K,(H.mapCochainComplexPlus.obj I)))) :
    IsIso (a.unit.mapCochainComplexPlus.app (S.bounded.obj (K,(H.mapCochainComplexPlus.obj I))) ≫
      (H.mapCochainComplexPlus).map (w.inv ≫ T.bounded.map (counitPair a K I))) := by
  rw [← ObjectProperty.isIso_hom_iff]
  apply +allowSynthFailures Hom.isIso_of_components
  intro n
  refine transport a (Hom.isoApp (S.total.app (K,(H.mapCochainComplexPlus.obj I))) n)
    (Hom.isoApp (T.total.app ((F.mapCochainComplexPlus).obj K,I)) n) ((w.inv ≫ T.bounded.map (counitPair a K I)).hom.f n)
    (v.inv.f n ≫ ((totalTensor D).map (counitPair a K I)).f n) ?_ ?_
  · exact congrArg (fun f => f.f n) (square a S T K I v w hw)
  · refine totalIso H (F.mapCochainComplexPlus.obj K) I K.obj (H.mapCochainComplexPlus.obj I).obj n _
      (fun i j => @asIso _ _ _ _ _ (ht i j)) ?_
    intro i j h
    erw [summand a (m i j) (Hom.isoApp v n) _ _ _ (hv i j n h)]
    have e := ι_tensorAll (𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj)) (a.counit.mapCochainComplexPlus.app I).hom i j n h
    erw [e, ← assoc, a.homEquiv_naturality_right]
    rfl
end

theorem totalProjection : Specs.GeoVolumeTwo.EtaTotalProjection.totalProjection.{u} := by
  intro X _ _ R _ _ _ _ _ _ _ ht F H a hz hm ht' S T K I hi A B G L v w hv hw
  constructor
  · have : H.IsRightAdjoint := a.isRightAdjoint
    apply EtaForget.unitOfAcyclicTerms H
    intro n q hq
    refine IsZero.of_iso ?_ ((Derived.higher H q).mapIso
      (Hom.isoApp (T.total.app (A.obj K,I)) n))
    exact totalZero (Derived.higher H q) (A.obj K) I
      (fun i j => hz (K.obj.X i) (I.obj.X j) q hq) n
  · exact transposeIso a S T K I v w
      (fun i j => constantTensor X R (K.obj.X i) (H.obj (I.obj.X j)))
      (fun i j => ht' (K.obj.X i) (I.obj.X j)) hv hw

end GeoVolumeTwo.EtaTotalProjection
