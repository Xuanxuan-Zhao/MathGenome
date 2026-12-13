import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Limits
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.Algebra.Category.Ring.FinitePresentation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open GeoVolumeTwo GeoVolumeTwo.Approximation
universe u w
noncomputable section

namespace GeoVolumeTwo.Limits

theorem ringLimit : Specs.GeoVolumeTwo.Limits.ringLimit.{u} := by
  intro J _ _ R r hr
  exact ⟨isLimitOfPreserves Scheme.Spec hr.op⟩

theorem charts : Specs.GeoVolumeTwo.Limits.charts.{u,w} := by
  intro I _ _ D _ _ _ c hc
  exact ⟨isAffineHom_π_app D c hc, nonempty_isColimit_Γ_mapCocone D c hc,
    fun _ _ U hU h ↦ Scheme.exists_isOpenCover_and_isAffine_of_finite D c hc U hU h⟩

theorem covers : Specs.GeoVolumeTwo.Limits.covers.{u,w} := by
  intro I _ _ D _ _ c hc
  refine ⟨?_, fun _ W h ↦ exists_map_eq_top D c hc W h⟩
  intro J _ U hU h
  classical
  choose j V hV hVU using fun k ↦ exists_preimage_eq D c hc (U k) (h k)
  cases nonempty_fintype J
  obtain ⟨i, fi⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  replace fi : ∀ k, i ⟶ j k := fun k ↦ (fi (by simp)).some
  obtain ⟨k, fkj, e⟩ := exists_map_eq_top D c hc (⨆ x, D.map (fi x) ⁻¹ᵁ V x) (by
    simp_rw [Scheme.Hom.preimage_iSup, ← Scheme.Hom.comp_preimage, c.w, hVU]
    exact hU)
  refine ⟨k, fun x ↦ D.map (fkj ≫ fi x) ⁻¹ᵁ V _, ?_, fun x ↦
    ⟨(D.map _).isCompact_preimage (hV x), ?_⟩⟩
  · refine top_le_iff.mp (e.symm.trans_le ?_)
    simp_rw [Scheme.Hom.preimage_iSup, ← Scheme.Hom.comp_preimage, ← D.map_comp]
    simp
  · rw [← Scheme.Hom.comp_preimage, c.w, hVU]

theorem maps : Specs.GeoVolumeTwo.Limits.maps.{u} := by
  intro I _ _ D _ _ _ c hc S X t f _ a ha
  exact Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t f c hc a ha

theorem equality : Specs.GeoVolumeTwo.Limits.equality.{u} := by
  intro I _ _ D _ _ c hc S X t f _ i a b ha hb hab
  exact Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType D t f c hc a b ha hb hab

section
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  {i : I} (X : Over (D.obj i))

@[simps]
def stages : Over i ⥤ Scheme.{u} where
  obj j := pullback X.hom (D.map j.hom)
  map {j k} a := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ D.map a.left)
    (by rw [Category.assoc, ← D.map_comp, Over.w, pullback.condition])
  map_id j := by apply pullback.hom_ext <;> simp
  map_comp f g := by apply pullback.hom_ext <;> simp

@[simps]
def stageCone : Cone (stages D X) where
  pt := pullback X.hom (c.π.app i)
  π.app j := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c.π.app j.left)
    (by rw [Category.assoc, c.w, pullback.condition])
  π.naturality j k a := by apply pullback.hom_ext <;> simp

@[simps]
def stageBase : stages D X ⟶ Over.forget i ⋙ D where
  app j := pullback.snd _ _
  naturality j k a := by simp

instance [∀ {j k} (a : j ⟶ k), IsAffineHom (D.map a)] {j k : Over i} (a : j ⟶ k) :
    IsAffineHom ((stages D X).map a) := by
  have h : IsPullback ((stages D X).map a) (pullback.snd X.hom (D.map j.hom))
      (pullback.snd X.hom (D.map k.hom)) (D.map a.left) := by
    apply IsPullback.of_right _ (by simp) (IsPullback.of_hasPullback X.hom (D.map k.hom))
    simp only [stages_map, pullback.lift_fst, ← D.map_comp, Over.w]
    exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance

variable [IsCofiltered I]

attribute [local instance] CategoryTheory.isConnected_of_hasTerminal
def stageLimit (hc : IsLimit c) : IsLimit (stageCone D c X) := by
  refine isLimitOfIsPullbackOfIsConnected (stageBase D X) _ _
    (by exact { hom := pullback.snd X.hom (c.π.app i), w := by intro j; simp })
    (fun j ↦ ?_) ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc)
  change IsPullback _ (pullback.snd X.hom (c.π.app i)) (pullback.snd _ _) (c.π.app j.left)
  apply IsPullback.of_right _ (by simp) (IsPullback.of_hasPullback X.hom (D.map j.hom))
  simp only [stageCone_π_app, pullback.lift_fst, c.w]
  exact IsPullback.of_hasPullback _ _


@[simps]
def stageStructure : stages D X ⟶ (Functor.const _).obj (D.obj i) where
  app j := pullback.fst _ _ ≫ X.hom
  naturality j k a := by simp

variable [∀ {j k} (a : j ⟶ k), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [QuasiCompact X.hom]

instance stageCompact (j : Over i) : CompactSpace ((stages D X).obj j) := by
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom (D.map j.hom))

instance stageQS [∀ j, QuasiSeparatedSpace (D.obj j)] [QuasiSeparated X.hom]
    (j : Over i) : QuasiSeparatedSpace ((stages D X).obj j) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.snd X.hom (D.map j.hom))

variable {Y : Over (D.obj i)}

theorem relativeMap [∀ j, QuasiSeparatedSpace (D.obj j)] [QuasiSeparated X.hom]
    [LocallyOfFinitePresentation Y.hom] (hc : IsLimit c)
    (a : (baseChange (c.π.app i)).obj X ⟶ (baseChange (c.π.app i)).obj Y) :
    ∃ (j : Over i) (b : (baseChange (D.map j.hom)).obj X ⟶ (baseChange (D.map j.hom)).obj Y),
      (stageCone D c X).π.app j ≫ b.left ≫ projection Y (D.map j.hom) =
        a.left ≫ projection Y (c.π.app i) := by
  have ha : a.left ≫ pullback.snd Y.hom (c.π.app i) = pullback.snd X.hom (c.π.app i) :=
    Over.w a
  obtain ⟨j, g, hg, h⟩ := maps (stages D X) (stageCone D c X) (stageLimit D c X hc)
    (stageStructure D X) Y.hom (a.left ≫ pullback.fst Y.hom (c.π.app i)) (by
      ext j
      simp only [NatTrans.comp_app, stageStructure_app, stageCone_π_app,
        Functor.const_map_app, pullback.lift_snd_assoc, c.w,
        Category.assoc, pullback.condition]
      rw [← Category.assoc, ha])
  have w : g ≫ Y.hom = pullback.snd X.hom (D.map j.hom) ≫ D.map j.hom :=
    h.trans pullback.condition
  refine ⟨j, Over.homMk (pullback.lift g _ w) (pullback.lift_snd _ _ _), ?_⟩
  change _ ≫ pullback.lift g _ w ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst]
  exact hg


omit [IsCofiltered I] [∀ {j k : I} (a : j ⟶ k), IsAffineHom (D.map a)] [∀ j, CompactSpace (D.obj j)] [QuasiCompact X.hom] in
lemma map_projection {T : Scheme.{u}} (p : T ⟶ D.obj i) (a : X ⟶ Y) :
    ((baseChange p).map a).left ≫ projection Y p = projection X p ≫ a.left :=
  pullback.lift_fst _ _ _

theorem relativeEquality [LocallyOfFiniteType Y.hom] (hc : IsLimit c)
    (a b : X ⟶ Y) (h : (baseChange (c.π.app i)).map a = (baseChange (c.π.app i)).map b) :
    ∃ (j : I) (p : j ⟶ i), (baseChange (D.map p)).map a = (baseChange (D.map p)).map b := by
  have e : projection X (c.π.app i) ≫ a.left = projection X (c.π.app i) ≫ b.left := by
    rw [← map_projection, ← map_projection, h]
  let j : Over i := Over.mk (𝟙 i)
  obtain ⟨k, p, hp⟩ := equality (stages D X) (stageCone D c X) (stageLimit D c X hc)
    (stageStructure D X) Y.hom (i := j)
    (pullback.fst X.hom (D.map j.hom) ≫ a.left)
    (pullback.fst X.hom (D.map j.hom) ≫ b.left)
    (by simp) (by simp) (by simpa [projection] using e)
  refine ⟨k.left, k.hom, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [map_projection, map_projection]
    simpa [projection] using hp
  · exact (Over.w _).trans (Over.w _).symm

end

section Algebra
open scoped TensorProduct
open Algebra.Presentation
variable {J : Type u} [Category.{u} J] [IsFiltered J] (R : J ⥤ CommRingCat.{u})
  (r : Cocone R) (hr : IsColimit r)

include hr in
lemma liftRelations {n m : ℕ} (v : Fin m → MvPolynomial (Fin n) r.pt) :
    ∃ (j : J) (w : Fin m → MvPolynomial (Fin n) (R.obj j)),
      ∀ a, MvPolynomial.map (r.ι.app j).hom (w a) = v a := by
  classical
  have h := isColimitOfPreserves (forget _) hr
  let s := Finset.univ.biUnion fun a ↦ (v a).coeffs
  choose i x hx using fun b : s ↦ Types.jointly_surjective_of_isColimit h b.val
  obtain ⟨j, f⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  have hmem (a : Fin m) : v a ∈ Set.range (MvPolynomial.map (r.ι.app j).hom) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro b hb
    let t : s := ⟨b, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hb⟩⟩
    let g : i t ⟶ j := (f (by simp)).some
    exact ⟨R.map g (x t), (congr($(r.w g).hom (x t))).trans (hx t)⟩
  choose w hw using hmem
  exact ⟨j, w, hw⟩

include hr in
/-- Lift the relations and compare evaluation kernels after base change. -/
theorem descendPresentation (A : Type u) [CommRing A] [Algebra r.pt A]
    {n m : ℕ} (P : Algebra.Presentation r.pt A (Fin n) (Fin m)) :
    ∃ (j : J) (B : Type u) (_ : CommRing B) (_ : Algebra (R.obj j) B),
      let _alg : Algebra (R.obj j) r.pt := (r.ι.app j).hom.toAlgebra
      Nonempty (Algebra.Presentation (R.obj j) B (Fin n) (Fin m)) ∧
        Nonempty ((r.pt ⊗[R.obj j] B) ≃ₐ[r.pt] A) := by
  obtain ⟨j, w, hw⟩ := liftRelations R r hr P.relation
  let _alg : Algebra (R.obj j) r.pt := (r.ι.app j).hom.toAlgebra
  let B := MvPolynomial (Fin n) (R.obj j) ⧸ Ideal.span (Set.range w)
  let Q : Algebra.Presentation (R.obj j) B (Fin n) (Fin m) := naive (v := w)
  refine ⟨j, B, inferInstance, inferInstance, ⟨Q⟩, ?_⟩
  have e : (Q.baseChange r.pt).relation = P.relation := funext hw
  have h : (Q.baseChange r.pt).ker = P.ker := by
    rw [← span_range_relation_eq_ker, ← span_range_relation_eq_ker, e]
  exact ⟨((Q.baseChange r.pt).quotientEquiv.restrictScalars r.pt).symm.trans
    ((Ideal.quotientEquivAlgOfEq r.pt h).trans (P.quotientEquiv.restrictScalars r.pt))⟩

include hr in
theorem descendAlgebra (A : Type u) [CommRing A] [Algebra r.pt A]
    [Algebra.FinitePresentation r.pt A] :
    ∃ (j : J) (B : Type u) (_ : CommRing B) (_ : Algebra (R.obj j) B),
      let _alg : Algebra (R.obj j) r.pt := (r.ι.app j).hom.toAlgebra
      Algebra.FinitePresentation (R.obj j) B ∧
        Nonempty ((r.pt ⊗[R.obj j] B) ≃ₐ[r.pt] A) := by
  obtain ⟨n, m, ⟨P⟩⟩ := exists_presentation_fin r.pt A
  obtain ⟨j,B,_,_,⟨Q⟩,e⟩ := descendPresentation R r hr A P
  exact ⟨j,B,inferInstance,inferInstance,Q.finitePresentation_of_isFinite,e⟩

open CommRingCat

def affineObject (S A : Type u) [CommRing S] [CommRing A] [Algebra S A] :
    Over (Spec (of S)) := Over.mk (Spec.map (ofHom (algebraMap S A)))

lemma affineObject_fp (S A : Type u) [CommRing S] [CommRing A] [Algebra S A]
    [Algebra.FinitePresentation S A] : FP (affineObject S A).hom := by
  change FP (Spec.map (ofHom (algebraMap S A)))
  refine ⟨inferInstance, inferInstance, (LocallyOfFinitePresentation.SpecMap_iff _).mpr ?_⟩
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
def affineObjectIso (S T B A : Type u) [CommRing S] [CommRing T] [CommRing B] [CommRing A]
    [Algebra S T] [Algebra S B] [Algebra T A] (e : (T ⊗[S] B) ≃ₐ[T] A) :
    (baseChange (Spec.map (ofHom (algebraMap S T)))).obj (affineObject S B) ≅
      affineObject T A := by
  let f := Spec.map (ofHom (algebraMap S B))
  let g := Spec.map (ofHom (algebraMap S T))
  refine Over.isoMk (pullbackSymmetry f g ≪≫ pullbackSpecIso S T B ≪≫
    Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op) ?_
  change ((pullbackSymmetry f g).hom ≫ (pullbackSpecIso S T B).hom ≫
    Spec.map (ofHom e.symm.toRingHom)) ≫ Spec.map (ofHom (algebraMap T A)) = pullback.snd f g
  simp only [Category.assoc, ← Spec.map_comp]
  have he : ofHom (algebraMap T A) ≫ ofHom e.symm.toRingHom =
      ofHom (algebraMap T (T ⊗[S] B)) := by
    ext x
    exact e.symm.commutes x
  rw [he, pullbackSpecIso_hom_fst']
  exact pullbackSymmetry_hom_comp_fst _ _

include hr in
theorem descendAffineObject (A : Type u) [CommRing A] [Algebra r.pt A]
    [Algebra.FinitePresentation r.pt A] :
    ∃ (j : J) (X : Over (Spec (R.obj j))), IsAffine X.left ∧ FP X.hom ∧
      Nonempty ((baseChange (Spec.map (r.ι.app j))).obj X ≅ affineObject r.pt A) := by
  obtain ⟨j, B, hB, hAlg, hfp, ⟨e⟩⟩ := descendAlgebra R r hr A
  let _alg : Algebra (R.obj j) r.pt := (r.ι.app j).hom.toAlgebra
  refine ⟨j, affineObject (R.obj j) B, ?_, affineObject_fp _ _, ⟨affineObjectIso (R.obj j) r.pt B A e⟩⟩
  exact inferInstanceAs (IsAffine (Spec (of B)))

end Algebra

lemma fp_baseChange {S T : Scheme.{u}} {X : Over S} (hX : FP X.hom) (p : T ⟶ S) :
    FP ((baseChange p).obj X).hom := by
  obtain ⟨_, _, _⟩ := hX
  change FP (pullback.snd X.hom p)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
def isoOfAffineBase {S : Scheme.{u}} [IsAffine S] (X : Over S) [IsAffine X.left] :
    (baseChange S.isoSpec.hom).obj (Over.mk (Spec.map X.hom.appTop)) ≅ X := by
  refine Over.isoMk (asIso (pullback.fst (Spec.map X.hom.appTop) S.isoSpec.hom) ≪≫
    X.left.isoSpec.symm) ?_
  change (pullback.fst _ _ ≫ X.left.isoSpec.inv) ≫ X.hom = pullback.snd _ _
  rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, pullback.condition_assoc,
    Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem affineObjects {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ i, IsAffine (D.obj i)] (c : Cone D) (hc : IsLimit c)
    (X : Over c.pt) [IsAffine X.left] [LocallyOfFinitePresentation X.hom] :
    ∃ (i : I) (Y : Over (D.obj i)), IsAffine Y.left ∧ FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ X) := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  let _alg : Algebra (Scheme.Γ.mapCocone c.op).pt Γ(X.left, ⊤) := X.hom.appTop.hom.toAlgebra
  have hfp : Algebra.FinitePresentation (Scheme.Γ.mapCocone c.op).pt Γ(X.left, ⊤) := X.hom.finitePresentation_appTop
  obtain ⟨hr⟩ := nonempty_isColimit_Γ_mapCocone D c hc
  obtain ⟨j, Y, hY, hp, ⟨e⟩⟩ := descendAffineObject (D.op ⋙ Scheme.Γ)
    (Scheme.Γ.mapCocone c.op) hr Γ(X.left, ⊤)
  let p := (D.obj j.unop).isoSpec.hom
  let g : c.pt ⟶ D.obj j.unop := c.π.app j.unop
  refine ⟨j.unop, (baseChange p).obj Y, ?_, fp_baseChange hp p, ?_⟩
  · change IsAffine (pullback Y.hom p)
    infer_instance
  · have w : c.pt.isoSpec.hom ≫ Spec.map g.appTop = g ≫ p :=
      Scheme.isoSpec_hom_naturality g
    refine ⟨((baseChangeComp g p).app Y).symm ≪≫ ?_⟩
    rw [← w]
    exact (baseChangeComp c.pt.isoSpec.hom (Spec.map g.appTop)).app Y ≪≫
      (baseChange c.pt.isoSpec.hom).mapIso e ≪≫ isoOfAffineBase X

set_option backward.isDefEq.respectTransparency false in
def overPullbackIso {U V S T : Scheme.{u}} {g : U ⟶ V} {u : U ⟶ S} {v : V ⟶ T}
    {p : S ⟶ T} (h : IsPullback g u v p) (Y : Over V) :
    (Over.map u).obj ((baseChange g).obj Y) ≅
      (baseChange p).obj ((Over.map v).obj Y) :=
  let s := (IsPullback.of_hasPullback Y.hom g).paste_vert h
  Over.isoMk s.isoPullback s.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
theorem descendChart {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    (c : Cone D) (hc : IsLimit c) (U : c.pt.Opens) (hU : IsAffineOpen U)
    (X : Over U.toScheme) [IsAffine X.left] [LocallyOfFinitePresentation X.hom] :
    ∃ (i : I) (Y : Over (D.obj i)), IsAffine Y.left ∧ FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ (Over.map U.ι).obj X) := by
  obtain ⟨i, V, hV, rfl⟩ := exists_isAffineOpen_preimage_eq D c hc U hU
  have (j : Over i) : IsAffine ((opensDiagram D i V).obj j) := hV.preimage (D.map j.hom)
  obtain ⟨j, Y, hY, hfp, ⟨e⟩⟩ := affineObjects (opensDiagram D i V) (opensCone D c i V)
    (isLimitOpensCone D c hc i V) X
  let u := (c.π.app i ⁻¹ᵁ V).ι
  let v := (D.map j.hom ⁻¹ᵁ V).ι
  have sq : IsPullback ((opensCone D c i V).π.app j) u v (c.π.app j.left) :=
    IsOpenImmersion.isPullback _ _ _ _ (by simp [u, v]) (by simp [u, v, ← Scheme.Hom.comp_preimage])
  refine ⟨j.left, (Over.map v).obj Y, hY, ?_, ⟨(overPullbackIso sq Y).symm ≪≫
    (Over.map u).mapIso e⟩⟩
  obtain ⟨_, _, _⟩ := hfp
  have : IsAffine (D.map j.hom ⁻¹ᵁ V).toScheme := hV.preimage _
  change FP (Y.hom ≫ v)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

section
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] (c : Cone D)

def refineModel {i j : I} (p : j ⟶ i) (Y : Over (D.obj i)) :
    (baseChange (c.π.app j)).obj ((baseChange (D.map p)).obj Y) ≅
      (baseChange (c.π.app i)).obj Y :=
  ((baseChangeComp (c.π.app j) (D.map p)).app Y).symm ≪≫
    eqToIso (by rw [c.w])

set_option backward.isDefEq.respectTransparency false in
theorem commonAffineModels {J : Type w} [Finite J] (X : J → Over c.pt)
    (h : ∀ x, ∃ (i : I) (Y : Over (D.obj i)), IsAffine Y.left ∧ FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ X x)) :
    ∃ (i : I) (Y : J → Over (D.obj i)), ∀ x, IsAffine (Y x).left ∧ FP (Y x).hom ∧
      Nonempty ((baseChange (c.π.app i)).obj (Y x) ≅ X x) := by
  classical
  choose i Y ha hp he using h
  cases nonempty_fintype J
  obtain ⟨j, f⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  replace f : ∀ x, j ⟶ i x := fun x ↦ (f (by simp)).some
  refine ⟨j, fun x ↦ (baseChange (D.map (f x))).obj (Y x), fun x ↦
    ⟨?_, fp_baseChange (hp x) _, ⟨refineModel D c (f x) (Y x) ≪≫ (he x).some⟩⟩⟩
  change IsAffine (pullback (Y x).hom (D.map (f x)))
  exact isAffine_of_isAffineHom (pullback.fst _ _)

variable [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)

include hc in
set_option backward.isDefEq.respectTransparency false in
theorem descendChartOfLE {X : Scheme.{u}} (f : X ⟶ c.pt) [LocallyOfFinitePresentation f]
    (U : X.Opens) (V : c.pt.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ f ⁻¹ᵁ V) :
    ∃ (i : I) (Y : Over (D.obj i)), IsAffine Y.left ∧ FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ Over.mk (U.ι ≫ f)) := by
  have : IsAffine (Over.mk (f.resLE V U h)).left := hU
  have : LocallyOfFinitePresentation (Over.mk (f.resLE V U h)).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (f.resLE V U h))
  obtain ⟨i, Y, hY, hp, ⟨e⟩⟩ := descendChart D c hc V hV (Over.mk (f.resLE V U h))
  exact ⟨i, Y, hY, hp, ⟨e ≪≫ Over.isoMk (Iso.refl _) (by simp)⟩⟩

include hc in
set_option backward.isDefEq.respectTransparency false in
theorem affineCoverModels [∀ i, CompactSpace (D.obj i)] {X : Scheme.{u}} (f : X ⟶ c.pt)
    [QuasiCompact f] [LocallyOfFinitePresentation f] :
    ∃ (J : Type u) (_ : Finite J) (U : J → X.Opens) (i : I) (Y : J → Over (D.obj i)),
      IsOpenCover U ∧ ∀ j, IsAffineOpen (U j) ∧ IsAffine (Y j).left ∧ FP (Y j).hom ∧
        Nonempty ((baseChange (c.π.app i)).obj (Y j) ≅ Over.mk ((U j).ι ≫ f)) := by
  classical
  have := Scheme.compactSpace_of_isLimit D c hc
  have := QuasiCompact.compactSpace_of_compactSpace f
  have h := X.isBasis_affineOpens.isOpenCover_mem_and_le
    (c.pt.isBasis_affineOpens.isOpenCover.comap f.base.hom)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun _ ↦ Opens.isOpen _) h.iSup_set_eq_univ.ge
  let U : s → X.Opens := fun j ↦ j.1.1.1
  have hU : IsOpenCover U := by
    simpa only [U, IsOpenCover, eq_top_iff, ← SetLike.coe_subset_coe, Opens.coe_top, Opens.iSup_mk,
      Opens.carrier_eq_coe, Opens.coe_mk, Set.iUnion_subtype] using hs
  obtain ⟨i, Y, hY⟩ := commonAffineModels D c (fun j : s ↦ Over.mk ((U j).ι ≫ f))
    (fun j ↦ descendChartOfLE D c hc f (U j) j.1.1.2.1 j.1.2.1 j.1.1.2.2 j.1.2.2)
  exact ⟨s, inferInstance, U, i, Y, hU, fun j ↦ ⟨j.1.2.1, hY j⟩⟩

end

section
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] (c : Cone D) (hc : IsLimit c)
  {i : I} {J : Type w} [Finite J]

include hc in
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously lift a finite list of quasi-compact opens on possibly
different base-changed objects. This accommodates the ordered overlaps. -/
theorem liftOpens (X : J → Over (D.obj i))
    (U : ∀ x, (stageCone D c (X x)).pt.Opens)
    (hU : ∀ x, IsCompact (U x : Set (stageCone D c (X x)).pt)) :
    ∃ (j : Over i) (V : ∀ x, ((stages D (X x)).obj j).Opens),
      ∀ x, IsCompact (V x : Set ((stages D (X x)).obj j)) ∧
        (stageCone D c (X x)).π.app j ⁻¹ᵁ V x = U x := by
  classical
  choose k W hW he using fun x ↦
    exists_preimage_eq _ _ (stageLimit D c (X x) hc) (U x) (hU x)
  cases nonempty_fintype J
  obtain ⟨j, f⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image k)
  replace f : ∀ x, j ⟶ k x := fun x ↦ (f (by simp)).some
  refine ⟨j, fun x ↦ (stages D (X x)).map (f x) ⁻¹ᵁ W x,
    fun x ↦ ⟨(Scheme.Hom.isCompact_preimage _ (hW x)), ?_⟩⟩
  rw [← Scheme.Hom.comp_preimage, Cone.w, he]

include hc in
theorem finiteRelativeEquality [∀ j, CompactSpace (D.obj j)]
    (X Y : J → Over (D.obj i)) [∀ x, QuasiCompact (X x).hom]
    [∀ x, LocallyOfFiniteType (Y x).hom]
    (a b : ∀ x, X x ⟶ Y x)
    (h : ∀ x, (baseChange (c.π.app i)).map (a x) = (baseChange (c.π.app i)).map (b x)) :
    ∃ (j : I) (p : j ⟶ i), ∀ x,
      (baseChange (D.map p)).map (a x) = (baseChange (D.map p)).map (b x) := by
  classical
  choose k f he using fun x ↦ relativeEquality D c (X x) hc (a x) (b x) (h x)
  obtain ⟨j, p, q, hq⟩ := IsCofiltered.wideCospan f
  refine ⟨j, p, fun x ↦ ?_⟩
  rw [← hq x, D.map_comp]
  let e := baseChangeComp (D.map (q x)) (D.map (f x))
  rw [← cancel_mono (e.hom.app (Y x)), e.hom.naturality, e.hom.naturality,
    Functor.comp_map, Functor.comp_map, he]

end

section
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  {i : I} (X Y : Over (D.obj i))

theorem stageSquare (j : Over i) : IsPullback ((stageCone D c X).π.app j)
    (structureMap X (c.π.app i)) (structureMap X (D.map j.hom)) (c.π.app j.left) := by
  apply IsPullback.of_right _ (by simp [structureMap, baseChange])
    (IsPullback.of_hasPullback X.hom (D.map j.hom))
  simp only [stageCone_π_app, pullback.lift_fst, c.w]
  exact IsPullback.of_hasPullback _ _

def stageIso (j : Over i) :
    (baseChange (c.π.app i)).obj X ≅
      (baseChange (c.π.app j.left)).obj ((baseChange (D.map j.hom)).obj X) :=
  Over.isoMk (stageSquare D c X j).isoPullback (stageSquare D c X j).isoPullback_hom_snd

lemma stageIso_projection (j : Over i) :
    (stageIso D c X j).hom.left ≫ projection ((baseChange (D.map j.hom)).obj X)
      (c.π.app j.left) = (stageCone D c X).π.app j :=
  (stageSquare D c X j).isoPullback_hom_fst

lemma stageMap_iff (j : Over i)
    (a : (baseChange (c.π.app i)).obj X ⟶ (baseChange (c.π.app i)).obj Y)
    (b : (baseChange (D.map j.hom)).obj X ⟶ (baseChange (D.map j.hom)).obj Y) :
    (stageIso D c X j).hom ≫ (baseChange (c.π.app j.left)).map b =
      a ≫ (stageIso D c Y j).hom ↔
    (stageCone D c X).π.app j ≫ b.left ≫ projection Y (D.map j.hom) =
        a.left ≫ projection Y (c.π.app i) := by
  have aux : (stageCone D c Y).π.app j ≫ projection Y (D.map j.hom) =
      projection Y (c.π.app i) := pullback.lift_fst _ _ _
  have h : ((baseChange (c.π.app j.left)).map b).left ≫
      projection ((baseChange (D.map j.hom)).obj Y) (c.π.app j.left) =
      projection ((baseChange (D.map j.hom)).obj X) (c.π.app j.left) ≫ b.left :=
    pullback.lift_fst _ _ _
  constructor
  · intro e
    have w := congrArg (fun f ↦ f.left ≫ projection ((baseChange (D.map j.hom)).obj Y)
      (c.π.app j.left) ≫ projection Y (D.map j.hom)) e
    simp only [Over.comp_left, Category.assoc, reassoc_of% h, reassoc_of% stageIso_projection,
      aux] at w
    exact w
  · intro e
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.comp_left, Category.assoc, h, reassoc_of% stageIso_projection, stageIso_projection]
      apply pullback.hom_ext
      · rw [Category.assoc, e, Category.assoc, aux]
      · have w := Over.w b
        change b.left ≫ pullback.snd _ _ = pullback.snd _ _ at w
        have t := Over.w a
        change a.left ≫ pullback.snd _ _ = pullback.snd _ _ at t
        simp only [Category.assoc, w, stageCone_π_app, pullback.lift_snd, reassoc_of% t]
    · exact (Over.w _).trans (Over.w _).symm
end

section
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  {i : I} {X Y : Over (D.obj i)}

theorem refineMap {j k : Over i} (p : k ⟶ j)
    (a : (baseChange (c.π.app i)).obj X ⟶ (baseChange (c.π.app i)).obj Y)
    (b : (baseChange (D.map j.hom)).obj X ⟶ (baseChange (D.map j.hom)).obj Y)
    (hb : (stageCone D c X).π.app j ≫ b.left ≫ projection Y (D.map j.hom) =
        a.left ≫ projection Y (c.π.app i)) :
    ∃ b' : (baseChange (D.map k.hom)).obj X ⟶ (baseChange (D.map k.hom)).obj Y,
      (stageIso D c X k).hom ≫ (baseChange (c.π.app k.left)).map b' =
        a ≫ (stageIso D c Y k).hom := by
  let g := (stages D X).map p ≫ b.left ≫ projection Y (D.map j.hom)
  have h : g ≫ Y.hom = pullback.snd X.hom (D.map k.hom) ≫ D.map k.hom := by
    have w := Over.w b
    change b.left ≫ pullback.snd _ _ = pullback.snd _ _ at w
    simp only [g, projection, Category.assoc, pullback.condition, reassoc_of% w,
      stages_map, pullback.lift_snd_assoc, ← D.map_comp, Over.w]
  refine ⟨Over.homMk (pullback.lift g _ h) (pullback.lift_snd _ _ _),
    (stageMap_iff D c X Y k a _).mpr ?_⟩
  change _ ≫ pullback.lift g _ h ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst]
  unfold g
  rw [← Category.assoc, Cone.w, hb]

variable [IsCofiltered I] [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)

include hc in
theorem finiteRelativeMaps {J : Type w} [Finite J] (X Y : J → Over (D.obj i))
    (hx : ∀ x, FP (X x).hom) (hy : ∀ x, FP (Y x).hom)
    (a : ∀ x, (baseChange (c.π.app i)).obj (X x) ⟶ (baseChange (c.π.app i)).obj (Y x)) :
    ∃ k : Over i, ∀ x, ∃ b : (baseChange (D.map k.hom)).obj (X x) ⟶
        (baseChange (D.map k.hom)).obj (Y x),
      (stageIso D c (X x) k).hom ≫ (baseChange (c.π.app k.left)).map b =
        a x ≫ (stageIso D c (Y x) k).hom := by
  classical
  have (x : J) := (hx x).1
  have (x : J) := (hx x).2.1
  have (x : J) := (hy x).2.2
  choose j b hb using fun x ↦ relativeMap D c (X x) hc (a x)
  cases nonempty_fintype J
  obtain ⟨k, f⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  exact ⟨k, fun x ↦ refineMap D c (j := j x) (k := k) (f (by simp)).some (a x) (b x) (hb x)⟩
end

section
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)
  {V : Type w} [Quiver.{w} V] [Finite V] [∀ x y : V, Finite (x ⟶ y)]

omit [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)] [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] in
lemma commonModels {J : Type w} [Finite J] (X : J → Over c.pt)
    (h : ∀ x, ∃ (i : I) (Y : Over (D.obj i)), FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ X x)) :
    ∃ (i : I) (Y : J → Over (D.obj i)), ∀ x, FP (Y x).hom ∧
      Nonempty ((baseChange (c.π.app i)).obj (Y x) ≅ X x) := by
  classical
  choose i Y hp he using h
  cases nonempty_fintype J
  obtain ⟨j, f⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  replace f : ∀ x, j ⟶ i x := fun x ↦ (f (by simp)).some
  exact ⟨j, fun x ↦ (baseChange (D.map (f x))).obj (Y x), fun x ↦
    ⟨fp_baseChange (hp x) _, ⟨refineModel D c (f x) (Y x) ≪≫ (he x).some⟩⟩⟩

include hc in
theorem descendGraph (X : Paths V ⥤ Over c.pt)
    (h : ∀ x, ∃ (i : I) (Y : Over (D.obj i)), FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ X.obj x)) :
    ∃ (i : I) (Y : Paths V ⥤ Over (D.obj i)), (∀ x, FP (Y.obj x).hom) ∧
      Nonempty (Y ⋙ baseChange (c.π.app i) ≅ X) := by
  classical
  have : Finite (Paths V) := inferInstanceAs (Finite V)
  obtain ⟨i, T, ht⟩ := commonModels D c X.obj h
  let e := fun v ↦ (ht v).2.some
  let E := Σ x y : V, (x ⟶ y)
  let s : E → Paths V := fun z ↦ (Paths.of V).obj z.1
  let t : E → Paths V := fun z ↦ (Paths.of V).obj z.2.1
  have : Finite E := by unfold E; infer_instance
  obtain ⟨k, hk⟩ := finiteRelativeMaps D c hc (fun z ↦ T (s z)) (fun z ↦ T (t z))
    (fun z ↦ (ht _).1) (fun z ↦ (ht _).1)
    (fun z ↦ (e (s z)).hom ≫ X.map ((Paths.of V).map z.2.2) ≫ (e (t z)).inv)
  choose b hb using hk
  let B : V ⥤q Over (D.obj k.left) :=
    { obj := fun x ↦ (baseChange (D.map k.hom)).obj (T ((Paths.of V).obj x))
      map := fun {x y} f ↦ b ⟨x, y, f⟩ }
  let d := fun v ↦ (stageIso D c (T v) k).symm ≪≫ e v
  refine ⟨k.left, Paths.lift B, fun v ↦ fp_baseChange (ht v).1 (D.map k.hom),
    ⟨NatIso.ofComponents d ?_⟩⟩
  have edge (x y : V) (f : x ⟶ y) :
      (baseChange (c.π.app k.left)).map (b ⟨x,y,f⟩) ≫ (d ((Paths.of V).obj y)).hom =
        (d ((Paths.of V).obj x)).hom ≫ X.map ((Paths.of V).map f) := by
    let z : E := ⟨x,y,f⟩
    apply (cancel_epi (stageIso D c (T (s z)) k).hom).mp
    rw [← Category.assoc, hb]
    simp [d, s, t, z]
  intro x y f
  induction f using Paths.induction with
  | id => simp
  | comp p q ih =>
    rw [Functor.map_comp, Category.assoc, Functor.map_comp X, ← Category.assoc _ (X.map p),
      ← ih, Category.assoc]
    congr 1
    change (baseChange _).map ((Paths.lift B).map (Quiver.Hom.toPath q)) ≫ _ = _
    rw [Paths.lift_toPath]
    exact edge _ _ q

omit [∀ j, QuasiSeparatedSpace (D.obj j)] in
include hc in
theorem descendRelations {i : I} {K : Type w} [Category.{w} K]
    (X : K ⥤ Over c.pt) (Y : K ⥤ Over (D.obj i))
    (hY : ∀ v, FP (Y.obj v).hom) (e : Y ⋙ baseChange (c.π.app i) ≅ X)
    {E : Type w} [Finite E] (s t : E → K) (p q : ∀ x, s x ⟶ t x)
    (he : ∀ x, X.map (p x) = X.map (q x)) :
    ∃ (j : I) (Z : K ⥤ Over (D.obj j)), (∀ v, FP (Z.obj v).hom) ∧
      (∀ x, Z.map (p x) = Z.map (q x)) ∧ Nonempty (Z ⋙ baseChange (c.π.app j) ≅ X) := by
  have (x : E) := (hY (s x)).1
  have (x : E) := (hY (t x)).2.2
  have eq (x : E) : (Y ⋙ baseChange (c.π.app i)).map (p x) =
      (Y ⋙ baseChange (c.π.app i)).map (q x) := by
    rw [← cancel_mono (e.hom.app (t x)), e.hom.naturality, e.hom.naturality, he]
  obtain ⟨j, a, ha⟩ := finiteRelativeEquality D c hc (fun x ↦ Y.obj (s x))
    (fun x ↦ Y.obj (t x)) (fun x ↦ Y.map (p x)) (fun x ↦ Y.map (q x)) eq
  refine ⟨j, Y ⋙ baseChange (D.map a), fun v ↦ fp_baseChange (hY v) _, ha, ⟨?_ ≪≫ e⟩⟩
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Y
    ((baseChangeComp (c.π.app j) (D.map a)).symm ≪≫ eqToIso (by rw [c.w]))

include hc in
theorem diagramsOfModels (X : Paths V ⥤ Over c.pt)
    (h : ∀ x, ∃ (i : I) (Y : Over (D.obj i)), FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ X.obj x))
    {E : Type w} [Finite E] (s t : E → Paths V) (p q : ∀ x, s x ⟶ t x)
    (he : ∀ x, X.map (p x) = X.map (q x)) :
    ∃ (j : I) (Z : Paths V ⥤ Over (D.obj j)), (∀ v, FP (Z.obj v).hom) ∧
      (∀ x, Z.map (p x) = Z.map (q x)) ∧ Nonempty (Z ⋙ baseChange (c.π.app j) ≅ X) := by
  obtain ⟨i, Y, hY, ⟨e⟩⟩ := descendGraph D c hc X h
  exact descendRelations D c hc X Y hY e s t p q he

end

theorem affineDiagrams {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ i, IsAffine (D.obj i)] (c : Cone D) (hc : IsLimit c)
    {V : Type w} [Quiver.{w} V] [Finite V] [∀ x y : V, Finite (x ⟶ y)]
    (X : Paths V ⥤ Over c.pt) [∀ v, IsAffine (X.obj v).left]
    [∀ v, LocallyOfFinitePresentation (X.obj v).hom]
    {E : Type w} [Finite E] (s t : E → Paths V) (p q : ∀ x, s x ⟶ t x)
    (he : ∀ x, X.map (p x) = X.map (q x)) :
    ∃ (j : I) (Z : Paths V ⥤ Over (D.obj j)), (∀ v, FP (Z.obj v).hom) ∧
      (∀ x, Z.map (p x) = Z.map (q x)) ∧ Nonempty (Z ⋙ baseChange (c.π.app j) ≅ X) := by
  apply diagramsOfModels D c hc X _ s t p q he
  intro v
  obtain ⟨i, Y, _, hY, e⟩ := affineObjects D c hc (X.obj v)
  exact ⟨i, Y, hY, e⟩

section
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  {i : I} {X Y : Over (D.obj i)}

@[reassoc]
lemma stageIso_natural (j : Over i) (a : X ⟶ Y) :
    (stageIso D c X j).hom ≫ (baseChange (c.π.app j.left)).map ((baseChange (D.map j.hom)).map a) =
      (baseChange (c.π.app i)).map a ≫ (stageIso D c Y j).hom := by
  apply (stageMap_iff D c X Y j _ _).mpr
  rw [map_projection, map_projection, ← Category.assoc]
  exact congrArg (· ≫ a.left) (pullback.lift_fst _ _ _)

variable [IsCofiltered I] [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)

include hc in
theorem eventualIso (hx : FP X.hom) (hy : FP Y.hom) (a : X ⟶ Y)
    [IsIso ((baseChange (c.π.app i)).map a)] :
    ∃ (k : I) (p : k ⟶ i), IsIso ((baseChange (D.map p)).map a) := by
  have := hx.2.2
  have := hy.1
  have := hy.2.1
  obtain ⟨j, b, hb⟩ := relativeMap D c Y hc (inv ((baseChange (c.π.app i)).map a))
  have w := (stageMap_iff D c Y X j _ b).mpr hb
  let a' := (baseChange (D.map j.hom)).map a
  let F := baseChange (c.π.app j.left)
  have e₁ : F.map (a' ≫ b) = F.map (𝟙 _) := by
    rw [← cancel_epi (stageIso D c X j).hom, F.map_comp, F.map_id,
      ← Category.assoc, stageIso_natural, Category.assoc, w, IsIso.hom_inv_id_assoc, Category.comp_id]
  have e₂ : F.map (b ≫ a') = F.map (𝟙 _) := by
    rw [← cancel_epi (stageIso D c Y j).hom, F.map_comp, F.map_id,
      ← Category.assoc, w, Category.assoc, stageIso_natural, IsIso.inv_hom_id_assoc, Category.comp_id]
  obtain ⟨h₁, _, h₂⟩ := fp_baseChange hx (D.map j.hom)
  obtain ⟨h₃, _, h₄⟩ := fp_baseChange hy (D.map j.hom)
  obtain ⟨l, f, hf⟩ := relativeEquality D c _ hc _ _ e₁
  obtain ⟨m, g, hg⟩ := relativeEquality D c _ hc _ _ e₂
  obtain ⟨k, u, v, huv⟩ := IsCofiltered.cospan f g
  have liftEq {A B : Over (D.obj j.left)} {r s : A ⟶ B} {n : I} (t : n ⟶ j.left)
      (q : k ⟶ n) (h : (baseChange (D.map t)).map r = (baseChange (D.map t)).map s) :
      (baseChange (D.map (q ≫ t))).map r = (baseChange (D.map (q ≫ t))).map s := by
    let e := baseChangeComp (D.map q) (D.map t)
    rw [D.map_comp, ← cancel_mono (e.hom.app B), e.hom.naturality, e.hom.naturality,
      Functor.comp_map, Functor.comp_map, h]
  have H := liftEq f u hf
  have K := liftEq g v hg
  rw [← huv] at K
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at H K
  have : IsIso ((baseChange (D.map (u ≫ f))).map a') :=
    ⟨⟨(baseChange (D.map (u ≫ f))).map b, H, K⟩⟩
  refine ⟨k, (u ≫ f) ≫ j.hom, ?_⟩
  rw [D.map_comp]
  let e := baseChangeComp (D.map (u ≫ f)) (D.map j.hom)
  rw [← NatIso.naturality_2 e a, Functor.comp_map]
  unfold a' at this
  infer_instance
end

section
set_option backward.isDefEq.respectTransparency false
variable {S T : Scheme.{u}} {X Y : Over S}

lemma mapSquare (p : T ⟶ S) (a : X ⟶ Y) :
    IsPullback ((baseChange p).map a).left (projection X p) (projection Y p) a.left := by
  apply IsPullback.of_right _ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback Y.hom p).flip
  rw [pullback.lift_snd, Over.w]
  exact (IsPullback.of_hasPullback _ _).flip

lemma mapOpen (p : T ⟶ S) (a : X ⟶ Y) [IsOpenImmersion a.left] :
    IsOpenImmersion ((baseChange p).map a).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (mapSquare p a).flip inferInstance

lemma mapRange (p : T ⟶ S) (a : X ⟶ Y) [IsOpenImmersion a.left] :
    letI := mapOpen p a
    ((baseChange p).map a).left.opensRange = projection Y p ⁻¹ᵁ a.left.opensRange := by
  have := mapOpen p a
  have h := (mapSquare p a).flip
  apply SetLike.ext'
  change Set.range _ = _
  have surj : Function.Surjective h.isoPullback.hom := h.isoPullback.hom.homeomorph.surjective
  rw [← h.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    surj.range_eq, Set.image_univ, IsOpenImmersion.range_pullbackSnd]

def openPart (Y : Over S) (U : Y.left.Opens) : Over S := Over.mk (U.ι ≫ Y.hom)

def openInclusion (Y : Over S) (U : Y.left.Opens) : openPart Y U ⟶ Y :=
  Over.homMk U.ι

instance (Y : Over S) (U : Y.left.Opens) : IsOpenImmersion (openInclusion Y U).left :=
  inferInstanceAs (IsOpenImmersion U.ι)

lemma fp_openPart [QuasiSeparatedSpace S] (hY : FP Y.hom)
    (U : Y.left.Opens) (hU : IsCompact (U : Set Y.left)) : FP (openPart Y U).hom := by
  obtain ⟨_, _, _⟩ := hY
  have := quasiSeparatedSpace_of_quasiSeparated Y.hom
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  change FP (U.ι ≫ Y.hom)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

lemma overIsoOfRange {Z : Over S} (a : X ⟶ Y) (b : Z ⟶ Y)
    [IsOpenImmersion a.left] [IsOpenImmersion b.left]
    (h : a.left.opensRange = b.left.opensRange) :
    ∃ e : X ≅ Z, e.hom ≫ b = a := by
  have he : Set.range a.left = Set.range b.left := congrArg SetLike.coe h
  let e := IsOpenImmersion.isoOfRangeEq _ _ he
  have w : e.hom ≫ b.left = a.left := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  exact ⟨Over.isoMk e (by rw [← Over.w b, ← Category.assoc, w, Over.w]),
    Over.OverMorphism.ext w⟩
end

section
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)
  {i : I} {X Y Z : Over (D.obj i)}

include hc in
lemma eventualFactorIso (hx : FP X.hom) (hy : FP Y.hom) (hz : FP Z.hom)
    (a : X ⟶ Y) (b : Z ⟶ Y)
    (e : (baseChange (c.π.app i)).obj X ≅ (baseChange (c.π.app i)).obj Z)
    (he : e.hom ≫ (baseChange (c.π.app i)).map b = (baseChange (c.π.app i)).map a) :
    ∃ (j : Over i) (u : (baseChange (D.map j.hom)).obj X ⟶ (baseChange (D.map j.hom)).obj Z),
      IsIso u ∧ u ≫ (baseChange (D.map j.hom)).map b = (baseChange (D.map j.hom)).map a := by
  have := hx.1
  have := hx.2.1
  have := hz.2.2
  obtain ⟨j, u, hu⟩ := relativeMap D c X hc e.hom
  have w := (stageMap_iff D c X Z j _ u).mpr hu
  have iso : IsIso ((baseChange (c.π.app j.left)).map u) := by
    rw [← (stageIso D c X j).inv_hom_id_assoc ((baseChange (c.π.app j.left)).map u), w]
    infer_instance
  have e' : (baseChange (c.π.app j.left)).map (u ≫ (baseChange (D.map j.hom)).map b) =
      (baseChange (c.π.app j.left)).map ((baseChange (D.map j.hom)).map a) := by
    rw [← cancel_epi (stageIso D c X j).hom, CategoryTheory.Functor.map_comp, ← Category.assoc, w,
      Category.assoc, stageIso_natural, ← Category.assoc, he, stageIso_natural]
  have hX := fp_baseChange hx (D.map j.hom)
  have hZ := fp_baseChange hz (D.map j.hom)
  have := hX.1
  have := (fp_baseChange hy (D.map j.hom)).2.2
  obtain ⟨l, p, hp⟩ := relativeEquality D c _ hc _ _ e'
  let F := baseChange (D.map p)
  have : IsIso ((baseChange (c.π.app l)).map (F.map u)) := by
    let t : baseChange (c.π.app j.left) ≅ F ⋙ baseChange (c.π.app l) :=
      eqToIso (by rw [c.w]) ≪≫ baseChangeComp (c.π.app l) (D.map p)
    change IsIso ((F ⋙ baseChange (c.π.app l)).map u)
    rw [← NatIso.naturality_2 t.symm u]
    infer_instance
  obtain ⟨k, q, hq⟩ := eventualIso D c hc (fp_baseChange hX (D.map p))
    (fp_baseChange hZ (D.map p)) (F.map u)
  let G := baseChange (D.map q)
  let t : baseChange (D.map (q ≫ p ≫ j.hom)) ≅ baseChange (D.map j.hom) ⋙ F ⋙ G :=
    eqToIso (by simp only [D.map_comp, Category.assoc]) ≪≫
      baseChangeComp (D.map q ≫ D.map p) (D.map j.hom) ≪≫
      Functor.isoWhiskerLeft _ (baseChangeComp _ _)
  refine ⟨Over.mk (q ≫ p ≫ j.hom), t.hom.app X ≫ G.map (F.map u) ≫ t.inv.app Z, ?_, ?_⟩
  · have : IsIso (G.map (F.map u)) := hq
    infer_instance
  · change _ ≫ (baseChange (D.map (q ≫ p ≫ j.hom))).map b =
      (baseChange (D.map (q ≫ p ≫ j.hom))).map a
    rw [Category.assoc, Category.assoc, ← t.inv.naturality, ← Category.assoc (G.map _),
      Functor.comp_map, Functor.comp_map, ← G.map_comp, ← F.map_comp]
    unfold F
    rw [hp]
    exact NatIso.naturality_2 t a
end

section
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)
  {i : I} {X Y : Over (D.obj i)}

lemma openOfIsoSquare {S : Scheme.{u}} {A B C E : Over S} (a : A ⟶ B) (b : C ⟶ E)
    (e : A ≅ C) (f : B ≅ E) (h : e.hom ≫ b = a ≫ f.hom) [IsOpenImmersion a.left] :
    IsOpenImmersion b.left := by
  rw [← e.inv_hom_id_assoc b, h, Over.comp_left, Over.comp_left]
  infer_instance

include hc in
theorem eventualOpen (hx : FP X.hom) (hy : FP Y.hom) (a : X ⟶ Y)
    [IsOpenImmersion ((baseChange (c.π.app i)).map a).left] :
    ∃ (k : I) (p : k ⟶ i), IsOpenImmersion ((baseChange (D.map p)).map a).left := by
  have := Scheme.compactSpace_of_isLimit D c hc
  have := (fp_baseChange hx (c.π.app i)).1
  have : CompactSpace (((Functor.const I).obj c.pt).obj i) := inferInstanceAs (CompactSpace c.pt)
  have hcomp := QuasiCompact.compactSpace_of_compactSpace ((baseChange (c.π.app i)).obj X).hom
  let U : (stageCone D c Y).pt.Opens := ((baseChange (c.π.app i)).map a).left.opensRange
  have hu : IsCompact (U : Set (stageCone D c Y).pt) :=
    isCompact_range ((baseChange (c.π.app i)).map a).left.continuous
  obtain ⟨j, V, hv, he⟩ := exists_preimage_eq _ _ (stageLimit D c Y hc) U hu
  let A := (baseChange (D.map j.hom)).obj X
  let B := (baseChange (D.map j.hom)).obj Y
  let b := openInclusion B V
  let a' := (baseChange (D.map j.hom)).map a
  let F := baseChange (c.π.app j.left)
  have ha : IsOpenImmersion (F.map a').left := openOfIsoSquare _ _ _ _ (stageIso_natural D c j a)
  have hb : IsOpenImmersion (F.map b).left := mapOpen _ _
  have hr : (F.map a').left.opensRange = (F.map b).left.opensRange := by
    have hj := congrArg Over.Hom.left (stageIso_natural D c j a)
    simp only [Over.comp_left] at hj
    apply SetLike.ext'
    change Set.range _ = Set.range _
    have surj : Function.Surjective (stageIso D c Y j).hom.left :=
      (stageIso D c Y j).hom.left.homeomorph.surjective
    apply Set.preimage_injective.mpr surj
    change SetLike.coe ((stageIso D c Y j).hom.left ⁻¹ᵁ (F.map a').left.opensRange) =
      SetLike.coe ((stageIso D c Y j).hom.left ⁻¹ᵁ (F.map b).left.opensRange)
    rw [mapRange (c.π.app j.left) b, ← Scheme.Hom.comp_preimage, stageIso_projection]
    change _ = SetLike.coe ((stageCone D c Y).π.app j ⁻¹ᵁ V.ι.opensRange)
    rw [Scheme.Opens.opensRange_ι, he]
    ext y
    change (stageIso D c Y j).hom.left y ∈ Set.range (F.map a').left ↔
      y ∈ Set.range ((baseChange (c.π.app i)).map a).left
    constructor
    · rintro ⟨x, hx'⟩
      obtain ⟨z, rfl⟩ := (stageIso D c X j).hom.left.homeomorph.surjective x
      refine ⟨z, (stageIso D c Y j).hom.left.homeomorph.injective ?_⟩
      exact (congrArg (fun f ↦ f z) hj.symm).trans hx'
    · rintro ⟨z, rfl⟩
      exact ⟨(stageIso D c X j).hom.left z, congrArg (fun f ↦ f z) hj⟩
  obtain ⟨e, we⟩ := overIsoOfRange (F.map a') (F.map b) hr
  have hB := fp_baseChange hy (D.map j.hom)
  obtain ⟨k, u, hu, wu⟩ := eventualFactorIso D c hc (fp_baseChange hx (D.map j.hom))
    hB (fp_openPart hB _ hv) a' b e we
  have hb' := mapOpen (D.map k.hom) b
  have ha' : IsOpenImmersion ((baseChange (D.map k.hom)).map a').left := by
    rw [← wu, Over.comp_left]
    infer_instance
  refine ⟨k.left, k.hom ≫ j.hom, ?_⟩
  rw [D.map_comp]
  let t := baseChangeComp (D.map k.hom) (D.map j.hom)
  have : IsOpenImmersion ((baseChange (D.map j.hom) ⋙ baseChange (D.map k.hom)).map a).left := ha'
  exact openOfIsoSquare _ _ (t.symm.app X) (t.symm.app Y) (t.inv.naturality a).symm
end

section
set_option backward.isDefEq.respectTransparency false
variable {W A B : Scheme.{u}} (f : W ⟶ A) (g : W ⟶ B)
  [IsOpenImmersion f] [IsOpenImmersion g]

instance openInl : IsOpenImmersion (pushout.inl f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left))

instance openInr : IsOpenImmersion (pushout.inr f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.right))

lemma pushoutCover (x : pushout (C := Scheme) f g) :
    x ∈ Set.range (pushout.inl f g) ∨ x ∈ Set.range (pushout.inr f g) := by
  obtain ⟨k,y,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) x
  rcases k with _ | (_ | _)
  · exact Or.inl ⟨f y, congrArg (fun a ↦ a y) (colimit.w (span f g) WalkingSpan.Hom.fst)⟩
  · exact Or.inl ⟨y,rfl⟩
  · exact Or.inr ⟨y,rfl⟩

lemma pushoutOverlap :
    IsPullback f g (pushout.inl f g) (pushout.inr f g) := by
  apply IsOpenImmersion.isPullback _ _ _ _ pushout.condition.symm
  ext y
  change pushout.inr f g y ∈ Set.range (pushout.inl f g) ↔ y ∈ Set.range g
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨k,l,r,z,_,hz⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)
      (i := WalkingSpan.left) (j := WalkingSpan.right) (xi := x) (xj := y)).mp h
    cases l <;> cases r
    exact ⟨z,hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨f z, congrArg (fun a ↦ a z) (pushout.condition (f := f) (g := g))⟩

end

section
set_option backward.isDefEq.respectTransparency false

lemma qcPullback {W A B X : Scheme.{u}} {f : W ⟶ A} {g : W ⟶ B}
    {a : A ⟶ X} {b : B ⟶ X} (h : IsPullback f g a b) [QuasiCompact g] :
    QuasiCompact (pullback.snd a b) := by
  rw [← h.isoPullback_inv_snd]
  infer_instance

lemma qcPullbackFactor {A B X : Scheme.{u}} (a : A ⟶ X) [Mono a] (b : B ⟶ X)
    (p : B ⟶ A) (h : p ≫ a = b) : QuasiCompact (pullback.snd a b) :=
  qcPullback (IsPullback.of_horiz_isIso_mono
    (show CommSq (𝟙 B) p b a from ⟨by simp [h]⟩)).flip

lemma retroRange {A X : Scheme.{u}} (a : A ⟶ X) [QuasiCompact a] :
    IsRetrocompact (Set.range a) := by
  intro U hc ho
  rw [Set.inter_comm, ← Set.image_preimage_eq_inter_range]
  exact (QuasiCompact.isCompact_preimage _ ho hc).image a.continuous

variable {W A B : Scheme.{u}} (f : W ⟶ A) (g : W ⟶ B)
  [IsOpenImmersion f] [IsOpenImmersion g]

lemma qcInl [QuasiCompact g] : QuasiCompact (pushout.inl f g) := by
  apply IsZariskiLocalAtTarget.of_openCover (Scheme.IsLocallyDirected.openCover (span f g))
  rintro (_ | (_ | _))
  · exact qcPullbackFactor _ _ f (colimit.w (span f g) WalkingSpan.Hom.fst)
  · exact qcPullbackFactor _ _ (𝟙 A) (Category.id_comp _)
  · exact qcPullback (pushoutOverlap f g)

lemma qcInr [QuasiCompact f] : QuasiCompact (pushout.inr f g) := by
  apply IsZariskiLocalAtTarget.of_openCover (Scheme.IsLocallyDirected.openCover (span f g))
  rintro (_ | (_ | _))
  · exact qcPullbackFactor _ _ g (colimit.w (span f g) WalkingSpan.Hom.snd)
  · exact qcPullback (pushoutOverlap f g).flip
  · exact qcPullbackFactor _ _ (𝟙 B) (Category.id_comp _)

lemma pushoutQS [QuasiCompact f] [QuasiCompact g]
    [QuasiSeparatedSpace A] [QuasiSeparatedSpace B] :
    QuasiSeparatedSpace (pushout (C := Scheme) f g) := by
  let U : Bool → (pushout f g).Opens := fun i ↦
    if i then (pushout.inl f g).opensRange else (pushout.inr f g).opensRange
  have h : IsOpenCover U := by
    apply top_le_iff.mp
    intro x _
    rcases pushoutCover f g x with hx | hx
    · exact Opens.mem_iSup.mpr ⟨true, hx⟩
    · exact Opens.mem_iSup.mpr ⟨false, hx⟩
  have := qcInl f g
  have := qcInr f g
  apply QuasiSeparatedSpace.of_isOpenCover h
  · rintro (_ | _)
    · exact retroRange (pushout.inr f g)
    · exact retroRange (pushout.inl f g)
  · have aux {C T : Scheme.{u}} [QuasiSeparatedSpace C] (i : C ⟶ T) [IsOpenImmersion i] :
        IsQuasiSeparated (Set.range i) := by
      rw [← Set.image_univ]
      exact (IsQuasiSeparated.of_quasiSeparatedSpace _).image_of_isEmbedding i.isOpenEmbedding.isEmbedding
    rintro (_ | _)
    · exact aux (pushout.inr f g)
    · exact aux (pushout.inl f g)
end

section
set_option backward.isDefEq.respectTransparency false
variable {W A B X : Scheme.{u}} {f : W ⟶ A} {g : W ⟶ B} {a : A ⟶ X} {b : B ⟶ X}
    [IsOpenImmersion a] [IsOpenImmersion b]

def pairCover (h : ∀ x : X, x ∈ Set.range a ∨ x ∈ Set.range b) : X.OpenCover where
  I₀ := Bool
  X x := Bool.rec A B x
  f x := Bool.rec a b x
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · exact (h x).elim (fun y ↦ ⟨false,y⟩) (fun y ↦ ⟨true,y⟩)
    · rintro (_ | _) <;> assumption

lemma openPushout (sq : IsPullback f g a b)
    (h : ∀ x : X, x ∈ Set.range a ∨ x ∈ Set.range b) :
    IsPushout f g a b := by
  let U := pairCover h
  have aux {T : Scheme.{u}} (l : A ⟶ T) (r : B ⟶ T) (w : f ≫ l = g ≫ r) :
      ∃ d : X ⟶ T, a ≫ d = l ∧ b ≫ d = r := by
    let t : ∀ i : U.I₀, U.X i ⟶ T := fun i ↦ Bool.rec l r i
    have e : pullback.fst a b ≫ l = pullback.snd a b ≫ r := by
      rw [← cancel_epi sq.isoPullback.hom, sq.isoPullback_hom_fst_assoc,
        sq.isoPullback_hom_snd_assoc, w]
    have e' : pullback.fst b a ≫ r = pullback.snd b a ≫ l := by
      rw [← cancel_epi sq.flip.isoPullback.hom, sq.flip.isoPullback_hom_fst_assoc,
        sq.flip.isoPullback_hom_snd_assoc, w]
    have he : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ t i = pullback.snd _ _ ≫ t j := by
      rintro (_ | _) (_ | _)
      · exact congrArg (· ≫ l) ((cancel_mono a).mp (pullback.condition (f := a) (g := a)))
      · exact e
      · exact e'
      · exact congrArg (· ≫ r) ((cancel_mono b).mp (pullback.condition (f := b) (g := b)))
    exact ⟨U.glueMorphisms t he, U.ι_glueMorphisms t he false, U.ι_glueMorphisms t he true⟩
  refine ⟨⟨sq.w⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ (aux s.inl s.inr s.condition).choose)
    (fun s ↦ (aux s.inl s.inr s.condition).choose_spec.1)
    (fun s ↦ (aux s.inl s.inr s.condition).choose_spec.2) ?_⟩⟩
  intro s m hl hr
  apply U.hom_ext
  rintro (_ | _)
  · exact hl.trans (aux s.inl s.inr s.condition).choose_spec.1.symm
  · exact hr.trans (aux s.inl s.inr s.condition).choose_spec.2.symm
end

section
set_option backward.isDefEq.respectTransparency false
variable {S T : Scheme.{u}} {W A B P : Over S}

lemma mapPullback (p : T ⟶ S) {f : W ⟶ A} {g : W ⟶ B} {a : A ⟶ P} {b : B ⟶ P}
    (h : IsPullback f.left g.left a.left b.left) :
    IsPullback ((baseChange p).map f).left ((baseChange p).map g).left
      ((baseChange p).map a).left ((baseChange p).map b).left := by
  have eq : f ≫ a = g ≫ b := Over.OverMorphism.ext h.w
  have he := congrArg Over.Hom.left (congrArg (baseChange p).map eq)
  simp only [CategoryTheory.Functor.map_comp, Over.comp_left] at he
  apply IsPullback.of_bot _ he (mapSquare p b)
  rw [(mapSquare p g).w, (mapSquare p a).w]
  exact (mapSquare p f).paste_vert h

lemma mapOpenPushout (p : T ⟶ S) {f : W ⟶ A} {g : W ⟶ B} {a : A ⟶ P} {b : B ⟶ P}
    [IsOpenImmersion a.left] [IsOpenImmersion b.left]
    (h : IsPullback f.left g.left a.left b.left)
    (hc : ∀ x : P.left, x ∈ Set.range a.left ∨ x ∈ Set.range b.left) :
    IsPushout ((baseChange p).map f).left ((baseChange p).map g).left
      ((baseChange p).map a).left ((baseChange p).map b).left := by
  have := mapOpen p a
  have := mapOpen p b
  apply openPushout (mapPullback p h)
  intro x
  change x ∈ ((baseChange p).map a).left.opensRange ∨ x ∈ ((baseChange p).map b).left.opensRange
  rw [mapRange, mapRange]
  exact hc (projection P p x)

theorem glueStage [CompactSpace S] [QuasiSeparatedSpace S]
    (f : W ⟶ A) (g : W ⟶ B) [IsOpenImmersion f.left] [IsOpenImmersion g.left]
    (hw : FP W.hom) (ha : FP A.hom) (hb : FP B.hom) (p : T ⟶ S) :
    ∃ (P : Over S) (_ : FP P.hom) (a : A ⟶ P) (b : B ⟶ P),
      IsPushout ((baseChange p).map f).left ((baseChange p).map g).left
        ((baseChange p).map a).left ((baseChange p).map b).left := by
  let d := pushout.desc A.hom B.hom ((Over.w f).trans (Over.w g).symm)
  have hl : pushout.inl f.left g.left ≫ d = A.hom := pushout.inl_desc _ _ _
  have hr : pushout.inr f.left g.left ≫ d = B.hom := pushout.inr_desc _ _ _
  let Q := Over.mk d
  let a : A ⟶ Q := Over.homMk _ hl
  let b : B ⟶ Q := Over.homMk _ hr
  have : IsOpenImmersion a.left := openInl _ _
  have : IsOpenImmersion b.left := openInr _ _
  refine ⟨Q, ?_, a, b, mapOpenPushout p (pushoutOverlap f.left g.left) (pushoutCover _ _)⟩
  obtain ⟨_, _, _⟩ := ha
  obtain ⟨_, _, _⟩ := hb
  have := hw.1
  have := QuasiCompact.compactSpace_of_compactSpace W.hom
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  have := QuasiCompact.compactSpace_of_compactSpace B.hom
  have := quasiSeparatedSpace_of_quasiSeparated A.hom
  have := quasiSeparatedSpace_of_quasiSeparated B.hom
  have := pushoutQS f.left g.left
  have : CompactSpace (pushout (C := Scheme) f.left g.left) := by
    constructor
    exact ((isCompact_range (pushout.inl f.left g.left).continuous).union
      (isCompact_range (pushout.inr f.left g.left).continuous)).of_isClosed_subset
      isClosed_univ (fun x _ ↦ pushoutCover _ _ x)
  change FP d
  refine ⟨inferInstance, inferInstance, ?_⟩
  apply IsZariskiLocalAtSource.of_openCover (pairCover (pushoutCover f.left g.left))
  rintro (_ | _)
  · change LocallyOfFinitePresentation (pushout.inl _ _ ≫ d)
    rw [hl]; infer_instance
  · change LocallyOfFinitePresentation (pushout.inr _ _ ≫ d)
    rw [hr]; infer_instance
end

section
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)

def HasModel (X : Over c.pt) : Prop :=
  ∃ (i : I) (Y : Over (D.obj i)), FP Y.hom ∧ Nonempty ((baseChange (c.π.app i)).obj Y ≅ X)

variable [IsCofiltered I] [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)

omit [∀ j, CompactSpace (D.obj j)] in
include hc in
theorem modelOpen {W X : Over c.pt} (hX : HasModel D c X)
    (a : W ⟶ X) [IsOpenImmersion a.left] [CompactSpace W.left] : HasModel D c W := by
  obtain ⟨i, Y, hy, ⟨e⟩⟩ := hX
  let b := a ≫ e.inv
  have : IsOpenImmersion b.left := by simp only [b, Over.comp_left]; infer_instance
  let U : (stageCone D c Y).pt.Opens := b.left.opensRange
  have hU : IsCompact (U : Set (stageCone D c Y).pt) := isCompact_range b.left.continuous
  obtain ⟨j,V,hv,he⟩ := exists_preimage_eq _ _ (stageLimit D c Y hc) U hU
  let B := (baseChange (D.map j.hom)).obj Y
  let f := openInclusion B V
  let p := c.π.app j.left
  let g := b ≫ (stageIso D c Y j).hom
  have : IsOpenImmersion g.left := by simp only [g, Over.comp_left]; infer_instance
  have := mapOpen p f
  have h : g.left.opensRange = ((baseChange p).map f).left.opensRange := by
    have surj : Function.Surjective (stageIso D c Y j).hom.left :=
      (stageIso D c Y j).hom.left.homeomorph.surjective
    apply SetLike.ext'
    apply Set.preimage_injective.mpr surj
    change SetLike.coe ((stageIso D c Y j).hom.left ⁻¹ᵁ g.left.opensRange) =
      SetLike.coe ((stageIso D c Y j).hom.left ⁻¹ᵁ ((baseChange p).map f).left.opensRange)
    rw [mapRange p f, ← Scheme.Hom.comp_preimage, stageIso_projection]
    change _ = SetLike.coe ((stageCone D c Y).π.app j ⁻¹ᵁ V.ι.opensRange)
    rw [Scheme.Opens.opensRange_ι, he]
    change (stageIso D c Y j).hom.left ⁻¹' Set.range (b.left ≫ (stageIso D c Y j).hom.left) =
      Set.range b.left
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact Set.preimage_image_eq _ (stageIso D c Y j).hom.left.homeomorph.injective
  obtain ⟨d,_⟩ := overIsoOfRange g _ h
  exact ⟨j.left, openPart B V, fp_openPart (fp_baseChange hy _) V hv, ⟨d.symm⟩⟩

include hc in
theorem eventualOpens {i : I} {J : Type w} [Finite J] {A : Over (D.obj i)}
    {B : J → Over (D.obj i)} (ha : FP A.hom) (hb : ∀ x, FP (B x).hom)
    (a : ∀ x, A ⟶ B x) (h : ∀ x, IsOpenImmersion ((baseChange (c.π.app i)).map (a x)).left) :
    ∃ (j : Over i), ∀ x, IsOpenImmersion ((baseChange (D.map j.hom)).map (a x)).left := by
  classical
  choose k p hp using fun x ↦ eventualOpen D c hc ha (hb x) (a x)
  obtain ⟨j, t, q, hq⟩ := IsCofiltered.wideCospan p
  refine ⟨Over.mk t, fun x ↦ ?_⟩
  change IsOpenImmersion ((baseChange (D.map t)).map (a x)).left
  rw [← hq x, D.map_comp]
  let e := baseChangeComp (D.map (q x)) (D.map (p x))
  have : IsOpenImmersion ((baseChange (D.map (p x)) ⋙ baseChange (D.map (q x))).map
      (a x)).left := mapOpen _ _
  exact openOfIsoSquare _ _ (e.symm.app _) (e.symm.app _) (e.inv.naturality (a x)).symm

include hc in
theorem descendOpenFamily {J : Type w} [Finite J] {W : Over c.pt} {A : J → Over c.pt}
    (hw : HasModel D c W) (ha : ∀ x, HasModel D c (A x))
    (f : ∀ x, W ⟶ A x) [∀ x, IsOpenImmersion (f x).left] :
    ∃ (i : I) (Z : Over (D.obj i)) (_ : FP Z.hom) (B : J → Over (D.obj i))
      (g : ∀ x, Z ⟶ B x) (e : (baseChange (c.π.app i)).obj Z ≅ W)
      (d : ∀ x, (baseChange (c.π.app i)).obj (B x) ≅ A x),
      ∀ x, FP (B x).hom ∧ IsOpenImmersion (g x).left ∧
        (baseChange (c.π.app i)).map (g x) ≫ (d x).hom = e.hom ≫ f x := by
  classical
  let T : Option J → Over c.pt := fun x ↦ x.elim W A
  have ht : ∀ x, HasModel D c (T x) := by
    rintro (_ | x)
    · exact hw
    · exact ha x
  obtain ⟨i,Y,hY⟩ := commonModels D c T ht
  let e := fun x ↦ (hY x).2.some
  obtain ⟨j,hj⟩ := finiteRelativeMaps D c hc (fun _ : J ↦ Y none) (fun x ↦ Y (some x))
    (fun _ ↦ (hY _).1) (fun _ ↦ (hY _).1)
    (fun x ↦ (e none).hom ≫ f x ≫ (e (some x)).inv)
  choose b hb using hj
  let F := baseChange (D.map j.hom)
  let d := fun x ↦ (stageIso D c (Y x) j).symm ≪≫ e x
  have w (x : J) : (baseChange (c.π.app j.left)).map (b x) ≫ (d (some x)).hom =
      (d none).hom ≫ f x := by
    rw [← cancel_epi (stageIso D c (Y none) j).hom, ← Category.assoc, hb]
    simp [d]
  have ho (x : J) : IsOpenImmersion ((baseChange (c.π.app j.left)).map (b x)).left :=
    openOfIsoSquare (f x) _ (d none).symm (d (some x)).symm (by
      rw [← cancel_epi (d none).hom, Iso.symm_hom, Iso.hom_inv_id_assoc, ← reassoc_of% w,
        Iso.symm_hom, Iso.hom_inv_id, Category.comp_id])
  have hy (x) : FP (F.obj (Y x)).hom := fp_baseChange (hY x).1 _
  obtain ⟨k,hk⟩ := eventualOpens D c hc (hy none) (fun x ↦ hy (some x)) b ho
  let G := baseChange (D.map k.hom)
  let u := fun x ↦ (stageIso D c (F.obj (Y x)) k).symm ≪≫ d x
  refine ⟨k.left, G.obj (F.obj (Y none)), fp_baseChange (hy none) _,
    fun x ↦ G.obj (F.obj (Y (some x))), fun x ↦ G.map (b x), u none,
    fun x ↦ u (some x), fun x ↦ ⟨fp_baseChange (hy _) _, hk x, ?_⟩⟩
  rw [← cancel_epi (stageIso D c (F.obj (Y none)) k).hom, ← Category.assoc, stageIso_natural]
  simp only [u, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, w]
end

section
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)

include hc in
theorem modelPushout {W A B X : Over c.pt} (ha : HasModel D c A) (hb : HasModel D c B)
    (f : W ⟶ A) (g : W ⟶ B) (a : A ⟶ X) (b : B ⟶ X)
    [IsOpenImmersion f.left] [IsOpenImmersion g.left] [CompactSpace W.left]
    (h : IsPushout f.left g.left a.left b.left) : HasModel D c X := by
  let Y : Bool → Over c.pt := fun x ↦ Bool.rec A B x
  let l : ∀ x, W ⟶ Y x := fun x ↦ Bool.rec f g x
  have hY : ∀ x, HasModel D c (Y x) := by rintro (_ | _); exact ha; exact hb
  have hol : ∀ x, IsOpenImmersion (l x).left := by rintro (_ | _) <;> assumption
  obtain ⟨i,Z,hz,T,m,e,d,hm⟩ := @descendOpenFamily I _ D c _ _ _ _ hc Bool _ W Y (modelOpen D c hc ha f) hY l hol
  have (x : Bool) := (hm x).2.1
  obtain ⟨P,hp,r,s,hs⟩ := glueStage (m false) (m true) hz (hm false).1 (hm true).1 (c.π.app i)
  let F := baseChange (c.π.app i)
  let L := Over.forget c.pt
  have ht : IsPushout (F.map (m false)).left (F.map (m true)).left
      ((d false).hom ≫ a).left ((d true).hom ≫ b).left := by
    refine h.of_iso' (L.mapIso e) (L.mapIso (d false)) (L.mapIso (d true)) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact congrArg Over.Hom.left (hm false).2.2.symm
    · exact congrArg Over.Hom.left (hm true).2.2.symm
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
  refine ⟨i, P, hp, ⟨Over.isoMk (hs.isoIsPushout _ _ ht) ?_⟩⟩
  apply hs.hom_ext
  · rw [hs.inl_isoIsPushout_hom_assoc, Over.w, Over.w]
  · rw [hs.inr_isoIsPushout_hom_assoc, Over.w, Over.w]

def inclusion {S : Scheme.{u}} (X : Over S) {U V : X.left.Opens} (h : U ≤ V) :
    openPart X U ⟶ openPart X V :=
  Over.homMk (X.left.homOfLE h) (by change _ ≫ V.ι ≫ X.hom = U.ι ≫ X.hom; simp)

instance {S : Scheme.{u}} (X : Over S) {U V : X.left.Opens} (h : U ≤ V) :
    IsOpenImmersion (inclusion X h).left :=
  inferInstanceAs (IsOpenImmersion (X.left.homOfLE h))

include hc in
lemma modelSup (X : Over c.pt) [QuasiSeparatedSpace X.left] (U V : X.left.Opens)
    (hu : IsCompact (U : Set X.left)) (hv : IsCompact (V : Set X.left))
    (ha : HasModel D c (openPart X U)) (hb : HasModel D c (openPart X V)) :
    HasModel D c (openPart X (U ⊔ V)) := by
  have : CompactSpace (openPart X (U ⊓ V)).left := isCompact_iff_compactSpace.mp
    (QuasiSeparatedSpace.inter_isCompact _ _ U.isOpen hu V.isOpen hv)
  refine modelPushout D c hc ha hb (inclusion X inf_le_left) (inclusion X inf_le_right)
    (inclusion X le_sup_left) (inclusion X le_sup_right) ?_
  change IsPushout (X.left.homOfLE inf_le_left) (X.left.homOfLE inf_le_right) (X.left.homOfLE le_sup_left) (X.left.homOfLE le_sup_right)
  apply openPushout
  · apply IsOpenImmersion.isPullback
    · rw [← cancel_mono (U ⊔ V).ι]
      simp
    · simp only [Scheme.opensRange_homOfLE, ← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι,
        Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, inf_top_eq]
  · intro x
    change x ∈ (X.left.homOfLE (show U ≤ U ⊔ V from le_sup_left)).opensRange ∨
      x ∈ (X.left.homOfLE (show V ≤ U ⊔ V from le_sup_right)).opensRange
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
    exact x.2
end

set_option backward.isDefEq.respectTransparency false in
theorem objects : Specs.GeoVolumeTwo.Limits.objects.{u} := by
  intro I _ _ D _ _ _ c hc X hx
  classical
  obtain ⟨_,_,_⟩ := hx
  obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := I)
  have := isAffineHom_π_app D c hc i₀
  have : QuasiSeparatedSpace c.pt := quasiSeparatedSpace_of_quasiSeparated (c.π.app i₀)
  have := quasiSeparatedSpace_of_quasiSeparated X.hom
  obtain ⟨J, hJ, U, i, Y, hU, hy⟩ := affineCoverModels D c hc X.hom
  have hm (s : Finset J) : IsCompact ((s.sup U : X.left.Opens) : Set X.left) ∧
      HasModel D c (openPart X (s.sup U)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      refine ⟨isCompact_empty, ?_⟩
      obtain ⟨j,Z,_,hz,e⟩ := descendChartOfLE D c hc X.hom ⊥ ⊥ (isAffineOpen_bot _)
        (isAffineOpen_bot _) bot_le
      exact ⟨j,Z,hz,e⟩
    | @insert x s _ ih =>
      rw [Finset.sup_insert]
      have hu := (hy x).1.isCompact
      exact ⟨hu.union ih.1, modelSup D c hc X _ _ hu ih.1
        ⟨i,Y x,(hy x).2.2.1,(hy x).2.2.2⟩ ih.2⟩
  cases nonempty_fintype J
  have ht := (hm Finset.univ).2
  have top : Finset.univ.sup U = ⊤ := by
    rw [Finset.sup_eq_iSup]
    simpa only [Finset.mem_univ, iSup_pos] using (show iSup U = ⊤ from hU)
  rw [top] at ht
  obtain ⟨j,Z,hz,⟨e⟩⟩ := ht
  exact ⟨j,Z,hz,⟨e ≪≫ Over.isoMk X.left.topIso (by rw [Scheme.topIso_hom]; rfl)⟩⟩

theorem diagrams : Specs.GeoVolumeTwo.Limits.diagrams.{u,w} := by
  intro I _ _ D _ _ _ c hc V _ _ _ X hx E _ s t p q he
  exact diagramsOfModels D c hc X (fun x ↦ objects D c hc _ (hx x)) s t p q he

section
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

lemma zeroGenerators {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] (h : Function.Surjective (algebraMap R A)) :
    ∃ m, Nonempty (Algebra.Presentation R A (Fin 0) (Fin m)) := by
  let v : Fin 0 → A := Fin.elim0
  have hv : Function.Surjective (aeval (R := R) v) := by
    intro a
    obtain ⟨r,rfl⟩ := h a
    exact ⟨C r, aeval_C _ _⟩
  obtain ⟨m,w,hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Algebra.FinitePresentation.ker_fg_of_mvPolynomial _ hv)
  exact ⟨m, ⟨{ __ := Algebra.Generators.ofSurjective v hv,
                relation := w,
                span_range_relation_eq_ker := hw }⟩⟩

lemma surjectiveOfZeroGenerators {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {m : ℕ} (P : Algebra.Presentation R A (Fin 0) (Fin m)) :
    Function.Surjective (algebraMap R A) := by
  intro x
  obtain ⟨p,rfl⟩ := P.aeval_val_surjective x
  obtain ⟨r,rfl⟩ := C_surjective (Fin 0) p
  exact ⟨r, (aeval_C _ _).symm⟩

theorem closedAffineModel {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ i, IsAffine (D.obj i)] (c : Cone D) (hc : IsLimit c)
    (X : Over c.pt) [IsClosedImmersion X.hom] [LocallyOfFinitePresentation X.hom] :
    ∃ (i : I) (Y : Over (D.obj i)), IsClosedImmersion Y.hom ∧ FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ X) := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  obtain ⟨ha,hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine X.hom
  let _alg : Algebra (Scheme.Γ.mapCocone c.op).pt Γ(X.left, ⊤) := X.hom.appTop.hom.toAlgebra
  have hfp : Algebra.FinitePresentation (Scheme.Γ.mapCocone c.op).pt Γ(X.left, ⊤) :=
    X.hom.finitePresentation_appTop
  obtain ⟨hr⟩ := nonempty_isColimit_Γ_mapCocone D c hc
  obtain ⟨m,⟨P⟩⟩ := zeroGenerators (R := (Scheme.Γ.mapCocone c.op).pt) (A := Γ(X.left, ⊤)) hs
  obtain ⟨j, B, _, _, ⟨Q⟩, ⟨e⟩⟩ := descendPresentation (D.op ⋙ Scheme.Γ)
    (Scheme.Γ.mapCocone c.op) hr Γ(X.left, ⊤) P
  let R := (D.op ⋙ Scheme.Γ).obj j
  let Y := affineObject R B
  have : IsClosedImmersion Y.hom :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (algebraMap R B))
      (surjectiveOfZeroGenerators Q)
  have := Q.finitePresentation_of_isFinite
  let p := (D.obj j.unop).isoSpec.hom
  let g : c.pt ⟶ D.obj j.unop := c.π.app j.unop
  let _alg' : Algebra R (Scheme.Γ.mapCocone c.op).pt := g.appTop.hom.toAlgebra
  refine ⟨j.unop, (baseChange p).obj Y, ?_, fp_baseChange (affineObject_fp R B) p, ?_⟩
  · exact inferInstanceAs (IsClosedImmersion (pullback.snd Y.hom p))
  · have w : c.pt.isoSpec.hom ≫ Spec.map g.appTop = g ≫ p :=
      Scheme.isoSpec_hom_naturality g
    refine ⟨((baseChangeComp g p).app Y).symm ≪≫ ?_⟩
    rw [← w]
    exact (baseChangeComp c.pt.isoSpec.hom (Spec.map g.appTop)).app Y ≪≫
      (baseChange c.pt.isoSpec.hom).mapIso
        (affineObjectIso R (Scheme.Γ.mapCocone c.op).pt B Γ(X.left, ⊤) e) ≪≫ isoOfAffineBase X
end

section
set_option backward.isDefEq.respectTransparency false
variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.RespectsIso]

omit [P.IsStableUnderBaseChange] in
lemma propertyIso {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y) (h : P Y.hom) : P X.hom := by
  rw [← Over.w e.hom, P.cancel_left_of_respectsIso]
  exact h

omit [P.RespectsIso] in
lemma propertyBase {S T : Scheme.{u}} {X : Over S} (p : T ⟶ S) (h : P X.hom) :
    P ((baseChange p).obj X).hom :=
  MorphismProperty.pullback_snd X.hom p h

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)

include hc in
lemma transferProperty {i : I} {X Y : Over (D.obj i)} (hx : FP X.hom) (hy : FP Y.hom)
    (e : (baseChange (c.π.app i)).obj X ≅ (baseChange (c.π.app i)).obj Y)
    (h : P Y.hom) :
    ∃ (j : I) (p : j ⟶ i), P ((baseChange (D.map p)).obj X).hom := by
  have := hx.1
  have := hx.2.1
  have := hy.2.2
  obtain ⟨j,b,hb⟩ := relativeMap D c X hc e.hom
  have w := (stageMap_iff D c X Y j _ b).mpr hb
  have : IsIso ((baseChange (c.π.app j.left)).map b) := by
    rw [← (stageIso D c X j).inv_hom_id_assoc ((baseChange (c.π.app j.left)).map b), w]
    infer_instance
  obtain ⟨k,p,hp⟩ := eventualIso D c hc (fp_baseChange hx _) (fp_baseChange hy _) b
  refine ⟨k,p ≫ j.hom,?_⟩
  rw [D.map_comp]
  exact propertyIso P ((baseChangeComp (D.map p) (D.map j.hom)).app X ≪≫
    asIso ((baseChange (D.map p)).map b)) (propertyBase P _ (propertyBase P _ h))

include hc in
lemma transferModel {S : Scheme.{u}} (X : Over S) (hx : FP X.hom)
    (t : D ⟶ (Functor.const I).obj S) (p : c.pt ⟶ S) (hp : ∀ i, c.π.app i ≫ t.app i = p)
    (h : ∃ (i : I) (Y : Over (D.obj i)), P Y.hom ∧ FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ (baseChange p).obj X)) :
    ∃ j, P ((baseChange (t.app j)).obj X).hom := by
  obtain ⟨i,Y,hY,hy,⟨e⟩⟩ := h
  have e' : (baseChange (c.π.app i)).obj ((baseChange (t.app i)).obj X) ≅
      (baseChange (c.π.app i)).obj Y :=
    ((baseChangeComp (c.π.app i) (t.app i)).app X).symm ≪≫ eqToIso (by rw [hp]) ≪≫ e.symm
  obtain ⟨j,a,ha⟩ := transferProperty P D c hc (fp_baseChange hx _) hy e' hY
  have ht : D.map a ≫ t.app i = t.app j := by simp
  refine ⟨j, ?_⟩
  rw [← ht]
  exact propertyIso P ((baseChangeComp (D.map a) (t.app i)).app X) ha
end

section
set_option backward.isDefEq.respectTransparency false

def AffineSpread (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ i, IsAffine (D.obj i)] (c : Cone D), IsLimit c →
    ∀ X : Over c.pt, P X.hom → FP X.hom →
      ∃ (i : I) (Y : Over (D.obj i)), P Y.hom ∧ FP Y.hom ∧
        Nonempty ((baseChange (c.π.app i)).obj Y ≅ X)

lemma closedSpread : AffineSpread.{u} @IsClosedImmersion := by
  intro I _ _ D _ c hc X h hx
  have := hx.2.2
  exact closedAffineModel D c hc X

variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.RespectsIso]

lemma propertyFurther {S T U : Scheme.{u}} {X : Over S} {p : T ⟶ S}
    (q : U ⟶ T) (h : P ((baseChange p).obj X).hom) :
    P ((baseChange (q ≫ p)).obj X).hom :=
  propertyIso P ((baseChangeComp q p).app X) (propertyBase P q h)

omit [P.IsStableUnderBaseChange] in
lemma propertyRestrict {S T : Scheme.{u}} {X : Over S} (p : T ⟶ S) (U : T.Opens)
    (h : P ((baseChange (U.ι ≫ p)).obj X).hom) :
    P (((baseChange p).obj X).hom ∣_ U) := by
  have ht := propertyIso P ((baseChangeComp U.ι p).app X).symm h
  rw [morphismRestrict, P.cancel_left_of_respectsIso]
  exact ht

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)
  {S : Scheme.{u}} (X : Over S) (hx : FP X.hom)
  (t : D ⟶ (Functor.const I).obj S) (p : c.pt ⟶ S) (hp : ∀ i, c.π.app i ≫ t.app i = p)

omit [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] in
include hc hx hp in
lemma propertyOverOpen (spread : AffineSpread P) (h : P ((baseChange p).obj X).hom)
    (i : I) (V : (D.obj i).Opens) (hv : IsAffineOpen V) :
    ∃ j : Over i, P ((baseChange ((D.map j.hom ⁻¹ᵁ V).ι ≫ t.app j.left)).obj X).hom := by
  let E := opensDiagram D i V
  let d := opensCone D c i V
  have (j : Over i) : IsAffine (E.obj j) := hv.preimage (D.map j.hom)
  let u : E ⟶ (Functor.const _).obj S :=
    { app := fun j ↦ (D.map j.hom ⁻¹ᵁ V).ι ≫ t.app j.left
      naturality := by intro j k a; simp [E] }
  let q := (c.π.app i ⁻¹ᵁ V).ι ≫ p
  have hq : ∀ j, d.π.app j ≫ u.app j = q := by
    intro j
    simp [d,u,q,hp]
  have hd := isLimitOpensCone D c hc i V
  exact transferModel P E d hd X hx u q hq
    (spread E d hd _ (propertyFurther P _ h) (fp_baseChange hx q))

omit [P.RespectsIso] in
include hc hx hp in
theorem propertyOverDiagram [IsZariskiLocalAtTarget P] (spread : AffineSpread P)
    (h : P ((baseChange p).obj X).hom) :
    ∃ i, P ((baseChange (t.app i)).obj X).hom := by
  classical
  have cover := c.pt.isBasis_affineOpens.isOpenCover
  obtain ⟨i, s, V, hv, hV⟩ := Scheme.exists_isOpenCover_and_isAffine D c hc _ cover
    (fun x ↦ x.2)
  choose j hj using fun x ↦ propertyOverOpen P D c hc X hx t p hp spread h i (V x) (hV x).1
  obtain ⟨k, f⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  replace f : ∀ x, k ⟶ j x := fun x ↦ (f (by simp)).some
  refine ⟨k.left, ?_⟩
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (fun x ↦ D.map k.hom ⁻¹ᵁ V x)
  · rw [← Scheme.Hom.preimage_iSup, show iSup V = ⊤ from hv]
    simp
  intro x
  apply propertyRestrict P
  have he := propertyFurther P ((opensDiagram D i (V x)).map (f x)) (hj x)
  have eq : (opensDiagram D i (V x)).map (f x) ≫ (D.map (j x).hom ⁻¹ᵁ V x).ι ≫ t.app (j x).left =
      (D.map k.hom ⁻¹ᵁ V x).ι ≫ t.app k.left := by
    rw [← Category.assoc, opensDiagram_map, Scheme.Hom.resLE_comp_ι, Category.assoc]
    simp
  rw [eq] at he
  exact he

end

section
set_option backward.isDefEq.respectTransparency false
variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P]

omit [P.IsStableUnderBaseChange] in
lemma mapPropertyIff {S T : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) (p : T ⟶ S) :
    P ((baseChange p).map f).left ↔
      P ((baseChange (projection Y p)).obj (Over.mk f.left)).hom := by
  have h := (mapSquare p f).flip
  change _ ↔ P (pullback.snd f.left (projection Y p))
  rw [← h.isoPullback_hom_snd, P.cancel_left_of_respectsIso]

theorem eventualProperty (spread : AffineSpread P)
    {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)
    {i : I} {X Y : Over (D.obj i)} (f : X ⟶ Y)
    (hy : FP Y.hom) (hf : FP f.left) (h : P ((baseChange (c.π.app i)).map f).left) :
    ∃ (k : I) (p : k ⟶ i), P ((baseChange (D.map p)).map f).left := by
  obtain ⟨_,_,_⟩ := hy
  let t : stages D Y ⟶ (Functor.const _).obj Y.left :=
    { app := fun j ↦ projection Y (D.map j.hom)
      naturality := by intros; simp [projection] }
  obtain ⟨j,hj⟩ := propertyOverDiagram P (stages D Y) (stageCone D c Y)
    (stageLimit D c Y hc) (Over.mk f.left) hf t (projection Y (c.π.app i))
    (fun _ ↦ pullback.lift_fst _ _ _) spread ((mapPropertyIff P f _).mp h)
  exact ⟨j.left,j.hom,(mapPropertyIff P f _).mpr hj⟩

end


section
open CommRingCat
set_option backward.isDefEq.respectTransparency false

lemma factorFG {J : Type u} [Category.{u} J] [IsFiltered J] (F : J ⥤ CommRingCat.{u})
    (r : Cocone F) (hr : IsColimit r) (R : Type u) [CommRing R] [Algebra (ULift.{u} ℤ) R]
    [Algebra.FiniteType (ULift.{u} ℤ) R] (f : of R ⟶ r.pt) :
    ∃ (i : J) (g : of R ⟶ F.obj i), f = g ≫ r.ι.app i := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  let t : (Functor.const J).obj (of (ULift.{u} ℤ)) ⟶ F :=
    { app := fun _ ↦ CommRingCat.isInitial.to _
      naturality := fun _ _ _ ↦ CommRingCat.isInitial.hom_ext _ _ }
  have hf : (ofHom (algebraMap (ULift.{u} ℤ) R)).hom.FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  obtain ⟨i,g,_,e⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    _ F t _ r hr hf f (fun _ ↦ CommRingCat.isInitial.hom_ext _ _)
  exact ⟨i,g,e⟩

def AffineSourceSpread (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ i, IsAffine (D.obj i)] (c : Cone D), IsLimit c →
    ∀ X : Over c.pt, IsAffine X.left → P X.hom → FP X.hom →
      ∃ (i : I) (Y : Over (D.obj i)), P Y.hom ∧ FP Y.hom ∧
        Nonempty ((baseChange (c.π.app i)).obj Y ≅ X)

open scoped TensorProduct

lemma affineSourceSpread_of_algebra (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (Q : {R S : Type u} → [CommRing R] → [CommRing S] → (R →+* S) → Prop)
    (app : ∀ {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y), P f → Q f.appTop.hom)
    (spec : ∀ {R S : CommRingCat.{u}} (f : R ⟶ S), Q f.hom → P (Spec.map f))
    (halg : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra (ULift.{u} ℤ) A],
      Q (algebraMap A B) →
      ∃ (R : Subalgebra (ULift.{u} ℤ) A) (T : Type u) (_ : CommRing T) (_ : Algebra R T),
        R.FG ∧ Q (algebraMap R T) ∧ Algebra.FinitePresentation R T ∧
          Nonempty (B ≃ₐ[A] A ⊗[R] T)) : AffineSourceSpread P := by
  intro I _ _ D _ c hc X hX h _
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  let r := Scheme.Γ.mapCocone c.op
  let A := r.pt
  let B := Γ(X.left, ⊤)
  let _alg : Algebra A B := X.hom.appTop.hom.toAlgebra
  let _z : Algebra (ULift.{u} ℤ) A := (CommRingCat.isInitial.to A).hom.toAlgebra
  obtain ⟨R,T,_,_,hR,hT,hfp,⟨e⟩⟩ := halg A B (app X.hom h)
  have : Algebra.FiniteType (ULift.{u} ℤ) R := ⟨R.fg_top.mpr hR⟩
  obtain ⟨hr⟩ := nonempty_isColimit_Γ_mapCocone D c hc
  obtain ⟨j,g,hg⟩ := factorFG (D.op ⋙ Scheme.Γ) r hr R (ofHom (algebraMap R A))
  let p := (D.obj j.unop).isoSpec.hom ≫ Spec.map g
  let Y := affineObject R T
  have hy : P Y.hom := spec _ hT
  refine ⟨j.unop, (baseChange p).obj Y, propertyBase P p hy,
    fp_baseChange (affineObject_fp R T) p, ?_⟩
  have w : c.pt.isoSpec.hom ≫ Spec.map (ofHom (algebraMap R A)) = c.π.app j.unop ≫ p := by
    rw [hg, Spec.map_comp]
    exact Scheme.isoSpec_hom_naturality_assoc (show c.pt ⟶ D.obj j.unop from c.π.app j.unop) _
  refine ⟨((baseChangeComp (c.π.app j.unop) p).app Y).symm ≪≫ ?_⟩
  rw [← w]
  exact (baseChangeComp c.pt.isoSpec.hom _).app Y ≪≫
    (baseChange c.pt.isoSpec.hom).mapIso (affineObjectIso R A T B e.symm) ≪≫ isoOfAffineBase X

lemma smoothAffineSpread : AffineSourceSpread.{u} @Smooth := by
  apply affineSourceSpread_of_algebra _ RingHom.Smooth
    (fun f h ↦ HasRingHomProperty.appTop _ f h)
    (fun _ h ↦ HasRingHomProperty.Spec_iff.mpr h)
  intro A B _ _ _ _ h
  have := RingHom.smooth_algebraMap.mp h
  obtain ⟨R,T,_,_,hR,hT,e⟩ := Algebra.Smooth.exists_subalgebra_fg (ULift.{u} ℤ) A B
  exact ⟨R,T,_,_,hR,RingHom.smooth_algebraMap.mpr hT,inferInstance,e⟩

lemma etaleAffineSpread : AffineSourceSpread.{u} @Etale := by
  apply affineSourceSpread_of_algebra _ RingHom.Etale
    (fun f h ↦ HasRingHomProperty.appTop _ f h)
    (fun _ h ↦ HasRingHomProperty.Spec_iff.mpr h)
  intro A B _ _ _ _ h
  have := RingHom.etale_algebraMap.mp h
  obtain ⟨R,T,_,_,hR,hT,e⟩ := Algebra.Etale.exists_subalgebra_fg (ULift.{u} ℤ) A B
  exact ⟨R,T,_,_,hR,RingHom.etale_algebraMap.mpr hT,inferInstance,e⟩
end

section
set_option backward.isDefEq.respectTransparency false
variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [IsZariskiLocalAtSource P]

omit [P.IsStableUnderBaseChange] in
lemma sourceChartIff {S T : Scheme.{u}} (Y : Over S) (p : T ⟶ S)
    (U : Y.left.OpenCover) (x : U.I₀) :
    P ((U.pullback₂ (projection Y p)).f x ≫ ((baseChange p).obj Y).hom) ↔
      P ((baseChange p).obj (Over.mk (U.f x ≫ Y.hom))).hom := by
  change P (pullback.snd (U.f x) (pullback.fst Y.hom p) ≫ pullback.snd Y.hom p) ↔
    P (pullback.snd (U.f x ≫ Y.hom) p)
  rw [← pullbackRightPullbackFstIso_hom_snd, P.cancel_left_of_respectsIso]

variable (spread : AffineSourceSpread P)
  {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ i, IsAffine (D.obj i)] (c : Cone D) (hc : IsLimit c)

include hc spread in
lemma sourceChartProperty {i : I} (Y : Over (D.obj i)) [IsAffine Y.left] (hy : FP Y.hom)
    (h : P ((baseChange (c.π.app i)).obj Y).hom) :
    ∃ j : Over i, P ((baseChange (D.map j.hom)).obj Y).hom := by
  let E := Over.forget i ⋙ D
  let d := c.whisker (Over.forget i)
  have hd : IsLimit d := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  have (j : Over i) : IsAffine (E.obj j) := inferInstanceAs (IsAffine (D.obj j.left))
  let t : E ⟶ (Functor.const _).obj (D.obj i) :=
    { app := fun j ↦ D.map j.hom
      naturality := by intro j k f; simp [E, ← D.map_comp] }
  have : IsAffineHom (c.π.app i) := isAffineHom_π_app D c hc i
  have ha : IsAffine ((baseChange (c.π.app i)).obj Y).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback Y.hom (c.π.app i)).flip this |> fun h ↦
      @isAffine_of_isAffineHom _ _ (pullback.fst Y.hom (c.π.app i)) h _
  exact transferModel P E d hd Y hy t (c.π.app i) (fun j ↦ c.w j.hom)
    (spread E d hd _ ha h (fp_baseChange hy _))

include hc spread in
lemma sourceProperty {i : I} (Y : Over (D.obj i)) (hy : FP Y.hom)
    (h : P ((baseChange (c.π.app i)).obj Y).hom) :
    ∃ j : Over i, P ((baseChange (D.map j.hom)).obj Y).hom := by
  classical
  obtain ⟨_, _, _⟩ := hy
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  let U := Y.left.affineCover.finiteSubcover
  have (x : U.I₀) : IsAffine (U.X x) := by simp only [U, Scheme.OpenCover.finiteSubcover_X]; infer_instance
  have aux (x : U.I₀) : ∃ j : Over i,
      P ((baseChange (D.map j.hom)).obj (Over.mk (U.f x ≫ Y.hom))).hom := by
    have : IsAffine (Over.mk (U.f x ≫ Y.hom)).left := inferInstanceAs (IsAffine (U.X x))
    apply sourceChartProperty P spread D c hc
    · change FP (U.f x ≫ Y.hom)
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    · exact (sourceChartIff P Y _ U x).mp (IsZariskiLocalAtSource.comp h _)
  choose j hj using aux
  obtain ⟨k, f⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  replace f : ∀ x, k ⟶ j x := fun x ↦ (f (by simp)).some
  refine ⟨k, ?_⟩
  apply IsZariskiLocalAtSource.of_openCover (U.pullback₂ (projection Y (D.map k.hom)))
  intro x
  apply (sourceChartIff P Y _ U x).mpr
  have he := propertyFurther P (D.map (f x).left) (hj x)
  rw [← D.map_comp, Over.w] at he
  exact he

include spread in
lemma spreadOfSource : AffineSpread P := by
  intro I _ _ D _ c hc X h hx
  obtain ⟨i,Y,hy,⟨e⟩⟩ := objects D c hc X hx
  obtain ⟨j,hj⟩ := sourceProperty P spread D c hc Y hy (propertyIso P e h)
  exact ⟨j.left,_,hj,fp_baseChange hy _,⟨refineModel D c j.hom Y ≪≫ e⟩⟩
end


namespace ProjectiveModel
open TensorProduct
variable {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra A B] {n : ℕ}
  (v : Fin n → B) (s : B →ₗ[A] (Fin n → A))
  (hs : ∀ b, ∑ i, s b i • v i = b)
  (R : Subalgebra K A)
  (hOne : ∀ i, s 1 i ∈ R)
  (hv : ∀ i j, s (v i) j ∈ R)
  (hm : ∀ i j k, s (v i * v j) k ∈ R)

include hs hm in
lemma mul_coordinates {b c : B} (hb : ∀ i, s b i ∈ R) (hc : ∀ i, s c i ∈ R)
    (k : Fin n) : s (b * c) k ∈ R := by
  rw [← hs b, ← hs c, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact R.sum_mem fun i _ ↦ R.sum_mem fun j _ ↦
    R.mul_mem (hc j) (R.mul_mem (hb i) (hm i j k))

variable [Algebra R B] (hc : ∀ r : R, algebraMap R B r = algebraMap A B r.val)

include hs hm hOne in
def model : Subalgebra R B where
  carrier b := ∀ i, s b i ∈ R
  mul_mem' := fun hb hc ↦ mul_coordinates v s hs R hm hb hc
  add_mem' := fun {x y} hx hy i ↦ by
    rw [map_add, Pi.add_apply]
    exact R.add_mem (hx i) (hy i)
  zero_mem' := by intro i; rw [map_zero, Pi.zero_apply]; exact R.zero_mem
  one_mem' := hOne
  algebraMap_mem' r i := by
    rw [hc, Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply,
      smul_eq_mul]
    exact R.mul_mem r.2 (hOne i)



lemma tensorEquiv {R' : Type u} [CommRing R'] [Algebra R' A] [Algebra R' B] (hc : ∀ r : R', algebraMap R' B r = algebraMap A B (algebraMap R' A r))
    (T : Subalgebra R' B) (u : Fin n → T) (l : T →ₗ[R'] (Fin n → R'))
    (hl : ∀ b, ∑ i, l b i • u i = b)
    (s : B →ₗ[A] (Fin n → A)) (hs : ∀ b, ∑ i, s b i • (u i).val = b)
    (h : ∀ (b : T) i, algebraMap R' A (l b i) = s b.val i) :
    Nonempty (B ≃ₐ[A] A ⊗[R'] T) := by
  have : IsScalarTower R' A B := IsScalarTower.of_algebraMap_eq hc
  let f : A ⊗[R'] T →ₐ[A] B := Algebra.TensorProduct.lift (Algebra.ofId A B) T.val
    (fun _ _ ↦ Commute.all _ _)
  have hf (a : A) (b : T) : f (a ⊗ₜ[R'] b) = a • b.val := by
    simp [f, Algebra.smul_def]
  let g : B →ₗ[A] A ⊗[R'] T :=
    (Fintype.linearCombination A (fun i ↦ (1 : A) ⊗ₜ[R'] u i)).comp s
  have hg (b : B) : g b = ∑ i, s b i ⊗ₜ[R'] u i := by
    simp [g, Fintype.linearCombination_apply, TensorProduct.smul_tmul']
  have hfg (b : B) : f (g b) = b := by
    rw [hg,map_sum]
    simp only [hf,hs]
  have hgf (z : A ⊗[R'] T) : g (f z) = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul a b =>
      rw [hf, hg]
      conv_rhs => rw [← hl b, TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Pi.smul_apply, smul_eq_mul, ← h, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_comm]
  exact ⟨(AlgEquiv.ofBijective f ⟨Function.LeftInverse.injective hgf,
    Function.RightInverse.surjective hfg⟩).symm⟩

set_option backward.isDefEq.respectTransparency false in
include hs hv hm hOne hc in
lemma modelProperties :
    let T := model v s hs R hOne hm hc
    Module.Finite R T ∧ Module.Projective R T ∧ Nonempty (B ≃ₐ[A] A ⊗[R] T) := by
  let T := model v s hs R hOne hm hc
  let u : Fin n → T := fun i ↦ ⟨v i, hv i⟩
  let l : T →ₗ[R] (Fin n → R) :=
    { toFun := fun b i ↦ ⟨s b.val i, b.property i⟩
      map_add' := by
        intro b c
        ext i
        change s (b.val + c.val) i = s b.val i + s c.val i
        rw [map_add, Pi.add_apply]
      map_smul' := by
        intro r b
        ext i
        rw [Algebra.smul_def]
        change s (algebraMap R B r * b.val) i = r.val * s b.val i
        rw [hc, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul] }
  have hl (b : T) : ∑ i, l b i • u i = b := by
    apply (show Function.Injective T.val from Subtype.val_injective)
    rw [map_sum]
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes, hc]
    simpa only [Algebra.smul_def] using! hs b.val
  let m := Fintype.linearCombination R u
  have hm : Function.Surjective m := fun b ↦ ⟨l b, hl b⟩
  exact ⟨Module.Finite.of_surjective m hm, (Module.Projective.iff_split_of_projective m hm).mpr
    ⟨l, LinearMap.ext hl⟩, tensorEquiv hc T u l hl s hs (fun _ _ ↦ rfl)⟩

theorem exists_model (K A B : Type u) [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra A B] [Module.Finite A B] [Module.Projective A B] :
    ∃ (R : Subalgebra K A) (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      R.FG ∧ Module.Finite R T ∧ Module.Projective R T ∧ Nonempty (B ≃ₐ[A] A ⊗[R] T) := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := A) (M := B)
  have surj : Function.Surjective (Fintype.linearCombination A v) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,hv]
  obtain ⟨s,hs⟩ := (Module.Projective.iff_split_of_projective _ surj).mp inferInstance
  have h (b : B) : ∑ i, s b i • v i = b := LinearMap.congr_fun hs b
  let C := Set.range (s 1) ∪ Set.range (fun ij : Fin n × Fin n ↦ s (v ij.1) ij.2) ∪
    Set.range (fun ijk : Fin n × Fin n × Fin n ↦ s (v ijk.1 * v ijk.2.1) ijk.2.2)
  let R := Algebra.adjoin K C
  have hR : R.FG := Subalgebra.fg_def.mpr
    ⟨C, ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _), rfl⟩
  have h1 (i) : s 1 i ∈ R := Algebra.subset_adjoin (Or.inl (Or.inl ⟨i,rfl⟩) : s 1 i ∈ C)
  have h2 (i j) : s (v i) j ∈ R :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(i,j),rfl⟩) : s (v i) j ∈ C)
  have h3 (i j k) : s (v i * v j) k ∈ R :=
    Algebra.subset_adjoin (Or.inr ⟨(i,j,k),rfl⟩ : s (v i * v j) k ∈ C)
  let _alg : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have hc (r : R) : algebraMap R B r = algebraMap A B r.val := rfl
  exact ⟨R, model v s h R h1 h3 hc, inferInstance, inferInstance, hR,
    modelProperties v s h R h1 h2 h3 hc⟩

end ProjectiveModel

abbrev finiteFreeProperty : MorphismProperty Scheme.{u} :=
  (@IsFinite : MorphismProperty Scheme.{u}) ⊓
    (@Flat : MorphismProperty Scheme.{u}) ⊓ (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u})

set_option backward.isDefEq.respectTransparency false
local instance : IsZariskiLocalAtTarget finiteFreeProperty.{u} := by unfold finiteFreeProperty; infer_instance
local instance : MorphismProperty.IsStableUnderBaseChange finiteFreeProperty.{u} := by unfold finiteFreeProperty; infer_instance

def finiteFreeRing {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  f.Finite ∧ f.Flat ∧ f.FinitePresentation

lemma finiteFreeSpread : AffineSpread.{u} finiteFreeProperty := by
  have aff : AffineSourceSpread.{u} finiteFreeProperty := by
    apply affineSourceSpread_of_algebra _ finiteFreeRing
    · intro X Y _ _ f h
      exact ⟨(h.1.1.finite_app ⊤ (isAffineOpen_top Y)),
        HasRingHomProperty.appTop @Flat f h.1.2, HasRingHomProperty.appTop @LocallyOfFinitePresentation f h.2⟩
    · intro R S f h
      exact ⟨⟨(IsFinite.SpecMap_iff _).mpr h.1, Flat.SpecMap_iff.mpr h.2.1⟩,
        (LocallyOfFinitePresentation.SpecMap_iff _).mpr h.2.2⟩
    intro A B _ _ _ _ h
    have := RingHom.finite_algebraMap.mp h.1
    have := RingHom.flat_algebraMap_iff.mp h.2.1
    have := (Module.FinitePresentation.iff_finitePresentation_of_finite A B).mpr
      (RingHom.finitePresentation_algebraMap.mp h.2.2)
    have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
    obtain ⟨R,T,_,_,hR,hfin,hproj,e⟩ := ProjectiveModel.exists_model (ULift.{u} ℤ) A B
    have hfp := (Module.FinitePresentation.iff_finitePresentation_of_finite R T).mp
      (Module.finitePresentation_of_projective R T)
    exact ⟨R,T,_,_,hR,⟨RingHom.finite_algebraMap.mpr hfin,
      RingHom.flat_algebraMap_iff.mpr Module.Flat.of_projective,
      RingHom.finitePresentation_algebraMap.mpr hfp⟩,hfp,e⟩
  intro I _ _ D _ c hc X h hx
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  have : IsFinite X.hom := h.1.1
  exact aff D c hc X (isAffine_of_isAffineHom X.hom) h hx


lemma stableOnRefinement (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.RespectsIso] {S T U : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) (p : T ⟶ S) (q : U ⟶ T) (h : P ((baseChange p).map f).left) :
    P ((baseChange (q ≫ p)).map f).left := by
  let e := baseChangeComp q p
  rw [← NatIso.naturality_2 e f, Over.comp_left, Over.comp_left,
    P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
  exact MorphismProperty.of_isPullback (P := P) (mapSquare q ((baseChange p).map f)).flip h

lemma eventualImplication (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P] (spread : AffineSpread P)
    {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)] (hc : IsLimit c)
    {i : I} {X Y : Over (D.obj i)} (f : X ⟶ Y) (hy : FP Y.hom) (hf : FP f.left) :
    ∃ j : Over i, ∀ (k : Over i) (_ : k ⟶ j),
      P ((baseChange (c.π.app i)).map f).left →
        P ((baseChange (D.map k.hom)).map f).left := by
  by_cases h : P ((baseChange (c.π.app i)).map f).left
  · obtain ⟨j,p,hp⟩ := eventualProperty P spread D c hc f hy hf h
    refine ⟨Over.mk p, fun k a _ ↦ ?_⟩
    rw [← Over.w a, D.map_comp]
    exact stableOnRefinement P f (D.map p) (D.map a.left) hp
  · exact ⟨Over.mk (𝟙 i), fun _ _ e ↦ (h e).elim⟩

theorem properties : Specs.GeoVolumeTwo.Limits.properties.{u} := by
  intro I _ _ D _ _ _ c hc i X Y f _ hy hf
  obtain ⟨s,hs⟩ := eventualImplication @Smooth (spreadOfSource _ smoothAffineSpread) D c hc f hy hf
  obtain ⟨e,he⟩ := eventualImplication @Etale (spreadOfSource _ etaleAffineSpread) D c hc f hy hf
  obtain ⟨l,hl⟩ := eventualImplication finiteFreeProperty finiteFreeSpread D c hc f hy hf
  obtain ⟨z,hz⟩ := eventualImplication @IsClosedImmersion closedSpread D c hc f hy hf
  classical
  obtain ⟨k,hk⟩ := IsCofiltered.inf_objs_exists ({s,e,l,z} : Finset (Over i))
  refine ⟨k.left,k.hom,hs k (hk (by simp)).some, he k (hk (by simp)).some, ?_,
    hz k (hk (by simp)).some⟩
  intro h
  have h' := hl k (hk (by simp)).some ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  exact ⟨h'.1.1,h'.1.2,h'.2⟩
end GeoVolumeTwo.Limits
