import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresGenerators
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresMaps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresObjects
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresStrata
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresLocalSystems
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
Finite presentations of étale module sheaves on qcqs schemes.
The descent argument works over affine transition maps. Its product
specialization handles both charts of the projective line at once.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Cardinal
open GeoVolumeTwo.Etale GeoVolumeTwo.Presentation
universe u v w
noncomputable section
namespace GeoVolumeTwo.EtaPresent
attribute [local instance] Cardinal.fact_isRegular_aleph0

lemma compactFiniteColimit {C : Type w} [Category.{v} C] {J : Type} [SmallCategory J]
    [FinCategory J] {D : J ⥤ C} (c : Cocone D) (hc : IsColimit c)
    (h : ∀ j, IsFinitelyPresentable.{u} (D.obj j)) : IsFinitelyPresentable.{u} c.pt := by
  exact isCardinalPresentable_of_isColimit' c hc ℵ₀
    ((hasCardinalLT_aleph0_iff _).mpr (by infer_instance))

lemma compactSum {X : Scheme.{u}} {R : Type u} [CommRing R] (U : Family X)
    (c : Cofan (fun i => free R (U.obj i))) (hc : IsColimit c)
    (h : ∀ V : X.Etale, qcqs X V → IsFinitelyPresentable.{u} (free R V)) :
    IsFinitelyPresentable.{u} c.pt := by
  apply compactFiniteColimit c hc
  exact fun i => h _ (U.good i.as)

lemma compactOfFree {X : Scheme.{u}} {R : Type u} [CommRing R]
    (h : ∀ V : X.Etale, qcqs X V → IsFinitelyPresentable.{u} (free R V))
    (F : ModSheaf X R) (hF : Presented F) : IsFinitelyPresentable.{u} F := by
  obtain ⟨B⟩ := hF
  refine compactFiniteColimit _ B.universal ?_
  rintro (_ | _)
  · exact compactSum B.rel B.source B.sourceColimit h
  · exact compactSum B.gen B.target B.targetColimit h

theorem compact : Specs.GeoVolumeTwo.EtaPresent.compact.{u} := by
  intro X _ _ R _ F h
  exact compactOfFree (EtaPresSections.compactFree X R) F h

section Free
variable {X Y : Scheme.{u}} (R : Type u) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
lemma pullFree (p : Y ⟶ X) (U : X.Etale) (d : continuousChange.{u})
    (adj : Adjoints (ModuleCat.{u} R) d) :
    Nonempty ((pull R p).obj (free R U) ≅ free R ((change p).obj U)) := by
  obtain ⟨e⟩ := EtaBasis.evaluationMod X R U
  obtain ⟨f⟩ := EtaBasis.evaluationMod Y R ((change p).obj U)
  let b : coyoneda.obj (op ((pull R p).obj (free R U))) ≅
      coyoneda.obj (op (free R ((change p).obj U))) :=
    (adj p).compCoyonedaIso.app (op (free R U)) ≪≫
      Functor.isoWhiskerLeft (direct (ModuleCat.{u} R) d p) e ≪≫ f.symm
  exact ⟨(coyoneda.preimageIso b).unop.symm⟩

end Free

section SchemeDescent
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y Z : Scheme.{u}} {R : Type u} [CommRing R]

private structure SumData (R : Type u) [CommRing R] (X : Scheme.{u}) where
  U : Family X
  c : Cofan (fun i => free R (U.obj i))
  hc : IsColimit c

private def makeSum (R : Type u) [CommRing R] (U : Family X) : SumData R X := by
  letI : HasColimitsOfShape (Discrete (Fin U.n)) (ModSheaf X R) :=
    HasFiniteCoproducts.out _
  let D := Discrete.functor (fun i => free R (U.obj i))
  exact ⟨U, colimit.cocone D, colimit.isColimit D⟩

private def freeIso {U V : X.Etale} (e : U ≅ V) : free R U ≅ free R V :=
  (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).mapIso
    (Functor.isoWhiskerRight (yoneda.mapIso e) (ModuleCat.free R))

private lemma sumIso (p : Y ⟶ X) (U : Family X) {n : ℕ}
    (V : Fin n → Y.Etale) (c : Cofan (fun i => free R (V i))) (hc : IsColimit c)
    (hn : U.n = n)
    (e : ∀ i, Nonempty ((change p).obj (U.obj i) ≅ V (Fin.cast hn i))) :
    Nonempty ((pull R p).obj (makeSum R U).c.pt ≅ c.pt) := by
  subst n
  let d : continuousChange.{u} := EtaImages.continuity.1
  let a : Adjoints (ModuleCat.{u} R) d := EtaImages.adjoints _ d
  have : (pull R p).IsLeftAdjoint := (a p).isLeftAdjoint
  refine ⟨IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves (pull R p) (makeSum R U).hc) hc (Discrete.natIso ?_)⟩
  intro i
  exact (pullFree R p (U.obj i.as) d a).some ≪≫ freeIso (e i.as).some

private lemma descendCokernel {C : Type w} [Category.{v} C] [HasZeroMorphisms C]
    {D : Type w} [Category.{v} D] [HasZeroMorphisms D]
    (P : C ⥤ D) [P.IsLeftAdjoint]
    {A B Q : C} {A' B' Q' : D} {f : A ⟶ B} {f' : A' ⟶ B'}
    {q : B ⟶ Q} {q' : B' ⟶ Q'} {w : f ≫ q = 0} {w' : f' ≫ q' = 0}
    (h : IsColimit (CokernelCofork.ofπ q w)) (h' : IsColimit (CokernelCofork.ofπ q' w'))
    (r : P.obj A ≅ A') (g : P.obj B ≅ B')
    (e : P.map f ≫ g.hom = r.hom ≫ f') :
    ∃ i : P.obj Q ≅ Q', P.map q ≫ i.hom = g.hom ≫ q' := by
  let a : parallelPair f 0 ⋙ P ≅ parallelPair f' 0 :=
    parallelPairIsoMk r g e (by
      change P.map (0 : A ⟶ B) ≫ g.hom = r.hom ≫ 0
      simp)
  exact ⟨_, IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimitOfPreserves P h) h' a
    WalkingParallelPair.one⟩

/-- Keep the pulled-back coproduct point while replacing its summands by
the free sheaves of the corresponding base-changed objects. -/
private def changeSum (p : Y ⟶ X) (S : SumData R X)
    (ha : ∀ i, IsAffine ((change p).obj (S.U.obj i)).left) : SumData R Y := by
  let U : Family Y := ⟨S.U.n, fun i => (change p).obj (S.U.obj i), ha, fun i => by
    have := ha i
    exact ⟨inferInstance, inferInstance⟩⟩
  let d : continuousChange.{u} := EtaImages.continuity.1
  let a : Adjoints (ModuleCat.{u} R) d := EtaImages.adjoints (ModuleCat.{u} R) d
  have : (pull R p).IsLeftAdjoint := (a p).isLeftAdjoint
  let b : Discrete.functor (fun i => free R (S.U.obj i)) ⋙ pull R p ≅
      Discrete.functor (fun i => free R (U.obj i)) :=
    Discrete.natIso fun i => (pullFree R p (S.U.obj i.as) d a).some
  exact ⟨U, _, (IsColimit.precomposeInvEquiv b _).symm
    (isColimitOfPreserves (pull R p) S.hc)⟩

private lemma matchChange (p : Y ⟶ X) (q : Z ⟶ Y) (s : Z ⟶ X)
    (w : s = q ≫ p) (S : SumData R X)
    (ha : ∀ i, IsAffine ((change p).obj (S.U.obj i)).left)
    {U : Family Z} (h : Matches s S.U U) : Matches q (changeSum p S ha).U U := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun i => ⟨?_⟩⟩
  exact ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale)
    (Q := ⊤) q p s w).app (S.U.obj i)).symm ≪≫ (he i).some

private lemma descendOfMatrix (p : Y ⟶ X) {F : ModSheaf Y R} (B : Data F)
    (S T : SumData R X) (hS : Matches p S.U B.rel) (hT : Matches p T.U B.gen)
    (r : (pull R p).obj S.c.pt ≅ B.source.pt)
    (g : (pull R p).obj T.c.pt ≅ B.target.pt)
    (f : S.c.pt ⟶ T.c.pt) (hf : (pull R p).map f ≫ g.hom = r.hom ≫ B.matrix) :
    Descends p B := by
  let : HasColimitsOfShape WalkingParallelPair (ModSheaf X R) := HasFiniteColimits.out _
  let A : Data (cokernel f) := ⟨S.U,T.U,S.c,T.c,S.hc,T.hc,f,cokernel.π f,
    cokernel.condition f,cokernelIsCokernel f⟩
  have : (pull R p).IsLeftAdjoint :=
    (EtaImages.adjoints (ModuleCat.{u} R) EtaImages.continuity.1 p).isLeftAdjoint
  obtain ⟨e, he⟩ := descendCokernel (pull R p) A.universal B.universal r g hf
  exact ⟨_, A, hS, hT, r, g, e, hf, he⟩

private lemma transferMatrix {C : Type w} [Category.{v} C]
    {X Y X' Y' A B : C} (r : X ≅ A) (g : Y ≅ B) (e : X ≅ X') (d : Y ≅ Y')
    (m : A ⟶ B) (n : X' ⟶ Y')
    (h : (r.hom ≫ m ≫ g.inv) ≫ d.hom = e.hom ≫ n) :
    n ≫ (d.symm ≪≫ g).hom = (e.symm ≪≫ r).hom ≫ m := by
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← h]
  simp

/-- The lists exist at stage i. The matrix may require a later stage j. -/
private lemma descendFromSums
    {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c)
    {F : ModSheaf c.pt R} (B : Data F) (i : I) (S T : SumData R (D.obj i))
    (hS : Matches (c.π.app i) S.U B.rel) (hT : Matches (c.π.app i) T.U B.gen)
    (r : (pull R (c.π.app i)).obj S.c.pt ≅ B.source.pt)
    (g : (pull R (c.π.app i)).obj T.c.pt ≅ B.target.pt) :
    ∃ j, Descends (c.π.app j) B := by
  let d : continuousChange.{u} := EtaImages.continuity.1
  let adj : Adjoints (ModuleCat.{u} R) d := EtaImages.adjoints _ d
  have hcompact := compactSum S.U S.c S.hc (EtaPresSections.compactFree (D.obj i) R)
  obtain ⟨j, a, f, hf⟩ := (EtaPresMaps.maps D c hc R i S.c.pt T.c.pt hcompact).1 d adj
    (r.hom ≫ B.matrix ≫ g.inv)
  let e := inverseComp (c := d) adj _ _ _ (c.w a).symm
  have hA := fun k => EtaPresObjects.affineChange (D.map a) (S.U.obj k) (S.U.affine k)
  have hB := fun k => EtaPresObjects.affineChange (D.map a) (T.U.obj k) (T.U.affine k)
  refine ⟨j, descendOfMatrix _ B (changeSum _ S hA) (changeSum _ T hB)
    (matchChange _ _ _ (c.w a).symm S hA hS) (matchChange _ _ _ (c.w a).symm T hB hT)
    ((e.app S.c.pt).symm ≪≫ r) ((e.app T.c.pt).symm ≪≫ g) f ?_⟩
  exact transferMatrix r g (e.app S.c.pt) (e.app T.c.pt) B.matrix
    ((pull R (c.π.app j)).map f) hf

/-- Descend both lists simultaneously, then the matrix and the quotient. -/
lemma schemeDescent
    {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (R : Type u) [CommRing R] : Descent c R := by
  constructor
  · intro F B
    let U : Fin B.rel.n ⊕ Fin B.gen.n → c.pt.Etale := Sum.elim B.rel.obj B.gen.obj
    have ha : ∀ k, IsAffine (U k).left := Sum.rec B.rel.affine B.gen.affine
    have hq : ∀ k, qcqs _ (U k) := Sum.rec B.rel.good B.gen.good
    obtain ⟨i,V,hV⟩ := EtaPresObjects.descendFamily D c hc _ U ha hq
    let A : Family (D.obj i) := ⟨B.rel.n, fun k => V (.inl k),
      fun k => (hV (.inl k)).1, fun k => (hV (.inl k)).2.1⟩
    let E : Family (D.obj i) := ⟨B.gen.n, fun k => V (.inr k),
      fun k => (hV (.inr k)).1, fun k => (hV (.inr k)).2.1⟩
    exact descendFromSums D c hc B i (makeSum R A) (makeSum R E)
      ⟨Equiv.refl _, fun k => (hV (.inl k)).2.2⟩
      ⟨Equiv.refl _, fun k => (hV (.inr k)).2.2⟩
      (sumIso _ A B.rel.obj B.source B.sourceColimit rfl (fun k => (hV (.inl k)).2.2)).some
      (sumIso _ E B.gen.obj B.target B.targetColimit rfl (fun k => (hV (.inr k)).2.2)).some
  · intro i F G hF _
    exact EtaPresMaps.maps D c hc R i F G (compact (D.obj i) R F hF)

theorem generation : Specs.GeoVolumeTwo.EtaPresent.generation.{u} := by
  intro X _ _ R _ F
  obtain ⟨J, jcat, jf, D, c, hD, hc, e⟩ := EtaPresGenerators.generation X R F
  refine ⟨J, jcat, jf, D, c, ?_, hc, e⟩
  intro j
  obtain ⟨n,m,U,V,ha,hq,hb,hr,A,B,hA,hB,d,q,w,⟨hw⟩⟩ := hD j
  exact ⟨⟨⟨n,U,ha,hq⟩, ⟨m,V,hb,hr⟩, A,B,hA,hB,d,q,w,hw⟩⟩

end SchemeDescent

set_option backward.isDefEq.respectTransparency.types false in
lemma affineProdProjection (X Y : Scheme.{u}) [IsAffine Y] :
    IsAffineHom (prod.fst : X ⨯ Y ⟶ X) := by
  rw [← prodIsoPullback_hom_fst]
  have : IsAffineHom (pullback.fst (terminal.from X) (terminal.from Y)) :=
    MorphismProperty.pullback_fst _ _ (show IsAffineHom (terminal.from Y) by infer_instance)
  infer_instance

lemma affineProdTransition (X Y Z : Scheme.{u}) [IsAffine Y] [IsAffine Z] (f : Y ⟶ Z) :
    IsAffineHom (prod.map (𝟙 X) f) := by
  have : IsAffineHom (prod.fst : X ⨯ Z ⟶ X) := affineProdProjection _ _
  have : IsAffineHom (prod.map (𝟙 X) f ≫ prod.fst) := by
    rw [prod.map_fst, Category.comp_id]
    exact affineProdProjection _ _
  exact .of_comp _ (prod.fst : X ⨯ Z ⟶ X)

/-- Ring colimits give limits of affines. Product with the fixed scheme
preserves these limits because the indexing category is connected. -/
theorem descent : Specs.GeoVolumeTwo.EtaPresent.descent.{u} := by
  intro T hT J _ _ A a ha R _
  have hl := isLimitOfPreserves Scheme.Spec ha.op
  rcases hT with rfl | ⟨X, hX, hs, rfl⟩
  · have : ∀ {i j} (a : i ⟶ j), IsAffineHom ((A.op ⋙ Scheme.Spec).map a) := fun {_ _} a =>
      show IsAffineHom (Spec.map (A.map a.unop)) by infer_instance
    have : ∀ i, CompactSpace ((A.op ⋙ Scheme.Spec).obj i) := fun i =>
      show CompactSpace (Spec (A.obj i.unop)) by infer_instance
    have : ∀ i, QuasiSeparatedSpace ((A.op ⋙ Scheme.Spec).obj i) := fun i =>
      show QuasiSeparatedSpace (Spec (A.obj i.unop)) by infer_instance
    exact schemeDescent (A.op ⋙ Scheme.Spec) (Scheme.Spec.mapCone a.op) hl R
  · let D := A.op ⋙ Scheme.Spec ⋙ prod.functor.obj X
    have hi (i : Jᵒᵖ) : IsAffineHom (prod.fst : X ⨯ Spec (A.obj i.unop) ⟶ X) :=
      affineProdProjection _ _
    have : ∀ i, CompactSpace (D.obj i) := fun i =>
      QuasiCompact.compactSpace_of_compactSpace (prod.fst : X ⨯ Spec (A.obj i.unop) ⟶ X)
    have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun i =>
      quasiSeparatedSpace_of_quasiSeparated (prod.fst : X ⨯ Spec (A.obj i.unop) ⟶ X)
    have : ∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a) := fun {_ _} a =>
      affineProdTransition X _ _ (Spec.map (A.map a.unop))
    have : IsConnected Jᵒᵖ := IsCofiltered.isConnected _
    have : PreservesLimitsOfShape Jᵒᵖ (prod.functor.obj X) := prod_preservesConnectedLimits _
    exact schemeDescent D _ (isLimitOfPreserves (prod.functor.obj X) hl) R

/-- The filtered diagram of subalgebras generated by finite subsets. -/
private def finiteRings (A : CommRingCat.{u}) : Finset A ⥤ CommRingCat.{u} where
  obj s := CommRingCat.of (Algebra.adjoin ℤ (s : Set A))
  map {s t} f := CommRingCat.ofHom
    (Subalgebra.inclusion (Algebra.adjoin_mono (R := ℤ)
      (show (s : Set A) ⊆ (t : Set A) from leOfHom f))).toRingHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def finiteRingsCocone (A : CommRingCat.{u}) : Cocone (finiteRings A) where
  pt := A
  ι :=
    { app := fun s => CommRingCat.ofHom (Algebra.adjoin ℤ (s : Set A)).val.toRingHom
      naturality := by intros; ext; rfl }

private def finiteRingsIsColimit (A : CommRingCat.{u}) :
    IsColimit (finiteRingsCocone A) := by
  haveI := reflectsColimit_of_reflectsIsomorphisms (finiteRings A) (forget CommRingCat.{u})
  apply isColimitOfReflects (forget CommRingCat.{u})
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    let s : Finset A := {x}
    have hx : (x : A) ∈ Algebra.adjoin ℤ (s : Set A) :=
      Algebra.subset_adjoin (show (x : A) ∈ s from Finset.mem_singleton_self _)
    exact ⟨s, (⟨x,hx⟩ : Algebra.adjoin ℤ (s : Set A)), rfl⟩
  · intro s x y h
    exact ⟨s, 𝟙 s, congrArg _ (show x = y from Subtype.ext h)⟩

theorem models : Specs.GeoVolumeTwo.EtaPresent.models.{u} := by
  intro T hT A R _ F B
  obtain ⟨s, hs⟩ := (descent T hT (finiteRings A) (finiteRingsCocone A)
    (finiteRingsIsColimit A) R).1 F B
  exact ⟨(finiteRings A).obj s.unop, (finiteRingsCocone A).ι.app s.unop,
    Algebra.FiniteType.adjoin_of_finite s.unop.finite_toSet,
    fun _ _ h => Subtype.ext h, hs⟩

section Constructibility

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

private lemma constantPulledSum {X Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {R : Type u} [CommRing R] [Finite R] (p : Y ⟶ X)
    (U : Family X) (c : Cofan (fun i => free R (U.obj i))) (hc : IsColimit c)
    (hf : ∀ i, IsFinite ((change p).obj (U.obj i)).hom) :
    finiteLocallyConstantMod ((pull R p).obj c.pt) := by
  have : (pull R p).IsLeftAdjoint :=
    (EtaImages.adjoints (ModuleCat.{u} R) EtaImages.continuity.1 p).isLeftAdjoint
  have hc' : IsColimit (Cofan.mk c.pt c.inj : Cofan (fun i => free R (U.obj i))) :=
    IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _) (fun _ => Category.comp_id _))
  refine EtaPresLocalSystems.of_coproduct _
    (isColimitCofanMkObjOfIsColimit (pull R p) _ c.inj hc') ?_
  intro i
  obtain ⟨e⟩ := pullFree R p (U.obj i) EtaImages.continuity.1
    (EtaImages.adjoints (ModuleCat.{u} R) EtaImages.continuity.1)
  exact EtaPresLocalSystems.of_iso e.symm
    (EtaPresLocalSystems.of_free R ((change p).obj (U.obj i)))

theorem constructibility : Specs.GeoVolumeTwo.EtaPresent.constructibility.{u} := by
  rintro X _ _ R _ _ F ⟨B⟩
  let U : Fin B.rel.n ⊕ Fin B.gen.n → X.Etale := Sum.elim B.rel.obj B.gen.obj
  have ha : ∀ k, IsAffine (U k).left := Sum.rec B.rel.affine B.gen.affine
  have hq : ∀ k, qcqs X (U k) := Sum.rec B.rel.good B.gen.good
  obtain ⟨n,T,i,hi,hdis,hcover,hfin⟩ := EtaPresStrata.strata X
    (fun k => U (finSumFinEquiv.symm k)) (fun k => ha _) (fun k => hq _)
  refine ⟨n,T,i,hi,hdis,hcover,?_⟩
  intro j
  have h (k) : IsFinite ((change (i j)).obj (U k)).hom := by
    have hh := hfin j (finSumFinEquiv k)
    rw [finSumFinEquiv.symm_apply_apply] at hh
    exact hh
  have : IsLocallyNoetherian (T j) := LocallyOfFiniteType.isLocallyNoetherian (i j)
  have : (pull R (i j)).IsLeftAdjoint :=
    (EtaImages.adjoints (ModuleCat.{u} R) EtaImages.continuity.1 (i j)).isLeftAdjoint
  exact EtaPresLocalSystems.of_cokernel _
    (isColimitCoforkMapOfIsColimit' (pull R (i j)) B.zero B.universal)
    (constantPulledSum (i j) B.rel B.source B.sourceColimit (fun k => h (.inl k)))
    (constantPulledSum (i j) B.gen B.target B.targetColimit (fun k => h (.inr k)))

end Constructibility

section ProjectiveLine
open Specs.SchemeFoundations.RelativeProjectiveSpace

/-- The fixed product model used for descent is the relative projective line.
The comparison is over the varying base, using the polynomial Proj charts. -/
lemma projectiveLineComparison (Y : Scheme.{u}) :
    Nonempty (projectiveSpace Y 1 ≅ Over.mk
      (prod.snd : (projectiveSpace (⊤_ Scheme.{u}) 1).left ⨯ Y ⟶ Y)) := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (⊤_ Scheme.{u}) 1
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts Y 1
  obtain ⟨_,g,_,_,_,_,h,_⟩ :=
    SchemeFoundations.RelativeProjectiveSpace.baseChange (terminal.from Y) 1 C D
  let X := (projectiveSpace (⊤_ Scheme.{u}) 1).left
  have hp : IsPullback g (projectiveSpace Y 1).hom (terminal.from X) (terminal.from Y) := by
    rw [terminal.hom_ext (terminal.from X) (projectiveSpace (⊤_ Scheme.{u}) 1).hom]
    exact h
  refine ⟨Over.isoMk (hp.isoPullback ≪≫ (prodIsoPullback X Y).symm) ?_⟩
  change hp.isoPullback.hom ≫ (prodIsoPullback X Y).inv ≫ prod.snd = _
  rw [← prodIsoPullback_hom_snd, Iso.inv_hom_id_assoc, hp.isoPullback_hom_snd]

private lemma properLine : IsProper (terminal.from
    (projectiveSpace (⊤_ Scheme.{u}) 1).left) := by
  rw [terminal.hom_ext (terminal.from (projectiveSpace (⊤_ Scheme.{u}) 1).left) (projectiveSpace (⊤_ Scheme.{u}) 1).hom]
  exact SchemeFoundations.ProperProjectiveSpace.isProper _ _

lemma projectiveLineFamily : BaseFamily
    (prod.functor.obj (projectiveSpace (⊤_ Scheme.{u}) 1).left) := by
  let X := (projectiveSpace (⊤_ Scheme.{u}) 1).left
  have : IsProper (terminal.from X) := properLine
  exact .inr ⟨X, QuasiCompact.compactSpace_of_compactSpace (terminal.from X),
    ⟨inferInstance⟩, rfl⟩

lemma projectiveLineBase (A : CommRingCat.{u}) :
    let X := (projectiveSpace (⊤_ Scheme.{u}) 1).left ⨯ Spec A
    CompactSpace X ∧ X.IsSeparated ∧
      (Algebra.FiniteType ℤ A → AlgebraicGeometry.IsNoetherian X) := by
  let L := (projectiveSpace (⊤_ Scheme.{u}) 1).left
  let p : L ⨯ Spec A ⟶ Spec A := prod.snd
  have : IsProper p := by
    unfold p
    rw [← prodIsoPullback_hom_snd]
    have : IsProper (terminal.from L) := properLine
    infer_instance
  have hc := QuasiCompact.compactSpace_of_compactSpace p
  refine ⟨hc, ⟨?_⟩, ?_⟩
  · rw [← terminal.comp_from p]
    infer_instance
  · intro hA
    have := Algebra.FiniteType.isNoetherianRing ℤ A
    exact (AlgebraicGeometry.isNoetherian_iff _).mpr ⟨LocallyOfFiniteType.isLocallyNoetherian p, hc⟩

/-- For either base in the coefficient reduction the model can be taken
constructible, and the model still has a presentation of the specified form. -/
lemma constructibleModel (T : Scheme.{u} ⥤ Scheme.{u})
    (hT : T = 𝟭 _ ∨ T = prod.functor.obj (projectiveSpace (⊤_ Scheme.{u}) 1).left)
    (A : CommRingCat.{u}) {R : Type u} [CommRing R] [Finite R]
    (F : ModSheaf (T.obj (Spec A)) R) (hF : Presented F) :
    ∃ (A₀ : CommRingCat.{u}) (f : A₀ ⟶ A) (G : ModSheaf (T.obj (Spec A₀)) R),
      Algebra.FiniteType ℤ A₀ ∧ Function.Injective f.hom ∧ Presented G ∧
      constructibleMod G ∧ Nonempty ((pull R (T.map (Spec.map f))).obj G ≅ F) := by
  obtain ⟨B⟩ := hF
  have hb : BaseFamily T := by
    rcases hT with rfl | rfl
    · exact Or.inl rfl
    · exact projectiveLineFamily
  obtain ⟨A₀, f, hA, hf, G, C, _, _, _, _, e, _, _⟩ := models T hb A R F B
  refine ⟨A₀, f, G, hA, hf, ⟨C⟩, ?_, ⟨e⟩⟩
  have hp : AlgebraicGeometry.IsNoetherian (T.obj (Spec A₀)) ∧
      (T.obj (Spec A₀)).IsSeparated := by
    rcases hT with rfl | rfl
    · have := Algebra.FiniteType.isNoetherianRing ℤ A₀
      change AlgebraicGeometry.IsNoetherian (Spec A₀) ∧ (Spec A₀).IsSeparated
      exact ⟨inferInstance, inferInstance⟩
    · exact ⟨(projectiveLineBase A₀).2.2 hA, (projectiveLineBase A₀).2.1⟩
  obtain ⟨_, _⟩ := hp
  exact constructibility _ R G ⟨C⟩
end ProjectiveLine

end GeoVolumeTwo.EtaPresent
