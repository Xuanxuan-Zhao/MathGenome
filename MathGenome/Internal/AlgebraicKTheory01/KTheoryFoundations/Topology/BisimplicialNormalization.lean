import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialNormalization
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology Opposite
open scoped Simplicial

namespace KTheoryFoundations.BisimplicialNormalization

open BisimplicialNormalizationSpec

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C]

private theorem mooreSplit (C : Type*) [Category* C] [Abelian C] :
    inclusionOfMooreComplex C ≫ mooreProjection C = 𝟙 (normalizedMooreComplex C) := by
  apply NatTrans.ext
  funext X
  exact (DoldKan.splitMonoInclusionOfMooreComplexMap X).id

theorem splittings (C : Type*) [Category* C] [Abelian C] : splittingsType C := by
  have hd : doubleInclusion C ≫ doubleProjection C = 𝟙 (normalizedDouble C) := by
    rw [doubleInclusion, doubleProjection, ← NatTrans.exchange, ← Functor.map_comp,
      mooreSplit, mooreSplit]
    simp
  refine ⟨?_, hd, ?_⟩
  · rw [diagonalInclusion, diagonalProjection, ← Functor.whiskerLeft_comp, mooreSplit]
    simp
  · rw [totalInclusion, totalProjection, ← Functor.whiskerRight_comp, hd]
    simp

private instance mooreInclusionZeroIso (X : SimplicialObject C) :
    IsIso ((inclusionOfMooreComplex C).app X |>.f 0) := by
  change IsIso ((inclusionOfMooreComplexMap X).f 0)
  simpa only [inclusionOfMooreComplexMap_f] using
    (Subobject.isIso_arrow_iff_eq_top (NormalizedMooreComplex.objX X 0)).2
      (NormalizedMooreComplex.objX_zero X)

/-- Total degree zero has just the `(0,0)` summand. -/
def totalZeroIso (K : Bicomplex C) : (K.X 0).X 0 ≅ ((total C).obj K).X 0 where
  hom := HomologicalComplex₂.ιTotal K down 0 0 0 rfl
  inv := HomologicalComplex₂.totalDesc K fun p q h => by
    obtain rfl : p = 0 := by change p + q = 0 at h; omega
    obtain rfl : q = 0 := by change 0 + q = 0 at h; omega
    exact 𝟙 _
  hom_inv_id := HomologicalComplex₂.ι_totalDesc K _ 0 0 rfl
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    obtain rfl : p = 0 := by change p + q = 0 at h; omega
    obtain rfl : q = 0 := by change 0 + q = 0 at h; omega
    rw [← Category.assoc, HomologicalComplex₂.ι_totalDesc, Category.id_comp]
    exact (Category.comp_id _).symm

@[reassoc]
theorem totalZeroIso_naturality {K K' : Bicomplex C} (f : K ⟶ K') :
    (totalZeroIso K).hom ≫ ((total C).map f).f 0 =
      (f.f 0).f 0 ≫ (totalZeroIso K').hom :=
  HomologicalComplex₂.ιTotal_map K K' f down 0 0 0 rfl

/-- The canonical coproduct cocone for a raw total degree. -/
def rawCoproductIsColimit (X : BisimplicialObject C) (n : ℕ) :
    IsColimit (Cofan.mk (((rawTotal C).obj X).X n)
      (fun i : Bidegree n => rawInjection C X i.1.1 i.1.2 n i.2)) :=
  ((rawDouble C).obj X).toGradedObject.isColimitCofanMapObj _ n

theorem rawCoproduct (C : Type*) [Category* C] [Abelian C] : rawCoproductType C :=
  fun X n => ⟨rawCoproductIsColimit X n⟩

theorem signedDifferential (C : Type*) [Category* C] [Abelian C] :
    signedDifferentialType C := by
  intro X p q n m h
  let K := (rawDouble C).obj X
  change HomologicalComplex₂.ιTotal K down p q n h ≫
    (HomologicalComplex₂.total K down).d n m = _
  rw [HomologicalComplex₂.total_d, comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ) ^ p) • _ = _
  rw [one_smul]
  rfl

/-- Both inclusions and projections are inverse in degree zero. -/
theorem degreeZero (C : Type*) [Category* C] [Abelian C] : degreeZeroType C := by
  intro X
  have hir : IsIso (rawInjection C X 0 0 0 rfl) :=
    (totalZeroIso ((rawDouble C).obj X)).isIso_hom
  have hid : IsIso (((diagonalInclusion C).app X).f 0) :=
    mooreInclusionZeroIso ((diagonal C).obj X)
  have hz : IsIso (((doubleInclusion C).app X).f 0 |>.f 0) := by
    let Y := ((SimplicialObject.whiskering _ _).obj (normalizedMooreComplex C)).obj X
    have := mooreInclusionZeroIso Y
    have hi : IsIso ((((inclusionOfMooreComplex (ChainComplex C ℕ)).app Y).f 0).f 0) :=
      (HomologicalComplex.eval _ down 0).map_isIso _
    change IsIso ((((inclusionOfMooreComplex (ChainComplex C ℕ)).app Y).f 0).f 0 ≫
      ((inclusionOfMooreComplex C).app (X.obj (op ⦋0⦌))).f 0)
    exact IsIso.comp_isIso' hi (mooreInclusionZeroIso (X.obj (op ⦋0⦌)))
  have hit : IsIso (((totalInclusion C).app X).f 0) := by
    let K := (normalizedDouble C).obj X
    have : IsIso (HomologicalComplex₂.ιTotal K down 0 0 0 rfl) := (totalZeroIso K).isIso_hom
    have h := HomologicalComplex₂.ιTotal_map K ((rawDouble C).obj X) ((doubleInclusion C).app X) down 0 0 0 rfl
    have : IsIso (HomologicalComplex₂.ιTotal K down 0 0 0 rfl ≫
        ((totalInclusion C).app X).f 0) := by
      change IsIso (_ ≫ (HomologicalComplex₂.total.map ((doubleInclusion C).app X) down).f 0)
      rw [h]
      exact IsIso.comp_isIso' hz hir
    exact IsIso.of_isIso_comp_left (HomologicalComplex₂.ιTotal K down 0 0 0 rfl) _
  refine ⟨hir, hid, ?_, hit, ?_⟩
  · have h : ((diagonalInclusion C).app X).f 0 ≫ ((diagonalProjection C).app X).f 0 =
        𝟙 _ := congrArg (fun k => (k.app X).f 0) (splittings C).1
    apply (cancel_epi (((diagonalInclusion C).app X).f 0)).1
    rw [← Category.assoc, h, Category.id_comp]
    exact (Category.comp_id _).symm
  · have h : ((totalInclusion C).app X).f 0 ≫ ((totalProjection C).app X).f 0 =
        𝟙 _ := congrArg (fun k => (k.app X).f 0) (splittings C).2.2
    apply (cancel_epi (((totalInclusion C).app X).f 0)).1
    rw [← Category.assoc, h, Category.id_comp]
    exact (Category.comp_id _).symm


section SplittingComparison

variable {E : Type*} [Category* E] {A B A' B' : E}
  {i : A ⟶ B} {r : B ⟶ A} {i' : A' ⟶ B'} {r' : B' ⟶ A'}
  (s : i ≫ r = 𝟙 A) (s' : i' ≫ r' = 𝟙 A') (e : B ≅ B')
  (h : (r ≫ i) ≫ e.hom = e.hom ≫ r' ≫ i')

private def isoOfSplittings : A ≅ A' where
  hom := i ≫ e.hom ≫ r'
  inv := i' ≫ e.inv ≫ r
  hom_inv_id := by
    calc
      _ = i ≫ (e.hom ≫ r' ≫ i') ≫ e.inv ≫ r := by simp only [Category.assoc]
      _ = 𝟙 A := by
        rw [← h]
        simp [Category.assoc, s]
  inv_hom_id := by
    calc
      _ = i' ≫ e.inv ≫ ((r ≫ i) ≫ e.hom) ≫ r' := by simp only [Category.assoc]
      _ = 𝟙 A' := by
        rw [h]
        simp [Category.assoc, s']

private theorem isoOfSplittings_inclusion :
    i ≫ e.hom = (isoOfSplittings s s' e h).hom ≫ i' := by
  change _ = (i ≫ e.hom ≫ r') ≫ i'
  rw [Category.assoc, Category.assoc, ← h, ← Category.assoc i, ← Category.assoc i, s,
    Category.id_comp]

private theorem isoOfSplittings_projection :
    r ≫ (isoOfSplittings s s' e h).hom = e.hom ≫ r' := by
  change r ≫ i ≫ e.hom ≫ r' = _
  rw [← Category.assoc r i, ← Category.assoc (r ≫ i), h]
  simp [Category.assoc, s']

end SplittingComparison

section CompositionComparison

variable {I J K J' K' : Type*} [Category* I] [Category* J] [Category* K]
  [Category* J'] [Category* K']
  {A₁ A₂ : I ⥤ J} {B₁ B₂ : J ⥤ K} {A₁' A₂' : I ⥤ J'}
  {B₁' B₂' : J' ⥤ K'} {G : J ⥤ J'} {H : K ⥤ K'}

/-- Pasting the two comparison isomorphisms for a composite functor. -/
private def compComparison (ea : A₁ ⋙ G ≅ A₁') (eb : B₁ ⋙ H ≅ G ⋙ B₁') :
    (A₁ ⋙ B₁) ⋙ H ≅ A₁' ⋙ B₁' :=
  Functor.isoWhiskerLeft A₁ eb ≪≫ Functor.isoWhiskerRight ea B₁'

private theorem compComparison_square
    (ea₁ : A₁ ⋙ G ≅ A₁') (ea₂ : A₂ ⋙ G ≅ A₂')
    (eb₁ : B₁ ⋙ H ≅ G ⋙ B₁') (eb₂ : B₂ ⋙ H ≅ G ⋙ B₂')
    (a : A₁ ⟶ A₂) (b : B₁ ⟶ B₂) (a' : A₁' ⟶ A₂') (b' : B₁' ⟶ B₂')
    (ha : Functor.whiskerRight a G ≫ ea₂.hom = ea₁.hom ≫ a')
    (hb : Functor.whiskerRight b H ≫ eb₂.hom = eb₁.hom ≫ Functor.whiskerLeft G b') :
    Functor.whiskerRight (a ◫ b) H ≫ (compComparison ea₂ eb₂).hom =
      (compComparison ea₁ eb₁).hom ≫ (a' ◫ b') := by
  apply NatTrans.ext
  funext X
  have haX := congrArg (fun k => k.app X) ha
  have hbX := congrArg (fun k => k.app (A₁.obj X)) hb
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at haX hbX
  simp only [compComparison, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, NatTrans.hcomp_app, Functor.map_comp, Category.assoc]
  have hnat := eb₂.hom.naturality_assoc (a.app X) (B₂'.map (ea₂.hom.app X))
  simp only [Functor.comp_map] at hnat
  rw [hnat, reassoc_of% hbX, ← Functor.map_comp, haX, Functor.map_comp, ← b'.naturality_assoc]

end CompositionComparison

section ChangeOfCategory

variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

local notation "W" => SimplicialObject.whiskering
local notation "M" => normalizedMooreComplex
local notation "R" => alternatingFaceMapComplex
local notation "L" => inclusionOfMooreComplex
local notation "P" => mooreProjection

private abbrev mapChains := F.mapHomologicalComplex down

private abbrev mapBicomplex := (mapChains F).mapHomologicalComplex down

/-- The raw simplicial chain comparison is the identity in every degree. -/
abbrev rawMooreComparison :
    R C ⋙ mapChains F ≅ (W C D).obj F ⋙ R D :=
  alternatingFaceMapComplexCompMapHomologicalComplexIso F

private theorem mooreProjectorComparison :
    (Functor.whiskerRight (P C) (mapChains F) ≫
      Functor.whiskerRight (L C) (mapChains F)) ≫ (rawMooreComparison F).hom =
    (rawMooreComparison F).hom ≫ Functor.whiskerLeft ((W C D).obj F) (P D) ≫
      Functor.whiskerLeft ((W C D).obj F) (L D) := by
  apply NatTrans.ext
  funext X
  ext n : 1
  change _ ≫ 𝟙 (F.obj (X.obj (op ⦋n⦌))) =
    𝟙 (F.obj (X.obj (op ⦋n⦌))) ≫ _
  rw [Category.comp_id, Category.id_comp]
  change F.map ((P C).app X |>.f n) ≫ F.map ((L C).app X |>.f n) =
    ((P D).app (((W C D).obj F).obj X)).f n ≫
      ((L D).app (((W C D).obj F).obj X)).f n
  rw [← F.map_comp]
  exact (congrArg F.map (congrArg (fun k => k.f n)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X))).trans
    ((DoldKan.map_PInfty_f F X n).symm.trans ((congrArg (fun k => k.f n)
      (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap
        (((W C D).obj F).obj X))).symm))

private theorem mappedMooreSplit :
    Functor.whiskerRight (L C) (mapChains F) ≫ Functor.whiskerRight (P C) (mapChains F) =
      𝟙 (M C ⋙ mapChains F) := by
  rw [← Functor.whiskerRight_comp, mooreSplit]
  simp

omit [Abelian C] [F.Additive] in
private theorem whiskeredMooreSplit :
    Functor.whiskerLeft ((W C D).obj F) (L D) ≫ Functor.whiskerLeft ((W C D).obj F) (P D) =
      𝟙 ((W C D).obj F ⋙ M D) := by
  rw [← Functor.whiskerLeft_comp, mooreSplit]
  simp

/-- An additive functor carries the canonical splitting of the simplicial
projector to a splitting, giving the comparison for Moore chains. -/
def mooreComparison :
    M C ⋙ mapChains F ≅ (W C D).obj F ⋙ M D :=
  isoOfSplittings (mappedMooreSplit F) (whiskeredMooreSplit F)
    (rawMooreComparison F) (mooreProjectorComparison F)

theorem mooreComparison_inclusion :
    Functor.whiskerRight (L C) (mapChains F) ≫ (rawMooreComparison F).hom =
      (mooreComparison F).hom ≫ Functor.whiskerLeft ((W C D).obj F) (L D) :=
  isoOfSplittings_inclusion _ _ _ _

theorem mooreComparison_projection :
    Functor.whiskerRight (P C) (mapChains F) ≫ (mooreComparison F).hom =
      (rawMooreComparison F).hom ≫ Functor.whiskerLeft ((W C D).obj F) (P D) :=
  isoOfSplittings_projection _ _ _ _


/-- Restricting to the diagonal commutes with postcomposition. -/
private def diagonalPostcompose :
    diagonal C ⋙ (W C D).obj F ≅ postcompose F ⋙ diagonal D :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j f
    simp [diagonal, postcompose, Functor.uncurry]))
    (by
      intro X Y f
      apply NatTrans.ext
      funext i
      simp [diagonal, postcompose, Functor.uncurry])

/-- Compare raw diagonal chains before and after an additive functor. -/
def rawDiagonalComparison :
    rawDiagonal C ⋙ mapChains F ≅ postcompose F ⋙ rawDiagonal D :=
  compComparison (B₁' := R D) (diagonalPostcompose F) (rawMooreComparison F)

/-- Compare normalized diagonal chains before and after an additive functor. -/
def normalizedDiagonalComparison :
    normalizedDiagonal C ⋙ mapChains F ≅ postcompose F ⋙ normalizedDiagonal D :=
  compComparison (B₁' := M D) (diagonalPostcompose F) (mooreComparison F)

theorem diagonalComparison_inclusion :
    Functor.whiskerRight (diagonalInclusion C) (mapChains F) ≫ (rawDiagonalComparison F).hom =
      (normalizedDiagonalComparison F).hom ≫
        Functor.whiskerLeft (postcompose F) (diagonalInclusion D) := by
  simpa only [Functor.id_hcomp] using! compComparison_square (diagonalPostcompose F)
    (diagonalPostcompose F) (mooreComparison F) (rawMooreComparison F)
    (𝟙 _) (L C) (𝟙 _) (L D) (by simp) (mooreComparison_inclusion F)

theorem diagonalComparison_projection :
    Functor.whiskerRight (diagonalProjection C) (mapChains F) ≫
      (normalizedDiagonalComparison F).hom =
    (rawDiagonalComparison F).hom ≫ Functor.whiskerLeft (postcompose F) (diagonalProjection D) := by
  simpa only [Functor.id_hcomp] using! compComparison_square (diagonalPostcompose F)
    (diagonalPostcompose F) (rawMooreComparison F) (mooreComparison F)
    (𝟙 _) (P C) (𝟙 _) (P D) (by simp) (mooreComparison_projection F)

@[simp]
theorem rawDiagonalComparison_f (X : BisimplicialObject C) (n : ℕ) :
    ((rawDiagonalComparison F).hom.app X).f n = 𝟙 (F.obj (bidegreeObj C X n n)) := by
  change 𝟙 (F.obj (bidegreeObj C X n n)) ≫ 𝟙 (F.obj (bidegreeObj C X n n)) = _
  simp

private abbrev whiskerSimplicial {J K : Type*} [Category* J] [Category* K] (G : J ⥤ K) :=
  (W J K).obj G

private def rowComparison {A : SimplicialObject C ⥤ ChainComplex C ℕ}
    {B : SimplicialObject D ⥤ ChainComplex D ℕ}
    (e : A ⋙ mapChains F ≅ (W C D).obj F ⋙ B) :
    whiskerSimplicial A ⋙ whiskerSimplicial (mapChains F) ≅
      postcompose F ⋙ whiskerSimplicial B :=
  (W _ _).mapIso e

/-- Compare the two raw chain constructions one simplicial direction at a time. -/
def rawDoubleComparison :
    rawDouble C ⋙ mapBicomplex F ≅ postcompose F ⋙ rawDouble D :=
  compComparison (B₁' := R (ChainComplex D ℕ)) (rowComparison F (rawMooreComparison F))
    (rawMooreComparison (mapChains F))

/-- Compare normalization in the inner and then the outer simplicial direction. -/
def normalizedDoubleComparison :
    normalizedDouble C ⋙ mapBicomplex F ≅ postcompose F ⋙ normalizedDouble D :=
  compComparison (B₁' := M (ChainComplex D ℕ)) (rowComparison F (mooreComparison F))
    (mooreComparison (mapChains F))

theorem doubleComparison_inclusion :
    Functor.whiskerRight (doubleInclusion C) (mapBicomplex F) ≫ (rawDoubleComparison F).hom =
      (normalizedDoubleComparison F).hom ≫
        Functor.whiskerLeft (postcompose F) (doubleInclusion D) := by
  refine compComparison_square (rowComparison F (mooreComparison F))
    (rowComparison F (rawMooreComparison F))
    (mooreComparison (mapChains F)) (rawMooreComparison (mapChains F))
    ((W _ _).map (L C)) (L (ChainComplex C ℕ))
    (Functor.whiskerLeft (postcompose F) ((W _ _).map (L D)))
    (L (ChainComplex D ℕ)) ?_ (mooreComparison_inclusion (mapChains F))
  simpa only [Functor.map_comp] using! (W _ _).congr_map (mooreComparison_inclusion F)

theorem doubleComparison_projection :
    Functor.whiskerRight (doubleProjection C) (mapBicomplex F) ≫
      (normalizedDoubleComparison F).hom =
    (rawDoubleComparison F).hom ≫ Functor.whiskerLeft (postcompose F) (doubleProjection D) := by
  refine compComparison_square (rowComparison F (rawMooreComparison F))
    (rowComparison F (mooreComparison F))
    (rawMooreComparison (mapChains F)) (mooreComparison (mapChains F))
    ((W _ _).map (P C)) (P (ChainComplex C ℕ))
    (Functor.whiskerLeft (postcompose F) ((W _ _).map (P D)))
    (P (ChainComplex D ℕ)) ?_ (mooreComparison_projection (mapChains F))
  simpa only [Functor.map_comp] using! (W _ _).congr_map (mooreComparison_projection F)

@[simp]
theorem rawDoubleComparison_f (X : BisimplicialObject C) (p q : ℕ) :
    (((rawDoubleComparison F).hom.app X).f p).f q = 𝟙 (F.obj (bidegreeObj C X p q)) := by
  change 𝟙 (F.obj (bidegreeObj C X p q)) ≫ 𝟙 (F.obj (bidegreeObj C X p q)) = _
  simp

section TotalComparison

variable [PreservesFiniteCoproducts F]

local notation "i" => HomologicalComplex₂.ιTotal

/-- The degreewise comparison is the map induced by the preserved coproduct. -/
private def totalDegreeComparison (K : Bicomplex C) (n : ℕ) :
    F.obj (((total C).obj K).X n) ≅ ((total D).obj ((mapBicomplex F).obj K)).X n :=
  PreservesCoproduct.iso F (fun j : Bidegree n => (K.X j.1.1).X j.1.2)

@[reassoc]
private theorem totalDegreeComparison_ι (K : Bicomplex C) (p q n : ℕ) (h : p + q = n) :
    F.map (i K down p q n h) ≫ (totalDegreeComparison F K n).hom =
      i ((mapBicomplex F).obj K) down p q n h := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfHasCoproductOfPreservesColimit F (fun j : Bidegree n => (K.X j.1.1).X j.1.2))
    (coproductIsCoproduct (fun j : Bidegree n => F.obj ((K.X j.1.1).X j.1.2)))
    ⟨⟨(p, q), h⟩⟩

omit [Abelian D] [F.Additive] in
private theorem mappedTotal_hom_ext (K : Bicomplex C) (n : ℕ) {Z : D}
    {f g : F.obj (((total C).obj K).X n) ⟶ Z}
    (h : ∀ p q (h : p + q = n), F.map (i K down p q n h) ≫ f =
        F.map (i K down p q n h) ≫ g) : f = g := by
  apply Cofan.IsColimit.hom_ext
    (isColimitOfHasCoproductOfPreservesColimit F (fun j : Bidegree n => (K.X j.1.1).X j.1.2))
  rintro ⟨⟨p, q⟩, hpq⟩
  exact h p q hpq

@[reassoc]
private theorem totalDegreeComparison_ιOrZero (K : Bicomplex C) (p q n : ℕ) :
    F.map (HomologicalComplex₂.ιTotalOrZero K down p q n) ≫
      (totalDegreeComparison F K n).hom =
      HomologicalComplex₂.ιTotalOrZero ((mapBicomplex F).obj K) down p q n := by
  by_cases h : p + q = n
  · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h, totalDegreeComparison_ι]
  · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h, F.map_zero, zero_comp]

private theorem totalDegreeComparison_comm (K : Bicomplex C) (n m : ℕ) :
    (totalDegreeComparison F K n).hom ≫
      ((total D).obj ((mapBicomplex F).obj K)).d n m =
    F.map (((total C).obj K).d n m) ≫ (totalDegreeComparison F K m).hom := by
  let K' := (mapBicomplex F).obj K
  change (totalDegreeComparison F K n).hom ≫ (HomologicalComplex₂.total K' down).d n m =
    F.map ((HomologicalComplex₂.total K down).d n m) ≫ (totalDegreeComparison F K m).hom
  apply mappedTotal_hom_ext F K n
  intro p q h
  rw [totalDegreeComparison_ι_assoc, ← Category.assoc, ← F.map_comp,
    HomologicalComplex₂.total_d K', HomologicalComplex₂.total_d K, comp_add, comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, F.map_add, add_comp]
  have mapTerm (s : ℤˣ) {p₀ q₀ p₁ q₁ : ℕ} (f : (K.X p₀).X q₀ ⟶ (K.X p₁).X q₁) :
      F.map (s • (f ≫ HomologicalComplex₂.ιTotalOrZero K down p₁ q₁ m)) ≫
        (totalDegreeComparison F K m).hom =
      s • (F.map f ≫ HomologicalComplex₂.ιTotalOrZero K' down p₁ q₁ m) := by
    change F.map ((s : ℤ) • _) ≫ _ = (s : ℤ) • _
    rw [F.map_zsmul, zsmul_comp, F.map_comp, Category.assoc, totalDegreeComparison_ιOrZero]
  change HomologicalComplex₂.d₁ K' down p q m + HomologicalComplex₂.d₂ K' down p q m = _
  exact congrArg₂ (· + ·)
    (mapTerm (ComplexShape.ε₁ down down down (p, q)) ((K.d p (down.next p)).f q)).symm
    (mapTerm (ComplexShape.ε₂ down down down (p, q)) ((K.X p).d q (down.next q))).symm

/-- An additive coproduct-preserving functor commutes with signed sum totalization. -/
def totalComparison :
    total C ⋙ mapChains F ≅ mapBicomplex F ⋙ total D :=
  NatIso.ofComponents (fun K => HomologicalComplex.Hom.isoOfComponents
    (totalDegreeComparison F K) (fun n m _ => totalDegreeComparison_comm F K n m))
    (by
      intro K K₁ φ
      ext n : 1
      change F.map ((HomologicalComplex₂.total.map φ down).f n) ≫
          (totalDegreeComparison F K₁ n).hom =
        (totalDegreeComparison F K n).hom ≫
          (HomologicalComplex₂.total.map ((mapBicomplex F).map φ) down).f n
      apply mappedTotal_hom_ext F K n
      intro p q h
      rw [← Category.assoc, ← F.map_comp, HomologicalComplex₂.ιTotal_map, F.map_comp,
        Category.assoc, totalDegreeComparison_ι, totalDegreeComparison_ι_assoc,
        HomologicalComplex₂.ιTotal_map]
      rfl)

/-- Compare raw total chains before and after an additive functor. -/
def rawTotalComparison :
    rawTotal C ⋙ mapChains F ≅ postcompose F ⋙ rawTotal D :=
  compComparison (B₁' := total D) (rawDoubleComparison F) (totalComparison F)

/-- Compare normalized total chains before and after an additive functor. -/
def normalizedTotalComparison :
    normalizedTotal C ⋙ mapChains F ≅ postcompose F ⋙ normalizedTotal D :=
  compComparison (B₁' := total D) (normalizedDoubleComparison F) (totalComparison F)

private theorem totalComparison_square {A B : BisimplicialObject C ⥤ Bicomplex C}
    {A' B' : BisimplicialObject C ⥤ Bicomplex D}
    (ea : A ⋙ mapBicomplex F ≅ A') (eb : B ⋙ mapBicomplex F ≅ B')
    (a : A ⟶ B) (a' : A' ⟶ B')
    (ha : Functor.whiskerRight a (mapBicomplex F) ≫ eb.hom = ea.hom ≫ a') :
    Functor.whiskerRight (Functor.whiskerRight a (total C)) (mapChains F) ≫
        (compComparison eb (totalComparison F)).hom =
      (compComparison ea (totalComparison F)).hom ≫ Functor.whiskerRight a' (total D) := by
  simpa only [Functor.hcomp_id] using! compComparison_square ea eb
    (totalComparison F) (totalComparison F) a (𝟙 _) a' (𝟙 _) ha (by simp)

theorem totalComparison_inclusion :
    Functor.whiskerRight (totalInclusion C) (mapChains F) ≫ (rawTotalComparison F).hom =
      (normalizedTotalComparison F).hom ≫ Functor.whiskerLeft (postcompose F) (totalInclusion D) :=
  totalComparison_square F _ _ _ _ (doubleComparison_inclusion F)

theorem totalComparison_projection :
    Functor.whiskerRight (totalProjection C) (mapChains F) ≫ (normalizedTotalComparison F).hom =
      (rawTotalComparison F).hom ≫ Functor.whiskerLeft (postcompose F) (totalProjection D) :=
  totalComparison_square F _ _ _ _ (doubleComparison_projection F)

@[reassoc]
theorem rawTotalComparison_ι (X : BisimplicialObject C) (p q n : ℕ) (h : p + q = n) :
    F.map (rawInjection C X p q n h) ≫ ((rawTotalComparison F).hom.app X).f n =
      rawInjection D ((postcompose F).obj X) p q n h := by
  change F.map (i ((rawDouble C).obj X) down p q n h) ≫
    (totalDegreeComparison F ((rawDouble C).obj X) n).hom ≫
    (HomologicalComplex₂.total.map ((rawDoubleComparison F).hom.app X) down).f n = _
  rw [totalDegreeComparison_ι_assoc, HomologicalComplex₂.ιTotal_map, rawDoubleComparison_f]
  exact Category.id_comp _

/-- The four natural comparisons, with compatibility for the split maps
and the actual summand injections. -/
theorem changeOfCategory [PreservesFiniteLimits F] :
    changeOfCategoryType F :=
  ⟨rawDiagonalComparison F, normalizedDiagonalComparison F, rawTotalComparison F,
    normalizedTotalComparison F, diagonalComparison_inclusion F, diagonalComparison_projection F,
    totalComparison_inclusion F, totalComparison_projection F, rawDiagonalComparison_f F,
    rawTotalComparison_ι F⟩

end TotalComparison

private abbrev postcomposeMap {G : C ⥤ D} (α : F ⟶ G) :
    postcompose F ⟶ postcompose G :=
  (W _ _).map ((W _ _).map α)

theorem rawDiagonalComparison_naturality {G : C ⥤ D} [G.Additive]
    (α : F ⟶ G) (X : BisimplicialObject C) :
    (α.mapHomologicalComplex down).app ((rawDiagonal C).obj X) ≫
        (rawDiagonalComparison G).hom.app X =
      (rawDiagonalComparison F).hom.app X ≫ (rawDiagonal D).map ((postcomposeMap F α).app X) := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    rawDiagonalComparison_f, rawDiagonalComparison_f]
  change α.app (bidegreeObj C X n n) ≫ 𝟙 _ = 𝟙 _ ≫ α.app (bidegreeObj C X n n)
  simp

theorem rawTotalComparison_naturality [PreservesFiniteCoproducts F]
    {G : C ⥤ D} [G.Additive] [PreservesFiniteCoproducts G]
    (α : F ⟶ G) (X : BisimplicialObject C) :
    (α.mapHomologicalComplex down).app ((rawTotal C).obj X) ≫
        (rawTotalComparison G).hom.app X =
      (rawTotalComparison F).hom.app X ≫ (rawTotal D).map ((postcomposeMap F α).app X) := by
  ext n : 1
  change α.app _ ≫ ((rawTotalComparison G).hom.app X).f n =
    ((rawTotalComparison F).hom.app X).f n ≫
      (HomologicalComplex₂.total.map ((rawDouble D).map ((postcomposeMap F α).app X)) down).f n
  apply mappedTotal_hom_ext F ((rawDouble C).obj X) n
  intro p q h
  change F.map (rawInjection C X p q n h) ≫ _ = _
  rw [α.naturality_assoc, rawTotalComparison_ι_assoc, rawTotalComparison_ι]
  change _ = HomologicalComplex₂.ιTotal ((rawDouble D).obj ((postcompose F).obj X)) down p q n h ≫ _
  rw [HomologicalComplex₂.ιTotal_map]
  rfl

private theorem comparison_naturality_of_inclusions
    {E : Type*} [Category* E] {N₁ R₁ N₂ R₂ N₁' R₁' N₂' R₂' : E}
    {i₁ : N₁ ⟶ R₁} {i₂ : N₂ ⟶ R₂} {j₁ : N₁' ⟶ R₁'} {j₂ : N₂' ⟶ R₂'}
    [Mono j₂]
    {e₁ : R₁ ⟶ R₁'} {e₂ : R₂ ⟶ R₂'} {e₁' : N₁ ⟶ N₁'} {e₂' : N₂ ⟶ N₂'}
    {a : R₁ ⟶ R₂} {b : R₁' ⟶ R₂'} {a' : N₁ ⟶ N₂} {b' : N₁' ⟶ N₂'}
    (hi₁ : i₁ ≫ e₁ = e₁' ≫ j₁) (hi₂ : i₂ ≫ e₂ = e₂' ≫ j₂)
    (ha : a' ≫ i₂ = i₁ ≫ a) (hb : b' ≫ j₂ = j₁ ≫ b)
    (h : a ≫ e₂ = e₁ ≫ b) : a' ≫ e₂' = e₁' ≫ b' := by
  apply (cancel_mono j₂).1
  rw [Category.assoc, Category.assoc, ← hi₂, reassoc_of% ha, h, ← Category.assoc, hi₁,
    Category.assoc, hb]

theorem normalizedDiagonalComparison_naturality {G : C ⥤ D} [G.Additive]
    (α : F ⟶ G) (X : BisimplicialObject C) :
    (α.mapHomologicalComplex down).app ((normalizedDiagonal C).obj X) ≫
        (normalizedDiagonalComparison G).hom.app X =
      (normalizedDiagonalComparison F).hom.app X ≫
        (normalizedDiagonal D).map ((postcomposeMap F α).app X) := by
  have hs : (diagonalInclusion D).app ((postcompose G).obj X) ≫
      (diagonalProjection D).app ((postcompose G).obj X) = 𝟙 _ :=
    congrArg (fun t => t.app ((postcompose G).obj X)) (splittings D).1
  have : IsSplitMono ((diagonalInclusion D).app ((postcompose G).obj X)) :=
    IsSplitMono.mk' ⟨_, hs⟩
  exact comparison_naturality_of_inclusions
    (congrArg (fun t => t.app X) (diagonalComparison_inclusion F))
    (congrArg (fun t => t.app X) (diagonalComparison_inclusion G))
    ((α.mapHomologicalComplex down).naturality ((diagonalInclusion C).app X)).symm
    ((diagonalInclusion D).naturality ((postcomposeMap F α).app X))
    (rawDiagonalComparison_naturality F α X)

theorem normalizedTotalComparison_naturality [PreservesFiniteCoproducts F]
    {G : C ⥤ D} [G.Additive] [PreservesFiniteCoproducts G]
    (α : F ⟶ G) (X : BisimplicialObject C) :
    (α.mapHomologicalComplex down).app ((normalizedTotal C).obj X) ≫
        (normalizedTotalComparison G).hom.app X =
      (normalizedTotalComparison F).hom.app X ≫
        (normalizedTotal D).map ((postcomposeMap F α).app X) := by
  have hs : (totalInclusion D).app ((postcompose G).obj X) ≫
      (totalProjection D).app ((postcompose G).obj X) = 𝟙 _ :=
    congrArg (fun t => t.app ((postcompose G).obj X)) (splittings D).2.2
  have : IsSplitMono ((totalInclusion D).app ((postcompose G).obj X)) :=
    IsSplitMono.mk' ⟨_, hs⟩
  exact comparison_naturality_of_inclusions
    (congrArg (fun t => t.app X) (totalComparison_inclusion F))
    (congrArg (fun t => t.app X) (totalComparison_inclusion G))
    ((α.mapHomologicalComplex down).naturality ((totalInclusion C).app X)).symm
    ((totalInclusion D).naturality ((postcomposeMap F α).app X))
    (rawTotalComparison_naturality F α X)

end ChangeOfCategory


section Evaluation

variable {J : Type*} [Category* J]

/-- Raw diagonal chains in a functor category evaluate to the actual raw
diagonal chains of each evaluated bisimplicial object. -/
def rawDiagonalEvaluation (X : BisimplicialObject (J ⥤ C)) :
    ((rawDiagonal (J ⥤ C)).obj X).asFunctor ≅ evaluatedBisimplicial X ⋙ rawDiagonal C :=
  NatIso.ofComponents (fun j => (rawDiagonalComparison ((evaluation J C).obj j)).app X)
    (fun f => rawDiagonalComparison_naturality _ ((evaluation J C).map f) X)

/-- Normalized diagonal chains commute with evaluation, naturally in the index. -/
def normalizedDiagonalEvaluation (X : BisimplicialObject (J ⥤ C)) :
    ((normalizedDiagonal (J ⥤ C)).obj X).asFunctor ≅
      evaluatedBisimplicial X ⋙ normalizedDiagonal C :=
  NatIso.ofComponents (fun j => (normalizedDiagonalComparison ((evaluation J C).obj j)).app X)
    (fun f => normalizedDiagonalComparison_naturality _ ((evaluation J C).map f) X)

/-- The raw sum total commutes with evaluation, naturally in the index. -/
def rawTotalEvaluation (X : BisimplicialObject (J ⥤ C)) :
    ((rawTotal (J ⥤ C)).obj X).asFunctor ≅ evaluatedBisimplicial X ⋙ rawTotal C :=
  NatIso.ofComponents (fun j => (rawTotalComparison ((evaluation J C).obj j)).app X)
    (fun f => rawTotalComparison_naturality _ ((evaluation J C).map f) X)

/-- The normalized sum total commutes with evaluation, naturally in the index. -/
def normalizedTotalEvaluation (X : BisimplicialObject (J ⥤ C)) :
    ((normalizedTotal (J ⥤ C)).obj X).asFunctor ≅ evaluatedBisimplicial X ⋙ normalizedTotal C :=
  NatIso.ofComponents (fun j => (normalizedTotalComparison ((evaluation J C).obj j)).app X)
    (fun f => normalizedTotalComparison_naturality _ ((evaluation J C).map f) X)

theorem evaluationComparison (J C : Type*) [Category* J] [Category* C] [Abelian C] :
    evaluationType J C :=
  fun X => ⟨⟨rawDiagonalEvaluation X⟩, ⟨normalizedDiagonalEvaluation X⟩,
    ⟨rawTotalEvaluation X⟩, ⟨normalizedTotalEvaluation X⟩⟩

end Evaluation

end KTheoryFoundations.BisimplicialNormalization
