import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.QuotientEZ
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.ProductPairs
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.TensorQuotient
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! Descent of the absolute Eilenberg–Zilber maps through the two sum quotients. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.AlexanderWhitney (productSpace productMap)
open P202Specs.EilenbergZilber (productPair tensorPair ProductHomotopy TensorHomotopy)
open P202.EilenbergZilber (comparison homotopyOfComponents relativeCompatibility)
open P202Specs.RelativeCupProduct (sumQuotient sumProjection)
open Top03Specs.TensorQuotient (absoluteTotal relativeTotal tensorQuotient
  quotientProjection tensorProjection absoluteMap relativeTotalMap)
open Top03Specs.QuotientEZ (relativeTensor)

namespace Top03.Products

universe u v
variable (R : Type u) [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance extendPreservesFiniteColimits :
    PreservesFiniteColimits ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} R)) :=
  ⟨fun _ _ _ => P202.CohomologyExcisionMV.extend_preserves_colimits _ _⟩

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

private abbrev leftInclusion (P Q : Pair.{v}) :=
  (productSubspaces P Q).leftPair.inclusion

private abbrev rightInclusion (P Q : Pair.{v}) :=
  (productSubspaces P Q).rightPair.inclusion

private def leftSubspaceIso (P Q : Pair.{v}) :
    productSpace P.sub Q.space ≅ (productSubspaces P Q).leftPair.sub :=
  TopCat.isoOfHomeo {
    toFun := fun z => ⟨(z.1.val, z.2), z.1.property⟩
    invFun := fun z => (⟨z.val.1, z.property⟩, z.val.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).subtype_mk _
    continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val) }

private def rightSubspaceIso (P Q : Pair.{v}) :
    productSpace P.space Q.sub ≅ (productSubspaces P Q).rightPair.sub :=
  P202.ThomClass.secondProductSubspaceIso P.space Q

private def productRelation (P Q : Pair.{v}) :=
  biprod.desc (chainMap R R (leftInclusion P Q)) (chainMap R R (rightInclusion P Q))

private lemma chainMap_range_comp_iso {X Y Z : TopCat.{v}} (e : X ≅ Y) (f : Y ⟶ Z)
    (n : ℕ) :
    ((chainMap R R (e.hom ≫ f)).f n).hom.range = ((chainMap R R f).f n).hom.range := by
  change (((chainFunctor R R).map (e.hom ≫ f)).f n).hom.range = _
  rw [Functor.map_comp, comp_f, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top]
  apply LinearMap.range_eq_top.mpr
  exact (ModuleCat.epi_iff_surjective _).mp (by
    change Epi (((chainFunctor R R) ⋙ eval _ _ n).map e.hom)
    infer_instance)

private lemma productRelation_range (P Q : Pair.{v}) (n : ℕ) :
    ((productRelation R P Q).f n).hom.range =
      productPair R P.space Q.space P.subspace Q.subspace n := by
  rw [productRelation, P202.RelativeCupProduct.range_biprod_desc_f]
  unfold productPair
  congr 1
  · exact (chainMap_range_comp_iso R (leftSubspaceIso P Q) (leftInclusion P Q) n).symm
  · exact (chainMap_range_comp_iso R (rightSubspaceIso P Q) (rightInclusion P Q) n).symm

private lemma tensorRelation_range (P Q : Pair.{v}) (n : ℕ) :
    ((Top03Specs.TensorQuotient.sumInclusion R P Q).f n).hom.range =
      tensorPair R P.space Q.space P.subspace Q.subspace n := by
  rw [Top03Specs.TensorQuotient.sumInclusion, P202.RelativeCupProduct.range_biprod_desc_f]
  unfold tensorPair Top03Specs.TensorQuotient.leftInclusion
    Top03Specs.TensorQuotient.rightInclusion
  erw [← P202.SingularChains.chainMap_id R R P.space,
    ← P202.SingularChains.chainMap_id R R Q.space]
  rfl

private abbrev productQuotient (P Q : Pair.{v}) := cokernel (productRelation R P Q)
private abbrev productProjection (P Q : Pair.{v}) := cokernel.π (productRelation R P Q)

private lemma range_cokernel_hom_zero {C D E F : ChainComplex (ModuleCat.{max u v} R) ℕ}
    (r : C ⟶ D) (s : E ⟶ F) (i j : ℕ) (k : D.X i ⟶ F.X j)
    (h : ((r.f i).hom.range).map k.hom ≤ (s.f j).hom.range) :
    r.f i ≫ k ≫ (cokernel.π s).f j = 0 := by
  have hs : (s.f j).hom.range = ((cokernel.π s).f j).hom.ker :=
    ((ShortComplex.cokernelSequence_exact s).map (eval _ _ j)).moduleCat_range_eq_ker
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((cokernel.π s).f j) (k (r.f i x)) = 0
  exact hs.le (h ⟨r.f i x, ⟨x, rfl⟩, rfl⟩)

private def descendMap {C D E F : ChainComplex (ModuleCat.{max u v} R) ℕ}
    (r : C ⟶ D) (s : E ⟶ F) (k : D ⟶ F)
    (h : ∀ n, ((r.f n).hom.range).map (k.f n).hom ≤ (s.f n).hom.range) :
    cokernel r ⟶ cokernel s :=
  cokernel.desc r (k ≫ cokernel.π s) (by
    apply HomologicalComplex.Hom.ext
    funext n
    exact range_cokernel_hom_zero R r s n n (k.f n) (h n))

private abbrev absAW (P Q : Pair.{v}) := (comparison R P.space Q.space).toTensor
private abbrev absShuffle (P Q : Pair.{v}) := (comparison R P.space Q.space).fromTensor

private def awNat (P Q : Pair.{v}) : productQuotient R P Q ⟶ tensorQuotient R P Q :=
  descendMap R (productRelation R P Q) (Top03Specs.TensorQuotient.sumInclusion R P Q)
    (absAW R P Q) (by
      intro n
      rw [productRelation_range, tensorRelation_range, (comparison R P.space Q.space).toTensor_f]
      obtain ⟨h, k, _, _⟩ := P202.EilenbergZilber.naturalHomotopies.{u,v} R
      exact (relativeCompatibility R h k P.space Q.space P.subspace Q.subspace n).1)

private def shuffleNat (P Q : Pair.{v}) : tensorQuotient R P Q ⟶ productQuotient R P Q :=
  descendMap R (Top03Specs.TensorQuotient.sumInclusion R P Q) (productRelation R P Q)
    (absShuffle R P Q) (by
      intro n
      rw [productRelation_range, tensorRelation_range, (comparison R P.space Q.space).fromTensor_f]
      obtain ⟨h, k, _, _⟩ := P202.EilenbergZilber.naturalHomotopies.{u,v} R
      exact (relativeCompatibility R h k P.space Q.space P.subspace Q.subspace n).2.1)

@[reassoc] private lemma awNat_projection (P Q : Pair.{v}) :
    productProjection R P Q ≫ awNat R P Q = absAW R P Q ≫ quotientProjection R P Q :=
  cokernel.π_desc _ _ _

@[reassoc] private lemma shuffleNat_projection (P Q : Pair.{v}) :
    quotientProjection R P Q ≫ shuffleNat R P Q = absShuffle R P Q ≫ productProjection R P Q :=
  cokernel.π_desc _ _ _

private abbrev extendChains := (degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} R)

private def productQuotientIso (P Q : Pair.{v}) :
    (productQuotient R P Q).extend (degreeEmbedding 0) ≅ sumQuotient R (productSubspaces P Q) :=
  PreservesCokernel.iso (extendChains R) (productRelation R P Q) ≪≫
    cokernel.mapIso _ _ ((extendChains R).mapBiprod _ _) (Iso.refl _) (by
      change (extendChains R).map (productRelation R P Q) ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact (biprod.mapBiprod_hom_desc (extendChains R) _ _
        (chainMap R R (leftInclusion P Q)) (chainMap R R (rightInclusion P Q))).symm)

@[reassoc] private lemma productQuotientIso_projection (P Q : Pair.{v}) :
    extendMap (productProjection R P Q) (degreeEmbedding 0) ≫ (productQuotientIso R P Q).hom =
      sumProjection R (productSubspaces P Q) := by
  change (extendChains R).map (productProjection R P Q) ≫
    (PreservesCokernel.iso (extendChains R) (productRelation R P Q)).hom ≫ _ = _
  rw [PreservesCokernel.π_iso_hom_assoc]
  exact (cokernel.π_desc _ _ _).trans (Category.id_comp _)

private abbrev tensorQuotientIso (P Q : Pair.{v}) :=
  (extendChains R).mapIso (TensorQuotient.tensorQuotientIso R P Q)

@[reassoc] private lemma tensorQuotientIso_projection (P Q : Pair.{v}) :
    extendMap (quotientProjection R P Q) (degreeEmbedding 0) ≫ (tensorQuotientIso R P Q).hom =
      extendMap (tensorProjection R P Q) (degreeEmbedding 0) := by
  change (extendChains R).map (quotientProjection R P Q) ≫
    (extendChains R).map (TensorQuotient.tensorQuotientIso R P Q).hom = _
  rw [← Functor.map_comp, TensorQuotient.tensorQuotientIso_projection]
  rfl

/-- The Alexander–Whitney map on the sum quotient, with the relative tensor target. -/
def quotientAW (P Q : Pair.{v}) :
    sumQuotient R (productSubspaces P Q) ⟶ relativeTensor R P Q :=
  (productQuotientIso R P Q).inv ≫ extendMap (awNat R P Q) (degreeEmbedding 0) ≫
    (tensorQuotientIso R P Q).hom

/-- The oriented shuffle on the relative tensor total, with the sum quotient target. -/
def quotientShuffle (P Q : Pair.{v}) :
    relativeTensor R P Q ⟶ sumQuotient R (productSubspaces P Q) :=
  (tensorQuotientIso R P Q).inv ≫ extendMap (shuffleNat R P Q) (degreeEmbedding 0) ≫
    (productQuotientIso R P Q).hom

@[reassoc] theorem quotientAW_projection (P Q : Pair.{v}) :
    sumProjection R (productSubspaces P Q) ≫ quotientAW R P Q =
      extendMap (comparison R P.space Q.space).toTensor (degreeEmbedding 0) ≫
        extendMap (tensorProjection R P Q) (degreeEmbedding 0) := by
  have h := congrArg (fun f => extendMap f (degreeEmbedding 0)) (awNat_projection R P Q)
  simp only [extendMap_comp] at h
  rw [← productQuotientIso_projection, quotientAW, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% h, tensorQuotientIso_projection]

@[reassoc] theorem quotientShuffle_projection (P Q : Pair.{v}) :
    extendMap (tensorProjection R P Q) (degreeEmbedding 0) ≫ quotientShuffle R P Q =
      extendMap (comparison R P.space Q.space).fromTensor (degreeEmbedding 0) ≫
        sumProjection R (productSubspaces P Q) := by
  have h := congrArg (fun f => extendMap f (degreeEmbedding 0)) (shuffleNat_projection R P Q)
  simp only [extendMap_comp] at h
  rw [← tensorQuotientIso_projection, quotientShuffle, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% h, productQuotientIso_projection]

private lemma absoluteMap_eq {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    absoluteMap R f g = P202.AlexanderWhitney.tensorChainMap R f.map g.map := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact TensorQuotient.absolute_map R f g n

private lemma tensorProjection_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    absoluteMap R f g ≫ tensorProjection R P' Q' =
      tensorProjection R P Q ≫ relativeTotalMap R f g := by
  rw [← TensorQuotient.tensorQuotientIso_projection R P' Q',
    ← TensorQuotient.tensorQuotientMap_projection_assoc,
    TensorQuotient.tensorQuotientIso_natural, ← Category.assoc,
    TensorQuotient.tensorQuotientIso_projection]

private lemma extendedTensorProjection_epi (P Q : Pair.{v}) :
    Epi (extendMap (tensorProjection R P Q) (degreeEmbedding 0)) := by
  rw [← tensorQuotientIso_projection]
  have : Epi ((extendChains R).map (quotientProjection R P Q)) :=
    (epi_comp_iff_of_isIso _ (PreservesCokernel.iso (extendChains R)
      (Top03Specs.TensorQuotient.sumInclusion R P Q)).hom).mp (by
        rw [PreservesCokernel.π_iso_hom]
        infer_instance)
  change Epi ((extendChains R).map (quotientProjection R P Q) ≫ (tensorQuotientIso R P Q).hom)
  infer_instance

theorem quotientAW_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    P202.RelativeCupProduct.sumChainMap R (productPairMap f g) ≫ quotientAW R P' Q' =
      quotientAW R P Q ≫ extendMap (relativeTotalMap R f g) (degreeEmbedding 0) := by
  apply (cancel_epi (sumProjection R (productSubspaces P Q))).mp
  rw [P202.RelativeCupProduct.sumProjection_map_assoc, quotientAW_projection,
    quotientAW_projection_assoc]
  have ha := congrArg (fun m => extendMap m (degreeEmbedding 0))
    (P202.EilenbergZilber.comparison_toTensor_natural R f.map g.map)
  have ht := congrArg (fun m => extendMap m (degreeEmbedding 0))
    (tensorProjection_natural R f g)
  simp only [extendMap_comp, absoluteMap_eq] at ha ht
  change extendMap (chainMap R R (productMap f.map g.map)) (degreeEmbedding 0) ≫
      extendMap (absAW R P' Q') (degreeEmbedding 0) ≫
      extendMap (tensorProjection R P' Q') (degreeEmbedding 0) = _
  rw [reassoc_of% ha, ht]

theorem quotientShuffle_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    extendMap (relativeTotalMap R f g) (degreeEmbedding 0) ≫ quotientShuffle R P' Q' =
      quotientShuffle R P Q ≫ P202.RelativeCupProduct.sumChainMap R (productPairMap f g) := by
  let := extendedTensorProjection_epi R P Q
  apply (cancel_epi (extendMap (tensorProjection R P Q) (degreeEmbedding 0))).mp
  have ha := congrArg (fun m => extendMap m (degreeEmbedding 0))
    (P202.EilenbergZilber.comparison_fromTensor_natural R f.map g.map)
  have ht := congrArg (fun m => extendMap m (degreeEmbedding 0))
    (tensorProjection_natural R f g)
  simp only [extendMap_comp, absoluteMap_eq] at ha ht
  rw [← reassoc_of% ht, quotientShuffle_projection, reassoc_of% ha,
    quotientShuffle_projection_assoc, P202.RelativeCupProduct.sumProjection_map]
  rfl

private def descendHomotopy {A C : ChainComplex (ModuleCat.{max u v} R) ℕ}
    (r : A ⟶ C) {f g : C ⟶ C} {f' g' : cokernel r ⟶ cokernel r}
    (h : Homotopy f g)
    (hf : cokernel.π r ≫ f' = f ≫ cokernel.π r)
    (hg : cokernel.π r ≫ g' = g ≫ cokernel.π r)
    (hh : ∀ i, ((r.f i).hom.range).map (h.hom i (i+1)).hom ≤ (r.f (i+1)).hom.range) :
    Homotopy f' g' := by
  have hz (i j : ℕ) : r.f i ≫ h.hom i j ≫ (cokernel.π r).f j = 0 := by
    by_cases hij : i + 1 = j
    · subst j
      exact range_cokernel_hom_zero R r r i (i+1) (h.hom i (i+1)) (hh i)
    · rw [h.zero i j hij, zero_comp, comp_zero]
  let k (i j : ℕ) : (cokernel r).X i ⟶ (cokernel r).X j :=
    (PreservesCokernel.iso (eval _ _ i) r).hom ≫
      cokernel.desc (r.f i) (h.hom i j ≫ (cokernel.π r).f j) (hz i j)
  have hk (i j : ℕ) : (cokernel.π r).f i ≫ k i j = h.hom i j ≫ (cokernel.π r).f j := by
    change (eval _ _ i).map (cokernel.π r) ≫ _ ≫ _ = _
    rw [PreservesCokernel.π_iso_hom_assoc]
    exact cokernel.π_desc _ _ _
  refine { hom := k, zero := ?_, comm := ?_ }
  · intro i j hij
    apply (cancel_epi ((cokernel.π r).f i)).mp
    rw [hk, h.zero i j hij, zero_comp, comp_zero]
  · intro i
    have hd : (cokernel.π r).f i ≫ dNext i k =
        dNext i h.hom ≫ (cokernel.π r).f i := by
      rw [← dNext_comp_left, ← dNext_comp_right]
      exact congrArg (dNext i) (funext fun a => funext fun b => hk a b)
    have hp : (cokernel.π r).f i ≫ prevD i k =
        prevD i h.hom ≫ (cokernel.π r).f i := by
      rw [← prevD_comp_left, ← prevD_comp_right]
      exact congrArg (prevD i) (funext fun a => funext fun b => hk a b)
    have hf' := congrArg (fun m => m.f i) hf
    have hg' := congrArg (fun m => m.f i) hg
    simp only [comp_f] at hf' hg'
    apply (cancel_epi ((cokernel.π r).f i)).mp
    rw [hf', Preadditive.comp_add, Preadditive.comp_add, hd, hp, hg',
      ← Preadditive.add_comp, ← Preadditive.add_comp, ← h.comm]

private def equivalenceNat (P Q : Pair.{v}) :
    HomotopyEquiv (productQuotient R P Q) (tensorQuotient R P Q) := by
  let families := P202.EilenbergZilber.naturalHomotopies.{u,v} R
  let h := families.choose
  let k := families.choose_spec.choose
  refine ⟨awNat R P Q, shuffleNat R P Q, ?_, ?_⟩
  · refine descendHomotopy R (productRelation R P Q)
      (P202.EilenbergZilber.productHomotopy R h P.space Q.space) ?_ ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    · simp only [awNat_projection_assoc, shuffleNat_projection, Category.assoc]
    · intro i
      simp only [P202.EilenbergZilber.productHomotopy, homotopyOfComponents,
        eqToHom_refl, Category.comp_id]
      rw [productRelation_range, productRelation_range]
      exact (relativeCompatibility R h k P.space Q.space P.subspace Q.subspace i).2.2.1
  · refine descendHomotopy R (Top03Specs.TensorQuotient.sumInclusion R P Q)
      (P202.EilenbergZilber.tensorHomotopy R k P.space Q.space) ?_ ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    · simp only [shuffleNat_projection_assoc, awNat_projection, Category.assoc]
    · intro i
      simp only [P202.EilenbergZilber.tensorHomotopy, homotopyOfComponents,
        eqToHom_refl, Category.comp_id]
      rw [tensorRelation_range, tensorRelation_range]
      exact (relativeCompatibility R h k P.space Q.space P.subspace Q.subspace i).2.2.2

/-- The actual descended maps are inverse up to chain homotopy. -/
def quotientEZEquiv (P Q : Pair.{v}) :
    HomotopyEquiv (sumQuotient R (productSubspaces P Q)) (relativeTensor R P Q) where
  hom := quotientAW R P Q
  inv := quotientShuffle R P Q
  homotopyHomInvId := by
    have h := (equivalenceNat R P Q).homotopyHomInvId.extend (degreeEmbedding 0)
    have h' : Homotopy
        (extendMap (awNat R P Q) (degreeEmbedding 0) ≫
          extendMap (shuffleNat R P Q) (degreeEmbedding 0)) (𝟙 _) := by
      simpa only [equivalenceNat, extendMap_comp, extendMap_id] using h
    simpa only [quotientAW, quotientShuffle, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id] using!
      ((h'.compRightId (productQuotientIso R P Q).hom).compLeft (productQuotientIso R P Q).inv)
  homotopyInvHomId := by
    have h := (equivalenceNat R P Q).homotopyInvHomId.extend (degreeEmbedding 0)
    have h' : Homotopy
        (extendMap (shuffleNat R P Q) (degreeEmbedding 0) ≫
          extendMap (awNat R P Q) (degreeEmbedding 0)) (𝟙 _) := by
      simpa only [equivalenceNat, extendMap_comp, extendMap_id] using h
    simpa only [quotientAW, quotientShuffle, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id] using!
      ((h'.compRightId (tensorQuotientIso R P Q).hom).compLeft (tensorQuotientIso R P Q).inv)

theorem quotientEZ_exists : Top03Specs.QuotientEZ.comparison_type.{u,v} := by
  intro R _
  exact ⟨{
    aw := quotientAW R
    shuffle := quotientShuffle R
    aw_projection := quotientAW_projection R
    shuffle_projection := quotientShuffle_projection R
    aw_natural := quotientAW_natural R
    shuffle_natural := quotientShuffle_natural R
    aw_shuffle := fun P Q => (quotientEZEquiv R P Q).homotopyHomInvId
    shuffle_aw := fun P Q => (quotientEZEquiv R P Q).homotopyInvHomId }⟩

end Top03.Products
