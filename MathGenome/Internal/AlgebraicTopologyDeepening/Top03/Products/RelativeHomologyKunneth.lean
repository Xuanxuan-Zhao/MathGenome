import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeHomologyKunneth
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.AlgebraicTensorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

open CategoryTheory
open scoped TensorProduct DirectSum
open P202Specs.SingularChains (chainFunctor degreeEmbedding)
open P202Specs.RelativeSingularChains
open P202.Homology.CoefficientExtension
  (ordinaryRelativeExtensionIso ordinaryRelativeHomologyIso_natural)
open Top03.Products.Expected (productPairMap)
open Top03Specs.HomologyCrossProduct
  (unionPair nonnegativeChains homologyIso shuffleNonnegative tensorEntry)
open Top03Specs.RelativeHomologyKunneth
open Top03Specs.QuotientEZ (Comparison)
open Top03Specs.RelativeEZ (Result relativeShuffle)
open Top03Specs.TensorQuotient (relativeTotal relativeTotalMap)
open P103.Specs.Ch10.Complexes
open P103.Specs.Ch11.TorBalance
open P103.Specs.Ch11.KunnethSequence
open P103.Specs.Ch11.KunnethFreeSplitting
open P103.Specs.Ch11.ExtTorDefinitions
open Top03.Products.AlgebraicTensorComparisonSpec
open Top03.Products.AlgebraicTensorComparison
open P202.TopologicalKunneth
  (quotientCyclesEquiv quotientCyclesEquiv_val quotientHomologyEquiv
    quotientHomologyEquiv_natural torCongr torCongr_natural torCongr_scalar
    transportAdditiveMap transportAdditiveSplitting transportNatural)

namespace Top03.Products.RelativeKunnethProof

universe u v
variable (R : Type u) [CommRing R]

local notation "C" => nonnegativeChains R
local notation "Cᵣ" => fun P => commRightOrdinaryComplex (C P)
private abbrev relMap {P P' : Pair.{v}} (f : P ⟶ P') := relativeMap (chainFunctor R R) f
local notation "F" => relMap R

private theorem terms_free (P : Pair.{v}) (n : ℕ) : Module.Free R ((C P).X n) := by
  obtain ⟨b, _⟩ := P202.RelativeSingularChains.quotient_basis R P n
  exact Module.Free.of_basis b

private theorem right_terms_free (P : Pair.{v}) (n : ℕ) :
    Module.Free Rᵐᵒᵖ ((Cᵣ P).X n) := by
  letI := terms_free R P n
  let σ : R →+* Rᵐᵒᵖ := (RingEquiv.toOpposite R).toRingHom
  let τ : Rᵐᵒᵖ →+* R := (RingEquiv.toOpposite R).symm.toRingHom
  letI : RingHomInvPair σ τ := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
  letI : RingHomInvPair τ σ := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R).symm
  let e : LinearEquiv σ (σ' := τ) ((C P).X n) ((Cᵣ P).X n) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Free.of_equiv e

private def algebraicModels (P : Pair.{v}) : HomologyModels (Cᵣ P) :=
  fun n => P103.Ch11.ExtTorDefinitions.resolutionFamily Rᵐᵒᵖ
    (ModuleCat.of Rᵐᵒᵖ (Homology (Cᵣ P) n))

private def relativeModels : Models.{u,v} R :=
  fun P n => P103.Ch11.ExtTorDefinitions.resolutionFamily Rᵐᵒᵖ
    ((commRightFunctor R).obj (H R P n))

private def algebraicSequence [IsDomain R] [IsPrincipalIdealRing R]
    (P Q : Pair.{v}) (n : ℕ) :
    NormalizedDegreeSequence (Cᵣ P) (C Q) (algebraicModels R P) n :=
  Classical.choice (P103.Ch11.KunnethSequence.right_sequence R (Cᵣ P)
    (P103.Ch11.KunnethFreeSplitting.free_flat_terms_boundaries (Cᵣ P)
      (right_terms_free R P)) (C Q) (algebraicModels R P) n)

private theorem homologyIso_natural {P P' : Pair.{v}} (f : P ⟶ P') (n : ℕ) :
    (relativeHomologyFunctor R R (n : ℤ)).map f ≫ (homologyIso R P' n).hom =
      (homologyIso R P n).hom ≫ HomologicalComplex.homologyMap (F f) n :=
  ordinaryRelativeHomologyIso_natural R R f n

private theorem homologyIso_inv_natural {P P' : Pair.{v}} (f : P ⟶ P') (n : ℕ) :
    HomologicalComplex.homologyMap (F f) n ≫ (homologyIso R P' n).inv =
      (homologyIso R P n).inv ≫ (relativeHomologyFunctor R R (n : ℤ)).map f := by
  apply (cancel_mono (homologyIso R P' n).hom).mp
  apply (cancel_epi (homologyIso R P n).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  exact (homologyIso_natural R f n).symm

private def actualTensorIso (P Q : Pair.{v}) (n : ℕ) :
    HomologyTensorSum (C P) (C Q) n ≃ₗ[R] TensorSum R P Q n :=
  DirectSum.congrLinearEquiv fun i : Diagonal n =>
    TensorProduct.congr (homologyIso R P i.val.1).symm.toLinearEquiv
      (homologyIso R Q i.val.2).symm.toLinearEquiv

private def tensorEquiv (P Q : Pair.{v}) (n : ℕ) :
    TensorDiagonal (Cᵣ P) (C Q) n ≃+ TensorSum R P Q n :=
  (tensorDiagonalEquiv (C P) (C Q) n).toAddEquiv.trans
    (actualTensorIso R P Q n).toAddEquiv

private theorem tensorEquiv_scalar (P Q : Pair.{v}) (n : ℕ) (r : R)
    (x : TensorDiagonal (Cᵣ P) (C Q) n) :
    tensorEquiv R P Q n (tensorDiagonalMap (𝟙 (Cᵣ P)) (scalarChainMap (C Q) r) n x) =
      r • tensorEquiv R P Q n x := by
  change actualTensorIso R P Q n (tensorDiagonalEquiv (C P) (C Q) n _) = _
  rw [tensorDiagonalEquiv_scalar, map_smul]
  rfl

private theorem degreeCast (n : ℕ) : (degreeEmbedding 0).f n = (n : ℤ) := by
  simp [degreeEmbedding]

private def extendedHomologyIso (P Q : Pair.{v}) (n : ℕ) :=
  (relativeTotal R P Q).extendHomologyIso (degreeEmbedding 0) (degreeCast n)

private def shuffleIso (e : Comparison.{u,v} R) (he : Result R e)
    (P Q : OpenPair.{v}) (n : ℕ) :
    (relativeTotal R P.val Q.val).homology n ≅ H R (unionPair P.val Q.val) n := by
  letI : IsIso (HomologicalComplex.homologyMap (relativeShuffle R e P.val Q.val) (n : ℤ)) :=
    (he.shuffle_isomorphisms P.val Q.val P.property Q.property (n : ℤ)).1
  exact (extendedHomologyIso R P.val Q.val n).symm ≪≫
    asIso (HomologicalComplex.homologyMap (relativeShuffle R e P.val Q.val) (n : ℤ))

private theorem shuffleIso_hom (e : Comparison.{u,v} R) (he : Result R e)
    (P Q : OpenPair.{v}) (n : ℕ) :
    (shuffleIso R e he P Q n).hom =
      HomologicalComplex.homologyMap (shuffleNonnegative R e P.val Q.val) n ≫
        (homologyIso R (unionPair P.val Q.val) n).inv := by
  apply (cancel_epi (extendedHomologyIso R P.val Q.val n).hom).mp
  apply (cancel_mono (homologyIso R (unionPair P.val Q.val) n).hom).mp
  simp only [shuffleIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  change HomologicalComplex.homologyMap (relativeShuffle R e P.val Q.val) (n : ℤ) ≫
    (HomologicalComplex.homologyMap (ordinaryRelativeExtensionIso R R (unionPair P.val Q.val)).hom
      (n : ℤ) ≫ ((C (unionPair P.val Q.val)).extendHomologyIso (degreeEmbedding 0) (degreeCast n)).hom) = _
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp]
  have hs : HomologicalComplex.extendMap (shuffleNonnegative R e P.val Q.val) (degreeEmbedding 0) =
      relativeShuffle R e P.val Q.val ≫
        (ordinaryRelativeExtensionIso R R (unionPair P.val Q.val)).hom :=
    ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} R)).map_preimage _
  rw [← hs]
  exact HomologicalComplex.extendHomologyIso_hom_naturality _ _ (degreeCast n)

private theorem shuffleIso_natural (e : Comparison.{u,v} R) (he : Result R e)
    {P P' Q Q' : OpenPair.{v}} (f : P.val ⟶ P'.val) (g : Q.val ⟶ Q'.val) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeTotalMap R f g) n ≫ (shuffleIso R e he P' Q' n).hom =
      (shuffleIso R e he P Q n).hom ≫
        (relativeHomologyFunctor R R (n : ℤ)).map (productPairMap f g).unionMap := by
  apply (cancel_epi (extendedHomologyIso R P.val Q.val n).hom).mp
  have hn :
      (extendedHomologyIso R P.val Q.val n).hom ≫
        HomologicalComplex.homologyMap (relativeTotalMap R f g) n =
      HomologicalComplex.homologyMap (HomologicalComplex.extendMap (relativeTotalMap R f g)
        (degreeEmbedding 0)) (n : ℤ) ≫ (extendedHomologyIso R P'.val Q'.val n).hom :=
    (HomologicalComplex.extendHomologyIso_hom_naturality _ _ (degreeCast n)).symm
  rw [← Category.assoc, hn]
  simp only [shuffleIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact (he.shuffle_natural f g).homology (n : ℤ)

private def middleEquiv (e : Comparison.{u,v} R) (he : Result R e)
    (P Q : OpenPair.{v}) (n : ℕ) :
    Homology (BalancedTotal R (C P.val) (C Q.val)) n ≃+ H R (unionPair P.val Q.val) n :=
  (totalHomology (totalIso (C P.val) (C Q.val)) n).toAddEquiv.trans
    (shuffleIso R e he P Q n).toLinearEquiv.toAddEquiv

private theorem middleEquiv_scalar (e : Comparison.{u,v} R) (he : Result R e)
    (P Q : OpenPair.{v}) (n : ℕ) (r : R) (x : Homology (BalancedTotal R (C P.val) (C Q.val)) n) :
    middleEquiv R e he P Q n (totalScalar (Cᵣ P.val) (C Q.val) n r x) =
      r • middleEquiv R e he P Q n x := by
  change (shuffleIso R e he P Q n).hom.hom (totalHomology _ n _) = _
  rw [totalHomology_scalar, map_smul]
  rfl

private theorem middleEquiv_natural (e : Comparison.{u,v} R) (he : Result R e)
    {P P' Q Q' : OpenPair.{v}} (f : P.val ⟶ P'.val) (g : Q.val ⟶ Q'.val) (n : ℕ)
    (x : Homology (BalancedTotal R (C P.val) (C Q.val)) n) :
    middleEquiv R e he P' Q' n (homologyMap (mapBalancedTotal (F f) (F g)) n x) =
      hMap R (productPairMap f g).unionMap n (middleEquiv R e he P Q n x) := by
  change (shuffleIso R e he P' Q' n).hom (totalHomology _ n _) = _
  rw [totalHomology_natural]
  exact congrArg (fun φ => φ (totalHomology (totalIso (C P.val) (C Q.val)) n x))
    (shuffleIso_natural R e he f g n)

private def rightActualIso (P : Pair.{v}) (n : ℕ) :
    ModuleCat.of Rᵐᵒᵖ (Homology (Cᵣ P) n) ≅ (commRightFunctor R).obj (H R P n) :=
  rightHomology (C P) n ≪≫ (commRightFunctor R).mapIso (homologyIso R P n).symm

private def leftActualIso (Q : Pair.{v}) (n : ℕ) :
    ModuleCat.of R (Homology (C Q) n) ≅ H R Q n :=
  (quotientHomologyEquiv R (C Q) n).toModuleIso ≪≫ (homologyIso R Q n).symm

private theorem rightActualIso_natural {P P' : Pair.{v}} (f : P ⟶ P') (n : ℕ) :
    ModuleCat.ofHom (homologyMap (commRightOrdinaryMap (F f)) n) ≫ (rightActualIso R P' n).hom =
      (rightActualIso R P n).hom ≫ (commRightFunctor R).map
        ((relativeHomologyFunctor R R (n : ℤ)).map f) := by
  simp only [rightActualIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, rightHomology_natural, Category.assoc, ← Functor.map_comp,
    homologyIso_inv_natural, Functor.map_comp, Category.assoc]

private theorem leftActualIso_natural {Q Q' : Pair.{v}} (g : Q ⟶ Q') (n : ℕ) :
    ModuleCat.ofHom (homologyMap (F g) n) ≫ (leftActualIso R Q' n).hom =
      (leftActualIso R Q n).hom ≫ (relativeHomologyFunctor R R (n : ℤ)).map g := by
  have h : ModuleCat.ofHom (homologyMap (F g) n) ≫
      (quotientHomologyEquiv R (C Q') n).toModuleIso.hom =
      (quotientHomologyEquiv R (C Q) n).toModuleIso.hom ≫
        HomologicalComplex.homologyMap (F g) n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact quotientHomologyEquiv_natural R (C Q) n (F g)
  simp only [leftActualIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, h, Category.assoc, homologyIso_inv_natural, Category.assoc]

private def torComponent (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : Pair.{v}) (i : ℕ × ℕ) :
    TorTerm (Cᵣ P) (C Q) (algebraicModels R P) i ≃ₗ[ℤ] TorSummand R M P Q i :=
  torCongr R T (B := ModuleCat.of R (Homology (C Q) i.2)) (B' := H R Q i.2)
    (algebraicModels R P i.1) (M P i.1) (rightActualIso R P i.1) (leftActualIso R Q i.2)

private def torEquiv (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : Pair.{v}) (n : ℕ) :
    TorDiagonal (Cᵣ P) (C Q) (algebraicModels R P) n ≃+ TorSum R M T P Q n :=
  (DirectSum.congrLinearEquiv fun i : TailDiagonal n => torComponent R M T P Q i.val).toAddEquiv

private theorem torEquiv_natural (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') (n : ℕ)
    (x : TorDiagonal (Cᵣ P) (C Q) (algebraicModels R P) n) :
    torEquiv R M T P' Q' n (torDiagonalMap (commRightOrdinaryMap (F f)) (F g)
      (algebraicModels R P) (algebraicModels R P') T n x) =
      torSumMap R M T f g n (torEquiv R M T P Q n x) := by
  unfold TorSum
  ext i
  exact torCongr_natural R T
    (algebraicModels R P i.val.1) (algebraicModels R P' i.val.1) (M P i.val.1) (M P' i.val.1)
    (rightActualIso R P i.val.1) (rightActualIso R P' i.val.1)
    (leftActualIso R Q i.val.2) (leftActualIso R Q' i.val.2)
    _ _ _ _ (rightActualIso_natural R f i.val.1) (leftActualIso_natural R g i.val.2) (x i)

private theorem torEquiv_scalar (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : Pair.{v}) (n : ℕ) (r : R)
    (x : TorDiagonal (Cᵣ P) (C Q) (algebraicModels R P) n) :
    torEquiv R M T P Q n (torScalar (Cᵣ P) (C Q) (algebraicModels R P) T n r x) =
      r • torEquiv R M T P Q n x := by
  letI (i : TailDiagonal n) : Module R (TorSummand R M P Q i.val) :=
    torModule T (M P i.val.1) (H R Q i.val.2)
  unfold TorSum
  ext i
  change torComponent R M T P Q i.val
    (T.map (algebraicModels R P i.val.1) (algebraicModels R P i.val.1)
      (ModuleCat.ofHom (homologyMap (𝟙 (Cᵣ P)) i.val.1))
      (ModuleCat.ofHom (homologyMap (scalarChainMap (C Q) r) i.val.2))
      (x i)) = r • torComponent R M T P Q i.val (x i)
  have hid : homologyMap (𝟙 (Cᵣ P)) i.val.1 = LinearMap.id :=
    P103.Ch10.Complexes.homologyMap_id (Cᵣ P) i.val.1
  have hsm : homologyMap (scalarChainMap (C Q) r) i.val.2 = r • LinearMap.id :=
    P103.Ch11.KunnethFreeSplitting.homologyMap_scalar (C Q) i.val.2 r
  rw [hid, hsm]
  exact torCongr_scalar R T (algebraicModels R P i.val.1) (M P i.val.1)
    (rightActualIso R P i.val.1) (leftActualIso R Q i.val.2) r (x i)

private theorem tail_zero (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : Pair.{v}) : Subsingleton (TorSum R M T P Q 0) := by
  letI : IsEmpty (TailDiagonal 0) := ⟨fun i => by have := i.property; omega⟩
  unfold TorSum
  infer_instance

private theorem tensorEquiv_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q')
    (n : ℕ) (z : TensorDiagonal (Cᵣ P) (C Q) n) :
    tensorEquiv R P' Q' n (tensorDiagonalMap (commRightOrdinaryMap (F f)) (F g) n z) =
      tensorSumMap R f g n (tensorEquiv R P Q n z) := by
  change actualTensorIso R P' Q' n (tensorDiagonalEquiv (C P') (C Q') n _) =
    tensorSumMap R f g n (actualTensorIso R P Q n (tensorDiagonalEquiv (C P) (C Q) n z))
  rw [tensorDiagonalEquiv_natural]
  generalize tensorDiagonalEquiv (C P) (C Q) n z = x
  ext i
  change TensorProduct.map (homologyIso R P' i.val.1).inv.hom
      (homologyIso R Q' i.val.2).inv.hom
      (TensorProduct.map (HomologicalComplex.homologyMap (F f) i.val.1).hom
        (HomologicalComplex.homologyMap (F g) i.val.2).hom (x i)) =
    TensorProduct.map (hMap R f i.val.1) (hMap R g i.val.2)
      (TensorProduct.map (homologyIso R P i.val.1).inv.hom
        (homologyIso R Q i.val.2).inv.hom (x i))
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp]
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, homologyIso_inv_natural, homologyIso_inv_natural]
  rfl

private theorem tensorDiagonal_scalar_map
    {K : RightComplex.{u,max u v} R} {L : LeftComplex.{u,max u v} R} (n : ℕ) (r : R) :
    tensorDiagonalMap (𝟙 K) (scalarChainMap L r) n = tensorScalarDiagonal K L n r := by
  unfold tensorDiagonalMap tensorScalarDiagonal
  congr 1
  funext i
  have hid : homologyMap (𝟙 K) i.val.1 = LinearMap.id :=
    P103.Ch10.Complexes.homologyMap_id K i.val.1
  have hsm : homologyMap (scalarChainMap L r) i.val.2 = r • LinearMap.id :=
    P103.Ch11.KunnethFreeSplitting.homologyMap_scalar L i.val.2 r
  rw [hid, hsm]
  rfl

private theorem α_scalar {K : RightComplex.{u,max u v} R} {L : LeftComplex.{u,max u v} R}
    {M : HomologyModels K} (T : TorMaps.{u,max u v,max u v} R 1)
    {n : ℕ} (S : NormalizedDegreeSequence K L M n)
    (r : R) (x : TensorDiagonal K L n) :
    S.α (tensorDiagonalMap (𝟙 K) (scalarChainMap L r) n x) =
      totalScalar K L n r (S.α x) := by
  obtain ⟨σ, hσ, _, _, _, hα, _⟩ :=
    (P103.Ch11.KunnethSequence.scalar_compatibility R).1 K L M T n S r
  have h : σ = scalarChainMap L r := by
    ext q : 1
    exact ModuleCat.hom_ext (LinearMap.ext (hσ q))
  rw [h] at hα
  rw [tensorDiagonal_scalar_map]
  exact (LinearMap.congr_fun hα x).symm

private theorem β_scalar (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : Pair.{v}) (n : ℕ) (S : NormalizedDegreeSequence (Cᵣ P) (C Q) (algebraicModels R P) n)
    (r : R) (x : Homology (BalancedTotal R (C P) (C Q)) n) :
    S.β (totalScalar (Cᵣ P) (C Q) n r x) =
      torScalar (Cᵣ P) (C Q) (algebraicModels R P) T n r (S.β x) :=
  (LinearMap.congr_fun (P103.Ch11.KunnethSequence.normalized_natural R
    (Cᵣ P) (Cᵣ P) (C Q) (C Q) (𝟙 (Cᵣ P)) (scalarChainMap (C Q) r)
    (algebraicModels R P) (algebraicModels R P) T n S S).2 x).symm

private def α (e : Comparison.{u,v} R) (he : Result R e) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : OpenPair.{v}) (n : ℕ)
    (S : NormalizedDegreeSequence (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) n) :
    TensorSum R P.val Q.val n →ₗ[R] H R (unionPair P.val Q.val) n :=
  transportAdditiveMap R
    (A := TensorDiagonal (Cᵣ P.val) (C Q.val) n)
    (B := Homology (BalancedTotal R (C P.val) (C Q.val)) n)
    S.α.toAddMonoidHom (tensorEquiv R P.val Q.val n)
    (middleEquiv R e he P Q n)
    (fun r => (tensorDiagonalMap (𝟙 (Cᵣ P.val)) (scalarChainMap (C Q.val) r) n).toAddMonoidHom)
    (fun r => (totalScalar (Cᵣ P.val) (C Q.val) n r).toAddMonoidHom)
    (tensorEquiv_scalar R P.val Q.val n) (middleEquiv_scalar R e he P Q n)
    (α_scalar R T S)

private def β (e : Comparison.{u,v} R) (he : Result R e)
    (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : OpenPair.{v}) (n : ℕ)
    (S : NormalizedDegreeSequence (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) n) :
    H R (unionPair P.val Q.val) n →ₗ[R] TorSum R M T P.val Q.val n :=
  transportAdditiveMap R
    (A := Homology (BalancedTotal R (C P.val) (C Q.val)) n)
    (B := TorDiagonal (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) n)
    S.β.toAddMonoidHom (middleEquiv R e he P Q n)
    (torEquiv R M T P.val Q.val n)
    (fun r => (totalScalar (Cᵣ P.val) (C Q.val) n r).toAddMonoidHom)
    (fun r => (torScalar (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) T n r).toAddMonoidHom)
    (middleEquiv_scalar R e he P Q n) (torEquiv_scalar R M T P.val Q.val n)
    (β_scalar R T P.val Q.val n S)

private theorem splits [IsDomain R] [IsPrincipalIdealRing R]
    (e : Comparison.{u,v} R) (he : Result R e)
    (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : OpenPair.{v}) (n : ℕ)
    (S : NormalizedDegreeSequence (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) n) :
    ∃ s : TorSum R M T P.val Q.val n →ₗ[R] H R (unionPair P.val Q.val) n,
      (β R e he M T P Q n S).comp s = LinearMap.id := by
  obtain ⟨s, hs, hs_scalar⟩ := (P103.Ch11.KunnethFreeSplitting.scalar_splitting R
    (Cᵣ P.val) (C Q.val) (right_terms_free R P.val) (terms_free R Q.val)
    (algebraicModels R P.val) n T).2 S
  exact transportAdditiveSplitting R S.β.toAddMonoidHom (middleEquiv R e he P Q n)
    (torEquiv R M T P.val Q.val n)
    (fun r => (totalScalar (Cᵣ P.val) (C Q.val) n r).toAddMonoidHom)
    (fun r => (torScalar (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) T n r).toAddMonoidHom)
    (middleEquiv_scalar R e he P Q n) (torEquiv_scalar R M T P.val Q.val n)
    (β_scalar R T P.val Q.val n S) s.toAddMonoidHom
    (fun x => LinearMap.congr_fun hs x) (fun r x => (LinearMap.congr_fun (hs_scalar r) x).symm)

private theorem tensorEquiv_class (P Q : Pair.{v}) (p q : ℕ)
    (a : cycles (Cᵣ P) p) (b : cycles (C Q) q) :
    tensorEquiv R P Q (p + q)
      (DirectSum.lof ℤ _ _ (⟨(p,q), rfl⟩ : Diagonal (p+q))
        (P103.BalancedTensor.tmul R (homologyClass _ p a) (homologyClass _ q b))) =
      DirectSum.lof R _ _ (⟨(p,q), rfl⟩ : Diagonal (p+q))
        ((rightActualIso R P p).hom (homologyClass _ p a) ⊗ₜ[R]
          (leftActualIso R Q q).hom (homologyClass _ q b)) := by
  classical
  change actualTensorIso R P Q (p+q) (tensorDiagonalEquiv (C P) (C Q) (p+q) _) = _
  rw [tensorDiagonalEquiv_tmul]
  simp only [actualTensorIso, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof,
    LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul]
  rfl

private theorem α_product (e : Comparison.{u,v} R) (he : Result R e) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : OpenPair.{v}) (p q : ℕ)
    (S : NormalizedDegreeSequence (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) (p+q)) :
    (α R e he T P Q (p+q) S).comp
      (DirectSum.lof R _ _ (⟨(p,q), rfl⟩ : Diagonal (p+q))) =
      Top03Specs.HomologyCrossProduct.homologyCrossProduct R P.val Q.val p q := by
  apply TensorProduct.ext'
  intro a b
  obtain ⟨a, rfl⟩ := (rightActualIso R P.val p).toLinearEquiv.surjective a
  obtain ⟨b, rfl⟩ := (leftActualIso R Q.val q).toLinearEquiv.surjective b
  obtain ⟨a, rfl⟩ := (cycleBoundaries (Cᵣ P.val) p).mkQ_surjective a
  obtain ⟨b, rfl⟩ := (cycleBoundaries (C Q.val) q).mkQ_surjective b
  let i : Diagonal (p+q) := ⟨(p,q), rfl⟩
  let t : cycles (BalancedTotal R (C P.val) (C Q.val)) (p+q) :=
    ⟨ordinaryInclusion (Cᵣ P.val) (C Q.val) p q (p+q) rfl
      (P103.BalancedTensor.tmul R a.val b.val),
      P103.Ch11.KunnethSequence.pure_tensor_cycle R _ _ p q (p+q) rfl a b⟩
  change middleEquiv R e he P Q (p+q)
    (S.α ((tensorEquiv R P.val Q.val (p+q)).symm
      (DirectSum.lof R _ _ i
        ((rightActualIso R P.val p).hom (homologyClass _ p a) ⊗ₜ[R]
          (leftActualIso R Q.val q).hom (homologyClass _ q b))))) = _
  rw [← tensorEquiv_class R P.val Q.val p q a b, AddEquiv.symm_apply_apply,
    S.α_formula i a b t rfl]
  let a' := rightCycle (C P.val) p a
  let b' := quotientCyclesEquiv R (C Q.val) q b
  obtain ⟨z, hz, hprod⟩ :=
    Top03.Products.homologyCrossProduct_represents R e P.val Q.val p q a' b'
  have ha : (rightActualIso R P.val p).hom (homologyClass _ p a) =
      (homologyIso R P.val p).inv ((C P.val).homologyπ p a') := by
    change ((commRightFunctor R).map (homologyIso R P.val p).inv)
      ((rightHomology (C P.val) p).hom (homologyClass _ p a)) = _
    rw [rightHomology_class]
    rfl
  have hb : (leftActualIso R Q.val q).hom (homologyClass _ q b) =
      (homologyIso R Q.val q).inv ((C Q.val).homologyπ q b') := by
    change (homologyIso R Q.val q).inv (quotientHomologyEquiv R (C Q.val) q
      (homologyClass _ q b)) = _
    rw [P202.TopologicalKunneth.quotientHomologyEquiv_class]
  change _ = Top03Specs.HomologyCrossProduct.homologyCrossProduct R P.val Q.val p q
    ((rightActualIso R P.val p).hom (homologyClass _ p a) ⊗ₜ[R]
      (leftActualIso R Q.val q).hom (homologyClass _ q b))
  rw [ha, hb, hprod]
  let E := totalIso (C P.val) (C Q.val)
  let t' := totalCycle E (p+q) t
  let s := shuffleNonnegative R e P.val Q.val
  have ht : (relativeTotal R P.val Q.val).iCycles (p+q) t' =
      tensorEntry R p q ((C P.val).iCycles p a') ((C Q.val).iCycles q b') := by
    rw [totalCycle_val, rightCycle_val, quotientCyclesEquiv_val]
    exact totalIso_inclusion (C P.val) (C Q.val) p q (p+q) rfl a.val b.val
  have hcz : HomologicalComplex.cyclesMap s (p+q) t' = z := by
    apply (ModuleCat.mono_iff_injective ((C (unionPair P.val Q.val)).iCycles (p+q))).mp
      inferInstance
    rw [hz, ← ht]
    exact congrArg (fun φ => φ t') (HomologicalComplex.cyclesMap_i s (p+q))
  change (shuffleIso R e he P Q (p+q)).hom (totalHomology E (p+q) (homologyClass _ _ t)) = _
  rw [totalHomology_class, shuffleIso_hom]
  change (homologyIso R (unionPair P.val Q.val) (p+q)).inv
    (HomologicalComplex.homologyMap s (p+q) ((relativeTotal R P.val Q.val).homologyπ (p+q) t')) = _
  exact congrArg (fun y => (homologyIso R (unionPair P.val Q.val) (p+q)).inv y)
    ((congrArg (fun φ => φ t') (HomologicalComplex.homologyπ_naturality s (p+q))).trans
      (congrArg ((C (unionPair P.val Q.val)).homologyπ (p+q)) hcz))

private theorem α_natural (e : Comparison.{u,v} R) (he : Result R e)
    (T : TorMaps.{u,max u v,max u v} R 1)
    {P P' Q Q' : OpenPair.{v}} (f : P.val ⟶ P'.val) (g : Q.val ⟶ Q'.val) (n : ℕ)
    (S : NormalizedDegreeSequence (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) n)
    (S' : NormalizedDegreeSequence (Cᵣ P'.val) (C Q'.val) (algebraicModels R P'.val) n) :
    (hMap R (productPairMap f g).unionMap n).comp (α R e he T P Q n S) =
      (α R e he T P' Q' n S').comp (tensorSumMap R f g n) := by
  apply LinearMap.ext
  intro x
  have h := (P103.Ch11.KunnethSequence.normalized_natural R
    (Cᵣ P.val) (Cᵣ P'.val) (C Q.val) (C Q'.val) (commRightOrdinaryMap (F f)) (F g)
    (algebraicModels R P.val) (algebraicModels R P'.val) T n S S').1
  exact transportNatural
    (tensorEquiv R P.val Q.val n).toEquiv (middleEquiv R e he P Q n).toEquiv
    (tensorEquiv R P'.val Q'.val n).toEquiv (middleEquiv R e he P' Q' n).toEquiv
    S.α S'.α (tensorDiagonalMap (commRightOrdinaryMap (F f)) (F g) n)
    (homologyMap (mapBalancedTotal (F f) (F g)) n)
    (tensorSumMap R f g n) (hMap R (productPairMap f g).unionMap n)
    (tensorEquiv_natural R f g n) (middleEquiv_natural R e he f g n)
    (LinearMap.congr_fun h) x

private theorem β_natural (e : Comparison.{u,v} R) (he : Result R e)
    (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    {P P' Q Q' : OpenPair.{v}} (f : P.val ⟶ P'.val) (g : Q.val ⟶ Q'.val) (n : ℕ)
    (S : NormalizedDegreeSequence (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) n)
    (S' : NormalizedDegreeSequence (Cᵣ P'.val) (C Q'.val) (algebraicModels R P'.val) n)
    (x : H R (unionPair P.val Q.val) n) :
    torSumMap R M T f g n (β R e he M T P Q n S x) =
      β R e he M T P' Q' n S' (hMap R (productPairMap f g).unionMap n x) := by
  have h := (P103.Ch11.KunnethSequence.normalized_natural R
    (Cᵣ P.val) (Cᵣ P'.val) (C Q.val) (C Q'.val) (commRightOrdinaryMap (F f)) (F g)
    (algebraicModels R P.val) (algebraicModels R P'.val) T n S S').2
  exact transportNatural
    (middleEquiv R e he P Q n).toEquiv (torEquiv R M T P.val Q.val n).toEquiv
    (middleEquiv R e he P' Q' n).toEquiv (torEquiv R M T P'.val Q'.val n).toEquiv
    S.β S'.β (homologyMap (mapBalancedTotal (F f) (F g)) n)
    (torDiagonalMap (commRightOrdinaryMap (F f)) (F g) (algebraicModels R P.val)
      (algebraicModels R P'.val) T n)
    (hMap R (productPairMap f g).unionMap n) (torSumMap R M T f g n)
    (middleEquiv_natural R e he f g n) (torEquiv_natural R M T f g n)
    (LinearMap.congr_fun h) x

private theorem α_injective (e : Comparison.{u,v} R) (he : Result R e)
    (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : OpenPair.{v}) (n : ℕ)
    (S : NormalizedDegreeSequence (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) n) :
    Function.Injective (α R e he T P Q n S) :=
  (middleEquiv R e he P Q n).injective.comp
    (S.injective_α.comp (tensorEquiv R P.val Q.val n).symm.injective)

private theorem β_surjective (e : Comparison.{u,v} R) (he : Result R e)
    (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : OpenPair.{v}) (n : ℕ)
    (S : NormalizedDegreeSequence (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) n) :
    Function.Surjective (β R e he M T P Q n S) :=
  (torEquiv R M T P.val Q.val n).surjective.comp
    (S.surjective_β.comp (middleEquiv R e he P Q n).symm.surjective)

private theorem sequence_exact (e : Comparison.{u,v} R) (he : Result R e)
    (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : OpenPair.{v}) (n : ℕ)
    (S : NormalizedDegreeSequence (Cᵣ P.val) (C Q.val) (algebraicModels R P.val) n) :
    Function.Exact (α R e he T P Q n S) (β R e he M T P Q n S) := by
  let a := tensorEquiv R P.val Q.val n
  let b := middleEquiv R e he P Q n
  let c := torEquiv R M T P.val Q.val n
  intro y
  change c (S.β (b.symm y)) = 0 ↔ ∃ x, b (S.α (a.symm x)) = y
  constructor
  · intro hy
    have hy' : S.β (b.symm y) = 0 := c.injective (hy.trans c.map_zero.symm)
    obtain ⟨x, hx⟩ := (S.exact (b.symm y)).mp hy'
    exact ⟨a x, by rw [a.symm_apply_apply, hx, b.apply_symm_apply]⟩
  · rintro ⟨x, rfl⟩
    rw [b.symm_apply_apply, S.exact.apply_apply_eq_zero, map_zero]

private def naturalSequence [IsDomain R] [IsPrincipalIdealRing R]
    (e : Comparison.{u,v} R) (he : Result R e)
    (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1)
    (S : ∀ (P Q : Pair.{v}) (n : ℕ),
      NormalizedDegreeSequence (Cᵣ P) (C Q) (algebraicModels R P) n) :
    NaturalSequence R M T where
  α P Q n := α R e he T P Q n (S P.val Q.val n)
  β P Q n := β R e he M T P Q n (S P.val Q.val n)
  injective_α P Q n := α_injective R e he T P Q n (S P.val Q.val n)
  exact P Q n := sequence_exact R e he M T P Q n (S P.val Q.val n)
  surjective_β P Q n := β_surjective R e he M T P Q n (S P.val Q.val n)
  α_product P Q p q := α_product R e he T P Q p q (S P.val Q.val (p+q))
  naturality_α f g n := α_natural R e he T f g n (S _ _ n) (S _ _ n)
  naturality_β f g n := β_natural R e he M T f g n (S _ _ n) (S _ _ n)
  splits P Q n := splits R e he M T P Q n (S P.val Q.val n)

/-- The natural split relative homological Künneth sequence for open pairs over a PID. -/
theorem _root_.Top03.Products.relativeHomologyKunneth : relativeHomologyKunneth_type.{u,v} := by
  intro R _ _ _
  obtain ⟨hex, hes⟩ := Top03.Products.relativeEZ.{u,v} R
  let e : Comparison.{u,v} R := Classical.choice hex
  let M := relativeModels.{u,v} R
  let T : TorMaps.{u,max u v,max u v} R 1 := P103.Ch11.ExtTorDefinitions.torMaps (R := R) 1
  exact ⟨M, T, ⟨naturalSequence R e (hes e) M T (algebraicSequence R)⟩,
    fun P Q => tail_zero R M T P.val Q.val⟩

end Top03.Products.RelativeKunnethProof
