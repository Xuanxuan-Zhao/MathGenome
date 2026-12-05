import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.HomologyCrossProduct
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeEZ

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open P202.Homology.CoefficientExtension
open P202.ThomClass
open Top03.Products.Expected (productSubspaces productPairMap)
open Top03Specs.TensorQuotient (relativeTotalMap tensorProjection)
open Top03Specs.QuotientEZ (Comparison)
open Top03Specs.HomologyCrossProduct

namespace Top03.Products

universe u v

open private descBilinearHomology descBilinearHomology_π homologyπ_map_apply
  cyclesMap_i_apply toCycles_i_apply homologyπ_eq_zero_of_boundary
  from MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber

section Tensor
variable (R : Type u) [CommRing R]
variable {K K' L L' : Chain.{u,v} R}

private abbrev leftIndex {n : ℕ} (i : Diagonal n) : Diagonal (n+1) :=
  ⟨(i.1.1+1, i.1.2), by have := i.property; omega⟩

private abbrev rightIndex {n : ℕ} (i : Diagonal n) : Diagonal (n+1) :=
  ⟨(i.1.1, i.1.2+1), by have := i.property; omega⟩

private lemma leftIndex_injective {n : ℕ} : Function.Injective (@leftIndex n) := by
  intro i j h
  apply Subtype.ext
  exact Prod.ext (Nat.succ.inj (congrArg (fun k : Diagonal (n+1) => k.1.1) h))
    (congrArg (fun k : Diagonal (n+1) => k.1.2) h)

private lemma rightIndex_injective {n : ℕ} : Function.Injective (@rightIndex n) := by
  intro i j h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun k : Diagonal (n+1) => k.1.1) h)
    (Nat.succ.inj (congrArg (fun k : Diagonal (n+1) => k.1.2) h))

private lemma tensorBoundary_apply {n : ℕ} (z : TensorTotal R K L (n+1)) (i : Diagonal n) :
    ((totalTensorComplex R K L).d (n+1) n z) i =
      tensorLeftBoundary R K L i.1.1 i.1.2 (z (leftIndex i)) +
        (-1 : ℤ)^i.1.1 • tensorRightBoundary R K L i.1.1 i.1.2 (z (rightIndex i)) := by
  simp only [totalTensorComplex, ChainComplex.of_d]
  rfl

private def singleTensor {n : ℕ} (i : Diagonal n) (a : K.X i.1.1) (b : L.X i.1.2) :
    TensorTotal R K L n :=
  Pi.single i (a ⊗ₜ[R] b)

private lemma singleTensor_same {n : ℕ} (i : Diagonal n) (a : K.X i.1.1)
    (b : L.X i.1.2) : singleTensor R i a b i = a ⊗ₜ[R] b :=
  Pi.single_eq_same _ _

private lemma singleTensor_ne {n : ℕ} {i j : Diagonal n} (h : j ≠ i)
    (a : K.X i.1.1) (b : L.X i.1.2) : singleTensor R i a b j = 0 :=
  Pi.single_eq_of_ne h _

private lemma tensorMap_entry (f : K ⟶ K') (g : L ⟶ L')
    (p q : ℕ) (a : K.X p) (b : L.X q) :
    (totalTensorMap R f g).f (p+q) (tensorEntry R p q a b) =
      tensorEntry R p q (f.f p a) (g.f q b) := by
  let i : Diagonal (p+q) := ⟨(p,q), rfl⟩
  funext j
  change TensorProduct.map (f.f j.1.1).hom (g.f j.1.2).hom
    (singleTensor R i a b j) = singleTensor R i (f.f p a) (g.f q b) j
  by_cases h : j = i
  · subst j
    rw [singleTensor_same, singleTensor_same, TensorProduct.map_tmul]
  · rw [singleTensor_ne R h, singleTensor_ne R h, map_zero]

private lemma leftBoundary_single_zero {n : ℕ} (i : Diagonal (n+1))
    (a : K.X i.1.1) (b : L.X i.1.2) (ha : ∀ k, K.d i.1.1 k a = 0)
    (j : Diagonal n) :
    tensorLeftBoundary R K L j.1.1 j.1.2 (singleTensor R i a b (leftIndex j)) = 0 := by
  by_cases h : leftIndex j = i
  · subst i
    rw [singleTensor_same]
    change (K.d (j.1.1+1) j.1.1 a) ⊗ₜ[R] b = 0
    rw [ha, TensorProduct.zero_tmul]
  · rw [singleTensor_ne R h, map_zero]

private lemma rightBoundary_single_zero {n : ℕ} (i : Diagonal (n+1))
    (a : K.X i.1.1) (b : L.X i.1.2) (hb : ∀ k, L.d i.1.2 k b = 0)
    (j : Diagonal n) :
    tensorRightBoundary R K L j.1.1 j.1.2 (singleTensor R i a b (rightIndex j)) = 0 := by
  by_cases h : rightIndex j = i
  · subst i
    rw [singleTensor_same]
    change a ⊗ₜ[R] (L.d (j.1.2+1) j.1.2 b) = 0
    rw [hb, TensorProduct.tmul_zero]
  · rw [singleTensor_ne R h, map_zero]

private lemma single_cycle {n : ℕ} (i : Diagonal n)
    (a : K.X i.1.1) (b : L.X i.1.2)
    (ha : ∀ k, K.d i.1.1 k a = 0) (hb : ∀ k, L.d i.1.2 k b = 0) (j : ℕ) :
    (totalTensorComplex R K L).d n j (singleTensor R i a b) = 0 := by
  by_cases h : j + 1 = n
  · subst n
    funext k
    rw [tensorBoundary_apply, leftBoundary_single_zero R i a b ha,
      rightBoundary_single_zero R i a b hb]
    rfl
  · rw [HomologicalComplex.shape _ _ _ (by simpa using h)]
    rfl

private lemma single_boundary_left {n : ℕ} (i : Diagonal n)
    (a : K.X (i.1.1+1)) (b : L.cycles i.1.2) :
    (totalTensorComplex R K L).d (n+1) n
      (singleTensor R (leftIndex i) a (L.iCycles i.1.2 b)) =
      singleTensor R i (K.d (i.1.1+1) i.1.1 a) (L.iCycles i.1.2 b) := by
  funext j
  rw [tensorBoundary_apply,
    rightBoundary_single_zero R (leftIndex i) a (L.iCycles i.1.2 b)
      (fun k => CategoryTheory.congr_fun (L.iCycles_d i.1.2 k) b),
    smul_zero, add_zero]
  by_cases h : j = i
  · subst j
    rw [singleTensor_same, singleTensor_same]
    rfl
  · rw [singleTensor_ne R (fun e => h (leftIndex_injective e)), map_zero, singleTensor_ne R h]

private lemma single_boundary_right {n : ℕ} (i : Diagonal n)
    (a : K.cycles i.1.1) (b : L.X (i.1.2+1)) :
    (totalTensorComplex R K L).d (n+1) n
      (singleTensor R (rightIndex i) (K.iCycles i.1.1 a) b) =
      (-1 : ℤ)^i.1.1 • singleTensor R i (K.iCycles i.1.1 a) (L.d (i.1.2+1) i.1.2 b) := by
  funext j
  rw [tensorBoundary_apply,
    leftBoundary_single_zero R (rightIndex i) (K.iCycles i.1.1 a) b
      (fun k => CategoryTheory.congr_fun (K.iCycles_d i.1.1 k) a),
    zero_add, Pi.smul_apply]
  by_cases h : j = i
  · subst j
    rw [singleTensor_same, singleTensor_same]
    rfl
  · rw [singleTensor_ne R (fun e => h (rightIndex_injective e)), map_zero,
      singleTensor_ne R h, smul_zero, smul_zero]

private def cycleTensorRaw (K L : Chain.{u,v} R) (p q : ℕ) :
    K.cycles p ⊗[R] L.cycles q →ₗ[R] TensorTotal R K L (p+q) :=
  (LinearMap.single R (fun j : Diagonal (p+q) => K.X j.1.1 ⊗[R] L.X j.1.2)
    ⟨(p,q), rfl⟩).comp (TensorProduct.map (K.iCycles p).hom (L.iCycles q).hom)

private lemma cycleTensorRaw_zero (K L : Chain.{u,v} R) (p q : ℕ) :
    ModuleCat.ofHom (cycleTensorRaw R K L p q) ≫ ((totalTensorComplex R K L).sc (p+q)).g = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change (totalTensorComplex R K L).d (p+q) _ (cycleTensorRaw R K L p q (a ⊗ₜ[R] b)) = 0
  simp only [cycleTensorRaw, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.single_apply]
  exact single_cycle R ⟨(p,q), rfl⟩ _ _ (fun j => CategoryTheory.congr_fun (K.iCycles_d p j) a)
    (fun j => CategoryTheory.congr_fun (L.iCycles_d q j) b) _

private def cycleTensor (K L : Chain.{u,v} R) (p q : ℕ) :
    K.cycles p ⊗[R] L.cycles q →ₗ[R] (totalTensorComplex R K L).cycles (p+q) :=
  (((totalTensorComplex R K L).sc (p+q)).liftCycles
    (ModuleCat.ofHom (cycleTensorRaw R K L p q)) (cycleTensorRaw_zero R K L p q)).hom

private lemma cycleTensor_i (p q : ℕ) (a : K.cycles p) (b : L.cycles q) :
    (totalTensorComplex R K L).iCycles (p+q) (cycleTensor R K L p q (a ⊗ₜ[R] b)) =
      tensorEntry R p q (K.iCycles p a) (L.iCycles q b) := by
  have h := CategoryTheory.congr_fun
    (((totalTensorComplex R K L).sc (p+q)).liftCycles_i
      (ModuleCat.ofHom (cycleTensorRaw R K L p q)) (cycleTensorRaw_zero R K L p q)) (a ⊗ₜ[R] b)
  change _ = cycleTensorRaw R K L p q (a ⊗ₜ[R] b) at h
  change _ = tensorEntry R p q (K.iCycles p a) (L.iCycles q b)
  refine h.trans ?_
  simp [cycleTensorRaw, tensorEntry]

private lemma cycleTensor_left (p q : ℕ) (x : K.X (p+1)) (b : L.cycles q) :
    (totalTensorComplex R K L).homologyπ (p+q)
      (cycleTensor R K L p q (K.toCycles (p+1) p x ⊗ₜ[R] b)) = 0 := by
  let i : Diagonal (p+q) := ⟨(p,q), rfl⟩
  apply homologyπ_eq_zero_of_boundary R _ _ _
    (singleTensor R (leftIndex i) x (L.iCycles q b))
  rw [cycleTensor_i, toCycles_i_apply, single_boundary_left]
  rfl

private lemma cycleTensor_right (p q : ℕ) (a : K.cycles p) (y : L.X (q+1)) :
    (totalTensorComplex R K L).homologyπ (p+q)
      (cycleTensor R K L p q (a ⊗ₜ[R] L.toCycles (q+1) q y)) = 0 := by
  let i : Diagonal (p+q) := ⟨(p,q), rfl⟩
  let w : (totalTensorComplex R K L).X (p+q+1) :=
    singleTensor R (rightIndex i) (K.iCycles p a) y
  apply homologyπ_eq_zero_of_boundary R _ _ _ ((-1 : ℤ)^p • w)
  change _ = ((totalTensorComplex R K L).d (p+q+1) (p+q)).hom ((-1 : ℤ)^p • w)
  rw [map_zsmul]
  change _ = (-1 : ℤ)^p • (totalTensorComplex R K L).d (p+q+1) (p+q)
    (singleTensor R (rightIndex i) (K.iCycles p a) y)
  rw [single_boundary_right, smul_smul, ← mul_pow]
  simp only [neg_mul_neg, mul_one, one_pow, one_zsmul, cycleTensor_i]
  rw [toCycles_i_apply R L (q+1) q y]
  rfl

private def tensorHomology (K L : Chain.{u,v} R) (p q : ℕ) :
    K.homology p ⊗[R] L.homology q →ₗ[R] (totalTensorComplex R K L).homology (p+q) :=
  TensorProduct.lift (descBilinearHomology K L p q
    (TensorProduct.curry (((totalTensorComplex R K L).homologyπ (p+q)).hom.comp
      (cycleTensor R K L p q)))
    (by intro x; apply LinearMap.ext; intro b; exact cycleTensor_left R p q x b)
    (by intro y; apply LinearMap.ext; intro a; exact cycleTensor_right R p q a y))

private lemma tensorHomology_π (p q : ℕ) (a : K.cycles p) (b : L.cycles q) :
    tensorHomology R K L p q (K.homologyπ p a ⊗ₜ[R] L.homologyπ q b) =
      (totalTensorComplex R K L).homologyπ (p+q) (cycleTensor R K L p q (a ⊗ₜ[R] b)) := by
  simp only [tensorHomology, TensorProduct.lift.tmul]
  rw [descBilinearHomology_π]
  rfl

end Tensor

section Relative
variable (R : Type u) [CommRing R]

private abbrev extendChains :=
  (degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} R)

private lemma shuffle_extend (e : Comparison.{u,v} R) (P Q : Pair.{v}) :
    extendMap (shuffleNonnegative R e P Q) (degreeEmbedding 0) =
      Top03Specs.RelativeEZ.relativeShuffle R e P Q ≫
        (ordinaryRelativeExtensionIso R R (unionPair P Q)).hom :=
  (extendChains R).map_preimage _

private lemma shuffle_project (hEZ : Top03Specs.RelativeEZ.relativeEZ_type.{u,v})
    (e : Comparison.{u,v} R) (P Q : Pair.{v}) :
    tensorProjection R P Q ≫ shuffleNonnegative R e P Q =
      (P202.EilenbergZilber.comparison R P.space Q.space).fromTensor ≫
        projection (chainFunctor R R) (unionPair P Q) := by
  apply (extendChains R).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  change extendMap (tensorProjection R P Q) (degreeEmbedding 0) ≫
    extendMap (shuffleNonnegative R e P Q) (degreeEmbedding 0) = _
  rw [shuffle_extend, ← Category.assoc, (hEZ R).2 e |>.shuffle_projection]
  rw [Category.assoc, ordinaryRelativeExtensionIso_projection]
  rfl

private lemma shuffle_naturality (hEZ : Top03Specs.RelativeEZ.relativeEZ_type.{u,v})
    (e : Comparison.{u,v} R) {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    relativeTotalMap R f g ≫ shuffleNonnegative R e P' Q' =
      shuffleNonnegative R e P Q ≫ relativeMap (chainFunctor R R) (productPairMap f g).unionMap := by
  apply (extendChains R).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  change extendMap (relativeTotalMap R f g) (degreeEmbedding 0) ≫
    extendMap (shuffleNonnegative R e P' Q') (degreeEmbedding 0) =
      extendMap (shuffleNonnegative R e P Q) (degreeEmbedding 0) ≫
        extendMap (relativeMap (chainFunctor R R) (productPairMap f g).unionMap) (degreeEmbedding 0)
  rw [shuffle_extend, shuffle_extend, ← Category.assoc]
  have h := ((hEZ R).2 e |>.shuffle_natural f g).chain
  change extendMap (relativeTotalMap R f g) (degreeEmbedding 0) ≫
    Top03Specs.RelativeEZ.relativeShuffle R e P' Q' =
    Top03Specs.RelativeEZ.relativeShuffle R e P Q ≫
      relativeMap (ordinaryFunctor R R) (productPairMap f g).unionMap at h
  rw [h, Category.assoc]
  exact congrArg (fun k => Top03Specs.RelativeEZ.relativeShuffle R e P Q ≫ k)
    (ordinaryRelativeExtensionIso_natural R R (productPairMap f g).unionMap)

private lemma tensorProjection_epi (P Q : Pair.{v}) : Epi (tensorProjection R P Q) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro z
  have hp (i : Diagonal n) : Function.Surjective (TensorProduct.map
      ((projection (chainFunctor R R) P).f i.1.1).hom
      ((projection (chainFunctor R R) Q).f i.1.2).hom) :=
    TensorProduct.map_surjective ((ModuleCat.epi_iff_surjective _).mp inferInstance)
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  choose a ha using fun i => hp i (z i)
  exact ⟨a, funext ha⟩

private lemma shuffle_unique (hEZ : Top03Specs.RelativeEZ.relativeEZ_type.{u,v})
    (e e' : Comparison.{u,v} R) (P Q : Pair.{v}) :
    shuffleNonnegative R e P Q = shuffleNonnegative R e' P Q := by
  have := tensorProjection_epi R P Q
  apply (cancel_epi (tensorProjection R P Q)).mp
  rw [shuffle_project R hEZ, shuffle_project R hEZ]

private def productOfShuffle (e : Comparison.{u,v} R) (P Q : Pair.{v}) (p q : ℕ) :
    ProductMap R P Q p q :=
  (homologyIso R (unionPair P Q) (p+q)).inv.hom.comp
    ((homologyMap (shuffleNonnegative R e P Q) (p+q)).hom.comp
      ((tensorHomology R (nonnegativeChains R P) (nonnegativeChains R Q) p q).comp
        (TensorProduct.map (homologyIso R P p).hom.hom (homologyIso R Q q).hom.hom)))

private lemma iso_hom_inv_apply {M N : ModuleCat.{max u v} R} (e : M ≅ N) (x : N) :
    e.hom (e.inv x) = x :=
  CategoryTheory.congr_fun e.inv_hom_id x

private lemma product_represents (hEZ : Top03Specs.RelativeEZ.relativeEZ_type.{u,v})
    (e e' : Comparison.{u,v} R) (P Q : Pair.{v}) (p q : ℕ) :
    Represents R e' P Q p q (productOfShuffle R e P Q p q) := by
  intro a b
  let t := cycleTensor R (nonnegativeChains R P) (nonnegativeChains R Q) p q (a ⊗ₜ[R] b)
  let f := shuffleNonnegative R e P Q
  refine ⟨cyclesMap f _ t, ?_, ?_⟩
  · rw [← shuffle_unique R hEZ e e' P Q, cyclesMap_i_apply]
    congr 1
    exact cycleTensor_i R p q a b
  · simp only [productOfShuffle, LinearMap.comp_apply, TensorProduct.map_tmul]
    change (homologyIso R (unionPair P Q) (p+q)).inv
      (homologyMap f (p+q) (tensorHomology R _ _ p q
        ((homologyIso R P p).hom ((homologyIso R P p).inv ((nonnegativeChains R P).homologyπ p a)) ⊗ₜ[R]
         (homologyIso R Q q).hom ((homologyIso R Q q).inv ((nonnegativeChains R Q).homologyπ q b))))) = _
    rw [iso_hom_inv_apply, iso_hom_inv_apply, tensorHomology_π, homologyπ_map_apply]

private lemma class_surjective (P : Pair.{v}) (n : ℕ) :
    Function.Surjective (fun a : (nonnegativeChains R P).cycles n =>
      (homologyIso R P n).inv ((nonnegativeChains R P).homologyπ n a)) :=
  ((ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (homologyIso R P n).inv)).comp
    ((ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi ((nonnegativeChains R P).homologyπ n)))

/-- The shuffle formula determines the linear map because all homology classes
have cycle representatives and elementary tensors span. -/
theorem homologyCrossProduct_ext (e : Comparison.{u,v} R) (P Q : Pair.{v}) (p q : ℕ)
    {F G : ProductMap R P Q p q}
    (hF : Represents R e P Q p q F) (hG : Represents R e P Q p q G) : F = G := by
  apply TensorProduct.ext'
  intro x y
  obtain ⟨a, rfl⟩ := class_surjective R P p x
  obtain ⟨b, rfl⟩ := class_surjective R Q q y
  obtain ⟨z, hz, hF'⟩ := hF a b
  obtain ⟨w, hw, hG'⟩ := hG a b
  have hzw : z = w :=
    (ModuleCat.mono_iff_injective ((nonnegativeChains R (unionPair P Q)).iCycles _)).mp
      inferInstance (hz.trans hw.symm)
  rw [hF', hG', hzw]

/-- The specified linear map on the shared integer-graded homology groups. -/
noncomputable def homologyCrossProduct :
    homologyCrossProduct_type.{u,v} :=
  Top03Specs.HomologyCrossProduct.homologyCrossProduct

/-- The induced product is represented by the shuffle of the elementary tensor cycle. -/
theorem homologyCrossProduct_represents : homologyCrossProduct_represents_type.{u,v} := by
  intro R _ e P Q p q
  have h : ∃ F : ProductMap R P Q p q, ∀ e', Represents R e' P Q p q F :=
    ⟨productOfShuffle R e P Q p q, fun e' => product_represents R relativeEZ e e' P Q p q⟩
  unfold Top03Specs.HomologyCrossProduct.homologyCrossProduct
  rw [dite_eq_left h]
  exact h.choose_spec e


private lemma move_iso {M N M' N' : ModuleCat.{max u v} R}
    (i : M ≅ N) (j : M' ≅ N') (f : M ⟶ M') (g : N ⟶ N')
    (h : f ≫ j.hom = i.hom ≫ g) : i.inv ≫ f = g ≫ j.inv := by
  rw [← cancel_mono j.hom, Category.assoc, h, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma homologyIso_projection (P : Pair.{v}) (n : ℕ) :
    absoluteToRelative R P n ≫ (homologyIso R P n).hom =
      (P202Specs.EilenbergZilber.ordinaryHomologyIso R P.space n).hom ≫
        homologyMap (projection (chainFunctor R R) P) n := by
  change homologyMap (projection (ordinaryFunctor R R) P) (n : ℤ) ≫
    (homologyMap (ordinaryRelativeExtensionIso R R P).hom (n : ℤ) ≫ _) = _
  rw [← Category.assoc, ← homologyMap_comp, ordinaryRelativeExtensionIso_projection]
  exact extendHomologyIso_hom_naturality (projection (chainFunctor R R) P) _ _

private abbrev relativeClass (P : Pair.{v}) (n : ℕ) (a : (nonnegativeChains R P).cycles n) :=
  (homologyIso R P n).inv ((nonnegativeChains R P).homologyπ n a)

private abbrev absoluteClass (X : TopCat.{v}) (n : ℕ) (a : (complex R R X).cycles n) :=
  (P202Specs.EilenbergZilber.ordinaryHomologyIso R X n).inv ((complex R R X).homologyπ n a)

private lemma map_relativeClass {P P' : Pair.{v}} (f : P ⟶ P') (n : ℕ)
    (a : (nonnegativeChains R P).cycles n) :
    (homologyMap (relativeMap (ordinaryFunctor R R) f) (n : ℤ)).hom (relativeClass R P n a) =
      relativeClass R P' n (cyclesMap (relativeMap (chainFunctor R R) f) n a) := by
  let f' := relativeMap (chainFunctor R R) f
  have h := CategoryTheory.congr_fun
    (move_iso R _ _ _ _ (ordinaryRelativeHomologyIso_natural R R f n))
    ((nonnegativeChains R P).homologyπ n a)
  change _ = (homologyIso R P' n).inv
    (homologyMap f' n ((nonnegativeChains R P).homologyπ n a)) at h
  rw [homologyπ_map_apply] at h
  exact h

private lemma project_absoluteClass (P : Pair.{v}) (n : ℕ) (a : (complex R R P.space).cycles n) :
    (absoluteToRelative R P n).hom (absoluteClass R P.space n a) =
      relativeClass R P n (cyclesMap (projection (chainFunctor R R) P) n a) := by
  let f := projection (chainFunctor R R) P
  have h := CategoryTheory.congr_fun
    (move_iso R _ _ _ _ (homologyIso_projection R P n)) ((complex R R P.space).homologyπ n a)
  change _ = (homologyIso R P n).inv (homologyMap f n ((complex R R P.space).homologyπ n a)) at h
  rw [homologyπ_map_apply] at h
  exact h

/-- The product commutes with the homology maps of the two pairs. -/
theorem homologyCrossProduct_natural : homologyCrossProduct_natural_type.{u,v} := by
  intro R _ P P' Q Q' f g p q
  obtain ⟨e⟩ := (relativeEZ R).1
  apply TensorProduct.ext'
  intro x y
  obtain ⟨a, rfl⟩ := class_surjective R P p x
  obtain ⟨b, rfl⟩ := class_surjective R Q q y
  let f' := relativeMap (chainFunctor R R) f
  let g' := relativeMap (chainFunctor R R) g
  let k : unionPair P Q ⟶ unionPair P' Q' := (productPairMap f g).unionMap
  let a' := cyclesMap f' p a
  let b' := cyclesMap g' q b
  have rep := homologyCrossProduct_represents R e
  obtain ⟨z, hz, hprod⟩ := rep P Q p q a b
  obtain ⟨z', hz', hprod'⟩ := rep P' Q' p q a' b'
  change (homologyMap (relativeMap (ordinaryFunctor R R) k) _).hom
      (Top03Specs.HomologyCrossProduct.homologyCrossProduct R P Q p q
        (relativeClass R P p a ⊗ₜ[R] relativeClass R Q q b)) =
    Top03Specs.HomologyCrossProduct.homologyCrossProduct R P' Q' p q
      (TensorProduct.map (homologyMap (relativeMap (ordinaryFunctor R R) f) _).hom
        (homologyMap (relativeMap (ordinaryFunctor R R) g) _).hom
        (relativeClass R P p a ⊗ₜ[R] relativeClass R Q q b))
  rw [hprod, TensorProduct.map_tmul]
  refine (map_relativeClass R k (p + q) z).trans ?_
  rw [map_relativeClass R f p a, map_relativeClass R g q b]
  change relativeClass R (unionPair P' Q') (p + q)
      (cyclesMap (relativeMap (chainFunctor R R) k) (p + q) z) =
    Top03Specs.HomologyCrossProduct.homologyCrossProduct R P' Q' p q
      (relativeClass R P' p a' ⊗ₜ[R] relativeClass R Q' q b')
  rw [hprod']
  congr 1
  apply (ModuleCat.mono_iff_injective ((nonnegativeChains R (unionPair P' Q')).iCycles _)).mp
    inferInstance
  rw [cyclesMap_i_apply, hz, hz']
  have hs := CategoryTheory.congr_fun
    (congrArg (fun s => s.f (p+q)) (shuffle_naturality R relativeEZ e f g))
    (tensorEntry R p q ((nonnegativeChains R P).iCycles p a) ((nonnegativeChains R Q).iCycles q b))
  change (shuffleNonnegative R e P' Q').f _ ((totalTensorMap R f' g').f _ _) =
    (relativeMap (chainFunctor R R) k).f _ ((shuffleNonnegative R e P Q).f _ _) at hs
  rw [tensorMap_entry] at hs
  rw [show a' = cyclesMap f' p a from rfl, show b' = cyclesMap g' q b from rfl,
    cyclesMap_i_apply, cyclesMap_i_apply]
  exact hs.symm

/-- The absolute quotient map agrees with the map of pairs from the empty subspace. -/
theorem absoluteToRelative_from_empty (P : Pair.{v}) (n : ℕ) :
    homologyMap (P202.GoodPairQuotient.emptyRelativeIso R P.space).inv (n : ℤ) ≫
      (relativeHomologyFunctor R R (n : ℤ)).map
        (show P202Specs.GoodPairQuotient.emptyPair P.space ⟶ P from
          ⟨𝟙 P.space, fun _ hx => False.elim hx⟩) =
      absoluteToRelative R P n := by
  let E := P202Specs.GoodPairQuotient.emptyPair P.space
  let f : E ⟶ P := ⟨𝟙 P.space, fun _ h => False.elim h⟩
  change homologyMap (P202.GoodPairQuotient.emptyRelativeIso R P.space).inv (n : ℤ) ≫
    homologyMap (relativeMap (ordinaryFunctor R R) f) (n : ℤ) = _
  change homologyMap (projection (ordinaryFunctor R R) E) (n : ℤ) ≫
    homologyMap (relativeMap (ordinaryFunctor R R) f) (n : ℤ) = _
  rw [← homologyMap_comp, projection_map]
  change homologyMap ((ordinaryFunctor R R).map (𝟙 P.space) ≫
    projection (ordinaryFunctor R R) P) (n : ℤ) = _
  rw [(ordinaryFunctor R R).map_id P.space, Category.id_comp]

private lemma absoluteClass_surjective (X : TopCat.{v}) (n : ℕ) :
    Function.Surjective (fun a : (complex R R X).cycles n => absoluteClass R X n a) :=
  ((ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi (P202Specs.EilenbergZilber.ordinaryHomologyIso R X n).inv)).comp
    ((ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi ((complex R R X).homologyπ n)))

/-- The relative product agrees with the absolute shuffle product after projection. -/
theorem homologyCrossProduct_absolute : homologyCrossProduct_absolute_type.{u,v} := by
  intro R _ P Q p q
  obtain ⟨e⟩ := (relativeEZ R).1
  apply TensorProduct.ext'
  intro x y
  obtain ⟨a, rfl⟩ := absoluteClass_surjective R P.space p x
  obtain ⟨b, rfl⟩ := absoluteClass_surjective R Q.space q y
  let U := unionPair P Q
  let a' := cyclesMap (projection (chainFunctor R R) P) p a
  let b' := cyclesMap (projection (chainFunctor R R) Q) q b
  obtain ⟨w, hw, hprod⟩ :=
    (P202.EilenbergZilber.externalProductData R).represents P.space Q.space p q a b
  obtain ⟨z, hz, hrel⟩ := homologyCrossProduct_represents R e P Q p q a' b'
  change (absoluteToRelative R U (p+q)).hom
      (absoluteCrossProduct R P.space Q.space p q
        (absoluteClass R P.space p a ⊗ₜ[R] absoluteClass R Q.space q b)) =
    Top03Specs.HomologyCrossProduct.homologyCrossProduct R P Q p q (TensorProduct.map
      (absoluteToRelative R P p).hom (absoluteToRelative R Q q).hom
      (absoluteClass R P.space p a ⊗ₜ[R] absoluteClass R Q.space q b))
  have hA : absoluteCrossProduct R P.space Q.space p q
      (absoluteClass R P.space p a ⊗ₜ[R] absoluteClass R Q.space q b) =
        absoluteClass R U.space (p+q) w := by
    simp only [absoluteCrossProduct, LinearMap.comp_apply, TensorProduct.map_tmul]
    change (P202Specs.EilenbergZilber.ordinaryHomologyIso R U.space _).inv
      ((P202.EilenbergZilber.externalProductData R).map P.space Q.space p q
        ((P202Specs.EilenbergZilber.ordinaryHomologyIso R P.space _).hom (absoluteClass R _ _ a) ⊗ₜ[R]
         (P202Specs.EilenbergZilber.ordinaryHomologyIso R Q.space _).hom (absoluteClass R _ _ b))) = _
    rw [iso_hom_inv_apply, iso_hom_inv_apply, hprod]
    rfl
  rw [hA, TensorProduct.map_tmul, project_absoluteClass, project_absoluteClass,
    project_absoluteClass, hrel]
  congr 1
  apply (ModuleCat.mono_iff_injective ((nonnegativeChains R U).iCycles _)).mp inferInstance
  rw [cyclesMap_i_apply, hz]
  change (projection (chainFunctor R R) U).f (p+q)
    ((complex R R (productSpace P.space Q.space)).iCycles (p+q) w) = _
  rw [hw]
  have hs := CategoryTheory.congr_fun
    (congrArg (fun s => s.f (p+q)) (shuffle_project R relativeEZ e P Q))
    (tensorEntry R p q ((complex R R P.space).iCycles p a) ((complex R R Q.space).iCycles q b))
  change (shuffleNonnegative R e P Q).f _ ((tensorProjection R P Q).f _ _) =
    (projection (chainFunctor R R) U).f _
      ((P202.EilenbergZilber.comparison R P.space Q.space).fromTensor.f _ _) at hs
  rw [show a' = cyclesMap (projection (chainFunctor R R) P) p a from rfl,
    show b' = cyclesMap (projection (chainFunctor R R) Q) q b from rfl,
    cyclesMap_i_apply, cyclesMap_i_apply]
  rw [tensorMap_entry] at hs
  have hcomponent : (P202.EilenbergZilber.comparison R P.space Q.space).fromTensor.f (p+q)
      (tensorEntry R p q ((complex R R P.space).iCycles p a) ((complex R R Q.space).iCycles q b)) =
    P202.ShuffleChains.shuffleComponent R P.space Q.space p q
      ((complex R R P.space).iCycles p a ⊗ₜ[R] (complex R R Q.space).iCycles q b) := by
    exact P202.ShuffleBoundary.shuffle_single R P.space Q.space (p+q)
      ⟨(p,q), rfl⟩ ((complex R R P.space).iCycles p a ⊗ₜ[R] (complex R R Q.space).iCycles q b)
  rw [hcomponent] at hs
  exact hs.symm

end Relative
end Top03.Products
