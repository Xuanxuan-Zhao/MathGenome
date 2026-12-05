import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.TensorQuotient
import Mathlib.LinearAlgebra.TensorProduct.Quotient

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Top03.Products.TensorQuotient

open Top03Specs.TensorQuotient
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202.ThomClass (Chain totalTensorComplex totalTensorMap)
open P202Specs.AlexanderWhitney (Diagonal)

universe u v
variable (R : Type u) [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem absolute_total : absoluteTotal_type.{u,v} := by
  intro R _ P Q
  exact P202.ThomClass.totalTensorComplex_singular R P.space Q.space

theorem absolute_map : absoluteMap_type.{u,v} := by
  intro R _ P P' Q Q' f g n
  rfl

section Modules

variable {R} {A B M N : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private lemma range_tensor_left (f : A →ₗ[R] M) :
    (TensorProduct.map f (LinearMap.id : N →ₗ[R] N)).range =
      (TensorProduct.map f.range.subtype (LinearMap.id : N →ₗ[R] N)).range := by
  rw [← LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr
      (TensorProduct.map_surjective f.surjective_rangeRestrict
        (show Function.Surjective (LinearMap.id : N →ₗ[R] N) from fun x => ⟨x, rfl⟩)))]
  rw [← TensorProduct.map_comp, LinearMap.subtype_comp_rangeRestrict, LinearMap.id_comp]

private lemma range_tensor_right (g : B →ₗ[R] N) :
    (TensorProduct.map (LinearMap.id : M →ₗ[R] M) g).range =
      (TensorProduct.map (LinearMap.id : M →ₗ[R] M) g.range.subtype).range := by
  rw [← LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr
      (TensorProduct.map_surjective (show Function.Surjective (LinearMap.id : M →ₗ[R] M) from fun x => ⟨x, rfl⟩)
        g.surjective_rangeRestrict))]
  rw [← TensorProduct.map_comp, LinearMap.subtype_comp_rangeRestrict, LinearMap.id_comp]

private lemma ker_tensor_quotient (f : A →ₗ[R] M) (g : B →ₗ[R] N) :
    (TensorProduct.map f.range.mkQ g.range.mkQ).ker =
      (TensorProduct.map f (LinearMap.id : N →ₗ[R] N)).range ⊔
      (TensorProduct.map (LinearMap.id : M →ₗ[R] M) g).range := by
  rw [range_tensor_left, range_tensor_right]
  let e := TensorProduct.quotientTensorQuotientEquiv f.range g.range
  have he : TensorProduct.map f.range.mkQ g.range.mkQ =
      e.symm.toLinearMap.comp (Submodule.mkQ _) := by
    ext x y
    rfl
  rw [he, LinearEquiv.ker_comp, Submodule.ker_mkQ]

end Modules

private lemma pair_quotient_apply (P : Pair.{v}) (i : ℕ) (x : (complex R R P.space).X i) :
    chainQuotientEquiv R R P i ((projection (chainFunctor R R) P).f i x) =
      Submodule.Quotient.mk x := by
  have h := congrArg (fun m => m x)
    (PreservesCokernel.π_iso_hom (HomologicalComplex.eval (ModuleCat R) _ i)
      (inclusion (chainFunctor R R) P))
  change (degreeQuotientIso (chainFunctor R R) P i).hom
      ((projection (chainFunctor R R) P).f i x) =
    cokernel.π ((inclusion (chainFunctor R R) P).f i) x at h
  change (ModuleCat.cokernelIsoRangeQuotient _).hom
      ((degreeQuotientIso (chainFunctor R R) P i).hom
        ((projection (chainFunctor R R) P).f i x)) = _
  rw [h]
  exact congrArg (fun m => m x) (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom
    ((inclusion (chainFunctor R R) P).f i))

private lemma ker_coordinate_projection (P Q : Pair.{v}) (i j : ℕ) :
    (TensorProduct.map ((projection (chainFunctor R R) P).f i).hom
      ((projection (chainFunctor R R) Q).f j).hom).ker =
    (TensorProduct.map ((chainMap R R P.inclusion).f i).hom
      (LinearMap.id : (complex R R Q.space).X j →ₗ[R] (complex R R Q.space).X j)).range ⊔
    (TensorProduct.map
      (LinearMap.id : (complex R R P.space).X i →ₗ[R] (complex R R P.space).X i)
      ((chainMap R R Q.inclusion).f j).hom).range := by
  let e := TensorProduct.congr (chainQuotientEquiv R R P i) (chainQuotientEquiv R R Q j)
  have he : e.toLinearMap.comp (TensorProduct.map ((projection (chainFunctor R R) P).f i).hom
        ((projection (chainFunctor R R) Q).f j).hom) =
      TensorProduct.map ((chainMap R R P.inclusion).f i).hom.range.mkQ
        ((chainMap R R Q.inclusion).f j).hom.range.mkQ := by
    ext x y
    change chainQuotientEquiv R R P i ((projection (chainFunctor R R) P).f i x) ⊗ₜ[R]
        chainQuotientEquiv R R Q j ((projection (chainFunctor R R) Q).f j y) = _
    rw [pair_quotient_apply, pair_quotient_apply]
    rfl
  rw [← ker_tensor_quotient, ← he, LinearEquiv.ker_comp]

private lemma tensor_projection_surjective (P Q : Pair.{v}) (n : ℕ) :
    Function.Surjective ((tensorProjection R P Q).f n).hom := by
  intro z
  have h (i : Diagonal n) : ∃ y, TensorProduct.map
      ((projection (chainFunctor R R) P).f i.val.1).hom
      ((projection (chainFunctor R R) Q).f i.val.2).hom y = z i :=
    TensorProduct.map_surjective
      ((ModuleCat.epi_iff_surjective _).mp (by infer_instance : Epi
        ((projection (chainFunctor R R) P).f i.val.1)))
      ((ModuleCat.epi_iff_surjective _).mp (by infer_instance : Epi
        ((projection (chainFunctor R R) Q).f i.val.2))) (z i)
  choose y hy using h
  exact ⟨y, funext hy⟩

private lemma sum_projection_exact (P Q : Pair.{v}) (n : ℕ) :
    Function.Exact ((sumInclusion R P Q).f n).hom ((tensorProjection R P Q).f n).hom := by
  intro z
  let L := totalTensorComplex R (complex R R P.sub) (complex R R Q.space)
  let M := totalTensorComplex R (complex R R P.space) (complex R R Q.sub)
  let inl : L ⟶ L ⊞ M := biprod.inl
  let inr : M ⟶ L ⊞ M := biprod.inr
  let fst : L ⊞ M ⟶ L := biprod.fst
  let snd : L ⊞ M ⟶ M := biprod.snd
  have h (i : Diagonal n) :
      ((tensorProjection R P Q).f n z) i = 0 ↔
        ∃ a b, TensorProduct.map ((chainMap R R P.inclusion).f i.val.1).hom LinearMap.id a +
          TensorProduct.map LinearMap.id ((chainMap R R Q.inclusion).f i.val.2).hom b = z i := by
    change z i ∈ (TensorProduct.map ((projection (chainFunctor R R) P).f i.val.1).hom
      ((projection (chainFunctor R R) Q).f i.val.2).hom).ker ↔ _
    rw [ker_coordinate_projection, Submodule.mem_sup]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩
      exact ⟨a, b, hab⟩
    · rintro ⟨a, b, hab⟩
      exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩
  constructor
  · intro hz
    have hp (i : Diagonal n) := (h i).mp (congrFun hz i)
    choose a b hab using hp
    have hl : (inl ≫ sumInclusion R P Q).f n = (leftInclusion R P Q).f n := by
      simp [inl, sumInclusion]
    have hr : (inr ≫ sumInclusion R P Q).f n = (rightInclusion R P Q).f n := by
      simp [inr, sumInclusion]
    refine ⟨inl.f n a + inr.f n b, ?_⟩
    change (sumInclusion R P Q).f n (inl.f n a + inr.f n b) = z
    rw [map_add]
    change (inl ≫ sumInclusion R P Q).f n a + (inr ≫ sumInclusion R P Q).f n b = z
    rw [hl, hr]
    exact funext hab
  · rintro ⟨a, rfl⟩
    apply funext
    intro i
    apply (h i).mpr
    refine ⟨(fst.f n a) i, (snd.f n a) i, ?_⟩
    change ((((biprod.fst ≫ leftInclusion R P Q) +
      (biprod.snd ≫ rightInclusion R P Q)).f n) a) i = _
    rw [← biprod.desc_eq]
    rfl

private lemma sum_projection_zero (P Q : Pair.{v}) :
    sumInclusion R P Q ≫ tensorProjection R P Q = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact (sum_projection_exact R P Q n).apply_apply_eq_zero

private def tensorSequence (P Q : Pair.{v}) :=
  ShortComplex.mk (sumInclusion R P Q) (tensorProjection R P Q) (sum_projection_zero R P Q)

private lemma tensorSequence_exact (P Q : Pair.{v}) : (tensorSequence R P Q).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    ((tensorSequence R P Q).map (HomologicalComplex.eval _ _ n))).mpr
      (sum_projection_exact R P Q n)

private instance tensorSequence_epi (P Q : Pair.{v}) : Epi (tensorSequence R P Q).g :=
  HomologicalComplex.epi_of_epi_f _ (fun n =>
    (ModuleCat.epi_iff_surjective _).mpr (tensor_projection_surjective R P Q n))

/-- The comparison is induced by tensoring the two pair quotient projections. -/
def tensorQuotientIso (P Q : Pair.{v}) : tensorQuotient R P Q ≅ relativeTotal R P Q :=
  (cokernelIsCokernel (sumInclusion R P Q)).coconePointUniqueUpToIso
    (tensorSequence_exact R P Q).gIsCokernel

@[reassoc]
lemma tensorQuotientIso_projection (P Q : Pair.{v}) :
    quotientProjection R P Q ≫ (tensorQuotientIso R P Q).hom = tensorProjection R P Q := by
  unfold tensorQuotientIso
  apply Cofork.IsColimit.π_desc

private lemma totalTensorMap_comp {K K' K'' L L' L'' : Chain.{u,v} R}
    (f : K ⟶ K') (f' : K' ⟶ K'') (g : L ⟶ L') (g' : L' ⟶ L'') :
    totalTensorMap R f g ≫ totalTensorMap R f' g' = totalTensorMap R (f ≫ f') (g ≫ g') := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext i
  change TensorProduct.map (f'.f i.val.1).hom (g'.f i.val.2).hom
      (TensorProduct.map (f.f i.val.1).hom (g.f i.val.2).hom (z i)) =
    TensorProduct.map ((f ≫ f').f i.val.1).hom ((g ≫ g').f i.val.2).hom (z i)
  rw [TensorProduct.map_map]
  rfl

private abbrev denominatorMap {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :=
  biprod.map
    (totalTensorMap R (chainMap R R f.restrict) (chainMap R R g.map))
    (totalTensorMap R (chainMap R R f.map) (chainMap R R g.restrict))

private lemma sumInclusion_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    sumInclusion R P Q ≫ absoluteMap R f g =
      denominatorMap R f g ≫ sumInclusion R P' Q' := by
  have hf := inclusion_square (chainFunctor R R) f
  have hg := inclusion_square (chainFunctor R R) g
  apply biprod.hom_ext'
  · simp only [sumInclusion, denominatorMap, biprod.inl_desc_assoc, biprod.inl_map_assoc,
      biprod.inl_desc, leftInclusion, absoluteMap, totalTensorMap_comp, Category.id_comp,
      Category.comp_id]
    rw [hf]
  · simp only [sumInclusion, denominatorMap, biprod.inr_desc_assoc, biprod.inr_map_assoc,
      biprod.inr_desc, rightInclusion, absoluteMap, totalTensorMap_comp, Category.id_comp,
      Category.comp_id]
    rw [hg]

/-- The map on the quotient induced by the absolute tensor of the pair maps. -/
def tensorQuotientMap {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    tensorQuotient R P Q ⟶ tensorQuotient R P' Q' :=
  cokernel.map _ _ (denominatorMap R f g) (absoluteMap R f g) (sumInclusion_natural R f g)

@[reassoc]
lemma tensorQuotientMap_projection {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    quotientProjection R P Q ≫ tensorQuotientMap R f g =
      absoluteMap R f g ≫ quotientProjection R P' Q' :=
  cokernel.π_desc _ _ _

lemma tensorQuotientIso_natural {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    tensorQuotientMap R f g ≫ (tensorQuotientIso R P' Q').hom =
      (tensorQuotientIso R P Q).hom ≫ relativeTotalMap R f g := by
  apply (cancel_epi (quotientProjection R P Q)).mp
  rw [tensorQuotientMap_projection_assoc, tensorQuotientIso_projection,
    tensorQuotientIso_projection_assoc]
  simp only [absoluteMap, tensorProjection, relativeTotalMap, totalTensorMap_comp, projection_map]

/-- The projection identity characterizes the comparison. -/
lemma tensorQuotientIso_hom_unique (P Q : Pair.{v})
    (φ : tensorQuotient R P Q ⟶ relativeTotal R P Q)
    (hφ : quotientProjection R P Q ≫ φ = tensorProjection R P Q) :
    φ = (tensorQuotientIso R P Q).hom :=
  (cancel_epi (quotientProjection R P Q)).mp (hφ.trans (tensorQuotientIso_projection R P Q).symm)

theorem comparison_exists : comparison_type.{u,v} := by
  intro R _
  exact ⟨{
    iso := tensorQuotientIso R
    projection := tensorQuotientIso_projection R
    map := tensorQuotientMap R
    map_projection := tensorQuotientMap_projection R
    naturality := tensorQuotientIso_natural R }⟩

theorem pure_tensor : pureTensor_type.{u,v} := by
  intro R _ e P Q n i a b
  classical
  calc
    _ = (tensorProjection R P Q).f n (Pi.single i (a ⊗ₜ[R] b)) :=
      congrArg (fun m => m.f n (Pi.single i (a ⊗ₜ[R] b))) (e.projection P Q)
    _ = _ := by
      funext j
      change TensorProduct.map ((projection (chainFunctor R R) P).f j.val.1).hom
        ((projection (chainFunctor R R) Q).f j.val.2).hom
        ((Pi.single i (a ⊗ₜ[R] b) :
          P202.ThomClass.TensorTotal R (complex R R P.space) (complex R R Q.space) n) j) = _
      by_cases h : j = i
      · subst j
        rw [Pi.single_eq_same, Pi.single_eq_same, TensorProduct.map_tmul]
      · simp [Pi.single_eq_of_ne h]

end Top03.Products.TensorQuotient
