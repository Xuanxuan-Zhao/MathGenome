import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ScalarExtensionCoordinates
import Mathlib.AlgebraicGeometry.Morphisms.Flat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace GeoVolumeTwo.ScalarExtensionCoordinates
set_option backward.isDefEq.respectTransparency false

private theorem algebraCoordinates (k K C : Type u) [Field k] [Field K] [Field C]
    [Algebra k K] [Algebra k C] (R S : CommRingCat.{u}) [Algebra C R]
    (a : R ⟶ S) (b : CommRingCat.of K ⟶ S)
    (h : IsPushout (CommRingCat.ofHom ((algebraMap C R).comp (algebraMap k C)))
      (CommRingCat.ofHom (algebraMap k K)) a b) :
    letI := a.hom.toAlgebra
    ∃ E : R ⊗[C] (C ⊗[k] K) ≃ₐ[R] S,
      ∀ (σ : K →ₐ[k] C) (v : S ⟶ R), a ≫ v = 𝟙 R →
      b ≫ v = CommRingCat.ofHom ((algebraMap C R).comp σ.toRingHom) →
      ∀ x, v (E x) = AlgHom.liftEquiv C R (C ⊗[k] K) R
        ((Algebra.ofId C R).comp (AlgHom.liftEquiv k C K C σ)) x := by
  let := a.hom.toAlgebra
  let := Algebra.compHom R (algebraMap k C)
  let : IsScalarTower k C R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let p := CommRingCat.isPushout_tensorProduct k R K
  let i := p.isoIsPushout _ _ h
  have hl (r : R) : i.hom (r ⊗ₜ[k] (1 : K)) = a r :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (p.inl_isoIsPushout_hom _ _ h)) r
  have hr (y : K) : i.hom ((1 : R) ⊗ₜ[k] y) = b y :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (p.inr_isoIsPushout_hom _ _ h)) y
  let e : R ⊗[k] K ≃ₐ[R] S :=
    { i.commRingCatIsoToRingEquiv with commutes' := hl }
  let t := Algebra.TensorProduct.cancelBaseChange k C R R K
  refine ⟨t.trans e, ?_⟩
  intro σ v ha hb x
  have va (r : R) : v (a r) = r := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ha) r
  have vb (y : K) : v (b y) = algebraMap C R (σ y) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hb) y
  obtain ⟨z,rfl⟩ := t.symm.surjective x
  rw [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r y =>
    have he : e (r ⊗ₜ[k] y) = a r * b y := by
      change i.hom _ = _
      rw [← hl, ← hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [he, map_mul, va, vb]
    simp [t, AlgHom.liftEquiv_tmul]

private theorem specRestriction {A B : CommRingCat.{u}} (f : A ⟶ B)
    {T : Scheme.{u}} (c : T ⟶ Spec B) (U : T.Opens) :
    (Scheme.ΓSpecIso A).inv ≫ (c ≫ Spec.map f).appLE ⊤ U le_top =
      f ≫ (Scheme.ΓSpecIso B).inv ≫ c.appLE ⊤ U le_top := by
  rw [Scheme.Hom.comp_appLE, ← Category.assoc f, Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]
  rfl

theorem coordinates : Specs.GeoVolumeTwo.ScalarExtensionCoordinates.coordinates := by
  intro k K C _ _ _ _ _ _ _ Z T c q d H U hU
  let a := (Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ c.appLE ⊤ U le_top
  let b := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ d.appLE ⊤ (q ⁻¹ᵁ U) le_top
  let f := CommRingCat.ofHom (algebraMap k C)
  let g := CommRingCat.ofHom (algebraMap k K)
  have hp : IsPushout (f ≫ a) g (q.app U) b := by
    have he : q ⁻¹ᵁ U = q ⁻¹ᵁ U ⊓ d ⁻¹ᵁ ⊤ := (inf_eq_left.mpr le_top).symm
    have h := (isIso_pushoutSection_iff H (US := ⊤) le_top le_top he).mp
      (isIso_pushoutSection_of_isAffineOpen H le_top le_top he
        (isAffineOpen_top _) (isAffineOpen_top _) hU)
    refine h.of_iso (Scheme.ΓSpecIso _) (.refl _) (Scheme.ΓSpecIso _) (.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq]
      exact specRestriction f c U
    · erw [Scheme.Hom.appLE_eq_app]
      exact Scheme.ΓSpecIso_naturality g
    · simp [Scheme.Hom.appLE_eq_app]
    · simp [b]
  let : Algebra C Γ(T,U) := a.hom.toAlgebra
  obtain ⟨E,hE⟩ := algebraCoordinates k K C Γ(T,U) Γ(Z,q ⁻¹ᵁ U) (q.app U) b hp
  refine ⟨E, ?_⟩
  intro σ j e hj
  apply hE σ
  · rw [← Scheme.Hom.comp_appLE]
    suffices ∀ (m : T ⟶ T), m = 𝟙 T → ∀ w, m.appLE U U w = 𝟙 _ from this _ e _
    rintro _ rfl w
    simp [Scheme.Hom.appLE]
    exact T.presheaf.map_id _
  · unfold b
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
    change (Scheme.ΓSpecIso _).inv ≫ (j ≫ d).appLE ⊤ U le_top = _
    rw [hj]
    exact specRestriction (CommRingCat.ofHom σ.toRingHom) c U

end GeoVolumeTwo.ScalarExtensionCoordinates
