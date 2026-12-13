import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.KunnethRectSections
import Mathlib.AlgebraicGeometry.Morphisms.Flat

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Limits hiding pair
open Specs.GeoVolumeTwo.KunnethRectSections
open LinearAlgebraicGroups.Specs.OrderedCechComparison (groundRingHomOpen)
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.KunnethRectSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : Type u} [Field k]

private theorem tensorIso (A B C : CommRingCat.{u}) [Algebra k A] [Algebra k B] [Algebra k C]
    (f : A ⟶ C) (g : B ⟶ C)
    (H : IsPushout (CommRingCat.ofHom (algebraMap k A)) (CommRingCat.ofHom (algebraMap k B)) f g)
    (hc : ∀ r : k, f (algebraMap k A r) = algebraMap k C r) :
    ∃ e : (A ⊗[k] B) ≃ₗ[k] C, ∀ a b, e (a ⊗ₜ[k] b) = f a * g b := by
  let T := CommRingCat.isPushout_tensorProduct k A B
  let d : A ⊗[k] B ≃+* C := (T.isoIsPushout A B H).commRingCatIsoToRingEquiv
  have hl (a : A) : d (a ⊗ₜ[k] (1 : B)) = f a :=
    congr($(T.inl_isoIsPushout_hom A B H).hom a)
  have hr (b : B) : d ((1 : A) ⊗ₜ[k] b) = g b :=
    congr($(T.inr_isoIsPushout_hom A B H).hom b)
  let e : A ⊗[k] B ≃ₐ[k] C := { __ := d
                                commutes' := fun r => (hl (algebraMap k A r)).trans (hc r) }
  refine ⟨e.toLinearEquiv, fun a b => ?_⟩
  change d (a ⊗ₜ[k] b) = _
  rw [← hl, ← hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable (X Y : SchemeOverRing k)

private theorem oneRect (U : X.left.Opens) (V : Y.left.Opens) (W : (pair X Y).left.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : W = rect X Y U V) :
    ∃ e : ((coeff X).obj (op U) ⊗[k] (coeff Y).obj (op V)) ≃ₗ[k] (coeff (pair X Y)).obj (op W),
    ∀ a b, e (a ⊗ₜ[k] b) =
      (show Γ((pair X Y).left, W) from
        (pullback.fst X.hom Y.hom).appLE U W (hW.le.trans inf_le_left) a *
        (pullback.snd X.hom Y.hom).appLE V W (hW.le.trans inf_le_right) b) := by
  let := (groundRingHomOpen X U).toAlgebra
  let := (groundRingHomOpen Y V).toAlgebra
  let := (groundRingHomOpen (pair X Y) W).toAlgebra
  let f := (pullback.fst X.hom Y.hom).appLE U W (hW.le.trans inf_le_left)
  let g := (pullback.snd X.hom Y.hom).appLE V W (hW.le.trans inf_le_right)
  have hu : U ≤ X.hom ⁻¹ᵁ ⊤ := le_top
  have hv : V ≤ Y.hom ⁻¹ᵁ ⊤ := le_top
  have H := (isIso_pushoutSection_iff (IsPullback.of_hasPullback X.hom Y.hom) hv hu hW).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) hV hU)
  let i := Scheme.ΓSpecIso (CommRingCat.of k)
  refine tensorIso (k := k) Γ(X.left, U) Γ(Y.left, V) Γ((pair X Y).left, W) f g ?_ ?_
  · refine H.of_iso i (.refl _) (.refl _) (.refl _) ?_ ?_ (by simp [f]) (by simp [g])
    · change _ ≫ 𝟙 _ = i.hom ≫ i.inv ≫ X.hom.appLE ⊤ U hu
      rw [Iso.hom_inv_id_assoc, Category.comp_id]
    · change _ ≫ 𝟙 _ = i.hom ≫ i.inv ≫ Y.hom.appLE ⊤ V hv
      rw [Iso.hom_inv_id_assoc, Category.comp_id]
  · intro r
    change ((X.hom.appLE ⊤ U hu ≫ f) (i.inv r)) =
      ((pair X Y).hom.appLE ⊤ W le_top) (i.inv r)
    unfold f
    rw [Scheme.Hom.appLE_comp_appLE]
    rfl

private lemma restrictApp {A B : Scheme.{u}} (f : A ⟶ B)
    {U U' : B.Opens} {W W' : A.Opens} (i : U' ≤ U) (l : W' ≤ W)
    (h : W ≤ f ⁻¹ᵁ U) (h' : W' ≤ f ⁻¹ᵁ U') (a : Γ(B, U)) :
    A.presheaf.map (homOfLE l).op (f.appLE U W h a) =
      f.appLE U' W' h' (B.presheaf.map (homOfLE i).op a) := by
  have eq : f.appLE U W h ≫ A.presheaf.map (homOfLE l).op =
      B.presheaf.map (homOfLE i).op ≫ f.appLE U' W' h' := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) a

private theorem natural_of_pure (e : Family X Y) (he : Pure X Y e) : Natural X Y e := by
  intro U V W hU hV hW U' V' W' hU' hV' hW' i j l z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [TensorProduct.map_tmul, he, he]
    let f := pullback.fst X.hom Y.hom
    let g := pullback.snd X.hom Y.hom
    change (pair X Y).left.presheaf.map (homOfLE l).op
        (f.appLE U W (hW.le.trans inf_le_left) a *
         g.appLE V W (hW.le.trans inf_le_right) b) =
      f.appLE U' W' (hW'.le.trans inf_le_left) (X.left.presheaf.map (homOfLE i).op a) *
      g.appLE V' W' (hW'.le.trans inf_le_right) (Y.left.presheaf.map (homOfLE j).op b)
    rw [map_mul]
    exact congrArg₂ (· * ·) (restrictApp f i l _ _ a) (restrictApp g j l _ _ b)

theorem comparison : Specs.GeoVolumeTwo.KunnethRectSections.comparison.{u} := by
  intro k _ X Y
  choose e he using oneRect X Y
  exact ⟨e, he, natural_of_pure X Y e he⟩

end GeoVolumeTwo.KunnethRectSections
