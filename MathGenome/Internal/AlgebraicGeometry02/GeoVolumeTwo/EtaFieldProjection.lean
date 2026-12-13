import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFieldProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBasis
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.Affine

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
open Specs.GeoVolumeTwo.EtaFieldProjection
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFieldProjection
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem tensorProjection (L : K →ₗ[k] k) {A B : CommRingCat.{u}}
    (g : CommRingCat.of k ⟶ A) (s : CommRingCat.of K ⟶ B) (r : A ⟶ B)
    (H : IsPushout (CommRingCat.ofHom (algebraMap k K)) g s r) :
    (∃ D : B →+ A, ∀ b : K, ∀ x : A, D (s b * r x) = g (L b) * x) ∧
    (∀ P : B → Prop, (∀ b : K, ∀ x : A, P (s b * r x)) →
      (∀ x y, P x → P y → P (x + y)) → ∀ z, P z) := by
  let : Algebra k A := g.hom.toAlgebra
  let T := CommRingCat.isPushout_tensorProduct k K A
  let e : K ⊗[k] A ≃+* B := (T.isoIsPushout _ _ H).commRingCatIsoToRingEquiv
  have he (b : K) (x : A) : e (b ⊗ₜ[k] x) = s b * r x := by
    have hl : e (b ⊗ₜ[k] (1 : A)) = s b :=
      congr($(T.inl_isoIsPushout_hom _ _ H).hom b)
    have hr : e ((1 : K) ⊗ₜ[k] x) = r x :=
      congr($(T.inr_isoIsPushout_hom _ _ H).hom x)
    rw [← hl, ← hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  constructor
  · let d := (TensorProduct.lid k A).toLinearMap.comp (L.rTensor A)
    refine ⟨d.toAddMonoidHom.comp e.symm.toAddMonoidHom, fun b x => ?_⟩
    change d (e.symm (s b * r x)) = _
    rw [← he, e.symm_apply_apply]
    simp only [d, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, Algebra.smul_def]
    rfl
  · intro P ht ha z
    obtain ⟨t, rfl⟩ := e.surjective z
    induction t using TensorProduct.inductionOn with
    | tmul b x => rw [he]; exact ht b x
    | add x y hx hy => rw [map_add]; exact ha _ _ hx hy

private abbrev scalars {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of k)) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop

private theorem square {U V : Scheme.{u}} [IsAffine U] (g : U ⟶ Spec (CommRingCat.of k))
    (r : V ⟶ U) (s : V ⟶ Spec (CommRingCat.of K)) (h : IsPullback r s g (baseMap k K)) :
    IsPushout (CommRingCat.ofHom (algebraMap k K)) (scalars g) (scalars s) r.appTop := by
  apply (isPushout_appTop_of_isPullback h).flip.of_iso (Scheme.ΓSpecIso _)
    (Scheme.ΓSpecIso _) (Iso.refl _) (Iso.refl _)
  · apply (cancel_mono (Scheme.ΓSpecIso _).inv).mp
    simp [baseMap, Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  · simp [scalars]
  · simp [scalars]
  · simp

private theorem extendAffine {X : Scheme.{u}} (F G : AbSheaf X)
    (D : ∀ U : X.Etale, [IsAffine U.left] → F.obj.obj (op U) ⟶ G.obj.obj (op U))
    (nat : ∀ {U V : X.Etale} [IsAffine U.left] [IsAffine V.left] (a : U ⟶ V),
      F.obj.map a.op ≫ D U = D V ≫ G.obj.map a.op) :
    ∃ π : F ⟶ G, ∀ U : X.Etale, ∀ [IsAffine U.left], π.hom.app (op U) = D U := by
  let I := Scheme.AffineEtale.Spec X
  let T := I.sheafPushforwardContinuous AddCommGrpCat (Scheme.AffineEtale.topology X)
    X.smallEtaleTopology
  have : T.IsEquivalence := EtaBasis.affineComparison X _
  have aff (A : X.AffineEtale) : IsAffine (I.obj A).left := by
    rw [show (I.obj A).left = Spec A.left.unop from rfl]
    infer_instance
  let d : T.obj F ⟶ T.obj G := ⟨{
    app := fun A => @D (I.obj A.unop) (aff _)
    naturality := fun A B a => @nat _ _ (aff _) (aff _) (I.map a.unop) }⟩
  refine ⟨T.preimage d, ?_⟩
  intro U hU
  have : Etale U.hom := U.prop
  let A := Scheme.AffineEtale.mk (U.left.isoSpec.inv ≫ U.hom)
  let e : I.obj A ≅ U := MorphismProperty.Over.isoMk U.left.isoSpec.symm rfl
  have h : (T.preimage d).hom.app (op (I.obj A)) = @D _ (aff A) :=
    congrArg (fun m : T.obj F ⟶ T.obj G => m.hom.app (op A)) (T.map_preimage d)
  apply (cancel_mono (G.obj.map e.hom.op)).mp
  rw [← NatTrans.naturality, h]
  exact @nat _ _ (aff A) hU e.hom

private lemma scalar_map {U V : Scheme.{u}} (a : U ⟶ V)
    (g : V ⟶ Spec (CommRingCat.of k)) (b : k) :
    a.appTop (scalars g b) = scalars (a ≫ g) b := by
  rw [scalars, scalars, Scheme.Hom.comp_appTop]
  rfl

theorem projection : Specs.GeoVolumeTwo.EtaFieldProjection.projection.{u} := by
  intro k K _ _ _ X p L c Y f q hX hY
  let g (U : X.Etale) : U.left ⟶ Spec (CommRingCat.of k) := U.hom ≫ p
  let r (U : X.Etale) : pullback U.hom f ⟶ U.left := pullback.fst U.hom f
  let s (U : X.Etale) := pullback.snd U.hom f ≫ q
  have H (U : X.Etale) [IsAffine U.left] :
      IsPushout (CommRingCat.ofHom (algebraMap k K)) (scalars (g U))
        (scalars (s U)) (r U).appTop :=
    square _ _ _ ((IsPullback.of_hasPullback U.hom f).paste_vert
      (IsPullback.of_hasPullback p (baseMap k K)))
  have data (U : X.Etale) [IsAffine U.left] := tensorProjection L _ _ _ (H U)
  let D (U : X.Etale) [IsAffine U.left] := (data U).1.choose
  have hd (U : X.Etale) [IsAffine U.left] (b : K) (x : Γ(U.left, ⊤)) :
      D U (scalars (s U) b * (r U).appTop x) = scalars (g U) (L b) * x :=
    (data U).1.choose_spec b x
  let F := (direct AddCommGrpCat c f).obj ⟨functions Y, hY⟩
  let G : AbSheaf X := ⟨functions X, hX⟩
  suffices nat : ∀ {U V : X.Etale} [IsAffine U.left] [IsAffine V.left] (a : U ⟶ V)
      (z : Γ(pullback V.hom f, ⊤)),
      D U (((change f).map a).left.appTop z) = a.left.appTop (D V z) by
    obtain ⟨π, hπ⟩ := extendAffine F G (fun U _ => AddCommGrpCat.ofHom (D U))
      (by
        intro U V _ _ a
        apply ConcreteCategory.hom_ext
        exact nat a)
    refine ⟨π, ?_⟩
    intro U _ x
    constructor
    · intro b
      rw [hπ U]
      exact hd U b x
    · intro a
      have hw : (r U).appTop (scalars (g U) a) = scalars (s U) (algebraMap k K a) :=
        (congr($((H U).w).hom a)).symm
      change (r U).appTop (scalars (g U) a * x) = _ * (r U).appTop x
      rw [map_mul, hw]
      rfl
  intro U V _ _ a
  let t : pullback U.hom f ⟶ pullback V.hom f := ((change f).map a).left
  have hr : t ≫ r V = r U ≫ a.left := by simp [t, r]
  have hs : t ≫ s V = s U := by simp [t, s]
  have hg : a.left ≫ g V = g U := by
    simp only [g, ← Category.assoc, MorphismProperty.Over.w]
  change ∀ z, D U (t.appTop z) = a.left.appTop (D V z)
  apply (data V).2
  · intro b x
    have hx : t.appTop ((r V).appTop x) = (r U).appTop (a.left.appTop x) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hr,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [map_mul, scalar_map, hs, hx, hd, hd, map_mul, scalar_map, hg]
  · intro x y hx hy
    simp only [map_add, hx, hy]

end GeoVolumeTwo.EtaFieldProjection
