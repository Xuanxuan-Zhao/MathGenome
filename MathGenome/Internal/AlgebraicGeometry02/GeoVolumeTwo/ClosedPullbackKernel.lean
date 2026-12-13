import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Stalk

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace GeoVolumeTwo.ClosedPullbackKernel

set_option backward.isDefEq.respectTransparency false

variable {W V X Y : Scheme.{0}}

private lemma ker_le_of_lift {j : W ⟶ V} [IsClosedImmersion j] (w : W)
    {R : CommRingCat.{0}} [IsLocalRing R] (q : V.presheaf.stalk (j w) ⟶ R)
    [IsLocalHom q.hom] (l : Spec R ⟶ W)
    (hl : l ≫ j = Spec.map q ≫ V.fromSpecStalk (j w)) :
    RingHom.ker (j.stalkMap w).hom ≤ RingHom.ker q.hom := by
  have e : SpecToEquivOfLocalRing V R (l ≫ j) = ⟨j w, q, inferInstance⟩ :=
    (congrArg (SpecToEquivOfLocalRing V R) hl).trans
      ((SpecToEquivOfLocalRing V R).apply_symm_apply ⟨j w, q, inferInstance⟩)
  obtain ⟨he, h⟩ := SpecToEquivOfLocalRing_eq_iff.mp e
  have hw : l (closedPoint R) = w := j.isClosedEmbedding.injective he
  subst w
  change Scheme.stalkClosedPointTo (l ≫ j) = _ ≫ q at h
  rw [Scheme.stalkClosedPointTo_comp, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl] at h
  rw [← h.trans (Category.id_comp q)]
  intro a ha
  change (Scheme.stalkClosedPointTo l).hom ((j.stalkMap _).hom a) = 0
  rw [RingHom.mem_ker.mp ha, map_zero]

/-- The kernel in the base change of a closed immersion is the extended kernel. -/
theorem kernel {j : W ⟶ V} {p : W ⟶ X} {f : V ⟶ Y} {i : X ⟶ Y}
    [IsClosedImmersion i] (sq : IsPullback j p f i) (w : W) :
    RingHom.ker (j.stalkMap w).hom =
      Ideal.map ((Y.presheaf.stalkCongr (.of_eq
        (show i (p w) = f (j w) from congrArg (fun a : W ⟶ Y => a w) sq.w.symm))).hom ≫
          f.stalkMap (j w)).hom (RingHom.ker (i.stalkMap (p w)).hom) := by
  have : IsClosedImmersion j :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsClosedImmersion) sq.flip inferInstance
  let e : i (p w) = f (j w) := congrArg (fun a : W ⟶ Y => a w) sq.w.symm
  let t := (Y.presheaf.stalkCongr (.of_eq e)).hom ≫ f.stalkMap (j w)
  let I := Ideal.map t.hom (RingHom.ker (i.stalkMap (p w)).hom)
  have comm : i.stalkMap (p w) ≫ p.stalkMap w = t ≫ j.stalkMap w := by
    have h := Scheme.Hom.stalkMap_congr_hom _ _ sq.w.symm w
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h
    exact h.trans (Category.assoc _ _ _).symm
  have inc : I ≤ RingHom.ker (j.stalkMap w).hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change (t ≫ j.stalkMap w).hom a = 0
    rw [← comm]
    change (p.stalkMap w).hom ((i.stalkMap (p w)).hom a) = 0
    rw [RingHom.mem_ker.mp ha, map_zero]
  refine le_antisymm ?_ inc
  -- The extension is proper by the first inclusion, so its quotient is local.
  have : Nontrivial (_ ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (RingHom.ker_ne_top _) inc)
  let R := CommRingCat.of (_ ⧸ I)
  let q : V.presheaf.stalk (j w) ⟶ R := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : IsLocalRing R := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have : IsLocalHom q.hom := IsLocalHom.of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  -- Descend the composite to the stalk on X and use the Cartesian square.
  have hk : RingHom.ker (i.stalkMap (p w)).hom ≤ RingHom.ker (t ≫ q).hom := by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem t.hom ha)
  let r : X.presheaf.stalk (p w) ⟶ R := CommRingCat.ofHom
    (RingHom.liftOfSurjective (i.stalkMap (p w)).hom (i.stalkMap_surjective _)
      ⟨(t ≫ q).hom, hk⟩)
  have hr : i.stalkMap (p w) ≫ r = t ≫ q :=
    CommRingCat.hom_ext (RingHom.liftOfSurjective_comp _ (i.stalkMap_surjective _)
      ⟨(t ≫ q).hom, hk⟩)
  let a := Spec.map q ≫ V.fromSpecStalk (j w)
  let b := Spec.map r ≫ X.fromSpecStalk (p w)
  have hab : a ≫ f = b ≫ i := by
    dsimp only [a, b]
    rw [Category.assoc, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk i, ← Spec.map_comp_assoc _ r, hr]
    simp only [t, Spec.map_comp_assoc, TopCat.Presheaf.stalkCongr_hom,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have h := ker_le_of_lift w q (sq.lift a b hab) (sq.lift_fst a b hab)
  intro z hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h hz)

end GeoVolumeTwo.ClosedPullbackKernel
