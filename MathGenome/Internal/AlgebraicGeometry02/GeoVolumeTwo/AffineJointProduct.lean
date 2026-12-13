import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.AffineJointProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.GeoVolumeTwo.AffineJointProduct
noncomputable section
namespace GeoVolumeTwo.AffineJointProduct

theorem productGood : Specs.GeoVolumeTwo.AffineJointProduct.productGood := by
  intro X Y Z p q hX hY h
  obtain ⟨hx, hx', hx''⟩ := hX
  obtain ⟨hy, hy', hy''⟩ := hY
  have : LocallyOfFiniteType p.left := MorphismProperty.of_isPullback h.flip hy
  have : QuasiCompact p.left := MorphismProperty.of_isPullback h.flip hy'
  have : IsSeparated p.left := MorphismProperty.of_isPullback h.flip hy''
  unfold good
  rw [← Over.w p]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

open AffineSpace in
private theorem affineProduct (m n : ℕ) :
    IsPullback (reindex (Fin.castAdd n : Fin m → Fin (m+n)) S)
      (reindex (Fin.natAdd m : Fin n → Fin (m+n)) S)
      (AffineSpace (Fin m) S ↘ S) (AffineSpace (Fin n) S ↘ S) := by
  refine IsPullback.mk' (by simp) ?_ ?_
  · intro T f g h₁ h₂
    apply AffineSpace.hom_ext
    · simpa using congrArg (fun t => t ≫ (AffineSpace (Fin m) S ↘ S)) h₁
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord] using congrArg (fun t => t.appTop (coord S j)) h₁
      · intro j
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord] using congrArg (fun t => t.appTop (coord S j)) h₂
  · intro T f g h
    refine ⟨homOfVector (f ≫ (AffineSpace (Fin m) S ↘ S))
      (Fin.addCases (fun j => f.appTop (coord S j)) (fun j => g.appTop (coord S j))), ?_, ?_⟩
    · apply AffineSpace.hom_ext
      · simp
      · intro j
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord, homOfVector_appTop_coord]
        simp
    · apply AffineSpace.hom_ext
      · simp [h]
      · intro j
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord, homOfVector_appTop_coord]
        simp

/-- Change the second factor of a product along a closed immersion. -/
private theorem changeFactor {B X Y P Q : SchemeOverRing ℂ}
    (p : P ⟶ B) (q : P ⟶ X) (r : Q ⟶ B) (s : Q ⟶ Y)
    (hp : IsPullback p.left q.left B.hom X.hom)
    (hr : IsPullback r.left s.left B.hom Y.hom)
    (j : X ⟶ Y) (hj : IsClosedImmersion j.left) :
    ∃ v : P ⟶ Q, IsPullback v.left q.left s.left j.left ∧
      IsClosedImmersion v.left ∧ v ≫ r = p ∧ v ≫ s = q ≫ j := by
  let l := hr.lift p.left (q.left ≫ j.left) (by rw [Category.assoc, Over.w j, hp.w])
  have hl : l ≫ r.left = p.left := hr.lift_fst _ _ _
  have hs : l ≫ s.left = q.left ≫ j.left := hr.lift_snd _ _ _
  let v : P ⟶ Q := Over.homMk l (by rw [← Over.w r, ← Category.assoc, hl, Over.w])
  have hv : IsPullback l q.left s.left j.left := by
    apply IsPullback.of_right _ hs hr
    rw [hl, Over.w]
    exact hp
  exact ⟨v, hv, MorphismProperty.of_isPullback hv.flip hj,
    Over.OverMorphism.ext hl, Over.OverMorphism.ext hs⟩

theorem jointEmbedding : Specs.GeoVolumeTwo.AffineJointProduct.jointEmbedding := by
  intro X Y Z p q hX _ hZ m n i j hi hj
  let a : A (m+n) ⟶ A m := Over.homMk (AffineSpace.reindex (Fin.castAdd n) S)
    (AffineSpace.reindex_over _ _)
  let b : A (m+n) ⟶ A n := Over.homMk (AffineSpace.reindex (Fin.natAdd m) S)
    (AffineSpace.reindex_over _ _)
  have hab : IsPullback a.left b.left (A m).hom (A n).hom := affineProduct m n
  let W : SchemeOverRing ℂ := Over.mk (pullback.fst X.hom (A n).hom ≫ X.hom)
  let r : W ⟶ X := Over.homMk (pullback.fst X.hom (A n).hom) rfl
  let s : W ⟶ A n := Over.homMk (pullback.snd X.hom (A n).hom)
    (pullback.condition.symm)
  have hrs : IsPullback r.left s.left X.hom (A n).hom :=
    IsPullback.of_hasPullback _ _
  have hn : good (A n) := by
    change LocallyOfFiniteType (AffineSpace (Fin n) S ↘ S) ∧
      QuasiCompact (AffineSpace (Fin n) S ↘ S) ∧ IsSeparated (AffineSpace (Fin n) S ↘ S)
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hw := productGood r s hX hn hrs
  obtain ⟨u, hu, cu, ub, ua⟩ := changeFactor s r b a hrs.flip hab.flip i hi
  obtain ⟨v, hv, cv, vr, vs⟩ := changeFactor p q r s hZ hrs j hj
  refine ⟨a, b, v ≫ u, hab, ?_, ?_, ?_, W, r, s, u, v, hw, hrs, hu, hv,
    cu, cv, ua, ub, vr, vs, rfl⟩
  · change IsClosedImmersion (v.left ≫ u.left)
    infer_instance
  · rw [Category.assoc, ua, ← Category.assoc, vr]
  · rw [Category.assoc, ub, vs]

end GeoVolumeTwo.AffineJointProduct
