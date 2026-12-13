import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaEnlargement
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ChowLemma
import Mathlib.RingTheory.Adjoin.FG

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.RelativeProjectiveSpace
universe u

namespace GeoVolumeTwo.ETAA04

/-- Pull back the immersion using the cartesian square of projective spaces. -/
private lemma pullImmersion {S T Z W : Scheme.{u}} {a : Z ⟶ S} {g : T ⟶ S}
    {b : W ⟶ Z} {q : W ⟶ T} (sq : IsPullback b q a g)
    (n : ℕ) (i : Z ⟶ (projectiveSpace S n).left) [IsImmersion i]
    (hi : i ≫ (projectiveSpace S n).hom = a) :
    ∃ j : W ⟶ (projectiveSpace T n).left, IsImmersion j ∧
      j ≫ (projectiveSpace T n).hom = q := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S n
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts T n
  obtain ⟨_, k, _, _, _, _, hk, _⟩ :=
    SchemeFoundations.RelativeProjectiveSpace.baseChange g n C D
  obtain ⟨j, hj, hq⟩ := hk.exists_lift (b ≫ i) q (by rw [Category.assoc, hi, sq.w])
  have outer : IsPullback b (j ≫ (projectiveSpace T n).hom)
      (i ≫ (projectiveSpace S n).hom) g := by rw [hq, hi]; exact sq
  have inner : IsPullback b j i k := outer.of_bot hj.symm hk
  exact ⟨j, MorphismProperty.of_isPullback (P := @IsImmersion) inner inferInstance, hq⟩

set_option backward.isDefEq.respectTransparency false in
theorem domination : Specs.GeoVolumeTwo.ETAA04.domination.{u} := by
  intro R _ X f hs hc ht
  obtain ⟨A, hA, Y, hY, hqc, hft, e, he⟩ :=
    EtaEnlargement.existsModel R (Over.mk f) hs hc ht
  have : IsNoetherianRing A := isNoetherianRing_of_fg hA
  obtain ⟨Z, p, _, n, i, hp, hsur, _, _, hi, htri, _⟩ :=
    ChowLemma.modification (CommRingCat.of A) Y.hom
  let g := Spec.map (CommRingCat.ofHom A.val.toRingHom)
  -- First pull back to the enlarged scheme over R.
  let r := pullback.fst Y.hom g
  let s := pullback.snd Y.hom g
  let t := pullback.snd p r
  have sq := (IsPullback.of_hasPullback p r).paste_vert (IsPullback.of_hasPullback Y.hom g)
  obtain ⟨j, hj, hjt⟩ := pullImmersion sq n i htri
  -- Restriction along the closed immersion into the enlargement.
  let l := pullback.fst t e.left
  let m := pullback.snd t e.left
  have hcomm : l ≫ t = m ≫ e.left := pullback.condition
  have hef : e.left ≫ s = f := Over.w e
  have eq : (l ≫ j) ≫ (projectiveSpace (Spec (CommRingCat.of R)) n).hom = m ≫ f := by
    rw [Category.assoc, hjt]
    change l ≫ t ≫ s = _
    rw [← Category.assoc, hcomm, Category.assoc, hef]
  refine ⟨_, m, n, l ≫ j, inferInstance, inferInstance, inferInstance, eq, ?_⟩
  intro hf
  let a := (projectiveSpace (Spec (CommRingCat.of R)) n).hom
  have : IsProper a := SchemeFoundations.ProperProjectiveSpace.isProper _ n
  have : IsProper ((l ≫ j) ≫ a) := by unfold a; rw [eq]; infer_instance
  have : IsProper (l ≫ j) := IsProper.of_comp (l ≫ j) a
  exact IsClosedImmersion.of_isPreimmersion _ (l ≫ j).isClosedMap.isClosed_range

end GeoVolumeTwo.ETAA04
