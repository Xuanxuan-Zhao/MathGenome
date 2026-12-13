import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Blowup
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReesProjectiveEmbedding
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReesImageIdealTwisting
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterExceptionalDivisor
import Mathlib.RingTheory.Flat.Localization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.ProjAffineBaseChange (grading structureMap ringBaseMap)
open Specs.SchemeFoundations.RelativeProj (relativeProj)
open SchemeFoundations

universe u
noncomputable section
namespace GeoVolumeTwo.Blowup

theorem charts : Specs.GeoVolumeTwo.Blowup.charts.{u} :=
  ⟨BlowupOfIdeal.blowupModel, BlowupOfIdeal.affineRees, BlowupOfIdeal.charts,
    BlowupOfIdeal.imageIdealSections, BlowupOfIdeal.chart_imageIdeal⟩

theorem exceptional : Specs.GeoVolumeTwo.Blowup.exceptional.{u} := by
  refine ⟨BlowupUniversalProperty.exceptionalCartier, ReesImageIdealTwisting.imageIdealTwisting, ?_⟩
  intro X I
  obtain ⟨M, hM⟩ := BlowupOfIdeal.blowupModel X I
  have hg := SmoothCenterExceptionalDivisor.reesGeneratedInDegreeOne M
  obtain ⟨_, G, _, ⟨T⟩⟩ := ProjTwistingLine.construction X M.algebra hg
  obtain ⟨e, _, _⟩ := ReesImageIdealTwisting.compareTwisting M G hg T
  exact ⟨M, hM, ⟨e⟩⟩

theorem universal : Specs.GeoVolumeTwo.Blowup.universal.{u} :=
  ⟨BlowupUniversalProperty.universalProperty, BlowupUniversalProperty.offCenter,
    BlowupUniversalProperty.boundaryCases⟩

theorem baseChange : Specs.GeoVolumeTwo.Blowup.baseChange.{u} := by
  refine ⟨BlowupUniversalProperty.flatBaseChange, ?_⟩
  intro R S _ _ _ T _
  apply Flat.SpecMap_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S T)

theorem projective : Specs.GeoVolumeTwo.Blowup.projective.{u} := by
  refine ⟨ReesProjectiveEmbedding.projective_of_localGenerators, ?_⟩
  intro X _ I n s hs
  let W : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  have hW (U : X.affineOpens) : U ≤ W := show U.1 ≤ ⊤ from le_top
  let t (U : X.affineOpens) (j : Fin (n+1)) : I.ideal U :=
    ⟨X.presheaf.map (homOfLE (hW U)).op (s j),
      I.ideal_le_comap_ideal (hW U) (hs ▸ Ideal.subset_span (Set.mem_range_self j))⟩
  refine ReesProjectiveEmbedding.projective_of_localGenerators X I n (fun _ => True)
    (fun x => ⟨W, trivial, show x ∈ (⊤ : X.Opens) from trivial⟩)
    (fun _ _ => trivial) (fun U => t U.val) ?_ ?_
  · intro U
    have h := I.map_ideal (hW U.val)
    rw [← hs, Ideal.map_span, ← Set.range_comp] at h
    exact h
  · intro U V h
    refine ⟨1, fun j => ?_⟩
    simp only [Units.val_one, one_mul, t, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl

private theorem fibrePiece {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (D : ℕ → Submodule R B) [GradedAlgebra D] (J : Ideal R) (n : ℕ)
    (a : (J ^ n : Ideal R) ≃ₗ[R] D n) :
    let P : Ideal R := J ^ n
    let Q := J • (⊤ : Submodule R P)
    (∀ x : P, x ∈ Q ↔ x.val ∈ J ^ (n+1)) ∧
    ∃ e : (P ⧸ Q) ≃ₗ[R] grading (R ⧸ J) D n, ∀ x : P,
      (e (Submodule.Quotient.mk x) : (R ⧸ J) ⊗[R] B) =
        (1 : R ⧸ J) ⊗ₜ[R] (a x : B) := by
  intro P Q
  constructor
  · intro x
    rw [pow_succ']
    exact Submodule.mem_smul_top_iff J P x
  · obtain ⟨b, hb⟩ := ProjAffineBaseChange.gradedPieces (S := R ⧸ J) D n
    refine ⟨(TensorProduct.quotTensorEquivQuotSMul P J).symm ≪≫ₗ
      (a.lTensor (R ⧸ J)) ≪≫ₗ b.restrictScalars R, fun x => ?_⟩
    exact hb 1 (a x)

theorem fibre : Specs.GeoVolumeTwo.Blowup.fibre.{u} := by
  refine ⟨SmoothCenterExceptionalDivisor.exceptionalRelativeProj, ?_⟩
  intro X I
  obtain ⟨M, hM⟩ := BlowupOfIdeal.blowupModel X I
  refine ⟨M, hM, ?_⟩
  intro U R J K G
  constructor
  · rw [hM]
    obtain ⟨H⟩ := RelativeProj.gluing X M.algebra
    obtain ⟨h, hp⟩ := ProjAffineBaseChange.isPullback (S := K) (M.algebra.grading U.1)
    have hi : IsPullback (𝟙 (M.algebra.chart U)) (structureMap (M.algebra.grading U.1))
        (M.algebra.chartBase U) U.2.isoSpec.inv :=
      IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩
    have hc := hi.paste_horiz (H.isPullback U).flip
    exact ⟨_, hp.paste_horiz hc⟩
  · intro n
    exact fibrePiece (M.algebra.grading U.1) J n
      ((LinearEquiv.ofEq _ _ (powerSections_affine I U n).symm) ≪≫ₗ M.term U.1 n)

end GeoVolumeTwo.Blowup
