import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DoubledOriginNonseparated
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DiagonalCriteria
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GluedAffineLines
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrimeSpectrumTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SchemeFoundations.DoubledOriginNonseparated

open Specs.SchemeFoundations.GluedAffineLines
open Specs.SchemeFoundations.DoubledOriginNonseparated (mixedProduct productChart)

theorem product_chart :
    Specs.SchemeFoundations.DoubledOriginNonseparated.product_chart.{u} := by
  intro k _
  have : IsIso (chart k .identity true ≫ doubledOriginProjection k) := by
    rw [GluedAffineLines.doubled_projection_on_charts k true]
    infer_instance
  have square : IsPullback (𝟙 (affineLine k)) (𝟙 (affineLine k))
      (chart k .identity false ≫ doubledOriginProjection k)
      (chart k .identity true ≫ doubledOriginProjection k) :=
    IsPullback.of_horiz_isIso ⟨by
      simpa only [Category.id_comp] using
        (GluedAffineLines.doubled_projection_on_charts k false).trans
          (GluedAffineLines.doubled_projection_on_charts k true).symm⟩
  refine ⟨square.isoPullback, square.isoPullback_hom_fst, square.isoPullback_hom_snd, ?_⟩
  have chartsOpen := (GluedAffineLines.charts_are_open_and_cover k .identity).1
  unfold productChart
  exact @Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (chartsOpen false) (chartsOpen true) inferInstance

private theorem identity_overlap_hom (k : Type u) [Field k] :
    (overlapIso k .identity).hom = 𝟙 _ := by
  change Spec.map (𝟙 _) = 𝟙 _
  exact Spec.map_id _

theorem diagonal_on_product_chart :
    Specs.SchemeFoundations.DoubledOriginNonseparated.diagonal_on_product_chart.{u} := by
  intro k _ e hfst hsnd j Δ D
  let p := doubledOriginProjection k
  have diagonal_fst : Δ ≫ pullback.fst p p = 𝟙 _ := pullback.diagonal_fst p
  have diagonal_snd : Δ ≫ pullback.snd p p = 𝟙 _ := pullback.diagonal_snd p
  have left_eq : j ≫ pullback.fst p p = chart k .identity false := by
    change (e.hom ≫ productChart k) ≫ pullback.fst (doubledOriginProjection k)
      (doubledOriginProjection k) = _
    erw [Category.assoc, productChart, pullback.lift_fst, ← Category.assoc, hfst,
      Category.id_comp]
  have right_eq : j ≫ pullback.snd p p = chart k .identity true := by
    change (e.hom ≫ productChart k) ≫ pullback.snd (doubledOriginProjection k)
      (doubledOriginProjection k) = _
    erw [Category.assoc, productChart, pullback.lift_snd, ← Category.assoc, hsnd,
      Category.id_comp]
  have preimage_eq : j ⁻¹' Set.range Δ = D := by
    ext x
    change (∃ z, Δ z = j x) ↔ x ∈ D
    constructor
    · rintro ⟨z, hz⟩
      -- The two projections put the diagonal point in both glued charts.
      have hleft : z = chart k .identity false x := by
        have h := congrArg (fun y => pullback.fst p p y) hz
        change (Δ ≫ pullback.fst p p) z = (j ≫ pullback.fst p p) x at h
        rw [diagonal_fst, left_eq] at h
        exact h
      have hright : z = chart k .identity true x := by
        have h := congrArg (fun y => pullback.snd p p y) hz
        change (Δ ≫ pullback.snd p p) z = (j ≫ pullback.snd p p) x at h
        rw [diagonal_snd, right_eq] at h
        exact h
      have hmem : z ∈ Set.range (punctureInclusion k ≫ chart k .identity false) := by
        rw [(GluedAffineLines.overlap_eq_intersection k .identity).1]
        exact ⟨⟨x, hleft.symm⟩, ⟨x, hright.symm⟩⟩
      obtain ⟨y, hy⟩ := hmem
      have : IsOpenImmersion (chart k .identity false) :=
        (GluedAffineLines.charts_are_open_and_cover k .identity).1 false
      have hyx : punctureInclusion k y = x :=
        (chart k .identity false).isOpenEmbedding.injective (hy.trans hleft)
      change x ∈ (puncturedOpen k : Set (affineLine k))
      rw [← GluedAffineLines.puncture_range k]
      exact ⟨y, hyx⟩
    · intro hx
      change x ∈ (puncturedOpen k : Set (affineLine k)) at hx
      rw [← GluedAffineLines.puncture_range k] at hx
      obtain ⟨y, hy⟩ := hx
      have overlap := (GluedAffineLines.overlap_is_pullback k .identity).w
      rw [identity_overlap_hom k, Category.id_comp] at overlap
      -- Compare the maps on the overlap as scheme morphisms before evaluating at a point.
      have factored : (punctureInclusion k ≫ chart k .identity false) ≫ Δ =
          punctureInclusion k ≫ j := by
        apply pullback.hom_ext (f := p) (g := p)
        · erw [Category.assoc, diagonal_fst, Category.comp_id,
            Category.assoc (punctureInclusion k) j, left_eq]
          rfl
        · erw [Category.assoc, diagonal_snd, Category.comp_id,
            Category.assoc (punctureInclusion k) j, right_eq]
          exact overlap
      refine ⟨chart k .identity false x, ?_⟩
      have hy' := congrArg (fun f : laurentSpectrum k ⟶ pullback p p => f y) factored
      change Δ (chart k .identity false (punctureInclusion k y)) =
        j (punctureInclusion k y) at hy'
      rwa [hy] at hy'
  refine ⟨preimage_eq, ?_⟩
  rw [← preimage_eq, Set.image_preimage_eq_inter_range]

theorem generic_point_and_origin :
    Specs.SchemeFoundations.DoubledOriginNonseparated.generic_point_and_origin.{u} := by
  intro k _
  let η : PrimeSpectrum (Polynomial k) := ⊥
  refine ⟨η, ?_, ?_, ?_⟩
  · change closure ({η} : Set (PrimeSpectrum (Polynomial k))) = Set.univ
    rw [PrimeSpectrumTopology.closure_of_point (Polynomial k)]
    exact PrimeSpectrum.zeroLocus_bot
  · change Polynomial.X ∉ (⊥ : Ideal (Polynomial k))
    exact fun h => Polynomial.X_ne_zero (Ideal.mem_bot.mp h)
  · exact fun h => h (Ideal.subset_span (Set.mem_singleton _))

theorem projection_not_separated :
    Specs.SchemeFoundations.DoubledOriginNonseparated.projection_not_separated.{u} := by
  intro k _ h
  obtain ⟨e, hfst, hsnd, _⟩ := product_chart k
  have hclosed := (DiagonalCriteria.isSeparated_iff_isClosed_diagonal _).mp h
  have hclosed' := hclosed.preimage (e.hom ≫ productChart k).continuous
  rw [(diagonal_on_product_chart k e hfst hsnd).1] at hclosed'
  obtain ⟨η, hη, hη_mem, h₀⟩ := generic_point_and_origin k
  have hall : Set.univ ⊆ (puncturedOpen k : Set (affineLine k)) := by
    rw [← hη]
    exact closure_minimal (Set.singleton_subset_iff.mpr hη_mem) hclosed'
  exact h₀ (hall (Set.mem_univ _))

end SchemeFoundations.DoubledOriginNonseparated
