import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ChowLemma
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowModification
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionResidualCycle

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Specs.SchemeFoundations.RelativeProjectiveSpace
universe u

namespace GeoVolumeTwo.ChowLemma

theorem modification : Specs.GeoVolumeTwo.ChowLemma.modification.{u} :=
  SchemeFoundations.ChowModification.exists_modification

/-- Compute the map of function fields on a common open subscheme. -/
lemma genericStalkIso {X Z V : Scheme.{u}} [IsIntegral X] [IsIntegral Z] [IsIntegral V]
    (j : V ⟶ Z) [IsOpenImmersion j] (q : Z ⟶ X) [IsOpenImmersion (j ≫ q)] :
    q (genericPoint Z) = genericPoint X ∧ IsIso (q.stalkMap (genericPoint Z)) := by
  rw [← genericPoint_eq_of_isOpenImmersion j]
  refine ⟨genericPoint_eq_of_isOpenImmersion (j ≫ q), ?_⟩
  have h : IsIso ((j ≫ q).stalkMap (genericPoint V)) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at h
  exact (isIso_comp_right_iff (q.stalkMap (j (genericPoint V))) (j.stalkMap (genericPoint V))).mp h

set_option backward.isDefEq.respectTransparency false in
theorem integralModification : Specs.GeoVolumeTwo.ChowLemma.integralModification.{u} := by
  intro A _ X _ f _ _ _
  obtain ⟨Y, p, U, N, i, hp, hs, hd, he, hi, hbase, hc⟩ := modification A f
  let V := p ⁻¹ᵁ U
  have : Nonempty V.toScheme := by
    obtain ⟨x, hx⟩ := hd.nonempty
    obtain ⟨y, rfl⟩ := p.surjective x
    exact ⟨⟨y, hx⟩⟩
  have : IsOpenImmersion (V.ι ≫ p) := by
    rw [← morphismRestrict_ι p U]
    infer_instance
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion (V.ι ≫ p)
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f)
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (p ≫ f)).mp inferInstance
  have : IsNoetherian Y := ⟨⟩
  have : NoetherianSpace V := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact V.ι := inferInstance
  -- The schematic image is integral, hence gives the reduced closure.
  have hZ := (SchemeFoundations.MovingProjectionResidualCycle.integralImage V.ι).1
  let q := V.ι.imageι ≫ p
  have hq : IsProper q := inferInstance
  have hres : IsIso (V.ι.imageι ∣_ V) := by
    have h := SchemeFoundations.SchematicClosure.closure_iso_over_openImmersion V.ι
    rw [V.opensRange_ι] at h
    exact h
  have hqU : IsIso (q ∣_ U) := by
    rw [morphismRestrict_comp]
    infer_instance
  have : IsOpenImmersion (V.ι.toImage ≫ q) := by
    dsimp [q]
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    infer_instance
  have : IsDominant q := by
    refine ⟨hd.mono ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := p.surjective x
    refine ⟨V.ι.toImage ⟨y, hx⟩, ?_⟩
    have h : V.ι.toImage ≫ q = V.ι ≫ p := by simp [q]
    exact congrArg (fun a : V.toScheme ⟶ X => a ⟨y, hx⟩) h
  refine ⟨_, hZ, q, U, N, V.ι.imageι ≫ i, hq, inferInstance, hd, hqU,
    inferInstance, ?_, ?_, genericStalkIso V.ι.toImage q⟩
  · simp only [Category.assoc, hbase, q]
  · intro hf
    have := hc hf
    infer_instance

end GeoVolumeTwo.ChowLemma
