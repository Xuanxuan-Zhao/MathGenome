import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeComponentDimensions
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Order.ConditionallyCompleteLattice.Finset

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology
open Specs.SchemeComponentDimensions

universe u

namespace SchemeFoundations.SchemeComponentDimensions

private theorem vanishingSubschemeIsReduced {X : Scheme.{u}} (Z : Closeds X) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  apply (IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
  intro U
  change X.affineOpens at U
  change IsReduced (Spec (CommRingCat.of (_ ⧸ I.ideal U)))
  apply (affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  change ((Scheme.IdealSheafData.vanishingIdeal Z).ideal U).IsRadical
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem reducedComponentStructure (X : Scheme.{u}) (C : irreducibleComponents X) :
    let I := componentIdeal X C
    IsClosedImmersion I.subschemeι ∧ IsReduced I.subscheme ∧
      Set.range I.subschemeι = (C : Set X) ∧
      topologicalKrullDim I.subscheme = topologicalKrullDim (C : Set X) := by
  dsimp only
  have hRange : Set.range (componentIdeal X C).subschemeι = (C : Set X) := by
    rw [componentIdeal, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨inferInstance, vanishingSubschemeIsReduced _, hRange, ?_⟩
  rw [← hRange]
  let e := (componentIdeal X C).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  exact IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph

theorem chainContainedInComponent (X : Scheme.{u}) (p : LTSeries (IrreducibleCloseds X)) :
    ∃ C : irreducibleComponents X,
      (p.last : Set X) ⊆ C.1 ∧ ∀ i, (p i : Set X) ⊆ C.1 := by
  obtain ⟨C, hComponent, hLast⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible _ p.last.isIrreducible
  refine ⟨⟨C, hComponent⟩, hLast, fun i ↦ ?_⟩
  have hi : (p i : Set X) ⊆ (p.last : Set X) := p.monotone (Fin.le_last i)
  exact hi.trans hLast

theorem finiteComponents {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f] :
    (irreducibleComponents X).Finite := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  exact finite_irreducibleComponents_of_isNoetherian

/-- A chain of irreducible closed subsets contained in a subspace restricts to that subspace. -/
private theorem chainLengthLeSubspaceDimension {T : Type*} [TopologicalSpace T] {S : Set T}
    (p : LTSeries (IrreducibleCloseds T)) (hS : ∀ i, (p i : Set T) ⊆ S) :
    p.length ≤ topologicalKrullDim S := by
  have hRange (i : Fin (p.length + 1)) :
      (p i : Set T) ⊆ Set.range (Subtype.val : S → T) := by
    rw [Subtype.range_coe]
    exact hS i
  let restrict (i : Fin (p.length + 1)) : IrreducibleCloseds S :=
    ⟨Subtype.val ⁻¹' (p i : Set T),
      isIrreducible_iff_irreducibleSpace.mpr
        ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange (hRange i)).irreducibleSpace_iff.mpr
          (Subtype.irreducibleSpace (p i).isIrreducible)),
      (p i).isClosed.preimage continuous_subtype_val⟩
  have hStrict : StrictMono restrict := by
    intro i j hij
    change Subtype.val ⁻¹' (p i : Set T) ⊂ Subtype.val ⁻¹' (p j : Set T)
    rw [← Set.range_inter_ssubset_iff_preimage_ssubset,
      Set.inter_eq_right.mpr (hRange i), Set.inter_eq_right.mpr (hRange j)]
    exact p.strictMono hij
  exact (LTSeries.mk p.length restrict hStrict).length_le_krullDim

theorem dimensionSupComponents {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f] :
    topologicalKrullDim X =
      ⨆ C : irreducibleComponents X, topologicalKrullDim (componentIdeal X C).subscheme := by
  apply le_antisymm
  · change (⨆ p : LTSeries (IrreducibleCloseds X), (p.length : WithBot ℕ∞)) ≤ _
    apply iSup_le
    intro p
    obtain ⟨C, _, hChain⟩ := chainContainedInComponent X p
    calc
      (p.length : WithBot ℕ∞) ≤ topologicalKrullDim (C : Set X) :=
        chainLengthLeSubspaceDimension p hChain
      _ = topologicalKrullDim (componentIdeal X C).subscheme :=
        (reducedComponentStructure X C).2.2.2.symm
      _ ≤ _ := le_iSup (fun D ↦ topologicalKrullDim (componentIdeal X D).subscheme) C
  · apply iSup_le
    intro C
    rw [(reducedComponentStructure X C).2.2.2]
    exact topologicalKrullDim_subspace_le X (C : Set X)

theorem dimensionMaxComponent {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : Nonempty X) :
    ∃ C : irreducibleComponents X,
      topologicalKrullDim X = topologicalKrullDim (componentIdeal X C).subscheme ∧
        ∀ D : irreducibleComponents X,
          topologicalKrullDim (componentIdeal X D).subscheme ≤
            topologicalKrullDim (componentIdeal X C).subscheme := by
  have : Finite (irreducibleComponents X) := Set.finite_coe_iff.mpr (finiteComponents f)
  have : Nonempty (irreducibleComponents X) := by
    obtain ⟨x⟩ := hX
    exact ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  let dim (C : irreducibleComponents X) := topologicalKrullDim (componentIdeal X C).subscheme
  obtain ⟨C, hC⟩ := exists_eq_ciSup_of_finite (f := dim)
  refine ⟨C, (dimensionSupComponents f).trans hC.symm, fun D ↦ ?_⟩
  change dim D ≤ dim C
  rw [hC]
  exact le_iSup dim D

theorem dimensionEmpty (X : Scheme.{u}) (hX : IsEmpty X) : topologicalKrullDim X = ⊥ := by
  apply krullDim_eq_bot_iff.mpr
  refine ⟨fun Z ↦ ?_⟩
  obtain ⟨x, _⟩ := Z.isIrreducible.nonempty
  exact hX.false x

end SchemeFoundations.SchemeComponentDimensions
