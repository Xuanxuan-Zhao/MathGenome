import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DimensionAtPointComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeDimensionAtPoint
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeComponentDimensions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology
open Specs.SchemeComponentDimensions
open SchemeFoundations.SchemeComponentDimensions

namespace SchemeFoundations.DimensionAtPointComponents

universe u

/-- Restricting to the source of an open immersion preserves point dimension. -/
theorem dimensionAtOpenImmersion {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsOpenImmersion i] (x : X) : X.dimensionAt x = Y.dimensionAt (i x) := by
  have dimImage (V : X.Opens) : topologicalKrullDim ↥V = topologicalKrullDim ↥(i ''ᵁ V) := by
    let e := (i.isoImage V).hom.homeomorph
    exact e.isHomeomorph.topologicalKrullDim_eq e
  unfold Scheme.dimensionAt
  apply le_antisymm
  · apply le_iInf
    intro W
    calc
      _ ≤ topologicalKrullDim ↥(i ⁻¹ᵁ W.val) :=
        iInf_le _ (Subtype.mk (i ⁻¹ᵁ W.val) (show x ∈ i ⁻¹ᵁ W.val from W.property))
      _ = topologicalKrullDim ↥(i ''ᵁ i ⁻¹ᵁ W.val) := dimImage _
      _ ≤ _ := (IsEmbedding.inclusion (i.image_preimage_le W.val)).isInducing.topologicalKrullDim_le
  · apply le_iInf
    intro V
    calc
      _ ≤ topologicalKrullDim ↥(i ''ᵁ V.val) :=
        iInf_le _ (Subtype.mk (i ''ᵁ V.val) (i.apply_mem_image_iff.mpr V.property))
      _ = _ := (dimImage _).symm

private theorem componentIsIntegral {X : Scheme.{u}} (C : irreducibleComponents X) :
    IsIntegral (componentIdeal X C).subscheme := by
  let i := (componentIdeal X C).subschemeι
  obtain ⟨_, hReduced, hRange, _⟩ := reducedComponentStructure X C
  let e := i.isClosedEmbedding.isEmbedding.toHomeomorph
  have hIrred : IrreducibleSpace (Set.range i) := by
    rw [show Set.range i = (C : Set X) from hRange]
    exact Subtype.irreducibleSpace C.property.1
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨e.irreducibleSpace_iff.mpr hIrred, hReduced⟩

private theorem componentDimensionNat {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (C : irreducibleComponents X) :
    ∃ d : ℕ, topologicalKrullDim (componentIdeal X C).subscheme = (d : WithBot ℕ∞) := by
  let := componentIsIntegral C
  obtain ⟨d, hd, _⟩ := IntegralSchemeDimension.dimension k
    (componentIdeal X C).subscheme ((componentIdeal X C).subschemeι ≫ f)
  exact ⟨d, hd⟩

/-- The intersection with a component has the full component dimension if it is nonempty. -/
private theorem componentDimensionLeOpen {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (C : irreducibleComponents X) (V : X.Opens) {x : X}
    (hxC : x ∈ (C : Set X)) (hxV : x ∈ V) :
    topologicalKrullDim (componentIdeal X C).subscheme ≤ topologicalKrullDim ↥V := by
  let i := (componentIdeal X C).subschemeι
  have hRange : Set.range i = (C : Set X) := (reducedComponentStructure X C).2.2.1
  obtain ⟨y, hy⟩ := hRange.symm ▸ hxC
  let W := i ⁻¹ᵁ V
  let : Nonempty W := ⟨⟨y, show i y ∈ V from hy ▸ hxV⟩⟩
  let := componentIsIntegral C
  rw [← IntegralSchemeDimension.open_dimension k _ (i ≫ f) W]
  exact ((i.isClosedEmbedding.isInducing.comp IsInducing.subtypeVal).codRestrict
    (fun y : W ↦ y.property)).topologicalKrullDim_le

open private chainLengthLeSubspaceDimension from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeComponentDimensions

/-- A chain in an open set extends by closure to a chain in a component it meets. -/
private theorem openDimensionLe {X : Scheme.{u}} (V : X.Opens) {d : WithBot ℕ∞}
    (h : ∀ C : irreducibleComponents X, ∀ x : X, x ∈ V → x ∈ (C : Set X) →
      topologicalKrullDim (componentIdeal X C).subscheme ≤ d) :
    topologicalKrullDim ↥V ≤ d := by
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun p ↦ ?_
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (Subtype.val : V → X)
    V.isOpenEmbedding'
  let q := p.map (fun Z ↦ (e Z).val) (fun _ _ hLT ↦ e.strictMono hLT)
  obtain ⟨C, hLast, hChain⟩ := chainContainedInComponent X q
  obtain ⟨x, hx⟩ := (e p.last).property
  have hxLast : x.val ∈ (q.last : Set X) := hx
  have hdim := h C x.val x.property (hLast hxLast)
  rw [(reducedComponentStructure X C).2.2.2] at hdim
  exact (chainLengthLeSubspaceDimension q hChain).trans hdim

/-- Dimensions on an affine chart are attained on a principal neighbourhood
that avoids the components missing the point. -/
theorem dimensionAtComponents {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (U : X.Opens) (hU : IsAffineOpen U) (x : U) :
    ∃ (d : ℕ) (C : irreducibleComponents U.toScheme) (r : Γ(U.toScheme, ⊤)),
      x ∈ (C : Set U.toScheme) ∧
      X.dimensionAt x.1 = (d : WithBot ℕ∞) ∧
      topologicalKrullDim (componentIdeal U.toScheme C).subscheme = (d : WithBot ℕ∞) ∧
      (∀ D : irreducibleComponents U.toScheme, x ∈ (D : Set U.toScheme) →
        topologicalKrullDim (componentIdeal U.toScheme D).subscheme ≤ (d : WithBot ℕ∞)) ∧
      x ∈ U.toScheme.basicOpen r ∧
      topologicalKrullDim ↥(U.toScheme.basicOpen r) = (d : WithBot ℕ∞) ∧
      ∀ D : irreducibleComponents U.toScheme, x ∉ (D : Set U.toScheme) →
        Disjoint (↑(U.toScheme.basicOpen r) : Set U.toScheme) (D : Set U.toScheme) := by
  classical
  let : IsAffine U.toScheme := hU
  let g := U.ι ≫ f
  have hFinite := finiteComponents g
  let : Finite (irreducibleComponents U.toScheme) := Set.finite_coe_iff.mpr hFinite
  let Through := {C : irreducibleComponents U.toScheme // x ∈ (C : Set U.toScheme)}
  let : Nonempty Through :=
    ⟨⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
      mem_irreducibleComponent⟩⟩
  let dim (C : Through) := topologicalKrullDim (componentIdeal U.toScheme C.val).subscheme
  obtain ⟨C, hC⟩ := exists_eq_ciSup_of_finite (f := dim)
  obtain ⟨d, hd⟩ := componentDimensionNat g C.val
  have hMax (D : irreducibleComponents U.toScheme) (hxD : x ∈ (D : Set U.toScheme)) :
      topologicalKrullDim (componentIdeal U.toScheme D).subscheme ≤ (d : WithBot ℕ∞) := by
    change dim ⟨D, hxD⟩ ≤ _
    rw [← hd, show topologicalKrullDim (componentIdeal U.toScheme C.val).subscheme = dim C from rfl,
      hC]
    exact le_iSup dim ⟨D, hxD⟩
  let bad := {D ∈ irreducibleComponents U.toScheme | x ∉ D}
  have hClosed : IsClosed (⋃₀ bad) :=
    (hFinite.subset (fun _ hD ↦ hD.1)).isClosed_sUnion
      (fun D hD ↦ isClosed_of_mem_irreducibleComponents D hD.1)
  have hxGood : x ∈ (⋃₀ bad)ᶜ :=
    fun hx ↦ by
      obtain ⟨D, hD, hxD⟩ := Set.mem_sUnion.mp hx
      exact hD.2 hxD
  let V : U.toScheme.Opens := ⟨(⋃₀ bad)ᶜ, hClosed.isOpen_compl⟩
  obtain ⟨_, ⟨r, rfl⟩, hxr, hrV⟩ :=
    Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen U.toScheme) (show x ∈ V from hxGood)
  have hAvoid (D : irreducibleComponents U.toScheme) (hxD : x ∉ (D : Set U.toScheme)) :
      Disjoint (↑(U.toScheme.basicOpen r) : Set U.toScheme) (D : Set U.toScheme) := by
    apply Set.disjoint_left.mpr
    intro y hy hyD
    exact (hrV hy) (Set.mem_sUnion.mpr ⟨D, ⟨D.property, hxD⟩, hyD⟩)
  have hUpper : topologicalKrullDim ↥(U.toScheme.basicOpen r) ≤ (d : WithBot ℕ∞) := by
    apply openDimensionLe
    intro D y hy hyD
    by_cases hxD : x ∈ (D : Set U.toScheme)
    · exact hMax D hxD
    · exact ((Set.disjoint_left.mp (hAvoid D hxD)) hy hyD).elim
  have hLower (W : U.toScheme.Opens) (hxW : x ∈ W) :
      (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥W :=
    hd ▸ componentDimensionLeOpen g C.val W C.property hxW
  refine ⟨d, C.val, r, C.property, ?_, hd, hMax, hxr,
    le_antisymm hUpper (hLower _ hxr), hAvoid⟩
  change X.dimensionAt (U.ι x) = _
  rw [← dimensionAtOpenImmersion U.ι x]
  unfold Scheme.dimensionAt
  apply le_antisymm
  · exact (iInf_le _ (Subtype.mk (U.toScheme.basicOpen r) hxr)).trans hUpper
  · exact le_iInf fun W ↦ hLower W.val W.property

end SchemeFoundations.DimensionAtPointComponents
