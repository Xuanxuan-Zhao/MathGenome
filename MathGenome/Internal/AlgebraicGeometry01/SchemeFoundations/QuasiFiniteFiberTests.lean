import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiFiniteFiberTests
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DimensionAtPointComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeFibers

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeFoundations.QuasiFiniteFiberTests

universe u

private theorem dimensionAt_eq_zero_of_isOpen_singleton {X : Scheme.{u}} {x : X}
    (hx : IsOpen ({x} : Set X)) : X.dimensionAt x = 0 := by
  unfold Scheme.dimensionAt
  apply le_antisymm
  · let U : X.Opens := ⟨{x}, hx⟩
    have : Subsingleton U := Set.subsingleton_singleton.coe_sort
    exact (iInf_le _ (⟨U, Set.mem_singleton x⟩ : {V : X.Opens // x ∈ V})).trans
      (topologicalKrullDim_zero_of_discreteTopology U)
  · refine le_iInf fun U ↦ Order.krullDim_nonneg_iff.mpr ?_
    let y : U.val := ⟨x, U.property⟩
    exact ⟨⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩⟩

private theorem isOpen_singleton_of_dimensionAt_eq_zero {k : Type u} [Field k]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    {x : X} (hx : X.dimensionAt x = 0) : IsOpen ({x} : Set X) := by
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let y : U := ⟨x, hxU⟩
  obtain ⟨d, _, r, _, hd, _, _, hyr, hr, _⟩ :=
    DimensionAtPointComponents.dimensionAtComponents g U hU y
  let W := U.toScheme.basicOpen r
  have hW : topologicalKrullDim W ≤ 0 := (hr.trans (hd.symm.trans hx)).le
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsLocallyArtinian W.toScheme :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero hW
  let z : W.toScheme := ⟨y, hyr⟩
  have hz : IsOpen ({z} : Set W.toScheme) := isOpen_discrete _
  have hzx : (W.ι ≫ U.ι) z = x := by
    rw [Scheme.Hom.comp_apply]
    rfl
  simpa only [Set.image_singleton, hzx] using
    (W.ι ≫ U.ι).isOpenEmbedding.isOpenMap _ hz

theorem quasiFiniteAtIffFiberDimensionAtEqZero {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) :
    f.QuasiFiniteAt x ↔ f.fiberDimensionAt x = 0 := by
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  let g := f.fiberToSpecResidueField (f x)
  have hg : LocallyOfFiniteType g := by
    change LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField (f x)))
    infer_instance
  exact ⟨dimensionAt_eq_zero_of_isOpen_singleton,
    @isOpen_singleton_of_dimensionAt_eq_zero _ _ _ g hg (f.asFiber x)⟩

theorem finiteFibersIffLocallyQuasiFinite {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] :
    (∀ s : S, Finite (f.fiber s)) ↔ LocallyQuasiFinite f := by
  rw [locallyQuasiFinite_iff_finite_preimage_singleton (f := f)]
  refine forall_congr' fun s ↦ ?_
  obtain ⟨e, _⟩ := SchemeFibers.fiber_homeomorphism f s
  exact e.toEquiv.finite_iff.trans Set.finite_coe_iff

end SchemeFoundations.QuasiFiniteFiberTests
