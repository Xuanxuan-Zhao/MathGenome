import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperFiberDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiberDimensionOnSource
import Mathlib.Topology.Semicontinuity.Basic
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.FiberDimensionOnSource
open SchemeFoundations.SchemeComponentDimensions
open Specs.SchemeComponentDimensions

universe u

namespace SchemeFoundations.ProperFiberDimension

open private componentDimensionLeOpen from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DimensionAtPointComponents
open private dimensionAt_le_dim from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiberDimensionOnSource

private theorem exists_point_of_maximal_dimension {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] (s : S) (hne : Nonempty (f.fiber s)) :
    ∃ z : f.fiber s, (f.fiber s).dimensionAt z = topologicalKrullDim (f.fiber s) := by
  let g := f.fiberToSpecResidueField s
  have finiteType : LocallyOfFiniteType g := by
    change LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField s))
    infer_instance
  have quasiCompact : QuasiCompact g := by
    change QuasiCompact (pullback.snd f (S.fromSpecResidueField s))
    infer_instance
  obtain ⟨C, hC, _⟩ := @dimensionMaxComponent _ _ _ g finiteType quasiCompact hne
  obtain ⟨z, hz⟩ := C.property.1.nonempty
  refine ⟨z, le_antisymm (dimensionAt_le_dim z) ?_⟩
  rw [hC, Scheme.dimensionAt]
  exact le_iInf fun U ↦
    @componentDimensionLeOpen _ _ _ g finiteType quasiCompact C U.val z hz U.property

private theorem fiberDimensionAt_eq {X S : Scheme.{u}} (f : X ⟶ S)
    {s : S} {x : X} (hs : f x = s) (z : f.fiber s) (hx : f.fiberι s z = x) :
    f.fiberDimensionAt x = (f.fiber s).dimensionAt z := by
  subst s
  have hz : f.asFiber x = z :=
    (f.fiberι (f x)).isEmbedding.injective ((f.fiberι_asFiber x).trans hx.symm)
  unfold Scheme.Hom.fiberDimensionAt
  rw [hz]

theorem finiteFiberDimension {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] (s : S) (hne : Nonempty (f.fiber s)) :
    ∃ d : ℕ, topologicalKrullDim (f.fiber s) = (d : WithBot ℕ∞) := by
  obtain ⟨z, hz⟩ := exists_point_of_maximal_dimension f s hne
  let x := f.fiberι s z
  have hs : f x = s := (f.fiberHomeo s z).property
  obtain ⟨d, hd⟩ := finiteFiberDimensionAt f x
  exact ⟨d, hz.symm.trans ((fiberDimensionAt_eq f hs z rfl).symm.trans hd)⟩

theorem fiberDimensionEqBotIff {X S : Scheme.{u}} (f : X ⟶ S) (s : S) :
    topologicalKrullDim (f.fiber s) = ⊥ ↔ IsEmpty (f.fiber s) :=
  (f.fiber s).topologicalKrullDim_eq_bot_iff

theorem botLtFiberDimensionLocus {X S : Scheme.{u}} (f : X ⟶ S) :
    {s : S | ⊥ < topologicalKrullDim (f.fiber s)} = Set.range f := by
  ext s
  change ⊥ < topologicalKrullDim (f.fiber s) ↔ ∃ x : X, f x = s
  rw [bot_lt_iff_ne_bot, ne_eq, fiberDimensionEqBotIff, not_isEmpty_iff]
  constructor
  · rintro ⟨z⟩
    exact ⟨f.fiberι s z, (f.fiberHomeo s z).property⟩
  · rintro ⟨x, rfl⟩
    exact ⟨f.asFiber x⟩

theorem fiberDimensionGtLocus {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] (d : ℕ) :
    {s : S | (d : WithBot ℕ∞) < topologicalKrullDim (f.fiber s)} =
      f '' {x : X | (d : WithBot ℕ∞) < f.fiberDimensionAt x} := by
  ext s
  constructor
  · intro hs
    change (d : WithBot ℕ∞) < topologicalKrullDim (f.fiber s) at hs
    have hne : Nonempty (f.fiber s) := by
      rw [← not_isEmpty_iff, ← fiberDimensionEqBotIff, ← ne_eq, ← bot_lt_iff_ne_bot]
      exact bot_le.trans_lt hs
    obtain ⟨z, hz⟩ := exists_point_of_maximal_dimension f s hne
    let x := f.fiberι s z
    have hxs : f x = s := (f.fiberHomeo s z).property
    refine ⟨x, ?_, hxs⟩
    change (d : WithBot ℕ∞) < f.fiberDimensionAt x
    rwa [fiberDimensionAt_eq f hxs z rfl, hz]
  · rintro ⟨x, hx, rfl⟩
    exact lt_of_lt_of_le hx (dimensionAt_le_dim (f.asFiber x))

theorem upperSemicontinuousFiberDimension {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] :
    UpperSemicontinuous (fun s : S ↦ topologicalKrullDim (f.fiber s)) := by
  have hClosedRange : IsClosed (Set.range f) := by
    rw [← Set.image_univ]
    exact f.isClosedMap _ isClosed_univ
  have hOpenLevel (d : ℕ) :
      IsOpen {s : S | topologicalKrullDim (f.fiber s) ≤ (d : WithBot ℕ∞)} := by
    have hClosedSource : IsClosed {x : X | (d : WithBot ℕ∞) < f.fiberDimensionAt x} := by
      rw [← isOpen_compl_iff]
      simpa only [Set.compl_ofPred, not_lt] using isOpen_fiberDimensionAt_le f d
    have hClosedImage := f.isClosedMap _ hClosedSource
    rw [← fiberDimensionGtLocus f d, ← isOpen_compl_iff] at hClosedImage
    simpa only [Set.compl_ofPred, not_lt] using hClosedImage
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro b
  apply isOpen_iff_forall_mem_open.mpr
  intro s hs
  change topologicalKrullDim (f.fiber s) < b at hs
  by_cases hne : Nonempty (f.fiber s)
  · obtain ⟨d, hd⟩ := finiteFiberDimension f s hne
    refine ⟨{t | topologicalKrullDim (f.fiber t) ≤ (d : WithBot ℕ∞)},
      fun t ht ↦ lt_of_le_of_lt ht (hd ▸ hs), hOpenLevel d, hd.le⟩
  · have hd := (fiberDimensionEqBotIff f s).mpr (not_nonempty_iff.mp hne)
    have hb : (⊥ : WithBot ℕ∞) < b := hd ▸ hs
    have hEmptyLevel :
        {t : S | topologicalKrullDim (f.fiber t) = ⊥} = (Set.range f)ᶜ := by
      rw [← botLtFiberDimensionLocus f]
      ext t
      simp [bot_lt_iff_ne_bot]
    refine ⟨{t | topologicalKrullDim (f.fiber t) = ⊥},
      fun t ht ↦ ?_, hEmptyLevel ▸ hClosedRange.isOpen_compl, hd⟩
    change topologicalKrullDim (f.fiber t) < b
    exact (show topologicalKrullDim (f.fiber t) = ⊥ from ht).symm ▸ hb

end SchemeFoundations.ProperFiberDimension
