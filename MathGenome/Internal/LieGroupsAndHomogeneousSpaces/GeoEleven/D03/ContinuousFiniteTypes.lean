import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ContinuousFiniteTypes
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.RegularIsotypes
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.Unitarization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.InductionAverage
import Batteries.Tactic.OpenPrivate

namespace GeoEleven.D03.ContinuousFiniteTypes

open AN06.Groups InnerProductSpace
open Specs.GeoEleven.D03.ContinuousFiniteTypes
open Specs.GeoEleven.D03.ComplexActions
open Specs.GeoEleven.D03.RegularIsotypes
open Specs.GeoEleven.D03.MatrixBlockAction
open Specs.GeoEleven.D03.Unitarization
open BochnerTranslations

open private equiv_symm equiv_trans from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHarmonics
open private unitaryEquivalentOfIntertwiningLinearEquiv from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.UnitarySchur

noncomputable section

variable {G V W : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

local instance (S : Submodule ℂ V) : CompleteSpace S := FiniteDimensional.complete ℂ S

omit [FiniteDimensional ℂ V] in
private theorem irreducibleRestriction (π : UnitaryRepresentation G V)
    (S : Submodule ℂ V) (hS : IrreducibleSubspace (unitaryToRepresentation π) S) :
    (subrepresentation π S hS.1).IsIrreducible := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hne⟩ := S.ne_bot_iff.mp hS.2.1
    exact ⟨⟨⟨x, hx⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  · intro K _ hK
    have hinv : Invariant (unitaryToRepresentation π) (K.map S.subtype) := by
      rintro a _ ⟨x, hx, rfl⟩
      exact ⟨subrepresentation π S hS.1 a x, hK a x hx, rfl⟩
    have hinj := Submodule.map_injective_of_injective (f := S.subtype) Subtype.val_injective
    rcases hS.2.2 _ (Submodule.map_subtype_le S K) hinv with hk | hk
    · exact Or.inl (hinj (by simpa using hk))
    · exact Or.inr (hinj (by simpa using hk))

private theorem linearRange_le_isotypic [CompleteSpace V] [CompleteSpace W]
    (π : UnitaryRepresentation G V) (left : UnitaryRepresentation G W)
    (hπ : π.IsIrreducible) (T : V →ₗ[ℂ] W)
    (hT : ∀ a v, T (π a v) = left a (T v)) :
    T.range ≤ isotypicSubspace left π hπ := by
  by_cases hz : T = 0
  · simp [hz]
  have hK : π.IsInvariant T.ker := by
    intro a v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hT, hv, map_zero]
  have hker : T.ker = ⊥ := (hπ.2 _ T.ker.closed_of_finiteDimensional hK).resolve_right
    (fun h => hz (LinearMap.ker_eq_top.mp h))
  have hR : left.IsInvariant T.range := by
    rintro a _ ⟨v, rfl⟩
    exact ⟨π a v, hT a v⟩
  let e := LinearEquiv.ofInjective T (LinearMap.ker_eq_bot.mp hker)
  have he (a : G) (v : V) : e (π a v) = subrepresentation left T.range hR a (e v) := by
    exact Subtype.ext (hT a v)
  have hU : (subrepresentation left T.range hR).Equivalent π :=
    equiv_symm (unitaryEquivalentOfIntertwiningLinearEquiv
      π (subrepresentation left T.range hR) hπ e he)
  unfold isotypicSubspace
  exact (le_iSup (fun S : {S : Submodule ℂ W // ∃ hS : left.IsInvariant S,
    (subrepresentation left S hS).Equivalent π} => S.val) ⟨T.range, hR, hU⟩).trans
    (Submodule.le_topologicalClosure _)

private theorem isotypic_mono_of_equivalent
    {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    {π : UnitaryRepresentation G X} {η : UnitaryRepresentation G Y}
    {left : UnitaryRepresentation G Z} (hπ : π.IsIrreducible) (hη : η.IsIrreducible)
    (he : π.Equivalent η) : isotypicSubspace left π hπ ≤ isotypicSubspace left η hη := by
  unfold isotypicSubspace
  apply Submodule.topologicalClosure_mono
  apply iSup_le
  rintro ⟨S, hS, hcopy⟩
  exact le_iSup (fun D : {D : Submodule ℂ Z // ∃ hD : left.IsInvariant D,
    (subrepresentation left D hD).Equivalent η} => D.val) ⟨S, hS, equiv_trans hcopy he⟩

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℂ W]

private theorem regularIsotypic_le_continuousRange [CompleteSpace V] [CompleteSpace W]
    (π : UnitaryRepresentation G V) (hπ : π.IsIrreducible)
    (left : UnitaryRepresentation G (HaarL2 G W)) (hl : IsLeftRegular left) :
    isotypicSubspace left π hπ ≤ (continuousToL2 G W).toLinearMap.range := by
  let η := contragredient π
  let : FiniteDimensional ℂ (HilbertDual V) := MatrixBlockAction.hilbertDual_finiteDimensional
  have hη : η.IsIrreducible := MatrixBlockAction.contragredientIrreducible π hπ
  have hdual : (contragredient η).IsIrreducible :=
    MatrixBlockAction.contragredientIrreducible η hη
  have hle := isotypic_mono_of_equivalent (left := left) hπ hdual
    (MatrixBlockAction.contragredientInvolutive π)
  intro F hF
  have h := RegularIsotypes.vectorIsotype η (stdOrthonormalBasis ℂ (HilbertDual V))
    (stdOrthonormalBasis ℂ W) hη hdual left hl
  obtain ⟨f, hf, _⟩ := h.2.2.2 F (hle hF)
  exact ⟨f, hf.1⟩

theorem finiteIsotypicRange :
    Specs.GeoEleven.D03.ContinuousFiniteTypes.finiteIsotypicRangeType := by
  intro G V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ H hH σ π left hl T hT
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  obtain ⟨D, hD, _, _, hspan⟩ :=
    Unitarization.invariantFormSplitting (unitaryToRepresentation π)
      (InnerProductSpace.toCore : InnerProductSpace.Core ℂ V)
      (fun a x y => (π a).inner_map_map x y)
  let hinv (S : D) := (hD S.val S.property).1
  let hirr (S : D) := irreducibleRestriction π S.val (hD S.val S.property)
  refine ⟨D, hinv, hirr, hspan, ?_, ?_⟩
  · let A := (inducedSubspace H σ).subtype.comp T
    change A.range ≤ _
    rw [← Submodule.map_top, ← hspan, Submodule.map_iSup]
    apply iSup_le
    intro S
    have hS := linearRange_le_isotypic (subrepresentation π S.val (hinv S))
      left (hirr S) (A.comp S.val.subtype) (fun a v => hT a v.val)
    rw [LinearMap.range_comp, Submodule.range_subtype] at hS
    exact hS.trans
      (le_iSup (fun S : D =>
        isotypicSubspace left (subrepresentation π S.val (hinv S)) (hirr S)) S)
  · exact iSup_le fun S => regularIsotypic_le_continuousRange
      (subrepresentation π S.val (hinv S)) (hirr S) left hl

theorem existsUnique_continuousLift :
    Specs.GeoEleven.D03.ContinuousFiniteTypes.existsUnique_continuousLiftType := by
  intro G V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ H hH σ π left hl T hT
  obtain ⟨_, _, _, _, hT₁, hT₂⟩ := finiteIsotypicRange hH σ π left hl T hT
  let A := (inducedSubspace H σ).subtype.comp T
  let J := (continuousToL2 G W).toLinearMap
  have hA : ∀ v, A v ∈ J.range := fun v => hT₂ (hT₁ ⟨v, rfl⟩)
  have hinj : Function.Injective J := continuousToL2_injective G W
  let e := LinearEquiv.ofInjective J hinj
  let F := e.symm.toLinearMap.comp (A.codRestrict J.range hA)
  have hF (v : V) : continuousToL2 G W (F v) = (T v : HaarL2 G W) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨A v, hA v⟩)
  refine ⟨F, ⟨hF, ?_, ?_⟩, ?_⟩
  · intro a v g
    have h : F (π a v) =
        (F v).comp ⟨fun x => a⁻¹ * x, continuous_const.mul continuous_id⟩ := by
      apply hinj
      change continuousToL2 G W (F (π a v)) =
        continuousToL2 G W ((F v).comp ⟨fun x => a⁻¹ * x, continuous_const.mul continuous_id⟩)
      rw [hF, ← hl a (F v), hF]
      exact hT a v
    exact congrArg (fun f : C(G, W) => f g) h
  · intro h v g
    have hmem : continuousToL2 G W (F v) ∈ inducedSubspace H σ := by
      rw [hF]
      exact (T v).property
    exact ((continuousToL2_mem_inducedSubspace σ (F v)).mp hmem) h g
  · intro F' h'
    ext v : 1
    exact hinj ((h'.1 v).trans (hF v).symm)

end
end GeoEleven.D03.ContinuousFiniteTypes
