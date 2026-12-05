import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompactExhaustion
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldModels
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothCutoffs
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothProperExhaustion
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothCutoffs
/-! The sum of cutoff complements is represented near each point by a finite
partial sum. Outside an exhaustion term, an initial segment equals one. -/
namespace Geo06.SmoothProperExhaustion

open Set Filter
open scoped Topology
open _root_.SmoothManifolds.ModelData (Euclidean ModelChart sectionSupport)
open _root_.SmoothManifolds.PartitionData (ScalarSmooth ScalarContDiff ScalarContDiffAt)
open _root_.SmoothManifolds.MapData (ManifoldContDiffToEuclideanAt)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothPartitions (MixedScalarSmoothValue)
open Specs.Geo06.SmoothCutoffs
open Specs.Geo06.SmoothProperExhaustion

universe u

private theorem smooth_add_cutoff_complement {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A : Set (MixedModelChartValue n M)} {f χ : M → ℝ}
    (hf : MixedScalarSmoothValue A f) (hχ : MixedScalarSmoothValue A χ) :
    MixedScalarSmoothValue A (fun x => f x + (1 - χ x)) := by
  intro x
  refine ⟨(hf x).1.add (continuousAt_const.sub (hχ x).1), ?_⟩
  intro e he hx
  obtain ⟨U, hU, hxU, F, hF, hF_eq⟩ := (hf x).2 e he hx
  obtain ⟨V, hV, hxV, G, hG, hG_eq⟩ := (hχ x).2 e he hx
  let H (z : Euclidean n) := F z + ((fun _ : Fin 1 => (1 : ℝ)) - G z)
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, H,
    (hF.mono inter_subset_left).add (contDiffOn_const.sub (hG.mono inter_subset_right)), ?_⟩
  filter_upwards [hF_eq, hG_eq] with y hFy hGy
  change F (e.2 y).val = _ at hFy
  change G (e.2 y).val = _ at hGy
  dsimp only [H]
  rw [hFy, hGy]
  rfl

private theorem exhaustion_of_cutoffs {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    (A : Set (MixedModelChartValue n M)) (K : ℕ → Set M)
    (hK : ∀ j, IsCompact (K j)) (hnest : ∀ j, K j ⊆ interior (K (j + 1)))
    (hcover : (⋃ (j : ℕ) (_ : 1 ≤ j), interior (K j)) = univ)
    (cutoff : ∀ j, ∃ χ : M → ℝ, MixedScalarSmoothValue A χ ∧ (∀ x, χ x ≤ 1) ∧
      EqOn χ (fun _ => 1) (K j) ∧ sectionSupport χ ⊆ interior (K (j + 1))) :
    ∃ ρ : M → ℝ, MixedScalarSmoothValue A ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ c : ℝ, IsCompact {x | ρ x ≤ c}) ∧ IsProperMap ρ := by
  classical
  choose χ hχ using cutoff
  have hmono : Monotone K :=
    monotone_nat_of_le_succ (fun j => (hnest j).trans interior_subset)
  have covering (x : M) : ∃ j, x ∈ interior (K j) := by
    have hx : x ∈ ⋃ (j : ℕ) (_ : 1 ≤ j), interior (K j) := by
      rw [hcover]
      exact mem_univ x
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact ⟨j, (mem_iUnion.mp hj).2⟩
  let partialSum (j : ℕ) (x : M) : ℝ := ∑ i ∈ Finset.range j, (1 - χ i x)
  let ρ (x : M) : ℝ := ∑ᶠ i, (1 - χ i x)
  have local_sum (j : ℕ) : EqOn ρ (partialSum j) (interior (K j)) := by
    intro y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra h
    have hji : j ≤ i := Nat.le_of_not_gt (fun hlt => h (Finset.mem_range.mpr hlt))
    exact hi (sub_eq_zero.mpr ((hχ i).2.2.1 (hmono hji (interior_subset hy))).symm)
  have partial_smooth (j : ℕ) : MixedScalarSmoothValue A (partialSum j) := by
    induction j with
    | zero =>
      have hzero : MixedScalarSmoothValue A (fun _ => 0) := by
        intro x
        exact ⟨continuousAt_const, fun _ _ _ =>
          ⟨univ, isOpen_univ, mem_univ _, fun _ => 0, contDiffOn_const, EventuallyEq.rfl⟩⟩
      simpa [partialSum] using hzero
    | succ j ih =>
      simpa only [partialSum, Finset.sum_range_succ] using
        smooth_add_cutoff_complement ih (hχ j).1
  have hρ : MixedScalarSmoothValue A ρ := by
    intro x
    obtain ⟨j, hj⟩ := covering x
    have heq : partialSum j =ᶠ[𝓝 x] ρ :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hj) (fun _ hy => (local_sum j hy).symm)
    refine ⟨((partial_smooth j x).1).congr heq, ?_⟩
    intro e he hx
    obtain ⟨U, hU, hxU, F, hF, hF_eq⟩ := (partial_smooth j x).2 e he hx
    refine ⟨U, hU, hxU, F, hF, hF_eq.trans ?_⟩
    filter_upwards [heq] with y hy
    rw [hy]
  have hcont : Continuous ρ := continuous_iff_continuousAt.mpr (fun x => (hρ x).1)
  have nonneg (i : ℕ) (x : M) : 0 ≤ 1 - χ i x := sub_nonneg.mpr ((hχ i).2.1 x)
  have compact_sublevel (c : ℝ) : IsCompact {x | ρ x ≤ c} := by
    obtain ⟨N, hN⟩ := exists_nat_gt c
    apply (hK N).of_isClosed_subset (isClosed_le hcont continuous_const)
    intro x hx
    by_contra hxK
    have first_terms (i : ℕ) (hi : i ∈ Finset.range N) : 1 - χ i x = 1 := by
      have hzero : χ i x = 0 := by
        by_contra hz
        have hin : x ∈ interior (K (i + 1)) := (hχ i).2.2.2 (subset_closure hz)
        exact hxK (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) (interior_subset hin))
      rw [hzero, sub_zero]
    have hpartial : partialSum N x = (N : ℝ) := by
      change (∑ i ∈ Finset.range N, (1 - χ i x)) = _
      rw [Finset.sum_congr rfl first_terms]
      simp
    obtain ⟨j, hj⟩ := covering x
    have hxmax : x ∈ interior (K (max N j)) := interior_mono (hmono (le_max_right N j)) hj
    have hbound : (N : ℝ) ≤ ρ x := calc
      (N : ℝ) = partialSum N x := hpartial.symm
      _ ≤ partialSum (max N j) x := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left N j)) (fun i _ _ => nonneg i x)
      _ = ρ x := (local_sum (max N j) hxmax).symm
    exact (not_lt_of_ge (hbound.trans hx)) hN
  refine ⟨ρ, hρ, fun x => finsum_nonneg (fun i => nonneg i x), compact_sublevel, ?_⟩
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hcont, fun L hL => ?_⟩
  obtain ⟨c, hc⟩ := hL.bddAbove
  exact (compact_sublevel c).of_isClosed_subset (hL.isClosed.preimage hcont) (fun _ hx => hc hx)

private theorem scalarSmooth_iff_in_mixed_atlas {n : ℕ} {kind : _root_.SmoothManifolds.ModelKind}
    {M : Type u} [TopologicalSpace M] (A : Set (ModelChart n kind M)) (f : M → ℝ) :
    ScalarSmooth A f ↔
      MixedScalarSmoothValue ((fun e => (⟨kind, e⟩ : MixedModelChartValue n M)) '' A) f := by
  simp only [ScalarContDiff, ScalarContDiffAt, ManifoldContDiffToEuclideanAt, MixedScalarSmoothValue]
  constructor
  · intro hf x
    refine ⟨(continuousAt_pi.mp (hf x).1) 0, ?_⟩
    rintro _ ⟨e, he, rfl⟩ hx
    exact (hf x).2 e he hx
  · intro hf x
    refine ⟨continuousAt_pi.mpr (fun _ => (hf x).1), ?_⟩
    intro e he hx
    exact (hf x).2 ⟨kind, e⟩ (mem_image_of_mem _ he) hx

theorem exists_smooth_exhaustion_conditional
    (cutoff : exists_smooth_cutoffType.{u}) : exists_smooth_exhaustionType.{u} := by
  intro n kind M _ S
  let : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨K, hK, hnest, hcover⟩ :=
    Geo06.CompactExhaustion.exists_compact_exhaustion S.topologicalManifold
  obtain ⟨ρ, hρ, hrest⟩ := exhaustion_of_cutoffs _ K hK hnest hcover (fun j => by
    obtain ⟨χ, hsmooth, hbounds, ⟨V, _, hKV, hV⟩, hsupport⟩ :=
      cutoff S (K j) (interior (K (j + 1))) (hK j).isClosed isOpen_interior (hnest j)
    exact ⟨χ, (scalarSmooth_iff_in_mixed_atlas _ _).mp hsmooth,
      fun x => (hbounds x).2, hV.mono hKV, hsupport⟩)
  exact ⟨ρ, (scalarSmooth_iff_in_mixed_atlas _ _).mpr hρ, hrest⟩

theorem exists_mixed_smooth_exhaustion_conditional
    (cutoff : exists_mixed_smooth_cutoffType.{u}) : exists_mixed_smooth_exhaustionType.{u} := by
  intro n M _ S
  let : T2Space M := S.hausdorff
  obtain ⟨T⟩ := (Geo06.ManifoldModels.nonempty_topologicalManifold_iff_mixed n M).mpr
    ⟨S.hausdorff, S.secondCountable, S.smoothStructure.val, S.smoothStructure.property.1.1⟩
  obtain ⟨K, hK, hnest, hcover⟩ := Geo06.CompactExhaustion.exists_compact_exhaustion T
  apply exhaustion_of_cutoffs S.smoothStructure.val K hK hnest hcover
  intro j
  obtain ⟨χ, hsmooth, hbounds, ⟨V, _, hKV, hV⟩, hsupport⟩ :=
    cutoff S (K j) (interior (K (j + 1))) (hK j).isClosed isOpen_interior (hnest j)
  exact ⟨χ, hsmooth, fun x => (hbounds x).2, hV.mono hKV, hsupport⟩

end Geo06.SmoothProperExhaustion

universe v8_closure_4c47a254929c3d35_u0
theorem _root_.«Geo06».«SmoothProperExhaustion».«exists_mixed_smooth_exhaustion» : _root_.«Specs».«Geo06».«SmoothProperExhaustion».«exists_mixed_smooth_exhaustionType».{v8_closure_4c47a254929c3d35_u0} :=
  @_root_.«Geo06».«SmoothProperExhaustion».«exists_mixed_smooth_exhaustion_conditional».{v8_closure_4c47a254929c3d35_u0} (@_root_.«Geo06».«SmoothCutoffs».«exists_mixed_smooth_cutoff».{v8_closure_4c47a254929c3d35_u0})
theorem _root_.«Geo06».«SmoothProperExhaustion».«exists_smooth_exhaustion» : _root_.«Specs».«Geo06».«SmoothProperExhaustion».«exists_smooth_exhaustionType».{v8_closure_4c47a254929c3d35_u0} :=
  @_root_.«Geo06».«SmoothProperExhaustion».«exists_smooth_exhaustion_conditional».{v8_closure_4c47a254929c3d35_u0} (@_root_.«Geo06».«SmoothCutoffs».«exists_smooth_cutoff».{v8_closure_4c47a254929c3d35_u0})
