import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Refine
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Matching
import MathGenome.Internal.MultivariableAnalysis.D04.C15.FiniteGeometricUnionIntegral
noncomputable section
open Set
open scoped Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C06.NullCovers.Model (ContentZero)
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.PullbackCalculus.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model
open Specs.NotesR057.D04.U173.Refine
open D04.GeometricPatches (weighted_integrable patch_zero_dimension chain_integral_single
  geometric_equivalence_sound weighted_continuous finite_weight_localization)

namespace NotesR057.D04.U173.Refine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem integrable : integrableType := by
  intro d n O ω h p
  exact weighted_integrable p.patch ω h p.weight p.continuous

theorem points : pointsType := by
  intro n O p f
  exact patch_zero_dimension p.patch p.weight f

theorem transport : transportType := by
  rintro d n O ω h p q δ ⟨hs, ⟨e, he, hw⟩, _⟩
  simpa only [map_zsmul, chain_integral_single, one_smul] using
    geometric_equivalence_sound ω h _ _ (.reparam p q δ hs e he hw)

private lemma overlaps {d k : ℕ} (S : Fin k → Set (E d))
    (hz : ∀ i j, i ≠ j → ContentZero (S i ∩ S j)) :
    ∃ Z, ContentZero Z ∧ ∀ i j, i ≠ j → S i ∩ S j ⊆ Z := by
  let J := {a : Fin k × Fin k // a.1 ≠ a.2}
  let A : J → Set (E d) := fun a => S a.val.1 ∩ S a.val.2
  have aux (F : Finset J) : ContentZero (⋃ a ∈ F, A a) := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact D04.NullCovers.compact_null_contentZero _ isCompact_empty D04.ExceptionalSets.null_empty
    | @insert a F ha ih =>
      rw [Finset.set_biUnion_insert]
      exact D04.JordanRegions.contentZero_union (hz _ _ a.property) ih
  exact ⟨_, aux Finset.univ, fun i j hij =>
    subset_iUnion₂_of_subset (⟨(i,j), hij⟩ : J) (Finset.mem_univ _) (Subset.refl _)⟩

theorem subdivision {d n} {O : Set (E n)} (ω : FormField n d) (h : IsCrForm (some 0) O ω)
    (p : WeightedPatch d O) {k} (S : Fin k → Set (E d))
    (hj : ∀ i, Jordan (S i)) (hs : ∀ i, S i ⊆ p.patch.region)
    (hc : p.patch.region = ⋃ i, S i) (hz : ∀ i j, i ≠ j → ContentZero (S i ∩ S j)) :
    patchIntegral p.patch p.weight ω =
      ∑ i, patchIntegral (restrictPatch p.patch (S i) (hj i) (hs i)) p.weight ω := by
  obtain ⟨Z, hZ, hp⟩ := overlaps S hz
  let f := weightedCoefficient p.patch p.weight ω
  have hf : ContinuousOn f (closure (⋃ i, S i)) := by
    rw [← hc]
    exact weighted_continuous _ _ h _ p.continuous
  have e := (D04.GeometricUnion.coordinate_union_integral S hj Z hZ hp f hf).2.2
  rw [← hc] at e
  exact e

theorem intersections : intersectionsType := by
  intro d n O ω h p m l S T hS hT s t cs ct zs zt
  obtain ⟨Z, hZ, a⟩ := overlaps S zs
  obtain ⟨W, hW, b⟩ := overlaps T zt
  obtain ⟨hj, hr, hc, _⟩ := D04.GeometricUnion.coordinate_common_refinement S T hS hT
    Z W hZ hW a b (cs.symm.trans ct) (weightedCoefficient p.patch p.weight ω)
    (by rw [← cs]; exact weighted_continuous _ _ h _ p.continuous)
  refine ⟨hj, hr, hc, (subdivision ω h p S hS s cs zs).trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => hr i

theorem products : productsType := by
  intro d n O ω h p m l u v hu hv su sv
  have row (i : Fin m) := finite_weight_localization p.patch ω h
    (fun x => p.weight x * u i x) v (p.continuous.mul (hu i)) hv sv
  refine ⟨?_, row, ?_, (finite_weight_localization p.patch ω h p.weight u p.continuous hu su).trans
    (Finset.sum_congr rfl fun i _ => row i)⟩
  · intro i j
    dsimp [multiplyWeight]
    congr 1
    funext x
    exact mul_right_comm _ _ _
  · intro j
    refine (finite_weight_localization p.patch ω h (fun x => p.weight x * v j x) u
      (p.continuous.mul (hv j)) hu su).trans ?_
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun w => patchIntegral p.patch w ω) (funext fun x => mul_right_comm _ _ _)

theorem invariant : invariantType := by
  intro d n m O P ω h ι κ _ _ L R hr
  induction hr with
  | reindex L R e he =>
    unfold chain
    simp only [he]
    exact congrArg (patchChainIntegral ω) (Equiv.sum_comp e (fun i =>
      Finsupp.single (L i).weighted ((L i).multiplicity * signInt (L i).orientation))).symm
  | trans _ _ ih ig => exact ih.trans ig
  | append _ _ ih ig =>
    simp only [chain, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add] at *
    rw [ih, ig]
  | cover x k S hj hs hc hz =>
    simp only [chain, Fin.sum_univ_one, map_sum, chain_integral_single, D04.GeometricPatches.patchIntegral]
    rw [subdivision ω h x.weighted S hj hs hc hz, Finset.smul_sum]
    rfl
  | representative x q hr hf hw =>
    have e := geometric_equivalence_sound ω h _ _
      (.representative x.weighted q hr (by rw [hr]; exact hf) hw)
    simp only [chain_integral_single, one_smul] at e
    simp only [chain, Fin.sum_univ_one, chain_integral_single, e]
  | localize x k w smooth _ unity =>
    obtain ⟨V, _, hs, hu⟩ := unity
    have e := finite_weight_localization x.weighted.patch ω h x.weighted.weight w
      x.weighted.continuous (fun i => (smooth i).continuous.continuousOn)
      (fun y hy => hu _ (hs (mem_image_of_mem _ hy)))
    simp only [chain, Fin.sum_univ_one, map_sum, chain_integral_single, D04.GeometricPatches.patchIntegral]
    rw [e, Finset.smul_sum]
    rfl
  | transport x y hc =>
    obtain ⟨_, hm, δ, ht, hs⟩ := hc
    simp only [chain, Fin.sum_univ_one, chain_integral_single, D04.GeometricPatches.patchIntegral, hm, hs]
    rw [transport ω h _ _ δ ht, ← mul_smul, mul_assoc]

/-- Replace a refined subchain by its source in any additive context.
Symmetry gives the forward replacement with the same coefficient. -/
theorem reverse_in_context {d n m} {O : Set (E n)} {P : Fin m → Piece d O}
    (ω : FormField n d) (h : IsCrForm (some 0) O ω)
    {ι κ : Type} [Fintype ι] [Fintype κ] {L : ι → Occurrence P} {R : κ → Occurrence P}
    (hr : Refinement L R) (C : PatchChain d O) (a : ℤ) :
    patchChainIntegral ω (C + a • chain R) = patchChainIntegral ω (C + a • chain L) := by
  rw [map_add, map_add, map_zsmul, map_zsmul, invariant ω h hr]

end NotesR057.D04.U173.Refine
