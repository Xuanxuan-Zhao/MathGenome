import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.StageTestFunctions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.StageInclusions
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Basic.Complex.BigOperators

namespace GeoEleven.D03

open AN06.Groups (UnitaryRepresentation)
open AN06.Groups.Haar (compactHaar)
open MeasureTheory BochnerTranslations Set

noncomputable section

abbrev stageTestFamily := @Specs.GeoEleven.D03.StageTestFunctions.stageTestFamily

private theorem stageTestFamily_denseRange
    {G K V : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : Subgroup K}
    {τ : UnitaryRepresentation J V}
    (ι : continuousInducedSubspace J τ →L[ℂ] inducedSubspace J τ)
    (hι : DenseRange ι) :
    DenseRange (fun t => stageTestFamily (G := G) ι t) := by
  classical
  rw [Metric.denseRange_iff]
  intro f ε hε
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨a, ha⟩ : ∃ a : G → continuousInducedSubspace J τ,
      ∀ x, dist (f x) (ι (a x)) < r := by
    exact Classical.skolem.mp (fun x => (Metric.denseRange_iff.mp hι) (f x) r hr)
  let U (x : G) := f ⁻¹' Metric.ball (ι (a x)) r
  have hU (x : G) : IsOpen (U x) := Metric.isOpen_ball.preimage f.continuous
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, ha x⟩)
  let center (i : Fin s.card) : G := (s.equivFin.symm i : s)
  have hcover : (univ : Set G) ⊆ ⋃ i, U (center i) := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hys, hyx⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨s.equivFin ⟨y, hys⟩, by simpa [center] using hyx⟩
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i => U (center i)) (fun i => hU (center i)) hcover
  let b (i : Fin s.card) : C(G, ℂ) := ⟨fun x => (p i x : ℂ),
    Complex.ofRealCLM.continuous.comp (p i).continuous⟩
  let test := stageTestFamily (G := G) ι ⟨s.card, b, a ∘ center⟩
  refine ⟨⟨s.card, b, a ∘ center⟩, ?_⟩
  change dist f test < ε
  refine ((ContinuousMap.dist_le (f := f) (g := test) hr.le).2 ?_).trans_lt (half_lt_self hε)
  intro x
  rw [dist_eq_norm]
  have hsum : ∑ i, p i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one (mem_univ x)
  have hsum_complex : ∑ i, b i x = 1 := by
    change ∑ i, (p i x : ℂ) = 1
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  have htest : test x = ∑ i, b i x • ι (a (center i)) := by
    change ι (∑ i, b i x • a (center i)) = _
    simp only [map_sum, map_smul]
  have hdiff : f x - test x = ∑ i, b i x • (f x - ι (a (center i))) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_complex, one_smul, htest]
  change ‖f x - test x‖ ≤ r
  rw [hdiff]
  calc
    ‖∑ i, b i x • (f x - ι (a (center i)))‖
        ≤ ∑ i, ‖b i x • (f x - ι (a (center i)))‖ := norm_sum_le _ _
    _ ≤ ∑ i, p i x * r := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      change ‖(p i x : ℂ)‖ * ‖f x - ι (a (center i))‖ ≤ p i x * r
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg i x)]
      by_cases hi : p i x = 0
      · simp [hi]
      · apply mul_le_mul_of_nonneg_left _ (p.nonneg i x)
        have hx : x ∈ U (center i) := hp i (subset_closure hi)
        change dist (f x) (ι (a (center i))) < r at hx
        rw [dist_eq_norm] at hx
        exact hx.le
    _ = r := by rw [← Finset.sum_mul, hsum, one_mul]

theorem stageTestDensity : Specs.GeoEleven.D03.StageTestFunctions.stageTestDensityType := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ H K hHK hH hK σ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let τ := transportToSubgroupOf hHK σ
  let W := inducedSubspace (H.subgroupOf K) τ
  let ι := continuousInducedToL2 τ
  have hJ : IsClosed (H.subgroupOf K : Set K) := isClosedSubgroupOf hH
  have hd₀ := stageTestFamily_denseRange (G := G) ι (continuousInducedToL2_denseRange τ hJ)
  have hd := (continuousToL2_denseRange G W).comp hd₀ (continuousToL2 G W).continuous
  let : CompactSpace (H.subgroupOf K) := isCompact_iff_compactSpace.mp hJ.isCompact
  let : CompleteSpace W := inducedSubspace_completeSpace τ
  refine ⟨ι, continuousInducedToL2_coe τ, hd, ‹CompleteSpace W›, ?_⟩
  intro ρ
  let : CompleteSpace (inducedSubspace K ρ) := inducedSubspace_completeSpace ρ
  let P := (inducedSubspace K ρ).orthogonalProjectionOnto
  have hP : Function.Surjective P := fun w =>
    ⟨w, (inducedSubspace K ρ).orthogonalProjectionOnto_mem_subspace_eq_self w⟩
  refine ⟨‹CompleteSpace (inducedSubspace K ρ)›, hP.denseRange.comp hd P.continuous, ?_⟩
  intro t
  exact ⟨continuousInductionAverage ρ (stageTestFamily ι t),
    continuousInductionAverage_apply ρ _, continuousToL2_continuousInductionAverage ρ _⟩

end

end GeoEleven.D03
