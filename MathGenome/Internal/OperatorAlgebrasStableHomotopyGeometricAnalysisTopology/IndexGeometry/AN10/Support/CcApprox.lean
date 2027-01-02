import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CcApprox
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace IndexGeometry.AN10.CcApprox
open MeasureTheory Haar.Spec Set
universe u v

variable {G : Type u} [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private theorem weights {S K : Set G} (hS : IsCompact S) (hSK : S ⊆ interior K)
    (P : G → E) (hp : Continuous P) {r : ℝ} (hr : 0 < r) :
    ∃ (s : Finset G) (f : G → Cc G), (↑s : Set G) ⊆ S ∧
      (∀ i ∈ s, tsupport (f i) ⊆ K) ∧
      (∀ x, ∑ i ∈ s, ‖f i x‖ ≤ 1) ∧
      (∀ x ∈ S, ∑ i ∈ s, f i x = 1) ∧
      ∀ x i, f i x ≠ 0 → ‖P x - P i‖ ≤ r := by
  classical
  let U := fun i => interior K ∩ {x | ‖P x - P i‖ < r}
  have ho (i) : IsOpen (U i) :=
    isOpen_interior.inter (isOpen_lt (hp.sub continuous_const).norm continuous_const)
  obtain ⟨b, hb, hfin, hcov⟩ := hS.elim_finite_subcover_image (b := S) (c := U)
    (fun i _ => ho i) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, hSK hx, by simpa using hr⟩)
  let V := fun i => if i ∈ b then U i else ∅
  have sub (i x) (hx : x ∈ V i) : i ∈ b ∧ x ∈ U i := by
    by_cases hi : i ∈ b
    · exact ⟨hi, by simpa [V, hi] using hx⟩
    · simp [V, hi] at hx
  have hloc : LocallyFinite V := by
    intro x
    refine ⟨univ, Filter.univ_mem, hfin.subset ?_⟩
    rintro i ⟨y, hy, _⟩
    exact (sub i y hy).1
  have hv : S ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i, by simpa [V, hi] using hxi⟩
  obtain ⟨p, hsub, hc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    hS V (by intro i; unfold V; split; exact ho i; exact isOpen_empty) hloc hv
  let f : G → Cc G := fun i =>
    ⟨⟨fun x => (p i x : ℂ), Complex.continuous_ofReal.comp (p i).continuous⟩,
      (hc i).comp_left (g := Complex.ofReal) (by simp)⟩
  have hts (i) : tsupport (f i) ⊆ V i :=
    (tsupport_comp_subset Complex.ofReal_zero (p i)).trans (hsub i)
  have hsum (x) : ∑ᶠ i, p i x = ∑ i ∈ hfin.toFinset, p i x := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact hfin.mem_toFinset.mpr (sub i x (hsub i (subset_tsupport _ hi))).1
  refine ⟨hfin.toFinset, f, by simpa, fun i _ x hx =>
    interior_subset (sub i x (hts i hx)).2.1, ?_, ?_, fun x i hi =>
      (sub i x (hts i (subset_tsupport _ hi))).2.2.le⟩
  · intro x
    change ∑ i ∈ hfin.toFinset, ‖(p i x : ℂ)‖ ≤ 1
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg _ _),
      hsum] using p.sum_le_one x
  · intro x hx
    change ∑ i ∈ hfin.toFinset, (p i x : ℂ) = 1
    rw [← Complex.ofReal_sum, ← hsum, p.sum_eq_one hx, Complex.ofReal_one]


private theorem estimate {ι : Type*} (s : Finset ι) (w : ι → ℂ) (z : E) (a : ι → E)
    {r : ℝ} (hr : 0 < r) (hw : ∑ i ∈ s, ‖w i‖ ≤ 1)
    (hs : z ≠ 0 → ∑ i ∈ s, w i = 1)
    (ha : ∀ i ∈ s, w i ≠ 0 → ‖z - a i‖ ≤ r) :
    ‖z - ∑ i ∈ s, w i • a i‖ ≤ r := by
  have he : (∑ i ∈ s, w i) • z = z := by
    by_cases hz : z = 0
    · simp [hz]
    · rw [hs hz, one_smul]
  calc
    _ = ‖∑ i ∈ s, w i • (z - a i)‖ := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, he]
    _ ≤ ∑ i ∈ s, ‖w i‖ * r := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h : w i = 0
      · simp [h]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (ha i hi h) (norm_nonneg _)
    _ ≤ r := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hr.le hw

theorem single : Spec.single.{u,v} := by
  intro G _ _ _ _ _ μ hμ E _ _ F hF hc
  classical
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  obtain ⟨K, hk, hsk⟩ := exists_compact_superset (show IsCompact (tsupport F) from hc)
  have hK := hsk.trans interior_subset
  refine ⟨K, hk, hK, ?_⟩
  intro ε he
  let r := ε / (μ.real K + 2)
  have hm : 0 ≤ μ.real K := measureReal_nonneg
  have hr : 0 < r := by unfold r; positivity
  have heq : r * (μ.real K + 2) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨s, f, _, hf, hw, hs, ha⟩ := weights hc hsk F hF hr
  have bound (x : G) : ‖F x - ∑ i ∈ s, f i x • F i‖ ≤ r :=
    estimate s (fun i => f i x) (F x) F hr (hw x)
      (fun h => hs x (subset_tsupport F h)) (fun i _ => ha x i)
  refine ⟨s, f, hf, fun x => (bound x).trans_lt ?_, ?_⟩
  · nlinarith [mul_nonneg hr.le hm]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
    · apply lt_of_le_of_lt (le_trans (le_abs_self _)
        (norm_setIntegral_le_of_norm_le_const (hk.measure_lt_top (μ := μ))
          (f := fun x => ‖F x - ∑ i ∈ s, f i x • F i‖) (C := r) (fun x _ => by simpa using bound x)))
      linarith
    · intro x hx
      have hz : F x = 0 := by
        by_contra h
        exact hx (hK (subset_tsupport F h))
      have hfz (i) (hi : i ∈ s) : f i x = 0 := by
        by_contra h
        exact hx (hf i hi (subset_tsupport _ h))
      rw [hz, Finset.sum_eq_zero (fun i hi => by rw [hfz i hi, zero_smul]), sub_zero, norm_zero]

/-- Apply the partition construction to rows and columns in the sup norm on K. -/
theorem rectangle : Spec.rectangle.{u,v} := by
  intro G _ _ _ E _ _ F hF hc
  classical
  let S := Prod.fst '' tsupport F ∪ Prod.snd '' tsupport F
  have hS : IsCompact S := (hc.image continuous_fst).union (hc.image continuous_snd)
  have hprod : tsupport F ⊆ S ×ˢ S :=
    fun z hz => ⟨Or.inl ⟨z, hz, rfl⟩, Or.inr ⟨z, hz, rfl⟩⟩
  obtain ⟨K, hk, hsk⟩ := exists_compact_superset hS
  have hK : S ⊆ K := hsk.trans interior_subset
  refine ⟨K, hk, hprod.trans (Set.prod_mono hK hK), ?_⟩
  intro ε he
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let rows : C(G × K, E) := ⟨fun p => F (p.1, p.2),
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let cols : C(G × K, E) := ⟨fun p => F (p.2, p.1),
    hF.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩
  have hr : 0 < ε / 3 := by positivity
  obtain ⟨s, f, hss, hf, hw, hs, ha⟩ :=
    weights hS hsk rows.curry rows.curry.continuous hr
  obtain ⟨t, g, _, hg, hv, ht, hb⟩ :=
    weights hS hsk cols.curry cols.curry.continuous hr
  refine ⟨s, t, f, g, hf, hg, ?_⟩
  intro x y
  let A := fun i => ∑ j ∈ t, g j y • F (i,j)
  have inner (i) (hi : i ∈ s) : ‖F (i,y) - A i‖ ≤ ε / 3 := by
    refine estimate t (fun j => g j y) (F (i,y)) (fun j => F (i,j)) hr (hv y)
      (fun h => ht y (hprod (subset_tsupport F h)).2) ?_
    intro j _ hj
    exact ((cols.curry y - cols.curry j).norm_coe_le_norm ⟨i, hK (hss hi)⟩).trans
      (hb y j hj)
  have outer (i) (hi : i ∈ s) (hx : f i x ≠ 0) : ‖F (x,y) - A i‖ ≤ ε / 3 + ε / 3 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F (i,y)) _).trans
    refine add_le_add ?_ (inner i hi)
    by_cases hy : y ∈ K
    · exact ((rows.curry x - rows.curry i).norm_coe_le_norm ⟨y, hy⟩).trans (ha x i hx)
    · have hz (z : G) : F (z,y) = 0 := by
        by_contra h
        exact hy (hK (hprod (subset_tsupport F h)).2)
      simpa [hz] using hr.le
  have H := estimate s (fun i => f i x) (F (x,y)) A (add_pos hr hr) (hw x)
    (fun h => hs x (hprod (subset_tsupport F h)).1) outer
  simp only [A, Finset.smul_sum, ← mul_smul] at H
  exact H.trans_lt (by linarith)

end IndexGeometry.AN10.CcApprox
