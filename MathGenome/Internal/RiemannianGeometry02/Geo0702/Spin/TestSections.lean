import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TestSections
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Volume
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Spin.TestSections

open SmoothManifolds (ModelKind isOpen_manifoldInterior exists_compactly_supported_smooth_cutoff)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BoundaryData SmoothManifolds.SectionExtension
  SmoothManifolds.SectionExtensionData
open Geo0702.BundleData P202.ConnectionData MeasureTheory Set Filter
open Specs.Geo0702.Spin.TestSections
open scoped Topology

universe u v w

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}

/-- A compactly supported section on an open set has a smooth zero extension
whose ambient support is compact and contained in that open set. -/
theorem exists_compact_zero_extension {U : Set M} {hU : IsOpen U}
    (s : LocalSection B U hU) (hs : IsCompact (closure {p : U | s.val p ≠ 0})) :
    ∃ t : Section B, t.val = totalSection s.val ∧
      IsCompact (sectionSupport t.val) ∧ sectionSupport t.val ⊆ U := by
  classical
  letI : T2Space M := S.topologicalManifold.hausdorff
  let z := totalSection s.val
  let K := Subtype.val '' closure {p : U | s.val p ≠ 0}
  have hK : IsCompact K := hs.image continuous_subtype_val
  have hKU : K ⊆ U := by
    rintro _ ⟨p, _, rfl⟩
    exact p.property
  have hzK : sectionSupport z ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_cases h : p ∈ U
    · refine ⟨⟨p, h⟩, subset_closure ?_, rfl⟩
      exact fun hzero => hp (by simpa [z, h] using hzero)
    · exact False.elim (hp (by simp [z, totalSection, h]))
  have hzs : SmoothSection B z := by
    intro p
    by_cases hp : p ∈ U
    · exact totalSection_smooth B hU s.val s.property p hp
    · apply section_smoothAt_congr B (smoothSection_zero B p)
      filter_upwards [hK.isClosed.compl_mem_nhds (show p ∉ K from fun h => hp (hKU h))] with q hq
      exact (not_ne_iff.mp (fun hn => hq (hzK (subset_closure hn)))).symm
  exact ⟨⟨z, hzs⟩, rfl, hK.of_isClosed_subset isClosed_closure hzK, hzK.trans hKU⟩

/-- Continuity of a Hermitian pairing from the Gram coefficients in a bundle chart. -/
private theorem continuousAt_form (H : HermitianMetric J)
    {s t : (p : M) → E p} {p : M}
    (hs : ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun q => (⟨q, s q⟩ : Bundle.TotalSpace (Euclidean (k + k)) E)) p)
    (ht : ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun q => (⟨q, t q⟩ : Bundle.TotalSpace (Euclidean (k + k)) E)) p) :
    ContinuousAt (fun q => H.form q (s q) (t q)) p := by
  obtain ⟨i, hi⟩ := B.covers p
  let e := B.trivialization i
  let coord (z : (q : M) → E q) (q : M) := (e ⟨q, z q⟩).2
  let gram (j l : Fin (k + k)) (q : M) :=
    H.form q (e.symm q (Pi.single j 1)) (e.symm q (Pi.single l 1))
  have hcs : ContinuousAt (coord s) p := (coordinates_smoothAt B i hi hs).1
  have hct : ContinuousAt (coord t) p := (coordinates_smoothAt B i hi ht).1
  have hc : ContinuousAt
      (fun q => ∑ l, ∑ j, coord t q l • (coord s q j • gram j l q)) p := by
    apply tendsto_finsetSum _
    intro l _
    apply tendsto_finsetSum _
    intro j _
    exact ((continuous_apply l).continuousAt.comp hct).smul
      (((continuous_apply j).continuousAt.comp hcs).smul (H.smooth i j l p hi).1)
  apply hc.congr
  have ho : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ e.open_baseSet
  filter_upwards [ho.mem_nhds hi] with q hq
  let L := B.fiberCoordinates i q hq
  have expand (z : E q) : z = ∑ j : Fin (k + k), (L z) j • L.symm (Pi.single j 1) := by
    simpa using (congrArg L.symm ((Pi.basisFun ℝ (Fin (k + k))).sum_equivFun (L z))).symm
  symm
  conv_lhs => rw [expand (s q), expand (t q)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  simp only [smul_comm (M := ℝ) (N := ℝ)]
  rfl

private theorem pairing_support_subset (H : HermitianMetric J)
    (s : LocalSection B (manifoldInterior S) (isOpen_manifoldInterior S))
    (t : Section B) : tsupport (pairing H s t) ⊆ sectionSupport t.val := by
  classical
  apply closure_mono
  intro p hp
  change t.val p ≠ 0
  intro hz
  exact hp (by simp [pairing, hz])

private theorem continuous_pairing (H : HermitianMetric J)
    (s : LocalSection B (manifoldInterior S) (isOpen_manifoldInterior S))
    (t : Section B) (ht : sectionSupport t.val ⊆ manifoldInterior S) :
    Continuous (pairing H s t) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p ∈ manifoldInterior S
  · have hs := totalSection_smooth B (isOpen_manifoldInterior S) s.val s.property p hp
    apply (continuousAt_form H hs (t.property p)).congr
    filter_upwards [(isOpen_manifoldInterior S).mem_nhds hp] with q hq
    simp [pairing, hq]
  · apply (show ContinuousAt (fun _ : M => (0 : ℂ)) p from continuousAt_const).congr
    filter_upwards [isClosed_closure.compl_mem_nhds
      (show p ∉ sectionSupport t.val from fun h => hp (ht h))] with q hq
    exact (Function.notMem_support.mp (fun hs =>
      hq (pairing_support_subset H s t (subset_closure hs)))).symm

theorem pairing_integrable : PairingIntegrable.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J g H s t
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : IsFiniteMeasureOnCompacts (Geo0702.Volume.measure g) :=
    ⟨fun K hK => (Geo0702.Volume.measure_regular g).2.1 K hK⟩
  intro hcompact hsub
  exact (continuous_pairing H s t hsub).integrable_of_hasCompactSupport
    (hcompact.of_isClosed_subset isClosed_closure (pairing_support_subset H s t))

theorem eq_of_test_pairings : EqOfTestPairings.{u,v,w} := by
  classical
  intro n k a M _ S ι E _ _ _ B J g H s₁ s₂
  letI : MeasurableSpace M := borel M
  let μ := Geo0702.Volume.measure g
  change (∀ t : Section B, IsCompact (sectionSupport t.val) →
    sectionSupport t.val ⊆ manifoldInterior S →
    (∫ p, (pairing H s₁ t p).re ∂μ) = (∫ p, (pairing H s₂ t p).re ∂μ) ∧
    (∫ p, (pairing H s₁ t p).im ∂μ) = (∫ p, (pairing H s₂ t p).im ∂μ)) → _
  intro h
  apply Subtype.ext
  funext p
  letI : T2Space M := S.topologicalManifold.hausdorff
  have hI := isOpen_manifoldInterior S
  obtain ⟨χ, hχ, hcompact⟩ := exists_compactly_supported_smooth_cutoff S {p.val}
    (manifoldInterior S) isCompact_singleton hI (singleton_subset_iff.mpr p.property)
  obtain ⟨V, _, hpV, hV⟩ := hχ.2.2.1
  have hχp : χ p.val = 1 := hV (hpV (mem_singleton p.val))
  let cutoff (s : LocalSection B (manifoldInterior S) hI) : Section B :=
    ⟨fun q => χ q • totalSection s.val q,
      weighted_section_smooth B hχ.1 (totalSection_smooth B hI s.val s.property) hχ.2.2.2⟩
  let t := cutoff s₁ - cutoff s₂
  have htval (q : M) : t.val q = χ q • (totalSection s₁.val q - totalSection s₂.val q) :=
    (smul_sub _ _ _).symm
  have htsupp : sectionSupport t.val ⊆ sectionSupport χ := by
    apply closure_mono
    intro q hq
    change χ q ≠ 0
    intro hz
    exact hq (by rw [htval, hz, zero_smul])
  have htc : IsCompact (sectionSupport t.val) :=
    hcompact.of_isClosed_subset isClosed_closure htsupp
  have htI := htsupp.trans hχ.2.2.2
  let f : M → ℝ := fun q => (pairing H s₁ t q).re - (pairing H s₂ t q).re
  have hfc : Continuous f :=
    (Complex.continuous_re.comp (continuous_pairing H s₁ t htI)).sub
      (Complex.continuous_re.comp (continuous_pairing H s₂ t htI))
  have hi₁ : Integrable (fun q => (pairing H s₁ t q).re) μ :=
    (pairing_integrable g H s₁ t htc htI).re
  have hi₂ : Integrable (fun q => (pairing H s₂ t q).re) μ :=
    (pairing_integrable g H s₂ t htc htI).re
  have hfi : Integrable f μ := hi₁.sub hi₂
  have hfint : (∫ q, f q ∂μ) = 0 := by
    change (∫ q, (pairing H s₁ t q).re - (pairing H s₂ t q).re ∂μ) = 0
    rw [integral_sub hi₁ hi₂, (h t htc htI).1, sub_self]
  have hfval (q : M) (hq : q ∈ manifoldInterior S) :
      f q = χ q * (H.form q (s₁.val ⟨q, hq⟩ - s₂.val ⟨q, hq⟩)
        (s₁.val ⟨q, hq⟩ - s₂.val ⟨q, hq⟩)).re := by
    simp only [f, pairing, dite_eq_left hq, htval, totalSection_of_mem s₁.val q hq,
      totalSection_of_mem s₂.val q hq]
    rw [← Complex.sub_re, ← LinearMap.sub_apply, ← map_sub, map_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hn (q : M) : 0 ≤ f q := by
    by_cases hq : q ∈ manifoldInterior S
    · rw [hfval q hq]
      apply mul_nonneg (hχ.2.1 q).1
      by_cases hz : s₁.val ⟨q, hq⟩ - s₂.val ⟨q, hq⟩ = 0
      · simp [hz]
      · exact (H.positive q _ hz).le
    · simp [f, pairing, hq]
  have hz := Geo0702.Volume.eq_zero_of_integral_eq_zero g f hfc hn hfi hfint p.val
  rw [hfval p.val p.property, hχp, one_mul] at hz
  apply sub_eq_zero.mp
  by_contra hne
  exact (H.positive p.val _ hne).ne' hz

end Geo0702.Spin.TestSections
