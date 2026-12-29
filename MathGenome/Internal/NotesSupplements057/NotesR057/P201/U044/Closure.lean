import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U044.Closure
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U044.ChartDerivative
import MathGenome.Internal.LinearPDE.P201.Potential.MeanValues

open P201 Set Filter
open P201.Elliptic.ChartSchauder
open scoped Topology ContDiff

namespace NotesR057.P201.U044

/-- R057-P2-01-044. The physical chart around each boundary point
supplies enough directions for uniqueness of the within derivative. -/
private theorem uniqueClosure {m : ℕ} {Ω : Domain (m+1)} (hΩ : HasCkBoundary Ω 2) :
    UniqueDiffOn ℝ (closure (Ω : Set (Space (m+1)))) := by
  intro z hz
  by_cases h : z ∈ Ω
  · exact (Ω.isOpen.uniqueDiffOn z h).mono subset_closure
  have hf : z ∈ frontier (Ω : Set (Space (m+1))) := ⟨hz, fun hi => h (interior_subset hi)⟩
  let g := graphFrame m
  have hgf : g.symm z ∈ frontier (g.toHomeomorph ⁻¹' (Ω : Set _)) := by
    rw [← g.toHomeomorph.preimage_frontier]
    change g (g.symm z) ∈ frontier (Ω : Set _)
    rwa [g.apply_symm_apply]
  obtain ⟨C, hC, hγ⟩ := hΩ _ hgf
  have hc : chartPoint C = z := by
    unfold chartPoint
    rw [hC]
    exact g.apply_symm_apply z
  exact chart_closure_uniqueDiffWithinAt C hγ hz (hc ▸ chartPoint_mem C)

/-- R057-P2-01-044. The two extensions are the actual iterated within
derivatives even at the boundary. -/
theorem closureDerivatives {m : ℕ} {Ω : Domain (m+1)} (hΩ : HasCkBoundary Ω 2)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Space (m+1) → E} {J H} (hu : C2Extensions Ω u J H) :
    let S := closure (Ω : Set (Space (m+1)))
    ContDiffOn ℝ 2 u S ∧ EqOn (fderivWithin ℝ u S) J S ∧
      EqOn (fderivWithin ℝ (fderivWithin ℝ u S) S) H S := by
  intro S
  obtain ⟨hi, huc, hJ, hH, eJ, eH⟩ := hu
  have hd := chartDerivative hΩ huc hJ (by
    intro x hx
    rw [eJ hx]
    exact ((hi.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt)
  have hdJ := chartDerivative hΩ hJ hH (by
    intro x hx
    rw [eH hx]
    have hdx := (hi.contDiffAt (Ω.isOpen.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
    apply (hdx.differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using eJ hy)
  have hs : UniqueDiffOn ℝ S := uniqueClosure hΩ
  have he : EqOn (fderivWithin ℝ u S) J S :=
    fun x hx => (hd x hx).fderivWithin (hs x hx)
  refine ⟨?_, he, fun x hx => ((hdJ x hx).congr' he hx).fderivWithin (hs x hx)⟩
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1) hs).mpr
  refine ⟨by simp, J, ?_, hd⟩
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hs).mpr
  exact ⟨by simp, H, contDiffOn_zero.mpr hH, hdJ⟩

/-- R057-P2-01-044. Pass from the coordinate Laplacian to the
orthonormal trace to commute with either real projection. -/
private theorem laplacianProjection {n : ℕ} {u : Space n → ℂ} {x : Space n}
    (h : ContDiffAt ℝ 2 u x) (L : ℂ →L[ℝ] ℝ) :
    laplacian (L ∘ u) x = L (laplacian u x) := by
  have hc : ContDiffAt ℝ 2 (L ∘ u) x := L.contDiff.contDiffAt.comp x h
  change P201Specs.laplacian (L ∘ u) x = L (P201Specs.laplacian u x)
  rw [P201.MeanValues.laplacian_bridge _ _ hc, h.laplacian_CLM_comp_left,
    P201.MeanValues.laplacian_bridge _ _ h]
  rfl

/-- R057-P2-01-044. Both components satisfy the real Green theorem's
regularity hypothesis and their Laplacians reconstruct the complex one. -/
theorem greenComponents {m : ℕ} {Ω : Domain (m+1)} (hΩ : HasCkBoundary Ω 2)
    {u : Space (m+1) → ℂ} (hu : InteriorC2OnClosure Ω u) :
    P201Specs.GreenRepresentation.C2OnClosure Ω (Complex.re ∘ u) ∧
    P201Specs.GreenRepresentation.C2OnClosure Ω (Complex.im ∘ u) ∧
    ∀ x ∈ Ω, laplacian u x =
      Complex.ofReal (laplacian (Complex.re ∘ u) x) +
        Complex.I * Complex.ofReal (laplacian (Complex.im ∘ u) x) := by
  obtain ⟨J, H, he⟩ := hu
  have hc := (closureDerivatives hΩ he).1
  refine ⟨Complex.reCLM.contDiff.comp_contDiffOn hc,
    Complex.imCLM.contDiff.comp_contDiffOn hc, ?_⟩
  intro x hx
  have hd := he.1.contDiffAt (Ω.isOpen.mem_nhds hx)
  change laplacian u x = Complex.ofReal (laplacian (Complex.reCLM ∘ u) x) +
    Complex.I * Complex.ofReal (laplacian (Complex.imCLM ∘ u) x)
  rw [laplacianProjection hd, laplacianProjection hd, mul_comm]
  exact (Complex.re_add_im _).symm

end NotesR057.P201.U044
