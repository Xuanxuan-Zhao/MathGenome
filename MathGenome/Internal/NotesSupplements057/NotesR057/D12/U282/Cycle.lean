import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U282.Cycle
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.IndentedHalfDisk

open Set Metric MeasureTheory
open D12Complex D12Complex.IndentedHalfDisk D12Complex.IndentedHalfDisk.Definitions

namespace NotesR057.D12.U282

/-- R057-D12-282. Use the source's fifth-distance bound, including the empty case. -/
private theorem chooseRadius (A : Finset ℂ) (r : ℝ) (hr : 0 < r)
    (hA : ∀ a ∈ A, ‖a‖ < r) :
    ∃ η : ℝ, 0 < η ∧ (∀ a ∈ A, 5 * η < r - ‖a‖) ∧
      ∀ a ∈ A, ∀ b ∈ A, b ≠ a → 5 * η < dist b a := by
  by_cases he : A = ∅
  · subst A
    exact ⟨r / 4, by positivity, by simp, by simp⟩
  obtain ⟨u, hu, hm, hs⟩ := uniform_indentation_radius A r hA
  have h : 5 * (u / 2) < 4 * u := by linarith
  exact ⟨u / 2, by positivity, fun a ha => h.trans (hm a ha),
    fun a ha b hb hne => h.trans (hs a ha b hb hne)⟩

/-- R057-D12-282. All three parts of the boundary lie in the convex disk. -/
private theorem traceSubset (A : Finset ℂ) (r : ℝ) (hr : 0 < r)
    (ε : realSingularities A → ℝ) (hp : ∀ x, 0 < ε x)
    (hb : ∀ x : realSingularities A, closedBall (x.val : ℂ) (2 * ε x) ⊆ ball 0 r) :
    boundaryTrace A r ε ⊆ closedBall 0 r := by
  intro z hz
  rcases hz with (⟨x, hx, rfl⟩ | ⟨t, _, rfl⟩) | hz
  · rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hx.1
  · apply sphere_subset_closedBall
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' 0 r t
  · obtain ⟨x, t, _, rfl⟩ := mem_iUnion.mp hz
    apply ball_subset_closedBall
    apply hb x
    rw [mem_closedBall, mem_sphere.mp (circleMap_mem_sphere' _ _ _), abs_of_pos (hp x)]
    linarith [hp x]

/-- R057-D12-282. The cycle and its indices are fixed before choosing f. -/
theorem indentedCycle : Specs.NotesR057.D12.U282.indentedCycle_type := by
  intro A r hr hA
  obtain ⟨η, hη, hm, hs⟩ := chooseRadius A r hr hA
  refine ⟨η, hη, ?_⟩
  intro ε hε
  have h45 : 4 * η < 5 * η := by linarith
  have margin := fun a ha => h45.trans (hm a ha)
  have sep := fun a ha b hb hne => h45.trans (hs a ha b hb hne)
  have center (x : realSingularities A) : (x.val : ℂ) ∈ A :=
    (mem_realSingularities A _).mp x.property
  have disks (x : realSingularities A) :=
    indentation_ball_properties A r η hη margin sep x (ε x) (hε x)
  have isolated (x : realSingularities A) (a : ℂ) (ha : a ∈ A)
      (hne : a ≠ (x.val : ℂ)) : ε x < dist a (x.val : ℂ) :=
    lt_trans (by linarith [(hε x).1]) ((disks x).2 a ha hne)
  have geo : Specs.D12Complex.Ch08.IndentedContourCalculus.Geometry
      (realSingularities A) r ε := by
    refine ⟨hr, fun x => ⟨(hε x).1, ?_⟩, ?_⟩
    · have hx := margin _ (center x)
      rw [Complex.norm_real, Real.norm_eq_abs] at hx
      linarith [(hε x).2]
    · intro x y hne
      have h := sep _ (center y) _ (center x)
        (fun he => hne (Subtype.ext (Complex.ofReal_injective he)))
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      linarith [(hε x).2, (hε y).2]
  obtain ⟨n, e, s, u, γ, δ, gaps, trav, src, tgt, closing, outer, hc, ht, hcalc,
    upper, lower⟩ := IndentedContourCalculus.contour_calculus _ r ε geo
  have avoid := boundaryTrace_disjoint A r η hr hη hA margin sep ε hε
  have ht' : δ.trace = boundaryTrace A r ε := ht
  have sub : δ.trace ⊆ closedBall 0 r := by
    rw [ht']
    exact traceSubset A r hr ε (fun x => (hε x).1) (fun x => (disks x).1)
  refine ⟨pathCycle δ hc, (pathCycle_trace δ hc).trans ht', ?_, ?_, ?_, ?_, ?_,
    geo, ?_, n, e, s, u, γ, δ, gaps, trav, src, tgt, closing, outer, hc, rfl⟩
  · rwa [pathCycle_trace]
  · rwa [pathCycle_trace, ht']
  · intro a ha
    rw [pathCycle_index]
    split_ifs with hi
    · refine (upper a (hA a ha) hi ?_).2
      intro x
      rw [← dist_eq_norm]
      apply isolated x a ha
      rintro rfl
      simp at hi
    · exact lower a (le_of_not_gt hi) (fun hz => disjoint_left.mp avoid hz ha)
  · intro w hw
    exact IndexComputations.closed_path_index_zero_of_convex δ _ w hc
      (convex_closedBall (0 : ℂ) r) sub hw
  · intro f hf
    rw [pathCycle_trace, ht'] at hf
    obtain ⟨⟨hd, ho, hi⟩, _, heq⟩ := hcalc f hf
    exact ⟨hd, ho, hi, (pathCycle_integral δ hc f).trans heq⟩
  · intro x
    ext a
    rw [mem_inter_iff, mem_singleton_iff, mem_closedBall]
    constructor
    · exact fun h => Classical.byContradiction fun hne => (isolated x a h.2 hne).not_ge h.1
    · rintro rfl
      exact ⟨by simpa using (hε x).1.le, center x⟩

end NotesR057.D12.U282
