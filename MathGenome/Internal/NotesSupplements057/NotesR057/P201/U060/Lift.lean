import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Components
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! R057-P2-01-060. Lifting bases and dense families by the component maps of 059. -/
open P201 NotesR057.P201.U059
open scoped InnerProductSpace
namespace NotesR057.P201.U060

variable {m : ℕ} (Ω : Domain (m+1))

private theorem components (u : Hℝ Ω) :
    reH Ω (ofRealH Ω u) = u ∧ imH Ω (ofRealH Ω u) = 0 := by
  have h : pairH Ω u 0 = ofRealH Ω u := by
    change ofRealH Ω u + Complex.I • ofRealH Ω 0 = _
    rw [map_zero, smul_zero, add_zero]
  rw [← h]
  exact ⟨reH_pair Ω u 0, imH_pair Ω u 0⟩

theorem inner_ofRealH (u : Hℝ Ω) (x : Hℂ Ω) :
    ⟪ofRealH Ω u, x⟫_ℂ = (⟪u, reH Ω x⟫_ℝ : ℂ) + Complex.I * (⟪u, imH Ω x⟫_ℝ : ℂ) := by
  change paperInnerC Ω x (ofRealH Ω u) = _
  rw [paperInnerC_split, (components Ω u).1, (components Ω u).2,
    inner_zero_right, inner_zero_right, add_zero, sub_zero,
    real_inner_comm u (reH Ω x), real_inner_comm u (imH Ω x)]

theorem norm_sq_inner_ofRealH (u : Hℝ Ω) (x : Hℂ Ω) :
    ‖⟪ofRealH Ω u, x⟫_ℂ‖ ^ 2 = ⟪u, reH Ω x⟫_ℝ ^ 2 + ⟪u, imH Ω x⟫_ℝ ^ 2 := by
  rw [inner_ofRealH, Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

/-- The closed complex span contains the images of both real components,
since its preimage is a closed real subspace containing the original family. -/
private theorem liftDense {E F : Type} [NormedAddCommGroup E] [Module ℝ E] [ContinuousConstSMul ℝ E]
    [NormedAddCommGroup F] [Module ℝ F] [Module ℂ F] [ContinuousConstSMul ℂ F] [IsScalarTower ℝ ℂ F]
    (f : E →L[ℝ] F) (decomp : ∀ x : F, ∃ u v, x = f u + Complex.I • f v)
    (v : ℕ → E) (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.range (fun i => f (v i)))).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (Set.range (fun i => f (v i)))
  let T := (S.topologicalClosure.restrictScalars ℝ).comap f.toLinearMap
  have h : Submodule.span ℝ (Set.range v) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact S.le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)
  have ht : IsClosed (T : Set E) := S.isClosed_topologicalClosure.preimage f.continuous
  have hall : ⊤ ≤ T := hv.ge.trans (Submodule.topologicalClosure_minimal _ h ht)
  have mem (u : E) : f u ∈ S.topologicalClosure := hall (show u ∈ (⊤ : Submodule ℝ E) from trivial)
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨a, b, rfl⟩ := decomp x
  exact S.topologicalClosure.add_mem (mem a) (S.topologicalClosure.smul_mem _ (mem b))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
theorem denseSpanV (v : ℕ → Vℝ Ω)
    (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.range (fun i => ofRealV Ω (v i)))).topologicalClosure = ⊤ :=
  liftDense (ofRealV Ω) (fun x => ⟨reV Ω x, imV Ω x, reconstructV Ω x⟩) v hv

theorem liftBasis (b : HilbertBasis ℕ ℝ (Hℝ Ω)) :
    ∃ e : HilbertBasis ℕ ℂ (Hℂ Ω), ∀ i, e i = ofRealH Ω (b i) := by
  have ho : Orthonormal ℂ (fun i => ofRealH Ω (b i)) := by
    constructor
    · intro i
      exact (norm_ofRealH Ω _).trans (b.orthonormal.1 i)
    · intro i j hij
      rw [inner_ofRealH, (components Ω (b j)).1, (components Ω (b j)).2,
        b.orthonormal.2 hij, inner_zero_right]
      simp
  have hd := liftDense (ofRealH Ω) (fun x => ⟨reH Ω x, imH Ω x, reconstructH Ω x⟩)
    b b.dense_span
  exact ⟨HilbertBasis.mk ho hd.ge, fun i => congrFun (HilbertBasis.coe_mk ho hd.ge) i⟩

end NotesR057.P201.U060
