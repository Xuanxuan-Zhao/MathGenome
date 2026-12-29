import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C03_STONE_COMPLEX
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace JointExpansions.AN13

/-- Complex Stone–Weierstrass in the uniform norm (AN-13, Theorem 3.3). -/
theorem complexStoneWeierstrass {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (A : Subalgebra ℂ C(K, ℂ)) (hsep : A.SeparatesPoints)
    (hconj : ∀ f ∈ A, star f ∈ A)
    (g : C(K, ℂ)) (ε : ℝ) (hε : 0 < ε) : ∃ f ∈ A, ‖f - g‖ < ε := by
  let B : StarSubalgebra ℂ C(K, ℂ) :=
    { toSubalgebra := A
      star_mem' := fun {f} hf => hconj f hf }
  have hg : g ∈ closure (A : Set C(K, ℂ)) := by
    change g ∈ B.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep]
    exact StarSubalgebra.mem_top
  obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.mp hg ε hε
  rw [dist_comm, dist_eq_norm] at hdist
  exact ⟨f, hf, hdist⟩

end JointExpansions.AN13
