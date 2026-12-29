import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Products
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Star.BigOperators

namespace JointExpansions.AN13

/-- Finite sums of products of continuous factor functions are uniformly dense. -/
theorem productSpanDense {ι : Type*} [Fintype ι] (K : ι → Type*) [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)] (𝕂 : Type*) [RCLike 𝕂] :
    ∃ A : StarSubalgebra 𝕂 C((∀ i, K i), 𝕂),
      A.toSubalgebra.toSubmodule = Submodule.span 𝕂
        {g | ∃ f : ∀ i, C(K i, 𝕂), ∀ x : ∀ i, K i, g x = ∏ i, f i (x i)} ∧
      A.toSubalgebra.SeparatesPoints ∧ Dense (A : Set C((∀ i, K i), 𝕂)) := by
  classical
  let S : Set C((∀ i, K i), 𝕂) :=
    {g | ∃ f : ∀ i, C(K i, 𝕂), ∀ x : ∀ i, K i, g x = ∏ i, f i (x i)}
  let P := Submodule.span 𝕂 S
  have hone : 1 ∈ P := Submodule.subset_span (s := S) ⟨fun _ => 1, by simp⟩
  have hmul : P * P ≤ P := by
    unfold P
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨g, ⟨f, hf⟩, h, ⟨k, hk⟩, rfl⟩
    exact ⟨fun i => f i * k i, fun x => by simp [hf, hk, Finset.prod_mul_distrib]⟩
  have hstar : ∀ g ∈ P, star g ∈ P := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨f, hf⟩ := hg
      apply Submodule.subset_span
      exact ⟨fun i => star (f i), fun x => by simp [hf]⟩
    | zero => simp
    | add a b _ _ ha hb => rw [star_add]; exact P.add_mem ha hb
    | smul a b _ hb => rw [star_smul]; exact P.smul_mem _ hb
  let A : StarSubalgebra 𝕂 C((∀ i, K i), 𝕂) :=
    { toSubalgebra := P.toSubalgebra hone (fun _ _ ha hb => hmul (Submodule.mul_mem_mul ha hb))
      star_mem' := fun {_} hg => hstar _ hg }
  have sep : A.toSubalgebra.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    obtain ⟨u, hu, hv, -⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hi)
    have hx : u (x i) = 0 := hu (Set.mem_singleton _)
    have hy : u (y i) = 1 := hv (Set.mem_singleton _)
    let v : C(K i, 𝕂) := ⟨fun t => RCLike.ofReal (u t),
      RCLike.continuous_ofReal.comp u.continuous⟩
    let g : C((∀ j, K j), 𝕂) := ⟨fun z => v (z i), v.continuous.comp (continuous_apply i)⟩
    refine ⟨_, ⟨g, ?_, rfl⟩, ?_⟩
    · change g ∈ P
      apply Submodule.subset_span
      refine ⟨Function.update (fun j => (1 : C(K j, 𝕂))) i v, fun z => ?_⟩
      rw [Finset.prod_eq_single i]
      · simp [g]
      · intro j _ hji
        simp [Function.update_of_ne hji]
      · simp
    · simp [g, v, hx, hy]
  refine ⟨A, rfl, sep, ?_⟩
  intro g
  change g ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
  exact StarSubalgebra.mem_top

end JointExpansions.AN13
