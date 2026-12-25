import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveModelComparison

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressiveModelComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressivePageIdentification
/-! Assembly of the polynomial generators theorem for the based path fibration. -/

open scoped BigOperators DirectSum

universe u

namespace JointGeometry.TransgressiveBasis

open JointGeometry.TransgressiveBasis.Specs
open JointGeometry.EMSpaces.Specs (F₂)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem squarefreeProduct_homogeneous {ι : Type u} {X : TopCat.{u}} (d : ι → ℕ)
    (x : ∀ i, Cohomology X (d i)) (s : Finset ι) :
    ∃ z : Cohomology X (∑ i ∈ s, d i),
      DirectSum.of (Grade X) (∑ i ∈ s, d i) z = squarefreeProduct d x s := by
  classical
  have hd : (s.toList.map d).sum = ∑ i ∈ s, d i := by
    conv => rhs; rw [← s.toList_toFinset, List.sum_toFinset _ s.nodup_toList]
  have h := DirectSum.ofList_dProd (Grade X) s.toList d x
  have hi := (List.dProdIndex_eq_map_sum s.toList d).trans hd
  generalize (∑ i ∈ s, d i) = q at hi ⊢
  subst q
  exact ⟨_, h⟩

private theorem finite_weighted_subsets {ι : Type u} (d : ι → ℕ)
    (hfinite : ∀ q, Set.Finite {i | d i = q}) (q : ℕ) :
    Set.Finite {s : Finset ι | ∑ i ∈ s, d i = q} := by
  classical
  let allowed := (Finset.range (q + 1)).biUnion (fun n => (hfinite n).toFinset)
  apply allowed.powerset.finite_toSet.subset
  intro s hs
  change (∑ i ∈ s, d i) = q at hs
  apply Finset.mem_powerset.mpr
  intro i hi
  have hle : d i ≤ q := hs ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hi
  exact Finset.mem_biUnion.mpr ⟨d i, Finset.mem_range.mpr (by omega), by simp⟩

/-- Projecting a squarefree basis onto one summand leaves a finite spanning set. -/
theorem finiteDimensional_of_squarefreeBasis {ι : Type u} {X : TopCat.{u}} (d : ι → ℕ)
    (x : ∀ i, Cohomology X (d i)) (b : Module.Basis (Finset ι) F₂ (Total X))
    (hb : ∀ s, b s = squarefreeProduct d x s)
    (hfinite : ∀ q, Set.Finite {i | d i = q}) (q : ℕ) :
    FiniteDimensional F₂ (Cohomology X q) := by
  classical
  let π := DirectSum.component F₂ ℕ (Grade X) q
  let S : Set (Finset ι) := {s | ∑ i ∈ s, d i = q}
  let W := Submodule.span F₂ ((π ∘ b) '' S)
  have hmem (s : Finset ι) : π (b s) ∈ W := by
    by_cases hs : s ∈ S
    · exact Submodule.subset_span ⟨s, hs, rfl⟩
    · obtain ⟨z, hz⟩ := squarefreeProduct_homogeneous d x s
      have hzero : π (b s) = 0 := by
        rw [hb, ← hz]
        change (DirectSum.of (Grade X) (∑ i ∈ s, d i) z) q = 0
        exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hs)
      rw [hzero]
      exact W.zero_mem
  have hspan : (Submodule.span F₂ (Set.range b)).map π ≤ W := by
    rw [Submodule.map_span]
    exact Submodule.span_le.mpr (by rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact hmem s)
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let v := DirectSum.of (Grade X) q z
    have hπ : π v = z := DirectSum.of_eq_same _ _
    have hv : v ∈ Submodule.span F₂ (Set.range b) := by rw [b.span_eq]; trivial
    rw [← hπ]
    exact (Submodule.map_le_iff_le_comap.mp hspan) hv
  apply Module.Finite.of_fg_top
  rw [← htop]
  exact Submodule.fg_span ((finite_weighted_subsets d hfinite q).image (π ∘ b))

/-- Apply the transgression and comparison theorems to the same normalized path pages. -/
theorem polynomialGenerators_conditional
    (spectralSequence : JointGeometry.PathSerre.Specs.Expected.spectralSequence.{u})
    (comparison : JointGeometry.TransgressiveModelComparison.Specs.Expected.polynomialGenerators.{u})
    (transgression : JointGeometry.TransgressivePageIdentification.Specs.Expected.normalizedTransgression.{u}) :
    Specs.Expected.polynomialGenerators.{u} := by
  intro n hn B hB ι d x y hd hfinite hbasis hpair
  obtain ⟨b, hb⟩ := hbasis
  have hdim := finiteDimensional_of_squarefreeBasis d x b hb hfinite
  obtain ⟨F, D, C, L, _, P, M, hSkeletal, _, hQuadrant, ⟨E, hNormalized⟩,
    hProducts, _, hAlgebra, hAbutment⟩ := spectralSequence n hn B hB hdim
  exact comparison B D C P M E hQuadrant hProducts hAlgebra hAbutment
    ι d x y hd hfinite ⟨b, hb⟩ (fun i =>
      transgression n hn B hB D C L P M E hSkeletal hQuadrant hNormalized
        (d i) (hd i) (x i) (y i) (hpair i))

end JointGeometry.TransgressiveBasis

universe v8_closure_d90c3a2aa5b4b9d3_u0
theorem _root_.«JointGeometry».«TransgressiveBasis».«polynomialGenerators» : _root_.«JointGeometry».«TransgressiveBasis».«Specs».«Expected».«polynomialGenerators».{v8_closure_d90c3a2aa5b4b9d3_u0} :=
  @_root_.«JointGeometry».«TransgressiveBasis».«polynomialGenerators_conditional».{v8_closure_d90c3a2aa5b4b9d3_u0} (@_root_.«JointGeometry».«PathSerre».«spectralSequence».{v8_closure_d90c3a2aa5b4b9d3_u0}) (@_root_.«JointGeometry».«TransgressiveModelComparison».«polynomialGenerators».{v8_closure_d90c3a2aa5b4b9d3_u0}) (@_root_.«JointGeometry».«TransgressivePageIdentification».«normalizedTransgression».{v8_closure_d90c3a2aa5b4b9d3_u0})
