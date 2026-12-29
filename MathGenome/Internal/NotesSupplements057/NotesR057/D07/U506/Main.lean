import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D07.U506.Main
import MathGenome.Internal.D07.Ch22.DeterminantTrickStableFiniteSubmodule
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-! R057-D07-506. Faithfulness over the base field does not suffice. -/
namespace NotesR057.D07.U506
open Polynomial
universe u v

theorem stability : Specs.NotesR057.D07.U506.stability.{u,v} := by
  intro R B _ _ _ x M hx y hy
  exact D07.Ch22.DeterminantTrickStableFiniteSubmodule.adjoin_mul_mem x M hx hy

theorem counterexample : Specs.NotesR057.D07.U506.counterexample.{u} := by
  intro k _
  let x : k × k[X] := (0, X)
  let M : Submodule k (k × k[X]) := Submodule.prod ⊤ ⊥
  let e : k × k[X] := (1, 0)
  have he : e ∈ M := by simp [e, M]
  have span : M = Submodule.span k {e} := by
    apply le_antisymm _ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))
    intro m hm
    have h : m.2 = 0 := (Submodule.mem_prod.mp hm).2
    exact Submodule.mem_span_singleton.mpr ⟨m.1, Prod.ext (mul_one _) (by simp [e, h])⟩
  have ann (m) (hm : m ∈ M) : x * m = 0 := by
    have h : m.2 = 0 := (Submodule.mem_prod.mp hm).2
    exact Prod.ext (zero_mul _) (show X * m.2 = 0 by rw [h, mul_zero])
  have stable (m) (hm : m ∈ M) : x * m ∈ M := ann m hm ▸ M.zero_mem
  refine ⟨fun _ => rfl, span, (show M.FG by rw [span]; exact Submodule.fg_span_singleton e), ann, stable,
    stability k _ x M stable, ?_, ?_, ?_, ?_⟩
  · simp
  · intro a b hab
    simpa [e] using congrArg Prod.fst (hab e he)
  · refine ⟨⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩, rfl, ?_, ?_⟩
    · intro h
      exact X_ne_zero (R := k) (congrArg (fun y => (Subtype.val y).2) h)
    · intro m hm
      exact (ann m hm).trans (zero_mul m).symm
  · intro hi
    exact Polynomial.transcendental_X k (hi.map (AlgHom.snd k k k[X])).isAlgebraic

end NotesR057.D07.U506
