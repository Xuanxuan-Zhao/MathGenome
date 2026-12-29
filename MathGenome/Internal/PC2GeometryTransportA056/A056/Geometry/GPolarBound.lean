import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarBound
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarStep
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D02_A01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace A056.Geometry
variable {n : ℕ}

namespace PolarBound

abbrev axis (i : Fin n) : E n := EuclideanSpace.single i 1

lemma axes : Orthonormal ℝ (axis (n := n)) :=
  EuclideanSpace.orthonormal_single

lemma reflection_axis (i : Fin n) (x : E n) :
    (ℝ ∙ axis i)ᗮ.reflection x = LogBody.flipSigns (fun j => decide (j = i)) x := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    axes.1 i]
  ext j
  by_cases h : j = i
  · subst j
    simp [axis, EuclideanSpace.inner_single_left, LogBody.flipSigns, two_smul]
  · simp [axis, LogBody.flipSigns, h, two_smul]

local notation "V(" K ")" => volume (K : Set (E n)) * volume (diamondPolar (K : Set (E n)))

/-- Each new axis is orthogonal to every axis already processed. -/
lemma iterate (hn : 2 ≤ n) (K : ConvexBody (E n))
    (hi : (interior (K : Set (E n))).Nonempty) (hs : santaloPoint (K : Set (E n)) = 0)
    (s : Finset (Fin n)) :
    ∃ L : ConvexBody (E n), (interior (L : Set (E n))).Nonempty ∧
      santaloPoint (L : Set (E n)) = 0 ∧ V(K) ≤ V(L) ∧
      ∀ i ∈ s, (ℝ ∙ axis i)ᗮ.reflection '' (L : Set (E n)) = (L : Set (E n)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨K, hi, hs, le_rfl, by simp⟩
  | @insert i s his ih =>
    obtain ⟨L, li, ls, kl, symL⟩ := ih
    obtain ⟨_, _, _, _, _, _, _, M, _, mz, ms, symM, keep, lm, _⟩ :=
      polarStep hn L li ls (axis i) (axes.1 i)
    refine ⟨M, ⟨0, mz⟩, ms, kl.trans lm, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact symM
    · have h : j ≠ i := fun e => his (e ▸ hjs)
      exact (keep (axis j) (axes.inner_eq_zero h) (symL j hjs)).2

lemma bound (hn : 2 ≤ n) (K : ConvexBody (E n))
    (hi : (interior (K : Set (E n))).Nonempty) (hs : santaloPoint (K : Set (E n)) = 0) :
    V(K) ≤ κ n ^ 2 := by
  obtain ⟨L, li, _, kl, symL⟩ := iterate hn K hi hs Finset.univ
  have flips : ∀ i : Fin n, ∀ x ∈ L, LogBody.flipSigns (fun j => decide (j = i)) x ∈ L := by
    intro i x hx
    rw [← reflection_axis]
    exact (symL i (Finset.mem_univ i)).subset ⟨x, hx, rfl⟩
  exact kl.trans (unconditionalPolarVolume (by omega : 1 ≤ n) (L : Set (E n))
    L.isCompact L.convex li flips).1

lemma neg_mem_of_support (K : ConvexBody (E n))
    (h : ∀ u : E n, ‖u‖ = 1 → bodySupport K u = bodySupport K (-u))
    (x : E n) (hx : x ∈ K) : -x ∈ K := by
  let L : ConvexBody (E n) :=
    ⟨{-x}, convex_singleton _, isCompact_singleton, singleton_nonempty _⟩
  suffices L ≤ K from this (show -x ∈ L from rfl)
  apply (body_le_iff_unit_support L K).mpr
  intro u hu
  obtain ⟨y, hy, he⟩ := (support_max L u).1
  change y = -x at hy
  change ⟪y,u⟫ = _ at he
  rw [← he, hy, inner_neg_left, h u hu, ← inner_neg_right]
  exact inner_le_bodySupport hx (-u)

end PolarBound

theorem polarBound : polarBoundSpec := by
  intro n hn K hi hs
  refine ⟨PolarBound.bound hn K hi hs, ?_⟩
  intro eq
  have even : ∀ u : E n, ‖u‖ = 1 → bodySupport K u = bodySupport K (-u) := by
    intro u hu
    obtain ⟨_, _, _, _, _, _, _, L, _, lz, ls, _, _, kl, rigid⟩ :=
      polarStep hn K hi hs u hu
    have lk := PolarBound.bound hn L ⟨0, lz⟩ ls
    exact (rigid (le_antisymm kl (lk.trans eq.ge))).2.2.1
  exact ⟨even, PolarBound.neg_mem_of_support K even⟩

end A056.Geometry
