import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ConservationTest
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.TangentLift
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Connected.Clopen

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02
universe u v

theorem firstIntegrals :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set E} {f : E → E} {H : E → F},
    IsOpen D → ContinuousOn f D →
    TwoSidedLocalUniqueness (univ ×ˢ D) (fun _ => f) → ContDiffOn ℝ 1 H D →
    ((∀ I x, ClassicalSolution (univ ×ˢ D) (fun _ => f) I x →
      ∀ s ∈ I, ∀ t ∈ I, H (x s) = H (x t)) ↔
      ∀ y ∈ D, fderiv ℝ H y (f y) = 0) ∧
    ∀ c : F, (∀ y ∈ D, H y = c → fderiv ℝ H y (f y) = 0) →
      (∀ y ∈ D, H y = c → Function.Surjective (fderiv ℝ H y)) →
      ∀ I x, ClassicalSolution (univ ×ˢ D) (fun _ => f) I x →
        ∀ s ∈ I, H (x s) = c → ∀ t ∈ I, H (x t) = c := by
  intro E _ _ _ F _ _ _ D f H ho hf hu hd
  refine ⟨(conservation_iff ho hf hu hd).symm, ?_⟩
  intro c tan rank I x hx s hs hsc t ht
  let A : Set I := {r | H (x r) = c}
  have closed : IsClosed A := by
    have hc : ContinuousOn (H ∘ x) I :=
      hd.continuousOn.comp hx.2.2.1 (fun r hr => (hx.2.1 r hr).2)
    exact isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc) continuous_const
  have op : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    obtain ⟨h, hh, y, ⟨hy, hm, he⟩, level⟩ :=
      tangentLift ho hd hf rank tan r (x r) (hx.2.1 r r.property).2 hr
    have eq := hu _ _ _ _ hx hy r ⟨r.property, hm⟩ he.symm
    have hn : Icc ((r : ℝ) - h) (r + h) ∈ 𝓝[I] (r : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (sub_lt_self _ hh) (lt_add_of_pos_right _ hh))
    rw [nhdsWithin_inter_of_mem' hn] at eq
    apply (eventually_nhds_subtype_iff I r (fun u => H (x u) = c)).mpr
    filter_upwards [eq, hn] with u eu hu'
    rw [eu]
    exact level u hu'
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hx.1.1.isPreconnected
  have all := IsClopen.eq_univ (s := A) ⟨closed, op⟩ ⟨⟨s, hs⟩, hsc⟩
  change (⟨t, ht⟩ : I) ∈ A
  rw [all]
  trivial

theorem squareExample :
  let H := fun x : ℝ => x ^ 2
  let f := fun _ : ℝ => (1 : ℝ)
  ContDiff ℝ 1 H ∧ Continuous f ∧
  TwoSidedLocalUniqueness univ (fun _ => f) ∧
  (∀ x, H x = 0 → fderiv ℝ H x (f x) = 0) ∧
  ¬Function.Surjective (fderiv ℝ H 0) ∧
  MaximalClassicalSolution univ (fun _ => f) univ id ∧
  H (id 0) = 0 ∧ ∀ t : ℝ, t ≠ 0 → H (id t) ≠ 0 := by
  intro H f
  have zero : fderiv ℝ H 0 = 0 := by
    simpa [H] using (hasFDerivAt_pow (𝕜 := ℝ) (x := (0 : ℝ)) 2).fderiv
  refine ⟨contDiff_id.pow 2, continuous_const, ?_, ?_, ?_, ?_, by simp [H], ?_⟩
  · intro I x J y hx hy s hs he
    filter_upwards [self_mem_nhdsWithin] with t ht
    calc
      x t = x s + ∫ r in s..t, f (x r) := (hx.rebase hs.1).2.2.2.2.2 t ht.1
      _ = y t := by rw [he]; exact ((hy.rebase hs.2).2.2.2.2.2 t ht.2).symm
  · intro x hx
    have : x = 0 := by simpa [H] using hx
    rw [this, zero]
    rfl
  · rw [zero]
    intro h
    obtain ⟨x, hx⟩ := h 1
    exact zero_ne_one hx
  · refine ⟨⟨⟨ordConnected_univ, ⟨0, trivial, 1, trivial, zero_ne_one⟩⟩, fun _ _ => trivial, continuousOn_id,
      continuousOn_const, fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩,
      fun _ _ _ _ => subset_univ _⟩
  · intro t ht
    exact pow_ne_zero 2 ht

end FourVolumes.EQ02
