import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SignedHull
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Extrema
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace JointExpansions.AN13.SignedHull
open Module

section
variable {d : ℕ}

private theorem small_combination {S : Set (Fin d → ℝ)} {y : Fin d → ℝ}
    (hy : y ∈ convexHull ℝ S) :
    ∃ n ≤ d + 1, ∃ (z : Fin n → Fin d → ℝ) (w : Fin n → ℝ),
      Function.Injective z ∧ (∀ i, z i ∈ S) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • z i = y := by
  obtain ⟨ι, inst, z, w, hz, ha, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hy
  let r := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, ?_, z ∘ r, w ∘ r, ha.injective.comp r.injective,
    fun i => hz ⟨r i, rfl⟩, fun i => hw _, (r.sum_comp w).trans hs,
    (r.sum_comp (fun i => w i • z i)).trans he⟩
  have h := ha.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
  simpa only [finrank_pi, Fintype.card_fin] using h

private theorem compact_hull {S : Set (Fin d → ℝ)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let D := fun n : ℕ => (Set.univ.pi fun _ : Fin n => S) ×ˢ stdSimplex ℝ (Fin n)
  let F := fun (n : ℕ) (p : (Fin n → Fin d → ℝ) × (Fin n → ℝ)) =>
    ∑ i, p.2 i • p.1 i
  have eq : convexHull ℝ S = ⋃ n ∈ Set.Iic (d+1), F n '' D n := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Iic]
    constructor
    · intro hy
      obtain ⟨n, hn, z, w, _, hz, hw, hs, he⟩ := small_combination hy
      exact ⟨n, hn, (z,w), ⟨fun i _ => hz i, fun i => (hw i).le, hs⟩, he⟩
    · rintro ⟨n, _, ⟨z,w⟩, ⟨hz, hw, hs⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (w := w) (z := z)
        (fun i _ => hw i) hs (fun i _ => subset_convexHull ℝ S (hz i trivial))
  rw [eq]
  apply (Set.finite_Iic _).isCompact_biUnion
  intro n _
  have hc : IsCompact (D n) :=
    (isCompact_univ_pi fun _ => hS).prod (isCompact_stdSimplex ℝ _)
  exact hc.image (by unfold F; fun_prop)

end

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
  {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V]
  {d : ℕ} (b : Basis (Fin d) ℝ V) (e : C(K, ℝ))

theorem isCompact_signedHull (_hd : 0 < d) (_he : 0 < ‖e‖) :
    IsCompact (signedHull b e) := by
  have h : IsClosed (activeSet e) := isClosed_eq e.continuous.abs continuous_const
  apply compact_hull
  exact h.isCompact.image (by unfold activeSign; fun_prop)

theorem certificate_of_zero_mem (_hd : 0 < d) (he : 0 < ‖e‖)
    (h0 : 0 ∈ signedHull b e) : HasCertificate V e := by
  classical
  obtain ⟨n, hn, z, w, hi, hz, hw, hs, heq⟩ := small_combination h0
  choose x hx hzx using hz
  refine ⟨he, n, x, w, ?_, ?_, hx, hw, hs, ?_⟩
  · rwa [finrank_eq_card_basis b, Fintype.card_fin]
  · intro i j hij
    apply hi
    rw [← hzx i, ← hzx j, hij]
  · let L : V →ₗ[ℝ] ℝ := ∑ j, (w j * activeSign e (x j)) •
      ((ContinuousMap.evalCLM ℝ (x j) : C(K, ℝ) →L[ℝ] ℝ).toLinearMap.comp V.subtype)
    have eval (v : V) : L v = ∑ j, w j * activeSign e (x j) * v.val (x j) := by
      simp [L, LinearMap.sum_apply]
    have hL : L = 0 := by
      apply b.ext
      intro i
      rw [eval]
      have h := congrFun heq i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [LinearMap.zero_apply, ← h]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hzx j, mul_assoc]
    intro h hh
    exact (eval ⟨h, hh⟩).symm.trans (by rw [hL]; rfl)

theorem exists_positive_of_zero_notMem (hd : 0 < d) (he : 0 < ‖e‖)
    (h0 : 0 ∉ signedHull b e) :
    ∃ h ∈ V, ∀ x ∈ activeSet e, 0 < activeSign e x * h x := by
  obtain ⟨L, u, hu, hL⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (isCompact_signedHull b e hd he).isClosed h0
  rw [map_zero] at hu
  let a := Pi.basisFun ℝ (Fin d)
  let v : V := ∑ i, L (a i) • b i
  refine ⟨v.val, v.property, ?_⟩
  intro x hx
  let y := fun i => activeSign e x * (b i).val x
  have hy : y ∈ signedHull b e := subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  apply (hu.trans (hL y hy)).trans_eq
  calc
    L y = L (∑ i, a.repr y i • a i) := by rw [a.sum_repr]
    _ = activeSign e x * v.val x := by
      rw [map_sum]
      simp only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower, ContinuousMap.sum_apply,
        ContinuousMap.smul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Pi.basisFun_repr]
      simp only [smul_eq_mul, y]
      ring

end JointExpansions.AN13.SignedHull
