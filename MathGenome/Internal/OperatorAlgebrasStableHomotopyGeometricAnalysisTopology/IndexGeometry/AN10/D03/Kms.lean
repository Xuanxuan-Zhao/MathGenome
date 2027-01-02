import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Kms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.KMSUnique

namespace IndexGeometry.AN10.D03
open Modular.Spec Star.Spec
open scoped InnerProductSpace
universe u

private theorem fixed_iff_centralizes {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : StarSubalgebra ℂ (Operator H)}
    {Ω : H} (h : Setting H M Ω) {φ : M →L[ℂ] ℂ} (he : ∀ a, φ a = phi H M Ω a)
    {σ : ℝ → M ≃⋆ₐ[ℂ] M} (hk : Spec.IsUpperKMS H M h.1 φ σ) (x : M) :
    (∀ t : ℝ, σ t x = x) ↔ ∀ y : M, φ (x * y) = φ (y * x) := by
  have h0 := hk.2.1.1
  have hadd := hk.2.1.2.1
  constructor
  · intro hx y
    obtain ⟨f, _, hc, hd, hb⟩ := hk.2.2 x y
    have e := StripGluing.unique 0 1 zero_lt_one f (fun _ => φ (x * y)) hc hd
      continuousOn_const (differentiableOn_const _) (.inl (by
        intro z hz
        have ez : (z.re : ℂ) = z := Complex.ext rfl hz.symm
        exact (congrArg f ez.symm).trans ((hb z.re).1.trans (by rw [hx]))))
    have top := (hb 0).2
    rw [Complex.ofReal_zero, zero_add, h0] at top
    exact (e (show Complex.I ∈ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1} by simp)).symm.trans top
  · intro hx t
    have test (y : M) : φ (y * σ t x) = φ (y * x) := by
      obtain ⟨f, hb, hc, hd, hf⟩ := hk.2.2 y x
      have eq := StripGluing.constant f hb hc hd
        (fun s => (hf s).1.trans ((hx _).symm.trans (hf s).2.symm))
        ((-t : ℝ) : ℂ) (by simp) (by simp)
      have bot := (hf 0).1
      rw [Complex.ofReal_zero, h0] at bot
      have inv := StripGluing.invariant H M h.1 φ σ hk t (σ (-t) y * x)
      rw [map_mul, ← hadd, add_neg_cancel, h0] at inv
      exact inv.trans ((hf (-t)).1.symm.trans (eq.trans bot))
    let d := σ t x - x
    have hz : φ (star d * d) = 0 := by
      change φ (star d * (σ t x - x)) = 0
      rw [mul_sub, map_sub, test, sub_self]
    have hh : ⟪d.val Ω, d.val Ω⟫_ℂ = 0 :=
      (ContinuousLinearMap.adjoint_inner_right d.val Ω (d.val Ω)).symm.trans
        ((he (star d * d)).symm.trans hz)
    exact Subtype.ext (sub_eq_zero.mp (h.2.2.1 d.val d.property (inner_self_eq_zero.mp hh)))

theorem kms : Spec.kms.{u} := by
  intro H _ _ _ M Ω h
  let φ : M →L[ℂ] ℂ :=
    { toFun := phi H M Ω
      map_add' := fun _ _ => inner_add_right _ _ _
      map_smul' := fun _ _ => inner_smul_right _ _ _
      cont := continuous_const.inner (continuous_subtype_val.clm_apply continuous_const) }
  have he : ∀ a, φ a = phi H M Ω a := fun _ => rfl
  refine ⟨φ, he, ?_⟩
  intro σ hg hi
  have hk := kmsExistence H M Ω h φ he σ hg hi
  have fixed := fixed_iff_centralizes h he hk
  exact ⟨hk, fun α ha => (kmsUnique H M Ω h φ he σ hg hi α ha).2.2, fixed,
    fun ht x => (fixed x).mp (fun t => ht t x),
    fun tr t x => (fixed x).mpr (tr x) t⟩

end IndexGeometry.AN10.D03
