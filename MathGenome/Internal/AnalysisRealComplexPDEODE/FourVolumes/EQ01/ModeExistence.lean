import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ModeExistence
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GradientNorm
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletEmbedding
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletEigenbasis
import MathGenome.Internal.LinearPDE.P201.Elliptic.NonsymmetricResolvent

noncomputable section
namespace FourVolumes.EQ01.ModeExistence
open Spatial.Spec ContinuousLinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {𝕜 H V : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

private theorem modes (J : V →L[𝕜] H) (hc : IsCompactOperator J) (hd : DenseRange J)
    (hi : ¬FiniteDimensional 𝕜 H) :
    ∃ (w : ℕ → V) (ev : ℕ → ℝ), Orthonormal 𝕜 (J ∘ w) ∧
      (Submodule.span 𝕜 (Set.range (J ∘ w))).topologicalClosure = ⊤ ∧
      (∀ j, 0 < ev j) ∧ ∀ j v, inner 𝕜 (w j) v =
        (ev j : 𝕜) * inner 𝕜 (J (w j)) (J v) := by
  let S := J.comp (adjoint J)
  have hk : S.ker = ⊥ := by
    rw [show S.ker = (adjoint J).ker from J.ker_self_comp_adjoint]
    have ht : (adjoint J).ker.orthogonal = ⊤ := by
      rw [orthogonal_ker, adjoint_adjoint]
      exact top_unique fun x _ => hd x
    rw [← (adjoint J).ker.orthogonal_orthogonal, ht, Submodule.top_orthogonal_eq_bot]
  have hC : IsCompactOperator S := hc.comp_clm _
  obtain ⟨I, e, a, h⟩ := ExpandedFA.CompactSpectral.PositiveMinMax.ordered_positive_spectrum
    𝕜 H S J.isPositive_self_comp_adjoint
      ((ExpandedFA.Compactness.compact_iff_isCompactOperator S.toLinearMap).mpr hC)
  have hu : I = Set.univ := by
    rcases h.1.eq_univ_or_Iio with hu | ⟨r, hr⟩
    · exact hu
    have := ((h.2.2.2.2.2.2.2.2.1 r).mpr hr).1
    have hinj : Function.Injective S := LinearMap.ker_eq_bot.mp hk
    exact (hi (FiniteDimensional.of_injective S.toLinearMap.rangeRestrict
      (fun _ _ he => hinj (congrArg Subtype.val he)))).elim
  subst I
  obtain ⟨_, hon, ha, _, he, _, hspan, _⟩ := h
  let b := (Equiv.Set.univ ℕ).symm
  let w := fun j => (((a (b j))⁻¹ : ℝ) : 𝕜) • adjoint J (e (b j))
  have hw (j : ℕ) : J (w j) = e (b j) := by
    dsimp only [w]
    rw [map_smul, RCLike.ofReal_inv]
    change (a (b j) : 𝕜)⁻¹ • S (e (b j)) = _
    rw [he, inv_smul_smul₀ (by exact_mod_cast (ha (b j)).ne')]
  have hf : J ∘ w = e ∘ b := funext hw
  refine ⟨w, fun j => (a (b j))⁻¹, hf.symm ▸ hon.comp b b.injective, ?_,
    fun j => inv_pos.mpr (ha _), ?_⟩
  · rw [hf, Set.range_comp, b.surjective.range_eq, Set.image_univ, hspan, hk,
      Submodule.bot_orthogonal_eq_top]
  · intro j v
    rw [hw]
    dsimp only [w]
    rw [inner_smul_left, RCLike.conj_ofReal,
      adjoint_inner_left]

private theorem infiniteLp (d : ℕ) (Ω : Domain (d+1))
    (hne : (Ω : Set (Space (d+1))).Nonempty) (𝕜 : Type) [RCLike 𝕜] :
    ¬FiniteDimensional 𝕜 (Lp 𝕜 Ω 2) := by
  intro h
  have := FiniteDimensional.trans ℝ 𝕜 (Lp 𝕜 Ω 2)
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  apply P201.DirichletEigenbasis.infinite_dimension d Ω hne
  apply FiniteDimensional.of_injective (L.compLpₗ 2 (domainMeasure Ω))
  intro x y hxy
  apply MeasureTheory.Lp.ext
  change L.compLp x = L.compLp y at hxy
  have hx := L.coeFn_compLp x
  rw [hxy] at hx
  filter_upwards [hx, L.coeFn_compLp y] with z hx hy
  exact RCLike.ofReal_injective (hx.symm.trans hy)

theorem exists_dirichlet_basis : Spec.exists_dirichlet_basis := by
  intro d 𝕜 inst Ω hne hΩ
  obtain ⟨hV, E, _, _, hinner⟩ := GradientNorm.gradientEquivalence
    (Nat.succ_pos d) 𝕜 Ω (P201.Dirichlet.lipschitz_isBounded Ω hΩ)
  obtain ⟨_, _, _, _, _, hd, _⟩ := DirichletEmbedding.embedding 𝕜 Ω
  let J := (P201.hZeroUnderlying (𝕜 := 𝕜) Ω).comp E.symm.toContinuousLinearMap
  have hc : IsCompactOperator J :=
    (P201.Elliptic.Nonsymmetric.zeroUnderlying_compact d Ω hΩ 𝕜).comp_clm _
  have hd' : DenseRange J := hd.comp E.symm.surjective.denseRange
    (P201.hZeroUnderlying Ω).continuous
  obtain ⟨w, ev, hon, hspan, hp, hw⟩ := modes J hc hd' (infiniteLp d Ω hne 𝕜)
  refine ⟨E.symm ∘ w, ev, hne, hΩ, hon, hspan, hp, ?_⟩
  intro j v
  rw [← hinner, Function.comp_apply, E.apply_symm_apply, hw]
  change _ = (ev j : 𝕜) * inner 𝕜 (J (w j)) (P201.hZeroUnderlying Ω v)
  simp only [J, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

end FourVolumes.EQ01.ModeExistence
