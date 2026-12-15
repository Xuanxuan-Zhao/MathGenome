import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApRiesz
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApProjection

namespace OrdinaryV89.ApRiesz

open InnerProductSpace MeasureTheory Submodule
open scoped ComplexConjugate

theorem denseGramSchmidt : Specs.DenseGramSchmidt := by
  intro 𝕜 E _ _ _ _ f hf
  let r := gramSchmidt 𝕜 f
  let g := gramSchmidtNormed 𝕜 f
  let I := {n : ℕ // r n ≠ 0}
  let e : I → E := fun n => g n
  change Orthonormal 𝕜 e ∧ (span 𝕜 (Set.range e)).topologicalClosure = ⊤
  have hg (n : ℕ) : g n ≠ 0 ↔ r n ≠ 0 := by
    constructor
    · intro h hn
      apply h
      change (‖r n‖ : 𝕜)⁻¹ • r n = 0
      simp [hn]
    · intro hn hzero
      have hnorm : ‖g n‖ = 1 := norm_smul_inv_norm (𝕜 := 𝕜) hn
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
  let j : I → {n : ℕ // g n ≠ 0} := fun n => ⟨n, (hg n).2 n.property⟩
  have hj : Function.Injective j := by
    intro a b h
    exact Subtype.ext (congrArg (fun n : {n : ℕ // g n ≠ 0} => (n : ℕ)) h)
  refine ⟨(gramSchmidtNormed_orthonormal' (𝕜 := 𝕜) f).comp j hj, ?_⟩
  have hrange : Set.range e = Set.range g \ {0} := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n, rfl⟩, by simpa [e] using (hg n).2 n.property⟩
    · rintro ⟨⟨n, rfl⟩, hn⟩
      exact ⟨⟨n, (hg n).1 (by simpa only [Set.mem_singleton_iff] using hn)⟩, rfl⟩
  rw [hrange, span_sdiff_singleton_zero, span_gramSchmidtNormed_range, span_gramSchmidt]
  exact dense_iff_topologicalClosure_eq_top.mp (hf.mono subset_span)

theorem separableHilbertBasis : Specs.SeparableHilbertBasis := by
  intro 𝕜 E _ _ _ _ _
  let f := TopologicalSpace.denseSeq E
  have hf : DenseRange f := TopologicalSpace.denseRange_denseSeq E
  obtain ⟨ho, hd⟩ := denseGramSchmidt (𝕜 := 𝕜) f hf
  refine ⟨f, hf, HilbertBasis.mk ho hd.ge, ?_⟩
  intro n
  exact congrFun (HilbertBasis.coe_mk ho hd.ge) n

theorem parseval : Specs.Parseval := by
  intro 𝕜 E _ _ _ _ ι e ho hd x
  let b := HilbertBasis.mk ho hd.ge
  have hb : ⇑b = e := HilbertBasis.coe_mk ho hd.ge
  have hs := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    b.repr_apply_apply, hb] using hs

theorem kernelProjectionRepresentation : Specs.KernelProjectionRepresentation := by
  intro 𝕜 E _ _ _ _ ℓ hℓ
  constructor
  · have hn : ∃ z : E, ℓ z ≠ 0 := by
      by_contra! hn
      exact hℓ (ContinuousLinearMap.ext fun z => by simpa using hn z)
    obtain ⟨z, hz⟩ := hn
    exact ⟨(ℓ z)⁻¹ • z, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]⟩
  · intro x hx
    let K : ClosedSubmodule 𝕜 E := ⟨ℓ.ker, ℓ.isClosed_ker⟩
    let w := x - ℓ.ker.starProjection x
    have hw : ℓ w = 1 := by
      have hp : ℓ (ℓ.ker.starProjection x) = 0 := ℓ.ker.starProjection_apply_mem x
      simp only [w, map_sub, hx, hp, sub_zero]
    have hw₀ : w ≠ 0 := by
      intro h
      rw [h, map_zero] at hw
      exact zero_ne_one hw
    refine ⟨hw₀, fun y => ?_⟩
    have hk : y - ℓ y • w ∈ ℓ.ker := by
      change ℓ (y - ℓ y • w) = 0
      simp [hw, smul_eq_mul]
    have horth : inner 𝕜 (y - ℓ y • w) w = 0 :=
      ApProjection.residualOrthogonality K x _ hk
    have hi : inner 𝕜 w (y - ℓ y • w) = 0 := inner_eq_zero_symm.mp horth
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at hi
    have hnorm : (‖w‖ : 𝕜) ^ 2 ≠ 0 :=
      pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw₀))
    exact (eq_div_iff hnorm).2 (sub_eq_zero.mp hi).symm

theorem rieszRepresentation : Specs.RieszRepresentation := by
  intro 𝕜 E _ _ _ _ ℓ
  suffices hex : ∃ v : E, (∀ y : E, ℓ y = inner 𝕜 v y) ∧ (ℓ = 0 → v = 0) by
    obtain ⟨v, hv⟩ := hex
    exact ⟨v, hv, fun z hz => ext_inner_right 𝕜 (fun y => (hz.1 y).symm.trans (hv.1 y))⟩
  by_cases hℓ : ℓ = 0
  · exact ⟨0, by simp [hℓ]⟩
  · obtain ⟨⟨x, hx⟩, hformula⟩ := kernelProjectionRepresentation ℓ hℓ
    let w := x - ℓ.ker.starProjection x
    refine ⟨((‖w‖ : 𝕜) ^ 2)⁻¹ • w, ⟨fun y => ?_, fun h => (hℓ h).elim⟩⟩
    rw [inner_smul_left, RCLike.conj_inv, ← RCLike.ofReal_pow, RCLike.conj_ofReal,
      RCLike.ofReal_pow, ← div_eq_inv_mul]
    exact (hformula x hx).2 y

theorem adjoint : Specs.Adjoint := by
  intro 𝕜 E F _ _ _ _ _ _ _ A
  exact ⟨ContinuousLinearMap.adjoint A, fun h x => (A.adjoint_inner_left x h).symm,
    fun B hB => (B.eq_adjoint_iff A).2 (fun h x => (hB h x).symm)⟩

theorem companionInnerProduct : Specs.CompanionInnerProduct := by
  intro M _ μ h u
  simp only [L2.inner_def, RCLike.inner_apply]

end OrdinaryV89.ApRiesz
