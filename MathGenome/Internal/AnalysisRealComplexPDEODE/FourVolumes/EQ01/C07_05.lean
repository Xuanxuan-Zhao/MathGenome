import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Forms
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Hilbert.AbsoluteLaxMilgram
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_05

namespace FourVolumes.EQ01.C07_05
open FourVolumes.EQ01.Forms
open ExpandedFA.Hilbert.AbsoluteLaxMilgram

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V]

private theorem represent (f : Antidual 𝕜 V) : ∃ x : V, innerSLFlip 𝕜 x = f := by
  obtain ⟨x,hx⟩ := antidual_representation f
  exact ⟨x, ContinuousLinearMap.ext fun v => (hx v).symm⟩

private theorem compatible (A : Form 𝕜 V V) (hc : IsClosed (A.range : Set (Antidual 𝕜 V)))
    (f : Antidual 𝕜 V) (h : ∀ w, (∀ v, A v w = 0) → f w = 0) : ∃ u, A u = f := by
  let M := A.range.comap (innerSLFlip 𝕜 (E := V)).toLinearMap
  have hM : IsClosed (M : Set V) := hc.preimage (innerSLFlip 𝕜 (E := V)).continuous
  obtain ⟨x,rfl⟩ := represent f
  have hx : x ∈ M.orthogonal.orthogonal := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    apply h w
    intro v
    obtain ⟨y,hy⟩ := represent (A v)
    rw [← hy]
    exact (Submodule.mem_orthogonal' M w).mp hw y ⟨v,hy.symm⟩
  rw [Submodule.orthogonal_orthogonal_eq_closure, hM.submodule_topologicalClosure_eq] at hx
  exact hx

theorem zeroExample : Spec.zeroExample := by
  intro 𝕜 V _ _ _ _ _ _
  letI := FiniteDimensional.proper 𝕜 V
  let R : V →L[𝕜] Antidual 𝕜 V := innerSLFlip 𝕜
  have hk : R.toLinearMap.ker = ⊥ := by
    apply bot_unique
    intro x hx
    change R x = 0 at hx
    exact (inner_self_eq_zero (𝕜 := 𝕜)).mp (congrArg (fun g : Antidual 𝕜 V => g x) hx)
  let S := ContinuousLinearEquiv.ofBijective R hk (LinearMap.range_eq_top.mpr (fun f => represent f))
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  refine ⟨Function.injective_id, isCompactOperator_id, ⟨S, fun u v => ?_⟩, ⟨S x, ?_⟩, ?_⟩
  · exact (zero_add _).symm
  · rintro ⟨u,hu⟩
    exact hx (S.injective (hu.symm.trans (map_zero S).symm))
  · exact fun hi => hx (hi rfl)

theorem removingCompactShift : Spec.removingCompactShift := by
  intro 𝕜 V H _ _ _ _ _ _ _ j _ hj A ω S hS
  let B : H →L[𝕜] Antidual 𝕜 V := ((innerSL 𝕜).comp j).flip
  let J := B.comp j
  let K := S.symm.toContinuousLinearMap.comp ((ω : 𝕜) • J)
  have hJ : IsCompactOperator J := hj.clm_comp B
  have hK : IsCompactOperator K :=
    (hJ.smul (ω : 𝕜)).clm_comp S.symm.toContinuousLinearMap
  let T := (1 : 𝕜) • (1 : V →L[𝕜] V) - K
  have fac (u : V) : S (T u) = A u := by
    change S ((1 : 𝕜) • u - S.symm ((ω : 𝕜) • J u)) = _
    rw [one_smul, map_sub, S.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro v
    change S u v - (ω : 𝕜) * paperInner 𝕜 (j u) (j v) = _
    rw [hS, add_sub_cancel_right]
  obtain ⟨hT, hi⟩ := FourVolumeAnalysis.AN09.C02_05.indexZero K hK 1 one_ne_zero
  have hcT : IsClosed (T.range : Set V) := hT.1
  have hfin : FiniteDimensional 𝕜 T.ker := hT.2.1
  haveI : FiniteDimensional 𝕜 (V ⧸ T.range) := hT.2.2
  change (Module.finrank 𝕜 T.ker : ℤ) - (Module.finrank 𝕜 (V ⧸ T.range) : ℤ) = 0 at hi
  have hk : A.ker = T.ker := by
    ext u
    change A u = 0 ↔ T u = 0
    rw [← fac, map_eq_zero_iff _ S.injective]
  have hr : T.range.map S.toLinearEquiv.toLinearMap = A.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨x,rfl⟩, rfl⟩
      exact ⟨x, (fac x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨T x, ⟨x,rfl⟩, fac x⟩
  have hc : IsClosed (A.range : Set (Antidual 𝕜 V)) := by
    rw [← hr]
    exact S.toHomeomorph.isClosedMap _ hcT
  let q := Submodule.Quotient.equiv T.range A.range S.toLinearEquiv hr
  refine ⟨hc, hk.symm ▸ hfin, Module.Finite.equiv q, ?_, fun f => ?_⟩
  · rw [hk, ← q.finrank_eq]
    exact Int.ofNat_inj.mp (sub_eq_zero.mp hi)
  · refine ⟨⟨?_, compatible A hc f⟩, ?_⟩
    · rintro ⟨u,rfl⟩ w hw
      exact hw u
    · intro u hu x
      change A x = f ↔ A (x - u) = 0
      rw [map_sub, hu, sub_eq_zero]

end FourVolumes.EQ01.C07_05
