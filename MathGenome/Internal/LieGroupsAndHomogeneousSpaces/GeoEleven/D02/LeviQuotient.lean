import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.QuotientLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SubmersionSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviQuotient

open Function
open scoped ContDiff Manifold

namespace GeoEleven.D02.LeviQuotient

private theorem comp_submersion
    {E F H M N P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    [TopologicalSpace P] [ChartedSpace H P]
    {f : M → N} {g : N → P}
    (hf : SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) f)
    (hg : SmoothSubmersion 𝓘(ℝ, F) 𝓘(ℝ, H) g) :
    SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, H) (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun x => ?_⟩
  rw [mfderiv_comp x (hg.1.mdifferentiableAt (by simp)) (hf.1.mdifferentiableAt (by simp))]
  exact (hg.2 (f x)).comp (hf.2 x)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem leviQuotient : Specs.GeoEleven.D02.LeviQuotient.leviQuotientType := by
  intro E F U G S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    I J π p i hπ hloc hp hi hsplit Δ RG hz hn hclΔ hclRG hpre
  let : Δ.Normal := Subgroup.normal_of_le_center hz
  let : RG.Normal := hn
  obtain ⟨tG, scG, _, B, _, _, _, cG, _, mG, _, lG, _, hG, _⟩ :=
    exists_quotientLieExactSequence (E := E) RG hclRG
  obtain ⟨tS, scS, _, C, _, _, _, cS, _, mS, _, lS, _, hS, _⟩ :=
    exists_quotientLieExactSequence (E := F) Δ hclΔ
  let := cG
  let := cS
  let := mG
  let := mS
  let K := 𝓘(ℝ, B)
  let L := 𝓘(ℝ, C)
  let qG := QuotientGroup.mk' RG
  let qS := QuotientGroup.mk' Δ
  let a := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let b : (U ⧸ π.ker) →* S ⧸ Δ :=
    QuotientGroup.map π.ker Δ p (fun x hx => ⟨x, hx, rfl⟩)
  let q : G →* S ⧸ Δ := b.comp a.symm.toMonoidHom
  have desc (x : U) : q (π x) = qS (p x) := by
    have ha : a (QuotientGroup.mk x) = π x := rfl
    rw [← ha]
    change b (a.symm (a (QuotientGroup.mk x))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  have descFun : (q : G → S ⧸ Δ) ∘ π = (qS : S → S ⧸ Δ) ∘ p :=
    funext desc
  have hqSurj : Surjective q := by
    intro z
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective Δ z
    exact ⟨π (i s), by rw [desc, hsplit s]⟩
  have hker : q.ker = RG := by
    ext g
    obtain ⟨x, rfl⟩ := hπ g
    change q (π x) = 1 ↔ x ∈ RG.comap π
    rw [desc, hpre]
    exact QuotientGroup.eq_one_iff (p x)
  have hπSub : SmoothSubmersion I I (π : U → G) := by
    refine ⟨hloc.contMDiff, fun x => ?_⟩
    rw [← hloc.mfderivToContinuousLinearEquiv_coe (by simp) x]
    exact (hloc.mfderivToContinuousLinearEquiv (by simp) x).surjective
  have hcomp : SmoothSubmersion I L ((qS : S → S ⧸ Δ) ∘ p) :=
    comp_submersion hp hS
  have hqSmooth : ContMDiff I L ∞ (q : G → S ⧸ Δ) :=
    (surjectiveSubmersion_contMDiff_iff hπSub hπ q).2 (descFun.symm ▸ hcomp.1)
  have hqSub : SmoothSubmersion I L (q : G → S ⧸ Δ) := by
    refine ⟨hqSmooth, fun y z => ?_⟩
    obtain ⟨x, rfl⟩ := hπ y
    have hsub : SmoothSubmersion I L ((q : G → S ⧸ Δ) ∘ π) := descFun.symm ▸ hcomp
    obtain ⟨v, hv⟩ := hsub.2 x z
    refine ⟨mfderiv I I (π : U → G) x v, ?_⟩
    rw [mfderiv_comp_apply x (hqSmooth.mdifferentiableAt (by simp))
      (hπSub.1.mdifferentiableAt (by simp))] at hv
    exact hv
  let e : (G ⧸ RG) ≃* (S ⧸ Δ) := QuotientGroup.liftEquiv RG hqSurj hker.symm
  have he (x : G) : e (qG x) = q x := rfl
  have heSmooth : ContMDiff K L ∞ (e : G ⧸ RG → S ⧸ Δ) := by
    apply (surjectiveSubmersion_contMDiff_iff hG (QuotientGroup.mk'_surjective RG) e).2
    exact show ContMDiff I L ∞ (q : G → S ⧸ Δ) from hqSmooth
  have heInvComp : (e.symm : S ⧸ Δ → G ⧸ RG) ∘ qS =
      (qG : G → G ⧸ RG) ∘ (π : U → G) ∘ (i : S → U) := by
    funext s
    apply e.injective
    change e (e.symm (qS s)) = e (qG (π (i s)))
    rw [MulEquiv.apply_symm_apply, he, desc, hsplit s]
  have heInvSmooth : ContMDiff L K ∞ (e.symm : S ⧸ Δ → G ⧸ RG) := by
    apply (surjectiveSubmersion_contMDiff_iff hS (QuotientGroup.mk'_surjective Δ) e.symm).2
    change ContMDiff J K ∞ ((e.symm : S ⧸ Δ → G ⧸ RG) ∘ qS)
    rw [heInvComp]
    exact hG.1.comp (hloc.contMDiff.comp hi)
  let d : Diffeomorph K L (G ⧸ RG) (S ⧸ Δ) ∞ :=
    { e.toEquiv with
      contMDiff_toFun := heSmooth
      contMDiff_invFun := heInvSmooth }
  exact ⟨tG, scG, tS, scS, B, C, cG, cS, mG, lG, mS, lS, hG, hS, q, e, d, hqSub, hqSurj, hker, desc, he,
    fun _ => rfl⟩

end GeoEleven.D02.LeviQuotient
