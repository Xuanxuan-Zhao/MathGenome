import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.HomogeneousSpace
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.Isotropy

theorem cosetAction_smooth : cosetAction_smoothType := by
  intro E G F _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _ hp
  constructor
  intro p
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective p.2
  obtain ⟨V, s, hV, hxV, hs, _, hsec⟩ := cosetLocalSection H hp x
  let U : Set (G × (G ⧸ H)) := Prod.snd ⁻¹' V
  have hpU : p ∈ U := by
    change p.2 ∈ V
    rw [← hx]
    exact hxV
  have hs' : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, E) ∞ (s ∘ Prod.snd) U :=
    hs.comp contMDiffOn_snd (fun _ hy => hy)
  have hm := hp.1.comp_contMDiffOn (contMDiffOn_fst.mul hs')
  refine (hm.congr ?_).contMDiffAt ((hV.preimage continuous_snd).mem_nhds hpU)
  intro y hy
  change y.1 • y.2 = QuotientGroup.mk (y.1 * s y.2)
  exact congrArg (fun z : G ⧸ H => y.1 • z) (hsec y.2 hy).symm

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (G ⧸ H)]

local notation "GI" => 𝓘(ℝ, E)
local notation "QI" => 𝓘(ℝ, F)
local notation "π" => (QuotientGroup.mk : G → G ⧸ H)

private theorem cosetDifferential_intertwines
    (hq : ContMDiff GI QI ∞ π)
    (hs : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue (E := E) (G := G)
      (M := G ⧸ H) QI)
    (h : H) (v : E) :
    mfderiv GI QI π (1 : G) (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (h : G) v) =
      mfderiv QI QI (fun y : G ⧸ H => (h : G) • y) (π 1) (mfderiv GI QI π (1 : G) v) := by
  let a : G ⧸ H → G ⧸ H := fun y => (h : G) • y
  let c : G → G := Specs.GeoEleven.LieGroups.conjugationValue (h : G)
  have hc : ContMDiff GI GI ∞ c := by
    change ContMDiff GI GI ∞ (fun x : G => (h : G) * x * (h : G)⁻¹)
    exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have ha : ContMDiff QI QI ∞ a :=
    hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)
  have hco : c 1 = 1 := by simp [c, Specs.GeoEleven.LieGroups.conjugationValue]
  have he : π ∘ c = a ∘ π := by
    funext x
    exact QuotientGroup.mk_mul_of_mem ((h : G) * x) (H.inv_mem h.prop)
  change mfderiv GI QI π (1 : G) (mfderiv GI GI c (1 : G) v) = _
  rw [← mfderiv_comp_apply_of_eq (1 : G)
    (hq.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) hco v, he]
  exact mfderiv_comp_apply_of_eq (1 : G) (ha.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp)) rfl v

private noncomputable def adjointOnQuotient (A : Submodule ℝ E)
    (hinv : ∀ h : H, A ≤ A.comap (adjointLinear (E := E) (h : G)).toLinearMap) :
    H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)) := by
  let D : H →* Module.End ℝ (E ⧸ A) :=
    { toFun := fun h => A.mapQ A (adjointLinear (E := E) (h : G)).toLinearMap (hinv h)
      map_one' := by
        have h := congrArg (fun u : (E →L[ℝ] E)ˣ => (u : E →L[ℝ] E))
          ((adjoint (E := E) (G := G)).map_one)
        change adjointLinear (E := E) (1 : G) = 1 at h
        simp only [Subgroup.coe_one, h]
        exact Submodule.mapQ_id _
      map_mul' := fun h k => by
        have he := congrArg (fun u : (E →L[ℝ] E)ˣ => (u : E →L[ℝ] E))
          ((adjoint (E := E) (G := G)).map_mul (h : G) (k : G))
        change adjointLinear (E := E) ((h : G) * (k : G)) =
          adjointLinear (E := E) (h : G) * adjointLinear (E := E) (k : G) at he
        simp only [Subgroup.coe_mul, he]
        exact Submodule.mapQ_comp _ _ _ _ _ _ _ }
  exact (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (E ⧸ A)).toMonoidHom.comp D.toHomUnits

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]

private theorem directions_le_cosetDifferential_ker
    (hH : IsClosed (H : Set G)) (hq : ContMDiff GI QI ∞ π)
    (A : Submodule ℝ E) (hA : (A : Set E) = Specs.GeoEleven.ClosedDirections.directionsValue H) :
    A ≤ LinearMap.ker (mfderiv GI QI π (1 : G)).toLinearMap := by
  obtain ⟨L, hL, c, m, l, hi, ⟨e, he⟩, _⟩ := exists_cosetProduct (E := E) H hH
  let K := 𝓘(ℝ, L)
  let := c
  let := m
  let := l
  intro v hv
  have hvL : v ∈ L := by
    change v ∈ (L : Set E)
    rw [hL, ← hA]
    exact hv
  let w := e.symm ⟨v, hvL⟩
  have hw : (show E from mfderiv K GI (H.subtype : H → G) (1 : H) w) = v := by
    have hdiff : (show E from groupHomDifferential (E := L) (F := E) H.subtype w) =
        (show E from mfderiv K GI (H.subtype : H → G) (1 : H) w) :=
      groupHomDifferential_apply (E := L) (F := E) H.subtype w
    have hval : (e w : E) = v := by
      change (e (e.symm (⟨v, hvL⟩ : L)) : E) = v
      rw [e.apply_symm_apply]
    exact hdiff.symm.trans ((he w).symm.trans hval)
  have hconst : π ∘ (H.subtype : H → G) = fun _ => π 1 := by
    funext x
    exact (QuotientGroup.eq (s := H)).mpr (by simp [H.inv_mem x.prop])
  have hd := mfderiv_comp_apply_of_eq (I := K) (I' := GI) (I'' := QI) (1 : H)
    (hq.mdifferentiableAt (by simp)) (hi.1.1.mdifferentiableAt (by simp)) H.subtype.map_one w
  rw [hconst, mfderiv_const] at hd
  have hw' : mfderiv K GI (H.subtype : H → G) (1 : H) w =
      (show TangentSpace GI (1 : G) from v) := hw
  have hz : (0 : TangentSpace QI (π 1)) =
      mfderiv GI QI π (1 : G) (mfderiv K GI (H.subtype : H → G) (1 : H) w) := hd
  exact (hz.trans (congrArg (mfderiv GI QI π (1 : G)) hw')).symm

end

theorem exists_cosetIsotropy : exists_cosetIsotropyType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨t, s, A, B, hA, hAB, c, m, hsurj, hp⟩ := exists_homogeneousSpace (E := E) H hH
  let := t
  let := s
  let := c
  let := m
  let π : G → G ⧸ H := QuotientGroup.mk
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, B)
  let D : E →ₗ[ℝ] TangentSpace J (π 1) := (mfderiv I J π (1 : G)).toLinearMap
  have hs := cosetAction_smooth H hp
  have hd : Surjective D := hp.2 1
  -- The product charts model the quotient on B. Rank-nullity then gives
  -- the reverse inclusion once the subgroup differential is in the kernel.
  have hle : A ≤ LinearMap.ker D := directions_le_cosetDifferential_ker H hH hp.1 A hA
  have hker : LinearMap.ker D = A := by
    symm
    apply Submodule.eq_of_le_of_finrank_le hle
    have hdim := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hd, finrank_top] at hdim
    change Module.finrank ℝ B + Module.finrank ℝ (LinearMap.ker D) =
      Module.finrank ℝ E at hdim
    have hdim' := Submodule.finrank_add_eq_of_isCompl hAB
    omega
  let e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J (π 1) :=
    (Submodule.quotEquivOfEq A (LinearMap.ker D) hker.symm).trans (D.quotKerEquivOfSurjective hd)
  have he (v : E) : e (A.mkQ v) = D v := D.quotKerEquivOfSurjective_apply_mk hd v
  have hchain := cosetDifferential_intertwines H hp.1 hs
  have hinv (h : H) : A ≤ A.comap (adjointLinear (E := E) (h : G)).toLinearMap := by
    intro v hv
    have hz : D v = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hv)
    change adjointLinear (E := E) (h : G) v ∈ A
    rw [← hker, LinearMap.mem_ker]
    change mfderiv I J π (1 : G) (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (h : G) v) = 0
    rw [hchain h v]
    change mfderiv J J (fun y : G ⧸ H => (h : G) • y) (π 1) (D v) = 0
    rw [hz, map_zero]
  let ρ := adjointOnQuotient H A hinv
  have hρ (h : H) (v : E) :
      ρ h (A.mkQ v) = A.mkQ (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (h : G) v) := rfl
  refine ⟨t, s, A, B, hA, hAB, c, m, hsurj, hp, hs, hd, hker, e, ρ, he, hρ, ?_⟩
  intro h w
  obtain ⟨v, rfl⟩ := A.mkQ_surjective w
  rw [hρ, he, he]
  exact hchain h v

theorem smoothHomogeneousQuotient : smoothHomogeneousQuotientType :=
  ⟨exists_cosetIsotropy, cosetSmoothStructureUnique, cosetLocalSection, cosetDescend⟩

end GeoEleven
