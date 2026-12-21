import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.Torsor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.TransitiveOrbit

open Function MulOpposite
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.SmoothActions
open Specs.GeoEleven.Torsor

theorem rightTorsor : rightTorsorType := by
  intro E H F P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsmooth hfree
  let : MulAction H P := MulAction.compHom P (MulEquiv.inv' H).toMonoidHom
  let : MulAction.IsPretransitive H P := ⟨fun p q => by
    obtain ⟨u, hu⟩ := MulAction.exists_smul_eq Hᵐᵒᵖ p q
    exact ⟨(MulEquiv.inv' H).symm u, by
      change (MulEquiv.inv' H) ((MulEquiv.inv' H).symm u) • p = q
      rwa [MulEquiv.apply_symm_apply]⟩⟩
  have hinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun h : H => h⁻¹) :=
    contMDiff_inv _ _
  have hleft : SmoothLeftActionValue (E := E) (G := H) (M := P) 𝓘(ℝ, F) := by
    constructor
    exact hsmooth.comp (contMDiff_snd.prodMk (hinv.comp contMDiff_fst))
  have hfreeLeft (p : P) (h : H) (hh : h • p = p) : h = 1 := by
    have hi : h⁻¹ = 1 := hfree p _ hh
    simpa using congrArg Inv.inv hi
  have hexists (p : P) :
      ∃ d : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) H P ∞,
        ∀ h : H, d h = rightOrbitMapValue p h := by
    have hsub := (transitiveOrbit hleft p).1
    have hbij : Bijective (leftOrbitMapValue (G := H) p) := by
      refine ⟨?_, MulAction.exists_smul_eq H p⟩
      intro g h hgh
      change g • p = h • p at hgh
      have hfix : (h⁻¹ * g) • p = p := by rw [mul_smul, hgh, inv_smul_smul]
      have he := hfreeLeft p _ hfix
      simpa using congrArg (h * ·) he
    let e := Equiv.ofBijective (leftOrbitMapValue p) hbij
    have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm :=
      (surjectiveSubmersion_contMDiff_iff hsub hbij.2 e.symm).2 <| by
        have he : (e.symm : P → H) ∘ leftOrbitMapValue p = id :=
          funext e.symm_apply_apply
        rw [he]
        exact contMDiff_id
    let d : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) H P ∞ := ⟨e, hsub.1, hs⟩
    let invDiff : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) H H ∞ := ⟨Equiv.inv H, hinv, hinv⟩
    refine ⟨invDiff.trans d, fun h => ?_⟩
    change op ((h⁻¹)⁻¹) • p = op h • p
    rw [inv_inv]
  choose d hd using hexists
  refine ⟨d, hd, ?_, ?_⟩
  · intro p h k
    rw [hd, hd]
    exact mul_smul (op k) (op h) p
  · intro p a h
    rw [hd, hd]
    exact (mul_smul (op h) (op a) p).symm

end GeoEleven
