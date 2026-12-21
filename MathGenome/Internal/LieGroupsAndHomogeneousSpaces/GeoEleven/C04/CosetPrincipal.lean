import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.CosetPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.PrincipalCriterion

open Function MulOpposite Set
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.CosetPrincipal
open Specs.GeoEleven.PrincipalCriterion (ShearDiffeomorphism)
open Specs.GeoEleven.PrincipalShear (PairModel)

universe u v

/-- The projection onto left cosets, with right multiplication by the closed
subgroup, is a smooth principal bundle. -/
theorem cosetPrincipalBundle : cosetPrincipalBundleType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, _, cH, mH, lH, hincH, _, hfactor, _⟩ :=
    closedSubgroup.{u,v,0,v,0} (E := E) H hH
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A H := cH
  let : IsManifold 𝓘(ℝ, A) ∞ H := mH
  let : LieGroup 𝓘(ℝ, A) ∞ H := lH
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  have hinc : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (H.subtype : H → G) := hincH.1.1
  obtain ⟨hT2, hsc, _, B, _, _, cQ, mQ, hsur, hsub⟩ :=
    exists_homogeneousSpace (E := E) H hH
  let : T2Space (G ⧸ H) := hT2
  let : SecondCountableTopology (G ⧸ H) := hsc
  let : ChartedSpace B (G ⧸ H) := cQ
  let : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) := mQ
  let := rightMulAction H
  let π : G → G ⧸ H := QuotientGroup.mk
  let S : Set (G × G) := {z | π z.1 = π z.2}
  let : ChartedSpace (E × E) (G × G) := prodChartedSpace E G E G
  let : ChartedSpace (E × A) (G × H) := prodChartedSpace E G A H
  have hover : RightActionOver H π := fun g h => QuotientGroup.mk_mul_of_mem g h.property
  have hact : Specs.GeoEleven.SmoothActions.SmoothRightActionValue
      (E := A) (G := H) (M := G) 𝓘(ℝ, E) :=
    contMDiff_fst.mul (hinc.comp contMDiff_snd)
  obtain ⟨cS, hslice, mS, hincS, _⟩ := submersionFiberProduct π hsub.1 hsub.2
  let : ChartedSpace (PairModel E B) S := cS
  let : IsManifold 𝓘(ℝ, PairModel E B) ∞ S := mS
  let shear : G × H → S := fun z =>
    ⟨(z.1, z.1 * z.2.val), (hover z.1 z.2).symm⟩
  let division : S → H := fun z =>
    ⟨z.val.1⁻¹ * z.val.2, QuotientGroup.eq.mp z.property⟩
  have hproj : ContMDiff 𝓘(ℝ, PairModel E B) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (Subtype.val : S → G × G) := by
    rw [← modelWithCornersSelf_prod]
    exact hincS.1.1
  have hdivision : ContMDiff 𝓘(ℝ, PairModel E B) 𝓘(ℝ, A) ∞ division :=
    hfactor (fun z : S => z.val.1⁻¹ * z.val.2) (fun z => QuotientGroup.eq.mp z.property)
      (hproj.fst.inv.mul hproj.snd)
  have hshear : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, A)) 𝓘(ℝ, PairModel E B) ∞ shear := by
    rw [← modelWithCornersSelf_prod]
    let : IsManifold 𝓘(ℝ, E × E) ∞ (G × G) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod G G
    let : IsManifold 𝓘(ℝ, E × A) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod G H
    intro z
    apply embeddedSliceFactor (F := E × A) hslice shear z
    simp only [modelWithCornersSelf_prod]
    exact (contMDiff_fst.prodMk hact).contMDiffAt
  let e : (G × H) ≃ₘ⟮𝓘(ℝ, E).prod 𝓘(ℝ, A), 𝓘(ℝ, PairModel E B)⟯ S :=
    { toFun := shear
      invFun := fun z => (z.val.1, division z)
      left_inv := by
        intro z
        exact Prod.ext rfl (Subtype.ext (inv_mul_cancel_left z.1 z.2.val))
      right_inv := by
        intro z
        exact Subtype.ext (Prod.ext rfl (mul_inv_cancel_left z.val.1 z.val.2))
      contMDiff_toFun := hshear
      contMDiff_invFun := hproj.fst.prodMk hdivision }
  have hcriterion : ShearDiffeomorphism (EB := B) (EP := E) (EH := A) H π :=
    ⟨cS, hslice, mS, e, fun _ => rfl⟩
  have hprincipal := (principalBundle_iff_shear π hact hover).2 ⟨hsur, hsub, hcriterion⟩
  have hleft := cosetAction_smooth H hsub
  refine ⟨hT2, hsc, A, B, cH, cQ, mH, lH, hincH, mQ, hsub, hprincipal,
    ⟨cS, hslice, mS, e, fun _ => rfl, fun _ => rfl⟩, hleft, ?_, ?_⟩
  · intro a
    exact ⟨hleft.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id),
      contMDiff_const.mul contMDiff_id, fun _ => rfl, fun g h => (mul_assoc a g h.val).symm⟩
  · have hclosed : IsClosed S :=
      isClosed_eq (hsub.1.continuous.comp continuous_fst) (hsub.1.continuous.comp continuous_snd)
    exact (Homeomorph.prodComm G G).isProperMap.comp
      (hclosed.isProperMap_subtypeVal.comp e.toHomeomorph.isProperMap)

end GeoEleven
