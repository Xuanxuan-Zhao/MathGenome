import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootsAndLattices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootSpaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices

open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.C05.CompactRootsAndLattices

open Specs.GeoEleven.C05.CompactRootsAndLattices
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.CharacterDefs

theorem compactRootsAndLattices : compactRootsAndLatticesType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  obtain ⟨_, _, _, _, hsplit, hkilling, hreal, hcomplex⟩ :=
    CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := E) (G := G)
  refine ⟨hsplit, hkilling, hreal, hcomplex, ?_⟩
  intro T hT
  obtain ⟨A, hA, hZ, atlas, hlie, hemb, e, he, core, ρ, hρ, i, hi, r, hr,
    hcenter, hspaces, hdim, hred⟩ := CompactRootSpaces.compactRootSpaces (E := E) T hT
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let D := LieAlgebra.derivedSeries ℝ L 1
  have hCartan : (complexSubalgebra (A.comap D.incl)).IsCartanSubalgebra := by
    obtain ⟨B, hB, _, _, _, _, _, hCartan, _⟩ := AdjointWeights.adjointWeights (E := E) T hT
    have hAB : A = B := SetLike.coe_injective (hA.trans hB.symm)
    rwa [hAB]
  let F : Submodule ℝ E := A.toSubmodule
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  letI : ChartedSpace F T := atlas
  letI : LieGroup 𝓘(ℝ, F) ∞ T := hlie
  letI : SecondCountableTopology T := hemb.2.secondCountableTopology
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  have hforms := TorusLattices.characterLinearForm (E := F) (T := T)
  refine ⟨A, hA, hZ, hCartan, atlas, hlie, hemb, e, he, core, ρ, hρ, i, hi, r, hr,
    hcenter, hspaces, hdim, hred, hforms,
    TorusLattices.characterDescent (E := F) (T := T), TorusLattices.cocharacterVelocity (E := F) (T := T),
    TorusLattices.cocharacterDescent (E := F) (T := T), TorusLattices.pairingInteger (E := F) (T := T),
    TorusLattices.perfectPairing (E := F) (T := T), ?_⟩
  intro χ
  obtain ⟨l, _, hexp, hdiff⟩ := (hforms χ.val).exists
  refine ⟨l, hexp, (hr χ).trans ?_⟩
  congr 1
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  calc
    _ = z * characterDifferentialValue (E := F) χ.val x :=
      GeoEleven.complexCharacterDifferential_tmul (E := F) χ.val z x
    _ = z * ((l x : ℂ) * Complex.I) := congrArg (fun w : ℂ => z * w) (hdiff x)
    _ = _ := by
      change z * ((l x : ℂ) * Complex.I) = Complex.I * ((l x : ℂ) * z)
      ring

end GeoEleven.C05.CompactRootsAndLattices
