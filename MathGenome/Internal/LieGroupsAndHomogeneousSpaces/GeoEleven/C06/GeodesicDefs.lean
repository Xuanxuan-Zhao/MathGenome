import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AffineDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GeodesicDefs
import Mathlib.Geometry.Manifold.BumpFunction

open scoped ContDiff Manifold Topology
open Set Filter Bundle

namespace GeoEleven

open Specs.GeoEleven.GeodesicDefs

noncomputable section

abbrev IsSmoothTangentFrameOn : IsSmoothTangentFrameOnType :=
  @IsSmoothTangentFrameOnValue

def frameDerivative : frameDerivativeType :=
  @frameDerivativeValue

def HasCurveVelocityWithinAt : HasCurveVelocityWithinAtType :=
  @HasCurveVelocityWithinAtValue

def HasCovariantDerivativeWithinAt : HasCovariantDerivativeWithinAtType :=
  @HasCovariantDerivativeWithinAtValue

abbrev HasCovariantDerivativeAt : HasCovariantDerivativeAtType :=
  @HasCovariantDerivativeAtValue

def ParallelAlongOn : ParallelAlongOnType :=
  @ParallelAlongOnValue

def IsGeodesicOn : IsGeodesicOnType :=
  @IsGeodesicOnValue

def HasGeodesicInitialData : HasGeodesicInitialDataType :=
  @HasGeodesicInitialDataValue

def GeodesicExponentialAt : GeodesicExponentialAtType :=
  @GeodesicExponentialAtValue

def geodesicExpDomain : geodesicExpDomainType :=
  @geodesicExpDomainValue

def geodesicExp : geodesicExpType :=
  @geodesicExpValue

def GeodesicallyComplete : GeodesicallyCompleteType :=
  @GeodesicallyCompleteValue

theorem geodesicExp_endpoint : geodesicExp_endpointType := by
  intro E H M _ _ _ _ _ I _ _ conn p v
  exact Classical.choose_spec v.property

theorem exists_smoothTangentFrame : exists_smoothTangentFrameType := by
  intro E H M _ _ _ _ _ _ I _ _ x
  let e := trivializationAt E (TangentSpace I) x
  let basis := Module.finBasis ℝ E
  obtain ⟨cutoff⟩ := (inferInstance : Nonempty (SmoothBumpFunction I x))
  have hsupport : tsupport (⇑cutoff) ⊆ e.baseSet := by
    simpa [e] using cutoff.tsupport_subset_chartAt_source
  have hx : x ∈ e.baseSet := by
    simp [e]
  have hev : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet ∧ cutoff y = 1 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ e.baseSet from e.open_baseSet.mem_nhds hx).and cutoff.eventuallyEq_one
  obtain ⟨U, hUsub, hU, hxU⟩ := eventually_nhds_iff.mp hev
  let b (i : Fin (Module.finrank ℝ E)) : SmoothVectorField (M := M) I :=
    ⟨fun y ↦ cutoff y • e.localFrame basis i y,
      cutoff.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hsupport
        (e.contMDiffOn_localFrame_baseSet (I := I) ∞ basis i)⟩
  refine ⟨U, b, hU, hxU, ?_⟩
  have hframe := e.isLocalFrameOn_localFrame_baseSet (n := ∞) I basis
  apply (hframe.mono (fun y hy ↦ (hUsub y hy).1)).congr
  intro i y hy
  change e.localFrame basis i y = cutoff y • e.localFrame basis i y
  rw [(hUsub y hy).2, one_smul]

end

end GeoEleven
