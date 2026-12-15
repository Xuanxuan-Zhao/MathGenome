import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApNested
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace OrdinaryV89.ApNested

open Filter
open scoped Topology

section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

private theorem projectionDistanceOfLE {U V : ClosedSubmodule 𝕜 E}
    (hUV : U ≤ V) (x : E) :
    ‖V.toSubmodule.starProjection x - U.toSubmodule.starProjection x‖ ^ 2 =
      ‖V.toSubmodule.starProjection x‖ ^ 2 - ‖U.toSubmodule.starProjection x‖ ^ 2 := by
  have hcomp : U.toSubmodule.starProjection (V.toSubmodule.starProjection x) =
      U.toSubmodule.starProjection x :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
      (ClosedSubmodule.toSubmodule_le_toSubmodule.mpr hUV)) x
  have h := ApProjection.pythagoras U (V.toSubmodule.starProjection x)
  rw [hcomp] at h
  linarith

end

theorem nestedProjectionDistance : Specs.NestedProjectionDistance := by
  intro 𝕜 E _ _ _ _ U V x h
  rcases h with h | h
  · have he := projectionDistanceOfLE h x
    rw [he, abs_of_nonneg (he ▸ sq_nonneg _)]
  · have he := projectionDistanceOfLE h x
    rw [norm_sub_rev, he, abs_sub_comm]
    rw [abs_of_nonneg (he ▸ sq_nonneg _)]

theorem increasingSupCarrier : Specs.IncreasingSupCarrier := by
  intro 𝕜 E _ _ _ V hV
  have hmono : Monotone (fun n => (V n).toSubmodule) :=
    fun _ _ h => ClosedSubmodule.toSubmodule_le_toSubmodule.mpr (hV h)
  rw [ClosedSubmodule.coe_iSup, Submodule.carrier_eq_coe,
    Submodule.coe_iSup_of_directed _ hmono.directed_le]
  rfl

theorem increasingProjectionLimit : Specs.IncreasingProjectionLimit := by
  intro 𝕜 E _ _ _ _ V hV x
  have hmono : Monotone (fun n => (V n).toSubmodule) :=
    fun _ _ h => ClosedSubmodule.toSubmodule_le_toSubmodule.mpr (hV h)
  have ht := Submodule.starProjection_tendsto_closure_iSup _ hmono x
  change Tendsto (fun n => (V n).toSubmodule.starProjection x) atTop
    (𝓝 ((⨆ n, (V n).toSubmodule).closure.toSubmodule.starProjection x)) at ht
  simpa only [ClosedSubmodule.toSubmodule_iSup] using ht

theorem decreasingProjectionLimit : Specs.DecreasingProjectionLimit := by
  intro 𝕜 E _ _ _ _ V hV x
  have hmono : Monotone (fun n => (V n).orthogonal) :=
    fun _ _ h => ClosedSubmodule.orthogonal_le (hV h)
  have hcompl : (⨆ n, (V n).orthogonal) = (⨅ n, V n).orthogonal := by
    have h := ClosedSubmodule.iInf_orthogonal (fun n => (V n).orthogonal)
    have he := congrArg ClosedSubmodule.orthogonal h
    simpa only [ClosedSubmodule.orthogonal_orthogonal_eq] using he.symm
  have ht := increasingProjectionLimit _ hmono x
  have hproject := congrArg (fun W : ClosedSubmodule 𝕜 E => W.toSubmodule.starProjection x) hcompl
  rw [hproject] at ht
  have hdecomp (W : ClosedSubmodule 𝕜 E) :
      x - W.orthogonal.toSubmodule.starProjection x = W.toSubmodule.starProjection x :=
    sub_eq_of_eq_add (W.toSubmodule.starProjection_add_starProjection_orthogonal x).symm
  have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  simpa only [hdecomp] using hx.sub ht

end OrdinaryV89.ApNested
