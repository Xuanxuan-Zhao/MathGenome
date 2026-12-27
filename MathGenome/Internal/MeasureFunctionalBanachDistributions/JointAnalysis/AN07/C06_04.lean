import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C12BoundedSequences
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C12NormLsc
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C12Mazur

namespace JointAnalysis.AN07.C06_04

open ExpandedFA.P1 C12DualPairSpec Filter
universe u v

theorem bounded : Spec.bounded.{u,v} :=
  C12BoundedSequences.weak_sequence_bounded

theorem normLsc : Spec.normLsc.{u,v} := by
  intro 𝕜 E _ _ _
  apply (@lowerSemicontinuous_iff_isClosed_preimage E
    (DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜) (topDualPairing 𝕜 E))
    ℝ _ (fun x => ‖x‖)).mpr
  intro r
  change @IsClosed E (DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜)
    (topDualPairing 𝕜 E)) {x : E | ‖x‖ ≤ r}
  simpa only [sub_zero] using C12NormLsc.weak_closed_balls 𝕜 E 0 r

theorem convexClosure : Spec.convexClosure.{u,v} :=
  C12ConvexClosure.weak_closure_eq_norm_closure

theorem mazur : Spec.mazur.{u,v} := by
  intro 𝕜 E _ _ _
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  intro s x hs n hn
  obtain ⟨m, a, _, ha, _, hsum, hlim⟩ := C12Mazur.mazur_tail_combinations 𝕜 E s x hs
  have hn' : 0 < n := hn
  obtain ⟨k, hk, hdist⟩ := ((eventually_ge_atTop n).and
    (Metric.tendsto_nhds.mp hlim (1 / (n : ℝ)) (by positivity))).exists
  refine ⟨Finset.Icc k (m k), a k, fun j hj => hk.trans (Finset.mem_Icc.mp hj).1,
    fun j _ => ha k j, hsum k, ?_⟩
  rwa [← dist_eq_norm]

end JointAnalysis.AN07.C06_04
