import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorMaps
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorTopology

open scoped TensorProduct
namespace JointAnalysis.AN07.TensorMaps
open TensorTopologySpec TensorEstimates D03_01

theorem map_le : TensorMapsSpec.map_le := by
  intro b 𝕜 E F G H _ _ _ _ _ _ _ _ _ _ _ _ _ S T p q u
  let L := TensorProduct.map S.toLinearMap T.toLinearMap
  cases b with
  | false =>
    refine csSup_le ⟨0, (testBounds p q (L u)).1⟩ ?_
    rintro a ⟨φ, hφ, ψ, hψ, rfl⟩
    have he : productEval φ ψ (L u) = productEval (φ.comp S) (ψ.comp T) u := by
      induction u with
      | tmul x y => rfl
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    change ‖productEval φ ψ (L u)‖ ≤ _
    rw [he]
    exact eval_le_injective (p.comp S.toLinearMap) (q.comp T.toLinearMap)
      (φ := φ.comp S) (ψ := ψ.comp T) (fun x => hφ (S x)) (fun y => hψ (T y)) u
  | true =>
    refine le_csInf (costBounds (p.comp S.toLinearMap) (q.comp T.toLinearMap) u).1 ?_
    rintro a ⟨n, x, y, rfl, rfl⟩
    apply projective_le_cost p q
    exact ⟨n, fun i => S (x i), fun i => T (y i), by rw [map_sum]; rfl, rfl⟩

theorem continuous_map : TensorMapsSpec.continuous_map := by
  intro b 𝕜 E F G H _ _ _ _ _ _ _ _ _ _ _ _ _ S T
  let L := TensorProduct.map S.toLinearMap T.toLinearMap
  apply continuous_def.mpr
  intro U hU
  apply ((TensorTopology.familyTopology b 𝕜 E F).1 _).mpr
  intro u hu
  obtain ⟨n, p, q, r, hc, hball⟩ :=
    ((TensorTopology.familyTopology b 𝕜 G H).1 U).mp hU (L u) hu
  refine ⟨n, fun i => (p i).comp S.toLinearMap, fun i => (q i).comp T.toLinearMap,
    r, fun i => ⟨(hc i).1.comp S.continuous, (hc i).2.1.comp T.continuous, (hc i).2.2⟩, ?_⟩
  intro v hv
  apply hball (L v)
  intro i
  rw [← map_sub]
  exact lt_of_le_of_lt (map_le b S T (p i) (q i) (v - u)) (hv i)

end JointAnalysis.AN07.TensorMaps
