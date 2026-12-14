import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.DeckLoopLift
import Mathlib.Topology.Homotopy.Lifting

/-! Covering-space lifts of free homotopies, for GEO-07, D03.11. -/

namespace Geo0701.DeckLoopLift

open scoped unitInterval

universe u v

theorem exists_lift_to_deck_of_freelyHomotopic :
    Specs.exists_lift_to_deck_of_freelyHomotopicType.{u,v} := by
  intro E M _ _ p hp A α β ⟨H, hα, hβ, hclosed⟩ x L hL hstart hend
  have hInitial (t : I) : H (0, t) = p (L t) := (hα t).trans (hL t).symm
  let F := hp.liftHomotopy H L hInitial
  have hF (q : I × I) : p (F q) = H q :=
    congrFun (hp.liftHomotopy_lifts H L hInitial) q
  have hF₀ (t : I) : F (0, t) = L t := hp.liftHomotopy_zero H L hInitial t
  -- The two endpoint tracks project to the same trace. Match them at time zero
  -- by applying the deck transformation to the initial-endpoint track.
  have hTracks : (fun s : I => F (s, 1)) = fun s : I => A.val (F (s, 0)) := by
    refine hp.eq_of_comp_eq (F.continuous.comp (continuous_id.prodMk continuous_const))
      (A.val.continuous.comp (F.continuous.comp (continuous_id.prodMk continuous_const)))
      ?_ 0 ?_
    · funext s
      change p (F (s, 1)) = p (A.val (F (s, 0)))
      calc
        p (F (s, 1)) = H (s, 1) := hF (s, 1)
        _ = H (s, 0) := (hclosed s).symm
        _ = p (F (s, 0)) := (hF (s, 0)).symm
        _ = p (A.val (F (s, 0))) := (congrFun A.property (F (s, 0))).symm
    · rw [hF₀, hF₀, hstart, hend]
  let K : C(I, E) := F.comp ((ContinuousMap.const I (1 : I)).prodMk (ContinuousMap.id I))
  refine ⟨F (1, 0), K, fun t => (hF (1, t)).trans (hβ t), rfl, ?_⟩
  exact congrFun hTracks 1

theorem nontrivial_of_lift_endpoints_ne :
    Specs.nontrivial_of_lift_endpoints_neType.{u,v} := by
  intro E M _ _ p hp α L hL hne
  rintro ⟨z, H, hα, hConst, hclosed⟩
  have hInitial (t : I) : H (0, t) = p (L t) := (hα t).trans (hL t).symm
  let F := hp.liftHomotopy H L hInitial
  have hF (q : I × I) : p (F q) = H q :=
    congrFun (hp.liftHomotopy_lifts H L hInitial) q
  have hF₀ (t : I) : F (0, t) = L t := hp.liftHomotopy_zero H L hInitial t
  -- The last slice lifts a constant loop and thus has coincident endpoints.
  have hFinal (t : I) : p (F (1, t)) = z := (hF (1, t)).trans (hConst t)
  have hFinalEnds : F (1, 0) = F (1, 1) :=
    hp.const_of_comp (F.continuous.comp (continuous_const.prodMk continuous_id))
      (fun t t' => (hFinal t).trans (hFinal t').symm) 0 1
  -- Uniqueness from time one identifies the endpoint tracks back to time zero.
  have hTracks : (fun s : I => F (s, 0)) = fun s : I => F (s, 1) := by
    refine hp.eq_of_comp_eq (F.continuous.comp (continuous_id.prodMk continuous_const))
      (F.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 1 hFinalEnds
    funext s
    change p (F (s, 0)) = p (F (s, 1))
    rw [hF, hF]
    exact hclosed s
  exact hne ((hF₀ 0).symm.trans ((congrFun hTracks 0).trans (hF₀ 1)))

end Geo0701.DeckLoopLift
