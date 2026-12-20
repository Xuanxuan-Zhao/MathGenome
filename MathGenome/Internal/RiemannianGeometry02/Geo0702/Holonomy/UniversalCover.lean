import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.UniversalCover
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UniversalDeck
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.CoveringStructure

set_option autoImplicit false

namespace Geo0702.Holonomy.UniversalCover

open Set Filter
open scoped Topology unitInterval
open Geo0701.Specs.UniversalDeck (Total projection distinguished)
open P202Specs.Topology
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open SmoothManifolds.CoveringData SmoothManifolds.TangentData
open SmoothManifolds.PathIntegrationData
open SmoothManifolds.BoundaryData (intrinsicBoundary modelFace)

universe u
noncomputable section

theorem smoothCover : Specs.Geo0702.Holonomy.UniversalCover.SmoothCover.{u} := by
  intro n M _ _ S b
  obtain ⟨hcover, hsimply⟩ := Geo0701.UniversalDeck.universalCover S b
  have hp := (P202.Topology.coveringBridge (Total b) M (projection b)).mp hcover
  let : SimplyConnectedSpace (Total b) := hsimply
  have hcount := SmoothManifolds.CoveringTopology.countable_fibers_of_preconnected
    S.topologicalManifold (projection b) hp.1
  obtain ⟨T, hatlas, hT, _, _⟩ :=
    SmoothManifolds.CoveringStructure.exists_canonical_smooth_covering S (projection b)
      hp.1 (Or.inl hcount)
  exact ⟨hsimply, hp.2, hcount, T, hT, hatlas, by simp [intrinsicBoundary, modelFace]⟩

private theorem curveSmoothAt_lift {n : ℕ} {M E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean E}
    {p : E → M} (hp : IsSmoothCovering T S p)
    {f : ℝ → M} {g : ℝ → E} {side : CurveSide}
    (hf : CurveSmoothAt S (f 0) side f)
    (hg : ContinuousWithinAt g (curveParameterSet side) 0)
    (hproj : p ∘ g = f) :
    CurveSmoothAt T (g 0) side g := by
  let D := curveParameterSet side
  have h0 : (0 : ℝ) ∈ D := by cases side <;> simp [D, curveParameterSet]
  let z : D := ⟨0, h0⟩
  let param : D → Euclidean 1 := fun t _ => t.val
  let coord : Euclidean 1 → ℝ := fun x => x 0
  have hc : ContDiff ℝ (⊤ : ℕ∞) coord := contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0
  have hsub (v : ℝ → M) :
      ContinuousWithinAt v D 0 ↔ ContinuousAt (D.domRestrict v) z :=
    continuousWithinAt_iff_continuousAt_domRestrict v h0
  have hf' : SmoothAlongAt S param (D.domRestrict f) z := by
    refine ⟨(hsub f).mp hf.2.1, ?_⟩
    intro c hc' hcz
    obtain ⟨U, hU, hzU, F, hF, heq⟩ := hf.2.2 c hc' hcz
    refine ⟨coord ⁻¹' U, hU.preimage hc.continuous, hzU, F ∘ coord,
      hF.comp hc.contDiffOn (mapsTo_preimage _ _), ?_⟩
    rw [nhdsWithin_eq_map_subtype_coe h0] at heq
    exact heq.symm
  have hLift := SmoothManifolds.CoveringStructure.smooth_lift_alongAt
    T S p hp param (D.domRestrict f) (D.domRestrict g) z hf'
    ((continuousWithinAt_iff_continuousAt_domRestrict g h0).mp hg)
    (funext fun t => congrFun hproj t.val)
  refine ⟨rfl, hg, ?_⟩
  intro c hc' hcz
  obtain ⟨U, hU, hzU, F, hF, heq⟩ := hLift.2 c hc' hcz
  let embed : ℝ → Euclidean 1 := fun t _ => t
  have he : ContDiff ℝ (⊤ : ℕ∞) embed := contDiff_pi.mpr fun _ => contDiff_id
  refine ⟨embed ⁻¹' U, hU.preimage he.continuous, hzU, F ∘ embed,
    hF.comp he.contDiffOn (mapsTo_preimage _ _), ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe h0]
  exact heq.symm

theorem liftRegularity : Specs.Geo0702.Holonomy.UniversalCover.LiftRegularity.{u} := by
  intro n M E _ _ S T p hp a d γ L hL hproj
  let g := IccExtend γ.ordered L
  let f := IccExtend γ.ordered γ.toFun
  have heq : p ∘ g = f := funext fun t => hproj (projIcc a d γ.ordered t)
  have hcont : Continuous g :=
    hL.comp (continuous_projIcc : Continuous (projIcc a d γ.ordered))
  obtain ⟨s, hs⟩ := γ.piecewiseSmooth.2.2
  refine ⟨γ.ordered, hcont.continuousOn, s, ?_⟩
  intro i hi
  refine ⟨(hs i hi).1, hcont.continuousOn, ?_⟩
  intro t ht hlt
  have hshift : Continuous (fun r : ℝ => t + r) := continuous_const.add continuous_id
  have h := curveSmoothAt_lift hp (f := fun r => f (t + r)) (g := fun r => g (t + r))
    (by simpa only [add_zero] using (hs i hi).2.2 t ht hlt)
    ((hcont.comp hshift).continuousWithinAt) (funext fun r => congrFun heq (t + r))
  simpa only [add_zero] using h

theorem liftPath : Specs.Geo0702.Holonomy.UniversalCover.LiftPath.{u} := by
  intro n M _ S b T hp a d γ e h₀
  let left : Icc a d := ⟨a, left_mem_Icc.mpr γ.ordered⟩
  have existsLift : ∃ L : C(Icc a d, Total b),
      (∀ t, projection b (L t) = γ t) ∧ L left = e := by
    rcases γ.ordered.eq_or_lt with h | h
    · refine ⟨ContinuousMap.const _ e, fun t => ?_, rfl⟩
      have ht : t = left := Subtype.ext (le_antisymm (h ▸ t.property.2) t.property.1)
      rw [ht]
      exact h₀
    · let reparam : Icc a d ≃ₜ I := iccHomeoI a d h
      have hleft : reparam left = 0 := Subtype.ext (by simp [reparam, left])
      let path : C(I, M) := ⟨fun t => γ (reparam.symm t),
        γ.continuous.comp reparam.symm.continuous⟩
      have hstart : path 0 = projection b e := by
        change γ (reparam.symm 0) = projection b e
        rw [← hleft, reparam.symm_apply_apply]
        exact h₀.symm
      let lift := hp.1.liftPath path e hstart
      refine ⟨⟨lift ∘ reparam, lift.continuous.comp reparam.continuous⟩, fun t => ?_, ?_⟩
      · change projection b (lift (reparam t)) = γ t
        exact (congrFun (hp.1.liftPath_lifts path e hstart) (reparam t)).trans
          (congrArg γ.toFun (reparam.symm_apply_apply t))
      · change lift (reparam left) = e
        rw [hleft]
        exact hp.1.liftPath_zero path e hstart
  obtain ⟨L, hL, hleft⟩ := existsLift
  let lifted : PiecewiseSmoothPath T a d :=
    ⟨γ.ordered, L, liftRegularity hp γ L L.continuous hL⟩
  refine ⟨lifted, ⟨hL, hleft⟩, fun K hK => ?_⟩
  let : PreconnectedSpace (Icc a d) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have heq : K.toFun = lifted.toFun := hp.1.eq_of_comp_eq K.continuous lifted.continuous
    (funext fun t => (hK.1 t).trans (hL t).symm) left (hK.2.trans hleft.symm)
  exact PiecewiseSmoothPath.ext (congrFun heq)

theorem loopCloses : Specs.Geo0702.Holonomy.UniversalCover.LoopCloses.{u} := by
  intro n M _ _ S b a d γ L hproj hstart
  let : LocallyPathConnectedSpace M :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  have hs := P202.Geometry.BonnetMyers.manifold_semilocallySimplyConnected S
  let H : Subgroup (Pi1 M b) := ⊥
  obtain ⟨hc, hzero, hone, hpref⟩ :=
    P202.Topology.SubgroupCoverConstruction.prefixLift M hs b b H γ.toPath
  have hp := P202.Topology.covering_to_library (Geo0701.UniversalDeck.universalCover S b).1
  let reparam := BasedPath.unitParameter γ.val.ordered
  have hleft : reparam 0 = ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ :=
    Subtype.ext (by simp [reparam, BasedPath.unitParameter])
  have hright : reparam 1 = ⟨d, right_mem_Icc.mpr γ.val.ordered⟩ :=
    Subtype.ext (by simp [reparam, BasedPath.unitParameter])
  have heq : (fun t => L (reparam t)) = SubgroupCover.prefixClasses H γ.toPath :=
    hp.eq_of_comp_eq (L.continuous.comp (BasedPath.continuous_unitParameter _)) hc
      (funext fun t => (hproj (reparam t)).trans (hpref t).symm)
      0 ((congrArg L hleft).trans (hstart.trans hzero.symm))
  have hend := ((congrArg L hright).symm.trans (congrFun heq 1)).trans hone
  rw [hend]
  change SubgroupCover.mk H γ.toPath = SubgroupCover.mk H (Path.refl b) ↔ _
  rw [P202.Topology.SubgroupCoverConstruction.quotientEquality M b b H]
  change loopClass (γ.toPath.trans (Path.refl b).symm) = 1 ↔ γ.NullHomotopic
  unfold BasedPath.NullHomotopic
  rw [← P202.Topology.pathClass_injective.eq_iff]
  simp only [P202.Topology.pathClass_loopClass, P202.Topology.pathClass_one]
  rw [Path.refl_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    ← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]

end
end Geo0702.Holonomy.UniversalCover
