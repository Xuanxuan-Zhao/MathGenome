import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Smooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Approx
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.RelativeManifoldApproximation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransverseHomotopy

namespace JointTopology.Approx
open SmoothManifolds Set Filter ProductData TransverseHomotopy TransverseHomotopyData
open scoped Topology
universe u v

theorem relativeApproximation : Contracts.relativeApproximationType.{u,v} := by
  intro m n a b M N _ _ S T A F O hT hA hF hlocal hO hg
  obtain ⟨E, hTE, hET⟩ := exists_boundaryless_euclidean_smoothManifold T hT
  have he : LocallySmoothOnSubsetToManifold S.smoothStructure.val E.smoothStructure.val
      A (fun x => F x.val) := by
    intro x
    obtain ⟨U, hU, hx, g, hs, ha⟩ := hlocal x x.property
    refine ⟨U, hU, hx, g, ?_, fun y hy => ha ⟨y.property, hy⟩⟩
    intro y hy
    exact manifoldContDiffAt_comp T.smoothStructure.property.1.1 (hs y hy) (hTE (g y))
  obtain ⟨G, hG, hfix, H, hc, h0, h1, hr, ho, _⟩ :=
    RelativeManifoldApproximation.relative_manifold_approximation S E A F O hA hF he hO hg
  exact ⟨G, fun x => manifoldContDiffAt_comp E.smoothStructure.property.1.1
    (hG x) (hET (G x)), hfix, H, hc, h0, h1, fun t _ hx => hr t _ hx, ho⟩

private theorem affine_time (c : ModelChart 1 .halfSpace unitInterval)
    (hc : c ∈ intervalAtlas) :
    ∃ p : ℝ → Euclidean 1, ContDiff ℝ (⊤ : ℕ∞) p ∧ ∀ t : unitInterval, p t.val = (c t).val := by
  simp only [intervalAtlas, mem_insert_iff, mem_singleton_iff] at hc
  rcases hc with rfl | rfl
  · exact ⟨fun t _ => t, contDiff_pi.mpr fun _ => contDiff_id, fun _ => rfl⟩
  · exact ⟨fun t _ => 1 - t, contDiff_pi.mpr fun _ => contDiff_const.sub contDiff_id,
      fun _ => rfl⟩

private theorem cylinder {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M) (hS : IsBoundaryless S) :
    ∃ Q : Manifold (1 + m) .halfSpace (unitInterval × M), IsSmooth Q S Prod.snd ∧
      ∀ {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N] (T : Manifold n b N)
        (G : unitInterval × M → N), IsSmooth Q T G → IsSmoothPathFamily S T G := by
  obtain ⟨E, I, C, Q, _, hSE, hES, hI, hQ, _⟩ := cylinder_structures_exist S hS
  have hp : IsSmooth Q E Prod.snd := by
    intro z
    obtain ⟨c, hc, hcz⟩ := I.smoothStructure.property.1.1 z.1
    obtain ⟨d, hd, hdz⟩ := E.smoothStructure.property.1.1 z.2
    have hcd := cylinder_productChart_mem E I C Q hQ hc hd
    have hz : z ∈ (productChart C c d).source := by
      rw [productChart_source]
      exact ⟨hcz, hdz⟩
    apply (manifoldContDiffAt_iff_oneChart _ _ _ Q.smoothStructure.property.1
      E.smoothStructure.property.1 Prod.snd z).mpr
    refine ⟨continuous_snd.continuousAt, _, hcd, _, hd, hz, hdz, univ, isOpen_univ,
      mem_univ _, fun y => (C.linearEquiv.symm y).2,
      (contDiff_snd.comp C.linearEquiv.symm.contDiff).contDiffOn, ?_⟩
    exact Eventually.of_forall fun w => by simp only [productChart_val,
      C.linearEquiv.symm_apply_apply]
  refine ⟨Q, fun z => manifoldContDiffAt_comp E.smoothStructure.property.1.1
    (hp z) (hES z.2), ?_⟩
  intro n b N _ T G hG
  refine ⟨continuous_iff_continuousAt.mpr fun z => (hG z).1, ?_⟩
  intro z e he j hj hze hzj
  obtain ⟨c, hc, hcz⟩ := intervalAtlas_isContDiffAtlas.1 z.1
  obtain ⟨d, hd, hdz⟩ := E.smoothStructure.property.1.1 z.2
  have hcd := cylinder_productChart_mem E I C Q hQ (intervalAtlas_subset I hI hc) hd
  have hz : z ∈ (productChart C c d).source := by
    rw [productChart_source]
    exact ⟨hcz, hdz⟩
  obtain ⟨p, hps, hpt⟩ := affine_time c hc
  obtain ⟨U, hu, hzu, f, hf, ef⟩ := (hSE z.2).2 e he d hd hze hdz
  obtain ⟨V, hv, hzv, g, hg, eg⟩ := (hG z).2 _ hcd _ hj hz hzj
  let B : Set (ℝ × Euclidean m) := Prod.snd ⁻¹' U
  let P : ℝ × Euclidean m → Euclidean (1 + m) :=
    fun y => C.linearEquiv (p y.1, f y.2)
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) P B :=
    C.linearEquiv.contDiff.contDiffOn.comp
      ((hps.comp contDiff_fst).contDiffOn.prodMk (hf.comp contDiff_snd.contDiffOn
        (fun _ hy => hy))) (mapsTo_univ _ _)
  have eqP : (fun w : unitInterval × M => P (w.1.val, (e w.2).val)) =ᶠ[𝓝 z]
      fun w => (productChart C c d w).val := by
    filter_upwards [continuous_snd.continuousAt.eventually ef] with w hw
    change f (e w.2).val = (d w.2).val at hw
    simp only [P, hpt, hw, productChart_val]
  refine ⟨B ∩ P ⁻¹' V, hP.continuousOn.isOpen_inter_preimage
    (hu.preimage continuous_snd) hv, ⟨hzu, ?_⟩, g ∘ P,
    hg.comp (hP.mono inter_subset_left) (fun _ hy => hy.2), (eqP.fun_comp g).trans eg⟩
  change P (z.1.val, (e z.2).val) ∈ V
  rw [eqP.eq_of_nhds]
  exact hzv

theorem collarApproximation : Contracts.collarApproximationType.{u,v} := by
  intro m n a b M N _ _ S T L R f g F O hS hT hL hR hdis hf hg hF hl hr hO hgraph
  let A := {z : unitInterval × M | z.1 ∈ L ∪ R}
  have hA : IsClosed A := (hL.union hR).preimage continuous_fst
  obtain ⟨Q, hp, hpath⟩ := cylinder.{u,v} S hS
  have hlocal : ∀ z ∈ A, ∃ U : Set (unitInterval × M), IsOpen U ∧ z ∈ U ∧
      ∃ k : unitInterval × M → N,
        ManifoldSmoothOn Q.smoothStructure.val T.smoothStructure.val k U ∧ EqOn k F (A ∩ U) := by
    intro z hz
    rcases hz with hz | hz
    · refine ⟨Prod.fst ⁻¹' Rᶜ, hR.isOpen_compl.preimage continuous_fst,
        Set.disjoint_left.mp hdis hz, f ∘ Prod.snd, ?_, ?_⟩
      · exact fun w _ => manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hp w) (hf w.2)
      · intro w hw
        exact (hl w.1 (Or.resolve_right hw.1 hw.2) w.2).symm
    · refine ⟨Prod.fst ⁻¹' Lᶜ, hL.isOpen_compl.preimage continuous_fst,
        Set.disjoint_right.mp hdis hz, g ∘ Prod.snd, ?_, ?_⟩
      · exact fun w _ => manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hp w) (hg w.2)
      · intro w hw
        exact (hr w.1 (Or.resolve_left hw.1 hw.2) w.2).symm
  obtain ⟨G, hG, heq, H⟩ := relativeApproximation Q T A F O hT hA hF hlocal hO hgraph
  exact ⟨G, hpath T G hG, heq, H⟩

end JointTopology.Approx
