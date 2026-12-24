import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M171
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCircleExtension
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegularBoundary
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCircleExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularBoundary
open Filter Function Set
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open Specs.YeChenExp.Limits (freeFilter HolomorphicConvergesOn)
open Specs.YeChenExp.M171 (rescaledIterate_continuation_cover_type)
open Specs.YeChenExp.MCircleExtension (rescaledIterate_limitCover_contains_component_type)
open Specs.YeChenExp.MRegular (regularLocus)
open Specs.YeChenExp.MRegularBoundary (regularLocus_disjoint_closedSingularSet_type)
open Specs.YeChenExp.MSingularSet (cutoffSingularSet closedSingularSet)
open Specs.YeChenExp.Scales (rescaledIterate)
open scoped Topology

namespace YeChenExp

private theorem identity_plane_cover {A : Set ℂ} (ho : IsOpen A) :
    PlaneHolomorphicCover A A id := by
  have hh : D12Complex.HolomorphicOn A id := ⟨ho, fun _ _ => differentiableAt_id⟩
  have hcharts := (Cover.plane_holomorphic_iff A id).mpr hh
  refine ⟨ho, hcharts, ⟨mapsTo_id _, surjective_id, ?_⟩, ?_⟩
  · intro x
    change IsEvenlyCovered (id : A → A) x (id ⁻¹' {x})
    have h : IsEvenlyCovered (id : A → A) x PUnit.{1} := by
      refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, by simp, ?_⟩
      exact ⟨(Homeomorph.prodUnique (↑(univ : Set A)) PUnit.{1}).symm, fun _ => rfl⟩
    exact h.to_isEvenlyCovered_preimage
  · exact fun x hx => ⟨A, A, id, hx, ho, subset_rfl, subset_rfl, mapsTo_id _, mapsTo_id _,
      fun _ _ => rfl, fun _ _ => rfl, hcharts⟩

private theorem restrict_to_regular_components {R W X : Set ℂ} {a : ℂ} {H : ℂ → ℂ}
    (hR : IsOpen R) (ha : a ∈ R) (hRX : R ⊆ X)
    (hAW : connectedComponentIn R a ⊆ W) (hc : PlaneHolomorphicCover W X H)
    (hreg : ∀ z ∈ W, z ∈ R ↔ H z ∈ R) :
    H a ∈ R ∧ PlaneHolomorphicCover
      (connectedComponentIn R a) (connectedComponentIn R (H a)) H := by
  let A := connectedComponentIn R a
  let B := connectedComponentIn R (H a)
  have haA : a ∈ A := mem_connectedComponentIn ha
  have haW : a ∈ W := hAW haA
  have hHa : H a ∈ R := (hreg a haW).mp ha
  have hmap : MapsTo H A R := fun z hz =>
    (hreg z (hAW hz)).mp (connectedComponentIn_subset R a hz)
  have himg : H '' A ⊆ B :=
    (isPreconnected_connectedComponentIn.image H (hc.2.1.2.1.mono hAW)).subset_connectedComponentIn
      (mem_image_of_mem H haA) hmap.image_subset
  have hpre : W ∩ H ⁻¹' B ⊆ R := fun z hz =>
    (hreg z hz.1).mpr (connectedComponentIn_subset R (H a) hz.2)
  have hEq : connectedComponentIn (W ∩ H ⁻¹' B) a = A := by
    apply subset_antisymm (connectedComponentIn_mono a hpre)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn haA
      (fun z hz => ⟨hAW hz, himg (mem_image_of_mem H hz)⟩)
  refine ⟨hHa, ?_⟩
  change PlaneHolomorphicCover A B H
  rw [← hEq]
  exact Cover.holomorphic_cover_component Cover.plane_atlas Cover.plane_atlas hc
    hR.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hHa)
    ((connectedComponentIn_subset R (H a)).trans hRX) haW (mem_connectedComponentIn hHa)

/-- Lemma 17.1 from the continuation covering and the singular-set disjointness of (17.1). -/
theorem rescaledIterate_continuation_cover_conditional
    (continueCover : rescaledIterate_limitCover_contains_component_type)
    (boundary : regularLocus_disjoint_closedSingularSet_type) :
    rescaledIterate_continuation_cover_type := by
  intro c μ Γ U r a i z ρ G hregime hΓ hr ha hi hρ A D hDA hGnc hG
  have hA : IsOpen A := (isOpen_regularLocus U r μ).connectedComponentIn
  have : (freeFilter U).NeBot := U.1.neBot
  rcases U.1.em (fun n => i n = 0) with hzero | hpositive
  · have hzeroF : rescaledIterate c r i =ᶠ[freeFilter U] (fun _ => id) := by
      filter_upwards [rescaledIterate_congr c U r i (fun _ => 0) hzero] with n hn
      exact hn.trans (rescaledIterate_zero_time c r n (hr.1 n).ne')
    have hconstant (K : Set ℂ) : TendstoUniformlyOn (rescaledIterate c r i) id (freeFilter U) K := by
      intro V hV
      filter_upwards [hzeroF] with n hn x _
      rw [hn]
      exact refl_mem_uniformity hV
    have heq : EqOn id G D := fun x hx => tendsto_nhds_unique
      ((hconstant {x}).tendsto_at (mem_singleton x))
      ((hG.2.2 isCompact_singleton (singleton_subset_iff.mpr hx)).2.tendsto_at (mem_singleton x))
    exact ⟨a, id, ha, heq, ⟨⟨hA, fun _ _ => differentiableAt_id⟩, hG.2.1,
      fun K _ _ => ⟨Eventually.of_forall fun _ => subset_univ K, hconstant K⟩⟩,
      identity_plane_cover hA⟩
  · have hpos : ∀ᶠ n in freeFilter U, 0 < i n :=
      hpositive.mono fun _ hn => Nat.pos_of_ne_zero hn
    obtain ⟨δ, _, W, H, hW, hWconn, hAW, hHG, hc, hH, _⟩ :=
      continueCover c μ Γ U r a i z ρ G hregime hΓ hr ha hi hpos hρ hDA hGnc hG
    have hbase : regularLocus U r μ ⊆ (insert 0 (cutoffSingularSet c U r (δ.1 : ℝ)))ᶜ := by
      intro x hx hx'
      have hB : x ∈ closedSingularSet c U r := by
        apply subset_closure
        rcases mem_insert_iff.mp hx' with rfl | hx'
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨δ, hx'⟩)
      exact disjoint_left.mp (boundary c μ Γ U r hregime hΓ hr).1 hx hB
    have hnc : ∃ x ∈ W, ∃ y ∈ W, H x ≠ H y := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hGnc
      exact ⟨x, hAW (hDA hx), y, hAW (hDA hy), by rwa [hHG hx, hHG hy]⟩
    have htransport := (rescaledIterate_preserves_regularField c U r i _ W μ H
      hregime.1.1 hr hregime.1.2.2.2 ⟨hWconn.nonempty, hW, hWconn.isPreconnected⟩ hnc hH).2.1
    obtain ⟨hHa, hcov⟩ := restrict_to_regular_components
      (isOpen_regularLocus U r μ) ha hbase hAW hc htransport
    refine ⟨H a, H, hHa, hHG, ⟨⟨hA, fun x hx => hH.1.2 x (hAW hx)⟩, hH.2.1, ?_⟩, hcov⟩
    exact fun _ hK hKA => hH.2.2 hK (hKA.trans hAW)

end YeChenExp

theorem _root_.«YeChenExp».«rescaledIterate_continuation_cover» : _root_.«Specs».«YeChenExp».«M171».«rescaledIterate_continuation_cover_type» :=
  @_root_.«YeChenExp».«rescaledIterate_continuation_cover_conditional» (@_root_.«YeChenExp».«rescaledIterate_limitCover_contains_component») (@_root_.«YeChenExp».«regularLocus_disjoint_closedSingularSet»)
