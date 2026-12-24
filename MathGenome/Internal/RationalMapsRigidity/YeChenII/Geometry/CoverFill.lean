import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.CoverFill
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnFill
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
import Batteries.Tactic.OpenPrivate

open Set Function
open scoped ContinuousMap

namespace YeChenII

open DiskSpec (S disk unitDisk sphericalDiam)
open RatdefsSpec (ratIterate)
open CoverdefsSpec (IsPlaneSphereHolomorphicCover)
open private rational_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnFill
open private locallyPathConnected_of_basis model_basis from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift

private theorem disk_cover_injective_of_simply_connected_image
    {W D : Set S} {p : ℂ → S} {r : ℝ}
    (hp : IsPlaneSphereHolomorphicCover unitDisk W p)
    (hr : r < 1) (hD : IsOpen D) (hDs : IsSimplyConnected D)
    (hDW : D ⊆ W) (himage : MapsTo p (disk 0 r) D) :
    InjOn p (disk 0 r) := by
  intro a ha b hb hab
  have hrpos : 0 < r := (dist_nonneg (x := a) (y := (0 : ℂ))).trans_lt ha
  have hsub : disk 0 r ⊆ unitDisk := Metric.ball_subset_ball hr.le
  obtain ⟨hpW, hsurj, hcov⟩ := hp.2.2.1
  let P : unitDisk → W := fun z => ⟨p z, hpW z.property⟩
  let I : C(D, W) := ⟨Set.inclusion hDW, continuous_inclusion hDW⟩
  let J : C(↥(disk 0 r), unitDisk) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  let q : C(↥(disk 0 r), D) :=
    ⟨fun z => ⟨p z, himage z.property⟩,
      (continuous_subtype_val.comp (hcov.continuous.comp J.continuous)).subtype_mk _⟩
  let : LocallyPathConnectedSpace S :=
    locallyPathConnected_of_basis (model_basis (M := .sphere))
  let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let : SimplyConnectedSpace D := hDs
  let : PreconnectedSpace ↥(disk 0 r) :=
    Subtype.preconnectedSpace (Metric.isConnected_ball (x := (0 : ℂ)) hrpos).2
  let aD : D := ⟨p a, himage ha⟩
  let aU : unitDisk := ⟨a, hsub ha⟩
  obtain ⟨g, ⟨hga, hpg⟩, _⟩ :=
    Lift.pointed_lift (p := P) ⟨hsurj, hcov⟩ I aD aU rfl
  have heq : (g : D → unitDisk) ∘ q = J :=
    hcov.eq_of_comp_eq (g.continuous.comp q.continuous) J.continuous
      (funext fun z => congr_fun hpg (q z)) ⟨a, ha⟩ hga
  have hq : q ⟨a, ha⟩ = q ⟨b, hb⟩ := Subtype.ext hab
  exact congrArg Subtype.val
    (((congr_fun heq ⟨a, ha⟩).symm.trans (congrArg g hq)).trans (congr_fun heq ⟨b, hb⟩))

theorem cover_fill : CoverFillSpec.cover_fill_type := by
  intro d hd f
  obtain ⟨ν, hν, hνle, _, hsegment⟩ := en_fill hd f
  refine ⟨ν, hν, hνle, ?_⟩
  intro k V U x p r _ _ W hp hr0 hr E hsmall hU hJordan hUV hdiam hterminal
  have hclosed : Metric.closedBall (0 : ℂ) r ⊆ unitDisk :=
    Metric.closedBall_subset_ball hr
  obtain ⟨hpW, _, hcov⟩ := hp.2.2.1
  have hpc : ContinuousOn p unitDisk :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtype_val.comp hcov.continuous)
  have hEc : IsCompact E := (isCompact_closedBall _ _).image_of_continuousOn (hpc.mono hclosed)
  have hE : IsConnected E :=
    (Metric.isConnected_closedBall hr0).image p (hpc.mono hclosed)
  have hEsmall : sphericalDiam E < Real.pi / 10 := by
    have hzero := (hsmall 0 (Nat.zero_le k)).trans_le hνle
    simpa [RatdefsSpec.ratIterate] using hzero
  obtain ⟨hEfill, _, hconn, _, _⟩ := fill_properties E hEc hE hEsmall
  have hkcont : Continuous (ratIterate f k) := (rational_continuous f).iterate k
  have hkfill := fill_subset_jordan_disk (ratIterate f k '' E) U
    (hEc.image hkcont) (hE.image _ hkcont.continuousOn)
    ((hsmall k le_rfl).trans_le hνle) hterminal hU hJordan hdiam
  have hpre : FillSpec.fill E ⊆ (ratIterate f k) ⁻¹' V :=
    fun y hy => hUV (hkfill (hsegment E k hEc hE hsmall k le_rfl ⟨y, hy, rfl⟩))
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r := Metric.mem_closedBall_self hr0
  have hW0 : p 0 ∈ W := hpW (hclosed h0)
  have hfillW : FillSpec.fill E ⊆ W := by
    dsimp only [W] at hW0 ⊢
    rw [connectedComponentIn_eq hW0]
    exact hconn.2.subset_connectedComponentIn (hEfill ⟨0, h0, rfl⟩) hpre
  refine ⟨hfillW, ?_⟩
  intro a ha b hb hab
  have hsub : disk 0 r ⊆ unitDisk := Metric.ball_subset_ball hr.le
  have hOpen : IsOpen (p '' disk 0 r) := by
    have hopen := hcov.isOpenMap (Subtype.val ⁻¹' disk 0 r)
      (Metric.isOpen_ball.preimage continuous_subtype_val)
    have himage : p '' disk 0 r =
        Subtype.val '' ((fun z : unitDisk => (⟨p z, hpW z.property⟩ : W)) ''
          (Subtype.val ⁻¹' disk 0 r)) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, ⟨⟨z, hsub hz⟩, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
    rw [himage]
    exact hp.2.1.isOpenMap_subtype_val _ hopen
  have hInt : p '' disk 0 r ⊆ interior (FillSpec.fill E) :=
    interior_maximal (fun _ ⟨z, hz, he⟩ => hEfill ⟨z, Metric.ball_subset_closedBall hz, he⟩) hOpen
  have haInt : p a ∈ interior (FillSpec.fill E) := hInt ⟨a, ha, rfl⟩
  let D := connectedComponentIn (interior (FillSpec.fill E)) (p a)
  have hDsub : D ⊆ interior (FillSpec.fill E) := connectedComponentIn_subset _ _
  have hDs : IsSimplyConnected D := fill_interior_components E hEc hE hEsmall _ haInt
  let : LocallyPathConnectedSpace S :=
    locallyPathConnected_of_basis (model_basis (M := .sphere))
  have hDopen : IsOpen D := isOpen_interior.connectedComponentIn
  have hrpos : 0 < r := (dist_nonneg (x := a) (y := (0 : ℂ))).trans_lt ha
  have hImageD : p '' disk 0 r ⊆ D :=
    ((Metric.isConnected_ball hrpos).image p (hpc.mono hsub)).2.subset_connectedComponentIn
      ⟨a, ha, rfl⟩ hInt
  exact disk_cover_injective_of_simply_connected_image hp hr hDopen hDs
    (hDsub.trans (interior_subset.trans hfillW)) (mapsTo_iff_image_subset.mpr hImageD) ha hb hab

end YeChenII
