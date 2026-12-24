import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.CylPrimitive
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylZeros
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtInfinite

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylWindows
open Filter
open scoped Topology

namespace YeChenII

open CylPrimitiveSpec RtCylDataSpec RtCylWindowsSpec RtImproveSpec RtInfiniteSpec
open DiskSpec (sphereFinite)

private theorem eventually_cylinder_end_limits {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {C : ι → CylinderData} {α : ℝ}
    (hone : CylinderPartOne l r C) (himproved : ImprovedCylinderBounds l r C)
    (hstopped : ∀ᶠ i in l, StoppedWindowBounds (r i) (C i) α) :
    ∀ᶠ i in l, (∃ s : CylinderEnd, ∃ y : ℝ, (C i).heights.endpoint s = (y : EReal)) ∧
      ∀ s : CylinderEnd, (C i).heights.infinite s →
        ∃ p : ℂ, Tendsto (C i).center ((C i).heights.atInfiniteEnd s) (𝓝 p) ∧
          (r i).iterate (r i).h p = sphereFinite p ∧ (r i).iterate (r i).k p = sphereFinite p := by
  obtain ⟨hdata, hτ, _, _, hslope, _, hvalue, hderiv, _⟩ := hone
  have hτsmall : ∀ᶠ i in l, (C i).τ < 1 / 100 :=
    hτ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  filter_upwards [hdata, hτsmall, hslope (1 / 10) (by norm_num),
    hvalue (1 / 2) (by norm_num), hderiv (1 / 2) (by norm_num),
    himproved.1 1 zero_lt_one, hstopped] with i hi hτi hxi hvi hdi hri hsi
  obtain ⟨hpos, hgraph, hwindows, _, hlift, hequations⟩ := hi
  have hstop : windowClosureStopBounds (r i) (C i) := by
    refine ⟨hpos, by linarith, 1, zero_lt_one, le_rfl, fun y hy => ?_⟩
    obtain ⟨hρ, hratio⟩ := hri y hy
    have hstep : (C i).step (r i) y ≠ 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcenter⟩ := hgraph
      exact (hcenter y hy).2.2
    refine ⟨hstep, ?_, (hsi.2.2.2 y hy).2.2⟩
    exact ((div_lt_iff₀ hρ).mp hratio).le
  obtain ⟨hfinite, hlimits⟩ :=
    cylinderInfiniteEndLimits (r i) (C i) hstop hgraph hwindows hvi hdi
      (fun y hy => (hxi y hy).le) hlift hequations
  exact ⟨hfinite, fun s hs => (hlimits s hs).2⟩

private theorem primitiveCylinder_of_windows {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {θ : ι → ℝ}
    (hwindows : WindowConstruction l r θ)
    (hzeros : ∀ C : ι → CylinderData, CylinderPartOne l r C →
      ∀ᶠ i in l, CylinderZeros (r i) (C i)) :
    PrimitiveCylinder l r θ := by
  classical
  obtain ⟨α, hα, mStar, C, hone, himproved, hstopped, hscale⟩ := hwindows
  have hlimits := eventually_cylinder_end_limits hone himproved
    (hstopped.mono fun _ hi => hi.2.2.1)
  let IsEndLimit (i : ι) (s : CylinderEnd) (p : ℂ) : Prop :=
    Tendsto (C i).center ((C i).heights.atInfiniteEnd s) (𝓝 p) ∧
      (r i).iterate (r i).h p = sphereFinite p ∧ (r i).iterate (r i).k p = sphereFinite p
  let endPoint (i : ι) (s : CylinderEnd) : ℂ :=
    if h : ∃ p, IsEndLimit i s p then Classical.choose h else 0
  let D (i : ι) : CylinderData := { C i with endPoint := endPoint i }
  refine ⟨mStar, D, ⟨hone, ?_, hscale⟩, himproved, α, hα, ?_⟩
  · filter_upwards [hlimits, hstopped, hzeros C hone] with i hli hsi hzi
    refine ⟨hli.1, hsi.2.2.2, ?_, hzi⟩
    intro s hs
    have hex : ∃ p, IsEndLimit i s p := hli.2 s hs
    change IsEndLimit i s (endPoint i s)
    dsimp only [endPoint]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  · exact hstopped.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩

theorem cylPrimitiveFixed_conditional (windows : rtCylWindowsFixed_type) :
    cylPrimitiveFixed_type := by
  intro f u r θ hmap hsetup hinput hθpos hθ
  apply primitiveCylinder_of_windows (windows f u r θ hmap hsetup hinput hθpos hθ)
  intro C hone
  exact cylinderZerosFixed f u r C hmap hsetup hone

theorem cylPrimitive_conditional (windows : rtCylWindows_type) : cylPrimitive_type := by
  intro f outer inner r θ hmap hsetup hinput hθpos hθ
  apply primitiveCylinder_of_windows (windows f outer inner r θ hmap hsetup hinput hθpos hθ)
  intro C hone
  exact cylinderZerosSuccessive f outer inner r C (fun j n => hmap (j, n)) hsetup hone

end YeChenII

theorem _root_.«YeChenII».«cylPrimitive» : _root_.«YeChenII».«CylPrimitiveSpec».«cylPrimitive_type» :=
  @_root_.«YeChenII».«cylPrimitive_conditional» (@_root_.«YeChenII».«rtCylWindows»)
theorem _root_.«YeChenII».«cylPrimitiveFixed» : _root_.«YeChenII».«CylPrimitiveSpec».«cylPrimitiveFixed_type» :=
  @_root_.«YeChenII».«cylPrimitiveFixed_conditional» (@_root_.«YeChenII».«rtCylWindowsFixed»)
