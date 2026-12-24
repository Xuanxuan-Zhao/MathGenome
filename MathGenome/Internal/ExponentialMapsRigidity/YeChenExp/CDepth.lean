import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
noncomputable section

open Filter Set D12Complex
open scoped ENNReal Function Topology YeChenExp

namespace YeChenExp

open Specs.YeChenExp.CReturnDef Specs.YeChenExp.CAnnulusDef
open Specs.YeChenExp.CNesting Specs.YeChenExp.CRotation Specs.YeChenExp.CDepth
open Specs.YeChenExp.JordanSides (RegularJordanLoop ParameterCircle)
open Specs.YeChenExp.CDepthDef (depth)

open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private spherical_complement_connected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
open private zero_mem_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem annulusDisk_riemannComponent {H X : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    {c : ℂ} (hH : 0 < H) (hc : c ∈ annulusInnerDisk Φ X)
    (hloop : ∃ γ : RegularJordanLoop, ∀ t : ℝ,
      γ.curve (t : ParameterCircle) = Φ X (↑(H * t))) :
    Specs.YeChenExp.Geometry.IsRiemannComponent (annulusInnerDisk Φ X) c ∧
      connectedComponentIn (annulusInnerDisk Φ X) c = annulusInnerDisk Φ X := by
  obtain ⟨γ, hγ⟩ := hloop
  obtain ⟨_, E, hsides⟩ := section_sides hH hγ
  have hsc : IsSimplyConnected (annulusInnerDisk Φ X) :=
    (simplyConnected_iff_sphericalComplement_connected _
      ⟨hsides.connected_inside.nonempty, hsides.open_inside,
        hsides.connected_inside.isPreconnected⟩).mpr (spherical_complement_connected hsides)
  have hproper : annulusInnerDisk Φ X ≠ univ := by
    intro heq
    have hm : Φ X 0 ∈ annulusInnerDisk Φ X := heq ▸ mem_univ _
    exact hm.1 (mem_range_self _)
  exact ⟨isRiemannComponent_of_domain hsides.open_inside hsc hproper hc,
    hsides.connected_inside.isPreconnected.connectedComponentIn hc⟩

private theorem depth_eq_green {D : Set ℂ} {φ ψ : ℂ → ℂ} {c : ℂ} {H : ℝ}
    (hH : 0 < H) (hD : Specs.YeChenExp.Geometry.IsRiemannComponent D c)
    (hcomp : connectedComponentIn D c = D) (hp : BiholomorphicPair 𝔻 D ψ φ)
    (hφc : φ c = 0) (y : ℂ) :
    depth D φ H y = ENNReal.ofReal (H / (2 * Real.pi)) * annulusGreen D c y := by
  classical
  have hscale : 0 < H / (2 * Real.pi) := by positivity
  have hψ0 : ψ 0 = c := by
    simpa only [hφc] using hp.2.2.2.2.2 hD.2.1
  by_cases hy : y ∈ D
  · by_cases hyc : y = c
    · subst y
      have hG : annulusGreen D c c = ⊤ := planeGreenExtended_pole hD.2.1
      simp only [depth, hy, hφc, ite_true, hG,
        ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hscale))]
    · have hyφ : φ y ≠ 0 := by
        intro hz
        exact hyc ((hp.2.2.2.2.2 hy).symm.trans ((congrArg ψ hz).trans hψ0))
      have hG : annulusGreen D c y = ENNReal.ofReal (-Real.log ‖φ y‖) :=
        planeGreenExtended_eq_riemann hD (hcomp.symm ▸ hp) hψ0 (hcomp.symm ▸ hy) hyc
      simp only [depth, hy, hyφ, ite_true, ite_false, hG, ← ENNReal.ofReal_mul hscale.le,
        neg_mul, mul_neg]
  · have hG : annulusGreen D c y = 0 :=
      planeGreenExtended_zero (by rwa [hcomp])
    simp only [depth, hy, ite_false, hG, mul_zero]

private theorem depth_eq_rescaled_height {D : Set ℂ} {φ : ℂ → ℂ} {c y : ℂ} {H : ℝ}
    (h : depth D φ H y = ENNReal.ofReal (H / (2 * Real.pi)) * annulusGreen D c y) :
    depth D φ H y = ENNReal.ofReal ((2 * Real.pi)⁻¹) * scaledGreenHeight H D c y := by
  rw [h, scaledGreenHeight, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [div_eq_inv_mul H (2 * Real.pi)]

private theorem depthBounds_of_heightBounds {H X X' σ ε : ℝ}
    {Φ : ℝ → AddCircle H → ℂ} {φ : ℂ → ℂ} {c : ℂ}
    (h : ∀ y, depth (annulusInnerDisk Φ X) φ H y =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) * scaledGreenHeight H (annulusInnerDisk Φ X) c y)
    (hb : SectionHeightBounds Φ X X' σ c ((2 * Real.pi) * ε)) :
    SectionDepthBounds Φ φ X X' σ ε := by
  set t := σ * (X' - X)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hcancel (s : ℝ) :
      ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal ((2 * Real.pi) * s) =
        ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hπ.le), ← mul_assoc,
      inv_mul_cancel₀ hπ.ne', one_mul]
  have hminus : 2 * Real.pi * σ * (X' - X) - 2 * Real.pi * ε =
      (2 * Real.pi) * (t - ε) := by dsimp [t]; ring
  have hplus : 2 * Real.pi * σ * (X' - X) + 2 * Real.pi * ε =
      (2 * Real.pi) * (t + ε) := by dsimp [t]; ring
  unfold SectionHeightBounds at hb
  simp only [hminus, hplus] at hb
  have lower (y : ℂ) (hy : ENNReal.ofReal ((2 * Real.pi) * (t - ε)) ≤
      scaledGreenHeight H (annulusInnerDisk Φ X) c y) :
      ENNReal.ofReal (t - ε) ≤ depth (annulusInnerDisk Φ X) φ H y := by
    rw [h y, ← hcancel (t - ε)]
    gcongr
  have upper (y : ℂ) (hy : scaledGreenHeight H (annulusInnerDisk Φ X) c y ≤
      ENNReal.ofReal ((2 * Real.pi) * (t + ε))) :
      depth (annulusInnerDisk Φ X) φ H y ≤ ENNReal.ofReal (t + ε) := by
    rw [h y, ← hcancel (t + ε)]
    gcongr
  exact ⟨fun y hy => ⟨lower y (hb.1 y hy).1, upper y (hb.1 y hy).2⟩,
    fun y hy => lower y (hb.2.1 y hy), fun y hy => upper y (hb.2.2 y hy)⟩

theorem annulusDepthRotations_conditional :
    diskCoordinateRotations_type → annulusDepthRotations_type := by
  intro hrotation ι l f I chart p q a b X hData hX
  obtain ⟨U, V, σ, c, hσ, hnest, hcenter, hrot⟩ := hrotation hData hX
  refine ⟨U, V, σ, c, hσ, hnest, hcenter, ?_⟩
  intro hinward
  let H i := returnHeight (p i) (q i) a b
  let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let D i := annulusInnerDisk (Φ i)
  obtain ⟨hfixed, _⟩ := hrot hinward
  obtain ⟨_, _, hOpen, hNonempty, hOrd, ha, hb, hpq, hChart, hp, hq, _⟩ := hData
  have hH : Tendsto H l.toFilter atTop :=
    returnHeight_tendsto l p q a b ha hb
      (returnSliceCount_tendsto l f I chart p q a b hOpen hNonempty hOrd ha hb hpq hChart hp hq)
  have hHpos : ∀ᶠ i in l.toFilter, 0 < H i := hH.eventually (eventually_gt_atTop 0)
  have hD : ∀ᶠ i in l.toFilter,
      Specs.YeChenExp.Geometry.IsRiemannComponent (D i X) (c i) ∧
        connectedComponentIn (D i X) (c i) = D i X := by
    have hinterval : IsAnnulusInterval I X X := ⟨le_rfl, by simpa using hX⟩
    filter_upwards [hHpos, hcenter X hX (by simp), hnest X X hinterval] with i hi hc hn
    exact annulusDisk_riemannComponent hi hc.1 (hn.2.1 X ⟨le_rfl, le_rfl⟩)
  let pair i := Specs.YeChenExp.Geometry.normalizedRiemannPair (D i X) (c i)
  refine ⟨hH, hHpos, ⟨fun i => (pair i).1, fun i => (pair i).2, ?_⟩, ?_⟩
  · filter_upwards [hD] with i ⟨hi, hcomp⟩
    obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hi
    constructor
    · change BiholomorphicPair 𝔻 (D i X) (pair i).1 (pair i).2
      rw [hcomp] at hp
      exact hp
    · exact (congrArg (pair i).2 h0).symm.trans (hp.2.2.2.2.1 zero_mem_unitDisk)
  intro ψ φ hpair
  have hdepth : ∀ᶠ i in l.toFilter, ∀ y,
      depth (D i X) (φ i) (H i) y =
        ENNReal.ofReal (H i / (2 * Real.pi)) * annulusGreen (D i X) (c i) y := by
    filter_upwards [hHpos, hD, hpair] with i hH' ⟨hi, hcomp⟩ ⟨hp, h0⟩
    exact depth_eq_green hH' hi hcomp hp h0
  have hsections : ∀ X' ∈ I, 0 < σ * (X' - X) → ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
      SectionDepthBounds (Φ i) (φ i) X X' σ ε := by
    intro X' hX' hXX' ε hε
    filter_upwards [hdepth, hfixed X' hX' hXX' (2 * Real.pi * ε) (by positivity)] with
      i hd ⟨_, hbi, _⟩
    exact depthBounds_of_heightBounds (fun y => depth_eq_rescaled_height (hd y)) hbi
  refine ⟨hdepth, hsections, ?_⟩
  intro b₀ hb₀
  let X' := X + σ * (b₀ / 2)
  have hX' : X' ∈ I := hinward _ (by linarith)
  have hdist : σ * (X' - X) = b₀ / 2 := by
    rcases hσ with h | h <;> dsimp [X'] <;> rw [h] <;> ring
  have hin : 0 < σ * (X' - X) := by rw [hdist]; positivity
  have hdeep : ∀ᶠ i in l.toFilter, ∀ y,
      ENNReal.ofReal b₀ ≤ depth (D i X) (φ i) (H i) y → y ∈ closure (D i X') := by
    filter_upwards [hsections X' hX' hin (b₀ / 4) (by positivity)] with i hbounds y hy
    apply subset_closure
    have hyD : y ∈ D i X := by
      by_contra hnot
      have hzero : depth (D i X) (φ i) (H i) y = 0 := by simp [depth, hnot]
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hb₀)) (hzero ▸ hy)
    by_contra hnot
    have hupper := hbounds.2.2 y ⟨hyD, hnot⟩
    rw [hdist] at hupper
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hb₀).2 (by linarith)))
      (hy.trans hupper)
  constructor
  · filter_upwards [hdeep, hfixed X' hX' hin 1 zero_lt_one] with i hd ⟨_, _, hr⟩ y hy
    exact ⟨(hr (p i) a (Or.inl ⟨rfl, rfl⟩)).1 ⟨y, hd y hy, rfl⟩,
      (hr (q i) (-b) (Or.inr ⟨rfl, rfl⟩)).1 ⟨y, hd y hy, rfl⟩⟩
  · intro ε hε
    filter_upwards [hdeep, hpair, hfixed X' hX' hin ε hε] with i hd ⟨hp, h0⟩ ⟨_, _, hr⟩ y hy
    exact ⟨((hr (p i) a (Or.inl ⟨rfl, rfl⟩)).2 _ _ hp h0 y (hd y hy)).le,
      ((hr (q i) (-b) (Or.inr ⟨rfl, rfl⟩)).2 _ _ hp h0 y (hd y hy)).le⟩

end YeChenExp

theorem _root_.«YeChenExp».«annulusDepthRotations» : _root_.«Specs».«YeChenExp».«CDepth».«annulusDepthRotations_type» :=
  @_root_.«YeChenExp».«annulusDepthRotations_conditional» (@_root_.«YeChenExp».«diskCoordinateRotations»)
