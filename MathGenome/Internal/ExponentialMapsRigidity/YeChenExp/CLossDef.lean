import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Geometry
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLossDef
import Mathlib.Analysis.Complex.CoveringMap

noncomputable section

open Set

namespace YeChenExp

abbrev hyperbolicDeriv := Specs.YeChenExp.CLossDef.hyperbolicDeriv
abbrev rightHalfPlane := Specs.YeChenExp.CLossDef.rightHalfPlane
abbrev powerModel := Specs.YeChenExp.CLossDef.powerModel
abbrev exponentialModel := Specs.YeChenExp.CLossDef.exponentialModel
abbrev X := Specs.YeChenExp.CLossDef.X
abbrev B := Specs.YeChenExp.CLossDef.B
abbrev H := Specs.YeChenExp.CLossDef.H
abbrev infiniteLoss := Specs.YeChenExp.CLossDef.infiniteLoss
abbrev finiteLoss := Specs.YeChenExp.CLossDef.finiteLoss

theorem powerModel_on_unitDisk : Specs.YeChenExp.CLossDef.powerModel_on_unitDisk_type := by
  intro m hm
  refine ⟨⟨Metric.isOpen_ball, fun z _ => differentiableAt_id.pow m⟩, ?_⟩
  intro z hz
  have hnorm : ‖z‖ < 1 := by
    change dist z 0 < 1 at hz
    rwa [dist_zero_right] at hz
  change dist (z ^ m) 0 < 1
  rw [dist_zero_right, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hnorm (by omega)

private theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem exponentialModel_hasStrictDerivAt (w : ℂ) :
    HasStrictDerivAt exponentialModel (-exponentialModel w) w := by
  change HasStrictDerivAt (Complex.exp ∘ Neg.neg) (-Complex.exp (-w)) w
  simpa using
    (Complex.hasStrictDerivAt_exp (-w)).comp w (hasStrictDerivAt_id w).neg

private theorem exponentialModel_preimage_punctured :
    exponentialModel ⁻¹' (unitDisk \ {0}) = rightHalfPlane := by
  ext w
  change (dist (Complex.exp (-w)) 0 < 1 ∧ Complex.exp (-w) ∉ ({0} : Set ℂ)) ↔ 0 < w.re
  simp [dist_zero_right, Complex.norm_exp, Real.exp_lt_one_iff]

theorem exponentialModel_on_rightHalfPlane :
    Specs.YeChenExp.CLossDef.exponentialModel_on_rightHalfPlane_type := by
  refine ⟨⟨isOpen_rightHalfPlane, fun w _ =>
    (exponentialModel_hasStrictDerivAt w).hasDerivAt.differentiableAt⟩, ?_⟩
  intro w hw
  change w ∈ rightHalfPlane at hw
  rw [← exponentialModel_preimage_punctured] at hw
  exact hw.1

private theorem holomorphicInPlaneCharts {U : Set ℂ} {f : ℂ → ℂ}
    (hf : D12Complex.HolomorphicOn U f) : HolomorphicInChartsOn planeCharts planeCharts U f := by
  refine ⟨hf.1, fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt, ?_⟩
  intro z hz
  refine ⟨PartialEquiv.refl ℂ, by simp [planeCharts, Specs.YeChenExp.Geometry.planeCharts],
    PartialEquiv.refl ℂ, by simp [planeCharts, Specs.YeChenExp.Geometry.planeCharts],
    Set.mem_univ _, Set.mem_univ _, U, hz, ?_, Set.subset_univ _, ?_, hf⟩
  · intro x hx
    exact ⟨hx, Set.mem_univ _⟩
  · exact mapsTo_univ _ _

theorem exponentialModel_cover : Specs.YeChenExp.CLossDef.exponentialModel_cover_type := by
  change PlaneHolomorphicCover rightHalfPlane (unitDisk \ {0}) exponentialModel
  have hmaps : MapsTo exponentialModel rightHalfPlane (unitDisk \ {0}) := by
    rw [← exponentialModel_preimage_punctured]
    exact fun _ hw => hw
  refine ⟨Metric.isOpen_ball.sdiff isClosed_singleton,
    holomorphicInPlaneCharts exponentialModel_on_rightHalfPlane.1, ⟨hmaps, ?_, ?_⟩, ?_⟩
  · intro y
    have hy₀ : (y : ℂ) ≠ 0 := by simpa using y.property.2
    have he : exponentialModel (-Complex.log y) = y := by
      change Complex.exp (-(-Complex.log y)) = y
      rw [neg_neg, Complex.exp_log hy₀]
    refine ⟨⟨-Complex.log y, ?_⟩, Subtype.ext he⟩
    rw [← exponentialModel_preimage_punctured]
    change exponentialModel (-Complex.log y) ∈ unitDisk \ {0}
    simpa only [he] using y.property
  · have hcover : IsCoveringMapOn exponentialModel ({0}ᶜ : Set ℂ) :=
      Complex.isCoveringMapOn_exp.comp_homeomorph
        (ContinuousLinearEquiv.neg ℂ : ℂ ≃L[ℂ] ℂ).toHomeomorph
    have hrestricted :=
      (hcover.mono (sdiff_subset_compl unitDisk {0})).isCoveringMap_restrictPreimage
    exact hrestricted.comp_homeomorph (Homeomorph.setCongr exponentialModel_preimage_punctured.symm)
  · intro w hw
    have hne (z : ℂ) : -exponentialModel z ≠ 0 :=
      neg_ne_zero.mpr (Complex.exp_ne_zero (-z))
    have hstrict := (exponentialModel_hasStrictDerivAt w).hasStrictFDerivAt_equiv (hne w)
    let e := hstrict.toOpenPartialHomeomorph exponentialModel
    let E := e.restrOpen rightHalfPlane isOpen_rightHalfPlane
    have hE : (E : ℂ → ℂ) = exponentialModel := rfl
    have hwE : w ∈ E.source := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hw⟩
    have hsource : E.source ⊆ rightHalfPlane := inter_subset_right
    refine ⟨E.source, E.target, E.symm, hwE, E.open_source, hsource, ?_, ?_,
      E.symm.mapsTo, ?_, ?_, holomorphicInPlaneCharts ⟨E.open_target, ?_⟩⟩
    · intro y hy
      have hxy := E.right_inv hy
      rw [hE] at hxy
      exact hxy ▸ hmaps (hsource (E.symm.map_source hy))
    · rw [← hE]
      exact E.mapsTo
    · rw [← hE]
      exact fun _ hx => E.left_inv hx
    · rw [← hE]
      exact fun _ hy => E.right_inv hy
    · intro y hy
      have hd := exponentialModel_hasStrictDerivAt (E.symm y)
      rw [← hE] at hd
      exact (E.hasStrictDerivAt_symm hy (hne _) hd).hasDerivAt.differentiableAt

end YeChenExp
