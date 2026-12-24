import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepthDef
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ElementaryMaps

noncomputable section

open Set
open scoped YeChenExp

namespace YeChenExp

abbrev depth := Specs.YeChenExp.CDepthDef.depth
abbrev DepthDiskFamily := Specs.YeChenExp.CDepthDef.DepthDiskFamily
abbrev depthRadius := Specs.YeChenExp.CDepthDef.depthRadius
abbrev depthAngle := Specs.YeChenExp.CDepthDef.depthAngle
abbrev depthDiskNormalization := Specs.YeChenExp.CDepthDef.depthDiskNormalization
abbrev depthNormalizedChart := Specs.YeChenExp.CDepthDef.depthNormalizedChart
abbrev markedDepth := Specs.YeChenExp.CDepthDef.markedDepth
abbrev depthDelta := Specs.YeChenExp.CDepthDef.depthDelta
abbrev depthLogChart := Specs.YeChenExp.CDepthDef.depthLogChart
abbrev depthHalfPlane := Specs.YeChenExp.CDepthDef.depthHalfPlane
abbrev depthCayley := Specs.YeChenExp.CDepthDef.depthCayley
abbrev DepthReturnParameters := Specs.YeChenExp.CDepthDef.DepthReturnParameters
abbrev DepthRotationAt := Specs.YeChenExp.CDepthDef.DepthRotationAt
abbrev DepthRotations := Specs.YeChenExp.CDepthDef.DepthRotations
abbrev DepthAngularField := Specs.YeChenExp.CDepthDef.DepthAngularField
abbrev DepthFieldLimit := Specs.YeChenExp.CDepthDef.DepthFieldLimit

theorem depth_polar : Specs.YeChenExp.CDepthDef.depth_polar_type := by
  intro φ z
  refine ⟨(Complex.norm_mul_exp_arg_mul_I (φ z)).symm, ?_⟩
  intro h
  change ‖φ z‖ = 0 at h
  simp [Specs.YeChenExp.CDepthDef.depthAngle, norm_eq_zero.mp h]

private theorem compose_biholomorphicPairs {A B C : Set ℂ} {f g F G : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair A B f g)
    (H : D12Complex.BiholomorphicPair B C F G) :
    D12Complex.BiholomorphicPair A C (F ∘ f) (g ∘ G) := by
  rcases h with ⟨hf, hg, hfm, hgm, hl, hr⟩
  rcases H with ⟨hF, hG, hFm, hGm, hL, hR⟩
  refine ⟨⟨hf.1, fun z hz => (hF.2 _ (hfm hz)).comp z (hf.2 z hz)⟩,
    ⟨hG.1, fun z hz => (hg.2 _ (hGm hz)).comp z (hG.2 z hz)⟩,
    hFm.comp hfm, hgm.comp hGm, ?_, ?_⟩
  · intro z hz
    simp only [Function.comp_apply, hL (hfm hz), hl hz]
  · intro z hz
    simp only [Function.comp_apply, hr (hGm hz), hR hz]

theorem depth_normalizedChart_spec : Specs.YeChenExp.CDepthDef.depth_normalizedChart_spec_type := by
  intro D φ inv z h hz
  change (∃ ψInv, D12Complex.BiholomorphicPair 𝔻 D (depthNormalizedChart φ inv z) ψInv) ∧
    depthNormalizedChart φ inv z 0 = z ∧
    ∀ u ∈ 𝔻, φ (depthNormalizedChart φ inv z u) = depthDiskNormalization φ z u
  let ρ : ℂ := (depthRadius φ z : ℂ)
  let c := Complex.exp ((depthAngle φ z : ℂ) * Complex.I)
  have hρ : ρ ∈ Metric.ball (0 : ℂ) 1 := by
    have hzDisk : φ z ∈ Metric.ball (0 : ℂ) 1 := h.2.2.1 hz
    simpa [ρ, depthRadius, Specs.YeChenExp.CDepthDef.depthRadius, mem_ball_zero_iff]
      using hzDisk
  have hc : ‖-c‖ = 1 := by simp [c, Complex.norm_exp_ofReal_mul_I]
  have hformula : depthDiskNormalization φ z = fun u => -c * D12Complex.DiskPhi ρ u := by
    funext u
    change c * ((ρ - u) / (1 - ρ * u)) = -c * ((u - ρ) / (1 - star ρ * u))
    have hstar : star ρ = ρ := Complex.conj_ofReal _
    rw [hstar, ← neg_sub u ρ, neg_div, neg_mul, mul_neg]
  obtain ⟨A, hA⟩ := D12Complex.DiskAutomorphisms.rotation_phi_automorphism ρ hρ (-c) hc
  rw [← hformula] at hA
  rcases h with ⟨hφ, hinv, hφm, hinvm, hl, hr⟩
  have hinvPair : D12Complex.BiholomorphicPair 𝔻 D inv φ :=
    ⟨hinv, hφ, hinvm, hφm, hr, hl⟩
  refine ⟨⟨A ∘ φ, compose_biholomorphicPairs hA hinvPair⟩, ?_, ?_⟩
  · have hzero : depthDiskNormalization φ z 0 = φ z := by
      change c * ((ρ - 0) / (1 - ρ * 0)) = φ z
      rw [sub_zero, mul_zero, sub_zero, div_one, mul_comm]
      exact (depth_polar φ z).1.symm
    change inv (depthDiskNormalization φ z 0) = z
    rw [hzero]
    exact hl hz
  · intro u hu
    exact hr (hA.2.2.1 hu)

theorem depth_logChart_spec : Specs.YeChenExp.CDepthDef.depth_logChart_spec_type := by
  intro D φ inv z h hz hρ
  have hzDisk : φ z ∈ Metric.ball (0 : ℂ) 1 := h.2.2.1 hz
  have hρlt : depthRadius φ z < 1 := mem_ball_zero_iff.mp hzDisk
  have hδ : 0 < depthDelta φ z := neg_pos.mpr (Real.log_neg hρ hρlt)
  refine ⟨?_, ?_⟩
  · intro V hV
    apply h.2.2.2.1
    change Complex.exp ((depthAngle φ z : ℂ) * Complex.I - (depthDelta φ z : ℂ) * V) ∈
      Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    change 0 < V.re at hV
    simpa [Complex.sub_re, Complex.mul_re] using (neg_neg_of_pos (mul_pos hδ hV))
  · change inv (Complex.exp ((depthAngle φ z : ℂ) * Complex.I -
      (depthDelta φ z : ℂ) * 1)) = z
    rw [mul_one, sub_eq_add_neg, Complex.exp_add]
    have hradius : Complex.exp (-(depthDelta φ z : ℂ)) = (depthRadius φ z : ℂ) := by
      simp [depthDelta, Specs.YeChenExp.CDepthDef.depthDelta, ← Complex.ofReal_exp, Real.exp_log hρ]
    rw [hradius, mul_comm, ← (depth_polar φ z).1]
    exact h.2.2.2.2.1 hz

theorem depth_cayley_spec : Specs.YeChenExp.CDepthDef.depth_cayley_spec_type := by
  have hrot : D12Complex.BiholomorphicPair depthHalfPlane D12Complex.upperHalfPlane
      (fun V => Complex.I * V) (fun Z => -Complex.I * Z) := by
    refine ⟨⟨isOpen_lt continuous_const Complex.continuous_re, fun _ _ =>
      differentiableAt_id.const_mul _⟩,
      ⟨isOpen_lt continuous_const Complex.continuous_im, fun _ _ =>
        differentiableAt_id.const_mul _⟩, ?_, ?_, ?_, ?_⟩
    · intro V hV
      change 0 < (Complex.I * V).im
      change 0 < V.re at hV
      simpa [Complex.mul_im] using hV
    · intro Z hZ
      change 0 < (-Complex.I * Z).re
      change 0 < Z.im at hZ
      simpa [Complex.mul_re] using hZ
    · intro V _
      simp [← mul_assoc, Complex.I_mul_I]
    · intro Z _
      simp [← mul_assoc, Complex.I_mul_I]
  have hforward : D12Complex.cayley ∘ (fun V => Complex.I * V) = depthCayley := by
    funext V
    change (Complex.I * V - Complex.I) / (Complex.I * V + Complex.I) = (V - 1) / (V + 1)
    calc
      _ = (Complex.I * (V - 1)) / (Complex.I * (V + 1)) := by
        simp only [mul_sub, mul_add, mul_one]
      _ = _ := mul_div_mul_left _ _ Complex.I_ne_zero
  have hback : (fun Z => -Complex.I * Z) ∘ D12Complex.cayleyInverse =
      (fun u : ℂ => (1 + u) / (1 - u)) := by
    funext u
    change -Complex.I * (Complex.I * (1 + u) / (1 - u)) = (1 + u) / (1 - u)
    rw [mul_div_assoc', ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  change D12Complex.BiholomorphicPair depthHalfPlane 𝔻 depthCayley
    (fun u : ℂ => (1 + u) / (1 - u))
  rw [← hforward, ← hback]
  have hcayley := D12Complex.ElementaryMaps.cayley_biholomorphicPair
  change D12Complex.BiholomorphicPair D12Complex.upperHalfPlane D12Complex.unitDisk
    D12Complex.cayley D12Complex.cayleyInverse at hcayley
  have hdisk : D12Complex.unitDisk = 𝔻 := by
    ext u
    exact mem_ball_zero_iff.symm
  rw [hdisk] at hcayley
  exact compose_biholomorphicPairs hrot hcayley

end YeChenExp
