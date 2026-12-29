import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_01
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory FourierTransform
open scoped ContDiff
namespace JointExpansions.AN19
open Shells
open private existsCut delta_annular delta localTest from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
variable {d N : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {m μ : ℝ} {a : E d × E N → ℂ}

private def probe (χ : TestSpace U) (ξ : E d) : TestSpace U :=
  let e := JointAnalysis.AN11.Expected.planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
  P102.U4.coefficientTestProduct ⟨e.val, e.property.1.mono (Set.subset_univ _)⟩ χ

private lemma probe_eq (χ : TestSpace U) (ξ x : E d) :
    probe χ ξ x = Complex.exp (-Complex.I * (dot x ((2 * Real.pi) • ξ) : ℂ)) * χ x := by
  change Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) * χ x = _
  rw [dot, real_inner_smul_right, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm (ξ _), Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sum]
  ring_nf

private lemma lowRapid {g : E d → ℂ} (hg : ContDiffOn ℝ ∞ g U) (χ : TestSpace U)
    (k : ℕ) : ∃ C : ℝ, ∀ ξ : E d,
      ‖∫ x, g x * probe χ ξ x‖ ≤ C * ((1 + ‖ξ‖)^k)⁻¹ := by
  let f := P102.U4.coefficientTestProduct ⟨g,hg⟩ χ
  let s := f.hasCompactSupport.toSchwartzMap f.contDiff
  have eq (ξ : E d) : (∫ x, g x * probe χ ξ x) = 𝓕 s ξ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    rw [probe_eq, dot, real_inner_smul_right, smul_eq_mul]
    change _ = _ * (g x * χ x)
    push_cast
    ring_nf
  have h := fun ξ => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (k,0)) (le_refl k) (le_refl 0) (𝓕 s) ξ
  simp only [norm_iteratedFDeriv_zero] at h
  refine ⟨2 ^ k * ((Finset.Iic (k, (0 : ℕ))).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 s),fun ξ => ?_⟩
  rw [eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h ξ

private lemma lowSmooth (hp : IsPhase Ω φ) (ha : angularLocalization Ω a)
    (hs : phaseSymbol U μ a) (hz : N ≠ 0 ∨ ∀ x, φ (x,0) = 0)
    {b : E N → ℂ} (hb : FrequencyCutoff b) :
    ContDiffOn ℝ ∞ (phaseCutoffKernel φ a b 1) U := by
  have ht : SymbolCutoff (fun t => 1 - b t) := by
    refine ⟨contDiff_const.sub hb.1, ?_, ?_⟩
    · filter_upwards [hb.2.2] with t ht
      simp [ht]
    obtain ⟨R,hR⟩ := hb.2.1.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
    refine ⟨R, fun t ht => ?_⟩
    change 1 - b t = 1
    rw [image_eq_zero_of_notMem_tsupport (fun h => ht.not_ge (hR t h)),sub_zero]
  rw [show phaseCutoffKernel φ a b 1 = boundedPhaseChange φ a (fun _ => 1) (fun t => 1 - b t) by
    funext x; simp [phaseCutoffKernel,boundedPhaseChange]]
  exact
    C05_01.first_cutoff_smooth (U := U) hp ha hs.1 ht hz


private lemma shellRapid {Γ : Set (E d)} (hc : JointAnalysis.AN11.IsOpenCone Γ)
    (χ : TestSpace U) {ψ : E N → ℂ} (s : ℝ)
    (he : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ ζ ∈ Γ,
      ‖piece φ a ψ R (fun y => Complex.exp (-Complex.I * dot y ζ) * χ y)‖ ≤
        C * R ^ s * ((1 + R + ‖ζ‖) ^ M)⁻¹)
    (F : E d → ℂ)
    (hs : ∀ ξ, HasSum (fun j : ℕ => piece φ a ψ (2^j) (probe χ ξ)) (F ξ)) :
    JointAnalysis.AN11.RapidDecayOn F Γ := by
  intro k
  obtain ⟨M,hM⟩ := exists_nat_gt s
  obtain ⟨C,hC,hb⟩ := he (M+k)
  let r := (2 : ℝ) ^ (s - M)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg := (summable_geometric_of_lt_one (show 0 ≤ r by unfold r; positivity) hr).mul_left C
  refine ⟨_,fun ξ hξ => (hs ξ).norm_le_of_bounded
    (hg.hasSum.mul_right (((1 + ‖ξ‖)^k)⁻¹)) ?_⟩
  intro j
  have hp : 0 < 2 * Real.pi := by positivity
  rw [show ⇑(probe χ ξ) = _ from funext (probe_eq χ ξ)]
  apply (hb _ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) _ (hc.2.2 ξ hξ _ hp)).trans
  change _ ≤ C * r ^ j * _
  unfold r
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm _ (j : ℝ),
    Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_sub (by positivity),
    Real.rpow_natCast, div_eq_mul_inv, ← mul_assoc, mul_assoc (C * _), ← mul_inv, pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  have hn : ‖ξ‖ ≤ ‖(2 * Real.pi) • ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])
  gcongr <;> linarith [norm_nonneg ξ, show 0 ≤ (2 : ℝ)^j by positivity]

private lemma kernelUnique {K L : DistributionSpace U}
    (hK : phaseKernel U Ω φ m a K) (hL : phaseKernel U Ω φ m a L) : L = K := by
  obtain ⟨b,hb⟩ := existsCut N
  ext f
  exact tendsto_nhds_unique (hL.2.2.2.2 b hb f) (hK.2.2.2.2 b hb f)

theorem phaseWavefront : Expected.phaseWavefront := by
  refine ⟨phaseGeometry, ?_⟩
  intro d N U Ω φ m a hu hp ha hs
  obtain ⟨b,hb⟩ := existsCut N
  by_cases hz : N = 0
  · subst N
    let g := phaseCutoffKernel (fun _ : E d × E 0 => (0 : ℝ)) a b 1
    have hp' : IsPhase Ω (fun _ => 0) := by
      refine ⟨hp.1.1,contDiff_const.contDiffOn,?_⟩
      simp
    have hg : ContDiffOn ℝ ∞ g U := lowSmooth hp' ha hs.1 (Or.inr fun _ => rfl) hb
    let K := P102.U4.regularDistribution U g
    have hK (f : TestSpace U) : K f = ∫ x, g x * f x := by
      unfold K P102.U4.regularDistribution
      rw [TestFunction.integralAgainstBilinCLM_eq_integral
        (hg.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have hk : phaseKernel U Ω φ m a K := by
      refine ⟨hu,hp,ha,hs,?_⟩
      intro c hc f
      have he (ε : ℝ) : phaseCutoffKernel (if (0 : ℕ) = 0 then fun _ => 0 else φ) a c ε = g := by
        funext x
        have eq (t : E 0) : c (ε • t) = b ((1 : ℝ) • t) := by
          rw [Subsingleton.elim (ε • t) 0,Subsingleton.elim ((1 : ℝ) • t) 0,
            hc.2.2.self_of_nhds,hb.2.2.self_of_nhds]
        simp only [g,phaseCutoffKernel,ite_true,eq]
      rw [hK f]
      apply tendsto_const_nhds.congr'
      filter_upwards with ε
      exact congrArg (fun G : E d → ℂ => ∫ x, G x * f x) (he ε).symm
    refine ⟨K,hk,fun _ => kernelUnique hk,?_⟩
    rintro ⟨x,ξ⟩ ⟨hx,hξ,hn⟩
    obtain ⟨χ,hχ,_⟩ := localTest (U := U) (x := x) hx univ_mem
    exfalso
    apply hn
    refine ⟨χ,hχ,{0}ᶜ,⟨isClosed_singleton.isOpen_compl,by simp,?_⟩,hξ,?_⟩
    · intro v hv r hr
      exact smul_ne_zero hr.ne' (show v ≠ 0 from hv)
    intro k
    obtain ⟨C,hC⟩ := lowRapid hg χ k
    refine ⟨C,fun ζ _ => ?_⟩
    change ‖K (probe χ ζ)‖ ≤ _
    rw [hK]
    exact hC ζ
  have h : data U Ω φ (phaseOrder (Module.finrank ℝ (E d)) N m) a :=
    ⟨hu,hp,ha,hs.1,fun e => (hz e).elim⟩
  obtain ⟨K,hlim,_,hsum⟩ := convergence h
  have hk : phaseKernel U Ω φ m a K := by
    refine ⟨hu,hp,ha,hs,?_⟩
    rw [ite_eq_right hz]
    exact hlim
  refine ⟨K,hk,fun _ => kernelUnique hk,?_⟩
  rintro ⟨x,ξ⟩ ⟨hx,hξ,hn⟩
  by_contra hmiss
  have ho : outside Ω φ a x ξ := fun q hq he hh => hmiss ⟨q,hq,he,hh⟩
  obtain ⟨χ,hχ,Γ,hΓ,hi,he⟩ := fourierEstimate h x hx ξ hξ ho
  apply hn
  refine ⟨χ,hχ,Γ,hΓ,hi,?_⟩
  have hr := shellRapid hΓ χ _ (he _ (delta_annular hb))
    (fun ζ => K (probe χ ζ) - piece φ a b 1 (probe χ ζ))
    (fun ζ => hsum b hb (probe χ ζ))
  intro k
  obtain ⟨C,hC⟩ := hr k
  obtain ⟨B,hB⟩ := lowRapid (lowSmooth hp.1 ha hs.1 (Or.inl hz) hb) χ k
  refine ⟨C+B,fun ζ hζ => ?_⟩
  change ‖K (probe χ ζ)‖ ≤ _
  rw [add_mul]
  apply (norm_le_norm_sub_add (K (probe χ ζ)) (piece φ a b 1 (probe χ ζ))).trans
  apply add_le_add (hC ζ hζ)
  simpa only [piece,inv_one] using hB ζ

end JointExpansions.AN19
