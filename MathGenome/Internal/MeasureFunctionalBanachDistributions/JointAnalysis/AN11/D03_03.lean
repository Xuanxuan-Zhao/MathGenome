import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SingularProjection
import Mathlib.Analysis.Normed.Module.Normalize
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointAnalysis.AN11
open P102.U4 TopologicalSpace Set NormedSpace
open scoped Topology
open private cutoffAt extendTest from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SingularProjection
open private piece rays sumDecay from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_02
open private waveWord momentBound c from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency

variable {d : ℕ} {Ω : Opens (Space d)}
variable {u : DistributionSpace ℂ Ω} {V Γ : Set (Space d)}

private def LocalDecay (u : DistributionSpace ℂ Ω) (V Γ : Set (Space d)) : Prop :=
  ∀ a : TestSpace ℂ Ω, tsupport a ⊆ V → RapidDecayOn (localizedFourier u a) Γ

/-- Shrink the angular neighborhood once, independently of the new test. -/
private theorem localDecay_of_regular {x ξ : Space d} (hx : x ∈ Ω) (hn : ξ ≠ 0)
    (hw : (x,ξ) ∉ wavefrontSet u) :
    ∃ W : Opens (Space d), W ≤ Ω ∧ x ∈ W ∧
      ∃ Δ : Set (Space d), IsOpenCone Δ ∧ ξ ∈ Δ ∧ LocalDecay u W Δ := by
  obtain ⟨χ,hχ,G,ho,hξ,hr⟩ := not_not.mp
    (fun h => hw ⟨hx,hn,h⟩ :
      ¬¬ ∃ χ : TestSpace ℂ Ω, (∀ᶠ y in 𝓝 x, χ y = 1) ∧
        ∃ G : Set (Space d), IsOpenCone G ∧ ξ ∈ G ∧ RapidDecayOn (localizedFourier u χ) G)
  let W : Opens (Space d) := Ω ⊓ ⟨interior {y | χ y = 1}, isOpen_interior⟩
  have hm : normalize ξ ∈ G := ho.2.2 ξ hξ _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  obtain ⟨B,hb,hcl,hs⟩ := exists_mem_nhds_isClosed_subset (ho.1.mem_nhds hm)
  let Δ := {y : Space d | y ≠ 0 ∧ normalize y ∈ interior B}
  refine ⟨W,inf_le_left,⟨hx,mem_interior_iff_mem_nhds.mpr hχ⟩,Δ,?_,
    ⟨hn,mem_interior_iff_mem_nhds.mpr hb⟩,?_⟩
  · refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun h => h.1 rfl,?_⟩
    · rintro y ⟨hy,hi⟩
      have hc : ContinuousAt (normalize : Space d → Space d) y :=
        (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hy)).smul continuousAt_id
      exact Filter.inter_mem (isClosed_singleton.isOpen_compl.mem_nhds hy)
        (hc (isOpen_interior.mem_nhds hi))
    · rintro y ⟨hy,hi⟩ t ht
      exact ⟨smul_ne_zero ht.ne' hy,by rwa [normalize_smul_of_pos ht]⟩
  · intro a ha N
    have he : ∀ y ∈ tsupport a, χ y = 1 :=
      fun y hy => (show interior {z | χ z = 1} ⊆ {z | χ z = 1} from interior_subset) (ha hy).2
    obtain ⟨C,hC⟩ := piece u χ a he ho hr (hcl.inter (show IsClosed (Metric.sphere (0 : Space d) 1) from Metric.isClosed_sphere))
      inter_subset_right (inter_subset_left.trans hs) N
    refine ⟨C, ?_⟩
    rintro y ⟨hy,hi⟩
    exact hC y ⟨normalize y,⟨interior_subset hi,by simp [hy]⟩,‖y‖,
      norm_pos_iff.mpr hy,(norm_smul_normalize y).symm⟩

private theorem multiplier_decay (h : LocalDecay u V Γ) (a : SmoothCoefficient ℂ Ω) :
    LocalDecay (distributionMultiplier a u) V Γ := by
  intro b hb
  have he : localizedFourier (distributionMultiplier a u) b =
      localizedFourier u (coefficientTestProduct a b) := by
    funext ξ
    unfold localizedFourier Expected.localizedFourierValue
    dsimp only
    rw [distributionMultiplier_apply]
    congr 1
    ext x
    simp only [coefficientTestProduct_apply, mul_left_comm]
  rw [he]
  exact h _ (tsupport_mul_subset_right.trans hb)

private theorem partial_fourier (i : Fin d) (b : TestSpace ℂ Ω) (ξ : Space d) :
    localizedFourier (distributionPartial {i} u) b ξ =
      -(Expected.moment [i] ξ * localizedFourier u b ξ +
        localizedFourier u (testPartialWord Ω [i] b) ξ) := by
  let e := Expected.planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
  let a : SmoothCoefficient ℂ Ω := ⟨e.val,e.property.1.mono (subset_univ _)⟩
  have he : testMultiplier (coefficientPartial i a) b =
      Expected.moment [i] ξ • testMultiplier a b := by
    ext x
    change fderiv ℝ a.val x (coordinateVector d i) * b x =
      Expected.moment [i] ξ * (a.val x * b x)
    rw [← mul_assoc]
    exact congrArg (· * b x) (congrFun (waveWord ξ [i]) x)
  change distributionPartial {i} u (testMultiplier a b) =
    -(Expected.moment [i] ξ * u (testMultiplier a b) + u (testMultiplier a (testPartialWord Ω [i] b)))
  rw [distributionPartial_singleton_apply, testMultiplier_derivative testMultiplier
    (fun _ _ _ => rfl), he, map_add, map_smul, smul_eq_mul]

private theorem first_decay (h : LocalDecay u V Γ) (i : Fin d) :
    LocalDecay (distributionPartial {i} u) V Γ := by
  intro b hb N
  have hs : tsupport (testPartialWord Ω [i] b) ⊆ tsupport b := by
    rw [testPartialWord_coe]
    exact tsupport_fderiv_apply_subset ℝ (coordinateVector d i)
  obtain ⟨A,hA⟩ := h b hb (N+1)
  obtain ⟨B,hB⟩ := h _ (hs.trans hb) N
  refine ⟨(1 + ‖c‖) * A + B, fun ξ hξ => ?_⟩
  rw [partial_fourier, norm_neg, add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (hB ξ hξ)
  have ha := hA ξ hξ
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_succ] at ha
  have hm : ‖Expected.moment [i] ξ‖ ≤ (1 + ‖c‖) * (1 + ‖ξ‖) := by
    simpa only [List.length_cons, List.length_nil, zero_add, pow_one] using momentBound ξ [i]
  rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (1 + ‖c‖) * (1 + ‖ξ‖) * ‖localizedFourier u b ξ‖ * (1 + ‖ξ‖)^N := by gcongr
    _ = (1 + ‖c‖) * (‖localizedFourier u b ξ‖ * ((1 + ‖ξ‖)^N * (1 + ‖ξ‖))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

private theorem partial_decay (h : LocalDecay u V Γ) (α : MultiIndex d) :
    LocalDecay (distributionPartial α u) V Γ := by
  induction α using Multiset.induction_on with
  | empty => rwa [derivative_zero d ℂ Ω u]
  | cons i α ih =>
    rw [← Multiset.singleton_add, derivative_add d ℂ Ω]
    exact first_decay ih i

private theorem sum_decay {ι : Type} [Fintype ι] (v : ι → DistributionSpace ℂ Ω)
    (h : ∀ i, LocalDecay (v i) V Γ) : LocalDecay (∑ i, v i) V Γ := by
  intro b hb
  have he : localizedFourier (∑ i, v i) b = fun ξ => ∑ i, localizedFourier (v i) b ξ := by
    funext ξ
    unfold localizedFourier Expected.localizedFourierValue
    dsimp only
    have hh (φ : TestSpace ℂ Ω) : (∑ i, v i) φ = ∑ i, v i φ := by
      change (FunLike.coeAddMonoidHom (DistributionSpace ℂ Ω) (TestSpace ℂ Ω) ℂ
        (∑ i, v i)) φ = _
      rw [map_sum, Finset.sum_apply]
      rfl
    exact hh _
  rw [he]
  exact sumDecay (fun i => localizedFourier (v i) b) Γ (fun i => h i b hb)

private theorem wave_subset {v : DistributionSpace ℂ Ω}
    (h : ∀ V Γ, LocalDecay u V Γ → LocalDecay v V Γ) :
    wavefrontSet v ⊆ wavefrontSet u := by
  rintro ⟨x,ξ⟩ hv
  by_contra hn
  obtain ⟨W,hw,hx,Δ,ho,hξ,hr⟩ := localDecay_of_regular hv.1 hv.2.1 hn
  obtain ⟨a,Z,hz,_,ha⟩ := cutoffAt hx
  exact hv.2.2 ⟨extendTest hw a,(Z.isOpen.eventually_mem hz).mono ha,
    Δ,ho,hξ,h W Δ hr _ a.tsupport_subset⟩

theorem singularSupportAndPseudolocality : Expected.singularSupportAndPseudolocality := by
  refine ⟨@wavefrontSet_isClosed, @wavefrontSet_conic, @singularProjection, ?_⟩
  intro d Ω u
  constructor
  · intro a
    exact wave_subset fun _ _ h => multiplier_decay h a
  · intro ι _ a α
    exact wave_subset fun _ _ h =>
      sum_decay _ fun i => multiplier_decay (partial_decay h (α i)) (a i)

end JointAnalysis.AN11
