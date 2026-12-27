import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LastJetLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatJets
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatTrace
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4 P102.Trace
open scoped ENNReal Topology
open ExpandedFA.PartIV.TraceEndpointOne
namespace JointAnalysis.AN11.Last
variable {n k : ℕ} {𝕜 : Type} [RCLike 𝕜]

abbrev Smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :=
  ContDiff ℝ (⊤ : ℕ∞) f

def tensor (a : ℝ → ℝ) (f : Boundary n → 𝕜) (x : Space (n+1)) :=
  a (x (Fin.last n)) • f (transverseProjection (Fin.last n) (ACL.coordinates (n+1) x))

lemma smoothTensor {a : ℝ → ℝ} {f : Boundary n → 𝕜} (ha : Smooth a) (hf : Smooth f) :
    Smooth (tensor a f) :=
  ((ha.comp (ContinuousLinearMap.proj (Fin.last n) : (Fin (n+1) → ℝ) →L[ℝ] ℝ).contDiff).smul
    (hf.comp (transverseProjection (Fin.last n)).contDiff)).comp (ACL.coordinates (n+1)).contDiff

def tangent (j : Fin (n+1)) (f : Boundary n → 𝕜) (z : Boundary n) :=
  fderiv ℝ f z (transverseProjection (Fin.last n) (ExpandedFA.Distributions.coordinateVector j))

lemma step {a : ℝ → ℝ} {f : Boundary n → 𝕜} (ha : Smooth a) (hf : Smooth f)
    (j : Fin (n+1)) :
    (fun x => fderiv ℝ (tensor a f) x (coordinateVector (n+1) j)) =
      if j = Fin.last n then tensor (deriv a) f else tensor a (tangent j f) := by
  let i := Fin.last n
  let e := ACL.coordinates (n+1)
  let P := transverseProjection i
  let q : (Fin (n+1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  funext x
  have hq := (ha.differentiable (by simp) (e x i)).hasDerivAt.comp_hasFDerivAt (e x) q.hasFDerivAt
  have hP := (hf.differentiable (by simp) (P (e x))).hasFDerivAt.comp (e x) P.hasFDerivAt
  change fderiv ℝ (((a ∘ q) • (f ∘ P)) ∘ e) x _ = _
  rw [fderiv_comp x (hq.smul hP).differentiableAt e.differentiableAt,
    (hq.smul hP).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
  simp only [ContinuousLinearEquiv.coe_coe, e, EndpointLift.coordinate_vector]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
  split
  · subst j
    have hz : P (ExpandedFA.Distributions.coordinateVector (Fin.last n)) = 0 := by
      ext z
      change ExpandedFA.Distributions.coordinateVector (Fin.last n) z.val = 0
      unfold ExpandedFA.Distributions.coordinateVector
      apply Pi.single_eq_of_ne
      exact z.property
    rw [hz]
    simp [q, i, ExpandedFA.Distributions.coordinateVector, tensor, P]
  · rename_i h
    simp [q, i, ExpandedFA.Distributions.coordinateVector, Ne.symm h, tensor, tangent, P]

lemma smoothIter {a : ℝ → ℝ} (ha : Smooth a) (b : ℕ) :
    Smooth (iteratedDeriv b a) := by
  induction b with
  | zero => simpa using ha
  | succ b ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right (by simp)).clm_apply (contDiff_const (c := (1 : ℝ)))

lemma compactIter {a : ℝ → ℝ} (ha : HasCompactSupport a) (b : ℕ) :
    HasCompactSupport (iteratedDeriv b a) := by
  induction b with
  | zero => simpa using ha
  | succ b ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma word {f : Boundary n → 𝕜} (hf : Smooth f) (hc : HasCompactSupport f)
    (l : List (Fin (n+1))) :
    ∃ (b : ℕ) (g : Boundary n → 𝕜), b ≤ l.length ∧ (b = l.length → g = f) ∧
      Smooth g ∧ HasCompactSupport g ∧ ∀ a, Smooth a →
      partialWord (tensor a f) l = tensor (iteratedDeriv b a) g := by
  induction l with
  | nil => exact ⟨0, f, le_rfl, fun _ => rfl, hf, hc, fun a _ => by simp [partialWord]⟩
  | cons j l ih =>
    obtain ⟨b,g,hb,he,hg,hgc,h⟩ := ih
    by_cases hj : j = Fin.last n
    · refine ⟨b+1,g,by simp [hb],by simpa using he,hg,hgc,fun a ha => ?_⟩
      rw [partialWord, h a ha, step (smoothIter ha b) hg, ite_eq_left hj, iteratedDeriv_succ]
    · refine ⟨b,tangent j g,by simp; omega,by simp; omega,?_,?_,fun a ha => ?_⟩
      · exact (hg.fderiv_right (by simp)).clm_apply contDiff_const
      · exact (hgc.fderiv ℝ).comp_left (g := fun L => L
          (transverseProjection (Fin.last n) (ExpandedFA.Distributions.coordinateVector j))) rfl
      · rw [partialWord, h a ha, step (smoothIter ha b) hg, ite_eq_right hj]

lemma normal {a : ℝ → ℝ} {f : Boundary n → 𝕜} (ha : Smooth a) (hf : Smooth f)
    (r : ℕ) : multiPartial (tensor a f) (Multiset.replicate r (Fin.last n)) =
      tensor (iteratedDeriv r a) f := by
  unfold multiPartial
  rw [show (Multiset.replicate r (Fin.last n)).sort (· ≤ ·) =
      List.replicate r (Fin.last n) by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simp, fun j hj => (Multiset.mem_replicate.mp ((Multiset.mem_sort _).mp hj)).2⟩]
  induction r with
  | zero => simp [partialWord]
  | succ r ih =>
    rw [List.replicate_succ, partialWord, ih, step (smoothIter ha r) hf, ite_eq_left rfl,
      iteratedDeriv_succ]

def profile (k : ℕ) (t : ℝ) :=
  ((k.factorial : ℝ)⁻¹ * t^k) * (default : ContDiffBump (0 : ℝ)) t

lemma profileSmooth (k : ℕ) : Smooth (profile k) :=
  (contDiff_const.mul (contDiff_id.pow k)).mul (default : ContDiffBump (0 : ℝ)).contDiff

lemma profileCompact (k : ℕ) : HasCompactSupport (profile k) :=
  (default : ContDiffBump (0 : ℝ)).hasCompactSupport.mul_left
    (f := fun t => (k.factorial : ℝ)⁻¹ * t^k)

lemma profileJet (k b : ℕ) :
    iteratedDeriv b (profile k) 0 = if b = k then 1 else 0 := by
  have he : profile k =ᶠ[𝓝 0] fun t => (k.factorial : ℝ)⁻¹ * t^k := by
    filter_upwards [(default : ContDiffBump (0 : ℝ)).eventuallyEq_one] with t ht
    simp [profile, ht]
  rw [he.iteratedDeriv_eq b, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split <;> simp [Nat.factorial_ne_zero]

/-- Scaling the entire profile by δ^k cancels the inverse powers from the
normal derivatives at the boundary up through order k. -/
def scaled (k : ℕ) (δ t : ℝ) := δ^k * profile k (δ⁻¹ * t)

lemma scaledSmooth (k : ℕ) (δ : ℝ) : Smooth (scaled k δ) :=
  contDiff_const.mul ((profileSmooth k).comp (contDiff_const.mul contDiff_id))

lemma scaledCompact (k : ℕ) {δ : ℝ} (hd : 0 < δ) : HasCompactSupport (scaled k δ) :=
  ((profileCompact k).comp_homeomorph
    (Homeomorph.smul (Units.mk0 δ⁻¹ (inv_ne_zero hd.ne')))).mul_left
      (f := fun _ => δ^k)

lemma scaledD (k b : ℕ) (δ t : ℝ) :
    iteratedDeriv b (scaled k δ) t =
      δ^k * (δ⁻¹ ^ b * iteratedDeriv b (profile k) (δ⁻¹ * t)) := by
  unfold scaled
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul ((profileSmooth k).of_le (by simp : (b : WithTop ℕ∞) ≤ _))]

lemma scaledJet (k b : ℕ) {δ : ℝ} (hd : 0 < δ) :
    iteratedDeriv b (scaled k δ) 0 = if b = k then 1 else 0 := by
  rw [scaledD, mul_zero, profileJet]
  split
  · subst b
    rw [mul_one, ← mul_pow, mul_inv_cancel₀ hd.ne', one_pow]
  · simp

lemma scaledMass {b : ℕ} (hb : b ≤ k+1) {δ : ℝ} (hd : 0 < δ) :
    (∫ t, ‖iteratedDeriv b (scaled k δ) t‖) =
      δ^(k+1-b) * ∫ t, ‖iteratedDeriv b (profile k) t‖ := by
  simp_rw [scaledD, norm_mul, norm_pow, norm_inv, Real.norm_of_nonneg hd.le]
  rw [integral_const_mul, integral_const_mul]
  have h := Measure.integral_comp_smul volume (fun t : ℝ => ‖iteratedDeriv b (profile k) t‖) δ⁻¹
  simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos hd, smul_eq_mul] at h
  rw [h, pow_sub₀ _ hd.ne' hb, pow_succ, inv_pow]
  ring

def mass (k : ℕ) := ∫ t, ‖iteratedDeriv (k+1) (profile k) t‖

lemma mass_nn (k : ℕ) : 0 ≤ mass k := integral_nonneg fun _ => norm_nonneg _

/-- A single coordinate derivative meets the uniform bound for every sufficiently
small scale. The exceptional case b = k+1 leaves the original boundary factor. -/
lemma small {f : Boundary n → 𝕜} (hf : Smooth f) (hc : HasCompactSupport f)
    {G : ℝ} (hG : 0 < G) (hfg : (∫ z, ‖f z‖) = G)
    (α : SobolevIndex (n+1) (k+1)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      Integrable (multiPartial (tensor (scaled k δ) f) α.val) ∧
      (∫ x, ‖multiPartial (tensor (scaled k δ) f) α.val x‖) ≤ (mass k + 1) * G := by
  obtain ⟨b,g,hb,he,hg,hc',hw⟩ := word hf hc (α.val.sort (· ≤ ·))
  rw [Multiset.length_sort] at hb he
  have hbk := hb.trans α.property
  have hlim : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      δ^(k+1-b) * (∫ t, ‖iteratedDeriv b (profile k) t‖) * (∫ z, ‖g z‖) ≤
        (mass k + 1) * G := by
    have hm := mass_nn k
    rcases hbk.eq_or_lt with h|h
    · have eg := he (by have := α.property; omega)
      subst b g
      simp only [tsub_self, pow_zero, one_mul, hfg]
      exact Eventually.of_forall fun _ => by unfold mass at *; nlinarith
    · have ht : Tendsto (fun δ : ℝ => δ^(k+1-b) *
          (∫ t, ‖iteratedDeriv b (profile k) t‖) * (∫ z, ‖g z‖)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow (show k+1-b ≠ 0 by omega)] using
          ((((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).pow (k+1-b)).mul_const
            (∫ t, ‖iteratedDeriv b (profile k) t‖)).mul_const (∫ z, ‖g z‖)
      exact (ht.eventually (gt_mem_nhds (by positivity))).mono fun _ h' => h'.le
  filter_upwards [self_mem_nhdsWithin, hlim] with δ hd hδ
  change 0 < δ at hd
  unfold multiPartial
  rw [hw _ (scaledSmooth k δ)]
  let a := iteratedDeriv b (scaled k δ)
  have ha : Integrable a := (smoothIter (scaledSmooth k δ) b).continuous.integrable_of_hasCompactSupport
    (compactIter (scaledCompact k hd) b)
  have hi := tensor_integrable (Fin.last n) a g ha
    (hg.continuous.integrable_of_hasCompactSupport hc')
  have mp := EndpointLift.coordinates_measurePreserving (n+1)
  refine ⟨mp.integrable_comp_of_integrable hi, ?_⟩
  let H := fun x : Fin (n+1) → ℝ => a (x (Fin.last n)) • g (transverseProjection (Fin.last n) x)
  change (∫ x, ‖H (ACL.coordinates (n+1) x)‖) ≤ _
  rw [mp.integral_comp (ACL.coordinates (n+1)).toHomeomorph.measurableEmbedding
    (fun x => ‖H x‖)]
  unfold H a
  rw [tensor_norm_integral, scaledMass hbk hd]
  exact hδ

lemma realize {d m : ℕ} (Ω : Opens (Space d)) {f : Space d → 𝕜} (hf : Smooth f)
    (hi : ∀ α : SobolevIndex d m, Integrable (multiPartial f α.val)) :
    ∃ u : Sobolev 𝕜 Ω m 1, ∀ α : SobolevIndex d m,
      (sobolevDerivative u α : Space d → 𝕜) =ᵐ[volume.restrict Ω] multiPartial f α.val := by
  have hm (α : SobolevIndex d m) : MemLp (multiPartial f α.val) 1 (volume.restrict Ω) :=
    memLp_one_iff_integrable.mpr (hi α).restrict
  let v := fun α => (hm α).toLp (multiPartial f α.val)
  have hv (α) : (v α : Space d → 𝕜) =ᵐ[volume.restrict Ω] multiPartial f α.val :=
    (hm α).coeFn_toLp
  have hr := (regular_injectivity d 𝕜 Ω (v (zeroSobolevIndex d m)) f
    (domainLp_locallyIntegrable Ω 1 _)
    (hf.continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)).mpr
      (by simpa [multiPartial, partialWord, zeroSobolevIndex] using hv (zeroSobolevIndex d m))
  refine ⟨⟨WithLp.toLp 1 v, (mem_sobolevSubmodule_iff Ω m 1 _).mpr ?_⟩, hv⟩
  intro α
  apply (distributionPartial_eq_regularLp_iff Ω 1 α.val (v (zeroSobolevIndex d m)) (v α)).mp
  rw [hr, derivative_classicalCompatibility d 𝕜 Ω α.val f (hf.of_le (by simp)).contDiffOn]
  exact ((regular_injectivity d 𝕜 Ω _ _ (domainLp_locallyIntegrable Ω 1 (v α))
    (IntegrableOn.locallyIntegrableOn (hi α).restrict)).mpr (hv α)).symm

abbrev W (n k : ℕ) (𝕜 : Type) [RCLike 𝕜] := Sobolev 𝕜 (halfSpace n) (k+1) 1
abbrev B (n : ℕ) (𝕜 : Type) [RCLike 𝕜] := BoundaryLp n 𝕜 1

def normalMap (n : ℕ) (𝕜 : Type) [RCLike 𝕜] (j : Fin (k+1)) :
    W n k 𝕜 →L[𝕜] HalfSobolev n 𝕜 1 := by
  let L : W n k 𝕜 →ₗ[𝕜] HalfSobolev n 𝕜 1 :=
    { toFun := normalDerivative j
      map_add' := by
        intro u v
        apply sobolevUnderlying_injective
        change sobolevUnderlying (normalDerivative j (u+v)) =
          sobolevUnderlying (normalDerivative j u) + sobolevUnderlying (normalDerivative j v)
        simp only [normalDerivative_underlying]
        rfl
      map_smul' := by
        intro c u
        apply sobolevUnderlying_injective
        change sobolevUnderlying (normalDerivative j (c • u)) =
          c • sobolevUnderlying (normalDerivative j u)
        simp only [normalDerivative_underlying]
        rfl }
  refine L.mkContinuous (Fintype.card (SobolevIndex (n+1) 1)) ?_
  intro u
  rw [sobolev_norm, sobolev_norm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro α _
  have h : (α.val + (normalIndex n j).val).card ≤ k+1 := by
    have := α.property
    simp only [Multiset.card_add, normalIndex, Expected.normalIndexValue, Multiset.card_replicate]
    omega
  let β : SobolevIndex (n+1) (k+1) := ⟨_, h⟩
  have he : sobolevDerivative (L u) α = sobolevDerivative u β := by
    apply sobolev_derivative_unique
    rw [← sobolev_derivative_distribution _ _ _ (L u) α]
    symm
    change distributionPartial _ (regularDistribution _ (sobolevUnderlying (normalDerivative j u))) = _
    rw [normalDerivative_underlying, ← sobolev_derivative_distribution _ _ _ u (normalIndex n j),
      ← derivative_add]
  rw [he]
  exact Finset.single_le_sum (f := fun i => ‖sobolevDerivative u i‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ β)

def jets (k : ℕ) (T : HalfSobolev n 𝕜 1 →L[𝕜] B n 𝕜) :
    W n k 𝕜 →L[𝕜] (Fin (k+1) → B n 𝕜) :=
  ContinuousLinearMap.pi fun j => T.comp (normalMap n 𝕜 j)

def insertLast (k : ℕ) (n : ℕ) (𝕜 : Type) [RCLike 𝕜] :
    B n 𝕜 →L[𝕜] (Fin (k+1) → B n 𝕜) :=
  ContinuousLinearMap.single 𝕜 (fun _ => B n 𝕜) (Fin.last k)

lemma lastNorm (g : B n 𝕜) : ‖insertLast k n 𝕜 g‖ = ‖g‖ :=
  Pi.norm_single (G := fun _ : Fin (k+1) => B n 𝕜) (i := Fin.last k) g

def cost (n k : ℕ) :=
  (Fintype.card (SobolevIndex (n+1) (k+1)) : ℝ) * (mass k + 1) + 1

lemma cost_pos (n k : ℕ) : 0 < cost n k := by
  have := mass_nn k
  unfold cost
  positivity

lemma smoothLift (k : ℕ) (T : HalfSobolev n 𝕜 1 →L[𝕜] B n 𝕜) (hT : IsFlatTrace T)
    (g : B n 𝕜) (hg : g ∈ compactSmoothBoundary (Fin.last n)) :
    ∃ u, jets k T u = insertLast k n 𝕜 g ∧ ‖u‖ ≤ cost n k * ‖g‖ := by
  by_cases hz : g = 0
  · subst g
    exact ⟨0, by simp⟩
  obtain ⟨f,hgf,hc,hf⟩ := hg
  have hG : (∫ z, ‖f z‖) = ‖g‖ := by
    rw [lp_one_norm]
    exact integral_congr_ae (hgf.symm.mono fun _ h => congrArg norm h)
  have hall := eventually_all.mpr (small (k := k) (n := n) hf hc (norm_pos_iff.mpr hz) hG)
  obtain ⟨δ,hδ,hd⟩ := (hall.and (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin)).exists
  change 0 < δ at hd
  obtain ⟨u,hu⟩ := realize (halfSpace n) (smoothTensor (scaledSmooth k δ) hf)
    (fun α => (hδ α).1)
  refine ⟨u, ?_, ?_⟩
  · funext j
    change T (normalDerivative j u) = Pi.single (M := fun _ : Fin (k+1) => B n 𝕜) (Fin.last k) g j
    have hv := hu (normalIndex n j)
    unfold normalIndex Expected.normalIndexValue at hv
    simp only [normal (scaledSmooth k δ) hf] at hv
    have ht := flatTrace_restriction n 𝕜 1 ENNReal.one_ne_top T hT (normalDerivative j u) _
      (smoothTensor (smoothIter (scaledSmooth k δ) j.val) hf).continuous.continuousOn
      (by rw [normalDerivative_underlying]; exact hv)
    have hpoint (z : Boundary n) :
        tensor (iteratedDeriv j.val (scaled k δ)) f (point n z 0) =
          (if j.val = k then (1 : ℝ) else 0) • f z := by
      have he := ACL.line_coordinates (Fin.last n) z 0
      have he' : ACL.coordinates (n+1) (point n z 0) =
          ExpandedFA.Sobolev.Lines.coordinateLine (Fin.last n) z 0 := he
      have he0 : point n z 0 (Fin.last n) = 0 :=
        ExpandedFA.Sobolev.Lines.coordinateLine_self (Fin.last n) z 0
      rw [tensor, he', he0, transverseProjection_coordinateLine, scaledJet k _ hd]
    by_cases hj : j = Fin.last k
    · subst j
      rw [Pi.single_eq_same]
      apply Lp.ext
      filter_upwards [ht,hgf] with z h h'
      rw [h,hpoint,h']
      simp
    · rw [Pi.single_eq_of_ne hj]
      apply Lp.ext
      filter_upwards [ht,Lp.coeFn_zero 𝕜 1 (volume : Measure (Boundary n))] with z h h'
      rw [h,hpoint,h']
      simp [show j.val ≠ k from fun he => hj (Fin.ext he)]
  · rw [sobolev_norm]
    calc
      _ ≤ ∑ _ : SobolevIndex (n+1) (k+1), (mass k + 1) * ‖g‖ := by
        apply Finset.sum_le_sum
        intro α _
        rw [lp_one_norm, integral_congr_ae ((hu α).mono fun _ h => congrArg norm h)]
        exact (integral_mono_measure Measure.restrict_le_self
          (ae_of_all _ fun _ => norm_nonneg _) (hδ α).1.norm).trans (hδ α).2
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cost]
        nlinarith [norm_nonneg g]

end JointAnalysis.AN11.Last
namespace JointAnalysis.AN11
open Last

/-- Apply controlled closure in the product of trace spaces. The subgroup consists
of smooth data in the final slot with all other slots zero, so the summation
preserves every lower trace simultaneously. -/
theorem lastJetLift : Expected.LastJetLift := by
  intro n k _hn
  have hC := cost_pos n k
  refine ⟨cost n k + 1, by positivity, ?_⟩
  intro 𝕜 _ T hT g
  let J := jets k T
  let I := insertLast k n 𝕜
  let S : AddSubgroup (B n 𝕜) :=
    (compactSmoothBoundary (𝕜 := 𝕜) (Fin.last n)).toAddSubgroup
  let K := S.map I.toLinearMap.toAddMonoidHom
  let F := J.toLinearMap.toAddMonoidHom.mkNormedAddGroupHom ‖J‖ J.le_opNorm
  have hs : F.SurjectiveOnWith K (cost n k) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
    change ∃ u, jets k T u = insertLast k n 𝕜 x ∧
      ‖u‖ ≤ cost n k * ‖insertLast k n 𝕜 x‖
    rw [lastNorm]
    exact smoothLift k T hT x hx
  have hm : MapsTo I (S : Set _) (K : Set _) :=
    fun x hx => AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩
  have hd : Dense (S : Set (B n 𝕜)) := compactSmoothBoundary_dense (𝕜 := 𝕜) (Fin.last n)
  have hg : I g ∈ K.topologicalClosure := hm.closure I.continuous (hd g)
  obtain ⟨u,hu,hb⟩ := controlled_closure_of_complete hC zero_lt_one hs (I g) hg
  change ‖u‖ ≤ _ * ‖insertLast k n 𝕜 g‖ at hb
  rw [lastNorm] at hb
  have h (j : Fin (k+1)) : Expected.flatJetValue ENNReal.one_ne_top T hT j u =
      Pi.single (M := fun _ : Fin (k+1) => B n 𝕜) (Fin.last k) g j :=
    congrFun hu j
  refine ⟨u,hb,(h _).trans (Pi.single_eq_same _ _),fun j hj => ?_⟩
  rw [h]
  apply Pi.single_eq_of_ne
  intro he
  subst j
  exact (lt_irrefl k) hj

end JointAnalysis.AN11
