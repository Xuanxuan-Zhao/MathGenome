import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.QcIntegration
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Transition
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace YeChenII

open DiskSpec (S sphericalArea sphericalDist SphereHolomorphicOn)
open CoefficientSpec (SphereCoefficient)
open QcSpec (NormalizedOnTriples HasSphereDirichletEnergy SphereWeakBeltrami)
open QcIntegrationSpec TransitionSpec NormalizedCompactnessSpec QcPassSpec
open private finite_sphericalArea from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weak

private theorem holomorphic_homeomorph_eq_id (G : S ≃ₜ S)
    (hg : SphereHolomorphicOn univ G) (q : Fin 3 → S) (hq : Function.Injective q)
    (hfix : ∀ i, G (q i) = q i) : (G : S → S) = id := by
  open D12Complex.Mobius in
  have hm : IsMobiusTransformation (G : S → S) := by
    have hnc : ¬ ∃ c : S, (G : S → S) = fun _ => c := by
      rintro ⟨c, hc⟩
      exact (show (0 : Fin 3) ≠ 1 by decide)
        (hq (G.injective ((congrFun hc (q 0)).trans (congrFun hc (q 1)).symm)))
    obtain ⟨d, r, hr⟩ := (rational_iff G).2 ⟨hg, hnc⟩
    have hd : d = 1 := (rat_bijective_iff r).1 (hr.symm ▸ G.bijective)
    subst d
    exact (degree_one_iff_mobius G).1 ⟨r, hr⟩
  open D12Complex.Mobius in
  have hi : IsMobiusTransformation (id : S → S) :=
    ⟨1, by simp [Regular], mobiusMap_one.symm⟩
  have h01 : q 0 ≠ q 1 := fun h => (show (0 : Fin 3) ≠ 1 by decide) (hq h)
  have h02 : q 0 ≠ q 2 := fun h => (show (0 : Fin 3) ≠ 2 by decide) (hq h)
  have h12 : q 1 ≠ q 2 := fun h => (show (1 : Fin 3) ≠ 2 by decide) (hq h)
  obtain ⟨F, _, hF⟩ := D12Complex.Mobius.mobius_triples_existsUnique
    (q 0) (q 1) (q 2) (q 0) (q 1) (q 2) h01 h02 h12 h01 h02 h12
  exact (hF G ⟨hm, hfix 0, hfix 1, hfix 2⟩).trans (hF id ⟨hi, rfl, rfl, rfl⟩).symm

private theorem restrictCoefficient_univ (β : SphereCoefficient univ) :
    restrictCoefficient β univ = β := by
  apply AEEqFun.ext
  exact AEEqFun.coeFn_mk _ _

private theorem solution_eq_of_approximation {k β b F H}
    (ha : TransitionApproximation k β b F H) {p q : Fin 3 → S}
    (hH : NormalizedOnTriples p q H) (G : S ≃ₜ S)
    (hG : NormalizedOnTriples p q G) (hEq : SphereWeakBeltrami univ β G) : G = H := by
  have hEq' : SphereWeakBeltrami univ (restrictCoefficient β univ) G := by
    rwa [restrictCoefficient_univ]
  have hhol := sphere_conformal_transition ha hEq'
  have himage : H '' (univ : Set S) = univ := by
    rw [image_univ, H.surjective.range_eq]
  rw [himage] at hhol
  have heq : (⇑(H.symm.trans G) : S → S) = id :=
    holomorphic_homeomorph_eq_id (H.symm.trans G) hhol q hH.2.1 (fun i => by
      change G (H.symm (q i)) = q i
      rw [← hH.2.2 i, H.symm_apply_apply, hG.2.2 i, hH.2.2 i])
  ext x
  simpa using congrFun heq (H x)

theorem normalized_beltrami : normalized_beltrami_type := by
  intro k p q β hk hp hq hb
  obtain ⟨_, _, _, _, hs⟩ := weak_normalized_solution k hk p q hp hq
  obtain ⟨b, F, H, ha, hsm, _, hInv, hH, hO, hEq, _, _, _, _⟩ := hs β hb
  refine ⟨H, ⟨hH, hO, hEq⟩, ?_⟩
  intro G hG
  exact solution_eq_of_approximation
    ⟨hk, ha, fun j => ⟨(hsm j).2.2.1, (hsm j).2.2.2.1⟩, hInv⟩ hH G hG.1 hG.2.2

private theorem solution_approximation {k : ℝ} {p q : Fin 3 → S} {β : SphereCoefficient univ}
    {H : S ≃ₜ S} (hk : k < 1) (hb : ∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k)
    (hH : NormalizedBeltramiSolution p q β H) :
    ∃ b F, TransitionApproximation k β b F H := by
  obtain ⟨_, _, _, _, hs⟩ := weak_normalized_solution k hk p q hH.1.1 hH.1.2.1
  obtain ⟨b, F, L, ha, hsm, _, hInv, hL, _, _, _, _, _, _⟩ := hs β hb
  have hApprox : TransitionApproximation k β b F L :=
    ⟨hk, ha, fun j => ⟨(hsm j).2.2.1, (hsm j).2.2.2.1⟩, hInv⟩
  have heq := solution_eq_of_approximation hApprox hL H hH.1 hH.2.2
  exact ⟨b, F, heq.symm ▸ hApprox⟩

theorem normalized_beltrami_sphere_transition : normalized_beltrami_sphere_transition_type := by
  intro k p q β H hk hb hH U g hg
  obtain ⟨b, F, ha⟩ := solution_approximation hk hb hH
  exact sphere_conformal_transition ha hg

theorem normalized_beltrami_plane_transition : normalized_beltrami_plane_transition_type := by
  intro k p q β H hk hb hH U g hc hg
  obtain ⟨b, F, ha⟩ := solution_approximation hk hb hH
  exact plane_conformal_transition ha hc hg

private def solutionEnergyBound (k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + k) / (1 - k) + 1) * sphericalArea univ

private theorem solution_bounds (k : ℝ) (hk : k < 1) (p q : Fin 3 → S)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∀ (β : SphereCoefficient univ) (H : S ≃ₜ S), (∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) →
        NormalizedBeltramiSolution p q β H →
        (∃ e ≤ solutionEnergyBound k, HasSphereDirichletEnergy H e) ∧
        HasLogarithmicOscillation R M H ∧ HasLogarithmicOscillation R M H.symm := by
  obtain ⟨R, M, hR, hM, hs⟩ := weak_normalized_solution k hk p q hp hq
  refine ⟨R, M, hR, hM, ?_⟩
  intro β H hb hH
  obtain ⟨b, F, L, ha, hsm, _, hInv, hL, _, _, hE, _, hosc, hoscInv⟩ := hs β hb
  have hApprox : TransitionApproximation k β b F L :=
    ⟨hk, ha, fun j => ⟨(hsm j).2.2.1, (hsm j).2.2.2.1⟩, hInv⟩
  obtain rfl := solution_eq_of_approximation hApprox hL H hH.1 hH.2.2
  exact ⟨hE, hosc, hoscInv⟩

private theorem uniformSphereLimit_subseq {H : ℕ → S → S} {L : S → S}
    (h : UniformSphereLimit H L) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    UniformSphereLimit (fun n => H (σ n)) L :=
  fun ε hε => (hσ.tendsto_atTop.eventually (h ε hε))

private theorem uniformSphereLimit_unique {H : ℕ → S → S} {F G : S → S}
    (hF : UniformSphereLimit H F) (hG : UniformSphereLimit H G) : F = G := by
  obtain ⟨m, ht, hm, _⟩ := sphericalMetric
  letI : MetricSpace S := m
  funext x
  have toLimit (L : S → S) (h : UniformSphereLimit H L) :
      Tendsto (fun n => H n x) atTop (𝓝 (L x)) := by
    have hmetric : Tendsto (fun n => H n x) atTop
        (@nhds S m.toUniformSpace.toTopologicalSpace (L x)) := by
      apply Metric.tendsto_atTop.2
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
      exact ⟨N, fun n hn => by rw [hm]; exact hN n hn x⟩
    rwa [ht] at hmetric
  exact tendsto_nhds_unique (toLimit F hF) (toLimit G hG)

theorem normalized_beltrami_compactness : normalized_beltrami_compactness_type := by
  intro k p q β H hk hb hH
  obtain ⟨R, M, hR, hM, hs⟩ := solution_bounds k hk p q (hH 0).1.1 (hH 0).1.2.1
  have hosc n := (hs (β n) (H n) (hb n) (hH n)).2
  obtain ⟨σ, L, hσ, _, hL, hLi, _, _⟩ :=
    (compactnessFromLogarithmicOscillation p q H R M hR hM (fun n => (hH n).1) hosc).2.2
  refine ⟨⟨σ, L, hσ, hL, hLi⟩, ?_, ?_⟩
  · intro F hF
    exact ⟨L, uniformSphereLimit_unique hL (uniformSphereLimit_subseq hF hσ)⟩
  · intro G hG
    exact ⟨L.symm, uniformSphereLimit_unique hLi (uniformSphereLimit_subseq hG hσ)⟩

private theorem uniformSphereLimit_of_subseq {F : ℕ → S → S} {L : S → S}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      UniformSphereLimit (fun n => F (σ (τ n))) L) : UniformSphereLimit F L := by
  intro ε hε
  by_contra hf
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hf)
  obtain ⟨τ, _, hlim⟩ := h σ hσ
  obtain ⟨n, hn⟩ := (hlim ε hε).exists
  exact hbad (τ n) hn

theorem normalized_beltrami_continuity : normalized_beltrami_continuity_type := by
  intro k p q β β₀ H hk hb hβ hH
  have hp := (hH 0).1.1
  have hq := (hH 0).1.2.1
  have hb₀ : ∀ᵐ x ∂sphericalArea, ‖β₀ x‖ ≤ k := by
    obtain ⟨σ, _, hσ⟩ := hβ.exists_seq_tendsto_ae
    filter_upwards [ae_all_iff.2 hb, hσ] with x hx hlim
    exact le_of_tendsto' hlim.norm (fun n => hx (σ n))
  obtain ⟨L, hL, huniq⟩ := normalized_beltrami k p q β₀ hk hp hq hb₀
  obtain ⟨R, M, hR, hM, hs⟩ := solution_bounds k hk p q hp hq
  choose E hE hEnergy using fun n => (hs (β n) (H n) (hb n) (hH n)).1
  have hosc n := (hs (β n) (H n) (hb n) (hH n)).2
  letI : IsFiniteMeasure sphericalArea := finite_sphericalArea
  have hfinite : solutionEnergyBound k < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hsub (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        UniformSphereLimit (fun n => H (σ (τ n))) L ∧
        UniformSphereLimit (fun n => (H (σ (τ n))).symm) L.symm := by
    obtain ⟨τ, A, hτ, hNA, hA, hAi, _, _⟩ :=
      (compactnessFromLogarithmicOscillation p q (H ∘ σ) R M hR hM
        (fun n => (hH (σ n)).1) (fun n => hosc (σ n))).2.2
    have hβsub := hβ.comp (hσ.comp hτ).tendsto_atTop
    obtain ⟨hEq, _⟩ := QcPass.sphere_weak_limit
      (fun n => H (σ (τ n))) A (fun n => E (σ (τ n))) (solutionEnergyBound k)
      (fun n => β (σ (τ n))) β₀ k hfinite (fun n => hEnergy (σ (τ n)))
      (fun n => hE (σ (τ n))) hA hk (fun n => hb (σ (τ n))) hβsub
      (fun n => (hH (σ (τ n))).2.2)
    have hOri := orientationPreserving_of_uniformLimit atTop (fun n => H (σ (τ n))) A
      (Eventually.of_forall fun n => (hH (σ (τ n))).2.1) hA
    have heq := huniq A ⟨hNA, hOri, hEq⟩
    exact ⟨τ, hτ, heq ▸ hA, heq ▸ hAi⟩
  refine ⟨L, hL, uniformSphereLimit_of_subseq ?_, uniformSphereLimit_of_subseq ?_⟩
  · intro σ hσ
    obtain ⟨τ, hτ, hA, _⟩ := hsub σ hσ
    exact ⟨τ, hτ, hA⟩
  · intro σ hσ
    obtain ⟨τ, hτ, _, hAi⟩ := hsub σ hσ
    exact ⟨τ, hτ, hAi⟩

end YeChenII
