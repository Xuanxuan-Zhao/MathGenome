import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Beltrami
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Transition
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter MeasureTheory Set D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.Beltrami
open private chartHomeomorph gradient_hasWeakDbar from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Transition
open private chart_map_continuous from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass
open private chart_source_fixed inverse_fixesSphereMarks from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalizedCompactness
open private spherical_area_lt_top sphere_smooth_gradients orientation_of_uniform_limit from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakIntegration
open private ae_classical_beltrami from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothEnergy

private theorem fixes_marks_of_solution {b : SphereBeltramiCoefficient} {H : Sphere ≃ₜ Sphere}
    (h : IsNormalizedBeltramiSolution b H) : FixesSphereMarks H :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.1⟩

private theorem diagonal_domain (H : Sphere ≃ₜ Sphere) (h : FixesSphereMarks H)
    (c : SphereChart) : chartMapDomain H c c = univ := by
  ext z
  have hz : z ∈ (sphereChart c).target := by cases c <;> exact mem_univ _
  exact iff_of_true ⟨hz, chart_source_fixed H h c z⟩ (mem_univ _)

private theorem mark_nonzero : normalizationMark ≠ 0 := by
  change (↑(2 * Real.pi) : ℂ) * Complex.I ≠ 0
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero

private theorem sphere_identity_of_diagonal_holomorphic (H : Sphere ≃ₜ Sphere)
    (h : FixesSphereMarks H)
    (hh : ∀ c : SphereChart, D12Complex.HolomorphicOn univ (chartMap H c c)) :
    H = Homeomorph.refl Sphere := by
  let f := chartMap H .finite .finite
  let g := chartMap H .reciprocal .reciprocal
  have hf : Differentiable ℂ f := fun z => (hh .finite).2 z (mem_univ _)
  have hg : Differentiable ℂ g := fun z => (hh .reciprocal).2 z (mem_univ _)
  have hfinite (z : ℂ) : H (sphereFinite z) = sphereFinite (f z) := by
    have hz : z ∈ chartMapDomain H .finite .finite := by rw [diagonal_domain H h]; trivial
    exact ((sphereChart .finite).left_inv hz.2).symm
  have hf0 : f 0 = 0 := by
    change finiteCoordinate (H (sphereFinite 0)) = 0
    rw [h.1, finiteCoordinate_sphereFinite]
  have hfa : f normalizationMark = normalizationMark := by
    change finiteCoordinate (H (sphereFinite normalizationMark)) = normalizationMark
    rw [h.2.1, finiteCoordinate_sphereFinite]
  have hg0 : g 0 = 0 := by
    change infinityCoordinate (H (infinityParametrization 0)) = 0
    rw [infinityParametrization_zero, h.2.2, infinityCoordinate_sphereInfty]
  have hgrel {z : ℂ} (hz : z ≠ 0) : g z = (f z⁻¹)⁻¹ := by
    change infinityCoordinate (H (infinityParametrization z)) = _
    rw [infinityParametrization_ne_zero _ hz, hfinite, infinityCoordinate_sphereFinite]
  have hginj : InjOn g univ := by
    rw [← diagonal_domain H h .reciprocal]
    exact (chartHomeomorph H .reciprocal .reciprocal).injOn
  have hdg : deriv g 0 ≠ 0 :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      univ g ⟨univ_nonempty, isOpen_univ, isPreconnected_univ⟩ (hh .reciprocal) hginj 0 (mem_univ _)
  have hdiv : Tendsto (fun z : ℂ => g z / z) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
    have heq : slope g 0 = fun z => g z / z := by
      funext z
      rw [slope_def_field, hg0, sub_zero, sub_zero]
    exact heq ▸ (hg 0).hasDerivAt.tendsto_slope
  have hinv : Tendsto (fun z : ℂ => (g z⁻¹ / z⁻¹)⁻¹)
      (Bornology.cobounded ℂ) (𝓝 (deriv g 0)⁻¹) :=
    (hdiv.inv₀ hdg).comp tendsto_inv₀_cobounded'
  have hds : Differentiable ℂ (dslope f 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (s := univ) univ_mem).mpr hf.differentiableOn
  have hlimit : Tendsto (dslope f 0) (cocompact ℂ) (𝓝 (deriv g 0)⁻¹) := by
    rw [← Metric.cobounded_eq_cocompact]
    apply hinv.congr'
    filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem (i := 0) trivial] with z hz
    have hz₀ : z ≠ 0 := fun he => hz (he ▸ Metric.mem_closedBall_self le_rfl)
    rw [hgrel (inv_ne_zero hz₀), inv_inv, dslope_of_ne f hz₀]
    simp [slope, hf0, div_eq_inv_mul, mul_comm]
  have hconst := hds.eq_const_of_tendsto_cocompact hlimit
  have hcoef : (deriv g 0)⁻¹ = 1 := by
    have ha := congrFun hconst normalizationMark
    simpa [dslope_of_ne f mark_nonzero, slope_def_field, hfa, hf0, mark_nonzero, eq_comm] using ha
  ext p
  induction p using OnePoint.rec with
  | infty => exact h.2.2
  | coe z =>
    change H (sphereFinite z) = sphereFinite z
    rw [hfinite]
    congr 1
    by_cases hz : z = 0
    · simpa [hz] using hf0
    · have hz' := congrFun hconst z
      rw [dslope_of_ne f hz, slope_def_module, sub_zero, hf0, sub_zero, smul_eq_mul,
        Function.const_apply, hcoef] at hz'
      calc
        f z = z * (z⁻¹ * f z) := by rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
        _ = z := by rw [hz', mul_one]

private theorem holomorphic_transition_diagonal {b : SphereBeltramiCoefficient}
    {G H : Sphere ≃ₜ Sphere} (hG : FixesSphereMarks G) (hH : IsNormalizedBeltramiSolution b H)
    (ht : ∀ (c d : SphereChart) (U : Set ℂ) (g : ℂ → ℂ),
      U ⊆ chartMapDomain G c d → ContinuousOn g U →
      SolvesBeltramiOn U g (beltramiInChart c b) →
      D12Complex.HolomorphicOn (chartMap G c d '' U) (g ∘ chartMap G.symm d c))
    (c : SphereChart) :
    D12Complex.HolomorphicOn univ (chartMap (G.symm.trans H) c c) := by
  let U := chartMapDomain G c c
  have hU : U = univ := diagonal_domain G hG c
  have hU' : chartMapDomain H c c = U := (diagonal_domain H (fixes_marks_of_solution hH) c).trans hU.symm
  have hg := hH.2.2.2.2 c c
  change SolvesBeltramiOn (chartMapDomain H c c) (chartMap H c c) (beltramiInChart c b) at hg
  rw [hU'] at hg
  have hcont : ContinuousOn (chartMap H c c) U := by
    rw [← hU']
    exact chart_map_continuous H.continuous c c
  have hhol := ht c c U (chartMap H c c) Subset.rfl hcont hg
  have hpre (z : ℂ) : z ∈ chartMapDomain G.symm c c := by
    rw [diagonal_domain G.symm (inverse_fixesSphereMarks hG)]
    exact mem_univ _
  have him : chartMap G c c '' U = univ := by
    apply eq_univ_of_forall
    intro z
    exact ⟨chartMap G.symm c c z, (chartHomeomorph G c c).map_target (hpre z),
      (chartHomeomorph G c c).right_inv (hpre z)⟩
  have heq : chartMap H c c ∘ chartMap G.symm c c = chartMap (G.symm.trans H) c c := by
    funext z
    change (sphereChart c) (H ((sphereChart c).symm ((sphereChart c)
      (G.symm ((sphereChart c).symm z))))) = _
    rw [(sphereChart c).left_inv (hpre z).2]
    rfl
  rwa [him, heq] at hhol

theorem normalized_beltrami : normalized_beltrami_type := by
  intro b k hb hk hlt
  obtain ⟨G, hG, ht⟩ := normalized_beltrami_transition b k hb hk hlt
  refine ⟨G, hG, fun H hH => ?_⟩
  have hg := fixes_marks_of_solution hG
  have hh := fixes_marks_of_solution hH
  have hgs := inverse_fixesSphereMarks hg
  have htfix : FixesSphereMarks (G.symm.trans H) :=
    ⟨by simp only [Homeomorph.trans_apply, hgs.1, hh.1],
     by simp only [Homeomorph.trans_apply, hgs.2.1, hh.2.1],
     by simp only [Homeomorph.trans_apply, hgs.2.2, hh.2.2]⟩
  have hid := sphere_identity_of_diagonal_holomorphic _ htfix
    (holomorphic_transition_diagonal hg hH ht)
  ext p
  simpa using DFunLike.congr_fun hid (G p)


theorem normalized_beltrami_zero : normalized_beltrami_zero_type := by
  have hb : BeltramiBound (fun _ => 0) 0 := Eventually.of_forall fun _ => by simp
  obtain ⟨H, hH, _⟩ := normalized_beltrami (fun _ => 0) 0 aemeasurable_const hb zero_lt_one
  have hfix := fixes_marks_of_solution hH
  have hid := sphere_identity_of_diagonal_holomorphic H hfix fun c => by
    let U := chartMapDomain H c c
    have hU : U = univ := diagonal_domain H hfix c
    have hhol : D12Complex.HolomorphicOn U (chartMap H c c) := by
      apply Weyl.holomorphic_of_continuous (chart_map_continuous H.continuous c c)
      obtain ⟨dx, dy, hgrad, heq⟩ := hH.2.2.2.2 c c
      have hcoef (z : ℂ) : beltramiInChart c (fun _ => 0) z = 0 := by
        cases c <;> simp [beltramiInChart, Specs.YeChenExp.WeakData.beltramiInChart,
          Specs.YeChenExp.Field.pullback]
      have hz : (fun z => wirtingerBar (dx z) (dy z)) =ᵐ[planeArea.restrict U] (0 : ℂ → ℂ) := by
        filter_upwards [heq] with z hz
        simpa [hcoef] using hz
      obtain ⟨ho, hf, _, hw⟩ := gradient_hasWeakDbar hgrad
      refine ⟨ho, hf, locallyIntegrableOn_const _, fun φ hφ => ?_⟩
      exact (integral_congr_ae (hz.mono fun z h => congrArg (· * φ z) h.symm)).trans (hw φ hφ)
    rwa [← hU]
  unfold normalized_beltrami_zero_type
  exact hid ▸ hH

private def approximationRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem approximationRadius_pos (n : ℕ) : 0 < approximationRadius n := by
  unfold approximationRadius
  positivity

private theorem approximationRadius_tendsto : Tendsto approximationRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem measure_limit_of_approximations {b : SphereBeltramiCoefficient}
    {β a : ℕ → SphereBeltramiCoefficient}
    (hβ : TendstoInMeasure sphericalArea (fun n p => β n (finiteCoordinate p)) atTop
      (fun p => b (finiteCoordinate p)))
    (ha : ∀ n, sphericalArea
      {p | approximationRadius n ≤ dist (a n (finiteCoordinate p)) (β n (finiteCoordinate p))} ≤
        ENNReal.ofReal (approximationRadius n)) :
    TendstoInMeasure sphericalArea (fun n p => a n (finiteCoordinate p)) atTop
      (fun p => b (finiteCoordinate p)) := by
  rw [tendstoInMeasure_iff_dist] at hβ ⊢
  intro ε hε
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hlim := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp approximationRadius_tendsto).add
    (hβ r hr)
  have hlim' : Tendsto (fun n => ENNReal.ofReal (approximationRadius n) +
      sphericalArea {p | r ≤ dist (β n (finiteCoordinate p)) (b (finiteCoordinate p))}) atTop (𝓝 0) :=
    by simpa using hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [approximationRadius_tendsto.eventually_lt_const hr] with n hn
  let A := {p : Sphere | approximationRadius n ≤
    dist (a n (finiteCoordinate p)) (β n (finiteCoordinate p))}
  let B := {p : Sphere | r ≤ dist (β n (finiteCoordinate p)) (b (finiteCoordinate p))}
  have hsub : {p | ε ≤ dist (a n (finiteCoordinate p)) (b (finiteCoordinate p))} ⊆ A ∪ B := by
    intro p hp
    by_contra h
    have hA : dist (a n (finiteCoordinate p)) (β n (finiteCoordinate p)) < approximationRadius n :=
      lt_of_not_ge (fun hA => h (Or.inl hA))
    have hB : dist (β n (finiteCoordinate p)) (b (finiteCoordinate p)) < r :=
      lt_of_not_ge (fun hB => h (Or.inr hB))
    have ht := dist_triangle (a n (finiteCoordinate p)) (β n (finiteCoordinate p))
      (b (finiteCoordinate p))
    change ε ≤ _ at hp
    dsimp [r] at hn hB
    linarith
  exact (measure_mono hsub).trans ((measure_union_le A B).trans (add_le_add_left (ha n) _))

private theorem normalized_solution_subsequence {β : ℕ → SphereBeltramiCoefficient}
    {b : SphereBeltramiCoefficient} {k : ℝ} {H : ℕ → Sphere ≃ₜ Sphere} {G : Sphere ≃ₜ Sphere}
    (hβ : ∀ n, IsMeasurableBeltrami (β n)) (hb : IsMeasurableBeltrami b)
    (hβk : ∀ n, BeltramiBound (β n) k) (hbk : BeltramiBound b k) (hk : k < 1)
    (hH : ∀ n, IsNormalizedBeltramiSolution (β n) (H n))
    (hG : IsNormalizedBeltramiSolution b G)
    (hm : TendstoInMeasure sphericalArea (fun n p => β n (finiteCoordinate p)) atTop
      (fun p => b (finiteCoordinate p))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformlyChordal (fun n => H (s n)) G ∧
      TendstoUniformlyChordal (fun n => (H (s n)).symm) G.symm := by
  let E := ENNReal.ofReal (((1 + k) / (1 - k)) + 1) * sphericalArea univ
  have hE : E < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top spherical_area_lt_top
  have approximate (n : ℕ) :
      ∃ a : SphereBeltramiCoefficient, ∃ J : Sphere ≃ₜ Sphere,
        IsMeasurableBeltrami a ∧ BeltramiBound a k ∧ IsSmoothSphereDiffeomorphism J ∧
        IsNormalizedBeltramiSolution a J ∧
        (smoothSphericalDirichletEnergy J ≤ E ∧ smoothSphericalDirichletEnergy J.symm ≤ E) ∧
        sphericalArea {p | approximationRadius n ≤
          dist (a (finiteCoordinate p)) (β n (finiteCoordinate p))} ≤
            ENNReal.ofReal (approximationRadius n) ∧
        (∀ p, chordal (J p) (H n p) < approximationRadius n) ∧
        (∀ p, chordal (J.symm p) ((H n).symm p) < approximationRadius n) := by
    obtain ⟨a, J, L, R, M, ha, hJ, hL, hlim, hlimInv, hR, hM, hmod, hmodL, hmodInv, hEJ, _⟩ :=
      weak_integration (β n) k (hβ n) (hβk n) hk
    obtain ⟨K, hK, huniq⟩ := normalized_beltrami (β n) k (hβ n) (hβk n) hk
    have hLH : L = H n := (huniq L hL).trans (huniq (H n) (hH n)).symm
    subst L
    have hr := approximationRadius_pos n
    have hmeasure := tendstoInMeasure_iff_dist.mp ha.2.2 _ hr
    have hsmall := hmeasure.eventually_lt_const (ENNReal.ofReal_pos.mpr hr)
    obtain ⟨m, hm', hclose, hcloseInv⟩ := (hsmall.and ((hlim _ hr).and (hlimInv _ hr))).exists
    exact ⟨a m, J m, (ha.1 m).1.continuous.aemeasurable,
      Eventually.of_forall (ha.1 m).2.2, (hJ m).1, (hJ m).2,
      hEJ m, hm'.le, hclose, hcloseInv⟩
  choose a J ha hak hJ hSol hJE hmeas hclose hcloseInv using approximate
  obtain ⟨R, M, _, _, hcompact⟩ := normalized_spherical_compactness E.toNNReal
  obtain ⟨_, s, L, hs, hfix, hlim, hlimInv, _, _⟩ :=
    hcompact J (fun n => fixes_marks_of_solution (hSol n)) hJ
      (by simpa [hE.ne] using hJE)
  have hEq : SolvesSphereBeltrami L b := by
    refine weak_sphere_beltrami_limit (l := atTop) (H := fun n => J (s n))
      (dx := fun n c d z => fderiv ℝ (chartMap (J (s n)) c d) z 1)
      (dy := fun n c d z => fderiv ℝ (chartMap (J (s n)) c d) z Complex.I)
      (E := E) (k := k) L.continuous hlim hE ?_ hk (fun n => ha (s n)) hb
      (fun n => hak (s n)) hbk ((measure_limit_of_approximations hm hmeas).comp hs.tendsto_atTop)
    exact Eventually.of_forall fun n => ⟨(J (s n)).continuous,
      sphere_smooth_gradients (hJ (s n)).1, (hJE (s n)).1,
      fun c d => ae_classical_beltrami (hJ (s n)) ((hSol (s n)).2.2.2.2) c d⟩
  have hOr : OrientationPreserving L := orientation_of_uniform_limit (fun n => (hSol (s n)).1) hlim
  have hL : IsNormalizedBeltramiSolution b L := ⟨hOr, hfix.2.2, hfix.1, hfix.2.1, hEq⟩
  obtain ⟨K, _, huniq⟩ := normalized_beltrami b k hb hbk hk
  have hLG : L = G := (huniq L hL).trans (huniq G hG).symm
  subst L
  obtain ⟨m, htop, hd, _, _⟩ := chordal_metric
  let : MetricSpace Sphere := m.replaceTopology htop.symm
  have hdist (x y : Sphere) : dist x y = chordal x y := hd x y
  have transfer (F P : ℕ → Sphere → Sphere) (g : Sphere → Sphere)
      (hFP : ∀ n p, chordal (F n p) (P n p) < approximationRadius (s n))
      (hPg : TendstoUniformlyChordal P g) : TendstoUniformlyChordal F g := by
    intro ε hε
    have hr := half_pos hε
    filter_upwards [(approximationRadius_tendsto.comp hs.tendsto_atTop).eventually_lt_const hr,
      hPg _ hr] with n hn hnear p
    have htri := dist_triangle (F n p) (P n p) (g p)
    simp only [hdist] at htri
    have he := hFP n p
    have he' : chordal (P n p) (g p) < ε / 2 := hnear p
    change approximationRadius (s n) < ε / 2 at hn
    change chordal (F n p) (g p) < ε
    linarith
  refine ⟨s, hs, transfer _ _ _ ?_ hlim, transfer _ _ _ ?_ hlimInv⟩
  · intro n p
    rw [← hdist, dist_comm, hdist]
    exact hclose (s n) p
  · intro n p
    rw [← hdist, dist_comm, hdist]
    exact hcloseInv (s n) p

theorem normalized_beltrami_continuity : normalized_beltrami_continuity_type := by
  intro β b k H G hβ hb hβk hbk hk hH hG hm
  have subseq (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
      ∃ t : ℕ → ℕ,
        TendstoUniformlyChordal (fun n => H (s (t n))) G ∧
        TendstoUniformlyChordal (fun n => (H (s (t n))).symm) G.symm := by
    obtain ⟨t, _, ht, ht'⟩ := normalized_solution_subsequence (fun n => hβ (s n)) hb
      (fun n => hβk (s n)) hbk hk (fun n => hH (s n)) hG (hm.comp hs)
    exact ⟨t, ht, ht'⟩
  have converges (F : ℕ → Sphere → Sphere) (g : Sphere → Sphere)
      (h : ∀ (s : ℕ → ℕ), Tendsto s atTop atTop →
        ∃ t : ℕ → ℕ, TendstoUniformlyChordal (fun n => F (s (t n))) g) :
      TendstoUniformlyChordal F g := by
    intro ε hε
    by_contra he
    obtain ⟨s, hs, hbad⟩ := subseq_forall_of_frequently
      (l := atTop) (p := fun n => ¬ ∀ p, chordal (F n p) (g p) < ε)
      tendsto_id (not_eventually.mp he)
    obtain ⟨t, ht⟩ := h s hs
    obtain ⟨n, hn⟩ := (ht ε hε).exists
    exact hbad (t n) hn
  exact ⟨converges _ _ fun s hs => (subseq s hs).imp fun _ ht => ht.1,
    converges _ _ fun s hs => (subseq s hs).imp fun _ ht => ht.2⟩

end YeChenExp
