import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RemovalSemilinear
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticHolder
import MathGenome.Internal.LinearPDE.P201.Elliptic.LocalW2p
import MathGenome.Internal.FourierSobolev.P102.Sobolev.LipschitzExtension
import MathGenome.Internal.FourierSobolev.P102.Sobolev.SubcriticalWhole
import MathGenome.Internal.FourierSobolev.P102.Sobolev.MorreyWhole
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

noncomputable section
open Metric Set Filter MeasureTheory P201Specs P201Specs.Elliptic
open P201Specs.Elliptic.LocalW2p
open scoped Topology ContDiff ENNReal NNReal
namespace IndexGeometry.GEO12.RemovalSemilinear
open EllipticHolder Support.EllipticHolder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Domain 2} {c : Space 2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {u f : Space 2 → ℝ}

theorem derivativeSobolev (v : W ℝ Ω 2 p) (hv : RepresentsOn u v) (j : Fin 2) :
    ∃ t : W ℝ Ω 1 p, distributionDerivative {j} (regularDistribution Ω u) =
      regularDistribution Ω (P102.U4.sobolevUnderlying t) := by
  let a : P102.U4.SobolevIndex 2 2 := ⟨{j}, by simp⟩
  have hm : P102.U4.sobolevDerivative v a ∈
      Set.range (@P102.U4.sobolevUnderlying 2 ℝ _ Ω 1 p _) := by
    rw [P102.U4.sobolev_range]
    intro β hβ
    let b : P102.U4.SobolevIndex 2 2 := ⟨β + {j}, by simp; omega⟩
    refine ⟨P102.U4.sobolevDerivative v b, ?_⟩
    exact (congrArg (distributionDerivative β) (hv.2.2 a).symm).trans
      ((P102.U4.derivative_add 2 ℝ Ω β {j} (regularDistribution Ω u)).symm.trans (hv.2.2 b))
  obtain ⟨t,ht⟩ := hm
  exact ⟨t, by rw [ht]; exact hv.2.2 a⟩

open P102.Sobolev.Extension

theorem localizedDerivative {q : ℝ} (hq : 1 < q)
    (hu : LocallyMemLp Ω (.ofReal q) u) (hf : LocallyMemLp Ω (.ofReal q) f)
    (he : -distributionLaplacian (regularDistribution Ω u) = regularDistribution Ω f)
    (j : Fin 2) (g : Space 2 → ℝ) (hg : LocallyIntegrableOn g Ω)
    (hd : distributionDerivative {j} (regularDistribution Ω u) = regularDistribution Ω g)
    {V : Domain 2} (hV : RelativelyCompactIn V Ω) :
    letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    ∃ t : W ℝ (⊤ : Domain 2) 1 (.ofReal q),
      (P102.U4.sobolevUnderlying t : Space 2 → ℝ) =ᵐ[domainMeasure V] g := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨U,hU,hVU⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hV.1 hV.2
  obtain ⟨v,hv⟩ := P201.Elliptic.LocalW2p.localRegularity 2 (by decide) q hq Ω u f hu hf he U hU
  obtain ⟨t,ht⟩ := derivativeSobolev v hv j
  have hUΩ : U ≤ Ω := subset_closure.trans hU.2
  have hu' := P102.U4.DifferenceQuotient.LocallyMemLp.locallyIntegrableOn hu
    (show 1 ≤ ENNReal.ofReal q from Fact.out)
  have hr := P102.U4.DifferenceQuotient.weak_derivative_restrict hUΩ hu' hg hd
  have ha := (P102.U4.regular_injectivity 2 ℝ U _ _
    (P102.U4.domainLp_locallyIntegrable U _ (P102.U4.sobolevUnderlying t))
    (hg.mono_set hUΩ)).mp (ht.symm.trans hr)
  obtain ⟨χ, _, S, hS, _, hχ⟩ := P102.U4.cutoff 2 U ⟨_,hV.1⟩ hVU
  let a : P102.U4.WholeTests 2 ℝ :=
    ⟨χ,χ.contDiff,χ.hasCompactSupport,subset_univ _⟩
  have hs : tsupport a ∩ ((⊤ : Domain 2) : Set _) ⊆ U :=
    inter_subset_left.trans χ.tsupport_subset
  refine ⟨relativeCutoffSobolev U ⊤ _ a hs t, ?_⟩
  have hb := relativeCutoffSobolev_underlying_ae U ⊤ _ a hs t
  have hvu : (V : Set (Space 2)) ⊆ (U : Set (Space 2)) := fun _ hx => hVU (subset_closure hx)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hvu ha,
    ae_restrict_of_ae_restrict_of_subset (show (V : Set (Space 2)) ⊆ ((⊤ : Domain 2) : Set (Space 2)) from
      subset_univ _) hb, self_mem_ae_restrict V.isOpen.measurableSet] with x h1 h2 hx
  rw [h2, h1, show a x = 1 from hχ x (hS (subset_closure hx)), one_mul]

theorem subcriticalGain {q : ℝ} (hq : 1 < q) (hq' : q < 2)
    (hu : LocallyMemLp Ω (.ofReal q) u) (hf : LocallyMemLp Ω (.ofReal q) f)
    (he : -distributionLaplacian (regularDistribution Ω u) = regularDistribution Ω f)
    (j : Fin 2) (g : Space 2 → ℝ) (hg : LocallyIntegrableOn g Ω)
    (hd : distributionDerivative {j} (regularDistribution Ω u) = regularDistribution Ω g) :
    LocallyMemLp Ω (.ofReal (2*q/(2-q))) g := by
  intro V hV
  let s := q.toNNReal
  have sq : (s : ℝ) = q := Real.coe_toNNReal _ (by linarith)
  have hs : 1 ≤ s := by rw [← NNReal.coe_le_coe, sq, NNReal.coe_one]; exact hq.le
  have hs' : s < (2 : ℕ) := by rw [← NNReal.coe_lt_coe, sq]; simpa
  let _ : Fact (1 ≤ (s : ℝ≥0∞)) := ⟨by exact_mod_cast hs⟩
  obtain ⟨t,ht⟩ := localizedDerivative hq hu hf he j g hg hd hV
  obtain ⟨C,hC⟩ := P102.Sobolev.subcriticalWhole 2 (by decide) s hs hs'
  have e : ENNReal.ofReal (2*q/(2-q)) = ↑(P102.Sobolev.criticalExponent 2 s) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    unfold P102.Sobolev.criticalExponent
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hs'.le,sq]; norm_num
  rw [e]
  exact ((hC ℝ t).2.1.restrict (V : Set (Space 2))).ae_eq ht

theorem morreyGain (hu : LocallyMemLp Ω (.ofReal 3) u) (hf : LocallyMemLp Ω (.ofReal 3) f)
    (he : -distributionLaplacian (regularDistribution Ω u) = regularDistribution Ω f)
    (j : Fin 2) (g : Space 2 → ℝ) (hg : LocallyIntegrableOn g Ω)
    (hd : distributionDerivative {j} (regularDistribution Ω u) = regularDistribution Ω g)
    {V : Domain 2} (hV : RelativelyCompactIn V Ω) :
    ∃ G : Space 2 → ℝ, Continuous G ∧ g =ᵐ[domainMeasure V] G ∧
      ∃ L : ℝ, ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖ ^ (1 - 2 / (3:ℝ)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨by norm_num⟩
  obtain ⟨t,ht⟩ := localizedDerivative (by norm_num : (1:ℝ) < 3) hu hf he j g hg hd hV
  obtain ⟨C,_,hC⟩ := P102.Sobolev.MorreyWhole.finite ℝ 2 (by decide) (.ofReal 3)
    (by norm_num) ENNReal.ofReal_ne_top
  obtain ⟨G,hG,hrep,hb,_⟩ := hC t
  refine ⟨G,hG,ht.symm.trans (ae_restrict_of_ae hrep),C * P102.Sobolev.MorreyWhole.gradientNorm t,?_⟩
  norm_num at hb ⊢
  exact hb

theorem iterateGain (P : ℝ → Prop)
    (lower : ∀ a b, 1 < a → a ≤ b → P b → P a)
    (gain : ∀ a, 1 < a → a < 2 → P a → P (a / (2-a)))
    {q : ℝ} (hq : 1 < q) (h : P q) : P 3 := by
  have step (n : ℕ) : P 3 ∨ ∃ a : ℝ, 1 + (n:ℝ) * (q-1) ≤ a ∧ q ≤ a ∧ P a := by
    induction n with
    | zero => exact Or.inr ⟨q,by simp; linarith,le_rfl,h⟩
    | succ n ih =>
      rcases ih with hh | ⟨a,han,ha,hp⟩
      · exact Or.inl hh
      by_cases he : 3/2 ≤ a
      · left
        convert gain (3/2) (by norm_num) (by norm_num)
          (lower _ _ (by norm_num) he hp) using 1
        norm_num
      have ht : a < 2 := by linarith
      have hl : a + (q-1) ≤ a/(2-a) := by
        rw [le_div_iff₀ (by linarith : 0 < 2-a)]
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2-a by linarith),sq_nonneg (a-1)]
      right
      refine ⟨_,?_,by linarith,gain a (by linarith) ht hp⟩
      push_cast
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2/(q-1))
  rw [div_lt_iff₀ (by linarith : 0 < q-1)] at hn
  rcases step n with h3 | ⟨a,ha,_,hp⟩
  · exact h3
  exact lower _ _ (by norm_num) (by linarith) hp

lemma opNorm_le_partials (u : Space 2 → ℝ) (x : Space 2) :
    ‖fderiv ℝ u x‖ ≤ ∑ j, ‖firstPartial u j x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have e : y = ∑ j, y j • coordinate 2 j := by
    simpa [coordinate,P102.U4.coordinateVector] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr y).symm
  conv_lhs => rw [e, map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y j) (norm_nonneg _)


variable {m : ℕ} {w F : Fin m → Space 2 → ℝ}

lemma quadraticLp {B q : ℝ}
    (hb : ∀ x ∈ Ω, x ≠ c → ‖f x‖ ≤ B * (∑ i, ‖fderiv ℝ (w i) x‖)^2)
    (hm : AEStronglyMeasurable f (domainMeasure Ω))
    (hp : ∀ i j, MemLp (firstPartial (w i) j) (.ofReal (2*q)) (domainMeasure Ω)) :
    MemLp f (.ofReal q) (domainMeasure Ω) := by
  have h := memLp_finsetSum Finset.univ fun i _ =>
    memLp_finsetSum Finset.univ fun j _ => (hp i j).norm
  have h2 := (h.norm_rpow_div (.ofReal 2)).const_mul B
  rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    show 2*q/2 = q by ring] at h2
  apply h2.of_le hm
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_restrict_of_ae (Measure.ae_ne volume c)] with x hx hn
  apply (hb x hx hn).trans
  simp only [norm_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2),Real.rpow_two,
    Real.norm_eq_abs,abs_pow,abs_abs]
  apply mul_le_mul (le_abs_self _) _ (sq_nonneg _) (abs_nonneg _)
  exact pow_le_pow_left₀ (by positivity)
    ((Finset.sum_le_sum fun i _ => opNorm_le_partials (w i) x).trans (le_abs_self _)) 2

theorem improve {B q : ℝ} (hq : 1 < q)
    (hu : ∀ i, ContinuousOn (w i) Ω)
    (hf : ∀ i, LocallyMemLp Ω (.ofReal q) (F i))
    (hb : ∀ i, ∀ x ∈ Ω, x ≠ c → ‖F i x‖ ≤ B * (∑ k, ‖fderiv ℝ (w k) x‖)^2)
    (he : ∀ i, -distributionLaplacian (regularDistribution Ω (w i)) = regularDistribution Ω (F i))
    (hg : ∀ i j, LocallyIntegrableOn (firstPartial (w i) j) Ω)
    (hd : ∀ i j, distributionDerivative {j} (regularDistribution Ω (w i)) =
      regularDistribution Ω (firstPartial (w i) j)) :
    ∀ i, LocallyMemLp Ω (.ofReal 3) (F i) := by
  refine iterateGain (fun a => ∀ i, LocallyMemLp Ω (.ofReal a) (F i)) ?_ ?_ hq hf
  · intro a b _ hab h i V hV
    let _ : IsFiniteMeasure (domainMeasure V) := isFiniteMeasure_restrict.mpr
      ((hV.1.isBounded.subset subset_closure).measure_lt_top.ne)
    exact (h i V hV).mono_exponent (ENNReal.ofReal_le_ofReal hab)
  intro a ha ha' h i V hV
  apply quadraticLp (Ω := V) (c := c) (B := B) (w := w)
    (fun x hx => hb i x (hV.2 (subset_closure hx))) (hf i V hV).aestronglyMeasurable
  intro k j
  rw [← mul_div_assoc]
  exact subcriticalGain ha ha' (fun _ hs =>
    P201.Elliptic.LocalW2p.memLp_on_interior hs (hu k) _) (h k) (he k)
    j _ (hg k j) (hd k j) V hV

lemma extendDerivative (hc : c ∈ Ω) (hu : ContinuousOn u Ω)
    (A : Space 2 → Space 2 →L[ℝ] ℝ) (hA : Continuous A)
    (hd : ∀ x ∈ Ω, x ≠ c → HasFDerivAt u (A x) x) :
    HasFDerivAt u (A c) c := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (Ω.isOpen.mem_nhds hc)
    (hA.continuousAt.preimage_mem_nhds (ball_mem_nhds (A c) hε)))
  filter_upwards [ball_mem_nhds (0 : Space 2) hr] with y hy
  by_cases hz : y = 0
  · simp [hz]
  let l : ℝ → Space 2 := fun t => c + t • y
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : l t ∈ ball c r := by
    simp only [l, mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa using hy)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (u ∘ l) (fun t => A (l t) y)
    zero_lt_one (hu.comp (by unfold l; fun_prop) (fun t ht => (hs (hl t ht)).1))
    (fun t ht => (hd _ (hs (hl t (Ioo_subset_Icc_self ht))).1
      (by simp [l,ht.1.ne',hz])).comp_hasDerivAt t
        (by simpa [l] using ((hasDerivAt_id' t).smul_const y).const_add c))
  simp [l] at he
  rw [← he]
  have h : ‖A (l t) - A c‖ < ε := by
    rw [← dist_eq_norm]
    exact (hs (hl t (Ioo_subset_Icc_self ht))).2
  exact ((A (l t) - A c).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))


theorem holderAtPuncture (hc : c ∈ Ω) (hu : ContinuousOn u Ω)
    (hs : ContDiffOn ℝ ∞ u ((Ω : Set (Space 2)) \ {c}))
    (G : Fin 2 → Space 2 → ℝ) (hg : ∀ j, Continuous (G j))
    (he : ∀ j, firstPartial u j =ᵐ[domainMeasure Ω] G j)
    (hb : ∀ j, ∃ L : ℝ, ∀ x y, ‖G j x - G j y‖ ≤ L * ‖x - y‖ ^ (1 - 2 / (3:ℝ))) :
    C1Holder (1 - 2/3) u Ω := by
  let V : Domain 2 := ⟨(Ω : Set (Space 2)) \ {c},Ω.isOpen.sdiff isClosed_singleton⟩
  have heq (j) : EqOn (firstPartial u j) (G j) (V : Set (Space 2)) :=
    Measure.eqOn_open_of_ae_eq (μ := volume)
      (ae_restrict_of_ae_restrict_of_subset (show V ≤ Ω from fun _ h => h.1) (he j))
      V.isOpen (partial_cont (Ω := V) (hs.of_le (by simp)) j) (hg j).continuousOn
  let A := fun x => ∑ j, G j x • (EuclideanSpace.proj j : Space 2 →L[ℝ] ℝ)
  have hA : Continuous A := continuous_finsetSum _ fun j _ => (hg j).smul continuous_const
  have ha (x : Space 2) (j : Fin 2) : A x (coordinate 2 j) = G j x := by
    fin_cases j <;> simp [A,coordinate,P102.U4.coordinateVector,
      EuclideanSpace.basisFun_apply,EuclideanSpace.proj, mul_comm]
  have hd (x) (hx : x ∈ Ω) (hn : x ≠ c) : HasFDerivAt u (A x) x := by
    have hxv : x ∈ V := ⟨hx,hn⟩
    have he' : fderiv ℝ u x = A x := by
      apply ContinuousLinearMap.ext
      intro y
      have e : y = ∑ j, y j • coordinate 2 j := by
        simpa [coordinate,P102.U4.coordinateVector] using
          ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr y).symm
      rw [e,map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,map_smul,ha,← heq j hxv]
      rfl
    rw [← he']
    exact ((hs.contDiffAt (V.isOpen.mem_nhds hxv)).differentiableAt (by simp)).hasFDerivAt
  have hall (x) (hx : x ∈ Ω) : HasFDerivAt u (A x) x := by
    by_cases h : x = c
    · subst x; exact extendDerivative hc hu A hA hd
    exact hd x hx h
  constructor
  · apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) Ω.isOpen).mpr
    exact ⟨fun x hx => (hall x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hA.continuousOn.congr fun x hx => (hall x hx).fderiv)⟩
  intro j
  obtain ⟨L,hL⟩ := hb j
  apply holderLoc_of_near
  intro x hx
  have h : EqOn (firstPartial u j) (G j) (Ω : Set (Space 2)) := by
    intro y hy
    rw [firstPartial,(hall y hy).fderiv,ha]
  refine ⟨(hg j).continuousAt.congr ((eventually_mem_set.mpr (Ω.isOpen.mem_nhds hx)).mono fun _ hy => (h hy).symm),
    _,Ω.isOpen.mem_nhds hx, |L|, abs_nonneg _, ?_⟩
  intro y hy z hz
  rw [h hy,h hz,dist_eq_norm,dist_eq_norm]
  exact (hL y z).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))


variable {r K γ : ℝ}

lemma radial (c : Space 2) (r : ℝ) {a : ℝ} (ha : -2 < a) :
    IntegrableOn (fun x => dist x c ^ a) (ball c r) := by
  have h := P201.Elliptic.HolderCancellation.radial_ball_integrable (E := Space 2)
    (r := r) (α := a+2) (by linarith)
  norm_num [Space] at h
  rw [← (measurePreserving_add_right volume c).integrableOn_comp_preimage
    (Homeomorph.addRight c).measurableEmbedding]
  simpa [Function.comp_def,dist_eq_norm,Set.preimage,Metric.ball,Space] using h

lemma measPunctured (h : ContinuousOn f (ball c r \ {c})) :
    AEStronglyMeasurable f (volume.restrict (ball c r)) := by
  have he : ball c r =ᵐ[volume] (ball c r \ {c}) := by
    filter_upwards [volume.ae_ne c] with x hx
    simp [hx]
  rw [Measure.restrict_congr_set he]
  exact h.aestronglyMeasurable ((isOpen_ball.sdiff isClosed_singleton).measurableSet)

lemma powerLp {a q : ℝ} (hq : 0 < q) (ha : -2 < a*q)
    (hm : ContinuousOn f (ball c r \ {c}))
    (h : ∀ x ∈ ball c r \ {c}, ‖f x‖ ≤ K * dist x c ^ a) :
    MemLp f (.ofReal q) (volume.restrict (ball c r)) := by
  have ht : MemLp (fun x => dist x c ^ a) (.ofReal q) (volume.restrict (ball c r)) := by
    apply (integrable_norm_rpow_iff (p := .ofReal q) (f := fun x => dist x c ^ a) (μ := volume.restrict (ball c r)) ((show Measurable (fun x => dist x c) by fun_prop).pow_const a).aestronglyMeasurable (by simp [hq]) ENNReal.ofReal_ne_top).mp
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg dist_nonneg _),
      ENNReal.toReal_ofReal hq.le, ← Real.rpow_mul dist_nonneg]
    exact radial c r ha
  apply (ht.const_mul K).of_le (measPunctured hm)
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne c)] with x hx hn
  exact (h x ⟨hx,hn⟩).trans (le_abs_self _)

lemma powerWeighted (hγ : 0 < γ)
    (hm : ContinuousOn f (ball c r \ {c}))
    (h : ∀ x ∈ ball c r \ {c}, ‖f x‖ ≤ K * dist x c ^ (γ-1)) :
    IntegrableOn (fun x => f x / dist x c) (ball c r) := by
  rw [IntegrableOn,← memLp_one_iff_integrable,← ENNReal.ofReal_one]
  apply powerLp (K := K) (a := γ-2) zero_lt_one (by linarith)
    (hm.div (by fun_prop) (fun x hx => dist_ne_zero.mpr hx.2))
  intro x hx
  rw [Pi.div_apply,norm_div,Real.norm_of_nonneg dist_nonneg,show γ-2 = γ-1-1 by ring,
    Real.rpow_sub_one (dist_ne_zero.mpr hx.2), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h x hx) dist_nonneg


def bump : ContDiffBump (0 : Space 2) := ⟨1/2,1,by norm_num,by norm_num⟩
def cut (c : Space 2) (n : ℕ) (x : Space 2) := 1 - bump ((n:ℝ) • (x-c))

lemma cutSmooth (c : Space 2) (n : ℕ) : ContDiff ℝ ∞ (cut c n) := by
  unfold cut
  exact contDiff_const.sub (bump.contDiff.comp (by fun_prop))

lemma cutBound (c : Space 2) (n : ℕ) (x : Space 2) : ‖cut c n x‖ ≤ 1 := by
  rw [cut,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr bump.le_one)]
  exact sub_le_self _ bump.nonneg

lemma cutZero (c : Space 2) (n : ℕ) : cut c n =ᶠ[𝓝 c] 0 := by
  have ht : Tendsto (fun y => (n:ℝ) • (y-c)) (𝓝 c) (𝓝 0) := by
    simpa using (show Continuous (fun y => (n:ℝ) • (y-c)) by fun_prop).tendsto c
  filter_upwards [ht.eventually bump.eventuallyEq_one] with y hy
  exact sub_eq_zero.mpr (Eq.symm hy)

lemma cutOne {x : Space 2} (hx : x ≠ c) :
    ∀ᶠ n in atTop, cut c n =ᶠ[𝓝 x] 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1 / dist x c))] with n hn
  have h : 1 < (n:ℝ) * dist x c := (div_lt_iff₀ (dist_pos.mpr hx)).mp hn
  filter_upwards [(isOpen_lt continuous_const (show Continuous (fun y => (n:ℝ)*dist y c)
    by fun_prop)).mem_nhds h] with y hy
  apply sub_eq_self.mpr
  apply bump.zero_of_le_dist
  simpa [bump,dist_eq_norm,norm_smul] using (le_of_lt hy)

lemma cutPartialBound (c : Space 2) (j : Fin 2) :
    ∃ D : ℝ, ∀ n : ℕ, ∀ x ≠ c, ‖firstPartial (cut c n) j x‖ ≤ D / dist x c := by
  obtain ⟨D,hD⟩ := (bump.hasCompactSupport.fderiv_apply ℝ (coordinate 2 j)).exists_bound_of_continuous
    (((show ContDiff ℝ ∞ bump from bump.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hD0 := (norm_nonneg _).trans (hD 0)
  refine ⟨D,fun n x hx => ?_⟩
  let y := (n:ℝ) • (x-c)
  have hd := (((show ContDiff ℝ ∞ bump from bump.contDiff).differentiable (by simp) y).hasFDerivAt.comp x
    (((hasFDerivAt_id x).sub_const c).const_smul (n:ℝ))).const_sub (1:ℝ)
  unfold firstPartial cut
  erw [hd.fderiv]
  simp only [_root_.neg_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, norm_neg,
    norm_smul,Real.norm_natCast]
  by_cases hy : y ∈ tsupport bump
  · rw [bump.tsupport_eq,mem_closedBall,dist_zero_right] at hy
    have hn : (n:ℝ) * dist x c ≤ 1 := by simpa [y,bump,norm_smul,dist_eq_norm] using hy
    apply (le_div_iff₀ (dist_pos.mpr hx)).mpr
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD y) (Nat.cast_nonneg n))
      dist_nonneg).trans (by nlinarith [mul_le_mul_of_nonneg_left hn hD0])
  · rw [fderiv_of_notMem_tsupport ℝ hy]
    simp [div_nonneg hD0 dist_nonneg]

def truncated (c : Space 2) (φ : Space 2 → ℝ) (n : ℕ) := fun x => cut c n x * φ x

variable {φ : Space 2 → ℝ}

lemma truncatedSupport (hs : tsupport φ ⊆ (Ω : Set (Space 2))) (n : ℕ) :
    tsupport (truncated c φ n) ⊆ (Ω : Set (Space 2)) \ {c} := by
  intro x hx
  refine ⟨hs (tsupport_mul_subset_right (f := cut c n) hx),?_⟩
  rintro (rfl : x = c)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [cutZero x n] with y hy
  simp [truncated,hy]

lemma cutLimit (hf : IntegrableOn f Ω) (hc : Continuous φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ (Ω : Set (Space 2))) :
    Tendsto (fun n => ∫ x, f x * truncated c φ n x) atTop (𝓝 (∫ x, f x * φ x)) := by
  obtain ⟨P,hP⟩ := hk.exists_bound_of_continuous hc
  have eq (ψ : Space 2 → ℝ) (h : tsupport ψ ⊆ (Ω : Set (Space 2))) :
      (∫ x, f x * ψ x) = ∫ x in (Ω : Set (Space 2)), f x * ψ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@h x) hx),mul_zero]).symm
  simp_rw [eq φ hs, fun n => eq (truncated c φ n) ((truncatedSupport hs n).trans sdiff_subset)]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * P)
  · intro n
    exact hf.aestronglyMeasurable.mul ((cutSmooth c n).continuous.mul hc).aestronglyMeasurable
  · exact hf.norm.mul_const _
  · intro n
    exact .of_forall fun x => by
      rw [norm_mul,truncated,norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) (cutBound c n x)).trans (hP x)) (norm_nonneg _)
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne c)] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cutOne hx] with n hn
    simp [truncated,hn.eq_of_nhds]

lemma cutPartialLimit (hf : IntegrableOn f Ω)
    (hw : IntegrableOn (fun x => f x / dist x c) Ω) (hc : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ (Ω : Set (Space 2))) (j : Fin 2) :
    Tendsto (fun n => ∫ x, f x * firstPartial (truncated c φ n) j x) atTop
      (𝓝 (∫ x, f x * firstPartial φ j x)) := by
  obtain ⟨P,hP⟩ := hk.exists_bound_of_continuous hc.continuous
  obtain ⟨Q,hQ⟩ := (hk.fderiv_apply ℝ (coordinate 2 j)).exists_bound_of_continuous
    (test_partial_smooth hc j).continuous
  obtain ⟨D,hD⟩ := cutPartialBound c j
  have eq (ψ : Space 2 → ℝ) (h : tsupport ψ ⊆ (Ω : Set (Space 2))) :
      (∫ x, f x * firstPartial ψ j x) = ∫ x in (Ω : Set (Space 2)), f x * firstPartial ψ j x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [firstPartial,fderiv_of_notMem_tsupport ℝ (mt (@h x) hx)]).symm
  simp_rw [eq φ hs, fun n => eq (truncated c φ n) ((truncatedSupport hs n).trans sdiff_subset)]
  apply tendsto_integral_of_dominated_convergence
    (fun x => ‖f x‖ * Q + ‖f x / dist x c‖ * (P * D))
  · intro n
    exact hf.aestronglyMeasurable.mul
      (test_partial_smooth ((cutSmooth c n).mul hc) j).continuous.aestronglyMeasurable
  · exact (hf.norm.mul_const _).add (hw.norm.mul_const _)
  · intro n
    filter_upwards [ae_restrict_of_ae (volume.ae_ne c)] with x hx
    rw [norm_mul,firstPartial]
    unfold truncated
    rw [
      fderiv_fun_mul ((cutSmooth c n).differentiable (by simp) x) (hc.differentiable (by simp) x),
      add_apply,smul_apply,smul_apply,norm_div,Real.norm_of_nonneg dist_nonneg]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
    rw [mul_add,norm_smul,norm_smul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) (cutBound c n x)).trans (hQ x)) (norm_nonneg _)
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul (hP x) (hD n x hx)
        (norm_nonneg _) ((norm_nonneg _).trans (hP x))) (norm_nonneg (f x))).trans ?_
      apply le_of_eq; ring
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne c)] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cutOne hx] with n hn
    have he : truncated c φ n =ᶠ[𝓝 x] φ := by
      filter_upwards [hn] with y hy
      simp [truncated,hy]
    rw [firstPartial,firstPartial,he.fderiv_eq]

lemma weakFirst (hu : IntegrableOn u Ω)
    (hw : IntegrableOn (fun x => u x / dist x c) Ω) (j : Fin 2)
    (hg : IntegrableOn (firstPartial u j) Ω)
    (hs : ContDiffOn ℝ ∞ u ((Ω : Set (Space 2)) \ {c})) :
    distributionDerivative {j} (regularDistribution Ω u) =
      regularDistribution Ω (firstPartial u j) := by
  let V : Domain 2 := ⟨(Ω : Set (Space 2)) \ {c},Ω.isOpen.sdiff isClosed_singleton⟩
  apply (P102.U4.ACL.weak_iff_test_identity j hu.locallyIntegrableOn hg.locallyIntegrableOn).mpr
  intro ψ
  have h1 := cutLimit (c := c) hg ψ.contDiff.continuous ψ.hasCompactSupport ψ.tsupport_subset
  have h2 := (cutPartialLimit hu hw ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset j).neg
  have he : (∫ x, firstPartial u j x * ψ x) = -(∫ x, u x * firstPartial ψ j x) := by
    apply tendsto_nhds_unique h1
    apply h2.congr'
    exact .of_forall fun n => by
      exact neg_eq_iff_eq_neg.mpr ((ibp (Ω := V) (hs.of_le (by simp))
        ((cutSmooth c n).mul ψ.contDiff) ψ.hasCompactSupport.mul_left
        (truncatedSupport ψ.tsupport_subset n) j))
  rw [P102.U4.testPartialWord_coe]
  simp only [mul_comm]
  exact he

def balance (Ω : Domain 2) (u f : Space 2 → ℝ) :=
  ∀ ψ : Space 2 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (Ω : Set (Space 2)) →
    (∫ x, f x * ψ x) = -(∑ j, ∫ x, firstPartial u j x * firstPartial ψ j x)

lemma weakSecond (hf : IntegrableOn f Ω)
    (hg : ∀ j, IntegrableOn (firstPartial u j) Ω)
    (hw : ∀ j, IntegrableOn (fun x => firstPartial u j x / dist x c) Ω)
    (hs : ContDiffOn ℝ ∞ u ((Ω : Set (Space 2)) \ {c}))
    (he : ∀ x ∈ (Ω : Set (Space 2)) \ {c}, (∑ j, secondPartial u j j x) = f x) :
    balance Ω u f := by
  let V : Domain 2 := ⟨(Ω : Set (Space 2)) \ {c},Ω.isOpen.sdiff isClosed_singleton⟩
  have hoff : balance V u f := by
    intro ψ hψ hk ht
    have h (j) : ContDiffOn ℝ 1 (firstPartial u j) V := partial_c1 (hs.of_le (by simp)) j
    have hint (j) : Integrable (fun x => secondPartial u j j x * ψ x) :=
      integrable_test_product (partial_cont (h j) j) hψ.continuous hk ht
    calc
      _ = ∫ x, ∑ j, secondPartial u j j x * ψ x := by
        apply integral_congr_ae
        exact .of_forall fun x => by
          dsimp
          by_cases hx : x ∈ tsupport ψ
          · rw [← Finset.sum_mul, he x (ht hx)]
          · simp [image_eq_zero_of_notMem_tsupport hx]
      _ = _ := by
        rw [integral_finsetSum _ (fun j _ => hint j),← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        exact (neg_eq_iff_eq_neg.mp (ibp (h j) hψ hk ht j).symm)
  intro ψ hψ hk ht
  apply tendsto_nhds_unique (cutLimit (c := c) hf hψ.continuous hk ht)
  apply (tendsto_finsetSum Finset.univ fun j _ => cutPartialLimit (hg j) (hw j) hψ hk ht j).neg.congr'
  exact .of_forall fun n =>
    (hoff _ ((cutSmooth c n).mul hψ) hk.mul_left (truncatedSupport ht n)).symm

lemma poisson (hf : IntegrableOn f Ω) (hg : ∀ j, IntegrableOn (firstPartial u j) Ω)
    (hd : ∀ j, distributionDerivative {j} (regularDistribution Ω u) =
      regularDistribution Ω (firstPartial u j)) (h : balance Ω u f) :
    -distributionLaplacian (regularDistribution Ω u) = regularDistribution Ω (-f) := by
  have h1 (j : Fin 2) : distributionDerivative {j,j} (regularDistribution Ω u) =
      distributionDerivative {j} (regularDistribution Ω (firstPartial u j)) := by
    rw [← hd j]
    exact P102.U4.derivative_add 2 ℝ Ω {j} {j} _
  ext ψ
  have h2 (j : Fin 2) : distributionDerivative {j,j} (regularDistribution Ω u) ψ =
      -(∫ x, firstPartial u j x * firstPartial ψ j x) := by
    rw [h1]
    have he : distributionDerivative {j} (regularDistribution Ω (firstPartial u j)) ψ =
        -regularDistribution Ω (firstPartial u j) (P102.U4.testPartialWord Ω [j] ψ) := by
      simp [distributionDerivative,P102.U4.distributionPartial]
    rw [he,P201.Weyl.regular_apply Ω _ (hg j).locallyIntegrableOn,P102.U4.testPartialWord_coe]
    rfl
  rw [P201.Weyl.regular_apply Ω (-f) hf.neg.locallyIntegrableOn]
  simp only [distributionLaplacian,neg_apply,sum_apply,h2,Pi.neg_apply,neg_mul,
    integral_neg,Finset.sum_neg_distrib,neg_neg,h ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset]

lemma bootstrapLocal (hu : ∀ i, C1Holder (1-2/3) (w i) Ω)
    (G : Fin m → Jet 2 m → ℝ) (hs : ∀ i, ∀ x ∈ Ω, ContDiffAt ℝ ∞ (G i) (jet w x))
    (he : ∀ i, balance Ω (w i) (G i ∘ jet w)) :
    ∀ i, ContDiffOn ℝ ∞ (w i) Ω := by
  apply bootstrap (by decide : 1 ≤ 2) _ (by norm_num : (0:ℝ) < 1-2/3) (by norm_num)
    Ω (fun _ => 1) w G _ (fun _ _ => contDiffOn_const) hs hu
  · intro i ψ hψ hk ht
    rw [he i ψ hψ hk ht]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj,firstPartial]
    · simp
  · intro x hx
    obtain ⟨r,hr,hrx⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx)
    refine ⟨r,hr,hrx,1,one_pos,fun _ _ i j => by simp [Matrix.one_apply,eq_comm],?_⟩
    intro y hy ξ
    rw [EuclideanSpace.norm_sq_eq]
    simp [Matrix.one_apply,← sq]

lemma smoothFromWeak (hc : c ∈ Ω) (hu : ∀ i, ContinuousOn (w i) Ω)
    (hs : ∀ i, ContDiffOn ℝ ∞ (w i) ((Ω : Set (Space 2)) \ {c}))
    (G : Fin m → Jet 2 m → ℝ) (hG : ∀ i, ∀ x ∈ Ω, ContDiffAt ℝ ∞ (G i) (jet w x))
    {B q : ℝ} (hq : 1 < q)
    (hb : ∀ i, ∀ x ∈ Ω, x ≠ c → ‖G i (jet w x)‖ ≤ B * (∑ k, ‖fderiv ℝ (w k) x‖)^2)
    (hf : ∀ i, MemLp (G i ∘ jet w) (.ofReal q) (domainMeasure Ω))
    (hi : ∀ i, IntegrableOn (G i ∘ jet w) Ω)
    (hg : ∀ i j, IntegrableOn (firstPartial (w i) j) Ω)
    (hd : ∀ i j, distributionDerivative {j} (regularDistribution Ω (w i)) =
      regularDistribution Ω (firstPartial (w i) j))
    (he : ∀ i, balance Ω (w i) (G i ∘ jet w)) :
    ∀ i, ContDiffAt ℝ ∞ (w i) c := by
  let f := fun i => -(G i ∘ jet w)
  have hf' (i) : LocallyMemLp Ω (.ofReal q) (f i) :=
    fun _ h => (hf i).neg.mono_measure (Measure.restrict_mono (subset_closure.trans h.2) le_rfl)
  have hb' (i) (x) (hx : x ∈ Ω) (hn : x ≠ c) :
      ‖f i x‖ ≤ B * (∑ k, ‖fderiv ℝ (w k) x‖)^2 := by
    simpa [f] using hb i x hx hn
  have hp (i) := poisson (hi i) (hg i) (hd i) (he i)
  have hl (i j) := (hg i j).locallyIntegrableOn
  have h3 := improve hq hu hf' hb' hp hl hd
  obtain ⟨V,hV,hcV⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open
    (isCompact_singleton (x := c)) (singleton_subset_iff.mpr hc)
  have hsub : V ≤ Ω := subset_closure.trans hV.2
  have hh (i) : C1Holder (1-2/3) (w i) V := by
    choose A hA ha hL using fun j => morreyGain
      (fun _ h => P201.Elliptic.LocalW2p.memLp_on_interior h (hu i) _)
      (h3 i) (hp i) j _ (hl i j) (hd i j) hV
    exact holderAtPuncture (hcV (mem_singleton _)) ((hu i).mono hsub)
      ((hs i).mono (sdiff_subset_sdiff_left hsub)) A hA ha hL
  have hv := bootstrapLocal hh G (fun i x hx => hG i x (hsub hx))
    (fun i ψ hψ hk ht => he i ψ hψ hk (ht.trans hsub))
  exact fun i => (hv i).contDiffAt (V.isOpen.mem_nhds (hcV (mem_singleton _)))

lemma chooseExponent (hγ : 0 < γ) : ∃ q : ℝ, 1 < q ∧ -2 < (γ-1)*(2*q) := by
  have h : ∀ᶠ q : ℝ in 𝓝[>] 1, -2 < (γ-1)*(2*q) :=
    (show Continuous (fun q : ℝ => (γ-1)*(2*q)) by fun_prop).continuousWithinAt.eventually
      (lt_mem_nhds (by linarith : (-2:ℝ) < (γ-1)*(2*1)))
  exact (Eventually.and (show ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q from self_mem_nhdsWithin) h).exists

lemma solveBall (hr : 0 < r) (hu : ∀ i, ContinuousOn (w i) (closedBall c r))
    (hs : ∀ i, ContDiffOn ℝ ∞ (w i) (ball c r \ {c}))
    (G : Fin m → Jet 2 m → ℝ) (hG : ∀ i, ∀ x ∈ ball c r, ContDiffAt ℝ ∞ (G i) (jet w x))
    (he : ∀ i, ∀ x ∈ ball c r \ {c}, (∑ j, secondPartial (w i) j j x) = G i (jet w x))
    {B : ℝ} (hγ : 0 < γ)
    (hb : ∀ i, ∀ x ∈ ball c r \ {c}, |∑ j, secondPartial (w i) j j x| ≤
      B * (∑ k, ‖fderiv ℝ (w k) x‖)^2)
    (hd : ∀ i, ∀ x ∈ ball c r \ {c}, ‖fderiv ℝ (w i) x‖ ≤ K * dist x c ^ (γ-1)) :
    ∀ i, ContDiffAt ℝ ∞ (w i) c := by
  let U : Domain 2 := ⟨ball c r,isOpen_ball⟩
  let V : Domain 2 := ⟨ball c r \ {c},isOpen_ball.sdiff isClosed_singleton⟩
  let _ : IsFiniteMeasure (domainMeasure U) := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top.ne)
  obtain ⟨q,hq,hq'⟩ := chooseExponent hγ
  have hg (i j) (x) (hx : x ∈ ball c r \ {c}) :
      ‖firstPartial (w i) j x‖ ≤ K * dist x c ^ (γ-1) := by
    apply ((fderiv ℝ (w i) x).le_opNorm (coordinate 2 j)).trans
    simpa [coordinate,P102.U4.coordinateVector] using hd i x hx
  have hc (i j) : ContinuousOn (firstPartial (w i) j) (ball c r \ {c}) :=
    partial_cont (Ω := V) ((hs i).of_le (by simp)) j
  have hp (i j) := powerLp (by linarith : 0 < 2*q) hq' (hc i j) (hg i j)
  have hi (i j) : IntegrableOn (firstPartial (w i) j) U :=
    (hp i j).integrable (by simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ 2*q))
  have hw (i j) := powerWeighted hγ (hc i j) (hg i j)
  have hb' (i x) (hx : x ∈ U) (hn : x ≠ c) :
      ‖G i (jet w x)‖ ≤ B * (∑ k, ‖fderiv ℝ (w k) x‖)^2 := by
    rw [Real.norm_eq_abs,← he i x ⟨hx,hn⟩]
    exact hb i x ⟨hx,hn⟩
  have hf (i) : MemLp (G i ∘ jet w) (.ofReal q) (domainMeasure U) := by
    apply quadraticLp (hb' i) _ hp
    apply measPunctured
    apply ContinuousOn.congr (f := fun x => ∑ j, secondPartial (w i) j j x) _ (fun x hx => (he i x hx).symm)
    exact continuousOn_finsetSum _ fun j _ =>
      partial_cont (Ω := V) (partial_c1 ((hs i).of_le (by simp)) j) j
  have hfi (i) : IntegrableOn (G i ∘ jet w) U :=
    (hf i).integrable (by simpa using ENNReal.ofReal_le_ofReal hq.le)
  have hd' (i j) : distributionDerivative {j} (regularDistribution U (w i)) =
      regularDistribution U (firstPartial (w i) j) := by
    have h : IntegrableOn (w i) (closedBall c r) volume := (hu i).integrableOn_compact (isCompact_closedBall c r)
    apply weakFirst (c := c) (h.mono_set ball_subset_closedBall) _ j (hi i j) (hs i)
    obtain ⟨M,hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn (hu i)
    apply powerWeighted (K := M) (γ := 1) one_pos
      ((hu i).mono (sdiff_subset.trans ball_subset_closedBall))
    intro x hx
    simpa using hM x (ball_subset_closedBall hx.1)
  exact smoothFromWeak (Ω := U) (mem_ball_self hr) (fun i => (hu i).mono ball_subset_closedBall)
    hs G hG hq hb' hf hfi hi hd' (fun i => weakSecond (hfi i) (hi i) (hw i) (hs i) (he i))

/-- A positive decay exponent suffices even when the gradient is initially unbounded. -/
theorem regularity : regularityType := by
  intro m c r hr w G hu hs he hG hGc B K γ _ hγ hb hd i x hx
  by_cases hn : x = c
  · subst x
    obtain ⟨s,hsn,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((eventually_all.mpr hb).and (eventually_all.mpr hd))
    obtain ⟨ρ,hρ,hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem hsn (ball_mem_nhds c hr))
    have hsmall : ball c ρ \ {c} ⊆ ball c r \ {c} :=
      fun _ h => ⟨(hρs (ball_subset_closedBall h.1)).2,h.2⟩
    have hbound (y) (hy : y ∈ ball c ρ \ {c}) :=
      hsub (show y ∈ s ∩ {c}ᶜ from ⟨(hρs (ball_subset_closedBall hy.1)).1,hy.2⟩)
    apply ContDiffAt.contDiffWithinAt
    refine solveBall (B := B) (K := K) hρ
      (fun j => (hu j).mono fun _ h => (hρs h).2)
      (fun j => (hs j).mono hsmall) G ?_
      (fun j y hy => he j y (hsmall hy)) hγ
      (fun j y hy => (hbound y hy).1 j) (fun j y hy => (hbound y hy).2 j) i
    intro j y hy
    by_cases hyc : y = c
    · subst y; exact hGc j _
    exact hG j y (hsmall ⟨hy,hyc⟩)
  exact ((hs i).contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
    (show x ∈ ball c r \ {c} from ⟨hx,hn⟩))).contDiffWithinAt

end IndexGeometry.GEO12.RemovalSemilinear
