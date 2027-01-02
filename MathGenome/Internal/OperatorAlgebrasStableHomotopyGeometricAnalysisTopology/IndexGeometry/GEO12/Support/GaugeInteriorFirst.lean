import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeInteriorFirst
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_01
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ContDiff ENNReal
namespace IndexGeometry.GEO12.GaugeInteriorFirst
open Gauge BoundaryHodge GaugeCompact
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {T : Type} [TopologicalSpace T] {r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : X}

abbrev full := Metric.closedBall (0 : X) 1
private theorem basis_vec (i : D) : (EuclideanSpace.basisFun D ℝ).toBasis i = vec i :=
  EuclideanSpace.basisFun_apply D ℝ i

private theorem atBall {f : X → E} (h : ContDiffOn ℝ ∞ f ball) (hx : x ∈ (ball : Set X)) :
    DifferentiableAt ℝ f x :=
  (ball.isOpen.contDiffOn_iff.mp h hx).differentiableAt (by simp)

private theorem smoothPd {f : X → E} (h : ContDiffOn ℝ ∞ f ball) (i : D) :
    ContDiffOn ℝ ∞ (pd i f) ball :=
  (h.fderiv_of_isOpen ball.isOpen (by simp)).clm_apply contDiffOn_const

private theorem smoothWeight (m : Metrics T) (t : T) (i k : D) :
    ContDiffOn ℝ ∞ (weight m t i k) ball :=
  (((Localization.densityFamily m).smooth t).mul (m.smooth t i k)).mono
    (show (ball : Set X) ⊆ full from Metric.ball_subset_closedBall)

private theorem pd_local {f g : X → E} (hx : x ∈ (ball : Set X))
    (h : ∀ y ∈ (ball : Set X), f y = g y) (i : D) : pd i f x = pd i g x := by
  have he : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (ball.isOpen.mem_nhds hx) h
  unfold pd
  rw [he.fderiv_eq]

private theorem weightFamily (m : Metrics T) (i k : D) :
    Localization.Family full (fun t => weight m t i k) :=
  (Localization.densityFamily m).mul (Localization.invFamily m i k)

open Support.GaugeOpen.Variational (coefficient metric_lower)

theorem uniformEllipticity [CompactSpace T] (m : Metrics T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t x, x ∈ (ball : Set X) → ∀ ξ : D → ℝ,
    c * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, weight m t i j x * ξ i * ξ j := by
  obtain ⟨c,hc,H⟩ := metric_lower m
  refine ⟨c,hc,fun t y hy ξ => ?_⟩
  let v : X := WithLp.toLp 2 ξ
  have h := H t y (Metric.ball_subset_closedBall hy) v
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, coefficient,
    Matrix.ofLp_toEuclideanCLM] at h
  refine h.trans_eq ?_
  change (∑ i, ξ i * ∑ j, weight m t i j y * ξ j) = _
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem uniformWeightJets [CompactSpace T] (m : Metrics T) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t i j (b : ℕ), b ≤ k → ∀ y ∈ (ball : Set X),
      ‖iteratedFDeriv ℝ b (weight m t i j) y‖ ≤ B := by
  have h : Localization.EntryFamily full (Localization.matrix m) := weightFamily m
  obtain ⟨B,hB,H⟩ := h.bound (isCompact_closedBall _ _) k
  refine ⟨B,hB,fun t i j b hb y hy => ?_⟩
  have hh := Metric.ball_subset_closedBall (show y ∈ Metric.ball (0 : X) 1 from hy)
  have hd := (smoothWeight m t i j).contDiffAt (ball.isOpen.mem_nhds hy)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (weightFamily m i j).unique
    (hd.of_le (by simp : (b : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hh]
  exact H t i j b hb y hh

private theorem projectPartial {f : X → E} (L : E →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f ball) (hx : x ∈ (ball : Set X)) (i : D) :
    pd i (L ∘ f) x = L (pd i f x) :=
  congrArg (fun M : X →L[ℝ] ℝ => M (vec i))
    (L.hasFDerivAt.comp x (atBall hf hx).hasFDerivAt).fderiv

theorem scalarEquation (m : Metrics T) (t : T) {A : X → One r}
    (hA : ContDiffOn ℝ ∞ A ball) (l : D)
    (he : ∀ y ∈ (ball : Set X), principal m t A l y = forcing m t A l y)
    (hx : x ∈ (ball : Set X)) (L : Mat r →L[ℝ] ℝ) :
    (∑ i, ∑ j, weight m t i j x * pd i (pd j (L ∘ coeff A l)) x) =
      L (forcing m t A l x) := by
  rw [← he x hx, GaugeCompact.principal]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (weight m t i j x * ·) ?_
  have hf : ContDiffOn ℝ ∞ (coeff A l) ball := hA.clm_apply contDiffOn_const
  exact (pd_local hx (g := L ∘ pd j (coeff A l))
    (fun _ hz => projectPartial L hf hz j) i).trans (projectPartial L (smoothPd hf j) hx i)
open P201Specs (SmoothCoefficient regularDistribution distributionMultiply distributionDerivative)
open P201Specs.Elliptic.LocalW2p (LocallyMemLp)
open private multiplier_constant from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp

def scalarSystem (m : Metrics T) (t : T) : InteriorLp.System ball 1 where
  a i j := ⟨weight m t i j,smoothWeight m t i j⟩
  b _ _ _ := ⟨fun _ => 0,contDiffOn_const⟩
  c _ _ := ⟨fun _ => 0,contDiffOn_const⟩

open P201Specs (Domain domainMeasure W)
private theorem partialOn {V : Domain 4} {v : X → ℝ} (hv : ContDiffOn ℝ ∞ v V) (i : D) :
    distributionDerivative {i} (regularDistribution V v) = regularDistribution V (pd i v) := by
  have e : P201Specs.multiPartial v {i} = pd i v := by
    refine (P201.Heat.multiPartial_singleton v i).trans ?_
    change (fun z => fderiv ℝ v z (P201Specs.coordinate 4 i)) = pd i v
    rw [show P201Specs.coordinate 4 i = vec i from basis_vec i]
    rfl
  rw [← e]
  exact P102.U4.derivative_classicalCompatibility 4 ℝ V {i} v (hv.of_le (by simp))

private theorem locOne {f : X → ℝ} (h : ContinuousOn f ball) :
    LocallyMemLp ball 1 f := by
  intro U hU
  exact (memLp_one_iff_integrable.mpr
    ((h.mono hU.2).integrableOn_compact hU.1)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)

private theorem scalarDistribution (m : Metrics T) (t : T) {u f : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u ball) (h : ∀ x ∈ (ball : Set X),
      (∑ i, ∑ j, weight m t i j x * pd i (pd j u) x) = f x) (k : Fin 1) :
    (scalarSystem m t).apply (fun _ => regularDistribution ball u) k =
      regularDistribution ball (-f) := by
  let L := scalarSystem m t
  let R := regularDistribution ball u
  let g (i j : D) := (L.a i j).val * pd i (pd j u)
  have hg (i j) : ContinuousOn (g i j) ball :=
    (smoothWeight m t i j).continuousOn.mul (smoothPd (smoothPd hu j) i).continuousOn
  have hp (i j : D) : distributionMultiply (L.a i j) (distributionDerivative {i,j} R) =
      regularDistribution ball (g i j) := by
    rw [show distributionDerivative {i,j} R =
      distributionDerivative {i} (distributionDerivative {j} R) from
      P102.U4.derivative_add 4 ℝ ball {i} {j} R]
    unfold R
    rw [partialOn hu, partialOn (smoothPd hu j)]
    exact (InteriorLp.localProduct le_rfl (L.a i j)
      (locOne (smoothPd (smoothPd hu j) i).continuousOn)).2.symm
  have hb (l : Fin 1) (i : D) := multiplier_constant (L.b k l i)
    (distributionDerivative {i} R) 0 (fun _ _ => rfl)
  have hc (l : Fin 1) := multiplier_constant (L.c k l) R 0 (fun _ _ => rfl)
  have sum (z : D → X → ℝ) (hz : ∀ i, ContinuousOn (z i) ball) :
      regularDistribution ball (∑ i, z i) = ∑ i, regularDistribution ball (z i) :=
    P201.Heat.regularDistribution_sum _ z fun i _ =>
      (hz i).locallyIntegrableOn ball.isOpen.measurableSet
  have inner (i) : ContinuousOn (∑ j, g i j) ball := by
    simp only [show (∑ j, g i j) = (fun y => ∑ j, g i j y) by ext; simp]
    exact continuousOn_finsetSum _ fun j _ => hg i j
  let G := ∑ i, ∑ j, g i j
  have hG : ContinuousOn G ball := by
    rw [show G = (fun y => ∑ i, (∑ j, g i j) y) by ext; simp [G]]
    exact continuousOn_finsetSum _ fun i _ => inner i
  have he : EqOn (-G) (-f) ball := by
    intro y hy
    simp only [Pi.neg_apply, G, Finset.sum_apply]
    exact congrArg Neg.neg (h y hy)
  have hi := hG.neg.locallyIntegrableOn (μ := volume) ball.isOpen.measurableSet
  have hn : regularDistribution ball (-G) = -regularDistribution ball G := by
    ext φ
    rw [P201.Weyl.regular_apply ball _ hi, neg_apply,
      P201.Weyl.regular_apply ball _ (hG.locallyIntegrableOn ball.isOpen.measurableSet)]
    simp [neg_mul, integral_neg]
  change L.apply (fun _ => R) k = _
  have eq : regularDistribution ball (-G) = regularDistribution ball (-f) :=
    P201.Heat.regularDistribution_congr (Ω := ball) (f := -G) (g := -f) hi (hi.congr
      ((ae_restrict_mem ball.isOpen.measurableSet).mono fun y hy => he hy)) he
  refine Eq.trans ?_ eq
  rw [hn]
  unfold G
  simp only [InteriorLp.System.apply, hb, hc, hp, zero_smul, Finset.sum_const_zero, add_zero,
    sum _ inner, show ∀ i, regularDistribution ball (∑ j, g i j) =
      ∑ j, regularDistribution ball (g i j) from fun i => sum _ (hg i)]

open P201Specs.Elliptic.LocalW2p (RelativelyCompactIn RepresentsOn)

private theorem localLp {f : X → ℝ} (h : ContinuousOn f ball) (p : ℝ≥0∞) :
    LocallyMemLp ball p f := by
  intro U hU
  have hsub : (U : Set X) ⊆ ball := subset_closure.trans hU.2
  letI : IsFiniteMeasure (domainMeasure U) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono subset_closure) hU.1.measure_lt_top).ne
  obtain ⟨M,hM⟩ := hU.1.exists_bound_of_continuousOn (h.mono hU.2)
  refine MemLp.of_bound ((h.mono hsub).aestronglyMeasurable U.isOpen.measurableSet) M ?_
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  exact hM x (subset_closure hx)

private theorem jetZero {B : ℝ} (hB : 0 ≤ B) (U : Domain 4) :
    InteriorLp.JetBound U B (Ω := ball) ⟨fun _ => 0,contDiffOn_const⟩ := by
  intro y _ b _
  change ‖iteratedFDeriv ℝ b (fun _ : X => (0 : ℝ)) y‖ ≤ B
  by_cases hb : b = 0
  · simpa [hb] using hB
  rw [iteratedFDeriv_const_of_ne hb, Pi.zero_apply, norm_zero]
  exact hB

/-- Same constant for all parameters, all components and all smooth solutions.
The minus sign comes from the convention for System.apply. -/
theorem scalarInterior [CompactSpace T] (m : Metrics T) (p : ℝ) (hp : 1 < p)
    (V U : Domain 4) (hV : RelativelyCompactIn V U) (hU : RelativelyCompactIn U ball) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T) (u f : X → ℝ), ContDiffOn ℝ ∞ u ball →
      (∀ x ∈ (ball : Set X), (∑ i, ∑ j, weight m t i j x * pd i (pd j u) x) = f x) →
      ∃ w : W ℝ V 2 (ENNReal.ofReal p), RepresentsOn u w ∧
        ‖w‖ ≤ C * ((eLpNorm f (ENNReal.ofReal p) (domainMeasure U)).toReal +
          (eLpNorm u (ENNReal.ofReal p) (domainMeasure U)).toReal) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨c,hc,hell⟩ := uniformEllipticity m
  obtain ⟨B,hB,hb⟩ := uniformWeightJets m 2
  obtain ⟨C,hC,H⟩ := InteriorLp.uniformInterior 4 1 (by decide) p hp ball V U hV hU c B hc hB
  refine ⟨C,hC,fun t u f hu he => ?_⟩
  have sub : (U : Set X) ⊆ ball := subset_closure.trans hU.2
  have e : (scalarSystem m t).EllipticOn U c := fun y hy => hell t y (sub hy)
  have b : (scalarSystem m t).BoundedOn U B :=
    ⟨fun i j y hy k hk => hb t i j k hk y (sub hy),
      fun _ _ _ => jetZero hB U, fun _ _ => jetZero hB U⟩
  have hf : ContinuousOn f ball := by
    refine ContinuousOn.congr (f := fun x => ∑ i, ∑ j,
      weight m t i j x * pd i (pd j u) x) ?_ (fun y hy => (he y hy).symm)
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (smoothWeight m t i j).continuousOn.mul (smoothPd (smoothPd hu j) i).continuousOn
  obtain ⟨w,hw,hbound⟩ := H (scalarSystem m t) e b (fun _ => u) (fun _ => -f)
    (fun _ => localLp hu.continuousOn _) (fun _ => localLp hf.neg _)
    (scalarDistribution m t hu he)
  refine ⟨w 0,hw 0,?_⟩
  simpa only [Fin.sum_univ_one, eLpNorm_neg] using hbound

open Support.GaugeBounds (part)

def proj (i j : Fin r) (b : Bool) : Mat r →L[ℝ] ℝ :=
  (part b).comp (Matrix.entryLinearMap ℝ ℂ i j : Mat r →ₗ[ℝ] ℂ).toContinuousLinearMap

local instance : Fact (1 ≤ (12/5 : ℝ≥0∞)) :=
  ⟨(ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr (by norm_num)⟩

theorem EntryBound.project {F : ℕ → X → Mat r} (h : EntryBound F)
    (i j : Fin r) (b : Bool) (U : Domain 4) (hU : RelativelyCompactIn U ball) :
    ∃ B : ℝ, ∀ n, (eLpNorm (proj i j b ∘ F n) (ENNReal.ofReal (12/5))
      (domainMeasure U)).toReal ≤ B := by
  obtain ⟨B,H⟩ := h i j
  refine ⟨B,fun n => ?_⟩
  obtain ⟨u,hu,hB⟩ := H n
  let v := (part b).compLp u
  have hv : (v : X → ℝ) =ᵐ[μ] proj i j b ∘ F n :=
    ((part b).coeFn_compLp' u).trans (hu.fun_comp (part b))
  have hb : ‖v‖ ≤ B := by
    refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hB
    filter_upwards [(part b).coeFn_compLp u] with x hx
    change ‖(part b).compLp u x‖ ≤ _
    rw [hx]
    cases b
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  have sub : domainMeasure U ≤ μ :=
    Measure.restrict_mono (subset_closure.trans hU.2) le_rfl
  rw [show ENNReal.ofReal (12/5) = 12/5 by norm_num [ENNReal.ofReal_div_of_pos],
    ← eLpNorm_congr_ae (hv.filter_mono (ae_mono sub))]
  exact (ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top
    (eLpNorm_mono_measure v sub)).trans (by rwa [← Lp.norm_def])

theorem firstEstimate [CompactSpace T] (m : Metrics T) (t : ℕ → T)
    (A : ℕ → X → One r) (hA : ∀ n, ContDiffOn ℝ ∞ (A n) ball)
    (he : ∀ n l x, x ∈ (ball : Set X) →
      GaugeCompact.principal m (t n) (A n) l x = forcing m (t n) (A n) l x)
    (hu : ∀ l, EntryBound (fun n => coeff (A n) l))
    (hf : ∀ l, EntryBound (fun n => forcing m (t n) (A n) l))
    (V U : Domain 4) (hV : RelativelyCompactIn V U) (hU : RelativelyCompactIn U ball)
    (l : D) (i j : Fin r) (b : Bool) :
    letI : Fact (1 ≤ ENNReal.ofReal (12/5)) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 12/5)⟩
    ∃ B : ℝ, ∀ n, ∃ w : W ℝ V 2 (ENNReal.ofReal (12/5)),
      RepresentsOn (proj i j b ∘ coeff (A n) l) w ∧ ‖w‖ ≤ B := by
  letI : Fact (1 ≤ ENNReal.ofReal (12/5)) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 12/5)⟩
  obtain ⟨C,hC,H⟩ := scalarInterior m (12/5) (by norm_num) V U hV hU
  obtain ⟨P,hP⟩ := (hu l).project i j b U hU
  obtain ⟨Q,hQ⟩ := (hf l).project i j b U hU
  refine ⟨C * (Q + P), fun n => ?_⟩
  have h : ContDiffOn ℝ ∞ (coeff (A n) l) ball := (hA n).clm_apply contDiffOn_const
  obtain ⟨w,hw,hw'⟩ := H (t n) (proj i j b ∘ coeff (A n) l)
    (proj i j b ∘ forcing m (t n) (A n) l) ((proj i j b).contDiff.comp_contDiffOn h)
    (fun _ hx => scalarEquation m (t n) (hA n) l (he n l) hx (proj i j b))
  exact ⟨w,hw,hw'.trans (mul_le_mul_of_nonneg_left (add_le_add (hQ n) (hP n)) hC)⟩

open P102.Sobolev
open InteriorLp (WeakBounds LpBound)
open scoped NNReal

abbrev disk (D₀ : A056.Disk (3+1)) : Domain 4 :=
  ⟨Metric.ball D₀.center D₀.radius, Metric.isOpen_ball⟩

local instance six : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance initial : Fact (1 ≤ ENNReal.ofReal (12/5)) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 12/5)⟩

theorem gainSix (D₀ : A056.Disk (3+1)) :
    ∃ C : ℝ, ∀ {v : X → ℝ} {M : ℝ},
      WeakBounds (disk D₀) (ENNReal.ofReal (12/5)) 1 M v →
      LpBound (disk D₀) 6 (C * M) v := by
  let p : ℝ≥0 := 12/5
  have hp : 1 ≤ p := by norm_num [p]; exact_mod_cast (by norm_num : (1 : ℝ) ≤ 12/5)
  have hd : p < ((3+1 : ℕ) : ℝ≥0) := by
    apply NNReal.coe_lt_coe.mp
    norm_num [p]
  have e : (p : ℝ≥0∞) = ENNReal.ofReal (12/5) := by
    rw [← ENNReal.ofReal_coe_nnreal]; norm_num [p]
  have e' : (criticalExponent (3+1) p : ℝ≥0∞) = 6 := by
    have hh : criticalExponent (3+1) p = 6 := by
      apply NNReal.eq
      norm_num [criticalExponent,p]
      rw [NNReal.coe_sub (by apply NNReal.coe_le_coe.mp; norm_num)]
      norm_num
    simp [hh]
  obtain ⟨_,H⟩ := subcritical_lipschitz 3 (by decide) (P102.Fractional.geometryCoordinates 3)
    (disk D₀) D₀.isBoundedLipschitzOpen p hp hd
  have inc : HasSobolevInclusion ℝ (disk D₀) (ENNReal.ofReal (12/5)) 6 := by
    have aux (q s : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ s)]
        (hq : q = ENNReal.ofReal (12/5)) (hs : s = 6)
        (J : HasSobolevInclusion ℝ (disk D₀) q s) :
        HasSobolevInclusion ℝ (disk D₀) (ENNReal.ofReal (12/5)) 6 := by
      subst q s
      exact J
    letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
    letI : Fact (1 ≤ (criticalExponent (3+1) p : ℝ≥0∞)) := ⟨by rw [e']; norm_num⟩
    exact aux _ _ e e' (H ℝ).2
  obtain ⟨J,_,hJ⟩ := inc
  refine ⟨‖J‖ * Fintype.card (P102.U4.SobolevIndex 4 1),?_⟩
  intro v M hv
  obtain ⟨w,hw,hb⟩ := Patches.Flat.toSobolev hv
  have he := (hJ w).trans hw
  refine ⟨(Lp.memLp _).ae_eq he,?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae he, ← Lp.norm_def, mul_assoc]
  exact (J.le_opNorm w).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg J))

theorem partialBounds {V : Domain 4} {v : X → ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : W ℝ V 2 q} (hv : ContDiffOn ℝ ∞ v V) (hw : RepresentsOn v w)
    {M : ℝ} (hb : ‖w‖ ≤ M) (i : D) :
    WeakBounds V q 1 M (pd i v) := by
  let α : P102.U4.SobolevIndex 4 2 := ⟨{i},by simp⟩
  let g := P102.U4.sobolevDerivative w α
  have h : WeakBounds V q 1 M g := InteriorLp.weakBoundsDerivative hw α (by simp [α]) hb
  have he : regularDistribution V g = regularDistribution V (pd i v) :=
    (hw.2.2 α).symm.trans (partialOn hv i)
  have hc : ContinuousOn (pd i v) V :=
    ((hv.fderiv_of_isOpen V.isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have ae : (g : X → ℝ) =ᵐ[domainMeasure V] pd i v :=
    (P102.U4.regular_injectivity 4 ℝ V _ _
      (locallyIntegrableOn_of_locallyIntegrable_restrict (h.1.locallyIntegrable Fact.out))
      (hc.locallyIntegrableOn V.isOpen.measurableSet)).mp he
  refine ⟨h.1.ae_eq ae,?_,?_⟩
  · rw [← toReal_eLpNorm, ← eLpNorm_congr_ae ae, toReal_eLpNorm]
    exact h.2.1
  intro β hβ
  rw [← he]
  exact h.2.2 β hβ

theorem firstGain (D₀ : A056.Disk (3+1)) :
    ∃ C : ℝ, ∀ {v : X → ℝ} {M : ℝ} {w : W ℝ (disk D₀) 2 (ENNReal.ofReal (12/5))},
      ContDiffOn ℝ ∞ v (disk D₀) → RepresentsOn v w → ‖w‖ ≤ M →
      WeakBounds (disk D₀) 6 1 (C * M) v ∧
        ∀ i, LpBound (disk D₀) 6 (C * M) (pd i v) := by
  obtain ⟨C,H⟩ := gainSix D₀
  refine ⟨C,?_⟩
  intro v M w hv hw hb
  have h := H ((InteriorLp.weakBoundsRepresented hw (k := 1) (by decide)).mono hb)
  have d (i : D) := H (partialBounds hv hw hb i)
  refine ⟨⟨h.1,h.2,?_⟩,d⟩
  intro α hα
  by_cases hz : α.card = 0
  · rw [Multiset.card_eq_zero.mp hz]
    exact ⟨v,h.1,h.2,P102.U4.derivative_zero 4 ℝ (disk D₀) _⟩
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (show α.card = 1 by omega)
  exact ⟨_,(d i).1,(d i).2,partialOn hv i⟩

theorem morreySix (D₀ : A056.Disk (3+1)) :
    ∃ C : ℝ, ∀ {v : X → ℝ} {M : ℝ},
      ContinuousOn v (closure (disk D₀ : Set X)) → WeakBounds (disk D₀) 6 1 M v →
      (∀ x ∈ (disk D₀ : Set X), ‖v x‖ ≤ C * M) ∧
        ∀ x ∈ (disk D₀ : Set X), ∀ y ∈ (disk D₀ : Set X),
          ‖v x - v y‖ ≤ C * M * dist x y ^ (1/3 : ℝ) := by
  obtain ⟨C,hC,H⟩ := IntegerEmbeddings.finite 3 (P102.Fractional.geometryCoordinates 3)
    (disk D₀) D₀.isBoundedLipschitzOpen ℝ 6 (by norm_num) (by norm_num)
  refine ⟨C * Fintype.card (P102.U4.SobolevIndex 4 1),?_⟩
  intro v M hv hb
  obtain ⟨w,hw,hn⟩ := Patches.Flat.toSobolev hb
  obtain ⟨f,_,_,⟨A,B,hA,hB,hAB,ha,hd⟩,uniq⟩ := H w
  have eq := uniq v hv hw
  have h := hAB.trans (mul_le_mul_of_nonneg_left hn hC)
  rw [← mul_assoc] at h
  constructor
  · intro x hx
    rw [eq (subset_closure hx)]
    exact (ha x (subset_closure hx)).trans ((le_add_of_nonneg_right hB).trans h)
  intro x hx y hy
  rw [eq (subset_closure hx), eq (subset_closure hy), dist_eq_norm]
  have d := hd x (subset_closure hx) y (subset_closure hy)
  rw [show 1 - ((3+1 : ℕ) : ℝ) / (6 : ℝ≥0∞).toReal = 1/3 by norm_num] at d
  exact d.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hA).trans h) (by positivity))


variable {U : Domain 4}

/-- An L⁶ majorant, uniform in the sequence index. -/
def Dom (U : Domain 4) (f : ℕ → X → ℝ) :=
  ∃ B : ℝ, ∀ n, ∃ g : X → ℝ, LpBound U 6 B g ∧ ∀ x ∈ (U : Set X), f n x ≤ g x

namespace Dom
variable {f g : ℕ → X → ℝ}

theorem mono (h : Dom U f) (e : ∀ n x, x ∈ (U : Set X) → g n x ≤ f n x) : Dom U g := by
  obtain ⟨B,H⟩ := h
  refine ⟨B,fun n => ?_⟩
  obtain ⟨z,hz,he⟩ := H n
  exact ⟨z,hz,fun x hx => (e n x hx).trans (he x hx)⟩

theorem add (h : Dom U f) (k : Dom U g) : Dom U (fun n x => f n x + g n x) := by
  obtain ⟨B,H⟩ := h
  obtain ⟨C,K⟩ := k
  refine ⟨B+C,fun n => ?_⟩
  obtain ⟨z,hz,he⟩ := H n
  obtain ⟨w,hw,hf⟩ := K n
  exact ⟨z+w,⟨hz.1.add hw.1,(lpNorm_add_le hz.1 (by norm_num)).trans (add_le_add hz.2 hw.2)⟩,
    fun x hx => add_le_add (he x hx) (hf x hx)⟩

theorem scale (h : Dom U f) {c : ℝ} (hc : 0 ≤ c) : Dom U (fun n x => c * f n x) := by
  obtain ⟨B,H⟩ := h
  refine ⟨‖c‖*B,fun n => ?_⟩
  obtain ⟨z,hz,he⟩ := H n
  refine ⟨c • z,⟨hz.1.const_smul c,?_⟩,fun x hx => mul_le_mul_of_nonneg_left (he x hx) hc⟩
  rw [lpNorm_const_smul]
  exact mul_le_mul_of_nonneg_left hz.2 (norm_nonneg _)

theorem sum {ι : Type} [Fintype ι] {f : ι → ℕ → X → ℝ} (h : ∀ i, Dom U (f i)) :
    Dom U (fun n x => ∑ i, f i n x) := by
  choose B H using h
  refine ⟨∑ i, B i,fun n => ?_⟩
  choose z hz he using fun i => H i n
  refine ⟨∑ i, z i,⟨memLp_finsetSum' _ (fun i _ => (hz i).1),?_⟩,?_⟩
  · exact (lpNorm_sum_le (s := Finset.univ) (f := z) (fun i _ => (hz i).1) (by norm_num)).trans
      (Finset.sum_le_sum fun i _ => (hz i).2)
  intro x hx
  rw [Finset.sum_apply]
  exact Finset.sum_le_sum fun i _ => he i x hx

theorem bound (h : Dom U (fun n x => ‖f n x‖)) (hf : ∀ n, ContinuousOn (f n) U) :
    ∃ B : ℝ, ∀ n, (eLpNorm (f n) 6 (domainMeasure U)).toReal ≤ B := by
  obtain ⟨B,H⟩ := h
  refine ⟨B,fun n => ?_⟩
  obtain ⟨z,hz,he⟩ := H n
  have le := eLpNorm_mono_ae_real (μ := domainMeasure U) (p := 6) ((hf n).aestronglyMeasurable U.isOpen.measurableSet)
    (g := z) ((ae_restrict_mem U.isOpen.measurableSet).mono (fun x hx => he x hx))
  exact (ENNReal.toReal_mono hz.1.eLpNorm_ne_top le).trans (by rw [toReal_eLpNorm]; exact hz.2)
end Dom

def MatSix (U : Domain 4) (f : ℕ → X → Mat r) :=
  ∀ a b, Dom U (fun n x => ‖f n x a b‖)

def MatSup (U : Domain 4) (f : ℕ → X → Mat r) :=
  ∀ a b, ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, x ∈ (U : Set X) → ‖f n x a b‖ ≤ B

namespace MatSix
variable {f g : ℕ → X → Mat r}

theorem add (h : MatSix U f) (k : MatSix U g) :
    MatSix U (fun n x => f n x + g n x) :=
  fun a b => ((h a b).add (k a b)).mono fun _ _ _ => norm_add_le _ _

theorem sub (h : MatSix U f) (k : MatSix U g) :
    MatSix U (fun n x => f n x - g n x) :=
  fun a b => ((h a b).add (k a b)).mono fun _ _ _ => norm_sub_le _ _

theorem neg (h : MatSix U f) : MatSix U (fun n x => -f n x) :=
  fun a b => (h a b).mono fun _ _ _ => (norm_neg _).le

theorem sum {f : D → ℕ → X → Mat r} (h : ∀ i, MatSix U (f i)) :
    MatSix U (fun n x => ∑ i, f i n x) := by
  intro a b
  apply (Dom.sum (fun i => h i a b)).mono
  intro n x _
  simp only [Matrix.sum_apply]
  exact norm_sum_le _ _

theorem mulRight (h : MatSix U f) (k : MatSup U g) :
    MatSix U (fun n x => f n x * g n x) := by
  intro a b
  choose B hb hk using fun i => k i b
  apply (Dom.sum (fun i => (h a i).scale (hb i))).mono
  intro n x hx
  simp only [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hk i n x hx) (norm_nonneg _)

theorem mulLeft (h : MatSix U f) (k : MatSup U g) :
    MatSix U (fun n x => g n x * f n x) := by
  intro a b
  choose B hb hk using fun i => k a i
  apply (Dom.sum (fun i => (h i b).scale (hb i))).mono
  intro n x hx
  simp only [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hk i n x hx) (norm_nonneg _)

theorem scale (h : MatSix U f) {c : ℕ → X → ℝ}
    (hc : ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, x ∈ (U : Set X) → ‖c n x‖ ≤ B) :
    MatSix U (fun n x => c n x • f n x) := by
  obtain ⟨B,hB,H⟩ := hc
  intro a b
  apply ((h a b).scale hB).mono
  intro n x hx
  simp only [Matrix.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right (H n x hx) (norm_nonneg _)
end MatSix
private theorem component_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : X → Covector E} {x : X} (h : DifferentiableAt ℝ A x) (i j : D) :
    fderiv ℝ (fun y => A y (vec j)) x (vec i) = fderiv ℝ A x (vec i) (vec j) :=
  congrArg (fun L : X →L[ℝ] E => L (vec i))
    (((ContinuousLinearMap.apply ℝ E (vec j)).hasFDerivAt.comp x h.hasFDerivAt).fderiv)
private def ExtendsSmoothly (c : T → X → ℝ) :=
  ∃ g : T → X → ℝ, Localization.Family full g ∧ ∀ t, EqOn (c t) (g t) ball

private theorem extendFamily {c : T → X → ℝ} (hc : Localization.Family full c) : ExtendsSmoothly c :=
  ⟨c,hc,fun _ _ _ => rfl⟩

private theorem ExtendsSmoothly.diff {c : T → X → ℝ} (h : ExtendsSmoothly c) (i : D) :
    ExtendsSmoothly (fun t => pd i (c t)) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨_,hg.deriv.post (ContinuousLinearMap.apply ℝ ℝ (vec i)).contDiff,?_⟩
  intro t y hy
  have e := pd_local (f := c t) (g := g t) hy (fun _ hz => he t hz) i
  refine e.trans ?_
  change fderiv ℝ (g t) y (vec i) = fderivWithin ℝ (g t) full y (vec i)
  rw [fderivWithin_of_mem_nhds (mem_of_superset (ball.isOpen.mem_nhds hy)
    (show (ball : Set X) ⊆ full from Metric.ball_subset_closedBall))]

private theorem fluxFamily (m : Metrics T) (i j k l : D) :
    Localization.Family full (fun t => fluxWeight m t i j k l) :=
  (weightFamily m i k).mul (Localization.invFamily m j l)

private theorem covariantFamily (m : Metrics T) (i j : D) :
    Localization.Family full (fun t y => (m.inv t y)⁻¹ i j) :=
  Localization.EntryFamily.inv (A := m.inv) (Localization.invFamily m)
    (fun t y hy => (Matrix.isUnit_iff_isUnit_det _).mpr (m.positive t y hy).det_pos.ne'.isUnit) i j

private theorem MatSix.metric [CompactSpace T] {c : T → X → ℝ} {f : ℕ → X → Mat r}
    (h : MatSix U f) (t : ℕ → T) (hs : U ≤ ball) (hc : ExtendsSmoothly c) :
    MatSix U (fun n y => c (t n) y • f n y) := by
  obtain ⟨g,hg,he⟩ := hc
  obtain ⟨B,hB⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : X) 1)).exists_bound_of_continuousOn
    hg.cont
  apply h.scale
  refine ⟨max B 0,le_max_right _ _,fun n y hy => ?_⟩
  rw [he _ (hs hy)]
  exact (hB (t n,y) ⟨trivial,Metric.ball_subset_closedBall (hs hy)⟩).trans (le_max_left _ _)

theorem forcingSix [CompactSpace T] (m : Metrics T) (t : ℕ → T) (A : ℕ → X → One r)
    (hs : U ≤ ball) (ha : ∀ n, ContDiffOn ℝ ∞ (A n) ball)
    (u : ∀ i, MatSix U (fun n => coeff (A n) i))
    (s : ∀ i, MatSup U (fun n => coeff (A n) i))
    (v : ∀ i j, MatSix U (fun n => pd i (coeff (A n) j))) (l : D) :
    MatSix U (fun n => forcing m (t n) (A n) l) := by
  have d (i j) : MatSix U (fun n y => fderiv ℝ (A n) y (vec i) (vec j)) := by
    intro a b
    apply (v i j a b).mono
    intro n y hy
    exact (congrArg (fun M : Mat r => ‖M a b‖)
      (component_d (atBall (ha n) (hs hy)) i j).symm).le
  have F (i j) : MatSix U (fun n y => field (A n) y i j) :=
    ((d i j).sub (d j i)).add (((u i).mulRight (s j)).sub ((u j).mulRight (s i)))
  have J (i j) : MatSix U (fun n => flux m (t n) (A n) i j) :=
    MatSix.sum fun k => MatSix.sum fun b =>
      (F k b).metric t hs (extendFamily (fluxFamily m i j k b))
  have P (i k b) : MatSix U (fun n => bracketDerivative (A n) i k b) :=
    (((v i b).mulLeft (s k)).add ((v i k).mulRight (s b))).sub
      (((v i k).mulLeft (s b)).add ((v i b).mulRight (s k)))
  have R (j) : MatSix U (fun n => ymError m (t n) (A n) j) := by
    refine MatSix.add (MatSix.sum fun i => MatSix.sum fun k =>
      MatSix.sum fun b => ?_) (MatSix.sum fun i => ?_)
    · have e := extendFamily (fluxFamily m i j k b)
      exact ((P i k b).metric t hs e).add ((F k b).metric t hs (e.diff i))
    · exact ((J i j).mulLeft (s i)).sub ((J i j).mulRight (s i))
  have G (i k) : MatSix U (fun n => gaugeError m (t n) (A n) i k l) := by
    have e := extendFamily (weightFamily m i k)
    exact (((v i k).metric t hs (e.diff l)).add
      ((v l k).metric t hs (e.diff i))).add
      ((u k).metric t hs ((e.diff i).diff l))
  exact (MatSix.sum fun j => (R j).metric t hs
    (extendFamily (covariantFamily m l j))).neg.sub (MatSix.sum fun i => MatSix.sum (G i))

private theorem domOfLp {f : ℕ → X → ℝ} {M : ℝ} (h : ∀ n, LpBound U 6 M (f n)) :
    Dom U (fun n x => ‖f n x‖) := by
  refine ⟨M,fun n => ⟨fun x => ‖f n x‖,⟨(h n).1.norm,?_⟩,fun _ _ => le_rfl⟩⟩
  rw [lpNorm_norm (h n).1.aestronglyMeasurable]
  exact (h n).2

private theorem pairDom {f : ℕ → X → Mat r}
    (h : ∀ i j b, Dom U (fun n x => ‖proj i j b (f n x)‖)) : MatSix U f :=
  fun i j => ((h i j true).add (h i j false)).mono fun _ _ _ =>
    Complex.norm_le_abs_re_add_abs_im _

private theorem projectLe (i j : Fin r) (b : Bool) (M : Mat r) :
    ‖proj i j b M‖ ≤ ‖M i j‖ := by
  cases b
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

section
variable [CompactSpace T] (m : Metrics T) (t : ℕ → T) (A : ℕ → X → One r)
  (hA : ∀ n, ContDiffOn ℝ ∞ (A n) ball)
  (he : ∀ n l x, x ∈ (ball : Set X) →
    GaugeCompact.principal m (t n) (A n) l x = forcing m (t n) (A n) l x)
  (hu : ∀ l, EntryBound (fun n => coeff (A n) l))
  (hf : ∀ l, EntryBound (fun n => forcing m (t n) (A n) l))
include hA he hu hf

theorem intermediate (D₀ : A056.Disk (3+1)) (V : Domain 4)
    (hd : RelativelyCompactIn (disk D₀) V) (hv : RelativelyCompactIn V ball) :
    (∀ l, MatSix (disk D₀) (fun n => coeff (A n) l)) ∧
    (∀ l, MatSup (disk D₀) (fun n => coeff (A n) l)) ∧
    ∀ k l, MatSix (disk D₀) (fun n => pd k (coeff (A n) l)) := by
  have sub : closure (disk D₀ : Set X) ⊆ (ball : Set X) :=
    hd.2.trans (subset_closure.trans hv.2)
  obtain ⟨C,H⟩ := firstGain D₀
  obtain ⟨L,G⟩ := morreySix D₀
  have aux (l : D) (i j : Fin r) (b : Bool) :
      Dom (disk D₀) (fun n x => ‖proj i j b (coeff (A n) l x)‖) ∧
      (∃ B : ℝ, ∀ n x, x ∈ (disk D₀ : Set X) → ‖proj i j b (coeff (A n) l x)‖ ≤ B) ∧
      ∀ k, Dom (disk D₀) (fun n x => ‖proj i j b (pd k (coeff (A n) l) x)‖) := by
    obtain ⟨M,hm⟩ := firstEstimate m t A hA he hu hf _ _ hd hv l i j b
    let f := fun n => proj i j b ∘ coeff (A n) l
    have sm (n) : ContDiffOn ℝ ∞ (coeff (A n) l) ball := (hA n).clm_apply contDiffOn_const
    have hs (n) : ContDiffOn ℝ ∞ (f n) ball := (proj i j b).contDiff.comp_contDiffOn (sm n)
    have gain (n) : WeakBounds (disk D₀) 6 1 (C*M) (f n) ∧
        ∀ k, LpBound (disk D₀) 6 (C*M) (pd k (f n)) := by
      obtain ⟨w,hw,hb⟩ := hm n
      exact H ((hs n).mono (subset_closure.trans sub)) hw hb
    refine ⟨domOfLp (f := f) (M := C*M) (fun n => ⟨(gain n).1.1,(gain n).1.2.1⟩),
      ⟨L*(C*M),fun n => (G ((hs n).continuousOn.mono sub) (gain n).1).1⟩,fun k => ?_⟩
    apply (domOfLp (f := fun n => pd k (f n)) (fun n => (gain n).2 k)).mono
    intro n x hx
    exact (congrArg norm (projectPartial (proj i j b) (sm n) (sub (subset_closure hx)) k)).symm.le
  refine ⟨fun l => pairDom (fun i j b => (aux l i j b).1),?_,
    fun k l => pairDom (fun i j b => (aux l i j b).2.2 k)⟩
  intro l i j
  obtain ⟨P,hP⟩ := (aux l i j true).2.1
  obtain ⟨Q,hQ⟩ := (aux l i j false).2.1
  exact ⟨max (P+Q) 0,le_max_right _ _,fun n x hx =>
    (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (hP n x hx) (hQ n x hx)).trans (le_max_left _ _))⟩

theorem finalComponent (D₁ D₀ : A056.Disk (3+1)) (V : Domain 4)
    (hi : RelativelyCompactIn (disk D₁) (disk D₀))
    (hd : RelativelyCompactIn (disk D₀) V) (hv : RelativelyCompactIn V ball)
    (l k : D) (i j : Fin r) (b : Bool) :
    ∃ C : ℝ, ∀ n x, x ∈ (disk D₁ : Set X) →
      ‖proj i j b (coeff (A n) l x)‖ ≤ C ∧
      ‖proj i j b (pd k (coeff (A n) l) x)‖ ≤ C ∧
      ∀ y ∈ (disk D₁ : Set X),
        ‖proj i j b (pd k (coeff (A n) l) x) - proj i j b (pd k (coeff (A n) l) y)‖ ≤
          C * dist x y ^ (1/3 : ℝ) := by
  have sub : RelativelyCompactIn (disk D₀) ball :=
    ⟨hd.1, hd.2.trans (subset_closure.trans hv.2)⟩
  have le : disk D₀ ≤ ball := fun _ hx => sub.2 (subset_closure hx)
  have si : closure (disk D₁ : Set X) ⊆ (ball : Set X) := hi.2.trans le
  obtain ⟨u,s,v⟩ := intermediate m t A hA he hu hf D₀ V hd hv
  have F := forcingSix m t A le hA u s v l
  let f := fun n => proj i j b ∘ forcing m (t n) (A n) l
  let a := fun n => proj i j b ∘ coeff (A n) l
  have sm (n) : ContDiffOn ℝ ∞ (coeff (A n) l) ball := (hA n).clm_apply contDiffOn_const
  have ha (n) : ContDiffOn ℝ ∞ (a n) ball := (proj i j b).contDiff.comp_contDiffOn (sm n)
  have eqn (n) : ∀ x ∈ (ball : Set X),
      (∑ d, ∑ e, weight m (t n) d e x * pd d (pd e (a n)) x) = f n x :=
    fun _ hx => scalarEquation m (t n) (hA n) l (he n l) hx (proj i j b)
  have cf (n) : ContinuousOn (f n) (disk D₀) := by
    refine ContinuousOn.mono (s := (ball : Set X)) ?_ le
    refine ContinuousOn.congr (f := fun x => ∑ d, ∑ e,
      weight m (t n) d e x * pd d (pd e (a n)) x) ?_ (fun y hy => (eqn n y hy).symm)
    exact continuousOn_finsetSum _ fun d _ => continuousOn_finsetSum _ fun e _ =>
      (smoothWeight m (t n) d e).continuousOn.mul (smoothPd (smoothPd (ha n) e) d).continuousOn
  obtain ⟨P,hP⟩ := Dom.bound (f := a) ((u l i j).mono fun _ _ _ => projectLe i j b _)
    (fun n => (ha n).continuousOn.mono le)
  obtain ⟨Q,hQ⟩ := Dom.bound (f := f) ((F i j).mono fun _ _ _ => projectLe i j b _) cf
  obtain ⟨C,hC,H⟩ := scalarInterior m 6 (by norm_num) _ _ hi sub
  have est (n) : ∃ w : W ℝ (disk D₁) 2 6, RepresentsOn (a n) w ∧ ‖w‖ ≤ C * (Q + P) := by
    have aux (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : p = 6)
        (h : ∃ w : W ℝ (disk D₁) 2 p, RepresentsOn (a n) w ∧
          ‖w‖ ≤ C * ((eLpNorm (f n) p (domainMeasure (disk D₀))).toReal +
            (eLpNorm (a n) p (domainMeasure (disk D₀))).toReal)) :
        ∃ w : W ℝ (disk D₁) 2 6, RepresentsOn (a n) w ∧ ‖w‖ ≤ C * (Q + P) := by
      subst p
      obtain ⟨w,hw,hb⟩ := h
      exact ⟨w,hw,hb.trans (mul_le_mul_of_nonneg_left (add_le_add (hQ n) (hP n)) hC)⟩
    letI : Fact (1 ≤ ENNReal.ofReal 6) := ⟨by norm_num⟩
    exact aux (ENNReal.ofReal 6) (by norm_num) (H (t n) (a n) (f n) (ha n) (eqn n))
  obtain ⟨L,G⟩ := morreySix D₁
  refine ⟨L * (C * (Q + P)),fun n x hx => ?_⟩
  obtain ⟨w,hw,hb⟩ := est n
  have z := G ((ha n).continuousOn.mono si)
    ((InteriorLp.weakBoundsRepresented hw (k := 1) (by decide)).mono hb)
  have d := G ((smoothPd (ha n) k).continuousOn.mono si)
    (partialBounds ((ha n).mono (subset_closure.trans si)) hw hb k)
  have e (y) (hy : y ∈ (disk D₁ : Set X)) :
      proj i j b (pd k (coeff (A n) l) y) = pd k (a n) y :=
    (projectPartial _ (sm n) (si (subset_closure hy)) k).symm
  rw [e x hx]
  refine ⟨z.1 x hx,d.1 x hx,fun y hy => ?_⟩
  rw [e y hy]
  exact d.2 x hx y hy
end

private theorem covectorBound (L : X →L[ℝ] E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖L (vec i)‖ ≤ B) : ‖L‖ ≤ 4 * B := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have e : ∑ i, x i • vec i = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, vec] using
      (EuclideanSpace.basisFun D ℝ).sum_repr x
  calc
    ‖L x‖ = ‖∑ i, x i • L (vec i)‖ := by
      have a := congrArg L e
      simp only [map_sum, map_smul] at a
      exact congrArg norm a.symm
    _ ≤ ∑ _i : D, B * ‖x‖ := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul (h i) (PiLp.norm_apply_le x i) (norm_nonneg _) hB
    _ = _ := by simp [D,mul_assoc]

private theorem matrixBound (M : Mat r) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j b, ‖proj i j b M‖ ≤ B) : ‖M‖ ≤ 2 * B := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h i j true) (h i j false))

private theorem assemble (A : ℕ → X → One r) (hA : ∀ n, ContDiffOn ℝ ∞ (A n) ball)
    (K : Set X) (hs : K ⊆ ball)
    (h : ∀ (l k : D) (i j : Fin r) (b : Bool), ∃ C : ℝ, ∀ n x, x ∈ K →
      ‖proj i j b (coeff (A n) l x)‖ ≤ C ∧
      ‖proj i j b (pd k (coeff (A n) l) x)‖ ≤ C ∧
      ∀ y ∈ K, ‖proj i j b (pd k (coeff (A n) l) x) - proj i j b (pd k (coeff (A n) l) y)‖ ≤
          C * dist x y ^ (1/3 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, x ∈ K → ‖A n x‖ ≤ C ∧ ‖fderiv ℝ (A n) x‖ ≤ C ∧
      ∀ y ∈ K, ‖fderiv ℝ (A n) x - fderiv ℝ (A n) y‖ ≤ C * dist x y ^ (1/6 : ℝ) := by
  choose c hc using h
  let F := fun a : D × D × Fin r × Fin r × Bool =>
    c a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  obtain ⟨M,hM⟩ := (Set.finite_range F).bddAbove
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have le (l k i j b) : c l k i j b ≤ B :=
    le_trans (hM (Set.mem_range_self (f := F) (l,k,i,j,b))) (le_max_left _ _)
  refine ⟨64*B,by positivity,fun n x hx => ?_⟩
  have eq (z) (hz : z ∈ K) (k l : D) :
      fderiv ℝ (A n) z (vec k) (vec l) = pd k (coeff (A n) l) z :=
    (component_d (atBall (hA n) (hs hz)) k l).symm
  have bd (z) (hz : z ∈ K) : ‖fderiv ℝ (A n) z‖ ≤ 32*B := by
    rw [show 32*B = 4*(4*(2*B)) by ring]
    refine covectorBound _ (by positivity) fun k => covectorBound _ (by positivity) fun l => ?_
    rw [eq z hz]
    exact matrixBound _ hB fun i j b => (hc l k i j b n z hz).2.1.trans (le l k i j b)
  refine ⟨?_,(bd x hx).trans (by linarith),fun y hy => ?_⟩
  · refine (covectorBound _ (show 0 ≤ 2*B by positivity) fun l =>
      matrixBound _ hB fun i j b => (hc l 0 i j b n x hx).1.trans (le l 0 i j b)).trans ?_
    linarith
  rcases le_total (dist x y) 1 with hxy | hxy
  · let R := dist x y ^ (1/3 : ℝ)
    have hr : 0 ≤ R := by unfold R; positivity
    have e : R ≤ dist x y ^ (1/6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy (by norm_num) (by norm_num)
    refine le_trans (b := 4*(4*(2*(B*R)))) ?_ ?_
    · refine covectorBound _ (by positivity) fun k => covectorBound _ (by positivity) fun l =>
        matrixBound _ (show 0 ≤ B*R by positivity) fun i j b => ?_
      rw [sub_apply, sub_apply, eq x hx, eq y hy, map_sub]
      exact ((hc l k i j b n x hx).2.2 y hy).trans (mul_le_mul_of_nonneg_right (le l k i j b) hr)
    exact le_trans (by nlinarith : 4*(4*(2*(B*R))) ≤ 64*B*R)
      (mul_le_mul_of_nonneg_left e (by positivity))
  exact (norm_sub_le (fderiv ℝ (A n) x) (fderiv ℝ (A n) y)).trans ((add_le_add (bd x hx) (bd y hy)).trans
    ((by linarith : 32*B + 32*B ≤ 64*B).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hxy (by norm_num : (0 : ℝ) ≤ 1/6)))))

private theorem largerDisk {K : Set X} (hc : IsCompact K) (hs : K ⊆ ball) :
    ∃ d : A056.Disk (3+1), K ⊆ (disk d : Set X) ∧ RelativelyCompactIn (disk d) ball := by
  obtain ⟨z,hz,hm⟩ := (hc.insert (0 : X)).exists_isMaxOn (insert_nonempty _ _)
    (continuous_norm.continuousOn)
  have hz' : ‖z‖ < 1 := by
    rcases hz with h|h
    · simp [h]
    · simpa only [Metric.mem_ball, dist_zero_right] using
        (show z ∈ Metric.ball (0 : X) 1 from hs h)
  obtain ⟨ρ,hρ,hr⟩ := exists_between hz'
  have hp := (norm_nonneg z).trans_lt hρ
  refine ⟨⟨by decide,0,ρ,hp⟩,?_,?_⟩
  · intro x hx
    change dist x (0 : X) < ρ
    rw [dist_zero_right]
    exact (hm (mem_insert_of_mem _ hx)).trans_lt hρ
  change IsCompact (closure (Metric.ball (0 : X) ρ)) ∧
    closure (Metric.ball (0 : X) ρ) ⊆ Metric.ball 0 1
  rw [closure_ball _ hp.ne']
  exact ⟨isCompact_closedBall _ _,Metric.closedBall_subset_ball hr⟩

theorem control : Specs.IndexGeometry.GEO12.GaugeInteriorFirst.control := by
  intro T _ _ m r t A hA he hu hf K hc hs
  obtain ⟨D₁,hK,h₁⟩ := largerDisk hc hs
  obtain ⟨D₀,hi,h₀⟩ := largerDisk h₁.1 h₁.2
  obtain ⟨D₂,hd,h₂⟩ := largerDisk h₀.1 h₀.2
  refine assemble A hA K hs fun l k i j b => ?_
  obtain ⟨C,H⟩ := finalComponent m t A hA he hu hf D₁ D₀ (disk D₂)
    ⟨h₁.1,hi⟩ ⟨h₀.1,hd⟩ h₂ l k i j b
  refine ⟨C,fun n x hx => ?_⟩
  obtain ⟨a,d,e⟩ := H n x (hK hx)
  exact ⟨a,d,fun y hy => e y (hK hy)⟩

end IndexGeometry.GEO12.GaugeInteriorFirst
