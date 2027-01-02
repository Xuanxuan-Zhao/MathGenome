import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryHodgeFlux
import MathGenome.Internal.FourierSobolev.P102.U4.DifferenceQuotientConverse

noncomputable section
open MeasureTheory Set P201Specs IndexGeometry.GEO12.InteriorLp
open scoped ENNReal NNReal
namespace IndexGeometry.GEO12.BoundaryHodge.Flux

variable {U V : Domain 4} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a v : X → ℝ} {L η M : ℝ}

theorem localInt (hv : MemLp v p (domainMeasure U)) :
    LocallyIntegrableOn v (U : Set X) volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hv.locallyIntegrable Fact.out)

def Multiplier (U : Domain 4) (η L : ℝ) (a : X → ℝ) : Prop :=
  (∀ x ∈ (U : Set X), ‖a x‖ ≤ η) ∧
  ∀ x ∈ (U : Set X), ∀ y ∈ (U : Set X), ‖a x - a y‖ ≤ L * dist x y

theorem Multiplier.cts (ha : Multiplier U η L a) (hl : 0 ≤ L) :
    ContinuousOn a (U : Set X) := by
  apply LipschitzOnWith.continuousOn (K := ⟨L,hl⟩)
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [dist_eq_norm]
    exact ha.2 x hx y hy

omit [Fact (1 ≤ p)] in
theorem boundedMul (ha : ContinuousOn a (U : Set X)) (he : 0 ≤ η)
    (hb : ∀ x ∈ (U : Set X), ‖a x‖ ≤ η) (hv : MemLp v p (domainMeasure U)) :
    LpBound U p (η * lpNorm v p (domainMeasure U)) (a*v) := by
  have hm := (ha.aemeasurable U.isOpen.measurableSet).aestronglyMeasurable.mul
    hv.aestronglyMeasurable
  have ht : ∀ᵐ x ∂domainMeasure U, ‖(a*v) x‖ ≤ η * ‖v x‖ := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
  refine ⟨hv.of_le_mul hm ht, ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm ht p)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal he] at h
  exact h

open P102.U4.DifferenceQuotient

/-- Estimate the two terms of the product difference quotient separately.
Only the sup norm of the coefficient multiplies the derivative bound. -/
theorem Multiplier.derivative (ha : Multiplier U η L a) (he : 0 ≤ η) (hl : 0 ≤ L)
    (hp : 1 < p) (ht : p ≠ ⊤) (hv : WeakBounds U p 1 M v) (i : D) :
    ∃ g : X → ℝ, LpBound U p (L * lpNorm v p (domainMeasure U) + η*M) g ∧
      distributionDerivative {i} (regularDistribution U (a*v)) = regularDistribution U g := by
  obtain ⟨d, hd, hdn, hdv⟩ := hv.2.2 {i} (by simp)
  obtain ⟨W,hW⟩ := exists_exhaustion U
  have hm := (boundedMul (ha.cts hl) he ha.1 hv.1).1
  have hM : 0 ≤ M := lpNorm_nonneg.trans hdn
  let C : ℝ≥0 := ⟨L * lpNorm v p (domainMeasure U) + η*M,
    add_nonneg (mul_nonneg hl lpNorm_nonneg) (mul_nonneg he hM)⟩
  have loc : P102.U4.DifferenceQuotient.LocallyMemLp U p (a*v) :=
    fun V hV => hm.mono_measure (Measure.restrict_mono
      (fun _ hx => hV.2 (subset_closure hx)) le_rfl)
  suffices hb : ∀ n, HasBound U (W n) i p (a*v) C by
    obtain ⟨g,_,hg,eq,hn⟩ := P102.U4.difference_quotient_converse_global
      4 (by decide) ℝ U i p hp ht _ W C loc hW hb
    exact ⟨g, ⟨hg, ENNReal.toReal_mono ENNReal.coe_ne_top hn⟩, eq⟩
  intro n
  let V := W n
  have hV := hW.2.1 n
  have sub : V ≤ U := fun _ hx => hV.2 (subset_closure hx)
  obtain ⟨ε,hε,hsub⟩ := hV.1.exists_cthickening_subset_open U.isOpen hV.2
  refine ⟨ε,hε,?_⟩
  intro t ht0 hte
  have tn := abs_pos.mp ht0
  have hN : neighborhood (V : Set X) t ⊆ (U : Set X) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    apply hsub
    apply Metric.mem_cthickening_of_dist_le _ x ε _ (subset_closure hx)
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le.trans hte.le
  let T := fun x : X => x + t • P102.U4.coordinateVector 4 i
  have hs : MapsTo T (V : Set X) (U : Set X) :=
    fun _ hx => hN (endpoint_mem_neighborhood V.isOpen hx i tn)
  refine ⟨fun x hx => hs hx, ?_⟩
  have hq := P102.U4.difference_quotient_estimate 4 (by decide) ℝ U V i t p hp.le ht tn
    hV.1 hV.2 hN v d (localInt hv.1) (localInt hd)
    (hd.mono_measure (Measure.restrict_mono hN le_rfl)) hdv
  have hqn : lpNorm (quotient v i t) p (domainMeasure V) ≤ M :=
    (ENNReal.toReal_mono hd.eLpNorm_ne_top (hq.2.trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono hN le_rfl)))).trans hdn
  have hc := (ha.cts hl).comp (show ContinuousOn T (V : Set X) from
    (continuous_id.add continuous_const).continuousOn) hs
  have h1 := boundedMul hc he (fun x hx => ha.1 _ (hs hx)) hq.1
  have hca : ContinuousOn (quotient a i t) (V : Set X) :=
    (continuousOn_const (c := t⁻¹)).smul (hc.sub ((ha.cts hl).mono sub))
  have hqa (x : X) (hx : x ∈ (V : Set X)) : ‖quotient a i t x‖ ≤ L := by
    rw [quotient, norm_smul, norm_inv, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (ha.2 _ (hs hx) x (sub hx)) (by positivity : 0 ≤ |t|⁻¹)).trans
    rw [show dist (T x) x = |t| by simp [T, dist_eq_norm, norm_smul, norm_coordinateVector],
      mul_left_comm, inv_mul_cancel₀ ht0.ne', mul_one]
  have hv' := (show LpBound U p (lpNorm v p (domainMeasure U)) v from ⟨hv.1,le_rfl⟩).restrict sub
  have h2 := boundedMul hca hl hqa hv'.1
  have eq : quotient (a*v) i t = quotient a i t * v + (a ∘ T) * quotient v i t := by
    funext x
    simp only [quotient, Pi.mul_apply, Pi.add_apply, Function.comp_apply, T, smul_eq_mul]
    ring
  rw [eq]
  have hmem := h2.1.add h1.1
  refine ⟨hmem, (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top ENNReal.coe_ne_top).mp ?_⟩
  exact (lpNorm_add_le h2.1 hp.le).trans (add_le_add
    (h2.2.trans (mul_le_mul_of_nonneg_left hv'.2 hl))
    (h1.2.trans (mul_le_mul_of_nonneg_left hqn he)))

/-- Simultaneous approximation for the four coupled equations. -/
theorem correct (hp : 1 < p) (ht : p ≠ ⊤) (sub : V ≤ U)
    {u : VectorField} {R : ℝ} (hu : ∀ i, LpBound U p R (u i)) (hm : R ≤ M)
    (step : ∀ w : VectorField, ∀ E : ℝ, E ≤ R →
      (∀ i, WeakBounds V p 1 M (w i)) → (∀ i, LpBound U p E (u i - w i)) →
      ∃ z : VectorField, (∀ i, WeakBounds V p 1 M (z i)) ∧
        ∀ i, LpBound U p (E / 2) (u i - z i)) :
    ∀ i, WeakBounds V p 1 M (u i) := by
  have hr : 0 ≤ R := lpNorm_nonneg.trans (hu 0).2
  let err := fun n : ℕ => (1/2 : ℝ)^n * R
  have app (n : ℕ) : ∃ w : VectorField, (∀ i, WeakBounds V p 1 M (w i)) ∧
      ∀ i, LpBound U p (err n) (u i - w i) := by
    induction n with
    | zero =>
      refine ⟨0, fun i => ?_, fun i => by simpa [err] using hu i⟩
      have hz : regularDistribution V (0 : X → ℝ) = 0 := by
        ext φ
        rw [P201.Weyl.regular_apply V (0 : X → ℝ) locallyIntegrableOn_zero]
        simp
      have h0 := hr.trans hm
      refine ⟨MemLp.zero, by simpa using h0, ?_⟩
      intro β _
      refine ⟨0, MemLp.zero, by simpa using h0, ?_⟩
      change distributionDerivative β (regularDistribution V (0 : X → ℝ)) = _
      rw [hz]
      exact map_zero (diffLinear V β)
    | succ n ih =>
      obtain ⟨w,hw,he⟩ := ih
      rw [show err (n+1) = err n / 2 by simp only [err, pow_succ]; ring]
      exact step w _ (mul_le_of_le_one_left hr
        (pow_le_one₀ (by norm_num) (by norm_num))) hw he
  intro i
  have h := (hu i).restrict sub
  apply closedWeakBounds hp ht ⟨h.1,h.2.trans hm⟩ (hr.trans hm) err
  · simpa [err] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1 : ℝ)/2 < 1)).mul_const R
  intro n
  obtain ⟨w,hw,he⟩ := app n
  exact ⟨w i,hw i,((he i).restrict sub).2⟩

abbrev Pair := D × D
abbrev Products := Pair → (X → ℝ) → X → ℝ

def second (U : Domain 4) (i : D) (b : Products) (u : VectorField) :=
  ∑ l : Pair, diffLinear U ({i} + {l.1}) (regularDistribution U (b l (u l.2)))

structure Control (U V : Domain 4) (p : ℝ≥0∞) (η B : ℝ) (b : Products) : Prop where
  sub : ∀ l v w, b l (v-w) = b l v - b l w
  small : ∀ l v R, LpBound U p R v → LpBound U p (η*R) (b l v)
  grad : ∀ l v R M, LpBound U p R v → WeakBounds V p 1 M v →
    ∃ g : X → ℝ, LpBound U p (B*R + η*M) g ∧
      distributionDerivative {l.1} (regularDistribution U (b l v)) = regularDistribution U g

variable {B R : ℝ} {b : Products} {u w : VectorField}

theorem regSub {f g : X → ℝ} (hf : MemLp f p (domainMeasure U)) (hg : MemLp g p (domainMeasure U)) :
    regularDistribution U (f-g) = regularDistribution U f - regularDistribution U g :=
  P201.Heat.regularDistribution_sub (localInt hf) (localInt hg)

theorem Control.subtract (hb : Control U V p η B b) (i : D)
    (hu : ∀ i, LpBound U p R (u i)) (hw : ∀ i, LpBound U p M (w i)) :
    second U i b (u-w) = second U i b u - second U i b w := by
  unfold second
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [Pi.sub_apply, hb.sub, regSub (hb.small l _ _ (hu l.2)).1 (hb.small l _ _ (hw l.2)).1, map_sub]

theorem solveError (p : ℝ≥0∞) (hp : 1 < p) (ht : p < ⊤)
    (hU : IsCompact (closure (U : Set X))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {V η B b}, Control U V p η B b →
      ∀ (i : D) (u : VectorField) (E : ℝ), (∀ j, LpBound U p E (u j)) →
      ∃ z : X → ℝ, LpBound U p (A*η*E) z ∧
        minusLap U (regularDistribution U z) = second U i b u := by
  have hr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).mpr hp
  have H := differentiatedPoisson (by decide : 1 ≤ 4) _ hr hU
  simp only [ENNReal.ofReal_toReal ht.ne] at H
  obtain ⟨C,hC,solve⟩ := H
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  refine ⟨Fintype.card Pair * C,by positivity,?_⟩
  intro V η B b hb i u E hu
  have prod (l : Pair) := hb.small l _ _ (hu l.2)
  choose z hz he using fun l => solve _ (prod l).1 ({i} + {l.1}) 0 (by simp)
  have hs := WeakBounds.sum hz
  refine ⟨∑ l, z l, ⟨hs.1,hs.2.1.trans ?_⟩, ?_⟩
  · apply (Finset.sum_le_sum (s := Finset.univ) fun l _ =>
      mul_le_mul_of_nonneg_left (prod l).2 hC).trans
    simp [mul_assoc]
  · have eq : regularDistribution U (∑ l, z l) = ∑ l, regularDistribution U (z l) :=
      P201.Heat.regularDistribution_sum _ z (fun l _ => localInt (hz l).1)
    rw [eq,map_sum]
    exact Finset.sum_congr rfl fun l _ => he l

omit [Fact (1 ≤ p)] in
theorem gain (hp : 1 < p) (ht : p < ⊤) (hVU : RelativelyCompactIn V U)
    (hU : IsCompact (closure (U : Set X))) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {η B b}, Control U V p η B b →
      ∀ (i : D) (v : X → ℝ) (w : VectorField) (R M : ℝ),
      LpBound U p R v → (∀ j, LpBound U p R (w j)) → (∀ j, WeakBounds V p 1 M (w j)) →
      ∀ (J : Type) [Fintype J] (α : J → MultiIndex 4) (f : J → X → ℝ),
      (∀ l, (α l).card ≤ 1) → (∀ l, MemLp (f l) p (domainMeasure U)) →
      minusLap U (regularDistribution U v) = second U i b w + lowSource U α f →
      WeakBounds V p 1 (H * (R + (Fintype.card Pair * (B*R + η*M) +
        ∑ l, lpNorm (f l) p (domainMeasure U)))) v := by
  have hr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).mpr hp
  have H := poissonSum (by decide : 1 ≤ 4) _ hr hVU hU
  simp only [ENNReal.ofReal_toReal ht.ne] at H
  obtain ⟨C,hC,solve⟩ := H
  refine ⟨C,hC,?_⟩
  intro η B b hb i v w R M hv hw hw' J _ α f hα hf eq
  choose g hg he using fun l : Pair => hb.grad l _ _ _ (hw l.2) (hw' l.2)
  let β : Pair ⊕ J → MultiIndex 4 := Sum.elim (fun _ => {i}) α
  let F : Pair ⊕ J → X → ℝ := Sum.elim g f
  have hβ (l) : 1 + (β l).card ≤ 2 := by
    cases l with
    | inl l => simp [β]
    | inr l => simpa [β, add_comm] using Nat.add_le_add_right (hα l) 1
  have hF (l) : MemLp (F l) p (domainMeasure U) := by
    cases l with
    | inl l => exact (hg l).1
    | inr l => exact hf l
  have hEq : minusLap U (regularDistribution U v) = lowSource U β F := by
    rw [eq]
    unfold lowSource
    rw [Fintype.sum_sum_type]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    exact (P102.U4.derivative_add 4 ℝ U {i} {l.1} _).trans
      (congrArg (distributionDerivative {i}) (he l))
  apply (solve _ β F v 1 (by decide) hβ hF hv.1 hEq).mono
  rw [Fintype.sum_sum_type]
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add hv.2
  apply add_le_add _ le_rfl
  apply (Finset.sum_le_sum (s := Finset.univ) fun l _ => (hg l).2).trans
  simp [mul_add]

theorem nearby {E : ℝ} (hv : LpBound U p R v) (h : LpBound U p E (v-a)) (he : E ≤ R) :
    LpBound U p (2*R) a := by
  have hm := hv.1.sub h.1
  rw [sub_sub_cancel] at hm
  refine ⟨hm,?_⟩
  have hb := lpNorm_le_lpNorm_add_lpNorm_sub (f := a) hv.1 Fact.out
  linarith [hv.2,h.2]

set_option maxHeartbeats 1000000 in

theorem coupled (hp : 1 < p) (ht : p < ⊤) (hVU : RelativelyCompactIn V U)
    (hU : IsCompact (closure (U : Set X))) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 < K ∧
    ∀ {b}, Control U V p η B b → ∀ {u : VectorField} {R : ℝ},
      (∀ i, LpBound U p R (u i)) →
      (∀ i, Force U p 1 R (minusLap U (regularDistribution U (u i)) - second U i b u)) →
      ∀ i, WeakBounds V p 1 (K*R) (u i) := by
  obtain ⟨A,hA,solve⟩ := solveError p hp ht hU
  obtain ⟨H,hH,improve⟩ := gain hp ht hVU hU
  let N : ℝ := Fintype.card Pair
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let η := (2*(1 + A + H*N))⁻¹
  have he : 0 < η := by unfold η; positivity
  have small : A*η ≤ 1/2 ∧ H*N*η ≤ 1/2 := by
    constructor <;> unfold η <;>
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)] <;>
      linarith [mul_nonneg hH hN]
  refine ⟨η,he,?_⟩
  intro B hB
  let K := 1 + 2*H*(3 + 2*N*B)
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,zero_lt_one.trans_le hk,?_⟩
  intro b hb u R hu eq
  have hr := lpNorm_nonneg.trans (hu 0).2
  apply correct hp ht.ne (fun _ hx => hVU.2 (subset_closure hx)) hu
    (le_mul_of_one_le_left hr hk)
  intro w E her hw herr
  have he0 := lpNorm_nonneg.trans (herr 0).2
  have hw' (i) := nearby (hu i) (herr i) her
  choose z hz heq using fun i => solve hb i (u-w) E herr
  have hz' (i) : LpBound U p (E/2) (u i - (u-z) i) := by
    rw [Pi.sub_apply, sub_sub_cancel]
    exact ⟨(hz i).1,(hz i).2.trans ((mul_le_mul_of_nonneg_right small.1 he0).trans
      (le_of_eq (by ring)))⟩
  refine ⟨u-z,?_,hz'⟩
  intro i
  obtain ⟨J,inst,α,f,hα,hf,hR,he⟩ := eq i
  have e : minusLap U (regularDistribution U ((u-z) i)) = second U i b w + lowSource U α f := by
    rw [Pi.sub_apply,regSub (hu i).1 (hz i).1,map_sub,heq,hb.subtract i hu hw',← he]
    abel
  apply (improve hb i _ w (2*R) _ (nearby (hu i) (hz' i) (by linarith))
    hw' hw J α f (fun l => by have := hα l; omega) hf e).mono
  have ha := mul_le_mul_of_nonneg_right small.2 (mul_nonneg (zero_le_one.trans hk) hr)
  have ha' := mul_le_mul_of_nonneg_left hR hH
  change H * (2*R + (N * _ + _)) ≤ _
  unfold K at ha ⊢
  linarith

open P201.Elliptic.LocalW2p (localizedSource localizedSource_memLp localizedSource_norm)

omit [Fact (1 ≤ p)] in
theorem extendBound (U : Domain 4) (hv : LpBound V p R v) :
    LpBound U p R (localizedSource V v) := by
  have h := localizedSource_memLp V p v hv.1
  refine ⟨h.mono_measure Measure.restrict_le_self,?_⟩
  apply le_trans (b := lpNorm (localizedSource V v) p volume)
  · exact ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  simpa only [← toReal_eLpNorm, localizedSource_norm] using hv.2

theorem onDomain (hv : MemLp v p (domainMeasure V)) :
    regularDistribution V (localizedSource V v) = regularDistribution V v := by
  have h := extendBound V (show LpBound V p (lpNorm v p (domainMeasure V)) v from ⟨hv,le_rfl⟩)
  apply (P102.U4.regular_injectivity 4 ℝ V _ _ (localInt h.1) (localInt hv)).mpr
  exact (ae_restrict_mem V.isOpen.measurableSet).mono fun x hx => indicator_of_mem hx v

theorem Multiplier.weak (ha : Multiplier V η L a) (he : 0 ≤ η) (hl : 0 ≤ L)
    (hp : 1 < p) (ht : p ≠ ⊤) (hv : WeakBounds V p 1 M v) (hr : LpBound V p R v) :
    WeakBounds V p 1 (L*R + η*M) (localizedSource V (a*v)) := by
  have h := boundedMul (ha.cts hl) he ha.1 hv.1
  have h' := extendBound V h
  have hb := h'.2.trans ((mul_le_mul_of_nonneg_left hv.2.1 he).trans
    (le_add_of_nonneg_left (mul_nonneg hl (lpNorm_nonneg.trans hr.2))))
  refine ⟨h'.1,hb,?_⟩
  intro α hα
  by_cases hz : α.card = 0
  · rw [Multiset.card_eq_zero.mp hz]
    exact ⟨_,h'.1,hb,P102.U4.derivative_zero 4 ℝ V _⟩
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (show α.card = 1 by omega)
  obtain ⟨g,hg,eq⟩ := ha.derivative he hl hp ht hv i
  rw [onDomain h.1]
  exact ⟨g,hg.1,hg.2.trans (add_le_add (mul_le_mul_of_nonneg_left hr.2 hl) le_rfl),eq⟩

def products (θ : SmoothCoefficient ℝ U) (a : Tensor) : Products :=
  fun l v => θ.val * localizedSource ball (a l.1 l.2 * v)

theorem control (hp : 1 < p) (ht : p ≠ ⊤) (sub : ball ≤ U)
    {θ : SmoothCoefficient ℝ U} (hs : tsupport θ.val ⊆ (ball : Set X))
    (hb : ∀ x ∈ (U : Set X), ‖θ.val x‖ ≤ 1) (hB : 0 ≤ B) (hj : JetBound U B θ)
    {a : Tensor} (ha : ∀ i j, Multiplier ball η L (a i j)) (he : 0 ≤ η) (hl : 0 ≤ L) :
    Control U ball p η (B*η + L) (products θ a) := by
  have bound (l : Pair) (v : X → ℝ) (R : ℝ) (h : LpBound U p R v) :
      LpBound U p (η*R) (localizedSource ball (a l.1 l.2 * v)) := by
    have h' := h.restrict sub
    have c := ha l.1 l.2
    have t := boundedMul (c.cts hl) he c.1 h'.1
    exact extendBound U ⟨t.1,t.2.trans (mul_le_mul_of_nonneg_left h'.2 he)⟩
  constructor
  · intro l v w
    funext x
    by_cases hx : x ∈ (ball : Set X) <;> simp [products,localizedSource,hx,mul_sub]
  · intro l v R h
    have t := bound l v R h
    have z := coefficientLp θ t.1 le_rfl zero_le_one hb
    exact ⟨z.1,z.2.trans (by rw [one_mul]; exact t.2)⟩
  · intro l v R M h hw
    have t := bound l v R h
    have weak := (ha l.1 l.2).weak he hl hp ht hw (h.restrict sub)
    obtain ⟨g,hg,eq⟩ := localizedGradientProduct sub θ hs zero_le_one hb hB hj l.1 t.1 weak
    refine ⟨g,⟨hg.1,hg.2.trans ?_⟩,eq⟩
    linarith [mul_le_mul_of_nonneg_left t.2 hB]

open P102.U4 (coefficientPartial distributionMultiplier distributionRestriction)
open P201.Elliptic.LocalW2p (restrict_derivative)

abbrev reg (U : Domain 4) (f : X → ℝ) := regularDistribution U f
abbrev der (U : Domain 4) (i : D) := diffLinear U {i}

theorem regProduct (χ : SmoothCoefficient ℝ U) (hv : MemLp v p (domainMeasure U)) :
    reg U (χ.val * v) = distributionMultiplier χ (reg U v) :=
  (localProduct Fact.out χ (q := p) (u := v) (fun _ h =>
    hv.mono_measure (Measure.restrict_mono (fun _ hx => h.2 (subset_closure hx)) le_rfl))).2

theorem cutDer (χ : SmoothCoefficient ℝ U) (hv : MemLp v p (domainMeasure U)) (i : D) :
    der U i (reg U (χ.val*v)) =
      distributionMultiplier (coefficientPartial i χ) (reg U v) +
      distributionMultiplier χ (der U i (reg U v)) := by
  rw [regProduct χ hv]
  exact P102.U4.distributionMultiplier_productRule χ _ i

theorem restDer (sub : ball ≤ U) (hv : MemLp v p (domainMeasure U)) (i : D) :
    distributionRestriction sub (der U i (reg U v)) = der ball i (reg ball v) :=
  (restrict_derivative sub _ _).trans (congrArg (distributionDerivative {i})
    (P201.Weyl.regular_restriction sub v (localInt hv)))

theorem restReg (sub : ball ≤ U) (hv : MemLp v p (domainMeasure U)) :
    distributionRestriction sub (reg U v) = reg ball v :=
  P201.Weyl.regular_restriction sub v (localInt hv)

theorem derForce {T : Distribution ℝ U} (i : D) (h : Force U p 2 R T) :
    Force U p 1 R (der U i T) := by
  obtain ⟨g,hg,rfl⟩ := h.toRegular
  exact Force.single hg {i} (by simp)

def rot (U : Domain 4) (u : VectorField) (i j : D) :=
  der U i (reg U (u j)) - der U j (reg U (u i))

def cod (U : Domain 4) (u : VectorField) :=
  -(∑ j, der U j (reg U (u j)))

def cut (χ : SmoothCoefficient ℝ U) (u : VectorField) : VectorField :=
  fun i => χ.val * u i

theorem cutRot {χ : SmoothCoefficient ℝ U} (sub : ball ≤ U)
    (hs : tsupport χ.val ⊆ (ball : Set X)) (hB : 0 ≤ B) (hj : JetBound U B χ)
    (hu : ∀ i, LpBound U p R (u i)) (i j : D) (hv : LpBound U p R v)
    (eq : rot ball u i j = reg ball v) :
    Force U p 2 (B*R + (B*R+B*R)) (rot U (cut χ u) i j) := by
  have h : distributionMultiplier χ (rot U u i j) = distributionMultiplier χ (reg U v) := by
    apply supportedProductCongr sub χ hs
    change distributionRestriction sub (rot U u i j) = distributionRestriction sub (reg U v)
    unfold rot
    rw [map_sub,restDer sub (hu j).1,restDer sub (hu i).1,restReg sub hv.1]
    exact eq
  unfold rot at h ⊢
  rw [map_sub] at h
  unfold cut
  rw [cutDer χ (hu j).1,cutDer χ (hu i).1]
  rw [show ∀ a b c d : Distribution ℝ U, a+b-(c+d) = (b-d)+(a+ -c) by
    intros; abel, h]
  exact (Force.multiply hB (b := χ) (fun x hx => by simpa using hj x hx 0 (by decide))
    hv le_rfl).add ((Force.multiply hB (hj.partial i) (hu j) le_rfl).add
      (Force.multiply hB (hj.partial j) (hu i) le_rfl).neg)

theorem cutCod {χ : SmoothCoefficient ℝ U} (sub : ball ≤ U)
    (hs : tsupport χ.val ⊆ (ball : Set X)) (hB : 0 ≤ B) (hj : JetBound U B χ)
    (hu : ∀ i, LpBound U p R (u i)) (hv : LpBound U p R v)
    (eq : cod ball u = reg ball v) :
    Force U p 2 (B*R + Fintype.card D * (B*R)) (cod U (cut χ u)) := by
  have h : distributionMultiplier χ (cod U u) = distributionMultiplier χ (reg U v) := by
    apply supportedProductCongr sub χ hs
    change distributionRestriction sub (cod U u) = distributionRestriction sub (reg U v)
    unfold cod
    rw [map_neg,map_sum,restReg sub hv.1]
    simp_rw [restDer sub (hu _).1]
    exact eq
  unfold cod at h ⊢
  rw [map_neg,map_sum] at h
  unfold cut
  simp_rw [cutDer χ (hu _).1]
  rw [Finset.sum_add_distrib,neg_add_rev,h]
  exact (Force.multiply hB (b := χ) (fun x hx => by simpa using hj x hx 0 (by decide))
    hv le_rfl).add (Force.sum (fun i => Force.multiply hB (hj.partial i) (hu i) le_rfl)).neg

theorem hodge (U : Domain 4) (u : VectorField) (i : D) :
    minusLap U (reg U (u i)) =
      der U i (cod U u) + ∑ j, der U j (rot U u i j) := by
  have comm (j : D) (T : Distribution ℝ U) :
      der U j (der U i T) = der U i (der U j T) :=
    (P102.U4.derivative_add 4 ℝ U {j} {i} T).symm.trans
      ((congrArg (fun β => distributionDerivative β T) (add_comm _ _)).trans
        (P102.U4.derivative_add 4 ℝ U {i} {j} T))
  have diag (j : D) (T : Distribution ℝ U) :
      der U j (der U j T) = diffLinear U {j,j} T :=
    (P102.U4.derivative_add 4 ℝ U {j} {j} T).symm
  simp only [rot,cod,map_neg,map_sum,map_sub,diag,Finset.sum_sub_distrib,
    minusLap,LinearMap.neg_apply,LinearMap.sum_apply]
  simp_rw [comm]
  abel

theorem residual (i : D)
    (eq : ∀ j, reg U (w j) - reg U (u j) = ∑ k, reg U (b (j,k) (u k))) :
    minusLap U (reg U (u i)) - second U i b u =
      der U i (cod U w) + ∑ j, der U j (rot U u i j) := by
  have h : der U i (cod U u - cod U w) = second U i b u := by
    unfold cod second
    rw [neg_sub_neg,← Finset.sum_sub_distrib,Fintype.sum_prod_type]
    simp_rw [← map_sub,eq,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    exact (P102.U4.derivative_add 4 ℝ U {i} {j} _).symm
  rw [map_sub] at h
  rw [hodge,← h]
  abel

def extField (u : VectorField) : VectorField := fun i => localizedSource ball (u i)
def dev (A : Coeff) : Tensor := fun i j x => A x i j - (1 : Matrix D D ℝ) i j

variable {A : Coeff} {F : Tensor} {h : X → ℝ}

theorem Admissible.mult (ha : Admissible A η L) (i j : D) :
    Multiplier ball η L (dev A i j) := by
  refine ⟨ha.2.2 i j,?_⟩
  intro x hx y hy
  unfold dev
  rw [sub_sub_sub_cancel_right]
  exact ha.2.1 i j x hx y hy

theorem fluxBound (ha : Admissible A η L) (he : 0 ≤ η) (hl : 0 ≤ L)
    (hu : ∀ i, LpBound ball p R (u i)) (i : D) :
    LpBound ball p (Fintype.card D * ((η+1)*R)) (flux A u i) := by
  have entry (j : D) : LpBound ball p ((η+1)*R) ((fun x => A x i j) * u j) := by
    have hc : ContinuousOn (fun x => A x i j) (ball : Set X) := by
      apply LipschitzOnWith.continuousOn (K := ⟨L,hl⟩)
      exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [dist_eq_norm]
        exact ha.2.1 i j x hx y hy
    have hb (x : X) (hx : x ∈ (ball : Set X)) : ‖A x i j‖ ≤ η+1 := by
      have ht := norm_le_norm_sub_add (A x i j) ((1 : Matrix D D ℝ) i j)
      exact ht.trans (add_le_add (ha.2.2 i j x hx) (by simp [Matrix.one_apply]; split <;> simp))
    have ht := boundedMul hc (by positivity : 0 ≤ η+1) hb (hu j).1
    exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left (hu j).2 (by positivity))⟩
  rw [show flux A u i = ∑ j, (fun x => A x i j) * u j by ext x; simp [flux]]
  refine ⟨memLp_finsetSum' _ (fun j _ => (entry j).1),?_⟩
  apply (lpNorm_sum_le (fun j _ => (entry j).1) Fact.out).trans
  apply (Finset.sum_le_sum fun j _ => (entry j).2).trans
  simp

theorem evalDer (hv : MemLp v p μ) (φ : Test ℝ ball) (i : D) :
    der ball i (reg ball (localizedSource ball v)) φ =
      -(∫ x, v x * partialAt φ i x ∂μ) := by
  change distributionDerivative {i} (regularDistribution ball _) φ = _
  rw [onDomain hv,Frame.derivativeTest,P102.U4.regular_pairing 4 ℝ ball v (localInt hv),
    P102.U4.testPartialWord_coe]
  rfl

theorem Curl.eqn (hu : ∀ i, MemLp (u i) p μ) (hF : ∀ i j, MemLp (F i j) p μ)
    (hc : Curl ball u F) (i j : D) :
    rot ball (extField u) i j = reg ball (localizedSource ball (F i j)) := by
  unfold rot extField
  rw [show reg ball (localizedSource ball (F i j)) = reg ball (F i j) from onDomain (hF i j)]
  ext φ
  rw [sub_apply,evalDer (hu j),evalDer (hu i)]
  change _ = regularDistribution ball (F i j) φ
  rw [P102.U4.regular_pairing 4 ℝ ball _ (localInt (hF i j)),hc]
  ring

theorem Div.eqn (hu : ∀ i, MemLp (flux A u i) p μ) (hh : MemLp h p μ)
    (hd : Div ball A u h) :
    cod ball (extField (flux A u)) = reg ball (localizedSource ball h) := by
  unfold cod extField
  rw [show reg ball (localizedSource ball h) = reg ball h from onDomain hh]
  ext φ
  rw [neg_apply,sum_apply]
  change _ = regularDistribution ball h φ
  rw [P102.U4.regular_pairing 4 ℝ ball _ (localInt hh),hd]
  simp_rw [evalDer (hu _),Finset.sum_neg_distrib,neg_neg]

theorem expansion {χ θ : SmoothCoefficient ℝ U}
    (same : ∀ x, χ.val x ≠ 0 → θ.val x = 1) (A : Coeff) (u : VectorField) (j : D) :
    cut χ (extField (flux A u)) j - cut χ (extField u) j =
      ∑ k, products θ (dev A) (j,k) (cut χ (extField u) k) := by
  ext x
  by_cases hx : x ∈ (ball : Set X)
  · by_cases hc : χ.val x = 0
    · simp [cut,products,localizedSource,hx,hc]
    simp only [cut,extField,Pi.sub_apply,Pi.mul_apply,localizedSource,indicator_of_mem hx,
      flux,products,dev,Finset.sum_apply,same x hc,one_mul]
    simp only [sub_mul,Finset.sum_sub_distrib,Matrix.one_apply,ite_mul,zero_mul,one_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp [cut,extField,products,localizedSource,hx]

omit [Fact (1 ≤ p)] in
theorem cutBound {χ : SmoothCoefficient ℝ U} (hc : ∀ x ∈ (U : Set X), ‖χ.val x‖ ≤ 1)
    (hu : ∀ i, LpBound U p R (u i)) (i : D) : LpBound U p R (cut χ u i) := by
  have t := coefficientLp χ (hu i).1 le_rfl zero_le_one hc
  exact ⟨t.1,t.2.trans (by rw [one_mul]; exact (hu i).2)⟩

theorem expansionReg {χ θ : SmoothCoefficient ℝ U}
    (same : ∀ x, χ.val x ≠ 0 → θ.val x = 1)
    (hc : ∀ x ∈ (U : Set X), ‖χ.val x‖ ≤ 1)
    (hb : Control U ball p η B (products θ (dev A)))
    (hu : ∀ i, LpBound U p R (extField u i))
    (hw : ∀ i, LpBound U p R (extField (flux A u) i)) (j : D) :
    reg U (cut χ (extField (flux A u)) j) - reg U (cut χ (extField u) j) =
      ∑ k, reg U (products θ (dev A) (j,k) (cut χ (extField u) k)) := by
  unfold reg
  rw [← regSub (cutBound hc hw j).1 (cutBound hc hu j).1,expansion same]
  exact P201.Heat.regularDistribution_sum _ _ (fun k _ =>
    localInt (hb.small (j,k) _ _ (cutBound hc hu k)).1)

abbrev outer := innerBall 2
theorem nested : RelativelyCompactIn ball outer :=
  ⟨Metric.isBounded_ball.isCompact_closure,
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by norm_num))⟩
theorem outerCompact : IsCompact (closure (outer : Set X)) :=
  Metric.isBounded_ball.isCompact_closure
theorem inside : ball ≤ outer := fun _ hx => nested.2 (subset_closure hx)

structure Window (r s : ℝ) where
  χ : SmoothCoefficient ℝ outer
  B : ℝ
  pos : 0 ≤ B
  jet : JetBound outer B χ
  small : ∀ x ∈ (outer : Set X), ‖χ.val x‖ ≤ 1
  supp : tsupport χ.val ⊆ (innerBall s : Set X)
  one : ∀ x ∈ (innerBall r : Set X), χ.val x = 1

theorem window {r s : ℝ} (hr : 0 < r) (hs : r < s) : Nonempty (Window r s) := by
  obtain ⟨t,hrt,hts⟩ := exists_between hs
  let ψ : ContDiffBump (0 : X) := ⟨r,t,hr,hrt⟩
  let χ : SmoothCoefficient ℝ outer := ⟨ψ,ψ.contDiff.contDiffOn⟩
  have bound (m : ℕ) : ∃ C : ℝ, ∀ x ∈ closure (outer : Set X),
      ‖iteratedFDeriv ℝ m χ.val x‖ ≤ C := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) χ.val := ψ.contDiff
    exact outerCompact.exists_bound_of_continuousOn
      ((hc.continuous_iteratedFDeriv (m := m) (by simp)).continuousOn)
  choose C hC using bound
  refine ⟨χ,max 0 (max (C 0) (max (C 1) (C 2))),le_max_left _ _,?_,?_,?_,?_⟩
  · intro x hx m hm
    apply (hC m x (subset_closure hx)).trans
    interval_cases m <;> simp
  · intro x _
    change ‖ψ x‖ ≤ 1
    rw [Real.norm_of_nonneg ψ.nonneg]
    exact ψ.le_one
  · change tsupport ψ ⊆ _
    rw [ψ.tsupport_eq]
    exact Metric.closedBall_subset_ball hts
  · exact fun x hx => ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

omit [Fact (1 ≤ p)] in
theorem weaken {S : ℝ} (hv : LpBound U p R v) (le : R ≤ S) : LpBound U p S v :=
  ⟨hv.1,hv.2.trans le⟩

def boundsFactor (η : ℝ) := 1 + (Fintype.card D : ℝ) * (η+1)

theorem dataBounds (ha : Admissible A η L) (he : 0 ≤ η) (hl : 0 ≤ L)
    (hu : ∀ i, MemLp (u i) p μ) (hF : ∀ i j, MemLp (F i j) p μ) (hh : MemLp h p μ) :
    let R := boundsFactor η * size p u F h
    (∀ i, LpBound ball p R (u i)) ∧ (∀ i j, LpBound ball p R (F i j)) ∧
    LpBound ball p R h ∧ (∀ i, LpBound ball p R (flux A u i)) := by
  let S := size p u F h
  have hn : 0 ≤ lpNorm h p μ := lpNorm_nonneg
  have h1 : 0 ≤ ∑ i, lpNorm (u i) p μ := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have h2 (i) : 0 ≤ ∑ j, lpNorm (F i j) p μ := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have h3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => h2 i
  have hs : 0 ≤ S := add_nonneg (add_nonneg h1 h3) hn
  have hle : S ≤ boundsFactor η * S :=
    le_mul_of_one_le_left hs (le_add_of_nonneg_right (by positivity))
  have hb (i) : LpBound ball p S (u i) :=
    ⟨hu i,(Finset.single_le_sum (fun _ _ => lpNorm_nonneg) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_right h3).trans (le_add_of_nonneg_right hn))⟩
  refine ⟨fun i => weaken (hb i) hle,?_,⟨hh,(le_add_of_nonneg_left
    (add_nonneg h1 h3)).trans hle⟩,?_⟩
  · intro i j
    refine ⟨hF i j,le_trans ?_ hle⟩
    apply le_trans _ ((le_add_of_nonneg_left h1).trans (le_add_of_nonneg_right hn))
    apply le_trans _ (Finset.single_le_sum (fun i _ => h2 i) (Finset.mem_univ i))
    exact Finset.single_le_sum (fun _ _ => lpNorm_nonneg) (Finset.mem_univ j)
  · intro i
    apply weaken (fluxBound ha he hl hb i)
    unfold boundsFactor
    rw [add_mul 1,one_mul,mul_assoc]
    exact le_add_of_nonneg_left hs

def cost (B : ℝ) := 1 + (B + Fintype.card D * B) + Fintype.card D * (B + (B+B))

/-- After removing the double divergence, the remaining source requires only
one distributional derivative of Lp functions. -/
theorem localForcing {r s : ℝ} (χ : Window r s) (θ : Window s 1) (hs : s < 1)
    (hb : Control outer ball p η B (products θ.χ (dev A)))
    (hu : ∀ i, LpBound ball p R (u i)) (hF : ∀ i j, LpBound ball p R (F i j))
    (hh : LpBound ball p R h) (hw : ∀ i, LpBound ball p R (flux A u i))
    (hc : Curl ball u F) (hd : Div ball A u h) (i : D) :
    let v := cut χ.χ (extField u)
    Force outer p 1 (cost χ.B * R)
      (minusLap outer (reg outer (v i)) - second outer i (products θ.χ (dev A)) v) := by
  have same (x) (hx : χ.χ.val x ≠ 0) := θ.one x (χ.supp (subset_tsupport _ hx))
  have support : tsupport χ.χ.val ⊆ (ball : Set X) :=
    χ.supp.trans (Metric.ball_subset_ball hs.le)
  have h1 (j) := extendBound outer (hu j)
  have h2 (j) := extendBound outer (hw j)
  have h3 (j) := cutRot inside support χ.pos χ.jet (u := extField u) h1 i j
    (extendBound outer (hF i j)) (Curl.eqn (fun l => (hu l).1) (fun l k => (hF l k).1) hc i j)
  have h4 := cutCod inside support χ.pos χ.jet (u := extField (flux A u)) h2
    (extendBound outer hh) (Div.eqn (fun l => (hw l).1) hh.1 hd)
  dsimp only
  rw [residual i (expansionReg same χ.small hb h1 h2)]
  apply ((derForce i h4).add (Force.sum fun j => derForce j (h3 j))).mono
  unfold cost
  linarith [lpNorm_nonneg.trans hh.2]

abbrev First := P102.U4.SobolevIndex 4 1

theorem representative (hv : WeakBounds V p 1 M v) :
    ∃ w : W ℝ V 1 p, (P102.U4.sobolevUnderlying w : X → ℝ) =ᵐ[domainMeasure V] v ∧
      ‖w‖ ≤ Fintype.card First * M := by
  choose g hg hn he using fun α : First => hv.2.2 α.val α.property
  have same (f : X → ℝ) (hf : MemLp f p (domainMeasure V)) :
      regularDistribution V (hf.toLp f) = regularDistribution V f :=
    (P102.U4.regular_injectivity 4 ℝ V _ _
      (localInt (Lp.memLp (hf.toLp f))) (localInt hf)).mpr hf.coeFn_toLp
  have hd (α : First) :
      distributionDerivative α.val (regularDistribution V (hv.1.toLp v)) =
        regularDistribution V ((hg α).toLp (g α)) := by
    rw [same,same,he]
  have hmem : hv.1.toLp v ∈ Set.range (@P102.U4.sobolevUnderlying 4 ℝ _ V 1 p _) := by
    rw [P102.U4.sobolev_range]
    exact fun α hα => ⟨_, hd ⟨α,hα⟩⟩
  obtain ⟨w,hw⟩ := hmem
  refine ⟨w,by rw [hw]; exact hv.1.coeFn_toLp,?_⟩
  rw [P102.U4.sobolev_norm V 1 p]
  apply le_trans (b := ∑ _ : First, M) _ (by simp)
  apply Finset.sum_le_sum
  intro α _
  have e := hd α
  rw [← hw] at e
  rw [← P102.U4.sobolev_derivative_unique V 1 p w α _ e,Lp.norm_toLp,toReal_eLpNorm]
  exact hn α

/-- The Poisson estimates use fixed radii 1 and 2. The two cutoffs are chosen
after the smallness threshold and depend on the requested interior radius. -/
theorem interior : Specs.IndexGeometry.GEO12.BoundaryHodge.Flux.interior := by
  intro p inst hp ht
  obtain ⟨η,he,solve⟩ := coupled hp ht nested outerCompact
  refine ⟨η,he,?_⟩
  intro L r hl hr hr1
  obtain ⟨s,hrs,hs⟩ := exists_between hr1
  obtain ⟨χ⟩ := window hr hrs
  obtain ⟨θ⟩ := window (hr.trans hrs) hs
  obtain ⟨K,hK,estimate⟩ := solve (θ.B*η+L) (add_nonneg (mul_nonneg θ.pos he.le) hl)
  have hc : 1 ≤ cost χ.B := by
    have := χ.pos
    unfold cost
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hfac : 0 < boundsFactor η := by unfold boundsFactor; positivity
  have hcost := zero_lt_one.trans_le hc
  let C := (Fintype.card D : ℝ) * Fintype.card First * K * cost χ.B * boundsFactor η
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by positivity,?_⟩
  intro A u F h ha hu hF hh curl div
  obtain ⟨h1,h2,h3,h4⟩ := dataBounds ha he.le hl hu hF hh
  let R := boundsFactor η * size p u F h
  have hR : 0 ≤ R := lpNorm_nonneg.trans h3.2
  have hb := control hp ht.ne inside θ.supp θ.small θ.pos θ.jet ha.mult he.le hl
  let v := cut χ.χ (extField u)
  have hv (i) : LpBound outer p (cost χ.B * R) (v i) :=
    weaken (cutBound χ.small (u := extField u) (fun j => extendBound outer (h1 j)) i)
      (le_mul_of_one_le_left hR hc)
  have hw := estimate hb hv (localForcing χ θ hs hb h1 h2 h3 h4 curl div)
  have sub : innerBall r ≤ ball := Metric.ball_subset_ball hr1.le
  choose w rep bound using fun i => representative ((hw i).restrict sub)
  refine ⟨w,?_,?_⟩
  · intro i
    apply (rep i).trans
    filter_upwards [ae_restrict_mem (innerBall r).isOpen.measurableSet] with x hx
    change χ.χ.val x * localizedSource ball (u i) x = _
    rw [χ.one x hx,one_mul]
    exact indicator_of_mem (sub hx) _
  · apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hsize : 0 ≤ size p u F h := nonneg_of_mul_nonneg_right hR hfac
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hsize)
    unfold C R
    exact le_of_eq (by ring)

end IndexGeometry.GEO12.BoundaryHodge.Flux
