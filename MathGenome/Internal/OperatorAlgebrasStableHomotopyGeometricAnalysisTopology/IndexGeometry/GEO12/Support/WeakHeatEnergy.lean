import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Distributions.ConvolutionEndpointBounds
import Mathlib.MeasureTheory.Measure.Haar.Unique
import MathGenome.Internal.FourierSobolev.P102.U2.ApproximateIdentities
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakHeatEnergy
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L1Space.Integrable

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace IndexGeometry.GEO12.Support.WeakHeat
open Specs.IndexGeometry.GEO12.WeakHeat

variable {n : ℕ} {Q : Cylinder n} {u v w : Scalar n}

variable {U V : Set (Point n)}
variable {L : Set (Point n)} {P : Operator n} {lam : ℝ}
def Test (Q : Cylinder n) (φ : Scalar n) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ interior Q.region

def Solves (Q : Cylinder n) (J : Law n) :=
  ∀ φ, Test Q φ → Integrable (J.pair φ) ∧ (∫ x, J.pair φ x) = 0

def diff (a : Point n) (h : ℝ) (v : Scalar n) : Scalar n :=
  fun z => (v (z + a) - v z) / h

def Law.diffQuot (J : Law n) (a : Point n) (h : ℝ) : Law n :=
  ⟨diff a h J.p,fun i => diff a h (J.q i),diff a h J.r⟩

theorem Solves.diffQuot {J : Law n} (hs : Solves Q J) {D : Cylinder n}
    (a : Point n) (h : ℝ) (h0 : interior D.region ⊆ interior Q.region)
    (ha : ∀ z ∈ interior D.region, z + a ∈ interior Q.region) :
    Solves D (J.diffQuot a h) := by
  let : Measure.IsAddRightInvariant (volume : Measure (Point n)) := by
    change Measure.IsAddRightInvariant ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
    infer_instance
  intro φ hφ
  let ψ := φ ∘ (fun z => z - a)
  have ht : Test Q ψ := by
    refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const),
      hφ.2.1.comp_homeomorph (Homeomorph.subRight a), ?_⟩
    intro z hz
    have hz' : z - a ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (continuous_id.sub (continuous_const (y := a))) hz
    simpa using ha _ (hφ.2.2 hz')
  obtain ⟨hp,ep⟩ := hs ψ ht
  obtain ⟨hq,eq⟩ := hs φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans h0⟩
  have hd (z : Point n) : fderiv ℝ ψ (z+a) = fderiv ℝ φ z := by
    have hy := (hasFDerivAt_id (𝕜 := ℝ) (z+a)).sub_const a
    have hy' := ((hφ.1.differentiable (by simp)) (id (z+a)-a)).hasFDerivAt
    simpa [ψ,Function.comp_def] using (hy'.comp (z+a) hy).fderiv
  have e : (J.diffQuot a h).pair φ =
      fun z => (J.pair ψ (z+a) - J.pair φ z) / h := by
    funext z
    have hz : ψ (z+a) = φ z := by simp [ψ]
    simp only [Law.diffQuot,Law.pair,diff,dx,dt,hd,hz,div_mul_eq_mul_div,
      sub_mul,← Finset.sum_div,Finset.sum_sub_distrib]
    ring
  rw [e]
  refine ⟨((hp.comp_add_right a).sub hq).div_const h, ?_⟩
  rw [integral_div,integral_sub (hp.comp_add_right a) hq,integral_add_right_eq_self,ep,eq]
  simp

def LocalL1 (Q : Cylinder n) (v : Scalar n) :=
  ∀ K : Set (Point n), IsCompact K → K ⊆ Q.region → IntegrableOn v K

theorem energy_local (hu : Energy Q u) : LocalL1 Q u := by
  intro K hK hs
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  exact (hu K hK hs).integrable (by simp)

theorem mul_local {K : Set (Point n)} (hK : IsCompact K)
    (hu : IntegrableOn u K) (hv : ContinuousOn v K) :
    IntegrableOn (fun z => u z * v z) K := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hv
  exact Integrable.mul_bdd hu (hv.aestronglyMeasurable hK.measurableSet)
    ((ae_restrict_mem hK.measurableSet).mono hC)

theorem solves_of_local {J : Law n} (hp : LocalL1 Q J.p)
    (hq : ∀ i, LocalL1 Q (J.q i)) (hr : LocalL1 Q J.r)
    (he : ∀ φ, Test Q φ → (∫ z in Q.region, J.pair φ z) = 0) : Solves Q J := by
  intro φ ht
  have hc : IsCompact (tsupport φ) := ht.2.1
  have hs : tsupport φ ⊆ Q.region := ht.2.2.trans interior_subset
  have hz (x : Point n) (hx : x ∉ tsupport φ) : J.pair φ x = 0 := by
    have hd : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (tsupport_fderiv_subset ℝ h))
    simp [Law.pair, dt, dx, hd, image_eq_zero_of_notMem_tsupport hx]
  have hd (a : Point n) : ContinuousOn (fun z => fderiv ℝ φ z a) (tsupport φ) :=
    ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  constructor
  · apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ) _ hz
    exact ((mul_local hc (hp _ hc hs) (hd (0,1))).add
      (integrable_finsetSum Finset.univ fun i _ =>
        mul_local hc (hq i _ hc hs) (hd (Pi.single i 1,0)))).add
        (mul_local hc (hr _ hc hs) ht.1.continuous.continuousOn)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Q.region) (fun x hx => hz x (fun h => hx (hs h)))]
    exact he φ ht

def heatLaw (P : Operator n) (f u : Scalar n) (g : Fin n → Scalar n) : Law n where
  p := u
  q i z := -(∑ j, P.A i j z * g j z)
  r z := (∑ i, P.B i z * g i z) + P.c z * u z + f z

def gradientLaw (u : Scalar n) (g : Fin n → Scalar n) (i : Fin n) : Law n where
  p := 0
  q j := if j = i then u else 0
  r := g i

theorem weak_laws {f : Scalar n} (hp : Parabolic Q P lam) (hu : Weak Q P f u) :
    ∃ g : Fin n → Scalar n, (∀ i, Energy Q (g i)) ∧
      (∀ i, Solves Q (gradientLaw u g i)) ∧ Solves Q (heatLaw P f u g) := by
  obtain ⟨hf,he,g,hg,h⟩ := hu
  have h0 : LocalL1 Q 0 := fun _ _ _ => integrable_zero _ _ _
  refine ⟨g,hg,fun i => solves_of_local h0 ?_ (energy_local (hg i)) ?_,
    solves_of_local (energy_local he) ?_ ?_ ?_⟩
  · intro j
    simp only [gradientLaw]
    split
    · exact energy_local he
    · exact h0
  · intro φ ht
    simpa [Law.pair,gradientLaw,ite_apply,ite_mul] using (h φ ht.1 ht.2.1 ht.2.2).1 i
  · intro i K hc hs
    apply Integrable.neg
    apply integrable_finsetSum
    intro j _
    simp only [mul_comm (P.A i j _)]
    exact mul_local hc (energy_local (hg j) K hc hs) ((hp.2.1 i j).continuousOn.mono hs)
  · intro K hc hs
    simp only [heatLaw, mul_comm (P.c _), mul_comm (P.B _ _)]
    exact ((integrable_finsetSum Finset.univ fun i _ =>
      mul_local hc (energy_local (hg i) K hc hs) ((hp.2.2.1 i).continuousOn.mono hs)).add
        (mul_local hc (energy_local he K hc hs) (hp.2.2.2.1.continuousOn.mono hs))).add
          ((hf.continuousOn.mono hs).integrableOn_compact hc)
  · intro φ ht
    simpa [Law.pair,heatLaw,neg_mul,Finset.sum_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
      using (h φ ht.1 ht.2.1 ht.2.2).2

/-- Keep the principal coefficients at z and put their increments on the
translated first derivatives. This convention keeps ellipticity unchanged. -/
def incrementLaw (P : Operator n) (f u : Scalar n) (g : Fin n → Scalar n)
    (a : Point n) (h : ℝ) : Law n where
  p := diff a h u
  q i z := -(∑ j, (P.A i j z * diff a h (g j) z +
    diff a h (P.A i j) z * g j (z+a)))
  r z := (∑ i, (P.B i z * diff a h (g i) z + diff a h (P.B i) z * g i (z+a))) +
    (P.c z * diff a h u z + diff a h P.c z * u (z+a)) + diff a h f z

theorem product_difference (a : Point n) (h : ℝ) (b v : Scalar n) (z : Point n) :
    b z * diff a h v z + diff a h b z * v (z+a) =
      (b (z+a) * v (z+a) - b z * v z) / h := by
  unfold diff
  ring

theorem heat_difference (a : Point n) (h : ℝ) (f : Scalar n) (g : Fin n → Scalar n) :
    (heatLaw P f u g).diffQuot a h = incrementLaw P f u g a h := by
  unfold Law.diffQuot incrementLaw heatLaw
  congr 1
  · funext i z
    simp only [product_difference, ← Finset.sum_div, Finset.sum_sub_distrib]
    unfold diff
    ring
  · funext z
    simp only [product_difference, ← Finset.sum_div, Finset.sum_sub_distrib]
    unfold diff
    ring

theorem weak_difference {f : Scalar n} (hp : Parabolic Q P lam) (hu : Weak Q P f u) :
    ∃ g : Fin n → Scalar n, (∀ i, Energy Q (g i)) ∧
      ∀ (D : Cylinder n) (a : Point n) (h : ℝ),
      interior D.region ⊆ interior Q.region →
      (∀ z ∈ interior D.region, z + a ∈ interior Q.region) →
      (∀ i, Solves D (gradientLaw (diff a h u) (fun j => diff a h (g j)) i)) ∧
      Solves D (incrementLaw P f u g a h) := by
  obtain ⟨g,hg,hg',he⟩ := weak_laws hp hu
  refine ⟨g,hg,fun D a h h0 ha => ⟨fun i => ?_,?_⟩⟩
  · have e : (gradientLaw u g i).diffQuot a h =
        gradientLaw (diff a h u) (fun j => diff a h (g j)) i := by
      have hzero : diff a h 0 = 0 := by ext; simp [diff]
      simp only [Law.diffQuot,gradientLaw,hzero]
      congr 1
      funext j
      split <;> simp [hzero]
    rw [← e]
    exact (hg' i).diffQuot a h h0 ha
  · rw [← heat_difference]
    exact he.diffQuot a h h0 ha

/-- Terms paired with the weighted gradient after testing with η²w.
H is the additional flux, d the spatial derivative of η. -/
def cross (P : Operator n) (z : Point n) (w η : ℝ) (d H : Fin n → ℝ) (j : Fin n) :=
  η * H j + 2 * w * (∑ i, P.A i j z * d i) - η * w * P.B j z

def tested (P : Operator n) (z : Point n) (w η : ℝ) (d H G : Fin n → ℝ) (s : ℝ) :=
  (∑ i, ((∑ j, P.A i j z * G j) + H i) * (η^2 * G i + 2 * η * w * d i)) -
    η^2 * w * ((∑ j, P.B j z * G j) + P.c z * w + s)

theorem tested_expand (P : Operator n) (z : Point n) (w η : ℝ) (d H G : Fin n → ℝ) (s : ℝ) :
    tested P z w η d H G s =
      η^2 * (∑ i, ∑ j, P.A i j z * G j * G i) +
      (∑ j, (η * G j) * cross P z w η d H j) +
      (∑ i, 2 * η * w * d i * H i) - η^2 * w * (P.c z * w + s) := by
  have swap :
      (∑ i, (∑ j, P.A i j z * G j) * (2 * η * w * d i)) =
      ∑ j, η * G j * (2 * w * (∑ i, P.A i j z * d i)) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  unfold tested cross
  simp only [add_mul,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [swap]
  simp only [Finset.sum_mul,Finset.mul_sum]
  simp only [sq,mul_assoc,mul_left_comm,mul_comm]
  ring

theorem absorb (hl : 0 < lam) (x y : ℝ) :
    -(y^2 / (2*lam)) ≤ lam / 2 * x^2 + x*y := by
  rw [neg_le, le_div_iff₀ (by positivity : (0:ℝ) < 2*lam)]
  nlinarith [sq_nonneg (lam*x+y)]

theorem cutoff_coercive (hp : Parabolic Q P lam) {z : Point n} (hz : z ∈ Q.region)
    (w η : ℝ) (d H G : Fin n → ℝ) (s : ℝ) :
    lam / 2 * η^2 * (∑ i, G i ^ 2) -
      (∑ j, (cross P z w η d H j)^2 / (2*lam)) +
      (∑ i, 2 * η * w * d i * H i) - η^2 * w * (P.c z * w + s) ≤
      tested P z w η d H G s := by
  rw [tested_expand]
  gcongr ?_ - _
  gcongr ?_ + _
  have he := mul_le_mul_of_nonneg_left (hp.2.2.2.2 z hz G) (sq_nonneg η)
  have hb := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    absorb hp.1 (η * G j) (cross P z w η d H j)
  simp only [mul_pow,Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  linarith

theorem diff_bound {m : ℕ} {R h : ℝ} {z e : Point n}
    (hm : 1 ≤ m) (hv : ContDiffOn ℝ ∞ v Q.region) (hb : BoundedJet Q L m v R)
    (hl : L ⊆ Q.region) (hs : segment ℝ z (z + h • e) ⊆ L)
    (hh : h ≠ 0) : ‖diff (h • e) h v z‖ ≤ R * ‖e‖ := by
  have hd : UniqueDiffOn ℝ Q.region :=
    Q.isOpen.uniqueDiffOn.prod (uniqueDiffOn_Ioc _ _)
  have hc := convex_segment (𝕜 := ℝ) z (z + h • e)
  have H := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => ((hv.differentiableOn (by simp) x (hl (hs hx))).hasFDerivWithinAt).mono
      (hs.trans hl))
    (fun x hx => show ‖fderivWithin ℝ v Q.region x‖ ≤ R by
      rw [← norm_iteratedFDerivWithin_one v (hd x (hl (hs hx)))]
      exact hb 1 hm x (hs hx))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [add_sub_cancel_left,norm_smul] at H
  rw [diff,norm_div,div_le_iff₀ (norm_pos_iff.mpr hh)]
  exact H.trans_eq (by ring)

theorem row_bound {m : ℕ} {R h : ℝ} {z e : Point n}
    (hm : 1 ≤ m) (hp : Parabolic Q P lam) (hb : CoeffBound Q L m P R)
    (hl : L ⊆ Q.region) (hs : segment ℝ z (z + h • e) ⊆ L) (hh : h ≠ 0)
    (i : Fin n) (g : Fin n → Scalar n) :
    (∑ j, diff (h • e) h (P.A i j) z * g j (z + h • e)) ^ 2 ≤
      (n : ℝ) * (R * ‖e‖)^2 * (∑ j, (g j (z + h • e)) ^ 2) := by
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => diff (h • e) h (P.A i j) z) (fun j => g j (z + h • e))).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle (j : Fin n) : diff (h • e) h (P.A i j) z ^ 2 ≤ (R * ‖e‖)^2 := by
    have b := diff_bound hm (hp.2.1 i j) (hb.1 i j) hl hs hh
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) b 2
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle j)


def mollify (K : Set (Point n)) (ρ u : Scalar n) : Scalar n :=
  convolution (K.indicator u) ρ (ContinuousLinearMap.mul ℝ ℝ) volume

variable {K : Set (Point n)} {ρ : Scalar n} {x : Point n}

theorem mollify_deriv (hk : MeasurableSet K) (hu : IntegrableOn u K)
    (hc : HasCompactSupport ρ) (hd : ContDiff ℝ ∞ ρ) (x a : Point n) :
    fderiv ℝ (mollify K ρ u) x a =
      ∫ y, K.indicator u y * fderiv ℝ ρ (x-y) a := by
  let : Measure.IsAddLeftInvariant (volume : Measure (Point n)) := by
    change Measure.IsAddLeftInvariant ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
    infer_instance
  have hl := ((integrable_indicator_iff hk).mpr hu).locallyIntegrable
  unfold mollify
  rw [(hc.hasFDerivAt_convolution_right _ hl (hd.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hl (hc.fderiv ℝ) (hd.continuous_fderiv (by simp)),
    convolution_mul]

theorem test_mollify (hk : IsCompact K) (hu : IntegrableOn u K)
    (hc : HasCompactSupport ρ) (hd : ContDiff ℝ ∞ ρ)
    (hs : tsupport (fun y => ρ (x-y)) ⊆ K) (a : Point n) :
    let φ := fun y => ρ (x-y)
    Integrable (fun y => u y * fderiv ℝ φ y a) ∧
    (∫ y, u y * fderiv ℝ φ y a) = -fderiv ℝ (mollify K ρ u) x a := by
  intro φ
  have hφ : ContDiff ℝ ∞ φ := hd.comp (contDiff_const.sub contDiff_id)
  have hz (y : Point n) (hy : y ∉ K) : fderiv ℝ φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hs (tsupport_fderiv_subset ℝ h)))
  constructor
  · apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K)
    · exact mul_local hk hu
        (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
    · intro y hy
      simp [hz y hy]
  · rw [mollify_deriv hk.measurableSet hu hc hd,← integral_neg]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have hy := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have he : fderiv ℝ φ y a = -fderiv ℝ ρ (x-y) a := by
      have e := (((hd.differentiable (by simp)) (x-id y)).hasFDerivAt.comp y hy).fderiv
      change fderiv ℝ (ρ ∘ (HSub.hSub x)) y a = _
      rw [e]
      simp
    by_cases hyK : y ∈ K
    · simp [he,hyK]
    · simp [hz y hyK,hyK]

/-- Mollification of a distributional balance law on a compact patch.
Only the translated kernel support must lie in the open cylinder. -/
theorem Solves.mollified {J : Law n} (hj : Solves Q J)
    (hk : IsCompact K) (hp : IntegrableOn J.p K) (hq : ∀ i, IntegrableOn (J.q i) K)
    (hr : IntegrableOn J.r K) (hc : HasCompactSupport ρ) (hd : ContDiff ℝ ∞ ρ)
    (hs : tsupport (fun y => ρ (x-y)) ⊆ K)
    (hi : tsupport (fun y => ρ (x-y)) ⊆ interior Q.region) :
    dt (mollify K ρ J.p) x + (∑ i, dx i (mollify K ρ (J.q i)) x) =
      mollify K ρ J.r x := by
  let φ := fun y => ρ (x-y)
  have ht : Test Q φ := ⟨hd.comp (contDiff_const.sub contDiff_id),
    hc.comp_homeomorph (Homeomorph.subLeft x), hi⟩
  have eq := (hj φ ht).2
  have h1 := test_mollify hk hp hc hd hs (0,1)
  have h2 (i : Fin n) := test_mollify hk (hq i) hc hd hs (Pi.single i 1,0)
  have h3 : Integrable (fun y => J.r y * φ y) :=
    (mul_local hk hr ht.1.continuous.continuousOn).integrable_of_forall_notMem_eq_zero
      (fun y hy => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun h => hy (hs h))))
  have he : (∫ y, J.r y * φ y) = mollify K ρ J.r x := by
    rw [mollify, convolution_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change J.r y * φ y = K.indicator J.r y * φ y
    by_cases hy : y ∈ K
    · simp [hy]
    · have hv : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
      simp [hv]
  have hq' : ∀ i ∈ Finset.univ, Integrable (fun y => J.q i y * dx i φ y) :=
    fun i _ => (h2 i).1
  have hq'' (i : Fin n) : (∫ y, J.q i y * dx i φ y) =
      -dx i (mollify K ρ (J.q i)) x := (h2 i).2
  have hp' : (∫ y, J.p y * dt φ y) = -dt (mollify K ρ J.p) x := h1.2
  unfold Law.pair at eq
  have ht1 : Integrable (fun y => J.p y * dt φ y) := h1.1
  have ht2 : Integrable (fun y => J.p y * dt φ y + ∑ i, J.q i y * dx i φ y) :=
    ht1.add (integrable_finsetSum _ hq')
  rw [integral_add ht2 h3,
    integral_add ht1 (integrable_finsetSum _ hq'),integral_finsetSum _ hq',he,hp'] at eq
  simp only [hq'',Finset.sum_neg_distrib] at eq
  linarith


open Metric
def bump (n : ℕ) (ε : ℝ) : ContDiffBump ((0,ε/2) : Point n) :=
  if h : 0 < ε then ⟨ε / 8, ε / 4, by linarith, by linarith⟩ else ⟨1,2,one_pos,by norm_num⟩

def kernel (n : ℕ) (ε : ℝ) := (bump n ε).normed volume

theorem kernel_causal {ε : ℝ} (h : 0 < ε) {z : Point n} (hz : z ∈ tsupport (kernel n ε)) :
    z ∈ closedBall 0 ε ∧ 0 < z.2 := by
  rw [kernel,ContDiffBump.tsupport_normed_eq,mem_closedBall] at hz
  have h1 : dist z ((0,ε/2) : Point n) ≤ ε/4 := by simpa [bump,h] using hz
  constructor
  · rw [mem_closedBall]
    apply (dist_triangle z ((0,ε/2) : Point n) 0).trans
    rw [dist_zero_right, Prod.norm_def]
    simp only [norm_zero,Real.norm_eq_abs,abs_of_pos (half_pos h),max_eq_right (half_pos h).le]
    linarith
  · rw [dist_eq_norm,Prod.norm_def] at h1
    have h2 : |z.2 - ε/2| ≤ ε/4 := (le_max_right _ _).trans h1
    linarith [(abs_le.mp h2).1]

theorem kernel_conditions (n : ℕ) :
    P102.U2.ApproximateIdentitiesExpected.Conditions volume (kernel n) := by
  refine ⟨fun ε _ => (bump n ε).integrable_normed, fun ε _ => (bump n ε).integral_normed,
    ⟨1,zero_le_one,fun ε _ => ?_⟩,fun δ hδ => ?_⟩
  · simp only [kernel, Real.norm_eq_abs, abs_of_nonneg (ContDiffBump.nonneg_normed _ _),
      ContDiffBump.integral_normed,le_refl]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with ε hε hεδ
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have hy' : y ∉ tsupport (kernel n ε) := by
      exact fun h => not_le.mpr (lt_trans hεδ hy) (mem_closedBall.mp (kernel_causal hε h).1)
    simp [image_eq_zero_of_notMem_tsupport hy']


local instance leftVol (n : ℕ) : Measure.IsAddLeftInvariant (volume : Measure (Point n)) := by
  change Measure.IsAddLeftInvariant ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
  infer_instance

local instance rightVol (n : ℕ) : Measure.IsAddRightInvariant (volume : Measure (Point n)) := by
  change Measure.IsAddRightInvariant ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
  infer_instance

local instance haarVol (n : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (Point n)) := ⟨⟩

def sm (K : Set (Point n)) (v : Scalar n) (ε : ℝ) := mollify K (kernel n ε) v

theorem sm_recovery (hk : IsCompact K) (hv : MemLp v 2 (volume.restrict K)) :
    (∀ ε > 0, MemLp (sm K v ε) 2) ∧
    Tendsto (fun ε => eLpNorm (sm K v ε - K.indicator v) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have H := P102.U2.ApproximateIdentities.lp_recovery volume (kernel n)
    (kernel_conditions n) 2 (by simp) (by simp) (K.indicator v)
    ((memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr hv)
  have he (ε : ℝ) : sm K v ε =
      fun x => ∫ y, kernel n ε (x-y) * K.indicator v y := by
    funext x
    rw [sm,mollify,convolution_mul]
    simp only [mul_comm]
  simp only [he]
  exact ⟨fun ε hε => (H.1 ε hε).2,H.2⟩


theorem sm_smooth (hk : IsCompact K) (hv : MemLp v 2 (volume.restrict K)) (ε : ℝ) :
    ContDiff ℝ ∞ (sm K v ε) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have hi : IntegrableOn v K := hv.integrable (by simp)
  exact (bump n ε).hasCompactSupport_normed.contDiff_convolution_right _
    ((integrable_indicator_iff hk.measurableSet).mpr hi).locallyIntegrable
    (bump n ε).contDiff_normed

theorem inner_toLp {μ : Measure (Point n)} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    inner ℝ (hv.toLp v) (hu.toLp u) = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  simp [hx,hy,RCLike.inner_apply]

theorem compact_mem {p : ℝ≥0∞} (hk : IsCompact K) (hw : ContinuousOn w K) :
    MemLp w p (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hw
  exact MemLp.of_bound (hw.aestronglyMeasurable hk.measurableSet) C
    ((ae_restrict_mem hk.measurableSet).mono hC)

theorem sm_pair (hk : IsCompact K) (hu : MemLp u 2 (volume.restrict K))
    (hv : MemLp v 2 (volume.restrict K)) :
    Tendsto (fun ε => ∫ x in K, u x * sm K v ε x)
      (𝓝[>] 0) (𝓝 (∫ x in K, u x * v x)) := by
  have hr := sm_recovery hk hv
  have h (ε : ℝ) : MemLp (sm K v ε) 2 (volume.restrict K) :=
    compact_mem hk (sm_smooth hk hv ε).continuous.continuousOn
  have ht : Tendsto (fun ε => (h ε).toLp _) (𝓝[>] 0) (𝓝 (hv.toLp _)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr.2
      (fun _ => zero_le) (fun ε => ?_)
    rw [Lp.edist_def]
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure (sm K v ε - K.indicator v) (Measure.restrict_le_self))
    filter_upwards [(h ε).coeFn_toLp,hv.coeFn_toLp,ae_restrict_mem hk.measurableSet]
      with x hx hy hz
    simp [hx,hy,hz]
  simpa only [inner_toLp] using ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hu.toLp _))


/-- An integrand and its limit, with both integrability assertions retained
so that sums of these limits can be taken inside the integral. -/
structure Passes (K : Set (Point n)) (a : ℝ → Scalar n) (b : Scalar n) : Prop where
  approx : ∀ ε, IntegrableOn (a ε) K
  limit : IntegrableOn b K
  conv : Tendsto (fun ε => ∫ x in K, a ε x) (𝓝[>] 0) (𝓝 (∫ x in K, b x))

theorem Passes.add {a b : ℝ → Scalar n} (ha : Passes K a u) (hb : Passes K b v) :
    Passes K (fun ε x => a ε x + b ε x) (fun x => u x + v x) := by
  refine ⟨fun ε => (ha.approx ε).add (hb.approx ε), ha.limit.add hb.limit, ?_⟩
  simp only [integral_add (ha.approx _) (hb.approx _), integral_add ha.limit hb.limit]
  exact ha.conv.add hb.conv

theorem Passes.sum {a : Fin n → ℝ → Scalar n} {b : Fin n → Scalar n}
    (h : ∀ i, Passes K (a i) (b i)) :
    Passes K (fun ε x => ∑ i, a i ε x) (fun x => ∑ i, b i x) := by
  have ha (ε : ℝ) : ∀ i ∈ Finset.univ, IntegrableOn (a i ε) K := fun i _ => (h i).approx ε
  have hb : ∀ i ∈ Finset.univ, IntegrableOn (b i) K := fun i _ => (h i).limit
  refine ⟨fun ε => integrable_finsetSum _ (ha ε), integrable_finsetSum _ hb, ?_⟩
  simp only [integral_finsetSum _ (ha _), integral_finsetSum _ hb]
  exact tendsto_finsetSum _ (fun i _ => (h i).conv)

theorem sm_weighted (hk : IsCompact K) (hw : ContinuousOn w K)
    (hu : MemLp u 2 (volume.restrict K)) (hv : MemLp v 2 (volume.restrict K)) :
    Passes K (fun ε x => w x * u x * sm K v ε x) (fun x => w x * u x * v x) := by
  have hwu : MemLp (fun x => w x * u x) 2 (volume.restrict K) :=
    (compact_mem (p := ⊤) hk hw).mul hu
  exact ⟨fun ε => hwu.integrable_mul
    (compact_mem (p := 2) hk (sm_smooth hk hv ε).continuous.continuousOn),
    hwu.integrable_mul hv, sm_pair hk hwu hv⟩

variable {J : Law n} {g : Fin n → Scalar n} {χ : Scalar n}

structure Fields (K : Set (Point n)) (J : Law n) (g : Fin n → Scalar n) : Prop where
  p : MemLp J.p 2 (volume.restrict K)
  q : ∀ i, MemLp (J.q i) 2 (volume.restrict K)
  r : MemLp J.r 2 (volume.restrict K)
  grad : ∀ i, MemLp (g i) 2 (volume.restrict K)

def energyPair (J : Law n) (g : Fin n → Scalar n) (χ : Scalar n)
    (T : Scalar n → Scalar n) (x : Point n) :=
  dt χ x * J.p x * T J.p x + χ x * J.r x * T J.p x + χ x * J.p x * T J.r x +
    ∑ i, (dx i χ x * J.q i x * T J.p x + dx i χ x * J.p x * T (J.q i) x +
      χ x * J.q i x * T (g i) x + χ x * g i x * T (J.q i) x)

theorem energy_converges (hk : IsCompact K) (hj : Fields K J g) (hc : ContDiff ℝ ∞ χ) :
    Passes K (fun ε => energyPair J g χ (fun v => sm K v ε)) (energyPair J g χ id) := by
  have h := hc.continuous.continuousOn (s := K)
  have hd (a : Point n) : ContinuousOn (fun x => fderiv ℝ χ x a) K :=
    ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  unfold energyPair
  exact (((sm_weighted hk (hd (0,1)) hj.p hj.p).add
    (sm_weighted hk h hj.r hj.p)).add (sm_weighted hk h hj.p hj.r)).add
    (Passes.sum fun i =>
      (((sm_weighted hk (hd (Pi.single i 1,0)) (hj.q i) hj.p).add
        (sm_weighted hk (hd (Pi.single i 1,0)) hj.p (hj.q i))).add
        (sm_weighted hk h (hj.q i) (hj.grad i))).add
        (sm_weighted hk h (hj.grad i) (hj.q i)))


theorem test_patch (ht : Test Q χ) (hs : tsupport χ ⊆ K) (hj : Solves Q J)
    (hv : ContDiff ℝ ∞ v) :
    IntegrableOn (J.pair (χ * v)) K ∧ (∫ x in K, J.pair (χ * v) x) = 0 := by
  have h : tsupport (χ * v) ⊆ tsupport χ := tsupport_mul_subset_left
  obtain ⟨hi,he⟩ := hj (χ * v) ⟨ht.1.mul hv, ht.2.1.mul_right,h.trans ht.2.2⟩
  refine ⟨hi.integrableOn, (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans he⟩
  intro x hx
  have hz : x ∉ tsupport (χ * v) := fun hy => hx (hs (h hy))
  have hd : fderiv ℝ (χ * v) x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hy => hz (tsupport_fderiv_subset ℝ hy))
  simp only [Law.pair,dx,dt,hd,image_eq_zero_of_notMem_tsupport hz]
  simp

theorem gradient_pair (i : Fin n) (v : Scalar n) (x : Point n) :
    (gradientLaw J.p g i).pair v x = J.p x * dx i v x + g i x * v x := by
  simp [gradientLaw,Law.pair,ite_apply,ite_mul]

theorem energy_cancel {T : Scalar n → Scalar n}
    (hc : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ (T J.p))
    (hq : ∀ i, ContDiff ℝ ∞ (T (J.q i))) (x : Point n)
    (he : x ∈ tsupport χ → dt (T J.p) x + (∑ i, dx i (T (J.q i)) x) = T J.r x)
    (hg : x ∈ tsupport χ → ∀ i, dx i (T J.p) x = T (g i) x) :
    energyPair J g χ T x =
      J.pair (χ * T J.p) x +
        ∑ i, (gradientLaw J.p g i).pair (χ * T (J.q i)) x := by
  have prod (f : Scalar n) (hf : ContDiff ℝ ∞ f) (a : Point n) :
      fderiv ℝ (χ * f) x a = χ x * fderiv ℝ f x a + f x * fderiv ℝ χ x a := by
    rw [fderiv_mul (hc.differentiable (by simp) x) (hf.differentiable (by simp) x)]
    simp
  have px (f : Scalar n) (hf : ContDiff ℝ ∞ f) (i : Fin n) :
      dx i (χ * f) x = χ x * dx i f x + f x * dx i χ x := prod f hf _
  have pt : dt (χ * T J.p) x = χ x * dt (T J.p) x + T J.p x * dt χ x := prod _ hp _
  simp only [gradient_pair]
  simp only [energyPair,Law.pair,pt,px _ hp,px _ (hq _),Pi.mul_apply]
  by_cases hx : x ∈ tsupport χ
  · rw [← he hx]
    simp only [hg hx, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    simp only [
      mul_assoc,mul_comm,mul_left_comm]
    ring
  · have hz : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (tsupport_fderiv_subset ℝ h))
    simp [dt,dx,hz,image_eq_zero_of_notMem_tsupport hx]


theorem sm_zero (K : Set (Point n)) (ε : ℝ) : sm K 0 ε = 0 := by
  ext x
  simp [sm,mollify,convolution_mul]

theorem dx_sm_grad (hk : IsCompact K) (hf : Fields K J g) (i : Fin n)
    (hg : Solves Q (gradientLaw J.p g i)) {ε : ℝ}
    (hs : tsupport (fun y => kernel n ε (x-y)) ⊆ K)
    (hi : tsupport (fun y => kernel n ε (x-y)) ⊆ interior Q.region) :
    dx i (sm K J.p ε) x = sm K (g i) ε x := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have hq (j : Fin n) : IntegrableOn ((gradientLaw J.p g i).q j) K := by
    simp only [gradientLaw]
    split
    · exact hf.p.integrable (by simp)
    · exact integrable_zero _ _ _
  have h := hg.mollified hk (integrable_zero _ _ _) hq
    ((hf.grad i).integrable (by simp)) (bump n ε).hasCompactSupport_normed
    (bump n ε).contDiff_normed hs hi
  change dt (sm K 0 ε) x +
    (∑ j, dx j (sm K (if j = i then J.p else 0) ε) x) = sm K (g i) ε x at h
  rw [Finset.sum_eq_single i] at h
  · simpa [sm_zero,dt] using h
  · intro j _ hji
    simp [hji,sm_zero,dx]
  · simp

theorem energy_sm_zero (hk : IsCompact K) (hf : Fields K J g)
    (hj : Solves Q J) (hg : ∀ i, Solves Q (gradientLaw J.p g i))
    (ht : Test Q χ) (hs : tsupport χ ⊆ K) (hi : K ⊆ interior Q.region)
    {ε : ℝ} (he : ∀ x ∈ tsupport χ, tsupport (fun y => kernel n ε (x-y)) ⊆ K) :
    (∫ x in K, energyPair J g χ (fun v => sm K v ε) x) = 0 := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have hp := sm_smooth hk hf.p ε
  have hq (i : Fin n) := sm_smooth hk (hf.q i) ε
  have h1 := test_patch ht hs hj hp
  have h2 (i : Fin n) := test_patch ht hs (hg i) (hq i)
  have h3 : ∀ i ∈ Finset.univ, IntegrableOn
      ((gradientLaw J.p g i).pair (χ * sm K (J.q i) ε)) K := fun i _ => (h2 i).1
  have heq (x : Point n) : energyPair J g χ (fun v => sm K v ε) x =
      J.pair (χ * sm K J.p ε) x +
        ∑ i, (gradientLaw J.p g i).pair (χ * sm K (J.q i) ε) x := by
    refine energy_cancel (T := fun v => sm K v ε) ht.1 hp hq x (fun hx => ?_)
      (fun hx i => dx_sm_grad hk hf i (hg i) (he x hx) ((he x hx).trans hi))
    exact hj.mollified hk (hf.p.integrable (by simp))
      (fun i => (hf.q i).integrable (by simp)) (hf.r.integrable (by simp))
      (bump n ε).hasCompactSupport_normed (bump n ε).contDiff_normed (he x hx)
      ((he x hx).trans hi)
  simp only [heq]
  rw [integral_add h1.1 (integrable_finsetSum _ h3),integral_finsetSum _ h3,h1.2]
  simp only [(h2 _).2, Finset.sum_const_zero, add_zero]


theorem energy_vanishes {T : Scalar n → Scalar n} (hx : x ∉ tsupport χ) :
    energyPair J g χ T x = 0 := by
  have hz : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (tsupport_fderiv_subset ℝ h))
  simp [energyPair,dt,dx,hz,image_eq_zero_of_notMem_tsupport hx]

theorem weak_energy (hf : ∀ K, IsCompact K → K ⊆ interior Q.region → Fields K J g)
    (hj : Solves Q J) (hg : ∀ i, Solves Q (gradientLaw J.p g i))
    (ht : Test Q χ) :
    Integrable (energyPair J g χ id) ∧ (∫ x, energyPair J g χ id x) = 0 := by
  obtain ⟨δ,hδ,hsub⟩ := ht.2.1.isCompact.exists_cthickening_subset_open isOpen_interior ht.2.2
  let S := cthickening δ (tsupport χ)
  have hs : tsupport χ ⊆ S := self_subset_cthickening _
  have hk : IsCompact S := ht.2.1.isCompact.cthickening
  have hp := energy_converges hk (hf S hk hsub) ht.1
  have hz (z : Point n) (hz : z ∉ S) : energyPair J g χ id z = 0 :=
    energy_vanishes fun h => hz (hs h)
  refine ⟨hp.limit.integrable_of_forall_notMem_eq_zero hz,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine tendsto_nhds_unique_of_eventuallyEq hp.conv tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with ε hε hεδ
  refine energy_sm_zero hk (hf S hk hsub) hj hg ht hs hsub (fun z hz y hy => ?_)
  have hy' : z - y ∈ tsupport (kernel n ε) :=
    tsupport_comp_subset_preimage (kernel n ε) (continuous_const.sub continuous_id) hy
  have hdist := mem_closedBall.mp (kernel_causal hε hy').1
  rw [dist_zero_right,← dist_eq_norm] at hdist
  exact mem_cthickening_of_dist_le y z δ _ hz ((dist_comm y z).le.trans (hdist.trans
    (le_of_lt hεδ)))

theorem weak_energy_on (hf : ∀ K, IsCompact K → K ⊆ interior Q.region → Fields K J g)
    (hj : Solves Q J) (hg : ∀ i, Solves Q (gradientLaw J.p g i))
    (ht : Test Q χ) (hs : tsupport χ ⊆ K) :
    (∫ x in K, energyPair J g χ id x) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => energy_vanishes (fun h => hx (hs h)))]
  exact (weak_energy hf hj hg ht).2


theorem heat_fields {f : Scalar n} (hp : Parabolic Q P lam) (hf : ContDiffOn ℝ ∞ f Q.region)
    (hu : Energy Q u) (hg : ∀ i, Energy Q (g i)) (hk : IsCompact K) (hs : K ⊆ Q.region) :
    Fields K (heatLaw P f u g) g := by
  have hmul {a b : Scalar n} (ha : ContDiffOn ℝ ∞ a Q.region) (hb : Energy Q b) :
      MemLp (fun x => a x * b x) 2 (volume.restrict K) :=
    (compact_mem (p := ⊤) hk (ha.continuousOn.mono hs)).mul (hb K hk hs)
  refine ⟨hu K hk hs,fun i => ?_,?_,fun i => hg i K hk hs⟩
  · exact (memLp_finsetSum Finset.univ fun j _ => hmul (hp.2.1 i j) (hg j)).neg
  · exact ((memLp_finsetSum Finset.univ fun i _ =>
      hmul (hp.2.2.1 i) (hg i)).add (hmul hp.2.2.2.1 hu)).add
        (compact_mem hk (hf.continuousOn.mono hs))

theorem diff_mem (a : Point n) (h : ℝ) (hk : IsCompact K)
    (hv : MemLp v 2 (volume.restrict K))
    (hw : MemLp v 2 (volume.restrict ((fun x => x + a) '' K))) :
    MemLp (diff a h v) 2 (volume.restrict K) := by
  have hm := (hk.image (continuous_id.add (continuous_const (y := a)))).measurableSet
  have hi := hw.comp_measurePreserving ((measurePreserving_add_right volume a).restrict_preimage hm)
  have he : (fun x => x + a) ⁻¹' ((fun x => x + a) '' K) = K :=
    preimage_image_eq _ (add_left_injective a)
  rw [he] at hi
  unfold diff
  simp_rw [div_eq_mul_inv]
  exact (hi.sub hv).mul_const _

theorem Fields.diffQuot {a : Point n} (h : ℝ) (hk : IsCompact K) (hf : Fields K J g)
    (hf' : Fields ((fun x => x + a) '' K) J g) :
    Fields K (J.diffQuot a h) (fun i => diff a h (g i)) :=
  ⟨diff_mem a h hk hf.p hf'.p, fun i => diff_mem a h hk (hf.q i) (hf'.q i),
    diff_mem a h hk hf.r hf'.r,fun i => diff_mem a h hk (hf.grad i) (hf'.grad i)⟩


def terminal (b ε t : ℝ) := Real.smoothTransition ((b-t)/ε - 1)

theorem terminal_smooth (b ε : ℝ) : ContDiff ℝ ∞ (terminal b ε) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub contDiff_id).div_const ε).sub contDiff_const)

theorem terminal_decreasing (b : ℝ) {ε : ℝ} (he : 0 < ε) : Antitone (terminal b ε) := by
  intro t s h
  apply Real.smoothTransition.monotone
  gcongr

def stop (b ε : ℝ) (x : Point n) := terminal b ε x.2

theorem stop_smooth (b ε : ℝ) : ContDiff ℝ ∞ (stop (n := n) b ε) :=
  (terminal_smooth b ε).comp contDiff_snd

theorem stop_deriv (b ε : ℝ) (x a : Point n) :
    fderiv ℝ (stop b ε) x a = deriv (terminal b ε) x.2 * a.2 := by
  have hd := ((terminal_smooth b ε).differentiable (by simp) x.2).hasDerivAt
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) x).snd
  have h := (hd.hasFDerivAt.comp x h2).fderiv
  change fderiv ℝ (terminal b ε ∘ Prod.snd) x a = _
  rw [h]
  simp [mul_comm]

theorem stop_test (hc : ContDiff ℝ ∞ χ) (hc' : HasCompactSupport χ)
    (hs : ∀ x ∈ tsupport χ, x.2 ≤ Q.b → x ∈ Q.region)
    {ε : ℝ} (he : 0 < ε) : Test Q (χ * stop Q.b ε) := by
  refine ⟨hc.mul (stop_smooth _ _),hc'.mul_right,?_⟩
  have hsub : tsupport (stop (n := n) Q.b ε) ⊆ {x : Point n | x.2 ≤ Q.b - ε} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_snd continuous_const)
    by_contra! h
    apply hx
    apply Real.smoothTransition.zero_of_nonpos
    simp only [mem_ofPred_eq,not_le] at h
    exact sub_nonpos.mpr ((div_le_iff₀ he).mpr (by linarith))
  intro x hx
  have hxt : x.2 ≤ Q.b - ε := hsub (tsupport_mul_subset_right hx)
  have hxq := hs x (tsupport_mul_subset_left hx) (by linarith)
  rw [Cylinder.region,interior_prod_eq,Q.isOpen.interior_eq,interior_Ioc]
  exact ⟨hxq.1,hxq.2.1,by linarith⟩


theorem stop_energy_le (hc : ContDiff ℝ ∞ χ) (b : ℝ)
    {ε : ℝ} (he : 0 < ε) (x : Point n) (hn : 0 ≤ χ x) :
    energyPair J g (χ * stop b ε) id x ≤ stop b ε x * energyPair J g χ id x := by
  have hd : dt (χ * stop b ε) x =
      χ x * deriv (terminal b ε) x.2 + stop b ε x * dt χ x := by
    unfold dt
    rw [fderiv_mul (hc.differentiable (by simp) x)
      ((stop_smooth b ε).differentiable (by simp) x)]
    simp [stop_deriv]
  have hx (i : Fin n) : dx i (χ * stop b ε) x = stop b ε x * dx i χ x := by
    unfold dx
    rw [fderiv_mul (hc.differentiable (by simp) x)
      ((stop_smooth b ε).differentiable (by simp) x)]
    simp [stop_deriv]
  have hle := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hn ((terminal_decreasing b he).deriv_nonpos (x := x.2)))
    (sq_nonneg (J.p x))
  simp only [energyPair,hd,hx,id,Pi.mul_apply,mul_add,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
  linarith


theorem stop_bound (b ε : ℝ) (x : Point n) : ‖stop b ε x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ stop b ε x from Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem integral_stop (hk : IsCompact K) (hs : K ⊆ Q.region) (hv : IntegrableOn v K) :
    Tendsto (fun ε => ∫ x in K, stop Q.b ε x * v x)
      (𝓝[>] 0) (𝓝 (∫ x in K, v x)) := by
  have hneq : ∀ᵐ x : Point n, x.2 ≠ Q.b := by
    have ht : ∀ᵐ t : ℝ, t ≠ Q.b := by
      rw [ae_iff]
      simp
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin n → ℝ)))).ae ht
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖v x‖)
    (Eventually.of_forall fun ε =>
      (stop_smooth Q.b ε).continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_) hv.norm ?_
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (stop_bound _ _ _)
  · filter_upwards [ae_restrict_mem hk.measurableSet, ae_restrict_of_ae hneq] with x hx hne
    have hlt : x.2 < Q.b := lt_of_le_of_ne (hs hx).2.2 hne
    have hδ : 0 < (Q.b - x.2) / 2 := by linarith
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with ε hε he
    change 0 < ε at hε
    change ε < _ at he
    have h1 : 1 ≤ (Q.b - x.2)/ε - 1 := by
      rw [le_sub_iff_add_le,le_div_iff₀ hε]
      linarith
    simp [stop,terminal,Real.smoothTransition.one_of_one_le h1]

/-- The top trace contributes with a favorable sign. No extension beyond b
of the solution, coefficients or weak equation is used. -/
theorem energy_top (hf : ∀ L, IsCompact L → L ⊆ Q.region → Fields L J g)
    (hj : Solves Q J) (hg : ∀ i, Solves Q (gradientLaw J.p g i))
    (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hc : ContDiff ℝ ∞ χ) (hc' : HasCompactSupport χ)
    (hsup : ∀ x ∈ tsupport χ, x.2 ≤ Q.b → x ∈ K)
    (hn : ∀ x ∈ K, 0 ≤ χ x) :
    0 ≤ ∫ x in K, energyPair J g χ id x := by
  have hi := (energy_converges hk (hf K hk hs) hc).limit
  apply ge_of_tendsto (integral_stop hk hs hi)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have ht := stop_test (Q := Q) hc hc' (fun x hx ht => hs (hsup x hx ht)) hε
  have hsub : tsupport (χ * stop Q.b ε) ⊆ K :=
    fun x hx => hsup x (tsupport_mul_subset_left hx) (interior_subset (ht.2.2 hx)).2.2
  have H := weak_energy (fun L hL hl => hf L hL (hl.trans interior_subset)) hj hg ht
  have hz := weak_energy_on (fun L hL hl => hf L hL (hl.trans interior_subset)) hj hg ht hsub
  rw [← hz]
  apply integral_mono_ae H.1.integrableOn
    (Integrable.bdd_mul hi (stop_smooth Q.b ε).continuous.aestronglyMeasurable
      (Eventually.of_forall (stop_bound _ _)))
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact stop_energy_le hc _ hε x (hn x hx)


/-- A pointwise divergence form, including flux and source errors. -/
structure Flux (P : Operator n) (J : Law n) (g H : Fin n → Scalar n)
    (s : Scalar n) (z : Point n) : Prop where
  q : ∀ i, J.q i z = -((∑ j, P.A i j z * g j z) + H i z)
  r : J.r z = (∑ i, P.B i z * g i z) + P.c z * J.p z + s z

variable {η s : Scalar n} {H : Fin n → Scalar n}

theorem energy_tested (hc : ContDiff ℝ ∞ η) (h : Flux P J g H s x) :
    energyPair J g (η * η) id x =
    2 * (η x * dt η x * J.p x ^ 2 -
      tested P x (J.p x) (η x) (fun i => dx i η x)
        (fun i => H i x) (fun i => g i x) (s x)) := by
  have hd (a : Point n) : fderiv ℝ (η * η) x a = 2 * η x * fderiv ℝ η x a := by
    rw [fderiv_mul (hc.differentiable (by simp) x) (hc.differentiable (by simp) x)]
    simp
    ring
  let F := fun i => (∑ j, P.A i j x * g j x) + H i x
  have e (i : Fin n) :
      dx i (η * η) x * J.q i x * J.p x + dx i (η * η) x * J.p x * J.q i x +
        (η * η) x * J.q i x * g i x + (η * η) x * g i x * J.q i x =
      -2 * (F i * (η x ^ 2 * g i x + 2 * η x * J.p x * dx i η x)) := by
    simp only [dx,hd,h.q,Pi.mul_apply,F]
    ring
  simp only [energyPair,id,e,← Finset.mul_sum]
  simp only [dt,hd,h.r,Pi.mul_apply,tested,F]
  ring

def budget (w s : ℝ) (H : Fin n → ℝ) := w^2 + s^2 + ∑ i, H i ^ 2

def crossCost (n : ℕ) (R : ℝ) := R + 2 * (n * (R*R)) + R*R

def energyCost (n : ℕ) (lam R : ℝ) :=
  2 * (R*R + n * (crossCost n R ^ 2 / (2*lam)) + n * (2*R*R) + R^2 * (R+1))

theorem cross_bound {R D w a : ℝ} {d H : Fin n → ℝ}
    (ha : |a| ≤ R) (hw : |w| ≤ D) (hd : ∀ i, |d i| ≤ R)
    (hH : ∀ i, |H i| ≤ D) (hA : ∀ i j, |P.A i j x| ≤ R)
    (hB : ∀ i, |P.B i x| ≤ R) (j : Fin n) :
    |cross P x w a d H j| ≤ crossCost n R * D := by
  have hR := (abs_nonneg _).trans ha
  have hD := (abs_nonneg _).trans hw
  have ht : |∑ i, P.A i j x * d i| ≤ (n : ℝ) * (R * R) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have aux (i : Fin n) : |P.A i j x * d i| ≤ R * R := by
      rw [abs_mul]
      gcongr
      exacts [hA i j,hd i]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)
  unfold cross
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ R * D + 2 * D * (n * (R * R)) + R * D * R := by
      gcongr
      all_goals first | apply hH | apply hB
    _ = _ := by unfold crossCost; ring


theorem tested_bound {R w a t s : ℝ} {d H G : Fin n → ℝ}
    (hp : Parabolic Q P lam) (hx : x ∈ Q.region)
    (ha : |a| ≤ R) (ht : |t| ≤ R) (hd : ∀ i, |d i| ≤ R)
    (hA : ∀ i j, |P.A i j x| ≤ R) (hB : ∀ i, |P.B i x| ≤ R) (hc : |P.c x| ≤ R) :
    lam * a^2 * (∑ i, G i ^ 2) + 2 * (a * t * w^2 - tested P x w a d H G s) ≤
      energyCost n lam R * budget w s H := by
  have hl := hp.1
  have hR := (abs_nonneg _).trans ha
  let D := Real.sqrt (budget w s H)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have eD : D^2 = budget w s H := Real.sq_sqrt (by unfold budget; positivity)
  have hsum : 0 ≤ ∑ i, H i ^ 2 := by positivity
  have hw : |w| ≤ D := by
    apply le_of_sq_le_sq _ hD
    rw [sq_abs,eD,budget]
    linarith [sq_nonneg s]
  have hs : |s| ≤ D := by
    apply le_of_sq_le_sq _ hD
    rw [sq_abs,eD,budget]
    linarith [sq_nonneg w]
  have hH (i : Fin n) : |H i| ≤ D := by
    apply le_of_sq_le_sq _ hD
    rw [sq_abs,eD,budget]
    exact (Finset.single_le_sum (f := fun j => H j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity))
  have h1 : a * t * w^2 ≤ R * R * D^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_pow]
    gcongr
  have h2 : (∑ j, (cross P x w a d H j)^2 / (2*lam)) ≤
      n * (crossCost n R ^ 2 / (2*lam)) * D^2 := by
    have h (i : Fin n) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (cross_bound ha hw hd hH hA hB i) 2)
      (by positivity : (0:ℝ) ≤ 2*lam)
    have H' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
    simp only [sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H'
    exact H'.trans_eq (by ring)
  have h3 : -(∑ i, 2 * a * w * d i * H i) ≤ n * (2 * R * R) * D^2 := by
    rw [← Finset.sum_neg_distrib]
    have h (i : Fin n) : -(2 * a * w * d i * H i) ≤ 2 * R * D * R * D := by
      apply (neg_le_abs _).trans
      simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      gcongr
      exacts [hd i,hH i]
    have H' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H'
    exact H'.trans_eq (by ring)
  have h4 : a^2 * w * (P.c x * w + s) ≤ R^2 * (R+1) * D^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ R^2 * D * (R * D + D) := by
        gcongr
        apply (abs_add_le _ _).trans
        rw [abs_mul]
        gcongr
      _ = _ := by ring
  rw [← eD,energyCost]
  linarith only [cutoff_coercive hp hx w a d H G s,h1,h2,h3,h4]


structure Cutoff (Q : Cylinder n) (K S : Set (Point n)) (η : Scalar n) (R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  supp : ∀ z ∈ tsupport η, z.2 ≤ Q.b → z ∈ K
  one : ∀ z ∈ S, η z = 1
  val : ∀ z ∈ K, |η z| ≤ R
  time : ∀ z ∈ K, |dt η z| ≤ R
  spatial : ∀ z ∈ K, ∀ i, |dx i η z| ≤ R

def gradSq (g : Fin n → Scalar n) (z : Point n) := ∑ i, g i z ^ 2

theorem grad_int (hg : ∀ i, MemLp (g i) 2 (volume.restrict K)) :
    IntegrableOn (gradSq g) K := by
  unfold gradSq
  simp only [sq]
  exact integrable_finsetSum _ fun i _ => (hg i).integrable_mul (hg i)

theorem budget_int (hw : MemLp w 2 (volume.restrict K)) (hs : MemLp s 2 (volume.restrict K))
    (hH : ∀ i, MemLp (H i) 2 (volume.restrict K)) :
    IntegrableOn (fun z => budget (w z) (s z) (fun i => H i z)) K := by
  have he : (fun z => budget (w z) (s z) (fun i => H i z)) =
      (w * w + s * s) + gradSq H := by ext; simp [budget,gradSq,sq]
  rw [he]
  exact ((hw.integrable_mul hw).add (hs.integrable_mul hs)).add (grad_int hH)

theorem caccioppoli {S : Set (Point n)} {R : ℝ} {m : ℕ}
    (hp : Parabolic Q P lam) (hb : CoeffBound Q K m P R)
    (hf : ∀ L, IsCompact L → L ⊆ Q.region → Fields L J g)
    (hj : Solves Q J) (hg : ∀ i, Solves Q (gradientLaw J.p g i))
    (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hc : Cutoff Q K S η R) (hS : MeasurableSet S) (hsk : S ⊆ K)
    (hfl : ∀ z ∈ K, Flux P J g H s z)
    (herr : MemLp s 2 (volume.restrict K)) (hH : ∀ i, MemLp (H i) 2 (volume.restrict K)) :
    lam * (∫ z in S, gradSq g z) ≤
      energyCost n lam R * ∫ z in K, budget (J.p z) (s z) (fun i => H i z) := by
  have h := hf K hk hs
  have hi := (energy_converges hk h (hc.smooth.mul hc.smooth)).limit
  have htop := energy_top hf hj hg hk hs (hc.smooth.mul hc.smooth) hc.compact.mul_right
    (fun z hz => hc.supp z (tsupport_mul_subset_left hz)) (fun z _ => mul_self_nonneg _)
  have hb' {a : Scalar n} (ha : BoundedJet Q K m a R) (z : Point n) (hz : z ∈ K) :
      |a z| ≤ R := by
    simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] using ha 0 (Nat.zero_le _) z hz
  have hind := ((grad_int h.grad).indicator hS).const_mul lam
  have hcost := (budget_int h.p herr hH).const_mul (energyCost n lam R)
  have hle := integral_mono_ae (hind.add hi) hcost (by
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    simp only [Pi.add_apply]
    erw [energy_tested hc.smooth (hfl z hz)]
    apply le_trans _ (tested_bound (G := fun i => g i z) hp (hs hz)
      (hc.val z hz) (hc.time z hz) (hc.spatial z hz)
      (fun i j => hb' (hb.1 i j) z hz) (fun i => hb' (hb.2.1 i) z hz) (hb' hb.2.2 z hz))
    apply add_le_add_left
    change lam * S.indicator (gradSq g) z ≤ lam * η z ^ 2 * gradSq g z
    by_cases hzs : z ∈ S
    · simp [hzs,hc.one z hzs]
    · rw [indicator_of_notMem hzs,mul_zero]
      have := hp.1
      unfold gradSq
      positivity)
  simp only [Pi.add_apply] at hle
  rw [integral_add hind hi,integral_const_mul,integral_indicator hS,
    Measure.restrict_restrict hS,inter_eq_self_of_subset_left hsk,integral_const_mul] at hle
  exact (le_add_of_nonneg_right htop).trans hle


theorem heat_gradient {S : Set (Point n)} {R : ℝ} {m : ℕ} {f : Scalar n}
    (hp : Parabolic Q P lam) (hb : CoeffBound Q K m P R) (hu : Weak Q P f u)
    (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hc : Cutoff Q K S η R) (hS : MeasurableSet S) (hsk : S ⊆ K) :
    ∃ g : Fin n → Scalar n, (∀ i, Energy Q (g i)) ∧
      (∀ i, Solves Q (gradientLaw u g i)) ∧ Solves Q (heatLaw P f u g) ∧
      lam * (∫ z in S, gradSq g z) ≤
        energyCost n lam R * ∫ z in K, (u z ^ 2 + f z ^ 2) := by
  obtain ⟨g,hg,hg',hj⟩ := weak_laws hp hu
  refine ⟨g,hg,hg',hj,?_⟩
  have hfl (z : Point n) : Flux P (heatLaw P f u g) g (fun _ => 0) f z :=
    ⟨fun i => by simp [heatLaw], rfl⟩
  simpa only [budget,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,add_zero,heatLaw] using
    caccioppoli hp hb (fun K => heat_fields hp hu.1 hu.2.1 hg) hj hg' hk hs hc hS hsk
      (fun z _ => hfl z) (compact_mem hk (hu.1.continuousOn.mono hs))
      (fun _ => MemLp.zero)


theorem compact_patch (Q : Cylinder n) (x : Point n) (r : ℝ) : IsCompact (patch Q x r) :=
  (isCompact_closedBall _ _).inter_right (isClosed_Iic.preimage continuous_snd)

theorem patch_small (hx : x ∈ Q.region) (hn : K ∈ 𝓝[Q.region] x) :
    ∃ r > 0, patch Q x r ⊆ K := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp hn
  have h : Q.space ×ˢ Ioi Q.a ∈ 𝓝 x :=
    (Q.isOpen.prod isOpen_Ioi).mem_nhds ⟨hx.1,hx.2.1⟩
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (ball_mem_nhds x hδ) h)
  refine ⟨r,hr,fun z hz => hd ⟨(hs hz.1).1, (hs hz.1).2.1,(hs hz.1).2.2,hz.2⟩⟩

theorem patch_cutoff (hk : IsCompact K) {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (hs : patch Q x b ⊆ K) (R : ℝ) :
    ∃ η R', R ≤ R' ∧ Cutoff Q K (patch Q x a) η R' := by
  let φ : ContDiffBump x := ⟨a,b,ha,hb⟩
  have hd : ContDiff ℝ ∞ (φ : Scalar n) := φ.contDiff
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (hd.continuous_fderiv (by simp)).continuousOn
  let C := max R (max A B)
  have hbound (z : Point n) (hz : z ∈ K) (e : Point n) (he : ‖e‖ = 1) :
      |fderiv ℝ (φ : Scalar n) z e| ≤ C := by
    rw [← Real.norm_eq_abs]
    apply ((fderiv ℝ (φ : Scalar n) z).le_opNorm e).trans
    rw [he,mul_one]
    exact (hB z hz).trans ((le_max_right A B).trans (le_max_right _ _))
  refine ⟨φ,C,le_max_left _ _,hd,φ.hasCompactSupport,?_,fun z hz =>
    φ.one_of_mem_closedBall hz.1,?_,?_,?_⟩
  · rw [φ.tsupport_eq]
    exact fun z hz ht => hs ⟨hz,ht⟩
  · intro z hz
    rw [← Real.norm_eq_abs]
    exact (hA z hz).trans ((le_max_left A B).trans (le_max_right _ _))
  · exact fun z hz => hbound z hz _ (by simp [Prod.norm_def])
  · exact fun z hz i => hbound z hz _ (by simp [Prod.norm_def,Pi.norm_single])


theorem square_integral {μ : Measure (Point n)} (hu : MemLp u 2 μ) :
    (∫ z, u z ^ 2 ∂μ) = (eLpNorm u 2 μ).toReal ^ 2 := by
  simp only [sq]
  rw [← inner_toLp hu hu,real_inner_self_eq_norm_sq,Lp.norm_def,
    eLpNorm_congr_ae hu.coeFn_toLp,sq]

theorem data_bound {m : ℕ} {f : Scalar n} {F : ℝ}
    (hk : IsCompact K) (hs : K ⊆ Q.region) (hu : Energy Q u)
    (hf : ContDiffOn ℝ ∞ f Q.region) (hF : 0 ≤ F) (hb : BoundedJet Q K m f F) :
    (∫ z in K, (u z ^ 2 + f z ^ 2)) ≤
      (1 + volume.real K) * ((eLpNorm u 2 (volume.restrict K)).toReal + F)^2 := by
  have hv := hu K hk hs
  have hi := (compact_mem (p := 2) hk (hf.continuousOn.mono hs)).integrable_sq
  have hc : IntegrableOn (fun _ => F^2) K :=
    continuousOn_const.integrableOn_compact hk
  have hle := setIntegral_mono_on hi hc hk.measurableSet (fun z hz => by
    have ht := hb 0 (Nat.zero_le _) z hz
    rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at ht
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2)
  rw [setIntegral_const,smul_eq_mul] at hle
  rw [integral_add hv.integrable_sq hi,square_integral hv,add_mul,one_mul]
  apply add_le_add
  · gcongr
    exact le_add_of_nonneg_right hF
  · apply hle.trans
    gcongr
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem enlarge_coeff {R R' : ℝ} {m : ℕ} (hb : CoeffBound Q K m P R)
    (hr : R ≤ R') : CoeffBound Q K m P R' :=
  ⟨fun i j k hk z hz => (hb.1 i j k hk z hz).trans hr,
    fun i k hk z hz => (hb.2.1 i k hk z hz).trans hr,
    fun k hk z hz => (hb.2.2 k hk z hz).trans hr⟩

theorem local_gradient (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hx : x ∈ Q.region) (hn : K ∈ 𝓝[Q.region] x) (lam R : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ patch Q x r ⊆ K ∧
    ∀ P, Parabolic Q P lam → CoeffBound Q K 0 P R →
    ∀ f u, Weak Q P f u → ∀ F : ℝ, 0 ≤ F → BoundedJet Q K 0 f F →
    ∃ g : Fin n → Scalar n, (∀ i, Energy Q (g i)) ∧
      (∀ i, Solves Q (gradientLaw u g i)) ∧ Solves Q (heatLaw P f u g) ∧
      (∫ z in patch Q x r, gradSq g z) ≤
        C * ((eLpNorm u 2 (volume.restrict K)).toReal + F)^2 := by
  obtain ⟨r,hr,hsub⟩ := patch_small hx hn
  obtain ⟨φ,B,hB,hφ⟩ := patch_cutoff hk (half_pos hr) (half_lt_self hr) hsub R
  have hhalf : patch Q x (r/2) ⊆ K := fun z hz =>
    hsub ⟨closedBall_subset_closedBall (half_lt_self hr).le hz.1,hz.2⟩
  let C := energyCost n lam B * (1 + volume.real K) / lam
  refine ⟨r/2,max 1 C,half_pos hr,lt_of_lt_of_le one_pos (le_max_left _ _),hhalf,?_⟩
  intro P hp hb f u hu F hF hf
  obtain ⟨g,hg,hg',hj,h⟩ := heat_gradient hp (enlarge_coeff hb hB) hu hk hs hφ
    (compact_patch _ _ _).measurableSet hhalf
  refine ⟨g,hg,hg',hj,?_⟩
  have hl := hp.1
  have hn' : 0 ≤ energyCost n lam B := by
    unfold energyCost
    have hb' := hb.2.2 0 (by simp) x (mem_of_mem_nhdsWithin hx hn)
    have : 0 ≤ B := ((norm_nonneg _).trans hb').trans hB
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 C) (sq_nonneg _))
  unfold C
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm _ lam,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (data_bound hk hs hu.2.1 hu.1 hF hf) hn')



theorem segment_formula (hv : ContDiff ℝ ∞ v) (hw : Continuous w) (i : Fin n)
    {h : ℝ} (hh : h ≠ 0) (z : Point n)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, dx i v (z + t • (h • axis i)) = w (z + t • (h • axis i))) :
    diff (h • axis i) h v z = ∫ t in Ioc (0 : ℝ) 1, w (z + t • (h • axis i)) := by
  let f := fun t : ℝ => z + t • (h • axis i)
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (v ∘ f) (h * w (f t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hf : HasDerivAt f (h • axis i) t := by
      simpa [f] using (((hasDerivAt_id' t).smul_const (h • axis i)).const_add z)
    have hd := ((hv.differentiable (by simp) (f t)).hasFDerivAt.comp_hasDerivAt t hf)
    rw [map_smul,smul_eq_mul] at hd
    rw [← show dx i v (f t) = w (f t) from he t ht]
    exact hd
  have hc : Continuous (fun t : ℝ => h * w (f t)) := continuous_const.mul
    (hw.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_const_mul] at hs
  rw [diff,div_eq_iff hh,mul_comm]
  simpa [f] using hs.symm

theorem smooth_quotient_estimate {S : Set (Point n)} (hS : MeasurableSet S)
    (hv : ContDiff ℝ ∞ v) (hw : Continuous w) (hm : MemLp w 2)
    (i : Fin n) {h : ℝ} (hh : h ≠ 0)
    (he : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      dx i v (z + t • (h • axis i)) = w (z + t • (h • axis i))) :
    eLpNorm (diff (h • axis i) h v) 2 (volume.restrict S) ≤ eLpNorm w 2 volume := by
  let F : Point n × ℝ → ℝ := fun p => w (p.1 + p.2 • (h • axis i))
  have hF : Measurable F :=
    (hw.comp (continuous_fst.add (continuous_snd.smul continuous_const))).measurable
  have hb : (∫⁻ t in Ioc (0:ℝ) 1, eLpNorm (fun z => F (z,t)) 2 (volume.restrict S)) ≤
      eLpNorm w 2 volume := by
    calc
      _ ≤ ∫⁻ _t in Ioc (0:ℝ) 1, eLpNorm w 2 volume := by
        apply lintegral_mono
        intro t
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
          (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
            (measurePreserving_add_right volume (t • (h • axis i))))
      _ = _ := by simp
  obtain ⟨_,hc⟩ := ExpandedFA.Distributions.minkowski_integral_eLpNorm
    (volume.restrict S) (volume.restrict (Ioc (0:ℝ) 1)) 2 (by simp) (by simp) F hF
    (hb.trans_lt hm.eLpNorm_lt_top)
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (hc.trans hb)
  filter_upwards [ae_restrict_mem hS] with z hz
  exact segment_formula hv hw i hh z (he z hz)


theorem quotient_lipschitz (a : Point n) (h : ℝ) (hu : MemLp u 2)
    (S : Set (Point n)) :
    eLpNorm (diff a h u) 2 (volume.restrict S) ≤
      ‖h⁻¹‖ₑ * (eLpNorm u 2 volume + eLpNorm u 2 volume) := by
  have he : diff a h u = h⁻¹ • ((u ∘ (fun z => z + a)) - u) := by
    ext z
    simp [diff,div_eq_mul_inv,mul_comm]
  apply (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
  rw [he,eLpNorm_const_smul]
  apply mul_le_mul_right
  apply (eLpNorm_sub_le (by simp)).trans
  rw [eLpNorm_comp_measurePreserving hu.aestronglyMeasurable
    (measurePreserving_add_right volume a)]

theorem quotient_limit {S : Set (Point n)} (hS : MeasurableSet S)
    (hk : IsCompact K) (hu : MemLp u 2 (volume.restrict K))
    (hv : MemLp v 2 (volume.restrict K)) (a : Point n) (h : ℝ)
    (hs : S ⊆ K) (ha : ∀ z ∈ S, z + a ∈ K)
    (hbound : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      eLpNorm (diff a h (sm K u ε)) 2 (volume.restrict S) ≤ eLpNorm (sm K v ε) 2 volume) :
    eLpNorm (diff a h u) 2 (volume.restrict S) ≤ eLpNorm v 2 (volume.restrict K) := by
  have h1 := sm_recovery hk hu
  have h2 := sm_recovery hk hv
  have ht := (h2.2.add (tendsto_const_nhds (x := eLpNorm v 2 (volume.restrict K)))).add
    (ENNReal.Tendsto.const_mul (a := ‖h⁻¹‖ₑ) (h1.2.add h1.2) (Or.inr enorm_ne_top))
  simp only [zero_add,mul_zero,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [hbound,self_mem_nhdsWithin] with ε he hε
  have hi := (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr hu
  have hx : diff a h u =ᵐ[volume.restrict S]
      diff a h (sm K u ε) - diff a h (sm K u ε - K.indicator u) := by
    filter_upwards [ae_restrict_mem hS] with z hz
    simp only [Pi.sub_apply,diff,indicator_of_mem (hs hz),indicator_of_mem (ha z hz)]
    ring
  rw [eLpNorm_congr_ae hx]
  refine (eLpNorm_sub_le (by simp)).trans (add_le_add (he.trans ?_)
    (quotient_lipschitz a h ((h1.1 ε hε).sub hi) S))
  have htri := eLpNorm_add_le (μ := volume) (f := sm K v ε - K.indicator v)
    (g := K.indicator v) (p := 2) (by simp)
  rwa [sub_add_cancel,eLpNorm_indicator_eq_eLpNorm_restrict
    hk.measurableSet.nullMeasurableSet] at htri


@[simp] theorem norm_axis (i : Fin n) : ‖axis i‖ = 1 := by
  simp [axis,Prod.norm_def,Pi.norm_single]

theorem patch_move {r R h : ℝ} (i : Fin n) (hr : r + |h| ≤ R)
    {z : Point n} (hz : z ∈ patch Q x r) : z + h • axis i ∈ patch Q x R := by
  refine ⟨?_,by simpa [axis] using (show z.2 ≤ Q.b from hz.2)⟩
  rw [mem_closedBall,dist_comm]
  refine (dist_triangle _ z _).trans ((add_le_add ?_ ?_).trans hr)
  · rw [dist_comm]; exact hz.1
  · rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_axis,Real.norm_eq_abs,mul_one]

theorem causal_patch {r R ε : ℝ} (he : 0 < ε) (hr : r + ε ≤ R)
    {z : Point n} (hz : z ∈ patch Q x r) (hs : patch Q x R ⊆ Q.region) :
    tsupport (fun y => kernel n ε (z-y)) ⊆ patch Q x R ∩ interior Q.region := by
  intro y hy
  have hm : z-y ∈ tsupport (kernel n ε) :=
    tsupport_comp_subset_preimage _ (continuous_const.sub continuous_id) hy
  obtain ⟨hd,ht⟩ := kernel_causal he hm
  rw [mem_closedBall,dist_zero_right,← dist_eq_norm] at hd
  have htime : y.2 < Q.b :=
    (sub_pos.mp (show 0 < z.2 - y.2 from ht)).trans_le hz.2
  have hmem : y ∈ patch Q x R :=
    ⟨(dist_triangle y z x).trans ((add_le_add ((dist_comm y z).le.trans hd)
      (mem_closedBall.mp hz.1)).trans ((add_comm ε r).le.trans hr)),htime.le⟩
  have hq := hs hmem
  rw [Cylinder.region,interior_prod_eq,Q.isOpen.interior_eq,interior_Ioc]
  exact ⟨hmem,hq.1,hq.2.1,htime⟩

theorem spatial_quotient {r R h : ℝ} (hh : h ≠ 0) (hr : r + |h| < R)
    (hs : patch Q x R ⊆ Q.region) (hf : Fields (patch Q x R) J g)
    (i : Fin n) (hg : Solves Q (gradientLaw J.p g i)) :
    eLpNorm (diff (h • axis i) h J.p) 2 (volume.restrict (patch Q x r)) ≤
      eLpNorm (g i) 2 (volume.restrict (patch Q x R)) := by
  have hk := compact_patch Q x R
  have hsub : patch Q x r ⊆ patch Q x R := fun z hz =>
    ⟨closedBall_subset_closedBall ((le_add_of_nonneg_right (abs_nonneg h)).trans hr.le) hz.1,hz.2⟩
  have hS := (compact_patch Q x r).measurableSet
  refine quotient_limit hS hk hf.p (hf.grad i) _ _ hsub (fun _ => patch_move i hr.le) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hr))] with ε he hε
  change ε < R - (r + |h|) at hε
  refine smooth_quotient_estimate hS (sm_smooth hk hf.p ε)
    (sm_smooth hk (hf.grad i) ε).continuous ((sm_recovery hk (hf.grad i)).1 ε he) i hh
    (fun z hz t ht => ?_)
  have ha : r + |t * h| ≤ r + |h| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  rw [smul_smul]
  have H := causal_patch he (by linarith : r + |h| + ε ≤ R) (patch_move i ha hz) hs
  exact dx_sm_grad hk hf i hg (H.trans inter_subset_left) (H.trans inter_subset_right)


/-- Restrict space so both the point and its translate stay in the chart.
The time interval, in particular the later face, is unchanged. -/
def overlap (Q : Cylinder n) (a : Fin n → ℝ) : Cylinder n where
  space := Q.space ∩ (fun y => y+a) ⁻¹' Q.space
  isOpen := Q.isOpen.inter (Q.isOpen.preimage (continuous_id.add continuous_const))
  a := Q.a
  b := Q.b
  lt := Q.lt

theorem overlap_mem {a : Fin n → ℝ} {z : Point n} :
    z ∈ (overlap Q a).region ↔ z ∈ Q.region ∧ z + (a,0) ∈ Q.region := by
  simp [overlap,Cylinder.region,and_assoc,and_left_comm,and_comm]

theorem overlap_int {a : Fin n → ℝ} {z : Point n}
    (hz : z ∈ interior (overlap Q a).region) : z + (a,0) ∈ interior Q.region := by
  rw [Cylinder.region,interior_prod_eq,(overlap Q a).isOpen.interior_eq] at hz
  rw [Cylinder.region,interior_prod_eq,Q.isOpen.interior_eq]
  exact ⟨hz.1.2,by simpa [overlap] using hz.2⟩

theorem parabolic_overlap (hp : Parabolic Q P lam) (a : Fin n → ℝ) :
    Parabolic (overlap Q a) P lam := by
  have hs : (overlap Q a).region ⊆ Q.region := fun _ hz => (overlap_mem.mp hz).1
  exact ⟨hp.1,fun i j => (hp.2.1 i j).mono hs,fun i => (hp.2.2.1 i).mono hs,
    hp.2.2.2.1.mono hs, fun z hz => hp.2.2.2.2 z (hs hz)⟩

theorem coeff_zero {D : Cylinder n} {m : ℕ} {R : ℝ} (hb : CoeffBound Q K m P R) :
    CoeffBound D K 0 P R := by
  have h {v : Scalar n} (hv : BoundedJet Q K m v R) : BoundedJet D K 0 v R := by
    intro j hj z hz
    have := Nat.eq_zero_of_le_zero hj
    subst j
    simpa only [norm_iteratedFDerivWithin_zero] using hv 0 (Nat.zero_le _) z hz
  exact ⟨fun i j => h (hb.1 i j),fun i => h (hb.2.1 i),h hb.2.2⟩

theorem flux_mem (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hp : Parabolic Q P lam) (hf : Fields K J g)
    (hfl : ∀ z ∈ K, Flux P J g H s z) :
    MemLp s 2 (volume.restrict K) ∧ ∀ i, MemLp (H i) 2 (volume.restrict K) := by
  have hmul {a b : Scalar n} (ha : ContDiffOn ℝ ∞ a Q.region)
      (hb : MemLp b 2 (volume.restrict K)) :
      MemLp (fun x => a x * b x) 2 (volume.restrict K) :=
    (compact_mem (p := ⊤) hk (ha.continuousOn.mono hs)).mul hb
  constructor
  · apply (hf.r.sub ((memLp_finsetSum Finset.univ fun i _ =>
      hmul (hp.2.2.1 i) (hf.grad i)).add (hmul hp.2.2.2.1 hf.p))).ae_eq
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    simp only [Pi.sub_apply,Pi.add_apply,(hfl z hz).r]
    ring
  · intro i
    apply ((hf.q i).neg.sub (memLp_finsetSum Finset.univ fun j _ =>
      hmul (hp.2.1 i j) (hf.grad j))).ae_eq
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    simp only [Pi.sub_apply,Pi.neg_apply,(hfl z hz).q]
    ring


def errA (P : Operator n) (g : Fin n → Scalar n) (a : Point n) (h : ℝ) (i : Fin n)
    (z : Point n) := ∑ j, diff a h (P.A i j) z * g j (z + a)

def errB (P : Operator n) (u : Scalar n) (g : Fin n → Scalar n) (a : Point n) (h : ℝ)
    (z : Point n) := (∑ i, diff a h (P.B i) z * g i (z+a)) + diff a h P.c z * u (z+a)

def inc (a : Point n) (h : ℝ) (g : Fin n → Scalar n) : Fin n → Scalar n :=
  fun i => diff a h (g i)

theorem Flux.increment {a : Point n} (h : ℝ)
    (h0 : Flux P J g H s x) (h1 : Flux P J g H s (x+a)) :
    Flux P (J.diffQuot a h) (inc a h g)
      (errA P g a h + inc a h H) (errB P J.p g a h + diff a h s) x := by
  constructor
  · intro i
    simp only [Law.diffQuot,inc,errA,Pi.add_apply]
    rw [← add_assoc,← Finset.sum_add_distrib]
    simp only [product_difference,← Finset.sum_div,Finset.sum_sub_distrib]
    unfold diff
    rw [h0.q,h1.q]
    ring
  · simp only [Law.diffQuot,inc,errB,Pi.add_apply]
    have he :
        (∑ i, P.B i x * diff a h (g i) x) + (∑ i, diff a h (P.B i) x * g i (x+a)) =
        ((∑ i, P.B i (x+a) * g i (x+a)) - (∑ i, P.B i x * g i x)) / h := by
      rw [← Finset.sum_add_distrib]
      simp only [product_difference,← Finset.sum_div,Finset.sum_sub_distrib]
    have hc := product_difference a h P.c J.p x
    unfold diff at *
    rw [h0.r,h1.r]
    linear_combination -he - hc

theorem derivative_laws {a : Fin n → ℝ} (h : ℝ)
    (hf : ∀ K, IsCompact K → K ⊆ Q.region → Fields K J g)
    (hj : Solves Q J) (hg : ∀ i, Solves Q (gradientLaw J.p g i)) :
    (∀ K, IsCompact K → K ⊆ (overlap Q a).region →
      Fields K (J.diffQuot (a,0) h) (inc (a,0) h g)) ∧
    Solves (overlap Q a) (J.diffQuot (a,0) h) ∧
    ∀ i, Solves (overlap Q a) (gradientLaw (diff (a,0) h J.p) (inc (a,0) h g) i) := by
  have hs : (overlap Q a).region ⊆ Q.region := fun _ hz => (overlap_mem.mp hz).1
  refine ⟨fun K hk hK => ?_,hj.diffQuot _ _ (interior_mono hs) (fun _ => overlap_int),
    fun i => ?_⟩
  · exact Fields.diffQuot h hk (hf K hk (hK.trans hs))
      (hf _ (hk.image (continuous_id.add continuous_const)) (by
        rintro _ ⟨z,hz,rfl⟩
        exact (overlap_mem.mp (hK hz)).2))
  · have e : (gradientLaw J.p g i).diffQuot (a,0) h =
        gradientLaw (diff (a,0) h J.p) (inc (a,0) h g) i := by
      have hzero : diff (a,0) h 0 = 0 := by ext; simp [diff]
      simp only [Law.diffQuot,gradientLaw,hzero,inc]
      congr 1
      funext j
      split <;> simp [hzero]
    rw [← e]
    exact (hg i).diffQuot _ _ (interior_mono hs) (fun _ => overlap_int)


/-- Estimate for a spatial difference, allowing a preexisting source and
flux. The same cutoff and coercivity constant work for all allowed shifts. -/
theorem difference_energy {S : Set (Point n)} {R : ℝ} {m : ℕ} (a : Fin n → ℝ) (h : ℝ)
    (hp : Parabolic Q P lam) (hb : CoeffBound Q K m P R)
    (hf : ∀ L, IsCompact L → L ⊆ Q.region → Fields L J g)
    (hj : Solves Q J) (hg : ∀ i, Solves Q (gradientLaw J.p g i))
    (hk : IsCompact K) (hs : K ⊆ Q.region) (ha : ∀ z ∈ K, z + (a,0) ∈ Q.region)
    (hc : Cutoff Q K S η R) (hS : MeasurableSet S) (hsk : S ⊆ K)
    (hfl : ∀ z ∈ Q.region, Flux P J g H s z) :
    let d := ((a,0) : Point n)
    let W := errA P g d h + inc d h H
    let F := errB P J.p g d h + diff d h s
    let B := fun z => budget (diff d h J.p z) (F z) (fun j => W j z)
    IntegrableOn B K ∧ lam * (∫ z in S, gradSq (inc d h g) z) ≤
      energyCost n lam R * ∫ z in K, B z := by
  intro d W F B
  have hsub : K ⊆ (overlap Q a).region :=
    fun z hz => overlap_mem.mpr ⟨hs hz,ha z hz⟩
  have hfl' (z : Point n) (hz : z ∈ K) : Flux P (J.diffQuot d h) (inc d h g) W F z :=
    (hfl z (hs hz)).increment h (hfl _ (ha z hz))
  obtain ⟨hf',hj',hg'⟩ := derivative_laws (a := a) h hf hj hg
  have hp' := parabolic_overlap hp a
  have hfields := hf' K hk hsub
  obtain ⟨herr,hH⟩ := flux_mem hk hsub hp' hfields hfl'
  have hc' : Cutoff (overlap Q a) K S η R :=
    ⟨hc.smooth,hc.compact,hc.supp,hc.one,hc.val,hc.time,hc.spatial⟩
  exact ⟨budget_int hfields.p herr hH, caccioppoli hp' (coeff_zero hb)
    hf' hj' hg' hk hsub hc' hS hsk hfl' herr hH⟩

theorem patch_segment {r R h : ℝ} (i : Fin n) (hr : r + |h| ≤ R)
    {z : Point n} (hz : z ∈ patch Q x r) :
    segment ℝ z (z + h • axis i) ⊆ patch Q x R := by
  rw [segment_eq_image']
  rintro _ ⟨t,ht,rfl⟩
  simp only [add_sub_cancel_left,smul_smul]
  apply patch_move i _ hz
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) ht.2) r).trans hr

theorem dot_estimate {a b : Fin n → ℝ} {R : ℝ} (ha : ∀ i, |a i| ≤ R) :
    (∑ i, a i * b i)^2 ≤ n * R^2 * (∑ i, b i ^ 2) := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h (i : Fin n) : a i ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) _
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)


def errCost (n : ℕ) (R : ℝ) := (3 + n) * (n : ℝ) * R^2 + 3 * R^2

theorem increment_budget {r b h R F : ℝ} {m : ℕ} {f : Scalar n}
    (hp : Parabolic Q P lam) (hb : CoeffBound Q (patch Q x b) m P R)
    (hf : ContDiffOn ℝ ∞ f Q.region) (hF : BoundedJet Q (patch Q x b) m f F)
    (hm : 1 ≤ m) (hs : patch Q x b ⊆ Q.region)
    (i : Fin n) (hh : h ≠ 0) (hr : r + |h| ≤ b)
    {z : Point n} (hz : z ∈ patch Q x r) :
    let a := h • axis i
    budget (diff a h u z) (errB P u g a h z + diff a h f z)
        (fun j => errA P g a h j z) ≤
      diff a h u z ^ 2 + 3 * F^2 +
        errCost n R * (gradSq g (z+a) + u (z+a)^2) := by
  intro a
  have seg := patch_segment i hr hz
  have step {v : Scalar n} {C : ℝ} (hd : ContDiffOn ℝ ∞ v Q.region)
      (hc : BoundedJet Q (patch Q x b) m v C) : |diff a h v z| ≤ C := by
    simpa only [Real.norm_eq_abs,norm_axis,mul_one] using diff_bound hm hd hc hs seg hh
  have ha (j : Fin n) : errA P g a h j z ^ 2 ≤ n * R^2 * gradSq g (z+a) :=
    dot_estimate (a := fun k => diff a h (P.A j k) z) (b := fun k => g k (z+a))
      fun k => step (hp.2.1 j k) (hb.1 j k)
  have hat := Finset.sum_le_sum (s := Finset.univ) fun j _ => ha j
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hat
  have hbt := dot_estimate (a := fun k => diff a h (P.B k) z) (b := fun k => g k (z+a))
    (fun k => step (hp.2.2.1 k) (hb.2.1 k))
  have hct : (diff a h P.c z * u (z+a))^2 ≤ R^2 * u (z+a)^2 := by
    rw [mul_pow,← sq_abs (diff a h P.c z)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (step hp.2.2.2.1 hb.2.2) _) (sq_nonneg _)
  have hft : diff a h f z ^ 2 ≤ F^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (step hf hF) _
  have three (A B C : ℝ) : (A+B+C)^2 ≤ 3 * (A^2+B^2+C^2) := by
    nlinarith [sq_nonneg (A-B),sq_nonneg (B-C),sq_nonneg (C-A)]
  have hsource : (errB P u g a h z + diff a h f z)^2 ≤
      3 * (n * R^2 * gradSq g (z+a) + R^2 * u (z+a)^2 + F^2) :=
    (three _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hbt hct) hft) (by norm_num))
  have hg0 : 0 ≤ gradSq g (z+a) := by unfold gradSq; positivity
  unfold budget errCost
  linarith only [hat,hsource,show 0 ≤ 3 * R^2 * gradSq g (z+a) by positivity,
    show 0 ≤ (3 + n : ℝ) * n * R^2 * u (z+a)^2 by positivity]

theorem shift_integral {S : Set (Point n)} (a : Point n)
    (hv : IntegrableOn v K) (hn : ∀ z ∈ K, 0 ≤ v z) (hk : MeasurableSet K)
    (ha : ∀ z ∈ S, z+a ∈ K) :
    IntegrableOn (fun z => v (z+a)) S ∧ (∫ z in S, v (z+a)) ≤ ∫ z in K, v z := by
  have hs : (fun z => z+a) '' S ⊆ K := image_subset_iff.mpr ha
  have he : MeasurableEmbedding (fun z => z+a) := (Homeomorph.addRight a).measurableEmbedding
  have mp := (measurePreserving_add_right volume a).restrict_image_emb he S
  refine ⟨mp.integrable_comp_of_integrable (hv.mono_set hs),?_⟩
  rw [mp.integral_comp he v]
  exact setIntegral_mono_set hv ((ae_restrict_mem hk).mono hn) (Eventually.of_forall hs)


theorem patch_mono {r b : ℝ} (hr : r ≤ b) :
    patch Q x r ⊆ patch Q x b :=
  fun _ hz => ⟨closedBall_subset_closedBall hr hz.1,hz.2⟩

theorem square_quotient {r b h : ℝ} (hh : h ≠ 0) (hr : r + |h| < b)
    (hs : patch Q x b ⊆ Q.region) (hf : Fields (patch Q x b) J g)
    (i : Fin n) (hg : Solves Q (gradientLaw J.p g i)) :
    IntegrableOn (fun z => diff (h • axis i) h J.p z ^ 2) (patch Q x r) ∧
    (∫ z in patch Q x r, diff (h • axis i) h J.p z ^ 2) ≤
      ∫ z in patch Q x b, gradSq g z := by
  have hsub := patch_mono (x := x) (Q := Q) ((le_add_of_nonneg_right (abs_nonneg h)).trans hr.le)
  have hsub' : (fun z => z + h • axis i) '' patch Q x r ⊆ patch Q x b :=
    image_subset_iff.mpr fun _ => patch_move i hr.le
  have hd := diff_mem (h • axis i) h (compact_patch Q x r)
    (hf.p.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hf.p.mono_measure (Measure.restrict_mono hsub' le_rfl))
  refine ⟨hd.integrable_sq,le_trans ?_
    (setIntegral_mono_on (hf.grad i).integrable_sq (grad_int hf.grad)
    (compact_patch Q x b).measurableSet fun z _ => Finset.single_le_sum
      (f := fun j => g j z ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))⟩
  rw [square_integral hd,square_integral (hf.grad i)]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (hf.grad i).eLpNorm_ne_top (spatial_quotient hh hr hs hf i hg)) _

def secondCost (n : ℕ) (lam R : ℝ) (S : Set (Point n)) (b : ℝ) (u : Scalar n)
    (g : Fin n → Scalar n) (F : ℝ) (Q : Cylinder n) (x : Point n) :=
  energyCost n lam R *
    ((∫ z in patch Q x b, gradSq g z) + volume.real S * (3 * F^2) +
     errCost n R * (∫ z in patch Q x b, (gradSq g z + u z ^ 2)))

theorem heat_second {S : Set (Point n)} {r b h R F : ℝ} {m : ℕ} {f : Scalar n}
    (hp : Parabolic Q P lam) (hb : CoeffBound Q (patch Q x b) m P R)
    (hf : ContDiffOn ℝ ∞ f Q.region) (hF : BoundedJet Q (patch Q x b) m f F)
    (hm : 1 ≤ m) (hs : patch Q x b ⊆ Q.region) (hR : 0 ≤ R)
    (hu : Energy Q u) (heg : ∀ i, Energy Q (g i))
    (hj : Solves Q (heatLaw P f u g)) (hg : ∀ i, Solves Q (gradientLaw u g i))
    (hc : Cutoff Q (patch Q x r) S η R) (hS : MeasurableSet S) (hsk : S ⊆ patch Q x r)
    (i : Fin n) (hh : h ≠ 0) (hr : r + |h| < b) :
    lam * (∫ z in S, gradSq (inc (h • axis i) h g) z) ≤
      secondCost n lam R (patch Q x r) b u g F Q x := by
  let a := h • axis i
  have hk := compact_patch Q x r
  have hL := compact_patch Q x b
  have hsub := patch_mono (x := x) (Q := Q) ((le_add_of_nonneg_right (abs_nonneg h)).trans hr.le)
  have hmove : ∀ z ∈ patch Q x r, z+a ∈ patch Q x b := fun _ => patch_move i hr.le
  have hfields := heat_fields hp hf hu heg hL hs
  have hfl (z : Point n) (_ : z ∈ Q.region) :
      Flux P (heatLaw P f u g) g (fun _ => 0) f z :=
    ⟨fun j => by simp [heatLaw],rfl⟩
  have hb' : CoeffBound Q (patch Q x r) m P R :=
    ⟨fun j k d hd z hz => hb.1 j k d hd z (hsub hz),
      fun j d hd z hz => hb.2.1 j d hd z (hsub hz),
      fun d hd z hz => hb.2.2 d hd z (hsub hz)⟩
  have he := difference_energy (h • Pi.single i (1:ℝ)) h hp hb'
    (fun L => heat_fields hp hf hu heg) hj hg hk (hsub.trans hs)
    (fun z hz => by simpa [a,axis,Prod.smul_mk] using hs (hmove z hz)) hc hS hsk hfl
  have ha : (h • Pi.single i (1:ℝ), (0:ℝ)) = a := by simp [a,axis,Prod.smul_mk]
  have hzero : inc a h (fun _ => 0) = 0 := by ext; simp [inc,diff]
  simp only [ha,hzero,Pi.zero_apply,add_zero,Pi.add_apply,heatLaw] at he
  obtain ⟨hi,he⟩ := he
  have hl := hp.1
  have hcost : 0 ≤ energyCost n lam R := by unfold energyCost; positivity
  apply he.trans
  unfold secondCost
  apply mul_le_mul_of_nonneg_left _ hcost
  obtain ⟨hd,hd'⟩ := square_quotient hh hr hs hfields i (hg i)
  have hbase : IntegrableOn (fun z => gradSq g z + u z ^ 2) (patch Q x b) :=
    (grad_int hfields.grad).add hfields.p.integrable_sq
  obtain ⟨ht,ht'⟩ := shift_integral a hbase
    (fun z _ => by unfold gradSq; positivity) hL.measurableSet hmove
  have hconst : IntegrableOn (fun _ => 3 * F^2) (patch Q x r) :=
    continuousOn_const.integrableOn_compact hk
  have hright : IntegrableOn (fun z => diff a h u z ^ 2 + 3 * F^2 +
      errCost n R * (gradSq g (z+a) + u (z+a)^2)) (patch Q x r) :=
    (hd.add hconst).add (ht.const_mul _)
  apply (setIntegral_mono_on hi hright hk.measurableSet
    (fun z hz => increment_budget hp hb hf hF hm hs i hh hr.le hz)).trans
  have hsum : IntegrableOn (fun z => diff a h u z ^ 2 + 3 * F^2) (patch Q x r) :=
    hd.add hconst
  erw [integral_add hsum (ht.const_mul _),integral_add hd hconst,setIntegral_const,
    smul_eq_mul,integral_const_mul]
  exact add_le_add (add_le_add hd' le_rfl)
    (mul_le_mul_of_nonneg_left ht' (by unfold errCost; positivity))



/-- A bounded L² family admits a representative realizing every converging
test pairing. This avoids making any sequential separability assumption. -/
theorem pairing_limit {μ : Measure (Point n)} {F : ℝ → Scalar n} {C : ℝ}
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), MemLp (F h) 2 μ ∧ (∫ z, F h z ^ 2 ∂μ) ≤ C) :
    ∃ v : Scalar n, MemLp v 2 μ ∧ (∫ z, v z ^ 2 ∂μ) ≤ C ∧
      ∀ φ : Scalar n, MemLp φ 2 μ → ∀ c : ℝ,
      Tendsto (fun h => ∫ z, φ z * F h z ∂μ) (𝓝[>] 0) (𝓝 c) →
      (∫ z, φ z * v z ∂μ) = c := by
  classical
  let E := Lp ℝ 2 μ
  let D := InnerProductSpace.toDual ℝ E
  let A (h : ℝ) : E := if hF : MemLp (F h) 2 μ then hF.toLp _ else 0
  let U (h : ℝ) := StrongDual.toWeakDual (D (A h))
  have hC : 0 ≤ C := by
    obtain ⟨h,_,he⟩ := hb.exists
    exact (integral_nonneg fun z => sq_nonneg _).trans he
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) (Real.sqrt C)
  have hm : map U (𝓝[>] 0) ≤ 𝓟 (WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ E) (Real.sqrt C)) := by
    rw [le_principal_iff,mem_map]
    filter_upwards [hb] with h hh
    change dist (D (A h)) 0 ≤ Real.sqrt C
    rw [dist_zero_right,D.norm_map]
    rw [show A h = hh.1.toLp _ from dite_eq_left hh.1]
    apply Real.le_sqrt_of_sq_le
    exact (congrArg (fun r : ℝ => r^2) (Lp.norm_toLp _ hh.1)).le.trans
      ((square_integral hh.1).symm.le.trans hh.2)
  obtain ⟨l,hl,hcl⟩ := hc.exists_clusterPt hm
  let V := D.symm (WeakDual.toStrongDual l)
  have hn : ‖V‖ ≤ Real.sqrt C := by
    rw [show V = _ from rfl,D.symm.norm_map]
    exact mem_closedBall_zero_iff.mp hl
  have hV := Lp.memLp V
  refine ⟨V,hV,?_,?_⟩
  · rw [square_integral hV,← Lp.norm_def]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hC)
  intro φ hφ c ht
  let ev := fun y : WeakDual ℝ E => y (hφ.toLp φ)
  have he : Tendsto ev (map U (𝓝[>] 0)) (𝓝 c) := by
    rw [tendsto_map'_iff]
    apply ht.congr'
    filter_upwards [hb] with h hh
    change _ = inner ℝ (A h) (hφ.toLp φ)
    rw [show A h = hh.1.toLp _ from dite_eq_left hh.1]
    exact (inner_toLp hφ hh.1).symm
  have heq : ev l = c := by
    have : (𝓝 (ev l) ⊓ 𝓝 c).NeBot := hcl.map (WeakDual.eval_continuous _).continuousAt he
    exact tendsto_nhds_unique (f := id) (tendsto_id.mono_left inf_le_left) (tendsto_id.mono_left inf_le_right)
  rw [← inner_toLp hφ hV,Lp.toLp_coeFn]
  change inner ℝ V (hφ.toLp φ) = c
  unfold V D
  rw [InnerProductSpace.toDual_symm_apply]
  exact heq


theorem translation_pair {φ : Scalar n} (hk : IsCompact K) (hu : IntegrableOn u K)
    (hc : ContDiff ℝ ∞ φ) (hp : HasCompactSupport φ) (hs : tsupport φ ⊆ K)
    (a : Point n) :
    HasDerivAt (fun t : ℝ => ∫ z, φ z * K.indicator u (z + t • a))
      (-(∫ z in K, directional a φ z * u z)) 0 := by
  let ψ := φ ∘ (fun x => -x)
  have hψ : ContDiff ℝ ∞ ψ := hc.comp contDiff_neg
  have hψ' : HasCompactSupport ψ := hp.comp_homeomorph (Homeomorph.neg _)
  have he : (fun y : Point n => ψ (0-y)) = φ := by ext; simp [ψ]
  have hs' : tsupport (fun y => ψ (0-y)) ⊆ K := by rwa [he]
  have hid := (test_mollify hk hu hψ' hψ hs' a).2
  rw [he] at hid
  have hd : fderiv ℝ (mollify K ψ u) 0 a = -(∫ z in K, directional a φ z * u z) := by
    have hz (z : Point n) (hz : z ∉ K) : directional a φ z * u z = 0 := by
      have h0 : fderiv ℝ φ z = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hz (hs (tsupport_fderiv_subset ℝ h)))
      simp [directional,h0]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simp only [directional,mul_comm _ (u _)]
    exact neg_eq_iff_eq_neg.mp hid.symm
  have hsm : ContDiff ℝ ∞ (mollify K ψ u) :=
    hψ'.contDiff_convolution_right _
      ((integrable_indicator_iff hk.measurableSet).mpr hu).locallyIntegrable hψ
  have hline : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const a
  have hd' := ((hsm.differentiable (by simp) ((0:ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0 hline)
  simp only [zero_smul,hd] at hd'
  convert hd' using 1
  funext t
  rw [Function.comp_apply,mollify,convolution_mul,
    ← integral_add_right_eq_self (fun z => K.indicator u z * ψ (t • a - z)) (t • a)]
  simp [ψ,mul_comm]


theorem quotient_pair {φ : Scalar n} (hk : IsCompact K) (hu : IntegrableOn u K)
    (hc : ContDiff ℝ ∞ φ) (hp : HasCompactSupport φ) (hs : tsupport φ ⊆ interior K)
    (i : Fin n) :
    Tendsto (fun h : ℝ => ∫ z in K, φ z * diff (h • axis i) h u z) (𝓝[>] 0)
      (𝓝 (-(∫ z in K, directional (axis i) φ z * u z))) := by
  have hsk := hs.trans interior_subset
  obtain ⟨δ,hδ,hd⟩ := hp.isCompact.exists_cthickening_subset_open isOpen_interior hs
  have htu := (integrable_indicator_iff hk.measurableSet).mpr hu
  obtain ⟨C,hC⟩ := hp.exists_bound_of_continuous hc.continuous
  have hi (a : Point n) : Integrable (fun z => φ z * K.indicator u (z+a)) :=
    (htu.comp_add_right a).bdd_mul hc.continuous.aestronglyMeasurable
      (Eventually.of_forall hC)
  apply (translation_pair hk hu hc hp hsk (axis i)).tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with h hh hlt
  change 0 < h at hh
  change h < δ at hlt
  rw [zero_add,← integral_sub (hi _) (hi _),← integral_smul,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun h => hz (hsk h))) _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ tsupport φ
  · have hy : z + h • axis i ∈ K := interior_subset (hd
      (mem_cthickening_of_dist_le _ z δ _ hz (by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_axis,mul_one,Real.norm_eq_abs,
          abs_of_pos hh]
        exact hlt.le)))
    simp only [zero_smul,add_zero,indicator_of_mem hy,indicator_of_mem (hsk hz),smul_eq_mul,diff]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem quotient_converse {C : ℝ} (hk : IsCompact K) (hu : MemLp u 2 (volume.restrict K))
    (i : Fin n) (hb : ∀ᶠ h in 𝓝[>] (0:ℝ),
      MemLp (diff (h • axis i) h u) 2 (volume.restrict K) ∧
      (∫ z in K, diff (h • axis i) h u z ^ 2) ≤ C) :
    ∃ v, MemLp v 2 (volume.restrict K) ∧ (∫ z in K, v z ^ 2) ≤ C ∧
      WeakPartial K (axis i) u v := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  obtain ⟨v,hv,he,ht⟩ := pairing_limit (F := fun h => diff (h • axis i) h u) hb
  exact ⟨v,hv,he,fun φ hc hp hs => ht φ (compact_mem hk hc.continuous.continuousOn) _
    (quotient_pair hk (hu.integrable (by simp)) hc hp hs i)⟩


theorem second_derivative {r b R F : ℝ} {m : ℕ} {f : Scalar n}
    (hp : Parabolic Q P lam) (hb : CoeffBound Q (patch Q x b) m P R)
    (hf : ContDiffOn ℝ ∞ f Q.region) (hF : BoundedJet Q (patch Q x b) m f F)
    (hm : 1 ≤ m) (hs : patch Q x b ⊆ Q.region) (hR : 0 ≤ R)
    (hu : Energy Q u) (heg : ∀ i, Energy Q (g i))
    (hj : Solves Q (heatLaw P f u g)) (hg : ∀ i, Solves Q (gradientLaw u g i))
    (hr : r < b) (hc : Cutoff Q (patch Q x r) K η R) (hk : IsCompact K)
    (hsk : K ⊆ patch Q x r) (i j : Fin n) :
    ∃ v, MemLp v 2 (volume.restrict K) ∧
      (∫ z in K, v z ^ 2) ≤ secondCost n lam R (patch Q x r) b u g F Q x / lam ∧
      WeakPartial K (axis i) (g j) v := by
  have hK := hsk.trans ((patch_mono hr.le).trans hs)
  apply quotient_converse hk (heg j _ hk hK)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hr))] with h hh hsmall
  change 0 < h at hh
  change h < b - r at hsmall
  have hm' : r + |h| < b := by rw [abs_of_pos hh]; linarith
  have hsub : (fun z => z + h • axis i) '' K ⊆ Q.region :=
    image_subset_iff.mpr fun z hz => hs (patch_move i hm'.le (hsk hz))
  have hi (k : Fin n) : MemLp (inc (h • axis i) h g k) 2 (volume.restrict K) :=
    diff_mem _ _ hk (heg k _ hk hK)
      (heg k _ (hk.image (continuous_id.add continuous_const)) hsub)
  refine ⟨hi j,?_⟩
  have H := heat_second hp hb hf hF hm hs hR hu heg hj hg hc hk.measurableSet hsk i hh.ne' hm'
  apply le_trans _ ((le_div_iff₀ hp.1).mpr ((mul_comm _ lam).le.trans H))
  exact setIntegral_mono_on (hi j).integrable_sq (grad_int hi) hk.measurableSet
    (fun z _ => Finset.single_le_sum (f := fun k => inc (h • axis i) h g k z ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))


theorem second_cost_bound {r b lam R F C N : ℝ}
    (hl : 0 < lam) (hR : 0 ≤ R)
    (hg : IntegrableOn (gradSq g) (patch Q x b))
    (hu : IntegrableOn (fun z => u z ^ 2) (patch Q x b))
    (hg' : (∫ z in patch Q x b, gradSq g z) ≤ C * N^2)
    (hu' : (∫ z in patch Q x b, u z ^ 2) ≤ N^2) (hf : F^2 ≤ N^2) :
    secondCost n lam R (patch Q x r) b u g F Q x / lam ≤
      (energyCost n lam R *
        (C + volume.real (patch Q x r) * 3 + errCost n R * (C + 1)) / lam) * N^2 := by
  have hc : 0 ≤ energyCost n lam R := by unfold energyCost; positivity
  have he : 0 ≤ errCost n R := by unfold errCost; positivity
  unfold secondCost
  rw [integral_add hg hu,div_mul_eq_mul_div,mul_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  apply mul_le_mul_of_nonneg_left _ hc
  simp only [add_mul,mul_assoc,one_mul]
  gcongr

/-- The first two spatial orders controlled simultaneously on a relative
patch, uniformly over weak solutions and bounded coefficient families. -/
theorem local_second (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hx : x ∈ Q.region) (hn : K ∈ 𝓝[Q.region] x) (lam R : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ patch Q x r ⊆ K ∧
    ∀ P, Parabolic Q P lam → CoeffBound Q K 1 P R →
    ∀ f u, Weak Q P f u → ∀ F : ℝ, 0 ≤ F → BoundedJet Q K 1 f F →
    let N := (eLpNorm u 2 (volume.restrict K)).toReal + F
    ∃ g : Fin n → Scalar n, (∀ i, Energy Q (g i)) ∧
      (∀ i, Solves Q (gradientLaw u g i)) ∧ Solves Q (heatLaw P f u g) ∧
      (∫ z in patch Q x r, gradSq g z) ≤ C * N^2 ∧
      ∀ i j, ∃ v, MemLp v 2 (volume.restrict (patch Q x r)) ∧
        (∫ z in patch Q x r, v z ^ 2) ≤ C * N^2 ∧
        WeakPartial (patch Q x r) (axis i) (g j) v := by
  obtain ⟨b,C,hb,hC,hbk,hgrad⟩ := local_gradient hk hs hx hn lam R
  let a := b / 2
  let r := a / 2
  have ha : 0 < a := half_pos hb
  have hr : 0 < r := half_pos ha
  have hab : a < b := half_lt_self hb
  have hra : r < a := half_lt_self ha
  have hrb := patch_mono (Q := Q) (x := x) (hra.trans hab).le
  obtain ⟨η,B,hB,hη⟩ := patch_cutoff (compact_patch Q x a)
    hr hra (Subset.rfl : patch Q x a ⊆ patch Q x a) (max 0 R)
  let D := energyCost n lam B *
      (C + volume.real (patch Q x a) * 3 + errCost n B * (C + 1)) / lam
  refine ⟨r,max C D,hr,hC.trans_le (le_max_left _ _),hrb.trans hbk,?_⟩
  intro P hp hP f u hu F hF hf N
  obtain ⟨g,heg,hg,hj,hg'⟩ := hgrad P hp (coeff_zero hP) f u hu F hF
    (fun j h z hz => hf j (h.trans (Nat.zero_le _)) z hz)
  have hk' := compact_patch Q x b
  have hsub := hbk.trans hs
  have hgi := grad_int (fun i => heg i _ hk' hsub)
  refine ⟨g,heg,hg,hj,?_,?_⟩
  · exact (setIntegral_mono_set hgi (Eventually.of_forall (fun z => by
      change 0 ≤ gradSq g z
      unfold gradSq
      positivity)) (Eventually.of_forall hrb)).trans
      (hg'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  intro i j
  have hP' : CoeffBound Q (patch Q x b) 1 P B := by
    have h := enlarge_coeff hP ((le_max_right 0 R).trans hB)
    exact ⟨fun i j d hd z hz => h.1 i j d hd z (hbk hz),
      fun i d hd z hz => h.2.1 i d hd z (hbk hz),
      fun d hd z hz => h.2.2 d hd z (hbk hz)⟩
  have hB' := (le_max_left 0 R).trans hB
  obtain ⟨v,hv,hv',hw⟩ := second_derivative hp hP' hu.1
    (fun d hd z hz => hf d hd z (hbk hz)) le_rfl hsub hB' hu.2.1 heg hj hg hab
    hη (compact_patch _ _ _) (patch_mono hra.le) i j
  have hi := (hu.2.1 _ hk hs).integrable_sq
  have hu' : (∫ z in patch Q x b, u z ^ 2) ≤ N^2 := by
    apply (setIntegral_mono_set hi (Eventually.of_forall fun z => sq_nonneg _)
      (Eventually.of_forall hbk)).trans
    rw [square_integral (hu.2.1 _ hk hs)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_add_of_nonneg_right hF) _
  exact ⟨v,hv,hv'.trans ((second_cost_bound hp.1 hB' hgi (IntegrableOn.mono_set hi hbk) hg' hu'
    (pow_le_pow_left₀ hF (le_add_of_nonneg_left ENNReal.toReal_nonneg) 2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))),hw⟩



variable {a : Point n} {φ : Scalar n}

theorem test_partial_mem (hk : IsCompact K) (hc : ContDiff ℝ ∞ φ) (a : Point n) :
    MemLp (directional a φ) 2 (volume.restrict K) :=
  compact_mem hk ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn

theorem HasPartial.sum {ι : Type} [Fintype ι] {U V : ι → Scalar n}
    (hk : IsCompact K) (h : ∀ i, HasPartial K a (U i) (V i)) :
    HasPartial K a (fun z => ∑ i, U i z) (fun z => ∑ i, V i z) := by
  refine ⟨memLp_finsetSum _ (fun i _ => (h i).val),
    memLp_finsetSum _ (fun i _ => (h i).der),?_⟩
  intro φ hc hp hs
  have h1 (i : ι) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun z => φ z * V i z) K :=
    (compact_mem (p := 2) hk hc.continuous.continuousOn).integrable_mul (h i).der
  have h2 (i : ι) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun z => directional a φ z * U i z) K :=
    (test_partial_mem hk hc a).integrable_mul (h i).val
  simp only [Finset.mul_sum,integral_finsetSum _ h1,integral_finsetSum _ h2,
    (h _).weak φ hc hp hs,Finset.sum_neg_distrib]

def coeffDer (Q : Cylinder n) (a : Point n) (v : Scalar n) (x : Point n) :=
  fderivWithin ℝ v Q.region x a

theorem test_product (hs : tsupport φ ⊆ interior K)
    (hc : ContDiff ℝ ∞ φ) (hv : ContDiffOn ℝ ∞ v Q.region) (hk : K ⊆ Q.region) :
    ContDiff ℝ ∞ (φ * v) ∧ ∀ z, directional a (φ * v) z =
      directional a φ z * v z + φ z * coeffDer Q a v z := by
  have h (z : Point n) (hz : z ∈ tsupport φ) : Q.region ∈ 𝓝 z :=
    mem_of_superset (mem_interior_iff_mem_nhds.mp (hs hz)) hk
  have h0 (z : Point n) (hz : z ∉ tsupport φ) : (φ * v) =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with x hx
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from hx)]
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport φ
    · exact hc.contDiffAt.mul (hv.contDiffAt (h z hz))
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (h0 z hz)
  · intro z
    by_cases hz : z ∈ tsupport φ
    · unfold directional coeffDer
      rw [fderiv_mul (hc.differentiable (by simp) z)
        ((hv.contDiffAt (h z hz)).differentiableAt (by simp)),fderivWithin_of_mem_nhds (h z hz)]
      simp [mul_comm,add_comm]
    · have hd : fderiv ℝ φ z = 0 := image_eq_zero_of_notMem_tsupport
        (fun hy => hz (tsupport_fderiv_subset ℝ hy))
      unfold directional
      rw [(h0 z hz).fderiv_eq]
      simp [hd,image_eq_zero_of_notMem_tsupport hz]

theorem HasPartial.mul_smooth (hk : IsCompact K) (hs : K ⊆ Q.region)
    (h : HasPartial K a u w) (hv : ContDiffOn ℝ ∞ v Q.region) :
    HasPartial K a (fun z => v z * u z)
      (fun z => v z * w z + coeffDer Q a v z * u z) := by
  have hd : ContinuousOn (coeffDer Q a v) K :=
    ((hv.continuousOn_fderivWithin (Q.isOpen.uniqueDiffOn.prod (uniqueDiffOn_Ioc _ _))
      (by simp)).clm_apply continuousOn_const).mono hs
  have h1 := compact_mem (p := ⊤) hk (hv.continuousOn.mono hs)
  have h2 := compact_mem (p := ⊤) hk hd
  have hw : MemLp (v * w) 2 (volume.restrict K) := h1.mul h.der
  have hu : MemLp (v * u) 2 (volume.restrict K) := h1.mul h.val
  have hd' : MemLp (coeffDer Q a v * u) 2 (volume.restrict K) := h2.mul h.val
  refine ⟨hu,hw.add hd',?_⟩
  intro φ hc hp hsup
  obtain ⟨hφ,he⟩ := test_product (a := a) hsup hc hv hs
  have H := h.weak (φ*v) hφ hp.mul_right (tsupport_mul_subset_left.trans hsup)
  have hφ' := compact_mem (p := 2) hk hc.continuous.continuousOn
  have H1 : IntegrableOn (fun z => φ z * (v z * w z)) K := hφ'.integrable_mul hw
  have H2 : IntegrableOn (fun z => φ z * (coeffDer Q a v z * u z)) K := hφ'.integrable_mul hd'
  have H3 : IntegrableOn (fun z => directional a φ z * (v z * u z)) K :=
    (test_partial_mem hk hc a).integrable_mul hu
  simp only [he,Pi.mul_apply,add_mul,mul_assoc,integral_add H3 H2] at H
  simp only [mul_add,integral_add H1 H2]
  linarith


theorem recover_time {q' : Fin n → Scalar n} (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hf : Fields K J g) (hj : Solves Q J)
    (hd : ∀ i, HasPartial K (axis i) (fun z => -J.q i z) (q' i)) :
    HasPartial K (0,1) J.p (fun z => (∑ i, q' i z) + J.r z) := by
  refine ⟨hf.p,(memLp_finsetSum _ (fun i _ => (hd i).der)).add hf.r,?_⟩
  intro φ hc hp hsup
  have ht : Test Q φ := ⟨hc,hp,hsup.trans (interior_mono hs)⟩
  have h := (test_patch ht (hsup.trans interior_subset) hj (contDiff_const (c := (1:ℝ)))).2
  change (∫ z in K, J.pair (φ * 1) z) = 0 at h
  rw [mul_one] at h
  have hφ := compact_mem (p := 2) hk hc.continuous.continuousOn
  have ht' : IntegrableOn (fun z => J.p z * dt φ z) K :=
    hf.p.integrable_mul (test_partial_mem hk hc (0,1))
  have hx (i : Fin n) (_ : i ∈ Finset.univ) : IntegrableOn (fun z => J.q i z * dx i φ z) K :=
    (hf.q i).integrable_mul (test_partial_mem hk hc (axis i))
  have hy (i : Fin n) (_ : i ∈ Finset.univ) : IntegrableOn (fun z => φ z * q' i z) K :=
    hφ.integrable_mul (hd i).der
  have hr : IntegrableOn (fun z => J.r z * φ z) K := hf.r.integrable_mul hφ
  have hr' : IntegrableOn (fun z => φ z * J.r z) K := hφ.integrable_mul hf.r
  have he (i : Fin n) : (∫ z in K, φ z * q' i z) = ∫ z in K, J.q i z * dx i φ z := by
    rw [(hd i).weak φ hc hp hsup]
    simp only [neg_mul,integral_neg,neg_neg,directional,axis,dx,mul_comm]
  unfold Law.pair at h
  erw [integral_add (ht'.add (integrable_finsetSum _ hx)) hr,
    integral_add ht' (integrable_finsetSum _ hx),integral_finsetSum _ hx] at h
  simp only [mul_add,Finset.mul_sum,integral_add (integrable_finsetSum _ hy) hr',
    integral_finsetSum _ hy,he]
  rw [show (fun z => φ z * J.r z) = (fun z => J.r z * φ z) from funext fun z => mul_comm _ _,
    show (fun z => directional (0,1) φ z * J.p z) = (fun z => J.p z * dt φ z) from
      funext fun z => mul_comm _ _]
  linarith

def timeRhs (Q : Cylinder n) (P : Operator n) (f u : Scalar n) (g : Fin n → Scalar n)
    (G : Fin n → Fin n → Scalar n) (z : Point n) :=
  (∑ i, ∑ j, (P.A i j z * G i j z + coeffDer Q (axis i) (P.A i j) z * g j z)) +
    (heatLaw P f u g).r z

theorem heat_time {f : Scalar n} {G : Fin n → Fin n → Scalar n}
    (hk : IsCompact K) (hs : K ⊆ Q.region) (hp : Parabolic Q P lam)
    (hf : ContDiffOn ℝ ∞ f Q.region) (hu : Energy Q u) (heg : ∀ i, Energy Q (g i))
    (hj : Solves Q (heatLaw P f u g))
    (hG : ∀ i j, HasPartial K (axis i) (g j) (G i j)) :
    HasPartial K (0,1) u (timeRhs Q P f u g G) := by
  let q' := fun (i : Fin n) (z : Point n) =>
    ∑ j, (P.A i j z * G i j z + coeffDer Q (axis i) (P.A i j) z * g j z)
  refine recover_time (q' := q') hk hs (heat_fields hp hf hu heg hk hs) hj ?_
  intro i
  simp only [heatLaw,neg_neg]
  exact HasPartial.sum hk fun j => (hG i j).mul_smooth hk hs (hp.2.1 i j)


/- A squared L² estimate, retaining a common scale N through sums
and smooth multiplication. -/
namespace SquareBound

variable {C D N R : ℝ}

theorem mono (h : SquareBound K u C N) (hle : C ≤ D) :
    SquareBound K u D N :=
  ⟨h.mem,h.le.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩

theorem add (h : SquareBound K u C N) (h' : SquareBound K v D N) :
    SquareBound K (fun z => u z + v z) (2*(C+D)) N := by
  refine ⟨h.mem.add h'.mem,?_⟩
  have hu := h.mem.integrable_sq
  have hv := h'.mem.integrable_sq
  have hi : IntegrableOn (fun z => u z ^ 2 + v z ^ 2) K := hu.add hv
  apply (integral_mono (show IntegrableOn (fun z => (u z + v z)^2) K volume
    from (h.mem.add h'.mem).integrable_sq) (hi.const_mul 2) (fun z => ?_)).trans
  · rw [integral_const_mul,integral_add hu hv,mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add h.le h'.le) (by norm_num)
  · change (u z + v z)^2 ≤ 2*(u z ^ 2 + v z ^ 2)
    nlinarith [sq_nonneg (u z - v z)]

theorem mul (h : SquareBound K u C N) (hk : IsCompact K) (hv : ContinuousOn v K)
    (hb : ∀ z ∈ K, |v z| ≤ R) :
    SquareBound K (fun z => v z * u z) (R^2 * C) N := by
  have hi : MemLp (fun z => v z * u z) 2 (volume.restrict K) :=
    (compact_mem (p := ⊤) hk hv).mul h.mem
  refine ⟨hi,?_⟩
  apply (setIntegral_mono_on hi.integrable_sq (h.mem.integrable_sq.const_mul (R^2))
    hk.measurableSet (fun z hz => ?_)).trans
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.le (sq_nonneg _)
  · rw [mul_pow,← sq_abs (v z)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb z hz) _) (sq_nonneg _)

theorem sum {V : Fin n → Scalar n} (h : ∀ i, SquareBound K (V i) C N) :
    SquareBound K (fun z => ∑ i, V i z) ((n:ℝ)^2 * C) N := by
  have hm := memLp_finsetSum Finset.univ (fun i _ => (h i).mem)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (h i).mem.integrable_sq
  refine ⟨hm,?_⟩
  apply (integral_mono hm.integrable_sq
    ((integrable_finsetSum _ hi).const_mul (n:ℝ)) (fun z => ?_)).trans
  · rw [integral_const_mul,integral_finsetSum _ hi]
    have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).le
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans_eq (by ring)
  · simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1:ℝ)) (fun i => V i z)

theorem of_grad (hg : ∀ i, MemLp (g i) 2 (volume.restrict K))
    (he : (∫ z in K, gradSq g z) ≤ C * N^2) (i : Fin n) : SquareBound K (g i) C N :=
  ⟨hg i,(integral_mono (hg i).integrable_sq (grad_int hg) (fun z =>
    Finset.single_le_sum (f := fun j => g j z ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))).trans he⟩

end SquareBound

def timeCost (n : ℕ) (R C U V : ℝ) :=
  2 * (n^2 * (n^2 * (2 * (R^2 * C + R^2 * C))) +
    2 * (2 * (n^2 * (R^2 * C) + R^2 * U) + V))

theorem time_bound {f : Scalar n} {G : Fin n → Fin n → Scalar n} {C N U V R : ℝ}
    (hk : IsCompact K) (hs : K ⊆ Q.region) (hp : Parabolic Q P lam)
    (hb : CoeffBound Q K 1 P R)
    (hu : SquareBound K u U N) (hf : SquareBound K f V N)
    (hg : ∀ i, SquareBound K (g i) C N) (hG : ∀ i j, SquareBound K (G i j) C N) :
    SquareBound K (timeRhs Q P f u g G) (timeCost n R C U V) N := by
  have h0 {v : Scalar n} (h : BoundedJet Q K 1 v R) (z : Point n) (hz : z ∈ K) :
      |v z| ≤ R := by
    simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] using h 0 (by simp) z hz
  have hd : UniqueDiffOn ℝ Q.region := Q.isOpen.uniqueDiffOn.prod (uniqueDiffOn_Ioc _ _)
  have h1 (i j : Fin n) (z : Point n) (hz : z ∈ K) :
      |coeffDer Q (axis i) (P.A i j) z| ≤ R := by
    have ht := hb.1 i j 1 le_rfl z hz
    rw [norm_iteratedFDerivWithin_one _ (hd _ (hs hz))] at ht
    rw [← Real.norm_eq_abs]
    exact ((fderivWithin ℝ (P.A i j) Q.region z).le_opNorm (axis i)).trans
      (by rwa [norm_axis,mul_one])
  have h2 (i j : Fin n) : ContinuousOn (coeffDer Q (axis i) (P.A i j)) K :=
    (((hp.2.1 i j).continuousOn_fderivWithin hd (by simp)).clm_apply continuousOn_const).mono hs
  exact (SquareBound.sum fun i => SquareBound.sum fun j =>
    ((hG i j).mul hk ((hp.2.1 i j).continuousOn.mono hs) (h0 (hb.1 i j))).add
      ((hg j).mul hk (h2 i j) (h1 i j))).add
    (((SquareBound.sum fun i => (hg i).mul hk ((hp.2.2.1 i).continuousOn.mono hs)
        (h0 (hb.2.1 i))).add
      (hu.mul hk (hp.2.2.2.1.continuousOn.mono hs) (h0 hb.2.2))).add hf)


theorem gradient_partial (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hu : Energy Q u) (heg : ∀ i, Energy Q (g i))
    (i : Fin n) (hg : Solves Q (gradientLaw u g i)) : HasPartial K (axis i) u (g i) := by
  refine ⟨hu K hk hs,heg i K hk hs,?_⟩
  intro φ hc hp hsup
  have ht : Test Q φ := ⟨hc,hp,hsup.trans (interior_mono hs)⟩
  have h := (test_patch ht (hsup.trans interior_subset) hg (contDiff_const (c := (1:ℝ)))).2
  change (∫ z in K, (gradientLaw u g i).pair (φ * 1) z) = 0 at h
  rw [mul_one] at h
  have h1 : IntegrableOn (fun z => u z * dx i φ z) K :=
    (hu K hk hs).integrable_mul (test_partial_mem hk hc (axis i))
  have h2 : IntegrableOn (fun z => g i z * φ z) K :=
    (heg i K hk hs).integrable_mul (compact_mem (p := 2) hk hc.continuous.continuousOn)
  simp only [Law.pair,gradientLaw,Pi.zero_apply,zero_mul,ite_apply,ite_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,zero_add] at h
  rw [integral_add h1 h2] at h
  rw [show (fun z => φ z * g i z) = (fun z => g i z * φ z) from funext fun _ => mul_comm _ _,
    show (fun z => directional (axis i) φ z * u z) = (fun z => u z * dx i φ z) from
      funext fun _ => mul_comm _ _]
  linarith

/-- Local W^{2,1}_2 estimate up to the later face, with constants uniform
in the coefficient jets. -/
theorem local_parabolic_two (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hx : x ∈ Q.region) (hn : K ∈ 𝓝[Q.region] x) (lam R : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ patch Q x r ⊆ K ∧
    ∀ P, Parabolic Q P lam → CoeffBound Q K 1 P R →
    ∀ f u, Weak Q P f u → ∀ F : ℝ, 0 ≤ F → BoundedJet Q K 1 f F →
    let N := (eLpNorm u 2 (volume.restrict K)).toReal + F
    let S := patch Q x r
    ∃ (g : Fin n → Scalar n) (G : Fin n → Fin n → Scalar n),
      (∀ i, HasPartial S (axis i) u (g i) ∧ SquareBound S (g i) C N) ∧
      (∀ i j, HasPartial S (axis i) (g j) (G i j) ∧ SquareBound S (G i j) C N) ∧
      HasPartial S (0,1) u (timeRhs Q P f u g G) ∧
      SquareBound S (timeRhs Q P f u g G) C N := by
  obtain ⟨r,C,hr,hC,hsub,h⟩ := local_second hk hs hx hn lam R
  let D := timeCost n R C 1 (volume.real K)
  refine ⟨r,max C D,hr,hC.trans_le (le_max_left _ _),hsub,?_⟩
  intro P hp hb f u hu F hF hf N S
  obtain ⟨g,heg,hg,hj,hg',hG⟩ := h P hp hb f u hu F hF hf
  choose G hm he hw using hG
  have hS : IsCompact S := compact_patch _ _ _
  have hsq : S ⊆ Q.region := hsub.trans hs
  have hgm (i : Fin n) := heg i S hS hsq
  have gbound (i : Fin n) : SquareBound S (g i) C N := SquareBound.of_grad hgm hg' i
  have g2bound (i j : Fin n) : SquareBound S (G i j) C N := ⟨hm i j,he i j⟩
  have hg2 (i j : Fin n) : HasPartial S (axis i) (g j) (G i j) := ⟨hgm j,hm i j,hw i j⟩
  refine ⟨g,G,fun i => ⟨gradient_partial hS hsq hu.2.1 heg i (hg i),
    (gbound i).mono (le_max_left _ _)⟩,fun i j => ⟨hg2 i j,(g2bound i j).mono (le_max_left _ _)⟩,
    heat_time hS hsq hp hu.1 hu.2.1 heg hj hg2,?_⟩
  have ub : SquareBound S u 1 N := by
    refine ⟨hu.2.1 S hS hsq,?_⟩
    have hm := hu.2.1 K hk hs
    apply (setIntegral_mono_set hm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hsub)).trans
    rw [square_integral hm,one_mul]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_add_of_nonneg_right hF) _
  have fb : SquareBound S f (volume.real K) N := by
    refine ⟨compact_mem hS (hu.1.continuousOn.mono hsq),?_⟩
    have hmi := (compact_mem (p := 2) hk (hu.1.continuousOn.mono hs)).integrable_sq
    apply (setIntegral_mono_set hmi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hsub)).trans
    rw [← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on hmi (continuousOn_const.integrableOn_compact hk) hk.measurableSet
    intro z hz
    have hv := hf 0 (by simp) z hz
    rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at hv
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)) _
  have hbs : CoeffBound Q S 1 P R :=
    ⟨fun i j d hd z hz => hb.1 i j d hd z (hsub hz),
      fun i d hd z hz => hb.2.1 i d hd z (hsub hz),
      fun d hd z hz => hb.2.2 d hd z (hsub hz)⟩
  exact (time_bound hS hsq hp hbs ub fb gbound g2bound).mono (le_max_right _ _)



/-! Higher spatial derivatives and localization. -/
variable {b r N R C D : ℝ} {k : ℕ}

theorem directional_zero (a : Point n) (hx : x ∉ tsupport φ) : directional a φ x = 0 := by
  have h : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hy => hx (tsupport_fderiv_subset ℝ hy))
  simp [directional,h]

theorem directional_smooth (hc : ContDiff ℝ ∞ φ) (a : Point n) :
    ContDiff ℝ ∞ (directional a φ) :=
  (hc.fderiv_right (by simp)).clm_apply contDiff_const

theorem directional_comm (hc : ContDiff ℝ ∞ φ) (a b : Point n) :
    directional a (directional b φ) = directional b (directional a φ) := by
  funext z
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  unfold directional
  rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hc.contDiffAt.isSymmSndFDerivAt (x := z) (by simp) a b

theorem directional_support (a : Point n) : tsupport (directional a φ) ⊆ tsupport φ := by
  exact closure_minimal (fun z hz => by_contra fun h => hz (directional_zero a h))
    (isClosed_tsupport _)

theorem HasPartial.restrict (h : HasPartial K a u v) (hs : L ⊆ K) : HasPartial L a u v := by
  refine ⟨h.val.mono_measure (Measure.restrict_mono hs le_rfl),
    h.der.mono_measure (Measure.restrict_mono hs le_rfl),?_⟩
  intro ψ hc hp ht
  have he (S : Set (Point n)) (hL : L ⊆ S) :
      (∫ z in S, ψ z * v z) = ∫ z, ψ z * v z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
        (fun hy => hz (hL (interior_subset (ht hy))))) _
  have hd (S : Set (Point n)) (hL : L ⊆ S) :
      (∫ z in S, directional a ψ z * u z) = ∫ z, directional a ψ z * u z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      mul_eq_zero_of_left (directional_zero _ (fun hy => hz (hL (interior_subset (ht hy))))) _
  rw [he L Subset.rfl,hd L Subset.rfl,← he K hs,← hd K hs]
  exact h.weak ψ hc hp (ht.trans (interior_mono hs))

theorem HasPartial.add {w' : Scalar n} (hk : IsCompact K)
    (h : HasPartial K a u v) (h' : HasPartial K a w w') :
    HasPartial K a (u+w) (v+w') := by
  refine ⟨h.val.add h'.val,h.der.add h'.der,?_⟩
  intro ψ hc hp ht
  have h1 := compact_mem (p := 2) hk hc.continuous.continuousOn
  have h2 := test_partial_mem hk hc a
  simp only [Pi.add_apply,mul_add]
  erw [integral_add (h1.integrable_mul h.der) (h1.integrable_mul h'.der),
    integral_add (h2.integrable_mul h.val) (h2.integrable_mul h'.val)]
  simp only [Pi.mul_apply]
  rw [h.weak _ hc hp ht,h'.weak _ hc hp ht,neg_add]


theorem HasPartial.swap {d : Point n} (ha : HasPartial K a u v)
    (hd : HasPartial K d u w) (h : HasPartial K a w s) : HasPartial K d v s := by
  refine ⟨ha.der,h.der,?_⟩
  intro ψ hc hp ht
  have H (e : Point n) := (directional_support (φ := ψ) e).trans ht
  have hψ (e : Point n) : HasCompactSupport (directional e ψ) :=
    hp.isCompact.of_isClosed_subset (isClosed_tsupport _) (directional_support _)
  rw [h.weak _ hc hp ht,hd.weak _ (directional_smooth hc a) (hψ a) (H a),
    ha.weak _ (directional_smooth hc d) (hψ d) (H d),directional_comm hc d a]



theorem smooth_partial (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hc : ContDiffOn ℝ ∞ u Q.region) : HasPartial K a u (coeffDer Q a u) := by
  have hd : UniqueDiffOn ℝ Q.region := Q.isOpen.uniqueDiffOn.prod (uniqueDiffOn_Ioc _ _)
  refine ⟨compact_mem hk (hc.continuousOn.mono hs),
    compact_mem hk (((hc.continuousOn_fderivWithin hd (by simp)).clm_apply continuousOn_const).mono hs),?_⟩
  intro ψ hψ hp ht
  have ht' := ht.trans (interior_mono hs)
  have hi : Integrable (fun z => directional a ψ z * u z) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K)
    · exact ((directional_smooth hψ a).continuous.continuousOn.mul
        (hc.continuousOn.mono hs)).integrableOn_compact hk
    · exact fun z hz => mul_eq_zero_of_left
        (directional_zero _ (fun h => hz (interior_subset (ht h)))) _
  have hz (z : Point n) (hz : z ∉ tsupport ψ) : ψ z = 0 :=
    image_eq_zero_of_notMem_tsupport hz
  have eq : (fun z => ψ z * coeffDer Q a u z) = fun z => ψ z * fderiv ℝ u z a := by
    ext z
    by_cases h : z ∈ tsupport ψ
    · rw [coeffDer,fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (ht' h))]
    · simp [hz z h]
  have hm : Integrable (fun z => ψ z * fderiv ℝ u z a) := by
    rw [← eq]
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K)
    · exact (hψ.continuous.continuousOn.mul (((hc.continuousOn_fderivWithin hd
        (by simp)).clm_apply continuousOn_const).mono hs)).integrableOn_compact hk
    · exact fun z h => mul_eq_zero_of_left (hz z (fun h' => h (interior_subset (ht h')))) _
  have hu : Integrable (fun z => ψ z * u z) :=
    (test_product ht hψ hc hs (a := a)).1.continuous.integrable_of_hasCompactSupport hp.mul_right
  rw [eq,setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h =>
      mul_eq_zero_of_left (hz z (fun h' => h (interior_subset (ht h')))) _),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h =>
      mul_eq_zero_of_left (directional_zero _ (fun h' => h (interior_subset (ht h')))) _)]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hm hu
    (fun z _ => hψ.differentiable (by simp) z)
    (fun z hz' => (hc.contDiffAt (mem_interior_iff_mem_nhds.mp (ht' hz'))).differentiableAt (by simp))

structure JetBound (Q : Cylinder n) (K : Set (Point n)) (k : ℕ) (u : Scalar n) (R : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ u Q.region
  bound : BoundedJet Q K k u R

theorem JetBound.deriv (h : JetBound Q K (k+1) u R) (hs : K ⊆ Q.region) (ha : ‖a‖ ≤ 1) :
    JetBound Q K k (coeffDer Q a u) R := by
  have hd : UniqueDiffOn ℝ Q.region := Q.isOpen.uniqueDiffOn.prod (uniqueDiffOn_Ioc _ _)
  have hf : ContDiffOn ℝ ∞ (fderivWithin ℝ u Q.region) Q.region :=
    h.smooth.fderivWithin hd (by simp)
  let T : (Point n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ a
  have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun f =>
    (f.le_opNorm a).trans (by rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ha)
  refine ⟨hf.clm_apply contDiffOn_const,?_⟩
  intro j hj z hz
  change ‖iteratedFDerivWithin ℝ j (T ∘ fderivWithin ℝ u Q.region) Q.region z‖ ≤ R
  rw [T.iteratedFDerivWithin_comp_left (hf z (hs hz)) hd (hs hz) (by simp)]
  apply (T.norm_compContinuousMultilinearMap_le _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hT).trans
  rw [norm_iteratedFDerivWithin_fderivWithin hd (hs hz)]
  exact h.bound _ (Nat.succ_le_succ hj) z hz


theorem SquareBound.restrict (h : SquareBound K u C N) (hs : L ⊆ K) : SquareBound L u C N :=
  ⟨h.mem.mono_measure (Measure.restrict_mono hs le_rfl),
    (setIntegral_mono_set h.mem.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hs)).trans h.le⟩

variable {ι : Type} {e : ι → Point n}
namespace Reg

theorem base (h : Reg K e C N k u) : SquareBound K u C N := by
  cases k <;> simp only [Reg] at h
  · exact h
  · exact h.1

theorem next (h : Reg K e C N (k+1) u) (i : ι) :
    ∃ v, HasPartial K (e i) u v ∧ Reg K e C N k v := by
  rw [Reg] at h
  exact h.2 i

theorem weaken (h : Reg K e C N k u) (hs : L ⊆ K) (hc : C ≤ D) :
    Reg L e D N k u := by
  induction k generalizing u with
  | zero => exact (h.base.restrict hs).mono hc
  | succ k ih =>
    refine ⟨(h.base.restrict hs).mono hc,fun i => ?_⟩
    obtain ⟨v,hv,hv'⟩ := h.next i
    exact ⟨v,hv.restrict hs,ih hv'⟩

theorem lower (h : Reg K e C N (k+1) u) : Reg K e C N k u := by
  induction k generalizing u with
  | zero => exact h.base
  | succ k ih =>
    refine ⟨h.base,fun i => ?_⟩
    obtain ⟨v,hv,hv'⟩ := h.next i
    exact ⟨v,hv,ih hv'⟩

theorem add (h : Reg K e C N k u) (h' : Reg K e D N k v) (hk : IsCompact K) :
    Reg K e (2*(C+D)) N k (u+v) := by
  induction k generalizing u v with
  | zero => exact h.base.add h'.base
  | succ k ih =>
    refine ⟨h.base.add h'.base,fun i => ?_⟩
    obtain ⟨f,hf,hf'⟩ := h.next i
    obtain ⟨g,hg,hg'⟩ := h'.next i
    exact ⟨_,hf.add hk hg,ih hf' hg'⟩

theorem sum {U : Fin n → Scalar n} (hk : IsCompact K) (h : ∀ i, Reg K e C N k (U i)) :
    Reg K e ((n:ℝ)^2 * C) N k (fun z => ∑ i, U i z) := by
  induction k generalizing U with
  | zero => exact SquareBound.sum fun i => (h i).base
  | succ k ih =>
    refine ⟨SquareBound.sum fun i => (h i).base,fun i => ?_⟩
    choose V hv hv' using fun j => (h j).next i
    exact ⟨_,HasPartial.sum hk hv,ih hv'⟩

def prodCost (C R : ℝ) : ℕ → ℝ
  | 0 => R^2 * C
  | k+1 => max (R^2 * C) (2 * (prodCost C R k + prodCost C R k))

theorem mul (h : Reg K e C N k u) (hk : IsCompact K) (hs : K ⊆ Q.region)
    (he : ∀ i, ‖e i‖ ≤ 1) (hv : JetBound Q K k v R) :
    Reg K e (prodCost C R k) N k (v * u) := by
  have h0 {j : ℕ} {z f : Scalar n} (hw : Reg K e C N j z) (hf : JetBound Q K j f R) :
      SquareBound K (f*z) (R^2*C) N := by
    apply hw.base.mul hk (hf.smooth.continuousOn.mono hs)
    intro x hx
    simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] using hf.bound 0 (by simp) x hx
  induction k generalizing u v with
  | zero => exact h0 h hv
  | succ k ih =>
    rw [prodCost]
    refine ⟨(h0 h hv).mono (le_max_left _ _),fun i => ?_⟩
    obtain ⟨f,hf,hf'⟩ := h.next i
    have h1 : JetBound Q K k v R :=
      ⟨hv.smooth,fun j hj => hv.bound j (Nat.le_succ_of_le hj)⟩
    exact ⟨_,hf.mul_smooth hk hs hv.smooth,
      ((ih hf' h1).add (ih h.lower (hv.deriv hs (he i))) hk).weaken Subset.rfl
        (le_max_right _ _)⟩

theorem of_jet (hk : IsCompact K) (hs : K ⊆ Q.region) (he : ∀ i, ‖e i‖ ≤ 1)
    (hu : JetBound Q K k u N) : Reg K e (volume.real K) N k u := by
  have h0 {j : ℕ} {f : Scalar n} (hf : JetBound Q K j f N) :
      SquareBound K f (volume.real K) N := by
    have hm := compact_mem (p := 2) hk (hf.smooth.continuousOn.mono hs)
    refine ⟨hm,?_⟩
    rw [← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on hm.integrable_sq (continuousOn_const.integrableOn_compact hk)
      hk.measurableSet
    intro z hz
    have ht := hf.bound 0 (by simp) z hz
    rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at ht
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  induction k generalizing u with
  | zero => exact h0 hu
  | succ k ih =>
    exact ⟨h0 hu,fun i => ⟨_,smooth_partial hk hs hu.smooth,ih (hu.deriv hs (he i))⟩⟩

end Reg


theorem pair_integral (h : tsupport φ ⊆ K) :
    (∫ z in K, J.pair φ z) = ∫ z, J.pair φ z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have he : z ∉ tsupport φ := fun hy => hz (h hy)
  have hd : fderiv ℝ φ z = 0 := image_eq_zero_of_notMem_tsupport
    (fun hy => he (tsupport_fderiv_subset ℝ hy))
  simp [Law.pair,dt,dx,hd,image_eq_zero_of_notMem_tsupport he]

theorem Balance.restrict (h : Balance K J) (hs : L ⊆ K) : Balance L J := by
  intro ψ hc hp ht
  have ht' := ht.trans interior_subset
  rw [pair_integral ht',← pair_integral (ht'.trans hs)]
  exact h ψ hc hp (ht.trans (interior_mono hs))

theorem Solves.balance (h : Solves Q J) (hs : K ⊆ Q.region) : Balance K J := by
  intro ψ hc hp ht
  rw [pair_integral (ht.trans interior_subset)]
  exact (h ψ ⟨hc,hp,ht.trans (interior_mono hs)⟩).2

theorem Balance.solves (h : Balance K J) (hs : Q.region ⊆ K)
    (hp : MemLp J.p 2 (volume.restrict K)) (hq : ∀ i, MemLp (J.q i) 2 (volume.restrict K))
    (hr : MemLp J.r 2 (volume.restrict K)) : Solves Q J := by
  have loc {f : Scalar n} (hf : MemLp f 2 (volume.restrict K)) : LocalL1 Q f :=
    energy_local fun L _ hl => hf.mono_measure (Measure.restrict_mono (hl.trans hs) le_rfl)
  exact solves_of_local (loc hp) (fun i => loc (hq i)) (loc hr)
    (fun ψ ht => h.restrict hs ψ ht.1 ht.2.1 ht.2.2)

theorem HasPartial.solves {i : Fin n} (h : HasPartial K (axis (n := n) i) u (g i))
    (hk : IsCompact K) (hs : Q.region ⊆ K) : Solves Q (gradientLaw u g i) := by
  have hb : Balance K (gradientLaw u g i) := by
    intro ψ hc hp ht
    have h1 : IntegrableOn (fun z => u z * dx i ψ z) K :=
      h.val.integrable_mul (test_partial_mem hk hc (axis i))
    have h2 : IntegrableOn (fun z => g i z * ψ z) K :=
      h.der.integrable_mul (compact_mem (p := 2) hk hc.continuous.continuousOn)
    simp only [Law.pair,gradientLaw,Pi.zero_apply,zero_mul,ite_apply,ite_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,zero_add]
    rw [integral_add h1 h2]
    have he := h.weak ψ hc hp ht
    rw [show (fun z => ψ z * g i z) = (fun z => g i z * ψ z) from funext fun _ => mul_comm _ _,
      show (fun z => directional (axis i) ψ z * u z) = (fun z => u z * dx i ψ z) from
        funext fun _ => mul_comm _ _] at he
    rw [he,add_neg_cancel]
  refine hb.solves hs MemLp.zero (fun j => ?_) h.der
  simp only [gradientLaw]
  split
  · exact h.val
  · exact MemLp.zero

theorem pair_split (hk : IsCompact K) (hc : ContDiff ℝ ∞ φ)
    (hp : MemLp J.p 2 (volume.restrict K)) (hq : ∀ i, MemLp (J.q i) 2 (volume.restrict K))
    (hr : MemLp J.r 2 (volume.restrict K)) :
    (∫ z in K, J.pair φ z) = (∫ z in K, directional (0,1) φ z * J.p z) +
      (∑ i, ∫ z in K, directional (axis i) φ z * J.q i z) + ∫ z in K, φ z * J.r z := by
  have h1 (i : Fin n) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun z => directional (axis i) φ z * J.q i z) K :=
    (test_partial_mem hk hc (axis i)).integrable_mul (hq i)
  have h2 : IntegrableOn (fun z => directional (0,1) φ z * J.p z) K :=
    (test_partial_mem hk hc _).integrable_mul hp
  have h3 : IntegrableOn (fun z => φ z * J.r z) K :=
    (compact_mem (p := 2) hk hc.continuous.continuousOn).integrable_mul hr
  rw [← integral_finsetSum _ h1,← integral_add h2 (integrable_finsetSum _ h1)]
  erw [← integral_add (h2.add (integrable_finsetSum _ h1)) h3]
  simp only [Law.pair,directional,axis,dx,dt,Pi.add_apply,mul_comm]

theorem Balance.deriv {J' : Law n} (h : Balance K J) (hk : IsCompact K)
    (hp : HasPartial K a J.p J'.p) (hq : ∀ i, HasPartial K a (J.q i) (J'.q i))
    (hr : HasPartial K a J.r J'.r) : Balance K J' := by
  intro ψ hc hψ ht
  have ht' (d : Point n) := (directional_support (φ := ψ) d).trans ht
  have hc' (d : Point n) : HasCompactSupport (directional d ψ) :=
    hψ.isCompact.of_isClosed_subset (isClosed_tsupport _) (directional_support _)
  have he := h (directional a ψ) (directional_smooth hc a) (hc' a) (ht' a)
  rw [pair_split hk (directional_smooth hc a) hp.val (fun i => (hq i).val) hr.val] at he
  rw [pair_split hk hc hp.der (fun i => (hq i).der) hr.der]
  have hqi (i : Fin n) := (hq i).weak _ (directional_smooth hc (axis i)) (hc' _) (ht' _)
  simp only [hp.weak _ (directional_smooth hc (0,1)) (hc' _) (ht' _),hqi,
    hr.weak _ hc hψ ht,Finset.sum_neg_distrib,directional_comm hc a]
  linarith


theorem evolution_flux (P : Operator n) (u : Scalar n) (g H : Fin n → Scalar n) (s : Scalar n)
    (z : Point n) : Flux P (evolutionLaw P u g H s) g H s z := ⟨fun _ => rfl,rfl⟩

theorem evolution_fields (hk : IsCompact K) (hs : K ⊆ Q.region) (hp : Parabolic Q P lam)
    (hu : MemLp u 2 (volume.restrict K)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict K))
    (hH : ∀ i, MemLp (H i) 2 (volume.restrict K)) (hf : MemLp s 2 (volume.restrict K)) :
    Fields K (evolutionLaw P u g H s) g := by
  have mul {v w : Scalar n} (hv : ContDiffOn ℝ ∞ v Q.region)
      (hw : MemLp w 2 (volume.restrict K)) :
      MemLp (fun z => v z * w z) 2 (volume.restrict K) :=
    (compact_mem (p := ⊤) hk (hv.continuousOn.mono hs)).mul hw
  exact ⟨hu,fun i => ((memLp_finsetSum _ (fun j _ => mul (hp.2.1 i j) (hg j))).add (hH i)).neg,
    ((memLp_finsetSum _ (fun i _ => mul (hp.2.2.1 i) (hg i))).add
      (mul hp.2.2.2.1 hu)).add hf,hg⟩

theorem HasPartial.neg (h : HasPartial K a u v) : HasPartial K a (-u) (-v) := by
  refine ⟨h.val.neg,h.der.neg,?_⟩
  intro ψ hc hp ht
  simp only [Pi.neg_apply,mul_neg,integral_neg,h.weak ψ hc hp ht]

def fluxTerm (Q : Cylinder n) (P : Operator n) (a : Point n)
    (g dH : Fin n → Scalar n) (i : Fin n) (z : Point n) :=
  (∑ j, coeffDer Q a (P.A i j) z * g j z) + dH i z

def sourceTerm (Q : Cylinder n) (P : Operator n) (a : Point n)
    (u : Scalar n) (g : Fin n → Scalar n) (ds : Scalar n) (z : Point n) :=
  ((∑ i, coeffDer Q a (P.B i) z * g i z) + coeffDer Q a P.c z * u z) + ds z

theorem differentiate_evolution {dg dH : Fin n → Scalar n} {du ds : Scalar n}
    (hk : IsCompact K) (hs : K ⊆ Q.region) (hp : Parabolic Q P lam)
    (he : Balance K (evolutionLaw P u g H s)) (hu : HasPartial K a u du)
    (hg : ∀ j, HasPartial K a (g j) (dg j)) (hH : ∀ j, HasPartial K a (H j) (dH j))
    (hf : HasPartial K a s ds) :
    Balance K (evolutionLaw P du dg (fluxTerm Q P a g dH) (sourceTerm Q P a u g ds)) := by
  refine he.deriv hk hu (fun i => ?_) ?_
  · have h := ((HasPartial.sum hk (fun j =>
      (hg j).mul_smooth hk hs (hp.2.1 i j))).add hk (hH i)).neg
    simp only [evolutionLaw,fluxTerm]
    convert h using 1
    funext z
    simp only [Pi.neg_apply,Pi.add_apply,Finset.sum_add_distrib]
    ring
  · have h := ((HasPartial.sum hk (fun j =>
      (hg j).mul_smooth hk hs (hp.2.2.1 j))).add hk
        (hu.mul_smooth hk hs hp.2.2.2.1)).add hk hf
    simp only [evolutionLaw,sourceTerm]
    convert h using 1
    funext z
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    ring

theorem Equation.lower (h : Equation P K (k+1) C N u g H s) :
    Equation P K k C N u g H s :=
  ⟨h.val,h.grad,h.deriv,fun i => (h.flux i).lower,h.source.lower,h.balance⟩

theorem Equation.restrict (h : Equation P K k C N u g H s) (hs : L ⊆ K) :
    Equation P L k C N u g H s :=
  ⟨h.val.restrict hs,fun i => (h.grad i).restrict hs,fun i => (h.deriv i).restrict hs,
    fun i => (h.flux i).weaken hs le_rfl,h.source.weaken hs le_rfl,h.balance.restrict hs⟩


def box (Q : Cylinder n) (x : Point n) (b : ℝ) (hb : 0 < b) (hx : x ∈ Q.region) :
    Cylinder n where
  space := ball x.1 b
  isOpen := isOpen_ball
  a := x.2 - b
  b := min Q.b (x.2+b)
  lt := lt_min (lt_of_lt_of_le (by linarith : x.2-b < x.2) hx.2.2) (by linarith)

theorem box_geometry (hb : 0 < b) (hx : x ∈ Q.region) (hr : r < b) :
    let Y := box Q x b hb hx
    Y.region ⊆ patch Q x b ∧ patch Q x r ⊆ Y.region ∧ patch Y x r = patch Q x r := by
  intro Y
  have hqt : Y.b ≤ Q.b := min_le_left _ _
  have hsmall : patch Q x r ⊆ Y.region := by
    intro z hz
    have h := mem_closedBall.mp hz.1
    rw [Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le] at h
    change z.1 ∈ ball x.1 b ∧ x.2-b < z.2 ∧ z.2 ≤ min Q.b (x.2+b)
    exact ⟨h.1.trans_lt hr,by linarith [h.2.1],le_min hz.2 (by linarith [h.2.2])⟩
  refine ⟨?_,hsmall,Subset.antisymm (fun z hz => ⟨hz.1,le_trans hz.2 hqt⟩)
    (fun z hz => ⟨hz.1,(hsmall hz).2.2⟩)⟩
  intro z hz
  refine ⟨?_,le_trans hz.2.2 hqt⟩
  have h1 : x.2 - b < z.2 := hz.2.1
  have h2 : z.2 ≤ x.2 + b := hz.2.2.trans (min_le_right _ _)
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le]
  exact ⟨(mem_ball.mp hz.1).le,by linarith,by linarith⟩

theorem SquareBound.shift (h : SquareBound K u C N) (hk : IsCompact K) (_hl : IsCompact L)
    (ha : ∀ z ∈ L, z+a ∈ K) : SquareBound L (fun z => u (z+a)) C N := by
  have hs : (fun z => z+a) '' L ⊆ K := image_subset_iff.mpr ha
  have he : MeasurableEmbedding (fun z => z+a) := (Homeomorph.addRight a).measurableEmbedding
  have mp := (measurePreserving_add_right volume a).restrict_image_emb he L
  exact ⟨(h.mem.mono_measure (Measure.restrict_mono hs le_rfl)).comp_measurePreserving mp,
    (shift_integral a h.mem.integrable_sq (fun _ _ => sq_nonneg _) hk.measurableSet ha).2.trans h.le⟩

theorem SquareBound.quotient {i : Fin n} {h : ℝ}
    (hv : SquareBound (patch Q x b) v C N)
    (hd : HasPartial (patch Q x b) (axis i) u v) (hx : x ∈ Q.region)
    (hh : h ≠ 0) (hr : r + |h| < b) (hb : 0 < b) :
    SquareBound (patch Q x r) (diff (h • axis i) h u) C N := by
  let Y := box Q x b hb hx
  obtain ⟨c,hc,hc'⟩ := exists_between hr
  have hrc := (le_add_of_nonneg_right (abs_nonneg h)).trans_lt hc
  have hgeo := box_geometry hb hx hc'
  have hgr := box_geometry hb hx (hrc.trans hc')
  have hsub : patch Q x c ⊆ patch Q x b := patch_mono hc'.le
  have hv' := hv.restrict hsub
  have hd' := hd.restrict hsub
  let J : Law n := ⟨u,0,0⟩
  let G : Fin n → Scalar n := fun _ => v
  have hf : Fields (patch Q x c) J G := ⟨hd'.val,fun _ => MemLp.zero,MemLp.zero,fun _ => hv'.mem⟩
  have hg : Solves Y (gradientLaw u G i) := hd.solves (compact_patch _ _ _) hgeo.1
  have he : eLpNorm (diff (h • axis i) h u) 2 (volume.restrict (patch Q x r)) ≤
      eLpNorm v 2 (volume.restrict (patch Q x c)) := by
    rw [← hgr.2.2,← hgeo.2.2]
    exact spatial_quotient hh hc (by rw [hgeo.2.2]; exact hgeo.2.1)
      (J := J) (g := G) (by rw [hgeo.2.2]; exact hf) i hg
  have ha : (fun z => z + h • axis i) '' patch Q x r ⊆ patch Q x c :=
    image_subset_iff.mpr fun _ => patch_move i hc.le
  have hm := diff_mem (h • axis i) h (compact_patch Q x r)
    (hd'.val.mono_measure (Measure.restrict_mono (patch_mono hrc.le) le_rfl))
    (hd'.val.mono_measure (Measure.restrict_mono ha le_rfl))
  refine ⟨hm,le_trans ?_ hv'.le⟩
  rw [square_integral hm,square_integral hv'.mem]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hv'.mem.eLpNorm_ne_top he) _



theorem budget_bound {E : ℝ} (hu : SquareBound K u C N) (hs : SquareBound K s D N)
    (hH : ∀ i, SquareBound K (H i) E N) :
    (∫ z in K, budget (u z) (s z) (fun i => H i z)) ≤ (C+D+n*E)*N^2 := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (hH i).mem.integrable_sq
  have ha : IntegrableOn (fun z => u z ^ 2 + s z ^ 2) K :=
    hu.mem.integrable_sq.add hs.mem.integrable_sq
  unfold budget
  erw [integral_add ha (integrable_finsetSum _ hi),
    integral_add hu.mem.integrable_sq hs.mem.integrable_sq,integral_finsetSum _ hi,
    add_mul,add_mul,mul_assoc (n:ℝ)]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hH i).le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact add_le_add (add_le_add hu.le hs.le) he

def incrementCost (n : ℕ) (R C : ℝ) :=
  let T := (n:ℝ)^2 * (R^2*C)
  C + 2*(2*(T+R^2*C)+C) + n*(2*(T+C))

theorem Equation.increment_bound {h : ℝ} (he : Equation P (patch Q x b) 1 C N u g H s)
    (hp : Parabolic Q P lam) (hc : CoeffBound Q (patch Q x b) 1 P R)
    (hx : x ∈ Q.region) (hb : 0 < b) (hs : patch Q x b ⊆ Q.region)
    (i : Fin n) (hh : h ≠ 0) (hr : r + |h| < b) :
    let a := h • axis i
    (∫ z in patch Q x r, budget (diff a h u z) (errB P u g a h z + diff a h s z)
      (fun j => errA P g a h j z + diff a h (H j) z)) ≤ incrementCost n R C * N^2 := by
  intro a
  have hk := compact_patch Q x r
  have hl := compact_patch Q x b
  have hsub : patch Q x r ⊆ patch Q x b :=
    patch_mono ((le_add_of_nonneg_right (abs_nonneg h)).trans hr.le)
  have hm : ∀ z ∈ patch Q x r, z+a ∈ patch Q x b := fun _ => patch_move i hr.le
  have mul {v w : Scalar n} (hv : SquareBound (patch Q x b) v C N)
      (hw : ContDiffOn ℝ ∞ w Q.region) (hj : BoundedJet Q (patch Q x b) 1 w R) :
      SquareBound (patch Q x r) (fun z => diff a h w z * v (z+a)) (R^2*C) N := by
    apply (hv.shift hl hk hm).mul hk
    · exact ((hw.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        (show MapsTo (fun z => z+a) (patch Q x r) Q.region from fun z hz => hs (hm z hz))).sub
        (hw.continuousOn.mono (hsub.trans hs))).div_const h
    · intro z hz
      simpa only [Real.norm_eq_abs,norm_axis,mul_one] using
        diff_bound le_rfl hw hj hs (patch_segment i hr.le hz) hh
  have dq {v : Scalar n} (hv : Spatial (patch Q x b) C N 1 v) :
      SquareBound (patch Q x r) (diff a h v) C N := by
    obtain ⟨w,hd,hw⟩ := hv.next i
    exact hw.base.quotient hd hx hh hr hb
  have hA (j : Fin n) : SquareBound (patch Q x r) (errA P g a h j) ((n:ℝ)^2*(R^2*C)) N :=
    SquareBound.sum (V := fun k z => diff a h (P.A j k) z * g k (z+a))
      fun k => mul (he.grad k) (hp.2.1 j k) (hc.1 j k)
  have hB := SquareBound.sum (V := fun k z => diff a h (P.B k) z * g k (z+a))
    (fun k => mul (he.grad k) (hp.2.2.1 k) (hc.2.1 k))
  exact budget_bound (H := fun j z => errA P g a h j z + diff a h (H j) z)
    ((he.grad i).quotient (he.deriv i) hx hh hr hb)
    ((hB.add (mul he.val hp.2.2.2.1 hc.2.2)).add (dq he.source))
    (fun j => (hA j).add (dq (he.flux j)))

theorem Equation.fields (he : Equation P K k C N u g H s)
    (hk : IsCompact K) (hs : K ⊆ Q.region) (hp : Parabolic Q P lam) :
    Fields K (evolutionLaw P u g H s) g :=
  evolution_fields hk hs hp he.val.mem (fun i => (he.grad i).mem)
    (fun i => (he.flux i).base.mem) he.source.base.mem

/-- Uniform spatial gain for the weak divergence equation, up to the later time face. -/
theorem spatialGain : spatialGainSpec := by
  intro n Q x b hx hb hs lam R C _hC
  let t := b / 2
  let r := t / 2
  have ht : 0 < t := half_pos hb
  have hr : 0 < r := half_pos ht
  have htb : t < b := half_lt_self hb
  have hrt : r < t := half_lt_self ht
  have hk := compact_patch Q x t
  have hl := compact_patch Q x b
  have hm := compact_patch Q x r
  have hrt' : patch Q x r ⊆ patch Q x t := patch_mono hrt.le
  have htb' : patch Q x t ⊆ patch Q x b := patch_mono htb.le
  obtain ⟨η,B,hB,hη⟩ := patch_cutoff hk hr hrt (Subset.rfl : patch Q x t ⊆ patch Q x t)
    (max 0 R)
  let D := energyCost n lam B * incrementCost n R C / lam
  refine ⟨r,max 1 D,hr,hrt.trans htb,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro P u g H s N _hN hp hc he i j
  let Y := box Q x b hb hx
  have hy : Y.region ⊆ patch Q x b := (box_geometry hb hx htb).1
  have hty : patch Q x t ⊆ Y.region := (box_geometry hb hx htb).2.1
  have hq := hy.trans hs
  have hp' : Parabolic Y P lam :=
    ⟨hp.1,fun i j => (hp.2.1 i j).mono hq,fun i => (hp.2.2.1 i).mono hq,
      hp.2.2.2.1.mono hq,fun z hz => hp.2.2.2.2 z (hq hz)⟩
  have hc' : CoeffBound Q (patch Q x t) 1 P R :=
    ⟨fun i j d hd z hz => hc.1 i j d hd z (htb' hz),
      fun i d hd z hz => hc.2.1 i d hd z (htb' hz),
      fun d hd z hz => hc.2.2 d hd z (htb' hz)⟩
  have hz : CoeffBound Y (patch Q x t) 0 P B :=
    coeff_zero (enlarge_coeff hc' ((le_max_right _ _).trans hB))
  have hcut : Cutoff Y (patch Q x t) (patch Q x r) η B :=
    ⟨hη.smooth,hη.compact,fun z h hz => hη.supp z h (hz.trans (min_le_left _ _)),
      hη.one,hη.val,hη.time,hη.spatial⟩
  have hf := he.fields hl hs hp
  have hj := he.balance.solves hy hf.p hf.q hf.r
  have hg (k : Fin n) := (he.deriv k).solves hl hy
  have hloc (L : Set (Point n)) (hL : IsCompact L) (hly : L ⊆ Y.region) :=
    (he.restrict (hly.trans hy)).fields hL hly hp'
  have hmem (k : Fin n) := ((he.grad k).restrict (hrt'.trans htb')).mem
  suffices ∃ v, MemLp v 2 (volume.restrict (patch Q x r)) ∧
      (∫ z in patch Q x r, v z ^ 2) ≤ D*N^2 ∧ WeakPartial (patch Q x r) (axis i) (g j) v by
    obtain ⟨v,hv,hle,hw⟩ := this
    exact ⟨v,⟨hmem j,hv,hw⟩,SquareBound.mono ⟨hv,hle⟩ (le_max_right _ _)⟩
  apply quotient_converse hm (hmem j)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr htb))] with h hh hsmall
  change 0 < h at hh
  change h < b - t at hsmall
  have hstep : t + |h| < b := by rw [abs_of_pos hh]; linarith
  let a := h • axis i
  have hmove : ∀ z ∈ patch Q x t, z+a ∈ Y.region := fun z hz =>
    (box_geometry hb hx hstep).2.1 (patch_move i le_rfl hz)
  have hsub : (fun z => z + a) '' patch Q x r ⊆ patch Q x b :=
    image_subset_iff.mpr fun z hz => hy (hmove z (hrt' hz))
  have hi (k : Fin n) : MemLp (inc a h g k) 2 (volume.restrict (patch Q x r)) :=
    diff_mem _ _ hm (hmem k) ((he.grad k).restrict hsub).mem
  refine ⟨hi j,?_⟩
  have hd := difference_energy (h • Pi.single i (1:ℝ)) h hp' hz hloc hj hg hk hty
    (fun z hzz => by simpa [a,axis,Prod.smul_mk] using hmove z hzz)
    hcut hm.measurableSet hrt' (fun z _ => evolution_flux P u g H s z)
  have ha : (h • Pi.single i (1:ℝ), (0:ℝ)) = a := by simp [a,axis,Prod.smul_mk]
  simp only [ha,Pi.add_apply,evolutionLaw] at hd
  have hpos : 0 ≤ B := (le_max_left _ _).trans hB
  have hlam := hp.1
  have hcost : 0 ≤ energyCost n lam B := by unfold energyCost; positivity
  have hbound := hd.2.trans (mul_le_mul_of_nonneg_left
    (he.increment_bound hp hc hx hb hs i hh.ne' hstep) hcost)
  apply le_trans (setIntegral_mono_on (hi j).integrable_sq (grad_int hi) hm.measurableSet
    (fun z _ => Finset.single_le_sum (f := fun k => inc a h g k z ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)))
  unfold D
  rw [div_mul_eq_mul_div,mul_assoc]
  exact (le_div_iff₀ hlam).mpr ((mul_comm _ lam).le.trans hbound)

end IndexGeometry.GEO12.Support.WeakHeat
