import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSmoothEstimate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDComplex

noncomputable section
namespace IndexGeometry.GEO12.ASD.Obstruction
open Geometry Gauge
set_option maxHeartbeats 1200000
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
    {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
    {dim : M.dim = 4} {A : Loc M r 1}

theorem residualEquation (asd : AntiSelfDual B g o dim A)
    (b : forms B 1) (u : forms B 0) (z : plusForms B g o dim)
    (h : grad asd.1 (u - codiff g asd.1 b) = 0)
    (k : plusAdjoint g o dim asd.1 (z - dPlus g o dim asd.1 b) = 0) :
    grad asd.1 (codiff g asd.1 b) + (2 : ℝ) • plusAdjoint g o dim asd.1 (dPlus g o dim asd.1 b) =
      grad asd.1 u + (2 : ℝ) • plusAdjoint g o dim asd.1 z := by
  rw [map_sub, sub_eq_zero] at h k
  rw [h,k]

end IndexGeometry.GEO12.ASD.Obstruction

namespace IndexGeometry.GEO12.ASD.Obstruction.Local
open InteriorLp MeasureTheory Set P201Specs P201Specs.Elliptic.LocalW2p
open P201.Elliptic.LocalW2p P201.Heat
open scoped ENNReal ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {U V : Domain n} {I J : Type} [Fintype I] [Fintype J]

lemma classicalSum (a : I → SmoothCoefficient ℝ U) (α : I → MultiIndex n)
    (v : I → Space n → ℝ) (hv : ∀ l, ContDiffOn ℝ ∞ (v l) U) :
    LocallyIntegrableOn (∑ l, (a l).val * multiPartial (v l) (α l)) U volume ∧
    P201.regularDistribution U (∑ l, (a l).val * multiPartial (v l) (α l)) =
      ∑ l, distributionMultiply (a l)
        (distributionDerivative (α l) (P201.regularDistribution U (v l))) := by
  have hs (l : I) := (smooth_multiPartial (hv l) (α l)).continuousOn
  have hi (l : I) (_ : l ∈ Finset.univ) :
      LocallyIntegrableOn ((a l).val * multiPartial (v l) (α l)) U volume :=
    ((a l).property.continuousOn.mul (hs l)).locallyIntegrableOn U.isOpen.measurableSet
  refine ⟨Finset.sum_induction (fun l => (a l).val * multiPartial (v l) (α l)) (fun f => LocallyIntegrableOn f U volume)
    (fun _ _ => LocallyIntegrableOn.add) locallyIntegrableOn_zero hi, ?_⟩
  rw [regularDistribution_sum _ _ hi]
  apply Finset.sum_congr rfl
  intro l _
  have h : distributionDerivative (α l) (P201.regularDistribution U (v l)) = P201.regularDistribution U (multiPartial (v l) (α l)) := P102.U4.derivative_classicalCompatibility n ℝ U (α l) (v l)
    ((hv l).of_le (by simp))
  rw [h]
  exact (localProduct (q := 1) le_rfl (a l) (u := multiPartial (v l) (α l))
    (fun _ hV => memLp_on_interior hV (hs l) _)).2

lemma classicalEquation (i j : I → Fin n) (e : I → SmoothCoefficient ℝ U)
    (d : J → Fin n) (b : J → SmoothCoefficient ℝ U)
    (v : J → Space n → ℝ) (u f : Space n → ℝ)
    (hu : ContDiffOn ℝ ∞ u U) (hf : ContinuousOn f U)
    (hv : ∀ l, ContDiffOn ℝ ∞ (v l) U)
    (eq : ∀ x ∈ (U : Set (Space n)),
      -(∑ t : Fin n, multiPartial u {t,t} x) =
        (∑ l, (e l).val x * multiPartial u {i l,j l} x) -
        (∑ l, (b l).val x * multiPartial (v l) {d l} x) + f x) :
    NearEquation i j e d b v u f := by
  obtain ⟨he,re⟩ := classicalSum e (fun l => {i l,j l}) (fun _ => u) (fun _ => hu)
  obtain ⟨hb,rb⟩ := classicalSum b (fun l => {d l}) v hv
  have ht (t : Fin n) (_ : t ∈ Finset.univ) :
      LocallyIntegrableOn (multiPartial u {t,t}) U volume :=
    (smooth_multiPartial hu {t,t}).continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hl : LocallyIntegrableOn (∑ t : Fin n, multiPartial u {t,t}) U volume :=
    Finset.sum_induction (fun t : Fin n => multiPartial u {t,t}) (fun g => LocallyIntegrableOn g U volume)
      (fun _ _ => LocallyIntegrableOn.add) locallyIntegrableOn_zero ht
  have h := regularDistribution_congr (hb.sub hl)
    (he.sub (locallyIntegrableOn_zero.sub (hf.locallyIntegrableOn U.isOpen.measurableSet)))
    (by
      intro x hx
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply]
      linarith [eq x hx])
  rw [regularDistribution_sub hb hl, regularDistribution_sub he (locallyIntegrableOn_zero.sub (hf.locallyIntegrableOn U.isOpen.measurableSet)),
    regularDistribution_sub locallyIntegrableOn_zero (hf.locallyIntegrableOn U.isOpen.measurableSet), re, rb, regularDistribution_sum _ _ ht] at h
  have hz : P201.regularDistribution U (fun _ => (0 : ℝ)) = 0 := by
    ext φ
    rw [P201.Weyl.regular_apply U _ locallyIntegrableOn_zero]
    simp
  have hd (t : Fin n) : P201.regularDistribution U (multiPartial u {t,t}) =
      distributionDerivative {t,t} (P201.regularDistribution U u) :=
    (P102.U4.derivative_classicalCompatibility n ℝ U {t,t} u (hu.of_le (by simp))).symm
  simp_rw [hz, hd] at h
  unfold NearEquation
  rw [minusLap_apply]
  change -(∑ t : Fin n, distributionDerivative {t,t} (P201.regularDistribution U u)) = _
  rw [sub_eq_add_neg, add_comm] at h
  exact (eq_sub_of_add_eq h).trans (by abel)


lemma derivativeBound {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : Space n → ℝ} {M : ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hw : WeakBounds U q 1 M u) (t : Fin n) :
    LpBound U q M (fun x => fderiv ℝ u x (coordinate n t)) := by
  obtain ⟨w, hm, hn, he⟩ := hw.2.2 {t} (by simp)
  have hd : distributionDerivative {t} (P201.regularDistribution U u) =
      P201.regularDistribution U (multiPartial u {t}) :=
    P102.U4.derivative_classicalCompatibility n ℝ U {t} u (hu.of_le (by simp))
  have ha := (P102.U4.regular_injectivity n ℝ U w (multiPartial u {t})
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable Fact.out))
    ((smooth_multiPartial hu {t}).continuousOn.locallyIntegrableOn U.isOpen.measurableSet)).mp
      (he.symm.trans hd)
  have eq : multiPartial u {t} = (fun x => fderiv ℝ u x (coordinate n t)) := multiPartial_singleton u t
  rw [← eq]
  rw [← toReal_eLpNorm, eLpNorm_congr_ae ha] at hn
  exact ⟨MemLp.ae_eq ha hm,hn⟩

/-- First derivatives of the forcing components only occur in the equation. -/
theorem smoothGain (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (I J : Type) [Fintype I] [Fintype J] :
    let q := ENNReal.ofReal p
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ P : Domain n, P ≤ V → ∀ x ∈ (P : Set (Space n)),
      ∃ X : Domain n, x ∈ X ∧ X ≤ P ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i j : I → Fin n) (e : I → SmoothCoefficient ℝ U)
        (d : J → Fin n) (b : J → SmoothCoefficient ℝ U),
      (∀ l, ∀ y ∈ (P : Set (Space n)), ‖(e l).val y‖ ≤ δ) →
      (∀ l, JetBound U B (e l)) → (∀ l, JetBound U B (b l)) →
      ∀ (u f : Space n → ℝ) (v : J → Space n → ℝ) (M : ℝ),
      ContDiffOn ℝ ∞ u U → ContinuousOn f U → (∀ l, ContDiffOn ℝ ∞ (v l) U) →
      LpBound U q M u → LpBound U q M f → (∀ l, LpBound U q M (v l)) →
      (∀ y ∈ (U : Set (Space n)),
        -(∑ t : Fin n, multiPartial u {t,t} y) =
          (∑ l, (e l).val y * multiPartial u {i l,j l} y) -
          (∑ l, (b l).val y * multiPartial (v l) {d l} y) + f y) →
      ∀ t : Fin n, LpBound X q (C*M) (fun y => fderiv ℝ u y (coordinate n t)) := by
  let q := ENNReal.ofReal p
  let : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨δ, hd, gain⟩ := localGain hn p hp hVU hU I J 0 (by decide)
  refine ⟨δ, hd, ?_⟩
  intro B hB P hPV x hx
  obtain ⟨X,hX,hXP,C,hC,h⟩ := gain B hB P hPV x hx
  refine ⟨X,hX,hXP,C,hC,?_⟩
  intro i j e d b small he hb u f v M su sf sv hu hf hv eq t
  have hPU : P ≤ U := hPV.trans (show V ≤ U from fun _ hy => hVU.2 (subset_closure hy))
  exact derivativeBound (su.mono (hXP.trans hPU))
    (h i j e d b small he hb u f v M hu hf hv (hu.restrict hPU).weakZero
      (fun l => ((hv l).restrict hPU).weakZero) (classicalEquation i j e d b v u f su sf sv eq)) t

open Filter Topology

/-- Normalizing the coordinates at the center suffices. There is no
smallness assumption on the coefficients on the original chart. -/
theorem gainAt (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (x : Space n) (hx : x ∈ V)
    (i j : I → Fin n) (e : I → SmoothCoefficient ℝ U)
    (d : J → Fin n) (b : J → SmoothCoefficient ℝ U)
    (zero : ∀ l, (e l).val x = 0) (B : ℝ) (hB : 0 ≤ B)
    (he : ∀ l, JetBound U B (e l)) (hb : ∀ l, JetBound U B (b l)) :
    let q := ENNReal.ofReal p
    ∃ X : Domain n, x ∈ X ∧ X ≤ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u f : Space n → ℝ) (v : J → Space n → ℝ) (M : ℝ),
      ContDiffOn ℝ ∞ u U → ContinuousOn f U → (∀ l, ContDiffOn ℝ ∞ (v l) U) →
      LpBound U q M u → LpBound U q M f → (∀ l, LpBound U q M (v l)) →
      (∀ y ∈ (U : Set (Space n)),
        -(∑ t : Fin n, multiPartial u {t,t} y) =
          (∑ l, (e l).val y * multiPartial u {i l,j l} y) -
          (∑ l, (b l).val y * multiPartial (v l) {d l} y) + f y) →
      ∀ t : Fin n, LpBound X q (C*M) (fun y => fderiv ℝ u y (coordinate n t)) := by
  obtain ⟨δ,hd,gain⟩ := smoothGain hn p hp hVU hU I J
  have hxU : x ∈ U := hVU.2 (subset_closure hx)
  have small : ∀ᶠ y in 𝓝 x, ∀ l, ‖(e l).val y‖ < δ := by
    refine eventually_all.mpr fun l => ?_
    have hc := (e l).property.continuousOn.continuousAt (U.isOpen.mem_nhds hxU)
    exact hc.norm.eventually (gt_mem_nhds (by simpa [zero] using hd))
  obtain ⟨O,ho,op,hxO⟩ := mem_nhds_iff.mp
    (inter_mem (V.isOpen.mem_nhds hx) small)
  let P : Domain n := ⟨O,op⟩
  have hPV : P ≤ V := fun _ hy => (ho hy).1
  obtain ⟨X,hX,hXP,C,hC,h⟩ := gain B hB P hPV x hxO
  exact ⟨X,hX,hXP.trans hPV,C,hC,h i j e d b (fun l _ hy => ((ho hy).2 l).le) he hb⟩

/-- Sum local estimates on a finite subcover. The family of data may
already incorporate the two residual equations by taking a subtype. -/
theorem compactBound {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {Z : Type} (F : Z → Y → ℝ) (N : Z → ℝ)
    (pos : ∀ z y, 0 ≤ F z y) (mem : ∀ z, MemLp (F z) q μ)
    (h : ∀ x : Y, ∃ O : Set Y, IsOpen O ∧ x ∈ O ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ z, lpNorm (F z) q (μ.restrict O) ≤ C * N z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, lpNorm (F z) q μ ≤ C * N z := by
  classical
  choose O op inside C nn bound using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover O op
    (fun x _ => mem_iUnion.mpr ⟨x,inside x⟩)
  refine ⟨∑ x ∈ s, C x, Finset.sum_nonneg (fun x _ => nn x), ?_⟩
  intro z
  let v := fun x => (O x).indicator (F z)
  have hv (x : Y) : MemLp (v x) q μ := (mem z).indicator (op x).measurableSet.nullMeasurableSet
  have le (y : Y) : ‖F z y‖ ≤ (∑ x ∈ s, v x) y := by
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨hx',hy⟩ := mem_iUnion.mp hx
    rw [Real.norm_of_nonneg (pos z y), Finset.sum_apply]
    exact (indicator_of_mem hy (F z)).ge.trans (Finset.single_le_sum
      (f := fun a => v a y) (fun a _ => indicator_nonneg (fun t _ => pos z t) y) hx')
  apply (lpNorm_mono_real (memLp_finsetSum' s (fun x _ => hv x)) le).trans
  apply (lpNorm_sum_le (fun x _ => hv x) hq).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  simp only [v, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict
    (op x).measurableSet.nullMeasurableSet]
  exact bound x z

end IndexGeometry.GEO12.ASD.Obstruction.Local

namespace IndexGeometry.GEO12.ASD.Obstruction
open Geometry Gauge
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {x : M}

/-- The second order symbol in real derivative conventions, before the
two factors of i. The factor two cancels the self-dual projection factor. -/
theorem weightedSymbol (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (ξ : Cotangent M x) (b : BundleConstruction.lieFiber G 1 x) :
    (epsilon G ξ (contraction G g ξ b)).val -
      (2 : ℝ) • (projectedWedge G g o dim ξ b).val.curryLeft (sharp g x ξ) =
      -(ξ (sharp g x ξ) • b.val) := by
  let a := exteriorOne ξ b.val
  have hs : (starTwo g o dim x r a).curryLeft (sharp g x ξ) = 0 := by
    by_cases h : ξ = 0
    · subst ξ
      simp [sharp]
    exact star_wedge_horizontal g o dim h b.val
  change _ - (2 : ℝ) • (((2 : ℝ)⁻¹ • (a + starTwo g o dim x r a)).curryLeft _) = _
  rw [AlternatingMap.curryLeft_smul, AlternatingMap.curryLeft_add, LinearMap.smul_apply,
    LinearMap.add_apply, hs, add_zero, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  apply AlternatingMap.ext
  intro v
  change ξ (v 0) • (-b.val ![sharp g x ξ]) -
    (ξ (sharp g x ξ) • b.val ![v 0] - ξ (v 0) • b.val ![sharp g x ξ]) =
    -(ξ (sharp g x ξ) • b.val v)
  rw [smul_neg, ← one_eval b.val v]
  abel


variable (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)

lemma sharpSum (ξ η : Cotangent M x) :
    sharp g x (ξ + η : Cotangent M x) = sharp g x ξ + sharp g x η := by
  simp only [sharp, LinearMap.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

lemma starCross (ξ η : Cotangent M x) (b : FormAt x (Mat r) 1) :
    (starTwo g o dim x r (exteriorOne η b)).curryLeft (sharp g x ξ) +
    (starTwo g o dim x r (exteriorOne ξ b)).curryLeft (sharp g x η) = 0 := by
  have hz (ζ : Cotangent M x) :
      (starTwo g o dim x r (exteriorOne ζ b)).curryLeft (sharp g x ζ) = 0 := by
    by_cases h : ζ = 0
    · subst ζ
      simp [sharp]
    exact star_wedge_horizontal g o dim h b
  have ha : exteriorOne (ξ + η) b = exteriorOne ξ b + exteriorOne η b := by
    apply AlternatingMap.ext
    intro v
    simp only [exteriorOne_apply, LinearMap.add_apply, add_smul, AlternatingMap.add_apply]
    abel
  have h := hz (ξ + η)
  rw [ha, map_add, AlternatingMap.curryLeft_add, sharpSum, map_add,
    LinearMap.add_apply, LinearMap.add_apply, hz, hz, zero_add, add_zero] at h
  exact h

/-- In the second derivatives of a general matrix-valued one-form, the
star term disappears and the two longitudinal terms cancel by symmetry.
No Lie-algebra membership of the coordinate derivatives is needed. -/
theorem weightedHessian {ι : Type} [Fintype ι] (ξ : ι → Cotangent M x)
    (H : ι → ι → FormAt x (Mat r) 1) (sym : ∀ i j, H i j = H j i) (v : Tangent M x) :
    (∑ i, ∑ j, (ξ i v • (-(H i j) ![sharp g x (ξ j)]) -
      (2 : ℝ) • (project g o dim x r (exteriorOne (ξ j) (H i j))) ![sharp g x (ξ i),v])) =
    ∑ i, ∑ j, -(ξ j (sharp g x (ξ i)) • H i j ![v]) := by
  let E := fun i j => ξ i v • H i j ![sharp g x (ξ j)]
  let F := fun i j => (starTwo g o dim x r (exteriorOne (ξ j) (H i j))) ![sharp g x (ξ i),v]
  have hf (i j) : F i j + F j i = 0 := by
    unfold F
    rw [sym j i]
    exact congrArg (fun a : FormAt x (Mat r) 1 => a ![v]) (starCross g o dim (ξ i) (ξ j) (H i j))
  have z : (∑ i, ∑ j, F i j) = 0 := by
    have h : (∑ i, ∑ j, F i j) + (∑ i, ∑ j, F j i) = 0 := by
      simp_rw [← Finset.sum_add_distrib, hf, Finset.sum_const_zero]
    rw [Finset.sum_comm (f := fun i j => F j i)] at h
    exact (smul_eq_zero.mp (show (2 : ℝ) • (∑ i, ∑ j, F i j) = 0 by
      rw [two_smul]; exact h)).resolve_left (by norm_num)
  have expand (i j) :
      ξ i v • (-(H i j) ![sharp g x (ξ j)]) -
      (2 : ℝ) • (project g o dim x r (exteriorOne (ξ j) (H i j))) ![sharp g x (ξ i),v] =
      -(ξ j (sharp g x (ξ i)) • H i j ![v]) + (E j i - E i j) - F i j := by
    let a := exteriorOne (ξ j) (H i j)
    change _ - (2 : ℝ) • ((2 : ℝ)⁻¹ • (a + starTwo g o dim x r a)) ![sharp g x (ξ i),v] = _
    rw [AlternatingMap.smul_apply, smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),
      AlternatingMap.add_apply, smul_neg]
    unfold E F
    rw [sym j i]
    unfold a
    rw [exteriorOne_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [Finset.sum_sub_distrib]
  rw [z, Finset.sum_comm (f := fun i j => E j i), sub_self, add_zero, sub_zero]

end IndexGeometry.GEO12.ASD.Obstruction

namespace IndexGeometry.GEO12.ASD.Obstruction.Calculus
open Gauge Geometry C601 BundleConstruction
open scoped _root_.Manifold ContDiff Matrix Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {M : Manifold} {r k l : ℕ} {G : StructureGroup r} {B : Principal M G}
    {A : Loc M r 1} {x : M} {g : RiemannianMetric M} {o : Orientation M}
    {dim : M.dim = 4}

lemma twoTest {U : Set M} (op : IsOpen U) (hx : x ∈ U) (g : RiemannianMetric M)
    (a : Form M r 1) {z : Form M r 2} (sz : SmoothOnForm U z)
    {ξ : Cotangent M x} {f : M → ℝ} (h : Test ξ f) (w : Tangent M x) :
    twoTrace g a (fun y => f y • z y) x (extend x w) =
      -z x ![sharp g x ξ,w] := by
  have e (u v : Tangent M x) :
      covTwo g a (fun y => f y • z y) x (extend x u) (extend x w) (extend x v) =
      ξ v • z x ![u,w] := by
    rw [covTwo_eval, covMat]
    have d := dir_test h (evTwoS op sz hx (extVF u) (extVF w)) (extend x v)
    rw [ext_self,ext_self,ext_self] at d
    refine Eq.trans ?_ d
    simp only [smul_apply,h.2.1,zero_smul,zero_apply,mul_zero,zero_mul,sub_zero,add_zero]
    rfl
  have he (v : Tangent M x) : z x ![v,w] = (z x).curryLeft v ![w] := rfl
  simp only [twoTrace,negativeTrace,e,he,sharp,map_sum,map_smul,sum_apply,
    smul_apply,smul_smul]

abbrev Scalar (M : Manifold) := { f : M → ℝ // ScalarOn M Set.univ f }

def covector (f : Scalar M) (x : M) : Cotangent M x :=
  (mvfderiv M.model f.val x).toLinearMap

def center (f : Scalar M) (x : M) : Scalar M :=
  ⟨fun y => f.val y - f.val x, f.property.sub contMDiffOn_const⟩

lemma center_test (f : Scalar M) (x : M) : Test (covector f x) (center f x).val := by
  refine ⟨(center f x).property, sub_self _, ?_⟩
  intro v
  change mvfderiv M.model (f.val - fun _ => f.val x) x v = mvfderiv M.model f.val x v
  rw [mvfderiv_sub ((contMDiffOn_univ.mp f.property x).mdifferentiableAt (by simp))
    mdifferentiableAt_const]
  rw [mvfderiv_const,sub_zero]

variable {R : Submodule ℝ (Loc M r k)} {Y : Submodule ℝ (Loc M r l)}

def mul (s : Stable R) (f : Scalar M) : R →ₗ[ℝ] R where
  toFun := mulSection s f.val f.property
  map_add' u v := by
    apply Subtype.ext
    funext a y
    exact smul_add (f.val y) (u.val a y) (v.val a y)
  map_smul' c u := by
    apply Subtype.ext
    funext a y
    exact smul_comm (f.val y) c (u.val a y)

def comm (s : Stable R) (t : Stable Y) (L : R →ₗ[ℝ] Y) (f : Scalar M) : R →ₗ[ℝ] Y :=
  L.comp (mul s f) - (mul t f).comp L

lemma comm_eval (s : Stable R) (t : Stable Y) (L : R →ₗ[ℝ] Y) (f : Scalar M)
    (u : R) (x : M) :
    (comm s t L f u).val x x = (L (mul s (center f x) u)).val x x := by
  have he : mul s (center f x) u = mul s f u - f.val x • u := by
    apply Subtype.ext
    funext a y
    exact sub_smul (f.val y) (f.val x) (u.val a y)
  rw [he,map_sub,map_smul]
  rfl

lemma comm_symbol (s : Stable R) (t : Stable Y) (L : R →ₗ[ℝ] Y) (f : Scalar M)
    {E : Submodule ℝ (FormAt x (Mat r) k)} {F : Submodule ℝ (FormAt x (Mat r) l)}
    (σ : E →ₗ[ℝ] F) (h : SymbolOf B L (covector f x) σ)
    (u : R) (hu : u.val x x ∈ E) :
    (comm s t L f u).val x x = (σ ⟨_,hu⟩).val := by
  rw [comm_eval]
  obtain ⟨w,hw,he⟩ := h x (B.covers x) u ⟨_,hu⟩ rfl _ (center_test f x)
  rwa [show mul s (center f x) u = w from Subtype.ext hw.symm]

abbrev st (B : Principal M G) (k : ℕ) := stable (sections_forms B k)
abbrev stPlus (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) := stablePlus (sections_plus B g o dim)

lemma commQ (a : PrincipalConnection B A) (f : Scalar M) (z : plusForms B g o dim)
    (x : M) :
    (comm (stPlus B g o dim) (st B 1) (plusAdjoint g o dim a) f z).val x x =
      -(z.val x x).curryLeft (sharp g x (covector f x)) := by
  rw [comm_eval]
  apply AlternatingMap.ext
  intro v
  rw [alt1, neg_apply,one_eval ((z.val x x).curryLeft _)]
  rw [plusAdjoint_formula g o dim a _ x x (B.covers x), ← twoTrace_adjointTwo]
  exact twoTest (B.opened x) (B.covers x) g (A x) (z.property.1.1.1 x).1
    (center_test f x) (v 0)

variable (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
  (a : PrincipalConnection B A)

abbrev cD := comm (st B 0) (st B 1) (grad a)
abbrev cS := comm (st B 1) (st B 0) (codiff g a)
abbrev cT := comm (st B 1) (stPlus B g o dim) (dPlus g o dim a)
abbrev cQ := comm (stPlus B g o dim) (st B 1) (plusAdjoint g o dim a)

def fiberValue (u : forms B k) (x : M) : lieFiber G k x :=
  ⟨u.val x x, (u.property.1.1 x).2 x (B.covers x)⟩

lemma commD (f : Scalar M) (u : forms B 0) (x : M) :
    (cD a f u).val x x = (epsilon G (covector f x) (fiberValue u x)).val :=
  comm_symbol _ _ _ _ _ (symbol_first (sections_forms B 0) (grad_formula a)
    (epsilon G (covector f x)) (fun _ _ => rfl)) u (fiberValue u x).property

lemma commS (f : Scalar M) (b : forms B 1) (x : M) :
    (cS g a f b).val x x = (contraction G g (covector f x) (fiberValue b x)).val :=
  comm_symbol _ _ _ _ _ (symbol_adjoint (sections_forms B 1)
    (codiff_formula g a) (covector f x)) b (fiberValue b x).property

lemma commT (f : Scalar M) (b : forms B 1) (x : M) :
    (cT g o dim a f b).val x x =
      (projectedWedge G g o dim (covector f x) (fiberValue b x)).val :=
  comm_symbol _ _ _ _ _ (symbol_second (sections_forms B 1) (dPlus_formula g o dim a)
    (projectedWedge G g o dim (covector f x)) (projected_formula G g o dim _))
    b (fiberValue b x).property

def lead (f h : Scalar M) : Module.End ℝ (forms B 1) :=
  (cD a f).comp (cS g a h) + (2 : ℝ) • (cQ g o dim a f).comp (cT g o dim a h)

lemma lead_eval (f h : Scalar M) (b : forms B 1) (x : M) (v : Tangent M x) :
    (lead g o dim a f h b).val x x ![v] =
      covector f x v • (-(b.val x x) ![sharp g x (covector h x)]) -
      (2 : ℝ) • (project g o dim x r (exteriorOne (covector h x) (b.val x x)))
        ![sharp g x (covector f x),v] := by
  change (cD a f (cS g a h b)).val x x ![v] +
    (2 : ℝ) • (cQ g o dim a f (cT g o dim a h b)).val x x ![v] = _
  rw [commD,commQ,commT]
  change covector f x v • (cS g a h b).val x x Fin.elim0 + _ = _
  rw [commS, neg_apply, smul_neg, ← sub_eq_add_neg]
  rfl

lemma lead_diag (f : Scalar M) (b : forms B 1) (x : M) :
    (lead g o dim a f f b).val x x =
      -(covector f x (sharp g x (covector f x)) • b.val x x) := by
  change (cD a f (cS g a f b)).val x x +
    (2 : ℝ) • (cQ g o dim a f (cT g o dim a f b)).val x x = _
  have he : fiberValue (cS g a f b) x = contraction G g (covector f x) (fiberValue b x) :=
    Subtype.ext (commS g a f b x)
  rw [commD,he,commQ,commT,smul_neg,← sub_eq_add_neg]
  exact weightedSymbol g o dim (covector f x) (fiberValue b x)


def read (R : Submodule ℝ (Loc M r k)) (x : M) : R →ₗ[ℝ] FormAt x (Mat r) k where
  toFun u := u.val x x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma read_mul (s : Stable R) (f : Scalar M) (u : R) (x : M) :
    read R x (mul s f u) = f.val x • read R x u := rfl

variable {I : Type} [Fintype I] {φ h : I → Scalar M} {f : Scalar M}

def Expansion (φ : I → Scalar M) (f : Scalar M) (h : I → Scalar M) : Prop :=
  ∀ x, covector f x = ∑ i, (h i).val x • covector (φ i) x

lemma sharp_expansion (ex : Expansion φ f h) (x : M) :
    sharp g x (covector f x) = ∑ i, (h i).val x • sharp g x (covector (φ i) x) := by
  apply Transport.Native.metric_ext g
  intro j
  rw [g.symm,sharp_eq,ex x,g.symm x (basis x j)]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,sharp_eq]

lemma extForm (u v : forms B k) (h : ∀ x : M, read _ x u = read _ x v) : u = v :=
  sub_eq_zero.mp (diagonal_zero (u-v) fun x => sub_eq_zero.mpr (h x))

lemma expandD (ex : Expansion φ f h) (u : forms B 0) :
    cD a f u = ∑ i, mul (st B 1) (h i) (cD a (φ i) u) := by
  apply extForm
  intro x
  rw [map_sum]
  simp only [read_mul]
  have he (t : Scalar M) (v : Fin 1 → Tangent M x) :
      read _ x (cD a t u) v = covector t x (v 0) • u.val x x Fin.elim0 := by
    exact congrArg (fun b : FormAt x (Mat r) 1 => b v) (commD a t u x)
  apply AlternatingMap.ext
  intro v
  simp only [sum_apply,smul_apply,he,ex x,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.sum_smul,smul_smul]

lemma expandQ (ex : Expansion φ f h) (z : plusForms B g o dim) :
    cQ g o dim a f z = ∑ i, mul (st B 1) (h i) (cQ g o dim a (φ i) z) := by
  apply extForm
  intro x
  have he (t : Scalar M) : read _ x (cQ g o dim a t z) =
      -(z.val x x).curryLeft (sharp g x (covector t x)) := commQ a t z x
  simp only [map_sum, read_mul, he, sharp_expansion g ex x, map_smul, smul_neg,
    Finset.sum_neg_distrib]

lemma expandS (ex : Expansion φ f h) (b : forms B 1) :
    cS g a f b = ∑ i, mul (st B 0) (h i) (cS g a (φ i) b) := by
  apply extForm
  intro x
  have he (t : Scalar M) (v : Fin 0 → Tangent M x) :
      read _ x (cS g a t b) v = -L (b.val x) x (sharp g x (covector t x)) := by
    change (cS g a t b).val x x v = _
    rw [commS]
    change -b.val x x ![sharp g x (covector t x)] = _
    rw [alt1]
    rfl
  apply AlternatingMap.ext
  intro v
  simp only [map_sum, read_mul, sum_apply, smul_apply,he, sharp_expansion g ex x,
    map_smul, smul_neg, Finset.sum_neg_distrib]

lemma expandT (ex : Expansion φ f h) (b : forms B 1) :
    cT g o dim a f b = ∑ i, mul (stPlus B g o dim) (h i) (cT g o dim a (φ i) b) := by
  apply diag_plus_injective (sections_plus B g o dim)
  intro x
  apply Subtype.ext
  change read _ x (cT g o dim a f b) = read _ x
    (∑ i, mul (stPlus B g o dim) (h i) (cT g o dim a (φ i) b))
  have he (t : Scalar M) : read _ x (cT g o dim a t b) =
      project g o dim x r (exteriorOne (covector t x) (b.val x x)) := commT g o dim a t b x
  rw [map_sum]
  simp only [read_mul,he,← map_smul,← map_sum]
  apply congrArg (project g o dim x r)
  apply AlternatingMap.ext
  intro v
  simp only [sum_apply,smul_apply,exteriorOne_apply,ex x,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.sum_smul,smul_smul,smul_sub,Finset.sum_sub_distrib]


lemma first (s : Stable R) (t : Stable Y) (L : R →ₗ[ℝ] Y)
    (c : Scalar M → R →ₗ[ℝ] Y) (eq : c = comm s t L)
    (de : ∀ u, c f u = ∑ i, mul t (h i) (c (φ i) u)) (u : R) :
    L (mul s f u) = mul t f (L u) + ∑ i, mul t (h i) (c (φ i) u) := by
  rw [← de,eq]
  change _ = _ + (L (mul s f u) - mul t f (L u))
  abel

def weighted : Module.End ℝ (forms B 1) :=
  (grad a).comp (codiff g a) + (2 : ℝ) •
    (plusAdjoint g o dim a).comp (dPlus g o dim a)

def drift (f : Scalar M) (b : forms B 1) :=
  cD a f (codiff g a b) + grad a (cS g a f b) +
  (2 : ℝ) • (cQ g o dim a f (dPlus g o dim a b) + plusAdjoint g o dim a (cT g o dim a f b))

lemma weighted_expand {H : I → I → Scalar M}
    (ex : Expansion φ f h) (eh : ∀ i, Expansion φ (h i) (H i)) (b : forms B 1) :
    weighted g o dim a (mul (st B 1) f b) =
      mul (st B 1) f (weighted g o dim a b) +
      (∑ i, mul (st B 1) (h i) (drift g o dim a (φ i) b)) +
      ∑ i, ∑ j, mul (st B 1) (H i j) (lead g o dim a (φ j) (φ i) b) := by
  have D {t : Scalar M} {v : I → Scalar M} (et : Expansion φ t v) :=
    first _ _ (grad a) (cD a) rfl (expandD a et)
  have Q {t : Scalar M} {v : I → Scalar M} (et : Expansion φ t v) :=
    first _ _ (plusAdjoint g o dim a) (cQ g o dim a) rfl (expandQ g o dim a et)
  have S := first _ _ (codiff g a) (cS g a) rfl (expandS g a ex)
  have T := first _ _ (dPlus g o dim a) (cT g o dim a) rfl (expandT g o dim a ex)
  simp only [weighted, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    S b,T b,map_add,map_sum,D ex,Q ex]
  simp_rw [fun i => D (eh i) (cS g a (φ i) b),fun i => Q (eh i) (cT g o dim a (φ i) b)]
  simp only [lead, drift, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add,map_smul,Finset.sum_add_distrib,smul_add,Finset.smul_sum]
  abel


def metricCoeff (φ : I → Scalar M) (x : M) (i j : I) : ℝ :=
  covector (φ i) x (sharp g x (covector (φ j) x))

lemma lead_trace (φ : I → Scalar M) (H : I → I → ℝ)
    (sym : ∀ i j, H i j = H j i) (b : forms B 1) (x : M) :
    (∑ i, ∑ j, H i j • read _ x (lead g o dim a (φ j) (φ i) b)) =
    -((∑ i, ∑ j, metricCoeff g φ x i j * H i j) • read _ x b) := by
  let u := fun i j => H j i • b
  have hs (i j) : (u i j).val x x = (u j i).val x x := by
    unfold u
    rw [sym j i]
  apply AlternatingMap.ext
  intro v
  rw [one_eval,one_eval _ v,Finset.sum_comm,Finset.sum_comm
    (f := fun i j => metricCoeff g φ x i j * H i j)]
  refine Eq.trans ?_ ((weightedHessian g o dim (fun i => covector (φ i) x)
    (fun i j => (u i j).val x x) hs (v 0)).trans ?_)
  · simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_smul, ← map_smul]
    exact lead_eval g o dim a (φ i) (φ j) (u i j) x (v 0)
  · have eu (i j) : (u i j).val x x = H j i • read _ x b := rfl
    simp only [eu,sum_apply,smul_apply,neg_apply,Finset.sum_smul,Finset.sum_neg_distrib,
      smul_smul,metricCoeff]

theorem weighted_formula {H : I → I → Scalar M}
    (ex : Expansion φ f h) (eh : ∀ i, Expansion φ (h i) (H i)) (b : forms B 1)
    (x : M) (sym : ∀ i j, (H i j).val x = (H j i).val x) :
    read _ x (weighted g o dim a (mul (st B 1) f b)) =
      f.val x • read _ x (weighted g o dim a b) +
      (∑ i, (h i).val x • read _ x (drift g o dim a (φ i) b)) -
      (∑ i, ∑ j, metricCoeff g φ x i j * (H i j).val x) • read _ x b := by
  rw [weighted_expand g o dim a ex eh]
  simp only [map_add,map_sum,read_mul,sub_eq_add_neg]
  rw [lead_trace g o dim a φ (fun i j => (H i j).val x) sym b x]


open P201Specs
variable {n : ℕ}

lemma smoothPartial {F : Space n → ℝ} (s : ContDiff ℝ ∞ F) (α : MultiIndex n) :
    ContDiff ℝ ∞ (multiPartial F α) :=
  contDiffOn_univ.mp (P201.Heat.smooth_multiPartial (Ω := ⊤) s.contDiffOn α)

lemma partialPair {F : Space n → ℝ} (s : ContDiff ℝ ∞ F) (i j : Fin n) :
    multiPartial (multiPartial F {i}) {j} = multiPartial F {i,j} := by
  have compat (α : MultiIndex n) (u : Space n → ℝ) (hu : ContDiff ℝ ∞ u) :=
    P102.U4.derivative_classicalCompatibility n ℝ ⊤ α u
      ((hu.of_le (by simp)).contDiffOn)
  funext y
  apply P201.Heat.smoothRepresentative_unique (Ω := ⊤)
    (smoothPartial (smoothPartial s {i}) {j}).contDiffOn
    (smoothPartial s {i,j}).contDiffOn _ (show y ∈ (⊤ : Domain n) from Set.mem_univ _)
  exact (compat {j} _ (smoothPartial s {i})).symm.trans
    ((congrArg (P102.U4.distributionPartial {j}) (compat {i} F s).symm).trans
    ((P102.U4.derivative_add n ℝ ⊤ {j} {i} _).symm.trans (by
      rw [add_comm]
      exact compat {i,j} F s)))

variable {Φ : M → Space n} (hΦ : ContMDiff M.model 𝓘(ℝ, Space n) ∞ Φ)

def pull (hΦ : ContMDiff M.model 𝓘(ℝ, Space n) ∞ Φ) {F : Space n → ℝ}
    (s : ContDiff ℝ ∞ F) : Scalar M :=
  ⟨F ∘ Φ, (s.comp_contMDiff hΦ).contMDiffOn⟩

def coords (hΦ : ContMDiff M.model 𝓘(ℝ, Space n) ∞ Φ) (i : Fin n) : Scalar M :=
  pull hΦ (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).contDiff

lemma pull_covector {F : Space n → ℝ} (s : ContDiff ℝ ∞ F)
    (x : M) (v : Tangent M x) :
    covector (pull hΦ s) x v =
      fderiv ℝ F (Φ x) (mfderiv M.model 𝓘(ℝ, Space n) Φ x v) := by
  change mfderiv M.model 𝓘(ℝ) (F ∘ Φ) x v = _
  rw [mfderiv_comp x (s.differentiable (by simp) _).mdifferentiableAt
    ((hΦ x).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl

lemma pull_expansion {F : Space n → ℝ} (s : ContDiff ℝ ∞ F) :
    Expansion (coords hΦ) (pull hΦ s) (fun i => pull hΦ (smoothPartial s {i})) := by
  intro x
  apply LinearMap.ext
  intro v
  let w : Space n := mfderiv M.model 𝓘(ℝ, Space n) Φ x v
  have co (i : Fin n) : covector (coords hΦ i) x v = w i := by
    unfold coords
    rw [pull_covector,ContinuousLinearMap.fderiv]
    rfl
  rw [pull_covector,LinearMap.sum_apply]
  change fderiv ℝ F (Φ x) w = _
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,LinearMap.smul_apply,co]
  apply Finset.sum_congr rfl
  intro i _
  change w i * _ = multiPartial F {i} (Φ x) * w i
  have ep : multiPartial F {i} = fun y => fderiv ℝ F y (coordinate n i) :=
    P201.Heat.multiPartial_singleton F i
  rw [ep,mul_comm]
  rfl


theorem weighted_pull {F : Space n → ℝ} (s : ContDiff ℝ ∞ F) (b : forms B 1) (x : M) :
    read _ x (weighted g o dim a (mul (st B 1) (pull hΦ s) b)) =
      F (Φ x) • read _ x (weighted g o dim a b) +
      (∑ i, multiPartial F {i} (Φ x) • read _ x (drift g o dim a (coords hΦ i) b)) -
      (∑ i, ∑ j, metricCoeff g (coords hΦ) x i j * multiPartial F {i,j} (Φ x)) •
        read _ x b := by
  have e (i j : Fin n) :
      (pull hΦ (smoothPartial (smoothPartial s {i}) {j})).val x =
      multiPartial F {i,j} (Φ x) := congrFun (partialPair s i j) (Φ x)
  have sym (i j : Fin n) :
      (pull hΦ (smoothPartial (smoothPartial s {i}) {j})).val x =
      (pull hΦ (smoothPartial (smoothPartial s {j}) {i})).val x := by
    rw [e,e,show ({i,j} : MultiIndex n) = {j,i} from add_comm {i} {j}]
  have H := weighted_formula g o dim a (pull_expansion hΦ s)
    (fun i => pull_expansion hΦ (smoothPartial s {i})) b x sym
  simp_rw [e] at H
  exact H

open Filter
def LocalAt (L : R →ₗ[ℝ] Y) : Prop :=
  ∀ (x : M) (u v : R), (∀ᶠ y in 𝓝 x, read _ y u = read _ y v) →
    read _ x (L u) = read _ x (L v)

lemma local_of_comm (s : Stable R) (t : Stable Y) (L : R →ₗ[ℝ] Y)
    (sep : ∀ u v : R, (∀ x, read _ x u = read _ x v) → u = v)
    (van : ∀ (x : M) (f : Scalar M) (u : R), read _ x u = 0 →
      read _ x (comm s t L f u) = 0) : LocalAt L := by
  intro x u v h
  obtain ⟨ψ,_,hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp h
  let f : Scalar M := ⟨ψ, ψ.contMDiff.contMDiffOn⟩
  have hx : f.val x = 1 := ψ.eventuallyEq_one.self_of_nhds
  have h0 : mul s f (u-v) = 0 := by
    apply sep
    intro y
    rw [read_mul,map_sub,map_zero]
    by_cases hy : y ∈ tsupport ψ
    · rw [hψ hy,sub_self,smul_zero]
    · rw [show f.val y = 0 from image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have eq := van x f (u-v) (by rw [map_sub,h.self_of_nhds,sub_self])
  change read _ x (L (mul s f (u-v)) - mul t f (L (u-v))) = 0 at eq
  rw [h0,map_zero,map_sub,map_zero,read_mul,hx,one_smul,zero_sub,neg_eq_zero,
    map_sub,map_sub,sub_eq_zero] at eq
  exact eq

lemma localD : LocalAt (grad a) := by
  apply local_of_comm (st B 0) (st B 1) _ extForm
  intro x f u h
  have z : fiberValue u x = 0 := Subtype.ext h
  change (cD a f u).val x x = 0
  rw [commD,z,map_zero]
  rfl

lemma localQ : LocalAt (plusAdjoint g o dim a) := by
  apply local_of_comm (stPlus B g o dim) (st B 1) _ (fun u v h =>
    diag_plus_injective (sections_plus B g o dim) u v (fun x => Subtype.ext (h x)))
  intro x f u h
  change u.val x x = 0 at h
  change (cQ g o dim a f u).val x x = 0
  rw [commQ,h,AlternatingMap.curryLeft_zero,LinearMap.zero_apply,neg_zero]

lemma localS : LocalAt (codiff g a) := by
  apply local_of_comm (st B 1) (st B 0) _ extForm
  intro x f u h
  have z : fiberValue u x = 0 := Subtype.ext h
  change (cS g a f u).val x x = 0
  rw [commS,z,map_zero]
  rfl

lemma localT : LocalAt (dPlus g o dim a) := by
  apply local_of_comm (st B 1) (stPlus B g o dim) _ extForm
  intro x f u h
  have z : fiberValue u x = 0 := Subtype.ext h
  change (cT g o dim a f u).val x x = 0
  rw [commT,z,map_zero]
  rfl

lemma localWeighted : LocalAt (weighted g o dim a) := by
  intro x u v h
  have e := localD a x (codiff g a u) (codiff g a v)
    (h.eventually_nhds.mono fun y hy => localS g a y u v hy)
  have l := localQ g o dim a x (dPlus g o dim a u) (dPlus g o dim a v)
    (h.eventually_nhds.mono fun y hy => localT g o dim a y u v hy)
  simp only [weighted,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    map_add,map_smul,e,l]


abbrev DataSpace (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) := (forms B 1) × (forms B 0) × (plusForms B g o dim)

variable {g o dim}

def scale (t : Scalar M) (w : DataSpace B g o dim) : DataSpace B g o dim :=
  (mul (st B 1) t w.1, mul (st B 0) t w.2.1, mul (stPlus B g o dim) t w.2.2)

def residual (w : DataSpace B g o dim) : forms B 1 :=
  weighted g o dim a w.1 - grad a w.2.1 - (2 : ℝ) • plusAdjoint g o dim a w.2.2

def firstCoeff (t : Scalar M) (w : DataSpace B g o dim) : forms B 1 :=
  drift g o dim a t w.1 - cD a t w.2.1 - (2 : ℝ) • cQ g o dim a t w.2.2

lemma scaledResidual {F : Space n → ℝ} (s : ContDiff ℝ ∞ F)
    (w : DataSpace B g o dim) (x : M) :
    read _ x (residual a (scale (pull hΦ s) w)) =
      F (Φ x) • read _ x (residual a w) +
      (∑ i, multiPartial F {i} (Φ x) • read _ x (firstCoeff a (coords hΦ i) w)) -
      (∑ i, ∑ j, metricCoeff g (coords hΦ) x i j * multiPartial F {i,j} (Φ x)) •
        read _ x w.1 := by
  have D := first _ _ (grad a) (cD a) rfl (expandD a (pull_expansion hΦ s))
  have Q := first _ _ (plusAdjoint g o dim a) (cQ g o dim a) rfl
    (expandQ g o dim a (pull_expansion hΦ s))
  simp only [residual,scale,firstCoeff,map_sub,map_smul,weighted_pull g o dim a hΦ s,D,Q,
    map_sum,map_add,read_mul,smul_sub,Finset.sum_sub_distrib,Finset.smul_sum,smul_add,
    show (pull hΦ s).val x = F (Φ x) from rfl,
    show ∀ i, (pull hΦ (smoothPartial s {i})).val x = multiPartial F {i} (Φ x) from fun _ => rfl,
    smul_smul, mul_comm (2:ℝ)]
  abel

variable {J : Type} [Fintype J]

def Represents (Φ : M → Space n) (E : J → DataSpace B g o dim)
    (F : J → Space n → ℝ) (w : DataSpace B g o dim) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x,
    read _ y w.1 = ∑ j, F j (Φ y) • read _ y (E j).1 ∧
    read _ y w.2.1 = ∑ j, F j (Φ y) • read _ y (E j).2.1 ∧
    read _ y w.2.2 = ∑ j, F j (Φ y) • read _ y (E j).2.2

lemma representedResidual {E : J → DataSpace B g o dim}
    {F : J → Space n → ℝ} (s : ∀ j, ContDiff ℝ ∞ (F j))
    {w : DataSpace B g o dim} (rep : Represents Φ E F w x) :
    read _ x (residual a w) =
      ∑ j, read _ x (residual a (scale (pull hΦ (s j)) (E j))) := by
  have hb := localWeighted g o dim a x w.1
    (∑ j, mul (st B 1) (pull hΦ (s j)) (E j).1) (by
      filter_upwards [rep] with y hy
      simp only [map_sum,read_mul]
      exact hy.1)
  have hu := localD a x w.2.1 (∑ j, mul (st B 0) (pull hΦ (s j)) (E j).2.1) (by
    filter_upwards [rep] with y hy
    simp only [map_sum,read_mul]
    exact hy.2.1)
  have hz := localQ g o dim a x w.2.2
    (∑ j, mul (stPlus B g o dim) (pull hΦ (s j)) (E j).2.2) (by
      filter_upwards [rep] with y hy
      simp only [map_sum,read_mul]
      exact hy.2.2)
  simp only [residual,scale,map_sub,map_smul,hb,hu,hz,map_sum,Finset.sum_sub_distrib,
    Finset.smul_sum]


lemma flat_difference (m H : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, (m i j - if i = j then 1 else 0) * H i j) =
      (∑ i, ∑ j, m i j * H i j) - ∑ i, H i i := by
  simp [sub_mul,Finset.sum_sub_distrib,ite_mul]

/-- Scalar coordinate equation. The frame may include separate columns for
all three bundles. Only the degree-one component is differentiated twice. -/
theorem componentEquation [DecidableEq J] {E : J → DataSpace B g o dim}
    {F : J → Space n → ℝ} (s : ∀ j, ContDiff ℝ ∞ (F j))
    {w : DataSpace B g o dim} (rep : Represents Φ E F w x) (eq : residual a w = 0)
    (k : J) (ℓ : FormAt x (Mat r) 1 →ₗ[ℝ] ℝ)
    (dual : ∀ j, ℓ (read _ x (E j).1) = if k = j then 1 else 0) :
    -(∑ i : Fin n, multiPartial (F k) {i,i} (Φ x)) =
      (∑ ij : Fin n × Fin n,
        (metricCoeff g (coords hΦ) x ij.1 ij.2 - if ij.1 = ij.2 then 1 else 0) *
          multiPartial (F k) {ij.1,ij.2} (Φ x)) -
      (∑ ji : J × Fin n, ℓ (read _ x (firstCoeff a (coords hΦ ji.2) (E ji.1))) *
        multiPartial (F ji.1) {ji.2} (Φ x)) +
      (-(∑ j, ℓ (read _ x (residual a (E j))) * F j (Φ x))) := by
  have e := congrArg ℓ (representedResidual a hΦ s rep)
  rw [eq,map_zero,map_zero] at e
  simp only [map_sum,scaledResidual a hΦ, map_sub,map_add,map_smul,smul_eq_mul,
    dual, Finset.sum_sub_distrib, Finset.sum_add_distrib] at e
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at e
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,
    flat_difference (metricCoeff g (coords hΦ) x)
      (fun i j => multiPartial (F k) {i,j} (Φ x))]
  simp only [mul_comm (ℓ _)] 
  linarith

lemma residual_zero (asd : AntiSelfDual B g o dim A) (w : DataSpace B g o dim)
    (h : grad asd.1 (w.2.1 - codiff g asd.1 w.1) = 0)
    (l : plusAdjoint g o dim asd.1 (w.2.2 - dPlus g o dim asd.1 w.1) = 0) :
    residual asd.1 w = 0 := by
  have e : weighted g o dim asd.1 w.1 =
      grad asd.1 w.2.1 + (2 : ℝ) • plusAdjoint g o dim asd.1 w.2.2 :=
    residualEquation asd w.1 w.2.1 w.2.2 h l
  rw [residual,e,add_sub_cancel_left,sub_self]


open InteriorLp MeasureTheory P201Specs.Elliptic.LocalW2p
open scoped ENNReal

variable {Ω U V : Domain n}

lemma jets {K : Type} [Fintype K] (hU : RelativelyCompactIn U Ω)
    (c : K → SmoothCoefficient ℝ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, JetBound U B (c k) := by
  have bound (i : K × Fin 3) : ∃ C : ℝ, ∀ y ∈ closure (U : Set (Space n)),
      ‖iteratedFDeriv ℝ i.2.val (c i.1).val y‖ ≤ C :=
    hU.1.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv (c i.1).property Ω.isOpen
        (k := i.2.val) (by simp)).mono hU.2)
  choose C hc using bound
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro k y hy m hm
  let i : K × Fin 3 := (k,⟨m,by omega⟩)
  exact (hc i y (subset_closure hy)).trans
    ((hB (Set.mem_range_self i)).trans (le_max_right _ _))

lemma rowBound {q : ℝ≥0∞} (hq : 1 ≤ q)
    (c : J → SmoothCoefficient ℝ Ω) {F : J → Space n → ℝ}
    {R D : ℝ} (hD : 0 ≤ D) (h : U ≤ Ω)
    (hc : ∀ j, JetBound U D (c j)) (hf : ∀ j, LpBound U q R (F j)) :
    LpBound U q (Fintype.card J * D * R) (-(∑ j, (c j).val * F j)) := by
  have e (j) := coefficientLp (c j) (hf j).1 h hD
    (fun x hx => by simpa using hc j x hx 0 (by decide))
  refine ⟨(memLp_finsetSum' _ (fun j _ => (e j).1)).neg, ?_⟩
  rw [lpNorm_neg]
  apply (lpNorm_sum_le (fun j _ => (e j).1) hq).trans
  have hb := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    (e j).2.trans (mul_le_mul_of_nonneg_left (hf j).2 hD)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] using hb

theorem rowGain (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : RelativelyCompactIn U Ω)
    (y : Space n) (hy : y ∈ V) (k : J)
    (e : Fin n × Fin n → SmoothCoefficient ℝ Ω)
    (d : J × Fin n → SmoothCoefficient ℝ Ω) (c : J → SmoothCoefficient ℝ Ω)
    (zero : ∀ ij, (e ij).val y = 0) :
    let q := ENNReal.ofReal p
    ∃ X : Domain n, y ∈ X ∧ X ≤ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : J → Space n → ℝ), (∀ j, ContDiff ℝ ∞ (F j)) →
      (∀ t ∈ (U : Set (Space n)),
        -(∑ i : Fin n, multiPartial (F k) {i,i} t) =
          (∑ ij, (e ij).val t * multiPartial (F k) {ij.1,ij.2} t) -
          (∑ ji, (d ji).val t * multiPartial (F ji.1) {ji.2} t) +
          (-(∑ j, (c j).val t * F j t))) →
      ∀ R : ℝ, (∀ j, LpBound U q R (F j)) →
      ∀ i : Fin n, LpBound X q (C*R) (fun t => fderiv ℝ (F k) t (coordinate n i)) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp.le
  have h : U ≤ Ω := fun _ ht => hU.2 (subset_closure ht)
  obtain ⟨E,hE,he⟩ := jets hU e
  obtain ⟨D,_,hd⟩ := jets hU d
  obtain ⟨B,hB,hc⟩ := jets hU c
  obtain ⟨X,hX,hXV,C,hC,est⟩ := Local.gainAt hn p hp hVU hU.1 y hy
    Prod.fst Prod.snd (fun ij => cutCoeff h (e ij)) Prod.snd (fun ji => cutCoeff h (d ji))
    zero (max E D) (hE.trans (le_max_left _ _))
    (fun ij t ht m hm => (he ij t ht m hm).trans (le_max_left _ _))
    (fun ji t ht m hm => (hd ji t ht m hm).trans (le_max_right _ _))
  let K := (Fintype.card J : ℝ) * B
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨X,hX,hXV,C*(1+K),by positivity,?_⟩
  intro F sf eq R hf i
  have hr : 0 ≤ R := lpNorm_nonneg.trans (hf k).2
  have hu (j) : LpBound U q ((1+K)*R) (F j) :=
    ⟨(hf j).1,(hf j).2.trans (by nlinarith)⟩
  have hf' := rowBound hq c hB h hc hf
  rw [mul_assoc]
  apply est (F k) (-(∑ j, (c j).val * F j)) (fun ji => F ji.1) _
    (sf k).contDiffOn _ (fun ji => (sf ji.1).contDiffOn) (hu k)
    ⟨hf'.1,hf'.2.trans (show K*R ≤ (1+K)*R by linarith)⟩ (fun ji => hu ji.1) _ i
  · apply ContinuousOn.neg
    exact Finset.sum_induction (fun j => (c j).val * F j) (fun f => ContinuousOn f U)
      (fun _ _ => ContinuousOn.add) continuousOn_const
      (fun j _ => ((c j).property.continuousOn.mono h).mul (sf j).continuous.continuousOn)
  · intro t ht
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.mul_apply]
    exact eq t ht


/-- A local estimate on one degree-one coordinate for the actual ASD
residuals. The dual row is only required to be smooth on smooth one-forms. -/
theorem componentGain [DecidableEq J] (asd : AntiSelfDual B g o dim A)
    (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : RelativelyCompactIn U Ω)
    (y : Space n) (hy : y ∈ V)
    (ψ : Space n → M) (inv : ∀ t ∈ (U : Set (Space n)), Φ (ψ t) = t)
    (metric : ∀ i j, ContDiffOn ℝ ∞
      (fun t => metricCoeff g (coords hΦ) (ψ t) i j) Ω)
    (unit : ∀ i j, metricCoeff g (coords hΦ) (ψ y) i j = if i = j then 1 else 0)
    (E : J → DataSpace B g o dim) (k : J)
    (ℓ : ∀ x : M, FormAt x (Mat r) 1 →ₗ[ℝ] ℝ)
    (dual : ∀ t ∈ (U : Set (Space n)), ∀ j, ℓ (ψ t) (read _ (ψ t) (E j).1) =
      if k = j then 1 else 0)
    (smooth : ∀ b : forms B 1, ContDiffOn ℝ ∞ (fun t => ℓ (ψ t) (read _ (ψ t) b)) Ω) :
    let q := ENNReal.ofReal p
    ∃ X : Domain n, y ∈ X ∧ X ≤ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : DataSpace B g o dim) (F : J → Space n → ℝ), (∀ j, ContDiff ℝ ∞ (F j)) →
      (∀ t ∈ (U : Set (Space n)), Represents Φ E F w (ψ t)) →
      grad asd.1 (w.2.1 - codiff g asd.1 w.1) = 0 →
      plusAdjoint g o dim asd.1 (w.2.2 - dPlus g o dim asd.1 w.1) = 0 →
      ∀ R : ℝ, (∀ j, LpBound U q R (F j)) →
      ∀ i : Fin n, LpBound X q (C*R) (fun t => fderiv ℝ (F k) t (coordinate n i)) := by
  let e : Fin n × Fin n → SmoothCoefficient ℝ Ω := fun ij =>
    ⟨fun t => metricCoeff g (coords hΦ) (ψ t) ij.1 ij.2 - if ij.1 = ij.2 then 1 else 0,
      (metric ij.1 ij.2).sub contDiffOn_const⟩
  let d : J × Fin n → SmoothCoefficient ℝ Ω := fun ji =>
    ⟨_,smooth (firstCoeff asd.1 (coords hΦ ji.2) (E ji.1))⟩
  let c : J → SmoothCoefficient ℝ Ω := fun j => ⟨_,smooth (residual asd.1 (E j))⟩
  obtain ⟨X,hX,hXV,C,hC,est⟩ := rowGain hn p hp hVU hU y hy k e d c
    (fun ij => sub_eq_zero.mpr (unit ij.1 ij.2))
  refine ⟨X,hX,hXV,C,hC,?_⟩
  intro w F s rep hs ht
  apply est F s
  intro t h
  have eq := componentEquation asd.1 hΦ s (rep t h) (residual_zero asd w hs ht)
    k (ℓ (ψ t)) (dual t h)
  rw [inv t h] at eq
  exact eq


/-- Both the reconstruction and all coordinate functionals are valid
on a single neighborhood independent of the input section. -/
structure SectionFrame (R : Submodule ℝ (Loc M r k)) (x : M) where
  N : ℕ
  col : Fin N → R
  coeff : ∀ y : M, FormAt y (Mat r) k →ₗ[ℝ] (Fin N → ℝ)
  valid : ∀ᶠ y in 𝓝 x,
    (∀ i j, coeff y (read R y (col j)) i = if i = j then 1 else 0) ∧
    (∀ u : R, read R y u = ∑ i, coeff y (read R y u) i • read R y (col i)) ∧
    (∀ (u : R) i, ContMDiffAt M.model 𝓘(ℝ) ∞ (fun z => coeff z (read R z u) i) y)

theorem familyFrame (x : M) (dim : M.dim = 4) (L : Family M G g o k)
    (ev : ∀ (y : M) (u : R), read R y u ∈ L.space y)
    (sep : ∀ u v : R, (∀ y, read R y u = read R y v) → u = v)
    (range : ∀ v : ∀ y, L.space y,
      (∃! u : R, ∀ y, (⟨_,ev y u⟩ : L.space y) = v y) ↔ PatchSmooth B (L.values v)) :
    Nonempty (SectionFrame R x) := by
  classical
  let E := L.bundle B dim
  let s : R → ∀ y : M, L.space y := fun u y => ⟨_,ev y u⟩
  have smooth (u : R) : E.SectionOn Set.univ (s u) := by
    rw [L.section_equiv,← range]
    refine ⟨u,fun _ => rfl,?_⟩
    intro v h
    exact sep v u (fun y => congrArg Subtype.val (h y))
  have columns (j : Fin E.rank) :
      ∃ u : R, ∀ᶠ y in 𝓝 x, E.coord x y (s u y) = Pi.single j (1 : ℝ) := by
    obtain ⟨t,ht⟩ := SymbolRules.extendScalarColumn E x
      ((E.coord x x).symm (Pi.single j 1)) (fun _ => 1)
      (Eventually.of_forall fun _ => contMDiffAt_const)
    obtain ⟨u,hu,_⟩ := (range t.val).mpr ((L.section_equiv B dim _).mp t.property)
    refine ⟨u,?_⟩
    filter_upwards [ht] with y hy
    change E.coord x y (s u y) = _
    rw [show s u y = t.val y from hu y,hy,one_smul,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  choose b hb using columns
  have ext (y : M) : ∃ e : FormAt y (Mat r) k →ₗ[ℝ] (Fin E.rank → ℝ),
      e.comp (L.space y).subtype = (E.coord x y).toLinearMap :=
    LinearMap.exists_extend (p := L.space y) (E.coord x y).toLinearMap
  choose e he using ext
  have eval (y : M) (u : R) : e y (read R y u) = E.coord x y (s u y) :=
    DFunLike.congr_fun (he y) (s u y)
  refine ⟨⟨E.rank,b,e,?_⟩⟩
  filter_upwards [eventually_all.mpr hb, (E.opened x).mem_nhds (E.covers x)] with y hy hp
  refine ⟨fun i j => ?_,fun u => ?_,fun u i => ?_⟩
  · rw [eval,hy,Pi.single_apply]
  · have expand : s u y = ∑ i, e y (read R y u) i • s (b i) y := by
      apply (E.coord x y).injective
      rw [map_sum,← eval]
      funext j
      simp [map_smul,hy,Finset.sum_apply,Pi.single_apply]
    exact (congrArg (L.space y).subtype expand).trans (by rw [map_sum]; simp only [map_smul]; rfl)
  · simp_rw [eval]
    exact ((smooth u x i).contMDiffAt ((isOpen_univ.inter (E.opened x)).mem_nhds
      ⟨Set.mem_univ _,hp⟩))


theorem formFrame (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (k : ℕ) (x : M) : Nonempty (SectionFrame (forms B k) x) :=
  familyFrame (B := B) x dim (allForms G g o k)
    (fun y u => (fiberValue u y).property) extForm (diag_range (sections_forms B k))

theorem plusFrame (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (x : M) : Nonempty (SectionFrame (plusForms B g o dim) x) :=
  familyFrame (B := B) x dim (sdForms G g o dim)
    (fun y u => (evalPlus (sections_plus B g o dim) y u).property)
    (fun u v h => diag_plus_injective (sections_plus B g o dim) u v
      (fun y => Subtype.ext (h y))) (diag_plus_range (sections_plus B g o dim))

structure Frames (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (x : M) where
  one : SectionFrame (forms B 1) x
  zero : SectionFrame (forms B 0) x
  plus : SectionFrame (plusForms B g o dim) x

def frames (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (x : M) : Frames B g o dim x :=
  ⟨(formFrame B g o dim 1 x).some,(formFrame B g o dim 0 x).some,
    (plusFrame B g o dim x).some⟩

namespace Frames
variable (L : Frames B g o dim x)

abbrev Idx := Fin L.one.N ⊕ Fin L.zero.N ⊕ Fin L.plus.N

def column : L.Idx → DataSpace B g o dim
  | .inl i => (L.one.col i,0,0)
  | .inr (.inl i) => (0,L.zero.col i,0)
  | .inr (.inr i) => (0,0,L.plus.col i)

def coord (w : DataSpace B g o dim) : L.Idx → M → ℝ
  | .inl i => fun y => L.one.coeff y (read _ y w.1) i
  | .inr (.inl i) => fun y => L.zero.coeff y (read _ y w.2.1) i
  | .inr (.inr i) => fun y => L.plus.coeff y (read _ y w.2.2) i

def dual (i : Fin L.one.N) (y : M) : FormAt y (Mat r) 1 →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (L.one.coeff y)

lemma valid : ∀ᶠ y in 𝓝 x,
    (∀ i j, L.dual i y (read _ y (L.column j).1) = if Sum.inl i = j then 1 else 0) ∧
    (∀ (w : DataSpace B g o dim) j, ContMDiffAt M.model 𝓘(ℝ) ∞ (L.coord w j) y) ∧
    (∀ w : DataSpace B g o dim,
      read _ y w.1 = ∑ j, L.coord w j y • read _ y (L.column j).1 ∧
      read _ y w.2.1 = ∑ j, L.coord w j y • read _ y (L.column j).2.1 ∧
      read _ y w.2.2 = ∑ j, L.coord w j y • read _ y (L.column j).2.2) := by
  filter_upwards [L.one.valid,L.zero.valid,L.plus.valid] with y h1 h0 hp
  refine ⟨?_,?_,?_⟩
  · intro i j
    rcases j with j | j | j
    · simp only [Sum.inl.injEq]; exact h1.1 i j
    · simp [column]
    · simp [column]
  · intro w j
    rcases j with j | j | j
    · exact h1.2.2 w.1 j
    · exact h0.2.2 w.2.1 j
    · exact hp.2.2 w.2.2 j
  · intro w
    simp only [Fintype.sum_sum_type,column,coord,map_zero,smul_zero,Finset.sum_const_zero,
      zero_add,add_zero]
    exact ⟨h1.2.1 w.1,h0.2.1 w.2.1,hp.2.1 w.2.2⟩


/-- A single cutoff and two smaller domains serve every coordinate. -/
lemma cutoff {y : Space n} (hy : y ∈ Ω) :
    ∃ U V : Domain n, y ∈ V ∧ RelativelyCompactIn V U ∧ RelativelyCompactIn U Ω ∧
      ∀ u : Space n → ℝ, ContDiffOn ℝ ∞ u Ω →
        ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧ Set.EqOn f u U := by
  obtain ⟨R,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hy)
  let b : ContDiffBump y := ⟨R/2,R,half_pos hr,half_lt_self hr⟩
  let U : Domain n := ⟨Metric.ball y (R/2),Metric.isOpen_ball⟩
  let V : Domain n := ⟨Metric.ball y (R/2/2),Metric.isOpen_ball⟩
  refine ⟨U,V,Metric.mem_ball_self (by positivity : 0 < R/2/2),
    ⟨(Metric.isBounded_ball (x := y) (r := R/2/2)).isCompact_closure,
      Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (half_lt_self (half_pos hr)))⟩,
    ⟨(Metric.isBounded_ball (x := y) (r := R/2)).isCompact_closure,
      Metric.closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (half_lt_self hr).le).trans sub)⟩,?_⟩
  intro u hu
  refine ⟨fun t => b t * u t,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro t
    by_cases ht : t ∈ tsupport b
    · rw [b.tsupport_eq] at ht
      exact b.contDiff.contDiffAt.mul (hu.contDiffAt (Ω.isOpen.mem_nhds (sub ht)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with z hz
      exact (congrArg (· * u z) hz).trans (zero_mul _)
  · intro t ht
    change b t * u t = u t
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht),one_mul]

lemma lpCongr {u f : Space n → ℝ} {q : ℝ≥0∞} {R : ℝ}
    (eq : Set.EqOn u f U) (h : LpBound U q R u) : LpBound U q R f := by
  have he : u =ᵐ[domainMeasure U] f :=
    (ae_restrict_mem U.isOpen.measurableSet).mono (fun _ ht => eq ht)
  refine ⟨MemLp.ae_eq he h.1,?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he.symm]
  exact h.2


/-- The chart estimate with no global smoothness assumption on the
coordinate functions and no input derivative bounds. -/
theorem interior (asd : AntiSelfDual B g o dim A) (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (y : Space n) (hy : y ∈ Ω) (ψ : Space n → M) (hx : ψ y = x)
    (hs : ContMDiffOn 𝓘(ℝ, Space n) M.model ∞ ψ Ω)
    (inv : ∀ t ∈ (Ω : Set (Space n)), Φ (ψ t) = t)
    (left : ∀ t ∈ (Ω : Set (Space n)), ∀ᶠ z in 𝓝 (ψ t), ψ (Φ z) = z)
    (metric : ∀ i j, ContDiffOn ℝ ∞
      (fun t => metricCoeff g (coords hΦ) (ψ t) i j) Ω)
    (unit : ∀ i j, metricCoeff g (coords hΦ) (ψ y) i j = if i = j then 1 else 0) :
    let q := ENNReal.ofReal p
    ∃ U : Domain n, y ∈ U ∧ RelativelyCompactIn U Ω ∧
    ∀ k : Fin L.one.N, ∃ X : Domain n, y ∈ X ∧ X ≤ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : DataSpace B g o dim,
      grad asd.1 (w.2.1 - codiff g asd.1 w.1) = 0 →
      plusAdjoint g o dim asd.1 (w.2.2 - dPlus g o dim asd.1 w.1) = 0 →
      ∀ R : ℝ, (∀ j, LpBound U q R (L.coord w j ∘ ψ)) →
      ∀ i : Fin n, LpBound X q (C*R)
        (fun t => fderiv ℝ (L.coord w (.inl k) ∘ ψ) t (coordinate n i)) := by
  have hc := hs.continuousOn.continuousAt (Ω.isOpen.mem_nhds hy)
  rw [ContinuousAt,hx] at hc
  obtain ⟨O,ho,op,hyO⟩ := mem_nhds_iff.mp
    (inter_mem (Ω.isOpen.mem_nhds hy) (hc.eventually L.valid.eventually_nhds))
  let W : Domain n := ⟨O,op⟩
  have hw : W ≤ Ω := fun _ ht => (ho ht).1
  obtain ⟨U,V,hV,hVU,hU,cut⟩ := cutoff (Ω := W) (y := y) hyO
  have vu : V ≤ U := fun _ ht => hVU.2 (subset_closure ht)
  have uw : U ≤ W := fun _ ht => hU.2 (subset_closure ht)
  have smooth (w : DataSpace B g o dim) (j : L.Idx) :
      ContDiffOn ℝ ∞ (L.coord w j ∘ ψ) W := by
    intro t ht
    have sj := (ho ht).2.self_of_nhds.2.1 w j
    exact (contMDiffAt_iff_contDiffAt.mp
      (sj.comp t (hs.contMDiffAt (Ω.isOpen.mem_nhds (hw ht))))).contDiffWithinAt
  refine ⟨U,vu hV,⟨hU.1,hU.2.trans hw⟩,?_⟩
  intro k
  obtain ⟨X,hX,hXV,C,hC,est⟩ := componentGain hΦ asd hn p hp hVU hU y hV ψ
    (fun t ht => inv t (hw (uw ht))) (fun i j => (metric i j).mono hw) unit
    L.column (.inl k) (L.dual k)
    (fun _ ht => (ho (uw ht)).2.self_of_nhds.1 k)
    (fun b => smooth (b,0,0) (.inl k))
  have xu : X ≤ U := hXV.trans vu
  refine ⟨X,hX,xu,C,hC,?_⟩
  intro w h₁ h₂ R hR i
  choose F sF eF using fun j => cut _ (smooth w j)
  have rep (t : Space n) (ht : t ∈ U) : Represents Φ L.column F w (ψ t) := by
    have hm := hw (uw ht)
    have hy' : ∀ᶠ z in 𝓝 (ψ t), Φ z ∈ U := hΦ.continuous.continuousAt.eventually
      (U.isOpen.mem_nhds (show Φ (ψ t) ∈ U by rwa [inv t hm]))
    filter_upwards [(ho (uw ht)).2,hy',left t hm] with z hz hu hz'
    have he (j) : F j (Φ z) = L.coord w j z := (eF j hu).trans
      (congrArg (L.coord w j) hz')
    simp_rw [he]
    exact hz.2.2 w
  have bound := est w F sF rep h₁ h₂ R (fun j => lpCongr (eF j).symm (hR j)) i
  apply lpCongr _ bound
  intro t ht
  have he : F (.inl k) =ᶠ[𝓝 t] L.coord w (.inl k) ∘ ψ :=
    Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds (xu ht)) (eF (.inl k))
  exact congrArg (fun d : Space n →L[ℝ] ℝ => d (coordinate n i)) he.fderiv_eq

end Frames

open Support.HodgeSquare

lemma smoothCovector (f : Scalar M) : CovectorFieldOn M Set.univ (covector f) := by
  intro U hU sub Y hY
  exact Transport.Native.directional_smooth hU (f.property.mono sub) hY

lemma metric_smooth (g : RiemannianMetric M) (φ : I → Scalar M) (i j : I) :
    ContMDiff M.model 𝓘(ℝ) ∞ (fun y => metricCoeff g φ y i j) :=
  contMDiffOn_univ.mp (smoothCovector (φ i) Set.univ isOpen_univ Set.Subset.rfl _
    (TensorCalculus.raised_smooth g isOpen_univ (smoothCovector (φ j))))

/-- Orthonormalization is only at the center, by a constant linear
change of the existing smooth chart. -/
theorem normalizedCoordinates (g : RiemannianMetric M) (x : M) :
    ∃ (A : Geometry.Model M ≃L[ℝ] Space M.dim) (Φ : M → Space M.dim)
      (hΦ : ContMDiff M.model 𝓘(ℝ, Space M.dim) ∞ Φ),
      (Φ =ᶠ[𝓝 x] A ∘ extChartAt M.model x) ∧
      ∀ i j, metricCoeff g (coords hΦ) x i j = if i = j then 1 else 0 := by
  obtain ⟨b,hb⟩ := existsON g x
  let D : Geometry.Model M ≃ₗ[ℝ] (Fin M.dim → ℝ) :=
    (tangentSpaceCastModel M.model x).symm.toLinearEquiv.trans b.equivFun
  let A : Geometry.Model M ≃L[ℝ] Space M.dim :=
    (D.trans (WithLp.linearEquiv 2 ℝ (Fin M.dim → ℝ)).symm).toContinuousLinearEquiv
  let c := extChartAt M.model x
  obtain ⟨ρ,_,hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (extChartAt_source_mem_nhds (I := M.model) x)
  let Φ := fun y => ρ y • A (c y)
  have smooth : ContMDiff M.model 𝓘(ℝ, Space M.dim) ∞ Φ := by
    intro y
    by_cases hy : y ∈ tsupport ρ
    · exact ρ.contMDiffAt.smul (A.toContinuousLinearMap.contDiff.comp_contMDiffAt
        (SymbolRules.chartSmooth (a := x) (hρ hy)))
    · apply (contMDiffAt_const (c := (0 : Space M.dim))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change ρ z = 0 at hz
      simp [Φ,hz]
  have eq : Φ =ᶠ[𝓝 x] A ∘ c := by
    filter_upwards [ρ.eventuallyEq_one] with z hz
    change ρ z = 1 at hz
    simp [Φ,hz]
  refine ⟨A,Φ,smooth,eq,?_⟩
  have e (i j : Fin M.dim) : covector (coords smooth i) x (b j) =
      if i = j then 1 else 0 := by
    unfold coords
    rw [pull_covector,ContinuousLinearMap.fderiv,eq.mfderiv_eq]
    change (EuclideanSpace.proj i : Space M.dim →L[ℝ] ℝ) (mfderiv M.model 𝓘(ℝ, Space M.dim)
      (A.toContinuousLinearMap ∘ extChartAt M.model x) x (b j)) = _
    rw [mfderiv_comp x A.toContinuousLinearMap.differentiable.differentiableAt.mdifferentiableAt
      ((SymbolRules.chartSmooth (M := M) (a := x) (x := x) (mem_extChartAt_source x)).mdifferentiableAt
        (by simp)),mfderiv_eq_fderiv]
    change (fderiv ℝ A.toContinuousLinearMap (c x) (components x x (b j))) i = _
    rw [ContinuousLinearMap.fderiv]
    unfold components
    erw [mfderiv_extChartAt_self]
    change b.repr (b j) i = _
    simp [Finsupp.single_apply,eq_comm]
  have raised (j : Fin M.dim) : sharp g x (covector (coords smooth j) x) = b j := by
    apply Transport.Native.metric_ext g
    intro i
    have h : g.g x (b j) = covector (coords smooth j) x := by
      apply b.ext
      intro l
      rw [on_iff.mp hb,e]
    rw [g.symm,sharp_eq,g.symm x _ (b j),h]
  intro i j
  rw [metricCoeff,raised,e]


structure NormalChart (g : RiemannianMetric M) (x : M) where
  A : Geometry.Model M ≃L[ℝ] Space M.dim
  Φ : M → Space M.dim
  smooth : ContMDiff M.model 𝓘(ℝ, Space M.dim) ∞ Φ
  Ω : Domain M.dim
  center : Φ x ∈ Ω
  normalized : ∀ i j, metricCoeff g (coords smooth) x i j = if i = j then 1 else 0
  target : ∀ t ∈ (Ω : Set (Space M.dim)), A.symm t ∈ (extChartAt M.model x).target
  agrees : ∀ t ∈ (Ω : Set (Space M.dim)),
    Φ =ᶠ[𝓝 ((extChartAt M.model x).symm (A.symm t))] A ∘ extChartAt M.model x
  atCenter : Φ x = A (extChartAt M.model x x)

theorem normalChart (hc : Closed M) (g : RiemannianMetric M) (x : M) :
    Nonempty (NormalChart g x) := by
  obtain ⟨A,Φ,hΦ,eq,unit⟩ := normalizedCoordinates g x
  let c := extChartAt M.model x
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have e : Φ x = A (c x) := eq.self_of_nhds
  have ht : Tendsto A.symm (𝓝 (Φ x)) (𝓝 (c x)) := by
    rw [e]
    simpa using A.symm.continuous.tendsto (A (c x))
  have ev : ∀ᶠ t in 𝓝 (Φ x), A.symm t ∈ c.target ∧
      Φ =ᶠ[𝓝 (c.symm (A.symm t))] A ∘ c :=
    (ht.eventually (eventually_mem_set.mpr (SymbolRules.chartTarget hc hx))).and
      ((SymbolRules.symmTendsto hc hx).comp ht |>.eventually eq.eventually_nhds)
  obtain ⟨O,hO,op,inside⟩ := mem_nhds_iff.mp ev
  exact ⟨A,Φ,hΦ,⟨O,op⟩,inside,unit,fun _ h => (hO h).1,fun _ h => (hO h).2,e⟩

namespace NormalChart
variable (c : NormalChart g x)

def ψ := (extChartAt M.model x).symm ∘ c.A.symm

lemma center_inv : c.ψ (c.Φ x) = x := by
  rw [ψ,Function.comp_apply,c.atCenter,c.A.symm_apply_apply,
    (extChartAt M.model x).left_inv (mem_extChartAt_source _)]

lemma right (t : Space M.dim) (ht : t ∈ c.Ω) : c.Φ (c.ψ t) = t :=
  (c.agrees t ht).self_of_nhds.trans (by
    rw [Function.comp_apply,(extChartAt M.model x).right_inv (c.target t ht),c.A.apply_symm_apply])

lemma left (t : Space M.dim) (ht : t ∈ c.Ω) : ∀ᶠ z in 𝓝 (c.ψ t), c.ψ (c.Φ z) = z := by
  have hx := (extChartAt M.model x).map_target (c.target t ht)
  filter_upwards [c.agrees t ht,extChartAt_source_mem_nhds' hx] with z hz hm
  rw [hz,Function.comp_apply,ψ,Function.comp_apply,c.A.symm_apply_apply,
    (extChartAt M.model x).left_inv hm]

lemma inverse_smooth (hc : Closed M) :
    ContMDiffOn 𝓘(ℝ, Space M.dim) M.model ∞ c.ψ c.Ω := by
  intro t ht
  have h := SymbolRules.inverseSmooth hc (a := x) (x := c.ψ t)
    ((extChartAt M.model x).map_target (c.target t ht))
  rw [show extChartAt M.model x (c.ψ t) = c.A.symm t from
    (extChartAt M.model x).right_inv (c.target t ht)] at h
  exact (h.comp t c.A.symm.toContinuousLinearMap.contMDiffAt).contMDiffWithinAt


/-- Common inner domain for all degree-one coefficients. The outer
domain can be chosen inside any prescribed neighborhood of the center. -/
theorem estimate (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (L : Frames B g o dim x) (p : ℝ) (hp : 2 < p) (N : Set M) (hN : N ∈ 𝓝 x) :
    let q := ENNReal.ofReal p
    ∃ U X : Domain M.dim, c.Φ x ∈ X ∧ X ≤ U ∧ RelativelyCompactIn U c.Ω ∧
      (∀ t ∈ closure (U : Set (Space M.dim)), c.ψ t ∈ N) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : DataSpace B g o dim,
      grad asd.1 (w.2.1 - codiff g asd.1 w.1) = 0 →
      plusAdjoint g o dim asd.1 (w.2.2 - dPlus g o dim asd.1 w.1) = 0 →
      ∀ R : ℝ, (∀ j, LpBound U q R (L.coord w j ∘ c.ψ)) →
      ∀ (k : Fin L.one.N) (i : Fin M.dim),
        LpBound X q (C*R) (fun t => fderiv ℝ (L.coord w (.inl k) ∘ c.ψ) t (coordinate M.dim i)) := by
  have hs := c.inverse_smooth hc
  have ht := hs.continuousOn.continuousAt (c.Ω.isOpen.mem_nhds c.center)
  rw [ContinuousAt,c.center_inv] at ht
  obtain ⟨O,hO,op,inside⟩ := mem_nhds_iff.mp (inter_mem (c.Ω.isOpen.mem_nhds c.center)
    (ht hN))
  let W : Domain M.dim := ⟨O,op⟩
  have hw : W ≤ c.Ω := fun _ h => (hO h).1
  have metric (i j : Fin M.dim) : ContDiffOn ℝ ∞
      (fun t => metricCoeff g (coords c.smooth) (c.ψ t) i j) W :=
    fun t ht => (contMDiffAt_iff_contDiffAt.mp (((metric_smooth g (coords c.smooth) i j) _).comp t
      (hs.contMDiffAt (c.Ω.isOpen.mem_nhds (hw ht))))).contDiffWithinAt
  have unit (i j : Fin M.dim) : metricCoeff g (coords c.smooth) (c.ψ (c.Φ x)) i j =
      if i = j then 1 else 0 := by rw [c.center_inv,c.normalized]
  obtain ⟨U,hu,hU,rows⟩ := Frames.interior (hΦ := c.smooth) (L := L) asd
    (by omega) p (by linarith) (c.Φ x) (Ω := W) inside c.ψ c.center_inv (hs.mono hw)
    (fun t h => c.right t (hw h)) (fun t h => c.left t (hw h)) metric unit
  choose X hX _ C hC est using rows
  have common : ∀ᶠ t in 𝓝 (c.Φ x), ∀ k, t ∈ X k :=
    eventually_all.mpr fun k => eventually_mem_set.mpr ((X k).isOpen.mem_nhds (hX k))
  obtain ⟨D,hD,dopen,hd⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds hu) common)
  obtain ⟨K,hK⟩ := (Set.finite_range C).bddAbove
  refine ⟨U,⟨D,dopen⟩,hd,(fun _ h => (hD h).1),⟨hU.1,hU.2.trans hw⟩,
    (fun _ h => (hO (hU.2 h)).2),max 0 K,le_max_left _ _,?_⟩
  intro w h₁ h₂ R hR k i
  have dx : (⟨D,dopen⟩ : Domain M.dim) ≤ X k := fun _ h => (hD h).2 k
  have e := (est k w h₁ h₂ R hR i).restrict dx
  exact ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right
    ((hK (Set.mem_range_self k)).trans (le_max_right _ _))
    (lpNorm_nonneg.trans (hR (.inl k)).2))⟩

end NormalChart

def squareRoot (g : RiemannianMetric M) (G : StructureGroup r) (x : M)
    (v : FormAt x (Mat r) k) : ℝ := Real.sqrt (contractionAt g G v v)

lemma coordComparison {Y : Type} [TopologicalSpace Y] (x : Y)
    (F : Y → (Fin n → ℝ) → ℝ) (hc : Continuous (Function.uncurry F))
    (hs : ∀ y v (a : ℝ), 0 ≤ a → F y (a • v) = a * F y v)
    (hp : ∀ v, v ≠ 0 → 0 < F x v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ v, ‖v‖ ≤ C * F y v := by
  let S := Metric.sphere (0 : Fin n → ℝ) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have pos (v) (hv : v ∈ S) : 0 < F x v := by
    apply hp
    intro e
    simp [S,e] at hv
  have hf : Continuous (F x) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ,hd,hδ⟩ := hS.exists_forall_le' hf.continuousOn pos
  have H : ∀ᶠ y in 𝓝 x, ∀ v ∈ S, δ/2 < F y v := by
    apply hS.eventually_forall_of_forall_eventually
    intro v hv
    exact (hc.continuousAt (x := (x,v))).eventually
      (lt_mem_nhds ((half_lt_self hd).trans_le (hδ v hv)))
  refine ⟨(δ/2)⁻¹,by positivity,?_⟩
  filter_upwards [H] with y hy
  intro v
  by_cases hv : v = 0
  · have h0 := hs y v 0 le_rfl
    simp only [zero_smul,zero_mul] at h0
    rw [hv,h0,norm_zero,mul_zero]
  have h := hy (‖v‖⁻¹ • v) (by simp [S,norm_smul,hv])
  rw [hs _ _ _ (by positivity), inv_mul_eq_div] at h
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact le_of_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity)).mp h))

lemma root_scale (g : RiemannianMetric M) (G : StructureGroup r)
    (x : M) (v : FormAt x (Mat r) k) (a : ℝ) (ha : 0 ≤ a) :
    squareRoot g G x (a • v) = a * squareRoot g G x v := by
  have e : contractionAt g G (a • v) (a • v) = a^2 * contractionAt g G v v := by
    simp only [contractionAt,smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum,pow_two,mul_assoc,mul_left_comm,mul_comm]
  rw [squareRoot,e,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]
  rfl

def contractionLinear (g : RiemannianMetric M) (G : StructureGroup r) (x : M) (k : ℕ) :
    FormAt x (Mat r) k →ₗ[ℝ] FormAt x (Mat r) k →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (contractionAt g G)
    (by intros; simp only [contractionAt,add_apply,map_add,LinearMap.add_apply,
      mul_add,Finset.sum_add_distrib])
    (by intros; simp only [contractionAt,smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc])
    (by intros; simp only [contractionAt,add_apply,map_add,mul_add,Finset.sum_add_distrib])
    (by intros; simp only [contractionAt,smul_apply,map_smul,smul_eq_mul,
      Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc])

lemma SectionFrame.bound (L : SectionFrame R x) (g : RiemannianMetric M)
    (G : StructureGroup r)
    (cont : ∀ u v : R, Continuous (fun y => diagPair g G y u v))
    (pos : ∀ (u : R), read R x u ≠ 0 → 0 < diagPair g G x u u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ (u : R) (i : Fin L.N),
      ‖L.coeff y (read _ y u) i‖ ≤ C * squareRoot g G y (read _ y u) := by
  let combine : (Fin L.N → ℝ) → R := fun v => ∑ j, v j • L.col j
  let F := fun y v => squareRoot g G y (read _ y (combine v))
  have hc : Continuous (Function.uncurry F) := by
    have eq : Function.uncurry F = fun t : M × (Fin L.N → ℝ) => Real.sqrt
        (∑ i, ∑ j, t.2 i * (t.2 j * diagPair g G t.1 (L.col j) (L.col i))) := by
      funext t
      change Real.sqrt (contractionLinear g G t.1 k (read _ t.1 (combine t.2))
        (read _ t.1 (combine t.2))) = _
      simp only [combine,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      rfl
    rw [eq]
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply i).comp continuous_snd).mul
        (((continuous_apply j).comp continuous_snd).mul ((cont _ _).comp continuous_fst))).sqrt
  have hs (y v) (a : ℝ) (ha : 0 ≤ a) : F y (a • v) = a * F y v := by
    have e : combine (a • v) = a • combine v := by
      simp only [combine,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
    unfold F
    rw [e,map_smul,root_scale _ _ _ _ _ ha]
  have hp (v) (hv : v ≠ 0) : 0 < F x v := by
    apply Real.sqrt_pos.mpr
    apply pos (combine v)
    intro he
    apply hv
    funext i
    have h := congrArg (fun z => L.coeff x z i) he
    simpa [combine,map_sum,map_smul,Finset.sum_apply,L.valid.self_of_nhds.1] using h
  obtain ⟨C,hC,h⟩ := coordComparison x F hc hs hp
  refine ⟨C,hC,?_⟩
  filter_upwards [h,L.valid] with y hy hL
  intro u i
  have e : read R y (combine (L.coeff y (read R y u))) = read R y u := by
    simp only [combine,map_sum,map_smul]
    exact (hL.2.1 u).symm
  have h' := hy (L.coeff y (read R y u))
  unfold F at h'
  rw [e] at h'
  exact (norm_le_pi_norm _ i).trans h'


lemma sectionPositive (g : RiemannianMetric M) (o : Orientation M)
    {u : forms B k} (h : read _ x u ≠ 0) : 0 < diagPair g G x u u := by
  apply (allForms G g o k).contraction_pos (fiberValue u x)
  exact fun e => h (congrArg Subtype.val e)

def inputLength (w : DataSpace B g o dim) (y : M) : ℝ :=
  squareRoot g G y (read _ y w.1) + squareRoot g G y (read _ y w.2.1) +
    squareRoot g G y (read _ y w.2.2)

theorem Frames.input_bound (hc : Closed M) (L : Frames B g o dim x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ (w : DataSpace B g o dim) j,
      ‖L.coord w j y‖ ≤ C * inputLength w y := by
  obtain ⟨m⟩ := bundleModels hc B g o dim _ _ _ (sections_forms B 0)
    (sections_forms B 1) (sections_plus B g o dim)
  obtain ⟨C₀,c₀,h₀⟩ := L.zero.bound g G m.continuousU (fun u h => sectionPositive g o h)
  obtain ⟨C₁,c₁,h₁⟩ := L.one.bound g G m.continuousV (fun u h => sectionPositive g o h)
  obtain ⟨C₂,c₂,h₂⟩ := L.plus.bound g G m.continuousW
    (fun u h => sectionPositive g o (u := (⟨u.val,u.property.1⟩ : forms B 2)) h)
  refine ⟨C₁+C₀+C₂,by positivity,?_⟩
  filter_upwards [h₁,h₀,h₂] with y d₁ d₀ d₂
  intro w j
  have p₁ : 0 ≤ squareRoot g G y (read _ y w.1) := Real.sqrt_nonneg _
  have p₀ : 0 ≤ squareRoot g G y (read _ y w.2.1) := Real.sqrt_nonneg _
  have p₂ : 0 ≤ squareRoot g G y (read _ y w.2.2) := Real.sqrt_nonneg _
  unfold inputLength
  rcases j with j | j | j
  · exact (d₁ w.1 j).trans (mul_le_mul (by linarith) (by linarith) p₁ (by positivity))
  · exact (d₀ w.2.1 j).trans (mul_le_mul (by linarith) (by linarith) p₀ (by positivity))
  · exact (d₂ w.2.2 j).trans (mul_le_mul (by linarith) (by linarith) p₂ (by positivity))

end IndexGeometry.GEO12.ASD.Obstruction.Calculus

namespace IndexGeometry.GEO12.ASD
open private density localData rho_eq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDVolume
namespace Obstruction.Calculus
open Geometry Gauge MeasureTheory Filter P201Specs InteriorLp Sobolev.Scale
open scoped _root_.Manifold ContDiff Topology ENNReal CompactlySupported NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {M : Manifold} {x : M} {g : RiemannianMetric M}
local instance chartMeas (M : Manifold) : MeasurableSpace M := borel M
local instance chartBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

namespace NormalChart
variable (c : NormalChart g x)

def imageMeasure (μ : Measure M) : Measure (Space M.dim) :=
  ((μ.restrict (chartDomain x)).map (Sobolev.chart x)).map c.A

theorem comparison (μ : Measure M) [μ.Regular]
    (he : ∀ f : C_c(M, ℝ), (∫ p, f p ∂μ) = P202.VolumeData.integral (Transport.metric g) f) :
    ∃ N ∈ 𝓝 x, ∃ a b : ℝ≥0∞, a ≠ ⊤ ∧ b ≠ ⊤ ∧
      ∀ D : Set (Space M.dim), MeasurableSet D → D ⊆ c.Ω → Set.MapsTo c.ψ D N →
        volume.restrict D ≤ a • (c.imageMeasure μ).restrict D ∧
        (c.imageMeasure μ).restrict D ≤ b • volume.restrict D := by
  let d := density g
  let v := fun y => d.value y (chartBasis x y)
  have hv : ContinuousAt v x :=
    (d.smooth _ (isOpen_extChartAt_source x) _ (SymbolRules.chartFrame x)).continuousOn.continuousAt
      (extChartAt_source_mem_nhds x)
  have pos : 0 < v x := d.positive _ _
  let l := ENNReal.ofReal (v x / 2)
  let u := ENNReal.ofReal (v x + 1)
  have hl : l ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos pos)).ne'
  let N := {y | v x / 2 < v y ∧ v y < v x + 1}
  have hn : N ∈ 𝓝 x := hv (Ioo_mem_nhds (half_lt_self pos) (by linarith))
  let ν : Measure (Space M.dim) := volume.map c.A
  let α := Measure.addHaarScalarFactor volume ν
  let β := Measure.addHaarScalarFactor ν volume
  refine ⟨N,hn, (α : ℝ≥0∞) * l⁻¹, u * (β : ℝ≥0∞),
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr hl),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top, ?_⟩
  intro D hD sub stay
  have bounds (s : Set (Space M.dim)) (hs : MeasurableSet s) (sd : s ⊆ D) :
      l * ν s ≤ c.imageMeasure μ s ∧ c.imageMeasure μ s ≤ u * ν s := by
    let e := Sobolev.chart x
    have mt := c.A.continuous.measurable hs
    have st : c.A ⁻¹' s ⊆ e.target := by
      intro y hy
      simpa only [c.A.symm_apply_apply] using c.target (c.A y) (sub (sd hy))
    rw [show ν s = volume (c.A ⁻¹' s) from Measure.map_apply c.A.continuous.measurable hs, imageMeasure, Measure.map_apply c.A.continuous.measurable hs, (localData g μ he x).1,
      withDensity_apply _ mt, Measure.restrict_restrict mt, Set.inter_eq_left.mpr st,
      ← setLIntegral_const, ← setLIntegral_const]
    have aux (y : Geometry.Model M) (hy : y ∈ c.A ⁻¹' s) :
        l ≤ ENNReal.ofReal (Sobolev.rho d x (e.symm y)) ∧
        ENNReal.ofReal (Sobolev.rho d x (e.symm y)) ≤ u := by
      have mem : e.symm y ∈ N := by
        simpa [ψ,e] using stay (sd hy)
      rw [rho_eq d x _ (e.map_target (st hy))]
      exact ⟨ENNReal.ofReal_le_ofReal mem.1.le, ENNReal.ofReal_le_ofReal mem.2.le⟩
    exact ⟨setLIntegral_mono' mt fun y hy => (aux y hy).1,
      setLIntegral_mono' mt fun y hy => (aux y hy).2⟩
  constructor <;> apply Measure.le_iff.mpr <;> intro s hs <;>
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs]
  · have h := (bounds _ (hs.inter hD) Set.inter_subset_right).1
    calc
      _ = (α : ℝ≥0∞) * ν (s ∩ D) :=
        congrArg (fun m : Measure (Space M.dim) => m (s ∩ D))
          (Measure.isAddLeftInvariant_eq_smul volume ν)
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_right
        simpa [← mul_assoc, ENNReal.inv_mul_cancel hl (show l ≠ ⊤ from ENNReal.ofReal_ne_top)]
          using mul_le_mul_right h l⁻¹
  · apply (bounds _ (hs.inter hD) Set.inter_subset_right).2.trans
    rw [mul_assoc]
    exact le_of_eq (congrArg (fun m : Measure (Space M.dim) => u * m (s ∩ D))
      (Measure.isAddLeftInvariant_eq_smul ν volume))

def patchMeasure (μ : Measure M) (D : Set (Space M.dim)) :=
  (μ.restrict (chartDomain x)).restrict ((c.A ∘ Sobolev.chart x) ⁻¹' D)

lemma patch_le (μ : Measure M) (D : Set (Space M.dim)) :
    c.patchMeasure μ D ≤ μ :=
  Measure.restrict_le_self.trans Measure.restrict_le_self

lemma patch_open (μ : Measure M) (D : Domain M.dim) (hD : c.Φ x ∈ D) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ μ.restrict O ≤ c.patchMeasure μ D := by
  have ht : ContinuousAt (c.A ∘ Sobolev.chart x) x :=
    c.A.continuous.continuousAt.comp
      ((continuousOn_extChartAt x).continuousAt (extChartAt_source_mem_nhds x))
  rw [c.atCenter] at hD
  obtain ⟨O,sub,op,inside⟩ := mem_nhds_iff.mp (inter_mem (show chartDomain x ∈ 𝓝 x from extChartAt_source_mem_nhds x)
    (ht (D.isOpen.mem_nhds hD)))
  refine ⟨O,op,inside,?_⟩
  calc
    μ.restrict O = (μ.restrict (chartDomain x)).restrict O := by
      rw [Measure.restrict_restrict op.measurableSet, Set.inter_eq_left.mpr
        (show O ⊆ chartDomain x from fun _ h => (sub h).1)]
    _ ≤ _ := Measure.restrict_mono (fun _ h => (sub h).2) le_rfl

theorem pull_norm (hc : Closed M) (μ : Measure M) (D : Domain M.dim) (sub : D ≤ c.Ω)
    (f : M → ℝ) (hf : Continuous f) (q : ℝ≥0∞) :
    eLpNorm (f ∘ c.ψ) q ((c.imageMeasure μ).restrict D) =
      eLpNorm f q (c.patchMeasure μ D) := by
  let F := c.A ∘ Sobolev.chart x
  have hm : AEMeasurable F (μ.restrict (chartDomain x)) :=
    c.A.continuous.measurable.comp_aemeasurable
      ((continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet)
  have he : (c.imageMeasure μ).restrict D = (c.patchMeasure μ D).map F := by
    rw [imageMeasure, AEMeasurable.map_map_of_aemeasurable
      c.A.continuous.measurable.aemeasurable
      ((continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet)]
    exact Measure.restrict_map_of_aemeasurable hm D.isOpen.measurableSet
  have hg : AEStronglyMeasurable (f ∘ c.ψ) ((c.imageMeasure μ).restrict D) :=
    (hf.comp_continuousOn ((c.inverse_smooth hc).continuousOn.mono sub)).aestronglyMeasurable
      D.isOpen.measurableSet
  rw [he] at hg ⊢
  rw [eLpNorm_map_measure hg (hm.mono_measure Measure.restrict_le_self)]
  apply eLpNorm_congr_ae
  filter_upwards [ae_mono (show c.patchMeasure μ D ≤ μ.restrict (chartDomain x) from
    Measure.restrict_le_self) (ae_restrict_mem (isOpen_extChartAt_source x).measurableSet)] with y hy
  simp only [ψ, F, Function.comp_apply, c.A.symm_apply_apply, Sobolev.chart,
    (extChartAt M.model x).left_inv hy]

lemma changeMeasure {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y} {a q : ℝ≥0∞}
    {f : Y → ℝ} (ha : a ≠ ⊤) (le : ν ≤ a • μ) (hf : MemLp f q μ) :
    MemLp f q ν ∧ lpNorm f q ν ≤ (a ^ (1/q).toReal).toReal * lpNorm f q μ := by
  refine ⟨hf.of_measure_le_smul ha le,?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [ha]) hf.eLpNorm_ne_top)
    (eLpNorm_le_of_measure_le_smul le)

lemma norm_mono {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y} {q : ℝ≥0∞}
    {f : Y → ℝ} (le : ν ≤ μ) (hf : MemLp f q μ) :
    lpNorm f q ν ≤ lpNorm f q μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f le)


lemma dominated {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {q : ℝ≥0∞}
    {f h : Y → ℝ} {C : ℝ} (hC : 0 ≤ C) (hh : MemLp h q μ)
    (hf : AEStronglyMeasurable f μ) (le : ∀ᵐ y ∂μ, ‖f y‖ ≤ C * ‖h y‖) :
    MemLp f q μ ∧ lpNorm f q μ ≤ C * lpNorm h q μ := by
  refine ⟨hh.of_le_mul hf le,?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf le q)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eLpNorm, toReal_eLpNorm] at h

theorem input_transfer (hc : Closed M) (μ : Measure M) (D : Domain M.dim) (sub : D ≤ c.Ω)
    {a q : ℝ≥0∞} (ha : a ≠ ⊤) (le : volume.restrict D ≤ a • (c.imageMeasure μ).restrict D)
    (f : M → ℝ) (hf : Continuous f) (mem : MemLp f q μ) :
    MemLp (f ∘ c.ψ) q (volume.restrict D) ∧
    lpNorm (f ∘ c.ψ) q (volume.restrict D) ≤ (a ^ (1/q).toReal).toReal * lpNorm f q μ := by
  have h : MemLp (f ∘ c.ψ) q ((c.imageMeasure μ).restrict D) := by
    rw [memLp_iff, c.pull_norm hc μ D sub f hf q]
    exact (mem.mono_measure (c.patch_le μ D)).eLpNorm_ne_top.lt_top
  obtain ⟨hm,hn⟩ := changeMeasure ha le h
  rw [← toReal_eLpNorm (f := f ∘ c.ψ) (μ := (c.imageMeasure μ).restrict D),
    c.pull_norm hc μ D sub f hf q, toReal_eLpNorm] at hn
  exact ⟨hm,hn.trans (mul_le_mul_of_nonneg_left (norm_mono (c.patch_le μ D) mem)
    ENNReal.toReal_nonneg)⟩

theorem output_transfer (hc : Closed M) (μ : Measure M) (D : Domain M.dim) (sub : D ≤ c.Ω)
    (inside : c.Φ x ∈ D) {b q : ℝ≥0∞} (hb : b ≠ ⊤)
    (le : (c.imageMeasure μ).restrict D ≤ b • volume.restrict D) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∀ f : M → ℝ, Continuous f → MemLp f q μ →
      MemLp (f ∘ c.ψ) q (volume.restrict D) →
      lpNorm f q (μ.restrict O) ≤
        (b ^ (1/q).toReal).toReal * lpNorm (f ∘ c.ψ) q (volume.restrict D) := by
  obtain ⟨O,op,ho,lo⟩ := c.patch_open μ D inside
  refine ⟨O,op,ho,?_⟩
  intro f hf mem h
  apply (norm_mono lo (mem.mono_measure (c.patch_le μ D))).trans
  rw [← toReal_eLpNorm, ← c.pull_norm hc μ D sub f hf q, toReal_eLpNorm]
  exact (changeMeasure hb le h).2

end NormalChart

open C601 BundleConstruction
variable {r k : ℕ} {G : StructureGroup r} {B : Principal M G}
  {o : Orientation M} {dim : M.dim = 4}

lemma powerNorm (hc : Closed M) (μ : Measure M)
    (he : ∀ f : C_c(M, ℝ), (∫ p, f p ∂μ) = P202.VolumeData.integral (Transport.metric g) f)
    (P : ChartPartition M) {p : ℝ} (hp : 2 < p) (v : M → ℝ)
    (cont : Continuous v) (pos : ∀ y, 0 ≤ v y) :
    lpNorm (fun y => Real.sqrt (v y)) (ENNReal.ofReal p) μ =
      (Gauge.integral g P fun y => (v y) ^ (p/2)) ^ p⁻¹ := by
  let := hc.1
  have hp' : 0 < p := by linarith
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp').ne'
    ENNReal.ofReal_ne_top cont.sqrt.aestronglyMeasurable, ENNReal.toReal_ofReal hp'.le]
  let u : C_c(M, ℝ) := ⟨⟨fun y => v y ^ (p/2),
    cont.rpow_const (fun _ => Or.inr (by positivity))⟩, HasCompactSupport.of_compactSpace _⟩
  have eq : (∫ y, (v y) ^ (p/2) ∂μ) = Gauge.integral g P (fun y => v y ^ (p/2)) :=
    (he u).trans (Support.Integration.volumeComparison M g (Transport.metric g)
      (Transport.pairing_eq g) P u)
  rw [← eq]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (pos y)]
  ring_nf

def dataNorm (P : ChartPartition M) (p : ℝ) (w : DataSpace B g o dim) :=
  lp g P p G w.1.val + lp g P p G w.2.1.val + lp g P p G w.2.2.val

lemma input_norm (hc : Closed M) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (he : ∀ f : C_c(M, ℝ), (∫ p, f p ∂μ) = P202.VolumeData.integral (Transport.metric g) f)
    (P : ChartPartition M) {p : ℝ} (hp : 2 < p) (w : DataSpace B g o dim) :
    Continuous (inputLength w) ∧ MemLp (inputLength w) (ENNReal.ofReal p) μ ∧
      lpNorm (inputLength w) (ENNReal.ofReal p) μ ≤ dataNorm P p w := by
  let := hc.1
  obtain ⟨m⟩ := bundleModels hc B g o dim _ _ _ (sections_forms B 0)
    (sections_forms B 1) (sections_plus B g o dim)
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  have pos {j : ℕ} (u : forms B j) (y : M) : 0 ≤ diagPair g G y u u := by
    by_cases h : read _ y u = 0
    · change 0 ≤ contractionLinear g G y j (read _ y u) (read _ y u)
      rw [h,map_zero]
    · exact (sectionPositive g o h).le
  have e₁ := powerNorm hc μ he P hp _ (m.continuousV w.1 w.1) (pos w.1)
  have e₀ := powerNorm hc μ he P hp _ (m.continuousU w.2.1 w.2.1) (pos w.2.1)
  have e₂ := powerNorm hc μ he P hp _ (m.continuousW w.2.2 w.2.2)
    (pos (⟨w.2.2.val,w.2.2.property.1⟩ : forms B 2))
  let f := fun y => Real.sqrt (diagPair g G y w.1 w.1)
  let h := fun y => Real.sqrt (diagPair g G y w.2.1 w.2.1)
  let z := fun y => Real.sqrt (diagPair g G y w.2.2 w.2.2)
  have cf : Continuous f := (m.continuousV _ _).sqrt
  have ch : Continuous h := (m.continuousU _ _).sqrt
  have cz : Continuous z := (m.continuousW _ _).sqrt
  have ct : Continuous (f+h+z) := (cf.add ch).add cz
  have mem {v : M → ℝ} (hv : Continuous v) : MemLp v q μ :=
    hv.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨ct,mem ct,?_⟩
  calc
    lpNorm (f+h+z) q μ ≤ lpNorm (f+h) q μ + lpNorm z q μ := lpNorm_add_le (mem (cf.add ch)) hq
    _ ≤ lpNorm f q μ + lpNorm h q μ + lpNorm z q μ := add_le_add (lpNorm_add_le (mem cf) hq) le_rfl
    _ = dataNorm P p w := congrArg₂ (· + ·) (congrArg₂ (· + ·) e₁ e₀) e₂


open P201Specs.Elliptic.LocalW2p
variable {A : Loc M r 1}

namespace Frames
variable (L : Frames B g o dim x) (c : NormalChart g x)

abbrev JetIndex := Fin L.one.N ⊕ (Fin L.one.N × Fin M.dim)

def jet (w : DataSpace B g o dim) : L.JetIndex → Space M.dim → ℝ
  | .inl k => L.coord w (.inl k) ∘ c.ψ
  | .inr (k,i) => fun t => fderiv ℝ (L.coord w (.inl k) ∘ c.ψ) t (coordinate M.dim i)

def jetSize (w : DataSpace B g o dim) : Space M.dim → ℝ :=
  ∑ j, fun t => ‖L.jet c w j t‖

theorem jet_bound (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (μ : Measure M) [μ.Regular] [IsFiniteMeasureOnCompacts μ]
    (he : ∀ f : C_c(M, ℝ), (∫ p, f p ∂μ) = P202.VolumeData.integral (Transport.metric g) f)
    (P : ChartPartition M) {p : ℝ} (hp : 2 < p) (N : Set M) (hN : N ∈ 𝓝 x) :
    let q := ENNReal.ofReal p
    ∃ X : Domain M.dim, c.Φ x ∈ X ∧ X ≤ c.Ω ∧ Set.MapsTo c.ψ X N ∧
      ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ (c.imageMeasure μ).restrict X ≤ b • volume.restrict X ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : DataSpace B g o dim,
      grad asd.1 (w.2.1 - codiff g asd.1 w.1) = 0 →
      plusAdjoint g o dim asd.1 (w.2.2 - dPlus g o dim asd.1 w.1) = 0 →
        LpBound X q (C * dataNorm P p w) (L.jetSize c w) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  obtain ⟨W,hW,a,b,ha,hb,compare⟩ := c.comparison μ he
  obtain ⟨K,hK,h⟩ := L.input_bound hc
  obtain ⟨O,sub,op,inside⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hN hW) (h.and L.valid))
  obtain ⟨U,X,hX,xu,hu,stay,E,hE,est⟩ := c.estimate hc asd L p hp O
    (op.mem_nhds inside)
  have uo : U ≤ c.Ω := fun _ ht => hu.2 (subset_closure ht)
  have ho (t) (ht : t ∈ U) := sub (stay t (subset_closure ht))
  have lower := (compare U U.isOpen.measurableSet uo (fun t ht => (ho t ht).1.2)).1
  have upper := (compare X X.isOpen.measurableSet (xu.trans uo)
    (fun t ht => (ho t (xu ht)).1.2)).2
  let J := (a ^ (1/q).toReal).toReal
  let H := (1+E)*(K*J)
  have hj : 0 ≤ J := ENNReal.toReal_nonneg
  refine ⟨X,hX,xu.trans uo,(fun t ht => (ho t (xu ht)).1.1),b,hb,upper,
    Fintype.card L.JetIndex * H,by unfold H; positivity,?_⟩
  intro w h₁ h₂
  obtain ⟨ct,mem,bd⟩ := input_norm hc μ he P hp w
  obtain ⟨hm,hn⟩ := c.input_transfer hc μ U uo ha lower _ ct mem
  let R := K * J * dataNorm P p w
  have nr : 0 ≤ dataNorm P p w := lpNorm_nonneg.trans bd
  have hr : 0 ≤ R := by unfold R; positivity
  have input (j : L.Idx) : LpBound U q R (L.coord w j ∘ c.ψ) := by
    have cont : ContinuousOn (L.coord w j ∘ c.ψ) U := by
      intro t ht
      exact ((ho t ht).2.2.2.1 w j).continuousAt.comp_continuousWithinAt
        ((c.inverse_smooth hc).continuousOn.mono uo t ht)
    have le : ∀ᵐ t ∂volume.restrict (U : Set (Space M.dim)),
        ‖(L.coord w j ∘ c.ψ) t‖ ≤ K * ‖(inputLength w ∘ c.ψ) t‖ := by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with t ht
      exact ((ho t ht).2.1 w j).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK)
    obtain ⟨m,n⟩ := NormalChart.dominated hK hm
      (cont.aestronglyMeasurable U.isOpen.measurableSet) le
    refine ⟨m,n.trans ?_⟩
    unfold R
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left bd hj)) hK
  have each (j : L.JetIndex) : LpBound X q (H * dataNorm P p w) (L.jet c w j) := by
    rw [show H * dataNorm P p w = R + E * R by unfold R H; ring]
    rcases j with k | ⟨k,i⟩
    · have d := (input (.inl k)).restrict xu
      exact ⟨d.1,d.2.trans (le_add_of_nonneg_right (mul_nonneg hE hr))⟩
    · have d := est w h₁ h₂ R input k i
      exact ⟨d.1,d.2.trans (le_add_of_nonneg_left hr)⟩
  unfold jetSize
  refine ⟨memLp_finsetSum' _ (fun j _ => (each j).1.norm),?_⟩
  apply (lpNorm_sum_le (fun j _ => (each j).1.norm) hq).trans
  rw [mul_assoc, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  rw [lpNorm_norm (each j).1.aestronglyMeasurable]
  exact (each j).2
end Frames


/-- A local pointwise estimate for a first-order quantity suffices to control its
integral on the compact manifold. -/
theorem global_bound (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (v : forms B 1 → M → ℝ) (ct : ∀ b, Continuous (v b)) (pos : ∀ b y, 0 ≤ v b y)
    (localBound : ∀ (x : M) (L : Frames B g o dim x) (c : NormalChart g x),
      ∃ N ∈ 𝓝 x, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ (c.Ω : Set (Space M.dim)), c.ψ t ∈ N →
        ∀ w : DataSpace B g o dim, Real.sqrt (v w.1 (c.ψ t)) ≤ K * L.jetSize c w t)
    (P : ChartPartition M) {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : DataSpace B g o dim,
      grad asd.1 (w.2.1 - codiff g asd.1 w.1) = 0 →
      plusAdjoint g o dim asd.1 (w.2.2 - dPlus g o dim asd.1 w.1) = 0 →
      (Gauge.integral g P fun y => v w.1 y ^ (p/2)) ^ p⁻¹ ≤ C * dataNorm P p w := by
  let := hc.1
  obtain ⟨μ, hr, hfin, he, _⟩ :=
    P202.Geometry.RiemannianVolume.measure_chart_exists (Transport.metric g)
  let : μ.Regular := hr
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  let Z := {w : DataSpace B g o dim //
    grad asd.1 (w.2.1 - codiff g asd.1 w.1) = 0 ∧
    plusAdjoint g o dim asd.1 (w.2.2 - dPlus g o dim asd.1 w.1) = 0}
  let F := fun z : Z => fun y => Real.sqrt (v z.val.1 y)
  let R := fun z : Z => dataNorm P p z.val
  have cont (z : Z) : Continuous (F z) := (ct _).sqrt
  have mem (z : Z) : MemLp (F z) q μ :=
    (cont z).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  suffices ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Z, lpNorm (F z) q μ ≤ C * R z by
    obtain ⟨C,hC,est⟩ := this
    refine ⟨C,hC,?_⟩
    intro w h₁ h₂
    rw [← powerNorm hc μ he P hp _ (ct w.1) (pos w.1)]
    exact est ⟨w,h₁,h₂⟩
  apply Local.compactBound μ hq F R (fun _ _ => Real.sqrt_nonneg _) mem
  intro x
  obtain ⟨c⟩ := normalChart hc g x
  let L := frames B g o dim x
  obtain ⟨N,hN,K,hK,bd⟩ := localBound x L c
  obtain ⟨X,hX,sub,stay,b,hb,le,C,hC,est⟩ := L.jet_bound c hc asd μ he P hp N hN
  obtain ⟨O,op,inside,transfer⟩ := c.output_transfer hc μ X sub hX (q := q) hb le
  refine ⟨O,op,inside,(b ^ (1/q).toReal).toReal * (K*C),by positivity,?_⟩
  intro z
  have jet := est z.val z.property.1 z.property.2
  have sm : AEStronglyMeasurable (F z ∘ c.ψ) (volume.restrict (X : Set (Space M.dim))) :=
    ((cont z).comp_continuousOn ((c.inverse_smooth hc).continuousOn.mono sub)).aestronglyMeasurable
      X.isOpen.measurableSet
  have cmp : ∀ᵐ t ∂volume.restrict (X : Set (Space M.dim)),
      ‖(F z ∘ c.ψ) t‖ ≤ K * ‖L.jetSize c z.val t‖ := by
    filter_upwards [ae_restrict_mem X.isOpen.measurableSet] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ (F z ∘ c.ψ) t from Real.sqrt_nonneg _)]
    exact (bd t (sub ht) (stay ht) z.val).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hK)
  obtain ⟨hm,hn⟩ := NormalChart.dominated hK jet.1 sm cmp
  apply (transfer (F z) (cont z) (mem z) hm).trans
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left jet.2 hK))
    ENNReal.toReal_nonneg


namespace TensorEstimate
open Support.HodgeSquare
open scoped Matrix Matrix.Norms.Elementwise
variable {a : M} (g : RiemannianMetric M)

/-- The first argument of this tensor is the differentiation direction. -/
def nablaForm (A : Loc M r 1) (b : forms B 1) (x : M) :
    Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] Mat r :=
  let t := covOneTensor g (A x) (B.opened x) (b.property.1.1 x).1 (B.covers x)
  (LinearMap.flip {
    toFun := fun v => (t v).toLinearMap
    map_add' := by intro v w; ext; simp
    map_smul' := by intro c v; ext; simp })

lemma nabla_eval (A : Loc M r 1) (b : forms B 1) {X Y : TangentField M}
    (hx : DF x X) (hy : DF x Y) :
    nablaForm g A b x (X x) (Y x) = covOne g (A x) (b.val x) x Y X :=
  by
  change covOneTensor g (A x) (B.opened x) (b.property.1.1 x).1 (B.covers x) (Y x) (X x) = _
  exact covOne_apply g (A x) (B.opened x) (b.property.1.1 x).1 (B.covers x) hy hx

lemma nabla_ext (A : Loc M r 1) (b : forms B 1) (v w : Tangent M x) :
    nablaForm g A b x v w = covOne g (A x) (b.val x) x (extend x w) (extend x v) := by
  simpa only [ext_self] using nabla_eval g A b (extDF v) (extDF w)

lemma nabla_mem (hA : PrincipalConnection B A) (b : forms B 1) (v w : Tangent M x) :
    nablaForm g A b x v w ∈ G.lie := by
  rw [nabla_ext,covOne]
  refine G.lie.sub_mem (covMat_mem hA (B.covers x)
    (evS (B.opened x) (b.property.1.1 x).1 (B.covers x) (extVF w)) ?_ _)
    ((b.property.1.1 x).2 x (B.covers x) _)
  filter_upwards [(B.opened x).mem_nhds (B.covers x)] with y hy
  exact (b.property.1.1 x).2 y hy _

def nablaEntry (A : Loc M r 1) (B : Principal M G) (v w : Tangent M x) :
    forms B 1 →ₗ[ℝ] Mat r where
  toFun b := nablaForm g A b x v w
  map_add' b c := by
    simp only [nabla_ext,covOne]
    rw [show ev ((b+c).val x) (extend x w) =
      ev (b.val x) (extend x w) + ev (c.val x) (extend x w) from rfl,
      covMat_add (A x) (evS (B.opened x) (b.property.1.1 x).1 (B.covers x) (extVF w))
        (evS (B.opened x) (c.property.1.1 x).1 (B.covers x) (extVF w)),
      show ∀ p, L ((b+c).val x) x p = L (b.val x) x p + L (c.val x) x p from fun _ => rfl]
    abel
  map_smul' t b := by
    simp only [nabla_ext,covOne]
    rw [show ev ((t • b).val x) (extend x w) = t • ev (b.val x) (extend x w) from rfl,
      covMat_smul (A x) (evS (B.opened x) (b.property.1.1 x).1 (B.covers x) (extVF w)),
      RingHom.id_apply,smul_sub]
    rfl

def derivativePair (A : Loc M r 1) (x : M) (b c : forms B 1) :=
  traceMetric g x fun v w => traceMetric g x fun u t =>
    G.inner (nablaForm g A b x v u) (nablaForm g A c x w t)

lemma derivativePair_on (A : Loc M r 1) (b c : forms B 1)
    {e : Frame M x} (he : orthonormal g x e) :
    derivativePair g A x b c = ∑ j, ∑ i,
      G.inner (nablaForm g A b x (e i) (e j)) (nablaForm g A c x (e i) (e j)) := by
  have h (v w : Tangent M x) := trace_pair_on G he (nablaForm g A b x v) (nablaForm g A c x w)
  have k (j : Fin M.dim) := trace_pair_on G he
    ((nablaForm g A b x).flip (e j)) ((nablaForm g A c x).flip (e j))
  unfold derivativePair
  simp_rw [h]
  conv_rhs =>
    arg 2
    ext j
    rw [← show traceMetric g x (fun v w =>
      G.inner (nablaForm g A b x v (e j)) (nablaForm g A c x w (e j))) =
        ∑ i, G.inner (nablaForm g A b x (e i) (e j)) (nablaForm g A c x (e i) (e j)) from k j]
  simp only [traceMetric,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

lemma nabla_local (hA : PrincipalConnection B A) (b : forms B 1)
    (ha : x ∈ B.patch a) {X Y : TangentField M} (hX : VF x X)
    (hY : ∀ᶠ y in 𝓝 x, VF y Y) :
    nablaForm g A b x (X x) (Y x) =
      (B.t a x x)ᴴ * covOne g (A a) (b.val a) x Y X * B.t a x x := by
  have h := covMat_change hA (show x ∈ B.patch a ∩ B.patch x from ⟨ha,B.covers x⟩)
    (evS (B.opened a) (b.property.1.1 a).1 ha hY)
    (evS (B.opened x) (b.property.1.1 x).1 (B.covers x) hY)
    (by
      filter_upwards [((B.opened a).inter (B.opened x)).mem_nhds ⟨ha,B.covers x⟩] with z hz
      exact b.property.1.2 a x z hz _) X
  rw [nabla_eval g A b (hX.mdifferentiableAt (by simp))
    (hY.self_of_nhds.mdifferentiableAt (by simp)),covOne,covOne,h,mul_sub,sub_mul]
  congr 1
  exact b.property.1.2 a x x ⟨ha,B.covers x⟩ _

lemma cov_mem (hA : PrincipalConnection B A) (b : forms B 1)
    (ha : x ∈ B.patch a) (X : TangentField M) {Y : TangentField M}
    (hY : ∀ᶠ y in 𝓝 x, VF y Y) : covOne g (A a) (b.val a) x Y X ∈ G.lie := by
  unfold covOne
  refine G.lie.sub_mem (covMat_mem hA ha (evS (B.opened a) (b.property.1.1 a).1 ha hY) ?_ X)
    ((b.property.1.1 a).2 x ha _)
  filter_upwards [(B.opened a).mem_nhds ha] with y hy
  exact (b.property.1.1 a).2 y hy _

lemma derivativePair_cont (hA : PrincipalConnection B A) (b c : forms B 1) :
    Continuous (fun x => derivativePair g A x b c) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨U,ho,ha,e,he,onb⟩ := Support.HodgeAdjoint.localFrameON g a
  let O := U ∩ B.patch a
  have op : IsOpen O := ho.inter (B.opened a)
  have mem : a ∈ O := ⟨ha,B.covers a⟩
  let X (i : Fin M.dim) : TangentField M := fun y => e y i
  have hv (i) : VectorFieldOn M O (X i) := (he i).mono Set.inter_subset_left
  let f (u : forms B 1) (i j : Fin M.dim) (y : M) :=
    covOne g (A a) (u.val a) y (X j) (X i)
  have smooth (u i j) : S a (f u i j) := fun l m =>
    (covOne_smooth g hA a u op Set.inter_subset_right (hv j) (hv i) l m).contMDiffAt
      (op.mem_nhds mem)
  have aux : ContinuousAt (fun y => ∑ j, ∑ i, G.inner (f b i j y) (f c i j y)) a :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ =>
      (pairing_smooth G (smooth b i j) (smooth c i j)).continuousAt
  apply aux.congr
  filter_upwards [op.mem_nhds mem] with y hy
  rw [derivativePair_on g A b c (onb y hy.1)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have di := (vf_near op hy (hv i)).self_of_nhds
  have dj := vf_near op hy (hv j)
  change _ = G.inner (nablaForm g A b y (X i y) (X j y)) (nablaForm g A c y (X i y) (X j y))
  rw [nabla_local g hA b hy.2 di dj,nabla_local g hA c hy.2 di dj]
  exact (G.invariant _ (B.group a y y ⟨hy.2,B.covers y⟩)
    _ (cov_mem g hA b hy.2 (X i) dj) _ (cov_mem g hA c hy.2 (X i) dj)).symm
lemma derivativePair_formula (A : Loc M r 1) (b : forms B 1) (x : M) :
    derivativePair g A x b b =
      let e := basis x
      let H := (gram g x e)⁻¹
      let c := fun i j =>
        let a := part (A x) x (e i)
        let u := part (b.val x) x (e j)
        diff (fun y => part (b.val x) y (extend x (e j) y)) x (e i) + a*u - u*a -
          part (b.val x) x (leviCivita g (extend x (e j)) x (e i))
      ∑ i, ∑ j, ∑ l, ∑ m, H i l * H j m * G.inner (c i j) (c l m) := by
  simp only [derivativePair,traceMetric,Finset.mul_sum,← mul_assoc,nabla_ext,
    covOne,covMat,dir,ev,nabla,ext_self,← add_sub_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  rfl

lemma nonneg (hA : PrincipalConnection B A) (b : forms B 1) (x : M) :
    0 ≤ derivativePair g A x b b := by
  obtain ⟨e,he⟩ := existsON g x
  rw [derivativePair_on g A b b he]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    inner_nonneg (G := G) (nabla_mem g hA b _ _)

lemma product (A : Loc M r 1) (f : Scalar M) (b : forms B 1) (v w : Tangent M x) :
    nablaEntry g A B v w (mul (st B 1) f b) =
      f.val x • nablaEntry g A B v w b +
        covector f x v • part (b.val x) x w := by
  let φ := (center f x).val
  have h : Test (covector f x) φ := center_test f x
  have eq (X : TangentField M) : ev (fun y => φ y • b.val x y) X = φ • ev (b.val x) X := rfl
  have van (u : Tangent M x) : part (fun y => φ y • b.val x y) x u = 0 := by
    change φ x • part (b.val x) x u = 0
    rw [show φ x = 0 from h.2.1,zero_smul]
  have e : nablaEntry g A B v w (mul (st B 1) (center f x) b) =
      covector f x v • part (b.val x) x w := by
    change nablaForm g A (mul (st B 1) (center f x) b) x v w = _
    rw [nabla_ext,covOne,covMat]
    simp only [show (mul (st B 1) (center f x) b).val x = (fun y => φ y • b.val x y) from rfl,
      eq,van,show ∀ u, L (fun y => φ y • b.val x y) x u = 0 from van,dir_test h (evS (B.opened x) (b.property.1.1 x).1 (B.covers x) (extVF w)),
      ext_self,mul_zero,zero_mul,sub_zero,add_zero,ev]
  have he : mul (st B 1) (center f x) b = mul (st B 1) f b - f.val x • b := by
    apply Subtype.ext
    funext a y
    exact sub_smul (f.val y) (f.val x) (b.val a y)
  rw [he,map_sub,map_smul] at e
  rw [← e]
  abel

lemma locality (A : Loc M r 1) (b d : forms B 1) (v w : Tangent M x)
    (h : ∀ᶠ y in 𝓝 x, read _ y b = read _ y d) :
    nablaEntry g A B v w b = nablaEntry g A B v w d := by
  obtain ⟨ψ,_,hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp h
  let f : Scalar M := ⟨ψ, ψ.contMDiff.contMDiffOn⟩
  have hx : f.val x = 1 := ψ.eventuallyEq_one.self_of_nhds
  have e : mul (st B 1) f b = mul (st B 1) f d := by
    apply extForm
    intro y
    rw [read_mul,read_mul]
    by_cases hy : y ∈ tsupport ψ
    · rw [hψ hy]
    · rw [show f.val y = 0 from image_eq_zero_of_notMem_tsupport hy,zero_smul,zero_smul]
  have k := congrArg (nablaEntry g A B v w) e
  have hpart : part (b.val x) x w = part (d.val x) x w := by
    change read _ x b (fun _ => w) = read _ x d (fun _ => w)
    rw [h.self_of_nhds]
  rw [product,product,hpart,hx,one_smul,one_smul,add_left_inj] at k
  exact k
end TensorEstimate


namespace TensorEstimate
open Support.HodgeSquare
variable (g : RiemannianMetric M) (A : Loc M r 1)

def jetPair (g : RiemannianMetric M) (A : Loc M r 1) (B : Principal M G) (x : M) :
    forms B 1 →ₗ[ℝ] forms B 1 →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (derivativePair (B := B) g A x) ?_ ?_ ?_ ?_
  all_goals
    intros
    obtain ⟨e,he⟩ := existsON g x
    simp only [derivativePair_on g A _ _ he, show ∀ b : forms B 1, ∀ v w : Tangent M x,
      nablaForm g A b x v w = nablaEntry g A B v w b from fun _ _ _ => rfl,
      map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      Finset.sum_add_distrib,Finset.smul_sum]

variable {g A}
variable (L : Frames B g o dim x) (c : NormalChart g x)

def columnAt (y : M) : L.JetIndex → forms B 1
  | .inl k => L.one.col k
  | .inr (k,i) => mul (st B 1) (coords c.smooth i) (L.one.col k) -
      (c.Φ y i) • L.one.col k

lemma gramContinuous (hA : PrincipalConnection B A) (j k : L.JetIndex) :
    Continuous (fun y => jetPair g A B y (columnAt L c y j) (columnAt L c y k)) := by
  have ct (b d : forms B 1) : Continuous (fun y => jetPair g A B y b d) :=
    derivativePair_cont g hA b d
  have ev (i : Fin M.dim) : Continuous (fun y => c.Φ y i) :=
    (EuclideanSpace.proj i : Space M.dim →L[ℝ] ℝ).continuous.comp c.smooth.continuous
  have row (b : forms B 1) : Continuous (fun y => jetPair g A B y b (columnAt L c y k)) := by
    rcases k with k | ⟨k,i⟩
    · exact ct b _
    · simp only [columnAt,map_sub,map_smul,smul_eq_mul]
      exact (ct _ _).sub ((ev i).mul (ct _ _))
  rcases j with j | ⟨j,i⟩
  · exact row _
  · simp only [columnAt,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    exact (row _).sub ((ev i).mul (row _))

lemma quadratic {ι : Type} [Fintype ι] (a : ι → ℝ) (H : ι → ι → ℝ)
    {K : ℝ} (hk : 0 ≤ K) (bound : ∀ i j, |H i j| ≤ K) :
    Real.sqrt (∑ i, ∑ j, a i * (a j * H i j)) ≤ Real.sqrt K * ∑ i, ‖a i‖ := by
  have hn : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [← Real.sqrt_sq hn, ← Real.sqrt_mul hk]
  apply Real.sqrt_le_sqrt
  rw [sq,← mul_assoc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ |a i * (a j * H i j)| := le_abs_self _
    _ = |H i j| * ‖a j‖ * ‖a i‖ := by rw [abs_mul,abs_mul,Real.norm_eq_abs,Real.norm_eq_abs]; ring
    _ ≤ _ := by gcongr; exact bound i j

lemma entryColumn (A : Loc M r 1) (y : M) (v w : Tangent M y) (k : Fin L.one.N)
    (i : Fin M.dim) :
    nablaEntry g A B v w (columnAt L c y (.inr (k,i))) =
      covector (coords c.smooth i) y v • part ((L.one.col k).val y) y w := by
  simp only [columnAt,map_sub,map_smul,product]
  rw [show (coords c.smooth i).val y = c.Φ y i from rfl]
  abel

lemma entryExpansion (A : Loc M r 1) (u : DataSpace B g o dim) (t : Space M.dim)
    (ht : t ∈ c.Ω) (v w : Tangent M (c.ψ t))
    (F : Fin L.one.N → Space M.dim → ℝ) (s : ∀ j, ContDiff ℝ ∞ (F j))
    (eq : ∀ j, F j =ᶠ[𝓝 t] L.coord u (.inl j) ∘ c.ψ)
    (rep : ∀ᶠ y in 𝓝 (c.ψ t), read _ y u.1 =
      ∑ j, F j (c.Φ y) • read _ y (L.one.col j)) :
    nablaEntry g A B v w u.1 = ∑ j, L.jet c u j t •
      nablaEntry g A B v w (columnAt L c (c.ψ t) j) := by
  rw [locality g A u.1 (∑ j, mul (st B 1) (pull c.smooth (s j)) (L.one.col j)) v w
    (by simp only [map_sum,read_mul]; exact rep), map_sum, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [product, pull_expansion c.smooth (s k) (c.ψ t), LinearMap.sum_apply, Finset.sum_smul]
  congr 1
  · change F k (c.Φ (c.ψ t)) • _ = _
    rw [c.right t ht,(eq k).self_of_nhds]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smul_apply,smul_eq_mul,mul_smul,entryColumn]
    change multiPartial (F k) {i} (c.Φ (c.ψ t)) • _ = _
    have ep : multiPartial (F k) {i} = fun y => fderiv ℝ (F k) y (coordinate M.dim i) :=
      P201.Heat.multiPartial_singleton (F k) i
    rw [c.right t ht,ep]
    simp only [(eq k).fderiv_eq,Frames.jet]


lemma sumBound {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (d : ι → V) (a : ι → ℝ)
    {K : ℝ} (hk : 0 ≤ K) (bound : ∀ i j, |H (d i) (d j)| ≤ K) :
    Real.sqrt (H (∑ j, a j • d j) (∑ j, a j • d j)) ≤
      Real.sqrt K * ∑ i, ‖a i‖ := by
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.mul_sum]
  exact quadratic a (fun i j => H (d j) (d i)) hk (fun i j => bound j i)

lemma jetPair_congr (A : Loc M r 1) (y : M) (b d : forms B 1)
    (same : ∀ v w : Tangent M y, nablaForm g A b y v w = nablaForm g A d y v w) :
    derivativePair g A y b b = jetPair g A B y d d := by
  change _ = derivativePair g A y d d
  unfold derivativePair
  simp_rw [same]

set_option maxHeartbeats 3000000 in
lemma pointwise (hc : Closed M) (hA : PrincipalConnection B A) :
    ∃ N ∈ 𝓝 x, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ (c.Ω : Set (Space M.dim)), c.ψ t ∈ N →
      ∀ u : DataSpace B g o dim, Real.sqrt (derivativePair g A (c.ψ t) u.1 u.1) ≤
        K * L.jetSize c u t := by
  let := hc.1
  choose C bd using fun ij : L.JetIndex × L.JetIndex =>
    isCompact_univ.exists_bound_of_continuousOn (gramContinuous L c hA ij.1 ij.2).continuousOn
  obtain ⟨K,hK⟩ := (Set.finite_range C).bddAbove
  have bound (y : M) (i j : L.JetIndex) :
      |jetPair g A B y (columnAt L c y i) (columnAt L c y j)| ≤ max 0 K :=
    (bd (i,j) y (Set.mem_univ y)).trans
      ((hK (Set.mem_range_self (i,j))).trans (le_max_right _ _))
  obtain ⟨N,hN,op,inside⟩ := mem_nhds_iff.mp L.one.valid
  refine ⟨N,op.mem_nhds inside,Real.sqrt (max 0 K),Real.sqrt_nonneg _,?_⟩
  intro t ht hy u
  have hψ := (c.inverse_smooth hc).continuousOn.continuousAt (c.Ω.isOpen.mem_nhds ht)
  obtain ⟨O,sub,hop,htO⟩ := mem_nhds_iff.mp
    (inter_mem (c.Ω.isOpen.mem_nhds ht) (hψ (op.mem_nhds hy)))
  let W : Domain M.dim := ⟨O,hop⟩
  have smooth (j : Fin L.one.N) : ContDiffOn ℝ ∞ (L.coord u (.inl j) ∘ c.ψ) W := by
    intro z hz
    have s := (hN (sub hz).2).2.2 u.1 j
    exact (contMDiffAt_iff_contDiffAt.mp
      (s.comp z ((c.inverse_smooth hc).contMDiffAt (c.Ω.isOpen.mem_nhds (sub hz).1)))).contDiffWithinAt
  obtain ⟨U,V,hV,hVU,_,cut⟩ := Frames.cutoff (Ω := W) (y := t) htO
  have htU : t ∈ U := hVU.2 (subset_closure hV)
  choose F sF eF using fun j => cut _ (smooth j)
  have eq (j) : F j =ᶠ[𝓝 t] L.coord u (.inl j) ∘ c.ψ :=
    Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds htU) (eF j)
  have rep : ∀ᶠ y in 𝓝 (c.ψ t), read _ y u.1 =
      ∑ j, F j (c.Φ y) • read _ y (L.one.col j) := by
    have hU : ∀ᶠ y in 𝓝 (c.ψ t), c.Φ y ∈ U := c.smooth.continuous.continuousAt.eventually
      (U.isOpen.mem_nhds (show c.Φ (c.ψ t) ∈ U by rwa [c.right t ht]))
    filter_upwards [op.mem_nhds hy,hU,c.left t ht] with y hn hu hl
    have he (j) : F j (c.Φ y) = L.coord u (.inl j) y := (eF j hu).trans
      (congrArg (L.coord u (.inl j)) hl)
    simp_rw [he]
    exact (hN hn).2.1 u.1
  let y := c.ψ t
  let d := ∑ j, L.jet c u j t • columnAt L c y j
  have same (v w : Tangent M y) : nablaForm g A u.1 y v w = nablaForm g A d y v w := by
    change nablaEntry g A B v w u.1 = nablaEntry g A B v w d
    rw [entryExpansion L c A u t ht v w F sF eq rep]
    simp only [d,y,map_sum,map_smul]
  change Real.sqrt (derivativePair g A y u.1 u.1) ≤ _
  rw [jetPair_congr A y u.1 d same,Frames.jetSize,Finset.sum_apply]
  exact sumBound (jetPair g A B y) (columnAt L c y) (fun j => L.jet c u j t)
    (le_max_left 0 K) (bound y)
end TensorEstimate

lemma lp_nonnegative (o : Orientation M) (g : RiemannianMetric M)
    (P : ChartPartition M) (p : ℝ) (u : forms B k) : 0 ≤ lp g P p G u.val := by
  apply Real.rpow_nonneg
  apply tsum_nonneg
  intro i
  apply integral_nonneg
  intro z
  apply mul_nonneg _ (Real.sqrt_nonneg _)
  apply Real.rpow_nonneg
  suffices ∀ y, 0 ≤ diagPair g G y u u from this _
  intro y
  by_cases h : read _ y u = 0
  · change 0 ≤ contractionLinear g G y k (read _ y u) (read _ y u)
    rw [h,map_zero]
  · exact (sectionPositive g o h).le

end Obstruction.Calculus
namespace Obstruction
open Geometry Gauge C601 Calculus Calculus.TensorEstimate
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4} {A : Loc M r 1}

theorem smoothResidualEstimate (hc : Closed M) (asd : AntiSelfDual B g o dim A) :
    ResidualBound G g A (grad asd.1) (dPlus g o dim asd.1)
      (codiff g asd.1) (plusAdjoint g o dim asd.1) := by
  intro P p hp
  obtain ⟨C,hC,bd⟩ := global_bound hc asd (fun b y => derivativePair g A y b b)
    (fun b => derivativePair_cont g asd.1 b b) (nonneg g asd.1)
    (fun x L c => pointwise L c hc asd.1) P hp
  refine ⟨1+C,by positivity,?_⟩
  intro b u z h₁ h₂
  have h := bd (b,u,z) h₁ h₂
  simp only [derivativePair_formula,dataNorm] at h
  rw [add_mul,one_mul]
  apply add_le_add _ h
  exact (le_add_of_nonneg_right (lp_nonnegative o g P p u)).trans
    (le_add_of_nonneg_right (lp_nonnegative o g P p (⟨z.val,z.property.1⟩ : forms B 2)))

theorem smoothResidualOperators : smoothResidualSpec := by
  intro M hc r G B g o dim A asd
  have h := combined_splitting hc asd
  exact ⟨forms B 0,forms B 1,plusForms B g o dim,grad asd.1,dPlus g o dim asd.1,
    codiff g asd.1,plusAdjoint g o dim asd.1,
    ⟨sections_forms B 0,sections_forms B 1,sections_plus B g o dim,grad_formula asd.1,
      dPlus_formula g o dim asd.1,
      fun R => ⟨grad_adjoint hc g asd.1 R,dPlus_adjoint g hc o dim asd.1 R⟩,
      dPlus_grad asd,(descent_middle hc asd h).2.2.2.2.1,
      (descent_last hc asd h).2.2.2.2.1⟩,smoothResidualEstimate hc asd⟩

end Obstruction
end IndexGeometry.GEO12.ASD
