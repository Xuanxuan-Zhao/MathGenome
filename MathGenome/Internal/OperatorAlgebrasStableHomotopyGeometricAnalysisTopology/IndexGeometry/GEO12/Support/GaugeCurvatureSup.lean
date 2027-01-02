import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeCurvatureSup
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_02
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise Topology
namespace IndexGeometry.GEO12.GaugeCurvatureSup
open BoundaryHodge Gauge GaugeCompact YM.CurvatureRegularityD0202
open Specs.IndexGeometry.GEO12.MeanValue
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {T : Type} [TopologicalSpace T] {r : ℕ} {G : StructureGroup r}
private theorem component {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : X → Covector E} {U : Set X} (h : ContDiffOn ℝ ∞ A U) (i : D) :
    ContDiffOn ℝ ∞ (fun x => A x (vec i)) U :=
  h.clm_apply contDiffOn_const

private theorem component_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : X → Covector E} {x : X} (h : DifferentiableAt ℝ A x) (i j : D) :
    fderiv ℝ (fun y => A y (vec j)) x (vec i) = fderiv ℝ A x (vec i) (vec j) :=
  congrArg (fun L : X →L[ℝ] E => L (vec i))
    (((ContinuousLinearMap.apply ℝ E (vec j)).hasFDerivAt.comp x h.hasFDerivAt).fderiv)

open private bracketLie from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

theorem fieldLie {A : X → One r} (hA : PotentialOn G ball A) {x : X}
    (hx : x ∈ (ball : Set X)) (i j : D) : field A x i j ∈ G.lie := by
  obtain ⟨N,hN⟩ := G.lie.exists_isCompl
  let P := (G.lie.projection N hN).toContinuousLinearMap
  have hd (k l : D) : fderiv ℝ A x (vec k) (vec l) ∈ G.lie := by
    let f := fun y => A y (vec l)
    have he : P ∘ f =ᶠ[𝓝 x] f := (ball.isOpen.eventually_mem hx).mono fun y hy =>
      Submodule.projection_apply_of_mem_left hN (hA.2 _ hy _)
    have d : DifferentiableAt ℝ f x :=
      (ball.isOpen.contDiffOn_iff.mp (component hA.1 l) hx).differentiableAt (by simp)
    have d' := (ball.isOpen.contDiffOn_iff.mp hA.1 hx).differentiableAt (by simp)
    have e := ((P.hasFDerivAt.comp x d.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
      d.hasFDerivAt
    have e' : P (fderiv ℝ f x (vec k)) = fderiv ℝ A x (vec k) (vec l) :=
      (congrArg (fun L : X →L[ℝ] Mat r => L (vec k)) e).trans (component_d d' k l)
    rw [← e']
    exact Submodule.projection_apply_mem hN _
  exact G.lie.add_mem (G.lie.sub_mem (hd i j) (hd j i))
    (bracketLie (hA.2 _ hx _) (hA.2 _ hx _))

private def promote {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] F) :
    E →L[ℝ] F →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

private theorem productSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] E) {f g : X → E}
    (hf : ContDiffOn ℝ ∞ f ball) (hg : ContDiffOn ℝ ∞ g ball) :
    ContDiffOn ℝ ∞ (fun y => B (f y) (g y)) ball :=
  ((promote B).contDiff.comp_contDiffOn hf).clm_apply hg

private theorem fieldSmooth {A : X → One r} (h : ContDiffOn ℝ ∞ A ball) (i j : D) :
    ContDiffOn ℝ ∞ (fun x => field A x i j) ball := by
  have d : ContDiffOn ℝ ∞ (fderiv ℝ A) ball := h.fderiv_of_isOpen ball.isOpen (by simp)
  have hD (k l : D) := component (d.clm_apply (contDiffOn_const (c := vec k))) l
  have hM (k l : D) := productSmooth (LinearMap.mul ℝ (Mat r)) (component h k) (component h l)
  exact ((hD i j).sub (hD j i)).add ((hM i j).sub (hM j i))

abbrev Slot (r : ℕ) := D × D × Fin r × Fin r
def entry (A : X → One r) (x : X) (p : Slot r) :=
  field A x p.1 p.2.1 p.2.2.1 p.2.2.2
/-- Sum over both orders of the curvature slots, using the fixed matrix entry norm. -/
def square (A : X → One r) (x : X) := ∑ p, ‖entry A x p‖ ^ 2

lemma square_nn (A : X → One r) (x : X) : 0 ≤ square A x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma comparison [CompactSpace T] (m : Metrics T) (G : StructureGroup r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t A, PotentialOn G ball A → ∀ x ∈ (ball : Set X),
      0 ≤ mass m t G A x ∧ square A x ≤ C * mass m t G A x := by
  obtain ⟨C,hC,h⟩ := NormalGauge.uniform_lower m G
  refine ⟨Fintype.card (Slot r) * C^2 + 1, by positivity, ?_⟩
  intro t A hA x hx
  let F : NormalGauge.LieTensor G := fun i j => ⟨field A x i j, fieldLie hA hx i j⟩
  have hn : 0 ≤ mass m t G A x := by
    change 0 ≤ m.density t x * NormalGauge.tensorSq m t G x (fun i j => F i j) / 2
    by_cases hz : F = 0
    · simp [hz,NormalGauge.tensorSq]
    exact (Real.sqrt_pos.mp (NormalGauge.size_pos m G (t,x)
      (Metric.ball_subset_closedBall hx) F hz)).le
  refine ⟨hn, ?_⟩
  have hb := h (t,x) (Metric.ball_subset_closedBall hx) F
  calc
    square A x ≤ ∑ _p : Slot r, C^2 * mass m t G A x := by
      apply Finset.sum_le_sum
      rintro ⟨i,j,u,v⟩ _
      have he : ‖(F i j).val u v‖ ≤ C * Real.sqrt (mass m t G A x) :=
        (Matrix.norm_entry_le_entrywise_sup_norm (F i j).val).trans
          ((norm_le_pi_norm (F i) j).trans ((norm_le_pi_norm F i).trans hb))
      have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
      rw [mul_pow,Real.sq_sqrt hn] at hs
      exact hs
    _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith

lemma square_cont {A : X → One r} (hA : PotentialOn G ball A) :
    ContinuousOn (square A) (ball : Set X) := by
  unfold square
  apply continuousOn_finsetSum
  intro p _
  have h : Continuous (fun M : Mat r => M p.2.2.1 p.2.2.2) := by fun_prop
  exact (h.comp_continuousOn (fieldSmooth hA.1 p.1 p.2.1).continuousOn).norm.pow 2

local notation "U" => Metric.ball (0 : X) 1

def scaled (e : X → ℝ) (y : X) (s : ℝ) (z : X) := s^4 * e (zoom y s z)

/-- The curvature cap gives v² ≤ 16v for the scaled square v. This lets the L² mean-value bound use only the original L¹ mass. -/
lemma scaled_center {e : X → ℝ} {y : X} {s B K : ℝ}
    (he : ContinuousOn e U) (hn : ∀ x, 0 ≤ e x)
    (hs : 0 < s) (sub : Metric.closedBall y s ⊆ U)
    (hb : ∀ z ∈ Metric.ball y s, s^2 * Real.sqrt (e z) ≤ 4)
    (hk : 0 < K)
    (mean : ∀ a : X → X →L[ℝ] X, Bounds 0 B (fun _ => 1) a →
      ∀ v, Subsolution 0 B (fun _ => 1) a v → IntegrableOn (fun z => v z ^ 2) U →
      Upper 0 (1/2) v (K * Real.sqrt (∫ z in U, v z ^ 2)))
    (weak : ∃ a, Bounds 0 B (fun _ => 1) a ∧
      Subsolution 0 B (fun _ => 1) a (scaled e y s))
    (small : (∫ z in Metric.ball y s, e z) < (1/(4*K))^2/16) :
    s^2 * Real.sqrt (e y) ≤ 1/2 := by
  let v := scaled e y s
  have wz : MapsTo (zoom y s) (Metric.closedBall 0 1) U := by
    intro z hz
    apply sub
    simp only [Metric.mem_closedBall,dist_zero_right] at hz
    simpa [zoom,dist_eq_norm,norm_smul,abs_of_pos hs] using (mul_le_mul_of_nonneg_left hz hs.le)
  have cw : Continuous (zoom y s) := by unfold zoom; fun_prop
  have cv : ContinuousOn v (Metric.closedBall 0 1) :=
    continuousOn_const.mul (he.comp cw.continuousOn wz)
  have iv : IntegrableOn v U := (cv.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall
  have iq : IntegrableOn (fun z => v z ^ 2) U := ((cv.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall
  have eq (x : X) : (s^2 * Real.sqrt (e x))^2 = s^4 * e x := by
    rw [mul_pow,Real.sq_sqrt (hn x)]; ring
  have le : (∫ z in U, v z ^ 2) ≤ ∫ z in U, 16 * v z := by
    apply setIntegral_mono_on iq (iv.const_mul 16) measurableSet_ball
    intro z hz
    have p := hb _ (zoom_ball hs hz)
    change (s^4 * e (zoom y s z))^2 ≤ 16 * (s^4 * e (zoom y s z))
    rw [← eq]
    have h := pow_le_pow_left₀ (by positivity) p 2
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (s^2 * Real.sqrt (e (zoom y s z))))]
  have area : (∫ z in U, v z) = ∫ z in Metric.ball y s, e z := by
    unfold v scaled
    rw [integral_const_mul,zoom_integral e y hs,mul_inv_cancel_left₀ (by positivity)]
  rw [integral_const_mul, area] at le
  obtain ⟨a,ha,hv⟩ := weak
  have h := (mean a ha v hv iq).2
    (cv.mono ((Metric.ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)).trans
      Metric.ball_subset_closedBall)) 0 (Metric.mem_ball_self (by norm_num))
  have sq := Real.sqrt_le_sqrt (show (∫ z in U, v z ^ 2) ≤ (1/(4*K))^2 by linarith)
  rw [Real.sqrt_sq (by positivity)] at sq
  have b := h.trans (mul_le_mul_of_nonneg_left sq hk.le)
  have ev : v 0 = (s^2 * Real.sqrt (e y))^2 := by simp [eq,v,scaled,zoom]
  rw [ev,show K*(1/(4*K)) = 1/4 by field_simp] at b
  nlinarith

def scaledInequality (m : Metrics T) (G : StructureGroup r) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ t A, PotentialOn G ball A → YMEquation m t A →
    ∀ y s, 0 < s → s ≤ 1/4 → Metric.closedBall y s ⊆ U →
    (∀ z ∈ Metric.ball y s, s^2 * Real.sqrt (square A z) ≤ 4) →
    ∃ a, Bounds 0 B (fun _ => 1) a ∧ Subsolution 0 B (fun _ => 1) a (scaled (square A) y s)

/-- Apply the weighted maximum lemma on a ball of radius 1/4 about each point of the target ball. -/
theorem bound_of_scaled
    (step : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
      (r : ℕ) (G : StructureGroup r), scaledInequality m G) :
    Specs.IndexGeometry.GEO12.GaugeCurvatureSup.bound := by
  intro T _ _ m r G
  obtain ⟨B,hB,weak⟩ := step T m r G
  obtain ⟨C,hC,cmp⟩ := comparison m G
  obtain ⟨D,hD,mean⟩ := Support.MeanValue.l2 4 (Or.inr rfl) B hB
  let K := D / (1 - 1/2)^2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨((1/(4*K))^2/16)/C,512,by positivity,?_⟩
  intro t A hA ym hi small x hx i j u v
  have he := square_cont hA
  have hn := square_nn A
  have inc : Metric.ball x (1/4) ⊆ U := by
    intro y hy
    exact Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy, dist_triangle y x 0])
  have result : (1/4 : ℝ)^2 * Real.sqrt (square A x) ≤ 64 * (1/2) := by
    apply weighted (c := x) (f := fun z => Real.sqrt (square A z)) (by norm_num)
      (by norm_num) (by norm_num) (he.sqrt.mono inc) (fun _ => Real.sqrt_nonneg _)
      _ x (Metric.mem_ball_self (by norm_num))
    intro y s hs hl sub hb
    have sub' := sub.trans inc
    refine scaled_center he hn hs sub' hb hk ?_ (weak t A hA ym y s hs hl sub' hb) ?_
    · intro a ha w hw iw
      simpa only [K,one_mul] using mean 0 _ a ha B le_rfl w hw (1/2) 1
        (by norm_num) (by norm_num) le_rfl (by simpa only [one_mul] using iw)
    have ha : ∀ᵐ z ∂μ, 0 ≤ mass m t G A z ∧ square A z ≤ C * mass m t G A z := by
      filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with z hz
      exact cmp t A hA z hz
    have ie : Integrable (square A) μ := (hi.const_mul C).mono'
      (he.aestronglyMeasurable measurableSet_ball) (by
        filter_upwards [ha] with z hz
        rw [Real.norm_of_nonneg (hn z)]
        exact hz.2)
    calc
      _ ≤ ∫ z in U, square A z := setIntegral_mono_set ie
        (Eventually.of_forall hn) (Eventually.of_forall (Metric.ball_subset_closedBall.trans sub'))
      _ ≤ ∫ z, C * mass m t G A z ∂μ := integral_mono_ae ie (hi.const_mul C)
        (ha.mono fun _ h => h.2)
      _ < _ := by rw [integral_const_mul,mul_comm]; exact (lt_div_iff₀ hC).mp small
  have he' : ‖entry A x (i,j,u,v)‖ ^ 2 ≤ square A x :=
    Finset.single_le_sum (f := fun p => ‖entry A x p‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have h := Real.sqrt_le_sqrt he'
  rw [Real.sqrt_sq (norm_nonneg _)] at h
  change ‖entry A x (i,j,u,v)‖ ≤ _
  linarith

open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : X}
def coeff (A : X → One r) (i : D) (x : X) := A x (vec i)
private theorem productDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] E) {f g : X → E} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : X) :
    fderiv ℝ (fun y => B (f y) (g y)) x v =
      B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x) :=
  congrArg (fun L : X →L[ℝ] E => L v)
    ((((promote B).hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hg.hasFDerivAt).fderiv)

def pd (i : D) (f : X → E) (y : X) := fderiv ℝ f y (vec i)

private theorem atBall {f : X → E} (h : ContDiffOn ℝ ∞ f ball) (hx : x ∈ (ball : Set X)) :
    DifferentiableAt ℝ f x :=
  (ball.isOpen.contDiffOn_iff.mp h hx).differentiableAt (by simp)

private theorem smoothPd {f : X → E} (h : ContDiffOn ℝ ∞ f ball) (i : D) :
    ContDiffOn ℝ ∞ (pd i f) ball :=
  (h.fderiv_of_isOpen ball.isOpen (by simp)).clm_apply contDiffOn_const

private theorem pd_swap {f : X → E} (h : ContDiffOn ℝ ∞ f ball) (hx : x ∈ (ball : Set X))
    (i j : D) : pd i (pd j f) x = pd j (pd i f) x := by
  have hf := atBall (h.fderiv_of_isOpen ball.isOpen (m := ∞) (by simp)) hx
  exact (component_d hf i j).trans (((ball.isOpen.contDiffOn_iff.mp h hx).isSymmSndFDerivAt
    (by simp) _ _).trans (component_d hf j i).symm)

private theorem pd_local {f g : X → E} (hx : x ∈ (ball : Set X))
    (h : ∀ y ∈ (ball : Set X), f y = g y) (i : D) : pd i f x = pd i g x := by
  have he : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (ball.isOpen.mem_nhds hx) h
  unfold pd
  rw [he.fderiv_eq]

def bracketDerivative (A : X → One r) (i k l : D) (y : X) :=
  (coeff A k y * pd i (coeff A l) y + pd i (coeff A k) y * coeff A l y) -
  (coeff A l y * pd i (coeff A k) y + pd i (coeff A l) y * coeff A k y)

private theorem pd_field {A : X → One r} (hA : ContDiffOn ℝ ∞ A ball)
    (hx : x ∈ (ball : Set X)) (i k l : D) :
    pd i (fun y => field A y k l) x =
      pd i (pd k (coeff A l)) x - pd i (pd l (coeff A k)) x + bracketDerivative A i k l x := by
  let P (k l : D) (y : X) := coeff A k y * coeff A l y
  have h (j) : ContDiffOn ℝ ∞ (coeff A j) ball := component hA j
  have hP (a b : D) : DifferentiableAt ℝ (P a b) x :=
    atBall (productSmooth (LinearMap.mul ℝ (Mat r)) (h a) (h b)) hx
  have dP (a b : D) : fderiv ℝ (P a b) x (vec i) =
      coeff A a x * pd i (coeff A b) x + pd i (coeff A a) x * coeff A b x :=
    productDeriv (LinearMap.mul ℝ (Mat r)) (atBall (h a) hx) (atBall (h b) hx) _
  let Q (k l : D) := pd k (coeff A l)
  have hQ (a b : D) : DifferentiableAt ℝ (Q a b) x := atBall (smoothPd (h b) a) hx
  refine (pd_local hx (g := fun y => Q k l y - Q l k y + (P k l y - P l k y)) ?_ i).trans ?_
  · intro y hy
    have e (a b) : Q a b y = fderiv ℝ A y (vec a) (vec b) :=
      component_d (E := Mat r) (atBall hA hy) a b
    rw [e,e]
    rfl
  unfold pd
  rw [fderiv_fun_add (f := fun y => Q k l y - Q l k y) (g := fun y => P k l y - P l k y) ((hQ k l).sub (hQ l k)) ((hP k l).sub (hP l k)),
    fderiv_fun_sub (hQ k l) (hQ l k), fderiv_fun_sub (hP k l) (hP l k),
    add_apply, sub_apply, sub_apply]
  exact congrArg₂ (· + ·) rfl (congrArg₂ (· - ·) (dP k l) (dP l k))

def cov (A : X → One r) (i : D) (f : X → Mat r) (x : X) :=
  pd i f x + (coeff A i x * f x - f x * coeff A i x)

lemma bianchi {A : X → One r} (h : ContDiffOn ℝ ∞ A ball)
    (hx : x ∈ (ball : Set X)) (i j k : D) :
    cov A i (fun y => field A y j k) x + cov A j (fun y => field A y k i) x +
      cov A k (fun y => field A y i j) x = 0 := by
  have e (a b) : pd a (coeff A b) x = fderiv ℝ A x (vec a) (vec b) :=
    component_d (E := Mat r) (atBall h hx) a b
  have swap (a b c) := pd_swap (component h c) hx a b
  unfold cov
  rw [pd_field h hx,pd_field h hx,pd_field h hx]
  have sw (a b c) : pd a (pd b (coeff A c)) x = pd b (pd a (coeff A c)) x := swap a b c
  rw [sw i j k, sw i k j, sw j k i]
  simp only [bracketDerivative, e]
  simp only [coeff, field, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

private lemma cov_smooth {A : X → One r} (h : ContDiffOn ℝ ∞ A ball)
    {f : X → Mat r} (hf : ContDiffOn ℝ ∞ f ball) (i : D) :
    ContDiffOn ℝ ∞ (cov A i f) ball :=
  (smoothPd hf i).add ((productSmooth (LinearMap.mul ℝ (Mat r)) (component h i) hf).sub
    (productSmooth (LinearMap.mul ℝ (Mat r)) hf (component h i)))

private lemma pd_cov {A : X → One r} (h : ContDiffOn ℝ ∞ A ball)
    {f : X → Mat r} (hf : ContDiffOn ℝ ∞ f ball)
    (hx : x ∈ (ball : Set X)) (i j : D) :
    pd i (cov A j f) x = pd i (pd j f) x +
      ((coeff A j x * pd i f x + pd i (coeff A j) x * f x) -
       (f x * pd i (coeff A j) x + pd i f x * coeff A j x)) := by
  let g := coeff A j
  have hg : ContDiffOn ℝ ∞ g ball := component h j
  have p := atBall (productSmooth (LinearMap.mul ℝ (Mat r)) hg hf) hx
  have q := atBall (productSmooth (LinearMap.mul ℝ (Mat r)) hf hg) hx
  change fderiv ℝ (fun y => pd j f y + (g y * f y - f y * g y)) x (vec i) = _
  erw [fderiv_fun_add (g := fun y => g y * f y - f y * g y) (atBall (smoothPd hf j) hx) (p.sub q),
      fderiv_fun_sub (f := fun y => g y * f y) (g := fun y => f y * g y) p q]
  change pd i (pd j f) x + (fderiv ℝ (fun y => g y * f y) x (vec i) - fderiv ℝ (fun y => f y * g y) x (vec i)) = _
  exact congrArg₂ (· + ·) rfl (congrArg₂ (· - ·)
    (productDeriv (LinearMap.mul ℝ (Mat r)) (atBall hg hx) (atBall hf hx) (vec i))
    (productDeriv (LinearMap.mul ℝ (Mat r)) (atBall hf hx) (atBall hg hx) (vec i)))

lemma commutator {A : X → One r} (h : ContDiffOn ℝ ∞ A ball)
    {f : X → Mat r} (hf : ContDiffOn ℝ ∞ f ball)
    (hx : x ∈ (ball : Set X)) (i j : D) :
    cov A i (cov A j f) x - cov A j (cov A i f) x =
      field A x i j * f x - f x * field A x i j := by
  have e (a b) : pd a (coeff A b) x = fderiv ℝ A x (vec a) (vec b) :=
    component_d (E := Mat r) (atBall h hx) a b
  change (pd i (cov A j f) x + (coeff A i x * cov A j f x - cov A j f x * coeff A i x)) - (pd j (cov A i f) x + (coeff A j x * cov A i f x - cov A i f x * coeff A j x)) = _
  rw [pd_cov h hf hx, pd_cov h hf hx, pd_swap hf hx i j,e,e]
  simp only [cov,coeff,field,mul_add,add_mul,mul_sub,sub_mul,mul_assoc]
  abel

open scoped InnerProductSpace
/-- A coordinate flux decomposition suffices to pass from the pointwise
divergence inequality to the weak form used for iteration. -/
lemma of_divergence {v : X → ℝ} {a : X → X →L[ℝ] X} {B : ℝ}
    (hv : ContDiffOn ℝ ∞ v U) (hn : ∀ x, 0 ≤ v x)
    (q : D → X → ℝ) (hq : ∀ i, ContDiffOn ℝ ∞ (q i) U)
    (fluxEq : ∀ x ∈ U, a x (gradient v x) = ∑ i, q i x • vec i)
    (div : ∀ x ∈ U, -(∑ i, pd i (q i) x) ≤ B * v x) :
    Subsolution 0 B (fun _ => 1) a v := by
  refine ⟨Eventually.of_forall hn,gradient v,fun _ hr =>
    ⟨local_mem hv.continuousOn hr,local_mem (grad_cont hv) hr⟩,?_⟩
  intro φ ht
  refine ⟨weak_gradient hv ht,?_⟩
  intro hp
  let w (i : D) (x : X) := φ x * pd i (q i) x
  have iw (i) : IntegrableOn (w i) U := test_int ht
    (ht.1.continuous.continuousOn.mul (smoothPd (hq i) i).continuousOn)
    (fun x hx => by simp [w,image_eq_zero_of_notMem_tsupport hx])
  let b (i : D) (x : X) := q i x * ⟪gradient φ x,vec i⟫_ℝ
  have ib (i) : IntegrableOn (b i) U := by
    apply test_int ht ((hq i).continuousOn.mul
      ((grad_cont ht.1.contDiffOn).inner continuousOn_const))
    intro x hx
    have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (tsupport_fderiv_subset ℝ h))
    simp [ inner_gradient_left,hz]
  have eq (i) : (∫ x in U, b i x) = -(∫ x in U, w i x) := by
    have t := weak_gradient (hq i) ht (vec i)
    simpa only [b,w,pd,inner_gradient_left,neg_neg] using (congrArg Neg.neg t).symm
  calc
    _ = ∫ x in U, ∑ i, b i x := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      change ⟪a x (gradient v x),gradient φ x⟫_ℝ = ∑ i, b i x
      erw [fluxEq x hx,sum_inner]
      exact Finset.sum_congr rfl fun i _ => by simp only [b,real_inner_smul_left,real_inner_comm (vec i)]
    _ = ∫ x in U, -(∑ i, w i x) := by
      rw [integral_neg,integral_finsetSum _ (fun i _ => ib i),
        integral_finsetSum _ (fun i _ => iw i)]
      simp only [eq,Finset.sum_neg_distrib]
    _ ≤ ∫ x in U, B * (1 * v x * φ x) := by
      have iv : IntegrableOn (fun x => B * (1 * v x * φ x)) U :=
        test_int ht (continuousOn_const.mul ((continuousOn_const.mul hv.continuousOn).mul
          ht.1.continuous.continuousOn)) (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      apply setIntegral_mono_on (Integrable.neg (integrable_finsetSum _ (fun i _ => iw i))) iv
        measurableSet_ball
      intro x hx
      simp only [Pi.neg_apply,w,← Finset.mul_sum,one_mul]
      linarith only [mul_le_mul_of_nonneg_left (div x hx) (hp x)]
    _ = _ := integral_const_mul _ _

open Support.GaugeOpen.Variational (coefficient coefficient_cont metric_lower)
open BoundaryHodge.Localization (matrix densityFamily invFamily)
set_option backward.isDefEq.respectTransparency false

private def entryL (u v : Fin r) : Mat r →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => M u v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma square_smooth {A : X → One r} (h : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (square A) U := by
  unfold square
  apply ContDiffOn.sum
  rintro ⟨i,j,u,v⟩ _
  exact ((entryL u v).contDiff.comp_contDiffOn (fieldSmooth h i j)).norm_sq ℝ

/-- Densitized cometric, used in divergence form with respect to Lebesgue measure. -/
def weight (m : Metrics T) (t : T) (i j : D) (x : X) := matrix m t x i j

lemma weight_smooth (m : Metrics T) (t : T) (i j : D) :
    ContDiffOn ℝ ∞ (weight m t i j) U :=
  (((densityFamily m).smooth t).mul (m.smooth t i j)).mono Metric.ball_subset_closedBall

def scalarFlux (m : Metrics T) (t : T) (f : X → ℝ) (i : D) (x : X) :=
  ∑ j, weight m t i j x * pd j f x

lemma scalarFlux_smooth (m : Metrics T) (t : T) {f : X → ℝ}
    (h : ContDiffOn ℝ ∞ f U) (i : D) : ContDiffOn ℝ ∞ (scalarFlux m t f i) U :=
  ContDiffOn.sum fun j _ => (weight_smooth m t i j).mul (smoothPd h j)

lemma gradient_coord (f : X → ℝ) (x : X) (j : D) : gradient f x j = pd j f x := by
  rw [pd,← inner_gradient_left,vec,EuclideanSpace.inner_single_right]
  simp

lemma scalarFlux_eq (m : Metrics T) (t : T) (f : X → ℝ) (x : X) :
    coefficient m t x (gradient f x) = ∑ i, scalarFlux m t f i x • vec i := by
  apply WithLp.ofLp_injective
  rw [coefficient,Matrix.ofLp_toEuclideanCLM]
  ext i
  simp [Matrix.mulVec,dotProduct,vec,Pi.single_apply,
    scalarFlux,weight,gradient_coord]

private lemma abstract_bounds [CompactSpace T] (a : T → V → V →L[ℝ] V)
    (cont : ContinuousOn (fun z : T × V => a z.1 z.2) (univ ×ˢ Metric.closedBall 0 1))
    (low : ∃ c : ℝ, 0 < c ∧ ∀ t x, x ∈ Metric.closedBall (0 : V) 1 → ∀ v : V,
      c * ⟪v,v⟫_ℝ ≤ ⟪a t x v,v⟫_ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ B, H ≤ B → ∀ t y s, 0 < s → Metric.ball y s ⊆ (Metric.ball (0 : V) 1) →
      Bounds 0 B (fun _ => 1) (a t ∘ zoom y s) := by
  obtain ⟨c,hc,h⟩ := low
  obtain ⟨N,hN⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : V) 1)).exists_bound_of_continuousOn
    cont
  refine ⟨max 1 (max c⁻¹ N),le_max_left _ _,?_⟩
  intro B hB t y s hs sub
  obtain ⟨h1,h2⟩ := max_le_iff.mp hB
  obtain ⟨h3,h4⟩ := max_le_iff.mp h2
  have hz := (zoom_ball (y := y) hs).mono_right sub
  have cz : Continuous (fun z => (t, zoom y s z)) := by unfold zoom; fun_prop
  have ca : ContinuousOn (a t ∘ zoom y s) (Metric.ball (0 : V) 1) :=
    cont.comp cz.continuousOn fun z h' =>
      ⟨trivial, Metric.ball_subset_closedBall (hz h')⟩
  refine ⟨aestronglyMeasurable_const,ca.aestronglyMeasurable measurableSet_ball,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz'
  have hx := Metric.ball_subset_closedBall (hz hz')
  refine ⟨inv_le_one_of_one_le₀ h1,h1,(hN (t,zoom y s z) ⟨trivial,hx⟩).trans h4,?_⟩
  intro ξ
  have hi : B⁻¹ ≤ c := by simpa using one_div_le_one_div_of_le (inv_pos.mpr hc) h3
  have l := h t _ hx ξ
  rw [real_inner_self_eq_norm_sq] at l
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans l

lemma uniform_bounds [CompactSpace T] (m : Metrics T) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ B, H ≤ B → ∀ t y s, 0 < s → Metric.ball y s ⊆ U →
      Bounds 0 B (fun _ => 1) (coefficient m t ∘ zoom y s) := by
  exact abstract_bounds (coefficient m) (coefficient_cont m) (metric_lower m)

lemma scaled_pd {f : X → ℝ} {y z : X} {s : ℝ} (c : ℝ) (i : D)
    (hf : DifferentiableAt ℝ f (zoom y s z)) :
    pd i (fun w => c * f (zoom y s w)) z = c * s * pd i f (zoom y s z) := by
  have d : HasFDerivAt (zoom y s) (s • ContinuousLinearMap.id ℝ X) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul s).const_add y
  have a := (hf.hasFDerivAt.comp z d).const_mul c
  unfold pd
  simp only [Function.comp_apply] at a
  rw [a.fderiv]
  simp [mul_assoc]

def divergence (m : Metrics T) (t : T) (f : X → ℝ) (x : X) :=
  ∑ i, pd i (scalarFlux m t f i) x

def bochner (m : Metrics T) (G : StructureGroup r) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t A, PotentialOn G ball A → YMEquation m t A → ∀ x ∈ U,
    -divergence m t (square A) x ≤ C * (1 + Real.sqrt (square A x)) * square A x

lemma scaled_subsolution {m : Metrics T} {t : T} {f : X → ℝ} {C B s : ℝ} {y : X}
    (hf : ContDiffOn ℝ ∞ f U) (hn : ∀ z, 0 ≤ f z)
    (hc : 0 < C) (hB : 5 * C ≤ B)
    (h : ∀ x ∈ U, -divergence m t f x ≤ C * (1 + Real.sqrt (f x)) * f x)
    (hs : 0 < s) (hl : s ≤ 1/4) (sub : Metric.ball y s ⊆ U)
    (hb : ∀ z ∈ Metric.ball y s, s^2 * Real.sqrt (f z) ≤ 4) :
    Subsolution 0 B (fun _ => 1) (coefficient m t ∘ zoom y s) (scaled f y s) := by
  have hz := (zoom_ball (y := y) hs).mono_right sub
  have cz : ContDiff ℝ ∞ (zoom y s) := by unfold zoom; fun_prop
  let q (i : D) (z : X) := s^5 * scalarFlux m t f i (zoom y s z)
  refine of_divergence (contDiffOn_const.mul (hf.comp cz.contDiffOn hz))
    (fun z => mul_nonneg (by positivity) (hn _)) q
    (fun i => contDiffOn_const.mul ((scalarFlux_smooth m t hf i).comp cz.contDiffOn hz)) ?_ ?_
  · intro z hz'
    have g : gradient (scaled f y s) z = s^5 • gradient f (zoom y s z) := by
      ext i
      rw [gradient_coord,PiLp.smul_apply,gradient_coord]
      unfold scaled
      rw [scaled_pd _ _ (atBall hf (hz hz'))]
      simp only [smul_eq_mul]
      ring
    rw [Function.comp_apply,g,map_smul,scalarFlux_eq,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  intro z hz'
  have eq (i) : pd i (q i) z = s^6 * pd i (scalarFlux m t f i) (zoom y s z) := by
    unfold q
    rw [scaled_pd _ _ (atBall (scalarFlux_smooth m t hf i) (hz hz')),← pow_succ]
  simp only [eq,← Finset.mul_sum,scaled]
  let w := zoom y s z
  have L : s^2 * (1 + Real.sqrt (f w)) ≤ 5 := by
    have hw : s^2 * Real.sqrt (f w) ≤ 4 := hb _ (zoom_ball hs hz')
    nlinarith
  calc
    _ = s^6 * (-divergence m t f w) := by rw [mul_neg]; rfl
    _ ≤ s^6 * (C * (1 + Real.sqrt (f w)) * f w) :=
      mul_le_mul_of_nonneg_left (h _ (hz hz')) (by positivity)
    _ = s^2 * (1 + Real.sqrt (f w)) * C * (s^4 * f w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right L hc.le).trans hB) (mul_nonneg (by positivity) (hn _))

lemma scaled_of_bochner [CompactSpace T] {m : Metrics T} (h : bochner m G) :
    scaledInequality m G := by
  obtain ⟨C,hc,H⟩ := h
  obtain ⟨L,hl,b⟩ := uniform_bounds m
  refine ⟨max L (5*C),hl.trans (le_max_left _ _),?_⟩
  intro t A hA ym y s hs hsl sub hb
  have sub' := Metric.ball_subset_closedBall.trans sub
  exact ⟨_,b _ (le_max_left _ _) t y s hs sub',
    scaled_subsolution (square_smooth hA.1) (square_nn A) hc (le_max_right _ _)
      (H t A hA ym) hs hsl sub' hb⟩

variable {A : X → One r}

lemma cov_sum {ι : Type} [Fintype ι] (A : X → One r) (i : D)
    {f : ι → X → Mat r} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U) (hx : x ∈ U) :
    cov A i (fun y => ∑ j, f j y) x = ∑ j, cov A i (f j) x := by
  simp only [cov,pd,fderiv_fun_sum (fun j _ => atBall (hf j) hx),
    sum_apply,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

lemma cov_smul (A : X → One r) (i : D) {f : X → Mat r} {w : X → ℝ}
    (hw : ContDiffOn ℝ ∞ w U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    cov A i (fun y => w y • f y) x =
    w x • cov A i f x + pd i w x • f x := by
  have hd : pd i (fun y => w y • f y) x = w x • pd i f x + pd i w x • f x := by
    unfold pd
    rw [fderiv_fun_smul (atBall hw hx) (atBall hf hx)]
    rfl
  simp only [cov,hd,mul_smul_comm,smul_mul_assoc,smul_add,smul_sub]
  abel

def curv (A : X → One r) (k l : D) (y : X) := field A y k l

def factor (m : Metrics T) (t : T) (i j k l : D) (y : X) :=
  weight m t i k y * m.inv t y j l

lemma factor_smooth (m : Metrics T) (t : T) (i j k l : D) :
    ContDiffOn ℝ ∞ (factor m t i j k l) U :=
  (weight_smooth m t i k).mul ((m.smooth t j l).mono Metric.ball_subset_closedBall)

lemma expand_flux (m : Metrics T) (t : T) (hA : ContDiffOn ℝ ∞ A U)
    (hx : x ∈ U) (i j : D) :
    cov A i (flux m t A i j) x = ∑ k, ∑ l,
      (factor m t i j k l x • cov A i (curv A k l) x +
       pd i (factor m t i j k l) x • field A x k l) := by
  let f (k l : D) (y : X) := factor m t i j k l y • curv A k l y
  have hf (k l) : ContDiffOn ℝ ∞ (f k l) U :=
    (factor_smooth m t i j k l).smul (fieldSmooth hA k l)
  have hg (k) : ContDiffOn ℝ ∞ (fun y => ∑ l, f k l y) U :=
    ContDiffOn.sum fun l _ => hf k l
  refine (cov_sum A i (f := fun k y => ∑ l, f k l y) hg hx).trans ?_
  exact Finset.sum_congr rfl fun k _ =>
    (cov_sum A i (hf k) hx).trans (Finset.sum_congr rfl fun l _ =>
      cov_smul A i (factor_smooth m t i j k l) (fieldSmooth hA k l) hx)

lemma cov_local (A : X → One r) (p : D) {f g : X → Mat r}
    (h : EqOn f g U) (hx : x ∈ U) : cov A p f x = cov A p g x := by
  rw [cov,cov,pd_local hx (fun y hy => h hy),h hx]

lemma cov_add (A : X → One r) (p : D) {f g : X → Mat r}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hx : x ∈ U) :
    cov A p (fun y => f y + g y) x = cov A p f x + cov A p g x := by
  have d : pd p (fun y => f y + g y) x = pd p f x + pd p g x := by
    unfold pd
    rw [fderiv_fun_add (atBall hf hx) (atBall hg hx)]
    rfl
  simp only [cov,d,mul_add,add_mul]
  abel

def fluxTerm (m : Metrics T) (t : T) (A : X → One r) (i j k l : D) (x : X) :=
  factor m t i j k l x • cov A i (curv A k l) x +
    pd i (factor m t i j k l) x • curv A k l x

def fluxRest (m : Metrics T) (t : T) (A : X → One r) (p i j k l : D) (x : X) :=
  pd p (factor m t i j k l) x • cov A i (curv A k l) x +
  pd i (factor m t i j k l) x • cov A p (curv A k l) x +
  pd p (pd i (factor m t i j k l)) x • curv A k l x

lemma diff_fluxTerm (m : Metrics T) (t : T) (hA : ContDiffOn ℝ ∞ A U)
    (hx : x ∈ U) (p i j k l : D) :
    cov A p (fluxTerm m t A i j k l) x =
      factor m t i j k l x • cov A p (cov A i (curv A k l)) x +
      fluxRest m t A p i j k l x := by
  have f := factor_smooth m t i j k l
  have g : ContDiffOn ℝ ∞ (curv A k l) U := fieldSmooth hA k l
  have d := cov_smooth hA g i
  have e := smoothPd f i
  refine (cov_add A p (f.smul d) (e.smul g) hx).trans ?_
  change cov A p (fun z => factor m t i j k l z • cov A i (curv A k l) z) x +
    cov A p (fun z => pd i (factor m t i j k l) z • curv A k l z) x = _
  rw [cov_smul A p f d hx,cov_smul A p e g hx]
  unfold fluxRest
  abel

/-- Differentiate the flux equation before lowering the free index. Only the flux coefficients and their first two derivatives occur. -/
lemma diff_ym {m : Metrics T} {t : T} (hA : ContDiffOn ℝ ∞ A U)
    (ym : YMEquation m t A) (hx : x ∈ U) (p j : D) :
    (∑ i, ∑ k, ∑ l, (factor m t i j k l x • cov A p (cov A i (curv A k l)) x +
      fluxRest m t A p i j k l x)) = 0 := by
  let f (i k l) := fluxTerm m t A i j k l
  have hf (i k l) : ContDiffOn ℝ ∞ (f i k l) U := by
    have a := factor_smooth m t i j k l
    have b : ContDiffOn ℝ ∞ (curv A k l) U := fieldSmooth hA k l
    exact (a.smul (cov_smooth hA b i)).add ((smoothPd a i).smul b)
  have hg (i k) : ContDiffOn ℝ ∞ (fun z => ∑ l, f i k l z) U :=
    ContDiffOn.sum fun l _ => hf i k l
  have hh (i) : ContDiffOn ℝ ∞ (fun z => ∑ k, ∑ l, f i k l z) U :=
    ContDiffOn.sum fun k _ => hg i k
  have e : EqOn (fun z => ∑ i, ∑ k, ∑ l, f i k l z) (fun _ => 0) U := by
    intro z hz
    exact (Finset.sum_congr rfl fun i _ => (expand_flux m t hA hz i j).symm).trans (ym z hz j)
  have H := cov_local A p e hx
  have hz : cov A p (fun _ => 0) x = 0 := by simp [cov,pd]
  rw [hz, cov_sum A p (f := fun i z => ∑ k, ∑ l, f i k l z) hh hx] at H
  refine Eq.trans (Finset.sum_congr rfl ?_) H
  intro i _
  rw [cov_sum A p (f := fun k z => ∑ l, f i k l z) (hg i) hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cov_sum A p (hf i k) hx]
  exact Finset.sum_congr rfl fun l _ => (diff_fluxTerm m t hA hx p i j k l).symm

lemma lower_index (m : Metrics T) (t : T) (hx : x ∈ U) (d : D)
    (F : D → D → D → Mat r) :
    (∑ j, (m.inv t x)⁻¹ d j • (∑ i, ∑ k, ∑ l, factor m t i j k l x • F i k l)) =
      ∑ i, ∑ k, weight m t i k x • F i k d := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have h (l : D) : (∑ j, (m.inv t x)⁻¹ d j * factor m t i j k l x) =
      weight m t i k x * (if d = l then 1 else 0) := by
    have det := (m.positive t x (Metric.ball_subset_closedBall hx)).det_pos
    have e := congrArg (fun M : Matrix D D ℝ => M d l)
      (Matrix.nonsing_inv_mul (m.inv t x) (isUnit_iff_ne_zero.mpr det.ne'))
    simp only [Matrix.mul_apply,Matrix.one_apply] at e
    rw [← e,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold factor; ring
  simp only [smul_smul,← Finset.sum_smul,h]
  simp [mul_ite,ite_smul]

lemma contracted_ym {m : Metrics T} {t : T} (hA : ContDiffOn ℝ ∞ A U)
    (ym : YMEquation m t A) (hx : x ∈ U) (p d : D) :
    (∑ i, ∑ k, weight m t i k x • cov A p (cov A i (curv A k d)) x) =
    -(∑ j, (m.inv t x)⁻¹ d j • (∑ i, ∑ k, ∑ l, fluxRest m t A p i j k l x)) := by
  rw [← lower_index m t hx d (fun i k l => cov A p (cov A i (curv A k l)) x)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := diff_ym hA ym hx p j
  simp only [Finset.sum_add_distrib] at e
  rw [eq_neg_of_add_eq_zero_left e,smul_neg]

lemma curv_neg (A : X → One r) (i j : D) : curv A j i = -curv A i j := by
  funext x
  simp only [Pi.neg_apply,curv,field]
  abel

lemma cov_neg (A : X → One r) (i : D) (f : X → Mat r) :
    cov A i (-f) = -cov A i f := by
  funext x
  simp only [cov,pd,Pi.neg_apply,fderiv_neg,neg_apply,
    mul_neg,neg_mul]
  abel

lemma diff_bianchi (hA : ContDiffOn ℝ ∞ A U) (hx : x ∈ U) (i k p d : D) :
    cov A i (cov A k (curv A p d)) x =
    cov A i (cov A p (curv A k d)) x - cov A i (cov A d (curv A k p)) x := by
  have h (a b c) : ContDiffOn ℝ ∞ (cov A a (curv A b c)) U :=
    cov_smooth hA (fieldSmooth hA b c) a
  have e : EqOn (fun y => cov A k (curv A p d) y + cov A p (curv A d k) y +
      cov A d (curv A k p) y) (fun _ => 0) U := fun y hy => bianchi hA hy k p d
  have H := cov_local A i e hx
  have hz : cov A i (fun _ => 0) x = 0 := by simp [cov,pd]
  rw [hz,cov_add A i ((h k p d).add (h p d k)) (h d k p) hx,
    cov_add A i (h k p d) (h p d k) hx,curv_neg A k d,cov_neg,cov_neg,Pi.neg_apply] at H
  exact sub_eq_zero.mp (by rw [← H]; abel)

def contractedError (m : Metrics T) (t : T) (A : X → One r) (p d : D) (x : X) :=
  -(∑ j, (m.inv t x)⁻¹ d j • (∑ i, ∑ k, ∑ l, fluxRest m t A p i j k l x)) +
    ∑ i, ∑ k, weight m t i k x •
      (field A x i p * field A x k d - field A x k d * field A x i p)

lemma commute_contraction {m : Metrics T} {t : T} (hA : ContDiffOn ℝ ∞ A U)
    (ym : YMEquation m t A) (hx : x ∈ U) (p d : D) :
    (∑ i, ∑ k, weight m t i k x • cov A i (cov A p (curv A k d)) x) =
      contractedError m t A p d x := by
  unfold contractedError
  rw [← contracted_ym hA ym hx p d,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_add]
  have h := commutator hA (f := curv A k d) (fieldSmooth hA k d) hx i p
  exact congrArg (fun M : Mat r => weight m t i k x • M)
    ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

def rough (m : Metrics T) (t : T) (A : X → One r) (p d : D) (x : X) :=
  ∑ i, ∑ k, weight m t i k x • cov A i (cov A k (curv A p d)) x

/-- Contract differentiated Bianchi and commute derivatives. The remaining commutators are quadratic in the curvature. -/
lemma rough_eq {m : Metrics T} {t : T} (hA : ContDiffOn ℝ ∞ A U)
    (ym : YMEquation m t A) (hx : x ∈ U) (p d : D) :
    rough m t A p d x = contractedError m t A p d x - contractedError m t A d p x := by
  rw [← commute_contraction hA ym hx,← commute_contraction hA ym hx]
  unfold rough
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [diff_bianchi hA hx i k p d,smul_sub]

open BoundaryHodge.Localization (Family K EntryFamily)
/-- Agreement on the open ball with a scalar metric coefficient having continuous spatial jets up to the boundary. -/
def controlled (f : T → X → ℝ) : Prop :=
  ∃ g : T → X → ℝ, Family K g ∧ ∀ t, EqOn (f t) (g t) U

lemma controlled.of_family {f : T → X → ℝ} (h : Family K f) : controlled f :=
  ⟨f,h,fun _ _ _ => rfl⟩

lemma controlled.partialDeriv {f : T → X → ℝ} (h : controlled f) (i : D) :
    controlled (fun t => pd i (f t)) := by
  obtain ⟨g,hg,he⟩ := h
  let L := ContinuousLinearMap.apply ℝ ℝ (vec i)
  refine ⟨_, hg.deriv.post L.contDiff, ?_⟩
  intro t x hx
  change pd i (f t) x = fderivWithin ℝ (g t) K x (vec i)
  have hn : K ∈ 𝓝 x := Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx)
    Metric.ball_subset_closedBall
  rw [fderivWithin_of_mem_nhds hn]
  exact pd_local hx (fun _ hy => he t hy) i

lemma controlled.bound [CompactSpace T] {f : T → X → ℝ} (h : controlled f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t, ∀ x ∈ U, ‖f t x‖ ≤ L := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : X) 1)).exists_bound_of_continuousOn
    hg.cont
  refine ⟨|C|,abs_nonneg _,fun t x hx => ?_⟩
  rw [he t hx]
  exact (hC (t,x) ⟨trivial,Metric.ball_subset_closedBall hx⟩).trans (le_abs_self _)

lemma controlled_weight (m : Metrics T) (i k : D) :
    controlled (fun t => weight m t i k) :=
  controlled.of_family ((densityFamily m).mul (invFamily m i k))

lemma controlled_factor (m : Metrics T) (i j k l : D) :
    controlled (fun t => factor m t i j k l) :=
  controlled.of_family (((densityFamily m).mul (invFamily m i k)).mul (invFamily m j l))

lemma controlled_inverse (m : Metrics T) (i j : D) :
    controlled (fun t x => (m.inv t x)⁻¹ i j) := by
  have h : EntryFamily K m.inv := invFamily m
  exact controlled.of_family (h.inv (fun t x hx =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (m.positive t x hx).det_pos.ne')) i j)

def FirstBound (A : X → One r) (x : X) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ i k l, ‖cov A i (curv A k l) x‖ ≤ R

def cost (A : X → One r) (x : X) (R : ℝ) :=
  Real.sqrt (square A x) + square A x + R

/-- Uniform bound by a multiple of |F| + |F|² + R whenever R bounds every first covariant derivative. -/
def Estimated (f : T → (X → One r) → X → Mat r) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t A x, x ∈ U → ∀ R, FirstBound A x R →
    ‖f t A x‖ ≤ C * cost A x R

variable {f g : T → (X → One r) → X → Mat r}

omit [TopologicalSpace T] in
lemma Estimated.add (hf : Estimated f) (hg : Estimated g) :
    Estimated (fun t A x => f t A x + g t A x) := by
  obtain ⟨B,hB,b⟩ := hf
  obtain ⟨C,hC,c⟩ := hg
  refine ⟨B+C,by positivity,fun t A x hx R hR => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (b t A x hx R hR) (c t A x hx R hR))

omit [TopologicalSpace T] in
lemma Estimated.neg (hf : Estimated f) :
    Estimated (fun t A x => -f t A x) := by
  simpa only [Estimated,norm_neg] using hf

omit [TopologicalSpace T] in
lemma Estimated.sub (hf : Estimated f) (hg : Estimated g) :
    Estimated (fun t A x => f t A x - g t A x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

omit [TopologicalSpace T] in
lemma Estimated.sum {ι : Type} [Fintype ι] {b : ι → T → (X → One r) → X → Mat r}
    (h : ∀ i, Estimated (b i)) :
    Estimated (fun t A x => ∑ i, b i t A x) := by
  unfold Estimated at h
  choose C hC hc using h
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun t A x hx R hR => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hc i t A x hx R hR)

lemma Estimated.smul [CompactSpace T] {w : T → X → ℝ} (hw : controlled w)
    (hf : Estimated f) : Estimated (fun t A x => w t x • f t A x) := by
  obtain ⟨B,hB,b⟩ := hw.bound
  obtain ⟨C,hC,c⟩ := hf
  refine ⟨B*C,by positivity,fun t A x hx R hR => ?_⟩
  rw [norm_smul,mul_assoc]
  exact mul_le_mul (b t x hx) (c t A x hx R hR) (norm_nonneg _) hB

lemma norm_curv (A : X → One r) (x : X) (k l : D) :
    ‖curv A k l x‖ ≤ Real.sqrt (square A x) := by
  apply (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr
  intro u v
  have h : ‖entry A x (k,l,u,v)‖ ^ 2 ≤ square A x :=
    Finset.single_le_sum (f := fun p => ‖entry A x p‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt h)

omit [TopologicalSpace T] in
lemma estimated_curv (k l : D) :
    Estimated (fun (_ : T) (A : X → One r) x => curv A k l x) := by
  refine ⟨1,zero_le_one,fun _ A x _ R hR => ?_⟩
  unfold cost
  linarith [norm_curv A x k l,square_nn A x,hR.1]

omit [TopologicalSpace T] in
lemma estimated_first (i k l : D) :
    Estimated (fun (_ : T) (A : X → One r) x => cov A i (curv A k l) x) := by
  refine ⟨1,zero_le_one,fun _ A x _ R hR => ?_⟩
  unfold cost
  linarith [hR.2 i k l,square_nn A x,Real.sqrt_nonneg (square A x)]

omit [TopologicalSpace T] in
lemma estimated_product (i p k d : D) :
    Estimated (fun (_ : T) (A : X → One r) x => field A x i p * field A x k d) := by
  let L := promote (LinearMap.mul ℝ (Mat r))
  refine ⟨‖L‖,norm_nonneg L,fun _ A x _ R hR => ?_⟩
  have h := L.le_opNorm₂ (curv A i p x) (curv A k d x)
  rw [mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  have a := mul_le_mul (norm_curv A x i p) (norm_curv A x k d) (norm_nonneg _)
    (Real.sqrt_nonneg _)
  rw [← sq,Real.sq_sqrt (square_nn A x)] at a
  unfold cost
  linarith [Real.sqrt_nonneg (square A x),hR.1]

lemma estimated_rest [CompactSpace T] (m : Metrics T) (p i j k l : D) :
    Estimated (fun t (A : X → One r) x => fluxRest m t A p i j k l x) := by
  have a := controlled_factor m i j k l
  exact ((Estimated.smul (a.partialDeriv p) (estimated_first i k l)).add
    (Estimated.smul (a.partialDeriv i) (estimated_first p k l))).add
    (Estimated.smul ((a.partialDeriv i).partialDeriv p) (estimated_curv k l))

lemma estimated_error [CompactSpace T] (m : Metrics T) (p d : D) :
    Estimated (fun t (A : X → One r) x => contractedError m t A p d x) := by
  have h := Estimated.sum fun j => Estimated.smul (controlled_inverse m d j)
    (Estimated.sum fun i => Estimated.sum fun k => Estimated.sum fun l =>
      estimated_rest (r := r) m p i j k l)
  exact h.neg.add (Estimated.sum fun i => Estimated.sum fun k =>
    Estimated.smul (controlled_weight m i k)
      ((estimated_product i p k d).sub (estimated_product k d i p)))

def covDiv (m : Metrics T) (t : T) (A : X → One r) (p d : D) (x : X) :=
  rough m t A p d x +
    ∑ i, ∑ k, pd i (weight m t i k) x • cov A k (curv A p d) x

lemma covDiv_bound [CompactSpace T] (m : Metrics T) (r : ℕ) (p d : D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (A : X → One r), ContDiffOn ℝ ∞ A U → YMEquation m t A →
    ∀ x ∈ U, ∀ R, FirstBound A x R → ‖covDiv m t A p d x‖ ≤ C * cost A x R := by
  have h := ((estimated_error (r := r) m p d).sub (estimated_error m d p)).add
    (Estimated.sum fun i => Estimated.sum fun k =>
      Estimated.smul ((controlled_weight m i k).partialDeriv i) (estimated_first k p d))
  obtain ⟨C,hC,b⟩ := h
  refine ⟨C,hC,fun t A hA ym x hx R hR => ?_⟩
  rw [covDiv,rough_eq hA ym hx]
  exact b t A x hx R hR

open scoped Matrix
def pairing (M N : Mat r) := ∑ u, ∑ v, ⟪M u v,N u v⟫_ℝ

lemma pairing_symm (M N : Mat r) : pairing M N = pairing N M := by
  unfold pairing
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

lemma pairing_trace (M N : Mat r) : pairing M N = (Mᴴ * N).trace.re := by
  unfold pairing
  rw [Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,real_inner_eq_re_inner ℂ,RCLike.inner_apply',starRingEnd_apply]
  rfl

lemma pairing_ad {a : Mat r} (ha : aᴴ = -a) (M N : Mat r) :
    pairing M (a * N - N * a) + pairing (a * M - M * a) N = 0 := by
  rw [pairing_trace,pairing_trace,← Complex.add_re,← Matrix.trace_add]
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ha]
  simp only [mul_sub,sub_mul,mul_neg,neg_mul,Matrix.mul_assoc,Matrix.trace_add,
    Matrix.trace_sub,Matrix.trace_neg]
  rw [← Matrix.mul_assoc Mᴴ N a,Matrix.trace_mul_comm (Mᴴ * N) a]
  simp

def pairL : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (show Mat r →ₗ[ℝ] Mat r →ₗ[ℝ] ℝ from
    { toFun := fun M => {
        toFun := pairing M
        map_add' := by intros; simp [pairing,inner_add_right,Finset.sum_add_distrib]
        map_smul' := by intros; simp only [pairing,Matrix.smul_apply,real_inner_smul_right,Finset.mul_sum,RingHom.id_apply,smul_eq_mul] }
      map_add' := by intros; ext; simp [pairing,inner_add_left,Finset.sum_add_distrib]
      map_smul' := by
        intro c P
        ext Q
        change pairing (c • P) Q = c * pairing P Q
        simp only [pairing,Matrix.smul_apply,real_inner_smul_left,Finset.mul_sum] }))

lemma pair_smooth {a b : X → Mat r} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun y => pairing (a y) (b y)) U :=
  (pairL.contDiff.comp_contDiffOn ha).clm_apply hb

/-- Skew-Hermitian connection matrices make the commutator contributions cancel under the real trace pairing. -/
lemma pd_pair {a b : X → Mat r} (hA : PotentialOn G ball A)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (hx : x ∈ U) (i : D) :
    pd i (fun y => pairing (a y) (b y)) x =
    pairing (a x) (cov A i b x) + pairing (cov A i a x) (b x) := by
  have e : pd i (fun y => pairing (a y) (b y)) x =
      pairL (a x) (pd i b x) + pairL (pd i a x) (b x) :=
    congrArg (fun L : X →L[ℝ] ℝ => L (vec i))
      (((pairL.hasFDerivAt.comp x (atBall ha hx).hasFDerivAt).clm_apply
        (atBall hb hx).hasFDerivAt).fderiv)
  have skew : (coeff A i x)ᴴ = -coeff A i x := Support.GaugeOpen.skew G (hA.2 x hx _)
  have z := pairing_ad skew (a x) (b x)
  change pairL (a x) (coeff A i x * b x - b x * coeff A i x) + pairL (coeff A i x * a x - a x * coeff A i x) (b x) = 0 at z
  rw [e]
  change _ = pairL (a x) (cov A i b x) + pairL (cov A i a x) (b x)
  simp only [cov,map_add,add_apply]
  linarith

def matFlux (m : Metrics T) (t : T) (A : X → One r) (p d i : D) (x : X) :=
  ∑ k, weight m t i k x • cov A k (curv A p d) x

lemma matFlux_smooth (m : Metrics T) (t : T) (hA : ContDiffOn ℝ ∞ A U) (p d i : D) :
    ContDiffOn ℝ ∞ (matFlux m t A p d i) U :=
  ContDiffOn.sum fun k _ =>
    (weight_smooth m t i k).smul (cov_smooth hA (fieldSmooth hA p d) k)

lemma matFlux_div (m : Metrics T) (t : T) (hA : ContDiffOn ℝ ∞ A U)
    (hx : x ∈ U) (p d : D) :
    (∑ i, cov A i (matFlux m t A p d i) x) = covDiv m t A p d x := by
  rw [covDiv,rough,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  have h (k) := cov_smooth hA (f := curv A p d) (fieldSmooth hA p d) k
  have hf (k) := (weight_smooth m t i k).smul (h k)
  refine (cov_sum A i (f := fun k y => weight m t i k y • cov A k (curv A p d) y) hf hx).trans ?_
  exact Finset.sum_congr rfl fun k _ => cov_smul A i (weight_smooth m t i k) (h k) hx

lemma pd_sum {ι : Type} [Fintype ι] {f : ι → X → ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U) (hx : x ∈ U) (i : D) :
    pd i (fun y => ∑ j, f j y) x = ∑ j, pd i (f j) x := by
  unfold pd
  rw [fderiv_fun_sum (fun j _ => atBall (hf j) hx),sum_apply]

lemma div_sum (m : Metrics T) (t : T) {ι : Type} [Fintype ι] {f : ι → X → ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U) (hx : x ∈ U) :
    divergence m t (fun y => ∑ j, f j y) x = ∑ j, divergence m t (f j) x := by
  have eq (i) (y) (hy : y ∈ U) : scalarFlux m t (fun z => ∑ j, f j z) i y =
      ∑ j, scalarFlux m t (f j) i y := by
    simp only [scalarFlux,pd_sum hf hy,Finset.mul_sum]
    rw [Finset.sum_comm]
  unfold divergence
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (pd_local hx (eq i) i).trans (pd_sum (f := fun j => scalarFlux m t (f j) i)
    (fun j => scalarFlux_smooth m t (hf j) i) hx i)

def dirichlet (m : Metrics T) (t : T) (x : X) (v : D → Mat r) :=
  ∑ i, pairing (v i) (∑ k, weight m t i k x • v k)

def pieceSq (A : X → One r) (p d : D) (x : X) :=
  pairing (curv A p d x) (curv A p d x)

lemma piece_div (m : Metrics T) (t : T) (hA : PotentialOn G ball A)
    (hx : x ∈ U) (p d : D) :
    divergence m t (pieceSq A p d) x =
    2 * (pairing (curv A p d x) (covDiv m t A p d x) +
      dirichlet m t x (fun i => cov A i (curv A p d) x)) := by
  have h : ContDiffOn ℝ ∞ (curv A p d) U := fieldSmooth hA.1 p d
  have e (i : D) (y) (hy : y ∈ U) : scalarFlux m t (pieceSq A p d) i y =
      2 * pairing (curv A p d y) (matFlux m t A p d i y) := by
    change (∑ k, weight m t i k y * pd k (fun z => pairing (curv A p d z) (curv A p d z)) y) =
      2 * pairL (curv A p d y) (∑ k, weight m t i k y • cov A k (curv A p d) y)
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_pair hA h h hy,pairing_symm (cov A k (curv A p d) y),map_smul,smul_eq_mul]
    change _ = 2 * (weight m t i k y * pairing (curv A p d y) (cov A k (curv A p d) y))
    ring
  rw [← matFlux_div m t hA.1 hx]
  change (∑ i, pd i (scalarFlux m t (pieceSq A p d) i) x) =
    2 * (pairL (curv A p d x) (∑ i, cov A i (matFlux m t A p d i) x) +
      ∑ i, pairing (cov A i (curv A p d) x) (matFlux m t A p d i x))
  rw [map_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_local hx (e i) i]
  have hg := matFlux_smooth m t hA.1 p d i
  let b := fun z => pairing (curv A p d z) (matFlux m t A p d i z)
  have hd : pd i (fun z => 2 * b z) x = 2 * pd i b x := by
    unfold pd
    rw [fderiv_const_mul (show DifferentiableAt ℝ b x from atBall (pair_smooth h hg) hx)]
    rfl
  exact hd.trans (congrArg (fun a : ℝ => 2 * a) (pd_pair hA h hg hx i))

def EllipticAt (m : Metrics T) (t : T) (x : X) (c : ℝ) : Prop :=
  ∀ v : D → ℝ, c * (∑ i, v i ^ 2) ≤
    ∑ i, v i * ∑ k, weight m t i k x * v k

lemma uniform_elliptic [CompactSpace T] (m : Metrics T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, ∀ x ∈ U, EllipticAt m t x c := by
  obtain ⟨c,hc,h⟩ := metric_lower m
  refine ⟨c,hc,fun t x hx v => ?_⟩
  have e := h t x (Metric.ball_subset_closedBall hx) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,coefficient,Matrix.ofLp_toEuclideanCLM] at e
  simpa only [WithLp.ofLp_toLp,star_trivial,dotProduct,Matrix.mulVec,weight,sq] using e

lemma complex_elliptic {m : Metrics T} {t : T} {c : ℝ} (h : EllipticAt m t x c)
    (v : D → ℂ) :
    c * (∑ i, ‖v i‖ ^ 2) ≤ ∑ i, ⟪v i, ∑ k, weight m t i k x • v k⟫_ℝ := by
  have a := h fun i => (v i).re
  have b := h fun i => (v i).im
  simp only [Complex.sq_norm,Complex.normSq_apply,← sq,Finset.sum_add_distrib,mul_add]
  refine (add_le_add a b).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.re_sum,Complex.im_sum,mul_comm]

def gradSq (v : D → Mat r) := ∑ u, ∑ w, ∑ i, ‖v i u w‖^2

lemma gradSq_nn (v : D → Mat r) : 0 ≤ gradSq v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dirichlet_lower {m : Metrics T} {t : T} {c : ℝ} (h : EllipticAt m t x c)
    (v : D → Mat r) : c * gradSq v ≤ dirichlet m t x v := by
  unfold gradSq dirichlet pairing
  simp only [Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  simpa only [Finset.mul_sum] using complex_elliptic h (fun i => v i u w)

def derivs (A : X → One r) (x : X) (p d i : D) := cov A i (curv A p d) x
def kinetic (A : X → One r) (x : X) := ∑ p, ∑ d, gradSq (derivs A x p d)

lemma kinetic_nn (A : X → One r) (x : X) : 0 ≤ kinetic A x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gradSq_nn _

lemma first_kinetic (A : X → One r) (x : X) : FirstBound A x (Real.sqrt (kinetic A x)) := by
  refine ⟨Real.sqrt_nonneg _,fun i p d => (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr ?_⟩
  intro u w
  rw [← Real.sqrt_sq (norm_nonneg (cov A i (curv A p d) x u w))]
  apply Real.sqrt_le_sqrt
  unfold kinetic gradSq
  exact le_trans (Finset.single_le_sum (f := fun j => ‖derivs A x p d j u w‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    (le_trans (Finset.single_le_sum (f := fun b => ∑ j, ‖derivs A x p d j u b‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ w))
      (le_trans (Finset.single_le_sum (f := fun a => ∑ b, ∑ j, ‖derivs A x p d j a b‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ u))
        (le_trans (Finset.single_le_sum (f := fun l => gradSq (derivs A x p l))
          (fun _ _ => gradSq_nn _) (Finset.mem_univ d))
          (Finset.single_le_sum (f := fun k => ∑ l, gradSq (derivs A x k l))
            (fun _ _ => Finset.sum_nonneg fun _ _ => gradSq_nn _) (Finset.mem_univ p)))))

lemma square_sum (A : X → One r) :
    square A = fun y => ∑ p, ∑ d, pieceSq A p d y := by
  funext y
  simp only [square,Slot,Fintype.sum_prod_type,pieceSq,pairing,real_inner_self_eq_norm_sq,
    entry,curv]

lemma square_div (m : Metrics T) (t : T) (hA : PotentialOn G ball A)
    (hx : x ∈ U) :
    divergence m t (square A) x =
    ∑ p, ∑ d, 2 * (pairing (curv A p d x) (covDiv m t A p d x) +
      dirichlet m t x (derivs A x p d)) := by
  have h (p d) : ContDiffOn ℝ ∞ (pieceSq A p d) U :=
    pair_smooth (fieldSmooth hA.1 p d) (fieldSmooth hA.1 p d)
  have g (p) : ContDiffOn ℝ ∞ (fun y => ∑ d, pieceSq A p d y) U :=
    ContDiffOn.sum fun d _ => h p d
  rw [square_sum,div_sum m t (f := fun p y => ∑ d, pieceSq A p d y) g hx]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [div_sum m t (h p) hx]
  exact Finset.sum_congr rfl fun d _ => piece_div m t hA hx p d

/-- Keep the coercive derivative term until it can absorb the mixed term in the curvature inequality. -/
lemma scalar_estimate [CompactSpace T] (m : Metrics T) (G : StructureGroup r) :
    ∃ c L : ℝ, 0 < c ∧ 0 ≤ L ∧ ∀ t A, PotentialOn G ball A → YMEquation m t A →
      ∀ x ∈ U, -divergence m t (square A) x + 2 * c * kinetic A x ≤
        L * Real.sqrt (square A x) * cost A x (Real.sqrt (kinetic A x)) := by
  obtain ⟨c,hc,h⟩ := uniform_elliptic m
  choose C hC H using covDiv_bound m r
  let B := ‖(pairL : Mat r →L[ℝ] Mat r →L[ℝ] ℝ)‖
  have b : 0 ≤ B := norm_nonneg (pairL (r := r))
  refine ⟨c,∑ p, ∑ d, 2 * B * C p d,hc,Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) (hC p d),?_⟩
  intro t A hA ym x hx
  rw [square_div m t hA hx]
  unfold kinetic
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun d _ => ?_
  let R := Real.sqrt (kinetic A x)
  have Y := H p d t A hA.1 ym x hx R (first_kinetic A x)
  have D0 := dirichlet_lower (h t x hx) (derivs A x p d)
  have q : -pairing (curv A p d x) (covDiv m t A p d x) ≤
      B * Real.sqrt (square A x) * (C p d * cost A x R) := by
    let P := pairL (curv A p d x) (covDiv m t A p d x)
    refine (neg_le_abs P).trans ?_
    rw [← Real.norm_eq_abs]
    refine (pairL.le_opNorm₂ (curv A p d x) (covDiv m t A p d x)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_curv A x p d) b) Y
      (norm_nonneg _) (by positivity)
  change -(2 * (pairing (curv A p d x) (covDiv m t A p d x) +
    dirichlet m t x (derivs A x p d))) + 2*c*gradSq (derivs A x p d) ≤
    2*B*C p d * Real.sqrt (square A x) * cost A x R
  linarith only [q,D0]

private lemma absorb {c L e k z : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (he : 0 ≤ e) (hk : 0 ≤ k)
    (h : z + 2*c*k ≤ L * Real.sqrt e * (Real.sqrt e + e + Real.sqrt k)) :
    z ≤ (1 + L + L^2/(4*c)) * (1 + Real.sqrt e) * e := by
  have y : L * Real.sqrt e * Real.sqrt k ≤ c*k + L^2/(4*c)*e := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*c by positivity)
    have a := sq_nonneg (2*c*Real.sqrt k - L*Real.sqrt e)
    rw [sub_sq,mul_pow,mul_pow L,Real.sq_sqrt hk,Real.sq_sqrt he] at a
    field_simp
    nlinarith only [a]
  have w : 0 ≤ L^2/(4*c) * (Real.sqrt e * e) := by positivity
  have u := congrArg (fun a => L*a) (Real.sq_sqrt he)
  linarith only [h,y,w,u,he,mul_nonneg (Real.sqrt_nonneg e) he,mul_nonneg hc.le hk]

theorem bochner_estimate [CompactSpace T] (m : Metrics T) (G : StructureGroup r) :
    bochner m G := by
  obtain ⟨c,L,hc,hL,h⟩ := scalar_estimate m G
  refine ⟨1 + L + L^2/(4*c),by positivity,?_⟩
  intro t A hA ym x hx
  exact absorb hc hL (square_nn A x) (kinetic_nn A x) (h t A hA ym x hx)

theorem bound : Specs.IndexGeometry.GEO12.GaugeCurvatureSup.bound :=
  bound_of_scaled fun _ _ _ m _ G => scaled_of_bochner (bochner_estimate m G)

end IndexGeometry.GEO12.GaugeCurvatureSup
