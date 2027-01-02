import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticHolder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DiskDirichlet
import MathGenome.Internal.LinearPDE.P201.Elliptic.SchauderDirichlet
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set Metric
open scoped ContDiff
open P201Specs P201Specs.Elliptic
open P201Specs.Elliptic.NewtonHessian P201Specs.Elliptic.ConstantSchauder
open P201Specs.Elliptic.VariableSchauder P201Specs.Elliptic.SchauderDirichlet
open P201.Elliptic.BallSchauderSolvability
namespace IndexGeometry.GEO12.DiskDirichlet

lemma disk_closure : closure (disk : Set Plane) = D :=
  closure_ball (0 : Plane) (by norm_num : (1 : ℝ) ≠ 0)

lemma density_pos (g : MetricData) {x : Plane} (hx : x ∈ D) : 0 < density g x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (g.positive x hx).det_pos)

lemma density_smooth (g : MetricData) : ContDiffOn ℝ ∞ (density g) D := by
  have hd : ContDiffOn ℝ ∞ (fun x => (g.a x).det) D := by
    simp only [Matrix.det_fin_two]
    exact ((g.smooth 0 0).mul (g.smooth 1 1)).sub ((g.smooth 0 1).mul (g.smooth 1 0))
  exact (hd.sqrt fun x hx => (g.positive x hx).det_pos.ne').inv
    fun x hx => (Real.sqrt_pos.mpr (g.positive x hx).det_pos).ne'

lemma drift_smooth (g : MetricData) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => drift g x j) D := by
  have hd := density_smooth g
  have hu : UniqueDiffOn ℝ D := P201.Elliptic.SchauderDirichlet.uniqueDiffOn_closedBall_pos (0 : Plane) (by norm_num : (0:ℝ) < 1)
  change ContDiffOn ℝ ∞ (fun x => (density g x)⁻¹ *
    ∑ i, firstPartialWithin (fun y => density g y * g.a y i j) D i x) D
  refine (hd.inv fun _ hx => (density_pos g hx).ne').mul ?_
  apply ContDiffOn.sum
  intro i _
  exact (((hd.mul (g.smooth i j)).fderivWithin hu (by simp : ∞ + 1 ≤ ∞))).clm_apply
    contDiffOn_const

lemma holder_of_smooth {α : ℝ} (hα : 0 < α) (h1 : α < 1) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) : IsHolderOn α f D :=
  P201.Elliptic.SchauderRegularity.contDiffOn_holder_compact_convex hα.le h1.le
    (hf.of_le (by simp)) (isCompact_closedBall 0 1) (convex_closedBall 0 1)

lemma uniform (g : MetricData) : ∃ e : ℝ, 0 < e ∧ UniformlyEllipticOn e g.a D := by
  let S := sphere (0 : Plane) 1
  let Q : Plane × Plane → ℝ := fun p =>
    ∑ i, ∑ j, g.a p.1 i j * p.2 i * p.2 j
  have hc : ContinuousOn Q (D ×ˢ S) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have hv (k : Fin 2) : Continuous (fun p : Plane × Plane => p.2 k) :=
      (PiLp.continuous_apply 2 _ k).comp continuous_snd
    exact (((g.smooth i j).continuousOn.comp continuous_fst.continuousOn
      (fun _ hp => hp.1)).mul (hv i).continuousOn).mul (hv j).continuousOn
  have hne : (D ×ˢ S).Nonempty :=
    Set.Nonempty.prod ⟨0, mem_closedBall_self zero_le_one⟩
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
  obtain ⟨p,hp,hmin⟩ := ((isCompact_closedBall (0 : Plane) 1).prod
    (isCompact_sphere (0 : Plane) 1)).exists_isMinOn hne hc
  refine ⟨Q p, ?_, ?_, ?_⟩
  · have hn : p.2.ofLp ≠ 0 := by
      intro he
      have hz : p.2 = 0 := congrArg (WithLp.toLp 2) he
      have h := mem_sphere_zero_iff_norm.mp hp.2
      simp [hz] at h
    have h := (g.positive p.1 hp.1).dotProduct_mulVec_pos hn
    simpa only [Q, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  · intro x hx i j
    simpa using (g.positive x hx).isHermitian.apply j i
  · intro x hx v
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw : ‖v‖⁻¹ • v ∈ S := mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne'])
    have h : Q p ≤ Q (x, ‖v‖⁻¹ • v) := hmin (show (x, ‖v‖⁻¹ • v) ∈ D ×ˢ S from ⟨hx, hw⟩)
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)).trans_eq ?_
    simp only [Q, Finset.sum_mul, PiLp.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    field_simp

theorem solvability : solvabilityType := by
  intro g α hα h1
  obtain ⟨e,he,ha⟩ := uniform g
  have hc : CoefficientsHolderOn α g.a (drift g) 0 D :=
    ⟨fun i j => holder_of_smooth hα h1 (g.smooth i j),
     fun i => holder_of_smooth hα h1 (drift_smooth g i),
     holder_of_smooth hα h1 contDiffOn_const⟩
  let K := coefficientNormOn α g.a (drift g) 0 D
  have hb : Bornology.IsBounded (disk : Set Plane) := isBounded_ball
  have hbd : HasC2HolderBoundary α disk :=
    BallGeometry.ball_hasC2HolderBoundary hα.le h1.le 0 zero_lt_one
  obtain ⟨C,hC,h⟩ := P201.Elliptic.SchauderDirichlet.solvability 1 α hα h1 disk hb hbd
    e (max K 0) he (le_max_right _ _)
  rw [disk_closure] at h
  refine ⟨C,hC,?_⟩
  intro f hf
  obtain ⟨u,hu,hest,huniq⟩ := h g.a (drift g) 0 ha hc (le_max_left _ _)
    (fun _ _ => le_rfl) f (fun _ => 0) hf (isC2HolderUpToOn_zero α D)
  rw [c2HolderUpToNormOn_zero, add_zero] at hest
  exact ⟨u,hu,hest,huniq⟩

open MeasureTheory IndexGeometry.GEO12.EllipticHolder IndexGeometry.GEO12.Support.EllipticHolder

lemma disk_subset : (disk : Set Plane) ⊆ D := ball_subset_closedBall

def reduced (g : MetricData) (f u : Plane → ℝ) (x : Plane) :=
  f x - ∑ i, drift g x i * firstPartial u i x

lemma weak_reduced {α : ℝ} {g : MetricData} {u f : Plane → ℝ}
    (hu : Solution α g f u) : WeakEquation disk g.a u (reduced g f u) := by
  intro φ hφ hk hs
  have h2 : ContDiffOn ℝ 2 u disk := hu.1.1.mono subset_closure
  let ψ (i j : Fin 2) (x : Plane) := g.a x i j * φ x
  have hc (i j) : ContDiff ℝ ∞ (ψ i j) :=
    test_product_smooth ((g.smooth i j).mono disk_subset) hφ hs
  have hK (i j) : HasCompactSupport (ψ i j) := hk.mul_left (f := fun t => g.a t i j)
  have hS (i j) : tsupport (ψ i j) ⊆ (disk : Set Plane) :=
    (tsupport_mul_subset_right (f := fun t => g.a t i j)).trans hs
  let G (i j : Fin 2) (x : Plane) := secondPartial u i j x * ψ i j x
  have hi (i j) : Integrable (G i j) :=
    integrable_test_product (partial_cont (partial_c1 h2 j) i) (hc i j).continuous (hK i j) (hS i j)
  have he : (∫ x, reduced g f u x * φ x) = ∫ x, ∑ i, ∑ j, G i j x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · have h := hu.2.1 x (hs hx)
      simp only [nondivergenceOperator, Pi.zero_apply, zero_mul, add_zero] at h
      rw [reduced, ← h, add_sub_cancel_right]
      simp only [G, ψ, Finset.mul_sum, mul_left_comm, mul_comm]
    · simp [G, ψ, image_eq_zero_of_notMem_tsupport hx]
  rw [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (neg_eq_iff_eq_neg.mp (ibp (partial_c1 h2 j) (hc i j) (hK i j) (hS i j) i).symm)

theorem interior_smooth {α : ℝ} {g : MetricData} {u f : Plane → ℝ}
    (hα : 0 < α) (h1 : α < 1) (hf : ContDiffOn ℝ ∞ f D) (hu : Solution α g f u) :
    ContDiffOn ℝ ∞ u disk := by
  obtain ⟨e,he,ha⟩ := uniform g
  have hl := P201.Elliptic.SchauderRegularity.locallyUniformlyEllipticOn_of_uniform
    (Ω := disk) (a := g.a) he
    ⟨fun x hx => ha.1 x (disk_subset hx), fun x hx => ha.2 x (disk_subset hx)⟩
  have h2 : ContDiffOn ℝ 2 u disk := hu.1.1.mono subset_closure
  have hc : C1Holder α u disk :=
    ⟨h2.of_le (by norm_num), fun i => holder_of_c1 hα h1 (partial_c1 h2 i)⟩
  have H (k : ℕ) : Regular α disk (k+1) u := by
    induction k with
    | zero => exact regular_one hα h1 hc
    | succ k ih =>
      apply gain_two (by decide) hα h1 hl (fun i j => (g.smooth i j).mono disk_subset)
        hc _ (weak_reduced hu)
      exact (regular_smooth h1 (hf.mono disk_subset)).sub
        (regular_sum (fun i x => drift g x i * firstPartial u i x)
          fun i => (regular_smooth h1 ((drift_smooth g i).mono disk_subset)).mul (ih.partial i))
  exact contDiffOn_infty.mpr fun k => (H k).lower.contDiff


abbrev Scalar := Plane → ℝ
abbrev I := Fin 2
def d (i : I) (u : Scalar) := firstPartialWithin u D i
def rot (u : Scalar) : Scalar := fun x => x 0 * d 1 u x - x 1 * d 0 u x
lemma uniqueD : UniqueDiffOn ℝ D :=
  P201.Elliptic.SchauderDirichlet.uniqueDiffOn_closedBall_pos 0 zero_lt_one
lemma d_smooth {u : Scalar} (hu : ContDiffOn ℝ ∞ u D) (i : I) :
    ContDiffOn ℝ ∞ (d i u) D :=
  (hu.fderivWithin uniqueD (by simp)).clm_apply contDiffOn_const

lemma d_interior {x : Plane} (hx : x ∈ disk) (i : I) (u : Scalar) :
    d i u x = firstPartial u i x :=
  firstPartialWithin_eq_of_mem_interior u
    (interior_maximal disk_subset disk.isOpen hx) i

lemma coord_smooth (i : I) : ContDiffOn ℝ ∞ (fun x : Plane => x i) D :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn

lemma rot_trace {u : Scalar} (hu : ContDiffOn ℝ 1 u D)
    (hz : ∀ x ∈ frontier (disk : Set Plane), u x = 0) :
    ∀ x ∈ frontier (disk : Set Plane), rot u x = 0 := by
  have hf : frontier (disk : Set Plane) = sphere (0 : Plane) 1 :=
    frontier_ball _ one_ne_zero
  rw [hf] at hz ⊢
  intro x hx
  let v : Plane := !₂[-x 1, x 0]
  let γ (t : ℝ) := Real.cos t • x + Real.sin t • v
  have hγ : ∀ t, γ t ∈ sphere (0 : Plane) 1 := by
    intro t
    rw [mem_sphere_zero_iff_norm] at hx ⊢
    have he (w : Plane) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h : ‖γ t‖ ^ 2 = 1 := by
      rw [he]
      simp [γ, v, PiLp.smul_apply]
      have hx2 : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← he, hx, one_pow]
      linear_combination (Real.sin t ^ 2 + Real.cos t ^ 2) * hx2 + Real.sin_sq_add_cos_sq t
    nlinarith [norm_nonneg (γ t)]
  have h0 : γ 0 = x := by simp [γ]
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using! (((Real.hasDerivAt_cos 0).smul_const x).add
      ((Real.hasDerivAt_sin 0).smul_const v))
  have ht : MapsTo γ Set.univ D := fun t _ => sphere_subset_closedBall (hγ t)
  have hdu := (hu.differentiableOn one_ne_zero (γ 0) (ht (mem_univ _))).hasFDerivWithinAt
  have hcomp := hdu.comp_hasDerivWithinAt (0 : ℝ) hd.hasDerivWithinAt ht
  rw [hasDerivWithinAt_univ, h0, show u ∘ γ = fun _ => 0 from funext fun t => hz _ (hγ t)] at hcomp
  have h := hcomp.unique (hasDerivAt_const _ _)
  rw [HolderComposition.clm_apply_eq_sum_coordinates, Fin.sum_univ_two] at h
  simp [v] at h
  unfold rot d firstPartialWithin
  linarith

lemma classical_upgrade {α : ℝ} (hα : 0 < α) (h1 : α < 1)
    {g : MetricData} {u f : Scalar} (hf : IsHolderOn α f D)
    (hu : ContDiffOn ℝ 2 u disk) (hc : ContinuousOn u D)
    (he : ∀ x ∈ disk, nondivergenceOperator g.a (drift g) 0 u x = f x)
    (hz : ∀ x ∈ frontier (disk : Set Plane), u x = 0) : IsC2HolderUpToOn α u D := by
  obtain ⟨_,_,hs⟩ := solvability g α hα h1
  obtain ⟨v,hv,_⟩ := hs f hf
  obtain ⟨e,he',ha⟩ := uniform g
  have hcoeff : CoefficientsHolderOn α g.a (drift g) 0 D :=
    ⟨fun i j => holder_of_smooth hα h1 (g.smooth i j),
     fun i => holder_of_smooth hα h1 (drift_smooth g i),
     holder_of_smooth hα h1 contDiffOn_const⟩
  rw [← disk_closure] at ha hcoeff hc ⊢
  have hall := P201.Elliptic.SchauderDirichlet.ellipticCoefficients_of_holder hα he' disk ha hcoeff
  exact isC2HolderUpToOn_congr hv.1
    (P201.Elliptic.SchauderDirichlet.classical_solution_unique (by decide) disk
      isBounded_ball g.a (drift g) 0 f 0 u v hall (fun _ _ => le_rfl) hu hc
      (hv.1.1.mono subset_closure) hv.1.1.continuousOn he hv.2.1 hz hv.2.2)

def Reg (α : ℝ) : ℕ → Scalar → Prop
  | 0, f => IsHolderOn α f D
  | k+1, f => ContDiffOn ℝ 1 f D ∧ Reg α k f ∧ ∀ i, Reg α k (d i f)

variable {α : ℝ} {k : ℕ} {u v : Scalar}

lemma Reg.lower (h : Reg α (k+1) u) : Reg α k u := by rw [Reg] at h; exact h.2.1
lemma Reg.diff (h : Reg α (k+1) u) (i : I) : Reg α k (d i u) := by
  rw [Reg] at h; exact h.2.2 i
lemma Reg.c1 (h : Reg α (k+1) u) : ContDiffOn ℝ 1 u D := by rw [Reg] at h; exact h.1

lemma Reg.congr (h : Reg α k u) (he : EqOn v u D) : Reg α k v := by
  induction k generalizing u v with
  | zero => exact P201.Elliptic.PoissonSchauder.isHolderOn_congr h he
  | succ k ih =>
    rw [Reg]
    refine ⟨h.c1.congr he, ih h.lower he, fun i => ih (h.diff i) ?_⟩
    intro x hx
    unfold d firstPartialWithin
    rw [fderivWithin_congr' he hx]

lemma reg_smooth (hα : 0 < α) (h1 : α < 1) (h : ContDiffOn ℝ ∞ u D) :
    Reg α k u := by
  induction k generalizing u with
  | zero => exact holder_of_smooth hα h1 h
  | succ k ih =>
    rw [Reg]
    exact ⟨h.of_le (by simp), ih h, fun i => ih (d_smooth h i)⟩

lemma Reg.add (hu : Reg α k u) (hv : Reg α k v) : Reg α k (fun x => u x + v x) := by
  induction k generalizing u v with
  | zero => exact isHolderOn_add hu hv
  | succ k ih =>
    rw [Reg]
    refine ⟨hu.c1.add hv.c1, ih hu.lower hv.lower, fun i =>
      (ih (hu.diff i) (hv.diff i)).congr ?_⟩
    intro x hx
    unfold d firstPartialWithin
    rw [fderivWithin_fun_add (uniqueD x hx) (hu.c1.differentiableOn one_ne_zero x hx)
      (hv.c1.differentiableOn one_ne_zero x hx)]
    rfl

lemma Reg.mul (hu : Reg α k u) (hv : Reg α k v) : Reg α k (fun x => u x * v x) := by
  induction k generalizing u v with
  | zero => exact isHolderOn_mul hu hv
  | succ k ih =>
    rw [Reg]
    refine ⟨hu.c1.mul hv.c1, ih hu.lower hv.lower, fun i =>
      ((ih hu.lower (hv.diff i)).add (ih hv.lower (hu.diff i))).congr ?_⟩
    intro x hx
    exact HolderComposition.firstPartialWithin_mul (uniqueD x hx)
      (hu.c1.differentiableOn one_ne_zero x hx) (hv.c1.differentiableOn one_ne_zero x hx) i

lemma Reg.sub (hu : Reg α k u) (hv : Reg α k v) : Reg α k (fun x => u x - v x) := by
  induction k generalizing u v with
  | zero => exact BallC2Complete.isHolderOn_sub hu hv
  | succ k ih =>
    rw [Reg]
    refine ⟨hu.c1.sub hv.c1, ih hu.lower hv.lower, fun i =>
      (ih (hu.diff i) (hv.diff i)).congr ?_⟩
    intro x hx
    unfold d firstPartialWithin
    rw [fderivWithin_fun_sub (uniqueD x hx) (hu.c1.differentiableOn one_ne_zero x hx)
      (hv.c1.differentiableOn one_ne_zero x hx)]
    rfl

lemma Reg.sum (f : I → Scalar) (h : ∀ i, Reg α k (f i)) :
    Reg α k (fun x => ∑ i, f i x) := by
  simp only [Fin.sum_univ_two]
  exact (h 0).add (h 1)

lemma Reg.contDiff (hα : 0 < α) (h : Reg α k u) : ContDiffOn ℝ k u D := by
  induction k generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_of_isHolderOn hα h
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin uniqueD]
    refine ⟨h.c1.differentiableOn one_ne_zero, by simp, ?_⟩
    let e (i : I) := EuclideanSpace.proj (𝕜 := ℝ) (ι := I) i
    have H : ContDiffOn ℝ k (fun x => ∑ i, d i u x • e i) D :=
      ContDiffOn.sum fun i _ => (ih (h.diff i)).smul contDiffOn_const
    apply H.congr
    intro x _
    ext v
    rw [HolderComposition.clm_apply_eq_sum_coordinates (fderivWithin ℝ u D x)]
    simp only [sum_apply, smul_apply]
    rfl

lemma reg_two (hα : 0 < α) (h1 : α < 1) (h : IsC2HolderUpToOn α u D) : Reg α 2 u := by
  obtain ⟨h0,hg⟩ := HolderComposition.lower_order_holder_jets_convex hα.le h1.le
    (convex_closedBall 0 1) uniqueD h
  have hc : ContDiffOn ℝ 1 u D := h.1.of_le (by norm_num)
  simp only [Reg]
  exact ⟨hc, ⟨hc,h0,hg⟩, fun i =>
    ⟨(h.1.fderivWithin uniqueD (by norm_num)).clm_apply contDiffOn_const,
      hg i, fun j => h.2.2.2 j i⟩⟩

abbrev IntSmooth (u : Scalar) := ContDiffOn ℝ ∞ u disk
lemma IntSmooth.dif (hu : IntSmooth u) (i : I) : IntSmooth (d i u) :=
  (((hu.fderiv_of_isOpen disk.isOpen (by simp : ∞ + 1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := coordinate 2 i)))).congr (fun _ hx => d_interior hx i u)

def X (i : I) : Scalar := fun x => x i
lemma smX (i : I) : IntSmooth (X i) := (coord_smooth i).mono disk_subset
lemma IntSmooth.angular (hu : IntSmooth u) : IntSmooth (rot u) :=
  ((smX 0).mul (hu.dif 1)).sub ((smX 1).mul (hu.dif 0))

variable {x : Plane}
lemma d_congr (h : EqOn u v (disk : Set Plane)) (hx : x ∈ disk) (i : I) :
    d i u x = d i v x := by
  rw [d_interior hx, d_interior hx, firstPartial, firstPartial,
    (h.eventuallyEq_of_mem (disk.isOpen.mem_nhds hx)).fderiv_eq]

lemma IntSmooth.da (hu : IntSmooth u) (hx : x ∈ disk) : DifferentiableAt ℝ u x :=
  (hu.contDiffAt (disk.isOpen.mem_nhds hx)).differentiableAt (by simp)

lemma d_mul (hx : x ∈ disk) (hu : IntSmooth u) (hv : IntSmooth v) (i : I) :
    d i (fun y => u y * v y) x = u x * d i v x + v x * d i u x :=
  HolderComposition.firstPartialWithin_mul (uniqueD x (disk_subset hx))
    (hu.da hx).differentiableWithinAt (hv.da hx).differentiableWithinAt i

lemma d_sub (hx : x ∈ disk) (hu : IntSmooth u) (hv : IntSmooth v) (i : I) :
    d i (fun y => u y - v y) x = d i u x - d i v x := by
  simp only [d_interior hx, firstPartial, fderiv_fun_sub (hu.da hx) (hv.da hx)]
  rfl

lemma d_add (hx : x ∈ disk) (hu : IntSmooth u) (hv : IntSmooth v) (i : I) :
    d i (fun y => u y + v y) x = d i u x + d i v x := by
  simp only [d_interior hx, firstPartial, fderiv_fun_add (hu.da hx) (hv.da hx)]
  rfl

lemma d_X (hx : x ∈ disk) (i j : I) :
    d i (X j) x = coordinate 2 i j := by
  rw [d_interior hx, firstPartial]
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := I) j) x _ = _
  rw [ContinuousLinearMap.fderiv]
  rfl

lemma d_comm (hx : x ∈ disk) (hu : IntSmooth u) (i j : I) :
    d i (d j u) x = d j (d i u) x := by
  have h (i j : I) : d i (d j u) x = secondPartial u i j x :=
    secondPartialWithin_eq_of_mem_interior u (interior_maximal disk_subset disk.isOpen hx) i j
  rw [h,h]
  exact P201.Elliptic.VariableSchauder.secondPartial_comm
    ((hu.of_le (by simp)).contDiffAt (disk.isOpen.mem_nhds hx)) i j

def bracket (i : I) (u : Scalar) : Scalar := fun x =>
  coordinate 2 i 0 * d 1 u x - coordinate 2 i 1 * d 0 u x
lemma d_rot (hx : x ∈ disk) (hu : IntSmooth u) (i : I) :
    d i (rot u) x = rot (d i u) x + bracket i u x := by
  change d i (fun y => X 0 y * d 1 u y - X 1 y * d 0 u y) x = _
  rw [d_sub hx ((smX 0).mul (hu.dif 1)) ((smX 1).mul (hu.dif 0)),
    d_mul hx (smX 0) (hu.dif 1), d_mul hx (smX 1) (hu.dif 0),
    d_X hx, d_X hx, d_comm hx hu i 1, d_comm hx hu i 0]
  unfold rot bracket X
  ring

lemma IntSmooth.br (hu : IntSmooth u) (i : I) : IntSmooth (bracket i u) :=
  (contDiffOn_const.mul (hu.dif 1)).sub (contDiffOn_const.mul (hu.dif 0))

lemma dd_rot (hx : x ∈ disk) (hu : IntSmooth u) (i j : I) :
    d i (d j (rot u)) x =
      rot (d i (d j u)) x + bracket i (d j u) x + d i (bracket j u) x := by
  rw [d_congr (v := fun y => rot (d j u) y + bracket j u y)
    (fun _ hy => d_rot hy hu j) hx i, d_add hx (hu.dif j).angular (hu.br j),
    d_rot hx (hu.dif j)]

lemma rot_mul (hx : x ∈ disk) (hu : IntSmooth u) (hv : IntSmooth v) :
    rot (fun y => u y * v y) x = rot u x * v x + u x * rot v x := by
  simp only [rot, d_mul hx hu hv]
  ring

lemma rot_add (hx : x ∈ disk) (hu : IntSmooth u) (hv : IntSmooth v) :
    rot (fun y => u y + v y) x = rot u x + rot v x := by
  simp only [rot, d_add hx hu hv]
  ring

lemma rot_sum (hx : x ∈ disk) (w : I → Scalar) (h : ∀ i, IntSmooth (w i)) :
    rot (fun y => ∑ i, w i y) x = ∑ i, rot (w i) x := by
  simp only [Fin.sum_univ_two]
  exact rot_add hx (h 0) (h 1)

variable (g : MetricData)
def A (i j : I) : Scalar := fun x => g.a x i j
def B (i : I) : Scalar := fun x => drift g x i
lemma smA (i j : I) : IntSmooth (A g i j) := (g.smooth i j).mono disk_subset
lemma smB (i : I) : IntSmooth (B g i) := (drift_smooth g i).mono disk_subset

def L (u : Scalar) : Scalar := fun x =>
  (∑ i, ∑ j, A g i j x * d i (d j u) x) + ∑ i, B g i x * d i u x

lemma L_eq (hx : x ∈ disk) (u : Scalar) :
    L g u x = nondivergenceOperator g.a (drift g) 0 u x := by
  have h (i j : I) : d i (d j u) x = secondPartial u i j x :=
    secondPartialWithin_eq_of_mem_interior u (interior_maximal disk_subset disk.isOpen hx) i j
  simp only [L, h, d_interior hx, A, B, nondivergenceOperator, Pi.zero_apply, zero_mul, add_zero]

def correction (u : Scalar) : Scalar := fun x =>
  (∑ i, ∑ j, (A g i j x * (bracket i (d j u) x + d i (bracket j u) x) -
    rot (A g i j) x * d i (d j u) x)) +
  (∑ i, (B g i x * bracket i u x - rot (B g i) x * d i u x))

lemma commutator (hx : x ∈ disk) (hu : IntSmooth u) :
    L g (rot u) x = rot (L g u) x + correction g u x := by
  let w (i j : I) : Scalar := fun y => A g i j y * d i (d j u) y
  let z (i : I) : Scalar := fun y => B g i y * d i u y
  have hw (i j) : IntSmooth (w i j) := (smA g i j).mul ((hu.dif j).dif i)
  have hz (i) : IntSmooth (z i) := (smB g i).mul (hu.dif i)
  let W (i : I) : Scalar := fun y => ∑ j, w i j y
  have hW (i) : IntSmooth (W i) := ContDiffOn.sum fun j _ => hw i j
  have e : rot (L g u) x = (∑ i, ∑ j, rot (w i j) x) + ∑ i, rot (z i) x := by
    change rot (fun y => (∑ i, W i y) + ∑ i, z i y) x = _
    rw [rot_add hx (ContDiffOn.sum fun i _ => hW i) (ContDiffOn.sum fun i _ => hz i),
      rot_sum hx W hW, rot_sum hx z hz]
    simp only [W, rot_sum hx _ (hw _)]
  rw [e, correction, L, add_add_add_comm]
  congr 1
  · rw [← Finset.sum_add_distrib (s := Finset.univ) (f := fun i => ∑ j, rot (w i j) x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold w
    rw [dd_rot hx hu, rot_mul hx (smA g i j) ((hu.dif j).dif i)]
    ring
  · rw [← Finset.sum_add_distrib (s := Finset.univ) (f := fun i => rot (z i) x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold z
    rw [d_rot hx hu, rot_mul hx (smB g i) (hu.dif i)]
    ring

lemma Reg.angular (hα : 0 < α) (h1 : α < 1) (hu : Reg α (k+1) u) : Reg α k (rot u) :=
  ((reg_smooth hα h1 (coord_smooth 0)).mul (hu.diff 1)).sub
    ((reg_smooth hα h1 (coord_smooth 1)).mul (hu.diff 0))

lemma Reg.br (hα : 0 < α) (h1 : α < 1) (hu : Reg α (k+1) u) (i : I) :
    Reg α k (bracket i u) :=
  ((reg_smooth hα h1 contDiffOn_const).mul (hu.diff 1)).sub
    ((reg_smooth hα h1 contDiffOn_const).mul (hu.diff 0))

lemma reg_correction (hα : 0 < α) (h1 : α < 1) (hu : Reg α (k+2) u) :
    Reg α k (correction g u) := by
  have ha (i j) : Reg α (k+1) (A g i j) := reg_smooth hα h1 (g.smooth i j)
  have hb (i) : Reg α (k+1) (B g i) := reg_smooth hα h1 (drift_smooth g i)
  unfold correction
  apply Reg.add
  · apply Reg.sum
    intro i
    apply Reg.sum
    intro j
    exact ((ha i j).lower.mul (((hu.diff j).br hα h1 i).add ((hu.br hα h1 j).diff i))).sub
      (((ha i j).angular hα h1).mul ((hu.diff j).diff i))
  · apply Reg.sum
    intro i
    exact ((hb i).lower.mul (hu.lower.br hα h1 i)).sub
      (((hb i).angular hα h1).mul (hu.lower.diff i))

lemma Reg.cont (hα : 0 < α) (hu : Reg α k u) : ContinuousOn u D :=
  (hu.contDiff hα).continuousOn

def radial : Scalar := fun x =>
  A g 0 0 x * x 0 * x 0 + (A g 0 1 x + A g 1 0 x) * x 0 * x 1 + A g 1 1 x * x 1 * x 1

lemma radial_smooth : ContDiffOn ℝ ∞ (radial g) D :=
  ((((g.smooth 0 0).mul (coord_smooth 0)).mul (coord_smooth 0)).add
   ((((g.smooth 0 1).add (g.smooth 1 0)).mul (coord_smooth 0)).mul (coord_smooth 1))).add
   (((g.smooth 1 1).mul (coord_smooth 1)).mul (coord_smooth 1))

lemma radial_lower : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ D, e * ‖x‖ ^ 2 ≤ radial g x := by
  obtain ⟨e,he,h⟩ := uniform g
  refine ⟨e,he,fun x hx => (h.2 x hx x).trans_eq ?_⟩
  simp only [Fin.sum_univ_two, radial, A]
  ring

lemma recover (hα : 0 < α) (h1 : α < 1) (hu : IntSmooth u) (hc : ContinuousOn u D)
    (hv : Reg α k v) (he : ∀ x ∈ disk, radial g x * u x = v x) : Reg α k u := by
  let χ : ContDiffBump (0 : Plane) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have hχ : ContDiffOn ℝ ∞ (fun y => u y * χ y) D := by
    apply ContDiff.contDiffOn
    apply test_product_smooth hu χ.contDiff
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change (1:ℝ)/2 < 1; norm_num)
  have hden : ∀ y ∈ D, radial g y + χ y ≠ 0 := by
    obtain ⟨e,he',hl⟩ := radial_lower g
    intro y hy
    have hh := hl y hy
    by_cases h : y = 0
    · subst y
      have hp := χ.pos_of_mem_ball (mem_ball_self χ.rOut_pos)
      simp at hh
      exact (add_pos_of_nonneg_of_pos hh hp).ne'
    · exact (add_pos_of_pos_of_nonneg ((mul_pos he' (pow_pos (norm_pos_iff.mpr h) 2)).trans_le hh)
        χ.nonneg).ne'
  have hsm : ContDiffOn ℝ ∞ (fun y => (radial g y + χ y)⁻¹) D :=
    ((radial_smooth g).add χ.contDiff.contDiffOn).inv hden
  have heq : EqOn (fun y => radial g y * u y) v D := by
    apply Set.EqOn.of_subset_closure (s := (disk : Set Plane)) he
    all_goals first | exact (radial_smooth g).continuousOn.mul hc | exact hv.cont hα |
      exact disk_subset | rw [disk_closure]
  refine ((hv.add (reg_smooth hα h1 hχ)).mul (reg_smooth hα h1 hsm)).congr ?_
  intro y hy
  dsimp
  rw [← heq hy]
  field_simp [hden y hy]

lemma regain {f : Scalar} (hα : 0 < α) (h1 : α < 1)
    (hu : IntSmooth u) (he : EqOn (L g u) f (disk : Set Plane))
    (hf : Reg α (k+1) f) (hr : Reg α (k+2) u) (ht : Reg α (k+2) (rot u)) :
    Reg α (k+3) u := by
  let T (i : I) : Scalar := fun y => d i (rot u) y - bracket i u y
  let F : Scalar := fun y => f y - ∑ i, B g i y * d i u y
  have hT (i) : Reg α (k+1) (T i) := (ht.diff i).sub (hr.br hα h1 i)
  have hF : Reg α (k+1) F := hf.sub (Reg.sum (fun i y => B g i y * d i u y)
    fun i => (reg_smooth hα h1 (drift_smooth g i)).mul (hr.diff i))
  have hX (i) : Reg α (k+1) (X i) := reg_smooth hα h1 (coord_smooth i)
  have hA (i j) : Reg α (k+1) (A g i j) := reg_smooth hα h1 (g.smooth i j)
  have hb := (hA 0 1).add (hA 1 0)
  have hm := ((hX 0).mul (hT 1)).add ((hX 1).mul (hT 0))
  have h00 := (((hX 0).mul (hX 0)).mul hF).sub ((hb.mul (hX 0)).mul (hT 0))
  have p := h00.sub ((hA 1 1).mul hm)
  have q := ((((hX 0).mul (hX 1)).mul hF).add (((hA 0 0).mul (hX 0)).mul (hT 0))).sub
    (((hA 1 1).mul (hX 1)).mul (hT 1))
  have r := ((((hX 1).mul (hX 1)).mul hF).add ((hA 0 0).mul hm)).add ((hb.mul (hX 1)).mul (hT 1))
  have heF (y : Plane) (hy : y ∈ disk) :
      F y = ∑ i, ∑ j, A g i j y * d i (d j u) y := by
    unfold F
    rw [← he hy, L, add_sub_cancel_right]
  have heT (y : Plane) (hy : y ∈ disk) (i : I) :
      T i y = y 0 * d 1 (d i u) y - y 1 * d 0 (d i u) y := by
    unfold T
    rw [d_rot hy hu i, add_sub_cancel_right]
    rfl
  have H (i j : I) : Reg α (k+1) (d i (d j u)) := by
    have aux {w : Scalar} (hw : Reg α (k+1) w) := recover g hα h1 ((hu.dif j).dif i) (((hr.diff j).diff i).cont hα) hw
    fin_cases i <;> fin_cases j
    · apply aux p
      intro y hy
      change radial g y * d 0 (d 0 u) y = _
      simp only [heF y hy, heT y hy, X, radial, Fin.sum_univ_two, d_comm hy hu 1 0]
      ring
    · apply aux q
      intro y hy
      change radial g y * d 0 (d 1 u) y = _
      simp only [heF y hy, heT y hy, X, radial, Fin.sum_univ_two, d_comm hy hu 1 0]
      ring
    · apply aux q
      intro y hy
      change radial g y * d 1 (d 0 u) y = _
      simp only [heF y hy, heT y hy, X, radial, Fin.sum_univ_two, d_comm hy hu 1 0]
      ring
    · apply aux r
      intro y hy
      change radial g y * d 1 (d 1 u) y = _
      simp only [heF y hy, heT y hy, X, radial, Fin.sum_univ_two, d_comm hy hu 1 0]
      ring
  rw [Reg]
  refine ⟨hr.c1,hr,fun i => ?_⟩
  rw [Reg]
  exact ⟨(hr.diff i).c1,hr.diff i,fun j => H j i⟩

/-- Gain two closed-disk derivatives by differentiating tangentially, then
recovering the normal Hessian from the equation. -/
theorem boundary_gain (hα : 0 < α) (h1 : α < 1) {f : Scalar}
    (hu : IntSmooth u) (hc : ContinuousOn u D)
    (hz : ∀ y ∈ frontier (disk : Set Plane), u y = 0)
    (he : EqOn (L g u) f (disk : Set Plane)) (hf : Reg α k f) : Reg α (k+2) u := by
  induction k generalizing f u with
  | zero =>
    exact reg_two hα h1 (classical_upgrade (g := g) hα h1 hf (hu.of_le (by simp)) hc
      (fun y hy => (L_eq g hy u).symm.trans (he hy)) hz)
  | succ k ih =>
    have hr := ih hu hc hz he hf.lower
    apply regain g hα h1 hu he hf hr
    have hrot : EqOn (L g (rot u)) (fun y => rot f y + correction g u y)
        (disk : Set Plane) := by
      intro y hy
      rw [commutator g hy hu]
      simp only [rot, d_congr he hy]
    exact ih hu.angular ((hr.angular hα h1).cont hα) (rot_trace hr.c1 hz) hrot
      ((hf.angular hα h1).add (reg_correction g hα h1 hr))

theorem smoothness : smoothnessType := by
  intro g α hα h1 f u hf hu
  have hi := interior_smooth hα h1 hf hu
  have hc : ContinuousOn u D := disk_closure ▸ hu.1.1.continuousOn
  have he : EqOn (L g u) f (disk : Set Plane) :=
    fun y hy => (L_eq g hy u).trans (hu.2.1 y hy)
  apply contDiffOn_infty.mpr
  intro n
  have h := boundary_gain g (k := n) hα h1 hi hc hu.2.2 he (reg_smooth hα h1 hf)
  exact h.lower.lower.contDiff hα

end IndexGeometry.GEO12.DiskDirichlet
