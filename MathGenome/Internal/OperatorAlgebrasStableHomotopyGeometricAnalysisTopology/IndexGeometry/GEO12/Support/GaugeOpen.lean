import MathGenome.Internal.FourierSobolev.P102.Sobolev.MeanZeroPoincare
import MathGenome.Internal.FourierSobolev.P102.U4.SlabPoincare
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Calculus.Deriv.Star
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBounds
import MathGenome.Internal.FourierSobolev.P102.U4.ChainProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeOpen
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open MeasureTheory P102.U4 Filter
open scoped NNReal ENNReal ContDiff Matrix Matrix.Norms.L2Operator Topology
open IndexGeometry.GEO12.BoundaryHodge IndexGeometry.GEO12.GaugeBounds
open IndexGeometry.GEO12.GaugeOpen
open IndexGeometry.GEO12.Gauge (Mat StructureGroup)
open IndexGeometry.GEO12.GaugeSpaces (value strength Acts GaugeMap Connection Coeff)
namespace IndexGeometry.GEO12.Support.GaugeOpen
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {T : Type} [TopologicalSpace T] {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def proj (l : Fin (dim r)) : Mat r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := entry l
    map_add' := by
      intro x y
      simp only [entry, Matrix.add_apply]
      split <;> simp
    map_smul' := by
      intro c x
      simp only [entry, Matrix.smul_apply]
      split <;> simp }

def idx (i j : Fin r) (b : Bool) : Fin (dim r) :=
  Fintype.equivFin (Entries r) (i,j,b)

theorem entry_idx (i j : Fin r) (b : Bool) (a : Mat r) :
    entry (idx i j b) a = if b then (a i j).re else (a i j).im := by
  simp [entry,idx]

def unitMat (l : Fin (dim r)) : Mat r :=
  Matrix.of fun i j => ⟨if idx i j true = l then 1 else 0,
    if idx i j false = l then 1 else 0⟩

theorem expand (a : Mat r) : (∑ l, entry l a • unitMat l) = a := by
  ext i j
  apply Complex.ext
  · simp [Matrix.sum_apply,unitMat,mul_ite,entry_idx]
  · simp [Matrix.sum_apply,unitMat,mul_ite,entry_idx]

def constants (r : ℕ) : Bracket (dim r) :=
  fun l u v => proj l (unitMat u * unitMat v - unitMat v * unitMat u)

theorem bracket (l : Fin (dim r)) (a b : Mat r) :
    proj l (a*b-b*a) =
      ∑ u, ∑ v, constants r l u v * (entry u a * entry v b) := by
  have aux : a*b-b*a = ∑ u, ∑ v, (entry u a * entry v b) •
      (unitMat u * unitMat v - unitMat v * unitMat u) := by
    conv => lhs; rw [← expand a, ← expand b]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_sub, smul_smul, smul_smul]
  rw [aux,map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

def weight (r : ℕ) := ∑ l : Fin (dim r), ‖proj l‖

theorem adjoint_estimate (G : StructureGroup r) {g : Mat r} (hg : g ∈ G.carrier)
    (l : Fin (dim r)) (a : Mat r) :
    ‖entry l (gᴴ * a * g)‖ ≤ ‖proj l‖ * ‖a‖ := by
  have hu : g ∈ unitary (Mat r) := G.unitary g hg
  have hv : gᴴ ∈ unitary (Mat r) := G.unitary _ (G.inv g hg)
  have h := (proj l).le_opNorm (gᴴ * a * g)
  rwa [CStarRing.norm_mul_mem_unitary _ hu,CStarRing.norm_mem_unitary_mul _ hv] at h

theorem curvature_estimate {A a : Forms r p} (G : StructureGroup r)
    {g : Coeff ball p r 2} (hg : GaugeMap G g)
    (hc : ∀ i j, ∀ᵐ x ∂μ, strength a i j x = (value g x)ᴴ * strength A i j x * value g x)
    (R : D → D → P201Specs.Lp ℝ ball 2)
    (hR : ∀ i j, ∀ᵐ x ∂μ, R i j x = ‖strength A i j x‖)
    (F : Tensor (dim r) 2)
    (hF : ∀ l i j, ∀ᵐ x ∂μ, F l i j x = entry l (strength a i j x)) :
    curvatureSize F ≤ weight r * (∑ i, ∑ j, ‖R i j‖) := by
  unfold weight curvatureSize
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : ‖F l i j‖ ≤ ‖‖proj l‖ • R i j‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg,hc i j,hR i j,hF l i j,Lp.coeFn_smul ‖proj l‖ (R i j)]
      with x hx he hr hf hs
    rw [hf,he,hs,Pi.smul_apply,hr,norm_smul,norm_norm,norm_norm]
    exact adjoint_estimate G hx _ _
  rwa [norm_smul,norm_norm] at h

theorem system_of_components {m : Metrics T} {t : T} {a : Forms r p}
    {b : Potential (dim r) 2} (hb : Represents a b)
    (F : Tensor (dim r) 2)
    (hF : ∀ l i j, ∀ᵐ x ∂μ, F l i j x = entry l (strength a i j x))
    (d : Curl (dim r) 2) (hd : ∀ l i j, ∀ᵐ x ∂μ,
      sobolevUnderlying (d l i j) x = entry l (strength a i j x -
        (value (a i) x * value (a j) x - value (a j) x * value (a i) x)))
    (ha : ∀ l, Absolute m t (underlying (b l)) (d l, 0)) :
    System m t (constants r) b d F := by
  refine ⟨ha,?_⟩
  intro l i j
  filter_upwards [hF l i j,hd l i j,ae_all_iff.mpr (fun k => hb k i),
    ae_all_iff.mpr (fun k => hb k j)] with x hf h hx hy
  simp only [hx,hy,hf,h,← bracket]
  change proj l _ = proj l (_ - _) + _
  rw [map_sub,sub_add_cancel]

theorem absolute_of_entries {m : Metrics T} {t : T} {a : Forms r p}
    {b : Potential (dim r) 2} (hb : Represents a b) (l : Fin (dim r))
    (d : D → D → Scalar 0 2) (f : D → D → X → ℝ)
    (hd : ∀ i j, (sobolevUnderlying (d i j) : X → ℝ) =ᵐ[μ] f i j)
    (hc : ∀ i j : D, ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ (ball : Set X) →
      (∫ x, f i j x * φ x ∂μ) = ∫ x,
        (entry l (value (a i) x) * partialAt φ j x -
         entry l (value (a j) x) * partialAt φ i x) ∂μ)
    (hz : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ →
      (∫ x, m.density t x * (∑ i, ∑ j, m.inv t x i j *
        entry l (value (a j) x) * partialAt φ i x) ∂μ) = 0) :
    Absolute m t (underlying (b l)) (d,0) := by
  constructor
  · intro i j φ hφ h
    refine Eq.trans (integral_congr_ae ((hd i j).mul EventuallyEq.rfl)) ?_
    refine (hc i j φ hφ h).trans ?_
    apply integral_congr_ae
    filter_upwards [hb l i,hb l j] with x hi hj
    rw [hi,hj]
  · intro φ hφ
    refine Eq.trans ?_ ((hz φ hφ).symm.trans ?_)
    · have h : (sobolevUnderlying (0 : Scalar 0 2) : X → ℝ) =ᵐ[μ] fun _ => 0 :=
        Lp.coeFn_zero ℝ 2 μ
      rw [← integral_zero X ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [h] with x hx
      simp only [hx,mul_zero,zero_mul]
    · apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (hb l)] with x hx
      simp only [hx]

theorem improve {m : Metrics T} {t : T} {η C : ℝ} (hC : 0 < C)
    (bound : Bound m (constants r) 2 η C)
    {b : Potential (dim r) 2} {F : Tensor (dim r) 2} {d : Curl (dim r) 2}
    (hs : System m t (constants r) b d F) (small : size b < η)
    {ρ : ℝ} (hn : 0 ≤ ρ) (hf : curvatureSize F ≤ weight r * ρ)
    (hρ : ρ < η / (4 * C * (weight r + 1))) : size b < η / 2 := by
  have hw : 0 ≤ weight r := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h := (lt_div_iff₀ (by positivity : 0 < 4 * C * (weight r + 1))).mp hρ
  refine (bound t b d F hs b (fun _ _ => EventuallyEq.rfl) small).trans_lt ?_
  nlinarith only [h,mul_le_mul_of_nonneg_left hf hC.le,mul_nonneg hn hC.le]

section Implicit
variable {E L Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Local solvability with control of the resulting pair in any prescribed
neighborhood. E parametrizes connections, L the centered logarithms. -/
theorem localZero (f : E × L → Y) (x : E) (hz : f (x,0) = 0)
    (hd : ContDiffAt ℝ 1 f (x,0))
    (hi : (fderiv ℝ f (x,0) ∘L ContinuousLinearMap.inr ℝ E L).IsInvertible)
    {P : E × L → Prop} (hP : ∀ᶠ z in 𝓝 (x,(0 : L)), P z) :
    ∀ᶠ y in 𝓝 x, ∃ u : L, f (y,u) = 0 ∧ P (y,u) := by
  let u := hd.implicitFunction one_ne_zero hi
  have hu : Tendsto u (𝓝 x) (𝓝 0) := by
    have h := (hd.contDiffAt_implicitFunction one_ne_zero hi).continuousAt.tendsto
    rw [hd.implicitFunction_apply_self one_ne_zero hi] at h
    exact h
  filter_upwards [hd.eventually_apply_implicitFunction one_ne_zero hi,
    (tendsto_id.prodMk_nhds hu).eventually hP] with y hy hp
  exact ⟨u y,hy.trans hz,hp⟩
end Implicit

abbrev Interval := Set.Icc (0 : ℝ) 1
abbrev K := Metric.closedBall (0 : X) 1
local instance : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne

theorem continuousLp (a : Interval → DomainLp ℂ ball p) (f : Interval → X → ℂ)
    (hf : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ K))
    (ha : ∀ s, (a s : X → ℂ) =ᵐ[μ] f s) : Continuous a := by
  have hc : IsCompact ((Set.univ : Set Interval) ×ˢ K) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have h := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hf)
  let z := (memLp_const (μ := μ) (p := p) (1 : ℝ)).toLp _
  apply Metric.continuous_iff.mpr
  intro s ε he
  obtain ⟨δ,hd,H⟩ := h (ε / (‖z‖ + 1)) (by positivity)
  refine ⟨δ,hd,fun t ht => ?_⟩
  rw [dist_eq_norm]
  have h' : ‖a t - a s‖ ≤ ε / (‖z‖ + 1) * ‖z‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (a t) (a s), ha t,ha s,
      (memLp_const (μ := μ) (p := p) (1 : ℝ)).coeFn_toLp,
      ae_restrict_mem ball.isOpen.measurableSet] with x hx ht' hs hz hxb
    have hk : x ∈ K := Metric.ball_subset_closedBall hxb
    have hdist : dist (t,x) (s,x) < δ := by simpa [Prod.dist_eq,hd] using ht
    have HH : dist (f t x) (f s x) < _ :=
      H (t,x) ⟨trivial,hk⟩ (s,x) ⟨trivial,hk⟩ hdist
    change ‖_‖ ≤ _ * ‖z x‖
    change z x = 1 at hz
    rw [hx,Pi.sub_apply,ht',hs,hz,norm_one,mul_one,← dist_eq_norm]
    exact HH.le
  refine h'.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

theorem classicalDerivative (u : Sobolev ℂ ball 1 p) (f : X → ℂ)
    (hf : ContDiffOn ℝ 1 f (ball : Set X))
    (hu : (sobolevUnderlying u : X → ℂ) =ᵐ[μ] f) (i : D) :
    (sobolevDerivative u (firstSobolevIndex i) : X → ℂ) =ᵐ[μ]
      fun x => fderiv ℝ f x (coordinateVector 4 i) := by
  have hl := hf.continuousOn.locallyIntegrableOn (μ := volume) ball.isOpen.measurableSet
  have hc : ContinuousOn (fun x => fderiv ℝ f x (coordinateVector 4 i)) (ball : Set X) :=
    (hf.continuousOn_fderiv_of_isOpen ball.isOpen (by simp)).clm_apply continuousOn_const
  have hd := hc.locallyIntegrableOn (μ := volume) ball.isOpen.measurableSet
  apply (regular_injectivity 4 ℂ ball _ _ (domainLp_locallyIntegrable ball p _) hd).mp
  rw [← sobolev_derivative_distribution ball 1 p u (firstSobolevIndex i),
    (regular_injectivity 4 ℂ ball _ _ (domainLp_locallyIntegrable ball p _) hl).mpr hu]
  exact acl_converse 4 (by decide) ℂ ball i _ _ hl hd (ACL.representative_of_contDiffOn ball i hf)

theorem dilate_mem (s : Interval) {x : X} (hx : x ∈ K) : (s : ℝ) • x ∈ K := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.2.1]
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  exact (mul_le_of_le_one_left (norm_nonneg x) s.2.2).trans hx

theorem dilate_interior (s : Interval) {x : X} (hx : x ∈ (ball : Set X)) :
    (s : ℝ) • x ∈ (ball : Set X) := by
  change _ ∈ Metric.ball (0 : X) 1 at hx ⊢
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.2.1]
  rw [Metric.mem_ball,dist_zero_right] at hx
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.2.2) hx

theorem dilate_derivative (s : Interval) (f : X → ℂ) (hf : ContDiffOn ℝ ∞ f K)
    {x : X} (hx : x ∈ (ball : Set X)) (v : X) :
    fderiv ℝ (fun y => (s : ℝ) • f ((s : ℝ) • y)) x v =
      (s : ℝ) • (fderivWithin ℝ f K ((s : ℝ) • x) ((s : ℝ) • v)) := by
  have hK : K ∈ 𝓝 ((s : ℝ) • x) :=
    mem_of_superset (ball.isOpen.mem_nhds (dilate_interior s hx)) Metric.ball_subset_closedBall
  rw [fderivWithin_of_mem_nhds hK]
  have h := (hf.contDiffAt hK).differentiableAt (by simp)
  have g := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (s : ℝ))
  exact congrArg (fun L : X →L[ℝ] ℂ => L v)
    (((h.hasFDerivAt.comp x g).const_smul (s : ℝ)).fderiv)

theorem dilate_continuous (a : Interval → Sobolev ℂ ball 1 p) (f : X → ℂ)
    (hf : ContDiffOn ℝ ∞ f K)
    (ha : ∀ s, (sobolevUnderlying (a s) : X → ℂ) =ᵐ[μ]
      fun x => (s : ℝ) • f ((s : ℝ) • x)) : Continuous a := by
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
    ⟨0,interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self one_pos)⟩
  have hs : ContinuousOn (fun z : Interval × X => (z.1 : ℝ)) (Set.univ ×ˢ K) :=
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have hd := hs.smul (continuous_snd.continuousOn)
  have hm : Set.MapsTo (fun z : Interval × X => (z.1 : ℝ) • z.2) (Set.univ ×ˢ K) K :=
    fun z hz => dilate_mem z.1 hz.2
  refine continuous_induced_rng.mpr ((PiLp.continuous_toLp 1
    (fun _ : SobolevIndex 4 1 => DomainLp ℂ ball p)).comp
    (f := fun s α => sobolevDerivative (a s) α) (continuous_pi ?_))
  intro α
  change Continuous (fun s => sobolevDerivative (a s) α)
  by_cases h : α.val.card = 0
  · rw [show α = zeroSobolevIndex 4 1 from Subtype.ext (Multiset.card_eq_zero.mp h)]
    exact continuousLp _ (fun s x => (s : ℝ) • f ((s : ℝ) • x)) (hs.smul (hf.continuousOn.comp hd hm)) ha
  obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp (show α.val.card = 1 by have := α.property; omega)
  rw [show α = firstSobolevIndex i from Subtype.ext hi]
  apply continuousLp _ (fun s x => (s : ℝ) •
    (fderivWithin ℝ f K ((s : ℝ) • x) ((s : ℝ) • coordinateVector 4 i)))
  · exact hs.smul ((((contDiffOn_infty_iff_fderivWithin hK).mp hf).2.continuousOn.comp
      hd hm).clm_apply (hs.smul (continuousOn_const (c := coordinateVector 4 i))))
  intro s
  have hf1 : ContDiffOn ℝ 1 f K := hf.of_le (by simp)
  have h1 : ContDiffOn ℝ 1 (fun x => (s : ℝ) • f ((s : ℝ) • x)) (ball : Set X) :=
    (contDiffOn_const (c := (s : ℝ))).smul (hf1.comp ((contDiffOn_const (c := (s : ℝ))).smul contDiffOn_id)
      fun x hx => dilate_mem s (Metric.ball_subset_closedBall hx))
  refine (classicalDerivative _ _ h1 (ha s) i).trans ?_
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  exact dilate_derivative s f hf hx _

theorem path_continuous {A : Interval → Forms r p} (h : Dilated A) : Continuous A := by
  obtain ⟨f,hf,he⟩ := h
  refine continuous_pi fun i => continuous_pi fun u => continuous_pi fun v => ?_
  apply dilate_continuous _ _ (hf i u v)
  intro s
  filter_upwards [he s i] with x hx
  exact congrArg (fun M : Mat r => M u v) hx

local instance five : Fact (1 ≤ (5 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem entry_square {f : X → Mat r} (hf : GaugeBounds.MR 1 5 f) (l : Fin (dim r)) :
    MemLp (fun x => entry l (f x)) 2 μ := by
  let e := (Fintype.equivFin (Entries r)).symm l
  have h := (hf e.1 e.2.1 e.2.2).mem.mono_exponent (show (2 : ℝ≥0∞) ≤ 5 by norm_num)
  have he (x : X) : entry l (f x) = GaugeBounds.part e.2.2 (f x e.1 e.2.1) := by
    change (if e.2.2 then _ else _) = _
    unfold GaugeBounds.part
    split <;> rfl
  simp_rw [he]
  exact h

def curl (a : Forms r p) (i j : D) (x : X) :=
  strength a i j x - (value (a i) x * value (a j) x - value (a j) x * value (a i) x)

theorem component_eq {m : Metrics T} {t : T} {a : Forms r p} (hc : Coulomb m t a)
    (l : Fin (dim r)) :
    GaugeBounds.Equations m t (fun i x => entry l (value (a i) x))
      (fun i j x => entry l (curl a i j x)) := by
  let e := (Fintype.equivFin (Entries r)).symm l
  have h := GaugeBounds.eqOfStrength (F := strength a) (G := fun _ => 1) hc
    (by intros; simp) e.1 e.2.1 e.2.2
  have he (z : Mat r) : entry l z = GaugeBounds.part e.2.2 (z e.1 e.2.1) := by
    change (if e.2.2 then _ else _) = _
    unfold GaugeBounds.part
    split <;> rfl
  simp_rw [he]
  simpa only [GaugeBounds.curlRhs,Matrix.conjTranspose_one,one_mul,mul_one,curl] using h

theorem margin : Specs.IndexGeometry.GEO12.GaugeOpen.margin := by
  intro T _ _ m r G
  have hm : GaugeBounds.Mixed 2 := by
    have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    simpa using GaugeBounds.mixed 2 (by norm_num) (by norm_num)
  obtain ⟨C,δ,hC,hδ,h⟩ := GaugeBounds.singleBound m (constants r) (by norm_num) (by norm_num) hm
  refine ⟨δ,hδ,?_⟩
  intro η hη hδ'
  have hw : 0 ≤ weight r := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨η / (4 * C * (weight r + 1)),by positivity,?_⟩
  intro t p _ _ _ A a _ _ hsmall hp b hb hsize
  obtain ⟨⟨g,hg,_,ha⟩,hs,hc⟩ := hp
  obtain ⟨R,hR,hρ⟩ := hsmall
  have HF (l : Fin (dim r)) (i j : D) := entry_square (GaugeBounds.smoothStrength (k := 0) hs i j) l
  let F : Tensor (dim r) 2 := fun l i j => (HF l i j).toLp _
  have hF (l : Fin (dim r)) (i j : D) :
      ∀ᵐ x ∂μ, F l i j x = entry l (strength a i j x) := (HF l i j).coeFn_toLp
  have hc' (i j : D) : GaugeBounds.MR 1 5 (curl a i j) := by
    have h1 (k : D) := GaugeBounds.smoothMatrixRegular (k := 1) (hs k)
    have h2 (u v : D) := GaugeBounds.matMul (k := 0) (by norm_num) (by norm_num) (h1 u) (h1 v)
    exact GaugeBounds.matSub (GaugeBounds.smoothStrength (k := 0) hs i j)
      (GaugeBounds.matSub (h2 i j) (h2 j i))
  choose d hd using fun (l : Fin (dim r)) (i j : D) =>
    GaugeBounds.regularZero (entry_square (hc' i j) l)
  have ha' (l : Fin (dim r)) := absolute_of_entries (m := m) (t := t) hb l (d l) _ (hd l)
    (component_eq hc l).1 (component_eq hc l).2
  have sys := system_of_components (m := m) (t := t) hb F hF d hd ha'
  exact improve hC (h η hδ') sys hsize
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (curvature_estimate G hg (GaugeBounds.covariance hg ha) R hR F hF) hρ

theorem lowerComponent (hp : 2 ≤ p) (b : Bool) :
    ∃ L : Sobolev ℂ ball 1 p →L[ℝ] Scalar 1 2, ∀ u,
      (sobolevUnderlying (L u) : X → ℝ) =ᵐ[μ]
        fun x => GaugeBounds.part b (sobolevUnderlying u x) := by
  let Q := (GaugeBounds.part b).compLpL p μ ∘L
    (sobolevUnderlyingCLM (𝕜 := ℂ) ball 1 p).restrictScalars ℝ
  let J := sobolevUnderlyingCLM (𝕜 := ℝ) ball 1 2
  have eq (u : Sobolev ℂ ball 1 p) : (Q u : X → ℝ) =ᵐ[μ]
      fun x => GaugeBounds.part b (sobolevUnderlying u x) :=
    (GaugeBounds.part b).coeFn_compLp _
  have ex (u : Sobolev ℂ ball 1 p) : ∃ v : Scalar 1 2,
      (J v : X → ℝ) =ᵐ[μ] Q u := by
    have h (i : D) := GaugeBounds.partDerivative b u i
    have h' (i : D) : Patches.Derivative ball 2 i
        (fun x => GaugeBounds.part b (sobolevUnderlying u x))
        (fun x => GaugeBounds.part b (firstWeakDerivative u i x)) :=
      ⟨(h i).src.mono_exponent hp,(h i).tgt.mono_exponent hp,(h i).eq⟩
    obtain ⟨w,hw⟩ := GaugeBounds.regDeriv (h' 0).src h'
      (fun i => GaugeBounds.regularZero (h' i).tgt)
    exact ⟨w,hw.trans (eq u).symm⟩
  choose L hL using ex
  have inj : Function.Injective J := sobolevUnderlying_injective ball 1 2
  let S : Sobolev ℂ ball 1 p →ₗ[ℝ] Scalar 1 2 := {
    toFun := L
    map_add' := by
      intro u v
      apply inj
      rw [map_add]
      apply Lp.ext
      refine (hL (u+v)).trans ?_
      rw [map_add]
      exact (Lp.coeFn_add _ _).trans (((hL u).add (hL v)).symm.trans (Lp.coeFn_add _ _).symm)
    map_smul' := by
      intro c u
      apply inj
      simp only [RingHom.id_apply,map_smul]
      apply Lp.ext
      refine (hL (c • u)).trans ?_
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (Q u),Lp.coeFn_smul c (J (L u)),hL u] with x h k he
      rw [h,k,Pi.smul_apply,Pi.smul_apply,he] }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := S) ?_,fun u => (hL u).trans (eq u)⟩
  intro u x y hx hy
  apply inj
  apply Lp.ext
  have hq := tendstoInMeasure_of_tendsto_Lp ((Q.continuous.tendsto x).comp hx)
  have hj := tendstoInMeasure_of_tendsto_Lp ((J.continuous.tendsto y).comp hy)
  exact (tendstoInMeasure_ae_unique (hj.congr_left (fun n => hL (u n))) hq).trans (hL x).symm

theorem coordinates (hp : 2 ≤ p) :
    ∃ B : Forms r p → Potential (dim r) 2, Continuous B ∧ ∀ a, Represents a (B a) := by
  choose L hL using lowerComponent hp
  let e := (Fintype.equivFin (Entries r)).symm
  refine ⟨fun a l i => L (e l).2.2 (a i (e l).1 (e l).2.1),?_,?_⟩
  · exact continuous_pi fun l => continuous_pi fun i =>
      (L _).continuous.comp ((continuous_apply _).comp
        ((continuous_apply _).comp (continuous_apply _)))
  intro a l i
  filter_upwards [hL (e l).2.2 (a i (e l).1 (e l).2.1)] with x hx
  refine hx.trans ?_
  change GaugeBounds.part (e l).2.2 _ = (if (e l).2.2 then _ else _)
  unfold GaugeBounds.part
  split <;> rfl

theorem unique_rep {a : Forms r p} {b c : Potential (dim r) 2}
    (hb : Represents a b) (hc : Represents a c) : b = c := by
  funext l i
  exact sobolevUnderlying_injective ball 1 2 (Lp.ext ((hb l i).trans (hc l i).symm))

theorem continuous_size (n : ℕ) : Continuous (size (n := n) (p := 2)) := by
  unfold size
  fun_prop

abbrev Logs (r : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := Coeff ball p r 2

/-- Use Euclidean volume to choose a complement to constants in the chart.
The weak equation itself uses the Riemannian density. -/
def Centered (u : Logs r p) : Prop :=
  ∀ i j b, (∫ x, GaugeBounds.part b (value u x i j) ∂μ) = 0

theorem centeredSpace (G : StructureGroup r) :
    ∃ L : Submodule ℝ (Logs r p), IsClosed (L : Set (Logs r p)) ∧ ∀ u,
      u ∈ L ↔ (∀ᵐ x ∂μ, value u x ∈ G.lie) ∧ Centered u := by
  obtain ⟨S,hS,hmem⟩ := GaugeLogModel.logSpace (Ω := ball) (p := p) (n := 1) G
    (fun _ _ => ∅)
  let J : Logs r p →L[ℝ] (Fin 1 → Logs r p) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  let B := P102.Sobolev.MeanZeroPoincare.integralLp ball p (𝕜 := ℝ)
  let A := (sobolevUnderlyingCLM (𝕜 := ℂ) ball 2 p).restrictScalars ℝ
  let F (i j : Fin r) (b : Bool) : Logs r p →L[ℝ] ℝ :=
    B ∘L (GaugeBounds.part b).compLpL p μ ∘L A ∘L
      ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i
  have he (u : Logs r p) (i j : Fin r) (b : Bool) :
      F i j b u = ∫ x, GaugeBounds.part b (value u x i j) ∂μ := by
    change P102.Sobolev.MeanZeroPoincare.integralLp ball p
      ((GaugeBounds.part b).compLp (sobolevUnderlying (u i j))) = _
    rw [P102.Sobolev.MeanZeroPoincare.integralLp_eq]
    exact integral_congr_ae ((GaugeBounds.part b).coeFn_compLp _)
  let H := ⨅ i, ⨅ j, ⨅ b, (F i j b).ker
  have hH : IsClosed (H : Set (Logs r p)) := by
    simp only [H,Submodule.coe_iInf]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun b =>
      (F i j b).isClosed_ker
  refine ⟨S.comap J.toLinearMap ⊓ H,(hS.preimage J.continuous).inter hH,?_⟩
  intro u
  change J u ∈ S ∧ u ∈ H ↔ _
  rw [hmem]
  simp only [H,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,he,Centered,
    Set.notMem_empty, false_implies,implies_true,and_true]
  exact and_congr (⟨fun h => h 0,fun h _ => h⟩) Iff.rfl

/-- The Neumann residual can be postcomposed with an inverse on the compatible
space. This avoids requiring an ambient Banach norm on all boundary data. -/
def Linearization (m : Metrics T) (t : T) (G : StructureGroup r)
    (a : Forms r p) (U : Forms r p × Logs r p → Forms r p) : Prop :=
  ∃ L : Submodule ℝ (Logs r p), IsClosed (L : Set (Logs r p)) ∧
    (∀ u, u ∈ L ↔ (∀ᵐ x ∂μ, value u x ∈ G.lie) ∧ Centered u) ∧
    ∃ P : Forms r p →L[ℝ] L,
      (∀ b, Connection G b → (P b = 0 ↔ Coulomb m t b)) ∧
      (fderiv ℝ (fun z : Forms r p × L => P (U (z.1,z.2.val))) (a,0) ∘L
        ContinuousLinearMap.inr ℝ (Forms r p) L).IsInvertible

theorem localCorrection {m : Metrics T} {t : T} {G : StructureGroup r}
    {a : Forms r p} (ha : Connection G a) (hc : Coulomb m t a)
    {U : Forms r p × Logs r p → Forms r p} (hs : ContDiff ℝ ∞ U)
    (hz : U (a,0) = a) (hl : Linearization m t G a U)
    {V : Set (Forms r p)} (hv : V ∈ 𝓝 a)
    (hact : ∀ᶠ u : Logs r p in 𝓝 0, (∀ᵐ x ∂μ, value u x ∈ G.lie) →
      ∀ b, Connection G b → Connection G (U (b,u)) ∧
        ∃ g, GaugeMap G g ∧ Acts b g (U (b,u))) :
    ∀ᶠ b in 𝓝 a, Connection G b →
      ∃ c ∈ V, Coulomb m t c ∧ ∃ g, GaugeMap G g ∧ Acts b g c := by
  obtain ⟨L,hL,lie,P,hP,hi⟩ := hl
  let normL : NormedSpace ℝ ↥L := by infer_instance
  let : CompleteSpace L := hL.completeSpace_coe
  let W := fun z : Forms r p × L => U (z.1,z.2.val)
  let sub : (Forms r p × L) →L[ℝ] Logs r p :=
    L.subtypeL.comp (ContinuousLinearMap.snd ℝ (Forms r p) L)
  have hsub : ContDiff ℝ ∞ sub := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Forms r p × L) (F := Logs r p) sub
  have hW : ContDiff ℝ ∞ W := hs.comp (contDiff_fst.prodMk hsub)
  have hw : W (a,0) = a := hz

  have h₀ : P (W (a,0)) = 0 := by rw [hw]; exact (hP a ha).mpr hc
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by simp)
  have hP1 : ContDiff ℝ 1 P := by exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Forms r p) (F := ↥L) P
  have hd : ContDiffAt ℝ 1 (fun z => P (W z)) (a,0) := (hP1.comp hW1).contDiffAt
  have ht : Tendsto (fun z : Forms r p × L => z.2.val) (𝓝 (a,0)) (𝓝 0) :=
    (L.subtypeL.continuous.comp continuous_snd).tendsto _
  have hv' := (hW.continuous.tendsto (a,0)).eventually (show ∀ᶠ c in 𝓝 (W (a,0)), c ∈ V by
    rw [hw]; exact hv)
  filter_upwards [@localZero (Forms r p) ↥L ↥L _ _ inferInstance _ normL inferInstance _ normL inferInstance (fun z => P (W z)) a h₀ hd hi _ (hv'.and (ht.eventually hact))] with b hb
  intro h
  obtain ⟨u,hu,hv'',hg⟩ := hb
  obtain ⟨hconn,g,hg',hacts⟩ := hg (((lie _).mp u.property).1) b h
  exact ⟨W (b,u),hv'',(hP _ hconn).mp hu,g,hg',hacts⟩

/- The remaining linear PDE assertion, formulated at a smooth Coulomb form.
The logarithms are taken in a local exponential chart. -/
open scoped Matrix.Norms.Operator in
def Slice (m : Metrics T) (G : StructureGroup r) (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) : Prop :=
  ∀ t (a : Forms r p) b, Connection G a → (∀ i, SmoothRep (a i)) → Coulomb m t a →
    Represents a b → size b < δ →
    ∀ (E : Logs r p → Logs r p) (U : Forms r p × Logs r p → Forms r p),
      ContDiff ℝ ∞ E → (∀ v, ∀ᵐ x ∂μ, value (E v) x = NormedSpace.exp (value v x)) →
      ContDiff ℝ ∞ U → (∀ c g, Acts c g (U (c,g))) →
      Linearization m t G a (fun z => U (z.1,E z.2))

theorem nearby [CompactSpace T] {m : Metrics T} {t : T} {G : StructureGroup r}
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hp : 2 < q) (h4 : q < 4)
    {δ η : ℝ} (sl : Slice m G q δ) {A a : Forms r q}
    (hA : Connection G A) (hpair : Pair m t G A a)
    {b : Potential (dim r) 2} (hb : Represents a b) (hs : size b < δ) (hη : size b < η) :
    ∀ᶠ B in 𝓝 A, Connection G B → (∀ i, SmoothRep (B i)) → Admissible m t G B η := by
  obtain ⟨⟨g,hg,_,ha⟩,hsmooth,hc⟩ := hpair
  obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry (0 : X) 1 one_pos
  obtain ⟨o,M,_,U,_,_,hU,ho,_,_,hu,_,ho',_,_,law⟩ :=
    IndexGeometry.GEO12.GaugeSpaces.localGroupAction e ball he q hp h4 r G
  obtain ⟨E,_,hE0,hE,_,hex,hcrit⟩ :=
    IndexGeometry.GEO12.GaugeSpaces.exponentialChart e ball he q hp h4 r G
  have h0 : E 0 = o := by
    apply IndexGeometry.GEO12.GaugeSpaces.coeff_ext
    filter_upwards [hE0,ho] with x hx hy
    exact hx.trans hy.symm
  have heq : U (A,g) = a := (hu A g).unique ha
  have hconn : Connection G a := heq ▸ (law g hg).2.2.2.1 A hA
  have lin := sl t a b hconn hsmooth hc hb hs E U hE hex hU hu
  obtain ⟨D',hd,hD⟩ := coordinates (r := r) (p := q) (by exact_mod_cast hp.le)
  let V := {c | size (D' c) < η}
  have hv : V ∈ 𝓝 a := by
    have H : size (D' a) < η := by rw [unique_rep (hD a) hb]; exact hη
    exact ((continuous_size _).comp hd).continuousAt.eventually (gt_mem_nhds H)
  let W := fun z : Forms r q × Logs r q => U (z.1,E z.2)
  have hw : ContDiff ℝ ∞ W := hU.comp (contDiff_fst.prodMk (hE.comp contDiff_snd))
  have hw0 : W (a,0) = a := by simp only [W,h0,ho']
  have H := localCorrection hconn hc hw hw0 lin hv (by
    filter_upwards [hcrit] with u h
    intro hlie c hca
    have hgu := h.mpr hlie
    exact ⟨(law _ hgu).2.2.2.1 _ hca,E u,hgu,hu _ _⟩)
  have H' : Tendsto (fun B => U (B,g)) (𝓝 A) (𝓝 a) := by
    rw [← heq]
    exact (hU.continuous.comp (continuous_id.prodMk continuous_const)).tendsto A
  filter_upwards [H'.eventually H] with B h
  intro hcB hsB
  obtain ⟨c,hv',hcc,k,hk,hk'⟩ := h ((law g hg).2.2.2.1 B hcB)
  obtain ⟨hm,hm'⟩ := (law g hg).2.2.2.2 k hk
  have act : Acts B (M (g,k)) c := by
    rw [← (hu (U (B,g)) k).unique hk',hm']
    exact hu _ _
  obtain ⟨s₁,s₂⟩ := GaugeBounds.bootstrap T m t q hp h4 r G B c _ hcB hsB hm act hcc
  exact ⟨c,D' c,⟨⟨_,hm,s₁,act⟩,s₂,hcc⟩,hD c,hv'⟩

def UniformSlice : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
    (r : ℕ) (G : StructureGroup r) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))],
    2 < q → q < 4 → ∃ δ : ℝ, 0 < δ ∧ Slice m G q δ

theorem openness_of_slice (hs : UniformSlice) : Specs.IndexGeometry.GEO12.GaugeOpen.openness := by
  intro T _ _ m r G p _ hp h4
  obtain ⟨δ,hδ,sl⟩ := hs T m r G p hp h4
  obtain ⟨δ',hδ',H⟩ := margin T m r G
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  intro η hη hη'
  obtain ⟨ε,hε,hm⟩ := H η hη (le_min_iff.mp hη').2
  refine ⟨ε,hε,?_⟩
  intro t A hpath hc hsmooth hsmall
  have hcont : Continuous A := hpath.elim id path_continuous
  apply isOpen_iff_eventually.mpr
  rintro s ⟨a,b,hpair,hb,hsize⟩
  have hi := hm t p hp h4 (A s) a (hc s) (hsmooth s) (hsmall s) hpair b hb hsize
  have h := nearby hp h4 sl (hc s) hpair hb (hsize.trans_le (le_min_iff.mp hη').1)
    (hi.trans (half_lt_self hη))
  filter_upwards [(hcont.tendsto s).eventually h] with y hy
  exact hy (hc y) (hsmooth y)

end IndexGeometry.GEO12.Support.GaugeOpen

namespace IndexGeometry.GEO12.Support.GaugeOpen
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {T : Type} [TopologicalSpace T] {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
/-- Differentiate an Lᵖ curve by identifying its derivative on pointwise
representatives. The exceptional sets can depend on the parameter. -/
theorem derivative_ae {α : Type} [MeasurableSpace α] {ν : Measure α}
    {f : ℝ → Lp ℂ p ν} {v : Lp ℂ p ν} (hd : HasDerivAt f v 0)
    (F : ℝ → α → ℂ) (hF : ∀ s, (f s : α → ℂ) =ᵐ[ν] F s)
    (w : α → ℂ) (hw : ∀ᵐ x ∂ν, HasDerivAt (fun s => F s x) (w x) 0) :
    (v : α → ℂ) =ᵐ[ν] w := by
  obtain ⟨s,hs,h⟩ := (tendstoInMeasure_of_tendsto_Lp hd.tendsto_slope).exists_seq_tendsto_ae'
  have he (t : ℝ) : ∀ᵐ x ∂ν, slope f 0 t x = slope (fun y => F y x) 0 t := by
    filter_upwards [Lp.coeFn_smul (t-0)⁻¹ (f t - f 0), Lp.coeFn_sub (f t) (f 0),
      hF t,hF 0] with x hx hy ht hz
    rw [slope_def_module,slope_def_module,hx,Pi.smul_apply,hy,Pi.sub_apply,ht,hz]
  filter_upwards [h,hw,ae_all_iff.mpr (fun n => he (s n))] with x hx hy hz
  exact tendsto_nhds_unique (hx.congr hz) (hy.tendsto_slope.comp hs)

theorem skew (G : StructureGroup r) {a : Mat r} (ha : a ∈ G.lie) : aᴴ = -a := by
  obtain ⟨c,h0,hg,hc⟩ := (G.velocity a).mp ha
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h : HasDerivAt (fun s i j => c s i j) (fun i j => a i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hc i j).2
  have d : HasDerivAt c a 0 := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h
  have hd := d.star.mul d
  have he : (fun s => star (c s)) * c = (fun _ => (1 : Mat r)) :=
    funext fun s => (G.unitary _ (hg s)).1
  rw [he,h0,star_one,mul_one,one_mul] at hd
  exact eq_neg_of_add_eq_zero_left (hd.unique (hasDerivAt_const _ _))

theorem infinitesimal (A u v : Mat r) (hu : uᴴ = -u) :
    HasDerivAt (fun t : ℝ => (1 + t • u)ᴴ * A * (1 + t • u) +
      (1 + t • u)ᴴ * (t • v)) (v + (A * u - u * A)) 0 := by
  have h : HasDerivAt (fun t : ℝ => 1 + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add (1 : Mat r)
  have g : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hh := (((h.star.mul_const A).mul h).add (h.star.mul g))
  change star u = -u at hu
  simp only [hu,zero_smul,add_zero,star_one,one_mul,mul_one,mul_zero,
    zero_add,neg_mul] at hh
  rw [sub_eq_add_neg,add_comm v,add_comm (A*u)]
  exact hh

section ActionDerivative
open IndexGeometry.GEO12.GaugeSpaces (I Coeff value Acts)
open private valueSmul valueAdd from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeLogModel
variable {Ω : TopologicalSpace.Opens (Space 4)}
local notation "M" => volume.restrict (Ω : Set (Space 4))

theorem curveEntry {k : ℕ} {g : ℝ → Coeff Ω p r k} {u : Coeff Ω p r k}
    (h : HasDerivAt g u 0) (i j : Fin r) (F : ℝ → Space 4 → ℂ)
    (hF : ∀ s, ∀ᵐ x ∂M, value (g s) x i j = F s x)
    (w : Space 4 → ℂ) (hw : ∀ᵐ x ∂M, HasDerivAt (fun s => F s x) (w x) 0) :
    ∀ᵐ x ∂M, value u x i j = w x := by
  have hij := hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j
  let Q := (sobolevUnderlyingCLM (𝕜 := ℂ) Ω k p).restrictScalars ℝ
  exact derivative_ae (Q.hasFDerivAt.comp_hasDerivAt _ hij) F hF w hw

theorem scalarLine {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : V) :
    HasDerivAt (fun t : ℝ => t • u) u 0 := by
  simpa using (hasDerivAt_id' (0:ℝ)).smul_const u

open scoped Matrix.Norms.Operator in
theorem expCurve (E : Coeff Ω p r 2 → Coeff Ω p r 2) (hE : ContDiff ℝ ∞ E)
    (hex : ∀ v, ∀ᵐ x ∂M, value (E v) x = NormedSpace.exp (value v x)) (u : Coeff Ω p r 2) :
    HasDerivAt (fun s : ℝ => E (s • u)) u 0 := by
  let g := fun s : ℝ => E (s • u)
  have h : DifferentiableAt ℝ g 0 :=
    (hE.differentiable (by simp) _).comp 0 (scalarLine u).differentiableAt
  suffices deriv g 0 = u by
    have d := h.hasDerivAt
    rw [this] at d
    exact d
  funext i j
  apply sobolevUnderlying_injective Ω 2 p
  apply Lp.ext
  refine curveEntry h.hasDerivAt i j
    (fun s x => NormedSpace.exp (s • value u x) i j) ?_ (fun x => value u x i j) ?_
  · intro s
    filter_upwards [hex (s • u),valueSmul s u] with x hx he
    simp only [g,hx,he]
  · filter_upwards with x
    have h' : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • value u x)) (value u x) 0 := by
      simpa using hasDerivAt_exp_smul_const (value u x) (0:ℝ)
    let Q := (Matrix.entryLinearMap ℝ ℂ i j : Mat r →ₗ[ℝ] ℂ).toContinuousLinearMap
    exact Q.hasFDerivAt.comp_hasDerivAt _ h'

def gradLog (u : Coeff Ω p r 2) (i : I) (x : Space 4) : Mat r :=
  Matrix.of fun j k => sobolevDerivative (u j k) (⟨{i}, by simp⟩ : SobolevIndex 4 2) x

theorem gradLog_affine (o u : Coeff Ω p r 2) (s : ℝ) (i : I) :
    ∀ᵐ x ∂M, gradLog (o + s • u) i x = gradLog o i x + s • gradLog u i x := by
  let J (w : Coeff Ω p r 2) (j k : Fin r) :=
    sobolevDerivative (w j k) (⟨{i}, by simp⟩ : SobolevIndex 4 2)
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
    (Lp.coeFn_add (J o j k) (s • J u j k)).and (Lp.coeFn_smul s (J u j k))] with x hx
  apply Matrix.ext
  intro j k
  change (J o j k + s • J u j k) x = J o j k x + s • J u j k x
  rw [(hx j k).1,Pi.add_apply,(hx j k).2,Pi.smul_apply]

def Covariant (a : I → Coeff Ω p r 1) (u : Coeff Ω p r 2)
    (b : I → Coeff Ω p r 1) : Prop :=
  ∀ᵐ x ∂M, ∀ i, value (b i) x = gradLog u i x +
    (value (a i) x * value u x - value u x * value (a i) x)

theorem linearCurve (G : StructureGroup r) (a : I → Coeff Ω p r 1)
    (o u : Coeff Ω p r 2) (ho : ∀ᵐ x ∂M, value o x = 1) (hao : Acts a o a)
    (hu : ∀ᵐ x ∂M, value u x ∈ G.lie)
    {b : ℝ → I → Coeff Ω p r 1} {v : I → Coeff Ω p r 1}
    (hb : ∀ s, Acts a (o + s • u) (b s)) (hd : HasDerivAt b v 0) :
    Covariant a u v := by
  have hg : ∀ᵐ x ∂M, ∀ i, gradLog o i x = 0 := by
    filter_upwards [ho,hao] with x hx ha
    intro i
    have e : value (a i) x = (value o x)ᴴ * value (a i) x * value o x +
        (value o x)ᴴ * gradLog o i x := ha i
    simpa [hx] using e.symm
  have h (i : I) (j k : Fin r) : ∀ᵐ x ∂M, value (v i) x j k =
      (gradLog u i x + (value (a i) x * value u x - value u x * value (a i) x)) j k := by
    refine curveEntry (hasDerivAt_pi.mp hd i) j k
      (fun s x => ((1 + s • value u x)ᴴ * value (a i) x * (1 + s • value u x) +
        (1 + s • value u x)ᴴ * (s • gradLog u i x) : Mat r) j k) ?_ _ ?_
    · intro s
      filter_upwards [hb s,ho,hg,gradLog_affine o u s i,valueAdd o (s • u),valueSmul s u]
        with x hs hx h₀ h₁ h₂ h₃
      have e : value (b s i) x = (value (o + s • u) x)ᴴ * value (a i) x * value (o + s • u) x +
          (value (o + s • u) x)ᴴ * gradLog (o + s • u) i x := hs i
      rw [e,h₁,h₀,h₂,h₃,hx,zero_add]
    · filter_upwards [hu] with x hx
      let Q := (Matrix.entryLinearMap ℝ ℂ j k : Mat r →ₗ[ℝ] ℂ).toContinuousLinearMap
      exact Q.hasFDerivAt.comp_hasDerivAt _ (infinitesimal _ _ _ (skew G hx))
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h i j)]
    with x hx
  exact fun i => Matrix.ext (hx i)

open scoped Matrix.Norms.Operator in
theorem actionCurve (G : StructureGroup r) (a : I → Coeff Ω p r 1)
    (u : Coeff Ω p r 2) (hu : ∀ᵐ x ∂M, value u x ∈ G.lie)
    (E : Coeff Ω p r 2 → Coeff Ω p r 2)
    (U : (I → Coeff Ω p r 1) × Coeff Ω p r 2 → (I → Coeff Ω p r 1))
    (hE : ContDiff ℝ ∞ E)
    (hex : ∀ v, ∀ᵐ x ∂M, value (E v) x = NormedSpace.exp (value v x))
    (hU : ContDiff ℝ ∞ U) (hu' : ∀ c g, Acts c g (U (c,g))) (h0 : U (a,E 0) = a) :
    ∃ b, Covariant a u b ∧ HasDerivAt (fun s : ℝ => U (a,E (s • u))) b 0 := by
  have ho : ∀ᵐ x ∂M, value (E 0) x = 1 := by
    filter_upwards [hex 0, valueSmul 0 u] with x h hx
    rw [zero_smul,zero_smul] at hx
    rw [h,hx,NormedSpace.exp_zero]
  have ha := hu' a (E 0)
  rw [h0] at ha
  have d := (hU.differentiable (by simp) (a,E 0)).hasFDerivAt
  refine ⟨fderiv ℝ U (a,E 0) (0,u),?_,?_⟩
  · have h : HasDerivAt (fun t : ℝ => E 0 + t • u) u 0 := (scalarLine u).const_add _
    exact linearCurve G a _ _ ho ha hu (fun t => hu' a (E 0 + t • u))
      (d.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) a).prodMk h) (by simp))
  · exact d.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) a).prodMk (expCurve E hE hex u))
      (by simp)
end ActionDerivative

local instance : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
section WeakTests

theorem matrixLp :
    ∃ J : Coeff ball p r 1 →L[ℝ] Lp (Mat r) p μ, ∀ a,
      (J a : X → Mat r) =ᵐ[μ] value a := by
  let e := (Fintype.equivFin (Entries r)).symm
  let Q (l : Fin (dim r)) : Coeff ball p r 1 →L[ℝ] Lp ℂ p μ :=
    (sobolevUnderlyingCLM (𝕜 := ℂ) ball 1 p).restrictScalars ℝ ∘L
      ContinuousLinearMap.proj (e l).2.1 ∘L ContinuousLinearMap.proj (e l).1
  let F (l : Fin (dim r)) := (ContinuousLinearMap.toSpanSingleton ℝ (unitMat l)).comp
    (GaugeBounds.part (e l).2.2)
  let J (l : Fin (dim r)) := (F l).compLpL p μ ∘L Q l
  refine ⟨∑ l, J l,fun a => ?_⟩
  have h (l : Fin (dim r)) : ∀ᵐ x ∂μ,
      J l a x = entry l (value a x) • unitMat l := by
    filter_upwards [(F l).coeFn_compLp (Q l a)] with x hx
    refine hx.trans ?_
    change GaugeBounds.part (e l).2.2 _ • unitMat l =
      (if (e l).2.2 then _ else _) • unitMat l
    unfold GaugeBounds.part
    split <;> rfl
  rw [sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun l => J l a),ae_all_iff.mpr h] with x hx he
  exact hx.trans ((Finset.sum_congr rfl fun l _ => he l).trans (expand _))

abbrev Test := {φ : X → ℝ // ContDiff ℝ ∞ φ}

def testWeight (m : Metrics T) (t : T) (φ : Test) (i j : D) (x : X) :=
  m.density t x * m.inv t x i j * partialAt φ.val i x

theorem weight_mem (m : Metrics T) (t : T) (φ : Test) (i j : D) (q : ℝ≥0∞) :
    MemLp (testWeight m t φ i j) q μ := by
  have hc : ContinuousOn (m.density t) K := by
    have hd : ContinuousOn (fun x => (m.inv t x).det) K := by
      simp_rw [Matrix.det_apply']
      exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
        (continuousOn_finsetProd _ fun k _ => (m.smooth t (σ k) k).continuousOn)
    exact hd.sqrt.inv₀ fun x hx => (Real.sqrt_pos.mpr (m.positive t x hx).det_pos).ne'
  have hφ : Continuous (partialAt φ.val i) :=
    (φ.property.continuous_fderiv (by simp)).clm_apply continuous_const
  apply MemLp.mono_exponent _ (le_top : q ≤ ⊤)
  apply GaugeBounds.boundedSmooth
  rw [GaugeBounds.closed_eq]
  exact (hc.mul (m.smooth t i j).continuousOn).mul hφ.continuousOn

def testField (m : Metrics T) (t : T) (φ : Test) (a : D → X → Mat r) (x : X) : Mat r :=
  ∑ i, ∑ j, testWeight m t φ i j x • a j x

def weakTest (m : Metrics T) (t : T) (φ : Test) (a : D → X → Mat r) : Mat r :=
  ∫ x, testField m t φ a x ∂μ

theorem weakCLM (m : Metrics T) (t : T) (φ : Test) :
    ∃ R : Forms r p →L[ℝ] Mat r, ∀ a,
      R a = weakTest m t φ (fun j => value (a j)) ∧
      Integrable (testField m t φ (fun j => value (a j))) μ := by
  obtain ⟨J,hJ⟩ := matrixLp (p := p) (r := r)
  let q := ENNReal.conjExponent p
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let B : ℝ →L[ℝ] Mat r →L[ℝ] Mat r := ContinuousLinearMap.lsmul ℝ ℝ
  let w (i j : D) := (weight_mem m t φ i j q).toLp _
  let F (i j : D) : Forms r p →L[ℝ] Mat r :=
    B.lpPairing μ q p (w i j) ∘L J ∘L ContinuousLinearMap.proj j
  refine ⟨∑ i, ∑ j, F i j,fun a => ?_⟩
  have hi (i j : D) : Integrable (fun x => testWeight m t φ i j x • value (a j) x) μ :=
    memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (weight_mem m t φ i j q)
      ((Lp.memLp (J (a j))).ae_eq (hJ (a j))))
  have hi' (i : D) : Integrable (fun x => ∑ j, testWeight m t φ i j x • value (a j) x) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  refine ⟨?_,integrable_finsetSum _ fun i _ => hi' i⟩
  unfold weakTest testField
  rw [sum_apply,integral_finsetSum _ (fun i _ => hi' i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_apply,integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change B.lpPairing μ q p (w i j) (J (a j)) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(weight_mem m t φ i j q).coeFn_toLp,hJ (a j)] with x hx hy
  change w i j x = _ at hx
  rw [hx,hy]
  rfl

theorem weakTest_entry (m : Metrics T) (t : T) (φ : Test) (a : Forms r p) (u v : Fin r) :
    weakTest m t φ (fun j => value (a j)) u v =
    ∫ x, (m.density t x : ℂ) * (∑ i, ∑ j, (m.inv t x i j : ℂ) *
      value (a j) x u v * (partialAt φ.val i x : ℂ)) ∂μ := by
  let L := (Matrix.entryLinearMap ℝ ℂ u v : Mat r →ₗ[ℝ] ℂ).toContinuousLinearMap
  obtain ⟨_,h⟩ := weakCLM (p := p) (r := r) m t φ
  refine (L.integral_comp_comm (h a).2).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change testField m t φ _ x u v = _
  simp only [testField,Matrix.sum_apply,Matrix.smul_apply,testWeight,Complex.real_smul,
    Complex.ofReal_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem coulomb_iff {m : Metrics T} {t : T} {a : Forms r p} :
    Coulomb m t a ↔ ∀ φ, weakTest m t φ (fun i => value (a i)) = 0 := by
  constructor
  · intro ha φ
    exact Matrix.ext fun i j => (weakTest_entry m t φ a i j).trans (ha i j φ.val φ.property)
  intro h i j φ hφ
  rw [← weakTest_entry m t ⟨φ,hφ⟩ a i j,h]
  rfl

theorem projection (G : StructureGroup r) :
    ∃ π : Mat r →L[ℝ] Mat r, (∀ z, π z ∈ G.lie) ∧ (∀ z ∈ G.lie, π z = z) := by
  obtain ⟨S,hS⟩ := G.lie.exists_isCompl
  exact ⟨(G.lie.projection S hS).toContinuousLinearMap,
    fun z => Submodule.projection_apply_mem hS z,
    fun _ hz => Submodule.projection_apply_of_mem_left hS hz⟩

theorem projection_test (m : Metrics T) (t : T) (φ : Test) {G : StructureGroup r}
    {a : Forms r p} (ha : Connection G a)
    {π : Mat r →L[ℝ] Mat r} (hπ : ∀ z ∈ G.lie, π z = z) :
    π (weakTest m t φ (fun j => value (a j))) = weakTest m t φ (fun j => value (a j)) := by
  obtain ⟨_,h⟩ := weakCLM (p := p) (r := r) m t φ
  refine (π.integral_comp_comm (h a).2).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  exact hπ _ (G.lie.sum_mem fun i _ => G.lie.sum_mem fun j _ => G.lie.smul_mem _ (hx j))

end WeakTests

section Lift
variable {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  {Y : Type} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]

/-- The inverse with compatible right-hand sides is bounded by the
closed graph theorem. No norm on the family of tested quantities is needed. -/
theorem liftTests {ι : Type} (R : ι → E →L[ℝ] Y) (J : L →L[ℝ] E)
    (h : ∀ b, ∃! u, ∀ i, R i (J u) = R i b) :
    ∃ P : E →L[ℝ] L, (∀ b, P b = 0 ↔ ∀ i, R i b = 0) ∧ ∀ u, P (J u) = u := by
  choose P hP using fun b => (h b).exists
  let A : E →ₗ[ℝ] L := {
    toFun := P
    map_add' := by
      intro a b
      exact (h _).unique (hP _) fun i => by rw [map_add,map_add,map_add,hP,hP]
    map_smul' := by
      intro c a
      exact (h _).unique (hP _) fun i => by simp only [RingHom.id_apply,map_smul,hP] }
  have hc : Continuous A := by
    apply A.continuous_of_seq_closed_graph
    intro u x y hx hy
    refine (h x).unique (fun i => ?_) (hP x)
    have h₁ := ((R i).continuous.comp J.continuous).tendsto y |>.comp hy
    have h₂ := ((R i).continuous.tendsto x).comp hx
    exact tendsto_nhds_unique (h₁.congr (fun n => hP (u n) i)) h₂
  refine ⟨⟨A,hc⟩,fun b => ?_,fun u => (h _).unique (hP _) fun _ => rfl⟩
  change P b = 0 ↔ _
  constructor
  · intro hb i
    rw [← hP b i,hb,map_zero,map_zero]
  intro hb
  exact (h _).unique (hP _) fun i => by rw [hb,map_zero,map_zero]

omit [CompleteSpace E] [CompleteSpace L] in
theorem derivative_retraction {a : E} {W : E × L → E} (hW : ContDiff ℝ 1 W)
    (P : E →L[ℝ] L) (hP : ∀ u, P (fderiv ℝ W (a,0) (0,u)) = u) :
    (fderiv ℝ (fun z => P (W z)) (a,0) ∘L ContinuousLinearMap.inr ℝ E L).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.refl ℝ L,?_⟩
  have hd := P.hasFDerivAt.comp (a,0) (hW.differentiable one_ne_zero _).hasFDerivAt
  change _ = fderiv ℝ (P ∘ W) (a,0) ∘L _
  rw [hd.fderiv]
  exact ContinuousLinearMap.ext fun u => (hP u).symm

omit [CompleteSpace E] [CompleteSpace L] in
theorem directional {a : E} {W : E × L → E} (hW : ContDiff ℝ 1 W) (u : L)
    {b : E} (h : HasDerivAt (fun s : ℝ => W (a,s • u)) b 0) :
    fderiv ℝ W (a,0) (0,u) = b := by
  have hd := (hW.differentiable one_ne_zero (a,0)).hasFDerivAt
  have hs : HasDerivAt (fun s : ℝ => s • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
  exact (hd.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) a).prodMk hs) (by simp)).unique h
end Lift

def covariantField (a : Forms r p) (u : Logs r p) (i : D) (x : X) : Mat r :=
  gradLog u i x + (value (a i) x * value u x - value u x * value (a i) x)

/-- Weak form of the linear Neumann problem. The datum is the gradient
pairing of an arbitrary W¹ᵖ form. Projecting the tests onto the Lie algebra
allows the parameter in the IFT to range over the full ambient Banach space. -/
def Solvable (m : Metrics T) (t : T) (G : StructureGroup r) (a : Forms r p) : Prop :=
  ∃ π : Mat r →L[ℝ] Mat r, (∀ z, π z ∈ G.lie) ∧ (∀ z ∈ G.lie, π z = z) ∧
    ∀ b : Forms r p, ∃! u : Logs r p,
      ((∀ᵐ x ∂μ, value u x ∈ G.lie) ∧ Centered u) ∧
      ∀ φ : Test, π (weakTest m t φ (covariantField a u)) =
        π (weakTest m t φ (fun i => value (b i)))

theorem test_covariant (m : Metrics T) (t : T) (φ : Test) {a b : Forms r p}
    {u : Logs r p} (h : Covariant a u b) :
    weakTest m t φ (fun i => value (b i)) = weakTest m t φ (covariantField a u) := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [testField,covariantField,hx]

theorem linearization_of_solvable {m : Metrics T} {t : T} {G : StructureGroup r}
    {a : Forms r p} {U : Forms r p × Logs r p → Forms r p}
    (hs : Solvable m t G a) (hU : ContDiff ℝ ∞ U)
    (hd : ∀ u : Logs r p, (∀ᵐ x ∂μ, value u x ∈ G.lie) →
      ∃ c, Covariant a u c ∧ HasDerivAt (fun s : ℝ => U (a,s • u)) c 0) :
    Linearization m t G a U := by
  obtain ⟨π,_,hπ,H⟩ := hs
  obtain ⟨L,hL,hm⟩ := centeredSpace (p := p) G
  let normL : NormedSpace ℝ ↥L := by infer_instance
  let : CompleteSpace L := hL.completeSpace_coe
  let W := fun z : Forms r p × L => U (z.1,z.2.val)
  let sub : (Forms r p × L) →L[ℝ] Logs r p :=
    L.subtypeL.comp (ContinuousLinearMap.snd ℝ (Forms r p) L)
  have hsub : ContDiff ℝ ∞ sub := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Forms r p × L)
    (F := Logs r p) sub
  have hW : ContDiff ℝ 1 W := by
    have h : ContDiff ℝ ∞ W := hU.comp (contDiff_fst.prodMk hsub)
    exact h.of_le (by simp)
  let J := fderiv ℝ W (a,0) ∘L ContinuousLinearMap.inr ℝ (Forms r p) L
  have hJ (u : L) : Covariant a u.val (J u) := by
    obtain ⟨c,hc,hc'⟩ := hd u.val ((hm _).mp u.property).1
    change Covariant a u.val (fderiv ℝ W (a,0) (0,u))
    rw [directional (a := a) (b := c) hW u hc']
    exact hc
  choose R hR using fun φ => weakCLM (p := p) (r := r) m t φ
  let Q (φ : Test) := π ∘L R φ
  have eq (b : Forms r p) (u : L) (φ : Test) :
      Q φ (J u) = Q φ b ↔ π (weakTest m t φ (covariantField a u.val)) =
        π (weakTest m t φ (fun i => value (b i))) := by
    simp only [Q,ContinuousLinearMap.comp_apply,(hR φ _).1,test_covariant m t φ (hJ u)]
  have hsol (b : Forms r p) : ∃! u, ∀ φ, Q φ (J u) = Q φ b := by
    obtain ⟨u,⟨hu,he⟩,hun⟩ := H b
    exact ⟨⟨u,(hm u).mpr hu⟩,fun φ => (eq _ _ _).mpr (he φ),
      fun v hv => Subtype.ext (hun v.val ⟨(hm _).mp v.property,fun φ => (eq _ _ _).mp (hv φ)⟩)⟩
  obtain ⟨P,hP,hPJ⟩ := liftTests Q J hsol
  refine ⟨L,hL,hm,P,?_,derivative_retraction (a := a) hW P hPJ⟩
  intro b hb
  rw [hP,coulomb_iff]
  apply forall_congr'
  intro φ
  change π (R φ b) = 0 ↔ _
  rw [(hR φ b).1,projection_test m t φ hb hπ]

def WeakNeumann : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
    (r : ℕ) (G : StructureGroup r) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))],
    2 < q → q < 4 → ∃ δ : ℝ, 0 < δ ∧
    ∀ t (a : Forms r q) b, Connection G a → (∀ i, SmoothRep (a i)) → Coulomb m t a →
      Represents a b → size b < δ → Solvable m t G a

open private identityGauge from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

open scoped Matrix.Norms.Operator in
theorem slice_of_neumann (H : WeakNeumann) : UniformSlice := by
  intro T _ _ m r G q _ hq h4
  obtain ⟨δ,hδ,h⟩ := H T m r G q hq h4
  refine ⟨δ,hδ,?_⟩
  intro t a b ha hs hc hb hz E U hE hex hU hu
  obtain ⟨o,ho,ho'⟩ := identityGauge (Ω := ball) (p := q) (r := r)
  have h0 : E 0 = o := by
    apply IndexGeometry.GEO12.GaugeSpaces.coeff_ext
    filter_upwards [ho,hex 0,Lp.coeFn_zero ℂ (q : ℝ≥0∞) μ] with x hx he hy
    have he' : value (0 : Logs r q) x = 0 := Matrix.ext fun _ _ => hy
    rw [he,he',NormedSpace.exp_zero,hx]
  have hId : U (a,E 0) = a := by rw [h0]; exact (hu _ _).unique (ho' _)
  exact linearization_of_solvable (h t a b ha hs hc hb hz)
    (hU.comp (contDiff_fst.prodMk (hE.comp contDiff_snd)))
    (fun u hlie => actionCurve G a u hlie E U hE hex hU hu hId)

theorem openness_of_neumann (H : WeakNeumann) : Specs.IndexGeometry.GEO12.GaugeOpen.openness :=
  openness_of_slice (slice_of_neumann H)
end IndexGeometry.GEO12.Support.GaugeOpen
namespace IndexGeometry.GEO12.Support.GaugeOpen
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {T : Type} [TopologicalSpace T] {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
set_option backward.isDefEq.respectTransparency false
local instance : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
namespace Variational
open P102.U4.SlabPoincareProof P102.U4.SlabPoincareData
open P102.Sobolev.MeanZeroPoincare
open IndexGeometry.GEO12.BoundaryHodge.Localization
open scoped InnerProductSpace
abbrev H := Lp X 2 μ
abbrev W := Scalar 1 2
def grad : W →L[ℝ] H := sobolevGradientCLM

/-- Gradients of scalar potentials of mean zero form a closed Hilbert
subspace, with the L² norm of the gradient controlling the full norm. -/
def flatMean : W →L[ℝ] ℝ := integralLp ball 2 ∘L sobolevUnderlyingCLM ball 1 2
def gradientSpace : Submodule ℝ H := flatMean.ker.map grad.toLinearMap

theorem grad_estimate :
    ∃ C : ℝ≥0, ∀ u : W, flatMean u = 0 → ‖u‖ ≤ C * ‖grad u‖ := by
  obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry (0 : X) 1 one_pos
  obtain ⟨C,hC,h⟩ := inequality 3 e ball he (convex_ball (0 : X) 1).isPreconnected
    ℝ 2 (by norm_num)
  let N := (Fintype.card (SobolevIndex 4 1) : ℝ)
  refine ⟨⟨C + N, add_nonneg hC (Nat.cast_nonneg _)⟩,fun u hu => ?_⟩
  have hz : average ball (sobolevUnderlying u) = (0 : ℝ) := by
    change integralLp ball 2 (sobolevUnderlying u) = 0 at hu
    rw [integralLp_eq] at hu
    simp only [P102.Sobolev.MeanZeroPoincare.average,hu,smul_zero]
  have ha := h u
  simp only [hz,sub_zero] at ha
  have hg : ‖grad u‖ = (eLpNorm (P102.Sobolev.weakGradientOn u) 2 μ).toReal := by
    rw [grad,sobolevGradientCLM_apply,Lp.norm_def,eLpNorm_congr_ae (sobolevGradient_ae u)]
    rfl
  rw [norm_split ball 2,hg]
  change _ ≤ (C + N) * _
  rw [add_mul]
  exact add_le_add (by rw [Lp.norm_def]; exact ha) (positive_le_gradient ball 2 u)

theorem grad_closed : IsClosed (gradientSpace : Set H) := by
  obtain ⟨C,hC⟩ := grad_estimate
  let L := grad.comp flatMean.ker.subtypeL
  let : CompleteSpace flatMean.ker := flatMean.isClosed_ker.completeSpace_coe
  have he := L.isUniformEmbedding_of_bound (K := C) fun v => hC v.val v.property
  have eq : (gradientSpace : Set H) = Set.range L := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,rfl⟩
  rw [eq]
  exact he.isClosedEmbedding.isClosed_range

theorem all_grad (u : W) : grad u ∈ gradientSpace := by
  let z := volume (ball : Set X)
  have hv : z.toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(Metric.measure_ball_pos volume (0 : X) one_pos).ne',
      Metric.isBounded_ball.measure_lt_top.ne⟩
  let a := flatMean u / z.toReal
  obtain ⟨w,hw,hg⟩ := exists_constant ball 2 a
  have ha : flatMean w = flatMean u := by
    change integralLp ball 2 (sobolevUnderlying w) = _
    rw [hw,integralLp_eq,integral_congr_ae (Lp.coeFn_const _ _ _)]
    change (∫ _ : X, a ∂μ) = _
    rw [integral_const]
    rw [Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
    exact mul_div_cancel₀ _ hv
  have hz : grad w = 0 := by
    apply Lp.ext
    rw [grad,sobolevGradientCLM_apply]
    have hd (i : D) : sobolevFirstDerivative w i = 0 := by
      have he := congrArg (fun v : SobolevTuple ℝ ball 1 2 =>
        v (SlabPoincareData.firstSobolevIndex i)) hg
      rw [positiveDerivatives_apply,ite_eq_right] at he
      · exact he
      · intro h
        have h' := congrArg (fun α : SobolevIndex 4 1 => α.val.card) h
        exact (by decide : 1 ≠ (0 : ℕ)) h'
    filter_upwards [sobolevGradient_ae w,Lp.coeFn_zero X 2 μ,Lp.coeFn_zero ℝ 2 μ]
      with x hx hx' hx''
    rw [hx,hx']
    ext i
    change sobolevFirstDerivative w i x = 0
    rw [hd,hx'']; rfl
  refine ⟨u-w,?_,?_⟩
  · change flatMean (u-w) = 0
    rw [map_sub,ha,sub_self]
  · change grad (u-w) = _
    rw [map_sub,hz,sub_zero]

def coefficient (m : Metrics T) (t : T) (x : X) : X →L[ℝ] X :=
  Matrix.toEuclideanCLM (n := D) (𝕜 := ℝ) (matrix m t x)

theorem coefficient_cont (m : Metrics T) :
    ContinuousOn (fun z : T × X => coefficient m z.1 z.2) (Set.univ ×ˢ K) := by
  have h : ContinuousOn (fun z : T × X => matrix m z.1 z.2) (Set.univ ×ˢ K) :=
    by exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => matrixContinuous m i j
  exact (Matrix.toEuclideanCLM (n := D) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn h

theorem metric_lower [CompactSpace T] (m : Metrics T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t x, x ∈ K → ∀ v : X,
      c * ⟪v,v⟫_ℝ ≤ ⟪coefficient m t x v,v⟫_ℝ := by
  obtain ⟨c,hc,h⟩ := ellipticity m
  refine ⟨c,hc,fun t x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have h' : c ≤ ⟪coefficient m t x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,coefficient,Matrix.ofLp_toEuclideanCLM]
    exact h t x hx _ (norm_smul_inv_norm hv)
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    ← mul_inv,le_inv_mul_iff₀ (by positivity)] at h'
  rw [real_inner_self_eq_norm_sq,pow_two,mul_comm c]
  exact h'

theorem metric_operator [CompactSpace T] (m : Metrics T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : T, ∃ A : H →L[ℝ] H,
      (∀ u, ∀ᵐ x ∂μ, A u x = coefficient m t x (u x)) ∧ ∀ u, ‖A u‖ ≤ C * ‖u‖ := by
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : X) 1)).exists_bound_of_continuousOn
    (coefficient_cont m)
  refine ⟨max C 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun t => ?_⟩
  have hc : ContinuousOn (coefficient m t) (ball : Set X) :=
    (coefficient_cont m).comp (f := fun x => (t,x)) (by fun_prop)
      (fun x hx => ⟨trivial,Metric.ball_subset_closedBall hx⟩)
  have hb : ∀ᵐ x ∂μ, ‖coefficient m t x‖ ≤ C := by
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    exact hC (t,x) ⟨trivial,Metric.ball_subset_closedBall hx⟩
  have hm := memLp_top_of_bound (hc.aestronglyMeasurable ball.isOpen.measurableSet) C hb
  let B : (X →L[ℝ] X) →L[ℝ] X →L[ℝ] X := ContinuousLinearMap.id ℝ _
  let A : H →L[ℝ] H := B.holderL μ ⊤ 2 2 (hm.toLp _)
  have he (u : H) : ∀ᵐ x ∂μ, A u x = coefficient m t x (u x) := by
    filter_upwards [B.coeFn_holder (r := 2) (hm.toLp _) u,hm.coeFn_toLp] with x hx hy
    exact hx.trans (congrArg (fun L : X →L[ℝ] X => L (u x)) hy)
  refine ⟨A,he,fun u => Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [he u,hb] with x hx hy
  rw [hx]
  exact ((coefficient m t x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hy.trans (le_max_left _ _)) (norm_nonneg _))

theorem operator_bounds [CompactSpace T] (m : Metrics T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : T, ∃ A : H →L[ℝ] H,
      (∀ u, ∀ᵐ x ∂μ, A u x = coefficient m t x (u x)) ∧
      (∀ u, ‖A u‖ ≤ C * ‖u‖) ∧ ∀ u, c * ‖u‖ * ‖u‖ ≤ ⟪A u,u⟫_ℝ := by
  obtain ⟨C,hC,h⟩ := metric_operator m
  obtain ⟨c,hc,hl⟩ := metric_lower m
  refine ⟨c,C,hc,hC,fun t => ?_⟩
  obtain ⟨A,he,hb⟩ := h t
  refine ⟨A,he,hb,fun u => ?_⟩
  rw [mul_assoc,← real_inner_self_eq_norm_mul_norm,L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul c)
    (L2.integrable_inner (𝕜 := ℝ) (A u) u)
  filter_upwards [he u,ae_restrict_mem ball.isOpen.measurableSet] with x hx hy
  rw [hx]
  exact hl t x (Metric.ball_subset_closedBall hy) _

theorem project_gradient (A : H →L[ℝ] H) {c : ℝ} (hc : 0 < c)
    (hl : ∀ u, c * ‖u‖ * ‖u‖ ≤ ⟪A u,u⟫_ℝ) (b : H) :
    ∃ u : W, flatMean u = 0 ∧ ∀ v : W, ⟪A (grad u),grad v⟫_ℝ = ⟪A b,grad v⟫_ℝ := by
  let : CompleteSpace gradientSpace := grad_closed.completeSpace_coe
  let J := gradientSpace.subtypeL
  let B : gradientSpace →L[ℝ] gradientSpace →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ J) ∘L (innerSL ℝ) ∘L A ∘L J
  have hB : IsCoercive B := ⟨c,hc,fun u => hl u.val⟩
  let f := (InnerProductSpace.toDual ℝ gradientSpace).symm ((innerSL ℝ (A b)).comp J)
  let g := hB.continuousLinearEquivOfBilin.symm f
  obtain ⟨u,hu,he⟩ := g.property
  refine ⟨u,hu,fun v => ?_⟩
  let w : gradientSpace := ⟨grad v,all_grad v⟩
  have he' : grad u = g.val := he
  rw [he']
  change B g w = _
  rw [← hB.continuousLinearEquivOfBilin_apply]
  dsimp only [g]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact InnerProductSpace.toDual_symm_apply

theorem variational_inverse [CompactSpace T] (m : Metrics T) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : T, ∃ A : H →L[ℝ] H,
      (∀ u, ∀ᵐ x ∂μ, A u x = coefficient m t x (u x)) ∧
      ∃ S : H →L[ℝ] W, (∀ b, ‖S b‖ ≤ K * ‖b‖) ∧ ∀ b u, S b = u ↔
        flatMean u = 0 ∧ ∀ v, ⟪A (grad u),grad v⟫_ℝ = ⟪A b,grad v⟫_ℝ := by
  obtain ⟨c,C,hc,hC,h⟩ := operator_bounds m
  obtain ⟨D,hD⟩ := grad_estimate
  refine ⟨(D : ℝ) * (C/c) + 1,by positivity,fun t => ?_⟩
  obtain ⟨A,ha,hb,hl⟩ := h t
  refine ⟨A,ha,?_⟩
  let solves (b : H) (u : W) := flatMean u = 0 ∧
    ∀ v, ⟪A (grad u),grad v⟫_ℝ = ⟪A b,grad v⟫_ℝ
  have bound (b u) (hs : solves b u) : ‖u‖ ≤ ((D : ℝ) * (C/c) + 1) * ‖b‖ := by
    have he : ‖grad u‖ ≤ C/c * ‖b‖ := by
      by_cases hz : grad u = 0
      · rw [hz,norm_zero]; positivity
      have h₁ := (hl (grad u)).trans ((hs.2 u).le.trans
        ((real_inner_le_norm (A b) (grad u)).trans
          (mul_le_mul_of_nonneg_right (hb b) (norm_nonneg _))))
      rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c]
      exact le_of_mul_le_mul_right h₁ (norm_pos_iff.mpr hz)
    refine (hD u hs.1).trans ((mul_le_mul_of_nonneg_left he D.coe_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  have uniq {b u v} (hu : solves b u) (hv : solves b v) : u = v := by
    have hz : solves 0 (u-v) := by
      constructor
      · rw [map_sub,hu.1,hv.1,sub_zero]
      intro w
      rw [map_sub,map_sub,inner_sub_left,hu.2,hv.2,sub_self,map_zero,inner_zero_left]
    have h' := bound _ _ hz
    rw [norm_zero,mul_zero] at h'
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h')
  choose S hS using project_gradient A hc hl
  let P : H →ₗ[ℝ] W := {
    toFun := S
    map_add' := by
      intro u v
      refine uniq (hS _) ⟨by rw [map_add,(hS u).1,(hS v).1,add_zero],fun w => ?_⟩
      rw [map_add,map_add,map_add,inner_add_left,inner_add_left,(hS u).2,(hS v).2]
    map_smul' := by
      intro k u
      simp only [RingHom.id_apply]
      refine uniq (hS _) ⟨by rw [map_smul,(hS u).1,smul_zero],fun w => ?_⟩
      rw [map_smul,map_smul,map_smul,real_inner_smul_left,real_inner_smul_left,(hS u).2] }
  exact ⟨P.mkContinuous _ (fun b => bound b _ (hS b)),fun b => bound b _ (hS b),
    fun b u => ⟨fun he => he ▸ hS b,fun hu => uniq (hS b) hu⟩⟩

variable {n : ℕ}
abbrev Drift (n : ℕ) := Fin n → Fin n → D → W

/-- The term of order zero in the covariant derivative in real coordinates. -/
def IsDrift (a : Drift n) (B : (Fin n → W) → (Fin n → H)) : Prop :=
  ∀ u l j, ∀ᵐ x ∂μ, B u l x j =
    ∑ k, sobolevUnderlying (a l k j) x * sobolevUnderlying (u k) x

theorem drift_estimate (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Drift n, ∃ B, IsDrift a B ∧
      ∀ u v l, ‖B u l - B v l‖ ≤ C * ‖a‖ * ‖u - v‖ := by
  have hm : GaugeBounds.Mixed 2 := by
    have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    simpa using GaugeBounds.mixed 2 (by norm_num) (by norm_num)
  obtain ⟨K,hK,h⟩ := hm
  choose f hf hn using h
  have hsub (a u v : W) : f a u - f a v = f a (u-v) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (f a u) (f a v),hf a u,hf a v,hf a (u-v),
      Lp.coeFn_sub (sobolevUnderlying u) (sobolevUnderlying v)] with x h₀ h₁ h₂ h₃ h₄
    change sobolevUnderlying (u-v) x = _ at h₄
    simp only [Pi.sub_apply] at *
    rw [h₀,h₁,h₂,h₃,h₄,mul_sub]
  refine ⟨4 * n * K + 1,by positivity,fun a => ?_⟩
  let e (j : D) := euclideanSingleCLM (𝕜 := ℝ) j
  let B (u : Fin n → W) (l : Fin n) : H :=
    ∑ j : D, (e j).compLp (∑ k, f (a l k j) (u k))
  refine ⟨B,?_,?_⟩
  · intro u l j
    let F (i : D) := ∑ k, f (a l k i) (u k)
    have he : ∀ᵐ x ∂μ, ∀ i, (e i).compLp (F i) x = e i (F i x) :=
      ae_all_iff.mpr fun i => (e i).coeFn_compLp _
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (e i).compLp (F i)), he,
      Lp.coeFn_finsetSum Finset.univ (fun k => f (a l k j) (u k)),
      ae_all_iff.mpr (fun k => hf (a l k j) (u k))] with x hx hy hz hw
    change (∑ i, (e i).compLp (F i)) x j = _
    rw [hx]
    simp only [Finset.sum_apply,hy]
    simp [e,euclideanSingleCLM]
    unfold F
    rw [hz]
    simp only [Finset.sum_apply,hw]
  · intro u v l
    dsimp only [B]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _j : D, ∑ _k : Fin n, K * ‖a‖ * ‖u-v‖ := by
        apply norm_sum_le_of_le
        intro j _
        have hs (g h : DomainLp ℝ ball 2) : (e j).compLp g - (e j).compLp h = (e j).compLp (g-h) :=
          (map_sub ((e j).compLpₗ 2 μ) g h).symm
        rw [hs, show e j = euclideanSingleCLM (𝕜 := ℝ) j from rfl, norm_euclideanSingle_compLp,
          ← Finset.sum_sub_distrib]
        apply norm_sum_le_of_le
        intro k _
        rw [hsub]
        refine (hn _ _).trans ?_
        have ha := (norm_le_pi_norm (a l k) j).trans
          ((norm_le_pi_norm (a l) k).trans (norm_le_pi_norm a l))
        have hu : ‖u k - v k‖ ≤ ‖u-v‖ := norm_le_pi_norm (u-v) k
        gcongr
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num [D]
        nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (u-v))]

/-- A uniform smallness threshold for the weak system, without differentiating
the coefficients of the term of order zero. -/
theorem system [CompactSpace T] (m : Metrics T) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : T, ∃ A : H →L[ℝ] H,
      (∀ u, ∀ᵐ x ∂μ, A u x = coefficient m t x (u x)) ∧
      ∀ a : Drift n, ‖a‖ ≤ δ → ∃ B, IsDrift a B ∧ ∀ b : Fin n → H,
        ∃! u : Fin n → W, ∀ l, flatMean (u l) = 0 ∧ ∀ v,
          ⟪A (grad (u l)),grad v⟫_ℝ = ⟪A (b l - B u l),grad v⟫_ℝ := by
  obtain ⟨K,hK,h⟩ := variational_inverse m
  obtain ⟨C,hC,h'⟩ := drift_estimate n
  refine ⟨1 / (2*K*C),by positivity,fun t => ?_⟩
  obtain ⟨A,ha,S,hs,he⟩ := h t
  refine ⟨A,ha,fun a hsmall => ?_⟩
  obtain ⟨B,hB,hb⟩ := h' a
  refine ⟨B,hB,fun b => ?_⟩
  let F (u : Fin n → W) (l : Fin n) := S (b l - B u l)
  have hc : ContractingWith (1/2) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro l
    change ‖S (b l - B u l) - S (b l - B v l)‖ ≤ _
    rw [← map_sub, sub_sub_sub_cancel_left,norm_sub_rev u v]
    refine (hs _).trans ((mul_le_mul_of_nonneg_left (hb v u l) hK.le).trans ?_)
    calc
      _ ≤ K * (C * (1/(2*K*C)) * ‖v-u‖) := by gcongr
      _ = _ := by field_simp
  let u := ContractingWith.fixedPoint F hc
  have hu : F u = u := hc.fixedPoint_isFixedPt
  exact ⟨u,fun l => (he _ _).mp (congrFun hu l), fun w hw =>
    hc.fixedPoint_unique (show F w = w from funext fun l => (he _ _).mpr (hw l))⟩

theorem smooth_gradient {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ v : W, ∀ᵐ x ∂μ, ∀ i, grad v x i = partialAt φ i x := by
  obtain ⟨v,hv⟩ := GaugeBounds.smoothRegular (p := 2) (k := 1) hφ.contDiffOn
  refine ⟨v,ae_all_iff.mpr fun i => ?_⟩
  have hl := hφ.continuous.continuousOn.locallyIntegrableOn (μ := volume)
    ball.isOpen.measurableSet
  have hc : Continuous (partialAt φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd := hc.continuousOn.locallyIntegrableOn (μ := volume) ball.isOpen.measurableSet
  have he : (sobolevDerivative v (P102.U4.firstSobolevIndex i) : X → ℝ) =ᵐ[μ]
      partialAt φ i := by
    apply (regular_injectivity 4 ℝ ball _ _ (domainLp_locallyIntegrable ball 2 _) hd).mp
    rw [← sobolev_derivative_distribution ball 1 2 v (P102.U4.firstSobolevIndex i),
      (regular_injectivity 4 ℝ ball _ _ (domainLp_locallyIntegrable ball 2 _) hl).mpr hv]
    exact acl_converse 4 (by decide) ℝ ball i _ _ hl hd
      (ACL.representative_of_contDiffOn ball i (hφ.of_le (by simp)).contDiffOn)
  rw [grad,sobolevGradientCLM_apply]
  filter_upwards [sobolevGradient_ae v, he] with x hx hy
  rw [hx]
  exact hy

def Normal (m : Metrics T) (t : T) (u : H) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ →
    (∫ x, m.density t x * (∑ i, ∑ j, m.inv t x i j * u x j * partialAt φ i x) ∂μ) = 0

theorem test_inner {m : Metrics T} {t : T} {A : H →L[ℝ] H}
    (ha : ∀ u, ∀ᵐ x ∂μ, A u x = coefficient m t x (u x)) {u : H}
    {φ : X → ℝ} {v : W} (hv : ∀ᵐ x ∂μ, ∀ i, grad v x i = partialAt φ i x) :
    (∫ x, m.density t x * (∑ i, ∑ j, m.inv t x i j * u x j * partialAt φ i x) ∂μ) =
      ⟪A u,grad v⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha u,hv] with x hx he
  rw [hx,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,coefficient,
    Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct,Matrix.mulVec,matrix,Matrix.smul_apply,smul_eq_mul,
    he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem normal_of_inner {m : Metrics T} {t : T} {A : H →L[ℝ] H}
    (ha : ∀ u, ∀ᵐ x ∂μ, A u x = coefficient m t x (u x)) {u : H}
    (hu : ∀ v, ⟪A u,grad v⟫_ℝ = 0) : Normal m t u := by
  intro φ hφ
  obtain ⟨v,hv⟩ := smooth_gradient hφ
  exact (test_inner ha hv).trans (hu v)

open private IndexGeometry.GEO12.BoundaryHodge.Patches.Flat.partial_pairing from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BoundaryHodgePatches

def components (u : W) : Field 2 := fun i => sobolevDerivative u (P102.U4.firstSobolevIndex i)

theorem components_ae (u : W) : ∀ᵐ x ∂μ, ∀ i, grad u x i = components u i x := by
  rw [grad,sobolevGradientCLM_apply]
  filter_upwards [sobolevGradient_ae u] with x hx
  rw [hx]
  intro i
  rfl

theorem curl_zero (u : W) (i j : D) {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ (ball : Set X)) :
    (∫ x, (components u i x * partialAt φ j x -
      components u j x * partialAt φ i x) ∂μ) = 0 := by
  let ψ : P201Specs.Test ℝ ball := ⟨φ,hφ,(isCompact_closedBall (0 : X) 1).of_isClosed_subset
    (isClosed_tsupport φ) (hs.trans Metric.ball_subset_closedBall),hs⟩
  have hi (l k : D) : Integrable (fun x => components u l x * partialAt φ k x) μ := by
    have hc : Continuous (partialAt φ k) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hq := (GaugeBounds.boundedSmooth hc.continuousOn).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
    exact (Lp.memLp _).integrable_mul hq
  rw [integral_sub (hi i j) (hi j i),sub_eq_zero,← neg_inj]
  let T₀ := regularDistribution ball (sobolevUnderlying u)
  have hd (l : D) : P201Specs.regularDistribution ball (components u l) =
      P201Specs.distributionDerivative {l} T₀ :=
    (sobolev_derivative_distribution ball 1 2 u (P102.U4.firstSobolevIndex l)).symm
  refine (IndexGeometry.GEO12.BoundaryHodge.Patches.Flat.partial_pairing (Lp.memLp (components u i)) ψ j).symm.trans
    (Eq.trans ?_ (IndexGeometry.GEO12.BoundaryHodge.Patches.Flat.partial_pairing (Lp.memLp (components u j)) ψ i))
  rw [hd, hd]
  change P201Specs.distributionDerivative {j} (P201Specs.distributionDerivative {i} T₀) ψ =
    P201Specs.distributionDerivative {i} (P201Specs.distributionDerivative {j} T₀) ψ
  exact congrArg (fun z : DistributionSpace ℝ ball => z ψ) ((derivative_add 4 ℝ ball {j} {i} T₀).symm.trans
    ((congrArg (fun β => P201Specs.distributionDerivative β T₀) (add_comm _ _)).trans
      (derivative_add 4 ℝ ball {i} {j} T₀)))

theorem grad_eq_zero {m : Metrics T} {t : T} {u : W} (hu : Normal m t (grad u)) :
    grad u = 0 := by
  have hz : (sobolevUnderlying (0 : Scalar 0 2) : X → ℝ) =ᵐ[μ] fun _ => 0 :=
    Lp.coeFn_zero ℝ 2 μ
  have h : Absolute m t (components u) (0 : Data 0 2) := by
    constructor
    · intro i j φ hφ hs
      rw [curl_zero u i j hφ hs, ← integral_zero X ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      exact (congrArg (· * φ x) hx).trans (zero_mul _)
    intro φ hφ
    refine Eq.trans (b := (0 : ℝ)) ?_ ?_
    · rw [← integral_zero X ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      change m.density t x * sobolevUnderlying (0 : Scalar 0 2) x * φ x = 0
      rw [hx,mul_zero,zero_mul]
    refine (hu φ hφ).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [components_ae u] with x hx
    simp only [hx]
  have h0 := BoundaryHodge.squareKernel m t _ h
  apply Lp.ext
  filter_upwards [components_ae u,Lp.coeFn_zero X 2 μ,Lp.coeFn_zero ℝ 2 μ] with x hx hy hz'
  rw [hy]
  ext i
  rw [hx,h0]
  exact hz'

theorem normal_iff [CompactSpace T] {m : Metrics T} {t : T} {A : H →L[ℝ] H}
    (ha : ∀ u, ∀ᵐ x ∂μ, A u x = coefficient m t x (u x)) (u : H) :
    Normal m t u ↔ ∀ v, ⟪A u,grad v⟫_ℝ = 0 := by
  refine ⟨fun hu => ?_,normal_of_inner ha⟩
  obtain ⟨_,_,h⟩ := variational_inverse m
  obtain ⟨A',ha',S,_,he⟩ := h t
  have hA : A' = A := by
    ext1 w
    apply Lp.ext
    filter_upwards [ha' w,ha w] with x hx hy
    exact hx.trans hy.symm
  subst A'
  have hh := ((he u _).mp rfl).2
  have hz : Normal m t (grad (S u)) := by
    intro φ hφ
    obtain ⟨v,hv⟩ := smooth_gradient hφ
    rw [test_inner ha hv,hh,← test_inner ha hv]
    exact hu φ hφ
  intro v
  rw [← hh,grad_eq_zero hz,map_zero,inner_zero_left]

theorem weak_system [CompactSpace T] (m : Metrics T) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : T, ∀ a : Drift n, ‖a‖ ≤ δ →
      ∃ B, IsDrift a B ∧ ∀ b : Fin n → H,
        ∃! u : Fin n → W, ∀ l, flatMean (u l) = 0 ∧
          Normal m t (b l - B u l - grad (u l)) := by
  obtain ⟨δ,hδ,h⟩ := system m n
  refine ⟨δ,hδ,fun t a hsmall => ?_⟩
  obtain ⟨A,ha,hs⟩ := h t
  obtain ⟨B,hB,hb⟩ := hs a hsmall
  refine ⟨B,hB,fun b => ?_⟩
  have he (f : H) (w : W) : Normal m t (f - grad w) ↔
      ∀ v, ⟪A (grad w),grad v⟫_ℝ = ⟪A f,grad v⟫_ℝ := by
    rw [normal_iff ha]
    apply forall_congr'
    intro v
    rw [map_sub,inner_sub_left,sub_eq_zero,eq_comm]
  obtain ⟨u,hu,huniq⟩ := hb b
  refine ⟨u,fun l => ⟨(hu l).1,(he _ _).mpr (hu l).2⟩,fun w hw => ?_⟩
  exact huniq w fun l => ⟨(hw l).1,(he _ _).mp (hw l).2⟩

theorem weak_derivative {f : X → ℝ} (hf : GaugeBounds.Regular 1 p f) (i : D) :
    ∃ g, Patches.Derivative ball p i f g := by
  obtain ⟨v,hv⟩ := hf
  have hm := (Lp.memLp _).ae_eq hv
  refine ⟨_,hm,Lp.memLp (sobolevDerivative v (P102.U4.firstSobolevIndex i)),?_⟩
  have he : P201Specs.regularDistribution ball (sobolevUnderlying v) =
      P201Specs.regularDistribution ball f :=
    (regular_injectivity 4 ℝ ball _ _ (domainLp_locallyIntegrable ball p _)
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable Fact.out))).mpr hv
  rw [← he]
  exact sobolev_derivative_distribution ball 1 p v (P102.U4.firstSobolevIndex i)

/-- Regularity for the potential of the gradient part of a one-form. -/
theorem regular_potential [CompactSpace T] {m : Metrics T} {t : T}
    (hp : 1 < p) (ht : p < ⊤) {u : W} {r : H} (hr : Normal m t r)
    {f : D → X → ℝ} (hf : ∀ i, GaugeBounds.Regular 1 p (f i))
    (he : ∀ i, ∀ᵐ x ∂μ, r x i = f i x - components u i x)
    (hu : MemLp (sobolevUnderlying u) p μ)
    (hg : ∀ i, MemLp (components u i) p μ) :
    GaugeBounds.Regular 2 p (sobolevUnderlying u) := by
  let R : D → X → ℝ := fun i x => r x i
  have hR (i : D) : MemLp (R i) p μ :=
    ((hf i).mem.sub (hg i)).ae_eq (Filter.EventuallyEq.symm (he i))
  choose d hd using fun i j => weak_derivative (hf i) j
  have heq : GaugeBounds.Equations m t R (fun i j => d j i - d i j) := by
    refine ⟨?_,hr⟩
    intro i j φ hφ hs
    let ψ : P201Specs.Test ℝ ball := ⟨φ,hφ,(isCompact_closedBall (0 : X) 1).of_isClosed_subset
      (isClosed_tsupport φ) (hs.trans Metric.ball_subset_closedBall),hs⟩
    have hc (k : D) : Continuous (partialAt φ k) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hz := curl_zero u i j hφ hs
    rw [integral_sub (Patches.Reflection.intMul (hg i) (hc j)) (Patches.Reflection.intMul (hg j) (hc i))] at hz
    have pair (l k : D) : (∫ x, R l x * partialAt φ k x ∂μ) =
        -(∫ x, d l k x * φ x ∂μ) - ∫ x, components u l x * partialAt φ k x ∂μ := by
      have h := (hd l k).test ψ
      change (∫ x, d l k x * φ x ∂μ) = -(∫ x, f l x * partialAt φ k x ∂μ) at h
      rw [h,neg_neg,← integral_sub (Patches.Reflection.intMul (hd l k).src (hc k))
        (Patches.Reflection.intMul (hg l) (hc k))]
      apply integral_congr_ae
      filter_upwards [he l] with x hx
      unfold R
      rw [hx,sub_mul]
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub (Patches.Reflection.intMul (hd j i).tgt hφ.continuous)
      (Patches.Reflection.intMul (hd i j).tgt hφ.continuous),
      integral_sub (Patches.Reflection.intMul (hR i) (hc j))
        (Patches.Reflection.intMul (hR j) (hc i)),pair,pair]
    linarith
  have hreg := GaugeBounds.gain hp ht heq hR fun i j =>
    GaugeBounds.regularZero ((hd j i).tgt.sub (hd i j).tgt)
  refine GaugeBounds.regDeriv hu (d := fun i => components u i) (fun i => ⟨hu,hg i,?_⟩) ?_
  · exact sobolev_derivative_distribution ball 1 2 u (P102.U4.firstSobolevIndex i)
  intro i
  apply ((hf i).sub (hreg i)).congr
  filter_upwards [he i] with x hx
  simp only [Pi.sub_apply,R,hx,sub_sub_cancel]

open private IndexGeometry.GEO12.InteriorLp.regAdd from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp

theorem smooth_mul {a f : X → ℝ} (ha : ContDiffOn ℝ ∞ a GaugeBounds.closed)
    (hf : GaugeBounds.Regular 1 p f) : GaugeBounds.Regular 1 p (a*f) := by
  let χ : P201Specs.SmoothCoefficient ℝ ball := ⟨a,ha.mono subset_closure⟩
  have hb := GaugeBounds.boundedSmooth ha.continuousOn
  have hU : UniqueDiffOn ℝ GaugeBounds.closed := by
    rw [GaugeBounds.closed_eq]
    exact uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
      ⟨0,interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self one_pos)⟩
  have hc (i : D) : MemLp (coefficientPartial i χ).val ⊤ μ := by
    have he : ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ a GaugeBounds.closed x
        (coordinateVector 4 i)) GaugeBounds.closed :=
      ((contDiffOn_infty_iff_fderivWithin hU).mp ha).2.clm_apply contDiffOn_const
    apply (GaugeBounds.boundedSmooth he.continuousOn).ae_eq
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    exact congrArg (fun L : X →L[ℝ] ℝ => L (coordinateVector 4 i))
      (fderivWithin_of_mem_nhds (mem_of_superset (ball.isOpen.mem_nhds hx) subset_closure))
  choose g hg using weak_derivative hf
  have hm : MemLp (a*f) p μ := hb.mul hf.mem
  let d (i : D) := (coefficientPartial i χ).val * f + χ.val * g i
  have h (i : D) : Patches.Derivative ball p i (a*f) (d i) := by
    have h1 : MemLp ((coefficientPartial i χ).val * f) p μ := (hc i).mul hf.mem
    have h2 : MemLp (χ.val * g i) p μ := hb.mul (hg i).tgt
    refine ⟨hm,h1.add h2,?_⟩
    have hh : Flux.der ball i (Flux.reg ball f) = Flux.reg ball (g i) := (hg i).eq
    change Flux.der ball i (Flux.reg ball (χ.val * f)) = _
    rw [Flux.cutDer χ hf.mem,hh,← Flux.regProduct _ hf.mem,← Flux.regProduct _ (hg i).tgt]
    exact (IndexGeometry.GEO12.InteriorLp.regAdd h1 h2).symm
  exact GaugeBounds.regDeriv hm h (fun i => GaugeBounds.regularZero (h i).tgt)

theorem lower_regular {f : X → ℝ} (h : GaugeBounds.Regular 1 p f)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hle : q ≤ p) : GaugeBounds.Regular 1 q f := by
  choose g hg using weak_derivative h
  have hf := h.mem.mono_exponent hle
  exact GaugeBounds.regDeriv hf (d := g) (fun i =>
    ⟨hf,(hg i).tgt.mono_exponent hle,(hg i).eq⟩) (fun i =>
      GaugeBounds.regularZero ((hg i).tgt.mono_exponent hle))

open P102.Sobolev in
omit [Fact (1 ≤ p)] in
theorem improve {f : X → ℝ} (h : GaugeBounds.Regular 1 2 f)
    (hp : p < 4) : MemLp f p μ := by
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have he : criticalExponent 4 2 = 4 := by norm_num [criticalExponent]; apply NNReal.eq; norm_num
  have h4 : MemLp f 4 μ := by
    have hh := GaugeBounds.doubleIntegrability (q := 2) (s := 2) (by norm_num)
      (by norm_num) (by rw [he]; norm_num)
      (show GaugeBounds.Regular 1 (↑(2 : ℝ≥0)) f by simpa using h)
    norm_num at hh
    exact hh
  exact h4.mono_exponent hp.le

variable {n : ℕ}

def SmoothDrift (a : Drift n) : Prop := ∀ l k j, ∃ f : X → ℝ,
  ContDiffOn ℝ ∞ f GaugeBounds.closed ∧ (sobolevUnderlying (a l k j) : X → ℝ) =ᵐ[μ] f

theorem drift_regular {a : Drift n} (ha : SmoothDrift a) {B} (hB : IsDrift a B)
    {u : Fin n → W} (hu : ∀ l, GaugeBounds.Regular 1 p (sobolevUnderlying (u l)))
    (l : Fin n) (j : D) : GaugeBounds.Regular 1 p (fun x => B u l x j) := by
  choose f hf he using fun k => ha l k j
  apply (GaugeBounds.regularSum (fun k => smooth_mul (hf k) (hu k))).congr
  filter_upwards [hB u l j,ae_all_iff.mpr he] with x hx hy
  simp only [hx,hy,Pi.mul_apply]

theorem regular_system [CompactSpace T] {m : Metrics T} {t : T}
    (hp : 2 < p) (h4 : p < 4) {a : Drift n} (ha : SmoothDrift a)
    {B} (hB : IsDrift a B) {b : Fin n → H}
    (hb : ∀ l j, GaugeBounds.Regular 1 p (fun x => b l x j))
    {u : Fin n → W} (hr : ∀ l, Normal m t (b l - B u l - grad (u l))) :
    ∀ l, GaugeBounds.Regular 2 p (sobolevUnderlying (u l)) := by
  let f (l : Fin n) (j : D) := (fun x => b l x j) - (fun x => B u l x j)
  have he (l : Fin n) (j : D) : ∀ᵐ x ∂μ,
      (b l - B u l - grad (u l)) x j = f l j x - components (u l) j x := by
    filter_upwards [Lp.coeFn_sub (b l - B u l) (grad (u l)),Lp.coeFn_sub (b l) (B u l),
      components_ae (u l)] with x hx hy hz
    simp only [hx,Pi.sub_apply,hy,PiLp.sub_apply,hz,f]
  have hw (l : Fin n) : GaugeBounds.Regular 1 2 (sobolevUnderlying (u l)) := ⟨u l,.rfl⟩
  have h2 (l : Fin n) : GaugeBounds.Regular 2 2 (sobolevUnderlying (u l)) :=
    regular_potential (by norm_num) (by norm_num) (hr l)
      (fun j => (lower_regular (hb l j) hp.le).sub (drift_regular ha hB hw l j))
      (he l) (Lp.memLp _) (fun _ => Lp.memLp _)
  have hi (l : Fin n) (j : D) : MemLp (components (u l) j) p μ :=
    improve (GaugeBounds.derivativeRegular (u l) (k := 1) (h2 l) j) h4
  have hv (l : Fin n) : GaugeBounds.Regular 1 p (sobolevUnderlying (u l)) :=
    GaugeBounds.regDeriv (improve (hw l) h4) (d := fun j => components (u l) j)
      (fun j => ⟨improve (hw l) h4,hi l j,
        sobolev_derivative_distribution ball 1 2 (u l) (P102.U4.firstSobolevIndex j)⟩)
      (fun j => GaugeBounds.regularZero (hi l j))
  exact fun l => regular_potential (by exact lt_trans (by norm_num) hp)
    (lt_trans h4 (by norm_num)) (hr l) (fun j => (hb l j).sub (drift_regular ha hB hv l j))
    (he l) (hv l).mem (hi l)
end Variational
end IndexGeometry.GEO12.Support.GaugeOpen

namespace IndexGeometry.GEO12.Support.GaugeOpen
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {T : Type} [TopologicalSpace T] {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
set_option backward.isDefEq.respectTransparency false
local instance : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
namespace Variational
open P102.U4.SlabPoincareProof P102.U4.SlabPoincareData
open P102.Sobolev.MeanZeroPoincare
open IndexGeometry.GEO12.BoundaryHodge.Localization
open scoped InnerProductSpace

theorem post {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜'] {k : ℕ}
    (L : 𝕜 →L[ℝ] 𝕜') (u : Sobolev 𝕜 ball k p) :
    ∃ v : Sobolev 𝕜' ball k p, ∀ α, (sobolevDerivative v α : X → 𝕜') =ᵐ[μ]
      fun x => L (sobolevDerivative u α x) := by
  let V : SobolevTuple 𝕜' ball k p :=
    WithLp.toLp 1 fun α => L.compLp (sobolevDerivative u α)
  have h : V ∈ sobolevSubmodule 𝕜' ball k p := by
    apply (mem_sobolevSubmodule_iff ball k p _).mpr
    rintro ⟨α,hα⟩
    apply (distributionPartial_eq_regularLp_iff ball p _ _ _).mp
    change distributionPartial α (regularDistribution ball (L.compLp (sobolevUnderlying u))) =
      regularDistribution ball (L.compLp (sobolevDerivative u ⟨α,hα⟩))
    induction α using Multiset.induction_on with
    | empty => exact derivative_zero 4 𝕜' ball _
    | @cons i α ih =>
      have hβ : α.card ≤ k := by simp at hα; omega
      let f := sobolevDerivative u ⟨α,hβ⟩
      let g := sobolevDerivative u ⟨i ::ₘ α,hα⟩
      have hd : distributionPartial {i} (regularDistribution ball f) =
          regularDistribution ball g := by
        unfold f g
        rw [← sobolev_derivative_distribution,← sobolev_derivative_distribution,← derivative_add]
        rfl
      conv_lhs => rw [show i ::ₘ α = {i} + α from rfl, derivative_add, ih hβ]
      obtain ⟨v,he,hv⟩ := (acl_characterization 4 (by decide) 𝕜 ball i f g
        (domainLp_locallyIntegrable ball p _) (domainLp_locallyIntegrable ball p _)).mp hd
      have hm := L.comp_memLp g
      have hl := locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable Fact.out)
      refine Eq.trans ?_ ((regular_injectivity 4 𝕜' ball _ _ hl
        (domainLp_locallyIntegrable ball p _)).mpr (EventuallyEq.symm (L.coeFn_compLp g)))
      refine acl_converse 4 (by decide) 𝕜' ball i _ _
        (domainLp_locallyIntegrable ball p _) hl ⟨L ∘ v,?_,?_⟩
      · exact EventuallyEq.trans (L.coeFn_compLp f) (he.fun_comp L)
      filter_upwards [hv] with z hz
      refine ⟨fun a b hab => L.lipschitzWith.comp_absolutelyContinuousOnInterval (hz.1 a b hab), ?_⟩
      filter_upwards [hz.2] with t ht
      exact L.hasFDerivAt.comp_hasDerivAt t ht
  exact ⟨⟨V,h⟩,fun α => L.coeFn_compLp _⟩

structure Frame (G : StructureGroup r) (n : ℕ) where
  π : Mat r →L[ℝ] Mat r
  mem : ∀ z, π z ∈ G.lie
  fix : ∀ z ∈ G.lie, π z = z
  e : Fin n → Mat r
  lie : ∀ l, e l ∈ G.lie
  coord : Fin n → Mat r →L[ℝ] ℝ
  dual : ∀ l k, coord l (e k) = if l = k then 1 else 0
  repr : ∀ z, (∑ l, coord l z • e l) = π z

theorem frame (G : StructureGroup r) : ∃ n, Nonempty (Frame G n) := by
  obtain ⟨π,hm,hf⟩ := projection G
  let n := Module.finrank ℝ G.lie
  let b := Module.finBasis ℝ G.lie
  let Q := π.codRestrict G.lie hm
  let coord (l : Fin n) := (b.coord l).toContinuousLinearMap.comp Q
  refine ⟨n,⟨π,hm,hf,fun i => (b i).val,fun i => (b i).property,coord,?_,?_⟩⟩
  · intro l k
    have h : Q (b k).val = b k := Subtype.ext (hf _ (b k).property)
    simp [coord,h,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  intro z
  have h := congrArg G.lie.subtype (b.sum_repr (Q z))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

variable {n : ℕ} {G : StructureGroup r}

def render (F : Frame G n) (u : Fin n → ℝ) : Mat r := ∑ l, u l • F.e l

theorem render_lie (F : Frame G n) (u : Fin n → ℝ) : render F u ∈ G.lie :=
  G.lie.sum_mem (fun l _ => G.lie.smul_mem _ (F.lie l))

theorem coord_render (F : Frame G n) (l : Fin n) (u : Fin n → ℝ) :
    F.coord l (render F u) = u l := by
  simp [render,map_sum,F.dual]

theorem frame_eq (F : Frame G n) (x y : Mat r) :
    F.π x = F.π y ↔ ∀ l, F.coord l x = F.coord l y := by
  rw [← F.repr,← F.repr]
  constructor
  · intro h l
    exact (coord_render F l (fun k => F.coord k x)).symm.trans
      ((congrArg (F.coord l) h).trans (coord_render F l (fun k => F.coord k y)))
  intro h
  simp only [h]

theorem linear_jet {k : ℕ} (L : Mat r →L[ℝ] ℝ) (a : Coeff ball p r k) :
    ∃ v : Scalar k p, ∀ α, (sobolevDerivative v α : X → ℝ) =ᵐ[μ]
      fun x => L (Matrix.of fun i j => sobolevDerivative (a i j) α x) := by
  let e := (Fintype.equivFin (Entries r)).symm
  let Q (l : Fin (dim r)) : ℂ →L[ℝ] ℝ := L (unitMat l) • GaugeBounds.part (e l).2.2
  choose v hv using fun l => post (Q l) (a (e l).1 (e l).2.1)
  refine ⟨∑ l, v l,fun α => ?_⟩
  let J := (PiLp.proj 1 (fun _ : SobolevIndex 4 k => DomainLp ℝ ball p) α).comp
    (sobolevSubmodule ℝ ball k p).subtypeL
  change (J (∑ l, v l) : X → ℝ) =ᵐ[μ] _
  rw [map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun l => hv l α] with x hx
  let z : Mat r := Matrix.of fun i j => sobolevDerivative (a i j) α x
  refine Eq.trans ?_ (congrArg L (expand z))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,smul_eq_mul,mul_comm]
  refine (hx l).trans ?_
  change L (unitMat l) * GaugeBounds.part (e l).2.2 _ = L _ * entry l z
  simp only [entry, GaugeBounds.part,e]
  split <;> rfl

theorem realize {k : ℕ} (F : Frame G n) (u : Fin n → Scalar k p) :
    ∃ w : Coeff ball p r k, ∀ α, ∀ᵐ x ∂μ,
      (Matrix.of fun i j => sobolevDerivative (w i j) α x) =
        render F (fun l => sobolevDerivative (u l) α x) := by
  let Q (i j : Fin r) (l : Fin n) : ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (F.e l i j)
  choose v hv using fun i j l => post (Q i j l) (u l)
  refine ⟨fun i j => ∑ l, v i j l,fun α => ?_⟩
  suffices ∀ i j, ∀ᵐ x ∂μ, sobolevDerivative (∑ l, v i j l) α x =
      render F (fun l => sobolevDerivative (u l) α x) i j by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (this i)] with x hx
    exact Matrix.ext hx
  intro i j
  let J := (PiLp.proj 1 (fun _ : SobolevIndex 4 k => DomainLp ℂ ball p) α).comp
    (sobolevSubmodule ℂ ball k p).subtypeL
  change ∀ᵐ x ∂μ, J (∑ l, v i j l) x = _
  rw [map_sum]
  refine Filter.EventuallyEq.trans (Lp.coeFn_fun_finsetSum _ _) ?_
  filter_upwards [ae_all_iff.mpr fun l => hv i j l α] with x hx
  rw [render,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun l _ => hx l

variable {n : ℕ} {G : StructureGroup r}

abbrev jet (j : D) : SobolevIndex 4 2 := ⟨{j},by simp⟩

theorem lower_jet (hp : 2 ≤ p) (v : Scalar 2 p) :
    ∃ u : W, (sobolevUnderlying u : X → ℝ) =ᵐ[μ] sobolevUnderlying v ∧
      ∀ j, (components u j : X → ℝ) =ᵐ[μ] sobolevDerivative v (jet j) := by
  let h (f : DomainLp ℝ ball p) := (Lp.memLp f).mono_exponent hp
  let f (g : DomainLp ℝ ball p) := (h g).toLp g
  have hr (g : DomainLp ℝ ball p) : regularDistribution ball (f g) = regularDistribution ball g :=
    (regular_injectivity 4 ℝ ball _ _ (domainLp_locallyIntegrable ball 2 _)
      (domainLp_locallyIntegrable ball p _)).mpr (h g).coeFn_toLp
  obtain ⟨u,hu,hd⟩ := firstOrder_graph ball 2 (f (sobolevUnderlying v))
    (fun j => f (sobolevDerivative v (jet j))) (by
      intro j
      rw [hr,hr]
      exact sobolev_derivative_distribution ball 2 p v (jet j))
  refine ⟨u,by rw [hu]; exact (h _).coeFn_toLp,fun j => ?_⟩
  change (firstWeakDerivative u j : X → ℝ) =ᵐ[μ] _
  rw [hd]
  exact (h _).coeFn_toLp

def Encodes (F : Frame G n) (v : Logs r p) (u : Fin n → W) : Prop :=
  (∀ᵐ x ∂μ, value v x = render F (fun l => sobolevUnderlying (u l) x)) ∧
    ∀ l j, ∀ᵐ x ∂μ, F.coord l (gradLog v j x) = components (u l) j x

theorem encode (hp : 2 ≤ p) (F : Frame G n) (v : Logs r p)
    (hv : ∀ᵐ x ∂μ, value v x ∈ G.lie) : ∃ u, Encodes F v u := by
  choose w hw using fun l => linear_jet (F.coord l) v
  choose u hu hd using fun l => lower_jet hp (w l)
  have eq (l) : ∀ᵐ x ∂μ, sobolevUnderlying (u l) x = F.coord l (value v x) :=
    (hu l).trans (hw l (zeroSobolevIndex 4 2))
  refine ⟨u,?_,fun l j => ((hd l j).trans (hw l (jet j))).symm⟩
  filter_upwards [hv,ae_all_iff.mpr eq] with x hx he
  simp only [he,render,F.repr,F.fix _ hx]

theorem decode (hp : 2 ≤ p) (F : Frame G n) (u : Fin n → W)
    (hu : ∀ l, GaugeBounds.Regular 2 p (sobolevUnderlying (u l))) :
    ∃ v : Logs r p, Encodes F v u := by
  choose w hw using hu
  obtain ⟨v,hv⟩ := realize F w
  have hd (l : Fin n) (j : D) : (components (u l) j : X → ℝ) =ᵐ[μ]
      sobolevDerivative (w l) (jet j) := by
    obtain ⟨z,hz,he⟩ := lower_jet hp (w l)
    have eq := sobolevUnderlying_injective ball 1 2 (Lp.ext (hz.trans (hw l)))
    subst z
    exact he j
  refine ⟨v,?_,?_⟩
  · filter_upwards [hv (zeroSobolevIndex 4 2),ae_all_iff.mpr hw] with x hx hy
    change value v x = render F (fun l => sobolevUnderlying (w l) x) at hx
    simp only [hx,hy]
  intro l j
  filter_upwards [hv (jet j),hd l j] with x hx hy
  change gradLog v j x = _ at hx
  rw [hx,coord_render,hy]

theorem centered_iff {F : Frame G n} {v : Logs r p} {u : Fin n → W}
    (h : Encodes F v u) : Centered v ↔ ∀ l, flatMean (u l) = 0 := by
  have hi (l : Fin n) : Integrable (fun x => sobolevUnderlying (u l) x • F.e l) μ :=
    ((Lp.memLp (sobolevUnderlying (u l))).integrable (by norm_num)).smul_const _
  have hm : Integrable (value v) μ :=
    (integrable_finsetSum _ (fun l _ => hi l)).congr (EventuallyEq.symm h.1)
  have he : (∫ x, value v x ∂μ) = render F (fun l => flatMean (u l)) := by
    rw [integral_congr_ae (show value v =ᵐ[μ] fun x => ∑ l, sobolevUnderlying (u l) x • F.e l
      from h.1),integral_finsetSum _ (fun l _ => hi l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_smul_const]
    change _ = integralLp ball 2 (sobolevUnderlying (u l)) • F.e l
    rw [integralLp_eq]
  let P (i j : Fin r) (b : Bool) := GaugeBounds.part b ∘L
    (Matrix.entryLinearMap ℝ ℂ i j : Mat r →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hc : Centered v ↔ (∫ x, value v x ∂μ) = 0 := by
    constructor
    · intro hz
      ext i j
      apply Complex.ext
      · exact ((P i j true).integral_comp_comm hm).symm.trans (hz i j true)
      · exact ((P i j false).integral_comp_comm hm).symm.trans (hz i j false)
    intro hz i j b
    exact ((P i j b).integral_comp_comm hm).trans (by rw [hz,map_zero])
  rw [hc,he]
  constructor
  · intro hz l
    have hh := congrArg (F.coord l) hz
    rwa [coord_render,map_zero] at hh
  intro hz
  simp [render,hz]

variable {n : ℕ} {G : StructureGroup r}

def comm (F : Frame G n) (l k : Fin n) : Mat r →L[ℝ] ℝ :=
  F.coord l ∘L (LinearMap.toContinuousLinearMap {
    toFun := fun z => z * F.e k - F.e k * z
    map_add' := by intros; rw [add_mul,mul_add]; abel
    map_smul' := by intros; rw [smul_mul_assoc,mul_smul_comm,smul_sub]; rfl } : Mat r →L[ℝ] Mat r)

def adMap (F : Frame G n) : Potential (dim r) 2 →L[ℝ] Drift n :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.pi fun k =>
    ContinuousLinearMap.pi fun j =>
      ∑ s, comm F l k (unitMat s) •
        ((ContinuousLinearMap.proj j : (D → W) →L[ℝ] W) ∘L ContinuousLinearMap.proj s)

theorem ad_small (F : Frame G n) (b : Potential (dim r) 2) :
    ‖adMap F b‖ ≤ ‖adMap F‖ * size b := by
  refine ((adMap F).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
  intro s
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
  intro j
  exact (Finset.single_le_sum (f := fun i => ‖b s i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun l => ∑ i, ‖b l i‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ s))

theorem ad_ae (F : Frame G n) {a : Forms r p} {b : Potential (dim r) 2} (hb : Represents a b)
    (l k : Fin n) (j : D) : ∀ᵐ x ∂μ, sobolevUnderlying (adMap F b l k j) x =
      comm F l k (value (a j) x) := by
  let c (s : Fin (dim r)) := comm F l k (unitMat s)
  let L := sobolevUnderlyingCLM (𝕜 := ℝ) ball 1 2
  have h : adMap F b l k j = ∑ s, c s • b s j := by
    simp [adMap,c]
  rw [h]
  change ∀ᵐ x ∂μ, L (∑ s, c s • b s j) x = _
  rw [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun s => L (c s • b s j)),
    ae_all_iff.mpr (fun s => Lp.coeFn_smul (c s) (L (b s j))),
    ae_all_iff.mpr (fun s => hb s j)] with x hx hy hz
  refine hx.trans (Eq.trans ?_ (congrArg (comm F l k) (expand (value (a j) x))))
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul,map_smul,hy,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  exact congrArg (· * c s) (hz s)

theorem ad_smooth (F : Frame G n) {a : Forms r p} {b : Potential (dim r) 2}
    (hb : Represents a b) (hs : ∀ j, SmoothRep (a j)) : SmoothDrift (adMap F b) := by
  intro l k j
  obtain ⟨f,hf,hc⟩ := hs j
  have hd : ContDiffOn ℝ ∞ f K := by
    let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    exact L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i =>
      contDiffOn_pi.mpr (hc i))
  refine ⟨fun x => comm F l k (f x),?_,?_⟩
  · rw [GaugeBounds.closed_eq]
    exact (comm F l k).contDiff.comp_contDiffOn hd
  filter_upwards [ad_ae F hb l k j,hf] with x hx hy
  rw [hx,hy]

theorem form_coordinates (hp : 2 ≤ p) (F : Frame G n) (b : Forms r p) :
    ∃ w : Fin n → H, (∀ l j, GaugeBounds.Regular 1 p (fun x => w l x j)) ∧
      ∀ l j, ∀ᵐ x ∂μ, w l x j = F.coord l (value (b j) x) := by
  choose u hu using fun l j => linear_jet (F.coord l) (b j)
  have hv (l j) : GaugeBounds.Regular 1 p (fun x => F.coord l (value (b j) x)) :=
    ⟨u l j,hu l j (zeroSobolevIndex 4 1)⟩
  let V (l j) := (hv l j).mem.mono_exponent hp
  let f (l j) := (V l j).toLp _
  let e (j : D) := euclideanSingleCLM (𝕜 := ℝ) j
  let w (l : Fin n) : H := ∑ j, (e j).compLp (f l j)
  have h (l : Fin n) (j : D) : ∀ᵐ x ∂μ, w l x j = F.coord l (value (b j) x) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (e i).compLp (f l i)),
      ae_all_iff.mpr (fun i => (e i).coeFn_compLp (f l i)),(V l j).coeFn_toLp]
      with x hx hy hz
    unfold w
    rw [hx]
    simp only [Finset.sum_apply,hy]
    simp [e,euclideanSingleCLM]
    exact hz
  exact ⟨w,fun l j => (hv l j).congr (EventuallyEq.symm (h l j)),h⟩

variable {n : ℕ} {G : StructureGroup r}

theorem coord_comm (F : Frame G n) (l : Fin n) (z : Mat r) (u : Fin n → ℝ) :
    F.coord l (z * render F u - render F u * z) =
      ∑ k, comm F l k z * u k := by
  unfold render
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem coord_covariant {F : Frame G n} {a c : Forms r p} {d : Potential (dim r) 2}
    (hd : Represents a d) {B} (hB : IsDrift (adMap F d) B)
    {v : Logs r p} {u : Fin n → W} (hu : Encodes F v u) (hc : Covariant a v c)
    (l : Fin n) (j : D) : ∀ᵐ x ∂μ, F.coord l (value (c j) x) =
      grad (u l) x j + B u l x j := by
  filter_upwards [hc,hu.1,hu.2 l j,components_ae (u l),hB u l j,
    ae_all_iff.mpr (fun k => ad_ae F hd l k j)] with x hx hv he hg hb ha
  rw [hx,map_add,hv,he,hg,hb,coord_comm]
  simp only [ha]

theorem test_diff (m : Metrics T) (t : T) (F : Frame G n) (l : Fin n)
    (b c : Forms r p) (R : H) (hR : ∀ j, ∀ᵐ x ∂μ,
      R x j = F.coord l (value (b j) x) - F.coord l (value (c j) x)) :
    Normal m t R ↔ ∀ φ : Test,
      F.coord l (weakTest m t φ (fun i => value (c i))) =
      F.coord l (weakTest m t φ (fun i => value (b i))) := by
  have he (φ : Test) :
      (∫ x, m.density t x * (∑ i, ∑ j, m.inv t x i j * R x j * partialAt φ.val i x) ∂μ) =
        F.coord l (weakTest m t φ (fun i => value (b i))) -
        F.coord l (weakTest m t φ (fun i => value (c i))) := by
    obtain ⟨_,h⟩ := weakCLM (p := p) (r := r) m t φ
    unfold weakTest
    rw [← map_sub,← integral_sub (h b).2 (h c).2]
    refine Eq.trans ?_ ((F.coord l).integral_comp_comm ((h b).2.sub (h c).2))
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hR] with x hx
    simp only [hx,testField,testWeight,map_sub,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  constructor
  · intro h φ
    exact (sub_eq_zero.mp ((he φ).symm.trans (h φ.val φ.property))).symm
  intro h φ hφ
  exact (he ⟨φ,hφ⟩).trans (sub_eq_zero.mpr (h _).symm)

theorem encodes_lie {F : Frame G n} {v : Logs r p} {u : Fin n → W}
    (h : Encodes F v u) : ∀ᵐ x ∂μ, value v x ∈ G.lie := by
  filter_upwards [h.1] with x hx
  rw [hx]
  exact render_lie _ _

open scoped Matrix.Norms.Operator in
theorem covariant_exists {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hp : 2 < q) (h4 : q < 4)
    (a : Forms r q) (v : Logs r q) (hv : ∀ᵐ x ∂μ, value v x ∈ G.lie) :
    ∃ c, Covariant a v c := by
  obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry (0 : X) 1 one_pos
  obtain ⟨o,M,_,U,_,_,hU,ho,_,_,hu,_,ho',_,_,_⟩ :=
    IndexGeometry.GEO12.GaugeSpaces.localGroupAction e ball he q hp h4 r G
  obtain ⟨E,_,hE0,hE,_,hex,_⟩ :=
    IndexGeometry.GEO12.GaugeSpaces.exponentialChart e ball he q hp h4 r G
  have h0 : E 0 = o := by
    apply IndexGeometry.GEO12.GaugeSpaces.coeff_ext
    filter_upwards [hE0,ho] with x hx hy
    exact hx.trans hy.symm
  obtain ⟨c,hc,_⟩ := actionCurve G a v hv E U hE hex hU hu (by rw [h0,ho'])
  exact ⟨c,hc⟩

theorem compatible {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hp : 2 < q) (h4 : q < 4)
    (m : Metrics T) (t : T) {F : Frame G n} {a b : Forms r q} {d : Potential (dim r) 2}
    (hd : Represents a d) {B} (hB : IsDrift (adMap F d) B)
    {w : Fin n → H} (hw : ∀ l j, ∀ᵐ x ∂μ, w l x j = F.coord l (value (b j) x))
    {v : Logs r q} {u : Fin n → W} (hu : Encodes F v u) :
    ((∀ᵐ x ∂μ, value v x ∈ G.lie) ∧ Centered v) ∧
      (∀ φ : Test, F.π (weakTest m t φ (covariantField a v)) =
        F.π (weakTest m t φ (fun i => value (b i)))) ↔
    ∀ l, flatMean (u l) = 0 ∧ Normal m t (w l - B u l - grad (u l)) := by
  obtain ⟨c,hc⟩ := covariant_exists hp h4 a v (encodes_lie hu)
  have he (l : Fin n) (j : D) : ∀ᵐ x ∂μ, (w l - B u l - grad (u l)) x j =
      F.coord l (value (b j) x) - F.coord l (value (c j) x) := by
    filter_upwards [Lp.coeFn_sub (w l - B u l) (grad (u l)),Lp.coeFn_sub (w l) (B u l),
      hw l j,coord_covariant hd hB hu hc l j] with x hx hy hz ht
    simp only [hx,Pi.sub_apply,hy,PiLp.sub_apply,hz,ht]
    ring
  have h (l : Fin n) := test_diff m t F l b c _ (he l)
  simp only [encodes_lie hu,true_and,centered_iff hu,← test_covariant m t _ hc,frame_eq,h]
  exact ⟨fun ⟨h₁,h₂⟩ l => ⟨h₁ l,fun φ => h₂ φ l⟩,
    fun H => ⟨fun l => (H l).1,fun φ l => (H l).2 φ⟩⟩

theorem weak_neumann : WeakNeumann := by
  intro T _ _ m r G q _ hq h4
  obtain ⟨n,⟨F⟩⟩ := frame G
  obtain ⟨δ,hδ,hs⟩ := weak_system m n
  have hK : 0 < ‖adMap F‖ + 1 := by positivity
  refine ⟨δ / (‖adMap F‖ + 1),by positivity,?_⟩
  intro t a d _ hsmooth _ hd hsize
  have hsmall : ‖adMap F d‖ ≤ δ := by
    refine (ad_small F d).trans (le_trans ?_ ((lt_div_iff₀ hK).mp hsize).le)
    rw [mul_add,mul_one,mul_comm]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨B,hB,h⟩ := hs t _ hsmall
  refine ⟨F.π,F.mem,F.fix,fun b => ?_⟩
  have hp : 2 < (q : ℝ≥0∞) := by exact_mod_cast hq
  have ht : (q : ℝ≥0∞) < 4 := by exact_mod_cast h4
  obtain ⟨w,hw,hw'⟩ := form_coordinates hp.le F b
  obtain ⟨u,hu,huniq⟩ := h w
  have hreg := regular_system hp ht (ad_smooth F hd hsmooth) hB hw (fun l => (hu l).2)
  obtain ⟨v,hv⟩ := decode hp.le F u hreg
  refine ⟨v,(compatible hq h4 m t hd hB hw' hv).mpr hu,?_⟩
  intro z hz
  obtain ⟨y,hy⟩ := encode hp.le F z hz.1.1
  have he := huniq y ((compatible hq h4 m t hd hB hw' hy).mp hz)
  subst y
  apply IndexGeometry.GEO12.GaugeSpaces.coeff_ext
  filter_upwards [hy.1,hv.1] with x hx hy'
  exact hx.trans hy'.symm

end Variational

theorem openness : Specs.IndexGeometry.GEO12.GaugeOpen.openness :=
  openness_of_neumann Variational.weak_neumann

end IndexGeometry.GEO12.Support.GaugeOpen
