import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDComplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSectionSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBallGeometry
import MathGenome.Internal.FourierSobolev.P102.Sobolev.Rellich

noncomputable section
open scoped Manifold
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev
open scoped NNReal ENNReal ContDiff Matrix
namespace IndexGeometry.GEO12.ASD.Obstruction.Localization
open GaugeSpaces

/-- Transfer precompactness through a distance estimate on parameters.
No choice of a global inverse on the ambient product is needed. -/
theorem compactTransfer {V Y Z : Type} [MetricSpace Y] [CompleteSpace Y] [MetricSpace Z]
    (s : Set V) (f : V → Y) (u : V → Z) (C : ℝ) (hC : 0 < C)
    (bound : ∀ a b, dist (f a) (f b) ≤ C * dist (u a) (u b))
    (hu : TotallyBounded (u '' s)) :
    ∃ K : Set Y, IsCompact K ∧ ∀ a ∈ s, f a ∈ K := by
  refine ⟨closure (f '' s), ?_, fun a ha => subset_closure ⟨a,ha,rfl⟩⟩
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨t,ht,hfin,hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hu (ε / C) (by positivity)
  choose v hv he using fun z : t => ht z.property
  refine ⟨Set.range (fun z => f (v z)), ?_, ?_⟩
  · letI := hfin.fintype
    exact Set.finite_range _
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨z,hz,hd⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_image_of_mem u ha))
  let j : t := ⟨z,hz⟩
  refine Set.mem_iUnion₂.mpr ⟨_,⟨j,rfl⟩, (bound a (v j)).trans_lt ?_⟩
  rw [he j, mul_comm]
  exact (lt_div_iff₀ hC).mp hd

structure Ball where
  center : X
  radius : ℝ
  pos : 0 < radius

def Ball.domain (D : Ball) : Opens X := ⟨Metric.ball D.center D.radius, Metric.isOpen_ball⟩

variable {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]

theorem ballCompact (D : Ball) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : p < 4 → q < criticalExponent 4 p) :
    Rellich.CompactLpInclusion ℂ D.domain p q := by
  obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry D.center D.radius D.pos
  exact Rellich.lebesgue 3 e D.domain he p q hp hq (by norm_num; exact hr) ℂ

theorem twiceRange (hp : 2 < p) (h : p < 4) : 2*p < criticalExponent 4 p := by
  norm_num [criticalExponent]
  rw [lt_div_iff₀ (tsub_pos_iff_lt.mpr h)]
  have lt : 4 - p < 2 := by
    rw [tsub_lt_iff_right h.le]
    exact lt_of_eq_of_lt (by norm_num : (4:ℝ≥0) = 2 + 2) (add_lt_add_right hp 2)
  calc
    _ < 2*p*2 := mul_lt_mul_of_pos_left lt (by positivity)
    _ = _ := by ring

open IndexGeometry.GEO12.Geometry Gauge
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {g : RiemannianMetric M} {A : Loc M r 1} {P : ChartPartition M}
  {V : Submodule ℝ (Loc M r 1)}

/-- Local comparison data for scalar coordinates on relatively compact balls. -/
structure Coordinates (g : RiemannianMetric M) (A : Loc M r 1) (P : ChartPartition M)
    (G : StructureGroup r) (V : Submodule ℝ (Loc M r 1))
    (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] where
  I : Type
  [finite : Fintype I]
  D : I → Ball
  u : ∀ i, V →ₗ[ℝ] P102.U4.Sobolev ℂ (D i).domain 1 p
  C : ℝ
  pos : 0 < C
  upper : ∀ i b, ‖u i b‖ ≤ C * wOne g A P p G b.val
  lower : ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], ∃ L : ℝ, 0 < L ∧
    ∀ (b : V) (v : ∀ i, DomainLp ℂ (D i).domain q),
      (∀ i, (v i : X → ℂ) =ᵐ[volume.restrict ((D i).domain : Set X)]
        sobolevUnderlying (u i b)) → lp g P q G b.val ≤ L * ‖v‖

attribute [instance] Coordinates.finite
namespace Coordinates

variable (c : Coordinates g A P G V p)

include c in
theorem rellich (E : Completion g P G V (lp g P p G)) :
    ∃ K : Set E.space.E, IsCompact K ∧
      ∀ b : V, wOne g A P p G b.val ≤ 1 → E.inc b ∈ K := by
  have localCompact (i : c.I) :
      Rellich.CompactLpInclusion ℂ (c.D i).domain p p := by
    obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry _ _ (c.D i).pos
    exact Rellich.same_exponent 3 e (c.D i).domain he ℂ p ENNReal.coe_ne_top
  choose J _ hj hk using localCompact
  let F (b : V) (i : c.I) := J i (c.u i b)
  obtain ⟨L,hL,h⟩ := c.lower p
  let s := {b : V | wOne g A P p G b.val ≤ 1}
  refine compactTransfer s E.inc F L hL ?_ ?_
  · intro a b
    rw [dist_eq_norm, ← map_sub, E.norm, dist_eq_norm]
    apply h
    intro i
    change (⇑(J i (c.u i a) - J i (c.u i b))) =ᵐ[_] _
    rw [← map_sub, ← map_sub]
    exact hj i _
  · have hK := isCompact_pi_infinite fun i =>
      hk i (Metric.closedBall 0 c.C) Metric.isBounded_closedBall
    apply hK.totallyBounded.subset
    rintro _ ⟨b,hb,rfl⟩ i
    refine subset_closure ⟨c.u i b, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (c.upper i b).trans (mul_le_of_le_one_right c.pos.le hb)

include c in
theorem embedding (hp : 2 < p) (hp4 : p < 4)
    (hn : ∀ b : V, 0 ≤ wOne g A P p G b.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : V, lp g P (2*(p:ℝ)) G b.val ≤ C * wOne g A P p G b.val := by
  have h1 : 1 ≤ p := le_trans (by norm_num) hp.le
  have h2 : 1 ≤ 2*p := h1.trans (by rw [two_mul]; exact le_self_add)
  letI : Fact (1 ≤ ((2*p : ℝ≥0) : ℝ≥0∞)) := ⟨by exact_mod_cast h2⟩
  choose J _ hj _ using fun i => ballCompact (c.D i) h1 h2 (fun _ => twiceRange hp hp4)
  obtain ⟨L,hL,h⟩ := c.lower (2*p)
  let N := ‖fun i => J i‖
  have hN : 0 ≤ N := norm_nonneg _
  refine ⟨L * (N * c.C), mul_nonneg hL.le (mul_nonneg hN c.pos.le), fun b => ?_⟩
  have hq := h b (fun i => J i (c.u i b)) (fun i => hj i _)
  rw [NNReal.coe_mul, NNReal.coe_ofNat] at hq
  refine hq.trans ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hN (mul_nonneg c.pos.le (hn b)))).mpr ?_
  intro i
  exact ((J i).le_opNorm _).trans (mul_le_mul (norm_le_pi_norm J i)
    (c.upper i b) (norm_nonneg _) hN)

end Coordinates
end IndexGeometry.GEO12.ASD.Obstruction.Localization

namespace IndexGeometry.GEO12.ASD.Obstruction.LocalTensor
open IndexGeometry.GEO12.Geometry Gauge Filter C601 Support.HodgeSquare
open scoped Matrix.Norms.Elementwise Topology Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

-- The split draft's tensor calculation, isolated from the parent implementation.
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {A : Loc M r 1} {x a : M} {o : Orientation M} {dim : M.dim = 4}
    (g : RiemannianMetric M)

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

lemma derivative_nonneg (hA : PrincipalConnection B A) (b : forms B 1) (x : M) :
    0 ≤ derivativePair g A x b b := by
  obtain ⟨e,he⟩ := existsON g x
  rw [derivativePair_on g A b b he]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    inner_nonneg (G := G) (nabla_mem g hA b _ _)

lemma splitNorm (P : ChartPartition M) (p : ℝ) (b : forms B 1) :
    wOne g A P p G b.val = lp g P p G b.val +
      (Gauge.integral g P fun x => derivativePair g A x b b ^ (p/2)) ^ p⁻¹ := by
  simp only [derivativePair_formula]
  rfl

lemma positiveIntegral (P : ChartPartition M) (f : M → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ Gauge.integral g P f :=
  tsum_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (hf _) (Real.sqrt_nonneg _)

lemma wOne_nonneg (P : ChartPartition M) (p : ℝ) (hA : PrincipalConnection B A)
    (b : forms B 1) : 0 ≤ wOne g A P p G b.val := by
  rw [splitNorm, lp]
  exact add_nonneg
    (Real.rpow_nonneg (positiveIntegral g P _ fun x =>
      Real.rpow_nonneg (one_square g b x).1 _) _)
    (Real.rpow_nonneg (positiveIntegral g P _ fun x =>
      Real.rpow_nonneg (derivative_nonneg g hA b x) _) _)

end IndexGeometry.GEO12.ASD.Obstruction.LocalTensor

namespace IndexGeometry.GEO12.ASD.Obstruction.Localization
open IndexGeometry.GEO12.Geometry Gauge

theorem ofCoordinates
    (loc : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
      ∀ (P : ChartPartition M) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p →
        Nonempty (Coordinates g A P G (forms B 1) p)) :
    Spec.sectionRellich ∧ Spec.sectionEmbedding := by
  constructor
  · intro M hc r G B g o dim A h P p hp V hV E
    have e : V = forms B 1 :=
      SetLike.ext fun u => (hV u).trans ((sections_forms B 1) u).symm
    subst V
    let t : ℝ≥0 := ⟨p, by linarith⟩
    have ht : 2 < t := by exact_mod_cast (show (2 : ℝ) < t.val from hp)
    have h1 : 1 ≤ t := le_trans (by norm_num) ht.le
    letI : Fact (1 ≤ (t : ℝ≥0∞)) := ⟨by exact_mod_cast h1⟩
    obtain ⟨c⟩ := loc hc B g o dim A h P t ht
    exact c.rellich E
  · intro M hc r G B g o dim A h P p hp hp4 V hV
    have e : V = forms B 1 :=
      SetLike.ext fun u => (hV u).trans ((sections_forms B 1) u).symm
    subst V
    let t : ℝ≥0 := ⟨p, by linarith⟩
    have ht : 2 < t := by exact_mod_cast (show (2 : ℝ) < t.val from hp)
    have ht4 : t < 4 := by exact_mod_cast (show t.val < (4 : ℝ) from hp4)
    have h1 : 1 ≤ t := le_trans (by norm_num) ht.le
    letI : Fact (1 ≤ (t : ℝ≥0∞)) := ⟨by exact_mod_cast h1⟩
    obtain ⟨c⟩ := loc hc B g o dim A h P t ht
    exact c.embedding ht ht4 (LocalTensor.wOne_nonneg g P p h.1)

end IndexGeometry.GEO12.ASD.Obstruction.Localization

namespace IndexGeometry.GEO12.ASD.Obstruction.LocalTensor
open IndexGeometry.GEO12.Geometry Gauge Filter C601 Support.HodgeSquare
open scoped Matrix.Norms.Elementwise Topology Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {A : Loc M r 1} {x a : M} {g : RiemannianMetric M}

lemma value_local (b : forms B 1) (ha : x ∈ B.patch a) {e : Frame M x}
    (he : orthonormal g x e) :
    formPair g (fun u v => G.inner u v) (b.val x) (b.val x) x =
      ∑ i, G.inner (L (b.val a) x (e i)) (L (b.val a) x (e i)) := by
  rw [pair1_eq]
  let f := L (b.val x) x
  change traceMetric g x (fun v w => G.inner (f v) (f w)) = _
  rw [trace_pair_on G he f f]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : f (e i) = (B.t a x x)ᴴ * L (b.val a) x (e i) * B.t a x x :=
    b.property.1.2 a x x ⟨ha,B.covers x⟩ _
  rw [eq]
  have m : L (b.val a) x (e i) ∈ G.lie := (b.property.1.1 a).2 x ha _
  exact G.invariant _ (B.group a x x ⟨ha,B.covers x⟩) _ m _ m

lemma derivative_local (hA : PrincipalConnection B A) (b : forms B 1)
    (ha : x ∈ B.patch a) (Y : Fin M.dim → TangentField M)
    (hY : ∀ i, ∀ᶠ y in 𝓝 x, VF y (Y i)) {e : Frame M x}
    (he : orthonormal g x e) (eq : ∀ i, e i = Y i x) :
    derivativePair g A x b b = ∑ j, ∑ i,
      let u := covOne g (A a) (b.val a) x (Y j) (Y i)
      G.inner u u := by
  rw [derivativePair_on g A b b he]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [eq i,eq j,nabla_local g hA b ha (hY i).self_of_nhds (hY j)]
  have m := cov_mem g hA b ha (Y i) (hY j)
  exact G.invariant _ (B.group a x x ⟨ha,B.covers x⟩) _ m _ m

end IndexGeometry.GEO12.ASD.Obstruction.LocalTensor

namespace IndexGeometry.GEO12.ASD.Obstruction.Localization
open GaugeSpaces
open scoped Distributions
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens X}

/-- Realize a classical coefficient in the weak graph, keeping its exact sum norm. -/
theorem classicalLift (f : X → ℂ) (hs : ContDiffOn ℝ ∞ f Ω)
    (hm : ∀ α : SobolevIndex 4 1,
      MemLp (multiPartial f α.val) p (volume.restrict (Ω : Set X))) :
    ∃ u : P102.U4.Sobolev ℂ Ω 1 p,
      (sobolevUnderlying u : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)] f ∧
      ‖u‖ = ∑ α : SobolevIndex 4 1,
        (eLpNorm (multiPartial f α.val) p (volume.restrict (Ω : Set X))).toReal := by
  have hf : MemLp f p (volume.restrict (Ω : Set X)) := by
    simpa [zeroSobolevIndex, multiPartial, partialWord] using hm (zeroSobolevIndex 4 1)
  let v : DomainLp ℂ Ω p := hf.toLp f
  have hr : regularDistribution Ω v = regularDistribution Ω f :=
    (regular_injectivity 4 ℂ Ω v f (domainLp_locallyIntegrable Ω p v)
      ((domainLp_locallyIntegrable Ω p v).congr hf.coeFn_toLp)).mpr hf.coeFn_toLp
  have he (α : SobolevIndex 4 1) :
      distributionPartial α.val (regularDistribution Ω v) =
        regularDistribution Ω ((hm α).toLp (multiPartial f α.val)) := by
    rw [hr, derivative_classicalCompatibility 4 ℂ Ω α.val f (hs.of_le (by simp))]
    exact (regular_injectivity 4 ℂ Ω _ _ ((domainLp_locallyIntegrable Ω p ((hm α).toLp _)).congr (hm α).coeFn_toLp)
      (domainLp_locallyIntegrable Ω p _)).mpr (hm α).coeFn_toLp.symm
  have hv : HasSobolevDerivatives Ω 1 p v := fun α ha => ⟨_,he ⟨α,ha⟩⟩
  obtain ⟨u,hu⟩ := (Set.ext_iff.mp (sobolev_range Ω 1 p) v).mpr hv
  refine ⟨u, by rw [hu]; exact hf.coeFn_toLp, ?_⟩
  rw [sobolev_norm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have eq := sobolev_derivative_unique Ω 1 p u α ((hm α).toLp (multiPartial f α.val))
    (by rw [hu]; exact he α)
  rw [← eq, Lp.norm_toLp]

end IndexGeometry.GEO12.ASD.Obstruction.Localization

namespace IndexGeometry.GEO12.ASD.Obstruction.Localization
open GaugeSpaces
open scoped Distributions
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens X}

theorem linearLift {V : Type} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] (X → ℂ)) (hs : ∀ b, ContDiffOn ℝ ∞ (f b) Ω)
    (hm : ∀ b, ∀ α : SobolevIndex 4 1,
      MemLp (multiPartial (f b) α.val) p (volume.restrict (Ω : Set X))) :
    ∃ u : V →ₗ[ℝ] P102.U4.Sobolev ℂ Ω 1 p, ∀ b,
      (sobolevUnderlying (u b) : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)] f b ∧
      ‖u b‖ = ∑ α : SobolevIndex 4 1,
        (eLpNorm (multiPartial (f b) α.val) p (volume.restrict (Ω : Set X))).toReal := by
  choose v hv hn using fun b => classicalLift (f b) (hs b) (hm b)
  refine ⟨⟨⟨v, ?_⟩, ?_⟩, fun b => ⟨hv b, hn b⟩⟩
  · intro b c
    apply sobolevUnderlying_injective Ω 1 p
    apply Lp.ext
    filter_upwards [hv (b+c), hv b, hv c,
      Lp.coeFn_add (sobolevUnderlying (v b)) (sobolevUnderlying (v c))] with x h h1 h2 h3
    rw [map_add, Pi.add_apply] at h
    exact h.trans ((congrArg₂ (· + ·) h1.symm h2.symm).trans h3.symm)
  · intro t b
    apply sobolevUnderlying_injective Ω 1 p
    apply Lp.ext
    filter_upwards [hv (t • b), hv b, Lp.coeFn_smul t (sobolevUnderlying (v b))] with x h h1 h2
    rw [map_smul, Pi.smul_apply] at h
    exact h.trans ((congrArg (t • ·) h1.symm).trans h2.symm)

end IndexGeometry.GEO12.ASD.Obstruction.Localization

namespace IndexGeometry.GEO12.ASD.Obstruction.LocalTensor
open Gauge
open scoped Matrix.Norms.Elementwise

private lemma normComparison {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : U →ₗ[ℝ] W) (hf : Function.Injective f) :
    ∃ C : ℝ, 0 < C ∧ ∀ a, ‖f a‖ ≤ C * ‖a‖ ∧ ‖a‖ ≤ C * ‖f a‖ := by
  obtain ⟨K,hK,h⟩ := f.injective_iff_antilipschitz.mp hf
  let F := f.toContinuousLinearMap
  refine ⟨max ‖F‖ K, lt_of_lt_of_le (by exact_mod_cast hK) (le_max_right _ _), fun a => ⟨?_,?_⟩⟩
  · exact (F.le_opNorm a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have ha := h.le_mul_dist a 0
    rw [dist_zero_right, map_zero, dist_zero_right] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable {r : ℕ} (G : StructureGroup r)

@[instance_reducible] def lieCore : InnerProductSpace.Core ℝ G.lie where
  inner a b := G.inner a.val b.val
  conj_inner_symm a b := G.symm _ b.property _ a.property
  re_inner_nonneg a := by
    change 0 ≤ G.inner a.val a.val
    by_cases e : a.val = 0
    · simp [e]
    exact (G.positive _ a.property e).le
  add_left a b c := by simp [map_add]
  smul_left a b t := by simp
  definite a h := by
    apply Subtype.ext
    by_contra hn
    exact (G.positive _ a.property hn).ne' h

lemma lieComparison :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ G.lie,
      ‖a‖ ≤ C * Real.sqrt (G.inner a a) ∧ Real.sqrt (G.inner a a) ≤ C * ‖a‖ := by
  let := lieCore G
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := G.lie)
  let := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ) (F := G.lie)
  obtain ⟨C,hC,h⟩ := normComparison G.lie.subtype G.lie.subtype_injective
  exact ⟨C,hC,fun a ha => h ⟨a,ha⟩⟩

end IndexGeometry.GEO12.ASD.Obstruction.LocalTensor

namespace IndexGeometry.GEO12.ASD.Obstruction.Localization
open GaugeSpaces IndexGeometry.GEO12.Geometry Gauge
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  {g : RiemannianMetric M} {A : Loc M r 1} {P : ChartPartition M}
  {V : Submodule ℝ (Loc M r 1)} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- It suffices to bound the classical scalar partials in individual balls and
recover the global value norm from the local Lebesgue norms. -/
theorem coordinatesOfClassical {I : Type} [Fintype I] (D : I → Ball)
    (f : I → V →ₗ[ℝ] (X → ℂ))
    (smooth : ∀ i b, ContDiffOn ℝ ∞ (f i b) (D i).domain)
    (C : ℝ) (hC : 0 < C)
    (upper : ∀ i b, ∀ α : SobolevIndex 4 1,
      let μ := volume.restrict ((D i).domain : Set X)
      let d := multiPartial (f i b) α.val
      MemLp d p μ ∧ (eLpNorm d p μ).toReal ≤ C * wOne g A P p G b.val)
    (lower : ∀ q : ℝ≥0, 1 ≤ q → ∃ L : ℝ, 0 < L ∧ ∀ b : V, ∀ t : ℝ, 0 ≤ t →
      (∀ i, (eLpNorm (f i b) q (volume.restrict ((D i).domain : Set X))).toReal ≤ t) →
      lp g P q G b.val ≤ L * t) :
    Nonempty (Coordinates g A P G V p) := by
  choose u hu using fun i => linearLift (p := p) (f i) (smooth i)
    (fun b α => (upper i b α).1)
  haveI : Nonempty (SobolevIndex 4 1) := ⟨zeroSobolevIndex 4 1⟩
  refine ⟨{ I := I, D := D, u := u, C := Fintype.card (SobolevIndex 4 1) * C,
            pos := by positivity,
            upper := ?_, lower := ?_ }⟩
  · intro i b
    rw [(hu i b).2, mul_assoc]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun α _ => (upper i b α).2)
  · intro q hq
    obtain ⟨L,hL,h⟩ := lower q (by exact_mod_cast hq.out)
    refine ⟨L,hL,fun b v hv => h b _ (norm_nonneg v) fun i => ?_⟩
    rw [← eLpNorm_congr_ae ((hv i).trans (hu i b).1), ← Lp.norm_def]
    exact norm_le_pi_norm v i

end IndexGeometry.GEO12.ASD.Obstruction.Localization

namespace IndexGeometry.GEO12.ASD.Obstruction.Localization
open IndexGeometry.GEO12.Geometry Gauge Filter Set GaugeSpaces
open scoped Manifold Topology
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}

/-- The frame and principal trivialization extend beyond the whole closed ball. -/
structure Patch (B : Principal M G) (g : RiemannianMetric M) (a : M) where
  U : Set M
  op : IsOpen U
  sub : U ⊆ B.patch a
  frame : ∀ x : M, Frame M x
  smooth : FrameOn M U frame
  onb : ∀ x ∈ U, orthonormal g x (frame x)
  L : X ≃L[ℝ] (Fin M.dim → ℝ)
  R : ℝ
  pos : 0 < R
  inside : let e := extChartAt M.model a
           Metric.closedBall (L.symm (e a)) R ⊆ L ⁻¹' (interior e.target ∩ e.symm ⁻¹' U)

theorem patchExists (hc : Closed M) (hd : M.dim = 4) (B : Principal M G) (g : RiemannianMetric M)
    (a : M) : Nonempty (Patch B g a) := by
  obtain ⟨V,ho,ha,b,hb,hon⟩ := Support.HodgeAdjoint.localFrameON g a
  let e := extChartAt M.model a
  have h : M.model.IsInteriorPoint a := by
    apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint a).mpr
    change a ∉ M.model.boundary M
    rw [hc.2]
    simp
  have ht : e.target ∈ 𝓝 (e a) := mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp h)
  have hu : e.symm ⁻¹' (V ∩ B.patch a) ∈ 𝓝 (e a) := by
    apply (continuousAt_extChartAt_symm a).preimage_mem_nhds
    apply (ho.inter (B.opened a)).mem_nhds
    rw [e.left_inv (mem_extChartAt_source a)]
    exact ⟨ha,B.covers a⟩
  let L : X ≃L[ℝ] (Fin M.dim → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [X, Space, finrank_euclideanSpace, hd])
  have hL : L ⁻¹' (interior e.target ∩ e.symm ⁻¹' (V ∩ B.patch a)) ∈ 𝓝 (L.symm (e a)) := by
    apply L.continuous.continuousAt.preimage_mem_nhds
    rw [L.apply_symm_apply]
    exact inter_mem (interior_mem_nhds.mpr ht) hu
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hL
  exact ⟨⟨_,ho.inter (B.opened a),inter_subset_right,b,
    fun i => (hb i).mono inter_subset_left,fun x hx => hon x hx.1,
    L,R/2,half_pos hR,(Metric.closedBall_subset_ball (half_lt_self hR)).trans hsub⟩⟩

def Patch.region {B : Principal M G} {g : RiemannianMetric M} {a : M}
    (d : Patch B g a) : Set M :=
  let e := extChartAt M.model a
  e.source ∩ e ⁻¹' (d.L.symm ⁻¹' Metric.ball (d.L.symm (e a)) d.R)

theorem finiteCover (hc : Closed M) (hd : M.dim = 4) (B : Principal M G) (g : RiemannianMetric M) :
    ∃ (d : ∀ a, Patch B g a) (s : Finset M), ∀ x : M, ∃ a ∈ s, x ∈ (d a).region := by
  letI := hc.1
  let d := fun a => Classical.choice (patchExists hc hd B g a)
  have ho (a : M) : IsOpen (d a).region :=
    (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a)
      (Metric.isOpen_ball.preimage (d a).L.symm.continuous)
  have ha (a : M) : a ∈ (d a).region :=
    ⟨mem_extChartAt_source a, Metric.mem_ball_self (d a).pos⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ ho
    (fun a _ => mem_iUnion.mpr ⟨a,ha a⟩)
  refine ⟨d,s,fun x => ?_⟩
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨a,ha,hx⟩

end IndexGeometry.GEO12.ASD.Obstruction.Localization

namespace IndexGeometry.GEO12.ASD.Obstruction.Localization.Patch
open IndexGeometry.GEO12.Geometry Gauge Set GaugeSpaces
open scoped Manifold
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {g : RiemannianMetric M} {a : M} (d : Patch B g a)

def ball : Ball := ⟨d.L.symm (extChartAt M.model a a),d.R,d.pos⟩

def param (z : X) := (extChartAt M.model a).symm (d.L z)

def coeff (i : Fin M.dim) (l m : Fin r) : forms B 1 →ₗ[ℝ] (X → ℂ) where
  toFun b z := part (b.val a) (d.param z) (d.frame (d.param z) i) l m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coeffSmooth (i : Fin M.dim) (l m : Fin r) (b : forms B 1) :
    ContDiffOn ℝ ∞ (d.coeff i l m b) d.ball.domain := by
  let e := extChartAt M.model a
  have h (z) (hz : z ∈ d.ball.domain) :
      d.L z ∈ interior e.target ∩ e.symm ⁻¹' d.U :=
    d.inside (Metric.ball_subset_closedBall hz)
  have he : ContMDiffOn 𝓘(ℝ, Fin M.dim → ℝ) M.model ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm a
  have hs := (b.property.1.1 a).1 d.U d.op d.sub (fun _ x => d.frame x i)
    (fun _ => d.smooth i) l m
  exact (hs.comp (he.comp d.L.contDiff.contDiffOn.contMDiffOn
    (show MapsTo d.L (d.ball.domain : Set X) e.target from fun z hz =>
      show d.L z ∈ e.target from interior_subset (h z hz).1)) (fun z hz => (h z hz).2)).contDiffOn

end IndexGeometry.GEO12.ASD.Obstruction.Localization.Patch

namespace IndexGeometry.GEO12.ASD.Obstruction.Localization
open IndexGeometry.GEO12.Geometry Gauge GaugeSpaces C601
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {g : RiemannianMetric M} {a : M} (d : Patch B g a)

/-- Differentiating in a moving frame introduces a zeroth order correction
from each of the two connections. -/
lemma frameDerivative (A : Loc M r 1) (b : forms B 1) (x : M)
    (Y Z : TangentField M) :
    dir Z (ev (b.val a) Y) x =
      covOne g (A a) (b.val a) x Y Z -
        (ev (A a) Z x * ev (b.val a) Y x - ev (b.val a) Y x * ev (A a) Z x) +
      L (b.val a) x (nabla g Z Y x) := by
  unfold covOne covMat
  abel

end IndexGeometry.GEO12.ASD.Obstruction.Localization

namespace IndexGeometry.GEO12.ASD.Obstruction.LocalTensor
open IndexGeometry.GEO12.Geometry Gauge
open scoped CompactlySupported
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {A : Loc M r 1} {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}

theorem partitionIndependent (hc : Closed M) (g : RiemannianMetric M)
    (P Q : ChartPartition M) (f : M → ℝ) (hf : Continuous f) :
    Gauge.integral g P f = Gauge.integral g Q f := by
  letI := hc.1
  let w : C_c(M,ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace f⟩
  have eq := Support.Integration.volumeComparison M g (Transport.metric g)
    (Transport.pairing_eq g)
  exact (eq P w).symm.trans (eq Q w)

theorem normsIndependent (hc : Closed M) (hA : AntiSelfDual B g o dim A)
    (P Q : ChartPartition M) (p : ℝ) (hp : 0 < p) (b : forms B 1) :
    lp g P p G b.val = lp g Q p G b.val ∧
    wOne g A P p G b.val = wOne g A Q p G b.val := by
  obtain ⟨m⟩ := bundleModels hc B g o dim _ _ _ (sections_forms B 0)
    (sections_forms B 1) (sections_plus B g o dim)
  have hv : lp g P p G b.val = lp g Q p G b.val := by
    unfold lp
    exact congrArg (fun t : ℝ => t ^ p⁻¹) (partitionIndependent hc g P Q _
      ((m.continuousV b b).rpow_const fun _ => Or.inr (by positivity)))
  refine ⟨hv,?_⟩
  rw [splitNorm,splitNorm,hv,partitionIndependent hc g P Q _
    ((derivativePair_cont g hA.1 b b).rpow_const fun _ => Or.inr (by positivity))]

end IndexGeometry.GEO12.ASD.Obstruction.LocalTensor

namespace IndexGeometry.GEO12.ASD.Obstruction.Localization
open IndexGeometry.GEO12.Geometry Gauge GaugeSpaces Set Filter
open scoped CompactlySupported Topology
open private localData density from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDVolume
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section
variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y] {μ ν : Measure Z}

def Dominated (μ ν : Measure Z) : Prop := ∃ c : ℝ≥0, μ ≤ c • ν

lemma Dominated.map {f : Z → Y} (h : Dominated μ ν) (hf : AEMeasurable f ν) :
    Dominated (μ.map f) (ν.map f) := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,(Measure.map_mono_of_aemeasurable h (hf.smul_measure c)).trans_eq
    (Measure.map_smul c hf)⟩

private lemma scaleLe (c : ℝ≥0) (h : μ ≤ ν) : c • μ ≤ c • ν := by
  rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
  exact Measure.le_iff.mpr fun s _ => mul_le_mul_right (h s) _

lemma Dominated.trans {τ : Measure Z} (h : Dominated μ ν) (k : Dominated ν τ) :
    Dominated μ τ := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨c*b, (hc.trans (scaleLe c hb)).trans_eq (smul_smul c b τ)⟩

lemma Dominated.ofLower {c : ℝ≥0} (hc : c ≠ 0) (h : c • μ ≤ ν) :
    Dominated μ ν := by
  refine ⟨c⁻¹,?_⟩
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using scaleLe c⁻¹ h

lemma densityBounds [TopologicalSpace Z] {K S : Set Z} (hs : MeasurableSet S)
    (hk : IsCompact K) (hne : K.Nonempty) (sub : S ⊆ K)
    (w : Z → ℝ) (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x) :
    let m := μ.restrict S
    let n := m.withDensity (fun z => ENNReal.ofReal (w z))
    Dominated m n ∧ Dominated n m := by
  obtain ⟨x,hx,lo⟩ := hk.exists_isMinOn hne hw
  obtain ⟨y,hy,hi⟩ := hk.exists_isMaxOn hne hw
  constructor
  · apply Dominated.ofLower (c := (w x).toNNReal) (Real.toNNReal_pos.mpr (hp x hx)).ne'
    rw [← Measure.coe_nnreal_smul, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hs] with z hz
    exact ENNReal.ofReal_le_ofReal (lo (sub hz))
  · refine ⟨(w y).toNNReal,?_⟩
    rw [← Measure.coe_nnreal_smul, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hs] with z hz
    exact ENNReal.ofReal_le_ofReal (hi (sub hz))
end

variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {g : RiemannianMetric M} {a : M}
local instance manifoldMeas (M : Manifold) : MeasurableSpace M := borel M
local instance manifoldBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

structure Volume (g : RiemannianMetric M) where
  μ : Measure M
  [finite : IsFiniteMeasure μ]
  integrate : ∀ P (f : M → ℝ), Continuous f → Gauge.integral g P f = ∫ x, f x ∂μ
  chart : ∀ a : M, let e := extChartAt M.model a
    (μ.restrict e.source).map e = (volume.restrict e.target).withDensity
      (fun y => ENNReal.ofReal (Sobolev.rho (density g) a (e.symm y)))

attribute [instance] Volume.finite

theorem volumeExists (hc : Closed M) (g : RiemannianMetric M) : Nonempty (Volume g) := by
  letI := hc.1
  obtain ⟨μ,hr,hfin,he,_⟩ :=
    P202.Geometry.RiemannianVolume.measure_chart_exists (Transport.metric g)
  letI : μ.Regular := hr
  letI : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  refine ⟨⟨μ,?_,fun a => (localData g μ he a).1⟩⟩
  intro P f hf
  let w : C_c(M,ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace f⟩
  exact ((he w).trans (Support.Integration.volumeComparison M g (Transport.metric g)
    (Transport.pairing_eq g) P w)).symm

namespace Patch
variable (d : Patch B g a)

def ν : Measure X := volume.restrict (d.ball.domain : Set X)

lemma regionOpen : IsOpen d.region :=
  (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a)
    (Metric.isOpen_ball.preimage d.L.symm.continuous)

lemma mapsTarget {z : X} (hz : z ∈ d.ball.domain) :
    d.L z ∈ (extChartAt M.model a).target :=
  interior_subset (show d.L z ∈ interior (extChartAt M.model a).target from
    (d.inside (Metric.ball_subset_closedBall hz)).1)

lemma paramContinuous : ContinuousOn d.param d.ball.domain :=
  (continuousOn_extChartAt_symm a).comp d.L.continuous.continuousOn
    (fun _ hz => d.mapsTarget hz)

lemma paramMeasurable : AEMeasurable d.param d.ν :=
  d.paramContinuous.aemeasurable d.ball.domain.isOpen.measurableSet

/-- Comparability of measures on a whole ball, in both directions. -/
lemma volumeBounds (v : Volume g) :
    Dominated (d.ν.map d.param) (v.μ.restrict d.region) ∧
    Dominated (v.μ.restrict d.region) (d.ν.map d.param) := by
  let e := extChartAt M.model a
  let S := d.L.symm ⁻¹' (d.ball.domain : Set X)
  let K := d.L '' Metric.closedBall d.ball.center d.R
  have hs : MeasurableSet S :=
    (d.ball.domain.isOpen.preimage d.L.symm.continuous).measurableSet
  have hk : IsCompact K := (isCompact_closedBall _ _).image d.L.continuous
  have ne : K.Nonempty :=
    ⟨_,mem_image_of_mem d.L (Metric.mem_closedBall_self d.pos.le)⟩
  have sub : S ⊆ K := fun z hz =>
    ⟨d.L.symm z, Metric.ball_subset_closedBall hz,d.L.apply_symm_apply z⟩
  have kt : K ⊆ e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact interior_subset (show d.L z ∈ interior e.target from (d.inside hz).1)
  have st := sub.trans kt
  let w := fun y => Sobolev.rho (density g) a (e.symm y)
  have hw : ContinuousOn w K :=
    (Sobolev.Scale.rho_smooth (density g) a).continuousOn.comp
      ((continuousOn_extChartAt_symm a).mono kt) (fun _ h => e.map_target (kt h))
  have pw : ∀ y ∈ K, 0 < w y :=
    fun _ h => Sobolev.Scale.rho_pos (density g) a (e.map_target (kt h))
  let m := volume.restrict S
  let n := (v.μ.restrict d.region).map e
  have he : AEMeasurable e (v.μ.restrict e.source) :=
    (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  have hn : n = m.withDensity (fun z => ENNReal.ofReal (w z)) := by
    have eq := congrArg (fun μ => Measure.restrict μ S) (v.chart a)
    change ((v.μ.restrict e.source).map e).restrict S =
      ((volume.restrict e.target).withDensity (fun z => ENNReal.ofReal (w z))).restrict S at eq
    rw [Measure.restrict_map_of_aemeasurable he hs,
      Measure.restrict_restrict' (isOpen_extChartAt_source a).measurableSet,
      inter_comm,restrict_withDensity hs,Measure.restrict_restrict_of_subset st] at eq
    exact eq
  have bounds : Dominated m n ∧ Dominated n m := by
    rw [hn]
    exact densityBounds hs hk ne sub w hw pw
  let l := d.ν.map d.L
  have haar : ∃ c : ℝ≥0, c ≠ 0 ∧ l = c • m := by
    let μ := (volume : Measure X).map d.L
    refine ⟨μ.addHaarScalarFactor volume,
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne',?_⟩
    have eq := congrArg (fun ν => Measure.restrict ν S)
      (Measure.isAddLeftInvariant_eq_smul μ volume)
    dsimp only [μ] at eq
    rw [Measure.restrict_map d.L.continuous.measurable hs,
      show d.L ⁻¹' S = (d.ball.domain : Set X) by ext; simp [S],
      Measure.restrict_smul] at eq
    exact eq
  obtain ⟨c,hc,hl⟩ := haar
  have h1 : Dominated l n := (show Dominated l m from ⟨c,hl.le⟩).trans bounds.1
  have h2 : Dominated n l := bounds.2.trans (Dominated.ofLower hc hl.ge)
  have hm : AEMeasurable e.symm m :=
    ((continuousOn_extChartAt_symm a).mono st).aemeasurable hs
  have hnl : AEMeasurable e.symm l := hl.symm ▸ hm.smul_measure c
  have hnn : AEMeasurable e.symm n := by
    obtain ⟨b,hb⟩ := bounds.2
    exact (hm.smul_measure b).mono_measure hb
  have left : l.map e.symm = d.ν.map d.param :=
    hnl.map_map_of_aemeasurable d.L.continuous.aemeasurable
  have right : n.map e.symm = v.μ.restrict d.region := by
    have hr : AEMeasurable e (v.μ.restrict d.region) :=
      he.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    refine (hnn.map_map_of_aemeasurable hr).trans ((Measure.map_congr ?_).trans Measure.map_id)
    filter_upwards [ae_restrict_mem d.regionOpen.measurableSet] with x hx
    exact e.left_inv hx.1
  rw [← left, ← right]
  exact ⟨h1.map hnn,h2.map hnl⟩
end Patch

section
variable {Z : Type} [MeasurableSpace Z] {μ ν : Measure Z}

lemma Dominated.lp (h : Dominated μ ν) (p : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Z → ℝ, MemLp f p ν →
      lpNorm f p μ ≤ C * lpNorm f p ν := by
  obtain ⟨c,hc⟩ := h
  refine ⟨↑(c ^ (p : ℝ≥0∞).toReal⁻¹ : ℝ≥0),NNReal.coe_nonneg _,fun f hf => ?_⟩
  have hm : MemLp f p (c • ν) := by
    rw [← Measure.coe_nnreal_smul]
    exact hf.smul_measure ENNReal.coe_ne_top
  have le : lpNorm f p μ ≤ lpNorm f p (c • ν) :=
    ENNReal.toReal_mono hm.ne (eLpNorm_mono_measure f hc)
  rw [lpNorm_smul_measure_of_ne_top ENNReal.coe_ne_top] at le
  exact le

lemma coverLp {I : Type} [Fintype I] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (s : I → Set Z) (hs : ∀ i, MeasurableSet (s i)) (hc : ∀ x, ∃ i, x ∈ s i)
    {f : Z → ℝ} (hf : MemLp f p μ) (hn : ∀ x, 0 ≤ f x) :
    lpNorm f p μ ≤ ∑ i, lpNorm f p (μ.restrict (s i)) := by
  classical
  let u := fun i => (s i).indicator f
  have hu (i) (_ : i ∈ Finset.univ) : MemLp (u i) p μ := hf.indicator (hs i).nullMeasurableSet
  have hm : MemLp (∑ i, u i) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ hu
  refine (lpNorm_mono_real hm ?_).trans ((lpNorm_sum_le hu hp).trans ?_)
  · intro x
    obtain ⟨i,hi⟩ := hc x
    rw [Real.norm_of_nonneg (hn x), Finset.sum_apply]
    exact (indicator_of_mem hi f).symm.le.trans (Finset.single_le_sum
      (fun j _ => indicator_nonneg (fun y _ => hn y) _) (Finset.mem_univ i))
  · apply le_of_eq
    exact Finset.sum_congr rfl fun i _ =>
      congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict (hs i).nullMeasurableSet)
end

open LocalTensor

def length (g : RiemannianMetric M) (b : forms B 1) (x : M) :=
  Real.sqrt (diagPair g G x b b)

def speed (g : RiemannianMetric M) (A : Loc M r 1) (b : forms B 1) (x : M) :=
  Real.sqrt (derivativePair g A x b b)

variable {A : Loc M r 1} {o : Orientation M} {dim : M.dim = 4}

lemma lengthContinuous (hc : Closed M) (o : Orientation M) (dim : M.dim = 4)
    (b : forms B 1) : Continuous (length g b) := by
  obtain ⟨m⟩ := bundleModels hc B g o dim _ _ _ (sections_forms B 0)
    (sections_forms B 1) (sections_plus B g o dim)
  exact (m.continuousV b b).sqrt

lemma Volume.square (v : Volume g) (P : ChartPartition M) {p : ℝ≥0} (hp : 0 < p)
    (f : M → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (Gauge.integral g P fun x => f x ^ ((p:ℝ)/2)) ^ (p:ℝ)⁻¹ =
      lpNorm (fun x => Real.sqrt (f x)) p v.μ := by
  rw [v.integrate _ _ (hf.rpow_const fun _ => Or.inr (by positivity)),
    lpNorm_nnreal_eq_integral_norm_rpow hp.ne' hf.sqrt.aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul (hn x)]
  ring_nf

lemma Volume.lp_eq (v : Volume g) (hc : Closed M) (o : Orientation M) (dim : M.dim = 4)
    (P : ChartPartition M) {p : ℝ≥0} (hp : 0 < p) (b : forms B 1) :
    lp g P p G b.val = lpNorm (length g b) p v.μ := by
  obtain ⟨m⟩ := bundleModels hc B g o dim _ _ _ (sections_forms B 0)
    (sections_forms B 1) (sections_plus B g o dim)
  exact v.square P hp _ (m.continuousV b b) (fun x => (one_square g b x).1)

lemma Volume.wOne_eq (v : Volume g) (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) {p : ℝ≥0} (hp : 0 < p) (b : forms B 1) :
    wOne g A P p G b.val = lpNorm (length g b) p v.μ + lpNorm (speed g A b) p v.μ := by
  rw [splitNorm, v.lp_eq hc o dim P hp]
  exact congrArg (_ + ·) (v.square P hp _ (derivativePair_cont g asd.1 b b)
    (derivative_nonneg g asd.1 b))

open C601
open scoped Matrix.Norms.Elementwise
abbrev Entry (M : Manifold) (r : ℕ) := Fin M.dim × Fin r × Fin r

namespace Patch
variable (d : Patch B g a)

abbrev component (j : Entry M r) := d.coeff j.1 j.2.1 j.2.2

lemma inU {z : X} (hz : z ∈ d.ball.domain) : d.param z ∈ d.U :=
  (d.inside (Metric.ball_subset_closedBall hz)).2

lemma valueEstimate {C : ℝ} (hC : 0 < C)
    (h : ∀ u ∈ G.lie, ‖u‖ ≤ C * Real.sqrt (G.inner u u))
    (b : forms B 1) {x : M} (hx : x ∈ d.U) (i : Fin M.dim) :
    ‖C601.L (b.val a) x (d.frame x i)‖ ≤ C * length g b x := by
  have mem (j) : C601.L (b.val a) x (d.frame x j) ∈ G.lie :=
    (b.property.1.1 a).2 x (d.sub hx) _
  refine (h _ (mem i)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le)
  rw [diagPair,value_local b (d.sub hx) (d.onb x hx)]
  exact Finset.single_le_sum (fun j _ => inner_nonneg (G := G) (mem j)) (Finset.mem_univ i)

lemma recoverValue {C : ℝ} (hC : 0 < C)
    (h : ∀ u ∈ G.lie, Real.sqrt (G.inner u u) ≤ C * ‖u‖)
    (b : forms B 1) {z : X} (hz : z ∈ d.ball.domain) :
    length g b (d.param z) ≤ (Real.sqrt M.dim * C) * ∑ j : Entry M r, ‖d.component j b z‖ := by
  let x := d.param z
  have hx : x ∈ d.U := d.inU hz
  let S := ∑ j : Entry M r, ‖d.component j b z‖
  have ns : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let u := fun i => C601.L (b.val a) x (d.frame x i)
  have bound (i) : G.inner (u i) (u i) ≤ (C*S)^2 := by
    refine (Real.sqrt_le_iff.mp ?_).2
    refine (h _ ((b.property.1.1 a).2 x (d.sub hx) _)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine (Matrix.norm_le_iff ns).mpr fun l m => ?_
    exact Finset.single_le_sum (f := fun j => ‖d.component j b z‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ (i,l,m))
  change Real.sqrt (diagPair g G x b b) ≤ _ * S
  rw [diagPair,value_local b (d.sub hx) (d.onb x hx), mul_assoc]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i)

lemma recoverLp (v : Volume g) (hc : Closed M) (o : Orientation M) (dim : M.dim = 4)
    (q : ℝ≥0) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : forms B 1) (t : ℝ),
      (∀ j, lpNorm (d.component j b) q d.ν ≤ t) →
      lpNorm (length g b) q (v.μ.restrict d.region) ≤ C * t := by
  letI := hc.1
  have hq' : 1 ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  obtain ⟨c,hc',h⟩ := lieComparison G
  obtain ⟨k,hk,le⟩ := (d.volumeBounds v).2.lp q
  let R := Real.sqrt M.dim * c
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨k * (R * Fintype.card (Entry M r)),by positivity,fun b t ht => ?_⟩
  have cont := lengthContinuous (g := g) hc o dim b
  letI : IsFiniteMeasure d.ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have mem : MemLp (length g b) q (d.ν.map d.param) :=
    cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pull := mem.comp_of_map d.paramMeasurable
  let f (j : Entry M r) := fun z => ‖d.component j b z‖
  have mf (j : Entry M r) : MemLp (d.component j b) q d.ν := by
    apply (pull.const_smul c).mono ((d.coeffSmooth _ _ _ b).continuousOn.aestronglyMeasurable
      d.ball.domain.isOpen.measurableSet)
    filter_upwards [ae_restrict_mem d.ball.domain.isOpen.measurableSet] with z hz
    refine (Matrix.norm_entry_le_entrywise_sup_norm (i := j.2.1) (j := j.2.2) (C601.L (b.val a) (d.param z) (d.frame (d.param z) j.1))).trans ?_
    refine (d.valueEstimate hc' (fun u hu => (h u hu).1) b (d.inU hz) j.1).trans ?_
    exact Real.le_norm_self _
  have sumMem : MemLp (∑ j, f j) q d.ν := by
    simpa only [← Finset.sum_apply] using
      memLp_finsetSum Finset.univ (f := f) (fun j _ => (mf j).norm)
  have cmp : lpNorm (length g b ∘ d.param) q d.ν ≤ lpNorm (R • ∑ j, f j) q d.ν := by
    apply ENNReal.toReal_mono (sumMem.const_smul R).ne
    apply eLpNorm_mono_ae_real pull.aestronglyMeasurable
    filter_upwards [ae_restrict_mem d.ball.domain.isOpen.measurableSet] with z hz
    rw [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ length g b (d.param z) from Real.sqrt_nonneg _),Pi.smul_apply,Finset.sum_apply]
    exact d.recoverValue hc' (fun u hu => (h u hu).2) b hz
  rw [lpNorm_const_smul,coe_nnnorm, Real.norm_of_nonneg hR] at cmp
  refine (le _ mem).trans ?_
  have eq : lpNorm (length g b) q (d.ν.map d.param) =
      lpNorm (length g b ∘ d.param) q d.ν :=
    congrArg ENNReal.toReal (eLpNorm_map_measure mem.aestronglyMeasurable d.paramMeasurable)
  rw [eq,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk
  refine cmp.trans (mul_le_mul_of_nonneg_left ?_ hR)
  refine (lpNorm_sum_le (f := f) (fun j _ => (mf j).norm) hq').trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (show ∀ j ∈ Finset.univ, lpNorm (f j) q d.ν ≤ t from
      fun j _ => (lpNorm_norm (mf j).aestronglyMeasurable _).le.trans (ht j)))

end Patch

lemma recoverGlobal (v : Volume g) (hc : Closed M) (o : Orientation M) (dim : M.dim = 4)
    (P : ChartPartition M) {I : Type} [Fintype I] {a : I → M}
    (d : ∀ i, Patch B g (a i)) (cover : ∀ x, ∃ i, x ∈ (d i).region)
    (q : ℝ≥0) (hq : 1 ≤ q) :
    ∃ L : ℝ, 0 < L ∧ ∀ b : forms B 1, ∀ t : ℝ, 0 ≤ t →
      (∀ i j, lpNorm ((d i).component j b) q (d i).ν ≤ t) →
      lp g P q G b.val ≤ L * t := by
  letI := hc.1
  choose C hC h using fun i => (d i).recoverLp v hc o dim q hq
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine ⟨(∑ i, C i) + 1, by positivity, fun b t ht hb => ?_⟩
  rw [v.lp_eq hc o dim P (zero_lt_one.trans_le hq)]
  have mem : MemLp (length g b) q v.μ :=
    (lengthContinuous hc o dim b).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (coverLp (by exact_mod_cast hq) (fun i => (d i).region)
    (fun i => (d i).regionOpen.measurableSet) cover mem (fun _ => Real.sqrt_nonneg _)).trans ?_
  refine (Finset.sum_le_sum (fun i _ => h i b t (hb i))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht


namespace Patch
variable (d : Patch B g a)
def field (i : Fin M.dim) : TangentField M := fun x => d.frame x i

def base : Set M := d.param '' Metric.closedBall d.ball.center d.R
def work : Set M := d.U ∩ (extChartAt M.model a).source

lemma baseCompact : IsCompact d.base := by
  apply (isCompact_closedBall _ _).image_of_continuousOn
  exact (continuousOn_extChartAt_symm a).comp d.L.continuous.continuousOn
    (fun z hz => show d.L z ∈ (extChartAt M.model a).target from
      interior_subset (show d.L z ∈ interior (extChartAt M.model a).target from
        (d.inside hz).1))

lemma baseSub : d.base ⊆ d.work := by
  rintro _ ⟨z,hz,rfl⟩
  have ht : d.L z ∈ (extChartAt M.model a).target :=
    interior_subset (show d.L z ∈ interior (extChartAt M.model a).target from
      (d.inside hz).1)
  exact ⟨(d.inside hz).2,(extChartAt M.model a).map_target ht⟩

lemma workOpen : IsOpen d.work := d.op.inter (isOpen_extChartAt_source a)

lemma fieldSmooth (i : Fin M.dim) : VectorFieldOn M d.work (d.field i) :=
  (d.smooth i).mono inter_subset_left

/-- Uniform evaluation estimate in the moving orthonormal frame. -/
lemma fieldBound {Z : TangentField M} (hZ : VectorFieldOn M d.work Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ d.base, ∀ (T : Tangent M x →ₗ[ℝ] Mat r) (R : ℝ),
      0 ≤ R → (∀ i, ‖T (d.frame x i)‖ ≤ R) → ‖T (Z x)‖ ≤ C * R := by
  let f (x : M) := ∑ i, ‖g.g x (d.frame x i) (Z x)‖
  have cont : ContinuousOn f d.work :=
    continuousOn_finsetSum _ fun i _ =>
      (g.smooth _ d.workOpen _ _ (d.fieldSmooth i) hZ).continuousOn.norm
  obtain ⟨C,hC⟩ := d.baseCompact.exists_bound_of_continuousOn (cont.mono d.baseSub)
  refine ⟨max C 0,le_max_right _ _,fun x hx T R hR hb => ?_⟩
  calc
    _ = ‖∑ i, (d.frame x).repr (Z x) i • T (d.frame x i)‖ := by
      have e := congrArg T ((d.frame x).sum_repr (Z x))
      simp only [map_sum,map_smul] at e
      exact congrArg norm e.symm
    _ ≤ ∑ i, ‖(d.frame x).repr (Z x) i • T (d.frame x i)‖ := norm_sum_le _ _
    _ ≤ f x * R := by
      unfold f
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,Support.HodgeSquare.coord (d.onb x (d.baseSub hx).1)]
      exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.le_norm_self _).trans ((hC x hx).trans (le_max_left _ _))) hR

def direction (u : X) : TangentField M :=
  extend a ((tangentSpaceCastModel M.model a).symm (d.L u))

lemma directionSmooth (u : X) : VectorFieldOn M d.work (d.direction u) :=
  (Transport.Native.extend_smooth a _).mono inter_subset_right

lemma coeffDerivative (j : Entry M r) (b : forms B 1) {z : X} (hz : z ∈ d.ball.domain)
    (u : X) :
    fderiv ℝ (d.component j b) z u =
      dir (d.direction u) (ev (b.val a) (d.field j.1)) (d.param z) j.2.1 j.2.2 := by
  let x := d.param z
  let e := extChartAt M.model a
  let f := d.component j b
  let F := fun y => ev (b.val a) (d.field j.1) y j.2.1 j.2.2
  have hx : x ∈ e.source := e.map_target (d.mapsTarget hz)
  have ex : d.L.symm (e x) = z := by
    change d.L.symm (e (e.symm (d.L z))) = z
    rw [e.right_inv (d.mapsTarget hz),d.L.symm_apply_apply]
  have eq : F =ᶠ[𝓝 x] (f ∘ d.L.symm) ∘ e := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hx] with y hy
    have he : d.param (d.L.symm (e y)) = y := by
      unfold param
      rw [d.L.apply_symm_apply]
      exact e.left_inv hy
    change _ = part (b.val a) (d.param (d.L.symm (e y)))
      (d.frame (d.param (d.L.symm (e y))) j.1) j.2.1 j.2.2
    rw [he]
    rfl
  have hd : DifferentiableAt ℝ f (d.L.symm (e x)) := by
    rw [ex]
    exact ((d.coeffSmooth _ _ _ b).contDiffAt
      (d.ball.domain.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he : ContMDiffAt M.model 𝓘(ℝ, Fin M.dim → ℝ) ∞ e x :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hx)
  have dirEq : components a x (d.direction u x) = d.L u := by
    have h0 : components a a ((tangentSpaceCastModel M.model a).symm (d.L u)) = d.L u := by
      unfold components
      erw [mfderiv_extChartAt_self]
      rfl
    exact ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm.trans h0
  change _ = mfderiv M.model 𝓘(ℝ, ℂ) F x (d.direction u x)
  rw [eq.mfderiv_eq,mfderiv_comp x (hd.comp (e x) d.L.symm.differentiableAt).mdifferentiableAt
    (he.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    fderiv_comp (e x) hd d.L.symm.differentiableAt,d.L.symm.fderiv]
  change _ = fderiv ℝ f (d.L.symm (e x)) (d.L.symm (components a x (d.direction u x)))
  rw [dirEq,ex,d.L.symm_apply_apply]

lemma covEstimate (hA : PrincipalConnection B A) {C : ℝ} (hC : 0 < C)
    (h : ∀ u ∈ G.lie, ‖u‖ ≤ C * Real.sqrt (G.inner u u))
    (b : forms B 1) {x : M} (hx : x ∈ d.work) (i j : Fin M.dim) :
    ‖covOne g (A a) (b.val a) x (d.field j) (d.field i)‖ ≤ C * speed g A b x := by
  have vf (k) := vf_near d.workOpen hx (d.fieldSmooth k)
  let u (k l) := covOne g (A a) (b.val a) x (d.field l) (d.field k)
  have hm (k l) : u k l ∈ G.lie := cov_mem g hA b (d.sub hx.1) (d.field k) (vf l)
  refine (h _ (hm i j)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le)
  rw [derivative_local hA b (d.sub hx.1) d.field vf (d.onb x hx.1) (fun _ => rfl)]
  have hn (k l) := inner_nonneg (G := G) (hm k l)
  exact (Finset.single_le_sum (fun k _ => hn k j) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => hn k l) (Finset.mem_univ j))

lemma bracketEstimate (hA : PrincipalConnection B A) {Z : TangentField M}
    (hz : VectorFieldOn M d.work Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ d.base, ∀ u : Mat r,
      ‖ev (A a) Z x * u - u * ev (A a) Z x‖ ≤ C * ‖u‖ := by
  let bracket : Mat r →ₗ[ℝ] Mat r →ₗ[ℝ] Mat r :=
    LinearMap.mul ℝ (Mat r) - (LinearMap.mul ℝ (Mat r)).flip
  let F : Mat r →L[ℝ] Mat r →L[ℝ] Mat r :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp bracket).toContinuousLinearMap
  have cont : ContinuousOn (ev (A a) Z) d.work := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply continuous_matrix
    intro i j
    exact continuousOn_iff_continuous_restrict.mp
      (((hA.1 a).1 d.work d.workOpen (fun _ h => d.sub h.1)
        (fun _ => Z) (fun _ => hz) i j).continuousOn)
  obtain ⟨C,hC⟩ := d.baseCompact.exists_bound_of_continuousOn
    ((F.continuous.comp_continuousOn cont).mono d.baseSub)
  exact ⟨max C 0,le_max_right _ _,fun x hx u =>
    ((F (ev (A a) Z x)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _))⟩

lemma dirEstimate (hA : PrincipalConnection B A) (j : Fin M.dim)
    {Z : TangentField M} (hz : VectorFieldOn M d.work Z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : forms B 1) x, x ∈ d.base →
      ‖dir Z (ev (b.val a) (d.field j)) x‖ ≤ K * (length g b x + speed g A b x) := by
  obtain ⟨c,hc,comp⟩ := lieComparison G
  obtain ⟨s,hs,S⟩ := d.fieldBound hz
  obtain ⟨t,ht,T⟩ := d.fieldBound
    (TensorCalculus.nabla_smooth g d.workOpen hz (d.fieldSmooth j))
  obtain ⟨l,hl,H⟩ := d.bracketEstimate hA hz
  refine ⟨s*c + l*c + t*c,by positivity,fun b x hx => ?_⟩
  have hw := d.baseSub hx
  have vb := d.valueEstimate hc (fun u hu => (comp u hu).1) b hw.1
  have vn : 0 ≤ length g b x := Real.sqrt_nonneg _
  have sn : 0 ≤ speed g A b x := Real.sqrt_nonneg _
  have cv : ‖covOne g (A a) (b.val a) x (d.field j) Z‖ ≤ s * (c * speed g A b x) := by
    have ha := d.sub hw.1
    have df {Y : TangentField M} (hy : VectorFieldOn M d.work Y) : DF x Y :=
      (hy.contMDiffAt (d.workOpen.mem_nhds hw)).mdifferentiableAt (by simp)
    have ej := df (d.fieldSmooth j)
    rw [← covOne_apply g (A a) (B.opened a) (b.property.1.1 a).1 ha ej (df hz)]
    refine S x hx ((covOneTensor g (A a) (B.opened a) (b.property.1.1 a).1 ha (d.field j x)).toLinearMap) _ (mul_nonneg hc.le sn) ?_
    intro i
    change ‖covOneTensor g (A a) (B.opened a) (b.property.1.1 a).1 ha (d.field j x) (d.field i x)‖ ≤ _
    rw [
      covOne_apply g (A a) (B.opened a) (b.property.1.1 a).1 ha ej (df (d.fieldSmooth i))]
    exact d.covEstimate hA hc (fun u hu => (comp u hu).1) b hw i j
  have br := (H x hx (ev (b.val a) (d.field j) x)).trans
    (mul_le_mul_of_nonneg_left (vb j) hl)
  have rem := T x hx (C601.L (b.val a) x) _ (mul_nonneg hc.le vn) vb
  rw [frameDerivative (g := g)]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add cv br)) rem).trans ?_)
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add
    (by rw [mul_assoc]; gcongr; exact le_add_of_nonneg_left vn)
    (by rw [mul_assoc]; gcongr; exact le_add_of_nonneg_right sn))
    (by rw [mul_assoc]; gcongr; exact le_add_of_nonneg_right sn)

lemma jetBound (hA : PrincipalConnection B A) (j : Entry M r) (α : SobolevIndex 4 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : forms B 1,
      let f := multiPartial (d.component j b) α.val
      ContinuousOn f d.ball.domain ∧ ∀ z ∈ d.ball.domain,
        ‖f z‖ ≤ C * (length g b (d.param z) + speed g A b (d.param z)) := by
  rcases α with ⟨α,ha⟩
  change α.card ≤ 1 at ha
  by_cases h : α.card = 0
  · obtain rfl := Multiset.card_eq_zero.mp h
    obtain ⟨C,hC,hc⟩ := lieComparison G
    refine ⟨C,hC.le,fun b => ?_⟩
    simp only [multiPartial, Multiset.sort_zero, partialWord]
    refine ⟨(d.coeffSmooth _ _ _ b).continuousOn, fun z hz => ?_⟩
    refine (Matrix.norm_entry_le_entrywise_sup_norm (i := j.2.1) (j := j.2.2)
      (C601.L (b.val a) (d.param z) (d.frame (d.param z) j.1))).trans ?_
    exact (d.valueEstimate hC (fun u hu => (hc u hu).1) b (d.inU hz) j.1).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hC.le)
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (by omega : α.card = 1)
  obtain ⟨C,hC,hc⟩ := d.dirEstimate hA j.1 (d.directionSmooth (coordinateVector 4 i))
  refine ⟨C,hC,fun b => ?_⟩
  simp only [multiPartial, Multiset.sort_singleton, partialWord]
  have hs := d.coeffSmooth j.1 j.2.1 j.2.2 b
  refine ⟨(hs.fderiv_of_isOpen (m := 1) d.ball.domain.isOpen (by simp)).continuousOn.clm_apply
    continuousOn_const, fun z hz => ?_⟩
  rw [d.coeffDerivative j b hz]
  exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans
    (hc b _ (mem_image_of_mem d.param (Metric.ball_subset_closedBall hz)))

lemma jetLp (v : Volume g) (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) (p : ℝ≥0) (hp : 1 ≤ p) (j : Entry M r) (α : SobolevIndex 4 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : forms B 1,
      let f := multiPartial (d.component j b) α.val
      MemLp f p d.ν ∧ lpNorm f p d.ν ≤ C * wOne g A P p G b.val := by
  letI := hc.1
  letI : IsFiniteMeasure d.ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨c,hc',h⟩ := d.jetBound asd.1 j α
  have dom : Dominated (d.ν.map d.param) v.μ :=
    (d.volumeBounds v).1.trans ⟨1, by rw [one_smul]; exact Measure.restrict_le_self⟩
  obtain ⟨k,hk,hk'⟩ := dom.lp p
  refine ⟨c*k,mul_nonneg hc' hk,fun b => ?_⟩
  let f := multiPartial (d.component j b) α.val
  let w := length g b + speed g A b
  have hl := lengthContinuous (g := g) hc o dim b
  have hs : Continuous (speed g A b) := (derivativePair_cont g asd.1 b b).sqrt
  have hw : Continuous w := hl.add hs
  have mw : MemLp w p v.μ :=
    hw.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mp : MemLp w p (d.ν.map d.param) :=
    hw.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mf : AEStronglyMeasurable f d.ν :=
    (h b).1.aestronglyMeasurable d.ball.domain.isOpen.measurableSet
  have mb := (mp.comp_of_map d.paramMeasurable).const_smul c
  have bd : ∀ᵐ z ∂d.ν, ‖f z‖ ≤ (c • (w ∘ d.param)) z := by
    filter_upwards [ae_restrict_mem d.ball.domain.isOpen.measurableSet] with z hz
    exact (h b).2 z hz
  refine ⟨mb.mono mf (bd.mono fun _ hz => hz.trans (Real.le_norm_self _)),?_⟩
  have le : lpNorm f p d.ν ≤ lpNorm (c • (w ∘ d.param)) p d.ν :=
    ENNReal.toReal_mono mb.ne (eLpNorm_mono_ae_real mf bd)
  have eq : lpNorm (w ∘ d.param) p d.ν = lpNorm w p (d.ν.map d.param) :=
    congrArg ENNReal.toReal (eLpNorm_map_measure mp.aestronglyMeasurable d.paramMeasurable).symm
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc',eq] at le
  rw [mul_assoc, v.wOne_eq hc asd P (zero_lt_one.trans_le hp)]
  refine le.trans (mul_le_mul_of_nonneg_left ((hk' w mw).trans
    (mul_le_mul_of_nonneg_left ?_ hk)) hc')
  exact lpNorm_add_le (hl.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by exact_mod_cast hp)
end Patch

theorem coordinates (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p) :
    Nonempty (Coordinates g A P G (forms B 1) p) := by
  classical
  obtain ⟨v⟩ := volumeExists hc g
  obtain ⟨d,s,cover⟩ := finiteCover hc dim B g
  have h1 : 1 ≤ p := le_trans (by norm_num) hp.le
  let I := s × Entry M r
  let D (i : I) := (d i.1.val).ball
  let f (i : I) := (d i.1.val).component i.2
  choose c hn h using fun i : I × SobolevIndex 4 1 =>
    (d i.1.1.val).jetLp v hc asd P p h1 i.1.2 i.2
  have hsum : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hn i
  refine coordinatesOfClassical D f (fun i b => (d i.1.val).coeffSmooth _ _ _ b)
    ((∑ i, c i) + 1) (by positivity) ?_ ?_
  · intro i b α
    refine ⟨(h (i,α) b).1, (h (i,α) b).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ (i,α))).trans
        (le_add_of_nonneg_right zero_le_one)) (wOne_nonneg g P p asd.1 b)
  · intro q hq
    have cv : ∀ x : M, ∃ i : s, x ∈ (d i.val).region := by
      intro x
      obtain ⟨a,ha,hx⟩ := cover x
      exact ⟨⟨a,ha⟩,hx⟩
    obtain ⟨L,hL,le⟩ := recoverGlobal v hc o dim P (a := fun i : s => i.val)
      (fun i => d i.val) cv q hq
    exact ⟨L,hL,fun b t ht hb => le b t ht (fun i j => hb (i,j))⟩

end IndexGeometry.GEO12.ASD.Obstruction.Localization

namespace IndexGeometry.GEO12.ASD.Obstruction

private theorem sectionEstimates : Spec.sectionRellich ∧ Spec.sectionEmbedding := by
  apply Localization.ofCoordinates
  intro M hc r G B g o dim A asd P p _ hp
  exact Localization.coordinates hc asd P p hp

theorem sectionRellich : Spec.sectionRellich := sectionEstimates.1

theorem sectionEmbedding : Spec.sectionEmbedding := sectionEstimates.2

end IndexGeometry.GEO12.ASD.Obstruction
