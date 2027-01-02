import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CurvatureInequality

noncomputable section
open scoped Matrix Manifold Topology
namespace IndexGeometry.GEO12.YM.CurvatureEstimate
open Gauge Geometry Filter C601

set_option maxHeartbeats 1000000
variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}
  {A : Form M r 1} {F H : Form M r 2} (g : RiemannianMetric M)

lemma skew_of_velocity (G : StructureGroup r) {a : Mat r} (ha : a ∈ G.lie) :
    aᴴ = -a := by
  obtain ⟨c, hc, hm, hd⟩ := (G.velocity a).mp ha
  suffices aᴴ + a = 0 from eq_neg_of_add_eq_zero_left this
  ext i j
  have h : HasDerivAt (fun t => ((c t)ᴴ * c t) i j)
      ((aᴴ * c 0 + (c 0)ᴴ * a) i j) (0 : ℝ) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun k _ => (hd k i).2.star.mul (hd k j).2
  have e : (fun t => ((c t)ᴴ * c t) i j) = fun _ : ℝ => (1 : Mat r) i j := by
    funext t
    rw [(G.unitary _ (hm t)).1]
  rw [e,hc, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
  exact h.unique (hasDerivAt_const _ _)

lemma curvature_eq (h : Curvature U A F) (k : Curvature U A H) (hx : x ∈ U) :
    F x = H x := by
  ext v : 1
  exact (h.2 x hx v).trans (k.2 x hx v).symm

lemma first_congr (o : IsOpen U) (h : Curvature U A F) (k : Curvature U A H)
    (hx : x ∈ U) (u v w : Tangent M x) :
    first g A F x u v w = first g A H x u v w := by
  have e : pair F (extend x v) (extend x w) =ᶠ[𝓝 x] pair H (extend x v) (extend x w) := by
    filter_upwards [o.mem_nhds hx] with y hy
    unfold pair
    rw [curvature_eq h k hy]
  have t := dir_congr (X := extend x u) e
  simp only [dir, ext_self] at t
  unfold C601.pair at t
  simp only [first, t, curvature_eq h k hx]

lemma divergence_zero (o : IsOpen U) (ym : YangMillsOn U g A)
    (h : Curvature U A F) (hx : x ∈ U) (w : Tangent M x) :
    (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
      first g A F x (basis x i) (basis x j) w) = 0 := by
  obtain ⟨H,k,z⟩ := ym
  simp_rw [first_congr g o h k hx]
  exact neg_eq_zero.mp (z x hx w)

lemma cyclic (o : IsOpen U) (s : SmoothOnForm U A) (h : Curvature U A F)
    (hx : x ∈ U) (u v w : Tangent M x) :
    first g A F x u v w - first g A F x v u w + first g A F x w u v = 0 := by
  have k : Curvature U A (C601.F o s) := by
    refine ⟨Fs o s, ?_⟩
    intro y hy t
    rw [Fe o s hy, curv]
  rw [first_congr g o h k hx, first_congr g o h k hx, first_congr g o h k hx]
  have b := bianchi o s hx ![u,v,w]
  change exteriorD (C601.F o s) x ![u,v,w] +
    gradedBracket A (C601.F o s) x ![u,v,w] = 0 at b
  rw [d3, bracket3] at b
  simp only [dir, ext_self, Matrix.cons_val_zero, Matrix.cons_val_one, show ![u,v,w] 2 = w from rfl] at b
  unfold C601.pair at b
  rw [← b]
  dsimp only [first]
  rw [TensorCalculus.coordinate_symmetry g x v u,
      TensorCalculus.coordinate_symmetry g x w u,
      TensorCalculus.coordinate_symmetry g x w v,
      flip2 _ v (leviCivita g (extend x w) x u)]
  abel

lemma reg_bounds {a δ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ δ) :
    a ≤ Real.sqrt (a^2 + δ^2) ∧ Real.sqrt (a^2 + δ^2) ≤ a + δ := by
  constructor
  · simpa [Real.sqrt_sq ha] using Real.sqrt_le_sqrt (show a^2 ≤ a^2 + δ^2 by nlinarith)
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩

/-- Scalar algebra after differentiating u² = |F|² + δ².
Here p is the rough pairing, n is the squared derivative norm,
and d is the squared norm of the half differential of |F|². -/
lemma kato_regularized {a δ b p n d L : ℝ}
    (ha : 0 ≤ a) (hd : 0 < δ) (hb : 0 ≤ b)
    (hn : 0 ≤ n) (hp : p ≤ b * a) (hk : d ≤ a^2 * n)
    (he : Real.sqrt (a^2 + δ^2) * L = n - p - d / (a^2 + δ^2)) :
    -L ≤ b := by
  have hu := (reg_bounds ha hd.le).1
  have h : d / (a^2 + δ^2) ≤ n := by
    apply (div_le_iff₀ (by positivity : 0 < a^2 + δ^2)).mpr
    nlinarith [mul_nonneg hn (sq_nonneg δ)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt (a^2 + δ^2))
  nlinarith [mul_le_mul_of_nonneg_left hu hb]

open MeasureTheory
open scoped CompactlySupported

lemma limit_test (P : ChartPartition M) {f ψ : M → ℝ} {b : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hc : ∀ x ∈ tsupport ψ, ContinuousAt f x)
    (hp : Continuous ψ) (hs : HasCompactSupport ψ)
    (h : ∀ δ : ℝ, 0 < δ → Gauge.integral g P (fun x => regularize f δ x * ψ x) ≤ b) :
    Gauge.integral g P (fun x => f x * ψ x) ≤ b := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨G,hG,_⟩ := Transport.existence g
  obtain ⟨μ,_,hfin,he,_⟩ := P202.Geometry.RiemannianVolume.measure_chart_exists G
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  have compare (k : M → ℝ) (hk : ∀ x ∈ tsupport ψ, ContinuousAt k x) :
      Integrable (fun x => k x * ψ x) μ ∧
      (∫ x, k x * ψ x ∂μ) = Gauge.integral g P (fun x => k x * ψ x) := by
    have c : Continuous (k * ψ) := continuous_of_tsupport fun x hx =>
      (hk x (tsupport_mul_subset_right hx)).mul hp.continuousAt
    let q : C_c(M, ℝ) := ⟨⟨k * ψ,c⟩,hs.mul_left⟩
    exact ⟨c.integrable_of_hasCompactSupport hs.mul_left,
      (he q).trans (Support.Integration.volumeComparison M g G hG P q)⟩
  obtain ⟨hi,eq⟩ := compare f hc
  rw [← eq]
  have hi' := (hp.integrable_of_hasCompactSupport (μ := μ) hs).abs
  have lim : Tendsto (fun δ : ℝ => b + δ * (∫ x, |ψ x| ∂μ)) (𝓝[>] 0) (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b) (f := 𝓝[>] (0 : ℝ))).add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id (α := ℝ) (x := 𝓝 0)) |>.mul_const (∫ x, |ψ x| ∂μ))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ hd
  change 0 < δ at hd
  obtain ⟨hiδ,eqδ⟩ := compare (regularize f δ)
    (fun x hx => (((hc x hx).pow 2).add continuousAt_const).sqrt)
  refine le_trans (integral_mono hi (hiδ.add (hi'.const_mul δ)) ?_) ?_
  · intro x
    change f x * ψ x ≤ regularize f δ x * ψ x + δ * |ψ x|
    obtain ⟨l,u⟩ := reg_bounds (hf x) hd.le
    unfold regularize
    rcases le_total 0 (ψ x) with hp'|hp'
    · rw [abs_of_nonneg hp']
      nlinarith
    · rw [abs_of_nonpos hp']
      nlinarith
  · simp only [Pi.add_apply]
    rw [integral_add hiδ (hi'.const_mul δ), eqδ, integral_const_mul]
    exact add_le_add (h δ hd) le_rfl

open TensorCalculus Transport.Native

lemma gradient_smooth {φ : M → ℝ} (o : IsOpen U) (h : ScalarOn M U φ) :
    VectorFieldOn M U (gradient g φ) := by
  let α : OneForm M := fun y => (mfderiv M.model 𝓘(ℝ, ℝ) φ y).toLinearMap
  exact raised_smooth g (α := α) o fun V hv hs X hX => directional_smooth hv (h.mono hs) hX

lemma divergence_smooth {X : TangentField M} (o : IsOpen U) (h : VectorFieldOn M U X) :
    ScalarOn M U (divergence g X) := by
  intro x hx
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have hi (i : Fin M.dim) : ScalarOn M V
      (fun y => coframe x i y (nabla g (coordField x i) X y)) :=
    coframe_smooth i V hv Set.inter_subset_right _
      (nabla_smooth g hv ((extend_smooth x (basis x i)).mono Set.inter_subset_right)
        (h.mono Set.inter_subset_left))
  have he : divergence g X =ᶠ[𝓝 x] fun y =>
      ∑ i, coframe x i y (nabla g (coordField x i) X y) := by
    filter_upwards [hv.mem_nhds hm] with y hy
    exact trace_chart g hy.2 (leviLinear g (diff_of_smooth o hy.1 h))
  exact ((ContMDiffAt.sum fun i _ => (hi i).contMDiffAt
    (hv.mem_nhds hm)).congr_of_eventuallyEq he).contMDiffWithinAt

lemma laplacian_support {φ : M → ℝ} (h : ScalarOn M Set.univ φ) :
    tsupport (fun y => -laplacian g φ y) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro y hy
  by_contra hn
  have e := notMem_tsupport_iff_eventuallyEq.mp hn
  have z : gradient g φ =ᶠ[𝓝 y] 0 := by
    filter_upwards [e.eventuallyEq_nhds] with p hp
    have dz (v : Tangent M p) : d φ p v = 0 :=
      (DFunLike.congr_fun hp.mfderiv_eq v).trans (DFunLike.congr_fun
        (mvfderiv_const (I := M.model) (x := p) (0 : ℝ)) v)
    simp [Geometry.gradient, sharp, dz]
    rfl
  have hd := diff_of_smooth isOpen_univ (Set.mem_univ y) (gradient_smooth g isOpen_univ h)
  have q (v : Tangent M y) : leviCivita g (gradient g φ) y v = 0 := by
    have k := nabla_congr g (extend y v) (show Geometry.gradient g φ =ᶠ[𝓝 y] Geometry.gradient g φ - Geometry.gradient g φ by rw [sub_self]; exact z)
    rw [nabla_sub_right g (diff_extend v) hd hd, sub_self] at k
    simpa only [nabla, extend_self] using k
  exact hy (by simp [laplacian, divergence, traceMetric, q])

lemma weak_limit {f b : M → ℝ} (o : IsOpen U) (hf : ∀ x, 0 ≤ f x)
    (hc : ContinuousOn f U) (h : ∀ δ : ℝ, 0 < δ → weak g U (regularize f δ) b) :
    weak g U f b := by
  intro P φ s k sub pos
  have hs := laplacian_support g s
  exact limit_test g P hf (fun x hx => hc.continuousAt (o.mem_nhds (sub (hs hx))))
    (continuousOn_univ.mp (divergence_smooth g isOpen_univ (gradient_smooth g isOpen_univ s)).continuousOn).neg
    (k.of_isClosed_subset (isClosed_tsupport _) hs)
    (fun δ hd => h δ hd P φ s k sub pos)

def frozenFirst (x : M) (u v w : Tangent M x) (y : M) :=
  first g A F y (extend x u y) (extend x v y) (extend x w y)

lemma second_cyclic (o : IsOpen U) (s : SmoothOnForm U A) (h : Curvature U A F)
    (hx : x ∈ U) (t u v w : Tangent M x)
    (hd : ∀ a b c, D x (frozenFirst (A := A) (F := F) g x a b c)) :
    second g A F x t u v w - second g A F x t v u w + second g A F x t w u v = 0 := by
  let B := frozenFirst (A := A) (F := F) g x
  have e : B u v w =ᶠ[𝓝 x] B v u w - B w u v := by
    filter_upwards [o.mem_nhds hx] with y hy
    exact sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left (cyclic g o s h hy
      (extend x u y) (extend x v y) (extend x w y))) |>.trans (by
        simp only [Pi.sub_apply, B, frozenFirst]; abel)
  have k := dir_congr (X := extend x t) e
  rw [dir_sub (hd v u w) (hd w u v)] at k
  simp only [dir, ext_self] at k
  unfold B frozenFirst at k
  have c (a b c : Tangent M x) :
      first g A F x a b c = first g A F x b a c - first g A F x c a b := by
    have l := cyclic g o s h hx a b c
    exact (sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left l)).trans (by abel)
  dsimp only [second]
  rw [k, c u v w, c (leviCivita g (extend x u) x t) v w,
    c u (leviCivita g (extend x v) x t) w, c u v (leviCivita g (extend x w) x t)]
  simp only [mul_sub, sub_mul]
  abel

def commutator (A : Form M r 1) (F : Form M r 2) (x : M) (t u v w : Tangent M x) :=
  second g A F x t u v w - second g A F x u t v w

lemma rough_eq_commutators (o : IsOpen U) (s : SmoothOnForm U A) (h : Curvature U A F)
    (hx : x ∈ U) (v w : Tangent M x)
    (hd : ∀ a b c, D x (frozenFirst (A := A) (F := F) g x a b c))
    (hz : ∀ a b : Tangent M x, (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
        second g A F x a (basis x i) (basis x j) b) = 0) :
    rough g A F x v w = ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
      (commutator g A F x (basis x i) w (basis x j) v -
       commutator g A F x (basis x i) v (basis x j) w) := by
  have e (a b : Tangent M x) :
      commutator g A F x a w b v - commutator g A F x a v b w =
      -second g A F x a b v w - second g A F x w a b v + second g A F x v a b w := by
    have k := second_cyclic g o s h hx a b v w hd
    unfold commutator
    rw [sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left k)]
    abel
  simp_rw [e, smul_add, smul_sub, smul_neg, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hz, hz, sub_zero, add_zero]
  rfl

def adjD (A : Form M r 1) (X : TangentField M) (f : M → Mat r) :=
  dir X f + ev A X * f - f * ev A X

lemma adjD_expand {f : M → Mat r} {X Y : TangentField M}
    (hf : S x f) (ha : S x (ev A Y)) (hy : VF x Y) :
    adjD A X (adjD A Y f) x =
      dir X (dir Y f) x +
      (dir X (ev A Y) x * f x + ev A Y x * dir X f x) -
      (dir X f x * ev A Y x + f x * dir X (ev A Y) x) +
      ev A X x * adjD A Y f x - adjD A Y f x * ev A X x := by
  unfold adjD
  rw [Pi.sub_apply, Pi.add_apply, dir_sub (((hf.along hy).plus (ha.times hf)).md)
    (hf.times ha).md, dir_add (hf.along hy).md (ha.times hf).md,
    dir_mul ha hf, dir_mul hf ha]
  rfl

lemma adjD_commute (o : IsOpen U) (s : SmoothOnForm U A) (h : Curvature U A F)
    (hx : x ∈ U) (u v : Tangent M x) {f : M → Mat r} (hf : ∀ᶠ y in 𝓝 x, S y f) :
    adjD A (extend x u) (adjD A (extend x v) f) x -
    adjD A (extend x v) (adjD A (extend x u) f) x =
      F x ![u,v] * f x - f x * F x ![u,v] := by
  rw [adjD_expand hf.self_of_nhds (nearS o s hx v).self_of_nhds (extVF v).self_of_nhds,
    adjD_expand hf.self_of_nhds (nearS o s hx u).self_of_nhds (extVF u).self_of_nhds,
    commute hf u v, h.2 x hx, curv, Rext]
  simp only [adjD, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  noncomm_ring

variable {X Y Z : TangentField M}
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

lemma tensor_one (o : IsOpen U) (s : SmoothOnForm U A) (hx : x ∈ U) (hX : DF x X) :
    TensorialAt M.model (Geometry.Model M)
      (fun Y => dir X (ev A Y) x - ev A (nabla g X Y) x) x where
  add := by
    intro Y Z hY hZ
    have e : ev A (Y + Z) = ev A Y + ev A Z := by funext y; simp [lev]
    rw [e, dir_add (evD o s hx hY) (evD o s hx hZ)]
    simp only [lev, nabla_add_right g hX hY hZ, map_add]
    abel
  smul := by
    intro b Y hb hY
    have e : ev A (b • Y) = b • ev A Y := by funext y; simp [lev]
    rw [e, dir_smul hb (evD o s hx hY)]
    simp only [lev, nabla_leibniz g hb hX hY, map_add, map_smul, smul_sub]
    rw [show mvfderiv M.model b x (X x) = act X b x from rfl]
    abel

def insert (F : Form M r 2) (Y : TangentField M) : Form M r 1 :=
  fun y => (F y).curryLeft (Y y)

lemma insert_smooth (s : SmoothOnForm U F) (hY : VectorFieldOn M U Y) :
    SmoothOnForm U (insert F Y) := by
  intro V hv sub W hw
  have a := s V hv sub ![Y,W 0] (by
    intro i
    fin_cases i
    · exact hY.mono sub
    · exact hw 0)
  have e : (fun y => insert F Y y (fun i => W i y)) =
      (fun y => F y (fun i => (![Y,W 0] i) y)) := by
    funext y
    rw [insert, AlternatingMap.curryLeft_apply_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact a

lemma pair_insert : pair F Y Z = ev (insert F Y) Z := by
  funext y
  change F y ![Y y,Z y] = F y (Matrix.vecCons (Y y) (fun _ : Fin 1 => Z y))
  congr 1
  funext i
  fin_cases i <;> rfl

lemma pair_smooth (o : IsOpen U) (s : SmoothOnForm U F) (hx : x ∈ U)
    (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) : S x (pair F Y Z) := by
  rw [pair_insert]
  apply evS o (insert_smooth s hY) hx
  filter_upwards [o.mem_nhds hx] with y hy
  exact hZ.contMDiffAt (o.mem_nhds hy)

lemma pair_change (o : IsOpen U) (s : SmoothOnForm U F) (hx : x ∈ U)
    (hX : DF x X) (hY : VectorFieldOn M U Y) (hZ : DF x Z) :
    dir X (pair F Y Z) x - F x ![Y x,nabla g X Z x] =
    dir X (pair F Y (extend x (Z x))) x - F x ![Y x,leviCivita g (extend x (Z x)) x (X x)] := by
  have k := (tensor_one g o (insert_smooth s hY) hx hX).pointwise hZ
    (extDF (Z x)) (ext_self _).symm
  simp only [← pair_insert, pair] at k
  exact k

lemma dir_flip (X Y Z : TangentField M) :
    dir X (pair F Y Z) x = - dir X (pair F Z Y) x := by
  have e : pair F Y Z = -pair F Z Y := funext fun y => flip2 F (Z y) (Y y)
  rw [e]
  ext i j
  exact DFunLike.congr_fun (mvfderiv_neg (I := M.model) (x := x)
    (g := fun y => pair F Z Y y i j)) (X x)

lemma first_fields (o : IsOpen U) (s : SmoothOnForm U F) (hx : x ∈ U)
    (hX : DF x X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    first g A F x (X x) (Y x) (Z x) =
    adjD A X (pair F Y Z) x - pair F (nabla g X Y) Z x - pair F Y (nabla g X Z) x := by
  have a := sub_eq_iff_eq_add.mp (pair_change g o s hx hX hY (diff_of_smooth o hx hZ))
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have sv : SmoothOnForm V F := fun W hw hs => s W hw (hs.trans Set.inter_subset_left)
  have b := sub_eq_iff_eq_add.mp (pair_change g hv sv hm hX
    ((extend_smooth x (Z x)).mono Set.inter_subset_right) (diff_of_smooth o hx hY))
  rw [ext_self, dir_flip X (extend x (Z x)) (extend x (Y x)),
    flip2 F (nabla g X Y x) (Z x),
    flip2 F (leviCivita g (extend x (Y x)) x (X x)) (Z x)] at b
  simp only [adjD, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, a,
    dir_flip X Y (extend x (Z x)), b]
  dsimp only [first, pair, ev, dir, nabla]
  unfold C601.pair
  abel

lemma frozenFirst_smooth (o : IsOpen U) (s : SmoothOnForm U A) (h : Curvature U A F)
    (hx : x ∈ U) (a b c : Tangent M x) : S x (frozenFirst (A := A) (F := F) g x a b c) := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have sv : SmoothOnForm V F := fun W hw hs => h.1 W hw (hs.trans Set.inter_subset_left)
  have e (u) : VectorFieldOn M V (extend x u) := (extend_smooth x u).mono Set.inter_subset_right
  have p := pair_smooth hv sv hm (e b) (e c)
  have q := (nearS o s hx a).self_of_nhds
  have k := ((((p.along (extVF a).self_of_nhds).plus (q.times p)).minus (p.times q)).minus
    (pair_smooth hv sv hm (nabla_smooth g hv (e a) (e b)) (e c))).minus
    (pair_smooth hv sv hm (e b) (nabla_smooth g hv (e a) (e c)))
  intro i j
  apply (k i j).congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds hm] with y hy
  exact congrArg (fun m : Mat r => m i j)
    (first_fields g (A := A) hv sv hy (diff_of_smooth hv hy (e a)) (e b) (e c))

lemma adjD_sub {f k : M → Mat r} (hf : S x f) (hk : S x k) :
    adjD A X (f-k) x = adjD A X f x - adjD A X k x := by
  simp only [adjD, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, dir_sub hf.md hk.md,
    mul_sub, sub_mul]
  abel

lemma adjD_congr {f k : M → Mat r} (h : f =ᶠ[𝓝 x] k) :
    adjD A X f x = adjD A X k x := by
  simp only [adjD, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, dir_congr h, h.self_of_nhds]

lemma adjD_smooth {f : M → Mat r} (ha : S x (ev A X)) (hx : VF x X) (hf : S x f) :
    S x (adjD A X f) :=
  ((hf.along hx).plus (ha.times hf)).minus (hf.times ha)

lemma second_expand (o : IsOpen U) (s : SmoothOnForm U A) (h : Curvature U A F)
    (hx : x ∈ U) (t u v w : Tangent M x) :
    let T := extend x t
    let B := extend x u
    let Y := extend x v
    let Z := extend x w
    second g A F x t u v w =
      adjD A T (adjD A B (pair F Y Z)) x -
      adjD A T (pair F (nabla g B Y) Z) x - adjD A T (pair F Y (nabla g B Z)) x -
      first g A F x (leviCivita g B x t) v w -
      adjD A B (pair F (nabla g T Y) Z) x + pair F (nabla g B (nabla g T Y)) Z x +
      pair F (nabla g T Y) (nabla g B Z) x -
      adjD A B (pair F Y (nabla g T Z)) x + pair F (nabla g B Y) (nabla g T Z) x +
      pair F Y (nabla g B (nabla g T Z)) x := by
  intro T B Y Z
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have sv : SmoothOnForm V F := fun W hw hs => h.1 W hw (hs.trans Set.inter_subset_left)
  have e (a) : VectorFieldOn M V (extend x a) := (extend_smooth x a).mono Set.inter_subset_right
  let f := frozenFirst (A := A) (F := F) g x u v w
  have eq : f =ᶠ[𝓝 x] adjD A B (pair F Y Z) - pair F (nabla g B Y) Z -
      pair F Y (nabla g B Z) := by
    filter_upwards [hv.mem_nhds hm] with y hy
    exact first_fields g hv sv hy (diff_of_smooth hv hy (e u)) (e v) (e w)
  have p := adjD_smooth (nearS o s hx u).self_of_nhds (extVF u).self_of_nhds
    (pair_smooth hv sv hm (e v) (e w))
  have q := pair_smooth hv sv hm (nabla_smooth g hv (e u) (e v)) (e w)
  have l := pair_smooth hv sv hm (e v) (nabla_smooth g hv (e u) (e w))
  have left : second g A F x t u v w = adjD A T f x -
      first g A F x (leviCivita g B x t) v w -
      first g A F x u (leviCivita g Y x t) w -
      first g A F x u v (leviCivita g Z x t) := by
    simp only [second, adjD, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, dir, ev, T, ext_self]
    have fx : f x = first g A F x u v w := by simp [f, frozenFirst]
    rw [fx]
    rfl
  have ly := first_fields g (A := A) hv sv hm (extDF u)
    (nabla_smooth g hv (e t) (e v)) (e w)
  have lz := first_fields g (A := A) hv sv hm (extDF u)
    (e v) (nabla_smooth g hv (e t) (e w))
  have a (z) : nabla g T (extend x z) x = leviCivita g (extend x z) x t := by
    simp only [nabla, T, ext_self]
  simp only [ext_self, a, show extend x t = T from rfl] at ly lz
  rw [left, adjD_congr eq, adjD_sub (p.minus q) l, adjD_sub p q, ly, lz]
  unfold B Y Z
  abel

lemma sub_left (F : Form M r 2) (a b c : Tangent M x) :
    F x ![a-b,c] = F x ![a,c] - F x ![b,c] := by
  change (F x).curryLeft (a-b) ![c] = _
  rw [map_sub]
  rfl

lemma sub_right (F : Form M r 2) (a b c : Tangent M x) :
    F x ![a,b-c] = F x ![a,b] - F x ![a,c] := by
  rw [flip2 F (b-c) a, sub_left, flip2 F b a, flip2 F c a]
  abel

lemma commutator_formula (o : IsOpen U) (s : SmoothOnForm U A) (h : Curvature U A F)
    (hx : x ∈ U) (t u v w : Tangent M x) :
    commutator g A F x t u v w =
      F x ![t,u] * F x ![v,w] - F x ![v,w] * F x ![t,u] -
      F x ![curvature g (extend x t) (extend x u) (extend x v) x,w] -
      F x ![v,curvature g (extend x t) (extend x u) (extend x w) x] := by
  have hf : ∀ᶠ y in 𝓝 x, S y (pair F (extend x v) (extend x w)) := by
    let V := U ∩ (extChartAt M.model x).source
    have hv : IsOpen V := o.inter (isOpen_extChartAt_source x)
    have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
    have sv : SmoothOnForm V F := fun W hw hs => h.1 W hw (hs.trans Set.inter_subset_left)
    filter_upwards [hv.mem_nhds hm] with y hy
    exact pair_smooth hv sv hy ((extend_smooth x v).mono Set.inter_subset_right)
      ((extend_smooth x w).mono Set.inter_subset_right)
  have e := adjD_commute o s h hx t u hf
  dsimp only [commutator]
  rw [second_expand g o s h hx, second_expand g o s h hx]
  rw [coordinate_symmetry g x t u, coordinate_curvature, coordinate_curvature,
    sub_left, sub_right, sub_eq_iff_eq_add.mp e]
  simp only [C601.pair, ext_self]
  abel

lemma direction_linear (A : Form M r 1) (F : Form M r 2) (v w : Tangent M x) :
    IsLinearMap ℝ (fun u => first g A F x u v w) := by
  have hd (f : M → Mat r) (u z : Tangent M x) : diff f x (u+z) = diff f x u + diff f x z := by
    ext i j
    exact map_add (mvfderiv M.model (fun y => f y i j) x) u z
  have hs (f : M → Mat r) (c : ℝ) (u : Tangent M x) : diff f x (c • u) = c • diff f x u := by
    ext i j
    exact map_smul (mvfderiv M.model (fun y => f y i j) x) c u
  let P (v w : Tangent M x) := (AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm
    ((F x).curryLeft v) w
  have pe (v w : Tangent M x) : F x ![v,w] = P v w := by
    change F x ![v,w] = F x (Matrix.vecCons v (fun _ : Fin 1 => w))
    congr 1
    funext i
    fin_cases i <;> rfl
  have lin (a : Tangent M x) : IsLinearMap ℝ (P a) :=
    ((AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm ((F x).curryLeft a)).isLinear
  have ls (a b : Tangent M x) : leviCivita g (extend x a) x b =
      leviLinear g (diff_extend a) b := rfl
  have le (u : Tangent M x) : part A x u = L A x u := rfl
  constructor
  · intro u z
    dsimp only [first]
    rw [hd, le, le, le, map_add, add_mul, mul_add, ls, ls, ls, ls, ls, ls,
      map_add, map_add]
    simp only [flip2 F w (_ + _), flip2 F w (leviLinear g (diff_extend v) _),
      pe, (lin _).map_add]
    abel
  · intro c u
    dsimp only [first]
    rw [hs, le, le, map_smul, smul_mul_assoc, mul_smul_comm, ls, ls, ls, ls,
      map_smul, map_smul]
    simp only [flip2 F w (c • _), flip2 F w (leviLinear g (diff_extend v) _),
      pe, (lin _).map_smul, smul_sub, smul_add, smul_neg]

def rightMap (F : Form M r 2) (x : M) (v : Tangent M x) : Tangent M x →ₗ[ℝ] Mat r :=
  (AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm ((F x).curryLeft v)

lemma rightMap_apply (F : Form M r 2) (v w : Tangent M x) :
    rightMap F x v w = F x ![v,w] := by
  change F x (Matrix.vecCons v (fun _ : Fin 1 => w)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma slot_linear (o : IsOpen U) (s : SmoothOnForm U F) (hx : x ∈ U)
    (A : Form M r 1) (u w : Tangent M x) :
    IsLinearMap ℝ (fun v => first g A F x u v w) := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have sv : SmoothOnForm V F := fun W hw hs => s W hw (hs.trans Set.inter_subset_left)
  have e (a) : VectorFieldOn M V (extend x a) := (extend_smooth x a).mono Set.inter_subset_right
  have k := tensor_one g hv (insert_smooth sv (e w)) hm (extDF u)
  let J := TensorialAt.mkHom _ x k
  have eq (v : Tangent M x) :
      first g A F x u v w = -J v - part A x u * rightMap F x w v +
        rightMap F x w v * part A x u + rightMap F x (leviCivita g (extend x w) x u) v := by
    have j : J v = dir (extend x u) (pair F (extend x w) (extend x v)) x -
        pair F (extend x w) (nabla g (extend x u) (extend x v)) x := by
      rw [pair_insert,pair_insert]
      simpa only [ext_self] using TensorialAt.mkHom_apply k (extDF v)
    rw [j, rightMap_apply, rightMap_apply, dir_flip]
    simp only [pair, nabla, ext_self]
    rw [flip2 F v w, flip2 F (leviCivita g (extend x v) x u) w,
        flip2 F v (leviCivita g (extend x w) x u)]
    dsimp only [first,dir]
    rw [ext_self]
    unfold C601.pair
    simp only [mul_neg, neg_mul]
    abel
  constructor
  · intro a b
    rw [eq, eq, eq, map_add, map_add, map_add, mul_add, add_mul]
    abel
  · intro c a
    rw [eq, eq, map_smul, map_smul, map_smul, mul_smul_comm, smul_mul_assoc]
    simp only [smul_add, smul_sub, smul_neg]

lemma first_smooth (o : IsOpen U) (s : SmoothOnForm U A) (h : SmoothOnForm U F)
    (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) :
    S x (fun y => first g A F y (X y) (Y y) (Z y)) := by
  have a : ∀ᶠ y in 𝓝 x, VF y X := by
    filter_upwards [o.mem_nhds hx] with y hy
    exact hX.contMDiffAt (o.mem_nhds hy)
  have k := ((adjD_smooth (evS o s hx a) a.self_of_nhds
    (pair_smooth o h hx hY hZ)).minus (pair_smooth o h hx (nabla_smooth g o hX hY) hZ)).minus
    (pair_smooth o h hx hY (nabla_smooth g o hX hZ))
  intro i j
  apply (k i j).congr_of_eventuallyEq
  filter_upwards [o.mem_nhds hx] with y hy
  exact congrArg (fun m : Mat r => m i j) (first_fields g (A := A) o h hy
    (diff_of_smooth o hy hX) hY hZ)

open scoped ContDiff

def entry (i j : Fin r) (L : ℂ →L[ℝ] ℝ) : Mat r →ₗ[ℝ] ℝ where
  toFun a := L (a i j)
  map_add' := by simp
  map_smul' := fun c a => map_smul L c (a i j)

lemma entry_d {f : M → Mat r} (hf : S x f) (v : Tangent M x)
    (i j : Fin r) (L : ℂ →L[ℝ] ℝ) :
    d (fun y => entry i j L (f y)) x v = entry i j L (diff f x v) := by
  change mfderiv M.model 𝓘(ℝ,ℝ) (L ∘ (fun y => f y i j)) x v = _
  rw [mfderiv_comp x (L.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    (hf.md i j), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

abbrev MatBilin (M : Manifold) (r : ℕ) :=
  ∀ y : M, Tangent M y → Tangent M y → Mat r

def contractMat (B : MatBilin M r) (x : M) :=
  ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j • B x (basis x i) (basis x j)

lemma project_bilin (_o : IsOpen U) (B : MatBilin M r)
    (h1 : ∀ y ∈ U, ∀ w, IsLinearMap ℝ (fun v => B y v w))
    (h2 : ∀ y ∈ U, ∀ v, IsLinearMap ℝ (B y v))
    (hs : ∀ V : Set M, IsOpen V → V ⊆ U → ∀ Y Z : TangentField M, VectorFieldOn M V Y →
      VectorFieldOn M V Z → ∀ y ∈ V, S y (fun z => B z (Y z) (Z z)))
    (i j : Fin r) (L : ℂ →L[ℝ] ℝ) :
    ∃ b : BilinearField M, bilinearOn U b ∧
      ∀ y ∈ U, ∀ u v, b y u v = entry i j L (B y u v) := by
  classical
  let b : BilinearField M := fun y => if h : y ∈ U then {
      toFun := fun u => (entry i j L).comp ((h2 y h u).mk' _)
      map_add' := by
        intro a c
        apply LinearMap.ext
        intro w
        change entry i j L (B y (a+c) w) = entry i j L (B y a w) + entry i j L (B y c w)
        rw [(h1 y h w).map_add, map_add]
      map_smul' := by
        intro t a
        apply LinearMap.ext
        intro w
        change entry i j L (B y (t • a) w) = t • entry i j L (B y a w)
        rw [(h1 y h w).map_smul, map_smul] } else 0
  have eq (y) (hy : y ∈ U) (u v : Tangent M y) :
      b y u v = entry i j L (B y u v) := by
    dsimp only [b]
    rw [dite_eq_left hy]
    rfl
  refine ⟨b,?_,eq⟩
  intro V hv sub Y Z hY hZ
  have hh : ScalarOn M V (fun y => L (B y (Y y) (Z y) i j)) := fun y hy =>
    (L.contMDiff.contMDiffAt.comp y (hs V hv sub Y Z hY hZ y hy i j)).contMDiffWithinAt
  exact hh.congr fun y hy => eq y (sub hy) _ _

def derivMat (B : MatBilin M r) (x : M) (p u v : Tangent M x) :=
  diff (fun y => B y (extend x u y) (extend x v y)) x p -
    B x (leviCivita g (extend x u) x p) v - B x u (leviCivita g (extend x v) x p)

lemma contract_deriv_zero (o : IsOpen U) (B : MatBilin M r)
    (h1 : ∀ y ∈ U, ∀ w, IsLinearMap ℝ (fun v => B y v w))
    (h2 : ∀ y ∈ U, ∀ v, IsLinearMap ℝ (B y v))
    (hs : ∀ V : Set M, IsOpen V → V ⊆ U → ∀ Y Z : TangentField M, VectorFieldOn M V Y →
      VectorFieldOn M V Z → ∀ y ∈ V, S y (fun z => B z (Y z) (Z z)))
    (hz : ∀ y ∈ U, contractMat g B y = 0) (hx : x ∈ U) (p : Tangent M x) :
    (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
      derivMat g B x p (basis x i) (basis x j)) = 0 := by
  have test (i j : Fin r) (L : ℂ →L[ℝ] ℝ) :
      entry i j L (∑ a, ∑ b, (gram g x (basis x))⁻¹ a b •
        derivMat g B x p (basis x a) (basis x b)) = 0 := by
    obtain ⟨b,hb,eq⟩ := project_bilin o B h1 h2 hs i j L
    have z : contraction g b =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [o.mem_nhds hx] with y hy
      have e := congrArg (entry i j L) (hz y hy)
      simpa only [contractMat, map_sum, map_smul, map_zero, smul_eq_mul,
        contraction, traceMetric, eq y hy] using
        (show contraction g b y = entry i j L (0 : Mat r) from by
          rw [← hz y hy]
          simp only [contractMat, map_sum, map_smul, smul_eq_mul, contraction,
            traceMetric, eq y hy])
    have db (u v : Tangent M x) :
        bilinearD g b x p u v = entry i j L (derivMat g B x p u v) := by
      have e : (fun y => b y (extend x u y) (extend x v y)) =ᶠ[𝓝 x]
          fun y => entry i j L (B y (extend x u y) (extend x v y)) :=
        eventuallyEq_of_mem (o.mem_nhds hx) fun y hy => eq y hy _ _
      have h := hs _ (o.inter (isOpen_extChartAt_source x)) Set.inter_subset_left _ _
        ((extend_smooth x u).mono Set.inter_subset_right)
        ((extend_smooth x v).mono Set.inter_subset_right) x ⟨hx,mem_extChartAt_source x⟩
      rw [bilinearD, d_congr e, entry_d h, eq x hx, eq x hx, derivMat, map_sub, map_sub]
    have k := contraction_derivative g b o hx hb p
    rw [d_congr z] at k
    have zero : d (fun _ : M => 0) x p = 0 := by
      simp only [d, mfderiv_const]
      rfl
    rw [zero] at k
    simpa only [traceMetric, db, map_sum, map_smul, smul_eq_mul] using k.symm
  ext i j
  exact Complex.ext (test i j Complex.reCLM) (test i j Complex.imCLM)

lemma second_divergence (o : IsOpen U) (s : SmoothOnForm U A) (ym : YangMillsOn U g A)
    (h : Curvature U A F) (hx : x ∈ U) (p w : Tangent M x) :
    (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
        second g A F x p (basis x i) (basis x j) w) = 0 := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  let B : MatBilin M r := fun y a b => first g A F y a b (extend x w y)
  have hz : ∀ y ∈ V, contractMat g B y = 0 :=
    fun y hy => divergence_zero g o ym h hy.1 _
  have hd := contract_deriv_zero g hv B
    (fun _ _ _ => direction_linear g A F _ _)
    (fun _ hy a => slot_linear g o h.1 hy.1 A a _)
    (fun W hw sub Y Z hY hZ y hy =>
      first_smooth g hw (fun D hd hs => s D hd ((hs.trans sub).trans Set.inter_subset_left))
      (fun D hd hs => h.1 D hd ((hs.trans sub).trans Set.inter_subset_left)) hy hY hZ
      ((extend_smooth x w).mono (sub.trans Set.inter_subset_right))) hz hm p
  have e (a b : Tangent M x) :
      second g A F x p a b w =
        derivMat g B x p a b + part A x p * first g A F x a b w -
        first g A F x a b w * part A x p -
        first g A F x a b (leviCivita g (extend x w) x p) := by
    simp only [second, derivMat, B, ext_self]
    abel
  have ml (c : ℝ) (m : Mat r) : c • (part A x p * m) = part A x p * (c • m) := (mul_smul_comm ..).symm
  have mr (c : ℝ) (m : Mat r) : c • (m * part A x p) = (c • m) * part A x p := (smul_mul_assoc ..).symm
  simp_rw [e, smul_sub, smul_add, ml, mr,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hd, divergence_zero g o ym h hx,
    mul_zero, zero_mul, add_zero, sub_zero]

def action (F : Form M r 2) (x : M) (t u v w : Tangent M x) :=
  F x ![t,u] * F x ![v,w] - F x ![v,w] * F x ![t,u] -
    F x ![curvature g (extend x t) (extend x u) (extend x v) x,w] -
    F x ![v,curvature g (extend x t) (extend x u) (extend x w) x]

/-- The Weitzenböck identity in the preferred chart, without any normal-coordinate hypothesis. -/
theorem weitzenboeck (o : IsOpen U) (s : SmoothOnForm U A) (ym : YangMillsOn U g A)
    (h : Curvature U A F) (hx : x ∈ U) (v w : Tangent M x) :
    rough g A F x v w = ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
      (action g F x (basis x i) w (basis x j) v -
       action g F x (basis x i) v (basis x j) w) := by
  rw [rough_eq_commutators g o s h hx v w (fun a b c =>
    (frozenFirst_smooth g o s h hx a b c).md) (second_divergence g o s ym h hx)]
  simp only [commutator_formula g o s h hx, action]

open Support.Integration P202.Geometry.DivergenceGreen

lemma divergence_zero_integral (P : ChartPartition M)
    (hX : VectorFieldOn M Set.univ X) {K : Set M} (hk : IsCompact K)
    (hb : Disjoint K (M.model.boundary M)) (hz : ∀ y ∉ K, X y = 0) :
    Gauge.integral g P (divergence g X) = 0 := by
  obtain ⟨G,hG,C,hC⟩ := Transport.existence g
  obtain ⟨b⟩ := boundary_geometry_exists G
  let Y : P202.ConnectionData.Field M.presentation :=
    ⟨Transport.field X, fun x => (Transport.smooth_genome isOpen_univ X).mp hX x (Set.mem_univ x)⟩
  have hs : IsCompact (SmoothManifolds.ModelData.sectionSupport Y.val) := by
    apply hk.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hk.isClosed
    intro y hy
    by_contra hn
    apply hy
    change Atlas.tangentEquiv M y (X y) = 0
    rw [hz y hn, map_zero]
  obtain ⟨Q,hQ,eq⟩ := chartDivergence g G hG C hC b Y X (fun _ => rfl)
    (fun y v => Transport.nabla_eq g G C hG hC isOpen_univ hX (Set.mem_univ y) v) hs P
  have z : Q = 0 := by
    ext y
    have hy := (boundary_eq M).subset y.property
    rw [hQ, hz _ (fun h => Set.disjoint_left.mp hb h hy), map_zero]
    rfl
  rw [z, metric_integral_zero] at eq
  exact eq

lemma divergence_mul {f : M → ℝ} (o : IsOpen U) (hf : ScalarOn M U f)
    (hX : VectorFieldOn M U X) (hx : x ∈ U) :
    divergence g (f • X) x = g.g x (X x) (Geometry.gradient g f x) + f x * divergence g X x := by
  have t (v : Tangent M x) : leviCivita g (f • X) x v =
      d f x v • X x + f x • leviCivita g X x v := by
    simpa only [nabla, act, ext_self] using nabla_leibniz g
      (diff_scalar_on o hx hf) (diff_extend v) (diff_of_smooth o hx hX)
  have e : g.g x (X x) (Geometry.gradient g f x) =
      traceMetric g x (fun u v => d f x u * g.g x (X x) v) := by
    rw [← trace_swap]
    simp only [Geometry.gradient, sharp, traceMetric, map_sum, map_smul, smul_eq_mul, mul_assoc]
  rw [e]
  simp only [divergence, traceMetric, t, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def current (f φ : M → ℝ) : TangentField M :=
  φ • Geometry.gradient g f - f • Geometry.gradient g φ

lemma current_div {f φ : M → ℝ} (o : IsOpen U) (hf : ScalarOn M U f)
    (hp : ScalarOn M U φ) (hx : x ∈ U) :
    divergence g (current g f φ) x =
      φ x * laplacian g f x - f x * laplacian g φ x := by
  have h := gradient_smooth g o hf
  have k := gradient_smooth g o hp
  have e (v : Tangent M x) : leviCivita g (current g f φ) x v =
      leviCivita g (φ • Geometry.gradient g f) x v -
      leviCivita g (f • Geometry.gradient g φ) x v := by
    simpa only [current, nabla, ext_self] using nabla_sub_right g (diff_extend v)
      (diff_of_smooth o hx (hp.smul_section h)) (diff_of_smooth o hx (hf.smul_section k))
  have a : divergence g (current g f φ) x =
      divergence g (φ • Geometry.gradient g f) x - divergence g (f • Geometry.gradient g φ) x := by
    simp only [divergence, traceMetric, e, map_sub, LinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [a, divergence_mul g o hp h hx, divergence_mul g o hf k hx,
    g.symm x (Geometry.gradient g f x)]
  unfold laplacian
  ring

lemma current_off {f φ : M → ℝ} (hx : x ∉ tsupport φ) : current g f φ x = 0 := by
  have hp := notMem_tsupport_iff_eventuallyEq.mp hx
  have dz (v : Tangent M x) : d φ x v = 0 :=
    (DFunLike.congr_fun hp.mfderiv_eq v).trans (DFunLike.congr_fun
      (mvfderiv_const (I := M.model) (x := x) (0 : ℝ)) v)
  have he : φ x = 0 := hp.self_of_nhds
  simp [current, he, Geometry.gradient, sharp, dz]

lemma current_smooth {f φ : M → ℝ} (o : IsOpen U) (hf : ScalarOn M U f)
    (hp : ScalarOn M Set.univ φ) (sub : tsupport φ ⊆ U) :
    VectorFieldOn M Set.univ (current g f φ) := by
  intro y _
  by_cases h : y ∈ U
  · have hp' := hp.mono (Set.subset_univ U)
    have k : VectorFieldOn M U (current g f φ) :=
      (hp'.smul_section (gradient_smooth g o hf)).sub_section
        (hf.smul_section (gradient_smooth g o hp'))
    exact (k.contMDiffAt (o.mem_nhds h)).contMDiffWithinAt
  · have hz : VectorFieldOn M Set.univ (0 : TangentField M) := Bundle.contMDiffOn_zeroSection _ _
    apply ContMDiffAt.contMDiffWithinAt
    apply (hz.contMDiffAt (isOpen_univ.mem_nhds (Set.mem_univ y))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (show y ∈ (tsupport φ)ᶜ
      from fun he => h (sub he))] with z hz'
    simp only [current_off g (show z ∉ tsupport φ from hz'), Pi.zero_apply]

lemma div_off (hX : VectorFieldOn M Set.univ X) (z : X =ᶠ[𝓝 x] 0) :
    divergence g X x = 0 := by
  have hd := diff_of_smooth isOpen_univ (Set.mem_univ x) hX
  have q (v : Tangent M x) : leviCivita g X x v = 0 := by
    have k := nabla_congr g (extend x v) (show X =ᶠ[𝓝 x] X - X by rw [sub_self]; exact z)
    rw [nabla_sub_right g (diff_extend v) hd hd, sub_self] at k
    simpa only [nabla, extend_self] using k
  simp [divergence, traceMetric, q]

lemma compare_integral (P : ChartPartition M) {a b c : M → ℝ}
    (ha : Continuous a) (ka : HasCompactSupport a)
    (hb : Continuous b) (kb : HasCompactSupport b)
    (hc : Continuous c) (kc : HasCompactSupport c)
    (hz : Gauge.integral g P c = 0) (hle : ∀ x, a x ≤ b x + c x) :
    Gauge.integral g P a ≤ Gauge.integral g P b := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨G,hG,_⟩ := Transport.existence g
  obtain ⟨μ,_,hfin,he,_⟩ := P202.Geometry.RiemannianVolume.measure_chart_exists G
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  have eq (k : M → ℝ) (h : Continuous k) (hk : HasCompactSupport k) :
      (∫ y, k y ∂μ) = Gauge.integral g P k := by
    let q : C_c(M, ℝ) := ⟨⟨k,h⟩,hk⟩
    exact (he q).trans (volumeComparison M g G hG P q)
  have u := ha.integrable_of_hasCompactSupport (μ := μ) ka
  have v := hb.integrable_of_hasCompactSupport (μ := μ) kb
  have w := hc.integrable_of_hasCompactSupport (μ := μ) kc
  have le := integral_mono u (v.add w) hle
  simp only [Pi.add_apply, integral_add v w, eq a ha ka, eq b hb kb, eq c hc kc, hz, add_zero] at le
  exact le

lemma smooth_to_weak {f b : M → ℝ} (o : IsOpen U) (hb : Disjoint U (M.model.boundary M))
    (hf : ScalarOn M U f) (hc : ContinuousOn b U)
    (h : ∀ y ∈ U, -laplacian g f y ≤ b y) : weak g U f b := by
  intro P φ hp k sub pos
  have hs := current_smooth g o hf hp sub
  have off (y : M) (hy : y ∉ tsupport φ) :
      divergence g (current g f φ) y = 0 := by
    apply div_off g hs
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy] with z hz
    exact current_off g hz
  have cs : HasCompactSupport (divergence g (current g f φ)) := by
    apply k.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    exact hy (off y hn)
  have lp := laplacian_support g hp
  have cl : Continuous (fun y => -laplacian g φ y) :=
    (continuousOn_univ.mp (divergence_smooth g isOpen_univ
      (gradient_smooth g isOpen_univ hp)).continuousOn).neg
  have kl : HasCompactSupport (fun y => -laplacian g φ y) :=
    k.of_isClosed_subset (isClosed_tsupport _) lp
  have ca : Continuous (fun y => f y * -laplacian g φ y) :=
    continuous_of_tsupport fun y hy =>
      (hf.continuousOn.continuousAt (o.mem_nhds (sub (lp (tsupport_mul_subset_right hy))))).mul
        cl.continuousAt
  have cb : Continuous (fun y => b y * φ y) :=
    continuous_of_tsupport fun y hy =>
      (hc.continuousAt (o.mem_nhds (sub (tsupport_mul_subset_right hy)))).mul
        (continuousOn_univ.mp hp.continuousOn).continuousAt
  refine compare_integral g P ca (kl.mul_left (f := f)) cb (k.mul_left (f := b))
    (continuousOn_univ.mp (divergence_smooth g isOpen_univ hs).continuousOn) cs
    (divergence_zero_integral g P hs k (Disjoint.mono_left sub hb) (fun _ => current_off g)) ?_
  intro y
  by_cases hy : y ∈ tsupport φ
  · rw [current_div g o hf (hp.mono (Set.subset_univ U)) (sub hy)]
    nlinarith [mul_le_mul_of_nonneg_right (h y (sub hy)) (pos y)]
  · rw [off y hy, image_eq_zero_of_notMem_tsupport hy,
      show -laplacian g φ y = 0 from image_eq_zero_of_notMem_tsupport (f := fun y => -laplacian g φ y) (fun hz => hy (lp hz))]
    simp

lemma weak_regularization {f b : M → ℝ} (o : IsOpen U) (hb : Disjoint U (M.model.boundary M))
    (hf : ∀ y, 0 ≤ f y) (hc : ContinuousOn f U) (hk : ContinuousOn b U)
    (hs : ∀ δ : ℝ, 0 < δ → ScalarOn M U (regularize f δ))
    (h : ∀ δ : ℝ, 0 < δ → ∀ y ∈ U, -laplacian g (regularize f δ) y ≤ b y) :
    weak g U f b :=
  weak_limit g o hf hc fun δ hd => smooth_to_weak g o hb (hs δ hd) hk (h δ hd)

def halfSquare (f : M → ℝ) (y : M) := f y ^ 2 / 2

lemma regularize_smooth {f : M → ℝ} (o : IsOpen U) (hs : ScalarOn M U (halfSquare f))
    {δ : ℝ} (hd : 0 < δ) : ScalarOn M U (regularize f δ) := by
  have e : (fun y => f y ^ 2 + δ ^ 2) = fun y =>
      (halfSquare f y + halfSquare f y) + δ ^ 2 := by
    funext y
    unfold halfSquare
    ring
  have hc : ScalarOn M U (fun y => f y ^ 2 + δ ^ 2) := by
    rw [e]
    exact (hs.add hs).add contMDiffOn_const
  intro y hy
  exact ((Real.contDiffAt_sqrt (n := ∞) (show f y ^ 2 + δ ^ 2 ≠ 0 by positivity)).contMDiffAt.comp
    y (hc.contMDiffAt (o.mem_nhds hy))).contMDiffWithinAt

lemma halfSquare_gradient {f : M → ℝ} (o : IsOpen U) (hs : ScalarOn M U (halfSquare f))
    {δ : ℝ} (hd : 0 < δ) (hx : x ∈ U) :
    Geometry.gradient g (halfSquare f) x =
      regularize f δ x • Geometry.gradient g (regularize f δ) x := by
  let u := regularize f δ
  let q := halfSquare f
  have h : DiffScalar x u := diff_scalar_on o hx (regularize_smooth o hs hd)
  have k : DiffScalar x q := diff_scalar_on o hx hs
  have e : (fun y => u y * u y) = fun y => q y + q y + δ^2 := by
    funext y
    rw [← sq]
    unfold u regularize q halfSquare
    rw [Real.sq_sqrt (by positivity)]
    ring
  have c : DiffScalar x (fun _ => δ^2) := mdifferentiableAt_const
  have he (v : Tangent M x) : d q x v = u x * d u x v := by
    have t := d_mul h h v
    have z : d (fun _ : M => δ^2) x v = 0 := by
      simp only [d, mfderiv_const]
      rfl
    rw [e, d_add (f := fun y => q y + q y) (k.add k) c, d_add k k, z] at t
    linarith
  change sharp g x (d q x) = u x • sharp g x (d u x)
  simp only [sharp, he, Finset.smul_sum, smul_smul, mul_left_comm]

lemma halfSquare_laplacian {f : M → ℝ} (o : IsOpen U) (hs : ScalarOn M U (halfSquare f))
    {δ : ℝ} (hd : 0 < δ) (hx : x ∈ U) :
    let u := regularize f δ
    laplacian g (halfSquare f) x =
      g.g x (Geometry.gradient g u x) (Geometry.gradient g u x) + u x * laplacian g u x := by
  intro u
  have h : ScalarOn M U u := regularize_smooth o hs hd
  have e : Geometry.gradient g (halfSquare f) =ᶠ[𝓝 x] u • Geometry.gradient g u :=
    eventuallyEq_of_mem (o.mem_nhds hx) (fun _ hy => halfSquare_gradient g o hs hd hy)
  have t (v : Tangent M x) :
      leviCivita g (Geometry.gradient g (halfSquare f)) x v =
      leviCivita g (u • Geometry.gradient g u) x v := by
    simpa only [nabla, ext_self] using nabla_congr g (extend x v) e
  refine Eq.trans ?_ (divergence_mul g o h (gradient_smooth g o h) hx)
  simp only [laplacian, divergence, traceMetric, t]

def gradSq (f : M → ℝ) (x : M) :=
  g.g x (Geometry.gradient g f x) (Geometry.gradient g f x)

/-- A smooth half squared norm suffices, even where the norm itself is nonsmooth. -/
theorem kato {f b : M → ℝ} (o : IsOpen U) (hb : Disjoint U (M.model.boundary M))
    (hf : ∀ y, 0 ≤ f y) (hs : ScalarOn M U (halfSquare f))
    (hc : ContinuousOn b U) (hp : ∀ y ∈ U, 0 ≤ b y)
    (h : ∀ y ∈ U, ∃ n : ℝ, 0 ≤ n ∧
        n - laplacian g (halfSquare f) y ≤ b y * f y ∧
        gradSq g (halfSquare f) y ≤ f y ^ 2 * n) :
    (∀ δ : ℝ, 0 < δ → ∀ y ∈ U, -laplacian g (regularize f δ) y ≤ b y) ∧
    weak g U f b := by
  have reg (δ : ℝ) (hd : 0 < δ) (y : M) (hy : y ∈ U) :
      -laplacian g (regularize f δ) y ≤ b y := by
    obtain ⟨n,hn,hp',hk⟩ := h y hy
    apply kato_regularized (hf y) hd (hp y hy) hn hp' hk
    have z : gradSq g (halfSquare f) y / (f y ^ 2 + δ ^ 2) =
        gradSq g (regularize f δ) y := by
      rw [div_eq_iff (by positivity : f y ^ 2 + δ ^ 2 ≠ 0)]
      unfold gradSq
      rw [halfSquare_gradient g o hs hd hy, map_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
        show (regularize f δ y)^2 = f y ^ 2 + δ ^ 2 from Real.sq_sqrt (by positivity), mul_comm]
    rw [z, halfSquare_laplacian g o hs hd hy]
    unfold gradSq regularize
    ring
  have cf : ContinuousOn f U := by
    have c : ContinuousOn (fun y => Real.sqrt (halfSquare f y + halfSquare f y)) U :=
      (hs.continuousOn.add hs.continuousOn).sqrt
    apply c.congr
    intro y _
    dsimp only
    rw [show halfSquare f y + halfSquare f y = f y ^ 2 by unfold halfSquare; ring,
      Real.sqrt_sq (hf y)]
  exact ⟨reg, weak_regularization g o hb hf cf hc (fun _ hd => regularize_smooth o hs hd) reg⟩

def CurveJet (c : ℝ → Mat r) (a : Mat r) :=
  ∀ i j, ContDiff ℝ ∞ (fun t => c t i j) ∧ HasDerivAt (fun t => c t i j) (a i j) 0

lemma CurveJet.const (a : Mat r) : CurveJet (fun _ => a) 0 :=
  fun _ _ => ⟨contDiff_const, hasDerivAt_const _ _⟩

lemma CurveJet.mul {c d : ℝ → Mat r} {a b : Mat r} (hc : CurveJet c a) (hd : CurveJet d b) :
    CurveJet (fun t => c t * d t) (a * d 0 + c 0 * b) := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact ⟨ContDiff.sum fun k _ => (hc i k).1.mul (hd k j).1,
    HasDerivAt.fun_sum fun k _ => (hc i k).2.mul (hd k j).2⟩

lemma CurveJet.star {c : ℝ → Mat r} {a : Mat r} (hc : CurveJet c a) :
    CurveJet (fun t => (c t)ᴴ) aᴴ :=
  fun i j => ⟨Complex.conjCLE.contDiff.comp (hc j i).1,(hc j i).2.star⟩

lemma CurveJet.mem {c : ℝ → Mat r} {a : Mat r} (hc : CurveJet c a)
    (L : Submodule ℝ (Mat r)) (hm : ∀ t, c t ∈ L) : a ∈ L := by
  have ht : Tendsto (slope c 0) (𝓝[≠] 0) (𝓝 a) := by
    change Tendsto (fun t i j => slope c 0 t i j) _ (𝓝 (fun i j => a i j))
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hc i j).2.tendsto_slope
  apply L.closed_of_finiteDimensional.mem_of_tendsto ht
  exact Eventually.of_forall fun t => by
    rw [slope_def_module]
    exact L.smul_mem _ (L.sub_mem (hm t) (hm 0))

lemma conjugate_mem (G : StructureGroup r) {a u : Mat r} (ha : a ∈ G.lie)
    (hu : u ∈ G.carrier) : uᴴ * a * u ∈ G.lie := by
  obtain ⟨c,h0,hc,hd⟩ := (G.velocity a).mp ha
  apply (G.velocity _).mpr
  refine ⟨fun t => uᴴ * c t * u, ?_, fun t =>
    G.mul _ (G.mul _ (G.inv _ hu) _ (hc t)) _ hu, ?_⟩
  · simp only [h0, mul_one, (G.unitary _ hu).1]
  · have h := ((CurveJet.const uᴴ).mul (show CurveJet c a from hd)).mul (CurveJet.const u)
    simpa only [CurveJet, zero_mul, mul_zero, zero_add, add_zero] using h

lemma bracket_mem (G : StructureGroup r) {a b : Mat r} (ha : a ∈ G.lie) (hb : b ∈ G.lie) :
    a*b - b*a ∈ G.lie := by
  obtain ⟨c,h0,hc,hd⟩ := (G.velocity b).mp hb
  have h : CurveJet c b := hd
  have k := ((h.star.mul (CurveJet.const a)).mul h).mem G.lie
    (fun t => conjugate_mem G ha (hc t))
  rw [h0, skew_of_velocity G hb, Matrix.conjTranspose_one, mul_zero, add_zero,
    mul_one, one_mul, neg_mul] at k
  rwa [sub_eq_neg_add]

lemma matrix_md {f : M → Mat r} (h : S x f) :
    MDifferentiableAt M.model 𝓘(ℝ, Mat r) f x := by
  let L : (Fin r → Fin r → ℂ) →L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have k : MDifferentiableAt M.model 𝓘(ℝ, Fin r → Fin r → ℂ)
      (fun y i j => f y i j) x :=
    mdifferentiableAt_pi_space.mpr fun i => mdifferentiableAt_pi_space.mpr fun j => h.md i j
  exact L.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp) |>.comp x k

lemma linear_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → Mat r} (h : S x f) (v : Tangent M x) (L : Mat r →L[ℝ] E) :
    mvfderiv M.model (L ∘ f) x v = L (diff f x v) := by
  have eq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (P : Mat r →L[ℝ] W) :
      mvfderiv M.model (P ∘ f) x v = P (mvfderiv M.model f x v) := by
    unfold mvfderiv
    rw [mfderiv_comp x (P.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
      (matrix_md h), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  rw [eq]
  congr 1
  ext i j
  exact (eq (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap).symm

lemma diff_mem {f : M → Mat r} (h : S x f) (v : Tangent M x)
    (L : Submodule ℝ (Mat r)) (hm : ∀ᶠ y in 𝓝 x, f y ∈ L) :
    diff f x v ∈ L := by
  let : IsClosed (L : Set (Mat r)) := L.closed_of_finiteDimensional
  let P := L.mkQ.toContinuousLinearMap
  have e : P ∘ f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hm] with y hy
    exact Submodule.Quotient.mk_eq_zero L |>.mpr hy
  apply (Submodule.Quotient.mk_eq_zero L).mp
  change P (diff f x v) = 0
  rw [← linear_diff h]
  exact (DFunLike.congr_fun e.mfderiv_eq v).trans (DFunLike.congr_fun
    (mvfderiv_const (I := M.model) (x := x) (0 : Mat r ⧸ L)) v)

def continuousPair (G : StructureGroup r) : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (show Mat r →ₗ[ℝ] Mat r →L[ℝ] ℝ from {
    toFun := fun a => (G.inner a).toContinuousLinearMap
    map_add' := by intro a b; ext y; simp
    map_smul' := by intro c a; ext y; simp })

lemma CurveJet.deriv {c : ℝ → Mat r} {a : Mat r} (hc : CurveJet c a) :
    HasDerivAt c a 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  change Tendsto (fun t i j => slope c 0 t i j) _ (𝓝 (fun i j => a i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hc i j).2.tendsto_slope

lemma ad_invariant (G : StructureGroup r) {a b d : Mat r}
    (ha : a ∈ G.lie) (hb : b ∈ G.lie) (hd : d ∈ G.lie) :
    G.inner (a*b-b*a) d + G.inner b (a*d-d*a) = 0 := by
  obtain ⟨c,h0,hc,h⟩ := (G.velocity a).mp ha
  let f := fun (z : Mat r) (t : ℝ) => c t * z * (c t)ᴴ
  have hj : CurveJet c a := h
  have e (z : Mat r) : HasDerivAt (f z) (a*z-z*a) 0 := by
    have k := ((hj.mul (CurveJet.const z)).mul hj.star).deriv
    rw [h0, skew_of_velocity G ha, Matrix.conjTranspose_one, mul_zero,
      add_zero, mul_one, one_mul, mul_neg, ← sub_eq_add_neg] at k
    exact k
  have l := ((continuousPair G).hasFDerivAt.comp_hasDerivAt 0 (e b)).clm_apply (e d)
  have eq : (fun t => ((continuousPair G) ∘ f b) t (f d t)) = fun _ => G.inner b d := by
    funext t
    have k := G.invariant _ (G.inv _ (hc t)) _ hb _ hd
    rw [Matrix.conjTranspose_conjTranspose] at k
    exact k
  rw [eq] at l
  have k := l.unique (hasDerivAt_const _ _)
  have z (m) : f m 0 = m := by simp [f,h0]
  rw [Function.comp_apply,z,z] at k
  exact k

variable (G : StructureGroup r)
lemma curvature_mem (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hx : x ∈ U) (v w : Tangent M x) : F x ![v,w] ∈ G.lie := by
  have e (a b : Tangent M x) : dir (extend x a) (ev A (extend x b)) x ∈ G.lie :=
    diff_mem (nearS o s hx b).self_of_nhds _ G.lie
      (eventually_of_mem (o.mem_nhds hx) fun _ hy => ha _ hy _)
  rw [h.2 x hx,curv,Rext]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_assoc]
  exact G.lie.add_mem (G.lie.sub_mem (e v w) (e w v))
    (bracket_mem G (ha x hx _) (ha x hx _))

lemma first_mem (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hx : x ∈ U) (u v w : Tangent M x) : first g A F x u v w ∈ G.lie := by
  have k {y : M} (hy : y ∈ U) := curvature_mem G o s ha h hy
  have sf : S x (pair F (extend x v) (extend x w)) :=
    pair_smooth (o.inter (isOpen_extChartAt_source x))
      (fun W hw hs => h.1 W hw (hs.trans Set.inter_subset_left)) ⟨hx,mem_extChartAt_source x⟩
      ((extend_smooth x v).mono Set.inter_subset_right)
      ((extend_smooth x w).mono Set.inter_subset_right)
  have dz := diff_mem sf u G.lie (eventually_of_mem (o.mem_nhds hx) fun _ hy => k hy _ _)
  dsimp only [first]
  rw [add_sub_assoc]
  exact G.lie.sub_mem (G.lie.sub_mem (G.lie.add_mem dz
    (bracket_mem G (ha x hx u) (k hx v w))) (k hx _ _)) (k hx _ _)

lemma matrix_smooth {f : M → Mat r} (h : S x f) :
    ContMDiffAt M.model 𝓘(ℝ, Mat r) ∞ f x := by
  let L : (Fin r → Fin r → ℂ) →L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have k : ContMDiffAt M.model 𝓘(ℝ, Fin r → Fin r → ℂ) ∞
      (fun y i j => f y i j) x :=
    contMDiffAt_pi_module_iff.mpr fun i => contMDiffAt_pi_module_iff.mpr fun j => h i j
  exact L.contMDiff.contMDiffAt.comp x k

lemma inner_smooth {a b : M → Mat r} (ha : S x a) (hb : S x b) :
    ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (fun y => G.inner (a y) (b y)) x :=
  ((continuousPair G).contMDiff.contMDiffAt.comp x (matrix_smooth ha)).clm_apply (matrix_smooth hb)

lemma inner_d {a b : M → Mat r} (ha : S x a) (hb : S x b) (v : Tangent M x) :
    d (fun y => G.inner (a y) (b y)) x v =
    G.inner (diff a x v) (b x) + G.inner (a x) (diff b x v) := by
  let c := continuousPair G ∘ a
  have hc : MDifferentiableAt M.model 𝓘(ℝ, Mat r →L[ℝ] ℝ) c x :=
    ((continuousPair G).contMDiff.contMDiffAt.comp x (matrix_smooth ha)).mdifferentiableAt
      (n := ∞) (by simp)
  let φ := extChartAt M.model x
  have chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : M → E}
      (h : MDifferentiableAt M.model 𝓘(ℝ,E) z x) :
      mvfderiv M.model z x v = fderivWithin ℝ (z ∘ φ.symm) (Set.range M.model)
        (φ x) (tangentSpaceCastModel M.model x v) := by
    unfold mvfderiv mfderiv
    rw [ite_eq_left h]
    rfl
  have h : MDifferentiableAt M.model 𝓘(ℝ,ℝ) (fun y => c y (b y)) x :=
    (inner_smooth G ha hb).mdifferentiableAt (by simp)
  have ac : DifferentiableWithinAt ℝ (c ∘ φ.symm) (Set.range M.model) (φ x) :=
    ((mdifferentiableAt_iff _ _).mp hc).2
  have ab : DifferentiableWithinAt ℝ (b ∘ φ.symm) (Set.range M.model) (φ x) :=
    ((mdifferentiableAt_iff _ _).mp (matrix_md hb)).2
  have bb : mvfderiv M.model b x v = diff b x v :=
    linear_diff hb v (ContinuousLinearMap.id ℝ (Mat r))
  have cc : mvfderiv M.model c x v = continuousPair G (diff a x v) :=
    linear_diff ha v (continuousPair G)
  change mvfderiv M.model (fun y => c y (b y)) x v =
    continuousPair G (diff a x v) (b x) + c x (diff b x v)
  rw [← bb, ← cc, chart h, chart hc, chart (matrix_md hb)]
  change fderivWithin ℝ (fun z => (c ∘ φ.symm) z ((b ∘ φ.symm) z)) _ _ _ = _
  rw [fderivWithin_clm_apply (M.model.uniqueDiffOn (φ x) ⟨_,rfl⟩) ac ab,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, Function.comp_apply, φ.left_inv (mem_extChartAt_source x), add_comm]

lemma adjD_metric {a b : M → Mat r} (ha : S x a) (hb : S x b)
    (ma : a x ∈ G.lie) (mb : b x ∈ G.lie) (mA : part A x (X x) ∈ G.lie) :
    d (fun y => G.inner (a y) (b y)) x (X x) =
      G.inner (adjD A X a x) (b x) + G.inner (a x) (adjD A X b x) := by
  have e := ad_invariant G mA ma mb
  simp only [map_sub, LinearMap.sub_apply] at e
  rw [inner_d G ha hb]
  simp only [adjD, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, dir, ev, map_add,
    map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  linarith only [e]

abbrev RealBilin (M : Manifold) := ∀ y : M, Tangent M y → Tangent M y → ℝ

structure Regular (U : Set M) (B : RealBilin M) : Prop where
  left : ∀ y ∈ U, ∀ w, IsLinearMap ℝ (fun v => B y v w)
  right : ∀ y ∈ U, ∀ v, IsLinearMap ℝ (B y v)
  smooth : ∀ V : Set M, IsOpen V → V ⊆ U → ∀ Y Z : TangentField M, VectorFieldOn M V Y →
      VectorFieldOn M V Z → ScalarOn M V (fun z => B z (Y z) (Z z))

lemma Regular.rep {B : RealBilin M} (h : Regular U B) :
    ∃ b : BilinearField M, bilinearOn U b ∧ ∀ y ∈ U, ∀ u v, b y u v = B y u v := by
  classical
  let b : BilinearField M := fun y => if hy : y ∈ U then {
      toFun := fun u => (h.right y hy u).mk' _
      map_add' := fun a c => LinearMap.ext fun w => (h.left y hy w).map_add a c
      map_smul' := fun t a => LinearMap.ext fun w => (h.left y hy w).map_smul t a } else 0
  have e (y) (hy : y ∈ U) (u v : Tangent M y) : b y u v = B y u v := by
    dsimp only [b]
    rw [dite_eq_left hy]
    rfl
  exact ⟨b,fun V hv sub Y Z hY hZ => (h.smooth V hv sub Y Z hY hZ).congr
    (fun y hy => e y (sub hy) _ _), e⟩

lemma trace_smooth {B : RealBilin M} (o : IsOpen U) (h : Regular U B) :
    ScalarOn M U (fun y => traceMetric g y (B y)) := by
  obtain ⟨b,hb,e⟩ := h.rep
  apply (contraction_smooth g b o hb).congr
  intro y hy
  simp only [contraction, traceMetric, e y hy]

lemma trace_d {B : RealBilin M} (o : IsOpen U) (h : Regular U B) (hx : x ∈ U)
    (p : Tangent M x) :
    d (fun y => traceMetric g y (B y)) x p = traceMetric g x (fun u v =>
      d (fun y => B y (extend x u y) (extend x v y)) x p -
        B x (leviCivita g (extend x u) x p) v - B x u (leviCivita g (extend x v) x p)) := by
  obtain ⟨b,hb,e⟩ := h.rep
  have he : (fun y => traceMetric g y (B y)) =ᶠ[𝓝 x] contraction g b := by
    filter_upwards [o.mem_nhds hx] with y hy
    simp only [contraction, traceMetric, e y hy]
  rw [d_congr he, contraction_derivative g b o hx hb]
  congr 1
  funext u v
  have t : (fun y => b y (extend x u y) (extend x v y)) =ᶠ[𝓝 x]
      fun y => B y (extend x u y) (extend x v y) :=
    eventuallyEq_of_mem (o.mem_nhds hx) fun _ hy => e _ hy _ _
  rw [bilinearD, d_congr t, e x hx, e x hx]

def pairTwo (x : M) (B C : Tangent M x → Tangent M x → Mat r) :=
  traceMetric g x (fun a b => traceMetric g x (fun c d => G.inner (B a c) (C b d))) / 2

lemma formPair_eq (F H : Form M r 2) (x : M) :
    formPair g (fun a b => G.inner a b) F H x =
    pairTwo g G x (fun a b => F x ![a,b]) (fun a b => H x ![a,b]) := by
  have two (f : (Fin 2 → Fin M.dim) → ℝ) :
      ∑ i, f i = ∑ a, ∑ b, f ![a,b] := by
    rw [← (finTwoArrowEquiv (Fin M.dim)).symm.sum_comp f, Fintype.sum_prod_type]
    rfl
  have e (a b : Fin M.dim) : (fun k => basis x (![a,b] k)) = ![basis x a,basis x b] := by
    funext i
    fin_cases i <;> rfl
  simp only [formPair, two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e,
    pairTwo, traceMetric, Finset.mul_sum, mul_assoc]
  norm_num [Nat.factorial]
  simp only [div_eq_inv_mul, Finset.mul_sum, mul_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

lemma firstMap_add (F : Form M r 2) (a b c : Tangent M x) :
    F x ![a+b,c] = F x ![a,c] + F x ![b,c] := by
  change (F x).curryLeft (a+b) ![c] = _
  rw [map_add]
  rfl
lemma firstMap_smul (F : Form M r 2) (t : ℝ) (a c : Tangent M x) :
    F x ![t • a,c] = t • F x ![a,c] := by
  change (F x).curryLeft (t • a) ![c] = _
  rw [map_smul]
  rfl

def singlePair (F H : Form M r 2) (Y Z : TangentField M) : RealBilin M :=
  fun y a b => G.inner (F y ![Y y,a]) (H y ![Z y,b])

lemma single_regular (_o : IsOpen U) (hf : SmoothOnForm U F) (hh : SmoothOnForm U H)
    (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    Regular U (singlePair G F H Y Z) := by
  constructor
  · intro y _ w
    constructor
    · intro a b
      simp only [singlePair, ← rightMap_apply, map_add, LinearMap.add_apply]
    · intro t a
      simp only [singlePair, ← rightMap_apply, map_smul, LinearMap.smul_apply]
  · intro y _ v
    constructor
    · intro a b
      simp only [singlePair, ← rightMap_apply, map_add]
    · intro t a
      simp only [singlePair, ← rightMap_apply, map_smul]
  · intro V hv sub X W hX hW y hy
    exact (inner_smooth G
      (pair_smooth hv (F := F) (fun D hd hs => hf D hd (hs.trans sub)) hy (hY.mono sub) hX)
      (pair_smooth hv (F := H) (fun D hd hs => hh D hd (hs.trans sub)) hy (hZ.mono sub) hW)).contMDiffWithinAt

def oncePair (F H : Form M r 2) : RealBilin M :=
  fun y a b => traceMetric g y (fun v w => G.inner (F y ![a,v]) (H y ![b,w]))

lemma once_regular (hf : SmoothOnForm U F) (hh : SmoothOnForm U H) :
    Regular U (oncePair g G F H) := by
  constructor
  · intro y _ w
    constructor
    · intro a b
      simp only [oncePair, traceMetric, firstMap_add, map_add, LinearMap.add_apply, mul_add,
        Finset.sum_add_distrib]
    · intro t a
      simp only [oncePair, traceMetric, firstMap_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_left_comm]
  · intro y _ v
    constructor
    · intro a b
      simp only [oncePair, traceMetric, firstMap_add, map_add, mul_add, Finset.sum_add_distrib]
    · intro t a
      simp only [oncePair, traceMetric, firstMap_smul, map_smul, smul_eq_mul, Finset.mul_sum,
        mul_left_comm]
  · intro V hv sub Y Z hY hZ
    exact trace_smooth g hv (single_regular G hv
      (F := F) (H := H) (fun D hd hs => hf D hd (hs.trans sub))
      (fun D hd hs => hh D hd (hs.trans sub)) hY hZ)

lemma pairing_smooth (o : IsOpen U) (hf : SmoothOnForm U F) (hh : SmoothOnForm U H) :
    ScalarOn M U (formPair g (fun a b => G.inner a b) F H) := by
  have k := trace_smooth g o (once_regular g G hf hh)
  apply (k.mul (contMDiffOn_const (c := (2 : ℝ)⁻¹))).congr
  intro y _
  rw [formPair_eq, pairTwo, div_eq_mul_inv]
  rfl

lemma size_continuous (o : IsOpen U) (hf : SmoothOnForm U F) :
    ContinuousOn (size g F G) U :=
  (pairing_smooth g G o hf hf).continuousOn.sqrt

open P202.Geometry.RicciScalarBianchi
lemma frame_exists (x : M) : ∃ e : Frame M x, orthonormal g x e := by
  obtain ⟨h,hm,_⟩ := Transport.existence g
  obtain ⟨b,hb⟩ := exists_orthonormal_basis h x
  refine ⟨b.map (Atlas.tangentEquiv M x).symm, ?_⟩
  unfold orthonormal
  ext i j
  simp only [gram, Matrix.of_apply, Module.Basis.map_apply, Matrix.one_apply]
  rw [← hm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hb]

lemma trace_frame {e : Frame M x} (he : orthonormal g x e)
    (B : Tangent M x → Tangent M x → ℝ)
    (hl : ∀ z, IsLinearMap ℝ (fun v => B v z))
    (hr : ∀ v, IsLinearMap ℝ (B v)) :
    traceMetric g x B = ∑ i, B (e i) (e i) := by
  obtain ⟨h,hm,_⟩ := Transport.existence g
  let L := Atlas.tangentEquiv M x
  let b := e.map L
  have hb : P202.RicciData.IsOrthonormalBasis h x b := by
    intro i j
    change P202.MetricData.pairing h x (Atlas.tangentEquiv M x (e i)) (Atlas.tangentEquiv M x (e j)) = _
    rw [hm]
    change gram g x e i j = _
    rw [he,Matrix.one_apply]
  let C : LinearMap.BilinForm ℝ (Tangent M x) := {
    toFun := fun u => (hr u).mk' _
    map_add' := fun u v => LinearMap.ext fun w => (hl w).map_add u v
    map_smul' := fun t v => LinearMap.ext fun w => (hl w).map_smul t v }
  let D := C.compl₁₂ L.symm.toLinearMap L.symm.toLinearMap
  have k := metricTrace_orthonormal h x b hb D
  rw [Transport.metricTrace_eq hm] at k
  simp only [D, b, L, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Module.Basis.map_apply] at k
  exact k

lemma once_frame {e : Frame M x} (he : orthonormal g x e) (F H : Form M r 2)
    (v w : Tangent M x) :
    oncePair g G F H x v w = ∑ i, G.inner (F x ![v,e i]) (H x ![w,e i]) := by
  apply trace_frame g he
  · intro z
    constructor
    · intro a b
      simp only [← rightMap_apply, map_add, LinearMap.add_apply]
    · intro t a
      simp only [← rightMap_apply, map_smul, LinearMap.smul_apply]
  · intro z
    constructor
    · intro a b
      simp only [← rightMap_apply, map_add]
    · intro t a
      simp only [← rightMap_apply, map_smul]

lemma formPair_frame {e : Frame M x} (he : orthonormal g x e)
    (hf : SmoothOnForm U F) (hh : SmoothOnForm U H) (hx : x ∈ U) :
    formPair g (fun a b => G.inner a b) F H x =
      (∑ i, ∑ j, G.inner (F x ![e i,e j]) (H x ![e i,e j])) / 2 := by
  rw [formPair_eq]
  change traceMetric g x (oncePair g G F H x) / 2 = _
  have k := once_regular g G hf hh
  rw [trace_frame g he _ (k.left x hx) (k.right x hx)]
  simp_rw [once_frame g G he]

lemma formPair_nonneg (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hx : x ∈ U) : 0 ≤ formPair g (fun a b => G.inner a b) F F x := by
  obtain ⟨e,he⟩ := frame_exists g x
  rw [formPair_frame g G he h.1 h.1 hx]
  apply div_nonneg _ (by norm_num)
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  by_cases k : F x ![e i,e j] = 0
  · simp [k]
  exact (G.positive _ (curvature_mem G o s ha h hx _ _) k).le

lemma halfSquare_smooth (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F) :
    ScalarOn M U (halfSquare (size g F G)) := by
  apply ((pairing_smooth g G o h.1 h.1).mul (contMDiffOn_const (c := (2 : ℝ)⁻¹))).congr
  intro y hy
  simp only [halfSquare,size, Real.sq_sqrt (formPair_nonneg g G o s ha h hy), div_eq_mul_inv,Pi.mul_apply]

lemma rm2_add (a b c u v : Tangent M x) :
    rm g x a (u+v) b c = rm g x a u b c + rm g x a v b c := by
  rw [firstSkew M g x a (u+v), firstSkew M g x a u, firstSkew M g x a v, rm_add]
  ring
lemma rm2_smul (a b c u : Tangent M x) (t : ℝ) :
    rm g x a (t • u) b c = t * rm g x a u b c := by
  rw [firstSkew M g x a (t • u), firstSkew M g x a u, rm_smul]
  ring
lemma rm3_add (a b c u v : Tangent M x) :
    rm g x a b (u+v) c = rm g x a b u c + rm g x a b v c := by
  rw [(curvatureIdentities M g x a b (u+v) c).2.1, (curvatureIdentities M g x a b u c).2.1,
    (curvatureIdentities M g x a b v c).2.1,rm_add]
lemma rm3_smul (a b c u : Tangent M x) (t : ℝ) :
    rm g x a b (t • u) c = t * rm g x a b u c := by
  rw [(curvatureIdentities M g x a b (t • u) c).2.1, (curvatureIdentities M g x a b u c).2.1,rm_smul]
lemma rm4_add (a b c u v : Tangent M x) :
    rm g x a b c (u+v) = rm g x a b c u + rm g x a b c v := map_add _ _ _
lemma rm4_smul (a b c u : Tangent M x) (t : ℝ) :
    rm g x a b c (t • u) = t * rm g x a b c u := map_smul (g.g x _) t u

lemma tr_add (B C : Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun v w => B v w + C v w) = traceMetric g x B + traceMetric g x C := by
  simp only [traceMetric, mul_add, Finset.sum_add_distrib]
lemma tr_scale (t : ℝ) (B : Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun v w => t * B v w) = t * traceMetric g x B := by
  simp only [traceMetric, Finset.mul_sum, mul_left_comm]

def rmPair3 (A B C D E F : TangentField M) : RealBilin M :=
  fun y u v => rm g y (A y) (C y) (E y) u * rm g y (B y) (D y) (F y) v
lemma rmRegular3 {A B C D E F : TangentField M} (hA : VectorFieldOn M U A) (hB : VectorFieldOn M U B) (hC : VectorFieldOn M U C) (hD : VectorFieldOn M U D) (hE : VectorFieldOn M U E) (hF : VectorFieldOn M U F) :
    Regular U (rmPair3 g A B C D E F ) := by
  constructor
  · intro y _ z
    constructor
    · intro u v
      simp only [rmPair3, rm4_add,  add_mul]
    · intro t u
      simp only [rmPair3, rm4_smul, smul_eq_mul, mul_assoc t]
  · intro y _ z
    constructor
    · intro u v
      simp only [rmPair3, rm4_add, mul_add]
    · intro t u
      simp only [rmPair3, rm4_smul, smul_eq_mul, mul_left_comm _ t]
  · intro V hv sub X Y hX hY
    have p := slice_smooth g (hC.mono sub) (hE.mono sub) V hv Set.Subset.rfl A X (hA.mono sub) hX
    have q := slice_smooth g (hD.mono sub) (hF.mono sub) V hv Set.Subset.rfl B Y (hB.mono sub) hY
    exact p.mul q
def rmPair2 (A B C D : TangentField M) : RealBilin M :=
  fun y e f => traceMetric g y fun u v => rm g y (A y) (C y) e u * rm g y (B y) (D y) f v
lemma rmRegular2 {A B C D : TangentField M} (hA : VectorFieldOn M U A) (hB : VectorFieldOn M U B) (hC : VectorFieldOn M U C) (hD : VectorFieldOn M U D) :
    Regular U (rmPair2 g A B C D ) := by
  constructor
  · intro y _ z
    constructor
    · intro u v
      simp only [rmPair2, rm3_add,  add_mul, tr_add]
    · intro t u
      simp only [rmPair2, rm3_smul, smul_eq_mul, mul_assoc t, tr_scale]
  · intro y _ z
    constructor
    · intro u v
      simp only [rmPair2, rm3_add, mul_add,  tr_add]
    · intro t u
      simp only [rmPair2, rm3_smul, smul_eq_mul, mul_left_comm _ t, tr_scale]
  · intro V hv sub X Y hX hY
    exact trace_smooth g hv (rmRegular3 g (hA.mono sub) (hB.mono sub) (hC.mono sub) (hD.mono sub) hX hY)
def rmPair1 (A B : TangentField M) : RealBilin M :=
  fun y c d => traceMetric g y fun e f => traceMetric g y fun u v => rm g y (A y) c e u * rm g y (B y) d f v
lemma rmRegular1 {A B : TangentField M} (hA : VectorFieldOn M U A) (hB : VectorFieldOn M U B) :
    Regular U (rmPair1 g A B ) := by
  constructor
  · intro y _ z
    constructor
    · intro u v
      simp only [rmPair1, rm2_add,  add_mul, tr_add]
    · intro t u
      simp only [rmPair1, rm2_smul, smul_eq_mul, mul_assoc t, tr_scale]
  · intro y _ z
    constructor
    · intro u v
      simp only [rmPair1, rm2_add, mul_add,  tr_add]
    · intro t u
      simp only [rmPair1, rm2_smul, smul_eq_mul, mul_left_comm _ t, tr_scale]
  · intro V hv sub X Y hX hY
    exact trace_smooth g hv (rmRegular2 g (hA.mono sub) (hB.mono sub) hX hY)
def rmPair0  : RealBilin M :=
  fun y a b => traceMetric g y fun c d => traceMetric g y fun e f => traceMetric g y fun u v => rm g y a c e u * rm g y b d f v
lemma rmRegular0  :
    Regular U (rmPair0 g ) := by
  constructor
  · intro y _ z
    constructor
    · intro u v
      simp only [rmPair0, rm_add,  add_mul, tr_add]
    · intro t u
      simp only [rmPair0, rm_smul, smul_eq_mul, mul_assoc t, tr_scale]
  · intro y _ z
    constructor
    · intro u v
      simp only [rmPair0, rm_add, mul_add,  tr_add]
    · intro t u
      simp only [rmPair0, rm_smul, smul_eq_mul, mul_left_comm _ t, tr_scale]
  · intro V hv sub X Y hX hY
    exact trace_smooth g hv (rmRegular1 g hX hY)

lemma rmNorm_continuous (o : IsOpen U) : ContinuousOn (rmNorm g) U :=
  (trace_smooth g o (rmRegular0 g)).continuousOn.sqrt

/-- Apply scalar regularization to the Bochner and Cauchy–Schwarz estimates on F. -/
lemma scalar_of_bochner (o : IsOpen U) (hb : Disjoint U (M.model.boundary M))
    (s : SmoothOnForm U A) (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ y ∈ U, twoNorm g G y (rough g A F y) ≤
      C * (rmNorm g y * size g F G y + size g F G y ^ 2))
    (he : ∀ y ∈ U, ∃ n : ℝ, 0 ≤ n ∧
      n - laplacian g (halfSquare (size g F G)) y ≤
        twoNorm g G y (rough g A F y) * size g F G y ∧
      gradSq g (halfSquare (size g F G)) y ≤ size g F G y ^ 2 * n) :
    let f := size g F G
    let b := fun y => C * (rmNorm g y + f y) * f y
    (∀ δ : ℝ, 0 < δ → ∀ y ∈ U, -laplacian g (regularize f δ) y ≤ b y) ∧
    weak g U f b := by
  intro f b
  have hf : ∀ y, 0 ≤ f y := fun _ => Real.sqrt_nonneg _
  have hc : ContinuousOn f U := size_continuous g G o h.1
  apply kato g o hb hf (halfSquare_smooth g G o s ha h)
    ((continuousOn_const.mul ((rmNorm_continuous g o).add hc)).mul hc)
  · intro y _
    exact mul_nonneg (mul_nonneg hC (add_nonneg (Real.sqrt_nonneg _) (hf y))) (hf y)
  intro y hy
  obtain ⟨n,hn,hp,hk⟩ := he y hy
  refine ⟨n,hn,hp.trans (mul_le_mul_of_nonneg_right ?_ (hf y)),hk⟩
  apply (hr y hy).trans
  simp only [Pi.mul_apply, Pi.add_apply, f]
  exact le_of_eq (by ring)

lemma rmNorm_frame {e : Frame M x} (he : orthonormal g x e) :
    rmNorm g x = Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l, rm g x (e i) (e j) (e k) (e l) ^ 2) := by
  let V := (extChartAt M.model x).source
  have hx : x ∈ V := mem_extChartAt_source x
  have h (i) : VectorFieldOn M V (extend x (e i)) := extend_smooth x _
  have tr (B : RealBilin M) (k : Regular V B) :
      traceMetric g x (B x) = ∑ i, B x (e i) (e i) :=
    trace_frame g he _ (k.left x hx) (k.right x hx)
  apply congrArg Real.sqrt
  refine (tr _ (rmRegular0 g)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := tr _ (rmRegular1 g (h i) (h i))
  unfold rmPair1 at a
  simp only [ext_self] at a
  refine a.trans (Finset.sum_congr rfl fun j _ => ?_)
  have b := tr _ (rmRegular2 g (h i) (h i) (h j) (h j))
  unfold rmPair2 at b
  simp only [ext_self] at b
  refine b.trans (Finset.sum_congr rfl fun k _ => ?_)
  have c := tr _ (rmRegular3 g (h i) (h i) (h j) (h j) (h k) (h k))
  unfold rmPair3 at c
  simpa only [ext_self, sq] using c

lemma component_le_sum {ι : Type} [Fintype ι] {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) (i : ι) :
    f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

lemma rm_component {e : Frame M x} (he : orthonormal g x e) (i j k l : Fin M.dim) :
    |rm g x (e i) (e j) (e k) (e l)| ≤ rmNorm g x := by
  rw [rmNorm_frame g he, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (component_le_sum (fun _ => by positivity) i)
  refine le_trans ?_ (component_le_sum (fun _ => by positivity) j)
  refine le_trans ?_ (component_le_sum (fun _ => by positivity) k)
  exact component_le_sum (fun m => sq_nonneg (rm g x (e i) (e j) (e k) (e m))) l

lemma curvature_component {e : Frame M x} (he : orthonormal g x e)
    (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hx : x ∈ U) (i j : Fin M.dim) :
    G.inner (F x ![e i,e j]) (F x ![e i,e j]) ≤ 2 * size g F G x ^ 2 := by
  have pos (a b : Fin M.dim) : 0 ≤ G.inner (F x ![e a,e b]) (F x ![e a,e b]) := by
    by_cases k : F x ![e a,e b] = 0
    · simp [k]
    exact (G.positive _ (curvature_mem G o s ha h hx _ _) k).le
  rw [size, Real.sq_sqrt (formPair_nonneg g G o s ha h hx), formPair_frame g G he h.1 h.1 hx,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (component_le_sum (pos i) j).trans
    (component_le_sum (fun a => Finset.sum_nonneg fun b _ => pos a b) i)

end IndexGeometry.GEO12.YM.CurvatureEstimate

section
open scoped Matrix Manifold Topology ContDiff
namespace IndexGeometry.GEO12.YM.CurvatureEstimate
open Gauge Geometry Filter C601 TensorCalculus Transport.Native
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}
  {A : Form M r 1} {F H : Form M r 2} (g : RiemannianMetric M) (G : StructureGroup r)

def len (a : Mat r) := Real.sqrt (G.inner a a)

@[instance_reducible] def lieCore : InnerProductSpace.Core ℝ G.lie where
  inner a b := G.inner a.val b.val
  conj_inner_symm a b := G.symm b b.property a a.property
  re_inner_nonneg a := by
    change 0 ≤ G.inner a.val a.val
    by_cases ha : a.val = 0
    · simp [ha]
    exact (G.positive _ a.property ha).le
  add_left a b c := by change G.inner (a.val+b.val) c.val = _; rw [map_add]; rfl
  smul_left a b c := by change G.inner (c • a.val) b.val = _; rw [map_smul]; rfl
  definite a ha := Subtype.ext (by
    by_contra hn
    exact (G.positive _ a.property hn).ne' ha)

lemma finite_bilinear_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : E, ‖B a b‖ ≤ K * ‖a‖ * ‖b‖ := by
  let D : E →ₗ[ℝ] E →L[ℝ] E := {
    toFun a := (B a).toContinuousLinearMap
    map_add' := by intro a b; ext c; simp
    map_smul' := by intro t a; ext c; simp }
  exact ⟨‖D.toContinuousLinearMap‖, norm_nonneg D.toContinuousLinearMap, D.toContinuousLinearMap.le_opNorm₂⟩

/-- The operator norm of the bracket for the specified invariant inner product is independent of the base metric. -/
lemma bracket_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ G.lie, ∀ b ∈ G.lie,
    len G (a*b-b*a) ≤ K * len G a * len G b := by
  let := lieCore G
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := G.lie)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ G.lie)
  let B (a : G.lie) : G.lie →ₗ[ℝ] G.lie := {
    toFun b := ⟨a.val*b.val-b.val*a.val,bracket_mem G a.property b.property⟩
    map_add' := by
      intro b c
      apply Subtype.ext
      simp only [Submodule.coe_add, add_mul,mul_add]
      abel
    map_smul' := by
      intro t b
      apply Subtype.ext
      simp only [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_sub, RingHom.id_apply] }
  let D : G.lie →ₗ[ℝ] G.lie →ₗ[ℝ] G.lie := {
    toFun := B
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      change (a.val+b.val)*c.val-c.val*(a.val+b.val) =
        a.val*c.val-c.val*a.val + (b.val*c.val-c.val*b.val)
      rw [add_mul,mul_add]
      abel
    map_smul' := by
      intro t a
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      change (t • a.val)*c.val-c.val*(t • a.val) = t • (a.val*c.val-c.val*a.val)
      rw [smul_mul_assoc,mul_smul_comm,smul_sub] }
  obtain ⟨K,hK,h⟩ := finite_bilinear_bound D
  exact ⟨K,hK,fun a ha b hb => h ⟨a,ha⟩ ⟨b,hb⟩⟩

structure Controlled (a : Mat r) (t : ℝ) : Prop where
  mem : a ∈ G.lie
  le : len G a ≤ t

variable {G} {a b : Mat r} {s t : ℝ}

lemma Controlled.sub (ha : Controlled G a s) (hb : Controlled G b t) :
    Controlled G (a-b) (s+t) := by
  let := lieCore G
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := G.lie)
  exact ⟨G.lie.sub_mem ha.mem hb.mem,
    (norm_sub_le (⟨a,ha.mem⟩ : G.lie) ⟨b,hb.mem⟩).trans (add_le_add ha.le hb.le)⟩

lemma Controlled.smul (ha : Controlled G a s) {c u : ℝ} (hc : |c| ≤ u) :
    Controlled G (c • a) (u*s) := by
  let := lieCore G
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := G.lie)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ G.lie)
  refine ⟨G.lie.smul_mem _ ha.mem, ?_⟩
  change ‖c • (⟨a,ha.mem⟩ : G.lie)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hc ha.le (norm_nonneg _) ((abs_nonneg _).trans hc)

lemma control_sum {ι : Type} [Fintype ι] {f : ι → Mat r}
    (h : ∀ i, Controlled G (f i) t) :
    Controlled G (∑ i, f i) (Fintype.card ι * t) := by
  let := lieCore G
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := G.lie)
  let k (i : ι) : G.lie := ⟨f i,(h i).mem⟩
  refine ⟨G.lie.sum_mem (fun i _ => (h i).mem), ?_⟩
  have e : len G (∑ i, f i) = ‖∑ i, k i‖ := by
    change _ = len G (∑ i, k i).val
    rw [Submodule.coe_sum]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => show ‖k i‖ ≤ t from (h i).le))

end IndexGeometry.GEO12.YM.CurvatureEstimate

end

section
open scoped Matrix Manifold Topology ContDiff Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.YM.CurvatureEstimate
open Gauge Geometry Filter C601 TensorCalculus Transport.Native
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}
  {A : Form M r 1} {F H : Form M r 2} (g : RiemannianMetric M) (G : StructureGroup r)

abbrev Arr (x : M) (r : ℕ) := Tangent M x → Tangent M x → Mat r
def arr (F : Form M r 2) (x : M) : Arr x r := fun a b => F x ![a,b]

structure Bi (B : Arr x r) : Prop where
  la : ∀ a b c, B (a+b) c = B a c + B b c
  ls : ∀ (t : ℝ) a b, B (t • a) b = t • B a b
  ra : ∀ a b c, B a (b+c) = B a b + B a c
  rs : ∀ (t : ℝ) a b, B a (t • b) = t • B a b
  mem : ∀ a b, B a b ∈ G.lie

lemma arr_bi (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hx : x ∈ U) : Bi G (arr F x) := by
  refine ⟨firstMap_add F, firstMap_smul F, ?_, ?_, curvature_mem G o s ha h hx⟩
  · intro a b c
    simp only [arr, ← rightMap_apply, map_add]
  · intro t a b
    simp only [arr, ← rightMap_apply, map_smul]

lemma first_flip (A : Form M r 1) (F : Form M r 2) (u v w : Tangent M x) :
    first g A F x u v w = -first g A F x u w v := by
  have k := dir_flip (F := F) (x := x) (extend x u) (extend x v) (extend x w)
  simp only [dir,ext_self] at k
  unfold C601.pair at k
  dsimp only [first]
  rw [k,flip2 F w v,flip2 F w (leviCivita g (extend x v) x u),
    flip2 F (leviCivita g (extend x w) x u) v, mul_neg,neg_mul]
  abel

lemma first_bi (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hx : x ∈ U) (u : Tangent M x) : Bi G (first g A F x u) := by
  have k := slot_linear g o h.1 hx A u
  refine ⟨fun a b c => (k c).map_add a b,fun t a b => (k b).map_smul t a,?_,?_,
    first_mem g G o s ha h hx u⟩
  · intro a b c
    rw [first_flip g A F u a (b+c), (k a).map_add, neg_add, first_flip g A F u a b,
      first_flip g A F u a c]
  · intro t a b
    rw [first_flip g A F u a (t • b), (k a).map_smul, first_flip g A F u a b, smul_neg]

variable {G} {B C : Arr x r}

lemma pair_frame {e : Frame M x} (he : orthonormal g x e)
    (h : Bi G B) (k : Bi G C) :
    pairTwo g G x B C = (∑ i, ∑ j, G.inner (B (e i) (e j)) (C (e i) (e j))) / 2 := by
  unfold pairTwo
  congr 1
  refine (trace_frame g he _ ?_ ?_).trans ?_
  · intro z
    constructor
    · intro a b
      simp only [h.la,map_add,LinearMap.add_apply,tr_add]
    · intro t a
      simp only [h.ls,map_smul,LinearMap.smul_apply,smul_eq_mul,tr_scale]
  · intro z
    constructor
    · intro a b
      simp only [k.la,map_add,tr_add]
    · intro t a
      simp only [k.ls,map_smul,smul_eq_mul,tr_scale]
  · apply Finset.sum_congr rfl
    intro i _
    apply trace_frame g he
    · intro z
      constructor
      · intro a b
        simp only [h.ra,map_add,LinearMap.add_apply]
      · intro t a
        simp only [h.rs,map_smul,LinearMap.smul_apply]
    · intro z
      constructor
      · intro a b
        simp only [k.ra,map_add]
      · intro t a
        simp only [k.rs,map_smul]

lemma inner_pos {a : Mat r} (ha : a ∈ G.lie) : 0 ≤ G.inner a a := by
  by_cases h : a = 0
  · simp [h]
  exact (G.positive a ha h).le

lemma pair_pos (h : Bi G B) : 0 ≤ pairTwo g G x B B := by
  obtain ⟨e,he⟩ := frame_exists g x
  rw [pair_frame g he h h]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    inner_pos (h.mem _ _)) (by norm_num)

lemma pair_symm (h : Bi G B) (k : Bi G C) :
    pairTwo g G x B C = pairTwo g G x C B := by
  obtain ⟨e,he⟩ := frame_exists g x
  rw [pair_frame g he h k, pair_frame g he k h]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    G.symm _ (h.mem _ _) _ (k.mem _ _)

/-- Cauchy–Schwarz for the exterior metric follows from positivity of the quadratic form on each frame component. -/
lemma pair_cs (h : Bi G B) (k : Bi G C) :
    pairTwo g G x B C ^ 2 ≤ pairTwo g G x B B * pairTwo g G x C C := by
  obtain ⟨e,he⟩ := frame_exists g x
  have p (t : ℝ) : 0 ≤ pairTwo g G x B B * (t*t) +
      (2 * pairTwo g G x B C) * t + pairTwo g G x C C := by
    rw [pair_frame g he h h, pair_frame g he h k, pair_frame g he k k]
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have a := h.mem (e i) (e j)
    have b := k.mem (e i) (e j)
    have z := inner_pos (G.lie.add_mem (G.lie.smul_mem t a) b)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      G.symm _ b _ a] at z
    linarith only [z]
  have q := discrim_le_zero p
  unfold discrim at q
  linarith only [q]

end IndexGeometry.GEO12.YM.CurvatureEstimate

end

section
open scoped Matrix Manifold Topology ContDiff Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.YM.CurvatureEstimate
open Gauge Geometry Filter C601 TensorCalculus Transport.Native
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}
  {A : Form M r 1} {F H : Form M r 2} (g : RiemannianMetric M) (G : StructureGroup r)

structure SmoothBi (U : Set M) (B : MatBilin M r) : Prop where
  bi : ∀ y ∈ U, Bi G (B y)
  smooth : ∀ V : Set M, IsOpen V → V ⊆ U → ∀ Y Z : TangentField M, VectorFieldOn M V Y →
      VectorFieldOn M V Z → ∀ z ∈ V, S z (fun y => B y (Y y) (Z y))

lemma smooth_arr (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F) :
    SmoothBi G U (arr F) :=
  ⟨fun _ hy => arr_bi G o s ha h hy, fun _ hv sub _ _ hy hz _ hk =>
    pair_smooth hv (F := F) (fun D hd hs => h.1 D hd (hs.trans sub)) hk hy hz⟩

lemma smooth_first (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    {Y : TangentField M} (hy : VectorFieldOn M U Y) :
    SmoothBi G U (fun y => first g A F y (Y y)) :=
  ⟨fun _ hk => first_bi g G o s ha h hk _, fun _ hv sub _ _ hX hZ _ hk =>
    first_smooth g (F := F) (A := A) hv (fun D hd hs => s D hd (hs.trans sub))
      (fun D hd hs => h.1 D hd (hs.trans sub)) hk (hy.mono sub) hX hZ⟩

def innerSlots (B C : MatBilin M r) (Y Z : TangentField M) : RealBilin M :=
  fun y a b => G.inner (B y (Y y) a) (C y (Z y) b)

def outerSlots (B C : MatBilin M r) : RealBilin M :=
  fun y a b => traceMetric g y fun u v => G.inner (B y a u) (C y b v)

variable {G} {B C : MatBilin M r}

lemma inner_reg (h : SmoothBi G U B) (k : SmoothBi G U C)
    {V : Set M} (sub : V ⊆ U) {Y Z : TangentField M} (hy : VectorFieldOn M V Y)
    (hz : VectorFieldOn M V Z) : Regular V (innerSlots G B C Y Z) := by
  constructor
  · intro y m z
    constructor
    · intro a b
      simp only [innerSlots,(h.bi y (sub m)).ra,map_add,LinearMap.add_apply]
    · intro t a
      simp only [innerSlots,(h.bi y (sub m)).rs,map_smul,LinearMap.smul_apply]
  · intro y m z
    constructor
    · intro a b
      simp only [innerSlots,(k.bi y (sub m)).ra,map_add]
    · intro t a
      simp only [innerSlots,(k.bi y (sub m)).rs,map_smul]
  · intro W hw hs X T hX hT y m
    exact (inner_smooth G (h.smooth W hw (hs.trans sub) _ _ (hy.mono hs) hX y m)
      (k.smooth W hw (hs.trans sub) _ _ (hz.mono hs) hT y m)).contMDiffWithinAt

lemma outer_reg (h : SmoothBi G U B) (k : SmoothBi G U C) :
    Regular U (outerSlots g G B C) := by
  constructor
  · intro y m z
    constructor
    · intro a b
      simp only [outerSlots,(h.bi y m).la,map_add,LinearMap.add_apply,tr_add]
    · intro t a
      simp only [outerSlots,(h.bi y m).ls,map_smul,LinearMap.smul_apply,smul_eq_mul,tr_scale]
  · intro y m z
    constructor
    · intro a b
      simp only [outerSlots,(k.bi y m).la,map_add,tr_add]
    · intro t a
      simp only [outerSlots,(k.bi y m).ls,map_smul,smul_eq_mul,tr_scale]
  · intro V hv sub Y Z hY hZ
    exact trace_smooth g hv (inner_reg h k sub hY hZ)

def covSlots (A : Form M r 1) (B : MatBilin M r) (x : M) (p : Tangent M x) : Arr x r :=
  fun u v => adjD A (extend x p) (fun y => B y (extend x u y) (extend x v y)) x -
    B x (leviCivita g (extend x u) x p) v - B x u (leviCivita g (extend x v) x p)

lemma cov_arr (p : Tangent M x) : covSlots g A (arr F) x p = first g A F x p := by
  funext u v
  simp only [covSlots,adjD,dir,ev,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,ext_self,arr,first]

lemma cov_first (p q : Tangent M x) :
    covSlots g A (fun y => first g A F y (extend x q y)) x p =
      second g A F x p q + first g A F x (leviCivita g (extend x q) x p) := by
  funext u v
  simp only [covSlots,adjD,dir,ev,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,ext_self,second]
  abel

def pairing {G : StructureGroup r} (B C : MatBilin M r) (x : M) := pairTwo g G x (B x) (C x)

/-- Differentiating both traces cancels the connection terms on both pairs of contracted slots. -/
lemma pairing_d (o : IsOpen U) (h : SmoothBi G U B) (k : SmoothBi G U C)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (hx : x ∈ U) (p : Tangent M x) :
    d (pairing g (G := G) B C) x p =
      pairTwo g G x (covSlots g A B x p) (C x) +
      pairTwo g G x (B x) (covSlots g A C x p) := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  have e (v) : VectorFieldOn M V (extend x v) :=
    (extend_smooth x v).mono Set.inter_subset_right
  let R := outerSlots g G B C
  let f := fun y => traceMetric g y (R y)
  have hf : DiffScalar x f :=
    diff_scalar_on o hx (trace_smooth g o (outer_reg g h k))
  have m (u v a b : Tangent M x) :
      d (fun y => G.inner (B y (extend x u y) (extend x a y))
        (C y (extend x v y) (extend x b y))) x p =
      G.inner (adjD A (extend x p) (fun y => B y (extend x u y) (extend x a y)) x) (C x v b) +
      G.inner (B x u a) (adjD A (extend x p) (fun y => C y (extend x v y) (extend x b y)) x) := by
    have l := adjD_metric G (X := extend x p) (A := A)
      (h.smooth V hv Set.inter_subset_left _ _ (e u) (e a) x hm)
      (k.smooth V hv Set.inter_subset_left _ _ (e v) (e b) x hm)
      ((h.bi x hx).mem _ _) ((k.bi x hx).mem _ _) (ha x hx _)
    simpa only [ext_self] using l
  have q (u v : Tangent M x) :
      d (fun y => R y (extend x u y) (extend x v y)) x p -
        R x (leviCivita g (extend x u) x p) v - R x u (leviCivita g (extend x v) x p) =
      traceMetric g x (fun a b => G.inner (covSlots g A B x p u a) (C x v b)) +
      traceMetric g x (fun a b => G.inner (B x u a) (covSlots g A C x p v b)) := by
    have l := trace_d g hv (inner_reg h k Set.inter_subset_left (e u) (e v)) hm p
    unfold innerSlots at l
    simp only [ext_self,m] at l
    unfold R outerSlots
    rw [l, ← trace_sub, ← trace_sub, ← tr_add]
    congr 1
    funext a b
    simp only [covSlots,map_sub,LinearMap.sub_apply]
    ring
  have t : pairing g (G := G) B C = fun y => f y * (2 : ℝ)⁻¹ := by
    funext y
    exact div_eq_mul_inv _ _
  have z : d (fun _ : M => (2 : ℝ)⁻¹) x p = 0 := by
    simp only [d,mfderiv_const]
    rfl
  rw [t,d_mul hf (show DiffScalar x (fun _ => (2 : ℝ)⁻¹) from mdifferentiableAt_const),z]
  unfold f
  rw [trace_d g o (show Regular U R from outer_reg g h k) hx]
  simp only [q,tr_add,pairTwo]
  ring

end IndexGeometry.GEO12.YM.CurvatureEstimate

end

section
open scoped Matrix Manifold Topology ContDiff Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.YM.CurvatureEstimate
open Gauge Geometry Filter C601 TensorCalculus Transport.Native
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}
  {A : Form M r 1} {F H : Form M r 2} (g : RiemannianMetric M) (G : StructureGroup r)

def pairingL (x : M) (C : Arr x r) : Arr x r →ₗ[ℝ] ℝ where
  toFun B := pairTwo g G x B C
  map_add' B D := by
    simp only [pairTwo,Pi.add_apply,map_add,LinearMap.add_apply,tr_add,add_div]
  map_smul' t B := by
    simp only [pairTwo,Pi.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,tr_scale,
      RingHom.id_apply,mul_div_assoc]

def pairingR (x : M) (B : Arr x r) : Arr x r →ₗ[ℝ] ℝ where
  toFun C := pairTwo g G x B C
  map_add' C D := by
    simp only [pairTwo,Pi.add_apply,map_add,tr_add,add_div]
  map_smul' t C := by
    simp only [pairTwo,Pi.smul_apply,map_smul,smul_eq_mul,tr_scale,RingHom.id_apply,mul_div_assoc]

def derivL (A : Form M r 1) (F : Form M r 2) (x : M) : Tangent M x →ₗ[ℝ] Arr x r where
  toFun u := first g A F x u
  map_add' a b := funext fun v => funext fun w => (direction_linear g A F v w).map_add a b
  map_smul' t a := funext fun v => funext fun w => (direction_linear g A F v w).map_smul t a

lemma energy_d (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hx : x ∈ U) (p : Tangent M x) :
    d (halfSquare (size g F G)) x p = pairTwo g G x (first g A F x p) (arr F x) := by
  let E := halfSquare (size g F G)
  have e : (fun y => E y + E y) =ᶠ[𝓝 x] pairing g (G := G) (arr F) (arr F) := by
    filter_upwards [o.mem_nhds hx] with y hy
    simp only [E,halfSquare,size,Real.sq_sqrt (formPair_nonneg g G o s ha h hy)]
    rw [formPair_eq]
    unfold pairing arr
    ring
  have dE : DiffScalar x E := diff_scalar_on o hx (halfSquare_smooth g G o s ha h)
  have k := smooth_arr G o s ha h
  have t := d_congr e p
  rw [d_add dE dE, pairing_d g o k k ha hx, cov_arr, pair_symm g (k.bi x hx)
    (first_bi g G o s ha h hx p)] at t
  change d E x p = _
  linarith only [t]

lemma energy_hess (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hx : x ∈ U) (p q : Tangent M x) :
    g.g x (leviCivita g (Geometry.gradient g (halfSquare (size g F G))) x p) q =
      pairTwo g G x (second g A F x p q) (arr F x) +
      pairTwo g G x (first g A F x q) (first g A F x p) := by
  let E := halfSquare (size g F G)
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  have e (v) : VectorFieldOn M V (extend x v) :=
    (extend_smooth x v).mono Set.inter_subset_right
  have sv : SmoothOnForm V A := fun W hw hs => s W hw (hs.trans Set.inter_subset_left)
  have av : ∀ y ∈ V, ∀ v, part A y v ∈ G.lie := fun _ hy => ha _ hy.1
  have fv : Curvature V A F := ⟨fun W hw hs => h.1 W hw (hs.trans Set.inter_subset_left),
    fun y hy => h.2 y hy.1⟩
  let B := fun y => first g A F y (extend x q y)
  have k : SmoothBi G V B := smooth_first g G hv sv av fv (e q)
  have c := compatible M g V hv _ _ _ (e p)
    ((gradient_smooth g o (halfSquare_smooth g G o s ha h)).mono Set.inter_subset_left)
    (e q) x hm
  have dual (y : M) (v : Tangent M y) :
      g.g y (Geometry.gradient g E y) v = d E y v := by
    rw [g.symm]
    exact metricDual M g y (mfderiv M.model 𝓘(ℝ,ℝ) E y).toLinearMap v
  have l : (fun y => g.g y (Geometry.gradient g E y) (extend x q y)) =ᶠ[𝓝 x]
      pairing g (G := G) B (arr F) := by
    filter_upwards [o.mem_nhds hx] with y hy
    rw [dual]
    exact energy_d g G o s ha h hy _
  have t := d_congr l p
  rw [pairing_d g hv k (smooth_arr G hv sv av fv) av hm] at t
  unfold B at t
  rw [cov_first,cov_arr,ext_self, show pairTwo g G x
      (second g A F x p q + first g A F x (leviCivita g (extend x q) x p)) (arr F x) = _
    from map_add (pairingL g G x (arr F x)) _ _] at t
  simp only [pairingL,LinearMap.coe_mk,AddHom.coe_mk] at t
  simp only [nabla,ext_self] at c
  unfold E at t dual
  rw [dual, energy_d g G o s ha h hx] at c
  linarith only [c,t]

lemma trace_second (A : Form M r 1) (F : Form M r 2) (x : M) :
    traceMetric g x (fun p q => pairTwo g G x (second g A F x p q) (arr F x)) =
      -pairTwo g G x (rough g A F x) (arr F x) := by
  let B : Arr x r := ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
    second g A F x (basis x i) (basis x j)
  have e : rough g A F x = -B := by
    funext a b
    simp only [rough,B,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply]
  rw [e]
  change _ = -pairingL g G x (arr F x) (-B)
  simp only [map_neg,neg_neg,B,map_sum,map_smul,smul_eq_mul]
  rfl

/-- Bochner identity for the half squared curvature norm, with the nonnegative rough Laplacian convention. -/
lemma energy_lap {e : Frame M x} (he : orthonormal g x e)
    (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie) (h : Curvature U A F)
    (hx : x ∈ U) :
    laplacian g (halfSquare (size g F G)) x =
      -pairTwo g G x (rough g A F x) (arr F x) +
      ∑ i, pairTwo g G x (first g A F x (e i)) (first g A F x (e i)) := by
  unfold laplacian divergence
  simp only [energy_hess g G o s ha h hx,tr_add,trace_second]
  congr 1
  apply trace_frame g he
  · intro z
    exact ((pairingR g G x (first g A F x z)).comp (derivL g A F x)).isLinear
  · intro z
    exact ((pairingL g G x (first g A F x z)).comp (derivL g A F x)).isLinear

end IndexGeometry.GEO12.YM.CurvatureEstimate

end

section
open scoped Matrix Manifold Topology ContDiff Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.YM.CurvatureEstimate
open Gauge Geometry Filter C601 TensorCalculus Transport.Native
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}
  {A : Form M r 1} {F H : Form M r 2} (g : RiemannianMetric M) (G : StructureGroup r)

lemma expand_frame {e : Frame M x} (he : orthonormal g x e) (v : Tangent M x) :
    v = ∑ i, g.g x v (e i) • e i := by
  have h (i j) : g.g x (e i) (e j) = if i = j then 1 else 0 := by
    change gram g x e i j = _
    rw [he,Matrix.one_apply]
  have hv (j) : g.g x v (e j) = e.repr v j := by
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      h, mul_ite, mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [hv]
  exact (e.sum_repr v).symm

lemma grad_frame {e : Frame M x} (he : orthonormal g x e) (f : M → ℝ) :
    gradSq g f x = ∑ i, d f x (e i) ^ 2 := by
  have q (v : Tangent M x) : g.g x v (Geometry.gradient g f x) = d f x v :=
    metricDual M g x (mfderiv M.model 𝓘(ℝ,ℝ) f x).toLinearMap v
  unfold gradSq
  refine (congrArg (fun v => g.g x v (Geometry.gradient g f x)) (expand_frame g he (Geometry.gradient g f x))).trans ?_
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,q,
    g.symm x (Geometry.gradient g f x),sq]

def actFrame (e : Frame M x) (B : Arr x r) (a b c d : Tangent M x) :=
  B a b * B c d - B c d * B a b -
    (∑ i, rm g x a b c (e i) • B (e i) d) -
    (∑ i, rm g x a b d (e i) • B c (e i))

variable {G} {B : Arr x r}

lemma action_eq {e : Frame M x} (he : orthonormal g x e) (h : Bi G (arr F x))
    (a b c d : Tangent M x) :
    action g F x a b c d = actFrame g e (arr F x) a b c d := by
  let L : Tangent M x →ₗ[ℝ] Mat r := {
    toFun v := arr F x v d
    map_add' := fun u v => h.la u v d
    map_smul' := fun t u => h.ls t u d }
  let R : Tangent M x →ₗ[ℝ] Mat r := {
    toFun v := arr F x c v
    map_add' := h.ra c
    map_smul' := fun t u => h.rs t c u }
  have l := congrArg L (expand_frame g he (curvature g (extend x a) (extend x b) (extend x c) x))
  have k := congrArg R (expand_frame g he (curvature g (extend x a) (extend x b) (extend x d) x))
  simp only [map_sum,map_smul] at l k
  exact congrArg₂ (· - ·) (congrArg (fun z => F x ![a,b] * F x ![c,d] -
    F x ![c,d] * F x ![a,b] - z) l) k

lemma actLin0 (e : Frame M x) (h : Bi G B) (b c d : Tangent M x) :
    IsLinearMap ℝ (fun u => actFrame g e B u b c d) := by
  constructor
  · intro u v
    simp only [actFrame,h.la,rm_add,mul_add,add_mul,add_smul,
      Finset.sum_add_distrib]
    abel
  · intro t u
    simp only [actFrame,h.ls,rm_smul,mul_smul_comm,smul_mul_assoc,
      smul_sub,Finset.smul_sum,smul_smul]

lemma actLin1 (e : Frame M x) (h : Bi G B) (a c d : Tangent M x) :
    IsLinearMap ℝ (fun u => actFrame g e B a u c d) := by
  constructor
  · intro u v
    simp only [actFrame,h.ra,rm2_add,mul_add,add_mul,add_smul,
      Finset.sum_add_distrib]
    abel
  · intro t u
    simp only [actFrame,h.rs,rm2_smul,mul_smul_comm,smul_mul_assoc,
      smul_sub,Finset.smul_sum,smul_smul]

lemma actLin2 (e : Frame M x) (h : Bi G B) (a b d : Tangent M x) :
    IsLinearMap ℝ (fun u => actFrame g e B a b u d) := by
  constructor
  · intro u v
    simp only [actFrame,h.la,rm3_add,mul_add,add_mul,add_smul,smul_add,
      Finset.sum_add_distrib]
    abel
  · intro t u
    simp only [actFrame,h.ls,rm3_smul,mul_smul_comm,smul_mul_assoc,
      smul_sub,Finset.smul_sum,smul_smul,mul_comm _ t]

lemma actLin3 (e : Frame M x) (h : Bi G B) (a b c : Tangent M x) :
    IsLinearMap ℝ (fun u => actFrame g e B a b c u) := by
  constructor
  · intro u v
    simp only [actFrame,h.ra,rm3_add,mul_add,add_mul,add_smul,smul_add,
      Finset.sum_add_distrib]
    abel
  · intro t u
    simp only [actFrame,h.rs,rm3_smul,mul_smul_comm,smul_mul_assoc,
      smul_sub,Finset.smul_sum,smul_smul,mul_comm _ t]

lemma trace_mat {e : Frame M x} (he : orthonormal g x e) (D : Arr x r)
    (hl : ∀ z, IsLinearMap ℝ (fun v => D v z)) (hr : ∀ v, IsLinearMap ℝ (D v)) :
    (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j • D (basis x i) (basis x j)) =
    ∑ i, D (e i) (e i) := by
  have proj (L : Mat r →ₗ[ℝ] ℝ) :
      L (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j • D (basis x i) (basis x j)) =
      L (∑ i, D (e i) (e i)) := by
    simp only [map_sum,map_smul,smul_eq_mul]
    exact trace_frame g he (fun u v => L (D u v))
      (fun z => (L.comp ((hl z).mk' _)).isLinear)
      (fun v => (L.comp ((hr v).mk' _)).isLinear)
  ext i j
  exact Complex.ext (proj (entry i j Complex.reCLM)) (proj (entry i j Complex.imCLM))

lemma rough_frame {e : Frame M x} (he : orthonormal g x e) (o : IsOpen U)
    (s : SmoothOnForm U A) (ym : YangMillsOn U g A) (h : Curvature U A F)
    (hx : x ∈ U) (k : Bi G (arr F x)) (v w : Tangent M x) :
    rough g A F x v w = ∑ i, (actFrame g e (arr F x) (e i) w (e i) v -
       actFrame g e (arr F x) (e i) v (e i) w) := by
  rw [weitzenboeck g o s ym h hx]
  simp_rw [action_eq g he k]
  apply trace_mat g he (fun a b =>
    actFrame g e (arr F x) a w b v - actFrame g e (arr F x) a v b w)
  · intro z
    exact (((actLin0 g e k w z v).mk' _) - ((actLin0 g e k v z w).mk' _)).isLinear
  · intro z
    exact (((actLin2 g e k z w v).mk' _) - ((actLin2 g e k z v w).mk' _)).isLinear

end IndexGeometry.GEO12.YM.CurvatureEstimate

end

section
open scoped Matrix Manifold Topology ContDiff Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.YM.CurvatureEstimate
open Gauge Geometry Filter C601 TensorCalculus Transport.Native
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}
  {A : Form M r 1} {F H : Form M r 2} (g : RiemannianMetric M) (G : StructureGroup r)

variable {G} {B : Arr x r}
lemma act_mem (e : Frame M x) (h : Bi G B) (a b c d : Tangent M x) :
    actFrame g e B a b c d ∈ G.lie :=
  G.lie.sub_mem (G.lie.sub_mem (bracket_mem G (h.mem a b) (h.mem c d))
    (G.lie.sum_mem fun _ _ => G.lie.smul_mem _ (h.mem _ _)))
    (G.lie.sum_mem fun _ _ => G.lie.smul_mem _ (h.mem _ _))

lemma rough_bi (o : IsOpen U) (s : SmoothOnForm U A) (ym : YangMillsOn U g A)
    (h : Curvature U A F) (hx : x ∈ U) (k : Bi G (arr F x)) :
    Bi G (rough g A F x) := by
  obtain ⟨e,he⟩ := frame_exists g x
  have l (a b c d f : Tangent M x) :
      actFrame g e (arr F x) a (b+c) d f =
        actFrame g e (arr F x) a b d f + actFrame g e (arr F x) a c d f :=
    (actLin1 g e k a d f).map_add b c
  have r (a b c d f : Tangent M x) :
      actFrame g e (arr F x) a b c (d+f) =
        actFrame g e (arr F x) a b c d + actFrame g e (arr F x) a b c f :=
    (actLin3 g e k a b c).map_add d f
  have m (a b c d : Tangent M x) (t : ℝ) :
      actFrame g e (arr F x) a (t • b) c d =
        t • actFrame g e (arr F x) a b c d :=
    (actLin1 g e k a c d).map_smul t b
  have n (a b c d : Tangent M x) (t : ℝ) :
      actFrame g e (arr F x) a b c (t • d) =
        t • actFrame g e (arr F x) a b c d :=
    (actLin3 g e k a b c).map_smul t d
  have eq := rough_frame g he o s ym h hx k
  constructor
  · intro a b c
    simp only [eq,l,r,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    abel
  · intro t a b
    simp only [eq,m,n,Finset.smul_sum,smul_sub]
  · intro a b c
    simp only [eq,l,r,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    abel
  · intro t a b
    simp only [eq,m,n,Finset.smul_sum,smul_sub]
  · intro a b
    rw [eq]
    exact G.lie.sum_mem fun _ _ => G.lie.sub_mem (act_mem g e k _ _ _ _) (act_mem g e k _ _ _ _)

lemma norm_control {e : Frame M x} (he : orthonormal g x e)
    (dim : M.dim = 4) (h : Bi G B) {t : ℝ} (ht : 0 ≤ t)
    (k : ∀ i j, Controlled G (B (e i) (e j)) t) :
    twoNorm g G x B ≤ 4 * t := by
  change Real.sqrt (pairTwo g G x B B) ≤ _
  rw [pair_frame g he h h]
  have q (i j) : G.inner (B (e i) (e j)) (B (e i) (e j)) ≤ t^2 := by
    have l := pow_le_pow_left₀ (Real.sqrt_nonneg _) (k i j).le 2
    rwa [Real.sq_sqrt (inner_pos (h.mem _ _))] at l
  have p := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => q i j))
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,dim,nsmul_eq_mul] at p
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  norm_num at p
  nlinarith only [p, sq_nonneg t]

lemma act_bound {e : Frame M x} (he : orthonormal g x e) {K f : ℝ}
    (hk : 0 ≤ K) (hb : ∀ a ∈ G.lie, ∀ b ∈ G.lie, len G (a*b-b*a) ≤ K * len G a * len G b)
    (hf : ∀ i j, Controlled G (B (e i) (e j)) (2*f)) (i j k l : Fin M.dim) :
    Controlled G (actFrame g e B (e i) (e j) (e k) (e l))
      (K * (2*f) * (2*f) + Fintype.card (Fin M.dim) * (rmNorm g x * (2*f)) +
        Fintype.card (Fin M.dim) * (rmNorm g x * (2*f))) := by
  have a := hf i j
  have b := hf k l
  have d : Controlled G (B (e i) (e j)*B (e k) (e l)-B (e k) (e l)*B (e i) (e j))
      (K * (2*f) * (2*f)) := by
    refine ⟨bracket_mem G a.mem b.mem, (hb _ a.mem _ b.mem).trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left a.le hk) b.le (Real.sqrt_nonneg _)
      (mul_nonneg hk ((Real.sqrt_nonneg _).trans a.le))
  exact (d.sub (control_sum fun m => (hf m l).smul (rm_component g he i j k m))).sub
    (control_sum fun m => (hf k m).smul (rm_component g he i j l m))

/-- Four dimensions give eight curvature actions per component. The constant uses only the bracket bound. -/
lemma rough_bound {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ a ∈ G.lie, ∀ b ∈ G.lie, len G (a*b-b*a) ≤ K * len G a * len G b)
    (dim : M.dim = 4) (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie)
    (ym : YangMillsOn U g A) (h : Curvature U A F) (hx : x ∈ U) :
    twoNorm g G x (rough g A F x) ≤
      512 * (1+K) * (rmNorm g x * size g F G x + size g F G x ^ 2) := by
  obtain ⟨e,he⟩ := frame_exists g x
  have k := arr_bi G o s ha h hx
  let f := size g F G x
  have hf : 0 ≤ f := Real.sqrt_nonneg _
  have hr : 0 ≤ rmNorm g x := Real.sqrt_nonneg _
  have c (i j) : Controlled G (arr F x (e i) (e j)) (2*f) := by
    refine ⟨k.mem _ _,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    apply (curvature_component g G he o s ha h hx i j).trans
    change 2 * f^2 ≤ _
    nlinarith
  have q := act_bound g he hk hb c
  have a (i j) := control_sum fun l => (q l j l i).sub (q l i l j)
  simp_rw [← rough_frame g he o s ym h hx k] at a
  have z := norm_control g he dim (rough_bi g o s ym h hx k) (by positivity) a
  apply z.trans
  rw [Fintype.card_fin,dim]
  change _ ≤ 512 * (1 + K) * (rmNorm g x * f + f^2)
  norm_num
  nlinarith only [sq_nonneg f, mul_nonneg hk (sq_nonneg f),
    mul_nonneg hk (mul_nonneg hr hf)]

end IndexGeometry.GEO12.YM.CurvatureEstimate

end

section
open scoped Matrix Manifold Topology ContDiff Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.YM.CurvatureEstimate
open Gauge Geometry Filter C601 TensorCalculus Transport.Native
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}
  {A : Form M r 1} {F H : Form M r 2} (g : RiemannianMetric M) (G : StructureGroup r)

lemma bochner_bounds (o : IsOpen U) (s : SmoothOnForm U A)
    (ha : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie)
    (ym : YangMillsOn U g A) (h : Curvature U A F) (hx : x ∈ U) :
    ∃ n : ℝ, 0 ≤ n ∧
      n - laplacian g (halfSquare (size g F G)) x ≤
        twoNorm g G x (rough g A F x) * size g F G x ∧
      gradSq g (halfSquare (size g F G)) x ≤ size g F G x ^ 2 * n := by
  obtain ⟨e,he⟩ := frame_exists g x
  have k := arr_bi G o s ha h hx
  have m := rough_bi g o s ym h hx k
  have a := first_bi g G o s ha h hx
  refine ⟨∑ i, pairTwo g G x (first g A F x (e i)) (first g A F x (e i)),
    Finset.sum_nonneg (fun i _ => pair_pos g (a _)), ?_, ?_⟩
  · rw [energy_lap g G he o s ha h hx,sub_add_cancel_right,neg_neg]
    rw [size,formPair_eq]
    change pairTwo g G x (rough g A F x) (arr F x) ≤
      Real.sqrt (pairTwo g G x (rough g A F x) (rough g A F x)) *
      Real.sqrt (pairTwo g G x (arr F x) (arr F x))
    rw [← Real.sqrt_mul (pair_pos g m)]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (pair_cs g m k))
  · rw [grad_frame g he, size, Real.sq_sqrt (formPair_nonneg g G o s ha h hx),
      formPair_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [energy_d g G o s ha h hx, mul_comm]
    exact pair_cs g (a _) k

end IndexGeometry.GEO12.YM.CurvatureEstimate

namespace IndexGeometry.GEO12.Support
open YM.CurvatureEstimate

/-- The local curvature estimates used in D02.02, including the weak inequality across the zero set. -/
theorem curvatureInequality : Specs.IndexGeometry.GEO12.curvatureInequality := by
  intro r G
  obtain ⟨K,hK,hb⟩ := bracket_bound G
  refine ⟨512 * (1+K),by positivity,?_⟩
  intro M dim g U o bd A s ha ym F h
  have hr := fun y (hy : y ∈ U) => rough_bound g hK hb dim o s ha ym h hy
  exact ⟨hr,scalar_of_bochner g G o bd s ha h (by positivity) hr
    (fun _ hy => bochner_bounds g G o s ha ym h hy)⟩

end IndexGeometry.GEO12.Support

end
