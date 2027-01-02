import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CurvatureTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ImmersionTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
open IndexGeometry.GEO12.Geometry
open IndexGeometry.GEO12.Transport.Native
open scoped Manifold ContDiff
open scoped Matrix
noncomputable section
namespace IndexGeometry.GEO12.TensorCalculus
variable {M : Manifold} (g : RiemannianMetric M) (x : M)

theorem metricDual : Specs.IndexGeometry.GEO12.TensorCalculus.metricDual := by
  intro M g x f v
  rw [g.symm]
  suffices g.g x (sharp g x f) = f by rw [this]
  apply (basis x).ext
  intro i
  rw [g.symm]
  exact sharp_basis g x f i

open VectorField
private theorem euclid_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V W : E → E) (s : Set E) (p : E) (hs : UniqueDiffWithinAt ℝ s p) :
    lieBracketWithin ℝ (-V) W s p = -lieBracketWithin ℝ V W s p := by
  simp only [lieBracketWithin, Pi.neg_apply, map_neg, fderivWithin_neg hs, neg_apply]
  abel

theorem bracket_neg_left (X Y : TangentField M) :
    bracket (-X) Y x = -bracket X Y x := by
  simp only [bracket, mlieBracket, mlieBracketWithin_apply, mpullbackWithin_neg, Set.preimage_univ, Set.univ_inter]
  erw [euclid_neg _ _ _ _ (M.model.uniqueDiffOn _ (Set.mem_range_self _)), map_neg]
  rfl

theorem bracket_neg_right (X Y : TangentField M) :
    bracket X (-Y) x = -bracket X Y x := by
  unfold bracket
  rw [mlieBracket_swap_apply, mlieBracket_swap_apply (V := X) (W := Y)]
  exact congrArg Neg.neg (bracket_neg_left x Y X)

theorem extend_neg (v : Tangent M x) : extend x (-v) = -extend x v := by
  funext y
  unfold extend components
  erw [map_neg, map_neg, Pi.neg_apply]

theorem d_neg (f : M → ℝ) (v : Tangent M x) :
    d (fun y => -f y) x v = -d f x v := by
  change mfderiv M.model _ (-f) x v = _
  rw [mfderiv_neg]
  rfl

theorem d_neg_dir (f : M → ℝ) (v : Tangent M x) : d f x (-v) = -d f x v := by
  unfold d
  rw [map_neg]
  rfl

theorem koszul_neg (Y : TangentField M) (v w : Tangent M x) :
    koszul g Y x (-v) w = -koszul g Y x v w := by
  simp only [koszul, extend_neg, Pi.neg_apply, map_neg, LinearMap.neg_apply,
    bracket_neg_left, bracket_neg_right, d_neg]
  rw [d_neg_dir]
  ring

theorem leviCivita_neg (Y : TangentField M) (v : Tangent M x) :
    leviCivita g Y x (-v) = -leviCivita g Y x v := by
  simp only [leviCivita, sharp, koszul_neg, mul_neg, neg_smul, Finset.sum_neg_distrib]

theorem curvature_swap (X Y Z : TangentField M) :
    curvature g X Y Z x = -curvature g Y X Z x := by
  unfold curvature nabla bracket
  rw [mlieBracket_swap_apply (V := X), leviCivita_neg]
  abel

theorem firstSkew : Specs.IndexGeometry.GEO12.TensorCalculus.firstSkew := by
  intro M g x u v w z
  unfold rm
  rw [curvature_swap, map_neg, LinearMap.neg_apply]

def expression (X Y Z : TangentField M) : ℝ :=
  (d (fun y => g.g y (Y y) (Z y)) x (X x) +
   d (fun y => g.g y (Z y) (X y)) x (Y x) -
   d (fun y => g.g y (X y) (Y y)) x (Z x) -
   g.g x (X x) (bracket Y Z x) + g.g x (Y x) (bracket Z X x) +
   g.g x (Z x) (bracket X Y x)) / 2

theorem expression_coord (v : Tangent M x) (Y : TangentField M) (i : Fin M.dim) :
    g.g x (basis x i) (leviCivita g Y x v) =
      expression g x (extend x v) Y (coordField x i) := by
  unfold leviCivita
  rw [sharp_basis]
  simp only [expression, coordField, extend_self, koszul]

theorem bracket_swap (X Y : TangentField M) : bracket X Y x = -bracket Y X x :=
  mlieBracket_swap_apply

theorem expression_torsion (X Y Z : TangentField M) :
    expression g x X Y Z - expression g x Y X Z = g.g x (Z x) (bracket X Y x) := by
  unfold expression
  rw [bracket_swap x Y X, bracket_swap x Z X, bracket_swap x Z Y]
  simp only [map_neg, g.symm]
  ring

theorem expression_metric (X Y Z : TangentField M) :
    expression g x X Y Z + expression g x X Z Y =
      d (fun y => g.g y (Y y) (Z y)) x (X x) := by
  unfold expression
  rw [bracket_swap x Z Y, bracket_swap x Z X, bracket_swap x Y X]
  simp only [map_neg, g.symm]
  ring

theorem torsion_extend (u v : Tangent M x) :
    leviCivita g (extend x v) x u - leviCivita g (extend x u) x v =
      bracket (extend x u) (extend x v) x := by
  apply metric_ext
  intro i
  rw [map_sub, expression_coord, expression_coord, expression_torsion]
  simp only [coordField, extend_self]

theorem compatible_coord (v : Tangent M x) (i j : Fin M.dim) :
    d (fun y => g.g y (coordField x i y) (coordField x j y)) x v =
      g.g x (leviCivita g (coordField x i) x v) (basis x j) +
      g.g x (basis x i) (leviCivita g (coordField x j) x v) := by
  rw [g.symm x, expression_coord, expression_coord, expression_metric, extend_self]

private theorem swap_sub {A : Type} [AddCommGroup A] (a b c : A) :
    a - b - -c = -(b - a - c) := by abel

theorem bundle_swap {K : Type} [RCLike K] {E : SmoothBundle M K}
    (D : E.Connection) (X Y : TangentField M) (s : Sec E) :
    bundleCurvature D X Y s x = -bundleCurvature D Y X s x := by
  unfold bundleCurvature bundleNabla covD
  rw [bracket_swap x X Y, map_neg]
  exact swap_sub (A := E.fiber x) (bundleNabla D X (bundleNabla D Y s) x)
    (bundleNabla D Y (bundleNabla D X s) x) (covD D s x (bracket Y X x))

theorem bracket_extend (u v : Tangent M x) (y : M)
    (hy : y ∈ (extChartAt M.model x).source) :
    bracket (extend x u) (extend x v) y = 0 := by
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model x) y :=
    contMDiffAt_extChartAt' (by simpa using hy)
  have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  refine (mpullback_mlieBracket
    ((frozen_smooth x u _).mdifferentiableAt (by simp))
    ((frozen_smooth x v _).mdifferentiableAt (by simp)) he (by simp)).symm.trans ?_
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  have h (w : Tangent M x) (p : Model M) :
      fderivWithin ℝ (frozen x w) Set.univ p = 0 := by
    change fderivWithin ℝ (fun _ : Model M => components x x w) Set.univ p = 0
    simp
  simp only [mpullback, lieBracketWithin, h]
  change (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model x) y).inverse (0 - 0) = 0
  rw [sub_zero, map_zero]

theorem coordinate_symmetry (u v : Tangent M x) :
    leviCivita g (extend x v) x u = leviCivita g (extend x u) x v :=
  sub_eq_zero.mp ((torsion_extend g x u v).trans
    (bracket_extend x u v x (mem_extChartAt_source x)))

theorem christoffel (u v : Tangent M x) (i : Fin M.dim) :
    g.g x (basis x i) (leviCivita g (extend x v) x u) =
      (d (fun y => g.g y (extend x v y) (coordField x i y)) x u +
       d (fun y => g.g y (coordField x i y) (extend x u y)) x v -
       d (fun y => g.g y (extend x u y) (extend x v y)) x (basis x i)) / 2 := by
  unfold leviCivita
  rw [sharp_basis]
  simp only [koszul, coordField, extend_self,
    bracket_extend x _ _ x (mem_extChartAt_source x), map_zero, sub_zero, add_zero]
open scoped Topology
open Bundle Filter
abbrev DiffScalar (f : M → ℝ) := MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x

variable {x} {X Y Z : TangentField M}

set_option maxHeartbeats 900000 in
theorem metric_diff (hX : DiffField x X) (hY : DiffField x Y) :
    DiffScalar x (fun y => g.g y (X y) (Y y)) := by
  let t := trivializationAt (Model M) (Tangent M) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let b := Pi.basisFun ℝ (Fin M.dim)
  let e := t.localFrame b
  let c := t.localFrameCoeff M.model b
  have he (i) : VectorFieldOn M t.baseSet (e i) :=
    t.contMDiffOn_localFrame_baseSet ∞ b i
  have hc {W : TangentField M} (hw : DiffField x W) (i) :
      DiffScalar x (fun y => c i y (W y)) :=
    mdifferentiableAt_localFrameCoeff b hx hw i
  have hg (i j) : DiffScalar x (fun y => g.g y (e i y) (e j y)) :=
    ((g.smooth _ t.open_baseSet _ _ (he i) (he j)).contMDiffAt
      (t.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hs : DiffScalar x (∑ i, ∑ j, fun y =>
      c i y (X y) * (c j y (Y y) * g.g y (e i y) (e j y))) :=
    MDifferentiableAt.sum fun i _ => MDifferentiableAt.sum fun j _ =>
      (hc hX i).mul ((hc hY j).mul (hg i j))
  apply hs.congr_of_eventuallyEq
  have h (W : TangentField M) : ∀ᶠ y in 𝓝 x, W y = ∑ i, c i y (W y) • e i y :=
    t.eventually_eq_localFrame_sum_coeff_smul b hx
  filter_upwards [h X, h Y] with y hu hv
  simp only [Finset.sum_apply]
  conv_lhs => rw [hu, hv]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem d_mul {f h : M → ℝ} (hf : DiffScalar x f) (hh : DiffScalar x h) (v : Tangent M x) :
    d (fun y => f y * h y) x v = f x * d h x v + h x * d f x v := by
  exact congrArg (fun a : Tangent M x →L[ℝ] ℝ => a v) (mvfderiv_mul hf hh)

theorem d_add {f h : M → ℝ} (hf : DiffScalar x f) (hh : DiffScalar x h) (v : Tangent M x) :
    d (fun y => f y + h y) x v = d f x v + d h x v := by
  exact congrArg (fun a : Tangent M x →L[ℝ] ℝ => a v) (mvfderiv_add hf hh)

theorem d_smul_dir (f : M → ℝ) (c : ℝ) (v : Tangent M x) :
    d f x (c • v) = c * d f x v :=
  map_smul (mvfderiv M.model f x) c v

theorem d_add_dir (f : M → ℝ) (v w : Tangent M x) :
    d f x (v + w) = d f x v + d f x w :=
  map_add (mvfderiv M.model f x) v w

theorem expr_last (hX : DiffField x X) (hY : DiffField x Y) :
    TensorialAt M.model (Model M) (V := Tangent M) (expression g x X Y) x where
  smul := by
    intro f Z hf hZ
    simp only [expression, bracket, mlieBracket_smul_right hf hZ, mlieBracket_smul_left hf hZ,
      Pi.smul_apply', map_smul, LinearMap.smul_apply, map_add, smul_eq_mul,
      d_mul hf (metric_diff g hY hZ), d_mul hf (metric_diff g hZ hX), d_smul_dir]
    simp only [show ∀ v, mvfderiv M.model f x v = d f x v from fun _ => rfl, g.symm]
    ring
  add := by
    intro Z W hZ hW
    simp only [expression, bracket, mlieBracket_add_right hZ hW, mlieBracket_add_left hZ hW,
      Pi.add_apply, map_add, LinearMap.add_apply, d_add_dir,
      d_add (metric_diff g hY hZ) (metric_diff g hY hW),
      d_add (metric_diff g hZ hX) (metric_diff g hW hX)]
    ring

theorem expr_first (hY : DiffField x Y) (hZ : DiffField x Z) :
    TensorialAt M.model (Model M) (V := Tangent M) (fun X => expression g x X Y Z) x where
  smul := by
    intro f X hf hX
    simp only [expression, bracket, mlieBracket_smul_right hf hX, mlieBracket_smul_left hf hX,
      Pi.smul_apply', map_smul, LinearMap.smul_apply, map_add, smul_eq_mul,
      d_mul hf (metric_diff g hZ hX), d_mul hf (metric_diff g hX hY), d_smul_dir]
    simp only [show ∀ v, mvfderiv M.model f x v = d f x v from fun _ => rfl, g.symm]
    ring
  add := by
    intro X W hX hW
    simp only [expression, bracket, mlieBracket_add_right hX hW, mlieBracket_add_left hX hW,
      Pi.add_apply, map_add, LinearMap.add_apply, d_add_dir,
      d_add (metric_diff g hZ hX) (metric_diff g hZ hW),
      d_add (metric_diff g hX hY) (metric_diff g hW hY)]
    ring

theorem diff_extend (v : Tangent M x) : DiffField x (extend x v) :=
  diff_of_smooth (isOpen_extChartAt_source x) (mem_extChartAt_source x) (extend_smooth x v)

theorem koszul_field (hX : DiffField x X) (hY : DiffField x Y) (hZ : DiffField x Z) :
    g.g x (Z x) (nabla g X Y x) = expression g x X Y Z := by
  let L := TensorialAt.mkHom _ x (expr_last g hX hY)
  have h : g.g x (nabla g X Y x) = L.toLinearMap := by
    apply (basis x).ext
    intro i
    rw [g.symm, nabla, expression_coord]
    have hi : coordField x i x = basis x i := extend_self x _
    have h₁ := (expr_first g hY (diff_extend (basis x i))).pointwise
      (diff_extend (X x)) hX (extend_self x _)
    have h₂ : L (coordField x i x) = expression g x X Y (coordField x i) :=
      TensorialAt.mkHom_apply (expr_last g hX hY) (diff_extend _)
    rw [hi] at h₂
    exact h₁.trans h₂.symm
  rw [g.symm, h]
  exact TensorialAt.mkHom_apply (expr_last g hX hY) hZ

theorem compatible : Specs.IndexGeometry.GEO12.TensorCalculus.compatible := by
  intro M g U ho X Y Z hx hy hz x h
  rw [g.symm x (nabla g X Y x), koszul_field g (diff_of_smooth ho h hx)
    (diff_of_smooth ho h hy) (diff_of_smooth ho h hz),
    koszul_field g (diff_of_smooth ho h hx) (diff_of_smooth ho h hz)
      (diff_of_smooth ho h hy), expression_metric]

theorem torsionFree : Specs.IndexGeometry.GEO12.TensorCalculus.torsionFree := by
  intro M g U ho X Y hx hy x h
  apply metric_ext g
  intro i
  have hi : coordField x i x = basis x i := extend_self x _
  have hZ : DiffField x (coordField x i) := diff_extend _
  rw [← hi, map_sub, koszul_field g (diff_of_smooth ho h hx) (diff_of_smooth ho h hy) hZ,
    koszul_field g (diff_of_smooth ho h hy) (diff_of_smooth ho h hx) hZ, expression_torsion]

theorem nabla_congr (X : TangentField M) (h : Y =ᶠ[𝓝 x] Z) :
    nabla g X Y x = nabla g X Z x := by
  suffices koszul g Y x (X x) = koszul g Z x (X x) by
    unfold nabla leviCivita
    rw [this]
  funext w
  have a : (fun y => g.g y (Y y) (extend x w y)) =ᶠ[𝓝 x]
      (fun y => g.g y (Z y) (extend x w y)) := h.mono fun y hy => by simp [hy]
  have b : (fun y => g.g y (extend x (X x) y) (Y y)) =ᶠ[𝓝 x]
      (fun y => g.g y (extend x (X x) y) (Z y)) := h.mono fun y hy => by simp [hy]
  simp only [koszul, d, bracket, h.self_of_nhds, a.mfderiv_eq, b.mfderiv_eq,
    h.mlieBracket_vectorField_eq (EventuallyEq.rfl (f := extend x w)),
    EventuallyEq.rfl.mlieBracket_vectorField_eq h]
  rfl

theorem coordinate_nabla_swap (u v : Tangent M x) :
    nabla g (extend x u) (extend x v) =ᶠ[𝓝 x] nabla g (extend x v) (extend x u) := by
  filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds
    (mem_extChartAt_source x)] with y hy
  exact sub_eq_zero.mp ((torsionFree M g _ (isOpen_extChartAt_source x) _ _
    (extend_smooth x u) (extend_smooth x v) y hy).trans (bracket_extend x u v y hy))

theorem coordinate_curvature (u v w : Tangent M x) :
    curvature g (extend x u) (extend x v) (extend x w) x =
      nabla g (extend x u) (nabla g (extend x v) (extend x w)) x -
      nabla g (extend x v) (nabla g (extend x u) (extend x w)) x := by
  have h0 : leviCivita g (extend x w) x 0 = 0 := by
    have h := leviCivita_neg g x (extend x w) 0
    rw [neg_zero] at h
    apply metric_ext g
    intro i
    have he := congrArg (g.g x (basis x i)) h
    rw [map_neg] at he
    rw [map_zero]
    linarith
  unfold curvature
  rw [show nabla g (bracket (extend x u) (extend x v)) (extend x w) x = 0 by
    unfold nabla
    rw [bracket_extend x u v x (mem_extChartAt_source x), h0], sub_zero]

theorem firstBianchi (u v w z : Tangent M x) :
    rm g x u v w z + rm g x v w u z + rm g x w u v z = 0 := by
  simp only [rm, coordinate_curvature, map_sub, LinearMap.sub_apply]
  rw [nabla_congr g (extend x u) (coordinate_nabla_swap g v w),
      nabla_congr g (extend x v) (coordinate_nabla_swap g u w),
      nabla_congr g (extend x w) (coordinate_nabla_swap g u v)]
  ring

theorem pair_of_last_skew
    (hs : ∀ a b c e, rm g x a b c e = -rm g x a b e c)
    (a b c e : Tangent M x) : rm g x a b c e = rm g x c e a b := by
  have h₁ := firstBianchi g a b c e
  have h₂ := firstBianchi g b c e a
  have h₃ := firstBianchi g c e a b
  have h₄ := firstBianchi g e a b c
  have h (u v w z) := firstSkew M g x u v w z
  linarith only [h₁, h₂, h₃, h₄, hs b c a e, hs c e b a, hs e a c b, hs a b e c,
    hs c a b e, hs e b c a, h c a e b, h e b a c]

theorem ricci_of_last_skew
    (hs : ∀ a b c e, rm g x a b c e = -rm g x a b e c)
    (a b : Tangent M x) : ricci g x a b = ricci g x b a := by
  have ht : (gram g x (basis x))⁻¹ᵀ = (gram g x (basis x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact g.symm x _ _
  unfold ricci traceMetric
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij := congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i j) ht
  simp only [Matrix.transpose_apply] at hij
  dsimp only
  rw [hij, pair_of_last_skew g hs, firstSkew M g x b, hs (basis x i) b, neg_neg]

abbrev SmoothScalar (x : M) (f : M → ℝ) := ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ f x

theorem smooth_det {ι : Type} [Fintype ι] [DecidableEq ι] (A : M → Matrix ι ι ℝ)
    (h : ∀ i j, SmoothScalar x (fun y => A y i j)) :
    SmoothScalar x (fun y => (A y).det) := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => h (σ i) i)

theorem smooth_solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : M → Matrix ι ι ℝ) (b v : M → ι → ℝ)
    (ha : ∀ i j, SmoothScalar x (fun y => A y i j))
    (hb : ∀ i, SmoothScalar x (fun y => b y i))
    (hd : (A x).det ≠ 0) (he : ∀ᶠ y in 𝓝 x, A y *ᵥ v y = b y)
    (i : ι) : SmoothScalar x (fun y => v y i) := by
  have ht := smooth_det A ha (x := x)
  have hc : SmoothScalar x (fun y => ((A y).updateCol i (b y)).det) := by
    apply smooth_det
    intro j k
    by_cases h : k = i
    · subst k
      simpa using hb j
    · simpa [h] using ha j k
  apply ((ht.inv₀ hd).mul hc).congr_of_eventuallyEq
  filter_upwards [he, ht.continuousAt.eventually_ne hd] with y hy hn
  simp only [Pi.mul_apply]
  rw [← Matrix.cramer_apply, ← hy, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hn]

variable {U : Set M}

theorem expression_smooth (ho : IsOpen U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    ScalarOn M U (fun y => expression g y X Y Z) := by
  have h₁ := directional_smooth ho (g.smooth _ ho _ _ hY hZ) hX
  have h₂ := directional_smooth ho (g.smooth _ ho _ _ hZ hX) hY
  have h₃ := directional_smooth ho (g.smooth _ ho _ _ hX hY) hZ
  have h₄ := g.smooth _ ho _ _ hX (bracket_smooth ho hY hZ)
  have h₅ := g.smooth _ ho _ _ hY (bracket_smooth ho hZ hX)
  have h₆ := g.smooth _ ho _ _ hZ (bracket_smooth ho hX hY)
  exact (((((h₁.add h₂).sub h₃).sub h₄).add h₅).add h₆).div₀ contMDiffOn_const
    (fun _ _ => two_ne_zero)

set_option maxHeartbeats 900000 in
theorem smooth_of_metric (ho : IsOpen U) {W : TangentField M}
    (h : ∀ B : Set M, IsOpen B → B ⊆ U → ∀ Z : TangentField M, VectorFieldOn M B Z →
      ScalarOn M B (fun y => g.g y (Z y) (W y))) : VectorFieldOn M U W := by
  intro x hx
  let t := trivializationAt (Model M) (Tangent M) x
  have ht : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let b := Pi.basisFun ℝ (Fin M.dim)
  let e := t.localFrame b
  let c := t.localFrameCoeff M.model b
  let A := fun y => Matrix.of (fun i j => g.g y (e i y) (e j y))
  let v := fun y i => c i y (W y)
  let B := fun y i => g.g y (e i y) (W y)
  have he (i) : VectorFieldOn M t.baseSet (e i) :=
    t.contMDiffOn_localFrame_baseSet ∞ b i
  have ha (i j) : SmoothScalar x (fun y => A y i j) :=
    (g.smooth _ t.open_baseSet _ _ (he i) (he j)).contMDiffAt (t.open_baseSet.mem_nhds ht)
  have hb (i) : SmoothScalar x (fun y => B y i) :=
    (h _ (ho.inter t.open_baseSet) Set.inter_subset_left _ ((he i).mono Set.inter_subset_right)).contMDiffAt
      ((ho.inter t.open_baseSet).mem_nhds ⟨hx,ht⟩)
  have hd : (A x).det ≠ 0 := by
    have eq : A x = gram g x (t.basisAt b ht) := by
      ext i j
      simp [A, gram, e, t.localFrame_apply_of_mem_baseSet b ht]
    rw [eq]
    exact (gramPositive g x _).det_pos.ne'
  have hv : ∀ᶠ y in 𝓝 x, W y = ∑ j, v y j • e j y :=
    t.eventually_eq_localFrame_sum_coeff_smul b ht
  have hab : ∀ᶠ y in 𝓝 x, A y *ᵥ v y = B y := by
    filter_upwards [hv, ho.mem_nhds hx, t.open_baseSet.mem_nhds ht] with y hy hu hy'
    funext i
    change _ = g.g y (e i y) (W y)
    rw [hy]
    simp [A, Matrix.mulVec, dotProduct, mul_comm]
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_iff_localFrameCoeff b ht).mpr
  exact smooth_solution A B v ha hb hd hab

theorem nabla_smooth (ho : IsOpen U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    VectorFieldOn M U (nabla g X Y) := by
  apply smooth_of_metric g ho
  intro B hb hsub Z hz
  apply (expression_smooth g hb (hX.mono hsub) (hY.mono hsub) hz).congr
  intro y hy
  exact koszul_field g (diff_of_smooth ho (hsub hy) hX) (diff_of_smooth ho (hsub hy) hY)
    (diff_of_smooth hb hy hz)

theorem coordinate_act_commute {f : M → ℝ}
    (hf : ScalarOn M (extChartAt M.model x).source f) (u v : Tangent M x) :
    act (extend x u) (act (extend x v) f) x = act (extend x v) (act (extend x u) f) x := by
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  have hx : x ∈ U := mem_extChartAt_source x
  apply sub_eq_zero.mp
  rw [act_commute ho hx hf (extend_smooth x u) (extend_smooth x v), act,
    bracket_extend x u v x hx]
  exact map_zero (mvfderiv M.model f x)

theorem d_congr {f h : M → ℝ} (he : f =ᶠ[𝓝 x] h) (v : Tangent M x) :
    d f x v = d h x v := by
  unfold d
  rw [he.mfderiv_eq]
  rfl

theorem twice_metric {W : TangentField M} (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    act X (act Y (fun y => g.g y (Z y) (W y))) x =
      g.g x (nabla g X (nabla g Y Z) x) (W x) +
      g.g x (nabla g Y Z x) (nabla g X W x) +
      (g.g x (nabla g X Z x) (nabla g Y W x) +
       g.g x (Z x) (nabla g X (nabla g Y W) x)) := by
  have hz := nabla_smooth g ho hY hZ
  have hw := nabla_smooth g ho hY hW
  have h : act Y (fun y => g.g y (Z y) (W y)) =ᶠ[𝓝 x] fun y =>
      g.g y (nabla g Y Z y) (W y) + g.g y (Z y) (nabla g Y W y) :=
    eventuallyEq_of_mem (ho.mem_nhds hx) (compatible M g U ho Y Z W hY hZ hW)
  rw [act, d_congr h, d_add (metric_diff g (diff_of_smooth ho hx hz) (diff_of_smooth ho hx hW))
    (metric_diff g (diff_of_smooth ho hx hZ) (diff_of_smooth ho hx hw)),
    compatible M g U ho _ _ _ hX hz hW x hx, compatible M g U ho _ _ _ hX hZ hw x hx]

theorem lastSkew (u v w z : Tangent M x) :
    rm g x u v w z = -rm g x u v z w := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have h := coordinate_act_commute (g.smooth _ ho _ _ (extend_smooth x w)
    (extend_smooth x z)) u v
  rw [twice_metric g ho hx (extend_smooth x u) (extend_smooth x v)
    (extend_smooth x w) (extend_smooth x z),
    twice_metric g ho hx (extend_smooth x v) (extend_smooth x u)
    (extend_smooth x w) (extend_smooth x z)] at h
  simp only [extend_self, g.symm] at h
  simp only [rm, coordinate_curvature, map_sub, LinearMap.sub_apply, g.symm]
  linarith only [h]

theorem curvatureIdentities : Specs.IndexGeometry.GEO12.TensorCalculus.curvatureIdentities := by
  intro M g x u v w z
  exact ⟨lastSkew g u v w z, pair_of_last_skew g (lastSkew g) u v w z,
    firstBianchi g u v w z, ricci_of_last_skew g (lastSkew g) u v⟩

theorem nabla_add_right (hX : DiffField x X) (hY : DiffField x Y) (hZ : DiffField x Z) :
    nabla g X (Y + Z) x = nabla g X Y x + nabla g X Z x := by
  apply metric_ext g
  intro i
  have hi : coordField x i x = basis x i := extend_self x _
  have hw : DiffField x (coordField x i) := diff_extend _
  have hyz : DiffField x (Y + Z) := mdifferentiableAt_add_section hY hZ
  rw [← hi, map_add, koszul_field g hX hyz hw, koszul_field g hX hY hw,
    koszul_field g hX hZ hw]
  have h := expression_metric g x X (Y + Z) (coordField x i)
  rw [(expr_last g hX hw).add hY hZ] at h
  simp only [Pi.add_apply, map_add, LinearMap.add_apply,
    d_add (metric_diff g hY hw) (metric_diff g hZ hw)] at h
  linarith only [h, expression_metric g x X Y (coordField x i),
    expression_metric g x X Z (coordField x i)]

theorem nabla_add_left (hX : DiffField x X) (hY : DiffField x Y) (hZ : DiffField x Z) :
    nabla g (X + Y) Z x = nabla g X Z x + nabla g Y Z x := by
  apply metric_ext g
  intro i
  have hi : coordField x i x = basis x i := extend_self x _
  have hw : DiffField x (coordField x i) := diff_extend _
  have hxy : DiffField x (X + Y) := mdifferentiableAt_add_section hX hY
  rw [← hi, map_add, koszul_field g hxy hZ hw, koszul_field g hX hZ hw,
    koszul_field g hY hZ hw]
  exact (expr_first g hZ hw).add hX hY

theorem nabla_sub_right (hX : DiffField x X) (hY : DiffField x Y) (hZ : DiffField x Z) :
    nabla g X (Y - Z) x = nabla g X Y x - nabla g X Z x := by
  have h : DiffField x (Y - Z) := mdifferentiableAt_sub_section hY hZ
  rw [eq_sub_iff_add_eq, ← nabla_add_right g hX h hZ, sub_add_cancel]

theorem nabla_sub_left (hX : DiffField x X) (hY : DiffField x Y) (hZ : DiffField x Z) :
    nabla g (X - Y) Z x = nabla g X Z x - nabla g Y Z x := by
  have h : DiffField x (X - Y) := mdifferentiableAt_sub_section hX hY
  rw [eq_sub_iff_add_eq, ← nabla_add_left g h hY hZ, sub_add_cancel]

theorem curvature_smooth {W : TangentField M} (ho : IsOpen U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hW : VectorFieldOn M U W) :
    VectorFieldOn M U (curvature g X Y W) :=
  ((nabla_smooth g ho hX (nabla_smooth g ho hY hW)).sub_section
    (nabla_smooth g ho hY (nabla_smooth g ho hX hW))).sub_section
    (nabla_smooth g ho (bracket_smooth ho hX hY) hW)

theorem curvature_add_left {W : TangentField M} (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    curvature g (X + Y) Z W x = curvature g X Z W x + curvature g Y Z W x := by
  have he : nabla g (X + Y) W =ᶠ[𝓝 x] nabla g X W + nabla g Y W := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact nabla_add_left g (diff_of_smooth ho hy hX) (diff_of_smooth ho hy hY)
      (diff_of_smooth ho hy hW)
  have hb : nabla g (bracket (X + Y) Z) W x =
      nabla g (bracket X Z + bracket Y Z) W x := by
    unfold nabla bracket
    rw [mlieBracket_add_left (diff_of_smooth ho hx hX) (diff_of_smooth ho hx hY)]
    rfl
  unfold curvature
  rw [hb, nabla_add_left g (diff_of_smooth ho hx (bracket_smooth ho hX hZ))
    (diff_of_smooth ho hx (bracket_smooth ho hY hZ)) (diff_of_smooth ho hx hW),
    nabla_congr g Z he, nabla_add_right g (diff_of_smooth ho hx hZ)
    (diff_of_smooth ho hx (nabla_smooth g ho hX hW))
    (diff_of_smooth ho hx (nabla_smooth g ho hY hW)),
    nabla_add_left g (diff_of_smooth ho hx hX) (diff_of_smooth ho hx hY)
      (diff_of_smooth ho hx (nabla_smooth g ho hZ hW))]
  abel

theorem connectionSmooth : Specs.IndexGeometry.GEO12.TensorCalculus.connectionSmooth := by
  intro M g U ho X Y hX hY
  exact nabla_smooth g ho hX hY

variable {W : TangentField M}

theorem curvature_torsion (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    curvature g (nabla g X Y) Z W x =
      curvature g (bracket X Y) Z W x - curvature g Z (nabla g Y X) W x := by
  have he : nabla g X Y =ᶠ[𝓝 x] bracket X Y + nabla g Y X := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact sub_eq_iff_eq_add.mp (torsionFree M g U ho _ _ hX hY y hy)
  rw [curvature_swap g x Z, sub_neg_eq_add, ← curvature_add_left g ho hx
    (bracket_smooth ho hX hY) (nabla_smooth g ho hY hX) hZ hW]
  have hn : ∀ A : TangentField M, nabla g X Y =ᶠ[𝓝 x] A → nabla g (nabla g X Y) W =ᶠ[𝓝 x] nabla g A W :=
    fun A h => h.mono fun y hy => congrArg (leviCivita g W y) hy
  unfold curvature
  rw [nabla_congr g Z (hn _ he)]
  have hb : bracket (nabla g X Y) Z x = bracket (bracket X Y + nabla g Y X) Z x :=
    he.mlieBracket_vectorField_eq EventuallyEq.rfl
  exact congrArg₂ (· - ·) (congrArg (· - _) (congrArg (leviCivita g (nabla g Z W) x) he.self_of_nhds))
    (congrArg (leviCivita g W x) hb)

theorem nabla_curvature (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    nabla g X (curvature g Y Z W) x =
      nabla g X (nabla g Y (nabla g Z W)) x - nabla g X (nabla g Z (nabla g Y W)) x -
        nabla g X (nabla g (bracket Y Z) W) x := by
  have a := diff_of_smooth ho hx (nabla_smooth g ho hY (nabla_smooth g ho hZ hW))
  have b := diff_of_smooth ho hx (nabla_smooth g ho hZ (nabla_smooth g ho hY hW))
  have c := diff_of_smooth ho hx (nabla_smooth g ho (bracket_smooth ho hY hZ) hW)
  have h := diff_of_smooth ho hx hX
  exact (nabla_sub_right g h (mdifferentiableAt_sub_section a b) c).trans
    (congrArg (· - _) (nabla_sub_right g h a b))

theorem cyclic_nabla_bracket (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    nabla g (bracket (bracket X Y) Z) W x + nabla g (bracket (bracket Y Z) X) W x +
      nabla g (bracket (bracket Z X) Y) W x = 0 := by
  have he : bracket (bracket X Y) Z x + bracket (bracket Y Z) X x +
      bracket (bracket Z X) Y x = 0 := by
    have h := jacobi ho hx hX hY hZ
    have hn : bracket X Z = -bracket Z X := mlieBracket_swap
    rw [bracket_swap x X, hn, bracket_neg_right, bracket_swap x Y, neg_neg] at h
    rw [add_right_comm, ← h, neg_add_cancel]
  have a := bracket_smooth ho (bracket_smooth ho hX hY) hZ
  have b := bracket_smooth ho (bracket_smooth ho hY hZ) hX
  have c := bracket_smooth ho (bracket_smooth ho hZ hX) hY
  have hw := diff_of_smooth ho hx hW
  rw [← nabla_add_left g (diff_of_smooth ho hx a) (diff_of_smooth ho hx b) hw,
    ← nabla_add_left g (diff_of_smooth ho hx (a.add_section b)) (diff_of_smooth ho hx c) hw]
  unfold nabla
  simp only [Pi.add_apply, he]
  have hn := leviCivita_neg g x W 0
  rw [neg_zero] at hn
  apply metric_ext g
  intro i
  have h := congrArg (g.g x (basis x i)) hn
  rw [map_neg] at h
  rw [map_zero]
  linarith

set_option maxHeartbeats 900000 in
theorem secondBianchi : Specs.IndexGeometry.GEO12.TensorCalculus.secondBianchi := by
  intro M g U ho X Y Z W hX hY hZ hW x hx
  unfold curvatureDerivative
  rw [curvature_torsion g ho hx hX hY hZ hW, curvature_torsion g ho hx hY hZ hX hW,
    curvature_torsion g ho hx hZ hX hY hW, nabla_curvature g ho hx hX hY hZ hW,
    nabla_curvature g ho hx hY hZ hX hW, nabla_curvature g ho hx hZ hX hY hW]
  rw [← cyclic_nabla_bracket g ho hx hX hY hZ hW]
  unfold curvature
  abel

theorem d_sub {f h : M → ℝ} (hf : DiffScalar x f) (hh : DiffScalar x h) (v : Tangent M x) :
    d (fun y => f y - h y) x v = d f x v - d h x v :=
  congrArg (fun a : Tangent M x →L[ℝ] ℝ => a v) (mvfderiv_sub hf hh)

theorem dualCommutator : Specs.IndexGeometry.GEO12.TensorCalculus.dualCommutator := by
  intro M g U ho X Y Z α hX hY hZ hα x hx
  let A := fun (V : TangentField M) y => α y (V y)
  have ha {V} (hv : VectorFieldOn M U V) : ScalarOn M U (A V) :=
    hα _ ho Set.Subset.rfl V hv
  have hd {f : M → ℝ} (hf : ScalarOn M U f) : DiffScalar x f :=
    (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have h (P Q : TangentField M) (hq : VectorFieldOn M U Q) :
      dualD g P (dualD g Q A) Z x =
        act P (act Q (A Z)) x - act P (A (nabla g Q Z)) x -
        (act Q (A (nabla g P Z)) x - A (nabla g Q (nabla g P Z)) x) := by
    unfold dualD
    rw [d_sub (hd (directional_smooth ho (ha hZ) hq)) (hd (ha (nabla_smooth g ho hq hZ)))]
    rfl
  change dualD g X (dualD g Y A) Z x - dualD g Y (dualD g X A) Z x -
    dualD g (bracket X Y) A Z x = _
  rw [h X Y hY, h Y X hX, curvature, map_sub, map_sub]
  have hc := act_commute ho hx (ha hZ) hX hY
  unfold dualD
  unfold act A at hc ⊢
  linarith only [hc]

open Function
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type}

omit [Fintype ι] in
theorem d_sum (s : Finset ι) (f : ι → M → ℝ) (hf : ∀ i, DiffScalar x (f i))
    (v : Tangent M x) : d (fun y => ∑ i ∈ s, f i y) x v = ∑ i ∈ s, d (f i) x v := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, d, mfderiv_const]
    rfl
  | insert i s hi ih =>
    have h : DiffScalar x (fun y => ∑ j ∈ s, f j y) := by
      apply (MDifferentiableAt.sum (t := s) (f := f) fun j _ => hf j).congr_of_eventuallyEq
      exact Eventually.of_forall fun y => (Finset.sum_apply _ _ _).symm
    simp only [Finset.sum_insert hi, d_add (hf i) h, ih]

def replaceSlot (D : ∀ i, TangentField M → S i → S i) (X : TangentField M)
    (V : ∀ i, S i) (i : ι) := update V i (D i X (V i))

variable (D : ∀ i, TangentField M → S i → S i) (A : (∀ i, S i) → M → ℝ) (V : ∀ i, S i)

theorem doubleValue {R : Type} [AddCommGroup R] {S : ι → Type}
    (D : ∀ i, TangentField M → S i → S i) (A : (∀ i, S i) → R)
    (V : ∀ i, S i) (X Y : TangentField M) :
    (∑ i, ∑ j, A (replaceSlot D Y (replaceSlot D X V i) j)) -
    (∑ j, ∑ i, A (replaceSlot D X (replaceSlot D Y V j) i)) =
      ∑ i, (A (update V i (D i Y (D i X (V i)))) -
        A (update V i (D i X (D i Y (V i))))) := by
  rw [Finset.sum_comm (f := fun j i => A (replaceSlot D X (replaceSlot D Y V j) i)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [replaceSlot]
  · intro j _ h
    simp only [replaceSlot, update_of_ne h, update_of_ne h.symm, update_comm h, sub_self]
  · simp

theorem slotD_twice (X Y : TangentField M) (x : M)
    (h : DiffScalar x (act Y (A V))) (hy : ∀ i, DiffScalar x (A (replaceSlot D Y V i))) :
    slotD D X (slotD D Y A) V x = act X (act Y (A V)) x -
      ∑ i, act X (A (replaceSlot D Y V i)) x -
      ((∑ i, act Y (A (replaceSlot D X V i)) x) -
        ∑ i, ∑ j, A (replaceSlot D Y (replaceSlot D X V i) j) x) := by
  have hs : DiffScalar x (fun y => ∑ i, A (replaceSlot D Y V i) y) := by
    apply (MDifferentiableAt.sum (t := Finset.univ) (f := fun i => A (replaceSlot D Y V i))
      fun i _ => hy i).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => (Finset.sum_apply _ _ _).symm
  unfold slotD
  erw [← Finset.sum_sub_distrib, d_sub h hs, d_sum Finset.univ _ hy]
  rfl

theorem slot_commutator (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (ha : ScalarOn M U (A V))
    (hc : ∀ P : TangentField M, VectorFieldOn M U P → ∀ i, ScalarOn M U (A (replaceSlot D P V i))) :
    slotD D X (slotD D Y A) V x - slotD D Y (slotD D X A) V x -
      slotD D (bracket X Y) A V x =
      -∑ i, (A (update V i (D i X (D i Y (V i)))) x -
        A (update V i (D i Y (D i X (V i)))) x -
        A (replaceSlot D (bracket X Y) V i) x) := by
  have hd {f : M → ℝ} (hf : ScalarOn M U f) : DiffScalar x f :=
    (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [slotD_twice D A V X Y x (hd (directional_smooth ho ha hY)) (fun i => hd (hc Y hY i)),
      slotD_twice D A V Y X x (hd (directional_smooth ho ha hX)) (fun i => hd (hc X hX i))]
  have he : slotD D (bracket X Y) A V x =
      act (bracket X Y) (A V) x - ∑ i, A (replaceSlot D (bracket X Y) V i) x := rfl
  rw [he, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h := doubleValue D (fun B => A B x) V X Y
  rw [Finset.sum_sub_distrib] at h
  linarith only [h, act_commute ho hx ha hX hY]

omit [Fintype ι] in
theorem eval_update (T : CovTensor M ι) (B : ι → TangentField M)
    (i : ι) (W : TangentField M) (x : M) :
    tensorEval T (update B i W) x = T x (update (fun j => B j x) i (W x)) := by
  unfold tensorEval
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem covariantCommutator : Specs.IndexGeometry.GEO12.TensorCalculus.covariantCommutator := by
  intro M g ι _ _ U ho X Y T B hX hY ht hb x hx
  let d₀ := fun _ : ι => nabla g
  have hc (P : TangentField M) (hp : VectorFieldOn M U P) (i : ι) :
      ScalarOn M U (tensorEval T (replaceSlot d₀ P B i)) := by
    apply ht U ho Set.Subset.rfl
    intro j
    by_cases h : j = i
    · subst j
      simpa only [replaceSlot, update_self] using nabla_smooth g ho hp (hb i)
    · simpa only [replaceSlot, update_of_ne h] using hb j
  refine (slot_commutator d₀ (tensorEval T) B ho hx hX hY
    (ht U ho Set.Subset.rfl B hb) hc).trans ?_
  simp only [replaceSlot, d₀, eval_update, curvature, MultilinearMap.map_update_sub]

theorem raised_smooth {α : OneForm M} (ho : IsOpen U) (ha : CovectorFieldOn M U α) :
    VectorFieldOn M U (raised g α) := by
  apply smooth_of_metric g ho
  intro B hb hsub Z hz
  apply (ha B hb hsub Z hz).congr
  exact fun y _ => metricDual M g y (α y) (Z y)

theorem covectorD_smooth {α : OneForm M} (ho : IsOpen U) (ha : CovectorFieldOn M U α)
    (hX : VectorFieldOn M U X) : CovectorFieldOn M U (covectorD g X α) := by
  intro B hb hsub Z hz
  exact g.smooth B hb _ _ ((nabla_smooth g ho hX (raised_smooth g ho ha)).mono hsub) hz

theorem covectorD_eval {α : OneForm M} (ho : IsOpen U) (hx : x ∈ U) (ha : CovectorFieldOn M U α)
    (hX : VectorFieldOn M U X) (hZ : VectorFieldOn M U Z) :
    covectorD g X α x (Z x) = dualD g X (fun V y => α y (V y)) Z x := by
  have h (y : M) (v : Tangent M y) : g.g y (raised g α y) v = α y v :=
    (g.symm y _ _).trans (metricDual M g y (α y) v)
  have e := compatible M g U ho _ _ _ hX (raised_smooth g ho ha) hZ x hx
  simp only [h] at e
  unfold covectorD dualD
  rw [e, add_sub_cancel_right]

theorem cotangentSign : Specs.IndexGeometry.GEO12.TensorCalculus.cotangentSign := by
  intro M g U ho X Y Z α hX hY hZ ha x hx
  let A := fun (V : TangentField M) y => α y (V y)
  have h (P Q : TangentField M) (hp : VectorFieldOn M U P) (hq : VectorFieldOn M U Q) :
      covectorD g P (covectorD g Q α) x (Z x) = dualD g P (dualD g Q A) Z x := by
    rw [covectorD_eval g ho hx (covectorD_smooth g ho ha hq) hp hZ]
    have he : (fun y => covectorD g Q α y (Z y)) =ᶠ[𝓝 x] dualD g Q A Z :=
      eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => covectorD_eval g ho hy ha hq hZ
    exact congrArg₂ (· - ·) (d_congr he (P x))
      (covectorD_eval g ho hx ha hq (nabla_smooth g ho hp hZ))
  change covectorD g X (covectorD g Y α) x (Z x) - covectorD g Y (covectorD g X α) x (Z x) -
    covectorD g (bracket X Y) α x (Z x) = _
  rw [h X Y hX hY, h Y X hY hX, covectorD_eval g ho hx ha (bracket_smooth ho hX hY) hZ]
  exact dualCommutator M g U ho X Y Z α hX hY hZ ha x hx

omit [Fintype ι] in
theorem slot_update (s : ι → Slot M) (T : Slot.Tensor s) (B : ∀ i, (s i).Field)
    (i : ι) (W : (s i).Field) (x : M) :
    Slot.evaluate s T (update B i W) x = T x (update (fun j => B j x) i (W x)) := by
  unfold Slot.evaluate
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem nabla_smul_left {f : M → ℝ} (hf : DiffScalar x f) (hX : DiffField x X) (hY : DiffField x Y) :
    nabla g (f • X) Y x = f x • nabla g X Y x := by
  apply metric_ext g
  intro i
  have hi : coordField x i x = basis x i := extend_self x _
  have hw : DiffField x (coordField x i) := diff_extend _
  rw [← hi, map_smul, koszul_field g (hf.smul_section hX) hY hw, koszul_field g hX hY hw]
  exact (expr_first g hY hw).smul hf hX

theorem nabla_leibniz {f : M → ℝ} (hf : DiffScalar x f) (hX : DiffField x X) (hY : DiffField x Y) :
    nabla g X (f • Y) x = act X f x • Y x + f x • nabla g X Y x := by
  apply metric_ext g
  intro i
  have hi : coordField x i x = basis x i := extend_self x _
  have hw : DiffField x (coordField x i) := diff_extend _
  rw [← hi, map_add, map_smul, map_smul, koszul_field g hX (hf.smul_section hY) hw,
    koszul_field g hX hY hw]
  have h := expression_metric g x X (f • Y) (coordField x i)
  rw [(expr_last g hX hw).smul hf hY] at h
  simp only [Pi.smul_apply', map_smul, LinearMap.smul_apply, smul_eq_mul,
    d_mul hf (metric_diff g hY hw)] at h
  rw [g.symm x (coordField x i x)]
  simp only [smul_eq_mul, act]
  linear_combination h - f x * expression_metric g x X Y (coordField x i)

theorem diff_scalar_on {f : M → ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (hf : ScalarOn M U f) : DiffScalar x f :=
  (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)

theorem curvature_smul_left {f : M → ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (hf : ScalarOn M U f) (hX : VectorFieldOn M U X)
    (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    curvature g (f • X) Y Z x = f x • curvature g X Y Z x := by
  have hE : nabla g (f • X) Z =ᶠ[𝓝 x] f • nabla g X Z := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact nabla_smul_left g (diff_scalar_on ho hy hf) (diff_of_smooth ho hy hX)
      (diff_of_smooth ho hy hZ)
  have a := diff_of_smooth ho hx hX
  have b := diff_of_smooth ho hx hY
  have c := diff_of_smooth ho hx hZ
  have p := diff_scalar_on ho hx hf
  have q : DiffScalar x (act Y f) := diff_scalar_on ho hx (directional_smooth ho hf hY)
  have e := diff_of_smooth ho hx (bracket_smooth ho hX hY)
  have hb : nabla g (bracket (f • X) Y) Z x =
      nabla g (f • bracket X Y - act Y f • X) Z x := by
    apply congrArg (leviCivita g Z x)
    unfold bracket
    rw [mlieBracket_smul_left p a, neg_smul, add_comm, ← sub_eq_add_neg]
    rfl
  unfold curvature
  rw [hb, nabla_sub_left g (p.smul_section e) (q.smul_section a) c,
    nabla_smul_left g p e c, nabla_smul_left g q a c, nabla_congr g Y hE,
    nabla_leibniz g p b (diff_of_smooth ho hx (nabla_smooth g ho hX hZ)),
    nabla_smul_left g p a (diff_of_smooth ho hx (nabla_smooth g ho hY hZ)),
    smul_sub, smul_sub]
  abel

theorem curvature_congr_left (h : X =ᶠ[𝓝 x] W) :
    curvature g X Y Z x = curvature g W Y Z x := by
  have hn : nabla g X Z =ᶠ[𝓝 x] nabla g W Z :=
    h.mono fun y hy => congrArg (leviCivita g Z y) hy
  have hb : bracket X Y x = bracket W Y x := h.mlieBracket_vectorField_eq EventuallyEq.rfl
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·) (congrArg (leviCivita g (nabla g Y Z) x) h.self_of_nhds)
      (nabla_congr g Y hn)) (congrArg (leviCivita g Z x) hb)

set_option maxHeartbeats 900000 in
theorem curvature_pointwise_left (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hW : VectorFieldOn M U W)
    (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) (he : X x = W x) :
    curvature g X Y Z x = curvature g W Y Z x := by
  let t := trivializationAt (Model M) (Tangent M) x
  have ht : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let b := Pi.basisFun ℝ (Fin M.dim)
  let e := t.localFrame b
  let c := t.localFrameCoeff M.model b
  let B := U ∩ t.baseSet
  have hb : IsOpen B := ho.inter t.open_baseSet
  have hp : x ∈ B := ⟨hx, ht⟩
  have hy : VectorFieldOn M B Y := hY.mono Set.inter_subset_left
  have hz : VectorFieldOn M B Z := hZ.mono Set.inter_subset_left
  have expand (P : TangentField M) (hP : VectorFieldOn M U P) :
      curvature g P Y Z x = ∑ i, c i x (P x) • curvature g (e i) Y Z x := by
    let a (i : Fin M.dim) (y : M) := c i y (P y)
    let F (i : Fin M.dim) : TangentField M := a i • e i
    have ha (i) : ScalarOn M B (a i) :=
      contMDiffOn_localFrameCoeff b hb Set.inter_subset_right (hP.mono Set.inter_subset_left) i
    have hE (i) : VectorFieldOn M B (e i) :=
      (t.contMDiffOn_localFrame_baseSet (I := M.model) ∞ b i).mono Set.inter_subset_right
    have hF (i) : VectorFieldOn M B (F i) := (ha i).smul_section (hE i)
    have heq : P =ᶠ[𝓝 x] fun y => ∑ i, F i y :=
      t.eventually_eq_localFrame_sum_coeff_smul b ht
    rw [curvature_congr_left g heq]
    suffices ∀ s : Finset (Fin M.dim), curvature g (fun y => ∑ i ∈ s, F i y) Y Z x =
        ∑ i ∈ s, c i x (P x) • curvature g (e i) Y Z x from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : VectorFieldOn M B (0 : TangentField M) := contMDiffOn_zeroSection _ _
      have h := curvature_add_left g hb hp h0 h0 hy hz
      rw [zero_add] at h
      exact (add_left_cancel (h.symm.trans (add_zero _).symm))
    | insert i s hi ih =>
      have hs : VectorFieldOn M B (fun y => ∑ j ∈ s, F j y) :=
        ContMDiffOn.sum_section fun j _ => hF j
      simp only [Finset.sum_insert hi]
      exact (curvature_add_left g hb hp (hF i) hs hy hz).trans
        (congrArg₂ (· + ·) (curvature_smul_left g hb hp (ha i) (hE i) hy hz) ih)
  rw [expand X hX, expand W hW, he]

theorem field_skew (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X)
    (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    g.g x (curvature g X Y Z x) (W x) = -g.g x (curvature g X Y W x) (Z x) := by
  have h := act_commute ho hx (g.smooth U ho Z W hZ hW) hX hY
  rw [twice_metric g ho hx hX hY hZ hW, twice_metric g ho hx hY hX hZ hW,
    act, compatible M g U ho _ _ _ (bracket_smooth ho hX hY) hZ hW x hx] at h
  simp only [g.symm] at h
  simp only [curvature, map_sub, LinearMap.sub_apply, g.symm]
  linarith only [h]

theorem curvature_pointwise_right (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) (he : Z x = W x) :
    curvature g X Y Z x = curvature g X Y W x := by
  apply metric_ext g
  intro i
  have hi : coordField x i x = basis x i := extend_self x _
  let B := U ∩ (extChartAt M.model x).source
  have hb : IsOpen B := ho.inter (isOpen_extChartAt_source x)
  have hp : x ∈ B := ⟨hx, mem_extChartAt_source x⟩
  have ha : VectorFieldOn M B (coordField x i) :=
    (extend_smooth x (basis x i)).mono Set.inter_subset_right
  have h (P : TangentField M) (hP : VectorFieldOn M U P) :
      g.g x (basis x i) (curvature g X Y P x) =
        -g.g x (curvature g X Y (coordField x i) x) (P x) := by
    rw [g.symm, ← hi]
    exact field_skew g hb hp (hX.mono Set.inter_subset_left) (hY.mono Set.inter_subset_left)
      (hP.mono Set.inter_subset_left) ha
  rw [h Z hZ, h W hW, he]

theorem representsCurvature : Specs.IndexGeometry.GEO12.TensorCalculus.representsCurvature := by
  intro M g U ho X Y Z hX hY hZ x hx w
  let B := U ∩ (extChartAt M.model x).source
  have hb : IsOpen B := ho.inter (isOpen_extChartAt_source x)
  have hp : x ∈ B := ⟨hx, mem_extChartAt_source x⟩
  have he (v : Tangent M x) : VectorFieldOn M B (extend x v) :=
    (extend_smooth x v).mono Set.inter_subset_right
  have a : VectorFieldOn M B X := hX.mono Set.inter_subset_left
  have b : VectorFieldOn M B Y := hY.mono Set.inter_subset_left
  have c : VectorFieldOn M B Z := hZ.mono Set.inter_subset_left
  unfold rm
  rw [curvature_pointwise_left g hb hp (he (X x)) a (he (Y x)) (he (Z x)) (extend_self x _),
    curvature_swap g x X (extend x (Y x)), curvature_pointwise_left g hb hp (he (Y x)) b a
      (he (Z x)) (extend_self x _), curvature_swap g x Y X, neg_neg,
    curvature_pointwise_right g hb hp a b (he (Z x)) c (extend_self x _)]

/-- Lowered derivative in the order ∇ₚ R(u,v,w,z). -/
def rmD (x : M) (p u v w z : Tangent M x) :=
  g.g x (curvatureDerivative g (extend x p) (extend x u) (extend x v) (extend x w) x) z

theorem rmD_expand (p u v w z : Tangent M x) :
    rmD g x p u v w z =
      d (fun y => rm g y (extend x u y) (extend x v y) (extend x w y) (extend x z y)) x p -
      rm g x (leviCivita g (extend x u) x p) v w z -
      rm g x u (leviCivita g (extend x v) x p) w z -
      rm g x u v (leviCivita g (extend x w) x p) z -
      rm g x u v w (leviCivita g (extend x z) x p) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have he : (fun y => rm g y (extend x u y) (extend x v y) (extend x w y) (extend x z y)) =ᶠ[𝓝 x]
      (fun y => g.g y (curvature g (extend x u) (extend x v) (extend x w) y) (extend x z y)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (representsCurvature M g _ ho _ _ _ (extend_smooth x u) (extend_smooth x v)
      (extend_smooth x w) y hy _).symm
  have h := compatible M g _ ho _ _ _ (extend_smooth x p)
    (curvature_smooth g ho (extend_smooth x u) (extend_smooth x v) (extend_smooth x w))
    (extend_smooth x z) x hx
  have hr := representsCurvature M g _ ho
  have e := extend_smooth x
  have n (q) := nabla_smooth g ho (e p) (e q)
  rw [d_congr he]
  unfold rmD curvatureDerivative
  simp only [map_sub, LinearMap.sub_apply]
  rw [hr _ _ _ (e u) (e v) (n w) x hx, hr _ _ _ (n u) (e v) (e w) x hx,
    hr _ _ _ (e u) (n v) (e w) x hx]
  rw [hr _ _ _ (e u) (e v) (e w) x hx] at h
  simp only [nabla, extend_self] at h ⊢
  linarith only [h]

theorem rmD_first (p u v w z : Tangent M x) :
    rmD g x p u v w z = -rmD g x p v u w z := by
  rw [rmD_expand, rmD_expand]
  have h : (fun y => rm g y (extend x u y) (extend x v y) (extend x w y) (extend x z y)) =
      (fun y => -rm g y (extend x v y) (extend x u y) (extend x w y) (extend x z y)) :=
    funext fun y => firstSkew M g y _ _ _ _
  rw [h, d_neg]
  linarith only [firstSkew M g x (leviCivita g (extend x u) x p) v w z,
    firstSkew M g x u (leviCivita g (extend x v) x p) w z,
    firstSkew M g x u v (leviCivita g (extend x w) x p) z,
    firstSkew M g x u v w (leviCivita g (extend x z) x p)]

theorem rmD_last (p u v w z : Tangent M x) :
    rmD g x p u v w z = -rmD g x p u v z w := by
  rw [rmD_expand, rmD_expand]
  have h : (fun y => rm g y (extend x u y) (extend x v y) (extend x w y) (extend x z y)) =
      (fun y => -rm g y (extend x u y) (extend x v y) (extend x z y) (extend x w y)) :=
    funext fun y => lastSkew g _ _ _ _
  rw [h, d_neg]
  linarith only [lastSkew g (leviCivita g (extend x u) x p) v w z,
    lastSkew g u (leviCivita g (extend x v) x p) w z,
    lastSkew g u v (leviCivita g (extend x w) x p) z,
    lastSkew g u v w (leviCivita g (extend x z) x p)]

theorem rmD_pair (p u v w z : Tangent M x) :
    rmD g x p u v w z = rmD g x p w z u v := by
  have h {y : M} := pair_of_last_skew g (x := y) (lastSkew g)
  rw [rmD_expand, rmD_expand]
  simp only [h]
  ring

theorem rmD_bianchi (p u v w z : Tangent M x) :
    rmD g x p u v w z + rmD g x u v p w z + rmD g x v p u w z = 0 := by
  have h := secondBianchi M g _ (isOpen_extChartAt_source x) _ _ _ _ (extend_smooth x p)
    (extend_smooth x u) (extend_smooth x v) (extend_smooth x w) x (mem_extChartAt_source x)
  simpa only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply, rmD]
    using congrArg (fun t => g.g x t z) h

theorem trace_swap (B : Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u v => B v u) = traceMetric g x B := by
  have ht : (gram g x (basis x))⁻¹ᵀ = (gram g x (basis x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact g.symm x _ _
  unfold traceMetric
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (· * B (basis x i) (basis x j))
    (congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i j) ht)

theorem trace_exchange (B : Tangent M x → Tangent M x → Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u v => traceMetric g x (fun a b => B u v a b)) =
    traceMetric g x (fun a b => traceMetric g x (fun u v => B u v a b)) := by
  simp only [traceMetric, Finset.mul_sum]
  conv_lhs => enter [2, i, 2, j]; rw [← Fintype.sum_prod_type']
  conv_rhs => enter [2, i, 2, j]; rw [← Fintype.sum_prod_type']
  conv_lhs => rw [← Fintype.sum_prod_type', Finset.sum_comm]
  conv_rhs => rw [← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem trace_sub (A B : Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u v => A u v - B u v) = traceMetric g x A - traceMetric g x B := by
  simp only [traceMetric, mul_sub, Finset.sum_sub_distrib]

theorem ricciD_symm (p u v : Tangent M x) :
    ricciDerivative g x p u v = ricciDerivative g x p v u := by
  have h {y : M} := ricci_of_last_skew g (x := y) (lastSkew g)
  simp only [ricciDerivative, Transport.DRic, h]
  ring

def tracedRmD (x : M) (p v w : Tangent M x) : ℝ :=
  traceMetric g x (fun u z => rmD g x p u v w z)

set_option maxHeartbeats 1000000 in
theorem tracedRmD_symm (p v w : Tangent M x) :
    tracedRmD g x p v w = tracedRmD g x p w v := by
  unfold tracedRmD
  rw [← trace_swap g (fun u z => rmD g x p u w v z)]
  apply congrArg (traceMetric g x)
  funext u z
  rw [rmD_pair g p u v w z, rmD_first g p w z u v, rmD_last g p z w u v, neg_neg]

set_option maxHeartbeats 1000000 in
theorem contractedRmD (z : Tangent M x) :
    traceMetric g x (fun a b => tracedRmD g x a b z) =
      (1 / 2 : ℝ) * traceMetric g x (tracedRmD g x z) := by
  have h (i l j k : Tangent M x) :
      rmD g x z i j k l = rmD g x i k l z j + rmD g x j i z k l := by
    have h₀ := rmD_bianchi g z i j k l
    rw [rmD_pair g i j z k l, rmD_last g i k l j z, rmD_first g j z i k l] at h₀
    linarith
  have add (A B : Tangent M x → Tangent M x → ℝ) :
      traceMetric g x (fun u v => A u v + B u v) = traceMetric g x A + traceMetric g x B := by
    simp only [traceMetric, mul_add, Finset.sum_add_distrib]
  have t (j k : Tangent M x) : tracedRmD g x z j k =
      traceMetric g x (fun i l => rmD g x i k l z j) + tracedRmD g x j k z := by
    rw [tracedRmD_symm g j k z]
    unfold tracedRmD
    simp only [h, add]
  have u (i l : Tangent M x) :
      traceMetric g x (fun j k => rmD g x i k l z j) = tracedRmD g x i l z :=
    trace_swap g (fun k j => rmD g x i k l z j)
  have e : traceMetric g x (tracedRmD g x z) =
      traceMetric g x (fun a b => tracedRmD g x a b z) +
      traceMetric g x (fun a b => tracedRmD g x a b z) := by
    rw [funext fun j => funext (t j), add, trace_exchange g
      (fun j k i l => rmD g x i k l z j)]
    simp only [u]
  rw [e]
  ring

end IndexGeometry.GEO12.TensorCalculus
open IndexGeometry.GEO12.Geometry
open scoped Manifold ContDiff Matrix Topology
open Filter
noncomputable section
namespace IndexGeometry.GEO12.TensorCalculus
variable {M : Manifold} (g : RiemannianMetric M) {x : M} {U : Set M}

theorem coord_basis (i : Fin M.dim) :
    components x x (basis x i) = Pi.basisFun ℝ (Fin M.dim) i := by
  unfold components
  erw [mfderiv_extChartAt_self]
  rfl

theorem coframe_basis {y : M} (hy : y ∈ (extChartAt M.model x).source) (i j : Fin M.dim) :
    coframe x i y (coordField x j y) = if j = i then 1 else 0 := by
  have h : components x y (coordField x j y) = components x x (basis x j) :=
    ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
  change components x y (coordField x j y) i = _
  rw [h, coord_basis]
  simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]

theorem coframe_smooth (i : Fin M.dim) :
    CovectorFieldOn M (extChartAt M.model x).source (coframe x i) := by
  intro V ho hs X hX y hy
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model x) y :=
    contMDiffAt_extChartAt' (by simpa using hs hy)
  have ht := he.contMDiffAt_tangentMap (X := (⟨y, X y⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  have hc := (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
    (n := ∞)).contMDiffAt.comp y (ht.comp y (hX.contMDiffAt (ho.mem_nhds hy)))
  exact ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp y hc).contMDiffWithinAt

theorem coframe_span {y : M} (hy : y ∈ (extChartAt M.model x).source) (v : Tangent M y) :
    ∑ i, coframe x i y v • coordField x i y = v := by
  let L : Model M →L[ℝ] Tangent M y :=
    (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model x) y).inverse
  have e (i) : coordField x i y = L (Pi.basisFun ℝ (Fin M.dim) i) := by
    unfold coordField extend
    rw [coord_basis]
    rfl
  simp only [e, ← map_smul, ← map_sum]
  change L (∑ i, components x y v i • Pi.basisFun ℝ (Fin M.dim) i) = v
  have h := (Pi.basisFun ℝ (Fin M.dim)).sum_repr (components x y v)
  simp only [Pi.basisFun_repr] at h
  rw [h]
  exact (isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mpr rfl

theorem coframe_center (i : Fin M.dim) (v : Tangent M x) :
    coframe x i x v = (basis x).coord i v := by
  have h : coframe x i x = (basis x).coord i := by
    apply (basis x).ext
    intro j
    have he := coframe_basis (mem_extChartAt_source (I := M.model) x) i j
    simp only [coordField, extend_self] at he
    simpa [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm] using he
  rw [h]

theorem coord_inverse (v : Tangent M x) (i : Fin M.dim) :
    (basis x).coord i v = ∑ j, (gram g x (basis x))⁻¹ i j * g.g x v (basis x j) := by
  have he : sharp g x (g.g x v) = v := by
    apply metric_ext g
    intro j
    rw [sharp_basis, g.symm x v]
  conv_lhs => rw [← he]
  simp [sharp, map_sum, map_smul, Module.Basis.coord_apply, Finsupp.single_apply]

theorem trace_chart {y : M} (hy : y ∈ (extChartAt M.model x).source)
    (A : Tangent M y →ₗ[ℝ] Tangent M y) :
    traceMetric g y (fun u z => g.g y (A u) z) =
      ∑ i, coframe x i y (A (coordField x i y)) := by
  have h (i) : coframe x i y (A (coordField x i y)) =
      ∑ j, (basis y).coord j (coordField x i y) * coframe x i y (A (basis y j)) := by
    conv_lhs => rw [← (basis y).sum_repr (coordField x i y)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, (gram g y (basis y))⁻¹ i j * g.g y (A (basis y i)) (basis y j)) = _
  rw [← coord_inverse]
  conv_lhs => rw [← coframe_span hy (A (basis y i))]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

abbrev BilinearField (M : Manifold) := ∀ y : M, Tangent M y →ₗ[ℝ] Cotangent M y
abbrev EndField (M : Manifold) := ∀ y : M, Tangent M y →ₗ[ℝ] Tangent M y

def bilinearOn (U : Set M) (B : BilinearField M) :=
  ∀ V : Set M, IsOpen V → V ⊆ U → ∀ Y Z : TangentField M, VectorFieldOn M V Y →
    VectorFieldOn M V Z → ScalarOn M V (fun y => B y (Y y) (Z y))

def raiseEnd (B : BilinearField M) : EndField M := fun y => {
  toFun := fun v => sharp g y (B y v)
  map_add' := by
    intro v w
    apply metric_ext g
    intro i
    rw [map_add (g.g y _), metricDual M, metricDual M, metricDual M, map_add]
    rfl
  map_smul' := by
    intro c v
    apply metric_ext g
    intro i
    rw [map_smul (g.g y _), metricDual M, metricDual M, map_smul]
    rfl }

theorem raise_pair (B : BilinearField M) (y : M) (v w : Tangent M y) :
    g.g y (raiseEnd g B y v) w = B y v w := by
  rw [g.symm]
  exact metricDual M g y (B y v) w

theorem raise_smooth (B : BilinearField M) (ho : IsOpen U) (hb : bilinearOn U B)
    {Y : TangentField M} (hY : VectorFieldOn M U Y) :
    VectorFieldOn M U (fun y => raiseEnd g B y (Y y)) := by
  apply smooth_of_metric g ho
  intro V hv hs Z hz
  apply (hb V hv hs _ _ (hY.mono hs) hz).congr
  intro y _
  rw [g.symm, raise_pair]

def contraction (B : BilinearField M) (y : M) := traceMetric g y (fun u z => B y u z)

theorem contraction_chart (B : BilinearField M) {y : M}
    (hy : y ∈ (extChartAt M.model x).source) :
    contraction g B y = ∑ i, coframe x i y (raiseEnd g B y (coordField x i y)) := by
  simpa only [raise_pair, contraction] using trace_chart g hy (raiseEnd g B y)

theorem contraction_smooth (B : BilinearField M) (ho : IsOpen U) (hb : bilinearOn U B) :
    ScalarOn M U (contraction g B) := by
  intro x hx
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have hb' : bilinearOn V B := fun W hw hs => hb W hw (hs.trans Set.inter_subset_left)
  have hi (i : Fin M.dim) : ScalarOn M V
      (fun y => coframe x i y (raiseEnd g B y (coordField x i y))) :=
    coframe_smooth i V hv Set.inter_subset_right _
      (raise_smooth g B hv hb' ((extend_smooth x (basis x i)).mono Set.inter_subset_right))
  have he : contraction g B =ᶠ[𝓝 x] fun y =>
      ∑ i, coframe x i y (raiseEnd g B y (coordField x i y)) :=
    eventuallyEq_of_mem (hv.mem_nhds hm) (fun _ hy => contraction_chart g B hy.2)
  apply ContMDiffAt.contMDiffWithinAt
  exact (ContMDiffAt.sum fun i _ => (hi i).contMDiffAt
    (hv.mem_nhds hm)).congr_of_eventuallyEq he

theorem covectorD_coframe (p : Tangent M x) (i j : Fin M.dim) :
    covectorD g (extend x p) (coframe x i) x (basis x j) =
      -coframe x i x (leviCivita g (coordField x j) x p) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have h := covectorD_eval g ho hx (coframe_smooth i)
    (extend_smooth x p) (extend_smooth x (basis x j))
  have he : (fun y => coframe x i y (coordField x j y)) =ᶠ[𝓝 x]
      (fun _ => if j = i then (1 : ℝ) else 0) :=
    eventuallyEq_of_mem (ho.mem_nhds hx) (fun _ hy => coframe_basis hy i j)
  unfold dualD nabla at h
  simp only [extend_self] at h
  unfold coordField at he ⊢
  rw [d_congr he] at h
  have h0 (r : ℝ) : d (fun _ : M => r) x p = 0 := by
    simp only [d, mfderiv_const]
    rfl
  rwa [h0, zero_sub] at h

theorem frame_cancellation (p : Tangent M x) (A : Tangent M x →ₗ[ℝ] Tangent M x) :
    (∑ i, covectorD g (extend x p) (coframe x i) x (A (basis x i))) =
      -∑ i, coframe x i x (A (leviCivita g (coordField x i) x p)) := by
  have h (i) :
      covectorD g (extend x p) (coframe x i) x (A (basis x i)) =
        ∑ j, coframe x j x (A (basis x i)) *
          (-coframe x i x (leviCivita g (coordField x j) x p)) := by
    conv_lhs => rw [← (basis x).sum_repr (A (basis x i))]
    simp only [map_sum, map_smul, smul_eq_mul, covectorD_coframe, coframe_center,
      Module.Basis.coord_apply]
  simp_rw [h]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← (basis x).sum_repr (leviCivita g (coordField x j) x p)]
  simp only [map_sum, map_smul, smul_eq_mul, coframe_center, Module.Basis.coord_apply,
    neg_mul, Finset.sum_neg_distrib, mul_comm]

def bilinearD (B : BilinearField M) (x : M) (p u v : Tangent M x) :=
  d (fun y => B y (extend x u y) (extend x v y)) x p -
    B x (leviCivita g (extend x u) x p) v -
    B x u (leviCivita g (extend x v) x p)

theorem bilinearD_end (B : BilinearField M) (ho : IsOpen U) (hx : x ∈ U)
    (hb : bilinearOn U B) (p u v : Tangent M x) :
    bilinearD g B x p u v =
      g.g x (leviCivita g (fun y => raiseEnd g B y (extend x u y)) x p -
        raiseEnd g B x (leviCivita g (extend x u) x p)) v := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have hb' : bilinearOn V B := fun W hw hs => hb W hw (hs.trans Set.inter_subset_left)
  have e (z) : VectorFieldOn M V (extend x z) := (extend_smooth x z).mono Set.inter_subset_right
  have h := compatible M g V hv _ _ _ (e p) (raise_smooth g B hv hb' (e u)) (e v) x hm
  simp only [nabla, extend_self, raise_pair] at h
  rw [bilinearD, map_sub, LinearMap.sub_apply, raise_pair]
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem contraction_derivative (B : BilinearField M) (ho : IsOpen U) (hx : x ∈ U)
    (hb : bilinearOn U B) (p : Tangent M x) :
    d (contraction g B) x p = traceMetric g x (bilinearD g B x p) := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have hb' : bilinearOn V B := fun W hw hs => hb W hw (hs.trans Set.inter_subset_left)
  let A := raiseEnd g B
  let F := fun (i : Fin M.dim) y => A y (coordField x i y)
  let f := fun (i : Fin M.dim) y => coframe x i y (F i y)
  have hF (i) : VectorFieldOn M V (F i) :=
    raise_smooth g B hv hb' ((extend_smooth x (basis x i)).mono Set.inter_subset_right)
  have hf (i) : DiffScalar x (f i) := diff_scalar_on hv hm
    (coframe_smooth i V hv Set.inter_subset_right (F i) (hF i))
  have he : contraction g B =ᶠ[𝓝 x] fun y => ∑ i, f i y :=
    eventuallyEq_of_mem (hv.mem_nhds hm) (fun _ hy => contraction_chart g B hy.2)
  have hd (i) : d (f i) x p =
      covectorD g (extend x p) (coframe x i) x (A x (basis x i)) +
      coframe x i x (leviCivita g (F i) x p) := by
    have ha : CovectorFieldOn M V (coframe x i) :=
      fun W hw hs => coframe_smooth i W hw (hs.trans Set.inter_subset_right)
    have h := covectorD_eval g hv hm ha ((extend_smooth x p).mono Set.inter_subset_right) (hF i)
    have hi : F i x = A x (basis x i) := by simp only [F, coordField, extend_self]
    unfold dualD nabla at h
    simp only [hi, extend_self] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  rw [d_congr he, d_sum Finset.univ f hf]
  simp_rw [hd]
  rw [Finset.sum_add_distrib, frame_cancellation, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  unfold traceMetric
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_sub, coframe_center, coord_inverse g]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·)
    (bilinearD_end g B ho hx hb p (basis x i) (basis x j)).symm

theorem rm_add (u t v w z : Tangent M x) :
    rm g x (u + t) v w z = rm g x u v w z + rm g x t v w z := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have h := representsCurvature M g _ ho _ _ _ ((extend_smooth x u).add_section (extend_smooth x t))
    (extend_smooth x v) (extend_smooth x w) x hx z
  rw [curvature_add_left g ho hx (extend_smooth x u) (extend_smooth x t)
    (extend_smooth x v) (extend_smooth x w)] at h
  simp only [Pi.add_apply, extend_self, map_add, LinearMap.add_apply] at h
  exact h.symm

theorem rm_smul (c : ℝ) (u v w z : Tangent M x) :
    rm g x (c • u) v w z = c * rm g x u v w z := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hc : ScalarOn M (extChartAt M.model x).source (fun _ => c) := contMDiffOn_const
  have h := representsCurvature M g _ ho _ _ _ (hc.smul_section (extend_smooth x u))
    (extend_smooth x v) (extend_smooth x w) x hx z
  rw [curvature_smul_left g ho hx hc (extend_smooth x u)
    (extend_smooth x v) (extend_smooth x w)] at h
  simp only [Pi.smul_apply', extend_self, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact h.symm

def curvatureSlice (Y Z : TangentField M) : BilinearField M := fun y => {
  toFun := fun v => g.g y (curvature g (extend y v) (extend y (Y y)) (extend y (Z y)) y)
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro z
    exact rm_add g a b (Y y) (Z y) z
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro z
    exact rm_smul g c a (Y y) (Z y) z }

theorem slice_smooth {Y Z : TangentField M}
    (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    bilinearOn U (curvatureSlice g Y Z) := by
  intro V hv hs A B ha hb
  apply (g.smooth V hv _ _ (curvature_smooth g hv ha (hY.mono hs) (hZ.mono hs)) hb).congr
  intro y hy
  exact (representsCurvature M g V hv _ _ _ ha (hY.mono hs) (hZ.mono hs) y hy (B y)).symm

theorem ricci_add (u t v : Tangent M x) :
    ricci g x (u + t) v = ricci g x u v + ricci g x t v := by
  have h (a b : Tangent M x) :
      rm g x a (u + t) v b = rm g x a u v b + rm g x a t v b := by
    rw [firstSkew M g x a (u + t), firstSkew M g x a u, firstSkew M g x a t, rm_add]
    ring
  simp only [ricci, traceMetric, h, mul_add, Finset.sum_add_distrib]

theorem ricci_smul (c : ℝ) (u v : Tangent M x) :
    ricci g x (c • u) v = c * ricci g x u v := by
  have h (a b : Tangent M x) :
      rm g x a (c • u) v b = c * rm g x a u v b := by
    rw [firstSkew M g x a (c • u), firstSkew M g x a u, rm_smul]
    ring
  simp only [ricci, traceMetric, h, Finset.mul_sum, mul_left_comm]

def ricciForm : BilinearField M := fun y => {
  toFun := fun u => {
    toFun := ricci g y u
    map_add' := by
      intro v w
      have h := ricci_of_last_skew g (x := y) (lastSkew g)
      rw [h u (v + w), h u v, h u w, ricci_add]
    map_smul' := by
      intro c v
      have h := ricci_of_last_skew g (x := y) (lastSkew g)
      rw [h u (c • v), h u v, ricci_smul]
      rfl }
  map_add' := by
    intro a b
    exact LinearMap.ext (ricci_add g a b)
  map_smul' := by
    intro c a
    exact LinearMap.ext (ricci_smul g c a) }

theorem ricciForm_smooth : bilinearOn U (ricciForm (M := M) g) := by
  intro V hv _ Y Z hy hz
  exact contraction_smooth g _ hv (slice_smooth g hy hz)

theorem ricciDerivative_eq (p v w : Tangent M x) :
    ricciDerivative g x p v w = tracedRmD g x p v w := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  let B := curvatureSlice g (extend x v) (extend x w)
  have h := contraction_derivative g B ho hx (slice_smooth g (extend_smooth x v)
    (extend_smooth x w)) p
  change d (contraction g B) x p - _ - _ = _
  rw [h]
  unfold ricci tracedRmD
  rw [← trace_sub, ← trace_sub]
  apply congrArg (traceMetric g x)
  funext u z
  rw [rmD_expand]
  change d (fun y => rm g y (extend x u y) (extend x v y) (extend x w y) (extend x z y)) x p -
    rm g x (leviCivita g (extend x u) x p) (extend x v x) (extend x w x) z -
    rm g x u (extend x v x) (extend x w x) (leviCivita g (extend x z) x p) -
    rm g x u (leviCivita g (extend x v) x p) w z -
    rm g x u v (leviCivita g (extend x w) x p) z = _
  rw [extend_self, extend_self]
  ring

theorem scalarDerivative_eq (p : Tangent M x) :
    d (scalar g) x p = traceMetric g x (tracedRmD g x p) := by
  have h := contraction_derivative g (ricciForm g) isOpen_univ (Set.mem_univ x)
    (ricciForm_smooth g) p
  refine h.trans (congrArg (traceMetric g x) ?_)
  exact funext fun v => funext fun w => ricciDerivative_eq g p v w

theorem contractedBianchi : Specs.IndexGeometry.GEO12.TensorCalculus.contractedBianchi := by
  intro M g x z
  simp only [ricciDerivative_eq, scalarDerivative_eq]
  exact contractedRmD g z

end IndexGeometry.GEO12.TensorCalculus

open IndexGeometry.GEO12.Geometry
open scoped Manifold ContDiff Topology
open Filter Set
noncomputable section
namespace IndexGeometry.GEO12.TensorCalculus
variable {M N : Manifold} (f : M → N)
variable {f} {U : Set M} {V : Set N} {x : M} {S T : Along f} {X Y : TangentField M}
  (h : RiemannianMetric N)

theorem patch_open (hf : Smooth M N f) (a : N) : IsOpen (patch f a) :=
  (isOpen_extChartAt_source a).preimage hf.continuous

theorem patch_self (f : M → N) (x : M) : x ∈ patch f (f x) := mem_extChartAt_source _

theorem coeff_diff (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hs : AlongOn f U S) (i : Fin N.dim) : DiffScalar x (coeff f S (f x) i) :=
  diff_scalar_on (ho.inter (patch_open hf _)) ⟨hx, patch_self f x⟩ (hs _ _)

theorem coframe_alongD (X : TangentField M) (S : Along f) (x : M) (i : Fin N.dim) :
    coframe (f x) i (f x) (alongD f h X S x) =
      d (coeff f S (f x) i) x (X x) -
      covectorD h (extend (f x) (push f X x)) (coframe (f x) i) (f x) (S x) := by
  simp [alongD, coframe_center, Module.Basis.coord_apply, Finsupp.single_apply]

theorem coframe_ext {a : N} {u v : Tangent N a}
    (he : ∀ i, coframe a i a u = coframe a i a v) : u = v := by
  rw [← coframe_span (mem_extChartAt_source a) u, ← coframe_span (mem_extChartAt_source a) v]
  simp only [he]

theorem alongD_congr (X : TangentField M) (he : S =ᶠ[𝓝 x] T) :
    alongD f h X S x = alongD f h X T x := by
  apply coframe_ext
  intro i
  have hc : coeff f S (f x) i =ᶠ[𝓝 x] coeff f T (f x) i :=
    he.mono fun y hy => congrArg (coframe (f x) i (f y)) hy
  rw [coframe_alongD, coframe_alongD, d_congr hc, he.self_of_nhds]

theorem alongD_pull (hf : Smooth M N f) (hv : IsOpen V) (hx : f x ∈ V)
    {Z : TangentField N} (hz : VectorFieldOn N V Z) (X : TangentField M) :
    alongD f h X (pull f Z) x = leviCivita h Z (f x) (push f X x) := by
  apply coframe_ext
  intro i
  let W := V ∩ (extChartAt N.model (f x)).source
  have hw : IsOpen W := hv.inter (isOpen_extChartAt_source _)
  have hp : f x ∈ W := ⟨hx, mem_extChartAt_source _⟩
  have ha : CovectorFieldOn N W (coframe (f x) i) :=
    fun B hb hs => coframe_smooth i B hb (hs.trans inter_subset_right)
  have hz' : VectorFieldOn N W Z := hz.mono inter_subset_left
  have he := covectorD_eval h hw hp ha
    ((extend_smooth (f x) (push f X x)).mono inter_subset_right) hz'
  simp only [dualD, nabla, extend_self] at he
  have hd := diff_scalar_on hw hp (ha W hw (Subset.rfl) Z hz')
  have hc : d (coeff f (pull f Z) (f x) i) x (X x) =
      d (fun y => coframe (f x) i y (Z y)) (f x) (push f X x) :=
    mfderiv_comp_apply x hd (hf.mdifferentiable (by simp) x) (X x)
  rw [coframe_alongD, hc]
  unfold pull Transport.pulled
  rw [he, sub_sub_cancel]

theorem AlongOn.mono {B : Set M} (hs : AlongOn f U S) (hb : B ⊆ U) : AlongOn f B S :=
  fun a i => (hs a i).mono (inter_subset_inter_left_or_right hb)
  where inter_subset_inter_left_or_right {B U C : Set M} (h : B ⊆ U) : B ∩ C ⊆ U ∩ C :=
          fun _ h' => ⟨h h'.1, h'.2⟩

theorem AlongOn.add (hs : AlongOn f U S) (ht : AlongOn f U T) : AlongOn f U (S + T) := by
  intro a i
  apply ((hs a i).add (ht a i)).congr
  intro y _
  exact map_add (coframe a i (f y)) _ _

theorem AlongOn.smul {r : M → ℝ} (hs : AlongOn f U S) (hr : ScalarOn M U r) :
    AlongOn f U (r • S) := by
  intro a i
  apply ((hr.mono inter_subset_left).mul (hs a i)).congr
  intro y _
  exact map_smul (coframe a i (f y)) _ _

theorem along_zero (f : M → N) (U : Set M) : AlongOn f U 0 := by
  intro a i
  apply (contMDiffOn_const (c := (0 : ℝ))).congr
  exact fun y _ => map_zero (coframe a i (f y))

theorem along_pull (hf : Smooth M N f) (hv : IsOpen V) (hu : MapsTo f U V)
    {Z : TangentField N} (hz : VectorFieldOn N V Z) : AlongOn f U (pull f Z) := by
  intro a i
  exact (coframe_smooth i _ (hv.inter (isOpen_extChartAt_source a)) inter_subset_right Z
    (hz.mono inter_subset_left)).comp hf.contMDiffOn (fun _ hy => ⟨hu hy.1,hy.2⟩)

theorem alongD_add (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hs : AlongOn f U S) (ht : AlongOn f U T) (X : TangentField M) :
    alongD f h X (S + T) x = alongD f h X S x + alongD f h X T x := by
  apply coframe_ext
  intro i
  have e : coeff f (S + T) (f x) i = fun y => coeff f S (f x) i y + coeff f T (f x) i y :=
    funext fun y => map_add (coframe (f x) i (f y)) _ _
  rw [map_add, coframe_alongD, coframe_alongD, coframe_alongD, e,
    d_add (coeff_diff hf ho hx hs i) (coeff_diff hf ho hx ht i), Pi.add_apply, map_add]
  ring

theorem alongD_smul (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    {r : M → ℝ} (hr : ScalarOn M U r) (hs : AlongOn f U S) (X : TangentField M) :
    alongD f h X (r • S) x = act X r x • S x + r x • alongD f h X S x := by
  apply coframe_ext
  intro i
  have e : coeff f (r • S) (f x) i = fun y => r y * coeff f S (f x) i y :=
    funext fun y => map_smul (coframe (f x) i (f y)) _ _
  rw [map_add, map_smul, map_smul, coframe_alongD, coframe_alongD, e,
    d_mul (diff_scalar_on ho hx hr) (coeff_diff hf ho hx hs i), Pi.smul_apply', map_smul]
  simp only [smul_eq_mul, act, coeff]
  ring

theorem alongD_zero (f : M → N) (X : TangentField M) (x : M) :
    alongD f h X 0 x = 0 := by
  apply coframe_ext
  intro i
  rw [coframe_alongD]
  have he : coeff f 0 (f x) i = fun _ => 0 := funext fun y => map_zero (coframe (f x) i (f y))
  rw [he, map_zero, Pi.zero_apply, map_zero, sub_zero]
  simp only [d, mfderiv_const]
  rfl

theorem along_sum {ι : Type} (s : Finset ι) (F : ι → Along f) (hs : ∀ i, AlongOn f U (F i)) :
    AlongOn f U (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact along_zero _ _
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (hs i).add ih

theorem alongD_sum {ι : Type} (s : Finset ι) (F : ι → Along f)
    (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hs : ∀ i, AlongOn f U (F i)) (X : TangentField M) :
    alongD f h X (∑ i ∈ s, F i) x = ∑ i ∈ s, alongD f h X (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact alongD_zero h f X x
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      alongD_add h hf ho hx (hs i) (along_sum s F hs), ih]

def chartComp (f : M → N) (a : N) (i : Fin N.dim) (x : M) :=
  extChartAt N.model a (f x) i

theorem chartComp_smooth (hf : Smooth M N f) (a : N) (i : Fin N.dim) :
    ScalarOn M (patch f a) (chartComp f a i) := by
  intro x hx
  have he : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) (f x) :=
    contMDiffAt_extChartAt' (by simpa [patch] using hx)
  exact ((ContinuousLinearMap.proj i : Model N →L[ℝ] ℝ).contMDiff.contMDiffAt.comp x
    (he.comp x (hf x))).contMDiffWithinAt

theorem coeff_push (hf : Smooth M N f) {a : N} (hx : x ∈ patch f a)
    (X : TangentField M) (i : Fin N.dim) :
    coeff f (push f X) a i x = act X (chartComp f a i) x := by
  let π : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : MDifferentiableAt N.model 𝓘(ℝ, Model N) (extChartAt N.model a) (f x) :=
    mdifferentiableAt_extChartAt (by simpa [patch] using hx)
  have ha := hf.mdifferentiable (by simp) x
  have hp : MDifferentiableAt 𝓘(ℝ, Model N) 𝓘(ℝ, ℝ) π (extChartAt N.model a (f x)) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  change _ = mfderiv M.model 𝓘(ℝ, ℝ) (π ∘ (extChartAt N.model a) ∘ f) x (X x)
  rw [mfderiv_comp_apply x hp (he.comp x ha), mfderiv_comp_apply x he ha,
    mfderiv_eq_fderiv, π.fderiv]
  rfl

theorem along_push (hf : Smooth M N f) (ho : IsOpen U) (hX : VectorFieldOn M U X) :
    AlongOn f U (push f X) := by
  intro a i
  apply (directional_smooth (ho.inter (patch_open hf a))
    ((chartComp_smooth hf a i).mono inter_subset_right) (hX.mono inter_subset_left)).congr
  exact fun y hy => coeff_push hf hy.2 X i

def leviLinear {a : N} {Z : TangentField N} (hz : DiffField a Z) :
    Tangent N a →ₗ[ℝ] Tangent N a where
  toFun := leviCivita h Z a
  map_add' u v := by
    have he := nabla_add_left h (diff_extend u) (diff_extend v) hz
    simpa only [nabla, Pi.add_apply, extend_self] using he
  map_smul' r v := by
    have hc : DiffScalar a (fun _ => r) := mdifferentiableAt_const
    have he := nabla_smul_left h hc (diff_extend v) hz
    simpa only [nabla, Pi.smul_apply', extend_self, RingHom.id_apply] using he

theorem along_expansion {a : N} (hx : x ∈ patch f a) (S : Along f) :
    S x = ∑ i, coeff f S a i x • pull f (coordField a i) x :=
  (coframe_span hx (S x)).symm

theorem alongD_pull_expansion (hf : Smooth M N f) (hv : IsOpen V) (hx : f x ∈ V)
    {a : N} (ha : x ∈ patch f a) {Z : TangentField N}
    (hz : VectorFieldOn N V Z) (X : TangentField M) :
    alongD f h X (pull f Z) x =
      ∑ i, coeff f (push f X) a i x • pull f (nabla h (coordField a i) Z) x := by
  rw [alongD_pull h hf hv hx hz]
  let L := leviLinear h (diff_of_smooth hv hx hz)
  change L (push f X x) = _
  conv_lhs => rw [along_expansion ha (push f X)]
  simp only [map_sum, map_smul]
  rfl

theorem alongD_pull_smooth (hf : Smooth M N f) (ho : IsOpen U) (hv : IsOpen V)
    (hu : MapsTo f U V) {Z : TangentField N} (hz : VectorFieldOn N V Z)
    (hX : VectorFieldOn M U X) : AlongOn f U (alongD f h X (pull f Z)) := by
  intro a i
  let B := U ∩ patch f a
  let W := V ∩ (extChartAt N.model a).source
  have hw : IsOpen W := hv.inter (isOpen_extChartAt_source _)
  have hm : MapsTo f B W := fun _ hy => ⟨hu hy.1, hy.2⟩
  have hb : IsOpen B := ho.inter (patch_open hf a)
  let A (j) := coeff f (push f X) a j • pull f (nabla h (coordField a j) Z)
  have ha (j) : AlongOn f B (A j) :=
    (along_pull hf hw hm (nabla_smooth h hw ((extend_smooth a (basis a j)).mono
      inter_subset_right) (hz.mono inter_subset_left))).smul (along_push hf ho hX a j)
  have hi := along_sum Finset.univ A ha a i
  apply (hi.mono (show B ⊆ B ∩ patch f a from fun _ hy => ⟨hy, hy.2⟩)).congr
  intro y hy
  apply congrArg (coframe a i (f y))
  rw [alongD_pull_expansion h hf hv (hu hy.1) hy.2 hz, Finset.sum_apply]
  rfl

theorem alongD_sum_smul {ι : Type} [Fintype ι] (hf : Smooth M N f) (ho : IsOpen U)
    (hx : x ∈ U) (r : ι → M → ℝ) (F : ι → Along f)
    (hr : ∀ i, ScalarOn M U (r i)) (hs : ∀ i, AlongOn f U (F i))
    (he : S =ᶠ[𝓝 x] ∑ i, r i • F i) (X : TangentField M) :
    alongD f h X S x = ∑ i, (act X (r i) x • F i x + r i x • alongD f h X (F i) x) := by
  erw [alongD_congr h X he, alongD_sum h _ _ hf ho hx (fun i => (hs i).smul (hr i))]
  exact Finset.sum_congr rfl fun i _ => alongD_smul h hf ho hx (hr i) (hs i) X

theorem alongD_expand (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hs : AlongOn f U S) {a : N} (ha : x ∈ patch f a) (X : TangentField M) :
    alongD f h X S x = ∑ i, (act X (coeff f S a i) x • pull f (coordField a i) x +
      coeff f S a i x • alongD f h X (pull f (coordField a i)) x) := by
  apply alongD_sum_smul h hf (ho.inter (patch_open hf a)) ⟨hx,ha⟩ _ _ (hs a)
  · exact fun i => along_pull hf (isOpen_extChartAt_source a) (fun _ hy => hy.2)
      (extend_smooth a (basis a i))
  filter_upwards [(patch_open hf a).mem_nhds ha] with y hy
  erw [Finset.sum_apply]
  exact along_expansion hy S

theorem alongD_smooth (hf : Smooth M N f) (ho : IsOpen U) (hX : VectorFieldOn M U X)
    (hs : AlongOn f U S) : AlongOn f U (alongD f h X S) := by
  intro a i
  let B := U ∩ patch f a
  have hb : IsOpen B := ho.inter (patch_open hf _)
  have hp : MapsTo f B (extChartAt N.model a).source := fun _ hy => hy.2
  have hx : VectorFieldOn M B X := hX.mono inter_subset_left
  let R := coeff f S a
  let E (j) := pull f (coordField a j)
  let A (j) : Along f := act X (R j) • E j + R j • alongD f h X (E j)
  have ha (j) : AlongOn f B (A j) :=
    ((along_pull hf (isOpen_extChartAt_source a) hp (extend_smooth a (basis a j))).smul
      (directional_smooth hb (hs a j) hx)).add
      ((alongD_pull_smooth h hf hb (isOpen_extChartAt_source a) hp
        (extend_smooth a (basis a j)) hx).smul (hs a j))
  have hi := along_sum Finset.univ A ha a i
  apply (hi.mono (show B ⊆ B ∩ patch f a from fun _ hy => ⟨hy,hy.2⟩)).congr
  intro y hy
  apply congrArg (coframe a i (f y))
  rw [alongD_expand h hf ho hy.1 hs hy.2, Finset.sum_apply]
  rfl

theorem coeff_bracket (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    {a : N} (ha : x ∈ patch f a) (i : Fin N.dim) :
    act X (coeff f (push f Y) a i) x - act Y (coeff f (push f X) a i) x =
      coeff f (push f (bracket X Y)) a i x := by
  have he (Z : TangentField M) :
      coeff f (push f Z) a i =ᶠ[𝓝 x] act Z (chartComp f a i) :=
    eventuallyEq_of_mem ((patch_open hf a).mem_nhds ha) fun _ hy => coeff_push hf hy Z i
  rw [act, act, d_congr (he Y), d_congr (he X), (he (bracket X Y)).self_of_nhds]
  exact act_commute (ho.inter (patch_open hf a)) ⟨hx,ha⟩
    ((chartComp_smooth hf a i).mono inter_subset_right)
    (hX.mono inter_subset_left) (hY.mono inter_subset_left)

theorem along_torsion (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    alongD f h X (push f Y) x - alongD f h Y (push f X) x = push f (bracket X Y) x := by
  have ha := patch_self f x
  have hv := isOpen_extChartAt_source (I := N.model) (f x)
  have hy := mem_extChartAt_source (I := N.model) (f x)
  let E := coordField (f x)
  have H (P Q : TangentField M) (hq : VectorFieldOn M U Q) :
      alongD f h P (push f Q) x =
        (∑ i, act P (coeff f (push f Q) (f x) i) x • E i (f x)) +
        ∑ i, ∑ j, coeff f (push f Q) (f x) i x • coeff f (push f P) (f x) j x •
          nabla h (E j) (E i) (f x) := by
    rw [alongD_expand h hf ho hx (along_push hf ho hq) ha, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [alongD_pull_expansion h hf hv hy ha (extend_smooth (f x) (basis (f x) i)), Finset.smul_sum]
    rfl
  have hh (i j) : nabla h (E i) (E j) (f x) = nabla h (E j) (E i) (f x) :=
    (coordinate_nabla_swap h (basis (f x) i) (basis (f x) j)).self_of_nhds
  rw [H X Y hY, H Y X hX, add_sub_add_comm, ← Finset.sum_sub_distrib]
  have he : (∑ i, ∑ j, coeff f (push f Y) (f x) i x • coeff f (push f X) (f x) j x •
      nabla h (E j) (E i) (f x)) =
      ∑ i, ∑ j, coeff f (push f X) (f x) i x • coeff f (push f Y) (f x) j x •
        nabla h (E j) (E i) (f x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hh i j, smul_comm]
  rw [he, sub_self, add_zero]
  refine Eq.trans ?_ (along_expansion ha (push f (bracket X Y))).symm
  exact Finset.sum_congr rfl fun i _ => by
    rw [← sub_smul, coeff_bracket hf ho hx hX hY ha]; rfl

theorem alongR_sum_smul {ι : Type} [Fintype ι] (hf : Smooth M N f) (ho : IsOpen U)
    (hx : x ∈ U) (r : ι → M → ℝ) (F : ι → Along f)
    (hr : ∀ i, ScalarOn M U (r i)) (hs : ∀ i, AlongOn f U (F i))
    (he : S =ᶠ[𝓝 x] ∑ i, r i • F i) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    alongCurvature f h X Y S x = ∑ i, r i x • alongCurvature f h X Y (F i) x := by
  have H (P Q : TangentField M) (hq : VectorFieldOn M U Q) :
      alongD f h P (alongD f h Q S) x =
        ∑ i, (act P (act Q (r i)) x • F i x + act Q (r i) x • alongD f h P (F i) x +
          (act P (r i) x • alongD f h Q (F i) x + r i x • alongD f h P (alongD f h Q (F i)) x)) := by
    let A (i) : Along f := act Q (r i) • F i
    let B (i) : Along f := r i • alongD f h Q (F i)
    have ha (i) : ScalarOn M U (act Q (r i)) := directional_smooth ho (hr i) hq
    have hb (i) := alongD_smooth h hf ho hq (hs i)
    have hA (i) : AlongOn f U (A i) := (hs i).smul (ha i)
    have hB (i) : AlongOn f U (B i) := (hb i).smul (hr i)
    have e : alongD f h Q S =ᶠ[𝓝 x] ∑ i, (A i + B i) := by
      filter_upwards [ho.mem_nhds hx, he.eventuallyEq_nhds] with y hy hey
      erw [alongD_sum_smul h hf ho hy r F hr hs hey, Finset.sum_apply]
      rfl
    erw [alongD_congr h P e, alongD_sum h _ _ hf ho hx (fun i => (hA i).add (hB i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [alongD_add h hf ho hx (hA i) (hB i)]
    exact congrArg₂ (· + ·) (alongD_smul h hf ho hx (ha i) (hs i) P)
      (alongD_smul h hf ho hx (hr i) (hb i) P)
  simp only [alongCurvature, Pi.sub_apply]
  rw [H X Y hY, H Y X hX, alongD_sum_smul h hf ho hx r F hr hs he,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← act_commute ho hx (hr i) hX hY, sub_smul, smul_sub, smul_sub]
  abel

theorem twice_pull (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hv : IsOpen V) (hy : f x ∈ V) {Z : TangentField N} (hz : VectorFieldOn N V Z)
    (X : TangentField M) (hY : VectorFieldOn M U Y) :
    let a := f x
    let E := coordField a
    alongD f h X (alongD f h Y (pull f Z)) x =
      (∑ i, act X (coeff f (push f Y) a i) x • nabla h (E i) Z a) +
      ∑ i, ∑ j, coeff f (push f Y) a i x • coeff f (push f X) a j x •
        nabla h (E j) (nabla h (E i) Z) a := by
  let a := f x
  let W := V ∩ (extChartAt N.model a).source
  let B := (U ∩ patch f a) ∩ f ⁻¹' V
  have hw : IsOpen W := hv.inter (isOpen_extChartAt_source a)
  have hb : IsOpen B := (ho.inter (patch_open hf a)).inter (hv.preimage hf.continuous)
  have hp : x ∈ B := ⟨⟨hx,patch_self f x⟩,hy⟩
  have hm : MapsTo f B W := fun _ hy => ⟨hy.2,hy.1.2⟩
  have hn (i) : VectorFieldOn N W (nabla h (coordField a i) Z) :=
    nabla_smooth h hw ((extend_smooth a (basis a i)).mono inter_subset_right)
      (hz.mono inter_subset_left)
  let F (i) := pull f (nabla h (coordField a i) Z)
  let r := coeff f (push f Y) a
  have hr (i) : ScalarOn M B (r i) := (along_push hf ho hY a i).mono inter_subset_left
  have he : alongD f h Y (pull f Z) =ᶠ[𝓝 x] ∑ i, r i • F i := by
    filter_upwards [hb.mem_nhds hp] with y hy
    erw [Finset.sum_apply]
    exact alongD_pull_expansion h hf hv hy.2 hy.1.2 hz Y
  dsimp only
  rw [alongD_sum_smul h hf hb hp r F hr (fun i => along_pull hf hw hm (hn i)) he,
    Finset.sum_add_distrib]
  apply congrArg₂ (· + ·) rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold F
  rw [alongD_pull_expansion h hf hw (hm hp) hp.1.2 (hn i), Finset.smul_sum]
  rfl

def rmFirst {a : N} (v w z : Tangent N a) : Cotangent N a where
  toFun u := rm h a u v w z
  map_add' u t := rm_add h u t v w z
  map_smul' r u := rm_smul h r u v w z

theorem rm_first_sum {a : N} (u v w z : Tangent N a) :
    rm h a u v w z = ∑ i, coframe a i a u * rm h a (basis a i) v w z := by
  change rmFirst h v w z u = _
  conv_lhs => rw [← coframe_span (mem_extChartAt_source a) u]
  simp only [map_sum, map_smul, smul_eq_mul, coordField, extend_self]
  rfl

theorem rm_second_sum {a : N} (u v w z : Tangent N a) :
    rm h a u v w z = ∑ i, coframe a i a v * rm h a u (basis a i) w z := by
  rw [firstSkew N h a u v, rm_first_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [firstSkew N h a u, mul_neg]

theorem alongR_pull (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hv : IsOpen V) (hy : f x ∈ V) {Z : TangentField N} (hz : VectorFieldOn N V Z)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (w : Tangent N (f x)) :
    h.g (f x) (alongCurvature f h X Y (pull f Z) x) w =
      rm h (f x) (push f X x) (push f Y x) (Z (f x)) w := by
  let a := f x
  let E := coordField a
  let c := fun P => coeff f (push f P) a
  have ha := patch_self f x
  have e : (∑ i, act X (c Y i) x • nabla h (E i) Z a) -
      (∑ i, act Y (c X i) x • nabla h (E i) Z a) =
      alongD f h (bracket X Y) (pull f Z) x := by
    rw [alongD_pull_expansion h hf hv hy ha hz, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    exact congrArg (· • nabla h (E i) Z a) (coeff_bracket hf ho hx hX hY ha i)
  have q (i j) :
      h.g a (nabla h (E j) (nabla h (E i) Z) a - nabla h (E i) (nabla h (E j) Z) a) w =
        rm h a (basis a j) (basis a i) (Z a) w := by
    let W := V ∩ (extChartAt N.model a).source
    have hw : IsOpen W := hv.inter (isOpen_extChartAt_source a)
    have hp : a ∈ W := ⟨hy,mem_extChartAt_source a⟩
    have hs (k) : VectorFieldOn N W (E k) :=
      (extend_smooth a (basis a k)).mono inter_subset_right
    have H := representsCurvature N h W hw (E j) (E i) Z (hs j) (hs i)
      (hz.mono inter_subset_left) a hp w
    have h0 : nabla h (bracket (E j) (E i)) Z a = 0 := by
      let L := leviLinear h (diff_of_smooth hv hy hz)
      change L (bracket (E j) (E i) a) = 0
      unfold E coordField
      rw [bracket_extend a _ _ a (mem_extChartAt_source a), map_zero]
    rw [curvature, h0, sub_zero] at H
    simpa only [E, coordField, extend_self] using H
  simp only [alongCurvature, Pi.sub_apply]
  rw [twice_pull h hf ho hx hv hy hz X hY, twice_pull h hf ho hx hv hy hz Y hX]
  rw [add_sub_add_comm]
  erw [e, add_sub_cancel_left]
  rw [Finset.sum_comm (f := fun i j => c X i x • c Y j x • nabla h (E j) (nabla h (E i) Z) a)]
  rw [rm_second_sum, ← Finset.sum_sub_distrib, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rm_first_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm (c X j x), ← smul_sub, ← smul_sub, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, q]
  rfl

theorem rm_third_sum {a : N} (u v w z : Tangent N a) :
    rm h a u v w z = ∑ i, coframe a i a w * rm h a u v (basis a i) z := by
  rw [pair_of_last_skew h (lastSkew h), rm_first_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_of_last_skew h (lastSkew h) (basis a i)]

theorem alongR (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hs : AlongOn f U S) (w : Tangent N (f x)) :
    h.g (f x) (alongCurvature f h X Y S x) w =
      rm h (f x) (push f X x) (push f Y x) (S x) w := by
  let a := f x
  let B := U ∩ patch f a
  have hp : x ∈ B := ⟨hx, patch_self f x⟩
  have hb : IsOpen B := ho.inter (patch_open hf a)
  let E := coordField a
  let F := fun i => pull f (E i)
  let r := coeff f S a
  have hF (i) : AlongOn f B (F i) :=
    along_pull hf (isOpen_extChartAt_source a) (fun _ hy => hy.2)
      (extend_smooth a (basis a i))
  have he : S =ᶠ[𝓝 x] ∑ i, r i • F i := by
    filter_upwards [hb.mem_nhds hp] with y hy
    erw [Finset.sum_apply]
    exact along_expansion hy.2 S
  rw [alongR_sum_smul h hf hb hp r F (hs a) hF he
    (hX.mono inter_subset_left) (hY.mono inter_subset_left), map_sum, LinearMap.sum_apply,
    rm_third_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := alongR_pull h hf ho hx (isOpen_extChartAt_source a) hp.2
    (extend_smooth a (basis a i)) hX hY w
  change h.g a (alongCurvature f h X Y (F i) x) w =
    rm h a (push f X x) (push f Y x) (extend a (basis a i) a) w at hi
  rw [extend_self] at hi
  rw [map_smul, LinearMap.smul_apply, hi]
  rfl

def PairRule (X : TangentField M) (S T : Along f) (x : M) :=
  SmoothScalar x (alongPair h S T) ∧
  act X (alongPair h S T) x = alongPair h (alongD f h X S) T x +
    alongPair h S (alongD f h X T) x

theorem PairRule.swap {h : RiemannianMetric N} (he : PairRule h X S T x) :
    PairRule h X T S x := by
  have e (A B : Along f) : alongPair h B A = alongPair h A B :=
    funext fun _ => h.symm _ _ _
  unfold PairRule
  rw [e S T, e S (alongD f h X T), e (alongD f h X S) T, add_comm]
  exact he

theorem pair_pull (hf : Smooth M N f) (hv : IsOpen V) (hy : f x ∈ V)
    {Z W : TangentField N} (hz : VectorFieldOn N V Z) (hw : VectorFieldOn N V W)
    (X : TangentField M) : PairRule h X (pull f Z) (pull f W) x := by
  have hm := (h.smooth V hv Z W hz hw).contMDiffAt (hv.mem_nhds hy)
  refine ⟨hm.comp x (hf x), ?_⟩
  have ha : act X (alongPair h (pull f Z) (pull f W)) x =
      d (fun y => h.g y (Z y) (W y)) (f x) (push f X x) :=
    mfderiv_comp_apply x (hm.mdifferentiableAt (by simp)) (hf.mdifferentiable (by simp) x) (X x)
  have h₁ := koszul_field h (diff_extend (push f X x)) (diff_of_smooth hv hy hz)
    (diff_of_smooth hv hy hw)
  have h₂ := koszul_field h (diff_extend (push f X x)) (diff_of_smooth hv hy hw)
    (diff_of_smooth hv hy hz)
  rw [ha, alongPair, alongPair,
    alongD_pull h hf hv hy hz, alongD_pull h hf hv hy hw, h.symm (f x) (leviCivita h Z _ _)]
  have e := expression_metric h (f x) (extend (f x) (push f X x)) Z W
  rw [← h₁, ← h₂] at e
  simp only [nabla, extend_self] at e
  exact e.symm

theorem pair_expand (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hs : AlongOn f U S) (X : TangentField M)
    (ht : ∀ i, PairRule h X (pull f (coordField (f x) i)) T x) :
    PairRule h X S T x := by
  let a := f x
  let B := U ∩ patch f a
  have hb : IsOpen B := ho.inter (patch_open hf a)
  have hp : x ∈ B := ⟨hx, patch_self f x⟩
  let F (i) := pull f (coordField a i)
  let r := coeff f S a
  have hr (i) : SmoothScalar x (r i) := (hs a i).contMDiffAt (hb.mem_nhds hp)
  have hd (i) : SmoothScalar x (alongPair h (F i) T) := (ht i).1
  let q (i) (y : M) := r i y * alongPair h (F i) T y
  have hq (i) : SmoothScalar x (q i) := (hr i).mul (hd i)
  have he : alongPair h S T =ᶠ[𝓝 x] fun y => ∑ i, q i y := by
    filter_upwards [hb.mem_nhds hp] with y hy
    unfold alongPair
    rw [along_expansion hy.2 S]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rfl
  refine ⟨(ContMDiffAt.sum fun i _ => hq i).congr_of_eventuallyEq he, ?_⟩
  rw [act, d_congr he, d_sum _ q (fun i => (hq i).mdifferentiableAt (by simp))]
  unfold alongPair
  rw [alongD_expand h hf ho hx hs hp.2, along_expansion hp.2 S]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : d (alongPair h (F i) T) x (X x) =
      alongPair h (alongD f h X (F i)) T x + alongPair h (F i) (alongD f h X T) x := (ht i).2
  unfold q
  rw [d_mul ((hr i).mdifferentiableAt (by simp)) ((hd i).mdifferentiableAt (by simp)), hi]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, r, F, alongPair, act]
  ring

theorem along_metric (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hs : AlongOn f U S) (ht : AlongOn f U T) (X : TangentField M) :
    PairRule h X S T x := by
  apply pair_expand h hf ho hx hs
  intro i
  apply PairRule.swap
  apply pair_expand h hf ho hx ht
  intro j
  exact pair_pull h hf (isOpen_extChartAt_source (f x)) (mem_extChartAt_source _)
    (extend_smooth _ (basis (f x) j)) (extend_smooth _ (basis (f x) i)) X

variable (g : RiemannianMetric M)
variable {Z W : TangentField M}

theorem second_symm (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    secondForm h g f X Y x = secondForm h g f Y X x := by
  have ht := along_torsion h hf ho hx hX hY
  unfold push Transport.pushed at ht
  rw [← torsionFree M g U ho X Y hX hY x hx, map_sub] at ht
  simp only [secondForm, Pi.sub_apply]
  unfold push Transport.pushed
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr ht)
  abel

theorem second_pair_skew (hi : Isometric h g f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    alongPair h (secondForm h g f X Y) (push f Z) x +
      alongPair h (secondForm h g f X Z) (push f Y) x = 0 := by
  have hp := (along_metric h hi.1.1 ho hx (along_push hi.1.1 ho hY) (along_push hi.1.1 ho hZ) X).2
  have he : alongPair h (push f Y) (push f Z) = (fun y => g.g y (Y y) (Z y)) :=
    funext fun y => hi.2 y _ _
  rw [he, act, compatible M g U ho _ _ _ hX hY hZ x hx] at hp
  have hpush (A B : TangentField M) : h.g (f x) (push f A x) (push f B x) = g.g x (A x) (B x) :=
    hi.2 x _ _
  simp only [alongPair, secondForm, Pi.sub_apply, map_sub, LinearMap.sub_apply, hpush] at hp ⊢
  rw [h.symm (f x) (push f Y x), g.symm x (Y x)] at hp
  linarith only [hp]

theorem second_pair_zero (hi : Isometric h g f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    alongPair h (secondForm h g f X Y) (push f Z) x = 0 := by
  have a := second_pair_skew h g hi ho hx hX hY hZ
  have b := second_pair_skew h g hi ho hx hY hZ hX
  have c := second_pair_skew h g hi ho hx hZ hX hY
  unfold alongPair at *
  rw [second_symm h g hi.1.1 ho hx hX hZ] at a
  rw [second_symm h g hi.1.1 ho hx hY hX] at b
  rw [second_symm h g hi.1.1 ho hx hZ hY] at c
  linarith only [a,b,c]

theorem second_normal (hi : Isometric h g f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    normal h f x (secondForm h g f X Y x) := by
  intro u
  have he := second_pair_zero h g hi (ho.inter (isOpen_extChartAt_source x))
    ⟨hx, mem_extChartAt_source x⟩ (hX.mono inter_subset_left) (hY.mono inter_subset_left)
    ((extend_smooth x u).mono inter_subset_right)
  unfold alongPair push Transport.pushed at he
  rwa [extend_self] at he

theorem AlongOn.sub (hs : AlongOn f U S) (ht : AlongOn f U T) : AlongOn f U (S - T) := by
  intro a i
  apply ((hs a i).sub (ht a i)).congr
  intro y _
  exact map_sub (coframe a i (f y)) _ _

theorem alongD_sub (hf : Smooth M N f) (ho : IsOpen U) (hx : x ∈ U)
    (hs : AlongOn f U S) (ht : AlongOn f U T) (X : TangentField M) :
    alongD f h X (S - T) x = alongD f h X S x - alongD f h X T x := by
  rw [eq_sub_iff_add_eq, ← alongD_add h hf ho hx (hs.sub ht) ht, sub_add_cancel]

theorem second_smooth (hf : Smooth M N f) (ho : IsOpen U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    AlongOn f U (secondForm h g f X Y) :=
  (alongD_smooth h hf ho hX (along_push hf ho hY)).sub
    (along_push hf ho (nabla_smooth g ho hX hY))

theorem tangent_pair (v : Tangent N (f x)) (u : Tangent M x) :
    g.g x (tangentPart h g f x v) u = h.g (f x) v (mfderiv M.model N.model f x u) := by
  rw [g.symm]
  exact metricDual M g x _ u

theorem normalPart_normal (hi : Isometric h g f) (v : Tangent N (f x)) :
    normal h f x (normalPart h g f x v) := by
  intro u
  rw [normalPart, Transport.norPart, map_sub, LinearMap.sub_apply, hi.2, ← tangentPart, tangent_pair, sub_self]

theorem tangent_smooth (hf : Smooth M N f) (ho : IsOpen U) (hs : AlongOn f U S) :
    VectorFieldOn M U (fun y => tangentPart h g f y (S y)) := by
  apply smooth_of_metric g ho
  intro B hb hu Z hz y hy
  have ha := (along_metric h hf hb hy (hs.mono hu) (along_push hf hb hz) Z).1
  have he : (fun y => g.g y (Z y) (tangentPart h g f y (S y))) = alongPair h S (push f Z) :=
    funext fun y => (g.symm y _ _).trans (tangent_pair h g _ _)
  rw [he]
  exact ha.contMDiffWithinAt

theorem normalD_smooth (hf : Smooth M N f) (ho : IsOpen U)
    (hX : VectorFieldOn M U X) (hs : AlongOn f U S) :
    AlongOn f U (normalD h g f X S) :=
  (alongD_smooth h hf ho hX hs).sub (along_push hf ho
    (tangent_smooth h g hf ho (alongD_smooth h hf ho hX hs)))

theorem weingarten (S : Along f) (X : TangentField M) (x : M) :
    alongD f h X S x = -push f (shape h g f S X) x + normalD h g f X S x := by
  unfold push Transport.pushed shape normalD normalPart Transport.norPart tangentPart
  rw [map_neg, neg_neg]
  abel

theorem second_shape (hi : Isometric h g f) (ho : IsOpen U) (hx : x ∈ U)
    (_hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hs : AlongOn f U S) (hn : ∀ y ∈ U, normal h f y (S y)) :
    g.g x (shape h g f S X x) (Y x) = alongPair h S (secondForm h g f X Y) x := by
  have he : alongPair h S (push f Y) =ᶠ[𝓝 x] (fun _ => 0) :=
    eventuallyEq_of_mem (ho.mem_nhds hx) (fun y hy => hn y hy (Y y))
  have hd := (along_metric h hi.1.1 ho hx hs (along_push hi.1.1 ho hY) X).2
  have h0 : d (fun _ : M => (0 : ℝ)) x (X x) = 0 := by
    simp only [d, mfderiv_const]
    rfl
  rw [act, d_congr he, h0] at hd
  rw [shape, map_neg, LinearMap.neg_apply, tangent_pair]
  unfold alongPair at hd ⊢
  rw [secondForm, Pi.sub_apply, map_sub, show h.g (f x) (S x) (push f (nabla g X Y) x) = 0 from
    hn x hx _]
  unfold push Transport.pushed at hd ⊢
  linarith

theorem alongD_sub_dir (S : Along f) (X Y : TangentField M) (x : M) :
    alongD f h (X - Y) S x = alongD f h X S x - alongD f h Y S x := by
  apply coframe_ext
  intro i
  let a := f x
  let α := coframe a i
  have ho := isOpen_extChartAt_source (I := N.model) a
  have ha := raised_smooth h ho (coframe_smooth i)
  let L := leviLinear h (diff_of_smooth ho (mem_extChartAt_source a) ha)
  have e (P : TangentField M) :
      covectorD h (extend a (push f P x)) α a (S x) = h.g a (L (push f P x)) (S x) := by
    unfold covectorD nabla
    rw [extend_self]
    rfl
  have hd (r : M → ℝ) : d r x ((X - Y) x) = d r x (X x) - d r x (Y x) :=
    map_sub (mvfderiv M.model r x) _ _
  have hp : push f (X - Y) x = push f X x - push f Y x :=
    map_sub (mfderiv M.model N.model f x) _ _
  rw [map_sub, coframe_alongD, coframe_alongD, coframe_alongD, hd, e, e, e, hp,
    map_sub, map_sub, LinearMap.sub_apply]
  ring

theorem second_bracket (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    secondForm h g f (bracket X Y) Z x =
      secondForm h g f (nabla g X Y) Z x - secondForm h g f (nabla g Y X) Z x := by
  let A := nabla g X Y
  let B := nabla g Y X
  have he : bracket X Y x = (A - B) x := (torsionFree M g U ho _ _ hX hY x hx).symm
  have hd : alongD f h (bracket X Y) (push f Z) x =
      alongD f h (A - B) (push f Z) x := by
    unfold alongD push Transport.pushed
    simp only [he]
  have hn : nabla g (bracket X Y) Z x = nabla g A Z x - nabla g B Z x :=
    (congrArg (leviCivita g Z x) he).trans
      (nabla_sub_left g (diff_of_smooth ho hx (nabla_smooth g ho hX hY))
        (diff_of_smooth ho hx (nabla_smooth g ho hY hX)) (diff_of_smooth ho hx hZ))
  simp only [secondForm, Pi.sub_apply, hd, alongD_sub_dir]
  have hp : push f (nabla g (bracket X Y) Z) x =
      push f (nabla g A Z) x - push f (nabla g B Z) x := by
    unfold push Transport.pushed
    rw [hn, map_sub]
  rw [hp]
  unfold A B
  abel

theorem gauss_formula (X Y : TangentField M) (x : M) :
    alongD f h X (push f Y) x = push f (nabla g X Y) x + secondForm h g f X Y x := by
  rw [secondForm, Pi.sub_apply]
  abel

theorem twice_push (hi : Isometric h g f) (ho : IsOpen U) (hx : x ∈ U)
    (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) (X : TangentField M) :
    alongD f h X (alongD f h Y (push f Z)) x =
      push f (nabla g X (nabla g Y Z)) x + secondForm h g f X (nabla g Y Z) x +
      (-push f (shape h g f (secondForm h g f Y Z) X) x +
        normalD h g f X (secondForm h g f Y Z) x) := by
  have he : alongD f h Y (push f Z) = push f (nabla g Y Z) + secondForm h g f Y Z :=
    funext fun y => gauss_formula h g Y Z y
  rw [he, alongD_add h hi.1.1 ho hx (along_push hi.1.1 ho (nabla_smooth g ho hY hZ))
    (second_smooth h g hi.1.1 ho hY hZ), gauss_formula h g X (nabla g Y Z),
    weingarten h g (secondForm h g f Y Z)]

def gaussVector (f : M → N) (X Y Z : TangentField M) (x : M) :=
  curvature g X Y Z x - shape h g f (secondForm h g f Y Z) X x +
    shape h g f (secondForm h g f X Z) Y x

theorem gauss_codazzi_split (hi : Isometric h g f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    ambientR h f X Y Z x =
      mfderiv M.model N.model f x (gaussVector h g f X Y Z x) +
        (secondDerivative h g f X Y Z x - secondDerivative h g f Y X Z x) := by
  have ha : ambientR h f X Y Z x = alongCurvature f h X Y (push f Z) x := by
    apply metric_ext h
    intro i
    rw [h.symm (f x), h.symm (f x) (basis (f x) i)]
    exact (alongR h hi.1.1 ho hx hX hY (along_push hi.1.1 ho hZ) _).symm
  rw [ha]
  simp only [alongCurvature, Pi.sub_apply, twice_push h g hi ho hx hY hZ X,
    twice_push h g hi ho hx hX hZ Y]
  rw [gauss_formula h g (bracket X Y), second_bracket (f := f) h g ho hx hX hY hZ]
  simp only [gaussVector, curvature, map_add, map_sub, secondDerivative, Pi.sub_apply, push, Transport.pushed]
  abel

theorem normal_sub {v w : Tangent N (f x)} (hv : normal h f x v) (hw : normal h f x w) :
    normal h f x (v - w) := by
  intro u
  rw [map_sub, LinearMap.sub_apply, hv, hw, sub_zero]

theorem secondDerivative_normal (hi : Isometric h g f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    normal h f x (secondDerivative h g f X Y Z x) :=
  normal_sub h (normal_sub h (normalPart_normal h g hi _)
    (second_normal h g hi ho hx (nabla_smooth g ho hX hY) hZ))
    (second_normal h g hi ho hx hY (nabla_smooth g ho hX hZ))

theorem normalPart_split (hi : Isometric h g f) (u : Tangent M x)
    {v : Tangent N (f x)} (hv : normal h f x v) :
    normalPart h g f x (mfderiv M.model N.model f x u + v) = v := by
  have e : tangentPart h g f x (mfderiv M.model N.model f x u + v) = u := by
    apply metric_ext g
    intro i
    rw [g.symm x (basis x i), tangent_pair, map_add, LinearMap.add_apply, hi.2, hv, add_zero,
      g.symm]
  change Transport.tanPart g h f x _ = _ at e
  rw [normalPart, Transport.norPart, e, add_sub_cancel_left]

theorem codazzi_identity (hi : Isometric h g f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    normalPart h g f x (ambientR h f X Y Z x) =
      secondDerivative h g f X Y Z x - secondDerivative h g f Y X Z x := by
  rw [gauss_codazzi_split h g hi ho hx hX hY hZ]
  exact normalPart_split h g hi _ (normal_sub h (secondDerivative_normal h g hi ho hx hX hY hZ)
    (secondDerivative_normal h g hi ho hx hY hX hZ))

theorem gauss_identity (hi : Isometric h g f) (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hW : VectorFieldOn M U W) :
    rm h (f x) (push f X x) (push f Y x) (push f Z x) (push f W x) =
      rm g x (X x) (Y x) (Z x) (W x) +
        alongPair h (secondForm h g f X Z) (secondForm h g f Y W) x -
        alongPair h (secondForm h g f Y Z) (secondForm h g f X W) x := by
  have hn := normal_sub h (secondDerivative_normal h g hi ho hx hX hY hZ)
    (secondDerivative_normal h g hi ho hx hY hX hZ)
  have hd : h.g (f x) (ambientR h f X Y Z x) (push f W x) =
      g.g x (gaussVector h g f X Y Z x) (W x) := by
    rw [gauss_codazzi_split h g hi ho hx hX hY hZ, map_add, LinearMap.add_apply]
    exact (congrArg₂ (· + ·) (hi.2 x _ (W x)) (hn (W x))).trans (add_zero _)
  change h.g (f x) (ambientR h f X Y Z x) (push f W x) = _
  rw [hd, gaussVector, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
    representsCurvature M g U ho _ _ _ hX hY hZ x hx,
    second_shape h g hi ho hx hX hW (second_smooth h g hi.1.1 ho hY hZ)
      (fun _ hy => second_normal h g hi ho hy hY hZ),
    second_shape h g hi ho hx hY hW (second_smooth h g hi.1.1 ho hX hZ)
      (fun _ hy => second_normal h g hi ho hy hX hZ)]
  ring

def inducedMetric (hf : Immersion M N f) : RiemannianMetric M where
  g x := (h.g (f x)).compl₁₂ (mfderiv M.model N.model f x).toLinearMap
    (mfderiv M.model N.model f x).toLinearMap
  symm x _ _ := h.symm (f x) _ _
  positive x v hv := h.positive (f x) (mfderiv M.model N.model f x v)
    (fun he => hv (hf.2 x (he.trans (map_zero _).symm)))
  smooth _ ho X _ hX hY _ hx :=
    (along_metric h hf.1 ho hx (along_push hf.1 ho hX) (along_push hf.1 ho hY) X).1.contMDiffWithinAt

end IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus
open Function
variable {M N : Manifold} {f : M → N} {U : Set M} {x : M} {X Y : TangentField M}
  (g : RiemannianMetric M) (h : RiemannianMetric N)

theorem raise_lower (V : Along f) : raiseAlong h (lowerAlong h V) = V := by
  funext x
  apply metric_ext h
  intro i
  exact (metricDual N h (f x) _ _).trans (h.symm _ _ _)

theorem lower_raise (α : AlongDual f) : lowerAlong h (raiseAlong h α) = α := by
  funext x
  apply LinearMap.ext
  intro v
  exact (h.symm (f x) _ _).trans (metricDual N h (f x) (α x) v)

theorem slot_regular (s : Slot M) (V : s.Field) (ho : IsOpen U)
    (hp : VectorFieldOn M U X) (hv : Slot.regular U s V) :
    Slot.regular U s (Slot.derivative g s X V) := by
  cases s with
  | tangent => exact nabla_smooth g ho hp hv
  | cotangent => exact covectorD_smooth g ho hv hp
  | bundle E D => exact D.smooth U ho V X hv hp
  | complex E D => exact D.smooth U ho V X hv hp
  | along N h f hf => exact alongD_smooth h hf ho hp hv
  | alongDual N h f hf =>
    change AlongOn f U (raiseAlong h (lowerAlong h (alongD f h X (raiseAlong h V))))
    rw [raise_lower]
    exact alongD_smooth h hf ho hp hv

theorem mixedCommutator : Specs.IndexGeometry.GEO12.TensorCalculus.mixedCommutator := by
  intro M g ι _ _ s U ho X Y T B hX hY ht hb x hx
  let d₀ := fun i => Slot.derivative g (s i)
  have hc (P : TangentField M) (hp : VectorFieldOn M U P) (i : ι) :
      ScalarOn M U (Slot.evaluate s T (replaceSlot d₀ P B i)) := by
    apply ht U ho Set.Subset.rfl
    intro j
    by_cases h : j = i
    · subst j
      simpa only [replaceSlot, update_self] using slot_regular g (s i) (B i) ho hp (hb i)
    · simpa only [replaceSlot, update_of_ne h] using hb j
  refine (slot_commutator d₀ (Slot.evaluate s T) B ho hx hX hY
    (ht U ho Set.Subset.rfl B hb) hc).trans ?_
  simp only [replaceSlot, d₀, slot_update, Slot.comm, MultilinearMap.map_update_sub]

end IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus
open Transport (RAt)

theorem pullbackConnection : Specs.IndexGeometry.GEO12.TensorCalculus.pullbackConnection := by
  intro M N f h hf
  refine ⟨fun _ hv _ hz X _ hx => alongD_pull h hf hv hx hz X, ?_⟩
  intro U ho X hX
  refine ⟨along_push hf ho hX, ?_⟩
  intro S hs
  exact ⟨alongD_smooth h hf ho hX hs, fun _ ht _ hx => (along_metric h hf ho hx hs ht X).2,
    fun _ ha _ hx => alongD_smul h hf ho hx ha hs X⟩

theorem pullbackTorsion : Specs.IndexGeometry.GEO12.TensorCalculus.pullbackTorsion := by
  intro M N f h hf U ho X Y hX hY x hx
  exact along_torsion h hf ho hx hX hY

theorem pullbackCurvature : Specs.IndexGeometry.GEO12.TensorCalculus.pullbackCurvature := by
  intro M N f h hf U ho X Y S hX hY hs x hx
  apply metric_ext h
  intro i
  rw [h.symm (f x), h.symm (f x) (basis (f x) i)]
  exact alongR h hf ho hx hX hY hs _

theorem differentialCommutator : Specs.IndexGeometry.GEO12.TensorCalculus.differentialCommutator := by
  intro M N f h g hf U ho X Y Z hX hY hZ x hx
  refine ⟨second_symm h g hf ho hx hX hY, ?_⟩
  have hr : alongCurvature f h X Y (push f Z) x = ambientR h f X Y Z x :=
    pullbackCurvature M N f h hf U ho X Y _ hX hY (along_push hf ho hZ) x hx
  have hb := second_bracket (f := f) h g ho hx hX hY hZ
  have hxz := alongD_sub h hf ho hx (alongD_smooth h hf ho hX (along_push hf ho hZ))
    (along_push hf ho (nabla_smooth g ho hX hZ)) Y
  have hyz := alongD_sub h hf ho hx (alongD_smooth h hf ho hY (along_push hf ho hZ))
    (along_push hf ho (nabla_smooth g ho hY hZ)) X
  have hc : push f (curvature g X Y Z) x =
      push f (nabla g X (nabla g Y Z)) x - push f (nabla g Y (nabla g X Z)) x -
        push f (nabla g (bracket X Y) Z) x := by
    unfold push Transport.pushed curvature
    rw [map_sub, map_sub]
  rw [← hr, hc]
  simp only [alongCurvature, secondForm, Pi.sub_apply, hxz, hyz] at hb ⊢
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr hb)
  abel

theorem pullbackDuality : Specs.IndexGeometry.GEO12.TensorCalculus.pullbackDuality := by
  intro M N f h hf U ho X Y α hX hY ha x hx
  have he (y : M) (v : Tangent N (f y)) :
      h.g (f y) (raiseAlong h α y) v = α y v :=
    (h.symm _ _ _).trans (metricDual N h _ (α y) _)
  constructor
  · intro S hs
    have e := (along_metric h hf ho hx ha hs X).2
    have ea : alongPair h (raiseAlong h α) S = fun y => α y (S y) := funext fun y => he y _
    rw [ea] at e
    simp only [alongPair, he, act] at e
    exact eq_sub_iff_add_eq.mpr e.symm
  · intro w
    have e := alongR h hf ho hx hX hY ha w
    rw [lastSkew] at e
    unfold alongCurvature at e
    simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply] at e
    simp only [dualAlongD, raise_lower, lowerAlong, LinearMap.sub_apply]
    refine e.trans (congrArg Neg.neg ?_)
    exact (h.symm _ _ _).trans (he x _)

theorem induced : Specs.IndexGeometry.GEO12.TensorCalculus.induced := by
  intro M N f h hf
  exact ⟨inducedMetric h hf, hf, fun _ _ _ => rfl⟩

theorem gaussWeingarten : Specs.IndexGeometry.GEO12.TensorCalculus.gaussWeingarten := by
  intro M N f h g hi U ho X Y hX hY
  refine ⟨second_smooth h g hi.1.1 ho hX hY, ?_⟩
  intro x hx
  refine ⟨second_normal h g hi ho hx hX hY, second_symm h g hi.1.1 ho hx hX hY,
    gauss_formula h g X Y x, ?_⟩
  intro S hs hn
  have e := second_shape h g hi ho hx hX hY hs hn
  refine ⟨normalD_smooth h g hi.1.1 ho hX hs, normalPart_normal h g hi _,
    weingarten h g S X x, e, ?_⟩
  rw [← e, shape, map_neg, LinearMap.neg_apply, tangent_pair, neg_neg]
  rfl

theorem gaussCodazzi : Specs.IndexGeometry.GEO12.TensorCalculus.gaussCodazzi := by
  intro M N f h g hi U ho X Y Z hX hY hZ x hx
  exact ⟨codazzi_identity h g hi ho hx hX hY hZ,
    fun _ hW => gauss_identity h g hi ho hx hX hY hZ hW⟩

end IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus
open Geometry Function
variable {M N : Manifold} {U : Set M} {x : M} {X Y : TangentField M}
  (g : RiemannianMetric M)

theorem sharp_sub (x : M) (u v : Cotangent M x) :
    sharp g x (u - v : Cotangent M x) = sharp g x u - sharp g x v := by
  apply metric_ext g
  intro i
  rw [map_sub, metricDual, metricDual, metricDual, LinearMap.sub_apply]

theorem bundle_sub {K : Type} [RCLike K] {E : SmoothBundle M K} (D : E.Connection)
    (ho : IsOpen U) (hx : x ∈ U) (X : TangentField M)
    {s t : Sec E} (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    E.SectionOn U (s - t) ∧
    bundleNabla D X (s - t) x = bundleNabla D X s x - bundleNabla D X t x := by
  have hst : E.SectionOn U (s - t) := by
    intro a i
    apply ((hs a i).sub (ht a i)).congr
    intro y _
    rw [Pi.sub_apply, map_sub, Pi.sub_apply]
  refine ⟨hst, eq_sub_iff_add_eq.mpr ?_⟩
  have e := D.add U ho _ _ hst ht x hx
  change D.D (s - t + t) x = _ at e
  rw [sub_add_cancel] at e
  exact (LinearMap.congr_fun e (X x)).symm

theorem slot_sub (r : Slot M) (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X)
    {s t : r.Field} (hs : Slot.regular U r s) (ht : Slot.regular U r t) :
    Slot.regular U r (s - t) ∧
    Slot.derivative g r X (s - t) x =
      Slot.derivative g r X s x - Slot.derivative g r X t x := by
  cases r with
  | tangent =>
    change VectorFieldOn M U s at hs
    change VectorFieldOn M U t at ht
    exact ⟨hs.sub_section ht, nabla_sub_right g (diff_of_smooth ho hx hX)
      (diff_of_smooth ho hx hs) (diff_of_smooth ho hx ht)⟩
  | cotangent =>
    change CovectorFieldOn M U s at hs
    change CovectorFieldOn M U t at ht
    constructor
    · intro B hb hsub Z hz
      exact (hs B hb hsub Z hz).sub (ht B hb hsub Z hz)
    · have er : raised g (s - t) = raised g s - raised g t := funext fun y => sharp_sub g y _ _
      change g.g x (nabla g X (raised g (s - t)) x) = _
      rw [er, nabla_sub_right g (diff_of_smooth ho hx hX)
        (diff_of_smooth ho hx (raised_smooth g ho hs))
        (diff_of_smooth ho hx (raised_smooth g ho ht)), map_sub]
      rfl
  | bundle E D => exact bundle_sub D ho hx X hs ht
  | complex E D => exact bundle_sub D ho hx X hs ht
  | along N h f hf =>
    change AlongOn f U s at hs
    exact ⟨hs.sub ht, alongD_sub h hf ho hx hs ht X⟩
  | alongDual N h f hf =>
    have er : raiseAlong h (s - t) = raiseAlong h s - raiseAlong h t :=
      funext fun y => sharp_sub h (f y) _ _
    change AlongOn f U (raiseAlong h s) at hs
    change AlongOn f U (raiseAlong h t) at ht
    change AlongOn f U (raiseAlong h (s - t)) ∧
      h.g (f x) (alongD f h X (raiseAlong h (s - t)) x) = _
    rw [er, alongD_sub h hf ho hx hs ht X, map_sub]
    exact ⟨hs.sub ht, rfl⟩

variable {ι : Type} [DecidableEq ι]
theorem slot_sub_sum (r : Slot M) (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X)
    (s : r.Field) (t : ι → r.Field) (hs : Slot.regular U r s) (ht : ∀ i, Slot.regular U r (t i))
    (I : Finset ι) : Slot.regular U r (s - ∑ i ∈ I, t i) ∧
    Slot.derivative g r X (s - ∑ i ∈ I, t i) x =
      Slot.derivative g r X s x - ∑ i ∈ I, Slot.derivative g r X (t i) x := by
  induction I using Finset.induction_on with
  | empty => simpa using hs
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (t i), sub_add_eq_sub_sub]
    have e := slot_sub g r ho hx hX ih.1 (ht i)
    refine ⟨e.1, ?_⟩
    rw [e.2, ih.2, ← sub_add_eq_sub_sub, add_comm]

end IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus
open Geometry Function
variable {M : Manifold} {U : Set M} {x : M} {X Y : TangentField M}
  {ι : Type} [Fintype ι] [DecidableEq ι]

variable (g : RiemannianMetric M) (s : ι → Slot M) (r : Slot M)
  (T : Slot.ValuedTensor s r) (V : ∀ i, (s i).Field)

omit [Fintype ι] in
theorem value_update (i : ι) (W : (s i).Field) (x : M) :
    Slot.value s r T (update V i W) x = T x (update (fun j => V j x) i (W x)) := by
  unfold Slot.value
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem value_twice (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (ht : Slot.valuedOn s r U T)
    (hv : ∀ i, Slot.regular U (s i) (V i)) :
    let D := fun i => Slot.derivative g (s i)
    let A := Slot.value s r T
    Slot.tensorD s r g X (Slot.tensorD s r g Y A) V x =
    Slot.derivative g r X (Slot.derivative g r Y (A V)) x -
      ∑ i, Slot.derivative g r X (A (replaceSlot D Y V i)) x -
      ((∑ i, Slot.derivative g r Y (A (replaceSlot D X V i)) x) -
        ∑ i, ∑ j, A (replaceSlot D Y (replaceSlot D X V i) j) x) := by
  let D := fun i => Slot.derivative g (s i)
  let A := Slot.value s r T
  have ht' (i) : Slot.regular U r (A (replaceSlot D Y V i)) := by
    apply ht U ho Set.Subset.rfl
    intro j
    by_cases h : j = i
    · subst j
      simpa only [replaceSlot, update_self] using slot_regular g (s i) (V i) ho hY (hv i)
    · simpa only [replaceSlot, update_of_ne h] using hv j
  have e := (slot_sub_sum g r ho hx hX (Slot.derivative g r Y (A V))
    (fun i => A (replaceSlot D Y V i))
    (slot_regular g r _ ho hY (ht U ho Set.Subset.rfl V hv)) ht' Finset.univ).2
  dsimp only
  unfold Slot.tensorD
  simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]
  exact congrArg (· - _) e

set_option maxHeartbeats 850000 in
theorem valuedCommutator : Specs.IndexGeometry.GEO12.TensorCalculus.valuedCommutator := by
  intro M g ι _ _ s r U ho X Y T V hX hY ht hv x hx
  let D := fun i => Slot.derivative g (s i)
  let A := Slot.value s r T
  have e := doubleValue D (fun B => A B x) V X Y
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at e
  dsimp only
  rw [value_twice g s r T V ho hx hX hY ht hv, value_twice g s r T V ho hx hY hX ht hv]
  rw [e]
  simp only [Slot.tensorD, Pi.sub_apply, Finset.sum_apply, replaceSlot, A, D,
    value_update, Slot.comm, MultilinearMap.map_update_sub, Finset.sum_sub_distrib]
  abel

end IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus
open Geometry Atlas
open P202.ConnectionData P202.LeviCivitaData P202.PullbackData
open SmoothManifolds.MapData
open Transport (PB PS PC Matches derivativeAlong localAlong nativeField alongBack)
variable {M N : Manifold} {f : M → N} {U : Set M} {x : M} {S : Along f}

set_option maxHeartbeats 1200000 in
theorem alongOn_of_local (hf : Smooth M N f) (P : PB f) (ho : IsOpen U)
    (hs : ∀ x ∈ U, localAlong P S x) : AlongOn f U S := by
  letI := P.space.topology
  intro a i
  have op := ho.inter (patch_open hf a)
  apply (Support.AtlasComparison.scalars M _ op _).mpr
  intro y hy
  obtain ⟨t,ht⟩ := hs y hy.1
  have hb (z : M) (hz : z ∈ patch f a) :
      f z ∈ (Transport.TB N).baseSet (Transport.index a) := by
    rw [Transport.base]
    simpa only [patch, mem_preimage, extChartAt_source] using hz
  have he : y ∈ P.space.bundle.baseSet (Transport.index a) := by
    rw [P.baseSet]
    exact hb y hy.2
  have hv := SmoothManifolds.SectionExtension.coordinates_smoothAt P.space.bundle
    (s := t.val) (Transport.index a) he (t.property y)
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
  apply (hv.postcomp (ContinuousLinearMap.proj i : Model N →L[ℝ] ℝ).contDiff).congr
  filter_upwards [ht, (patch_open hf a).mem_nhds hy.2] with z hz hz'
  change ((P.space.bundle.trivialization (Transport.index a) ⟨z, t.val z⟩).2) i = _
  rw [P.coordinates _ z (hb z hz'), hz, Transport.alongField, Transport.coordinates a (f z) (by simpa only [patch, mem_preimage, extChartAt_source] using hz')]
  rfl

set_option maxHeartbeats 1200000 in
theorem derivative_comparison (H : IsSmoothMap M.presentation N.presentation f) (P : PB f)
    (h : RiemannianMetric N) (m : P202.MetricData.RiemannianMetric N.presentation)
    (K : Connection (tangentBundle N.presentation)) (D : PC P)
    (hm : Matches h m) (hk : IsLeviCivita m K)
    (hd : IsPullback (tangentBundle N.presentation) K f H P D)
    (ho : IsOpen U) (hx : x ∈ U) (hs : AlongOn f U S) :
    localAlong P S x ∧ ∀ X, derivativeAlong D X S x = alongD f h X S x := by
  have hf := (Support.AtlasComparison.maps M N f).mpr H
  let a := f x
  have ha : x ∈ patch f a := patch_self f x
  have hv := isOpen_extChartAt_source (I := N.model) a
  have he : ∀ᶠ y in 𝓝 x, S y = ∑ i, coeff f S a i y • coordField a i (f y) := by
    filter_upwards [(patch_open hf a).mem_nhds ha] with y hy
    exact along_expansion hy S
  obtain ⟨hl,e⟩ := Transport.pullD_expansion H P h m K D hm hk hd
    (ho.inter (patch_open hf a)) hv ⟨hx,ha⟩ ha (coeff f S a) (coordField a) S
    (hs a) (fun i => extend_smooth a (basis a i)) he
  refine ⟨hl, fun X => ?_⟩
  rw [e, alongD_expand h hf ho hx hs ha]
  apply Finset.sum_congr rfl
  intro j _
  rw [alongD_pull (Z := coordField a j) h hf hv ha (extend_smooth a (basis a j))]
  rfl

end IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus
open Geometry Atlas
open P202.ConnectionData P202.LeviCivitaData P202.PullbackData
open SmoothManifolds.MapData SmoothManifolds.BundleMetricData
open P202.GaussWeingartenData (AdaptedSplitting)
open P202.MetricData (SmoothImmersion)
open P202.CurvatureEquationsData (covariantB)
open Transport (PB PS PC Matches derivativeAlong localAlong nativeField alongBack Comparisons)

theorem coordinateTransport : Specs.IndexGeometry.GEO12.TensorCalculus.coordinateTransport := by
  refine ⟨Transport.smooth_iff, Transport.derivative_eq, Transport.bracket_eq, Transport.frame_eq,
    Transport.nabla_eq, Transport.symbols, ?_⟩
  intro M g
  exact ⟨Transport.metric g, Transport.connection g, Transport.pairing_eq g,
    Transport.isLeviCivita g, Transport.canonical_representative g, Transport.christoffel_eq g⟩

theorem curvatureTransport : Specs.IndexGeometry.GEO12.TensorCalculus.curvatureTransport :=
  ⟨Transport.representative, Transport.curvature_eq, Transport.RAt_eq, Transport.rm_eq,
    Transport.coordinate_curvature, Transport.symmetries, Transport.second_bianchi,
    Transport.ricci_eq, Transport.scalar_eq, Transport.contractions, Transport.contracted_bianchi,
    Transport.dual_action, Transport.mixed_action⟩

theorem pullbackTransport : Specs.IndexGeometry.GEO12.TensorCalculus.pullbackTransport := by
  refine ⟨Transport.pullD_canonical, Transport.pullD_expansion, Transport.pullD_leibniz,
    Transport.pullD_action, ?_⟩
  intro M N f H P h m K D hm hk hd U ho S
  have hf := (Support.AtlasComparison.maps M N f).mpr H
  have he {x : M} (hx : x ∈ U) := derivative_comparison (S := S) H P h m K D hm hk hd ho hx
  exact ⟨⟨fun hs _ hx => (he hx hs).1, alongOn_of_local hf P ho⟩, fun hs _ hx => (he hx hs).2⟩

variable {M N : Manifold} {f : M → N}

theorem native_germ (X : Field M.presentation) (x : M) : Transport.Germ (nativeField X) X x :=
  Eventually.of_forall fun _ => (LinearEquiv.apply_symm_apply _ _).symm

theorem native_cov {g : RiemannianMetric M}
    {m : P202.MetricData.RiemannianMetric M.presentation} {C : Connection (tangentBundle M.presentation)}
    (hm : Matches g m) (hc : IsLeviCivita m C) (X Y : Field M.presentation) :
    nativeField (C.cov X Y) = nabla g (nativeField X) (nativeField Y) := by
  funext x
  apply (tangentEquiv M x).injective
  rw [nativeField, LinearEquiv.apply_symm_apply]
  exact Transport.germ_val (Transport.cov_germ hm hc (native_germ X x) (native_germ Y x))

theorem back_smooth (hf : Smooth M N f) {P : PB f} (t : PS P) :
    AlongOn f univ (alongBack (P := P) t) :=
  alongOn_of_local hf P isOpen_univ fun _ _ =>
    ⟨t, Eventually.of_forall fun _ => (LinearEquiv.apply_symm_apply _ _).symm⟩

set_option maxHeartbeats 5000000 in
theorem immersion_agrees {g : RiemannianMetric M} {h : RiemannianMetric N}
    {i : SmoothImmersion M.presentation N.presentation f} {P : PB f}
    {hp : letI := P.space.topology; SmoothFiberMetric P.space.bundle}
    {W : AdaptedSplitting i P hp} {m : P202.MetricData.RiemannianMetric M.presentation}
    {n : P202.MetricData.RiemannianMetric N.presentation}
    {C : Connection (tangentBundle M.presentation)} {K : Connection (tangentBundle N.presentation)}
    {D : PC P} (G : P202.CurvatureEquationsData.Geometry i P hp W m C D)
    (hm : Matches g m) (hn : Matches h n) (hc : IsLeviCivita m C) (hk : IsLeviCivita n K)
    (hd : IsPullback (tangentBundle N.presentation) K f i.smooth P D)
    (eq : Comparisons g h G) : ImmersionAgreement g h G := by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  let A := fun s => alongBack (P := P) (G.normalLift s)
  have hf := (Support.AtlasComparison.maps M N f).mpr i.smooth
  have compare (X : TangentField M) (S : Along f) (hs : AlongOn f univ S) :
      alongD f h X S = derivativeAlong D X S :=
    funext fun x => ((derivative_comparison i.smooth P h n K D hn hk hd isOpen_univ
      (mem_univ x) hs).2 X).symm
  have b (X Y : Field M.presentation) :
      secondForm h g f (nativeField X) (nativeField Y) = A (G.second X Y) := by
    have ew := (eq.2.1 X Y).1
    have hy : VectorFieldOn M univ (nativeField Y) := Transport.lift_smooth Y
    rw [secondForm, compare _ _ (along_push hf isOpen_univ hy)]
    exact sub_eq_of_eq_add' ew
  have w (X : Field M.presentation) (s) :
      shape h g f (A s) (nativeField X) = nativeField (G.shape s X) ∧
      normalD h g f (nativeField X) (A s) = A (G.CN.cov X s) := by
    have ed := compare (nativeField X) (A s) (back_smooth hf (P := P) _)
    constructor
    · unfold shape
      rw [ed]
      exact funext fun x => (eq.2.2.1 X s x).1
    · unfold normalD
      rw [ed]
      exact funext fun x => (eq.2.2.1 X s x).2.1
  refine ⟨b, w, ?_⟩
  intro X Y Z
  change secondDerivative h g f _ _ _ = A (covariantB G X Y Z)
  have ha (s t) : A (s - t) = A s - A t := by
    funext x
    unfold A alongBack
    rw [Pi.sub_apply, G.normalLift_val, G.normalLift_val, G.normalLift_val]
    exact map_sub (tangentEquiv N (f x)).symm (s.val x).val (t.val x).val
  rw [covariantB, ha, ha, secondDerivative, b, (w X _).2,
    ← native_cov hm hc X Y, ← native_cov hm hc X Z, b, b]

set_option maxHeartbeats 2500000 in
theorem immersionTransport : Specs.IndexGeometry.GEO12.TensorCalculus.immersionTransport := by
  intro M N f g h hi
  obtain ⟨i,di,m,n,C,K,hm,hn,hc,hk,iso,hrest⟩ := Transport.pullD_immersion g h hi.1 hi.2
  refine ⟨i,di,m,n,C,K,hm,hn,hc,hk,iso,?_⟩
  obtain ⟨hp,D,W,G,hp',hd,he⟩ := hrest
  exact ⟨hp,D,W,G,hp',hd,he,immersion_agrees G hm hn hc hk hd he⟩

end IndexGeometry.GEO12.TensorCalculus
