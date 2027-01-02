import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Bochner
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12
open Geometry RicciFlow MetricVariation Bochner TensorCalculus Transport.Native
open Support.SpatialTimeDerivative
namespace HeatIdentity
open private hessEq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HessianTimeDerivative

set_option maxHeartbeats 1600000
variable {M : Manifold} (g : RiemannianMetric M) (x : M)
abbrev Sm (f : M → ℝ) := ScalarOn M Set.univ f

lemma trAdd (A B : Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u v => A u v + B u v) = traceMetric g x A + traceMetric g x B := by
  simp only [traceMetric, mul_add, Finset.sum_add_distrib]

lemma rank (a : Tangent M x →ₗ[ℝ] ℝ) (b : Tangent M x → ℝ) :
    traceMetric g x (fun u v => a u * b v) = a (sharp g x b) := by
  simp only [traceMetric, sharp, map_sum, map_smul, smul_eq_mul, mul_assoc, mul_comm]

lemma lower (v : Tangent M x) : sharp g x (g.g x v) = v := by
  apply metric_ext g
  intro i
  rw [sharp_basis, g.symm x v]

lemma dual (f : M → ℝ) (v : Tangent M x) : g.g x v (gradient g f x) = d f x v :=
  metricDual M g x (mfderiv M.model 𝓘(ℝ, ℝ) f x).toLinearMap v

lemma trDim : traceMetric g x (fun u v => g.g x u v) = M.dim := by
  unfold traceMetric
  simp_rw [← coord_inverse]
  simp [Module.Basis.coord_apply]

lemma pairMetric (B : BilinearField M) :
    pair g (fun y u v => B y u v) (fun y u v => g.g y u v) x =
    traceMetric g x (fun u v => B x u v) := by
  unfold pair
  simp_rw [rank g x (B x _) (g.g x _), lower]

lemma hessPair (f : M → ℝ) :
    pair g (hess g f) (hess g f) x = hessianSq g f x := by
  unfold pair hess hessianSq
  simp_rw [rank g x (g.g x _) (g.g x _), lower]

lemma pairComm (A B : Two M) : pair g A B x = pair g B A x := by
  unfold pair
  rw [← trace_swap g (fun a b => traceMetric g x fun c e => A x a c * B x b e)]
  congr 1
  funext a b
  rw [← trace_swap g (fun c e => A x b c * B x a e)]
  simp only [mul_comm]

lemma pairLin (A B C D : Two M) (r : ℝ) :
    pair g (fun y a b => A y a b + B y a b - r * C y a b) D x =
    pair g A D x + pair g B D x - r * pair g C D x := by
  simp only [pair, sub_mul, add_mul, mul_assoc r, trace_sub, trAdd, trace_scale]

lemma square (f : M → ℝ) (hf : Sm f) (τ : ℝ) :
    let S : Two M := fun y u v => ricci g y u v + hess g f y u v - g.g y u v / (2 * τ)
    pair g S S x =
      pair g (ricci g) (ricci g) x + 2 * pair g (ricci g) (hess g f) x + hessianSq g f x -
      2 * (2*τ)⁻¹ * (scalar g x + laplacian g f x) + ((2*τ)⁻¹)^2 * M.dim := by
  let G : Two M := fun y u v => g.g y u v
  have hr : pair g (ricci g) G x = scalar g x := pairMetric g x (ricciForm g)
  have hh : pair g (hess g f) G x = laplacian g f x :=
    pairMetric g x (firstLinear g (X := gradient g f) (raised_smooth g isOpen_univ (df_smooth hf)))
  have hg : pair g G G x = M.dim := (pairMetric g x g.g).trans (trDim g x)
  let S : Two M := fun y u v => ricci g y u v + hess g f y u v - (2*τ)⁻¹ * G y u v
  have e (D : Two M) : pair g S D x = pair g (ricci g) D x + pair g (hess g f) D x -
      (2*τ)⁻¹ * pair g G D x := pairLin g x _ _ G D _
  dsimp only
  simp only [div_eq_inv_mul]
  change pair g S S x = _
  rw [e, pairComm g x _ S, pairComm g x (hess g f) S, pairComm g x G S,
    e, e, e, pairComm g x (hess g f) (ricci g), pairComm g x G (ricci g),
    pairComm g x G (hess g f), hr, hh, hg, hessPair]
  ring

variable {f k : M → ℝ}
lemma diff (hf : Sm f) : DiffScalar x f := diff_scalar_on isOpen_univ (Set.mem_univ _) hf

lemma gradSm (hf : Sm f) : VectorFieldOn M Set.univ (gradient g f) :=
  raised_smooth g isOpen_univ (df_smooth hf)

lemma lapSm (hf : Sm f) : Sm (laplacian g f) := by
  apply contraction_smooth g (firstLinear g (gradSm g hf)) isOpen_univ
  intro V hv hs Y Z hy hz
  exact g.smooth V hv _ _ (nabla_smooth g hv hy ((gradSm g hf).mono hs)) hz

lemma scSm : Sm (scalar g) := contraction_smooth g (ricciForm g) isOpen_univ (ricciForm_smooth g)

lemma sqSm (hf : Sm f) : Sm (gradSq g f) :=
  g.smooth _ isOpen_univ _ _ (gradSm g hf) (gradSm g hf)

lemma dd (hf : Sm f) (v : Tangent M x) : DiffScalar x (fun y => d f y (extend x v y)) :=
  diff_scalar_on (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (directional_smooth (isOpen_extChartAt_source x) (hf.mono (Set.subset_univ _)) (extend_smooth x v))

lemma heq (hf : Sm f) (u v : Tangent M x) :
    hess g f x u v = d (fun y => d f y (extend x v y)) x u -
      d f x (leviCivita g (extend x v) x u) :=
  hessEq g f x (hf.mono (Set.subset_univ _)) u v

lemma lapAdd (hf : Sm f) (hk : Sm k) :
    laplacian g (fun y => f y + k y) x = laplacian g f x + laplacian g k x := by
  change traceMetric g x (hess g _ x) = traceMetric g x (hess g f x) + traceMetric g x (hess g k x)
  rw [← trAdd]
  congr 1
  funext u v
  rw [heq g x (f := fun y => f y + k y) (hf.add hk), heq g x hf, heq g x hk]
  simp only [d_add (diff _ hf) (diff _ hk), d_add (dd x hf v) (dd x hk v)]
  ring

lemma lapSub (hf : Sm f) (hk : Sm k) :
    laplacian g (fun y => f y - k y) x = laplacian g f x - laplacian g k x := by
  apply eq_sub_of_add_eq
  rw [← lapAdd g x (hf.sub hk) hk]
  simp

lemma dc (c : ℝ) (u : Tangent M x) : d (fun _ => c) x u = 0 := by
  unfold d
  rw [mfderiv_const]
  rfl

lemma lapConst (c : ℝ) : laplacian g (fun _ => c) x = 0 := by
  have e : hess g (fun _ => c) x = fun _ _ => 0 := by
    funext u v
    rw [heq g x (f := fun _ => c) contMDiffOn_const]
    simp only [dc, sub_zero]
  change traceMetric g x (hess g (fun _ => c) x) = _
  rw [e]
  simp [traceMetric]

lemma rankD (f k : M → ℝ) :
    traceMetric g x (fun u v => d f x u * d k x v) = d f x (gradient g k x) :=
  rank g x (mfderiv M.model 𝓘(ℝ, ℝ) f x).toLinearMap (d k x)

lemma lapMul (hf : Sm f) (hk : Sm k) :
    laplacian g (fun y => f y * k y) x =
      f x * laplacian g k x + k x * laplacian g f x + 2 * d f x (gradient g k x) := by
  have e : hess g (fun y => f y * k y) x = fun u v =>
      f x * hess g k x u v + k x * hess g f x u v +
      (d f x u * d k x v + d k x u * d f x v) := by
    funext u v
    rw [heq g x (f := fun y => f y * k y) (hf.mul hk), heq g x hf, heq g x hk]
    simp only [d_mul (diff _ hf) (diff _ hk)]
    erw [d_add ((diff x hf).mul (dd x hk v)) ((diff x hk).mul (dd x hf v)),
      d_mul (diff x hf) (dd x hk v), d_mul (diff x hk) (dd x hf v), extend_self]
    ring
  change traceMetric g x (hess g (fun y => f y * k y) x) = _
  rw [e, trAdd, trAdd, trace_scale, trace_scale, trAdd, rankD, rankD, ← dual g x k, g.symm x,
    dual g x f, two_mul]
  rfl

lemma dDen (hf : Sm f) (τ : ℝ) (v : Tangent M x) :
    d (density τ f) x v = -density τ f x * d f x v := by
  unfold density
  rw [d_scale]
  have hd : d (fun y => Real.exp (-f y)) x v = Real.exp (-f x) * d (fun y => -f y) x v := by
    change mvfderiv M.model (Real.exp ∘ fun y => -f y) x v = _
    rw [mvfderiv_comp_apply x (mdifferentiableAt_iff_differentiableAt.mpr
      (Real.differentiableAt_exp)) (diff x hf.neg), mvfderiv_eq_fderiv,
      (Real.hasDerivAt_exp _).hasFDerivAt.fderiv]
    exact mul_comm _ _
  rw [hd, d_neg]
  ring

lemma lapDen (hf : Sm f) (τ : ℝ) (hv : Sm (density τ f)) :
    laplacian g (density τ f) x = density τ f x * (gradSq g f x - laplacian g f x) := by
  have e : hess g (density τ f) x = fun u v =>
      density τ f x * (d f x u * d f x v - hess g f x u v) := by
    funext u v
    rw [heq g x hv, heq g x hf]
    simp only [dDen _ hf τ]
    rw [d_mul (diff x hv.neg) (dd x hf v), d_neg, dDen x hf, extend_self]
    ring
  change traceMetric g x (hess g (density τ f) x) = _
  rw [e, trace_scale, trace_sub, rankD, ← dual g x f]
  rfl

variable {I : Set ℝ} {t : ℝ} {τ : ℝ → ℝ} {F : ℝ → M → ℝ}
  {G : ℝ → RiemannianMetric M}

abbrev Joint (I : Set ℝ) (F : ℝ → M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2) (I ×ˢ Set.univ)

lemma slice (h : Joint I F) (ht : t ∈ I) : Sm (F t) := by
  have hp : ContMDiffOn M.model (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun y : M => (t,y)) Set.univ := contMDiffOn_const.prodMk contMDiffOn_id
  exact h.comp hp (fun _ hy => ⟨ht,hy⟩)

lemma pos (f : M → ℝ) {r : ℝ} (hr : 0 < r) : 0 < density r f x :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma recover (f : M → ℝ) {r : ℝ} (hr : 0 < r) :
    -Real.log (density r f x) - (M.dim : ℝ) / 2 * Real.log (4 * Real.pi * r) = f x := by
  have h : 0 < 4 * Real.pi * r := by positivity
  unfold density
  rw [Real.log_mul (Real.rpow_pos_of_pos h _).ne' (Real.exp_pos _).ne', Real.log_rpow h, Real.log_exp]
  ring

lemma jointF (hi : Convex ℝ I) (hn : I.Nontrivial) (ht : t ∈ I)
    (hp : ∀ s ∈ I, 0 < τ s) (hd : ∀ s ∈ I, HasDerivWithinAt τ (-1) I s)
    (hv : Joint I (fun s => density (τ s) (F s))) : Joint I F := by
  have h (s) (hs : s ∈ I) : HasDerivWithinAt (fun r => τ r + r) 0 I s := by
    simpa using! (hd s hs).add (hasDerivWithinAt_id s I)
  have he (s) (hs : s ∈ I) : τ t + t - s = τ s := by
    apply sub_eq_iff_eq_add.mpr
    apply hi.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun r => τ r + r)
      (fun r hr => (h r hr).differentiableWithinAt) _ ht hs
    intro r hr
    rw [(h r hr).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_convex hi (hi.nontrivial_iff_nonempty_interior.mp hn) r hr)]
    simp
  let U := I ×ˢ (Set.univ : Set M)
  have hs : Joint I (fun s _ => 4 * Real.pi * τ s : ℝ → M → ℝ) := by
    apply ContMDiffOn.congr (f := fun p : ℝ × M => 4 * Real.pi * (τ t + t - p.1))
      (contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst))
    intro p hq
    rw [he p.1 hq.1]
  have hl (A : ℝ → M → ℝ) (ha : Joint I A) (hp' : ∀ s ∈ I, ∀ y, 0 < A s y) :
      Joint I (fun s y => Real.log (A s y)) := by
    intro p hq
    exact (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr
      (hp' p.1 hq.1 p.2).ne')).comp_contMDiffWithinAt p (ha p hq)
  have a := hl _ hv (fun s hq y => pos y _ (hp s hq))
  have b := hl _ hs (fun s hq y => mul_pos (by positivity) (hp s hq))
  have c : Joint I (fun s y => -Real.log (density (τ s) (F s) y) -
      (M.dim : ℝ) / 2 * Real.log (4 * Real.pi * τ s)) :=
    a.neg.sub (contMDiffOn_const.mul b)
  exact c.congr (fun p hq => (recover p.2 _ (hp p.1 hq.1)).symm)

def rate (r : ℝ) (f : M → ℝ) (y : M) :=
  (M.dim : ℝ) / (2*r) + gradSq g f y - scalar g y - laplacian g f y

lemma fRate (ht : t ∈ I) (hp : ∀ s ∈ I, 0 < τ s) (hd : HasDerivWithinAt τ (-1) I t)
    (hv : ConjugateHeat G I (fun s => density (τ s) (F s))) (hf : Sm (F t)) :
    HasDerivWithinAt (fun s => F s x) (rate (G t) (τ t) (F t) x) I t := by
  have hpos := (pos x (F t) (hp t ht)).ne'
  have hτ := hp t ht
  have hπ := Real.pi_pos
  have h₁ := (hv.2 t ht x).log hpos
  have h₂ := (hd.const_mul (4 * Real.pi)).log (by dsimp; positivity)
  have h := h₁.neg.sub (h₂.const_mul ((M.dim : ℝ) / 2))
  have he : Set.EqOn (fun s => F s x) (fun s => -Real.log (density (τ s) (F s) x) -
      (M.dim : ℝ) / 2 * Real.log (4 * Real.pi * τ s)) I :=
    fun s hs => (recover x _ (hp s hs)).symm
  convert h.congr he (he ht) using 1
  unfold rate
  rw [lapDen (G t) x hf (τ t) (slice (F := fun s => density (τ s) (F s)) hv.1 ht)]
  field_simp
  ring

def tensorD (f : M → ℝ) : Two M := fun y u v => d f y u * d f y v

lemma trD (f : M → ℝ) : traceMetric g x (tensorD f x) = gradSq g f x :=
  (rankD g x f f).trans (dual g x f _).symm

lemma pairD (B : BilinearField M) (f : M → ℝ) :
    pair g (fun y u v => B y u v) (tensorD f) x = B x (gradient g f x) (gradient g f x) := by
  have e (a b : Tangent M x) :
      traceMetric g x (fun c z => B x a c * tensorD f x b z) =
        B x a (gradient g f x) * d f x b := by
    unfold tensorD
    simp_rw [mul_left_comm (B x a _) (d f x b), trace_scale]
    rw [rank g x (B x a) (d f x), mul_comm]
    rfl
  unfold pair
  simp_rw [e]
  exact rank g x ((B x).flip (gradient g f x)) (d f x)

lemma gradRate (hi : Convex ℝ I) (hg : IsFlow G I) (ht : t ∈ I) (hf : Joint I F)
    (hk : ∀ y, HasDerivWithinAt (fun s => F s y) (k y) I t) :
    HasDerivWithinAt (fun s => gradSq (G s) (F s) x)
      (2 * ricci (G t) x (gradient (G t) (F t) x) (gradient (G t) (F t) x) +
        2 * d k x (gradient (G t) (F t) x)) I t := by
  have h (w : Tangent M x) : HasDerivWithinAt (fun s => d (F s) x w) (d k x w) I t := by
    have ho := isOpen_extChartAt_source (I := M.model) x
    have hx := mem_extChartAt_source (I := M.model) x
    have a := spatialRate (F := F) (R := k) ho hi ht
      (hf.mono (Set.prod_mono (Set.Subset.refl I) (Set.subset_univ _)))
      (extend_smooth x w) (fun y _ => hk y)
    simpa only [extend_self] using a.2 x hx
  let B : Two M := fun y u v => -2 * ricci (G t) y u v
  let L : Two M := fun y u v => d k y u * d (F t) y v + d (F t) y u * d k y v
  have a := traceRate (G := G) (h := B) x (hg.2 t ht) (fun s => tensorD (F s)) L
    (fun v w => (h v).mul (h w))
  simp only [trD] at a
  convert a using 1
  unfold B L
  have b : pair (G t) (ricci (G t)) (tensorD (F t)) x =
      ricci (G t) x (gradient (G t) (F t) x) (gradient (G t) (F t) x) :=
    pairD (G t) x (ricciForm (G t)) (F t)
  rw [pair_scale, b, trAdd, rankD, rankD, ← dual (G t) x (F t), (G t).symm x, dual]
  ring

def A (f : M → ℝ) (y : M) := 2 * laplacian g f y - gradSq g f y + scalar g y
def B (r : ℝ) (f : M → ℝ) (y : M) := r * A g f y + f y - M.dim
def drift (f k : M → ℝ) (y : M) :=
  laplacian g k y - 2 * d k y (gradient g f y)

lemma smC (c : ℝ) : Sm (M := M) (fun _ => c) := contMDiffOn_const
lemma smA (hf : Sm f) : Sm (A g f) :=
  (((smC 2).mul (lapSm g hf)).sub (sqSm g hf)).add (scSm g)
lemma smB (hf : Sm f) (r : ℝ) : Sm (B g r f) :=
  (((smC r).mul (smA g hf)).add hf).sub (smC _)

lemma driftB (hf : Sm f) (r : ℝ) :
    drift g f (B g r f) x = r * drift g f (A g f) x + laplacian g f x - 2 * gradSq g f x := by
  have ha := smA g hf
  have hr : Sm (fun y => r * A g f y) := (smC r).mul ha
  have hb : Sm (fun y => r * A g f y + f y) := hr.add hf
  unfold drift B
  rw [lapSub g x hb (smC (M.dim : ℝ)), lapAdd g x hr hf, laplacian_scale, lapConst,
    d_sub (diff x hb) (diff x (smC (M.dim : ℝ))), d_add (diff x hr) (diff x hf),
    d_scale, dc, ← dual g x f]
  unfold gradSq
  ring

lemma driftA (hf : Sm f) (r : ℝ) :
    let X := gradient g f x
    let k := rate g r f
    2 * (laplacian g k x + 2 * pair g (ricci g) (hess g f) x) -
      (2 * ricci g x X X + 2 * d k x X) +
      (laplacian g (scalar g) x + 2 * pair g (ricci g) (ricci g) x) =
    -drift g f (A g f) x + 2 * (pair g (ricci g) (ricci g) x +
      2 * pair g (ricci g) (hess g f) x + hessianSq g f x) := by
  have hl := lapSm g hf
  have hq := sqSm g hf
  have hs := scSm g
  have hc := smC (M := M) ((M.dim : ℝ) / (2*r))
  have ha : Sm (fun y => 2 * laplacian g f y) := (smC 2).mul hl
  have hb : Sm (fun y => 2 * laplacian g f y - gradSq g f y) := ha.sub hq
  have hu : Sm (fun y => (M.dim : ℝ) / (2*r) + gradSq g f y) := hc.add hq
  have hw : Sm (fun y => (M.dim : ℝ) / (2*r) + gradSq g f y - scalar g y) := hu.sub hs
  have bo : laplacian g (gradSq g f) x / 2 = hessianSq g f x +
      g.g x (gradient g f x) (gradient g (laplacian g f) x) +
      ricci g x (gradient g f x) (gradient g f x) := scalarBochner M g f hf x
  rw [dual] at bo
  dsimp only [drift]
  unfold rate A
  rw [lapSub g x hw hl, lapSub g x hu hs,
    lapAdd g x hc hq, lapConst, lapAdd g x hb hs, lapSub g x ha hq, laplacian_scale,
    d_sub (diff x hw) (diff x hl),
    d_sub (diff x hu) (diff x hs), d_add (diff x hc) (diff x hq), dc,
    d_add (diff x hb) (diff x hs), d_sub (diff x ha) (diff x hq), d_scale]
  linarith only [bo]

lemma bRate (hi : Convex ℝ I) (hg : IsFlow G I) (ht : t ∈ I) (hf : Joint I F)
    (hp : 0 < τ t) (hd : HasDerivWithinAt τ (-1) I t)
    (hk : ∀ y, HasDerivWithinAt (fun s => F s y) (rate (G t) (τ t) (F t) y) I t) :
    let S : Two M := fun y u w => ricci (G t) y u w + hess (G t) (F t) y u w -
      (G t).g y u w / (2 * τ t)
    HasDerivWithinAt (fun s => B (G s) (τ s) (F s) x)
      (-drift (G t) (F t) (B (G t) (τ t) (F t)) x + 2 * τ t * pair (G t) S S x) I t := by
  have hs := slice hf ht
  have l := laplacianFlow M G I hi hg F hf t ht _ hk x
  have q := gradRate x hi hg ht hf hk
  have a := ((l.const_mul 2).sub q).add (scalarFlow M G I hi hg t ht x)
  have b := ((hd.mul a).add (hk x)).sub_const (M.dim : ℝ)
  dsimp only
  convert b using 1
  all_goals try rfl
  rw [driftB _ _ hs, square _ _ _ hs, driftA _ _ hs]
  unfold rate A
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

end HeatIdentity
open HeatIdentity
set_option maxHeartbeats 1600000 in
theorem localConjugateHeat : Specs.IndexGeometry.GEO12.localConjugateHeat := by
  intro M G I hi hg τ F hp hd hv t ht x
  by_cases hn : I.Nontrivial
  swap
  · dsimp only
    rw [hasDerivWithinAt_iff_tendsto_slope, (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem ht]
    simp
  have hf := jointF (F := F) hi hn ht hp hd hv.1
  have hs := slice hf ht
  have hu := slice (F := fun s => density (τ s) (F s)) hv.1 ht
  have hb := bRate x hi hg ht hf (hp t ht) (hd t ht) (fun y => fRate y ht hp (hd t ht) hv hs)
  have h := hb.mul (hv.2 t ht x)
  dsimp only
  convert h using 1
  all_goals try rfl
  have e : defect (G t) (τ t) (F t) =
      fun y => B (G t) (τ t) (F t) y * density (τ t) (F t) y := rfl
  rw [e, lapMul _ _ (smB _ hs _) hu]
  unfold drift
  rw [← dual (G t) x (B _ _ _), (G t).symm x, dual, dDen x hs,
    ← dual (G t) x (F t), (G t).symm x, dual]
  ring
end IndexGeometry.GEO12
