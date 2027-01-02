import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EntropyLower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EntropyReverseHeat
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EntropySobolev
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open MeasureTheory Set
namespace IndexGeometry.GEO12.EntropyLower
open Geometry RicciFlow MetricVariation EntropyProof HeatIdentity
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold}
set_option maxHeartbeats 1000000

lemma density_potential {u : M → ℝ} (hu : ∀ x, 0 < u x) {r : ℝ} (hr : 0 < r) :
    density r (potential r u) = u := by
  funext x
  have hp : 0 < 4 * Real.pi * r := by positivity
  unfold density potential
  rw [Real.rpow_def_of_pos hp, ← Real.exp_add]
  convert Real.exp_log (hu x) using 2
  ring

lemma mass (hM : Closed M) {g : ℝ → RiemannianMetric M} {I : Set ℝ}
    (hi : Convex ℝ I) (hg : IsFlow g I) (V : ∀ s, Volume (g s))
    {u : ℝ → M → ℝ} (hu : ConjugateHeat g I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => ∫ x, u s x ∂(V s).measure.μ) 0 I t := by
  let : CompactSpace M := hM.1
  have facts := measureFacts M hM (g t) (V t)
  let := facts.1
  let d := fun s x => -laplacian (g s) (u s) x + scalar (g s) x * u s x
  have hc : ContinuousOn (fun p : ℝ × M => d p.1 p.2 - scalar (g p.1) p.2 * u p.1 p.2)
      (I ×ˢ univ) := by
    simp only [d, add_sub_cancel_right]
    exact (lapJoint hi hg.1 (F := u) hu.1).continuousOn.neg
  have h := movingIntegral V hi ht (ratioCont M g I hg.1 t ht)
    (fun s _ => facts.2.2 _ (V s)) (fun s hs x => volumeFlow x hg hs (basis x))
    u d (fun s hs => cont (slice (F := u) hu.1 hs)) hc hu.2
  simp only [d, add_sub_cancel_right, integral_neg,
    laplacianZero bridge M hM (g t) (V t) _ (slice (F := u) hu.1 ht), neg_zero] at h
  exact h

lemma trial (hM : Closed M) {g : ℝ → RiemannianMetric M} {t : ℝ} (ht : 0 ≤ t)
    (hg : IsFlow g (Icc 0 t)) (V : ∀ s, Volume (g s))
    {u : ℝ → M → ℝ} (hu : ConjugateHeat g (Icc 0 t) u)
    (hp : ∀ s ∈ Icc 0 t, ∀ x, 0 < u s x) (hn : Normalized (V t) (u t))
    {r : ℝ} (hr : 0 < r) :
    Normalized (V 0) (u 0) ∧
    entropy (g 0) (V 0) (t+r) (potential (t+r) (u 0)) ≤
      entropy (g t) (V t) r (potential r (u t)) := by
  let I := Icc 0 t
  have hi : Convex ℝ I := convex_Icc 0 t
  have h0 : 0 ∈ I := left_mem_Icc.mpr ht
  have ht' : t ∈ I := right_mem_Icc.mpr ht
  let m := fun s => ∫ x, u s x ∂(V s).measure.μ
  have hd (s) (hs : s ∈ I) : HasDerivWithinAt m 0 I s := mass hM hi hg V hu hs
  have cm : ContinuousOn m I := fun s hs => (hd s hs).continuousWithinAt
  have hm : MonotoneOn m I := monotoneOn_of_hasDerivWithinAt_nonneg hi cm
    (f' := fun _ => 0) (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    (fun _ _ => le_rfl)
  have ha : AntitoneOn m I := antitoneOn_of_hasDerivWithinAt_nonpos hi cm
    (f' := fun _ => 0) (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    (fun _ _ => le_rfl)
  have normalizedAt (s) (hs : s ∈ I) : Normalized (V s) (u s) :=
    ⟨slice (F := u) hu.1 hs, hp s hs,
      (le_antisymm (hm hs ht' hs.2) (ha hs ht' hs.2)).trans hn.2.2⟩
  refine ⟨normalizedAt 0 h0, ?_⟩
  let τ := fun s => t + r - s
  let f := fun s => potential (τ s) (u s)
  have hτ (s) (hs : s ∈ I) : 0 < τ s := sub_pos.mpr (lt_of_le_of_lt hs.2 (by linarith))
  have dt (s) (_ : s ∈ I) : HasDerivWithinAt τ (-1) I s := by
    simpa [τ] using ((hasDerivAt_id' s).const_sub (t+r)).hasDerivWithinAt (s := I)
  have eq (s) (hs : s ∈ I) : density (τ s) (f s) = u s :=
    density_potential (hp s hs) (hτ s hs)
  have hc : ConjugateHeat g I (fun s => density (τ s) (f s)) := by
    refine ⟨hu.1.congr (fun p h => congrFun (eq p.1 h.1) p.2), ?_⟩
    intro s hs x
    dsimp only
    rw [eq s hs]
    exact (hu.2 s hs x).congr (fun y hy => congrFun (eq y hy) x) (congrFun (eq s hs) x)
  have nd (s) (hs : s ∈ I) : Normalized (V s) (density (τ s) (f s)) :=
    (eq s hs).symm ▸ normalizedAt s hs
  let W := fun s => entropy (g s) (V s) (τ s) (f s)
  let D := fun s => 2 * τ s * ∫ x, pair (g s) (shrink (g s) (τ s) (f s))
    (shrink (g s) (τ s) (f s)) x * density (τ s) (f s) x ∂(V s).measure.μ
  have dw (s) (hs : s ∈ I) : HasDerivWithinAt W (D s) I s :=
    (perelmanEntropy M hM g I hi hg V τ f hτ dt hc nd s hs).1
  have hD (s) (hs : s ∈ interior I) : 0 ≤ D s := by
    have hs' := interior_subset hs
    refine mul_nonneg (mul_nonneg (by norm_num) (hτ s hs').le) (integral_nonneg fun x => ?_)
    obtain ⟨B,hB⟩ := (spatial (g s) (τ s) (f s)
      (smoothF _ _ (hτ s hs') (nd s hs').1)).2 x
    exact mul_nonneg (pairPositive _ _ _ B hB).1 ((nd s hs').2.1 x).le
  have hw := monotoneOn_of_hasDerivWithinAt_nonneg hi
    (show ContinuousOn W I from fun s hs => (dw s hs).continuousWithinAt)
    (fun s hs => (dw s (interior_subset hs)).mono interior_subset) hD
  simpa [W,f,τ] using hw h0 ht' ht

def TrialLower : Prop :=
  ∀ (N : Manifold) [Nonempty N], Closed N → ∀ (g : RiemannianMetric N)
    (V : Volume g) (a b : ℝ), 0 < a → a ≤ b →
    ∃ C : ℝ, ∀ τ ∈ Icc a b, ∀ u, Normalized V u →
      C ≤ entropy g V τ (potential τ u)

lemma nonemptyTrials [Nonempty M] (hM : Closed M) (g : RiemannianMetric M)
    (V : Volume g) (τ : ℝ) :
    {w | ∃ u, Normalized V u ∧ w = entropy g V τ (potential τ u)}.Nonempty := by
  have facts := measureFacts M hM g V
  let := facts.1
  let := facts.2.1
  have h : 0 < V.measure.μ.real univ :=
    ENNReal.toReal_pos ((isOpen_univ.measure_pos V.measure.μ univ_nonempty).ne') (measure_ne_top _ _)
  let u : M → ℝ := fun _ => (V.measure.μ.real univ)⁻¹
  refine ⟨_,u,⟨smC _, fun _ => inv_pos.mpr h, ?_⟩,rfl⟩
  simp [u,integral_const,smul_eq_mul,h.ne']

theorem uniform_of_trial (hl : TrialLower) : Specs.IndexGeometry.GEO12.EntropyLower.uniformLower := by
  intro N hN hn g V a b ha hab
  obtain ⟨C,hC⟩ := hl N hn g V a b ha hab
  refine ⟨C, fun τ hτ => le_csInf (nonemptyTrials hn g V τ) ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hC τ hτ u hu

theorem comparison_of_trial (hl : TrialLower) :
    Specs.IndexGeometry.GEO12.EntropyLower.comparison := by
  intro N g T h V t ht r hr
  obtain ⟨hn,hconn,_,hg,_⟩ := h
  let := hconn
  rcases ht.1.eq_or_lt with e|ht0
  · subst t
    simp
  have sub : Icc 0 t ⊆ Ico 0 T := fun _ hs => ⟨hs.1,lt_of_le_of_lt hs.2 ht.2⟩
  have flow : IsFlow g (Icc 0 t) :=
    ⟨fun U ho X Y hx hy => (hg.1 U ho X Y hx hy).mono (prod_mono sub Subset.rfl),
      fun s hs x v w => (hg.2 s (sub hs) x v w).mono sub⟩
  have hr' : 0 < r^2 := by positivity
  obtain ⟨C,hC⟩ := hl N hn (g 0) (V 0) (t+r^2) (t+r^2) (by positivity) le_rfl
  apply le_csInf (nonemptyTrials hn (g t) (V t) _)
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨u,hu,ez,hp⟩ := entropyReverseHeat N hn g t ht0 flow z hz.1 hz.2.1
  subst z
  obtain ⟨h0,hw⟩ := trial hn ht0.le flow V hu hp hz hr'
  refine le_trans (csInf_le ?_ ⟨u 0,h0,rfl⟩) hw
  refine ⟨C,?_⟩
  rintro _ ⟨w,hw',rfl⟩
  exact hC _ ⟨le_rfl,le_rfl⟩ w hw'

/-- Jensen for the probability measure with density u, via the tangent at B. -/
lemma logMoment {X : Type} [MeasurableSpace X] {ν : Measure X} {u : X → ℝ}
    (hu : ∀ x, 0 < u x) (hi : Integrable u ν) (hn : ∫ x, u x ∂ν = 1)
    (hl : Integrable (fun x => Real.log (u x) * u x) ν)
    {δ B : ℝ} (hb : 0 < B) (hm : Integrable (fun x => u x ^ δ * u x) ν)
    (h : (∫ x, u x ^ δ * u x ∂ν) ≤ B) :
    δ * (∫ x, Real.log (u x) * u x ∂ν) ≤ Real.log B := by
  have hpt (x : X) : δ * (Real.log (u x) * u x) ≤
      (u x ^ δ * u x) / B + (Real.log B - 1) * u x := by
    have hp := Real.rpow_pos_of_pos (hu x) δ
    have ht := Real.log_le_sub_one_of_pos (div_pos hp hb)
    rw [Real.log_div hp.ne' hb.ne', Real.log_rpow (hu x)] at ht
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [mul_le_mul_of_nonneg_right ht (hu x).le]
  have H := integral_mono (hl.const_mul δ) ((hm.div_const B).add
    (hi.const_mul (Real.log B - 1))) hpt
  simp only [Pi.add_apply] at H
  rw [integral_add (hm.div_const B) (hi.const_mul _), integral_div,
    integral_const_mul, integral_const_mul, hn] at H
  linarith only [H, (div_le_one hb).mpr h]

lemma absorb {δ C p a E : ℝ} (hd : 0 < δ) (hc : 0 < C) (hp : 0 < p)
    (ha : 0 < a) (he : 0 ≤ E) :
    Real.log (C * (1 + E) ^ p) ≤
      δ * (a * E + (Real.log C + p * (a * δ / p - 1 - Real.log (a * δ / p))) / δ) := by
  have hy : 0 < 1 + E := by positivity
  have hx : 0 < a * δ / p := by positivity
  have h := Real.log_le_sub_one_of_pos (mul_pos hx hy)
  rw [Real.log_mul hx.ne' hy.ne'] at h
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hy p).ne', Real.log_rpow hy]
  have eq : p * (a * δ / p * (1 + E)) = a * δ * (1 + E) := by field_simp
  have eq' : p * (a * δ / p) = a * δ := by field_simp
  rw [mul_add, mul_div_cancel₀ _ hd.ne']
  linarith only [eq, eq', mul_le_mul_of_nonneg_left h hp.le]

/-- The Dirichlet energy of twice the square root of the density. -/
def fisher (g : RiemannianMetric M) (V : Volume g) (τ : ℝ) (u : M → ℝ) :=
  ∫ x, gradSq g (potential τ u) x * u x ∂V.measure.μ

/-- Moment form of the fixed metric Sobolev inequality, q = 2(1+δ). -/
def MomentBound : Prop :=
  ∀ (N : Manifold) [Nonempty N], Closed N → ∀ (g : RiemannianMetric N)
    (V : Volume g), ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ τ : ℝ, 0 < τ → ∀ u, Normalized V u →
      (∫ x, u x ^ δ * u x ∂V.measure.μ) ≤ C * (1 + fisher g V τ u) ^ (1 + δ)

lemma grad_nonneg (g : RiemannianMetric M) (f : M → ℝ) (x : M) : 0 ≤ gradSq g f x := by
  unfold gradSq
  by_cases h : gradient g f x = 0
  · simp [h]
  exact (g.positive _ _ h).le

theorem trial_of_moment (hm : MomentBound) : TrialLower := by
  intro N hN hn g V a b ha hab
  let : CompactSpace N := hn.1
  let := (measureFacts N hn g V).1
  obtain ⟨δ,C,hd,hC,hS⟩ := hm N hn g V
  let p := 1 + δ
  have hp : 0 < p := by unfold p; positivity
  let L := (Real.log C + p * (a * δ / p - 1 - Real.log (a * δ / p))) / δ
  obtain ⟨k,hk⟩ := (isCompact_univ.image (cont (scSm g))).bddBelow
  let K := b * min k 0 - (N.dim : ℝ) / 2 * Real.log (4 * Real.pi * b) - N.dim
  refine ⟨K - L, ?_⟩
  intro τ hτ u hu
  have ht := ha.trans_le hτ.1
  let f := potential τ u
  have eq : density τ f = u := density_potential hu.2.1 ht
  have sf : Sm f := smoothF τ f ht (by rw [eq]; exact hu.1)
  have cu := cont hu.1
  have cg := cont (sqSm g sf)
  have cl : Continuous (fun x => Real.log (u x)) := cu.log (fun x => (hu.2.1 x).ne')
  have integ {F : N → ℝ} (h : Continuous F) : Integrable F V.measure.μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let E := fisher g V τ u
  have hE : 0 ≤ E := integral_nonneg fun x => mul_nonneg (grad_nonneg g f x) (hu.2.1 x).le
  have cm : Continuous (fun x => u x ^ δ * u x) :=
    (cu.rpow_const (fun x => Or.inl (hu.2.1 x).ne')).mul cu
  have hlog : (∫ x, Real.log (u x) * u x ∂V.measure.μ) ≤ a * E + L :=
    le_of_mul_le_mul_left ((logMoment hu.2.1 (integ cu) hu.2.2 (integ (cl.mul cu))
      (mul_pos hC (Real.rpow_pos_of_pos (by change 0 < 1 + E; positivity) p))
      (integ cm) (hS τ ht u hu)).trans (absorb hd hC hp ha hE)) hd
  let F := fun x => (τ * (scalar g x + gradSq g f x) + f x - N.dim) * u x
  have cF : Continuous F :=
    (((continuous_const.mul ((cont (scSm g)).add cg)).add (cont sf)).sub continuous_const).mul cu
  have hpt (x : N) : K * u x + a * (gradSq g f x * u x) - Real.log (u x) * u x ≤ F x := by
    have hs : min k 0 ≤ scalar g x := (min_le_left _ _).trans (hk ⟨x,mem_univ _,rfl⟩)
    have hR := (mul_le_mul_of_nonpos_right hτ.2 (min_le_right k 0)).trans
      (mul_le_mul_of_nonneg_left hs ht.le)
    have hG := mul_le_mul_of_nonneg_right hτ.1 (grad_nonneg g f x)
    have hl := Real.log_le_log (show 0 < 4 * Real.pi * τ by positivity)
      (mul_le_mul_of_nonneg_left hτ.2 (by positivity))
    have hdim := mul_le_mul_of_nonneg_left hl (show 0 ≤ (N.dim : ℝ) / 2 by positivity)
    have h1 : K + a * gradSq g f x - Real.log (u x) ≤
        τ * (scalar g x + gradSq g f x) + f x - N.dim := by
      unfold K
      rw [show f x = -Real.log (u x) - (N.dim : ℝ) / 2 * Real.log (4 * Real.pi * τ) from rfl]
      linarith only [hR,hG,hdim]
    unfold F
    linarith only [mul_le_mul_of_nonneg_right h1 (hu.2.1 x).le]
  have i1 := (integ cu).const_mul K
  have i2 := (integ (cg.mul cu)).const_mul a
  have i3 := integ (cl.mul cu)
  have H := integral_mono ((i1.add i2).sub i3) (integ cF) hpt
  simp only [Pi.sub_apply] at H
  rw [integral_sub (i1.add i2) i3] at H
  simp only [Pi.add_apply] at H
  rw [integral_add i1 i2, integral_const_mul,
    integral_const_mul, hu.2.2] at H
  change K * 1 + a * E - (∫ x, Real.log (u x) * u x ∂V.measure.μ) ≤ _ at H
  change K - L ≤ entropy g V τ f
  unfold entropy
  rw [eq]
  change K - L ≤ ∫ x, F x ∂V.measure.μ
  linarith only [hlog,H]

lemma fisher_eq {g : RiemannianMetric M} (V : Volume g) {τ : ℝ} (ht : 0 < τ)
    {u : M → ℝ} (hu : Normalized V u) {z : M → ℝ} (hz : Sm z)
    (hp : ∀ x, 0 < z x) (he : ∀ x, z x ^ 2 = u x) :
    fisher g V τ u = 4 * ∫ x, gradSq g z x ∂V.measure.μ := by
  let f := potential τ u
  have eq : density τ f = u := density_potential hu.2.1 ht
  have sf : Sm f := smoothF τ f ht (by rw [eq]; exact hu.1)
  have ez : u = fun x => z x * z x := funext fun x => (he x).symm.trans (sq _)
  unfold fisher
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hd (v : Tangent M x) : 2 * g.g x v (gradient g z x) =
      -z x * g.g x v (gradient g f x) := by
    rw [dual, dual]
    have h := dDen x sf τ v
    rw [eq, ez, TensorCalculus.d_mul (HeatIdentity.diff x hz) (HeatIdentity.diff x hz)] at h
    apply mul_left_cancel₀ (hp x).ne'
    linarith only [h]
  have h1 := hd (gradient g f x)
  rw [g.symm x (gradient g f x) (gradient g z x)] at h1
  change gradSq g f x * u x = 4 * gradSq g z x
  rw [← he]
  unfold gradSq
  linarith only [congrArg (fun v : ℝ => z x * v) h1, hd (gradient g z x)]

theorem moment_of_sobolev : MomentBound := by
  intro N hN hn g V
  obtain ⟨δ,C,hd,hC,h⟩ := entropySobolev N hn g V
  refine ⟨δ,C,hd,hC,?_⟩
  intro τ ht u hu
  let z := fun x => Real.sqrt (u x)
  have hp (x) : 0 < z x := Real.sqrt_pos.2 (hu.2.1 x)
  have ez (x) : z x ^ 2 = u x := Real.sq_sqrt (hu.2.1 x).le
  have hz : Sm z := by
    intro x hx
    exact (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_sqrt
      (hu.2.1 x).ne')).comp_contMDiffWithinAt x (hu.1 x hx)
  rw [fisher_eq V ht hu hz hp ez]
  refine le_trans (le_of_eq ?_) (h z hz hp (by simp_rw [ez]; exact hu.2.2))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [Real.rpow_mul (hp x).le, Real.rpow_two, ez, Real.rpow_add (hu.2.1 x), Real.rpow_one, mul_comm]

/-- Every normalized trial at a positive scale has a common lower bound
when the scale stays in a compact subinterval of the positive reals. -/
theorem trialLower : TrialLower := trial_of_moment moment_of_sobolev

theorem uniformLower : Specs.IndexGeometry.GEO12.EntropyLower.uniformLower :=
  uniform_of_trial trialLower

theorem comparison : Specs.IndexGeometry.GEO12.EntropyLower.comparison :=
  comparison_of_trial trialLower

end IndexGeometry.GEO12.EntropyLower
