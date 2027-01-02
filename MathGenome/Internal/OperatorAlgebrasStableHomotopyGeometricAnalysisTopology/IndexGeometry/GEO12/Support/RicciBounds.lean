import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Multilinear.Curry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricVariation
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Bernstein
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciHeatTerms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciRateTerms

noncomputable section
open Set Filter Topology
namespace IndexGeometry.GEO12.RicciBounds
open Geometry RicciFlow Parabolic
variable {M : Manifold}

theorem jetNorm_zero (g : RiemannianMetric M) (x : M) : jetNorm g 0 x = rmNorm g x := by
  simp only [jetNorm, contraction, jet, rmNorm]
  <;> rfl

def z (g : ℝ → RiemannianMetric M) (m : ℕ) (t : ℝ) (x : M) := jetNorm (g t) m x
def y (g : ℝ → RiemannianMetric M) (m : ℕ) (t : ℝ) (x : M) := (z g m t x)^2

lemma z_nn (g : ℝ → RiemannianMetric M) (m : ℕ) (t : ℝ) (x : M) : 0 ≤ z g m t x :=
  Real.sqrt_nonneg _

def reaction (C : ℝ) (m : ℕ) (u : ℕ → ℝ) :=
  C * ∑ i ∈ Finset.range (m+1), u m * u i * u (m-i)

def EnergyAt (n m : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ {M : Manifold}, M.dim = n → Closed M →
    ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ), Convex ℝ I → IsFlow g I →
    ContinuousOn (Function.uncurry (y g m)) (I ×ˢ univ) ∧
    ∀ a ∈ I, ∀ t ∈ I, a < t → ScalarOn M univ (y g m t) ∧
      ∀ x, ∃ d, HasDerivWithinAt (fun r => y g m r x) d (Iio t) t ∧
        d - laplacian (g t) (y g m t) x ≤
          reaction c m (fun i => z g i t x) - 2 * y g (m+1) t x

def EnergyEstimate (n : ℕ) (C : ℕ → ℝ) : Prop :=
  (∀ m, 0 ≤ C m) ∧ ∀ {M : Manifold}, M.dim = n → Closed M →
    ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ), Convex ℝ I → IsFlow g I →
    ∀ m, ContinuousOn (Function.uncurry (y g m)) (I ×ˢ univ) ∧
    ∀ a ∈ I, ∀ t ∈ I, a < t → ScalarOn M univ (y g m t) ∧
      ∀ x, ∃ d, HasDerivWithinAt (fun r => y g m r x) d (Iio t) t ∧
        d - laplacian (g t) (y g m t) x ≤
          reaction (C m) m (fun i => z g i t x) - 2 * y g (m+1) t x

def factor (C B : ℝ) (m : ℕ) := C * (m+1 : ℕ) * B^2

lemma reaction_le {m : ℕ} {u : ℕ → ℝ} {C B : ℝ} (hc : 0 ≤ C) (hb : 1 ≤ B)
    (hu : ∀ i, 0 ≤ u i) (h : ∀ i < m, u i ≤ B) (h0 : u 0 ≤ B) :
    reaction C m u ≤ factor C B m * (1 + (u m)^2) := by
  have bp : 0 ≤ B := by linarith
  have um := hu m
  have one : u m ≤ 1 + (u m)^2 := by nlinarith [sq_nonneg (u m - 1)]
  have edge : u m * u 0 * u m ≤ B^2 * (1 + (u m)^2) := by
    nlinarith only [sq_nonneg B, mul_le_mul_of_nonneg_right
      (h0.trans (show B ≤ B^2 by nlinarith)) (sq_nonneg (u m))]
  unfold reaction factor
  rw [mul_assoc C, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_assoc _ (B^2)]
  apply le_trans (Finset.sum_le_sum (s := Finset.range (m+1))
    (g := fun _ => B^2 * (1 + (u m)^2)) ?_)
  · simp
  intro i hi
  have lt := Finset.mem_range.mp hi
  by_cases e : i = 0
  · simpa [e] using edge
  by_cases f : i = m
  · simpa [f, mul_assoc, mul_comm, mul_left_comm] using edge
  rw [mul_assoc, mul_comm (B^2)]
  refine mul_le_mul one ?_ (mul_nonneg (hu _) (hu _)) (by positivity)
  rw [sq]
  exact mul_le_mul (h i (by omega)) (h _ (by omega)) (hu _) bp

theorem uniform_lower {n : ℕ} {C : ℕ → ℝ} (H : EnergyEstimate n C)
    (B : ℝ) (m : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {M : Manifold}, M.dim = n → Closed M →
      ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ), Convex ℝ I → IsFlow g I →
      (∀ t ∈ I, ∀ x, rmNorm (g t) x ≤ B) →
      ∀ s ∈ I, ∀ t ∈ I, s + δ ≤ t → ∀ x, ∀ j ≤ m, z g j t x ≤ R := by
  induction m generalizing δ with
  | zero =>
    refine ⟨max 1 B, le_max_left .., ?_⟩
    intro M _ _ g I _ _ bd s _ t ht _ x j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    unfold z
    rw [jetNorm_zero]
    exact (bd t ht x).trans (le_max_right ..)
  | succ m ih =>
    obtain ⟨R,hR,lower⟩ := ih (δ/2) (by positivity)
    have rp : 0 ≤ R := by linarith
    have fp (i : ℕ) : 0 ≤ factor (C i) R i := by
      have := H.1 i
      unfold factor
      positivity
    obtain ⟨L,step⟩ := metricBernsteinStep (δ/2) (R^2) (factor (C (m+1)) R (m+1))
      (factor (C m) R m * (1+R^2)) (by positivity) (fp _)
    refine ⟨max R (Real.sqrt L), hR.trans (le_max_left ..), ?_⟩
    intro M dim closed g I cv flow bd s hs t ht gap x j hj
    let a := t - δ/2
    have sub : Icc a t ⊆ I := fun r hr =>
      cv.ordConnected.out hs ht ⟨by dsimp [a] at hr; linarith [hr.1],hr.2⟩
    have low (r : ℝ) (hr : r ∈ Icc a t) (w : M) :=
      lower dim closed g I cv flow bd s hs r (sub hr)
        (by dsimp [a] at hr; linarith [hr.1]) w
    have sqbd (r : ℝ) (hr : r ∈ Icc a t) (w : M) : y g m r w ≤ R^2 :=
      pow_le_pow_left₀ (z_nn ..) (low r hr w m le_rfl) 2
    have en := H.2 dim closed g I cv flow
    have cont (i : ℕ) := (en i).1.mono (Set.prod_mono sub (Subset.rfl : (univ : Set M) ⊆ univ))
    have atime : a ∈ I := sub ⟨le_rfl, by unfold a; linarith⟩
    have endtime : t ∈ Icc a t := ⟨by unfold a; linarith,le_rfl⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · apply le_max_of_le_right
      apply Real.le_sqrt_of_sq_le
      change y g (m+1) t x ≤ L
      refine step closed g (y g (m+1)) (y g m) a t (by unfold a; ring)
        (cont _) (cont _) (fun r hr w => ⟨sq_nonneg _,sq_nonneg _,sqbd r hr w⟩) ?_ x
      intro r hr w
      have hr' := Ioc_subset_Icc_self hr
      obtain ⟨sm,hm⟩ := (en m).2 a atime r (sub hr') hr.1
      obtain ⟨sp,hp⟩ := (en (m+1)).2 a atime r (sub hr') hr.1
      obtain ⟨p,dp,ep⟩ := hp w
      obtain ⟨q,dq,eq⟩ := hm w
      have react (i : ℕ) (hi : i ≤ m+1) :=
        reaction_le (m := i) (u := fun k => z g k r w) (H.1 i) hR
          (fun k => z_nn ..) (fun k hk => low r hr' w k (by omega)) (low r hr' w 0 (by omega))
      refine ⟨sp,sm,p,q,dp,dq,?_,?_⟩
      · exact ep.trans ((sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))).trans
          (react _ le_rfl))
      · exact eq.trans (sub_le_sub ((react m (by omega)).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sqbd r hr' w)) (fp m))) le_rfl)
    · exact le_max_of_le_left (low t endtime x j (by omega))

theorem delayed_of_energy (H : ∀ n, ∃ C, EnergyEstimate n C) : delayedSpec := by
  intro n m B δ hd
  obtain ⟨C,hC⟩ := H n
  obtain ⟨R,_,h⟩ := uniform_lower hC B m δ hd
  refine ⟨R,?_⟩
  intro M dim closed g I cv flow bd s hs t ht gap x
  exact h dim closed g I cv flow bd s hs t ht gap x m le_rfl

private lemma cubic {u v R c k : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : u ≤ R) (hc : 0 ≤ c) (hk : c*v^2 ≤ k) (h : v^2 < u^2) :
    c*u^3 - 2*c*R*u^2 ≤ 2*v*k - 2*c*R*v^2 := by
  have hl : v ≤ u := by nlinarith
  have e : u^3 - v^3 ≤ 2*R*(u^2-v^2) := by
    calc
      _ ≤ 2*u*(u^2-v^2) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hl)
          (show 0 ≤ u^2 + u*v - v^2 by nlinarith)]
      _ ≤ _ := by gcongr
  nlinarith only [mul_le_mul_of_nonneg_left e hc, mul_le_mul_of_nonneg_left hk hv,
    mul_nonneg hc (pow_nonneg hv 3)]


private lemma barrier {n : ℕ} {C : ℝ} (H : EnergyAt n 0 C)
    (dim : M.dim = n) (closed : Closed M) (g : ℝ → RiemannianMetric M)
    (I : Set ℝ) (cv : Convex ℝ I) (flow : IsFlow g I)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (ab : a ≤ b)
    (k : ℝ) (hk : 0 ≤ k)
    (small : ∀ t ∈ Icc a b, C * (peak (g a) + k*(t-a))^2 ≤ k) :
    peak (g b) ≤ peak (g a) + k*(b-a) := by
  let : CompactSpace M := closed.1
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty closed.2
  choose D hD using fun t x => LocalMetric.directions (g t) x
  obtain ⟨cont,evol⟩ := H.2 dim closed g I cv flow
  have sub := cv.ordConnected.out ha hb
  have cy := cont.mono (Set.prod_mono sub (Subset.rfl : (univ : Set M) ⊆ univ))
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).bddAbove_image cy
  let R := Real.sqrt A
  have bd (t : ℝ) (ht : t ∈ Icc a b) (x : M) : z g 0 t x ≤ R :=
    Real.le_sqrt_of_sq_le (hA ⟨(t,x),⟨ht,mem_univ _⟩,rfl⟩)
  have bounded : BddAbove (insert 0 (range (rmNorm (g a)))) := by
    refine ⟨R,?_⟩
    rintro u (rfl | ⟨x,rfl⟩)
    · exact Real.sqrt_nonneg _
    · simpa only [z, jetNorm_zero] using bd a ⟨le_rfl,ab⟩ x
  let B := peak (g a)
  have B0 : 0 ≤ B := le_csSup bounded (mem_insert ..)
  let v (t : ℝ) := B + k*(t-a)
  have vp (t : ℝ) (ht : a ≤ t) : 0 ≤ v t :=
    add_nonneg B0 (mul_nonneg hk (sub_nonneg.mpr ht))
  let w : ℝ → M → ℝ := fun t _ => (v t)^2
  let c := 2*C*R
  have cmp : ∀ t ∈ Icc a b, ∀ x ∈ (univ : Set M), 0 ≤ w t x - y g 0 t x := by
    apply comparison univ a b c D (fun _ _ => c) (fun t x => w t x - y g 0 t x)
      isCompact_univ (ContinuousOn.sub ?_ cy)
    · intro x _
      apply sub_nonneg.mpr
      have l : rmNorm (g a) x ≤ B :=
        le_csSup bounded (mem_insert_of_mem _ (mem_range_self x))
      simpa [w,v,y,z,jetNorm_zero] using pow_le_pow_left₀
        (show 0 ≤ rmNorm (g a) x from Real.sqrt_nonneg _) l 2
    · intro t ht x _ neg
      have ht' := Ioc_subset_Icc_self ht
      obtain ⟨smooth,h⟩ := evol a ha t (sub ht') ht.1
      obtain ⟨d,der,ineq⟩ := h x
      obtain ⟨reg,op⟩ := hD t x _ smooth
      have dw : HasDerivAt (fun r => w r x) (2*v t*k) t := by
        have dv : HasDerivAt v k t := by
          simpa only [v,mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul k).const_add B
        simpa [w, Pi.pow_def] using dv.pow 2
      refine ⟨univ_mem,le_rfl,differenceSuper (u := w) (v := y g 0) ?_ reg
        dw.hasDerivWithinAt der ?_⟩
      · simp [Regular,w,Function.comp_def]
      have le : d - laplacian (g t) (y g 0 t) x ≤ C * (z g 0 t x)^3 := by
        refine ineq.trans ((sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))).trans ?_)
        simp [reaction, pow_succ]
      have lw : L (D t x) (w t) = 0 := by simp [w,L,Function.comp_def]
      rw [op,lw,sub_zero]
      exact (sub_le_sub le (le_refl (c * y g 0 t x))).trans (cubic (z_nn ..) (vp t ht.1.le)
        (bd t ht' x) (H.1) (small t ht') (sub_neg.mp neg))
    · change ContinuousOn (fun p : ℝ × M => (B+k*(p.1-a))^2) _
      fun_prop
  apply csSup_le (insert_nonempty ..)
  rintro u (rfl | ⟨x,rfl⟩)
  · exact vp b ab
  · have sq : (z g 0 b x)^2 ≤ (v b)^2 :=
      sub_nonneg.mp (cmp b ⟨ab,le_rfl⟩ x (mem_univ _))
    have l : z g 0 b x ≤ v b := by nlinarith [vp b ab]
    simpa only [z,jetNorm_zero,v,B] using l

theorem maximum_of_zero (H : ∀ n, ∃ C, EnergyAt n 0 C) : maximumSpec := by
  intro n
  obtain ⟨C,hC⟩ := H n
  have h0 := hC.1
  refine ⟨C + 1, by linarith, ?_⟩
  intro M dim closed g I cv flow a ha k hk
  have kp : 0 ≤ k := le_trans (by positivity) hk.le
  have ct : Continuous (fun t : ℝ => C * (peak (g a) + k*(t-a))^2) := by fun_prop
  have e : ∀ᶠ t in 𝓝 a, C * (peak (g a) + k*(t-a))^2 < k :=
    ct.continuousAt.eventually (gt_mem_nhds (by simp; nlinarith [sq_nonneg (peak (g a))]))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp e
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds a hε)] with b hab hb
  intro bi
  refine barrier hC dim closed g I cv flow a b ha bi (le_of_lt hab) k kp ?_
  intro t ht
  apply (he ?_).le
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_lt hab))] at hb
  linarith [ht.2]

end IndexGeometry.GEO12.RicciBounds

namespace IndexGeometry.GEO12.RicciTimeDerivative
open private Var Var.mk Var.curv Var.DP P Var.moving from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciTimeDerivative
open private post Var.uniq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciTimeDerivative
open Geometry TensorCalculus RicciFlow ConnectionTimeDerivative
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {I : Set ℝ} {t : ℝ}

/-- The antisymmetrized derivative of the connection rate, with the
last index lowered, plus the variation of that lowering. -/
def loweredRate (k : RiemannianMetric M) (h : Form M) (x : M)
    (u v w z : Tangent M x) :=
  h x z (curvature k (extend x u) (extend x v) (extend x w) x) +
    (Var.DP k h x u v w z - Var.DP k h x v u w z)

theorem lowered_variation {h : Form M} (cv : Convex ℝ I) (sm : SmoothMetrics g I)
    (ht : t ∈ I) (dh : MetricVariation.variation g I t h) (x : M)
    (u v w z : Tangent M x) :
    HasDerivWithinAt (fun s => rm (g s) x u v w z) (loweredRate (g t) h x u v w z) I t := by
  by_cases hn : I.Nontrivial
  swap
  · rw [hasDerivWithinAt_iff_tendsto_slope, (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem ht]
    simp
  have H : Var g I t h := Var.mk cv sm ht hn dh
  let A := fun s => curvature (g s) (extend x u) (extend x v) (extend x w) x
  have coords (i : Fin M.dim) : ∃ r, HasDerivWithinAt (fun s => (basis x).coord i (A s)) r I t := by
    simp_rw [coord_inverse (g t) (A _) i, (g t).symm x (A _)]
    exact ⟨_,HasDerivWithinAt.fun_sum fun j _ =>
      (Var.curv H x u v w (basis x j)).const_mul ((gram (g t) x (basis x))⁻¹ i j)⟩
  choose r hr using coords
  let R := ∑ i, r i • basis x i
  have der : HasDerivWithinAt A R I t := by
    let : NormedAddCommGroup (Tangent M x) := inferInstanceAs (NormedAddCommGroup (Model M))
    let : NormedSpace ℝ (Tangent M x) := inferInstanceAs (NormedSpace ℝ (Model M))
    have span (s : ℝ) : ∑ i, (basis x).coord i (A s) • basis x i = A s :=
      (basis x).sum_repr _
    simpa only [span] using HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (hr i).smul_const (basis x i)
  have eq := ((post ((g t).g x z) der).derivWithin (Var.uniq H)).symm.trans
    ((Var.curv H x u v w z).derivWithin (Var.uniq H))
  have mov := Var.moving (fun s => (g s).g x z) (h x z) (dh x z) der
  rw [eq] at mov
  unfold rm
  simp_rw [RiemannianMetric.symm _ x _ z]
  exact mov

private lemma varySlot {x : M} {V : ℝ → Tangent M x} {r : Tangent M x}
    (F : ℝ → Tangent M x → ℝ) (L : ℝ → Cotangent M x)
    (eq : ∀ s a, F s a = L s a) (hv : HasDerivWithinAt V r I t)
    (R : Tangent M x → ℝ) (hr : ∀ a, HasDerivWithinAt (fun s => F s a) (R a) I t) :
    HasDerivWithinAt (fun s => F s (V s)) (R (V t) + F t r) I t := by
  simp_rw [eq] at hr ⊢
  exact Var.moving L R hr hv

def lastSlot (k : RiemannianMetric M) (x : M) (u v w : Tangent M x) : Cotangent M x :=
  k.g x (curvature k (extend x u) (extend x v) (extend x w) x)

theorem moving_variation {h : Form M} (cv : Convex ℝ I) (sm : SmoothMetrics g I)
    (ht : t ∈ I) (dh : MetricVariation.variation g I t h) (x : M)
    {u v w z : ℝ → Tangent M x} {a b c e : Tangent M x}
    (du : HasDerivWithinAt u a I t) (dv : HasDerivWithinAt v b I t)
    (dw : HasDerivWithinAt w c I t) (dz : HasDerivWithinAt z e I t) :
    HasDerivWithinAt (fun s => rm (g s) x (u s) (v s) (w s) (z s))
      (loweredRate (g t) h x (u t) (v t) (w t) (z t) +
       rm (g t) x a (v t) (w t) (z t) + rm (g t) x (u t) b (w t) (z t) +
       rm (g t) x (u t) (v t) c (z t) + rm (g t) x (u t) (v t) (w t) e) I t := by
  have d₁ (p q r : Tangent M x) :=
    varySlot (fun s l => rm (g s) x l p q r) (fun s => -lastSlot (g s) x q r p)
      (fun s l => (curvatureIdentities M (g s) x l p q r).2.1.trans
        (curvatureIdentities M (g s) x q r l p).1) du _
      (fun l => lowered_variation cv sm ht dh x l p q r)
  have d₂ (q r : Tangent M x) :=
    varySlot (fun s l => rm (g s) x (u s) l q r) (fun s => lastSlot (g s) x q r (u s))
      (fun s l => (curvatureIdentities M (g s) x (u s) l q r).2.1) dv _ (fun l => d₁ l q r)
  have d₃ (r : Tangent M x) :=
    varySlot (fun s l => rm (g s) x (u s) (v s) l r)
      (fun s => -lastSlot (g s) x (u s) (v s) r)
      (fun s l => (curvatureIdentities M (g s) x (u s) (v s) l r).1) dw _ (fun l => d₂ l r)
  exact varySlot (fun s l => rm (g s) x (u s) (v s) (w s) l)
    (fun s => lastSlot (g s) x (u s) (v s) (w s)) (fun _ _ => rfl) dz _ d₃

end IndexGeometry.GEO12.RicciTimeDerivative

namespace IndexGeometry.GEO12.RicciBounds
open Geometry RicciFlow TensorCalculus RicciTimeDerivative
variable {M : Manifold}

def velocityForm (g : RiemannianMetric M) : ConnectionTimeDerivative.Form M :=
  fun x u v => -2 * ricci g x u v

def frameRate (g : RiemannianMetric M) (x : M) (u : Tangent M x) :=
  sharp g x (ricci g x u)

def movingRate (g : RiemannianMetric M) (x : M) (v : Slots x 4) :=
  loweredRate g (velocityForm g) x (v 0) (v 1) (v 2) (v 3) +
    rm g x (frameRate g x (v 0)) (v 1) (v 2) (v 3) +
    rm g x (v 0) (frameRate g x (v 1)) (v 2) (v 3) +
    rm g x (v 0) (v 1) (frameRate g x (v 2)) (v 3) +
    rm g x (v 0) (v 1) (v 2) (frameRate g x (v 3))

theorem jet_zero_rate (g : ℝ → RiemannianMetric M) (I : Set ℝ) (cv : Convex ℝ I)
    (flow : IsFlow g I) (t : ℝ) (ht : t ∈ I) (x : M) (v : ℝ → Slots x 4)
    (dv : ∀ i, HasDerivWithinAt (fun s => v s i) (frameRate (g t) x (v t i)) I t) :
    HasDerivWithinAt (fun s => jet (g s) 0 x (v s)) (movingRate (g t) x (v t)) I t := by
  simp only [jet]
  exact moving_variation (h := velocityForm (g t)) cv flow.1 ht (flow.2 t ht)
    x (dv 0) (dv 1) (dv 2) (dv 3)

theorem jet_one (g : RiemannianMetric M) (x : M) (v : Slots x 5) :
    jet g 1 x v = rmD g x (v 0) (v 1) (v 2) (v 3) (v 4) := by
  rw [rmD_expand]
  simp only [jet, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← sub_sub]
  <;> rfl


open private Var.moving from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciTimeDerivative

lemma frame_pairing (g : RiemannianMetric M) (x : M) (u v : Tangent M x) :
    g.g x u (frameRate g x v) = ricci g x v u :=
  metricDual M g x (ricciForm g x v) u

theorem frame_isometric (g : ℝ → RiemannianMetric M) (I : Set ℝ)
    (flow : IsFlow g I) (t : ℝ) (ht : t ∈ I) (x : M) (u v : ℝ → Tangent M x)
    (du : HasDerivWithinAt u (frameRate (g t) x (u t)) I t)
    (dv : HasDerivWithinAt v (frameRate (g t) x (v t)) I t) :
    HasDerivWithinAt (fun s => (g s).g x (u s) (v s)) 0 I t := by
  have h (w : Tangent M x) := Var.moving (fun s => (g s).g x w)
    (velocityForm (g t) x w) (flow.2 t ht x w) dv
  have h' (w : Tangent M x) : HasDerivWithinAt (fun s => (g s).g x (v s) w)
      (velocityForm (g t) x w (v t) + (g t).g x w (frameRate (g t) x (v t))) I t := by
    simp_rw [RiemannianMetric.symm _ x (v _) w]
    exact h w
  have e := Var.moving (fun s => (g s).g x (v s)) _ h' du
  rw [frame_pairing, frame_pairing, velocityForm,
    (curvatureIdentities M (g t) x (v t) (u t) (v t) (u t)).2.2.2] at e
  simp_rw [RiemannianMetric.symm _ x (u _) (v _)]
  convert e using 1
  ring

theorem divergence_rm (g : RiemannianMetric M) (x : M) (u v w : Tangent M x) :
    traceMetric g x (fun p z => rmD g x p u v w z) =
      ricciDerivative g x u v w - ricciDerivative g x v u w := by
  rw [ricciDerivative_eq,ricciDerivative_eq]
  unfold tracedRmD traceMetric
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  congr 1
  have h := rmD_bianchi g (basis x i) u v w (basis x j)
  rw [rmD_first g u v (basis x i)] at h
  linarith

open private Var Var.mk Var.covP Var.psym P from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciTimeDerivative

def divCurvature (g : RiemannianMetric M) (x : M) (u v w : Tangent M x) :=
  traceMetric g x (fun p z => rmD g x p u v w z)

theorem connection_divergence (g : ℝ → RiemannianMetric M) (I : Set ℝ)
    (cv : Convex ℝ I) (hn : I.Nontrivial) (flow : IsFlow g I) (t : ℝ) (ht : t ∈ I)
    (x : M) (u v w : Tangent M x) :
    (g t).g x w (MetricVariation.symbolRate (g t) (velocityForm (g t)) x u v) =
      -ricciDerivative (g t) x u v w - divCurvature (g t) x v w u := by
  let k := g t
  let h := velocityForm k
  have H : Var g I t h := Var.mk cv flow.1 ht hn (flow.2 t ht)
  have e (a b c : Tangent M x) :
      -2 * ricciDerivative k x a b c = P k h x a b c + P k h x a c b := by
    change -2 * MetricVariation.cov k (ricci k) x a b c = _
    rw [← MetricVariation.cov_scale]
    exact Var.covP H x a b c
  have sym (a b c : Tangent M x) : P k h x a b c = P k h x b a c :=
    Var.psym H x a b c
  change P k h x u v w = -ricciDerivative k x u v w - divCurvature k x v w u
  rw [divCurvature, divergence_rm]
  linarith only [e u v w,e v w u,e w v u,sym u v w,sym v w u,sym u w v]

end IndexGeometry.GEO12.RicciBounds

namespace IndexGeometry.GEO12.RicciBounds
open Geometry TensorCalculus Transport.Native Function
open scoped _root_.Manifold ContDiff
variable {M : Manifold} {k : ℕ} {x : M} {U : Set M}

abbrev CT (M : Manifold) (k : ℕ) := CovTensor M (Fin k)
abbrev Tests (M : Manifold) (k : ℕ) := Fin k → TangentField M

def partialForm (T : CT M k) (V : Tests M k) (i : Fin k) : OneForm M :=
  fun y => (T y).toLinearMap (fun j => V j y) i

lemma partial_smooth {T : CT M k} (ht : tensorOn U T)
    {V : Tests M k} (hv : ∀ i, VectorFieldOn M U (V i)) (i : Fin k) :
    CovectorFieldOn M U (partialForm T V i) := by
  intro B hb sub X hx
  have h (j : Fin k) : VectorFieldOn M B (update V i X j) := by
    by_cases e : j = i
    · subst j; simpa
    · rw [update_of_ne e]; exact (hv j).mono sub
  apply (ht B hb sub _ h).congr
  intro y _
  rw [eval_update]
  rfl

def testD (g : RiemannianMetric M) (T : CT M k) (X : TangentField M) (V : Tests M k) :=
  slotD (fun _ => nabla g) X (tensorEval T) V

variable (g : RiemannianMetric M) {T : CT M k} {X : TangentField M} {V : Tests M k}

lemma testD_slot (ho : IsOpen U) (hx : x ∈ U) (ht : tensorOn U T)
    (hX : VectorFieldOn M U X) (hv : ∀ i, VectorFieldOn M U (V i)) (i : Fin k) :
    ∃ L : Cotangent M x, ∀ Z, VectorFieldOn M U Z →
      testD g T X (update V i Z) x = L (Z x) := by
  let A := partialForm T V i
  let B (j : Fin k) := update V j (nabla g X (V j))
  refine ⟨covectorD g X A x - ∑ j ∈ Finset.univ.erase i, partialForm T (B j) i x, ?_⟩
  intro Z hZ
  rw [LinearMap.sub_apply, LinearMap.sum_apply,
    covectorD_eval g ho hx (partial_smooth ht hv i) hX hZ]
  have eq (Y : TangentField M) : tensorEval T (update V i Y) = fun y => A y (Y y) := by
    funext y
    rw [eval_update]
    rfl
  unfold testD slotD dualD
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, update_idem,
    eq,eq,← sub_sub]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have ne := (Finset.mem_erase.mp hj).1
  rw [update_of_ne ne,update_comm ne.symm,eval_update]
  rfl

lemma testD_ext (ho : IsOpen U) (hx : x ∈ U) (ht : tensorOn U T)
    (hX : VectorFieldOn M U X) (hv : ∀ i, VectorFieldOn M U (V i))
    {W : Tests M k} (hw : ∀ i, VectorFieldOn M U (W i)) (eq : ∀ i, V i x = W i x) :
    testD g T X V x = testD g T X W x := by
  suffices ∀ s : Finset (Fin k), ∀ A : Tests M k, (∀ i, VectorFieldOn M U (A i)) →
      (∀ i, A i x = W i x) → (∀ i ∉ s, A i = W i) → testD g T X A x = testD g T X W x from
    this Finset.univ V hv eq (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ ha
    rw [show A = W from funext fun i => ha i (by simp)]
  | @insert i s hi ih =>
    intro A ha he out
    obtain ⟨L,hL⟩ := testD_slot g ho hx ht hX ha i
    have e := hL (A i) (ha i)
    rw [update_eq_self, he] at e
    rw [e, ← hL (W i) (hw i)]
    apply ih
    · intro j
      by_cases hj : j = i
      · subst j; simpa using hw i
      · rw [update_of_ne hj]; exact ha j
    · intro j
      by_cases hj : j = i
      · subst j; simp
      · rw [update_of_ne hj, he]
    · intro j hj
      by_cases e' : j = i
      · subst j; simp
      · rw [update_of_ne e',out j (by simp [e',hj])]

def rawD (T : CT M k) (x : M) (v : Slots x (k+1)) :=
  testD g T (Geometry.extend x (v 0)) (fun i => Geometry.extend x (v i.succ)) x

lemma rawD_eval (ho : IsOpen U) (hx : x ∈ U) (ht : tensorOn univ T)
    (hv : ∀ i, VectorFieldOn M U (V i)) (X : TangentField M) :
    rawD g T x (Fin.cons (X x) (fun i => V i x)) = testD g T X V x := by
  let B := U ∩ (extChartAt M.model x).source
  have hb : IsOpen B := ho.inter (isOpen_extChartAt_source x)
  have hy : x ∈ B := ⟨hx,mem_extChartAt_source x⟩
  have he (v : Tangent M x) : VectorFieldOn M B (Geometry.extend x v) :=
    (extend_smooth x v).mono inter_subset_right
  have ht' : tensorOn B T := fun A ha _ => ht A ha (subset_univ _)
  simp only [rawD,Fin.cons_zero,Fin.cons_succ]
  rw [testD_ext g hb hy ht' (he _) (fun i => he (V i x))
    (fun i => (hv i).mono inter_subset_left) (fun i => extend_self x _)]
  simp only [testD,slotD,eval_update,nabla,extend_self]

lemma rawD_linear (ht : tensorOn univ T) (v : Slots x (k+1)) (i : Fin (k+1)) :
    ∃ L : Cotangent M x, ∀ u, rawD g T x (update v i u) = L u := by
  let W : Tests M k := fun j => Geometry.extend x (v j.succ)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hw (j : Fin k) := extend_smooth x (v j.succ)
  cases i using Fin.cases with
  | zero =>
    let L : Cotangent M x := (mfderiv M.model 𝓘(ℝ, ℝ) (tensorEval T W) x).toLinearMap
    refine ⟨L - ∑ j, ((T x).toLinearMap (fun l => v l.succ) j).comp (leviLinear g (diff_extend (v j.succ))), ?_⟩
    intro u
    simp only [rawD, update_self, Fin.succ_ne_zero, ne_eq, not_false_eq_true, update_of_ne,
      testD, slotD,eval_update,nabla,extend_self, LinearMap.sub_apply, LinearMap.sum_apply]
    rfl
  | succ j =>
    have ht' : tensorOn (extChartAt M.model x).source T :=
      fun A ha _ => ht A ha (subset_univ _)
    obtain ⟨L,hL⟩ := testD_slot g ho hx ht' (extend_smooth x (v 0)) hw j
    refine ⟨L,?_⟩
    intro u
    have eq : (fun l : Fin k => Geometry.extend x (update v j.succ u l.succ)) =
        update W j (Geometry.extend x u) := by
      funext l
      by_cases el : l = j
      · subst l; simp
      · simp [el,W]
    unfold rawD
    rw [eq,update_of_ne (Ne.symm (Fin.succ_ne_zero j)),hL _ (extend_smooth x u),extend_self]

def linearize (F : Slots x k → ℝ)
    (h : ∀ v i, ∃ L : Cotangent M x, ∀ u, F (update v i u) = L u) :
    MultilinearMap ℝ (fun _ : Fin k => Tangent M x) ℝ where
  toFun := F
  map_update_add' := by
    let dec : DecidableEq (Fin k) := inferInstance
    intro inst v i a b
    obtain ⟨L,hL⟩ := h v i
    have eq : inst = dec := Subsingleton.elim ..
    subst inst
    rw [hL,hL,hL,map_add]
  map_update_smul' := by
    let dec : DecidableEq (Fin k) := inferInstance
    intro inst v i c a
    obtain ⟨L,hL⟩ := h v i
    have eq : inst = dec := Subsingleton.elim ..
    subst inst
    rw [hL,hL,map_smul]

def derivTensor (T : CT M k) (ht : tensorOn univ T) : CT M (k+1) :=
  fun x => linearize (rawD g T x) (rawD_linear g ht)

lemma testD_smooth (ho : IsOpen U) (ht : tensorOn univ T)
    (hX : VectorFieldOn M U X) (hv : ∀ i, VectorFieldOn M U (V i)) :
    ScalarOn M U (testD g T X V) := by
  have h (i : Fin k) : ScalarOn M U (tensorEval T (update V i (nabla g X (V i)))) := by
    apply ht U ho (subset_univ _)
    intro j
    by_cases e : j = i
    · subst j; rw [update_self]; exact nabla_smooth g ho hX (hv i)
    · rw [update_of_ne e]; exact hv j
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  exact ((directional_smooth ho (ht U ho (subset_univ _) V hv) hX).contMDiffAt
    (ho.mem_nhds hy)).sub (ContMDiffAt.sum fun i _ => (h i).contMDiffAt (ho.mem_nhds hy))

lemma deriv_eval (ho : IsOpen U) (hx : x ∈ U) (ht : tensorOn univ T)
    (hv : ∀ i, VectorFieldOn M U (V i)) (X : TangentField M) :
    derivTensor g T ht x (Fin.cons (X x) (fun i => V i x)) = testD g T X V x :=
  rawD_eval g ho hx ht hv X

lemma deriv_smooth (ht : tensorOn univ T) : tensorOn univ (derivTensor g T ht) := by
  intro B hb _ W hw
  apply (testD_smooth g hb ht (hw 0) (fun i : Fin k => hw i.succ)).congr
  intro y hy
  unfold tensorEval
  rw [← Fin.cons_self_tail (fun i => W i y)]
  exact deriv_eval g hb hy ht (fun i : Fin k => hw i.succ) (W 0)

open RicciTimeDerivative

lemma rm_linear (v : Slots x 4) (i : Fin 4) :
    ∃ L : Cotangent M x, ∀ u, jet g 0 x (update v i u) = L u := by
  fin_cases i
  · refine ⟨-lastSlot g x (v 2) (v 3) (v 1),fun u => ?_⟩
    exact (curvatureIdentities M g x u (v 1) (v 2) (v 3)).2.1.trans
      (curvatureIdentities M g x (v 2) (v 3) u (v 1)).1
  · refine ⟨lastSlot g x (v 2) (v 3) (v 0),fun u => ?_⟩
    exact (curvatureIdentities M g x (v 0) u (v 2) (v 3)).2.1
  · refine ⟨-lastSlot g x (v 0) (v 1) (v 3),fun u => ?_⟩
    exact (curvatureIdentities M g x (v 0) (v 1) u (v 3)).1
  · exact ⟨lastSlot g x (v 0) (v 1) (v 2),fun _ => by rw [jet]; rfl⟩

def rmTensor : CT M 4 := fun x => linearize (jet g 0 x) (rm_linear g)

set_option maxHeartbeats 800000 in
lemma rmTensor_smooth : tensorOn univ (rmTensor g) := by
  intro B hb _ W hw
  apply (g.smooth B hb _ _ (curvature_smooth g hb (hw 0) (hw 1) (hw 2)) (hw 3)).congr
  intro y hy
  change jet g 0 y (fun i => W i y) = _
  rw [jet]
  exact (representsCurvature M g B hb _ _ _ (hw 0) (hw 1) (hw 2) y hy (W 3 y)).symm

def jets : (m : ℕ) → {T : CT M (4+m) // tensorOn univ T}
  | 0 => ⟨rmTensor g,rmTensor_smooth g⟩
  | m+1 => ⟨derivTensor g (jets m).val (jets m).property,deriv_smooth g (jets m).property⟩

lemma jets_apply (m : ℕ) (x : M) (v : Slots x (4+m)) :
    (jets g m).val x v = jet g m x v := by
  induction m generalizing x with
  | zero => rw [jets]; rfl
  | succ m ih =>
    rw [jets, jet]
    change rawD g (jets g m).val x v = _
    simp only [rawD,testD,slotD,eval_update,nabla,extend_self,ih]
    unfold tensorEval
    simp only [ih]

lemma jet_eval (m : ℕ) (ho : IsOpen U) (hx : x ∈ U)
    (V : Tests M (4+m)) (hv : ∀ i, VectorFieldOn M U (V i)) (X : TangentField M) :
    jet g (m+1) x (Fin.cons (X x) (fun i => V i x)) =
      d (fun y => jet g m y (fun i => V i y)) x (X x) -
        ∑ i, jet g m x (update (fun j => V j x) i (nabla g X (V i) x)) := by
  rw [← jets_apply, jets]
  have h := deriv_eval g ho hx (jets g m).property hv X
  simp only [testD,slotD,eval_update,jets_apply] at h
  unfold tensorEval at h
  simp only [jets_apply] at h
  exact h

lemma cons_eval (ho : IsOpen U) (hx : x ∈ U) (ht : tensorOn univ T)
    (hv : ∀ i, VectorFieldOn M U (V i)) (Y : TangentField M) :
    tensorEval (derivTensor g T ht) (Fin.cons Y V) x = testD g T Y V x := by
  have eq : (fun i => (Fin.cons Y V : Tests M (k+1)) i x) =
      Fin.cons (Y x) (fun i => V i x) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [tensorEval,eq,deriv_eval g ho hx ht hv]

lemma testD_twice (ho : IsOpen U) (hx : x ∈ U) (ht : tensorOn univ T)
    (hX : VectorFieldOn M U X) (hv : ∀ i, VectorFieldOn M U (V i)) (Y : TangentField M) :
    testD g (derivTensor g T ht) X (Fin.cons Y V) x =
      slotD (fun _ => nabla g) X (testD g T Y) V x - testD g T (nabla g X Y) V x := by
  have eq : tensorEval (derivTensor g T ht) (Fin.cons Y V) =ᶠ[𝓝 x] testD g T Y V :=
    eventuallyEq_of_mem (ho.mem_nhds hx) (fun _ hy => cons_eval g ho hy ht hv Y)
  have hi (i : Fin k) (j : Fin k) :
      VectorFieldOn M U (update V i (nabla g X (V i)) j) := by
    by_cases e : j = i
    · subst j; rw [update_self]; exact nabla_smooth g ho hX (hv i)
    · rw [update_of_ne e]; exact hv j
  unfold testD at *
  rw [slotD, d_congr eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.update_cons_zero,
    cons_eval g ho hx ht hv]
  simp only [Fin.cons_succ, ← Fin.cons_update, cons_eval g ho hx ht (hi _)]
  unfold testD slotD
  ring

lemma cons_fields (Y : TangentField M) (V : Tests M k) (x : M) :
    (fun i => (Fin.cons Y V : Tests M (k+1)) i x) =
      Fin.cons (Y x) (fun i => V i x) := by
  funext i
  cases i using Fin.cases <;> simp

lemma twice_eval (ho : IsOpen U) (hx : x ∈ U) (ht : tensorOn univ T)
    (hv : ∀ i, VectorFieldOn M U (V i))
    (hX : VectorFieldOn M U X) {Y : TangentField M} (hY : VectorFieldOn M U Y) :
    derivTensor g _ (deriv_smooth g ht) x
      (Fin.cons (X x) (Fin.cons (Y x) (fun i => V i x))) =
      slotD (fun _ => nabla g) X (testD g T Y) V x - testD g T (nabla g X Y) V x := by
  have hw (i : Fin (k+1)) : VectorFieldOn M U ((Fin.cons Y V : Tests M (k+1)) i) := by
    cases i using Fin.cases
    · simpa using hY
    · simpa using hv _
  rw [← cons_fields,deriv_eval g ho hx _ hw,testD_twice g ho hx ht hX hv]

lemma tensor_comm (ho : IsOpen U) (hx : x ∈ U) (ht : tensorOn univ T)
    (hv : ∀ i, VectorFieldOn M U (V i))
    (hX : VectorFieldOn M U X) {Y : TangentField M} (hY : VectorFieldOn M U Y) :
    derivTensor g _ (deriv_smooth g ht) x
      (Fin.cons (X x) (Fin.cons (Y x) (fun i => V i x))) -
    derivTensor g _ (deriv_smooth g ht) x
      (Fin.cons (Y x) (Fin.cons (X x) (fun i => V i x))) =
      -∑ i, T x (update (fun j => V j x) i (curvature g X Y (V i) x)) := by
  have ht' : tensorOn U T := fun A ha _ => ht A ha (subset_univ _)
  have h := covariantCommutator M g (Fin k) U ho X Y T V hX hY ht' hv x hx
  have diff : testD g T (bracket X Y) V x =
      testD g T (nabla g X Y) V x - testD g T (nabla g Y X) V x := by
    let p : Slots x (k+1) := Fin.cons 0 (fun i => V i x)
    have hh := (derivTensor g T ht x).map_update_sub p 0 (nabla g X Y x) (nabla g Y X x)
    simp only [p,Fin.update_cons_zero,torsionFree M g U ho X Y hX hY x hx,
      deriv_eval g ho hx ht hv] at hh
    exact hh
  rw [twice_eval g ho hx ht hv hX hY,twice_eval g ho hx ht hv hY hX,← h]
  unfold testD at *
  rw [diff]
  ring

theorem jet_comm (m : ℕ) (x : M) (u v : Tangent M x) (w : Slots x (4+m)) :
    jet g (m+2) x (Fin.cons u (Fin.cons v w)) -
      jet g (m+2) x (Fin.cons v (Fin.cons u w)) =
    -∑ i, jet g m x (update w i (curvature g (Geometry.extend x u) (Geometry.extend x v)
      (Geometry.extend x (w i)) x)) := by
  have h := tensor_comm g (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (jets g m).property (fun i => extend_smooth x (w i)) (extend_smooth x u) (extend_smooth x v)
  simp only [extend_self] at h
  rw [← jets_apply,← jets_apply]
  simp only [jets_apply] at h
  exact h


theorem jet_insert (m : ℕ) (x : M) (w : Slots x (4+m)) (i : Fin (4+m)) (u : Tangent M x) :
    jet g m x (update w i u) = traceMetric g x (fun a b => g.g x u b * jet g m x (update w i a)) := by
  let L := ((jets g m).val x).toLinearMap w i
  have h (r : Tangent M x) : jet g m x (update w i r) = L r := (jets_apply g m x _).symm
  simp_rw [h]
  have span : ∑ j, (basis x).coord j u • basis x j = u := (basis x).sum_repr _
  conv_lhs => rw [← span]
  simp only [traceMetric,map_sum,map_smul,smul_eq_mul,coord_inverse g,Finset.sum_mul,mul_assoc]

theorem jet_comm_trace (m : ℕ) (x : M) (u v : Tangent M x) (w : Slots x (4+m)) :
    jet g (m+2) x (Fin.cons u (Fin.cons v w)) -
      jet g (m+2) x (Fin.cons v (Fin.cons u w)) =
    -∑ i, traceMetric g x (fun a b => rm g x u v (w i) b * jet g m x (update w i a)) := by
  rw [jet_comm]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => jet_insert g m x w i _)

lemma jet_smooth (m : ℕ) (ho : IsOpen U)
    (V : Tests M (4+m)) (hv : ∀ i, VectorFieldOn M U (V i)) :
    ScalarOn M U (fun y => jet g m y (fun i => V i y)) :=
  ((jets g m).property U ho (subset_univ _) V hv).congr fun y _ => (jets_apply g m y _).symm

abbrev Vec (x : M) := Tangent M x

def DD (x : M) (p q u v w z : Vec x) :=
  jet g 2 x ![p,q,u,v,w,z]

local notation "E" => Geometry.extend

theorem DD_expand (x : M) (p q u v w z : Vec x) :
    DD g x p q u v w z =
      d (fun y => rmD g y (E x q y) (E x u y) (E x v y) (E x w y) (E x z y)) x p -
      rmD g x (leviCivita g (E x q) x p) u v w z -
      rmD g x q (leviCivita g (E x u) x p) v w z -
      rmD g x q u (leviCivita g (E x v) x p) w z -
      rmD g x q u v (leviCivita g (E x w) x p) z -
      rmD g x q u v w (leviCivita g (E x z) x p) := by
  unfold DD
  rw [jet]
  simp only [jet_one,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,← sub_sub]
  rfl

lemma rmD_form (x : M) (p u v w z : Vec x) :
    (∃ L : Cotangent M x, ∀ a, rmD g x a u v w z = L a) ∧
    (∃ L : Cotangent M x, ∀ a, rmD g x p a v w z = L a) ∧
    (∃ L : Cotangent M x, ∀ a, rmD g x p u v w a = L a) := by
  let S := (jets g 1).val x
  let b : Slots x 5 := ![p,u,v,w,z]
  have h (i : Fin 5) (a : Vec x) :
      S.toLinearMap b i a = jet g 1 x (update b i a) := jets_apply g 1 x _
  refine ⟨⟨S.toLinearMap b 0, ?_⟩,⟨S.toLinearMap b 1, ?_⟩,⟨S.toLinearMap b 4, ?_⟩⟩
  all_goals intro a; rw [h,jet_one]; rfl

lemma rmD_smooth (ho : IsOpen U) {P A B C D : TangentField M}
    (hp : VectorFieldOn M U P) (ha : VectorFieldOn M U A) (hb : VectorFieldOn M U B)
    (hc : VectorFieldOn M U C) (hd : VectorFieldOn M U D) :
    ScalarOn M U (fun y => rmD g y (P y) (A y) (B y) (C y) (D y)) := by
  have h (i : Fin 5) : VectorFieldOn M U (![P,A,B,C,D] i) := by
    fin_cases i
    · exact hp
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  apply (jet_smooth g 1 ho _ h).congr
  intro y _
  rw [jet_one]
  rfl

def bilinearize (F : Vec x → Vec x → ℝ)
    (h : ∀ b, ∃ L : Cotangent M x, ∀ a, F a b = L a)
    (h' : ∀ a, ∃ L : Cotangent M x, ∀ b, F a b = L b) :
    Vec x →ₗ[ℝ] Cotangent M x where
  toFun a := {
    toFun := F a
    map_add' := by
      intro b c
      obtain ⟨L,e⟩ := h' a
      rw [e,e,e,map_add]
    map_smul' := by
      intro c b
      obtain ⟨L,e⟩ := h' a
      rw [e,e,map_smul]; rfl }
  map_add' := by
    intro a b
    ext c
    change F (a+b) c = F a c + F b c
    obtain ⟨L,e⟩ := h c
    rw [e,e,e,map_add]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro b
    change F (c • a) b = c • F a b
    obtain ⟨L,e⟩ := h b
    rw [e,e,map_smul]

def covThree (F : (y : M) → Vec y → Vec y → Vec y → ℝ) (x : M) (p u v w : Vec x) :=
    d (fun y => F y (E x u y) (E x v y) (E x w y)) x p -
    F x (leviCivita g (E x u) x p) v w -
    F x u (leviCivita g (E x v) x p) w -
    F x u v (leviCivita g (E x w) x p)


lemma trace_of_smooth (B : BilinearField M) (ho : IsOpen U) (hx : x ∈ U)
    (hb : bilinearOn U B) (p : Vec x)
    (F : (y : M) → Vec y → Vec y → ℝ) (eq : ∀ y a b, B y a b = F y a b) :
    DiffScalar x (fun y => traceMetric g y (F y)) ∧
    d (fun y => traceMetric g y (F y)) x p =
      traceMetric g x (fun a b =>
        d (fun y => F y (E x a y) (E x b y)) x p -
        F x (leviCivita g (E x a) x p) b - F x a (leviCivita g (E x b) x p)) := by
  have e : TensorCalculus.contraction g B = fun y => traceMetric g y (F y) := by
    unfold TensorCalculus.contraction
    simp_rw [eq]
  rw [← e]
  refine ⟨diff_scalar_on ho hx (contraction_smooth g B ho hb),?_⟩
  rw [contraction_derivative g B ho hx hb]
  apply congrArg (traceMetric g x)
  funext a b
  unfold bilinearD
  simp_rw [eq]

lemma trace_rule (ho : IsOpen U) (hx : x ∈ U) (p : Vec x)
    (F : (y : M) → Vec y → Vec y → ℝ)
    (h : ∀ y b, ∃ L : Cotangent M y, ∀ a, F y a b = L a)
    (h' : ∀ y a, ∃ L : Cotangent M y, ∀ b, F y a b = L b)
    (hs : ∀ A : Set M, IsOpen A → A ⊆ U → ∀ Y Z : TangentField M, VectorFieldOn M A Y →
      VectorFieldOn M A Z → ScalarOn M A (fun y => F y (Y y) (Z y))) :
    DiffScalar x (fun y => traceMetric g y (F y)) ∧
    d (fun y => traceMetric g y (F y)) x p =
      traceMetric g x (fun a b =>
        d (fun y => F y (E x a y) (E x b y)) x p -
        F x (leviCivita g (E x a) x p) b - F x a (leviCivita g (E x b) x p)) :=
  trace_of_smooth g (fun y => bilinearize (F y) (h y) (h' y)) ho hx hs p F (fun _ _ _ => rfl)

lemma divCurvature_rate (x : M) (p u v w : Vec x) :
    DiffScalar x (fun y => divCurvature g y (E x u y) (E x v y) (E x w y)) ∧
    covThree g (divCurvature g) x p u v w =
      traceMetric g x (fun a b => DD g x p a u v w b) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  obtain ⟨hf,hd⟩ := trace_rule g ho hx p
      (fun y a b => rmD g y a (E x u y) (E x v y) (E x w y) b)
      (fun y b => (rmD_form g y 0 (E x u y) (E x v y) (E x w y) b).1)
      (fun y a => (rmD_form g y a (E x u y) (E x v y) (E x w y) 0).2.2) (by
    intro A ha hs Y Z hy hz
    exact rmD_smooth g ha hy ((extend_smooth x u).mono hs)
      ((extend_smooth x v).mono hs) ((extend_smooth x w).mono hs) hz)
  refine ⟨hf,?_⟩
  unfold covThree divCurvature
  rw [hd]
  rw [← trace_sub,← trace_sub,← trace_sub]
  apply congrArg (traceMetric g x)
  funext a b
  rw [DD_expand]
  simp only [extend_self]
  ring

lemma tracedRmD_rate (x : M) (p u v w : Vec x) :
    DiffScalar x (fun y => tracedRmD g y (E x u y) (E x v y) (E x w y)) ∧
    covThree g (tracedRmD g) x p u v w =
      traceMetric g x (fun a b => DD g x p u a v w b) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  obtain ⟨hf,hd⟩ := trace_rule g ho hx p
      (fun y a b => rmD g y (E x u y) a (E x v y) (E x w y) b)
      (fun y b => (rmD_form g y (E x u y) 0 (E x v y) (E x w y) b).2.1)
      (fun y a => (rmD_form g y (E x u y) a (E x v y) (E x w y) 0).2.2) (by
    intro A ha hs Y Z hy hz
    exact rmD_smooth g ha ((extend_smooth x u).mono hs) hy
      ((extend_smooth x v).mono hs) ((extend_smooth x w).mono hs) hz)
  refine ⟨hf,?_⟩
  unfold covThree tracedRmD
  rw [hd]
  rw [← trace_sub,← trace_sub,← trace_sub]
  apply congrArg (traceMetric g x)
  funext a b
  rw [DD_expand]
  simp only [extend_self]
  ring


open RicciFlow
open private P Var.DP from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciTimeDerivative

theorem connection_second (G : ℝ → RiemannianMetric M) (I : Set ℝ)
    (cv : Convex ℝ I) (hn : I.Nontrivial) (flow : IsFlow G I) (t : ℝ) (ht : t ∈ I)
    (x : M) (p u v w : Vec x) :
    Var.DP (G t) (velocityForm (G t)) x p u v w =
      -traceMetric (G t) x (fun a b => DD (G t) x p u a v w b) -
       traceMetric (G t) x (fun a b => DD (G t) x p a v w u b) := by
  have eq (y : M) (a b c : Vec y) :
      P (G t) (velocityForm (G t)) y a b c =
      -tracedRmD (G t) y a b c - divCurvature (G t) y b c a := by
    rw [← ricciDerivative_eq]
    exact connection_divergence G I cv hn flow t ht y a b c
  obtain ⟨hf,hf'⟩ := tracedRmD_rate (G t) x p u v w
  obtain ⟨hh,hh'⟩ := divCurvature_rate (G t) x p v w u
  rw [← hf',← hh']
  unfold Var.DP covThree
  simp_rw [eq]
  have de := d_sub hf.neg hh p
  simp only [Pi.neg_def,d_neg] at de
  rw [de]
  ring

lemma rmD_div_identity (x : M) (b u v w z : Vec x) :
    rmD g x b u v w z = rmD g x v w z u b - rmD g x u w z v b := by
  have h := rmD_bianchi g b u v w z
  rw [rmD_first g v b u, rmD_pair g u v b,rmD_pair g v u b] at h
  linarith

lemma DD_div_identity (x : M) (a b u v w z : Vec x) :
    DD g x a b u v w z = DD g x a v w z u b - DD g x a u w z v b := by
  have df (i j l m n : Vec x) :
      DiffScalar x (fun y => rmD g y (E x i y) (E x j y) (E x l y) (E x m y) (E x n y)) :=
    diff_scalar_on (isOpen_extChartAt_source x) (mem_extChartAt_source x)
      (rmD_smooth g (isOpen_extChartAt_source x) (extend_smooth x i) (extend_smooth x j)
        (extend_smooth x l) (extend_smooth x m) (extend_smooth x n))
  rw [DD_expand,DD_expand,DD_expand]
  conv_lhs =>
    enter [1,1,1,1,1,1,y]
    rw [rmD_div_identity]
  rw [d_sub (df v w z u b) (df u w z v b),
    rmD_div_identity g x _ u v w z,
    rmD_div_identity g x b _ v w z,
    rmD_div_identity g x b u _ w z,
    rmD_div_identity g x b u v _ z,
    rmD_div_identity g x b u v w _]
  ring

def comm4 (x : M) (p q u v w z : Vec x) :=
  DD g x p q u v w z - DD g x q p u v w z

theorem comm4_expand (x : M) (p q u v w z : Vec x) :
    comm4 g x p q u v w z =
      -(traceMetric g x (fun r s => rm g x p q u s * rm g x r v w z) +
        (traceMetric g x (fun r s => rm g x p q v s * rm g x u r w z) +
        (traceMetric g x (fun r s => rm g x p q w s * rm g x u v r z) +
         traceMetric g x (fun r s => rm g x p q z s * rm g x u v w r)))) := by
  have h := jet_comm_trace g 0 x p q ![u,v,w,z]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  exact h

theorem symbol_curl (G : ℝ → RiemannianMetric M) (I : Set ℝ)
    (cv : Convex ℝ I) (hn : I.Nontrivial) (flow : IsFlow G I) (t : ℝ) (ht : t ∈ I)
    (x : M) (u v w z : Vec x) :
    Var.DP (G t) (velocityForm (G t)) x u v w z -
    Var.DP (G t) (velocityForm (G t)) x v u w z =
    traceMetric (G t) x (fun a b => DD (G t) x a b u v w z -
      comm4 (G t) x u v a w z b - comm4 (G t) x u a w z v b +
      comm4 (G t) x v a w z u b) := by
  rw [connection_second G I cv hn flow t ht,connection_second G I cv hn flow t ht]
  simp only [traceMetric,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold comm4
  rw [DD_div_identity (G t) x (basis x i) (basis x j)]
  ring


lemma frame_insert (x : M) (v : Slots x 4) (i : Fin 4) :
    jet g 0 x (update v i (frameRate g x (v i))) =
    traceMetric g x (fun a b => traceMetric g x (fun r s =>
      rm g x r (v i) b s * jet g 0 x (update v i a))) := by
  rw [jet_insert]
  apply congrArg (traceMetric g x)
  funext a b
  rw [g.symm,frame_pairing]
  simp only [ricci,traceMetric,Finset.sum_mul,mul_assoc]

lemma trace_add (A B : Vec x → Vec x → ℝ) :
    traceMetric g x (fun a b => A a b + B a b) = traceMetric g x A + traceMetric g x B := by
  simp only [traceMetric,mul_add,Finset.sum_add_distrib]

lemma trace_neg (A : Vec x → Vec x → ℝ) :
    traceMetric g x (fun a b => -A a b) = -traceMetric g x A := by
  simp only [traceMetric,mul_neg,Finset.sum_neg_distrib]

lemma lowering (x : M) (u v w z : Vec x) :
    velocityForm g x z (curvature g (E x u) (E x v) (E x w) x) =
      -2 * rm g x u v w (frameRate g x z) := by
  unfold velocityForm rm
  rw [frame_pairing]

abbrev Wire := Fin 4 ⊕ Fin 4

def wirePerm (p q : Wire → Wire) (left : ∀ i, q (p i) = i)
    (right : ∀ i, p (q i) = i) : Equiv.Perm Wire := ⟨p,q,left,right⟩

def pairTerm (c : ℝ) (σ : Equiv.Perm Wire) : Term 0 :=
  ⟨0,0,rfl,c,σ⟩

lemma pairTerm_apply (x : M) (v : Slots x 4) (c : ℝ) (σ : Equiv.Perm Wire) :
    (pairTerm c σ).eval g x v = c * traceMetric g x (fun a b => traceMetric g x (fun r s =>
      let f := Sum.elim v (![a,b,r,s] : Slots x 4) ∘ σ
      rm g x (f (.inl 0)) (f (.inl 1)) (f (.inl 2)) (f (.inl 3)) *
      rm g x (f (.inr 0)) (f (.inr 1)) (f (.inr 2)) (f (.inr 3)))) := by
  simp only [pairTerm,Term.eval,jet]
  rfl

private def wire0 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inr 2,.inl 0,.inr 1,.inr 3] ![.inr 0,.inl 1,.inl 2,.inl 3])
  (Sum.elim ![.inl 1,.inr 1,.inr 2,.inr 3] ![.inr 0,.inl 2,.inl 0,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire1 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inr 2,.inl 1,.inr 1,.inr 3] ![.inl 0,.inr 0,.inl 2,.inl 3])
  (Sum.elim ![.inr 0,.inl 1,.inr 2,.inr 3] ![.inr 1,.inl 2,.inl 0,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire2 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inr 2,.inl 2,.inr 1,.inr 3] ![.inl 0,.inl 1,.inr 0,.inl 3])
  (Sum.elim ![.inr 0,.inr 1,.inl 1,.inr 3] ![.inr 2,.inl 2,.inl 0,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire3 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inr 2,.inl 3,.inr 1,.inr 3] ![.inl 0,.inl 1,.inl 2,.inr 0])
  (Sum.elim ![.inr 0,.inr 1,.inr 2,.inl 1] ![.inr 3,.inl 2,.inl 0,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire4 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 0,.inl 1,.inr 0,.inr 3] ![.inr 2,.inl 2,.inl 3,.inr 1])
  (Sum.elim ![.inl 0,.inl 1,.inr 1,.inr 2] ![.inl 2,.inr 3,.inr 0,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire5 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 0,.inl 1,.inl 2,.inr 3] ![.inr 0,.inr 2,.inl 3,.inr 1])
  (Sum.elim ![.inl 0,.inl 1,.inl 2,.inr 2] ![.inr 0,.inr 3,.inr 1,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire6 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 0,.inl 1,.inl 3,.inr 3] ![.inr 0,.inl 2,.inr 2,.inr 1])
  (Sum.elim ![.inl 0,.inl 1,.inr 1,.inl 2] ![.inr 0,.inr 3,.inr 2,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire7 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 0,.inl 1,.inr 1,.inr 3] ![.inr 0,.inl 2,.inl 3,.inr 2])
  (Sum.elim ![.inl 0,.inl 1,.inr 1,.inr 2] ![.inr 0,.inl 2,.inr 3,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire8 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 0,.inr 0,.inl 2,.inr 3] ![.inr 2,.inl 3,.inl 1,.inr 1])
  (Sum.elim ![.inl 0,.inr 2,.inl 2,.inr 1] ![.inl 1,.inr 3,.inr 0,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire9 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 0,.inr 0,.inl 3,.inr 3] ![.inl 2,.inr 2,.inl 1,.inr 1])
  (Sum.elim ![.inl 0,.inr 2,.inr 0,.inl 2] ![.inl 1,.inr 3,.inr 1,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire10 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 0,.inr 0,.inl 1,.inr 3] ![.inl 2,.inl 3,.inr 2,.inr 1])
  (Sum.elim ![.inl 0,.inl 2,.inr 0,.inr 1] ![.inl 1,.inr 3,.inr 2,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire11 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 0,.inr 0,.inr 1,.inr 3] ![.inl 2,.inl 3,.inl 1,.inr 2])
  (Sum.elim ![.inl 0,.inr 2,.inr 0,.inr 1] ![.inl 1,.inl 2,.inr 3,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire12 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 1,.inr 0,.inl 2,.inr 3] ![.inr 2,.inl 3,.inl 0,.inr 1])
  (Sum.elim ![.inr 2,.inl 0,.inl 2,.inr 1] ![.inl 1,.inr 3,.inr 0,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire13 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 1,.inr 0,.inl 3,.inr 3] ![.inl 2,.inr 2,.inl 0,.inr 1])
  (Sum.elim ![.inr 2,.inl 0,.inr 0,.inl 2] ![.inl 1,.inr 3,.inr 1,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire14 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 1,.inr 0,.inl 0,.inr 3] ![.inl 2,.inl 3,.inr 2,.inr 1])
  (Sum.elim ![.inl 2,.inl 0,.inr 0,.inr 1] ![.inl 1,.inr 3,.inr 2,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private def wire15 : Equiv.Perm Wire := wirePerm
  (Sum.elim ![.inl 1,.inr 0,.inr 1,.inr 3] ![.inl 2,.inl 3,.inl 0,.inr 2])
  (Sum.elim ![.inr 2,.inl 0,.inr 0,.inr 1] ![.inl 1,.inl 2,.inr 3,.inl 3])
  (by rintro (i|i) <;> fin_cases i <;> rfl)
  (by rintro (i|i) <;> fin_cases i <;> rfl)

private lemma frameTerm0 (x : M) (v : Slots x 4) :
    (pairTerm 1 wire0).eval g x v = rm g x (frameRate g x (v 0)) (v 1) (v 2) (v 3) := by
  rw [pairTerm_apply,one_mul]
  exact (frame_insert g x v 0).symm

private lemma frameTerm1 (x : M) (v : Slots x 4) :
    (pairTerm 1 wire1).eval g x v = rm g x (v 0) (frameRate g x (v 1)) (v 2) (v 3) := by
  rw [pairTerm_apply,one_mul]
  exact (frame_insert g x v 1).symm

private lemma frameTerm2 (x : M) (v : Slots x 4) :
    (pairTerm 1 wire2).eval g x v = rm g x (v 0) (v 1) (frameRate g x (v 2)) (v 3) := by
  rw [pairTerm_apply,one_mul]
  exact (frame_insert g x v 2).symm

private lemma frameTerm3 (x : M) (v : Slots x 4) :
    (pairTerm (-1) wire3).eval g x v = -rm g x (v 0) (v 1) (v 2) (frameRate g x (v 3)) := by
  rw [pairTerm_apply,neg_one_mul]
  exact congrArg Neg.neg (frame_insert g x v 3).symm

private lemma commTerms0 (x : M) (v : Slots x 4) :
    ((pairTerm 1 wire4).eval g x v +
    ((pairTerm 1 wire5).eval g x v +
    ((pairTerm 1 wire6).eval g x v +
    ((pairTerm 1 wire7).eval g x v)))) =
    -traceMetric g x (fun a b => comm4 g x (v 0) (v 1) a (v 2) (v 3) b) := by
  simp only [comm4_expand,trace_neg,trace_add,pairTerm_apply,one_mul,neg_one_mul,neg_neg,neg_add]
  rfl

private lemma commTerms1 (x : M) (v : Slots x 4) :
    ((pairTerm 1 wire8).eval g x v +
    ((pairTerm 1 wire9).eval g x v +
    ((pairTerm 1 wire10).eval g x v +
    ((pairTerm 1 wire11).eval g x v)))) =
    -traceMetric g x (fun a b => comm4 g x (v 0) a (v 2) (v 3) (v 1) b) := by
  simp only [comm4_expand,trace_neg,trace_add,pairTerm_apply,one_mul,neg_one_mul,neg_neg,neg_add]
  rfl

private lemma commTerms2 (x : M) (v : Slots x 4) :
    ((pairTerm (-1) wire12).eval g x v +
    ((pairTerm (-1) wire13).eval g x v +
    ((pairTerm (-1) wire14).eval g x v +
    ((pairTerm (-1) wire15).eval g x v)))) =
    traceMetric g x (fun a b => comm4 g x (v 1) a (v 2) (v 3) (v 0) b) := by
  simp only [comm4_expand,trace_neg,trace_add,pairTerm_apply,one_mul,neg_one_mul,neg_neg,neg_add]
  rfl

def baseTerms : List (Term 0) :=
  [pairTerm 1 wire0, pairTerm 1 wire1, pairTerm 1 wire2, pairTerm (-1) wire3,
   pairTerm 1 wire4, pairTerm 1 wire5, pairTerm 1 wire6, pairTerm 1 wire7,
   pairTerm 1 wire8, pairTerm 1 wire9, pairTerm 1 wire10, pairTerm 1 wire11,
   pairTerm (-1) wire12, pairTerm (-1) wire13, pairTerm (-1) wire14, pairTerm (-1) wire15]


lemma heat_zero (x : M) (v : Slots x 4) :
    heatTrace g 0 x v = traceMetric g x (fun a b => DD g x a b (v 0) (v 1) (v 2) (v 3)) := by
  unfold heatTrace DD
  apply congrArg (traceMetric g x)
  funext a b
  apply congrArg (jet g 2 x)
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 800000 in
lemma movingRate_heat (G : ℝ → RiemannianMetric M) (I : Set ℝ)
    (cv : Convex ℝ I) (hn : I.Nontrivial) (flow : IsFlow G I) (t : ℝ) (ht : t ∈ I)
    (x : M) (v : Slots x 4) :
    movingRate (G t) x v = heatTrace (G t) 0 x v +
      (baseTerms.map fun q => q.eval (G t) x v).sum := by
  unfold movingRate loweredRate
  rw [symbol_curl G I cv hn flow t ht, lowering,heat_zero]
  rw [trace_add,trace_sub,trace_sub]
  simp only [baseTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    frameTerm0,frameTerm1,frameTerm2,frameTerm3]
  have e₁ := commTerms0 (G t) x v
  have e₂ := commTerms1 (G t) x v
  have e₃ := commTerms2 (G t) x v
  linear_combination -e₁ - e₂ - e₃

theorem evolution_zero (G : ℝ → RiemannianMetric M) (I : Set ℝ)
    (cv : Convex ℝ I) (flow : IsFlow G I) (t : ℝ) (ht : t ∈ I)
    (x : M) (v : ℝ → Slots x 4)
    (dv : ∀ i, HasDerivWithinAt (fun r => v r i)
      (sharp (G t) x (ricci (G t) x (v t i))) I t) :
    HasDerivWithinAt (fun r => jet (G r) 0 x (v r))
      (heatTrace (G t) 0 x (v t) + (baseTerms.map fun q => q.eval (G t) x (v t)).sum) I t := by
  by_cases hn : I.Nontrivial
  · rw [← movingRate_heat G I cv hn flow t ht]
    exact jet_zero_rate G I cv flow t ht x v dv
  rw [hasDerivWithinAt_iff_tendsto_slope, (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem ht]
  simp

abbrev MT (x : M) (k : ℕ) := MultilinearMap ℝ (fun _ : Fin k => Vec x) ℝ

/-- Resolves the inverse metric as a sum of dimension-many elementary tensors. -/
def Resolves (x : M) (W : Fin M.dim → Vec x) :=
  ∀ F : Vec x → Vec x → ℝ,
    (∀ b, ∃ L : Cotangent M x, ∀ a, F a b = L a) →
    (∀ a, ∃ L : Cotangent M x, ∀ b, F a b = L b) →
    traceMetric g x F = ∑ i, F (W i) (W i)

open scoped MatrixOrder in
theorem resolution (x : M) : ∃ W, Resolves g x W := by
  have hp := (Parabolic.LocalMetric.pos g x).inv.posSemidef
  obtain ⟨A,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  refine ⟨fun i => ∑ j, A i j • basis x j, ?_⟩
  intro F h h'
  let B := bilinearize F h h'
  change traceMetric g x (fun a b => B a b) =
    ∑ i, B (∑ j, A i j • basis x j) (∑ j, A i j • basis x j)
  rw [traceMetric,ha]
  simp only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Finset.sum_mul,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ∑ k, A k i * A k j * B (basis x i) (basis x j))]
  simp_rw [mul_assoc]
  conv_lhs =>
    arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma trace_sum {ι : Type} [Fintype ι] (x : M) (F : ι → Vec x → Vec x → ℝ) :
    traceMetric g x (fun a b => ∑ i, F i a b) = ∑ i, traceMetric g x (F i) := by
  simp only [traceMetric,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma contraction_resolution {W : Fin M.dim → Vec x} (hW : Resolves g x W)
    (k : ℕ) (F H : MT x k) :
    contraction g x k F H = ∑ I : Fin k → Fin M.dim, F (W ∘ I) * H (W ∘ I) := by
  induction k with
  | zero =>
    rw [contraction,Fintype.sum_unique]
    have e : W ∘ (default : Fin 0 → Fin M.dim) = Fin.elim0 := funext (fun i => i.elim0)
    rw [e]
  | succ k ih =>
    have e (u v : Vec x) :
        contraction g x k (fun w => F (Fin.cons u w)) (fun w => H (Fin.cons v w)) =
        ∑ I : Fin k → Fin M.dim, F (Fin.cons u (W ∘ I)) * H (Fin.cons v (W ∘ I)) :=
      ih (F.curryLeft u) (H.curryLeft v)
    rw [contraction]
    simp_rw [e]
    rw [trace_sum g x (fun I u v => F (Fin.cons u (W ∘ I)) * H (Fin.cons v (W ∘ I)))]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin M.dim)), Fintype.sum_prod_type,
      Finset.sum_comm (f := fun i j => F (W ∘ (Fin.consEquiv _ (i,j))) * H (W ∘ (Fin.consEquiv _ (i,j))))]
    refine Finset.sum_congr rfl fun I _ => ?_
    have ec (i : Fin M.dim) : W ∘ (Fin.consEquiv (fun _ : Fin (k+1) => Fin M.dim) (i,I)) =
        Fin.cons (W i) (W ∘ I) := by
      funext l
      cases l using Fin.cases <;> rfl
    simp_rw [ec]
    apply hW
    · intro b
      let L := F.toLinearMap (Fin.cons 0 (W ∘ I)) 0
      refine ⟨H (Fin.cons b (W ∘ I)) • L,fun a => ?_⟩
      simp only [LinearMap.smul_apply,smul_eq_mul,L,MultilinearMap.toLinearMap_apply,
        Fin.update_cons_zero,mul_comm]
    · intro a
      let L := H.toLinearMap (Fin.cons 0 (W ∘ I)) 0
      refine ⟨F (Fin.cons a (W ∘ I)) • L,fun b => ?_⟩
      simp only [LinearMap.smul_apply,smul_eq_mul,L,MultilinearMap.toLinearMap_apply,
        Fin.update_cons_zero]


lemma jet_contract {W : Fin M.dim → Vec x} (hW : Resolves g x W) (m : ℕ) :
    contraction g x (4+m) (jet g m x) (jet g m x) =
    ∑ I : Fin (4+m) → Fin M.dim, jet g m x (W ∘ I) ^ 2 := by
  have h := contraction_resolution g hW (4+m) ((jets g m).val x) ((jets g m).val x)
  have e : ⇑((jets g m).val x) = jet g m x := funext (jets_apply g m x)
  simpa only [e,sq] using h

theorem jetNorm_sq (x : M) (m : ℕ) :
    jetNorm g m x ^ 2 = contraction g x (4+m) (jet g m x) (jet g m x) := by
  obtain ⟨W,hW⟩ := resolution g x
  apply Real.sq_sqrt
  rw [jet_contract g hW]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem jet_component {W : Fin M.dim → Vec x} (hW : Resolves g x W)
    (m : ℕ) (I : Fin (4+m) → Fin M.dim) :
    |jet g m x (W ∘ I)| ≤ jetNorm g m x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,jet_contract g hW]
  exact Finset.single_le_sum (f := fun J => jet g m x (W ∘ J)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ I)

lemma trace_four {W : Fin M.dim → Vec x} (hW : Resolves g x W) (F : MT x 4) :
    traceMetric g x (fun a b => traceMetric g x (fun r s => F ![a,b,r,s])) =
      ∑ i, ∑ j, F ![W i,W i,W j,W j] := by
  have h (a b : Vec x) : traceMetric g x (fun r s => F ![a,b,r,s]) =
      ∑ j, F ![a,b,W j,W j] :=
    hW _ (fun s => ⟨F.toLinearMap ![a,b,0,s] 2, fun _ => by rw [MultilinearMap.toLinearMap_apply]; apply congrArg F; funext l; fin_cases l <;> rfl⟩)
      (fun r => ⟨F.toLinearMap ![a,b,r,0] 3, fun _ => by rw [MultilinearMap.toLinearMap_apply]; apply congrArg F; funext l; fin_cases l <;> rfl⟩)
  simp_rw [h]
  rw [trace_sum g x (fun j a b => F ![a,b,W j,W j]),Finset.sum_comm (f := fun i j => F ![W i,W i,W j,W j])]
  exact Finset.sum_congr rfl fun j _ => hW _
    (fun b => ⟨F.toLinearMap ![0,b,W j,W j] 0, fun _ => by rw [MultilinearMap.toLinearMap_apply]; apply congrArg F; funext l; fin_cases l <;> rfl⟩)
    (fun a => ⟨F.toLinearMap ![a,0,W j,W j] 1, fun _ => by rw [MultilinearMap.toLinearMap_apply]; apply congrArg F; funext l; fin_cases l <;> rfl⟩)

def Term.product {m : ℕ} (q : Term m) (g : RiemannianMetric M) (x : M) :
    MultilinearMap ℝ (fun _ : Fin (4+m) ⊕ Fin 4 => Vec x) ℝ :=
  let A : MultilinearMap ℝ (fun _ : Fin (4+q.a) ⊕ Fin (4+q.b) => Vec x) ℝ :=
    MultilinearMap.uncurrySum (((jets g q.a).val x).smulRight ((jets g q.b).val x))
  A.domDomCongr q.perm

lemma product_eval {m : ℕ} (q : Term m) (v : Slots x (4+m)) (w : Slots x 4) :
    (q.product g x).currySum v w =
      jet g q.a x (fun i => Sum.elim v w (q.perm (.inl i))) *
      jet g q.b x (fun i => Sum.elim v w (q.perm (.inr i))) := by
  rw [← jets_apply,← jets_apply]
  rfl

lemma term_eval {m : ℕ} (q : Term m) (v : Slots x (4+m)) :
    q.eval g x v = q.coeff * traceMetric g x (fun a b =>
      traceMetric g x (fun r s => (q.product g x).currySum v ![a,b,r,s])) := by
  simp_rw [product_eval]
  rfl


lemma four_bound {W : Fin M.dim → Vec x} (hW : Resolves g x W)
    {m : ℕ} (q : Term m) (I : Fin (4+m) → Fin M.dim) (i j : Fin M.dim) :
    |(q.product g x).currySum (W ∘ I) ![W i,W i,W j,W j]| ≤
      jetNorm g q.a x * jetNorm g q.b x := by
  let J : Fin 4 → Fin M.dim := ![i,i,j,j]
  have e : Sum.elim (W ∘ I) ![W i,W i,W j,W j] = W ∘ Sum.elim I J := by
    funext l
    rcases l with l | l
    · rfl
    · fin_cases l <;> rfl
  rw [product_eval, e, abs_mul]
  exact mul_le_mul (jet_component g hW q.a (fun l => Sum.elim I J (q.perm (.inl l))))
    (jet_component g hW q.b (fun l => Sum.elim I J (q.perm (.inr l))))
    (abs_nonneg _) (Real.sqrt_nonneg _)

lemma term_bound {W : Fin M.dim → Vec x} (hW : Resolves g x W)
    {m : ℕ} (q : Term m) (I : Fin (4+m) → Fin M.dim) :
    |q.eval g x (W ∘ I)| ≤ |q.coeff| * (M.dim : ℝ)^2 * (jetNorm g q.a x * jetNorm g q.b x) := by
  rw [term_eval,trace_four g hW, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ =>
      four_bound g hW q I i j)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sq,mul_assoc]

def traceFourLin (x : M) : MT x 4 →ₗ[ℝ] ℝ where
  toFun F := traceMetric g x (fun a b => traceMetric g x (fun r s => F ![a,b,r,s]))
  map_add' F H := by simp only [add_apply,trace_add]
  map_smul' c F := by
    simp only [smul_apply,smul_eq_mul,MetricVariation.trace_scale,RingHom.id_apply]

def termTensor {m : ℕ} (x : M) (q : Term m) : MT x (4+m) :=
  q.coeff • (traceFourLin g x).compMultilinearMap (q.product g x).currySum

lemma termTensor_apply {m : ℕ} (x : M) (q : Term m) (v : Slots x (4+m)) :
    termTensor g x q v = q.eval g x v := (term_eval g q v).symm

def quadratic {m : ℕ} (x : M) (Q : List (Term m)) : MT x (4+m) :=
  (Q.map (termTensor g x)).sum

lemma quadratic_apply {m : ℕ} (x : M) (Q : List (Term m)) (v : Slots x (4+m)) :
    quadratic g x Q v = (Q.map fun q => q.eval g x v).sum := by
  induction Q with
  | nil => simp [quadratic]
  | cons q Q ih =>
    unfold quadratic at *
    simp only [List.map_cons,List.sum_cons,add_apply,termTensor_apply,ih]

def cost (n : ℕ) {m : ℕ} (Q : List (Term m)) :=
  (Q.map fun q => |q.coeff| * (n : ℝ)^2).sum

lemma quadratic_component {W : Fin M.dim → Vec x} (hW : Resolves g x W)
    {m : ℕ} (Q : List (Term m)) (I : Fin (4+m) → Fin M.dim) :
    jet g m x (W ∘ I) * quadratic g x Q (W ∘ I) ≤
      reaction (cost M.dim Q) m (fun j => jetNorm g j x) := by
  rw [quadratic_apply]
  induction Q with
  | nil => simp [cost,reaction]
  | cons q Q ih =>
    unfold cost reaction at *
    rw [List.map_cons,List.sum_cons,mul_add,List.map_cons,List.sum_cons,add_mul]
    refine add_le_add ?_ ih
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine (mul_le_mul (jet_component g hW m I) (term_bound g hW q I)
      (abs_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_left_comm,← mul_assoc (jetNorm g m x)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ord := q.order
    have sub : m - q.a = q.b := by omega
    have h := Finset.single_le_sum
      (f := fun i => jetNorm g m x * jetNorm g i x * jetNorm g (m-i) x)
      (fun i _ => by unfold jetNorm; positivity)
      (Finset.mem_range.mpr (show q.a < m+1 by omega))
    rw [sub] at h
    exact h


def reactionConstant (n : ℕ) {m : ℕ} (Q : List (Term m)) :=
  2 * (n : ℝ)^(4+m) * cost n Q

theorem reactionConstant_nn (n : ℕ) {m : ℕ} (Q : List (Term m)) :
    0 ≤ reactionConstant n Q := by
  have hc : 0 ≤ cost n Q := by
    induction Q with
    | nil => simp [cost]
    | cons q Q ih =>
      simp only [cost,List.map_cons,List.sum_cons] at *
      exact add_nonneg (by positivity) ih
  unfold reactionConstant
  positivity

theorem quadratic_energy {m : ℕ} (x : M) (Q : List (Term m)) :
    2 * contraction g x (4+m) (jet g m x) (quadratic g x Q) ≤
      reaction (reactionConstant M.dim Q) m (fun j => jetNorm g j x) := by
  obtain ⟨W,hW⟩ := resolution g x
  have e : ⇑((jets g m).val x) = jet g m x := funext (jets_apply g m x)
  have h := contraction_resolution g hW (4+m) ((jets g m).val x) (quadratic g x Q)
  rw [e] at h
  rw [h]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun I _ => quadratic_component g hW Q I)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,reaction,reactionConstant,mul_assoc]
  exact le_rfl

def innerJet (x : M) (k : ℕ) : MT x k →ₗ[ℝ] MT x k →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun F H : MT x k => contraction g x k F H)
    (by
      intro F G H
      obtain ⟨W,hW⟩ := resolution g x
      simp only [contraction_resolution g hW,add_apply, add_mul,Finset.sum_add_distrib])
    (by
      intro c F H
      obtain ⟨W,hW⟩ := resolution g x
      simp only [contraction_resolution g hW,smul_apply, smul_eq_mul, mul_assoc,
        Finset.mul_sum])
    (by
      intro F G H
      obtain ⟨W,hW⟩ := resolution g x
      simp only [contraction_resolution g hW,add_apply, mul_add,Finset.sum_add_distrib])
    (by
      intro c F H
      obtain ⟨W,hW⟩ := resolution g x
      simp only [contraction_resolution g hW,smul_apply, smul_eq_mul,
        Finset.mul_sum,mul_left_comm])

lemma inner_symm (F H : MT x k) : innerJet g x k F H = innerJet g x k H F := by
  obtain ⟨W,hW⟩ := resolution g x
  change contraction g x k F H = contraction g x k H F
  rw [contraction_resolution g hW,contraction_resolution g hW]
  exact Finset.sum_congr rfl fun i _ => mul_comm ..

def sliceT (T : CT M (k+1)) (Y : TangentField M) : CT M k :=
  fun y => (T y).curryLeft (Y y)

lemma slice_smooth_on {S : CT M (k+1)} (h : tensorOn U S) {Y : TangentField M}
    (hy : VectorFieldOn M U Y) : tensorOn U (sliceT S Y) := by
  intro B hb sub W hw
  have hV (i : Fin (k+1)) : VectorFieldOn M B ((Fin.cons Y W : Tests M (k+1)) i) := by
    cases i using Fin.cases
    · simpa using! hy.mono sub
    · simpa using hw _
  apply (h B hb sub _ hV).congr
  intro y _
  rw [tensorEval,tensorEval,cons_fields]
  rfl

def pairedSlice (S R : CT M (k+1)) : BilinearField M :=
  fun y => ((innerJet g y k).compl₁₂ (S y).curryLeft (R y).curryLeft)

lemma inner_succ (S R : CT M (k+1)) (x : M) :
    innerJet g x (k+1) (S x) (R x) = TensorCalculus.contraction g (pairedSlice g S R) x := by
  change contraction g x (k+1) _ _ = _
  rw [contraction]
  rfl

theorem inner_smooth (k : ℕ) (S R : CT M k) (hs : tensorOn U S) (hr : tensorOn U R)
    (ho : IsOpen U) : ScalarOn M U (fun y => innerJet g y k (S y) (R y)) := by
  induction k generalizing U with
  | zero =>
    let W : Tests M 0 := Fin.elim0
    have hw (i : Fin 0) : VectorFieldOn M U (W i) := i.elim0
    apply ((hs U ho Subset.rfl W hw).mul (hr U ho Subset.rfl W hw)).congr
    intro y _
    change contraction g y 0 _ _ = _
    rw [contraction]
    have e : (fun i => W i y) = (Fin.elim0 : Slots y 0) := funext fun i => i.elim0
    change S y Fin.elim0 * R y Fin.elim0 = tensorEval S W y * tensorEval R W y
    simp only [tensorEval,e]
  | succ k ih =>
    simp_rw [inner_succ]
    apply contraction_smooth g _ ho
    intro B hb sub Y Z hy hz
    have hs' : tensorOn B S := fun A ha h => hs A ha (h.trans sub)
    have hr' : tensorOn B R := fun A ha h => hr A ha (h.trans sub)
    exact ih _ _ (slice_smooth_on hs' hy) (slice_smooth_on hr' hz) hb


def HasCov (T : CT M k) (x : M) (p : Vec x) (A : MT x k) : Prop :=
  ∀ B : Set M, IsOpen B → x ∈ B → ∀ V : Tests M k, (∀ i, VectorFieldOn M B (V i)) →
    testD g T (E x p) V x = A (fun i => V i x)

lemma jets_cov (m : ℕ) (x : M) (p : Vec x) :
    HasCov g (jets g m).val x p (((jets g (m+1)).val x).curryLeft p) := by
  intro B hb hx V hv
  have h := deriv_eval g hb hx (jets g m).property hv (E x p)
  rw [extend_self] at h
  exact h.symm

lemma testD_slice (S : CT M (k+1)) (X Y : TangentField M) (V : Tests M k) :
    testD g S X (Fin.cons Y V) x =
    testD g (sliceT S Y) X V x - sliceT S (nabla g X Y) x (fun i => V i x) := by
  have eq (Z : TangentField M) (W : Tests M k) :
      tensorEval S (Fin.cons Z W) = tensorEval (sliceT S Z) W := by
    funext y
    rw [tensorEval,cons_fields]
    rfl
  unfold testD slotD
  rw [Fin.sum_univ_succ,Fin.cons_zero,Fin.update_cons_zero]
  simp only [Fin.cons_succ,← Fin.cons_update,eq]
  rw [← sub_sub,sub_right_comm]
  rfl

lemma slice_cov {S : CT M (k+1)} {A : MT x (k+1)} {p : Vec x}
    (hs : HasCov g S x p A) {Y : TangentField M}
    (ho : IsOpen U) (hx : x ∈ U) (hy : VectorFieldOn M U Y) :
    HasCov g (sliceT S Y) x p
      (A.curryLeft (Y x) + (S x).curryLeft (leviCivita g Y x p)) := by
  intro B hb hin V hv
  have hw (i : Fin (k+1)) : VectorFieldOn M (B ∩ U) ((Fin.cons Y V : Tests M (k+1)) i) := by
    cases i using Fin.cases
    · simpa using! hy.mono inter_subset_right
    · simpa using! (hv _).mono inter_subset_left
  have h := hs _ (hb.inter ho) ⟨hin,hx⟩ _ hw
  rw [testD_slice,cons_fields] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  simp only [sliceT,nabla,extend_self,add_apply]
  rfl

lemma inner_rec (F H : MT x (k+1)) :
    innerJet g x (k+1) F H =
      traceMetric g x (fun a b => innerJet g x k (F.curryLeft a) (H.curryLeft b)) := by
  change contraction g x (k+1) _ _ = _
  rw [contraction]
  rfl

lemma paired_smooth {S R : CT M (k+1)} (hs : tensorOn U S) (hr : tensorOn U R) :
    bilinearOn U (pairedSlice g S R) := by
  intro B hb sub Y Z hy hz
  have hs' : tensorOn B S := fun A ha h => hs A ha (h.trans sub)
  have hr' : tensorOn B R := fun A ha h => hr A ha (h.trans sub)
  exact inner_smooth g k _ _ (slice_smooth_on hs' hy) (slice_smooth_on hr' hz) hb

theorem inner_deriv (k : ℕ) (S R : CT M k) (ho : IsOpen U) (hx : x ∈ U)
    (hs : tensorOn U S) (hr : tensorOn U R) (p : Vec x) (A B : MT x k)
    (ha : HasCov g S x p A) (hb : HasCov g R x p B) :
    d (fun y => innerJet g y k (S y) (R y)) x p =
    innerJet g x k A (R x) + innerJet g x k (S x) B := by
  induction k generalizing U with
  | zero =>
    let W : Tests M 0 := Fin.elim0
    have hw (i : Fin 0) : VectorFieldOn M U (W i) := i.elim0
    have ea := ha U ho hx W hw
    have eb := hb U ho hx W hw
    have e (y : M) : (fun i => W i y) = (Fin.elim0 : Slots y 0) := funext fun i => i.elim0
    simp only [testD,slotD,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,extend_self,e] at ea eb
    have eq (y : M) : innerJet g y 0 (S y) (R y) = tensorEval S W y * tensorEval R W y := by
      change contraction g y 0 _ _ = _
      rw [contraction]
      change _ = S y (fun i => W i y) * R y (fun i => W i y)
      rw [e]
    simp_rw [eq]
    rw [d_mul (diff_scalar_on ho hx (hs U ho Subset.rfl W hw))
      (diff_scalar_on ho hx (hr U ho Subset.rfl W hw)),ea,eb]
    change _ = contraction g x 0 _ _ + contraction g x 0 _ _
    simp only [contraction,tensorEval,e]
    ring
  | succ k ih =>
    have ho' := isOpen_extChartAt_source (I := M.model) x
    have hx' := mem_extChartAt_source (I := M.model) x
    have hs' : tensorOn (U ∩ (extChartAt M.model x).source) S :=
      fun A ha h => hs A ha (h.trans inter_subset_left)
    have hr' : tensorOn (U ∩ (extChartAt M.model x).source) R :=
      fun A ha h => hr A ha (h.trans inter_subset_left)
    have he (a : Vec x) : VectorFieldOn M (U ∩ (extChartAt M.model x).source) (E x a) :=
      (extend_smooth x a).mono inter_subset_right
    have eq : (fun y => innerJet g y (k+1) (S y) (R y)) =
        TensorCalculus.contraction g (pairedSlice g S R) := funext (inner_succ g S R)
    rw [eq,contraction_derivative g _ ho hx (paired_smooth g hs hr),inner_rec,inner_rec,← trace_add]
    apply congrArg (traceMetric g x)
    funext a b
    have h := ih _ _ (ho.inter ho') ⟨hx,hx'⟩ (slice_smooth_on hs' (he a))
      (slice_smooth_on hr' (he b)) _ _ (slice_cov g ha ho' hx' (extend_smooth x a))
      (slice_cov g hb ho' hx' (extend_smooth x b))
    unfold bilinearD
    change d (fun y => innerJet g y k (sliceT S (E x a) y) (sliceT R (E x b) y)) x p -
      innerJet g x k ((S x).curryLeft _) ((R x).curryLeft b) -
      innerJet g x k ((S x).curryLeft a) ((R x).curryLeft _) = _
    rw [h]
    simp only [sliceT,extend_self,map_add,LinearMap.add_apply]
    ring


def heatTensor (x : M) (m : ℕ) : MT x (4+m) :=
  ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
    ((((jets g (m+2)).val x).curryLeft (basis x i)).curryLeft (basis x j))

lemma heatTensor_apply (x : M) (m : ℕ) (v : Slots x (4+m)) :
    heatTensor g x m v = heatTrace g m x v := by
  unfold heatTensor heatTrace traceMetric
  simp only [sum_apply,smul_apply,smul_eq_mul,
    MultilinearMap.curryLeft_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (_ * ·) (jets_apply g (m+2) x _)

lemma inner_heat (x : M) (m : ℕ) (F : MT x (4+m)) :
    innerJet g x (4+m) F (heatTensor g x m) =
    traceMetric g x (fun a b => innerJet g x (4+m) F
      ((((jets g (m+2)).val x).curryLeft a).curryLeft b)) := by
  simp only [heatTensor,map_sum,map_smul,smul_eq_mul,traceMetric]

lemma norm_inner (m : ℕ) (x : M) :
    jetNorm g m x ^ 2 = innerJet g x (4+m) ((jets g m).val x) ((jets g m).val x) := by
  rw [jetNorm_sq]
  change _ = contraction g x (4+m) _ _
  rw [show ⇑((jets g m).val x) = jet g m x from funext (jets_apply g m x)]

theorem norm_smooth (m : ℕ) : ScalarOn M univ (fun y => jetNorm g m y ^ 2) :=
  (inner_smooth g _ _ _ (jets g m).property (jets g m).property isOpen_univ).congr
    (fun y _ => norm_inner g m y)

/-- The peak in the barrier estimate is the attained spatial maximum. -/
theorem peak_isGreatest [Nonempty M] (closed : Closed M) :
    IsGreatest (range (rmNorm g)) (peak g) := by
  let : CompactSpace M := closed.1
  have hc : ContinuousOn (fun w => rmNorm g w ^ 2) univ := by
    simpa only [jetNorm_zero] using (norm_smooth g 0).continuousOn
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc
  have pos : 0 ≤ rmNorm g a := Real.sqrt_nonneg _
  have bound (w : M) : rmNorm g w ≤ rmNorm g a := by
    have hw : rmNorm g w ^ 2 ≤ rmNorm g a ^ 2 := ha (mem_univ w)
    nlinarith
  have top : IsGreatest (range (rmNorm g)) (rmNorm g a) := by
    refine ⟨mem_range_self a, ?_⟩
    rintro _ ⟨w,rfl⟩
    exact bound w
  have hi : IsGreatest (insert 0 (range (rmNorm g))) (rmNorm g a) := by
    refine ⟨mem_insert_of_mem _ top.1, ?_⟩
    rintro _ (rfl | h)
    · exact pos
    · exact top.2 h
  rw [peak,hi.csSup_eq]
  exact top

lemma norm_first (m : ℕ) (x : M) (p : Vec x) :
    d (fun y => jetNorm g m y ^ 2) x p =
    2 * innerJet g x (4+m) ((jets g m).val x) (((jets g (m+1)).val x).curryLeft p) := by
  simp_rw [norm_inner]
  rw [inner_deriv g _ _ _ isOpen_univ (mem_univ x) (jets g m).property
    (jets g m).property p _ _ (jets_cov g m x p) (jets_cov g m x p),inner_symm,two_mul]

open private hessEq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HessianTimeDerivative

lemma norm_second (m : ℕ) (x : M) (p q : Vec x) :
    g.g x (leviCivita g (gradient g (fun y => jetNorm g m y ^ 2)) x p) q =
      2 * (innerJet g x (4+m) (((jets g (m+1)).val x).curryLeft p)
        (((jets g (m+1)).val x).curryLeft q) +
      innerJet g x (4+m) ((jets g m).val x)
        ((((jets g (m+2)).val x).curryLeft p).curryLeft q)) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hs (j : ℕ) : tensorOn (extChartAt M.model x).source (jets g j).val :=
    fun A ha _ => (jets g j).property A ha (subset_univ A)
  have h := inner_deriv g _ _ _ ho hx (hs m) (slice_smooth_on (hs (m+1)) (extend_smooth x q))
    p _ _ (jets_cov g m x p) (slice_cov g (jets_cov g (m+1) x p) ho hx (extend_smooth x q))
  unfold sliceT at h
  rw [hessEq g _ x ((norm_smooth g m).mono (subset_univ _))]
  simp_rw [norm_first]
  rw [MetricVariation.d_scale,h]
  simp only [extend_self,map_add]
  ring

theorem norm_laplacian (m : ℕ) (x : M) :
    laplacian g (fun y => jetNorm g m y ^ 2) x =
    2 * (jetNorm g (m+1) x ^ 2 + innerJet g x (4+m) ((jets g m).val x) (heatTensor g x m)) := by
  unfold laplacian divergence
  simp_rw [norm_second]
  rw [MetricVariation.trace_scale,trace_add,norm_inner,inner_heat]
  apply congrArg (2 * ·)
  apply congrArg (· + _)
  exact (inner_rec g (k := 4+m) ((jets g (m+1)).val x) ((jets g (m+1)).val x)).symm


open scoped Matrix Matrix.Norms.Operator

abbrev Bi (x : M) := Vec x →ₗ[ℝ] Cotangent M x

def matAt (F : Bi x) (W : Fin M.dim → Vec x) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => F (W i) (W j)

def coordsAt (x : M) (W : Fin M.dim → Vec x) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => (basis x).coord i (W j)

lemma matAt_change (F : Bi x) (W : Fin M.dim → Vec x) :
    matAt F W = (coordsAt x W)ᵀ * matAt F (basis x) * coordsAt x W := by
  ext i j
  have span (l : Fin M.dim) : ∑ k, coordsAt x W k l • basis x k = W l :=
    (basis x).sum_repr _
  change F (W i) (W j) = _
  conv_lhs => rw [← span i, ← span j]
  simp only [map_sum, LinearMap.sum_apply, map_smul,LinearMap.smul_apply,smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [matAt,Matrix.of_apply]
  ring

lemma trace_matAt (x : M) (F : Bi x) (W : Fin M.dim → Vec x)
    (hw : (matAt (g.g x) W).det ≠ 0) :
    traceMetric g x (fun a b => F a b) =
      ∑ i, ∑ j, (matAt (g.g x) W)⁻¹ i j * F (W i) (W j) := by
  let C := coordsAt x W
  have hc : IsUnit C.det := by
    rw [matAt_change,Matrix.det_mul] at hw
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hw)
  have ht : IsUnit Cᵀ.det := by rw [Matrix.det_transpose]; exact hc
  have e (V : Fin M.dim → Vec x) :
      (∑ i, ∑ j, (matAt (g.g x) V)⁻¹ i j * F (V i) (V j)) =
        Matrix.trace ((matAt (g.g x) V)⁻¹ * (matAt F V)ᵀ) := by
    simp only [Matrix.trace, Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    rfl
  refine (e (basis x)).trans ?_
  rw [e,matAt_change _ W,matAt_change F W,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  change _ = Matrix.trace (C⁻¹ * ((matAt (g.g x) (basis x))⁻¹ * Cᵀ⁻¹) *
    (Cᵀ * ((matAt F (basis x))ᵀ * C)))
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Cᵀ⁻¹,
    Matrix.nonsing_inv_mul _ ht, Matrix.one_mul,← Matrix.mul_assoc _ _ C,
    Matrix.trace_mul_comm C⁻¹,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hc,Matrix.mul_one]


def Moves (G : ℝ → RiemannianMetric M) (I : Set ℝ) (t : ℝ) (x : M)
    (V : ℝ → Vec x) :=
  HasDerivWithinAt V (frameRate (G t) x (V t)) I t

variable {G : ℝ → RiemannianMetric M} {I : Set ℝ} {t : ℝ}

lemma trace_motion (flow : IsFlow G I) (ht : t ∈ I) (F : ℝ → Bi x) (D : Bi x)
    (h : ∀ A B, Moves G I t x A → Moves G I t x B →
      HasDerivWithinAt (fun s => F s (A s) (B s)) (D (A t) (B t)) I t) :
    HasDerivWithinAt (fun s => traceMetric (G s) x fun a b => F s a b)
      (traceMetric (G t) x fun a b => D a b) I t := by
  let W := fun (s : ℝ) (i : Fin M.dim) =>
    basis x i + (s-t) • frameRate (G t) x (basis x i)
  have atT : W t = ⇑(basis x) := by funext i; simp [W]
  have hw (i : Fin M.dim) : Moves G I t x (fun s => W s i) := by
    let : NormedAddCommGroup (Tangent M x) := inferInstanceAs (NormedAddCommGroup (Model M))
    let : NormedSpace ℝ (Tangent M x) := inferInstanceAs (NormedSpace ℝ (Model M))
    unfold Moves
    simp only [atT]
    simpa only [one_smul,W] using! ((((hasDerivAt_id' t).sub_const t).smul_const
      (frameRate (G t) x (basis x i))).const_add (basis x i)).hasDerivWithinAt (s := I)
  let A := fun s => matAt ((G s).g x) (W s)
  have ha : HasDerivWithinAt A 0 I t := MetricVariation.matrixRate fun i j =>
    frame_isometric G I flow t ht x _ _ (hw i) (hw j)
  have eq : A t = gram (G t) x (basis x) := by unfold A; rw [atT]; rfl
  have unit : IsUnit (A t).det := by
    rw [eq]
    exact isUnit_iff_ne_zero.mpr (gramPositive (G t) x (basis x)).det_pos.ne'
  have inv (i j : Fin M.dim) : HasDerivWithinAt (fun s => (A s)⁻¹ i j) 0 I t := by
    simpa using MetricVariation.invRate ha unit i j
  have hh := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
      (inv i j).mul (h _ _ (hw i) (hw j))
  simp only [zero_mul, zero_add,atT,eq,Pi.mul_apply] at hh
  have evt : ∀ᶠ s in 𝓝[I] t, (A s).det ≠ 0 :=
    (MetricVariation.detRate ha unit).continuousWithinAt.eventually (eventually_ne_nhds unit.ne_zero)
  refine hh.congr_of_eventuallyEq ?_ (trace_matAt (G t) x (F t) (W t) unit.ne_zero)
  filter_upwards [evt] with s hs
  exact trace_matAt (G s) x (F s) (W s) hs

def MovingDerivative (G : ℝ → RiemannianMetric M) (I : Set ℝ) (t : ℝ) (x : M)
    (T : ℝ → MT x k) (D : MT x k) :=
  ∀ V : ℝ → Slots x k, (∀ i, Moves G I t x (fun s => V s i)) →
    HasDerivWithinAt (fun s => T s (V s)) (D (V t)) I t

lemma slice_moving {T : ℝ → MT x (k+1)} {D : MT x (k+1)}
    (h : MovingDerivative G I t x T D) {A : ℝ → Vec x} (ha : Moves G I t x A) :
    MovingDerivative G I t x (fun s => (T s).curryLeft (A s)) (D.curryLeft (A t)) := by
  intro V hv
  apply h (fun s => Fin.cons (A s) (V s))
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]; exact ha
  · simp only [Fin.cons_succ]; exact hv _

def innerBi (S R : MT x (k+1)) : Bi x :=
  (innerJet g x k).compl₁₂ S.curryLeft R.curryLeft

theorem inner_motion (flow : IsFlow G I) (ht : t ∈ I) (k : ℕ)
    (S R : ℝ → MT x k) (A B : MT x k)
    (hs : MovingDerivative G I t x S A) (hr : MovingDerivative G I t x R B) :
    HasDerivWithinAt (fun s => innerJet (G s) x k (S s) (R s))
      (innerJet (G t) x k A (R t) + innerJet (G t) x k (S t) B) I t := by
  induction k with
  | zero =>
    have e (g : RiemannianMetric M) (F H : MT x 0) :
        innerJet g x 0 F H = F Fin.elim0 * H Fin.elim0 := by
      change contraction g x 0 _ _ = _
      rw [contraction]
    simp_rw [e]
    exact (hs (fun _ => Fin.elim0) (fun i => i.elim0)).mul
      (hr (fun _ => Fin.elim0) (fun i => i.elim0))
  | succ k ih =>
    have h := trace_motion flow ht (fun s => innerBi (G s) (S s) (R s))
      (innerBi (G t) A (R t) + innerBi (G t) (S t) B)
      (fun X Y hx hy => ih _ _ _ _ (slice_moving hs hx) (slice_moving hr hy))
    simp_rw [inner_rec,← trace_add]
    exact h

def Evolving (G : ℝ → RiemannianMetric M) (I : Set ℝ) {m : ℕ} (Q : List (Term m)) :=
  ∀ t ∈ I, ∀ x : M, MovingDerivative G I t x (fun s => (jets (G s) m).val x)
    (heatTensor (G t) x m + quadratic (G t) x Q)

lemma base_evolving (cv : Convex ℝ I) (flow : IsFlow G I) : Evolving G I baseTerms := by
  intro t ht x V hV
  simp only [jets_apply,add_apply,heatTensor_apply,quadratic_apply]
  exact evolution_zero G I cv flow t ht x V hV

lemma norm_time (flow : IsFlow G I) {m : ℕ} {Q : List (Term m)}
    (ev : Evolving G I Q) (ht : t ∈ I) (x : M) :
    HasDerivWithinAt (fun s => y G m s x)
      (2 * innerJet (G t) x (4+m) ((jets (G t) m).val x)
        (heatTensor (G t) x m + quadratic (G t) x Q)) I t := by
  have h := inner_motion flow ht _ _ _ _ _ (ev t ht x) (ev t ht x)
  rw [inner_symm] at h
  unfold y z
  simp_rw [norm_inner,two_mul]
  exact h

theorem norm_inequality (flow : IsFlow G I) {m : ℕ} {Q : List (Term m)}
    (ev : Evolving G I Q) (ht : t ∈ I) (x : M) :
    ∃ d, HasDerivWithinAt (fun s => y G m s x) d I t ∧
      d - laplacian (G t) (y G m t) x ≤
        reaction (reactionConstant M.dim Q) m (fun i => z G i t x) - 2 * y G (m+1) t x := by
  refine ⟨_,norm_time flow ev ht x,?_⟩
  have h : 2 * innerJet (G t) x (4+m) ((jets (G t) m).val x) (quadratic (G t) x Q) ≤
      reaction (reactionConstant M.dim Q) m (fun i => jetNorm (G t) i x) := by
    change 2 * contraction (G t) x _ _ _ ≤ _
    rw [show ⇑((jets (G t) m).val x) = jet (G t) m x from funext (jets_apply (G t) m x)]
    exact quadratic_energy (G t) x Q
  unfold y z
  rw [norm_laplacian,map_add]
  linarith only [h]


open Support.SpatialTimeDerivative
open private pairingSmooth chartDet solutionSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative

abbrev Joint (I : Set ℝ) (U : Set M) (f : ℝ × M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ f (I ×ˢ U)

variable {Y Z W : TangentField M}

lemma joint_apply {L : ℝ → OneForm M} (cv : Convex ℝ I) (sm : SmoothMetrics G I)
    (a : M) (ho : IsOpen U) (sub : U ⊆ (extChartAt M.model a).source)
    (hx : VectorFieldOn M U X) (hy : VectorFieldOn M U Y)
    (hl : ∀ i, Joint I U (fun p => L p.1 p.2 (coordField a i p.2))) :
    Joint I U (fun p => L p.1 p.2 (nabla (G p.1) X Y p.2)) := by
  have h (i : Fin M.dim) : Joint I U (fun p =>
      coframe a i p.2 (nabla (G p.1) X Y p.2) * L p.1 p.2 (coordField a i p.2)) :=
    ((ConnectionTimeDerivative.connectionSmooth cv sm ho hx hy a i).mono
      (fun p hp => ⟨hp.1,hp.2,sub hp.2⟩)).mul (hl i)
  have hs : Joint I U (fun p => ∑ i,
      coframe a i p.2 (nabla (G p.1) X Y p.2) * L p.1 p.2 (coordField a i p.2)) :=
    fun p hp => ContMDiffWithinAt.sum fun i _ => h i p hp
  apply hs.congr
  intro p hp
  conv_lhs => rw [← coframe_span (sub hp.2) (nabla (G p.1) X Y p.2)]
  simp only [map_sum,map_smul,smul_eq_mul]

lemma joint_nested (cv : Convex ℝ I) (sm : SmoothMetrics G I)
    (a : M) (ho : IsOpen U) (sub : U ⊆ (extChartAt M.model a).source)
    (hx : VectorFieldOn M U X) (hy : VectorFieldOn M U Y)
    (hz : VectorFieldOn M U Z) (hw : VectorFieldOn M U W) :
    Joint I U (fun p => (G p.1).g p.2 (W p.2) (nabla (G p.1) X (nabla (G p.1) Y Z) p.2)) := by
  have h₁ := spatialSmooth (F := fun t y => (G t).g y (W y) (nabla (G t) Y Z y))
    ho cv (pairingSmooth cv sm ho hy hz hw) hx
  have h₂ := joint_apply (L := fun t y => (G t).g y (nabla (G t) Y Z y))
    cv sm a ho sub hx hw (fun i =>
      (pairingSmooth cv sm ho hy hz ((extend_smooth a (basis a i)).mono sub)).congr
        fun p _ => (G p.1).symm p.2 _ _)
  apply (h₁.sub h₂).congr
  intro p hp
  have e := compatible M (G p.1) U ho X W _ hx hw (nabla_smooth (G p.1) ho hy hz) p.2 hp.2
  rw [(G p.1).symm p.2 (nabla (G p.1) X W p.2)] at e
  exact (eq_sub_of_add_eq' e.symm)

lemma joint_rm (cv : Convex ℝ I) (sm : SmoothMetrics G I)
    (a : M) (ho : IsOpen U) (sub : U ⊆ (extChartAt M.model a).source)
    (hx : VectorFieldOn M U X) (hy : VectorFieldOn M U Y)
    (hz : VectorFieldOn M U Z) (hw : VectorFieldOn M U W) :
    Joint I U (fun p => rm (G p.1) p.2 (X p.2) (Y p.2) (Z p.2) (W p.2)) := by
  apply (((joint_nested cv sm a ho sub hx hy hz hw).sub
    (joint_nested cv sm a ho sub hy hx hz hw)).sub
    (pairingSmooth cv sm ho (bracket_smooth ho hx hy) hz hw)).congr
  intro p hp
  rw [← representsCurvature M (G p.1) U ho _ _ _ hx hy hz p.2 hp.2 (W p.2),
    (G p.1).symm,curvature,map_sub,map_sub]

lemma joint_jet (cv : Convex ℝ I) (sm : SmoothMetrics G I)
    (a : M) (ho : IsOpen U) (sub : U ⊆ (extChartAt M.model a).source)
    (m : ℕ) (V : Tests M (4+m)) (hv : ∀ i, VectorFieldOn M U (V i)) :
    Joint I U (fun p => jet (G p.1) m p.2 (fun i => V i p.2)) := by
  induction m with
  | zero =>
    apply (joint_rm cv sm a ho sub (hv 0) (hv 1) (hv 2) (hv 3)).congr
    intro p _
    rw [jet]
  | succ m ih =>
    let A : Tests M (4+m) := fun i => V i.succ
    have ha (i) : VectorFieldOn M U (A i) := hv _
    have h₁ := spatialSmooth (F := fun t y => jet (G t) m y (fun i => A i y))
      ho cv (ih A ha) (hv 0)
    have h₂ (i : Fin (4+m)) : Joint I U (fun p =>
        jet (G p.1) m p.2 (update (fun j => A j p.2) i (nabla (G p.1) (V 0) (A i) p.2))) := by
      let L : ℝ → OneForm M := fun t => partialForm (jets (G t) m).val A i
      have he (t : ℝ) (y : M) (v : Vec y) :
          L t y v = jet (G t) m y (update (fun j => A j y) i v) :=
        jets_apply (G t) m y _
      simp_rw [← he]
      apply joint_apply cv sm a ho sub (hv 0) (ha i)
      intro l
      have hB (j) : VectorFieldOn M U (update A i (coordField a l) j) := by
        by_cases e : j = i
        · subst j; rw [update_self]; exact (extend_smooth a (basis a l)).mono sub
        · rw [update_of_ne e]; exact ha j
      apply (ih _ hB).congr
      intro p _
      rw [← jets_apply]
      exact (eval_update (jets (G p.1) m).val A i (coordField a l) p.2).symm
    have hs : Joint I U (fun p => ∑ i, jet (G p.1) m p.2
        (update (fun j => A j p.2) i (nabla (G p.1) (V 0) (A i) p.2))) :=
      fun p hp => ContMDiffWithinAt.sum fun i _ => h₂ i p hp
    apply (h₁.sub hs).congr
    intro p hp
    refine Eq.trans (congrArg (jet (G p.1) (m+1) p.2) (Fin.cons_self_tail (fun i : Fin ((4+m)+1) => V i p.2)).symm) ?_
    exact jet_eval (G p.1) m ho hp.2 A ha (V 0)


def JointTensor (I : Set ℝ) (U : Set M) (S : ℝ → CT M k) : Prop :=
  ∀ V : Tests M k, (∀ i, VectorFieldOn M U (V i)) →
    Joint I U (fun p => tensorEval (S p.1) V p.2)

lemma JointTensor.slice {S : ℝ → CT M (k+1)} (hs : JointTensor I U S)
    (hy : VectorFieldOn M U Y) : JointTensor I U (fun s => sliceT (S s) Y) := by
  intro V hv
  have hV (i : Fin (k+1)) : VectorFieldOn M U ((Fin.cons Y V : Tests M (k+1)) i) := by
    cases i using Fin.cases
    · simpa using hy
    · simpa using hv _
  apply (hs _ hV).congr
  intro p _
  rw [tensorEval,tensorEval,cons_fields]
  rfl

lemma joint_inner (sm : SmoothMetrics G I)
    (a : M) (ho : IsOpen U) (sub : U ⊆ (extChartAt M.model a).source)
    (k : ℕ) (S R : ℝ → CT M k) (hs : JointTensor I U S) (hr : JointTensor I U R) :
    Joint I U (fun p => innerJet (G p.1) p.2 k (S p.1 p.2) (R p.1 p.2)) := by
  induction k with
  | zero =>
    let V : Tests M 0 := Fin.elim0
    have hv (i : Fin 0) : VectorFieldOn M U (V i) := i.elim0
    apply ((hs V hv).mul (hr V hv)).congr
    intro p _
    change contraction (G p.1) p.2 0 _ _ = tensorEval (S p.1) V p.2 * tensorEval (R p.1) V p.2
    have e : (fun i => V i p.2) = (Fin.elim0 : Slots p.2 0) := funext fun i => i.elim0
    simp only [contraction,tensorEval,e]
  | succ k ih =>
    let C := fun (i : Fin M.dim) => coordField a i
    have hc (i) : VectorFieldOn M U (C i) := (extend_smooth a (basis a i)).mono sub
    let A := fun p : ℝ × M => matAt ((G p.1).g p.2) (fun i => C i p.2)
    have hd (p : ℝ × M) (hp : p ∈ I ×ˢ U) : (A p).det ≠ 0 :=
      chartDet (G p.1) a p.2 (sub hp.2)
    have inv (i j : Fin M.dim) : Joint I U (fun p => (A p)⁻¹ i j) := by
      refine solutionSmooth A (fun _ l => (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) l j)
        (fun p l => (A p)⁻¹ l j) (fun r s => sm U ho _ _ (hc r) (hc s))
        (fun _ => contMDiffOn_const) hd ?_ i
      intro p hp
      funext l
      exact congrArg (fun B : Matrix (Fin M.dim) (Fin M.dim) ℝ => B l j)
        (Matrix.mul_nonsing_inv (A p) (isUnit_iff_ne_zero.mpr (hd p hp)))
    have h (i j : Fin M.dim) :=
      (inv i j).mul (ih _ _ (hs.slice (hc i)) (hr.slice (hc j)))
    have hsum : Joint I U (fun p => ∑ i, ∑ j, (A p)⁻¹ i j *
        innerJet (G p.1) p.2 k (sliceT (S p.1) (C i) p.2) (sliceT (R p.1) (C j) p.2)) :=
      fun p hp => ContMDiffWithinAt.sum fun i _ => ContMDiffWithinAt.sum fun j _ => h i j p hp
    apply hsum.congr
    intro q hq
    rw [inner_rec]
    exact trace_matAt (G q.1) q.2 (innerBi (G q.1) (S q.1 q.2) (R q.1 q.2))
      (fun i => C i q.2) (hd q hq)

theorem norm_continuous (cv : Convex ℝ I) (sm : SmoothMetrics G I) (m : ℕ) :
    ContinuousOn (Function.uncurry (y G m)) (I ×ˢ univ) := by
  intro p hp
  let U := (extChartAt M.model p.2).source
  have ho : IsOpen U := isOpen_extChartAt_source _
  have hx : p.2 ∈ U := mem_extChartAt_source _
  have h : JointTensor I U (fun s => (jets (G s) m).val) := by
    intro V hv
    apply (joint_jet cv sm p.2 ho Subset.rfl m V hv).congr
    intro q _
    exact jets_apply (G q.1) m q.2 _
  have hc : ContinuousOn (Function.uncurry (y G m)) (I ×ˢ U) :=
    (joint_inner sm p.2 ho Subset.rfl _ _ _ h h).continuousOn.congr
      (fun q _ => norm_inner (G q.1) m q.2)
  apply (hc p ⟨hp.1,hx⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt (x := p) (ho.mem_nhds hx))] with q hq hq'
  exact ⟨hq.1,hq'⟩


def EvolvesIn (n : ℕ) {m : ℕ} (Q : List (Term m)) : Prop :=
  ∀ {M : Manifold}, M.dim = n → Closed M →
    ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ), Convex ℝ I → IsFlow g I → Evolving g I Q

theorem energy_of_terms (n m : ℕ) {Q : List (Term m)} (ev : EvolvesIn n Q) :
    EnergyAt n m (reactionConstant n Q) := by
  refine ⟨reactionConstant_nn n Q,?_⟩
  intro M dim closed g I cv flow
  refine ⟨norm_continuous cv flow.1 m,?_⟩
  intro a ha t ht lt
  refine ⟨norm_smooth (g t) m,?_⟩
  intro x
  obtain ⟨d,hd,ineq⟩ := norm_inequality flow (ev dim closed g I cv flow) ht x
  rw [dim] at ineq
  refine ⟨d,hd.mono_of_mem_nhdsWithin ?_,ineq⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds lt)] with s hs hs'
  exact cv.ordConnected.out ha ht ⟨le_of_lt hs',le_of_lt hs⟩

theorem maximum : maximumSpec := by
  apply maximum_of_zero
  intro n
  refine ⟨_,energy_of_terms n 0 (Q := baseTerms) ?_⟩
  intro M _ _ g I cv flow
  exact base_evolving cv flow

theorem all_energy (h : ∀ n m, ∃ Q : List (Term m), EvolvesIn n Q) (n : ℕ) :
    ∃ C, EnergyEstimate n C := by
  choose Q hQ using h n
  refine ⟨fun m => reactionConstant n (Q m),fun m => reactionConstant_nn n _,?_⟩
  intro M dim closed g I cv flow m
  exact (energy_of_terms n m (hQ m)).2 dim closed g I cv flow

theorem evolution_of_terms (h : ∀ n m, ∃ Q : List (Term m), EvolvesIn n Q) : evolutionSpec := by
  intro n m
  obtain ⟨Q,hQ⟩ := h n m
  refine ⟨Q,?_⟩
  intro M dim closed g I cv flow t ht x v dv
  have e := hQ dim closed g I cv flow t ht x v dv
  simp only [jets_apply,add_apply,heatTensor_apply,quadratic_apply] at e
  exact e

/- Extensions with zero first covariant derivative at the centre. -/
abbrev patchAt (x : M) := (extChartAt M.model x).source

def Normal (x : M) (Y : TangentField M) :=
  VectorFieldOn M (patchAt x) Y ∧ ∀ p : Vec x, leviCivita g Y x p = 0

lemma normal_exists (x : M) (v : Vec x) :
    ∃ Y : TangentField M, Normal g x Y ∧ Y x = v := by
  let a := extChartAt M.model x
  let f (i : Fin M.dim) (y : M) := a y i - a x i
  let L := leviLinear g (diff_extend v)
  let Z (i : Fin M.dim) := E x (L (basis x i))
  let F (i : Fin M.dim) : TangentField M := f i • Z i
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hf (i) : ScalarOn M (patchAt x) (f i) := by
    let π : Model M →L[ℝ] ℝ := ContinuousLinearMap.proj i
    intro y hy
    have e : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ a y :=
      contMDiffAt_extChartAt' (by simpa [patchAt] using hy)
    exact ((π.contMDiff.contMDiffAt.comp y e).sub (contMDiffAt_const (c := a x i))).contMDiffWithinAt
  have df (i) (p : Vec x) : d (f i) x p = (basis x).coord i p := by
    let π : Model M →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hπ : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) π (a x) :=
      π.differentiable.differentiableAt.mdifferentiableAt
    have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) a x :=
      mdifferentiableAt_extChartAt (by simp [patchAt])
    have hh : DiffScalar x (π ∘ a) := hπ.comp x he
    rw [← coframe_center]
    change d (fun y => (π ∘ a) y - (fun _ : M => a x i) y) x p = _
    rw [d_sub hh mdifferentiableAt_const]
    unfold d
    rw [mfderiv_comp_apply x hπ he, mfderiv_eq_fderiv, π.fderiv, mfderiv_const]
    simp only [zero_apply]
    erw [sub_zero]
    rfl
  have hF (i) : VectorFieldOn M (patchAt x) (F i) := (hf i).smul_section (extend_smooth x _)
  have hS (s : Finset (Fin M.dim)) : VectorFieldOn M (patchAt x) (fun y => ∑ i ∈ s, F i y) :=
    ContMDiffOn.sum_section fun i _ => hF i
  let S : TangentField M := fun y => ∑ i, F i y
  refine ⟨E x v - S,⟨(extend_smooth x v).sub_section (hS _),?_⟩,?_⟩
  · intro p
    have sum (s : Finset (Fin M.dim)) :
        nabla g (E x p) (fun y => ∑ i ∈ s, F i y) x =
          ∑ i ∈ s, (basis x).coord i p • L (basis x i) := by
      induction s using Finset.induction_on with
      | empty =>
        have hz : VectorFieldOn M (patchAt x) (0 : TangentField M) := Bundle.contMDiffOn_zeroSection _ _
        have d₀ := diff_of_smooth ho hx hz
        have e := nabla_add_right g (diff_extend p) d₀ d₀
        rw [zero_add] at e
        simpa only [Finset.sum_empty] using! (add_left_cancel (e.symm.trans (add_zero _).symm))
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        erw [nabla_add_right g (diff_extend p) (diff_of_smooth ho hx (hF i))
          (diff_of_smooth ho hx (hS s)),ih]
        unfold F
        rw [nabla_leibniz g (diff_scalar_on ho hx (hf i)) (diff_extend p) (diff_extend _)]
        simp only [act,extend_self,df,show f i x = 0 by simp [f],zero_smul,add_zero]
    have e := sum Finset.univ
    rw [show ∑ i, (basis x).coord i p • L (basis x i) = L p by
      simp only [← map_smul,← map_sum,Module.Basis.coord_apply,Module.Basis.sum_repr]] at e
    have h := nabla_sub_right g (diff_extend p) (diff_extend v) (diff_of_smooth ho hx (hS .univ))
    rw [e] at h
    simp only [nabla,extend_self] at h
    exact h.trans (sub_self _)
  · simp [S,F,f,extend_self]

def N (x : M) (v : Vec x) : TangentField M := (normal_exists g x v).choose
lemma N_normal (x : M) (v : Vec x) : Normal g x (N g x v) :=
  (normal_exists g x v).choose_spec.1
@[simp] lemma N_at (x : M) (v : Vec x) : N g x v x = v :=
  (normal_exists g x v).choose_spec.2

lemma normal_deriv (m : ℕ) (p : Vec x) (V : Tests M (4+m))
    (hv : ∀ i, Normal g x (V i)) :
    d (fun y => jet g m y (fun i => V i y)) x p =
      jet g (m+1) x (Fin.cons p (fun i => V i x)) := by
  have h := jet_eval g m (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    V (fun i => (hv i).1) (E x p)
  have he (i : Fin (4+m)) : jet g m x (update (fun j => V j x) i (nabla g (E x p) (V i) x)) = 0 := by
    rw [nabla, (hv i).2,← jets_apply]
    exact MultilinearMap.map_update_zero ..
  simpa only [extend_self,he,Finset.sum_const_zero,sub_zero] using h.symm

def twoTensor (B : BilinearField M) : CT M 2 :=
  fun y => linearize (fun v => B y (v 0) (v 1)) (by
    intro v i
    fin_cases i
    · exact ⟨(B y).flip (v 1),fun _ => rfl⟩
    · exact ⟨B y (v 0),fun _ => rfl⟩)

lemma bilinear_normal (B : BilinearField M) (hb : bilinearOn (patchAt x) B)
    (p : Vec x) (A C : TangentField M) (ha : Normal g x A) (hc : Normal g x C) :
    bilinearD g B x p (A x) (C x) = d (fun y => B y (A y) (C y)) x p := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have ht : tensorOn (patchAt x) (twoTensor B) := fun U hu sub V hv =>
    hb U hu sub _ _ (hv 0) (hv 1)
  have hv (i : Fin 2) : VectorFieldOn M (patchAt x) (![A,C] i) := by
    fin_cases i
    · exact ha.1
    · exact hc.1
  have he := testD_ext g ho hx ht (extend_smooth x p)
    (fun i => extend_smooth x ((![A,C] i) x)) hv (fun i => extend_self x _)
  have e (V : Tests M 2) :
      testD g (twoTensor B) (E x p) V x =
      d (fun y => B y (V 0 y) (V 1 y)) x p -
      (B x (leviCivita g (V 0) x p) (V 1 x) + B x (V 0 x) (leviCivita g (V 1) x p)) := by
    simp only [testD,slotD,Fin.sum_univ_two,eval_update,nabla,extend_self]
    rfl
  rw [e,e] at he
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,extend_self,ha.2,hc.2,map_zero,
    LinearMap.zero_apply,add_zero,sub_zero,← sub_sub] at he
  exact he


lemma trace_normal (B : BilinearField M) (hb : bilinearOn (patchAt x) B) (p : Vec x) :
    d (TensorCalculus.contraction g B) x p =
      traceMetric g x (fun a b => d (fun y => B y (N g x a y) (N g x b y)) x p) := by
  rw [contraction_derivative g B (isOpen_extChartAt_source x) (mem_extChartAt_source x) hb]
  apply congrArg (traceMetric g x)
  funext a b
  simpa only [N_at] using bilinear_normal g B hb p _ _ (N_normal g x a) (N_normal g x b)

def asBi (F : MT x 2) : Bi x :=
  bilinearize (fun a b => F ![a,b])
    (fun b => ⟨F.toLinearMap ![0,b] 0,fun _ => by
      rw [MultilinearMap.toLinearMap_apply];apply congrArg F;funext i;fin_cases i <;> rfl⟩)
    (fun a => ⟨F.toLinearMap ![a,0] 1,fun _ => by
      rw [MultilinearMap.toLinearMap_apply];apply congrArg F;funext i;fin_cases i <;> rfl⟩)

lemma asBi_smooth {T : CT M 2} (ht : tensorOn U T) :
    bilinearOn U (fun y => asBi (T y)) := by
  intro B hb sub X Y hx hy
  have hv (i : Fin 2) : VectorFieldOn M B (![X,Y] i) := by
    fin_cases i
    · exact hx
    · exact hy
  apply (ht B hb sub _ hv).congr
  intro y _
  change T y ![X y,Y y] = T y (fun i => ![X,Y] i y)
  apply congrArg (T y)
  funext i
  fin_cases i <;> rfl

def traceTwoLin (x : M) : MT x 2 →ₗ[ℝ] ℝ where
  toFun F := traceMetric g x (fun a b => F ![a,b])
  map_add' F H := by simp only [add_apply,trace_add]
  map_smul' c F := by
    simp only [smul_apply,smul_eq_mul,MetricVariation.trace_scale,RingHom.id_apply]

def tracePair (S : CT M 4) : BilinearField M :=
  fun y => LinearMap.mk₂ ℝ
    (fun a b => traceTwoLin g y (((S y).curryLeft a).curryLeft b))
    (by intros; rw [← map_add (traceTwoLin g y),map_add]; rfl)
    (by intros; rw [← map_smul (traceTwoLin g y),map_smul]; rfl)
    (by intros; simp only [map_add]) (by intros; simp only [map_smul])

lemma tracePair_smooth {S : CT M 4} (ht : tensorOn U S) :
    bilinearOn U (tracePair g S) := by
  intro B hb sub X Y hx hy
  have ht' : tensorOn B S := fun V hV hs => ht V hV (hs.trans sub)
  have he := asBi_smooth (slice_smooth_on (slice_smooth_on ht' hx) hy)
  exact contraction_smooth g _ hb he

lemma tracePair_d {S : CT M 4} (ht : tensorOn (patchAt x) S) (p : Vec x) :
    d (fun y => traceFourLin g y (S y)) x p =
      traceMetric g x (fun a b => traceMetric g x (fun r s =>
        d (fun y => S y ![N g x a y,N g x b y,N g x r y,N g x s y]) x p)) := by
  change d (TensorCalculus.contraction g (tracePair g S)) x p = _
  rw [trace_normal g _ (tracePair_smooth g ht)]
  apply congrArg (traceMetric g x)
  funext a b
  exact trace_normal g _
    (asBi_smooth (slice_smooth_on (slice_smooth_on ht (N_normal g x a).1)
      (N_normal g x b).1)) p

def contractedProduct {m : ℕ} (q : Term m) (V : Tests M (4+m)) : CT M 4 :=
  fun y => (q.product g y).currySum (fun i => V i y)

lemma contracted_smooth {m : ℕ} (q : Term m) {V : Tests M (4+m)}
    (hv : ∀ i, VectorFieldOn M U (V i)) : tensorOn U (contractedProduct g q V) := by
  intro B hb sub Z hz
  let A := Sum.elim V Z ∘ q.perm
  have h (l) : VectorFieldOn M B (A l) := by
    unfold A
    simp only [Function.comp_apply]
    cases q.perm l with
    | inl i => exact (hv i).mono sub
    | inr j => exact hz j
  apply ((jet_smooth g q.a hb _ (fun i => h (.inl i))).mul
    (jet_smooth g q.b hb _ (fun i => h (.inr i)))).congr
  intro y _
  have e (l) : Sum.elim (fun i => V i y) (fun i => Z i y) (q.perm l) = A l y := by
    unfold A
    simp only [Function.comp_apply]
    cases q.perm l <;> rfl
  unfold tensorEval contractedProduct
  rw [product_eval]
  simp only [e]
  rfl


open RicciWiring (raiseLeft skip_arg)


variable {m : ℕ}

def Term.leftD (q : Term m) : Term (m+1) :=
  ⟨q.a+1,q.b,by have := q.order; omega,q.coeff,raiseLeft q.perm⟩

def Term.rightD (q : Term m) : Term (m+1) :=
  ⟨q.b+1,q.a,by have := q.order; omega,q.coeff,raiseLeft ((Equiv.sumComm ..).trans q.perm)⟩

lemma lift_product {a b m : ℕ} (ord : a+b=m+1) (c : ℝ)
    (e : (Fin (4+a) ⊕ Fin (4+b)) ≃ (Fin (4+m.succ) ⊕ Fin 4)) (x : M)
    (v : Slots x (4+m.succ)) (w : Slots x 4) :
    ((Term.mk a b ord c e).product g x).currySum v w =
      jet g a x (fun i => Sum.elim v w (e (.inl i))) *
      jet g b x (fun i => Sum.elim v w (e (.inr i))) :=
  product_eval g _ _ _

lemma raised_eval {a b : ℕ} (ord : a+1+b=m+1) (c : ℝ)
    (e : (Fin (4+a) ⊕ Fin (4+b)) ≃ (Fin (4+m) ⊕ Fin 4)) (p : Vec x)
    (v : Slots x (4+m)) (w : Slots x 4) :
    ((Term.mk (a+1) b ord c (raiseLeft e)).product g x).currySum (Fin.cons p v) w =
      jet g (a+1) x (Fin.cons p (fun i => Sum.elim v w (e (.inl i)))) *
      jet g b x (fun i => Sum.elim v w (e (.inr i))) := by
  rw [lift_product]
  apply congrArg₂ (· * ·)
  · apply congrArg (jet g (a+1) x)
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact skip_arg p v w (e (.inl j))
  · apply congrArg (jet g b x)
    funext i
    exact skip_arg p v w (e (.inr i))

lemma product_d (q : Term m) (p : Vec x) {V : Tests M (4+m)}
    (hv : ∀ i, Normal g x (V i)) {Z : Tests M 4} (hz : ∀ i, Normal g x (Z i)) :
    d (fun y => contractedProduct g q V y (fun i => Z i y)) x p =
      (q.leftD.product g x).currySum (Fin.cons p (fun i => V i x)) (fun i => Z i x) +
      (q.rightD.product g x).currySum (Fin.cons p (fun i => V i x)) (fun i => Z i x) := by
  let A := Sum.elim V Z ∘ q.perm
  have h (l) : Normal g x (A l) := by
    unfold A
    simp only [Function.comp_apply]
    cases q.perm l with
    | inl i => exact hv i
    | inr j => exact hz j
  have e (y : M) (l) : Sum.elim (fun i => V i y) (fun i => Z i y) (q.perm l) = A l y := by
    unfold A
    simp only [Function.comp_apply]
    cases q.perm l <;> rfl
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hA := diff_scalar_on ho hx (jet_smooth g q.a ho _ (fun i => (h (.inl i)).1))
  have hB := diff_scalar_on ho hx (jet_smooth g q.b ho _ (fun i => (h (.inr i)).1))
  unfold contractedProduct Term.leftD Term.rightD
  rw [raised_eval,raised_eval]
  simp only [product_eval,Equiv.trans_apply,Equiv.sumComm_apply,Sum.swap_inl,Sum.swap_inr,e]
  rw [d_mul hA hB,normal_deriv g q.a p _ (fun i => h (.inl i)),
    normal_deriv g q.b p _ (fun i => h (.inr i))]
  rw [add_comm,mul_comm,mul_comm (jet g q.a x _)]
  apply congrArg₂ (· + ·) <;> apply congrArg₂ (· * ·)
  · exact congrArg (jet g (q.a+1) x) (congrArg (fun r : Slots x (4+q.a) => (Fin.cons p r : Slots x (4+q.a+1))) (funext fun i => (e x (.inl i)).symm))
  · exact congrArg (jet g q.b x) (funext fun i => (e x (.inr i)).symm)
  · exact congrArg (jet g (q.b+1) x) (congrArg (fun r : Slots x (4+q.b) => (Fin.cons p r : Slots x (4+q.b+1))) (funext fun i => (e x (.inr i)).symm))
  · exact congrArg (jet g q.a x) (funext fun i => (e x (.inl i)).symm)

lemma term_smooth (q : Term m) {V : Tests M (4+m)} (hv : ∀ i, VectorFieldOn M U (V i))
    (ho : IsOpen U) :
    ScalarOn M U (fun y => q.eval g y (fun i => V i y)) := by
  apply ((contMDiffOn_const (c := q.coeff)).mul
    (contraction_smooth g _ ho (tracePair_smooth g (contracted_smooth g q hv)))).congr
  intro y _
  exact term_eval g q _

lemma term_deriv (q : Term m) (p : Vec x) {V : Tests M (4+m)}
    (hv : ∀ i, Normal g x (V i)) :
    d (fun y => q.eval g y (fun i => V i y)) x p =
      q.leftD.eval g x (Fin.cons p (fun i => V i x)) +
      q.rightD.eval g x (Fin.cons p (fun i => V i x)) := by
  have h (y : M) : q.eval g y (fun i => V i y) =
      q.coeff * traceFourLin g y (contractedProduct g q V y) := term_eval g q _
  simp_rw [h]
  rw [MetricVariation.d_scale, tracePair_d g (contracted_smooth g q (fun i => (hv i).1))]
  have he (a b r s : Vec x) : d (fun y => contractedProduct g q V y
        ![N g x a y,N g x b y,N g x r y,N g x s y]) x p =
      (q.leftD.product g x).currySum (Fin.cons p (fun i => V i x)) ![a,b,r,s] +
      (q.rightD.product g x).currySum (Fin.cons p (fun i => V i x)) ![a,b,r,s] := by
    let W : Tests M 4 := fun i => N g x (![a,b,r,s] i)
    have e (y : M) : (fun i => W i y) = ![N g x a y,N g x b y,N g x r y,N g x s y] := by
      funext i; fin_cases i <;> rfl
    have hh := product_d g q p hv (Z := W) (fun i => N_normal g x _)
    simp only [e,N_at] at hh
    exact hh
  simp_rw [he, trace_add]
  rw [mul_add,term_eval,term_eval]
  rfl

def deriveTerms (Q : List (Term m)) := Q.flatMap (fun q => [q.leftD,q.rightD])

def starEval (Q : List (Term m)) (x : M) (v : Slots x (4+m)) :=
  (Q.map fun q => q.eval g x v).sum

lemma star_deriv (Q : List (Term m)) (p : Vec x) {V : Tests M (4+m)}
    (hv : ∀ i, Normal g x (V i)) :
    DiffScalar x (fun y => starEval g Q y (fun i => V i y)) ∧
    d (fun y => starEval g Q y (fun i => V i y)) x p =
      starEval g (deriveTerms Q) x (Fin.cons p (fun i => V i x)) := by
  induction Q with
  | nil =>
    simp only [starEval,deriveTerms,List.flatMap_nil,List.map_nil,List.sum_nil]
    exact ⟨mdifferentiableAt_const,by simp [d]; rfl⟩
  | cons q Q ih =>
    have h := diff_scalar_on (isOpen_extChartAt_source x) (mem_extChartAt_source x)
      (term_smooth g q (fun i => (hv i).1) (isOpen_extChartAt_source x))
    unfold starEval deriveTerms at *
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.cons_append,List.nil_append]
    refine ⟨h.add ih.1,?_⟩
    rw [d_add h ih.1,term_deriv g q p hv,ih.2,add_assoc]

lemma jet_two (m : ℕ) (x : M) (v : Slots x (4+m)) :
    ∃ B : Bi x, ∀ a b, jet g (m+2) x (Fin.cons a (Fin.cons b v)) = B a b := by
  let F := (jets g (m+2)).val x
  let L : MT x (4+m) →ₗ[ℝ] ℝ := ⟨⟨fun T => T v,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let B : Bi x := LinearMap.mk₂ ℝ (fun a b => L ((F.curryLeft a).curryLeft b))
    (by intros; rw [← map_add L,map_add];rfl)
    (by intros; rw [← map_smul L,map_smul];rfl)
    (by intros;rw [map_add,map_add]) (by intros;rw [map_smul,map_smul])
  exact ⟨B,fun _ _ => (jets_apply g (m+2) x _).symm⟩

lemma twoConsFields {V : Tests M (4+m)} (A B : TangentField M) (y : M) :
    (fun i : Fin (4+(m+2)) => (Fin.cons A (Fin.cons B V) : Tests M (4+(m+2))) i y) =
      Fin.cons (A y) (Fin.cons (B y) (fun j => V j y)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

lemma heat_deriv (p : Vec x) {V : Tests M (4+m)} (hv : ∀ i, Normal g x (V i)) :
    DiffScalar x (fun y => heatTrace g m y (fun i => V i y)) ∧
    d (fun y => heatTrace g m y (fun i => V i y)) x p =
      traceMetric g x (fun a b => jet g (m+3) x (Fin.cons p (Fin.cons a
        (Fin.cons b (fun i => V i x))))) := by
  choose B h using fun y => jet_two g m y (fun i => V i y)
  have e (y : M) : heatTrace g m y (fun i => V i y) = TensorCalculus.contraction g B y := by
    simp only [heatTrace,TensorCalculus.contraction,h]
  have hb : bilinearOn (patchAt x) B := by
    intro U ho sub Y Z hy hz
    let W : Tests M (4+(m+2)) := Fin.cons Y (Fin.cons Z V)
    have hw (i : Fin (4+(m+2))) : VectorFieldOn M U (W i) := by
      cases i using Fin.cases with
      | zero => exact hy
      | succ j =>
        cases j using Fin.cases with
        | zero => exact hz
        | succ l => exact (hv l).1.mono sub
    apply (jet_smooth g _ ho W hw).congr
    intro y _
    unfold W
    rw [twoConsFields,h]
  simp_rw [e]
  refine ⟨diff_scalar_on (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (contraction_smooth g B (isOpen_extChartAt_source x) hb),?_⟩
  rw [trace_normal g B hb]
  apply congrArg (traceMetric g x)
  funext a b
  let W : Tests M (4+(m+2)) := Fin.cons (N g x a) (Fin.cons (N g x b) V)
  have hw (i : Fin (4+(m+2))) : Normal g x (W i) := by
    cases i using Fin.cases with
    | zero => exact N_normal ..
    | succ j =>
      cases j using Fin.cases with
      | zero => exact N_normal ..
      | succ l => exact hv l
  have hd := normal_deriv g _ p W hw
  simp only [W,twoConsFields,h] at hd
  erw [twoConsFields (V := V) (N g x a) (N g x b) x,N_at,N_at] at hd
  exact hd

lemma smooth_update {V : Tests M (4+m)} (ho : IsOpen U) (hv : ∀ i, VectorFieldOn M U (V i))
    (i : Fin (4+m)) {R : TangentField M} (hr : VectorFieldOn M U R) :
    ScalarOn M U (fun y => jet g m y (update (fun j => V j y) i (R y))) := by
  have h (j) : VectorFieldOn M U (update V i R j) := by
    by_cases e : j = i
    · subst j;rw [update_self];exact hr
    rw [update_of_ne e];exact hv j
  apply (jet_smooth g m ho _ h).congr
  intro y _
  rw [← jets_apply,← jets_apply]
  exact (eval_update (jets g m).val V i R y).symm

lemma normal_update (p : Vec x) {V : Tests M (4+m)} (hv : ∀ i, Normal g x (V i))
    (i : Fin (4+m)) {R : TangentField M} (hr : Normal g x R) :
    d (fun y => jet g m y (update (fun j => V j y) i (R y))) x p =
    jet g (m+1) x (Fin.cons p (update (fun j => V j x) i (R x))) := by
  have h (j) : Normal g x (update V i R j) := by
    by_cases e : j = i
    · subst j;rw [update_self];exact hr
    rw [update_of_ne e];exact hv j
  have e (y : M) : (fun j => update V i R j y) = update (fun j => V j y) i (R y) := by
    funext j
    by_cases hj : j = i
    · subst j;simp
    simp only [update_of_ne hj]
  have hd := normal_deriv g m p _ h
  simp only [e] at hd
  erw [e x] at hd
  exact hd

lemma rm_normal (p : Vec x) (hu : Normal g x X) (hv : Normal g x Y)
    (hw : Normal g x Z) (hs : Normal g x W) :
    d (fun y => rm g y (X y) (Y y) (Z y) (W y)) x p =
      rmD g x p (X x) (Y x) (Z x) (W x) := by
  have h (i : Fin 4) : Normal g x (![X,Y,Z,W] i) := by
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
    · exact hs
  have e := normal_deriv g 0 p _ h
  rw [jet_one] at e
  simp only [jet] at e
  exact e

def curvAction (x : M) (u b : Vec x) (v : Slots x (4+m)) (i : Fin (4+m)) :=
  traceMetric g x fun r s => rm g x u b (v i) s * jet g m x (update v i r)

def actionRate (x : M) (p u b : Vec x) (v : Slots x (4+m)) (i : Fin (4+m)) :=
  traceMetric g x fun r s =>
    rmD g x p u b (v i) s * jet g m x (update v i r) +
    rm g x u b (v i) s * jet g (m+1) x (Fin.cons p (update v i r))

lemma curvAction_d (p : Vec x) {V : Tests M (4+m)} (hv : ∀ i, Normal g x (V i))
    (hu : Normal g x X) (hb : Normal g x Y) (i : Fin (4+m)) :
    DiffScalar x (fun y => curvAction g y (X y) (Y y) (fun j => V j y) i) ∧
    d (fun y => curvAction g y (X y) (Y y) (fun j => V j y) i) x p =
      actionRate g x p (X x) (Y x) (fun j => V j x) i := by
  let B : BilinearField M := fun y =>
    ((jets g m).val y).toLinearMap (fun j => V j y) i |>.smulRight (lastSlot g y (X y) (Y y) (V i y))
  have e (y : M) (r s : Vec y) :
      B y r s = rm g y (X y) (Y y) (V i y) s * jet g m y (update (fun j => V j y) i r) := by
    rw [mul_comm,← jets_apply];rfl
  have hb' : bilinearOn (patchAt x) B := by
    intro A ho sub R S hr hs
    simp_rw [e]
    exact (slice_smooth g (hb.1.mono sub) ((hv i).1.mono sub) A ho Subset.rfl _ _
      (hu.1.mono sub) hs).mul (smooth_update g ho (fun j => (hv j).1.mono sub) i hr)
  have eq (y) : curvAction g y (X y) (Y y) (fun j => V j y) i =
      TensorCalculus.contraction g B y := by
    unfold curvAction TensorCalculus.contraction
    simp_rw [e]
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  simp_rw [eq]
  refine ⟨diff_scalar_on ho hx (contraction_smooth g B ho hb'),?_⟩
  rw [trace_normal g _ hb',actionRate]
  apply congrArg (traceMetric g x)
  funext r s
  have hf : DiffScalar x (fun y => rm g y (X y) (Y y) (V i y) (N g x s y)) :=
    diff_scalar_on ho hx (slice_smooth g hb.1 (hv i).1 _ ho Subset.rfl _ _ hu.1 (N_normal g x s).1)
  have hh := diff_scalar_on ho hx
    (smooth_update g ho (fun j => (hv j).1) i (N_normal g x r).1)
  simp_rw [e]
  rw [d_mul hf hh,rm_normal g p hu hb (hv i) (N_normal g x s),
    normal_update g p hv i (N_normal g x r),N_at,N_at]
  ring_nf; rfl

lemma normal_two (p : Vec x) {V : Tests M (4+m)} (hv : ∀ i, Normal g x (V i))
    (hu : Normal g x X) (hb : Normal g x Y) :
    let F := fun y => jet g (m+2) y (Fin.cons (X y) (Fin.cons (Y y) (fun i => V i y)))
    DiffScalar x F ∧ d F x p =
      jet g (m+3) x (Fin.cons p (Fin.cons (X x) (Fin.cons (Y x) (fun i => V i x)))) := by
  let W : Tests M (4+(m+2)) := Fin.cons X (Fin.cons Y V)
  have hw (i : Fin (4+(m+2))) : Normal g x (W i) := by
    cases i using Fin.cases with
    | zero => exact hu
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hb
      | succ l => exact hv l
  have hd := normal_deriv g _ p W hw
  have hs := diff_scalar_on (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (jet_smooth g _ (isOpen_extChartAt_source x) W (fun i => (hw i).1))
  simp only [W,twoConsFields] at hd hs
  erw [twoConsFields (V := V) X Y x] at hd
  exact ⟨hs,hd⟩

lemma comm_derivative (p u b : Vec x) (v : Slots x (4+m)) :
    jet g (m+3) x (Fin.cons p (Fin.cons u (Fin.cons b v))) -
      jet g (m+3) x (Fin.cons p (Fin.cons b (Fin.cons u v))) =
      -∑ i, actionRate g x p u b v i := by
  let V : Tests M (4+m) := fun i => N g x (v i)
  have hv (i) : Normal g x (V i) := N_normal ..
  have hu := N_normal g x u
  have hb := N_normal g x b
  obtain ⟨hf,df⟩ := normal_two g p hv hu hb
  obtain ⟨hh,dh⟩ := normal_two g p hv hb hu
  let f (y : M) := jet g (m+2) y (Fin.cons (N g x u y) (Fin.cons (N g x b y) (fun i => V i y)))
  let h (y : M) := jet g (m+2) y (Fin.cons (N g x b y) (Fin.cons (N g x u y) (fun i => V i y)))
  let R (i : Fin (4+m)) (y : M) :=
    curvAction g y (N g x u y) (N g x b y) (fun j => V j y) i
  have e : (fun y => f y - h y) = (fun y => -∑ i, R i y) := funext fun y =>
    jet_comm_trace g m y _ _ _
  have d₀ (i) : DiffScalar x (R i) := (curvAction_d g p hv hu hb i).1
  have d₁ (i) : d (R i) x p = actionRate g x p u b v i := by
    simpa only [R,V,N_at] using (curvAction_d g p hv hu hb i).2
  have de := congrArg (fun F => d F x p) e
  change d (fun y => f y - h y) x p = d (fun y => -∑ i, R i y) x p at de
  rw [d_sub (f := f) (h := h) hf hh, d_neg,d_sum _ R d₀] at de
  unfold f h at de
  rw [df,dh] at de
  simpa only [d₁,V,N_at] using de

lemma heat_comm (u : Vec x) (v : Slots x (4+m)) :
    traceMetric g x (fun a b => jet g (m+3) x (Fin.cons u (Fin.cons a (Fin.cons b v)))) =
    heatTrace g (m+1) x (Fin.cons u v) +
      traceMetric g x (fun a b =>
        -(∑ i, curvAction (m := m+1) g x u a (Fin.cons b v : Slots x (4+(m+1))) i) -
        ∑ i, actionRate g x a u b v i) := by
  unfold heatTrace
  rw [← trace_add]
  apply congrArg (traceMetric g x)
  funext a b
  have e : jet g (m+3) x (Fin.cons u (Fin.cons a (Fin.cons b v))) -
      jet g (m+3) x (Fin.cons a (Fin.cons u (Fin.cons b v))) =
        -∑ i, curvAction (m := m+1) g x u a (Fin.cons b v : Slots x (4+(m+1))) i :=
    jet_comm_trace g (m+1) x u a (Fin.cons b v)
  linarith only [e,comm_derivative g a u b v]

def Fixed (G : ℝ → RiemannianMetric M) (I : Set ℝ) (Q : List (Term m)) : Prop :=
  ∀ t ∈ I, ∀ (x : M) (v : Slots x (4+m)),
    HasDerivWithinAt (fun r => jet (G r) m x v)
      (heatTrace (G t) m x v + starEval (G t) Q x v) I t

open private Var.moving from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciTimeDerivative

lemma variable_slots {Q : List (Term m)} (fixed : Fixed G I Q) (ht : t ∈ I)
    (x : M) (s : Finset (Fin (4+m))) (V : ℝ → Slots x (4+m)) (W : Slots x (4+m))
    (dh : ∀ i ∈ s, HasDerivWithinAt (fun r => V r i) (W i) I t)
    (const : ∀ i ∉ s, ∀ r, V r i = V t i) :
    HasDerivWithinAt (fun r => jet (G r) m x (V r))
      (heatTrace (G t) m x (V t) + starEval (G t) Q x (V t) +
        ∑ i ∈ s, jet (G t) m x (update (V t) i (W i))) I t := by
  induction s using Finset.induction_on generalizing V with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    have eq (r : ℝ) : V r = V t := funext fun i => const i (by simp) r
    exact (fixed t ht x (V t)).congr_of_mem (fun r _ => by rw [eq r]) ht
  | @insert i s hi ih =>
    let L (r : ℝ) := ((jets (G r) m).val x).toLinearMap (V r) i
    let R (w : Vec x) := heatTrace (G t) m x (update (V t) i w) +
      starEval (G t) Q x (update (V t) i w) +
      ∑ j ∈ s, jet (G t) m x (update (update (V t) i w) j (W j))
    have e (r w) : L r w = jet (G r) m x (update (V r) i w) := jets_apply ..
    have h (w : Vec x) : HasDerivWithinAt (fun r => L r w) (R w) I t := by
      simp_rw [e]
      apply ih (fun r => update (V r) i w)
      · intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simp only [update_of_ne ne]
        exact dh j (Finset.mem_insert_of_mem hj)
      · intro j hj r
        by_cases ne : j = i
        · subst j; simp
        simp only [update_of_ne ne,const j (by simp [hj,ne]) r]
    have deriv := Var.moving L R h (dh i (Finset.mem_insert_self ..))
    simp only [e,update_eq_self,R] at deriv
    rw [Finset.sum_insert hi,add_comm (jet _ _ _ _),← add_assoc]
    exact deriv

def connectionAction (x : M) (p : Vec x) (v : Slots x (4+m)) (i : Fin (4+m)) :=
  jet g m x (update v i (MetricVariation.symbolRate g (velocityForm g) x p (v i)))

lemma connection_action_rate {Q : List (Term m)} (fixed : Fixed G I Q)
    (cv : Convex ℝ I) (hn : I.Nontrivial) (flow : IsFlow G I) (ht : t ∈ I)
    (p : Vec x) {V : Tests M (4+m)} (hv : ∀ i, Normal (G t) x (V i)) (i : Fin (4+m)) :
    HasDerivWithinAt (fun r => jet (G r) m x (update (fun j => V j x) i
      (leviCivita (G r) (V i) x p))) (connectionAction (G t) x p (fun j => V j x) i) I t := by
  let v := fun j => V j x
  let L := fun r => ((jets (G r) m).val x).toLinearMap v i
  let R := fun w => heatTrace (G t) m x (update v i w) + starEval (G t) Q x (update v i w)
  have e (r w) : L r w = jet (G r) m x (update v i w) := jets_apply ..
  have h (w) : HasDerivWithinAt (fun r => L r w) (R w) I t := by
    simp_rw [e]
    exact fixed t ht x _
  have h0 := h 0
  simp only [map_zero] at h0
  have hu := uniqueDiffOn_convex cv (cv.nontrivial_iff_nonempty_interior.mp hn) t ht
  have rz := (h0.derivWithin hu).symm.trans
    ((hasDerivWithinAt_const t I (0 : ℝ)).derivWithin hu)
  have dV := ConnectionTimeDerivative.connectionRate (h := velocityForm (G t)) cv flow.1 ht
    (flow.2 t ht) (isOpen_extChartAt_source x) (hv i).1 x (mem_extChartAt_source x) p
  have hL := Var.moving L R h dV
  rw [(hv i).2,rz,zero_add] at hL
  simp_rw [e] at hL
  exact hL


def heatError (x : M) (u : Vec x) (v : Slots x (4+m)) :=
  traceMetric g x (fun a b =>
    -(∑ i, curvAction (m := m+1) g x u a (Fin.cons b v) i) -
    ∑ i, actionRate g x a u b v i)

set_option maxHeartbeats 1000000 in
theorem fixed_step_raw {Q : List (Term m)} (fixed : Fixed G I Q)
    (cv : Convex ℝ I) (hn : I.Nontrivial) (flow : IsFlow G I) (ht : t ∈ I)
    (x : M) (p : Vec x) (v : Slots x (4+m)) :
    HasDerivWithinAt (fun r => jet (G r) (m+1) x (Fin.cons p v))
      (heatTrace (G t) (m+1) x (Fin.cons p v) + heatError (G t) x p v +
        starEval (G t) (deriveTerms Q) x (Fin.cons p v) -
        ∑ i, connectionAction (G t) x p v i) I t := by
  let V := fun i => N (G t) x (v i)
  have hv (i) : Normal (G t) x (V i) := N_normal ..
  have hV (i) := (hv i).1
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  let F := fun r (y : M) => jet (G r) m y (fun i => V i y)
  let B := fun y : M => heatTrace (G t) m y (fun i => V i y)
  let R := fun y : M => starEval (G t) Q y (fun i => V i y)
  have d₁ := (spatialRate (F := F) (R := fun y => B y + R y)
    ho cv ht (joint_jet cv flow.1 x ho Subset.rfl m V hV) (extend_smooth x p)
      (fun y _ => fixed t ht y _)).2 x hx
  rw [extend_self] at d₁
  have d₂ := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    connection_action_rate fixed cv hn flow ht p hv i
  have e (r : ℝ) := jet_eval (G r) m ho hx V hV (E x p)
  simp only [nabla,extend_self] at e
  have h := d₁.sub d₂
  obtain ⟨hb,db⟩ := heat_deriv (G t) p hv
  obtain ⟨hr,dr⟩ := star_deriv (G t) Q p hv
  unfold B R F at h
  rw [d_add hb hr,db,dr,heat_comm] at h
  have hjet := h.congr_of_mem (fun r _ => e r) ht
  simpa only [V,N_at,heatError] using hjet

/-- Fixed slots retain both copies of the lowering correction in the last slot.
The first three frame terms of the moving formula are absent. -/
def fixedBase : List (Term 0) := pairTerm (-1) wire3 :: baseTerms.drop 3

set_option maxHeartbeats 800000 in
lemma fixed_base_rate (cv : Convex ℝ I) (hn : I.Nontrivial) (flow : IsFlow G I)
    (ht : t ∈ I) (x : M) (v : Slots x 4) :
    loweredRate (G t) (velocityForm (G t)) x (v 0) (v 1) (v 2) (v 3) =
      heatTrace (G t) 0 x v + starEval (G t) fixedBase x v := by
  have h := movingRate_heat G I cv hn flow t ht x v
  simp only [movingRate,starEval,fixedBase,baseTerms,List.drop_succ_cons,List.drop_zero,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    frameTerm0,frameTerm1,frameTerm2,frameTerm3] at h ⊢
  linear_combination h

lemma fixed_base (cv : Convex ℝ I) (flow : IsFlow G I) : Fixed G I fixedBase := by
  intro t ht x v
  by_cases hn : I.Nontrivial
  · rw [← fixed_base_rate cv hn flow ht]
    exact lowered_variation (h := velocityForm (G t)) cv flow.1 ht (flow.2 t ht)
      x (v 0) (v 1) (v 2) (v 3)
  rw [hasDerivWithinAt_iff_tendsto_slope, (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem ht]
  simp

lemma starEval_append (Q R : List (Term m)) (x : M) (v : Slots x (4+m)) :
    starEval g (Q ++ R) x v = starEval g Q x v + starEval g R x v := by
  simp only [starEval,List.map_append,List.sum_append]

/-- The two commutators produced by moving the new derivative past the traced pair. -/
lemma heat_terms (m : ℕ) :
    ∃ Qh : List (Term (m+1)), ∀ {M : Manifold} (g : RiemannianMetric M)
      (x : M) (p : Vec x) (v : Slots x (4+m)),
      starEval g Qh x (Fin.cons p v) = heatError g x p v := by
  obtain ⟨Qh,h⟩ := RicciWiring.heatTerms m
  refine ⟨Qh,?_⟩
  intro M g x p v
  have e := h g x p v
  simp only [jet_one] at e
  exact e

/-- In each inserted slot the lowered connection variation is a sum of two
traces of the first curvature jet. The connection enters with a minus sign. -/
lemma connection_terms (m : ℕ) :
    ∃ Qc : List (Term (m+1)), ∀ {M : Manifold} {G : ℝ → RiemannianMetric M}
      {I : Set ℝ} {t : ℝ}, Convex ℝ I → I.Nontrivial → IsFlow G I → t ∈ I →
      ∀ (x : M) (p : Vec x) (v : Slots x (4+m)),
        starEval (G t) Qc x (Fin.cons p v) = -∑ i, connectionAction (G t) x p v i := by
  obtain ⟨Qc,_,h⟩ := RicciWiring.rateTerms m
  refine ⟨Qc,?_⟩
  intro M G I t cv hn flow ht x p v
  have e := (h (G t) x p v).1
  simp only [jet_one] at e
  refine e.trans (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_))
  rw [connectionAction,jet_insert]
  apply congrArg (traceMetric (G t) x)
  funext r s
  rw [(G t).symm x _ s,connection_divergence G I cv hn flow t ht,ricciDerivative_eq]
  rfl

lemma frame_terms (m : ℕ) :
    ∃ Qf : List (Term m), ∀ {M : Manifold} (g : RiemannianMetric M)
      (x : M) (v : Slots x (4+m)),
      starEval g Qf x v = ∑ i, jet g m x (update v i (frameRate g x (v i))) := by
  obtain ⟨_,Qf,h⟩ := RicciWiring.rateTerms m
  refine ⟨Qf,?_⟩
  intro M g x v
  refine (h g x 0 v).2.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [jet_insert]
  apply congrArg (traceMetric g x)
  funext r s
  rw [g.symm x _ s,frame_pairing]

/-- Differentiate at fixed inputs first. Commuting the derivative through
the heat operator and differentiating the connection contribute separate
lists, while the product rule differentiates each old factor in turn. -/
theorem fixed_terms (m : ℕ) :
    ∃ Q : List (Term m), ∀ {M : Manifold} (G : ℝ → RiemannianMetric M)
      (I : Set ℝ), Convex ℝ I → IsFlow G I → Fixed G I Q := by
  induction m with
  | zero =>
    refine ⟨fixedBase, ?_⟩
    intro M G I cv flow
    exact fixed_base cv flow
  | succ m ih =>
    obtain ⟨Q,hQ⟩ := ih
    obtain ⟨Qh,hh⟩ := heat_terms m
    obtain ⟨Qc,hc⟩ := connection_terms m
    refine ⟨Qh ++ deriveTerms Q ++ Qc, ?_⟩
    intro M G I cv flow t ht x w
    by_cases hn : I.Nontrivial
    · obtain ⟨p,v,rfl⟩ := Fin.exists_cons (n := 4+m) w
      rw [starEval_append,starEval_append,hh,hc cv hn flow ht,
        ← add_assoc,← add_assoc,← sub_eq_add_neg]
      exact fixed_step_raw (hQ G I cv flow) cv hn flow ht x p v
    rw [hasDerivWithinAt_iff_tendsto_slope, (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem ht]
    simp

/-- Include the frame velocity in every slot, including derivative slots. -/
theorem moving_terms (n m : ℕ) : ∃ Q : List (Term m), EvolvesIn n Q := by
  obtain ⟨Q,hQ⟩ := fixed_terms m
  obtain ⟨Qf,hf⟩ := frame_terms m
  refine ⟨Q ++ Qf, ?_⟩
  intro M _ _ G I cv flow t ht x V hV
  have h := variable_slots (hQ G I cv flow) ht x Finset.univ V
    (fun i => frameRate (G t) x (V t i)) (fun i _ => hV i)
    (fun i hi => (hi (Finset.mem_univ i)).elim)
  simp only [jets_apply,add_apply,heatTensor_apply,quadratic_apply]
  change HasDerivWithinAt _ (heatTrace (G t) m x (V t) + starEval (G t) (Q ++ Qf) x (V t)) I t
  rw [starEval_append,hf,← add_assoc]
  exact h

theorem evolution : evolutionSpec := evolution_of_terms moving_terms

theorem delayed : delayedSpec := delayed_of_energy (all_energy moving_terms)

end IndexGeometry.GEO12.RicciBounds
