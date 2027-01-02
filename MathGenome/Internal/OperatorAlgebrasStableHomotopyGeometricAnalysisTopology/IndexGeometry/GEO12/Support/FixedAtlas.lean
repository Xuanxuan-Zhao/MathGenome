import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.FixedAtlas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricVariation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.TensorCalculus
namespace IndexGeometry.GEO12.FixedAtlas

private theorem dualBasis {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (c : InnerProductSpace.Core ℝ E) (n : ℕ) (hn : Module.finrank ℝ E = n) :
    ∃ b : Module.Basis (Fin n) ℝ E, ∀ i v, b.coord i v = c.inner (b i) v := by
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  refine ⟨b.toBasis, fun i v => ?_⟩
  rw [Module.Basis.coord_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

variable {M : Manifold} (g : RiemannianMetric M) (x : M)

theorem metric_nonneg (v : Tangent M x) : 0 ≤ g.g x v v := by
  by_cases h : v = 0
  · simp [h]
  exact (g.positive x v h).le

@[instance_reducible] def metricCore : InnerProductSpace.Core ℝ (Tangent M x) := {
    inner := fun u v => g.g x u v
    conj_inner_symm := fun u v => by simpa using g.symm x v u
    re_inner_nonneg := fun v => metric_nonneg g x v
    add_left := fun u v w => by simp
    smul_left := fun u v r => by simp
    definite := fun v h => by
      by_contra hv
      exact (g.positive x v hv).ne' h }

theorem frame_dual :
    ∃ b : Frame M x, ∀ i v, b.coord i v = g.g x (b i) v := by
  let c := metricCore g x
  have hn : Module.finrank ℝ (Tangent M x) = M.dim := by
    rw [Module.finrank_eq_card_basis (basis x), Fintype.card_fin]
  exact dualBasis c _ hn

theorem frame_trace (B : BilinearField M) (b : Frame M x)
    (hb : ∀ i v, b.coord i v = g.g x (b i) v) :
    traceMetric g x (fun u z => B x u z) = ∑ i, B x (b i) (b i) := by
  let A := raiseEnd g B x
  have h (e : Frame M x) : LinearMap.trace ℝ _ A = ∑ i, e.coord i (A (e i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e]
    simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  refine Eq.trans ?_ ((h (basis x)).symm.trans ((h b).trans ?_))
  · unfold traceMetric
    simp_rw [coord_inverse g, show A = raiseEnd g B x from rfl, raise_pair]
  · simp_rw [hb, g.symm x _ (A _), show A = raiseEnd g B x from rfl, raise_pair]

open IndexGeometry.GEO12.Transport.Native

theorem ricci_bound {K : ℝ} (h : Bound g (curvatureForm g) K)
    (v w : Tangent M x) :
    |ricci g x v w| ≤ M.dim * |K| * (size g x v * size g x w) := by
  obtain ⟨b,hb⟩ := frame_dual g x
  have unit (i) : size g x (b i) = 1 := by
    simp [size, ← hb, Module.Basis.coord_apply]
  have he : ricci g x v w = ∑ i, rm g x (b i) v w (b i) := by
    have e := frame_trace g x (curvatureSlice g (extend x v) (extend x w)) b hb
    change ricci g x (extend x v x) (extend x w x) = ∑ i, rm g x (b i) (extend x v x) (extend x w x) (b i) at e
    rw [extend_self, extend_self] at e
    exact e
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin M.dim, |K| * (size g x v * size g x w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := h x ![b i, v, w, b i]
      rw [Fin.prod_univ_four] at hi
      change |rm g x (b i) v w (b i)| ≤ K * (size g x (b i) * size g x v * size g x w * size g x (b i)) at hi
      rw [unit, one_mul, mul_one] at hi
      exact hi.trans (mul_le_mul_of_nonneg_right (le_abs_self K)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _ = _ := by simp [mul_assoc]

variable {G : ℝ → RiemannianMetric M} {I : Set ℝ} {K : ℕ → ℝ} {L a t : ℝ}

def factor (n : ℕ) (L K : ℝ) := Real.exp (2 * (n * |K|) * |L|)

theorem metric_upper (hi : Convex ℝ I) (hl : |t-a| ≤ L)
    (hf : IsFlow G I) (hk : Controls G I K) (ha : a ∈ I) (ht : t ∈ I)
    (v : Tangent M x) :
    (G t).g x v v ≤ factor M.dim L (K 0) * (G a).g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  let q := fun s => (G s).g x v v
  have hp (s) : 0 < q s := (G s).positive x v hv
  let r := fun s => -2 * ricci (G s) x v v / q s
  have hd : ∀ s ∈ I, HasDerivWithinAt (fun y => Real.log (q y)) (r s) I s :=
    fun s hs => (hf.2 s hs x v v).log (hp s).ne'
  have hr : ∀ s ∈ I, ‖r s‖ ≤ 2 * (M.dim * |K 0|) := by
    intro s hs
    have hb := ricci_bound (G s) x (K := K 0) (hk s hs 0) v v
    unfold size at hb
    rw [Real.mul_self_sqrt (hp s).le] at hb
    unfold r
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (hp s),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (hp s), mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hr hi ha ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h' := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left
    (hl.trans (le_abs_self L)) (by positivity)))
  rw [← Real.log_div (hp t).ne' (hp a).ne', Real.log_le_iff_le_exp (div_pos (hp t) (hp a)),
    div_le_iff₀ (hp a)] at h'
  exact h'

theorem compare (hi : Convex ℝ I) (hl : ∀ s ∈ I, ∀ u ∈ I, |u-s| ≤ L)
    (hf : IsFlow G I) (hk : Controls G I K) (ha : a ∈ I) (ht : t ∈ I) :
    Comparable (G a) (G t) (factor M.dim L (K 0)) :=
  fun y v => ⟨metric_upper y hi (hl a ha t ht) hf hk ha ht v,
    metric_upper y hi (hl t ht a ha) hf hk ht ha v⟩

theorem factor_one (n : ℕ) (l k : ℝ) : 1 ≤ factor n l k :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem metric_pair (u v : Tangent M x) :
    |g.g x u v| ≤ size g x u * size g x v := by
  let c : PreInnerProductSpace.Core ℝ (Tangent M x) := (metricCore g x).toCore
  rw [← Real.norm_eq_abs]
  exact InnerProductSpace.Core.norm_inner_le_norm (𝕜 := ℝ) u v

variable {r : ℕ} {C B : ℝ} {b : RiemannianMetric M}

theorem change_bound {T : Form M r} (hc : Comparable b g C) (hC : 0 ≤ C)
    (h : Bound g T B) : Bound b T (|B| * Real.sqrt C ^ r) := by
  intro y v
  have he (i) : size g y (v i) ≤ Real.sqrt C * size b y (v i) := by
    unfold size
    rw [← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt (hc y (v i)).1
  refine (h y v).trans ?_
  have hp := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => show 0 ≤ size g y (v i) from Real.sqrt_nonneg _) (fun i _ => he i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) hp
    (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (abs_nonneg _)

theorem metric_bound : Bound g (metricForm g) 1 := by
  intro y v
  rw [one_mul, Fin.prod_univ_two]
  exact metric_pair g y _ _

def velocityForm : Form M 2 := fun y v => -2 * ricci g y (v 0) (v 1)

theorem velocity_bound (h : Bound g (curvatureForm g) B) :
    Bound g (velocityForm g) (2 * (M.dim * |B|)) := by
  intro y v
  unfold velocityForm
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Fin.prod_univ_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ricci_bound g y h _ _) (by norm_num)

theorem integrated_bound {T D : ℝ → Form M r}
    (hi : Convex ℝ I) (hl : |t-a| ≤ L) (ha : a ∈ I) (ht : t ∈ I)
    (h0 : ∀ y v, T a y v = 0)
    (hd : ∀ s ∈ I, ∀ y v, HasDerivWithinAt (fun u => T u y v) (D s y v) I s)
    (hb : ∀ s ∈ I, Bound b (D s) B) : Bound b (T t) (|B| * |L|) := by
  intro y v
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s => D s y v) (fun s hs => hd s hs y v)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs y v) hi ha ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, sub_zero] at h
  refine h.trans ?_
  rw [mul_right_comm |B|]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self B)
    (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)) (hl.trans (le_abs_self _))
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))


def rateForm (b g : RiemannianMetric M) : Form M 3 := fun y v =>
  b.g y (sharp g y fun w =>
    MetricVariation.cov g (ricci g) y w (v 0) (v 1) -
    MetricVariation.cov g (ricci g) y (v 0) (v 1) w -
    MetricVariation.cov g (ricci g) y (v 1) (v 0) w) (v 2)

theorem difference_rate (hi : Convex ℝ I) (hf : IsFlow G I) (ht : t ∈ I)
    (v : Fin 3 → Tangent M x) :
    HasDerivWithinAt (fun s => difference b (G s) x v) (rateForm b (G t) x v) I t := by
  letI : NormedAddCommGroup (Tangent M x) := inferInstanceAs (NormedAddCommGroup (Model M))
  letI : NormedSpace ℝ (Tangent M x) := inferInstanceAs (NormedSpace ℝ (Model M))
  let f := (b.g x (v 2)).toContinuousLinearMap
  have h := f.hasFDerivAt.comp_hasDerivWithinAt t
    ((MetricVariation.connectionFlow x hi hf ht (v 0) (v 1)).sub_const
      (leviCivita b (extend x (v 1)) x (v 0)))
  unfold difference rateForm
  simp_rw [b.symm x _ (v 2)]
  exact h

theorem difference_bound (hi : Convex ℝ I) (hl : |t-a| ≤ L)
    (hf : IsFlow G I) (ha : a ∈ I) (ht : t ∈ I)
    (hb : ∀ s ∈ I, Bound (G a) (rateForm (G a) (G s)) B) :
    Bound (G a) (difference (G a) (G t)) (|B| * |L|) := by
  exact integrated_bound (T := fun s => difference (G a) (G s))
    (D := fun s => rateForm (G a) (G s)) hi hl ha ht
    (by intros; simp [difference]) (fun _ hs y => difference_rate y hi hf hs) hb

theorem spatial_zero : spatial g (0 : Form M r) = 0 := by
  funext y v
  simp [spatial, d]
  change (0 : ℝ) - 0 = 0
  exact sub_zero _

theorem metric_parallel : spatial g (metricForm g) = 0 := by
  funext y v
  have he := compatible M g _ (isOpen_extChartAt_source (I := M.model) y) _ _ _
    (extend_smooth y (v 0)) (extend_smooth y (v 1)) (extend_smooth y (v 2))
    y (mem_extChartAt_source y)
  simp only [nabla, extend_self] at he
  simp only [spatial, Fin.sum_univ_two, metricForm, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  exact sub_eq_zero.mpr he

theorem jet_zero (k : ℕ) : jet g (0 : Form M r) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [jet, ih, spatial_zero]

theorem metric_initial (k : ℕ) : jet g (metricForm g) (k+1) = 0 := by
  induction k with
  | zero => exact metric_parallel g
  | succ k ih => rw [jet, ih, spatial_zero]

theorem vector_bound {u : Tangent M x} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ v, |g.g x u v| ≤ R * size g x v) : size g x u ≤ R := by
  by_cases hu : u = 0
  · simpa [size, hu] using hr
  have hp : 0 < size g x u := Real.sqrt_pos.2 (g.positive x u hu)
  apply le_of_mul_le_mul_right _ hp
  rw [show size g x u * size g x u = g.g x u u from Real.mul_self_sqrt (metric_nonneg g x u)]
  exact (le_abs_self _).trans (h u)

theorem rate_transfer (hc : Comparable b g C) (hC : 0 ≤ C)
    (h : Bound g (rateForm g g) B) :
    Bound b (rateForm b g) (|B| * Real.sqrt C ^ 3) := by
  intro y v
  let U := sharp g y fun w =>
    MetricVariation.cov g (ricci g) y w (v 0) (v 1) -
    MetricVariation.cov g (ricci g) y (v 0) (v 1) w -
    MetricVariation.cov g (ricci g) y (v 1) (v 0) w
  have leSize (w) : size g y w ≤ Real.sqrt C * size b y w := by
    unfold size
    rw [← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt (hc y w).1
  have hu : size g y U ≤ |B| * (size g y (v 0) * size g y (v 1)) := by
    apply vector_bound g y (by unfold size; positivity)
    intro w
    have hh := h y ![v 0, v 1, w]
    rw [Fin.prod_univ_three] at hh
    change |g.g y U w| ≤ B * (size g y (v 0) * size g y (v 1) * size g y w) at hh
    rw [mul_assoc |B|]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold size; positivity))
  have hbu : size b y U ≤ Real.sqrt C * size g y U := by
    unfold size
    rw [← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt (hc y U).2
  rw [Fin.prod_univ_three]
  refine (metric_pair b y U (v 2)).trans ?_
  calc
    _ ≤ (Real.sqrt C * (|B| * ((Real.sqrt C * size b y (v 0)) *
        (Real.sqrt C * size b y (v 1))))) * size b y (v 2) := by
      have h0 := leSize (v 0)
      have h1 := leSize (v 1)
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      refine hbu.trans (mul_le_mul_of_nonneg_left (hu.trans ?_) (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_left (mul_le_mul h0 h1 (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (abs_nonneg _)
    _ = _ := by ring

theorem fixed_base (hi : Convex ℝ I) (hl : ∀ s ∈ I, ∀ u ∈ I, |u-s| ≤ L)
    (hf : IsFlow G I) (hk : Controls G I K) (ha : a ∈ I) (ht : t ∈ I) :
    let C := factor M.dim L (K 0)
    Bound (G a) (metricForm (G t)) C ∧
    Bound (G a) (velocityForm (G t)) (2 * (M.dim * |K 0|) * C) ∧
    ∀ y v, HasDerivWithinAt (fun s => metricForm (G s) y v) (velocityForm (G t) y v) I t := by
  have hc := compare hi hl hf hk ha ht
  have hp : 0 ≤ factor M.dim L (K 0) := zero_le_one.trans (factor_one _ _ _)
  have h1 := change_bound (G t) hc hp (metric_bound (G t))
  have h2 := change_bound (G t) hc hp (velocity_bound (G t) (B := K 0) (hk t ht 0))
  rw [abs_one, one_mul, Real.sq_sqrt hp] at h1
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ((M.dim : ℝ) * |K 0|)), Real.sq_sqrt hp] at h2
  exact ⟨h1, h2, fun y v => hf.2 t ht y (v 0) (v 1)⟩

theorem rmD_bound (h : Bound g (jet g (curvatureForm g) 1) B)
    (p u v w z : Tangent M x) :
    |rmD g x p u v w z| ≤ B * (size g x p * size g x u * size g x v *
      size g x w * size g x z) := by
  have e : jet g (curvatureForm g) 1 x ![p,u,v,w,z] = rmD g x p u v w z := by
    rw [rmD_expand]
    change spatial g (curvatureForm g) x ![p,u,v,w,z] = _
    simp only [spatial, Fin.sum_univ_four, curvatureForm]
    simp only [← sub_sub]
    rfl
  have hh := h x ![p,u,v,w,z]
  rw [e, Fin.prod_univ_five] at hh
  exact hh

theorem connection_jet_bound (k : ℕ) (hi : Convex ℝ I) (hl : |t-a| ≤ L)
    (ha : a ∈ I) (ht : t ∈ I)
    (hd : ∀ s ∈ I, ∀ y v, HasDerivWithinAt
      (fun u => jet (G a) (difference (G a) (G u)) k y v)
      (jet (G a) (rateForm (G a) (G s)) k y v) I s)
    (hb : ∀ s ∈ I, Bound (G a) (jet (G a) (rateForm (G a) (G s)) k) B) :
    Bound (G a) (jet (G a) (difference (G a) (G t)) k) (|B| * |L|) := by
  have he : difference (G a) (G a) = 0 := by
    funext y v
    simp [difference]
  apply integrated_bound (T := fun s => jet (G a) (difference (G a) (G s)) k)
    (D := fun s => jet (G a) (rateForm (G a) (G s)) k) hi hl ha ht _ hd hb
  rw [he, jet_zero]
  exact fun _ _ => rfl

theorem time_prepend {T D : ℝ → Form M r} {H : ℕ → ℝ}
    (h : TimeBounds b I D H) (hb : ∀ s ∈ I, Bound b (T s) B)
    (hd : ∀ s ∈ I, ∀ y v, HasDerivWithinAt (fun u => T u y v) (D s y v) I s) :
    TimeBounds b I T (Nat.casesOn · B H) := by
  obtain ⟨J,h0,hJ⟩ := h
  refine ⟨fun j => Nat.casesOn j T J, rfl, ?_⟩
  intro j s hs
  cases j with
  | zero =>
    refine ⟨hb s hs, ?_⟩
    change ∀ y v, HasDerivWithinAt (fun u => T u y v) (J 0 s y v) I s
    rw [h0]
    exact hd s hs
  | succ j => exact hJ j s hs


/-- In the last slot the upstream definition already pairs with the metric.
Pair symmetry and skew symmetry move any other curvature slot there. -/
def lastCovector (p u v w : Tangent M x) : Cotangent M x :=
  g.g x (curvatureDerivative g (extend x p) (extend x u) (extend x v) (extend x w) x)

theorem lastCovector_apply (p u v w z : Tangent M x) :
    lastCovector g x p u v w z = rmD g x p u v w z := rfl

def derivativeSlice (P V W : TangentField M) : BilinearField M := fun y => {
  toFun := fun u => lastCovector g y (P y) u (V y) (W y)
  map_add' := by
    intro u t
    ext z
    simp only [LinearMap.add_apply, lastCovector_apply]
    rw [rmD_pair g _ (u+t), rmD_last g _ _ _ (u+t), rmD_pair g _ u, rmD_last g _ _ _ u,
      rmD_pair g _ t, rmD_last g _ _ _ t]
    simp only [← lastCovector_apply, map_add, neg_add]
  map_smul' := by
    intro c u
    ext z
    simp only [LinearMap.smul_apply, smul_eq_mul, lastCovector_apply]
    rw [rmD_pair g _ (c • u), rmD_last g _ _ _ (c • u), rmD_pair g _ u, rmD_last g _ _ _ u]
    simp only [← lastCovector_apply, map_smul, smul_eq_mul, mul_neg, RingHom.id_apply] }

theorem ricci_cov_trace (e : Frame M x) (he : ∀ i v, e.coord i v = g.g x (e i) v)
    (p v w : Tangent M x) :
    MetricVariation.cov g (ricci g) x p v w = ∑ i, rmD g x p (e i) v w (e i) := by
  have h := frame_trace g x (derivativeSlice g (extend x p) (extend x v) (extend x w)) e he
  change tracedRmD g x (extend x p x) (extend x v x) (extend x w x) =
    ∑ i, rmD g x (extend x p x) (e i) (extend x v x) (extend x w x) (e i) at h
  rw [extend_self, extend_self, extend_self, ← ricciDerivative_eq] at h
  exact h

/-- The second Bianchi identity moves the derivative direction into curvature slots. -/
theorem rmD_direction (p u v w z : Tangent M x) :
    rmD g x p u v w z = lastCovector g x v w z u p - lastCovector g x u w z v p := by
  have h := rmD_bianchi g p u v w z
  rw [rmD_pair g u v p w z, rmD_pair g v p u w z, rmD_last g v w z p u] at h
  rw [lastCovector_apply, lastCovector_apply]
  linarith only [h]

theorem rate_lower (v : Fin 3 → Tangent M x) :
    rateForm g g x v =
      MetricVariation.cov g (ricci g) x (v 2) (v 0) (v 1) -
      MetricVariation.cov g (ricci g) x (v 0) (v 1) (v 2) -
      MetricVariation.cov g (ricci g) x (v 1) (v 0) (v 2) := by
  obtain ⟨e, he⟩ := frame_dual g x
  let L : Cotangent M x := ∑ i,
    (lastCovector g x (v 0) (v 1) (e i) (e i) - lastCovector g x (e i) (v 1) (e i) (v 0) -
      (-lastCovector g x (v 0) (e i) (v 1) (e i)) - (-lastCovector g x (v 1) (e i) (v 0) (e i)))
  have hl : (fun w => MetricVariation.cov g (ricci g) x w (v 0) (v 1) -
      MetricVariation.cov g (ricci g) x (v 0) (v 1) w -
      MetricVariation.cov g (ricci g) x (v 1) (v 0) w) = ⇑L := by
    funext w
    simp only [ricci_cov_trace g x e he, ← Finset.sum_sub_distrib, L,
      LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.neg_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rmD_direction g x w, rmD_last g (v 0) (e i) (v 1) w,
      rmD_last g (v 1) (e i) (v 0) w]
    rfl
  unfold rateForm
  rw [hl, g.symm, metricDual M]
  exact congrFun hl.symm _

theorem cov_bound (h : Bound g (jet g (curvatureForm g) 1) B) (p u v : Tangent M x) :
    |MetricVariation.cov g (ricci g) x p u v| ≤
      M.dim * |B| * (size g x p * size g x u * size g x v) := by
  obtain ⟨e, he⟩ := frame_dual g x
  have unit (i) : size g x (e i) = 1 := by simp [size, ← he, Module.Basis.coord_apply]
  rw [ricci_cov_trace g x e he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin M.dim, |B| * (size g x p * size g x u * size g x v) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h' := rmD_bound g x h p (e i) u v (e i)
      rw [unit, mul_one, mul_one] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold size; positivity))
    _ = _ := by simp [mul_assoc]

theorem moving_rate_bound (h : Bound g (jet g (curvatureForm g) 1) B) :
    Bound g (rateForm g g) (3 * (M.dim * |B|)) := by
  intro y v
  rw [rate_lower, Fin.prod_univ_three]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  refine (add_le_add (add_le_add (cov_bound g y h _ _ _) (cov_bound g y h _ _ _))
    (cov_bound g y h _ _ _)).trans ?_
  exact le_of_eq (by ring)

def connectionConstant (n : ℕ) (l : ℝ) (k : ℕ → ℝ) :=
  |(|3 * (n * |k 1|)| * Real.sqrt (factor n l (k 0)) ^ 3)| * |l|

theorem fixed_connection (hi : Convex ℝ I) (hl : ∀ s ∈ I, ∀ u ∈ I, |u-s| ≤ L)
    (hf : IsFlow G I) (hk : Controls G I K) (ha : a ∈ I) (ht : t ∈ I) :
    Bound (G a) (difference (G a) (G t)) (connectionConstant M.dim L K) := by
  apply difference_bound hi (hl a ha t ht) hf ha ht
  intro s hs
  exact rate_transfer (G s) (compare hi hl hf hk ha hs) (zero_le_one.trans (factor_one _ _ _))
    (moving_rate_bound (G s) (hk s hs 1))

def delta (b g : RiemannianMetric M) (y : M) (p v : Tangent M y) :=
  leviCivita g (extend y v) y p - leviCivita b (extend y v) y p

theorem delta_bound (h : Bound b (difference b g) B) (p v : Tangent M x) :
    size b x (delta b g x p v) ≤ |B| * (size b x p * size b x v) := by
  apply vector_bound b x (by unfold size; positivity)
  intro w
  have hw := h x ![p,v,w]
  rw [Fin.prod_univ_three] at hw
  change |b.g x (delta b g x p v) w| ≤ B * (size b x p * size b x v * size b x w) at hw
  rw [mul_assoc |B|]
  exact hw.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by unfold size; positivity))

def SlotSub (T : Form M r) :=
  ∀ y v i (a c : Tangent M y), T y (Function.update v i (a-c)) =
    T y (Function.update v i a) - T y (Function.update v i c)

theorem spatial_difference {T : Form M r} (h : SlotSub T)
    (v : Fin (r+1) → Tangent M x) :
    spatial b T x v = spatial g T x v +
      ∑ i, T x (Function.update (Fin.tail v) i (delta b g x (v 0) (Fin.tail v i))) := by
  unfold SlotSub at h
  simp only [spatial, delta, h, Finset.sum_sub_distrib]
  abel

theorem slot_bound {T : Form M r} (h : Bound b T C)
    (v : Fin r → Tangent M x) (i : Fin r) (w : Tangent M x)
    (hw : size b x w ≤ B * size b x (v i)) :
    |T x (Function.update v i w)| ≤ |C| * B * ∏ j, size b x (v j) := by
  refine (h x _).trans ?_
  have e : (∏ j ∈ Finset.univ.erase i, size b x (Function.update v i w j)) =
      ∏ j ∈ Finset.univ.erase i, size b x (v j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase _ (fun j => size b x (Function.update v i w j)) (Finset.mem_univ i),
    Function.update_self, e, ← Finset.mul_prod_erase _ (fun j => size b x (v j)) (Finset.mem_univ i),
    mul_assoc |C|, ← mul_assoc B]
  exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_right hw
    (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
      (abs_nonneg _)

theorem spatial_change_bound {T : Form M r} {D : ℝ}
    (h : SlotSub T) (hd : Bound b (difference b g) B) (ht : Bound b T C)
    (hs : Bound b (spatial g T) D) :
    Bound b (spatial b T) (D + r * |C| * |B|) := by
  intro y v
  rw [spatial_difference g y h, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hs y v) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin r, |C| * (|B| * size b y (v 0)) * ∏ j, size b y (Fin.tail v j) := by
      refine Finset.sum_le_sum fun i _ => slot_bound y ht (Fin.tail v) i _ ?_
      rw [mul_assoc]
      exact delta_bound g y hd _ _
    _ = _ := by
      rw [Fin.prod_univ_succ (fun j => size b y (v j))]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.tail_def]
      ring

theorem two_sub (H : BilinearField M) :
    SlotSub (r := 2) (fun y v => H y (v 0) (v 1)) := by
  intro y v i a c
  fin_cases i <;> simp [Function.update, map_sub]

theorem velocity_spatial (v : Fin 3 → Tangent M x) :
    spatial g (velocityForm g) x v =
      -2 * MetricVariation.cov g (ricci g) x (v 0) (v 1) (v 2) := by
  rw [← MetricVariation.cov_scale]
  simp only [spatial, Fin.sum_univ_two, velocityForm, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ← sub_sub]
  rfl

theorem velocity_spatial_bound (h : Bound g (jet g (curvatureForm g) 1) B) :
    Bound g (spatial g (velocityForm g)) (2 * (M.dim * |B|)) := by
  intro y v
  rw [velocity_spatial, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Fin.prod_univ_three, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cov_bound g y h _ _ _) (by norm_num)

theorem fixed_first (hi : Convex ℝ I) (hl : ∀ s ∈ I, ∀ u ∈ I, |u-s| ≤ L)
    (hf : IsFlow G I) (hk : Controls G I K) (ha : a ∈ I) (ht : t ∈ I) :
    let c := factor M.dim L (K 0)
    let a₀ := connectionConstant M.dim L K
    Bound (G a) (spatial (G a) (metricForm (G t))) (0 + (2 : ℕ) * |c| * |a₀|) ∧
    Bound (G a) (spatial (G a) (velocityForm (G t)))
      (|2 * (M.dim * |K 1|)| * Real.sqrt c ^ 3 +
        (2 : ℕ) * |2 * (M.dim * |K 0|) * c| * |a₀|) := by
  have hd := fixed_connection hi hl hf hk ha ht
  obtain ⟨hm,hv,_⟩ := fixed_base hi hl hf hk ha ht
  constructor
  · apply spatial_change_bound (G t) (T := metricForm (G t)) (two_sub (G t).g) hd hm
    rw [metric_parallel]
    intro y v
    simp
  · exact spatial_change_bound (G t) (T := velocityForm (G t))
      (two_sub ((-2 : ℝ) • ricciForm (G t))) hd hv
      (change_bound (G t) (compare hi hl hf hk ha ht) (zero_le_one.trans (factor_one _ _ _))
        (velocity_spatial_bound (G t) (hk t ht 1)))

open IndexGeometry.GEO12.Support.SpatialTimeDerivative

def JointForm (I : Set ℝ) (T : ℝ → Form M r) :=
  ∀ U : Set M, IsOpen U → ∀ V : Fin r → TangentField M,
    (∀ i, VectorFieldOn M U (V i)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => T p.1 p.2 (fun i => V i p.2)) (I ×ˢ U)

theorem spatial_time {T : ℝ → Form M r} {D : Form M r}
    (hi : Convex ℝ I) (ht : t ∈ I) (hj : JointForm I T)
    (hd : ∀ y v, HasDerivWithinAt (fun s => T s y v) (D y v) I t)
    (v : Fin (r+1) → Tangent M x) :
    HasDerivWithinAt (fun s => spatial g (T s) x v) (spatial g D x v) I t := by
  let V := fun i => extend x (Fin.tail v i)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have h := (spatialRate (F := fun s y => T s y (fun i => V i y))
    (R := fun y => D y (fun i => V i y)) ho hi ht (hj _ ho V (fun i => extend_smooth x _))
    (extend_smooth x (v 0)) (fun y _ => hd y _)).2 x hx
  rw [extend_self] at h
  exact h.sub (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    hd x (Function.update (Fin.tail v) i (leviCivita g (V i) x (v 0))))

theorem metric_spatial_time (hi : Convex ℝ I) (ht : t ∈ I) (hf : IsFlow G I)
    (v : Fin 3 → Tangent M x) :
    HasDerivWithinAt (fun s => spatial g (metricForm (G s)) x v)
      (spatial g (velocityForm (G t)) x v) I t :=
  spatial_time g x (T := fun s => metricForm (G s)) hi ht
    (fun U ho V hV => hf.1 U ho _ _ (hV 0) (hV 1))
    (fun y w => hf.2 t ht y (w 0) (w 1)) v

open Function
open scoped Topology

def SlotLinear (T : Form M r) :=
  ∀ (y : M) (v : Fin r → Tangent M y) (i : Fin r),
    ∃ l : Cotangent M y, ∀ w, T y (update v i w) = l w

def SmoothForm (T : Form M r) :=
  ∀ U : Set M, IsOpen U → ∀ V : Fin r → TangentField M,
    (∀ i, VectorFieldOn M U (V i)) → ScalarOn M U (fun y => T y (fun i => V i y))

variable {T : Form M r} {U : Set M} {X : TangentField M} {V : Fin r → TangentField M}

theorem SlotLinear.sub (h : SlotLinear T) : SlotSub T := by
  intro y v i a c
  obtain ⟨l, hl⟩ := h y v i
  rw [hl, hl, hl, map_sub]

def fieldD (T : Form M r) (X : TangentField M) (V : Fin r → TangentField M) (x : M) :=
  d (fun y => T y (fun j => V j y)) x (X x) -
    ∑ j, T x (update (fun i => V i x) j (nabla g X (V j) x))

theorem update_value (V : Fin r → TangentField M) (i : Fin r) (W : TangentField M) (y : M) :
    (fun j => update V i W j y) = update (fun j => V j y) i (W y) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem update_smooth (hV : ∀ i, VectorFieldOn M U (V i)) (i : Fin r)
    {W : TangentField M} (hw : VectorFieldOn M U W) :
    ∀ j, VectorFieldOn M U (update V i W j) := by
  intro j
  by_cases h : j = i
  · subst j; simpa
  · simpa [h] using hV j

/-- Separate one slot of the derivative. The covector derivative absorbs
the derivative of the test field, leaving only its value at the base point. -/
theorem fieldD_slot (h : SlotLinear T) (hs : SmoothForm T)
    (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X)
    (hV : ∀ i, VectorFieldOn M U (V i)) (i : Fin r) :
    ∃ l : Cotangent M x, ∀ W : TangentField M, VectorFieldOn M U W →
      fieldD g T X (update V i W) x = l (W x) := by
  choose L hL using h
  let α : OneForm M := fun y => L y (fun j => V j y) i
  have hα : CovectorFieldOn M U α := by
    intro B hb sub Z hz
    apply (hs B hb _ (update_smooth (fun j => (hV j).mono sub) i hz)).congr
    intro y _
    rw [update_value, hL]
  let P := fun j => update (fun k => V k x) j (nabla g X (V j) x)
  refine ⟨covectorD g X α x - ∑ j ∈ Finset.univ.erase i, L x (P j) i, ?_⟩
  intro W hW
  have e : (fun y => T y (fun j => update V i W j y)) = (fun y => α y (W y)) := by
    funext y
    rw [update_value, hL]
  unfold fieldD
  rw [e, LinearMap.sub_apply, LinearMap.sum_apply, covectorD_eval g ho hx hα hX hW,
    dualD, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_sub]
  simp only [update_value, update_self, update_idem]
  rw [hL x (fun k => V k x) i]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_erase.mp hj).1
  rw [update_of_ne hj', update_comm hj'.symm, hL]

theorem fieldD_congr (h : SlotLinear T) (hs : SmoothForm T)
    (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X)
    (hV : ∀ i, VectorFieldOn M U (V i)) {W : Fin r → TangentField M}
    (hW : ∀ i, VectorFieldOn M U (W i)) (he : ∀ i, V i x = W i x) :
    fieldD g T X V x = fieldD g T X W x := by
  suffices ∀ s : Finset (Fin r), (∀ i, i ∉ s → V i = W i) →
      fieldD g T X V x = fieldD g T X W x from this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing V with
  | empty =>
    intro heq
    rw [show V = W from funext fun i => heq i (by simp)]
  | @insert i s _ ih =>
    intro heq
    obtain ⟨l, hl⟩ := fieldD_slot g x h hs ho hx hX hV i
    have h1 := hl (V i) (hV i)
    rw [update_eq_self, he i, ← hl (W i) (hW i)] at h1
    refine h1.trans (ih (update_smooth hV i (hW i)) ?_ ?_)
    · intro j
      by_cases hj : j = i
      · subst j; simp
      · rw [update_of_ne hj, he]
    · intro j hj
      by_cases e : j = i
      · subst j; simp
      · rw [update_of_ne e, heq j (by simp [e,hj])]

theorem spatial_eval (h : SlotLinear T) (hs : SmoothForm T)
    (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X)
    (hV : ∀ i, VectorFieldOn M U (V i)) :
    spatial g T x (Fin.cons (X x) (fun i => V i x)) = fieldD g T X V x := by
  let W := fun i => extend x (V i x)
  have e := fieldD_congr g x h hs (ho.inter (isOpen_extChartAt_source (I := M.model) x))
    ⟨hx, mem_extChartAt_source x⟩ (hX.mono Set.inter_subset_left)
    (V := W) (fun i => (extend_smooth x _).mono Set.inter_subset_right)
    (W := V) (fun i => (hV i).mono Set.inter_subset_left) (fun i => extend_self x _)
  rw [← e]
  simp only [spatial, Fin.cons_zero, Fin.tail_cons, fieldD, W, extend_self, nabla]

theorem JointForm.slice {F : ℝ → Form M r} (hj : JointForm I F) (ht : t ∈ I) :
    SmoothForm (F t) := by
  intro U ho V hV
  exact (hj U ho V hV).comp (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun y hy => show (t,y) ∈ I ×ˢ U from ⟨ht,hy⟩)

theorem joint_spatial {F : ℝ → Form M r} (hi : Convex ℝ I) (hj : JointForm I F)
    (hl : ∀ s ∈ I, SlotLinear (F s)) : JointForm I (fun s => spatial g (F s)) := by
  intro U ho W hW
  let V : Fin r → TangentField M := Fin.tail W
  have hV (i) : VectorFieldOn M U (V i) := hW i.succ
  have ha := spatialSmooth (F := fun s y => F s y (fun j => V j y)) ho hi
    (hj U ho V hV) (hW 0)
  let A := fun i => update V i (nabla g (W 0) (V i))
  have hb : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∑ i, F p.1 p.2 (fun j => A i j p.2)) (I ×ˢ U) := by
    intro p hp
    exact ContMDiffWithinAt.sum fun i _ => hj U ho (A i)
      (update_smooth hV i (nabla_smooth g ho (hW 0) (hV i))) p hp
  apply (ha.sub hb).congr
  intro p hp
  have e := spatial_eval g p.2 (hl p.1 hp.1) (hj.slice hp.1) ho hp.2 (hW 0) hV
  have eq : Fin.cons (W 0 p.2) (fun i => V i p.2) = (fun j => W j p.2) := by
    funext j
    cases j using Fin.cases <;> simp [V, Fin.tail_def]
  rw [eq] at e
  simp only [fieldD] at e
  simp only [Pi.sub_apply, A, update_value]
  exact e

def symbolLinear (v : Tangent M x) : Tangent M x →ₗ[ℝ] Tangent M x where
  toFun := leviCivita g (extend x v) x
  map_add' := by
    intro a c
    have e := nabla_add_left g (diff_extend (x := x) a) (diff_extend c) (diff_extend v)
    simpa only [nabla, Pi.add_apply, extend_self] using e
  map_smul' := by
    intro c a
    have hc : DiffScalar x (fun _ => c) := mdifferentiableAt_const
    have e := nabla_smul_left g hc (diff_extend a) (diff_extend v)
    simpa only [nabla, Pi.smul_apply', extend_self, RingHom.id_apply] using e

theorem spatial_linear (h : SlotLinear T) (hs : SmoothForm T) :
    SlotLinear (spatial g T) := by
  intro y v i
  let a := Fin.tail v
  let W := fun j => extend y (a j)
  cases i using Fin.cases with
  | zero =>
    choose L hL using h
    let f := fun z => T z (fun j => W j z)
    let l : Cotangent M y := {
      toFun := d f y
      map_add' := d_add_dir f
      map_smul' := d_smul_dir f }
    refine ⟨l - ∑ j, (L y a j).comp (symbolLinear g y (a j)), ?_⟩
    intro w
    simp only [spatial, Fin.tail_update_zero, update_self, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.comp_apply]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => hL y a j _)
  | succ j =>
    let X := extend y (v 0)
    have ho := isOpen_extChartAt_source (I := M.model) y
    have hy := mem_extChartAt_source (I := M.model) y
    have hW (k) : VectorFieldOn M _ (W k) := extend_smooth y _
    obtain ⟨l, hl⟩ := fieldD_slot g y h hs ho hy (extend_smooth y (v 0)) hW j
    refine ⟨l, fun w => ?_⟩
    have e := spatial_eval g y h hs ho hy (extend_smooth y (v 0))
      (update_smooth hW j (extend_smooth y w))
    rw [hl _ (extend_smooth y w), update_value] at e
    simp only [W, extend_self] at e
    have eq : Fin.cons (v 0) (update a j w) = update v j.succ w := by
      funext i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, update_of_ne (Ne.symm (Fin.succ_ne_zero j))]
      | succ k =>
        by_cases hj : k = j
        · subst k; simp
        · simp [a, Fin.tail_def, hj]
    rw [← eq]
    exact e

theorem joint_jet {F : ℝ → Form M r} (hi : Convex ℝ I) (hj : JointForm I F)
    (hl : ∀ s ∈ I, SlotLinear (F s)) (k : ℕ) :
    JointForm I (fun s => jet g (F s) k) ∧ ∀ s ∈ I, SlotLinear (jet g (F s) k) := by
  induction k with
  | zero => exact ⟨hj,hl⟩
  | succ k ih =>
    exact ⟨joint_spatial g hi ih.1 ih.2,
      fun s hs => spatial_linear g (ih.2 s hs) (ih.1.slice hs)⟩

theorem jet_time {F : ℝ → Form M r} {D : Form M r} (hi : Convex ℝ I)
    (ht : t ∈ I) (hj : JointForm I F) (hl : ∀ s ∈ I, SlotLinear (F s))
    (hd : ∀ y v, HasDerivWithinAt (fun s => F s y v) (D y v) I t) (k : ℕ) :
    ∀ y v, HasDerivWithinAt (fun s => jet g (F s) k y v) (jet g D k y v) I t := by
  induction k with
  | zero => exact hd
  | succ k ih =>
    exact fun y => spatial_time g y hi ht (joint_jet g hi hj hl k).1 ih

theorem metric_linear : SlotLinear (metricForm g) := by
  intro y v i
  fin_cases i
  · exact ⟨g.g y (v 1), fun w => by simpa [metricForm, Function.update] using g.symm y w (v 1)⟩
  · exact ⟨g.g y (v 0), fun w => by simp [metricForm, Function.update]⟩

theorem metric_jet_time (hi : Convex ℝ I) (ht : t ∈ I) (hf : IsFlow G I) (k : ℕ) :
    ∀ y v, HasDerivWithinAt (fun s => jet g (metricForm (G s)) k y v)
      (jet g (velocityForm (G t)) k y v) I t :=
  jet_time g (F := fun s => metricForm (G s)) hi ht
    (fun U ho V hV => hf.1 U ho _ _ (hV 0) (hV 1))
    (fun s _ => metric_linear (G s)) (fun y w => hf.2 t ht y (w 0) (w 1)) k

theorem delta_symm (p v : Tangent M x) : delta b g x p v = delta b g x v p := by
  unfold delta
  rw [coordinate_symmetry g x p v, coordinate_symmetry b x p v]

theorem difference_linear : SlotLinear (difference b g) := by
  intro y v i
  let L (z w : Tangent M y) := (b.g y w).comp (symbolLinear g y z - symbolLinear b y z)
  have e (z w u) : L z w u = b.g y (delta b g y u z) w := b.symm y _ _
  fin_cases i
  · refine ⟨L (v 1) (v 2), fun u => ?_⟩
    rw [e]
    simp [difference, delta, update]
  · refine ⟨L (v 0) (v 2), fun u => ?_⟩
    rw [e, delta_symm]
    simp [difference, delta, update]
  · refine ⟨b.g y (delta b g y (v 0) (v 1)), fun u => ?_⟩
    simp [difference, delta, update]

theorem delta_field (ho : IsOpen U) (hx : x ∈ U) {Y : TangentField M}
    (hy : VectorFieldOn M U Y) (u : Tangent M x) :
    delta b g x u (Y x) = leviCivita g Y x u - leviCivita b Y x u := by
  have hz (k : RiemannianMetric M) := torsionFree M k _
    (ho.inter (isOpen_extChartAt_source (I := M.model) x)) _ _
    ((extend_smooth x u).mono Set.inter_subset_right)
    (hy.mono Set.inter_subset_left) x ⟨hx, mem_extChartAt_source x⟩
  simp only [nabla, extend_self] at hz
  rw [delta_symm, delta]
  rw [sub_eq_iff_eq_add.mp (hz g), sub_eq_iff_eq_add.mp (hz b), add_sub_add_left_eq_sub]

theorem joint_connection_pair (hi : Convex ℝ I) (hg : SmoothMetrics G I)
    {Y Z : TangentField M} (ho : IsOpen U) (hx : VectorFieldOn M U X)
    (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => g.g p.2 (nabla (G p.1) X Y p.2) (Z p.2)) (I ×ˢ U) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro q _
  let a := q.2
  let V := U ∩ (extChartAt M.model a).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source a)
  refine ⟨Set.univ ×ˢ (extChartAt M.model a).source,
    isOpen_univ.prod (isOpen_extChartAt_source a), ⟨Set.mem_univ _, mem_extChartAt_source a⟩, ?_⟩
  let A := fun (p : ℝ × M) => nabla (G p.1) X Y p.2
  let f := fun i (p : ℝ × M) => coframe a i p.2 (A p) * g.g p.2 (coordField a i p.2) (Z p.2)
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p => ∑ i, f i p) (I ×ˢ V) := by
    intro p hp
    refine ContMDiffWithinAt.sum fun i _ => ?_
    have hc := ConnectionTimeDerivative.connectionSmooth hi hg ho hx hy a i
    have he : VectorFieldOn M V (coordField a i) :=
      (extend_smooth a _).mono Set.inter_subset_right
    have hb : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => g.g p.2 (coordField a i p.2) (Z p.2)) (I ×ˢ V) :=
      (g.smooth V hv _ _ he (hz.mono Set.inter_subset_left)).comp contMDiffOn_snd (fun _ h => h.2)
    exact (hc p hp).mul (hb p hp)
  apply (hs.mono (fun p h => ⟨h.1.1,h.1.2,h.2.2⟩)).congr
  intro p hp
  change g.g p.2 (A p) (Z p.2) = _
  conv_lhs => rw [← coframe_span hp.2.2 (A p)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, f]

theorem joint_difference (hi : Convex ℝ I) (hg : SmoothMetrics G I) :
    JointForm I (fun s => difference g (G s)) := by
  intro U ho V hV
  have h₁ := joint_connection_pair g hi hg ho (hV 0) (hV 1) (hV 2)
  have h₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => g.g p.2 (nabla g (V 0) (V 1) p.2) (V 2 p.2)) (I ×ˢ U) :=
    (g.smooth U ho _ _ (nabla_smooth g ho (hV 0) (hV 1)) (hV 2)).comp
      contMDiffOn_snd (fun _ h => h.2)
  apply (h₁.sub h₂).congr
  intro p hp
  change g.g p.2 (delta g (G p.1) p.2 (V 0 p.2) (V 1 p.2)) (V 2 p.2) = _
  rw [delta_field _ _ ho hp.2 (hV 1), map_sub, LinearMap.sub_apply]
  rfl

theorem difference_jet_time (hi : Convex ℝ I) (ht : t ∈ I) (hf : IsFlow G I) (k : ℕ) :
    ∀ y v, HasDerivWithinAt (fun s => jet g (difference g (G s)) k y v)
      (jet g (rateForm g (G t)) k y v) I t :=
  jet_time g hi ht (joint_difference g hi hf.1) (fun s _ => difference_linear (G s))
    (fun y => difference_rate y hi hf ht) k

theorem fixed_jet_of_rates (hi : Convex ℝ I) (hl : ∀ s ∈ I, ∀ u ∈ I, |u-s| ≤ L)
    (hf : IsFlow G I) (ha : a ∈ I) (k : ℕ)
    (hb : ∀ s ∈ I, Bound (G a) (jet (G a) (rateForm (G a) (G s)) k) B) :
    ∀ t ∈ I, Bound (G a) (jet (G a) (difference (G a) (G t)) k) (|B| * |L|) :=
  fun _ ht => connection_jet_bound k hi (hl a ha _ ht) ha ht
    (fun _ hs => difference_jet_time (G a) hi hs hf k) hb

theorem fixed_metric_of_velocity (hi : Convex ℝ I)
    (hl : ∀ s ∈ I, ∀ u ∈ I, |u-s| ≤ L) (hf : IsFlow G I) (hk : Controls G I K)
    (ha : a ∈ I) (k : ℕ) {H : ℕ → ℝ}
    (hb : TimeBounds (G a) I (fun s => jet (G a) (velocityForm (G s)) k) H) :
    TimeBounds (G a) I (fun s => jet (G a) (metricForm (G s)) k)
      (Nat.casesOn · (if k = 0 then factor M.dim L (K 0) else |H 0| * |L|) H) := by
  apply time_prepend hb _ (fun _ ht => metric_jet_time _ hi ht hf k)
  intro s hs
  cases k with
  | zero => exact (fixed_base hi hl hf hk ha hs).1
  | succ k =>
    obtain ⟨D,h0,hD⟩ := hb
    have hv (u) (hu : u ∈ I) : Bound (G a) (jet (G a) (velocityForm (G u)) (k+1)) (H 0) := by
      have h := (hD 0 u hu).1
      rw [h0] at h
      exact h
    exact integrated_bound (T := fun u => jet (G a) (metricForm (G u)) (k+1))
      (D := fun u => jet (G a) (velocityForm (G u)) (k+1)) hi (hl a ha s hs) ha hs
      (by rw [metric_initial]; exact fun _ _ => rfl)
      (fun _ hu => metric_jet_time _ hi hu hf _) hv

theorem smooth_spatial (h : SlotLinear T) (hs : SmoothForm T) : SmoothForm (spatial g T) := by
  intro U ho W hW
  let V : Fin r → TangentField M := Fin.tail W
  have hV (i) : VectorFieldOn M U (V i) := hW i.succ
  let A := fun i => update V i (nabla g (W 0) (V i))
  have hb : ScalarOn M U (fun y => ∑ i, T y (fun j => A i j y)) := by
    intro y hy
    exact ContMDiffWithinAt.sum fun i _ => hs U ho (A i)
      (update_smooth hV i (nabla_smooth g ho (hW 0) (hV i))) y hy
  apply ((directional_smooth ho (hs U ho V hV) (hW 0)).sub hb).congr
  intro y hy
  have e := spatial_eval g y h hs ho hy (hW 0) hV
  have eq : Fin.cons (W 0 y) (fun i => V i y) = (fun j => W j y) := by
    funext j
    cases j using Fin.cases <;> simp [V, Fin.tail_def]
  rw [eq] at e
  simp only [Pi.sub_apply, A, update_value]
  exact e

theorem smooth_jet (h : SlotLinear T) (hs : SmoothForm T) (k : ℕ) :
    SlotLinear (jet g T k) ∧ SmoothForm (jet g T k) := by
  induction k with
  | zero => exact ⟨h, hs⟩
  | succ k ih => exact ⟨spatial_linear g ih.1 ih.2, smooth_spatial g ih.1 ih.2⟩

theorem curvature_linear : SlotLinear (curvatureForm g) := by
  intro y v i
  let R (a c e : Tangent M y) :=
    g.g y (curvature g (extend y a) (extend y c) (extend y e) y)
  have h (a c e f) : R a c e f = rm g y a c e f := rfl
  fin_cases i
  · refine ⟨-R (v 2) (v 3) (v 1), fun w => ?_⟩
    simp [curvatureForm, update, h]
    rw [pair_of_last_skew g (lastSkew g), lastSkew]
  · refine ⟨R (v 2) (v 3) (v 0), fun w => ?_⟩
    simp [curvatureForm, update, h]
    exact pair_of_last_skew g (lastSkew g) _ _ _ _
  · refine ⟨-R (v 0) (v 1) (v 3), fun w => ?_⟩
    simp [curvatureForm, update, h]
    exact lastSkew g _ _ _ _
  · refine ⟨R (v 0) (v 1) (v 2), fun w => ?_⟩
    simp [curvatureForm, update, h]

theorem curvature_smooth_form : SmoothForm (curvatureForm g) := by
  intro U ho V hV
  apply (g.smooth U ho _ _ (curvature_smooth g ho (hV 0) (hV 1) (hV 2)) (hV 3)).congr
  intro y hy
  exact (representsCurvature M g U ho _ _ _ (hV 0) (hV 1) (hV 2) y hy (V 3 y)).symm

/-- Insert trace arguments into the curvature slots after k derivative slots. -/
def insertPair {E : Type} : (k : ℕ) → (Fin (2+k) → E) → E → E → Fin (4+k) → E
  | 0, v, a, c => ![a, v 0, v 1, c]
  | k+1, v, a, c => Fin.cons (v 0) (insertPair k (Fin.tail v) a c)

variable {E F : Type}

theorem insertPair_map (k : ℕ) (v : Fin (2+k) → E) (u z : E) (f : E → F) :
    (fun j => f (insertPair k v u z j)) = insertPair k (fun j => f (v j)) (f u) (f z) := by
  induction k with
  | zero => funext j; fin_cases j <;> rfl
  | succ k ih =>
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [insertPair, Fin.cons_succ]
      exact congrFun (ih (Fin.tail v)) i

theorem insertPair_all (k : ℕ) (v : Fin (2+k) → E) (u z : E) (P : E → Prop)
    (hv : ∀ j, P (v j)) (hu : P u) (hz : P z) : ∀ j, P (insertPair k v u z j) := by
  induction k with
  | zero => intro j; fin_cases j; exact hu; exact hv 0; exact hv 1; exact hz
  | succ k ih =>
    intro j
    cases j using Fin.cases with
    | zero => simpa [insertPair] using hv 0
    | succ i => simpa only [insertPair, Fin.cons_succ] using ih (Fin.tail v) (fun j => hv j.succ) i

theorem insertPair_prod (k : ℕ) (v : Fin (2+k) → E) (u z : E) (f : E → ℝ) :
    (∏ j, f (insertPair k v u z j)) = (∏ j, f (v j)) * f u * f z := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_four, Fin.prod_univ_two]
    change f u * f (v 0) * f (v 1) * f z = _
    ring
  | succ k ih =>
    erw [Fin.prod_univ_succ (n := 4+k), Fin.prod_univ_succ (n := 2+k) (fun j => f (v j))]
    simp only [insertPair, Fin.cons_zero, Fin.cons_succ, ih, Fin.tail]
    ring

theorem insertPair_slots (k : ℕ) (v : Fin (2+k) → E) (u z : E) :
    ∃ i j, (∀ w, insertPair k v w z = update (insertPair k v u z) i w) ∧
      (∀ w, insertPair k v u w = update (insertPair k v u z) j w) := by
  induction k with
  | zero =>
    refine ⟨0,3,?_,?_⟩ <;> intro w <;> funext j <;> fin_cases j <;> rfl
  | succ k ih =>
    obtain ⟨i,j,hi,hj⟩ := ih (Fin.tail v)
    refine ⟨i.succ,j.succ,?_,?_⟩
    · intro w; rw [insertPair, insertPair, hi w, Fin.cons_update]
    · intro w; rw [insertPair, insertPair, hj w, Fin.cons_update]

theorem insertPair_sum (k : ℕ) (v : Fin (2+k) → E) (u z : E) (L : E → E)
    (A : (Fin (4+k) → E) → ℝ) :
    (∑ j, A (update (insertPair k v u z) j (L (insertPair k v u z j)))) =
    A (insertPair k v (L u) z) + A (insertPair k v u (L z)) +
      ∑ j, A (insertPair k (update v j (L (v j))) u z) := by
  induction k with
  | zero =>
    have a : update (insertPair 0 v u z) 0 (L u) = insertPair 0 v (L u) z := by
      funext j; fin_cases j <;> rfl
    have b : update (insertPair 0 v u z) 1 (L (v 0)) = insertPair 0 (update v 0 (L (v 0))) u z := by
      funext j; fin_cases j <;> rfl
    have c : update (insertPair 0 v u z) 2 (L (v 1)) = insertPair 0 (update v 1 (L (v 1))) u z := by
      funext j; fin_cases j <;> rfl
    have d' : update (insertPair 0 v u z) 3 (L z) = insertPair 0 v u (L z) := by
      funext j; fin_cases j <;> rfl
    rw [Fin.sum_univ_four, Fin.sum_univ_two, ← a, ← b, ← c, ← d']
    simp only [insertPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  | succ k ih =>
    erw [Fin.sum_univ_succ (n := 4+k), Fin.sum_univ_succ (n := 2+k)]
    have e := ih (Fin.tail v) (fun w => A (Fin.cons (v 0) w))
    simp only [insertPair, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
      Fin.tail_update_zero, update_self, Fin.tail_update_succ, ← Fin.cons_update,
      update_of_ne (Ne.symm (Fin.succ_ne_zero _))]
    rw [e]
    simp only [Fin.tail]
    ring

theorem pair_bilinear {k : ℕ} {R : Form M (4+k)} (hr : SlotLinear R)
    (V : Fin (2+k) → TangentField M) :
    ∃ H : BilinearField M, ∀ y u z, H y u z = R y (insertPair k (fun j => V j y) u z) := by
  have h₁ (y : M) (z : Tangent M y) : ∃ l : Cotangent M y,
      ∀ u, R y (insertPair k (fun j => V j y) u z) = l u := by
    obtain ⟨i,_,hi,_⟩ := insertPair_slots k (fun j => V j y) 0 z
    obtain ⟨l,hl⟩ := hr y (insertPair k (fun j => V j y) 0 z) i
    exact ⟨l, fun u => (congrArg (R y) (hi u)).trans (hl u)⟩
  have h₂ (y : M) (u : Tangent M y) : ∃ l : Cotangent M y,
      ∀ z, R y (insertPair k (fun j => V j y) u z) = l z := by
    obtain ⟨_,j,_,hj⟩ := insertPair_slots k (fun j => V j y) u 0
    obtain ⟨l,hl⟩ := hr y (insertPair k (fun j => V j y) u 0) j
    exact ⟨l, fun z => (congrArg (R y) (hj z)).trans (hl z)⟩
  choose l hl using h₁
  choose m hm using h₂
  refine ⟨fun y => { toFun := m y, map_add' := ?_, map_smul' := ?_ }, fun y u z => (hm y u z).symm⟩
  · intro u w
    ext z
    rw [LinearMap.add_apply, ← hm, ← hm, ← hm, hl, hl, hl, map_add]
  · intro c u
    ext z
    rw [LinearMap.smul_apply, ← hm, ← hm, hl, hl, map_smul]
    rfl

theorem trace_sum {n : ℕ} (f : Fin n → Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u z => ∑ i, f i u z) = ∑ i, traceMetric g x (f i) := by
  simp only [traceMetric, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i : Fin n => _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

def tracePair {k : ℕ} (R : Form M (4+k)) : Form M (2+k) := fun y v =>
  traceMetric g y fun u z => R y (insertPair k v u z)

theorem tracePair_bound {k : ℕ} {R : Form M (4+k)} (hr : SlotLinear R)
    (hb : Bound g R B) : Bound g (tracePair g (k := k) R) (M.dim * |B|) := by
  intro y v
  obtain ⟨e, he⟩ := frame_dual g y
  obtain ⟨H, hH⟩ := pair_bilinear hr (fun i => extend y (v i))
  have tr := frame_trace g y H e he
  simp only [hH, extend_self] at tr
  unfold tracePair
  rw [tr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin M.dim, |B| * ∏ j, size g y (v j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hu : size g y (e i) = 1 := by simp [size, ← he, Module.Basis.coord_apply]
      have h := hb y (insertPair k v (e i) (e i))
      rw [insertPair_prod, hu, mul_one, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    _ = _ := by simp [mul_assoc]

theorem tracePair_spatial {k : ℕ} {R : Form M (4+k)} (hr : SlotLinear R)
    (hs : SmoothForm R) :
    spatial g (tracePair g R) = tracePair g (k := k+1) (spatial g R) := by
  funext y w
  let v : Fin (2+k) → Tangent M y := Fin.tail w
  let V := fun i => extend y (v i)
  obtain ⟨H, hH⟩ := pair_bilinear hr V
  have ho := isOpen_extChartAt_source (I := M.model) y
  have hy := mem_extChartAt_source (I := M.model) y
  have hb : bilinearOn (extChartAt M.model y).source H := by
    intro U hu sub X Z hx hz
    apply (hs U hu _ (insertPair_all k V X Z (VectorFieldOn M U)
      (fun i => (extend_smooth y _).mono sub) hx hz)).congr
    intro a _
    rw [hH, insertPair_map k V X Z (fun W => W a)]
  have e := contraction_derivative g H ho hy hb (w 0)
  have eq : (fun a => tracePair g R a (fun i => V i a)) = contraction g H := by
    funext a
    simp only [tracePair, contraction, hH]
  let L := fun p => leviCivita g (extend y p) y (w 0)
  change d (fun a => tracePair g R a (fun i => V i a)) y (w 0) -
    (∑ i, tracePair g R y (update v i (L (v i)))) =
      traceMetric g y (fun u z => spatial g R y (Fin.cons (w 0) (insertPair k v u z)))
  rw [eq, e]
  unfold tracePair
  rw [← trace_sum g y (fun i u z => R y (insertPair k (update v i (L (v i))) u z)),
    ← trace_sub]
  apply congrArg (traceMetric g y)
  funext u z
  simp only [bilinearD, hH, V, extend_self, spatial, Fin.cons_zero, Fin.tail_cons]
  rw [insertPair_sum k v u z L (R y)]
  simp_rw [insertPair_map k v u z (fun p => extend y p _)]
  simp only [L, ← sub_sub]

def ricciTensor : Form M 2 := fun y v => ricci g y (v 0) (v 1)

theorem ricci_jet (k : ℕ) :
    jet g (ricciTensor g) k = tracePair g (jet g (curvatureForm g) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hl, hs⟩ := smooth_jet g (curvature_linear g) (curvature_smooth_form g) k
    rw [jet, jet, ih]
    exact tracePair_spatial g hl hs

theorem ricci_jet_bound (k : ℕ) (h : Bound g (jet g (curvatureForm g) k) B) :
    Bound g (jet g (ricciTensor g) k) (M.dim * |B|) := by
  rw [ricci_jet]
  exact tracePair_bound g (smooth_jet g (curvature_linear g) (curvature_smooth_form g) k).1 h

theorem jet_scale (T : Form M r) (c : ℝ) (k : ℕ) :
    jet g (fun y v => c * T y v) k = fun y v => c * jet g T k y v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [jet, jet, ih]
    funext y v
    simp only [spatial, MetricVariation.d_scale, ← Finset.mul_sum, mul_sub]

theorem moving_velocity_jet (k : ℕ) (h : Bound g (jet g (curvatureForm g) k) B) :
    Bound g (jet g (velocityForm g) k) (2 * (M.dim * |B|)) := by
  change Bound g (jet g (fun y v => -2 * ricciTensor g y v) k) _
  rw [jet_scale]
  intro y v
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (ricci_jet_bound g k h y v) (by norm_num)

theorem moving_velocity_fixed_norm (hi : Convex ℝ I)
    (hl : ∀ s ∈ I, ∀ u ∈ I, |u-s| ≤ L) (hf : IsFlow G I) (hk : Controls G I K)
    (ha : a ∈ I) (ht : t ∈ I) (k : ℕ) :
    Bound (G a) (jet (G t) (velocityForm (G t)) k)
      (|2 * (M.dim * |K k|)| * Real.sqrt (factor M.dim L (K 0)) ^ (2+k)) :=
  change_bound _ (compare hi hl hf hk ha ht) (zero_le_one.trans (factor_one _ _ _))
    (moving_velocity_jet _ k (hk t ht k))

/-- A bound at one specified derivative order, with the differentiation
metric separate from the measurement metric. -/
def OrderBound (b g : RiemannianMetric M) {r : ℕ} (T : Form M r) : ℕ → ℝ → Prop
  | 0, C => Bound b T C
  | k+1, C => OrderBound b g (spatial g T) k C

theorem order_iff (k : ℕ) : OrderBound b g T k B ↔ Bound b (jet g T k) B := by
  suffices ∀ j m, OrderBound b g (jet g T j) m B ↔ Bound b (jet g T (j+m)) B by
    exact (this 0 k).trans (Iff.of_eq (congrArg (fun j => Bound b (jet g T j) B) (Nat.zero_add k)))
  intro j m
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [OrderBound, ← show j+1+m = j+m.succ by omega]
    exact ih (j+1)

def permute (e : Equiv.Perm (Fin r)) (T : Form M r) : Form M r :=
  fun y v => T y (v ∘ e)

def liftPerm (e : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r+1)) :=
  ((finSuccEquiv r).trans (Equiv.optionCongr e)).trans (finSuccEquiv r).symm

theorem permute_spatial (e : Equiv.Perm (Fin r)) :
    spatial g (permute e T) = permute (liftPerm e) (spatial g T) := by
  funext y v
  have hz : (v ∘ liftPerm e) 0 = v 0 := by simp [liftPerm]
  have htail : Fin.tail (v ∘ liftPerm e) = Fin.tail v ∘ e := by
    funext i
    simp [liftPerm, Fin.tail_def]
  simp only [permute, spatial, hz, htail]
  congr 1
  rw [← Equiv.sum_comp e (fun i => T y (update (Fin.tail v) i
    (leviCivita g (extend y (Fin.tail v i)) y (v 0)) ∘ e))]
  exact Finset.sum_congr rfl fun i _ => congrArg (T y)
    (update_comp_eq_of_injective _ e.injective i _)

theorem permute_bound (e : Equiv.Perm (Fin r)) (k : ℕ) (h : OrderBound b g T k B) :
    OrderBound b g (permute e T) k B := by
  induction k generalizing r with
  | zero =>
    intro y v
    have hh := h y (v ∘ e)
    unfold permute
    simpa only [← Function.comp_apply (f := v) (g := e)] using
      (hh.trans_eq (congrArg (B * ·) (Equiv.prod_comp e (fun i => size b y (v i)))))
  | succ k ih =>
    rw [OrderBound, permute_spatial]
    exact ih (liftPerm e) h

theorem permute_smooth (e : Equiv.Perm (Fin r)) (h : SmoothForm T) :
    SmoothForm (permute e T) :=
  fun U ho V hV => h U ho (V ∘ e) (fun i => hV _)

theorem permute_linear (e : Equiv.Perm (Fin r)) (h : SlotLinear T) :
    SlotLinear (permute e T) := by
  intro y v i
  obtain ⟨j,rfl⟩ := e.surjective i
  obtain ⟨l,hl⟩ := h y (v ∘ e) j
  exact ⟨l, fun w => (congrArg (T y) (update_comp_eq_of_injective v e.injective j w)).trans
    (hl w)⟩

variable {S : Form M r}

theorem sub_smooth (h : SmoothForm T) (h' : SmoothForm S) : SmoothForm (T - S) :=
  fun U ho V hV => (h U ho V hV).sub (h' U ho V hV)

theorem sub_linear (h : SlotLinear T) (h' : SlotLinear S) : SlotLinear (T - S) := by
  intro y v i
  obtain ⟨l,hl⟩ := h y v i
  obtain ⟨m,hm⟩ := h' y v i
  exact ⟨l-m, fun w => congrArg₂ (· - ·) (hl w) (hm w)⟩

theorem spatial_sub (hs : SmoothForm T) (hs' : SmoothForm S) :
    spatial g (T-S) = spatial g T - spatial g S := by
  funext y v
  have ho := isOpen_extChartAt_source (I := M.model) y
  have hy := mem_extChartAt_source (I := M.model) y
  let V := fun i => extend y (Fin.tail v i)
  have hv (i) : VectorFieldOn M _ (V i) := extend_smooth y _
  have e := d_sub (diff_scalar_on ho hy (hs _ ho V hv))
    (diff_scalar_on ho hy (hs' _ ho V hv)) (v 0)
  simp only [Pi.sub_apply, spatial, Finset.sum_sub_distrib]
  rw [e]
  abel

theorem sub_bound (k : ℕ) (ht : SlotLinear T) (hs : SmoothForm T)
    (ht' : SlotLinear S) (hs' : SmoothForm S)
    (h : OrderBound b g T k B) (h' : OrderBound b g S k C) :
    OrderBound b g (T-S) k (B+C) := by
  induction k generalizing r with
  | zero =>
    intro y v
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (h y v) (h' y v))
  | succ k ih =>
    rw [OrderBound, spatial_sub _ hs hs']
    exact ih (spatial_linear g ht hs) (smooth_spatial g ht hs)
      (spatial_linear g ht' hs') (smooth_spatial g ht' hs') h h'

theorem ricci_linear : SlotLinear (ricciTensor g) := by
  intro y v i
  fin_cases i
  · refine ⟨(ricciForm g y).flip (v 1), fun u => ?_⟩
    simp only [ricciTensor, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  · refine ⟨ricciForm g y (v 0), fun u => ?_⟩
    simp only [ricciTensor, update_self, update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rfl

theorem ricci_smooth_form : SmoothForm (ricciTensor g) :=
  fun U ho V hV => ricciForm_smooth g U ho Set.Subset.rfl _ _ (hV 0) (hV 1)

theorem ricci_spatial (v : Fin 3 → Tangent M x) :
    spatial g (ricciTensor g) x v =
      MetricVariation.cov g (ricci g) x (v 0) (v 1) (v 2) := by
  simp only [spatial, Fin.sum_univ_two, ricciTensor, update_self,
    update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    update_of_ne (by decide : (1 : Fin 2) ≠ 0), ← sub_sub]
  rfl

def cycleThree : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)

theorem rate_as_permutations :
    rateForm g g = permute cycleThree (spatial g (ricciTensor g)) -
      spatial g (ricciTensor g) - permute (Equiv.swap 0 1) (spatial g (ricciTensor g)) := by
  funext y v
  simp only [rate_lower, Pi.sub_apply, permute, ricci_spatial]
  rfl

theorem moving_rate_regular : SlotLinear (rateForm g g) ∧ SmoothForm (rateForm g g) := by
  have hl := spatial_linear g (ricci_linear g) (ricci_smooth_form g)
  have hs := smooth_spatial g (ricci_linear g) (ricci_smooth_form g)
  rw [rate_as_permutations]
  exact ⟨sub_linear (sub_linear (permute_linear _ hl) hl) (permute_linear _ hl),
    sub_smooth (sub_smooth (permute_smooth _ hs) hs) (permute_smooth _ hs)⟩

theorem moving_rate_jet (k : ℕ) (h : Bound g (jet g (curvatureForm g) (k+1)) B) :
    Bound g (jet g (rateForm g g) k) (3 * (M.dim * |B|)) := by
  have hb : OrderBound g g (spatial g (ricciTensor g)) k (M.dim * |B|) :=
    (order_iff g (k+1)).mpr (ricci_jet_bound g (k+1) h)
  have hl := spatial_linear g (ricci_linear g) (ricci_smooth_form g)
  have hs := smooth_spatial g (ricci_linear g) (ricci_smooth_form g)
  have h₁ := sub_bound g k (permute_linear cycleThree hl) (permute_smooth _ hs)
    hl hs (permute_bound g _ k hb) hb
  have h₂ := sub_bound g k (sub_linear (permute_linear cycleThree hl) hl)
    (sub_smooth (permute_smooth _ hs) hs) (permute_linear (Equiv.swap 0 1) hl)
    (permute_smooth _ hs) h₁ (permute_bound g _ k hb)
  rw [rate_as_permutations, ← order_iff]
  rw [show 3 * (M.dim * |B|) = (M.dim * |B| + M.dim * |B|) + M.dim * |B| by ring]
  exact h₂

/-- The vector-valued connection velocity before lowering the output. -/
def rateVector (y : M) (u v : Tangent M y) :=
  sharp g y fun w => MetricVariation.cov g (ricci g) y w u v -
    MetricVariation.cov g (ricci g) y u v w - MetricVariation.cov g (ricci g) y v u w

theorem rateVector_smooth (ho : IsOpen U) {Y : TangentField M}
    (hx : VectorFieldOn M U X) (hy : VectorFieldOn M U Y) :
    VectorFieldOn M U (fun y => rateVector g y (X y) (Y y)) := by
  apply smooth_of_metric g ho
  intro A ha sub Z hz
  have h : ∀ j, VectorFieldOn M A (![X,Y,Z] j) := by
    intro j
    fin_cases j
    · exact hx.mono sub
    · exact hy.mono sub
    · exact hz
  apply ((moving_rate_regular g).2 A ha _ h).congr
  intro y _
  exact g.symm y _ _

def rateVectorD (b g : RiemannianMetric M) (y : M) (p u v : Tangent M y) :=
  leviCivita b (fun z => rateVector g z (extend y u z) (extend y v z)) y p -
    rateVector g y (leviCivita b (extend y u) y p) v -
    rateVector g y u (leviCivita b (extend y v) y p)

theorem rateVectorD_pair (p u v z : Tangent M x) :
    g.g x (rateVectorD b g x p u v) z =
    spatial b (rateForm g g) x ![p,u,v,z] -
      spatial b (metricForm g) x ![p,rateVector g x u v,z] := by
  let W : TangentField M := fun y => rateVector g y (extend x u y) (extend x v y)
  have hw : W x = rateVector g x u v := by simp only [W, extend_self]
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hs := rateVector_smooth g ho (extend_smooth x u) (extend_smooth x v)
  let V : Fin 2 → TangentField M := ![W, extend x z]
  have hv : ∀ j, VectorFieldOn M (extChartAt M.model x).source (V j) := by
    intro j; fin_cases j
    · exact hs
    · exact extend_smooth x z
  have hm : SmoothForm (metricForm g) := fun A ha F hf => g.smooth A ha _ _ (hf 0) (hf 1)
  have e := spatial_eval b x (metric_linear g) hm ho hx (extend_smooth x p) hv
  change spatial b (metricForm g) x (Fin.cons (extend x p x) (fun i => V i x)) =
    d (fun y => g.g y (W y) (extend x z y)) x (extend x p x) - _ at e
  have ev : (fun i => V i x) = ![rateVector g x u v,z] := by
    funext j; fin_cases j
    · exact hw
    · exact extend_self x _
  rw [ev, extend_self, Fin.sum_univ_two] at e
  change spatial b (metricForm g) x ![p,rateVector g x u v,z] =
    d (fun y => g.g y (W y) (extend x z y)) x p -
      (g.g x (leviCivita b W x (extend x p x)) z +
      g.g x (rateVector g x u v) (leviCivita b (extend x z) x (extend x p x))) at e
  rw [extend_self] at e
  rw [e]
  unfold rateVectorD
  rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  conv_rhs => lhs; unfold spatial; dsimp only; rw [Fin.sum_univ_three]
  change g.g x (leviCivita b W x p) z - _ - _ =
    (d (fun y => g.g y (W y) (extend x z y)) x p -
      (g.g x (rateVector g x (leviCivita b (extend x u) x p) v) z +
        g.g x (rateVector g x u (leviCivita b (extend x v) x p)) z +
        g.g x (rateVector g x u v) (leviCivita b (extend x z) x p))) - _
  abel

theorem rateVectorD_lower (v : Fin 4 → Tangent M x) :
    spatial b (rateForm b g) x v =
      b.g x (rateVectorD b g x (v 0) (v 1) (v 2)) (v 3) := by
  let W : TangentField M := fun y => rateVector g y (extend x (v 1) y) (extend x (v 2) y)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hw : VectorFieldOn M _ W := rateVector_smooth g ho (extend_smooth x _) (extend_smooth x _)
  have he := compatible M b _ ho _ _ _ (extend_smooth x (v 0)) hw (extend_smooth x (v 3)) x hx
  have hw' : W x = rateVector g x (v 1) (v 2) := by simp only [W, extend_self]
  simp only [nabla, extend_self, hw'] at he
  unfold spatial rateVectorD
  dsimp only
  rw [Fin.sum_univ_three, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  change d (fun y => b.g y (W y) (extend x (v 3) y)) x (v 0) -
    (b.g x (rateVector g x (leviCivita b (extend x (v 1)) x (v 0)) (v 2)) (v 3) +
     b.g x (rateVector g x (v 1) (leviCivita b (extend x (v 2)) x (v 0))) (v 3) +
     b.g x (rateVector g x (v 1) (v 2)) (leviCivita b (extend x (v 3)) x (v 0))) =
    b.g x (leviCivita b W x (v 0)) (v 3) - _ - _
  rw [he]
  abel

theorem raised_size (hc : Comparable b g C) (hC : 0 ≤ C) (z : Tangent M x) :
    size b x (sharp g x (b.g x z)) ≤ C * size b x z := by
  let W := sharp g x (b.g x z)
  have hn : 0 ≤ size b x z := Real.sqrt_nonneg _
  by_cases hz : W = 0
  · change size b x W ≤ _
    rw [hz, size, map_zero, Real.sqrt_zero]
    exact mul_nonneg hC hn
  have hp : 0 < size b x W := Real.sqrt_pos.mpr (b.positive x W hz)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  calc
    _ = b.g x W W := Real.mul_self_sqrt (metric_nonneg b x W)
    _ ≤ C * g.g x W W := (hc x W).2
    _ = C * b.g x z W := congrArg (C * ·) (metricDual M g x (b.g x z) W)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (metric_pair b x z W)) hC

theorem rateVector_bound (h : Bound b (rateForm b g) B) (u v : Tangent M x) :
    size b x (rateVector g x u v) ≤ |B| * (size b x u * size b x v) := by
  apply vector_bound b x (by unfold size; positivity)
  intro z
  have he := h x ![u,v,z]
  rw [Fin.prod_univ_three] at he
  change |b.g x (rateVector g x u v) z| ≤ B * (size b x u * size b x v * size b x z) at he
  rw [mul_assoc |B|]
  exact he.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by unfold size; positivity))

theorem fixed_rate_spatial {A D : ℝ} (hc : Comparable b g C) (hC : 0 ≤ C)
    (ha : Bound b (spatial b (rateForm g g)) A)
    (hd : Bound b (spatial b (metricForm g)) D)
    (hb : Bound b (rateForm b g) B) :
    Bound b (spatial b (rateForm b g)) (|A| * C + |D| * C * |B|) := by
  intro y v
  let W := sharp g y (b.g y (v 3))
  have hw : size b y W ≤ C * size b y (v 3) := raised_size g y hc hC _
  rw [rateVectorD_lower, b.symm, ← metricDual M g, rateVectorD_pair, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · have h := slot_bound y ha v 3 W hw
    have e : update v 3 W = ![v 0,v 1,v 2,W] := by funext j; fin_cases j <;> rfl
    rw [e] at h
    exact h
  · have h := hd y ![v 0, rateVector g y (v 1) (v 2), W]
    rw [Fin.prod_univ_three] at h
    refine h.trans ?_
    rw [Fin.prod_univ_four]
    change D * (size b y (v 0) * size b y (rateVector g y (v 1) (v 2)) * size b y W) ≤ _
    calc
      _ ≤ |D| * (size b y (v 0) * (|B| * (size b y (v 1) * size b y (v 2))) *
        (C * size b y (v 3))) := by
          have hv := rateVector_bound g y hb (v 1) (v 2)
          exact mul_le_mul (le_abs_self _) (mul_le_mul
            (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)) hw
            (Real.sqrt_nonneg _) (by unfold size; positivity)) (by unfold size; positivity)
            (abs_nonneg _)
      _ = _ := by ring

def firstRateConstant (n : ℕ) (l : ℝ) (k : ℕ → ℝ) :=
  let c := factor n l (k 0)
  let a₀ := connectionConstant n l k
  let b₀ := |3 * (n * |k 1|)| * Real.sqrt c ^ 3
  let b₁ := |3 * (n * |k 2|)| * Real.sqrt c ^ 4
  abs (b₁ + (3 : ℕ) * |b₀| * |a₀|) * c + abs (0 + (2 : ℕ) * |c| * |a₀|) * c * |b₀|

theorem first_rate (hi : Convex ℝ I) (hl : ∀ s ∈ I, ∀ u ∈ I, |u-s| ≤ L)
    (hf : IsFlow G I) (hk : Controls G I K) (ha : a ∈ I) (ht : t ∈ I) :
    Bound (G a) (spatial (G a) (rateForm (G a) (G t))) (firstRateConstant M.dim L K) := by
  have hc := compare hi hl hf hk ha ht
  have hC := zero_le_one.trans (factor_one M.dim L (K 0))
  have h0 := moving_rate_bound (G t) (hk t ht 1)
  have h1 : Bound (G t) (spatial (G t) (rateForm (G t) (G t)))
      (3 * (M.dim * |K 2|)) := moving_rate_jet (G t) 1 (hk t ht 2)
  have h := spatial_change_bound (G t) (moving_rate_regular (G t)).1.sub
    (fixed_connection hi hl hf hk ha ht)
    (change_bound (G t) hc hC h0) (change_bound (G t) hc hC h1)
  exact fixed_rate_spatial (G t) hc hC h (fixed_first hi hl hf hk ha ht).1
    (rate_transfer (G t) hc hC h0)

theorem first_connection (hi : Convex ℝ I) (hl : ∀ s ∈ I, ∀ u ∈ I, |u-s| ≤ L)
    (hf : IsFlow G I) (hk : Controls G I K) (ha : a ∈ I) (ht : t ∈ I) :
    Bound (G a) (jet (G a) (difference (G a) (G t)) 1)
      (|firstRateConstant M.dim L K| * |L|) :=
  fixed_jet_of_rates hi hl hf ha 1 (fun _ hs => first_rate hi hl hf hk ha hs) t ht


/-! Tensor products and fixed contractions. A partition records which free
arguments belong to each factor, so that a fresh differentiation argument
can go to either side of the product rule. -/
structure Partition (m n r : ℕ) where
  left : Fin m → Fin r
  right : Fin n → Fin r
  linj : Injective left
  rinj : Injective right
  sep : ∀ i j, left i ≠ right j
  cover : ∀ k, (∃ i, left i = k) ∨ (∃ j, right j = k)

variable {m n : ℕ}

namespace Partition

def equiv (p : Partition m n r) : Fin m ⊕ Fin n ≃ Fin r :=
  Equiv.ofBijective (Sum.elim p.left p.right) (by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (p.linj h)
      · exact (p.sep i j h).elim
      · exact (p.sep j i h.symm).elim
      · exact congrArg Sum.inr (p.rinj h)
    · intro k
      rcases p.cover k with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr j,rfl⟩)

def flip (p : Partition m n r) : Partition n m r :=
  ⟨p.right,p.left,p.rinj,p.linj,fun i j => (p.sep j i).symm,fun k => (p.cover k).symm⟩

def grow (p : Partition m n r) : Partition (m+1) n (r+1) where
  left := Fin.cons 0 (fun i => (p.left i).succ)
  right j := (p.right j).succ
  linj := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [p.linj.eq_iff, Ne.symm (Fin.succ_ne_zero _)]
  rinj := Fin.succ_injective _ |>.comp p.rinj
  sep := by
    intro i j
    cases i using Fin.cases <;> simp [p.sep, Ne.symm]
  cover := by
    intro k
    cases k using Fin.cases with
    | zero => exact .inl ⟨0,rfl⟩
    | succ k =>
      rcases p.cover k with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact .inl ⟨i.succ, by simp⟩
      · exact .inr ⟨j,rfl⟩

theorem sum (p : Partition m n r) (f : Fin r → ℝ) :
    (∑ j, f j) = (∑ i, f (p.left i)) + ∑ i, f (p.right i) := by
  rw [← Equiv.sum_comp p.equiv f, Fintype.sum_sum_type]
  rfl

theorem prod (p : Partition m n r) (f : Fin r → ℝ) :
    (∏ j, f j) = (∏ i, f (p.left i)) * ∏ i, f (p.right i) := by
  rw [← Equiv.prod_comp p.equiv f, Fintype.prod_sum_type]
  rfl

def tensor (p : Partition m n r) (A : Form M m) (D : Form M n) : Form M r :=
  fun y v => A y (v ∘ p.left) * D y (v ∘ p.right)

variable (p : Partition m n r) {A : Form M m} {D : Form M n}

theorem linear (ha : SlotLinear A) (hd : SlotLinear D) : SlotLinear (p.tensor A D) := by
  intro y v k
  rcases p.cover k with ⟨i,rfl⟩|⟨j,rfl⟩
  · obtain ⟨l,hl⟩ := ha y (v ∘ p.left) i
    refine ⟨D y (v ∘ p.right) • l, fun w => ?_⟩
    rw [tensor, update_comp_eq_of_injective v p.linj, hl,
      update_comp_eq_of_forall_ne v w (fun j => (p.sep i j).symm), mul_comm]
    rfl
  · obtain ⟨l,hl⟩ := hd y (v ∘ p.right) j
    refine ⟨A y (v ∘ p.left) • l, fun w => ?_⟩
    rw [tensor, update_comp_eq_of_injective v p.rinj, hl,
      update_comp_eq_of_forall_ne v w (fun i => p.sep i j)]
    rfl

theorem smooth (ha : SmoothForm A) (hd : SmoothForm D) : SmoothForm (p.tensor A D) :=
  fun U ho V hv => (ha U ho (V ∘ p.left) (fun i => hv _)).mul
    (hd U ho (V ∘ p.right) (fun i => hv _))

theorem bound (ha : Bound b A B) (hd : Bound b D C) : Bound b (p.tensor A D) (B*C) := by
  intro y v
  rw [tensor, abs_mul, p.prod, mul_mul_mul_comm]
  exact mul_le_mul (ha y _) (hd y _) (abs_nonneg _) ((abs_nonneg _).trans (ha y _))

theorem leibniz (ha : SmoothForm A) (hd : SmoothForm D) :
    spatial g (p.tensor A D) =
      p.grow.tensor (spatial g A) D + p.flip.grow.flip.tensor A (spatial g D) := by
  funext y w
  let v := Fin.tail w
  let L := fun u => leviCivita g (extend y u) y (w 0)
  let F := fun z => A z (fun i => extend y (v (p.left i)) z)
  let H := fun z => D z (fun i => extend y (v (p.right i)) z)
  have ho := isOpen_extChartAt_source (I := M.model) y
  have hy := mem_extChartAt_source (I := M.model) y
  have hf : DiffScalar y F := diff_scalar_on ho hy (ha _ ho _ (fun _ => extend_smooth y _))
  have hh : DiffScalar y H := diff_scalar_on ho hy (hd _ ho _ (fun _ => extend_smooth y _))
  have h₁ : F y = A y (v ∘ p.left) := by simp only [F, extend_self]; rfl
  have h₂ : H y = D y (v ∘ p.right) := by simp only [H, extend_self]; rfl
  have el (i) : p.tensor A D y (update v (p.left i) (L (v (p.left i)))) =
      A y (update (v ∘ p.left) i (L (v (p.left i)))) * D y (v ∘ p.right) := by
    rw [tensor, update_comp_eq_of_injective v p.linj,
      update_comp_eq_of_forall_ne v _ (fun j => (p.sep i j).symm)]
  have er (j) : p.tensor A D y (update v (p.right j) (L (v (p.right j)))) =
      A y (v ∘ p.left) * D y (update (v ∘ p.right) j (L (v (p.right j)))) := by
    rw [tensor, update_comp_eq_of_injective v p.rinj,
      update_comp_eq_of_forall_ne v _ (fun i => p.sep i j)]
  change d (fun z => F z * H z) y (w 0) - (∑ i, p.tensor A D y (update v i (L (v i)))) =
    (d F y (w 0) - ∑ i, A y (update (v ∘ p.left) i (L (v (p.left i))))) * D y (v ∘ p.right) +
    A y (v ∘ p.left) * (d H y (w 0) - ∑ j, D y (update (v ∘ p.right) j (L (v (p.right j)))))
  rw [d_mul hf hh, h₁, h₂, p.sum]
  simp only [el, er, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end Partition

def prepend (u z : E) (v : Fin r → E) : Fin (r+2) → E := Fin.cons u (Fin.cons z v)

theorem prepend_map (u z : E) (v : Fin r → E) (f : E → F) :
    (fun i => f (prepend u z v i)) = prepend (f u) (f z) (fun i => f (v i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem prepend_all (u z : E) (v : Fin r → E) (P : E → Prop)
    (hu : P u) (hz : P z) (hv : ∀ i, P (v i)) : ∀ j, P (prepend u z v j) := by
  intro j
  cases j using Fin.cases with
  | zero => exact hu
  | succ j =>
    cases j using Fin.cases with
    | zero => exact hz
    | succ i => exact hv i

variable {R : Form M (r+2)}
def contract (R : Form M (r+2)) : Form M r := fun y v =>
  traceMetric g y fun u z => R y (prepend u z v)

theorem contract_linear (hr : SlotLinear R) : SlotLinear (contract g R) := by
  intro y v i
  choose l hl using hr
  let e := basis y
  let a := (gram g y e)⁻¹
  refine ⟨∑ j, ∑ k, a j k • l y (prepend (e j) (e k) v) i.succ.succ, ?_⟩
  intro w
  simp only [contract, traceMetric, prepend, Fin.cons_update, hl, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem front_bilinear (hr : SlotLinear R) (V : Fin r → TangentField M) :
    ∃ H : BilinearField M, ∀ y u z, H y u z = R y (prepend u z (fun j => V j y)) := by
  choose l hl using hr
  let a := fun (y : M) (z : Tangent M y) => l y (prepend 0 z (fun j => V j y)) 0
  let c := fun (y : M) (u : Tangent M y) => l y (prepend u 0 (fun j => V j y)) (Fin.succ 0)
  have ha (y : M) (u z : Tangent M y) : a y z u = R y (prepend u z (fun j => V j y)) := by
    simp only [a, ← hl, prepend, Fin.update_cons_zero]
  have hc (y : M) (u z : Tangent M y) : c y u z = R y (prepend u z (fun j => V j y)) := by
    simp only [c, ← hl, prepend, ← Fin.cons_update, Fin.update_cons_zero]
  refine ⟨fun y => { toFun := c y, map_add' := ?_, map_smul' := ?_ }, hc⟩
  · intro u w
    ext z
    rw [LinearMap.add_apply, hc, hc, hc, ← ha, ← ha, ← ha, map_add]
  · intro t u
    ext z
    rw [LinearMap.smul_apply, hc, hc, ← ha, ← ha, map_smul]
    rfl

theorem front_smooth (hs : SmoothForm R) (hV : ∀ i, VectorFieldOn M U (V i))
    {H : BilinearField M} (he : ∀ y u z, H y u z = R y (prepend u z (fun j => V j y))) :
    bilinearOn U H := by
  intro A ho sub X Z hx hz
  apply (hs A ho _ (prepend_all X Z V (VectorFieldOn M A) hx hz
    (fun i => (hV i).mono sub))).congr
  intro y _
  rw [he, prepend_map X Z V (fun W => W y)]

theorem contract_smooth (hr : SlotLinear R) (hs : SmoothForm R) : SmoothForm (contract g R) := by
  intro U ho V hv
  obtain ⟨H,he⟩ := front_bilinear hr V
  apply (contraction_smooth g H ho (front_smooth hs hv he)).congr
  intro y _
  simp only [contraction, he, contract]

theorem contract_bound (hr : SlotLinear R) (hb : Bound g R B) :
    Bound g (contract g R) (M.dim * |B|) := by
  intro y v
  obtain ⟨e, he⟩ := frame_dual g y
  obtain ⟨H,hH⟩ := front_bilinear hr (fun j => extend y (v j))
  have h := frame_trace g y H e he
  simp only [hH, extend_self] at h
  rw [contract, h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin M.dim, |B| * ∏ j, size g y (v j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hu : size g y (e i) = 1 := by simp [size, ← he, Module.Basis.coord_apply]
      have hp := hb y (prepend (e i) (e i) v)
      simp only [prepend, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hu, one_mul] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    _ = _ := by simp [mul_assoc]

def shiftThree (r : ℕ) : Equiv.Perm (Fin (r+3)) :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

theorem shiftThree_apply (u z p : E) (v : Fin r → E) :
    prepend u z (Fin.cons p v) ∘ shiftThree r = Fin.cons p (prepend u z v) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        have ha : j.succ.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
        have hb : j.succ.succ.succ ≠ 2 := fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h))
        rw [comp_apply, shiftThree, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _) ha, Equiv.swap_apply_of_ne_of_ne ha hb]
        rfl

theorem spatial_contract (hr : SlotLinear R) (hs : SmoothForm R) :
    spatial g (contract g R) = contract g (permute (shiftThree r) (spatial g R)) := by
  funext y w
  let v := Fin.tail w
  let V := fun i => extend y (v i)
  obtain ⟨H,hH⟩ := front_bilinear hr V
  have ho := isOpen_extChartAt_source (I := M.model) y
  have hy := mem_extChartAt_source (I := M.model) y
  have e := contraction_derivative g H ho hy
    (front_smooth hs (fun i => extend_smooth y (v i)) hH) (w 0)
  have eq : (fun a => contract g R a (fun i => V i a)) = contraction g H := by
    funext a
    simp only [contract, contraction, hH]
  let L := fun p => leviCivita g (extend y p) y (w 0)
  change d (fun a => contract g R a (fun i => V i a)) y (w 0) -
    (∑ i, contract g R y (update v i (L (v i)))) =
      traceMetric g y (fun u z => spatial g R y (prepend u z w ∘ shiftThree r))
  rw [eq, e]
  unfold contract
  rw [← trace_sum g y (fun i u z => R y (prepend u z (update v i (L (v i))))), ← trace_sub]
  apply congrArg (traceMetric g y)
  funext u z
  have ew : prepend u z w ∘ shiftThree r = Fin.cons (w 0) (prepend u z v) := by
    simpa only [v, Fin.cons_self_tail] using shiftThree_apply u z (w 0) (Fin.tail w)
  rw [ew]
  simp only [bilinearD, hH, V, extend_self, spatial, Fin.cons_zero, Fin.tail_cons]
  simp_rw [prepend_map u z v (fun p => extend y p _)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [prepend, Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update,
    Fin.update_cons_zero, L, ← sub_sub]

/-- Data over which a single estimate must hold, including the time
at which the estimate is tested. -/
structure Sample (n : ℕ) (L : ℝ) (K : ℕ → ℝ) where
  M : Manifold
  dim : M.dim = n
  G : ℝ → RiemannianMetric M
  I : Set ℝ
  hi : Convex ℝ I
  hl : ∀ s ∈ I, ∀ t ∈ I, |t-s| ≤ L
  hf : IsFlow G I
  hk : Controls G I K
  a : ℝ
  ha : a ∈ I
  t : ℝ
  ht : t ∈ I

section Family
variable {d₀ k j : ℕ}

def Sample.base (s : Sample d₀ L K) := s.G s.a
def Sample.now (s : Sample d₀ L K) := s.G s.t

abbrev Family (d₀ : ℕ) (L : ℝ) (K : ℕ → ℝ) (r : ℕ) :=
  ∀ s : Sample d₀ L K, Form s.M r


def fixedD (A : Family d₀ L K r) : Family d₀ L K (r+1) := fun s => spatial s.base (A s)
def movingD (A : Family d₀ L K r) : Family d₀ L K (r+1) := fun s => spatial s.now (A s)

structure Regular (A : Family d₀ L K r) : Prop where
  lin : ∀ s, SlotLinear (A s)
  sm : ∀ s, SmoothForm (A s)

def Uniform (A : Family d₀ L K r) := ∃ C : ℝ, ∀ s, Bound s.base (A s) C

structure Controlled (k : ℕ) (A : Family d₀ L K r) : Prop extends Regular A where
  est : ∀ j ≤ k, ∃ C : ℝ, ∀ s, OrderBound s.base s.base (A s) j C

variable {A D : Family d₀ L K r}

theorem Regular.fixed (h : Regular A) : Regular (fixedD A) :=
  ⟨fun s => spatial_linear _ (h.lin s) (h.sm s), fun s => smooth_spatial _ (h.lin s) (h.sm s)⟩

theorem Controlled.mono (h : Controlled k A) (hj : j ≤ k) : Controlled j A :=
  ⟨h.toRegular, fun i hi => h.est i (hi.trans hj)⟩

theorem Controlled.zero (h : Controlled k A) : Uniform A := h.est 0 (Nat.zero_le _)

theorem Controlled.fixed (h : Controlled (k+1) A) : Controlled k (fixedD A) :=
  ⟨h.toRegular.fixed, fun j hj => h.est (j+1) (Nat.succ_le_succ hj)⟩

theorem Regular.start (h : Regular A) (hz : Uniform A) : Controlled 0 A := by
  refine ⟨h, fun j hj => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hj
  exact hz

theorem Controlled.step (h : Controlled k A) (h' : Controlled k (fixedD A)) :
    Controlled (k+1) A := by
  refine ⟨h.toRegular, fun j hj => ?_⟩
  cases j with
  | zero => exact h.zero
  | succ j => exact h'.est j (Nat.le_of_succ_le_succ hj)

theorem Controlled.sub (h : Controlled k A) (h' : Controlled k D) : Controlled k (A-D) := by
  refine ⟨⟨fun s => sub_linear (h.lin s) (h'.lin s),
    fun s => sub_smooth (h.sm s) (h'.sm s)⟩, fun j hj => ?_⟩
  obtain ⟨a,ha⟩ := h.est j hj
  obtain ⟨c,hc⟩ := h'.est j hj
  exact ⟨a+c, fun s => sub_bound _ j (h.lin s) (h.sm s) (h'.lin s) (h'.sm s) (ha s) (hc s)⟩

theorem controlled_zero : Controlled k (0 : Family d₀ L K r) := by
  refine ⟨⟨fun s y v i => ⟨0, fun w => rfl⟩, fun _ _ _ _ _ => contMDiffOn_const⟩, ?_⟩
  intro j _
  refine ⟨0, fun s => (order_iff _ _).mpr ?_⟩
  change Bound s.base (jet s.base (0 : Form s.M r) j) 0
  rw [jet_zero]
  intro y v
  simp

theorem Controlled.neg (h : Controlled k A) : Controlled k (-A) := by
  simpa only [zero_sub] using (controlled_zero (k := k)).sub h

theorem Controlled.add (h : Controlled k A) (h' : Controlled k D) : Controlled k (A+D) := by
  simpa only [sub_neg_eq_add] using h.sub h'.neg

theorem controlled_sum {ι : Type} [Fintype ι] (P : ι → Family d₀ L K r) (h : ∀ i, Controlled k (P i)) :
    Controlled k (∑ i, P i) := by
  classical
  suffices ∀ u : Finset ι, Controlled k (∑ i ∈ u, P i) from this _
  intro u
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact controlled_zero
  | insert i u hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Controlled.perm (h : Controlled k A) (e : Equiv.Perm (Fin r)) :
    Controlled k (fun s => permute e (A s)) := by
  refine ⟨⟨fun s => permute_linear _ (h.lin s), fun s => permute_smooth _ (h.sm s)⟩, ?_⟩
  intro j hj
  obtain ⟨a,ha⟩ := h.est j hj
  exact ⟨a, fun s => permute_bound _ e j (ha s)⟩

theorem controlled_tensor (p : Partition m n r) {Q : Family d₀ L K m} {W : Family d₀ L K n}
    (h : Controlled k Q) (h' : Controlled k W) :
    Controlled k (fun s => p.tensor (Q s) (W s)) := by
  induction k generalizing m n r with
  | zero =>
    obtain ⟨a,ha⟩ := h.zero
    obtain ⟨c,hc⟩ := h'.zero
    exact Regular.start ⟨fun s => p.linear (h.lin s) (h'.lin s),
      fun s => p.smooth (h.sm s) (h'.sm s)⟩ ⟨a*c, fun s => p.bound (ha s) (hc s)⟩
  | succ k ih =>
    have h₀ := h.mono (Nat.le_succ k)
    have h₁ := h'.mono (Nat.le_succ k)
    apply (ih p h₀ h₁).step
    have e : fixedD (fun s => p.tensor (Q s) (W s)) =
        (fun s => p.grow.tensor (fixedD Q s) (W s)) +
        (fun s => p.flip.grow.flip.tensor (Q s) (fixedD W s)) := by
      funext s
      exact p.leibniz s.base (h.sm s) (h'.sm s)
    rw [e]
    exact (ih _ h.fixed h₁).add (ih _ h₀ h'.fixed)

theorem controlled_contract {Q : Family d₀ L K (r+2)} (h : Controlled k Q) :
    Controlled k (fun s => contract s.base (Q s)) := by
  induction k generalizing r with
  | zero =>
    obtain ⟨a,ha⟩ := h.zero
    refine Regular.start ⟨fun s => contract_linear _ (h.lin s),
      fun s => contract_smooth _ (h.lin s) (h.sm s)⟩ ⟨d₀ * |a|, fun s => ?_⟩
    have e := contract_bound s.base (h.lin s) (ha s)
    rw [s.dim] at e
    exact e
  | succ k ih =>
    apply (ih (h.mono (Nat.le_succ k))).step
    have e : fixedD (fun s => contract s.base (Q s)) =
        fun s => contract s.base (permute (shiftThree r) (fixedD Q s)) := by
      funext s
      exact spatial_contract s.base (h.lin s) (h.sm s)
    rw [e]
    exact ih (h.fixed.perm (shiftThree r))

def Partition.trivial (r : ℕ) : Partition 0 r r :=
  ⟨Fin.elim0, id, fun i => i.elim0, injective_id, fun i => i.elim0,
    fun k => .inr ⟨k,rfl⟩⟩

def Partition.three (r : ℕ) : Partition 3 r (r+3) :=
  (Partition.trivial r).grow.grow.grow

def insertForm (b : RiemannianMetric M) (C : Form M 3) (A : Form M r) (i : Fin r) :
    Form M (r+1) := fun y v =>
  A y (update (Fin.tail v) i (sharp b y (fun z => C y ![v 0, v i.succ,z])))

theorem insertForm_eq (Q : Form M 3) (i : Fin r) (h : SlotLinear T) :
    insertForm g Q T i = contract g (permute (Equiv.swap 0 i.succ.succ.succ)
      ((Partition.three r).tensor (permute cycleThree Q) T)) := by
  funext y v
  let e := Equiv.swap (0 : Fin (r+3)) i.succ.succ.succ
  let w := fun (u z : Tangent M y) => prepend u z v ∘ e
  have h₁ (u z : Tangent M y) : w u z ∘ (Partition.three r).left ∘ cycleThree =
      ![v 0, v i.succ,z] := by
    have he₀ : e 0 = i.succ.succ.succ := Equiv.swap_apply_left .. 
    have he₁ : e 1 = 1 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero (0 : Fin (r+2)))
      (fun h' => Fin.succ_ne_zero _ (Fin.succ_injective _ h'.symm))
    have he₂ : e 2 = 2 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero (Fin.succ (0 : Fin (r+1))))
      (fun h' => Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h'.symm)))
    funext j
    fin_cases j
    · change prepend u z v (e 2) = v 0
      rw [he₂]; rfl
    · change prepend u z v (e 0) = v i.succ
      rw [he₀]; rfl
    · change prepend u z v (e 1) = z
      rw [he₁]; rfl
  have h₂ (u z : Tangent M y) : w u z ∘ (Partition.three r).right =
      update (Fin.tail v) i u := by
    funext j
    change prepend u z v (e j.succ.succ.succ) = _
    by_cases he : j = i
    · subst j; rw [update_self, show e i.succ.succ.succ = 0 from Equiv.swap_apply_right ..]; rfl
    · rw [update_of_ne he, show e j.succ.succ.succ = j.succ.succ.succ from
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using he)]
      rfl
  obtain ⟨l,hl⟩ := h y (Fin.tail v) i
  rw [insertForm, hl, contract]
  change _ = traceMetric g y (fun u z =>
    Q y (w u z ∘ (Partition.three r).left ∘ cycleThree) * T y (w u z ∘ (Partition.three r).right))
  simp only [h₁, h₂, hl, traceMetric, sharp, map_sum, map_smul, smul_eq_mul, mul_assoc]

theorem controlled_insert {Q : Family d₀ L K 3} (hq : Controlled k Q) (ha : Controlled k A) (i : Fin r) :
    Controlled k (fun s => insertForm s.base (Q s) (A s) i) := by
  simp_rw [fun s => insertForm_eq s.base (Q s) i (ha.lin s)]
  exact controlled_contract ((controlled_tensor (Partition.three r) (hq.perm cycleThree) ha).perm _)

theorem sharp_metric (v : Tangent M x) : sharp g x (g.g x v) = v := by
  apply metric_ext g
  intro i
  rw [sharp_basis, g.symm x v]

def gap (s : Sample d₀ L K) : Form s.M 3 := difference s.base s.now
def met (s : Sample d₀ L K) : Form s.M 2 := metricForm s.now

theorem fixedD_eq (h : Regular A) : fixedD A = movingD A +
    ∑ i, (fun s => insertForm s.base (gap s) (A s) i) := by
  funext s y v
  rw [fixedD, spatial_difference s.now y (h.lin s).sub]
  simp only [Pi.add_apply, Finset.sum_apply, movingD]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = A s y (update (Fin.tail v) i (sharp s.base y
    (s.base.g y (delta s.base s.now y (v 0) (Fin.tail v i)))))
  rw [sharp_metric]

def MovingBounds (A : Family d₀ L K r) : Prop :=
  Regular A ∧ ∀ j, ∃ C : ℝ, ∀ s, OrderBound s.base s.now (A s) j C

theorem MovingBounds.next (h : MovingBounds A) : MovingBounds (movingD A) :=
  ⟨⟨fun s => spatial_linear _ (h.1.lin s) (h.1.sm s),
    fun s => smooth_spatial _ (h.1.lin s) (h.1.sm s)⟩, fun j => h.2 (j+1)⟩

theorem MovingBounds.change (h : MovingBounds A)
    (hg : ∀ j < k, Controlled j (gap (d₀ := d₀) (L := L) (K := K))) :
    Controlled k A := by
  induction k generalizing r with
  | zero => exact h.1.start (h.2 0)
  | succ k ih =>
    have h₀ := ih h (fun j hj => hg j (Nat.lt_succ_of_lt hj))
    apply h₀.step
    rw [fixedD_eq h.1]
    exact (ih h.next (fun j hj => hg j (Nat.lt_succ_of_lt hj))).add
      (controlled_sum _ (fun i => controlled_insert (hg k (Nat.lt_succ_self _)) h₀ i))

/-- The inverse metric with both arguments lowered by b. -/
def dualChange (b g : RiemannianMetric M) (y : M) (u : Tangent M y) :=
  sharp g y (b.g y u)

def inverseForm (b g : RiemannianMetric M) : Form M 2 := fun y v =>
  b.g y (v 0) (dualChange b g y (v 1))

theorem dual_pair (u v : Tangent M x) :
    g.g x u (dualChange b g x v) = b.g x v u := metricDual M g x _ _

theorem inverse_symm (u v : Tangent M x) :
    b.g x u (dualChange b g x v) = b.g x v (dualChange b g x u) := by
  rw [← dual_pair g, g.symm, dual_pair]

theorem dual_smooth (ho : IsOpen U) (h : VectorFieldOn M U X) :
    VectorFieldOn M U (fun y => dualChange b g y (X y)) := by
  apply smooth_of_metric g ho
  intro A ha sub Z hz
  apply (b.smooth A ha _ _ (h.mono sub) hz).congr
  intro y _
  exact dual_pair g y _ _

theorem inverse_linear : SlotLinear (inverseForm b g) := by
  intro y v i
  fin_cases i
  · refine ⟨b.g y (dualChange b g y (v 1)), fun w => ?_⟩
    change b.g y w (dualChange b g y (v 1)) = _
    exact b.symm y _ _
  · refine ⟨b.g y (dualChange b g y (v 0)), fun w => ?_⟩
    change b.g y (v 0) (dualChange b g y w) = _
    rw [inverse_symm, b.symm]

theorem inverse_smooth : SmoothForm (inverseForm b g) :=
  fun A ho V hv => b.smooth A ho _ _ (hv 0) (dual_smooth g ho (hv 1))

theorem inverse_bound (hc : Comparable b g C) (hC : 0 ≤ C) :
    Bound b (inverseForm b g) C := by
  intro y v
  rw [Fin.prod_univ_two, mul_left_comm]
  exact (metric_pair b y _ _).trans (mul_le_mul_of_nonneg_left
    (raised_size g y hc hC _) (Real.sqrt_nonneg _))

theorem inverse_spatial (p u v : Tangent M x) :
    spatial b (inverseForm b g) x ![p,u,v] =
      -(b.g x v (delta b g x p (dualChange b g x u)) +
        b.g x u (delta b g x p (dualChange b g x v))) := by
  let W := fun (w : Tangent M x) (y : M) => dualChange b g y (extend x w y)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hw (w) : VectorFieldOn M _ (W w) := dual_smooth g ho (extend_smooth x w)
  have e (w) := extend_smooth x w
  have h₁ := compatible M b _ ho _ _ _ (e p) (e u) (hw v) x hx
  have h₂ := compatible M b _ ho _ _ _ (e p) (e v) (hw u) x hx
  have h₃ := compatible M g _ ho _ _ _ (e p) (hw u) (hw v) x hx
  have eq : (fun y => b.g y (extend x v y) (W u y)) =
      (fun y => b.g y (extend x u y) (W v y)) :=
    funext fun y => inverse_symm g y _ _
  have eq' : (fun y => g.g y (W u y) (W v y)) =
      (fun y => b.g y (extend x v y) (W u y)) :=
    funext fun y => dual_pair g y _ _
  rw [eq', eq, g.symm x (W u x)] at h₃
  rw [eq] at h₂
  have hpair (w) (z : Tangent M x) : g.g x z (W w x) = b.g x w z := by
    unfold W
    rw [dual_pair, extend_self]
  simp only [nabla, extend_self, hpair] at h₁ h₂ h₃
  have hdelta (w) : delta b g x p (dualChange b g x w) =
      leviCivita g (W w) x p - leviCivita b (W w) x p := by
    have he := delta_field g x (b := b) ho hx (hw w) p
    rw [show W w x = dualChange b g x w by simp [W, extend_self]] at he
    exact he
  unfold spatial
  dsimp only
  rw [Fin.sum_univ_two]
  change d (fun y => b.g y (extend x u y) (W v y)) x p -
    (b.g x (leviCivita b (extend x u) x p) (dualChange b g x v) +
      b.g x u (dualChange b g x (leviCivita b (extend x v) x p))) = _
  rw [inverse_symm g x u, hdelta, hdelta, map_sub, map_sub]
  have he (w) : W w x = dualChange b g x w := by simp [W, extend_self]
  rw [he] at h₁ h₂
  linear_combination h₁ + h₂ - h₃

def reverseLast : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem adjoint_delta (p u v : Tangent M x) :
    b.g x (sharp b x (fun w => b.g x (delta b g x p w) u)) v =
      b.g x u (delta b g x p v) := by
  let l := (b.g x u).comp (symbolLinear g x p - symbolLinear b x p)
  have e (w) : b.g x (delta b g x p w) u = l w := by
    rw [b.symm, delta_symm]
    rfl
  simp_rw [e]
  rw [b.symm, metricDual M, delta_symm]
  rfl

theorem inverse_formula : spatial b (inverseForm b g) =
    -(insertForm b (permute reverseLast (difference b g)) (inverseForm b g) 0 +
      insertForm b (permute reverseLast (difference b g)) (inverseForm b g) 1) := by
  funext y w
  have hw : w = ![w 0,w 1,w 2] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [hw, inverse_spatial]
  let P (u : Tangent M y) := sharp b y (fun z => b.g y (delta b g y (w 0) z) u)
  change _ = -(b.g y (P (w 1)) (dualChange b g y (w 2)) +
    b.g y (w 1) (dualChange b g y (P (w 2))))
  rw [inverse_symm g y (w 1) (P _)]
  unfold P
  rw [adjoint_delta, adjoint_delta, add_comm]

theorem rate_insert : rateForm b g = insertForm b (rateForm g g) (inverseForm b g) 0 := by
  funext y w
  let U := rateVector g y (w 0) (w 1)
  change b.g y U (w 2) = b.g y (sharp b y (g.g y U)) (dualChange b g y (w 2))
  rw [b.symm y (sharp _ _ _), metricDual M, dual_pair, b.symm y U]

def invMet (s : Sample d₀ L K) := inverseForm s.base s.now
def rate (s : Sample d₀ L K) := rateForm s.base s.now
def movingRate (s : Sample d₀ L K) := rateForm s.now s.now
def ric (s : Sample d₀ L K) := ricciTensor s.now

theorem Sample.comparison (s : Sample d₀ L K) :
    Comparable s.base s.now (factor d₀ L (K 0)) := by
  have h := compare s.hi s.hl s.hf s.hk s.ha s.ht
  rw [s.dim] at h
  exact h

theorem controlled_inverse
    (hg : ∀ j < k, Controlled j (@gap K L d₀)) :
    Controlled k (@invMet K L d₀) := by
  induction k with
  | zero =>
    exact Regular.start ⟨fun s => inverse_linear _, fun s => inverse_smooth _⟩
      ⟨factor d₀ L (K 0), fun s => inverse_bound _ s.comparison
        (zero_le_one.trans (factor_one _ _ _))⟩
  | succ k ih =>
    have h := ih (fun j hj => hg j (Nat.lt_succ_of_lt hj))
    have hv := (hg k (Nat.lt_succ_self _)).perm reverseLast
    apply h.step
    have e : fixedD (@invMet K L d₀) =
        -((fun s => insertForm s.base (permute reverseLast (gap s)) (invMet s) 0) +
          (fun s => insertForm s.base (permute reverseLast (gap s)) (invMet s) 1)) :=
      funext fun s => inverse_formula s.now
    rw [e]
    exact ((controlled_insert hv h 0).add (controlled_insert hv h 1)).neg

theorem moving_of_est (h : Regular A) (f : ℕ → ℝ)
    (hb : ∀ (s : Sample d₀ L K) (j : ℕ), Bound s.now (jet s.now (A s) j) (f j)) :
    MovingBounds A := by
  refine ⟨h, fun j => ⟨|f j| * Real.sqrt (factor d₀ L (K 0)) ^ (r+j), fun s => ?_⟩⟩
  rw [order_iff]
  exact change_bound s.now s.comparison (zero_le_one.trans (factor_one _ _ _)) (hb s j)

theorem moving_rate_all : MovingBounds (@movingRate K L d₀) := by
  apply moving_of_est ⟨fun s => (moving_rate_regular _).1, fun s => (moving_rate_regular _).2⟩
    (fun j => 3 * (d₀ * |K (j+1)|))
  intro s j
  have h := moving_rate_jet s.now j (s.hk s.t s.ht (j+1))
  rw [s.dim] at h
  exact h

theorem controlled_rate (hg : ∀ j < k, Controlled j (@gap K L d₀)) :
    Controlled k (@rate K L d₀) := by
  have e : @rate K L d₀ = fun s => insertForm s.base (movingRate s) (invMet s) 0 :=
    funext fun s => rate_insert s.now
  rw [e]
  exact controlled_insert (moving_rate_all.change hg) (controlled_inverse hg) 0

def Sample.atTime (s : Sample d₀ L K) (u : ℝ) (hu : u ∈ s.I) : Sample d₀ L K :=
  {s with t := u, ht := hu}

theorem regular_gap : Regular (@gap K L d₀) :=
  ⟨fun s => difference_linear _, fun s => (joint_difference s.base s.hi s.hf.1).slice s.ht⟩

theorem controlled_gap (k : ℕ) : Controlled k (@gap K L d₀) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hr := controlled_rate ih
    refine ⟨regular_gap, fun j hj => ?_⟩
    obtain ⟨c,hc⟩ := hr.est j hj
    refine ⟨|c| * |L|, fun s => (order_iff s.base j).mpr ?_⟩
    exact fixed_jet_of_rates s.hi s.hl s.hf s.ha j
      (fun u hu => (order_iff s.base j).mp (hc (s.atTime u hu))) s.t s.ht

theorem controlled_ric (k : ℕ) : Controlled k (@ric K L d₀) := by
  refine MovingBounds.change ?_ (fun j _ => controlled_gap j)
  apply moving_of_est ⟨fun s => ricci_linear _, fun s => ricci_smooth_form _⟩
    (fun j => d₀ * |K j|)
  intro s j
  have h := ricci_jet_bound s.now j (s.hk s.t s.ht j)
  rw [s.dim] at h
  exact h

theorem controlled_metric (k : ℕ) : Controlled k (@met K L d₀) := by
  refine MovingBounds.change ?_ (fun j _ => controlled_gap j)
  apply moving_of_est ⟨fun s => metric_linear _, fun s U ho V hv =>
    s.now.smooth U ho _ _ (hv 0) (hv 1)⟩ (fun j => if j = 0 then 1 else 0)
  intro s j
  cases j with
  | zero => exact metric_bound _
  | succ j =>
    rw [metric_initial]
    intro y v
    simp

/-- The part of the curvature change before antisymmetrizing u and v. -/
def curvTerm (b g : RiemannianMetric M) : Form M 4 :=
  spatial b (difference b g) - insertForm b (difference b g) (difference b g) 1

theorem delta_add (p u v : Tangent M x) :
    delta b g x p (u+v) = delta b g x p u + delta b g x p v := by
  have h := map_add (symbolLinear g x p - symbolLinear b x p) u v
  rw [delta_symm g x p (u+v), delta_symm g x p u, delta_symm g x p v]
  exact h

theorem delta_sub (p u v : Tangent M x) :
    delta b g x (u-v) p = delta b g x u p - delta b g x v p :=
  map_sub (symbolLinear g x p - symbolLinear b x p) u v

theorem curvTerm_eq {Y Z W : TangentField M} (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hW : VectorFieldOn M U W) (hs : SmoothForm (difference b g)) :
    curvTerm b g x ![X x,Y x,Z x,W x] =
      b.g x (nabla b X (nabla g Y Z - nabla b Y Z) x -
        delta b g x (nabla b X Y x) (Z x) -
        delta b g x (Y x) (nabla g X Z x)) (W x) := by
  let V : Fin 3 → TangentField M := ![Y,Z,W]
  have hv : ∀ i, VectorFieldOn M U (V i) := by
    intro i; fin_cases i
    · exact hY
    · exact hZ
    · exact hW
  have eq := spatial_eval b x (difference_linear g) hs ho hx hX hv
  have hA : VectorFieldOn M U (nabla g Y Z - nabla b Y Z) :=
    (nabla_smooth g ho hY hZ).sub_section (nabla_smooth b ho hY hZ)
  have he : (fun y => difference b g y (fun j => V j y)) =ᶠ[𝓝 x]
      (fun y => b.g y ((nabla g Y Z - nabla b Y Z) y) (W y)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    change b.g y (delta b g y (Y y) (Z y)) (W y) = _
    rw [delta_field g y ho hy hZ]
    rfl
  have hc := compatible M b _ ho _ _ _ hX hA hW x hx
  unfold fieldD at eq
  rw [d_congr he, hc, Fin.sum_univ_three] at eq
  have hvx : (fun i => V i x) = ![Y x,Z x,W x] := by funext i; fin_cases i <;> rfl
  rw [hvx] at eq
  have hi : insertForm b (difference b g) (difference b g) 1 x ![X x,Y x,Z x,W x] =
      b.g x (delta b g x (Y x) (delta b g x (X x) (Z x))) (W x) := by
    change b.g x (delta b g x (Y x) (sharp b x (b.g x (delta b g x (X x) (Z x))))) (W x) = _
    rw [sharp_metric]
  rw [curvTerm, Pi.sub_apply, Pi.sub_apply, hi]
  change spatial b (difference b g) x (Fin.cons (X x) ![Y x,Z x,W x]) - _ = _
  rw [eq]
  have eX : nabla g X Z x = nabla b X Z x + delta b g x (X x) (Z x) := by
    rw [delta_field g x ho hx hZ]
    exact (add_sub_cancel _ _).symm
  have eY : (nabla g Y Z - nabla b Y Z) x = delta b g x (Y x) (Z x) :=
    (delta_field g x ho hx hZ _).symm
  rw [eY, eX, delta_add]
  simp only [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply]
  change _ + _ - (b.g x (delta b g x (nabla b X Y x) (Z x)) (W x) +
    b.g x (delta b g x (Y x) (nabla b X Z x)) (W x) +
    b.g x (delta b g x (Y x) (Z x)) (nabla b X W x)) - _ = _
  abel

theorem curvature_change {Y Z W : TangentField M} (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (hW : VectorFieldOn M U W) (hs : SmoothForm (difference b g)) :
    b.g x (curvature g X Y Z x) (W x) = b.g x (curvature b X Y Z x) (W x) +
      (curvTerm b g x ![X x,Y x,Z x,W x] - curvTerm b g x ![Y x,X x,Z x,W x]) := by
  have he (L N : TangentField M) (hn : VectorFieldOn M U N) :
      nabla g L N x = delta b g x (L x) (N x) + nabla b L N x := by
    rw [delta_field g x ho hx hn]; exact (sub_add_cancel _ _).symm
  rw [curvTerm_eq g x ho hx hX hY hZ hW hs, curvTerm_eq g x ho hx hY hX hZ hW hs]
  have hd {L N : TangentField M} (hl : VectorFieldOn M U L) (hn : VectorFieldOn M U N) :=
    nabla_sub_right b (diff_of_smooth ho hx hl) (diff_of_smooth ho hx (nabla_smooth g ho hn hZ))
      (diff_of_smooth ho hx (nabla_smooth b ho hn hZ))
  rw [hd hX hY, hd hY hX]
  unfold curvature
  rw [he X _ (nabla_smooth g ho hY hZ), he Y _ (nabla_smooth g ho hX hZ),
    he (bracket X Y) Z hZ, ← torsionFree M b U ho X Y hX hY x hx, delta_sub]
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply]
  abel

def swapFirst : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def lastToSecond : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans (Equiv.swap 1 2)

theorem ricci_change (hs : SmoothForm (difference b g)) :
    ricciTensor g = ricciTensor b + contract b
      (permute lastToSecond (curvTerm b g - permute swapFirst (curvTerm b g))) := by
  funext y v
  let R := fun u => curvature g (extend y u) (extend y (v 0)) (extend y (v 1)) y
  have hc : ricciTensor g y v = traceMetric b y (fun u z => b.g y (R u) z) := by
    change traceMetric g y (fun u z => g.g y (R u) z) = _
    unfold traceMetric
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← coord_inverse g, ← coord_inverse b]
  have he (u z) : b.g y (R u) z = rm b y u (v 0) (v 1) z +
      (curvTerm b g y ![u,v 0,v 1,z] - curvTerm b g y ![v 0,u,v 1,z]) := by
    have hh := curvature_change g y (isOpen_extChartAt_source y) (mem_extChartAt_source y)
      (extend_smooth y u) (extend_smooth y (v 0)) (extend_smooth y (v 1)) (extend_smooth y z) hs
    simp only [extend_self] at hh
    exact hh
  rw [hc]
  change _ = traceMetric b y (fun u z => rm b y u (v 0) (v 1) z) +
    traceMetric b y (fun u z => curvTerm b g y (prepend u z v ∘ lastToSecond) -
      curvTerm b g y ((prepend u z v ∘ lastToSecond) ∘ swapFirst))
  have e (u z : Tangent M y) : prepend u z v ∘ lastToSecond = ![u,v 0,v 1,z] := by
    funext i; fin_cases i <;> rfl
  have e' (u z : Tangent M y) : ![u,v 0,v 1,z] ∘ swapFirst = ![v 0,u,v 1,z] := by
    funext i; fin_cases i <;> rfl
  simp only [e,e',he,traceMetric,mul_add,Finset.sum_add_distrib]

def refRic (s : Sample d₀ L K) := ricciTensor s.base
def term (s : Sample d₀ L K) := curvTerm s.base s.now

theorem ric_family : @ric K L d₀ = @refRic K L d₀ +
    (fun s => contract s.base (permute lastToSecond (term s - permute swapFirst (term s)))) :=
  funext fun s => ricci_change s.now (regular_gap.sm s)

theorem term_family : @term K L d₀ = fixedD (@gap K L d₀) -
    (fun s => insertForm s.base (gap s) (gap s) 1) := rfl

theorem moving_rate_family :
    @movingRate K L d₀ = (fun s => permute cycleThree (movingD ric s)) -
      movingD (@ric K L d₀) - (fun s => permute (Equiv.swap 0 1) (movingD ric s)) :=
  funext fun s => rate_as_permutations _

theorem rate_family : @rate K L d₀ = fun s => insertForm s.base (movingRate s) (invMet s) 0 :=
  funext fun s => rate_insert s.now

open Classical in
def along (A : Family d₀ L K r) (s : Sample d₀ L K) (u : ℝ) : Form s.M r :=
  if hu : u ∈ s.I then A (s.atTime u hu) else 0

theorem along_eq (A : Family d₀ L K r) (s : Sample d₀ L K) (u : ℝ) (hu : u ∈ s.I) :
    along A s u = A (s.atTime u hu) := dite_eq_left hu

theorem along_self (A : Family d₀ L K r) (s : Sample d₀ L K) :
    along A s s.t = A s := along_eq A s s.t s.ht

def Rate (A D : Family d₀ L K r) :=
  ∀ s y v, HasDerivWithinAt (fun u => along A s u y v) (D s y v) s.I s.t

def Times : ℕ → Family d₀ L K r → Prop
  | 0, A => Controlled 0 A
  | k+1, A => Controlled 0 A ∧ ∃ D, Rate A D ∧ Times k D

theorem Times.base (h : Times k A) : Controlled 0 A := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem Times.prev (h : Times (k+1) A) : Times k A := by
  induction k generalizing A with
  | zero => exact h.base
  | succ k ih =>
    obtain ⟨h,D,hd,hD⟩ := h
    exact ⟨h,D,hd,ih hD⟩

theorem Times.sub (h : Times k A) (hd : Times k D) : Times k (A-D) := by
  induction k generalizing A D with
  | zero => exact h.base.sub hd.base
  | succ k ih =>
    obtain ⟨h,Q,hq,hQ⟩ := h
    obtain ⟨hd,W,hw,hW⟩ := hd
    refine ⟨h.sub hd,Q-W,?_,ih hQ hW⟩
    intro s y v
    apply ((hq s y v).sub (hw s y v)).congr_of_mem _ s.ht
    intro u hu
    simp only [Pi.sub_apply, along_eq _ s u hu]
    rfl

theorem times_const (h : Controlled 0 A)
    (hc : ∀ s u (hu : u ∈ s.I), A (s.atTime u hu) = A s) : Times k A := by
  induction k generalizing A with
  | zero => exact h
  | succ k ih =>
    refine ⟨h,0,?_,ih controlled_zero (fun _ _ _ => rfl)⟩
    intro s y v
    apply (hasDerivWithinAt_const s.t s.I (A s y v)).congr_of_mem _ s.ht
    intro u hu
    rw [along_eq A s u hu, hc s u hu]

theorem times_zero : Times k (0 : Family d₀ L K r) :=
  times_const controlled_zero (fun _ _ _ => rfl)

theorem Times.neg (h : Times k A) : Times k (-A) := by
  simpa only [zero_sub] using times_zero.sub h

theorem Times.add (h : Times k A) (hd : Times k D) : Times k (A+D) := by
  simpa only [sub_neg_eq_add] using h.sub hd.neg

theorem Times.perm (h : Times k A) (e : Equiv.Perm (Fin r)) :
    Times k (fun s => permute e (A s)) := by
  induction k generalizing A with
  | zero => exact h.base.perm e
  | succ k ih =>
    obtain ⟨h,Q,hq,hQ⟩ := h
    refine ⟨h.perm e,_,?_,ih hQ⟩
    intro s y v
    apply (hq s y (v ∘ e)).congr_of_mem _ s.ht
    intro u hu
    rw [along_eq _ _ _ hu, along_eq _ _ _ hu]; rfl

theorem times_tensor (p : Partition m n r) {Q : Family d₀ L K m} {W : Family d₀ L K n}
    (h : Times k Q) (h' : Times k W) :
    Times k (fun s => p.tensor (Q s) (W s)) := by
  induction k generalizing Q W with
  | zero => exact controlled_tensor p h.base h'.base
  | succ k ih =>
    have a := h.prev
    have b' := h'.prev
    obtain ⟨h,P,hp,hP⟩ := h
    obtain ⟨h',Z,hz,hZ⟩ := h'
    refine ⟨controlled_tensor p h h',_,?_,(ih hP b').add (ih a hZ)⟩
    intro s y v
    have he := (hp s y (v ∘ p.left)).mul (hz s y (v ∘ p.right))
    rw [along_self, along_self] at he
    apply he.congr_of_mem _ s.ht
    intro u hu
    simp only [Pi.mul_apply, along_eq _ s u hu]
    rfl

theorem times_contract {Q : Family d₀ L K (r+2)} (h : Times k Q) :
    Times k (fun s => contract s.base (Q s)) := by
  induction k generalizing Q with
  | zero => exact controlled_contract h.base
  | succ k ih =>
    obtain ⟨h,P,hp,hP⟩ := h
    refine ⟨controlled_contract h,_,?_,ih hP⟩
    intro s y v
    have he := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
        (hp s y (prepend (basis y i) (basis y j) v)).const_mul
          ((gram s.base y (basis y))⁻¹ i j)
    apply he.congr_of_mem _ s.ht
    intro u hu
    simp only [along_eq _ s u hu]
    rfl

/-- Simultaneous estimates through a finite number of spatial derivatives
with a common number of time derivatives. -/
def Mixed (k : ℕ) {r : ℕ} : ℕ → Family d₀ L K r → Prop
  | 0, A => Times k A
  | j+1, A => Times k A ∧ Mixed k j (fixedD A)

theorem Mixed.base (h : Mixed k j A) : Times k A := by
  cases j with
  | zero => exact h
  | succ j => exact h.1

theorem Mixed.prev (h : Mixed k (j+1) A) : Mixed k j A := by
  induction j generalizing r with
  | zero => exact h.base
  | succ j ih => exact ⟨h.base, ih h.2⟩

theorem Mixed.step (h : Times k A) (h' : Mixed k j (fixedD A)) : Mixed k (j+1) A :=
  ⟨h,h'⟩

theorem Mixed.sub (h : Mixed k j A) (hd : Mixed k j D) : Mixed k j (A-D) := by
  induction j generalizing r with
  | zero => exact h.base.sub hd.base
  | succ j ih =>
    refine Mixed.step (h.base.sub hd.base) ?_
    have e : fixedD (A-D) = fixedD A - fixedD D :=
      funext fun s => spatial_sub s.base (h.base.base.sm s) (hd.base.base.sm s)
    rw [e]
    exact ih h.2 hd.2

theorem mixed_zero : Mixed k j (0 : Family d₀ L K r) := by
  induction j generalizing r with
  | zero => exact times_zero
  | succ j ih =>
    refine Mixed.step times_zero ?_
    rw [show fixedD (0 : Family d₀ L K r) = 0 from funext fun s => spatial_zero _]
    exact ih

theorem Mixed.neg (h : Mixed k j A) : Mixed k j (-A) := by
  simpa only [zero_sub] using mixed_zero.sub h

theorem Mixed.add (h : Mixed k j A) (hd : Mixed k j D) : Mixed k j (A+D) := by
  simpa only [sub_neg_eq_add] using h.sub hd.neg

theorem mixed_sum {ι : Type} [Fintype ι] (P : ι → Family d₀ L K r) (h : ∀ i, Mixed k j (P i)) :
    Mixed k j (∑ i, P i) := by
  classical
  suffices ∀ u : Finset ι, Mixed k j (∑ i ∈ u, P i) from this _
  intro u
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact mixed_zero
  | insert i u hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Mixed.perm (h : Mixed k j A) (e : Equiv.Perm (Fin r)) :
    Mixed k j (fun s => permute e (A s)) := by
  induction j generalizing r with
  | zero => exact h.base.perm e
  | succ j ih =>
    refine Mixed.step (h.base.perm e) ?_
    have eq : fixedD (fun s => permute e (A s)) =
        fun s => permute (liftPerm e) (fixedD A s) := funext fun s => permute_spatial _ _
    rw [eq]
    exact ih h.2 _

theorem mixed_tensor (p : Partition m n r) {Q : Family d₀ L K m} {W : Family d₀ L K n}
    (h : Mixed k j Q) (h' : Mixed k j W) :
    Mixed k j (fun s => p.tensor (Q s) (W s)) := by
  induction j generalizing m n r with
  | zero => exact times_tensor p h.base h'.base
  | succ j ih =>
    refine Mixed.step (times_tensor p h.base h'.base) ?_
    have e : fixedD (fun s => p.tensor (Q s) (W s)) =
        (fun s => p.grow.tensor (fixedD Q s) (W s)) +
        (fun s => p.flip.grow.flip.tensor (Q s) (fixedD W s)) := by
      funext s
      exact p.leibniz s.base (h.base.base.sm s) (h'.base.base.sm s)
    rw [e]
    exact (ih _ h.2 h'.prev).add (ih _ h.prev h'.2)

theorem mixed_contract {Q : Family d₀ L K (r+2)} (h : Mixed k j Q) :
    Mixed k j (fun s => contract s.base (Q s)) := by
  induction j generalizing r with
  | zero => exact times_contract h.base
  | succ j ih =>
    refine Mixed.step (times_contract h.base) ?_
    have e : fixedD (fun s => contract s.base (Q s)) =
        fun s => contract s.base (permute (shiftThree r) (fixedD Q s)) := by
      funext s
      exact spatial_contract s.base (h.base.base.lin s) (h.base.base.sm s)
    rw [e]
    exact ih (Mixed.perm h.2 (shiftThree r))

theorem mixed_insert {Q : Family d₀ L K 3} (hq : Mixed k j Q) (ha : Mixed k j A) (i : Fin r) :
    Mixed k j (fun s => insertForm s.base (Q s) (A s) i) := by
  simp_rw [fun s => insertForm_eq s.base (Q s) i (ha.base.base.lin s)]
  exact mixed_contract ((mixed_tensor (Partition.three r) (hq.perm cycleThree) ha).perm _)

def jets (A : Family d₀ L K r) (j : ℕ) : Family d₀ L K (r+j) :=
  fun s => jet s.base (A s) j

theorem mixed_iff : (∀ j, Mixed k j A) ↔ ∀ i, Times k (jets A i) := by
  constructor
  · intro h i
    have e : ∀ i j, Mixed k j (jets A i) := by
      intro l
      induction l with
      | zero => exact h
      | succ l ih => exact fun j => (ih (j+1)).2
    exact e i 0
  · intro h j
    suffices ∀ i, Mixed k j (jets A i) from this 0
    induction j with
    | zero => exact h
    | succ j ih => exact fun i => Mixed.step (h i) (ih (i+1))

theorem Controlled.jets_base (h : Controlled j A) : Controlled 0 (jets A j) := by
  obtain ⟨c,hc⟩ := h.est j le_rfl
  exact Regular.start ⟨fun s => (smooth_jet s.base (h.lin s) (h.sm s) j).1,
    fun s => (smooth_jet s.base (h.lin s) (h.sm s) j).2⟩
    ⟨c, fun s => (order_iff _ j).mp (hc s)⟩

theorem linear_trace (l : Cotangent M x) (f : Tangent M x → ℝ) :
    traceMetric g x (fun u z => l u * f z) = l (sharp g x f) := by
  simp only [traceMetric, sharp, map_sum, map_smul, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

def composeTwo (A B : Form M 2) : Form M 2 := fun y v =>
  traceMetric g y fun u z => A y ![v 0,u] * B y ![z,v 1]

theorem composeTwo_eq (A B : Form M 2) :
    composeTwo g A B = contract g (permute (shiftThree 1)
      ((Partition.trivial 2).grow.grow.tensor A B)) := by
  funext y v
  apply congrArg (traceMetric g y)
  funext u z
  have h₁ : (prepend u z v ∘ shiftThree 1) ∘ (Partition.trivial 2).grow.grow.left = ![v 0,u] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (prepend u z v ∘ shiftThree 1) ∘ (Partition.trivial 2).grow.grow.right = ![z,v 1] := by
    funext i; fin_cases i <;> rfl
  simp only [permute, Partition.tensor, h₁, h₂]

theorem times_compose {Q W : Family d₀ L K 2} (h : Times k Q) (h' : Times k W) :
    Times k (fun s => composeTwo s.base (Q s) (W s)) := by
  simp_rw [composeTwo_eq]
  exact times_contract ((times_tensor _ h h').perm _)

def dualRic (s : Sample d₀ L K) :=
  composeTwo s.base (invMet s) (composeTwo s.base (ric s) (invMet s))

theorem compose_ric (v : Fin 2 → Tangent M x) :
    composeTwo b (inverseForm b g) (composeTwo b (ricciTensor g) (inverseForm b g)) x v =
      ricci g x (dualChange b g x (v 0)) (dualChange b g x (v 1)) := by
  let U := dualChange b g x (v 0)
  let Z := dualChange b g x (v 1)
  have he (a : Tangent M x) :
      composeTwo b (ricciTensor g) (inverseForm b g) x ![a,v 1] = ricci g x a Z := by
    change traceMetric b x (fun u z => ricciForm g x a u * b.g x z Z) = _
    simp_rw [b.symm x _ Z]
    rw [linear_trace, sharp_metric]
    rfl
  rw [composeTwo]
  simp_rw [he]
  change traceMetric b x (fun u z => b.g x (v 0) (dualChange b g x u) * ricci g x z Z) = _
  simp_rw [inverse_symm g x (v 0)]
  change traceMetric b x (fun u z => b.g x u U * ricci g x z Z) = _
  rw [trace_swap b (fun u z => b.g x z U * ricci g x u Z)]
  simp_rw [b.symm x _ U, mul_comm (b.g x U _)]
  exact (linear_trace b x ((ricciForm g x).flip Z) (b.g x U)).trans
    (congrArg ((ricciForm g x).flip Z) (sharp_metric b x U))

theorem pair_ric (u v : Tangent M x) (H : MetricVariation.Two M)
    (h : ∀ a c, H x a c = b.g x u a * b.g x v c) :
    MetricVariation.pair g (ricci g) H x =
      ricci g x (dualChange b g x u) (dualChange b g x v) := by
  have he (a z : Tangent M x) :
      traceMetric g x (fun c e => ricci g x a c * H x z e) =
      ricci g x a (dualChange b g x v) * b.g x u z := by
    rw [show (fun c e => ricci g x a c * H x z e) =
        fun c e => b.g x u z * (ricciForm g x a c * b.g x v e) by
          funext c e; rw [h]; change _ = _ * (ricci g x a c * _); ring,
      MetricVariation.trace_scale, linear_trace, mul_comm]
    rfl
  unfold MetricVariation.pair
  simp_rw [he]
  exact linear_trace g x ((ricciForm g x).flip (dualChange b g x v)) (b.g x u)

theorem inverse_rate : Rate (@invMet K L d₀) (dualRic + dualRic) := by
  intro s y v
  let H : MetricVariation.Two s.M := fun z a c =>
    s.base.g z (extend y (v 0) z) a * s.base.g z (extend y (v 1) z) c
  have hH (a c) : H y a c = s.base.g y (v 0) a * s.base.g y (v 1) c := by
    simp only [H, extend_self]
  have h := MetricVariation.traceRate y (G := s.G) (I := s.I) (t := s.t)
    (h := fun z a c => -2 * ricci s.now z a c) (s.hf.2 s.t s.ht)
    (fun _ => H) (fun _ _ _ => 0) (fun a c => hasDerivWithinAt_const _ _ _)
  apply (h.congr_deriv ?_).congr_of_mem _ s.ht
  swap
  · intro u hu
    rw [along_eq _ s u hu]
    change s.base.g y (v 0) (dualChange s.base (s.G u) y (v 1)) = traceMetric (s.G u) y (H y)
    exact (linear_trace (s.G u) y (s.base.g y (v 0)) (s.base.g y (v 1))).symm.trans
      (congrArg (traceMetric (s.G u) y) (funext fun a => funext fun c => (hH a c).symm))
  · change -MetricVariation.pair s.now (fun z a c => -2 * ricci s.now z a c) H y +
      traceMetric s.now y (fun _ _ => 0) = dualRic s y v + dualRic s y v
    rw [MetricVariation.pair_scale, pair_ric s.now y _ _ H hH,
      show traceMetric s.now y (fun _ _ => 0) = 0 by simp [traceMetric]]
    unfold dualRic invMet ric
    rw [compose_ric]
    ring

theorem mixed_reference (k j : ℕ) : Mixed k j (@refRic K L d₀) := by
  suffices ∀ i, Mixed k i (@refRic K L d₀) from this j
  rw [mixed_iff]
  intro i
  refine times_const ?_ (fun _ _ _ => rfl)
  have h : Controlled i (@refRic K L d₀) := by
    refine ⟨⟨fun s => ricci_linear _,fun s => ricci_smooth_form _⟩, fun l _ => ?_⟩
    refine ⟨d₀ * |K l|, fun s => (order_iff _ l).mpr ?_⟩
    have he := ricci_jet_bound s.base l (s.hk s.a s.ha l)
    rw [s.dim] at he
    exact he
  exact h.jets_base

theorem mixed_ric (hg : ∀ j, Mixed k j (@gap K L d₀)) (j : ℕ) :
    Mixed k j (@ric K L d₀) := by
  have ht : Mixed k j (@term K L d₀) := by
    rw [term_family]
    exact Mixed.sub (hg (j+1)).2 (mixed_insert (hg j) (hg j) 1)
  rw [ric_family]
  exact (mixed_reference k j).add (mixed_contract ((ht.sub (ht.perm swapFirst)).perm lastToSecond))

theorem mixed_movingD (hg : Mixed k j (@gap K L d₀)) (h : Mixed k (j+1) A) :
    Mixed k j (movingD A) := by
  have e := eq_sub_of_add_eq (fixedD_eq h.base.base.toRegular).symm
  rw [e]
  exact Mixed.sub h.2 (mixed_sum _ fun i => mixed_insert hg h.prev i)

theorem mixed_rate (hg : ∀ j, Mixed k j (@gap K L d₀))
    (hp : ∀ j, Mixed k j (@invMet K L d₀)) (j : ℕ) :
    Mixed k j (@rate K L d₀) := by
  have hd := mixed_movingD (hg j) (mixed_ric hg (j+1))
  rw [rate_family, moving_rate_family]
  exact mixed_insert (((hd.perm cycleThree).sub hd).sub (hd.perm _)) (hp j) 0

theorem gap_rate (j : ℕ) : Rate (jets (@gap K L d₀) j) (jets rate j) := by
  intro s y v
  apply (difference_jet_time s.base s.hi s.ht s.hf j y v).congr_of_mem _ s.ht
  intro u hu
  rw [along_eq _ s u hu]; rfl

theorem mixed_gap_inverse (k : ℕ) :
    (∀ j, Mixed k j (@gap K L d₀)) ∧ (∀ j, Mixed k j (@invMet K L d₀)) := by
  induction k with
  | zero =>
    exact ⟨mixed_iff.mpr (fun i => (controlled_gap i).jets_base),
      mixed_iff.mpr (fun i => (controlled_inverse (fun j _ => controlled_gap j)).jets_base)⟩
  | succ k ih =>
    have h₁ : ∀ j, Mixed (k+1) j (@gap K L d₀) := by
      rw [mixed_iff]
      intro i
      exact ⟨(controlled_gap i).jets_base, jets rate i, gap_rate i,
        mixed_iff.mp (mixed_rate ih.1 ih.2) i⟩
    have ht : Times k (@dualRic K L d₀) :=
      times_compose (ih.2 0) (times_compose (mixed_ric ih.1 0) (ih.2 0))
    have h₂ : Times (k+1) (@invMet K L d₀) :=
      ⟨(ih.2 0).base.base, _, inverse_rate, ht.add ht⟩
    refine ⟨h₁, ?_⟩
    intro j
    induction j with
    | zero => exact h₂
    | succ j ihj =>
      apply Mixed.step h₂
      have e : fixedD (@invMet K L d₀) =
          -((fun s => insertForm s.base (permute reverseLast (gap s)) (invMet s) 0) +
            (fun s => insertForm s.base (permute reverseLast (gap s)) (invMet s) 1)) :=
        funext fun s => inverse_formula s.now
      rw [e]
      have hv := (h₁ j).perm reverseLast
      exact ((mixed_insert hv ihj 0).add (mixed_insert hv ihj 1)).neg

theorem metric_rate_family (j : ℕ) : Rate (jets (@met K L d₀) j)
    (-(jets ric j + jets ric j)) := by
  intro s y v
  have h := metric_jet_time s.base s.hi s.ht s.hf j y v
  apply (h.congr_deriv ?_).congr_of_mem _ s.ht
  · change jet s.base (fun z w => -2 * ricciTensor s.now z w) j y v =
      -(jet s.base (ricciTensor s.now) j y v + jet s.base (ricciTensor s.now) j y v)
    rw [jet_scale]
    ring
  · intro u hu
    rw [along_eq _ s u hu]; rfl

theorem metric_times (j k : ℕ) : Times k (jets (@met K L d₀) j) := by
  cases k with
  | zero => exact (controlled_metric j).jets_base
  | succ k =>
    have ht : Times k (jets (@ric K L d₀) j) :=
      mixed_iff.mp (mixed_ric (mixed_gap_inverse k).1) j
    exact ⟨(controlled_metric j).jets_base, _, metric_rate_family j, (ht.add ht).neg⟩

/-- Values at an isolated time can be changed without affecting existence
of further time derivatives, provided the new values satisfy the base bound. -/
theorem Times.replace (h : Times k A) (hd : Controlled 0 D)
    (e : ∀ s, s.I.Nontrivial → A s = D s) : Times k D := by
  cases k with
  | zero => exact hd
  | succ k =>
    obtain ⟨_,Q,hq,hQ⟩ := h
    refine ⟨hd,Q,?_,hQ⟩
    intro s y v
    by_cases hn : s.I.Nontrivial
    · apply (hq s y v).congr_of_mem _ s.ht
      intro u hu
      rw [along_eq _ s u hu, along_eq _ s u hu, e (s.atTime u hu) hn]
    · rw [hasDerivWithinAt_iff_tendsto_slope,
        (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem s.ht]
      simp

theorem all_times_next (h : ∀ k, Times k A) : ∃ D, Rate A D ∧ ∀ k, Times k D := by
  obtain ⟨_,Q,hq,hQ⟩ := h 1
  refine ⟨Q,hq,fun k => ?_⟩
  obtain ⟨_,W,hw,hW⟩ := h (k+1)
  apply hW.replace hQ
  intro s hn
  funext y v
  have hu := uniqueDiffOn_convex s.hi
    (s.hi.nontrivial_iff_nonempty_interior.mp hn) s.t s.ht
  exact ((hw s y v).derivWithin hu).symm.trans ((hq s y v).derivWithin hu)

theorem time_sequence (h : ∀ k, Times k A) :
    ∃ (P : ℕ → Family d₀ L K r) (H : ℕ → ℝ), P 0 = A ∧
      ∀ i, Rate (P i) (P (i+1)) ∧ ∀ s, Bound s.base (P i s) (H i) := by
  let Y := {F : Family d₀ L K r // ∀ k, Times k F}
  have step (f : Y) : ∃ g : Y, Rate f.val g.val := by
    obtain ⟨g,hg,hg'⟩ := all_times_next f.property
    exact ⟨⟨g,hg'⟩,hg⟩
  choose next hn using step
  let seq : ℕ → Y := Nat.rec ⟨A,h⟩ (fun _ f => next f)
  have hb (i : ℕ) : Uniform (seq i).val := ((seq i).property 0).base.zero
  unfold Uniform at hb
  choose H hH using hb
  exact ⟨fun i => (seq i).val,H,rfl,fun i => ⟨hn (seq i),hH i⟩⟩

theorem metric_constants (j : ℕ) :
    ∃ H : ℕ → ℝ, ∀ s : Sample d₀ L K,
      TimeBounds s.base s.I (fun u => jet s.base (metricForm (s.G u)) j) H := by
  classical
  obtain ⟨P,H,h0,hP⟩ := time_sequence (metric_times (K := K) (L := L) (d₀ := d₀) j)
  refine ⟨H,fun s => ?_⟩
  let D := fun (i : ℕ) (u : ℝ) => if hu : u ∈ s.I then P i (s.atTime u hu)
    else jet s.base (metricForm (s.G u)) j
  refine ⟨D,?_,?_⟩
  · funext u
    unfold D
    by_cases hu : u ∈ s.I
    · exact (show D 0 u = P 0 (s.atTime u hu) from dite_eq_left hu).trans (by rw [h0]; rfl)
    · exact dite_eq_right hu
  · intro i u hu
    have he (l : ℕ) : D l u = P l (s.atTime u hu) := dite_eq_left hu
    rw [he i,he (i+1)]
    refine ⟨(hP i).2 (s.atTime u hu), fun y v => ?_⟩
    apply ((hP i).1 (s.atTime u hu) y v).congr_of_mem _ hu
    intro z hz
    rw [along_eq _ _ _ hz, show D i z = P i (s.atTime z hz) from dite_eq_left hz]
    rfl

end Family
end IndexGeometry.GEO12.FixedAtlas

namespace IndexGeometry.GEO12.Support
open FixedAtlas

theorem fixedAtlas : Specs.IndexGeometry.GEO12.FixedAtlas.estimates := by
  intro n L K
  have hg (k : ℕ) : ∃ c : ℝ, ∀ s : Sample n L K,
      Bound s.base (jet s.base (gap s) k) c := by
    obtain ⟨c,hc⟩ := (controlled_gap (d₀ := n) (L := L) (K := K) k).est k le_rfl
    exact ⟨c,fun s => (order_iff _ k).mp (hc s)⟩
  choose A hA using hg
  choose H hH using (metric_constants (d₀ := n) (L := L) (K := K))
  refine ⟨factor n L (K 0),A,H,factor_one _ _ _,?_⟩
  intro M hM G I hi hl hf hk a ha
  let s (t : ℝ) (ht : t ∈ I) : Sample n L K := ⟨M,hM,G,I,hi,hl,hf,hk,a,ha,t,ht⟩
  exact ⟨fun t ht => (s t ht).comparison,fun k t ht => hA k (s t ht),fun k => hH k (s a ha)⟩

end IndexGeometry.GEO12.Support
