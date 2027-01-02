import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12.MeanFlow
namespace IndexGeometry.GEO12.StripExtension

/- Seeley reflection with spatial parameters, as in Hanusch (arXiv:2002.05125),
§4.2. We use scales −8^k and construct the coefficients via a power series B.
The recurrence gives B(8x) = (1−8x)B(x), hence B vanishes at every 8^n.
Dividing coefficient k by 1+8^k makes consecutive signed moments equal.
The geometric bound in weight_nonzero allows us to normalize them to one. -/
private def coeff : ℕ → ℝ
  | 0 => 1
  | k+1 => -8 * coeff k / (8^(k+1) - 1)

private def term (x : ℝ) (k : ℕ) := coeff k * x^k

private lemma term_summable (x : ℝ) : Summable (term x) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 8 by norm_num)).eventually
    (eventually_ge_atTop (16 * |x| + 2)))] with k hk
  have h : 16 * |x| + 2 ≤ 8^(k+1) := hk.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hp : 0 < (8:ℝ)^(k+1) - 1 := by linarith [abs_nonneg x]
  simp only [term, coeff, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
    abs_of_pos hp, abs_of_pos (show (0:ℝ) < 8 by norm_num)]
  rw [pow_succ |x|, div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_right (show 16 * |x| ≤ 8^(k+1)-1 by linarith)
    (show 0 ≤ |coeff k| * |x|^k by positivity)]

private lemma functional (x : ℝ) :
    ∑' k, term (8*x) k = (1-8*x) * ∑' k, term x k := by
  have h : ∑' k, (term (8*x) k - term x k) = (-8*x) * ∑' k, term x k := by
    rw [((term_summable _).sub (term_summable _)).tsum_eq_zero_add]
    simp only [term, pow_zero, mul_one, sub_self, zero_add, ← tsum_mul_left]
    apply tsum_congr
    intro k
    have hp : 0 < (8:ℝ)^(k+1)-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    rw [coeff, mul_pow, pow_succ x]
    field_simp
    ring
  rw [(term_summable _).tsum_sub (term_summable _)] at h
  linear_combination h

private lemma zeros (n : ℕ) : ∑' k, term (8^n) k = 0 := by
  induction n with
  | zero => simpa using functional (1/8)
  | succ n ih => rw [pow_succ', functional, ih, mul_zero]

private def weight (k : ℕ) := coeff k / (1 + 8^k)
private def scale (k : ℕ) : ℝ := -(8^k)

private lemma weight_sum (n : ℕ) : Summable (fun k => weight k * scale k ^ n) := by
  refine Summable.of_norm_bounded (term_summable (8^n)).norm fun k => ?_
  simp only [Real.norm_eq_abs, weight, scale, term, abs_mul, abs_pow, abs_neg, abs_div,
    abs_of_pos (show 0 < (1:ℝ) + 8^k by positivity)]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm k n]
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) (by simp)) (by positivity)

private lemma weight_nonzero : (∑' k, weight k) ≠ 0 := by
  have hs : Summable weight := by simpa using weight_sum 0
  have ht : Summable (fun k => weight (k+1)) := (summable_nat_add_iff 1).mpr hs
  have hb : ∀ k, ‖weight (k+1)‖ ≤ 1/3 * ‖weight k‖ := by
    intro k
    have hp : (1:ℝ) ≤ 8^k := one_le_pow₀ (by norm_num)
    simp only [Real.norm_eq_abs, weight, coeff, abs_div, abs_mul, abs_neg,
      abs_of_pos (show (0:ℝ) < 8 by norm_num), pow_succ,
      abs_of_pos (show (0:ℝ) < 8^k*8-1 by linarith),
      abs_of_pos (show (0:ℝ) < 1+8^k*8 by positivity),
      abs_of_pos (show (0:ℝ) < 1+8^k by positivity)]
    have h : (0:ℝ) < 8^k*8-1 := by linarith
    field_simp
    rw [div_le_iff₀ (show (0:ℝ) < 8*8^k-1 by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show (24:ℝ)*(1+8^k) ≤ (8^k*8-1)*(1+8^k*8) from
        (fun (y : ℝ) (hy : 1 ≤ y) => show 24*(1+y) ≤ (y*8-1)*(1+y*8) by nlinarith) _ hp) (abs_nonneg (coeff k))]
  have h := ht.norm.tsum_le_tsum hb (hs.norm.mul_left (1/3))
  rw [tsum_mul_left, hs.norm.tsum_eq_zero_add] at h
  have g := norm_tsum_le_tsum_norm ht.norm
  rw [hs.tsum_eq_zero_add]
  have hw : weight 0 = 1/2 := by norm_num [weight, coeff]
  rw [hw, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  rw [hw]
  rw [Real.norm_eq_abs] at g
  intro he
  linarith [neg_le_abs (∑' k, weight (k+1))]

private def w (n k : ℕ) := weight k * scale k ^ n / ∑' j, weight j

private lemma ws (n : ℕ) : Summable (w n) := (weight_sum n).div_const _

private lemma moments (n : ℕ) : ∑' k, w n k = 1 := by
  have eq : ∑' k, weight k * scale k ^ n = ∑' k, weight k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∑' k, (weight k * scale k ^ n - weight k * scale k ^ (n+1)) =
          (-1:ℝ)^n * ∑' k, term (8^n) k := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        unfold weight scale term
        rw [pow_succ, neg_eq_neg_one_mul (8^k), mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n k]
        field_simp
        ring
      rw [(weight_sum _).tsum_sub (weight_sum _), zeros, mul_zero, ih] at e
      exact (sub_eq_zero.mp e).symm
  unfold w
  rw [tsum_div_const, eq, div_self weight_nonzero]

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "S" => (SProd.sprod (Ici (0:ℝ)) (univ : Set E))
local notation "T" => (SProd.sprod (Iic (0:ℝ)) (univ : Set E))
local notation "U" => (SProd.sprod (Iio (0:ℝ)) (univ : Set E))

private def R (k : ℕ) : ℝ × E →L[ℝ] ℝ × E :=
  (scale k • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

private lemma maps (k : ℕ) : MapsTo (R k) T S := by
  intro x hx
  exact ⟨mul_nonneg_of_nonpos_of_nonpos (show scale k ≤ 0 by unfold scale; simp) hx.1, trivial⟩

private def extn (n : ℕ) (f : ℝ × E → V) (x : ℝ × E) :=
  if 0 ≤ x.1 then f x else ∑' k, w n k • f (R k x)

omit [CompleteSpace V] in
private lemma onT (n : ℕ) (f : ℝ × E → V) {x : ℝ × E} (hx : x ∈ T) :
    extn n f x = ∑' k, w n k • f (R k x) := by
  unfold extn
  split
  next h =>
    have e : ∀ k, R k x = x := fun k => Prod.ext
      (show scale k * x.1 = x.1 by rw [le_antisymm hx.1 h, mul_zero]) rfl
    simp_rw [e, (ws n).tsum_smul_const, moments, one_smul]
  next => rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma cover : S ∪ T = univ := by
  ext x
  simp [le_total]

omit [CompleteSpace V] in
private lemma bound {f : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f S) (hc : HasCompactSupport f) :
    ∃ C, ∀ x ∈ S, ‖f x‖ ≤ C := by
  obtain ⟨c,h⟩ := (hc.isCompact.inter_right (isClosed_Ici.prod isClosed_univ)).exists_bound_of_continuousOn
    (hf.continuousOn.mono inter_subset_right)
  refine ⟨max c 0, fun x hx => ?_⟩
  by_cases h' : x ∈ tsupport f
  · exact (h x ⟨h',hx⟩).trans (le_max_left _ _)
  · simp [(notMem_tsupport_iff_eventuallyEq.mp h').eq_of_nhds]

private lemma cont {f : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f S) (hc : HasCompactSupport f)
    (n : ℕ) : Continuous (extn n f) := by
  obtain ⟨c,h⟩ := bound hf hc
  rw [← continuousOn_univ, ← cover (E := E)]
  refine ContinuousOn.union_of_isClosed (hf.continuousOn.congr fun x hx => ite_eq_left hx.1)
    ?_ (isClosed_Ici.prod isClosed_univ) (isClosed_Iic.prod isClosed_univ)
  refine (continuousOn_tsum (f := fun k x => w n k • f (R k x))
    (fun k => continuousOn_const.smul (hf.continuousOn.comp (R k).continuous.continuousOn
      (maps k))) ((ws n).norm.mul_right c) ?_).congr (fun _ hx => onT n f hx)
  intro k x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h _ (maps k hx)) (norm_nonneg _)


omit [CompleteSpace V] in
private lemma glue {f : ℝ × E → V} {D : ℝ × E → ℝ × E →L[ℝ] V}
    (hf : Continuous f) (hd : Continuous D)
    (hs : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x)
    (hu : ∀ x ∈ U, HasFDerivAt f (D x) x) (x : ℝ × E) :
    HasFDerivAt f (D x) x := by
  rw [← hasFDerivWithinAt_univ, ← cover (E := E)]
  apply HasFDerivWithinAt.union
  · by_cases h : x ∈ S
    · exact hs x h
    · exact .of_notMem_closure (by rwa [(isClosed_Ici.prod isClosed_univ).closure_eq])
  · have e : closure U = T := by rw [closure_prod_eq, closure_Iio, closure_univ]
    rw [← e]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hu y hy).differentiableAt.differentiableWithinAt)
      ((convex_Iio _).prod convex_univ) (isOpen_Iio.prod isOpen_univ)
      (fun y _ => hf.continuousWithinAt)
    exact (hd.continuousWithinAt (x := x) (s := U)).tendsto.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun y hy => (hu y hy).fderiv.symm)

private def part (f : ℝ × E → V) (P : ℝ × E →L[ℝ] ℝ × E) (x : ℝ × E) :=
  (fderivWithin ℝ f S x).comp P

omit [CompleteSpace V] in
private lemma parts {f : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f S) (hc : HasCompactSupport f)
    (P : ℝ × E →L[ℝ] ℝ × E) :
    ContDiffOn ℝ ∞ (part f P) S ∧ HasCompactSupport (part f P) := by
  refine ⟨(hf.fderivWithin ((uniqueDiffOn_Ici _).prod uniqueDiffOn_univ)
    (show ∞ + 1 ≤ ∞ by simp)).clm_comp contDiffOn_const, HasCompactSupport.intro hc.isCompact ?_⟩
  intro x hx
  have e : f =ᶠ[𝓝 x] Function.const _ 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  unfold part
  rw [(e.filter_mono (nhdsWithin_le_nhds (s := S))).fderivWithin_eq e.eq_of_nhds,
    fderivWithin_const]
  rfl

private def P : ℝ × E →L[ℝ] ℝ × E :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod 0
private def Q : ℝ × E →L[ℝ] ℝ × E :=
  (0 : ℝ × E →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)

omit [CompleteSpace V] in
private lemma major {f : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f S) (hc : HasCompactSupport f)
    (n : ℕ) : ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, x ∈ T → ‖w n k • f (R k x)‖ ≤ u k := by
  obtain ⟨c,h⟩ := bound hf hc
  refine ⟨_, (ws n).norm.mul_right c, fun k x hx => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h _ (maps k hx)) (norm_nonneg _)

/-- Split the derivative into its time and spatial components. Reflection contributes
one extra factor of the scale only to the time component. Both series converge
uniformly up to the boundary, where their values agree with the original components. -/
private lemma deriv_ext {f : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f S) (hc : HasCompactSupport f)
    (n : ℕ) (x : ℝ × E) :
    HasFDerivAt (extn n f) (extn (n+1) (part f P) x + extn n (part f Q) x) x := by
  obtain ⟨hp,cp⟩ := parts hf hc P
  obtain ⟨hq,cq⟩ := parts hf hc Q
  have df := hf.differentiableOn (by simp)
  refine glue (D := fun y => extn (n+1) (part f P) y + extn n (part f Q) y)
    (cont hf hc n) ((cont hp cp _).add (cont hq cq _)) ?_ ?_ x
  · intro y hy
    have e : part f P y + part f Q y = fderivWithin ℝ f S y := by
      apply ContinuousLinearMap.ext; intro z
      change (fderivWithin ℝ f S y) (z.1,0) + (fderivWithin ℝ f S y) (0,z.2) = _
      rw [← map_add]
      simp
    simp only [extn, show 0 ≤ y.1 from hy.1, ↓reduceIte, e]
    exact (df y hy).hasFDerivWithinAt.congr (fun z hz => ite_eq_left hz.1) (ite_eq_left hy.1)
  intro y hy
  have sub : U ⊆ T := prod_mono Iio_subset_Iic_self Subset.rfl
  have op : IsOpen U := isOpen_Iio.prod isOpen_univ
  obtain ⟨a,ha,ba⟩ := major hp cp (n+1)
  obtain ⟨b,hb,bb⟩ := major hq cq n
  obtain ⟨c,hc',bc⟩ := major hf hc n
  let g := fun k (z : ℝ × E) => w (n+1) k • part f P (R k z)
  let h := fun k (z : ℝ × E) => w n k • part f Q (R k z)
  have d : ∀ k z, z ∈ U → HasFDerivAt (fun t => w n k • f (R k t)) (g k z + h k z) z := by
    intro k z hz
    have hpos : 0 < (R k z).1 :=
      mul_pos_of_neg_of_neg (show scale k < 0 by unfold scale; simp) hz.1
    have he : g k z + h k z = w n k • (fderivWithin ℝ f S (R k z)).comp (R k) := by
      have ew : w (n+1) k = w n k * scale k := by unfold w; rw [pow_succ]; ring
      apply ContinuousLinearMap.ext; intro t
      let L := fderivWithin ℝ f S (R k z)
      change w (n+1) k • L (t.1,0) + w n k • L (0,t.2) = w n k • L (scale k * t.1,t.2)
      rw [ew, mul_smul, ← map_smul, ← smul_add, ← map_add]
      simp
    rw [he]
    exact (((df _ (maps k (sub hz))).hasFDerivWithinAt.hasFDerivAt
      (prod_mem_nhds (Ici_mem_nhds hpos) univ_mem)).comp z (R (E := E) k).hasFDerivAt).const_smul _
  have ds := hasFDerivAt_tsum_of_isPreconnected (ha.add hb) op
    ((convex_Iio _).prod convex_univ).isPreconnected d
    (fun k z hz => (norm_add_le _ _).trans (add_le_add (ba k z (sub hz)) (bb k z (sub hz))))
    hy (hc'.of_norm_bounded fun k => bc k y (sub hy)) hy
  have sg : Summable (fun k => g k y) := ha.of_norm_bounded fun k => ba k y (sub hy)
  have sh : Summable (fun k => h k y) := hb.of_norm_bounded fun k => bb k y (sub hy)
  rw [sg.tsum_add sh] at ds
  rw [onT _ _ (sub hy), onT n (part f Q) (sub hy)]
  exact ds.congr_of_eventuallyEq (eventuallyEq_of_mem (op.mem_nhds hy) fun z hz => onT n f (sub hz))

/-- Induction also varies the codomain, since the next step takes values in
a space of continuous linear maps. -/
private lemma smooth_order (r : ℕ) {f : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f S)
    (hc : HasCompactSupport f) (n : ℕ) : ContDiff ℝ r (extn n f) := by
  induction r generalizing V n with
  | zero => simpa using cont hf hc n
  | succ r ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (deriv_ext hf hc n x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (extn n f) = fun x => extn (n+1) (part f P) x +
      extn n (part f Q) x from funext fun x => (deriv_ext hf hc n x).fderiv]
    exact (ih (parts hf hc P).1 (parts hf hc P).2 _).add
      (ih (parts hf hc Q).1 (parts hf hc Q).2 _)

variable [FiniteDimensional ℝ E]

private lemma local_half {f : ℝ × E → V} {s : Set (ℝ × E)} {x : ℝ × E}
    (hs : s ∈ 𝓝 x) (hf : ContDiffOn ℝ ∞ f (S ∩ s)) :
    ∃ g : ℝ × E → V, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 x, y ∈ S → g y = f y := by
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp
    (show x ∈ interior (interior s) by rw [interior_interior]; exact mem_interior_iff_mem_nhds.mpr hs))
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let F := (b : ℝ × E → ℝ) • f
  have hF : ContDiffOn ℝ ∞ F S := by
    intro y hy
    by_cases h : y ∈ tsupport (b : ℝ × E → ℝ)
    · rw [b.tsupport_eq] at h
      have m := hr' h
      exact b.contDiff.contDiffWithinAt.smul ((hf y ⟨hy,interior_subset m⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp m))))
    · have e : F =ᶠ[𝓝 y] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
        exact show b z • f z = 0 by rw [show b z = 0 from hz, zero_smul]
      exact (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq e |>.contDiffWithinAt
  refine ⟨extn 0 F, contDiff_infty.mpr fun k => smooth_order k hF b.hasCompactSupport.smul_right 0, ?_⟩
  filter_upwards [b.eventuallyEq_one] with y hy h
  rw [extn, ite_eq_left (show 0 ≤ y.1 from h.1)]
  exact show b y • f y = _ by rw [show b y = 1 from hy, one_smul]

private lemma interval_extension {f : ℝ × E → V} {s : Set E} {a b t : ℝ} {x : E}
    (hab : a < b) (ht : t ∈ Icc a b) (hs : s ∈ 𝓝 x)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ s)) :
    ∃ g : ℝ × E → V, ContDiff ℝ ∞ g ∧
      ∀ᶠ y in 𝓝 (t,x), y.1 ∈ Icc a b → g y = f y := by
  obtain ⟨l,r,hl,hr,hlr,hrl,hpos,hmem⟩ :
      ∃ l r : ℝ → ℝ, ContDiff ℝ ∞ l ∧ ContDiff ℝ ∞ r ∧
      (∀ u, l (r u) = u) ∧ (∀ u, r (l u) = u) ∧
      (∀ u ∈ Icc a b, 0 ≤ r u) ∧
      (∀ᶠ u in 𝓝 (r t), 0 ≤ u → l u ∈ Icc a b) := by
    by_cases h : t = b
    · subst t
      refine ⟨fun u => b-u, fun u => b-u, by fun_prop, by fun_prop, by simp, by simp,
        fun u hu => sub_nonneg.mpr hu.2, ?_⟩
      filter_upwards [gt_mem_nhds (show b-b < b-a by linarith)] with u hu h
      exact ⟨by change u < b-a at hu; linarith, by linarith⟩
    · refine ⟨fun u => a+u, fun u => u-a, by fun_prop, by fun_prop, by simp, by simp,
        fun u hu => sub_nonneg.mpr hu.1, ?_⟩
      filter_upwards [gt_mem_nhds (show t-a < b-a from sub_lt_sub_right (lt_of_le_of_ne ht.2 h) _)]
        with u hu h'
      exact ⟨by linarith, by change u < b-a at hu; linarith⟩
  let L := fun y : ℝ × E => (l y.1,y.2)
  let B := fun y : ℝ × E => (r y.1,y.2)
  have hL : ContDiff ℝ ∞ L := (hl.comp contDiff_fst).prodMk contDiff_snd
  have hB : ContDiff ℝ ∞ B := (hr.comp contDiff_fst).prodMk contDiff_snd
  let D := {u | 0 ≤ u → l u ∈ Icc a b} ×ˢ s
  have hD : D ∈ 𝓝 (B (t,x)) := prod_mem_nhds hmem hs
  obtain ⟨g,hg,he⟩ := local_half hD (hf.comp hL.contDiffOn
    (show MapsTo L (S ∩ D) _ from fun y hy => ⟨hy.2.1 hy.1.1,hy.2.2⟩))
  refine ⟨g ∘ B, hg.comp hB, ?_⟩
  filter_upwards [(hB.continuous.tendsto (t,x)).eventually he] with y hy hm
  simpa [L,B,hlr] using hy ⟨hpos _ hm,trivial⟩
end

/-- Extend a jointly smooth family locally across either end of a closed time strip. -/
theorem local_extension {M : Manifold} {m : ℕ} {a b : ℝ} {F : ℝ → M → Ambient m}
    {z : ℝ × M} (hM : Closed M) (hab : a < b)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞
      (Function.uncurry F) (Icc a b ×ˢ univ))
    (hz : z ∈ Icc a b ×ˢ (univ : Set M)) :
    ∃ H : ℝ × M → Ambient m,
      (∀ᶠ y in 𝓝 z, ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞ H y) ∧
      H =ᶠ[𝓝[Icc a b ×ˢ univ] z] Function.uncurry F := by
  let E := SmoothManifolds.ModelData.Euclidean M.dim
  let e := extChartAt M.model z.2
  have hi : M.model.IsInteriorPoint z.2 := by
    rw [M.model.isInteriorPoint_iff_not_isBoundaryPoint]
    change z.2 ∉ M.model.boundary M
    simp [hM.2]
  have ht : e.target ∈ 𝓝 (e z.2) :=
    mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp hi)
  let L : ℝ × E → ℝ × M := fun y => (y.1, e.symm y.2)
  let B : ℝ × M → ℝ × E := fun y => (y.1, e y.2)
  have hL : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod M.model) ∞ L (Icc a b ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm (I := M.model) z.2).comp
        contDiff_snd.contMDiff.contMDiffOn (fun _ hy => hy.2))
  obtain ⟨g,hg,he⟩ := interval_extension hab hz.1 ht
    (hf.comp hL (fun _ hy => ⟨hy.1,trivial⟩)).contDiffOn
  have hB : ∀ᶠ y in 𝓝 z, ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × E) ∞ B y := by
    filter_upwards [(continuous_snd.tendsto z).eventually
      (eventually_mem_nhds_iff.mpr ((chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) z.2).open_source.mem_nhds
        (mem_chart_source _ _)))] with y hy
    exact contMDiffAt_fst.prodMk_space
      (((contMDiffOn_extChartAt (I := M.model) (n := ∞) (x := z.2)).contMDiffAt hy).comp y
        contMDiffAt_snd)
  refine ⟨g ∘ B, hB.mono fun y hy => hg.contMDiff.contMDiffAt.comp y hy, ?_⟩
  have ev : ∀ᶠ y in 𝓝 z, (B y).1 ∈ Icc a b → g (B y) = (Function.uncurry F ∘ L) (B y) :=
    hB.self_of_nhds.continuousAt.eventually he
  filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds,
    ((continuous_snd.tendsto z).eventually (eventually_mem_set.mpr
      (extChartAt_source_mem_nhds (I := M.model) z.2))).filter_mono nhdsWithin_le_nhds] with y hy h h'
  simpa [L,B,e.left_inv h'] using h hy.1

end IndexGeometry.GEO12.StripExtension
