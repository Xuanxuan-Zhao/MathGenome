import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BubbleBase
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BubbleScale
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleScale
open HarmonicDisk Geometry BubbleBase Extrinsic
variable {N : Manifold} (h : RiemannianMetric N)

lemma least_disk {x : Plane} {R ρ t : ℝ} {A : ℝ≥0∞} {u : Plane → N}
    (hf : mass h u (ball x R) ≠ ⊤) (hR : 2 * ρ < R)
    (ht : 0 < t) (ht' : t < ρ / 2) (ha : 0 < A)
    (hm : A ≤ mass h u (ball x t)) :
    ∃ c r, c ∈ closedBall x (ρ / 2) ∧ 0 < r ∧ r ≤ t ∧ mass h u (ball c r) = A ∧
      ∀ y ∈ closedBall x (ρ / 2), ∀ s < r, mass h u (ball y s) < A := by
  let μ := (volume.restrict (ball x R)).withDensity (fun z => ENNReal.ofReal (density h u z))
  have eq (U : Set Plane) (hU : MeasurableSet U) :
      μ U = mass h u (U ∩ ball x R) := by
    unfold μ
    rw [withDensity_apply _ hU, Measure.restrict_restrict hU]
    rfl
  haveI : IsFiniteMeasure μ := ⟨by rw [eq _ MeasurableSet.univ, univ_inter]; exact lt_top_iff_ne_top.mpr hf⟩
  let F (p : Plane × ℝ) := μ (ball p.1 p.2)
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 p)
      measurableSet_ball (fun _ => measurableSet_ball)
    have hz : μ (sphere p.1 p.2) = 0 :=
      withDensity_absolutelyContinuous _ _ (Measure.restrict_le_self
        _ |>.trans_eq (Measure.addHaar_sphere volume p.1 p.2) |> le_bot_iff.mp)
    filter_upwards [ae_iff.mpr (show μ {z | ¬ dist z p.1 ≠ p.2} = 0 by
      simpa [sphere] using hz)] with z hz'
    have hd : Continuous (fun q : Plane × ℝ => dist z q.1) := by fun_prop
    rcases lt_or_gt_of_ne hz' with hl|hl
    · filter_upwards [(isOpen_lt hd continuous_snd).mem_nhds (x := p) hl] with q hq
      exact iff_of_true hq hl
    · filter_upwards [(isOpen_lt continuous_snd hd).mem_nhds (x := p) hl] with q hq
      change q.2 < dist z q.1 at hq
      exact iff_of_false hq.not_gt hl.not_gt
  have he (y) (hy : y ∈ closedBall x (ρ / 2)) (s) (hs : s ≤ t) :
      F (y,s) = mass h u (ball y s) := by
    unfold F
    rw [eq _ measurableSet_ball, inter_eq_self_of_subset_left]
    intro z hz
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hy
    linarith [dist_triangle z y x]
  let K := (closedBall x (ρ / 2) ×ˢ Icc 0 t) ∩ {p | A ≤ F p}
  have hk : IsCompact K := ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
    (isClosed_le continuous_const hc)
  have hx : x ∈ closedBall x (ρ / 2) := mem_closedBall_self (by linarith)
  have hn : (x,t) ∈ K := ⟨⟨hx,ht.le,le_rfl⟩,show A ≤ F (x,t) by rwa [he x hx t le_rfl]⟩
  obtain ⟨⟨c,r⟩,⟨⟨hy,hr,hrt⟩,hm'⟩,hmin⟩ := hk.exists_isMinOn ⟨_,hn⟩ continuous_snd.continuousOn
  change 0 ≤ r at hr
  change r ≤ t at hrt
  change A ≤ F (c,r) at hm'
  have hl (y) (hy' : y ∈ closedBall x (ρ / 2)) (s) (hs : s < r) : F (y,s) < A := by
    by_cases h0 : s < 0
    · simpa [F, ball_eq_empty.mpr h0.le] using ha
    exact lt_of_not_ge fun hab => hs.not_ge (hmin (show (y,s) ∈ K from
      ⟨⟨hy',le_of_not_gt h0,hs.le.trans hrt⟩,hab⟩))
  have h0 : F (c,0) = 0 := by simp [F]
  have hp : 0 < r := hr.lt_of_ne (by intro e; rw [← e,h0] at hm'; exact ha.not_ge hm')
  obtain ⟨s,hs,hes⟩ := intermediate_value_Icc hr
    (hc.comp (continuous_const.prodMk continuous_id) |>.continuousOn :
      ContinuousOn (fun s => F (c,s)) (Icc 0 r)) (show A ∈ Icc (F (c,0)) (F (c,r)) from
        ⟨h0.le.trans ha.le,hm'⟩)
  have es := hs.2.eq_or_lt.resolve_right fun hh => (hl c hy s hh).ne hes
  refine ⟨c,r,hy,hp,hrt,?_,fun y hy s hs => ?_⟩
  · rw [← he c hy r hrt, ← es]; exact hes
  · rw [← he y hy s (hs.le.trans hrt)]; exact hl y hy s hs


private lemma diagonal (P : ℕ → ℕ → ℝ → Prop)
    (step : ∀ n j, ∀ a : ℝ, 0 < a → ∃ k > j, ∃ b ∈ Ioo 0 a, P n k b) :
    ∃ (φ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono φ ∧ StrictAnti ρ ∧
      ∀ n, 0 < ρ n ∧ P n (φ n) (ρ n) := by
  let T := ℕ × {a : ℝ // 0 < a}
  have hs (n : ℕ) (p : T) : ∃ q : T, p.1 < q.1 ∧ q.2.val < p.2.val ∧ P n q.1 q.2.val := by
    obtain ⟨k,hk,b,hb,h⟩ := step n p.1 _ p.2.property
    exact ⟨⟨k,b,hb.1⟩,hk,hb.2,h⟩
  choose f hf using hs
  let g : ℕ → T := Nat.rec ⟨0,1,one_pos⟩ f
  exact ⟨fun n => (g (n+1)).1,fun n => (g (n+1)).2.val,
    strictMono_nat_of_lt_succ fun n => (hf (n+1) (g (n+1))).1,
    strictAnti_nat_of_succ_lt fun n => (hf (n+1) (g (n+1))).2.1,
    fun n => ⟨(g (n+1)).2.property,(hf n (g n)).2.2⟩⟩

lemma separated_mass {u : Plane → N} {U V W : Set Plane} (hv : MeasurableSet V)
    (hd : Disjoint U V) (hu : U ⊆ W) (hi : V ⊆ W) :
    mass h u U + mass h u V ≤ mass h u W := by
  unfold mass
  rw [← lintegral_union hv hd]
  exact lintegral_mono_set (union_subset hu hi)

variable {x : Plane} {R α δ ε : ℝ} {B : ℝ≥0∞} {μ : Measure Plane} {u : ℕ → Plane → N}

lemma select (hp : Parent h u x R B μ) (ha : μ {x} = ENNReal.ofReal α)
    (hd : 0 < δ) (had : 4 * δ < α ∨ 4 * δ = α) :
    ∃ (φ : ℕ → ℕ) (ρ r : ℕ → ℝ) (c : ℕ → Plane), StrictMono φ ∧
      (∀ j, FlatHarmonic h (u (φ j)) (ball x R) ∧ mass h (u (φ j)) (ball x R) ≤ B) ∧
      Scales h (u ∘ φ) x R α δ ρ r c := by
  have had' := le_of_lt_or_eq had
  obtain ⟨hR,hB,hμ,hu,hw⟩ := hp
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hB hμ)⟩
  let q (n : ℕ) := min (min δ (1/4)) (1 / ((n : ℝ) + 1))
  have hq (n) : 0 < q n := by unfold q; positivity
  have hq' (n) : q n ≤ δ ∧ q n ≤ 1/4 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _)⟩
  have hq0 : Tendsto q atTop (𝓝 0) :=
    squeeze_zero (fun n => (hq n).le) (fun _ => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  let P (n j : ℕ) (b : ℝ) := b < q n ∧ 2*b < R ∧
    (FlatHarmonic h (u j) (ball x R) ∧ mass h (u j) (ball x R) ≤ B) ∧
    ENNReal.ofReal (α - q n) ≤ mass h (u j) (ball x (q n * b)) ∧
    mass h (u j) (ball x (b / q n)) ≤ ENNReal.ofReal (α + q n)
  have step (n j : ℕ) (a : ℝ) (aa : 0 < a) : ∃ k > j, ∃ b ∈ Ioo 0 a, P n k b := by
    have pq := hq n
    have uq := (hq' n).2
    obtain ⟨s,hs,hms,hzs⟩ := good_radius μ (x := x) (δ := ENNReal.ofReal (α + q n))
      (by rw [ha]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      (show 0 < min R (min a 1) by positivity)
    obtain ⟨sp,sR,sa,s1⟩ : 0 < s ∧ s < R ∧ s < a ∧ s < 1 := by simpa [Ioo] using hs
    let b := s * q n
    have bp : 0 < b := by unfold b; positivity
    have bs : 2*b < s := by unfold b; nlinarith
    have ts : q n * b < s := by nlinarith
    obtain ⟨t,ht,hzt⟩ := exists_null_frontier_thickening μ {x} (show 0 < q n * b by positivity)
    rw [thickening_singleton] at hzt
    have hmt : ENNReal.ofReal (α - q n) < μ (ball x t) := by
      refine lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.mpr (mem_ball_self ht.1)))
      rw [ha]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨k,hk,huk,hlo,hhi⟩ := ((eventually_gt_atTop j).and (hu.and
      (((hw t ⟨ht.1,ht.2.trans (ts.trans sR)⟩ hzt).eventually (lt_mem_nhds hmt)).and
        ((hw s ⟨sp,sR⟩ hzs).eventually (gt_mem_nhds hms))))).exists
    refine ⟨k,hk,b,⟨bp,by linarith⟩,mul_lt_of_lt_one_left pq s1,bs.trans sR,huk,
      le_trans (le_of_lt hlo) (mass_mono h _ (ball_subset_ball ht.2.le)),?_⟩
    rw [show b / q n = s from mul_div_cancel_right₀ s pq.ne'] <;> exact le_of_lt hhi
  obtain ⟨φ,ρ,hφ,hρ,hs⟩ := diagonal P step
  have disks (j) := least_disk h (ne_top_of_le_ne_top hB (hs j).2.2.2.1.2)
    (hs j).2.2.1 (mul_pos (hq j) (hs j).1)
    (show q j * ρ j < ρ j / 2 by nlinarith [(hq' j).2,(hs j).1])
    (ENNReal.ofReal_pos.mpr (show 0 < α - δ by linarith))
    ((ENNReal.ofReal_le_ofReal (sub_le_sub_left (hq' j).1 α)).trans (hs j).2.2.2.2.1)
  choose c r hc hr hrt he hl using disks
  have slow (L : ℝ) (hL : 0 < L) :
      Tendsto (fun j => mass h (u (φ j)) (ball x (L * ρ j))) atTop (𝓝 (ENNReal.ofReal α)) := by
    have lo := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := α)).sub hq0)
    have hi := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := α)).add hq0)
    rw [sub_zero] at lo
    rw [add_zero] at hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [hq0.eventually (gt_mem_nhds hL)] with j hj
      exact (hs j).2.2.2.2.1.trans (mass_mono h _ (ball_subset_ball
        (mul_le_mul_of_nonneg_right (le_of_lt hj) (hs j).1.le)))
    · filter_upwards [hq0.eventually (gt_mem_nhds (one_div_pos.mpr hL))] with j hj
      refine (mass_mono h _ (ball_subset_ball ?_)).trans (hs j).2.2.2.2.2
      rw [le_div_iff₀ (hq j),mul_right_comm]
      have h1 := (le_div_iff₀ hL).mp (le_of_lt hj)
      nlinarith [(hs j).1,mul_le_mul_of_nonneg_right h1 (hs j).1.le]
  refine ⟨φ,ρ,r,c,hφ,fun j => (hs j).2.2.2.1,?_,hc,he,hl,hρ,
    squeeze_zero (fun j => (hs j).1.le) (fun j => (hs j).2.1.le) hq0,slow,?_,?_,?_⟩
  · intro j
    exact ⟨(hs j).1,(hs j).2.2.1,hr j,(hrt j).trans_lt (by nlinarith [(hs j).1,(hq' j).2])⟩
  · intro a b pa ab
    have H := ENNReal.Tendsto.sub (slow b (pa.trans ab)) (slow a pa) (.inl ENNReal.ofReal_ne_top)
    rw [tsub_self] at H
    apply H.congr'
    filter_upwards [(slow a pa).eventually (gt_mem_nhds ENNReal.ofReal_lt_top)] with j hj
    have hi := ball_subset_ball (x := x) (mul_le_mul_of_nonneg_right ab.le (hs j).1.le)
    change mass h (u (φ j)) (ball x (b * ρ j)) - mass h (u (φ j)) (ball x (a * ρ j)) = _
    conv_lhs => lhs; rw [← diff_union_of_subset hi]
    unfold mass
    rw [lintegral_union measurableSet_ball disjoint_sdiff_left]
    exact ENNReal.add_sub_cancel_right (ne_of_lt hj)
  · exact squeeze_zero (fun j => div_nonneg (hr j).le (hs j).1.le)
      (fun j => (div_le_iff₀ (hs j).1).mpr (hrt j)) hq0
  · have H := hq0.add hq0
    rw [zero_add] at H
    refine squeeze_zero (fun j => div_nonneg dist_nonneg (hs j).1.le) (fun j => ?_) H
    rw [div_le_iff₀ (hs j).1,add_mul]
    have hp := (hs j).1
    have ht := hrt j
    have hqj := (hq' j).2
    by_contra! bad
    have hout : ρ j ≤ ρ j / q j := by rw [le_div_iff₀ (hq j)]; nlinarith
    have dis : Disjoint (ball (c j) (r j)) (ball x (q j * ρ j)) := by
      apply disjoint_left.mpr
      intro z hz hz'
      rw [mem_ball,dist_comm] at hz
      rw [mem_ball] at hz'
      linarith [dist_triangle (c j) z x]
    have sub : ball (c j) (r j) ⊆ ball x (ρ j / q j) := by
      intro z hz
      rw [mem_ball] at hz ⊢
      nlinarith [mem_closedBall.mp (hc j),dist_triangle z (c j) x]
    have bound := (separated_mass h measurableSet_ball dis sub
      (ball_subset_ball (show q j * ρ j ≤ ρ j / q j by nlinarith))).trans (hs j).2.2.2.2.2
    rw [he j] at bound
    have hh := (add_le_add le_rfl (hs j).2.2.2.2.1).trans bound
    rw [← ENNReal.ofReal_add (by linarith) (by linarith [(hq' j).1])] at hh
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith [(hq' j).1])).mpr (by linarith [(hq' j).1])).not_ge hh


open P201Specs P201Specs.Elliptic
def aff (c : Plane) (r : ℝ) (z : Plane) := c + r • z

lemma first_aff (c : Plane) (r : ℝ) (f : Plane → ℝ) (i : Fin 2) (z : Plane) :
    firstPartial (f ∘ aff c r) i z = r * firstPartial f i (aff c r z) := by
  change fderiv ℝ (fun y : Plane => (fun w => f (c + w)) (r • y)) z _ = _
  rw [fderiv_comp_smul (f := fun w : Plane => f (c + w)) r, fderiv_comp_add_left]
  rfl

lemma second_aff (c : Plane) {r : ℝ} (hr : 0 < r) (f : Plane → ℝ) (i : Fin 2) (z : Plane) :
    secondPartial (f ∘ aff c r) i i z = r^2 * secondPartial f i i (aff c r z) := by
  letI := invertibleOfNonzero hr.ne'
  have H : firstPartial (f ∘ aff c r) i = r • (firstPartial f i ∘ aff c r) :=
    funext (first_aff c r f i)
  unfold secondPartial
  rw [H]
  conv_lhs => unfold firstPartial; rw [fderiv_const_smul_of_invertible]
  change r * firstPartial (firstPartial f i ∘ aff c r) i z = _
  rw [first_aff]; ring

lemma zoom_flat [CompactSpace N] {c : Plane} {r : ℝ} (hr : 0 < r)
    {v : Plane → N} (hv : FlatHarmonic h v (ball x R)) {U : Set Plane}
    (ho : IsOpen U) (hi : MapsTo (aff c r) U (ball x R)) :
    FlatHarmonic h (zoom v c r) U := by
  have hd : ContDiff ℝ ∞ (aff c r) := by unfold aff; fun_prop
  have hs : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ (zoom v c r) U :=
    hv.1.comp hd.contMDiff.contMDiffOn hi
  refine ⟨hs,?_⟩
  obtain ⟨n,e,he,_,hi'⟩ := Support.existsEuclideanEmbedding N
  let E : Imm N n := ⟨e,he,hi'⟩
  have eq : EquationIff h E := fun w s h₁ h₂ z hz => E.harmonicIff h h₁ h₂ hz
  intro z hz
  apply (eq _ _ ho hs z hz).mpr
  have H := (eq _ _ isOpen_ball hv.1 _ (hi hz)).mp (hv.2 _ (hi hz))
  intro i
  have ec (k) : component E.val (zoom v c r) k = component E.val v k ∘ aff c r := rfl
  simp only [ec,second_aff c hr,first_aff,← Finset.mul_sum]
  rw [H i]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold zoom aff
  ring

lemma zoom_mass {c : Plane} {r : ℝ} (hr : 0 < r)
    {v : Plane → N} (hv : FlatHarmonic h v (ball x R)) {U : Set Plane}
    (hm : MeasurableSet U) (hi : MapsTo (aff c r) U (ball x R)) :
    mass h (zoom v c r) U = mass h v (aff c r '' U) := by
  let L := r • ContinuousLinearMap.id ℝ Plane
  have hd (z : Plane) : HasFDerivAt (aff c r) L z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r).const_add c
  have det : |L.det| = r^2 := by
    change |LinearMap.det (r • (LinearMap.id : Plane →ₗ[ℝ] Plane))| = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
    simp [Plane,Ambient,abs_of_pos hr]
  have inj : Function.Injective (aff c r) :=
    fun _ _ he => smul_right_injective _ hr.ne' (add_left_cancel he)
  unfold mass
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (f' := fun _ => L) (fun z _ => (hd z).hasFDerivWithinAt) inj.injOn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hm] with z hz
  have hu := (hv.1 _ (hi hz)).contMDiffAt (isOpen_ball.mem_nhds (hi hz))
  have he (a) : partialMap (zoom v c r) a z = r • partialMap v a (aff c r z) := by
    have h' := mfderiv_comp_apply z (hu.mdifferentiableAt (by simp))
      ((hd z).differentiableAt.mdifferentiableAt) (ax a)
    rw [mfderiv_eq_fderiv, (hd z).fderiv] at h'
    refine h'.trans ?_
    change mfderiv 𝓘(ℝ, Plane) N.model v (aff c r z) (r • ax a) = _
    let A : Plane →L[ℝ] Tangent N (v (aff c r z)) := mfderiv 𝓘(ℝ, Plane) N.model v (aff c r z)
    exact A.map_smul r (ax a)
  rw [det,← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  unfold density
  simp only [Fin.sum_univ_two,he]
  unfold zoom aff
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma aff_dist (c : Plane) {r : ℝ} (hr : 0 < r) (z y : Plane) :
    dist (aff c r z) (aff c r y) = r * dist z y := by
  simp [aff,dist_eq_norm,← smul_sub,norm_smul,abs_of_pos hr]

lemma aff_ball (c : Plane) {r : ℝ} (hr : 0 < r) (y : Plane) (t : ℝ) :
    aff c r '' ball y t = ball (aff c r y) (r*t) := by
  ext z
  obtain ⟨w,rfl⟩ : ∃ w, aff c r w = z :=
    ⟨r⁻¹ • (z-c), by simp [aff,smul_inv_smul₀ hr.ne']⟩
  rw [Function.Injective.mem_set_image (show Function.Injective (aff c r) from
    fun _ _ he => smul_right_injective _ hr.ne' (add_left_cancel he)),mem_ball,mem_ball,
    aff_dist c hr,mul_lt_mul_iff_right₀ hr]


variable {h} {ρ r : ℕ → ℝ} {c : ℕ → Plane}
namespace Scales
variable (H : Scales h u x R α δ ρ r c)
include H

lemma subseq {φ : ℕ → ℕ} (hp : StrictMono φ) :
    Scales h (u ∘ φ) x R α δ (ρ ∘ φ) (r ∘ φ) (c ∘ φ) :=
  ⟨fun j => H.pos (φ j),fun j => H.center (φ j),fun j => H.exact_mass (φ j),
    fun j => H.least (φ j), H.decreasing.comp_strictMono hp,H.shrink.comp hp.tendsto_atTop,
    fun L hl => (H.slow L hl).comp hp.tendsto_atTop,
    fun a b ha hb => (H.collar a b ha hb).comp hp.tendsto_atTop,
    H.small.comp hp.tendsto_atTop,H.near.comp hp.tendsto_atTop⟩

lemma radius (j) : 0 < r j := (H.pos j).2.2.1

lemma exhaust (K : Set Plane) (hk : IsCompact K) :
    ∀ᶠ j in atTop, K ⊆ ball (0 : Plane) (ρ j / 2 / r j) := by
  obtain ⟨A,hA⟩ := hk.isBounded.exists_norm_le
  have ht := H.small.mul_const A
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with j hj
  intro z hz
  rw [mem_ball,dist_zero_right]
  refine (hA z hz).trans_lt ?_
  change r j / ρ j * A < 1/2 at hj
  rw [div_mul_eq_mul_div,div_lt_iff₀ (H.pos j).1] at hj
  rw [lt_div_iff₀ (H.radius j)]
  linarith

lemma into (j) : MapsTo (aff (c j) (r j)) (ball 0 (ρ j / 2 / r j)) (ball x (ρ j)) := by
  intro z hz
  rw [mem_ball,dist_zero_right,lt_div_iff₀ (H.radius j)] at hz
  have he : dist (aff (c j) (r j) z) (c j) = r j * ‖z‖ := by
    simpa [aff] using aff_dist (c j) (H.radius j) z 0
  rw [mem_ball]
  linarith [dist_triangle (aff (c j) (r j) z) (c j) x,mem_closedBall.mp (H.center j)]

lemma inner (j) : ball x (ρ j) ⊆ ball x R :=
  ball_subset_ball (by linarith [(H.pos j).1,(H.pos j).2.1])

lemma centers (z : Plane) : ∀ᶠ j in atTop, aff (c j) (r j) z ∈ closedBall x (ρ j / 2) := by
  have ht := (H.small.mul_const ‖z‖).add H.near
  rw [zero_mul,zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with j hj
  change r j / ρ j * ‖z‖ + dist (c j) x / ρ j < 1/2 at hj
  rw [div_mul_eq_mul_div,← add_div,div_lt_iff₀ (H.pos j).1] at hj
  have he : dist (aff (c j) (r j) z) (c j) = r j * ‖z‖ := by
    simpa [aff] using aff_dist (c j) (H.radius j) z 0
  rw [mem_closedBall]
  linarith [dist_triangle (aff (c j) (r j) z) (c j) x]

end Scales

def WeakZoom (h : RiemannianMetric N) (u : ℕ → Plane → N) (c : ℕ → Plane)
    (r : ℕ → ℝ) (ν : Measure Plane) : Prop :=
  ∀ U, MeasurableSet U → IsCompact (closure U) → ν (frontier U) = 0 →
    Tendsto (fun j => mass h (zoom (u j) (c j) (r j)) U) atTop (𝓝 (ν U))

lemma drop (H : Scales h u x R α δ ρ r c) (hu : ∀ j, FlatHarmonic h (u j) (ball x R))
    {ν : Measure Plane} [IsFiniteMeasure ν] (hw : WeakZoom h u c r ν) (z : Plane) :
    ν {z} ≤ ENNReal.ofReal (α - δ) := by
  obtain ⟨s,hs,hz⟩ := exists_null_frontier_thickening ν {z} one_pos
  rw [thickening_singleton] at hz
  have hk := isCompact_closedBall z s
  have hk' := hk.of_isClosed_subset isClosed_closure
    (closure_minimal ball_subset_closedBall isClosed_closedBall)
  apply (measure_mono (singleton_subset_iff.mpr (mem_ball_self hs.1))).trans
  apply le_of_tendsto (hw _ measurableSet_ball hk' hz)
  filter_upwards [H.exhaust _ hk,H.centers z] with j hj hy
  have hi := ball_subset_closedBall.trans hj
  rw [zoom_mass h (H.radius j) (hu j) measurableSet_ball
    (fun _ hx => H.inner j (H.into j (hi hx))), aff_ball _ (H.radius j)]
  exact (H.least j _ hy _ (mul_lt_of_lt_one_right (H.radius j) hs.2)).le

lemma exterior (H : Scales h u x R α δ ρ r c) (hu : ∀ j, FlatHarmonic h (u j) (ball x R))
    {ν : Measure Plane} [IsFiniteMeasure ν] (hw : WeakZoom h u c r ν)
    (hd : 0 < δ) (ha : δ ≤ α) :
    ν (closedBall (0 : Plane) 1)ᶜ ≤ ENNReal.ofReal δ := by
  by_contra! bad
  obtain ⟨K,hK,hk,hl⟩ := isClosed_closedBall.isOpen_compl.measurableSet.exists_lt_isCompact bad
  obtain ⟨U,hU,ho,hc,hi,hz⟩ := continuity_neighborhood ν hk isClosed_closedBall.isOpen_compl hK
  have ht := (hw U ho.measurableSet hc hz).add
    (tendsto_const_nhds (x := ENNReal.ofReal (α - δ)))
  have hm := H.slow 1 one_pos
  simp only [one_mul] at hm
  have le : ν U + ENNReal.ofReal (α - δ) ≤ ENNReal.ofReal α := by
    apply le_of_tendsto_of_tendsto ht hm
    filter_upwards [H.exhaust _ hc] with j hj
    let w := zoom (u j) (c j) (r j)
    let D := ball (0 : Plane) (ρ j / 2 / r j)
    have hD : MapsTo (aff (c j) (r j)) D (ball x R) := fun _ hx => H.inner j (H.into j hx)
    have h1 : ball (0 : Plane) 1 ⊆ D := by
      apply ball_subset_ball
      rw [le_div_iff₀ (H.radius j),one_mul]
      exact (H.pos j).2.2.2.le
    have he : mass h w (ball 0 1) = ENNReal.ofReal (α - δ) := by
      unfold w
      rw [zoom_mass h (H.radius j) (hu j) measurableSet_ball (fun _ hx => hD (h1 hx)),
        aff_ball _ (H.radius j)]
      simpa [aff] using H.exact_mass j
    have hdj : Disjoint U (ball (0 : Plane) 1) :=
      disjoint_left.mpr fun _ hx hy => hi (subset_closure hx) (ball_subset_closedBall hy)
    change mass h w U + ENNReal.ofReal (α - δ) ≤ _
    rw [← he]
    refine (separated_mass h measurableSet_ball hdj (subset_closure.trans hj) h1).trans ?_
    unfold w
    rw [zoom_mass h (H.radius j) (hu j) measurableSet_ball hD]
    exact mass_mono h _ (H.into j).image_subset
  have eq : ENNReal.ofReal α = ENNReal.ofReal δ + ENNReal.ofReal (α - δ) := by
    rw [← ENNReal.ofReal_add hd.le (sub_nonneg.mpr ha),add_sub_cancel]
  rw [eq] at le
  exact (hl.trans_le (measure_mono hU)).not_ge ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp le)


theorem extract : extraction := by
  intro N _ h ε δ plane hd he u x R B μ hp α ha hm
  have hf := hp.2.1
  obtain ⟨φ,ρ,r,c,hφ,hu,H⟩ := select h hp hm hd (.inl (by linarith))
  let w (j : ℕ) := zoom (u (φ j)) (c j) (r j)
  let d (j : ℕ) := ρ j / 2 / r j
  have base (j) : FlatHarmonic h (w j) (ball 0 (d j)) ∧ mass h (w j) (ball 0 (d j)) ≤ B := by
    have hi : MapsTo (aff (c j) (r j)) (ball 0 (d j)) (ball x R) :=
      fun _ hz => H.inner j (H.into j hz)
    refine ⟨zoom_flat h (H.radius j) (hu j).1 isOpen_ball hi,?_⟩
    unfold w
    rw [zoom_mass h (H.radius j) (hu j).1 measurableSet_ball hi]
    exact (mass_mono h _ hi.image_subset).trans (hu j).2
  obtain ⟨ψ,v,S,hψ,hv,hb,hs,hS,ν,hν,hat,hw,hdif⟩ :=
    plane w (fun _ => 0) d B hf H.exhaust base
  have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hf hν)⟩
  have H' := H.subseq hψ
  have hu' (j) : FlatHarmonic h ((u ∘ φ ∘ ψ) j) (ball x R) := (hu (ψ j)).1
  have hw' : WeakZoom h (u ∘ φ ∘ ψ) (c ∘ ψ) (r ∘ ψ) ν := by
    intro U hU hk hz
    apply (hw U hU hk hz).congr'
    filter_upwards [hψ.tendsto_atTop.eventually (H.exhaust _ hk)] with j hj
    rw [inter_eq_self_of_subset_left (subset_closure.trans hj)]
    rfl
  have hout := exterior H' hu' hw' hd (by linarith)
  refine ⟨φ ∘ ψ,ρ ∘ ψ,r ∘ ψ,c ∘ ψ,v,S,ν,hφ.comp hψ,H',
    hv,hb,hs,hS,hν,hat,hw',hdif,drop H' hu' hw',hout,?_⟩
  intro z hz
  have ho : z ∈ (closedBall (0 : Plane) 1)ᶜ := by simpa using hz
  have hn : z ∉ S := by
    rw [hat]
    exact not_le.mpr (((measure_mono (singleton_subset_iff.mpr ho)).trans hout).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)))
  rw [hdif _ (measurableSet_singleton z) (disjoint_singleton_left.mpr hn)]
  exact setLIntegral_measure_zero _ _ (measure_singleton z)

end IndexGeometry.GEO12.BubbleScale
