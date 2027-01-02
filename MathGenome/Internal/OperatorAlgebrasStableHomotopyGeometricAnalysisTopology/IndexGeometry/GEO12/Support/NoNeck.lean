import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BubbleScale
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD03_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NoNeck
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.BubbleScale
open HarmonicDisk Geometry BubbleBase Neck
namespace Gap
open HarmonicDisk.Polar
open private e A B sq columns harmonic_aux symbol from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RemovalPolar

variable {N : Manifold} {h : RiemannianMetric N} {u : Plane → N} {c : Plane}
  {T a b η : ℝ}

lemma period_polar (c : Plane) (t : ℝ) :
    Function.Periodic (fun θ => polarMap c (pt t θ)) period := by
  intro θ
  simp [polarMap, A, B, pt, period, Real.cos_add_two_pi, Real.sin_add_two_pi]

def box (a b : ℝ) := planeEquiv ⁻¹' (Icc a b ×ˢ Ioc 0 period)

lemma box_inj (c : Plane) (a b : ℝ) : InjOn (polarMap c) (box a b) := by
  intro x hx y hy he
  have ht := congrArg (fun z => dist z c) he
  simp only [radius, Real.exp_eq_exp, neg_inj] at ht
  have hp : A x = A y ∧ B x = B y := by
    have h0 := congrArg (fun z : Plane => z 0) (add_left_cancel he :
      A x • e 0 + B x • e 1 = A y • e 0 + B y • e 1)
    have h1 := congrArg (fun z : Plane => z 1) (add_left_cancel he :
      A x • e 0 + B x • e 1 = A y • e 0 + B y • e 1)
    constructor
    · simpa [e] using h0
    · simpa [e] using h1
  simp only [A,B,ht,mul_right_inj' (Real.exp_pos _).ne'] at hp
  have arg (z : Plane) (hz : z ∈ box a b) :
      Complex.arg (Real.cos (z 1 - Real.pi) + Real.sin (z 1 - Real.pi) * Complex.I) =
        z 1 - Real.pi := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    apply Complex.arg_cos_add_sin_mul_I
    have hz : z 1 ∈ Ioc 0 (2 * Real.pi) := hz.2
    constructor <;> linarith [hz.1,hz.2]
  have ha := arg x hx
  rw [Real.cos_sub, Real.sin_sub, hp.1, hp.2, ← Real.cos_sub, ← Real.sin_sub, arg y hy] at ha
  ext i
  fin_cases i
  · exact ht
  · exact (sub_left_inj.mp ha).symm

lemma det_polar (c x : Plane) :
    |(fderiv ℝ (polarMap c) x).det| = dist (polarMap c x) c ^ 2 := by
  let L := fderiv ℝ (polarMap c) x
  let β := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have mat (i j : Fin 2) : LinearMap.toMatrix β β L.toLinearMap i j = L (e j) i := by
    rw [LinearMap.toMatrix_apply]
    simp [β,e]
  change |L.toLinearMap.det| = _
  rw [← LinearMap.det_toMatrix β, Matrix.det_fin_two, mat, mat, mat, mat, radius, ← sq x]
  unfold L
  rw [(columns c x).1,(columns c x).2]
  simp [e]
  rw [abs_of_nonpos (by nlinarith [sq_nonneg (A x), sq_nonneg (B x)])]
  ring

lemma box_energy (hu : FlatHarmonic h u (ball c T))
    (hi : ∀ x ∈ slab (Icc a b), polarMap c x ∈ ball c T) :
    mass h u (polarMap c '' box a b) ≤ energy h (u ∘ polarMap c) (Icc a b) := by
  have hm : MeasurableSet (box a b) :=
    (measurableSet_Icc.prod measurableSet_Ioc).preimage planeEquiv.measurable
  let f := fun z => ENNReal.ofReal (density h (u ∘ polarMap c) (planeEquiv.symm z))
  have hc : ContinuousOn f (Icc a b ×ˢ Ioc 0 period) := by
    have hs := hu.1.comp (Polar.smooth c).contMDiff.contMDiffOn
      (show MapsTo (polarMap c) (polarMap c ⁻¹' ball c T) (ball c T) from fun _ hx => hx)
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((densitySmooth h (isOpen_ball.preimage (Polar.smooth c).continuous) hs).continuousOn.comp
        pt_cont.continuousOn (fun _ hz => hi _ hz.1))
  have eq : mass h u (polarMap c '' box a b) =
      ∫⁻ z in box a b, f (planeEquiv z) := by
    unfold mass
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
      (f' := fderiv ℝ (polarMap c))
      (fun x _ => ((Polar.smooth c).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (box_inj c a b)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hm] with x hx
    have hy := hi x hx.1
    have hs := congrArg (fun t : ℝ => t^2)
      (Polar.scale h ((hu.1 _ hy).contMDiffAt (isOpen_ball.mem_nhds hy)) (x := x) (c := c))
    simp only [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (density_nonneg _ _ _))] at hs
    simp only [f,MeasurableEquiv.symm_apply_apply,det_polar]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    linarith
  rw [eq,box,planeMeasure.setLIntegral_comp_preimage_emb planeEquiv.measurableEmbedding,
    Measure.volume_eq_prod, setLIntegral_prod f
      (hc.aemeasurable (measurableSet_Icc.prod measurableSet_Ioc))]
  exact lintegral_mono fun t => lintegral_mono_set Ioc_subset_Icc_self

lemma lift_point {y : Plane} (hy : y ≠ c) :
    ∃ x, polarMap c x = y ∧ x 1 ∈ Ioc 0 period := by
  obtain ⟨x,rfl⟩ := Polar.onto c y hy
  obtain ⟨θ,hθ,he⟩ := (period_polar c (x 0)).exists_mem_Ioc
    (by unfold period; positivity) (x 1) 0
  rw [zero_add] at hθ
  exact ⟨pt (x 0) θ, he.symm.trans (congrArg _ (pt_eta x)), hθ⟩

/-- A disk smooth across its center supplies the zero flux on the entire end. -/
lemma cylinder [CompactSpace N] (hT : 0 < T) (hu : FlatHarmonic h u (ball c T)) :
    ∃ M, Harmonic h (u ∘ polarMap c) (Ioi (-Real.log (T/2))) M := by
  let I := Ioi (-Real.log (T/2))
  have hi : MapsTo (polarMap c) (slab I) (ball c (T/2)) := by
    intro x hx
    rw [mem_ball, radius]
    exact (Real.exp_lt_exp.mpr (neg_lt.mp (show -Real.log (T/2) < x 0 from hx))).trans_eq
      (Real.exp_log (half_pos hT))
  have sub : closedBall c (T/2) ⊆ ball c T := closedBall_subset_ball (half_lt_self hT)
  have H : MapsTo (polarMap c) (slab I) (ball c T) :=
    fun _ hx => sub (ball_subset_closedBall (hi hx))
  have hs (y) (hy : y ∈ ball c T) := (hu.1 y hy).contMDiffAt (isOpen_ball.mem_nhds hy)
  have hf := hu.1.comp (Polar.smooth c).contMDiff.contMDiffOn H
  have hp (t) (_ : t ∈ I) : Function.Periodic (fun θ => (u ∘ polarMap c) (pt t θ)) period :=
    fun θ => congrArg u (period_polar c t θ)
  have he (x) (hx : x ∈ slab I) : tension h (u ∘ polarMap c) x = 0 :=
    harmonic_aux h (by filter_upwards [isOpen_ball.mem_nhds (H hx)] with y hy using hs y hy)
      (hu.2 _ (H hx)) (symbol h _) (fun _ => rfl)
  have hd (x) (hx : x ∈ slab I) := Polar.scale h (x := x) (c := c) (hs _ (H hx))
  let f := fun y => dist y c * Real.sqrt (2 * density h u y)
  have hc : ContinuousOn f (ball c T) :=
    (continuous_id.dist continuous_const).continuousOn.mul
      (continuousOn_const.mul (densitySmooth h isOpen_ball hu.1).continuousOn).sqrt
  have ht : Tendsto f (𝓝[≠] c) (𝓝 0) := by
    have hh := hc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hT))
    simpa only [f,dist_self,zero_mul] using (hh.continuousWithinAt (s := {c}ᶜ)).tendsto
  have hz := fluxZero h (v := u ∘ polarMap c) (a := -Real.log (T/2))
    (removalFlux N h _ _ hf hp he) (uniformTail h (radius c) hd ht)
  obtain ⟨M,hM⟩ := (isCompact_closedBall c (T/2)).bddAbove_image (hc.mono sub)
  refine ⟨M,hf,hp,fun x hx => he x (show x 0 ∈ I from interior_subset (show x 0 ∈ interior I from hx)),
    fun t ht => hz t (interior_subset ht),?_⟩
  intro x hx
  have hx' : x ∈ slab I := show x 0 ∈ I from interior_subset (show x 0 ∈ interior I from hx)
  rw [hd x hx']
  exact hM (mem_image_of_mem f (ball_subset_closedBall (hi hx')))

lemma theta_bound {v : Plane → N} {I : Set ℝ} {M t d : ℝ}
    (hv : Harmonic h v I M) (ht : t ∈ interior I)
    (hs : ∀ θ, Real.sqrt (2 * density h v (pt t θ)) ≤ d) :
    theta h v t ≤ d^2 * period := by
  rw [hv.theta_eq ht]
  have hp : 0 ≤ period := by unfold period; positivity
  have hm : volume.real (Icc (0 : ℝ) period) = period := by
    simp [Real.volume_real_Icc_of_le hp]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := d^2) measure_Icc_lt_top ?_).trans
    (by rw [hm])
  intro θ _
  have hn (i : Fin 2) : 0 ≤ square h v i (pt t θ) := by
    unfold square
    by_cases hz : partialMap v i (pt t θ) = 0
    · simp [hz]
    exact (h.positive _ _ hz).le
  rw [Real.norm_eq_abs, abs_of_nonneg (hn 1)]
  have hb := (Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (density_nonneg h v (pt t θ)))).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs θ) 2)
  have hn' := hn 0
  simp only [density, Fin.sum_univ_two, square] at *
  linarith

lemma patch [CompactSpace N] {ε C m : ℝ}
    (hg : ∀ (v : Plane → N) y r, Small h v y r ε →
      ∀ z ∈ ball y (r / 2), r * Real.sqrt (2 * density h v z) ≤
        C * Real.sqrt (∫ w in ball y r, density h v w))
    (hC : 0 < C) (hm : m ≤ ε) (hu : FlatHarmonic h u (ball c T))
    (x : Plane) (hx : dist (polarMap c x) c ≤ T/4)
    (hb : mass h u (ball (polarMap c x) (dist (polarMap c x) c / 2)) < ENNReal.ofReal m) :
    Real.sqrt (2 * density h (u ∘ polarMap c) x) ≤ 2*C*Real.sqrt m := by
  let y := polarMap c x
  have hy : 0 < dist y c := by unfold y; rw [radius]; positivity
  have hsub : closedBall y (dist y c / 2) ⊆ ball c T := by
    intro z hz
    rw [mem_closedBall] at hz
    change dist y c ≤ T/4 at hx
    exact mem_ball.mpr ((dist_triangle z y c).trans_lt (by linarith))
  have hs := disk_small h hu isOpen_ball (half_pos hy) hsub hb
  have hs' : Small h u y (dist y c / 2) ε :=
    ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.trans_le hm⟩
  have H := (hg u y _ hs' y (mem_ball_self (half_pos (half_pos hy)))).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2.2.2.2.le) hC.le)
  have hin := hsub (mem_closedBall_self (half_pos hy).le)
  rw [Polar.scale h ((hu.1 _ hin).contMDiffAt (isOpen_ball.mem_nhds hin))]
  change dist y c * Real.sqrt (2 * density h u y) ≤ _
  linarith

variable {w : ℕ → Plane → N} {x : Plane} {R α δ ε m d : ℝ} {B : ℝ≥0∞}
    {μ ν : Measure Plane} {ρ r : ℕ → ℝ} {p : ℕ → Plane} {v : Plane → N} {S : Set Plane}

lemma inner (hp : Parent h w x R B μ) (H : Scales h w x R α δ ρ r p)
    (hc : Child h (fun j => zoom (w j) (p j) (r j)) ε α δ B v S ν) (hm : 0 < m) :
    ∃ K : ℝ, 2 < K ∧ ∀ᶠ j in atTop, ∀ y, dist y (p j) = K*r j →
      mass h (w j) (ball y (dist y (p j)/2)) < ENNReal.ofReal m := by
  have hf := ne_top_of_le_ne_top hp.2.1 hc.bound
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hf⟩
  obtain ⟨F,_,hF,hf'⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt hf
    (ENNReal.ofReal_pos.mpr hm).ne'
  obtain ⟨A,hA⟩ := hF.isBounded.exists_norm_le
  let K := 4 + 2*|A|
  have hK : 2 < K := by unfold K; linarith [abs_nonneg A]
  let D := closedBall (0 : Plane) (2*K) \ ball 0 (K/2)
  have hD : IsCompact D := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have hsub : D ⊆ Fᶜ := by
    intro z hz hz'
    have ht := hz.2
    rw [mem_ball,dist_zero_right] at ht
    unfold K at ht
    linarith [hA z hz',le_abs_self A]
  obtain ⟨U,hU,ho,hk,hi,hz⟩ := continuity_neighborhood ν hD hF.isClosed.isOpen_compl hsub
  have hl := (measure_mono (show U ⊆ univ \ F from
    fun z hz => ⟨mem_univ _, hi (subset_closure hz)⟩)).trans_lt hf'
  refine ⟨K,hK,?_⟩
  filter_upwards [hp.2.2.2.1,H.exhaust _ hk,
    (hc.weak U ho.measurableSet hk hz).eventually (gt_mem_nhds hl)] with j hu hj hj'
  intro y hy
  have hr := H.radius j
  have hmap : MapsTo (aff (p j) (r j)) U (ball x R) :=
    fun _ ha => H.inner j (H.into j (hj (subset_closure ha)))
  change mass h (zoom (w j) (p j) (r j)) U < _ at hj'
  rw [zoom_mass h hr hu.1 ho.measurableSet hmap] at hj'
  refine lt_of_le_of_lt (mass_mono h _ ?_) hj'
  intro z hz'
  rw [mem_ball,hy] at hz'
  obtain ⟨l,rfl⟩ : ∃ l, aff (p j) (r j) l = z :=
    ⟨(r j)⁻¹ • (z-p j), by simp [aff,smul_inv_smul₀ hr.ne']⟩
  refine ⟨l,hU ?_,rfl⟩
  have he := aff_dist (p j) hr l 0
  simp only [aff,smul_zero,add_zero] at he
  have he' : dist (aff (p j) (r j) l) (p j) = r j * dist l 0 := he
  have h1 := dist_triangle (aff (p j) (r j) l) y (p j)
  have h2 := dist_triangle y (aff (p j) (r j) l) (p j)
  rw [dist_comm y (aff (p j) (r j) l)] at h2
  constructor
  · rw [mem_closedBall,← mul_le_mul_iff_right₀ hr]
    linarith [mul_pos (show 0 < K by linarith) hr]
  · rw [mem_ball,not_lt,← mul_le_mul_iff_right₀ hr]
    linarith

lemma outer (hp : Parent h w x R B μ) (H : Scales h w x R α δ ρ r p)
    (ha : μ {x} = ENNReal.ofReal α) (had : δ ≤ α) (hd : 0 < δ) (hd' : δ < d)
    (hm : 0 < m) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in atTop,
      FlatHarmonic h (w j) (ball (p j) T) ∧
      (∀ y, 2*r j ≤ dist y (p j) → dist y (p j) ≤ T/4 →
        mass h (w j) (ball y (dist y (p j)/2)) < ENNReal.ofReal d) ∧
      ∀ y, dist y (p j) = T/4 →
        mass h (w j) (ball y (dist y (p j)/2)) < ENNReal.ofReal m := by
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hp.2.1 hp.2.2.1)⟩
  have hα : 0 < α := hd.trans_le had
  obtain ⟨t,ht,hμ,hz⟩ := good_radius μ (x := x)
    (δ := ENNReal.ofReal (α + min (d-δ) m))
    (by rw [ha]; apply (ENNReal.ofReal_lt_ofReal_iff (by have := sub_pos.mpr hd'; positivity)).mpr
        exact lt_add_of_pos_right _ (lt_min (sub_pos.mpr hd') hm)) hp.1
  have ht0 := ht.1
  have htend := hp.2.2.2.2 t ht hz
  have hdisk : μ (ball x t) < ENNReal.ofReal d + ENNReal.ofReal (α-δ) := by
    rw [← ENNReal.ofReal_add (hd.trans hd').le (sub_nonneg.mpr had)]
    exact hμ.trans_le (ENNReal.ofReal_le_ofReal (by linarith [min_le_left (d-δ) m]))
  have hgap : μ (ball x t) < ENNReal.ofReal m + ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_add hm.le hα.le]
    exact hμ.trans_le (ENNReal.ofReal_le_ofReal (by linarith [min_le_right (d-δ) m]))
  have hs := H.slow 1 one_pos
  simp only [one_mul] at hs
  refine ⟨t/2,half_pos ht0,?_⟩
  filter_upwards [hp.2.2.2.1,H.shrink.eventually (gt_mem_nhds (show 0 < t/64 by positivity)),
    htend.eventually (gt_mem_nhds hdisk),
    htend.eventually_lt ((tendsto_const_nhds (x := ENNReal.ofReal m)).add hs) hgap]
    with j hu hj hdj hgj
  change ρ j < t/64 at hj
  have hc := mem_closedBall.mp (H.center j)
  have hr := (H.pos j).2.2.2
  have hsub : ball (p j) (t/2) ⊆ ball x t := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle z (p j) x).trans_lt (by linarith [mem_ball.mp hz]))
  have sub (y) (hy : dist y (p j) ≤ t/2/4) :
      ball y (dist y (p j)/2) ⊆ ball x t := by
    intro z hz
    apply hsub
    exact mem_ball.mpr ((dist_triangle z y (p j)).trans_lt (by linarith [mem_ball.mp hz]))
  have hsub' := hsub.trans (ball_subset_ball ht.2.le)
  refine ⟨⟨hu.1.1.mono hsub', fun _ hz => hu.1.2 _ (hsub' hz)⟩,?_,?_⟩
  · intro y hy hy'
    have dis : Disjoint (ball y (dist y (p j)/2)) (ball (p j) (r j)) := by
      apply disjoint_left.mpr
      intro z hz hw
      rw [mem_ball,dist_comm] at hz
      linarith [mem_ball.mp hw,dist_triangle y z (p j)]
    have hh := separated_mass h (u := w j) measurableSet_ball dis (sub y hy')
      ((ball_subset_ball (by linarith : r j ≤ t/2)).trans hsub)
    rw [H.exact_mass] at hh
    exact lt_of_not_ge fun hn => (not_le.mpr hdj) ((add_le_add_left hn _).trans hh)
  · intro y hy
    have dis : Disjoint (ball y (dist y (p j)/2)) (ball x (ρ j)) := by
      apply disjoint_left.mpr
      intro z hz hw
      rw [mem_ball,dist_comm] at hz
      rw [dist_comm] at hc
      linarith [mem_ball.mp hw,dist_triangle y z (p j),dist_triangle z x (p j)]
    have hh := separated_mass h (u := w j) measurableSet_ball dis (sub y hy.le)
      (ball_subset_ball (by linarith : ρ j ≤ t))
    exact lt_of_not_ge fun hn => (not_le.mpr hgj) ((add_le_add_left hn _).trans hh)

lemma cover {s L k : ℝ} (hk : 0 < k)
    (hL : L = Real.exp 2 * k) (hc : dist c x ≤ s)
    (hs : 2*s ≤ Real.exp (-(a+2))) (hb : b = -Real.log k) :
    closedBall x s \ ball c L ⊆ polarMap c '' box (a+2) (b-2) := by
  intro y hy
  have h1 := mem_closedBall.mp hy.1
  have h2 := not_lt.mp (mt mem_ball.mpr hy.2)
  obtain ⟨z,rfl,hz⟩ := lift_point (dist_pos.mp ((show 0 < L by rw [hL]; positivity).trans_le h2))
  have hu := dist_triangle (polarMap c z) x c
  rw [dist_comm c x] at hc
  rw [radius] at hu h2
  refine ⟨z,⟨?_,hz⟩,rfl⟩
  change z 0 ∈ Icc (a+2) (b-2)
  constructor
  · exact neg_le_neg_iff.mp (Real.exp_le_exp.mp (hu.trans (by linarith : _ ≤ Real.exp (-(a+2)))))
  · have he : L = Real.exp (-(b-2)) := by
      rw [hb,show -(-Real.log k - 2) = 2 + Real.log k by ring,Real.exp_add,Real.exp_log hk,hL]
    rw [he,Real.exp_le_exp,neg_le_neg_iff] at h2
    exact h2

lemma finish {U : Set Plane} {q : ℝ} (hu : FlatHarmonic h u (ball c T))
    (hi : ∀ z ∈ slab (Icc a b), polarMap c z ∈ ball c T)
    (hs : U ⊆ polarMap c '' box (a+2) (b-2))
    (he : energy h (u ∘ polarMap c) (Icc a b) ≤ ENNReal.ofReal q)
    (hd : diamBound h (u ∘ polarMap c) (Icc (a+2) (b-2)) q) :
    mass h u U ≤ ENNReal.ofReal q ∧
      ∀ y ∈ U, ∀ z ∈ U, distance h (u y) (u z) ≤ ENNReal.ofReal q := by
  constructor
  · refine le_trans (mass_mono h u (hs.trans (image_mono ?_))) ((box_energy hu hi).trans he)
    intro z hz
    have ht : z 0 ∈ Icc (a+2) (b-2) := hz.1
    exact ⟨show z 0 ∈ Icc a b from ⟨by linarith [ht.1],by linarith [ht.2]⟩,hz.2⟩
  · intro y hy z hz
    obtain ⟨y',hy',rfl⟩ := hs hy
    obtain ⟨z',hz',rfl⟩ := hs hz
    exact hd _ hy'.1 _ hz'.1

lemma threshold {q : ℝ} (hq : 0 < q) (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : Continuous f) (hz : f 0 = 0) : ∃ m : ℝ, 0 < m ∧ m ≤ ε ∧ f m ≤ q := by
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [hz] using (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have ev : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x ≤ ε ∧ f x ≤ q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε),
      ht.eventually (gt_mem_nhds hq)] with x hx hx' hx''
    exact ⟨hx,le_of_lt hx',le_of_lt hx''⟩
  exact ev.exists

end Gap
open Gap HarmonicDisk.Polar

theorem noNeck : noNeckType := by
  intro N _ h
  obtain ⟨η,γ,C,hη,_,hC,neck,_⟩ := harmonicNeck N h
  obtain ⟨E,G,hE,hG,grad⟩ := gradientEstimate h
  let g := fun m : ℝ => 2*G*Real.sqrt m
  obtain ⟨d,hd,hdE,hdη⟩ := threshold hη hE (f := g) (by unfold g; fun_prop) (by simp [g])
  refine ⟨d,hd,?_⟩
  intro ε δ hδ hδ' hδε u x R B μ hp α hα ha ρ r c v S ν H child q hq
  let F := fun m : ℝ => (g m)^2 * period
  obtain ⟨m,hm,hmE,hmq⟩ := threshold hq hE
    (f := fun m => max (C*(F m + F m)) (C*(Real.sqrt (F m) + Real.sqrt (F m))))
    (by unfold F g; fun_prop) (by simp [F,g])
  obtain ⟨hqe,hqd⟩ := max_le_iff.mp hmq
  obtain ⟨T,hT,out⟩ := outer hp H ha (by linarith) hδ hδ' hm
  obtain ⟨K,hK,inn⟩ := Gap.inner hp H child hm
  let a := -Real.log (T/4)
  let s := Real.exp (-(a+2))/2
  have hs : 0 < s := by unfold s; positivity
  have hK' : 0 < K := by linarith
  have hL : 1 < Real.exp 2 * K := by
    have := Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 2)
    nlinarith
  refine ⟨s,Real.exp 2 * K,hs,hL,?_⟩
  have hr0 : Tendsto r atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H.shrink
    · exact Eventually.of_forall fun j => (H.radius j).le
    · exact Eventually.of_forall fun j => by linarith [(H.pos j).1,(H.pos j).2.2.2]
  have hkr := hr0.const_mul K
  rw [mul_zero] at hkr
  filter_upwards [out,inn,H.shrink.eventually (gt_mem_nhds hs),
    hkr.eventually (gt_mem_nhds (show 0 < T/4 by positivity))] with j ho hi hj hk
  obtain ⟨hu,hmid,hout⟩ := ho
  have hc : dist (c j) x ≤ s := by
    change ρ j < s at hj
    linarith [mem_closedBall.mp (H.center j)]
  have hr := H.radius j
  change K*r j < T/4 at hk
  have hk' := mul_pos hK' hr
  let b := -Real.log (K*r j)
  have hab : a < b := neg_lt_neg (Real.log_lt_log hk' hk)
  have ha' : -Real.log (T/2) < a :=
    neg_lt_neg (Real.log_lt_log (by positivity) (by linarith))
  let I := Ioi (-Real.log (T/2))
  have sub : Icc a b ⊆ I := fun _ ht => ha'.trans_le ht.1
  obtain ⟨M,hv⟩ := cylinder hT hu
  have range (z : Plane) (hz : z ∈ slab (Icc a b)) :
      K*r j ≤ dist (polarMap (c j) z) (c j) ∧ dist (polarMap (c j) z) (c j) ≤ T/4 := by
    change z 0 ∈ Icc a b at hz
    rw [radius]
    constructor
    · exact (Real.exp_log hk').symm.le.trans (Real.exp_le_exp.mpr (le_neg.mp hz.2))
    · exact (Real.exp_le_exp.mpr (neg_le.mp hz.1)).trans_eq (Real.exp_log (show 0 < T/4 by positivity))
  have small (z : Plane) (hz : z ∈ slab (Icc a b)) :
      Real.sqrt (2 * density h (u j ∘ polarMap (c j)) z) ≤ η := by
    obtain ⟨h1,h2⟩ := range z hz
    exact (patch grad hG hdE hu z h2
      (hmid _ ((mul_le_mul_of_nonneg_right hK.le hr.le).trans h1) h2)).trans hdη
  have hv' := hv.restrict sub
  have hneck : Harmonic h (u j ∘ polarMap (c j)) (Icc a b) η :=
    ⟨hv'.smooth,hv'.periodic,hv'.equation,hv'.flux,
      fun z hz => small z (show z 0 ∈ Icc a b from interior_subset (show z 0 ∈ interior (Icc a b) from hz))⟩
  have endpoint (t) (ht : t ∈ Icc a b) (he : t = a ∨ t = b) :
      theta h (u j ∘ polarMap (c j)) t ≤ F m := by
    apply theta_bound hv (by rw [interior_Ioi]; exact sub ht) (d := g m)
    intro θ
    apply patch grad hG hmE hu _ (range (pt t θ) ht).2
    rcases he with rfl|rfl
    · apply hout
      rw [radius]
      change Real.exp (- -Real.log (T/4)) = _
      rw [neg_neg,Real.exp_log (by positivity)]
    · apply hi
      rw [radius]
      change Real.exp (- -Real.log (K*r j)) = _
      rw [neg_neg,Real.exp_log hk']
  have ta := endpoint a (left_mem_Icc.mpr hab.le) (.inl rfl)
  have tb := endpoint b (right_mem_Icc.mpr hab.le) (.inr rfl)
  obtain ⟨_,hen,hdiam⟩ := neck _ a b hab hneck
  apply finish hu (a := a) (b := b)
    (fun z hz => mem_ball.mpr ((range z hz).2.trans_lt (by linarith)))
    (cover hk' (by ring) hc (by unfold s; linarith) rfl)
  · exact hen.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (add_le_add ta tb) hC.le).trans hqe))
  · exact diamBound.mono hdiam ((mul_le_mul_of_nonneg_left
      (add_le_add (Real.sqrt_le_sqrt ta) (Real.sqrt_le_sqrt tb)) hC.le).trans hqd)

end IndexGeometry.GEO12.BubbleScale
