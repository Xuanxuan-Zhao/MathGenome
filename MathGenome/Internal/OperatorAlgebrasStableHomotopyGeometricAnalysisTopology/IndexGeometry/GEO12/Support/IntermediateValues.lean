import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CylinderCompact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.IntermediateValues

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace
namespace IndexGeometry.GEO12.IntermediateValues
open WeakCylinders TruncationEnergy CylinderCompact
variable {n : ℕ}

abbrev domain (n : ℕ) := Q (3/2) (0 : Point n)
abbrev early (n : ℕ) := Ioo (-2 : ℝ) (-1) ×ˢ Metric.ball (0 : Space n) 1
abbrev late (n : ℕ) := Q 1 (0 : Point n)

lemma early_sub : early n ⊆ domain n := by
  apply prod_mono _ (Metric.ball_subset_ball (by norm_num))
  intro t ht
  norm_num [mem_Ioo] at ht ⊢
  constructor <;> linarith

lemma late_sub : late n ⊆ domain n := by
  apply prod_mono _ (Metric.ball_subset_ball (by norm_num))
  intro t ht
  norm_num [mem_Ioo] at ht ⊢
  constructor <;> linarith

lemma finite_domain : volume (domain n) ≠ ⊤ := by
  have hs : domain n ⊆ Icc (0 - (3/2:ℝ)^2) 0 ×ˢ Metric.closedBall (0 : Space n) (3/2) :=
    prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  exact (lt_of_le_of_lt (measure_mono hs)
      (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top).ne

/-- Closed level sets retain their mass under a.e. convergence on a finite cylinder. -/
lemma retain {w : ℕ → Scalar n} {v : Scalar n} {S : Set (Point n)} {F : Set ℝ}
    (hs : S ⊆ domain n) (hf : IsClosed F)
    (hm : ∀ i, AEStronglyMeasurable (w i) (measureOn (domain n)))
    (ht : ∀ᵐ z ∂measureOn (domain n), Tendsto (fun j => w j z) atTop (𝓝 (v z)))
    {a : ℝ≥0∞} (ha : ∀ i, a ≤ measureOn S (w i ⁻¹' F)) :
    a ≤ measureOn S (v ⁻¹' F) := by
  let T (i : ℕ) := ⋃ j ≥ i, w j ⁻¹' F
  have hle : measureOn S ≤ measureOn (domain n) := Measure.restrict_mono hs le_rfl
  have hT (i) : NullMeasurableSet (T i) (measureOn S) :=
    NullMeasurableSet.iUnion fun j => NullMeasurableSet.iUnion fun _ =>
      ((hm j).mono_measure hle).aemeasurable.nullMeasurableSet_preimage hf.measurableSet
  have hanti : Antitone T := fun i j hij =>
    iUnion₂_mono' fun k hk => ⟨k,hij.trans hk,Subset.rfl⟩
  have hfin : measureOn S (T 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (finite_domain (n := n)) ((hle _).trans (by
      change volume.restrict (domain n) (T 0) ≤ _
      rw [Measure.restrict_apply' (show MeasurableSet (domain n) from (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet)]
      exact measure_mono inter_subset_right))
  refine le_trans (ge_of_tendsto' (tendsto_measure_iInter_atTop hT hanti ⟨0,hfin⟩)
    (fun i => (ha i).trans (measure_mono (fun z hz => mem_iUnion₂.mpr ⟨i,le_rfl,hz⟩)))) ?_
  apply measure_mono_ae
  filter_upwards [ht.filter_mono (ae_mono hle)] with z hz
  intro h
  by_contra hn
  obtain ⟨i,hi⟩ := eventually_atTop.1 (hz.eventually (hf.isOpen_compl.mem_nhds hn))
  obtain ⟨j,hj,hmem⟩ := mem_iUnion₂.mp (mem_iInter.mp h i)
  exact hi j hj hmem

def Gap (v : Scalar n) : Prop :=
  ∀ᵐ z ∂measureOn (domain n), v z = 0 ∨ v z ∈ Icc (1/2 : ℝ) 1

def Exclusion (n : ℕ) : Prop :=
  ∀ {l L D : ℝ} {A : ℕ → Diffusion n} {B G : ℕ → WeakCylinders.Field n}
    {w : ℕ → Scalar n} {v : Scalar n} {g : WeakCylinders.Field n},
    BoundedSubsolutions (domain n) l L D A B G w →
    LocalEnergy (domain n) v g →
    (∀ᵐ z ∂measureOn (domain n), Tendsto (fun j => w j z) atTop (𝓝 (v z))) →
    Gap v → 0 < measureOn (early n) {z | v z = 0} →
    0 < measureOn (late n) {z | 1/2 ≤ v z} → False

/-- Upgrade local convergence to convergence in measure on the finite open cylinder. This controls the terminal edge before taking an a.e. subsequence. -/
theorem uniform_of_exclusion (hex : ∀ n, Exclusion n) :
    Specs.IndexGeometry.GEO12.IntermediateValues.intermediateValues := by
  intro n l L D a b ha hb
  by_contra! h
  choose A B w hw hr he hl hi using fun j : ℕ =>
    h ((2:ℝ)⁻¹ ^ j) (by positivity)
  choose G hg hsub using fun j => (hw j).2
  have H : BoundedSubsolutions (domain n) l L D A B G w :=
    fun j => ⟨(hw j).1,hg j,hsub j,hr j⟩
  obtain ⟨σ,v,g,hσ,hv,hlim⟩ := (compactness H).2.2
  have hm : TendstoInMeasure (measureOn (domain n)) (w ∘ σ) atTop v :=
    inMeasure_of_local (isOpen_Ioo.prod Metric.isOpen_ball) finite_domain
      fun K hs hk => tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hlim K hs hk).1
  obtain ⟨τ,hτ,ht⟩ := hm.exists_seq_tendsto_ae
  let ι := σ ∘ τ
  have hι : Tendsto ι atTop atTop := (hσ.comp hτ).tendsto_atTop
  have hmeas (i) := (hg (ι i)).1
  refine hex n (A := A ∘ ι) (B := B ∘ ι) (G := G ∘ ι) (w := w ∘ ι)
    (l := l) (L := L) (D := D) (fun j => H (ι j)) hv ht ?_ ?_ ?_
  · let S (j : ℕ) := {z | 0 < w j z ∧ w j z < 1/2}
    have hsum : ∑' j, measureOn (domain n) (S j) ≠ ⊤ := by
      have hbound (j) : measureOn (domain n) (S j) ≤ (2:ℝ≥0∞)⁻¹ ^ j := by
        have hh := (hi j).le
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat] at hh
        exact hh
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
      rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
      exact (tsub_pos_of_lt (by norm_num)).ne'
    filter_upwards [ht, ae_all_iff.mpr hr, ae_eventually_notMem hsum] with z hz hbnd hout
    have hvb : v z ∈ Icc (0:ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hz (Eventually.of_forall fun j => hbnd (ι j))
    rcases eq_or_ne (v z) 0 with heq | hne
    · exact Or.inl heq
    refine Or.inr ⟨le_of_not_gt fun hlt => ?_,hvb.2⟩
    obtain ⟨j,hj,hj'⟩ := ((hz.eventually (isOpen_Ioo.mem_nhds
      (show v z ∈ Ioo 0 (1/2) from ⟨lt_of_le_of_ne hvb.1 (Ne.symm hne),hlt⟩))).and
        (hι.eventually hout)).exists
    exact hj' hj
  · exact (ENNReal.ofReal_pos.mpr ha).trans_le (retain early_sub
      (isClosed_singleton (x := (0:ℝ))) (w := w ∘ ι) hmeas ht (fun i => he (ι i)))
  · exact (ENNReal.ofReal_pos.mpr hb).trans_le (retain late_sub
      (isClosed_Ici (a := (1/2:ℝ))) (w := w ∘ ι) hmeas ht (fun i => hl (ι i)))

abbrev ball (n : ℕ) := Metric.ball (0 : Space n) 1

lemma smooth_slice {F H : Scalar n} (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H)
    {t : ℝ} (he : ∀ x ∈ ball n, ∀ v : Space n,
      fderiv ℝ F (t,x) (0,v) = fderiv ℝ H (t,x) (0,v))
    {x y : Space n} (hx : x ∈ ball n) (hy : y ∈ ball n) :
    F (t,x) - H (t,x) = F (t,y) - H (t,y) := by
  let p : Space n → Point n := fun x => (t,x)
  have hp (x) : HasFDerivAt p (ContinuousLinearMap.inr ℝ ℝ (Space n)) x :=
    (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
  have hd (x) := (((hf.differentiable (by simp)) (p x)).hasFDerivAt.sub
    ((hh.differentiable (by simp)) (p x)).hasFDerivAt).comp x (hp x)
  apply Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : Space n) 1).isPreconnected
    (show DifferentiableOn ℝ ((F - H) ∘ p) (ball n) from
      fun x _ => (hd x).differentiableAt.differentiableWithinAt) _ hx hy
  intro z hz
  rw [(hd z).fderiv]
  ext v
  exact sub_eq_zero.mpr (he z hz v)

def Dichotomy (v : Scalar n) (t : ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict (ball n), v (t,x) = 0) ∨
  (∀ᵐ x ∂volume.restrict (ball n), 1/2 ≤ v (t,x))

/-- The truncations at 0 and 1/4 have equal gradients across the gap. Their smoothed difference is spatially constant and recovers the two phases in the limit. -/
lemma dichotomy {v : Scalar n} {g : WeakCylinders.Field n}
    (hv : LocalEnergy (domain n) v g) (hg : Gap v)
    {a b : ℝ} (ha : -9/4 < a) (hb : b < 0) :
    ∀ᵐ t ∂volume.restrict (Icc a b), Dichotomy v t := by
  let S := Icc a b ×ˢ Metric.closedBall (0 : Space n) 1
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have ho : IsOpen (domain n) := isOpen_Ioo.prod Metric.isOpen_ball
  have hs : S ⊆ domain n := by
    apply prod_mono _ (Metric.closedBall_subset_ball (by norm_num))
    intro t ht
    norm_num [mem_Icc,mem_Ioo] at ht ⊢
    constructor <;> linarith
  obtain ⟨δ,hδ,hks⟩ := hS.exists_cthickening_subset_open ho hs
  let K := Metric.cthickening δ S
  have hk : IsCompact K := hS.cthickening
  have hSK : Icc a b ×ˢ ball n ⊆ K :=
    (show Icc a b ×ˢ ball n ⊆ S from prod_mono Subset.rfl Metric.ball_subset_closedBall).trans
      (Metric.self_subset_cthickening _)
  let k (i : Bool) : ℝ := if i then 1/4 else 0
  let W (i : Bool) := truncate (k i) v
  have hw (i) := truncate_energy_space ho hv (k i)
  have hm (i) := (localL2 (hw i) hks hk).1
  obtain ⟨ε,he,_,hlim⟩ := common_averages hk hδ W hm
  let F (i : Bool) (j : ℕ) := average (ε j) (K.indicator (W i))
  have heq (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : Space n) (hx : x ∈ ball n)
      (u : Space n) : fderiv ℝ (F false j) (t,x) (0,u) =
        fderiv ℝ (F true j) (t,x) (0,u) := by
    have hball : Metric.closedBall (t,x) (ε j) ⊆ K :=
      (Metric.closedBall_subset_closedBall (he j).2.le).trans
        (Metric.closedBall_subset_cthickening (show (t,x) ∈ S from
          ⟨ht,Metric.ball_subset_closedBall hx⟩) δ)
    unfold F W
    rw [average_spatial hks hk (hw false) (he j).1 hball,
        average_spatial hks hk (hw true) (he j).1 hball,
        average_restrict hk, average_restrict hk]
    apply integral_congr_ae
    filter_upwards [hg.filter_mono (ae_mono (Measure.restrict_mono hks le_rfl))] with z hz
    have h : above (k false) (v z) = above (k true) (v z) := by
      rcases hz with h | h
      · norm_num [above,k,h]
      · have := h.1
        simp [above,k,show 0 < v z by linarith]
        norm_num; linarith
    rw [h]
  have hl (i) : ∀ᵐ z ∂measureOn K, Tendsto (fun j => F i j z) atTop (𝓝 (W i z)) := by
    obtain ⟨_,_,hh⟩ := hlim i
    exact hh.mono fun _ h => h.1
  have hall := (hl false).and ((hl true).and
    (hg.filter_mono (ae_mono (Measure.restrict_mono hks le_rfl))))
  have hall' := hall.filter_mono (ae_mono (Measure.restrict_mono hSK le_rfl))
  rw [← Measure.prod_restrict] at hall'
  filter_upwards [Measure.ae_ae_of_ae_prod hall',ae_restrict_mem measurableSet_Icc] with t ht ht'
  have good := ht.and (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  by_cases hz : ∀ᵐ x ∂volume.restrict (ball n), 1/2 ≤ v (t,x)
  · exact Or.inr hz
  left
  obtain ⟨y,⟨⟨hy,hy',hyv⟩,hyb⟩,hylt⟩ := (good.and_frequently (not_eventually.mp hz)).exists
  have hy0 : v (t,y) = 0 := hyv.resolve_right fun h => hylt h.1
  filter_upwards [good] with x hx
  have hc := tendsto_nhds_unique (hx.1.1.sub hx.1.2.1)
    ((hy.sub hy').congr (fun j => smooth_slice
      (average_smooth_on_compact hk (hm false) (ε j))
      (average_smooth_on_compact hk (hm true) (ε j)) (heq j t ht') hyb hx.2))
  simp [W,truncate,k,hy0] at hc
  rcases hx.1.2.2 with h | h
  · exact h
  · have := h.1
    rw [max_eq_left (by linarith),max_eq_left (by linarith)] at hc
    linarith

def spatialBump (n : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩
def weight (n : ℕ) := (spatialBump n).normed volume
lemma weight_smooth : ContDiff ℝ ∞ (weight n) := (spatialBump n).contDiff_normed
lemma weight_pos (x : Space n) : 0 ≤ weight n x := (spatialBump n).nonneg_normed _
lemma weight_supp : tsupport (weight n) ⊆ ball n := by
  rw [weight,ContDiffBump.tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (by norm_num [spatialBump])
lemma weight_one : (∫ x in ball n, weight n x) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (spatialBump n).integral_normed
  · exact fun x hx => not_ne_iff.mp fun h => hx (weight_supp (subset_tsupport _ h))

def slab (n : ℕ) (a b : ℝ) := Icc a b ×ˢ ball n
def box (n : ℕ) (a b : ℝ) := Icc a b ×ˢ Metric.closedBall (0 : Space n) 1

lemma box_sub {a b : ℝ} (ha : -9/4 < a) (hb : b < 0) : box n a b ⊆ domain n := by
  apply prod_mono _ (Metric.closedBall_subset_ball (by norm_num))
  intro t ht
  norm_num [mem_Icc,mem_Ioo] at ht ⊢
  constructor <;> linarith

lemma slab_box {a b r q : ℝ} (hr : a ≤ r) (hq : q ≤ b) : slab n r q ⊆ box n a b :=
  prod_mono (Icc_subset_Icc hr hq) Metric.ball_subset_closedBall

def tensor (n : ℕ) (ψ : ℝ → ℝ) : Scalar n := (ψ ∘ Prod.fst) * (weight n ∘ Prod.snd)

lemma tensor_deriv {ψ : ℝ → ℝ} {z : Point n} {d : ℝ} (hd : HasDerivAt ψ d z.1)
    (s : ℝ) (u : Space n) :
    fderiv ℝ (tensor n ψ) z (s,u) =
      ψ z.1 * fderiv ℝ (weight n) z.2 u + weight n z.2 * (d * s) := by
  have h := (hd.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ))).mul
    (((weight_smooth.differentiable (by simp)) z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ)))
  unfold tensor
  rw [h.fderiv]
  rfl

lemma tensor_test {ψ : ℝ → ℝ} {r q : ℝ} (hc : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ ⊆ Icc r q) : Test (slab n r q) (tensor n ψ) := by
  have hh : tsupport (tensor n ψ) ⊆ Icc r q ×ˢ tsupport (weight n) :=
    closure_minimal (fun z hz => ⟨hs (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩) (isClosed_Icc.prod (isClosed_tsupport _))
  exact ⟨(hc.comp contDiff_fst).mul (weight_smooth.comp contDiff_snd),
    (isCompact_Icc.prod (show IsCompact (tsupport (weight n)) from
      (spatialBump n).hasCompactSupport_normed)).of_isClosed_subset (isClosed_tsupport _) hh,
    hh.trans (prod_mono Subset.rfl weight_supp)⟩

variable {l L D : ℝ} {A : ℕ → Diffusion n} {B G : ℕ → WeakCylinders.Field n}
    {w : ℕ → Scalar n} {v : Scalar n} {g : WeakCylinders.Field n} {a b r q : ℝ}

lemma spatial_bound (h : BoundedSubsolutions (domain n) l L D A B G w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ →
      (∀ t, ψ t ∈ Icc (0:ℝ) 1) → ∀ᵐ z ∂measureOn (domain n),
      -spatialTerm (A j) (B j) (G j) (tensor n ψ) z ≤ M * ‖G j z‖ := by
  have hk : HasCompactSupport (weight n) := (spatialBump n).hasCompactSupport_normed
  obtain ⟨M,hM⟩ := (hk.fderiv ℝ).exists_bound_of_continuous
    (weight_smooth.continuous_fderiv (by simp))
  obtain ⟨N,hN⟩ := hk.exists_bound_of_continuous weight_smooth.continuous
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hN0 := (norm_nonneg _).trans (hN 0)
  have hL := (h 0).1.1.trans_le (h 0).1.2.1
  have hD := (h 0).1.2.2.1
  refine ⟨M * L + D * N,by positivity,?_⟩
  intro j ψ hc hr
  filter_upwards [diffusion_bound (h j).1,(h j).1.2.2.2.2.2] with z ha hb
  have hd := (hc.differentiable (by simp) z.1).hasDerivAt
  unfold spatialTerm
  rw [tensor_deriv hd]
  simp only [tensor,Pi.mul_apply,Function.comp_apply,mul_zero,add_zero]
  have hψ : ‖ψ z.1‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hr _).1]; exact (hr _).2
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ 1 * (M * (L * ‖G j z‖)) + D * ‖G j z‖ * (1 * N) := by
      have h1 := ((A j z).le_opNorm (G j z)).trans
        (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      have h2 := ((fderiv ℝ (weight n) z.2).le_opNorm (A j z (G j z))).trans
        (mul_le_mul (hM _) h1 (norm_nonneg _) hM0)
      have h3 := (norm_inner_le_norm (𝕜 := ℝ) (B j z) (G j z)).trans
        (mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _))
      gcongr
      exact hN _
    _ = _ := by ring

lemma slab_volume (n : ℕ) (hrq : r < q) :
    (measureOn (slab n r q)).real univ = (q-r) * volume.real (ball n) := by
  simp only [Measure.real,measureOn,Measure.restrict_apply_univ,slab,Measure.prod_prod,
    ENNReal.toReal_mul,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hrq.le)]

/-- Apply Young’s inequality at scale √(q-r) on the test strip, using the uniform gradient bound on a fixed larger box. -/
lemma strip_bound (h : BoundedSubsolutions (domain n) l L D A B G w)
    (ha : -9/4 < a) (hb : b < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r q, a ≤ r → r < q → q ≤ b →
    ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → (∀ t, ψ t ∈ Icc (0:ℝ) 1) →
      Function.support ψ ⊆ Icc r q → ∀ j,
      (∫ z, w j z * (-fderiv ℝ (tensor n ψ) z (1,0)) ∂measureOn (slab n r q)) ≤
        C * Real.sqrt (q-r) := by
  have hs := box_sub (n := n) ha hb
  have hk : IsCompact (box n a b) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM,hbound⟩ := spatial_bound h
  obtain ⟨N,hN,hsq⟩ := squareBound h hs hk
  have hvol := measureReal_nonneg (μ := (volume : Measure (Space n))) (s := ball n)
  refine ⟨M * (N + volume.real (ball n)),by positivity,?_⟩
  intro r q hr hrq hq ψ hc hp hψ j
  let S := slab n r q
  let μ := measureOn S
  have hSK : S ⊆ box n a b := slab_box hr hq
  have hSU := hSK.trans hs
  have hle : μ ≤ measureOn (domain n) := Measure.restrict_mono hSU le_rfl
  have hle' : μ ≤ measureOn (box n a b) := Measure.restrict_mono hSK le_rfl
  have ht := tensor_test (n := n) hc hψ
  have ht' : Test (domain n) (tensor n ψ) := ⟨ht.1,ht.2.1,ht.2.2.trans hSU⟩
  have hn (z : Point n) : 0 ≤ tensor n ψ z := mul_nonneg (hp _).1 (weight_pos _)
  have hi := (density_integrable (h j).1 (h j).2.1 ht').mono_measure hle
  have hpos : 0 ≤ ∫ z, defectDensity (A j) (B j) (G j) (w j) (tensor n ψ) z ∂μ := by
    have hh : μ.restrict (tsupport (tensor n ψ)) = measureOn (tsupport (tensor n ψ)) :=
      Measure.restrict_restrict_of_subset ht.2.2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport (tensor n ψ)),
      hh,density_restrict ht']
    · exact neg_nonneg.mpr ((h j).2.2.1 _ ht' hn)
    · intro z hz
      have hz1 : tensor n ψ z = 0 := not_ne_iff.mp fun h => hz (subset_tsupport _ h)
      have hz2 : fderiv ℝ (tensor n ψ) z = 0 := not_ne_iff.mp fun h =>
        hz (tsupport_fderiv_subset ℝ (subset_tsupport _ h))
      simp [defectDensity,spatialTerm,hz1,hz2]
  have hsp := (spatial_integrable (h j).1 (h j).2.1 ht').mono_measure hle
  have heq : (fun z => w j z * (-fderiv ℝ (tensor n ψ) z (1,0))) =
      fun z => -spatialTerm (A j) (B j) (G j) (tensor n ψ) z -
        defectDensity (A j) (B j) (G j) (w j) (tensor n ψ) z := by
    ext z
    unfold defectDensity
    ring
  change (∫ z, _ ∂μ) ≤ _
  rw [heq]
  erw [integral_sub hsp.neg hi]
  apply (sub_le_self _ hpos).trans
  let e := Real.sqrt (q-r)
  have he : 0 < e := Real.sqrt_pos.mpr (sub_pos.mpr hrq)
  have he2 : e^2 = q-r := Real.sq_sqrt (sub_nonneg.mpr hrq.le)
  have hi2 := square_int (localL2 (h j).2.1 hs hk).2
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hle' _) (by
    rw [measureOn,Measure.restrict_apply_univ]; exact hk.measure_lt_top)⟩
  have hcst : Integrable (fun _ : Point n => e⁻¹) μ := integrable_const _
  have hsq' := (integral_mono_measure hle' (Eventually.of_forall fun _ => sq_nonneg _) hi2).trans (hsq j)
  calc
    _ ≤ ∫ z, M * (e * ‖G j z‖ ^ 2 + e⁻¹) ∂μ := by
      apply integral_mono_ae hsp.neg ((((hi2.mono_measure hle').const_mul e).add hcst).const_mul M)
      filter_upwards [(hbound j ψ hc hp).filter_mono (ae_mono hle)] with z hz
      apply hz.trans
      apply mul_le_mul_of_nonneg_left _ hM
      apply le_of_mul_le_mul_left _ he
      rw [Pi.add_apply,mul_add,mul_inv_cancel₀ he.ne']
      nlinarith [sq_nonneg (e * ‖G j z‖ - 1)]
    _ ≤ _ := by
      rw [integral_const_mul,integral_add ((hi2.mono_measure hle').const_mul e) hcst,
        integral_const_mul,integral_const,smul_eq_mul,slab_volume n hrq]
      calc
        _ ≤ M * (e * N + (q-r) * volume.real (ball n) * e⁻¹) := by gcongr
        _ = M * (N + volume.real (ball n)) * e := by
          rw [← he2]
          field_simp

def pairing (v : Scalar n) (t : ℝ) := ∫ x in ball n, weight n x * v (t,x)

lemma paired_int (hv : LocalEnergy (domain n) v g) (hr : -9/4 < r) (hq : q < 0) :
    Integrable (fun z => weight n z.2 * v z) (measureOn (slab n r q)) := by
  have hk : IsCompact (box n r q) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hm := (localL2 hv (box_sub hr hq) hk).1
  exact ((compact_L2 hk (weight_smooth.continuous.comp continuous_snd)).integrable_mul hm).mono_measure
    (Measure.restrict_mono (slab_box le_rfl le_rfl) le_rfl)

lemma paired_time (hv : LocalEnergy (domain n) v g) (hr : -9/4 < r) (hq : q < 0) :
    IntegrableOn (pairing v) (Icc r q) := by
  have hi := paired_int hv hr hq
  rw [measureOn,slab,← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

lemma limit_strip (h : BoundedSubsolutions (domain n) l L D A B G w)
    (hv : LocalEnergy (domain n) v g)
    (ht : ∀ᵐ z ∂measureOn (domain n), Tendsto (fun j => w j z) atTop (𝓝 (v z)))
    (ha : -9/4 < a) (hb : b < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r q, a ≤ r → r < q → q ≤ b →
    ∀ (ψ d : ℝ → ℝ), ContDiff ℝ ∞ ψ → (∀ t, ψ t ∈ Icc (0:ℝ) 1) →
      Function.support ψ ⊆ Icc r q → (∀ t, HasDerivAt ψ (-d t) t) →
      (∫ t in Icc r q, d t * pairing v t) ≤ C * Real.sqrt (q-r) := by
  obtain ⟨C,hC,hstrip⟩ := strip_bound h ha hb
  refine ⟨C,hC,?_⟩
  intro r q hr hrq hq ψ d hc hp hs hd
  let f : Scalar n := fun z => -fderiv ℝ (tensor n ψ) z (1,0)
  have hfc : Continuous f :=
    (((tensor_test hc hs).1.continuous_fderiv (by simp)).clm_apply continuous_const).neg
  have hk : IsCompact (box n r q) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsu := box_sub (n := n) (ha.trans_le hr) (hq.trans_lt hb)
  have hle : measureOn (slab n r q) ≤ measureOn (box n r q) :=
    Measure.restrict_mono (slab_box le_rfl le_rfl) le_rfl
  have hl := hle.trans (Measure.restrict_mono hsu le_rfl)
  have hi := ((localL2 hv hsu hk).1.integrable_mul (compact_L2 hk hfc)).mono_measure hle
  have hlim : Tendsto (fun j => ∫ z, w j z * f z ∂measureOn (slab n r q)) atTop
      (𝓝 (∫ z, v z * f z ∂measureOn (slab n r q))) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun j => (((h j).2.1.1.mono_measure hl).mul hfc.aestronglyMeasurable))
      (((compact_int hk hfc).mono_measure hle).norm)
    · intro j
      filter_upwards [(h j).2.2.2.filter_mono (ae_mono hl)] with z hz
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg hz.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hz.2
    · filter_upwards [ht.filter_mono (ae_mono hl)] with z hz
      exact hz.mul tendsto_const_nhds
  have hh := le_of_tendsto' hlim (hstrip r q hr hrq hq ψ hc hp hs)
  rw [measureOn,slab,← Measure.prod_restrict] at hi hh
  erw [integral_prod _ hi] at hh
  refine le_trans (le_of_eq ?_) hh
  apply integral_congr_ae
  filter_upwards with t
  rw [pairing,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply,f]
  rw [tensor_deriv (z := (t,x)) (hd t)]
  simp only [map_zero]
  ring

def rho (s : ℝ) (j : ℕ) (t : ℝ) := (timeBump j).normed volume (s-t)

lemma rho_smooth (s : ℝ) (j : ℕ) : ContDiff ℝ ∞ (rho s j) :=
  (timeBump j).contDiff_normed.comp (contDiff_const.sub contDiff_id)

def Regular (F : ℝ → ℝ) (s : ℝ) :=
  ∀ r q, r < s → s < q →
    Tendsto (fun j => ∫ t in Icc r q, rho s j t * F t) atTop (𝓝 (F s))

lemma regular_ae {F : ℝ → ℝ} (hi : Integrable F) : ∀ᵐ s, Regular F s := by
  have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := timeBump) (l := atTop) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun i => by unfold timeBump; dsimp; linarith)
    hi.locallyIntegrable
  filter_upwards [hconv] with s hs
  intro r q hr hq
  apply hs.congr'
  filter_upwards [time_bumps hr hq] with j hj
  rw [convolution_eq_swap]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  exact not_ne_iff.mp fun h => ht (Ioo_subset_Icc_self (hj (left_ne_zero_of_mul h)))

/-- Subtract two decreasing cutoffs to test the later average against the earlier one. -/
lemma time_window {s t m : ℝ} (hrs : r < s) (hsm : s < m) (hmt : m < t) (htq : t < q) :
    ∀ᶠ j in atTop, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, ψ x ∈ Icc (0:ℝ) 1) ∧
      Function.support ψ ⊆ Icc r q ∧ ∀ x, HasDerivAt ψ (-(rho t j x - rho s j x)) x := by
  filter_upwards [time_bumps hrs hsm,time_bumps hmt htq] with j hj hj'
  have hd (x : ℝ) : (∫ y, rho x j y) = 1 :=
    (integral_sub_left_eq_self _ _ _).trans (timeBump j).integral_normed
  obtain ⟨u,hu,du,ru,zu,ou⟩ := time_cutoff (hrs.trans hsm) (rho_smooth s j)
    (fun _ => (timeBump j).nonneg_normed _) (hd s) hj
  obtain ⟨v,hv,dv,rv,zv,ov⟩ := time_cutoff (hmt.trans htq) (rho_smooth t j)
    (fun _ => (timeBump j).nonneg_normed _) (hd t) hj'
  refine ⟨v-u,hv.sub hu,?_,?_,?_⟩
  · intro x
    simp only [Pi.sub_apply,mem_Icc]
    have h1 := ru x
    have h2 := rv x
    rcases le_or_gt x m with hx|hx
    · rw [ov x hx]; constructor <;> linarith [h1.1,h1.2]
    · rw [zu x hx,sub_zero]; exact h2
  · intro x hx
    change v x - u x ≠ 0 at hx
    exact ⟨le_of_not_gt fun h => hx (by rw [ou x h.le,ov x (by linarith),sub_self]),
      le_of_not_gt fun h => hx (by rw [zv x h,zu x (by linarith),sub_self])⟩
  · intro x
    rw [show -(rho t j x - rho s j x) = -rho t j x - -rho s j x by ring]
    exact (dv x).sub (du x)

def Good (v : Scalar n) (a b t : ℝ) : Prop :=
  Regular ((Icc a b).indicator (pairing v)) t ∧ Dichotomy v t ∧
  Integrable (fun x => weight n x * v (t,x)) (volume.restrict (ball n))

lemma good_ae (hv : LocalEnergy (domain n) v g) (hg : Gap v)
    (ha : -9/4 < a) (hb : b < 0) : ∀ᵐ t ∂volume.restrict (Icc a b), Good v a b t := by
  have hi := paired_int hv ha hb
  rw [measureOn,slab,← Measure.prod_restrict] at hi
  exact ((regular_ae ((paired_time hv ha hb).integrable_indicator measurableSet_Icc)).filter_mono
    (ae_mono Measure.restrict_le_self)).and ((dichotomy hv hg ha hb).and hi.prod_right_ae)

lemma pairing_zero {s : ℝ} (h : ∀ᵐ x ∂volume.restrict (ball n), v (s,x) = 0) :
    pairing v s = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  simp [hx]

lemma Good.high {s : ℝ} (hs : Good v a b s)
    (h : ∀ᵐ x ∂volume.restrict (ball n), 1/2 ≤ v (s,x)) : 1/2 ≤ pairing v s := by
  have hk : HasCompactSupport (weight n) := (spatialBump n).hasCompactSupport_normed
  calc
    (1:ℝ)/2 = ∫ x in ball n, weight n x * (1/2) := by rw [integral_mul_const,weight_one,one_mul]
    _ ≤ _ := by
      apply integral_mono_ae ((weight_smooth.continuous.integrable_of_hasCompactSupport hk).restrict.mul_const _) hs.2.2
      filter_upwards [h] with x hx
      exact mul_le_mul_of_nonneg_left hx (weight_pos _)

lemma Good.range {s : ℝ} (hs : Good v a b s) :
    pairing v s = 0 ∨ 1/2 ≤ pairing v s :=
  hs.2.1.imp pairing_zero hs.high

lemma one_sided (h : BoundedSubsolutions (domain n) l L D A B G w)
    (hv : LocalEnergy (domain n) v g)
    (ht : ∀ᵐ z ∂measureOn (domain n), Tendsto (fun j => w j z) atTop (𝓝 (v z)))
    (ha : -9/4 < a) (hb : b < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, a < s → s < t → t < b → Good v a b s → Good v a b t →
      pairing v t - pairing v s ≤ C * Real.sqrt (3*(t-s)) := by
  obtain ⟨C,hC,hstrip⟩ := limit_strip h hv ht ha hb
  refine ⟨C,hC,?_⟩
  intro s t hs hst ht' gs gt
  let r := max a (s-(t-s))
  let q := min b (t+(t-s))
  have hrs : r < s := max_lt hs (by linarith)
  have htq : t < q := lt_min ht' (by linarith)
  have har : a ≤ r := le_max_left _ _
  have hqb : q ≤ b := min_le_left _ _
  have hrq := (hrs.trans hst).trans htq
  obtain ⟨m,hsm,hmt⟩ := exists_between hst
  have hlim := (gt.1 r q (hrs.trans hst) htq).sub (gs.1 r q hrs (hst.trans htq))
  rw [indicator_of_mem (show t ∈ Icc a b from ⟨(hs.trans hst).le,ht'.le⟩),
    indicator_of_mem (show s ∈ Icc a b from ⟨hs.le,(hst.trans ht').le⟩)] at hlim
  apply le_of_tendsto hlim
  filter_upwards [time_window hrs hsm hmt htq] with j hj
  obtain ⟨ψ,hc,hp,hsup,hd⟩ := hj
  have hi := ((paired_time hv ha hb).integrable_indicator measurableSet_Icc).restrict (s := Icc r q)
  have hi' (x : ℝ) : IntegrableOn (fun y => rho x j y * (Icc a b).indicator (pairing v) y)
      (Icc r q) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc r q) (rho_smooth x j).continuous.continuousOn
    exact hi.bdd_mul (rho_smooth x j).continuous.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono hM)
  rw [← integral_sub (hi' t) (hi' s)]
  refine le_trans (le_of_eq ?_) ((hstrip r q har hrq hqb ψ _ hc hp hsup hd).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [indicator_of_mem (Icc_subset_Icc har hqb hx),sub_mul]
  · have h1 : s-(t-s) ≤ r := le_max_right _ _
    have h2 : q ≤ t+(t-s) := min_le_right _ _
    gcongr
    linarith

/-- A putative upward transition can be shortened by a factor of 3/4 by choosing a good slice in the middle half. -/
lemma no_jump (h : BoundedSubsolutions (domain n) l L D A B G w)
    (hv : LocalEnergy (domain n) v g) (hg : Gap v)
    (ht : ∀ᵐ z ∂measureOn (domain n), Tendsto (fun j => w j z) atTop (𝓝 (v z)))
    (ha : -9/4 < a) (hb : b < 0) {s t : ℝ}
    (hs : a < s) (hst : s < t) (ht' : t < b) (gs : Good v a b s) (gt : Good v a b t)
    (hz : pairing v s = 0) (hh : 1/2 ≤ pairing v t) : False := by
  obtain ⟨C,hC,hest⟩ := one_sided h hv ht ha hb
  have close (j : ℕ) : ∃ x y : ℝ, a < x ∧ x < y ∧ y < b ∧ Good v a b x ∧ Good v a b y ∧
      pairing v x = 0 ∧ 1/2 ≤ pairing v y ∧ y-x ≤ (3/4:ℝ)^j * (t-s) := by
    induction j with
    | zero => exact ⟨s,t,hs,hst,ht',gs,gt,hz,hh,by simp⟩
    | succ j ih =>
      obtain ⟨x,y,hx,hxy,hy,gx,gy,h0,h1,hgap⟩ := ih
      let I := Ioo ((3*x+y)/4) ((x+3*y)/4)
      have hI : I.Nonempty := nonempty_Ioo.mpr (by linarith)
      have hpos : 0 < volume I := isOpen_Ioo.measure_pos _ hI
      have his : I ⊆ Icc a b := by
        intro z hz
        unfold I at hz
        constructor <;> linarith [hz.1,hz.2]
      have : NeZero (volume.restrict I) :=
        ⟨fun he => hpos.ne' (by simpa [he] using (Measure.restrict_apply_univ (μ := volume) I).symm)⟩
      obtain ⟨z,hz,gz⟩ := ((ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)).and
        ((good_ae hv hg ha hb).filter_mono (ae_mono (Measure.restrict_mono his le_rfl)))).exists
      change (3*x+y)/4 < z ∧ z < (x+3*y)/4 at hz
      rw [pow_succ]
      rcases gz.range with hlow|hhigh
      · exact ⟨z,y,by linarith,by linarith,hy,gz,gy,hlow,h1,by linarith⟩
      · exact ⟨x,z,hx,by linarith,by linarith,gx,gz,h0,hhigh,by linarith⟩
  have htend : Tendsto (fun j : ℕ => C * Real.sqrt (3*((3/4:ℝ)^j * (t-s)))) atTop (𝓝 0) := by
    simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).mul_const (t-s)).const_mul 3).sqrt.const_mul C)
  have hbad : (1:ℝ)/2 ≤ 0 := by
    apply ge_of_tendsto' htend
    intro j
    obtain ⟨x,y,hx,hxy,hy,gx,gy,h0,h1,hgap⟩ := close j
    have he := hest x y hx hxy hy gx gy
    rw [h0,sub_zero] at he
    exact h1.trans (he.trans (by gcongr))
  norm_num at hbad

lemma select_slice {F : Set ℝ} {I : Set ℝ} {P : ℝ → Prop}
    (hv : LocalEnergy (domain n) v g) (hf : MeasurableSet F)
    (hi : MeasurableSet I) (hs : I ×ˢ ball n ⊆ domain n)
    (hp : ∀ᵐ t ∂volume.restrict I, P t)
    (hpos : 0 < measureOn (I ×ˢ ball n) (v ⁻¹' F)) :
    ∃ t ∈ I, P t ∧ ∃ᶠ x in ae (volume.restrict (ball n)), v (t,x) ∈ F := by
  have hm : NullMeasurableSet (v ⁻¹' F) (measureOn (I ×ˢ ball n)) :=
    (hv.1.mono_measure (Measure.restrict_mono hs le_rfl)).aemeasurable.nullMeasurableSet_preimage hf
  rw [measureOn,← Measure.prod_restrict] at hm hpos
  rw [Measure.prod_apply₀ hm] at hpos
  by_contra hn
  apply hpos.ne'
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem hi,hp] with t ht hpt
  have hnot : ¬ ∃ᶠ x in ae (volume.restrict (ball n)), v (t,x) ∈ F :=
    fun h => hn ⟨t,ht,hpt,h⟩
  change volume.restrict (ball n) {x | v (t,x) ∈ F} = 0
  simpa only [not_not] using ae_iff.mp (not_frequently.mp hnot)

/-- Use a countable family of interior end times so that a later high slice can be selected before fixing its time margin. -/
lemma exclusion (n : ℕ) : Exclusion n := by
  intro l L D A B G w v g h hv ht hg he hl
  let a : ℝ := -2
  have ha : -9/4 < a := by norm_num [a]
  have hlate : late n = Ioo (-1:ℝ) 0 ×ˢ ball n := by norm_num [late,Q,ball]
  rw [hlate] at hl
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo (-1:ℝ) 0),
      ∀ b : ℚ, (b:ℝ) < 0 → t < (b:ℝ) → Good v a b t := by
    apply ae_all_iff.mpr
    intro b
    by_cases hb : (b:ℝ) < 0
    · have h' := (ae_restrict_iff' measurableSet_Icc).mp (good_ae hv hg ha hb)
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        h'.filter_mono (ae_mono Measure.restrict_le_self)] with t ht hgt _ htb
      exact hgt ⟨by unfold a; linarith [ht.1],htb.le⟩
    · exact Eventually.of_forall fun _ h => (hb h).elim
  obtain ⟨t,htm,hgt,hhigh⟩ := select_slice hv (measurableSet_Ici (a := (1/2:ℝ)))
    measurableSet_Ioo (hlate ▸ late_sub) hgood hl
  obtain ⟨b,htb,hb⟩ := exists_rat_btwn htm.2
  have gt := hgt b hb htb
  have hsub : Ioo (-2:ℝ) (-1) ⊆ Icc a (b:ℝ) := by
    intro s hs
    exact ⟨hs.1.le,(hs.2.trans (htm.1.trans htb)).le⟩
  obtain ⟨s,hsm,gs,hzero⟩ := select_slice hv (measurableSet_singleton (0:ℝ))
    measurableSet_Ioo early_sub
    ((good_ae hv hg ha hb).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))) he
  have h0 : ∀ᵐ x ∂volume.restrict (ball n), v (s,x) = 0 := by
    refine gs.2.1.resolve_right fun hh => ?_
    obtain ⟨x,hx,hx'⟩ := (hh.and_frequently hzero).exists
    change v (s,x) = 0 at hx'
    linarith
  have hh : ∀ᵐ x ∂volume.restrict (ball n), 1/2 ≤ v (t,x) := by
    refine gt.2.1.resolve_left fun hz => ?_
    obtain ⟨x,hx,hx'⟩ := (hz.and_frequently hhigh).exists
    change 1/2 ≤ v (t,x) at hx'
    linarith
  exact no_jump h hv hg ht ha hb hsm.1 (hsm.2.trans htm.1) htb gs gt
    (pairing_zero h0) (gt.high hh)

theorem intermediateValues : Specs.IndexGeometry.GEO12.IntermediateValues.intermediateValues :=
  uniform_of_exclusion exclusion

end IndexGeometry.GEO12.IntermediateValues
