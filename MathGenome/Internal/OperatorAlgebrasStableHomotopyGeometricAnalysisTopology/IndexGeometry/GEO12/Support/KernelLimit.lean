import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelInterior

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.KernelLimit
open RicciFlow Geometry KernelCompact KernelInterior Sobolev WeakCylinders
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ}

def comparison (q : M) : Pointed.Comparison (A := fun _ => M) q (fun _ => q) where
  domain := fun _ => univ
  map := fun _ => id
  opened := fun _ => isOpen_univ
  nested := monotone_const
  exhausts := fun _ _ => Eventually.of_forall fun _ => subset_univ _
  openImage := Eventually.of_forall fun _ => by simp
  pointedEmbedding := Eventually.of_forall fun _ =>
    ⟨rfl, mem_univ _, rfl, contMDiffOn_id, fun x _ => by
      rw [mfderiv_id]
      exact fun _ _ h => h, IsEmbedding.subtypeVal⟩

lemma constantLimit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {f : E → ℝ} (h : ContDiffOn ℝ ∞ f D) :
    Pointed.smoothLimitOn D (fun _ => f) f := by
  refine ⟨h, fun K _ hs => ⟨Eventually.of_forall fun _ z hz => h z (hs hz), fun k => ?_⟩⟩
  exact fun _ hu => Eventually.of_forall fun _ _ _ => mem_uniformity_of_eq hu rfl

lemma stationary (q : M) (h : IsFlow g (Icc a b)) :
    Pointed.flowAlong (comparison q) (fun _ => Icc a b) (fun _ => g) (Icc a b) g := by
  have he (t : ℝ) (o : M) (i j : Fin M.dim) :
      Pointed.pulledCoefficient (id : M → M) (g t) o i j = Pointed.coefficient (g t) o i j := by
    funext x
    simp [Pointed.pulledCoefficient, Pointed.coefficient, mfderiv_id]
    rfl
  simp only [Pointed.flowAlong, Pointed.sliceAlong, comparison, he]
  refine ⟨fun _ _ hs => Eventually.of_forall fun _ => hs, ?_, ?_⟩
  · intro t ht o i j
    apply constantLimit
    have hs := (g t).smooth _ (isOpen_extChartAt_source o) _ _
      (Transport.Native.extend_smooth o (basis o i)) (Transport.Native.extend_smooth o (basis o j))
    exact (hs.comp (contMDiffOn_extChartAt_symm o) (chart o).mapsTo_symm).contDiffOn
  · intro _ o i j
    apply constantLimit
    have hs := h.1 _ (isOpen_extChartAt_source o) _ _
      (Transport.Native.extend_smooth o (basis o i)) (Transport.Native.extend_smooth o (basis o j))
    have hx := (contMDiffOn_extChartAt_symm (n := ∞) (I := M.model) o).comp
      (contDiffOn_fst (𝕜 := ℝ) (s := (chart o).target ×ˢ Icc a b)).contMDiffOn
      (fun _ hz => hz.1)
    exact (hs.comp (contDiffOn_snd.contMDiffOn.prodMk hx)
      (fun z hz => ⟨hz.2,(chart o).map_target hz.1⟩)).contDiffOn

variable {V : ∀ t, Volume (g t)} {w : ℕ → ℝ → M → ℝ}

lemma kernelSequence (hf : IsFlow g (Icc a b))
    (hw : ∀ i, ConjugateHeat g (Icc a b) (w i))
    (hm : ∀ i t, t ∈ Icc a b → (∀ x, 0 ≤ w i t x) ∧ (∫ x, w i t x ∂(V t).measure.μ) = 1) :
    kernels (A := fun _ => M) (fun _ => g) (fun _ => Icc a b) b w := by
  intro i
  refine ⟨hf, ⟨(hw i).1.mono (prod_mono inter_subset_left (Subset.refl _)),
    fun t ht x => ((hw i).2 t ht.1 x).mono inter_subset_left⟩, ?_⟩
  intro t ht
  obtain ⟨hn,he⟩ := hm i t ht.1
  have hi := Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
  refine ⟨hn,V t,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),he,ENNReal.ofReal_one]


open Parabolic.Systems
set_option maxHeartbeats 800000

def loc (W : Patch M a b) (z : X M × ℝ) : ℝ × M :=
  (W.t - W.scale^2*z.2, (chart W.origin).symm (W.center + W.scale • z.1))

def invLoc (W : Patch M a b) (z : ℝ × M) : X M × ℝ :=
  (W.scale⁻¹ • (chart W.origin z.2 - W.center), (W.t-z.1)/W.scale^2)

lemma loc_right (W : Patch M a b) {z : ℝ × M} (h : z.2 ∈ (chart W.origin).source) :
    loc W (invLoc W z) = z := by
  have hs := W.pos.ne'
  simp only [loc, invLoc, smul_inv_smul₀ hs, add_sub_cancel,
    (chart W.origin).left_inv h, mul_div_cancel₀ _ (pow_ne_zero 2 hs), sub_sub_cancel]

def cover (W : Patch M a b) : Set (ℝ × M) :=
  interior {z | z.2 ∈ (chart W.origin).source ∧ (invLoc W z).1 ∈ disk M ∧
    -1/4 < (invLoc W z).2 ∧ (a = W.t ∨ W.t < z.1)}

lemma cover_mem {W : Patch M a b} {z : ℝ × M} (hz : z ∈ cover W) (ht : a ≤ z.1) :
    invLoc W z ∈ region M ∧ loc W (invLoc W z) = z := by
  obtain ⟨hx,hd,hl,hr⟩ := interior_subset hz
  exact ⟨⟨hd,hl.le,div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (hr.elim (fun e => e ▸ ht) LT.lt.le)) (sq_nonneg _)⟩,loc_right W hx⟩

lemma radius_exists (M : Manifold) : ∃ R : ℝ, 2 < R ∧ ∀ x : X M, ‖x‖ < 1 →
    ‖(WithLp.toLp 2 x : Space M.dim)‖ < R/2 := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X M) 1).exists_bound_of_continuousOn
    (PiLp.continuous_toLp 2 (fun _ : Fin M.dim => ℝ)).continuousOn
  refine ⟨2 * (|C|+2), by linarith [abs_nonneg C], fun x hx => ?_⟩
  have h := hC x (by simpa using hx.le)
  linarith [le_abs_self C]

lemma hasPatch (hM : Closed M) {t : ℝ} (ht : t ∈ Ico a b) (x : M) :
    ∃ W : Patch M a b, W.scale ≤ 1 ∧ (t,x) ∈ cover W := by
  obtain ⟨R,hR,hfit⟩ := radius_exists M
  have hmem := mem_extChartAt_source (I := M.model) x
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (Scale.openTarget hM x) _
    ((chart x).map_source hmem)
  have htend : Tendsto (fun s : ℝ => t + s^2 * R^2) (𝓝[>] 0) (𝓝 t) := by
    simpa using (show Continuous (fun s : ℝ => t + s^2 * R^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hs' : Tendsto (fun s : ℝ => s * R) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => s * R) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hs1,hb,hr⟩ := (hp.and (((show ∀ᶠ s : ℝ in 𝓝 0, s < 1 from gt_mem_nhds zero_lt_one) |>.filter_mono nhdsWithin_le_nhds).and
    ((htend.eventually (gt_mem_nhds ht.2)).and (hs'.eventually (gt_mem_nhds hε))))).exists
  change 0 < s at hs
  let r := max a (t - s^2/8)
  have hr₀ : r ≤ t := max_le ht.1 (by nlinarith)
  have hi (v : Space M.dim) (hv : ‖v‖ ≤ R) :
      chart x x + s • v.ofLp ∈ interior (chart x).target := by
    rw [(Scale.openTarget hM x).interior_eq]
    apply he
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show ‖v.ofLp‖ ≤ R from (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R)).mpr
        fun i => (PiLp.norm_apply_le v i).trans hv) hs.le) hr
  let W : Patch M a b := ⟨x,chart x x,r,s,R,hs,hR,hfit,le_max_left _ _,by linarith,hi⟩
  refine ⟨W,hs1.le,mem_interior_iff_mem_nhds.mpr ?_⟩
  have hchart : ContinuousAt (chart x) x := (Scale.openChart hM x).continuousAt hmem
  have hc : ContinuousAt (fun z : ℝ × M => s⁻¹ • (chart x z.2 - chart x x)) (t,x) := by
    have hcomp : ContinuousAt (fun z : ℝ × M => chart x z.2) (t,x) := hchart.comp continuous_snd.continuousAt
    exact (continuousAt_const (y := s⁻¹)).smul (hcomp.sub (continuousAt_const (y := chart x x)))
  have hd := hc (Metric.isOpen_ball.mem_nhds (show s⁻¹ • (chart x x - chart x x) ∈ disk M by
    simp [disk]))
  have hl : -1/4 < (r-t)/s^2 := by
    rw [lt_div_iff₀ (by positivity : 0 < s^2)]
    nlinarith [show t-s^2/8 ≤ r from le_max_right _ _]
  have hu : ∀ᶠ z : ℝ × M in 𝓝 (t,x), a = r ∨ r < z.1 := by
    by_cases e : a = r
    · exact Eventually.of_forall fun _ => Or.inl e
    have hh : r < t := lt_of_le_of_ne hr₀ (by
      intro heq
      rcases max_choice a (t-s^2/8) with h|h
      · exact e h.symm
      · change r = _ at h
        nlinarith)
    exact (continuous_fst.continuousAt.eventually (lt_mem_nhds hh)).mono fun _ h => Or.inr h
  have hc' : Continuous (fun z : ℝ × M => (r-z.1)/s^2) := by fun_prop
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := M.model) x).mem_nhds hmem),hd,
    hc'.continuousAt.preimage_mem_nhds (lt_mem_nhds hl),hu] with z hz hd' hl' hu'
  exact ⟨hz,hd',hl',hu'⟩

lemma patches (hM : Closed M) (hab : a < b) (q : M) :
    ∃ W : ℕ → Patch M a b, ∀ t ∈ Ico a b, ∀ x : M, ∃ j, (t,x) ∈ cover (W j) := by
  have : Nonempty (Patch M a b) := ⟨(hasPatch hM (left_mem_Ico.mpr hab) q).choose⟩
  obtain ⟨W,hW⟩ := (HereditarilyLindelofSpace.isLindelof (Ico a b ×ˢ (univ : Set M))).indexed_countable_subcover
    (cover (M := M) (a := a) (b := b)) (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ((hasPatch hM hz.1 z.2).imp fun _ h => h.2))
  exact ⟨W,fun t ht x => mem_iUnion.mp (hW (show (t,x) ∈ _ from ⟨ht,mem_univ _⟩))⟩

abbrev localize (W : Patch M a b) (u : ℝ → M → ℝ) (z : X M × ℝ) :=
  u (loc W z).1 (loc W z).2

lemma zeroJet {f : ℕ → X M × ℝ → ℝ} {v : X M × ℝ → ℝ}
    (h : TendstoUniformlyOn (fun i => jet M 0 0 (f i)) (jet M 0 0 v) atTop (region M)) :
    TendstoUniformlyOn f v atTop (region M) := by
  have he := post_iso (post_iso h (continuousMultilinearCurryFin0 ℝ (X M) _))
    (continuousMultilinearCurryFin0 ℝ ℝ ℝ)
  simpa only [KernelInterior.jet,Parabolic.Systems.mixed,iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply] using he

def Extracted (w : ℕ → ℝ → M → ℝ) (σ : ℕ → ℕ) (u : ℝ → M → ℝ)
    (W : ℕ → Patch M a b) : Prop :=
  (∀ t ∈ Ico a b, ∀ x : M, ∃ j, (t,x) ∈ cover (W j)) ∧
  ∀ j, ∃ v : X M × ℝ → ℝ, EqOn (localize (W j) u) v (region M) ∧
    (∀ k, Regular (M := M) (disk M) slab k v) ∧
    ∀ d e, TendstoUniformlyOn (fun i => jet M d e (localize (W j) (w (σ i))))
      (jet M d e v) atTop (region M)

lemma extract (hM : Closed M) (hab : a < b) (hf : IsFlow g (Icc a b)) (q : M)
    (hw : ∀ i, ConjugateHeat g (Icc a b) (w i))
    (hm : ∀ i t, t ∈ Icc a b → (∀ x, 0 ≤ w i t x) ∧ (∫ x, w i t x ∂(V t).measure.μ) = 1) :
    ∃ (σ : ℕ → ℕ) (u : ℝ → M → ℝ) (W : ℕ → Patch M a b), StrictMono σ ∧ Extracted w σ u W := by
  obtain ⟨W,hW⟩ := patches hM hab q
  obtain ⟨σ,v,hσ,hv⟩ := geometricCompactness_theorem (comparison q) _ _ a b g w
    (stationary q hf) (kernelSequence hf hw hm) W
  let u := fun t x => limUnder atTop fun i => w (σ i) t x
  refine ⟨σ,u,W,hσ,hW,fun j => ⟨v j,?_,(hv j).1,(hv j).2⟩⟩
  have hh : TendstoUniformlyOn (fun i => localize (W j) (w (σ i))) (v j) atTop (region M) :=
    zeroJet ((hv j).2 0 0)
  exact fun z hz => (hh.tendsto_at hz).limUnder_eq

lemma Extracted.uniform {σ : ℕ → ℕ} {u : ℝ → M → ℝ} {W : ℕ → Patch M a b}
    (h : Extracted w σ u W) (hM : Closed M) {t : ℝ} (ht : t ∈ Ico a b) :
    TendstoUniformlyOn (fun i => w (σ i) t) (u t) atTop univ := by
  let := hM.1
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp
  intro U hU x _
  obtain ⟨j,hj⟩ := h.1 t ht x
  obtain ⟨v,he,_,hv⟩ := h.2 j
  refine ⟨{y | (t,y) ∈ cover (W j)},mem_nhdsWithin_of_mem_nhds
    ((isOpen_interior.preimage (continuous_const.prodMk continuous_id)).mem_nhds hj),?_⟩
  filter_upwards [zeroJet (hv 0 0) U hU] with i hi
  intro y hy
  obtain ⟨hz,hr⟩ := cover_mem (z := (t,y)) (W := W j) hy ht.1
  have h' := hi _ hz
  rw [← he hz] at h'
  unfold localize at h'
  rw [hr] at h'
  exact h'

lemma integrals (hM : Closed M) {μ : Measure M} [IsFiniteMeasure μ]
    {f : ℕ → M → ℝ} {v φ : M → ℝ} (hf : ∀ i, Continuous (f i)) (hp : Continuous φ)
    (h : TendstoUniformlyOn f v atTop univ) :
    Tendsto (fun i => ∫ x, φ x * f i x ∂μ) atTop (𝓝 (∫ x, φ x * v x ∂μ)) := by
  let := hM.1
  have hv : Continuous v := continuousOn_univ.mp (h.continuousOn
    (Eventually.of_forall fun i => (hf i).continuousOn).frequently)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨P,hP⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => P * (1+C))
  · exact Eventually.of_forall fun i => (hp.mul (hf i)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with i hi
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    have hx := hi x (mem_univ _)
    rw [dist_comm,dist_eq_norm] at hx
    exact mul_le_mul (hP x (mem_univ _)) (by
      linarith [norm_sub_norm_le (f i x) (v x),hC x (mem_univ _),norm_sub_rev (v x) (f i x)])
      (norm_nonneg _) ((norm_nonneg _).trans (hP x (mem_univ _)))
  · exact integrable_const _
  · exact Eventually.of_forall fun x => tendsto_const_nhds.mul (h.tendsto_at (mem_univ x))

lemma Extracted.slices {σ : ℕ → ℕ} {u : ℝ → M → ℝ} {W : ℕ → Patch M a b}
    (h : Extracted w σ u W) (hM : Closed M)
    (hw : ∀ i, ConjugateHeat g (Icc a b) (w i))
    (hm : ∀ i t, t ∈ Icc a b → (∀ x, 0 ≤ w i t x) ∧ (∫ x, w i t x ∂(V t).measure.μ) = 1)
    {t : ℝ} (ht : t ∈ Ico a b) :
    ((∀ x, 0 ≤ u t x) ∧ (∫ x, u t x ∂(V t).measure.μ) = 1) ∧
    ∀ φ : M → ℝ, ScalarOn M univ φ →
      Tendsto (fun i => test V (w (σ i)) φ t) atTop (𝓝 (test V u φ t)) := by
  let := Heat.Spectrum.finiteDensity hM (V t).measure
  have hu := h.uniform hM ht
  have ht' := Ico_subset_Icc_self ht
  have hc (i : ℕ) : Continuous (w (σ i) t) := continuousOn_univ.mp
    ((hw (σ i)).1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht',mem_univ x⟩))
  refine ⟨⟨fun x => ge_of_tendsto (hu.tendsto_at (mem_univ x))
    (Eventually.of_forall fun i => (hm (σ i) t ht').1 x),?_⟩,
    fun φ hp => integrals hM hc (continuousOn_univ.mp hp.continuousOn) hu⟩
  have h1 := integrals (μ := (V t).measure.μ) hM hc (continuous_const (y := (1:ℝ))) hu
  simp only [one_mul,fun i => (hm (σ i) t ht').2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds


def UpperOn (a b : ℝ) (u : ℝ → M → ℝ) (S : Set M) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ Ico a b, b-t ≤ δ →
    ∀ x ∈ S, u t x ≤ C * (b-t)^(-(M.dim : ℝ)/2)

lemma globalUpper {u : ℝ → M → ℝ} (hM : Closed M)
    (h : ∀ x : M, ∃ S ∈ 𝓝 x, UpperOn a b u S) : UpperOn a b u univ := by
  let := hM.1
  apply isCompact_univ.induction_on (p := UpperOn a b u)
  · exact ⟨1,1,one_pos,one_pos,fun _ _ _ x hx => (notMem_empty x hx).elim⟩
  · rintro S T hs ⟨C,d,hC,hd,hb⟩
    exact ⟨C,d,hC,hd,fun t ht ht' x hx => hb t ht ht' x (hs hx)⟩
  · rintro S T ⟨C,d,hC,hd,h₁⟩ ⟨B,e,hB,he,h₂⟩
    refine ⟨max C B,min d e,lt_max_of_lt_left hC,lt_min hd he,?_⟩
    intro t ht ht' x hx
    have hp := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) (-(M.dim : ℝ)/2)
    rcases hx with hx|hx
    · exact (h₁ t ht (le_min_iff.mp ht').1 x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    · exact (h₂ t ht (le_min_iff.mp ht').2 x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
  · intro x _; simpa using h x

lemma scale_bound {n : ℕ} {τ C : ℝ} (ht : 0 < τ) :
    C / (Real.sqrt τ)^(n+2) * (Real.sqrt τ)^2 = C * τ^(-(n : ℝ)/2) := by
  have hs := Real.sqrt_pos.mpr ht
  rw [pow_add,← div_div,div_mul_cancel₀ _ (by positivity),div_eq_mul_inv,
    Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity : 0 ≤ τ) (1/2) n]
  rw [← Real.rpow_neg ht.le]
  congr 2
  ring

lemma massCylinder {n : ℕ} {r P : ℝ} {c : Point n} {ρ f : Scalar n}
    (hmeas : AEMeasurable (fun z => ρ z * f z) (measureOn (Q r c)))
    (hint : ∀ s ∈ Ioo (c.1-r^2) c.1,
      (∫⁻ x in Metric.ball c.2 r, ENNReal.ofReal (ρ (s,x)*f (s,x))) ≤ ENNReal.ofReal P) :
    weightedMass r c ρ f ≤ ENNReal.ofReal (r^2 * P) := by
  unfold weightedMass measureOn Q
  unfold measureOn Q at hmeas
  rw [← Measure.prod_restrict] at hmeas
  rw [← Measure.prod_restrict,lintegral_prod _ hmeas.ennreal_ofReal]
  refine le_trans (b := ∫⁻ _ in Ioo (c.1-r^2) c.1, ENNReal.ofReal P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hint s hs
  rw [setLIntegral_const,Real.volume_Ioo,sub_sub_cancel,mul_comm,ENNReal.ofReal_mul (sq_nonneg r)]

def Charts (a b : ℝ) (w : ℕ → ℝ → M → ℝ) : Prop :=
  ∀ x : M, ∃ S ∈ 𝓝 x, ∃ l L D H m δ : ℝ,
    0 < l ∧ l ≤ L ∧ 0 ≤ D ∧ 0 ≤ H ∧ 0 < m ∧ 0 < δ ∧
    ∀ t ∈ Ico a b, b-t ≤ δ → ∀ y ∈ S, ∀ i,
    let r := Real.sqrt (b-t)
    ∃ (c : Point M.dim) (ρ f : Scalar M.dim),
      f c = w i t y ∧ (∀ z ∈ Q r c, m ≤ ρ z) ∧ heatSubsolution r l L D H c f ∧
      AEMeasurable (fun z => ρ z * f z) (measureOn (Q r c)) ∧
      ∀ s ∈ Ioo (c.1-r^2) c.1,
        (∫⁻ x in Metric.ball c.2 r, ENNReal.ofReal (ρ (s,x)*f (s,x))) ≤ ENNReal.ofReal 1

lemma Extracted.upper {σ : ℕ → ℕ} {u : ℝ → M → ℝ} {W : ℕ → Patch M a b}
    (h : Extracted w σ u W) (hM : Closed M) (hc : Charts a b w) : UpperOn a b u univ := by
  apply globalUpper hM
  intro x
  obtain ⟨S,hS,l,L,D,H,m,δ,hl,hL,hD,hH,hm,hδ,hs⟩ := hc x
  obtain ⟨C,hC,hb⟩ := meanValue_theorem M.dim l L D H m hl hL hD hH hm
  refine ⟨S,hS,C,δ,hC,hδ,?_⟩
  intro t ht hd y hy
  apply le_of_tendsto ((h.uniform hM ht).tendsto_at (mem_univ y))
  refine Eventually.of_forall fun i => ?_
  obtain ⟨c,ρ,f,he,hρ,hf,hmeas,hint⟩ := hs t ht hd y hy (σ i)
  let r := Real.sqrt (b-t)
  have hp := sub_pos.mpr ht.2
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hz : c ∈ cylinder (r/2) c :=
    ⟨⟨sub_lt_self _ (by positivity),le_rfl⟩,Metric.mem_ball_self (by positivity)⟩
  have h' := (hb r c ρ f hr hρ hf c hz).trans
    (mul_le_mul_of_nonneg_left (massCylinder hmeas hint) zero_le)
  rw [he,mul_one,← ENNReal.ofReal_mul (by positivity),scale_bound hp] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'

variable {σ : ℕ → ℕ} {u : ℝ → M → ℝ} {W : ℕ → Patch M a b}

lemma smooth_of_local (h : Extracted w σ u W)
    (hl : ∀ j, ContDiffOn ℝ ∞ (localize (W j) u) (region M)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ico a b ×ˢ univ) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  obtain ⟨j,hj⟩ := h.1 _ hp.1 p.2
  let B := W j
  let S := (Ico a b ×ˢ univ) ∩ cover B
  refine ⟨cover B,isOpen_interior,hj,?_⟩
  have hx : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M) ∞
      (fun z : ℝ × M => chart B.origin z.2) S := by
    refine (contMDiffOn_extChartAt (I := M.model) (x := B.origin)).comp contMDiffOn_snd ?_
    intro z hz
    have hm : z.2 ∈ (chart B.origin).source := (interior_subset hz.2).1
    simpa only [chart,extChartAt_source,mem_preimage] using hm
  have ht : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ Prod.fst S := contMDiffOn_fst
  have h₁ : ContDiff ℝ ∞ (fun x : X M => B.scale⁻¹ • (x-B.center)) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun t : ℝ => (B.t-t)/B.scale^2) := by fun_prop
  have hi : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M × ℝ) ∞ (invLoc B) S :=
    (h₁.contMDiff.comp_contMDiffOn hx).prodMk_space (h₂.contMDiff.comp_contMDiffOn ht)
  refine ((hl j).contMDiffOn.comp hi (fun z hz => (cover_mem hz.2 hz.1.1.1).1)).congr ?_
  intro z hz
  change u z.1 z.2 = localize B u (invLoc B z)
  unfold localize
  rw [(cover_mem hz.2 hz.1.1.1).2]

open Flat hiding slab

lemma Extracted.eval {j : ℕ} {z : X M × ℝ} (h : Extracted w σ u W)
    (hz : z ∈ region M) {d e : ℕ} (v : Fin d → X M) (r : Fin e → ℝ) :
    Tendsto (fun i => jet M d e (localize (W j) (w (σ i))) z v r) atTop
      (𝓝 (jet M d e (localize (W j) u) z v r)) := by
  obtain ⟨f,he,_,hh⟩ := h.2 j
  have hEq : jet M d e (localize (W j) u) z = jet M d e f z := by
    apply iteratedFDerivWithin_congr _ hz.1
    exact fun x hx => iteratedFDerivWithin_congr
      (fun t ht => he (show (x,t) ∈ region M from ⟨hx,ht⟩)) hz.2 e
  rw [hEq]
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => X M) (ℝ [×e]→L[ℝ] ℝ) v
  let B := ContinuousMultilinearMap.apply ℝ (fun _ : Fin e => ℝ) ℝ r
  exact (B.continuous.comp A.continuous).continuousAt.tendsto.comp ((hh d e).tendsto_at hz)

lemma jetSpace {z : X M × ℝ} (hz : z ∈ region M) (f : Fn M ℝ)
    {d : ℕ} (v : Fin d → X M) :
    jet M d 0 f z v 0 = iteratedFDeriv ℝ d (fun x => f (x,z.2)) z.1 v := by
  let e := (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.toContinuousLinearEquiv
  unfold KernelInterior.jet Parabolic.Systems.mixed
  rw [iteratedFDerivWithin_of_isOpen d Metric.isOpen_ball hz.1]
  simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply]
  change iteratedFDeriv ℝ d (e ∘ fun x => f (x,z.2)) z.1 v 0 = _
  rw [e.iteratedFDeriv_comp_left]
  rfl

lemma jetTime {z : X M × ℝ} (hz : z ∈ region M) (f : Fn M ℝ) :
    jet M 0 1 f z 0 1 = derivWithin (fun t => f (z.1,t)) slab z.2 := by
  change (iteratedFDerivWithin ℝ 1 (fun t => f (z.1,t)) slab z.2) 1 = _
  rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)/4 < 0) _ hz.2)]
  rfl

lemma jetSecond {z : X M × ℝ} (hz : z ∈ region M) {f : Fn M ℝ}
    (hf : ContDiffAt ℝ ∞ (fun x => f (x,z.2)) z.1) (i j : Fin M.dim) :
    jet M 2 0 f z ![Pi.single i 1,Pi.single j 1] 0 =
      d2 (M := M) (fun x => f (x,z.2)) z.1 i j := by
  rw [jetSpace hz,iteratedFDeriv_two_apply]
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold d2
  rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single j 1))]
  simp

lemma region_sub (B : Patch M a b) : region M ⊆ patchSlab B := by
  intro z hz
  refine unit_subset B ⟨Metric.ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hz.1, ?_,hz.2.2⟩
  linarith [hz.2.1]


def lapJet (M : Manifold) (P : Fn M (Sq M)) (z : X M × ℝ) (v : Fn M ℝ) :=
  (∑ i, ∑ j, (P z)⁻¹ i j * jet M 2 0 v z ![Pi.single i 1, Pi.single j 1] 0) +
  (∑ j, (∑ i, spatialRate M (fun x => (P x)⁻¹ i j) i z) *
    jet M 1 0 v z ![Pi.single j 1] 0) +
  ∑ j, volumeDrift M P j z * jet M 1 0 v z ![Pi.single j 1] 0

lemma lapJet_eq (B : Patch M a b) (hg : IsFlow g (Icc a b)) {z : X M × ℝ}
    (hz : z ∈ region M) (hf : ScalarOn M univ (u (loc B z).1)) :
    lapJet M (sampleMetric B (N := M) id g) z (localize B u) =
      B.scale^2 * laplacian (g (loc B z).1) (u (loc B z).1) (loc B z).2 := by
  let P := sampleMetric B (N := M) id g
  have h := sample_bounds (comparison B.origin) (stationary B.origin hg) B
  obtain ⟨m,hm,hb⟩ := h.lower
  obtain ⟨_,hp⟩ := hb.exists
  have hz' := region_sub B hz
  have ha (i j : Fin M.dim) : DifferentiableAt ℝ (fun x => (P (x,z.2))⁻¹ i j) z.1 := by
    obtain ⟨_,hs⟩ := (h.inv i j).smooth.exists
    exact (smooth_slice hs hz').differentiableAt (by simp)
  have hd : ContDiffAt ℝ ∞ (fun y => localize B u (y,z.2)) z.1 := by
    have h₁ : ContDiff ℝ ∞ (inPatch B) := by unfold inPatch; fun_prop
    have h₂ : ContMDiffAt 𝓘(ℝ, X M) M.model ∞ (chart B.origin).symm (inPatch B z.1) :=
      (contMDiffOn_extChartAt_symm (I := M.model) B.origin).contMDiffAt
        (mem_interior_iff_mem_nhds.mp (inPatch_mem B (subset_closure hz'.1)))
    exact ((hf.contMDiffAt univ_mem).comp z.1 (h₂.comp z.1 h₁.contDiffAt.contMDiffAt)).contDiffAt
  have he := patch_lap (P := P) (v := localize B u) (g := g (loc B z).1)
    B (F := (id : M → M)) (N := M) rfl (fun _ _ => contMDiffAt_id) hf hz'
    (fun _ _ => rfl) rfl (fun y hy => hm.trans_le (hp _ ⟨hy,hz'.2⟩))
    (flux_diff (z := z) hd ha)
  rw [trace_expand hd ha] at he
  have h1 (j : Fin M.dim) : jet M 1 0 (localize B u) z ![Pi.single j 1] 0 =
      spatialRate M (localize B u) j z := by
    rw [jetSpace hz,iteratedFDeriv_one_apply]
    rfl
  unfold lapJet
  simp only [jetSecond hz hd,h1]
  exact he.symm

lemma Extracted.lapJetLimit (h : Extracted w σ u W) (j : ℕ) {z : X M × ℝ}
    (hz : z ∈ region M) (P : Fn M (Sq M)) :
    Tendsto (fun i => lapJet M P z (localize (W j) (w (σ i)))) atTop
      (𝓝 (lapJet M P z (localize (W j) u))) := by
  unfold lapJet
  exact ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    tendsto_const_nhds.mul (h.eval (j := j) hz _ _)).add
      (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (h.eval (j := j) hz _ _))).add
        (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (h.eval (j := j) hz _ _))


lemma loc_time (B : Patch M a b) {z : X M × ℝ} (hz : z ∈ region M) :
    (loc B z).1 ∈ Ico a b := by
  have h := patch_time B (region_sub B hz).2
  exact ⟨h.1.1,h.2⟩

lemma timeJet_eq (B : Patch M a b) {z : X M × ℝ} (hz : z ∈ region M)
    {d : ℝ} (hd : HasDerivWithinAt (fun t => u t (loc B z).2) d (Ico a b) (loc B z).1) :
    jet M 0 1 (localize B u) z 0 1 = d * (-(B.scale^2)) := by
  rw [jetTime hz]
  have he : HasDerivWithinAt (fun s => B.t - B.scale^2*s) (-(B.scale^2)) slab z.2 := by
    simpa using (((hasDerivAt_id' z.2).const_mul (B.scale^2)).const_sub B.t).hasDerivWithinAt
      (s := slab)
  exact (hd.comp z.2 he (fun s hs => loc_time B
    (show (z.1,s) ∈ region M from ⟨hz.1,hs⟩))).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)/4 < 0) _ hz.2)

lemma jetEquation (B : Patch M a b) (hg : IsFlow g (Icc a b)) (hu : ConjugateHeat g (Icc a b) u)
    {z : X M × ℝ} (hz : z ∈ region M) :
    jet M 0 1 (localize B u) z 0 1 =
      lapJet M (sampleMetric B (N := M) id g) z (localize B u) -
        B.scale^2 * scalar (g (loc B z).1) (loc B z).2 * u (loc B z).1 (loc B z).2 := by
  have ht := Ico_subset_Icc_self (loc_time B hz)
  have hf : ScalarOn M univ (u (loc B z).1) :=
    hu.1.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht,mem_univ _⟩)
  rw [lapJet_eq B hg hz hf,timeJet_eq B hz ((hu.2 _ ht _).mono Ico_subset_Icc_self)]
  ring

lemma Extracted.solution (h : Extracted w σ u W) (hM : Closed M)
    (hg : IsFlow g (Icc a b)) (hw : ∀ i, ConjugateHeat g (Icc a b) (w i))
    (hl : ∀ j, ContDiffOn ℝ ∞ (localize (W j) u) (region M)) :
    ConjugateHeat g (Ico a b) u := by
  have hu := smooth_of_local h hl
  refine ⟨hu,?_⟩
  intro t ht x
  obtain ⟨j,hj⟩ := h.1 t ht x
  let B := W j
  let z := invLoc B (t,x)
  obtain ⟨hz,he⟩ := cover_mem hj ht.1
  suffices H : HasDerivWithinAt (fun t => u t (loc B z).2)
      (-laplacian (g (loc B z).1) (u (loc B z).1) (loc B z).2 +
        scalar (g (loc B z).1) (loc B z).2 * u (loc B z).1 (loc B z).2) (Ico a b) (loc B z).1 by
    rw [show loc B z = (t,x) from he] at H
    exact H
  have ht' := loc_time B hz
  have hf : ScalarOn M univ (u (loc B z).1) :=
    hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht',mem_univ _⟩)
  have hd : ContDiffOn ℝ ∞ (fun s => u s (loc B z).2) (Ico a b) :=
    (hu.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun s hs => ⟨hs,mem_univ _⟩)).contDiffOn
  have hder := (hd.differentiableOn (by simp) _ ht').hasDerivWithinAt
  have h₁ := h.eval (j := j) (d := 0) (e := 1) hz 0 1
  have h₂ := (h.lapJetLimit j hz (sampleMetric B (N := M) id g)).sub
    ((h.uniform hM ht').tendsto_at (mem_univ (loc B z).2) |>.const_mul
      (B.scale^2 * scalar (g (loc B z).1) (loc B z).2))
  have eq := tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun i =>
    (jetEquation B hg (hw (σ i)) hz).symm))
  rw [timeJet_eq B hz hder,lapJet_eq B hg hz hf] at eq
  apply hder.congr_deriv
  apply mul_left_cancel₀ (sq_pos_of_pos B.pos).ne'
  linarith only [eq]

theorem assemble
    (smooth : ∀ {M : Manifold} (v : Fn M ℝ),
      (∀ k, Regular (M := M) (disk M) slab k v) → ContDiffOn ℝ ∞ v (region M))
    (charts : ∀ {M : Manifold}, Closed M → ConnectedSpace M →
      ∀ (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b → IsFlow g (Icc a b) →
      ∀ (V : ∀ t, Volume (g t)) (w : ℕ → ℝ → M → ℝ),
      (∀ i, ConjugateHeat g (Icc a b) (w i)) →
      (∀ i t, t ∈ Icc a b → (∀ x, 0 ≤ w i t x) ∧ (∫ x, w i t x ∂(V t).measure.μ) = 1) →
      Charts a b w) : result := by
  intro M hM hc g a b hab hg V q w hw hm
  obtain ⟨σ,u,W,hσ,h⟩ := extract hM hab hg q hw hm
  have hs (j : ℕ) : ContDiffOn ℝ ∞ (localize (W j) u) (region M) := by
    obtain ⟨v,he,hv,_⟩ := h.2 j
    exact (smooth (M := M) v hv).congr he
  refine ⟨σ,u,hσ,h.solution hM hg hw hs,fun t ht => (h.slices hM hw hm ht).1,
    fun t ht => (h.slices hM hw hm ht).2,?_⟩
  obtain ⟨C,d,hC,hd,hb⟩ := h.upper hM (charts hM hc g a b hab hg V w hw hm)
  exact ⟨C,d,hC,hd,fun t ht ht' x => hb t ht ht' x (mem_univ _)⟩


section Joint
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def dx (M : Manifold) (f : Fn M E) (z : X M × ℝ) :=
  fderiv ℝ (fun x => f (x,z.2)) z.1

structure Spatial (M : Manifold) (f : Fn M E) : Prop where
  smooth : ∀ t ∈ slab, ContDiffOn ℝ ∞ (fun x => f (x,t)) (disk M)
  jets : ∀ n : ℕ, ContinuousOn (fun z : X M × ℝ =>
    iteratedFDeriv ℝ n (fun x => f (x,z.2)) z.1) (region M)

variable {f v : Fn M E}

lemma Spatial.cont (h : Spatial M f) : ContinuousOn f (region M) := by
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using
    (continuousMultilinearCurryFin0 ℝ (X M) E).continuous.comp_continuousOn (h.jets 0)

lemma Spatial.spatialDx (h : Spatial M f) : Spatial M (dx M f) := by
  constructor
  · intro t ht x hx
    exact (((h.smooth t ht).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right
      (m := ∞) (by simp)).contDiffWithinAt
  · intro n
    have hc := (continuousMultilinearCurryRightEquiv' ℝ n (X M) E).continuous.comp_continuousOn
      (h.jets (n+1))
    exact hc.congr fun p _ => by
      simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,
        LinearIsometryEquiv.apply_symm_apply,dx]

lemma Spatial.deriv (h : Spatial M f) {x : X M} (hx : x ∈ disk M) {t : ℝ} (ht : t ∈ slab) :
    HasFDerivAt (fun y => f (y,t)) (dx M f (x,t)) x :=
  (((h.smooth t ht).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt

lemma Spatial.vertical (h : Spatial M f) {x : X M} (hx : x ∈ disk M) :
    ContinuousOn (fun t => f (x,t)) slab :=
  h.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx,ht⟩)

def Vertical (M : Manifold) (f v : Fn M E) : Prop :=
  ∀ x ∈ disk M, ∀ t ∈ slab, HasDerivWithinAt (fun s => f (x,s)) (v (x,t)) slab t

lemma Vertical.dx_rule (hf : Spatial M f) (hv : Spatial M v) (h : Vertical M f v) :
    Vertical M (dx M f) (dx M v) := by
  intro x hx t ht
  let a : ℝ := -1/4
  have ha : a ∈ slab := left_mem_Icc.mpr (by norm_num [a])
  have he (s : ℝ) (hs : s ∈ slab) :
      dx M f (x,s) = (∫ r in a..s, dx M v (x,r)) + dx M f (x,a) := by
    have has : a ≤ s := hs.1
    have hsub := uIcc_subset_Icc ha hs
    have hsub' := uIoc_subset_uIcc.trans hsub
    obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (Metric.isOpen_ball.mem_nhds hx)
    obtain ⟨C,hC⟩ := ((isCompact_closedBall x δ).prod isCompact_Icc).exists_bound_of_continuousOn
      (hv.spatialDx.cont.mono (prod_mono hb (Subset.refl slab)))
    have hD : HasFDerivAt (fun y => ∫ r in a..s, v (y,r)) (∫ r in a..s, dx M v (x,r)) x := by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := fun y r => v (y,r))
        (F' := fun y r => dx M v (y,r)) (bound := fun _ => C) (Metric.closedBall_mem_nhds x hδ)
      · filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact ((hv.vertical hy).mono hsub').aestronglyMeasurable measurableSet_uIoc
      · exact ((hv.vertical hx).mono hsub).intervalIntegrable
      · exact ((hv.spatialDx.vertical hx).mono hsub').aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr y hy
        exact hC (y,r) ⟨hy,hsub' hr⟩
      · exact intervalIntegrable_const
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr y hy
        exact hv.deriv (hb hy) (hsub' hr)
    apply (hf.deriv hx hs).unique
    apply (hD.add (hf.deriv hx ha)).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    have hsub₀ : Icc a s ⊆ slab := Icc_subset_Icc_right hs.2
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le has
      ((hf.vertical hy).mono hsub₀) (fun r hr =>
        (h y hy r (hsub₀ (Ioo_subset_Icc_self hr))).hasDerivAt
          (mem_of_superset (isOpen_Ioo.mem_nhds hr) (Ioo_subset_Icc_self.trans hsub₀)))
      (((hv.vertical hy).mono hsub).intervalIntegrable (μ := volume))
    exact (sub_add_cancel (f (y,s)) (f (y,a))).symm.trans (congrArg (· + f (y,a)) hi.symm)
  have hc := hv.spatialDx.vertical hx
  have : Fact (t ∈ slab) := ⟨ht⟩
  have hi := intervalIntegral.integral_hasDerivWithinAt_right (s := slab)
    ((hc.mono (uIcc_subset_Icc ha ht)).intervalIntegrable (μ := volume))
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hi.add_const _).congr he (he t ht)

def total (M : Manifold) (f v : Fn M E) (z : X M × ℝ) : X M × ℝ →L[ℝ] E :=
  (dx M f z).comp (ContinuousLinearMap.fst ℝ _ _) +
    (ContinuousLinearMap.snd ℝ _ _).smulRight (v z)

lemma Vertical.total_rule (hf : Spatial M f) (h : Vertical M f v)
    {z : X M × ℝ} (hz : z ∈ region M) :
    HasFDerivWithinAt f (total M f v z) (region M) z := by
  have ht := (h z.1 hz.1 z.2 hz.2).hasFDerivWithinAt
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at ht ⊢
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp (hf.spatialDx.cont z hz)
    (ε/2) (by positivity)
  have hs : Tendsto Prod.snd (𝓝[region M] z) (𝓝[slab] z.2) :=
    (continuous_snd.continuousWithinAt).tendsto_nhdsWithin (fun _ h => h.2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ),
    hs.eventually (ht (half_pos hε))] with y hy hd hr
  have hd' := max_lt_iff.mp (show max (dist y.1 z.1) (dist y.2 z.2) < δ from hd)
  have h₁ : ‖f (y.1,y.2) - f (z.1,y.2) - dx M f z (y.1-z.1)‖ ≤ ε/2 * ‖y.1-z.1‖ := by
    apply ((convex_ball (0 : X M) (1/2)).inter (convex_ball z.1 δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun x => f (x,y.2)) (f' := fun x => dx M f (x,y.2))
      (fun x hx => (hf.deriv hx.1 hy.2).hasFDerivWithinAt) _
      ⟨hz.1,Metric.mem_ball_self hδ⟩ ⟨hy.1,hd'.1⟩
    intro x hx
    rw [← dist_eq_norm]
    exact (hc (show (x,y.2) ∈ region M from ⟨hx.1,hy.2⟩) (max_lt hx.2 hd'.2)).le
  change ‖f (z.1,y.2) - f (z.1,z.2) - (y.2-z.2) • v z‖ ≤ ε/2 * ‖y.2-z.2‖ at hr
  change ‖f (y.1,y.2) - f (z.1,z.2) - (dx M f z (y.1-z.1) + (y.2-z.2) • v z)‖ ≤ _
  rw [show f (y.1,y.2) - f (z.1,z.2) - (dx M f z (y.1-z.1) + (y.2-z.2) • v z) =
    (f (y.1,y.2) - f (z.1,y.2) - dx M f z (y.1-z.1)) +
    (f (z.1,y.2) - f (z.1,z.2) - (y.2-z.2) • v z) by abel]
  refine (norm_add_le _ _).trans ((add_le_add h₁ hr).trans ?_)
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub]
  nlinarith [le_max_left ‖y.1-z.1‖ ‖y.2-z.2‖,le_max_right ‖y.1-z.1‖ ‖y.2-z.2‖]

lemma joint (k : ℕ) (F : ℕ → Fn M E) (hs : ∀ i, Spatial M (F i))
    (hd : ∀ i, Vertical M (F i) (F (i+1))) :
    ∀ i, ContDiffOn ℝ k (F i) (region M) := by
  induction k generalizing E with
  | zero =>
    intro i
    simpa using (hs i).cont
  | succ k ih =>
    intro i
    have ht := ih F hs hd (i+1)
    have hx := ih (fun j => dx M (F j)) (fun j => (hs j).spatialDx)
      (fun j => Vertical.dx_rule (hs j) (hs (j+1)) (hd j)) i
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (Metric.isOpen_ball.uniqueDiffOn.prod
        (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)/4 < 0)))).mpr
    refine ⟨by simp,total M (F i) (F (i+1)),?_,fun _ hz => Vertical.total_rule (hs i) (hd i) hz⟩
    exact (hx.clm_comp contDiffOn_const).add
      ((ContinuousLinearMap.smulRightL ℝ (X M × ℝ) E (ContinuousLinearMap.snd ℝ _ _)).contDiff.comp_contDiffOn ht)

end Joint

lemma regular_smooth (v : Fn M ℝ) (h : ∀ k, Regular (M := M) (disk M) slab k v) :
    ContDiffOn ℝ ∞ v (region M) := by
  let F := fun n (z : X M × ℝ) => iteratedDerivWithin n (fun t => v (z.1,t)) slab z.2
  have hs (n : ℕ) : Spatial M (F n) := by
    let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.toContinuousLinearEquiv
    constructor
    · intro t ht
      apply contDiffOn_infty.mpr
      intro k
      have hh := ((h (k+2*n)) n (by omega)).2.1 t ht
      rw [Nat.add_sub_cancel] at hh
      exact e.contDiff.comp_contDiffOn hh
    · intro r
      have hh := ((h (r+2*n)) n (by omega)).2.2 r le_rfl
      let A := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin r => X M) _ _ e.toContinuousLinearMap
      apply (A.continuous.comp_continuousOn hh).congr
      intro z hz
      change iteratedFDeriv ℝ r (e ∘ fun x => iteratedFDerivWithin ℝ n
          (fun t => v (x,t)) slab z.2) z.1 = A (jet M r n v z)
      rw [e.iteratedFDeriv_comp_left]
      unfold KernelInterior.jet Parabolic.Systems.mixed
      rw [iteratedFDerivWithin_of_isOpen r Metric.isOpen_ball hz.1]
      rfl
  have hd (n : ℕ) : Vertical M (F n) (F (n+1)) := by
    intro x hx t ht
    have hh := (h (2*(n+1)) (n+1) le_rfl).1 x hx
    have hd := hh.differentiableOn_iteratedDerivWithin (m := n) (by exact_mod_cast Nat.lt_succ_self n)
      (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)/4 < 0))
    unfold F
    rw [iteratedDerivWithin_succ]
    exact (hd t ht).hasDerivWithinAt
  apply contDiffOn_infty.mpr
  intro k
  simpa [F] using joint k F hs hd 0

section Terminal
variable (A : Patch M a b)

/-- Move the chart in time so that its closed box reaches b. The extra unit
in the patch index only supplies the strict inequality in Patch.away. -/
def lastBox : Patch M a (b+1) where
  origin := A.origin
  center := A.center
  scale := A.scale
  radius := A.radius
  pos := A.pos
  fits := A.fits
  big := A.big
  inside := A.inside
  t := b - A.scale^2 * A.radius^2
  start := by linarith [A.away,A.start]
  away := by linarith

lemma lastTime : MapsTo (fun s => (lastBox A).t - A.scale^2*s) (boxTimes A) (Icc a b) := by
  intro s hs
  have h := mul_le_mul_of_nonneg_left hs.1 (sq_nonneg A.scale)
  have h' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A.scale) hs.2
  constructor
  · linarith [(lastBox A).start]
  · change b - A.scale^2*A.radius^2 - _ ≤ b
    linarith

lemma lastMaps : MapsTo (patchLoc (lastBox A)) (patchSlab A)
    (interior (patchSpace A) ×ˢ Icc a b) :=
  fun _ hz => ⟨inPatch_interior A hz.1,lastTime A hz.2⟩

abbrev lastMetric (g : ℝ → RiemannianMetric M) :=
  sampleMetric (lastBox A) (N := M) id g

lemma lastBounds (hg : IsFlow g (Icc a b)) :
    MetricBounds M (patchSlab (lastBox A)) (fun _ => lastMetric A g) := by
  have hc := stationary A.origin hg
  have hab : a < b := by
    linarith [A.start,A.away,mul_nonneg (sq_nonneg A.scale) (sq_nonneg A.radius)]
  refine ⟨slab_unique _,?_,?_⟩
  · intro i j
    let S := interior (patchSpace A) ×ˢ Icc a b
    let T := (chart A.origin).target ×ˢ Icc a b
    let F := fun z : X M × ℝ =>
      Pointed.pulledCoefficient (N := M) id (g z.2) A.origin i j z.1
    have hd : UniqueDiffOn ℝ S := isOpen_interior.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
    have ht : UniqueDiffOn ℝ T := (uniqueDiffOn_extChartAt_target A.origin).prod (uniqueDiffOn_Icc hab)
    have hs : S ⊆ T := prod_mono (interior_subset.trans (patchSubset A)) (Subset.refl _)
    have h := hc.2.2 ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩ A.origin i j
    obtain ⟨_,hreg⟩ := (h.2 _ ((patchCompact A).prod isCompact_Icc)
      (prod_mono (patchSubset A) (Subset.refl _))).1.exists
    have hF : JetBounds S (fun _ => F) := by
      refine ⟨hd,Eventually.of_forall fun _ z hz =>
        (hreg z ⟨interior_subset hz.1,hz.2⟩).mono hs,?_⟩
      intro k
      obtain ⟨C,hC,hb⟩ := patchMetricJets _ hc A i j k
      refine ⟨C,hC.le,Eventually.of_forall fun _ z hz => ?_⟩
      have hz' : z ∈ patchSpace A ×ˢ Icc a b := ⟨interior_subset hz.1,hz.2⟩
      rw [JetBounds.restrict_jets hd ht hs hz (show ContDiffWithinAt ℝ ∞ F T z from hreg z hz')]
      exact hb.exists.choose_spec _ hz'
    exact (patchLoc_bounds (lastBox A)).comp hF (Eventually.of_forall fun _ => lastMaps A)
  · obtain ⟨m,hm,hb⟩ := patchDensity _ hc A
    refine ⟨m^2,by positivity,Eventually.of_forall fun _ z hz => ?_⟩
    have hh := lastMaps A hz
    have he : m ≤ Real.sqrt (lastMetric A g z).det :=
      hb.exists.choose_spec _ ⟨interior_subset hh.1,hh.2⟩
    exact (Real.le_sqrt hm.le (Real.sqrt_pos.mp (hm.trans_le he)).le).mp he


def pull (u : ℝ → M → ℝ) : Scalar M.dim :=
  fun z => localize (lastBox A) u (z.2.ofLp,z.1)

lemma lastSmooth (hu : ConjugateHeat g (Icc a b) u) :
    ContDiffOn ℝ ∞ (pull A u) (boxTimes A ×ˢ Metric.closedBall 0 A.radius) := by
  let K : Set (Point M.dim) := boxTimes A ×ˢ Metric.closedBall 0 A.radius
  let t := fun z : Point M.dim => (lastBox A).t - A.scale^2*z.1
  let x := fun z : Point M.dim => A.center + A.scale • z.2.ofLp
  have ht : ContDiffOn ℝ ∞ t K := contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_fst)
  have hx : ContDiff ℝ ∞ x := contDiff_const.add ((contDiff_const (c := A.scale)).smul
    ((show ContDiff ℝ ∞ (fun v : Space M.dim => v.ofLp) from PiLp.contDiff_ofLp).comp contDiff_snd))
  have hmap : MapsTo x K (chart A.origin).target :=
    fun z hz => patchSubset A ⟨z.2,hz.2,rfl⟩
  have hy := (contMDiffOn_extChartAt_symm (I := M.model) A.origin).comp
    hx.contDiffOn.contMDiffOn hmap
  exact (hu.1.comp (ht.contMDiffOn.prodMk hy)
    (fun _ hz => ⟨lastTime A hz.1,mem_univ _⟩)).contDiffOn

lemma lastEquation (hg : IsFlow g (Icc a b)) (hu : ConjugateHeat g (Icc a b) u) :
    SlabEquation (lastBox A) (lastMetric A g) (boxed M (pull A u)) := by
  let B := lastBox A
  let P := lastMetric A g
  let f := localize B u
  have h := lastBounds A hg
  obtain ⟨m,hm,hb⟩ := h.lower
  have hp (z) (hz : z ∈ patchSlab B) : 0 < (P z).det := hm.trans_le (hb.exists.choose_spec z hz)
  have hi (i j) : ContDiffOn ℝ ∞ (fun z => (P z)⁻¹ i j) (patchSlab B) :=
    (h.inv i j).smooth.exists.choose_spec
  have hs : ContDiffOn ℝ ∞ f (patchSlab B) :=
    (lastSmooth A hu).comp (contDiffOn_snd.prodMk (PiLp.contDiff_toLp.contDiffOn.comp
      contDiffOn_fst (mapsTo_univ _ _))) (fun z hz => ⟨hz.2,Metric.ball_subset_closedBall hz.1⟩)
  change SlabEquation B P f
  refine ⟨hs,hi,?_⟩
  intro z hz
  have ht := lastTime A hz.2
  have hf : ScalarOn M univ (u (loc B z).1) :=
    hu.1.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht,mem_univ _⟩)
  have hl := patch_lap (P := P) (v := f) (g := g (loc B z).1) B (N := M) (F := id) rfl
    (fun _ _ => contMDiffAt_id) hf hz (fun _ _ => rfl) rfl (fun y hy => hp _ ⟨hy,hz.2⟩)
    (flux_diff (z := z) (smooth_slice hs hz)
      (fun i j => (smooth_slice (hi i j) hz).differentiableAt (by simp)))
  have hr := sample_potential (N := M) rfl B id hg (lastTime A) hz (hp _ hz)
  apply (reversed_heat hu B.t B.scale (lastTime A) hz.2 (loc B z).2).congr_deriv
  change B.scale^2 * (laplacian (g (loc B z).1) (u (loc B z).1) (compPatch B (N := M) id z.1) -
    scalar (g (loc B z).1) (loc B z).2 * f z) = _
  rw [mul_sub,hl,flowRhs]
  change _ = _ + (heatOperator M (boxTimes B) (sampleMetric B (N := M) id g)).C z 0 0 * f z
  rw [hr]
  change _ - B.scale^2 * (_ * f z) = _ + -(B.scale^2 * scalar (g (loc B z).1) (loc B z).2) * f z
  ring

lemma lastHeat (hg : IsFlow g (Icc a b)) :
    ∃ l L D H : ℝ, 0 < l ∧ l ≤ L ∧ 0 ≤ D ∧ 0 ≤ H ∧
    ∀ u : ℝ → M → ℝ, ConjugateHeat g (Icc a b) u → (∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x) →
      heatSubsolution A.radius l L D H 0 (pull A u) := by
  obtain ⟨l,hl,hl',he⟩ := patchElliptic _ (stationary A.origin hg) A
  have hL := hl'.trans ((one_le_inv₀ hl).mpr hl')
  have hell : ∀ᶠ i : ℕ in atTop, ∀ z ∈ patchSlab (lastBox A),
      elliptic (M := M) l l⁻¹ ((lastMetric A g z)⁻¹ : Sq M) :=
    Eventually.of_forall fun _ z hz => he.exists.choose_spec (patchLoc (lastBox A) z)
      ⟨interior_subset (lastMaps A hz).1,(lastMaps A hz).2⟩
  obtain ⟨d,H,hd,hH,hw⟩ := (lastBounds A hg).weak_bounds hl hL hell
  have hr : 0 < A.radius := by linarith [A.big]
  refine ⟨l,l⁻¹,A.radius*d,H*A.radius^2,hl,hL,by positivity,by positivity,?_⟩
  intro u hu hn
  obtain ⟨_,hc,hb⟩ := hw.exists
  exact (lastEquation A hg hu).weak hd hH (lastSmooth A hu)
    (fun t ht x => hn _ (lastTime A ht) _) hc hb


lemma lastMass (hg : IsFlow g (Icc a b)) (V : ∀ t, Volume (g t)) :
    ∃ m : ℝ, 0 < m ∧ ∀ u : ℝ → M → ℝ,
      (∀ t ∈ Icc a b, (∀ x, 0 ≤ u t x) ∧ (∫ x, u t x ∂(V t).measure.μ) = 1) →
      ∀ s ∈ boxTimes A,
      (∫⁻ x in Metric.ball 0 A.radius, ENNReal.ofReal (m * pull A u (s,x))) ≤ 1 := by
  obtain ⟨m,hm,hρ⟩ := patchDensity _ (stationary A.origin hg) A
  refine ⟨A.scale ^ M.dim * m,mul_pos (pow_pos A.pos _) hm,?_⟩
  intro u hu s hs
  let t := (lastBox A).t - A.scale^2*s
  obtain ⟨hn,he⟩ := hu t (lastTime A hs)
  have hi := Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
  have hV : (∫⁻ x, ENNReal.ofReal (u t x) ∂(V t).measure.μ) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),he,ENNReal.ofReal_one]
  have hP (x) (hx : x ∈ boxSet A) : inPatch A x ∈ patchSpace A :=
    interior_subset (inPatch_interior A hx)
  refine (patch_mass (N := M) A id rfl (V t) (u t) ?_ ?_ hm ?_).trans hV
  · intro x hx y hy h
    have hx' := (chart A.origin).symm.injOn (patchSubset A (hP x hx)) (patchSubset A (hP y hy)) h
    exact smul_right_injective _ A.pos.ne' (add_left_cancel hx')
  · exact fun _ _ => mdifferentiableAt_id
  · exact fun x hx => hρ.exists.choose_spec (inPatch A x,t) ⟨hP x hx,lastTime A hs⟩

end Terminal

section Restrict
variable {n : ℕ} {r R l L D H : ℝ} {c : Point n} {f : Scalar n}

lemma supported_integral {S : Set (Point n)} {φ : Scalar n} (hp : Test S φ)
    (g : Scalar n) (hg : ∀ z ∉ tsupport φ, g z = 0) :
    (∫ z, g z ∂measureOn S) = ∫ z, g z ∂((volume : Measure ℝ).prod (volume : Measure (Space n))) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hg z fun h => hz (hp.2.2 h))

lemma smaller (h : heatSubsolution R l L D H 0 f) (hr : 0 < r) (hrR : r ≤ R)
    (hs : cylinder r c ⊆ cylinder R 0) (hq : Q r c ⊆ Q R 0) :
    heatSubsolution r l L D H c f := by
  obtain ⟨hc,hn,A,B,d,k,hd,hk,hH,⟨hl,hL,hD,hA,hB,he⟩,g,⟨hu,hg,hK,hw⟩,hres⟩ := h
  have hm : measureOn (Q r c) ≤ measureOn (Q R 0) := Measure.restrict_mono hq le_rfl
  have ht {φ : Scalar n} (hp : Test (Q r c) φ) : Test (Q R 0) φ :=
    ⟨hp.1,hp.2.1,hp.2.2.trans hq⟩
  have hi {φ : Scalar n} (hp : Test (Q r c) φ) (F : Scalar n)
      (hF : ∀ z ∉ tsupport φ, F z = 0) :
      (∫ z, F z ∂measureOn (Q r c)) = ∫ z, F z ∂measureOn (Q R 0) :=
    (supported_integral hp F hF).trans (supported_integral (ht hp) F hF).symm
  refine ⟨hc.mono hs,fun z hz => hn z (hs hz),A,B,d,k,
    (mul_le_mul_of_nonneg_right hrR hD).trans hd,hk,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrR 2) hk).trans hH,
    ⟨hl,hL,hD,hA.mono_measure hm,hB.mono_measure hm,he.filter_mono (ae_mono hm)⟩,
    g,⟨hu.mono_measure hm,hg.mono_measure hm,fun K hsub => hK K (hsub.trans hq),?_⟩,?_⟩
  · intro φ hp v
    rw [hi hp _ (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]),
        hi hp _ (fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz])]
    exact hw φ (ht hp) v
  · intro φ hp hφ
    unfold WeakCylinders.residual
    rw [hi hp _ (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz,
      fderiv_of_notMem_tsupport ℝ hz])]
    exact hres φ (ht hp) hφ
end Restrict

def center (A : Patch M a b) (t : ℝ) (y : M) : Point M.dim :=
  let z := invLoc (lastBox A) (t,y)
  (z.2,WithLp.toLp 2 z.1)

lemma centered (A : Patch M a b) (t : ℝ) {y : M} (hy : y ∈ (chart A.origin).source)
    (u : ℝ → M → ℝ) : pull A u (center A t y) = u t y := by
  change localize (lastBox A) u (invLoc (lastBox A) (t,y)) = _
  unfold localize
  rw [loc_right (lastBox A) (z := (t,y)) hy]

lemma center_time (A : Patch M a b) (hA : A.scale ≤ 1) {t : ℝ} (ht : t < b)
    (hd : b-t ≤ A.scale^2) (y : M) :
    -(A.radius^2) ≤ (center A t y).1 - (Real.sqrt (b-t))^2 ∧ (center A t y).1 ≤ 0 := by
  have hp : 0 < A.scale^2 := sq_pos_of_pos A.pos
  have he : (center A t y).1 = (b-t)/A.scale^2 - A.radius^2 := by
    change (b-A.scale^2*A.radius^2-t)/A.scale^2 = _
    rw [div_eq_iff hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']
    ring
  rw [he,Real.sq_sqrt (sub_nonneg.mpr ht.le)]
  have hs : A.scale^2 ≤ 1 := by nlinarith [A.pos]
  have h₁ : b-t ≤ (b-t)/A.scale^2 :=
    (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (sub_nonneg.mpr ht.le) hs)
  have h₂ := (div_le_one hp).mpr hd
  constructor <;> nlinarith [A.big]


lemma charts (hM : Closed M) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hw : ∀ i, ConjugateHeat g (Icc a b) (w i))
    (hm : ∀ i t, t ∈ Icc a b → (∀ x, 0 ≤ w i t x) ∧ (∫ x, w i t x ∂(V t).measure.μ) = 1) :
    Charts a b w := by
  intro x
  obtain ⟨A,hA,hx⟩ := hasPatch hM (left_mem_Ico.mpr hab) x
  obtain ⟨l,L,D,H,hl,hL,hD,hH,hs⟩ := lastHeat A hg
  obtain ⟨m,hm',hM'⟩ := lastMass A hg V
  let S := {y : M | (a,y) ∈ cover A}
  have hS : S ∈ 𝓝 x :=
    (isOpen_interior.preimage (continuous_const.prodMk continuous_id)).mem_nhds hx
  refine ⟨S,hS,l,L,D,H,m,A.scale^2,hl,hL,hD,hH,hm',sq_pos_of_pos A.pos,?_⟩
  intro t ht hd y hy i
  let r := Real.sqrt (b-t)
  let c := center A t y
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hr' : r ≤ 1 := (Real.sqrt_le_iff.mpr ⟨A.pos.le,hd⟩).trans hA
  have hR := A.big
  have hz : (a,y) ∈ cover A := hy
  have hy₁ : y ∈ (chart A.origin).source := (interior_subset hz).1
  have hy₂ : (invLoc A (a,y)).1 ∈ disk M := (interior_subset hz).2.1
  have hfit : ‖c.2‖ < A.radius/2 := A.fits (invLoc A (a,y)).1 (by
    simp only [disk,Metric.mem_ball,dist_zero_right] at hy₂
    linarith)
  have hball : Metric.ball c.2 r ⊆ Metric.ball 0 A.radius := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    exact (dist_triangle z c.2 0).trans_lt (by rw [dist_zero_right]; linarith)
  obtain ⟨ht₁,ht₂⟩ := center_time A hA ht.2 hd y
  change -(A.radius^2) ≤ c.1-r^2 at ht₁
  change c.1 ≤ 0 at ht₂
  have hq : Q r c ⊆ Q A.radius 0 := by
    simp only [Q,Prod.fst_zero,Prod.snd_zero,zero_sub]
    exact prod_mono (Ioo_subset_Ioo ht₁ ht₂) hball
  have hc : cylinder r c ⊆ cylinder A.radius 0 := by
    simp only [cylinder,Prod.fst_zero,Prod.snd_zero,zero_sub]
    exact prod_mono (Ioc_subset_Ioc ht₁ ht₂) hball
  have hsub := smaller (hs (w i) (hw i) (fun s hs => (hm i s hs).1))
    hr (by linarith : r ≤ A.radius) hc hq
  refine ⟨c,fun _ => m,pull A (w i),centered A t hy₁ _,fun _ _ => le_rfl,hsub,?_,?_⟩
  · have hq' : Q r c ⊆ cylinder r c := prod_mono Ioo_subset_Ioc_self (Subset.refl _)
    exact (continuousOn_const.mul (hsub.1.mono hq')).aemeasurable (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  · intro s hs'
    have hs'' : s ∈ boxTimes A :=
      ⟨ht₁.trans hs'.1.le,hs'.2.le.trans ht₂⟩
    rw [ENNReal.ofReal_one]
    exact (lintegral_mono_set hball).trans (hM' _ (hm i) s hs'')

theorem result_theorem : result := by
  apply assemble regular_smooth
  intro M hM _ g a b hab hg V w hw hm
  exact charts hM hab hg hw hm

end IndexGeometry.GEO12.KernelLimit
