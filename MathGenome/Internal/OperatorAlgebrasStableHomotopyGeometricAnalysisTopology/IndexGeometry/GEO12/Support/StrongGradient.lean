import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.StrongGradient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SupportDistribution
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ContDiff
namespace IndexGeometry.GEO12.StrongGradient
open SupportDistribution
variable {m n : ℕ} {U S K : Set (Domain m n)}

abbrev Fn (m n : ℕ) := Domain m n → ℝ
def D (u : Fn m n) (i : Fin n) (z : Domain m n) := fderiv ℝ u z (0,e i)

structure B (S : Set (Domain m n)) (a : ℕ → Fn m n) : Prop where
  meas : ∀ k, AEStronglyMeasurable (a k) (volume.restrict S)
  bd : ∃ C : ℝ, ∀ k z, z ∈ S → ‖a k z‖ ≤ C

variable {a b : ℕ → Fn m n}
lemma B.int (ha : B S a) (hs : IsCompact S) (k : ℕ) : IntegrableOn (a k) S := by
  obtain ⟨C,h⟩ := ha.bd
  exact (integrableOn_const hs.measure_lt_top.ne).mono' (ha.meas k)
    ((ae_restrict_mem hs.measurableSet).mono (h k))

lemma B.mul (ha : B S a) (hb : B S b) : B S (fun k z => a k z * b k z) := by
  obtain ⟨C,h⟩ := ha.bd
  obtain ⟨E,l⟩ := hb.bd
  exact ⟨fun k => (ha.meas k).mul (hb.meas k), C*E, fun k z hz => by
    rw [norm_mul]; gcongr <;> first | exact h k z hz | exact l k z hz | exact (norm_nonneg _).trans (h k z hz)⟩

lemma B.sub (ha : B S a) (hb : B S b) : B S (fun k z => a k z - b k z) := by
  obtain ⟨C,h⟩ := ha.bd
  obtain ⟨E,l⟩ := hb.bd
  exact ⟨fun k => (ha.meas k).sub (hb.meas k), C+E, fun k z hz =>
    (norm_sub_le ..).trans (add_le_add (h k z hz) (l k z hz))⟩

lemma fixed {u : Fn m n} (hs : IsCompact S) (hu : ContinuousOn u S) : B S (fun _ => u) := by
  obtain ⟨C,h⟩ := hs.exists_bound_of_continuousOn hu
  exact ⟨fun _ => hu.aestronglyMeasurable hs.measurableSet,C,fun _ => h⟩

lemma B.zero (ha : B S a) (hs : IsCompact S)
    (ht : ∀ z ∈ S, Tendsto (fun k => a k z) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z in S, a k z) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := ha.bd
  simpa using tendsto_integral_of_dominated_convergence (fun _ => C) ha.meas
    (integrableOn_const hs.measure_lt_top.ne) (fun k => (ae_restrict_mem hs.measurableSet).mono (h k))
    ((ae_restrict_mem hs.measurableSet).mono ht)

lemma B.small (ha : B S a) (hb : B S b) (hs : IsCompact S)
    (ht : ∀ z ∈ S, Tendsto (fun k => a k z) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z in S, a k z * b k z) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := hb.bd
  apply (ha.mul hb).zero hs
  intro z hz
  exact squeeze_zero_norm (fun k => (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left (h k z hz) (norm_nonneg _))) (by simpa using (ht z hz).norm.mul_const C)


lemma compact_family (hs : IsCompact S) (hc : ∀ k, ContinuousOn (a k) S)
    {u : Fn m n} (ht : ∀ z ∈ S, ∀ (p : ℕ → ℕ) (w : ℕ → Domain m n),
    Tendsto p atTop atTop → Tendsto w atTop (𝓝[S] z) →
    Tendsto (fun k => a (p k) (w k)) atTop (𝓝 (u z))) : B S a := by
  refine ⟨fun k => (hc k).aestronglyMeasurable hs.measurableSet, ?_⟩
  have he : ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ S, ‖a k z‖ ≤ N := by
    by_contra! hn
    choose p hp w hw hw' using hn
    obtain ⟨z,hz,r,hr,hr'⟩ := hs.tendsto_subseq hw
    have hh := ht z hz (p ∘ r) (w ∘ r) ((tendsto_atTop_mono hp tendsto_id).comp hr.tendsto_atTop)
      (tendsto_nhdsWithin_iff.mpr ⟨hr',Eventually.of_forall fun i => hw _⟩)
    obtain ⟨R,hR⟩ := hh.norm.bddAbove_range
    obtain ⟨k,hk⟩ := ((tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop).eventually
      (eventually_ge_atTop R)).exists
    exact (hw' (r k)).not_ge ((hR (mem_range_self k)).trans hk)
  obtain ⟨N,hN⟩ := he
  choose C hC using fun k => hs.exists_bound_of_continuousOn (hc k)
  obtain ⟨R,hR⟩ := ((finite_Iic N).image C).bddAbove
  refine ⟨max R N, fun k z hz => ?_⟩
  rcases le_total k N with h|h
  · exact (hC k z hz).trans ((hR (mem_image_of_mem C h)).trans (le_max_left _ _))
  exact (hN k h z hz).trans (le_max_right _ _)

def common (U : Set (Domain m n)) (F : ℕ → Fn m n) :=
  ∀ K, IsCompact K → K ⊆ U → ∃ L : ℝ≥0, ∀ k, LipschitzOnWith L (F k) K

variable {F : ℕ → Fn m n} {f : Fn m n}
lemma common.localLip (h : common U F) (ho : IsOpen U) (k : ℕ) :
    LocallyLipschitzOn U (F k) := by
  intro x hx
  obtain ⟨T,hT,hxT,hTU⟩ := exists_compact_between (isCompact_singleton (x := x)) ho
    (singleton_subset_iff.mpr hx)
  obtain ⟨L,hL⟩ := h T hT hTU
  exact ⟨L,T,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp
    (hxT (mem_singleton x))),hL k⟩

lemma common.bound (h : common U F) (ho : IsOpen U) (hs : IsCompact S) (hu : S ⊆ U)
    (i : Fin n) : B S (fun k => D (F k) i) := by
  obtain ⟨T,hT,hST,hTU⟩ := exists_compact_between hs ho hu
  obtain ⟨L,hL⟩ := h T hT hTU
  refine ⟨fun k => ((ContinuousLinearMap.apply ℝ ℝ ((0,e i) : Domain m n)).continuous.measurable.comp
    (measurable_fderiv ℝ (F k))).aestronglyMeasurable, L * ‖((0,e i) : Domain m n)‖, ?_⟩
  intro k z hz
  exact ((fderiv ℝ (F k) z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (hST hz)) (hL k)) (norm_nonneg _))

lemma single (h : LocallyLipschitzOn U f) : common U (fun _ => f) := by
  intro K hk hu
  obtain ⟨L,hL⟩ := (h.mono hu).exists_lipschitzOnWith_of_compact hk
  exact ⟨L,fun _ => hL⟩

variable {G : ℕ → MetricField m n} {g : MetricField m n}
def W (g : MetricField m n) (i j : Fin n) (z : Domain m n) := (g z)⁻¹ i j * density g z
lemma coeff {p : ℕ → MetricField m n} {w : ℕ → Domain m n} {z : Domain m n}
    (hg : (g z).PosDef) (ht : Tendsto (fun k => p k (w k)) atTop (𝓝 (g z))) (i j : Fin n) :
    Tendsto (fun k => W (p k) i j (w k)) atTop (𝓝 (W g i j z)) := by
  have hin : ContinuousAt (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) (g z) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hg.det_pos.ne'
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hin.tendsto.comp ht) i) j).mul ((continuous_id.matrix_det.sqrt).continuousAt.tendsto.comp ht)

lemma Wcont (hg : Regular U g) (hu : S ⊆ U) (i j : Fin n) : ContinuousOn (W g i j) S := by
  intro z hz
  have hin : ContinuousAt (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) (g z) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hg.2.1 z (hu hz)).det_pos.ne'
  exact ((continuousAt_pi.mp (continuousAt_pi.mp (hin.comp (metric_cont hg (hu hz))) i) j).continuousWithinAt).mul
    (density_cont hg hu z hz)

lemma varying (hs : IsCompact S) (hu : S ⊆ U) (hg : Regular U g) (hG : ∀ k, Regular U (G k))
    (ht : ∀ i j, TendstoUniformlyOn (fun k z => G k z i j) (fun z => g z i j) atTop S) :
    B S (fun k => density (G k)) ∧ ∀ i j, B S (fun k => W (G k) i j) ∧
    ∀ z ∈ S, Tendsto (fun k => W (G k) i j z - W g i j z) atTop (𝓝 0) := by
  have aux : ∀ z ∈ S, ∀ (p : ℕ → ℕ) (w : ℕ → Domain m n),
      Tendsto p atTop atTop → Tendsto w atTop (𝓝[S] z) →
      Tendsto (fun k => G (p k) (w k)) atTop (𝓝 (g z)) := by
    intro z hz p w hp hw
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h : TendstoUniformlyOn (fun k y => G (p k) y i j) (fun y => g y i j) atTop S :=
      fun _ h => hp.eventually (ht i j _ h)
    exact h.tendsto_comp (((hg.2.2 i j).continuousOn.mono hu) z hz) hw
  constructor
  · exact compact_family (u := density g) hs (fun k => density_cont (hG k) hu)
      (fun z hz p w hp hw => (continuous_id.matrix_det.sqrt).continuousAt.tendsto.comp (aux z hz p w hp hw))
  intro i j
  refine ⟨compact_family (u := W g i j) hs (fun k => Wcont (hG k) hu i j)
    (fun z hz p w hp hw => coeff (g := g) (p := G ∘ p) (hg.2.1 z (hu hz)) (aux z hz p w hp hw) i j), ?_⟩
  intro z hz
  simpa using (coeff (g := g) (p := G) (w := fun _ => z) (hg.2.1 z (hu hz))
    (aux z hz id _ tendsto_id (tendsto_const_nhdsWithin hz)) i j).sub_const (W g i j z)

lemma localize {v : Fn m n} (hu : S ⊆ U) (hv : ∀ z ∉ S, v z = 0) :
    (∫ z in U, v z) = ∫ z in S, v z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hv,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hv z (mt (@hu z) hz))]

lemma weak_test (hs : IsCompact S) (hu : S ⊆ U) (ho : IsOpen U)
    (hl : common U a) (ha : B S a) (ht : ∀ z ∈ S, Tendsto (fun k => a k z) atTop (𝓝 0))
    {φ : Fn m n} (hφ : test U φ) (hp : tsupport φ ⊆ S) (i : Fin n) :
    Tendsto (fun k => ∫ z in S, D (a k) i z * φ z) atTop (𝓝 0) := by
  have hd := (single hφ.2.2).bound ho hs hu i
  have hb := fixed hs (hφ.2.2.continuousOn.mono hu)
  have h := (ha.small hd hs ht).neg
  rw [neg_zero] at h
  apply h.congr'
  filter_upwards with k
  have hc := chain U ho (a k) (hl.localLip ho k) φ hφ id contDiff_id
  have he := hc.2.2 (0,e i)
  rw [localize hu (v := fun z => fderiv ℝ (fun x => id (a k x) * φ x) z (0,e i)) (by
    intro z hz
    have hn : z ∉ tsupport (fun x => id (a k x) * φ x) := fun h => hz (hp (tsupport_mul_subset_right h))
    rw [(notMem_tsupport_iff_eventuallyEq.mp hn).fderiv_eq]
    simp)] at he
  symm
  rw [eq_neg_iff_add_eq_zero, ← integral_add (((hl.bound ho hs hu i).mul hb).int hs k)
    ((ha.mul hd).int hs k)]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hu hc.2.1] with z hz
  rw [hz.2.2.fderiv]
  simp [D, add_apply, smul_apply,mul_comm]


lemma approximate (hs : IsCompact S) (ha : B S a) {v : Fn m n} (hv : B S (fun _ => v))
    (ht : ∀ c : Fn m n, ContDiff ℝ ∞ c →
      Tendsto (fun k => ∫ z in S, a k z * c z) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z in S, a k z * v z) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := ha.bd
  let C := |R|+1
  have hC : 0 < C := by unfold C; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c,_,hc,herr⟩ := MemLp.exist_eLpNorm_sub_le (by simp : (1 : ENNReal) ≠ ⊤)
    le_rfl (memLp_one_iff_integrable.mpr (hv.int hs 0)) (show 0 < ε/2/C by positivity)
  have hb := fixed hs hc.continuous.continuousOn
  have hi : Integrable (v - c) (volume.restrict S) := (hv.int hs 0).sub (hb.int hs 0)
  have he : (∫ z in S, ‖(v - c) z‖) ≤ ε/2/C := by
    rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top herr).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  filter_upwards [Metric.tendsto_nhds.mp (ht c hc) (ε/2) (by positivity)] with k hk
  refine (dist_triangle _ (∫ z in S, a k z * c z) _).trans_lt ?_
  rw [dist_eq_norm_sub, ← integral_sub ((ha.mul hv).int hs k) ((ha.mul hb).int hs k)]
  have hh : ‖∫ z in S, a k z * v z - a k z * c z‖ ≤ ∫ z in S, C * ‖(v-c) z‖ := by
    apply norm_integral_le_of_norm_le (hi.norm.const_mul C)
    filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
    rw [← mul_sub,norm_mul,Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right ((hR k z hz).trans (by unfold C; linarith [le_abs_self R])) (norm_nonneg _)
  rw [integral_const_mul] at hh
  have hle := hh.trans ((le_div_iff₀' hC).mp he)
  exact (add_lt_add_of_le_of_lt hle hk).trans_eq (add_halves ε)

lemma weak (hs : IsCompact S) (hu : S ⊆ U) (ho : IsOpen U)
    (hl : common U a) (ha : B S a) (ht : ∀ z ∈ S, Tendsto (fun k => a k z) atTop (𝓝 0))
    {η : Fn m n} (hη : test U η) (hp : tsupport η ⊆ S) (i : Fin n)
    {v : Fn m n} (hv : B S (fun _ => v)) :
    Tendsto (fun k => ∫ z in S, D (a k) i z * η z * v z) atTop (𝓝 0) := by
  apply approximate hs ((hl.bound ho hs hu i).mul (fixed hs (hη.2.2.continuousOn.mono hu))) hv
  intro c hc
  have hlc := (hc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz.locallyLipschitzOn (s := U)
  have htest := (chain U ho c hlc η hη id contDiff_id).1
  simpa only [id_eq,mul_assoc,mul_comm (c _) (η _)] using
    weak_test hs hu ho hl ha ht htest (tsupport_mul_subset_right.trans hp) i


structure Vanishes (S : Set (Domain m n)) (a : ℕ → Fn m n) : Prop where
  int : ∀ k, IntegrableOn (a k) S
  lim : Tendsto (fun k => ∫ z in S, a k z) atTop (𝓝 0)

lemma Vanishes.add (ha : Vanishes S a) (hb : Vanishes S b) :
    Vanishes S (fun k z => a k z + b k z) := by
  refine ⟨fun k => (ha.int k).add (hb.int k), ?_⟩
  simp_rw [fun k => integral_add (ha.int k) (hb.int k)]
  simpa using ha.lim.add hb.lim

lemma vsum {r : ℕ} {c : Fin r → ℕ → Fn m n} (h : ∀ i, Vanishes S (c i)) :
    Vanishes S (fun k z => ∑ i, c i k z) := by
  refine ⟨fun k => integrable_finsetSum _ (fun i _ => (h i).int k), ?_⟩
  simp_rw [fun k => integral_finsetSum Finset.univ (fun i _ => (h i).int k)]
  simpa using tendsto_finsetSum Finset.univ (fun i _ => (h i).lim)

lemma B.err (ha : B S a) (hb : B S b) (hs : IsCompact S)
    (ht : ∀ z ∈ S, Tendsto (fun k => a k z) atTop (𝓝 0)) :
    Vanishes S (fun k z => a k z * b k z) :=
  ⟨(ha.mul hb).int hs,ha.small hb hs ht⟩

lemma shift (hs : IsCompact S) (hu : S ⊆ U) (ho : IsOpen U) (hl : common U F)
    (ht : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn F f atTop K) :
    LocallyLipschitzOn U f ∧ ∃ δ : ℕ → ℝ,
    let u := fun k z => f z - F k z + δ k
    common U u ∧ B S u ∧ (∀ z ∈ S, Tendsto (fun k => u k z) atTop (𝓝 0)) ∧
    ∀ k z, z ∈ S → 0 ≤ u k z := by
  have hf : common U (fun _ => f) := by
    intro K hk hku
    obtain ⟨L,hL⟩ := hl K hk hku
    have h := ht K hk hku
    exact ⟨L,fun _ => LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      le_of_tendsto ((h.tendsto_at hx).dist (h.tendsto_at hy))
        (Eventually.of_forall fun k => (hL k).dist_le_mul x hx y hy)⟩
  have hlf := hf.localLip ho 0
  let d := fun k z => dist (f z) (F k z)
  let A := fun k => insert (0 : ℝ) (d k '' S)
  let δ := fun k => sSup (A k)
  have hb : ∀ k, BddAbove (A k) := fun k =>
    ((hs.image_of_continuousOn (show ContinuousOn (d k) S from fun z hz =>
      (hlf.continuousOn.mono hu z hz).dist ((hl.localLip ho k).continuousOn.mono hu z hz))).insert 0).bddAbove
  have hd : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht S hs hu) (ε/2) (by positivity)] with k hk
    have hn : 0 ≤ δ k := le_csSup (hb k) (mem_insert _ _)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
    refine lt_of_le_of_lt (csSup_le ⟨0,mem_insert _ _⟩ ?_) (half_lt_self hε)
    rintro y (rfl|⟨z,hz,rfl⟩)
    · positivity
    exact (hk z hz).le
  refine ⟨hlf,δ,?_,?_,?_,?_⟩
  · intro K hk hku
    obtain ⟨L,hL⟩ := hl K hk hku
    obtain ⟨R,hR⟩ := hf K hk hku
    exact ⟨R+L+0,fun k => ((hR 0).sub (hL k)).add (LipschitzWith.const (δ k)).lipschitzOnWith⟩
  · apply compact_family (u := fun _ => 0) hs (fun k =>
      (((hlf.sub (hl.localLip ho k)).continuousOn.mono hu).add continuousOn_const))
    intro z hz p w hp hw
    have h : TendstoUniformlyOn (fun k => F (p k)) f atTop S :=
      fun _ h => hp.eventually (ht S hs hu _ h)
    have hc := hlf.continuousOn.mono hu z hz
    simpa using ((hc.tendsto.comp hw).sub (h.tendsto_comp hc hw)).add (hd.comp hp)
  · intro z hz
    simpa using (((ht S hs hu).tendsto_at hz).const_sub (f z)).add hd
  · intro k z hz
    have hm : dist (f z) (F k z) ≤ δ k := le_csSup (hb k) (mem_insert_of_mem _ (mem_image_of_mem _ hz))
    rw [Real.dist_eq] at hm
    linarith [(abs_le.mp hm).1]

lemma pos (hg : Regular U g) {z : Domain m n} (hz : z ∈ U) (v : Fn m n) :
    0 ≤ pairing g v v z * density g z := by
  refine mul_nonneg ?_ (Real.sqrt_nonneg _)
  let x := dx (slice v z.1) z.2
  have h := (hg.2.1 z hz).inv.posSemidef.dotProduct_mulVec_nonneg x
  simpa only [pairing,Matrix.mulVec,dotProduct,star_trivial,Finset.mul_sum,
    ← mul_assoc,mul_comm (x _) ((g z)⁻¹ _ _),x] using h


def remainderTerm (g H : MetricField m n) (f v u η : Fn m n) (i j : Fin n) (z : Domain m n) :=
  D u j z * η z * (W g i j z * D f i z) +
  (W H i j z - W g i j z) * (D v i z * D u j z * η z) +
  u z * (W H i j z * D v i z * D η j z)

lemma remainder_limit (hs : IsCompact S) (hu : S ⊆ U) (hg : Regular U g)
    (hc : ∀ i j, B S (fun k => W (G k) i j) ∧
    ∀ z ∈ S, Tendsto (fun k => W (G k) i j z - W g i j z) atTop (𝓝 0))
    (hf : LocallyLipschitzOn U f) (hF : common U F)
    (hl : common U a) (ha : B S a) (ht : ∀ z ∈ S, Tendsto (fun k => a k z) atTop (𝓝 0))
    {η : Fn m n} (hη : test U η) (hp : tsupport η ⊆ S) :
    Vanishes S (fun k z => ∑ i, ∑ j, remainderTerm g (G k) f (F k) (a k) η i j z) := by
  have he := fixed hs (hη.2.2.continuousOn.mono hu)
  apply vsum
  intro i
  apply vsum
  intro j
  have hW := fixed hs (Wcont hg hu i j)
  have hD := hl.bound hg.1 hs hu j
  have hv := hF.bound hg.1 hs hu i
  have hP := hW.mul ((single hf).bound hg.1 hs hu i)
  have h1 : Vanishes S (fun k z => D (a k) j z * η z * (W g i j z * D f i z)) :=
    ⟨((hD.mul he).mul hP).int hs,weak hs hu hg.1 hl ha ht hη hp j hP⟩
  exact (h1.add (((hc i j).1.sub hW).err ((hv.mul hD).mul he) hs (hc i j).2)).add
    (ha.err (((hc i j).1.mul hv).mul ((single hη.2.2).bound hg.1 hs hu j)) hs ht)

lemma energy_identity {H : MetricField m n} {v η : Fn m n} {z : Domain m n} (δ : ℝ)
    (hf : DifferentiableAt ℝ f z) (hv : DifferentiableAt ℝ v z) (he : DifferentiableAt ℝ η z) :
    let u := fun y => f y - v y + δ
    η z * (pairing g (v-f) (v-f) z * density g z) -
      (∑ i, ∑ j, remainderTerm g H f v u η i j z) =
    -pairing H v (fun y => u y * η y) z * density H z := by
  intro u
  have hd : DifferentiableAt ℝ u z := (hf.sub hv).add_const _
  have du (i : Fin n) : D u i z = D f i z - D v i z := by
    unfold D u
    erw [fderiv_add_const, fderiv_sub hf hv]
    rfl
  have dv (i : Fin n) : dx (slice (v-f) z.1) z.2 i = D v i z - D f i z := by
    rw [dx_slice (u := v-f) (hv.sub hf),fderiv_sub hv hf]
    rfl
  have dp (i : Fin n) : dx (slice (fun y => u y * η y) z.1) z.2 i =
      D u i z * η z + u z * D η i z := by
    erw [dx_slice (u := fun y => u y * η y) (hd.mul he), (hd.hasFDerivAt.mul he.hasFDerivAt).fderiv]
    simp [D,add_apply,smul_apply,mul_comm,add_comm]
  unfold pairing
  simp only [neg_mul,Finset.sum_mul,Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [dv,dv,dp,dx_slice hv]
  unfold remainderTerm W
  rw [du]
  unfold D
  ring

lemma energy_int (hs : IsCompact S) (hu : S ⊆ U) (hg : Regular U g)
    {v η : Fn m n} (hv : LocallyLipschitzOn U v) (he : LocallyLipschitzOn U η) :
    IntegrableOn (fun z => η z * (pairing g v v z * density g z)) S := by
  have hd := (single hv).bound hg.1 hs hu
  have hη := fixed hs (he.continuousOn.mono hu)
  have hi : IntegrableOn (fun z => ∑ i, ∑ j, η z * (W g i j z * D v i z * D v j z)) S :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hη.mul (((fixed hs (Wcont hg hu i j)).mul (hd i)).mul (hd j))).int hs 0
  apply Integrable.congr hi
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hu (ae_diff hg.1 hv)] with z hz
  unfold pairing
  simp only [Finset.sum_mul,Finset.mul_sum,dx_slice hz]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold W D
  ring

lemma local_pair {H : MetricField m n} {v φ : Fn m n} (hu : S ⊆ U) (hp : tsupport φ ⊆ S) :
    (∫ z in U, -pairing H v φ z * density H z) = ∫ z in S, -pairing H v φ z * density H z := by
  apply localize hu
  intro z hz
  have hh := notMem_tsupport_iff_eventuallyEq.mp (mt (@hp z) hz)
  have he : slice φ z.1 =ᶠ[𝓝 z.2] (fun _ => 0) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hh
  simp [pairing,dx,he.fderiv_eq]

lemma cutoff (hk : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U) :
    ∃ S η, IsCompact S ∧ S ⊆ U ∧ K ⊆ S ∧ test U η ∧ tsupport η ⊆ S ∧
      (∀ z, 0 ≤ η z) ∧ ∀ z ∈ K, η z = 1 := by
  obtain ⟨S,hs,hks,hsu⟩ := exists_compact_between hk ho hu
  obtain ⟨η,he,hr,hp,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_interior hk.isClosed hks
  have ht : tsupport η ⊆ S := by
    rw [tsupport,hp]
    exact closure_minimal interior_subset hs.isClosed
  exact ⟨S,η,hs,hsu,hks.trans interior_subset,
    ⟨hs.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hsu,
      (show ContDiff ℝ 1 η by simpa using he).locallyLipschitz.locallyLipschitzOn⟩,
    ht,fun z => (hr (mem_range_self z)).1,fun z hz => (h1 z).mp hz⟩


theorem strong : Specs.IndexGeometry.GEO12.StrongGradient.strong := by
  intro m n U G g F f hg hG hmetric ht hl hlap K hk hku
  change common U F at hl
  obtain ⟨S,η,hs,hu,hks,hη,hp,hn,h1⟩ := cutoff hk hg.1 hku
  obtain ⟨C,hC⟩ := hlap S hs hu
  obtain ⟨hf,δ,ha,hb,hlim,hpos⟩ := shift hs hu hg.1 hl ht
  let a := fun k z => f z - F k z + δ k
  change common U a at ha
  obtain ⟨hd,hW⟩ := varying hs hu hg hG (hmetric S hs hu)
  let R := fun k z => ∑ i, ∑ j, remainderTerm g (G k) f (F k) (a k) η i j z
  have hr : Vanishes S R := remainder_limit hs hu hg hW hf hl ha hb hlim hη hp
  have hc := fixed (u := fun _ => C) hs continuousOn_const
  have he := fixed hs (hη.2.2.continuousOn.mono hu)
  let Q := fun k z => a k z * (C * η z * density (G k) z)
  have hq : Vanishes S Q := hb.err ((hc.mul he).mul hd) hs hlim
  have htend := hq.lim.add hr.lim
  rw [zero_add] at htend
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
  · intro k
    exact integral_nonneg_of_ae ((ae_restrict_mem hk.measurableSet).mono fun z hz =>
      pos hg (hku hz) _)
  intro k
  let φ := fun z => a k z * η z
  have hφ : test U φ := (chain U hg.1 (a k) (ha.localLip hg.1 k) η hη id contDiff_id).1
  have hpφ : tsupport φ ⊆ S := tsupport_mul_subset_right.trans hp
  have hout : ∀ z ∉ S, φ z = 0 := fun z hz => by
    by_contra h
    exact hz (hpφ (subset_tsupport φ h))
  have hi := hC k φ hφ hpφ (by
    intro z _
    by_cases hz : z ∈ S
    · exact mul_nonneg (hpos k z hz) (hn z)
    rw [hout z hz])
  rw [local_pair hu hpφ,localize hu (v := fun z => C * φ z * density (G k) z)
    (fun z hz => by rw [hout z hz,mul_zero,zero_mul])] at hi
  let E := fun z => pairing g (F k - f) (F k - f) z * density g z
  have hE : IntegrableOn (fun z => η z * E z) S :=
    energy_int hs hu hg ((hl.localLip hg.1 k).sub hf) hη.2.2
  calc
    (∫ z in K, E z) = ∫ z in K, η z * E z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
      rw [h1 z hz,one_mul]
    _ ≤ ∫ z in S, η z * E z := setIntegral_mono_set hE
      ((ae_restrict_mem hs.measurableSet).mono fun z hz => mul_nonneg (hn z) (pos hg (hu hz) _))
      (Eventually.of_forall fun _ hz => hks hz)
    _ ≤ (∫ z in S, Q k z) + ∫ z in S, R k z := by
      rw [← sub_le_iff_le_add, ← integral_sub hE (hr.int k)]
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (hi.trans_eq (integral_congr_ae ?_))
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hu (ae_diff hg.1 hf),
          ae_restrict_of_ae_restrict_of_subset hu (ae_diff hg.1 (hl.localLip hg.1 k)),
          ae_restrict_of_ae_restrict_of_subset hu (ae_diff hg.1 hη.2.2)] with z hzf hzv hze
        exact energy_identity (g := g) (H := G k) (δ k) hzf hzv hze
      · filter_upwards with z
        unfold Q φ
        ring

end IndexGeometry.GEO12.StrongGradient
