import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BlaschkeDivision
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BlaschkeProduct
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D01_02

noncomputable section
namespace FourVolumeAnalysis.AN04.BlaschkeDivision
open HardySpec BlaschkeZerosSpec ExpandedFA.PartIV.BlaschkeProducts
open Filter Metric
open MeasureTheory hiding extend
open scoped Topology

variable {p r : ℝ} {f g : Disk → ℂ}

private lemma inside (hr : r ∈ Set.Ioo (0 : ℝ) 1) (t : HardySpec.Circle) :
    (r : ℂ) * η t ∈ disk :=
  ExpandedFA.PartIV.HardyDisk.radial_point_mem_disk hr.1.le hr.2 t

private lemma unit (t : HardySpec.Circle) : ‖η t‖ = 1 :=
  ExpandedFA.PartIV.HardyDisk.norm_fourier_point 1 t

private lemma integrable (hf : holomorphic f) (hp : 0 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun t => ‖radial f r t‖ ^ p) dm := by
  have : IsFiniteMeasure dm := by unfold dm; infer_instance
  have hc : Continuous (radial f r) :=
    (DifferentiableOn.continuousOn hf).comp_continuous
      (continuous_const.mul (show Continuous η from (fourier 1).continuous)) (inside hr)
  exact (hc.norm.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma mpBound (hf : f ∈ Hp p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Mp p f r ≤ hpNorm p f := by
  obtain ⟨C,hC⟩ := hf.2.2
  exact le_ciSup (f := fun x : Set.Ioo (0 : ℝ) 1 => Mp p f x)
    ⟨C, by rintro _ ⟨x,rfl⟩; exact hC _ x.property⟩ ⟨r,hr⟩

private lemma compare (hp : 0 < p) (hf : holomorphic f) (hg : holomorphic g)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, c * ‖radial g r t‖ ≤ ‖radial f r t‖) :
    c * Mp p g r ≤ Mp p f r := by
  have nn (u : Disk → ℂ) : 0 ≤ Mp p u r :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  apply (Real.rpow_le_rpow_iff (mul_nonneg hc (nn g)) (nn f) hp).mp
  rw [Real.mul_rpow hc (nn g)]
  change c ^ p * Hardy.Mp p g r ^ p ≤ Hardy.Mp p f r ^ p
  rw [Hardy.Mp_rpow hp, Hardy.Mp_rpow hp]
  unfold Hardy.powerMean powerMean
  rw [← integral_const_mul]
  apply integral_mono ((integrable hg hp hr).const_mul _) (integrable hf hp hr)
  intro t
  simpa only [Real.mul_rpow hc (norm_nonneg _)] using
    Real.rpow_le_rpow (mul_nonneg hc (norm_nonneg _)) (h t) hp.le

private lemma nearBoundary {A : ℂ → ℂ} (ha : ContinuousOn A (closedBall 0 1))
    (hb : ∀ z, ‖z‖ = 1 → ‖A z‖ = 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {c : ℝ} (hc : c < 1) :
    ∃ R ∈ Set.Ioo (0 : ℝ) 1, r ≤ R ∧ ∀ t, c ≤ ‖A (R * η t)‖ := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous ha.norm) (1-c) (by linarith)
  obtain ⟨R,hR,h1⟩ := exists_between (max_lt hr.2 (show 1-δ < 1 by linarith))
  obtain ⟨hR,hdR⟩ := max_lt_iff.mp hR
  have h : R ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.trans hR,h1⟩
  refine ⟨R,h,hR.le,fun t => ?_⟩
  have hd' : dist ((R : ℂ) * η t) (η t) < δ := by
    rw [dist_eq_norm, ← sub_one_mul, norm_mul, unit, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr h1)]
    linarith
  have hle := hδ _ (ball_subset_closedBall (inside h t)) _ (by simp [unit]) hd'
  rw [Real.dist_eq, hb _ (unit t), abs_lt] at hle
  linarith

private lemma point_mem (i : Occurrence f) : point i ∈ disk := i.1.property.1

private lemma finiteBound (hf : f ∈ Hp p) (hg : holomorphic g)
    (s : Finset (Occurrence f))
    (he : ∀ z ∈ disk, extend f z = finiteProduct (@point f) s z * extend g z)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) : Mp p g r ≤ hpNorm p f := by
  have ha : AnalyticOnNhd ℂ (finiteProduct (@point f) s) (closedBall 0 1) := by
    intro z hz
    exact s.analyticAt_fun_prod (fun j _ => analyticAt_factor_closed (point_mem j) (by simpa using hz))
  have hb (z : ℂ) (hz : ‖z‖ = 1) : ‖finiteProduct (@point f) s z‖ = 1 := by
    simp only [finiteProduct, norm_prod]
    exact Finset.prod_eq_one fun j _ => factor_boundary _ (point_mem j) _ hz
  have ht : Tendsto (fun c : ℝ => c * Mp p g r) (𝓝[<] 1) (𝓝 (Mp p g r)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Iio (1 : ℝ)) (tendsto_id (α := ℝ) (x := 𝓝 1))).mul_const (Mp p g r)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with c hc hc0
  obtain ⟨R,hR,hrr,hcR⟩ := nearBoundary ha.continuousOn hb hr hc
  have hm : Mp p g r ≤ Mp p g R :=
    D01_02.monotoneOn_Mp hg hf.1 ⟨hr.1.le,hr.2⟩ ⟨hR.1.le,hR.2⟩ hrr
  refine (mul_le_mul_of_nonneg_left hm hc0.le).trans
    ((compare hf.1 hf.2.1 hg hR hc0.le ?_).trans (mpBound hf hR))
  intro t
  unfold radial
  rw [he _ (inside hR t), norm_mul]
  exact mul_le_mul_of_nonneg_right (hcR t) (norm_nonneg _)

private def restrictDisk (Q : ℂ → ℂ) : Disk → ℂ := fun z => Q z

private lemma extend_restrict (Q : ℂ → ℂ) (z : ℂ) (hz : z ∈ disk) :
    extend (restrictDisk Q) z = Q z := by
  simp [extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, hz, restrictDisk]

private lemma holo_restrict {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q disk) :
    holomorphic (restrictDisk Q) := hQ.congr (extend_restrict Q)

private lemma mpLimit {ι : Type} [Countable ι] (G : Finset ι → Disk → ℂ)
    (hp : 0 < p) (hg : holomorphic g) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hG : ∀ s, holomorphic (G s))
    (hdom : ∀ s t, ‖radial (G s) r t‖ ≤ ‖radial g r t‖)
    (hlim : ∀ t, Tendsto (fun s => radial (G s) r t) atTop (𝓝 (radial g r t))) :
    Tendsto (fun s => Mp p (G s) r) atTop (𝓝 (Mp p g r)) := by
  unfold Mp powerMean
  apply Tendsto.rpow_const _ (Or.inr (div_nonneg zero_le_one hp.le))
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun s t => ‖radial (G s) r t‖ ^ p) (f := fun t => ‖radial g r t‖ ^ p)
    (fun t => ‖radial g r t‖ ^ p) ?_ ?_ (integrable hg hp hr) ?_
  · exact Eventually.of_forall fun s => (integrable (hG s) hp hr).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hdom s t) hp.le
  · exact Eventually.of_forall fun t => (hlim t).norm.rpow_const (Or.inr hp.le)

-- Multiply the full quotient by the complementary product. This gives the
-- finite quotient even at a zero, with a common integrable majorant on each circle.
private lemma limitBound (hf : f ∈ Hp p) (hn : f ≠ 0) (hg : holomorphic g)
    (he : ∀ z ∈ disk, extend f z = B f z * extend g z)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) : Mp p g r ≤ hpNorm p f := by
  classical
  have : Countable (Occurrence f) := BlaschkeProduct.countable hf hn
  have hs := BlaschkeZeros.blaschke hf hn
  let T (s : Finset (Occurrence f)) :=
    familyProduct (fun j : {j // j ∉ s} => point j.val)
  let G (s : Finset (Occurrence f)) := restrictDisk (fun z => T s z * extend g z)
  have hG (s) : holomorphic (G s) := holo_restrict
    ((family_analytic (fun j : {j : Occurrence f // j ∉ s} => point j.val) (fun j => point_mem j.val) (hs.subtype _)).differentiableOn.mul hg)
  have hfin (s) : Mp p (G s) r ≤ hpNorm p f := by
    refine finiteBound hf (hG s) s ?_ hr
    intro z hz
    unfold G
    rw [extend_restrict _ _ hz, he z hz]
    unfold B
    rw [family_split (@point f) point_mem hs s hz, mul_assoc]
  have hrad (s t) : radial (G s) r t = T s (r * η t) * radial g r t :=
    extend_restrict (fun z => T s z * extend g z) _ (inside hr t)
  refine le_of_tendsto (mpLimit G hf.1 hg hr hG ?_ ?_) (Eventually.of_forall hfin)
  · intro s t
    rw [hrad, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (family_norm_le_one (fun j : {j : Occurrence f // j ∉ s} => point j.val)
        (fun j => point_mem j.val) (hs.subtype _) (inside hr t))
  · intro t
    have h : Tendsto (fun s => T s (r * η t)) atTop (𝓝 1) :=
      family_tail_tendsto_one (@point f) point_mem hs (inside hr t)
    simp only [hrad]
    simpa only [one_mul] using h.mul_const (radial g r t)

theorem division (hf : f ∈ Hp p) (hn : f ≠ 0) :
    ∃ g : Disk → ℂ, g ∈ Hp p ∧ (∀ z, g z ≠ 0) ∧
      (∀ z ∈ disk, extend f z = B f z * extend g z) ∧
      (∀ z ∈ disk, B f z ≠ 0 → extend g z = extend f z / B f z) ∧
      hpNorm p g = hpNorm p f := by
  have ho := BlaschkeProduct.orders hf hn
  have hfin := BlaschkeZeros.finiteOrder hf hn
  obtain ⟨Q,hQ,he,hd,hz⟩ := analytic_quotient_extension
    (DifferentiableOn.analyticOnNhd hf.2.1 isOpen_ball)
    ((BlaschkeProduct.holomorphic hf hn).analyticOnNhd isOpen_ball)
    hfin (fun z h => (ho z h).trans_ne (hfin z h)) (fun z h => (ho z h).le)
  let g := restrictDisk Q
  have hg : holomorphic g := holo_restrict hQ.differentiableOn
  have he' (z) (h : z ∈ disk) : extend f z = B f z * extend g z := by
    unfold g
    rw [extend_restrict Q z h, he z h]
  have hle (r) (h : r ∈ Set.Ioo (0 : ℝ) 1) := limitBound hf hn hg he' h
  have hgp : g ∈ Hp p := ⟨hf.1,hg,hpNorm p f,hle⟩
  refine ⟨g,hgp,fun z => hz z z.property (ho z z.property),he',?_,?_⟩
  · intro z h hB
    exact (extend_restrict Q z h).trans (hd z h hB)
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  unfold hpNorm
  refine le_antisymm (ciSup_le fun r => hle r r.property) (ciSup_le fun r => ?_)
  refine le_trans ?_ (mpBound hgp r.property)
  rw [← one_mul (Mp p f r)]
  apply compare hf.1 hg hf.2.1 r.property zero_le_one
  intro t
  unfold radial
  rw [one_mul, he' _ (inside r.property t), norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (BlaschkeProduct.bound hf hn _ (inside r.property t))

end FourVolumeAnalysis.AN04.BlaschkeDivision
