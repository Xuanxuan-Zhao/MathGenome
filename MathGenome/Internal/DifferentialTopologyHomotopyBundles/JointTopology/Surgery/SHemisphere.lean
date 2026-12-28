import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SHemisphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Analytic.OfScalars

noncomputable section
namespace JointTopology.SHemisphere
open HandleData Set Filter Topology Real FormalMultilinearSeries
open scoped ContDiff NNReal ENNReal
variable {n : ℕ}

private abbrev a := π / 2
private lemma ap : 0 < a := Real.pi_div_two_pos

private def coeff (k m : ℕ) : ℝ := (-1 : ℝ)^m / (Nat.factorial (2*m+k) : ℝ)

private lemma seriesSmooth (k : ℕ) :
    ContDiffAt ℝ ∞ (ofScalarsSum (coeff k) : ℝ → ℝ) 0 := by
  let p := ofScalars ℝ (coeff k)
  have h : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (r := 1) 1 ?_
    intro m
    simp [p, coeff, norm_div, norm_pow]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (2*m+k))
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le h)).analyticAt.contDiffAt

private lemma cosSeries (r : ℝ) : ofScalarsSum (coeff 0) (r^2) = cos r := by
  rw [ofScalars_sum_eq, Real.cos_eq_tsum]
  apply tsum_congr
  intro m
  simp only [coeff, Nat.add_zero, smul_eq_mul, pow_mul]
  ring

private lemma sincSeries (r : ℝ) : ofScalarsSum (coeff 1) (r^2) = sinc r := by
  rw [ofScalars_sum_eq]
  by_cases h : r = 0
  · subst r
    rw [tsum_eq_single 0]
    · simp [coeff]
    · intro m hm
      simp [zero_pow hm]
  rw [Real.sinc_of_ne_zero h, Real.sin_eq_tsum, ← tsum_div_const]
  apply tsum_congr
  intro m
  simp only [coeff, smul_eq_mul, pow_succ, pow_mul]
  rw [mul_div_right_comm, ← mul_assoc, mul_div_cancel_right₀ _ h]

private lemma smoothRadial (x : V n) :
    ContDiffAt ℝ ∞ (fun y : V n => sinc (a * ‖y‖)) x ∧
    ContDiffAt ℝ ∞ (fun y : V n => cos (a * ‖y‖)) x := by
  by_cases hx : x = 0
  · subst x
    have h : ContDiffAt ℝ ∞ (fun y : V n => (a * ‖y‖)^2) 0 := by
      simp_rw [mul_pow]
      exact contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ)
    have aux (k : ℕ) := (seriesSmooth k).comp_of_eq (0 : V n) h (by simp)
    constructor
    · simpa [ContDiffAt, Function.comp_def, sincSeries] using aux 1
    · simpa [ContDiffAt, Function.comp_def, cosSeries] using aux 0
  have h : ContDiffAt ℝ ∞ (fun y : V n => a * ‖y‖) x :=
    contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)
  refine ⟨?_, h.cos⟩
  have hn := mul_ne_zero ap.ne' (norm_ne_zero_iff.mpr hx)
  apply (h.sin.div h hn).congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne hn] with y hy using sinc_of_ne_zero hy


private def scale (x : V n) := a * sinc (a * ‖x‖)
private def horiz (x : V n) := scale x • x
private def cap (b : Bool) (x : V n) : V n × ℝ :=
  (horiz x, if b then cos (a * ‖x‖) else -cos (a * ‖x‖))

private lemma scaleSmooth (x : V n) : ContDiffAt ℝ ∞ scale x :=
  contDiffAt_const.mul (smoothRadial x).1

private lemma capSmooth (b : Bool) (x : V n) : ContDiffAt ℝ ∞ (cap b) x := by
  have h : ContDiffAt ℝ ∞ horiz x := (scaleSmooth x).smul contDiffAt_id
  cases b
  · exact h.prodMk (smoothRadial x).2.neg
  · exact h.prodMk (smoothRadial x).2

private lemma horiz_eq (x : V n) : horiz x = (sin (a * ‖x‖) / ‖x‖) • x := by
  by_cases h : x = 0
  · simp [h, horiz]
  have hn := norm_ne_zero_iff.mpr h
  unfold horiz scale
  rw [sinc_of_ne_zero (mul_ne_zero ap.ne' hn)]
  congr 1
  field_simp [ap.ne']

private lemma angle {x : V n} (hx : ‖x‖ ≤ 1) : a * ‖x‖ ∈ Icc (-a) a :=
  ⟨(neg_nonpos.mpr ap.le).trans (mul_nonneg ap.le (norm_nonneg _)),
   mul_le_of_le_one_right ap.le hx⟩

private lemma horiz_norm {x : V n} (hx : ‖x‖ ≤ 1) : ‖horiz x‖ = sin (a * ‖x‖) := by
  by_cases h : x = 0
  · simp [h, horiz]
  have hs := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ap.le (norm_nonneg x))
    ((angle hx).2.trans (by unfold a; linarith [pi_pos]))
  rw [horiz_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

private lemma scalePos {x : V n} (hx : ‖x‖ ≤ 1) : 0 < scale x := by
  apply mul_pos ap (sinc_pos _)
  rw [abs_of_nonneg (mul_nonneg ap.le (norm_nonneg _))]
  exact (angle hx).2.trans_lt (by unfold a; linarith [pi_pos])

private def diskMap (b : Bool) (x : Disk n) : Round n :=
  ⟨cap b x.val, by
    simp only [cap, horiz_norm x.property]
    split <;> simp [sin_sq_add_cos_sq]⟩

private lemma diskCont (b : Bool) : Continuous (diskMap (n := n) b) :=
  ((continuous_iff_continuousAt.mpr fun x => (capSmooth (n := n) b x).continuousAt).comp
    continuous_subtype_val).subtype_mk _

private lemma recover {x : V n} (hx : ‖x‖ ≤ 1) :
    arcsin ‖horiz x‖ / a = ‖x‖ := by
  rw [horiz_norm hx, arcsin_sin (angle hx).1 (angle hx).2, mul_div_cancel_left₀ _ ap.ne']

private lemma horizontalInj {x y : Disk n} (h : horiz x.val = horiz y.val) : x = y := by
  have he : ‖x.val‖ = ‖y.val‖ := by rw [← recover x.property, h, recover y.property]
  have es : scale y.val = scale x.val := by unfold scale; rw [he]
  unfold horiz at h
  rw [es] at h
  exact Subtype.ext (smul_right_injective (V n) (scalePos x.property).ne' h)

private lemma capMeet (x y : Disk n) :
    diskMap false x = diskMap true y ↔ ∃ u : Sphere n, edge u = x ∧ edge u = y := by
  constructor
  · intro h
    have he : x = y := horizontalInj (congrArg (fun z : Round n => z.val.1) h)
    subst y
    have hc : -cos (a * ‖x.val‖) = cos (a * ‖x.val‖) :=
      congrArg (fun z : Round n => z.val.2) h
    have hn : ‖x.val‖ = 1 := by
      refine x.property.eq_of_not_lt ?_
      intro hl
      have hp := cos_pos_of_mem_Ioo (x := a * ‖x.val‖)
        ⟨(neg_lt_zero.mpr ap).trans_le (mul_nonneg ap.le (norm_nonneg _)),
          mul_lt_of_lt_one_right ap hl⟩
      linarith
    exact ⟨⟨x.val, hn⟩, rfl, rfl⟩
  · rintro ⟨u, rfl, rfl⟩
    apply Subtype.ext
    change cap false u.val = cap true u.val
    simp [cap, u.property, a]

private lemma diskOnto : Function.Surjective
    (Sum.elim (diskMap (n := n) false) (diskMap true)) := by
  intro p
  let r := arcsin ‖p.val.1‖ / a
  have eq := p.property
  have hn := norm_nonneg p.val.1
  have hu : ‖p.val.1‖ ≤ 1 := by nlinarith [sq_nonneg p.val.2]
  have hr : 0 ≤ r := div_nonneg (arcsin_nonneg.mpr hn) ap.le
  have hr' : r ≤ 1 := (div_le_one ap).mpr (arcsin_le_pi_div_two _)
  have ha : a * r = arcsin ‖p.val.1‖ := mul_div_cancel₀ _ ap.ne'
  let s := a * sinc (a*r)
  have hs : 0 < s := by
    apply mul_pos ap (sinc_pos _)
    rw [abs_of_nonneg (mul_nonneg ap.le hr)]
    exact (mul_le_of_le_one_right ap.le hr').trans_lt (by unfold a; linarith [pi_pos])
  have hsr : s * r = ‖p.val.1‖ := by
    rw [show s * r = sinc (a*r) * (a*r) by unfold s; ring, ha]
    by_cases h : arcsin ‖p.val.1‖ = 0
    · simpa [h] using sin_arcsin (by linarith : -1 ≤ ‖p.val.1‖) hu
    rw [sinc_of_ne_zero h, div_mul_cancel₀ _ h, sin_arcsin (by linarith) hu]
  have hx : ‖s⁻¹ • p.val.1‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← hsr,
      inv_mul_cancel_left₀ hs.ne']
  let x : Disk n := ⟨s⁻¹ • p.val.1, hx.le.trans hr'⟩
  have hh : horiz x.val = p.val.1 := by
    unfold horiz scale
    rw [show ‖x.val‖ = r from hx]
    exact smul_inv_smul₀ hs.ne' _
  have hc : cos (a * ‖x.val‖) = |p.val.2| := by
    rw [show ‖x.val‖ = r from hx, ha, cos_arcsin, show 1 - ‖p.val.1‖^2 = p.val.2^2 by linarith,
      sqrt_sq_eq_abs]
  rcases le_total p.val.2 0 with h | h
  · refine ⟨Sum.inl x, Subtype.ext (Prod.ext hh ?_)⟩
    change -cos (a * ‖x.val‖) = _
    rw [hc, abs_of_nonpos h, neg_neg]
  · exact ⟨Sum.inr x, Subtype.ext (Prod.ext hh (hc.trans (abs_of_nonneg h)))⟩

private lemma atPole :
    ∃ G : V n → V n, ContDiffAt ℝ ∞ G (horiz 0) ∧
      ∀ᶠ y in 𝓝 (0 : V n), G (horiz y) = y := by
  let c := fun y : V n => sinc (a * ‖y‖)
  let f := fun y : V n => c y • y
  have hc : ContDiffAt ℝ ∞ c 0 := (smoothRadial 0).1
  have hf : ContDiffAt ℝ ∞ f 0 := hc.smul contDiffAt_id
  let L := ContinuousLinearEquiv.refl ℝ (V n)
  have hd : HasFDerivAt f L.toContinuousLinearMap 0 := by
    have d := (hc.differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : V n))
    have h0 : c 0 = 1 := by simp [c]
    simp only [h0, one_smul, id_eq, ContinuousLinearMap.smulRight_zero, add_zero] at d
    exact d
  have e (x : V n) : a⁻¹ • horiz x = f x := by
    unfold horiz scale
    rw [mul_smul, inv_smul_smul₀ ap.ne']
  have nz : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨fun z => hf.localInverse hd nz (a⁻¹ • z), ?_, ?_⟩
  · have hi := hf.to_localInverse hd nz
    rw [← e 0] at hi
    have hs : ContDiffAt ℝ ∞ (fun z : V n => a⁻¹ • z) (horiz 0) := by fun_prop
    exact hi.comp (horiz 0) hs
  · filter_upwards [(hf.hasStrictFDerivAt' hd nz).eventually_left_inverse] with y hy
    rw [e]
    exact hy

private lemma horizontalInverse {x : V n} (hx : ‖x‖ < 1) :
    ∃ G : V n → V n, ContDiffAt ℝ ∞ G (horiz x) ∧
      ∀ᶠ y in 𝓝[{y | ‖y‖ < 1}] x, G (horiz y) = y := by
  by_cases hx0 : x = 0
  · subst x
    obtain ⟨G, h, e⟩ := atPole (n := n)
    exact ⟨G, h, e.filter_mono nhdsWithin_le_nhds⟩
  have hp : 0 < ‖horiz x‖ := by
    rw [horiz, norm_smul]
    exact mul_pos (norm_pos_iff.mpr (scalePos hx.le).ne') (norm_pos_iff.mpr hx0)
  have hu : ‖horiz x‖ < 1 := by
    rw [horiz_norm hx.le, ← Real.sin_pi_div_two]
    exact strictMonoOn_sin (angle hx.le) ⟨by linarith [pi_pos], le_rfl⟩
      (mul_lt_of_lt_one_right ap hx)
  let G := fun z : V n => (arcsin ‖z‖ / a / ‖z‖) • z
  refine ⟨G, ?_, ?_⟩
  · have hn : ContDiffAt ℝ ∞ (fun z : V n => ‖z‖) (horiz x) :=
      contDiffAt_id.norm ℝ (norm_pos_iff.mp hp)
    exact ((((contDiffAt_arcsin (by linarith : ‖horiz x‖ ≠ -1) hu.ne).comp _ hn).div
      contDiffAt_const ap.ne').div hn hp.ne').smul contDiffAt_id
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change ‖y‖ < 1 at hy
    unfold G
    rw [recover hy.le]
    by_cases h : y = 0
    · simp [h, horiz]
    have hs := scalePos hy.le
    unfold horiz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul,
      show ‖y‖ / (scale y * ‖y‖) * scale y = 1 by field_simp [hs.ne', norm_ne_zero_iff.mpr h],
      one_smul]

private lemma capNeighborhood [CompactSpace (Disk n)] (b : Bool) (x : Disk n) (hx : ‖x.val‖ < 1) :
    range (diskMap b) ∈ 𝓝 (diskMap b x) := by
  have hn : diskMap b x ∉ range (diskMap (!b)) := by
    rintro ⟨y, hy⟩
    cases b
    · obtain ⟨u, hu, _⟩ := (capMeet x y).mp hy.symm
      subst x
      exact hx.ne u.property
    · obtain ⟨u, _, hu⟩ := (capMeet y x).mp hy
      subst x
      exact hx.ne u.property
  have hc := (diskCont (n := n) (!b)).isClosedMap.isClosed_range
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with z hz
  obtain ⟨y, rfl⟩ := diskOnto z
  cases b <;> cases y with
  | inl y => first | exact ⟨y, rfl⟩ | exact (hz ⟨y, rfl⟩).elim
  | inr y => first | exact ⟨y, rfl⟩ | exact (hz ⟨y, rfl⟩).elim

private lemma capPatch [CompactSpace (Disk n)] (emb : ∀ b, IsEmbedding (diskMap (n := n) b)) (b : Bool) : smoothPatch {x : V n | ‖x‖ < 1} (cap b) := by
  intro x hx
  obtain ⟨G, h, e⟩ := horizontalInverse (x := x) hx
  refine ⟨capSmooth b x, G ∘ Prod.fst, h.comp (cap b x) contDiffAt_fst, e, ?_⟩
  let d : Disk n := ⟨x, le_of_lt hx⟩
  erw [← map_nhds_subtype_val (diskMap b d), ← (emb b).map_nhds_of_mem d (capNeighborhood b d hx),
    eventually_map, eventually_map]
  have ho : IsOpen {x : V n | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at e
  have ht : Tendsto Subtype.val (𝓝 d) (𝓝 x) := continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually e, ht.eventually (ho.eventually_mem hx)] with y hy hym
  change ‖G (horiz y.val)‖ < 1 ∧ cap b (G (horiz y.val)) = cap b y.val
  rw [hy]
  exact ⟨hym, rfl⟩


private def collarMap (p : V n × ℝ) : V n × ℝ :=
  (cos (a*p.2) • p.1, sin (a*p.2))

private def collarInv (p : V n × ℝ) : V n × ℝ :=
  ((cos (arcsin p.2))⁻¹ • p.1, arcsin p.2 / a)

private lemma signedAngle {t : ℝ} (ht : |t| < 1) : a*t ∈ Ioo (-a) a := by
  apply abs_lt.mp
  rw [abs_mul, abs_of_pos ap]
  exact mul_lt_of_lt_one_right ap ht

private lemma collarPatch :
    smoothPatch {p : V n × ℝ | ‖p.1‖ = 1 ∧ |p.2| < 1} collarMap := by
  intro p hp
  refine ⟨?_, collarInv, ?_, ?_, ?_⟩
  · unfold collarMap
    fun_prop
  · have ha := signedAngle hp.2
    have hc := cos_pos_of_mem_Ioo ha
    have hh : (collarMap p).2 ^ 2 < 1 := by
      change sin (a*p.2) ^ 2 < 1
      nlinarith [sin_sq_add_cos_sq (a*p.2)]
    have hd : ContDiffAt ℝ ∞ (fun q : V n × ℝ => arcsin q.2) (collarMap p) :=
      (contDiffAt_arcsin (by nlinarith : (collarMap p).2 ≠ -1) (by nlinarith)).comp _
        contDiffAt_snd
    have he : cos (arcsin (collarMap p).2) ≠ 0 := by
      change cos (arcsin (sin (a*p.2))) ≠ 0
      rw [arcsin_sin ha.1.le ha.2.le]
      exact hc.ne'
    exact ((hd.cos.inv he).smul contDiffAt_fst).prodMk (hd.div contDiffAt_const ap.ne')
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have ha := signedAngle hq.2
    simp only [collarInv, collarMap, arcsin_sin ha.1.le ha.2.le,
      inv_smul_smul₀ (cos_pos_of_mem_Ioo ha).ne', mul_div_cancel_left₀ _ ap.ne']

  · have ha := signedAngle hp.2
    have hl : |(collarMap p).2| < 1 := by
      have hc := cos_pos_of_mem_Ioo ha
      change |sin (a*p.2)| < 1
      rw [abs_lt]
      constructor <;> nlinarith [sin_sq_add_cos_sq (a*p.2)]
    have ho : IsOpen {z : V n × ℝ | |z.2| < 1} :=
      isOpen_lt continuous_snd.abs continuous_const
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hl)] with z hz ht
    change ‖z.1‖ ^ 2 + z.2 ^ 2 = 1 at hz
    obtain ⟨hl', hu'⟩ := abs_lt.mp (show |z.2| < 1 from ht)
    have hi : arcsin z.2 ∈ Ioo (-a) a :=
      ⟨neg_pi_div_two_lt_arcsin.mpr hl', arcsin_lt_pi_div_two.mpr hu'⟩
    have hc := cos_pos_of_mem_Ioo hi
    have hn : ‖z.1‖ = cos (arcsin z.2) := by
      rw [cos_arcsin, show 1 - z.2^2 = ‖z.1‖^2 by linarith, sqrt_sq (norm_nonneg _)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [collarInv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), hn,
        inv_mul_cancel₀ hc.ne']
    · change |arcsin z.2 / a| < 1
      rw [abs_div, abs_of_pos ap, div_lt_one ap]
      exact abs_lt.mpr hi
    · simp only [collarInv, collarMap, mul_div_cancel₀ _ ap.ne',
        smul_inv_smul₀ hc.ne', sin_arcsin hl'.le hu'.le]

private lemma collarAgreement (u : Sphere n) (t : ℝ) (ht : |t| < 1) :
    collarMap (u.val, t) =
      (if t ≤ 0 then diskMap false (radial u t ht) else diskMap true (radial u t ht)).val := by
  have hr := sub_pos.mpr ht
  have hn : ‖(radial u t ht).val‖ = 1 - |t| := by
    simp [radial, norm_smul, Real.norm_eq_abs, abs_of_pos hr, u.property]
  have ha : a * ‖(radial u t ht).val‖ = π / 2 - a * |t| := by rw [hn, mul_sub, mul_one]
  have hh : horiz (radial u t ht).val = cos (a*t) • u.val := by
    rw [horiz_eq, ha, sin_pi_div_two_sub, hn]
    change _ • ((1 - |t|) • u.val) = _
    rw [smul_smul, div_mul_cancel₀ _ hr.ne', ← abs_of_pos ap, ← abs_mul, cos_abs,
      abs_of_pos ap]
  split
  next h =>
    change (cos (a*t) • u.val, sin (a*t)) = (horiz _, -cos (a * ‖(radial u t ht).val‖))
    rw [hh, ha, cos_pi_div_two_sub, abs_of_nonpos h, mul_neg, sin_neg, neg_neg]
  next h =>
    change (cos (a*t) • u.val, sin (a*t)) = (horiz _, cos (a * ‖(radial u t ht).val‖))
    rw [hh, ha, cos_pi_div_two_sub, abs_of_pos (lt_of_not_ge h)]

theorem comparison : comparisonType := by
  intro n _
  have : CompactSpace (Disk n) := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact {x : V n | ‖x‖ ≤ 1}
    rw [show {x : V n | ‖x‖ ≤ 1} = Metric.closedBall 0 1 by ext; simp]
    exact isCompact_closedBall _ _
  have emb (b : Bool) : IsEmbedding (diskMap (n := n) b) := by
    apply IsClosedEmbedding.isEmbedding
    apply (diskCont b).isClosedEmbedding
    intro x y h
    exact horizontalInj (congrArg (fun z : Round n => z.val.1) h)
  have h : Continuous (Sum.elim (diskMap (n := n) false) (diskMap true)) :=
    continuous_sum_dom.mpr ⟨diskCont false, diskCont true⟩
  refine ⟨diskMap false, diskMap true, cap false, cap true, collarMap,
    h.isClosedMap.isQuotientMap h diskOnto, emb false, emb true, capMeet, ?_,
    capPatch emb false, capPatch emb true, collarAgreement, collarPatch⟩
  intro x
  exact ⟨rfl, rfl, rfl, rfl, rfl, horiz_eq x.val⟩

end JointTopology.SHemisphere
