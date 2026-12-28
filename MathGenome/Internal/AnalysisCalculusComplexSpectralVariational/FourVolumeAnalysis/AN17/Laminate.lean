import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Laminate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevSupport
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevCutoff
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_PERIODIC_AVERAGE

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Set Filter
open scoped Topology InnerProductSpace NNReal
namespace FourVolumeAnalysis.AN17.Laminate
variable {n m : ℕ}

private lemma wave_bounds {θ : ℝ} (h : 0 < θ) (h' : θ < 1) (t : ℝ) :
    -Int.fract t ≤ wave θ t ∧ Int.fract t - 1 ≤ wave θ t ∧ wave θ t ≤ 0 := by
  unfold wave
  have a := Int.fract_nonneg t
  have b := Int.fract_lt_one t
  exact ⟨le_max_of_le_left (by nlinarith), le_max_of_le_right (by nlinarith),
    max_le (by nlinarith) (by nlinarith)⟩

private lemma wave_lip {θ : ℝ} (h : 0 < θ) (h' : θ < 1) :
    LipschitzWith 1 (wave θ) := by
  have aux (x y : ℝ) (hxy : x ≤ y) : dist (wave θ x) (wave θ y) ≤ dist x y := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), abs_le]
    rcases (Int.floor_mono hxy).eq_or_lt with he|he
    · have hx : Int.fract y - Int.fract x = y - x := by simp only [Int.fract,he]; ring
      unfold wave
      constructor
      · rw [le_sub_iff_add_le, add_max]
        exact max_le (le_max_of_le_left (by nlinarith)) (le_max_of_le_right (by nlinarith))
      · rw [sub_le_iff_le_add, add_max]
        exact max_le (le_max_of_le_left (by nlinarith)) (le_max_of_le_right (by nlinarith))
    · have hd : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast he
      obtain ⟨_,hx,hx'⟩ := wave_bounds h h' x
      obtain ⟨hy,_,hy'⟩ := wave_bounds h h' y
      have ax := Int.fract_nonneg x
      have ay := Int.fract_nonneg y
      have bx := Int.fract_lt_one x
      simp only [Int.fract] at hx hy ax ay bx
      constructor <;> linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  rcases le_total x y with hxy|hxy
  · exact aux x y hxy
  · rw [dist_comm, dist_comm x]
    exact aux y x hxy
private lemma mp (e : Rotation n) :
    MeasurePreserving (fun x => WithLp.ofLp (e x)) volume volume :=
  (PiLp.volume_preserving_ofLp _).comp e.measurePreserving

private lemma compactRadius (e : Rotation n) (r : ℝ) :
    IsCompact {x | radius e x ≤ r} := by
  let f := (e.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))).toHomeomorph
  change IsCompact {x | ‖f x‖ ≤ r}
  simpa [Metric.closedBall, dist_zero_right] using
    (f.isCompact_preimage.mpr (isCompact_closedBall 0 r))

private lemma cubeFin (e : Rotation n) (δ : ℝ) :
    volume (cube e δ : Set (Domain n)) ≠ ⊤ :=
  ne_of_lt ((measure_mono (show (cube e δ : Set (Domain n)) ⊆
    {x | radius e x ≤ 1/2 - δ} from fun x hx => (show radius e x < 1/2 - δ from hx).le)).trans_lt
    (compactRadius e _).measure_lt_top)

private lemma cubeVol (e : Rotation n) {δ : ℝ} (hd : δ < 1/2) :
    volume.real (cube e δ : Set (Domain n)) = (1 - 2 * δ)^n := by
  have eq : (cube e δ : Set (Domain n)) =
      (fun x => WithLp.ofLp (e x)) ⁻¹' Metric.ball 0 (1/2 - δ) := by
    ext x
    simp [cube,radius,Metric.mem_ball]
  rw [measureReal_def, eq, (mp e).measure_preimage measurableSet_ball.nullMeasurableSet,
    Real.volume_pi_ball _ (by linarith)]
  rw [ENNReal.toReal_ofReal (pow_nonneg (by linarith) _), Fintype.card_fin]
  ring_nf

private lemma measurablePhase (θ : ℝ) : MeasurableSet (phase θ) :=
  measurableSet_Ioo.preimage measurable_id.fract

private lemma avg {θ : ℝ} (h : 0 < θ) (h' : θ < 1) (a b : ℝ) :
    Tendsto (fun k : ℝ => volume.real (Ioo a b ∩ {x | k*x ∈ phase θ}))
      atTop (𝓝 (θ * volume.real (Ioo a b))) := by
  let f := (phase θ).indicator (fun _ => (1 : ℝ))
  have hf := measurablePhase θ
  have mean : (∫ y in (0 : ℝ)..1, f y) = θ := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have eq : Ioo (0:ℝ) 1 ∩ phase θ = Ioo 0 θ := by
      ext x
      constructor
      · rintro ⟨hx,hy⟩
        change Int.fract x ∈ Ioo 0 θ at hy
        rwa [Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩] at hy
      · intro hx
        refine ⟨⟨hx.1,hx.2.trans h'⟩,?_⟩
        change Int.fract x ∈ Ioo 0 θ
        rwa [Int.fract_eq_self.mpr ⟨hx.1.le,hx.2.trans h'⟩]
    unfold f
    rw [setIntegral_indicator hf,eq,setIntegral_const,Real.volume_real_Ioo]
    simp [h.le]
  have H := periodicAverage f 1 (measurable_const.indicator hf).aestronglyMeasurable
    (Eventually.of_forall fun x => by by_cases hx : x ∈ phase θ <;> simp [f,hx])
    (fun x => by simp [f,indicator,phase,Int.fract_add_one])
    (Ioo a b) ordConnected_Ioo bddBelow_Ioo bddAbove_Ioo (fun _ => 1)
    (integrableOn_const (by rw [Real.volume_Ioo]; finiteness))
  rw [mean,setIntegral_const,smul_eq_mul,mul_one] at H
  refine (H.comp tendsto_inv_atTop_nhdsGT_zero).congr (fun k => ?_)
  simp only [Function.comp_apply, div_inv_eq_mul, mul_one]
  have eq : (fun x => f (x*k)) = {x | k*x ∈ phase θ}.indicator (fun _ => 1) := by
    ext x
    simp [f,indicator,mul_comm]
  rw [eq,setIntegral_indicator (show MeasurableSet {x : ℝ | k*x ∈ phase θ} from hf.preimage (measurable_const.mul measurable_id)),
    setIntegral_const,smul_eq_mul,mul_one]

variable [NeZero n]

private lemma slice (e : Rotation n) {δ : ℝ} (hd : δ < 1/2)
    (S : Set ℝ) (hs : MeasurableSet S) :
    let I := Ioo (-(1/2-δ)) (1/2-δ)
    volume.real ((cube e δ : Set (Domain n)) ∩ {x | e x 0 ∈ S}) =
      volume.real (I ∩ S) * ∏ _i ∈ Finset.univ.erase (0 : Fin n), volume.real I := by
  intro I
  let J := fun i : Fin n => if i = 0 then I ∩ S else I
  have hm : MeasurableSet (univ.pi J) :=
    MeasurableSet.pi countable_univ fun i _ => by
      unfold J I
      split <;> measurability
  have eq : (cube e δ : Set (Domain n)) ∩ {x | e x 0 ∈ S} =
      (fun x => WithLp.ofLp (e x)) ⁻¹' univ.pi J := by
    ext x
    change (‖WithLp.ofLp (e x)‖ < 1/2-δ ∧ e x 0 ∈ S) ↔ ∀ i ∈ univ, e x i ∈ J i
    rw [pi_norm_lt_iff (by linarith : 0 < 1/2-δ)]
    simp only [Real.norm_eq_abs,abs_lt,mem_univ,true_implies]
    constructor
    · rintro ⟨hx,h0⟩ i
      by_cases hi : i = 0
      · subst i
        simpa [J,I] using And.intro (hx 0) h0
      · simpa [J,hi,I] using hx i
    · intro hx
      have h0 : e x 0 ∈ I ∩ S := by simpa [J] using hx 0
      refine ⟨fun i => ?_, h0.2⟩
      by_cases hi : i = 0
      · subst i
        exact h0.1
      · simpa [J,hi,I] using hx i
  rw [eq,measureReal_def,(mp e).measure_preimage hm.nullMeasurableSet, volume_pi_pi,
    ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n))]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [J,(Finset.mem_erase.mp hi).1,measureReal_def]


private lemma fractions (e : Rotation n) (ν : Domain n) (he : ∀ x, e x 0 = ⟪ν,x⟫_ℝ)
    {θ δ : ℝ} (h : 0 < θ) (h' : θ < 1) (hd : δ < 1/2) :
    let V : Set (Domain n) := cube e δ
    let S := fun k : ℝ => V ∩ {x | k * ⟪ν,x⟫_ℝ ∈ phase θ}
    Tendsto (fun k => volume.real (S k)) atTop (𝓝 (θ * volume.real V)) ∧
    Tendsto (fun k => volume.real (V \ S k)) atTop (𝓝 ((1 - θ) * volume.real V)) := by
  intro V S
  let I := Ioo (-(1/2-δ)) (1/2-δ)
  let D := ∏ _i ∈ Finset.univ.erase (0 : Fin n), volume.real I
  have v : volume.real V = volume.real I * D := by
    simpa [V,I,D] using slice e hd univ MeasurableSet.univ
  have t : Tendsto (fun k => volume.real (S k)) atTop (𝓝 (θ * volume.real V)) := by
    rw [v,← mul_assoc]
    refine ((avg h h' _ _).mul_const D).congr fun k => ?_
    have aux := slice e hd {x | k*x ∈ phase θ}
      ((measurablePhase θ).preimage (measurable_const.mul measurable_id))
    simpa only [S,V,I,D,he,mem_ofPred_eq] using aux.symm
  refine ⟨t,?_⟩
  rw [sub_mul,one_mul]
  refine (t.const_sub (volume.real V)).congr fun k => ?_
  have ms : MeasurableSet (S k) :=
    (cube e δ).isOpen.measurableSet.inter ((measurablePhase θ).preimage
      (show Measurable (fun x => k * ⟪ν,x⟫_ℝ) by fun_prop))
  exact (measureReal_sdiff inter_subset_left ms (cubeFin e δ)).symm

private lemma good (e : Rotation n) (ν : Domain n) (he : ∀ x, e x 0 = ⟪ν,x⟫_ℝ)
    {k : ℝ} (hk : 0 < k) (r : ℝ) :
    ∀ᵐ x ∂volume, Int.fract (k * ⟪ν,x⟫_ℝ) ≠ r := by
  have ht : ∀ᵐ t : ℝ ∂volume, Int.fract (k*t) ≠ r := by
    have hh : ∀ᵐ t : ℝ ∂volume, ∀ z : ℤ, t ≠ (r + z) / k := by
      rw [ae_all_iff]
      intro z
      simp [ae_iff]
    filter_upwards [hh] with t ht
    intro eq
    apply ht ⌊k*t⌋
    rw [eq_div_iff hk.ne']
    unfold Int.fract at eq
    linarith
  simp_rw [← he]
  exact (mp e).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) 0).ae ht)


omit [NeZero n] in
private lemma cutoff_dist (e : Rotation n) {δ : ℝ} (hd : 0 < δ) (x y : Domain n) :
    |cutoff e δ x - cutoff e δ y| ≤ 2 / δ * dist x y := by
  have hr : |radius e x - radius e y| ≤ dist x y := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [dist_eq_norm, ← e.norm_map (x-y), map_sub]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      PiLp.norm_apply_le (e x - e y) i
  unfold cutoff
  rw [max_comm 0,max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [min_comm 1,min_comm 1]
  have hm (a b : ℝ) : |min a 1 - min b 1| ≤ |a-b| := by
    simp only [min_def, abs_le]
    split_ifs <;> constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
  refine (hm _ _).trans ?_
  rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2 / δ),
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

omit [NeZero n] in
private lemma test_lip (e : Rotation n) {θ δ k : ℝ} (h : 0 < θ) (h' : θ < 1)
    (hd : 0 < δ) (hk : 0 < k) (hs : 1 ≤ k * δ)
    (a : VariationalNotes.Sobolev.Vector m) {ν : Domain n} (hn : ‖ν‖ = 1) :
    LipschitzWith ⟨3 * ‖a‖, by positivity⟩
      (fun x => (cutoff e δ x * (k⁻¹ * wave θ (k * ⟪ν,x⟫_ℝ))) • a) := by
  let w := fun x => k⁻¹ * wave θ (k * ⟪ν,x⟫_ℝ)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hw : |w x - w y| ≤ dist x y := by
    have hl := (wave_lip h h').dist_le_mul (k * ⟪ν,x⟫_ℝ) (k * ⟪ν,y⟫_ℝ)
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,← mul_sub,← inner_sub_right,
      abs_mul,abs_of_pos hk] at hl
    unfold w
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hk),inv_mul_le_iff₀ hk]
    apply hl.trans
    apply mul_le_mul_of_nonneg_left _ hk.le
    simpa [hn,dist_eq_norm] using abs_real_inner_le_norm ν (x-y)
  have wy : |w y| ≤ k⁻¹ := by
    unfold w
    rw [abs_mul,abs_of_pos (inv_pos.mpr hk)]
    apply mul_le_of_le_one_right (by positivity)
    rw [abs_le]
    obtain ⟨hb,_,hc⟩ := wave_bounds h h' (k * ⟪ν,y⟫_ℝ)
    constructor <;> linarith [Int.fract_lt_one (k * ⟪ν,y⟫_ℝ)]
  have cx : |cutoff e δ x| ≤ 1 := by
    unfold cutoff
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have bd : 2 / δ * k⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hk,div_le_iff₀ hd]
    linarith
  change dist ((cutoff e δ x * w x) • a) ((cutoff e δ y * w y) • a) ≤
    3 * ‖a‖ * dist x y
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,mul_right_comm 3]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show cutoff e δ x * w x - cutoff e δ y * w y =
    cutoff e δ x * (w x - w y) + (cutoff e δ x - cutoff e δ y) * w y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul cx hw (abs_nonneg _) zero_le_one)
    (mul_le_mul (cutoff_dist e hd x y) wy (abs_nonneg _) (by positivity))).trans ?_
  linarith [mul_le_mul_of_nonneg_right bd (dist_nonneg (x := x) (y := y))]


private lemma local_wave {θ t : ℝ} (h0 : Int.fract t ≠ 0) (ht : Int.fract t ≠ θ) :
    ∃ c b : ℝ, (t ∈ phase θ → c = θ - 1) ∧ (t ∉ phase θ → c = θ) ∧
      ∀ᶠ s in 𝓝 t, wave θ s = c * s + b := by
  have hp := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm h0)
  have hh := Int.fract_lt_one t
  have hf : ∀ᶠ s in 𝓝 t, Int.fract s = s - (⌊t⌋ : ℝ) := by
    unfold Int.fract at hp hh
    filter_upwards [Ioo_mem_nhds (show (⌊t⌋ : ℝ) < t by linarith)
      (show t < (⌊t⌋ : ℝ)+1 by linarith)] with s hs
    unfold Int.fract
    rw [Int.floor_eq_iff.mpr ⟨hs.1.le,hs.2⟩]
  rcases lt_or_gt_of_ne ht with h|h
  · refine ⟨θ-1,-((θ-1) * ⌊t⌋),fun _ => rfl,fun hn => (hn ⟨hp,h⟩).elim,?_⟩
    unfold Int.fract at h
    filter_upwards [hf,gt_mem_nhds (show t < θ + ⌊t⌋ by linarith)] with s hs hs'
    unfold wave
    rw [hs,max_eq_left (by linarith)]
    ring
  · refine ⟨θ,-(θ * ((⌊t⌋ : ℝ) + 1)),fun hm => (not_lt_of_ge h.le hm.2).elim,fun _ => rfl,?_⟩
    unfold Int.fract at h
    filter_upwards [hf,lt_mem_nhds (show θ + ⌊t⌋ < t by linarith)] with s hs hs'
    unfold wave
    rw [hs,max_eq_right (by linarith)]
    ring

omit [NeZero n] in
private lemma inner_grad (e : Rotation n) {θ δ k : ℝ} (hd : 0 < δ) (hk : 0 < k)
    (a : VariationalNotes.Sobolev.Vector m) (ν x : Domain n) (hx : x ∈ cube e δ)
    (h0 : Int.fract (k * ⟪ν,x⟫_ℝ) ≠ 0) (ht : Int.fract (k * ⟪ν,x⟫_ℝ) ≠ θ) :
    let f := fun y => (cutoff e δ y * (k⁻¹ * wave θ (k * ⟪ν,y⟫_ℝ))) • a
    ∃ c : ℝ, (k * ⟪ν,x⟫_ℝ ∈ phase θ → c = θ - 1) ∧
      (k * ⟪ν,x⟫_ℝ ∉ phase θ → c = θ) ∧
      ∀ i j, fderiv ℝ f x (P102.U4.coordinateVector n j) i = c * (a i * ν j) := by
  intro f
  obtain ⟨c,b,ha,hb,hw⟩ := local_wave h0 ht
  refine ⟨c,ha,hb,?_⟩
  have hc : Continuous (fun y => k * ⟪ν,y⟫_ℝ) := by fun_prop
  have eq : f =ᶠ[𝓝 x] fun y => (c * innerSL ℝ ν y + k⁻¹ * b) • a := by
    filter_upwards [(cube e δ).isOpen.mem_nhds hx,hc.continuousAt.eventually hw] with y hy hy'
    change radius e y < 1/2 - δ at hy
    have h1 : 1 ≤ 2 / δ * (1/2 - δ/2 - radius e y) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hd]
      linarith
    change wave θ (k * ⟪ν,y⟫_ℝ) = _ at hy'
    unfold f cutoff
    rw [min_eq_left h1,max_eq_right zero_le_one,hy',one_mul]
    congr 1
    change k⁻¹ * (c * (k * ⟪ν,y⟫_ℝ) + b) = c * ⟪ν,y⟫_ℝ + k⁻¹ * b
    field_simp
  intro i j
  rw [eq.fderiv_eq, (((((innerSL ℝ ν).hasFDerivAt).const_mul c).add_const
    (k⁻¹ * b)).smul_const a).fderiv]
  simp [P102.U4.coordinateVector,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right]
  ring


omit [NeZero n] in
private lemma matrix_bound (G : Gradient m n) (T : Domain n →L[ℝ] VariationalNotes.Sobolev.Vector m)
    {L : ℝ} (ht : ‖T‖ ≤ L)
    (hg : ∀ i j, G (i,j) = T (P102.U4.coordinateVector n j) i) :
    ‖G‖ ≤ Real.sqrt (∑ _ : Fin m × Fin n, L^2) := by
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [hg]
  refine (PiLp.norm_apply_le _ _).trans ((T.le_opNorm _).trans ?_)
  simpa [P102.U4.coordinateVector,EuclideanSpace.basisFun_apply] using ht

private lemma orient {ν : Domain n} (hn : ‖ν‖ = 1) :
    ∃ e : Rotation n, ∀ x, e x 0 = ⟪ν,x⟫_ℝ := by
  let w : Domain n := EuclideanSpace.single 0 1
  let e : Rotation n := (ℝ ∙ (ν - w))ᗮ.reflection
  have hw : e ν = w := Submodule.reflection_sub (by simp [w,hn])
  refine ⟨e,fun x => ?_⟩
  rw [← e.inner_map_map ν x, hw]
  simp [w,EuclideanSpace.inner_single_left]


theorem construct : Spec := by
  intro n m _ _ p hp A B a ν hn hab θ h h' Z
  obtain ⟨e,he⟩ := orient hn
  have hu : volume.real (cube e 0 : Set (Domain n)) = 1 := by
    simpa using cubeVol e (δ := 0) (by norm_num)
  refine ⟨e,‖Z‖ + Real.sqrt (∑ _ : Fin m × Fin n, (3 * ‖a‖)^2),he,hu,?_⟩
  intro δ hd hd' U V S
  have hd2 : δ < 1/2 := by linarith
  have hv : volume.real V = (1 - 2 * δ)^n := cubeVol e hd2
  obtain ⟨ha,hb⟩ := fractions e ν he h h' hd2
  refine ⟨hv,?_,ha,hb,?_⟩
  · have sub : V ⊆ (U : Set (Domain n)) := by
      intro x hx
      change radius e x < 1/2 - δ at hx
      change radius e x < 1/2 - 0
      linarith
    rw [measureReal_sdiff sub (cube e δ).isOpen.measurableSet (cubeFin e 0),hv,hu]
    have hh := one_add_mul_le_pow (show -2 ≤ -(2*δ) by linarith) n
    rw [← sub_eq_add_neg] at hh
    linarith
  intro k hs
  have hk : 0 < k := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh hd.le]
  let f := fun x => (cutoff e δ x * (k⁻¹ * wave θ (k * ⟪ν,x⟫_ℝ))) • a
  let K := {x | radius e x ≤ 1/2 - δ/2}
  have hK : IsCompact K := compactRadius e _
  have sub : K ⊆ (U : Set (Domain n)) := by
    intro x hx
    change radius e x ≤ 1/2 - δ/2 at hx
    change radius e x < 1/2 - 0
    linarith
  have hz (x : Domain n) (hx : x ∉ K) : f x = 0 := by
    change ¬ radius e x ≤ 1/2 - δ/2 at hx
    have hc : cutoff e δ x = 0 := max_eq_left (min_le_of_right_le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))
    simp [f,hc]
  obtain ⟨u,huf⟩ := SobolevCutoff.compact_lipschitz U p hp f _
    (test_lip e h h' hd hk hs a hn).lipschitzOnWith K hK (fun x _ => hz x)
  refine ⟨u,Sobolev.mem_zero_of_compact_support U p u hK sub ?_,?_⟩
  · filter_upwards [huf] with x hx
    exact fun hnx => hx.2.2.1.trans (hz x hnx)
  filter_upwards [huf, ae_restrict_of_ae (good e ν he hk 0),
    ae_restrict_of_ae (good e ν he hk θ)] with x hx h0 ht
  obtain ⟨_,hT,hval,hg⟩ := hx
  refine ⟨hval,(norm_add_le _ _).trans (add_le_add le_rfl
    (matrix_bound _ _ hT hg)),?_⟩
  intro hx
  obtain ⟨c,hA,hB,hc⟩ := inner_grad e hd hk a ν x hx h0 ht
  have H (i : Fin m) (j : Fin n) :
      (Z + gradient U m p u x) (i,j) =
        θ * A (i,j) + (1-θ) * B (i,j) + c * (B (i,j) - A (i,j)) := by
    change θ * A (i,j) + (1-θ) * B (i,j) + gradient U m p u x (i,j) = _
    rw [hg i j,hc i j,hab i j]
  constructor
  · intro hm
    have hh := hA hm.2
    apply PiLp.ext
    rintro ⟨i,j⟩
    rw [H,hh]
    ring
  · intro hm
    have hh := hB (fun hh => hm ⟨hx,hh⟩)
    apply PiLp.ext
    rintro ⟨i,j⟩
    rw [H,hh]
    ring

end FourVolumeAnalysis.AN17.Laminate
