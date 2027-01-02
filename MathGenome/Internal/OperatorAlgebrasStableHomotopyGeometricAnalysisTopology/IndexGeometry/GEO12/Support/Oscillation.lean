import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SmallNorm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.IntermediateValues
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Oscillation

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace
namespace IndexGeometry.GEO12.Oscillation
open WeakCylinders SmallNorm IntermediateValues TruncationEnergy
variable {n : ℕ}

private def step (j : ℕ) (v : Scalar n) : Scalar n :=
  fun z => max (1 + 2^j * (v z - 1)) 0

private lemma step_sub {l L D : ℝ} {A : Diffusion n} {B : Field n} {v : Scalar n}
    (h : Subsolution (domain n) l L D A B v) (j : ℕ) :
    Subsolution (domain n) l L D A B (step j v) := by
  have hs := positivePart (by norm_num : (0:ℝ) < 3/2)
    (scale_value h (by positivity : (0:ℝ) ≤ 2^j)) (2^j - 1)
  convert hs using 1
  ext z
  simp only [step,truncate]
  congr 1
  ring

private lemma separation {i j : ℕ} (h : i < j) {v : Scalar n} {z : Point n}
    (hi : step i v z < 1/2) (hj : 0 < step j v z) : False := by
  have ha := (max_lt_iff.mp hi).1
  have hb := (lt_max_iff.mp hj).resolve_right (lt_irrefl _)
  have hc : v z - 1 ≤ 0 := by
    by_contra! hp
    linarith [mul_pos (by positivity : (0:ℝ) < 2^i) hp]
  have hd := mul_le_mul_of_nonpos_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+1 ≤ j from h)) hc
  rw [pow_succ] at hd
  linarith

private lemma packing (δ : ℝ) (hd : 0 < δ) (n : ℕ) :
    ∃ J : ℕ, ∀ v : Scalar n, AEStronglyMeasurable v (measureOn (domain n)) →
      ∃ i < J, measureOn (domain n) {z | 0 < step i v z ∧ step i v z < 1/2} <
        ENNReal.ofReal δ := by
  obtain ⟨J,hJ⟩ := exists_nat_gt ((volume (domain n)).toReal / δ)
  refine ⟨J,fun v hv => ?_⟩
  by_contra! h
  let S (i : Fin J) := step i.val v ⁻¹' Ioo 0 (1/2)
  let m := measureOn (domain n)
  have hm (i : Fin J) : NullMeasurableSet (S i) m := by
    have ht : AEStronglyMeasurable (step i.val v) m := by
      unfold step
      exact (aestronglyMeasurable_const.add
        ((hv.sub aestronglyMeasurable_const).const_mul _)).sup aestronglyMeasurable_const
    exact ht.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioo
  have hp : Pairwise (fun i j => AEDisjoint m (S i) (S j)) := by
    intro i j hij
    apply Disjoint.aedisjoint
    refine disjoint_left.mpr fun z hz hz' => ?_
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact separation (Fin.mk_lt_mk.mp hlt) hz.2 hz'.1
    · exact separation (Fin.mk_lt_mk.mp hlt) hz'.2 hz.1
  have hu : m (⋃ i, S i) ≤ volume (domain n) := by
    apply le_trans (measure_mono (subset_univ _))
    change volume.restrict (domain n) univ ≤ _
    simp
  rw [measure_iUnion₀ hp hm,tsum_fintype] at hu
  have hh := (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show ENNReal.ofReal δ ≤ m (S i) from h i.val i.isLt)).trans hu
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have ht := ENNReal.toReal_mono finite_domain hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hd.le] at ht
  exact (not_lt_of_ge ht) ((div_lt_iff₀ hd).mp hJ)

private lemma step_bounds {v : Scalar n} (i : ℕ) {z : Point n} (h : v z ≤ 1) :
    step i v z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))) zero_le_one⟩

private lemma measurable_sub {U : Set (Point n)} {l L D : ℝ} {A : Diffusion n}
    {B : Field n} {v : Scalar n} (h : Subsolution U l L D A B v) :
    AEStronglyMeasurable v (measureOn U) := by
  obtain ⟨_,g,hg,_⟩ := h
  exact hg.1

theorem improvement : Specs.IndexGeometry.GEO12.Oscillation.improvement := by
  intro n l L D hl hL hD
  obtain ⟨η,hη,small⟩ := smallNorm n l L D hl hL hD
  have he : 0 < volume (early n) := (isOpen_Ioo.prod Metric.isOpen_ball).measure_pos _
    ⟨(-3/2,0),by norm_num [mem_Ioo,Metric.mem_ball]⟩
  have hf := (measure_mono (μ := volume) (early_sub (n := n))).trans_lt (lt_top_iff_ne_top.mpr finite_domain)
  have ha := half_pos (ENNReal.toReal_pos he.ne' hf.ne)
  obtain ⟨δ,hd,inter⟩ := intermediateValues n l L D _ η ha hη
  obtain ⟨J,pack⟩ := packing δ hd n
  have hj : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
  refine ⟨1/(2 * 2^J),⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩,?_⟩
  intro A B v hv hb hz
  obtain ⟨i,hi,hsmall⟩ := pack v (measurable_sub hv)
  have hs := step_sub hv i
  have hh := inter A B _ hs (hb.mono fun z h => step_bounds i h)
    (hz.trans (measure_mono (by
      intro z h
      change v z ≤ 0 at h
      change max _ _ = _
      apply max_eq_right
      have hp : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2^i) h])))
  have hhigh := lt_of_not_ge (fun h => (hsmall.not_ge (hh h)))
  have hm : mass 1 0 (step (i+1) v) ≤ ENNReal.ofReal η := by
    refine le_trans ?_ hhigh.le
    have hmeas := measurable_sub (restrict_subsolution hs late_sub)
    change _ ≤ measureOn (late n) (step i v ⁻¹' Ici (1/2))
    rw [← lintegral_indicator_one₀ (hmeas.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_Ici (a := (1/2:ℝ))))]
    apply lintegral_mono_ae
    filter_upwards [hb.filter_mono (ae_mono (show measureOn (late n) ≤ measureOn (domain n)
      from Measure.restrict_mono late_sub le_rfl))] with z h
    obtain ⟨h1,h2⟩ := step_bounds (i+1) h
    by_cases hx : 1/2 ≤ step i v z
    · rw [indicator_of_mem (show z ∈ step i v ⁻¹' Ici (1/2) from hx)]
      exact ENNReal.ofReal_le_one.mpr (by nlinarith)
    · have hy := le_antisymm (le_of_not_gt (separation (Nat.lt_succ_self i) (lt_of_not_ge hx))) h1
      simp [hy]
  have ht := small (restrict_subsolution (step_sub hv (i+1)) late_sub)
    (Eventually.of_forall fun z => le_max_right _ _) hm
  filter_upwards [ht] with z h
  have hx := (max_le_iff.mp h).1
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+1 ≤ J from hi)
  have hn : 0 ≤ 1 - v z := by
    by_contra! hh'
    linarith [mul_pos (by positivity : (0:ℝ) < 2^(i+1)) (show 0 < v z - 1 by linarith)]
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hp hn]

private lemma shift_map (c : Point n) (U : Set (Point n)) :
    (measureOn ((Homeomorph.addLeft c) ⁻¹' U)).map (Homeomorph.addLeft c) = measureOn U := by
  unfold measureOn
  rw [← (Homeomorph.addLeft c).measurableEmbedding.restrict_map]
  exact congrArg (fun m : Measure (Point n) => m.restrict U)
    ((measurePreserving_add_left volume c.1).prod (measurePreserving_add_left volume c.2)).map_eq

private lemma shift_Q (c : Point n) (r : ℝ) :
    Homeomorph.addLeft c ⁻¹' Q r c = Q r 0 := by
  ext z
  change ((c.1-r^2 < c.1+z.1 ∧ c.1+z.1 < c.1) ∧ dist (c.2+z.2) c.2 < r) ↔ _
  simp [Q,Metric.mem_ball,sub_eq_add_neg,dist_eq_norm]

private lemma shift_sub {U : Set (Point n)} {l L D : ℝ} {A : Diffusion n}
    {B : Field n} {u : Scalar n} (c : Point n) (h : Subsolution U l L D A B u) :
    let T := Homeomorph.addLeft c
    Subsolution (T ⁻¹' U) l L D (A ∘ T) (B ∘ T) (u ∘ T) := by
  intro T
  have hm {E : Type} [TopologicalSpace E] {f : Point n → E}
      (hf : AEStronglyMeasurable f (measureOn U)) :
      AEStronglyMeasurable (f ∘ T) (measureOn (T ⁻¹' U)) :=
    T.measurableEmbedding.aestronglyMeasurable_map_iff.mp (by rw [shift_map]; exact hf)
  have ht {φ : Scalar n} (hp : Test (T ⁻¹' U) φ) : Test U (φ ∘ T.symm) := by
    refine ⟨hp.1.comp (show ContDiff ℝ ∞ (fun z => -c + z) by fun_prop),
      hp.2.1.comp_homeomorph T.symm,?_⟩
    intro z hz
    have hx := (Set.ext_iff.mp (tsupport_comp_eq_preimage φ T.symm) z).mp hz
    have hy : T (T.symm z) ∈ U := hp.2.2 hx
    simpa using hy
  have hi (f : Scalar n) : (∫ z, f (T z) ∂measureOn (T ⁻¹' U)) =
      ∫ z, f z ∂measureOn U := by rw [← T.measurableEmbedding.integral_map f,shift_map]
  have hd (φ : Scalar n) (z : Point n) :
      fderiv ℝ (φ ∘ T.symm) (T z) = fderiv ℝ φ z := by
    change fderiv ℝ (fun x => φ (-c + x)) (c+z) = _
    rw [fderiv_comp_add_left,neg_add_cancel_left]
  obtain ⟨⟨hl,hL,hD,hA,hB,hAB⟩,g,⟨hu,hg,hK,hw⟩,hs⟩ := h
  refine ⟨⟨hl,hL,hD,hm hA,hm hB,?_⟩,g ∘ T,⟨hm hu,hm hg,?_,?_⟩,?_⟩
  · exact (T.measurableEmbedding.ae_map_iff (p := fun z => ‖B z‖ ≤ D ∧
      (∀ v u, ⟪A z v,u⟫_ℝ = ⟪v,A z u⟫_ℝ) ∧
      ∀ v, l * ‖v‖^2 ≤ ⟪A z v,v⟫_ℝ ∧ ⟪A z v,v⟫_ℝ ≤ L * ‖v‖^2)).mp
      (by rw [shift_map]; exact hAB)
  · intro K hk hc
    have hx := hK (T '' K) (image_subset_iff.mpr hk) (hc.image T.continuous)
    have he : (measureOn K).map T = measureOn (T '' K) := by
      have e := shift_map c (T '' K)
      change (measureOn (T ⁻¹' (T '' K))).map T = _ at e
      rwa [preimage_image_eq _ T.injective] at e
    unfold energyNorm at *
    rw [← he,T.measurableEmbedding.eLpNorm_map_measure,
      T.measurableEmbedding.eLpNorm_map_measure] at hx
    exact hx
  · intro φ hp v
    have hx := hw _ (ht hp) v
    rw [← hi,← hi (fun z => u z * fderiv ℝ (φ ∘ T.symm) z (0,v))] at hx
    simp only [hd, Function.comp_apply,T.symm_apply_apply] at hx
    exact hx
  · intro φ hp hn
    have hx := hs _ (ht hp) (fun z => hn _)
    unfold WeakCylinders.residual at hx
    rw [← hi] at hx
    simp only [hd,Function.comp_apply,T.symm_apply_apply] at hx
    exact hx

private lemma transport {R d D : ℝ} (hR : 0 < R) (hd : R*d ≤ D) (hd' : 0 ≤ d)
    (c : Point n) :
    ∃ T : Point n → Point n,
      (∀ (r : ℝ) (p : Point n → Prop),
        (∀ᵐ z ∂measureOn (Q r 0), p (T z)) ↔ ∀ᵐ z ∂measureOn (Q (R/2*r) c), p z) ∧
      ∀ {l L : ℝ} {A : Diffusion n} {B : Field n} {u : Scalar n},
        Subsolution (Q R c) l L d A B u →
        ∃ A' B', Subsolution (Q 2 0) l L D A' B' (u ∘ T) := by
  have hp := half_pos hR
  let S := Homeomorph.addLeft c
  refine ⟨S ∘ dilation n hp,?_,?_⟩
  · intro r p
    have he := dil_preimage hp (0 : Point n) r
    rw [map_zero] at he
    have hs := dil_ae hp (Q (R/2*r) (0 : Point n)) (p ∘ S)
    rw [he] at hs
    refine hs.trans ?_
    rw [← shift_Q c (R/2*r), Function.comp_def, ← S.measurableEmbedding.ae_map_iff,shift_map]
  · intro l L A B u hu
    have hx := shift_sub c hu
    dsimp only at hx
    rw [shift_Q] at hx
    have hy := dil_sub hp (show R/2*d ≤ D by nlinarith) hx
    have he := dil_preimage hp (0 : Point n) 2
    rw [map_zero,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    rw [he] at hy
    exact ⟨_,_,hy⟩

private lemma either_half {u v : Scalar n}
    (h : ∀ᵐ z ∂measureOn (early n), u z + v z ≤ 0) :
    let a := ENNReal.ofReal ((volume (early n)).toReal/2)
    a ≤ measureOn (early n) {z | u z ≤ 0} ∨ a ≤ measureOn (early n) {z | v z ≤ 0} := by
  intro a
  by_contra! hh
  have ht : (univ : Set (Point n)) ≤ᵐ[measureOn (early n)]
      {z | u z ≤ 0} ∪ {z | v z ≤ 0} := by
    filter_upwards [h] with z hz _
    exact or_iff_not_imp_left.mpr fun hn => by
      change ¬ u z ≤ 0 at hn
      change v z ≤ 0
      linarith
  have hx := (measure_mono_ae ht).trans (measure_union_le _ _)
  have hy := hx.trans_lt (ENNReal.add_lt_add hh.1 hh.2)
  change volume.restrict (early n) univ < ENNReal.ofReal _ + ENNReal.ofReal _ at hy
  rw [Measure.restrict_apply_univ,← ENNReal.ofReal_add (by positivity) (by positivity),
    add_halves] at hy
  exact hy.not_ge ENNReal.ofReal_toReal_le

private lemma dichotomy (n : ℕ) (l L D : ℝ) (hl : 0 < l) (hL : l ≤ L) (hD : 0 ≤ D) :
    ∃ μ ∈ Ioo (0:ℝ) 1, ∀ {R d : ℝ} {c : Point n} {A : Diffusion n} {B : Field n}
      {u v : Scalar n}, 0 < R → R*d ≤ D →
      Subsolution (Q R c) l L d A B u → Subsolution (Q R c) l L d A B v →
      (∀ᵐ z ∂measureOn (Q R c), u z ≤ 1 ∧ v z ≤ 1 ∧ u z + v z ≤ 0) →
      (∀ᵐ z ∂measureOn (Q (R/4) c), u z ≤ 1-μ) ∨
      (∀ᵐ z ∂measureOn (Q (R/4) c), v z ≤ 1-μ) := by
  obtain ⟨μ,hμ,h⟩ := improvement n l L D hl hL hD
  refine ⟨μ,hμ,?_⟩
  intro R d c A B u v hR hd hu hv hb
  obtain ⟨T,ht,hs⟩ := transport hR hd hu.1.2.2.1 c
  obtain ⟨_,_,hu'⟩ := hs hu
  obtain ⟨_,_,hv'⟩ := hs hv
  have ht2 := ht 2
  have ht4 := ht (1/2)
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht2
  rw [show R/2*(1/2) = R/4 by ring] at ht4
  have hsub := nested (0 : Point n) (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num : (3:ℝ)/2 ≤ 2)
  have hx := ((ht2 _).mpr hb).filter_mono (ae_mono (show measureOn (domain n) ≤
    measureOn (Q 2 0) from Measure.restrict_mono hsub le_rfl))
  have he := hx.filter_mono (ae_mono (show measureOn (early n) ≤ measureOn (domain n)
    from Measure.restrict_mono early_sub le_rfl))
  rcases either_half (u := u ∘ T) (v := v ∘ T) (he.mono fun _ x => x.2.2) with a|a
  · exact Or.inl ((ht4 _).mp (h (restrict_subsolution hu' hsub) (hx.mono fun _ x => x.1) a))
  · exact Or.inr ((ht4 _).mp (h (restrict_subsolution hv' hsub) (hx.mono fun _ x => x.2.1) a))

private lemma extremes {m : Measure (Point n)} {w : Scalar n} (hw : MemLp w ∞ m) :
    ∀ᵐ z ∂m, essInf w m ≤ w z ∧ w z ≤ essSup w m := by
  have hf : eLpNorm w ∞ m < ⊤ := hw
  rw [eLpNorm_exponent_top hw.aestronglyMeasurable] at hf
  have hb : ∀ᵐ z ∂m, |w z| ≤ (eLpNormEssSup w m).toReal := by
    filter_upwards [enorm_ae_le_eLpNormEssSup w m] with z hz
    simpa using ENNReal.toReal_mono hf.ne hz
  exact (ae_essInf_le (f := w) (μ := m) ⟨-(eLpNormEssSup w m).toReal,hb.mono fun _ x => (abs_le.mp x).1⟩).and
    (ae_le_essSup (f := w) (μ := m) ⟨(eLpNormEssSup w m).toReal,hb.mono fun _ x => (abs_le.mp x).2⟩)

private lemma osc_le {c : Point n} {r a b : ℝ} {w : Scalar n} (hr : 0 < r)
    (h : ∀ᵐ z ∂measureOn (Q r c), a ≤ w z ∧ w z ≤ b) :
    oscillation (Q r c) w ≤ b-a := by
  have hp : 0 < volume (Q r c) := (isOpen_Ioo.prod Metric.isOpen_ball).measure_pos _
    ⟨(c.1-r^2/2,c.2),⟨by dsimp; nlinarith,by dsimp; nlinarith⟩,Metric.mem_ball_self hr⟩
  have : (ae (measureOn (Q r c))).NeBot := ae_neBot.mpr (by
    intro he
    have hh : measureOn (Q r c) univ = 0 := by rw [he]; simp
    change volume.restrict (Q r c) univ = 0 at hh
    rw [Measure.restrict_apply_univ] at hh
    exact hp.ne' hh)
  have ha : ∀ᵐ z ∂measureOn (Q r c), a ≤ w z := h.mono fun _ x => x.1
  have hb : ∀ᵐ z ∂measureOn (Q r c), w z ≤ b := h.mono fun _ x => x.2
  exact sub_le_sub (essSup_le_of_ae_le b hb (isCoboundedUnder_le_of_eventually_le _ ha))
    (le_essInf_of_ae_le a ha (isCoboundedUnder_ge_of_eventually_le _ hb))

/-- Subtract the forcing barrier in the original coordinates. Its total cost
is at most R²F even when the oscillation is smaller than that cost. -/
theorem contraction : Specs.IndexGeometry.GEO12.Oscillation.contraction := by
  intro n l L D hl hL hD
  obtain ⟨μ,hμ,choice⟩ := dichotomy n l L D hl hL hD
  refine ⟨μ,hμ,1,zero_lt_one,?_⟩
  intro R c d F A B f w hR hd hw
  let a := essInf w (measureOn (Q R c))
  let b := essSup w (measureOn (Q R c))
  let m := (b+a)/2
  let t := (b-a)/2
  have hF := hw.2.1.1
  have hr : 0 < R/4 := by positivity
  have hb : ∀ᵐ z ∂measureOn (Q R c), a ≤ w z ∧ w z ≤ b := extremes hw.2.2.1
  have hs : measureOn (Q (R/4) c) ≤ measureOn (Q R c) :=
    Measure.restrict_mono (nested c hr.le (by linarith)) le_rfl
  have hb' := hb.filter_mono (ae_mono hs)
  change _ ≤ (1-μ/4)*(b-a) + 1*R^2*F
  by_cases ht : 0 < t
  · let u := affineTime 1 (-m + F*(c.1-R^2)) F w
    let v := affineTime (-1) (m + F*(c.1-R^2)) F w
    have hu : Subsolution (Q R c) l L d A B u := affine_subsolution hw _ _ _ (by simp)
    have hv : Subsolution (Q R c) l L d A B v := affine_subsolution hw _ _ _ (by simp)
    have ht' : 0 ≤ t⁻¹ := by positivity
    have hmem : ∀ᵐ z ∂measureOn (Q R c), z ∈ Q R c :=
      ae_restrict_mem (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)
    have hpair : ∀ᵐ z ∂measureOn (Q R c), t⁻¹*u z ≤ 1 ∧ t⁻¹*v z ≤ 1 ∧
        t⁻¹*u z + t⁻¹*v z ≤ 0 := by
      filter_upwards [hb,hmem] with z hz hq
      have htime := mul_le_mul_of_nonneg_left hq.1.1.le hF
      rw [← mul_add,inv_mul_le_iff₀ ht,inv_mul_le_iff₀ ht,inv_mul_le_iff₀ ht]
      dsimp [u,v,affineTime,t,m]
      constructor
      · linarith [hz.2]
      constructor
      · linarith [hz.1]
      · linarith
    have hcost : ∀ᵐ z ∂measureOn (Q (R/4) c), F*z.1 ≤ F*c.1 :=
      (hmem.filter_mono (ae_mono hs)).mono fun z hz => mul_le_mul_of_nonneg_left hz.1.2.le hF
    have hg : 0 < μ*(b-a) := mul_pos hμ.1 (by unfold t at ht; linarith)
    rcases choice hR hd (scale_value hu ht') (scale_value hv ht') hpair with h|h
    · refine (osc_le (a := a) (b := b-μ*t+R^2*F) hr ?_).trans ?_
      · filter_upwards [hb',hcost,h] with z hz hc hx
        have hy := (inv_mul_le_iff₀ ht).mp hx
        dsimp [u,affineTime,m,t] at hy
        refine ⟨hz.1,?_⟩
        unfold t
        linarith
      · unfold t
        linarith
    · refine (osc_le (a := a+μ*t-R^2*F) (b := b) hr ?_).trans ?_
      · filter_upwards [hb',hcost,h] with z hz hc hx
        have hy := (inv_mul_le_iff₀ ht).mp hx
        dsimp [v,affineTime,m,t] at hy
        refine ⟨?_,hz.2⟩
        unfold t
        linarith
      · unfold t
        linarith
  · refine (osc_le hr hb').trans ?_
    have hg := mul_nonpos_of_nonneg_of_nonpos hμ.1.le (show b-a ≤ 0 by unfold t at ht; linarith)
    linarith [mul_nonneg (sq_nonneg R) hF]

end IndexGeometry.GEO12.Oscillation
