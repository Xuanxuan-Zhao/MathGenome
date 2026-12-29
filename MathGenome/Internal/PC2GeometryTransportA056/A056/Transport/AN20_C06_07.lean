import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMovementLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_05
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace A056.Transport
open private speedPos energyBound from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMovementLimit
open private youngExtended from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_05
noncomputable section
universe u
variable {Z : Type u} [MetricSpace Z] {F : Z → EReal} {x : Z}

private lemma sumLower {a b : ℝ≥0∞} {A B : ℕ → ℝ≥0∞}
    (ha : a ≤ liminf A atTop) (hb : b ≤ liminf B atTop) :
    a + b ≤ liminf (fun j => A j + B j) atTop := by
  have m : Monotone ((↑) : ℝ≥0∞ → EReal) :=
    fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  have e (u : ℕ → ℝ≥0∞) := m.map_liminf_of_continuousAt (F := atTop) u
    continuous_coe_ennreal_ereal.continuousAt
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
  rw [EReal.coe_ennreal_add, e]
  have l := add_le_add (m ha) (m hb)
  rw [e,e] at l
  simpa only [Function.comp_def, EReal.coe_ennreal_add, Pi.add_def] using
    l.trans EReal.le_liminf_add

private lemma weakLower {a : ℝ → ℝ} {A : ℕ → ℝ → ℝ}
    (hw : WeakControlLimit (volume.restrict (Ioi 0)) A a) (t : ℝ) :
    ENNReal.ofReal (∫ r in Ioo 0 t, a r ^ 2) ≤
      liminf (fun j => ENNReal.ofReal (∫ r in Ioo 0 t, A j r ^ 2)) atTop := by
  have h := hw.2.2.2.2 (Ioo 0 t) measurableSet_Ioo
  simp only [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (show Ioo 0 t ⊆ Ioi 0 from fun _ hr => hr.1)] at h
  by_contra! he
  have hn := ne_top_of_lt (he.trans_le le_top)
  have hl := lt_of_not_ge (mt (ENNReal.ofReal_le_iff_le_toReal hn).mpr he.not_ge)
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun j => ∫ r in Ioo 0 t, A j r ^ 2) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun j => integral_nonneg fun _ => sq_nonneg _)⟩
  obtain ⟨c,hc,hc'⟩ := exists_between (hl.trans_le h)
  have k := le_liminf_of_le (f := atTop)
    (u := fun j => ENNReal.ofReal (∫ r in Ioo 0 t, A j r ^ 2)) (a := ENNReal.ofReal c)
    (by isBoundedDefault) ((eventually_lt_of_lt_liminf hc' hb).mono fun j hj =>
      ENNReal.ofReal_le_ofReal hj.le)
  exact hc.not_ge ((ENNReal.ofReal_le_iff_le_toReal hn).mp k)

private lemma meshBudget (h : IsEnergy F) (hn : ∀ y, 0 ≤ F y)
    (hc : ∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) (hx : F x ≠ ⊤)
    {τ t : ℝ} {X : ℕ → Z} (ht : 0 < τ) (hX : MinimizingSteps F x τ X) :
    F (meshCurve X τ (t+τ)) +
      (↑((ENNReal.ofReal (∫ r in Ioo 0 t, meshSpeed X τ r ^ 2) +
        (∫⁻ r in Ioo 0 t, ENNReal.ofReal (meshSlope F X τ r) ^ 2)) / 2) : EReal) ≤ F x := by
  let k := ⌊(t+τ)/τ⌋₊
  have hk : t ≤ k * τ := by
    have l := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((t+τ)/τ))
    dsimp [k]
    linarith
  obtain ⟨hm,_,hd,_⟩ := (discreteDissipation h hn hc hx ht).2 X hX
  let a := meshSpeed X τ
  let b := meshSlope F X τ
  let D := fun r => a r ^ 2 + b r ^ 2
  have hi : IntegrableOn D (Ioc 0 (k*τ)) := (hd k).1
  have sub : Ioo 0 t ⊆ Ioc 0 (k*τ) := fun _ hr => ⟨hr.1,hr.2.le.trans hk⟩
  have ia : IntegrableOn (fun r => a r ^ 2) (Ioo 0 t) := by
    apply (hi.mono_set sub).mono' (hm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun r => by simp [D,a, Real.norm_eq_abs,sq_nonneg]
  have hb (r : ℝ) : 0 ≤ b r := by
    simp only [b,meshSlope,meshControl]
    split <;> positivity
  have d (r : ℝ) : 0 ≤ D r := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have bound : ENNReal.ofReal (∫ r in Ioo 0 t, a r ^ 2) +
      (∫⁻ r in Ioo 0 t, ENNReal.ofReal (b r) ^ 2) ≤
      ENNReal.ofReal (∫ r in Ioc 0 (k*τ), D r) := by
    rw [ofReal_integral_eq_lintegral_ofReal ia (ae_of_all _ fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ d),
      ← lintegral_add_left (hm.pow_const 2).ennreal_ofReal]
    refine le_trans ?_ (lintegral_mono_set (f := fun r => ENNReal.ofReal (D r)) sub)
    apply lintegral_mono
    intro r
    simp only [D, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow (hb r)]
    exact le_rfl
  refine le_trans (add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (ENNReal.div_le_div_right bound 2))) ?_
  have e : (F (X k)).toReal + (∫ r in Ioc 0 (k*τ), D r) / 2 = (F x).toReal := by
    rw [div_eq_inv_mul, ← one_div]
    exact (hd k).2
  have ee := congrArg ((↑) : ℝ → EReal) e
  rw [EReal.coe_add, EReal.coe_toReal (energyBound ht hx hX k).1 (h.2 _),
    EReal.coe_toReal hx (h.2 _)] at ee
  rw [← show ENNReal.ofReal 2 = 2 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    EReal.coe_ennreal_ofReal, max_eq_left (div_nonneg (integral_nonneg d) (by norm_num))]
  exact ee.le

private lemma budgetLimit (h : IsEnergy F) (hn : ∀ y, 0 ≤ F y)
    (hc : ∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) (hx : F x ≠ ⊤)
    {τ : ℕ → ℝ} {X : ℕ → ℕ → Z} {f : ℝ → Z} {a : ℝ → ℝ}
    (ht : ∀ j, 0 < τ j) (hz : Tendsto τ atTop (𝓝 0))
    (hX : ∀ j, MinimizingSteps F x (τ j) (X j))
    (hf : ContinuousOn f (Ici 0))
    (hu : ∀ T : ℝ, TendstoUniformlyOn (fun j => meshCurve (X j) (τ j)) f atTop (Icc 0 T))
    (hw : WeakControlLimit (volume.restrict (Ioi 0)) (fun j => meshSpeed (X j) (τ j)) a)
    (hg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), descendingSlope F (f t) ≤
      liminf (fun j => ENNReal.ofReal (meshSlope F (X j) (τ j) t)) atTop)
    (t : ℝ) (ht0 : 0 ≤ t) (ha : IsACControl 2 f 0 t a) :
    F (f t) + (dissipation (descendingSlope F) f 0 t : EReal) ≤ F x := by
  let A := fun j => ENNReal.ofReal (∫ r in Ioo 0 t, meshSpeed (X j) (τ j) r ^ 2)
  let B := fun j r => ENNReal.ofReal (meshSlope F (X j) (τ j) r) ^ 2
  let C := fun j => ∫⁻ r in Ioo 0 t, B j r
  let E := fun j => F (meshCurve (X j) (τ j) (t + τ j))
  have htend : Tendsto (fun j => t + τ j) atTop (𝓝 t) := by
    simpa using hz.const_add t
  have hy := (hu (t+1)).tendsto_comp ((hf t ht0).mono Icc_subset_Ici_self)
    (tendsto_nhdsWithin_iff.mpr ⟨htend, by
      filter_upwards [htend.eventually (gt_mem_nhds (by linarith : t < t+1))] with j hj
      exact ⟨add_nonneg ht0 (ht j).le, hj.le⟩⟩)
  have he : F (f t) ≤ liminf E atTop := by
    apply le_of_forall_lt_imp_le_of_dense
    intro b hb
    exact le_liminf_of_le (by isBoundedDefault)
      ((hy.eventually (h.1 _ b hb)).mono fun j hj => hj.le)
  have hm (j : ℕ) : Measurable (B j) :=
    ((discreteDissipation h hn hc hx (ht j)).2 _ (hX j)).2.1.ennreal_ofReal.pow_const 2
  have hs : (∫⁻ r in Ioo 0 t, descendingSlope F (f r) ^ 2) ≤ liminf C atTop := by
    refine le_trans ?_ (lintegral_liminf_le (μ := volume.restrict (Ioo 0 t)) hm)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show Ioo 0 t ⊆ Ioi 0 from fun _ hr => hr.1) hg] with r hr
    have m : Monotone (fun b : ℝ≥0∞ => b ^ 2) := fun _ _ l => pow_le_pow_left' l 2
    exact (m hr).trans_eq (m.map_liminf_of_continuousAt _ (ENNReal.continuous_pow 2).continuousAt)
  have hv : (∫⁻ r in Ioo 0 t, ENNReal.ofReal (a r ^ 2)) ≤ liminf A atTop := by
    have l := weakLower hw t
    rw [ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq ha.1.aestronglyMeasurable).mp ha.1) (ae_of_all _ fun _ => sq_nonneg _)] at l
    exact l
  let H := fun z : ℝ≥0∞ => ((z / 2 : ℝ≥0∞) : EReal)
  have mh : Monotone H := fun _ _ l =>
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ENNReal.div_le_div_right l _)
  have ch : Continuous H := continuous_coe_ennreal_ereal.comp
    (ENNReal.continuous_div_const 2 (by simp))
  have hd : (dissipation (descendingSlope F) f 0 t : EReal) ≤
      liminf (fun j => H (A j + C j)) atTop := by
    refine le_trans ?_ ((mh (sumLower hv hs)).trans_eq
      (mh.map_liminf_of_continuousAt _ ch.continuousAt))
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    dsimp [dissipation]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp), ← lintegral_add_left'
      (ha.1.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal]
    apply mul_le_mul_left
    apply lintegral_mono_ae
    filter_upwards [(metricSpeed_minimal (by norm_num) ha).2.2, ha.2.1] with r hr hr'
    rw [ENNReal.ofReal_pow hr']
    exact add_le_add (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hr) 2) le_rfl
  refine ((add_le_add he hd).trans EReal.le_liminf_add).trans ?_
  apply liminf_le_of_le (by isBoundedDefault)
  intro b hb
  obtain ⟨j,hj⟩ := hb.exists
  exact hj.trans (meshBudget h hn hc hx (ht j) (hX j))

private lemma splitDiss (g : Z → ℝ≥0∞) (f : ℝ → Z) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    dissipation g f 0 t = dissipation g f 0 s + dissipation g f s t := by
  let q := fun r => (intervalSpeed f 0 t r ^ 2 + g (f r) ^ 2) / 2
  have eq (a b : ℝ) (h : Ioo a b ⊆ Ioo 0 t) :
      dissipation g f a b = ∫⁻ r in Ioc a b, q r := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have e : HasMetricSpeed f (Icc a b) r = HasMetricSpeed f (Icc 0 t) r := by
      ext v
      simp only [HasMetricSpeed, interior_Icc, hr, h hr, true_and]
    classical
    have v : metricSpeed f (Icc a b) r = metricSpeed f (Icc 0 t) r :=
      congrArg (fun P : ℝ → Prop => if h : ∃ v, P v then h.choose else 0) e
    simp only [q,intervalSpeed,v]
  rw [eq 0 t Subset.rfl, eq 0 s (Ioo_subset_Ioo_right hst),
    eq s t (Ioo_subset_Ioo_left hs), ← Ioc_union_Ioc_eq_Ioc hs hst,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

private lemma maximalFromZero {f : ℝ → Z} {g : Z → ℝ≥0∞}
    (hu : StrongUpperGradient F g) (hf : f 0 = x)
    (hac : ∀ s t, 0 ≤ s → s ≤ t → AC2 f s t)
    (hb : ∀ t, 0 ≤ t → F (f t) ≠ ⊤ ∧ dissipation g f 0 t ≠ ∞ ∧
      (F (f t)).toReal + (dissipation g f 0 t).toReal ≤ (F x).toReal) :
    MaximalSlope F g f (Ici 0) := by
  have ac (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : AC f s t := by
    obtain ⟨a,ha,hp,hd⟩ := hac s t hs hst
    exact ⟨a,ha.mono_exponent (by norm_num),hp,hd⟩
  refine ⟨hu, fun s t hst h => ac s t (h (left_mem_Icc.mpr hst)) hst,
    fun t ht => (hb t ht).1, ?_⟩
  intro s t hst h
  have hs : 0 ≤ s := h (left_mem_Icc.mpr hst.le)
  obtain ⟨_,ht,hl⟩ := hb t (hs.trans hst.le)
  have he := splitDiss g f hs hst.le
  rw [he] at ht hl
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp ht
  rw [ENNReal.toReal_add h₁ h₂] at hl
  refine ⟨h₂,?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · rw [hf]
    linarith [ENNReal.toReal_nonneg (a := dissipation g f 0 0)]
  have l := hu.2.2 f 0 s hs (ac 0 s le_rfl hs.le) (fun r hr => (hb r hr.1).1)
  have u : ENNReal.ofReal |(F (f 0)).toReal - (F (f s)).toReal| ≤ dissipation g f 0 s :=
    l.trans (lintegral_mono fun _ => youngExtended _ _)
  rw [hf] at u
  linarith [(le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal h₁).mp u)]

private lemma decreasingMesh {τ : ℕ → ℝ} (ht : ∀ j, 0 < τ j)
    (hz : Tendsto τ atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ StrictAnti (τ ∘ ψ) := by
  have h (n : ℕ) : ∃ k, n < k ∧ τ k < τ n :=
    ((eventually_gt_atTop n).and (hz.eventually (gt_mem_nhds (ht n)))).exists
  choose next hn using h
  let ψ : ℕ → ℕ := fun j => Nat.rec 0 (fun _ k => next k) j
  exact ⟨ψ, strictMono_nat_of_lt_succ (fun j => (hn (ψ j)).1),
    strictAnti_nat_of_succ_lt (fun j => (hn (ψ j)).2)⟩

private lemma normalizeEnergy (h : IsEnergy F) (b : ℝ) (hb : ∀ y, (b : EReal) ≤ F y)
    (hc : ∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) :
    ∃ G : Z → EReal, IsEnergy G ∧ (∀ y, 0 ≤ G y) ∧
      (∀ c : ℝ, IsCompact {y | G y ≤ (c : EReal)}) ∧
      (∀ y, G y ≠ ⊤ ↔ F y ≠ ⊤) ∧
      (∀ y, F y ≠ ⊤ → (G y).toReal = (F y).toReal - b) ∧
      descendingSlope G = descendingSlope F ∧
      ∀ x τ X, MinimizingSteps G x τ X ↔ MinimizingSteps F x τ X := by
  let G := fun y => F y - (b : EReal)
  have nn (y) : 0 ≤ G y :=
    (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot b)) (.inl (EReal.coe_ne_top b))).mpr
      (by simpa using hb y)
  have eq (y) : G y = ⊤ ↔ F y = ⊤ := by
    dsimp [G]
    cases F y <;> simp [← EReal.coe_sub]
  have val (y) (hy : F y ≠ ⊤) : (G y).toReal = (F y).toReal - b := by
    simp only [G, EReal.toReal_sub hy (h.2 y) (EReal.coe_ne_top b) (EReal.coe_ne_bot b),
      EReal.toReal_coe]
  refine ⟨G, ⟨?_, fun y => ne_bot_of_gt (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) (nn y))⟩,
    nn, ?_, fun y => not_congr (eq y), val, ?_, ?_⟩
  · intro y a ha
    have e (z) : a < G z ↔ a + b < F z :=
      EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot b)) (.inl (EReal.coe_ne_top b))
    exact (h.1 y _ ((e y).mp ha)).mono fun z hz => (e z).mpr hz
  · intro c
    simp only [G, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot b))
      (.inl (EReal.coe_ne_top b)), ← EReal.coe_add]
    exact hc (c+b)
  · funext y
    by_cases hy : F y = ⊤
    · simp [descendingSlope,hy,eq]
    simp only [descendingSlope,eq,hy,↓reduceIte,val y hy]
    have e (z) : (if F z = ⊤ then (0 : ℝ≥0∞) else
        ENNReal.ofReal ((F y).toReal - b - (G z).toReal) / edist y z) =
        (if F z = ⊤ then (0 : ℝ≥0∞) else
        ENNReal.ofReal ((F y).toReal - (F z).toReal) / edist y z) := by
      split
      · rfl
      · rename_i hz
        rw [val z hz,sub_sub_sub_cancel_right]
    simp only [e]
  · intro x τ X
    have step (y z) : StepMin G y τ z ↔ StepMin F y τ z := by
      simp only [StepMin, ne_eq,eq,stepCost]
      refine and_congr_right fun hz => forall_congr' fun w => forall_congr' fun hw => ?_
      rw [val z hz,val w hw]
      constructor <;> intro l <;> linarith
    simp only [MinimizingSteps,step]

theorem minimizingMovement : Expected.minimizingMovement.{u} := by
  intro Z inst F x h hb hc hx hg hu
  obtain ⟨b,hb⟩ := hb
  obtain ⟨G,hG,hn,hK,he,hv,hs,hm⟩ := normalizeEnergy h b hb hc
  have h0 := (he x).mpr hx
  constructor
  · intro τ ht
    obtain ⟨X,hX⟩ := (discreteDissipation hG hn hK h0 ht).1
    exact ⟨X,(hm x τ X).mp hX⟩
  intro τ X ht hz hX
  obtain ⟨ψ,hψ,hdec⟩ := decreasingMesh ht hz
  have hgs : LowerSemicontinuous (descendingSlope G) := hs.symm ▸ hg
  have hY (j) := (hm x (τ j) (X j)).mpr (hX j)
  obtain ⟨φ,hf,a,hφ,hstart,hcont,hunif,_,hw,hac,hsl⟩ :=
    movementLimit (τ := τ ∘ ψ) (X := X ∘ ψ) hG hn hK h0 hgs
      (fun j => ht (ψ j)) (hz.comp hψ.tendsto_atTop) (fun j => hY (ψ j))
  let ρ := ψ ∘ φ
  have hρ : StrictMono ρ := hψ.comp hφ
  have hlim := hz.comp hρ.tendsto_atTop
  refine ⟨ρ,hf,a,hρ,hdec.comp_strictMono hφ,hlim,hstart,hcont,hunif,hw.1,
    fun s t l r => ⟨(hac s t l r).1,(hac s t l r).2.1⟩,?_⟩
  apply maximalFromZero hu hstart (fun s t l r => (hac s t l r).2.1)
  intro t ht0
  have bd := budgetLimit (τ := τ ∘ ρ) (X := X ∘ ρ) (f := hf) hG hn hK h0
    (fun j => ht (ρ j)) hlim (fun j => hY (ρ j)) hcont hunif hw hsl t ht0
    (hac 0 t le_rfl ht0).1
  rw [hs] at bd
  let d := dissipation (descendingSlope F) hf 0 t
  have lt : G (hf t) + (d : EReal) < ⊤ := bd.trans_lt (lt_top_iff_ne_top.mpr h0)
  have fin : G (hf t) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (le_add_of_nonneg_right (by positivity : (0 : EReal) ≤ d)) lt)
  have df : d ≠ ∞ := by
    intro e
    rw [e,EReal.coe_ennreal_top,EReal.add_top_of_ne_bot (hG.2 _)] at lt
    exact lt_irrefl _ lt
  have ft := (he _).mp fin
  refine ⟨ft,df,?_⟩
  change G (hf t) + (d : EReal) ≤ G x at bd
  rw [← EReal.coe_toReal fin (hG.2 _), ← EReal.coe_ennreal_toReal df,
    ← EReal.coe_add, ← EReal.coe_toReal h0 (hG.2 _), EReal.coe_le_coe_iff,
    hv _ ft, hv x hx] at bd
  change (F (hf t)).toReal + d.toReal ≤ _
  linarith

end
end A056.Transport
