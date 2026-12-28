import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CubePoincare
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.FourierSobolev.P102.U4.ACL
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Set Filter P102.U4
open scoped ENNReal
namespace FourVolumeAnalysis.AN17.CubePoincare
open ExpandedFA.Sobolev.Lines hiding coordinateEquiv
open scoped Classical

variable {n m : ℕ} (a : Domain n) (r : ℝ) (j : Fin n)

private abbrev I := Ioo (a j) (a j + r)
private abbrev B := {z : ACL.Transverse j | ∀ k, z k ∈ I a r k.val}
private abbrev V := domainMeasure (cube a r)
private abbrev unitMass {X : Type} [MeasurableSpace X] (μ : Measure X) :=
  (μ univ)⁻¹ • μ
private abbrev U := unitMass (V a r)
private abbrev T := volume.restrict (I a r j)
private abbrev Z := volume.restrict (B a r j)
private abbrev L (q : ACL.Transverse j × ℝ) := ACL.line j q.1 q.2
private abbrev splitX (x : Domain n) : ACL.Transverse j × ℝ :=
  (fun k => x k.val, x j)

private lemma line_mem (z : ACL.Transverse j) (t : ℝ) :
    ACL.line j z t ∈ cube a r ↔ z ∈ B a r j ∧ t ∈ I a r j := by
  change (∀ k, coordinateLine j z t k ∈ I a r k) ↔ _
  constructor
  · intro h
    exact ⟨fun k => by simpa [coordinateLine, k.property] using h k.val,
      by simpa [coordinateLine] using h j⟩
  · rintro ⟨hz,ht⟩ k
    by_cases e : k = j
    · subst k; simpa [coordinateLine]
    · simpa [coordinateLine, e] using hz ⟨k,e⟩

private lemma line_mp :
    MeasurePreserving (L j) ((Z a r j).prod (T a r j)) (V a r) := by
  have h : MeasurePreserving (L j) volume volume := by
    have h := (PiLp.volume_preserving_toLp (Fin n)).comp
      (((coordinateEquiv_measurePreserving j).symm
        (ExpandedFA.Sobolev.Lines.coordinateEquiv j)).comp Measure.measurePreserving_swap)
    simpa [Function.comp_def, Prod.swap, show L j = fun q => WithLp.toLp 2 (coordinateLine j q.1 q.2) from rfl] using! h
  have hh := h.restrict_preimage (cube a r).isOpen.measurableSet
  rw [show L j ⁻¹' (cube a r : Set (Domain n)) = B a r j ×ˢ I a r j from
    Set.ext fun x => line_mem a r j x.1 x.2] at hh
  unfold Z T
  rw [Measure.prod_restrict]
  exact hh

private lemma massT : T a r j univ = ENNReal.ofReal r := by
  simp [T,I,Real.volume_Ioo]

private lemma massZ : Z a r j univ = ENNReal.ofReal r ^ Fintype.card {k // k ≠ j} := by
  rw [Z, Measure.restrict_apply_univ]
  rw [show B a r j = univ.pi (fun k => I a r k.val) by ext; simp [B, Set.mem_pi]]
  rw [volume_pi, Measure.pi_pi]
  simp [I, Real.volume_Ioo]

private lemma massV : V a r univ = ENNReal.ofReal r ^ n := by
  rw [V, domainMeasure, Measure.restrict_apply_univ,
    ← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (cube a r).isOpen.measurableSet.nullMeasurableSet]
  rw [show (WithLp.toLp 2) ⁻¹' (cube a r : Set (Domain n)) = univ.pi (I a r) by
    ext x; change (∀ k, x k ∈ I a r k) ↔ _; simp [Set.mem_pi]]
  rw [volume_pi, Measure.pi_pi]
  simp [I,Real.volume_Ioo]

private lemma prob {X : Type} [MeasurableSpace X] (μ : Measure X)
    (h : μ univ ≠ 0) (h' : μ univ ≠ ∞) : IsProbabilityMeasure (unitMass μ) :=
  ⟨by rw [unitMass, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h h']⟩

private lemma line_prob :
    MeasurePreserving (L j) ((unitMass (Z a r j)).prod (unitMass (T a r j))) (U a r) := by
  have h := line_mp a r j
  have he := h.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ, ← univ_prod_univ, Measure.prod_prod] at he
  unfold U unitMass
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← he, ENNReal.mul_inv]
  exact h.smul_measure _

  · right; rw [massT]; finiteness
  · left; rw [massZ]; finiteness

private lemma split_prob :
    MeasurePreserving (splitX j) (U a r) ((unitMass (Z a r j)).prod (unitMass (T a r j))) := by
  have h := line_prob a r j
  refine ⟨by unfold splitX; fun_prop, ?_⟩
  rw [← h.map_eq, Measure.map_map (by unfold splitX; fun_prop) h.measurable,
    show splitX j ∘ L j = id by
      funext ⟨z,t⟩; ext <;> simp [splitX,L,ACL.line,coordinateLine]; grind,
    Measure.map_id]

private lemma switch {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun q : (X × Y) × (X × Y) => ((q.1.1,q.2.2),(q.2.1,q.1.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have h := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have e := measurePreserving_prodAssoc ν ν μ
  have f := (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := μ) (ν := ν))
  have g := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod (MeasurePreserving.id μ)
  have k := ((MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := ν) (ν := μ))).comp
    (e.comp (g.comp ((e.symm _).comp f)))
  exact (h.symm _).comp (((MeasurePreserving.id μ).prod k).comp h)

private def exchange (q : Domain n × Domain n) :=
  (ACL.line j (splitX j q.1).1 (q.2 j), ACL.line j (splitX j q.2).1 (q.1 j))

private lemma exchange_mp :
    MeasurePreserving (exchange j) ((U a r).prod (U a r)) ((U a r).prod (U a r)) := by
  have h := split_prob a r j
  have g := line_prob a r j
  exact (g.prod g).comp ((switch _ _).comp (h.prod h))

private lemma jensen {X Y E F : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    (p : Exponent) (f : X → E) (g : X × Y → F)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ∫⁻ y, ‖g (x,y)‖ₑ ∂ν) :
    eLpNorm f p.ennreal μ ≤ eLpNorm g p.ennreal (μ.prod ν) := by
  have h0 : p.ennreal ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have ht : p.ennreal ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht hg.aestronglyMeasurable,
    lintegral_prod _ (hg.enorm.pow_const _).aemeasurable, Exponent.toReal]
  apply ENNReal.rpow_le_rpow _ (by have := p.pos; positivity)
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  have hm : AEStronglyMeasurable (fun y => g (x,y)) ν :=
    (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  rw [← eLpNorm_one_eq_lintegral_enorm hm] at hx
  have hh := hx.trans (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := p.ennreal) (Fact.out))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht hm, Exponent.toReal] at hh
  refine (ENNReal.rpow_le_rpow hh p.pos.le).trans_eq ?_
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ p.pos.ne', ENNReal.rpow_one]


private instance finiteV : IsFiniteMeasure (V a r) := ⟨by rw [massV]; finiteness⟩

variable (p : Exponent) (v : W1p (cube a r) m p)
private abbrev u := value (cube a r) m p v
private abbrev G := gradient (cube a r) m p v
private abbrev D (i : Fin m) := coordinateLp (cube a r) p (i,j) (G a r p v)

set_option maxHeartbeats 600000 in
private lemma representatives (i : Fin m) :
    ∃ f : Domain n → ℝ, (∀ᵐ x ∂V a r, u a r p v x i = f x) ∧
      ∀ᵐ z ∂Z a r j,
        ACL.LocallyAC (fun t => f (ACL.line j z t)) (I a r j) ∧
        ∀ᵐ t ∂T a r j, HasDerivAt (fun s => f (ACL.line j z s))
          (G a r p v (ACL.line j z t) (i,j)) t := by
  let U₀ := coordinateLp (cube a r) p i (u a r p v)
  have hi (w : DomainLp ℝ (cube a r) p.ennreal) :
      LocallyIntegrableOn w (cube a r) volume := by
    have hh : Integrable w (V a r) := (Lp.memLp w).integrable (Fact.out)
    exact IntegrableOn.locallyIntegrableOn hh
  obtain ⟨f,hf,hz⟩ := (acl_characterization n (Fin.pos j) ℝ (cube a r) j U₀
    (D a r j p v i) (hi _) (hi _)).mp
      ((mem_weakDerivativeGraph_iff (cube a r) p v.val).mp v.property i j)
  have hu : ∀ᵐ x ∂V a r, U₀ x = u a r p v x i :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i).coeFn_compLp (u a r p v)
  have hd : ∀ᵐ x ∂V a r, D a r j p v i x = G a r p v x (i,j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m × Fin n => ℝ) (i,j)).coeFn_compLp (G a r p v)
  refine ⟨f, (hu.and hf).mono fun x h => h.1.symm.trans h.2, ?_⟩
  have hb : MeasurableSet (B a r j) := by
    unfold B
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => (measurable_pi_apply k) measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem hb,
    Measure.ae_ae_of_ae_prod ((line_mp a r j).quasiMeasurePreserving.ae hd)] with z h hB he
  rw [show ACL.fiber (cube a r) j z = I a r j by
    ext t; exact (line_mem a r j z t).trans (and_iff_right hB)] at h
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2,he] with t ht et
  change D a r j p v i (ACL.line j z t) = _ at et
  rw [← et]; exact ht

private lemma col_le (b : VariationalNotes.Sobolev.Vector m) (M : Gradient m n)
    (h : ∀ i, b i = M (i,j)) : ‖b‖ ≤ ‖M‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum_of_injOn (fun i => (i,j)) (by intro x _ y _ e; exact (Prod.mk.inj e).1)
    (Finset.subset_univ _) (fun i _ => by rw [h]) (by intros; positivity)

private lemma line_bound (s t : ℝ) (hs : s ∈ I a r j) (ht : t ∈ I a r j)
    (g : ℝ → Gradient m n) (hg : Integrable g (T a r j))
    (f : Fin m → ℝ → ℝ)
    (hf : ∀ i, ACL.LocallyAC (f i) (I a r j) ∧
      ∀ᵐ x ∂T a r j, HasDerivAt (f i) (g x (i,j)) x)
    (b : VariationalNotes.Sobolev.Vector m) (hb : ∀ i, b i = f i t - f i s) :
    ‖b‖ ≤ ∫ x, ‖g x‖ ∂T a r j := by
  have sub : uIcc s t ⊆ I a r j := by
    intro x hx
    exact ⟨lt_of_lt_of_le (lt_min hs.1 ht.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hs.2 ht.2)⟩
  have sub' := uIoc_subset_uIcc.trans sub
  have hi : IntervalIntegrable g volume s t :=
    intervalIntegrable_iff.mpr (IntegrableOn.mono_set hg sub')
  refine (col_le j b (∫ x in s..t, g x) ?_).trans
    (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_set hg.norm (Eventually.of_forall fun x => norm_nonneg _)
        (Eventually.of_forall fun x => sub' (a := x))))
  intro i
  rw [hb, ← ((hf i).1 s t sub).integral_deriv_eq_sub]
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m × Fin n => ℝ) (i,j)
  change _ = P (∫ x in s..t, g x)
  rw [← P.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (hf i).2] with x hx
  exact fun h => (hx (sub' h)).deriv


private lemma probU (hr : 0 < r) : IsProbabilityMeasure (U a r) :=
  prob _ (by rw [massV]; positivity) (by rw [massV]; finiteness)

private lemma probT (hr : 0 < r) : IsProbabilityMeasure (unitMass (T a r j)) :=
  prob _ (by rw [massT]; positivity) (by rw [massT]; finiteness)

private abbrev H (z : ACL.Transverse j) :=
  ∫ t, ‖G a r p v (ACL.line j z t)‖ ∂T a r j

private lemma boundH (hr : 0 < r) :
    eLpNorm (H a r j p v) p.ennreal (unitMass (Z a r j)) ≤
      ENNReal.ofReal r * eLpNorm (G a r p v) p.ennreal (U a r) := by
  have := probT a r j hr
  have h := line_prob a r j
  have hm := (Lp.stronglyMeasurable (G a r p v))
  have hh : StronglyMeasurable (H a r j p v) :=
    StronglyMeasurable.integral_prod_right (hm.comp_measurable h.measurable).norm
  have he : ‖r‖ₑ = ENNReal.ofReal r := Real.enorm_eq_ofReal hr.le
  rw [← he, ← eLpNorm_const_smul, ← eLpNorm_comp_measurePreserving
    (hm.const_smul r).aestronglyMeasurable h]
  refine jensen p _ _ hh ((hm.const_smul r).comp_measurable h.measurable) ?_
  apply Eventually.of_forall
  intro z
  let g := fun t => ‖r • G a r p v (ACL.line j z t)‖
  have eq : H a r j p v z = ∫ t, g t ∂unitMass (T a r j) := by
    rw [unitMass, integral_smul_measure, massT, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le]
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr, integral_const_mul,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  rw [eq]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  exact lintegral_congr fun t => by simp [g, L, Pi.smul_apply]

private lemma step (hr : 0 < r) :
    eLpNorm (fun q : Domain n × Domain n => u a r p v q.1 - u a r p v (exchange j q).1)
      p.ennreal ((U a r).prod (U a r)) ≤
      ENNReal.ofReal r * eLpNorm (G a r p v) p.ennreal (U a r) := by
  have := probU a r hr
  have := probT a r j hr
  have hfst : MeasurePreserving Prod.fst ((U a r).prod (U a r)) (U a r) := measurePreserving_fst
  have hx := hfst.comp (exchange_mp a r j)
  have hz : MeasurePreserving (fun q : Domain n × Domain n => (splitX j q.1).1)
      ((U a r).prod (U a r)) (unitMass (Z a r j)) :=
    measurePreserving_fst.comp ((split_prob a r j).comp hfst)
  have hh : StronglyMeasurable (H a r j p v) :=
    StronglyMeasurable.integral_prod_right
      ((Lp.stronglyMeasurable (G a r p v)).comp_measurable (line_mp a r j).measurable).norm
  refine le_trans ?_ (boundH a r j p v hr)
  rw [← eLpNorm_comp_measurePreserving hh.aestronglyMeasurable hz]
  have hm := (Lp.stronglyMeasurable (u a r p v))
  apply eLpNorm_mono_ae ((hm.comp_measurable hfst.measurable).sub
    (hm.comp_measurable hx.measurable)).aestronglyMeasurable
  choose f hf hd using representatives a r j p v
  have hu := Measure.ae_smul_measure (ae_all_iff.mpr hf) ((V a r) univ)⁻¹
  have hi : Integrable (G a r p v) (V a r) := (Lp.memLp _).integrable (Fact.out)
  have hg := ((line_mp a r j).integrable_comp hi.aestronglyMeasurable).mpr hi
  have good := Measure.ae_smul_measure ((ae_all_iff.mpr hd).and hg.prod_right_ae)
    ((Z a r j) univ)⁻¹
  have hmem : ∀ᵐ x ∂U a r, x j ∈ I a r j :=
    Measure.ae_smul_measure ((ae_restrict_mem (cube a r).isOpen.measurableSet).mono
      fun x h => h j) _
  filter_upwards [hz.quasiMeasurePreserving.ae good, hfst.quasiMeasurePreserving.ae hu,
    hx.quasiMeasurePreserving.ae hu, hfst.quasiMeasurePreserving.ae hmem,
    measurePreserving_snd.quasiMeasurePreserving.ae hmem] with q h h₁ h₂ ht hs
  let z := (splitX j q.1).1
  have eq : ACL.line j z (q.1 j) = q.1 := by
    ext k
    by_cases e : k = j <;> simp [ACL.line,coordinateLine,e,z]
  refine le_trans (line_bound a r j (q.2 j) (q.1 j) hs ht
    (fun t => G a r p v (ACL.line j z t)) h.2
    (fun i t => f i (ACL.line j z t)) h.1 _ ?_) (le_abs_self _)
  intro i
  rw [eq]
  exact congrArg₂ (· - ·) (h₁ i) (h₂ i)


private def mix (s : Finset (Fin n)) (q : Domain n × Domain n) : Domain n :=
  WithLp.toLp 2 fun k => if k ∈ s then q.2 k else q.1 k

private lemma mix_insert (s : Finset (Fin n)) (hj : j ∉ s) (q : Domain n × Domain n) :
    mix (insert j s) q = mix s (exchange j q) := by
  ext k
  by_cases e : k = j
  · subst k; simp [mix,exchange,ACL.line,coordinateLine,hj]
  · simp [mix,exchange,ACL.line,coordinateLine,e]

private lemma telescope (hr : 0 < r) (s : Finset (Fin n)) :
    eLpNorm (fun q : Domain n × Domain n => u a r p v q.1 - u a r p v (mix s q))
      p.ennreal ((U a r).prod (U a r)) ≤
    s.card * (ENNReal.ofReal r * eLpNorm (G a r p v) p.ennreal (U a r)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [show mix (n := n) ∅ = Prod.fst by ext; simp [mix]]
  | @insert j s hj ih =>
    let f := fun q : Domain n × Domain n => u a r p v q.1 - u a r p v (exchange j q).1
    let g := fun q : Domain n × Domain n => u a r p v q.1 - u a r p v (mix s q)
    have hm : Measurable (mix s) := by
      apply Continuous.measurable
      unfold mix
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro k
      by_cases h : k ∈ s <;> simp only [h, ite_true, ite_false] <;> fun_prop
    have hu := Lp.stronglyMeasurable (u a r p v)
    have hg : StronglyMeasurable g :=
      (hu.comp_measurable measurable_fst).sub (hu.comp_measurable hm)
    rw [show (fun q : Domain n × Domain n => u a r p v q.1 - u a r p v (mix (insert j s) q)) =
        f + g ∘ exchange j by
          funext q
          simp [f,g,mix_insert j s hj],
        Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine (eLpNorm_add_le (Fact.out)).trans (add_le_add ?_ (step a r j p v hr))
    rw [eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (exchange_mp a r j)]
    exact ih

private lemma normalized (hr : 0 < r) :
    eLpNorm (fun x => u a r p v x - average (V a r) (u a r p v)) p.ennreal (U a r) ≤
    ENNReal.ofReal (n * r) * eLpNorm (G a r p v) p.ennreal (U a r) := by
  have := probU a r hr
  have h := telescope a r p v hr Finset.univ
  rw [show mix (n := n) Finset.univ = Prod.snd by ext; simp [mix],
    Finset.card_univ, Fintype.card_fin] at h
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
  have hm := Lp.stronglyMeasurable (u a r p v)
  refine le_trans (jensen p _ _ (hm.sub stronglyMeasurable_const)
    ((hm.comp_measurable measurable_fst).sub (hm.comp_measurable measurable_snd)) ?_) h
  have hi : Integrable (u a r p v) (V a r) := (Lp.memLp _).integrable Fact.out
  have hi' : Integrable (u a r p v) (U a r) :=
    hi.smul_measure (by rw [massV]; exact ENNReal.inv_ne_top.mpr (by positivity))
  apply Eventually.of_forall
  intro x
  have he : u a r p v x - average (V a r) (u a r p v) =
      ∫ y, u a r p v x - u a r p v y ∂U a r := by
    rw [integral_sub (integrable_const _) hi', integral_const, probReal_univ, one_smul]
    rfl
  rw [he]
  exact enorm_integral_le_lintegral_enorm _

/-- Poincaré inequality with the dimension alone as constant. -/
theorem poincare : Spec := by
  intro n m a r hr p v
  change eLpNorm (fun x => u a r p v x - average (V a r) (u a r p v)) p.ennreal (V a r) ≤
    ENNReal.ofReal (n * r) * eLpNorm (G a r p v) p.ennreal (V a r)
  have eq : V a r univ • U a r = V a r := by
    unfold U unitMass
    rw [smul_smul, ENNReal.mul_inv_cancel (by rw [massV]; positivity)
      (by rw [massV]; finiteness), one_smul]
  have scale {E : Type} [NormedAddCommGroup E] {f : Domain n → E}
      (hf : StronglyMeasurable f) : eLpNorm f p.ennreal (V a r) =
      (V a r univ) ^ (1 / p.ennreal).toReal * eLpNorm f p.ennreal (U a r) := by
    have h := eLpNorm_smul_measure_of_ne_top (p := p.ennreal) (μ := U a r)
      ENNReal.ofReal_ne_top f (V a r univ) hf.aestronglyMeasurable
    rw [eq] at h
    exact h
  rw [scale (f := fun x => u a r p v x - average (V a r) (u a r p v)) ((Lp.stronglyMeasurable (u a r p v)).sub stronglyMeasurable_const),
    scale (Lp.stronglyMeasurable (G a r p v)), mul_left_comm]
  exact mul_le_mul_right (normalized a r p v hr) _

end FourVolumeAnalysis.AN17.CubePoincare

