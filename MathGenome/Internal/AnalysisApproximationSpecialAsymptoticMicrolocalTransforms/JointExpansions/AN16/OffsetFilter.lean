import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OffsetFilter
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OrthogonalCoordinates

noncomputable section
open MeasureTheory Complex JointExpansions.AN19
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN16.OffsetFilter

abbrev fiberFourier : Expected.fiberFourierType := @Expected.fiberFourier

abbrev fiberInverse : Expected.fiberInverseType := @Expected.fiberInverse

abbrev weighted : Expected.weightedType := @Expected.weighted

abbrev filteredIntegral : Expected.filteredIntegralType := @Expected.filteredIntegral

abbrev powerProduct : Expected.powerProductType := @Expected.powerProduct

abbrev absD : Expected.absDType := @Expected.absD

abbrev offset : Expected.offsetType := @Expected.offset


theorem symbol : Expected.symbol := by
  intro n a u v
  have h := (TemperedTransform.dual n).2.2
  constructor
  · rintro ⟨V, hV, rfl⟩
    rwa [(h V).2]
  · exact fun hv => ⟨_, hv, (h v).1.symm⟩

open Filter
open scoped Topology

open P102.Specs.U3.TemperedFourier (Induces)
open scoped ContDiff

private theorem testMul {n : ℕ} (φ : SchwartzTests n) (g : E n → ℝ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ ψ : SchwartzTests n, ∀ x, ψ x = (g x : ℂ) * φ x := by
  have hd : ContDiff ℝ ∞ (fun x => (g x : ℂ) * φ x) :=
    (Complex.ofRealCLM.contDiff.comp hg).mul φ.smooth'
  have hs : HasCompactSupport (fun x => (g x : ℂ) * φ x) :=
    (hc.comp_left (show Complex.ofReal 0 = 0 from ofReal_zero)).mul_right
  exact ⟨hs.toSchwartzMap hd, fun _ => rfl⟩

private theorem testIntegral {n : ℕ} {U : Tempered n} {F : E n → ℂ}
    (h : Induces U F) (φ ψ : SchwartzTests n) (g : E n → ℝ)
    (he : ∀ x, ψ x = (g x : ℂ) * φ x) :
    (∫ x, g x • (F x * φ x)) = U ψ := by
  rw [(h ψ).2]
  apply integral_congr_ae
  filter_upwards with x
  rw [he, Complex.real_smul, mul_left_comm]

private theorem regularGap {n : ℕ} {a : ℝ} {U V W : Tempered n} {F : E n → ℂ}
    (hU : Induces U F) (hV : Induces V (Expected.weighted a F))
    (r : ℝ) (hz : ∀ φ : SchwartzTests n, Expected.inside r φ → U φ = 0)
    (hw : ∀ φ : SchwartzTests n, ∃ ψ : SchwartzTests n,
      (∀ x, r ≤ ‖x‖ → ψ x = Expected.weighted a φ x) ∧ W φ = U ψ) : V = W := by
  have van (φ : SchwartzTests n) : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : E n) r → F x * φ x = 0 := by
    apply Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hU φ).1.locallyIntegrable.locallyIntegrableOn (Metric.ball (0 : E n) r))
    intro g hg hc hs
    obtain ⟨ψ, he⟩ := testMul φ g hg hc
    rw [testIntegral hU φ ψ g he]
    apply hz
    intro x hx
    have hx' : x ∉ tsupport g := fun h => (not_lt.mpr hx) (by
      simpa [Metric.mem_ball] using hs h)
    rw [he, image_eq_zero_of_notMem_tsupport hx', ofReal_zero, zero_mul]
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨ψ, he, h⟩ := hw φ
  rw [(hV φ).2, h, (hU ψ).2]
  apply integral_congr_ae
  filter_upwards [van φ, van ψ] with x hx hy
  rw [Expected.weighted, mul_assoc]
  rcases le_or_gt r ‖x‖ with hxr | hxr
  · rw [he x hxr, Expected.weighted, mul_left_comm]
  · have hb : x ∈ Metric.ball (0 : E n) r := by simpa using hxr
    rw [hx hb, hy hb, mul_zero]

private theorem classicalUnique {n : ℕ} {a : ℝ} {U V W : Tempered n}
    (hv : Expected.classicalProduct a U V) (hw : Expected.classicalProduct a U W) : V = W := by
  rcases hv with ⟨_, F, hF, hV⟩ | ⟨r, _, hr, hV⟩ <;>
    rcases hw with ⟨_, G, hG, hW⟩ | ⟨s, _, hs, hW⟩
  · apply ContinuousLinearMap.ext
    intro φ
    have he : ∀ᵐ x ∂volume, F x * φ x = G x * φ x := by
      apply ae_eq_of_integral_contDiff_smul_eq (hF φ).1.locallyIntegrable (hG φ).1.locallyIntegrable
      intro g hg hc
      obtain ⟨ψ, hp⟩ := testMul φ g hg hc
      rw [testIntegral hF φ ψ g hp, testIntegral hG φ ψ g hp]
    rw [(hV φ).2, (hW φ).2]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [Expected.weighted, mul_assoc, hx]
  · exact regularGap hF hV s hs hW
  · exact (regularGap hG hW r hr hV).symm
  · apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨p, hp, hv⟩ := hV φ
    obtain ⟨q, hq, hw⟩ := hW φ
    rw [hv, hw, ← sub_eq_zero, ← map_sub]
    rcases le_total r s with h | h
    · apply hs
      intro x hx
      change p x - q x = 0
      rw [hp x (h.trans hx), hq x hx, sub_self]
    · apply hr
      intro x hx
      change p x - q x = 0
      rw [hp x hx, hq x (h.trans hx), sub_self]

theorem commonLimit : Expected.commonLimit := by
  intro n a U V h φ p hp
  rcases h with (⟨ha, F, hu, hv⟩ | ⟨r, _, hz, h⟩) | ⟨rfl, m, ha, L, hL⟩ | h
  · obtain ⟨C, hC⟩ := hp.2.2.2.1
    have h0 : ∀ᵐ x : E n ∂volume, 0 ≤ a ∨ x ≠ 0 := by
      rcases ha with ha | ha
      · exact Eventually.of_forall fun _ => .inl ha
      · let : NeZero n := ⟨ha.ne'⟩
        let : Nonempty (Fin n) := ⟨⟨0, ha⟩⟩
        exact (Measure.ae_ne (volume : Measure (E n)) 0).mono fun _ hx => .inr hx
    let b := fun x => C * (‖F x * φ x‖ + ‖Expected.weighted a F x * φ x‖)
    have hb : Integrable b := ((hu φ).1.norm.add (hv φ).1.norm).const_mul C
    have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
        (fun x => F x * p t x) volume :=
      Eventually.of_forall fun t => (hu (p t)).1.aestronglyMeasurable
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, ‖F x * p t x‖ ≤ b x := by
      filter_upwards [hC] with t ht
      filter_upwards [h0] with x hx
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left (ht x hx) (norm_nonneg _)).trans
      simp only [b, Expected.weighted, norm_mul]
      exact le_of_eq (by ring)
    have hl : ∀ᵐ x ∂volume, Tendsto (fun t => F x * p t x) (𝓝[>] 0)
        (𝓝 (Expected.weighted a F x * φ x)) := by
      filter_upwards [h0] with x hx
      rw [show Expected.weighted a F x * φ x = F x * Expected.weighted a φ x by
        simp only [Expected.weighted]; ring]
      exact tendsto_const_nhds.mul (hp.2.2.2.2.1 x hx)
    rw [(hv φ).2]
    exact (tendsto_integral_filter_of_dominated_convergence b hm hbound hb hl).congr
      (fun t => (hu (p t)).2.symm)
  · obtain ⟨ψ, hψ, hv⟩ := h φ
    apply tendsto_const_nhds.congr'
    rcases lt_or_ge 0 r with hr | hr
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds hr)] with t ht htr
      rw [hv, ← sub_eq_zero, ← map_sub]
      apply hz
      intro x hx
      change ψ x - p t x = 0
      rw [hψ x hx, hp.2.1 t ht x ((le_of_lt htr).trans hx), sub_self]
    · have he : Expected.exactSymbol (n := n) a := by
        intro f
        obtain ⟨g, hg, _⟩ := h f
        exact ⟨g, funext fun x => hg x (hr.trans (norm_nonneg _))⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hv]
      exact congrArg U (DFunLike.coe_injective ((funext fun x =>
        hψ x (hr.trans (norm_nonneg _))).trans (hp.1 he t ht).symm))
  · have hl := (hp.2.2.2.2.2 m ha).tendsto_at 0
    change Tendsto _ _ (𝓝 (0 : ℂ))
    rw [← (hL φ).2]
    exact (L.continuous.continuousAt.tendsto.comp hl).congr fun t => (hL (p t)).1.symm
  · exact (h.2 φ).2 p hp

theorem productAdd : Expected.productAdd := by
  intro n a U V W Z h g hpaths
  have valid {X Y : Tempered n} (hx : Expected.powerProduct a X Y)
      (ha : ¬ 0 ≤ a) (hn : ¬ 0 < n) : X = 0 := by
    rcases hx with (⟨h', _⟩ | ⟨r, h', hz, _⟩) | ⟨_, m, hm, _⟩ | h'
    · exact (hn (h'.resolve_left ha)).elim
    · have hr := (h'.resolve_left ha).resolve_left hn
      have : n = 0 := by omega
      subst n
      apply ContinuousLinearMap.ext
      intro φ
      apply hz
      intro x hx
      rw [Subsingleton.elim x 0, norm_zero] at hx
      exact (hr.not_ge hx).elim
    · exact (ha ((Nat.cast_nonneg m).trans hm.le)).elim
    · exact (h'.1.resolve_left ha).resolve_left hn
  refine Or.inr <| Or.inr ⟨?_, fun φ => ⟨hpaths φ, fun p hp =>
    (commonLimit a U V h φ p hp).add (commonLimit a W Z g φ p hp)⟩⟩
  by_cases ha : 0 ≤ a
  · exact .inl ha
  by_cases hn : 0 < n
  · exact .inr (.inl hn)
  exact .inr (.inr (by rw [valid h ha hn, valid g ha hn, zero_add]))

/-- Every input admitted by weak multiplication can be added to any
other admitted spectrum, including a regular perturbation. -/
theorem addExtension {n : ℕ} {a : ℝ} {U V W Z : Tempered n}
    (h : Expected.extension a U V) (g : Expected.powerProduct a W Z) :
    Expected.powerProduct a (U + W) (V + Z) :=
  productAdd a U V W Z (.inr (.inr h)) g fun φ => (h.2 φ).1

theorem smulExtension {n : ℕ} {a : ℝ} {U V : Tempered n}
    (h : Expected.extension a U V) (c : ℂ) :
    Expected.extension a (c • U) (c • V) := by
  refine ⟨h.1.imp_right (fun h' => h'.imp_right fun he => by rw [he]; ext; simp), ?_⟩
  intro φ
  exact ⟨(h.2 φ).1, fun p hp => tendsto_const_nhds.mul ((h.2 φ).2 p hp)⟩

private theorem pointClassical {n : ℕ} {a : ℝ} {U V W : Tempered n}
    (hv : Expected.pointProduct a U V) (hw : Expected.classicalProduct a U W) : W = V := by
  obtain ⟨rfl, m, ha, L, hL⟩ := hv
  have hloc (φ ψ : SchwartzTests n) (h : ⇑φ =ᶠ[𝓝 (0 : E n)] ⇑ψ) : U φ = U ψ := by
    rw [(hL φ).1, (hL ψ).1, (h.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  apply ContinuousLinearMap.ext
  intro φ
  change W φ = 0
  rcases hw with ⟨_, F, hu, hw⟩ | ⟨r, _, hr, h⟩
  · have van : ∀ᵐ x ∂volume, x ∈ ({0} : Set (E n))ᶜ → F x * φ x = 0 := by
      apply isClosed_singleton.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hu φ).1.locallyIntegrable.locallyIntegrableOn _)
      intro g hg hc hs
      obtain ⟨ψ, he⟩ := testMul φ g hg hc
      rw [testIntegral hu φ ψ g he, ← map_zero U]
      apply hloc
      have hz : (0 : E n) ∉ tsupport g := fun h => hs h rfl
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hz] with x hx
      rw [he, image_eq_zero_of_notMem_tsupport hx, ofReal_zero, zero_mul]
      rfl
    rw [(hw φ).2]
    apply integral_eq_zero_of_ae
    filter_upwards [van] with x hx
    rw [Expected.weighted, mul_assoc, Pi.zero_apply]
    by_cases h : x = 0
    · rw [h, norm_zero, Real.zero_rpow (lt_of_le_of_lt (Nat.cast_nonneg m) ha).ne',
        ofReal_zero, zero_mul]
    rw [hx h, mul_zero]
  · obtain ⟨ψ, hp, hv⟩ := h φ
    rw [hv]
    rcases lt_or_ge 0 r with hpos | hneg
    · let b : ContDiffBump (0 : E n) := ⟨r / 2, r, half_pos hpos, half_lt_self hpos⟩
      obtain ⟨q, hq⟩ := testMul ψ b b.contDiff b.hasCompactSupport
      rw [hloc ψ q (by
        filter_upwards [b.eventuallyEq_one] with x hx
        change b x = 1 at hx
        rw [hq, hx, ofReal_one, one_mul])]
      apply hr
      intro x hx
      rw [hq, b.zero_of_le_dist (by simpa [b] using hx), ofReal_zero, zero_mul]
    · rw [(hL ψ).1, show ⇑ψ = Expected.weighted a φ from
        funext fun x => hp x (hneg.trans (norm_nonneg _))]
      exact (hL φ).2

theorem productUnique : Expected.productUnique := by
  intro n a U V W hv hw
  have aux (h : ∀ φ : SchwartzTests n, ∃ p, Expected.approximation a φ p) : V = W := by
    apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨p, hp⟩ := h φ
    exact tendsto_nhds_unique (commonLimit a U V hv φ p hp) (commonLimit a U W hw φ p hp)
  rcases hv with hv | hv | hv
  · rcases hw with hw | hw | hw
    · exact classicalUnique hv hw
    · exact pointClassical hw hv
    · exact aux fun φ => (hw.2 φ).1
  · rcases hw with hw | hw | hw
    · exact (pointClassical hv hw).symm
    · exact hv.1.trans hw.1.symm
    · exact aux fun φ => (hw.2 φ).1
  · exact aux fun φ => (hv.2 φ).1

theorem filterUnique : Expected.filterUnique := by
  rintro n a u v w ⟨V, hv, rfl⟩ ⟨W, hw, rfl⟩
  rw [productUnique a _ V W hv hw]

/-- Pulling back along a frame loses no information about the output. -/
theorem offsetUnique {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (e : E n ≃ₗᵢ[ℝ] H) (a : ℝ) (u v w : SchwartzMap H ℂ →L[ℂ] ℂ)
    (hv : Expected.offset e a u v) (hw : Expected.offset e a u w) : v = w := by
  let pull : SchwartzTests n →L[ℂ] SchwartzMap H ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
  let push : SchwartzMap H ℂ →L[ℂ] SchwartzTests n := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv
  have he := filterUnique a (u.comp pull) (v.comp pull) (w.comp pull) hv hw
  apply ContinuousLinearMap.ext
  intro φ
  have h : pull (push φ) = φ := by
    apply DFunLike.ext
    intro x
    change φ (e (e.symm x)) = φ x
    rw [e.apply_symm_apply]
  have hh : v (pull (push φ)) = w (pull (push φ)) :=
    DFunLike.congr_fun he (push φ)
  rwa [h] at hh

theorem compatibleInversion : Expected.compatibleInversion := by
  intro n a U V hv
  refine ⟨V, ?_, rfl⟩
  rw [((TemperedTransform.dual n).2.2 U).2]
  exact Or.inr (Or.inr hv)

theorem finiteOrderInversion : Expected.finiteOrderInversion := by
  intro n m a U V ha hpaths A hA hc hs
  apply compatibleInversion
  refine ⟨Or.inl ((Nat.cast_nonneg m).trans ha.le), fun φ => ⟨hpaths φ, ?_⟩⟩
  intro p hp
  rw [← (hA φ).2]
  apply (hc _ (hs φ) p ?_ ?_).congr (fun t => (hA (p t)).1)
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    exact fun x hx => hp.2.1 t ht x ((le_of_lt ht').trans hx)
  · exact fun k hk => hp.2.2.2.2.2 k (lt_of_le_of_lt (by exact_mod_cast hk) ha)

theorem originJet : Expected.originJet := by
  intro n m a U ha L hU hz
  refine ⟨0, ?_, rfl⟩
  rw [((TemperedTransform.dual n).2.2 U).2]
  exact Or.inr (Or.inl ⟨rfl, m, ha, L, fun φ => ⟨hU φ, hz φ⟩⟩)

theorem firstJet : Expected.firstJet := by
  intro n a U ha d hU
  let L : ((E n) [×1]→L[ℝ] ℂ) →L[ℂ] ℂ :=
    { toFun := fun f => f (fun _ => d)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := by fun_prop }
  apply originJet (m := 1) a U (by simpa using ha) L
  · intro φ
    exact (hU φ).trans (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := ⇑φ) (x := 0)
      (fun _ => d)).symm
  intro φ
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  have hd : HasFDerivAt (Expected.weighted a φ) (0 : E n →L[ℝ] ℂ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Tendsto (fun x : E n => ‖x‖ ^ (a - 1) * ‖φ x‖) (𝓝 0) (𝓝 0) := by
      have h := ((continuous_norm.rpow_const (fun _ => Or.inr ha'.le)).mul
        φ.continuous.norm).continuousAt (x := (0 : E n))
      simpa [Pi.mul_def, ContinuousAt, Real.zero_rpow ha'.ne'] using h
    filter_upwards [ht.eventually (gt_mem_nhds hc)] with x hx
    have hpow : ‖x‖ ^ a = ‖x‖ ^ (a - 1) * ‖x‖ := by
      rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith : a - 1 + 1 ≠ 0), sub_add_cancel]
    simp only [Expected.weighted, zero_add, norm_zero, Real.zero_rpow (by linarith : a ≠ 0),
      ofReal_zero, zero_mul, zero_apply, sub_zero, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_of_nonneg (norm_nonneg _), hpow]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg _)
  change iteratedFDeriv ℝ 1 (Expected.weighted a φ) 0 (fun _ => d) = 0
  rw [iteratedFDeriv_one_apply, hd.fderiv]
  rfl

theorem sumLift : Expected.sumLift := by
  intro n S a U T ha ht hu M hm
  have hd : Expected.descends S U := by
    intro φ ψ h
    have he : (fun i => T i φ) = (fun i => T i ψ) := funext fun i => ht i φ ψ h
    have hφ := hu φ
    rw [he] at hφ
    exact hφ.unique (hu ψ)
  have hr : Expected.restrictedProduct S a U (U.comp M) :=
    ⟨ha, hd, fun φ => ⟨M φ, hm φ, rfl⟩⟩
  exact ⟨hr, fun φ => hu (M φ), compatibleInversion a U (U.comp M)⟩

theorem cutoffInversion : Expected.cutoffInversion := by
  intro n a U V hV
  constructor
  · refine ⟨V, ?_, rfl⟩
    rwa [((TemperedTransform.dual n).2.2 U).2]

  intro W hW
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨χ, hχ⟩ := hV.1
  obtain ⟨p, q, hp, _, hq⟩ := hV.2 χ hχ φ
  obtain ⟨r, s, hr, _, hs⟩ := hW.2 χ hχ φ
  apply tendsto_nhds_unique hs
  apply hq.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have he : ⇑(p t) = ⇑(r t) := funext fun x =>
    ((hp t ht).1 x).trans ((hr t ht).1 x).symm
  have he' : ⇑(q t) = ⇑(s t) := by
    rw [(hp t ht).2, (hr t ht).2, he]
  exact congrArg U (DFunLike.coe_injective he')

theorem radialCutoffInversion : Expected.radialCutoffInversion := by
  intro n a U V hV
  constructor
  · refine ⟨V, ?_, rfl⟩
    rwa [((TemperedTransform.dual n).2.2 U).2]
  intro W hW
  have hw : Expected.radialCutoff a U W := by
    rcases hW with h | h
    · exact h
    refine ⟨hV.1, ?_⟩
    intro χ hχ φ
    obtain ⟨p, q, hp, hU, hW⟩ := h.2 χ hχ.1 φ
    exact ⟨p, q, hp, fun _ => hU, hW⟩
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨χ, hχ⟩ := hV.1
  obtain ⟨p, q, hp, _, hq⟩ := hV.2 χ hχ φ
  obtain ⟨r, s, hr, _, hs⟩ := hw.2 χ hχ φ
  apply tendsto_nhds_unique hs
  apply hq.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have he : ⇑(p t) = ⇑(r t) := funext fun x =>
    ((hp t ht).1 x).trans ((hr t ht).1 x).symm
  have he' : ⇑(q t) = ⇑(s t) := by
    rw [(hp t ht).2, (hr t ht).2, he]
  exact congrArg U (DFunLike.coe_injective he')

theorem radialInversion : Expected.radialInversion := by
  intro n a U V hV
  refine ⟨V, ?_, rfl⟩
  rwa [((TemperedTransform.dual n).2.2 U).2]

theorem regularInversion : Expected.regularInversion := by
  intro n a U V F ha hU hV
  refine ⟨V, ?_, rfl⟩
  rw [((TemperedTransform.dual n).2.2 U).2]
  exact Or.inl (Or.inl ⟨ha, F, hU, hV⟩)

theorem jetInversion : Expected.jetInversion := by
  intro n a U V h
  refine ⟨V, ?_, rfl⟩
  rwa [((TemperedTransform.dual n).2.2 U).2]

theorem jetLift : Expected.jetLift := by
  intro n a U J ha hU M hm hx
  apply jetInversion
  refine ⟨J, ha, fun φ => ⟨hU φ, ?_⟩⟩
  obtain ⟨hi, hs⟩ := hU (M φ)
  have he : (fun y => J.F y * M φ y) =ᵐ[J.μ]
      (fun y => J.F y * Expected.weighted a φ y) := by
    filter_upwards [hm φ] with y hy
    exact congrArg (J.F y * ·) hy
  refine ⟨hi.congr he, ?_⟩
  rw [← integral_congr_ae he]
  have hj : (fun i => J.c i * iteratedFDeriv ℝ (J.k i) (Expected.weighted a φ)
      (J.x i) (J.d i)) = (fun i => J.c i * iteratedFDeriv ℝ (J.k i) (⇑(M φ))
      (J.x i) (J.d i)) := by
    funext i
    rw [((hx φ i).iteratedFDeriv (𝕜 := ℝ) (J.k i)).eq_of_nhds]
  rw [hj]
  exact hs

theorem positiveJets : Expected.positiveJets := by
  intro U J hm hx hU
  have he (φ : SchwartzTests 1) (x : E 1) (h : 0 ≤ x 0) :
      P102.U3.coordinateMul 0 φ x = Expected.weighted 1 φ x := by
    have hn : ‖x‖ = x 0 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg h]
    rw [P102.U3.coordinateMul_apply, Expected.weighted, Real.rpow_one, hn]
  refine jetLift 1 U J ⟨Or.inl zero_le_one, fun i => Or.inl ?_⟩ hU _ ?_ ?_
  · intro h
    have hp := hx i
    rw [h] at hp
    exact lt_irrefl _ hp
  · intro φ
    exact hm.mono (he φ)
  · intro φ i
    have hc : Continuous (fun x : E 1 => x 0) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hx i))] with y hy
    exact he φ y (le_of_lt hy)

/-- In the identity frame the offset and object graphs coincide. -/
theorem offset_refl {n : ℕ} (a : ℝ) (u v : Tempered n) :
    Expected.offset (LinearIsometryEquiv.refl ℝ (E n)) a u v ↔ Expected.absD a u v := by
  let e := LinearIsometryEquiv.refl ℝ (E n)
  let pull : SchwartzTests n →L[ℂ] SchwartzTests n := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
  have h (w : Tempered n) : w.comp pull = w := by
    apply ContinuousLinearMap.ext
    intro φ
    exact congrArg w (show pull φ = φ from DFunLike.coe_injective rfl)
  change Expected.absD a (u.comp pull) (v.comp pull) ↔ _
  rw [h, h]

theorem restrictedInversion : Expected.restrictedInversion := by
  intro n S a U V hV
  have action (φ ψ : SchwartzTests n) (he : Set.EqOn (⇑ψ) (Expected.weighted a φ) S) :
      V φ = U ψ := by
    obtain ⟨q, hq, hv⟩ := hV.2.2 φ
    exact hv.trans (hV.2.1 q ψ (hq.trans he.symm))
  refine ⟨?_, action, ?_⟩
  · refine ⟨V, ?_, rfl⟩
    rwa [((TemperedTransform.dual n).2.2 U).2]
  · intro W hW
    apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨ψ, he, hw⟩ := hW.2.2 φ
    exact hw.trans (action φ ψ he).symm

theorem restrictedLift : Expected.restrictedLift := by
  intro n S a U ha hU M hM
  exact (restrictedInversion S a U (U.comp M)
    ⟨ha, hU, fun φ => ⟨M φ, hM φ, rfl⟩⟩).1

/-- On restrictions to a subset of the nonnegative half-line (including
a closed interval starting at zero), the coordinate itself lifts |σ|. -/
theorem nonnegativeLine (S : Set (E 1)) (U : Tempered 1)
    (hS : ∀ x ∈ S, 0 ≤ x 0) (hU : Expected.descends S U) :
    Expected.auxiliaryInverse (Expected.restrictedProduct S) 1 (inverseFourierDual U)
      (inverseFourierDual (U.comp (P102.U3.coordinateMul 0))) := by
  apply restrictedLift S 1 U (Or.inl zero_le_one) hU
  intro φ x hx
  have hn : ‖x‖ = x 0 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (hS x hx)]
  rw [P102.U3.coordinateMul_apply, Expected.weighted, Real.rpow_one, hn]

open scoped ContDiff
theorem smoothInversion : Expected.smoothInversion := by
  intro n a U V hV
  refine ⟨V, ?_, rfl⟩
  rwa [((TemperedTransform.dual n).2.2 U).2]

theorem stableInversion : Expected.stableInversion := by
  intro n a U V hV
  refine ⟨V, ?_, rfl⟩
  rwa [((TemperedTransform.dual n).2.2 U).2]

theorem smoothAdd : Expected.smoothAdd := by
  intro n a U V W Z hU hW φ hφ
  obtain ⟨p, hp, hv⟩ := hU φ hφ
  obtain ⟨q, hq, hz⟩ := hW φ hφ
  refine ⟨p, hp, ?_⟩
  apply (hv.add hz).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : q t = p t := DFunLike.coe_injective ((hq t ht).trans (hp t ht).symm)
  rw [he]
  rfl

private theorem smoothTests {n : ℕ} (a : ℝ) (φ : SchwartzTests n)
    (hφ : HasCompactSupport (⇑φ)) :
    ∃ ψ : ℝ → SchwartzTests n, ∀ t : ℝ, 0 < t →
      ⇑(ψ t) = Expected.smoothWeight a t φ ∧ HasCompactSupport (⇑(ψ t)) := by
  classical
  have aux (t : ℝ) : ∃ ψ : SchwartzTests n, 0 < t →
      ⇑ψ = Expected.smoothWeight a t φ ∧ HasCompactSupport (⇑ψ) := by
    by_cases ht : 0 < t
    · let f : E n → ℝ := fun x => ‖x‖ ^ 2 + t ^ 2
      have hf : ContDiff ℝ ∞ f := (contDiff_norm_sq ℝ (E := E n)).add contDiff_const
      have hn (x : E n) : f x ≠ 0 := (add_pos_of_nonneg_of_pos
        (sq_nonneg ‖x‖) (sq_pos_of_pos ht)).ne'
      have hg : ContDiff ℝ ∞ (Expected.smoothWeight a t φ) :=
        (Complex.ofRealCLM.contDiff.comp
          (hf.rpow_const_of_ne (p := a / 2) hn)).mul φ.smooth'
      have hc : HasCompactSupport (Expected.smoothWeight a t φ) :=
        hφ.mul_left (f := fun x => ((f x ^ (a / 2) : ℝ) : ℂ))
      exact ⟨hc.toSchwartzMap hg, fun _ => ⟨rfl, hc⟩⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  exact Classical.axiomOfChoice aux

theorem dominatedProduct : Expected.dominatedProduct := by
  intro n ι _ μ a U V A hU hV φ hφ
  obtain ⟨ψ, hψ⟩ := smoothTests a φ hφ
  obtain ⟨_, hv, hlim, b, hb, hbound⟩ := hV φ hφ
  refine ⟨ψ, fun t ht => (hψ t ht).1, ?_⟩
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (A (Expected.smoothWeight a t φ)) μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← (hψ t ht).1]
    exact (hU _ (hψ t ht).2).1.aestronglyMeasurable
  rw [hv]
  apply (tendsto_integral_filter_of_dominated_convergence b hm hbound hb hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← (hψ t ht).1]
  exact (hU _ (hψ t ht).2).2.symm


/-- Cancellation for radial pushforwards parameterized by positive radius.
For example, a transverse derivative on a ray contributes the transverse
derivative of the test to g, since radial factors have zero transverse
derivative there. The factor t^(-a) disappears even for fractional a. -/
theorem rayCancellation {n : ℕ} (a : ℝ) (U V : Tempered n)
    (h : ∀ φ : SchwartzTests n, HasCompactSupport (⇑φ) →
      ∃ (μ : Measure ℝ) (g : ℝ → ℂ), (∀ᵐ t ∂μ, 0 < t) ∧
        Integrable g μ ∧ Integrable (fun t => ((t ^ (-a) : ℝ) : ℂ) * g t) μ ∧
        (∀ b : ℝ → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
          ∃ ψ : SchwartzTests n, (∀ x, ψ x = b (‖x‖ ^ 2) * φ x) ∧
            U ψ = ∫ t, b (t ^ 2) * (((t ^ (-a) : ℝ) : ℂ) * g t) ∂μ) ∧
        V φ = ∫ t, g t ∂μ) :
    Expected.auxiliaryInverse Expected.radialProduct a
      (inverseFourierDual U) (inverseFourierDual V) := by
  apply radialInversion
  intro φ hφ
  obtain ⟨μ, g, ht, hg, hF, hU, hV⟩ := h φ hφ
  refine ⟨μ, fun t => t ^ 2, fun t => ((t ^ (-a) : ℝ) : ℂ) * g t,
    measurable_id.pow_const 2, ?_, hF, hU, ?_⟩
  · filter_upwards [ht] with t hp
    exact ⟨sq_nonneg _, Or.inr (pow_pos hp _)⟩
  have he : (fun t : ℝ => ((Real.sqrt (t ^ 2) ^ a : ℝ) : ℂ) *
      (((t ^ (-a) : ℝ) : ℂ) * g t)) =ᵐ[μ] g := by
    filter_upwards [ht] with t hp
    rw [Real.sqrt_sq hp.le, Real.rpow_neg hp.le, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp a).ne')]
  exact ⟨hg.congr he.symm, hV.trans (integral_congr_ae he.symm)⟩

/-- Continuous transposition through an auxiliary test space. For smooth
cancellation one can take A and B to multiply by the original and the
desingularized factors. They need agree through the power only on cut
tests. Convergence is required in the auxiliary space, so this also
allows a weaker test topology controlled by a weighted derivative. -/
theorem cutoff_of_factorization {n : ℕ} {X : Type} [TopologicalSpace X]
    [AddCommGroup X] [Module ℂ X] (a : ℝ)
    (A B : SchwartzTests n →L[ℂ] X) (W : X →L[ℂ] ℂ)
    (hne : ∃ χ : E n → ℂ, Expected.profile χ)
    (h : ∀ χ : E n → ℂ, Expected.profile χ → ∀ φ : SchwartzTests n,
      ∃ p q : ℝ → SchwartzTests n,
        (∀ t : ℝ, 0 < t →
          (∀ x, p t x = χ (t⁻¹ • x) * φ x) ∧
          ⇑(q t) = Expected.weighted a (p t) ∧ A (q t) = B (p t)) ∧
        Tendsto (fun t => A (p t)) (𝓝[>] 0) (𝓝 (A φ)) ∧
        Tendsto (fun t => B (p t)) (𝓝[>] 0) (𝓝 (B φ))) :
    Expected.cutoffProduct a (W.comp A) (W.comp B) := by
  refine ⟨hne, ?_⟩
  intro χ hχ φ
  obtain ⟨p, q, hp, hA, hB⟩ := h χ hχ φ
  refine ⟨p, q, fun t ht => ⟨(hp t ht).1, (hp t ht).2.1⟩,
    (W.continuous.tendsto _).comp hA, ?_⟩
  apply ((W.continuous.tendsto _).comp hB).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact congrArg W (hp t ht).2.2.symm

theorem offsetSymbol : Expected.offsetSymbol := by
  intro H _ _ n e a u v
  exact symbol a _ _

theorem spectralGap : Expected.spectralGap := by
  intro n a U r hr hU M hM
  apply (symbol a _ _).mpr
  have h := (TemperedTransform.dual n).2.2
  rw [(h U).2, (h (U.comp M)).2]
  exact Or.inl (Or.inr ⟨r, Or.inr (Or.inr hr), hU, fun φ => ⟨M φ, hM φ, rfl⟩⟩)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {n : ℕ}

private theorem transforms (e : E n ≃ₗᵢ[ℝ] H) (f : H → ℂ) :
    fourier (f ∘ e) = Expected.fiberFourier f ∘ e ∧
    inverseFourier (f ∘ e) = Expected.fiberInverse f ∘ e := by
  have hd : Module.finrank ℝ H = n :=
    e.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin
  have he : MeasurePreserving e.toMeasurableEquiv := e.measurePreserving
  constructor
  · funext ξ
    unfold AN19.fourier dot euclideanVolume Expected.fiberFourier
    simp only [Function.comp_apply]
    rw [← he.integral_comp']
    simp only [LinearIsometryEquiv.coe_toMeasurableEquiv, e.inner_map_map]
  · funext ξ
    unfold inverseFourier dot euclideanVolume Expected.fiberInverse
    simp only [Function.comp_apply, hd]
    rw [← he.integral_comp']
    simp only [LinearIsometryEquiv.coe_toMeasurableEquiv, e.inner_map_map]

private theorem undoLp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K]
    (e : H ≃ₗᵢ[ℝ] K) (f : Lp ℂ 2 (volume : Measure H)) :
    Lp.compMeasurePreserving e e.measurePreserving
      (Lp.compMeasurePreserving e.symm e.symm.measurePreserving f) = f := by
  rw [← Lp.compMeasurePreserving_comp_apply]
  have h : (⇑e.symm ∘ ⇑e) = id := funext fun x => e.symm_apply_apply x
  simp [h]

theorem coordinates : Expected.coordinates := by
  intro H _ _ _ _ _
  refine ⟨⟨(stdOrthonormalBasis ℝ H).repr.symm⟩, ?_⟩
  intro n e
  refine ⟨e.measurePreserving, ?_, ?_, ?_, ?_⟩
  · intro f
    have hw (g : H → ℂ) (a : ℝ) :
        Expected.weighted a (g ∘ e) = Expected.weighted a g ∘ e := by
      funext x
      simp [Expected.weighted]
    refine ⟨(transforms e f).1, (transforms e f).2, hw f, ?_⟩
    intro a
    rw [(transforms e f).1, hw, (transforms e _).2]
    rfl
  · intro f g x
    have he : MeasurePreserving e.toMeasurableEquiv := e.measurePreserving
    simp only [map_sub]
    exact he.integral_comp' (fun y => f y * g (e x - y))
  · intro f
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv f, rfl, ?_⟩
    intro j x
    change -I * fderiv ℝ (⇑f ∘ ⇑e) x _ = _
    rw [fderiv_comp x (f.differentiable _) (e.differentiable _), e.fderiv]
    rfl
  · let L : Lp ℂ 2 (volume : Measure H) ≃ₗᵢ[ℂ] L2 n :=
      { Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving with
        invFun := Lp.compMeasurePreserving e.symm e.symm.measurePreserving
        left_inv := undoLp e.symm
        right_inv := undoLp e }
    exact ⟨L, fun f => Lp.coeFn_compMeasurePreserving f e.measurePreserving⟩

open P102.Specs.U3.TemperedFourier (Induces regularLp_value)

/-- For absolutely convergent inversion the filtered integral represents
the output of the tempered multiplier in the same orthonormal frame. -/
theorem filteredIntegral_induces (e : E n ≃ₗᵢ[ℝ] H) (a : ℝ) (f : H → ℂ)
    (ha : 0 ≤ a ∨ 0 < n) (hf : Integrable (f ∘ e))
    (hg : Integrable (Expected.weighted a (AN19.fourier (f ∘ e)))) :
    ∃ u v : Tempered n, Induces u (f ∘ e) ∧ Expected.absD a u v ∧
      Induces v (Expected.filteredIntegral a f ∘ e) := by
  let U := regularLp_value (memLp_one_iff_integrable.mpr hf).toLp
  let V := regularLp_value (memLp_one_iff_integrable.mpr hg).toLp
  obtain ⟨hu, hF, _⟩ := TemperedTransform.l1 _ hf
  obtain ⟨hv, _, hG⟩ := TemperedTransform.l1 _ hg
  refine ⟨U, inverseFourierDual V, hu, ⟨V, Or.inl (Or.inl ⟨ha, _, hF, hv⟩), rfl⟩, ?_⟩
  rw [((coordinates (H := H)).2 e).2.1 f |>.2.2.2 a]
  exact hG

private theorem conjugate (e : E n ≃ₗᵢ[ℝ] H) :
    (fun f : E n → ℂ => Expected.fiberFourier (f ∘ e.symm) ∘ e) = @AN19.fourier n ∧
    (fun f : E n → ℂ => Expected.fiberInverse (f ∘ e.symm) ∘ e) = @inverseFourier n := by
  have h (f : E n → ℂ) := transforms e (f ∘ e.symm)
  have cancel (f : E n → ℂ) : (f ∘ ⇑e.symm) ∘ ⇑e = f := funext fun x => by simp
  simp only [cancel] at h
  exact ⟨funext fun f => (h f).1.symm, funext fun f => (h f).2.symm⟩

theorem scaling : Expected.scaling := by
  intro H _ _ _ _ _ n e
  rw [(conjugate e).1, (conjugate e).2]
  exact FourierScale.scaling (n := n)

theorem zeroDim : Expected.zeroDim := by
  intro H _ _ _ _ _ e
  rw [(conjugate e).1, (conjugate e).2]
  exact FourierScale.zeroDim

theorem l1 : Expected.l1 := by
  intro H _ _ _ _ _ n e
  rw [(conjugate e).1, (conjugate e).2]
  exact FourierScale.l1 (n := n)

theorem schwartz : Expected.schwartz := by
  intro H _ _ _ _ _ n e
  rw [(conjugate e).1, (conjugate e).2]
  exact FourierScale.schwartz (n := n)

theorem plancherel : Expected.plancherel := by
  intro H _ _ _ _ _ n e
  rw [(conjugate e).1, (conjugate e).2]
  exact FourierScale.plancherel n

theorem realCoordinates : Expected.realCoordinates := by
  intro H _ _ _ _ _ e
  rw [(conjugate e).1, (conjugate e).2]
  exact FourierScale.realCoordinates

theorem productCoordinates : Expected.productCoordinates := by
  intro H _ _ _ _ _ m n e
  rw [(conjugate e).1, (conjugate e).2]
  exact FourierScale.productCoordinates m n

end JointExpansions.AN16.OffsetFilter
