import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SpectralType
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.OrbitDensity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CharacterOrbits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.IidErgodicProduct
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace

namespace ComplexShiftLimits.SpectralType
noncomputable section

set_option maxHeartbeats 900000

open SpectralTypeSpec OrbitDensitySpec
open SpectralDataSpec (circleMoment shiftPower)

private theorem integrable_sq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (g : Lp ℂ 2 ν) : Integrable (fun x => ‖g x‖ ^ 2) ν := by
  have htwo : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  apply memLp_one_iff_integrable.mp
  simpa only [MemLp, htwo, Real.rpow_natCast] using L2.eLpNorm_rpow_two_norm_lt_top g

theorem multiplierMeasure : multiplierMeasureStatement := by
  intro X _ ν g m hm
  let w := fun x => ENNReal.ofReal (‖g x‖ ^ 2)
  letI : IsFiniteMeasure (ν.withDensity w) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq g)
      (ae_of_all _ (fun x => sq_nonneg ‖g x‖))]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨(ν.withDensity w).map m, inferInstance⟩, rfl, fun n => ?_⟩
  have hn : Measurable (fun z : Circle => (z : ℂ) ^ n) := (monomial n).continuous.measurable
  change (∫ z : Circle, (z : ℂ) ^ n ∂(ν.withDensity w).map m) = _
  rw [integral_map hm.aemeasurable hn.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀]
  · apply integral_congr_ae
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]
    congr 1
    change _ = g x * (starRingEnd ℂ) (g x)
    rw [Complex.mul_conj', Complex.ofReal_pow]
  · exact (integrable_sq g).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private theorem haar_map_multiplier (c : Circle) (b : ℤ) (hb : b ≠ 0) :
    SpectralTypeSpec.haar.map (fun t => c * t ^ b) = SpectralTypeSpec.haar := by
  letI : NeZero b := ⟨hb⟩
  let f : Circle →* Circle := zpowGroupHom b
  have hf : Continuous f := continuous_zpow b
  have hs : Function.Surjective f :=
    (Circle.isQuotientCoveringMap_zpow b).toIsQuotientMap.surjective
  letI : IsProbabilityMeasure (Measure.haarMeasure (⊤ : PositiveCompacts Circle)) :=
    ⟨Measure.haarMeasure_self⟩
  change (Measure.haarMeasure (⊤ : PositiveCompacts Circle)).map (fun t => c * t ^ b) = _
  have hm : (Measure.haarMeasure (⊤ : PositiveCompacts Circle)).map f = Measure.haarMeasure (⊤ : PositiveCompacts Circle) := by
    letI := Measure.isHaarMeasure_map_of_isFiniteMeasure (Measure.haarMeasure (⊤ : PositiveCompacts Circle)) f hf hs
    letI := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable
      (μ := Measure.haarMeasure (⊤ : PositiveCompacts Circle))).2 inferInstance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  rw [show (fun t : Circle => c * t ^ b) = (c * ·) ∘ f from rfl,
    ← Measure.map_map (measurable_const_mul c) hf.measurable, hm]
  exact (measurePreserving_mul_left (Measure.haarMeasure (⊤ : PositiveCompacts Circle)) c).map_eq

theorem scalarMultiplierType : scalarMultiplierTypeStatement := by
  intro ν g c b σ hσ
  constructor
  · rintro rfl
    refine ⟨{c}, Set.countable_singleton _, ?_⟩
    rw [hσ, Measure.map_apply (by fun_prop) ((measurableSet_singleton c).compl)]
    simp
  · intro hb hν
    have hf : Measurable (fun t : Circle => c * t ^ b) :=
      (continuous_const.mul (continuous_zpow b)).measurable
    rw [hσ, ← haar_map_multiplier c b hb]
    exact ((withDensity_absolutelyContinuous _ _).trans hν).map hf

private theorem measurePreserving_observed_shift {X E : Type*}
    [MeasurableSpace X] [MeasurableSpace E]
    {μ : Measure X} {ρ : Measure (ShiftSpec.Path E)}
    {S : X → X} {observe : X → ShiftSpec.Path E}
    (h : MeasurePreserving observe μ ρ)
    (heq : observe ∘ S =ᵐ[μ] ShiftSpec.shift ∘ observe)
    (hS : MeasurePreserving S μ μ) : MeasurePreserving ShiftSpec.shift ρ ρ := by
  have hm : Measurable (ShiftSpec.shift : ShiftSpec.Path E → ShiftSpec.Path E) :=
    Measurable.of_eval fun i => measurable_pi_apply (i + 1)
  refine ⟨hm, ?_⟩
  rw [← h.map_eq, Measure.map_map hm h.measurable, ← Measure.map_congr heq,
    ← Measure.map_map h.measurable hS.measurable, hS.map_eq]

private theorem shiftPower_preserves {E : Type*} [MeasurableSpace E]
    {ρ : Measure (ShiftSpec.Path E)} (h : MeasurePreserving ShiftSpec.shift ρ ρ) (n : ℤ) :
    MeasurePreserving (shiftPower n) ρ ρ := by
  let e : ShiftSpec.Path E ≃ᵐ ShiftSpec.Path E := {
    toFun := ShiftSpec.shift
    invFun := shiftPower (-1)
    left_inv := by intro x; funext i; exact congrArg x (by change i + -1 + 1 = i; omega)
    right_inv := by intro x; funext i; exact congrArg x (by change i + 1 + -1 = i; omega)
    measurable_toFun := h.measurable
    measurable_invFun := Measurable.of_eval fun i => measurable_pi_apply (i + -1) }
  have hm : MeasurePreserving e ρ ρ := h
  have hneg : MeasurePreserving (shiftPower (-1)) ρ ρ := hm.symm
  induction n using Int.induction_on with
  | zero =>
    rw [show (shiftPower 0 : ShiftSpec.Path E → _) = id by funext x i; simp [shiftPower]]
    exact MeasurePreserving.id ρ
  | succ n ih =>
    convert ih.comp h using 1
    funext x i
    change x (i + ((n : ℤ) + 1)) = x ((i + (n : ℤ)) + 1)
    rw [add_assoc]
  | pred n ih =>
    convert ih.comp hneg using 1
    funext x i
    change x (i + (-(n : ℤ) - 1)) = x ((i + -(n : ℤ)) + -1)
    rw [add_assoc, sub_eq_add_neg]

theorem observedRestriction : observedRestrictionStatement := by
  intro X E _ _ μ ρ S observe h heq hS U hU F σ
  let hρ := measurePreserving_observed_shift h heq hS
  let J := Lp.compMeasurePreservingₗᵢ ℂ observe h (E := ℂ) (p := 2)
  let G (n : ℤ) := Lp.compMeasurePreserving (shiftPower n) (shiftPower_preserves hρ n) F
  have hzero : G 0 = F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving F (shiftPower_preserves hρ 0)] with x hx
    change G 0 x = F (shiftPower 0 x) at hx
    have he : shiftPower 0 x = x := by funext i; simp [shiftPower]
    exact hx.trans (congrArg F he)
  have hG (n : ℤ) : U (J (G n)) = J (G (n + 1)) := by
    apply Lp.ext
    have hUae : U (J (G n)) =ᵐ[μ] fun x => J (G n) (S x) := by
      change U.toLinearIsometry (J (G n)) =ᵐ[μ] _
      rw [hU]
      exact Lp.coeFn_compMeasurePreserving _ hS
    filter_upwards [hUae, hS.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving (G n) h),
      Lp.coeFn_compMeasurePreserving (G (n + 1)) h, heq,
      (hρ.comp h).quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving F (shiftPower_preserves hρ n)),
      h.quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving F (shiftPower_preserves hρ (n + 1)))]
      with x h1 h2 h3 h4 h5 h6
    change observe (S x) = ShiftSpec.shift (observe x) at h4
    change J (G n) (S x) = G n (observe (S x)) at h2
    change J (G (n + 1)) x = G (n + 1) (observe x) at h3
    change G n (ShiftSpec.shift (observe x)) = F (shiftPower n (ShiftSpec.shift (observe x))) at h5
    change G (n + 1) (observe x) = F (shiftPower (n + 1) (observe x)) at h6
    rw [h1, h2, h3, h4, h5, h6]
    congr 1
    funext i
    change observe x (i + n + 1) = observe x (i + (n + 1))
    rw [add_assoc]
  have hp (n : ℤ) : (U ^ n) (J F) = J (G n) := by
    induction n using Int.induction_on with
    | zero => simp [hzero]
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add U, zpow_one]
      change U ((U ^ (n : ℤ)) (J F)) = _
      rw [ih, hG, add_comm (n : ℤ) 1]
    | pred n ih =>
      apply U.injective
      rw [hG, sub_add_cancel, ← ih]
      change (U * U ^ (-(n : ℤ) - 1)) (J F) = _
      have he : U * U ^ (-(n : ℤ) - 1) = U ^ (-(n : ℤ)) := by
        calc
          _ = U ^ (1 : ℤ) * U ^ (-(n : ℤ) - 1) := by rw [zpow_one]
          _ = _ := by rw [← zpow_add]; congr 1; omega
      rw [he]
  have hm (n : ℤ) : inner ℂ (J F) ((U ^ n) (J F)) =
      ∫ x, F (shiftPower n x) * star (F x) ∂ρ := by
    rw [hp, J.inner_map_map, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving F (shiftPower_preserves hρ n)] with x hx
    rw [RCLike.inner_apply]
    change G n x = F (shiftPower n x) at hx
    rw [hx]
    rfl
  change (∀ n, circleMoment σ n = inner ℂ (J F) ((U ^ n) (J F))) ↔ _
  simp_rw [hm]
  rfl

private theorem mixed_of_point {σ : FiniteMeasure Circle} (h : PurePoint σ) : Mixed σ :=
  ⟨σ, 0, h, by simp, by simp⟩

private theorem mixed_of_ac {σ : FiniteMeasure Circle}
    (h : (σ : Measure Circle) ≪ SpectralTypeSpec.haar) : Mixed σ :=
  ⟨0, σ, ⟨∅, Set.countable_empty, by simp⟩, h, by simp⟩

private theorem mixed_sum {ι : Type*} [Countable ι] {σ : ι → FiniteMeasure Circle}
    (h : ∀ i, Mixed (σ i)) {τ : FiniteMeasure Circle}
    (hτ : (τ : Measure Circle) = Measure.sum (fun i => (σ i : Measure Circle))) :
    Mixed τ := by
  classical
  choose p a hp ha hσ using h
  choose s hs hps using hp
  let P := Measure.sum (fun i => (p i : Measure Circle))
  let A := Measure.sum (fun i => (a i : Measure Circle))
  have he : (τ : Measure Circle) = P + A := by
    ext t ht
    simp only [hτ, Measure.add_apply, Measure.sum_apply _ ht, hσ, P, A]
    exact ENNReal.tsum_add
  have hP : P ≤ τ := by rw [he]; exact Measure.le_add_right le_rfl
  have hA : A ≤ τ := by rw [he, add_comm]; exact Measure.le_add_right le_rfl
  letI : IsFiniteMeasure P := isFiniteMeasure_of_le _ hP
  letI : IsFiniteMeasure A := isFiniteMeasure_of_le _ hA
  refine ⟨⟨P, inferInstance⟩, ⟨A, inferInstance⟩, ?_, ?_, he⟩
  · refine ⟨⋃ i, s i, Set.countable_iUnion hs, ?_⟩
    change P _ = 0
    rw [Measure.sum_apply_eq_zero]
    intro i
    exact measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_iUnion s i)) (hps i)
  · intro t ht
    exact Measure.sum_apply_eq_zero.mpr fun i => ha i ht

private def orbitSetoid {ι : Type*} (e : Equiv.Perm ι) : Setoid ι where
  r i j := ∃ n : ℤ, (e ^ n) i = j
  iseqv := {
    refl i := ⟨0, by simp⟩
    symm := by
      rintro i j ⟨n, rfl⟩
      exact ⟨-n, by rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
    trans := by
      rintro i j k ⟨n, rfl⟩ ⟨m, rfl⟩
      exact ⟨m + n, by rw [zpow_add, Equiv.Perm.mul_apply]⟩ }

private theorem orbitSpectralType {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Countable ι]
    (U : H ≃ₗᵢ[ℂ] H) (V : ι → ClosedSubmodule ℂ H) (e : Equiv.Perm ι)
    (ho : ∀ i j, i ≠ j → (V i : Submodule ℂ H) ≤ (V j : Submodule ℂ H)ᗮ)
    (hd : (⨆ i, V i) = ⊤)
    (hU : ∀ i (n : ℤ) (x : H), (U ^ n) x ∈ V ((e ^ n) i) ↔ x ∈ V i)
    (hinf : ∀ i, e i ≠ i → Function.Injective (fun n : ℤ => (e ^ n) i))
    (hfix : ∀ i, e i = i → ∀ x ∈ V i, ∃ σ : FiniteMeasure Circle, Mixed σ ∧
      IsUnitarySpectralMeasure U x σ) :
    UnitaryMixed U := by
  classical
  let Q := Quotient (orbitSetoid e)
  let r : Q → ι := Quotient.out
  have hr (q : Q) : Quotient.mk (orbitSetoid e) (r q) = q := Quotient.out_eq q
  let W (q : Q) : ClosedSubmodule ℂ H :=
    ⨆ n : ℤ, V ((e ^ n) (r q))
  have hW₀ (q : Q) (n : ℤ) : V ((e ^ n) (r q)) ≤ W q :=
    le_iSup (fun n : ℤ => V ((e ^ n) (r q))) n
  have hdistinct {q p : Q} (h : q ≠ p) (n m : ℤ) :
      (e ^ n) (r q) ≠ (e ^ m) (r p) := by
    intro he
    apply h
    rw [← hr q, ← hr p]
    calc
      _ = Quotient.mk (orbitSetoid e) ((e ^ n) (r q)) := @Quotient.sound _ (orbitSetoid e) _ _ ⟨n, rfl⟩
      _ = Quotient.mk (orbitSetoid e) ((e ^ m) (r p)) := by rw [he]
      _ = _ := (@Quotient.sound _ (orbitSetoid e) _ _ ⟨m, rfl⟩).symm
  have hWOrtho : ∀ q p : Q, q ≠ p → W q ≤ (W p)ᗮ := by
    intro q p h
    rw [show (W p)ᗮ = ⨅ m : ℤ, (V ((e ^ m) (r p)))ᗮ from
      (ClosedSubmodule.iInf_orthogonal _).symm]
    refine le_iInf fun m => iSup_le fun n => ?_
    exact ho _ _ (hdistinct h n m)
  have hWTotal : (⨆ q : Q, W q) = ⊤ := by
    rw [eq_top_iff, ← hd]
    apply iSup_le
    intro i
    let q : Q := Quotient.mk (orbitSetoid e) i
    obtain ⟨n, hn⟩ := Quotient.exact (hr q)
    exact (show V i ≤ W q from hn ▸ hW₀ q n).trans (le_iSup W q)
  have hWInv (q : Q) (n : ℤ) (x : H) (hx : x ∈ W q) : (U ^ n) x ∈ W q := by
    let K : ClosedSubmodule ℂ H := {
      toSubmodule := (W q : Submodule ℂ H).comap (U ^ n).toLinearEquiv.toLinearMap
      isClosed' := (W q).isClosed.preimage (U ^ n).continuous }
    suffices W q ≤ K from this hx
    apply iSup_le
    intro m y hy
    apply hW₀ q (n + m)
    rw [zpow_add, Equiv.Perm.mul_apply]
    exact (hU _ _ _).2 hy
  have hsum (q : Q) (x : W q) :
      ∃ σ : FiniteMeasure Circle, Mixed σ ∧ IsUnitarySpectralMeasure U (x : H) σ := by
    by_cases hf : e (r q) = r q
    · have he (n : ℤ) : (e ^ n) (r q) = r q := by
        apply zpow_induction_left (g := e) (P := fun a => a (r q) = r q)
        · rfl
        · intro g hg
          simpa only [Equiv.Perm.mul_apply, hg] using hf
        · intro g hg
          rw [Equiv.Perm.mul_apply, hg]
          exact e.symm_apply_eq.mpr hf.symm
      have hW : W q = V (r q) := by simp [W, he]
      exact hfix _ hf _ (hW ▸ x.property)
    · let B (n : ℤ) := V ((e ^ n) (r q))
      let I (n : ℤ) := (B n).toSubmodule.subtypeₗᵢ
      have hBo : OrthogonalFamily ℂ (fun n : ℤ => (B n).toSubmodule) I := by
        intro n m hnm v w
        exact Submodule.inner_left_of_mem_orthogonal w.property
          (ho _ _ (fun he => hnm (hinf _ hf he)) v.property)
      letI (n : ℤ) : CompleteSpace (B n).toSubmodule := (B n).isClosed.isComplete.completeSpace_coe
      have hBt : (x : H) ∈ LinearMap.range hBo.linearIsometry.toLinearMap := by
        rw [hBo.range_linearIsometry]
        simp only [I, Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype]
        have hh : (x : H) ∈ (⨆ n, B n).toSubmodule := x.property
        rw [ClosedSubmodule.toSubmodule_iSup] at hh
        exact hh
      obtain ⟨w, hw⟩ := hBt
      let v (n : ℤ) : V (r q) :=
        ⟨(U ^ (-n)) (w n : H), (hU _ n _).1 (by
          rw [show (U ^ n) ((U ^ (-n)) (w n : H)) = (w n : H) by
            rw [← Function.comp_apply (f := ⇑(U ^ _)), ← LinearIsometryEquiv.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero]
            rfl]
          exact (w n).property)⟩
      have hv (n : ℤ) : (U ^ n) (v n : H) = (w n : H) := by
        change (U ^ n) ((U ^ (-n)) (w n : H)) = _
        rw [← Function.comp_apply (f := ⇑(U ^ _)), ← LinearIsometryEquiv.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero]
        rfl
      have hs : Summable (fun n => ‖v n‖ ^ 2) := by
        simpa [v, Real.rpow_natCast] using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp w)
      obtain ⟨y, g, σ, hy, _, _, hσ, hyσ⟩ := OrbitDensity.orbitDensity U
        (V (r q) : Submodule ℂ H) (by
          intro i j hij a b
          exact Submodule.inner_left_of_mem_orthogonal
            ((hU _ _ _).2 b.property)
            (ho _ _ (fun he => hij (hinf _ hf he)) ((hU _ _ _).2 a.property))) v hs
      have hx : HasSum (fun n => (U ^ n) (v n : H)) (x : H) := by
        simp only [hv]
        have hsum' := hBo.hasSum_linearIsometry w
        change hBo.linearIsometry w = (x : H) at hw
        rw [hw] at hsum'
        exact hsum' 
      rw [hy.unique hx] at hyσ
      exact ⟨σ, mixed_of_ac (hσ ▸ withDensity_absolutelyContinuous _ _), hyσ⟩
  have hWo : OrthogonalFamily ℂ (fun q : Q => W q)
      (fun q => (W q : Submodule ℂ H).subtypeₗᵢ) := by
    intro q p hqp x y
    exact Submodule.inner_left_of_mem_orthogonal y.property (hWOrtho q p hqp x.property)
  letI (q : Q) : CompleteSpace (W q).toSubmodule := (W q).isClosed.isComplete.completeSpace_coe
  have htot : ⊤ ≤ (⨆ i, (W i).toSubmodule).topologicalClosure := by
    have hh := ClosedSubmodule.toSubmodule_iSup W
    rw [hWTotal] at hh
    exact (le_of_eq hh)
  let D := IsHilbertSum.mkInternal (fun q => (W q).toSubmodule) hWo htot
  intro F
  let w := D.linearIsometryEquiv F
  have hw : HasSum (fun q => (w q : H)) F := by
    simpa [w] using D.hasSum_linearIsometryEquiv_symm w
  choose σ hσ hm using fun q => hsum q (w q)
  obtain ⟨τ, hτ, hF⟩ := OrbitDensity.spectralMeasureSum U
    (fun q => (W q : Submodule ℂ H))
    (fun q p hqp x y => Submodule.inner_left_of_mem_orthogonal
      y.property (hWOrtho q p hqp x.property))
    (fun q n x => hWInv q n x x.property) F w σ hw hm
  exact ⟨τ, mixed_sum hσ hτ, hF⟩

private theorem equivPow_apply_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U V : H ≃ₗᵢ[ℂ] H) (x : H) : (U * V) x = U (V x) := rfl

private theorem signed_supports {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (e : Equiv.Perm ι) (V : ι → ClosedSubmodule ℂ H)
    (h : ∀ i x, U x ∈ V (e i) ↔ x ∈ V i) :
    ∀ (i : ι) (n : ℤ) (x : H), (U ^ n) x ∈ V ((e ^ n) i) ↔ x ∈ V i := by
  intro i n x
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega,
      zpow_add U, zpow_add e, zpow_one, zpow_one, equivPow_apply_mul,
      Equiv.Perm.mul_apply, h, ih]
  | pred n ih =>
    have hi (i : ι) (x : H) : U⁻¹ x ∈ V (e⁻¹ i) ↔ x ∈ V i := by
      simpa using (h (e⁻¹ i) (U⁻¹ x)).symm
    rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega,
      zpow_add U, zpow_add e, zpow_neg_one, zpow_neg_one, equivPow_apply_mul,
      Equiv.Perm.mul_apply, hi, ih]

private def closedRange {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℂ H] (J : G →ₗᵢ[ℂ] H) :
    ClosedSubmodule ℂ H :=
  ⟨LinearMap.range J.toLinearMap, J.isometry.isClosedEmbedding.isClosed_range⟩

private theorem mpEquiv_surjective {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (e : X ≃ᵐ X) (h : MeasurePreserving e μ μ) :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ ℂ e h (p := 2) (E := ℂ)) := by
  intro F
  refine ⟨Lp.compMeasurePreserving e.symm h.symm F, ?_⟩
  change Lp.compMeasurePreserving e h (Lp.compMeasurePreserving e.symm h.symm F) = F
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving F (h.symm.comp h)] with x hx
  simpa [Function.comp_def] using hx

private theorem commute_zpow {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (U : H ≃ₗᵢ[ℂ] H) (V : G ≃ₗᵢ[ℂ] G) (J : G → H)
    (h : ∀ x, U (J x) = J (V x)) :
    ∀ (n : ℤ) (x : G), (U ^ n) (J x) = J ((V ^ n) x) := by
  intro n x
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega,
      zpow_add U, zpow_add V, zpow_one, zpow_one,
      equivPow_apply_mul, equivPow_apply_mul, ih, h]
  | pred n ih =>
    have hi (x : G) : U⁻¹ (J x) = J (V⁻¹ x) := by
      apply U.injective
      rw [h]
      simp
    rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega,
      zpow_add U, zpow_add V, zpow_neg_one, zpow_neg_one,
      equivPow_apply_mul, equivPow_apply_mul, ih, hi]

open CharacterOrbitsSpec in
private theorem multiplier_zpow_ae {d : ResidueFourierSpec.Depth} {m : ℕ} {k : Fin m → ℕ}
    {ν : Measure (Top (m := m))} [IsProbabilityMeasure ν] (v : Mode d k)
    (g : Lp ℂ 2 ν) (n : ℤ) :
    (((CharacterOrbits.multiplierIsometry ν v) ^ n) g : Top (m := m) → ℂ) =ᵐ[ν]
      fun T => (multiplier T v : ℂ) ^ n * g T := by
  let U := CharacterOrbits.multiplierIsometry ν v
  have hU (f : Lp ℂ 2 ν) : (U f : Top (m := m) → ℂ) =ᵐ[ν]
      fun T => (multiplier T v : ℂ) * f T := CharacterOrbits.multiplierIsometry_ae v f
  have hi (f : Lp ℂ 2 ν) : (U⁻¹ f : Top (m := m) → ℂ) =ᵐ[ν]
      fun T => (multiplier T v : ℂ)⁻¹ * f T := by
    filter_upwards [hU (U⁻¹ f)] with T ht
    have he : U (U⁻¹ f) = f := U.apply_symm_apply f
    rw [he] at ht
    rw [ht, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
  change ((U ^ n) g : Top (m := m) → ℂ) =ᵐ[ν] _
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add U, zpow_one, equivPow_apply_mul]
    filter_upwards [hU ((U ^ (n : ℤ)) g), ih] with T ht hn
    rw [ht, hn, ← mul_assoc, ← zpow_one_add₀ (Circle.coe_ne_zero _)]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega,
      zpow_add U, zpow_neg_one, equivPow_apply_mul]
    filter_upwards [hi ((U ^ (-(n : ℤ))) g), ih] with T ht hn
    rw [ht, hn, ← mul_assoc, zpow_add₀ (Circle.coe_ne_zero _), zpow_neg_one]

open CharacterOrbitsSpec in
private theorem randomBackgroundCore (d : ResidueFourierSpec.Depth) (k : ℕ)
    (ν : Measure (Top (m := 1))) [IsProbabilityMeasure ν]
    (htop : (0 < k → ν.map (fun t => t 0) ≪ SpectralTypeSpec.haar) ∨
      ∃ t, ν = Measure.dirac t) :
    RealizationMixed (randomMeasure d (m := 1) (fun _ => k) ν) randomShift := by
  classical
  let k' : Fin 1 → ℕ := fun _ => k
  let μ := randomMeasure d k' ν
  let e := CharacterOrbits.modePermutation d k'
  obtain ⟨h, J, _, hJ, hass, hstep⟩ := CharacterOrbits.randomOrbits d 1 k' ν
  let V (i : Mode d k') := closedRange (J i)
  let L := Lp.compMeasurePreservingₗᵢ ℂ randomShift h (E := ℂ) (p := 2)
  let M := CharacterOrbits.multiplierIsometry (d := d) (k := k') ν
  have hL (i) (g) : L (J i g) = J (e i) (M i g) := by
    obtain ⟨g', hg', he⟩ := hstep i g
    have hh : g' = M i g := Lp.ext (hg'.trans (CharacterOrbits.multiplierIsometry_ae i g).symm)
    exact hh ▸ he
  have hmap (i) : (V i : Submodule ℂ _).map L.toLinearMap = V (e i) := by
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨M i g, (hL i g).symm⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨g', rfl⟩ := (M i).surjective g
      exact ⟨J i g', ⟨g', rfl⟩, hL i g'⟩
  have hd : (⨆ i, V i) = ⊤ := by
    rw [eq_top_iff]
    intro F _
    obtain ⟨g, _, hs, _⟩ := hass F
    exact (⨆ i, V i).isClosed.mem_of_tendsto hs
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ =>
        (le_iSup V i) (show J i (g i) ∈ V i from ⟨g i, rfl⟩))
  have hLs : Function.Surjective L := by
    change Function.Surjective L.toLinearMap
    apply LinearMap.range_eq_top.mp
    have hle (i) : V i ≤ closedRange L := by
      rw [← e.apply_symm_apply i]
      change (V (e (e.symm i))).toSubmodule ≤ LinearMap.range L.toLinearMap
      rw [← hmap]
      rintro x ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
    have hfull : closedRange L = ⊤ := top_unique (hd ▸ iSup_le hle)
    exact congrArg ClosedSubmodule.toSubmodule hfull
  let U := LinearIsometryEquiv.ofSurjective L hLs
  have ho (i j) (hij : i ≠ j) : (V i : Submodule ℂ _) ≤ (V j).toSubmoduleᗮ := by
    rintro _ ⟨g, rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨f, rfl⟩
    exact hJ hij.symm f g
  have hU := signed_supports U e V (fun i x => by
    change L x ∈ (V (e i)).toSubmodule ↔ x ∈ (V i).toSubmodule
    rw [← hmap]
    exact ⟨fun ⟨y, hy, he⟩ => L.injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩)
  letI : Countable (ResidueFourierSpec.Character d) := (ResidueFourier.fourierBasis d).1
  refine ⟨h, U, rfl, orbitSpectralType U V e ho hd hU ?_ ?_⟩
  · intro i hi
    apply CharacterOrbits.integerOrbitInjective
    intro hpen
    exact hi (Prod.ext rfl ((CharacterOrbits.exponentOrbits 1 k').2 i.2 |>.1.mp hpen))
  · rintro i hf _ ⟨g, rfl⟩
    have hcomm (f) : U (J i f) = J i (M i f) := by
      change L (J i f) = _
      rw [hL, hf]
    have hmeas : Measurable (fun T => multiplier T i) :=
      (continuous_const.mul (continuous_finsetProd _ fun j _ => (continuous_apply j).zpow _)).measurable
    obtain ⟨σ, hσ, hm⟩ := multiplierMeasure g hmeas
    refine ⟨σ, ?_, fun n => ?_⟩
    · let b := penultimateExponent i.2 (0 : Fin 1)
      let c := i.1.val (ResidueFourierSpec.allOnes d)
      have he : (fun T => multiplier T i) = (fun t : Circle => c * t ^ b) ∘ (fun T => T 0) := by
        funext T
        simp [multiplier, c, b, Fin.prod_univ_one]
      rcases htop with hac | ⟨t, ht⟩
      · by_cases hb : b = 0
        · apply mixed_of_point
          refine ⟨{c}, Set.countable_singleton _, ?_⟩
          rw [hσ, he, Measure.map_apply (by fun_prop) ((measurableSet_singleton c).compl)]
          simp [hb, Function.comp_def]
        · have hk : 0 < k := by
            by_contra! hn
            have hzero : k = 0 := by omega
            exact hb (by simp [b, penultimateExponent, k', hzero])
          apply mixed_of_ac
          rw [hσ, he, ← Measure.map_map (by fun_prop) (by fun_prop),
            ← haar_map_multiplier c b hb]
          exact (((withDensity_absolutelyContinuous _ _).map (measurable_pi_apply 0)).trans
            (hac hk)).map (by fun_prop)
      · apply mixed_of_point
        refine ⟨{multiplier t i}, Set.countable_singleton _, ?_⟩
        rw [hσ, Measure.map_apply hmeas (measurableSet_singleton _).compl]
        apply withDensity_absolutelyContinuous
        rw [ht, Measure.dirac_apply' _ ((measurableSet_singleton _).compl.preimage hmeas)]
        simp
    · change circleMoment σ n = inner ℂ (J i g) ((U ^ n) (J i g))
      rw [commute_zpow U (M i) (J i) hcomm n g, (J i).inner_map_map, L2.inner_def, hm]
      apply integral_congr_ae
      filter_upwards [multiplier_zpow_ae i g n] with T ht
      rw [RCLike.inner_apply, ht]
      change _ = (multiplier T i : ℂ) ^ n * g T * star (g T)
      rw [mul_assoc]

theorem randomBackground : randomBackgroundStatement := by
  intro d k ν _ h
  exact randomBackgroundCore d k ν (Or.inl h)

private theorem pullback_commutes {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {S : X → X} {T : Y → Y} {f : X → Y}
    (hS : MeasurePreserving S μ μ) (hT : MeasurePreserving T ν ν)
    (hf : MeasurePreserving f μ ν) (he : f ∘ S =ᵐ[μ] T ∘ f)
    (g : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving S hS (Lp.compMeasurePreserving f hf g) =
      Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving T hT g) := by
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving g (hf.comp hS),
    Lp.coeFn_compMeasurePreserving g (hT.comp hf), he] with x hx hy hz
  rw [hx, hy]
  exact congrArg g hz

private theorem pullback_spectral {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (U : H ≃ₗᵢ[ℂ] H) (V : G ≃ₗᵢ[ℂ] G) (J : G →ₗᵢ[ℂ] H)
    (h : ∀ x, U (J x) = J (V x)) (g : G) (σ : FiniteMeasure Circle) :
    IsUnitarySpectralMeasure U (J g) σ ↔ IsUnitarySpectralMeasure V g σ := by
  unfold IsUnitarySpectralMeasure
  simp_rw [commute_zpow U V J h, J.inner_map_map]

theorem frozenBackground : frozenBackgroundStatement := by
  intro d k t
  let T : Fin 1 → Circle := fun _ => t
  let k' : Fin 1 → ℕ := fun _ => k
  let μ := CharacterOrbitsSpec.backgroundMeasure d k'
  let ν := Measure.dirac T
  letI : IsProbabilityMeasure μ := by
    unfold μ CharacterOrbitsSpec.backgroundMeasure
    infer_instance
  obtain ⟨h, e, he⟩ := CharacterOrbits.stationary d 1 k' T
  obtain ⟨hR, R, hR', hspec⟩ := randomBackgroundCore d k ν (Or.inr ⟨T, rfl⟩)
  have hf : MeasurePreserving (Prod.snd : (Fin 1 → Circle) × _ → _) 
      (CharacterOrbitsSpec.randomMeasure d k' ν) μ := measurePreserving_snd
  let J := Lp.compMeasurePreservingₗᵢ ℂ _ hf (E := ℂ) (p := 2)
  let U := LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ _ h (E := ℂ) (p := 2)) (by
      have heh : MeasurePreserving e μ μ := he.symm ▸ h
      simpa only [he] using mpEquiv_surjective e heh)
  have hconj (g : Lp ℂ 2 μ) : R (J g) = J (U g) := by
    change R.toLinearIsometry (J g) = _
    rw [hR']
    apply pullback_commutes hR h hf
    have hh : ∀ᵐ p : (Fin 1 → Circle) × CharacterOrbitsSpec.Background d k'
        ∂(CharacterOrbitsSpec.randomMeasure d k' ν), p.1 = T :=
      (measurePreserving_fst (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        (by change ∀ᵐ x ∂Measure.dirac T, x = T; rw [ae_dirac_eq]; rfl)
    filter_upwards [hh] with p hp
    change CharacterOrbitsSpec.backgroundShift p.1 p.2 = CharacterOrbitsSpec.backgroundShift T p.2
    rw [hp]
  refine ⟨h, U, rfl, fun g => ?_⟩
  obtain ⟨σ, hm, hs⟩ := hspec (J g)
  exact ⟨σ, hm, (pullback_spectral R U J hconj g σ).1 hs⟩

private def supportTranslate (n : ℤ) (s : Finset ℤ) : Finset ℤ :=
  s.map (Equiv.addRight n).toEmbedding

private theorem supportTranslate_add (m n : ℤ) (s : Finset ℤ) :
    supportTranslate m (supportTranslate n s) = supportTranslate (m + n) s := by
  unfold supportTranslate
  rw [Finset.map_map]
  congr 1
  ext j
  simp [add_comm m n, add_assoc]

private def supportPermutation : Equiv.Perm (Finset ℤ) where
  toFun := supportTranslate 1
  invFun := supportTranslate (-1)
  left_inv s := by
    rw [supportTranslate_add, neg_add_cancel]
    simp [supportTranslate, show Equiv.addRight (0 : ℤ) = Equiv.refl ℤ by ext; simp]
  right_inv s := by
    rw [supportTranslate_add, add_neg_cancel]
    simp [supportTranslate, show Equiv.addRight (0 : ℤ) = Equiv.refl ℤ by ext; simp]

private theorem supportPermutation_zpow (n : ℤ) (s : Finset ℤ) :
    (supportPermutation ^ n) s = supportTranslate n s := by
  induction n using Int.induction_on with
  | zero => simp [supportTranslate, show Equiv.addRight (0 : ℤ) = Equiv.refl ℤ by ext; simp]
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    exact supportTranslate_add _ _ _
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    exact supportTranslate_add _ _ _

open IidErgodicProduct.Specs in
theorem iidExtension : iidExtensionStatement := by
  classical
  intro X A _ _ μ ν _ _ S e he hmix
  obtain ⟨hS, V, hV, hmix⟩ := hmix
  let h := IidErgodicProduct.preserves hS (ν := ν)
  let E' : (ℤ → A) ≃ᵐ (ℤ → A) := {
    toFun := fun v h => v (h + 1)
    invFun := fun v h => v (h - 1)
    left_inv := by intro v; funext h; simp
    right_inv := by intro v; funext h; simp
    measurable_toFun := Measurable.of_eval fun h => measurable_pi_apply (h + 1)
    measurable_invFun := Measurable.of_eval fun h => measurable_pi_apply (h - 1) }
  let E : (X × (ℤ → A)) ≃ᵐ (X × (ℤ → A)) := e.prodCongr E'
  have hE : ⇑E = IidErgodicProduct.Specs.shift S := by
    funext x
    exact Prod.ext (congrFun he _) rfl
  let L := Lp.compMeasurePreservingₗᵢ ℂ (IidErgodicProduct.Specs.shift S) h (E := ℂ) (p := 2)
  let U := LinearIsometryEquiv.ofSurjective L (by
    have hEp : MeasurePreserving E (law μ ν) (law μ ν) := hE.symm ▸ h
    simpa only [L, hE] using mpEquiv_surjective E hEp)
  let W := support μ ν
  have ho (i j : Finset ℤ) (hij : i ≠ j) : (W i : Submodule ℂ _) ≤ (W j).toSubmoduleᗮ := by
    exact IidErgodicProduct.orthogonalSupports μ ν hij
  obtain ⟨hd, _, hbase⟩ := IidErgodicProduct.supportDecomposition μ ν
  have hR : MeasurePreserving e.symm μ μ := (show MeasurePreserving e μ μ from he.symm ▸ hS).symm
  have hRS : e.symm ∘ S =ᵐ[μ] id := by rw [← he]; exact ae_of_all _ e.symm_apply_apply
  have hm := IidErgodicProduct.shiftSupports hS hR hRS h
  have hus := signed_supports U supportPermutation W (fun i x => by
    change L x ∈ (W (supportTranslate 1 i)).toSubmodule ↔ x ∈ W i
    have hmi : (W i).toSubmodule.map L.toLinearMap = (W (supportTranslate 1 i)).toSubmodule := hm i
    rw [← hmi]
    exact ⟨fun ⟨y, hy, he⟩ => L.injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩)
  refine ⟨h, U, rfl, orbitSpectralType U W supportPermutation ho hd hus ?_ ?_⟩
  · intro i hi
    have hn : i.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun h => hi (h ▸ rfl))
    simpa only [supportPermutation_zpow, supportTranslate] using IidErgodicProduct.supportOrbitInjective hn
  · intro i hi x hx
    have hi' : i = ∅ := by
      by_contra hn
      have hh := IidErgodicProduct.supportOrbitInjective (Finset.nonempty_iff_ne_empty.2 hn)
      have he : supportTranslate 1 i = supportTranslate 0 i := by
        change supportPermutation i = _
        rw [show supportTranslate 0 i = i from (supportPermutation_zpow 0 i).symm.trans rfl]
        exact hi
      exact one_ne_zero (hh he)
    subst i
    obtain ⟨g, hg⟩ := (hbase x).1 hx
    let hfst : MeasurePreserving (Prod.fst : X × (ℤ → A) → X) (law μ ν) μ :=
      measurePreserving_fst
    let J := Lp.compMeasurePreservingₗᵢ ℂ _ hfst (E := ℂ) (p := 2)
    have heq : x = J g := Lp.ext (hg.trans (Lp.coeFn_compMeasurePreserving g hfst).symm)
    have hc (g) : U (J g) = J (V g) := by
      change L (J g) = J (V.toLinearIsometry g)
      rw [hV]
      exact pullback_commutes h hS hfst (ae_of_all _ fun _ => rfl) g
    obtain ⟨σ, ha, hg⟩ := hmix g
    exact ⟨σ, ha, heq ▸ (pullback_spectral U V J hc g σ).2 hg⟩

private theorem observeMixed {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {μ : Measure X} {ρ : Measure (ShiftSpec.Path E)} {S : X → X}
    {f : X → ShiftSpec.Path E} (hf : MeasurePreserving f μ ρ)
    (he : f ∘ S = ShiftSpec.shift ∘ f)
    (h : RealizationMixed μ S) : ObservedMixed ρ := by
  obtain ⟨hS, U, hU, hmix⟩ := h
  intro F
  obtain ⟨σ, hm, hs⟩ := hmix (Lp.compMeasurePreserving f hf F)
  exact ⟨σ, hm, (observedRestriction f hf (ae_of_all _ (congrFun he)) hS U hU F σ).1 hs⟩

open private continuous_lowerShift from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CharacterOrbits
open private measurable_maskedSite measurable_scaleMasked from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private sampleKernel_apply from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
open ProbabilityTheory
private theorem randomShiftEquiv (d : ResidueFourierSpec.Depth) (k : Fin 1 → ℕ) :
    ∃ e : (CharacterOrbitsSpec.Top (m := 1) × CharacterOrbitsSpec.Background d k) ≃ᵐ _,
      ⇑e = CharacterOrbitsSpec.randomShift := by
  classical
  let S := CharacterOrbitsSpec.randomShift (d := d) (k := k)
  have hs (t : Fin 1 → Circle) :
      Function.Bijective (CharacterOrbitsSpec.backgroundShift (d := d) (k := k) t) := by
    obtain ⟨_, e, he⟩ := CharacterOrbits.stationary d 1 k t
    rw [← he]
    exact e.bijective
  have hbij : Function.Bijective S := by
    constructor
    · rintro ⟨t,x⟩ ⟨s,y⟩ hxy
      have hts : t = s := congrArg Prod.fst hxy
      subst s
      exact Prod.ext rfl ((hs t).1 (congrArg Prod.snd hxy))
    · rintro ⟨t,x⟩
      obtain ⟨y, hy⟩ := (hs t).2 x
      exact ⟨(t,y), Prod.ext rfl hy⟩
  have hc : Continuous S := by
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd |>.add continuous_const).prodMk
      (continuous_lowerShift.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  let e := (Equiv.ofBijective S hbij).toHomeomorphOfContinuousClosed hc hc.isClosedMap
  exact ⟨e.toMeasurableEquiv, rfl⟩

open ResidueFourierSpec CharacterOrbitsSpec AbstractMaskSpec in
private theorem profiniteBackground :
    ∃ f : Residues (fun _ => none) → ResidueSpec.ProfiniteInt,
      MeasurePreserving f (ResidueFourierSpec.haar (fun _ => none)) ResidueSpec.residueHaar ∧
      ∀ x, f (x + allOnes (fun _ => none)) = ResidueSpec.translate 1 (f x) := by
  obtain ⟨e, _, _, he, hz⟩ := ResidueFourier.profiniteModel
  exact ⟨e, he, fun x => by rw [map_add]; congr 1; exact hz _⟩

open CharacterOrbitsSpec in
private def lowerChart (k : ℕ) (j : Fin k) : LowerIndex (fun _ : Fin 1 => k) := ⟨0, j⟩

open CharacterOrbitsSpec in
private theorem lowerChart_bijective (k : ℕ) : Function.Bijective (lowerChart k) := by
  constructor
  · intro i j h
    exact congrArg (fun x : LowerIndex (fun _ : Fin 1 => k) => x.2) h
  · rintro ⟨i,j⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨j, rfl⟩

open CharacterOrbitsSpec in
private theorem lowerChart_preserves (k : ℕ) :
    MeasurePreserving (fun (a : Lower (fun _ : Fin 1 => k)) j => a (lowerChart k j))
      (Measure.pi fun _ : LowerIndex (fun _ : Fin 1 => k) => circleMeasure)
      (Measure.pi fun _ : Fin k => circleMeasure) := by
  let e := Equiv.ofBijective (lowerChart k) (lowerChart_bijective k)
  convert measurePreserving_piCongrLeft (fun _ : Fin k => circleMeasure) e.symm using 1
  funext a j
  conv_rhs => rw [← e.symm_apply_apply j]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

open CharacterOrbitsSpec AbstractMaskSpec in
private theorem polynomialChart (k : ℕ) (T : Fin 1 → Circle) (A : Lower (fun _ : Fin 1 => k)) :
    TopCoordinatesSpec.binomialPhase (coefficients T A 0) =
      maskedPolynomial (T 0) (fun j => A (lowerChart k j)) := by
  unfold maskedPolynomial
  congr 1

open MeasureTheory ProbabilityTheory in
private theorem maskSampleLaw (M : AbstractMaskSpec.ResidueMask) (r : ℕ+)
    (ρ : AbstractMaskSpec.MaskNoise) (k : ℕ) (τ : ProbabilityMeasure Circle) :
    let f := fun p : (Circle × (ResidueSpec.ProfiniteInt × (Fin k → Circle))) ×
        ShiftSpec.Path (Circle × Circle) =>
      fun h => AbstractMaskSpec.maskedSite M r h
        (p.1.2.1, AbstractMaskSpec.maskedPolynomial p.1.1 p.1.2.2) (p.2 h).1 (p.2 h).2
    (((τ : Measure Circle).prod (ResidueSpec.residueHaar.prod
      (Measure.pi fun _ : Fin k => (ShiftLimits.ProcessSpec.circleHaar : Measure Circle)))).prod
        (ShiftLimits.ProcessSpec.iid (AbstractMaskSpec.maskInnovation r ρ) :
          Measure (ShiftSpec.Path (Circle × Circle)))).map f =
        (AbstractMaskSpec.maskLaw M r ρ k τ : Measure (ShiftSpec.Path ℂ)) := by
  dsimp only
  let K := AbstractMaskSpec.maskPathKernel M r ρ
  let η := (ShiftLimits.ProcessSpec.iid (AbstractMaskSpec.maskInnovation r ρ) :
    Measure (ShiftSpec.Path (Circle × Circle)))
  let P := ResidueSpec.residueHaar.prod
    (Measure.pi fun _ : Fin k => (ShiftLimits.ProcessSpec.circleHaar : Measure Circle))
  let b := fun (t : Circle) (p : ResidueSpec.ProfiniteInt × (Fin k → Circle)) =>
    (p.1, AbstractMaskSpec.maskedPolynomial t p.2)
  let f := fun (p : AbstractMaskSpec.MaskBackground × ShiftSpec.Path (Circle × Circle)) h =>
    AbstractMaskSpec.maskedSite M r h p.1 (p.2 h).1 (p.2 h).2
  have hf : Measurable f := Measurable.of_eval fun h =>
    (measurable_maskedSite M r h).comp (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  have hb : Measurable (Function.uncurry b) := measurable_snd.fst.prodMk
    ((AbstractMaskSpec.measurable_maskedPolynomial k).comp (measurable_fst.prodMk measurable_snd.snd))
  have hF : Measurable (fun p : (Circle × (ResidueSpec.ProfiniteInt × (Fin k → Circle))) ×
        ShiftSpec.Path (Circle × Circle) => f (b p.1.1 p.1.2, p.2)) :=
    hf.comp ((hb.comp measurable_fst).prodMk measurable_snd)
  have hK (a) : K a = η.map (fun v => f (a,v)) :=
    sampleKernel_apply _ hf _
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
  change (∫⁻ p, η ((fun v => f (b p.1 p.2, v)) ⁻¹' s) ∂(τ : Measure Circle).prod P) =
    ((AbstractMaskSpec.frozenMaskKernel M r ρ k) ∘ₘ (τ : Measure Circle)) s
  have hfun (p : Circle × (ResidueSpec.ProfiniteInt × (Fin k → Circle))) :
      η ((fun v => f (b p.1 p.2, v)) ⁻¹' s) = K (b p.1 p.2) s := by
    rw [hK]
    exact (Measure.map_apply (show Measurable (fun v => f (b p.1 p.2, v)) from
      hf.comp measurable_prodMk_left) hs).symm
  simp_rw [hfun]
  have hm : Measurable (fun p : Circle × (ResidueSpec.ProfiniteInt × (Fin k → Circle)) =>
      K (b p.1 p.2) s) := (K.measurable_coe hs).comp hb
  rw [lintegral_prod _ hm.aemeasurable,
    Measure.bind_apply hs (AbstractMaskSpec.frozenMaskKernel M r ρ k).aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [AbstractMaskSpec.frozenMaskKernel, Kernel.comp_apply' _ _ _ hs,
    ComplexShiftLimits.maskBackgroundKernelApply k t]
  exact (lintegral_map (K.measurable_coe hs)
    (show Measurable (b t) from hb.comp measurable_prodMk_left)).symm

open CharacterOrbitsSpec AbstractMaskSpec in
private theorem randomMaskMixed (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (τ : ProbabilityMeasure Circle)
    (htop : (0 < k → (τ : Measure Circle) ≪ SpectralTypeSpec.haar) ∨
      ∃ t, (τ : Measure Circle) = Measure.dirac t) :
    ObservedMixed (maskLaw M r ρ k τ : Measure (ShiftSpec.Path ℂ)) := by
  let d : ResidueFourierSpec.Depth := fun _ => none
  let k' : Fin 1 → ℕ := fun _ => k
  let toTop := fun (t : Circle) (_ : Fin 1) => t
  have htoTop : Measurable toTop := Measurable.of_eval fun _ => measurable_id
  let ν := (τ : Measure Circle).map toTop
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff htoTop.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure (backgroundMeasure d k') := by unfold backgroundMeasure; infer_instance
  let μ := randomMeasure d k' ν
  letI : IsProbabilityMeasure μ := by unfold μ randomMeasure; infer_instance
  have heval : ν.map (fun T => T 0) = (τ : Measure Circle) := by
    rw [Measure.map_map (measurable_pi_apply 0) htoTop]
    exact Measure.map_id
  have hν : (0 < k → ν.map (fun t => t 0) ≪ SpectralTypeSpec.haar) ∨
      ∃ t, ν = Measure.dirac t := by
    rcases htop with ha | ⟨t, ht⟩
    · exact Or.inl (fun hk => heval.symm ▸ ha hk)
    · refine Or.inr ⟨toTop t, ?_⟩
      change (τ : Measure Circle).map toTop = _
      rw [ht, Measure.map_dirac' htoTop]
  obtain ⟨e, he⟩ := randomShiftEquiv d k'
  let η := (maskInnovation r ρ : Measure (Circle × Circle))
  have hmix := iidExtension μ η randomShift e he (randomBackgroundCore d k ν hν)
  obtain ⟨f, hf, hfs⟩ := profiniteBackground
  let chart := fun (x : Top (m := 1) × Background d k') =>
    (x.1 0, f x.2.1, fun j => x.2.2 (lowerChart k j))
  have hchart : MeasurePreserving chart μ
      ((τ : Measure Circle).prod (ResidueSpec.residueHaar.prod
        (Measure.pi fun _ : Fin k => circleMeasure))) :=
    (show MeasurePreserving (fun T : Top (m := 1) => T 0) ν (τ : Measure Circle) from
      ⟨measurable_pi_apply 0, heval⟩).prod (hf.prod (lowerChart_preserves k))
  let obs := fun (p : (Circle × (ResidueSpec.ProfiniteInt × (Fin k → Circle))) ×
        ShiftSpec.Path (Circle × Circle)) h =>
      maskedSite M r h (p.1.2.1, maskedPolynomial p.1.1 p.1.2.2) (p.2 h).1 (p.2 h).2
  have hobs : Measurable obs := by
    apply Measurable.of_eval
    intro h
    exact (measurable_maskedSite M r h).comp
      ((measurable_fst.snd.fst.prodMk ((AbstractMaskSpec.measurable_maskedPolynomial k).comp
        (measurable_fst.fst.prodMk measurable_fst.snd.snd))).prodMk
          ((measurable_pi_apply h).comp measurable_snd))
  let g := obs ∘ Prod.map chart id
  have hg : MeasurePreserving g (IidErgodicProduct.Specs.law μ η)
      (maskLaw M r ρ k τ : Measure (ShiftSpec.Path ℂ)) := by
    apply MeasurePreserving.comp (f := Prod.map chart id)
      (g := obs) ⟨hobs, maskSampleLaw M r ρ k τ⟩
    exact hchart.prod (MeasurePreserving.id _)
  refine observeMixed hg ?_ hmix
  funext p h
  have hp (x : Top (m := 1) × Background d k') :
      maskedPolynomial (x.1 0) (fun j => x.2.2 (lowerChart k j)) =
      TopCoordinatesSpec.binomialPhase (coefficients x.1 x.2.2 0) :=
    (polynomialChart k x.1 x.2.2).symm
  have hpoly : maskedPolynomial (p.1.1 0)
      (fun j => (backgroundShift p.1.1 p.1.2).2 (lowerChart k j)) h =
      maskedPolynomial (p.1.1 0) (fun j => p.1.2.2 (lowerChart k j)) (h + 1) := by
    rw [← show (ShiftSpec.shift (maskedPolynomial (p.1.1 0)
      (fun j => p.1.2.2 (lowerChart k j)))) h =
      maskedPolynomial (p.1.1 0) (fun j => p.1.2.2 (lowerChart k j)) (h + 1) from rfl]
    rw [hp (p.1.1, backgroundShift p.1.1 p.1.2), hp p.1,
      (CharacterOrbits.shiftFormula d 1 k' p.1.1 p.1.2).1 0]
  have hz : ResidueSpec.translate h (f (p.1.2.1 + ResidueFourierSpec.allOnes d)) =
      ResidueSpec.translate (h + 1) (f p.1.2.1) := by
    rw [hfs]
    simp [ResidueSpec.translate, ResidueSpec.diagonal, add_assoc, add_comm (1 : ResidueSpec.ProfiniteInt)]
  change maskedSite M r h
    (f (p.1.2.1 + ResidueFourierSpec.allOnes d),
      maskedPolynomial (p.1.1 0) (fun j => (backgroundShift p.1.1 p.1.2).2 (lowerChart k j)))
    (p.2 (h + 1)).1 (p.2 (h + 1)).2 =
    maskedSite M r (h + 1) (f p.1.2.1, maskedPolynomial (p.1.1 0)
      (fun j => p.1.2.2 (lowerChart k j))) (p.2 (h + 1)).1 (p.2 (h + 1)).2
  simp only [maskedSite, scaleMasked, AbstractMaskSpec.maskedSite, AbstractMaskSpec.scaleMasked, hz, hpoly]

theorem frozenMask : frozenMaskStatement := by
  intro M r ρ k t
  let τ : ProbabilityMeasure Circle := ⟨Measure.dirac t, inferInstance⟩
  have he : (AbstractMaskSpec.maskLaw M r ρ k τ : Measure (ShiftSpec.Path ℂ)) =
      (AbstractMaskSpec.frozenMaskLaw M r ρ k t : Measure (ShiftSpec.Path ℂ)) := by
    change AbstractMaskSpec.frozenMaskKernel M r ρ k ∘ₘ Measure.dirac t = _
    rw [Measure.dirac_bind (AbstractMaskSpec.frozenMaskKernel M r ρ k).measurable]
    rfl
  rw [← he]
  exact randomMaskMixed M r ρ k τ (Or.inr ⟨t, rfl⟩)

open CharacterOrbitsSpec AbstractMaskSpec in
theorem haarMask : haarMaskStatement := by
  intro M
  let d : ResidueFourierSpec.Depth := fun _ => none
  let k : Fin 1 → ℕ := fun _ => 0
  let T : Fin 1 → Circle := fun _ => 1
  let μ := backgroundMeasure d k
  letI : IsProbabilityMeasure μ := by unfold μ backgroundMeasure; infer_instance
  let η := (ShiftLimits.ProcessSpec.circleHaar : Measure Circle)
  obtain ⟨_, e, he⟩ := CharacterOrbits.stationary d 1 k T
  have hmix := iidExtension μ η (backgroundShift T) e he (frozenBackground d 0 1)
  obtain ⟨f, hf, hfs⟩ := profiniteBackground
  let Z := fun x : Background d k => f x.1
  have hZ : MeasurePreserving Z μ ResidueSpec.residueHaar := hf.comp measurePreserving_fst
  let obs := fun (p : ResidueSpec.ProfiniteInt × ShiftSpec.Path Circle) h => scaleMasked M h p.1 (p.2 h)
  have hobs : Measurable obs := Measurable.of_eval fun h =>
    (measurable_scaleMasked M h).comp (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  have hmap : MeasurePreserving obs (IidErgodicProduct.Specs.law ResidueSpec.residueHaar η)
      (haarMaskLaw M : Measure (ShiftSpec.Path ℂ)) := by
    refine ⟨hobs, ?_⟩
    ext s hs
    rw [Measure.map_apply hobs hs, IidErgodicProduct.Specs.law, Measure.prod_apply (hobs hs)]
    change _ = (haarMaskPathKernel M ∘ₘ ResidueSpec.residueHaar) s
    rw [Measure.bind_apply hs (haarMaskPathKernel M).aemeasurable]
    congr 1
    funext z
    change _ = (AbstractMaskSpec.haarMaskPathKernel M z) s
    rw [AbstractMaskSpec.haarMaskPathKernel, sampleKernel_apply _ hobs]
    exact (Measure.map_apply (show Measurable (fun v => obs (z,v)) from
      hobs.comp measurable_prodMk_left) hs).symm
  have hg := hmap.comp (hZ.prod (MeasurePreserving.id (Measure.infinitePi fun _ : ℤ => η)))
  refine observeMixed hg ?_ hmix
  funext p h
  have hz : ResidueSpec.translate h (f (p.1.1 + ResidueFourierSpec.allOnes d)) =
      ResidueSpec.translate (h + 1) (f p.1.1) := by
    rw [hfs]
    simp [ResidueSpec.translate, ResidueSpec.diagonal, add_assoc, add_comm (1 : ResidueSpec.ProfiniteInt)]
  change scaleMasked M h (f (p.1.1 + ResidueFourierSpec.allOnes d)) (p.2 (h + 1)) =
    scaleMasked M (h + 1) (f p.1.1) (p.2 (h + 1))
  simp only [scaleMasked, AbstractMaskSpec.scaleMasked, hz]

private theorem movingTopAC (d : ℕ+) (β : ℝ)
    (hk : 0 < (TopLawSpec.PhaseModel.moving d β).degree) :
    (ComplexAsMaskSpec.complexTopLaw (.moving d β) : Measure Circle) ≪ SpectralTypeSpec.haar := by
  let u := (PolynomialSpec.unitIntervalUniform : Measure ℝ)
  by_cases hb : β = 0
  · subst β
    change (u.prod TopLawSpec.haar).map _ ≪ _
    have he : (fun x : ℝ × Circle => (TopLawSpec.PhaseModel.moving d 0).sampleTop x.1 x.2) =
        Prod.snd := by funext x; simp [TopLawSpec.PhaseModel.sampleTop]
    rw [he, (measurePreserving_snd (μ := u) (ν := TopLawSpec.haar)).map_eq]
  · let b := (-1 : ℝ) ^ ((d : ℕ) - 1) * (((d : ℕ) - 1).factorial : ℝ) * β
    have hb' : b ≠ 0 := by unfold b; positivity
    have he : (fun x : ℝ × Circle => (TopLawSpec.PhaseModel.moving d β).sampleTop x.1 x.2) =
        (fun v : ℝ => Circle.exp (b / v ^ (d : ℕ))) ∘ Prod.fst := by
      funext x
      simp [TopLawSpec.PhaseModel.sampleTop, hb, b]
    change (u.prod TopLawSpec.haar).map _ ≪ _
    rw [he, ← Measure.map_map (by fun_prop) measurable_fst,
      (measurePreserving_fst (μ := u) (ν := TopLawSpec.haar)).map_eq]
    exact (wrappedTopIdentification d b d.pos hb').1

theorem complexModel : complexModelStatement := by
  intro m hm
  cases m with
  | zero =>
    intro F
    let z : ShiftSpec.Path ℂ := 0
    let c := ENNReal.ofReal (‖F z‖ ^ 2)
    let σ : FiniteMeasure Circle := ⟨c • Measure.dirac 1,
      (Measure.dirac (1 : Circle)).smul_finite ENNReal.ofReal_ne_top⟩
    refine ⟨σ, mixed_of_point ⟨{1}, Set.countable_singleton _, by
      change (c • Measure.dirac (1 : Circle)) _ = 0
      simp [Measure.dirac_apply' _ ((measurableSet_singleton (1 : Circle)).compl)]⟩, ?_⟩
    intro n
    change circleMoment σ n = ∫ x, F (shiftPower n x) * star (F x) ∂Measure.dirac z
    have he : shiftPower n z = z := rfl
    rw [integral_dirac, he]
    change (∫ t : Circle, (t : ℂ) ^ n ∂(c • Measure.dirac 1)) = _
    rw [integral_smul_measure, integral_dirac]
    change c.toReal • (1 : ℂ) ^ n = F z * (starRingEnd ℂ) (F z)
    rw [one_zpow, Complex.real_smul, mul_one, ENNReal.toReal_ofReal (sq_nonneg _),
      Complex.mul_conj', Complex.ofReal_pow]
  | nonzero B a ℓ p =>
    have h := ComplexShiftLimits.complexModelUsesMask B a ℓ p hm
    cases p with
    | haar =>
      obtain ⟨M, _, hM⟩ := h
      rw [hM]
      exact haarMask M
    | fixed r χ w t s =>
      obtain ⟨M, ρ, _, _, hM⟩ := h
      rw [hM]
      exact randomMaskMixed M r ρ 0 _ (Or.inl fun h => (Nat.lt_irrefl _ h).elim)
    | moving r χ w d β ρ =>
      obtain ⟨M, σ, _, _, hM⟩ := h
      rw [hM]
      exact randomMaskMixed M r σ _ _ (Or.inl (movingTopAC d β))

section RetainedCoordinates

set_option maxHeartbeats 1500000

open RawCoordinatesSpec ResidueFourierSpec

open Classical in
/-- Local depth of the residue group in the paper's raw background. -/
noncomputable def retainedDepth {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelSpec.PhaseModelData) (p : Nat.Primes) : Option ℕ :=
  if h : p ∈ B then some (badPrimeExponent (coordinateConductor phase) p)
  else if ActiveGoodPrime a phase ⟨p,h⟩ then none else some 0

private theorem localProject_cast (p : Nat.Primes) {e e' : Option ℕ} (h : e = e')
    (x : OrdinaryV89.PrimeIntegers p) :
    AddEquiv.cast (M := LocalFactor p) h (localProject p e x) = localProject p e' x := by
  cases h
  rfl

private theorem continuous_localCast (p : Nat.Primes) {e e' : Option ℕ} (h : e = e') :
    Continuous (AddEquiv.cast (M := LocalFactor p) h) := by
  cases h
  exact continuous_id

/-- Identify the residue group at retained depth with the active good and finite bad
coordinates. This isomorphism takes the projected Haar sample to the raw projection. -/
theorem retainedResidueChart {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelSpec.PhaseModelData) :
    ∃ e : Residues (retainedDepth a phase) ≃+ RawResidueCoordinates a phase,
      Continuous e ∧ Continuous e.symm ∧ ∀ z : ResidueSpec.ProfiniteInt,
        e (project (retainedDepth a phase) z) = rawResidueProjection a phase z := by
  classical
  let d := retainedDepth a phase
  let G := {p : {p : Nat.Primes // p ∉ B} // ActiveGoodPrime a phase p}
  have hG (p : G) : d p.val.val = none := by
    simp [d, retainedDepth, p.val.prop, p.prop]
  have hB (p : B) : d p.val = some (badPrimeExponent (coordinateConductor phase) p.val) := by
    simp [d, retainedDepth, p.prop]
  let cg (p : G) := AddEquiv.cast (M := LocalFactor p.val.val) (hG p)
  let cb (p : B) := AddEquiv.cast (M := LocalFactor p.val) (hB p)
  let f : (∀ p, LocalFactor p (d p)) →+ RawResidueCoordinates a phase :=
    { toFun := fun x => (fun p => cg p (x p.val.val), fun p => cb p (x p.val))
      map_zero' := Prod.ext (funext fun p => map_zero (cg p)) (funext fun p => map_zero (cb p))
      map_add' := fun x y => Prod.ext (funext fun p => map_add (cg p) _ _)
        (funext fun p => map_add (cb p) _ _) }
  let g (y : RawResidueCoordinates a phase) (p : Nat.Primes) : LocalFactor p (d p) :=
    if hb : p ∈ B then (cb ⟨p,hb⟩).symm (y.2 ⟨p,hb⟩)
    else if hg : ActiveGoodPrime a phase ⟨p,hb⟩ then (cg ⟨⟨p,hb⟩,hg⟩).symm (y.1 ⟨⟨p,hb⟩,hg⟩)
    else 0
  have hleft : Function.LeftInverse g f := by
    intro x
    funext p
    by_cases hb : p ∈ B
    · simpa only [g, dite_eq_left hb, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
        (cb ⟨p,hb⟩).symm_apply_apply (x p)
    · by_cases hg : ActiveGoodPrime a phase ⟨p,hb⟩
      · simpa only [g, dite_eq_right hb, dite_eq_left hg, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
          (cg ⟨⟨p,hb⟩,hg⟩).symm_apply_apply (x p)
      · have h0 : d p = some 0 := by simp [d, retainedDepth, hb, hg]
        have hsub : Subsingleton (LocalFactor p (d p)) := by
          rw [h0]
          change Subsingleton (ZMod 1)
          exact ⟨fun x y => ZMod.val_injective _ (by have hx := x.val_lt; have hy := y.val_lt; omega)⟩
        exact Subsingleton.elim _ _
  have hright : Function.RightInverse g f := by
    intro y
    apply Prod.ext
    · funext p
      simpa only [g, dite_eq_right p.val.prop, dite_eq_left p.prop, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
        (cg p).apply_symm_apply (y.1 p)
    · funext p
      simpa only [g, dite_eq_left p.prop, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
        (cb p).apply_symm_apply (y.2 p)
  let c : (∀ p, LocalFactor p (d p)) ≃+ RawResidueCoordinates a phase :=
    { f with
      invFun := g
      left_inv := hleft
      right_inv := hright }
  obtain ⟨e, he, hei, hp⟩ := ResidueFourier.productModel d
  refine ⟨e.trans c, ?_, ?_, fun z => ?_⟩
  · have hc : Continuous c := by
      change Continuous (fun x : (∀ p, LocalFactor p (d p)) =>
        ((fun p : G => cg p (x p.val.val)), (fun p : B => cb p (x p.val))))
      refine Continuous.prodMk ?_ ?_
      · apply continuous_pi
        intro p
        exact (continuous_localCast p.val.val (hG p)).comp (continuous_apply p.val.val)
      · apply continuous_pi
        intro p
        exact (continuous_localCast p.val (hB p)).comp (continuous_apply p.val)
    exact hc.comp he
  · have hc : Continuous c.symm := by
      change Continuous g
      apply continuous_pi
      intro p
      by_cases hb : p ∈ B
      · let j : B := ⟨p,hb⟩
        have hj : Continuous (fun y : RawResidueCoordinates a phase => y.2 j) :=
          (continuous_apply j).comp continuous_snd
        simp only [g, dite_eq_left hb]
        exact (continuous_localCast p (hB j).symm).comp hj
      · by_cases hg : ActiveGoodPrime a phase ⟨p,hb⟩
        · let j : G := ⟨⟨p,hb⟩,hg⟩
          have hj : Continuous (fun y : RawResidueCoordinates a phase => y.1 j) :=
            (continuous_apply j).comp continuous_fst
          simp only [g, dite_eq_right hb, dite_eq_left hg]
          exact (continuous_localCast p (hG j).symm).comp hj
        · simp only [g, dite_eq_right hb, dite_eq_right hg]
          exact continuous_const
    exact hei.comp hc
  · rw [AddEquiv.trans_apply, hp]
    apply Prod.ext
    · funext p
      exact localProject_cast p.val.val (hG p) _
    · funext p
      exact localProject_cast p.val (hB p) _

end RetainedCoordinates

end
end ComplexShiftLimits.SpectralType
