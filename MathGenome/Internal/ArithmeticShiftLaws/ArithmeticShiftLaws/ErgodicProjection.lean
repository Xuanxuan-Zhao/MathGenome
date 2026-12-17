import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ErgodicProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DiffuseOrthogonality
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ModelSampling
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Batteries.Tactic.OpenPrivate

open Function Filter MeasureTheory Set ComplexShiftLimits.EntropySpec
open scoped ComplexConjugate InnerProductSpace
open ShiftLimits.ProcessSpec (shift)

namespace ArithmeticShiftLaws

noncomputable section

open ErgodicProjectionSpec (InvariantData)

abbrev residueInvariantData := @ErgodicProjectionSpec.residueInvariantData
abbrev residueInvariantField := @ErgodicProjectionSpec.residueInvariantField

open private preserving_backgroundShift from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundProjection
open private residueMultiplier residueCharacter_step continuous_residueCharacter
  measurable_backgroundTest memLp_backgroundTest from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundProjection
open private iterated_aemeasurable from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DiffuseAverages

private theorem measurableResidueInvariantData {I : Type*} (P : Measure (BackgroundSpec.Point I)) :
    Measurable (residueInvariantData P) :=
  measurable_fst.prodMk (measurableInvariantData P)

-- A bounded invariant coefficient is a fixed linear combination of two invariant phases.
private theorem circlePair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Ω} {b : Ω → ℂ} (hb : Measurable b) (hi : b ∘ S =ᵐ[P] b)
    (C : ℝ) (hC : ∀ x, ‖b x‖ ≤ C) :
    ∃ c : ℂ, ∃ W₁ W₂ : Ω → Circle,
      Measurable W₁ ∧ Measurable W₂ ∧ W₁ ∘ S =ᵐ[P] W₁ ∧ W₂ ∘ S =ᵐ[P] W₂ ∧
      ∀ x, b x = c * ((W₁ x : ℂ) + (W₂ x : ℂ)) := by
  let R := max C 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let θ : ℂ → ℝ := fun z => Real.arccos (‖z‖ / R)
  let p := fun z : ℂ => Circle.exp (Complex.arg z) * Circle.exp (θ z)
  let m := fun z : ℂ => Circle.exp (Complex.arg z) * Circle.exp (-θ z)
  have hθ : Measurable θ := Real.continuous_arccos.measurable.comp (continuous_norm.measurable.div_const _)
  have hp : Measurable p := (Circle.exp.continuous.measurable.comp Complex.measurable_arg).mul
    (Circle.exp.continuous.measurable.comp hθ)
  have hm : Measurable m := (Circle.exp.continuous.measurable.comp Complex.measurable_arg).mul
    (Circle.exp.continuous.measurable.comp hθ.neg)
  refine ⟨(R : ℂ) / 2, p ∘ b, m ∘ b, hp.comp hb, hm.comp hb,
    hi.mono (fun x hx => congrArg p hx), hi.mono (fun x hx => congrArg m hx), ?_⟩
  intro x
  have hcos : Real.cos (θ (b x)) = ‖b x‖ / R :=
    Real.cos_arccos ((neg_nonpos.mpr zero_le_one).trans (div_nonneg (norm_nonneg _) hR.le))
      ((div_le_one hR).2 ((hC x).trans (le_max_left _ _)))
  have hsum : (Circle.exp (θ (b x)) : ℂ) + (Circle.exp (-θ (b x)) : ℂ) =
      2 * (Real.cos (θ (b x)) : ℂ) := by
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg]
    push_cast
    ring
  change b x = (R : ℂ) / 2 * ((p (b x) : ℂ) + (m (b x) : ℂ))
  simp only [p, m, Circle.coe_mul, ← mul_add, hsum, hcos, Complex.ofReal_div]
  have hRn : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  calc
    b x = (‖b x‖ : ℂ) * (Circle.exp (Complex.arg (b x)) : ℂ) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    _ = _ := by field_simp

private theorem integrableBounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℂ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

private theorem weightedDiffusePairing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (ShiftLawSpec.Path E)} [IsProbabilityMeasure ν]
    {S : Ω → Ω} {X : Ω → ShiftLawSpec.Path E}
    (hS : MeasurePreserving S P P) (hX : MeasurePreserving X P ν)
    (hSX : Semiconj X S shift) (hν : Ergodic shift ν)
    {V : Ω → Circle} (hV : Measurable V) {d : ℕ} (hd : 0 < d)
    (htop : DiffuseAveragesSpec.diffuseHighestDifference P S d V)
    {b : Ω → ℂ} (hb : Measurable b) (hbi : b ∘ S =ᵐ[P] b) (C : ℝ)
    (hC : ∀ x, ‖b x‖ ≤ C)
    {f : ShiftLawSpec.Path E → ℂ} (hf : Measurable f) (hfB : ∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) :
    (∫ x, f (X x) * conj (b x * (V x : ℂ)) ∂P) = 0 := by
  obtain ⟨c, W₁, W₂, hW₁, hW₂, hi₁, hi₂, hbEq⟩ := circlePair hb hbi C hC
  have pair (W : Ω → Circle) (hW : Measurable W) (hi : W ∘ S =ᵐ[P] W) :
      (∫ x, f (X x) * conj (((V * W) x : Circle) : ℂ) ∂P) = 0 :=
    diffuseOrthogonality hS hX hSX hν (V * W) d (hV.mul hW) hd
      (diffuseInvariantPhase S V W d hd hS hV.aemeasurable hi htop) f hf hfB
  have intPair (W : Ω → Circle) (hW : Measurable W) :
      Integrable (fun x => f (X x) * conj (((V * W) x : Circle) : ℂ)) P := by
    obtain ⟨B, hB⟩ := hfB
    refine integrableBounded ((hf.comp hX.measurable).mul
      (Complex.continuous_conj.measurable.comp
        (measurable_subtype_coe.comp (hV.mul hW)))) B fun x => ?_
    simpa [norm_mul, RCLike.norm_conj, Circle.norm_coe] using hB (X x)
  calc
    _ = ∫ x, conj c * (f (X x) * conj (((V * W₁) x : Circle) : ℂ) +
        f (X x) * conj (((V * W₂) x : Circle) : ℂ)) ∂P := by
      congr 1
      ext x
      simp only [hbEq, Pi.mul_apply, Circle.coe_mul, map_mul, map_add]
      ring
    _ = 0 := by
      rw [integral_const_mul, integral_add (intPair W₁ hW₁) (intPair W₂ hW₂),
        pair W₁ hW₁ hi₁, pair W₂ hW₂ hi₂, add_zero, mul_zero]

private theorem diffuse_comp {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {Q : Measure Ω} {P : Measure A} {S : Ω → Ω} {T : A → A} {p : Ω → A}
    (hp : MeasurePreserving p Q P) (h : Semiconj p S T)
    {V : A → Circle} (hV : AEMeasurable V P) (hT : MeasurePreserving T P P)
    {d : ℕ} (hd : DiffuseAveragesSpec.diffuseHighestDifference P T d V) :
    DiffuseAveragesSpec.diffuseHighestDifference Q S d (V ∘ p) := by
  have e (n : ℕ) : iteratedDifference S n (V ∘ p) = iteratedDifference T n V ∘ p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [iteratedDifference, InvariantDataSpec.iteratedDifference,
        Function.iterate_succ_apply'] at ih ⊢
      rw [ih]
      ext x
      simp [InvariantDataSpec.multiplicativeDifference, h x]
  simp only [iteratedDifference] at e
  rcases hd with ⟨hi, ha⟩
  refine ⟨?_, ?_⟩
  · rw [e]
    exact (hp.quasiMeasurePreserving.ae_eq_comp hi).mono fun x hx => by simpa [h x] using hx
  · rw [e, ← AEMeasurable.map_map_of_aemeasurable
        (by rw [hp.map_eq]; exact iterated_aemeasurable hT hV d) hp.measurable.aemeasurable,
      hp.map_eq]
    exact ha


private theorem pullbackLp {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {Q : Measure Ω} {P : Measure A} {p : Ω → A} (hp : MeasurePreserving p Q P)
    {v : Lp ℂ 2 Q} (hv : AEStronglyMeasurable[MeasurableSpace.comap p inferInstance] v Q) :
    ∃ w : Lp ℂ 2 P, Lp.compMeasurePreserving p hp w = v := by
  obtain ⟨g, hg, he⟩ := hv
  obtain ⟨f, hf, rfl⟩ := hg.measurable.exists_eq_measurable_comp
  have hm : MemLp f 2 P := by
    rw [← hp.map_eq]
    exact (memLp_map_measure_iff (by exact hf.aestronglyMeasurable) hp.measurable.aemeasurable).2
      ((Lp.memLp v).ae_eq he)
  exact ⟨hm.toLp f, Lp.ext ((Lp.coeFn_compMeasurePreserving _ hp).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans he.symm))⟩

private theorem backgroundTests_zero {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {Q : Measure Ω} {μ : BackgroundSpec.Law I} {p : Ω → BackgroundSpec.Point I}
    (hp : MeasurePreserving p Q μ) {v : Lp ℂ 2 Q}
    (hv : AEStronglyMeasurable[MeasurableSpace.comap p inferInstance] v Q)
    (ht : ∀ b k q a, Measurable b → (∃ C : ℝ, ∀ u, ‖b u‖ ≤ C) →
      ∀ t : Lp ℂ 2 (μ : Measure (BackgroundSpec.Point I)),
      (t : BackgroundSpec.Point I → ℂ) =ᵐ[(μ : Measure (BackgroundSpec.Point I))]
        backgroundTest b k q a →
      ⟪Lp.compMeasurePreserving p hp t, v⟫_ℂ = 0) : v = 0 := by
  let A := Lp.compMeasurePreservingₗᵢ ℂ p hp (E := ℂ) (p := 2)
  let L := (innerSL ℂ v).comp A.toContinuousLinearMap
  have hL : L = 0 := ContinuousLinearMap.ext_on (s := _) (denseBackgroundTests μ) (by
    rintro t ⟨b, k, q, a, hb, hC, he⟩
    change ⟪v, Lp.compMeasurePreserving p hp t⟫_ℂ = 0
    rw [← inner_conj_symm, ht b k q a hb hC t he, map_zero])
  obtain ⟨w, hw⟩ := pullbackLp hp hv
  have hz : ⟪v, v⟫_ℂ = 0 := by
    have he : ⟪v, Lp.compMeasurePreserving p hp w⟫_ℂ = 0 := DFunLike.congr_fun hL w
    rwa [hw] at he
  exact inner_self_eq_zero.mp hz

private theorem pairing_eq_integral {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {v t : Lp ℂ 2 Q} {f g : Ω → ℂ} (hf : (v : Ω → ℂ) =ᵐ[Q] f)
    (hg : (t : Ω → ℂ) =ᵐ[Q] g) :
    ⟪t, v⟫_ℂ = ∫ x, f x * conj (g x) ∂Q := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  rw [RCLike.inner_apply, hx, hy]

private theorem condExpL2_pairing {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
    {D : MeasurableSpace Ω} (hD : D ≤ m) {v t : Lp ℂ 2 Q}
    (ht : AEStronglyMeasurable[D] t Q) :
    ⟪t, (condExpL2 ℂ ℂ hD v : Lp ℂ 2 Q)⟫_ℂ = ⟪t, v⟫_ℂ := by
  rw [← inner_conj_symm, inner_condExpL2_eq_inner_fun hD v t ht, inner_conj_symm]

private theorem jointFstPreserving {I E : Type*} [MeasurableSpace E]
    (μ : BackgroundSpec.Law I) (joint : ModelSpec.JointLaw I E)
    (h : joint.map Prod.fst = μ) :
    MeasurePreserving Prod.fst (joint : Measure (BackgroundSpec.Point I × ShiftLawSpec.Path E)) μ :=
  ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure h⟩

-- Repeat the invariant data at each site to apply the same Fourier density theorem.
private def dataPath {I : Type*} (P : Measure (BackgroundSpec.Point I))
    (x : BackgroundSpec.Point I) : BackgroundSpec.Point (InvariantMonomial P) :=
  (x.1, x.2.1, fun _ a => pathMonomial a.val x)

private theorem measurableDataPath {I : Type*} (P : Measure (BackgroundSpec.Point I)) :
    Measurable (dataPath P) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (Measurable.of_eval fun (_ : ℤ) => Measurable.of_eval fun (a : InvariantMonomial P) => measurablePathMonomial a.val))

private theorem dataPathField {I : Type*} (P : Measure (BackgroundSpec.Point I)) :
    MeasurableSpace.comap (dataPath P) inferInstance = residueInvariantField P := by
  apply le_antisymm
  · suffices hh : Measurable[residueInvariantField P] (dataPath P) by exact hh.comap_le
    have hm : Measurable[residueInvariantField P] (residueInvariantData P) :=
      measurable_iff_comap_le.mpr le_rfl
    let F : ResidueSpecs.profiniteIntValue × InvariantData P → BackgroundSpec.Point (InvariantMonomial P) :=
      fun x => (x.1, x.2.1, fun _ => x.2.2)
    have hF : Measurable F := measurable_fst.prodMk
      (measurable_snd.fst.prodMk (Measurable.of_eval fun (_ : ℤ) => measurable_snd.snd))
    exact hF.comp hm
  · have hm : Measurable[MeasurableSpace.comap (dataPath P) inferInstance] (dataPath P) :=
      measurable_iff_comap_le.mpr le_rfl
    exact (hm.fst.prodMk (hm.snd.fst.prodMk ((measurable_pi_apply (0 : ℤ)).comp hm.snd.snd))).comap_le

private theorem aeDataPathShift {I : Type*} [Countable I] (P : Measure (BackgroundSpec.Point I)) :
    (fun x => (dataPath P (BackgroundSpec.backgroundShift x)).2) =ᵐ[P]
      fun x => (dataPath P x).2 := by
  filter_upwards [aeInvariantDataShift P] with x hx
  change invariantData P (BackgroundSpec.backgroundShift x) = invariantData P x at hx
  change (x.2.1, fun (_ : ℤ) => (invariantData P (BackgroundSpec.backgroundShift x)).2) =
    (x.2.1, fun (_ : ℤ) => (invariantData P x).2)
  rw [hx]

private theorem mulResiduePhase {I : Type*} {P : Measure (BackgroundSpec.Point I)}
    (k : ℤ) (q : ℕ+) {W : BackgroundSpec.Point I → Circle}
    (hW : W ∘ BackgroundSpec.backgroundShift =ᵐ[P] W) :
    (fun x => residueCharacter k q x.1 * W x) ∘ BackgroundSpec.backgroundShift =ᵐ[P]
      fun x => residueMultiplier k q * (residueCharacter k q x.1 * W x) := by
  filter_upwards [hW] with x hx
  change W (BackgroundSpec.backgroundShift x) = W x at hx
  change residueCharacter k q (ResidueSpecs.translateValue 1 x.1) *
    W (BackgroundSpec.backgroundShift x) = _
  rw [residueCharacter_step, hx, mul_assoc]

private theorem modelTestPairing {I E : Type*} [Countable I] [MeasurableSpace E]
    [StandardBorelSpace E] (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E) (hm : ModelSpec.isModelJoint μ κ joint)
    (he : ConditionalLawSpec.isErgodicValue (ModelSpec.observationLaw joint))
    (a : MonomialExponents I)
    (ha : ¬ (pathMonomial a ∘ BackgroundSpec.backgroundShift =ᵐ[
      (μ : Measure (BackgroundSpec.Point I))] pathMonomial a)) :
    let P := (μ : Measure (BackgroundSpec.Point I))
    let Q := (joint : Measure (BackgroundSpec.Point I × ShiftLawSpec.Path E))
    ∀ (V : BackgroundSpec.Point I → Circle) (c : Circle),
      Measurable V → V ∘ BackgroundSpec.backgroundShift =ᵐ[P] (fun x => c * V x) →
      ∀ (b : BackgroundSpec.Point I → ℂ), Measurable b →
        b ∘ BackgroundSpec.backgroundShift =ᵐ[P] b → (∃ C : ℝ, ∀ u, ‖b u‖ ≤ C) →
        ∀ (f : ShiftLawSpec.Path E → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        (∫ x, f x.2 * conj (b x.1 * (V x.1 : ℂ) * (pathMonomial a x.1 : ℂ)) ∂Q) = 0 := by
  intro P Q V c hV hVe b hb hbi ⟨C, hC⟩ f hf hfb
  let T := @BackgroundSpec.backgroundShift I
  let S : BackgroundSpec.Point I × ShiftLawSpec.Path E → _ := fun x => (T x.1, shift x.2)
  have hT : MeasurePreserving T P P := by
    exact preserving_backgroundShift μ hm.1
  have hS : MeasurePreserving S Q Q :=
    ⟨(hT.measurable.comp measurable_fst).prodMk (he.toMeasurePreserving.measurable.comp measurable_snd),
      congrArg ProbabilityMeasure.toMeasure (ModelSampling.stationarity μ κ joint hm).1⟩
  have hp := jointFstPreserving μ joint hm.2.2.1
  have hX : MeasurePreserving Prod.snd Q (ModelSpec.observationLaw joint : Measure _) :=
    ⟨measurable_snd, rfl⟩
  obtain hi | ⟨d, hd, htop⟩ := highestDifference μ a hm.1
  · exact (ha hi).elim
  have hM := measurablePathMonomial a
  have htop' := diffuseEigenphase T (pathMonomial a) V c d hd hT hM.aemeasurable hVe htop
  have h := weightedDiffusePairing hS hX (fun _ => rfl) he
    (((hM.mul hV).comp measurable_fst)) hd
    (diffuse_comp hp (fun _ => rfl) (hM.mul hV).aemeasurable hT htop')
    (hb.comp measurable_fst) (hp.quasiMeasurePreserving.ae_eq_comp hbi) C (fun x => hC x.1) hf hfb
  convert h using 1
  congr 1
  ext x
  simp only [comp_apply, Pi.mul_apply, Circle.coe_mul]
  ring_nf


private theorem dataTestsOrthogonal {I E : Type*} [Countable I] [MeasurableSpace E]
    [StandardBorelSpace E] (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E) (hm : ModelSpec.isModelJoint μ κ joint)
    (he : ConditionalLawSpec.isErgodicValue (ModelSpec.observationLaw joint))
    (b : ℝ → ℂ) (k : ℤ) (q : ℕ+) (a : MonomialExponents I) (hb : Measurable b)
    (C : ℝ) (hC : ∀ u, ‖b u‖ ≤ C)
    (ha : ¬ (pathMonomial a ∘ BackgroundSpec.backgroundShift =ᵐ[
      (μ : Measure (BackgroundSpec.Point I))] pathMonomial a)) :
    let P := (μ : Measure (BackgroundSpec.Point I))
    ∀ (w : ℝ → ℂ) (l : ℤ) (r : ℕ+) (e : MonomialExponents (InvariantMonomial P)),
      Measurable w → (∃ B : ℝ, ∀ u, ‖w u‖ ≤ B) →
      (∫ x, backgroundTest b k q a x * conj (backgroundTest w l r e (dataPath P x)) ∂P) = 0 := by
  intro P w l r e hw ⟨B, hB⟩
  let T := @BackgroundSpec.backgroundShift I
  let W := pathMonomial e ∘ dataPath P
  let χ : BackgroundSpec.Point I → Circle := fun x => residueCharacter k q x.1
  let ψ : BackgroundSpec.Point I → Circle := fun x => residueCharacter l r x.1
  have hW : W ∘ T =ᵐ[P] W := by
    filter_upwards [aeDataPathShift P] with x hx
    have hh := congrArg Prod.snd hx
    change pathMonomial e (dataPath P (T x)) = pathMonomial e (dataPath P x)
    unfold pathMonomial InvariantDataSpec.pathMonomial
    exact congrArg (fun t : ℤ → InvariantMonomial P → Circle =>
      e.prod fun ih z => t ih.2 ih.1 ^ z) hh
  have hχ : Measurable χ := (continuous_residueCharacter k q).measurable.comp measurable_fst
  have hψ : Measurable ψ := (continuous_residueCharacter l r).measurable.comp measurable_fst
  have hmW := (measurablePathMonomial e).comp (measurableDataPath P)
  let V : BackgroundSpec.Point I → Circle := fun x => χ x * (ψ x * W x)⁻¹
  let c := residueMultiplier k q * (residueMultiplier l r)⁻¹
  have hVi : V ∘ T =ᵐ[P] fun x => c * V x := by
    filter_upwards [mulResiduePhase (I := I) (P := P) k q (W := 1) (by simp),
      mulResiduePhase l r hW] with x hx hy
    change χ (T x) * (1 : Circle) = _ at hx
    change ψ (T x) * W (T x) = _ at hy
    change V (T x) = _
    simp only [V, mul_one] at hx ⊢
    rw [hx, hy, mul_inv_rev]
    dsimp [c, χ, ψ] at *
    ac_rfl
  let b' : BackgroundSpec.Point I → ℂ := fun x => b x.2.1 * conj (w x.2.1)
  have hb' : Measurable b' := (hb.comp measurable_snd.fst).mul
    (Complex.continuous_conj.measurable.comp (hw.comp measurable_snd.fst))
  have h := modelTestPairing μ κ joint hm he a ha V c (hχ.mul (hψ.mul hmW).inv)
    hVi b' hb' (EventuallyEq.rfl) ⟨C * B, fun x => by
      simpa only [b', norm_mul, RCLike.norm_conj] using
        mul_le_mul (hC x.2.1) (hB x.2.1) (norm_nonneg (w x.2.1)) ((norm_nonneg (b x.2.1)).trans (hC _))⟩
    (fun _ => 1) measurable_const ⟨1, by simp⟩
  simp only [one_mul, integral_conj] at h
  have hh := congrArg (conj : ℂ → ℂ) h
  simp only [RCLike.conj_conj, map_zero] at hh
  let F : BackgroundSpec.Point I → ℂ := fun x => b' x * (V x : ℂ) * (pathMonomial a x : ℂ)
  have hF : Measurable F := (hb'.mul (measurable_subtype_coe.comp
    (hχ.mul (hψ.mul hmW).inv))).mul (measurable_subtype_coe.comp (measurablePathMonomial a))
  change (∫ x : BackgroundSpec.Point I × ShiftLawSpec.Path E, F x.1 ∂(joint : Measure _)) = 0 at hh
  have hp := jointFstPreserving μ joint hm.2.2.1
  rw [← integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hF.aestronglyMeasurable),
    hp.map_eq] at hh
  convert hh using 1
  congr 1
  ext x
  simp only [F, b', V, χ, ψ, W, backgroundTest, BackgroundProjectionSpec.backgroundTest,
    dataPath, comp_apply, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul]
  ring

theorem ergodicNoninvariantTests : ErgodicProjectionSpec.noninvariantTestsStatement := by
  intro I E _ _ _ μ κ joint hm he b k q a hb ⟨C, hC⟩ ha P Q g
  let D := residueInvariantField P
  letI : MeasurableSpace (BackgroundSpec.Point I) := Prod.instMeasurableSpace
  have hD : D ≤ (Prod.instMeasurableSpace : MeasurableSpace (BackgroundSpec.Point I)) :=
    (measurableResidueInvariantData P).comap_le
  let η := μ.map (dataPath P)
  have hp : MeasurePreserving (dataPath P) P η := ⟨measurableDataPath P, rfl⟩
  have hg : MemLp g 2 P := memLp_backgroundTest μ hb C hC k q a
  constructor
  · let v := condExpL2 ℂ ℂ hD (hg.toLp g)
    have hv : AEStronglyMeasurable[MeasurableSpace.comap (dataPath P) inferInstance]
        (v : Lp ℂ 2 P) P := by
      rw [dataPathField]
      exact mem_lpMeas_iff_aestronglyMeasurable.mp v.property
    have zero : (v : Lp ℂ 2 P) = 0 := by
      apply backgroundTests_zero hp hv
      intro w l r e hw hB t ht
      have hcoe := (Lp.coeFn_compMeasurePreserving t hp).trans
        (hp.quasiMeasurePreserving.ae_eq_comp ht)
      have hmeas : AEStronglyMeasurable[D] (Lp.compMeasurePreserving (dataPath P) hp t) P := by
        change AEStronglyMeasurable[residueInvariantField P] _ P
        rw [← dataPathField]
        exact ((measurable_backgroundTest hw l r e).comp
          (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable.aestronglyMeasurable.congr hcoe.symm
      rw [condExpL2_pairing hD hmeas]
      exact (pairing_eq_integral hg.coeFn_toLp hcoe).trans
        (dataTestsOrthogonal μ κ joint hm he b k q a hb C hC ha w l r e hw hB)
    have h := hg.condExpL2_ae_eq_condExp (𝕜 := ℂ) hD
    change (v : BackgroundSpec.Point I → ℂ) =ᵐ[P] _ at h
    rw [zero] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 P)
  · intro f hf hfB
    let χ : BackgroundSpec.Point I → Circle := fun x => residueCharacter k q x.1
    exact modelTestPairing μ κ joint hm he a ha χ (residueMultiplier k q)
      ((continuous_residueCharacter k q).measurable.comp measurable_fst)
      (by simpa [χ] using mulResiduePhase (I := I) (P := P) k q (W := 1) (by simp))
      (fun x => b x.2.1) (hb.comp measurable_snd.fst) EventuallyEq.rfl ⟨C, fun x => hC x.2.1⟩
      f hf hfB


private theorem measurableInvariantTest {I : Type*} {P : Measure (BackgroundSpec.Point I)}
    {b : ℝ → ℂ} (hb : Measurable b) (k : ℤ) (q : ℕ+) (a : MonomialExponents I)
    (ha : pathMonomial a ∘ BackgroundSpec.backgroundShift =ᵐ[P] pathMonomial a) :
    Measurable[residueInvariantField P] (backgroundTest b k q a) := by
  have hm : Measurable[residueInvariantField P] (residueInvariantData P) :=
    measurable_iff_comap_le.mpr le_rfl
  have hM := (measurable_pi_apply (⟨a, ha⟩ : InvariantMonomial P)).comp hm.snd.snd
  have hχ := (continuous_residueCharacter k q).measurable.comp hm.fst
  exact ((hb.comp hm.snd.fst).mul (measurable_subtype_coe.comp hχ)).mul
    (measurable_subtype_coe.comp hM)

private theorem aestronglyMeasurable_comp_Lp {Ω A : Type*} [mΩ : MeasurableSpace Ω]
    [mA : MeasurableSpace A] {Q : Measure Ω} {P : Measure A} {p : Ω → A}
    (hp : MeasurePreserving p Q P) {D : MeasurableSpace A}
    {t : Lp ℂ 2 P} (ht : AEStronglyMeasurable[D] t P) :
    letI : MeasurableSpace A := mA
    AEStronglyMeasurable[D.comap p] (Lp.compMeasurePreserving p hp t) Q := by
  letI : MeasurableSpace A := mA
  obtain ⟨g, hg, htg⟩ := ht
  have hcomp : Measurable[D.comap p] (g ∘ p) := hg.measurable.comp
    (measurable_iff_comap_le.mpr le_rfl)
  exact hcomp.stronglyMeasurable.aestronglyMeasurable.congr
    ((Lp.coeFn_compMeasurePreserving t hp).trans (hp.quasiMeasurePreserving.ae_eq_comp htg)).symm

theorem ergodicConditionalProjection : ErgodicProjectionSpec.projectionStatement := by
  intro I E _ _ _ μ κ joint hm he f hf ⟨C, hC⟩ P Q G D
  let Ω := BackgroundSpec.Point I × ShiftLawSpec.Path E
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let p : Ω → BackgroundSpec.Point I := Prod.fst
  have hp := jointFstPreserving μ joint hm.2.2.1
  let D₀ := residueInvariantField P
  letI : MeasurableSpace (BackgroundSpec.Point I) := Prod.instMeasurableSpace
  have hd₀ : D₀ ≤ (Prod.instMeasurableSpace : MeasurableSpace (BackgroundSpec.Point I)) :=
    (measurableResidueInvariantData P).comap_le
  have hG : G ≤ (Prod.instMeasurableSpace : MeasurableSpace Ω) :=
    (@measurable_fst (BackgroundSpec.Point I) (ShiftLawSpec.Path E) _ _).comap_le
  have hDG : D ≤ G := MeasurableSpace.comap_mono hd₀
  have hD := hDG.trans hG
  have hf2 : MemLp (f ∘ (Prod.snd : Ω → _)) 2 Q :=
    MemLp.of_bound (hf.comp measurable_snd).aestronglyMeasurable C (ae_of_all _ fun x => hC x.2)
  let F := hf2.toLp _
  let V := condExpL2 ℂ ℂ hG F
  let W := condExpL2 ℂ ℂ hD F
  have hW : AEStronglyMeasurable[D] (W : Lp ℂ 2 Q) Q :=
    mem_lpMeas_iff_aestronglyMeasurable.mp W.property
  have hV : AEStronglyMeasurable[G] (V : Lp ℂ 2 Q) Q :=
    mem_lpMeas_iff_aestronglyMeasurable.mp V.property
  -- Both projections lie in the background subspace, where Fourier tests determine them.
  have hEq : (V : Lp ℂ 2 Q) - W = 0 := by
    have hdiff : AEStronglyMeasurable[G] ((V : Lp ℂ 2 Q) - (W : Lp ℂ 2 Q) : Lp ℂ 2 Q) Q :=
      (hV.sub (hW.mono hDG)).congr (Lp.coeFn_sub _ _).symm
    apply backgroundTests_zero hp hdiff
    intro b k q a hb hB t ht
    let T := Lp.compMeasurePreserving p hp t
    have htm : AEStronglyMeasurable[G] T Q :=
      aestronglyMeasurable_comp_Lp hp (Lp.aestronglyMeasurable t)
    change ⟪T, (V : Lp ℂ 2 Q) - W⟫_ℂ = 0
    rw [inner_sub_right, condExpL2_pairing hG htm]
    by_cases ha : pathMonomial a ∘ BackgroundSpec.backgroundShift =ᵐ[P] pathMonomial a
    · have htD : AEStronglyMeasurable[D₀] t P :=
        (measurableInvariantTest hb k q a ha).stronglyMeasurable.aestronglyMeasurable.congr ht.symm
      rw [condExpL2_pairing hD (aestronglyMeasurable_comp_Lp hp htD), sub_self]
    · obtain ⟨hz, hx⟩ := ergodicNoninvariantTests μ κ joint hm he b k q a hb hB ha
      have hT := (Lp.coeFn_compMeasurePreserving t hp).trans (hp.quasiMeasurePreserving.ae_eq_comp ht)
      have h₁ : ⟪T, F⟫_ℂ = 0 := (pairing_eq_integral hf2.coeFn_toLp hT).trans (hx f hf ⟨C, hC⟩)
      rw [h₁, zero_sub, neg_eq_zero]
      let R := residueInvariantData P
      let η := μ.map R
      have hR : MeasurePreserving R P η := ⟨measurableResidueInvariantData P, rfl⟩
      have heD : MeasurableSpace.comap (R ∘ p) inferInstance = D :=
        MeasurableSpace.comap_comp.symm
      have hW' : AEStronglyMeasurable[MeasurableSpace.comap (R ∘ p) inferInstance]
          (W : Lp ℂ 2 Q) Q := by rw [heD]; exact hW
      obtain ⟨w, hw⟩ := pullbackLp (hR.comp hp) hW'
      let u := Lp.compMeasurePreserving R hR w
      have hu : AEStronglyMeasurable[D₀] u P :=
        aestronglyMeasurable_comp_Lp hR (Lp.aestronglyMeasurable w)
      rw [Lp.compMeasurePreserving_comp_apply] at hw
      rw [← hw]
      change ⟪Lp.compMeasurePreservingₗᵢ ℂ p hp t,
        Lp.compMeasurePreservingₗᵢ ℂ p hp u⟫_ℂ = 0
      rw [LinearIsometry.inner_map_map]
      have hzLp : (condExpL2 ℂ ℂ hd₀ t : Lp ℂ 2 P) = 0 := by
        apply Lp.ext
        have htce := (Lp.memLp t).condExpL2_ae_eq_condExp (𝕜 := ℂ) hd₀
        rw [Lp.toLp_coeFn] at htce
        exact htce.trans ((condExp_congr_ae ht).trans (hz.trans (Lp.coeFn_zero ℂ 2 P).symm))
      rw [← inner_condExpL2_eq_inner_fun hd₀ t u hu, hzLp, inner_zero_left]
  have hVW : (V : Lp ℂ 2 Q) = W := sub_eq_zero.mp hEq
  have hVeq := hf2.condExpL2_ae_eq_condExp (𝕜 := ℂ) hG
  have hWeq := hf2.condExpL2_ae_eq_condExp (𝕜 := ℂ) hD
  exact hVeq.symm.trans ((congrArg (fun t : Lp ℂ 2 Q => (t : Ω → ℂ)) hVW).eventuallyEq.trans hWeq)


open ProbabilityTheory

private def conditionalDistribProb {Ω A E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (Y : Ω → E) (X : Ω → A) (Q : Measure Ω) [IsFiniteMeasure Q] (z : A) :
    ProbabilityMeasure E :=
  ⟨condDistrib Y X Q z, inferInstance⟩

private theorem measurableConditionalDistribProb {Ω A E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (Y : Ω → E) (X : Ω → A) (Q : Measure Ω) [IsFiniteMeasure Q] :
    Measurable (conditionalDistribProb Y X Q) :=
  (condDistrib Y X Q).measurable.subtype_mk

open private map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private ae_probability_ext measurableFiniteProduct conditionalCongr from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge

private theorem conditionalDistribLaw {Ω A E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {Y : Ω → E} {X : Ω → A} (Q : Measure Ω) [IsFiniteMeasure Q]
    (hY : Measurable Y) (hX : Measurable X) :
    IsConditionalLaw Q (completedField Q (MeasurableSpace.comap X inferInstance)) Y
      (conditionalDistribProb Y X Q ∘ X) := by
  have hK := measurableConditionalDistribProb Y X Q
  refine ⟨(hK.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_eventuallyMeasurableSpace le_rfl, ?_⟩
  rintro s hs t ⟨u, hu, he⟩
  let j : NullMeasurableSpace Ω Q → Ω := id
  have hj : MeasurePreserving j Q.completion Q :=
    ⟨fun _ hs => hs.nullMeasurableSet, (map_completion Q measurable_id).trans Measure.map_id⟩
  have he' : t =ᵐ[Q.completion] u := he
  have hu' := hX.comap_le u hu
  calc
    _ = ∫⁻ x in u, condDistrib Y X Q (X x) s ∂Q.completion := by
      rw [Measure.restrict_congr_set he']
      rfl
    _ = ∫⁻ x in u, condDistrib Y X Q (X x) s ∂Q :=
      hj.setLIntegral_comp_preimage hu' ((Kernel.measurable_coe (condDistrib Y X Q) hs).comp hX)
    _ = Q (u ∩ Y ⁻¹' s) :=
      setLIntegral_condDistrib_of_measurableSet hX hY.aemeasurable hs hu
    _ = _ := (measure_congr (he'.inter (EventuallyEq.rfl (f := Y ⁻¹' s)))).symm

private theorem sameDistrib_of_projection {Ω A B E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {Y : Ω → E} {X : Ω → A} {R : Ω → B} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hY : Measurable Y) (hX : Measurable X) (hR : Measurable R)
    (h : ∀ s : Set E, MeasurableSet s →
      Q[(Y ⁻¹' s).indicator (fun _ => (1 : ℂ)) | MeasurableSpace.comap X inferInstance] =ᵐ[Q]
      Q[(Y ⁻¹' s).indicator (fun _ => (1 : ℂ)) | MeasurableSpace.comap R inferInstance]) :
    conditionalDistribProb Y X Q ∘ X =ᵐ[Q] conditionalDistribProb Y R Q ∘ R := by
  apply ae_probability_ext Q
  intro s hs
  let g := (Y ⁻¹' s).indicator (fun _ => (1 : ℂ))
  have hg : Integrable g Q := (integrable_const _).indicator (hY hs)
  have hG := Complex.reCLM.comp_condExp_comm (m := MeasurableSpace.comap X inferInstance) hg
  have hD := Complex.reCLM.comp_condExp_comm (m := MeasurableSpace.comap R inferInstance) hg
  have hRe : Complex.reCLM ∘ g = (Y ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Y ⁻¹' s <;> simp [g, hx]
  rw [hRe] at hG hD
  have hEq := hG.symm.trans (((h s hs).fun_comp Complex.reCLM).trans hD)
  have hprob := (condDistrib_ae_eq_condExp hX hY hs).trans
    (hEq.trans (condDistrib_ae_eq_condExp hR hY hs).symm)
  filter_upwards [hprob] with x hx
  change condDistrib Y X Q (X x) s = condDistrib Y R Q (R x) s
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp hx

private def translatedData {I : Type*} {P : Measure (BackgroundSpec.Point I)} (h : ℤ)
    (x : BackgroundSpec.Point I) : ResidueSpecs.profiniteIntValue × InvariantData P :=
  (ResidueSpecs.translateValue h x.1, invariantData P x)

private theorem translateDataMeasurable {I : Type*} {P : Measure (BackgroundSpec.Point I)} (h : ℤ) :
    Measurable[residueInvariantField P] (translatedData (P := P) h) := by
  have hm : Measurable[residueInvariantField P] (residueInvariantData P) :=
    measurable_iff_comap_le.mpr le_rfl
  exact ((continuous_id.add continuous_const).measurable.comp hm.fst).prodMk hm.snd

private theorem measurableProbabilityEq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    {f g : Ω → ProbabilityMeasure E} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} := by
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet E)
  have hcount : C.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  letI : Countable C := hcount.to_subtype
  have hgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace E) :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have eq : {x | f x = g x} =
      ⋂ s : C, {x | (f x : Measure E) s.val = (g x : Measure E) s.val} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx _; rw [hx]
    · intro hx
      apply ProbabilityMeasure.toMeasure_injective
      exact ext_of_generate_finite C hgen.symm
        (fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht)
        (fun s hs => hx ⟨s, hs⟩) (by simp)
  rw [eq]
  apply MeasurableSet.iInter
  intro s
  have hs : MeasurableSet s.val :=
    le_of_eq hgen _ (MeasurableSpace.measurableSet_generateFrom s.property)
  exact measurableSet_eq_fun ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hf))
    ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hg))

private theorem descendAllSites {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (hμ : BackgroundSpec.IsAllowedBackground μ)
    (κ : BackgroundSpec.Site I → ProbabilityMeasure E) (hκ : Measurable κ)
    (k' : ResidueSpecs.profiniteIntValue × InvariantData (μ : Measure (BackgroundSpec.Point I)) →
      ProbabilityMeasure E) (hk' : Measurable k')
    (h0 : (fun x => ModelSpec.siteLaws κ x 0) =ᵐ[(μ : Measure (BackgroundSpec.Point I))]
      fun x => k' (residueInvariantData μ x)) :
    ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)), ∀ h : ℤ,
      ModelSpec.siteLaws κ x h = k' (translatedData h x) := by
  let P := (μ : Measure (BackgroundSpec.Point I))
  let T := @BackgroundSpec.backgroundShift I
  let L (h : ℤ) (x : BackgroundSpec.Point I) :=
    ModelSpec.siteLaws κ x h = k' (translatedData h x)
  have hT : MeasurePreserving T P P := preserving_backgroundShift μ hμ
  have hstep (h : ℤ) : ∀ᵐ x ∂P, L (h + 1) x = L h (T x) := by
    filter_upwards [aeInvariantDataShift P] with x hx
    change invariantData (μ : Measure (BackgroundSpec.Point I)) (T x) = invariantData μ x at hx
    have hz : ResidueSpecs.translateValue h (T x).1 = ResidueSpecs.translateValue (h + 1) x.1 := by
      simp [T, BackgroundSpec.backgroundShift, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue,
        add_comm, add_left_comm]
    simp only [L, translatedData, hx, hz, ModelSpec.siteLaws, BackgroundSpec.expandBackground]
    rfl
  have hmeas (h : ℤ) : MeasurableSet {x | L h x} := by
    apply measurableProbabilityEq
    · exact hκ.comp ((continuous_fst.add continuous_const).prodMk
        (continuous_snd.fst.prodMk ((continuous_apply h).comp continuous_snd.snd))).measurable
    · exact hk'.comp ((translateDataMeasurable (P := P) h).mono
        (measurableResidueInvariantData P).comap_le le_rfl)
  have step (h : ℤ) : (∀ᵐ x ∂P, L (h + 1) x) ↔ ∀ᵐ x ∂P, L h x := by
    have e : (∀ᵐ x ∂P, L h (T x)) ↔ ∀ᵐ x ∂P, L h x := by
      have e := ae_map_iff (μ := P) hT.measurable.aemeasurable (hmeas h)
      rw [hT.map_eq] at e
      exact e.symm
    exact (eventually_congr ((hstep h).mono fun _ hx => Iff.of_eq hx)).trans e
  apply ae_all_iff.mpr
  intro h
  induction h using Int.induction_on with
  | zero =>
    simpa [EventuallyEq, L, translatedData, residueInvariantData, ErgodicProjectionSpec.residueInvariantData,
      ResidueSpecs.translateValue, ResidueSpecs.diagonalValue] using h0
  | succ n ih => exact (step n).mpr ih
  | pred n ih =>
    have ih' : ∀ᵐ x ∂P, L ((-(n : ℤ) - 1) + 1) x := by rw [sub_add_cancel]; exact ih
    change ∀ᵐ x ∂P, L (-(n : ℤ) - 1) x
    exact (step (-(n : ℤ) - 1)).mp ih'


theorem ergodicKernelDescent : ErgodicProjectionSpec.kernelDescentStatement := by
  intro I E _ _ _ μ κ joint hm he P Q D
  let Ω := BackgroundSpec.Point I × ShiftLawSpec.Path E
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let p : Ω → BackgroundSpec.Point I := Prod.fst
  let X : Ω → E := fun x => x.2 0
  let R := residueInvariantData P ∘ p
  have hp := jointFstPreserving μ joint hm.2.2.1
  have hX : Measurable X := (measurable_pi_apply (0 : ℤ)).comp measurable_snd
  have hR : Measurable R := (measurableResidueInvariantData P).comp measurable_fst
  let : Nonempty E := ⟨X (nonempty_of_isProbabilityMeasure Q).some⟩
  let k' := conditionalDistribProb X R Q
  have hk' : Measurable k' := measurableConditionalDistribProb X R Q
  -- Disintegrate the site at zero over the smaller field, then transport by stationarity.
  have h0Q : (fun x : Ω => ModelSpec.siteLaws κ x.1 0) =ᵐ[Q] k' ∘ R := by
    have hfull := conditionalDistribLaw Q hX hp.measurable
    have hsite := (ModelSampling.conditionalProbabilities μ κ joint hm).1 0
    have hambient : completedField Q (MeasurableSpace.comap p inferInstance) ≤
        completedField Q (Prod.instMeasurableSpace : MeasurableSpace Ω) := by
      rintro s ⟨t, ht, htEq⟩
      exact ⟨t, hp.measurable.comap_le t ht, htEq⟩
    have hK := RecoveryBridge.conditionalLawUnique joint _ hambient X _ _ hsite hfull
    refine hK.trans (sameDistrib_of_projection hX hp.measurable hR ?_)
    intro s hs
    let f : ShiftLawSpec.Path E → ℂ :=
      ((fun y : ShiftLawSpec.Path E => y 0) ⁻¹' s).indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator ((measurable_pi_apply (0 : ℤ)) hs)
    have hb : ∀ y, ‖f y‖ ≤ (1 : ℝ) := by
      intro y
      by_cases hy : y 0 ∈ s <;> simp [f, hy]
    have hproj := ergodicConditionalProjection μ κ joint hm he f hf ⟨1, hb⟩
    have heR : MeasurableSpace.comap R (Prod.instMeasurableSpace :
        MeasurableSpace (ResidueSpecs.profiniteIntValue × InvariantData P)) =
        MeasurableSpace.comap p (residueInvariantField P) :=
      MeasurableSpace.comap_comp.symm
    have htest : (X ⁻¹' s).indicator (fun _ => (1 : ℂ)) = f ∘ (Prod.snd : Ω → _) := by
      funext x
      by_cases hx : x.2 0 ∈ s <;> simp [f, X, hx]
    rw [heR, htest]
    exact hproj
  have h0 : (fun x => ModelSpec.siteLaws κ x 0) =ᵐ[P] k' ∘ residueInvariantData P := by
    have hs : MeasurableSet {x : BackgroundSpec.Point I |
        ModelSpec.siteLaws κ x 0 = k' (residueInvariantData P x)} := by
      apply measurableProbabilityEq
      · exact hm.2.1.comp ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.fst.prodMk ((continuous_apply (0 : ℤ)).comp continuous_snd.snd))).measurable
      · exact hk'.comp (measurableResidueInvariantData P)
    have h0' := (ae_map_iff hp.measurable.aemeasurable hs).2 h0Q
    rwa [hp.map_eq] at h0'
  have hall := descendAllSites μ hm.1 κ hm.2.1 k' hk' h0
  refine ⟨k', hk', hall, ?_⟩
  intro J
  let K : Ω → ShiftLawSpec.Path (ProbabilityMeasure E) :=
    fun x h => k' (translatedData (P := P) h x.1)
  let D₀ := MeasurableSpace.comap p (residueInvariantField P)
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  have hKD : Measurable[D₀] K := by
    have hp' : @Measurable Ω (BackgroundSpec.Point I) D₀ (residueInvariantField P) p :=
      @measurable_iff_comap_le _ _ D₀ (residueInvariantField P) p |>.mpr le_rfl
    exact @Measurable.of_eval _ _ _ D₀ _ K fun h =>
      (hk'.comp (translateDataMeasurable h)).comp hp'
  have hprod : Measurable[D₀] (finiteKernelProduct K J) :=
    @measurableFiniteProduct Ω E D₀ _ K hKD J
  have hsmall : D ≤ completedField Q (MeasurableSpace.comap p inferInstance) := by
    rintro s ⟨t, ht, heq⟩
    exact ⟨t, MeasurableSpace.comap_mono (measurableResidueInvariantData P).comap_le t ht, heq⟩
  have hKae : ModelSpec.siteLaws κ ∘ p =ᵐ[Q] K :=
    (hp.quasiMeasurePreserving.ae hall).mono fun x hx => funext hx
  have hBlockEq : finiteKernelProduct (ModelSpec.siteLaws κ ∘ p) J =ᵐ[Q] finiteKernelProduct K J :=
    hKae.mono fun x hx => by
      apply ProbabilityMeasure.toMeasure_injective
      exact congrArg (fun g : ShiftLawSpec.Path (ProbabilityMeasure E) =>
        Measure.pi (fun i : J => (g i : Measure E))) hx
  have hBlock := conditionalCongr (hm.2.2.2 J) hBlockEq
  exact ⟨hprod.mono le_eventuallyMeasurableSpace le_rfl,
    fun s hs t ht => hBlock.2 s hs t (hsmall t ht)⟩

end

end ArithmeticShiftLaws
