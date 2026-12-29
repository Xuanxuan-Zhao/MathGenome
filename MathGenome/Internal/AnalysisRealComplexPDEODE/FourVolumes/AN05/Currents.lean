import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Currents

noncomputable section
open TopologicalSpace
open scoped ComplexConjugate
namespace FourVolumes.AN05.Currents

abbrev Current := @FourVolumes.AN05.Current
abbrev typePart := @FourVolumes.AN05.typePart
abbrev CurrentDegree := @FourVolumes.AN05.CurrentDegree
abbrev unitForm := @FourVolumes.AN05.unitForm
abbrev wedgeProduct := @FourVolumes.AN05.wedgeProduct
abbrev wedgePower := @FourVolumes.AN05.wedgePower
abbrev beta := @FourVolumes.AN05.beta
abbrev positivePair := @FourVolumes.AN05.positivePair
abbrev elementaryProduct := @FourVolumes.AN05.elementaryProduct
abbrev StronglyPositive := @FourVolumes.AN05.StronglyPositive
abbrev StronglyPositiveTest := @FourVolumes.AN05.StronglyPositiveTest
abbrev PositiveCurrent := @FourVolumes.AN05.PositiveCurrent
abbrev ClosedCurrent := @FourVolumes.AN05.ClosedCurrent
abbrev weakCurrentLimit := @FourVolumes.AN05.weakCurrentLimit
abbrev currentDDcAction := @FourVolumes.AN05.currentDDcAction
abbrev constantTest := @FourVolumes.AN05.constantTest
abbrev traceAction := @FourVolumes.AN05.traceAction
abbrev RadonOn := @FourVolumes.AN05.RadonOn
abbrev IsTraceMeasure := @FourVolumes.AN05.IsTraceMeasure
abbrev LocalOpen := @FourVolumes.AN05.LocalOpen
abbrev ComplexRestrictions := @FourVolumes.AN05.ComplexRestrictions
abbrev CompatibleRadon := @FourVolumes.AN05.CompatibleRadon
abbrev complexIntegral := @FourVolumes.AN05.complexIntegral
abbrev RepresentsCurrent := @FourVolumes.AN05.RepresentsCurrent
abbrev LocallyBoundedBorel := @FourVolumes.AN05.LocallyBoundedBorel
abbrev IsBorelProduct := @FourVolumes.AN05.IsBorelProduct

variable {n : ℕ} {Ω : Opens (Cn n)}

private theorem split_zero {p q : ℕ} {T : Current Ω} (h : CurrentDegree p q T)
    (φ : TestForm Ω) (b : Bool)
    (hφ : ∀ I J, (I.card = n-p ↔ b = true) → φ I J = 0) :
    T (if b then testDelBar φ else testDel φ) = 0 := by
  rw [h.2.2]
  suffices AN05.typePart (n-p) (n-q) (if b then testDelBar φ else testDel φ) = 0 by
    rw [this, map_zero]
  funext S U
  simp only [AN05.typePart, Pi.zero_apply]
  split
  next hs =>
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, testDel, testDelBar, formDerivative,
        Finset.sum_apply, leftWedge, wedgeWith] <;>
      apply Finset.sum_eq_zero <;> intro j _ <;>
      apply Finset.sum_eq_zero <;> intro I hI <;>
      apply Finset.sum_eq_zero <;> intro J _
    · by_cases he : I = {j} ∧ J = ∅
      · have hc := Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hI)
        have hi : I.card = 1 := by simp [he.1]
        have hle := Finset.card_le_card (Finset.mem_powerset.mp hI)
        rw [hφ (S \ I) (U \ J) (by simp; omega)]
        simp [testZ, testX, testY]
      · simp [dz, basisForm, he]
    · by_cases he : I = ∅ ∧ J = {j}
      · rw [hφ _ _ (by simp [he.1, hs.1])]
        simp [testZBar, testX, testY]
      · simp [dzBar, basisForm, he]
  · rfl

theorem closedComponents {p q : ℕ} {T : Current Ω} (h : CurrentDegree p q T)
    (hc : ClosedCurrent T) (φ : TestForm Ω) :
    T (testDel φ) = 0 ∧ T (testDelBar φ) = 0 := by
  let ψ : TestForm Ω := fun I J => if I.card = n-p then φ I J else 0
  have a : T (testDel ψ) = 0 := split_zero h ψ false (by simp [ψ]; grind)
  have b : T (testDelBar (φ - ψ)) = 0 := split_zero h (φ - ψ) true (by simp [ψ]; grind)
  have c := hc (φ - ψ)
  rw [map_add, b, add_zero] at c
  have d : testDel (φ - ψ) = testDel φ - testDel ψ := by
    funext I J
    simp only [testDel, formDerivative, leftWedge, wedgeWith, Finset.sum_apply,
      Pi.sub_apply, testZ, testX, testY, map_sub, smul_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro K _
    apply Finset.sum_congr rfl
    intro L _
    abel
  rw [d, map_sub, a, sub_zero] at c
  exact ⟨c, by simpa [map_add, c] using hc φ⟩

local instance : ContinuousConstSMul ℂ (SmoothTest Ω ℂ) where
  continuous_const_smul c := (TestFunction.postcompCLM (Ω := Ω) (n := ⊤)
    (c • ContinuousLinearMap.id ℂ ℂ)).continuous

private def liftDerivative (θ : Fin n → CoordForm n ℂ)
    (D : Fin n → SmoothTest Ω ℂ →L[ℂ] SmoothTest Ω ℂ) :
    TestForm Ω →L[ℂ] TestForm Ω :=
  let P : CoordForm n (TestForm Ω →L[ℂ] SmoothTest Ω ℂ) :=
    fun I J => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset (Fin n) => SmoothTest Ω ℂ) J).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset (Fin n) => Finset (Fin n) → SmoothTest Ω ℂ) I)
  let L := formDerivative θ (fun j A => (D j).comp A) P
  ContinuousLinearMap.pi (fun I => ContinuousLinearMap.pi (L I))

private theorem lift_apply (θ : Fin n → CoordForm n ℂ)
    (D : Fin n → SmoothTest Ω ℂ →L[ℂ] SmoothTest Ω ℂ) (φ : TestForm Ω) :
    liftDerivative θ D φ = formDerivative θ (fun j => D j) φ := by
  funext I J
  simp [liftDerivative, formDerivative, leftWedge, wedgeWith, Finset.sum_apply,
    sum_apply]

theorem existsDDc (T : Current Ω) :
    ∃ S : Current Ω, ∀ φ, S φ = currentDDcAction T φ := by
  let X : Fin n → SmoothTest Ω ℂ →L[ℂ] SmoothTest Ω ℂ :=
    fun j => TestFunction.lineDerivCLM ℂ (Pi.single j 1)
  let Y : Fin n → SmoothTest Ω ℂ →L[ℂ] SmoothTest Ω ℂ :=
    fun j => TestFunction.lineDerivCLM ℂ (Pi.single j Complex.I)
  let Z := fun j => (2 : ℂ)⁻¹ • (X j - Complex.I • Y j)
  let W := fun j => (2 : ℂ)⁻¹ • (X j + Complex.I • Y j)
  refine ⟨(T.comp (liftDerivative dx X + liftDerivative dy Y)).comp
    ((Complex.I / 2) • (liftDerivative dzBar W - liftDerivative dz Z)), ?_⟩
  intro φ
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, sub_apply, lift_apply]
  rfl

private theorem coordDeriv (x v : ℂ) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)

private theorem normDeriv (x v : Cn n) :
    lineDeriv ℝ (fun w : Cn n => ∑ i, w i * conj (w i)) x v =
      ∑ i, (v i * conj (x i) + x i * conj (v i)) := by
  unfold lineDeriv
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i _
  simpa [Pi.add_apply, Pi.smul_apply, Complex.real_smul] using
    (coordDeriv (x i) (v i)).fun_mul (coordDeriv (conj (x i)) (conj (v i)))

private theorem normBar (k : Fin n) :
    partialZBar k (fun w : Cn n => ∑ i, w i * conj (w i)) = fun z => z k := by
  funext z
  unfold partialZBar partialX partialY
  rw [normDeriv, normDeriv, Finset.sum_eq_single k, Finset.sum_eq_single k]
  · simp
    ring_nf
    simp [Complex.I_sq]
    ring
  all_goals intros; simp_all

private theorem coordZ (j k : Fin n) (z : Cn n) :
    partialZ j (fun w => w k) z = if k = j then 1 else 0 := by
  have hd (v : Cn n) : lineDeriv ℝ (fun w : Cn n => w k) z v = v k :=
    (coordDeriv (z k) (v k)).deriv
  unfold partialZ partialX partialY
  rw [hd, hd]
  by_cases h : k = j
  · simp [h, Complex.I_mul_I]
  · simp [h]

theorem betaFormula (z : Cn n) : beta n =
    ∑ j, ∑ k, (Complex.I * partialZ j
      (partialZBar k (fun w : Cn n => ∑ i, w i * conj (w i))) z) •
      formWedge (dz j) (dzBar k) := by
  simp [beta, AN05.beta, normBar, coordZ, mul_ite, ite_smul]

end FourVolumes.AN05.Currents
