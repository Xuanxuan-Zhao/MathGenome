import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealAffine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Normalization
import MathGenome.Internal.AlgebraCore.P103.Ch06.AffineIntegralClosureFinite
import MathGenome.Internal.AlgebraCore.P103.Ch04.IntegralDimension
import Mathlib.RingTheory.FinitePresentation

namespace JointGeometry.RealAffine

noncomputable section

private theorem normalization_finite_and_finiteType
    (A : Type*) [CommRing A] [IsDomain A] [Algebra ℝ A] [Algebra.FiniteType ℝ A] :
    Module.Finite A (normalization A) ∧ Algebra.FiniteType ℝ (normalization A) := by
  obtain ⟨hfin, htype, _⟩ :=
    P103.Ch06.AffineIntegralClosureFinite.affine_integral_closure ℝ A
      (FractionRing A) (FractionRing A)
  exact ⟨hfin, htype⟩

theorem normalization_finite : Specs.JointGeometry.RealAffine.normalization_finiteType := by
  intro A _ _ _ _
  exact (normalization_finite_and_finiteType A).1

theorem normalization_presentation :
    Specs.JointGeometry.RealAffine.normalization_presentationType := by
  intro A _ _ _ _
  let : Algebra.FinitePresentation ℝ (normalization A) :=
    Algebra.FinitePresentation.of_finiteType.mp (normalization_finite_and_finiteType A).2
  exact Algebra.FinitePresentation.out

theorem normalization_presentation_points :
    Specs.JointGeometry.RealAffine.normalization_presentation_pointsType := by
  intro A _ _ _ n π hπ
  let I := RingHom.ker π.toRingHom
  let q := Ideal.Quotient.mkₐ ℝ I
  let E : (Poly n ⧸ I) ≃ₐ[ℝ] normalization A := Ideal.quotientKerAlgEquivOfSurjective hπ
  let toPoint (φ : realPoints (normalization A)) : zeroLocus (I : Set (Poly n)) :=
    ⟨fun i => φ (π (MvPolynomial.X i)), by
      intro p hp
      change MvPolynomial.aeval ((φ.comp π) ∘ MvPolynomial.X) p = 0
      rw [← MvPolynomial.aeval_unique (φ.comp π)]
      have hp0 : π p = 0 := hp
      change φ (π p) = 0
      rw [hp0]
      exact map_zero (φ : normalization A →ₐ[ℝ] ℝ)⟩
  let fromPoint (x : zeroLocus (I : Set (Poly n))) : realPoints (normalization A) :=
    (Ideal.Quotient.liftₐ I (MvPolynomial.aeval x.val) (fun p hp => x.property p hp)).comp
      E.symm.toAlgHom
  have eval_toPoint (φ : realPoints (normalization A)) (p : Poly n) :
      MvPolynomial.eval (toPoint φ).val p = φ (π p) :=
    DFunLike.congr_fun (MvPolynomial.aeval_unique (φ.comp π)).symm p
  have fromPoint_apply (x : zeroLocus (I : Set (Poly n))) (p : Poly n) :
      fromPoint x (π p) = MvPolynomial.eval x.val p := by
    change fromPoint x (E (q p)) = _
    simp only [fromPoint, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    exact Ideal.Quotient.liftₐ_apply I _ _ p
  refine ⟨⟨toPoint, fromPoint, ?_, ?_⟩, eval_toPoint⟩
  · intro φ
    ext b
    obtain ⟨p, rfl⟩ := hπ b
    exact (fromPoint_apply (toPoint φ) p).trans (eval_toPoint φ p)
  · intro x
    apply Subtype.ext
    funext i
    change fromPoint x (π (MvPolynomial.X i)) = x.val i
    rw [fromPoint_apply, MvPolynomial.eval_X]

private theorem normalizationMap_injective
    (A : Type*) [CommRing A] [IsDomain A] [Algebra ℝ A] :
    Function.Injective (normalizationMap A) :=
  fun _ _ h => IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val h)

theorem normalization_dimension : Specs.JointGeometry.RealAffine.normalization_dimensionType := by
  intro A _ _ _
  let f := (normalizationMap A).toRingHom
  have hf : f.IsIntegral := (inferInstance : Algebra.IsIntegral A (normalization A)).isIntegral
  have hker : RingHom.ker f = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot f).mp (normalizationMap_injective A)
  have hd : ringKrullDim (normalization A) = ringKrullDim (A ⧸ RingHom.ker f) :=
    P103.Ch04.IntegralDimension.dimension_eq A (normalization A) f hf
  rw [hker] at hd
  exact hd.trans (RingEquiv.quotientBot A).ringKrullDim

private theorem normalization_clear_denominators
    (A : Type*) [CommRing A] [IsDomain A] [Algebra ℝ A] [Module.Finite A (normalization A)] :
    ∃ a : A, a ≠ 0 ∧ ∀ y : normalization A, ∃ b : A,
      normalizationMap A b = normalizationMap A a * y := by
  classical
  let B := normalization A
  let f : A →ₗ[A] B := Algebra.linearMap A B
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule A B).FG)
  have clear_one (y : B) : ∃ a : A, a ≠ 0 ∧ a • y ∈ f.range := by
    obtain ⟨b, a, ha, h⟩ := IsFractionRing.div_surjective A y.val
    refine ⟨a, nonZeroDivisors.ne_zero ha, b, Subtype.ext ?_⟩
    rw [Algebra.smul_def]
    change algebraMap A (FractionRing A) b = algebraMap A (FractionRing A) a * y.val
    rw [mul_comm, ← h, div_mul_cancel₀ _
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha)]
  have clear_finset (t : Finset B) : ∃ a : A, a ≠ 0 ∧ ∀ y ∈ t, a • y ∈ f.range := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | insert y t _ ih =>
      obtain ⟨a, ha, h⟩ := ih
      obtain ⟨b, hb, hy⟩ := clear_one y
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [mul_smul]
        exact f.range.smul_mem a hy
      · rw [mul_comm, mul_smul]
        exact f.range.smul_mem b (h z hz)
  obtain ⟨a, ha, h⟩ := clear_finset s
  refine ⟨a, ha, fun y => ?_⟩
  have hy : y ∈ Submodule.span A (s : Set B) := hs ▸ Submodule.mem_top
  have hy' : a • y ∈ f.range := by
    induction hy using Submodule.span_induction with
    | mem z hz => exact h z hz
    | zero => simp
    | add z w _ _ hz hw => rw [smul_add]; exact f.range.add_mem hz hw
    | smul r z _ hz => rw [smul_comm]; exact f.range.smul_mem r hz
  obtain ⟨b, hb⟩ := hy'
  refine ⟨b, ?_⟩
  change algebraMap A B b = algebraMap A B a * y
  exact hb.trans (Algebra.smul_def a y)

theorem normalization_principalOpen :
    Specs.JointGeometry.RealAffine.normalization_principalOpenType := by
  intro A _ _ _ _
  let B := normalization A
  let f := normalizationMap A
  let : Module.Finite A B := (normalization_finite_and_finiteType A).1
  obtain ⟨a, ha, hclear⟩ := normalization_clear_denominators A
  have hinj : Function.Injective (Localization.awayMapₐ f a) :=
    IsLocalization.Away.mapₐ_injective_of_injective a (normalizationMap_injective A)
  have hsurj : Function.Surjective (Localization.awayMapₐ f a) :=
    Localization.awayMap_surjective_iff.mpr fun y => by
      obtain ⟨b, hb⟩ := hclear y
      exact ⟨b, 1, by simpa using hb⟩
  let e := AlgEquiv.ofBijective (Localization.awayMapₐ f a) ⟨hinj, hsurj⟩
  have e_apply (b : A) :
      e (algebraMap A (Localization.Away a) b) =
        algebraMap B (Localization.Away (f a)) (f b) := by
    change Localization.awayMap f.toRingHom a (algebraMap A (Localization.Away a) b) = _
    apply IsLocalization.map_eq
  refine ⟨a, ha, ⟨hinj, hsurj⟩, fun φ hφ => ?_⟩
  let φloc : Localization.Away a →ₐ[ℝ] ℝ :=
    IsLocalization.Away.liftAlgHom a (f := φ) (isUnit_iff_ne_zero.mpr hφ)
  let ψ : realPoints B :=
    φloc.comp (e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℝ B (Localization.Away (f a))))
  have hψ : normalizationProjection ψ = φ := by
    ext b
    change φloc (e.symm (algebraMap B (Localization.Away (f a)) (f b))) = φ b
    rw [← e_apply, e.symm_apply_apply]
    exact IsLocalization.Away.lift_eq a (isUnit_iff_ne_zero.mpr hφ) b
  refine ⟨ψ, hψ, fun χ hχ => ?_⟩
  have restrict (θ : realPoints B) (hθ : normalizationProjection θ = φ) (b : A) :
      θ (f b) = φ b := DFunLike.congr_fun hθ b
  ext y
  obtain ⟨b, eq⟩ := hclear y
  have mul_eq (θ : realPoints B) (hθ : normalizationProjection θ = φ) :
      φ a * θ y = φ b := by
    rw [← restrict θ hθ a, ← map_mul, ← eq, restrict θ hθ b]
  exact mul_left_cancel₀ hφ ((mul_eq χ hχ).trans (mul_eq ψ hψ).symm)

end

end JointGeometry.RealAffine
