import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConvolutionRules
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RepresentationClosure
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.TensorProduct.Finite

open scoped TensorProduct BigOperators DualNumber

namespace ArithmeticShiftLaws

noncomputable section

private theorem scalarClass_of_observation {A : Type} [CommRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] {f : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}
    (hV : IsMultiplicative V) (hL : EqOnPositive f (observe V L)) : InScalarClass f :=
  ⟨Module.finrank ℂ A, A, inferInstance, inferInstance, inferInstance, rfl, V, L, hV, hL⟩

theorem scalarClass_multiplicative {f : ℕ → ℂ} (hf : IsMultiplicative f) :
    InScalarClass f :=
  scalarClass_of_observation (L := LinearMap.id) hf (fun _ _ => rfl)

private def dualCoefficient : ℂ[ε] →ₗ[ℂ] ℂ where
  toFun := TrivSqZeroExt.snd
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def dualCoordinates : ℂ[ε] ≃ₗ[ℂ] ℂ × ℂ where
  toFun x := (x.fst, x.snd)
  invFun x := (x.1, x.2)
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem scalarClass_additive {f : ℕ → ℂ} (hf : IsAdditive f) : InScalarClass f := by
  let : FiniteDimensional ℂ ℂ[ε] :=
    Module.Finite.of_surjective dualCoordinates.symm.toLinearMap dualCoordinates.symm.surjective
  let V : ℕ → ℂ[ε] := fun n => (1, f n)
  refine scalarClass_of_observation (V := V) (L := dualCoefficient) ⟨?_, ?_⟩ (fun _ _ => rfl)
  · apply TrivSqZeroExt.ext
    · rfl
    · exact additive_one f hf
  · intro m n hm hn hcop
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul]
      exact (one_mul (1 : ℂ)).symm
    · rw [DualNumber.snd_mul]
      change f (m * n) = 1 * f n + f m * 1
      rw [one_mul, mul_one, add_comm]
      exact hf m n hm hn hcop

private theorem scalarClass_congr {f g : ℕ → ℂ} (hf : InScalarClass f)
    (h : EqOnPositive f g) : InScalarClass g := by
  obtain ⟨_, A, _, _, _, _, V, L, hV, hf⟩ := hf
  exact scalarClass_of_observation (V := V) (L := L) hV (fun n hn => (h n hn).symm.trans (hf n hn))

theorem scalarClass_linearCombination (c d : ℂ) {f g : ℕ → ℂ}
    (hf : InScalarClass f) (hg : InScalarClass g) :
    InScalarClass (fun n => c * f n + d * g n) := by
  obtain ⟨_, A, _, _, _, _, V, L, hV, hf⟩ := hf
  obtain ⟨_, B, _, _, _, _, W, M, hW, hg⟩ := hg
  let T : A × B →ₗ[ℂ] ℂ :=
    c • (L.comp (LinearMap.fst ℂ A B)) + d • (M.comp (LinearMap.snd ℂ A B))
  refine scalarClass_of_observation (V := fun n => (V n, W n)) (L := T) ⟨?_, ?_⟩ ?_
  · exact Prod.ext hV.1 hW.1
  · intro m n hm hn hcop
    exact Prod.ext (hV.2 m n hm hn hcop) (hW.2 m n hm hn hcop)
  · intro n hn
    change c * f n + d * g n = c * L (V n) + d * M (W n)
    rw [hf n hn, hg n hn]
    rfl

section Tensor

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  {V : ℕ → A} {W : ℕ → B}

theorem tensorPointwise_isMultiplicative (hV : IsMultiplicative V) (hW : IsMultiplicative W) :
    IsMultiplicative (fun n => V n ⊗ₜ[ℂ] W n) := by
  refine ⟨?_, ?_⟩
  · change V 1 ⊗ₜ[ℂ] W 1 = 1
    rw [hV.1, hW.1, Algebra.TensorProduct.one_def]
  · intro m n hm hn hcop
    simp only [hV.2 m n hm hn hcop, hW.2 m n hm hn hcop,
      Algebra.TensorProduct.tmul_mul_tmul]

private theorem map_isMultiplicative {R S : Type} [CommRing R] [CommRing S]
    (e : R →+* S) {v : ℕ → R} (hv : IsMultiplicative v) :
    IsMultiplicative (fun n => e (v n)) := by
  refine ⟨by simp [hv.1], ?_⟩
  intro m n hm hn hc
  change e (v (m * n)) = e (v m) * e (v n)
  rw [hv.2 m n hm hn hc, map_mul]

theorem tensorConvolution_isMultiplicative (hV : IsMultiplicative V) (hW : IsMultiplicative W) :
    IsMultiplicative (fun n => ∑ d ∈ n.divisors, V d ⊗ₜ[ℂ] W (n / d)) := by
  let left : A →ₐ[ℂ] A ⊗[ℂ] B := Algebra.TensorProduct.includeLeft
  let right : B →ₐ[ℂ] A ⊗[ℂ] B := Algebra.TensorProduct.includeRight
  have heq : (fun n => ∑ d ∈ n.divisors, V d ⊗ₜ[ℂ] W (n / d)) =
      dirichletConvolution (fun n => left (V n)) (fun n => right (W n)) := by
    funext n
    change _ = ∑ d ∈ n.divisors, left (V d) * right (W (n / d))
    simp only [left, right, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  rw [heq]
  exact dirichletConvolution_isMultiplicative
    (map_isMultiplicative left.toRingHom hV) (map_isMultiplicative right.toRingHom hW)

theorem tensorObservation_exists (L : A →ₗ[ℂ] ℂ) (M : B →ₗ[ℂ] ℂ) :
    ∃ T : A ⊗[ℂ] B →ₗ[ℂ] ℂ, ∀ a b, T (a ⊗ₜ[ℂ] b) = L a * M b := by
  refine ⟨(LinearMap.mul' ℂ ℂ).comp (TensorProduct.map L M), fun a b => ?_⟩
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]

end Tensor

theorem scalarClass_pointwiseMul {f g : ℕ → ℂ} (hf : InScalarClass f) (hg : InScalarClass g) :
    InScalarClass (fun n => f n * g n) := by
  obtain ⟨_, A, _, _, _, _, V, L, hV, hf⟩ := hf
  obtain ⟨_, B, _, _, _, _, W, M, hW, hg⟩ := hg
  obtain ⟨T, hT⟩ := tensorObservation_exists L M
  refine scalarClass_of_observation (L := T) (tensorPointwise_isMultiplicative hV hW) ?_
  intro n hn
  change f n * g n = T (V n ⊗ₜ[ℂ] W n)
  rw [hf n hn, hg n hn, hT]
  rfl

theorem scalarClass_convolution {f g : ℕ → ℂ} (hf : InScalarClass f) (hg : InScalarClass g) :
    InScalarClass (dirichletConvolution f g) := by
  obtain ⟨_, A, _, _, _, _, V, L, hV, hf⟩ := hf
  obtain ⟨_, B, _, _, _, _, W, M, hW, hg⟩ := hg
  obtain ⟨T, hT⟩ := tensorObservation_exists L M
  refine scalarClass_of_observation (L := T) (tensorConvolution_isMultiplicative hV hW) ?_
  intro n hn
  change dirichletConvolution f g n = T (∑ d ∈ n.divisors, V d ⊗ₜ[ℂ] W (n / d))
  rw [dirichletConvolution_congr hf hg n hn, map_sum]
  exact Finset.sum_congr rfl (fun d _ => (hT (V d) (W (n / d))).symm)

private theorem moebius_convolution_constantOne (f : ℕ → ℂ) :
    EqOnPositive (dirichletConvolution moebius (dirichletConvolution constantOne f)) f :=
  fun n hn =>
    (dirichletConvolution_assoc moebius constantOne f n hn).symm.trans
      ((dirichletConvolution_congr moebius_inverse.1 (fun _ _ => rfl) n hn).trans
        ((pointMass_one_unit f).1 n hn))

theorem scalarClass_primePowerSupported {f : ℕ → ℂ} (hf : SupportedOnPrimePowers f) :
    InScalarClass f :=
  scalarClass_congr
    (scalarClass_convolution (scalarClass_multiplicative moebius_isMultiplicative)
      (scalarClass_additive (constantOne_convolution_isAdditive hf)))
    (moebius_convolution_constantOne f)

theorem generatedConvolution_subset_scalarClass {f : ℕ → ℂ}
    (hf : InGeneratedConvolutionClass f) : InScalarClass f :=
  hf {g | InScalarClass g}
    (fun _ => scalarClass_multiplicative) (fun _ => scalarClass_additive)
    (fun _ _ => scalarClass_congr) (fun c d _ _ => scalarClass_linearCombination c d)
    (fun _ _ => scalarClass_convolution)

theorem primePowerConvolution_subset_generatedConvolution {f : ℕ → ℂ}
    (hf : InPrimePowerConvolutionClass f) : InGeneratedConvolutionClass f := by
  obtain ⟨k, c, m, η, hm, hη, heq⟩ := hf
  intro C hmul hadd hcongr hlin hconv
  have hmu := hmul moebius moebius_isMultiplicative
  have hone : (constantOne : ℕ → ℂ) ∈ C :=
    hmul _ ⟨rfl, fun _ _ _ _ _ => by simp [constantOne, CoreSpec.constantOne]⟩
  have hunit : (pointMass 1 : ℕ → ℂ) ∈ C :=
    hcongr _ _ (hconv _ _ hmu hone) moebius_inverse.1
  have hηC (g : ℕ → ℂ) (hg : SupportedOnPrimePowers g) : g ∈ C :=
    hcongr _ _ (hconv _ _ hmu (hadd _ (constantOne_convolution_isAdditive hg)))
      (moebius_convolution_constantOne g)
  have hprod (gs : List (ℕ → ℂ)) (hs : ∀ g ∈ gs, SupportedOnPrimePowers g) :
      convolutionProduct gs ∈ C := by
    induction gs with
    | nil => exact hunit
    | cons g gs ih =>
      exact hconv _ _ (hηC g (hs g (List.mem_cons_self ..)))
        (ih (fun h hh => hs h (List.mem_cons_of_mem _ hh)))
  have hterm (i : Fin k) : dirichletConvolution (m i) (convolutionProduct (η i)) ∈ C :=
    hconv _ _ (hmul _ (hm i)) (hprod _ (hη i))
  have hsum (s : Finset (Fin k)) :
      (fun n => ∑ i ∈ s, c i * dirichletConvolution (m i) (convolutionProduct (η i)) n) ∈ C := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using hadd (fun _ => 0) (fun _ _ _ _ _ => by simp)
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi, one_mul] using hlin (c i) 1 _ _ (hterm i) ih
  exact hcongr _ _ (hsum Finset.univ) (fun n hn => (heq n hn).symm)

theorem primePowerConvolution_subset_scalarClass {f : ℕ → ℂ}
    (hf : InPrimePowerConvolutionClass f) : InScalarClass f :=
  generatedConvolution_subset_scalarClass (primePowerConvolution_subset_generatedConvolution hf)

end
end ArithmeticShiftLaws
