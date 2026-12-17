import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalEulerLog
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalFactors
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RepresentationClosure
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConvolutionForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace ArithmeticShiftLaws

noncomputable section

open private toArithmeticFunction_pointMass_one from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConvolutionRules

private theorem bundle_convolutionProduct (gs : List (ℕ → ℂ)) :
    toArithmeticFunction (convolutionProduct gs) = (gs.map toArithmeticFunction).prod := by
  induction gs with
  | nil => exact toArithmeticFunction_pointMass_one
  | cons g gs ih =>
    change toArithmeticFunction (dirichletConvolution g (convolutionProduct gs)) =
      toArithmeticFunction g * (gs.map toArithmeticFunction).prod
    rw [toArithmeticFunction_mul, ih]

private theorem primePowerConvolution_of_fintype {F : ℕ → ℂ} {ι : Type} [Fintype ι]
    (c : ι → ℂ) (m : ι → ℕ → ℂ) (η : ι → List (ℕ → ℂ))
    (hm : ∀ i, IsMultiplicative (m i))
    (hη : ∀ i, ∀ f ∈ η i, SupportedOnPrimePowers f)
    (heq : EqOnPositive F
      (fun n => ∑ i, c i * dirichletConvolution (m i) (convolutionProduct (η i)) n)) :
    InPrimePowerConvolutionClass F := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, c ∘ e, m ∘ e, η ∘ e, fun i => hm (e i), fun i => hη (e i), ?_⟩
  intro n hn
  exact (heq n hn).trans (e.sum_comp _).symm

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Embed the scalar coefficients into the representation algebra. -/
private def liftCoefficients : ArithmeticFunction ℂ →+* ArithmeticFunction A where
  toFun f := ⟨fun n => algebraMap ℂ A (f n), by simp⟩
  map_one' := ArithmeticFunction.ext fun n => by
    change algebraMap ℂ A ((1 : ArithmeticFunction ℂ) n) = (1 : ArithmeticFunction A) n
    by_cases h : n = 1 <;> simp [h]
  map_mul' f g := ArithmeticFunction.ext fun n => by
    change algebraMap ℂ A ((f * g) n) =
      ∑ x ∈ n.divisorsAntidiagonal, algebraMap ℂ A (f x.1) * algebraMap ℂ A (g x.2)
    simp only [ArithmeticFunction.mul_apply, map_sum, map_mul]
  map_zero' := ArithmeticFunction.ext fun _ => by
    change algebraMap ℂ A 0 = 0
    exact map_zero _
  map_add' f g := ArithmeticFunction.ext fun n => by
    change algebraMap ℂ A (f n + g n) = algebraMap ℂ A (f n) + algebraMap ℂ A (g n)
    exact map_add _ _ _

private theorem liftCoefficients_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    (liftCoefficients (A := A) f) n = algebraMap ℂ A (f n) := rfl

omit [Algebra ℂ A] in
private theorem bundle_coe (f : ArithmeticFunction A) : toArithmeticFunction (⇑f) = f := by
  ext n
  rcases n with _ | n
  · simp
  · exact toArithmeticFunction_apply _ (Nat.succ_pos _)

private theorem liftCoefficients_bundle (f : ℕ → ℂ) :
    (liftCoefficients (A := A)) (toArithmeticFunction f) =
      toArithmeticFunction (fun n => algebraMap ℂ A (f n)) := by
  ext n
  rcases n with _ | n
  · simp
  · simp only [liftCoefficients_apply, toArithmeticFunction_apply _ (Nat.succ_pos _)]

private def evaluateCoefficient (n : ℕ) : ArithmeticFunction A →ₗ[ℂ] A where
  toFun f := f n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem eval_constant_mul_lift (L : A →ₗ[ℂ] ℂ)
    (a : A) (f : ArithmeticFunction ℂ) (n : ℕ) :
    (L.comp (evaluateCoefficient n)) (algebraMap A (ArithmeticFunction A) a *
      liftCoefficients f) = L a * f n := by
  change L ((algebraMap A (ArithmeticFunction A) a * liftCoefficients f : ArithmeticFunction A) n) = _
  rw [← Algebra.smul_def, ArithmeticFunction.smul_map, liftCoefficients_apply]
  change L (a * algebraMap ℂ A (f n)) = _
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem local_observation [FiniteDimensional ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (V : ℕ → A) (L : A →ₗ[ℂ] ℂ)
    (hV : IsMultiplicative V) (b : ℕ) (hb : 0 < b)
    (hnil : (RingHom.ker χ.toRingHom) ^ b = ⊥) :
    InPrimePowerConvolutionClass (observe V L) := by
  classical
  obtain ⟨H, hH, _, _, hexp⟩ := LocalEulerLog.expansion χ V hV b hb hnil
  let ι := Fin (Module.finrank ℂ A)
  let e : Module.Basis ι ℂ A := Module.finBasis ℂ A
  let η (i : ι) (n : ℕ) : ℂ := e.repr (H n) i
  let m (n : ℕ) : ℂ := χ (V n)
  let M := toArithmeticFunction m
  let J := Σ j : Fin b, Fin (j : ℕ) → ι
  let monomial (j : ℕ) (σ : Fin j → ι) : ArithmeticFunction ℂ :=
    ∏ k, toArithmeticFunction (η (σ k))
  let coefficient (j : ℕ) (σ : Fin j → ι) : A := ∏ k, e (σ k)
  let term (j : ℕ) (σ : Fin j → ι) : ArithmeticFunction A :=
    algebraMap A (ArithmeticFunction A) (coefficient j σ) * liftCoefficients (monomial j σ)
  let scale (j : ℕ) : ℂ := 1 / (j.factorial : ℂ)
  have hm : IsMultiplicative m :=
    ⟨by simp [m, hV.1], fun u v hu hv hc => by simp [m, hV.2 u v hu hv hc]⟩
  have hη (i : ι) : SupportedOnPrimePowers (η i) := by
    intro n hn hp
    simp [η, hH n hn hp]
  -- Expand the labels in a fixed basis of the local algebra.
  have hcoords : toArithmeticFunction H =
      ∑ i : ι, algebraMap A (ArithmeticFunction A) (e i) *
        liftCoefficients (toArithmeticFunction (η i)) := by
    ext n
    rcases n with _ | n
    · simp
    · let T := evaluateCoefficient (A := A) (n + 1)
      change T (toArithmeticFunction H) = T _
      rw [map_sum]
      change toArithmeticFunction H (n + 1) = ∑ i : ι,
        (algebraMap A (ArithmeticFunction A) (e i) *
          liftCoefficients (toArithmeticFunction (η i)) : ArithmeticFunction A) (n + 1)
      rw [toArithmeticFunction_apply _ (Nat.succ_pos _), ← e.sum_repr (H (n + 1))]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Algebra.smul_def, ArithmeticFunction.smul_map, liftCoefficients_apply,
        toArithmeticFunction_apply _ (Nat.succ_pos _), smul_eq_mul, mul_comm,
        ← Algebra.smul_def]
  have hpower (j : ℕ) : (toArithmeticFunction H) ^ j =
      ∑ σ : Fin j → ι, term j σ := by
    rw [hcoords, Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [term, coefficient, monomial, Finset.prod_mul_distrib, map_prod]
  -- A word of basis indices gives one ordered list of scalar factors.
  let list (x : J) : List (ℕ → ℂ) := List.ofFn (fun k => η (x.2 k))
  let c (x : J) : ℂ := scale x.1 * L (coefficient x.1 x.2)
  refine primePowerConvolution_of_fintype (ι := J) c (fun _ => m) list (fun _ => hm) ?_ ?_
  · intro x f hf
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hf
    exact hη (x.2 k)
  · intro n hn
    let T := L.comp (evaluateCoefficient n)
    have hVn : V n = (liftCoefficients (A := A) M * UnitLog.exp b (toArithmeticFunction H)) n := by
      rw [hexp n hn, liftCoefficients_bundle]
      have h := congrArg (fun g : ArithmeticFunction A => g n)
        (toArithmeticFunction_mul (fun k => algebraMap ℂ A (m k))
          (⇑(UnitLog.exp b (toArithmeticFunction H))))
      simpa only [toArithmeticFunction_apply _ hn, bundle_coe] using h
    change L (V n) = _
    rw [hVn]
    change T (liftCoefficients M * UnitLog.exp b (toArithmeticFunction H)) = _
    change _ = ∑ x : (Σ j : Fin b, Fin (j : ℕ) → ι),
      c x * dirichletConvolution m (convolutionProduct (list x)) n
    rw [Fintype.sum_sigma]
    simp only [UnitLog.exp, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, map_sum,
      Algebra.mul_smul_comm, map_smul, hpower, c, scale, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_assoc]
    congr 1
    change T (liftCoefficients M * term j σ) =
      L (coefficient j σ) * dirichletConvolution m (convolutionProduct (List.ofFn
        (fun k => η (σ k)))) n
    rw [show liftCoefficients M * term j σ =
      algebraMap A (ArithmeticFunction A) (coefficient j σ) *
        liftCoefficients (M * monomial j σ) by simp [term, map_mul, mul_left_comm],
      eval_constant_mul_lift L, ← toArithmeticFunction_apply
        (dirichletConvolution m (convolutionProduct (List.ofFn (fun k => η (σ k))))) hn,
      toArithmeticFunction_mul, bundle_convolutionProduct, List.map_ofFn, List.prod_ofFn]
    rfl

theorem scalarClass_subset_primePowerConvolution {F : ℕ → ℂ} (hF : InScalarClass F) :
    InPrimePowerConvolutionClass F := by
  classical
  obtain ⟨_, W, _, _, _, _, V, L, hV, hF⟩ := hF
  by_cases hdim : 0 < Module.finrank ℂ W
  · obtain ⟨D⟩ := localFactors W hdim
    let Vj (j : Fin D.count) (n : ℕ) := D.project j (V n)
    let Lj (j : Fin D.count) : (D.factor j).Carrier →ₗ[ℂ] ℂ :=
      L.comp (D.equiv.symm.toLinearMap.comp
        (LinearMap.single ℂ (fun i => (D.factor i).Carrier) j))
    have hlocal (j : Fin D.count) : InPrimePowerConvolutionClass (observe (Vj j) (Lj j)) := by
      let P := D.project j
      have hP : Function.Surjective P := by
        intro a
        refine ⟨D.embed j a, ?_⟩
        change D.equiv (D.equiv.symm (Pi.single j a)) j = a
        simp
      let : FiniteDimensional ℂ (D.factor j).Carrier :=
        FiniteDimensional.of_surjective P.toLinearMap hP
      have hVj : IsMultiplicative (Vj j) :=
        ⟨by simp [Vj, hV.1], fun u v hu hv hc => by simp [Vj, hV.2 u v hu hv hc]⟩
      apply local_observation (D.factor j).scalar (Vj j) (Lj j) hVj D.exponent D.exponent_pos
      rw [← (D.factor j).ideal_eq_ker]
      exact D.ideal_pow_eq_bot j
    simp only [InPrimePowerConvolutionClass, ConvolutionRulesSpec.InPrimePowerConvolutionClass]
      at hlocal
    choose k c m η hm hη heq using hlocal
    refine primePowerConvolution_of_fintype (ι := Σ j, Fin (k j))
      (fun i => c i.1 i.2) (fun i => m i.1 i.2) (fun i => η i.1 i.2)
      (fun i => hm i.1 i.2) (fun i => hη i.1 i.2) ?_
    intro n hn
    change F n = ∑ i : (Σ j, Fin (k j)),
      c i.1 i.2 * dirichletConvolution (m i.1 i.2) (convolutionProduct (η i.1 i.2)) n
    rw [hF n hn, Fintype.sum_sigma]
    simp_rw [← heq _ n hn]
    change L (V n) = ∑ j, (L.comp (D.equiv.symm.toLinearMap.comp
      (LinearMap.single ℂ (fun i => (D.factor i).Carrier) j))) (Vj j n)
    let T := L.comp D.equiv.symm.toLinearMap
    calc
      L (V n) = T (D.equiv (V n)) := by
        change L (V n) = L (D.equiv.symm (D.equiv (V n)))
        rw [D.equiv.symm_apply_apply]
      _ = ∑ j, T (Pi.single j (D.equiv (V n) j)) := by
        rw [← map_sum, LinearMap.sum_single_apply]
  · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp
      (fun h => hdim (Module.finrank_pos_iff.mpr h))
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    intro n hn
    rw [hF n hn]
    change L (V n) = ∑ i : Fin 0, _
    simp [Subsingleton.elim (V n) 0]

theorem scalarClass_iff_primePowerConvolution (F : ℕ → ℂ) :
    InScalarClass F ↔ InPrimePowerConvolutionClass F :=
  ⟨scalarClass_subset_primePowerConvolution, primePowerConvolution_subset_scalarClass⟩

theorem scalarClass_iff_generatedConvolution (F : ℕ → ℂ) :
    InScalarClass F ↔ InGeneratedConvolutionClass F :=
  ⟨fun h => primePowerConvolution_subset_generatedConvolution
    (scalarClass_subset_primePowerConvolution h), generatedConvolution_subset_scalarClass⟩

theorem primePowerConvolution_pointwiseMul {F G : ℕ → ℂ}
    (hF : InPrimePowerConvolutionClass F) (hG : InPrimePowerConvolutionClass G) :
    InPrimePowerConvolutionClass (fun n => F n * G n) :=
  scalarClass_subset_primePowerConvolution (scalarClass_pointwiseMul
    (primePowerConvolution_subset_scalarClass hF) (primePowerConvolution_subset_scalarClass hG))

end
end ArithmeticShiftLaws
