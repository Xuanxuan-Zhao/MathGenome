import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SmoothPresentation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_01

noncomputable section
set_option maxHeartbeats 1600000
open FourVolumes.AN05
namespace JointExpansions.AN19.ExtensionSpec
open AlgebraicSpec ParameterSpec JetSpec
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
  {m : ℕ}

def difference (a : R) (P : R →+ M) : R →+ M where
  toFun x := P (a*x) - a • P x
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, map_add, smul_add, add_sub_add_comm]

def orderLt : ℕ → (R →+ M) → Prop
  | 0, P => P = 0
  | k+1, P => ∀ a, orderLt k (difference a P)

def bounded (c : ℂ →+* R) (k : ℕ) (P : R →+ M) : Prop :=
  (∀ u, difference (c u) P = 0) ∧ orderLt (k+1) P

def word (α : MultiIndex m) :=
  (List.finRange m).flatMap fun i => List.replicate (α i) i

/-- Applying the functional to the product of second-minus-first coordinates. -/
def moment (z : Fin m → R) (P : R →+ M) (α : MultiIndex m) : M :=
  ((word α).foldr (fun i => difference (z i)) P) 1

/-- Universal property of the free principal parts module, tested on all
target modules. A functional on the free module is specified by its values
on the increment monomials. -/
def freeParts (c : ℂ →+* R) (z : Fin m → R) : Prop :=
  ∀ (k : ℕ) (N : Type) [AddCommGroup N] [Module R N] (b : Indices m k → N),
    ∃! P : R →+ N, bounded c k P ∧ ∀ α, moment z P α.val = b α

def dualFrame (c : ℂ →+* R) (z : Fin m → R) (d : Fin m → localOperators c) : Prop :=
  (∀ i, (∀ x y, (d i).val (x*y) = x * (d i).val y + y * (d i).val x) ∧
    ∀ j, (d i).val (z j) = if i = j then 1 else 0) ∧
  ∀ k : ℕ, ∀ α : Indices m k,
    let P := ((word α.val).map d).prod
    P ∈ localOrder c k ∧ ∀ β : Indices m k,
      moment z P.val β.val = if α = β then (multiFactorial α.val : R) else 0

def scale (c : ℂ →+* R) (a : R) (P : localOperators c) : localOperators c :=
  ⟨AddMonoid.End.mulLeft a * P.val, by
    refine ⟨fun u x => ?_, ?_⟩
    · change a * P.val (c u * x) = c u * (a * P.val x)
      rw [P.property.1, mul_left_comm]
    · obtain ⟨k,hk⟩ := P.property.2
      refine ⟨_, OperatorSpec.below_product 1 k ?_ hk⟩
      intro b
      change AddMonoid.End.mulLeft a * AddMonoid.End.mulLeft b -
        AddMonoid.End.mulLeft b * AddMonoid.End.mulLeft a = 0
      apply sub_eq_zero.mpr
      exact AddMonoidHom.ext fun x => mul_left_comm a b x⟩

section
variable {S : Type} [CommRing S] (c : ℂ →+* R) (φ : R →+* S)
  (E : localOperators c →+* localOperators (φ.comp c))

def pureOp (b : S) (P : localOperators c) :=
  scale (φ.comp c) b (E P)

/-- Tensor product by its universal property for biadditive balanced maps.
Right multiplication on pure tensors and the image filtration are explicit. -/
def filteredTensor : Prop :=
  (∀ (N : Type) [AddCommGroup N] (f : S →+ localOperators c →+ N),
    (∀ b a P, f (b * φ a) P = f b (scale c a P)) →
    ∃! L : localOperators (φ.comp c) →+ N, ∀ b P, L (pureOp c φ E b P) = f b P) ∧
  (∀ b P Q, pureOp c φ E b (P*Q) = pureOp c φ E b P * E Q) ∧
  ∀ k : ℤ, localOrder (φ.comp c) k =
    AddSubgroup.closure {T | ∃ b P, P ∈ localOrder c k ∧ T = pureOp c φ E b P}

def comparison (z : Fin m → R) : Prop :=
  ∃ d : Fin m → localOperators c,
    dualFrame c z d ∧ dualFrame (φ.comp c) (φ ∘ z) (E ∘ d) ∧
    (∀ a P, E (scale c a P) = pureOp c φ E (φ a) P) ∧ filteredTensor c φ E
end

def orderCriterion : Prop :=
  ∀ {S : Type} [CommRing S] (k : ℕ) (P : AddMonoid.End S),
    orderLt k P ↔ P ∈ OperatorSpec.below k

def jetExtension : Prop :=
  ∀ {n : ℕ} (p : affinePoint n), smoothAt p →
    ∃ (m r : ℕ) (e : Fin n ≃ Fin m ⊕ Fin r) (g : Fin r → affinePolynomials n),
      localEquations p = (Ideal.span (Set.range g)).map (algebraMap _ (ambientLocal p.1)) ∧
      system p e g 0 = 0 ∧
      Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0) ∧
      let z := fun i => params p e (MvPolynomial.X i)
      freeParts (R := algebraicLocal p) (algebraicConstants p) z ∧
      ∃ E : operatorExtension p, comparison (R := algebraicLocal p) (S := analyticLocal p)
        (algebraicConstants p) (localComparison p) E.val z
end JointExpansions.AN19.ExtensionSpec
