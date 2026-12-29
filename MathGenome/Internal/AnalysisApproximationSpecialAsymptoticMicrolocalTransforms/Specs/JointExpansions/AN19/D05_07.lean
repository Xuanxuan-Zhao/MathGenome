import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.JetExtension
import Mathlib.RingTheory.Flat.Basic

noncomputable section
open scoped TensorProduct
namespace JointExpansions.AN19.Change
open AlgebraicSpec ExtensionSpec ParameterSpec
variable {A B : Type} [CommRing A] [CommRing B] (c : ℂ →+* A)
  (φ : A →+* B) (E : localOperators c →+* localOperators (φ.comp c))

def coeff : A →+* localOperators c where
  toFun a := scale c a 1
  map_one' := Subtype.ext (AddMonoidHom.ext fun x => one_mul x)
  map_zero' := Subtype.ext (AddMonoidHom.ext fun x => zero_mul x)
  map_mul' a b := Subtype.ext (AddMonoidHom.ext fun x => mul_assoc a b x)
  map_add' a b := Subtype.ext (AddMonoidHom.ext fun x => add_mul a b x)

variable {M : Type} [AddCommGroup M] [Module (localOperators c) M]
  (F : ℤ → AddSubgroup M)

def compatible : Prop :=
  ∀ k d : ℤ, ∀ P ∈ localOrder c d, ∀ m ∈ F k, P • m ∈ F (k+d)

def good : Prop :=
  Monotone F ∧ (∃ k, F k = ⊥) ∧ (∀ m, ∃ k, m ∈ F k) ∧ compatible c F ∧
  ∃ (r : ℕ) (d : Fin r → ℤ) (s : Fin r → M), (∀ j, s j ∈ F (d j)) ∧
    ∀ k, ∀ m ∈ F k, ∃ a : Fin r → localOperators c,
      (∀ j, a j ∈ localOrder c (k - d j)) ∧ m - ∑ j, a j • s j ∈ F (k-1)

def gen (m : M) : extendLeft E M := Submodule.Quotient.mk (Finsupp.single m 1)

def piece (k : ℤ) : AddSubgroup (extendLeft E M) :=
  AddSubgroup.closure {v | ∃ (d : ℤ) (P : localOperators (φ.comp c)) (m : M),
    P ∈ localOrder (φ.comp c) d ∧ m ∈ F (k-d) ∧ v = P • gen c φ E m}

def kills (d : ℕ) (P : localOperators c) : Prop :=
  ∀ k, ∀ m ∈ F k, P • m ∈ F (k+d-1)

/-- For u the centered linear form of a covector, this tests the symbol
multiplied by d!, which has the same zero set over ℂ. -/
def characteristic (v : A →+* ℂ) (u : A) : Prop :=
  ∀ d : ℕ, ∀ P ∈ localOrder c d, kills c F d P → v (P.val (u^d)) = 0

def pureM (b : B) (m : M) := coeff (φ.comp c) b • gen c φ E m

/-- Degree k is presented by B tensor F_k modulo the image of B tensor F_(k-1).
The kernel condition uses the quotient map from F_k onto its successive quotient. -/
def filteredChange : Prop :=
  letI := φ.toAlgebra
  letI := Module.compHom M (coeff c)
  ∃ T : B ⊗[A] M ≃+ extendLeft E M,
    (∀ b m, T (b ⊗ₜ[A] m) = pureM c φ E b m) ∧
    ∃ U : ℤ → Submodule A M, (∀ k, (U k).toAddSubgroup = F k) ∧
    ∀ k, let i := (U k).subtype.lTensor B
         let q := (((U (k-1)).comap (U k).subtype).mkQ).lTensor B
         Function.Injective i ∧
         (∀ x, x ∈ piece c φ E F k ↔ ∃ y, T (i y) = x) ∧
         (∀ y, T (i y) ∈ piece c φ E F (k-1) ↔ q y = 0) ∧ Function.Surjective q

def exactChange : Prop :=
  ∀ (L M N : Type) [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module (localOperators c) L] [Module (localOperators c) M] [Module (localOperators c) N]
    (f : L →ₗ[localOperators c] M) (g : M →ₗ[localOperators c] N), Function.Exact f g →
    ∃ (f' : extendLeft E L →ₗ[localOperators (φ.comp c)] extendLeft E M)
      (g' : extendLeft E M →ₗ[localOperators (φ.comp c)] extendLeft E N),
      (∀ l, f' (gen c φ E l) = gen c φ E (f l)) ∧
      (∀ m, g' (gen c φ E m) = gen c φ E (g m)) ∧ Function.Exact f' g'

/-- In centered parameters z this is the full finite cotangent fiber,
including the zero covector. The comparison holds for any family of germs. -/
def fiber (v : A →+* ℂ) {m : ℕ} (z : Fin m → A) : Set (Fin m → ℂ) :=
  {ζ | characteristic c F v (∑ i, c (ζ i) * z i)}

/-- The graded action on pure tensors, expressed modulo the preceding piece. -/
def symbolAction : Prop :=
  ∀ (k d : ℤ) (P : localOperators c), P ∈ localOrder c d →
    ∀ m ∈ F k, ∀ b : B,
      E P • pureM c φ E b m - pureM c φ E b (P • m) ∈ piece c φ E F (k+d-1)

def result (v : B →+* ℂ) : Prop :=
  exactChange c φ E ∧
  ∀ (M : Type) [AddCommGroup M] [Module (localOperators c) M] (F : ℤ → AddSubgroup M),
    good c F → good (φ.comp c) (piece c φ E F) ∧ filteredChange c φ E F ∧
    symbolAction c φ E F ∧
    ∀ {m : ℕ} (z : Fin m → A), fiber c F (v.comp φ) z =
      fiber (φ.comp c) (piece c φ E F) v (φ ∘ z)

set_option maxHeartbeats 1200000 in
def analytificationType : Prop :=
  ∀ {n : ℕ} (p : affinePoint n), smoothAt p →
    ∃ (E : operatorExtension p) (v : analyticLocal p →+* ℂ),
      (∀ b, v (Ideal.Quotient.mk _ b) = FourVolumes.AN05.germValue 0 b) ∧
      result (A := algebraicLocal p) (B := analyticLocal p)
        (algebraicConstants p) (localComparison p) E.val v
end JointExpansions.AN19.Change
