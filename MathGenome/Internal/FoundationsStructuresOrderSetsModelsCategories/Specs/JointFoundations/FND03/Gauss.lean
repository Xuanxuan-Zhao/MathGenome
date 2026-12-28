import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Tame
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.Algebra.MvPolynomial.Equiv

noncomputable section
namespace JointFoundations.FND03.Valued.Gauss
open MvPolynomial
universe u v w i j
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}
  (h : IsValuedEmbedding A B (algebraMap K L))
  {I : Type i} {J : Type j} (x : I → Lˣ) (y : J → L)

def rationalize (g : Gamma B) : TensorProduct ℤ ℚ (Gamma B ⧸ (valueHom h).range) :=
  TensorProduct.tmul ℤ (1 : ℚ) (QuotientAddGroup.mk g)

def Independent : Prop :=
  LinearIndependent ℚ (fun i => rationalize h (finiteValue B (x i))) ∧
  (letI := (residueMap h).toAlgebra
   AlgebraicIndependent (Residue A) (residue B ∘ y))

def family : I ⊕ J → L := Sum.elim (fun i => ↑(x i)) y

def weight (d : I →₀ ℕ) : Gamma B :=
  d.sum fun i n => n • finiteValue B (x i)

def inequalityType : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)),
    letI := (residueMap h).toAlgebra
    rationalRank h + Algebra.trdeg (Residue A) (Residue B) ≤ Algebra.trdeg K L

def formulaType : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L))
    {I : Type i} {J : Type j} (x : I → Lˣ) (y : J → L), Independent h x y →
    AlgebraicIndependent K (family x y) ∧
    ∀ p : MvPolynomial (I ⊕ J) K, p ≠ 0 →
      let q := sumAlgEquiv K I J p
      let t := fun d e => value B (algebraMap K L ((q.coeff d).coeff e)) + ↑(weight (B := B) x d)
      ∃ d ∈ q.support, ∃ e ∈ (q.coeff d).support,
        value B (aeval (family x y) p) = t d e ∧
        ∀ a ∈ q.support, ∀ b ∈ (q.coeff a).support, t d e ≤ t a b

def sidesType : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L))
    {I : Type i} {J : Type j} (x : I → Lˣ) (y : J → L), Independent h x y →
    let E := IntermediateField.adjoin K (Set.range (family x y))
    letI := (residueMap h).toAlgebra
    (∀ g : Gamma B, (∃ z : Lˣ, (z : L) ∈ E ∧ finiteValue B z = g) ↔
      g ∈ (valueHom h).range ⊔ AddSubgroup.closure (Set.range (finiteValue B ∘ x))) ∧
    Set.image (residue B) (E : Set L) =
      (IntermediateField.adjoin (Residue A) (Set.range (residue B ∘ y)) : Set (Residue B))

def embeddingType : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L))
    {I : Type i} {J : Type j} (x : I → Lˣ) (y : J → L), Independent h x y →
    ∀ {M : Type w} [Field M] [Algebra K M] {C : ValuationSubring M}
      (k : IsValuedEmbedding A C (algebraMap K M))
      (σ : Gamma B →+ Gamma C) (τ : Residue B →+* Residue C),
      StrictMono σ → (∀ g, σ (valueMap h g) = valueMap k g) →
      (∀ r, τ (residueMap h r) = residueMap k r) →
      ∀ (x' : I → Mˣ) (y' : J → M),
      (∀ i, finiteValue C (x' i) = σ (finiteValue B (x i))) →
      (∀ j, residue C (y' j) = τ (residue B (y j))) →
      let E := IntermediateField.adjoin K (Set.range (family x y))
      ∃ f : E →ₐ[K] M,
        (∀ a, f ⟨family x y a, IntermediateField.subset_adjoin K _ (Set.mem_range_self a)⟩ =
          family x' y' a) ∧
        (∀ z : E, value C (f z) = WithTop.map σ (value B z)) ∧
        (∀ z : E, residue C (f z) = τ (residue B z))
end JointFoundations.FND03.Valued.Gauss
