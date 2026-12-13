import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopAnalytic

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open GeoVolumeTwo.AnalyticD
namespace GeoVolumeTwo.SpencerHomComparison
variable {T : TopCat.{0}} {O : Functions T}

structure Operators (O : Functions T) : Prop where
  add : ∀ {U} (a b : Operator O U), DifferentialOperator a → DifferentialOperator b →
    DifferentialOperator (a + b)
  comp : ∀ {U} (a b : Operator O U), DifferentialOperator a → DifferentialOperator b →
    DifferentialOperator (a * b)
  res : ∀ {U V : Opens T} (h : V ≤ U) (a : Operator O U), DifferentialOperator a →
    DifferentialOperator (cut h a)
  mul : ∀ {U} (f : Sec O.F U), DifferentialOperator (times O f)
  field : ∀ {U} (a : Operator O U), VectorField a → DifferentialOperator a

structure Represents (A B : DModule O) where
  F : Sh T
  e : ∀ U, Sec F U →ₗ[ℂ] Family A B U
  inj : ∀ U, Function.Injective (e U)
  range : ∀ U f, f ∈ Set.range (e U) ↔ LocalHom A B f
  res : ∀ U V (h : V ≤ U) s (W : Set.Iic V),
    e V (restrict F h s) W = e U s ⟨W.val,W.property.trans h⟩

structure Augmented (P : ℕ → DModule O) where
  d : ∀ q U, Sec (P (q+1)).F U →+ Sec (P q).F U
  aug : ∀ U, Sec (P 0).F U →+ Sec O.F U
  linear : ∀ q U (a : Operator O U), DifferentialOperator a → ∀ s,
    d q U ((P (q+1)).act a s) = (P q).act a (d q U s)
  restrict_d : ∀ q U V (h : V ≤ U) s,
    restrict (P q).F h (d q U s) = d q V (restrict (P (q+1)).F h s)
  aug_linear : ∀ U (a : Operator O U), DifferentialOperator a → ∀ s,
    aug U ((P 0).act a s) = a ⟨U,show U ≤ U from le_rfl⟩ (aug U s)
  restrict_aug : ∀ U V (h : V ≤ U) s,
    restrict O.F h (aug U s) = aug V (restrict (P 0).F h s)
  onto : ∀ U, Function.Surjective (aug U)
  square : ∀ q U s, d q U (d (q+1) U s) = 0
  aug_d : ∀ U s, aug U (d 0 U s) = 0
  exact : ∀ q U s, d q U s = 0 → ∀ x ∈ U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧
    ∃ t, d (q+1) V t = restrict (P (q+1)).F h s
  exact₀ : ∀ U s, aug U s = 0 → ∀ x ∈ U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧
    ∃ t, d 0 V t = restrict (P 0).F h s

open Classical in
def LocalBases (P : ℕ → DModule O) (n : ℕ) : Prop :=
  ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∀ q,
    ∃ b : (Fin q ↪o Fin n) → Sec (P q).F U,
    ∀ V (h : V ≤ U) (s : Sec (P q).F V), ∃! a : (Fin q ↪o Fin n) → Operator O V,
      (∀ i, DifferentialOperator (a i)) ∧
      s = ∑ i, (P q).act (a i) (restrict (P q).F h (b i))

def PreHom {P : ℕ → DModule O} (C : Augmented P) (M : DModule O)
    (K : CochainComplex (Sh T) ℤ) : Prop :=
  (∀ i : ℤ, i < 0 → IsZero (K.X i)) ∧
  ∃ e : ∀ (q : ℕ) U, Sec (K.X q) U →ₗ[ℂ] Family (P q) M U,
    (∀ q U, Function.Injective (e q U)) ∧
    (∀ q U f, f ∈ Set.range (e q U) ↔ LocalHom (P q) M f) ∧
    (∀ q U V (h : V ≤ U) s (W : Set.Iic V),
      e q V (restrict (K.X q) h s) W = e q U s ⟨W.val,W.property.trans h⟩) ∧
    ∀ q U s (W : Set.Iic U) t,
      e (q+1) U ((K.d q (↑(q+1 : ℕ))).hom.app (op U) s) W t =
        e q U s W (C.d q W.val t)

def Comparison : Prop :=
  ∀ {T : TopCat.{0}} {O : Functions T}, Operators O →
    (∀ A B : DModule O, Nonempty (Represents A B)) →
    ∀ (M B : DModule O), StructureModule B → ∀ (J : Resolution M)
      (L : CochainComplex (Sh T) ℤ), HomComplex B J L →
    ∀ (P : ℕ → DModule O) (C : Augmented P) (n : ℕ), LocalBases P n →
    ∀ K, PreHom C M K → Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj K)

end GeoVolumeTwo.SpencerHomComparison
