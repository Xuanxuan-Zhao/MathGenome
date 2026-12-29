import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ColumnLifts

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.Columns
open AnalyticSpec OperatorSpec
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {U : Opens X} {r m p : ℕ}

/-- The fixed witnesses in relations, before existential quantification. -/
def corrected (d : Fin r → ℤ) (q : Fin m → ℤ) (c : Fin m → Vec O U r)
    (t : Fin p → ℤ) (v : Fin p → Vec O U m) : Prop :=
  (∀ j, ord O q (t j) (v j) ∧ comb O c (v j) = 0) ∧
  ∀ (V : Opens X) (l : V ≤ U) (k : ℤ) (b : Vec O V m), ord O q k b →
    ord O d (k-1) (comb O (res O l ∘ c) b) →
    ∀ y ∈ V, ∃ (W : Opens X) (w : W ≤ V), y ∈ W ∧ ∃ f : Vec O W p,
      ord O t k f ∧ ord O q (k-1) (res O w b - comb O (res O (w.trans l) ∘ v) f)

def spansKernel (c : Fin m → Vec O U r) (v : Fin p → Vec O U m) : Prop :=
  ∀ (V : Opens X) (l : V ≤ U) (b : Vec O V m),
    comb O (res O l ∘ c) b = 0 → ∀ y ∈ V,
    ∃ (W : Opens X) (w : W ≤ V), y ∈ W ∧
      ∃ f, comb O (res O (w.trans l) ∘ v) f = res O w b

/-- Strict generation of the induced filtration gives generation in every
graded degree by passing to the quotient by the preceding piece. -/
def cancellationType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {U : Opens X} {r m p : ℕ} (d : Fin r → ℤ) (q : Fin m → ℤ)
    (c : Fin m → Vec O U r) (t : Fin p → ℤ) (v : Fin p → Vec O U m),
    (∀ j, ord O d (q j) (c j)) → corrected O d q c t v →
    (∀ y ∈ U, strictAt O y d c q c) ∧ spansKernel O c v

def uniformColumnsType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A n) {U : Opens X}, U ≤ chartDomain e →
    ∀ {r m : ℕ} (d : Fin r → ℤ) (a : Fin m → Vec O U r) (b : Fin m → ℤ),
    (∀ j, ord O d (b j) (a j)) → ∀ x ∈ U,
    ∃ (V : Opens X) (l : V ≤ U), x ∈ V ∧
    ∃ (p : ℕ) (q : Fin p → ℤ) (c : Fin p → Vec O V r) (ι : Fin m ↪ Fin p),
      (∀ j, q (ι j) = b j ∧ c (ι j) = res O l (a j)) ∧
      (∀ j, ord O d (q j) (c j) ∧ ∃ f, c j = comb O (res O l ∘ a) f) ∧
      (∀ y ∈ V, strictAt O y d (res O l ∘ a) q c) ∧
      ∃ (s : ℕ) (t : Fin s → ℤ) (v : Fin s → Vec O V p),
        corrected O d q c t v ∧ spansKernel O c v

end JointExpansions.AN19.Columns
