import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Projective

namespace PC2D1.FND06.D01_01.Expected
open PC2D1.FND06.Projective
universe u v w

def sigma_iUnion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (n : ℕ+)
    {ι : Type w} [Countable ι] {A : ι → Set X},
    (∀ i, sigma n (A i)) → sigma n (⋃ i, A i)

def sigma_iInter : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (n : ℕ+)
    {ι : Type w} [Countable ι] {A : ι → Set X},
    (∀ i, sigma n (A i)) → sigma n (⋂ i, A i)

def sigma_preimage : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] 
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (n : ℕ+) {f : X → Y} {A : Set Y}, Measurable f → sigma n A → sigma n (f ⁻¹' A)

def pi_iUnion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (n : ℕ+)
    {ι : Type w} [Countable ι] {A : ι → Set X},
    (∀ i, pi n (A i)) → pi n (⋃ i, A i)

def pi_iInter : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (n : ℕ+)
    {ι : Type w} [Countable ι] {A : ι → Set X},
    (∀ i, pi n (A i)) → pi n (⋂ i, A i)

def pi_preimage : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] 
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (n : ℕ+) {f : X → Y} {A : Set Y}, Measurable f → pi n A → pi n (f ⁻¹' A)

def delta_iUnion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (n : ℕ+)
    {ι : Type w} [Countable ι] {A : ι → Set X},
    (∀ i, delta n (A i)) → delta n (⋃ i, A i)

def delta_iInter : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (n : ℕ+)
    {ι : Type w} [Countable ι] {A : ι → Set X},
    (∀ i, delta n (A i)) → delta n (⋂ i, A i)

def delta_preimage : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] 
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (n : ℕ+) {f : X → Y} {A : Set Y}, Measurable f → delta n A → delta n (f ⁻¹' A)

def sigma_projection : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] 
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    (n : ℕ+) {F : Set (X × Y)}, sigma n F → sigma n (Prod.fst '' F)

def sigma_witness : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] 
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [Uncountable Y]
    (n : ℕ+) (A : Set X),
    sigma (n + 1) A ↔ ∃ F : Set (X × Y), pi n F ∧ A = Prod.fst '' F

def analytic_witness : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] 
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [Uncountable Y]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] (A : Set X),
    sigma 1 A ↔ ∃ F : Set (X × Y), MeasurableSet F ∧ A = Prod.fst '' F

def promotion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (n : ℕ+) {A : Set X},
    sigma n A ∨ pi n A → delta (n + 1) A

end PC2D1.FND06.D01_01.Expected
