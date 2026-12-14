import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.AnchorCover
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpFailures
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpReach

open Filter

namespace LocalUniformity.SpSupportSpec

open SpRecordsSpec SpRelationSpec SpFailuresSpec
open scoped BigOperators Classical

noncomputable section

universe u v w z j

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
  (G : ComparisonGraph X d V E C)

def members (U : Finset V) : Finset (V × ℕ) :=
  U ×ˢ bandPrimes G.T

def eligible (U : Finset V) (ζ D : ℝ) : Finset (Finset (V × ℕ)) :=
  (members G U).powerset.filter fun F =>
    IsCluster G.windows G.basis G.lattice G.T D F ∧
      ζ * (primeCount G.T : ℝ) ≤ F.card

def supported (U : Finset V) (p q : ℕ) (F : Finset (V × ℕ)) : Finset (V × ℕ) :=
  F.filter fun a => ∃ e ∈ recordsBetween G.incidence U U,
    G.incidence.src e = a.1 ∧ G.incidence.p e = p ∧ G.incidence.q e = q

def supportDiscarded {J : Type j} (U : Finset V) (A : Finset J)
    (covers : J → Finset (Finset (V × ℕ))) (α : ℝ) (ell : ℕ) : Finset E :=
  (recordsBetween G.incidence U U).filter fun e =>
    ∃ j ∈ A, ∃ F ∈ covers j, (G.incidence.src e, ell) ∈ F ∧
      ((supported G U (G.incidence.p e) (G.incidence.q e) F).card : ℝ) < α * F.card

def coverAt (U : Finset V) (ζ D Dout B : ℝ) (cover : Finset (Finset (V × ℕ))) : Prop :=
  (∀ F ∈ cover, F ⊆ members G U ∧ IsCluster G.windows G.basis G.lattice G.T Dout F) ∧
  ((∑ F ∈ cover, F.card : ℕ) : ℝ) ≤ B * (U.card : ℝ) * (primeCount G.T : ℝ) ∧
  ∀ F ∈ eligible G U ζ D, ∀ a ∈ F, ∃ F' ∈ cover, a ∈ F' ∧ F.card ≤ F'.card

def goodRecords (U : Finset V) (A : Finset ℕ)
    (covers : ℕ → Finset (Finset (V × ℕ))) (Dcover : ℕ → ℝ)
    (exceptional : Finset (V × ℕ)) (K α : ℝ) (ell : Label G.T) (R : Finset E) : Prop :=
  R ⊆ recordsBetween G.incidence U U ∧
  (∀ e ∈ R, G.incidence.reverse e ∈ R) ∧
  ∀ e ∈ R,
    (G.incidence.src e, (ell : ℕ)) ∉ exceptional ∧
    (G.incidence.dst e, (ell : ℕ)) ∉ exceptional ∧
    e ∉ supportDiscarded G U A covers α ell ∧
    e ∉ discarded G A Dcover K ell

/-- The covers, deletion estimates, and retained incidences at one scale. -/
def SupportSelection (U : Finset V) (H D₀ c₀ β : ℝ) (L₀ : ℕ)
    (labels : Finset ℕ) (seeds : ℕ → Finset V) (q c a : ℕ) (B : ℝ) : Prop :=
  let n : ℝ := U.card
  let m : ℝ := primeCount G.T
  let S := SpScaleSpec.S G.Y G.windows.length
  let ζ := S ^ (-(30 : ℝ))
  let Kc := H ^ c
  let K := H ^ a
  let D := fun j : ℕ => D₀ * (H ^ q) ^ j
  let Dstar := Kc * D (L₀ + 2)
  let I := Finset.range (L₀ + 4)
  let Dbase := fun j : ℕ => if j ≤ L₀ + 2 then D j else Dstar
  let Dout := fun j : ℕ => Kc * Dbase j
  (H ^ q ≤ B ∧ ∀ j ∈ I, Dbase j ≤ B ∧ Dout j ≤ B) ∧
  ∃ (covers : ℕ → Finset (Finset (V × ℕ))) (exceptional : Finset (V × ℕ)),
    (∀ j ∈ I, coverAt G U ζ (Dbase j) (Dout j) B (covers j)) ∧
    exceptional ⊆ members G U ∧ (exceptional.card : ℝ) ≤ B * n * S ^ (90 : ℕ) ∧
    (∀ b ∈ members G U, b ∉ exceptional →
      IsCluster G.windows G.basis G.lattice G.T (Kc * Dstar)
        (((eligible G U ζ Dstar).filter fun F => b ∈ F).biUnion id)) ∧
    (∀ α : ℝ, 0 ≤ α →
      (∑ ell ∈ bandPrimes G.T, ((supportDiscarded G U I covers α ell).card : ℝ)) ≤
        B * α * n * m ^ 3) ∧
    ∃ θ : ℝ, B⁻¹ ≤ θ ∧ θ ≤ 1 ∧
      ∃ good : Finset ℕ, good ⊆ labels ∧ m / B ≤ (good.card : ℝ) ∧
        ∀ ell ∈ good, ∃ he : ell ∈ bandPrimes G.T,
          c₀ * n ≤ (((seeds ell).filter fun v => (v, ell) ∉ exceptional).card : ℝ) ∧
          (∀ α ∈ ({θ, S ^ (-(10 : ℝ))} : Finset ℝ), ∃ retained : Finset E,
            goodRecords G U I covers Dout exceptional K α ⟨ell, he⟩ retained ∧
            ((recordsBetween G.incidence U U).card : ℝ) - retained.card ≤
              (B * α + S ^ (-(100 : ℝ))) * n * m ^ 2 ∧
            (α = θ → ((recordsBetween G.incidence U U).card : ℝ) - retained.card ≤
              β * n * m ^ 2))

/-- The support-selection step with the maximizing set and seed data fixed.
The cut budget β is in units of |U| ϖ², so it may be taken to be
c * d(U) * c₁ * N / (4 * |U|). The finite budget B is spectral when R
is spectral and L₀ is bounded by a fixed power of tStar. The arbitrary
fixed lower bound q₀ allows for the triangle completion factor. -/
def supportStatement : Prop :=
  ∀ k d q₀ : ℕ, ∃ A q c a : ℕ, 0 < A ∧ q₀ + c + a ≤ q ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k}
      {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
      (G : ComparisonGraph X d V E C) (U : Finset V)
      (H D₀ R c₀ c₂ β : ℝ) (L₀ : ℕ) (labels : Finset ℕ) (seeds : ℕ → Finset V),
      let n : ℝ := U.card
      let m : ℝ := primeCount G.T
      let S := SpScaleSpec.S G.Y G.windows.length
      let B := R ^ (A * (L₀ + 3))
      GridDSpec.ControlledModel X G.lattice G.basis H →
      U.Nonempty → 1 ≤ G.T → 2 ≤ R → H ≤ R → G.diameter ≤ D₀ → D₀ ≤ R →
      (G.J₀ : ℝ) ≤ R → (Fintype.card V : ℝ) ≤ R * n →
      R⁻¹ ≤ c₀ → R⁻¹ ≤ c₂ → R⁻¹ ≤ β →
      B ≤ S → S ^ (1000 : ℕ) ≤ m → B * G.T ^ 3 ≤ G.windows.length →
      labels ⊆ bandPrimes G.T → m / R ≤ (labels.card : ℝ) →
      (∀ ell ∈ labels, seeds ell ⊆ U ∧ 2 * c₀ * n ≤ ((seeds ell).card : ℝ) ∧
        ∀ v ∈ seeds ell, ∃ F : Finset (V × ℕ),
          F ⊆ members G U ∧ (v, ell) ∈ F ∧ c₂ * m ≤ (F.card : ℝ) ∧
            IsCluster G.windows G.basis G.lattice G.T D₀ F) →
      SupportSelection G U H D₀ c₀ β L₀ labels seeds q c a B

/-- At the spectral scales of §8, the explicit budget is itself spectral
and eventually fits both scale inequalities in the finite support statement.
For t = tStar X, the lower bound on S follows eventually from S ∼ log X. -/
def supportBudgetStatement : Prop :=
  ∀ (A : ℕ) (C P : ℝ), 0 < C → 0 < P →
    ∃ Q t₀ : ℝ, 0 < Q ∧
      ∀ (t R S T h : ℝ) (L₀ : ℕ), t₀ ≤ t →
        2 ≤ R → R ≤ Real.exp (t ^ C) → (L₀ : ℝ) ≤ t ^ P →
        Real.exp (Real.exp t / 2) ≤ S → S ≤ T → T ^ (10 : ℕ) ≤ h →
        let B := R ^ (A * (L₀ + 3))
        B ≤ Real.exp (t ^ Q) ∧ B ≤ S ∧ B * T ^ (3 : ℕ) ≤ h

/-- The support bounds use a common spectral envelope over a family, even
when the filtered nilmanifold and the indexed record types change. -/
def spectralSupportStatement.{i} : Prop :=
  ∀ k d q₀ : ℕ, ∃ A q c a : ℕ, 0 < A ∧ q₀ + c + a ≤ q ∧
    ∀ {ι : Type i} (l : Filter ι) (x : ι → ℝ)
      {N : ι → NilpotentLieGroup.{u,v}} {X : ∀ i, FilteredNilmanifold (N i) k}
      {V : ι → Type w} {E : ι → Type z} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
      {C : PositionBounds} (G : ∀ i, ComparisonGraph (X i) d (V i) (E i) C)
      (U : ∀ i, Finset (V i)) (H D₀ R c₀ c₂ β : ι → ℝ)
      (L₀ : ι → ℕ) (P : ℝ)
      (seedLabels : ι → Finset ℕ) (seeds : ∀ i, ℕ → Finset (V i)),
      Tendsto x l atTop →
      SpScaleSpec.IsLogarithmicScale l x (fun i => (G i).Y) →
      SpScaleSpec.HasFixedLogPowerSize l x (fun i => (G i).windows.length) →
      SpScaleSpec.IsSpectralBound l x R → 0 < P →
      (∀ᶠ i in l,
        let n : ℝ := (U i).card
        let m : ℝ := primeCount (G i).T
        let S := SpScaleSpec.S (G i).Y (G i).windows.length
        GridDSpec.ControlledModel (X i) (G i).lattice (G i).basis (H i) ∧
        (U i).Nonempty ∧ 2 ≤ R i ∧ H i ≤ R i ∧ (G i).diameter ≤ D₀ i ∧ D₀ i ≤ R i ∧
        ((G i).J₀ : ℝ) ≤ R i ∧ (Fintype.card (V i) : ℝ) ≤ R i * n ∧
        (R i)⁻¹ ≤ c₀ i ∧ (R i)⁻¹ ≤ c₂ i ∧ (R i)⁻¹ ≤ β i ∧
        (L₀ i : ℝ) ≤ SpScaleSpec.tStar (x i) ^ P ∧
        S ≤ (G i).T ∧ (G i).T ^ (10 : ℕ) ≤ (G i).windows.length ∧ S ^ (1000 : ℕ) ≤ m ∧
        seedLabels i ⊆ bandPrimes (G i).T ∧ m / R i ≤ ((seedLabels i).card : ℝ) ∧
        ∀ ell ∈ seedLabels i, seeds i ell ⊆ U i ∧ 2 * c₀ i * n ≤ ((seeds i ell).card : ℝ) ∧
          ∀ v ∈ seeds i ell, ∃ F : Finset (V i × ℕ),
            F ⊆ members (G i) (U i) ∧ (v, ell) ∈ F ∧ c₂ i * m ≤ (F.card : ℝ) ∧
              IsCluster (G i).windows (G i).basis (G i).lattice (G i).T (D₀ i) F) →
      ∃ Q : ℝ, 0 < Q ∧ ∀ᶠ i in l,
        let B := R i ^ (A * (L₀ i + 3))
        B ≤ SpScaleSpec.spectralEnvelope Q (x i) ∧
        SupportSelection (G i) (U i) (H i) (D₀ i) (c₀ i) (β i) (L₀ i)
          (seedLabels i) (seeds i) q c a B

/-- The reachability guarantee applies to the given coarse record set and
regular seeds, with the cut budget normalized by |U| times the square of
the number of prime labels. -/
def coarseReachStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
    (G : ComparisonGraph X d V E C) (U : Finset V)
    (c₀ t₀ c₁ : ℝ) (L₀ : ℕ) (seeds : Finset V) (retained : Finset E),
    U.Nonempty → seeds ⊆ U → c₀ * (U.card : ℝ) ≤ (seeds.card : ℝ) →
    SpReachSpec.layerBounds G U c₀ t₀ c₁ L₀ →
    retained ⊆ recordsBetween G.incidence U U →
    (∀ e ∈ retained, G.incidence.reverse e ∈ retained) →
    let β := SpReachSpec.cutConstant * density G U * c₁ * SpExpandSpec.graphScale G /
      (4 * (U.card : ℝ))
    ((recordsBetween G.incidence U U).card : ℝ) - retained.card ≤
      β * (U.card : ℝ) * (primeCount G.T : ℝ) ^ 2 →
    ((U \ SpReachSpec.reached G.incidence U retained seeds L₀).card : ℝ) ≤ t₀ * U.card

end

end LocalUniformity.SpSupportSpec
