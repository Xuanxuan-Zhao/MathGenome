import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpMatch
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.EdgeError

namespace LocalUniformity.SpRootsSpec

open SpRecordsSpec SpRelationSpec SpMatchSpec SpExpandSpec SpReachSpec
open FilteredNilmanifold (dilate)
open Filter
open scoped Classical

noncomputable section

section

universe u v w z

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
  (G : ComparisonGraph X d V E C)

/-- All eligible clusters through the specified vertex and label, at the common
matching diameter. -/
def regularUnion (U : Finset V) (ζ D : ℝ) (a : V × ℕ) : Finset (V × ℕ) :=
  ((SpSupportSpec.eligible G U ζ D).filter fun F => a ∈ F).biUnion id

/-- Individual roots on the retained symmetric graph for simultaneous grid interpolation. -/
def IndividualRoots (U : Finset V) (labels : Finset ℕ) (P B : ℝ) : Prop :=
  let m : ℝ := primeCount G.T
  let n : ℝ := U.card
  let S := SpScaleSpec.S G.Y G.windows.length
  let ζ := S ^ (-(30 : ℝ))
  let α := S ^ (-(10 : ℝ))
  let I := G.incidence
  ∃ (Dstar Droot : ℝ) (good : Finset ℕ),
    2 ≤ Dstar ∧ Dstar ≤ P ∧ 2 ≤ Droot ∧ Droot ≤ B ∧
    good ⊆ labels ∧ good ⊆ bandPrimes G.T ∧ m / P ≤ (good.card : ℝ) ∧
    ∀ ell ∈ good,
      ∃ (assigned : Finset V) (fine bad retained : Finset E)
        (g' δ : V → ℝ → N.G) (ρ : E → ℝ → N.G),
        assigned ⊆ U ∧ fine ⊆ recordsBetween I U U ∧ bad ⊆ fine ∧
        (bad.card : ℝ) ≤ B * n * m ∧ retained ⊆ fine ∧
        (∀ e ∈ retained, I.reverse e ∈ retained) ∧
        ((U \ assigned).card : ℝ) ≤ B * α * n ∧
        ((recordsBetween I U U).card : ℝ) - retained.card ≤ B * α * n * m ^ 2 ∧
        (∀ a ∈ assigned,
          ∃ anchor : ↥(regularUnion G U ζ Dstar (a, ell)),
            anchor.val = (a, ell) ∧
            IsRootAt G.windows G.basis G.lattice Droot _ anchor (g' a) ∧
            X.OnGrid 1 G.lattice (δ a) ∧
            ∀ t, dilate (ell : ℝ) (g' a) t = G.windows.trajectory a t * δ a t) ∧
        ∀ e ∈ retained, I.src e ∈ assigned ∧ I.dst e ∈ assigned ∧
          X.OnGrid 1 G.lattice (ρ e) ∧
          ∀ t, dilate (I.q e : ℝ) (g' (I.src e)) t =
            G.error e (t / (ell : ℝ)) * dilate (I.p e : ℝ) (g' (I.dst e)) t * ρ e t

/-- At a successful label, the prescribed comparison holds on every assigned fine
record outside the exceptional set. The retained graph also satisfies the loss bound
for symmetric pruning. -/
def RootsOnFineGraph (U : Finset V) (ell : ℕ) (Dstar Droot B : ℝ)
    (assigned : Finset V) (fine : Finset E) : Prop :=
  let m : ℝ := primeCount G.T
  let n : ℝ := U.card
  let S := SpScaleSpec.S G.Y G.windows.length
  let ζ := S ^ (-(30 : ℝ))
  let α := S ^ (-(10 : ℝ))
  let I := G.incidence
  ∃ (bad retained : Finset E) (g' δ : V → ℝ → N.G) (ρ : E → ℝ → N.G),
    assigned ⊆ U ∧ fine ⊆ recordsBetween I U U ∧ bad ⊆ fine ∧
    (bad.card : ℝ) ≤ B * n * m ∧
    retained ⊆ (fine \ bad) ∩ recordsBetween I assigned assigned ∧
    (∀ e ∈ retained, I.reverse e ∈ retained) ∧
    ((U \ assigned).card : ℝ) ≤ B * α * n ∧
    ((recordsBetween I U U).card : ℝ) - retained.card ≤ B * α * n * m ^ 2 ∧
    (∀ a ∈ assigned,
      ∃ anchor : ↥(regularUnion G U ζ Dstar (a, ell)),
        anchor.val = (a, ell) ∧
        IsRootAt G.windows G.basis G.lattice Droot _ anchor (g' a) ∧
        X.OnGrid 1 G.lattice (δ a) ∧
        ∀ t, dilate (ell : ℝ) (g' a) t = G.windows.trajectory a t * δ a t) ∧
    ∀ e ∈ fine, I.src e ∈ assigned → I.dst e ∈ assigned → e ∉ bad →
      X.OnGrid 1 G.lattice (ρ e) ∧
      ∀ t, dilate (I.q e : ℝ) (g' (I.src e)) t =
        G.error e (t / (ell : ℝ)) * dilate (I.p e : ℝ) (g' (I.dst e)) t * ρ e t

/-- The outcome of support selection and matching used to assemble individual roots. -/
structure FineMatchingData (V : Type w) (E : Type z) where
  Dstar : ℝ
  unionDiameter : ℝ
  good : Finset ℕ
  regularSeeds : ℕ → Finset V
  coarse : ℕ → Finset E
  fine : ℕ → Finset E

/-- The assigned vertices after the coarse layers and the single fine step. -/
def FineMatchingData.assigned (M : FineMatchingData V E) (U : Finset V) (L ell : ℕ) : Finset V :=
  let A := reached G.incidence U (M.coarse ell) (M.regularSeeds ell) L
  reached G.incidence U (M.fine ell) A 1

/-- The terminal matching conditions for root assembly on the supplied records. -/
def ValidFineMatching (U : Finset V) (labels : Finset ℕ) (P : ℝ) (L : ℕ)
    (M : FineMatchingData V E) : Prop :=
  let n : ℝ := U.card
  let m : ℝ := primeCount G.T
  let S := SpScaleSpec.S G.Y G.windows.length
  let ζ := S ^ (-(30 : ℝ))
  let α := S ^ (-(10 : ℝ))
  let I := G.incidence
  2 ≤ M.Dstar ∧ M.Dstar ≤ M.unionDiameter ∧ M.unionDiameter ≤ P ∧
  M.good ⊆ labels ∧ M.good ⊆ bandPrimes G.T ∧ m / P ≤ (M.good.card : ℝ) ∧
  ∀ ell ∈ M.good,
    let assigned := FineMatchingData.assigned G M U L ell
    let coarse := M.coarse ell
    let fine := M.fine ell
    assigned ⊆ U ∧ coarse ⊆ recordsBetween I U U ∧ fine ⊆ recordsBetween I U U ∧
    (∀ e ∈ coarse, I.reverse e ∈ coarse) ∧
    (∀ e ∈ fine, I.reverse e ∈ fine) ∧
    ((U \ assigned).card : ℝ) ≤ P * α * n ∧
    ((recordsBetween I U U).card : ℝ) - fine.card ≤ P * α * n * m ^ 2 ∧
    (∀ a ∈ assigned,
      let F := regularUnion G U ζ M.Dstar (a, ell)
      (a, ell) ∈ F ∧ α * m / P ≤ (F.card : ℝ) ∧
      IsCluster G.windows G.basis G.lattice G.T M.unionDiameter F) ∧
    ∀ e ∈ fine, I.src e ∈ assigned → I.dst e ∈ assigned →
      ∃ F ∈ SpSupportSpec.eligible G U ζ M.Dstar, ∃ Q ∈ SpSupportSpec.eligible G U ζ M.Dstar,
        Matched G U ell e F Q M.Dstar ⌈α ^ 2 * m / P⌉₊ ∧
        α ^ 2 * m / P ≤ ((Q.image Prod.snd).card : ℝ)

/-- Roots for the supplied successful labels and their assigned fine graphs. -/
def MatchedIndividualRoots (U : Finset V) (labels : Finset ℕ) (P B : ℝ) (L : ℕ)
    (M : FineMatchingData V E) : Prop :=
  ∃ Droot : ℝ,
    2 ≤ M.Dstar ∧ M.Dstar ≤ P ∧ 2 ≤ Droot ∧ Droot ≤ B ∧
    M.good ⊆ labels ∧ M.good ⊆ bandPrimes G.T ∧ (primeCount G.T : ℝ) / P ≤ (M.good.card : ℝ) ∧
    ∀ ell ∈ M.good,
      RootsOnFineGraph G U ell M.Dstar Droot B (FineMatchingData.assigned G M U L ell) (M.fine ell)

end

/-- Finite assembly of the roots from the successful match data. The same
power of the preassigned matching budget bounds all root and edge tests. -/
def rootsFromMatchingStatement.{u,v,w,z} : Prop :=
  ∀ k d : ℕ, ∃ b : ℕ, 0 < b ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k}
      {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
      (G : ComparisonGraph X d V E C) (U : Finset V)
      (H D₀ c₀ c₂ β t₀ P R₁ : ℝ) (L : ℕ) (labels : Finset ℕ) (seeds : ℕ → Finset V),
      let S := SpScaleSpec.S G.Y G.windows.length
      GridDSpec.ControlledModel X G.lattice G.basis H →
      2 ≤ P → H ≤ P → G.diameter ≤ D₀ → D₀ ≤ P → (G.J₀ : ℝ) ≤ P →
      P ^ b ≤ R₁ → P ^ b ≤ S → S ≤ G.T →
      G.T ^ (10 : ℕ) ≤ G.windows.length → S ^ (1000 : ℕ) ≤ (primeCount G.T : ℝ) →
      (∀ a ∈ U, ¬ GridDSpec.UnitGridObstruction X G.basis
        (G.windows.trajectory a) (window G.windows a) R₁) →
      SupportedMatching G U H D₀ c₀ c₂ β t₀ P L labels seeds →
      IndividualRoots G U labels P (P ^ b)

/-- Finite assembly with the prescribed comparisons on each supplied fine graph
before the deletions for reversal. -/
def rootsPreservingFineErrorsStatement.{u,v,w,z} : Prop :=
  ∀ k d : ℕ, ∃ b : ℕ, 0 < b ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k}
      {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
      (G : ComparisonGraph X d V E C) (U : Finset V)
      (H P R₁ : ℝ) (L : ℕ) (labels : Finset ℕ) (M : FineMatchingData V E),
      let S := SpScaleSpec.S G.Y G.windows.length
      GridDSpec.ControlledModel X G.lattice G.basis H →
      2 ≤ P → H ≤ P → G.diameter ≤ P → (G.J₀ : ℝ) ≤ P →
      P ^ b ≤ R₁ → P ^ b ≤ S → S ≤ G.T →
      G.T ^ (10 : ℕ) ≤ G.windows.length → S ^ (1000 : ℕ) ≤ (primeCount G.T : ℝ) →
      (∀ a ∈ U, ¬ GridDSpec.UnitGridObstruction X G.basis
        (G.windows.trajectory a) (window G.windows a) R₁) →
      ValidFineMatching G U labels P L M → MatchedIndividualRoots G U labels P (P ^ b) L M

/-- The obstruction bound can be chosen from the initial spectral envelope
and the structural layer bound, uniformly before the matched graph is chosen. -/
def rootsSpectralStatement.{i,u,v,w,z} : Prop :=
  ∀ k d : ℕ, ∃ A b : ℕ, 0 < A ∧ 0 < b ∧
    ∀ {ι : Type i} (l : Filter ι) (x : ι → ℝ)
      (R : ι → ℝ) (p : ℝ),
      Tendsto x l atTop → SpScaleSpec.IsSpectralBound l x R → 0 < p →
      ∃ Q : ℝ, 0 < Q ∧ ∀ᶠ j in l,
        ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k}
          {V : Type w} {E : Type z} [Fintype V] [Fintype E]
          {C : PositionBounds} (G : ComparisonGraph X d V E C),
        let S := SpScaleSpec.S G.Y G.windows.length
        2 ≤ R j →
        Real.exp (Real.exp (SpScaleSpec.tStar (x j)) / 2) ≤ S →
        S ≤ G.T → G.T ^ (10 : ℕ) ≤ G.windows.length →
        S ^ (1000 : ℕ) ≤ (primeCount G.T : ℝ) →
        ∀ (U : Finset V) (H D₀ c₀ c₂ β c₁ cStar dStar Cmix t₀ : ℝ)
          (L : ℕ) (labels : Finset ℕ) (seeds : ℕ → Finset V),
          let n : ℝ := U.card
          let m : ℝ := primeCount G.T
          let P := R j ^ (A * (L + 3)^2)
          let R₁ := SpScaleSpec.spectralEnvelope Q (x j)
          (L : ℝ) ≤ SpScaleSpec.tStar (x j) ^ p →
          GridDSpec.ControlledModel X G.lattice G.basis H →
          U.Nonempty → H ≤ R j → G.diameter ≤ D₀ → D₀ ≤ R j →
          (G.J₀ : ℝ) ≤ R j → (Fintype.card V : ℝ) ≤ R j * n →
          (R j)⁻¹ ≤ c₀ → (R j)⁻¹ ≤ c₂ → (R j)⁻¹ ≤ β →
          labels ⊆ bandPrimes G.T → m / R j ≤ (labels.card : ℝ) →
          (∀ ell ∈ labels, seeds ell ⊆ U ∧ 2 * c₀ * n ≤ ((seeds ell).card : ℝ) ∧
            ∀ v ∈ seeds ell, ∃ F : Finset (V × ℕ),
              F ⊆ SpSupportSpec.members G U ∧ (v, ell) ∈ F ∧ c₂ * m ≤ (F.card : ℝ) ∧
                IsCluster G.windows G.basis G.lattice G.T D₀ F) →
          expandingSet G c₁ cStar dStar U → mixingEstimate G Cmix →
          (R j)⁻¹ ≤ density G U → 0 ≤ Cmix → Cmix ≤ R j →
          layerBounds G U c₀ t₀ c₁ L →
          c₁ * graphScale G ≤ c₀ * n →
          2 * Cmix * t₀ * n / graphScale G ≤ density G U / 4 →
          β * n * m ^ 2 ≤ cutConstant * density G U * c₁ * graphScale G * m ^ 2 / 4 →
          (∀ a ∈ U, ¬ GridDSpec.UnitGridObstruction X G.basis
            (G.windows.trajectory a) (window G.windows a) R₁) →
          P ^ b ≤ R₁ ∧ IndividualRoots G U labels P (P ^ b)

end

end LocalUniformity.SpRootsSpec
