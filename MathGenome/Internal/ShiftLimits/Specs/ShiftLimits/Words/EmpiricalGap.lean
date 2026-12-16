import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Grouping

open MeasureTheory ProbabilityTheory Set

namespace ShiftLimits.EmpiricalGapSpec

open GroupingSpec ArcSpec
noncomputable section

/-- Pushforward of the uniform law of the table indices, counting duplicate entries. -/
def tableLaw {ι E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E] (x : ι → E) : ProbabilityMeasure E :=
  ProbabilityMeasure.map (⟨uniformOn (univ : Set ι), inferInstance⟩ : ProbabilityMeasure ι) x

/-- The fraction of table entries satisfying the predicate. -/
def frequency {ι : Type*} [Fintype ι] (p : ι → Prop) : ℝ := by
  classical exact ((Finset.univ.filter p).card : ℝ) / (Fintype.card ι : ℝ)

/-- A phase assignment is indexed by the samples but factors through the distinct words. -/
abbrev Assignment {n m : ℕ} (x : Fin n → CircleWord m) :=
  {c : Fin n → CircleWord m // ∀ i j, x i = x j → c i = c j}

def tableJoint {n m : ℕ} [NeZero n] (x c : Fin n → CircleWord m) :
    ProbabilityMeasure (CircleWord m × CircleWord m) :=
  tableLaw (fun i => (x i, c i))

def residualEntries {n m : ℕ} (x c : Fin n → CircleWord m)
    (p : Fin n × Fin m) : Circle :=
  x p.1 p.2 * (c p.1 p.2)⁻¹

def prefixTableStatement : Prop :=
  ∀ (a : ProcessSpec.Path Circle) (N : ℕ+) (m : ℕ), letI : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    ProcessSpec.empiricalWordLaw a N m =
      tableLaw (fun i : Fin (N : ℕ) => ProcessSpec.word m (ProcessSpec.shiftedRow a (i.val + 1)))

def tableLawFrequencyStatement : Prop :=
  ∀ {ι E : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E] (x : ι → E)
    (s : Set E), MeasurableSet s →
    (tableLaw x : Measure E).real s = frequency (fun i => x i ∈ s)

def finiteGroupingStatement : Prop :=
  ∀ {n m : ℕ} [NeZero n] (x : Fin n → CircleWord m),
    Nat.card (range x) ≤ n ∧
    Set.range (groupingJointLaw (tableLaw x)) =
      Set.range (fun c : Assignment x => tableJoint x c.val)

def classEntropyFrequencyStatement : Prop := by
  classical
  exact
  ∀ {n m : ℕ} [NeZero n] (x c : Fin n → CircleWord m),
    groupingClassEntropy (tableJoint x c) =
      (∑ w ∈ Finset.univ.image c, Real.negMulLog (frequency (fun i => c i = w))) / Real.log 2

def pooledResidualTableStatement : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] (x c : Fin n → CircleWord m),
    pooledResidual (tableJoint x c) = tableLaw (residualEntries x c)

def tableInfimumStatement : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] (α k : ℝ) (x : Fin n → CircleWord m),
    groupingInfimum α k (tableLaw x) =
      ⨅ c : Assignment x, groupingCost α k (tableJoint x c.val)

/-- All coordinate phases lie on the grid, including repeated uses of a phase. -/
abbrev GridAssignment {n m : ℕ} (x : Fin n → CircleWord m) (G : Finset Circle) :=
  {c : Assignment x // ∀ i j, c.val i j ∈ G}

def gridInfimum {n m : ℕ} [NeZero n] [NeZero m] (α k : ℝ)
    (x : Fin n → CircleWord m) (G : Finset Circle) : ℝ :=
  ⨅ c : GridAssignment x G, groupingCost α k (tableJoint x c.val.val)

def finiteGridMinimumStatement : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] (α k : ℝ) (x : Fin n → CircleWord m)
    (G : Finset Circle), G.Nonempty →
      ∃ c : GridAssignment x G, groupingCost α k (tableJoint x c.val.val) = gridInfimum α k x G

def denseGridStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ G : Finset Circle, ∀ z : Circle, ∃ g ∈ G, dist g z < δ

def roundingStatement : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] (α : ℝ), IsArcLength α →
    ∀ (x : Fin n → CircleWord m) (c : Assignment x) (ε : ℝ), 0 < ε →
    ∃ δ > 0, ∀ G : Finset Circle,
      (∀ z : Circle, ∃ g ∈ G, dist g z < δ) →
      ∃ d : GridAssignment x G,
        (∀ i j, dist (d.val.val i j) (c.val i j) < ε) ∧
        (∀ i j, d.val.val i = d.val.val j ↔ c.val i = c.val j) ∧
        groupingClassEntropy (tableJoint x d.val.val) =
          groupingClassEntropy (tableJoint x c.val) ∧
        |arcEntropy α (pooledResidual (tableJoint x d.val.val)) -
          arcEntropy α (pooledResidual (tableJoint x c.val))| < ε

def gridApproximationStatement : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] (α : ℝ), IsArcLength α →
    ∀ (k : ℝ), 0 ≤ k → ∀ (x : Fin n → CircleWord m) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∀ G : Finset Circle,
        (∀ z : Circle, ∃ g ∈ G, dist g z < δ) →
        groupingInfimum α k (tableLaw x) ≤ gridInfimum α k x G ∧
          gridInfimum α k x G < groupingInfimum α k (tableLaw x) + ε

/-- Haar is parameterized on one turn with an additional seam cut. -/
def turnStart : ℝ := -1 / 4

def endpointCutSet {ι : Type*} (α : ℝ) (z : ι → Circle) : Set ℝ :=
  {turnStart, turnStart + 1} ∪
    (Ioc turnStart (turnStart + 1) ∩
      ProcessSpec.circleExp ⁻¹' (range z ∪ range (fun i => z i * (ProcessSpec.circleExp α)⁻¹)))

def cells (K : Finset ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact (K ×ˢ K).filter fun p => p.1 < p.2 ∧ ∀ t ∈ K, t ∉ Ioo p.1 p.2

def cellStart (p : ℝ × ℝ) : Circle :=
  ProcessSpec.circleExp ((p.1 + p.2) / 2)

def tableArcWordEntropy (α : ℝ) {n m : ℕ} (x : Fin n → CircleWord m)
    (u : CircleWord m) : ℝ :=
  (∑ b : Fin m → Bool, Real.negMulLog (frequency (fun i => arcWordBits α u (x i) = b))) /
    Real.log 2

def arcEntropyCellsStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (α : ℝ), IsArcLength α → ∀ z : ι → Circle,
      ∃ K : Finset ℝ, (K : Set ℝ) = endpointCutSet α z ∧
        arcEntropy α (tableLaw z) =
          ∑ p ∈ cells K, (p.2 - p.1) *
            EntropySpec.binaryEntropy (frequency (fun i => z i ∈ translatedArc α (cellStart p)))

def residualEntropyCellsStatement : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] (α : ℝ), IsArcLength α →
    ∀ x c : Fin n → CircleWord m,
      ∃ K : Finset ℝ, (K : Set ℝ) = endpointCutSet α (residualEntries x c) ∧
        arcEntropy α (pooledResidual (tableJoint x c)) =
          ∑ p ∈ cells K, (p.2 - p.1) * EntropySpec.binaryEntropy
            (frequency (fun ij => residualEntries x c ij ∈ translatedArc α (cellStart p)))

def arcWordEntropyCellsStatement : Prop :=
  ∀ {n m : ℕ} [NeZero n] (α : ℝ), IsArcLength α → ∀ x : Fin n → CircleWord m,
    ∃ K : Fin m → Finset ℝ, (∀ j, (K j : Set ℝ) = endpointCutSet α (fun i => x i j)) ∧
      arcWordEntropy α (tableLaw x) =
        ∑ p : (∀ j, ↥(cells (K j))), (∏ j, ((p j).val.2 - (p j).val.1)) *
          tableArcWordEntropy α x (fun j => cellStart (p j).val)

end

end ShiftLimits.EmpiricalGapSpec
