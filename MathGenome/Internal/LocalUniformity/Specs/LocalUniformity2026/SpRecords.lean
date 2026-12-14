import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRelation
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpScale
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace LocalUniformity.SpRecordsSpec

open scoped BigOperators
open FilteredNilmanifold (dilate)

universe u v w z

noncomputable section

/-- The full half-open dyadic band, including every prime in it. -/
def bandPrimes (T : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.ceil (2 * T))).filter (GridDSpec.PrimeInBand T)

/-- The normalizing prime count `ϖ`. -/
def primeCount (T : ℝ) : ℕ := (bandPrimes T).card

/-- A directed record has an initial and terminal vertex and an ordered label
pair. Reversal acts on the record indices, so it preserves multiplicities. -/
structure Incidence (V : Type w) (E : Type z) where
  src : E → V
  dst : E → V
  p : E → ℕ
  q : E → ℕ
  reverse : E → E
  reverse_involutive : Function.Involutive reverse
  reverse_src : ∀ e, src (reverse e) = dst e
  reverse_dst : ∀ e, dst (reverse e) = src e
  reverse_p : ∀ e, p (reverse e) = q e
  reverse_q : ∀ e, q (reverse e) = p e

variable {V : Type w} {E : Type z}

def recordsBetween [Fintype E] (I : Incidence V E) (A B : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => I.src e ∈ A ∧ I.dst e ∈ B)

/-- Counts directed records with multiplicity. -/
def edgeCount [Fintype E] (I : Incidence V E) (A B : Finset V) : ℕ :=
  (recordsBetween I A B).card

def multiplicity [Fintype E] (I : Incidence V E) (a : V) (p q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e => I.src e = a ∧ I.p e = p ∧ I.q e = q)).card

/-- The fixed constants for `y_v ≍ N` and the normalized positional comparison. -/
structure PositionBounds where
  lower : ℝ
  upper : ℝ
  discrepancy : ℝ
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper
  discrepancy_pos : 0 < discrepancy

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ}

/-- The finite graph in Section 8, with exactly the specified comparison factors. -/
structure ComparisonGraph (X : FilteredNilmanifold N k) (d : ℕ)
    (V : Type w) (E : Type z) [Fintype V] [Fintype E] (C : PositionBounds) where
  windows : SpRelationSpec.WindowFamily X.toFilteredLieGroup V
  Y : ℝ
  Y_pos : 0 < Y
  T : ℝ
  T_pos : 0 < T
  positions : ∀ a,
    C.lower * SpScaleSpec.N Y windows.length ≤ SpRelationSpec.position windows a ∧
    SpRelationSpec.position windows a ≤ C.upper * SpScaleSpec.N Y windows.length
  incidence : Incidence V E
  distinct_labels : ∀ e, incidence.p e ≠ incidence.q e
  position_comparison : ∀ e,
    |(incidence.p e : ℝ) * SpRelationSpec.position windows (incidence.src e) -
      (incidence.q e : ℝ) * SpRelationSpec.position windows (incidence.dst e)| ≤
      C.discrepancy * T
  J₀ : ℕ
  multiplicity_le : ∀ a p q, multiplicity incidence a p q ≤ J₀
  basis : Module.Basis (Fin d) ℝ N.Algebra
  lattice : Subgroup N.G
  isLattice : IsLattice lattice
  contains_original : X.lattice ≤ lattice
  diameter : ℝ
  diameter_ge : 2 ≤ diameter
  error : E → ℝ → N.G
  rightFactor : E → ℝ → N.G
  comparison : ∀ e,
    SpRelationSpec.Comparison windows basis lattice T diameter
      (incidence.src e, incidence.p e) (incidence.dst e, incidence.q e)
      (error e) (rightFactor e)

variable [Fintype V] [Fintype E] {X : FilteredNilmanifold N k} {C : PositionBounds}
variable (G : ComparisonGraph X d V E C)

/-- On a nonempty vertex set the normalizer is `|U| ϖ²`. -/
def density (U : Finset V) : ℝ :=
  (edgeCount G.incidence U U : ℝ) / ((U.card : ℝ) * (primeCount G.T : ℝ) ^ 2)

/-- Lifted trajectories and integral right factors use the original incidence
data. The left error in each identity is the prescribed rescaling. -/
structure Lift where
  factor : ℕ
  factor_pos : 0 < factor
  trajectory : V → ℝ → N.G
  adapted : ∀ a, X.IsAdapted (trajectory a)
  rightFactor : E → ℝ → N.G
  sampled : ∀ e, X.OnGrid 1 G.lattice (rightFactor e)
  comparison : ∀ e t,
    dilate (G.incidence.q e : ℝ) (trajectory (G.incidence.src e)) t =
      G.error e (t / (factor : ℝ)) *
        dilate (G.incidence.p e : ℝ) (trajectory (G.incidence.dst e)) t * rightFactor e t

variable {G} (A : Lift G)

def liftLength : ℝ := (A.factor : ℝ) * G.windows.length

def liftWindow (a : V) : ShortInterval :=
  ⟨liftLength A * SpRelationSpec.position G.windows a, liftLength A⟩

def liftError (e : E) (t : ℝ) : N.G := G.error e (t / (A.factor : ℝ))

/-- The composite lift of equation (endcomposite), with integral corrections
on the original scale and a product of distinct prime labels. -/
def IsCompositeLift (labels : Finset ℕ) (Δ : V → ℝ → N.G) : Prop :=
  labels ⊆ bandPrimes G.T ∧ A.factor = (∏ p ∈ labels, p) ∧
    ∀ a, X.OnGrid 1 G.lattice (Δ a) ∧
      ∀ t, dilate (A.factor : ℝ) (A.trajectory a) t = G.windows.trajectory a t * Δ a t

/-- A bound for the maximum of one and the absolute log coefficients after
rescaling the argument by `H`. -/
def HasRescaledHeightAtMost {k : ℕ} (F : FilteredLieGroup N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (H M : ℝ) (f : ℝ → N.G) : Prop :=
  1 ≤ M ∧ F.IsAdapted f ∧
    ∃ c : Fin (k + 1) → N.Algebra,
      (∀ i j, |b.repr (c i) j| ≤ M) ∧
      ∀ t : ℝ, N.log (f (H * t)) = ∑ i : Fin (k + 1), t ^ (i : ℕ) • c i

/-- The least positive integer for which the adapted map takes lattice values
on the full integer grid of that spacing. -/
def IsLeastSamplingInteger (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (ρ : ℝ → N.G) (m : ℕ) : Prop :=
  0 < m ∧ F.OnGrid (m : ℝ) Λ ρ ∧
    ∀ n : ℕ, 0 < n → F.OnGrid (n : ℝ) Λ ρ → m ≤ n

/-- A simultaneous split with bounds `N^Csplit` and the exact edge identities
for the specified lifted factors. The exponent is a parameter for the uniform
bound in the splitting result. -/
def HasSplit (Csplit : ℕ) : Prop :=
  let M := SpScaleSpec.N G.Y G.windows.length ^ Csplit
  ∃ (T₁ ρ : V → ℝ → N.G) (m : V → ℕ) (edgeConstant : E → G.lattice),
    (∀ a, HasRescaledHeightAtMost X.toFilteredLieGroup G.basis (liftLength A) M (T₁ a) ∧
      IsLeastSamplingInteger X.toFilteredLieGroup G.lattice (ρ a) (m a) ∧ (m a : ℝ) ≤ M ∧
      ∀ t, A.trajectory a t = T₁ a t * ρ a t) ∧
    ∀ e t,
      dilate (G.incidence.q e : ℝ) (T₁ (G.incidence.src e)) t =
        liftError A e t * dilate (G.incidence.p e : ℝ) (T₁ (G.incidence.dst e)) t * (edgeConstant e : N.G) ∧
      dilate (G.incidence.q e : ℝ) (ρ (G.incidence.src e)) t =
        (edgeConstant e : N.G)⁻¹ * dilate (G.incidence.p e : ℝ) (ρ (G.incidence.dst e)) t *
          A.rightFactor e t

/-- Rationality uses the original lattice, and height uses the fixed adapted
coordinates of the comparison graph. -/
def IsRationalAbelianAtHeight (Λ K : Subgroup N.G)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (Q : ℝ) : Prop :=
  IsRationalSubgroup Λ K ∧ (∀ x ∈ K, ∀ y ∈ K, x * y = y * x) ∧
    ∃ (L : Submodule ℝ N.Algebra) (r : ℕ) (Y : Module.Basis (Fin r) ℝ L),
      (L : Set N.Algebra) = N.exp ⁻¹' (K : Set N.G) ∧
      ∀ i j, RationalEntryHeightAtMost (b.repr (Y i : N.Algebra) j) Q

/-- The log of the left factor and its first derivative in the lifted argument
have coordinate bounds `Q` and `Q/H` on the indicated window. -/
def HasControlledLeftFactor (b : Module.Basis (Fin d) ℝ N.Algebra)
    (I : ShortInterval) (Q : ℝ) (L : ℝ → N.G) : Prop :=
  ∀ t ∈ I.points, ∃ L' : N.Algebra,
    HasDerivAt (fun s => N.log (L s)) L' t ∧
      ∀ i, |b.repr (N.log (L t)) i| ≤ Q ∧ I.length * |b.repr L' i| ≤ Q

/-- The common flow of equation (flow6). The four exponents prescribe the
bounds for the subgroup height, the sampling integer, the vector, and the
left factors and their length-scaled first derivatives. -/
def HasCommonFlow (U : Finset V) (Cgroup Cgrid Cvector Cleft : ℕ) : Prop :=
  let n := SpScaleSpec.N G.Y G.windows.length
  let s := SpScaleSpec.S G.Y G.windows.length
  ∃ (K : Subgroup N.G) (Vstar : N.Algebra) (mstar : ℕ),
    IsRationalAbelianAtHeight X.lattice K G.basis (s ^ Cgroup) ∧
    N.exp Vstar ∈ K ∧
    (∀ i, |G.basis.repr Vstar i| ≤ n ^ Cvector) ∧
    0 < mstar ∧ (mstar : ℝ) ≤ s ^ Cgrid ∧
    ∀ a ∈ U, ∃ (c : ℝ) (L ρ : ℝ → N.G),
      0 < c ∧ HasControlledLeftFactor G.basis (liftWindow A a) (s ^ Cleft) L ∧
      X.OnGrid (mstar : ℝ) G.lattice ρ ∧
      ∀ t ∈ (liftWindow A a).points,
        A.trajectory a t = L t * N.exp (Real.log (c * t) • Vstar) * ρ t

def bandPrimesType := type_of% @bandPrimes
def primeCountType := type_of% @primeCount
def incidenceType.{c,e} := type_of% @Incidence.{c,e}
def incidenceValue.{c,e} : incidenceType.{c,e} :=
  @Incidence.{c,e}
def recordsBetweenType.{c,e} := type_of% @recordsBetween.{c,e}
def edgeCountType.{c,e} := type_of% @edgeCount.{c,e}
def multiplicityType.{c,e} := type_of% @multiplicity.{c,e}
def positionBoundsType := type_of% @PositionBounds
def positionBoundsValue : positionBoundsType :=
  @PositionBounds
def comparisonGraphType.{a,b,c,e} := type_of% @ComparisonGraph.{a,b,c,e}
def comparisonGraphValue.{a,b,c,e} : comparisonGraphType.{a,b,c,e} :=
  @ComparisonGraph.{a,b,c,e}
def densityType.{a,b,c,e} := type_of% @density.{a,b,c,e}
def densityValue.{a,b,c,e} : densityType.{a,b,c,e} :=
  @density.{a,b,c,e}
def liftType.{a,b,c,e} := type_of% @Lift.{a,b,c,e}
def liftValue.{a,b,c,e} : liftType.{a,b,c,e} :=
  @Lift.{a,b,c,e}
def liftLengthType.{a,b,c,e} := type_of% @liftLength.{a,b,c,e}
def liftLengthValue.{a,b,c,e} : liftLengthType.{a,b,c,e} :=
  @liftLength.{a,b,c,e}
def liftWindowType.{a,b,c,e} := type_of% @liftWindow.{a,b,c,e}
def liftWindowValue.{a,b,c,e} : liftWindowType.{a,b,c,e} :=
  @liftWindow.{a,b,c,e}
def liftErrorType.{a,b,c,e} := type_of% @liftError.{a,b,c,e}
def liftErrorValue.{a,b,c,e} : liftErrorType.{a,b,c,e} :=
  @liftError.{a,b,c,e}
def isCompositeLiftType.{a,b,c,e} := type_of% @IsCompositeLift.{a,b,c,e}
def isCompositeLiftValue.{a,b,c,e} : isCompositeLiftType.{a,b,c,e} :=
  @IsCompositeLift.{a,b,c,e}
def hasRescaledHeightAtMostType.{a,b} := type_of% @HasRescaledHeightAtMost.{a,b}
def isLeastSamplingIntegerType.{a,b} := type_of% @IsLeastSamplingInteger.{a,b}
def hasSplitType.{a,b,c,e} := type_of% @HasSplit.{a,b,c,e}
def hasSplitValue.{a,b,c,e} : hasSplitType.{a,b,c,e} :=
  @HasSplit.{a,b,c,e}
def isRationalAbelianAtHeightType.{a,b} := type_of% @IsRationalAbelianAtHeight.{a,b}
def hasControlledLeftFactorType.{a,b} := type_of% @HasControlledLeftFactor.{a,b}
def hasCommonFlowType.{a,b,c,e} := type_of% @HasCommonFlow.{a,b,c,e}
def hasCommonFlowValue.{a,b,c,e} : hasCommonFlowType.{a,b,c,e} :=
  @HasCommonFlow.{a,b,c,e}

end

end LocalUniformity.SpRecordsSpec
