import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRelation

namespace LocalUniformity.DiamSpec

open SpRelationSpec

universe u v w

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k}
  {V : Type w} {b : Module.Basis (Fin d) ℝ N.Algebra}

def reverseComparisonStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k} {V : Type w}
    (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D : ℝ) (a c : V × ℕ) (E γ : ℝ → N.G),
    Comparison W b Λ T D a c E γ →
      Comparison W b Λ T D c a (fun t => (E t)⁻¹) (fun t => (γ t)⁻¹)

def relatedReflStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k} {V : Type w}
    (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D : ℝ) (a : V × ℕ),
    ChartSpec.RespectsFiltration b F → 2 ≤ D → GridDSpec.PrimeInBand T a.2 →
      Related W b Λ T D a a

def relatedMonoStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k} {V : Type w}
    (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D D' : ℝ) (a c : V × ℕ),
    D ≤ D' → Related W b Λ T D a c → Related W b Λ T D' a c

def clusterPositionsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k} {V : Type w}
    (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D : ℝ) (C : Finset (V × ℕ)),
    0 < T → IsCluster W b Λ T D C →
      ∃ x : ℝ, ∀ a ∈ C, (a.2 : ℝ) * position W a.1 ∈ Set.Icc x (x + D * T)

def clusterMultiplicityStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k} {V : Type w}
    (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D : ℝ) (C : Finset (V × ℕ)),
    0 < T → IsCluster W b Λ T D C →
      ∀ p, (labelMultiplicity C p : ℝ) ≤ D + 2

def diameterInvStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (I : ShortInterval) (D : ℝ) (E : ℝ → N.G),
    HasDiameter F b I D E → HasDiameter F b I D (fun t => (E t)⁻¹)

def diameterMulStatement : Prop :=
  ∀ {k d : ℕ}, ∃ c : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (F : FilteredLieGroup N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (H : ℝ),
    2 ≤ H → (∀ i j l, |b.repr ⁅b i, b j⁆ l| ≤ H) →
    ∀ (I : ShortInterval) (D : ℝ) (E E' : ℝ → N.G),
      HasDiameter F b I D E → HasDiameter F b I D E' →
      HasDiameter F b I (H ^ c * D) (fun t => E t * E' t)

def diameterAffineStatement : Prop :=
  ∀ {k d : ℕ}, ∃ c : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (F : FilteredLieGroup N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (A : ℝ), 2 ≤ A →
    ∀ (I J : ShortInterval) (D a β : ℝ) (E : ℝ → N.G),
      HasDiameter F b I D E → 0 < J.length →
      |a * J.length / I.length| ≤ A →
      |(a * J.v + β - I.v) / I.length| ≤ A * D →
      HasDiameter F b J (A ^ c * D) (fun t => E (a * t + β))

def smoothnessStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (I : ShortInterval) (D : ℝ) (E : ℝ → N.G),
    HasDiameter F b I D E →
    ∀ i, NewtonGridSpec.NormalizedCoefficientBound k I.v I.length
      (D ^ ((k + 1) * k)) (fun t => b.repr (N.log (E t)) i)

/-- All members of a comparison path in a common argument, where the
positive scale can include any further common dilation. -/
noncomputable def comparisonWindow (W : WindowFamily F V) (s : ℝ) (a : V × ℕ) : ShortInterval :=
  (window W a.1).divide (s / (a.2 : ℝ))

def comparisonWindowType.{a,b,c} := type_of% @comparisonWindow.{a,b,c}

def pathCoordinatesStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k} {V : Type w}
    (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D s : ℝ) (n : ℕ) (a : Fin (n + 1) → V × ℕ),
    0 < T → 0 < s → (∀ i, GridDSpec.PrimeInBand T (a i).2) →
    (∀ i : Fin n, Related W b Λ T D (a i.castSucc) (a i.succ)) →
    let J := comparisonWindow W s ∘ a
    ∀ i j, 0 < (J i).length ∧
      |(J j).length / (J i).length| ≤ 2 ∧
      |((J j).v - (J i).v) / (J i).length| ≤ (n : ℝ) * D

def rescaledSideStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} {F : FilteredLieGroup N k} {V : Type w}
    (W : WindowFamily F V) (s : ℝ) (a c : V × ℕ),
    0 < s → 0 < a.2 → 0 < c.2 →
    let r := s / ((a.2 : ℝ) * (c.2 : ℝ))
    (comparisonWindow W s a).v * r = ((window W a.1).divide (c.2 : ℝ)).v ∧
    (comparisonWindow W s a).length * r = ((window W a.1).divide (c.2 : ℝ)).length ∧
    (comparisonWindow W s c).v * r = ((window W c.1).divide (a.2 : ℝ)).v ∧
    (comparisonWindow W s c).length * r = ((window W c.1).divide (a.2 : ℝ)).length

/-- A finite expression in diameter-bounded inputs, with each affine operation
bounded in the coordinates of its input and output windows. -/
inductive ErrorConstruction (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (A D : ℝ) : ℕ → ShortInterval → (ℝ → N.G) → Prop
  | input {I E} :
      HasDiameter F b I D E → ErrorConstruction F b A D 0 I E
  | inv {n I E} :
      ErrorConstruction F b A D n I E → ErrorConstruction F b A D (n + 1) I (fun t => (E t)⁻¹)
  | mul {n m I E E'} :
      ErrorConstruction F b A D n I E → ErrorConstruction F b A D m I E' →
      ErrorConstruction F b A D (n + m + 1) I (fun t => E t * E' t)
  | affine {n I J E a β} :
      ErrorConstruction F b A D n I E → 0 < J.length →
      |a * J.length / I.length| ≤ A → |(a * J.v + β - I.v) / I.length| ≤ A * D →
      ErrorConstruction F b A D (n + 1) J (fun t => E (a * t + β))

def fixedOperationsStatement : Prop :=
  ∀ {k d : ℕ}, ∃ c : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (F : FilteredLieGroup N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (H D : ℝ), 2 ≤ H →
    (∀ i j l, |b.repr ⁅b i, b j⁆ l| ≤ H) →
    ∀ n I E, ErrorConstruction F b H D n I E → HasDiameter F b I (H ^ (c * n) * D) E

def dividedGapStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k} {V : Type w}
    (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D : ℝ) (a c : V × ℕ), 0 < T → Related W b Λ T D a c →
    |((window W a.1).divide (c.2 : ℝ)).v - ((window W c.1).divide (a.2 : ℝ)).v| ≤
      D * W.length / T

end LocalUniformity.DiamSpec
