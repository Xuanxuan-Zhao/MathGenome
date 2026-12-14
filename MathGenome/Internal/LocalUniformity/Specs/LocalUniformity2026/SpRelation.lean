import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD

namespace LocalUniformity.SpRelationSpec

open scoped BigOperators
open FilteredNilmanifold (dilate)

universe u v w

noncomputable section

/-- The windows and trajectories in the common filtered group of Appendix D. -/
structure WindowFamily {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (F : FilteredLieGroup N k) (V : Type w) where
  left : V → ℝ
  length : ℝ
  length_pos : 0 < length
  separated : ∀ a b, a ≠ b → 1 ≤ |left a / length - left b / length|
  trajectory : V → ℝ → N.G
  adapted : ∀ a, F.IsAdapted (trajectory a)

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k}
  {V : Type w}

def window (W : WindowFamily F V) (a : V) : ShortInterval :=
  ⟨W.left a, W.length⟩

def position (W : WindowFamily F V) (a : V) : ℝ :=
  W.left a / W.length

/-- The weight of a coordinate is the last filtration layer containing its basis vector. -/
def HasWeight (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (i : Fin d) (j : ℕ) : Prop :=
  b i ∈ F.lieLayer j ∧ b i ∉ F.lieLayer (j + 1)

/-- The diameter bound in Section D.2, using the normalized variable
`(t - I.v) / I.length` and including the constant coefficient. -/
def HasDiameter (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (I : ShortInterval) (D : ℝ) (E : ℝ → N.G) : Prop :=
  ChartSpec.RespectsFiltration b F ∧ 0 < I.length ∧ 2 ≤ D ∧ F.IsAdapted E ∧
    ∃ c : Fin (k + 1) → N.Algebra,
      (∀ t : ℝ, N.log (E t) =
        ∑ m : Fin (k + 1), ((t - I.v) / I.length) ^ (m : ℕ) • c m) ∧
      ∀ (i : Fin d) (j : ℕ), HasWeight F b i j →
        ∀ m : Fin (k + 1),
          ((m : ℕ) ≤ j → |b.repr (c m) i| ≤ D ^ ((k + 1) * j - (m : ℕ))) ∧
          (j < (m : ℕ) → b.repr (c m) i = 0)

/-- The two-sided diameter comparison with its specified polynomial factors.
The subgroup parameter is the common over-lattice in Appendix D. -/
def Comparison (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D : ℝ) (a c : V × ℕ) (E γ : ℝ → N.G) : Prop :=
  GridDSpec.PrimeInBand T a.2 ∧ GridDSpec.PrimeInBand T c.2 ∧
    |(a.2 : ℝ) * position W a.1 - (c.2 : ℝ) * position W c.1| ≤ D * T ∧
    (∀ t : ℝ, dilate (c.2 : ℝ) (W.trajectory a.1) t =
      E t * dilate (a.2 : ℝ) (W.trajectory c.1) t * γ t) ∧
    F.OnGrid 1 Λ γ ∧
    HasDiameter F b ((window W a.1).divide (c.2 : ℝ)) D E ∧
    HasDiameter F b ((window W c.1).divide (a.2 : ℝ)) D (fun t => (E t)⁻¹)

/-- The relation in equation (RD). -/
def Related (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D : ℝ) (a c : V × ℕ) : Prop :=
  ∃ E γ : ℝ → N.G, Comparison W b Λ T D a c E γ

/-- A finite clique of vertex-label pairs for the reflexive comparison relation. -/
def IsCluster (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D : ℝ) (C : Finset (V × ℕ)) : Prop :=
  2 ≤ D ∧ ∀ a ∈ C, ∀ c ∈ C, Related W b Λ T D a c

/-- Count the members of a cluster with the given prime label. -/
def labelMultiplicity (C : Finset (V × ℕ)) (p : ℕ) : ℕ :=
  (C.filter fun a => a.2 = p).card

/-- A polynomial root with error diameter bounded by `D` on the original member
windows. The error at the specified member is identically one. -/
def IsRootAt (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (D : ℝ) (C : Finset (V × ℕ)) (anchor : ↥C)
    (β : ℝ → N.G) : Prop :=
  F.IsAdapted β ∧
    ∃ E δ : ↥C → ℝ → N.G,
      (∀ t : ℝ, E anchor t = 1) ∧
      ∀ a : ↥C,
        (∀ t : ℝ, dilate (a.val.2 : ℝ) β t = E a t * W.trajectory a.val.1 t * δ a t) ∧
        F.OnGrid 1 Λ (δ a) ∧ HasDiameter F b (window W a.val.1) D (E a)

def windowFamilyType.{a,b,c} := type_of% @WindowFamily.{a,b,c}
def windowFamilyValue.{a,b,c} : windowFamilyType.{a,b,c} := @WindowFamily.{a,b,c}
def windowType.{a,b,c} := type_of% @window.{a,b,c}
def positionType.{a,b,c} := type_of% @position.{a,b,c}
def hasWeightType.{a,b} := type_of% @HasWeight.{a,b}
def hasDiameterType.{a,b} := type_of% @HasDiameter.{a,b}
def comparisonType.{a,b,c} := type_of% @Comparison.{a,b,c}
def relatedType.{a,b,c} := type_of% @Related.{a,b,c}
def isClusterType.{a,b,c} := type_of% @IsCluster.{a,b,c}
def labelMultiplicityType.{a} := type_of% @labelMultiplicity.{a}
def isRootAtType.{a,b,c} := type_of% @IsRootAt.{a,b,c}

end

end LocalUniformity.SpRelationSpec
