import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTags

open scoped BigOperators

namespace LocalUniformity.InvTwoVariableSpec

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvSizeSpec InvExtensionSpec
open InvRankDataSpec.Filtration

noncomputable section

universe u v

/-- Coordinates of the positive powers of the formal variable z. -/
abbrev PositiveLayers {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (F : FilteredLieGroup N t) :=
  (i : Fin t) → lieLayerSpace F (i.val + 1)

/-- The untagged entries, the e_j entries for j > 0, and the e₀ entries. -/
abbrev TaggedCoordinates {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (F : FilteredLieGroup N t) (m : ℕ) :=
  PositiveLayers F × (Fin m → PositiveLayers F) × PositiveLayers F

abbrev ShiftCoordinates {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (F : FilteredLieGroup N t) (m : ℕ) :=
  (Fin m → ℝ) × TaggedCoordinates F m

/-- Conjugation by T(x)⁻¹ adds ∑ x_j e₀ Y_j to the last component. -/
def shear {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
    (x : Fin m → ℝ) (U : TaggedCoordinates F m) : TaggedCoordinates F m :=
  (U.1, U.2.1, U.2.2 + ∑ j, x j • U.2.1 j)

/-- Coefficients of the convolution bracket in the positive z grades. -/
def gradedBracket {N : NilpotentLieGroup.{u,v}} {t : ℕ} {F : FilteredLieGroup N t}
    (U V : PositiveLayers F) (i : Fin t) : N.Algebra :=
  ∑ k : Fin t, ∑ l : Fin t, if k.val + 1 + (l.val + 1) = i.val + 1
    then ⁅(U k : N.Algebra), (V l : N.Algebra)⁆ else 0

def bidegree (h n : ℕ) : Fin 2 → ℕ := ![h, n]

/-- The real representative of x modulo 1 in [a,a+1). -/
def representative (a x : ℝ) : ℝ := a + Int.fract (x - a)

/-- A tent with a flat top, supported away from the cuts of its unit chart. -/
def cutoff (a x : ℝ) : ℝ :=
  max 0 (min 1 (min (8 * (x - a) - 1) (7 - 8 * (x - a))))

def chartLower (lo hi : ℝ) : ℝ := max 0 (min 1 ((lo + hi) / 2)) - 1 / 2

def cutoffStatement : Prop :=
  (∀ a x, 0 ≤ cutoff a x ∧ cutoff a x ≤ 1) ∧
  (∀ a, LipschitzWith 8 (cutoff a)) ∧
  (∀ a x, x ≤ a + 1 / 8 ∨ a + 7 / 8 ≤ x → cutoff a x = 0) ∧
  (∀ lo hi x, hi - lo ≤ 1 / 20 → x ∈ Set.Icc lo hi → x ∈ Set.Icc 0 1 →
    let a := chartLower lo hi
    x ∈ Set.Icc (a + 1 / 4) (a + 3 / 4) ∧ representative a x = x ∧ cutoff a x = 1)

def shearStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
    (x y : Fin m → ℝ) (U : TaggedCoordinates F m),
    shear 0 U = U ∧ shear (x + y) U = shear x (shear y U) ∧
    (shear x U).1 = U.1 ∧ (shear x U).2.1 = U.2.1

/-- Coordinates of the two surviving tags in the existing square-zero model. -/
def HasTwoTagCoordinates {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {F : FilteredLieGroup N t} {L : Filtration N (totalDegreeSet 2 t)}
    {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _))
    (g : G.group.G) (U V : PositiveLayers F) : Prop :=
  ∀ (a : Tag (totalDegreeSet 2 t)) (i : Fin t),
    (tagDegree a).val = i.val + 1 → index a ∈ squareZeroSupport →
    ((G.coordinates.symm (G.group.log g) : Model L) a : N.Algebra) =
      if index a 1 = 0 then (U i : N.Algebra) else (V i : N.Algebra)

/-- The exact model, lattice, coordinates, and comparison map used for the
two-variable realization. The T directions have unit period in the lattice. -/
structure SemidirectModel {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {F : FilteredLieGroup N t} {L : Filtration N (totalDegreeSet 2 t)}
    {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _))
    (m : ℕ) (A : ℝ) (C : ℕ) where
  group : NilpotentLieGroup.{0,0}
  space : FilteredNilmanifold group (t + 1)
  dim : ℕ
  basis : AdaptedIntegralBasis space dim
  filtration : Filtration group (tupleDegreeSet (bidegree 1 t))
  coordinates : ShiftCoordinates F m ≃ₗ[ℝ] group.Algebra
  tagGroup : Subgroup group.G
  tagExp : TaggedCoordinates F m ≃ tagGroup
  T : Multiplicative (Fin m → ℝ) →* group.G
  split : (Fin m → ℝ) × tagGroup ≃ group.G
  split_apply : ∀ x g, split (x,g) = T (Multiplicative.ofAdd x) * (g : group.G)
  exp_T : ∀ x, T (Multiplicative.ofAdd x) = group.exp (coordinates (x, 0))
  exp_tag : ∀ U, (tagExp U : group.G) = group.exp (coordinates (0,U))
  conjugation : ∀ x U, (tagExp (shear x U) : group.G) =
    (T (Multiplicative.ofAdd x))⁻¹ * (tagExp U : group.G) * T (Multiplicative.ofAdd x)
  projection : tagGroup →* G.group.G
  projection_log : ∀ U, HasTwoTagCoordinates G (projection (tagExp U)) U.1 U.2.2
  gridDim : Fin t → ℕ
  gridBasis : ∀ i, Module.Basis (Fin (gridDim i)) ℝ (lieLayerSpace F (i.val + 1))
  gridSpacing : ℕ
  gridSpacing_pos : 0 < gridSpacing
  gridSpacing_bound : (gridSpacing : ℝ) ≤ Q A C
  lattice_coordinates : ∀ x U,
    split (x, tagExp U) ∈ space.lattice ↔
      (∀ j, ∃ k : ℤ, x j = (k : ℝ)) ∧
      (∀ i k, ∃ z : ℤ, (gridBasis i).repr (U.1 i) k = (gridSpacing : ℝ) * (z : ℝ)) ∧
      (∀ j i k, ∃ z : ℤ, (gridBasis i).repr (U.2.1 j i) k =
        (gridSpacing : ℝ) * (z : ℝ)) ∧
      (∀ i k, ∃ z : ℤ, (gridBasis i).repr (U.2.2 i) k = (gridSpacing : ℝ) * (z : ℝ))
  projection_lattice : space.lattice.subgroupOf tagGroup ≤ G.space.lattice.comap projection
  class_bound : group.lowerCentral (t + 2) = ⊥
  control : ControlledModel basis A C
  filtration_control : ControlledFiltration basis A C filtration
  layer_coordinates : ∀ a b x U,
    coordinates (x,U) ∈ filtration.layer (bidegree a b) ↔
      (1 < a ∨ 0 < b → x = 0) ∧
      (∀ i, 0 < a ∨ i.val + 1 < b → U.1 i = 0 ∧ ∀ j, U.2.1 j i = 0) ∧
      (∀ i, 1 < a ∨ i.val + 1 < b → U.2.2 i = 0)
  ordinary_coordinates : ∀ i x U,
    coordinates (x,U) ∈ space.lieLayer i ↔
      (1 < i → x = 0) ∧
      (∀ k, k.val + 1 < i → U.1 k = 0 ∧ ∀ j, U.2.1 j k = 0) ∧
      (∀ k, k.val + 2 < i → U.2.2 k = 0)
  bracket_coordinates : ∀ x y U V,
    let W := coordinates.symm ⁅coordinates (x,U), coordinates (y,V)⁆
    W.1 = 0 ∧
    ∀ i,
      (W.2.1 i : N.Algebra) = gradedBracket U.1 V.1 i ∧
      (∀ j, (W.2.2.1 j i : N.Algebra) =
        gradedBracket U.1 (V.2.1 j) i + gradedBracket (U.2.1 j) V.1 i) ∧
      (W.2.2.2 i : N.Algebra) =
        gradedBracket U.1 V.2.2 i + gradedBracket U.2.2 V.1 i +
          ∑ j, (y j • (U.2.1 j i : N.Algebra) - x j • (V.2.1 j i : N.Algebra))

/-- The model is fixed before the trajectory coefficients or chart windows are chosen. -/
def realizationStatement : Prop :=
  ∀ t c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) {d : ℕ} {M : FilteredNilmanifold N t}
      (B : AdaptedIntegralBasis M d) {L : Filtration N (totalDegreeSet 2 t)}
      {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _)),
      0 < t → ControlledModel B A c →
      UsesOriginalLayers M.toFilteredLieGroup L → IsControlledBasis b B A c →
      0 < q → (q : ℝ) ≤ Q A c → ControlledModel G.basis A c →
      InvTagsSpec.ControlledComponentCoordinates G A c →
      ∀ m, ControlledCount A c m →
      ∃ H : SemidirectModel (F := M.toFilteredLieGroup) G m A C,
      ∀ (r : ℕ) (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin r))
        (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ),
        ControlledVectorObservable G.basis A c Θ → IsUnitVectorObservable Θ →
        HasVectorVerticalFrequency ξ Θ →
        ∃ η : H.filtration.layer (bidegree 1 t) →ₗ[ℝ] ℝ,
          (∀ (Z : H.filtration.layer (bidegree 1 t)),
            ∃ Z' : lieLayerSpace G.space.toFilteredLieGroup t,
              G.group.exp (Z' : G.group.Algebra) =
                H.projection (H.tagExp (H.coordinates.symm (Z : H.group.Algebra)).2) ∧
              η Z = ξ Z') ∧
          (∀ (i : Fin H.dim) (hi : H.basis.basis i ∈ H.filtration.layer (bidegree 1 t)),
            |η ⟨H.basis.basis i, hi⟩| ≤ Q A C) ∧
          ∀ (s : CoefficientLifts B A c)
            (constant : ∀ i : Fin (t + 1), CoefficientSpace M.toFilteredLieGroup i)
            (amplitude : ∀ i : Fin (t + 1), Fin m → CoefficientSpace M.toFilteredLieGroup i)
            (β lo hi : Fin m → ℝ),
            (∀ j, hi j - lo j ≤ 1 / 20) →
            ∃ p : Trajectory H.filtration,
              (∀ h n : ℝ, p.eval ![h,n] =
                (H.tagExp (fun i => n ^ (i.val + 1) • s.lift i.succ (constant i.succ),
                  fun j i => n ^ (i.val + 1) • s.lift i.succ (amplitude i.succ j), 0) : H.group.G) *
                  H.T (Multiplicative.ofAdd (fun j => β j * h))) ∧
              ∀ a : Fin r, ∃ O : H.space.Quotient → ℂ,
                ControlledObservable H.basis A C O ∧
                InvPolySpec.HasVerticalFrequency H.space η O ∧
                (∀ x (g : H.tagGroup), (∀ j, x j ∈ Set.Ico
                  (chartLower (lo j) (hi j)) (chartLower (lo j) (hi j) + 1)) →
                  O (QuotientGroup.mk (H.split (x,g))) =
                    (∏ j, (cutoff (chartLower (lo j) (hi j)) (x j) : ℂ)) *
                      Θ (QuotientGroup.mk (H.projection g)) a) ∧
                ∀ (h : ℤ), (∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Icc (lo j) (hi j)) →
                  ∀ (n : ℝ) (g : G.group.G),
                    HasTwoTagCoordinates G g
                      (fun i => n ^ (i.val + 1) • s.lift i.succ (constant i.succ))
                      (fun i => ∑ j, Int.fract (β j * (h : ℝ)) •
                        (n ^ (i.val + 1) • s.lift i.succ (amplitude i.succ j))) →
                    O (QuotientGroup.mk (p.eval ![(h : ℝ), n])) = Θ (QuotientGroup.mk g) a

end

end LocalUniformity.InvTwoVariableSpec
