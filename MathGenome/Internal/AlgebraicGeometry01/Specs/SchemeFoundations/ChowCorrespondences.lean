import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GraphPullbackAndChowProjection
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperFlatChowBaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u

namespace Specs.SchemeFoundations.ChowCorrespondences

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (chowPushExistsType)
open GraphPullbackAndChowProjection
open ChowIntersectionRing (ComponentPresentation)

noncomputable section

/-- Operations on finite-type schemes and projection formulas in integral and
component coordinates. -/
def chowOperationsType : Prop :=
  chowPushExistsType.{u} ∧
  FlatPullbackOnChow.chowPullbackType.{u} ∧
  ChowFirstChernAction.chernActionExistsType.{u} ∧
  ProperFlatChowBaseChange.chowBaseChangeType.{u} ∧
  ChowFirstChernAction.properProjectionType.{u} ∧
  ChowFirstChernAction.flatCompatibilityType.{u} ∧
  FlatPullbackOfChowProducts.gradedRingPullbackType.{u} ∧
  projectionFormulaType.{u} ∧ componentwiseProjectionFormulaType.{u}

/-- The graph formula on the actual product of smooth projective schemes,
including the comparison with the operations in component coordinates. -/
def ambientChowOperationsType : Prop :=
  ambientProductChowExistsType.{u} ∧
  ambientProductSndPullType.{u} ∧
  graphClassOnBlocksType.{u} ∧
  ambientGraphPullbackOnComponentsType.{u} ∧
  ambientProjectionFormulaType.{u} ∧
  FlatPullbackOfChowProducts.ambientRingPullbackType.{u} ∧
  ambientAgreesWithFlatType.{u}

variable {k : Type u} [Field k] {X Y Z T : Scheme.{u}}
variable {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
variable {s : Z ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)}
variable {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}

/-- Degree `r` corresponds to codimension `dim X + r`, or equivalently
dimension `dim Y - r` in the product. -/
abbrev Correspondence (D : ProductChow A B) (r : ℤ) :=
  D.product.chow ((B.dim : ℤ) - r)

def correspondenceType :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q},
    ProductChow A B → ℤ → Type u

def correspondenceGradeType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} (D : ProductChow A B) (r : ℤ),
    (B.dim : ℤ) - r = (D.product.dim : ℤ) - ((A.dim : ℤ) + r)

/-- Projection from the right-associated product onto the first and one
other factor. -/
def selectPair {v : T ⟶ Spec (.of k)} (f : T ⟶ Y) (hf : f ≫ q = v) :
    pullback p v ⟶ pullback p q :=
  pullback.lift (pullback.fst p v) (pullback.snd p v ≫ f)
    (by rw [Category.assoc, hf, pullback.condition])

theorem selectPair_isPullback {v : T ⟶ Spec (.of k)} (f : T ⟶ Y) (hf : f ≫ q = v) :
    IsPullback (pullback.snd p v) (selectPair (p := p) f hf) f (pullback.snd p q) := by
  subst v
  let h := (IsPullback.of_hasPullback p (f ≫ q)).flip
  let h' := (IsPullback.of_hasPullback p q).flip
  have hp := IsPullback.of_bot' h h'
  convert hp using 1
  apply pullback.hom_ext <;> simp [selectPair]

theorem fstOver (_D : ProductChow B C) : (fst (p := q) (q := s)) ≫ q = productMap q s := rfl

theorem sndOver (_D : ProductChow B C) : (snd (p := q) (q := s)) ≫ s = productMap q s :=
  pullback.condition.symm

abbrev proj12 (D : ProductChow B C) :=
  selectPair (p := p) (fst (p := q) (q := s)) (fstOver D)

abbrev proj13 (D : ProductChow B C) :=
  selectPair (p := p) (snd (p := q) (q := s)) (sndOver D)

instance proj12Flat (D : ProductChow B C) : Flat (proj12 (p := p) D) :=
  letI := D.fstFlat
  MorphismProperty.of_isPullback (selectPair_isPullback _ (fstOver D)) inferInstance

instance proj13Proper (D : ProductChow B C) : IsProper (proj13 (p := p) D) :=
  letI := D.sndProper
  MorphismProperty.of_isPullback (selectPair_isPullback _ (sndOver D)) inferInstance

/-- The two induced maps occurring in the composition formula on the
right-associated triple product. The third map is its second projection. -/
structure TripleChow (D₁₂ : ProductChow A B) (D₂₃ : ProductChow B C)
    (D₁₃ : ProductChow A C) where
  outer : ProductChow A D₂₃.product
  pull12 : FlatChow outer.product D₁₂.product (proj12 D₂₃)
  push13 : ProperChow outer.product D₁₃.product (proj13 D₂₃)

def tripleChowExistsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}
    (D₁₂ : ProductChow A B) (D₂₃ : ProductChow B C) (D₁₃ : ProductChow A C),
    Nonempty (TripleChow D₁₂ D₂₃ D₁₃)

variable {D₁₂ : ProductChow A B} {D₂₃ : ProductChow B C} {D₁₃ : ProductChow A C}

/-- Push forward the product of the two pulled-back classes. Its dimension
grade is `dim Z - (r + s)`, the grade of the composite. -/
def composeValue (D : TripleChow D₁₂ D₂₃ D₁₃) (r l : ℤ)
    (a : Correspondence D₁₂ r) (b : Correspondence D₂₃ l) : Correspondence D₁₃ (r + l) :=
  letI := D.outer.sndFlat
  let i := (D₁₂.product.dim : ℤ) - ((B.dim : ℤ) - r)
  let j := (D₂₃.product.dim : ℤ) - ((C.dim : ℤ) - l)
  let a' : D₁₂.product.graded i := cast (congrArg D₁₂.product.chow (by dsimp [i]; omega)) a
  let b' : D₂₃.product.graded j := cast (congrArg D₂₃.product.chow (by dsimp [j]; omega)) b
  let c := D.outer.product.ring.mul (D.pull12.pull i a') (D.outer.sndPull.pull j b')
  cast (congrArg D₁₃.product.chow (by
    have h := D.outer.dim_eq
    have h' := D₁₂.dim_eq
    dsimp [i, j]
    omega)) (D.push13.push _ c)

def composeType :=
  ∀ {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}
    {D₁₂ : ProductChow A B} {D₂₃ : ProductChow B C} {D₁₃ : ProductChow A C},
    TripleChow D₁₂ D₂₃ D₁₃ → ∀ r l : ℤ,
      Correspondence D₁₂ r → Correspondence D₂₃ l → Correspondence D₁₃ (r+l)

/-- The connected composition is biadditive in the prescribed grades. -/
def composeBilinearType : Prop :=
  ∀ {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}
    {D₁₂ : ProductChow A B} {D₂₃ : ProductChow B C} {D₁₃ : ProductChow A C}
    (D : TripleChow D₁₂ D₂₃ D₁₃) (r l : ℤ),
    ∃ F : Correspondence D₁₂ r →+ Correspondence D₂₃ l →+ Correspondence D₁₃ (r + l),
      ∀ a b, F a b = composeValue D r l a b

def diagonalType :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    {A : ChowVariety p} (D : ProductChow A A), Correspondence D 0

def diagonalValue : diagonalType.{u} := fun D =>
  cast (congrArg D.product.chow (by omega)) (graphClass D (𝟙 _) (Category.id_comp _))

def composeAssociativeType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y Z T : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {s : Z ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s} {E : ChowVariety t}
    {D₁₂ : ProductChow A B} {D₂₃ : ProductChow B C} {D₃₄ : ProductChow C E}
    {D₁₃ : ProductChow A C} {D₂₄ : ProductChow B E} {D₁₄ : ProductChow A E}
    (D₁₂₃ : TripleChow D₁₂ D₂₃ D₁₃) (D₁₃₄ : TripleChow D₁₃ D₃₄ D₁₄)
    (D₂₃₄ : TripleChow D₂₃ D₃₄ D₂₄) (D₁₂₄ : TripleChow D₁₂ D₂₄ D₁₄)
    (r l m : ℤ) (a : Correspondence D₁₂ r) (b : Correspondence D₂₃ l)
    (c : Correspondence D₃₄ m),
    cast (congrArg (Correspondence D₁₄) (add_assoc r l m))
      (composeValue D₁₃₄ (r + l) m (composeValue D₁₂₃ r l a b) c) =
      composeValue D₁₂₄ r (l + m) a (composeValue D₂₃₄ l m b c)

def diagonalUnitType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {A : ChowVariety p} {B : ChowVariety q}
    {D₁₁ : ProductChow A A} {D₂₂ : ProductChow B B} {D₁₂ : ProductChow A B}
    (D₁₁₂ : TripleChow D₁₁ D₁₂ D₁₂) (D₁₂₂ : TripleChow D₁₂ D₂₂ D₁₂)
    (r : ℤ) (a : Correspondence D₁₂ r),
    cast (congrArg (Correspondence D₁₂) (zero_add r))
      (composeValue D₁₁₂ 0 r (diagonalValue D₁₁) a) = a ∧
    cast (congrArg (Correspondence D₁₂) (add_zero r))
      (composeValue D₁₂₂ r 0 a (diagonalValue D₂₂)) = a

/-- A finite direct sum of the Chow groups of the products of components,
represented as a finite dependent product. -/
abbrev MatrixCorrespondence {ι κ : Type u}
    {E : ι → Scheme.{u}} {F : κ → Scheme.{u}}
    {e : ∀ i, E i ⟶ Spec (.of k)} {f : ∀ j, F j ⟶ Spec (.of k)}
    {V : ∀ i, ChowVariety (e i)} {W : ∀ j, ChowVariety (f j)}
    (D : ∀ i j, ProductChow (V i) (W j)) (r : ℤ) :=
  ∀ i j, Correspondence (D i j) r

def matrixCorrespondenceType :=
  ∀ {k : Type u} [Field k] {ι κ : Type u}
    {E : ι → Scheme.{u}} {F : κ → Scheme.{u}}
    {e : ∀ i, E i ⟶ Spec (.of k)} {f : ∀ j, F j ⟶ Spec (.of k)}
    {V : ∀ i, ChowVariety (e i)} {W : ∀ j, ChowVariety (f j)},
    (∀ i j, ProductChow (V i) (W j)) → ℤ → Type u

open scoped DirectSum in
/-- The entries realize the direct sum for a finite pair of component sets. -/
def matrixDirectSumType : Prop :=
  ∀ {k : Type u} [Field k] {ι κ : Type u} [Finite ι] [Finite κ]
    {E : ι → Scheme.{u}} {F : κ → Scheme.{u}}
    {e : ∀ i, E i ⟶ Spec (.of k)} {f : ∀ j, F j ⟶ Spec (.of k)}
    {V : ∀ i, ChowVariety (e i)} {W : ∀ j, ChowVariety (f j)}
    (D : ∀ i j, ProductChow (V i) (W j)) (r : ℤ),
    ∃ e : MatrixCorrespondence D r ≃+ (⨁ ij : ι × κ, Correspondence (D ij.1 ij.2) r),
      ∀ a i j, e a (i, j) = a i j

def matrixComposeValue {ι κ τ : Type u} [Fintype κ]
    {E : ι → Scheme.{u}} {F : κ → Scheme.{u}} {G : τ → Scheme.{u}}
    {e : ∀ i, E i ⟶ Spec (.of k)} {f : ∀ j, F j ⟶ Spec (.of k)}
    {g : ∀ l, G l ⟶ Spec (.of k)}
    {V : ∀ i, ChowVariety (e i)} {W : ∀ j, ChowVariety (f j)}
    {U : ∀ l, ChowVariety (g l)}
    {D₁₂ : ∀ i j, ProductChow (V i) (W j)}
    {D₂₃ : ∀ j l, ProductChow (W j) (U l)}
    {D₁₃ : ∀ i l, ProductChow (V i) (U l)}
    (D : ∀ i j l, TripleChow (D₁₂ i j) (D₂₃ j l) (D₁₃ i l))
    (r s : ℤ) (a : MatrixCorrespondence D₁₂ r) (b : MatrixCorrespondence D₂₃ s) :
    MatrixCorrespondence D₁₃ (r + s) :=
  fun i l => ∑ j, composeValue (D i j l) r s (a i j) (b j l)

def matrixComposeType :=
  ∀ {k : Type u} [Field k] {ι κ τ : Type u} [Fintype κ]
    {E : ι → Scheme.{u}} {F : κ → Scheme.{u}} {G : τ → Scheme.{u}}
    {e : ∀ i, E i ⟶ Spec (.of k)} {f : ∀ j, F j ⟶ Spec (.of k)}
    {g : ∀ l, G l ⟶ Spec (.of k)}
    {V : ∀ i, ChowVariety (e i)} {W : ∀ j, ChowVariety (f j)}
    {U : ∀ l, ChowVariety (g l)}
    {D₁₂ : ∀ i j, ProductChow (V i) (W j)}
    {D₂₃ : ∀ j l, ProductChow (W j) (U l)}
    {D₁₃ : ∀ i l, ProductChow (V i) (U l)},
    (∀ i j l, TripleChow (D₁₂ i j) (D₂₃ j l) (D₁₃ i l)) →
    ∀ r s : ℤ, MatrixCorrespondence D₁₂ r → MatrixCorrespondence D₂₃ s →
      MatrixCorrespondence D₁₃ (r + s)

/-- An entry of the identity matrix is the class of the diagonal on its
component, and is zero for two distinct components. -/
def matrixDiagonalValue {ι : Type u} [DecidableEq ι]
    {E : ι → Scheme.{u}} {e : ∀ i, E i ⟶ Spec (.of k)}
    {V : ∀ i, ChowVariety (e i)} (D : ∀ i j, ProductChow (V i) (V j)) :
    MatrixCorrespondence D 0 :=
  fun i j => if h : i = j then h ▸ diagonalValue (D i i) else 0

def matrixDiagonalType :=
  ∀ {k : Type u} [Field k] {ι : Type u} [DecidableEq ι]
    {E : ι → Scheme.{u}} {e : ∀ i, E i ⟶ Spec (.of k)}
    {V : ∀ i, ChowVariety (e i)} (D : ∀ i j, ProductChow (V i) (V j)),
    MatrixCorrespondence D 0

/-- The unit matrix is obtained by restricting the actual diagonal class,
taking the dimension of the target component on each block. -/
def ambientDiagonalOnBlocksType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} [IsSeparated p] [IsNoetherian (pullback p p)]
    {ι : Type u} [Finite ι] [DecidableEq ι]
    {E : ComponentPresentation p ι} {R : ComponentRings E}
    (C : ProductBlockCover E E) (D : ComponentProducts R R)
    (DW : ChowSplitting (C.presentation D)),
    ChowIntersectionRing.IsChowDecomposition (C.presentation D) DW →
    ∀ i v : ι,
      DW ((E.dim v : ℤ) - 0) (ambientGraphClass (𝟙 X) (Category.id_comp p) _) (i, v) =
        matrixDiagonalValue D i v

/-- A connected smooth projective scheme has the integral Chow presentation
used by the correspondence construction. -/
def connectedChowExistsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [Smooth p],
    ClassicalProjectiveMorphisms.ClassicallyProjective p → Nonempty (ChowVariety p)

/-- Presentation by genuine connected components, with the prescribed Chow
rings on those components. The empty scheme gives an empty index type. -/
def componentChowExistsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p],
    ClassicalProjectiveMorphisms.ClassicallyProjective p →
    ∃ (ι : Type u) (_ : Finite ι) (E : ComponentPresentation p ι),
      Nonempty (∀ i, ChowVariety (E.inclusion i ≫ p))

def matrixAssociativeType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {ι κ τ ν : Type u} [Fintype κ] [Fintype τ]
    {E : ι → Scheme.{u}} {F : κ → Scheme.{u}} {G : τ → Scheme.{u}} {H : ν → Scheme.{u}}
    {e : ∀ i, E i ⟶ Spec (.of k)} {f : ∀ j, F j ⟶ Spec (.of k)}
    {g : ∀ l, G l ⟶ Spec (.of k)} {h : ∀ m, H m ⟶ Spec (.of k)}
    {V : ∀ i, ChowVariety (e i)} {W : ∀ j, ChowVariety (f j)}
    {U : ∀ l, ChowVariety (g l)} {Q : ∀ m, ChowVariety (h m)}
    {D₁₂ : ∀ i j, ProductChow (V i) (W j)}
    {D₂₃ : ∀ j l, ProductChow (W j) (U l)}
    {D₃₄ : ∀ l m, ProductChow (U l) (Q m)}
    {D₁₃ : ∀ i l, ProductChow (V i) (U l)}
    {D₂₄ : ∀ j m, ProductChow (W j) (Q m)}
    {D₁₄ : ∀ i m, ProductChow (V i) (Q m)}
    (D₁₂₃ : ∀ i j l, TripleChow (D₁₂ i j) (D₂₃ j l) (D₁₃ i l))
    (D₁₃₄ : ∀ i l m, TripleChow (D₁₃ i l) (D₃₄ l m) (D₁₄ i m))
    (D₂₃₄ : ∀ j l m, TripleChow (D₂₃ j l) (D₃₄ l m) (D₂₄ j m))
    (D₁₂₄ : ∀ i j m, TripleChow (D₁₂ i j) (D₂₄ j m) (D₁₄ i m))
    (r s t : ℤ) (a : MatrixCorrespondence D₁₂ r) (b : MatrixCorrespondence D₂₃ s)
    (c : MatrixCorrespondence D₃₄ t),
    cast (congrArg (MatrixCorrespondence D₁₄) (add_assoc r s t))
      (matrixComposeValue D₁₃₄ (r + s) t (matrixComposeValue D₁₂₃ r s a b) c) =
    matrixComposeValue D₁₂₄ r (s + t) a (matrixComposeValue D₂₃₄ s t b c)

def matrixUnitType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {E : ι → Scheme.{u}} {F : κ → Scheme.{u}}
    {e : ∀ i, E i ⟶ Spec (.of k)} {f : ∀ j, F j ⟶ Spec (.of k)}
    {V : ∀ i, ChowVariety (e i)} {W : ∀ j, ChowVariety (f j)}
    {D₁₁ : ∀ i j, ProductChow (V i) (V j)}
    {D₂₂ : ∀ i j, ProductChow (W i) (W j)}
    {D₁₂ : ∀ i j, ProductChow (V i) (W j)}
    (D₁₁₂ : ∀ i j l, TripleChow (D₁₁ i j) (D₁₂ j l) (D₁₂ i l))
    (D₁₂₂ : ∀ i j l, TripleChow (D₁₂ i j) (D₂₂ j l) (D₁₂ i l))
    (r : ℤ) (a : MatrixCorrespondence D₁₂ r),
    cast (congrArg (MatrixCorrespondence D₁₂) (zero_add r))
      (matrixComposeValue D₁₁₂ 0 r (matrixDiagonalValue D₁₁) a) = a ∧
    cast (congrArg (MatrixCorrespondence D₁₂) (add_zero r))
      (matrixComposeValue D₁₂₂ r 0 a (matrixDiagonalValue D₂₂)) = a

end

end Specs.SchemeFoundations.ChowCorrespondences
