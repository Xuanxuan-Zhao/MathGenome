import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.CubeGeometry
import Mathlib.Logic.Function.Iterate

open MeasureTheory Set
open scoped ENNReal

namespace Specs.AN06.Geometry

noncomputable section

variable {d : ℕ}

def DyadicIndexType := ℕ → Type
abbrev DyadicIndexValue : DyadicIndexType := fun d => ℤ × (Fin d → ℤ)

/-- A geometric cube written in the lower-inclusive, upper-exclusive convention. -/
def dyadicBoxValue (Q : CubeValue d) : Set (Point d) :=
  halfOpenCubeSetValue Q (fun _ => true)

def cubeLowerValue (Q : CubeValue d) : Point d :=
  WithLp.toLp 2 (fun i => Q.1 i - (Q.2 : ℝ) / 2)

def cubeFromLowerValue (a : Point d) (s : {r : ℝ // 0 < r}) : CubeValue d :=
  (WithLp.toLp 2 (fun i => a i + (s : ℝ) / 2), s)

/-- The bit selects the lower or upper half in each coordinate. -/
def bisectCubeValue (Q : CubeValue d) (b : Fin d → Bool) : CubeValue d :=
  let s : {r : ℝ // 0 < r} := ⟨(Q.2 : ℝ) / 2, half_pos Q.2.property⟩
  cubeFromLowerValue
    (WithLp.toLp 2 (fun i => cubeLowerValue Q i + if b i then (s : ℝ) else 0)) s

structure DyadicGridData (d : ℕ) where
  Index : Type
  level : Index → ℤ
  cube : Index → CubeValue d
  baseSide : {s : ℝ // 0 < s}
  parent : Index → Index

def DyadicGridType := ℕ → Type 1
def DyadicGridValue : DyadicGridType := DyadicGridData

/-- A countable family of half-open partitions with a parent at the next scale.
Nesting and the subdivision into children are consequences of these conditions. -/
structure DyadicGridAxioms (G : DyadicGridData d) : Prop where
  countable : Countable G.Index
  side_eq : ∀ q, ((G.cube q).2 : ℝ) = (G.baseSide : ℝ) * (2 : ℝ) ^ G.level q
  partition : ∀ (k : ℤ) (x : Point d),
    ∃! q, G.level q = k ∧ x ∈ dyadicBoxValue (G.cube q)
  parent_level : ∀ q, G.level (G.parent q) = G.level q + 1
  subset_parent : ∀ q, dyadicBoxValue (G.cube q) ⊆ dyadicBoxValue (G.cube (G.parent q))

def IsDyadicGridValue (G : DyadicGridData d) : Prop := DyadicGridAxioms G

/-- A translate and positive rescaling of the usual integer lattice grid. -/
def latticeDyadicGridValue (a : Point d) (s : {r : ℝ // 0 < r}) : DyadicGridData d where
  Index := DyadicIndexValue d
  level := Prod.fst
  baseSide := s
  parent q := (q.1 + 1, fun i => q.2 i / 2)
  cube q :=
    let t : {r : ℝ // 0 < r} :=
      ⟨(s : ℝ) * (2 : ℝ) ^ q.1, mul_pos s.property (zpow_pos zero_lt_two _)⟩
    cubeFromLowerValue (WithLp.toLp 2 (fun i => a i + (t : ℝ) * (q.2 i : ℝ))) t

def standardDyadicGridValue (d : ℕ) : DyadicGridData d :=
  latticeDyadicGridValue 0 ⟨1, zero_lt_one⟩

def topDyadicGridValue (Q : CubeValue d) : DyadicGridData d :=
  latticeDyadicGridValue (cubeLowerValue Q) Q.2

def dyadicContainingValue (G : DyadicGridData d) (hG : IsDyadicGridValue G)
    (k : ℤ) (x : Point d) : G.Index :=
  Classical.choose (hG.partition k x).exists

def dyadicAncestorValue (G : DyadicGridData d) (q : G.Index) (n : ℕ) : G.Index :=
  G.parent^[n] q

def dyadicChildrenValue (G : DyadicGridData d) (q : G.Index) : Set G.Index :=
  {r | G.parent r = q}

def dyadicDescendantsValue (G : DyadicGridData d) (q : G.Index) : Set G.Index :=
  {r | ∃ n : ℕ, dyadicAncestorValue G r n = q}

noncomputable def dyadicAverageValue {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Point d → E) (Q : CubeValue d) : E :=
  (volume (dyadicBoxValue Q)).toReal⁻¹ • ∫ x in dyadicBoxValue Q, f x

def dyadicNonnegAverageValue (f : Point d → ℝ≥0∞) (Q : CubeValue d) : ℝ≥0∞ :=
  (∫⁻ x in dyadicBoxValue Q, f x) / volume (dyadicBoxValue Q)

def dyadicAbsAverageValue {E : Type} [NormedAddCommGroup E]
    (f : Point d → E) (Q : CubeValue d) : ℝ≥0∞ :=
  dyadicNonnegAverageValue (fun x => ‖f x‖ₑ) Q

def dyadicMaximalOnValue {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (S : Set G.Index) (f : Point d → E) (x : Point d) : ℝ≥0∞ :=
  ⨆ q : S, ⨆ (_ : x ∈ dyadicBoxValue (G.cube q)), dyadicAbsAverageValue f (G.cube q)

def dyadicMaximalValue {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (f : Point d → E) (x : Point d) : ℝ≥0∞ :=
  ⨆ q : G.Index, ⨆ (_ : x ∈ dyadicBoxValue (G.cube q)), dyadicAbsAverageValue f (G.cube q)

def localDyadicMaximalValue {E : Type} [NormedAddCommGroup E] (Q : CubeValue d)
    (f : Point d → E) (x : Point d) : ℝ≥0∞ :=
  dyadicMaximalOnValue (topDyadicGridValue Q)
    (dyadicDescendantsValue (topDyadicGridValue Q) (0, fun _ => 0)) f x

def DyadicBoxType := type_of% (@dyadicBoxValue)
def CubeLowerType := type_of% (@cubeLowerValue)
def CubeFromLowerType := type_of% (@cubeFromLowerValue)
def BisectCubeType := type_of% (@bisectCubeValue)
def IsDyadicGridType := type_of% (@IsDyadicGridValue)
def LatticeDyadicGridType := type_of% (@latticeDyadicGridValue)
def StandardDyadicGridType := type_of% (@standardDyadicGridValue)
def TopDyadicGridType := type_of% (@topDyadicGridValue)
def DyadicContainingType := type_of% (@dyadicContainingValue)
def DyadicAncestorType := type_of% (@dyadicAncestorValue)
def DyadicChildrenType := type_of% (@dyadicChildrenValue)
def DyadicDescendantsType := type_of% (@dyadicDescendantsValue)
def DyadicAverageType := type_of% (@dyadicAverageValue)
def DyadicNonnegAverageType := type_of% (@dyadicNonnegAverageValue)
def DyadicAbsAverageType := type_of% (@dyadicAbsAverageValue)
def DyadicMaximalOnType := type_of% (@dyadicMaximalOnValue)
def DyadicMaximalType := type_of% (@dyadicMaximalValue)
def LocalDyadicMaximalType := type_of% (@localDyadicMaximalValue)

def MemDyadicBox : Prop := ∀ {d : ℕ} (Q : CubeValue d) (x : Point d),
  x ∈ dyadicBoxValue Q ↔
    ∀ i, cubeLowerValue Q i ≤ x i ∧ x i < cubeLowerValue Q i + (Q.2 : ℝ)

def MeasurableSetDyadicBox : Prop := ∀ {d : ℕ} (Q : CubeValue d),
  MeasurableSet (dyadicBoxValue Q)

def DyadicBoxAeEq : Prop := ∀ {d : ℕ} (Q : CubeValue d),
  dyadicBoxValue Q =ᵐ[(volume : Measure (Point d))] cubeSetValue Q

def VolumeDyadicBox : Prop := ∀ {d : ℕ} (Q : CubeValue d),
  volume (dyadicBoxValue Q) = (ENNReal.ofReal Q.2) ^ d

def DyadicAverageEq : Prop := ∀ {d : ℕ} (f : Point d → ℂ) (Q : CubeValue d),
  dyadicAverageValue f Q = averageValue f Q

def DyadicAbsAverageEq : Prop := ∀ {d : ℕ} (f : Point d → ℂ) (Q : CubeValue d),
  dyadicAbsAverageValue f Q = absAverageValue f Q

def MemStandardDyadicCube : Prop :=
  ∀ {d : ℕ} (q : DyadicIndexValue d) (x : Point d),
    x ∈ dyadicBoxValue ((standardDyadicGridValue d).cube q) ↔
      ∀ i, (2 : ℝ) ^ q.1 * (q.2 i : ℝ) ≤ x i ∧
        x i < (2 : ℝ) ^ q.1 * ((q.2 i : ℝ) + 1)

def LatticeIsDyadicGrid : Prop :=
  ∀ {d : ℕ} (a : Point d) (s : {r : ℝ // 0 < r}),
    IsDyadicGridValue (latticeDyadicGridValue a s)

def StandardIsDyadicGrid : Prop := ∀ d, IsDyadicGridValue (standardDyadicGridValue d)

def TopIsDyadicGrid : Prop := ∀ {d : ℕ} (Q : CubeValue d),
  IsDyadicGridValue (topDyadicGridValue Q)

def TopDyadicGridRoot : Prop := ∀ {d : ℕ} (Q : CubeValue d),
  (topDyadicGridValue Q).cube (0, fun _ => 0) = Q

def DyadicContainingSpec : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (hG : IsDyadicGridValue G) (k : ℤ) (x : Point d),
  G.level (dyadicContainingValue G hG k x) = k ∧
    x ∈ dyadicBoxValue (G.cube (dyadicContainingValue G hG k x))

def DyadicContainingUnique : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (hG : IsDyadicGridValue G) (k : ℤ) (x : Point d) (q : G.Index),
  G.level q = k → x ∈ dyadicBoxValue (G.cube q) → q = dyadicContainingValue G hG k x

def DyadicAncestorSpec : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q : G.Index) (n : ℕ),
  G.level (dyadicAncestorValue G q n) = G.level q + n ∧
    dyadicBoxValue (G.cube q) ⊆ dyadicBoxValue (G.cube (dyadicAncestorValue G q n))

def DyadicParentUnique : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q r : G.Index),
  G.level r = G.level q + 1 →
    dyadicBoxValue (G.cube q) ⊆ dyadicBoxValue (G.cube r) → r = G.parent q

def DyadicAncestorOfInter : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q r : G.Index), G.level q ≤ G.level r →
  (dyadicBoxValue (G.cube q) ∩ dyadicBoxValue (G.cube r)).Nonempty →
    dyadicAncestorValue G q (G.level r - G.level q).toNat = r

def DyadicNestedOrDisjoint : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q r : G.Index),
  dyadicBoxValue (G.cube q) ⊆ dyadicBoxValue (G.cube r) ∨
    dyadicBoxValue (G.cube r) ⊆ dyadicBoxValue (G.cube q) ∨
    Disjoint (dyadicBoxValue (G.cube q)) (dyadicBoxValue (G.cube r))

def VolumeDyadicParent : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q : G.Index),
  volume (dyadicBoxValue (G.cube (G.parent q))) =
    (2 : ℝ≥0∞) ^ d * volume (dyadicBoxValue (G.cube q))

def DyadicChildrenBisection : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q : G.Index),
  ∃ e : (Fin d → Bool) ≃ dyadicChildrenValue G q,
    ∀ b, G.cube (e b).1 = bisectCubeValue (G.cube q) b

def DyadicChildrenPartition : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q : G.Index),
  (Pairwise fun r t : dyadicChildrenValue G q =>
    Disjoint (dyadicBoxValue (G.cube r.1)) (dyadicBoxValue (G.cube t.1))) ∧
  (⋃ r : dyadicChildrenValue G q, dyadicBoxValue (G.cube r.1)) = dyadicBoxValue (G.cube q)

def DyadicChildrenCard : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q : G.Index),
  Nat.card (dyadicChildrenValue G q) = 2 ^ d

def DyadicDescendantStep : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (q r : G.Index) (n : ℕ),
  dyadicAncestorValue G r (n + 1) = q ↔
    ∃ t : dyadicChildrenValue G q, dyadicAncestorValue G r n = t.1

def DyadicDescendantPartition : Prop := ∀ {d : ℕ} (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q : G.Index) (n : ℕ) (x : Point d),
  x ∈ dyadicBoxValue (G.cube q) ↔
    ∃! r : G.Index, dyadicAncestorValue G r n = q ∧ x ∈ dyadicBoxValue (G.cube r)

end

end Specs.AN06.Geometry
