import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GroundCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LevelCertificates
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_08
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_07
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_01
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli

namespace PC2D1.FND06.GenericObstruction
open FND05.SequenceTrees GroundCodes LevelCertificates Projective Analytic MeasureTheory
open scoped ENNReal symmDiff
noncomputable section

def coin : Measure Cantor :=
  Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.bernoulliMeasure true false
    ⟨1/2, by constructor <;> norm_num⟩)

def negligible (I : Ideal) (A : Set Cantor) : Prop :=
  match I with
  | .null => coin A = 0
  | .meager => IsMeagre A

def regular (I : Ideal) (A : Set Cantor) : Prop :=
  ∃ B, MeasurableSet B ∧ negligible I (A ∆ B)

def bits (z : Cantor) : RealCode := fun n => z n = true

/-- Reals of L[r] presented as subsets of omega in countable limit segments. -/
def ground (r u : RealCode) : Prop :=
  ∃ A c, Segment A r c ∧ ∃ a, A.node a ∧ ∀ v : V, v ∈ c a ↔ ∃ k, u k ∧ vn k = v

def listed (u : RealCode) (n : ℕ) (s : List Bool) :=
  u (Nat.pair n (Encodable.encode s))

def opened (u : RealCode) (n : ℕ) : Set Cantor :=
  {x | ∃ s, listed u n s ∧ x ∈ cylinder s}

/-- Elementary small Borel codes of D01-06. The finite test compares
dyadic masses of finite unions of binary cylinders. -/
def test (I : Ideal) (u : RealCode) : Prop :=
  match I with
  | .null => ∀ n (L : List (List Bool)), (∀ s ∈ L, listed u n s) →
      coin (⋃ s ∈ L, cylinder s) ≤ (1 / 2 : ℝ≥0∞)^n
  | .meager => ∀ n (s : List Bool), ∃ t, listed u n t ∧
      (cylinder s ∩ cylinder t).Nonempty

def covered (I : Ideal) (u : RealCode) : Set Cantor :=
  match I with
  | .null => ⋂ n, opened u n
  | .meager => ⋃ n, (opened u n)ᶜ

def nongeneric (I : Ideal) (r : RealCode) : Set Cantor :=
  {x | ∃ u, ground r u ∧ test I u ∧ x ∈ covered I u}

def extract (z : Cantor) (a : ℕ) : RealCode :=
  fun k => ∃ y, (frame (bits z)).edge y a ∧ numbers (bits z) y k

def cert (I : Ideal) (r : RealCode) : Set (Cantor × Cantor) :=
  {p | valid r (bits p.2) ∧ ∃ a, (frame (bits p.2)).node a ∧
    (∀ y, (frame (bits p.2)).edge y a → ∃ k, numbers (bits p.2) y k) ∧
    test I (extract p.2 a) ∧ p.1 ∈ covered I (extract p.2 a)}

local instance cantorPolish : PolishSpace Cantor := by constructor
def showsCode (w u : RealCode) (a : ℕ) :=
  (frame w).node a ∧ (∀ y, (frame w).edge y a → ∃ k, numbers w y k) ∧
  ∀ k, u k ↔ ∃ y, (frame w).edge y a ∧ numbers w y k

def streamOf (x : RealCode) : Cantor := by
  classical
  exact fun i => decide (x i)

/-- Truth in actual sets, independent of the enumeration of the level. -/
def setTruth (D : Set V) (r : RealCode) : F → List V → Prop
  | .eq a b, v => ∃ x y, v[a]? = some x ∧ v[b]? = some y ∧ x = y
  | .mem a b, v => ∃ x y, v[a]? = some x ∧ v[b]? = some y ∧ x ∈ y
  | .pred a, v => ∃ x, v[a]? = some x ∧ ∃ k, x = vn k ∧ r k
  | .neg p, v => ¬ setTruth D r p v
  | .conj p q, v => setTruth D r p v ∧ setTruth D r q v
  | .ex p, v => ∃ x ∈ D, setTruth D r p (x :: v)


/-- Def with the real predicate, on actual sets. -/
def definables (r : RealCode) (D : Set V) : Set V :=
  {z | ∃ p : F, ∃ v : List V, (∀ x ∈ v, x ∈ D) ∧
    ∀ y : V, y ∈ z ↔ y ∈ D ∧ setTruth D r p (y :: v)}

/-- L[r] at arbitrary ordinal height, taking the union of earlier successors. -/
def levelAt (r : RealCode) (a : Ordinal.{0}) : Set V :=
  {z | ∃ b : Ordinal.{0}, ∃ h : b < a, z ∈ definables r (levelAt r b)}
termination_by a

def inL (r : RealCode) (z : V) := ∃ a, z ∈ levelAt r a

def realSet (u : RealCode) : V := ZFSet.range (fun n : {n // u n} => vn n.val)

def omegaV : V := ZFSet.range vn

def graphOf (x : Cantor) : V :=
  ZFSet.range (fun n => ZFSet.pair (vn n) (vn (if x n then 1 else 0)))

def groundCircuit (r : RealCode) (c : Code V) : Prop :=
  inL r c.nodes ∧ inL r c.edges ∧ inL r c.root ∧ inL r c.neg ∧
  inL r c.indices ∧ inL r c.digits ∧ Valid (· ∈ ·) omegaV c

def interpretation (c : Code V) : Set Cantor :=
  {x | Holds (· ∈ ·) omegaV c (graphOf x)}

/-- All small ground circuits evaluated on ambient Cantor space. -/
def sourceUnion (I : Ideal) (r : RealCode) : Set Cantor :=
  {x | ∃ c, groundCircuit r c ∧ negligible I (interpretation c) ∧ x ∈ interpretation c}

namespace Expected
def levels : Prop := ∀ r u, ground r u ↔ inL r (realSet u)
def identification : Prop := ∀ I r, nongeneric I r = sourceUnion I r

/-- The real witnesses w and u may be interleaved. All clauses except
well-foundedness are uniform arithmetic tests, as is the stage relation. -/
def effective : Prop :=
  Ar (fun r w (_ : ℕ) => arithmetic r w) ∧
  Ar (fun _ w (p : ℕ × ℕ) => (frame w).lt p.1 p.2) ∧
  Ar showsCode ∧
  ∀ I, Ar (fun x u (_ : ℕ) => test I u ∧ streamOf x ∈ covered I u) ∧
    ∀ r x, x ∈ nongeneric I r ↔ ∃ w u a, arithmetic r w ∧ WellFounded (frame w).lt ∧
      showsCode w u a ∧ test I u ∧ x ∈ covered I u

def certificates : Prop := ∀ I r, coanalytic (cert I r) ∧
  nongeneric I r = Prod.fst '' cert I r ∧ sigma 2 (nongeneric I r)
def obstruction : Prop := ∀ I, (∀ A, delta 2 A → regular I A) →
  ∀ r B, MeasurableSet B → B ⊆ nongeneric I r → negligible I B
def existence : Prop := ∀ I, (∀ A, delta 2 A → regular I A) →
  ∀ r, (nongeneric I r)ᶜ.Nonempty
def smallness : Prop := ∀ I, (∀ A, sigma 2 A → regular I A) →
  ∀ r, negligible I (nongeneric I r)
/-- The real witnesses w and u may be interleaved. All clauses except
well-foundedness are uniform arithmetic tests, as is the stage relation. -/
def sourceEffective : Prop :=
  Ar (fun r w (_ : ℕ) => arithmetic r w) ∧
  Ar (fun _ w (p : ℕ × ℕ) => (frame w).lt p.1 p.2) ∧
  Ar showsCode ∧
  ∀ I, Ar (fun x u (_ : ℕ) => test I u ∧ streamOf x ∈ covered I u) ∧
    ∀ r x, x ∈ sourceUnion I r ↔ ∃ w u a, arithmetic r w ∧ WellFounded (frame w).lt ∧
      showsCode w u a ∧ test I u ∧ x ∈ covered I u

def sourceCertificates : Prop := ∀ I r, coanalytic (cert I r) ∧
  sourceUnion I r = Prod.fst '' cert I r ∧ sigma 2 (sourceUnion I r)
def sourceObstruction : Prop := ∀ I, (∀ A, delta 2 A → regular I A) →
  ∀ r B, MeasurableSet B → B ⊆ sourceUnion I r → negligible I B
def sourceExistence : Prop := ∀ I, (∀ A, delta 2 A → regular I A) →
  ∀ r, (sourceUnion I r)ᶜ.Nonempty
def sourceSmallness : Prop := ∀ I, (∀ A, sigma 2 A → regular I A) →
  ∀ r, negligible I (sourceUnion I r)
end Expected
end
end PC2D1.FND06.GenericObstruction
