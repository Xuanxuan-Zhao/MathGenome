import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCover
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.UnitCircle
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section

namespace Geo0702.SpinCSpec

open CliffordSpec SpinCoverSpec Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open scoped ContDiff Manifold

abbrev Product (n : ℕ) := SpinGroup n × Circle

theorem spinVal_injective (n : ℕ) : Function.Injective (@spinVal n) :=
  fun _ _ h => Subtype.ext (Units.ext h)

private theorem sign_sq {n : ℕ} {p : Product n} (hs : spinVal p.1 = -1)
    (hz : p.2 = -1) : p * p = 1 := by
  apply Prod.ext
  · apply spinVal_injective n
    change spinVal p.1 * spinVal p.1 = 1
    rw [hs, neg_mul_neg, mul_one]
  · apply Subtype.ext
    change (p.2 : ℂ) * (p.2 : ℂ) = 1
    rw [hz]
    simp

abbrev DiagonalType := (n : ℕ) → Subgroup (Product n)

/-- The simultaneous sign changes, as a subgroup of the actual product. -/
def diagonal (n : ℕ) : Subgroup (Product n) where
  carrier := {p | p = 1 ∨ (spinVal p.1 = -1 ∧ p.2 = -1)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    change ∀ {a b : Product n}, (_ ∨ _) → (_ ∨ _) → (_ ∨ _)
    rintro a b (rfl | ⟨ha, ha'⟩) (rfl | ⟨hb, hb'⟩)
    · exact Or.inl (one_mul _)
    · rw [one_mul]
      exact Or.inr ⟨hb, hb'⟩
    · rw [mul_one]
      exact Or.inr ⟨ha, ha'⟩
    · have e : a = b := Prod.ext (spinVal_injective n (ha.trans hb.symm)) (ha'.trans hb'.symm)
      subst b
      exact Or.inl (sign_sq ha ha')
  inv_mem' := by
    change ∀ {a : Product n}, (_ ∨ _) → (_ ∨ _)
    rintro a (rfl | ⟨ha, ha'⟩)
    · exact Or.inl inv_one
    · rw [inv_eq_of_mul_eq_one_right (sign_sq ha ha')]
      exact Or.inr ⟨ha, ha'⟩

theorem diagonal_central {n : ℕ} {p : Product n} (hp : p ∈ diagonal n)
    (g : Product n) : p * g = g * p := by
  change p = 1 ∨ (spinVal p.1 = -1 ∧ p.2 = -1) at hp
  rcases hp with rfl | ⟨hs, _⟩
  · simp
  · apply Prod.ext
    · apply spinVal_injective n
      change spinVal p.1 * spinVal g.1 = spinVal g.1 * spinVal p.1
      rw [hs]
      simp
    · exact mul_comm p.2 g.2

instance (n : ℕ) : (diagonal n).Normal where
  conj_mem p hp g := by
    rw [← diagonal_central hp g, mul_assoc, mul_inv_cancel, mul_one]
    exact hp

abbrev SpinCType := ℕ → Type

/-- The group quotient with its quotient topology. -/
abbrev SpinC (n : ℕ) := Product n ⧸ diagonal n

abbrev ClassType := (n : ℕ) → Product n →* SpinC n
def classOf : ClassType := fun n => QuotientGroup.mk' (diagonal n)

abbrev CircleInclusionType := (n : ℕ) → Circle →* SpinC n
def circle : CircleInclusionType := fun n =>
  (classOf n).comp ((1 : Circle →* SpinGroup n).prod (MonoidHom.id Circle))

def square : Circle →* Circle where
  toFun z := z ^ 2
  map_one' := one_pow _
  map_mul' z w := mul_pow z w 2

abbrev DeterminantType := (n : ℕ) → SpinC n →* Circle
def determinant : DeterminantType := fun n =>
  QuotientGroup.lift (diagonal n) (square.comp (MonoidHom.snd _ _)) (by
    intro p hp
    change p = 1 ∨ (spinVal p.1 = -1 ∧ p.2 = -1) at hp
    rcases hp with rfl | ⟨_, hp⟩
    · simp
    · change p.2 ^ 2 = 1
      rw [hp]
      apply Subtype.ext
      change ((-(1 : Circle) : Circle) : ℂ) ^ 2 = 1
      simp)

abbrev ProjectionType := (n : ℕ) → 2 ≤ n → SpinC n →* SpinActionSpec.SO n
/-- The homomorphism induced by Clifford conjugation on the first factor.
The factorization is established by the representative formula. -/
def projection : ProjectionType := by
  classical
  intro n hn
  let f := (SpinActionSpec.q n hn).comp (MonoidHom.fst (SpinGroup n) Circle)
  exact if h : diagonal n ≤ f.ker then QuotientGroup.lift (diagonal n) f h else 1

abbrev JointType := (n : ℕ) → 2 ≤ n → SpinC n →* (SpinActionSpec.SO n × Circle)
def joint : JointType := fun n hn => (projection n hn).prod (determinant n)

def RepresentativeFormulas : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (s : SpinGroup n) (z : Circle),
    projection n hn (classOf n (s, z)) = SpinActionSpec.q n hn s ∧
    determinant n (classOf n (s, z)) = z ^ 2

def DiagonalPair : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∃ d : SpinGroup n, spinVal d = -1 ∧
    (diagonal n : Set (Product n)) = {1, (d, -1)}

def CircleKernel : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    Function.Surjective (projection n hn) ∧ Function.Injective (circle n) ∧
    Continuous (circle n) ∧ Topology.IsEmbedding (circle n) ∧
    (∀ c, projection n hn c = 1 ↔ ∃ z, circle n z = c) ∧
    ∀ z c, circle n z * c = c * circle n z

def JointKernel : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    Function.Surjective (joint n hn) ∧
    ∀ c, joint n hn c = 1 ↔ c = 1 ∨ c = circle n (-1)

/-- The Cayley charts with values in the full real coordinate space. -/
@[instance_reducible]
def cayleyCharts {n : ℕ}
    (A : MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)) :
    ChartedSpace (Euclidean (MatrixGroup.dim n)) (MatrixGroup.SO n) where
  atlas := range fun p => (A.chart p).trans
    (Homeomorph.Set.univ (Euclidean (MatrixGroup.dim n))).toOpenPartialHomeomorph
  chartAt p := (A.chart p).trans
    (Homeomorph.Set.univ (Euclidean (MatrixGroup.dim n))).toOpenPartialHomeomorph
  mem_chart_source p := by
    exact ⟨A.center p, mem_univ _⟩
  chart_mem_atlas p := mem_range_self p

/-- The accepted spin charts expressed in the full real coordinate space. -/
@[instance_reducible]
def spinCharts {n : ℕ}
    {f : SpinGroup n →* MatrixGroup.SO n}
    {A : MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)}
    (B : SpinGroupAtlas n f A) :
    ChartedSpace (Euclidean (MatrixGroup.dim n)) (SpinGroup n) where
  atlas := range fun p => (B.chart p).trans
    (Homeomorph.Set.univ (Euclidean (MatrixGroup.dim n))).toOpenPartialHomeomorph
  chartAt p := (B.chart p).trans
    (Homeomorph.Set.univ (Euclidean (MatrixGroup.dim n))).toOpenPartialHomeomorph
  mem_chart_source p := ⟨B.center p, mem_univ _⟩
  chart_mem_atlas p := mem_range_self p

abbrev Model (n : ℕ) :=
  (𝓘(ℝ, Euclidean (MatrixGroup.dim n))).prod (𝓡 1)

abbrev Coord (n : ℕ) :=
  ModelProd (Euclidean (MatrixGroup.dim n)) (EuclideanSpace ℝ (Fin 1))

abbrev Dim (n : ℕ) := MatrixGroup.dim n + 1

/-- Linear change of coordinates from the product model to the standard
Euclidean model. -/
def linearCoordinates (n : ℕ) :
    (Euclidean (MatrixGroup.dim n) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] Euclidean (Dim n) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, Dim])

def standardCoordinates (n : ℕ) : Coord n ≃ₜ ModelSpace (Dim n) .euclidean :=
  (linearCoordinates n).toHomeomorph.trans (Homeomorph.Set.univ _).symm

def standardAtlas (n : ℕ) [ChartedSpace (Coord n) (SpinC n)] :
    Set (ModelChart (Dim n) .euclidean (SpinC n)) :=
  (fun c : OpenPartialHomeomorph (SpinC n) (Coord n) =>
    c.trans (standardCoordinates n).toOpenPartialHomeomorph) '' atlas (Coord n) (SpinC n)

def StandardManifold (n : ℕ) [ChartedSpace (Coord n) (SpinC n)] : Prop :=
  ∃ M : SmoothManifold (Dim n) .euclidean (SpinC n),
    M.topologicalManifold.atlas = standardAtlas n ∧
    M.smoothStructure.val = maximalExtension ⊤ (standardAtlas n)

abbrev MatrixJointType := {n : ℕ} → 2 ≤ n → (SpinActionSpec.SO n ≃* MatrixGroup.SO n) →
    SpinC n →* (MatrixGroup.SO n × Circle)
def matrixJoint : MatrixJointType := fun hn e =>
  (e.toMonoidHom.prodMap (MonoidHom.id Circle)).comp (joint _ hn)

/-- Smoothness uses the quotient topology and the product of the Cayley
and standard smooth circle atlases on the base. -/
def SmoothJointCover : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n),
    IsFrameEquiv e →
    ∀ A : MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ),
    letI := cayleyCharts A
    ∃ S : ChartedSpace (Coord n) (SpinC n),
      letI := S
      T2Space (SpinC n) ∧ SecondCountableTopology (SpinC n) ∧
      IsManifold (Model n) ∞ (SpinC n) ∧
      ContMDiff ((Model n).prod (Model n)) (Model n) ∞
        (fun p : SpinC n × SpinC n => p.1 * p.2) ∧
      ContMDiff (Model n) (Model n) ∞ (fun p : SpinC n => p⁻¹) ∧
      IsLocalDiffeomorph (Model n) (Model n) ∞ (matrixJoint hn e) ∧
      (∀ x, IsEvenlyCovered (matrixJoint hn e) x (Fin 2)) ∧
      StandardManifold n ∧
      ContMDiff (𝓡 1) (Model n) ∞ (circle n) ∧
      ContMDiff (Model n) (𝓡 1) ∞ (determinant n) ∧
      ContMDiff (Model n) 𝓘(ℝ, Euclidean (MatrixGroup.dim n)) ∞
        (fun c : SpinC n => (matrixJoint hn e c).1) ∧
      (∀ B : SpinGroupAtlas n (frameCover hn e) A,
        letI := spinCharts B
        ContMDiff (Model n) (Model n) ∞ (classOf n)) ∧
      ∀ (s : SpinGroup n) (z : Circle),
        ∃ (U : Set (MatrixGroup.SO n)) (V : Set Circle)
          (a : MatrixGroup.SO n → SpinGroup n) (b : Circle → Circle),
          IsOpen U ∧ frameCover hn e s ∈ U ∧ IsOpen V ∧ z ^ 2 ∈ V ∧
          a (frameCover hn e s) = s ∧ b (z ^ 2) = z ∧
          (∀ g ∈ U, frameCover hn e (a g) = g) ∧ (∀ w ∈ V, b w ^ 2 = w) ∧
          ContMDiffOn (Model n) (Model n) ∞
            (fun p : MatrixGroup.SO n × Circle => classOf n (a p.1, b p.2)) (U ×ˢ V)

/-- Inverse branches through each representative factor as a spin section
and a smooth square root, followed by the quotient map. -/
def ProductBranches : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n),
    IsFrameEquiv e → ∀ (s : SpinGroup n) (z : Circle),
    ∃ (U : Set (MatrixGroup.SO n)) (V : Set Circle)
      (a : MatrixGroup.SO n → SpinGroup n) (b : Circle → Circle),
      IsOpen U ∧ frameCover hn e s ∈ U ∧ IsOpen V ∧ z ^ 2 ∈ V ∧
      ContinuousOn a U ∧ ContMDiffOn (𝓡 1) (𝓡 1) ∞ b V ∧
      a (frameCover hn e s) = s ∧ b (z ^ 2) = z ∧
      (∀ g ∈ U, frameCover hn e (a g) = g) ∧ (∀ w ∈ V, b w ^ 2 = w) ∧
      (∀ p ∈ U ×ˢ V, matrixJoint hn e (classOf n (a p.1, b p.2)) = p)

end Geo0702.SpinCSpec
