import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricCartier
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Veronese
import Mathlib.Algebra.MonoidAlgebra.Grading

noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Specs.GeoVolumeTwo.Veronese
open SchemeFoundations.DivisorSpecs
universe u
namespace GeoVolumeTwo.Polytope
open Toric
variable {N : Type u} [AddCommGroup N]

/-- Vertex presentation. Full dimension means only zero is constant on the vertices. -/
structure Poly (N : Type u) [AddCommGroup N] where
  lattice : IsLattice N
  vertices : Finset (Character N)
  inhabited : vertices.Nonempty
  exposed : ∀ v ∈ vertices, ∃ x : RealSpace N, ∀ w ∈ vertices, w ≠ v →
    extendCharacter N v x < extendCharacter N w x
  full : ∀ x : RealSpace N, (∀ v ∈ vertices, ∀ w ∈ vertices,
    extendCharacter N v x = extendCharacter N w x) → x = 0

variable (P : Poly N)
abbrev Vertex := ↥P.vertices

def normal (v : Vertex P) : Set (RealSpace N) :=
  {x | ∀ w : Vertex P, extendCharacter N v.val x ≤ extendCharacter N w.val x}

def fan : Set (Set (RealSpace N)) :=
  {σ | ∃ v : Vertex P, FaceOf σ (normal P v)}

/-- All supporting inequalities of the convex hull, homogenized. -/
def cone : AddSubmonoid (Character N × ℕ) where
  carrier := {p | ∀ (x : RealSpace N) (r : ℝ),
    (∀ v : Vertex P, r ≤ extendCharacter N v.val x) →
    p.2 * r ≤ extendCharacter N p.1 x}
  zero_mem' := by intro x r h; simp
  add_mem' := by
    intro a b ha hb x r h
    simpa [add_mul] using add_le_add (ha x r h) (hb x r h)

def liftVertex (v : Vertex P) : cone P :=
  ⟨(v.val, 1), by intro x r h; simpa using h v⟩

def degree : cone P →+ ℕ := (AddMonoidHom.snd _ _).comp (cone P).subtype

variable (k : Type u) [Field k]
abbrev RingP := AddMonoidAlgebra k (cone P)
abbrev gr (n : ℕ) : AddSubgroup (RingP P k) :=
  (AddMonoidAlgebra.gradeBy k (degree P) n).toAddSubgroup

instance grading : GradedRing (gr P k) where
  one_mem := SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy k (degree P))
  mul_mem := SetLike.mul_mem_graded
    (A := AddMonoidAlgebra.gradeBy k (degree P))
  toDecomposition := (show DirectSum.IsInternal (gr P k) from
    AddMonoidAlgebra.gradeBy.isInternal (R := k) (degree P)).chooseDecomposition

def z (v : Vertex P) : RingP P k := AddMonoidAlgebra.single (liftVertex P v) 1
theorem hz (v : Vertex P) : z P k v ∈ gr P k 1 :=
  AddMonoidAlgebra.single_mem_gradeBy (degree P) (liftVertex P v) 1

def fanTheorem : Prop :=
  ∀ {N : Type u} [AddCommGroup N] (P : Poly N),
    IsFan (fan P) ∧ support (fan P) = Set.univ

def tangent : Prop :=
  ∀ {N : Type u} [AddCommGroup N] (P : Poly N) (v : Vertex P) (m : Character N),
    m ∈ chartMonoid (normal P v) ↔ ∃ n : ℕ, (m + n • v.val, n) ∈ cone P

def overlaps : Prop :=
  ∀ {N : Type u} [AddCommGroup N] (P : Poly N) (k : Type u) [Field k]
    (v w : Vertex P), ∃ e : chartMonoid (normal P v), e.val = w.val - v.val ∧
    let i : normal P v ∩ normal P w ⊆ normal P v := Set.inter_subset_left
    IsOpenImmersion (faceMap k i) ∧ Set.range (faceMap k i) =
      (PrimeSpectrum.basicOpen (AddMonoidAlgebra.single e (1:k)) :
        Set (PrimeSpectrum (chartRing k (normal P v))))

def cover : Prop :=
  ∀ {N : Type u} [AddCommGroup N] (P : Poly N) (k : Type u) [Field k],
    (⨆ v : Vertex P, Proj.basicOpen (gr P k) (z P k v)) = ⊤

abbrev localRing (v : Vertex P) := Away (gr P k) (z P k v)

def CompatibleChart (v : Vertex P)
    (e : localRing P k v ≃+* chartRing k (normal P v)) : Prop :=
  ∀ (a : cone P) (c : k), ∃ m : chartMonoid (normal P v),
    m.val = a.val.1 - degree P a • v.val ∧
    e (Away.mk (gr P k) (hz P k v) (degree P a) (AddMonoidAlgebra.single a c)
       (by rw [smul_eq_mul, mul_one]; exact AddMonoidAlgebra.single_mem_gradeBy (degree P) a c)) =
      AddMonoidAlgebra.single m c

def charts : Prop :=
  ∀ {N : Type u} [AddCommGroup N] (P : Poly N) (k : Type u) [Field k]
    (v : Vertex P), ∃ e, CompatibleChart P k v e

attribute [local instance] Model.integral Model.locNoeth Atlas.immersion

def Identifies (A : Toric.Model k (fan P)) (i : A.X.left ≅ Proj (gr P k)) : Prop :=
  (∃ b : k ≃+* ↥(gr P k 0), (∀ c, (b c).val = algebraMap k (RingP P k) c) ∧
    i.hom ≫ Proj.toSpecZero (gr P k) ≫ Spec.map (CommRingCat.ofHom b.toRingHom) = A.X.hom) ∧
  ∀ v : Vertex P, ∃ (h : normal P v ∈ fan P)
    (e : localRing P k v ≃+* chartRing k (normal P v)),
    CompatibleChart P k v e ∧ A.j _ h ≫ i.hom =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Proj.awayι (gr P k) (z P k v) (hz P k v) Nat.one_pos

def comparison : Prop :=
  ∀ {N : Type u} [AddCommGroup N] (P : Poly N) (k : Type u) [Field k],
    ∃ (A : Toric.Model k (fan P)) (i : A.X.left ≅ Proj (gr P k)), Identifies P k A i

def polarization : Prop :=
  ∀ {N : Type u} [AddCommGroup N] (P : Poly N) (k : Type u) [Field k],
  ∀ (A : Toric.Model k (fan P)) (i : A.X.left ≅ Proj (gr P k)), Identifies P k A i →
    ∃ L : LineBundle (Proj (gr P k)), Twist (gr P k) 1 L ∧
    ClassicallyProjective (Proj.toSpecZero (gr P k)) ∧
    (∃ d : ℕ, 0 < d ∧ Standard (gr P k) d ∧
      ∃ M : LineBundle (Proj (gr P k)), Twist (gr P k) d M ∧
        Nonempty (SchemeFoundations.LineBundleSpecs.tensorPower L.val d ≅ M.val) ∧
        IsVeryAmple (Proj.toSpecZero (gr P k)) M) ∧
    ∃ C : CartierDiv A.X.left,
      Nonempty ((modulePullback i.hom).obj L.val ≅ associatedModule C) ∧
      (∀ v : Vertex P, ∃ (h : normal P v ∈ fan P) (f : A.X.left.functionFieldˣ),
        f.val = laurentGerm A (chi k (-v.val)) ∧ HasEquation C ((A.j _ h) ''ᵁ ⊤) f) ∧
      ∀ p, RayCenters A p → RayOrders A p → ∀ D, BoundaryMap A p D →
      ∀ w, ComputesWeil (X := A.X.left) w →
      ∃ a, w C = D a ∧ ∀ r : FanRay (fan P),
        IsLeast (Set.range fun v : Vertex P => v.val r.val) (-a r)
end GeoVolumeTwo.Polytope
