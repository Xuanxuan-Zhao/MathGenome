import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMarkedDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202Specs.Topology
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.RelativeFundamentalClass P202Specs.RelativeFundamentalClass.Triple
open P202Specs.ChainLES
open scoped unitInterval
namespace JointTopology.Homotopy.HDiskClass.Spec
open HRel.Spec HMarkedDisk.Spec C1_2.Spec C1_1.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev R (n : ℕ) := relativeHomologyFunctor.{0,0,u} ℤ ℤ (n : ℤ)
abbrev H (n : ℕ) := P202Specs.SingularChains.homologyFunctor.{0,0,u} ℤ ℤ (n : ℤ)
abbrev K := ordinaryFunctor.{0,0,u} ℤ ℤ

def disk (n : ℕ) : Pair.{u} :=
  ⟨TopCat.of (ULift.{u} (Box n)), ULift.down ⁻¹' (J n ∪ T n)⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {x : A} {B : Set Y} {y : B} {n : ℕ}

def rep (a : relativeCube n A x) : disk n ⟶ boundaryPair X A :=
  ⟨TopCat.ofHom ⟨fun p => a.val p.down, a.val.continuous.comp continuous_uliftDown⟩, by
    intro p hp
    rcases hp with h | h
    · change a.val p.down ∈ A
      rw [a.property.1 _ h]
      exact x.property
    · exact a.property.2 h⟩

abbrev Volume (n : ℕ) := (R.{u} (n+1)).obj (disk n)
abbrev Family := ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (x : A),
  relativePi (n+1) A x → (R (n+2)).obj (boundaryPair X A)

def formula (z : ∀ n, Volume.{u} (n+1)) (h : Family.{u}) : Prop :=
  ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (x : A)
    (a : relativeCube (n+1) A x), h n X A x (cls a) = (R (n+2)).map (rep a) (z n)

def natural (h : Family.{u}) : Prop :=
  ∀ (n : ℕ) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (x : A) (y : B) (k : C(X,Y))
    (s : Set.MapsTo k A B) (e : k x = y) (a : relativePi (n+1) A x),
    h n Y B y (induced _ k s e a) =
      (R (n+2)).map (show boundaryPair X A ⟶ boundaryPair Y B from
        ⟨TopCat.ofHom k, s⟩) (h n X A x a)

def additive (h : Family.{u}) : Prop :=
  ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (x : A)
    (G : Group (relativePi (n+1) A x)), letI := G
    laws G → ∀ a b, h n X A x (a * b) = h n X A x a + h n X A x b

/-- The top face carries the boundary orientation. The inclusion into the
smaller pair is expressed by the cubical representative criterion. -/
def compatible (h : Family.{u}) : Prop :=
  ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] (A B : Set X) (s : A ⊆ B)
    (x : A), let b : B := ⟨x.val, s x.property⟩
    let c : (Subtype.val ⁻¹' A : Set B) := ⟨b, x.property⟩
    ∃ d : DegreewiseShortExact (tripleSequence K s),
      ∀ (a : relativeCube (n+2) B b),
        ∃ t : relativeCube (n+1) (Subtype.val ⁻¹' A : Set B) c,
          (∀ p, t.val p = (topFace a).val (snoc p)) ∧
          connecting d ((n+3 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ) (by simp; omega)
            (h (n+1) X B b (cls a)) = h n B _ c (cls t)

abbrev Absolute := ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X),
  HigherPi (n+2) X x → (H (n+2)).obj (TopCat.of X)

def specializes (h : Family.{u}) (f : Absolute.{u}) : Prop :=
  ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X),
    let p := boundaryPair X {x}
    let a : ({x} : Set X) := ⟨x,rfl⟩
    IsIso (homologyMap (projection K p) ((n+2 : ℕ) : ℤ)) ∧
    (∀ g k, f n X x (g * k) = f n X x g + f n X x k) ∧
    ∀ g : CubeMap (n+2) x, ∃ t : relativeCube (n+1) {x} a,
      (∀ p, t.val p = g.val (snoc p)) ∧
      homologyMap (projection K p) ((n+2 : ℕ) : ℤ) (f n X x (cubeClass g)) =
        h n X _ a (cls t)

def sphereFormula (f : Absolute.{u}) : Prop :=
  ∀ (n : ℕ) (p : Sphere (n+2)) (q : CubeMap (n+2) p),
    Topology.IsQuotientMap q.val → (∀ z, q.val z = p ↔ z ∈ CubeBoundary (n+2)) →
    (∀ s t, q.val s = q.val t → s = t ∨ q.val s = p) →
    ∃ e : (H.{u} (n+2)).obj (TopCat.of (ULift.{u} (Sphere (n+2)))) ≃ₗ[ℤ] ℤ,
      ∀ (X : Type u) [TopologicalSpace X] (x : X) (g : PointedMap _ X p x)
        (a : CubeMap (n+2) x), a.val = g.map.comp q.val →
        f n X x (cubeClass a) = (H (n+2)).map
          (TopCat.ofHom ⟨fun z : ULift.{u} _ => g.map z.down,
            g.map.continuous.comp continuous_uliftDown⟩) (e.symm 1)

def construction : Prop :=
  ∃ (z : ∀ n, Volume.{u} (n+1)) (h : Family.{u}) (f : Absolute.{u}),
    (∀ n, ∃ e : Volume.{u} (n+1) ≃ₗ[ℤ] ℤ, e (z n) = 1) ∧
    formula z h ∧ natural h ∧ additive h ∧ compatible h ∧ specializes h f ∧ sphereFormula f

def degree : Prop :=
  ∀ (n : ℕ) (p : Sphere (n+2)) (q : CubeMap (n+2) p),
    Topology.IsQuotientMap q.val → (∀ z, q.val z = p ↔ z ∈ CubeBoundary (n+2)) →
    (∀ s t, q.val s = q.val t → s = t ∨ q.val s = p) →
    ∃ (e : (H (n+2)).obj (TopCat.of (Sphere (n+2))) ≃ₗ[ℤ] ℤ)
      (d : HPi.Spec.additivePi (n+1) _ p →+ ℤ),
      d (Additive.ofMul (cubeClass q)) = 1 ∧
      ∀ (g : PointedMap _ _ p p) (a : CubeMap (n+2) p), a.val = g.map.comp q.val →
        d (Additive.ofMul (cubeClass a)) = e ((H (n+2)).map (TopCat.ofHom g.map) (e.symm 1))

end JointTopology.Homotopy.HDiskClass.Spec
