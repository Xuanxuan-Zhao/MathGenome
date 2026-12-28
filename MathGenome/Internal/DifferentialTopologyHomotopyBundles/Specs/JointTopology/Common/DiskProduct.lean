import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.EZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.AlexanderWhitney P202Specs.ShuffleModel P202Specs.SpheresDisks
open P202Specs.LocalOrientation
namespace JointTopology.DiskSpec
universe u v

abbrev Cube (n : ℕ) := Fin n → unitInterval
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def cube (n : ℕ) : Pair :=
  ⟨TopCat.of (Cube n), {x | ∃ i, x i = 0 ∨ x i = 1}⟩
def punctured (n : ℕ) := localPair (E n) 0
def prodPair (P Q : Pair.{0}) : Pair.{0} :=
  (EZSpec.sides P.space Q.space P.subspace Q.subspace).unionPair

def joinCube (p q : ℕ) : (prodPair (cube p) (cube q)) ⟶ cube (p+q) where
  map := TopCat.ofHom ⟨fun z : Cube p × Cube q => Fin.append z.1 z.2, by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · simp only [Fin.append_right]
      fun_prop⟩
  mapsTo := by
    intro z hz
    change ∃ i, Fin.append z.1 z.2 i = 0 ∨ Fin.append z.1 z.2 i = 1
    rcases hz with ⟨i,h⟩ | ⟨i,h⟩
    · exact ⟨Fin.castAdd q i, by simpa only [Fin.append_left] using h⟩
    · exact ⟨Fin.natAdd p i, by simpa only [Fin.append_right] using h⟩

def intoLocal (n : ℕ) : diskPair n ⟶ punctured n where
  map := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo := by
    intro x h e
    change ‖x.val‖ = 1 at h
    change x.val = 0 at e
    simp [e] at h

def Radial (n : ℕ) (f : cube n ⟶ diskPair n) : Prop :=
  IsIso f ∧ ∀ x : Cube n, ∃ t : ℝ, 0 < t ∧
    ∀ i, (f.map x).val i = t * (2 * (x i : ℝ) - 1)

def edge : Simplex (cube 1).space 1 :=
  (simplexEquiv _ 1).symm ⟨fun z _ => Convexity.StdSimplex.homeomorphI z,
    continuous_pi fun _ => Convexity.StdSimplex.homeomorphI.continuous⟩
def vertex {X : TopCat.{0}} (x : X) : Simplex X 0 :=
  (simplexEquiv X 0).symm (ContinuousMap.const _ x)

variable (R : Type u) [CommRing R]
def cross {X Y : TopCat.{0}} {p q : ℕ} (a : Chains R X p) (b : Chains R Y q) :
    Chains R (productSpace X Y) (p+q) :=
  shuffleComponent R X Y p q (a ⊗ₜ[R] b)

def push {P Q : Pair.{0}} (f : P ⟶ Q) {n : ℕ} (c : Chains R P.space n) :
    Chains R Q.space n := (chainMap R R f.map).f n c

def boxChain : ∀ n, Chains R (cube n).space n
  | 0 => Finsupp.single (vertex (X := (cube 0).space) (fun _ => 0)) 1
  | n+1 => push R (joinCube n 1) (cross R (boxChain n) (Finsupp.single edge 1))

def rel (P : Pair.{0}) {n : ℕ} (c : Chains R P.space n) : (ordinary R R P).X (n : ℤ) :=
  (projection (ordinaryFunctor R R) P).f _ ((ordinaryNonnegativeIso R R P.space n).inv c)

def Represents (P : Pair.{0}) {n : ℕ} (c : Chains R P.space n)
    (x : relativeHomology R R P (n : ℤ)) : Prop :=
  ∃ h : (ordinary R R P).d (n : ℤ) ((n : ℤ)-1) (rel R P c) = 0,
    classOf R _ _ (rel R P c) h = x

def Fundamental (P : Pair.{0}) {n : ℕ} (c : Chains R P.space n) : Prop :=
  ∃ x : relativeHomology R R P (n : ℤ), Represents R P c x ∧ IsGenerator R x

def joinLocal (p q : ℕ) : prodPair (punctured p) (punctured q) ⟶ punctured (p+q) where
  map := TopCat.ofHom ⟨fun z : E p × E q =>
    WithLp.toLp 2 (Fin.append (⇑z.1) (⇑z.2)), by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (p+q) => ℝ)).comp (f := fun z : E p × E q => Fin.append (⇑z.1) (⇑z.2)) ?_
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · simp only [Fin.append_right]
      fun_prop⟩
  mapsTo := by
    intro z hz he
    change E p × E q at z
    change WithLp.toLp 2 (Fin.append (⇑z.1) (⇑z.2)) = (0 : E (p+q)) at he
    rcases hz with h | h
    · apply h
      ext i
      simpa using congrArg (fun x : E (p+q) => x (Fin.castAdd q i)) he
    · apply h
      ext i
      simpa using congrArg (fun x : E (p+q) => x (Fin.natAdd p i)) he

def prodMap {P Q P' Q' : Pair.{0}} (f : P ⟶ P') (g : Q ⟶ Q') :
    prodPair P Q ⟶ prodPair P' Q' :=
  ⟨productMap f.map g.map, fun _ h => h.imp (fun h => f.mapsTo h) (fun h => g.mapsTo h)⟩

def Same (P : Pair.{0}) {n : ℕ} (a b : Chains R P.space n) :=
  ∃ x, Represents R P a x ∧ Represents R P b x

/-- Any representatives of the indicated scalar multiples give the same product,
including both choices of integral orientation. -/
def Ordered (P Q : Pair.{0}) {p q : ℕ} (a : Chains R P.space p)
    (b : Chains R Q.space q) : Prop :=
  Fundamental R (prodPair P Q) (cross R a b) ∧
  ∀ (r s : R) (c : Chains R P.space p) (d : Chains R Q.space q),
    Same R P c (r • a) → Same R Q d (s • b) →
    Same R (prodPair P Q) (cross R c d) ((r*s) • cross R a b)

def endpoint (t : unitInterval) : Chains R (cube 1).space 0 :=
  Finsupp.single (vertex (X := (cube 1).space) (fun _ => t)) 1

def side (n : ℕ) : Pair :=
  ⟨productSpace (cube n).space (cube 1).space, {z | z.1 ∈ (cube n).subspace}⟩

def interval_type : Prop := ∀ (R : Type u) [CommRing R],
  boundary R R (cube 1).space 0 (Finsupp.single edge 1) = endpoint R 1 - endpoint R 0

/-- Lift-and-boundary formula modulo the vertical sides. -/
def suspension_type : Prop := ∀ (R : Type u) [CommRing R] (n : ℕ),
  rel R (side n) (boundary R R (side n).space n
    (cross R (boxChain R n) (Finsupp.single edge 1))) =
  (-1 : ℤ)^n • rel R (side n) (cross R (boxChain R n) (endpoint R 1 - endpoint R 0))

def radial_type : Prop := ∀ n, ∃ f, Radial n f

def comparison_type : Prop := ∀ (R : Type u) [CommRing R] (n : ℕ),
  QuasiIso (relativeMap (ordinaryFunctor R R) (intoLocal n)) ∧
  Fundamental R (cube n) (boxChain R n) ∧
  ∀ f, Radial n f →
    Fundamental R (diskPair n) (push R f (boxChain R n)) ∧
    Fundamental R (punctured n) (push R (f ≫ intoLocal n) (boxChain R n))

def ordered_type : Prop := ∀ (R : Type u) [CommRing R] (p q : ℕ),
  let a := boxChain R p
  let b := boxChain R q
  Ordered R (cube p) (cube q) a b ∧
  Same R (cube (p+q)) (push R (joinCube p q) (cross R a b)) (boxChain R (p+q)) ∧
  ∀ f g h, Radial p f → Radial q g → Radial (p+q) h →
    Ordered R (diskPair p) (diskPair q) (push R f a) (push R g b) ∧
    Ordered R (punctured p) (punctured q)
      (push R (f ≫ intoLocal p) a) (push R (g ≫ intoLocal q) b) ∧
    Same R (punctured (p+q))
      (push R (prodMap (intoLocal p) (intoLocal q) ≫ joinLocal p q)
        (cross R (push R f a) (push R g b)))
      (push R (h ≫ intoLocal (p+q)) (boxChain R (p+q)))

def change {S : Type v} [CommRing S] (φ : R →+* S) {X : TopCat.{0}} {n : ℕ}
    (a : Chains R X n) : Chains S X n := Finsupp.mapRange φ φ.map_zero a

def coefficients_type : Prop := ∀ (R : Type u) [CommRing R] (S : Type v) [CommRing S]
    (φ : R →+* S),
  (∀ n, change R φ (boxChain R n) = boxChain S n) ∧
  (∀ (P Q : Pair.{0}) (f : P ⟶ Q) (n : ℕ) (c : Chains R P.space n),
    change R φ (push R f c) = push S f (change R φ c)) ∧
  ∀ (X Y : TopCat.{0}) (p q : ℕ) (a : Chains R X p) (b : Chains R Y q),
    change R φ (cross R a b) = cross S (change R φ a) (change R φ b)

end JointTopology.DiskSpec
