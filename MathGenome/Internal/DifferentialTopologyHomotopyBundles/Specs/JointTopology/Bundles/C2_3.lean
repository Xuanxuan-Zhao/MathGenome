import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BThomClass

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open CategoryTheory P202Specs.AlexanderWhitney
open Top03Specs.LocalSingular (postcompose vertex)
open scoped TensorProduct
namespace JointTopology.ThomIsoSpec
open ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec BOrientationSpec
universe u v w

def integralType : Prop := uniqueType.{w} ∧ naturalType.{w} ∧ zeroType.{w}

variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X)
  (O : Orientation V) (R : Type u) [CommRing R]

/-- A simplex coefficient is extended along ℤ → R using the same integral
orientation element. Both integral and R lines use extension of scalars. -/
def reduces (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles R (punctured V) (twist V R O.system) V.rank) : Prop :=
  ∀ s : P202Specs.SingularChains.Simplex (punctured V).space V.rank, ∃ z : H V (V.proj (vertex s 0)),
    a.val.val s = image V O ℤ (V.proj (vertex s 0)) z ∧
    b.val.val s = image V O R (V.proj (vertex s 0)) z

abbrev base {X : Type w} [TopologicalSpace X] := ThomProductSpec.base (TopCat.of X)
variable (M : System.{u,v} R X)
abbrev target := pullback (projection V) (tensor (X := TopCat.of X) M (line V O R))

/-- First-vertex Alexander–Whitney formula, allowing different universe
levels for the two coefficient systems. -/
def right (q : ℕ) (a : Cochain (X := TopCat.of X) M q)
    (b : Cochain (twist V R O.system) V.rank) :
    Cochain (target V O R M) (q+V.rank) := fun s =>
  CupCapSpec.readFace (CupCapSpec.restrictAlong (projection V) (A := M) a)
    (intervalInclusion 0 q _ (by omega)) s ⊗ₜ[R]
  CupCapSpec.readFace b (intervalInclusion q V.rank _ le_rfl) s

def productType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V),
    0 < V.rank → ∀ (e : Lift V), (∀ x, LiftCompatible V x (e x)) →
    ∀ a : cycles ℤ (punctured V) (coeff V O) V.rank,
      normalized V O e (Submodule.Quotient.mk a) →
      ∀ (R : Type u) [CommRing R],
      ∃ b : cycles R (punctured V) (twist V R O.system) V.rank,
        reduces V O R a b ∧
        ∀ (M : System.{u,v} R X) (q : ℕ),
        ∃ E : localH R (base (X := X)) M q ≃ₗ[R]
            localH R (punctured V) (target V O R M) (q+V.rank),
          ∀ c : cycles R (base (X := X)) M q,
          ∃ d : cycles R (punctured V) (target V O R M) (q+V.rank),
            d.val.val = right V O R M q c.val.val b.val.val ∧
            E (Submodule.Quotient.mk c) = Submodule.Quotient.mk d

def restrictionType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (g : V.Metric)
    (R : Type u) [CommRing R] (M : System.{u,v} R X) (n : ℕ),
    let L := pullback (projection V) M
    let K := pullback (diskIn V g).map L
    ∃ E : localH R (punctured V) L n ≃ₗ[R] localH R (diskPair V g) K n,
      ∀ c : cycles R (punctured V) L n,
      ∃ d : cycles R (diskPair V g) K n,
        d.val.val = CupCapSpec.restrictAlong (diskIn V g).map (A := L) c.val.val ∧
        E (Submodule.Quotient.mk c) = Submodule.Quotient.mk d

def diskType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (g : V.Metric), 0 < V.rank → ∀ (e : Lift V), (∀ x, LiftCompatible V x (e x)) →
    ∀ (a : cycles ℤ (punctured V) (coeff V O) V.rank)
      (b : cycles ℤ (diskPair V g) (pullback (diskIn V g).map (coeff V O)) V.rank),
      b.val.val = CupCapSpec.restrictAlong (diskIn V g).map (A := coeff V O) a.val.val →
      (normalized V O e (Submodule.Quotient.mk a) ↔
        twistedDisk V g ℤ O.system (fun x => (e x).symm.trans (O.fiber x))
          (Submodule.Quotient.mk b))

/-- Right multiplication by the constant degree-zero unit in the
canonical trivialization is pullback. -/
def zeroProductType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X), V.rank = 0 →
    ∀ (R : Type u) [CommRing R] (M : System.{u,v} R X) (q : ℕ),
    let L := pullback (projection V) M
    ∃ E : localH R (base (X := X)) M q ≃ₗ[R] localH R (punctured V) L q,
      ∀ c : cycles R (base (X := X)) M q,
      ∃ d : cycles R (punctured V) L q,
        d.val.val = CupCapSpec.restrictAlong (projection V) (A := M) c.val.val ∧
        E (Submodule.Quotient.mk c) = Submodule.Quotient.mk d
end JointTopology.ThomIsoSpec
