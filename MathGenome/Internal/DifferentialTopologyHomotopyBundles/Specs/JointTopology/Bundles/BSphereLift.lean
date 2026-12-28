import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_5

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory
open Top03Specs.LocalSingular (vertex postcompose)
namespace JointTopology.SphereLiftSpec
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems SphereGysinSpec
universe u v w
variable {X : Type w} [TopologicalSpace X] {R : Type u} [CommRing R]
  (V : VBundle ℝ X) (g : V.Metric) (O : Orientation V) (M : System.{u,v} R X)
  (A : Maps V g O M)

def Parallel (c : contraction V O M) : Prop :=
  ∀ {x y : FundamentalGroupoid X} (p : x ⟶ y)
    (z : (tensor (X := TopCat.of X) (T V O M) (line V O R)).obj x),
    M.map p (c x.as z) = c y.as ((tensor (X := TopCat.of X) (T V O M) (line V O R)).map p z)

def Data : Prop :=
  ∃ h : 0 < V.rank, Exact V g O M A ∧
  (∀ k, Induced (piS V g) (K := M) (𝟙 _) k (A.res k)) ∧
  ∃ (c : contraction V O M) (e : Lift V)
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles R (punctured V) (twist V R O.system) V.rank),
    Canonical V O M c ∧ Parallel V O M c ∧ EulerMap V g O M A h c ∧
    (∀ x, LiftCompatible V x (e x)) ∧ normalized V O e (Submodule.Quotient.mk a) ∧
    ThomIsoSpec.reduces V O R a b ∧ Connecting V g O M A c b

def Graph : Prop :=
  ∀ (c : contraction V O M) (e : Lift V)
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles R (punctured V) (twist V R O.system) V.rank),
    Canonical V O M c → Parallel V O M c →
    (∀ x, LiftCompatible V x (e x)) → normalized V O e (Submodule.Quotient.mk a) →
    ThomIsoSpec.reduces V O R a b →
    ∀ k q (h : q+V.rank = k+1) (x : Z (S V g M) k) (y : Z (T V O M) q),
    A.push k q h (cl x) = cl y ↔
    ∃ z : Cochain (D V g M) k,
      (∀ s, z (postcompose (incl V g) s) = x.val.val s) ∧
      cast (congrArg (Cochain (D V g M)) h.symm) (coboundary (D V g M) k z) =
        (-1 : ℤ)^q • (fun s => c (V.proj (vertex (postcompose (diskIn V g).map s) 0))
          (ThomIsoSpec.right V O R (T V O M) q y.val.val b.val.val
            (postcompose (diskIn V g).map s)) : Cochain (D V g M) (q+V.rank))

def graphType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] {R : Type u} [CommRing R]
    (V : VBundle ℝ X) (g : V.Metric) (O : Orientation V) (M : System.{u,v} R X)
    (A : Maps V g O M), Data V g O M A → Graph V g O M A
end JointTopology.SphereLiftSpec
