import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiskDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_4
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CompactOrientation
import Mathlib.Analysis.Calculus.FDeriv.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.CohomologyPairs
namespace JointTopology.Indices
open DiskDegree DiskSpec LinearSignSpec

abbrev D (n : ℕ) := ↥(Metric.closedBall (0 : E n) 1)
def center (n : ℕ) : D n := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

variable {X : Type} [TopologicalSpace X] (V : VBundle ℝ X) (s : ∀ x, V.E x)
def zeros : Set X := {x | s x = 0}
def zeroMap : supportedPair X Set.univ ⟶ ThomSpec.punctured V where
  map := (EulerSpec.sectionMap V).map
  mapsTo := fun _ h => (h (Set.mem_univ _)).elim

abbrev Class := relativeCohomology ℤ ℤ (ThomSpec.punctured V) V.rank
def eulerNumber (U : Class V) (g : SupportedGroup ℤ X Set.univ V.rank) : ℤ :=
  Chains.relativePairing_value ℤ ℤ _ _ U ((H V.rank).map (zeroMap V) g)

/-- A parametrized isolating disk and a continuous frame over it. -/
structure LocalDisk (z : zeros V s) where
  i : diskPair V.rank ⟶ supportedPair X (zeros V s)
  atCenter : i.map (center V.rank) = z.val
  isolated : ∀ y : D V.rank, i.map y ∈ zeros V s → y = center V.rank
  frame : ∀ y : D V.rank, E V.rank ≃L[ℝ] V.E (i.map y)
  cont : Continuous (fun p : D V.rank × E V.rank =>
    (⟨i.map p.1, frame p.1 p.2⟩ : V.Total))
  f : SectionMap V.rank
  coords : ∀ y : D V.rank, frame y (f.map y) = s (i.map y)

variable {V s} {z : zeros V s}
def inclusion (L : LocalDisk V s z) : punctured V.rank ⟶ ThomSpec.punctured V where
  map := TopCat.ofHom ⟨fun v => ⟨_, L.frame (center _) v⟩,
    L.cont.comp (continuous_const.prodMk continuous_id)⟩
  mapsTo := fun _ h e => h ((L.frame (center _)).injective (e.trans (map_zero _).symm))

def fiberClass (U : Class V) (L : LocalDisk V s z) :=
  (relativeCohomologyFunctor ℤ ℤ V.rank).map (inclusion L).op U

/-- Orientation of the disk by the manifold and of the fiber by the integral
Thom class. Only its normalizations at the zeros are needed. -/
structure OrientedDisk (o : LocalChoice ℤ V.rank X) (U : Class V) (z : zeros V s)
    extends LocalDisk V s z where
  a : (H V.rank).obj (diskPair V.rank)
  b : (H V.rank).obj (diskPair V.rank)
  ha : Gen a
  hb : Gen b
  source : (H V.rank).map (i ≫ pointMap z.property) a = o z.val
  target : Chains.relativePairing_value ℤ ℤ _ _ (fiberClass U toLocalDisk)
    ((H V.rank).map (intoLocal V.rank) b) = 1

def sumType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (V : VBundle ℝ X)
    (A : Manifold V.rank X) (o : Orientation ℤ A), IsCompact (Set.univ : Set X) →
    ∀ (s : ∀ x, V.E x), Continuous (fun x => (⟨x,s x⟩ : V.Total)) →
    ∀ [Fintype (zeros V s)] (U : Class V)
      (L : ∀ z : zeros V s, OrientedDisk o.val U z),
    ∃! μ : P202Specs.SingularChains.homology ℤ ℤ (TopCat.of X) V.rank,
      HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ X V.rank μ) ∧
      eulerNumber V U (absoluteToSupported ℤ X V.rank μ) =
        ∑ z, value (L z).f (fiberClass U (L z).toLocalDisk) (L z).a

def degreeType : Prop :=
  ∀ n : ℕ, ∃ δ, Outward n δ ∧
    ∀ (f : SectionMap n) (a b : (H n).obj (diskPair n))
      (U : relativeCohomology ℤ ℤ (punctured n) n),
      Gen a → Gen b →
      Chains.relativePairing_value ℤ ℤ _ _ U ((H n).map (intoLocal n) b) = 1 →
      (∀ k : ℤ, value f U a = k ↔ (B n).map (normalized f) (δ.hom a) = k • δ.hom b) ∧
      (n = 0 → (value f U a = 1 ∧ a = b) ∨ (value f U a = -1 ∧ a = -b))

def transverseType : Prop :=
  ∀ (n : ℕ) (f : SectionMap n) (a b : (H n).obj (diskPair n))
    (U : relativeCohomology ℤ ℤ (punctured n) n),
    Gen a → Gen b →
    Chains.relativePairing_value ℤ ℤ _ _ U ((H n).map (intoLocal n) b) = 1 →
    ∀ (g : E n → E n), (∀ y : D n, g y.val = f.map y) → g 0 = 0 →
    (∀ y : D n, y.val ≠ 0 → g y.val ≠ 0) →
    ∀ (T : E n ≃L[ℝ] E n), HasFDerivAt g T.toContinuousLinearMap 0 →
    (∃ r : ℝ, 0 < r ∧ ∀ x : E n, x ≠ 0 → ‖x‖ ≤ r → ‖g x - T x‖ < ‖T x‖) ∧
    ∀ σ τ : ℤˣ,
      Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E n)) σ ((H n).map (intoLocal n) a) →
      Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E n)) τ ((H n).map (intoLocal n) b) →
      value f U a = σ.val * τ.val * sign T

open BundleOrientationSpec (constLine LiftCompatible)
open Top03Specs.LocalSingular (vertex)
attribute [-instance] AddCommGroup.toIntModule

/-- The comparison uses the same values on every singular simplex. -/
def Realizes {n : ℕ} (c : EulerSpec.ordinary ℤ X n)
    (C : relativeCohomology ℤ ℤ (supportedPair X Set.univ) n) : Prop :=
  let P := supportedPair X Set.univ
  let K := relativeCochains ℤ ℤ P
  ∃ (a : ThomSpec.cycles ℤ (EulerSpec.base X) (constLine ℤ X) n)
    (b : (K.sc (n : ℤ)).g.hom.ker),
    Submodule.Quotient.mk a = c ∧
    (cohomologyQuotientEquiv ℤ K n).symm (Submodule.Quotient.mk b) = C ∧
    ∀ s, quotientCochainsEquiv ℤ ℤ P n b.val
      (Submodule.Quotient.mk (Finsupp.single s 1)) = a.val.val s

def Formula (V : VBundle ℝ X) (U : Class V) (c : EulerSpec.ordinary ℤ X V.rank) : Prop :=
  ∃ C, Realizes c C ∧
    (∀ g : SupportedGroup ℤ X Set.univ V.rank,
      Chains.relativePairing_value ℤ ℤ _ _ C g = eulerNumber V U g) ∧
    ∀ (A : Manifold V.rank X) (o : Orientation ℤ A), IsCompact (Set.univ : Set X) →
    ∀ (s : ∀ x, V.E x), Continuous (fun x => (⟨x,s x⟩ : V.Total)) →
    ∀ [Fintype (zeros V s)],
    (∀ (z : zeros V s) (W : Set X), IsOpen W → z.val ∈ W →
      ∃ L : OrientedDisk o.val U z, Function.Injective L.i.map ∧
        ∀ y : D V.rank, L.i.map y ∈ W) ∧
    ∀ L : ∀ z : zeros V s, OrientedDisk o.val U z,
    ∃! μ : P202Specs.SingularChains.homology ℤ ℤ (TopCat.of X) V.rank,
      HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ X V.rank μ) ∧
      Chains.relativePairing_value ℤ ℤ _ _ C (absoluteToSupported ℤ X V.rank μ) =
        ∑ z, value (L z).f (fiberClass U (L z).toLocalDisk) (L z).a

def positiveType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (V : VBundle ℝ X)
    (O : BOrientationSpec.Orientation V) (h : 0 < V.rank) (t : constLine ℤ X ≅ O.system),
    ∃ (e : ThomClassSpec.Lift V) (U : Class V), (∀ x, LiftCompatible V x (e x)) ∧
      ThomSpec.oriented V ℤ (fun x => e x ((O.fiber x).symm (t.hom.app ⟨x⟩ (1 : ℤ)))) U ∧
      Formula V U (EulerSpec.orientedEuler V O ℤ h t)

def zeroType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (V : VBundle ℝ X)
    (h : V.rank = 0) (t : constLine ℤ X ≅ constLine ℤ X),
    ∃ (U : Class V) (b : ((relativeCochains ℤ ℤ (ThomSpec.punctured V)).sc (V.rank : ℤ)).g.hom.ker),
      (cohomologyQuotientEquiv ℤ _ _).symm (Submodule.Quotient.mk b) = U ∧
      (∀ s, quotientCochainsEquiv ℤ ℤ (ThomSpec.punctured V) V.rank b.val
        (Submodule.Quotient.mk (Finsupp.single s 1)) =
          t.hom.app ⟨(vertex s 0).1⟩ (1 : ℤ)) ∧
      Formula V U (h.symm ▸ EulerSpec.signedEuler V ℤ h t)

end JointTopology.Indices
