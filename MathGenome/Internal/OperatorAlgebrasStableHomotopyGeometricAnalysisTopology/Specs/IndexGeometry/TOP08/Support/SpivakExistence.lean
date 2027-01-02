import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickFibre
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RegularNeighborhood
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
open scoped unitInterval
open ContinuousMap P202.Cellular JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP08.SpivakSpec
open RegularNeighborhood ThickCap ThickFibre DualCells

def Dominated (F : Type) [TopologicalSpace F] : Prop :=
  ∃ (Y : TopCat.{0}) (_ : CWStructure Y) (s : C(F,Y)) (r : C(Y,F)),
    (r.comp s).Homotopic (.id _)

structure Neighborhood {m : ℕ} (A : Set (E m)) where
  domain : Set (E m)
  op : IsOpen domain
  inc : A ⊆ domain
  proj : C(domain,A)
  fixes : ∀ a : A, proj ⟨a.val,inc a.property⟩ = a

def embed {m d : ℕ} {A : Set (E m)} {B : Set (E d)} (g : C(A,B)) (b : B)
    (z : Fibre g b) : E m × C(I,E d) :=
  (z.val.val.1.val, (⟨Subtype.val,continuous_subtype_val⟩ : C(B,E d)).comp z.val.val.2)

def pathNeighborhood : Prop :=
  ∀ {m d : ℕ} {A : Set (E m)} {B : Set (E d)}, Neighborhood A → Neighborhood B →
    ∀ (g : C(A,B)) (b : B), ∃ V : Set (E m × C(I,E d)), IsOpen V ∧
      Continuous (embed g b) ∧ ∃ (h : ∀ z, embed g b z ∈ V) (r : C(V,Fibre g b)),
        ∀ z, r ⟨embed g b z,h z⟩ = z

variable {m n k : ℕ}
abbrev boundarySet (M : Model m) (c : ℝ) : Set (cut M c) :=
  {x | x.val ∈ level M c}

variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
def imageChain (f : C(N,X)) (z : ZChain N m) : ZChain X m :=
  z.sum fun s a => Finsupp.single (mapped f s) a

abbrev inclusion (A : Set N) : C(A,N) := ⟨Subtype.val,continuous_subtype_val⟩
abbrev projection (r : C(N,X)) (A : Set N) := finish (ThickFibre.restrict r A)
abbrev coneOf (r : C(N,X)) (A : Set N) :=
  ThomFamily.space (A := TopCat.of (Paths (ThickFibre.restrict r A)))
    (X := TopCat.of X) (projection r A)
abbrev sourceSphere (m : ℕ) := based (OnePoint (E m)) OnePoint.infty

/-- The two comparisons out of the mapping cone of the boundary inclusion
identify the path-fibration Thom space with the actual quotient. -/
def Exterior (M : Model m) (c : ℝ) (r : C(cut M c,X)) (z : ZChain (cut M c) m) : Prop :=
  let A := boundarySet M c
  let i := inclusion A
  let p := projection r A
  ∃ (Q : BasedSpace.{0}) (q : C(cut M c,Q)), Topology.IsQuotientMap q ∧
    (∀ x, q x = Q.point ↔ x ∈ A) ∧ Set.InjOn q Aᶜ ∧
    ∃ (s : ThomFamily.Square (A := TopCat.of A) (X := TopCat.of (cut M c))
          (B := TopCat.of (Paths (ThickFibre.restrict r A))) (Y := TopCat.of X) i p)
      (e : BasedMap (ThomFamily.space (A := TopCat.of A) (X := TopCat.of (cut M c)) i) Q)
      (u : BasedMap Q (ThomFamily.space (A := TopCat.of A) (X := TopCat.of (cut M c)) i)),
      s.base = r ∧ (∀ a, (s.total a).val = (a,ContinuousMap.const I (r a.val))) ∧
      ThomFamily.Equivalence s.map ∧
      (∀ x, e.hom (coneInclusion (ThomFamily.plusMap (A := TopCat.of A) (B := TopCat.of (cut M c)) i) (.inl x)) = q x) ∧
      (∀ t a, e.hom (coneCylinder (ThomFamily.plusMap (A := TopCat.of A) (B := TopCat.of (cut M c)) i) (t,a)) = Q.point) ∧
      (u.hom.comp e.hom).HomotopicRel (.id _) {(ThomFamily.space (A := TopCat.of A) (X := TopCat.of (cut M c)) i).point} ∧
      (e.hom.comp u.hom).HomotopicRel (.id _) {Q.point} ∧
      ∃ (a : BasedMap (sourceSphere m) Q) (w : ZChain (OnePoint (E m)) m),
        (∀ x : cut M c, a.hom (x.val : OnePoint (E m)) = q x) ∧
        (∀ x : E m, x ∉ cut M c → a.hom (x : OnePoint (E m)) = Q.point) ∧
        fundamental ∅ w ∧ relZero {Q.point} (imageChain a.hom w - imageChain q z) ∧
        ∃ collapse : BasedMap (sourceSphere m) (coneOf r A), collapse = s.map.comp (u.comp a)

def Fibres (r : C(N,X)) (A : Set N) (U : Co (integers N) k) : Prop :=
  ThomFamily.Fibration (A := TopCat.of (Paths (ThickFibre.restrict r A)))
    (X := TopCat.of X) (projection r A) ∧
  ∀ b : X, SimplyConnectedSpace (BoundaryFibre r A b) ∧ Dominated (BoundaryFibre r A b) ∧
    Nonempty (HomotopyEquiv (BoundaryFibre r A b) ↥(Sphere k)) ∧
    ∃ j : C(ThickFibre.Disk r A b,Fibre r b), Extends r A b j ∧
      Presents (relCycle (ThickFibre.rim (BoundaryFibre r A b)))
        (relZero (ThickFibre.rim (BoundaryFibre r A b))) (fibreValue r A b U j)

/-- Orientation by a single relative cocycle evaluating isomorphically on
each fibre pair. The Thom isomorphism is front cap on the thickening. -/
def existence : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (n : ℕ) (x : PDSpec.cycles (X := TopCat.of X) ∅ n),
    PDSpec.finiteComplex.{0,0} (TopCat.of X) n (PDSpec.cls x) →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Even k →
    ∃ (M : Model (n+k)) (c : ℝ), 0 < c ∧ c < 1 ∧ OrientedDomain M c ∧
      ∃ (r : HomotopyEquiv (cut M c) X) (z : ZChain (cut M c) (n+k))
        (U : Co (integers (cut M c)) k),
        fundamental (boundarySet M c) z ∧
        normalized r.toFun (boundarySet M c) (Nat.add_comm k n) z x.val U ∧
        (∀ L : LocalSpec.System.{0,0} X, shiftedIso r.toFun (boundarySet M c) U L) ∧
        Fibres r.toFun (boundarySet M c) U ∧ Exterior M c r.toFun z

end IndexGeometry.TOP08.SpivakSpec
