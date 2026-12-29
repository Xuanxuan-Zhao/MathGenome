import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ChartQuotient
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open CategoryTheory TopologicalSpace Opposite Topology
namespace FourVolumes.AN05.SectionTopology

variable {X : TopCat.{0}} {n : ℕ}

abbrev Coeff (D : Opens (Cn n)) :=
  {f : C(↥D, ℂ) // ∃ g : Cn n → ℂ, HolomorphicOn g D ∧ ∀ z : D, g z.val = f z}

structure Patch (A : ComplexSpace X) (F : Modules A.ring) where
  dim : ℕ
  e : AnalyticChart A.toLocalComplexSheaf dim
  D : Opens (Cn dim)
  disk : ∃ a r, (D : Set (Cn dim)) = polydisc a r
  inside : D ≤ e.ambient
  W : Opens X
  sub : W ≤ e.domain
  cut : ∀ z : e.domain, z.val ∈ W ↔ e.coord z ∈ D
  q : Coeff D → Scalars A.ring W
  germs : ∀ (f : Coeff D) (g : Cn dim → ℂ) (hg : HolomorphicOn g D),
    (∀ z : D, g z.val = f.val z) → ∀ x : W,
    TopCat.Presheaf.germ A.ring.obj W x.val x.property (q f) =
      e.proj ⟨x.val,sub x.property⟩
        (ambientGerm g D.isOpen hg _ ((cut ⟨x.val,sub x.property⟩).mp x.property))
  rank : ℕ
  row : Fin rank → Sections F W
  gen : generates F row

variable {A : ComplexSpace X} {F : Modules A.ring}

def Patch.lift (P : Patch A F) (a : Fin P.rank → Coeff P.D) : Sections F P.W :=
  ∑ i, P.q (a i) • P.row i

@[instance_reducible] def Patch.space (P : Patch A F) :=
  TopologicalSpace.coinduced P.lift inferInstance

def Frechet (A : ComplexSpace X) (F : Modules A.ring) (U : Opens X)
    (t : TopologicalSpace (Sections F U)) : Prop :=
  letI := t
  letI := Module.compHom (Sections F U) (A.scalar U)
  letI := Module.compHom (Sections F U) Complex.ofRealHom
  ∃ _hg : IsTopologicalAddGroup (Sections F U),
    ContinuousSMul ℂ (Sections F U) ∧ LocallyConvexSpace ℝ (Sections F U) ∧
    T2Space (Sections F U) ∧ FirstCountableTopology (Sections F U) ∧
    @CompleteSpace (Sections F U) (IsTopologicalAddGroup.rightUniformSpace _)

variable (A F) (U : Opens X)
abbrev On := {P : Patch A F // P.W ≤ U}

@[instance_reducible] def test (P : On A F U) : TopologicalSpace (Sections F U) :=
  .induced (restrict F P.property) P.val.space

@[instance_reducible] def canonical : TopologicalSpace (Sections F U) :=
  ⨅ P : On A F U, test A F U P

def Covers (S : Set (On A F U)) : Prop :=
  ∀ x ∈ U, ∃ P ∈ S, x ∈ P.val.W

abbrev stalk {R : Rings X} (M : Modules R) (x : X) := TopCat.Presheaf.stalk (underlying M).obj x

def germAt {R : Rings X} (F : Modules R) (U : Opens X) (x : U) : Sections F U →+ ↥(stalk F x.val) :=
  (TopCat.Presheaf.germ (underlying F).obj U x.val x.property).hom

def multiples (x : X) : AddSubgroup ↥(stalk F x) :=
  AddSubgroup.closure {z | ∃ (V : Opens X) (h : x ∈ V) (a : Scalars A.ring V)
    (s : Sections F V), VanishesAt A a ⟨x,h⟩ ∧ germAt F V ⟨x,h⟩ (a • s) = z}

abbrev Fiber (x : X) := ↥(stalk F x) ⧸ multiples A F x

def value (x : U) : Sections F U →+ Fiber A F x.val :=
  (QuotientAddGroup.mk' _).comp (germAt F U x)

/-- Final topology for all finite complex linear parametrizations by local sections. -/
@[instance_reducible] def fiberSpace (x : X) : TopologicalSpace (Fiber A F x) :=
  ⨆ (V : Opens X) (h : x ∈ V) (p : ℕ) (s : Fin p → Sections F V),
    TopologicalSpace.coinduced (fun a : Fin p → ℂ =>
      value A F V ⟨x,h⟩ (∑ i, A.scalar V (a i) • s i)) inferInstance

def chartType : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) (F : Modules A.ring), coherent F →
    (∀ (U : Opens X) (x : U), ∃ P : On A F U, x.val ∈ P.val.W) ∧
    ∀ P : Patch A F, Function.Surjective P.lift ∧ Frechet A F P.W P.space

def coverType : Prop :=
  ∀ {X : TopCat.{0}} [SecondCountableTopology X] (A : ComplexSpace X)
    (F : Modules A.ring), coherent F → ∀ U : Opens X,
      ∃ S : Set (On A F U), S.Countable ∧ Covers A F U S

def matchingType : Prop :=
  ∀ {X : TopCat.{0}} [SecondCountableTopology X] (A : ComplexSpace X)
    (F : Modules A.ring), coherent F → ∀ U : Opens X,
    Frechet A F U (canonical A F U) ∧
    ∀ S : Set (On A F U), S.Countable → Covers A F U S →
      canonical A F U = ⨅ P : S, test A F U P.val

def restrictionType : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) (F : Modules A.ring), coherent F →
    ∀ (U V : Opens X) (h : V ≤ U),
    @Continuous _ _ (canonical A F U) (canonical A F V) (restrict F h)

def morphismType : Prop :=
  ∀ {X : TopCat.{0}} [SecondCountableTopology X] (A : ComplexSpace X)
    (F G : Modules A.ring), coherent F → coherent G → ∀ (u : F ⟶ G) (U : Opens X),
    @Continuous _ _ (canonical A F U) (canonical A G U) (u.val.app (op U))

def evaluationType : Prop :=
  ∀ {X : TopCat.{0}} [SecondCountableTopology X] (A : ComplexSpace X)
    (F : Modules A.ring), coherent F → ∀ (U : Opens X) (x : U),
    @Continuous _ _ (canonical A F U) (fiberSpace A F x.val) (value A F U x)

end FourVolumes.AN05.SectionTopology
