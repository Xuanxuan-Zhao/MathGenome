import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_POLYDISK_B
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ClosedPush
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_CLOSED_GERMS
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

noncomputable section
open CategoryTheory TopologicalSpace Topology Filter
namespace FourVolumes.AN05.ChartQuotient
variable {X Y : TopCat.{0}} {n m p q : ℕ}

structure Ambient (X : TopCat.{0}) (n : ℕ) where
  e : X → Cn n
  emb : IsOpenEmbedding e
  P : TopCat.LocalPredicate (fun _ : X => ℂ)
  O : FunctionRingSheaf P
  chart : ∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
    ∃ g : Cn n → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x

def Disk (A : Ambient X n) (U : Opens X) : Prop :=
  ∃ a r, A.e '' (U : Set X) = polydisc a r

open Classical in
def view (A : Ambient X n) (U : Opens X) (a : Scalars A.O.ring U) : C(↥U, ℂ) :=
  if h : Continuous (A.O.eval U a) then ⟨_,h⟩ else 0

@[instance_reducible] def coefficients (A : Ambient X n) (U : Opens X) (p : ℕ) :
    TopologicalSpace (Fin p → Scalars A.O.ring U) :=
  .induced (fun a i => view A U (a i)) inferInstance

@[instance_reducible] def topology (A : Ambient X n) {U : Opens X} (F : Modules A.O.ring)
    (s : Fin p → Sections F U) : TopologicalSpace (Sections F U) :=
  .coinduced (familyMap F s le_rfl) (coefficients A U p)

def Frechet (A : Ambient X n) (U : Opens X) (F : Modules A.O.ring)
    (t : TopologicalSpace (Sections F U)) : Prop :=
  letI := t
  ∃ c : ℂ →+* Scalars A.O.ring U, (∀ z x, A.O.eval U (c z) x = z) ∧
    letI := Module.compHom (Sections F U) c
    letI := Module.compHom (Sections F U) Complex.ofRealHom
    ∃ _hg : IsTopologicalAddGroup (Sections F U),
      ContinuousSMul ℂ (Sections F U) ∧ LocallyConvexSpace ℝ (Sections F U) ∧
      T2Space (Sections F U) ∧ FirstCountableTopology (Sections F U) ∧
      @CompleteSpace (Sections F U) (IsTopologicalAddGroup.rightUniformSpace _)

def localType : Prop :=
  ∀ {X : TopCat.{0}} {n} (A : Ambient X n) (F : Modules A.O.ring), coherent F →
    ∀ (x : X) (W : Opens X), x ∈ W →
      ∃ U : Opens X, x ∈ U ∧ U ≤ W ∧ Disk A U ∧ ∃ (p : ℕ) (s : Fin p → Sections F U),
        generates F s ∧ finiteRelationsOn F s le_rfl

def liftType : Prop :=
  ∀ {X : TopCat.{0}} {n} (A : Ambient X n) (F : Modules A.O.ring), coherent F →
    ∀ (U : Opens X), Disk A U → ∀ {p} (s : Fin p → Sections F U), generates F s →
      Function.Surjective (familyMap F s le_rfl)

def quotientType : Prop :=
  ∀ {X : TopCat.{0}} {n} (A : Ambient X n) (F : Modules A.O.ring), coherent F →
    ∀ (U : Opens X), Disk A U → ∀ {p} (s : Fin p → Sections F U), generates F s →
      @IsClosed _ (coefficients A U p) {a | familyMap F s le_rfl a = 0} ∧
      Frechet A U F (topology A F s)

/-- Identity on a complex space expressed between its two closed charts, including
the pullback on the quotient rings, even for nonreduced structures. -/
def coordinateType : Prop :=
  ∀ {X : TopCat.{0}} {n m} (A : ComplexSpace X)
    (e : AnalyticChart A.toLocalComplexSheaf n) (d : AnalyticChart A.toLocalComplexSheaf m)
    (x : e.domain), x.val ∈ d.domain →
    ∃ (V : Set (Cn n)) (f : Cn n → Cn m), e.coord x ∈ V ∧ V ⊆ e.ambient ∧
      HolomorphicMapOn f V ∧ Set.MapsTo f V d.ambient ∧
      ∀ y : e.domain, e.coord y ∈ V → ∃ h : y.val ∈ d.domain,
        f (e.coord y) = d.coord ⟨y.val,h⟩ ∧
        ∀ (g : Cn m → ℂ) (b : germRing (d.coord ⟨y.val,h⟩)),
          b.val = (g : Germ (𝓝 (d.coord ⟨y.val,h⟩)) ℂ) →
          ∃ a : germRing (e.coord y), a.val = (g ∘ f : Germ (𝓝 (e.coord y)) ℂ) ∧
            e.proj y a = d.proj ⟨y.val,h⟩ b

/-- A section map over a change of coordinates on the shrunken target.
The scalar map acts by composition on functions. -/
def transitionType : Prop :=
  ∀ {X Y : TopCat.{0}} {n m} (A : Ambient X n) (B : Ambient Y m)
    (F : Modules A.O.ring) (G : Modules B.O.ring), coherent F → coherent G →
    ∀ (U : Opens X) (V : Opens Y), Disk A U → Disk B V →
    ∀ {p q} (s : Fin p → Sections F U) (t : Fin q → Sections G V),
    generates F s → generates G t →
    ∀ (f : C(↥V, ↥U)) (r : Scalars A.O.ring U →+* Scalars B.O.ring V),
    (∀ a y, B.O.eval V (r a) y = A.O.eval U a (f y)) →
    ∀ (T : Sections F U →+ Sections G V), (∀ a z, T (a • z) = r a • T z) →
    (∃ b : Fin p → Fin q → Scalars B.O.ring V,
      (∀ i, familyMap G t le_rfl (b i) = T (s i)) ∧
      ∀ a, familyMap G t le_rfl (∑ i, r (a i) • b i) = T (familyMap F s le_rfl a)) ∧
    @Continuous _ _ (topology A F s) (topology B G t) T

def pullType : Prop :=
  ∀ {X Y : TopCat.{0}} {n m} (A : Ambient X n) (B : Ambient Y m)
    (U : Opens X) (V : Opens Y) (g : Cn m → Cn n),
    HolomorphicMapOn g (B.e '' (V : Set Y)) →
    Set.MapsTo g (B.e '' (V : Set Y)) (A.e '' (U : Set X)) →
    ∃ (f : C(↥V, ↥U)) (r : Scalars A.O.ring U →+* Scalars B.O.ring V),
      (∀ y, A.e (f y).val = g (B.e y.val)) ∧
      ∀ a y, B.O.eval V (r a) y = A.O.eval U a (f y)

def independenceType : Prop :=
  ∀ {X : TopCat.{0}} {n} (A : Ambient X n) (F : Modules A.O.ring), coherent F →
    ∀ (U : Opens X), Disk A U → ∀ {p q} (s : Fin p → Sections F U) (t : Fin q → Sections F U),
    generates F s → generates F t → topology A F s = topology A F t

end FourVolumes.AN05.ChartQuotient
