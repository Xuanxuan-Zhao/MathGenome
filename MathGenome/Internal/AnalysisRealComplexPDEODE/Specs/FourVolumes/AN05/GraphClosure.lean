import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_DENOM
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_IDEAL

noncomputable section
open Filter Topology TopologicalSpace TopCat.Presheaf
universe u
namespace FourVolumes.AN05
namespace GraphModel
variable {X : TopCat.{u}} (A : ComplexSpace X) (U : Opens X) {r n : ℕ}

def Values (s : Scalars A.ring U) (v : U → ℂ) : Prop :=
  ∀ y : U, sectionResidue A U y.val y.property s = constantResidue A y.val (v y)

def RegularGraph (f : Fin r → weakSections A U) : Set (U × Cn r) :=
  {p | ∃ hy : p.1.val ∈ regPart A U, ∀ i,
    sectionResidue A _ p.1.val hy (f i).val = constantResidue A p.1.val (p.2 i)}

def Generates (x : X) (hx : x ∈ U) (f : Fin r → weakSections A U) : Prop :=
  ∃ i : LocalAnalyticRing A x →+* weakStalk A x, IsWeakRestriction A x i ∧
    Function.Injective i ∧ ∀ t : weakStalk A x, ∃ a : Fin r → LocalAnalyticRing A x,
      t = ∑ j, i (a j) * germ (weakSheaf A).obj U x hx (f j)

def FractionGraph (h : U → ℂ) (g : Fin r → U → ℂ) : Set (U × Cn r) :=
  {p | h p.1 ≠ 0 ∧ ∀ i, p.2 i = g i p.1 / h p.1}

/-- Work in a single base chart, with appended graph coordinates. -/
def Embedded (Y Z : Set (U × Cn r)) (h : U → ℂ)
    (B : ComplexSpace (TopCat.of Y)) : Prop :=
  ∃ (m : ℕ) (e : AnalyticChart A.toLocalComplexSheaf m) (le : U ≤ e.domain)
    (V : Set (Cn (m+r))),
    let c : U × Cn r → Cn (m+r) := fun p =>
      Fin.append (e.coord ⟨p.1.val,le p.1.property⟩) p.2
    IsAnalyticSubset V (c '' Z) ∧ IsAnalyticSubset V (c '' Y) ∧
    (∀ y : Y, ∃ d : AnalyticChart B.toLocalComplexSheaf (m+r),
      y ∈ d.domain ∧ ∀ z : d.domain, d.coord z = c z.val.val) ∧
    ∀ p ∈ Z, ∃ S T : AnalyticSetGerm (c p),
      RepresentsGerm S (c '' Z) ∧ RepresentsGerm T (c '' Y) ∧
      let branches := {D : AnalyticSetGerm (c p) | GermBranch S D ∧
        ¬ D.val ≤ ((fun z => z ∈ c '' {q | h q.1 = 0}) : Germ (𝓝 (c p)) Prop)}
      branches.Finite ∧ IsLUB branches T

def FiniteOver (Z : Set (U × Cn r)) : Prop :=
  (∀ K : Set U, IsCompact K → IsCompact (Z ∩ Prod.fst ⁻¹' K)) ∧
  ∀ y : U, Set.Finite {w : Cn r | (y,w) ∈ Z}

end GraphModel
open GraphModel

/-- Local graph construction in the proof of finite normalization.
Properness is relative to the open neighborhood U. -/
def Expected.graphClosure : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A → ∀ x : X,
    (_root_.IsDomain (LocalAnalyticRing A x) ∨
      ∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
        (S : OriginGerm n), IrreducibleGerm S ∧
          RepresentsGerm S {z | z + e.coord ⟨x,hx⟩ ∈ Set.range e.coord}) →
    ∃ (U : Opens X) (hx : x ∈ U) (r : ℕ) (f : Fin r → weakSections A U)
      (s : Scalars A.ring U) (h : U → ℂ) (g : Fin r → U → ℂ)
      (d : Fin r → ℕ) (a : ∀ i, Fin (d i) → U → ℂ),
      Generates A U x hx f ∧ Values A U s h ∧
      (∀ y : U, IsRegular (germ A.ring.obj U y.val y.property s : LocalAnalyticRing A y.val)) ∧
      Dense {y : U | h y ≠ 0} ∧
      (∀ i, ∃ t, Values A U t (g i)) ∧
      (∀ i, 0 < d i ∧ ∀ j, ∃ t, Values A U t (a i j)) ∧
      let Z : Set (U × Cn r) := {p | ∀ i, h p.1 * p.2 i = g i p.1 ∧
        (p.2 i) ^ d i + ∑ j : Fin (d i), a i j p.1 * (p.2 i) ^ j.val = 0}
      let Y := closure (FractionGraph U h g)
      FiniteOver U Z ∧ Y ⊆ Z ∧
      FractionGraph U h g = {p | p ∈ Z ∧ h p.1 ≠ 0} ∧
      Y = closure (RegularGraph A U f) ∧
      RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val} ∧
      FiniteOver U Y ∧ (∀ y : U, ∃ w, (y,w) ∈ Y) ∧
      (∃! w, (⟨x,hx⟩,w) ∈ Y) ∧
      ∃ (B : ComplexSpace (TopCat.of Y)) (ν : HolomorphicMorphism B A),
        SpaceReduced B ∧ Embedded A U Y Z h B ∧ ∀ y : Y, ν.map y = y.val.1.val
end FourVolumes.AN05
