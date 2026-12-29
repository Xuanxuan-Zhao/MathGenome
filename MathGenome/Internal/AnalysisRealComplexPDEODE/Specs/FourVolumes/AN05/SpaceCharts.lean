import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Spaces
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GermAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Category.Ring.Limits

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
universe u
namespace FourVolumes.AN05.Expected
variable {X Y : TopCat.{u}}

def finiteModel : Prop := ∀ {n k : ℕ} (V : Opens (Cn n)) (f : Fin k → Cn n → ℂ),
  (∀ i, HolomorphicOn (f i) V) →
  let Z := TopCat.of {z : Cn n // z ∈ V ∧ ∀ i, f i z = 0}
  ∃ (A : ComplexSpace Z) (e : AnalyticChart A.toLocalComplexSheaf n),
    e.domain = ⊤ ∧ (∀ x, e.coord x = x.val.val) ∧ e.ambient = V ∧
    ∃ h : e.count = k, ∀ i, e.eqn i = f (Fin.cast h i)

def chartAlgebra : Prop := ∀ {X : TopCat.{u}} {O : LocalComplexSheaf X} {n}
    (e : AnalyticChart O n) (x : e.domain),
  let a := e.coord x
  let p := (e.proj x).comp (translateGerm 0 a)
  let I := Ideal.span (Set.range fun i =>
    translateGerm a 0 (ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) a (e.inside x)))
  (∃ E : (Rn n ⧸ I) ≃+* analyticStalk O.ring x.val, ∀ g, E (Ideal.Quotient.mk I g) = p g) ∧
  ∃ v : analyticStalk O.ring x.val →+* ℂ, Function.Surjective v ∧
    (∀ g, v (e.proj x g) = germValue a g) ∧
    (∀ c, v (TopCat.Presheaf.germ O.ring.obj e.domain x.val x.property (O.scalar e.domain c)) = c) ∧
    (∀ t, v t = 0 ↔ ¬IsUnit t) ∧
    RingHom.ker v = Ideal.span (Set.range fun i => p (coordinateGerm i))

def sectionExtension : Prop := ∀ {X : TopCat.{u}} {O : LocalComplexSheaf X} {n}
    (e : AnalyticChart O n) (x : e.domain) (U : Opens X) (_hx : x.val ∈ U)
    (s : Scalars O.ring U),
  ∃ (V : Opens (Cn n)) (f : Cn n → ℂ) (hf : HolomorphicOn f V)
    (W : Opens X) (h : W ≤ e.domain) (i : W ≤ U), x.val ∈ W ∧
    ∀ y : W, ∃ hy : e.coord ⟨y.val,h y.property⟩ ∈ V,
      TopCat.Presheaf.germ O.ring.obj U y.val (i y.property) s =
        e.proj ⟨y.val,h y.property⟩ (ambientGerm f V.isOpen hf _ hy)

def manifoldStalk : Prop := ∀ {X : TopCat.{u}} {M : ComplexAtlas X}
    (O : HolomorphicRingSheaf M) {n} (e : OpenPartialHomeomorph X (Cn n)),
  e ∈ M.charts n → ∀ x ∈ e.source,
  ∃ E : analyticStalk O.ring x ≃+* germRing (e x),
    ∀ (U : Opens X) (hx : x ∈ U) (s : Scalars O.ring U) (g : Cn n → ℂ),
    (∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, O.eval U s ⟨y,hy⟩ = g (e y)) →
    (E (TopCat.Presheaf.germ O.ring.obj U x hx s)).val = (g : Germ (𝓝 (e x)) ℂ)

def properClosed : Prop := ∀ {X Y : TopCat.{u}} (_A : ComplexSpace X) (_B : ComplexSpace Y)
  (f : X ⟶ Y), (∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) →
  IsClosedMap f ∧ ∀ (y : Y) (U : Set X), IsOpen U → {x | f x = y} ⊆ U →
    ∀ᶠ z in 𝓝 y, {x | f x = z} ⊆ U

def finiteStalk : Prop := ∀ {X Y : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y}
  (f : HolomorphicMorphism A B), FiniteHolomorphic f →
  ∀ {C : Type (u+1)} [Category.{u} C] {FC : C → C → Type u} {CC : C → Type u}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC]
    [HasColimits C] [PreservesFilteredColimits (forget C)] [HasLimits C]
    [PreservesLimits (forget C)] [(forget C).ReflectsIsomorphisms]
    (F : X.Sheaf C) (y : Y),
    ∃ b : ToType ((directImage f.map F).presheaf.stalk y) ≃
      ((x : {x : X // f.map x = y}) → ToType (F.presheaf.stalk x.val)),
      ∀ (V : Opens Y) (h : y ∈ V) (s : ToType (F.obj.obj (op ((Opens.map f.map).obj V)))) x,
        b ((directImage f.map F).presheaf.germ V y h s) x =
          F.presheaf.germ ((Opens.map f.map).obj V) x.val (show f.map x.val ∈ V from x.property.symm ▸ h) s
end FourVolumes.AN05.Expected
