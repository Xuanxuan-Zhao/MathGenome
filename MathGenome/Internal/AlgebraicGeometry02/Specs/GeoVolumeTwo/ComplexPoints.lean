import Mathlib.Topology.IsLocalHomeomorph
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveMorphisms
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic

open AlgebraicGeometry CategoryTheory Topology
noncomputable section
namespace GeoVolumeTwo.Analytification

abbrev Variety := SchemeOverRing ℂ
abbrev base := Spec (CommRingCat.of ℂ)
abbrev origin : Variety := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)))
def Points (X : Variety) := FieldPoint X ℂ
variable {X Y Z : Variety}

def push (f : X ⟶ Y) (x : Points X) : Points Y := (x : origin ⟶ X) ≫ f

def value (s : Γ(X.left, ⊤)) (x : Points X) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((x : origin ⟶ X).left.appTop s)

/-- Subbasis of Euclidean tests on Zariski open charts. -/
def tests (X : Variety) : Set (Set (Points X)) :=
  {T | ∃ (U : Variety) (j : U ⟶ X), IsOpenImmersion j.left ∧
    ∃ (s : Γ(U.left, ⊤)) (V : Set ℂ), IsOpen V ∧ T = push j '' (value (X := U) s ⁻¹' V)}

instance (X : Variety) : TopologicalSpace (Points X) := TopologicalSpace.generateFrom (tests X)

def A (n : ℕ) : Variety := Over.mk (AffineSpace (Fin n) base ↘ base)
def coords (n : ℕ) (x : Points (A n)) (i : Fin n) : ℂ :=
  value (X := A n) (AffineSpace.coord base i) x

def good (X : Variety) := LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧ IsSeparated X.hom

def continuousMaps : Prop := ∀ {X Y : Variety} (f : X ⟶ Y), Continuous (push f)
def openMaps : Prop := ∀ {X Y : Variety} (f : X ⟶ Y), IsOpenImmersion f.left →
  IsOpenEmbedding (push f)
def affineComparison : Prop := ∀ n, IsHomeomorph (coords n)

open Filter IsLocalRing
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms

def underlying (x : Points X) : X.left := (x : origin ⟶ X).left (closedPoint ℂ)
abbrev AlgStalk (x : Points X) := X.left.presheaf.stalk (underlying x)

/-- Étale-space description. Sections on an open are families of stalk elements
locally satisfying the section predicate, identified on that open. -/
structure Germs (X : Variety) where
  ring : Points X → CommRingCat.{0}
  ev (x : Points X) : ring x →+* ℂ
  unit (x : Points X) (a : ring x) : IsUnit a ↔ ev x a ≠ 0
  reg (x : Points X) : AlgStalk x →+* ring x
  localReg (x : Points X) : IsLocalHom (reg x)
  sections (x : Points X) : Subring (∀ y, ring y)
  congr (x : Points X) (a b : ∀ y, ring y) : a ∈ sections x →
    (∀ᶠ y in 𝓝 x, a y = b y) → b ∈ sections x
  locality (x : Points X) (a : ∀ y, ring y) : a ∈ sections x →
    ∀ᶠ y in 𝓝 x, a ∈ sections y
  realize (x : Points X) (a : ring x) : ∃ s ∈ sections x, s x = a
  detect (x : Points X) (s : ∀ y, ring y) : s ∈ sections x → s x = 0 →
    ∀ᶠ y in 𝓝 x, s y = 0
  regular (x : Points X) (U : X.left.Opens) (h : underlying x ∈ U) (s : Γ(X.left,U)) :
    ∃ t ∈ sections x, ∀ᶠ y in 𝓝 x, ∃ hy : underlying y ∈ U,
      t y = reg y (X.left.presheaf.germ U _ hy s)
  evaluates (x : Points X) (s : Γ(X.left,⊤)) :
    ev x (reg x (X.left.presheaf.germ ⊤ _ trivial s)) = value (X := X) s x

instance goodAffine (n : ℕ) : Fact (good (A n)) := by
  constructor
  unfold good
  change LocallyOfFiniteType (AffineSpace (Fin n) base ↘ base) ∧
    QuasiCompact (AffineSpace (Fin n) base ↘ base) ∧ IsSeparated (AffineSpace (Fin n) base ↘ base)
  exact ⟨inferInstance,inferInstance,inferInstance⟩

/-- Contravariant action on germs and compatibility with algebraic pullback. -/
structure AnalyticFunctor where
  O (X : Variety) [Fact (good X)] : Germs X
  pull {X Y : Variety} [Fact (good X)] [Fact (good Y)] (f : X ⟶ Y) (x : Points X) :
    (O Y).ring (push f x) →+* (O X).ring x
  eval_pull {X Y : Variety} [Fact (good X)] [Fact (good Y)] (f : X ⟶ Y) (x : Points X) (a) :
    (O X).ev x (pull f x a) = (O Y).ev (push f x) a
  regular_pull {X Y : Variety} [Fact (good X)] [Fact (good Y)] (f : X ⟶ Y) (x : Points X) (a : AlgStalk (push f x)) :
    pull f x ((O Y).reg _ a) = (O X).reg x (f.left.stalkMap (underlying x) a)
  sections_pull {X Y : Variety} [Fact (good X)] [Fact (good Y)] (f : X ⟶ Y) (x : Points X) (s) :
    s ∈ (O Y).sections (push f x) → (fun y => pull f y (s (push f y))) ∈ (O X).sections x
  identity {X : Variety} [Fact (good X)] (x : Points X) (a : (O X).ring x) :
    pull (𝟙 X) x a = a
  compose {X Y Z : Variety} [Fact (good X)] [Fact (good Y)] [Fact (good Z)] (f : X ⟶ Y) (g : Y ⟶ Z) (x : Points X) (a) :
    pull (f ≫ g) x a = pull f x (pull g (push f x) a)

def affineSheaf (F : AnalyticFunctor) : Prop :=
  ∀ (n : ℕ) (x : Points (A n)),
    let O := F.O (A n)
    (∀ s ∈ O.sections x, s x = 0 ↔ ∀ᶠ y in 𝓝 x, O.ev y (s y) = 0) ∧
    ∀ h : (Fin n → ℂ) → ℂ, AnalyticAt ℂ h (coords n x) ↔
      ∃ s ∈ O.sections x, ∀ᶠ y in 𝓝 x, O.ev y (s y) = h (coords n y)

def closedSubspaces (F : AnalyticFunctor) : Prop :=
  ∀ {X Y : Variety} (f : X ⟶ Y), ∀ [Fact (good X)] [Fact (good Y)], IsClosedImmersion f.left →
    IsClosedEmbedding (push f) ∧ ∀ x, Function.Surjective (F.pull f x) ∧
      RingHom.ker (F.pull f x) = Ideal.map ((F.O Y).reg (push f x))
        (RingHom.ker (f.left.stalkMap (underlying x)).hom)

def etaleComparison (F : AnalyticFunctor) : Prop :=
  ∀ {X Y : Variety} (f : X ⟶ Y), ∀ [Fact (good X)] [Fact (good Y)], Etale f.left →
    IsLocalHomeomorph (push f) ∧ ∀ x, Function.Bijective (F.pull f x)

def smoothCharts : Prop :=
  ∀ (X : Variety) (n : ℕ), good X → SmoothOfRelativeDimension n X.hom →
    T2Space (Points X) ∧ SecondCountableTopology (Points X) ∧
    ∀ x : Points X, ∃ (U : Variety) (j : U ⟶ X) (p : U ⟶ A n),
      good U ∧ IsOpenImmersion j.left ∧ x ∈ Set.range (push j) ∧ Etale p.left

def products : Prop :=
  ∀ {X Y Z : Variety} (p : Z ⟶ X) (q : Z ⟶ Y), good X → good Y →
    IsPullback p.left q.left X.hom Y.hom →
    IsHomeomorph (fun z => (push p z, push q z))

def punctured : Prop :=
  ∀ {X : Variety} (j : X ⟶ A 1) [IsOpenImmersion j.left],
    j.left.opensRange = (A 1).left.basicOpen (AffineSpace.coord base (0 : Fin 1)) →
    ∃ e : Points X ≃ₜ {z : ℂ // z ≠ 0}, ∀ x, (e x).val = coords 1 (push j x) 0

def projectiveComparison : Prop :=
  ∀ n : ℕ, ∃ (C : StandardCharts base n)
    (q : {z : Fin (n+1) → ℂ // z ≠ 0} → Points (projectiveSpace base n)),
    IsQuotientMap q ∧ (∀ z w, q z = q w ↔ ∃ c : ℂˣ, w.val = c • z.val) ∧
    ∀ z i, (underlying (q z) ∈ C.opens i ↔ z.val i ≠ 0) ∧
      ∀ (h : ⊤ ≤ (q z : origin ⟶ projectiveSpace base n).left ⁻¹ᵁ C.opens i) k,
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((q z : origin ⟶ projectiveSpace base n).left.appLE _ ⊤ h (C.coord i k)) =
            z.val k / z.val i

def compactProjective : Prop :=
  ∀ X : Variety, ClassicallyProjective X.hom → CompactSpace (Points X)

def localModels : Prop :=
  ∀ X : Variety, good X → T2Space (Points X) ∧ SecondCountableTopology (Points X) ∧
    ∀ x : Points X, ∃ (U : Variety) (j : U ⟶ X) (n : ℕ) (i : U ⟶ A n),
      good U ∧ IsOpenImmersion j.left ∧ x ∈ Set.range (push j) ∧ IsClosedImmersion i.left

/-- In joint affine coordinates the analytic product has the two sets of
equations from the factors, including their scheme structures. -/
def productGerms (F : AnalyticFunctor) : Prop :=
  ∀ {X Y Z : Variety} (p : Z ⟶ X) (q : Z ⟶ Y), ∀ [Fact (good X)] [Fact (good Y)],
    IsPullback p.left q.left X.hom Y.hom →
    ∃ (hZ : good Z), letI : Fact (good Z) := ⟨hZ⟩
    ∀ (m n : ℕ) (i : X ⟶ A m) (j : Y ⟶ A n), IsClosedImmersion i.left →
      IsClosedImmersion j.left →
      ∃ (a : A (m+n) ⟶ A m) (b : A (m+n) ⟶ A n) (k : Z ⟶ A (m+n)),
        IsPullback a.left b.left (A m).hom (A n).hom ∧
        ∃ (ha : k ≫ a = p ≫ i) (hb : k ≫ b = q ≫ j),
        ∀ z, Function.Surjective (F.pull k z) ∧
          RingHom.ker (F.pull k z) =
            Ideal.map (F.pull a (push k z))
              (show Ideal ((F.O (A m)).ring (push (k ≫ a) z)) from by
                rw [ha]; exact RingHom.ker (F.pull i (push p z))) ⊔
            Ideal.map (F.pull b (push k z))
              (show Ideal ((F.O (A n)).ring (push (k ≫ b) z)) from by
                rw [hb]; exact RingHom.ker (F.pull j (push q z)))

def holomorphicAtlas (F : AnalyticFunctor) : Prop :=
  ∀ (X : Variety) (n : ℕ), ∀ [Fact (good X)], SmoothOfRelativeDimension n X.hom →
    ∃ atlas : Set (OpenPartialHomeomorph (Points X) (Fin n → ℂ)),
      (∀ x, ∃ e ∈ atlas, x ∈ e.source) ∧
      (∀ e ∈ atlas, ∀ d ∈ atlas, ∀ x ∈ e.source ∩ d.source,
        AnalyticAt ℂ (d ∘ e.symm) (e x)) ∧
      (∀ e ∈ atlas, ∀ x ∈ e.source, ∀ h : Points X → ℂ,
        AnalyticAt ℂ (h ∘ e.symm) (e x) ↔
          ∃ s ∈ (F.O X).sections x, ∀ᶠ y in 𝓝 x, (F.O X).ev y (s y) = h y)

def analyticStructure : Prop :=
  ∃ F : AnalyticFunctor, affineSheaf F ∧ closedSubspaces F ∧ etaleComparison F ∧
    productGerms F ∧ holomorphicAtlas F

end GeoVolumeTwo.Analytification
