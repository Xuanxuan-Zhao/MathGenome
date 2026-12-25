import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.Topology.Closure

namespace Specs.JointGeometry.GEO13_C01_06

open JointGeometry.OrderedRing
open Specs.JointGeometry.GEO13_RCF (coordinateTopology)
open scoped Topology
universe u v w

/-- The set cut out by a formula with its given coefficient interpretation. -/
def locus {A : Type u} {R : Type v} [CommRing A] [CommRing R] [LT R]
    {n : ℕ} (ι : A →+* R) (φ : Formula A n) : Set (Fin n → R) :=
  {x | φ.realize ι x}

def leftCoords {R : Type v} {n m : ℕ} (x : Fin (n + m) → R) : Fin n → R :=
  x ∘ Fin.castAdd m

def rightCoords {R : Type v} {n m : ℕ} (x : Fin (n + m) → R) : Fin m → R :=
  x ∘ Fin.natAdd n

def coordinateProduct {R : Type v} {n m : ℕ}
    (D : Set (Fin n → R)) (E : Set (Fin m → R)) : Set (Fin (n + m) → R) :=
  {x | leftCoords x ∈ D ∧ rightCoords x ∈ E}

def relationImage {R : Type v} {n m : ℕ} (G : Set (Fin (n + m) → R))
    (D : Set (Fin n → R)) : Set (Fin m → R) :=
  {y | ∃ x ∈ D, Fin.append x y ∈ G}

def relationPreimage {R : Type v} {n m : ℕ} (G : Set (Fin (n + m) → R))
    (E : Set (Fin m → R)) : Set (Fin n → R) :=
  {x | ∃ y ∈ E, Fin.append x y ∈ G}

def relationComp {R : Type v} {n m k : ℕ} (G : Set (Fin (n + m) → R))
    (H : Set (Fin (m + k) → R)) : Set (Fin (n + k) → R) :=
  {z | ∃ y : Fin m → R, Fin.append (leftCoords z) y ∈ G ∧
      Fin.append y (rightCoords z) ∈ H}

/-- Open coordinate boxes from the closure formula in the source. -/
def box {R : Type v} [Sub R] [Neg R] [LT R] {n : ℕ} (x : Fin n → R) (ε : R) :
    Set (Fin n → R) :=
  {y | ∀ j, -ε < y j - x j ∧ y j - x j < ε}

def BoxBasis : Prop :=
  ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (x : Fin n → R), by
    letI := coordinateTopology R n
    exact (𝓝 x).HasBasis (fun ε : R => 0 < ε) (box x)

section Uniform

variable {A : Type u} [CommRing A] {n m k : ℕ}

/-- One quantifier-free result formula for all real closed target fields
and interpretations of the original parameters. -/
def Uniform (S : ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R], (A →+* R) → Set (Fin n → R)) : Prop :=
  ∃ ψ : Formula A n, ψ.IsQF ∧
    ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (ι : A →+* R), locus ι ψ = S ι

def BooleanOperations : Prop :=
  ∀ {A : Type u} [CommRing A] {n : ℕ} (φ : Formula A n) (L : List (Formula A n)),
    Uniform.{u,v} (fun ι => (locus ι φ)ᶜ) ∧
    Uniform.{u,v} (fun ι => {x | ∀ ψ ∈ L, x ∈ locus ι ψ}) ∧
    Uniform.{u,v} (fun ι => {x | ∃ ψ ∈ L, x ∈ locus ι ψ})

def PolynomialPreimages : Prop :=
  ∀ {A : Type u} [CommRing A] {n m : ℕ} (φ : Formula A m)
    (p : Fin m → MvPolynomial (Fin n) A),
    Uniform.{u,v} (fun ι => (fun x i => MvPolynomial.eval₂ ι x (p i)) ⁻¹' locus ι φ)

def Products : Prop :=
  ∀ {A : Type u} [CommRing A] {n m : ℕ} (φ : Formula A n) (ψ : Formula A m),
    Uniform.{u,v} (fun ι => coordinateProduct (locus ι φ) (locus ι ψ))

def Projections : Prop :=
  ∀ {A : Type u} [CommRing A] {n m : ℕ} (φ : Formula A n) (r : Fin m ↪ Fin n),
    Uniform.{u,v} (fun ι => (fun x => x ∘ r) '' locus ι φ)

def RelationOperations : Prop :=
  ∀ {A : Type u} [CommRing A] {n m k : ℕ} (g : Formula A (n + m))
    (h : Formula A (m + k)) (s : Formula A n) (t : Formula A m),
    Uniform.{u,v} (fun ι => relationImage (locus ι g) (locus ι s)) ∧
    Uniform.{u,v} (fun ι => relationPreimage (locus ι g) (locus ι t)) ∧
    Uniform.{u,v} (fun ι => relationComp (locus ι g) (locus ι h))

def TopologicalOperations : Prop :=
  ∀ {A : Type u} [CommRing A] {n : ℕ} (φ : Formula A n),
    Uniform.{u,v} (fun {R} _ _ _ _ ι => @closure _ (coordinateTopology R n) (locus ι φ)) ∧
    Uniform.{u,v} (fun {R} _ _ _ _ ι => @interior _ (coordinateTopology R n) (locus ι φ)) ∧
    Uniform.{u,v} (fun {R} _ _ _ _ ι => @frontier _ (coordinateTopology R n) (locus ι φ))

end Uniform

/-- Specialization to any interpretation gives semialgebraicity over the same coefficients. -/
def UniformSemialgebraic : Prop :=
  ∀ {A : Type u} [CommRing A] {n : ℕ}
    {S : ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
      [IsRealClosed R], (A →+* R) → Set (Fin n → R)},
    Uniform.{u,v} S →
    ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (ι : A →+* R), IsSemialgebraicOver ι (S ι)

/-- Uniform formulas for the results give recovery on the old points of an extension. -/
def UniformRecovery : Prop :=
  ∀ {A : Type u} [CommRing A] {n : ℕ}
    {S : ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
      [IsRealClosed R], (A →+* R) → Set (Fin n → R)},
    Uniform.{u,v} S →
    ∀ {R T : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      [Field T] [LinearOrder T] [IsStrictOrderedRing T] [IsRealClosed T]
      (e : R →+* T), StrictMono e → ∀ (ι : A →+* R),
        (fun x : Fin n → R => e ∘ x) ⁻¹' S (e.comp ι) = S ι

def MapImage : Prop :=
  ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n m : ℕ} {D : Set (Fin n → R)} (f : D → Fin m → R) (S : Set (Fin n → R)),
    IsSemialgebraicMap f → IsSemialgebraic S →
    IsSemialgebraic (f '' ((Subtype.val : D → Fin n → R) ⁻¹' S))

def MapPreimage : Prop :=
  ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n m : ℕ} {D : Set (Fin n → R)} (f : D → Fin m → R) (T : Set (Fin m → R)),
    IsSemialgebraicMap f → IsSemialgebraic T →
    IsSemialgebraic ((Subtype.val : D → Fin n → R) '' (f ⁻¹' T))

def MapComposition : Prop :=
  ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n m k : ℕ} {D : Set (Fin n → R)} {E : Set (Fin m → R)}
    (f : D → Fin m → R) (g : E → Fin k → R) (h : ∀ x, f x ∈ E),
    IsSemialgebraicMap f → IsSemialgebraicMap g →
    IsSemialgebraicMap (fun x : D => g ⟨f x, h x⟩)

/-- A formula for a graph over the base field still defines a graph on the
reinterpreted domain in the extension, with the same values at old points. -/
def MapExtension : Prop :=
  ∀ {R : Type v} {T : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [Field T] [LinearOrder T] [IsStrictOrderedRing T] [IsRealClosed T]
    {n m : ℕ} (e : R →+* T), StrictMono e →
    ∀ (δ : Formula R n) (γ : Formula R (n + m))
      (f : locus (RingHom.id R) δ → Fin m → R),
      locus (RingHom.id R) γ = graphOn f →
      ∃ g : locus e δ → Fin m → T, locus e γ = graphOn g ∧
        ∀ (x : locus (RingHom.id R) δ) (hx : e ∘ x.val ∈ locus e δ),
          g ⟨e ∘ x.val, hx⟩ = e ∘ f x

end Specs.JointGeometry.GEO13_C01_06
