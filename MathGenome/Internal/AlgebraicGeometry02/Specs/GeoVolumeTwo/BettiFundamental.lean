import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiSupports
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Set
open P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass
open GeoVolumeTwo.Analytification GeoVolumeTwo.BettiTriangulation
namespace GeoVolumeTwo.Betti.Fundamental

abbrev E (d : ℕ) := Fin d → ℂ

/-- The ordered edges are the real and imaginary axes of each successive
complex coordinate. The barycentre maps to a, including in dimension zero. -/
def positiveSimplex (d : ℕ) (a : E d) : Simplex (TopCat.of (E d)) (2*d) :=
  (simplexEquiv (TopCat.of (E d)) (2*d)).symm
    ⟨fun z i => a i +
      ((z.weights ⟨2*i.val+1, by omega⟩ - (2*(d : ℝ)+1)⁻¹ : ℝ) : ℂ) +
      ((z.weights ⟨2*i.val+2, by omega⟩ - (2*(d : ℝ)+1)⁻¹ : ℝ) : ℂ) * Complex.I,
     by
       apply continuous_pi
       intro i
       have hw := Convexity.StdSimplex.continuous_weights_apply ℝ (M := Fin (2*d+1))
       exact (continuous_const.add (Complex.continuous_ofReal.comp
         ((hw _).sub continuous_const))).add
           ((Complex.continuous_ofReal.comp ((hw _).sub continuous_const)).mul continuous_const)⟩

structure Model (X : Variety) (P : Pair.{0}) where
  compact : CompactSpace P.space
  separated : T2Space P.space
  finite : Polyhedral P
  incl : Points X → P.space
  embedding : IsOpenEmbedding incl
  image : range incl = P.subspaceᶜ

def point (P : Pair.{0}) (x : P.space) (h : x ∉ P.subspace) : P ⟶ localPair P.space x :=
  ⟨𝟙 _, fun _ hy he => h (he ▸ hy)⟩

def localMap {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
    (f : T → U) (hf : IsOpenEmbedding f) (x : T) :
    localPair T x ⟶ localPair U (f x) :=
  ⟨TopCat.ofHom ⟨f,hf.continuous⟩, fun _ hy he => hy (hf.injective he)⟩

variable {X : Variety} {P : Pair.{0}}

lemma outside (M : Model X P) (x : Points X) : M.incl x ∉ P.subspace :=
  (show M.incl x ∈ P.subspaceᶜ from M.image ▸ mem_range_self x)

def valueAt (M : Model X P) (d : ℕ) (z : H P (2*d : ℕ)) (x : Points X) :=
  Betti.push (point P _ (outside M x)) (2*d : ℕ) z

/-- Use every étale coordinate system on every smooth open, shrinking
analytically so the coordinate map is an embedding. -/
def Positive (M : Model X P) (d : ℕ) (z : H P (2*d : ℕ)) : Prop :=
  ∀ (U : Variety) (j : U ⟶ X) (p : U ⟶ A d), IsOpenImmersion j.left → Etale p.left →
  ∀ (V : Set (Points U)) (x : V),
    let f := fun y : V => M.incl (Analytification.push j y.val)
    let g := fun y : V => coords d (Analytification.push p y.val)
    ∀ (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g),
    ∃ w : H (localPair V x) (2*d : ℕ),
      Betti.push (localMap f hf x) (2*d : ℕ) w = valueAt M d z (Analytification.push j x.val) ∧
      Represents (localPair (E d) (g x)) (2*d) (Finsupp.single (positiveSimplex d (g x)) 1)
        (Betti.push (localMap g hg x) (2*d : ℕ) w)

def IntegralDim (X : Variety) (d : ℕ) :=
  good X ∧ IsIntegral X.left ∧ topologicalKrullDim X.left = d

def smooth : Prop :=
  ∀ (X : Variety) (P : Pair.{0}) (M : Model X P) (d : ℕ),
    good X → SmoothOfRelativeDimension d X.hom → ∃! z, Positive M d z

def integral : Prop :=
  ∀ (X : Variety) (P : Pair.{0}) (M : Model X P) (d : ℕ),
    IntegralDim X d → ∃! z, Positive M d z

def determination : Prop :=
  ∀ (X U : Variety) (j : U ⟶ X) (P : Pair.{0}) (M : Model X P) (d : ℕ),
    good X → IsOpenImmersion j.left → SmoothOfRelativeDimension d U.hom →
    topologicalKrullDim ((range j.left.base)ᶜ : Set X.left) < (d : WithBot ℕ∞) →
    ∀ z w, (∀ x : Points U, valueAt M d z (Analytification.push j x) =
      valueAt M d w (Analytification.push j x)) → z = w

def extension : Prop :=
  ∀ (X U : Variety) (j : U ⟶ X) (P : Pair.{0}) (M : Model X P) (d : ℕ),
    IntegralDim X d → IsOpenImmersion j.left → SmoothOfRelativeDimension d U.hom →
    Nonempty U.left → ∀ (B : Set P.space) (h : P.subspace ⊆ B)
    (N : Model U (boundaryPair P.space B)),
    (∀ x, N.incl x = M.incl (Analytification.push j x)) →
    Function.Bijective (Betti.push (Triple.tripleProjection h) (2*d : ℕ)) ∧
    ∀ z, Positive M d z ↔ Positive N d (Betti.push (Triple.tripleProjection h) (2*d : ℕ) z)

def realization : Prop :=
  ∀ (X : Variety) (n : ℕ) (i : X ⟶ projectiveSpace base n), IsImmersion i.left →
    ∀ (K B : Set (projectiveSpace base n).left), IsClosed K → IsClosed B →
    range i.left.base = K \ B →
    ∃ M : Model X (Supports.algebraicPair K B), ∀ x, (M.incl x).val = Analytification.push i x

def productModel : Prop :=
  ∀ (X Y Z : Variety) (p : Z ⟶ X) (q : Z ⟶ Y) (P Q : Pair.{0})
    (M : Model X P) (N : Model Y Q), good X → good Y →
    IsPullback p.left q.left X.hom Y.hom →
    ∃ L : Model Z (box P Q).unionPair, ∀ t,
      L.incl t = (M.incl (Analytification.push p t), N.incl (Analytification.push q t))

def product : Prop :=
  ∀ (X Y Z : Variety) (p : Z ⟶ X) (q : Z ⟶ Y) (P Q : Pair.{0})
    (M : Model X P) (N : Model Y Q) (L : Model Z (box P Q).unionPair) (d e : ℕ),
    IntegralDim X d → IntegralDim Y e → IsPullback p.left q.left X.hom Y.hom →
    (∀ t, L.incl t = (M.incl (Analytification.push p t), N.incl (Analytification.push q t))) →
    ∀ (C : Cross.{0}) x y, Positive M d x → Positive N e y →
    ∃ z, Positive L (d+e) z ∧ HEq (cross C P Q (2*d) (2*e) x y) z

/-- Each generator is sent to its fundamental class pushed into the chosen
ambient pair. Indices can be all integral subvarieties of dimension d. -/
structure Component (T : Pair.{0}) (d : ℕ) where
  scheme : Variety
  dim : IntegralDim scheme d
  pair : Pair.{0}
  model : Model scheme pair
  inclusion : pair ⟶ T

def cycles : Prop :=
  ∀ (T : Pair.{0}) (d : ℕ) (I : Type) (F : I → Component T d),
  ∃! cl : (I →₀ ℚ) →ₗ[ℚ] H T (2*d : ℕ),
    ∀ i a, ∃ z, Positive (F i).model d z ∧
      cl (Finsupp.single i a) = a • Betti.push (F i).inclusion (2*d : ℕ) z

def multiplicities : Prop :=
  ∀ (P Q : Pair.{0}) (d e : ℕ) (C : Cross.{0})
    (I J : Type) (x : I → H P (2*d : ℕ)) (y : J → H Q (2*e : ℕ))
    (a : I →₀ ℚ) (b : J →₀ ℚ),
    cross C P Q (2*d) (2*e) (a.sum fun i r => r • x i) (b.sum fun j s => s • y j) =
      a.sum fun i r => b.sum fun j s => (r*s) • cross C P Q (2*d) (2*e) (x i) (y j)

open Supports
/-- The support lost by restriction is B minus A inside K. -/
def restriction : Prop :=
  ∀ (n d : ℕ) (K A B : Set (projectiveSpace base n).left),
    IsClosed K → IsClosed A → IsClosed B → A ⊆ B → B ⊆ K →
    topologicalKrullDim (B \ A : Set _) < (d : WithBot ℕ∞) →
    ∀ h : (algebraicPair K A).subspace ⊆ (algebraicPair K B).subspace,
    Function.Bijective (Betti.push (Triple.tripleProjection h) (2*d : ℕ))

end GeoVolumeTwo.Betti.Fundamental
