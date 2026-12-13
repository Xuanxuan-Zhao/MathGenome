import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiChains
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiTriangulation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
open CategoryTheory P202Specs P202Specs.RelativeSingularChains
open scoped OnePoint
namespace GeoVolumeTwo.Betti.Supports

/-- Reduced singular homology in the based relative model, including degree zero. -/
def based (T : Type) [TopologicalSpace T] : Pair :=
  ⟨TopCat.of (OnePoint T), {∞}⟩

abbrev LF (T : Type) [TopologicalSpace T] (j : ℤ) := H (based T) j

def induced {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
    (f : T → U) (h : Continuous (OnePoint.map f)) : based T ⟶ based U :=
  ⟨TopCat.ofHom ⟨_, h⟩, by rintro _ rfl; exact rfl⟩

def functorial : Prop :=
  (∀ {T U : Type} [TopologicalSpace T] [TopologicalSpace U] (f : T → U),
    IsProperMap f → Continuous (OnePoint.map f)) ∧
  (∀ (T : Type) [TopologicalSpace T] (h : Continuous (OnePoint.map (@id T))) (j : ℤ),
    push (induced id h) j = LinearMap.id) ∧
  (∀ {T U V : Type} [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace V]
    (f : T → U) (g : U → V) (h : Continuous (OnePoint.map f))
    (k : Continuous (OnePoint.map g)) (l : Continuous (OnePoint.map (g ∘ f))) (j : ℤ),
    push (induced (g ∘ f) l) j = (push (induced g k) j).comp (push (induced f h) j))

/-- Every presentation maps canonically to the same based model. -/
def comparison : Prop :=
  ∀ (P : Pair.{0}) [CompactSpace P.space] [T2Space P.space], Polyhedral P →
    ∀ (T : Type) [TopologicalSpace T] (e : (P.subspaceᶜ : Set P.space) ≃ₜ T),
      ∃ q : P ⟶ based T, (∀ x : (P.subspaceᶜ : Set P.space),
        q.map x.val = OnePoint.some (e x)) ∧
        ∀ j : ℕ, IsIso ((relativeHomologyFunctor ℚ ℚ j).map q)

open P202Specs.RelativeFundamentalClass.Triple P202Specs.ChainLES
/-- A ⊆ B ⊆ M models the support B minus A, the total M minus A and the
open complement M minus B. The second arrow is enlargement of the boundary. -/
def localization : Prop :=
  ∀ (M : Type) [TopologicalSpace M] (A B : Set M) (h : A ⊆ B),
    ∃ s : DegreewiseShortExact (tripleSequence (SingularChains.ordinaryFunctor ℚ ℚ) h),
      ∀ i : ℤ, (segment s (i+1) i (by simp)).Exact

open BettiTriangulation Analytification
def algebraicPair {n : ℕ} (K B : Set (projectiveSpace base n).left) : Pair :=
  ⟨TopCat.of (locus K), Subtype.val ⁻¹' locus B⟩

def algebraic : Prop :=
  ∀ (n : ℕ) (K B : Set (projectiveSpace base n).left),
    IsLocallyClosed K → IsCompact (locus K) → IsLocallyClosed B →
    IsClosed (algebraicPair K B).subspace →
    Polyhedral (algebraicPair K B) ∧
    ∀ d : ℕ, IsLocallyClosed (K \ B) → topologicalKrullDim (K \ B : Set _) ≤ d →
      ∀ j : ℕ, 2*d < j → Subsingleton (H (algebraicPair K B) j)

end GeoVolumeTwo.Betti.Supports
