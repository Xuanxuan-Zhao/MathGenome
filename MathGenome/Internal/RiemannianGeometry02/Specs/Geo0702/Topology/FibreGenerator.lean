import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Cohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.SpheresDisks
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.Orientation

noncomputable section

open CategoryTheory CategoryTheory.Limits
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks

namespace Geo0702.FibreGenerator.Spec


variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Positive barycentric coordinates of the origin, with coordinate zero implicit. -/
structure InteriorWeights (d : ℕ) where
  tail : Fin d → ℝ
  pos : ∀ i, 0 < tail i
  sum_lt : ∑ i, tail i < 1

abbrev fibrePair (V : Type) [TopologicalSpace V] [Zero V] : Pair :=
  Geo0702.Cohomology.Spec.pair V {x | x ≠ 0}

def linearPairMap (e : V ≃ₗ[ℝ] W) : fibrePair V ⟶ fibrePair W where
  map := TopCat.ofHom ⟨e, e.toContinuousLinearEquiv.continuous⟩
  mapsTo := fun _ hx h => hx (e.injective (h.trans e.map_zero.symm))

/-- An enclosing affine simplex, specified by the ordered edges from vertex zero
and the barycentric coordinates of zero. Its vertices are
`-b.equivFun.symm a.tail` followed by its translates by the ordered basis vectors. -/
def enclosingSimplex {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (a : InteriorWeights d) :
    simplexPair d ⟶ fibrePair V where
  map := TopCat.ofHom
    ⟨fun x => b.equivFun.symm (fun i => x.weights i.succ - a.tail i),
      b.equivFun.symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i => (Convexity.StdSimplex.continuous_weights_apply ℝ i.succ).sub
          continuous_const)⟩
  mapsTo := by
    intro x hx h
    change b.equivFun.symm (fun i => x.weights i.succ - a.tail i) = 0 at h
    have hz := b.equivFun.symm.injective (h.trans b.equivFun.symm.map_zero.symm)
    have ht (i : Fin d) : x.weights i.succ = a.tail i := sub_eq_zero.mp (congrFun hz i)
    have hs : x.weights 0 + ∑ i : Fin d, x.weights i.succ = 1 := by
      rw [← Fin.sum_univ_succ]
      exact (Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl)).symm.trans x.total
    obtain ⟨i, hi⟩ := hx
    have hpos : ∀ i : Fin (d+1), 0 < x.weights i := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp only [ht] at hs
        linarith [a.sum_lt]
      · intro j
        rw [ht j]
        exact a.pos j
    exact (ne_of_gt (hpos i)) hi

abbrev FibreCohomology (R : Type) [CommRing R] (V : Type)
    [TopologicalSpace V] [Zero V] (j : ℤ) :=
  Geo0702.Cohomology.Spec.Relative R (fibrePair V) j

variable (R : Type) [CommRing R]

/-- Evaluate on the image of the ordered relative simplex, with coefficient one. -/
def EvaluatesTo {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (a : InteriorWeights d)
    (c : FibreCohomology R V d) (r : R) : Prop :=
  ∃ hz : (ordinary R R (simplexPair d)).d (d : ℤ) ((d : ℤ) - 1)
      (relativeAffineChain R R d 1) = 0,
    Geo0702.Cohomology.Spec.relativeEval R (fibrePair V) d c
      ((relativeHomologyFunctor R R (d : ℤ)).map (enclosingSimplex b a)
        (classOf R _ (d : ℤ) (relativeAffineChain R R d 1) hz)) = r

def IsPositive {d : ℕ} (o : Orientation ℝ V (Fin d)) (c : FibreCohomology R V d) : Prop :=
  ∀ (b : Module.Basis (Fin d) ℝ V), b.orientation = o →
    ∀ a : InteriorWeights d, EvaluatesTo R b a c 1

def localCohomology_type : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (d : ℕ), 0 < d → Module.finrank ℝ V = d →
    ∀ o : Orientation ℝ V (Fin d),
    (∀ j : ℕ, j ≠ d → IsZero (FibreCohomology R V j)) ∧
    ∃! e : FibreCohomology R V d ≃ₗ[R] R,
      ∀ (b : Module.Basis (Fin d) ℝ V), b.orientation = o →
        ∀ (a : InteriorWeights d) (c : FibreCohomology R V d), EvaluatesTo R b a c (e c)

def positivePullback_type : Prop :=
  ∀ (R : Type) [CommRing R]
    (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (d : ℕ) (e : V ≃ₗ[ℝ] W) (o : Orientation ℝ V (Fin d))
    (c : FibreCohomology R W d),
    IsPositive R (Orientation.map (Fin d) e o) c →
    IsPositive R o (Geo0702.Cohomology.Spec.relativePullback R (linearPairMap e) d c)

def intToReal : ℤ →+ ℝ := Int.castAddHom ℝ

def positiveCoefficientChange_type : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (d : ℕ) (o : Orientation ℝ V (Fin d))
    (F : Geo0702.Cohomology.Spec.CoefficientMaps.{0,0} intToReal)
    (c : FibreCohomology ℤ V d), IsPositive ℤ o c →
    IsPositive ℝ o (Geo0702.Cohomology.Spec.relativeCoefficientMap intToReal F (fibrePair V) d c)

def complexLine_type : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R],
    ∃! c : FibreCohomology R ℂ 2,
      ∀ a : InteriorWeights 2, EvaluatesTo R Complex.basisOneI a c 1

end Geo0702.FibreGenerator.Spec
