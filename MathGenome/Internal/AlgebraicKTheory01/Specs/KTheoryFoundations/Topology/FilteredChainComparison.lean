import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.ChainLongExactSequence
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SingularChains
import Mathlib.Algebra.Category.ModuleCat.Projective

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.ChainLES

universe u v

namespace KTheoryFoundations.FilteredChainComparisonSpec

variable {R : Type u} [Ring R]

/-- An exhaustive increasing filtration, with stages numbered starting with the zero stage. -/
structure Filtration (K : ChainComplex (ModuleCat.{v} R) ℤ) where
  stage : ℕ → ChainComplex (ModuleCat.{v} R) ℤ
  step : ∀ n, stage n ⟶ stage (n + 1)
  incl : ∀ n, stage n ⟶ K
  step_incl : ∀ n, step n ≫ incl (n + 1) = incl n
  step_injective : ∀ n i, Function.Injective ((step n).f i)
  incl_injective : ∀ n i, Function.Injective ((incl n).f i)
  exhaustive : ∀ (i : ℤ) (x : K.X i), ∃ (n : ℕ) (y : (stage n).X i), (incl n).f i y = x
  zero_stage : ∀ i, IsZero ((stage 0).X i)
  negative : ∀ i : ℤ, i < 0 → IsZero (K.X i)

namespace Filtration

variable {K : ChainComplex (ModuleCat.{v} R) ℤ} (A : Filtration K)

noncomputable abbrev sequence (n : ℕ) : ShortComplex (ChainComplex (ModuleCat.{v} R) ℤ) :=
  ShortComplex.mk (A.step n) (cokernel.π (A.step n)) (cokernel.condition (A.step n))

noncomputable abbrev layer (n : ℕ) := (A.sequence n).X₃

noncomputable abbrev cell (n : ℕ) := (A.layer n).homology (n : ℤ)

theorem sequence_exact (n : ℕ) : DegreewiseShortExact (A.sequence n) := by
  have : Mono (A.step n) := mono_of_mono_f _ fun i =>
    (ModuleCat.mono_iff_injective _).2 (A.step_injective n i)
  apply (shortExact_iff_degreewise_shortExact _).mp
  exact { exact := ShortComplex.cokernelSequence_exact (A.step n)
          mono_f := inferInstanceAs (Mono (A.step n))
          epi_g := inferInstanceAs (Epi (ShortComplex.cokernelSequence (A.step n)).g) }

/-- The positive connecting morphism in the sequence of successive stages. -/
noncomputable def delta (n : ℕ) : A.cell (n + 1) ⟶ (A.stage (n + 1)).homology (n : ℤ) :=
  connecting (A.sequence_exact (n + 1)) ((n + 1 : ℕ) : ℤ) (n : ℤ) (by simp)

/-- The cellular differential is the connecting morphism followed by the layer projection. -/
noncomputable def boundary (n : ℕ) : A.cell (n + 1) ⟶ A.cell n :=
  A.delta n ≫ homologyMap (A.sequence n).g (n : ℤ)

theorem boundary_sq (n : ℕ) : A.boundary (n + 1) ≫ A.boundary n = 0 := by
  have hz : homologyMap (A.sequence (n + 1)).g ((n + 1 : ℕ) : ℤ) ≫ A.delta n = 0 :=
    (shortExact_of_degreewise_shortExact _ (A.sequence_exact (n + 1))).comp_δ _ _ _
  simp only [boundary, Category.assoc]
  rw [← Category.assoc (homologyMap (A.sequence (n + 1)).g _), hz, zero_comp, comp_zero]

noncomputable def cellular : ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of A.cell A.boundary A.boundary_sq

abbrev degrees := P202Specs.SingularChains.degreeEmbedding 0

noncomputable abbrev cellularInt : ChainComplex (ModuleCat.{v} R) ℤ := A.cellular.extend degrees

/-- The comparison between nonnegative integer degrees and the original natural degrees. -/
noncomputable abbrev degreeIso (n : ℕ) : A.cellularInt.X (n : ℤ) ≅ A.cell n :=
  A.cellular.extendXIso degrees (i := n) (by change (0 : ℤ) + n = n; simp)

theorem cellularInt_negative (i : ℤ) (hi : i < 0) : IsZero (A.cellularInt.X i) :=
  A.cellular.isZero_extend_X degrees i (fun n hn => by
    change (0 : ℤ) + n = i at hn
    omega)

theorem cellularInt_d (n : ℕ) :
    A.cellularInt.d ((n + 1 : ℕ) : ℤ) (n : ℤ) =
      (A.degreeIso (n + 1)).hom ≫ A.boundary n ≫ (A.degreeIso n).inv := by
  rw [A.cellular.extend_d_eq degrees
    (show degrees.f (n + 1) = ((n + 1 : ℕ) : ℤ) by change (0 : ℤ) + _ = _; simp)
    (show degrees.f n = (n : ℤ) by change (0 : ℤ) + _ = _; simp)]
  rw [show A.cellular.d (n + 1) n = A.boundary n from ChainComplex.of_d _ _ n]
  with_unfolding_all rfl

end Filtration

/-- A quasi-isomorphism with filtered lifts representing the prescribed cellular classes. -/
def Comparison : Prop :=
  ∀ {R : Type u} [Ring R] {K : ChainComplex (ModuleCat.{v} R) ℤ} (A : Filtration K),
    (∀ (n : ℕ) (j : ℤ), j ≠ (n : ℤ) → IsZero ((A.layer n).homology j)) →
    (∀ n : ℕ, Module.Projective R (A.cell n)) →
    ∃ f : A.cellularInt ⟶ K,
      (∀ n : ℕ, ∃ lift : A.cell n ⟶ (A.stage (n + 1)).X (n : ℤ),
        f.f (n : ℤ) = (A.degreeIso n).hom ≫ lift ≫ (A.incl (n + 1)).f (n : ℤ) ∧
        ∃ z : A.cell n ⟶ (A.layer n).cycles (n : ℤ),
          z ≫ (A.layer n).iCycles (n : ℤ) = lift ≫ (A.sequence n).g.f (n : ℤ) ∧
          z ≫ (A.layer n).homologyπ (n : ℤ) = 𝟙 _) ∧ QuasiIso f

end KTheoryFoundations.FilteredChainComparisonSpec
