import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Topology unitInterval

universe u u' v'

namespace KTheoryFoundations.Specs.BoundedComplexLocalization

open BoundedComplexes
open Waldhausen (WaldhausenStructure)
open Waldhausen.ConnectiveSpectrumSpec
open TopologyModelSpec

variable {E : Type u} [Category.{u} E] [Preadditive E]
  {A : Type u'} [Category.{v'} A] [Abelian A] (i : E ⥤ A) [i.Additive]

/-- The full inclusion of ambient acyclic bounded complexes into bounded complexes. -/
def acyclicInclusion : BoundedAcyclic i ⥤ Bounded i where
  obj X := ⟨X.obj, X.property.1, by simp⟩
  map f := ⟨f.hom⟩

variable [HasFiniteBiproducts E] (D : ExactStructureData E)

/-- The four Waldhausen categories use the same admissible cofibrations. The
horizontal arrows are full inclusions and the vertical arrows enlarge the
weak equivalences via the identity on complexes. -/
structure ComplexSquare where
  acyclicIso : WaldhausenStructure (BoundedAcyclic i)
  boundedIso : WaldhausenStructure (Bounded i)
  acyclicQuasiIso : WaldhausenStructure (BoundedAcyclic i)
  boundedQuasiIso : WaldhausenStructure (Bounded i)
  acyclicIso_cof : acyclicIso.cofibrations = cofibrations D
  boundedIso_cof : boundedIso.cofibrations = cofibrations D
  acyclicQuasiIso_cof : acyclicQuasiIso.cofibrations = cofibrations D
  boundedQuasiIso_cof : boundedQuasiIso.cofibrations = cofibrations D
  acyclicIso_weak : acyclicIso.weakEquivalences = v
  boundedIso_weak : boundedIso.weakEquivalences = v
  acyclicQuasiIso_weak : acyclicQuasiIso.weakEquivalences = w
  boundedQuasiIso_weak : boundedQuasiIso.weakEquivalences = w
  top : WaldhausenCat.of acyclicIso ⟶ WaldhausenCat.of boundedIso
  bottom : WaldhausenCat.of acyclicQuasiIso ⟶ WaldhausenCat.of boundedQuasiIso
  left : WaldhausenCat.of acyclicIso ⟶ WaldhausenCat.of acyclicQuasiIso
  right : WaldhausenCat.of boundedIso ⟶ WaldhausenCat.of boundedQuasiIso
  top_functor : top.functor = acyclicInclusion i
  bottom_functor : bottom.functor = acyclicInclusion i
  left_functor : left.functor = 𝟭 _
  right_functor : right.functor = 𝟭 _

variable {i D} [M : RelativeSModels.{u}]

/-- The comparison from the source of the square to its path-space pullback.
The two images have the same endpoint, so the comparison uses a constant path. -/
def squareComparison {P X T Y : TopCat.{u}}
    (a : C(P, X)) (b : C(P, T)) (f : C(X, Y)) (g : C(T, Y))
    (h : ∀ p, f (a p) = g (b p)) :
    C(P, PathPullbackSpec.subspace (TopCat.ofHom f) (TopCat.ofHom g)) :=
  ⟨fun p => ⟨(a p, b p, ContinuousMap.const I (f (a p))), rfl, h p⟩,
    (a.continuous.prodMk (b.continuous.prodMk
      (ContinuousMap.continuous_const'.comp (f.continuous.comp a.continuous)))).subtype_mk _⟩

/-- The map to the homotopy fiber specified by contracting the intermediate
acyclic realization, then applying its inclusion into the target. -/
def fiberComparison {P X T Y : TopCat.{u}}
    (a : C(P, X)) (b : C(P, T)) (f : C(X, Y)) (g : C(T, Y))
    (h : ∀ p, f (a p) = g (b p)) (t₀ : T)
    (H : (ContinuousMap.id T).HomotopyRel (ContinuousMap.const T t₀) {t₀}) :
    C(P, HomotopyFiber f (g t₀)) := by
  let path : C(P × I, Y) := ⟨fun q => g (H (q.2, b q.1)), by fun_prop⟩
  refine ⟨fun p => ⟨(a p, path.curry p), ?_, ?_⟩,
    (a.continuous.prodMk path.curry.continuous).subtype_mk _⟩
  · change g (H (0, b p)) = f (a p)
    rw [H.apply_zero]
    exact (h p).symm
  · change g (H (1, b p)) = g t₀
    rw [H.apply_one]
    rfl

/-- A single square of the prescribed omega spectra induces the localization
square in all degrees, with degree zero equal to the Waldhausen K-space.

For a square of spectra the homotopy pushout condition is equivalently the
homotopy pullback condition. The latter is tested at every level of these
omega spectra. The lower left spectrum has contractible levels, so this is
the stable cofiber comparison for the top map. -/
def LocalizationSquare (Q : ComplexSquare i D) (S : WaldhausenSpectrumStructure.{u}) : Prop :=
  let a := waldhausenSpectrumMap S Q.top
  let b := waldhausenSpectrumMap S Q.left
  let f := waldhausenSpectrumMap S Q.right
  let g := waldhausenSpectrumMap S Q.bottom
  ∃ eq : a ≫ f = b ≫ g,
    (∀ r, ContractibleSpace (spectrumSpace (WaldhausenCat.of Q.acyclicQuasiIso) r)) ∧
    (∀ r, IsWeakEquivalence (squareComparison (a.level r).map (b.level r).map
      (f.level r).map (g.level r).map (fun p => by
        exact congrArg (fun k => (OmegaSpectrum.Hom.level k r).map p) eq))) ∧
    ∃ H : (ContinuousMap.id _).HomotopyRel
        (ContinuousMap.const _ (spectrumBasepoint (WaldhausenCat.of Q.acyclicQuasiIso) 0))
        {spectrumBasepoint (WaldhausenCat.of Q.acyclicQuasiIso) 0},
      IsWeakEquivalence (fiberComparison (a.level 0).map (b.level 0).map
        (f.level 0).map (g.level 0).map
        (fun p => congrArg (fun k => (OmegaSpectrum.Hom.level k 0).map p) eq) _ H)

/-- Bounded-complex localization under the exact-embedding hypotheses of C10. -/
def Statement : Prop :=
  ∃ M : RelativeSModels.{u}, letI := M
    ∃ S : WaldhausenSpectrumStructure.{u},
      (∀ C : WaldhausenCat.{u}, ∀ r : ℕ,
        PathConnectedSpace (spectrumSpace C (r + 1)) ∧
        ∀ d, d < r → Subsingleton (PiSucc d (spectrumBasepoint C (r + 1)))) ∧
      ∀ {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
        {A : Type u'} [Category.{v'} A] [Abelian A]
        {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i),
        letI := h.additive
        ∃ Q : ComplexSquare i D, LocalizationSquare Q S

end KTheoryFoundations.Specs.BoundedComplexLocalization
