import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.RelativeCofibrations
import Mathlib.CategoryTheory.Pi.Basic

noncomputable section

open CategoryTheory
open scoped unitInterval
open KTheoryFoundations.TopologyModelSpec
open KTheoryFoundations.Waldhausen.SConstructionSpec

universe u

namespace KTheoryFoundations.Waldhausen.FlagAdditivitySpec
set_option maxHeartbeats 400000
set_option linter.checkUnivs false

open Classical

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact
local notation "ExactFunctor" => _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor
local notation "ExactSequence" =>
  _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

/-- The `t`th successive quotient is the interval from `t` to `t+1`. -/
def successiveInterval {n : ℕ} (t : Fin n) : Ar n :=
  interval t.castSucc t.succ (Nat.le_succ _)

def successiveQuotients (W : WaldhausenStructure C) (n : ℕ) : S W n ⥤ (Fin n → C) :=
  Functor.pi' fun t => RelativeCofibrationSpec.eval W (successiveInterval t)

def familyProjection (C : Type u) [Category.{u} C] {n : ℕ} (t : Fin n) :
    (Fin n → C) ⥤ C :=
  CategoryTheory.Pi.eval (fun _ : Fin n => C) t

/-- The consecutive quotient functors jointly preserve all the Waldhausen data. -/
def QuotientFunctorExact : Prop :=
  ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W n)) (V : WaldhausenStructure (Fin n → C)),
    RelativeCofibrationSpec.IsRelativeStructure W n U →
    RelativeCofibrationSpec.pointwiseFamily W n V →
    Exact U V (successiveQuotients W n)

lemma successiveQuotients_zero (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W n)) (V : WaldhausenStructure (Fin n → C))
    (hU : RelativeCofibrationSpec.IsRelativeStructure W n U)
    (hV : RelativeCofibrationSpec.pointwiseFamily W n V) :
    (successiveQuotients W n).obj U.zero = V.zero := by
  rw [hU.1, hV.1]
  rfl

/-- Connects the family model to the actual product of the unlooped realizations. -/
def RealizationOfFamily : Prop :=
  ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ)
    (V : WaldhausenStructure (Fin n → C)),
    RelativeCofibrationSpec.pointwiseFamily W n V →
    ∃ (h : ∀ i : Fin n, Exact V W (familyProjection C i))
      (h₀ : ∀ i : Fin n, (familyProjection C i).obj V.zero = W.zero)
      (e : realizedS V ≃ₜ kification (TopCat.of (Fin n → realizedS W))),
      ∀ (x : realizedS V) (i : Fin n),
        e x i = (realizedMapStrict V W (familyProjection C i) (h i) (h₀ i)).map x

/-- The loop space of the family realization, with its actual projections and
the compactly generated topology on both mapping space models. -/
def KSpaceOfFamily : Prop :=
  ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ)
    (V : WaldhausenStructure (Fin n → C)),
    RelativeCofibrationSpec.pointwiseFamily W n V →
    ∃ (h : ∀ i : Fin n, Exact V W (familyProjection C i))
      (h₀ : ∀ i : Fin n, (familyProjection C i).obj V.zero = W.zero)
      (e : kification (TopCat.of (KSpace V)) ≃ₜ
        kification (TopCat.of (Fin n → KSpace W))),
      ∀ (x : KSpace V) (i : Fin n),
        e x i = (KMapStrict V W (familyProjection C i) (h i) (h₀ i)).map x

/-- The forward map is a weak equivalence and the indicated maps are based inverses. -/
def IsBasedComparison {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (q : BasedMap x y) (s : BasedMap y x) : Prop :=
  IsWeakEquivalence q.map ∧
    (s.map.comp q.map).HomotopicRel (ContinuousMap.id X) {x} ∧
    (q.map.comp s.map).HomotopicRel (ContinuousMap.id Y) {y}

/-- The comparison uses the strict consecutive-quotient map and the actual chosen
coproduct split flag. Both composites are homotopic to the corresponding identity. -/
def RealizedFlagAdditivity : Prop :=
  ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W n)) (V : WaldhausenStructure (Fin n → C))
    (hU : RelativeCofibrationSpec.IsRelativeStructure W n U)
    (hV : RelativeCofibrationSpec.pointwiseFamily W n V)
    (hQ : Exact U V (successiveQuotients W n))
    (F : (Fin n → C) ⥤ S W n) (hF : Exact V U F),
    RelativeCofibrationSpec.SplitFlagData W n F →
    IsBasedComparison
      (realizedMapStrict U V (successiveQuotients W n) hQ
        (successiveQuotients_zero W n U V hU hV))
      (realizedMapStrict V U (F ⋙ normalizeZeros U)
        (exactComposite hF (normalize_isExact U)) (by
          change normalizedObj U (F.obj V.zero) = U.zero
          exact ite_eq_left hF.1))

/-- On K-spaces the same two functors induce homotopy inverse maps. -/
def LoopedFlagAdditivity : Prop :=
  ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W n)) (V : WaldhausenStructure (Fin n → C))
    (hU : RelativeCofibrationSpec.IsRelativeStructure W n U)
    (hV : RelativeCofibrationSpec.pointwiseFamily W n V)
    (hQ : Exact U V (successiveQuotients W n))
    (F : (Fin n → C) ⥤ S W n) (hF : Exact V U F),
    RelativeCofibrationSpec.SplitFlagData W n F →
    IsBasedComparison
      (KMapStrict U V (successiveQuotients W n) hQ
        (successiveQuotients_zero W n U V hU hV))
      (KMap V U F hF)

/-- Addition on the actual loop space is concatenation of endpoint-fixed paths. -/
def loopSum (W : WaldhausenStructure C) :
    C(KSpace W × KSpace W, KSpace W) :=
  ⟨fun p => p.1.trans p.2, Path.continuous_trans⟩

/-- The homotopy uses the compactly generated loop topology. Its two endpoints
are the actual induced maps on endpoint-fixed paths. -/
def ExactFunctorAdditivity : Prop :=
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    {F₁ F₂ F₃ : ExactFunctor W V} (i : F₁.val ⟶ F₂.val) (p : F₂.val ⟶ F₃.val),
    ExactSequence W V i p →
    let f₁ := (KMap W V F₁.val F₁.property).map
    let f₂ := (KMap W V F₂.val F₂.property).map
    let f₃ := (KMap W V F₃.val F₃.property).map
    let X := kification (TopCat.of (KSpace W))
    let Y := kification (TopCat.of (KSpace V))
    ∃ H : C(I × X, Y),
      (∀ x : X, H (0, x) = f₂ x) ∧
      (∀ x : X, H (1, x) = loopSum V (f₁ x, f₃ x)) ∧
      (∀ t : I, H (t, KBasepoint W) = KBasepoint V)

def successiveIntervalType := type_of% (@successiveInterval)
def successiveQuotientsType := type_of% (@successiveQuotients)
def loopSumType := type_of% (@loopSum)

end KTheoryFoundations.Waldhausen.FlagAdditivitySpec
