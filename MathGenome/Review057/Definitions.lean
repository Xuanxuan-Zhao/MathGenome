import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Evolution.HilbertTriple
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialJacobi
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Two additive interfaces for D16 §361 and P2-02 §125.
The original integral equality and the original nonzero-field predicate
remain available to consumers with their previous types and values.
-/

set_option autoImplicit false
noncomputable section
universe u v w

namespace ExpandedFA.Evolution
open MeasureTheory UniformSpace
open scoped ENNReal

namespace CompletionSpec

/-- Keep local integrability in E. Only the two integrals move to its completion. -/
def derivativeValue : HilbertTripleSpec.DerivativeExpected.{w} := fun {E} _ _ T u g =>
  let ι : E →ₗᵢ[ℝ] Completion E := Completion.toComplₗᵢ
  LocallyIntegrableOn u (Set.Ioo 0 T) ∧ LocallyIntegrableOn g (Set.Ioo 0 T) ∧
    ∀ φ : ℝ → ℝ, IsTimeTest T φ →
      (∫ t, deriv φ t • ι (u t) ∂timeMeasure T) =
        -(∫ t, φ t • ι (g t) ∂timeMeasure T)

/-- The graph has two E-valued coordinates, even for an incomplete E. -/
abbrev sobolevValue : HilbertTripleSpec.SobolevExpected.{w} := fun E _ _ p _ T =>
  {z : TimeLp E p T × TimeLp E p T // derivativeValue T (z.1 : ℝ → E) (z.2 : ℝ → E)}

def NormExpected := ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℝ), sobolevValue E p T → ℝ

def normValue : NormExpected.{w} := fun _ _ _ z => ‖z.val.1‖ + ‖z.val.2‖

def TestIntegrabilityExpected : Prop := ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (u g : ℝ → E), derivativeValue T u g → ∀ φ, IsTimeTest T φ →
    Integrable (fun t => deriv φ t • u t) (timeMeasure T) ∧
    Integrable (fun t => φ t • g t) (timeMeasure T)

def CongrExpected : Prop := ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (u u' g g' : ℝ → E), u =ᵐ[timeMeasure T] u' → g =ᵐ[timeMeasure T] g' →
    (derivativeValue T u g ↔ derivativeValue T u' g')

def UniqueExpected : Prop := ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (u g h : ℝ → E), derivativeValue T u g → derivativeValue T u h →
    g =ᵐ[timeMeasure T] h

def ExtExpected : Prop := ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℝ) (u v : sobolevValue E p T), u.val.1 = v.val.1 → u = v

end CompletionSpec

/-- Distributional time derivative with the test identity in the completion. -/
def HasTimeDerivativeInCompletion : HilbertTripleSpec.DerivativeExpected.{w} :=
  CompletionSpec.derivativeValue

abbrev TimeSobolevInCompletion : HilbertTripleSpec.SobolevExpected.{w} :=
  CompletionSpec.sobolevValue

def timeSobolevInCompletionNorm : CompletionSpec.NormExpected.{w} :=
  CompletionSpec.normValue

section Time
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem local_toCompletion {T : ℝ} {f : ℝ → E}
    (hf : LocallyIntegrableOn f (Set.Ioo 0 T)) :
    LocallyIntegrableOn (fun t => (Completion.toComplₗᵢ : E →ₗᵢ[ℝ] Completion E) (f t))
      (Set.Ioo 0 T) := by
  intro x hx
  obtain ⟨s, hs, hi⟩ := hf x hx
  exact ⟨s, hs, (Completion.toComplL : E →L[ℝ] Completion E).integrable_comp hi⟩

/-- Both completed test integrals are genuine Bochner integrals by the original
test-integrability theorem, now applied in a Banach space. -/
theorem hasTimeDerivativeInCompletion_map (T : ℝ) (u g : ℝ → E)
    (hd : HasTimeDerivativeInCompletion T u g) :
    let ι : E →ₗᵢ[ℝ] Completion E := Completion.toComplₗᵢ
    HasTimeDerivative T (fun t => ι (u t)) (fun t => ι (g t)) :=
  ⟨local_toCompletion hd.1, local_toCompletion hd.2.1, hd.2.2⟩

/-- On complete targets, reflection of the integral equation follows by injectivity. -/
theorem hasTimeDerivativeInCompletion_iff [CompleteSpace E] (T : ℝ) (u g : ℝ → E) :
    HasTimeDerivativeInCompletion T u g ↔ HasTimeDerivative T u g := by
  let ι : E →ₗᵢ[ℝ] Completion E := Completion.toComplₗᵢ
  have hmap (f : ℝ → E) (ψ : ℝ → ℝ) :
      (∫ t, ψ t • ι (f t) ∂timeMeasure T) = ι (∫ t, ψ t • f t ∂timeMeasure T) := by
    simpa only [map_smul] using ι.integral_comp_comm
      (μ := timeMeasure T) (fun t => ψ t • f t)
  constructor
  · intro hd
    refine ⟨hd.1, hd.2.1, ?_⟩
    intro φ hφ
    change (∫ t, deriv φ t • u t ∂timeMeasure T) = -(∫ t, φ t • g t ∂timeMeasure T)
    apply ι.injective
    rw [map_neg, ← hmap u (deriv φ), ← hmap g φ]
    exact hd.2.2 φ hφ
  · intro hd
    refine ⟨hd.1, hd.2.1, ?_⟩
    intro φ hφ
    change (∫ t, deriv φ t • ι (u t) ∂timeMeasure T) = -(∫ t, φ t • ι (g t) ∂timeMeasure T)
    rw [hmap, hmap, ← map_neg]
    exact congrArg ι (hd.2.2 φ hφ)

/-- The old integral equation degenerates precisely as indicated here in the
incomplete case. It still records the two local integrability conditions. -/
theorem hasTimeDerivative_iff_of_not_complete (hE : ¬ CompleteSpace E)
    (T : ℝ) (u g : ℝ → E) :
    HasTimeDerivative T u g ↔
      LocallyIntegrableOn u (Set.Ioo 0 T) ∧ LocallyIntegrableOn g (Set.Ioo 0 T) := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  intro φ _
  rw [integral_of_not_completeSpace hE, integral_of_not_completeSpace hE, neg_zero]

/-- Forgetting the stronger condition always works. Only the complete case
admits the unrestricted converse. -/
theorem hasTimeDerivativeInCompletion_to_raw (T : ℝ) (u g : ℝ → E)
    (hd : HasTimeDerivativeInCompletion T u g) : HasTimeDerivative T u g := by
  by_cases hE : CompleteSpace E
  · exact (hasTimeDerivativeInCompletion_iff T u g).mp hd
  · exact (hasTimeDerivative_iff_of_not_complete hE T u g).mpr ⟨hd.1, hd.2.1⟩

theorem hasTimeDerivativeInCompletion_test_integrable (T : ℝ) (u g : ℝ → E)
    (hd : HasTimeDerivativeInCompletion T u g) (φ : ℝ → ℝ) (hφ : IsTimeTest T φ) :
    Integrable (fun t => deriv φ t • u t) (timeMeasure T) ∧
      Integrable (fun t => φ t • g t) (timeMeasure T) :=
  hasTimeDerivative_test_integrable T u g (hasTimeDerivativeInCompletion_to_raw T u g hd) φ hφ

theorem hasTimeDerivativeInCompletion_congr (T : ℝ) (u u' g g' : ℝ → E)
    (hu : u =ᵐ[timeMeasure T] u') (hg : g =ᵐ[timeMeasure T] g') :
    HasTimeDerivativeInCompletion T u g ↔ HasTimeDerivativeInCompletion T u' g' := by
  let ι : E →ₗᵢ[ℝ] Completion E := Completion.toComplₗᵢ
  have h := hasTimeDerivative_congr T (fun t => ι (u t)) (fun t => ι (u' t))
    (fun t => ι (g t)) (fun t => ι (g' t))
    (hu.mono fun _ ht => congrArg ι ht) (hg.mono fun _ ht => congrArg ι ht)
  exact ⟨fun hd => ⟨hd.1.congr hu, hd.2.1.congr hg,
      (h.mp (hasTimeDerivativeInCompletion_map T u g hd)).2.2⟩,
    fun hd => ⟨hd.1.congr hu.symm, hd.2.1.congr hg.symm,
      (h.mpr (hasTimeDerivativeInCompletion_map T u' g' hd)).2.2⟩⟩

theorem hasTimeDerivativeInCompletion_unique : CompletionSpec.UniqueExpected.{w} := by
  intro E _ _ T u g h hg hh
  let ι : E →ₗᵢ[ℝ] Completion E := Completion.toComplₗᵢ
  have he := hasTimeDerivative_unique T (fun t => ι (u t)) (fun t => ι (g t))
    (fun t => ι (h t)) (hasTimeDerivativeInCompletion_map T u g hg)
      (hasTimeDerivativeInCompletion_map T u h hh)
  exact he.mono fun _ ht => ι.injective ht

theorem timeSobolevInCompletion_ext : CompletionSpec.ExtExpected.{w} := by
  intro E _ _ p _ T u v hu
  apply Subtype.ext
  apply Prod.ext hu
  apply Lp.ext
  have hd := u.property
  rw [hu] at hd
  exact hasTimeDerivativeInCompletion_unique T _ _ _ hd v.property

/-- The Banach-space comparison preserves both Lp classes literally. -/
def timeSobolevInCompletionEquiv [CompleteSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℝ) :
    TimeSobolevInCompletion E p T ≃ TimeSobolev E p T where
  toFun z := ⟨z.val, (hasTimeDerivativeInCompletion_iff T _ _).mp z.property⟩
  invFun z := ⟨z.val, (hasTimeDerivativeInCompletion_iff T _ _).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem timeSobolevInCompletionEquiv_norm [CompleteSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ℝ) (z : TimeSobolevInCompletion E p T) :
    timeSobolevNorm p T (timeSobolevInCompletionEquiv p T z) =
      timeSobolevInCompletionNorm p T z := rfl

/-- Regression on every positive interval, in particular T = 1. -/
theorem incomplete_timeDerivative_counterexample (hE : ¬ CompleteSpace E)
    (T : ℝ) (hT : 0 < T) (e : E) (he : e ≠ 0) :
    HasTimeDerivative T (fun _ => (0 : E)) (fun _ => e) ∧
      ¬ HasTimeDerivativeInCompletion T (fun _ => (0 : E)) (fun _ => e) := by
  refine ⟨(hasTimeDerivative_iff_of_not_complete hE T _ _).mpr
    ⟨locallyIntegrableOn_const _, locallyIntegrableOn_const _⟩, ?_⟩
  intro hd
  have hz : HasTimeDerivativeInCompletion T (fun _ => (0 : E)) (fun _ => (0 : E)) := by
    refine ⟨locallyIntegrableOn_const _, locallyIntegrableOn_const _, ?_⟩
    intro φ _
    simp
  have heq := hasTimeDerivativeInCompletion_unique T _ _ _ hd hz
  have : NeZero (timeMeasure T) := by
    constructor
    change volume.restrict (Set.Ioo (0 : ℝ) T) ≠ 0
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hT).ne'
  obtain ⟨_, h⟩ := heq.exists
  exact he h

end Time

section Triple
variable {V : Type u} {H : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem hasTripleTimeDerivative_iff_inCompletion (j : HilbertTriple V H) (T : ℝ)
    (u : TimeLp V 2 T) (g : TimeLp (StrongDual ℝ V) 2 T) :
    HasTripleTimeDerivative j T u g ↔
      HasTimeDerivativeInCompletion T (fun t => intoDual j (u t)) g :=
  (hasTimeDerivativeInCompletion_iff T (fun t => intoDual j (u t)) g).symm

/-- The composite estimate in §361 follows from the two individual bounds. -/
theorem intoDual_norm_le (j : HilbertTriple V H) (v : V) :
    ‖intoDual j v‖ ≤ ‖j.embedding‖ ^ 2 * ‖v‖ := by
  have h := triple_norm_bounds j v (j.embedding v) 0
  rw [sq, mul_assoc]
  exact h.2.1.trans (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _))

end Triple
end ExpandedFA.Evolution

section Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
  P202.ConnectionData P202.MetricData P202.CurveConnectionData
  P202.LeviCivitaData P202.GeodesicData P202.CurvatureData P202.JacobiData
  P202.ExponentialData P202.ExponentialJacobiData
open scoped SmoothManifolds.BoundaryConeData

namespace P202Specs.Geometry.StrictConjugacy

def PredicateExpected := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M), Connection (tangentBundle S) → CurvatureTensor S →
    (I : D13Unified.OpenTimeInterval) → (ℝ → Phase S) → I.carrier → I.carrier → Prop

/-- Distinctness is a condition on parameters, even when the geodesic returns
to the same point of the manifold. -/
def predicateValue : PredicateExpected.{u} := fun S C R I q a b =>
  a ≠ b ∧ ∃ J ∈ EndpointFields S C R I q a b, J ≠ 0

def MultiplicityExpected : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q → ∀ a b : I.carrier,
        FiniteDimensional ℝ (endpointSpace S C R I q a b) ∧
        (predicateValue S C R I q a b ↔ a ≠ b ∧ 0 < multiplicity S C R I q a b)

def SingularityExpected : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
      (p : M) (v : TangentSpace S p) (t : ℝ), 0 < t →
      ∀ ht : t ∈ (F.interval ⟨p, v⟩).carrier,
        predicateValue S C R (F.interval ⟨p, v⟩) (F.curve ⟨p, v⟩)
          ⟨0, (hF ⟨p, v⟩).1⟩ ⟨t, ht⟩ ↔
          ¬ Function.Bijective (fiberDifferential S F p (t • v))

end P202Specs.Geometry.StrictConjugacy

namespace P202.ExponentialJacobiData

/-- Conjugate parameters on the specified geodesic, with the diagonal excluded. -/
def StrictConjugateAlong : P202Specs.Geometry.StrictConjugacy.PredicateExpected.{u} :=
  P202Specs.Geometry.StrictConjugacy.predicateValue

end P202.ExponentialJacobiData

namespace P202.Geometry.ExponentialJacobi
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  (S : SmoothManifold n .euclidean M)
  (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
  (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)

theorem strict_conjugate_iff_of_ne (a b : I.carrier) (hab : a ≠ b) :
    StrictConjugateAlong S C R I q a b ↔ ConjugateAlong S C R I q a b :=
  ⟨fun h => h.2, fun h => ⟨hab, h⟩⟩

theorem not_strict_conjugate_self (a : I.carrier) :
    ¬ StrictConjugateAlong S C R I q a a :=
  fun h => h.1 rfl

theorem strict_conjugate_iff_of_pos (h0 : 0 ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (htI : t ∈ I.carrier) :
    StrictConjugateAlong S C R I q ⟨0, h0⟩ ⟨t, htI⟩ ↔
      ConjugateAlong S C R I q ⟨0, h0⟩ ⟨t, htI⟩ :=
  strict_conjugate_iff_of_ne S C R I q _ _ (fun h => ht.ne (congrArg Subtype.val h))

/-- Finiteness includes the single-vanishing space. Only the criterion for
geometric conjugacy needs the distinctness clause. -/
theorem strict_multiplicity_finite : P202Specs.Geometry.StrictConjugacy.MultiplicityExpected.{u} := by
  intro n M _ S g C hC R hR I q hq a b
  obtain ⟨hfin, hiff⟩ := multiplicity_finite S g C hC R hR I q hq a b
  exact ⟨hfin, and_congr Iff.rfl hiff⟩

theorem strict_conjugacy_singularity : P202Specs.Geometry.StrictConjugacy.SingularityExpected.{u} := by
  intro n M _ S g C hC R hR F hF p v t ht htI
  exact (strict_conjugate_iff_of_pos S C R (F.interval ⟨p, v⟩) (F.curve ⟨p, v⟩)
    (hF ⟨p, v⟩).1 t ht htI).trans (conjugacy_singularity S g C hC R hR F hF p v t ht htI)

/-- The line example J(t) = (t-a)e₁ extends to every nonconstant geodesic
by replacing e₁ with the velocity. This witness vanishes exactly once on I. -/
theorem single_zero_affine_field (hR : RepresentsCurvature C R)
    (hq : IsGeodesicOn S C I.carrier q) (hn : NonconstantOn I.carrier q) (a : I.carrier) :
    let J : RestrictedField S I q := fun t => (t.val - a.val) • (q t.val).2
    IsJacobiSection S C R I q J ∧ J ≠ 0 ∧ ∀ t : I.carrier, J t = 0 ↔ t = a := by
  let J : RestrictedField S I q := fun t => (t.val - a.val) • (q t.val).2
  have hz (t : I.carrier) : J t = 0 ↔ t = a := by
    have hv := JacobiIVP.velocity_ne_zero C I q hq hn t.val t.property
    change (t.val - a.val) • (q t.val).2 = 0 ↔ t = a
    rw [smul_eq_zero, or_iff_left hv, sub_eq_zero]
    exact ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩
  refine ⟨⟨fun t => (t - a.val) • (q t).2, ?_, fun _ => rfl⟩, ?_, hz⟩
  · simpa only [one_mul, sub_eq_add_neg, add_comm] using
      JacobiIVP.affine_velocity S C R hR I.carrier q hq (-a.val) 1
  · intro heq
    have hall (t : I.carrier) : t = a := (hz t).mp (congrFun heq t)
    obtain ⟨s, hs, t, ht, hst⟩ := hn
    have he : s = t := congrArg Subtype.val ((hall ⟨s, hs⟩).trans (hall ⟨t, ht⟩).symm)
    exact hst (congrArg (fun r => (q r).1) he)

theorem conjugacy_diagonal_counterexample (hR : RepresentsCurvature C R)
    (hq : IsGeodesicOn S C I.carrier q) (hn : NonconstantOn I.carrier q) (a : I.carrier) :
    ConjugateAlong S C R I q a a ∧ ¬ StrictConjugateAlong S C R I q a a := by
  obtain ⟨hJ, hne, hz⟩ := single_zero_affine_field S C R I q hR hq hn a
  exact ⟨⟨_, ⟨hJ, (hz a).mpr rfl, (hz a).mpr rfl⟩, hne⟩, not_strict_conjugate_self S C R I q a⟩

end P202.Geometry.ExponentialJacobi
end Geometry
end
