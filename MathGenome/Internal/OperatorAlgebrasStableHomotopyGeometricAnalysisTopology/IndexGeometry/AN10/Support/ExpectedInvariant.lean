import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ExpectedInvariant
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositivePowers
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
namespace IndexGeometry.AN10.ExpectedInvariant
open Star.Spec Modular.Spec Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Semigroups.Stone FourVolumeAnalysis.AN09
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open scoped InnerProductSpace
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {Ω : H} {N : StarSubalgebra ℂ M}
  {E : M →ₗ[ℂ] M}

local instance (N : StarSubalgebra ℂ M) (Ω : H) : CompleteSpace (space N Ω) :=
  (LinearMap.range (orbit N Ω)).isClosed_topologicalClosure.completeSpace_coe

/-- Specialization of the algebraic hypotheses to the expectation interface. -/
theorem ofStatePreserving [IsClosed (M : Set (Operator H))]
    (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
    (h : letI : CStarAlgebra M := {}
         Expectation.Spec.StatePreservingExpectation M H ρ N (phi H M Ω) E) :
    preserves N Ω E := by
  letI : CStarAlgebra M := {}
  exact ⟨h.2.1.1, h.2.1.2.2, h.2.2.2.2.2⟩

private lemma sep (h : Setting H M Ω) {x y : M} (he : x.val Ω = y.val Ω) : x = y :=
  Subtype.ext (sub_eq_zero.mp (h.2.2.1 _ (M.sub_mem x.property y.property) (sub_eq_zero.mpr he)))

private lemma memSpace {x : M} (hx : x ∈ N) : x.val Ω ∈ space N Ω :=
  subset_closure (show x.val Ω ∈ LinearMap.range (orbit N Ω) from ⟨⟨x,hx⟩,rfl⟩)

private lemma pair (x y : M) :
    phi H M Ω (star y * x) = ⟪y.val Ω,x.val Ω⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right y.val _ _

private lemma compress {x z : M} (hz : z ∈ N)
    (hp : ∀ y ∈ N, phi H M Ω (star y * z) = phi H M Ω (star y * x)) :
    z.val Ω = projection N Ω (x.val Ω) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (memSpace hz)
  intro w hw
  refine closure_minimal (s := (LinearMap.range (orbit N Ω) : Set H))
    (t := {v | ⟪x.val Ω - z.val Ω,v⟫_ℂ = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) hw
  rintro _ ⟨y,rfl⟩
  change ⟪x.val Ω - z.val Ω,y.val.val Ω⟫_ℂ = 0
  rw [← inner_conj_symm, inner_sub_right, ← pair, ← pair, hp y.val y.property, sub_self, map_zero]

theorem compression (h : preserves N Ω E) (x : M) :
    (E x).val Ω = projection N Ω (x.val Ω) := by
  apply compress (h.1 x)
  intro y hy
  rw [← (h.2.1 _ (star_mem hy) x).1, h.2.2]


private lemma phiStar (x : M) : phi H M Ω (star x) = star (phi H M Ω x) := by
  change ⟪Ω,star x.val Ω⟫_ℂ = star ⟪Ω,x.val Ω⟫_ℂ
  exact (ContinuousLinearMap.adjoint_inner_right x.val Ω Ω).trans (inner_conj_symm _ _).symm

private lemma preservesStar (s : Setting H M Ω) (h : preserves N Ω E) (x : M) :
    E (star x) = star (E x) := by
  apply sep s
  rw [compression h]
  symm
  apply compress (star_mem (h.1 x))
  intro y hy
  rw [← star_mul, ← star_mul, phiStar, phiStar, ← (h.2.1 y hy x).2, h.2.2]

set_option maxHeartbeats 800000 in
private lemma reflS (s : Setting H M Ω) (h : preserves N Ω E) :
    let R := (space N Ω).reflection
    ∀ x y, (x,y) ∈ S H M Ω → (R x,R y) ∈ S H M Ω := by
  intro R
  have hc : Set.MapsTo (fun p : H × H => (R p.1,R p.2)) (S₀ H M Ω) (S₀ H M Ω) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨E x + E x - x, ?_⟩
    have hr (a : M) : R (a.val Ω) = (E a).val Ω + (E a).val Ω - a.val Ω := by
      rw [compression h]
      exact (Submodule.reflection_apply (K := space N Ω) (a.val Ω)).trans (by rw [two_smul]; rfl)
    change ((E x + E x - x).val Ω, star (E x + E x - x).val Ω) = (R (x.val Ω),R ((star x).val Ω))
    rw [hr, hr, preservesStar s h]
    exact Prod.ext rfl (congrArg (fun b : M => b.val Ω)
      (show star (E x + E x - x) = star (E x) + star (E x) - star x by rw [star_sub, star_add]))
  exact fun _ _ hp => hc.closure (by fun_prop) hp

private lemma reflDelta (s : Setting H M Ω) (h : preserves N Ω E) :
    let R := (space N Ω).reflection
    ∀ x y, (x,y) ∈ Delta H M Ω ↔ (R x,R y) ∈ Delta H M Ω := by
  intro R
  have hi : Function.Involutive R := Submodule.reflection_involutive _
  have hf (x y : H) (hd : (x,y) ∈ Delta H M Ω) : (R x,R y) ∈ Delta H M Ω := by
    obtain ⟨z,hz,ha⟩ := hd
    refine ⟨R z, reflS s h _ _ hz, ?_⟩
    rintro ⟨a,b⟩ hab
    change ⟪R z,b⟫_ℂ = ⟪a,R y⟫_ℂ
    have e : ⟪z,R b⟫_ℂ = ⟪R a,y⟫_ℂ := ha _ (reflS s h a b hab)
    rw [← R.inner_map_map z (R b), ← R.inner_map_map (R a) y, hi, hi] at e
    exact e
  intro x y
  exact ⟨hf x y, fun he => by simpa only [hi x, hi y] using hf _ _ he⟩

private lemma powerMem (s : Setting H M Ω) (h : preserves N Ω E)
    {A : ProjectionValuedMeasure ℝ H} (C : BoundedRealization A)
    (hd : Delta H M Ω = ((measurableIntegral C Complex.ofReal).graph : Set (H × H)))
    (t : ℝ) {v : H} (hv : v ∈ space N Ω) :
    C.integral (symbol (Complex.I*t)) v ∈ space N Ω := by
  let R := (space N Ω).reflection
  have laws := ((realizationLaws A).2 C).2
  have cov := UnboundedSpectral.covariance A A R (by
    intro x y
    rw [← laws.2 _ Complex.measurable_ofReal]
    have he := reflDelta s h x y
    rw [hd] at he
    exact he)
  have hb : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (symbol (Complex.I*t)) :=
    ⟨symbol_measurable _, 1, fun r => (norm_exponentialSymbol t (Real.log r)).le⟩
  have fix : R v = v := Submodule.reflection_mem_subspace_eq_self hv
  rw [laws.1 _ hb]
  apply (Submodule.reflection_eq_self_iff _).mp
  exact (cov.2.1 _ hb v).trans (congrArg _ fix)

private lemma actMem {y : M} (hy : y ∈ N) {v : H} (hv : v ∈ space N Ω) :
    y.val v ∈ space N Ω := by
  have hm : Set.MapsTo y.val (LinearMap.range (orbit N Ω) : Set H)
      (LinearMap.range (orbit N Ω) : Set H) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨y * a.val,N.mul_mem hy a.property⟩,rfl⟩
  exact hm.closure y.val.continuous hv

theorem expectedInvariant : Spec.expectedInvariant.{u} := by
  intro H _ _ _ M Ω s N E h
  refine ⟨compression h, ?_, ?_⟩
  · intro F hf
    apply LinearMap.ext
    intro x
    exact sep s ((compression hf x).trans (compression h x).symm)
  intro σ hg hi
  obtain ⟨A,C,J,_,hd,_,_,_,_,_,_,_,_,_,_,_,hu⟩ := hi
  have ho : Ω ∈ space N Ω := memSpace (Ω := Ω) (N.one_mem)
  have inv (t : ℝ) (y : M) (hy : y ∈ N) : σ t y ∈ N := by
    have hm : (σ t y).val Ω ∈ space N Ω := by
      rw [hu, ← Complex.ofReal_neg]
      exact powerMem s h C hd t (actMem hy (powerMem s h C hd (-t) ho))
    have he : E (σ t y) = σ t y := by
      apply sep s
      rw [compression h]
      exact Submodule.starProjection_eq_self_iff.mpr hm
    exact he ▸ h.1 (σ t y)
  intro t
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact inv t x hx
  · intro x hx
    refine ⟨σ (-t) x, inv _ x hx, ?_⟩
    rw [← hg.2.1, add_neg_cancel, hg.1]

end IndexGeometry.AN10.ExpectedInvariant
