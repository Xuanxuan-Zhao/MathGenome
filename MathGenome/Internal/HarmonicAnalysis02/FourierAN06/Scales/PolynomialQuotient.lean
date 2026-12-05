import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.PolynomialQuotient
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MomentTests
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SingularIntegrals.SmoothKernelMultiplierEquivalence
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! Fourier flatness and restriction of tempered distributions in AN06-D04-05. -/

open MeasureTheory
open scoped Topology

namespace FourierAN06.Scales

open Specs.AN06.Fourier

noncomputable section

private theorem wordMonomial_eq_monomial {d : ℕ} (w : List (Fin d)) (x : Euclidean d) :
    ExpandedFA.Fourier.Examples.wordMonomial w x = monomial (fun i => w.count i) x := by
  have hword : ExpandedFA.Fourier.Examples.wordMonomial w x =
      (w.map (fun i => (x i : ℂ))).prod := by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [ExpandedFA.Fourier.Examples.wordMonomial, List.map_cons,
        List.prod_cons, ih]
  rw [hword, Finset.prod_list_map_count]
  change (∏ i ∈ w.toFinset, (x i : ℂ) ^ w.count i) = ∏ i, (x i : ℂ) ^ w.count i
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h)), pow_zero]

private theorem wordDistribution_apply {d : ℕ} (w : List (Fin d)) (v : Schwartz d) :
    ExpandedFA.Fourier.Examples.monomialDistribution w v =
      ∫ x, monomial (fun i => w.count i) x * v x ∂volume := by
  rw [(ExpandedFA.Fourier.Examples.monomial_pairing d w v).2]
  simp_rw [wordMonomial_eq_monomial]

private theorem wordDistribution_eq_monomial {d : ℕ} (w : List (Fin d)) :
    (ExpandedFA.Fourier.Examples.monomialDistribution w : Tempered.Distribution d) =
      monomialDistribution (fun i => w.count i) :=
  DFunLike.ext _ _ fun v => (wordDistribution_apply w v).trans (monomialDistribution_apply _ v).symm

private theorem exists_word_count {d : ℕ} (α : Fin d → ℕ) :
    ∃ w : List (Fin d), ∀ i, w.count i = α i := by
  have h (s : List (Fin d)) (hs : s.Nodup) (i : Fin d) :
      (s.flatMap (fun j => List.replicate (α j) j)).count i = if i ∈ s then α i else 0 := by
    induction s with
    | nil => simp
    | cons j s ih =>
      obtain ⟨hjs, hs⟩ := List.nodup_cons.mp hs
      rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hs]
      by_cases he : j = i
      · subst j
        simp [hjs]
      · simp [he, Ne.symm he]
  exact ⟨_, fun i => by simpa using h (List.finRange d) (List.nodup_finRange d) i⟩

private theorem coordinateBasis_eq_basisVector {d : ℕ} (i : Fin d) :
    coordinateBasis d i = ExpandedFA.Fourier.basisVector i := by
  simp [coordinateBasis, ExpandedFA.Fourier.basisVector, EuclideanSpace.basisFun_apply]

/-- Every coordinate Fourier jet at zero is the corresponding moment, times the
power of the Fourier differentiation constant. -/
theorem fourier_moment_jets :
    Specs.FourierAN06.Scales.fourierMomentJetsType := by
  intro d n w v
  open ExpandedFA.Fourier.Examples in
  have h := congrArg (fun T : ExpandedFA.Fourier.Tempered ℂ d => T v)
    (fourier_deltaDerivative (List.ofFn w).reverse)
  change deltaDerivative (List.ofFn w).reverse (schwartzFourier d v) =
    _ * ExpandedFA.Fourier.Examples.monomialDistribution (List.ofFn w).reverse v at h
  rw [ExpandedFA.SingularIntegrals.deltaDerivative_reverse_ofFn_apply,
    wordDistribution_apply,
    List.length_reverse, List.length_ofFn] at h
  simp only [List.count_reverse, ← coordinateBasis_eq_basisVector] at h
  let J := iteratedFDeriv ℝ n (schwartzFourier d v : Euclidean d → ℂ) 0
    (fun j => coordinateBasis d (w j))
  change J = _
  calc
    J = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * J) := by
      rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
    _ = _ := by
      rw [h, ← mul_assoc, ← mul_pow, neg_mul, one_mul]

/-- Vanishing moments are equivalent to vanishing of every Fourier derivative at zero. -/
theorem mem_momentTests_iff_fourier_flat :
    Specs.FourierAN06.Scales.memMomentTestsIffFourierFlatType := by
  intro d v
  rw [mem_momentTests_iff]
  constructor
  · intro hv n
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin n => (coordinateBasis d).toBasis)
    intro w
    change iteratedFDeriv ℝ n (schwartzFourier d v : Euclidean d → ℂ) 0
      (fun j => coordinateBasis d (w j)) = 0
    rw [fourier_moment_jets w v, hv, mul_zero]
  · intro hv α
    obtain ⟨w, hw⟩ := exists_word_count α
    have hj := fourier_moment_jets (fun j : Fin w.length => w.get j) v
    rw [hv, zero_apply, List.ofFn_get] at hj
    have ha : (-(2 * (Real.pi : ℂ) * Complex.I)) ≠ 0 := by
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have hc : (fun i => w.count i) = α := funext hw
    rw [hc] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left (pow_ne_zero _ ha)

private theorem isClosed_momentTests (d : ℕ) :
    IsClosed (momentTests d : Set (Schwartz d)) := by
  change IsClosed (↑(⨅ α : Fin d → ℕ, (monomialDistribution α).ker) : Set (Schwartz d))
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun α => isClosed_eq (monomialDistribution α).continuous continuous_const

/-- The Fourier image of the moment tests is the closed subspace flat at zero. -/
theorem fourier_momentTests : Specs.FourierAN06.Scales.fourierMomentTestsType := by
  intro d
  have he : schwartzFourier d '' (momentTests d : Set (Schwartz d)) =
      {v : Schwartz d | ∀ n, iteratedFDeriv ℝ n (v : Euclidean d → ℂ) 0 = 0} := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_momentTests_iff_fourier_flat u).mp hu
    · intro hv
      refine ⟨(schwartzFourier d).symm v, (mem_momentTests_iff_fourier_flat _).mpr ?_, ?_⟩
      · rw [ContinuousLinearEquiv.apply_symm_apply]
        exact hv
      · exact (schwartzFourier d).apply_symm_apply v
  exact ⟨he ▸ (schwartzFourier d).toHomeomorph.isClosedMap _ (isClosed_momentTests d), he⟩

/-- Continuous scalar-linear functionals on the inherited test space extend by Hahn–Banach. -/
theorem restrict_surjective : Specs.FourierAN06.Scales.restrictSurjectiveType := by
  intro d f
  let : PolynormableSpace ℂ (Schwartz d) :=
    (schwartz_withSeminorms ℂ (Euclidean d) ℂ).toPolynormableSpace
  obtain ⟨g, hg⟩ := StrongDual.exists_extension (momentTests d) f
  exact ⟨g, DFunLike.ext _ _ hg⟩

/-- A tempered distribution restricts to zero precisely when it is polynomial. -/
theorem restrict_ker : Specs.FourierAN06.Scales.restrictKerType := by
  intro d
  apply le_antisymm
  · intro T hT
    let U : ExpandedFA.Fourier.Tempered ℂ d :=
      ContinuousLinearMap.comp T (schwartzFourier d).symm.toContinuousLinearMap
    have hpoint :
        ∀ φ : ExpandedFA.Distributions.Tests ℂ
          (⊤ : TopologicalSpace.Opens (ExpandedFA.Distributions.Domain d)),
          0 ∉ tsupport (ExpandedFA.Fourier.Examples.testSchwartz ℂ φ) →
            U (ExpandedFA.Fourier.Examples.testSchwartz ℂ φ) = 0 := by
      intro φ hφ
      let v := ExpandedFA.Fourier.Examples.testSchwartz ℂ φ
      have hv : (schwartzFourier d).symm v ∈ momentTests d := by
        apply (mem_momentTests_iff_fourier_flat _).mpr
        rw [ContinuousLinearEquiv.apply_symm_apply]
        intro n
        apply Function.notMem_support.mp
        exact fun hn => hφ (support_iteratedFDeriv_subset n hn)
      exact congrArg (fun f : MomentDual d => f ⟨_, hv⟩) (LinearMap.mem_ker.mp hT)
    obtain ⟨m, c, hc⟩ := ExpandedFA.SingularIntegrals.point_supported_tempered U hpoint
    have hF : T = ExpandedFA.Fourier.temperedFourier U := by
      ext v
      change T v = T ((schwartzFourier d).symm (schwartzFourier d v))
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [hF, hc, ExpandedFA.Fourier.Examples.temperedFourier_sum]
    apply Submodule.sum_mem
    intro i _
    rw [ExpandedFA.Fourier.Examples.temperedFourier_smul,
      ExpandedFA.Fourier.Examples.fourier_deltaDerivative, wordDistribution_eq_monomial]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self _)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨α, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext v
    change monomialDistribution α (v : Schwartz d) = 0
    rw [monomialDistribution_apply]
    exact (mem_momentTests_iff (v : Schwartz d)).mp v.property α

/-- On any finite set of Schwartz tests, choose an extension that agrees with
the given functional applied to an algebraic projection onto the moment tests. -/
private theorem exists_extension_on_finite {d : ℕ} (f : MomentDual d)
    {s : Set (Schwartz d)} (hs : s.Finite) (p : Schwartz d →ₗ[ℂ] momentTests d)
    (hp : ∀ x : momentTests d, p (x : Schwartz d) = x) :
    ∃ T : Tempered.Distribution d, restrict d T = f ∧ ∀ x ∈ s, T x = f (p x) := by
  obtain ⟨T, hT⟩ := restrict_surjective d f
  let E := Submodule.span ℂ s
  let : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ hs
  let R : Tempered.Distribution d →ₗ[ℂ] Module.Dual ℂ E :=
    (LinearMap.lcomp ℂ ℂ E.subtype).comp (PointwiseConvergenceCLM.coeLM ℂ (Schwartz d) ℂ)
  let L : (Fin d → ℕ) → Module.Dual ℂ E := R ∘ monomialDistribution
  let K : Module.Dual ℂ E := R T - (f.toLinearMap.comp p).comp E.subtype
  have hK : K ∈ Submodule.span ℂ (Set.range L) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    have hx₀ : (x : Schwartz d) ∈ momentTests d := by
      change (x : Schwartz d) ∈ ⨅ α : Fin d → ℕ, (monomialDistribution α).ker
      exact (Submodule.mem_iInf _).mpr (fun α => (Submodule.mem_iInf _).mp hx α)
    let v : momentTests d := ⟨x, hx₀⟩
    have hTv : T (v : Schwartz d) = f v := by
      exact congrArg (fun g : MomentDual d => g v) hT
    change T (v : Schwartz d) - f (p (v : Schwartz d)) = 0
    rw [hp, hTv, sub_self]
  have hspan : (polynomials d).map R = Submodule.span ℂ (Set.range L) := by
    change (Submodule.span ℂ (Set.range (monomialDistribution (d := d)))).map R = _
    rw [Submodule.map_span, ← Set.range_comp]
  obtain ⟨P, hP, hPR⟩ := Submodule.mem_map.mp (hspan ▸ hK)
  have hP₀ : restrict d P = 0 := LinearMap.mem_ker.mp ((restrict_ker d).symm ▸ hP)
  refine ⟨T - P, by rw [map_sub, hP₀, sub_zero, hT], ?_⟩
  intro x hx
  let y : E := ⟨x, Submodule.subset_span hx⟩
  have hPy : P x = T x - f (p x) := congrArg (fun g : Module.Dual ℂ E => g y) hPR
  change T x - P x = f (p x)
  rw [hPy, sub_sub_cancel]

/-- Restriction is open in the pointwise topologies. Each basic neighborhood
tests finitely many inputs, for which we can prescribe the extension above. -/
private theorem isOpenMap_restrict (d : ℕ) : IsOpenMap (restrict d) := by
  classical
  obtain ⟨W, hW⟩ := (momentTests d).exists_isCompl
  let p := (momentTests d).projectionOnto W hW
  apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
  intro A hA
  change (restrict d) ⁻¹' A ∈ 𝓝 (0 : Tempered.Distribution d) at hA
  obtain ⟨⟨s, N⟩, ⟨hs, hN⟩, hsub⟩ :=
    PointwiseConvergenceCLM.hasBasis_nhds_zero.mem_iff.mp hA
  refine PointwiseConvergenceCLM.hasBasis_nhds_zero.mem_iff.mpr
    ⟨(p '' s, N), ⟨Set.Finite.image p hs, hN⟩, ?_⟩
  intro f hf
  obtain ⟨T, hT, hTs⟩ := exists_extension_on_finite f hs p
    (Submodule.projectionOnto_apply_left hW)
  have hTA := hsub (show ∀ x ∈ s, T x ∈ N from fun x hx => by
    rw [hTs x hx]
    exact hf (p x) (Set.mem_image_of_mem p hx))
  change restrict d T ∈ A at hTA
  exact hT ▸ hTA

/-- The canonical identification carries the quotient of the pointwise
tempered topology to the pointwise topology on the continuous moment dual. -/
def polynomialQuotientEquiv (d : ℕ) : PolynomialQuotient d ≃L[ℂ] MomentDual d := by
  let Q := (polynomials d).liftQL (restrict d) (restrict_ker d).symm.le
  have hQ (T : Tempered.Distribution d) : Q ((polynomials d).mkQ T) = restrict d T := rfl
  have hker : Q.toLinearMap.ker = ⊥ :=
    Submodule.ker_liftQ_eq_bot' _ _ (restrict_ker d).symm
  let e := LinearEquiv.ofBijective Q.toLinearMap
    ⟨LinearMap.ker_eq_bot.mp hker, fun f => by
      obtain ⟨T, rfl⟩ := restrict_surjective d f
      exact ⟨(polynomials d).mkQ T, hQ T⟩⟩
  refine { __ := e
           continuous_toFun := Q.continuous
           continuous_invFun := ?_ }
  have hquot := (isOpenMap_restrict d).isQuotientMap (restrict d).continuous (restrict_surjective d)
  apply hquot.continuous_iff.mpr
  have heq : ⇑e.symm ∘ restrict d = (polynomials d).mkQ := by
    funext T
    change e.symm (restrict d T) = (polynomials d).mkQ T
    rw [← hQ]
    exact e.symm_apply_apply _
  change Continuous (⇑e.symm ∘ restrict d)
  rw [heq]
  exact (polynomials d).continuous_mkQ

@[simp]
theorem polynomialQuotientEquiv_mkQ (d : ℕ) (T : Tempered.Distribution d) :
    polynomialQuotientEquiv d ((polynomials d).mkQ T) = restrict d T := rfl

theorem polynomialQuotient_identification :
    Specs.FourierAN06.Scales.polynomialQuotientIdentificationType := by
  intro d
  refine ⟨polynomialQuotientEquiv d, fun T v => ?_, ?_⟩
  · rw [polynomialQuotientEquiv_mkQ, restrict_apply]
  · intro ι l q Q
    rw [(polynomialQuotientEquiv d).toHomeomorph.isInducing.tendsto_nhds_iff]
    exact tendsto_momentDual_iff

end

end FourierAN06.Scales
