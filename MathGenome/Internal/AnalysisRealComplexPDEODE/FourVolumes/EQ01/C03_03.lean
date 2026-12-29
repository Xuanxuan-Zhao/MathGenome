import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Hadamard
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Lp.ProdLp

namespace FourVolumes.EQ01
universe u v w z

theorem aPrioriEstimate :
  ∀ {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {X : Type v} {D : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] [CompleteSpace X] [CompleteSpace D]
    (T : X →L[𝕜] D),
    (Function.Bijective T → ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖T x‖) ∧
    (∀ C : ℝ, (∀ x, ‖x‖ ≤ C * ‖T x‖) →
      Function.Injective T ∧ IsClosed (Set.range T) ∧
      (DenseRange T → WellPosed (fun d x => T x = d))) := by
  intro 𝕜 _ X D _ _ _ _ _ _ T
  have equiv (h : Function.Bijective T) : ∃ e : X ≃L[𝕜] D, ⇑e = T := by
    refine ⟨ContinuousLinearEquiv.ofBijective T ?_ ?_, rfl⟩
    · exact LinearMap.ker_eq_bot.mpr h.1
    · exact LinearMap.range_eq_top.mpr h.2
  constructor
  · intro h
    obtain ⟨e, he⟩ := equiv h
    obtain ⟨C, hC, hb⟩ := e.symm.toContinuousLinearMap.bound
    refine ⟨C, hC, fun x => ?_⟩
    rw [← he]
    simpa using hb (e x)
  · intro C h
    have ha : AntilipschitzWith C.toNNReal T :=
      T.antilipschitz_of_bound fun x =>
        (h x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
    have hc := ha.isClosed_range T.uniformContinuous
    refine ⟨ha.injective, hc, fun hd => ?_⟩
    have hs : Function.Surjective T := by
      intro d
      change d ∈ Set.range T
      rw [← hc.closure_eq]
      exact hd d
    obtain ⟨e, he⟩ := equiv ⟨ha.injective, hs⟩
    refine ⟨e.symm, e.symm.continuous, fun d x => ?_⟩
    rw [← he]
    exact e.toEquiv.eq_symm_apply.symm

theorem rightShiftExample :
  ∀ (𝕜 : Type u) [NontriviallyNormedField 𝕜],
    let H := lp (fun _ : ℕ => 𝕜) 2
    ∃ S : H →ₗᵢ[𝕜] H, (∀ x, S x 0 = 0) ∧ (∀ x n, S x (n+1) = x n) ∧
      (∀ y : H, y 0 ≠ 0 → y ∉ Set.range S) ∧ ¬ Function.Surjective S := by
  intro 𝕜 _ H
  have hp : 0 < (2 : ENNReal).toReal := by simp
  let f (x : H) : ℕ → 𝕜 := fun n => match n with
    | 0 => 0
    | n+1 => x n
  have hs (x : H) : Summable (fun n => ‖f x n‖ ^ (2 : ENNReal).toReal) := by
    apply (summable_nat_add_iff 1).mp
    exact (lp.memℓp x).summable hp
  let g : H → H := fun x => ⟨f x, memℓp_gen (hs x)⟩
  let S : H →ₗᵢ[𝕜] H :=
    { toFun := g
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        cases n with
        | zero => exact (zero_add (0 : 𝕜)).symm
        | succ => rfl
      map_smul' := by
        intro c x
        apply lp.ext
        funext n
        cases n with
        | zero => exact (smul_zero c : c • (0 : 𝕜) = 0).symm
        | succ => rfl
      norm_map' := by
        intro x
        change ‖g x‖ = ‖x‖
        rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp x]
        rw [show (∑' n, ‖g x n‖ ^ (2 : ENNReal).toReal) =
          ‖f x 0‖ ^ (2 : ENNReal).toReal +
          ∑' n, ‖f x (n+1)‖ ^ (2 : ENNReal).toReal from (hs x).tsum_eq_zero_add]
        rw [show f x 0 = 0 from rfl, norm_zero, Real.zero_rpow hp.ne', zero_add] }
  have miss (y : H) (hy : y 0 ≠ 0) : y ∉ Set.range S := by
    rintro ⟨x, rfl⟩
    exact hy rfl
  refine ⟨S, fun _ => rfl, fun _ _ => rfl, miss, fun h => ?_⟩
  let y : H := lp.single 2 0 (1 : 𝕜)
  exact miss y (by simp [y]) (h y)

theorem closedGraphDomain :
  ∀ {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {X : Type v} {Y : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y]
    (U : Submodule 𝕜 X) (A : U →ₗ[𝕜] Y),
    IsClosed (Set.range fun x : U => ((x : X), A x)) →
    ∃ G : Submodule 𝕜 (WithLp 1 (X × Y)), CompleteSpace G ∧
      ∃ e : U ≃ₗ[𝕜] G, ∀ x, (e x).val = WithLp.toLp 1 ((x : X), A x) ∧
        ‖e x‖ = ‖(x : X)‖ + ‖A x‖ := by
  intro 𝕜 _ X Y _ _ _ _ _ _ U A hc
  let L : U →ₗ[𝕜] WithLp 1 (X × Y) :=
    (WithLp.linearEquiv 1 𝕜 (X × Y)).symm.toLinearMap.comp (U.subtype.prod A)
  have hi : Function.Injective L := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : WithLp 1 (X × Y) => z.fst) h)
  have hclosed : IsClosed (Set.range L) := by
    have h := (WithLp.homeomorphProd 1 X Y).symm.isClosedMap _ hc
    rw [← Set.range_comp] at h
    exact h
  refine ⟨L.range, hclosed.completeSpace_coe, LinearEquiv.ofInjective L hi, fun x => ⟨rfl, ?_⟩⟩
  change ‖WithLp.toLp 1 ((x : X), A x)‖ = _
  rw [WithLp.prod_norm_eq_add (by simp)]
  simp

theorem boundaryBound :
  ∀ {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {X : Type v} {Y : Type w} {Z : Type z}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (U : Submodule 𝕜 X) (A : U →ₗ[𝕜] Y) (B : U →ₗ[𝕜] Z),
    (∃ C : ℝ, ∀ x : U, ‖(A x, B x)‖ ≤ C * (‖(x : X)‖ + ‖A x‖)) ↔
    (∃ C : ℝ, ∀ x : U, ‖B x‖ ≤ C * (‖(x : X)‖ + ‖A x‖)) := by
  intro 𝕜 _ X Y Z _ _ _ _ _ _ U A B
  constructor
  · rintro ⟨C, h⟩
    exact ⟨C, fun x => (le_max_right ‖A x‖ ‖B x‖).trans (h x)⟩
  · rintro ⟨C, h⟩
    refine ⟨max 1 C, fun x => max_le ?_ ?_⟩
    · exact (le_add_of_nonneg_left (norm_nonneg (x : X)) : ‖A x‖ ≤ _).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · exact (h x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end FourVolumes.EQ01


