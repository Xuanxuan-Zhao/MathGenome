import Mathlib.Topology.Metrizable.Basic
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.RapidSequences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Links

noncomputable section
namespace JointAnalysis.AN07.RapidSequences
open ExpandedFA.P1

variable (𝕜 : Type*) [RCLike 𝕜]

theorem row_apply (k : ℕ) (x : S 𝕜) (n : ℕ) :
    row 𝕜 k x n = ((n : 𝕜) + 1)^k * row 𝕜 0 x n := x.property k n

theorem representation : Spec.Representation := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    funext k
    apply lp.ext
    funext n
    change row K k x n = row K k y n
    rw [row_apply K k x, row_apply K k y, h]
  · intro x
    constructor
    · rintro ⟨y, rfl⟩ k
      convert lp.memℓp (row K k y) using 1
      exact funext fun n => (row_apply K k y n).symm
    · intro h
      let y : ℕ → H K := fun k => ⟨_, h k⟩
      have hy : ⇑(y 0) = x := by
        funext n
        change ((n : K) + 1)^0 * x n = x n
        simp
      refine ⟨⟨y, ?_⟩, hy⟩
      intro k n
      change y k n = _ * y 0 n
      rw [hy]
  · intro k x
    have hs : ‖row K k x‖^2 = ∑' n, ‖row K k x n‖^2 := by
      simpa using lp.norm_rpow_eq_tsum (by simp) (row K k x)
    change ‖row K k x‖ = _
    rw [← Real.sqrt_sq (norm_nonneg (row K k x)), hs]
    congr 1
    apply tsum_congr
    intro n
    rw [row_apply K k x, norm_mul, norm_pow, ← Nat.cast_succ, RCLike.norm_natCast,
      Nat.cast_succ, mul_pow, ← pow_mul, Nat.mul_comm k]

theorem closed_rapid : IsClosed (rapid 𝕜 : Set (ℕ → H 𝕜)) := by
  change IsClosed {x : ℕ → H 𝕜 | ∀ k n : ℕ, x k n = ((n : 𝕜) + 1)^k * x 0 n}
  simp only [Set.ofPred_forall]
  have hc (k n : ℕ) : Continuous fun x : ℕ → H 𝕜 => x k n :=
    (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 2 n).continuous.comp (continuous_apply k)
  exact isClosed_iInter fun k => isClosed_iInter fun n =>
    isClosed_eq (hc k n) (continuous_const.mul (hc 0 n))

theorem defining : WithSeminorms (p 𝕜) := by
  have h := withSeminorms_pi (E := fun _ : ℕ => H 𝕜)
    (κ := fun _ => Unit) (fun _ => norm_withSeminorms 𝕜 (H 𝕜))
  let e : ℕ ≃ Σ _ : ℕ, Unit :=
    ⟨fun k => ⟨k, ()⟩, Sigma.fst, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
  exact (rapid 𝕜).subtype.withSeminorms_induced (h.congr_equiv e)

theorem frechet : Spec.Frechet := by
  intro K _
  have hp := defining K
  refine ⟨hp, ⟨inferInstance, inferInstance, (TopologicalSpace.MetrizableSpace.subtype (rapid K : Set (ℕ → H K))), ?_⟩, hp.toLocallyConvexSpace⟩
  unfold TranslationComplete
  let : IsUniformAddGroup (S K) := .comap (rapid K).subtype
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact (closed_rapid K).completeSpace_coe

theorem completions : Spec.Completions := by
  intro K _
  obtain ⟨_, _, _, hc, hd, _⟩ := C01_10.hilbert_sum ℕ (fun _ => K) K
  refine ⟨hc, fun k => ?_⟩
  suffices h : ∀ z : H K, Set.Finite {n | z n ≠ 0} → ∃ x, row K k x = z from
    ⟨fun _ => rfl, hd.mono (fun z hz => h z hz), h⟩
  intro z hz
  let a : ℕ → K := fun n => z n / ((n : K) + 1)^k
  obtain ⟨x, hx⟩ := ((representation K).2.1 a).mpr (by
    intro j
    refine Memℓp.of_exponent_ge ?_ (show (0 : ENNReal) ≤ 2 from bot_le)
    apply memℓp_zero
    apply hz.subset
    intro n hn he
    apply hn
    simp [a, he])
  refine ⟨x, lp.ext (funext fun n => ?_)⟩
  rw [row_apply K k x, hx]
  have hn : (n : K) + 1 ≠ 0 := by rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero n
  exact mul_div_cancel₀ _ (pow_ne_zero k hn)

open NullQuotient ExpandedFA.P1.SeminormNullQuotient

/-- Identify the canonical completed quotient with the weighted Hilbert model. -/
theorem completion_equiv (k : ℕ) :
    ∃ U : Links.B (p 𝕜 k) ≃ₗᵢ[𝕜] H 𝕜, ∀ x, U (Links.j (p 𝕜 k) x) = row 𝕜 k x := by
  let q := p 𝕜 k
  have hk : nullSubspace q ≤ LinearMap.ker (row 𝕜 k) := by
    intro x hx
    rw [LinearMap.mem_ker, ← norm_eq_zero]
    exact hx
  let f : V q →ₗ[𝕜] H 𝕜 := (nullSubspace q).liftQ (row 𝕜 k) hk
  let g : V q →ₗᵢ[𝕜] H 𝕜 := ⟨f, by
    intro z
    obtain ⟨x, rfl⟩ := proj_surjective q z
    rw [norm_proj]
    rfl⟩
  have hd : DenseRange g := by
    apply ((completions 𝕜).2 k).2.1.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨proj q x, rfl⟩
  obtain ⟨U, hu, _⟩ := C01_02.completion_uniqueness 𝕜 (V q) (Links.B q) (H 𝕜)
    (Links.i q) g (Links.dense_i q) hd
  exact ⟨U, fun x => hu (proj q x)⟩

end JointAnalysis.AN07.RapidSequences
