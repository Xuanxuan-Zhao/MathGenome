import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.QuadraticSandwich
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace JointAnalysis.AN08.QuadraticSandwich

/-- Take the infimum of attainable costs on their domain, then extend
the dominated linear functional algebraically to the ambient space. -/
private theorem dominated {E : Type} [AddCommGroup E] [Module ℝ E]
    (R : E → Set ℝ) (hz : 0 ∈ R 0)
    (ha : ∀ {x y a b}, a ∈ R x → b ∈ R y → a + b ∈ R (x + y))
    (hs : ∀ (t : ℝ), 0 < t → ∀ {x a}, a ∈ R x → t * a ∈ R (t • x))
    (hn : ∀ {x a}, a ∈ R x → (R (-x)).Nonempty)
    (hp : ∀ {a}, a ∈ R 0 → 0 ≤ a) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ x a, a ∈ R x → L x ≤ a := by
  let M : Submodule ℝ E :=
    { carrier := {x | (R x).Nonempty}
      zero_mem' := ⟨0, hz⟩
      add_mem' := by
        rintro x y ⟨a, h⟩ ⟨b, k⟩
        exact ⟨_, ha h k⟩
      smul_mem' := by
        rintro t x ⟨a, h⟩
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · obtain ⟨b, hb⟩ := hn h
          exact ⟨_, by simpa using hs (-t) (neg_pos.mpr ht) hb⟩
        · rw [zero_smul]
          exact ⟨0, hz⟩
        · exact ⟨_, hs t ht h⟩ }
  let P : M → ℝ := fun x => sInf (R x)
  have ne (x : M) : (R x).Nonempty := x.property
  have bound (x : M) (a : ℝ) (h : a ∈ R x) : P x ≤ a := by
    refine csInf_le ?_ h
    obtain ⟨b, hb⟩ := hn h
    refine ⟨-b, fun c hc => ?_⟩
    have hcb := ha hc hb
    rw [add_neg_cancel] at hcb
    linarith [hp hcb]
  have add (x y : M) : P (x + y) ≤ P x + P y := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (ne x) fun a h => ?_
    rw [sub_le_iff_le_add, add_comm a (P y), ← sub_le_iff_le_add]
    exact le_csInf (ne y) fun b k => sub_le_iff_le_add.mpr (by rw [add_comm b a]; exact bound (x + y) (a + b) (ha h k))
  have scale (t : ℝ) (ht : 0 < t) (x : M) : P (t • x) ≤ t * P x := by
    rw [mul_comm, ← div_le_iff₀ ht]
    exact le_csInf (ne x) fun a h =>
      (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact bound _ _ (hs t ht h))
  have hom (t : ℝ) (ht : 0 < t) (x : M) : P (t • x) = t * P x := by
    refine le_antisymm (scale t ht x) ?_
    have h := scale t⁻¹ (inv_pos.mpr ht) (t • x)
    rw [inv_smul_smul₀ ht.ne', inv_mul_eq_div] at h
    rw [mul_comm]
    exact (le_div_iff₀ ht).mp h
  obtain ⟨F, _, hF⟩ := AN07.C04_01.realExtension (⊥ : Submodule ℝ M) P add hom 0 (by
    intro m
    have h : (m : M) = 0 := m.property
    rw [LinearMap.zero_apply, h]
    exact le_csInf (ne 0) fun _ k => hp k)
  obtain ⟨L, hL⟩ := F.exists_extend
  refine ⟨L, fun x a h => ?_⟩
  let m : M := ⟨x, a, h⟩
  change (L.comp M.subtype) m ≤ a
  rw [hL]
  exact (hF m).trans (bound m a h)

open QuadraticSandwichSpec

theorem sandwich : sandwichType := by
  intro n p D _ h
  let A (x : List (Fin n → ℝ)) := (x.map fun v => Matrix.vecMulVec v v).sum
  let B (x : List (Fin n → ℝ)) := (x.map fun v => (p v)^2).sum
  let R (H : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
    {c | ∃ x y, A x - A y = H ∧ D^2 * B x - B y = c}
  have hz : (0 : ℝ) ∈ R 0 := ⟨[], [], by simp [A], by simp [B]⟩
  have ha : ∀ {H K a b}, a ∈ R H → b ∈ R K → a + b ∈ R (H + K) := by
    rintro _ _ _ _ ⟨x, y, rfl, rfl⟩ ⟨u, v, rfl, rfl⟩
    refine ⟨x ++ u, y ++ v, ?_, ?_⟩
    · simp only [A, List.map_append, List.sum_append]
      abel
    · simp only [B, List.map_append, List.sum_append, mul_add]
      abel
  have hs : ∀ (t : ℝ), 0 < t → ∀ {H a}, a ∈ R H → t * a ∈ R (t • H) := by
    intro t ht
    let f (v : Fin n → ℝ) := Real.sqrt t • v
    have hA (x) : A (List.map f x) = t • A x := by
      induction x with
      | nil => simp [A]
      | cons v x ih =>
        change Matrix.vecMulVec (f v) (f v) + A (x.map f) =
          t • (Matrix.vecMulVec v v + A x)
        rw [ih, smul_add]
        simp only [f, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
          smul_smul, Real.mul_self_sqrt ht.le]
    have hB (x) : B (List.map f x) = t * B x := by
      induction x with
      | nil => simp [B]
      | cons v x ih =>
        change (p (f v))^2 + B (x.map f) = t * ((p v)^2 + B x)
        rw [ih, mul_add]
        simp only [f, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt ht.le]
    rintro _ _ ⟨x, y, rfl, rfl⟩
    refine ⟨x.map f, y.map f, ?_, ?_⟩
    · rw [hA, hA, smul_sub]
    · rw [hB, hB, mul_sub, mul_left_comm (D^2)]
  have hn : ∀ {H a}, a ∈ R H → (R (-H)).Nonempty := by
    rintro _ _ ⟨x, y, rfl, rfl⟩
    exact ⟨_, y, x, (neg_sub _ _).symm, rfl⟩
  have hp : ∀ {a}, a ∈ R 0 → 0 ≤ a := by
    rintro _ ⟨x, y, he, rfl⟩
    exact sub_nonneg.mpr (h x y (sub_eq_zero.mp he).symm)
  obtain ⟨L, hL⟩ := dominated R hz ha hs hn hp
  refine ⟨L.comp (symmetric n).subtype, fun x => ?_⟩
  change (p x)^2 ≤ L (Matrix.vecMulVec x x) ∧ L (Matrix.vecMulVec x x) ≤ D^2 * (p x)^2
  constructor
  · have hl := hL (-(Matrix.vecMulVec x x)) (-((p x)^2))
      ⟨[], [x], by simp [A], by simp [B]⟩
    simpa using hl
  · exact hL _ _ ⟨[x], [], by simp [A], by simp [B]⟩

end JointAnalysis.AN08.QuadraticSandwich
