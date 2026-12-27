import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrictSystem
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrictEscape

open Topology
open scoped NNReal
namespace JointAnalysis.AN07.StrictEscape

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem extend {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y]
    [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y] (h : ExpandedFA.P1.LCS 𝕜 Y)
    (i : X →ₗ[𝕜] Y) (hi : IsClosedEmbedding i)
    (p : Seminorm 𝕜 X) (hp : Continuous p) (S : Set Y) (n : ℕ) :
    ∃ q : Seminorm 𝕜 Y, Continuous q ∧ (∀ x, q (i x) = p x) ∧
      ((∃ y ∈ S, y ∉ i.range) → ∃ y ∈ S, (n : ℝ) ≤ q y) := by
  let e := LinearEquiv.ofInjective i hi.injective
  have he : Continuous e.symm := by
    apply hi.isEmbedding.continuous_iff.mpr
    have eq : i ∘ e.symm = (Subtype.val : i.range → Y) :=
      funext fun y => congrArg Subtype.val (e.apply_symm_apply y)
    rw [eq]
    exact continuous_subtype_val
  obtain ⟨r, hr, hri⟩ := D02_04.extension h i.range (p.comp e.symm.toLinearMap) (hp.comp he)
  have hr' (x : X) : r (i x) = p x := by
    exact (hri (e x)).trans (congrArg p (e.symm_apply_apply x))
  by_cases hs : ∃ y ∈ S, y ∉ i.range
  · obtain ⟨y, hy, hy'⟩ := hs
    obtain ⟨s, hs, hz, hpos⟩ := D02_04.separation h i.range hi.isClosed_range y hy'
    let c : ℝ≥0 := ⟨n / s y, div_nonneg (Nat.cast_nonneg _) hpos.le⟩
    refine ⟨r + c • s, hr.add (continuous_const.mul hs), ?_, fun _ => ⟨y, hy, ?_⟩⟩
    · intro x
      have hx : s (i x) = 0 := hz (e x)
      rw [add_apply, smul_apply, hx, smul_zero, add_zero, hr']
    · change (n : ℝ) ≤ r y + (n / s y) * s y
      rw [div_mul_cancel₀ _ hpos.ne']
      exact le_add_of_nonneg_left (apply_nonneg r y)
  · exact ⟨r, hr, hr', fun h' => (hs h').elim⟩

variable {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  {F : ℕ → Type*} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
  [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
  (j : ∀ n, F n →ₗ[𝕜] E) (h : StrictChain j)

include h in
private theorem sequence (B : Set E) :
    ∃ p : ∀ n, Seminorm 𝕜 (F n), (∀ n, Continuous (p n)) ∧
      (∀ n x y, j n x = j (n+1) y → p n x = p (n+1) y) ∧
      ∀ n, (∃ y, j (n+1) y ∈ B ∧ j (n+1) y ∉ (j n).range) →
        ∃ y, j (n+1) y ∈ B ∧ (n : ℝ) ≤ p (n+1) y := by
  let P := fun n => {p : Seminorm 𝕜 (F n) // Continuous p}
  have step (n : ℕ) (p : P n) : ∃ q : P (n+1),
      (∀ x y, j n x = j (n+1) y → p.val x = q.val y) ∧
      ((∃ y, j (n+1) y ∈ B ∧ j (n+1) y ∉ (j n).range) →
        ∃ y, j (n+1) y ∈ B ∧ (n : ℝ) ≤ q.val y) := by
    obtain ⟨i, hi, hij⟩ := h.successor n
    obtain ⟨q, hq, he, hb⟩ := extend (h.lcs (n+1)) i hi p.val p.property
      (j (n+1) ⁻¹' B) n
    refine ⟨⟨q, hq⟩, ?_, ?_⟩
    · intro x y eq
      have : i x = y := h.injective _ ((LinearMap.congr_fun hij x).trans eq)
      subst y
      exact (he x).symm
    · rintro ⟨y, hy, hn⟩
      apply hb
      refine ⟨y, hy, ?_⟩
      rintro ⟨x, rfl⟩
      exact hn ⟨x, (LinearMap.congr_fun hij x).symm⟩
  choose nextP hn using step
  let p : ∀ n, P n := Nat.rec (motive := P) ⟨0, continuous_const⟩ nextP
  exact ⟨fun n => (p n).val, fun n => (p n).property,
    fun n => (hn n (p n)).1, fun n => (hn n (p n)).2⟩

include h in
private theorem glue (p : ∀ n, Seminorm 𝕜 (F n))
    (hs : ∀ n x y, j n x = j (n+1) y → p n x = p (n+1) y) :
    ∃ q : Seminorm 𝕜 E, ∀ n x, q (j n x) = p n x := by
  classical
  have mono := StrictSystem.increasing j h
  have agree {n m : ℕ} (le : n ≤ m) (x : F n) (y : F m)
      (eq : j n x = j m y) : p n x = p m y := by
    induction m, le using Nat.le_induction with
    | base => rw [h.injective n eq]
    | succ m hm ih =>
      obtain ⟨z, hz⟩ := mono hm (show j n x ∈ (j n).range from ⟨x, rfl⟩)
      exact (ih z hz.symm).trans (hs m z y (hz.trans eq))
  let idx (x : E) := Nat.find (h.cover x)
  have rep (x : E) : ∃ y, j (idx x) y = x := Nat.find_spec (h.cover x)
  choose lift hlift using rep
  let f (x : E) := p (idx x) (lift x)
  have hf (n : ℕ) (x : F n) : f (j n x) = p n x :=
    agree (Nat.find_min' (h.cover (j n x)) (m := n) ⟨x, rfl⟩) _ _ (hlift _)
  refine ⟨Seminorm.of f ?_ ?_, hf⟩
  · intro x y
    obtain ⟨n, hx⟩ := h.cover x
    obtain ⟨m, hy⟩ := h.cover y
    obtain ⟨a, rfl⟩ := mono (le_max_left n m) hx
    obtain ⟨b, rfl⟩ := mono (le_max_right n m) hy
    rw [← map_add, hf, hf, hf]
    exact map_add_le_add _ _ _
  · intro c x
    obtain ⟨n, a, rfl⟩ := h.cover x
    rw [← map_smul, hf, hf, map_smul_eq_mul]

theorem unbounded : StrictEscapeSpec.Unbounded := by
  classical
  intro 𝕜 _ E _ _ F _ _ _ _ _ j _ H B hB
  obtain ⟨p, hp, hs, hb⟩ := sequence j H.1 B
  obtain ⟨q, hq⟩ := glue j H.1 p hs
  have hstep (n : ℕ) : Continuous (q.comp (j n)) := by
    have eq : q.comp (j n) = p n := by
      ext x
      exact hq n x
    rw [eq]
    exact hp n
  refine ⟨q, H.2.continuous_seminorm ⟨q, hstep⟩, ?_⟩
  intro C
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨x, hx, hout⟩ := hB N
  have cov := H.1.cover x
  have hmin : N < Nat.find cov := by
    by_contra! le
    exact hout (StrictSystem.increasing j H.1 le (Nat.find_spec cov))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hmin))
  have mem : x ∈ (j (n+1)).range := by
    have hm := Nat.find_spec cov
    rw [hn] at hm
    exact hm
  have out : x ∉ (j n).range := by
    intro hx'
    have := Nat.find_min' cov hx'
    omega
  obtain ⟨y, hy⟩ := mem
  obtain ⟨z, hz, hlarge⟩ := hb n ⟨y, hy ▸ hx, hy ▸ out⟩
  refine ⟨j (n+1) z, hz, ?_⟩
  rw [hq]
  exact hN.trans_le ((Nat.cast_le.mpr (show N ≤ n by omega)).trans hlarge)

end JointAnalysis.AN07.StrictEscape
