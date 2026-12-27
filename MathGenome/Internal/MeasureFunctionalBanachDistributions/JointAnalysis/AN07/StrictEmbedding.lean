import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrictSystem
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_01

open Topology
namespace JointAnalysis.AN07.StrictEmbedding

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  {F : ℕ → Type*} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
  [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
  {j : ∀ n, F n →ₗ[𝕜] E}

theorem inclusion (h : StrictChain j) {n m : ℕ} (hn : n ≤ m) :
    ∃ i : F n →ₗ[𝕜] F m, IsClosedEmbedding i ∧ (j m).comp i = j n := by
  induction hn with
  | refl => exact ⟨LinearMap.id, .id, rfl⟩
  | @step k _ ih =>
    obtain ⟨a, ha, ea⟩ := ih
    obtain ⟨b, hb, eb⟩ := h.successor k
    exact ⟨b.comp a, hb.comp ha, by rw [← LinearMap.comp_assoc, eb, ea]⟩

theorem extendAlong {X Y : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y] [TopologicalSpace Y]
    (h : ExpandedFA.P1.LCS 𝕜 Y) (i : X →ₗ[𝕜] Y) (hi : IsEmbedding i)
    (p : Seminorm 𝕜 X) (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 Y, Continuous q ∧ ∀ x, q (i x) = p x := by
  let e := LinearEquiv.ofInjective i hi.injective
  have hc : Continuous e.symm := by
    apply hi.isInducing.continuous_iff.mpr
    have he : i ∘ e.symm = Subtype.val := funext fun x =>
      congrArg Subtype.val (e.apply_symm_apply x)
    rw [he]
    exact continuous_subtype_val
  obtain ⟨q, hq, eq⟩ := D02_04.extension h (LinearMap.range i)
    (p.comp e.symm.toLinearMap) (hp.comp hc)
  refine ⟨q, hq, fun x => ?_⟩
  exact (eq (e x)).trans (congrArg p (e.symm_apply_apply x))

section
variable [TopologicalSpace E]

/-- Assemble compatible seminorms on any cofinal increasing subsequence. -/
theorem glue (h : IsStrictSystem j) (s : ℕ → ℕ) (hs : Monotone s)
    (cof : ∀ m, ∃ k, m ≤ s k) (p : ∀ k, Seminorm 𝕜 (F (s k)))
    (hp : ∀ k, Continuous (p k))
    (step : ∀ k x y, j (s k) x = j (s (k+1)) y → p k x = p (k+1) y) :
    ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ k x, q (j (s k) x) = p k x := by
  have inc := StrictSystem.increasing j h.1
  have compat {k l : ℕ} (kl : k ≤ l) (x : F (s k)) (y : F (s l))
      (e : j (s k) x = j (s l) y) : p k x = p l y := by
    induction kl with
    | refl => rw [h.1.injective _ e]
    | @step m km ih =>
      obtain ⟨z, ez⟩ := inc (hs km) (LinearMap.mem_range_self (j (s k)) x)
      exact (ih z ez.symm).trans (step m z y (ez.trans e))
  have cover (x : E) : ∃ k, ∃ y, j (s k) y = x := by
    obtain ⟨m, hm⟩ := h.1.cover x
    obtain ⟨k, hk⟩ := cof m
    exact ⟨k, inc hk hm⟩
  choose a b hab using cover
  let f (x : E) := p (a x) (b x)
  have eq (k) (x : F (s k)) : f (j (s k) x) = p k x := by
    rcases le_total (a (j (s k) x)) k with hl | hl
    · exact compat hl _ _ (hab _)
    · exact (compat hl _ _ (hab _).symm).symm
  have add (x y : E) : f (x + y) ≤ f x + f y := by
    let k := max (a x) (a y)
    obtain ⟨u, hu⟩ := inc (hs (show a x ≤ k from le_max_left _ _))
      (show x ∈ LinearMap.range (j (s (a x))) from ⟨b x, hab x⟩)
    obtain ⟨v, hv⟩ := inc (hs (show a y ≤ k from le_max_right _ _))
      (show y ∈ LinearMap.range (j (s (a y))) from ⟨b y, hab y⟩)
    rw [← hu, ← hv, ← map_add, eq, eq, eq]
    exact map_add_le_add _ _ _
  have smul (c : 𝕜) (x : E) : f (c • x) = ‖c‖ * f x := by
    rw [← hab x]
    rw [← map_smul, eq, eq, map_smul_eq_mul]
  let q : Seminorm 𝕜 E := Seminorm.of f add smul
  have hc (m) : Continuous (q.comp (j m)) := by
    obtain ⟨k, hk⟩ := cof m
    obtain ⟨i, hi, ei⟩ := inclusion h.1 hk
    have e : ⇑(q.comp (j m)) = p k ∘ i := by
      rw [← ei]
      exact funext fun x => eq k (i x)
    rw [e]
    exact (hp k).comp hi.continuous
  exact ⟨q, h.2.continuous_seminorm ⟨q, hc⟩, eq⟩

end
theorem extension (j : ∀ n, F n →ₗ[𝕜] E) [t : TopologicalSpace E]
    (h : IsStrictSystem j) (n : ℕ) (p : Seminorm 𝕜 (F n)) (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ x, q (j n x) = p x := by
  let P (k : ℕ) := {r : Seminorm 𝕜 (F (n+k)) // Continuous r}
  have nextP (k : ℕ) (r : P k) : ∃ u : P (k+1), ∀ x y,
      j (n+k) x = j (n+(k+1)) y → r.val x = u.val y := by
    obtain ⟨i, hi, ei⟩ := h.1.successor (n+k)
    obtain ⟨u, hu, eu⟩ := extendAlong (h.1.lcs _) i hi.isEmbedding r.val r.property
    refine ⟨⟨u, hu⟩, fun x y e => ?_⟩
    have hy : i x = y := h.1.injective _ ((LinearMap.congr_fun ei x).trans e)
    exact (eu x).symm.trans (congrArg u hy)
  choose nextP' hn using nextP
  let r : ∀ k, P k := Nat.rec (motive := P) ⟨p, hp⟩ nextP'
  obtain ⟨q, hq, eq⟩ := glue h (fun k => n+k) (fun _ _ hl => Nat.add_le_add_left hl n)
    (fun m => ⟨m, Nat.le_add_left _ _⟩) (fun k => (r k).val)
    (fun k => (r k).property) (fun k => hn k (r k))
  exact ⟨q, hq, eq 0⟩

theorem embedding (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E]
    (h : IsStrictSystem j) (n : ℕ) : IsEmbedding (j n) := by
  let := (h.1.lcs n).1.1
  let := h.1.hausdorff n
  let := h.2.isTopologicalAddGroup
  have hj : Continuous (j n) :=
    (h.2.continuous_iff_continuous_comp (j n)).mpr fun p => p.property n
  let e := LinearEquiv.ofInjective (j n) (h.1.injective n)
  have he : Continuous e := hj.subtype_mk _
  have hi : Continuous e.symm := by
    have hw := (C02_01.converse 𝕜 (F n) (h.1.lcs n)).1
    apply (hw.continuous_iff_continuous_comp e.symm.toLinearMap).mpr
    intro p
    obtain ⟨q, hq, eq⟩ := extension j h n p.val p.property
    have heq : ⇑(p.val.comp e.symm.toLinearMap) = q ∘ Subtype.val := by
      funext x
      obtain ⟨y, rfl⟩ := e.surjective x
      exact (congrArg p.val (e.symm_apply_apply y)).trans (eq y).symm
    change Continuous (p.val.comp e.symm.toLinearMap)
    rw [heq]
    exact hq.comp continuous_subtype_val
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_leftInverse e.symm_apply_apply hi he)

theorem closedSteps (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E]
    (h : IsStrictSystem j) : T2Space E ∧ ∀ n, IsClosedEmbedding (j n) := by
  constructor
  · let := h.2.isTopologicalAddGroup
    have sep : ∀ x : E, x ≠ 0 → ∃ p : StepSeminorms j, p.val x ≠ 0 := by
      intro x hx
      obtain ⟨n, y, rfl⟩ := h.1.cover x
      let := h.1.hausdorff n
      have hy : y ≠ 0 := fun e => hx (by rw [e, map_zero])
      obtain ⟨p, hp⟩ := (C02_01.converse 𝕜 (F n) (h.1.lcs n)).2.2 y hy
      obtain ⟨q, hq, eq⟩ := extension j h n p.val p.property
      exact ⟨⟨q, fun m => hq.comp (embedding j h m).continuous⟩, (eq y).symm ▸ hp⟩
    let := h.2.T1_of_separating sep
    infer_instance
  · intro n
    refine ⟨embedding j h n, isClosed_of_closure_subset ?_⟩
    intro x hx
    obtain ⟨k, hk⟩ := h.1.cover x
    let m := max n k
    obtain ⟨y, rfl⟩ := StrictSystem.increasing j h.1 (show k ≤ m from le_max_right _ _) hk
    obtain ⟨i, hi, ei⟩ := inclusion h.1 (show n ≤ m from le_max_left _ _)
    have e : j m '' Set.range i = Set.range (j n) := by
      rw [← Set.range_comp, ← ei]
      rfl
    have hc := (embedding j h m).isInducing.closure_eq_preimage_closure_image (Set.range i)
    rw [e, hi.isClosed_range.closure_eq] at hc
    rw [← e]
    exact ⟨y, hc.symm ▸ (show y ∈ j m ⁻¹' closure (Set.range (j n)) from hx), rfl⟩

end JointAnalysis.AN07.StrictEmbedding
