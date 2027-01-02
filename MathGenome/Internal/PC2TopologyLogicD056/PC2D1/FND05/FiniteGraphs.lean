import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FiniteGraphs
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02

namespace PC2D1.FND05.FiniteGraphs
open Enumeration Register C02_01 EnumConversions

private abbrev Query := (ℕ × ℕ) × ℕ

/-- Wait for a successful stage, then run program c on the original input. -/
private theorem gated (c : ℕ) (R : Query → Prop) (hr : PrimrecPred R) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e x y,
      y ∈ phi (t e) x ↔ (∃ s, R ((e,x),s)) ∧ y ∈ phi c x := by
  obtain ⟨d,h⟩ := hr
  let p : ℕ × ℕ → (ℕ →. Bool) := fun q s => Part.some (decide (R (q,s)))
  have hp : Partrec₂ p := h.to_comp
  let f := fun e x => (Nat.rfind (p (e,x))).bind fun _ => phi c x
  have hg : Partrec (fun q : Query => phi c q.1.2) :=
    C01_06.universal.comp (.const c) (.comp .snd .fst)
  have hf : Partrec₂ f := (Partrec.rfind hp).bind (g := fun (q : ℕ × ℕ) (_ : ℕ) => phi c q.2) hg.to₂
  obtain ⟨t,ct,ht⟩ := uniformIndex hf
  refine ⟨t,ct,fun e x y => ?_⟩
  rw [ht]
  simp only [f, Part.mem_bind_iff, exists_and_right, ← Part.dom_iff_mem]
  rw [Nat.rfind_dom]
  simp [p]

private theorem stage (b x : ℕ) : (∃ s, x ∈ WStage b s) ↔ x ∈ W b := by
  rw [← Set.mem_iUnion, (stagesProof.2 b).2.2]

private theorem diag (e : ℕ) : (∃ s, e ∈ WStage e s) ↔ e ∈ K := stage e e

private theorem test (b : ℕ) : PrimrecPred (fun q : Query => q.1.2 ∈ WStage b q.2) :=
  stagesProof.1.comp (.pair (.const b) (.pair .snd (.comp .snd .fst)))

private theorem diagonalTest : PrimrecPred (fun q : Query => q.1.1 ∈ WStage q.1.1 q.2) :=
  stagesProof.1.comp (.pair (.comp .fst .fst) (.pair .snd (.comp .fst .fst)))

theorem waiting : Spec.waiting := by
  intro b c sub
  obtain ⟨t,ct,ht⟩ := gated c _ ((test b).or diagonalTest)
  refine ⟨t,ct,fun e => ⟨fun hn => funext fun x => Part.ext fun y => ?_,
    fun hk => funext fun x => Part.ext fun y => ?_⟩⟩
  · rw [ht, exists_or, stage, diag, or_iff_left hn]
    have inc (z) (hz : z ∈ phi b x) : z ∈ phi c x :=
      (memGraph _ _ _).mp (sub ((memGraph _ _ _).mpr hz))
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp hx
      exact (Part.mem_unique (inc z hz) hy) ▸ hz
    · exact fun hy => ⟨Part.dom_iff_mem.mpr ⟨y,hy⟩,inc y hy⟩
  · rw [ht, exists_or, diag]
    simp [hk]

theorem cutoff : Spec.cutoff := by
  intro b
  obtain ⟨t,ct,ht⟩ := gated b _ ((test b).and diagonalTest.not)
  refine ⟨t,ct,fun e => ⟨fun hn => funext fun x => Part.ext fun y => ?_,fun hk => ?_⟩⟩
  · rw [ht]
    refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
    obtain ⟨s,hs⟩ := (stage b x).mpr (Part.dom_iff_mem.mpr ⟨y,hy⟩)
    exact ⟨s,hs,fun h => hn ((diag e).mp ⟨s,h⟩)⟩
  · obtain ⟨s,hs⟩ := (diag e).mpr hk
    refine ⟨((stagesProof.2 b).1 s).subset ?_,fun u hu => ((ht e _ _).mp hu).2⟩
    intro x hx
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hx
    obtain ⟨⟨r,hr,hn⟩,_⟩ := (ht e x y).mp hy
    exact (stagesProof.2 b).2.1 (le_of_not_ge fun h => hn ((stagesProof.2 e).2.1 h hs)) hr

private theorem positive {I : Set ℕ} (hi : CE I) {t : ℕ → ℕ} (ct : Computable t)
    (h : ∀ e, e ∉ K → t e ∈ I) : ∃ e ∈ K, t e ∈ I := by
  by_contra hn
  apply C02_02.notCEComplK
  have eq : Kᶜ = t ⁻¹' I := Set.ext fun e =>
    ⟨h e, fun he hk => hn ⟨e,hk,he⟩⟩
  rw [eq]
  exact operations.2.1 t ct I hi

theorem upward : Spec.upward := by
  intro I hi he b c hb sub
  obtain ⟨t,ct,ht⟩ := waiting b c sub
  obtain ⟨e,hk,hm⟩ := positive hi ct fun e hn => (he _ _ ((ht e).1 hn)).mpr hb
  exact (he _ _ ((ht e).2 hk)).mp hm

theorem finiteRestriction : Spec.finiteRestriction := by
  intro I hi he b hb
  obtain ⟨t,ct,ht⟩ := cutoff b
  obtain ⟨e,hk,hm⟩ := positive hi ct fun e hn => (he _ _ ((ht e).1 hn)).mpr hb
  exact ⟨t e,hm,(ht e).2 hk⟩

end PC2D1.FND05.FiniteGraphs
