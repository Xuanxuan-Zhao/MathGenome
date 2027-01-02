import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ArithSubAgreement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SyntaxCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.ArithCodes
open Arithmetic SyntaxCodes HilbertSyntax Function FirstOrder
open FOL.Formula (leafCode alphaCode)
open private trel tcomp tcong relCons from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
variable {P : List ℕ}

private theorem pushEnv (x : ℕ) (r : Tm P) (m i : ℕ) (g : List ℕ) :
    env x r m (i :: g) = update (env x r m g) i (.var (fresh m g)) := by
  funext z
  by_cases h : z = i
  · simp [h, env, fresh]
  rw [update_of_ne h]
  by_cases hz : z ∈ g <;> simp [env,h,Ne.symm h,hz]

private theorem termRel (s : Tm P) (σ τ : ℕ → Tm P) (g d : List ℕ)
    (h : ∀ z ∈ s.varFinset, (σ z).relabel (leafCode g) = (τ z).relabel (leafCode d)) :
    (s.subst σ).relabel (leafCode g) = (s.subst τ).relabel (leafCode d) := by
  rw [trel, tcomp, trel (s.subst τ), tcomp]
  apply tcong
  intro z hz
  simpa only [trel] using h z hz

private theorem memAll (a : Fm P) (z : ℕ) (hz : z ∈ a.fv) : z ∈ indicesF a := by
  rw [← mem_fvList] at hz
  induction a <;> simp [fvList,indicesF] at * <;> grind

private theorem belowMax (l : List ℕ) (z : ℕ) (h : z ∈ l) : z ≤ l.foldr max 0 := by
  induction l <;> simp_all <;> grind

-- Compare the two substitutions under their respective stacks of output names.
private theorem walkRel (x : ℕ) (r : Tm P) (m : ℕ) (a : Fm P)
    (σ : ℕ → Tm P) (g d l : List ℕ)
    (h : ∀ z ∈ a.fv,
      (σ z).relabel (leafCode g) = (env x r m l z).relabel (leafCode d) ∧
      ∀ y ∈ (env x r m l z).varFinset, y < fresh m l) :
    (a.subst σ).toFOL.alphaCode g =
      (walk (env x r m) (fresh m) a l).toFOL.alphaCode d := by
  induction a generalizing σ g d l with
  | atom p ts =>
    simp only [Formula.subst, Formula.toFOL, walk, alphaCode]
    congr 1
    funext i
    exact termRel _ _ _ _ _ fun z hz =>
      (h z (by simp [Formula.fv, Formula.toFOL, FOL.Formula.fv]; exact ⟨i,hz⟩)).1
  | equal s t =>
    simp only [Formula.subst, Formula.toFOL, walk, alphaCode]
    rw [termRel s σ (env x r m l) g d (fun z hz => (h z (Finset.mem_union_left _ hz)).1),
        termRel t σ (env x r m l) g d (fun z hz => (h z (Finset.mem_union_right _ hz)).1)]
  | neg a ih =>
    simp only [Formula.subst, Formula.toFOL, walk, FOL.Formula.neg, alphaCode]
    rw [ih σ g d l (fun z hz => h z (Finset.mem_union_left _ hz))]
  | imp a b ia ib =>
    simp only [Formula.subst, Formula.toFOL, walk, alphaCode]
    rw [ia σ g d l (fun z hz => h z (Finset.mem_union_left _ hz)),
        ib σ g d l (fun z hz => h z (Finset.mem_union_right _ hz))]
  | all i a ih =>
    simp only [Formula.subst, Formula.toFOL, walk, alphaCode]
    congr 1
    apply ih
    intro z hz
    rw [pushEnv]
    by_cases ne : z = i
    · simp [ne, leafCode, fresh]
    rw [update_of_ne ne, update_of_ne ne]
    have hm := Finset.mem_erase.mpr ⟨ne,hz⟩
    obtain ⟨he,hb⟩ := h z hm
    constructor
    · have hn : fresh m l ∉ (env x r m l z).varFinset :=
        fun hy => Nat.lt_irrefl _ (hb _ hy)
      rw [relCons _ _ _ (FOL.SubProof.fresh a.toFOL i σ z hm), relCons _ _ _ hn, he]
    · intro y hy
      exact Nat.lt_succ_of_lt (hb y hy)

private theorem walkAlpha (x : ℕ) (r : Tm P) (a : Fm P) :
    let m := max (maximum P (term r)) (maximum P (form a)) + 1
    (a.inst x r).Alpha (walk (env x r m) (fresh m) a []) := by
  intro m
  apply walkRel x r m a (FOL.single x r) [] [] []
  intro z hz
  simp only [env, List.not_mem_nil, ↓reduceIte, true_and]
  intro y hy
  change y < max (maximum P (term r)) (maximum P (form a)) + 1
  apply Nat.lt_succ_of_le
  by_cases he : z = x
  · simp [FOL.single, he] at hy
    apply le_trans _ (le_max_left _ _)
    unfold maximum
    rw [(term_queries r x).1]
    exact belowMax _ _ ((mem_indices r y).mpr hy)
  · simp [FOL.single, he] at hy
    subst y
    apply le_trans _ (le_max_right _ _)
    unfold maximum
    rw [(form_queries a x).1]
    exact belowMax _ _ (memAll a z hz)

theorem insertAgreement : Spec.insertAgreement := by
  intro P x r
  by_cases hr : r.varFinset = ∅
  · have hc : ∀ k, insertCode P (x,term r) k = SyntaxCodes.subst P (x,term r) k := by
      intro k
      simp [insertCode, closed, validT, parseT, hr]
    obtain ⟨ht,hf⟩ := agreement P x r hr
    refine ⟨fun t => (hc _).trans (ht t), ?_, fun _ => hc⟩
    intro a
    exact ⟨a.inst x r, (hc _).trans (hf a).2, rfl⟩
  · refine ⟨?_, ?_, fun h => (hr h).elim⟩
    · intro t
      simp [insertCode, closed, validT, parseT, hr]
    · intro a
      have ht : ¬ validT P (form a) := disjoint _ _
      have hv : validT P (term r) := by simp [validT, parseT]
      refine ⟨_, ?_, walkAlpha x r a⟩
      simp [insertCode, closed, hv, ht, validF, parseF, parseT, hr]

end PC2D1.FND04.ArithCodes
