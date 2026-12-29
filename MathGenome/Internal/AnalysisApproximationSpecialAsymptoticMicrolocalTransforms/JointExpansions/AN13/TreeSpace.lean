import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TreeSpace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.HaarCube
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate
namespace JointExpansions.AN13.Grid
open private below nonempty_box from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GridFacts
variable {d : ℕ}

private theorem splitConstant (t : Tree d) (p q r : Cube d) (e : Bits d)
    (hq : q ∈ splitsFrom t p)
    (hr : r ∈ leavesFrom t p ∨
      (r ∈ splitsFrom t p ∧ q.level ≤ r.level ∧ q ≠ r)) :
    ∃ a, ∀ x ∈ box r, haar q e x = a := by
  induction t generalizing p with
  | leaf => simp [splitsFrom] at hq
  | split t ih =>
    simp only [splitsFrom, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hq
    have branch : ∃ c, r ∈ leavesFrom (t c) (child p c) ∨
        (r ∈ splitsFrom (t c) (child p c) ∧ q.level ≤ r.level ∧ q ≠ r) := by
      simp only [leavesFrom, splitsFrom, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at hr
      rcases hr with ⟨c,h⟩ | ⟨h | ⟨c,h⟩,hle,hn⟩
      · exact ⟨c,.inl h⟩
      · subst r
        rcases hq with hq | ⟨b,hb⟩
        · contradiction
        have h : p.level + 1 ≤ q.level := (below (t b) (child p b) q (.inr hb)).2
        omega
      · exact ⟨c,.inr ⟨h,hle,hn⟩⟩
    obtain ⟨c,hc⟩ := branch
    have sub := (below (t c) (child p c) r (hc.imp_right And.left)).1
    rcases hq with hq | ⟨b,hb⟩
    · subst q
      obtain ⟨a,ha⟩ := (haarLocal p e).2.1 c
      exact ⟨a,fun x hx => ha x (sub hx)⟩
    by_cases h : b = c
    · subst b
      exact ih c _ hb hc
    have dis := Disjoint.mono (below (t b) (child p b) q (.inr hb)).1 sub
      ((childrenPartition p).2.2 h)
    exact ⟨0,fun x hx => (haarLocal q e).1 x (fun h' => Set.disjoint_left.mp dis h' hx)⟩

private theorem rootHaar : treeHaar (d := d) .leaf none = haar (root d) 0 := by
  rw [haarParent]
  simp [treeHaar,root,box,omega]

private theorem treeLp (t : Tree d) (i : TreeIndex t) :
    MemLp (treeHaar t i) 2 volume := by
  cases i with
  | none =>
    change MemLp (treeHaar (d := d) .leaf none) 2 volume
    rw [rootHaar]
    exact (haarLocal _ _).2.2.1
  | some i => exact (haarLocal i.1.val i.2.val).2.2.1

private theorem vanish (q : Cube d) (e : Bits d) (he : e ≠ 0)
    (g : Point d → ℝ) (h : ∃ a, ∀ x ∈ box q, g x = a) :
    (∫ x, g x * haar q e x) = 0 := by
  obtain ⟨a,ha⟩ := h
  have eq : (fun x => g x * haar q e x) = fun x => a * haar q e x := by
    funext x
    by_cases hx : x ∈ box q
    · rw [ha x hx]
    · simp [(haarLocal q e).1 x hx]
  rw [eq, integral_const_mul, (haarLocal q e).2.2.2 he, mul_zero]

theorem treeGram (t : Tree d) (i j : TreeIndex t) :
    (∫ x, treeHaar t i x * treeHaar t j x) = if i = j then 1 else 0 := by
  have hc (q : Cube d) : ∃ a, ∀ x ∈ box q, treeHaar t none x = a :=
    ⟨1,fun x hx => Set.indicator_of_mem (box_subset_omega q hx) (fun _ => (1 : ℝ))⟩
  rcases i with _ | ⟨⟨q,hq⟩,⟨e,he⟩⟩ <;> rcases j with _ | ⟨⟨r,hr⟩,⟨f,hf⟩⟩
  · have h : treeHaar t none = haar (root d) 0 := rootHaar
    rw [h,haarGram,ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right (by simp)]
    exact vanish r f hf _ (hc r)
  · rw [ite_eq_right (by simp)]
    simp_rw [mul_comm]
    exact vanish q e he _ (hc q)
  · simp only [treeHaar, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq]
    by_cases h : q = r
    · subst r
      simpa using haarGram q e f
    rw [ite_eq_right (fun eq => h eq.1)]
    rcases le_total q.level r.level with hl | hl
    · exact vanish r f hf _ (splitConstant t (root d) q r e hq (.inr ⟨hr,hl,h⟩))
    · simpa only [mul_comm] using vanish q e he (haar r f) (splitConstant t (root d) r q f hr (.inr ⟨hq,hl,Ne.symm h⟩))

variable (t : Tree d) (K : Type) [RCLike K]

private def vector (i : TreeIndex t) : leafSpace K t := by
  refine ⟨fun x => (treeHaar t i x : K), ?_, ?_⟩
  · intro x hx
    cases i with
    | none => simp [treeHaar,hx]
    | some i =>
      have h : x ∉ box i.1.val := fun h => hx (box_subset_omega _ h)
      simp [treeHaar,(haarLocal i.1.val i.2.val).1 x h]
  · intro q hq x hx y hy
    cases i with
    | none => simp [treeHaar,box_subset_omega q hx,box_subset_omega q hy]
    | some i =>
      obtain ⟨a,ha⟩ := splitConstant t (root d) i.1.val q i.2.val i.1.property (.inl hq)
      simp [treeHaar,ha x hx,ha y hy]

private theorem independent : LinearIndependent K (vector t K) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hz (x : Point d) : ∑ j, a j * (treeHaar t j x : K) = 0 := by
    have h := congrArg (fun v : leafSpace K t => v.val x) ha
    simpa [Submodule.coe_sum,Finset.sum_apply,vector] using h
  have hzero (x : Point d) :
      ∑ j, ((treeHaar t i x * treeHaar t j x : ℝ) : K) * a j = 0 := by
    rw [← mul_zero (treeHaar t i x : K), ← hz x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [RCLike.ofReal_mul]
    ring
  have h := congrArg (fun f : Point d → K => ∫ x, f x) (funext hzero)
  rw [integral_finsetSum,integral_zero] at h
  · simp only [integral_mul_const,integral_ofReal,treeGram, apply_ite RCLike.ofReal,
      RCLike.ofReal_one, RCLike.ofReal_zero, ite_mul, one_mul, zero_mul] at h
    rwa [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)] at h
  · intro j _
    exact ((treeLp t i).integrable_mul (treeLp t j)).ofReal.mul_const (a j)

theorem treeIndexCard : Fintype.card (TreeIndex t) = complexity t := by
  rw [(leafPartition t).2.2]
  have h : Fintype.card {e : Bits d // e ≠ 0} = 2 ^ d - 1 := by
    simpa only [(childrenPartition (root d)).1,Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun e : Bits d => e = 0)
  unfold TreeIndex
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_coe,h,mul_comm,add_comm]

theorem treeBasis :
    (∃ B : Module.Basis (TreeIndex t) K (leafSpace K t),
      (∀ i x, (B i).val x = (treeHaar t i x : K)) ∧
      (∀ i j, (∫ x, conj ((B i).val x) * (B j).val x ∂volume) =
        if i = j then 1 else 0)) ∧
    Module.finrank K (leafSpace K t) = complexity t := by
  choose pt hpt using fun q : ↥(leaves t) => nonempty_box q.val
  let ev : leafSpace K t →ₗ[K] (↥(leaves t) → K) :=
    { toFun := fun f q => f.val (pt q)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective ev := by
    intro f g h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ omega d
    · obtain ⟨q,hq,hx⟩ := ((leafPartition t).1 x).mp hx
      let r : ↥(leaves t) := ⟨q,hq⟩
      rw [f.property.2 q hq x hx _ (hpt r),g.property.2 q hq x hx _ (hpt r)]
      exact congrFun h r
    · rw [f.property.1 x hx,g.property.1 x hx]
  let _ := FiniteDimensional.of_injective ev inj
  have upper := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at upper
  have hi := independent t K
  have eq : Fintype.card (TreeIndex t) = Module.finrank K (leafSpace K t) :=
    le_antisymm hi.fintype_card_le_finrank (by rw [treeIndexCard]; exact upper)
  refine ⟨⟨basisOfLinearIndependentOfCardEqFinrank hi eq, ?_, ?_⟩,eq.symm.trans (treeIndexCard t)⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    intros; rfl
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    intro i j
    change (∫ x, conj (treeHaar t i x : K) * (treeHaar t j x : K)) = _
    simp only [RCLike.conj_ofReal, ← RCLike.ofReal_mul, integral_ofReal, treeGram]
    split <;> simp

end JointExpansions.AN13.Grid
