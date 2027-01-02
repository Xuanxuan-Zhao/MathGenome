import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankBound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankMaps

namespace PC2D1.FND06.C02_08
open FND05.SequenceTrees Analytic RankMaps RankBound C02_01 Set TreeOrder
open scoped Ordinal Classical
universe u v
variable {X : Type u} [MeasurableSpace X]

theorem normalize : Expected.normalize.{u,v} := RankBound.normalize

private lemma allM {ι : Type} [Countable ι] {p : X → ι → Prop}
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext; simp]
  exact MeasurableSet.iInter h

private lemma impM {p q : X → Prop} (h : MeasurableSet {x | p x})
    (k : MeasurableSet {x | q x}) : MeasurableSet {x | p x → q x} := by
  simpa only [← Set.ofPred_or, Set.compl_ofPred, imp_iff_not_or] using h.compl.union k

private lemma andM {p q : X → Prop} (h : MeasurableSet {x | p x})
    (k : MeasurableSet {x | q x}) : MeasurableSet {x | p x ∧ q x} := h.inter k

private lemma vary {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : X → ι → Prop) {f : X → ι} (hf : Measurable f)
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | p x (f x)} := by
  rw [show {x | p x (f x)} = {x | ∀ i, f x = i → p x i} by ext; simp]
  exact allM fun i => impM (hf (measurableSet_singleton i)) (h i)

private lemma childM {T : X → Rooted} (h : BorelFamily T) (s t : Node) :
    MeasurableSet {x | Child (T x) s t} := by
  by_cases e : ∃ i : ℕ, s = t ++ [i]
  · simpa [Child,e] using h s
  · simp [Child,e]

private lemma pull {Y : Type v} [MeasurableSpace Y] {T : X → Rooted} (h : BorelFamily T)
    {f : Y → X} (hf : Measurable f) : BorelFamily (fun y => T (f y)) :=
  fun s => hf (h s)

variable [StandardBorelSpace X]

private lemma projectM {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (p : X → Y → Prop) (h : MeasurableSet {z : X × Y | p z.1 z.2}) :
    standardAnalytic {x | ∃ y, p x y} := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  rw [standardAnalytic_iff, show {x | ∃ y, p x y} =
      Prod.fst '' {z : X × Y | p z.1 z.2} by ext; simp]
  exact analytic_projection (analytic_of_borel h)

local instance nodeSpace : MeasurableSpace Node := ⊤
local instance nodeDiscrete : DiscreteMeasurableSpace Node := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem coding (S T : X → Rooted) (hs : BorelFamily S) (ht : BorelFamily T) :
    standardAnalytic {x | Weak (S x) (T x)} ∧ standardAnalytic {x | Strict (S x) (T x)} := by
  let Z := X × (Node → Node)
  have a : BorelFamily (fun z : Z => S z.1) := pull hs measurable_fst
  have b : BorelFamily (fun z : Z => T z.1) := pull ht measurable_fst
  have ev (s : Node) : Measurable (fun z : Z => z.2 s) :=
    (measurable_pi_apply s).comp measurable_snd
  have m : MeasurableSet {z : Z | Preserves (S z.1) (T z.1) z.2} := by
    unfold Preserves
    apply andM
    · apply allM
      intro s
      exact impM (a s) (vary (fun z : Z => fun t => t ∈ (T z.1).val.val) (ev s) b)
    · apply allM
      intro s
      apply allM
      intro t
      exact impM (childM a s t) (vary (fun (z : Z) (i : Node × Node) =>
        Child (T z.1) i.1 i.2) ((ev s).prodMk (ev t)) (fun i => childM b i.1 i.2))
  constructor
  · unfold Weak
    apply projectM
    exact andM m (measurableSet_eq_fun (ev []) measurable_const)
  · unfold Strict
    apply projectM
    exact andM m (vary (fun (z : Z) i => Child (T z.1) i []) (ev []) (fun i => childM b i []))

private noncomputable def step (f : ℕ → Ordinal.{0}) : Option Ordinal.{0} → ℕ → Option Ordinal.{0}
  | none, _ => none
  | some a, i => if f i < a then some (f i) else none

private lemma dead (f : ℕ → Ordinal.{0}) (s : Node) :
    s.foldl (step f) none = none := by
  induction s with
  | nil => rfl
  | cons i s ih => exact ih

theorem cutoff : Expected.cutoff := by
  intro b hb
  obtain ⟨f,hf⟩ := countable_iff_exists_subset_range.mp (Cardinal.countable_Iio_of_lt_omega_one hb)
  let d := fun s : Node => s.foldl (step f) (some b)
  let T : Rooted := ⟨⟨{s | d s ≠ none}, by
    rintro s _ ⟨t,rfl⟩ h e
    apply h
    change d s = none at e
    unfold d at *
    rw [List.foldl_append,e,dead]⟩, by exact Option.some_ne_none b⟩
  let v := fun s => (d s).getD 0
  have next (s : Node) (i : ℕ) : d (s ++ [i]) = step f (d s) i := by
    simp [d]
  have less : ∀ ⦃u s⦄, Child T u s → v u < v s := by
    rintro _ s ⟨h,i,rfl⟩
    change d (s ++ [i]) ≠ none at h
    unfold v
    rw [next] at h ⊢
    cases e : d s with
    | none => simp [e,step] at h
    | some a =>
      rw [e] at h
      by_cases k : f i < a
      · simp [step,k]
      · simp [step,k] at h
  have wf : WellFounded (Child T) := (InvImage.wf v wellFounded_lt).mono less
  have eq : ∀ s, v s ≤ b → nodeRank T s = v s := by
    intro s
    induction s using wf.induction with
    | h s ih =>
      intro hs
      apply le_antisymm
      · rw [rank_eq T s (wf.apply s)]
        apply Ordinal.iSup_le
        rintro ⟨u,hu⟩
        exact Order.succ_le_iff.mpr ((ih u hu ((less hu).le.trans hs)).trans_lt (less hu))
      · by_contra! h
        obtain ⟨i,hi⟩ := hf (show nodeRank T s ∈ Iio b from h.trans_le hs)
        have k : f i < v s := by rw [hi]; exact h
        have e : d (s ++ [i]) = some (f i) := by
          rw [next]
          unfold v at k
          cases he : d s with
          | none => simp [he] at k
          | some a =>
            rw [he] at k
            exact ite_eq_left k
        have c : Child T (s ++ [i]) s := ⟨by change d _ ≠ none; simp [e],i,rfl⟩
        have l := rank_lt (wf.apply s) c
        rw [ih _ c ((less c).le.trans hs), show v (s ++ [i]) = f i by simp [v,e],hi] at l
        exact lt_irrefl _ l
  have hn := (wf_iff T).mp wf
  have er : rootRank T = b := eq [] le_rfl
  refine ⟨T,hn,er,fun S => ?_⟩
  rw [← er]
  exact ⟨weak_iff S T hn, strict_iff S T hn⟩

private def rooted (T : Tr) : Rooted :=
  ⟨⟨insert [] (asTree T).val, by
    intro s t h ht
    rcases ht with rfl | ht
    · exact Or.inl (by simpa using h)
    · exact Or.inr ((asTree T).property h ht)⟩, Or.inl rfl⟩

private lemma sameBody (T : Tr) : body (rooted T).val = body (asTree T) := by
  ext x
  constructor
  · intro hx n
    have k : initial x (n+1) ∈ (asTree T).val :=
      (show initial x (n+1) = [] ∨ _ from hx (n+1)).resolve_left (by
        intro e
        simpa [initial] using congrArg List.length e)
    apply (asTree T).property _ k
    exact ⟨[x n], by unfold initial; rw [List.ofFn_succ_last]; rfl⟩
  · exact fun hx n => Or.inr (hx n)

private lemma reduceZero [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    [ZeroDimensionalSpace X] (P : Set X) (hp : standardCoanalytic P) :
    ∃ T : X → Rooted, BorelFamily T ∧ (∀ x, x ∈ P ↔ ¬ (body (T x).val).Nonempty) := by
  obtain ⟨f,hf,e⟩ := C02_06.reduce_wf P ((standardCoanalytic_iff _).mp hp)
  refine ⟨fun x => rooted (f x), fun s => ?_, fun x => ?_⟩
  · change MeasurableSet {x | s = [] ∨ (f x).val s = true}
    by_cases k : s = []
    · simp [k]
    · simp only [k,false_or]
      exact measurableSet_eq_fun ((continuous_apply s).comp hf.subtype_val).measurable measurable_const
  · rw [sameBody,e]
    rfl

private lemma reduce (P : Set X) (hp : standardCoanalytic P) :
    ∃ T : X → Rooted, BorelFamily T ∧ (∀ x, x ∈ P ↔ ¬ (body (T x).val).Nonempty) := by
  obtain ⟨t,p,e,_⟩ := (show standardAnalytic Pᶜ from hp)
  obtain ⟨q,_,pq,zq,eq,_⟩ := @C01_03.refine_borel X t p ∅ (countable_empty) (by simp)
  exact @reduceZero X _ _ q pq ⟨e.trans eq.symm⟩ zq P hp

private lemma comparisons {T : X → Rooted} (ht : BorelFamily T) {P : Set X}
    (e : ∀ x, x ∈ P ↔ ¬ (body (T x).val).Nonempty) :
    Comparisons P (fun x => rootRank (T x)) := by
  let W := {z : X × X | Weak (T z.1) (T z.2)}
  let S := {z : X × X | Strict (T z.1) (T z.2)}
  have a := coding _ _ (pull ht (measurable_fst (β := X))) (pull ht measurable_snd)
  have b := coding _ _ (pull ht (measurable_snd (α := X))) (pull ht measurable_fst)
  refine ⟨W,(Prod.swap ⁻¹' S)ᶜ,S,(Prod.swap ⁻¹' W)ᶜ,a.1,?_,a.2,?_,?_⟩
  · unfold standardCoanalytic dual
    rw [compl_compl]
    exact b.2
  · unfold standardCoanalytic dual
    rw [compl_compl]
    exact b.1
  intro y hy x
  have ny := (e y).mp hy
  change (Weak (T x) (T y) ↔ _) ∧ (¬ Strict (T y) (T x) ↔ _) ∧
    (Strict (T x) (T y) ↔ _) ∧ (¬ Weak (T y) (T x) ↔ _)
  rw [weak_iff _ _ ny,strict_iff _ _ ny, e x]
  refine ⟨Iff.rfl,?_,Iff.rfl,?_⟩ <;> by_cases h : (body (T x).val).Nonempty
  · simp [h,(into_branch (T y) (T x) h).2]
  · simp [strict_iff _ _ h,ny,h]
  · simp [h,(into_branch (T y) (T x) h).1]
  · simp [weak_iff _ _ h,ny,h]

private lemma bounded {T : X → Rooted} (ht : BorelFamily T) {P : Set X}
    (e : ∀ x, x ∈ P ↔ ¬ (body (T x).val).Nonempty)
    (A : Set X) (ha : A ⊆ P) (han : standardAnalytic A) :
    ∃ b : Ordinal.{0}, b < ω₁ ∧ ∀ x ∈ A, rootRank (T x) < b := by
  let := upgradeStandardBorel X
  let g := fun x => (T x).val
  have hm : Measurable (C02_07.code ∘ g) := by
    apply Measurable.of_eval
    intro s
    apply measurable_to_bool
    convert ht s using 1
    ext x
    simp [C02_07.code,g]
  have hi := analytic_image hm ((standardAnalytic_iff _).mp han)
  rw [Set.image_comp] at hi
  obtain ⟨b,hb,h⟩ := C02_07.tree_bound (g '' A) hi (by
    rintro _ ⟨x,hx,rfl⟩
    exact Set.not_nonempty_iff_eq_empty.mp ((e x).mp (ha hx)))
  refine ⟨b,hb,fun x hx => ?_⟩
  obtain ⟨w,k⟩ := h _ (mem_image_of_mem g hx)
  have w' : WellFounded (Child (T x)) := w
  unfold rootRank
  rw [nodeRank_acc (w'.apply [])]
  exact k []

theorem ranks : Expected.ranks.{u} := by
  intro X m s P hp
  obtain ⟨T,ht,e⟩ := reduce P hp
  have c := comparisons ht e
  obtain ⟨cuts,norm⟩ := RankBound.normalize P _ hp c
  refine ⟨T,ht,e,c,?_,cuts,bounded ht e,norm⟩
  intro x hx
  obtain ⟨b,hb,h⟩ := bounded ht e {x} (singleton_subset_iff.mpr hx)
    (((C02_02.borel_iff _).mp (measurableSet_singleton x)).1)
  exact (h x rfl).trans hb

end PC2D1.FND06.C02_08
