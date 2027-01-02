import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TailEmbedding
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_03
import Mathlib.Order.PiLex
import Mathlib.Data.Set.Card

namespace PC2D1.FND06.TailEmbedding
open PC2D1.FND05.SequenceTrees Set Spaces
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private lemma measurableForall {A : Type*} [MeasurableSpace A] {ι : Type*} [Countable ι]
    {p : A → ι → Prop} (h : ∀ i, MeasurableSet {a | p a i}) :
    MeasurableSet {a | ∀ i, p a i} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter h

private lemma measurableExists {A : Type*} [MeasurableSpace A] {ι : Type*} [Countable ι]
    {p : A → ι → Prop} (h : ∀ i, MeasurableSet {a | p a i}) :
    MeasurableSet {a | ∃ i, p a i} := by
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion h

/-- Count the finite section by projecting the Borel set of distinct k-tuples. -/
private lemma measurable_size (S : X → Set X)
    (hs : MeasurableSet {p : X × X | p.2 ∈ S p.1}) (hf : ∀ x, (S x).Finite) :
    Measurable (fun x => (S x).ncard) := by
  have threshold (k : ℕ) : MeasurableSet {x | k ≤ (S x).ncard} := by
    let P : Set (X × (Fin k → X)) :=
      {p | (∀ i, p.2 i ∈ S p.1) ∧ Function.Injective p.2}
    have hp : MeasurableSet P := by
      apply MeasurableSet.inter
      · exact measurableForall fun i => hs.preimage (measurable_fst.prodMk
          ((measurable_pi_apply i).comp measurable_snd))
      · change MeasurableSet {p : X × (Fin k → X) | ∀ i j, p.2 i = p.2 j → i = j}
        apply measurableForall
        intro i
        apply measurableForall
        intro j
        by_cases h : i = j
        · simp [h]
        · simp only [h, imp_false]
          exact (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply j).comp measurable_snd)).compl
    have hc (x : X) : (sectionAt P x).Countable := by
      have ht : {f : Fin k → X | ∀ i, f i ∈ S x}.Finite :=
        Set.Finite.pi' (t := fun _ : Fin k => S x) fun _ => hf x
      exact ht.countable.mono fun _ h => h.1
    have he : {x | k ≤ (S x).ncard} = dom P := by
      ext x
      change k ≤ (S x).ncard ↔ ∃ f : Fin k → X, (∀ i, f i ∈ S x) ∧ Function.Injective f
      rw [← le_encard_iff_exists_fin_injective, ← (hf x).cast_ncard_eq, Nat.cast_le]
    rw [he]
    exact (C05_03.uniformization P hp hc).1
  apply measurable_to_countable'
  intro k
  convert (threshold k).diff (threshold (k+1)) using 1
  ext x
  change (S x).ncard = k ↔ k ≤ (S x).ncard ∧ ¬ k+1 ≤ (S x).ncard
  omega

private noncomputable def pos (b : X → Cantor) (R : Setoid X) (x : X) : ℕ :=
  {z | R.r x z ∧ toLex (b z) < toLex (b x)}.ncard

private lemma pos_meas (b : X → Cantor) (hb : Measurable b) (R : Setoid X)
    (hr : MeasurableSet {p : X × X | R.r p.1 p.2})
    (hf : ∀ x, Set.Finite {y | R.r x y}) : Measurable (pos b R) := by
  apply measurable_size (fun x => {z | R.r x z ∧ toLex (b z) < toLex (b x)}) _
    (fun x => (hf x).subset fun _ h => h.1)
  apply hr.inter
  change MeasurableSet {p : X × X | ∃ i, (∀ j, j < i → b p.2 j = b p.1 j) ∧ b p.2 i < b p.1 i}
  apply measurableExists
  intro i
  have hm (j : ℕ) : Measurable (fun x => b x j) := (measurable_pi_apply j).comp hb
  apply MeasurableSet.inter
  · apply measurableForall
    intro j
    by_cases h : j < i
    · simp only [h, true_implies]
      exact measurableSet_eq_fun ((hm j).comp measurable_snd) ((hm j).comp measurable_fst)
    · simp [h]
  · exact (to_countable {p : Bool × Bool | p.1 < p.2}).measurableSet.preimage
      (((hm i).comp measurable_snd).prodMk ((hm i).comp measurable_fst))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma pos_lt (b : X → Cantor) (R : Setoid X)
    (hf : ∀ x, Set.Finite {y | R.r x y}) {x y : X} (h : R.r x y)
    (lt : toLex (b x) < toLex (b y)) : pos b R x < pos b R y := by
  apply ncard_lt_ncard _ ((hf y).subset fun _ h => h.1)
  refine ⟨fun z hz => ⟨R.trans (R.symm h) hz.1, lt_trans hz.2 lt⟩, fun sub => ?_⟩
  exact lt_irrefl _ (sub (show x ∈ {z | R.r y z ∧ toLex (b z) < toLex (b y)}
    from ⟨R.symm h, lt⟩)).2

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma pos_unique (b : X → Cantor) (hi : Function.Injective b) (R : Setoid X)
    (hf : ∀ x, Set.Finite {y | R.r x y}) {x y : X} (h : R.r x y)
    (he : pos b R x = pos b R y) : x = y := by
  rcases lt_trichotomy (toLex (b x)) (toLex (b y)) with lt|eq|gt
  · exact False.elim ((pos_lt b R hf h lt).ne he)
  · exact hi (congrArg ofLex eq)
  · exact False.elim ((pos_lt b R hf (R.symm h) gt).ne he.symm)

/-- The first coordinate indexes the two lists by lexicographic position.
It distinguishes repeated prefixes. The last coordinate gives the position
in the larger class, in the same strict order by pos_lt. -/
private abbrev Row (n : ℕ) := ℕ × (Fin n → Bool) × ℕ

private noncomputable def row (b : X → Cantor) (F : ℕ → Setoid X) (n : ℕ) (x : X) : Row n :=
  (pos b (F n) x, fun i => b x i.val, pos b (F (n+1)) x)

private noncomputable def rows (b : X → Cantor) (F : ℕ → Setoid X) (n : ℕ) (x : X) :=
  row b F n '' {z | (F n).r x z}

omit [StandardBorelSpace X] in
private lemma code_family {A : Type} [Countable A] (s : X → Set A)
    (hf : ∀ x, (s x).Finite) (hm : ∀ a, MeasurableSet {x | a ∈ s x}) :
    ∃ c : X → ℕ, Measurable c ∧ ∀ x y, c x = c y ↔ s x = s y := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Finset A)
  let c := fun x => e (hf x).toFinset
  have eq (x y) : c x = c y ↔ s x = s y := by
    unfold c
    rw [he.eq_iff, Finset.ext_iff, Set.ext_iff]
    simp
  refine ⟨c, measurable_to_countable fun y => ?_, eq⟩
  change MeasurableSet {x | c x = c y}
  simp only [eq, Set.ext_iff]
  apply measurableForall
  intro a
  by_cases h : a ∈ s y
  · simpa only [h, iff_true] using hm a
  · simpa only [h, iff_false, Set.compl_ofPred] using (hm a).compl

private lemma record_codes (b : X → Cantor) (hb : Measurable b) (F : ℕ → Setoid X)
    (hr : ∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2})
    (hf : ∀ n x, Set.Finite {y | (F n).r x y}) (n : ℕ) :
    ∃ c : X → ℕ, Measurable c ∧ ∀ x y, c x = c y ↔ rows b F n x = rows b F n y := by
  apply code_family _ (fun x => (hf n x).image _)
  intro a
  have hm : Measurable (row b F n) :=
    (pos_meas b hb _ (hr n) (hf n)).prodMk
      ((measurable_pi_iff.mpr fun i : Fin n => (measurable_pi_apply i.val).comp hb).prodMk
        (pos_meas b hb _ (hr (n+1)) (hf (n+1))))
  let P := {p : X × X | (F n).r p.1 p.2 ∧ row b F n p.2 = a}
  have hp : MeasurableSet P := (hr n).inter
    ((hm.comp measurable_snd) (measurableSet_singleton a))
  exact (C05_03.uniformization P hp fun x =>
    (hf n x).countable.mono fun _ h => h.1).1

omit [MeasurableSpace X] [StandardBorelSpace X] in
/-- A matching position determines a matching row because positions are
strictly increasing in the name order within each class. -/
private lemma recover (b : X → Cantor) (hi : Function.Injective b) (F : ℕ → Setoid X)
    (hf : ∀ n x, Set.Finite {y | (F n).r x y})
    (inc : ∀ n m, n ≤ m → ∀ x y, (F n).r x y → (F m).r x y)
    {x y : X} {k : ℕ} (agree : ∀ n ≥ k, rows b F n x = rows b F n y)
    (z : X) (hz : (F k).r x z) : (F k).r y z := by
  have matchRow (n : ℕ) (hn : k ≤ n) :
      ∃ w, (F n).r y w ∧ row b F n w = row b F n z := by
    have mem : row b F n z ∈ rows b F n x := ⟨z, inc k n hn x z hz, rfl⟩
    rw [agree n hn] at mem
    exact mem
  obtain ⟨w, hw, he⟩ := matchRow k le_rfl
  have transport (n : ℕ) (hn : k ≤ n) : row b F n w = row b F n z := by
    induction n, hn using Nat.le_induction with
    | base => exact he
    | succ n hn ih =>
      obtain ⟨v, hv, ev⟩ := matchRow (n+1) (by omega)
      have hp : pos b (F (n+1)) w = pos b (F (n+1)) v :=
        (congrArg (fun r : Row n => r.2.2) ih).trans (congrArg Prod.fst ev).symm
      have hrel := (F (n+1)).trans ((F (n+1)).symm (inc k (n+1) (by omega) y w hw)) hv
      exact (pos_unique b hi _ (hf _) hrel hp).symm ▸ ev
  have hwz : w = z := by
    apply hi
    funext i
    exact congrArg (fun r : Row (k+i+1) => r.2.1 ⟨i, by omega⟩)
      (transport (k+i+1) (by omega))
  exact hwz ▸ hw

/-- The graph has just one true bit per level. Changing finitely many
levels therefore changes only finitely many bits. -/
private def graph (c : ℕ → X → ℕ) (x : X) : Cantor :=
  fun i => decide (c (Nat.unpair i).1 x = (Nat.unpair i).2)

omit [StandardBorelSpace X] in
private lemma graph_meas (c : ℕ → X → ℕ) (hm : ∀ n, Measurable (c n)) :
    Measurable (graph c) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_to_bool
  simpa [graph, Set.preimage] using hm (Nat.unpair i).1 (measurableSet_singleton (Nat.unpair i).2)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma read_graph (c : ℕ → X → ℕ) {x y : X} {k : ℕ}
    (h : (C04_03.tailEq k).r (graph c x) (graph c y)) :
    ∀ n ≥ k, c n x = c n y := by
  intro n hn
  have he := h (Nat.pair n (c n x)) (hn.trans (Nat.left_le_pair _ _))
  simpa [graph, Nat.unpair_pair, eq_comm] using he

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma graph_tail (c : ℕ → X → ℕ) {x y : X} {k : ℕ}
    (h : ∀ n ≥ k, c n x = c n y) : C04_03.E0.r (graph c x) (graph c y) := by
  let bad (z : X) := (Finset.range k).image fun n => Nat.pair n (c n z)
  let s := bad x ∪ bad y
  refine ⟨s.sup id + 1, ?_⟩
  intro i hi
  have out : i ∉ s := fun mem => Nat.not_succ_le_self (s.sup id)
    (hi.trans (Finset.le_sup (f := id) mem))
  by_cases ge : k ≤ (Nat.unpair i).1
  · simp only [graph, h _ ge]
  have miss (z : X) (sub : bad z ⊆ s) : c (Nat.unpair i).1 z ≠ (Nat.unpair i).2 := by
    intro he
    exact out (sub (Finset.mem_image.mpr ⟨(Nat.unpair i).1,
      Finset.mem_range.mpr (lt_of_not_ge ge), by rw [he, Nat.pair_unpair]⟩))
  simp [graph, miss x Finset.subset_union_left, miss y Finset.subset_union_right]

theorem embedding (E : Setoid X) (F : ℕ → Setoid X)
    (zero : ∀ x y, (F 0).r x y ↔ x = y)
    (hr : ∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2})
    (hf : ∀ n x, Set.Finite {y | (F n).r x y})
    (inc : ∀ n m, n ≤ m → ∀ x y, (F n).r x y → (F m).r x y)
    (union : ∀ x y, E.r x y ↔ ∃ n, (F n).r x y) :
    ∃ f : X → Cantor, C04_01.BorelEmbedding E C04_03.E0 f := by
  obtain ⟨b, hb, hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  choose c hm hc using record_codes b hb F hr hf
  have back (x y : X) (k : ℕ) (h : (C04_03.tailEq k).r (graph c x) (graph c y)) :
      (F k).r x y := by
    have agree := fun n hn => (hc n x y).mp (read_graph c h n hn)
    exact (F k).symm (recover b hi F hf inc agree x ((F k).refl x))
  refine ⟨graph c, ⟨graph_meas c hm, fun x y => ?_⟩, ?_⟩
  · rw [union]
    constructor
    · rintro ⟨k, hk⟩
      apply graph_tail c (k := k)
      intro n hn
      apply (hc n x y).mpr
      have h := inc k n hn x y hk
      have eq : {z | (F n).r x z} = {z | (F n).r y z} := by
        ext z
        exact ⟨(F n).trans ((F n).symm h), (F n).trans h⟩
      unfold rows
      rw [eq]
    · rintro ⟨k, hk⟩
      exact ⟨k, back x y k hk⟩
  · intro x y h
    exact (zero x y).mp (back x y 0 fun i _ => congrFun h i)

end PC2D1.FND06.TailEmbedding
