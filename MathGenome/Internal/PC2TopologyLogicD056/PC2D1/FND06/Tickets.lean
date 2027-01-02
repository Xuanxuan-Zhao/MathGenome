import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Normed.Group.Tannery
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Tickets
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Filter
open scoped Topology symmDiff Classical
namespace PC2D1.FND06.Tickets
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

omit [StandardBorelSpace X] in
private theorem selectFromStage (μ : Measure X) [IsProbabilityMeasure μ]
    (E : X → X → Prop) (g : ℕ → X → X) (p : ℕ → X → X → ℝ)
    (b : X → ℕ → Bool) (n : ℕ) (hn : 0 < n)
    (h : Stage μ E g p b n ((2 : ℝ)⁻¹ ^ n / (20 * n))) :
    ∃ s : X → X, Measurable s ∧ (∀ x, E x (s x)) ∧
      ∀ i < n, μ.real {x | s x ≠ s (g i x)} < (2 : ℝ)⁻¹ ^ n := by
  obtain ⟨j,L,D,q,A,B,C,s,_,_,_,_,_,_,_,hs,_,hav⟩ := h
  let : Nonempty (Order L D) := ⟨Fintype.equivFin _⟩
  have hsmall : 6 * (n : ℝ) * ((2 : ℝ)⁻¹ ^ n / (20 * n)) < (2 : ℝ)⁻¹ ^ n := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [show 0 < (n : ℝ) * ((2 : ℝ)⁻¹ ^ n) by positivity]
  obtain ⟨o,ho⟩ : ∃ o, loss μ g n (s o) < (2 : ℝ)⁻¹ ^ n := by
    by_contra! hge
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hge i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact (not_lt_of_ge (hsum.trans hav)) (mul_lt_mul_of_pos_left hsmall (by positivity))
  refine ⟨s o,(hs o).1,fun x => ((hs o).2 x).1, fun i hi => lt_of_le_of_lt ?_ ho⟩
  exact Finset.single_le_sum (f := fun k => μ.real {x | s o x ≠ s o (g k x)})
    (fun _ _ => measureReal_nonneg) (Finset.mem_range.mpr hi)

private theorem selectorsOfStage (h : Expected.stage.{u}) : Expected.selectors.{u} := by
  intro X _ _ μ _ E he g hg p hp
  obtain ⟨b,hb,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have hex (n : ℕ) : ∃ s : X → X, Measurable s ∧ (∀ x, E x (s x)) ∧
      ∀ i < n, μ.real {x | s x ≠ s (g i x)} < (2 : ℝ)⁻¹ ^ n := by
    by_cases hn : 0 < n
    · exact selectFromStage μ E g p b n hn (h μ E he g hg p hp b hb hi n hn)
    exact ⟨id,measurable_id,he.refl,fun i hi => by omega⟩
  choose s hs ht hu using hex
  exact ⟨s,hs,ht,hu⟩


private lemma allM {Y I : Type*} [MeasurableSpace Y] [Countable I] {P : Y → I → Prop}
    (h : ∀ i, MeasurableSet {x | P x i}) : MeasurableSet {x | ∀ i, P x i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private lemma exM {Y I : Type*} [MeasurableSpace Y] [Countable I] {P : Y → I → Prop}
    (h : ∀ i, MeasurableSet {x | P x i}) : MeasurableSet {x | ∃ i, P x i} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

private lemma impM {Y : Type*} [MeasurableSpace Y] {P Q : Y → Prop}
    (h : MeasurableSet {x | P x}) (k : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  simp only [imp_iff_not_or]
  exact h.compl.union k

omit [StandardBorelSpace X] in
private lemma discard (μ : Measure X) [IsProbabilityMeasure μ] (P : ℕ → X → Prop)
    (hm : ∀ k, MeasurableSet {x | P k x}) (he : ∀ x, ∀ᶠ k in atTop, P k x)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ k A, MeasurableSet A ∧ μ.real A < δ ∧ ∀ x ∉ A, P k x := by
  let A := fun k => {x | ∀ l : ℕ, k ≤ l → P l x}ᶜ
  have ha (k) : MeasurableSet (A k) :=
    (allM fun l => impM (MeasurableSet.const (k ≤ l)) (hm l)).compl
  have hant : Antitone A := fun _ _ h _ hx hy => hx fun l hl => hy l (h.trans hl)
  have hem : (⋂ k, A k) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨k,hk⟩ := eventually_atTop.1 (he x)
    exact Set.mem_iInter.mp hx k hk
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun i => (ha i).nullMeasurableSet)
    hant ⟨0,measure_ne_top _ _⟩
  rw [hem, measure_empty] at ht
  obtain ⟨k,hk⟩ := (((ENNReal.tendsto_toReal (by simp)).comp ht).eventually
    (gt_mem_nhds (show ENNReal.toReal 0 < δ by simpa))).exists
  exact ⟨k,A k,ha k,hk,fun x hx => (not_not.mp hx) k le_rfl⟩


variable {E : X → X → Prop} {g : ℕ → X → X}

private lemma sumM (hg : Enumerates E g) (f : X → X → ℝ)
    (hm : Measurable (Function.uncurry f)) (hs : ∀ x z, f x z ≠ 0 → E x z) :
    Measurable fun x => ∑' z, f x z := by
  let first := fun (x : X) (i : ℕ) => ∀ k, g k x = g i x → i ≤ k
  let v := fun i x => if first x i then f x (g i x) else 0
  have h (x : X) : ∑' z, f x z = ∑' i, v i x := by
    have hv (i : ℕ) (hi : v i x ≠ 0) : first x i := by
      by_contra hn
      simp [v,hn] at hi
    apply tsum_eq_tsum_of_ne_zero_bij (fun i => g i.val x)
    · intro i k hik
      exact Subtype.ext (le_antisymm (hv i i.property k hik.symm) (hv k k.property i hik))
    · intro z hz
      have he := (hg.2 x z).mp (hs x z hz)
      have heq := Nat.find_spec he
      have hf : first x (Nat.find he) := fun k hk => Nat.find_min' he (hk.trans heq)
      exact ⟨⟨Nat.find he, by change v _ x ≠ 0; simpa [v,hf,heq] using (show f x z ≠ 0 from hz)⟩,heq⟩
    · intro i
      exact (ite_eq_left (hv i i.property)).symm
  simp_rw [h]
  apply Measurable.tsum
  intro i
  exact Measurable.ite (allM fun k => impM (measurableSet_eq_fun (hg.1 k) (hg.1 i))
    (MeasurableSet.const (i ≤ k))) (hm.comp (measurable_id.prodMk (hg.1 i))) measurable_const


private def cut (k : ℕ) (a : ℝ) := (⌊a * k⌋₊ : ℝ) / k

private lemma cut_bounds (k : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ cut k a ∧ cut k a ≤ a := by
  unfold cut
  refine ⟨by positivity, ?_⟩
  by_cases hk : k = 0
  · simpa [hk]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < k)).mpr (Nat.floor_le (by positivity))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma tri {p q r : X → ℝ} (hp : Summable p) (hq : Summable q) (hr : Summable r) :
    l1 p r ≤ l1 p q + l1 q r := by
  unfold l1
  rw [← (hp.sub hq).abs.tsum_add (hq.sub hr).abs]
  exact (hp.sub hr).abs.tsum_le_tsum (fun z => abs_sub_le _ _ _)
    ((hp.sub hq).abs.add (hq.sub hr).abs)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma diffNorm {p q : X → ℝ} {a b : ℝ} (hp : HasSum p a) (hq : HasSum q b)
    (h : ∀ z, q z ≤ p z) : l1 p q = a - b := by
  unfold l1
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (h _))]
  exact (hp.sub hq).tsum_eq

private def Approx (E : X → X → Prop) (p q : X → X → ℝ) (δ : ℝ) : Prop :=
  ∀ x, (Function.support (q x)).Finite ∧ HasSum (q x) 1 ∧
    (∀ z, 0 ≤ q x z ∧ (q x z ≠ 0 → E x z) ∧ ∃ r : ℚ, q x z = r) ∧
    l1 (p x) (q x) < δ

private lemma indexM {Y : Type*} [MeasurableSpace Y] {K : Y → ℕ} (h : Measurable K)
    (f : ℕ → Y → ℝ) (hf : ∀ i, Measurable (f i)) : Measurable fun y => f (K y) y :=
  (measurable_from_prod_countable_left (f := fun a : Y × ℕ => f a.2 a.1)
    hf).comp (measurable_id.prodMk h)

set_option maxHeartbeats 400000 in
private lemma approx (he : Equivalence E) (hg : Enumerates E g)
    {p : ℕ → X → X → ℝ} (hp : Reiter E p) (j : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ q, Measurable (Function.uncurry q) ∧ Approx E (p j) q δ := by
  obtain ⟨hm,hn,hs,ht,_⟩ := hp
  let r := fun (k : ℕ) (x z : X) => cut k (p j x z)
  let m := fun k x => ∑' z, r k x z
  have hb (k x z) : 0 ≤ r k x z ∧ r k x z ≤ p j x z := cut_bounds k (hn j x z)
  have hr (k x z) (h : r k x z ≠ 0) : E x z :=
    hs j x z (ne_of_gt ((lt_of_le_of_ne (hb k x z).1 (Ne.symm h)).trans_le (hb k x z).2))
  have rm (k) : Measurable (Function.uncurry (r k)) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ) / k)).comp (((hm j).mul (measurable_const (a := (k : ℝ)))).nat_floor)
  have mm (k) : Measurable (m k) := sumM hg _ (rm k) (hr k)
  have hex (x) : ∃ k, 1 - δ/2 < m k x := by
    have hl : Tendsto (fun k => m k x) atTop (𝓝 (∑' z, p j x z)) := by
      apply tendsto_tsum_of_dominated_convergence (f := fun k => r k x) (ht j x).summable
      · exact fun z => (tendsto_nat_floor_mul_div_atTop (hn j x z)).comp tendsto_natCast_atTop_atTop
      · exact Eventually.of_forall fun k z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb k x z).1]
          exact (hb k x z).2
    rw [(ht j x).tsum_eq] at hl
    exact (hl.eventually (lt_mem_nhds (by linarith : 1 - δ/2 < 1))).exists
  let K := fun x => Nat.find (hex x)
  have km : Measurable K := measurable_find (p := fun x k => 1 - δ/2 < m k x) hex fun k => measurableSet_lt measurable_const (mm k)
  let R := fun x => r (K x) x
  let M := fun x => m (K x) x
  have hR : Measurable (Function.uncurry R) := indexM (km.comp (measurable_fst (β := X))) (fun k => Function.uncurry (r k)) rm
  have hM : Measurable M := indexM km m mm
  let q := fun x z => R x z + if z = x then 1 - M x else 0
  refine ⟨q,?_,fun x => ?_⟩
  · change Measurable (fun a : X × X => Function.uncurry R a + if a.2 = a.1 then 1 - M a.1 else 0)
    apply Measurable.add hR
    apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) _ measurable_const
    exact measurable_const.sub (hM.comp measurable_fst)
  have hf : (Function.support (R x)).Finite := by
    have hl := (ht j x).summable.tendsto_cofinite_zero.mul_const (K x : ℝ)
    rw [zero_mul] at hl
    apply (eventually_cofinite.mp (hl.eventually (gt_mem_nhds zero_lt_one))).subset
    intro z hz hlt
    exact hz (by simp [R,r,cut,Nat.floor_eq_zero.mpr (show p j x z * K x < 1 from hlt)])
  have hsum : HasSum (R x) (M x) := (summable_of_hasFiniteSupport hf).hasSum
  have hmle : M x ≤ 1 := by
    rw [← hsum.tsum_eq, ← (ht j x).tsum_eq]
    exact hsum.summable.tsum_le_tsum (fun z => (hb _ _ _).2) (ht j x).summable
  have hle (z) : R x z ≤ q x z := by
    unfold q
    split <;> linarith
  have hq : HasSum (q x) 1 := by
    simpa only [add_sub_cancel] using hsum.add (hasSum_ite_eq x (1 - M x))
  refine ⟨(hf.insert x).subset ?_,hq,fun z => ⟨(hb _ _ _).1.trans (hle z),?_,?_⟩,?_⟩
  · intro z hz
    by_cases h : z = x
    · exact Set.mem_insert_iff.mpr (.inl h)
    exact Set.mem_insert_iff.mpr (.inr (by simpa [Function.mem_support,q,h] using hz))
  · intro hz
    by_cases h : z = x
    · exact h.symm ▸ he.refl x
    apply hr (K x)
    simpa [q,h,R] using hz
  · have rat (y) : ∃ a : ℚ, R x y = (a : ℝ) :=
      ⟨(⌊p j x y * K x⌋₊ : ℚ) / K x, by simp [R,r,cut]⟩
    choose a ha using rat
    have hrat : M x = ((∑ y ∈ hf.toFinset, a y : ℚ) : ℝ) := by
      rw [← hsum.tsum_eq, tsum_eq_sum (s := hf.toFinset), Rat.cast_sum]
      · exact Finset.sum_congr rfl fun y _ => ha y
      · simp
    refine ⟨a z + if z = x then 1 - ∑ y ∈ hf.toFinset, a y else 0, ?_⟩
    simp [q,ha z,hrat,apply_ite Rat.cast]
  · have h1 := tri (ht j x).summable hsum.summable hq.summable
    have h2 : l1 (R x) (q x) = l1 (q x) (R x) := by
      unfold l1
      exact tsum_congr fun z => abs_sub_comm _ _
    rw [diffNorm (ht j x) hsum (fun z => (hb _ _ _).2), h2,diffNorm hq hsum hle] at h1
    linarith [show 1 - δ/2 < M x from Nat.find_spec (hex x)]


private lemma compare (μ : Measure X) [IsProbabilityMeasure μ] (he : Equivalence E)
    (hg : Enumerates E g) {p : ℕ → X → X → ℝ} (hp : Reiter E p)
    (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ j A, MeasurableSet A ∧ μ.real A < δ ∧
      ∀ x ∉ A, ∀ i < n, l1 (p j x) (p j (g i x)) < δ := by
  have rel (i x) : E x (g i x) := (hg.2 _ _).mpr ⟨i,rfl⟩
  obtain ⟨hm,_,hs,_,ht⟩ := hp
  apply discard μ (fun j x => ∀ i < n, l1 (p j x) (p j (g i x)) < δ) _ _ hd
  · intro j
    apply allM
    intro i
    apply impM (MeasurableSet.const (i < n))
    apply measurableSet_lt _ measurable_const
    apply sumM hg (fun x z => |p j x z - p j (g i x) z|)
    · exact continuous_abs.measurable.comp ((hm j).sub ((hm j).comp (((hg.1 i).comp measurable_fst).prodMk measurable_snd)))
    intro x z h
    by_contra hn
    have h1 := not_ne_iff.mp (mt (hs j x z) hn)
    have h2 := not_ne_iff.mp (mt (hs j (g i x) z) (fun hz => hn (he.trans (rel i x) hz)))
    simp [h1,h2] at h
  · intro x
    simp only [← Finset.mem_range (n := n)]
    exact (Finset.eventually_all _).mpr fun i _ => (ht _ _ (rel i x)).eventually (gt_mem_nhds hd)


private lemma eqM {Y : Type*} [MeasurableSpace Y] {P Q : Y → Prop}
    (h : ∀ y, P y ↔ Q y) (m : MeasurableSet {y | Q y}) : MeasurableSet {y | P y} := by
  rwa [show P = Q from funext fun y => propext (h y)]

omit [StandardBorelSpace X] in
private lemma validM {q : X → X → ℝ} (hg : Enumerates E g)
    (hm : Measurable (Function.uncurry q)) (hs : ∀ x z, q x z ≠ 0 → E x z) (D : ℕ) :
    MeasurableSet {x | valid D (q x)} := by
  apply eqM (Q := fun x => ∀ i, ∃ k : ℕ, D * q x (g i x) = (k : ℝ))
  · intro x
    refine ⟨fun h i => h _,fun h z => ?_⟩
    by_cases hz : q x z = 0
    · exact ⟨0, by simp [hz]⟩
    obtain ⟨i,rfl⟩ := (hg.2 x z).mp (hs x z hz)
    exact h i
  exact allM fun i => exM fun k => measurableSet_eq_fun
    (measurable_const.mul (hm.comp (measurable_id.prodMk (hg.1 i)))) measurable_const

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma validEventually {q : X → ℝ} (hf : (Function.support q).Finite)
    (hr : ∀ z, 0 ≤ q z ∧ ∃ r : ℚ, q z = r) : ∀ᶠ k : ℕ in atTop, valid k.factorial q := by
  have h (z) : ∀ᶠ k : ℕ in atTop, ∃ a : ℕ, (k.factorial : ℝ) * q z = a := by
    obtain ⟨hn,r,he⟩ := hr z
    rw [he] at hn ⊢
    have hnum := Rat.num_nonneg.mpr (show 0 ≤ r by exact_mod_cast hn)
    filter_upwards [eventually_ge_atTop r.den] with k hk
    obtain ⟨d,hd⟩ := Nat.dvd_factorial r.den_pos hk
    refine ⟨d * r.num.toNat, ?_⟩
    rw [hd,Rat.cast_def,Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast r.num.toNat,Int.toNat_of_nonneg hnum]
    have hpos := r.den_pos
    field_simp
  filter_upwards [hf.eventually_all.mpr (fun z _ => h z)] with k hk z
  by_cases hz : q z = 0
  · exact ⟨0,by simp [hz]⟩
  exact hk z hz

omit [StandardBorelSpace X] in
private lemma prefM {b : X → ℕ → Bool} (hb : Measurable b) (L : ℕ) :
    Measurable (namePrefix b L) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hb

private lemma sepM {b : X → ℕ → Bool} (hb : Measurable b) (hg : Enumerates E g)
    (S : X → Set X) (hs : ∀ x z, z ∈ S x → E x z)
    (hm : ∀ i, MeasurableSet {x | g i x ∈ S x}) (L : ℕ) :
    MeasurableSet {x | Set.InjOn (namePrefix b L) (S x)} := by
  apply eqM (Q := fun x => ∀ i j, g i x ∈ S x → g j x ∈ S x →
    namePrefix b L (g i x) = namePrefix b L (g j x) → g i x = g j x)
  · intro x
    refine ⟨fun h i j hi hj => h hi hj,fun h z hz w hw => ?_⟩
    obtain ⟨i,rfl⟩ := (hg.2 _ _).mp (hs _ _ hz)
    obtain ⟨j,rfl⟩ := (hg.2 _ _).mp (hs _ _ hw)
    exact h i j hz hw
  exact allM fun i => allM fun j => impM (hm i) (impM (hm j)
    (impM (measurableSet_eq_fun ((prefM hb L).comp (hg.1 i)) ((prefM hb L).comp (hg.1 j)))
      (measurableSet_eq_fun (hg.1 i) (hg.1 j))))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma sepEventually {b : X → ℕ → Bool} (hi : Function.Injective b)
    {S : Set X} (hS : S.Finite) : ∀ᶠ L : ℕ in atTop, Set.InjOn (namePrefix b L) S := by
  have h (z w : X) : ∀ᶠ L : ℕ in atTop, namePrefix b L z = namePrefix b L w → z = w := by
    by_cases he : z = w
    · exact Eventually.of_forall fun _ _ => he
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (hi.ne he)
    filter_upwards [eventually_gt_atTop k] with L hL e
    exact (hk (congrFun e ⟨k,hL⟩)).elim
  exact hS.eventually_all.mpr fun z _ => hS.eventually_all.mpr fun w _ => h z w


private lemma uniformData (μ : Measure X) [IsProbabilityMeasure μ] (he : Equivalence E)
    (hg : Enumerates E g) {p q : X → X → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hm : Measurable (Function.uncurry q)) (hq : Approx E p q δ)
    {b : X → ℕ → Bool} (hb : Measurable b) (hi : Function.Injective b) (n : ℕ) :
    ∃ (L D : ℕ) (B C : Set X), 0 < D ∧ MeasurableSet B ∧ μ.real B < δ ∧
      MeasurableSet C ∧ μ.real C < δ ∧
      (∀ x ∉ B, Set.InjOn (namePrefix b L)
        (Function.support (q x) ∪ ⋃ i < n, Function.support (q (g i x)))) ∧
      (∀ x ∉ C, valid D (q x) ∧ ∀ i < n, valid D (q (g i x))) := by
  have hs (x z) := ((hq x).2.2.1 z).2.1
  have hv (x) := validEventually (hq x).1
    (fun z => ⟨((hq x).2.2.1 z).1,((hq x).2.2.1 z).2.2⟩)
  obtain ⟨k,C,hC,hc,hvalid⟩ := discard μ
    (fun k x => valid k.factorial (q x) ∧ ∀ i < n, valid k.factorial (q (g i x)))
    (fun k => (validM hg hm hs _).inter (allM fun i => impM (MeasurableSet.const (i < n))
      ((hg.1 i) (validM hg hm hs _))))
    (fun x => (hv x).and (by
      simp only [← Finset.mem_range (n := n)]
      exact (Finset.eventually_all _).mpr fun i _ => hv _)) hd
  let S := fun x => Function.support (q x) ∪ ⋃ i < n, Function.support (q (g i x))
  have hf (x) : (S x).Finite := (hq x).1.union ((Set.finite_lt_nat n).biUnion
    (t := fun i => Function.support (q (g i x))) fun i _ => (hq _).1)
  have hr (x z) (h : z ∈ S x) : E x z := by
    rcases h with h|h
    · exact hs x z h
    obtain ⟨i,_,hz⟩ := Set.mem_iUnion₂.mp h
    exact he.trans ((hg.2 _ _).mpr ⟨i,rfl⟩) (hs _ z hz)
  have hsm (i) : MeasurableSet {x | g i x ∈ S x} := by
    simp only [S,Set.mem_union,Set.mem_iUnion,exists_prop,Function.mem_support]
    refine (measurableSet_eq_fun (hm.comp (measurable_id.prodMk (hg.1 i))) measurable_const).compl.union ?_
    exact exM fun j => (MeasurableSet.const (j < n)).inter 
      (measurableSet_eq_fun (hm.comp ((hg.1 j).prodMk (hg.1 i))) measurable_const).compl
  obtain ⟨L,B,hB,hb',hsep⟩ := discard μ (fun L x => Set.InjOn (namePrefix b L) (S x))
    (sepM hb hg S hr hsm) (fun x => sepEventually hi (hf x)) hd
  exact ⟨L,k.factorial,B,C,k.factorial_pos,hB,hb',hC,hc,hsep,hvalid⟩


section Counting
variable {Y : Type*} {L D : ℕ} {b : Y → ℕ → Bool} {q r : Y → ℝ}

private lemma memT {t : Label L D} : t ∈ tickets b L D q ↔
    ∃ z, namePrefix b L z = t.1 ∧ (t.2.val : ℝ) + 1 ≤ D * q z := by
  simp [tickets]

private lemma nz {a : ℝ} {k : Fin D} (h : (k.val : ℝ) + 1 ≤ D * a) : a ≠ 0 := by
  intro ha
  rw [ha,mul_zero] at h
  linarith [Nat.cast_nonneg (α := ℝ) k.val]

private lemma ticketMass (hf : (Function.support q).Finite)
    (hu : ∀ z, q z ≤ 1) (hv : valid D q)
    (hi : Set.InjOn (namePrefix b L) (Function.support q)) :
    ((tickets b L D q).card : ℝ) = D * ∑' z, q z := by
  let row := fun z => Finset.univ.filter fun t : Label L D =>
    namePrefix b L z = t.1 ∧ (t.2.val : ℝ) + 1 ≤ D * q z
  have hr (z) : ((row z).card : ℝ) = D * q z := by
    obtain ⟨k,hk⟩ := hv z
    have hle : k ≤ D := by
      have : (k : ℝ) ≤ D := by
        rw [← hk]
        simpa using mul_le_mul_of_nonneg_left (hu z) (Nat.cast_nonneg (α := ℝ) D)
      exact_mod_cast this
    have hc : (Finset.univ : Finset (Fin k)).card = (row z).card := by
      apply Finset.card_bij (fun i _ => (namePrefix b L z,Fin.castLE hle i))
      · intro i _
        simp only [row,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_castLE,hk]
        exact_mod_cast i.isLt
      · intro i _ j _ h
        exact Fin.ext (congrArg (fun t : Label L D => t.2.val) h)
      · rintro ⟨a,i⟩ h
        simp only [row,Finset.mem_filter,Finset.mem_univ,true_and,hk] at h
        exact ⟨⟨i.val,by exact_mod_cast h.2⟩,Finset.mem_univ _,Prod.ext h.1 rfl⟩
    rw [← hc,Finset.card_univ,Fintype.card_fin,hk]
  have he : tickets b L D q = hf.toFinset.biUnion row := by
    ext t
    simp only [memT,Finset.mem_biUnion,Set.Finite.mem_toFinset,row,Finset.mem_filter,
      Finset.mem_univ,true_and]
    exact ⟨fun ⟨z,hz,ht⟩ => ⟨z,nz ht,hz,ht⟩,fun ⟨z,_,h⟩ => ⟨z,h⟩⟩
  rw [he,Finset.card_biUnion, Nat.cast_sum,tsum_eq_sum (s := hf.toFinset),Finset.mul_sum]
  · exact Finset.sum_congr rfl fun z _ => hr z
  · simp
  · intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    exact hne (hi (hf.mem_toFinset.mp hx) (hf.mem_toFinset.mp hy)
      ((Finset.mem_filter.mp ht).2.1.trans (Finset.mem_filter.mp ht').2.1.symm))

private lemma cardT (hf : (Function.support q).Finite) (hn : ∀ z, 0 ≤ q z)
    (ht : HasSum q 1) (hv : valid D q)
    (hi : Set.InjOn (namePrefix b L) (Function.support q)) :
    (tickets b L D q).card = D := by
  have hu (z) := (ht.summable.le_tsum z (fun w _ => hn w)).trans_eq ht.tsum_eq
  have h := ticketMass hf hu hv hi
  rw [ht.tsum_eq,mul_one] at h
  exact_mod_cast h


theorem ticketDifference (hd : 0 < D)
    (hf : (Function.support q).Finite) (hf' : (Function.support r).Finite)
    (hn : ∀ z, 0 ≤ q z) (hn' : ∀ z, 0 ≤ r z)
    (ht : HasSum q 1) (ht' : HasSum r 1) (hv : valid D q) (hv' : valid D r)
    (hi : Set.InjOn (namePrefix b L) (Function.support q ∪ Function.support r)) :
    ((tickets b L D q ∆ tickets b L D r).card : ℝ) / D = l1 q r := by
  let m := fun z => min (q z) (r z)
  have hs : Function.support m ⊆ Function.support q := by
    intro z hz
    change q z ≠ 0
    intro h
    exact hz (by simp [m,h,min_eq_left (hn' z)])
  have hm := hf.subset hs
  have hu (z) : m z ≤ 1 := (min_le_left _ _).trans
    ((ht.summable.le_tsum z (fun w _ => hn w)).trans_eq ht.tsum_eq)
  have hvm : valid D m := by
    intro z
    unfold m
    rcases le_total (q z) (r z) with h|h
    · rw [min_eq_left h]; exact hv z
    rw [min_eq_right h]; exact hv' z
  have hinter : tickets b L D q ∩ tickets b L D r = tickets b L D m := by
    ext t
    rw [Finset.mem_inter,memT,memT,memT]
    simp only [m,mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) D),le_min_iff]
    constructor
    · rintro ⟨⟨z,hz,h1⟩,⟨w,hw,h2⟩⟩
      have : z = w := hi (Or.inl (nz h1)) (Or.inr (nz h2)) (hz.trans hw.symm)
      subst w
      exact ⟨z,hz,h1,h2⟩
    · rintro ⟨z,hz,h1,h2⟩
      exact ⟨⟨z,hz,h1⟩,⟨z,hz,h2⟩⟩
  have hc := ticketMass hm hu hvm ((hi.mono Set.subset_union_left).mono hs)
  rw [← hinter] at hc
  have hl : l1 q r = (1+1) - ((∑' z, m z) + ∑' z, m z) := by
    have sm : Summable m := summable_of_hasFiniteSupport hm
    have h := (ht.add ht').sub (sm.hasSum.add sm.hasSum)
    rw [← h.tsum_eq]
    apply tsum_congr
    intro z
    change |q z - r z| = q z + r z - (m z + m z)
    unfold m
    rcases le_total (q z) (r z) with hz|hz
    · rw [min_eq_left hz,abs_of_nonpos (sub_nonpos.mpr hz)]; ring
    rw [min_eq_right hz,abs_of_nonneg (sub_nonneg.mpr hz)]; ring
  have hcard (s t : Finset (Label L D)) :
      ((s ∆ t).card : ℝ) + ((s ∩ t).card + ((s ∩ t).card : ℝ)) = s.card + (t.card : ℝ) := by
    norm_cast
    have h1 := Finset.card_sdiff_add_card_inter s t
    have h2 := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm] at h2
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
    · omega
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hh := hcard (tickets b L D q) (tickets b L D r)
  rw [hc,cardT hf hn ht hv (hi.mono Set.subset_union_left),
    cardT hf' hn' ht' hv' (hi.mono Set.subset_union_right)] at hh
  rw [hl,div_eq_iff (by positivity : (D : ℝ) ≠ 0)]
  linarith
end Counting


variable {L D : ℕ} {b : X → ℕ → Bool}

private lemma sampler (he : Equivalence E) (hg : Enumerates E g)
    {p q : X → X → ℝ} {δ : ℝ}
    (hm : Measurable (Function.uncurry q)) (hq : Approx E p q δ)
    (hb : Measurable b) (hd : 0 < D) (o : Order L D) :
    ∃ s : X → X, Measurable s ∧ ∀ x, E x (s x) ∧ samples b L D (q x) o x (s x) := by
  have hs (x z) := ((hq x).2.2.1 z).2.1
  let ok := fun x => Set.InjOn (namePrefix b L) (Function.support (q x)) ∧ valid D (q x)
  have mok : MeasurableSet {x | ok x} :=
    (sepM hb hg (fun x => Function.support (q x)) hs (fun i =>
      (measurableSet_eq_fun (hm.comp (measurable_id.prodMk (hg.1 i))) measurable_const).compl) L).inter
      (validM hg hm hs D)
  let hit := fun x (t : Label L D) z =>
    namePrefix b L z = t.1 ∧ (t.2.val : ℝ) + 1 ≤ D * q x z
  have mhit (i t) : MeasurableSet {x | hit x t (g i x)} :=
    (measurableSet_eq_fun ((prefM hb L).comp (hg.1 i)) measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul
        (hm.comp (measurable_id.prodMk (hg.1 i)))))
  have mt (t : Label L D) : MeasurableSet {x | t ∈ tickets b L D (q x)} := by
    apply eqM (Q := fun x => ∃ i, hit x t (g i x)) _ (exM fun i => mhit i t)
    intro x
    rw [memT]
    refine ⟨fun ⟨z,hz,h⟩ => ?_,fun ⟨i,h⟩ => ⟨_,h⟩⟩
    obtain ⟨i,rfl⟩ := (hg.2 _ _).mp (hs x z (nz h))
    exact ⟨i,hz,h⟩
  let P := fun i x => samples b L D (q x) o x (g i x)
  have mp (i) : MeasurableSet {x | P i x} := by
    let Q := fun x => ∃ t ∈ tickets b L D (q x), hit x t (g i x) ∧
      ∀ u ∈ tickets b L D (q x), o t ≤ o u
    have mq : MeasurableSet {x | Q x} :=
      exM fun t => (mt t).inter ((mhit i t).inter
        (allM fun u => impM (mt u) (MeasurableSet.const (o t ≤ o u))))
    refine eqM (Q := fun x => (ok x ∧ Q x) ∨ (¬ok x ∧ g i x = x)) ?_
      ((mok.inter mq).union (mok.compl.inter (measurableSet_eq_fun (hg.1 i) measurable_id)))
    intro x
    unfold P samples
    change (if ok x then _ else _) ↔ _
    by_cases hx : ok x <;> simp [hx,Q,hit,and_assoc]
  have hex (x) : ∃ i, P i x := by
    by_cases hx : ok x
    · have hc := cardT (hq x).1 (fun z => ((hq x).2.2.1 z).1) (hq x).2.1 hx.2 hx.1
      obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image _ o (Finset.card_pos.mp (hc.symm ▸ hd :
        0 < (tickets b L D (q x)).card))
      obtain ⟨z,hz,h⟩ := memT.mp ht
      obtain ⟨i,rfl⟩ := (hg.2 _ _).mp (hs x z (nz h))
      refine ⟨i,?_⟩
      unfold P samples
      rw [ite_eq_left hx]
      exact ⟨t,ht,hz,h,hmin⟩
    obtain ⟨i,hi⟩ := (hg.2 _ _).mp (he.refl x)
    refine ⟨i,?_⟩
    unfold P samples
    rw [ite_eq_right hx]
    exact hi
  exact ⟨_,Measurable.find hg.1 mp hex, fun x =>
    ⟨(hg.2 _ _).mpr ⟨_,rfl⟩,Nat.find_spec (hex x)⟩⟩


private lemma uniformFirst (U : Finset (Label L D)) (hU : U.Nonempty) :
    ∃ w : Order L D → Label L D,
      (∀ o, w o ∈ U ∧ ∀ u ∈ U, o (w o) ≤ o u) ∧
      ∀ V : Finset (Label L D), V ⊆ U →
        (∑ o, if w o ∈ V then (1 : ℝ) else 0) =
          V.card * ((Fintype.card (Order L D) : ℝ) / U.card) := by
  choose w hw hw' using fun o : Order L D => Finset.exists_min_image U o hU
  refine ⟨w,fun o => ⟨hw o,hw' o⟩,?_⟩
  let N := fun t => ∑ o, if w o = t then (1 : ℝ) else 0
  have hc (a b) (ha : a ∈ U) (hb : b ∈ U) : N a = N b := by
    let e := Equiv.swap a b
    let σ : Equiv.Perm (Order L D) := e.equivCongr (Equiv.refl _)
    have hmem (u) (hu : u ∈ U) : e u ∈ U := by
      simp only [e,Equiv.swap_apply_def]
      split_ifs <;> assumption
    have heq (o : Order L D) : e (w (σ o)) = w o := by
      apply o.injective
      apply le_antisymm
      · have h : o (e (w (σ o))) ≤ o (e (e (w o))) := hw' (σ o) _ (hmem _ (hw o))
        simpa [e] using h
      exact hw' o _ (hmem _ (hw _))
    unfold N
    rw [← Equiv.sum_comp σ (fun o => if w o = a then (1 : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro o _
    have hh : w (σ o) = a ↔ w o = b := by
      rw [← e.injective.eq_iff, heq]
      simp [e]
    simp only [hh]
  obtain ⟨a,ha⟩ := hU
  have hsum (V : Finset (Label L D)) (hv : V ⊆ U) :
      (∑ o, if w o ∈ V then (1 : ℝ) else 0) = V.card * N a := by
    calc
      _ = ∑ o, ∑ t ∈ V, if w o = t then (1 : ℝ) else 0 := by simp
      _ = ∑ _t ∈ V, N a := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t ht => hc t a (hv ht) ha
      _ = _ := by simp
  have hu := hsum U (Finset.Subset.refl _)
  simp only [hw,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hu
  have hpos := Finset.card_pos.mpr (show U.Nonempty from ⟨a,ha⟩)
  intro V hv
  rw [hsum V hv,hu,mul_div_cancel_left₀ _ (by positivity)]

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma commonWinner {q : X → ℝ} (hv : valid D q)
    (hi : Set.InjOn (namePrefix b L) (Function.support q)) {o : Order L D} {x z : X}
    (hs : samples b L D q o x z) {t : Label L D} (ht : t ∈ tickets b L D q)
    (hmin : ∀ u ∈ tickets b L D q, o t ≤ o u) :
    z ∈ Function.support q ∧ namePrefix b L z = t.1 := by
  unfold samples at hs
  rw [ite_eq_left ⟨hi,hv⟩] at hs
  obtain ⟨u,hu,hz,hk,h⟩ := hs
  have : u = t := o.injective (le_antisymm (h t ht) (hmin u hu))
  subst u
  exact ⟨nz hk,hz⟩


omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma disagree {q : X → X → ℝ} {s : Order L D → X → X} {x y : X}
    (hs : ∀ o z, samples b L D (q z) o z (s o z)) (hd : 0 < D)
    (hx : valid D (q x)) (hy : valid D (q y))
    (hi : Set.InjOn (namePrefix b L) (Function.support (q x) ∪ Function.support (q y)))
    (hc : (tickets b L D (q x)).card = D) {δ : ℝ}
    (ht : ((tickets b L D (q x) ∆ tickets b L D (q y)).card : ℝ) / D < 3 * δ) :
    (∑ o, if s o x ≠ s o y then (1 : ℝ) else 0) ≤ Fintype.card (Order L D) * (3 * δ) := by
  let A := tickets b L D (q x)
  let B := tickets b L D (q y)
  have hle : D ≤ (A ∪ B).card := hc.symm.le.trans (Finset.card_le_card Finset.subset_union_left)
  obtain ⟨w,hw,hf⟩ := uniformFirst (A ∪ B) (Finset.card_pos.mp (hd.trans_le hle))
  have hwin (o) (hne : s o x ≠ s o y) : w o ∈ A ∆ B := by
    have h := Finset.mem_union.mp (hw o).1
    have hboth (ha : w o ∈ A) (hb : w o ∈ B) : False := by
      obtain ⟨hz,hz'⟩ := commonWinner hx (hi.mono Set.subset_union_left) (hs o x) ha
        (fun u hu => (hw o).2 u (Finset.mem_union_left _ hu))
      obtain ⟨hu,hu'⟩ := commonWinner hy (hi.mono Set.subset_union_right) (hs o y) hb
        (fun u hu => (hw o).2 u (Finset.mem_union_right _ hu))
      exact hne (hi (Or.inl hz) (Or.inr hu) (hz'.trans hu'.symm))
    rw [Finset.mem_symmDiff]
    exact h.elim (fun a => Or.inl ⟨a,hboth a⟩) (fun b => Or.inr ⟨b,fun a => hboth a b⟩)
  calc
    _ ≤ ∑ o, if w o ∈ A ∆ B then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro o _
      by_cases h : s o x ≠ s o y
      · simp [h,hwin o h]
      rw [ite_eq_right h]
      split <;> norm_num
    _ = _ := hf _ Finset.symmDiff_subset_union
    _ = (Fintype.card (Order L D) : ℝ) * ((A ∆ B).card / ((A ∪ B).card : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (by positivity) (by positivity : (0 : ℝ) < D)
        (by exact_mod_cast hle)).trans ht.le) (by positivity)

omit [StandardBorelSpace X] in
private lemma average (μ : Measure X) [IsProbabilityMeasure μ]
    {I : Type*} [Fintype I] (F : I → Set X) (hm : ∀ i, MeasurableSet (F i))
    {A : Set X} (ha : MeasurableSet A) {δ : ℝ} (hd : 0 < δ) (hA : μ.real A ≤ 3 * δ)
    (h : ∀ x ∉ A, (∑ i, if x ∈ F i then (1 : ℝ) else 0) ≤ Fintype.card I * (3 * δ)) :
    ∑ i, μ.real (F i) ≤ Fintype.card I * (6 * δ) := by
  let N := (Fintype.card I : ℝ)
  have hi (i) : Integrable ((F i).indicator (1 : X → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hm i)
  have hiA : Integrable (A.indicator (1 : X → ℝ)) μ := (integrable_const (1 : ℝ)).indicator ha
  have hpt : (fun x => ∑ i, (F i).indicator (1 : X → ℝ) x) ≤
      (fun x => N * (3 * δ) + N * A.indicator (1 : X → ℝ) x) := by
    intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx,Pi.one_apply,mul_one]
      have hle : ∑ i, (F i).indicator (1 : X → ℝ) x ≤ ∑ _i : I, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Set.indicator,Pi.one_apply]
        split <;> norm_num
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hle
      exact hle.trans (le_add_of_nonneg_left (by unfold N; positivity))
    simpa [Set.indicator,hx,N] using h x hx
  have hh := integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    ((integrable_const _).add (hiA.const_mul N)) hpt
  simp only [Pi.add_apply] at hh
  rw [integral_finsetSum _ (fun i _ => hi i),integral_add (integrable_const _)
    (hiA.const_mul N),integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_indicator_one ha] at hh
  simp_rw [integral_indicator_one (hm _)] at hh
  unfold N at hh
  nlinarith [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]


omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma approxBound {p q : X → X → ℝ} {δ : ℝ} (hq : Approx E p q δ)
    (hp : ∀ x, HasSum (p x) 1) (x y : X) (h : l1 (p x) (p y) < δ) :
    l1 (q x) (q y) < 3 * δ := by
  have h1 := tri (hq x).2.1.summable (hp x).summable (hq y).2.1.summable
  have h2 := tri (hp x).summable (hp y).summable (hq y).2.1.summable
  have he : l1 (q x) (p x) = l1 (p x) (q x) := tsum_congr fun z => abs_sub_comm _ _
  linarith [(hq x).2.2.2,(hq y).2.2.2]

set_option maxHeartbeats 600000 in
theorem stage : Expected.stage.{u} := by
  intro X _ _ μ _ E he g hg p hp b hb hi n hn
  let δ := (2 : ℝ)⁻¹ ^ n / (20 * n)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨j,A,hA,ha,hcomp⟩ := compare μ he hg hp n hd
  obtain ⟨q,hm,hq⟩ := approx he hg hp j hd
  obtain ⟨L,D,B,C,hD,hB,hb',hC,hc,hsep,hv⟩ := uniformData μ he hg hd hm hq hb hi n
  choose s hs ht using fun o : Order L D => sampler he hg hm hq hb hD o
  have hgood (x) (hx : x ∉ A ∪ B ∪ C) (i) (hi' : i < n) :
      Set.InjOn (namePrefix b L) (Function.support (q x) ∪ Function.support (q (g i x))) ∧
      valid D (q x) ∧ valid D (q (g i x)) ∧ l1 (q x) (q (g i x)) < 3 * δ := by
    simp only [Set.mem_union,not_or] at hx
    refine ⟨(hsep x hx.1.2).mono (Set.union_subset_union_right _ ?_),
      (hv x hx.2).1,(hv x hx.2).2 i hi',approxBound hq (hp.2.2.2.1 j) x _ (hcomp x hx.1.1 i hi')⟩
    exact fun z hz => Set.mem_iUnion₂.mpr ⟨i,hi',hz⟩
  have hcount (x) (hx : x ∉ A ∪ B ∪ C) (i) (hi' : i < n) :
      let y := g i x
      let T := fun w => tickets b L D (q w)
      (T x).card = D ∧ (T y).card = D ∧
      ((T x ∆ T y).card : ℝ) / D = l1 (q x) (q y) ∧ l1 (q x) (q y) < 3 * δ := by
    obtain ⟨hinj,hxv,hyv,hl⟩ := hgood x hx i hi'
    have hnq (w z) := ((hq w).2.2.1 z).1
    exact ⟨cardT (hq x).1 (hnq x) (hq x).2.1 hxv (hinj.mono Set.subset_union_left),
      cardT (hq _).1 (hnq _) (hq _).2.1 hyv (hinj.mono Set.subset_union_right),
      ticketDifference hD (hq x).1 (hq _).1 (hnq x) (hnq _) (hq x).2.1 (hq _).2.1 hxv hyv hinj,hl⟩
  refine ⟨j,L,D,q,A,B,C,s,hD,hm,hq,?_,hcomp,hsep,hv,fun o => ⟨hs o,ht o⟩,hcount,?_⟩
  · intro U hU
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hU
    rcases hU with rfl|rfl|rfl
    · exact ⟨hA,ha⟩
    · exact ⟨hB,hb'⟩
    · exact ⟨hC,hc⟩
  have hex : μ.real (A ∪ B ∪ C) ≤ 3 * δ := by
    linarith [measureReal_union_le (μ := μ) A B,measureReal_union_le (μ := μ) (A ∪ B) C]
  unfold loss
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (Fintype.card (Order L D) : ℝ) * (6 * δ) := by
      apply Finset.sum_le_sum
      intro i hi'
      have hil := Finset.mem_range.mp hi'
      apply average μ (fun o => {x | s o x ≠ s o (g i x)})
        (fun o => (measurableSet_eq_fun (hs o) ((hs o).comp (hg.1 i))).compl)
        ((hA.union hB).union hC) hd hex
      intro x hx
      obtain ⟨hinj,hxv,hyv,hl⟩ := hgood x hx i hil
      obtain ⟨hcard,_,heq,_⟩ := hcount x hx i hil
      refine le_trans ?_ (disagree (s := s) (fun o z => (ht o z).2) hD hxv hyv hinj hcard (heq.trans_lt hl))
      apply Finset.sum_le_sum
      intro o _
      by_cases h : s o x = s o (g i x) <;> simp [h]
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,δ]
      ring

theorem selectors : Expected.selectors.{u} := selectorsOfStage stage


omit [StandardBorelSpace X] in
/-- Convert Borel weights on the graph itself to the zero-extended convention. -/
theorem reiterOfGraph (he : Equivalence E)
    (hE : MeasurableSet {a : X × X | E a.1 a.2})
    (w : ℕ → {a : X × X // E a.1 a.2} → ℝ)
    (hm : ∀ j, Measurable (w j)) (hn : ∀ j a, 0 ≤ w j a)
    (hs : ∀ j x, HasSum (fun z : {z // E x z} => w j ⟨(x,z.val),z.property⟩) 1)
    (ht : ∀ x y (h : E x y), Tendsto (fun j => ∑' z : {z // E x z},
      |w j ⟨(x,z.val),z.property⟩ - w j ⟨(y,z.val),he.trans (he.symm h) z.property⟩|)
      atTop (𝓝 0)) :
    ∃ p, Reiter E p ∧ ∀ j x z (h : E x z), p j x z = w j ⟨(x,z),h⟩ := by
  let G := {a : X × X | E a.1 a.2}
  let p := fun j x z => if h : (x,z) ∈ G then w j ⟨(x,z),h⟩ else 0
  have onG (j x z) (h : E x z) : p j x z = w j ⟨(x,z),h⟩ := dite_eq_left h
  have offG (j x z) (h : ¬ E x z) : p j x z = 0 := dite_eq_right h
  have supp (j x z) (h : p j x z ≠ 0) : E x z := by
    by_contra hh
    exact h (offG j x z hh)
  refine ⟨p,⟨fun j => ?_,fun j x z => ?_,supp,fun j x => ?_,fun x y h => ?_⟩,onG⟩
  · exact (hm j).dite (g := fun _ => 0) measurable_const (show MeasurableSet G from hE)
  · unfold p
    split
    · exact hn _ _
    exact le_rfl
  · apply (hasSum_subtype_iff_of_support_subset (s := {z | E x z})
      (fun z hz => supp j x z hz)).mp
    change HasSum (fun z : {z // E x z} => p j x z.val) 1
    have eq : (fun z : {z // E x z} => p j x z.val) = (fun z : {z // E x z} => w j ⟨(x,z.val),z.property⟩) := funext fun z => onG j x z.val z.property
    rw [eq]
    exact hs j x
  · apply (ht x y h).congr
    intro j
    have hsupp : Function.support (fun z => |p j x z - p j y z|) ⊆
        Set.range (Subtype.val : {z // E x z} → X) := by
      intro z hz
      by_cases hez : E x z
      · exact ⟨⟨z,hez⟩,rfl⟩
      exact (hz (by simp only [offG j x z hez,offG j y z (fun hy => hez (he.trans h hy)),sub_self,abs_zero])).elim
    unfold l1
    rw [← Subtype.val_injective.tsum_eq hsupp]
    apply tsum_congr
    intro z
    rw [onG j x _ z.property,onG j y _ (he.trans (he.symm h) z.property)]

end PC2D1.FND06.Tickets

