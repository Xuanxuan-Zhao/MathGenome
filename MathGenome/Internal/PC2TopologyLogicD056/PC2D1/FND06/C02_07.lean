import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import Mathlib.Logic.Encodable.Pi
import Mathlib.Order.WellFounded

namespace PC2D1.FND06.C02_07
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic C02_01 Filter Topology
open scoped Ordinal
universe u
attribute [local instance] cubePolish

private abbrev MatrixSeq := ℕ → Baire
private def block (n : ℕ) (a : MatrixSeq) : Fin n → Fin n → ℕ :=
  fun i j => a i j

private lemma pigeon {I : Type} [Countable I] (P : I → Ordinal.{u} → Prop)
    (down : ∀ i x y, x ≤ y → P i y → P i x)
    (all : ∀ b < ω₁, ∃ i, P i b) : ∃ i, ∀ b < ω₁, P i b := by
  by_contra! hn
  choose c hc hd using hn
  obtain ⟨i, hi⟩ := all (⨆ j, c j) (Ordinal.iSup_lt_omega_one hc)
  exact hd i (down i _ _ (Ordinal.le_iSup c i) hi)

variable {X : Type u} {R : X → X → Prop}

private lemma lower (h : WellFounded R) {x : X} {b : Ordinal.{u}}
    (hb : b < (h.apply x).rank) : ∃ y, R y x ∧ b ≤ (h.apply y).rank := by
  rw [Acc.rank_eq, Ordinal.lt_iSup_iff] at hb
  obtain ⟨⟨y, hy⟩, he⟩ := hb
  exact ⟨y, hy, Order.lt_succ_iff.mp he⟩

private def chainAt (f : Baire → X × X) (n : ℕ) (a : MatrixSeq) :=
  ∀ i < n, (f (a (i+1))).2 = (f (a i)).1

private def large (h : WellFounded R) (f : Baire → X × X) (n : ℕ) (a : MatrixSeq) :=
  chainAt f n a ∧ ∀ b < ω₁, ∃ d, block n d = block n a ∧ chainAt f n d ∧
    b ≤ (h.apply (f (d n)).1).rank

private lemma advance (h : WellFounded R) (f : Baire → X × X)
    (hf : Set.range f = {p | R p.1 p.2}) (n : ℕ) (a : MatrixSeq)
    (ha : large h f n a) : ∃ d, large h f (n+1) d ∧ block n d = block n a := by
  let P := fun (k : Fin (n+1) → Fin (n+1) → ℕ) (b : Ordinal.{u}) =>
    ∃ d, block (n+1) d = k ∧ block n d = block n a ∧ chainAt f (n+1) d ∧
      b ≤ (h.apply (f (d (n+1))).1).rank
  have hP : ∀ b < ω₁, ∃ k, P k b := by
    intro b hb
    obtain ⟨d, hd, hc, hr⟩ := ha.2 _ ((Cardinal.isSuccLimit_omega 1).succ_lt hb)
    obtain ⟨y, hy, hby⟩ := lower h (Order.succ_le_iff.mp hr)
    obtain ⟨z, hz⟩ := (show (y, (f (d n)).1) ∈ Set.range f by rw [hf]; exact hy)
    let e := Function.update d (n+1) z
    have he : ∀ i ≤ n, e i = d i := fun i hi => Function.update_of_ne (by omega) _ _
    have hz' : f (e (n+1)) = (y, (f (d n)).1) := by simpa [e] using hz
    refine ⟨_, e, rfl, ?_, ?_, by rw [hz']; exact hby⟩
    · rw [← hd]
      funext i j
      exact congrFun (he i i.isLt.le) j
    · intro i hi
      rw [he i (by omega)]
      by_cases hi' : i = n
      · subst i; rw [hz']
      · rw [he (i+1) (by omega)]
        exact hc i (by omega)
  obtain ⟨k, hk⟩ := pigeon P (by
    rintro i x y hxy ⟨d, he, hd, hc, hr⟩
    exact ⟨d, he, hd, hc, hxy.trans hr⟩) hP
  obtain ⟨d, he, hd, hc, _⟩ := hk 0 (Ordinal.omega_pos 1)
  refine ⟨d, ⟨hc, ?_⟩, hd⟩
  intro b hb
  obtain ⟨e, he', _, hc', hr⟩ := hk b hb
  exact ⟨e, he'.trans he.symm, hc', hr⟩

private lemma limitChain [TopologicalSpace X] [T2Space X] (f : Baire → X × X)
    (hf : Continuous f) (a : ℕ → MatrixSeq) (hc : ∀ n, chainAt f n (a n))
    (hs : ∀ n, block n (a (n+1)) = block n (a n)) :
    ∃ z : MatrixSeq, ∀ i, (f (z (i+1))).2 = (f (z i)).1 := by
  let z : MatrixSeq := fun i j => a (max i j + 1) i j
  have ht (i : ℕ) : Tendsto (fun n => a n i) atTop (𝓝 (z i)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max i j + 1)] with n hn
    change z i j = a n i j
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact ih.trans (congrFun (congrFun (hs n).symm
        (⟨i, by omega⟩ : Fin n)) (⟨j, by omega⟩ : Fin n))
  refine ⟨z, fun i => tendsto_nhds_unique_of_eventuallyEq
    ((hf.snd.continuousAt).tendsto.comp (ht (i+1)))
    ((hf.fst.continuousAt).tendsto.comp (ht i)) ?_⟩
  filter_upwards [eventually_gt_atTop i] with n hn
  exact hc n i hn

theorem relation_bound [MeasurableSpace X] [StandardBorelSpace X] (R : X → X → Prop)
    (ha : standardAnalytic {p : X × X | R p.1 p.2}) (h : WellFounded R) :
    ∃ b : Ordinal.{u}, b < ω₁ ∧ ∀ x, (h.apply x).rank < b := by
  classical
  let := upgradeStandardBorel X
  by_contra! hu
  have edge (b : Ordinal.{u}) (hb : b < ω₁) :
      ∃ p : X × X, R p.1 p.2 ∧ b ≤ (h.apply p.1).rank := by
    obtain ⟨x, hx⟩ := hu _ ((Cardinal.isSuccLimit_omega 1).succ_lt hb)
    obtain ⟨y, hy, hr⟩ := lower h (Order.succ_le_iff.mp hx)
    exact ⟨(y,x), hy, hr⟩
  obtain ⟨p, hp, _⟩ := edge 0 (Ordinal.omega_pos 1)
  obtain ⟨f, hf, hr⟩ := (analytic_iff_range ⟨p, hp⟩).mp ((standardAnalytic_iff _).mp ha)
  have start : large h f 0 (fun _ _ => 0) := by
    refine ⟨fun i hi => by omega, ?_⟩
    intro b hb
    obtain ⟨q, hq, hle⟩ := edge b hb
    obtain ⟨z, hz⟩ := (show q ∈ Set.range f by rw [hr]; exact hq)
    exact ⟨fun _ => z, by funext i; exact Fin.elim0 i, fun i hi => by omega,
      by simp only [hz]; exact hle⟩
  let a : (n : ℕ) → {d // large h f n d} :=
    Nat.rec (motive := fun n => {d // large h f n d}) ⟨_, start⟩
      (fun n d => ⟨(advance h f hr n d d.property).choose,
        (advance h f hr n d d.property).choose_spec.1⟩)
  obtain ⟨z, hz⟩ := limitChain f hf (fun n => (a n).val) (fun n => (a n).property.1)
    (fun n => (advance h f hr n (a n).val (a n).property).choose_spec.2)
  apply (wellFounded_iff_isEmpty_descending_chain.mp h).false
  refine ⟨fun i => (f (z i)).2, fun i => ?_⟩
  dsimp only
  rw [hz]
  exact (show f (z i) ∈ {p | R p.1 p.2} by rw [← hr]; exact Set.mem_range_self _)

private abbrev Tr := FND05.SequenceTrees.Tree ℕ
private abbrev Cube := Word ℕ → Bool
private abbrev Node := Cube × Word ℕ

lemma child_wf (T : Tr) (ht : body T = ∅) : WellFounded (child T) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨s, hs⟩
  have step (n : ℕ) : s n <+: s (n+1) := by
    obtain ⟨k, hk⟩ := (hs n).2
    exact ⟨[k], hk.symm⟩
  have pref (i n : ℕ) (hin : i ≤ n) : s i <+: s n := by
    induction n, hin using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih => exact ih.trans (step n)
  have len (n : ℕ) : n ≤ (s n).length := by
    induction n with
    | zero => omega
    | succ n ih =>
      obtain ⟨k,hk⟩ := (hs n).2
      rw [hk, List.length_append]
      exact Nat.succ_le_succ ih
  let x : Baire := fun i => (s (i+1))[i]'(len (i+1))
  have hx : x ∈ body T := by
    intro n
    apply T.property _ (hs n).1
    rw [List.prefix_iff_getElem]
    refine ⟨by simp [initial]; exact (Nat.le_succ n).trans (len _), ?_⟩
    intro i hi
    simp only [initial, List.length_ofFn] at hi
    simp only [initial, List.getElem_ofFn]
    exact (pref (i+1) (n+1) (by omega)).getElem (len (i+1))
  rw [ht] at hx
  exact hx

private def familyRel (A : Set Tr) (x y : Node) : Prop :=
  ∃ T ∈ A, x.1 = code T ∧ y.1 = code T ∧ child T x.2 y.2

private lemma code_inj : Function.Injective code := by
  classical
  intro S T h
  apply Subtype.ext
  ext s
  simpa [code] using congrFun h s

private lemma family_wf (A : Set Tr) (ht : ∀ T ∈ A, body T = ∅) :
    WellFounded (familyRel A) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨s, hs⟩
  obtain ⟨T, hT, _, h0, _⟩ := hs 0
  have eq (n : ℕ) : (s n).1 = code T := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      obtain ⟨U, _, hu, hv, _⟩ := hs n
      exact hu.trans (hv.symm.trans ih)
  apply (wellFounded_iff_isEmpty_descending_chain.mp (child_wf T (ht T hT))).false
  refine ⟨fun n => (s n).2, fun n => ?_⟩
  obtain ⟨U, _, _, hu, hc⟩ := hs n
  rwa [code_inj (hu.symm.trans (eq n))] at hc

local instance wordTopology : TopologicalSpace (Word ℕ) := ⊥
local instance wordDiscrete : DiscreteTopology (Word ℕ) := ⟨rfl⟩
local instance wordPolish : PolishSpace (Word ℕ) := by constructor
local instance wordMeas : MeasurableSpace (Word ℕ) := borel _
local instance wordBorel : BorelSpace (Word ℕ) := ⟨rfl⟩

private lemma family_analytic (A : Set Tr) (ha : analytic (code '' A)) :
    standardAnalytic {p : Node × Node | familyRel A p.1 p.2} := by
  classical
  let g : Word ℕ → ℕ → Cube → Node × Node :=
    fun s k c => ((c, s ++ [k]), (c, s))
  let D := fun (s : Word ℕ) (k : ℕ) => (code '' A) ∩ {c : Cube | c (s ++ [k]) = true}
  have he : {p : Node × Node | familyRel A p.1 p.2} =
      ⋃ s, ⋃ k, g s k '' D s k := by
    ext ⟨⟨c,t⟩, d,s⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, familyRel]
    constructor
    · rintro ⟨T, hT, rfl, rfl, ht, k, rfl⟩
      exact ⟨s, k, code T, ⟨⟨T, hT, rfl⟩, by simp [code, ht]⟩, rfl⟩
    · rintro ⟨w, k, e, ⟨⟨T,hT,rfl⟩, ht⟩, he⟩
      simp only [g, Prod.mk.injEq] at he
      rcases he with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
      exact ⟨T,hT,rfl,rfl, by simpa [code] using ht, k, rfl⟩
  rw [standardAnalytic_iff, he]
  apply analytic_iUnion
  intro s
  apply analytic_iUnion
  intro k
  apply analytic_image ((measurable_id.prodMk measurable_const).prodMk
    (measurable_id.prodMk measurable_const))
  unfold D
  rw [Set.inter_eq_iInter]
  apply analytic_iInter
  intro b
  cases b
  · exact analytic_of_borel (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
  · exact ha

private lemma compare_rank {A : Set Tr} (h : WellFounded (familyRel A))
    {T : Tr} (ht : T ∈ A) (hw : WellFounded (child T)) (s : Word ℕ) :
    (hw.apply s).rank ≤ (h.apply (code T, s)).rank := by
  induction s using hw.induction with
  | h s ih =>
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨t, hts⟩
    have he : familyRel A (code T,t) (code T,s) := ⟨T, ht, rfl, rfl, hts⟩
    exact Order.succ_le_iff.mpr ((ih t hts).trans_lt ((h.apply _).rank_lt_of_rel he))

theorem tree_bound (A : Set (FND05.SequenceTrees.Tree ℕ)) (ha : analytic (code '' A))
    (ht : ∀ T ∈ A, body T = ∅) :
    ∃ b : Ordinal.{0}, b < ω₁ ∧ ∀ T ∈ A, ∃ h : WellFounded (child T),
      ∀ s, (h.apply s).rank < b := by
  have hw := family_wf A ht
  obtain ⟨b, hb, hr⟩ := relation_bound _ (family_analytic A ha) hw
  refine ⟨b, hb, fun T hT => ⟨child_wf T (ht T hT), fun s => ?_⟩⟩
  exact (compare_rank hw hT (child_wf T (ht T hT)) s).trans_lt (hr _)

end PC2D1.FND06.C02_07
