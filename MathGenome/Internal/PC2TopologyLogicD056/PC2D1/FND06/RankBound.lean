import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankBound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_02

namespace PC2D1.FND06.RankBound
open Analytic C02_01 Set
open scoped Ordinal
universe u v
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  {P : Set X} {r : X → Ordinal.{v}}

private lemma interAnalytic {A B : Set X} (ha : standardAnalytic A)
    (hb : standardAnalytic B) : standardAnalytic (A ∩ B) := by
  let := upgradeStandardBorel X
  let F := fun b : Bool => if b then A else B
  have e : A ∩ B = ⋂ b, F b := by ext; simp [F, and_comm]
  rw [e]
  apply (standardAnalytic_iff _).mpr
  apply analytic_iInter
  rintro (_ | _)
  · exact (standardAnalytic_iff _).mp hb
  · exact (standardAnalytic_iff _).mp ha

private lemma pre {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : X → Y} (hf : Measurable f) {A : Set Y} (ha : standardAnalytic A) :
    standardAnalytic (f ⁻¹' A) := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  exact (standardAnalytic_iff _).mpr (analytic_preimage hf ((standardAnalytic_iff _).mp ha))

private lemma segment (h : Comparisons P r) {y : X} (hy : y ∈ P) :
    MeasurableSet {x | x ∈ P ∧ r x ≤ r y} := by
  obtain ⟨W,C,S,D,hw,hc,_,_,e⟩ := h
  let f := fun x : X => (x,y)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  apply (C02_02.borel_iff _).mpr
  constructor
  · rw [show {x | x ∈ P ∧ r x ≤ r y} = f ⁻¹' W from
      Set.ext fun x => (e y hy x).1.symm]
    exact pre hf hw
  · rw [show {x | x ∈ P ∧ r x ≤ r y} = f ⁻¹' C from
      Set.ext fun x => (e y hy x).2.1.symm]
    exact pre hf hc

private lemma measurableDown (h : Comparisons P r) {A : Set X} (ha : A ⊆ P)
    (hc : (r '' A).Countable)
    (hd : ∀ x ∈ P, ∀ y ∈ A, r x ≤ r y → x ∈ A) : MeasurableSet A := by
  have e : A = ⋃ b ∈ r '' A, {x | x ∈ P ∧ r x ≤ b} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion₂.mpr ⟨r x, ⟨x,hx,rfl⟩, ha hx, le_rfl⟩
    · intro hx
      obtain ⟨_,⟨y,hy,rfl⟩,hp,hl⟩ := mem_iUnion₂.mp hx
      exact hd x hp y hy hl
  rw [e]
  apply MeasurableSet.biUnion hc
  rintro _ ⟨y,hy,rfl⟩
  exact segment h (ha hy)

private lemma cuts (h : Comparisons P r) (b : Ordinal.{v}) (hb : b < ω₁) :
    MeasurableSet {x | x ∈ P ∧ r x < b} ∧ MeasurableSet {x | x ∈ P ∧ r x ≤ b} := by
  constructor
  · refine measurableDown h (fun _ hx => hx.1) ?_ (fun _ hx _ hy hl => ⟨hx,hl.trans_lt hy.2⟩)
    exact (Cardinal.countable_Iio_of_lt_omega_one hb).mono (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)
  · refine measurableDown h (fun _ hx => hx.1) ?_ (fun _ hx _ hy hl => ⟨hx,hl.trans hy.2⟩)
    apply (Cardinal.countable_Iio_of_lt_omega_one ((Cardinal.isSuccLimit_omega 1).succ_lt hb)).mono
    rintro _ ⟨x,hx,rfl⟩
    exact Order.lt_succ_iff.mpr hx.2

private def below (P : Set X) (r : X → Ordinal.{v}) (x y : X) :=
  x ∈ P ∧ r x < r y

private lemma wf (P : Set X) (r : X → Ordinal.{v}) : WellFounded (below P r) :=
  (InvImage.wf r wellFounded_lt).mono fun _ _ h => h.2

private noncomputable def normRank (P : Set X) (r : X → Ordinal.{v}) (x : X) :=
  ((wf P r).apply x).rank

private lemma compare {x y : X} (hy : y ∈ P) :
    normRank P r x ≤ normRank P r y ↔ r x ≤ r y := by
  constructor
  · intro h
    by_contra! ht
    exact (not_lt.mpr h) (((wf P r).apply x).rank_lt_of_rel ⟨hy,ht⟩)
  · intro h
    unfold normRank
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨z,hz⟩
    exact Order.succ_le_iff.mpr (((wf P r).apply y).rank_lt_of_rel ⟨hz.1,hz.2.trans_le h⟩)

private lemma noGaps (P : Set X) (r : X → Ordinal.{v}) (x : X) :
    ∀ b < normRank P r x, ∃ y ∈ P, normRank P r y = b := by
  induction x using (wf P r).induction with
  | h x ih =>
    intro b hb
    rw [normRank, Acc.rank_eq, Ordinal.lt_iSup_iff] at hb
    obtain ⟨⟨y,hy⟩,hl⟩ := hb
    have le : b ≤ normRank P r y := Order.lt_succ_iff.mp hl
    rcases le.eq_or_lt with he | lt
    · exact ⟨y,hy.1,he.symm⟩
    · exact ih y hy b lt

private lemma bounded (h : Comparisons P r) (A : Set X) (ha : A ⊆ P)
    (han : standardAnalytic A) : ∃ b < ω₁, ∀ x ∈ A, normRank P r x < b := by
  obtain ⟨W,C,S,D,hw,_,hs,_,e⟩ := h
  let B := Prod.fst '' (W ∩ (Prod.snd ⁻¹' A))
  have hb : standardAnalytic B := by
    let := upgradeStandardBorel X
    exact (standardAnalytic_iff _).mpr (analytic_projection ((standardAnalytic_iff _).mp
      (interAnalytic hw (pre measurable_snd han))))
  have sub : B ⊆ P := by
    rintro _ ⟨⟨x,y⟩,⟨hxy,hy⟩,rfl⟩
    exact ((e y (ha hy) x).1.mp hxy).1
  let R := fun x y : X => (x,y) ∈ S ∧ y ∈ B
  have hr : WellFounded R := by
    apply (wf P r).mono
    intro x y h
    exact (e y (sub h.2) x).2.2.1.mp h.1
  have ar : standardAnalytic {p : X × X | R p.1 p.2} :=
    interAnalytic hs (pre measurable_snd hb)
  obtain ⟨b,bl,bh⟩ := C02_07.relation_bound R ar hr
  have le (x : X) : x ∈ B → normRank P r x ≤ (hr.apply x).rank := by
    induction x using (wf P r).induction with
    | h x ih =>
      intro hx
      rw [normRank, Acc.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨z,hz⟩
      have hzB : z ∈ B := by
        obtain ⟨⟨w,y⟩,⟨hwy,hy⟩,rfl⟩ := hx
        have hl := ((e y (ha hy) w).1.mp hwy).2
        exact ⟨(z,y),⟨(e y (ha hy) z).1.mpr ⟨hz.1,hz.2.le.trans hl⟩,hy⟩,rfl⟩
      have rel : R z x := ⟨(e x (sub hx) z).2.2.1.mpr hz,hx⟩
      exact Order.succ_le_iff.mpr ((ih z hz hzB).trans_lt ((hr.apply x).rank_lt_of_rel rel))
  refine ⟨b,bl,fun x hx => (le x ?_).trans_lt (bh x)⟩
  exact ⟨(x,x),⟨(e x (ha hx) x).1.mpr ⟨ha hx,le_rfl⟩,hx⟩,rfl⟩

private lemma preserved (h : Comparisons P r) : Comparisons P (normRank P r) := by
  obtain ⟨W,C,S,D,hw,hc,hs,hd,e⟩ := h
  refine ⟨W,C,S,D,hw,hc,hs,hd,fun y hy x => ?_⟩
  have weak : (x ∈ P ∧ r x ≤ r y) ↔ (x ∈ P ∧ normRank P r x ≤ normRank P r y) :=
    and_congr_right fun _ => (compare hy).symm
  have strict : (x ∈ P ∧ r x < r y) ↔ (x ∈ P ∧ normRank P r x < normRank P r y) := by
    apply and_congr_right
    intro hx
    rw [← not_le, ← not_le, compare hx]
  obtain ⟨a,b,c,d⟩ := e y hy x
  exact ⟨a.trans weak,b.trans weak,c.trans strict,d.trans strict⟩

theorem normalize :
  ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Set Y) (r : Y → Ordinal.{v}), standardCoanalytic P → Comparisons P r →
    (∀ b : Ordinal.{v}, b < ω₁ →
      MeasurableSet {x | x ∈ P ∧ r x < b} ∧ MeasurableSet {x | x ∈ P ∧ r x ≤ b}) ∧
    ∃ n : Y → Ordinal.{u}, Comparisons P n ∧
      (∀ x ∈ P, ∀ y ∈ P, n x ≤ n y ↔ r x ≤ r y) ∧
      (∀ x ∈ P, ∀ b < n x, ∃ y ∈ P, n y = b) ∧
      (∀ x ∈ P, n x < ω₁) ∧
      (∀ A : Set Y, A ⊆ P → standardAnalytic A → ∃ b < ω₁, ∀ x ∈ A, n x < b) ∧
      (∀ b : Ordinal.{u}, b < ω₁ →
        MeasurableSet {x | x ∈ P ∧ n x < b} ∧ MeasurableSet {x | x ∈ P ∧ n x ≤ b}) ∧
      (MeasurableSet P ↔ (n '' P).Countable) := by
  intro Y m s P r _ h
  have hn := preserved h
  refine ⟨cuts h, normRank P r, hn, fun _ _ _ hy => compare hy,
    fun x _ => noGaps P r x, ?_, bounded h, cuts hn, ?_⟩
  · intro x hx
    let := upgradeStandardBorel Y
    have a : standardAnalytic ({x} : Set Y) :=
      ((C02_02.borel_iff _).mp (measurableSet_singleton x)).1
    obtain ⟨b,hb,hl⟩ := bounded h {x} (singleton_subset_iff.mpr hx) a
    exact (hl x rfl).trans hb
  · constructor
    · intro hp
      obtain ⟨b,hb,hl⟩ := bounded h P Subset.rfl (((C02_02.borel_iff _).mp hp).1)
      apply (Cardinal.countable_Iio_of_lt_omega_one hb).mono
      rintro _ ⟨x,hx,rfl⟩
      exact hl x hx
    · intro hc
      exact measurableDown hn Subset.rfl hc (fun _ hx _ _ _ => hx)

end PC2D1.FND06.RankBound
