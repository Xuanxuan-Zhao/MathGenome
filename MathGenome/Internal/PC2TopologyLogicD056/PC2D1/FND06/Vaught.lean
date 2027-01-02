import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Vaught
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CategoryKernel
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_03

namespace PC2D1.FND06.Vaught
open Set TopologicalSpace
universe u v

namespace Realization
abbrev T := @Vaught.T.{u,v}
abbrev S := @Vaught.S.{u,v}
end Realization

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem translateT [MulAction G X] (U : Set G) (A : Set X) (h : G) (x : X) :
    h • x ∈ T U A ↔ x ∈ T ((· * h) '' U) A := by
  let e := Homeomorph.mulRight h
  let P := {g : G | g • h • x ∈ A} ∩ U
  have he : e '' P = {g : G | g • x ∈ A} ∩ ((· * h) '' U) := by
    ext g
    constructor
    · rintro ⟨k, ⟨hk, hu⟩, rfl⟩
      exact ⟨show (k * h) • x ∈ A from (mul_smul k h x).symm ▸ hk, k, hu, rfl⟩
    · rintro ⟨hg, k, hu, rfl⟩
      exact ⟨k, ⟨show k • h • x ∈ A from (mul_smul k h x) ▸ hg, hu⟩, rfl⟩
  change ¬ IsMeagre P ↔ ¬ IsMeagre _
  rw [← he]
  apply not_congr
  refine ⟨e.isInducing.isMeagre_image, fun hm => ?_⟩
  apply (e.symm.isInducing.isMeagre_image hm).mono
  intro g hg
  exact ⟨e g, mem_image_of_mem e hg, e.symm_apply_apply g⟩

theorem translate [MulAction G X] (U : Set G) (A : Set X) (h : G) (x : X) :
    (h • x ∈ T U A ↔ x ∈ T ((· * h) '' U) A) ∧
    (h • x ∈ S U A ↔ x ∈ S ((· * h) '' U) A) :=
  ⟨translateT U A h x, not_congr (translateT U Aᶜ h x)⟩

variable [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [m : MeasurableSpace X]
  [StandardBorelSpace X] [MulAction G X]

theorem measurable (ha : Measurable (fun p : G × X => p.1 • p.2))
    {U : Set G} (ho : IsOpen U) {A : Set X} (hm : MeasurableSet A) :
    MeasurableSet (T U A) ∧ MeasurableSet (S U A) := by
  obtain ⟨t, hb, hp⟩ := (inferInstance : StandardBorelSpace X).polish
  have aux (C : Set X) (hc : MeasurableSet C) : MeasurableSet (T U C) := by
    have h : MeasurableSet {p : X × G | p.2 • p.1 ∈ C} := (ha.comp measurable_swap) hc
    rw [BorelSpace.measurable_eq (α := X × G)] at h
    rw [hb.measurable_eq]
    exact borel_nonmeagre_sections h ho
  exact ⟨aux A hm, (aux _ hm.compl).compl⟩

private structure Stage (X : Type v) [m : MeasurableSpace X] where
  t : TopologicalSpace X
  pol : @PolishSpace X t
  borel_eq : @borel X t = m
  B : Set (Set X)
  ct : B.Countable
  cl : ∀ A ∈ B, @IsClopen X t A

private theorem step (ha : Measurable (fun p : G × X => p.1 • p.2))
    {D : Set (Set G)} (hc : D.Countable) (hd : IsTopologicalBasis D) (q : Stage X) :
    ∃ r : Stage X, r.t ≤ q.t ∧ generateFrom r.B ≤ q.t ∧ q.B ⊆ r.B ∧
      (∀ A ∈ q.B, Aᶜ ∈ r.B) ∧ (∀ A ∈ q.B, ∀ C ∈ q.B, A ∩ C ∈ r.B) ∧
      ∀ U ∈ D, ∀ A ∈ q.B, T U A ∈ r.B ∧ S U A ∈ r.B := by
  let := q.t
  have := q.pol
  have : BorelSpace X := ⟨q.borel_eq.symm⟩
  let F := countableBasis X ∪ (q.B ∪ (compl '' q.B ∪
    (image2 (· ∩ ·) q.B q.B ∪ (image2 T D q.B ∪ image2 S D q.B))))
  have cf : F.Countable := (countable_countableBasis X).union (q.ct.union
    ((q.ct.image _).union ((q.ct.image2 q.ct _).union
      ((hc.image2 q.ct _).union (hc.image2 q.ct _)))))
  have hm (A) (hA : A ∈ q.B) : MeasurableSet A := (q.cl A hA).2.measurableSet
  have mf : ∀ A ∈ F, @MeasurableSet X (borel X) A := by
    rw [show borel X = m from q.borel_eq]
    rintro _ (h|h|⟨A,hA,rfl⟩|⟨A,hA,C,hC,rfl⟩|⟨U,hU,A,hA,rfl⟩|⟨U,hU,A,hA,rfl⟩)
    · exact (isOpen_of_mem_countableBasis h).measurableSet
    · exact hm _ h
    · exact (hm A hA).compl
    · exact (hm A hA).inter (hm C hC)
    · exact (measurable ha (hd.isOpen hU) (hm A hA)).1
    · exact (measurable ha (hd.isOpen hU) (hm A hA)).2
  have gen : generateFrom F ≤ q.t := (generateFrom_anti
    (show countableBasis X ⊆ F from subset_union_left)).trans_eq
    (eq_generateFrom_countableBasis X).symm
  obtain ⟨t, hl, hp, -, he, hcl⟩ := C01_03.refine_borel F cf mf
  refine ⟨⟨t, hp, he.trans q.borel_eq, F, cf, hcl⟩, hl, ?_, ?_, ?_, ?_, ?_⟩
  · exact gen
  · intro A hA
    exact .inr (.inl hA)
  · exact fun A hA => .inr (.inr (.inl (mem_image_of_mem _ hA)))
  · exact fun A hA C hC => .inr (.inr (.inr (.inl (mem_image2_of_mem hA hC))))
  · intro U hU A hA
    exact ⟨.inr (.inr (.inr (.inr (.inl (mem_image2_of_mem hU hA))))),
      .inr (.inr (.inr (.inr (.inr (mem_image2_of_mem hU hA)))))⟩

private theorem initial (X : Type v) [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ q : Stage X, univ ∈ q.B := by
  obtain ⟨t, hb, hp⟩ := (inferInstance : StandardBorelSpace X).polish
  exact ⟨⟨t, hp, hb.measurable_eq.symm, {univ}, countable_singleton _,
    by rintro _ rfl; exact isClopen_univ⟩, rfl⟩

theorem refinement (ha : Measurable (fun p : G × X => p.1 • p.2))
    {D : Set (Set G)} (hc : D.Countable) (hd : IsTopologicalBasis D) :
    ∃ (r : TopologicalSpace X) (B : Set (Set X)),
      @PolishSpace X r ∧ @ZeroDimensionalSpace X r ∧ @borel X r = m ∧
      B.Countable ∧ @IsTopologicalBasis X r B ∧ (∀ A ∈ B, @IsClopen X r A) ∧
      univ ∈ B ∧ (∀ A ∈ B, Aᶜ ∈ B) ∧ (∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B) ∧
      ∀ U ∈ D, ∀ A ∈ B, T U A ∈ B ∧ S U A ∈ B := by
  obtain ⟨q, hq⟩ := initial X
  choose f smaller gen inc comp inters tr using step ha hc hd
  let a : ℕ → Stage X := Nat.rec q (fun _ r => f r)
  let t := fun n => (a n).t
  let b := fun n => (a n).B
  let B := ⋃ n, b n
  have mono : Monotone b := monotone_nat_of_le_succ fun n => inc (a n)
  have sub (n : ℕ) : b n ⊆ B := subset_iUnion b n
  have hu : univ ∈ B := sub 0 hq
  have hi : ∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B := by
    intro A hA C hC
    obtain ⟨i, h⟩ := mem_iUnion.mp hA
    obtain ⟨j, k⟩ := mem_iUnion.mp hC
    exact sub (max i j + 1) (inters (a (max i j)) A (mono (le_max_left i j) h)
      C (mono (le_max_right i j) k))
  have le0 (n : ℕ) : t n ≤ t 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (smaller (a n)).trans ih
  let r := ⨅ n, t n
  have pr : @PolishSpace X r := PolishSpace.iInf ⟨0, le0⟩ (fun n => (a n).pol)
  have cl : ∀ A ∈ B, @IsClopen X r A := by
    intro A hA
    obtain ⟨n, hn⟩ := mem_iUnion.mp hA
    have h := (a n).cl A hn
    exact ⟨h.1.mono (iInf_le t n), h.2.mono (iInf_le t n)⟩
  have eq : r = generateFrom B := by
    refine le_antisymm (le_generateFrom fun A hA => (cl A hA).2) (le_iInf fun n => ?_)
    exact (generateFrom_anti (sub (n+1))).trans (gen (a n))
  have basis : @IsTopologicalBasis X r B :=
    isTopologicalBasis_of_subbasis_of_finiteInter eq ⟨hu, fun _ h _ k => hi _ h _ k⟩
  refine ⟨r, B, pr, ZeroDimensionalSpace.of_isTopologicalBasis cl basis,
    (MeasureTheory.borel_eq_borel_of_le pr (a 0).pol (iInf_le t 0)).trans (a 0).borel_eq,
    countable_iUnion (fun n => (a n).ct), basis, cl, hu, ?_, hi, ?_⟩
  · intro A hA
    obtain ⟨n, hn⟩ := mem_iUnion.mp hA
    exact sub (n+1) (comp (a n) A hn)
  · intro U hU A hA
    obtain ⟨n, hn⟩ := mem_iUnion.mp hA
    obtain ⟨h, k⟩ := tr (a n) U hU A hn
    exact ⟨sub (n+1) h, sub (n+1) k⟩

end PC2D1.FND06.Vaught
