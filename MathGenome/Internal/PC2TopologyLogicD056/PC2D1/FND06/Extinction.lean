import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Extinction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_10a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ClosedStability

namespace PC2D1.FND06.Extinction
open TopologicalSpace Ordinal OrdinalApprox Analytic C02_01 Effros
universe u
section
variable {Y Z : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace Z] [StandardBorelSpace Z] {A B : Set Y}

private lemma borelA (h : MeasurableSet A) : standardAnalytic A := by
  let := upgradeStandardBorel Y
  exact (standardAnalytic_iff _).mpr (analytic_of_borel h)

private lemma preA {f : Z → Y} (hf : Measurable f) (h : standardAnalytic A) :
    standardAnalytic (f ⁻¹' A) := by
  let := upgradeStandardBorel Y
  let := upgradeStandardBorel Z
  exact (standardAnalytic_iff _).mpr (analytic_preimage hf ((standardAnalytic_iff _).mp h))

private lemma imageA {f : Y → Z} (hf : Measurable f) (h : standardAnalytic A) :
    standardAnalytic (f '' A) := by
  let := upgradeStandardBorel Y
  let := upgradeStandardBorel Z
  exact (standardAnalytic_iff _).mpr (analytic_image hf ((standardAnalytic_iff _).mp h))

private lemma andA (h : standardAnalytic A) (k : standardAnalytic B) :
    standardAnalytic (A ∩ B) := by
  let := upgradeStandardBorel Y
  rw [standardAnalytic_iff, Set.inter_eq_iInter]
  apply analytic_iInter
  intro i
  cases i
  · exact (standardAnalytic_iff _).mp k
  · exact (standardAnalytic_iff _).mp h

private lemma orA (h : standardAnalytic A) (k : standardAnalytic B) :
    standardAnalytic (A ∪ B) := by
  let := upgradeStandardBorel Y
  rw [standardAnalytic_iff, Set.union_eq_iUnion]
  apply analytic_iUnion
  intro i
  cases i
  · exact (standardAnalytic_iff _).mp k
  · exact (standardAnalytic_iff _).mp h
end

variable {X : Type u} [TopologicalSpace X]

theorem measurable_piece {U : Set X} (hU : IsOpen U) : Measurable (piece U) := by
  apply measurable_generateFrom
  rintro _ ⟨V,hV,rfl⟩
  have e : piece U ⁻¹' hit V = hit (V ∩ U) := by
    ext K
    constructor
    · rintro ⟨x,hx,hv⟩
      obtain ⟨y,hy,hu,hk⟩ := mem_closure_iff.mp hx V hV hv
      exact ⟨y,hk,hy,hu⟩
    · rintro ⟨x,hx,hv,hu⟩
      exact ⟨x,subset_closure ⟨hu,hx⟩,hv⟩
  rw [e]
  exact measurable_hit (hV.inter hU)

variable [PolishSpace X]

theorem inclusion : MeasurableSet {p : Closeds X × Closeds X | p.1 ≤ p.2} := by
  have e : {p : Closeds X × Closeds X | p.1 ≤ p.2} =
      ⋂ U : countableBasis X, (Prod.fst ⁻¹' hit U.val)ᶜ ∪ (Prod.snd ⁻¹' hit U.val) := by
    ext ⟨F,G⟩
    rw [Set.mem_iInter]
    constructor
    · intro h U
      apply or_iff_not_imp_left.mpr
      intro hn
      obtain ⟨x,hx,hu⟩ := not_not.mp hn
      exact ⟨x,h hx,hu⟩
    · intro h x hx
      by_contra hn
      obtain ⟨U,hu,hxu,hs⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
        (show x ∈ (G : Set X)ᶜ from hn) G.isClosed.isOpen_compl
      obtain ⟨y,hy,hyu⟩ := (h ⟨U,hu⟩).resolve_left (fun hn => hn ⟨x,hx,hxu⟩)
      exact hs hyu hy
  rw [e]
  apply MeasurableSet.iInter
  intro U
  have h := measurable_hit (isOpen_of_mem_countableBasis U.property)
  exact (h.preimage measurable_fst).compl.union (h.preimage measurable_snd)

omit [PolishSpace X] in
lemma no_survival (D : Closeds X →o Closeds X) {F H : Closeds X}
    (hd : F ∈ dies D) (hle : H ≤ F) (hp : H ≤ D H) : H = ⊥ := by
  obtain ⟨a,ha⟩ := hd
  suffices H ≤ gfpApprox D F a by rw [ha] at this; exact bot_unique this
  clear ha
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [gfpApprox]
    exact le_inf hle (le_iInf fun b => le_iInf fun hb => hp.trans (D.monotone (ih b hb)))

private def rel (D : Closeds X →o Closeds X) (A : Set (Closeds X))
    (p q : Closeds X × Closeds X) : Prop :=
  p.1 ∈ A ∧ q.2 ≤ D p.2 ∧ (p.1 = q.1 ∧ p.2 ≤ p.1 ∧ q.2 ≠ ⊥)

omit [PolishSpace X] in
private lemma wf (D : Closeds X →o Closeds X) {A : Set (Closeds X)}
    (ha : A ⊆ dies D) : WellFounded (rel D A) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨s,h⟩
  have eq (n : ℕ) : (s n).1 = (s 0).1 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (h n).2.2.1.trans ih
  let H := ⨆ n, (s (n+1)).2
  have le : H ≤ (s 0).1 := iSup_le fun n =>
    (h n).2.2.2.1.trans (eq (n+1)).le
  have hp : H ≤ D H := iSup_le fun n =>
    (h (n+1)).2.1.trans (D.monotone (le_iSup (fun k => (s (k+1)).2) (n+1)))
  have hd := ha (show (s 0).1 ∈ A by rw [← eq 1]; exact (h 0).1)
  have he := no_survival D hd le hp
  exact (h 1).2.2.2.2 (bot_unique ((le_iSup (fun k => (s (k+1)).2) 0).trans he.le))

omit [PolishSpace X] in
private lemma ranks (D : Closeds X →o Closeds X) {A : Set (Closeds X)}
    (h : WellFounded (rel D A)) {F : Closeds X} (hf : F ∈ A)
    (a : Ordinal.{u}) (ha : gfpApprox D F a ≠ ⊥) :
    a ≤ (h.apply (F,gfpApprox D F a)).rank := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    apply le_of_not_gt
    intro hl
    let b := (h.apply (F,gfpApprox D F a)).rank
    have hn : gfpApprox D F b ≠ ⊥ := fun he =>
      ha (bot_unique ((gfpApprox_anti_right D hl.le).trans he.le))
    have e : rel D A (F,gfpApprox D F b) (F,gfpApprox D F a) :=
      ⟨hf,gfpApprox_le_apply_gfpApprox_of_lt D hl,rfl,gfpApprox_le D,ha⟩
    exact (ih b hl hn).not_gt ((h.apply _).rank_lt_of_rel e)

theorem closed_extinction : Expected.closed_extinction.{u} := by
  intro X _ _ _ D hd ht
  constructor
  · change standardAnalytic (dies D)ᶜ
    let W := {p : Closeds X × Closeds X | p.2 ≤ D p.2} ∩
      {p : Closeds X × Closeds X | p.2 ≤ p.1 ∧ p.2 ≠ ⊥}
    have e : (dies D)ᶜ = Prod.fst '' W := by
      ext F
      constructor
      · intro hn
        obtain ⟨a,_,he⟩ := ClosedStability.exists_fixed_stage D hd F
        exact ⟨(F,gfpApprox D F a),⟨he.ge,gfpApprox_le D,fun h => hn ⟨a,h⟩⟩,rfl⟩
      · rintro ⟨⟨F,H⟩,⟨hp,hle,hn⟩,rfl⟩ h
        exact hn (no_survival D h hle hp)
    rw [e]
    apply imageA measurable_fst
    exact andA (preA (measurable_snd.prodMk measurable_snd) ht)
      (borelA ((inclusion.preimage (measurable_snd.prodMk measurable_fst)).inter
        (measurableSet_eq_fun measurable_snd measurable_const).compl))
  · intro A ha hs
    have hw := wf D hs
    have hr : standardAnalytic {p : (Closeds X × Closeds X) × (Closeds X × Closeds X) | rel D A p.1 p.2} := by
      exact andA (preA measurable_fst.fst ha)
        (andA (preA (measurable_snd.snd.prodMk measurable_fst.snd) ht)
          (borelA ((measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
            ((inclusion.preimage (measurable_fst.snd.prodMk measurable_fst.fst)).inter
              (measurableSet_eq_fun measurable_snd.snd measurable_const).compl))))
    obtain ⟨b,hb,h⟩ := C02_07.relation_bound _ hr hw
    refine ⟨b,hb,fun F hf => ?_⟩
    by_contra hn
    exact (ranks D hw hf b hn).not_gt (h _)

theorem compact_extinction : Expected.compact_extinction.{u} := by
  classical
  intro X _ _ _ _ _ d hd ht
  let := Effros.standard X
  let e := Compacts.toCloseds (α := X)
  have hm : Measurable e := by
    apply measurable_generateFrom
    rintro _ ⟨U,hU,rfl⟩
    exact (Compacts.isOpen_inter_nonempty_of_isOpen hU).measurableSet
  let f := fun K : Closeds X =>
    if h : IsCompact (K : Set X) then e (d ⟨K,h⟩) else K
  have hc (K : Closeds X) : f K ≤ K := by
    unfold f
    split
    · exact hd _
    · exact le_rfl
  have mono : Monotone f := by
    intro J K hj
    by_cases h : IsCompact (K : Set X)
    · have h' := h.of_isClosed_subset J.isClosed hj
      simp only [f,dite_eq_left h,dite_eq_left h']
      exact d.monotone (show (⟨J,h'⟩ : Compacts X) ≤ ⟨K,h⟩ from hj)
    · exact (hc J).trans (hj.trans (by simp [f,h]))
  let D : Closeds X →o Closeds X := ⟨f,mono⟩
  have agree (K : Compacts X) : D (e K) = e (d K) := by
    change f (e K) = _
    rw [show f (e K) = _ from dite_eq_left (show IsCompact (e K : Set X) from K.isCompact)]
    rfl
  refine ⟨D,hc,agree,?_⟩
  have eq : {p : Closeds X × Closeds X | p.1 ≤ D p.2} =
      (fun p : Compacts X × Compacts X => (e p.1,e p.2)) ''
        {p : Compacts X × Compacts X | p.1 ≤ d p.2} ∪
      ({p : Closeds X × Closeds X | p.1 ≤ p.2} ∩
        (Prod.snd ⁻¹' {K : Closeds X | IsCompact (K : Set X)})ᶜ) := by
    ext ⟨J,K⟩
    constructor
    · intro h
      by_cases hk : IsCompact (K : Set X)
      · have hj := hk.of_isClosed_subset J.isClosed (h.trans (hc K))
        left
        refine ⟨(⟨J,hj⟩,⟨K,hk⟩),?_,rfl⟩
        change J ≤ D (e ⟨K,hk⟩) at h
        rw [agree] at h
        exact h
      · exact Or.inr ⟨h.trans (hc K),hk⟩
    · rintro (⟨⟨L,M⟩,hl,he⟩ | ⟨hl,hn⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        change e L ≤ D (e M)
        rw [agree]
        exact hl
      · change ¬ IsCompact (K : Set X) at hn
        change J ≤ f K
        simp only [f,dite_eq_right hn]
        exact hl
  have hD : standardAnalytic {p : Closeds X × Closeds X | p.1 ≤ D p.2} := by
    rw [eq]
    exact orA (imageA ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd)) ht)
      (borelA (inclusion.inter (((C02_10a.closed_sets X).2.1.preimage measurable_snd).compl)))
  obtain ⟨hco,hb⟩ := closed_extinction D hc hD
  refine ⟨preA hm (show standardAnalytic (dies D)ᶜ from hco),?_⟩
  intro A ha hs
  obtain ⟨b,hb',he⟩ := hb _ (imageA hm ha) (Set.image_subset_iff.mpr hs)
  exact ⟨b,hb',fun F hf => he _ ⟨F,hf,rfl⟩⟩

omit [PolishSpace X] in
lemma mem_remove {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (H : Set (Closeds X)) (K : Closeds X) (x : X) :
    x ∈ remove B hB H K ↔ x ∈ K ∧ ∀ U : B, x ∈ U.val → piece U K ∉ H := by
  constructor
  · intro h
    exact ⟨h.1,fun U hx hp => h.2 (Set.mem_iUnion.mpr ⟨U,Set.mem_iUnion.mpr ⟨hp,hx⟩⟩)⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro hm
    obtain ⟨U,hu⟩ := Set.mem_iUnion.mp hm
    obtain ⟨hp,hy⟩ := Set.mem_iUnion.mp hu
    exact h U hy hp

theorem hereditary : Expected.hereditary.{u} := by
  intro X _ _ _ B hB hc H hH _ hh
  have test (J K : Closeds X) : J ≤ remove B hB H K ↔ J ≤ K ∧
      ∀ U : B, J ∈ hit U → piece U K ∉ H := by
    constructor
    · intro h
      refine ⟨fun x hx => (h hx).1,?_⟩
      rintro U ⟨x,hx,hu⟩
      exact ((mem_remove hB H K x).mp (h hx)).2 U hu
    · rintro ⟨hle,ht⟩ x hx
      exact (mem_remove hB H K x).mpr ⟨hle hx,fun U hu => ht U ⟨x,hx,hu⟩⟩
  refine ⟨fun _ _ hx => hx.1,?_,test,?_⟩
  · intro J K hj
    have h := (test _ J).mp le_rfl
    apply (test _ K).mpr
    exact ⟨h.1.trans hj,fun U hu hp => h.2 U hu
      (hh _ _ (closure_mono (Set.inter_subset_inter_right _ hj)) hp)⟩
  · have eq : {p : Closeds X × Closeds X | p.1 ≤ remove B hB H p.2} =
        {p : Closeds X × Closeds X | p.1 ≤ p.2} ∩
        ⋂ U : B, (Prod.fst ⁻¹' hit U.val)ᶜ ∪ ((piece U ∘ Prod.snd) ⁻¹' Hᶜ) := by
      ext ⟨J,K⟩
      simp only [Set.mem_ofPred_eq, test, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Function.comp_apply, imp_iff_not_or]
    rw [eq]
    apply andA (borelA inclusion)
    let := hc.to_subtype
    let := upgradeStandardBorel (Closeds X × Closeds X)
    rw [standardAnalytic_iff]
    apply analytic_iInter
    intro U
    have ho := hB.isOpen U.property
    exact (standardAnalytic_iff _).mp (orA
      (borelA ((measurable_hit ho).preimage measurable_fst).compl)
      (preA ((measurable_piece ho).comp measurable_snd) (show standardAnalytic Hᶜ from hH)))

theorem isolated : Expected.isolated.{u} := by
  intro X _ _ _ B hB H
  refine ⟨?_,?_,?_,?_⟩
  · apply borelA
    have eq : Hᶜ = ⋃ U : countableBasis X, ⋃ V : countableBasis X,
        ⋃ (_ : Disjoint U.val V.val), hit U.val ∩ hit V.val := by
      ext K
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_compl_iff]
      constructor
      · intro hn
        by_contra h
        apply hn
        intro x hx y hy
        by_contra ne
        obtain ⟨S,T,hs,ht,hxS,hyT,hd⟩ := t2_separation ne
        obtain ⟨U,hu,hxu,hus⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hxS hs
        obtain ⟨V,hv,hyv,hvt⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hyT ht
        exact h ⟨⟨U,hu⟩,⟨V,hv⟩,hd.mono hus hvt,⟨x,hx,hxu⟩,⟨y,hy,hyv⟩⟩
      · rintro ⟨U,V,hd,⟨x,hx,hu⟩,⟨y,hy,hv⟩⟩ hk
        have he : x = y := hk hx hy
        subst y
        exact Set.disjoint_left.mp hd hu hv
    rw [eq]
    exact MeasurableSet.iUnion fun U => MeasurableSet.iUnion fun V =>
      MeasurableSet.iUnion fun _ =>
        (measurable_hit (isOpen_of_mem_countableBasis U.property)).inter
          (measurable_hit (isOpen_of_mem_countableBasis V.property))
  · exact Set.subsingleton_empty
  · intro J K h hk x hx y hy
    exact hk (h hx) (h hy)
  · intro K x
    rw [mem_remove]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro S hs hxs
      obtain ⟨U,hu,hxu,hus⟩ := hB.exists_subset_of_mem_open hxs hs
      by_contra hn
      apply h ⟨U,hu⟩ hxu
      have sub : closure (U ∩ (K : Set X)) ⊆ {x} := by
        apply closure_minimal _ isClosed_singleton
        rintro y ⟨hy,hk⟩
        exact Classical.byContradiction fun he => hn ⟨y,hk,hus hy,he⟩
      intro y hy z hz
      exact Set.subsingleton_singleton (sub hy) (sub hz)
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro U hu hp
      obtain ⟨y,hy,hyu,ne⟩ := h U (hB.isOpen U.property) hu
      exact ne (hp (subset_closure ⟨hyu,hy⟩) (subset_closure ⟨hu,hx⟩))

end PC2D1.FND06.Extinction
