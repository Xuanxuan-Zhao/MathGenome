import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ClassicalReflection
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DiagonalSelector
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_06

namespace PC2D1.FND06.C05_09
open Spaces Analytic ProbabilityTheory MeasureTheory Set C02_01
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [PolishSpace X] [PolishSpace Y] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [BorelSpace Y]

private theorem reflectLarge {P : Set (X × Y)} (hp : coanalytic P)
    (L : X → Set Y → Prop) (hl : ∀ x, L x (sectionAt P x))
    (test : ∀ (Z : Type) [TopologicalSpace Z] [PolishSpace Z]
      (A : Set ((Z × X) × Y)), analytic A →
      analytic {p : Z × X | ¬ L p.2 (sectionAt A p)ᶜ}) :
    ∃ Q, MeasurableSet Q ∧ Q ⊆ P ∧ ∀ x, L x (sectionAt Q x) := by
  let Φ := fun B : Set (X × Y) => ∀ x, L x (sectionAt Bᶜ x)
  have failure : ∀ (Z : Type) [TopologicalSpace Z] [PolishSpace Z]
      (F : Set (Z × X × Y)), analytic F → analytic {z | ¬ Φ (sectionAt F z)} := by
    intro Z t p F hf
    borelize Z
    let f := fun q : (Z × X) × Y => (q.1.1,q.1.2,q.2)
    have hm : Measurable f := (show Continuous f by unfold f; fun_prop).measurable
    have h := analytic_projection (test Z (f ⁻¹' F) (analytic_preimage hm hf))
    convert h using 1
    ext z
    change (¬ ∀ x, L x (sectionAt (sectionAt F z)ᶜ x)) ↔ _
    rw [not_forall]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(z,x),hx,rfl⟩
    · rintro ⟨⟨z,x⟩,hx,rfl⟩
      exact ⟨x,hx⟩
  have good : Φ Pᶜ := by unfold Φ; rw [compl_compl]; exact hl
  obtain ⟨C,hc,hs,hg⟩ := ClassicalReflection.reflection Φ failure Pᶜ hp good
  rw [← @BorelSpace.measurable_eq (X × Y) _ _ _] at hc
  exact ⟨Cᶜ,hc.compl,compl_subset_comm.mp hs,hg⟩

theorem counterexample : Expected.counterexample := by
  obtain ⟨_,_,P,_,ha,hs,hd,_,hf,hg⟩ := DiagonalSelector.counterexample
  exact ⟨P,ha,hs,hd,hf,hg⟩

private theorem liftGraph {P Q G : Set (X × Y)} (hs : Q ⊆ P)
    (hd : ∀ x, (sectionAt Q x).Nonempty) (hg : IsUniformization Q G) :
    IsUniformization P G :=
  ⟨hg.1.trans hs, fun x _ => hg.2 x (hd x)⟩

theorem category : Expected.category.{u,v} := by
  intro X Y tx ty px py P hp hl
  borelize X
  borelize Y
  have test : ∀ (Z : Type) [TopologicalSpace Z] [PolishSpace Z]
      (A : Set ((Z × X) × Y)), analytic A →
      analytic {p | ¬ ¬ IsMeagre (sectionAt A p)ᶜ} := by
    intro Z t p A ha
    simpa only [not_not, inter_univ] using (C03_07.analyticSize ha).2.2 isOpen_univ
  obtain ⟨Q,hq,hs,hlq⟩ := reflectLarge hp (fun _ S => ¬ IsMeagre S) hl test
  obtain ⟨G,hm,hg⟩ := (C05_06.category hq (fun x _ => hlq x)).2
  rw [← @BorelSpace.measurable_eq (X × Y) _ _ _]
  exact ⟨G,hm,liftGraph hs (fun x => nonempty_of_not_isMeagre (hlq x)) hg⟩

private theorem analyticFull (κ : Kernel X Y) [IsMarkovKernel κ]
    {A : Set (X × Y)} (ha : analytic A) :
    analytic {x | ¬ 0 < κ x (sectionAt A x)ᶜ} := by
  let I := {q : ℚ // (q : ℝ) < 1}
  let T := fun q : I => {x | (q.val : ℝ) < (κ x).real (sectionAt A x)}
  have h : analytic (⋂ q, T q) :=
    analytic_iInter fun q => (C03_07.measureTests κ (q.val : ℝ)).1 ha
  convert h using 1
  ext x
  rw [mem_setOf, mem_iInter]
  have hn : NullMeasurableSet (sectionAt A x) (κ x) :=
    (KernelSections.analyticEvaluation κ ha).1 x
  rw [pos_iff_ne_zero, not_not, ← measureReal_eq_zero_iff (measure_ne_top _ _),
    probReal_compl_eq_one_sub₀ hn, sub_eq_zero]
  constructor
  · intro he q
    change (q.val : ℝ) < (κ x).real (sectionAt A x)
    rw [← he]
    exact q.property
  · intro hall
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
      exact (not_lt.mpr hq.le) (hall ⟨q,hq'⟩)
    · have hn' := measureReal_nonneg (μ := κ x) (s := (sectionAt A x)ᶜ)
      rw [probReal_compl_eq_one_sub₀ hn] at hn'
      exact sub_nonneg.mp hn'

theorem positive : Expected.positive.{u,v} := by
  intro X Y tx ty px py mx bx my by' P hp κ hk hl
  have test : ∀ (Z : Type) [TopologicalSpace Z] [PolishSpace Z]
      (A : Set ((Z × X) × Y)), analytic A →
      analytic {p | ¬ 0 < κ p.2 (sectionAt A p)ᶜ} := by
    intro Z t p A ha
    borelize Z
    exact analyticFull (κ.comap Prod.snd measurable_snd) ha
  obtain ⟨Q,hq,hs,hlq⟩ := reflectLarge hp (fun x S => 0 < κ x S) hl test
  obtain ⟨G,hm,hg⟩ := (C05_06.positive hq κ (fun x _ => hlq x)).2
  refine ⟨G,hm,liftGraph hs (fun x => ?_) hg⟩
  by_contra he
  have h := hlq x
  rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty] at h
  exact lt_irrefl _ h

end PC2D1.FND06.C05_09
