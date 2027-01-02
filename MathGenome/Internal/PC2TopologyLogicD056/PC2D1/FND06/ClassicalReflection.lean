import Mathlib.Analysis.Real.Cardinality
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ClassicalReflection
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_02

namespace PC2D1.FND06.ClassicalReflection
open FND05.SequenceTrees Analytic Spaces RankMaps C02_08 C02_01
universe u

private lemma detect {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {B : Set X} (hb : analytic B) :
    ∃ T : X → Rooted, BorelFamily T ∧ (∀ x, x ∈ B ↔ (body (T x).val).Nonempty) := by
  have hc : standardCoanalytic Bᶜ := by
    unfold standardCoanalytic dual
    rw [compl_compl]
    exact (standardAnalytic_iff _).mpr hb
  obtain ⟨T, ht, e, _⟩ := ranks Bᶜ hc
  refine ⟨T, ht, fun x => ?_⟩
  exact not_iff_not.mp (e x)

private lemma borelSection {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {T : X → Rooted} (ht : BorelFamily T) (S : Rooted) (hs : ¬ (body S.val).Nonempty) :
    MeasurableSet {x | Weak S (T x)} := by
  have h : BorelFamily (fun _ : X => S) := fun s => by
    by_cases e : s ∈ S.val.val <;> simp [e]
  refine (C02_02.borel_iff _).mpr ⟨(coding _ _ h ht).1, ?_⟩
  have eq : {x | Weak S (T x)}ᶜ = {x | Strict (T x) S} := by
    ext x
    change ¬ Weak S (T x) ↔ Strict (T x) S
    rw [strict_iff _ _ hs]
    by_cases b : (body (T x).val).Nonempty
    · simp [b, (into_branch S (T x) b).1]
    · simp [weak_iff _ _ b, hs, b]
  rw [eq]
  exact (coding _ _ ht h).2

theorem reflection : Expected.reflection.{u} := by
  intro X t p Φ failure B hb good
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨A, ha, nonBorel⟩ := C02_04.exists_analytic_not_borel ℝ
  obtain ⟨S, hs, es⟩ := detect ha
  obtain ⟨T, ht, et⟩ := detect hb
  let F := {q : ℝ × X | Weak (S q.1) (T q.2)}
  have hf : analytic F := by
    have a : BorelFamily (fun q : ℝ × X => S q.1) := fun s => measurable_fst (hs s)
    have b : BorelFamily (fun q : ℝ × X => T q.2) := fun s => measurable_snd (ht s)
    exact (standardAnalytic_iff F).mp (coding _ _ a b).1
  have sub (z : ℝ) : B ⊆ sectionAt F z :=
    fun x hx => (into_branch (S z) (T x) ((et x).mp hx)).1
  by_contra none
  have eq : Aᶜ = {z | ¬ Φ (sectionAt F z)} := by
    ext z
    constructor
    · intro hz h
      exact none ⟨sectionAt F z, borelSection ht (S z) (fun b => hz ((es z).mpr b)), sub z, h⟩
    · intro bad hz
      have same : sectionAt F z = B := by
        refine Set.Subset.antisymm ?_ (sub z)
        intro x hx
        apply (et x).mpr
        by_contra h
        exact ((weak_iff (S z) (T x) h).mp hx).1 ((es z).mp hz)
      exact bad (same.symm ▸ good)
  have hc : analytic Aᶜ := eq.symm ▸ failure ℝ F hf
  have hm : MeasurableSet A := (C02_02.borel_iff A).mpr
    ⟨(standardAnalytic_iff _).mpr ha, (standardAnalytic_iff _).mpr hc⟩
  apply nonBorel
  rwa [← BorelSpace.measurable_eq (α := ℝ)]

end PC2D1.FND06.ClassicalReflection
