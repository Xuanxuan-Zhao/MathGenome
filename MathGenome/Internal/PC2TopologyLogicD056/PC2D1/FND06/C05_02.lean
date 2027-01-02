import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_05

namespace PC2D1.FND06.C05_02
open Analytic MeasureTheory TopologicalSpace PC2D1.FND05.SequenceTrees
universe u v

theorem selection : Expected.selection.{u,v} := by
  intro X Y mX sX mY sY P hP D
  let M := MeasurableSpace.generateFrom {A : Set X | standardAnalytic A}
  letI : MeasurableSpace X := mX
  letI : MeasurableSpace D := M.comap (Subtype.val : D → X)
  suffices ∃ f : D → Y, (∀ x, (x.val, f x) ∈ P) ∧ Measurable f by
    obtain ⟨f, hf, hm⟩ := this
    refine ⟨f, hf, hm, fun B hB => ?_⟩
    obtain ⟨A, hA, he⟩ := hm hB
    refine ⟨A, he, hA, @Regularity.generated_universal X mX sX A hA, ?_⟩
    intro t p b
    apply Regularity.generated_baire
    have e : M = MeasurableSpace.generateFrom {S : Set X | analytic S} := by
      unfold M
      congr 1
      exact Set.ext fun S => @C02_01.standardAnalytic_iff X t p mX b sX S
    rw [← e]
    exact hA
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  cases isEmpty_or_nonempty Y with
  | inl h =>
    have : IsEmpty D := ⟨fun x => h.false x.property.choose⟩
    exact ⟨isEmptyElim, fun x => isEmptyElim x, measurable_of_empty _⟩
  | inr h =>
    obtain ⟨F, hF, e⟩ := (C02_01.analytic_iff_closed P).mp
      ((C02_01.standardAnalytic_iff P).mp hP)
    let G : Set (X × Y × Baire) :=
      (fun q : X × Y × Baire => ((q.1, q.2.1), q.2.2)) ⁻¹' F
    have hG : IsClosed G := hF.preimage (by fun_prop)
    let K : D → Closeds (Y × Baire) := fun x =>
      ⟨(fun z => (x.val, z)) ⁻¹' G, hG.preimage (continuous_const.prodMk continuous_id)⟩
    have hn (x : D) : (K x : Set (Y × Baire)).Nonempty := by
      obtain ⟨y, hy⟩ := x.property
      rw [e] at hy
      obtain ⟨⟨p, a⟩, ha, hp⟩ := hy
      change p = (x.val, y) at hp
      subst p
      exact ⟨(y, a), ha⟩
    have hm : Measurable K := by
      apply measurable_generateFrom
      rintro _ ⟨U, ho, rfl⟩
      let S := G ∩ Prod.snd ⁻¹' U
      have hs : MeasurableSet S :=
        hG.measurableSet.inter (ho.measurableSet.preimage measurable_snd)
      have ha : standardAnalytic (Prod.fst '' S) :=
        (C02_01.standardAnalytic_iff _).mpr
          (C02_01.analytic_projection (C02_01.analytic_of_borel hs))
      refine ⟨Prod.fst '' S, MeasurableSpace.measurableSet_generateFrom ha, ?_⟩
      ext x
      constructor
      · rintro ⟨⟨a, z⟩, ⟨hz, hu⟩, he⟩
        change a = x.val at he
        subst a
        exact ⟨z, hz, hu⟩
      · rintro ⟨z, hz, hu⟩
        exact ⟨(x.val, z), ⟨hz, hu⟩, rfl⟩
    obtain ⟨g, hg, hk, _⟩ := (C05_01.choosing (Y × Baire)).2 D K hm hn
    refine ⟨fun x => (g 0 x).1, fun x => ?_, measurable_fst.comp (hg 0)⟩
    rw [e]
    exact ⟨((x.val, (g 0 x).1), (g 0 x).2), hk 0 x, rfl⟩

end PC2D1.FND06.C05_02
