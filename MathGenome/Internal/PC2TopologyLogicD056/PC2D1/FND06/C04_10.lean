import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_08

namespace PC2D1.FND06.C04_10
open C04_01 C04_03 PC2D1.FND05.SequenceTrees
universe u v

private theorem throughTail {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (E : Setoid X) (F : Setoid Y)
    (hE : MeasurableSet {p : X × X | E.r p.1 p.2})
    (hF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (he : Hyperfinite E) (hf : ¬ Smooth F) : ∃ f : X → Y, BorelEmbedding E F f := by
  have hc (x : X) : Set.Countable {y | E.r x y} := by
    obtain ⟨R, _, fin, _, eq⟩ := he
    apply (Set.countable_iUnion fun n => (fin n x).countable).mono
    exact fun y hy => Set.mem_iUnion.mpr ((eq x y).mp hy)
  obtain ⟨f, ⟨mf, rf⟩, injf⟩ := (C04_08.cuttingOrbits E hE hc).2.2.2.mp he
  letI := upgradeStandardBorel Y
  obtain ⟨g, cg, injg, rg⟩ := (C04_05.glimmEffros F hF).1.resolve_left hf
  exact ⟨g ∘ f, ⟨cg.measurable.comp mf, fun x y => (rf x y).trans (rg _ _)⟩, injg.comp injf⟩

theorem mutualEmbeddings : Expected.mutualEmbeddings.{u,v} := by
  intro X Y _ _ _ _ E F hE hF he hf ne nf
  exact ⟨throughTail E F hE hF he nf, throughTail F E hF hE hf ne⟩

private def prepend (b : Bool) (x : Cantor) : Cantor
  | 0 => b
  | n+1 => x n

theorem nonsaturatedImage : Expected.nonsaturatedImage := by
  refine ⟨prepend false, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply measurable_pi_iff.mpr
    rintro (_ | n)
    · exact measurable_const
    · exact measurable_pi_apply n
  · intro x y
    constructor
    · rintro ⟨n, h⟩
      refine ⟨n+1, ?_⟩
      intro i hi
      cases i with
      | zero => exact rfl
      | succ i => exact h i (Nat.le_of_succ_le_succ hi)
    · rintro ⟨n, h⟩
      exact ⟨n, fun i hi => h (i+1) (Nat.le.step hi)⟩
  · intro x y h
    exact funext fun i => congrFun h (i+1)
  · intro x
    refine ⟨rfl, fun _ => rfl, prepend true x, ⟨1, ?_⟩, ?_, rfl, fun _ => rfl⟩
    · rintro (_ | i) hi
      · exact False.elim (Nat.not_succ_le_zero _ hi)
      · rfl
    · rintro ⟨z, hz⟩
      exact Bool.false_ne_true (congrFun hz 0)

end PC2D1.FND06.C04_10
