import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.VaughtTopology
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OpenImage
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_05

namespace PC2D1.FND06.D02_03
open TopologicalSpace Vaught
universe u v

private theorem sameBorel {X : Type v} [m : MeasurableSpace X] [StandardBorelSpace X]
    [σ : TopologicalSpace X] [PolishSpace X] (h : borel X ≤ m) : borel X = m := by
  have hb : @StandardBorelSpace X (borel X) := by
    let := borel X
    have : BorelSpace X := ⟨rfl⟩
    infer_instance
  have hi : @Measurable X X m (borel X) id := fun _ hs => h _ hs
  refine le_antisymm h ?_
  intro s hs
  have him := (@C01_05.image_isomorphism X X m (borel X) _ hb id s hi hs
    (Function.injective_id.injOn)).1
  rwa [Set.image_id] at him

theorem realizeBorelAction : Expected.realizeBorelAction.{u,v} := by
  intro G X _ _ _ _ _ _ m _ _ ha
  have hc := countable_countableBasis G
  have hd := isBasis_countableBasis G
  obtain ⟨τ,B,hτ,_,he,hB,hbase,hcl,_,hcomp,_,htr⟩ := refinement ha hc hd
  let : TopologicalSpace X := τ
  have : BorelSpace X := ⟨he.symm⟩
  obtain ⟨hle,_,hcount,hT1,hreg,hact,hY,_,_,hq,hs,ho⟩ :=
    topology ha hc hd hB hbase hcl hcomp htr
  have : PolishSpace (good G B) := (C01_01.polish_subspace_iff _).mpr hY
  have hp :=
    @OpenImage.polishOpenImage (G × good G B) X _ _
      (generateFrom (generators (countableBasis G) B)) hcount hreg hT1
      (fun p => p.1 • (p.2 : X)) hq ho hs
  let σ := generateFrom (generators (countableBasis G) B)
  exact ⟨σ, hp, @sameBorel X m _ σ hp ((borel_anti hle).trans_eq he), hact⟩

end PC2D1.FND06.D02_03
