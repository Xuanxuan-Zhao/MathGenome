import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalElastic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalRecordTests
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

namespace PC2D1.FND06.InternalElastic
open PreExtender TypeRecords D01_09c2
universe u

theorem unbounded : Expected.unbounded.{u} := by
  intro M _ W Z H δ η wd ord lt n x tuple β bound
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  -- The archive and restriction argument already works with model-coded vectors.
  obtain ⟨κ, above, below, inaccessible, moves⟩ :=
    D01_09c3.movesAbove Z H.property wd ord lt tuple bound
  obtain ⟨s, os, succ⟩ := HierarchyProof.successorOrd F (D01_09e1.ord ord)
  have so := (ordinalRealize W.r (fun _ => s) ()).2.1.mpr os
  have step := (succ η).mpr (.inr rfl)
  have ds := os.1 η step δ lt
  have lifted : Internal.Tuple W s n x := by
    refine ⟨tuple.1, tuple.2.1, fun i hi => ?_⟩
    obtain ⟨y, get, rank⟩ := tuple.2.2 i hi
    exact ⟨y, get, inVMono F so step rank⟩
  obtain ⟨b, realized⟩ := types W Z H.val s δ n x κ so
    (TypeArchive.inaccDomain F inaccessible tuple.1).1 (os.1 δ ds κ below) (ordinalInV F so ds) lifted
  refine ⟨κ, above, below, inaccessible, s, b, succ, realized, ?_⟩
  apply (InternalRecordTests.elasticIff F H.property so realized).mpr
  exact ⟨(WoodinSize.size W.r Z δ wd).1, inaccessible, below, η, succ,
    ordinalInV F ord lt, tuple, moves⟩

end PC2D1.FND06.InternalElastic
