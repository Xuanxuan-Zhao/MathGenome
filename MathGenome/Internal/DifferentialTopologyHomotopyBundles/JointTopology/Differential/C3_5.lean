import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSeparate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_4
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Differential
open SmoothManifolds MorseData MorseOpen Separation Set MeasureTheory Filter Topology
open private perturb tendstoPerturb from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSeparate
universe u

/-- TOP02-3.5. Openness, density, finiteness and separation on closed manifolds. -/
theorem morseGeneric : Contracts.morseGenericType.{u} := by
  intro n a M _ _ S hb
  refine ⟨?_, ?_, ?_⟩
  · simpa [hb] using isOpenMorse S
  · let := scalarSmoothTopology S
    intro f
    apply mem_closure_iff_nhds.mpr
    intro W hW
    obtain ⟨l,h,V,_,hs,_,hV,_,_,ha⟩ :=
      finitePerturbations S univ univ isCompact_univ isOpen_univ (Subset.refl _) (by simp [hb])
    let b : Fin l → Functions S := fun i => ⟨h i, (hs i).1⟩
    -- The full-measure set meets the preimage of every smooth neighborhood.
    have hd := Measure.dense_of_ae (ha f.val f.property)
    obtain ⟨t,ht,hgood⟩ := mem_closure_iff_nhds.mp (hd 0) _ (tendstoPerturb f b hW)
    exact ⟨perturb f b t, ht, (perturb f b t).property, fun p => hgood p (hV (mem_univ p))⟩
  · intro f hf
    have hfin := finiteCritical S f.val hf
    refine ⟨hfin, ?_⟩
    intro W hW
    let := S.topologicalManifold.hausdorff
    obtain ⟨U,hU,hd⟩ := hfin.t2_separation
    obtain ⟨_,g,hg,shift,hinj⟩ := (separate S f hf (by simp [hb])
      (fun i => U i.val) (fun i => (hU i.val).2.mem_nhds (hU i.val).1)
      (fun i j hij => hd i.property j.property (fun e => hij (Subtype.ext e))) W hW).2
    exact ⟨g,hg,shift.1,hinj,shift.2.2.2⟩

end JointTopology.Differential
