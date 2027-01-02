import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FramedSlabSlices
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collapse

open Set Topology
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.FramedSlabSlices
open BordismSpec FramedCollapseSpec FramedSlabSlicesSpec

variable {d k d' k' : ℕ} {M : Type}

private lemma resize_compress (R : k = k') (c : ℝ) (v : V k) :
    resize R ((1 + c * ‖v‖)⁻¹ • v) =
      (1 + c * ‖resize R v‖)⁻¹ • resize R v := by
  subst k'
  rfl

private lemma resize_tube (D : d = d') (R : k = k') (u : M × V k → V d)
    (hu : Function.Injective u) :
    let a := fun z : M × V k' => resize D (u (z.1,resize R.symm z.2))
    Function.Injective a ∧ ∀ p, project a p =
      OnePoint.map (resize R) (project u (OnePoint.map (resize D.symm) p)) := by
  subst d' k'
  refine ⟨hu, fun p => ?_⟩
  change project u p = OnePoint.map id (project u (OnePoint.map id p))
  rw [OnePoint.map_id, OnePoint.map_id]
  rfl

theorem slices : FramedSlabSlicesSpec.slices := by
  intro n T A B hD hR kD kR a b c f he ha hb
  let : CompactSpace T.W := T.compact
  let e := fun z : T.W × V T.r => f (z.1,(1 + c * ‖z.2‖)⁻¹ • z.2)
  have slice (t : I) (L : F n) (D : L.d = T.d) (R : L.r = T.r) (u : Tube L)
      (h : Endpoint T L D R u c f t) (p : S T.d) :
      Collapse.bordism e he (t,p) =
        OnePoint.map (resize R) (project u.e (OnePoint.map (resize D.symm) p)) := by
    obtain ⟨g,hu,ht,left,right⟩ := h
    let a' := fun z : L.M × V T.r => resize D (u.e (z.1,resize R.symm z.2))
    obtain ⟨inj,proj⟩ := resize_tube D R u.e u.embedding.injective
    have agree (w : T.W) (x : L.M)
        (m : ∀ v, f (w,v) = (t,resize D (g (x,resize R.symm v)))) (v : V T.r) :
        e (w,v) = (t,a' (x,v)) := by
      change f (w,(1 + c * ‖v‖)⁻¹ • v) = (t,resize D (u.e (x,resize R.symm v)))
      rw [m,resize_compress,hu]
    obtain ⟨i,mi⟩ := Classical.axiomOfChoice right
    refine Eq.trans (Collapse.bordism_slice e he t a' inj i
      (fun z => (agree _ _ (mi z.1).2 z.2).symm) ?_ p) (proj p)
    rintro y ⟨⟨w,v⟩,hy⟩
    obtain ⟨x,m⟩ := left w (ht w v (congrArg Prod.fst hy))
    exact ⟨(x,v),congrArg Prod.snd ((agree w x m v).symm.trans hy)⟩
  exact ⟨Collapse.bordism e he, Collapse.bordism_infty e he,
    slice 0 A hD hR a ha, slice 1 B kD kR b hb⟩

end IndexGeometry.TOP05.FramedSlabSlices
