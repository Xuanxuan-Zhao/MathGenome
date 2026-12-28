import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.FrameSubbundleGluing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Bundles.FrameSubbundleGluing
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence SmoothFrames
open Specs.Geo0702.Core.PrincipalGluing Specs.Geo0702.Core.Principal
open private smooth_comp smooth_to_open smooth_of_restrictions point_transition point_act from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

set_option maxHeartbeats 1500000 in
theorem result : statement := by
  classical
  intro frames K _ n X _ S W D k N inv loc
  obtain ⟨C,hC⟩ := (frames K k).1
  choose U ho hm a ha using loc
  let O : Cover X X := ⟨U,ho,fun x => ⟨x,hm x⟩⟩
  let g := fun i j (z : ↥(U i ∩ U j)) =>
    (a j ⟨z.val,z.property.2⟩).trans (a i ⟨z.val,z.property.1⟩).symm
  have hg (i j) : IsSmooth (openManifold S _ ((ho i).inter (ho j))) C.L (g i j) := by
    let T := openManifold S _ ((ho i).inter (ho j))
    have hp : IsSmooth T S Subtype.val :=
      (SmoothManifolds.exists_openSubset_smoothManifold S _ ((ho i).inter (ho j))).choose_spec.2.2
    apply (C.test T _).mpr
    intro v
    apply (ha i T (fun z => ⟨z.val,z.property.1⟩) hp _).mpr
    have hv : SmoothOnBase T (fun _ => v) Set.univ := by
      intro p _
      refine ⟨continuousAt_const, fun c _ _ => ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ => v,contDiffOn_const,?_⟩⟩
      exact Filter.EventuallyEq.rfl
    have H := (ha j T (fun z => ⟨z.val,z.property.2⟩) hp _).mp hv
    simpa only [MonoidHom.id_apply,g,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] using H
  let E : Cocycle O (GeneralLinear K k) :=
    { g := g
      one := by
        intro i x hi
        ext1 v
        exact LinearEquiv.symm_apply_apply _ _
      mul := by
        intro i j l x hi hj hl
        ext1 v
        change (a i ⟨x,hi⟩).symm (a j ⟨x,hj⟩ ((a j ⟨x,hj⟩).symm (a l ⟨x,hl⟩ v))) = _
        rw [LinearEquiv.apply_symm_apply]
        rfl
      continuous_g := fun i j => continuous_iff_continuousAt.mpr fun x => (hg i j x).1 }
  obtain ⟨P,t,B,A,hA⟩ := Geo0702.PrincipalGluing.smoothGluing (S := S) C.H E hg
  obtain ⟨R,F,m,_,J,hJ⟩ := (hC B).1
  choose b hb _ using fun i (z : U i) => J.linear z.val _ (A.proj_point i z 1)
  -- Use the frame indexed by x at x. The transition law gives the same
  -- identification in every other chart containing x.
  let e := fun x => (b x ⟨x,hm x⟩).symm.trans (a x ⟨x,hm x⟩)
  let f : R.Total → W.Total := fun z => ⟨z.1,(e z.1 z.2).val⟩
  have compat (i) (z : U i) (v : Std K k) :
      f (J.ev (A.point i z 1) v) = ⟨z.val,(a i z v).val⟩ := by
    let x := z.val
    let u : U x := ⟨x,hm x⟩
    let r := E.g x i ⟨x,hm x,z.property⟩
    have he : A.point i z 1 = B.action.act (A.point x u 1) r := by
      rw [point_act A,one_mul]
      simpa only [mul_one] using point_transition A E hA x i x (hm x) z.property 1
    rw [he,J.act,hb x u]
    change (⟨x,(a x u ((b x u).symm (b x u ((a x u).symm (a i z v))))).val⟩ : W.Total) = _
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
  refine ⟨R,F,e,?_⟩
  let M := F.B.totalManifold
  let V := fun i => Bundle.TotalSpace.proj (E := F.E) (F := Euclidean F.dim) ⁻¹' U i
  have hV (i) : IsOpen (V i) :=
    (ho i).preimage (continuous_iff_continuousAt.mpr fun z => (F.B.projection_smooth z).1)
  change IsSmooth M D.B.totalManifold (D.total.symm ∘ f ∘ F.total)
  apply smooth_of_restrictions V hV (fun z => ⟨z.1,hm z.1⟩)
  intro i
  let T := openManifold M _ (hV i)
  have hi : IsSmooth T M Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold M _ (hV i)).choose_spec.2.2
  let q := fun z : V i => (⟨z.val.1,z.property⟩ : U i)
  have hq : IsSmooth T S (fun z => (q z).val) := by
    exact smooth_comp (f := Subtype.val) (g := Bundle.TotalSpace.proj) hi F.B.projection_smooth
  let p := fun z => A.point i (q z) 1
  have hp : IsSmooth T B.totalManifold p := by
    have hs := Geo0702.Holonomy.Induced.smooth_chart_section B
      ⟨A.chart i,A.mem_charts i⟩ (U i) (ho i) (A.baseSet_eq i)
    have hh := smooth_comp (smooth_to_open (ho i) _ hq (fun z => (q z).property)) hs
    exact hh
  let w := fun z : V i => F.total z.val
  have hw : Plot F T w := by
    unfold Plot
    simp only [Function.comp_def,w,Homeomorph.symm_apply_apply]
    exact hi
  have hbase (z : V i) : B.proj (p z) = (w z).1 := by
    change B.proj (A.point i (q z) 1) = (F.total ⟨z.val.1,z.val.2⟩).1
    rw [A.proj_point,F.over]
  obtain ⟨v,hv,ev⟩ := inv (B := B) hJ T p hp w hw hbase
  have H := (ha i T q hq v).mp hv
  change Plot D T (fun z => f (w z))
  have eq : (fun z => f (w z)) = fun z => (⟨(q z).val,(a i (q z) (v z)).val⟩ : W.Total) := by
    funext z
    rw [← ev z]
    exact compat i (q z) (v z)
  rw [eq]
  exact H

end JointTopology.Bundles.FrameSubbundleGluing
