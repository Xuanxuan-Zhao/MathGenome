import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BirthPathCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BirthCylinder

noncomputable section
namespace IndexGeometry.TOP08.BirthPathCylinder
open JointTopology HandleData MorseData SideMorse Set Filter Topology QuadraticData
open SideMorse.Trace SideMorse.Transport Trace.Physical Trace.Radial TestMarkedBirth.Exterior
universe u
set_option maxHeartbeats 1200000
variable {d i q : ℕ} {C : Region.{u} d} {H : Height C}
  {a b s δ : ℝ} {K : Core H a b i q s} {m : C.W.X → ℝ → C.W.X}

/-- Keep the actual forward map. The coordinate inverse is transport to
the lower cut paired with the original height. -/
private theorem realize (S : Step K δ m) (ab : a < b) (width : b-a < δ)
    (seam : ∀ (u : Rim i q) (v : Icc a b) (z : block i q s),
      z.val = recover (dirs u,2*(v.val-a)/(b-a)-1,s) →
      m (K.foot (rim u)) v.val = K.inner z)
    (collar : ∃ w : Radius, ∀ p : C.S.X × Radius, p.2.val < w.val → ∀ i j : unitInterval,
      m (C.side (p,i)) j.val = C.side (p,j)) :
    ∃ D : Cylinder K, ∀ z, D.move z = m z.1.val z.2.val := by
  let X := ↥K.base × Icc a b
  have close {x} (hx : x ∈ K.outside) {v} (hv : v ∈ Icc a b) : near δ (H.h x) v := by
    constructor <;> linarith [hx.1.1,hx.1.2,hv.1,hv.2]
  have go {x} (hx : x ∈ K.outside) {v} (hv : v ∈ Icc a b) :=
    S.move x hx v hv (close hx hv)
  have lo := left_mem_Icc.mpr ab.le
  have src (z : X) := (K.base_iff ab z.1.property.1).mp z.1.property
  let j : X → C.W.X := fun z => m z.1.val z.2.val
  have dst (z : X) : j z ∈ K.outside := (go (src z) z.2.property).1
  have time (z : X) : H.h (j z) = z.2.val := (go (src z) z.2.property).2.1
  have back (z : X) : m (j z) a = z.1.val := by
    have e : H.h z.1.val = a := z.1.property.1
    exact (congrArg (m (j z)) e.symm).trans (go (src z) z.2.property).2.2
  let E : X ≃ₜ ↥K.outside := {
    toFun := fun z => ⟨_,dst z⟩
    invFun := fun y => (⟨m y.val a,(K.base_iff ab (go y.property lo).2.1).mpr
      (go y.property lo).1⟩,⟨_,y.property.1⟩)
    left_inv := fun z => Prod.ext (Subtype.ext (back z)) (Subtype.ext (time z))
    right_inv := fun y => Subtype.ext (go y.property lo).2.2
    continuous_toFun := by
      have cj : Continuous j := continuous_iff_continuousAt.mpr fun z =>
        S.cont (fun w : X => w.1.val) (fun w => w.2.val) z
          (continuous_subtype_val.comp continuous_fst).continuousAt
          (continuous_subtype_val.comp continuous_snd).continuousAt src
          (fun w => w.2.property) (fun w => close (src w) w.2.property)
      exact cj.subtype_mk _
    continuous_invFun := by
      have cr : Continuous (fun y : ↥K.outside => m y.val a) :=
        continuous_iff_continuousAt.mpr fun y => S.cont Subtype.val (fun _ => a) y
          continuous_subtype_val.continuousAt continuousAt_const Subtype.property
          (fun _ => lo) (fun w => close w.property lo)
      exact (cr.subtype_mk _).prodMk
        (((RegularSlab.scalarContinuous H.morse.1).comp continuous_subtype_val).subtype_mk _)
  }
  have emb : IsEmbedding j := IsEmbedding.subtypeVal.comp E.isEmbedding
  refine ⟨⟨j,⟨emb,?_⟩,?_,time,?_,K.seam ab j emb.injective time dst seam,?_⟩,fun _ => rfl⟩
  · intro z n U g y _
    constructor
    · intro hg
      exact S.plot (fun w => (g w).1.val) (fun w => (g w).2.val) y hg.1 hg.2
        (fun w => src (g w)) (fun w => (g w).2.property)
        (fun w => close (src (g w)) (g w).2.property)
    intro hg
    have first := S.plot (j ∘ g) (fun _ => a) y hg
      ⟨univ,isOpen_univ,mem_univ _,fun _ => a,contDiffOn_const,EventuallyEq.rfl⟩
      (fun w => dst (g w)) (fun _ => lo) (fun w => close (dst (g w)) lo)
    have second := RegularSlab.scalarPlot H.morse.1 hg
    simp only [Function.comp_def,back,time] at first second
    exact ⟨first,second⟩
  · intro z hz
    change m z.1.val z.2.val = _
    exact (congrArg (m z.1.val) (hz.trans (show H.h z.1.val = a from z.1.property.1).symm)).trans (S.stay _)
  · refine subset_antisymm (union_subset (K.inSlab ab)
      (range_subset_iff.mpr fun z => (dst z).1)) ?_
    intro y hy
    by_cases h : y ∈ range K.inner
    · exact Or.inl h
    let w : ↥K.outside := ⟨y,hy,fun e => h (image_subset_range _ _ e)⟩
    exact Or.inr ⟨E.symm w,congrArg Subtype.val (E.apply_symm_apply w)⟩
  · obtain ⟨w,hw⟩ := collar
    refine ⟨w,fun p hp z v e t et => ?_⟩
    change m z.1.val z.2.val = _
    rw [e,et,hw p hp]

/-- A family of rim lines in absolute height coordinates suffices both
to prevent entry and to identify the seam after subdivision. -/
private theorem extendLines (D : Travel H) (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1)
    (hd : 0 < δ) (windows : ∀ x ∈ K.outside, Window C H.h D.m δ x)
    {U : Set C.W.X} (op : IsOpen U)
    (cut : U ∩ slab H.h a b = K.inner '' {z | r z.val < s})
    (L : Rim i q → ℝ → C.W.X)
    (time : ∀ u, ∀ v ∈ Icc a b, H.h (L u v) = v)
    (along : ∀ u, ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, D.m (L u v) w = L u w)
    (pos : ∀ u v (z : block i q s), z.val = recover (dirs u,2*(v-a)/(b-a)-1,s) →
      K.inner z = L u v) :
    ∃ (n : ℕ) (E : Cylinder K), ∀ z, E.move z = repeatMove H.h D.m n z.1.val z.2.val := by
  have edge (u : Rim i q) {v} (hv : v ∈ Icc a b) :
      ∃ z : block i q s, r z.val = s ∧ K.inner z = L u v := by
    let h := 2*(v-a)/(b-a)-1
    have c := Quadratic.coords_recover u h s K.pos
    have rad : r (recover (dirs u,h,s)) = s := congrArg (fun p => p.2.2) c
    have tim : f (recover (dirs u,h,s)) = h := congrArg (fun p => p.2.1) c
    refine ⟨⟨recover (dirs u,h,s),?_,rad.le⟩,rad,pos u v _ rfl⟩
    rw [tim]
    exact Core.Motion.normTime ab hv
  have localStep : Step K δ D.m := by
    apply shortStep D K ha hb hd windows op cut
    intro z hz v hv
    obtain ⟨u,hu⟩ := (K.radial_eq z).mp hz
    have coord : 2*(H.h (K.inner z)-a)/(b-a)-1 = f z.val := by
      rw [K.time]
      field_simp [(sub_pos.mpr ab).ne']
      ring
    obtain ⟨w,hw,ew⟩ := edge u hv
    refine ⟨w,hw,?_⟩
    rw [pos u (H.h (K.inner z)) z (by rwa [coord]),ew]
    exact along u _ (K.inSlab ab (mem_range_self z)) v hv
  obtain ⟨n,big,S⟩ := localStep.extend hd
  refine ⟨n,realize S ab big ?_ (sideMoves D n)⟩
  intro u v z hz
  have start : K.foot (rim u) = L u a := by
    apply pos u a (Quadratic.low K.pos (rim u))
    change bottom s (rim u) = _
    simp only [sub_self,mul_zero,zero_div,zero_sub]
    exact Quadratic.rim_bottom K.pos u
  rw [start,pos u v.val z hz]
  exact follow n _ (time u) (along u) a (left_mem_Icc.mpr ab.le) v.val v.property

private def travelOf {p : C.W.X} {M : HandleBlock.LocalModel C.W.smooth H.h p i q}
    {t : ℝ} {F : Set (ℝ → C.W.X)} (h : BirthPathFlow.prescribed H p M t s F m) :
    Travel H where
  m := m
  stay := h.1
  side := h.2.2.1
  loc := by
    intro x hx
    obtain ⟨ε,hε⟩ := h.2.1 x hx
    exact ⟨ε,hε.mono fun y w => ⟨w.time,w.comp,w.cont,w.plot⟩⟩

theorem tracked : trackedType.{u} := by
  intro d i q C H p dim idx M t s A B ht hs
  dsimp only
  intro ha lo ab hi hb only fit F apart heights m h
  let D := travelOf h
  let a := H.h p - t^2
  let b := H.h p + t^2
  let R := s*t^4
  have hR : 0 < R := mul_pos hs (pow_pos ht _)
  have scale : R/t^4 = s := mul_div_cancel_right₀ s (pow_ne_zero _ ht.ne')
  obtain ⟨K,e⟩ := scaledCore M dim idx hs ht fit
  have fit' : ∀ z ∈ block i q (R/t^4), t • z ∈ M.e.target := by rwa [scale]
  have cut : tube M R ∩ slab H.h a b = K.inner '' {z | r z.val < s} := by
    have aux : ∀ J : Core H a b i q (R/t^4), J.inner = scaled M t →
        tube M R ∩ slab H.h a b = J.inner '' {z | r z.val < R/t^4} :=
      fun J ej => interiorEq M ht fit' J ej
    rw [scale] at aux
    exact aux K e
  obtain ⟨w,side⟩ := D.side
  obtain ⟨δ,wd⟩ := uniformOutside M side D.loc hR ha hb only
  have sub : slab H.h a b ⊆ slab H.h A B := preimage_mono (Icc_subset_Icc lo.le hi.le)
  have win : ∀ x ∈ K.outside, Window C H.h D.m δ.val x := by
    intro x hx
    apply wd x (sub hx.1)
    intro he
    exact hx.2 (cut ▸ (show x ∈ tube M R ∩ slab H.h a b from ⟨he,hx.1⟩))
  have pos (u : Rim i q) (v : ℝ) (z : block i q s)
      (hz : z.val = recover (dirs u,2*(v-a)/(b-a)-1,s)) : K.inner z = ray M R u v := by
    have c := scaledRecover ht hR u (2*(v-a)/(b-a)-1)
    have eq : t^2*(2*(v-a)/(b-a)-1) = v-H.h p := by
      unfold a b
      field_simp [(sub_pos.mpr ab).ne']
      ring
    rw [scale,eq] at c
    rw [e,scaled,hz,c,ray]
  obtain ⟨n,E,move⟩ := extendLines D (ha.trans lo).le ab (hi.trans hb).le δ.property.1
    win (openTube M R) cut (ray M R)
    (fun u v hv => onRay M u hR (rayFit M ht hR fit' u v hv)) h.2.2.2.2 pos
  let P := K.toPiece E ⟨(ha.trans lo).le,ab,(hi.trans hb).le⟩
    (fun x hx y hy cx cy => (only x (sub hx) cx).trans (only y (sub hy) cy).symm)
  refine ⟨P,rfl,fun z => congrFun e z,fun w => congrFun e (Quadratic.low K.pos w),
    fun w => congrFun e (Quadratic.high K.pos w),?_⟩
  intro f hf
  have low : a ∈ Icc a b := left_mem_Icc.mpr ab.le
  have base : f a ∈ K.base := by
    refine ⟨heights f hf a low,?_⟩
    rintro ⟨w,_,hw⟩
    let z := Quadratic.low K.pos w
    exact Set.disjoint_left.mp apart ⟨f,hf,a,low,rfl⟩
      ⟨z.val,z.property,(congrFun e z).symm.trans hw⟩
  refine ⟨⟨_,base⟩,fun v => ?_⟩
  exact (move (⟨_,base⟩,v)).trans
    (follow n f (heights f hf) (h.2.2.2.1 f hf) a low v.val v.property)

end IndexGeometry.TOP08.BirthPathCylinder
