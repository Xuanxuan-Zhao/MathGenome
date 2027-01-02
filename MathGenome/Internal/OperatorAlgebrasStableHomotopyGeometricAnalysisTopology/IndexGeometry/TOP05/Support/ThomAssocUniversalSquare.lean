import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocUniversalSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorRanks

noncomputable section
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.Universal
open ThomTowerSpec BottSpaceSpec ThomFunctorSpec SquareFilling JointTopology.Bundles JointTopology.Homotopy
open P202.Cellular Set
open P202Specs.Topology P202.Topology.DiskBoundaryFilling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]

/-- Extend over all even cells, retaining each value on the preceding
skeleton. The compact-open evaluation occurs only after restriction
to a characteristic disk. -/
lemma mapping_fills (y : Y) (H : Fills Y)
    (even : ∀ n, Cell X n → ∃ m, n = 2*m) : Fills C(X,Y) := by
  intro k f
  let d := 2*k+2
  let A (n : ℕ) := {v : C(skeletonLT X n,C(ThomTowerSpec.Disk d,Y)) //
    ∀ x, ∀ t : Edge d, v x t.val = f t x.val}
  have next (n : ℕ) (v : A n) : ∃ w : A (n+1),
      ∀ x, w.val (oldSkeletonInclusion X n x) = v.val x := by
    have extend (c : Cell X n) :
        ∃ g : C(P202.Cellular.Disk n,C(ThomTowerSpec.Disk d,Y)),
          (∀ z, g (boundaryInclusion n z) = v.val (attachingMap n c z)) ∧
          ∀ x, ∀ t : Edge d, g x t.val = f t (characteristic X n c x) := by
      obtain ⟨u,hu⟩ := HCubeSphere.disk n
      let r : C(Edge n,Sphere n) :=
        ⟨fun x => ⟨(u x.val).val,(hu x.val).mpr x.property⟩,
          (u.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _⟩
      let a := v.val.comp ((attachingMap n c).comp r)
      let p := (characteristic X n c).comp (⟨u,u.continuous⟩ : C(_, _))
      let b : C(Edge d,C(ThomTowerSpec.Disk n,Y)) :=
        ⟨fun t => (f t).comp p,(ContinuousMap.continuous_precomp p).comp f.continuous⟩
      obtain ⟨m,hm⟩ := even n c
      obtain ⟨g,ga,gb⟩ := boxFill y H n d (m+k) (by unfold d; omega) a b
        (fun x t => v.property (attachingMap n c (r x)) t)
      refine ⟨g.comp ⟨u.symm,u.symm.continuous⟩,fun z => ?_,fun x t => ?_⟩
      · let x := boundaryInclusion n z
        have hx : rim (u.symm x) := (hu _).mp (by rw [u.apply_symm_apply]; exact z.property)
        have hr : r ⟨u.symm x,hx⟩ = z :=
          Subtype.ext (congrArg (fun p : P202.Cellular.Disk n => p.val) (u.apply_symm_apply x))
        exact (ga ⟨_,hx⟩).trans (congrArg (v.val.comp (attachingMap n c)) hr)
      · exact (gb t (u.symm x)).trans (congrArg (fun z => f t (characteristic X n c z))
          (u.apply_symm_apply x))
    choose g hg hh using extend
    obtain ⟨w,⟨hw,hw'⟩,_⟩ := P202.Topology.attachmentPushout n v.val g hg
    refine ⟨⟨w,fun x t => ?_⟩,hw⟩
    obtain ⟨p,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
    rcases p with x | ⟨c,z⟩
    · exact (DFunLike.congr_fun (hw x) t.val).trans (v.property x t)
    · exact (DFunLike.congr_fun (hw' c z) t.val).trans (hh c z t)
  have first : Nonempty (A 0) := by
    refine ⟨⟨.const _ (.const _ y),fun x => ?_⟩⟩
    obtain ⟨i,h⟩ := mem_iUnion.mp x.property
    obtain ⟨h,_⟩ := mem_iUnion.mp h
    exact (Nat.not_lt_zero i h).elim
  let v : ∀ n, A n := Nat.rec (motive := A) first.some (fun n a => (next n a).choose)
  have coherent {i j : ℕ} (h : i ≤ j) (x : skeletonLT X i) :
      (v j).val ⟨x.val,P202.Topology.skeletonLT_mono h x.property⟩ = (v i).val x := by
    induction h with
    | refl => rfl
    | @step j h ih => exact ((next j (v j)).choose_spec
        ⟨x.val,P202.Topology.skeletonLT_mono h x.property⟩).trans ih
  have cover (x : X) : ∃ i, x ∈ skeletonLT X i := by
    have h : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by rw [CWStructure.cover]; trivial
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ⟨n+1,mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Nat.lt_succ_self _,hn⟩⟩⟩
  choose i hi using cover
  let V := fun x => (v (i x)).val ⟨x,hi x⟩
  have spec (j : ℕ) (x : skeletonLT X j) : V x.val = (v j).val x := by
    exact (coherent (le_max_left (i x.val) j) ⟨x.val,hi _⟩).symm.trans
      (coherent (le_max_right (i x.val) j) x)
  have c : Continuous V := by
    rw [continuous_iff_isClosed]
    intro S hS
    apply (CWStructure.weak_topology _).mpr
    intro n a
    have h : Continuous (V ∘ characteristic X n a) :=
      ((v (n+1)).val.continuous.comp ((characteristic X n a).continuous.subtype_mk
        (fun z => (diskToSkeleton X CWStructure.boundary_lands n a z).property))).congr
        (fun z => (spec _ (diskToSkeleton X CWStructure.boundary_lands n a z)).symm)
    exact hS.preimage h
  let g : C(ThomTowerSpec.Disk d × X,Y) :=
    ⟨fun z => V z.2 z.1,(c.comp continuous_snd).eval continuous_fst⟩
  exact ⟨g.curry,fun t => ContinuousMap.ext fun x => (v (i x)).property ⟨x,hi x⟩ t⟩
end

variable (B : BU)

lemma even_cells :
    letI := B.tower.cw
    ∀ n, Cell B.Space n → ∃ m, n = 2*m := by
  let := B.tower.cw
  intro n c
  let t : OpenDisk n := ⟨0,by simp⟩
  let x := interiorMap B.Space n c t
  obtain ⟨r,a,ha⟩ := B.tower.cover x
  obtain ⟨M,hM⟩ := B.stages.2.1
  let := (M r).cw
  have h : a ∈ ⋃ m, ⋃ d : Cell (Grass.Plane ℂ r ⊤) m, openCell _ m d := by
    rw [CWStructure.cover]; trivial
  obtain ⟨m,d,hd⟩ := mem_iUnion₂.mp h
  obtain ⟨j,hj⟩ := hM r m d
  have hj' : x ∈ openCell B.Space m j := by rw [← hj]; exact ⟨a,hd,ha⟩
  have hc : x ∈ openCell B.Space n c := ⟨t,rfl⟩
  have he : (⟨n,c⟩ : Σ i, Cell B.Space i) = ⟨m,j⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x hc hj'
  refine ⟨∑ i, ((M r).label ⟨m,d⟩ i - i.val), (congrArg Sigma.fst he).trans ?_⟩
  simpa only [Grass.Schubert.dim,Complex.finrank_real_complex] using ((M r).dimension m d).symm

abbrev Triple := B.Space × B.Space × B.Space
abbrev Operations := C(B.Space,C(B.Space,C(B.Space,B.Space)))

theorem fills_operations (F : BottSystem B) : Fills (Operations B) := by
  let := B.tower.cw
  exact mapping_fills (.const _ (.const _ B.pt))
    (mapping_fills (.const _ B.pt) (mapping_fills B.pt (oddExtension B F) (even_cells B))
      (even_cells B)) (even_cells B)

def pack (f : C(Triple B,B.Space)) : Operations B :=
  ⟨fun x => (f.curry x).curry,ContinuousMap.continuous_of_continuous_uncurry _
    (ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp
      ((continuous_fst.fst).prodMk (continuous_fst.snd.prodMk continuous_snd))))⟩

def packPath (f : C(I × Triple B,B.Space)) : C(I,Operations B) :=
  ⟨fun t => pack B (f.curry t),ContinuousMap.continuous_of_continuous_uncurry _
    (ContinuousMap.continuous_of_continuous_uncurry _
      (ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp
        (continuous_fst.fst.fst.prodMk (continuous_fst.fst.snd.prodMk
          (continuous_fst.snd.prodMk continuous_snd))))))⟩

lemma eval_probe {K S Z : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace S] [TopologicalSpace Z] {g : S → C(B.Space,Z)} (hg : Continuous g)
    {a : K → B.Space} (ha : Continuous a) {b : S → K} (hb : Continuous b) :
    Continuous (fun s => g s (a (b s))) :=
  ((ContinuousMap.continuous_precomp (⟨a,ha⟩ : C(K,B.Space))).comp hg).eval hb

def unpack (v : C(I × I,Operations B)) : C(Triple B,C(I × I,B.Space)) := by
  let := BottAssociativity.buCube B
  refine ⟨fun p => ⟨fun t => v t p.1 p.2.1 p.2.2,
    ((v.continuous.eval_const _).eval_const _).eval_const _⟩,?_⟩
  apply continuous_from_compactlyGeneratedSpace
  intro K _ _ _ g hg
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact eval_probe B (eval_probe B (eval_probe B (v.continuous.comp continuous_snd)
    hg.fst continuous_fst) hg.snd.fst continuous_fst) hg.snd.snd continuous_fst

theorem square (F : BottSystem B) {a b : C(Triple B,B.Space)}
    (d e : ContinuousMap.Homotopy a b) :
    ∃ H : d.toContinuousMap.Homotopy e.toContinuousMap,
      (∀ t x, H (t,0,x) = a x) ∧ (∀ t x, H (t,1,x) = b x) := by
  obtain ⟨v,hb,ht,hl,hr⟩ := fourSides (fills_operations B F) (.const _ (pack B a))
    (packPath B d.toContinuousMap) (packPath B e.toContinuousMap) (pack B b)
    (congrArg (pack B) (show d.toContinuousMap.curry 0 = a from ContinuousMap.ext d.apply_zero)).symm
    (congrArg (pack B) (show e.toContinuousMap.curry 0 = a from ContinuousMap.ext e.apply_zero)).symm
    (congrArg (pack B) (show d.toContinuousMap.curry 1 = b from ContinuousMap.ext d.apply_one))
    (congrArg (pack B) (show e.toContinuousMap.curry 1 = b from ContinuousMap.ext e.apply_one))
  let atPoint := fun (p : Triple B) (w : Operations B) => w p.1 p.2.1 p.2.2
  exact ⟨⟨⟨fun z => unpack B v z.2.2 (z.1,z.2.1),
      ((unpack B v).continuous.comp continuous_snd.snd).eval
        (continuous_fst.prodMk continuous_snd.fst)⟩,
    fun z => congrArg (atPoint z.2) (hl z.1),fun z => congrArg (atPoint z.2) (hr z.1)⟩,
    fun t x => congrArg (atPoint x) (hb t),fun t x => congrArg (atPoint x) (ht t)⟩
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.Universal
