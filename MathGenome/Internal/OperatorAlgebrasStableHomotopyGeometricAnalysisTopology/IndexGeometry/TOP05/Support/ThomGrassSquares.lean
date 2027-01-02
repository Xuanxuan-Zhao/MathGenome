import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomGrassSquares
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomOddExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LevelModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures

noncomputable section
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomTowerSpec JointTopology.Bundles JointTopology.Homotopy
open scoped unitInterval
namespace SquareFilling
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {Y : Type} [TopologicalSpace Y]

abbrev Edge (d : ℕ) := {x : Disk d // rim x}

/-- Extension from the entire boundary of each positive even-dimensional cube. -/
def Fills (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ n : ℕ, ∀ f : C(Edge (2*n+2),Y), ∃ g : C(Disk (2*n+2),Y), ∀ x : Edge (2*n+2), g x.val = f x

/-- Glue the two parts of the boundary of a product of cubes before filling. -/
lemma boxFill (y : Y) (H : Fills Y) (n d k : ℕ) (e : n+d = 2*k+2)
    (a : C(Edge n,C(Disk d,Y))) (b : C(Edge d,C(Disk n,Y)))
    (agree : ∀ x : Edge n, ∀ t : Edge d, a x t.val = b t x.val) :
    ∃ g : C(Disk n,C(Disk d,Y)), (∀ x : Edge n, g x.val = a x) ∧
      ∀ t : Edge d, ∀ x, g x t.val = b t x := by
  classical
  let w (p : Disk n × Disk d) :=
    if h : rim p.1 then a ⟨p.1,h⟩ p.2 else if h : rim p.2 then b ⟨p.2,h⟩ p.1 else y
  have wa (x : Edge n) (t : Disk d) : w (x.val,t) = a x t := by
    simp [w,x.property]
  have wb (t : Edge d) (x : Disk n) : w (x,t.val) = b t x := by
    by_cases h : rim x
    · exact (wa ⟨x,h⟩ _).trans (agree _ t)
    · simp [w,h,t.property]
  have ca : ContinuousOn w {p | rim p.1} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((a.continuous.comp (continuous_subtype_val.fst.subtype_mk
      (fun p => p.property))).eval continuous_subtype_val.snd).congr
        fun p => (wa ⟨_,p.property⟩ _).symm
  have cb : ContinuousOn w {p | rim p.2} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((b.continuous.comp (continuous_subtype_val.snd.subtype_mk
      (fun p => p.property))).eval continuous_subtype_val.fst).congr
        fun p => (wb ⟨_,p.property⟩ _).symm
  have cw := ca.union_of_isClosed cb ((LevelModel.closedBoundary n).preimage continuous_fst)
    ((LevelModel.closedBoundary d).preimage continuous_snd)
  let u := LevelModel.cut n d
  let f : C(Edge (n+d),Y) := ⟨fun p => w (u p.val),
    cw.comp_continuous (u.continuous.comp continuous_subtype_val)
      (fun p => (LevelModel.cutEdge n d _).mpr p.property)⟩
  have hh : ∀ f : C(Edge (n+d),Y), ∃ g : C(Disk (n+d),Y), ∀ x : Edge (n+d), g x.val = f x := by
    rw [e]; exact H k
  obtain ⟨v,hv⟩ := hh f
  let g : C(Disk n × Disk d,Y) := v.comp ⟨u.symm,u.symm.continuous⟩
  have hg (p : Disk n × Disk d) (hp : rim p.1 ∨ rim p.2) : g p = w p := by
    have hu : rim (u.symm p) := (LevelModel.cutEdge n d _).mp (by
      change rim (u (u.symm p)).1 ∨ rim (u (u.symm p)).2
      rwa [u.apply_symm_apply])
    exact (hv ⟨_,hu⟩).trans (congrArg w (u.apply_symm_apply p))
  exact ⟨g.curry,fun x => ContinuousMap.ext fun t =>
    (hg (x.val,t) (.inl x.property)).trans (wa x t),
    fun t x => (hg (x,t.val) (.inr t.property)).trans (wb t x)⟩

open P202.Cellular hiding Disk
variable {X : Type} [TopologicalSpace X] [CWStructure X] [CompactSpace X]

/-- The old skeleton prescribes values on the attaching sphere, while the
original family prescribes values on the parameter boundary. -/
lemma cellFill (y : Y) (H : Fills Y) (k n : ℕ) (hn : ∃ l, n = 2*l)
    (c : Cell X n) (f : C(Edge (2*k+2),C(X,Y)))
    (v : C(skeletonLT X n,C(Disk (2*k+2),Y)))
    (hv : ∀ x, ∀ t : Edge (2*k+2), v x t.val = f t x.val) :
    ∃ g : C(P202.Cellular.Disk n,C(Disk (2*k+2),Y)),
      (∀ z, g (boundaryInclusion n z) = v (attachingMap n c z)) ∧
      ∀ x, ∀ t : Edge (2*k+2), g x t.val = f t (characteristic X n c x) := by
  obtain ⟨u,hu⟩ := HCubeSphere.disk n
  let r : C(Edge n,Sphere n) :=
    ⟨fun x => ⟨(u x.val).val,(hu x.val).mpr x.property⟩,
      (u.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _⟩
  let a := v.comp ((attachingMap n c).comp r)
  let b : C(Edge (2*k+2) × Disk n,Y) :=
    ⟨fun p => f p.1 (characteristic X n c (u p.2)),
      (f.continuous.comp continuous_fst).eval
        ((characteristic X n c).continuous.comp (u.continuous.comp continuous_snd))⟩
  obtain ⟨l,hl⟩ := hn
  obtain ⟨g,ga,gb⟩ := boxFill y H n (2*k+2) (l+k) (by omega) a b.curry
    (fun x t => hv (attachingMap n c (r x)) t)
  refine ⟨g.comp ⟨u.symm,u.symm.continuous⟩,fun z => ?_,fun x t => ?_⟩
  · let x := boundaryInclusion n z
    have hx : rim (u.symm x) := (hu _).mp (by rw [u.apply_symm_apply]; exact z.property)
    have hr : r ⟨u.symm x,hx⟩ = z := Subtype.ext (congrArg (fun p : P202.Cellular.Disk n => p.val) (u.apply_symm_apply x))
    exact (ga ⟨_,hx⟩).trans (congrArg (v.comp (attachingMap n c)) hr)
  · exact (gb t (u.symm x)).trans (congrArg (fun z => f t (characteristic X n c z))
      (u.apply_symm_apply x))

lemma onSkeleton (y : Y) (H : Fills Y) (he : ∀ n, Cell X n → ∃ l, n = 2*l)
    (k : ℕ) (f : C(Edge (2*k+2),C(X,Y))) (n : ℕ) :
    ∃ v : C(skeletonLT X n,C(Disk (2*k+2),Y)),
      ∀ x, ∀ t : Edge (2*k+2), v x t.val = f t x.val := by
  induction n with
  | zero =>
    refine ⟨.const _ (.const _ y),fun x => ?_⟩
    obtain ⟨m,hm⟩ := mem_iUnion.mp x.property
    obtain ⟨h,_⟩ := mem_iUnion.mp hm
    exact (Nat.not_lt_zero m h).elim
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    choose g hg hh using fun c => cellFill y H k n (he n c) c f v hv
    obtain ⟨w,⟨hw,hw'⟩,_⟩ := P202.Topology.attachmentPushout n v g hg
    refine ⟨w,fun x t => ?_⟩
    obtain ⟨p,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
    rcases p with x | ⟨c,z⟩
    · exact (DFunLike.congr_fun (hw x) t.val).trans (hv x t)
    · exact (DFunLike.congr_fun (hw' c z) t.val).trans (hh c z t)

/-- A dimension bound lets the induction stop at a skeleton containing every point. -/
lemma maps (y : Y) (H : Fills Y) (he : ∀ n, Cell X n → ∃ l, n = 2*l)
    (N : ℕ) (hb : ∀ n, Cell X n → n < N) : Fills C(X,Y) := by
  intro k f
  have h (x : X) : x ∈ skeletonLT X N := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp ((CWStructure.cover (X := X)).symm ▸ mem_univ x :
      x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c)
    obtain ⟨c,hc⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hb n c,mem_iUnion.mpr ⟨c,hc⟩⟩⟩
  obtain ⟨v,hv⟩ := onSkeleton y H he k f N
  let g : C(Disk (2*k+2) × X,Y) :=
    ⟨fun p => v ⟨p.2,h p.2⟩ p.1,
      (v.continuous.comp (continuous_snd.subtype_mk _)).eval continuous_fst⟩
  exact ⟨g.curry, fun t => ContinuousMap.ext fun x => hv ⟨x,h x⟩ t⟩

lemma grass (y : Y) (H : Fills Y) (m N : ℕ) :
    Fills C(Grass.Plane ℂ m ↑N,Y) := by
  obtain ⟨M,_⟩ := Grass.Schubert.ordinary ℂ
  let := (M m).cw
  obtain ⟨A,_,hA,_,cw,e,_⟩ := (M m).stages N
  let := cw
  let := Grass.Schubert.compact_planes ℂ m N
  let label (n : ℕ) (c : Cell (Grass.Plane ℂ m ↑N) n) :=
    (M m).label ⟨n,(e n c).val⟩
  have dim (n : ℕ) (c : Cell (Grass.Plane ℂ m ↑N) n) :
      n = 2 * ∑ j, (label n c j - j.val) := by
    simpa only [Grass.Schubert.dim,Complex.finrank_real_complex] using
      ((M m).dimension n (e n c).val).symm
  refine maps y H (fun n c => ⟨_,dim n c⟩) (2*(m*N)+1) ?_
  intro n c
  have h : Grass.Schubert.bounded (label n c) N := (hA n _).mp (e n c).property
  have hs : ∑ j, (label n c j - j.val) ≤ m*N := by
    calc
      _ ≤ ∑ _j : Fin m, N := Finset.sum_le_sum fun j _ =>
        (Nat.sub_le _ _).trans (h j).le
      _ = _ := by simp
  exact Nat.lt_succ_of_le ((dim n c).le.trans (Nat.mul_le_mul_left _ hs))

lemma grassT2 (m N : ℕ) : T2Space (Grass.Plane ℂ m ↑N) := by
  obtain ⟨M,_⟩ := Grass.Schubert.ordinary ℂ
  let := (M m).cw
  obtain ⟨_,_,_,_,cw,_⟩ := (M m).stages N
  exact cw.hausdorff

/-- Iterate the mapping space result to handle both Grassmannian factors. -/
lemma grassPair (y : Y) (H : Fills Y) (m N : ℕ) :
    let G := Grass.Plane ℂ m ↑N
    Fills C(G × G,Y) := by
  intro G k f
  let : CompactSpace G := Grass.Schubert.compact_planes ℂ m N
  let : T2Space G := grassT2 m N
  let e : C(G × G,Y) ≃ₜ C(G,C(G,Y)) := Homeomorph.curry
  obtain ⟨g,hg⟩ := grass (.const G y) (grass y H m N) m N k
    (ContinuousMap.comp ⟨e,e.continuous⟩ f)
  exact ⟨ContinuousMap.comp ⟨e.symm,e.symm.continuous⟩ g,
    fun t => (congrArg e.symm (hg t)).trans (e.symm_apply_apply (f t))⟩

lemma fourSides (H : Fills Y) (d l r : C(I,Y)) (s : Y)
    (dl : d 0 = l 0) (dr : d 1 = r 0) (ls : l 1 = s) (rs : r 1 = s) :
    ∃ v : C(I × I,Y), (∀ t, v (t,0) = d t) ∧ (∀ t, v (t,1) = s) ∧
      (∀ u, v (0,u) = l u) ∧ (∀ u, v (1,u) = r u) := by
  classical
  let w (p : Disk 2) := if p 1 = 0 then d (p 0) else if p 1 = 1 then s
    else if p 0 = 0 then l (p 1) else r (p 1)
  have bot (p : Disk 2) (h : p 1 = 0) : w p = d (p 0) := by simp [w,h]
  have top (p : Disk 2) (h : p 1 = 1) : w p = s := by simp [w,h]
  have left (p : Disk 2) (h : p 0 = 0) : w p = l (p 1) := by
    unfold w
    split_ifs <;> simp_all
  have right (p : Disk 2) (h : p 0 = 1) : w p = r (p 1) := by
    unfold w
    split_ifs <;> simp_all
  have closed (i : Fin 2) (t : I) : IsClosed {p : Disk 2 | p i = t} :=
    isClosed_eq (continuous_apply i) continuous_const
  have c0 : ContinuousOn w {p | p 0 = 0 ∨ p 0 = 1} :=
    ((l.continuous.comp (continuous_apply 1)).continuousOn.congr left).union_of_isClosed
      ((r.continuous.comp (continuous_apply 1)).continuousOn.congr right) (closed 0 0) (closed 0 1)
  have c1 : ContinuousOn w {p | p 1 = 0 ∨ p 1 = 1} :=
    ((d.continuous.comp (continuous_apply 0)).continuousOn.congr bot).union_of_isClosed
      (continuous_const.continuousOn.congr top) (closed 1 0) (closed 1 1)
  have cw : ContinuousOn w {p | rim p} := by
    apply (c0.union_of_isClosed c1 ((closed 0 0).union (closed 0 1))
      ((closed 1 0).union (closed 1 1))).mono
    rintro p ⟨i,h⟩
    fin_cases i
    · exact .inl h
    · exact .inr h
  obtain ⟨g,hg⟩ := H 0 ⟨fun p => w p.val,cw.domRestrict⟩
  let e : Disk 2 ≃ₜ I × I := Homeomorph.finTwoArrow
  let v := g.comp (show C(I × I,Disk 2) from ⟨e.symm,e.symm.continuous⟩)
  have hv (p : I × I) (h : rim (e.symm p)) : v p = w (e.symm p) := hg ⟨_,h⟩
  exact ⟨v,fun t => (hv (t,0) ⟨1,.inl rfl⟩).trans (bot _ rfl),
    fun t => (hv (t,1) ⟨1,.inr rfl⟩).trans (top _ rfl),
    fun u => (hv (0,u) ⟨0,.inl rfl⟩).trans (left _ rfl),
    fun u => (hv (1,u) ⟨0,.inr rfl⟩).trans (right _ rfl)⟩
end SquareFilling

open SquareFilling

theorem grassSquares : grassSquaresSpec := by
  intro B F m N G X z1 z0 s d h1 h0
  let : CompactSpace G := Grass.Schubert.compact_planes ℂ m N
  let : T2Space G := grassT2 m N
  have H : Fills B.Space := oddExtension B F
  obtain ⟨v,hb,ht,hl,hr⟩ := fourSides (grassPair B.pt H m N)
    d.toContinuousMap.curry h1.toContinuousMap.curry h0.toContinuousMap.curry s
    (ContinuousMap.ext fun x => (d.apply_zero x).trans (h1.apply_zero x).symm)
    (ContinuousMap.ext fun x => (d.apply_one x).trans (h0.apply_zero x).symm)
    (ContinuousMap.ext h1.apply_one) (ContinuousMap.ext h0.apply_one)
  let q : C((I × X) × I,B.Space) := ⟨fun p => v (p.1.1,p.2) p.1.2,
    (v.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).eval continuous_fst.snd⟩
  exact ⟨q.curry,fun t x => DFunLike.congr_fun (hb t) x,fun t x => DFunLike.congr_fun (ht t) x,
    fun u x => DFunLike.congr_fun (hl u) x,fun u x => DFunLike.congr_fun (hr u) x⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior
