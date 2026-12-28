import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSphereConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures

noncomputable section
open Set P202.Cellular P202Specs.Topology Topology P202.Topology
universe u
namespace JointTopology.Homotopy.HSphereConn

theorem zero : Spec.zero.{u} := by
  have test (X : Type u) [TopologicalSpace X] : Spec.ConnectedBelow 0 X ↔ Nonempty X :=
    ⟨And.left, fun h => ⟨h, fun a => by omega, fun r a => by omega⟩⟩
  let h : OnePoint (Fin 0 → ℝ) ≃ₜ ↥(Sphere 1) := onePointEquivSphereOfFinrankEq (by simp)
  let e : Fin 2 ≃ OnePoint (Fin 0 → ℝ) := by
    change Fin 2 ≃ Option (Fin 0 → ℝ)
    exact Fintype.equivFinOfCardEq (by simp) |>.symm
  let f := e.trans h.toEquiv
  exact ⟨⟨(Continuous.homeoOfEquivCompactToT2 (f := f) continuous_of_discreteTopology).symm⟩,
    ⟨⟨f 0⟩, fun a => by omega, fun r a => by omega⟩, test⟩

private lemma noRim (z : Sphere 0) : False := by
  have h := z.property
  simp [Subsingleton.elim z.val 0] at h

variable {X : Type u} [TopologicalSpace X] {m : ℕ}

theorem connectedOfSkeleton [CWStructure X] (p : X) (hm : 0 < m)
    (hs : ∀ n : ℕ, n < m → skeleton X n = {p}) : Spec.ConnectedBelow m X := by
  have join (x : X) : Joined x p := by
    obtain ⟨g,hg,⟨H⟩⟩ := diskIntoSkeleton (X := X) 0 0 le_rfl
      (ContinuousMap.const _ x) (fun z => (noRim z).elim)
    let z : Disk 0 := ⟨0, by simp⟩
    have hz : g z = p := by
      rw [hs 0 hm] at hg
      exact hg (mem_range_self z)
    exact ⟨(H.toHomotopy.evalAt z).cast rfl hz.symm⟩
  refine ⟨⟨p⟩, fun _ => (pathConnectedSpace_iff X).mpr
    ⟨⟨p⟩, fun x y => (join x).trans (join y).symm⟩, ?_⟩
  intro r hr x
  obtain ⟨d⟩ := join x
  obtain ⟨E,_⟩ := higherBasepointTransport r X x p d
  have null (a : HigherPi (r+1) X p) : a = cubeClass (GenLoop.const : CubeMap (r+1) p) := by
    obtain ⟨a,rfl⟩ := cubeClass_surjective a
    obtain ⟨e,he⟩ := HCubeSphere.disk (r+1)
    let f := a.val.comp ⟨e.symm, e.symm.continuous⟩
    have hf (t) : f (e t) = a.val t := congrArg a.val (e.symm_apply_apply t)
    have hb (z : Sphere (r+1)) : f (boundaryInclusion _ z) ∈ skeleton X (↑(r+1 : ℕ)) := by
      rw [hs _ hr]
      apply GenLoop.boundary a
      apply (he _).mp
      change (e (e.symm (boundaryInclusion _ z))).val ∈ Sphere (r+1)
      rw [e.apply_symm_apply]
      exact z.property
    obtain ⟨g,hg,⟨H⟩⟩ := diskIntoSkeleton (r+1) (r+1) le_rfl f hb
    rw [hs _ hr] at hg
    apply (higherClassEquality (r+1) X p a GenLoop.const).mpr
    refine ⟨{ toFun := fun z => H (z.1, e z.2)
              continuous_toFun := H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
              map_zero_left := fun t => (H.apply_zero _).trans (hf t)
              map_one_left := fun t => (H.apply_one _).trans (show g (e t) = p from hg (mem_range_self _))
              prop' := ?_ }⟩
    intro t z hz
    have hz' : e z ∈ range (boundaryInclusion _) := ⟨⟨_,(he z).mpr hz⟩, rfl⟩
    exact (H.eq_fst t hz').trans (hf z)
  exact ⟨fun a b => E.injective ((null _).trans (null _).symm)⟩

private abbrev S (n : ℕ) := ↥(Sphere (n+1))

private structure Collapse (n : ℕ) where
  p : S n
  q : C(↥(Disk n), S n)
  quot : IsQuotientMap q
  rim : ∀ z, q z = p ↔ z.val ∈ Sphere n
  inj : ∀ x y, q x = q y → x = y ∨ q x = p

private theorem getCollapse (r : ℕ) : Nonempty (Collapse (r+1)) := by
  obtain ⟨e,_,q,hq,hb,hi,_⟩ := HCubeSphere.oriented r
  obtain ⟨d,hd⟩ := HCubeSphere.disk (r+1)
  refine ⟨⟨e OnePoint.infty, q.comp ⟨d.symm,d.symm.continuous⟩,
    hq.comp d.symm.isQuotientMap, ?_, fun x y h =>
      (hi (d.symm x) (d.symm y) h).imp_left (fun hh => d.symm.injective hh)⟩⟩
  intro z
  exact (hb (d.symm z)).trans (by simpa using (hd (d.symm z)).symm)

private lemma Collapse.off (a : Collapse m) (x : OpenDisk m) :
    a.q (interiorInclusion m x) ≠ a.p :=
  by
    intro h
    have hh : x.val ∈ Sphere m := (a.rim (interiorInclusion m x)).mp h
    exact (ne_of_lt (Metric.mem_ball.mp x.property)) (Metric.mem_sphere.mp hh)

private lemma Collapse.full (a : Collapse m) (y : S m) (hy : y ≠ a.p) :
    ∃ x, a.q (interiorInclusion m x) = y := by
  obtain ⟨z,rfl⟩ := a.quot.surjective y
  exact ⟨⟨z.val, Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp z.property)
    (fun h => hy ((a.rim z).mpr (Metric.mem_sphere.mpr h))))⟩,rfl⟩

private lemma Collapse.emb (a : Collapse m) : IsEmbedding (a.q ∘ interiorInclusion m) := by
  apply IsOpenEmbedding.isEmbedding
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (a.q.continuous.comp (continuous_subtype_val.subtype_mk _)) ?_ ?_
  · intro x y h
    exact Subtype.ext (congrArg (fun z : Disk m => z.val) ((a.inj _ _ h).resolve_right (a.off x)))
  intro U hU
  apply a.quot.isCoinducing.isOpen_preimage.mp
  have he : a.q ⁻¹' ((a.q ∘ interiorInclusion m) '' U) =
      Subtype.val ⁻¹' (Subtype.val '' U) := by
    ext z
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,congrArg (fun z : Disk m => z.val) ((a.inj _ _ h).resolve_right (a.off x))⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,congrArg a.q (Subtype.ext h)⟩
  rw [he]
  exact (Metric.isOpen_ball.isOpenMap_subtype_val U hU).preimage continuous_subtype_val

private inductive Label (r : ℕ) (ι : Type u) : ℕ → Type u
  | vertex : Label r ι 0
  | face (i : ι) : Label r ι (r+1)

variable {ι : Type u} {r : ℕ}

@[instance_reducible] private def cells (a : Collapse (r+1)) (b : X) (j : ι → C(S (r+1),X)) :
    CellStructure X where
  Cell := Label r ι
  characteristic
    | _, .vertex => ContinuousMap.const _ b
    | _, .face i => (j i).comp a.q

private lemma build [T2Space X] (a : Collapse (r+1)) (b : X) (j : ι → C(S (r+1),X))
    (hj : ∀ i, IsEmbedding (j i)) (hp : ∀ i, j i a.p = b)
    (sep : ∀ i k, i ≠ k → ∀ x y, j i x = j k y → x = a.p ∧ y = a.p)
    (cov : ∀ x, x = b ∨ ∃ i y, j i y = x)
    (weak : ∀ A : Set X, IsClosed A ↔ ∀ i, IsClosed (j i ⁻¹' A)) :
    Spec.Model (r+1) ι X b (fun i => j i '' {a.p}ᶜ) ∧ Spec.ConnectedBelow (r+1) X := by
  classical
  let _ := cells a b j
  let v : Cell X 0 := Label.vertex
  let c : ι → Cell X (r+1) := Label.face
  have hv : openCell X 0 v = {b} := by
    ext x
    exact ⟨fun ⟨_,h⟩ => h.symm, fun h => ⟨⟨0, by simp⟩, (mem_singleton_iff.mp h).symm⟩⟩
  have hc (i) : openCell X (r+1) (c i) = j i '' {a.p}ᶜ := by
    ext x
    constructor
    · rintro ⟨z,h⟩
      exact ⟨_,a.off z,h⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := a.full y hy
      exact ⟨z,rfl⟩
  have hi : ∀ n (l : Cell X n), IsEmbedding (interiorMap X n l) := by
    intro n l
    change Label r ι n at l
    cases l with
    | vertex =>
      exact (continuous_const (y := b) (X := ↥(OpenDisk 0)) |>.isClosedEmbedding
        (fun _ _ _ => Subsingleton.elim _ _)).isEmbedding
    | face i => exact (hj i).comp a.emb
  have dis (i) : Disjoint (openCell X 0 v) (openCell X (r+1) (c i)) := by
    rw [hv,hc,disjoint_singleton_left]
    rintro ⟨y,hy,h⟩
    exact hy ((hj i).injective (h.trans (hp i).symm))
  have hd : (univ : Set (Σ n, Cell X n)).PairwiseDisjoint
      (fun l => openCell X l.1 l.2) := by
    rintro ⟨n,l⟩ hl ⟨k,t⟩ ht h
    change Label r ι n at l
    change Label r ι k at t
    cases l <;> cases t
    · exact (h rfl).elim
    · exact dis _
    · exact (dis _).symm
    · rename_i i k
      change Disjoint (openCell X _ (c i)) (openCell X _ (c k))
      rw [hc,hc,disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,_,hy⟩
      exact hx (sep i k (by rintro rfl; exact h rfl) x y hy.symm).1
  have vb : b ∈ openCell X 0 v := by rw [hv]; exact rfl
  have branch (i y) : j i y = b ∨ j i y ∈ openCell X _ (c i) := by
    by_cases h : y = a.p
    · exact Or.inl ((congrArg (j i) h).trans (hp i))
    · rw [hc]
      exact Or.inr ⟨y,h,rfl⟩
  have cover : ⋃ n, ⋃ l : Cell X n, openCell X n l = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x = b
    · subst x
      exact mem_iUnion₂.mpr ⟨0,v,vb⟩
    obtain ⟨i,y,rfl⟩ := (cov x).resolve_left h
    exact mem_iUnion₂.mpr ⟨_,c i,(branch i y).resolve_left h⟩
  have rim (i z) : boundaryMap X _ (c i) z = b :=
    (congrArg (j i) ((a.rim (boundaryInclusion _ z)).mpr z.property)).trans (hp i)
  have hb : ∀ n (l : Cell X n), MapsTo (boundaryMap X n l) univ (skeletonLT X n) := by
    intro n l
    change Label r ι n at l
    cases l with
    | vertex => exact fun z _ => (noRim z).elim
    | face i =>
      intro z _
      change boundaryMap X _ (c i) z ∈ _
      rw [rim]
      exact mem_iUnion₂.mpr ⟨0,Nat.succ_pos _,mem_iUnion.mpr ⟨v,vb⟩⟩
  have hf : ∀ n (l : Cell X n), ∃ F : Finset (Σ k, Cell X k),
      closedCell X n l ⊆ ⋃ d ∈ F, openCell X d.1 d.2 := by
    intro n l
    refine ⟨{⟨0,v⟩,⟨n,l⟩}, ?_⟩
    rintro _ ⟨z,rfl⟩
    apply mem_iUnion₂.mpr
    change Label r ι n at l
    cases l with
    | vertex => exact ⟨⟨0,v⟩,by simp,vb⟩
    | face i =>
      rcases branch i (a.q z) with h|h
      · exact ⟨⟨0,v⟩,by simp,h.symm ▸ vb⟩
      · exact ⟨⟨_,c i⟩,by simp [c],h⟩
  have hw : ∀ A : Set X, IsClosed A ↔
      ∀ n (l : Cell X n), IsClosed (characteristic X n l ⁻¹' A) := by
    intro A
    exact ⟨fun h n l => h.preimage (characteristic X n l).continuous,
      fun h => (weak A).mpr fun i => a.quot.isClosed_preimage.mp (h _ (c i))⟩
  let cw := cwStructureOfWeak hi hd cover hb hf hw
  have hs (n : ℕ) (hn : n < r+1) : skeleton X n = {b} := by
    ext x
    constructor
    · intro h
      obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp h
      obtain ⟨l,hl⟩ := mem_iUnion.mp h
      change Label r ι k at l
      cases l with
      | vertex => exact hv ▸ (show x ∈ openCell X 0 v from hl)
      | face i => omega
    · intro h
      exact mem_iUnion₂.mpr ⟨0,by omega,mem_iUnion.mpr ⟨v,by rw [hv]; exact h⟩⟩
  have bij : Function.Bijective c := by
    constructor
    · intro i k h
      exact Label.face.inj h
    · intro l
      change Label r ι (r+1) at l
      cases l with
      | face i => exact ⟨i,rfl⟩
  refine ⟨⟨cw,v,Equiv.ofBijective c bij,?_,hv,?_,hc,rim,hs⟩,
    @connectedOfSkeleton X _ _ cw b (Nat.succ_pos _) hs⟩
  · intro l
    change Label r ι 0 at l
    cases l
    rfl
  · intro n h0 h1
    constructor
    intro l
    change Label r ι n at l
    cases l <;> contradiction

theorem sphere : Spec.sphere := by
  rintro (_|r) hm
  · omega
  obtain ⟨a⟩ := getCollapse r
  refine ⟨a.p, ?_⟩
  have h := build a a.p (fun _ : Unit => ContinuousMap.id _)
    (fun _ => IsEmbedding.id) (fun _ => rfl)
    (fun i k h => (h (Subsingleton.elim i k)).elim)
    (fun x => Or.inr ⟨(),x,rfl⟩)
    (fun A => ⟨fun h _ => h,fun h => h ()⟩)
  simpa using h

/-- Use the coordinate functions to separate points, but give the union of
the coordinate spheres the final topology for their inclusions. -/
theorem wedge : Spec.wedge.{u} := by
  classical
  rintro (_|r) hm ι
  · omega
  obtain ⟨a⟩ := getCollapse r
  let Y := S (r+1)
  let o : ι → Y := fun _ => a.p
  let axis (i : ι) (x : Y) : ι → Y := fun k => if k = i then x else a.p
  let W := {f : ι → Y // f = o ∨ ∃ i x, axis i x = f}
  let b : W := ⟨o,Or.inl rfl⟩
  let inc (i : ι) (x : Y) : W := ⟨axis i x,Or.inr ⟨i,x,rfl⟩⟩
  let _ : TopologicalSpace W := ⨆ i, TopologicalSpace.coinduced (inc i) inferInstance
  have ci (i) : Continuous (inc i) := continuous_iff_coinduced_le.mpr
    (le_iSup (fun k => TopologicalSpace.coinduced (inc k) inferInstance) i)
  have cv : Continuous (fun x : W => x.val) := by
    apply continuous_iSup_dom.mpr
    intro i
    apply continuous_coinduced_dom.mpr
    apply continuous_pi
    intro k
    change Continuous (fun x : Y => if k = i then x else a.p)
    by_cases h : k = i
    · simp only [h, ↓reduceIte]
      exact continuous_id
    · simp only [h, ↓reduceIte]
      exact continuous_const
  let _ : T2Space W := T2Space.of_injective_continuous Subtype.val_injective cv
  let j : ι → C(Y,W) := fun i => ⟨inc i,ci i⟩
  have hj (i) : IsEmbedding (j i) := by
    apply IsEmbedding.of_leftInverse (f := fun x : W => x.val i) _
      ((continuous_apply i).comp cv) (ci i)
    intro x
    change axis i x i = x
    simp [axis]
  have hp (i) : j i a.p = b := by
    apply Subtype.ext
    funext k
    change axis i a.p k = a.p
    simp [axis]
  have sep (i k) (h : i ≠ k) (x y) (he : j i x = j k y) : x = a.p ∧ y = a.p := by
    have eq (l) : axis i x l = axis k y l := congrArg (fun w : W => w.val l) he
    exact ⟨by simpa [axis,h] using eq i, by simpa [axis,h.symm] using (eq k).symm⟩
  have cov (x : W) : x = b ∨ ∃ i y, j i y = x := by
    rcases x.property with h | ⟨i,y,h⟩
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ⟨i,y,Subtype.ext h⟩
  have weak (A : Set W) : IsClosed A ↔ ∀ i, IsClosed (j i ⁻¹' A) :=
    isClosed_iSup_iff.trans (forall_congr' fun _ => isClosed_coinduced)
  exact ⟨a.p,W,inferInstance,b,j,hj,hp,sep,cov,weak,build a b j hj hp sep cov weak⟩

end JointTopology.Homotopy.HSphereConn
