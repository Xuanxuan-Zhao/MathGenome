import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HDiffDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology P202.Topology P202.Topology.DiskCollar
namespace JointTopology.Homotopy.C3_9
open HCG HCGMaps HPrism.Spec HTransport.Spec HDiffDisk.Spec C1_5.Spec Spec
open private sectionMap pasteFaces serre from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport
open private joinCube joined from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk

theorem lifting : Spec.lifting.{u,v} := ⟨HTransport.disk, HTransport.extension⟩

variable {m n : ℕ} {X : Type u} [TopologicalSpace X]

private lemma independent [SimplyConnectedSpace X] {x y : X} (d d' : Path x y) :
    CubeCollar.equiv (n := n) d = CubeCollar.equiv d' := by
  obtain ⟨h⟩ := SimplyConnectedSpace.paths_homotopic d d'
  ext b
  obtain ⟨a,rfl⟩ := cubeClass_surjective b
  exact C1_3.absPath h a

/-- Normalize a pair of families as a single disk into the path space. -/
private lemma motion (e : Frame (n+1)) (A B : C(ClosedDisk (n+1) × I,X))
    (s : ∀ z ∈ DiskBoundary _, ∀ t, A (z,t) = B (z,t))
    {a b a' b' : C(ClosedDisk (n+1),X)} (h : Same a b) (h' : Same a' b')
    (a0 : ∀ z, A (z,0) = a z) (b0 : ∀ z, B (z,0) = b z)
    (a1 : ∀ z, A (z,1) = a' z) (b1 : ∀ z, B (z,1) = b' z) :
    ∃ d : Path (b (center _)) (b' (center _)),
      CubeCollar.equiv d (cubeClass (glued e a b h)) = cubeClass (glued e a' b' h') := by
  let N := normalize A.curry B.curry (fun z hz => ContinuousMap.ext (s z hz))
  let d : Path (b (center _)) (b' (center _)) :=
    ⟨B.curry (center _),b0 _,b1 _⟩
  refine ⟨d, CubeCollar.class_eq_of_moving (a := glued e a b h) (b := glued e a' b' h')
    (d := d) ?_⟩
  refine { toFun := fun q => N (e.d q.2) q.1
           continuous_toFun := by fun_prop
           map_zero_left := ?_
           map_one_left := ?_
           boundary := ?_ }
  · intro z
    change (if _ then _ else _ : C(I,X)) 0 = (if ‖(e.d z).val‖ ≤ 1/2 then _ else _)
    dsimp only
    split
    · exact a0 _
    · exact b0 _
  · intro z
    change (if _ then _ else _ : C(I,X)) 1 = (if ‖(e.d z).val‖ ≤ 1/2 then _ else _)
    dsimp only
    split
    · exact a1 _
    · exact b1 _
  · intro t z hz
    exact congrArg (fun k : C(I,X) => k t)
      (normalize_boundary A.curry B.curry (fun z hz => ContinuousMap.ext (s z hz))
        ((e.bd z).mp hz))

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  [HCG.Spec.Generated E] [HCG.Spec.Generated B] {p : C(E,B)} {a : C(Cube m,B)} {c : Cube m}
  {f : C(Total p a,Fiber p (a c))}

private def projectFamily {D : Type} [TopologicalSpace D] [CompactlyGeneratedSpace D]
    (f : C(Total p a,Fiber p (a c))) (l : C(D,E)) (x : C(D,Cube m))
    (h : ∀ z, p (l z) = a (x z)) : C(D,Fiber p (a c)) :=
  letI := raiseProbes.{0,u} D
  f.comp (sectionMap (p := p) (a := a) l x h)

private def Tmap (e : Frame m) (f : C(Total p a,Fiber p (a c))) (l : Filling p a) :=
  projectFamily f (l.val.comp ⟨e.d.symm,e.d.symm.continuous⟩)
    ⟨e.d.symm,e.d.symm.continuous⟩ (fun z => l.property (e.d.symm z))

omit [HCG.Spec.Generated E] [HCG.Spec.Generated B] in
private lemma pairEq {x : Cube m} {u w : E} {h : p u = a x} {j : p w = a x}
    (eq : u = w) : pair u x h = pair w x j :=
  forgetK.injective (Subtype.ext (Prod.ext eq rfl))

omit [HCG.Spec.Generated E] [HCG.Spec.Generated B] in
private lemma sameT (e : Frame m) (f : C(Total p a,Fiber p (a c))) {l r : Filling p a}
    (h : agree l r) : Same (Tmap e f l) (Tmap e f r) :=
  fun z hz => congrArg f (pairEq (h (e.d.symm z) ((e.bd _).mpr (by simpa using hz))))

private lemma correct (hp : IsHurewiczFibration.{u,v,u} p)
    (l : Filling p a) (W : C(↥(bd m) × I,E))
    (start : ∀ x, W (x,0) = l.val x.val)
    (over : ∀ x t, p (W (x,t)) = a x.val) :
    ∃ L : C(Prism m,E), (∀ x, L (x,0) = l.val x) ∧
      (∀ z, p (L z) = a z.1) ∧ ∀ x : bd m, ∀ t, L (x.val,t) = W (x,t) := by
  obtain ⟨G,G0,Gs⟩ := pasteFaces l.val W start
  have proj (z : faces m) : p (G z) = a z.val.1 := by
    rcases z.property with h|h
    · rw [G0 z h]
      exact l.property _
    · rw [Gs z h]
      exact over _ _
  obtain ⟨L,e,q⟩ := HPrism.relativeDiskLift p (serre hp) m
    ⟨fun z => a z.1,a.continuous.comp continuous_fst⟩ G proj
  exact ⟨L,fun x => (e ⟨(x,0),.inl rfl⟩).trans (G0 _ rfl),q,
    fun x t => (e ⟨(x.val,t),.inr x.property⟩).trans (Gs _ x.property)⟩

omit [HCG.Spec.Generated E] [HCG.Spec.Generated B] in
private lemma chart (e : Frame m) (f : C(Total p a,Fiber p (a c))) (l : Filling p a)
    (x : Cube m) : Tmap e f l (e.d x) = f (pair (l.val x) x (l.property x)) := by
  change f (pair (l.val (e.d.symm (e.d x))) _ (l.property _)) = _
  rw [e.d.symm_apply_apply]

private lemma reflectRel (hp : IsHurewiczFibration.{u,v,u} p) (hf : Trivializes p a c f)
    (e : Frame m) (l r : Filling p a) (h : agree l r)
    (R : (Tmap e f l).HomotopicRel (Tmap e f r) (DiskBoundary _)) :
    vertical l r := by
  obtain ⟨g,hg,⟨H,h0,h1,hH⟩,_⟩ := hf
  obtain ⟨R⟩ := R
  let j := joinCube m
  let x (z : Cube (m+1)) := (j.symm z).1
  let t (z : Cube (m+1)) := (j.symm z).2
  have cx : Continuous x := j.symm.continuous.fst
  have ct : Continuous t := j.symm.continuous.snd
  let b : C(Cube (m+1),B) := ⟨fun z => a (x z),by fun_prop⟩
  let k : C(Cube (m+1),Fiber p (a c)) := ⟨fun z => R (t z,e.d (x z)),by fun_prop⟩
  let u : Filling p b := ⟨⟨fun z => g (k z,x z),by fun_prop⟩,fun z => hg _ _⟩
  have edge (z : bd (m+1)) : (x z ∈ bd m ∨ t z = 0) ∨ t z = 1 :=
    (joined (j.symm z.val)).mp (by change j (j.symm z.val) ∈ _; rw [j.apply_symm_apply]; exact z.property)
  let s : C(↥(bd (m+1)),E) :=
    ⟨fun z => if (t z : ℝ) ≤ 1/2 then l.val (x z) else r.val (x z), by
      apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      intro z hz
      change (t z : ℝ) = 1/2 at hz
      rcases edge z with (hz'|hz')|hz'
      · exact h _ hz'
      all_goals rw [hz'] at hz; norm_num at hz⟩
  have hs (z : bd (m+1)) : p (s z) = a (x z) := by
    change p (if _ then _ else _) = _
    split
    · exact l.property _
    · exact r.property _
  let := raiseProbes.{0,u} ↥(bd (m+1))
  let d := sectionMap (p := p) (a := a) s ⟨fun z => x z,cx.comp continuous_subtype_val⟩ hs
  have hk (z : bd (m+1)) : k z = f (d z) := by
    change R (t z,e.d (x z)) = f (pair (s z) (x z) (hs z))
    rcases edge z with (hz|hz)|hz
    · rw [R.eq_fst _ ((e.bd _).mp hz),chart]
      apply congrArg f
      apply pairEq
      simp [s,h _ hz]
    · rw [hz,R.apply_zero,chart]
      apply congrArg f
      apply pairEq
      norm_num [s,hz]
    · rw [hz,R.apply_one,chart]
      apply congrArg f
      apply pairEq
      norm_num [s,hz]
  let W : C(↥(bd (m+1)) × I,E) := ⟨fun q => H (d q.1,q.2),by fun_prop⟩
  have start (z : bd (m+1)) : W (z,0) = u.val z := by
    refine (h0 (d z)).trans ?_
    change g (f (d z),x z) = g (k z,x z)
    rw [hk]
  obtain ⟨L,_,over,side⟩ := correct hp u W start (fun z t => hH (d z) t)
  let V : C(Prism m,E) := ⟨fun q => L (j q,1),by fun_prop⟩
  have rim (q : Prism m) (hq : (q.1 ∈ bd m ∨ q.2 = 0) ∨ q.2 = 1) :
      V q = if (q.2 : ℝ) ≤ 1/2 then l.val q.1 else r.val q.1 := by
    let z : bd (m+1) := ⟨j q,(joined q).mpr hq⟩
    refine ((side z 1).trans (h1 (d z))).trans ?_
    change s z = _
    simp [s,z,x,t]
  refine ⟨V,fun y => ?_,fun y => ?_,fun y w => ?_,fun y hy w => ?_⟩
  · rw [rim _ (.inl (.inr rfl))]
    norm_num
  · rw [rim _ (.inr rfl)]
    norm_num
  · exact (over (j (y,w),1)).trans (by simp [b,x])
  · rw [rim _ (.inl (.inl hy))]
    simp [h y hy]

omit [HCG.Spec.Generated E] [HCG.Spec.Generated B] in
private lemma sendRel (f : C(Total p a,Fiber p (a c))) (e : Frame m)
    (l r : Filling p a) (h : vertical l r) :
    (Tmap e f l).HomotopicRel (Tmap e f r) (DiskBoundary _) := by
  obtain ⟨V,v0,v1,vp,vs⟩ := h
  let U := projectFamily f V ⟨Prod.fst,continuous_fst⟩ (fun z => vp z.1 z.2)
  exact ⟨{
    toFun := fun q => U (e.d.symm q.2,q.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun z => congrArg f (pairEq (v0 (e.d.symm z)))
    map_one_left := fun z => congrArg f (pairEq (v1 (e.d.symm z)))
    prop' := fun t z hz => congrArg f
      (pairEq (vs (e.d.symm z) ((e.bd _).mpr (by simpa using hz)) t)) }⟩

/-- Inverse transport followed by boundary correction preserves the class.
The two homotopies start at the same pair and end at the same second disk. -/
private lemma realize {a : C(Cube (n+2),B)} {c : Cube (n+2)}
    {f : C(Total p a,Fiber p (a c))} (hp : IsHurewiczFibration.{u,v,u} p)
    (hf : Trivializes p a c f) [SimplyConnectedSpace (Fiber p (a c))]
    (e : Frame (n+2)) (r : Filling p a)
    (k : C(ClosedDisk (n+2),Fiber p (a c))) (hk : Same k (Tmap e f r)) :
    ∃ l, agree l r ∧ ∃ h : Same (Tmap e f l) (Tmap e f r),
      cubeClass (glued e (Tmap e f l) (Tmap e f r) h) =
        cubeClass (glued e k (Tmap e f r) hk) := by
  obtain ⟨g,hg,⟨H,h0,h1,hH⟩,J,j0,j1⟩ := hf
  let D := sectionMap (p := p) (a := a) r.val (ContinuousMap.id _) r.property
  let u : Filling p a := ⟨⟨fun x => g (k (e.d x),x),by fun_prop⟩,fun x => hg _ _⟩
  let V : C(Prism (n+2),E) := ⟨fun q => H (D q.1,q.2),by fun_prop⟩
  let W : C(↥(bd (n+2)) × I,E) := ⟨fun q => V (q.1.val,q.2),by fun_prop⟩
  have start (x : bd (n+2)) : W (x,0) = u.val x := by
    refine (h0 (D x)).trans ?_
    change g (f (D x),x.val) = g (k (e.d x),x.val)
    rw [hk _ ((e.bd _).mp x.property),chart]
    rfl
  obtain ⟨L,l0,lp,ls⟩ := correct hp u W start (fun x t => hH (D x) t)
  let l : Filling p a := ⟨⟨fun x => L (x,1),by fun_prop⟩,fun x => lp (x,1)⟩
  have hl : agree l r := fun x hx => (ls ⟨x,hx⟩ 1).trans (h1 (D x))
  refine ⟨l,hl,sameT e f hl,?_⟩
  let x := e.d.symm
  let R := Tmap e f r
  let A (w : C(ClosedDisk (n+2),Fiber p (a c))) :
      C(ClosedDisk (n+2) × I,Fiber p (a c)) :=
    ⟨fun q => J ((w q.1,x q.1),q.2),by fun_prop⟩
  let initial (w : C(ClosedDisk (n+2),Fiber p (a c))) :
      C(ClosedDisk (n+2),Fiber p (a c)) := ⟨fun z => A w (z,0),by fun_prop⟩
  have seam (z) (hz : z ∈ DiskBoundary _) (t : I) : A k (z,t) = A R (z,t) := by
    change J ((k z,x z),t) = J ((R z,x z),t)
    rw [hk _ hz]
  have hi : Same (initial k) (initial R) := fun z hz => seam z hz 0
  obtain ⟨d,hd⟩ := motion e (A k) (A R) seam hi hk (fun _ => rfl) (fun _ => rfl)
    (fun z => j1 _ _) (fun z => j1 _ _)
  let U := projectFamily f L ⟨Prod.fst,continuous_fst⟩ lp
  let Y := projectFamily f V ⟨Prod.fst,continuous_fst⟩ (fun q => hH (D q.1) q.2)
  let reindex : C(ClosedDisk (n+2) × I,Prism (n+2)) := ⟨fun q => (x q.1,q.2),by fun_prop⟩
  have common (z) (hz : z ∈ DiskBoundary _) (t : I) :
      (U.comp reindex) (z,t) = (Y.comp reindex) (z,t) :=
    congrArg f (pairEq (ls ⟨x z,(e.bd _).mpr (by simp [x,hz])⟩ t))
  have U0 (z) : (U.comp reindex) (z,0) = initial k z := by
    refine Eq.trans ?_ (j0 (k z) (x z)).symm
    apply congrArg f
    apply pairEq
    exact (l0 (x z)).trans (by simp [u,x])
  have Y0 (z) : (Y.comp reindex) (z,0) = initial R z := by
    refine Eq.trans ?_ (j0 (R z) (x z)).symm
    exact congrArg f (pairEq (h0 (D (x z))))
  obtain ⟨d',hd'⟩ := motion e (U.comp reindex) (Y.comp reindex) common hi
    (sameT e f hl) U0 Y0 (fun _ => rfl)
    (fun z => congrArg f (pairEq (h1 (D (x z)))))
  rw [independent d' d] at hd'
  exact hd'.symm.trans hd

theorem differences : Spec.differences.{u,v} := by
  intro E B _ _ _ _ p hp n e a c f hf sc
  refine ⟨Tmap e f,chart e f,fun r => ⟨?_,?_,fun _ d d' => independent d d'⟩⟩
  · intro l h
    let s := sameT e f h
    refine ⟨s,?_⟩
    have hv := HDiffDisk.vanishing n e _ (Tmap e f l) (Tmap e f r) s
    unfold diff at hv
    rw [map_eq_one_iff _ (MulEquiv.injective _)] at hv
    exact hv.trans ⟨reflectRel hp hf e l r h,sendRel f e l r⟩
  · intro b
    obtain ⟨w,rfl⟩ := cubeClass_surjective b
    obtain ⟨l,h,s,eq⟩ := realize hp hf e r _ (HDiffDisk.put_same e (Tmap e f r) w)
    exact ⟨l,h,s,eq.trans (HDiffDisk.class_put e _ w)⟩

end JointTopology.Homotopy.C3_9
