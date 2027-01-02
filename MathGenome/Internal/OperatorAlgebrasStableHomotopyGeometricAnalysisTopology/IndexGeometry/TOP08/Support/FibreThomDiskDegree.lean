import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreThomDiskDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreThomNormalForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_6
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.ThomIncidence.Degree
open ThomFamily FibreEvaluationSpec FibreStableCone DiskModel FibreThomTower
open JointTopology.Homotopy.HLayer (origin radialPoint)
open JointTopology.Homotopy.HAttachBoundary (Ori)
open NormalDisk
universe u
local notation "Maps" => SectionModel.Maps
set_option maxHeartbeats 900000

variable {X V : TopCat.{u}} (q : C(V,X)) (x : X) {n : ℕ}

lemma pair_eq {S : Set (disk.{u} n)} [LocallyCompactSpace S] (s : S)
    (z : (F q x).total) :
    (prodSmash q x (Z := disk n) S).pair (s,z) = (pair q x s).map z := by
  revert z
  exact gen (atPoint q x) (P := fun z =>
    (prodSmash q x (Z := disk n) S).pair (s,z) = (pair q x s).map z)
    rfl (fun _ => rfl) (fun _ _ => rfl)

lemma onRim (s : rim.{u} n) (z : (F q x).total) :
    (pair q x (full s.val.down)).map z =
      (v q n x).map ((pair q x s).map z) := by
  revert z
  exact gen (atPoint q x) (P := fun z =>
    (pair q x (full s.val.down)).map z = (v q n x).map ((pair q x s).map z))
    rfl (fun _ => rfl) (fun _ _ => rfl)

variable {q} [CWStructure X] {O : Operations.{u}} {l : ℕ} {b : ℤ}
  {η : ∀ n, Ori n} {j : CellAt X (n+1)} {c : CellAt X n}
  (E : NormalEntry O q l b η n j c)

abbrev Source (q : C(V,X)) (j : CellAt X (n+1)) := stage (F q (point _ j)) n

/-- The homotopy varies only the fibre action. Its entire rim is killed by Q. -/
lemma contractPiece (i : Fin E.count) (e : E.A.c i = c.val) :
    ∃ g h : Maps (Source q j) E.T, Track g h ∧
      (∀ u z, g.map ((sphere _ n).pair (ULift.up u,z)) =
        E.r.map ((pair q (point _ j) (edge (E.A.D.param i u))).map z)) ∧
      ∀ u z, h.map ((sphere _ n).pair (ULift.up u,z)) =
        E.Q.map ((pair q (point n c) (full u)).map ((ptMap (E.square i e).map).map z)) := by
  let Y := F q (point _ j)
  let Z := F q (point n c)
  let B := base E.T
  let : CompactSpace ↥(Set.univ : Set (disk.{u} n)) :=
    isCompact_iff_compactSpace.mp isCompact_univ
  let m := prodSmash q (point n c) (Z := disk.{u} n) Set.univ
  let k : C(I × disk.{u} n × Y.total,E.T.total) :=
    ⟨fun p => E.Q.map (m.pair (full p.2.1.down,
      (E.f i e (radialPoint p.2.1.down p.1)).map p.2.2)),by
      apply E.Q.map.continuous.comp
      apply m.pair.continuous.comp
      refine Continuous.prodMk (continuous_snd.fst.subtype_mk _) ((E.continuous i e).comp
        (f := fun p : I × disk.{u} n × Y.total => (radialPoint p.2.1.down p.1,p.2.2)) ?_)
      exact Continuous.prodMk (Continuous.subtype_mk
        (continuous_fst.subtype_val.smul (continuous_uliftDown.comp continuous_snd.fst).subtype_val) _)
        continuous_snd.snd⟩
  have left (t : I) (s : disk.{u} n) (hs : s ∈ rim n) (z : Y.total) : k (t,s,z) = B := by
    let y := (E.f i e (radialPoint s.down t)).map z
    change E.Q.map (m.pair (full s.down,y)) = _
    exact (congrArg E.Q.map ((pair_eq q (point n c) (full s.down) y).trans
      (onRim q (point n c) ⟨s,hs⟩ y))).trans (E.kills _)
  have right (t : I) (s : disk.{u} n) : k (t,s,base Y) = B := by
    change E.Q.map (m.pair (full s.down,(E.f i e (radialPoint s.down t)).map (base Y))) = _
    exact (congrArg E.Q.map ((congrArg (fun y => m.pair (full s.down,y))
      ((E.f i e (radialPoint s.down t)).based _)).trans (m.right _))).trans (E.Q.based _)
  obtain ⟨H,hB,hH⟩ := (sphere Y n).family B k left right
  let G : I → Maps (Source q j) E.T := fun t =>
    ⟨⟨fun z => H (t,z),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun _ => Subsingleton.elim _ _,fun _ => hB t,fun _ h => h.elim⟩
  have val (t : I) (u : Disk n) (z : Y.total) :
      (G t).map ((sphere Y n).pair (ULift.up u,z)) =
        E.Q.map ((pair q (point n c) (full u)).map ((E.f i e (radialPoint u t)).map z)) :=
    (hH t (ULift.up u) z).trans (congrArg E.Q.map (pair_eq q _ (full u) _))
  refine ⟨G 1,G 0,flipTrack ⟨H,fun _ => rfl,fun _ => rfl,fun _ _ => Subsingleton.elim _ _,
    fun t _ => hB t,fun _ _ h => h.elim⟩,?_,?_⟩
  · intro u z
    rw [val,show radialPoint u 1 = u from Subtype.ext (by simp [radialPoint])]
    exact (E.piece i e u z).symm
  · intro u z
    rw [val,show radialPoint u 0 = origin n from Subtype.ext (by simp [radialPoint,origin]),E.center]
open JointTopology.Incidence

lemma alternatives {m : ℕ} (D : Family (spherePair n) n m) (s : Sphere (n+1)) :
    s ∈ D.rest ∨ ∃ i x, s = D.param i x := by
  by_cases h : s ∈ D.rest
  · exact .inl h
  obtain ⟨i,y,hy⟩ := Set.mem_iUnion.mp (not_not.mp h)
  exact .inr ⟨i,interiorInclusion n y,hy.symm⟩

lemma paste {m : ℕ} (D : Family (spherePair n) n m)
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (o : Z) (f : Fin m → C(Disk n × Y,Z))
    (hf : ∀ i x, ‖x.val‖ = 1 → ∀ y, f i (x,y) = o) :
    ∃ g : C(Sphere (n+1) × Y,Z), (∀ s ∈ D.rest, ∀ y, g (s,y) = o) ∧
      ∀ i x y, g (D.param i x,y) = f i (x,y) := by
  have ex (s : Sphere (n+1)) (y : Y) : ∃ z : Z, (s ∈ D.rest → z = o) ∧
      ∀ i x, s = D.param i x → z = f i (x,y) := by
    rcases alternatives D s with h|⟨i,x,rfl⟩
    · refine ⟨o,fun _ => rfl,?_⟩
      rintro i x rfl
      exact (hf i x (D.rest_norm i x h) y).symm
    refine ⟨f i (x,y),fun h => hf i x (D.rest_norm i x h) y,?_⟩
    intro j w e
    by_cases h : i = j
    · subst j
      rw [(D.embed i).injective e]
    exact (Set.disjoint_left.mp (D.disjoint h) ⟨x,rfl⟩ ⟨w,e.symm⟩).elim
  choose g ha hb using ex
  refine ⟨⟨Function.uncurry g,?_⟩,fun s h y => ha s y h,fun i x y => hb _ y i x rfl⟩
  apply continuous_iff_isClosed.mpr
  intro S hS
  let k : Fin m → Disk n × Y → Sphere (n+1) × Y :=
    fun i => Prod.map (D.param i) id
  have eq : Function.uncurry g ⁻¹' S =
      ((D.rest : Set (Sphere (n+1))) ×ˢ {y : Y | o ∈ S}) ∪ ⋃ i, k i '' (f i ⁻¹' S) := by
    ext ⟨s,y⟩
    change g s y ∈ S ↔ _
    constructor
    · intro h
      rcases alternatives D s with hs|⟨i,x,rfl⟩
      · exact .inl ⟨hs,show o ∈ S from ha s y hs ▸ h⟩
      · exact .inr (Set.mem_iUnion.mpr ⟨i,(x,y),show f i (x,y) ∈ S from hb _ y i x rfl ▸ h,rfl⟩)
    · rintro (⟨hs,hy⟩|h)
      · rw [ha s y hs]; exact hy
      obtain ⟨i,⟨x,z⟩,hx,e⟩ := Set.mem_iUnion.mp h
      change (D.param i x,z) = (s,y) at e
      cases e
      rw [hb _ _ i x rfl]
      exact hx
  rw [eq]
  have rest : IsClosed (D.rest : Set (Sphere (n+1))) := (isOpen_iUnion D.opened).isClosed_compl
  refine (rest.prod (hS.preimage (continuous_const (y := o)))).union (isClosed_iUnion_of_finite ?_)
  intro i
  let : T2Space (spherePair n).space := inferInstanceAs (T2Space (Sphere (n+1)))
  have h : IsClosedMap (k i) :=
    ((D.param i).continuous.isProperMap.prodMap (isProperMap_id (X := Y))).isClosedMap
  exact h _ (hS.preimage (f i).continuous)

section
variable {R T W D : DiskModel.Pointed.{u}} {ι : Type u} [Fintype ι]
  (M : Bouquet (fun _ : ι => D) W)

omit [Fintype ι] in
lemma liftedProjection (O : Operations.{u}) (i : ι) (d : ℕ) :
    (M.iterate d).proj i = O.liftMap (M.proj i) d := by
  have hi : O.liftMap (ident D) d = ident (stage D d) := by
    induction d with
    | zero => rw [O.start]; rfl
    | succ d ih => rw [step_eq,ih]; exact Comparison.upIdent _
  have hz : O.liftMap (nil D D ∅) d = nil (stage D d) (stage D d) ∅ := by
    clear hi
    induction d with
    | zero => rw [O.start]; rfl
    | succ d ih =>
      rw [step_eq,ih]
      exact extLat (fun s z => (up_lat _ s z).trans (axis _ _ _))
  apply extMap
  intro z
  rcases (M.iterate d).cover z with rfl|⟨k,y,rfl⟩
  · exact (((M.iterate d).proj i).based _).trans ((O.liftMap (M.proj i) d).based _).symm
  suffices h : comp ((M.iterate d).proj i) ((M.iterate d).inc k) =
      comp (O.liftMap (M.proj i) d) ((M.iterate d).inc k) from
    congrArg (fun f => f.map y) h
  refine Eq.trans ?_ (congrArg (comp (O.liftMap (M.proj i) d)) (M.inc_iterate O d k)).symm
  rw [← liftComposite]
  unfold Bouquet.proj
  by_cases e : k = i
  · subst k
    rw [((M.iterate d).projExists i).choose_spec.1,(M.projExists i).choose_spec.1,hi]
  · rw [((M.iterate d).projExists i).choose_spec.2 k e,(M.projExists i).choose_spec.2 k e,hz]

lemma wedgeSum (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (p : Maps R W) (f : Maps W T) (a d : ℕ) (z : grp O a d R) :
    induced O (comp f p) a d z =
      ∑ i, induced O (comp f (M.inc i)) a d (induced O (comp (M.proj i) p) a d z) := by
  let y := induced O p a d z
  have e := ((M.iterate d).splitting O P L (src a)).symm_apply_apply y
  change (∑ i, Bouquet.act O (src a) ((M.iterate d).inc i)
    (Bouquet.act O (src a) ((M.iterate d).proj i) y)) = y at e
  rw [← inducedComposite]
  refine (congrArg (induced O f a d) e.symm).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.inc_iterate O d i,liftedProjection M O i d]
  exact (inducedComposite O (M.inc i) f a d (induced O (M.proj i) a d y)).trans
    (congrArg (induced O (comp f (M.inc i)) a d) (inducedComposite O p (M.proj i) a d z))

end

abbrev RimSource (q : C(V,X)) (j : CellAt X (n+1)) :=
  obj q (point _ j) (rim (n+1))

def IsPinch (i : Fin E.count) (p : Maps (RimSource q j) (Source q j)) : Prop :=
  (∀ s ∈ E.A.D.rest, ∀ z, p.map ((pair q (point _ j) (edge s)).map z) = DiskModel.base (Source q j)) ∧
  (∀ k, k ≠ i → ∀ u z, p.map ((pair q (point _ j) (edge (E.A.D.param k u))).map z) = DiskModel.base (Source q j)) ∧
  ∀ u z, p.map ((pair q (point _ j) (edge (E.A.D.param i u))).map z) =
    (sphere (F q (point _ j)) n).pair (ULift.up u,z)

abbrev Idx := ULift.{u} (Fin E.count)

lemma pinch {W : DiskModel.Pointed.{u}}
    (M : Bouquet (fun _ : Idx E => Source q j) W) :
    ∃ p : Maps (RimSource q j) W,
      (∀ s ∈ E.A.D.rest, ∀ z, p.map ((pair q (point _ j) (edge s)).map z) = base W) ∧
      ∀ i u z, p.map ((pair q (point _ j) (edge (E.A.D.param i u))).map z) =
        (M.inc (ULift.up i)).map ((sphere (F q (point _ j)) n).pair (ULift.up u,z)) := by
  let Y := F q (point _ j)
  let f : Fin E.count → C(Disk n × Y.total,W.total) := fun i =>
    ⟨fun p => (M.inc (ULift.up i)).map ((sphere Y n).pair (ULift.up p.1,p.2)),
      (M.inc _).map.continuous.comp ((sphere Y n).pair.continuous.comp
        ((continuous_uliftUp.comp continuous_fst).prodMk continuous_snd))⟩
  obtain ⟨g,hr,hg⟩ := paste E.A.D (base W) f (fun i x h y =>
    (congrArg (M.inc (ULift.up i)).map ((sphere Y n).left (ULift.up x)
      ((rim_iff _ _).mpr h) y)).trans ((M.inc _).based _))
  let a := prodSmash q (point _ j) (Z := disk.{u} (n+1)) (rim (n+1))
  let k : C(↥(rim.{u} (n+1)) × Y.total,W.total) :=
    ⟨fun z => g (Skeleton.sphereCoord _ z.1,z.2),g.continuous.comp
      (((Skeleton.sphereCoord _).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hbase (s : Sphere (n+1)) : g (s,base Y) = base W := by
    rcases alternatives E.A.D s with h|⟨i,x,rfl⟩
    · exact hr _ h _
    exact (hg i x _).trans ((congrArg (M.inc (ULift.up i)).map
      ((sphere Y n).right _)).trans ((M.inc _).based _))
  obtain ⟨p,hp,ep⟩ := a.extend (base W) k (fun _ h => h.elim) (fun _ => hbase _)
  have ev (s : Sphere (n+1)) (z : Y.total) :
      p ((pair q (point _ j) (edge s)).map z) = g (s,z) :=
    (congrArg p (pair_eq q _ (edge s) z).symm).trans (ep _ _)
  exact ⟨⟨p,fun _ => Subsingleton.elim _ _,fun _ => hp,fun _ h => h.elim⟩,
    fun s h z => (ev s z).trans (hr s h z),fun i x z => (ev _ z).trans (hg i x z)⟩

def Central (i : Fin E.count) (h : Maps (Source q j) E.T) : Prop :=
  (∀ e : E.A.c i = c.val, ∀ u z,
    h.map ((sphere (F q (point _ j)) n).pair (ULift.up u,z)) =
      E.Q.map ((pair q (point n c) (full u)).map ((ptMap (E.square i e).map).map z))) ∧
  (E.A.c i ≠ c.val → h = nil _ _ ∅)

lemma pieces (i : Fin E.count) :
    ∃ g h : Maps (Source q j) E.T, Track g h ∧ Central E i h ∧
      ∀ u z, g.map ((sphere (F q (point _ j)) n).pair (ULift.up u,z)) =
        E.r.map ((pair q (point _ j) (edge (E.A.D.param i u))).map z) := by
  by_cases e : E.A.c i = c.val
  · obtain ⟨g,h,tr,hg,hh⟩ := contractPiece E i e
    exact ⟨g,h,tr,⟨fun _ => hh,fun ne => (ne e).elim⟩,hg⟩
  refine ⟨nil _ _ ∅,nil _ _ ∅,?_,⟨fun eq => (e eq).elim,fun _ => rfl⟩,
    fun u z => (E.other i e u z).symm⟩
  exact ⟨.const _ (base E.T),fun _ => rfl,fun _ => rfl,fun _ _ => Subsingleton.elim _ _,
    fun _ _ => rfl,fun _ _ h => h.elim⟩

lemma decompose (P : Precomposition O) (L : Cancellation O) :
    ∃ (p : Fin E.count → Maps (RimSource q j) (Source q j))
      (h : Fin E.count → Maps (Source q j) E.T),
      (∀ i, IsPinch E i (p i)) ∧ (∀ i, Central E i (h i)) ∧
      ∀ a d (z : grp O a d (RimSource q j)), induced O E.r a d z =
        ∑ i, induced O (h i) a d (induced O (p i) a d z) := by
  let M := canonical (fun _ : Idx E => Source q j)
  obtain ⟨p,hr,hp⟩ := pinch E M
  choose g h tr cen hg using pieces E
  obtain ⟨k,hk,ek⟩ := M.extend (base E.T) (fun i => (g i.down).map) (fun i => (g i.down).based _)
  let f : Maps _ E.T := ⟨k,fun _ => Subsingleton.elim _ _,fun _ => hk,fun _ h => h.elim⟩
  have ef (i : Idx E) : comp f (M.inc i) = g i.down := extMap (ek i)
  have er : E.r = comp f p := by
    apply extMap
    intro z
    rcases (prodSmash q (point _ j) (Z := disk.{u} (n+1)) (rim (n+1))).cover z with
      rfl|⟨s,y,rfl⟩
    · exact (E.r.based _).trans ((comp f p).based _).symm
    obtain ⟨x,hx⟩ := s.property
    have es : s = edge x := Subtype.ext (ULift.ext hx.symm)
    rw [es,pair_eq]
    change _ = k (p.map _)
    rcases alternatives E.A.D x with hrest|⟨i,u,rfl⟩
    · rw [hr _ hrest,hk,E.rest _ hrest]
    · rw [hp,ek]
      exact (hg i u y).symm
  refine ⟨fun i => comp (M.proj (ULift.up i)) p,h,?_,cen,?_⟩
  · intro i
    let a : Idx E := ULift.up i
    refine ⟨?_,?_,?_⟩
    · intro s hs z
      exact (congrArg (M.proj a).map (hr s hs z)).trans ((M.proj a).based _)
    · intro j' ne u z
      refine (congrArg (M.proj a).map (hp j' u z)).trans ?_
      have eq := (M.projExists a).choose_spec.2 (ULift.up j') (fun e => ne (congrArg ULift.down e))
      exact congrArg (fun m => m.map ((sphere (F q (point _ j)) n).pair (ULift.up u,z))) eq
    · intro u z
      refine (congrArg (M.proj a).map (hp i u z)).trans ?_
      exact congrArg (fun m => m.map ((sphere (F q (point _ j)) n).pair (ULift.up u,z)))
        (M.projExists a).choose_spec.1
  · intro a d z
    rw [er,wedgeSum M O P L]
    refine Fintype.sum_equiv (Equiv.ulift : Idx E ≃ Fin E.count) _ _ ?_
    intro i
    rw [ef]
    exact post_track O _ (FibreSectionModel.Layer.upTrack O (tr i.down) d) _

abbrev Shifts (O : Operations.{u}) (q : C(V,X)) (l : ℕ) (b : ℤ) :=
  ∀ n (i : CellAt X n), K q O l b n (point n i) ≃+ thomAt O q l b (point n i)

lemma shiftsExist (O : Operations.{u}) (L : Cancellation O) (q : C(V,X)) (l : ℕ) (b : ℤ) :
    Nonempty (Shifts O q l b) := by
  refine ⟨fun n i => ?_⟩
  have e := chain (coneStage O (v q n (point n i)) (t l b n))
    ((constantCone q (point n i) n).shift O (t l b n))
  rw [stages] at e
  have s := stabilize O L (atPt unitParam) (F q (point n i)) (a l b n) (n+t l b n)
    (b+l).toNat (-(b+l)).toNat (by unfold a t pos neg; omega)
  exact (e.targetIso O (src (a l b n))).some.trans s.some

def Single (L : Cancellation O) (U : Shifts O q l b) : Prop :=
  ∀ i (e : E.A.c i = c.val) (p : Maps (RimSource q j) (Source q j))
    (h : Maps (Source q j) E.T), IsPinch E i p → Central E i h →
    ∀ z : K q O l b (n+1) (point _ j),
      induced O h (a l b n) (t l b n) (induced O p (a l b n) (t l b n)
        (connecting O L (v q (n+1) (point _ j)) _ _ _ _ (step l b n) z)) =
      post O (src (a l b n)) E.h ((U n c).symm
        (E.w i • induced O (ptMap (E.square i e).map) (b+l).toNat (-(b+l)).toNat (U (n+1) j z)))

theorem sum_of_single (P : Precomposition O) (L : Cancellation O) (U : Shifts O q l b)
    (s : Single E L U) (z : K q O l b (n+1) (point _ j)) :
    induced O E.r (a l b n) (t l b n)
        (connecting O L (v q (n+1) (point _ j)) _ _ _ _ (step l b n) z) =
      post O (src (a l b n)) E.h ((U n c).symm
        (∑ i, if e : E.A.c i = c.val then
          E.w i • induced O (ptMap (E.square i e).map) (b+l).toNat (-(b+l)).toNat
            (U (n+1) j z) else 0)) := by
  obtain ⟨p,h,hp,hh,eq⟩ := decompose E P L
  let H : K q O l b n (point n c) →+ grp O (a l b n) (t l b n) E.T := post O (src (a l b n)) E.h
  change _ = H ((U n c).symm _)
  rw [eq,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : E.A.c i = c.val
  · rw [dite_eq_left e]
    exact s i e _ _ (hp i) (hh i) z
  rw [dite_eq_right e,map_zero,map_zero,(hh i).2 e]
  have hz (d : ℕ) : O.liftMap (nil (Source q j) E.T ∅) d =
      nil (stage (Source q j) d) (stage E.T d) ∅ := by
    induction d with
    | zero => rw [O.start]; rfl
    | succ d ih =>
      rw [step_eq,ih]
      exact extLat (fun s y => (up_lat _ s y).trans (axis _ _ _))
  unfold induced
  rw [hz]
  exact post_nil O _ _

lemma sphereNatural {D T : DiskModel.Pointed.{u}} (O : Operations.{u}) (f : Maps D T)
    (n : ℕ) (x : disk.{u} n) (y : D.total) :
    (O.liftMap f n).map ((sphere D n).pair (x,y)) =
      (sphere T n).pair (x,f.map y) := by
  induction n with
  | zero => rw [O.start]; rfl
  | succ n ih =>
    rw [step_eq]
    exact (up_lat (O.liftMap f n) (DiskModel.split n x).2
      ((sphere D n).pair ((DiskModel.split n x).1,y))).trans
      (congrArg (fun z => (stage T n).latitude ((DiskModel.split n x).2,z))
        (ih (DiskModel.split n x).1))

abbrev Target (q : C(V,X)) (c : CellAt X n) := stage (F q (point _ c)) n

lemma descendQ :
    ∃ r : Maps (Target q c) E.T, ∀ x y,
      r.map ((sphere (F q (point _ c)) n).pair (x,y)) =
        E.Q.map ((pair q (point _ c) (full x.down)).map y) := by
  let Y := F q (point _ c)
  let : CompactSpace ↥(Set.univ : Set (disk.{u} n)) := isCompact_iff_compactSpace.mp isCompact_univ
  let m := Skeleton.fullProduct q c
  obtain ⟨r,hr,er⟩ := (sphere Y n).extend (base E.T) (E.Q.map.comp m.pair)
    (fun x hx y => (congrArg E.Q.map ((pair_eq q (point _ c) (full x.down) y).trans
      (onRim q (point _ c) ⟨x,hx⟩ y))).trans (E.kills _))
    (fun x => (congrArg E.Q.map (m.right x)).trans (E.Q.based _))
  exact ⟨⟨r,fun _ => Subsingleton.elim _ _,fun _ => hr,fun _ h => h.elim⟩,
    fun x y => (er x y).trans (congrArg E.Q.map (pair_eq q _ (full x.down) y))⟩

open Skeleton (ChartModel)
open FibreSectionModel.Layer (cone_ind)
open FibreCone (cone incl cyl)
def readDisk (O : Operations.{u}) (l : ℕ) (b : ℤ) (M : ChartModel q c) :
    K q O l b n (point n c) ≃+ grp O (a l b n) (t l b n) (Target q c) :=
  ((M.model.stages O (t l b n)).some).toComparison.iso O (src (a l b n))

lemma factor (M : ChartModel q c) (i : Fin E.count) (e : E.A.c i = c.val)
    (h : Maps (Source q j) E.T) (hc : Central E i h) :
    ∃ r : Maps (Target q c) E.T,
      h = comp r (O.liftMap (ptMap (E.square i e).map) n) ∧
      ∀ z, post O (src (a l b n)) E.h z =
        induced O r (a l b n) (t l b n) (readDisk O l b M z) := by
  let : CompactSpace ↥(Set.univ : Set (disk.{u} n)) := isCompact_iff_compactSpace.mp isCompact_univ
  obtain ⟨r,hr⟩ := descendQ E
  have eq : E.Q = comp r M.reduce := by
    apply extMap
    intro z
    rcases (Skeleton.fullProduct q c).cover z with rfl|⟨x,y,rfl⟩
    · exact (E.Q.based _).trans ((comp r M.reduce).based _).symm
    change _ = r.map (M.reduce.map _)
    rw [M.value,hr]
    exact congrArg E.Q.map (pair_eq q _ (full x.down) y)
  let d := t l b n
  let C := (M.model.stages O d).some
  have eh : E.h = comp (O.liftMap r d) C.toMap := by
    apply extMap
    refine cone_ind _ ?_ ?_
    · intro z
      change E.h.map _ = (O.liftMap r d).map (C.toMap.map _)
      rw [E.onIncl,C.onIncl,eq,liftComposite]
      rfl
    · intro s z
      change E.h.map _ = (O.liftMap r d).map (C.toMap.map _)
      rw [E.onCyl,C.onCyl]
      exact ((O.liftMap r d).based _).symm
  refine ⟨r,?_,?_⟩
  · apply extMap
    intro z
    rcases (sphere (F q (point _ j)) n).cover z with rfl|⟨x,y,rfl⟩
    · exact (h.based _).trans ((comp r _).based _).symm
    change _ = r.map ((O.liftMap _ n).map _)
    rw [sphereNatural,hr]
    exact hc.1 e x.down y
  · intro z
    rw [eh]
    exact (post_comp O _ (O.liftMap r d) C.toMap z).symm

section Stabilization
open SectionDegree (ab)
variable (O : Operations.{u}) (L : Cancellation O) {D T : DiskModel.Pointed.{u}}

def recode (a : ℕ) {A B : DiskModel.Pointed.{u}} (e : A = B) :
    ab O (src a) A ≃+ ab O (src a) B := by
  subst B
  exact AddEquiv.refl _

lemma recode_nat (a : ℕ) {A B : DiskModel.Pointed.{u}} (e : D = A) (d : T = B)
    (f : Maps D T) (z : ab O (src a) D) :
    recode O a d (post O (src a) f z) =
      post O (src a) (renameMap e d f) (recode O a e z) := by
  subst A B
  rfl

def lower (a' b' a b : ℕ) (s : SectionDegree.Step a' b' a b) (D : DiskModel.Pointed.{u}) :
    grp O a' b' D.suspend ≃+ grp O a b D :=
  (recode O a' (tail_eq D b')).trans (FibreThomTower.align O L D a' b' a b s)

lemma lower_nat (a' b' a b : ℕ) (s : SectionDegree.Step a' b' a b) (f : Maps D T)
    (z : grp O a' b' D.suspend) :
    lower O L a' b' a b s T (induced O (up f) a' b' z) =
      induced O f a b (lower O L a' b' a b s D z) := by
  have h := recode_nat O a' (tail_eq D b') (tail_eq T b') (O.liftMap (up f) b') z
  rw [tail_lift,step_eq] at h
  exact (congrArg (FibreThomTower.align O L T a' b' a b s) h).trans
    (Attachment.naturalAlign O L f a' b' a b s _)

variable (l : ℕ) (b : ℤ)
abbrev G (n : ℕ) (D : DiskModel.Pointed.{u}) :=
  grp O (a l b n) (t l b n) (stage D n)

def down (n : ℕ) (D : DiskModel.Pointed.{u}) : G O l b (n+1) D ≃+ G O l b n D :=
  lower O L _ _ _ _ (step l b n) (stage D n)

abbrev coeff (D : DiskModel.Pointed.{u}) := grp O (b+l).toNat (-(b+l)).toNat D

structure Reading (n : ℕ) where
  iso : ∀ D, G O l b n D ≃+ coeff O l b D
  natural : ∀ {D T} (f : Maps D T) z,
    iso T (induced O (O.liftMap f n) (a l b n) (t l b n) z) =
      induced O f (b+l).toNat (-(b+l)).toNat (iso D z)

def initial (a' b' a b : ℕ) (ea : a' = a) (eb : b' = b) :
    ∀ D, grp O a' b' D ≃+ grp O a b D := by
  subst a b
  exact fun _ => AddEquiv.refl _

lemma initial_nat (a' b' a b : ℕ) (ea : a' = a) (eb : b' = b) (f : Maps D T) z :
    initial O a' b' a b ea eb T (induced O f a' b' z) =
      induced O f a b (initial O a' b' a b ea eb D z) := by
  subst a b
  rfl

def start : Reading O l b 0 where
  iso := initial O (a l b 0) (t l b 0) (b+l).toNat (-(b+l)).toNat
    (by unfold a pos; omega) (by unfold t neg; omega)
  natural f z := by
    rw [O.start]
    exact initial_nat O _ _ _ _ _ _ f z

def twist (s : Bool) (n : ℕ) (D : DiskModel.Pointed.{u}) : G O l b n D ≃+ G O l b n D :=
  if s then AddEquiv.neg _ else AddEquiv.refl _

def nextReading (s : Bool) (n : ℕ) (r : Reading O l b n) : Reading O l b (n+1) where
  iso D := (down O L l b n D).trans ((twist O l b s n D).trans (r.iso D))
  natural := by
    intro D T f z
    simp only [AddEquiv.trans_apply]
    rw [step_eq O f n]
    have e := lower_nat O L _ _ _ _ (step l b n) (O.liftMap f n) z
    unfold down
    erw [e]
    cases s <;> simp only [twist,Bool.false_eq_true,ite_false,ite_true,AddEquiv.neg_apply,
      AddEquiv.refl_apply,map_neg,r.natural] <;> rfl

def readings (sign : ℕ → Bool) : ∀ n, Reading O l b n
  | 0 => start O l b
  | n+1 => nextReading O L l b (sign n) n (readings sign n)
end Stabilization

abbrev Models (q : C(V,X)) := ∀ n (i : CellAt X n), ChartModel q i

def shifts (O : Operations.{u}) (L : Cancellation O) (l : ℕ) (b : ℤ)
    (M : Models q) (sign : ℕ → Bool) : Shifts O q l b :=
  fun n i => (readDisk O l b (M n i)).trans
    ((readings O L l b sign n).iso (F q (point _ i)))

/-- The remaining computation is confined to the source disk and one parameter pinch. -/
def Parameter (L : Cancellation O) (M : ChartModel q j) (s : Bool) : Prop :=
  ∀ i, E.A.c i = c.val → ∀ p, IsPinch E i p →
    ∀ z : K q O l b (n+1) (point _ j),
      induced O p (a l b n) (t l b n)
        (connecting O L (v q (n+1) (point _ j)) _ _ _ _ (step l b n) z) =
      E.w i • twist O l b s n (F q (point _ j))
        (down O L l b n (F q (point _ j)) (readDisk O l b M z))

lemma single_of_parameter (L : Cancellation O) (M : Models q) (sign : ℕ → Bool)
    (hp : Parameter E L (M _ j) (sign n)) : Single E L (shifts O L l b M sign) := by
  intro i e p h hpin hc z
  obtain ⟨r,rfl,hr⟩ := factor E (M _ c) i e h hc
  erw [hr,← inducedComposite,hp i e p hpin z]
  apply congrArg (induced O r (a l b n) (t l b n))
  let R := readings O L l b sign n
  apply (R.iso (F q (point _ c))).injective
  erw [R.natural,map_zsmul,map_zsmul]
  exact ((shifts O L l b M sign n c).apply_symm_apply _).symm

theorem reduction (main :
    ∀ (O : Operations.{u}) (_P : Precomposition O) (L : Cancellation O)
      {X V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)] (q : C(V,X))
      (l : ℕ) (b : ℤ), Spherical q l → ∀ η : ∀ n, Ori n,
      (∀ n, JointTopology.Homotopy.HLayer.Fundamental n (η n)) →
      ∀ M : Models q, ∃ sign : ℕ → Bool, ∀ n (j : CellAt X (n+1)) (c : CellAt X n)
        (E : NormalEntry O q l b η n j c), Parameter E L (M _ j) (sign n)) :
    diskDegree.{u} := by
  intro O P L X U V cw fin p q k l sp sq op oq ω B hb b R N tr η hη
  let M : Models q := fun _ i => (Skeleton.chartModel q i sq.1).some
  obtain ⟨sign,h⟩ := main O P L q l b sq η hη M
  exact ⟨shifts O L l b M sign,fun n j c E =>
    sum_of_single E P L _ (single_of_parameter E L M sign (h n j c E))⟩


section Detection
open JointTopology.Homotopy P202Specs.Topology

/-- Detection on the small parameter sphere after enough suspensions.
The homology equality is required only on the parameter, before smashing with a fibre. -/
lemma sameDegree (r : ℕ) (p : C1_1.Spec.Sphere (r+2))
    (f g : PointedMap _ _ p p)
    (h : (HDiskClass.Spec.H (r+2)).map (TopCat.ofHom f.map) =
         (HDiskClass.Spec.H (r+2)).map (TopCat.ofHom g.map)) :
    Nonempty (f.BasedHomotopy g) := by
  obtain ⟨⟨q,hq⟩,deg⟩ := C2_6.degree r p
  obtain ⟨e,d,_,formula⟩ := deg q hq
  obtain ⟨F,hF,_,_,classify⟩ := HCubeSphere.descent (r+1) p q.val hq.1 hq.2.1 hq.2.2 _ p
  have hf (a : PointedMap _ _ p p) : F a = cubeMap a q := Subtype.ext (hF a)
  apply (classify f g).1.mp
  rw [hf,hf]
  have he : d (Additive.ofMul (cubeClass (cubeMap f q))) =
      d (Additive.ofMul (cubeClass (cubeMap g q))) := by
    rw [formula,formula,h]
  exact d.injective he
end Detection

section StableAction
open Bouquet (atZero act drop)
open SectionDegree (ab)
variable (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
  {D T R : DiskModel.Pointed.{u}}

lemma raise_class (f : Maps D T) :
    drop O L D T (atZero O (up f)) = atZero O f :=
  drop_up O L f

include P L in
lemma act_weight_rep (w : ℤ) (f g : Maps D T) (e : atZero O f = w • atZero O g)
    (m : ℕ) (k : Maps (stage R m) (stage D m)) :
    let z : ab O R D := cls (D := R) (E := D) m k
    act O R f z = w • act O R g z := by
  induction m generalizing R D T with
  | zero =>
    change Maps R D at k
    change act O R f (atZero O k) = w • act O R g (atZero O k)
    rw [Bouquet.act_zero,Bouquet.act_zero]
    have h := congrArg (SectionDegree.pull O P T k) e
    rw [map_zsmul,Bouquet.restrict_zero,Bouquet.restrict_zero] at h
    exact h
  | succ m ih =>
    have eu : atZero O (up f) = w • atZero O (up g) := by
      apply (drop O L D T).injective
      rw [map_zsmul,raise_class,raise_class,e]
    let a := renameMap (tail_eq R m).symm (tail_eq D m).symm k
    let y : ab O R.suspend D.suspend := cls (D := R.suspend) (E := D.suspend) m a
    have hy : drop O L R D y = cls (D := R) (E := D) (m+1) k :=
      (L.formula R D ∅ m a).trans (congrArg (cls (D := R) (E := D) (m+1))
        (Bouquet.rename_inverse (tail_eq R m) (tail_eq D m) k))
    have h := congrArg (drop O L R T) (ih (R := R.suspend) (up f) (up g) eu a)
    change drop O L R T (act O R.suspend (up f) y) =
      drop O L R T (w • act O R.suspend (up g) y) at h
    rw [map_zsmul,Bouquet.drop_act,Bouquet.drop_act,hy] at h
    exact h

include P L in
lemma act_weight (w : ℤ) (f g : Maps D T) (e : atZero O f = w • atZero O g)
    (z : ab O R D) : act O R f z = w • act O R g z := by
  change Stable R D ∅ at z
  induction z using Quot.ind with
  | _ z =>
    obtain ⟨m,k⟩ := z
    exact act_weight_rep O P L w f g e m k

lemma recodePost (a : ℕ) (e : T = R) (f : Maps D T) (z : ab O (src a) D) :
    post O (src a) (renameMap rfl e f) z = recode O a e (post O (src a) f z) := by
  subst R
  rfl
end StableAction

open FibreCone (boundary)
open Bouquet (atZero act)

def stageCollapse (O : Operations.{u}) (M : ChartModel q j) (d : ℕ) :
    Maps (cone (O.liftMap (v q (n+1) (point _ j)) d)) (stage (Source q j) d).suspend :=
  renameMap rfl (tail_eq (Source q j) d) (M.model.stages O d).some.toMap

def localMap (O : Operations.{u}) (p : Maps (RimSource q j) (Source q j)) (d : ℕ) :
    Maps (cone (O.liftMap (v q (n+1) (point _ j)) d)) (stage (Source q j) d).suspend :=
  comp (up (O.liftMap p d)) (boundary (O.liftMap (v q (n+1) (point _ j)) d))

def StableSign (M : ChartModel q j) (s : Bool) : Prop :=
  ∀ i, E.A.c i = c.val → ∀ p, IsPinch E i p →
    atZero O (localMap O p (t l b (n+1))) =
      (if s then -E.w i else E.w i) • atZero O (stageCollapse O M (t l b (n+1)))

lemma parameter_of_stableSign (P : Precomposition O) (L : Cancellation O)
    (M : ChartModel q j) (s : Bool) (hs : StableSign E M s) : Parameter E L M s := by
  intro i e p hp z
  let a' := a l b (n+1)
  let d := t l b (n+1)
  let A := FibreThomTower.align O L (Source q j) _ _ _ _ (step l b n)
  have lhs : induced O p (a l b n) (t l b n)
      (connecting O L (v q (n+1) (point _ j)) _ _ _ _ (step l b n) z) =
      A (act O (src a') (localMap O p d) z) :=
    (Attachment.naturalAlign O L p _ _ _ _ (step l b n)
      (post O (src a') (boundary (O.liftMap (v q (n+1) (point _ j)) d)) z)).symm.trans
      (congrArg A (post_comp O _ _ _ _))
  have rhs : A (act O (src a') (stageCollapse O M d) z) =
      down O L l b n (F q (point _ j)) (readDisk O l b M z) :=
    congrArg A (recodePost O a' (tail_eq (Source q j) d) (M.model.stages O d).some.toMap z)
  erw [lhs,act_weight O P L _ _ _ (hs i e p hp) (R := src a') z,map_zsmul,rhs]
  cases s <;> simp [twist]


section DoubleSuspension
variable {D T : DiskModel.Pointed.{u}} (O : Operations.{u})

/-- The outer latitude concatenation in the stable group law, at stage two. -/
def Concatenates (f g : Maps D T) (h : Maps D.suspend.suspend T.suspend.suspend) : Prop :=
  ∀ (t : I) z, h.map (D.suspend.latitude (t,z)) =
    if (t : ℝ) ≤ 1 / 2 then
      T.suspend.latitude (Set.projIcc 0 1 zero_le_one (2*t),(up f).map z)
    else T.suspend.latitude (Set.projIcc 0 1 zero_le_one (2*t-1),(up g).map z)

lemma doubleClass (f : Maps D T) :
    atZero O f = cls (D := D) (E := T) 2 (up (up f)) :=
  (Quot.sound (Move.raise (D := D) (E := T) (n := 0) (f := f)
    (g := up f) (up_lat f))).trans
    (Quot.sound (Move.raise (D := D) (E := T) (n := 1) (f := up f)
      (g := up (up f)) (up_lat (up f))))

lemma positiveClass (f g : Maps D T) (h : Track (up (up f)) (up (up g))) :
    atZero O f = atZero O g :=
  (doubleClass O f).trans ((Quot.sound (Move.track (D := D) (E := T) (n := 2)
    (f := up (up f)) (g := up (up g)) h)).trans (doubleClass O g).symm)

lemma negativeClass (f g : Maps D T)
    (h : ∀ k, Concatenates f g k → Track k (nil _ _ ∅)) :
    atZero O f = -atZero O g := by
  apply eq_neg_of_add_eq_zero_left
  obtain ⟨k,hk,lat⟩ := (O.law D T ∅).2 0 (up (up f)) (up (up g))
  have hc : Concatenates f g k := by
    intro t z
    refine (lat t z).trans ?_
    split
    · exact up_lat (up f) _ _
    · exact up_lat (up g) _ _
  exact (congrArg₂ (· + ·) (doubleClass O f) (doubleClass O g)).trans
    (hk.trans ((null_iff O (D := D) (E := T) 2 k).mpr ⟨0,h k hc⟩))

end DoubleSuspension

section Reflection
variable (D : Sectioned pt.{u})

def mirror := reverse (ident D.suspend)

lemma mirror_lat (s : I) (z : D.total) :
    (mirror D).map (D.latitude (s,z)) = D.latitude (unitInterval.symm s,z) := rfl

lemma rotStart (z : D.suspend.suspend.total) : rotation D (0,z) = z := by
  induction z using Quot.ind with
  | _ a =>
    rcases a with x|⟨s,y⟩
    · rfl
    induction y using Quot.ind with
    | _ a =>
      rcases a with x|⟨t,z⟩
      · exact (axis D.suspend s x).symm
      change square D (fromCenter (rx 0 s t)) (fromCenter (ry 0 s t)) z = _
      rw [(rot0 s t).1,(rot0 s t).2]
      rfl

lemma rotEnd (s t : I) (z : D.total) :
    rotation D (1,square D s t z) = square D (unitInterval.symm t) s z := by
  change square D (fromCenter (rx 1 s t)) (fromCenter (ry 1 s t)) z = _
  rw [(rot1 s t).1,(rot1 s t).2]

lemma rotMirror (z : D.suspend.suspend.total) :
    rotation D (1,(up (mirror D)).map z) = (mirror D.suspend).map (rotation D (1,z)) := by
  induction z using Quot.ind with
  | _ a =>
    rcases a with x|⟨s,y⟩
    · change rotation D (1,(up _).map (D.suspend.suspend.sec x)) = _
      rw [MapRel.based]; rfl
    change rotation D (1,(up _).map (D.suspend.latitude (s,y))) = _
    rw [up_lat]
    induction y using Quot.ind with
    | _ a =>
      rcases a with x|⟨t,z⟩
      · change rotation D (1,D.suspend.latitude (s,(mirror D).map (D.suspend.sec x))) =
          (mirror D.suspend).map (rotation D (1,D.suspend.latitude (s,D.suspend.sec x)))
        rw [MapRel.based,axis]; rfl
      exact rotEnd D s (unitInterval.symm t) z |>.trans
        (congrArg (mirror D.suspend).map (rotEnd D s t z).symm)

lemma rotTracks :
    ∃ k : MapRel D.suspend.suspend D.suspend.suspend ∅,
      Track (up (mirror D)) k ∧ Track (mirror D.suspend) k := by
  let k : MapRel D.suspend.suspend D.suspend.suspend ∅ :=
    ⟨⟨fun z => (mirror D.suspend).map (rotation D (1,z)),
      (mirror D.suspend).map.continuous.comp ((rotation D).continuous.comp
        (continuous_const.prodMk continuous_id))⟩,fun _ => Subsingleton.elim _ _,fun _ => rfl,
        fun _ h => h.elim⟩
  refine ⟨k,⟨⟨fun p => rotation D (p.1,(up (mirror D)).map p.2),
    (rotation D).continuous.comp (continuous_fst.prodMk
      ((up (mirror D)).map.continuous.comp continuous_snd))⟩,
    fun z => rotStart D _,rotMirror D,fun _ _ => Subsingleton.elim _ _,?_,fun _ _ h => h.elim⟩,
    ⟨(mirror D.suspend).map.comp (rotation D),fun z => congrArg _ (rotStart D z),
      fun _ => rfl,fun _ _ => Subsingleton.elim _ _,fun _ _ => rfl,fun _ _ h => h.elim⟩⟩
  intro t x
  change rotation D (t,(up _).map (D.suspend.suspend.sec x)) = _
  rw [MapRel.based]; rfl

def foldTime (t s : I) : I := clip ((1-t) * min (2*(s:ℝ)) (2-2*(s:ℝ)))

lemma cancelLoop (h : MapRel D.suspend D.suspend ∅)
    (hh : ∀ s z, h.map (D.latitude (s,z)) =
      if (s : ℝ) ≤ 1/2 then D.latitude (clip (2*s),z)
      else D.latitude (unitInterval.symm (clip (2*s-1)),z)) :
    Track h (nil _ _ ∅) := by
  have zero (t : I) : foldTime t 0 = 0 := by norm_num [foldTime,clip_zero]
  have one (t : I) : foldTime t 1 = 0 := by norm_num [foldTime,clip_zero]
  let g : C(I × I × D.total,D.suspend.total) :=
    ⟨fun p => D.latitude (foldTime p.1 p.2.1,p.2.2),by
      have hc : Continuous clip := continuous_projIcc (h := zero_le_one)
      exact D.latitude.continuous.comp ((hc.comp (by fun_prop :
        Continuous fun p : I × I × D.total =>
          (1-(p.1 : ℝ)) * min (2*(p.2.1:ℝ)) (2-2*(p.2.1:ℝ)))).prodMk continuous_snd.snd)⟩
  let H := liftLat D D.suspend g (by
    intro t s z e
    change D.latitude (foldTime t s,z) = _
    rcases e with rfl|rfl
    · rw [zero,lat0]
    · rw [one,lat0]) (fun _ _ _ => axis _ _ _)
  refine ⟨H,?_,?_,fun _ _ => Subsingleton.elim _ _,fun _ _ => rfl,fun _ _ e => e.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with x|⟨s,y⟩
      · exact (h.based x).symm
      change D.latitude (foldTime 0 s,y) = h.map (D.latitude (s,y))
      rw [hh]
      unfold foldTime
      simp only [show ((0:I):ℝ) = 0 from rfl,sub_zero,one_mul]
      split
      · rename_i he
        rw [min_eq_left (by linarith : 2*(s:ℝ) ≤ 2-2*s)]
      · rename_i he
        rw [min_eq_right (by linarith : 2-2*(s:ℝ) ≤ 2*s)]
        let a : I := ⟨2*s-1,by constructor <;> linarith [s.property.2]⟩
        have e : 2-2*(s:ℝ) = (unitInterval.symm a : ℝ) := by
          change _ = 1 - (2*(s:ℝ)-1)
          ring
        rw [e,clip_val,show clip (2*s-1) = a from clip_val a]
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with x|⟨s,y⟩
      · rfl
      change D.latitude (foldTime 1 s,y) = _
      rw [show foldTime 1 s = 0 by simp [foldTime,clip_zero],lat0]
      rfl

lemma mirrorRaise (O : Operations.{u}) (L : Cancellation O) :
    L.drop D.suspend D.suspend ∅
      (cls (D := D.suspend.suspend) (E := D.suspend.suspend) 0 (mirror D.suspend)) =
    cls (D := D.suspend) (E := D.suspend) 0 (mirror D) := by
  obtain ⟨k,h,g⟩ := rotTracks D
  have e : cls (D := D.suspend.suspend) (E := D.suspend.suspend) 0 (mirror D.suspend) =
      cls (D := D.suspend.suspend) (E := D.suspend.suspend) 0 (up (mirror D)) :=
    (Quot.sound (Move.track g)).trans (Quot.sound (Move.track h)).symm
  rw [e]
  exact drop_up O L _

lemma mirrorZero (O : Operations.{u}) (L : Cancellation O) :
    letI := O.group D.suspend D.suspend ∅
    cls (D := D.suspend) (E := D.suspend) 0 (ident D.suspend) +
      cls (D := D.suspend) (E := D.suspend) 0 (mirror D) = 0 := by
  let A := D.suspend
  let B := A.suspend
  let C := B.suspend
  let := O.group A A ∅
  let := O.group B B ∅
  let := O.group C C ∅
  obtain ⟨k,hk,lat⟩ := (O.law A A ∅).2 0 (ident C) (mirror B)
  have ht : Track k (nil _ _ ∅) := cancelLoop B k lat
  have e : cls (D := A) (E := A) 2 (ident C) + cls (D := A) (E := A) 2 (mirror B) = 0 :=
    hk.trans ((Quot.sound (Move.track ht)).trans ((O.law A A ∅).1 2 (nil _ _ _) (fun _ => rfl)))
  have eq (f : MapRel C C ∅) :
      L.drop A A ∅ (L.drop B B ∅ (cls (D := C) (E := C) 0 f)) = cls (D := A) (E := A) 2 f := by
    erw [L.formula,L.formula]
    rfl
  have idDrop (U : Sectioned pt.{u}) :
      L.drop U U ∅ (cls (D := U.suspend) (E := U.suspend) 0 (ident U.suspend)) =
        cls (D := U) (E := U) 0 (ident U) := by
    rw [show ident U.suspend = up (ident U) from (extLat (fun t z => up_lat _ t z)).symm]
    exact drop_up O L _
  erw [← eq,← eq,idDrop B,idDrop A,mirrorRaise A O L,mirrorRaise D O L] at e
  exact e
end Reflection

section Raise
open FibreSectionModel.Layer (lat_ind trComp)
variable {D B T U : DiskModel.Pointed.{u}} (O : Operations.{u})
  (P : Precomposition O) (L : Cancellation O)

lemma classTrack {f g : Maps D B} (h : Track f g) : atZero O f = atZero O g :=
  Quot.sound (Move.track h)

include P L in
lemma mirrorPost (f : Maps B D.suspend) :
    atZero O (comp (mirror D) f) = -atZero O f := by
  have hm : atZero O (mirror D) = -atZero O (ident D.suspend) :=
    eq_neg_of_add_eq_zero_right (mirrorZero D O L)
  have h := congrArg (SectionDegree.pull O P D.suspend f) hm
  rw [map_neg,Bouquet.restrict_zero,Bouquet.restrict_zero] at h
  exact h

lemma backCollapse (w : Maps D B) (q : Maps B U) (C : Collapse w q)
    (C' : Collapse (up w) (up q)) :
    comp (up C.toMap) (back w) = comp (mirror U) C'.toMap := by
  apply extMap
  refine cone_ind (up w) ?_ ?_
  · refine lat_ind B ?_ ?_
    · intro x
      exact ((comp (up C.toMap) (back w)).based x).trans
        ((comp (mirror U) C'.toMap).based x).symm
    · intro s z
      change (up C.toMap).map ((FibreStableCone.base w).map (B.latitude (s,z))) =
        (mirror U).map (C'.toMap.map ((incl (up w)).map (B.latitude (s,z))))
      rw [base_lat,up_lat,C.onIncl,C'.onIncl,up_lat,mirror_lat]
  · intro t
    refine lat_ind D ?_ ?_
    · intro x
      rw [cyl_axis,MapRel.based,MapRel.based]
    · intro s z
      change (up C.toMap).map ((cone w).latitude (unitInterval.symm s,cyl w (t,z))) =
        (mirror U).map (C'.toMap.map (cyl (up w) (t,D.latitude (s,z))))
      rw [up_lat,C.onCyl,C'.onCyl]
      exact (axis U _ _).trans ((mirror U).based _).symm

include P L in
lemma signedStep (w : Maps D B) (p : Maps D T) (q : Maps B U) (e : U = T.suspend)
    (C : Collapse w q) (C' : Collapse (up w) (up q)) (m : ℤ)
    (h : atZero O (comp (up p) (boundary w)) =
      m • atZero O (renameMap rfl e C.toMap)) :
    atZero O (comp (up (up p)) (boundary (up w))) =
      (-m) • atZero O (renameMap rfl (congrArg Sectioned.suspend e) C'.toMap) := by
  subst U
  change atZero O (comp (up p) (boundary w)) = m • atZero O C.toMap at h
  change _ = (-m) • atZero O C'.toMap
  have h' : atZero O (up (comp (up p) (boundary w))) = m • atZero O (up C.toMap) := by
    apply (Bouquet.drop O L (cone w) T.suspend).injective
    rw [map_zsmul,raise_class,raise_class,h]
  have k := congrArg (SectionDegree.pull O P T.suspend.suspend (back w)) h'
  rw [map_zsmul,Bouquet.restrict_zero,Bouquet.restrict_zero,backCollapse w q C C',
    mirrorPost O P L,upComp,smul_neg,← neg_smul] at k
  exact (classTrack O (trComp (rotates w) (up (up p)) (ident _))).trans k

include P L in
lemma allStages (w : Maps D B) (p : Maps D T) (q : Maps B T.suspend)
    (C : Collapse w q) (m : ℤ)
    (h : atZero O (comp (up p) (boundary w)) = m • atZero O C.toMap)
    (d : ℕ) (A : Collapse (O.liftMap w d) (O.liftMap q d)) :
    atZero O (comp (up (O.liftMap p d)) (boundary (O.liftMap w d))) =
      ((-1 : ℤ)^d * m) • atZero O (renameMap rfl (tail_eq T d) A.toMap) := by
  induction d with
  | zero =>
    revert A
    rw [O.start,O.start,O.start]
    intro A
    have he : A.toMap = C.toMap := by
      apply extMap
      exact cone_ind w (fun z => (A.onIncl z).trans (C.onIncl z).symm)
        (fun t z => (A.onCyl t z).trans (C.onCyl t z).symm)
    rw [pow_zero,one_mul,he]
    exact h
  | succ d ih =>
    revert A
    rw [step_eq O w,step_eq O q,step_eq O p,pow_succ,mul_neg_one,neg_mul]
    intro A
    let R := (C.stages O d).some
    exact signedStep O P L _ _ _ (tail_eq T d) R A _ (ih R)
end Raise

section BaseStep
variable {X V : TopCat.{u}} [CWStructure X] {q : C(V,X)} {O : Operations.{u}}
  {n l : ℕ} {b : ℤ} {η : ∀ n, Ori n} {j : CellAt X (n+1)} {c : CellAt X n}
  (E : NormalEntry O q l b η n j c)

def Unstaged (M : Skeleton.ChartModel q j) (s : Bool) : Prop :=
  ∀ i, E.A.c i = c.val → ∀ p, IsPinch E i p →
    atZero O (comp (up p) (boundary (v q (n+1) (point _ j)))) =
      (if s then -E.w i else E.w i) • atZero O M.model.toMap

def toggle (s : Bool) : ℕ → Bool
  | 0 => s
  | d+1 => !(toggle s d)

lemma toggle_weight (s : Bool) (d : ℕ) (m : ℤ) :
    (if toggle s d then -m else m) = (-1 : ℤ)^d * (if s then -m else m) := by
  induction d with
  | zero => cases s <;> simp [toggle]
  | succ d ih =>
    rw [toggle,pow_succ,mul_neg_one,neg_mul,← ih]
    cases toggle s d <;> simp

lemma stabilizeSign (P : Precomposition O) (L : Cancellation O)
    (M : Skeleton.ChartModel q j) (s : Bool) (h : Unstaged E M s) :
    StableSign E M (toggle s (t l b (n+1))) := by
  intro i e p hp
  rw [toggle_weight]
  exact allStages O P L (v q (n+1) (point _ j)) p M.reduce M.model _
    (h i e p hp) _ (M.model.stages O _).some

theorem reductionAtZero (main :
    ∀ (O : Operations.{u}) (_P : Precomposition O) (_L : Cancellation O)
      {X V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)] (q : C(V,X))
      (l : ℕ) (b : ℤ), Spherical q l → ∀ η : ∀ n, Ori n,
      (∀ n, JointTopology.Homotopy.HLayer.Fundamental n (η n)) →
      ∀ M : Models q, ∃ sign : ℕ → Bool, ∀ n (j : CellAt X (n+1)) (c : CellAt X n)
        (E : NormalEntry O q l b η n j c), Unstaged E (M _ j) (sign n)) :
    diskDegree.{u} := by
  apply reduction
  intro O P L X V cw fin q l b sq η hη M
  obtain ⟨s,h⟩ := main O P L q l b sq η hη M
  exact ⟨fun n => toggle (s n) (t l b (n+1)), fun n j c E =>
    parameter_of_stableSign E P L _ _ (stabilizeSign E P L _ _ (h n j c E))⟩
end BaseStep

namespace PinchHomology
open HomologicalComplex P202Specs.RelativeSingularChains
open JointTopology.Incidence JointTopology.Incidence.Splitting
open JointTopology.Homotopy.HAttachBoundary JointTopology.Homotopy.HLayer
open JointTopology.CellQuotients JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open P202Specs.CellularChains (pairConnecting referenceDiskPair)
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{u}} [CWStructure X] {n r : ℕ} (j : CellAt X (n+1))
  (N : Normalization j.val r)

lemma chooseOrientation (n : ℕ) (η : Ori n) (h : Fundamental n η) :
    ∃ ω : DiskOrientation.{u} n, Ordinary.Matches η ω := by
  obtain ⟨z,e,hz,he⟩ := raised_primitive.{u} n η h
  exact ⟨e.symm,h,by erw [← he,e.symm_apply_apply]; exact hz⟩

lemma subspace_zero {A B : Pair.{u}} (f : A ⟶ B)
    (h : ∀ x, f.map x ∈ B.subspace) {k : ℤ} {x : C A.space k}
    {z : relativeHomology ℤ ℤ A k} (hx : Represents A k x z) :
    (relativeHomologyFunctor ℤ ℤ k).map f z = 0 := by
  apply Ordinary.unique (hx.push f)
  let g : A.space ⟶ B.sub := TopCat.ofHom
    ⟨fun y => ⟨f.map y,h y⟩,f.map.hom.continuous.subtype_mk _⟩
  have e : f.map = g ≫ B.inclusion := rfl
  have h0 : Represents B k 0 0 := ⟨0,by simp,by simp⟩
  have hz := Ordinary.modify h0 ((K.map g).f k x) 0
  rw [e,Functor.map_comp]
  simp only [map_zero,zero_add,add_zero] at hz
  exact hz

/-- Project the signed boundary chain to one inverse disk. This uses ordinary H₀
on the two endpoints in dimension zero. -/
lemma localCoefficient {Q : Pair.{u}} (i : Fin r) (f : restPair.{u} N.D ⟶ Q)
    (g : referenceDiskPair.{u} n ⟶ Q) (hi : Ordinary.inclusionDisk j N i ≫ f = g)
    (hk : ∀ k, k ≠ i → ∀ x, (Ordinary.inclusionDisk j N k ≫ f).map x ∈ Q.subspace)
    (ω : ∀ m, DiskOrientation.{u} m) (η : ∀ m, Ori m)
    (h : ∀ m, Ordinary.Matches (η m) (ω m))
    (w : Fin r → ℤ) (hw : Signs N (η (n+1)) (fun _ => η n) w) :
    (H n).map f
      (homologyMap (projection K (restPair N.D)) n
        (homologyMap (K.map (rimIso n).hom) n
          (pairConnecting ℤ ℤ (referenceDiskPair (n+1)) n (ω (n+1) 1)))) =
      w i • (H n).map g (ω n 1) := by
  obtain ⟨_,b,y,v,he,eq⟩ := hw
  obtain ⟨a,ha,ea⟩ := Ordinary.diskBoundary _ (h (n+1)).2 b he
  let P := restPair.{u} N.D
  let z := fun k => (H n).map (Ordinary.inclusionDisk j N k) (ω n 1)
  have hz : Represents P n ((K.obj (S n)).iCycles n a) (∑ k, w k • z k) := by
    rw [ha,eq]
    exact Ordinary.modify (weighted w _ z (fun k =>
      (h n).2.push (Ordinary.inclusionDisk j N k))) y v
  let π := projection K P
  have pr : Represents P n ((K.obj (S n)).iCycles n a)
      (homologyMap π n ((K.obj (S n)).homologyπ n a)) :=
    ⟨cyclesMap π n a,CategoryTheory.congr_fun (cyclesMap_i π n) a,
      (CategoryTheory.congr_fun (homologyπ_naturality π (n : ℤ)) a).symm⟩
  rw [ea,Ordinary.unique pr hz,map_sum,Finset.sum_eq_single i]
  · unfold z
    rw [map_zsmul,← ModuleCat.comp_apply,← Functor.map_comp,hi]
  · intro k _ ne
    unfold z
    rw [map_zsmul,← ModuleCat.comp_apply,← Functor.map_comp]
    exact (congrArg (w k • ·) (subspace_zero _ (hk k ne) (h n).2)).trans (zsmul_zero (α := ↥((H n).obj Q)) (w k))
  · simp
end PinchHomology

section Standard
open FibreSectionModel.Layer (descend sumMap cAxis)
variable {D B T : DiskModel.Pointed.{u}}

def sweep (s t : I) := unitInterval.symm (s * unitInterval.symm t)

lemma boundaryOfPath (w : Maps D B) (p : Maps D T) (k : Maps (cone w) T.suspend)
    (a : C(I × B.total,T.suspend.total))
    (start : ∀ z, a (0,z) = k.map ((incl w).map z))
    (finish : ∀ z, a (1,z) = DiskModel.base T.suspend)
    (fixed : ∀ s, a (s,DiskModel.base B) = DiskModel.base T.suspend)
    (wall : ∀ s z, a (s,w.map z) = T.latitude (unitInterval.symm s,p.map z))
    (killed : ∀ t z, k.map (cyl w (t,z)) = DiskModel.base T.suspend) :
    Track k (comp (up p) (boundary w)) := by
  let b : C(I × I × D.total,T.suspend.total) :=
    ⟨fun x => T.latitude (sweep x.1 x.2.1,p.map x.2.2),
      T.latitude.continuous.comp ((unitInterval.continuous_symm.comp
        (continuous_fst.mul (unitInterval.continuous_symm.comp continuous_snd.fst))).prodMk
        (p.map.continuous.comp continuous_snd.snd))⟩
  have eq (s t : I) (z : D.total) :
      b (s,t,z) = T.latitude (sweep s t,p.map z) := rfl
  let H := descend (r := FibreCone.Rel w) (sumMap a b) (by
    intro s _ _ e
    cases e with
    | bottom z =>
      change b (s,0,z) = a (s,w.map z)
      rw [eq,wall]; simp [sweep]
    | top z =>
      change b (s,1,z) = a (s,B.sec (D.proj z))
      rw [eq,show sweep s 1 = 1 by simp [sweep],lat1]
      exact (fixed _).symm
    | axis t x =>
      change b (s,t,D.sec x) = a (s,B.sec x)
      rw [eq,p.based,axis]
      exact (fixed _).symm)
  refine ⟨H,cone_ind w start ?_,cone_ind w ?_ ?_,fun _ _ => Subsingleton.elim _ _,
    fun s _ => fixed s,fun _ _ h => h.elim⟩
  · intro t z
    change b (0,t,z) = _
    rw [eq,show sweep 0 t = 1 by simp [sweep],lat1,killed]
  · intro z
    exact (finish z).trans ((up p).based _).symm
  · intro t z
    change b (1,t,z) = (up p).map (D.latitude (t,z))
    rw [eq,show sweep 1 t = t by simp [sweep],up_lat]

end Standard

section Caps
variable {X V : TopCat.{u}} [CWStructure X] {q : C(V,X)} {n : ℕ}
  {j : CellAt X (n+1)}

def direction (s : Bool) (t : I) := if s then unitInterval.symm t else t

lemma directionContinuous (s : Bool) : Continuous (direction s) := by
  cases s
  · exact continuous_id
  · exact unitInterval.continuous_symm

def capPoint (s : Bool) (x : disk.{u} (n+1)) :=
  direction s (DiskModel.split n x).2

def IsCap (s : Bool) (p : Maps (RimSource q j) (Source q j)) : Prop :=
  ∀ (x : rim.{u} (n+1)) y,
    p.map ((prodSmash q (point _ j) (Z := disk.{u} (n+1)) (rim (n+1))).pair (x,y)) =
      if capPoint s x.val = 1 then
        (sphere (F q (point _ j)) n).pair ((DiskModel.split n x.val).1,y)
      else DiskModel.base (Source q j)

def reflectIf (s : Bool) (D : DiskModel.Pointed.{u}) :
    Maps D.suspend D.suspend := if s then mirror D else ident D.suspend

lemma reflectIf_lat (s : Bool) (D : DiskModel.Pointed.{u}) (t : I) (z : D.total) :
    (reflectIf s D).map (D.latitude (t,z)) = D.latitude (direction s t,z) := by
  cases s <;> rfl

lemma capTrack (M : Skeleton.ChartModel q j) (s : Bool)
    (p : Maps (RimSource q j) (Source q j)) (hp : IsCap s p) :
    Track (comp (reflectIf s (Source q j)) M.model.toMap)
      (comp (up p) (boundary (v q (n+1) (point _ j)))) := by
  let Y := F q (point _ j)
  let T := Source q j
  let A := Skeleton.fullProduct q j
  let B := prodSmash q (point _ j) (Z := disk.{u} (n+1)) (rim (n+1))
  let d := DiskModel.split.{u} n
  let k : C(I × disk.{u} (n+1) × Y.total,T.suspend.total) :=
    ⟨fun z => T.latitude (unitInterval.symm z.1 * capPoint s z.2.1,
      (sphere Y n).pair ((d z.2.1).1,z.2.2)),
      T.latitude.continuous.comp (((unitInterval.continuous_symm.comp continuous_fst).mul
        ((directionContinuous s).comp (d.continuous.comp continuous_snd.fst).snd)).prodMk
          ((sphere Y n).pair.continuous.comp
            ((d.continuous.comp continuous_snd.fst).fst.prodMk continuous_snd.snd)))⟩
  obtain ⟨a,ha,ea⟩ := A.family (DiskModel.base T.suspend) k (fun _ _ h => h.elim)
    (fun t x => (congrArg (fun z => T.latitude (unitInterval.symm t * capPoint s x,z))
      ((sphere Y n).right _)).trans (axis _ _ _))
  have val (t : I) (x : disk.{u} (n+1)) (y : Y.total) :
      a (t,A.pair (x,y)) = T.latitude (unitInterval.symm t * capPoint s x,
        (sphere Y n).pair ((d x).1,y)) := ea _ _ _
  refine boundaryOfPath _ _ _ a ?_ ?_ ha ?_ ?_
  · intro z
    rcases A.cover z with rfl|⟨x,y,rfl⟩
    · exact (ha _).trans ((comp _ _).based _).symm
    change _ = (reflectIf s T).map (M.model.toMap.map ((incl _).map _))
    rw [val,unitInterval.symm_zero,one_mul,M.model.onIncl,M.value]
    exact (reflectIf_lat s T (d x).2 ((sphere Y n).pair ((d x).1,y))).symm
  · intro z
    rcases A.cover z with rfl|⟨x,y,rfl⟩
    · exact ha _
    rw [val,unitInterval.symm_one,zero_mul,lat0]
  · intro t z
    rcases B.cover z with rfl|⟨x,y,rfl⟩
    · unfold DiskModel.base
      erw [MapRel.based,p.based,axis]
      exact ha _
    have ev : (v q (n+1) (point _ j)).map (B.pair (x,y)) = A.pair (x.val,y) := by
      let : CompactSpace ↥(Set.univ : Set (disk.{u} (n+1))) :=
        isCompact_iff_compactSpace.mp isCompact_univ
      exact prodCone _ _ _ x y
    rw [ev,val,hp]
    split
    · rename_i ht
      rw [ht,mul_one]
    · rename_i ht
      rw [axis]
      rcases (split_rim _ _).mp x.property with h|h
      · exact (congrArg (fun z => T.latitude (unitInterval.symm t * capPoint s x.val,z))
          ((sphere Y n).left _ h y)).trans (axis _ _ _)
      have hz : capPoint s x.val = 0 := by
        unfold capPoint direction at *
        rcases h with h|h <;> cases s <;> simp_all only [ite_false,ite_true,
          unitInterval.symm_zero,unitInterval.symm_one,Bool.false_eq_true,not_true_eq_false]
      rw [hz,mul_zero,lat0]
  · intro t z
    exact (congrArg (reflectIf s T).map (M.model.onCyl t z)).trans ((reflectIf s T).based _)

end Caps

namespace Endpoints
open HomologicalComplex P202Specs.RelativeSingularChains
open JointTopology.Incidence JointTopology.Incidence.Splitting
open JointTopology.Homotopy.HAttachBoundary JointTopology.Homotopy.HLayer
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open P202Specs.CellularChains (pairConnecting pairConnecting_eq referenceDiskPair)
set_option backward.isDefEq.respectTransparency false
abbrev Pt := JointTopology.Homotopy.HAttachBoundary.pt.{u}
local notation "IntPair" => referenceDiskPair 1
abbrev ends₂ := JointTopology.Homotopy.HAttachBoundary.ends

variable {X : TopCat.{u}} [CWStructure X] {r : ℕ} {j : CellAt X 1}
  (N : Normalization (m := 0) j.val r)

def label (i : Fin r) := ends₂.symm (N.D.param i (origin 0))

lemma label_inj : Function.Injective (label N) := by
  intro i k h
  by_contra ne
  exact Set.disjoint_left.mp (N.D.disjoint ne) ⟨origin 0,rfl⟩
    ⟨origin 0,(ends₂.symm.injective h).symm⟩

lemma label_hit : Function.Surjective (label N) := by
  refine ((Fintype.bijective_iff_injective_and_card (label N)).mpr ?_).2
  exact ⟨label_inj N,by simpa using (N.endpoints rfl).1⟩

lemma noRest : IsEmpty (restPair.{u} N.D).sub := by
  constructor
  intro z
  obtain ⟨i,hi⟩ := label_hit N (ends₂.symm z.val.down)
  exact z.property (Set.mem_iUnion.mpr ⟨i,⟨0,by simp⟩,ends₂.symm.injective hi⟩)

lemma enter_eq (i : Fin r) : enter.{u} N.D i = endMap (label N i) := by
  ext x
  apply ULift.ext
  change N.D.param i x.down = ends₂ (label N i)
  unfold label
  rw [Equiv.apply_symm_apply]
  exact congrArg _ (Subtype.ext (by ext j; exact Fin.elim0 j))

lemma evalEnd (i : Fin 2) :
    ∃ R : absC (S.{u} 0) ⟶ absC Pt.{u}, ∀ k,
      K.map (endMap k) ≫ R = if k = i then 𝟙 _ else 0 := by
  obtain ⟨a,h0,h1⟩ := endpoint_projection.{u}
  let R : K.obj (S.{u} 0) ⟶ K.obj Pt.{u} := K.map (rimIso.{u} 0).inv ≫ a
  have e0 : K.map (endMap 0) ≫ R = 𝟙 _ := by
    unfold R
    rw [← Category.assoc,← Functor.map_comp]
    exact h0
  have e1 : K.map (endMap 1) ≫ R = 0 := by
    unfold R
    rw [← Category.assoc,← Functor.map_comp]
    exact h1
  fin_cases i
  · exact ⟨R,fun k => by fin_cases k <;> simp [e0,e1]⟩
  let f : S.{u} 0 ⟶ Pt.{u} := TopCat.ofHom (.const _ (ULift.up (origin 0)))
  have ef (k : Fin 2) : K.map (endMap k) ≫ K.map f = 𝟙 _ := by
    rw [← Functor.map_comp,show endMap k ≫ f = 𝟙 _ from by
      ext x
      exact ULift.ext (Subtype.ext (by ext t; exact Fin.elim0 t)),CategoryTheory.Functor.map_id]
  refine ⟨K.map f - R,fun k => ?_⟩
  rw [Preadditive.comp_sub,ef]
  fin_cases k <;> simp [e0,e1]

lemma endSum (ω : DiskOrientation.{u} 1) (η : Ori 1) (h : Ordinary.Matches η ω)
    (θ : Ori 0) (x : (absC Pt.{u}).cycles 0)
    (hx : (absC Pt).iCycles 0 x = insertChain (raiseChain 0 θ))
    (w : Fin r → ℤ) (hw : Signs N η (fun _ => θ) w) :
    homologyMap (K.map (rimIso 0).hom) 0 (edgeDelta (ω 1)) =
      ∑ i, w i • homologyMap (K.map (endMap (label N i))) 0 ((absC Pt).homologyπ 0 x) := by
  obtain ⟨_,b,y,v,he,eq⟩ := hw
  obtain ⟨a,ha,ea⟩ := Ordinary.diskBoundary ω h.2 b he
  rw [pairConnecting_eq _ _ _ _
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ IntPair)] at ea
  change homologyMap (K.map (rimIso 0).hom) 0 (edgeDelta (ω 1)) =
    (absC (S 0)).homologyπ 0 a at ea
  let _ := noRest N
  have hy : y = 0 := (ModuleCat.subsingleton_of_isZero
    (P202.SingularDegreeZero.emptyOrdinaryX ℤ ℤ (restPair N.D).sub 0)).elim _ _
  rw [hy,map_zero,add_zero] at eq
  let A := K.obj (S.{u} 0)
  have e : a = (∑ i, w i • cyclesMap (K.map (endMap (label N i))) 0 x) + (K.obj (S.{u} 0)).toCycles 1 0 v := by
    apply (ModuleCat.mono_iff_injective (A.iCycles 0)).mp inferInstance
    rw [map_add,map_sum,← ModuleCat.comp_apply _ (A.iCycles 0),toCycles_i]
    refine (ha.trans eq).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [enter_eq,map_zsmul,← ModuleCat.comp_apply (cyclesMap (K.map (endMap (label N i))) 0),cyclesMap_i,ModuleCat.comp_apply ((K.obj Pt).iCycles 0),hx]
    rfl
  erw [ea,e,map_add,map_sum,← ModuleCat.comp_apply _ (A.homologyπ 0),toCycles_comp_homologyπ]
  refine (add_zero _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_zsmul,← ModuleCat.comp_apply,← homologyπ_naturality,ModuleCat.comp_apply]

lemma extract (w : Fin r → ℤ) (t : ℤ) (x : (absC Pt.{u}).homology 0)
    (f : (absC Pt.{u}).homology 0 ≃ₗ[ℤ] ℤ) (hx : f x = 1)
    (eq : homologyMap (K.map (rimIso 0).hom) 0 (t • (edgeH 0 x - edgeH 1 x)) =
      ∑ i, w i • homologyMap (K.map (endMap (label N i))) 0 x) (i : Fin r) :
    w i = if label N i = 0 then t else -t := by
  obtain ⟨R,hR⟩ := evalEnd.{u} (label N i)
  let U := homologyMap R 0
  have ev (k : Fin 2) : U (homologyMap (K.map (endMap k)) 0 x) =
      if k = label N i then x else 0 := by
    unfold U
    erw [← ModuleCat.comp_apply,← homologyMap_comp,hR]
    split
    · rw [homologyMap_id]; rfl
    · rw [homologyMap_zero]; rfl
  have ee (k : Fin 2) : homologyMap (K.map (rimIso 0).hom) 0 (edgeH k x) =
      homologyMap (K.map (endMap k)) 0 x := by
    unfold edgeH edgeEnd
    erw [← ModuleCat.comp_apply,← homologyMap_comp,← Functor.map_comp,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
  have hs : (∑ k, w k • U (homologyMap (K.map (endMap (label N k))) 0 x)) =
      w i • x := by
    rw [Finset.sum_eq_single i]
    · rw [ev,ite_eq_left rfl]
    · intro k _ ne
      rw [ev,ite_eq_right (fun he => ne (label_inj N he)),zsmul_zero]
    · simp
  have h := congrArg U eq
  erw [map_zsmul,map_sub,ee,ee,map_zsmul,map_sub,ev,ev,map_sum] at h
  simp only [map_zsmul] at h
  erw [hs] at h
  generalize label N i = k at h ⊢
  fin_cases k
  · simp only [Fin.zero_eta,ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),sub_zero] at h
    have e := congrArg f h
    simp [map_zsmul,hx] at e ⊢
    exact e.symm
  · have e := congrArg f h
    simp [map_zsmul,hx] at e ⊢
    exact e.symm

def OrientationSign (η : Ori 1) (θ : Ori 0) (t : ℤ) : Prop :=
  ∀ {X : TopCat.{u}} [CWStructure X] {j : CellAt X 1} {r} (N : Normalization (m := 0) j.val r)
    (w : Fin r → ℤ), Signs N η (fun _ => θ) w →
    ∀ i, w i = if label N i = 0 then t else -t

lemma orientation (η : Ori 1) (θ : Ori 0) (hη : Fundamental 1 η) (hθ : Fundamental 0 θ) :
    ∃ t, (t = 1 ∨ t = -1) ∧ OrientationSign.{u} η θ t := by
  obtain ⟨ω,hω⟩ := PinchHomology.chooseOrientation.{u} 1 η hη
  obtain ⟨x,f,hx,hf⟩ := pt_primitive.{u} θ hθ
  obtain ⟨t,ht,he⟩ := edge_formula (ω 1) ω.symm (ω.symm_apply_apply 1) _ f hf
  refine ⟨t,ht,?_⟩
  intro X cw j r N w hw i
  have eq := endSum N ω η hω θ x hx w hw
  rw [he] at eq
  exact extract N w t _ f hf eq i

abbrev height (x : Sphere 1) := (DiskModel.split.{u} 0 (NormalDisk.edge x).val).2

lemma height_end (x : Sphere 1) : height.{u} x = 0 ∨ height.{u} x = 1 := by
  rcases (split_rim 0 _).mp (NormalDisk.edge.{u} x).property with h|h
  · have eq := (rim_iff _ _).mp h
    rw [Subsingleton.elim (DiskModel.split 0 (NormalDisk.edge.{u} x).val).1.down.val (0 : EuclideanSpace ℝ (Fin 0)),norm_zero] at eq
    exact (zero_ne_one eq).elim
  exact h

lemma height_inj : Function.Injective height.{u} := by
  intro x y e
  have h : (NormalDisk.edge.{u} x).val = (NormalDisk.edge.{u} y).val :=
    (DiskModel.split 0).injective (Prod.ext (ULift.ext (Subtype.ext (by ext t; exact Fin.elim0 t))) e)
  have hh := congrArg (fun z : CellPages.disk.{u} 1 => z.down.val) h
  exact Subtype.ext hh

def face (i : Fin 2) : Bool := decide (height.{u} (ends₂ i) = 0)

lemma face_characterization (i : Fin 2) (x : Sphere 1) :
    capPoint (face.{u} i) (NormalDisk.edge.{u} x).val = 1 ↔ x = ends₂ i := by
  change direction (face.{u} i) (height.{u} x) = 1 ↔ _
  rw [← height_inj.{u}.eq_iff]
  rcases height_end.{u} (ends₂ i) with hi|hi <;>
    rcases height_end.{u} x with hx|hx <;> simp [face,direction,hi,hx]

lemma face_ne : face.{u} 0 ≠ face.{u} 1 := by
  intro e
  have h := (face_characterization.{u} 0 _).mpr rfl
  rw [e,face_characterization] at h
  exact (by decide : (0 : Fin 2) ≠ 1) (ends₂.injective h)

variable {V : TopCat.{u}} {q : C(V,X)} {O : Operations.{u}} {l : ℕ} {b : ℤ}
  {η : ∀ n, Ori n} {c : CellAt X 0} (E : NormalEntry O q l b η 0 j c)

lemma cap_of_pinch (i : Fin E.count) (p : Maps (RimSource q j) (Source q j))
    (h : IsPinch E i p) : IsCap (face.{u} (label E.A i)) p := by
  intro x y
  let u := Skeleton.sphereCoord 1 x
  have hx : x = NormalDisk.edge u := Subtype.ext (ULift.ext (Subtype.ext rfl))
  obtain ⟨k,hk⟩ := label_hit E.A (ends₂.symm u)
  have hu : E.A.D.param k (origin 0) = u := ends₂.symm.injective hk
  have e : x = NormalDisk.edge (E.A.D.param k (origin 0)) := hu.symm ▸ hx
  rw [e,pair_eq]
  have he : E.A.D.param k (origin 0) = ends₂ (label E.A i) ↔ k = i := by
    rw [← ends₂.symm.injective.eq_iff,Equiv.symm_apply_apply]
    exact (label_inj E.A).eq_iff
  simp only [face_characterization,he]
  split
  · rename_i eq
    subst k
    exact h.2.2 _ _
  · exact h.2.1 _ ‹_› _ _

lemma capClass (P : Precomposition O) (L : Cancellation O)
    (M : Skeleton.ChartModel q j) (i : Fin E.count) (p : Maps (RimSource q j) (Source q j))
    (h : IsPinch E i p) :
    atZero O (comp (up p) (boundary (v q 1 (point _ j)))) =
      if face.{u} (label E.A i) then -atZero O M.model.toMap else atZero O M.model.toMap := by
  refine (classTrack O (capTrack M _ p (cap_of_pinch E i p h))).symm.trans ?_
  cases face.{u} (label E.A i)
  · rfl
  · exact mirrorPost O P L _

lemma signRule {A : Type u} [AddCommGroup A] (x : A) (i : Fin 2)
    (t : ℤ) (ht : t = 1 ∨ t = -1) :
    (if face.{u} i then -x else x) =
      (if (if t = 1 then face.{u} 0 else !face.{u} 0) then
        -(if i = 0 then t else -t) else (if i = 0 then t else -t)) • x := by
  have hn := face_ne.{u}
  fin_cases i <;> rcases ht with rfl|rfl <;>
    cases h0 : face.{u} 0 <;> cases h1 : face.{u} 1 <;> simp_all

lemma interval (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (q : C(V,X)) (l : ℕ) (b : ℤ) (η : ∀ n, Ori n)
    (hη : ∀ n, Fundamental n (η n)) :
    ∃ s : Bool, ∀ (j : CellAt X 1) (c : CellAt X 0)
      (E : NormalEntry O q l b η 0 j c) (M : Skeleton.ChartModel q j), Unstaged E M s := by
  obtain ⟨t,ht,h⟩ := orientation.{u} (η 1) (η 0) (hη 1) (hη 0)
  refine ⟨if t = 1 then face.{u} 0 else !face.{u} 0,?_⟩
  intro j c E M i _ p hp
  rw [capClass E P L M i p hp,h E.A E.w E.signs i]
  exact signRule _ _ _ ht

end Endpoints

theorem positiveReduction (main :
    ∀ (O : Operations.{u}) (_P : Precomposition O) (_L : Cancellation O)
      {X V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)] (q : C(V,X))
      (l : ℕ) (b : ℤ), Spherical q l → ∀ η : ∀ n, Ori n,
      (∀ n, JointTopology.Homotopy.HLayer.Fundamental n (η n)) →
      ∀ n, 0 < n → ∃ s : Bool, ∀ (j : CellAt X (n+1)) (c : CellAt X n)
        (E : NormalEntry O q l b η n j c) (M : Skeleton.ChartModel q j), Unstaged E M s) :
    diskDegree.{u} := by
  apply reductionAtZero
  intro O P L X V cw fin q l b sq η hη M
  have aux (n : ℕ) : ∃ s : Bool, ∀ (j : CellAt X (n+1)) (c : CellAt X n)
      (E : NormalEntry O q l b η n j c), Unstaged E (M _ j) s := by
    cases n with
    | zero =>
      obtain ⟨s,h⟩ := Endpoints.interval O P L q l b η hη
      exact ⟨s,fun j c E => h j c E _⟩
    | succ n =>
      obtain ⟨s,h⟩ := main O P L q l b sq η hη _ (Nat.succ_pos n)
      exact ⟨s,fun j c E => h j c E _⟩
  choose s h using aux
  exact ⟨s,h⟩

namespace Positive
open HomologicalComplex P202Specs.RelativeSingularChains
open JointTopology.Incidence JointTopology.Incidence.Splitting
open JointTopology.Homotopy.HAttachBoundary JointTopology.Homotopy.HLayer
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open P202Specs.CellularChains (pairConnecting referenceDiskPair)
open P202.Topology.DiskCylinder (parametrization parametrization_boundary)
open P202.Homology.CellularDegrees.AttachingCalculation
open P202Specs.GoodPairQuotient
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def endTime (i : Fin 2) : I := if i = 0 then 1 else 0

def capDisk (n : ℕ) (i : Fin 2) (x : Disk n) :=
  (parametrization n).symm (x,endTime i)

lemma capBoundary (i : Fin 2) (x : Disk n) : ‖(capDisk n i x).val‖ = 1 := by
  apply (parametrization_boundary n _).mpr
  rw [capDisk,Homeomorph.apply_symm_apply]
  fin_cases i <;> simp [endTime]

def capParam (n : ℕ) (i : Fin 2) : C(Disk n,Sphere (n+1)) :=
  ⟨fun x => ⟨(capDisk n i x).val,by simpa using capBoundary i x⟩,
    ((parametrization n).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_val.subtype_mk _⟩

def coord (n : ℕ) : C(Sphere (n+1),Disk n × I) :=
  ⟨fun x => parametrization n (boundaryInclusion _ x),
    (parametrization n).continuous.comp (continuous_subtype_val.subtype_mk _)⟩

lemma coord_cap (i : Fin 2) (x : Disk n) : coord n (capParam n i x) = (x,endTime i) :=
  (parametrization n).apply_symm_apply _

lemma coord_inj (n : ℕ) : Function.Injective (coord n) :=
  fun _ _ h => by
    have he := congrArg Subtype.val ((parametrization n).injective h)
    exact Subtype.ext he

lemma endTime_inj : Function.Injective endTime := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [endTime]

lemma cap_inside (s : Sphere (n+1)) (h : ‖(coord n s).1.val‖ < 1) :
    ∃ i : Fin 2, (coord n s).2 = endTime i := by
  have hb : ‖(coord n s).1.val‖ = 1 ∨ (coord n s).2 = 0 ∨ (coord n s).2 = 1 :=
    (parametrization_boundary n (boundaryInclusion _ s)).mp (by simp [boundaryInclusion])
  rcases hb with hh|hh|hh
  · exact (h.ne hh).elim
  · exact ⟨1,hh⟩
  · exact ⟨0,hh⟩

lemma capOpen (n : ℕ) (i : Fin 2) :
    IsOpen (Set.range (capParam n i ∘ interiorInclusion n)) := by
  have eq : Set.range (capParam n i ∘ interiorInclusion n) =
      {s | ‖(coord n s).1.val‖ < 1} ∩
      ((fun s => (coord n s).2) ⁻¹' (endTime '' {j | j ≠ i}))ᶜ := by
    ext s
    constructor
    · rintro ⟨x,rfl⟩
      change ‖(coord n (capParam n i _)).1.val‖ < 1 ∧
        (coord n (capParam n i _)).2 ∉ endTime '' _
      rw [coord_cap]
      exact ⟨by change ‖x.val‖ < 1; simpa only [Metric.mem_ball,dist_zero_right] using x.property,fun ⟨j,hj,e⟩ => hj (endTime_inj e)⟩
    · rintro ⟨h,k⟩
      obtain ⟨j,hj⟩ := cap_inside s h
      have e : j = i := by
        by_contra ne
        exact k ⟨j,ne,hj.symm⟩
      subst j
      refine ⟨⟨(coord n s).1.val,by simpa using h⟩,coord_inj n ?_⟩
      rw [Function.comp_apply,coord_cap]
      exact Prod.ext rfl hj.symm
  rw [eq]
  exact (isOpen_lt (coord n).continuous.fst.subtype_val.norm continuous_const).inter
    ((((Set.toFinite _).image endTime).isClosed.preimage (coord n).continuous.snd).isOpen_compl)

def caps (n : ℕ) : Family (spherePair n) n 2 where
  param := capParam n
  embed i := ((capParam n i).continuous.isClosedEmbedding (by
    intro x y h
    have e := congrArg (coord n) h
    rw [coord_cap,coord_cap] at e
    exact congrArg Prod.fst e)).isEmbedding
  disjoint := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have h := congrArg (coord n) e
    erw [coord_cap,coord_cap] at h
    exact ne (endTime_inj (congrArg Prod.snd h.symm))
  inside _ := Set.disjoint_empty _
  opened := capOpen n

lemma rest_wall (s : Sphere (n+1)) (h : s ∈ (caps n).rest) : ‖(coord n s).1.val‖ = 1 := by
  have le : ‖(coord n s).1.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using (coord n s).1.property
  refine le.eq_or_lt.resolve_right fun lt => ?_
  obtain ⟨i,hi⟩ := cap_inside s lt
  apply h
  refine Set.mem_iUnion.mpr ⟨i,⟨(coord n s).1.val,by simpa using lt⟩,coord_inj n ?_⟩
  change coord n (capParam n i _) = _
  rw [coord_cap]
  exact Prod.ext rfl hi.symm

variable {m : ℕ} (D : Family (spherePair n) n m)
abbrev Q (n : ℕ) := referenceQuotient.{u} n
abbrev π (n : ℕ) := quotientPairMap (referenceDiskPair.{u} n)
def piece (i : Fin m) : referenceDiskPair n ⟶ restPair.{u} D :=
  ⟨enter (P := spherePair n) D i,fun x h => D.bd i x.down h⟩

structure Pinch (i : Fin m) (f : restPair.{u} D ⟶ Q n) : Prop where
  own : piece D i ≫ f = π n
  other : ∀ k, k ≠ i → ∀ x, (piece D k ≫ f).map x ∈ (Q n).subspace

lemma makePinch (b : (referenceDiskPair.{u} n).sub) (i : Fin m) :
    ∃ f : restPair.{u} D ⟶ Q n, Pinch D i f := by
  let o := (π n).map b.val
  have ho : o ∈ (Q n).subspace := ⟨b.val,b.property,rfl⟩
  let a : Fin m → C(Disk n × PUnit.{u+1},(Q.{u} n).space) := fun k =>
    if k = i then ⟨fun z => (π n).map (ULift.up z.1),
      (π n).map.hom.continuous.comp (continuous_uliftUp.comp continuous_fst)⟩
    else .const _ o
  have ha (k : Fin m) (x : Disk n) (hx : ‖x.val‖ = 1) (y : PUnit.{u+1}) : a k (x,y) = o := by
    unfold a
    split
    · exact Quotient.sound (Or.inr ⟨hx,b.property⟩)
    · rfl
  obtain ⟨g,hr,hg⟩ := paste D o a ha
  let f : restPair.{u} D ⟶ Q n :=
    ⟨TopCat.ofHom ⟨fun z => g (z.down,.unit),
      g.continuous.comp (continuous_uliftDown.prodMk continuous_const)⟩,
      fun x h => (hr x.down h .unit).symm ▸ ho⟩
  have e (k : Fin m) (x : (referenceDiskPair.{u} n).space) :
      (piece D k ≫ f).map x = a k (x.down,.unit) := hg k x.down .unit
  refine ⟨f,?_,?_⟩
  · apply PairMap.ext
    ext x
    rw [e]
    simp [a]
    rfl
  · intro k ne x
    rw [e]
    simpa [a,ne] using ho

def fundamental (ω : DiskOrientation.{u} (n+1)) :=
  homologyMap (K.map (rimIso n).hom) n
    (pairConnecting ℤ ℤ (referenceDiskPair (n+1)) n (ω 1))

def read (ω : DiskOrientation.{u} (n+1)) (f : restPair.{u} D ⟶ Q n) :=
  (H n).map f (homologyMap (projection K (restPair D)) n (fundamental ω))

lemma read_eq (ω : DiskOrientation.{u} (n+1)) (f : restPair.{u} D ⟶ Q n) :
    read D ω f = homologyMap (projection K (Q n)) n
      (homologyMap (K.map f.map) n (fundamental ω)) := by
  unfold read
  change homologyMap (relativeMap K f) n _ = _
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← homologyMap_comp,← homologyMap_comp,
    projection_map]

lemma generator (ω : DiskOrientation.{u} (n+1)) (hn : 0 < n) :
    ∃ e : ℤ ≃ₗ[ℤ] (K.obj (S.{u} n)).homology n, e 1 = fundamental ω := by
  let c := P202.Homology.CellularDegrees.ConnectingBridge.referenceDiskConnectingIso ℤ ℤ n hn
  let d := asIso (homologyMap (K.map (rimIso.{u} n).hom) (n : ℤ))
  exact ⟨ω.trans (c.toLinearEquiv.trans d.toLinearEquiv),rfl⟩

def Split (ω : ∀ k, DiskOrientation.{u} k) (s : Fin m → ℤ) : Prop :=
  ∀ f : restPair.{u} D ⟶ Q n, read D (ω (n+1)) f =
    ∑ i, s i • (H n).map (piece D i ≫ f) (ω n 1)

lemma splitExists (ω : ∀ k, DiskOrientation.{u} k) (hn : 0 < n) :
    ∃ s : Fin m → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧ Split D ω s := by
  let : T2Space (spherePair n).space := inferInstanceAs (T2Space (Sphere (n+1)))
  obtain ⟨s,o,hs,he⟩ := D.signed_sum hn (.inl rfl)
  obtain ⟨e,hi,hd,eq⟩ := Family.raiseSigns.{u} D s o he
  let P := upPair.{u} (spherePair n)
  let h : P ⟶ restPair.{u} D := ⟨𝟙 _,fun _ k => hi k⟩
  let _ : IsEmpty P.sub := ⟨fun x => x.property⟩
  let _ : IsIso (projection K P) := P202.Homology.emptySubspace_projection_isIso ℤ ℤ P
  let d := asIso (homologyMap (projection K P) (n : ℤ))
  obtain ⟨u,hu⟩ := generator (ω (n+1)) hn
  let z := d.hom (u 1)
  obtain ⟨t,ht,et⟩ := change_orientation (u.trans (d.toLinearEquiv.trans e)).symm
    (ω n).symm (e z) (ω n 1) ((u.trans (d.toLinearEquiv.trans e)).symm_apply_apply 1)
    ((ω n).symm_apply_apply 1)
  refine ⟨fun i => s i * t,fun i =>
    Int.isUnit_iff.mp ((Int.isUnit_iff.mpr (hs i)).mul (Int.isUnit_iff.mpr ht)),?_⟩
  intro f
  have hsum : (H n).map h z = ∑ i, s i • (H n).map (piece D i) (e z) := eq z
  have ev : (H n).map h z =
      homologyMap (projection K (restPair D)) n (fundamental (ω (n+1))) := by
    change homologyMap (relativeMap K h) n (homologyMap (projection K P) n (u 1)) = _
    rw [← ModuleCat.comp_apply,← homologyMap_comp,projection_map]
    change homologyMap (K.map (𝟙 P.space) ≫ _) n (u 1) = _
    rw [K.map_id,Category.id_comp,hu]
    rfl
  unfold read
  rw [← ev,hsum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,← et,map_zsmul,mul_smul]

def both (n : ℕ) : restPair.{u} (caps n) ⟶ Q n :=
  ⟨TopCat.ofHom ⟨fun z => (π n).map (ULift.up (coord n z.down).1),
    (π n).map.hom.continuous.comp (continuous_uliftUp.comp
      ((coord n).continuous.comp continuous_uliftDown).fst)⟩,
    fun x h => (π n).mapsTo (show (ULift.up (coord n x.down).1) ∈
      (referenceDiskPair.{u} n).subspace from rest_wall _ h)⟩

lemma both_piece (i : Fin 2) :
    piece (caps n) i ≫ both.{u} n = π n := by
  apply PairMap.ext
  ext x
  change (π n).map (ULift.up (coord n (capParam n i x.down)).1) = _
  rw [coord_cap]
  rfl

lemma read_both (ω : DiskOrientation.{u} (n+1)) :
    read (caps n) ω (both n) = 0 := by
  let A := referenceDiskPair.{u} (n+1)
  let g : A.space ⟶ (Q.{u} n).space := TopCat.ofHom
    ⟨fun x => (π n).map (DiskModel.split.{u} n x).1,
      (π n).map.hom.continuous.comp (DiskModel.split n).continuous.fst⟩
  have eq : (rimIso.{u} n).hom ≫ (both n).map = A.inclusion ≫ g := rfl
  have zero : pairConnecting ℤ ℤ A n ≫ homologyMap (K.map A.inclusion) (n : ℤ) = 0 := by
    rw [P202Specs.CellularChains.pairConnecting_eq ℤ ℤ A n
      (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ A)]
    exact (pairExact A).δ_comp ((n+1 : ℕ) : ℤ) n (by simp)
  have hz : pairConnecting ℤ ℤ A n ≫ homologyMap (K.map (rimIso n).hom) (n : ℤ) ≫
      homologyMap (K.map (both n).map) (n : ℤ) = 0 := by
    rw [← homologyMap_comp,← Functor.map_comp,eq,Functor.map_comp,homologyMap_comp,
      ← Category.assoc,zero,Limits.zero_comp]
  have hv := DFunLike.congr_fun (congrArg (fun f => ModuleCat.Hom.hom f) hz) (ω 1)
  rw [read_eq]
  exact (congrArg (homologyMap (projection K (Q n)) (n : ℤ)) hv).trans (map_zero _)

lemma cancelSigns {A : Type u} [AddCommGroup A] [Module ℤ A]
    (d : ℤ ≃ₗ[ℤ] A) (i j : ℤ) (h : 0 = i • d 1 + j • d 1) : j = -i := by
  have he := congrArg d.symm h
  simp [map_zsmul] at he
  omega

lemma opposite (b : (referenceDiskPair.{u} n).sub) (ω : ∀ k, DiskOrientation.{u} k)
    (s : Fin 2 → ℤ) (hs : Split (caps n) ω s) : s 1 = -s 0 := by
  have h := hs (both n)
  erw [read_both,Fin.sum_univ_two,both_piece,both_piece] at h
  let e := diskQuotientRelativeIso ℤ ℤ n b
  let d := (ω n).trans e.toLinearEquiv
  have h' : (0 : ↥(relativeHomology ℤ ℤ (Q n) (n : ℤ))) =
      s 0 • d 1 + s 1 • d 1 := h
  exact cancelSigns d _ _ h'

lemma splitRead (ω : ∀ k, DiskOrientation.{u} k) (s : Fin m → ℤ) (hs : Split D ω s)
    (η : Ori n) (h : Ordinary.Matches η (ω n))
    (i : Fin m) (f : restPair.{u} D ⟶ Q n) (hf : Pinch D i f) :
    read D (ω (n+1)) f = s i • (H n).map (π n) (ω n 1) := by
  rw [hs,Finset.sum_eq_single i]
  · rw [hf.own]
  · intro k _ ne
    exact (congrArg (s k • ·) (PinchHomology.subspace_zero _ (hf.other k ne) h.2)).trans
      (zsmul_zero (α := ↥((H n).obj (Q n))) _)
  · simp

lemma sameAction {r : ℕ} (D' : Family (spherePair n) n r)
    (b : (referenceDiskPair.{u} n).sub) (hn : 0 < n) (ω : DiskOrientation.{u} (n+1))
    (f : restPair.{u} D ⟶ Q n) (g : restPair.{u} D' ⟶ Q n)
    (eq : read D ω f = read D' ω g) :
    homologyMap (K.map f.map) (n : ℤ) = homologyMap (K.map g.map) (n : ℤ) := by
  rw [read_eq,read_eq] at eq
  let P := referenceQuotientProjectionIso ℤ ℤ n hn b
  have e : homologyMap (K.map f.map) (n : ℤ) (fundamental ω) =
      homologyMap (K.map g.map) (n : ℤ) (fundamental ω) :=
    (ModuleCat.mono_iff_injective P.hom).mp inferInstance eq
  obtain ⟨u,hu⟩ := generator ω hn
  ext x
  obtain ⟨k,rfl⟩ := u.surjective x
  have hk : u k = k • fundamental ω := by rw [← hu,← map_zsmul]; simp
  erw [hk,map_zsmul,map_zsmul,e]

  rfl

def lower (i : Fin 2) : Bool := decide (i = 1)

lemma signChoice (s : Fin 2 → ℤ) (h : s 0 = 1 ∨ s 0 = -1) (e : s 1 = -s 0)
    (w : ℤ) (hw : w = 1 ∨ w = -1) :
    ∃ i, s i = w ∧ (if decide (s 0 = -1) then -w else w) =
      (if lower i then (-1 : ℤ) else 1) := by
  rcases h with h|h <;> rcases hw with rfl|rfl
  · exact ⟨0,h,by simp [lower,h]⟩
  · exact ⟨1,by simp [e,h],by simp [lower,h]⟩
  · exact ⟨1,by simp [e,h],by simp [lower,h]⟩
  · exact ⟨0,h,by simp [lower,h]⟩

theorem viaComparison (compare :
    ∀ (O : Operations.{u}) {X V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
      (q : C(V,X)) (l : ℕ) (b : ℤ) (η : ∀ n, Ori n)
      (n : ℕ), 0 < n → DiskOrientation.{u} (n+1) → ∀ (j : CellAt X (n+1)) (c : CellAt X n)
      (E : NormalEntry O q l b η n j c) (i : Fin E.count)
      (p : Maps (RimSource q j) (Source q j)), IsPinch E i p →
      ∀ (k : Fin 2) (f : restPair.{u} E.A.D ⟶ Q n)
        (g : restPair.{u} (caps n) ⟶ Q n), Pinch E.A.D i f → Pinch (caps n) k g →
      homologyMap (K.map f.map) (n : ℤ) = homologyMap (K.map g.map) (n : ℤ) →
      ∃ p', IsCap (lower k) (q := q) (j := j) p' ∧
      Track (comp (up p) (boundary (v q (n+1) (point _ j))))
        (comp (up p') (boundary (v q (n+1) (point _ j))))) :
    diskDegree.{u} := by
  apply positiveReduction
  intro O P L X V cw fin q l b sq η hη n hn
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,hx⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let a : (referenceDiskPair.{u} n).sub :=
    ⟨ULift.up ⟨x,Metric.sphere_subset_closedBall hx⟩,by
      change ‖x‖ = 1
      simpa only [Metric.mem_sphere,dist_zero_right] using hx⟩
  choose ω h using fun m => PinchHomology.chooseOrientation.{u} m (η m) (hη m)
  obtain ⟨s,hs,he⟩ := splitExists (caps n) ω hn
  refine ⟨decide (s 0 = -1),?_⟩
  intro j c E M i _ p hp
  obtain ⟨k,hk,hw⟩ := signChoice s (hs 0) (opposite a ω s he) (E.w i) (E.signs.1 i)
  obtain ⟨f,hf⟩ := makePinch E.A.D a i
  obtain ⟨g,hg⟩ := makePinch (caps n) a k
  have eq : read E.A.D (ω (n+1)) f = read (caps n) (ω (n+1)) g := by
    rw [splitRead (caps n) ω s he (η n) (h n) k g hg,hk]
    exact PinchHomology.localCoefficient j E.A i f (π n) hf.own hf.other ω η h E.w E.signs
  obtain ⟨p',hp',tr⟩ := compare O q l b η n hn (ω (n+1)) j c E i p hp k f g hf hg
    (sameAction _ _ a hn _ _ _ eq)
  rw [classTrack O tr,← classTrack O (capTrack M _ p' hp'),hw]
  have aux {A : Type u} [AddCommGroup A] (x : A) (t : Bool) :
      (if t then (-1 : ℤ) else 1) • x = if t then -x else x := by cases t <;> simp
  erw [aux]
  cases lower k
  · rfl
  · exact mirrorPost O P L _


open P202.Homology.CellularDegrees.Geometry
variable (Y : DiskModel.Pointed.{u})

def Evaluates (a : C((Q.{u} n).space × Y.total,(stage Y n).total)) :=
  ∀ (x : disk.{u} n) y, a ((π n).map x,y) = (sphere Y n).pair (x,y)

lemma evaluate (hn : 0 < n) :
    ∃ a : C((Q.{u} n).space × Y.total,(stage Y n).total), Evaluates Y a := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,hx⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let e := referenceDiskQuotientSphereHomeomorph.{u} n ⟨x,hx⟩
  let : T2Space (Q.{u} n).space := e.isEmbedding.t2Space
  let p : C(disk.{u} n,(Q.{u} n).space) := (π n).map.hom
  let f : C(disk.{u} n × Y.total,(Q.{u} n).space × Y.total) :=
    ⟨Prod.map p id,p.continuous.prodMap continuous_id⟩
  have hf : Topology.IsQuotientMap f :=
    (p.continuous.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
      f.continuous (by
        rintro ⟨z,y⟩
        obtain ⟨w,rfl⟩ := Quotient.exists_rep z
        exact ⟨(w,y),rfl⟩)
  have hv : Function.FactorsThrough (sphere Y n).pair f := by
    rintro ⟨w,y⟩ ⟨w',y'⟩ h
    have he : y = y' := congrArg Prod.snd h
    subst y'
    have hh : w = w' ∨ (‖vec w‖ = 1 ∧ ‖vec w'‖ = 1) :=
      Quotient.exact (show (π n).map w = (π n).map w' from congrArg Prod.fst h)
    rcases hh with rfl|⟨a,b⟩
    · rfl
    exact ((sphere Y n).left w ((rim_iff _ _).mpr a) y).trans
      ((sphere Y n).left w' ((rim_iff _ _).mpr b) y).symm
  exact ⟨hf.lift _ hv,fun w y => DFunLike.congr_fun (hf.lift_comp _ hv) (w,y)⟩

variable {Y} {a : C((Q.{u} n).space × Y.total,(stage Y n).total)}

lemma Evaluates.left (ha : Evaluates Y a) (z : (Q.{u} n).space) (hz : z ∈ (Q n).subspace)
    (y : Y.total) : a (z,y) = base (stage Y n) := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact (ha x y).trans ((sphere Y n).left x ((rim_iff _ _).mpr hx) y)

lemma Evaluates.right (ha : Evaluates Y a) (z : (Q.{u} n).space) :
    a (z,base Y) = base (stage Y n) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  exact (ha x _).trans ((sphere Y n).right _)

variable {X V : TopCat.{u}} [CWStructure X] {q : C(V,X)} {j : CellAt X (n+1)}
  {O : Operations.{u}} {l : ℕ} {b : ℤ} {η : ∀ n, Ori n} {c : CellAt X n}
  (E : NormalEntry O q l b η n j c)
  {A : C((Q.{u} n).space × (F q (point _ j)).total,(Source q j).total)}

def Realizes (q : C(V,X)) (j : CellAt X (n+1))
    (A : C((Q.{u} n).space × (F q (point _ j)).total,(Source q j).total))
    (f : S.{u} n ⟶ (Q n).space) (p : Maps (RimSource q j) (Source q j)) :=
  ∀ (s : Sphere (n+1)) y,
    p.map ((pair q (point _ j) (edge s)).map y) = A (f (ULift.up s),y)

lemma realizesPinch (hA : Evaluates (F q (point _ j)) A) (i : Fin E.count)
    (p : Maps (RimSource q j) (Source q j)) (hp : IsPinch E i p)
    (f : restPair.{u} E.A.D ⟶ Q n) (hf : Pinch E.A.D i f) :
    Realizes q j A f.map p := by
  intro s y
  rcases alternatives E.A.D s with h|⟨k,x,rfl⟩
  · exact (hp.1 _ h y).trans (hA.left _ (f.mapsTo h) y).symm
  by_cases h : k = i
  · subst k
    rw [hp.2.2]
    change _ = A ((piece E.A.D i ≫ f).map (ULift.up x),y)
    rw [hf.own]
    exact (hA _ _).symm
  exact (hp.2.1 k h x y).trans (hA.left _ (hf.other k h (ULift.up x)) y).symm

lemma cap_test (k i : Fin 2) (x : Disk n) :
    capPoint (lower k) (edge (capParam n i x)).val = (1 : I) ↔ i = k := by
  change direction (lower k) (coord n (capParam n i x)).2 = 1 ↔ _
  rw [coord_cap]
  fin_cases k <;> fin_cases i <;> simp [direction,lower,endTime]

lemma realizesCap (hA : Evaluates (F q (point _ j)) A) (k : Fin 2)
    (g : restPair.{u} (caps n) ⟶ Q n) (hg : Pinch (caps n) k g) :
    ∃ p : Maps (RimSource q j) (Source q j), Realizes q j A g.map p ∧ IsCap (lower k) p := by
  let Y := F q (point _ j)
  let W := Source q j
  let d := prodSmash q (point _ j) (Z := disk.{u} (n+1)) (rim (n+1))
  let m : C(↥(rim.{u} (n+1)) × Y.total,W.total) :=
    ⟨fun z => A (g.map (ULift.up (Skeleton.sphereCoord _ z.1)),z.2),
      A.continuous.comp ((g.map.hom.continuous.comp (continuous_uliftUp.comp
        ((Skeleton.sphereCoord _).continuous.comp continuous_fst))).prodMk continuous_snd)⟩
  obtain ⟨p,hp,ep⟩ := d.extend (base W) m (fun _ h => h.elim) (fun _ => hA.right _)
  refine ⟨⟨p,fun _ => Subsingleton.elim _ _,fun _ => hp,fun _ h => h.elim⟩,?_,?_⟩
  · intro s z
    exact (congrArg p (pair_eq q _ (edge s) z).symm).trans (ep _ _)
  intro x y
  have hx : x = edge (Skeleton.sphereCoord _ x) := rfl
  generalize Skeleton.sphereCoord _ x = s at hx
  subst x
  change p (d.pair _) = _
  rw [ep]
  change A (g.map (ULift.up s),y) = _
  rcases alternatives (caps n) s with h|⟨i,x,rfl⟩
  · rw [hA.left _ (g.mapsTo h)]
    split
    · exact ((sphere Y n).left _ ((rim_iff _ _).mpr (rest_wall s h)) y).symm
    · rfl
  change A ((piece (caps n) i ≫ g).map (ULift.up x),y) =
    if capPoint (lower k) (edge (capParam n i x)).val = 1 then _ else _
  rw [if_congr (cap_test k i x) rfl rfl]
  split
  · rename_i e
    subst i
    rw [hg.own,hA]
    change _ = (sphere Y n).pair (ULift.up (coord n (capParam n k x)).1,y)
    rw [coord_cap]
  · exact hA.left _ (hg.other i ‹_› _) _

theorem viaSphere (compare :
    ∀ {X V : TopCat.{u}} [CWStructure X] (q : C(V,X)) (n : ℕ), 0 < n → DiskOrientation.{u} (n+1) →
      ∀ (j : CellAt X (n+1))
        (A : C((Q.{u} n).space × (F q (point _ j)).total,(Source q j).total)),
        Evaluates (F q (point _ j)) A →
        ∀ (f g : S.{u} n ⟶ (Q n).space) (p p' : Maps (RimSource q j) (Source q j)),
        Realizes q j A f p → Realizes q j A g p' →
        homologyMap (K.map f) (n : ℤ) = homologyMap (K.map g) (n : ℤ) →
        Track (comp (up p) (boundary (v q (n+1) (point _ j))))
          (comp (up p') (boundary (v q (n+1) (point _ j))))) :
    diskDegree.{u} := by
  apply viaComparison
  intro O X V cw fin q l b η n hn ω j c E i p hp k f g hf hg eq
  obtain ⟨A,hA⟩ := evaluate (F q (point _ j)) hn
  obtain ⟨p',hr,hc⟩ := realizesCap (q := q) (j := j) hA k g hg
  exact ⟨p',hc,compare q n hn ω j A hA f.map g.map p p'
    (realizesPinch E hA i p hp f hf) hr eq⟩
open JointTopology.Homotopy
open P202.Homology.CellularDegrees.ConnectingBridge
namespace Radial

abbrev Ball (n : ℕ) := disk.{u} (n+1)
set_option synthInstance.maxHeartbeats 150000 in
def ray (n : ℕ) : C(I × S.{u} n,Ball.{u} n) :=
  ⟨fun p => ULift.up (radialPoint (boundaryInclusion _ p.2.down) p.1),
    continuous_uliftUp.comp (((continuous_subtype_val.comp continuous_fst).smul
      (continuous_uliftDown.comp continuous_snd).subtype_val).subtype_mk _)⟩

lemma norm_ray (t : I) (x : S.{u} n) : ‖vec (ray n (t,x))‖ = (t : ℝ) := by
  change ‖(t : ℝ) • x.down.val‖ = _
  simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]

lemma ray_zero (x : S.{u} n) : ray n (0,x) = ULift.up (origin _) := by
  apply ULift.ext
  apply Subtype.ext
  change (0 : I).val • x.down.val = 0
  simp

lemma ray_one (x : S.{u} n) : ray n (1,x) = ULift.up (boundaryInclusion _ x.down) := by
  apply ULift.ext
  apply Subtype.ext
  change (1 : I).val • x.down.val = _
  simp [boundaryInclusion]

lemma ray_eq {t s : I} {x y : S.{u} n} (e : ray n (t,x) = ray n (s,y)) :
    t = s ∧ (t = 0 ∨ x = y) := by
  have h : t = s := Subtype.ext (by rw [← norm_ray t x,← norm_ray s y,e])
  subst s
  refine ⟨rfl,or_iff_not_imp_left.mpr fun ht => ?_⟩
  have ht' : t.val ≠ 0 := fun he => ht (Subtype.ext he)
  exact ULift.ext (Subtype.ext (smul_right_injective _ ht' (congrArg vec e)))

def seed (n : ℕ) : S.{u} n := by
  have h : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  exact ULift.up (⟨h.choose,h.choose_spec⟩ : Sphere (n+1))

lemma onto (n : ℕ) : Function.Surjective (ray.{u} n) := by
  intro x
  by_cases h : vec x = 0
  · exact ⟨(0,seed n),(ray_zero _).trans (ULift.ext (Subtype.ext h.symm))⟩
  let t : I := ⟨‖vec x‖,norm_nonneg _,by simpa only [Metric.mem_closedBall,dist_zero_right] using x.down.property⟩
  have hn := norm_ne_zero_iff.mpr h
  let y : S.{u} n := ULift.up ⟨‖vec x‖⁻¹ • vec x,by
    simp [norm_smul,inv_mul_cancel₀ hn]⟩
  exact ⟨(t,y),ULift.ext (Subtype.ext (smul_inv_smul₀ hn (vec x)))⟩

local instance sc (n : ℕ) : CompactSpace (S.{u} n) := by
  let : CompactSpace ↥(Sphere (n+1)) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact inferInstanceAs (CompactSpace (ULift.{u} ↥(Sphere (n+1))))

lemma quotientRay (n : ℕ) : Topology.IsQuotientMap (ray.{u} n) :=
  (ray n).continuous.isProperMap.isClosedMap.isQuotientMap (ray n).continuous (onto n)

abbrev RadialPair (n : ℕ) := referenceDiskPair.{u} (n+1)
abbrev T (n : ℕ) := Q.{u} (n+1)

def north (n : ℕ) : (RadialPair.{u} n).sub :=
  ⟨ray n (1,seed n),norm_ray _ _⟩

lemma edgeRay (x : (RadialPair.{u} n).sub) :
    ray n (1,(rimIso n).hom x) = x.val := ray_one _

lemma extendRay (f : S.{u} n ⟶ S n) :
    ∃ a : RadialPair.{u} n ⟶ RadialPair n, (∀ t x, a.map (ray n (t,x)) = ray n (t,f x)) ∧
      a.restrict ≫ (rimIso n).hom = (rimIso n).hom ≫ f := by
  let k : C(I × S.{u} n,Ball.{u} n) := (ray n).comp
    ⟨Prod.map id f,continuous_id.prodMap f.hom.continuous⟩
  have hf : Function.FactorsThrough k (ray n) := by
    rintro ⟨t,x⟩ ⟨s,y⟩ e
    obtain ⟨rfl,h⟩ := ray_eq e
    rcases h with rfl|rfl
    · exact (ray_zero _).trans (ray_zero _).symm
    · rfl
  let g := (quotientRay n).lift k hf
  have hg (t : I) (x : S.{u} n) : g (ray n (t,x)) = ray n (t,f x) :=
    DFunLike.congr_fun ((quotientRay n).lift_comp k hf) (t,x)
  have he (x : (RadialPair.{u} n).sub) : g x.val = ray n (1,f ((rimIso n).hom x)) :=
    (congrArg g (edgeRay x).symm).trans (hg _ _)
  refine ⟨⟨TopCat.ofHom g,fun x h => ?_⟩,hg,?_⟩
  · change ‖vec (g x)‖ = 1
    rw [he ⟨x,h⟩,norm_ray]; rfl
  · ext x
    have e := (he x).trans (ray_one _)
    exact ULift.ext (Subtype.ext (congrArg vec e))

def inducedQuot (a : RadialPair.{u} n ⟶ RadialPair n) : T.{u} n ⟶ T n :=
  let h : ∀ x y, (collapseSetoid (RadialPair n)).r x y →
      (π (n+1)).map (a.map x) = (π (n+1)).map (a.map y) := by
    rintro x y (rfl|⟨hx,hy⟩)
    · rfl
    exact Quotient.sound (.inr ⟨a.mapsTo hx,a.mapsTo hy⟩)
  ⟨TopCat.ofHom ⟨Quotient.lift _ h,continuous_quot_lift _
    ((π (n+1)).map.hom.continuous.comp a.map.hom.continuous)⟩,by
    rintro _ ⟨x,hx,rfl⟩
    exact (π _).mapsTo (a.mapsTo hx)⟩

abbrev Habs (n : ℕ) := P202Specs.SingularChains.homologyFunctor.{0,0,u} ℤ ℤ (n : ℤ)

lemma relative_eq (hn : 0 < n) (f g : S.{u} n ⟶ S n)
    (a b : RadialPair.{u} n ⟶ RadialPair n)
    (ha : a.restrict ≫ (rimIso n).hom = (rimIso n).hom ≫ f)
    (hb : b.restrict ≫ (rimIso n).hom = (rimIso n).hom ≫ g)
    (eq : (Habs n).map f = (Habs n).map g) :
    (JointTopology.Incidence.H (n+1)).map a = (JointTopology.Incidence.H (n+1)).map b := by
  have hr : (Habs n).map a.restrict = (Habs n).map b.restrict := by
    apply (cancel_mono ((Habs n).map (rimIso.{u} n).hom)).mp
    rw [← Functor.map_comp,← Functor.map_comp,ha,hb,Functor.map_comp,Functor.map_comp,eq]
  apply (cancel_mono (referenceDiskConnectingIso ℤ ℤ n hn).hom).mp
  exact (P202.Homology.pairConnecting_natural ℤ ℤ a n).symm.trans
    ((congrArg (fun z => pairConnecting ℤ ℤ (RadialPair n) n ≫ z) hr).trans
      (P202.Homology.pairConnecting_natural ℤ ℤ b n))

lemma quot_eq (a b : RadialPair.{u} n ⟶ RadialPair n) (eq : (JointTopology.Incidence.H (n+1)).map a = (JointTopology.Incidence.H (n+1)).map b) :
    (Habs (n+1)).map (inducedQuot a).map = (Habs (n+1)).map (inducedQuot b).map := by
  have nat (c : RadialPair.{u} n ⟶ RadialPair n) : π (n+1) ≫ inducedQuot c = c ≫ π (n+1) := by
    apply PairMap.ext
    rfl
  let d := diskQuotientRelativeIso ℤ ℤ _ (north.{u} n)
  have h : (JointTopology.Incidence.H (n+1)).map (inducedQuot a) = (JointTopology.Incidence.H (n+1)).map (inducedQuot b) := by
    apply (cancel_epi d.hom).mp
    change (JointTopology.Incidence.H (n+1)).map (π _) ≫ _ = (JointTopology.Incidence.H (n+1)).map (π _) ≫ _
    rw [← Functor.map_comp,← Functor.map_comp,nat,nat,Functor.map_comp,Functor.map_comp,eq]
  let e := referenceQuotientProjectionIso ℤ ℤ _ (Nat.succ_pos _) (north.{u} n)
  have he (c : T.{u} n ⟶ T n) :
      (Habs (n+1)).map c.map ≫ e.hom = e.hom ≫ (JointTopology.Incidence.H (n+1)).map c := by
    have h' := congrArg (fun z => homologyMap z ((n+1 : ℕ) : ℤ)) (projection_map JointTopology.Incidence.Splitting.K c)
    rw [homologyMap_comp,homologyMap_comp] at h'
    exact h'.symm
  apply (cancel_mono e.hom).mp
  rw [he,he,h]

open P202.Homology.CellularDegrees.CoefficientAction
open P202Specs.Topology (PointedMap)
abbrev small (m : ℕ) := P202Specs.SpheresDisks.sphere m

lemma detect {Z : TopCat.{u}} (e : small (n+2) ≃ₜ Z)
    (d : ℤ ≃ₗ[ℤ] (Habs (n+2)).obj Z) (z : Z)
    (f g : Z ⟶ Z) (hf : f z = z) (hg : g z = z)
    (eq : (Habs (n+2)).map f = (Habs (n+2)).map g) :
    ∃ h : C(I × Z,Z), (∀ x, h (0,x) = f x) ∧ (∀ x, h (1,x) = g x) ∧
      ∀ t, h (t,z) = z := by
  let c := conjugateSelfMap (n := n+2) e
  have hd : P202Specs.Degree.degree (n+2) (c f) = P202Specs.Degree.degree (n+2) (c g) := by
    have hv := DFunLike.congr_fun (congrArg (fun k => ModuleCat.Hom.hom k) eq) (d 1)
    have he : P202Specs.Degree.degree (n+2) (c f) • d 1 =
        P202Specs.Degree.degree (n+2) (c g) • d 1 :=
      (homeomorphic_sphere_action ℤ ℤ (n+2) (by omega) e f (d 1)).symm.trans
        (hv.trans (homeomorphic_sphere_action ℤ ℤ (n+2) (by omega) e g (d 1)))
    simpa [map_zsmul] using congrArg d.symm he
  have hc (k : Z ⟶ Z) (hk : k z = z) : c k (e.symm z) = e.symm z := by
    change e.symm (k (e (e.symm z))) = _
    rw [e.apply_symm_apply,hk]
  let a : PointedMap _ _ (e.symm z) (e.symm z) := ⟨(c f).hom,hc f hf⟩
  let b : PointedMap _ _ (e.symm z) (e.symm z) := ⟨(c g).hom,hc g hg⟩
  have hs : (Habs.{0} (n+2)).map (c f) = (Habs.{0} (n+2)).map (c g) := by
    ext x
    exact (ordinary_sphere_action ℤ ℤ (n+2) (by omega) (c f) x).trans
      ((congrArg (· • x) hd).trans
        (ordinary_sphere_action ℤ ℤ (n+2) (by omega) (c g) x).symm)
  obtain ⟨h⟩ := sameDegree n (e.symm z) a b hs
  refine ⟨⟨fun p => e (h (p.1,e.symm p.2)),
    e.continuous.comp (h.continuous.comp (continuous_fst.prodMk
      (e.symm.continuous.comp continuous_snd)))⟩,?_,?_,?_⟩
  · intro x
    change e (h (0,e.symm x)) = _
    rw [h.apply_zero]
    change e (e.symm (f (e (e.symm x)))) = _
    simp
  · intro x
    change e (h (1,e.symm x)) = _
    rw [h.apply_one]
    change e (e.symm (g (e (e.symm x)))) = _
    simp
  · intro t
    change e (h (t,e.symm z)) = _
    rw [h.eq_fst t (Set.mem_singleton _),a.point,e.apply_symm_apply]

abbrev U (n : ℕ) := (T.{u} n).space

def pole (n : ℕ) : U.{u} n := (π _).map (north n).val
def bottom (n : ℕ) : U.{u} n := (π _).map (ULift.up (origin _))

def line (n : ℕ) : C(I × S.{u} n,U.{u} n) := (π _).map.hom.comp (ray n)

lemma line_zero (x : S.{u} n) : line n (0,x) = bottom n :=
  congrArg (π _).map (ray_zero x)

lemma line_one (x : S.{u} n) : line n (1,x) = pole n :=
  Quotient.sound (.inr ⟨norm_ray _ _,(north.{u} n).property⟩)

def chart (n : ℕ) : small (n+1) ≃ₜ U.{u} n :=
  Homeomorph.ulift.symm.trans
    (referenceDiskQuotientSphereHomeomorph.{u} (n+1) (seed.{0} n).down).symm

lemma compare (hn : 0 < n) (ω : DiskOrientation.{u} (n+1))
    (f g : S.{u} n ⟶ S n) (eq : (Habs n).map f = (Habs n).map g) :
    ∃ h : C(I × U.{u} n,U.{u} n),
      (∀ t x, h (0,line n (t,x)) = line n (t,f x)) ∧
      (∀ t x, h (1,line n (t,x)) = line n (t,g x)) ∧
      ∀ t, h (t,pole n) = pole n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨a,ha,ha'⟩ := extendRay f
  obtain ⟨b,hb,hb'⟩ := extendRay g
  have h := quot_eq a b (relative_eq hn f g a b ha' hb' eq)
  let d := diskQuotientRelativeIso ℤ ℤ _ (north.{u} (m+1))
  let e := referenceQuotientProjectionIso ℤ ℤ _ (Nat.succ_pos _) (north.{u} (m+1))
  have hp (c : RadialPair.{u} (m+1) ⟶ RadialPair (m+1)) : (inducedQuot c).map (pole _) = pole _ :=
    Quotient.sound (.inr ⟨c.mapsTo (north.{u} _).property,(north.{u} _).property⟩)
  obtain ⟨k,h0,h1,hp'⟩ := detect (chart (m+1))
    (ω.trans (d.toLinearEquiv.trans e.symm.toLinearEquiv))
    (pole _) _ _ (hp a) (hp b) h
  exact ⟨k,fun t x => (h0 _).trans (congrArg (π _).map (ha t x)),
    fun t x => (h1 _).trans (congrArg (π _).map (hb t x)),hp'⟩

lemma line_onto (z : U.{u} n) : ∃ t x, line n (t,x) = z := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  obtain ⟨⟨t,x⟩,rfl⟩ := onto n w
  exact ⟨t,x,rfl⟩

lemma line_eq {t s : I} {x y : S.{u} n} (e : line n (t,x) = line n (s,y)) :
    t = s ∧ (t = 0 ∨ t = 1 ∨ x = y) := by
  have he : ray n (t,x) = ray n (s,y) ∨
      ‖vec (ray n (t,x))‖ = 1 ∧ ‖vec (ray n (s,y))‖ = 1 := Quotient.exact e
  rcases he with h|⟨h,k⟩
  · obtain ⟨a,b⟩ := ray_eq h
    exact ⟨a,b.imp_right Or.inr⟩
  rw [norm_ray] at h k
  have ht : t = 1 := Subtype.ext h
  exact ⟨ht.trans (Subtype.ext k : s = 1).symm,.inr (.inl ht)⟩

lemma output {Y Z : DiskModel.Pointed.{u}} (a : C(S.{u} n × Y.total,Z.total))
    (ha : ∀ x, a (x,base Y) = base Z) :
    ∃ b : C(U.{u} n × Y.total,Z.suspend.total),
      (∀ t x y, b (line n (t,x),y) = Z.latitude (t,a (x,y))) ∧
      (∀ y, b (pole n,y) = base Z.suspend) ∧
      (∀ y, b (bottom n,y) = base Z.suspend) ∧
      ∀ z, b (z,base Y) = base Z.suspend := by
  let : T2Space (U.{u} n) := (chart n).symm.isEmbedding.t2Space
  let q : C((I × S.{u} n) × Y.total,U.{u} n × Y.total) :=
    ⟨Prod.map (line n) id,(line n).continuous.prodMap continuous_id⟩
  have hq : Topology.IsQuotientMap q :=
    ((line n).continuous.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
      q.continuous (by
        rintro ⟨z,y⟩
        obtain ⟨t,x,rfl⟩ := line_onto z
        exact ⟨((t,x),y),rfl⟩)
  let v : C((I × S.{u} n) × Y.total,Z.suspend.total) :=
    ⟨fun p => Z.latitude (p.1.1,a (p.1.2,p.2)),Z.latitude.continuous.comp
      (continuous_fst.fst.prodMk (a.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))⟩
  have hv : Function.FactorsThrough v q := by
    rintro ⟨⟨t,x⟩,y⟩ ⟨⟨s,x'⟩,y'⟩ e
    have he : y = y' := congrArg Prod.snd e
    subst y'
    obtain ⟨rfl,h⟩ := line_eq (show line n (t,x) = line n (s,x') from congrArg Prod.fst e)
    change Z.latitude (t,a (x,y)) = Z.latitude (t,a (x',y))
    rcases h with rfl|rfl|rfl
    · rw [lat0,lat0]
    · rw [lat1,lat1]
    · rfl
  let b := hq.lift v hv
  have hb (t : I) (x : S.{u} n) (y : Y.total) :
      b (line n (t,x),y) = Z.latitude (t,a (x,y)) :=
    DFunLike.congr_fun (hq.lift_comp v hv) ((t,x),y)
  refine ⟨b,hb,?_,?_,?_⟩
  · intro y
    rw [← line_one (seed.{u} n),hb,lat1]
  · intro y
    rw [← line_zero (seed.{u} n),hb,lat0]
  · intro z
    obtain ⟨t,x,rfl⟩ := line_onto z
    rw [hb,ha]
    exact axis _ _ _

open FibreCone (cone incl cyl boundary)
open FibreSectionModel.Layer (descend sumMap cone_ind)

lemma conePath {B R Z : DiskModel.Pointed.{u}} (w : Maps R B)
    (p p' : Maps R Z) (a : C(I × B.total,Z.suspend.total))
    (b : C(I × I × R.total,Z.suspend.total))
    (ha : ∀ t, a (t,base B) = base Z.suspend)
    (hb : ∀ t s, b (t,s,base R) = base Z.suspend)
    (bot : ∀ t x, b (t,0,x) = a (t,w.map x))
    (top : ∀ t x, b (t,1,x) = base Z.suspend)
    (a0 : ∀ x, a (0,x) = base Z.suspend)
    (a1 : ∀ x, a (1,x) = base Z.suspend)
    (b0 : ∀ s x, b (0,s,x) = Z.latitude (s,p.map x))
    (b1 : ∀ s x, b (1,s,x) = Z.latitude (s,p'.map x)) :
    Track (comp (up p) (boundary w)) (comp (up p') (boundary w)) := by
  let h := descend (r := FibreCone.Rel w) (sumMap a b) (by
    intro t _ _ e
    cases e with
    | bottom x => exact bot t x
    | top x => exact (top t x).trans (ha t).symm
    | axis s x => exact (hb t s).trans (ha t).symm)
  refine ⟨h,cone_ind w ?_ ?_,cone_ind w ?_ ?_,fun _ _ => Subsingleton.elim _ _,
    fun t _ => ha t,fun _ _ h => h.elim⟩
  · exact fun x => (a0 x).trans ((up p).based _).symm
  · exact fun s x => (b0 s x).trans (up_lat p s x).symm
  · exact fun x => (a1 x).trans ((up p').based _).symm
  · exact fun s x => (b1 s x).trans (up_lat p' s x).symm

lemma doubleFamily {W : Type u} [TopologicalSpace W] {Y R : DiskModel.Pointed.{u}}
    (m : Smash W ∅ Y R) {Z : Type u} [TopologicalSpace Z] (z : Z)
    (f : C((I × I) × W × Y.total,Z)) (h : ∀ t s x, f ((t,s),x,base Y) = z) :
    ∃ b : C(I × I × R.total,Z), (∀ t s, b (t,s,base R) = z) ∧
      ∀ t s x y, b (t,s,m.pair (x,y)) = f ((t,s),x,y) := by
  let k := (f.comp (⟨Prod.swap,continuous_swap⟩ :
    C((W × Y.total) × (I × I),(I × I) × W × Y.total))).curry
  obtain ⟨g,hb,hg⟩ := m.extend (ContinuousMap.const (I × I) z) k
    (fun _ e => e.elim) (fun x => ContinuousMap.ext fun p => h p.1 p.2 x)
  exact ⟨g.uncurry.comp ⟨fun p => (p.2.2,p.1,p.2.1),
      continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)⟩,
    fun t s => DFunLike.congr_fun hb (t,s),fun t s x y => DFunLike.congr_fun (hg x y) (t,s)⟩

lemma pastePath {X V : TopCat.{u}} [CWStructure X] (q : C(V,X)) (j : CellAt X (n+1))
    (p p' : Maps (RimSource q j) (Source q j))
    (k : C((I × I) × S.{u} n × (F q (point _ j)).total,(Source q j).suspend.total))
    (kb : ∀ t s x, k ((t,s),x,base (F q (point _ j))) = base (Source q j).suspend)
    (kt : ∀ t x y, k ((t,1),x,y) = base (Source q j).suspend)
    (ka : ∀ t x y, k ((t,0),x,y) = k ((t,0),seed n,y))
    (k0 : ∀ s x y, k ((0,s),x,y) = (Source q j).latitude
      (s,p.map ((pair q (point _ j) (edge x.down)).map y)))
    (k1 : ∀ s x y, k ((1,s),x,y) = (Source q j).latitude
      (s,p'.map ((pair q (point _ j) (edge x.down)).map y))) :
    Track (comp (up p) (boundary (v q (n+1) (point _ j))))
      (comp (up p') (boundary (v q (n+1) (point _ j)))) := by
  let Y := F q (point _ j)
  let Z := Source q j
  let A := Skeleton.fullProduct q j
  let B := prodSmash q (point _ j) (Z := disk.{u} (n+1)) (CellPages.rim (n+1))
  let r : C(↥(CellPages.rim.{u} (n+1)),S.{u} n) :=
    ⟨fun x => ULift.up (Skeleton.sphereCoord _ x),
      continuous_uliftUp.comp (Skeleton.sphereCoord _).continuous⟩
  let l : C(I × Ball.{u} n × Y.total,Z.suspend.total) :=
    ⟨fun w => k ((w.1,0),seed n,w.2.2),k.continuous.comp
      ((continuous_fst.prodMk continuous_const).prodMk
        (continuous_const.prodMk continuous_snd.snd))⟩
  let m : C((I × I) × ↥(CellPages.rim.{u} (n+1)) × Y.total,Z.suspend.total) :=
    ⟨fun w => k (w.1,r w.2.1,w.2.2),k.continuous.comp
      (continuous_fst.prodMk ((r.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd))⟩
  obtain ⟨a,ha,ea⟩ := A.family (base Z.suspend) l (fun _ _ h => h.elim)
    (fun t _ => kb t 0 _)
  obtain ⟨b,hb,eb⟩ := doubleFamily B (base Z.suspend) m (fun t s x => kb t s _)
  have ep (x : CellPages.rim.{u} (n+1)) (y : Y.total) :
      B.pair (x,y) = (pair q (point _ j) (edge (r x).down)).map y := pair_eq q _ x y
  refine conePath _ _ _ a b ha hb ?_ ?_ ?_ ?_ ?_ ?_
  · intro t z
    rcases B.cover z with rfl|⟨x,y,rfl⟩
    · exact (hb t 0).trans ((congrArg (fun z => a (t,z))
        ((v q (n+1) (point _ j)).based _)).trans (ha t)).symm
    have ev : (v q (n+1) (point _ j)).map (B.pair (x,y)) = A.pair (x.val,y) := by
      let : CompactSpace ↥(Set.univ : Set (disk.{u} (n+1))) :=
        isCompact_iff_compactSpace.mp isCompact_univ
      exact prodCone _ _ _ x y
    rw [ev]
    refine (eb t 0 x y).trans (Eq.trans ?_ (ea t x.val y).symm)
    exact ka t (r x) y
  · intro t z
    rcases B.cover z with rfl|⟨x,y,rfl⟩
    · exact hb _ _
    exact (eb t 1 x y).trans (kt t (r x) y)
  · intro z
    rcases A.cover z with rfl|⟨x,y,rfl⟩
    · exact ha _
    exact (ea 0 x y).trans ((k0 0 (seed n) y).trans (lat0 _))
  · intro z
    rcases A.cover z with rfl|⟨x,y,rfl⟩
    · exact ha _
    exact (ea 1 x y).trans ((k1 0 (seed n) y).trans (lat0 _))
  · intro s z
    rcases B.cover z with rfl|⟨x,y,rfl⟩
    · unfold DiskModel.base
      erw [p.based,axis]
      exact hb _ _
    refine (eb _ s x y).trans ?_
    erw [ep]
    exact k0 s (r x) y
  · intro s z
    rcases B.cover z with rfl|⟨x,y,rfl⟩
    · unfold DiskModel.base
      erw [p'.based,axis]
      exact hb _ _
    refine (eb _ s x y).trans ?_
    erw [ep]
    exact k1 s (r x) y

theorem comparison {X V : TopCat.{u}} [CWStructure X] (q : C(V,X)) (n : ℕ)
    (hn : 0 < n) (ω : DiskOrientation.{u} (n+1)) (j : CellAt X (n+1))
    (A : C((Q.{u} n).space × (F q (point _ j)).total,(Source q j).total))
    (hA : Evaluates (F q (point _ j)) A)
    (f g : S.{u} n ⟶ (Q n).space) (p p' : Maps (RimSource q j) (Source q j))
    (hp : Realizes q j A f p) (hp' : Realizes q j A g p')
    (eq : (Habs n).map f = (Habs n).map g) :
    Track (comp (up p) (boundary (v q (n+1) (point _ j))))
      (comp (up p') (boundary (v q (n+1) (point _ j)))) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,hx⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let e : (Q.{u} n).space ≃ₜ S.{u} n := referenceDiskQuotientSphereHomeomorph n ⟨x,hx⟩
  let d : (Q.{u} n).space ⟶ S.{u} n := TopCat.ofHom ⟨e,e.continuous⟩
  have he : (Habs n).map (f ≫ d) = (Habs n).map (g ≫ d) := by
    rw [Functor.map_comp,Functor.map_comp,eq]
  obtain ⟨h,h0,h1,ht⟩ := Radial.compare hn ω (f ≫ d) (g ≫ d) he
  let Y := F q (point _ j)
  let Z := Source q j
  let a : C(S.{u} n × Y.total,Z.total) :=
    ⟨fun w => A (e.symm w.1,w.2),A.continuous.comp (e.symm.continuous.prodMap continuous_id)⟩
  obtain ⟨b,hb,bt,_,br⟩ := output (Y := Y) (Z := Z) a (fun z => hA.right (e.symm z))
  let k : C((I × I) × S.{u} n × Y.total,Z.suspend.total) :=
    ⟨fun w => b (h (w.1.1,line n (w.1.2,w.2.1)),w.2.2),
      b.continuous.comp ((h.continuous.comp (continuous_fst.fst.prodMk
        ((line n).continuous.comp (continuous_fst.snd.prodMk continuous_snd.fst)))).prodMk
          continuous_snd.snd)⟩
  have ev (t s : I) (x : S.{u} n) (y : Y.total) :
      k ((t,s),x,y) = b (h (t,line n (s,x)),y) := rfl
  have act (l : S.{u} n ⟶ (Q n).space) (x : S.{u} n) (y : Y.total) :
      a ((l ≫ d) x,y) = A (l x,y) :=
    congrArg (fun z => A (z,y)) (e.symm_apply_apply (l x))
  refine pastePath q j p p' k (fun t s z => br (h (t,line n (s,z)))) ?_ ?_ ?_ ?_
  · intro t x y
    rw [ev,line_one,ht,bt]
  · intro t x y
    rw [ev,ev,line_zero,line_zero]
  · intro s x y
    rw [ev,h0,hb,act,hp]
    rfl
  · intro s x y
    rw [ev,h1,hb,act,hp']
    rfl

end Radial

end Positive
end IndexGeometry.TOP08.CellPages.ThomIncidence.Degree

namespace IndexGeometry.TOP08.CellPages.ThomIncidence
universe u

theorem prove_diskDegree : diskDegree.{u} :=
  Degree.Positive.viaSphere (fun q n hn ω j A hA f g p p' hp hp' eq =>
    Degree.Positive.Radial.comparison q n hn ω j A hA f g p p' hp hp' eq)

end IndexGeometry.TOP08.CellPages.ThomIncidence
