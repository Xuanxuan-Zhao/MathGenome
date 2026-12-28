import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEdgeDifference
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLoopCochain
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension

/-!
The relative cellular cochain is represented by a singular path cocycle.
On a path, join the first section to the second at the start, follow
the second, return by the final connector, then traverse the first
backwards. Restricting this loop construction to any lifted disk gives
a common coordinate system for the triangle identity. The connectors
at the vertices are constant, and on a closed path the two copies of
the same connector implement a basepoint change. Thus evaluation on
the positive attaching loop is the difference of obstruction values.
-/

noncomputable section
namespace JointTopology.Bundles.Loop.Difference
open P202.Cellular unitInterval CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E] [CWStructure X]
  {D : X → Type} [∀ x, TopologicalSpace (D x)] {inc : ∀ x, D x → E}

theorem vertex_cont {Y : Type*} [TopologicalSpace Y] (f : skeletonLT X 1 → Y) :
    Continuous f := by
  apply (CWStructure.attachment_quotient (X := X) 0).continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · have : IsEmpty (skeletonLT X 0) := ⟨fun x => by
      obtain ⟨n,h⟩ := Set.mem_iUnion.mp x.property
      obtain ⟨hn,_⟩ := Set.mem_iUnion.mp h
      omega⟩
    exact continuous_of_discreteTopology
  · apply continuous_sigma_iff.mpr
    intro c
    exact continuous_of_discreteTopology

theorem vertical_value (M : Coefficients inc) (hc : ∀ x, Continuous (inc x))
    {s r : Section inc 1} (h : Vertical s r) (c : Cell X 2)
    (T : Chart inc (characteristic X 2 c)) : value M s c T = value M r c T := by
  obtain ⟨H,hH⟩ := h
  let P : C(I × Sphere 2, Disk 2) :=
    ⟨fun z => boundaryInclusion 2 z.2,(continuous_subtype_val.comp continuous_snd).subtype_mk _⟩
  let F : C(I × Sphere 2,D (characteristic X 2 c (center 2))) :=
    ⟨fun z => T.e (P z) (H (attachingMap 2 c z.2) z.1),
      T.forward P _ (hH.comp (((attachingMap 2 c).continuous.comp continuous_snd).prodMk
        continuous_fst))⟩
  exact congrArg Multiplicative.toAdd (free_invariance M _ (hc _) (edge s c T) (edge r c T)
    F (fun z => congrArg (T.e _) (H _).source) (fun z => congrArg (T.e _) (H _).target))

theorem adjustment (M : Coefficients inc) (hi : ∀ x, Function.Injective (inc x))
    (hc : ∀ x, Continuous (inc x)) (hs : Simple D)
    (charts : ∀ n (f : C(Disk n,X)), Nonempty (Chart inc f)) : Adjustment M := by
  intro s t
  let a := oldSkeletonInclusion X 1
  let : ∀ x, PathConnectedSpace (D x) := fun x => (hs x).1
  let v (x : skeletonLT X 1) := PathConnectedSpace.somePath (s.val (a x)) (t.val (a x))
  let b : C(skeletonLT X 1,C(I,E)) :=
    ⟨fun x => ⟨fun i => inc _ (v x i),(hc _).comp (v x).continuous⟩,vertex_cont _⟩
  let T (e : Cell X 1) := (charts 1 (characteristic X 1 e)).some
  have fill (e : Cell X 1) : ∃ g : C(Disk 1,C(I,E)),
      (∀ z, g (boundaryInclusion 1 z) = b (attachingMap 1 e z)) ∧
      ∀ z, ∃ p : C(I,D (characteristic X 1 e z)), p 0 = s.val (diskMap e z) ∧
        ∀ i, inc _ (p i) = g z i := by
    let k : C(Sphere 1 × I,Disk 1) :=
      ⟨fun z => boundaryInclusion 1 z.1,(continuous_subtype_val.comp continuous_fst).subtype_mk _⟩
    let B : C(Sphere 1 × I,D (characteristic X 1 e (center 1))) :=
      ⟨fun z => (T e).e (k z) (v (attachingMap 1 e z.1) z.2),
        (T e).forward k _ (b.comp (attachingMap 1 e)).uncurry.continuous⟩
    obtain ⟨F,h0,hb⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension 1
      (traceMap s e (T e)) B (fun z => congrArg ((T e).e _) (v _).source)
    let G : C(Disk 1 × I,E) := ⟨fun z => inc _ (((T e).e z.1).symm (F z)),
      (T e).backward ⟨Prod.fst,continuous_fst⟩ F⟩
    refine ⟨G.curry,?_,fun z => ⟨⟨fun i => ((T e).e z).symm (F (z,i)),
      ((T e).e z).symm.continuous.comp (F.continuous.comp (continuous_const.prodMk
        continuous_id))⟩,?_,fun i => rfl⟩⟩
    · intro z
      apply ContinuousMap.ext
      intro i
      change inc _ (((T e).e _).symm (F (_,i))) = _
      rw [hb]
      exact congrArg (inc _) (Homeomorph.symm_apply_apply _ _)
    · change ((T e).e z).symm (F (z,0)) = _
      rw [h0]
      exact Homeomorph.symm_apply_apply _ _
  choose g hg hd using fill
  obtain ⟨H,⟨ho,he⟩,_⟩ := P202.Topology.attachmentPushout 1 b g hg
  have point (x : skeletonLT X 2) : ∃ p : C(I,D x.val), p 0 = s.val x ∧
      ∀ i, inc _ (p i) = H x i := by
    obtain ⟨y,rfl⟩ := (CWStructure.attachment_quotient 1).surjective x
    rcases y with y | ⟨e,z⟩
    · exact ⟨(v y).toContinuousMap,(v y).source,fun i => congrArg (fun k : C(I,E) => k i)
        (ho y).symm⟩
    · obtain ⟨p,hp,hq⟩ := hd e z
      exact ⟨p,hp,fun i => (hq i).trans (congrArg (fun k : C(I,E) => k i) (he e z).symm)⟩
  choose p hp hq using point
  let r : Section inc 1 := ⟨fun x => p x 1,
    (H.uncurry.continuous.comp (continuous_id.prodMk continuous_const)).congr
      (fun x => (hq x 1).symm)⟩
  have h : Vertical s r := ⟨fun x => ⟨p x,hp x,rfl⟩,
    H.uncurry.continuous.congr (fun z => (hq z.1 z.2).symm)⟩
  refine ⟨r,h,fun x => hi _ ?_,vertical_value M hc h⟩
  exact (hq (a x) 1).trans ((congrArg (fun k : C(I,E) => k 1) (ho x)).trans
    (congrArg (inc _) (v x).target))

def leftEnd : Sphere 1 := ⟨!₂[(-1 : ℝ)], by simp [EuclideanSpace.norm_eq]⟩
def rightEnd : Sphere 1 := ⟨!₂[(1 : ℝ)], by simp [EuclideanSpace.norm_eq]⟩

lemma ends (z : Sphere 1) : z = leftEnd ∨ z = rightEnd := by
  have h := mem_sphere_zero_iff_norm.mp z.property
  rw [EuclideanSpace.norm_eq] at h
  simp at h
  rcases h with h|h
  · right
    apply Subtype.ext
    ext i
    fin_cases i
    simp [rightEnd,h]
  · left
    apply Subtype.ext
    ext i
    fin_cases i
    simp [leftEnd,h]

lemma left_eq : coord.symm 0 = boundaryInclusion 1 leftEnd := by
  apply Subtype.ext
  ext i
  fin_cases i
  simp [coord,boundaryInclusion,leftEnd]
lemma right_eq : coord.symm 1 = boundaryInclusion 1 rightEnd := by
  apply Subtype.ext
  ext i
  fin_cases i
  norm_num [coord,boundaryInclusion,rightEnd]

omit [CWStructure X] in
lemma insert_loop (M : Coefficients inc) (x : X) {a b : D x} (p : Path a b)
    (v : Coeff M.L x) :
    ∃ q : Path a b, (M.identify _ _ (cls (q.trans p.symm))).toAdd = v := by
  let g := (M.identify x a).symm (Multiplicative.ofAdd v)
  obtain ⟨l,hl⟩ := Quotient.exists_rep g.toPath
  refine ⟨l.trans p,?_⟩
  have e : cls ((l.trans p).trans p.symm) = g := by
    apply CategoryTheory.End.ext
    change ((Path.Homotopic.Quotient.mk l).trans (.mk p)).trans
      (Path.Homotopic.Quotient.mk p).symm = g.toPath
    rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    exact hl
  rw [e]
  exact congrArg Multiplicative.toAdd ((M.identify x a).apply_symm_apply _)

/-- A path joining the two sections at each point. No continuity in x is needed. -/
abbrev Links (s t : Section inc 1) := ∀ x, Path (s.val x) (t.val x)

def box {F : Type} [TopologicalSpace F] {a b c d : F}
    (l : Path a c) (p : Path a b) (q : Path c d) (r : Path b d) : Path a a :=
  ((l.trans q).trans r.symm).trans p.symm

def count (M : Coefficients inc) {x : X} {a : D x} (p : Path a a) : Coeff M.L x :=
  (M.identify x a (cls p)).toAdd

variable {s t : Section inc 1}

structure View (inc : ∀ x, D x → E) (p : C(I,skeletonLT X 2)) (x : X) where
  e : ∀ i, D (p i).val ≃ₜ D x
  fwd : ∀ {Z : Type} [TopologicalSpace Z] (i : C(Z,I)) (v : ∀ z, D (p (i z)).val),
    Continuous (fun z => inc _ (v z)) → Continuous (fun z => e (i z) (v z))
  bwd : Continuous (fun z : I × D x => inc _ ((e z.1).symm z.2))

def line {p : C(I,skeletonLT X 2)} {x : X} (U : View inc p x) (s : Section inc 1) :
    Path (U.e 0 (s.val (p 0))) (U.e 1 (s.val (p 1))) :=
  ⟨⟨fun i => U.e i (s.val (p i)),U.fwd (.id _) _ (s.cont.comp p.continuous)⟩,rfl,rfl⟩

def square {p : C(I,skeletonLT X 2)} {x : X} (U : View inc p x) (k : Links s t) :=
  box ((k (p 0)).map (U.e 0).continuous) (line U s) (line U t)
    ((k (p 1)).map (U.e 1).continuous)

def localCount (M : Coefficients inc) {p : C(I,skeletonLT X 2)} {x : X}
    (U : View inc p x) (k : Links s t) : Coeff M.L (p 0).val :=
  count M ((square U k).map (U.e 0).symm.continuous)

omit [CWStructure X] in
lemma move_map (M : Coefficients inc) (hc : ∀ x, Continuous (inc x)) (x : X)
    {F : Type} [TopologicalSpace F] {a : F} (l : Path a a)
    (g : C(I × F,D x)) :
    count M (l.map (g.continuous.comp (continuous_const.prodMk continuous_id :
      Continuous fun y => ((0:I),y)))) =
    count M (l.map (g.continuous.comp (continuous_const.prodMk continuous_id :
      Continuous fun y => ((1:I),y)))) := by
  let f (i : I) : C(F,D x) := ⟨fun z => g (i,z),
    g.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h := M.move (.const I x) (fun i => f i a) (fun i => l.map (f i).continuous)
    ((hc x).comp (g.continuous.comp (continuous_fst.prodMk (l.continuous.comp continuous_snd))))
  have hi (w : Coeff M.L x) :
      LocalSystems.transport (X := TopCat.of X) M.L ⟦Path.refl x⟧ w = w :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (M.L.map_id (FundamentalGroupoid.mk x))) w
  exact (hi _).symm.trans h

omit [CWStructure X] in
lemma count_ext (M : Coefficients inc) {x : X} {a b : D x} (p : Path a a) (q : Path b b)
    (h : ∀ i, p i = q i) : count M p = count M q := by
  have e := p.source.symm.trans ((h 0).trans q.source)
  subst b
  rw [show p = q from Path.ext (funext h)]

/-- Store the path parameter alongside the fiber coordinates in the loop.
Contracting that parameter to zero deforms the transition function to
its initial value without requiring fixed loop basepoints. -/
lemma change_view (M : Coefficients inc) (hc : ∀ x, Continuous (inc x))
    {p : C(I,skeletonLT X 2)} {x y : X} (U : View inc p x) (V : View inc p y)
    (k : Links s t) : localCount M U k = localCount M V k := by
  let l := box ((Path.refl (0:I)).prod ((k (p 0)).map (U.e 0).continuous))
    (Path.id.prod (line U s)) (Path.id.prod (line U t))
    ((Path.refl (1:I)).prod ((k (p 1)).map (U.e 1).continuous))
  let A : C(I × D x,D y) :=
    ⟨fun z => V.e z.1 ((U.e z.1).symm z.2),V.fwd ⟨Prod.fst,continuous_fst⟩ _ U.bwd⟩
  let B : C(I × (I × D x),D (p 0).val) :=
    ⟨fun z => (V.e 0).symm (A (z.1 * z.2.1,z.2.2)),
      (V.e 0).symm.continuous.comp (A.continuous.comp (by fun_prop))⟩
  let f (i : I) : C(I × D x,D (p 0).val) :=
    ⟨fun z => B (i,z),B.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h : count M (l.map (f 0).continuous) = count M (l.map (f 1).continuous) :=
    move_map M hc _ l B
  have e0 : f 0 = (⟨fun z => (U.e 0).symm z.2,
      (U.e 0).symm.continuous.comp continuous_snd⟩ : C(I × D x,D (p 0).val)) := by
    ext z
    change (V.e 0).symm (A (0 * z.1,z.2)) = _
    rw [show (0:I)*z.1 = 0 from Subtype.ext (zero_mul z.1.val)]
    simp [A]
  have e1 : f 1 = (⟨fun z => (V.e 0).symm (A z),
      (V.e 0).symm.continuous.comp A.continuous⟩ : C(I × D x,D (p 0).val)) := by
    ext z
    simp [f,B]
  rw [e0,e1] at h
  have e : l.map A.continuous = (square V k).cast
      (by simp [A]) (by simp [A]) := by
    unfold l box
    simp only [Path.map_trans,← Path.map_symm]
    ext i
    simp only [Path.cast_coe,square,box,Path.trans_apply]
    split_ifs <;> simp [A,line,Path.symm]
  have h' : localCount M U k =
      count M ((l.map A.continuous).map (V.e 0).symm.continuous) := by
    have hl : l.map continuous_snd = square U k := by
      unfold l box
      simp only [Path.map_trans,← Path.map_symm]
      rfl
    change count M ((l.map continuous_snd).map (U.e 0).symm.continuous) = _ at h
    rw [hl] at h
    exact h
  rw [e] at h'
  exact h'.trans (count_ext M _ _ (fun i => rfl))

def restrictView {n : ℕ} {f : C(Disk n,X)} (T : Chart inc f)
    (z : C(I,Disk n)) (h : ∀ i, f (z i) ∈ skeletonLT X 2) :
    View inc ⟨fun i => ⟨f (z i),h i⟩,(f.continuous.comp z.continuous).subtype_mk _⟩
      (f (center n)) where
  e i := T.e (z i)
  fwd i v hv := T.forward (z.comp i) v hv
  bwd := T.backward ⟨fun w : I × D (f (center n)) => z w.1,z.continuous.comp continuous_fst⟩
    ⟨Prod.snd,continuous_snd⟩

abbrev Charts (inc : ∀ x, D x → E) := ∀ n (f : C(Disk n,X)), Nonempty (Chart inc f)

lemma hasView (charts : Charts inc) (p : C(I,skeletonLT X 2)) :
    ∃ x, Nonempty (View inc p x) := by
  let f : C(Disk 1,X) := ⟨fun z => (p (coord z)).val,
    continuous_subtype_val.comp (p.continuous.comp coord.continuous)⟩
  let q : C(I,skeletonLT X 2) := ⟨fun i => p (coord (coord.symm i)),
    p.continuous.comp (coord.continuous.comp coord.symm.continuous)⟩
  have h : q = p := ContinuousMap.ext fun i => congrArg p (coord.apply_symm_apply i)
  refine ⟨f (center 1),?_⟩
  rw [← h]
  exact ⟨restrictView (charts 1 f).some ⟨_,coord.symm.continuous⟩
    (fun i => (q i).property)⟩

def integral (M : Coefficients inc) (charts : Charts inc) (k : Links s t) : Integral M.L :=
  fun p => localCount M (hasView charts p).choose_spec.some k

omit [CWStructure X] in
lemma chart_move (M : Coefficients inc) {n : ℕ} {f : C(Disk n,X)} (T : Chart inc f)
    {a b : Disk n} (p : Path a b) {v : D (f (center n))} (l : Path v v) :
    LocalSystems.transport (X := TopCat.of X) M.L ⟦p.map f.continuous⟧
      (count M (l.map (T.e a).symm.continuous)) =
      count M (l.map (T.e b).symm.continuous) := by
  have aux (q : C(I,Disk n)) := M.move (f.comp q)
    (fun i => (T.e (q i)).symm v) (fun i => l.map (T.e (q i)).symm.continuous)
    (T.backward ⟨fun z : I × I => q z.1,q.continuous.comp continuous_fst⟩
      ⟨fun z : I × I => l z.2,l.continuous.comp continuous_snd⟩)
  obtain ⟨q,h0,h1⟩ := p
  subst a b
  exact aux q

lemma read_eq (M : Coefficients inc) (hc : ∀ x, Continuous (inc x))
    (charts : Charts inc) (k : Links s t) {n : ℕ} {f : C(Disk n,X)} (T : Chart inc f)
    {x y : Disk n} (p : Path x y) (h : ∀ i, f (p i) ∈ skeletonLT X 2) :
    readAt (integral M charts k) f p h =
      count M (square (restrictView T p.toContinuousMap h) k) := by
  let U := restrictView T p.toContinuousMap h
  unfold readAt integral
  rw [change_view M hc _ U k]
  let l := square U k
  have e : count M (l.map (T.e (center n)).symm.continuous) = count M l := by
    apply count_ext
    intro i
    exact (T.e _).injective ((Homeomorph.apply_symm_apply _ _).trans (T.normalized _).symm)
  unfold lifted
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact (chart_move M T (radius (p 0)) l).symm.trans (congrArg _ e)

section
omit [CWStructure X]
variable (M : Coefficients inc) {x : X} {a b c d e g : D x}

lemma count_trans (p q : Path a a) :
    count M (p.trans q) = count M p + count M q := by
  rw [add_comm]
  unfold count
  change (M.identify _ _ (cls q * cls p)).toAdd = _
  rw [map_mul]
  rfl

lemma count_symm (p : Path a a) : count M p.symm = -count M p := by
  change (M.identify _ _ (cls p)⁻¹).toAdd = _
  rw [map_inv]
  rfl

lemma count_conj (l : Path a b) (p : Path b b) :
    count M ((l.trans p).trans l.symm) = count M p := by
  have h := M.change x l.symm (cls p)
  have e : cls ((l.trans p).trans l.symm) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath l.symm (cls p) := by
    apply End.ext
    change _ = (Path.Homotopic.Quotient.mk l.symm.symm).trans ((Path.Homotopic.Quotient.mk p).trans (.mk l.symm))
    rw [Path.symm_symm]
    exact Path.Homotopic.Quotient.trans_assoc (.mk l) (.mk p) (.mk l.symm)
  unfold count
  rw [e,h]

lemma count_loop (l : Path a b) (p : Path a a) (q : Path b b) :
    count M (box l p q l) = count M q - count M p := by
  rw [box,count_trans,count_conj,count_symm,sub_eq_add_neg]

lemma count_eq {p q : Path a a} (h : Path.Homotopic.Quotient.mk p = .mk q) :
    count M p = count M q :=
  congrArg (fun v => (M.identify x a (FundamentalGroup.fromPath v)).toAdd) h

lemma box_add (l : Path a d) (m : Path b e) (r : Path c g)
    (p : Path a b) (q : Path b c) (u : Path d e) (v : Path e g) :
    count M (box l p u m) + count M (box m q v r) =
    count M (box l (p.trans q) (u.trans v) r) := by
  rw [← count_conj M p (box m q v r),← count_trans]
  apply count_eq
  simp only [box,Path.trans_symm,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,← Path.Homotopic.Quotient.trans_assoc]
  have cancel {i j k : D x} (A : Path.Homotopic.Quotient i j)
      (B : Path.Homotopic.Quotient k j) : (A.trans B.symm).trans B = A := by
    rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [cancel,cancel]

lemma box_rel (l : Path a c) (r : Path b d) (p : Path a b) (q : Path c d)
    (h : a = c) (j : b = d) (hl : ∀ i, l i = a) (hr : ∀ i, r i = b) :
    count M (box l p q r) = count M ((q.cast h j).trans p.symm) := by
  subst c d
  have el : l = Path.refl a := Path.ext (funext hl)
  have er : r = Path.refl b := Path.ext (funext hr)
  subst l r
  apply count_eq
  simp only [box,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans,Path.refl_symm,Path.Homotopic.Quotient.trans_refl]
  rfl
end

variable (M : Coefficients inc) (hc : ∀ x, Continuous (inc x)) (charts : Charts inc)

def Good (k : Links s t) : Prop :=
  ∀ x : skeletonLT X 2, x.val ∈ skeletonLT X 1 → ∀ i, k x i = s.val x

lemma links (hs : Simple D) (h : Agree s t) : ∃ k : Links s t, Good k := by
  classical
  have point (x : skeletonLT X 2) : ∃ p : Path (s.val x) (t.val x),
      x.val ∈ skeletonLT X 1 → ∀ i, p i = s.val x := by
    by_cases hx : x.val ∈ skeletonLT X 1
    · exact ⟨(Path.refl _).cast rfl (h ⟨x.val,hx⟩),fun _ _ => rfl⟩
    · let : PathConnectedSpace (D x.val) := (hs _).1
      exact ⟨PathConnectedSpace.somePath _ _,fun h => (hx h).elim⟩
  choose k hk using point
  exact ⟨k,hk⟩

lemma vanish (k : Links s t) (hk : Good k) (p : C(I,skeletonLT X 2))
    (hp : ∀ i, (p i).val ∈ skeletonLT X 1) : integral M charts k p = 0 := by
  let U := (hasView charts p).choose_spec.some
  have he (i : I) : s.val (p i) = t.val (p i) :=
    (hk _ (hp i) 1).symm.trans (k _).target
  have h (i : I) := congrArg (U.e i) (he i)
  have e : (line U t).cast (h 0) (h 1) = line U s :=
    Path.ext (funext fun i => (h i).symm)
  have ha : count M (square U k) = 0 := by
    unfold square
    rw [box_rel M _ _ _ _ (h 0) (h 1) (fun i => congrArg (U.e 0) (hk _ (hp 0) i))
      (fun i => congrArg (U.e 1) (hk _ (hp 1) i)),e]
    have eq : cls ((line U s).trans (line U s).symm) = 1 := by
      apply End.ext
      exact Path.Homotopic.Quotient.trans_symm (.mk (line U s))
    unfold count
    rw [eq,map_one]
    rfl
  have hh : M.identify _ _ (cls (square U k)) = 1 := ha
  have eq : cls (square U k) = 1 := (M.identify _ _).injective (hh.trans (map_one _).symm)
  let f : C(_,_) := ⟨_,(U.e 0).symm.continuous⟩
  have em : cls ((square U k).map f.continuous) = 1 :=
    (congrArg (FundamentalGroup.map f _) eq).trans (map_one _)
  change (M.identify _ _ (cls ((square U k).map f.continuous))).toAdd = _
  rw [em,map_one]
  rfl

section
variable {n : ℕ} {f : C(Disk n,X)} (T : Chart inc f)
  {Z : Type} [TopologicalSpace Z] (d : C(Z,Disk n))
  (h : ∀ z, f (d z) ∈ skeletonLT X 2)

def pulled (s : Section inc 1) : C(Z,D (f (center n))) :=
  ⟨fun z => T.e (d z) (s.val ⟨_,h z⟩),T.forward d _
    (s.cont.comp ((f.continuous.comp d.continuous).subtype_mk h))⟩

def connector (k : Links s t) (z : Z) :
    Path (pulled T d h s z) (pulled T d h t z) :=
  (k ⟨_,h z⟩).map (T.e (d z)).continuous

include hc in
lemma read_box (k : Links s t) {x y : Z} (p : Path x y) :
    readAt (integral M charts k) f (p.map d.continuous) (fun i => h (p i)) =
      count M (box (connector T d h k x) (p.map (pulled T d h s).continuous)
        (p.map (pulled T d h t).continuous) (connector T d h k y)) := by
  obtain ⟨p,rfl,rfl⟩ := p
  rw [read_eq M hc charts k T]
  apply count_ext
  intro i
  simp only [square,box,Path.trans_apply]
  split_ifs <;> simp [restrictView,connector,Path.symm,line,pulled] <;> rfl
end

def ambient (f : C(Disk n,skeletonLT X 2)) : C(Disk n,X) :=
  ⟨fun t => (f t).val,continuous_subtype_val.comp f.continuous⟩

include hc in
lemma triangle (k : Links s t) {n : ℕ} (f : C(Disk n,skeletonLT X 2))
    (x y z : Disk n) (p : Path x y) (q : Path y z) (r : Path x z) :
    readAt (integral M charts k) (ambient f) p (fun i => (f (p i)).property) +
      readAt (integral M charts k) (ambient f) q (fun i => (f (q i)).property) =
      readAt (integral M charts k) (ambient f) r (fun i => (f (r i)).property) := by
  let T := (charts n (ambient f)).some
  let A := pulled T (.id _) (fun z => (f z).property) s
  let B := pulled T (.id _) (fun z => (f z).property) t
  let j := connector T (.id _) (fun z => (f z).property) k
  have e {a b : Disk n} (u : Path a b) :
      readAt (integral M charts k) (ambient f) u (fun i => (f (u i)).property) =
        count M (box (j a) (u.map A.continuous) (u.map B.continuous) (j b)) :=
    read_box M hc charts T (.id _) (fun z => (f z).property) k u
  rw [e,e,e,box_add,← Path.map_trans,← Path.map_trans]
  let : ContractibleSpace (Disk n) := (convex_closedBall _ _).contractibleSpace
    ⟨(center n).val,(center n).property⟩
  have H := SimplyConnectedSpace.paths_homotopic (p.trans q) r
  apply count_eq
  exact Path.Homotopic.Quotient.eq.mpr
    ((((Path.Homotopic.refl _).hcomp (H.map B)).hcomp (Path.Homotopic.refl _)).hcomp
      (H.map A).symm₂)

def entry (k : Links s t) (e : Cell X 1) :=
  readAt (integral M charts k) (characteristic X 1 e) run (fun i => (diskMap e (run i)).property)

include hc in
lemma edge_values (k : Links s t) (hk : Good k) : EdgeValues M s t (entry M charts k) := by
  intro e T
  let j := connector T (.id _) (fun z => (diskMap e z).property) k
  have fixed (z : Disk 1) (hz : ∃ a, z = boundaryInclusion 1 a) (i : I) :
      j z i = traceMap s e T z := by
    obtain ⟨a,rfl⟩ := hz
    exact congrArg (T.e _) (hk _ (attachingMap 1 e a).property i)
  have hl := fixed (coord.symm 0) ⟨_,left_eq⟩
  have hr := fixed (coord.symm 1) ⟨_,right_eq⟩
  have l := (hl 1).symm.trans (j _).target
  have r := (hr 1).symm.trans (j _).target
  refine ⟨l,r,?_⟩
  exact (read_box M hc charts T (.id _) (fun z => (diskMap e z).property) k run).trans
    (box_rel M _ _ _ _ l r hl hr)

include hc charts in
lemma comparison (hs : Simple D) : Comparison M := by
  intro s t h
  obtain ⟨k,hk⟩ := links hs h
  refine ⟨entry M charts k,edge_values M hc charts k hk,fun T =>
    ⟨integral M charts k,⟨vanish M charts k hk,fun _ => triangle M hc charts k⟩,?_,?_⟩⟩
  · intro e
    refine ⟨rfl,?_⟩
    let x := coord.symm 0
    let r := Path.refl x
    have h0 := triangle M hc charts k (diskMap e) x x x r r r
    have he := triangle M hc charts k (diskMap e) x _ x run run.symm r
    have hz := add_left_cancel (h0.trans (add_zero _).symm)
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (he.trans hz))
  · intro c
    let d : C(Sphere 2,Disk 2) := ⟨boundaryInclusion 2,continuous_subtype_val.subtype_mk _⟩
    let p := around (ContinuousMap.id (Sphere 2))
    exact (read_box M hc charts (T c) d (fun z => (attachingMap 2 c z).property) k p).trans
      (count_loop M _ _ _)

include hc charts in
lemma realization (hi : ∀ x, Function.Injective (inc x)) (hs : Simple D) :
    Realization M := by
  intro s b
  let T (e : Cell X 1) := (charts 1 (characteristic X 1 e)).some
  let p (e : Cell X 1) := run.map (traceMap s e (T e)).continuous
  choose q hq using fun e => insert_loop M _ (p e) (b e)
  let F (e : Cell X 1) : C(Disk 1,D (characteristic X 1 e (center 1))) :=
    ⟨fun z => q e (coord z),(q e).continuous.comp coord.continuous⟩
  have hb (e : Cell X 1) (z : Sphere 1) :
      F e (boundaryInclusion 1 z) = traceMap s e (T e) (boundaryInclusion 1 z) := by
    change q e (coord _) = _
    rcases ends z with rfl|rfl
    · rw [← left_eq,Homeomorph.apply_symm_apply]
      exact (q e).source
    · rw [← right_eq,Homeomorph.apply_symm_apply]
      exact (q e).target
  let d (e : Cell X 1) (z : Disk 1) := ((T e).e z).symm (F e z)
  let a := oldSkeletonInclusion X 1
  let B : C(skeletonLT X 1,E) := ⟨fun x => inc _ (s.val (a x)),vertex_cont _⟩
  let G (e : Cell X 1) : C(Disk 1,E) :=
    ⟨fun z => inc _ (d e z),(T e).backward (.id _) (F e)⟩
  have compat (e : Cell X 1) (z : Sphere 1) :
      G e (boundaryInclusion 1 z) = B (attachingMap 1 e z) := by
    apply congrArg (inc _)
    unfold d
    rw [hb]
    exact Homeomorph.symm_apply_apply _ _
  obtain ⟨H,⟨ho,he⟩,_⟩ := P202.Topology.attachmentPushout 1 B G compat
  have point (x : skeletonLT X 2) : ∃ v : D x.val, inc _ v = H x := by
    obtain ⟨y,rfl⟩ := (CWStructure.attachment_quotient 1).surjective x
    rcases y with y | ⟨e,z⟩
    · exact ⟨s.val (a y),(ho y).symm⟩
    · exact ⟨d e z,(he e z).symm⟩
  choose v hv using point
  let t : Section inc 1 := ⟨v,H.continuous.congr (fun x => (hv x).symm)⟩
  have h : Agree s t := fun x => hi _ ((hv _).trans (ho x))
  obtain ⟨k,hk⟩ := links hs h
  have hv' := edge_values M hc charts k hk
  refine ⟨t,h,?_⟩
  suffices entry M charts k = b from this ▸ hv'
  funext e
  obtain ⟨l,r,eq⟩ := hv' e (T e)
  have et (z : Disk 1) : traceMap t e (T e) z = F e z := by
    have ez : t.val (diskMap e z) = d e z := hi _ ((hv _).trans (he e z))
    change (T e).e z (t.val (diskMap e z)) = _
    rw [ez]
    exact Homeomorph.apply_symm_apply _ _
  have ep : (run.map (traceMap t e (T e)).continuous).cast l r = q e := by
    apply Path.ext
    funext i
    change traceMap t e (T e) (coord.symm i) = q e i
    rw [et]
    exact congrArg (q e) (coord.apply_symm_apply i)
  rw [eq,ep]
  exact hq e

theorem general (hi : ∀ x, Function.Injective (inc x)) (hc : ∀ x, Continuous (inc x))
    (hs : Simple D) (charts : Charts inc) : result inc := by
  intro M
  exact ⟨comparison M hc charts hs,realization M hc charts hi hs,adjustment M hi hc hs charts⟩

theorem sphere : sphereType.{u} := by
  intro X _ _ V m h
  exact general (unit_injective V m) (unit_continuous V m) h (Loop.sphere V m h).1

theorem frames : framesType.{u} := by
  intro X _ _ V m k h
  exact general (frame_injective V m k) (frame_continuous V m k) h (Loop.frames V m k h).1

section
open Path.Homotopic.Quotient
variable {L : LocalSystems.integral.{0,u} X} {o : X}
  {x y z : graph X} {a : Integral L}

lemma back_trans {i j k : X} (p : Q i j) (q : Q j k) (v : Coeff L k) :
    lifted L (p.trans q) v = lifted L p (lifted L q v) := by
  apply (LocalSystems.transport (X := TopCat.of X) L (p.trans q)).injective
  rw [lifted,LinearEquiv.apply_symm_apply]
  have h (w : Coeff L i) :
      LocalSystems.transport (X := TopCat.of X) L (p.trans q) w =
      LocalSystems.transport (X := TopCat.of X) L q
        (LocalSystems.transport (X := TopCat.of X) L p w) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (L.map_comp (FundamentalGroupoid.fromPath p) (FundamentalGroupoid.fromPath q))) w
  rw [h,lifted,lifted,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

lemma back_id {i : X} (v : Coeff L i) : lifted L (.refl i) v = v := by
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (L.map_id (FundamentalGroupoid.mk i))) v).symm

def rawVal (a : Integral L) (p : Path x y) : Coeff L x.val := by
  obtain ⟨f,rfl,rfl⟩ := p
  exact a f

lemma raw_read {n} (g : C(Disk n,graph X))
    {i j : Disk n} (p : Path i j) :
    readAt a (forgetGraph.comp g) p (fun t => (g (p t)).property) =
    lifted L (.mk ((radius i).map (forgetGraph.comp g).continuous))
      (rawVal a (p.map g.continuous)) := by
  obtain ⟨p,rfl,rfl⟩ := p
  rfl

lemma disk_tri (ha : Relative a) {n} (g : C(Disk n,graph X))
    {i j k : Disk n} (p : Path i j) (q : Path j k) (r : Path i k) :
    rawVal a (p.map g.continuous) + lifted L (show Q (g i).val (g j).val from .mk (p.map (forgetGraph.comp g).continuous))
      (rawVal a (q.map g.continuous)) = rawVal a (r.map g.continuous) := by
  let F := forgetGraph.comp g
  have H := ha.2 n g i j k p q r
  change readAt a F p _ + readAt a F q _ = readAt a F r _ at H
  rw [raw_read g,raw_read g,raw_read g] at H
  let : ContractibleSpace (Disk n) := (convex_closedBall _ _).contractibleSpace
    ⟨(center n).val,(center n).property⟩
  have e : mk ((radius j).map F.continuous) =
      (mk ((radius i).map F.continuous)).trans (.mk (p.map F.continuous)) := by
    rw [← mk_trans,← Path.map_trans]
    exact eq.mpr ((SimplyConnectedSpace.paths_homotopic _ _).map F)
  rw [e,back_trans] at H
  apply (LocalSystems.transport (X := TopCat.of X) L (mk ((radius i).map F.continuous))).symm.injective
  rw [map_add]
  exact H

lemma raw_tri (ha : Relative a) {Y : Type} [TopologicalSpace Y] {n}
    (d : C(Y,Disk n)) (u : C(Disk n,Y)) (hd : ∀ t, u (d t) = t)
    (f : C(Y,graph X)) {i j k : Y} (p : Path i j) (q : Path j k) (r : Path i k) :
    rawVal a (p.map f.continuous) +
      lifted L (show Q (f i).val (f j).val from .mk (p.map (forgetGraph.comp f).continuous))
      (rawVal a (q.map f.continuous)) = rawVal a (r.map f.continuous) := by
  have H := disk_tri ha (f.comp u) (p.map d.continuous) (q.map d.continuous) (r.map d.continuous)
  have aux (g : C(Y,graph X)) (h : g = f)
      (hh : rawVal a (p.map g.continuous) +
        lifted L (show Q (g i).val (g j).val from .mk (p.map (forgetGraph.comp g).continuous))
          (rawVal a (q.map g.continuous)) = rawVal a (r.map g.continuous)) :
      rawVal a (p.map f.continuous) +
        lifted L (show Q (f i).val (f j).val from .mk (p.map (forgetGraph.comp f).continuous))
          (rawVal a (q.map f.continuous)) = rawVal a (r.map f.continuous) := h ▸ hh
  exact aux ((f.comp u).comp d) (ContinuousMap.ext fun t => congrArg f (hd t)) H

def embedSq : C(I × I,Disk 2) where
  toFun t := ⟨!₂[t.1.val/2,t.2.val/2],by
    rw [mem_closedBall_zero_iff,EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [t.1.property.1,t.1.property.2,t.2.property.1,t.2.property.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

def unSq : C(Disk 2,I × I) :=
  ⟨fun z => (Set.projIcc 0 1 zero_le_one (2*z.val 0),
    Set.projIcc 0 1 zero_le_one (2*z.val 1)),by fun_prop⟩

lemma un_embed (t : I × I) : unSq (embedSq t) = t := by
  simp [unSq,embedSq,mul_div_cancel₀] 

def Tri (a : Integral L) (p : Path x y) (q : Path y z) (r : Path x z) : Prop :=
  rawVal a p + lifted L (show Q x.val y.val from (mk p).map forgetGraph) (rawVal a q) =
    rawVal a r

lemma Tri.replace {i j k : graph X} {p : Path i j} {q : Path j k} {r : Path i k}
    (h : Tri a p q r) (P : Path x y) (S : Path y z) (R : Path x z)
    (hp : ∀ t, p t = P t) (hq : ∀ t, q t = S t) (hr : ∀ t, r t = R t) :
    Tri a P S R := by
  have hx : i = x := by simpa using hp 0
  have hy : j = y := by simpa using hp 1
  have hz : k = z := by simpa using hq 1
  subst i j k
  rwa [← Path.ext (funext hp),← Path.ext (funext hq),← Path.ext (funext hr)]

lemma int_tri (ha : Relative a) (f : C(I,graph X)) {i j k : I}
    (p : Path i j) (q : Path j k) (r : Path i k) :
    Tri a (p.map f.continuous) (q.map f.continuous) (r.map f.continuous) :=
  raw_tri ha ⟨coord.symm,coord.symm.continuous⟩ ⟨coord,coord.continuous⟩ coord.apply_symm_apply f p q r

lemma raw_join (ha : Relative a) (p : Path x y) (q : Path y z) : Tri a p q (p.trans q) := by
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  let l : Path 0 m := ⟨⟨fun t => ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,
    by fun_prop⟩,by ext; simp,by ext; simp [m]⟩
  let r : Path m 1 := ⟨⟨fun t => ⟨(t.val+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,
    by fun_prop⟩,by ext; simp [m],by ext; norm_num⟩
  apply (int_tri ha (p.trans q).toContinuousMap l r Path.id).replace
  · intro t
    change (p.trans q) (l t) = _
    rw [Path.trans_apply,dite_eq_left (show (l t).val ≤ 1/2 from by
      change t.val/2 ≤ 1/2
      linarith [t.property.2])]
    exact congrArg p (Subtype.ext (by change 2*(t.val/2) = _; ring))
  · intro t
    change (p.trans q) (r t) = _
    rw [Path.trans_apply]
    split <;> rename_i h
    · have ht : t = 0 := Subtype.ext (by change (t.val+1)/2 ≤ 1/2 at h
                                         change t.val = 0
                                         linarith [t.property.1])
      subst t
      convert p.target.trans q.source.symm using 2
      ext
      norm_num [r]
    · exact congrArg q (Subtype.ext (by change 2*((t.val+1)/2)-1 = _; ring))
  · intro t; rfl

lemma raw_zero (ha : Relative a) (x : graph X) : rawVal a (Path.refl x) = 0 := by
  have h : Tri a (Path.refl x) (Path.refl x) (Path.refl x) :=
    int_tri ha (.const _ x) Path.id (.refl _) Path.id
  change _ + lifted L (.refl x.val) _ = _ at h
  rw [back_id] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

lemma raw_hom (ha : Relative a) {p q : Path x y} (h : p.Homotopic q) :
    rawVal a p = rawVal a q := by
  obtain ⟨F⟩ := h
  let f := F.toHomotopy.toContinuousMap
  let d := Path.id.prod Path.id
  let r : Path x y := (d.map f.continuous).cast (F.source 0).symm (F.target 1).symm
  have A : Tri a p (.refl y) r := by
    apply (show Tri a _ _ _ from raw_tri ha embedSq unSq un_embed f
      ((Path.refl 0).prod Path.id) (Path.id.prod (.refl 1)) d).replace
    · exact fun t => F.apply_zero t
    · exact F.target
    · intro t; rfl
  have B : Tri a (.refl x) q r := by
    apply (show Tri a _ _ _ from raw_tri ha embedSq unSq un_embed f
      (Path.id.prod (.refl 0)) ((Path.refl 1).prod Path.id) d).replace
    · exact F.source
    · exact fun t => F.apply_one t
    · intro t; rfl
  unfold Tri at A B
  rw [raw_zero ha, lifted, map_zero,add_zero] at A
  change _ + lifted L (.refl x.val) _ = _ at B
  rw [raw_zero ha,zero_add,back_id] at B
  exact A.trans B.symm

def evalQ (ha : Relative a) (p : Q x y) (l : Q o x.val) : Coeff L o :=
  lifted L l (Quotient.lift (rawVal a) (fun _ _ h => raw_hom ha h) p)

lemma eval_join (ha : Relative a) (p : Q x y) (q : Q y z) (l : Q o x.val) :
    evalQ ha (p.trans q) l = evalQ ha p l + evalQ ha q (l.trans (p.map forgetGraph)) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  change lifted L l (rawVal a (p.trans q)) = lifted L l (rawVal a p) +
    lifted L (l.trans ((mk p).map forgetGraph)) (rawVal a q)
  rw [back_trans,← show _ = rawVal a (p.trans q) from raw_join ha p q]
  exact map_add (LocalSystems.transport (X := TopCat.of X) L l).symm _ _

lemma eval_nil (ha : Relative a) (l : Q o x.val) :
    evalQ ha (.refl x) l = 0 := by
  change lifted L l (rawVal a (.refl x)) = 0
  rw [raw_zero ha,lifted,map_zero]

lemma eval_edge (ha : Relative a) (e : Cell X 1) {i j : Disk 1} (p : Path i j)
    (l : Q o (diskMap e i).val) :
    evalQ ha (.mk (p.map (diskMap e).continuous)) l =
    lifted L (l.trans (.mk ((radius i).symm.map (characteristic X 1 e).continuous)))
      (readAt a (characteristic X 1 e) p (fun t => (diskMap e (p t)).property)) := by
  let F := forgetGraph.comp (diskMap e)
  have h : readAt a (characteristic X 1 e) p (fun t => (diskMap e (p t)).property) =
      lifted L (mk ((radius i).map F.continuous)) (rawVal a (p.map (diskMap e).continuous)) :=
    raw_read (diskMap e) p
  rw [h,back_trans]
  change _ = lifted L l (lifted L (mk ((radius i).map F.continuous)).symm
    (lifted L (mk ((radius i).map F.continuous)) _))
  erw [← back_trans (mk ((radius i).map F.continuous)).symm, symm_trans,back_id]
  rfl

lemma eval_word (ha : Relative a) {b : Cells L 1}
    (hb : ∀ e, readAt a (characteristic X 1 e) run (fun t => (diskMap e (run t)).property) = b e ∧
      readAt a (characteristic X 1 e) run.symm
        (fun t => (diskMap e (run.symm t)).property) = -b e)
    {p : Q x y} (d : Word p) (l : Q o x.val) : evalQ ha p l = d.total b l := by
  induction d with
  | stationary x => exact eval_nil ha l
  | forward e =>
    exact (eval_edge ha e run l).trans (congrArg (lifted L _) (hb e).1)
  | reverse e =>
    have h := eval_edge ha e run.symm l
    rw [(hb e).2,lifted,map_neg] at h
    exact h
  | join _ _ ih ik => rw [eval_join,ih,ik]; rfl

lemma map_join {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {i j k : Y}
    (p : Q i j) (q : Q j k) (f : C(Y,Z)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  exact congrArg mk (Path.map_trans _ _ _)

lemma eval_conj (ha : Relative a) (p : Q x x) (hp : p.map forgetGraph = .refl x.val)
    (h : Q x y) (l : Q o x.val) :
    evalQ ha ((h.symm.trans p).trans h) (l.trans (h.map forgetGraph)) = evalQ ha p l := by
  have hs : h.symm.map forgetGraph = (h.map forgetGraph).symm := by
    induction h using Path.Homotopic.Quotient.ind with | mk h => rfl
  have h0 := eval_join ha h h.symm l
  rw [trans_symm,eval_nil] at h0
  erw [eval_join,eval_join,map_join,hs,hp,trans_refl,trans_assoc,trans_symm,trans_refl]
  rw [add_comm (evalQ ha h l)] at h0
  exact (add_right_comm _ _ _).trans (by rw [← h0,zero_add])

lemma eval_rim (ha : Relative a) (c : Cell X 2) (l : Q o (characteristic X 2 c (center 2))) :
    evalQ ha (.mk (attaching c)) (l.trans (.mk (initialLift c))) =
      lifted L l (readAt a (characteristic X 2 c) rim
        (fun t => (attachingMap 2 c (positive t)).property)) := by
  let f := attachingMap 2 c
  let p := around (ContinuousMap.id (Sphere 2))
  have aux {i j : Sphere 2} (r : Path i j) :
      lifted L (.mk ((radius (boundaryInclusion 2 i)).map (characteristic X 2 c).continuous))
        (rawVal a (r.map f.continuous)) =
      readAt a (characteristic X 2 c) (r.map (show Continuous (boundaryInclusion 2) from
        continuous_subtype_val.subtype_mk _)) (fun t => (f (r t)).property) := by
    obtain ⟨r,rfl,rfl⟩ := r
    rfl
  unfold evalQ
  rw [back_trans]
  exact congrArg (lifted L l) (aux p)

lemma rim_null (c : Cell X 2) :
    (mk (attaching c)).map forgetGraph = .refl (attachingMap 2 c (positive 0)).val := by
  let : ContractibleSpace (Disk 2) := (convex_closedBall _ _).contractibleSpace
    ⟨(center 2).val,(center 2).property⟩
  exact eq.mpr ((SimplyConnectedSpace.paths_homotopic rim (.refl _)).map (characteristic X 2 c))
end
section
open Path.Homotopic.Quotient Set
variable {x y z : graph X}

abbrev Tail (x : graph X) := Σ v : graph X, Q x v
def spoke (e : Cell X 1) {i j : Disk 1} (p : Path i j) : Tail (diskMap e i) :=
  ⟨diskMap e j,mk (p.map (diskMap e).continuous)⟩

lemma disk_cases (i : Disk 1) :
    (∃ z : OpenDisk 1, i = interiorInclusion 1 z) ∨ ∃ z : Sphere 1, i = boundaryInclusion 1 z := by
  rcases (mem_closedBall_zero_iff.mp i.property).lt_or_eq with h|h
  · exact .inl ⟨⟨_,mem_ball_zero_iff.mpr h⟩,rfl⟩
  exact .inr ⟨⟨_,by rw [Metric.mem_sphere,dist_zero_right]; exact h⟩,rfl⟩

lemma new_point (e : Cell X 1) (i : OpenDisk 1) :
    interiorMap X 1 e i ∉ skeletonLT X 1 := by
  intro h
  obtain ⟨k,h⟩ := mem_iUnion.mp h
  obtain ⟨hk,h⟩ := mem_iUnion.mp h
  obtain ⟨c,hc⟩ := mem_iUnion.mp h
  have hh : (⟨1,e⟩ : Σ n, Cell X n) = ⟨k,c⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ ⟨i,rfl⟩ hc
  have := congrArg Sigma.fst hh
  exact hk.ne this.symm

lemma unique_interior (e d : Cell X 1) (i j : OpenDisk 1)
    (h : interiorMap X 1 e i = interiorMap X 1 d j) : e = d ∧ i = j := by
  have hh : (⟨1,e⟩ : Σ n, Cell X n) = ⟨1,d⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ ⟨i,h⟩ ⟨j,rfl⟩
  cases hh
  exact ⟨rfl,(CWStructure.interior_embedding 1 e).injective h⟩

lemma graph_cases (x : graph X) : x.val ∈ skeletonLT X 1 ∨
    ∃ e i, x = diskMap e (interiorInclusion 1 i) := by
  obtain ⟨y,rfl⟩ := (CWStructure.attachment_quotient 1).surjective x
  rcases y with y|⟨e,z⟩
  · exact .inl y.property
  rcases disk_cases z with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact .inr ⟨e,i,rfl⟩
  exact .inl (attachingMap 1 e i).property

lemma tails : ∃ H : ∀ x : graph X, Tail x, (∀ x, (H x).1.val ∈ skeletonLT X 1) ∧
    ∀ e i, ∃ (j : Sphere 1) (p : Path i (boundaryInclusion 1 j)),
      H (diskMap e i) = spoke e p := by
  have aux (x : graph X) : ∃ h : Tail x, h.1.val ∈ skeletonLT X 1 ∧
      (x.val ∈ skeletonLT X 1 → h = ⟨x,.refl x⟩) ∧
      ∀ e i (he : x = diskMap e (interiorInclusion 1 i)),
        ∃ (j : Sphere 1) (p : Path (interiorInclusion 1 i) (boundaryInclusion 1 j)),
          he ▸ h = spoke e p := by
    rcases graph_cases x with hx|⟨e,i,rfl⟩
    · refine ⟨⟨x,.refl x⟩,hx,fun _ => rfl,?_⟩
      rintro e i rfl
      exact (new_point e i hx).elim
    let p := (radius (interiorInclusion 1 i)).symm.trans (radius (boundaryInclusion 1 leftEnd))
    refine ⟨spoke e p,(attachingMap 1 e leftEnd).property,
      fun hx => (new_point e i hx).elim,?_⟩
    intro d k he
    obtain ⟨rfl,rfl⟩ := unique_interior e d i k (congrArg Subtype.val he)
    exact ⟨_,p,rfl⟩
  choose H hH using aux
  refine ⟨H,fun x => (hH x).1,?_⟩
  intro e i
  rcases disk_cases i with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact (hH _).2.2 e z rfl
  exact ⟨z,.refl _,(hH _).2.1 (attachingMap 1 e z).property⟩

def Cut (H : ∀ x : graph X, Tail x) (p : Q x y) : Prop :=
  Nonempty (Word (((H x).2.symm.trans p).trans (H y).2))

lemma cut_refl (H : ∀ x : graph X, Tail x) (x) : Cut H (.refl x) := by
  unfold Cut
  rw [trans_refl,symm_trans]
  exact ⟨.stationary _⟩

lemma cut_join {H : ∀ x : graph X, Tail x} {p : Q x y} {q : Q y z}
    (hp : Cut H p) (hq : Cut H q) : Cut H (p.trans q) := by
  have h := Word.join hp.some hq.some
  unfold Cut
  simp only [trans_assoc] at h ⊢
  rw [← trans_assoc (H y).2,trans_symm,refl_trans] at h
  exact ⟨h⟩

lemma disk_word (e : Cell X 1) (i j : Sphere 1)
    (p : Path (boundaryInclusion 1 i) (boundaryInclusion 1 j)) :
    Nonempty (Word (mk (p.map (diskMap e).continuous))) := by
  let : ContractibleSpace (Disk 1) := (convex_closedBall _ _).contractibleSpace
    ⟨(center 1).val,(center 1).property⟩
  rcases ends i with rfl|rfl <;> rcases ends j with rfl|rfl
  · rw [eq.mpr ((SimplyConnectedSpace.paths_homotopic p (.refl _)).map (diskMap e))]
    exact ⟨.stationary _⟩
  · revert p
    rw [← left_eq,← right_eq]
    intro p
    rw [eq.mpr ((SimplyConnectedSpace.paths_homotopic p run).map (diskMap e))]
    exact ⟨.forward e⟩
  · revert p
    rw [← right_eq,← left_eq]
    intro p
    rw [eq.mpr ((SimplyConnectedSpace.paths_homotopic p run.symm).map (diskMap e))]
    exact ⟨.reverse e⟩
  · rw [eq.mpr ((SimplyConnectedSpace.paths_homotopic p (.refl _)).map (diskMap e))]
    exact ⟨.stationary _⟩

lemma disk_cut {H : ∀ x : graph X, Tail x}
    (hh : ∀ e i, ∃ (j : Sphere 1) (p : Path i (boundaryInclusion 1 j)),
      H (diskMap e i) = spoke e p) (e : Cell X 1) {i j : Disk 1} (p : Path i j) :
    Cut H (mk (p.map (diskMap e).continuous)) := by
  obtain ⟨u,l,hl⟩ := hh e i
  obtain ⟨v,r,hr⟩ := hh e j
  unfold Cut
  rw [hl,hr]
  have h := disk_word e u v ((l.symm.trans p).trans r)
  rw [Path.map_trans,Path.map_trans] at h
  exact h

def insideEdge (e : Cell X 1) : Set (graph X) := {x | x.val ∈ openCell X 1 e}

lemma open_edge (e : Cell X 1) : IsOpen (insideEdge e) := by
  apply (CWStructure.attachment_quotient 1).isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  constructor
  · have h : ∀ x : skeletonLT X 1, oldSkeletonInclusion X 1 x ∉ insideEdge e := by
      rintro x ⟨i,hi⟩
      exact new_point e i (hi.symm ▸ x.property)
    convert isOpen_empty using 1
    exact eq_empty_of_forall_notMem h
  apply isOpen_sigma_iff.mpr
  intro d
  change IsOpen ((diskMap d) ⁻¹' insideEdge e)
  have E : (diskMap d) ⁻¹' insideEdge e = {i | d = e ∧ ‖i.val‖ < 1} := by
    ext i
    rcases disk_cases i with ⟨z,rfl⟩|⟨z,rfl⟩
    · constructor
      · rintro ⟨j,h⟩
        exact ⟨(unique_interior d e z j h.symm).1,mem_ball_zero_iff.mp z.property⟩
      · rintro ⟨rfl,_⟩
        exact ⟨z,rfl⟩
    · constructor
      · rintro ⟨j,h⟩
        exact (new_point e j (h.symm ▸ (attachingMap 1 d z).property)).elim
      · rintro ⟨_,h⟩
        exact (ne_of_lt h (by change ‖z.val‖ = 1; simpa only [Metric.mem_sphere,dist_zero_right] using z.property)).elim
  rw [E]
  exact (isOpen_const).inter (isOpen_lt (continuous_subtype_val.norm) continuous_const)

def clamp (t : I) : I := Set.projIcc 0 1 zero_le_one (2*t.val-1/2)

def squeeze (i : Disk 1) (t : I) :=
  coord.symm (Set.Icc.convexComb (coord i) (clamp (coord i)) t)

lemma squeeze_end (z : Sphere 1) (t : I) :
    squeeze (boundaryInclusion 1 z) t = boundaryInclusion 1 z := by
  have h0 : clamp 0 = 0 := by ext; norm_num [clamp,Set.projIcc]
  have h1 : clamp 1 = 1 := by ext; norm_num [clamp,Set.projIcc]
  rcases ends z with rfl|rfl
  · simp [squeeze,← left_eq,h0]
  · simp [squeeze,← right_eq,h1]

lemma shrink : ∃ (f : C(graph X,graph X)) (_ : (ContinuousMap.id _).Homotopy f)
    (U : Set (graph X)), IsOpen U ∧ (∀ x : graph X, x.val ∈ skeletonLT X 1 → x ∈ U) ∧
      (∀ x ∈ U, (f x).val ∈ skeletonLT X 1) ∧
      ∃ g : C(Disk 1,Disk 1), ∀ e i, f (diskMap e i) = diskMap e (g i) := by
  let V : C(skeletonLT X 1,C(I,graph X)) :=
    ⟨fun x => .const _ (oldSkeletonInclusion X 1 x),vertex_cont _⟩
  have hs : Continuous (fun z : Disk 1 × I => squeeze z.1 z.2) := by
    apply coord.symm.continuous.comp
    refine Set.Icc.continuous_convexComb_prod.comp (f := fun z : Disk 1 × I => (coord z.1,clamp (coord z.1),z.2)) ?_
    unfold clamp
    fun_prop
  let G (e : Cell X 1) : C(Disk 1,C(I,graph X)) :=
    ContinuousMap.curry ⟨fun z => diskMap e (squeeze z.1 z.2),(diskMap e).continuous.comp hs⟩
  obtain ⟨A,⟨hV,hG⟩,_⟩ := P202.Topology.attachmentPushout 1 V G (by
    intro e z
    ext t
    exact congrArg Subtype.val (congrArg (diskMap e) (squeeze_end z t)))
  let f : C(graph X,graph X) := ⟨fun x => A x 1,by fun_prop⟩
  let g : C(Disk 1,Disk 1) := ⟨fun i => squeeze i 1, hs.comp (continuous_id.prodMk continuous_const)⟩
  have he (e i) : f (diskMap e i) = diskMap e (g i) :=
    congrArg (fun B => B (1 : I)) (hG e i)
  have hv (x : graph X) (hx : x.val ∈ skeletonLT X 1) (t : I) : A x t = x :=
    congrArg (fun B => B t) (hV ⟨_,hx⟩)
  let F : (ContinuousMap.id _).Homotopy f := {
    toFun := fun z => A z.2 z.1
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x
      rcases graph_cases x with h|⟨e,i,rfl⟩
      · exact hv _ h _
      generalize interiorInclusion 1 i = j
      exact (congrArg (fun B => B (0 : I)) (hG e j)).trans
        (congrArg (diskMap e) (show squeeze j 0 = j by simp [squeeze]))
    map_one_left := fun _ => rfl }
  let b : C(Disk 1,ℝ) := ⟨fun i => min (coord i).val (1-(coord i).val),by fun_prop⟩
  obtain ⟨B,⟨ho,hb⟩,_⟩ := P202.Topology.attachmentPushout (X := X) 1
    (.const _ (0 : ℝ)) (fun _ => b) (by
      intro e z
      rcases ends z with rfl|rfl <;> simp [b,← left_eq,← right_eq])
  refine ⟨f,F,{x | B x < 1/4},isOpen_lt B.continuous continuous_const,?_,?_,g,he⟩
  · intro x hx
    change B (oldSkeletonInclusion X 1 ⟨_,hx⟩) < _
    rw [ho]
    norm_num
  intro x hx
  rcases graph_cases x with h|⟨e,i,rfl⟩
  · rwa [show f x = x from hv x h 1]
  generalize interiorInclusion 1 i = j at *
  change B (diskMap e j) < 1/4 at hx
  rw [show B (diskMap e j) = b j from hb e j] at hx
  change min (coord j).val (1-(coord j).val) < 1/4 at hx
  rw [he]
  rcases min_lt_iff.mp hx with h|h
  · have hc : clamp (coord j) = 0 := by
      exact Set.projIcc_of_le_left zero_le_one (by linarith : 2*(coord j).val-1/2 ≤ 0)
    rw [show g j = boundaryInclusion 1 leftEnd by simp [g,squeeze,hc,left_eq]]
    exact (attachingMap 1 e leftEnd).property
  · have hc : clamp (coord j) = 1 := by
      exact Set.projIcc_of_right_le zero_le_one (by linarith : 1 ≤ 2*(coord j).val-1/2)
    rw [show g j = boundaryInclusion 1 rightEnd by simp [g,squeeze,hc,right_eq]]
    exact (attachingMap 1 e rightEnd).property

lemma cut_ext {H : ∀ x : graph X, Tail x} {u v : graph X} {p : Path u v}
    (hp : Cut H (mk p)) (q : Path x y) (he : ∀ t, p t = q t) : Cut H (mk q) := by
  have hx : u = x := by simpa using he 0
  have hy : v = y := by simpa using he 1
  subst u v
  rwa [← Path.ext (funext he)]

lemma cut_vertices (H : ∀ x : graph X, Tail x) (p : Path x y)
    (hp : ∀ t, (p t).val ∈ skeletonLT X 1) : Cut H (mk p) := by
  let : DiscreteTopology (skeletonLT X 1) := by
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    let : TopologicalSpace Prop := ⊥
    let : DiscreteTopology Prop := ⟨rfl⟩
    simpa using (isOpen_discrete ({True} : Set Prop)).preimage (vertex_cont (fun x : skeletonLT X 1 => x ∈ s))
  let f : I → skeletonLT X 1 := fun t => ⟨_,hp t⟩
  have hf : Continuous f := (continuous_subtype_val.comp p.continuous).subtype_mk _
  apply cut_ext (p := Path.refl (p 0)) (cut_refl H _) p
  intro t
  exact Subtype.ext (congrArg (fun z : skeletonLT X 1 => z.val) (PreconnectedSpace.constant
    (inferInstance : PreconnectedSpace I) hf (x := 0) (y := t)))

lemma subdivide (H : ∀ x : graph X, Tail x) (f : C(graph X,graph X))
    {ι : Type*} (U : ι → Set (graph X)) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i)
    (localCut : ∀ i {u v : graph X} (p : Path u v), (∀ t, p t ∈ U i) →
      Cut H (mk (p.map f.continuous))) (p : Path x y) :
    Cut H (mk (p.map f.continuous)) := by
  obtain ⟨t,ht,hm,⟨n,hn⟩,h⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => p ⁻¹' U i)
      (fun i => (ho i).preimage p.continuous) (fun s _ => mem_iUnion.mpr (hc (p s)))
  have aux (k : ℕ) : Cut H (mk ((p.subpath 0 (t k)).map f.continuous)) := by
    induction k with
    | zero =>
      rw [ht,Path.subpath_self]
      exact cut_refl H _
    | succ k ih =>
      obtain ⟨i,hi⟩ := h k
      have hq := localCut i (p.subpath (t k) (t (k+1))) (by
        intro s
        have hs : p.subpath (t k) (t (k+1)) s ∈ range (p.subpath (t k) (t (k+1))) := ⟨s,rfl⟩
        rw [Path.range_subpath_of_le p _ _ (hm (Nat.le_succ k))] at hs
        obtain ⟨r,hr,he⟩ := hs
        rw [← he]
        exact hi hr)
      rw [← eq.mpr ((Path.Homotopic.subpath_trans_subpath p 0 (t k) (t (k+1))).map f),
        Path.map_trans,mk_trans]
      exact cut_join ih hq
  have hh := aux n
  rw [hn n le_rfl,Path.subpath_zero_one] at hh
  exact cut_ext hh _ (fun _ => rfl)

lemma normalize (p : Path x x) : ∃ (v : graph X) (h : Q x v), v.val ∈ skeletonLT X 1 ∧
    Nonempty (Word ((h.symm.trans (mk p)).trans h)) := by
  obtain ⟨H,hv,hh⟩ := tails (X := X)
  obtain ⟨f,F,U,ho,hu,hf,g,hg⟩ := shrink (X := X)
  let W : Option (Cell X 1) → Set (graph X)
    | none => U
    | some e => insideEdge e
  have hw : ∀ i, IsOpen (W i) := by
    rintro (_|e)
    · exact ho
    exact open_edge e
  have hc : ∀ x, ∃ i, x ∈ W i := by
    intro y
    rcases graph_cases y with h|⟨e,i,rfl⟩
    · exact ⟨none,hu y h⟩
    exact ⟨some e,i,rfl⟩
  have cut : Cut H (mk (p.map f.continuous)) := by
    apply subdivide H f W hw hc _ p
    rintro (_|e) u v q hq
    · exact cut_vertices H _ (fun t => hf _ (hq t))
    let a : C(I,openCell X 1 e) :=
      ⟨fun t => ⟨_,hq t⟩,(continuous_subtype_val.comp q.continuous).subtype_mk _⟩
    let b : C(I,Disk 1) := ⟨fun t => interiorInclusion 1 ((cellHomeomorph 1 e).symm (a t)),
      (continuous_subtype_val.comp ((cellHomeomorph 1 e).symm.continuous.comp a.continuous)).subtype_mk _⟩
    apply cut_ext (disk_cut hh e (Path.id.map (g.comp b).continuous))
    intro t
    change diskMap e (g (b t)) = f (q t)
    rw [← hg]
    exact congrArg f (Subtype.ext (congrArg (fun z : openCell X 1 e => z.val)
      ((cellHomeomorph 1 e).apply_symm_apply (a t))))
  let r : Q x (f x) := mk (F.evalAt x)
  have h : (mk p).trans r = r.trans (mk (p.map f.continuous)) :=
    eq.mpr (Path.Homotopic.map_trans_evalAt F p)
  refine ⟨_,r.trans (H (f x)).2,hv _,?_⟩
  have rev : (r.trans (H (f x)).2).symm = (H (f x)).2.symm.trans r.symm := by
    generalize (H (f x)).2 = s
    induction s using Path.Homotopic.Quotient.ind with | mk s =>
    exact congrArg mk (Path.trans_symm _ _)
  rw [rev,trans_assoc,trans_assoc,← trans_assoc (mk p),h,trans_assoc,
    ← trans_assoc r.symm, symm_trans,refl_trans]
  unfold Cut at cut
  simpa only [trans_assoc] using cut
end

theorem signed : signedType.{u} := by
  intro X _ _ c
  refine ⟨normalize (attaching c),?_⟩
  rintro L b w ⟨a,ha,hb,hw⟩ v h d o l
  rw [← eval_word ha hb d,eval_conj ha _ (rim_null c),eval_rim,hw]

end JointTopology.Bundles.Loop.Difference
