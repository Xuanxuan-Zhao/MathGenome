import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPlanarIncidence
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPlanarAngles
open Set Filter Topology
namespace A056.Geometry.Planar
theorem subdivision (a x b : E 2) (h : Sbtw ℝ a x b) :
    EuclideanGeometry.angle a x b = Real.pi :=
  EuclideanGeometry.angle_eq_pi_iff_sbtw.mpr h

variable {C : Set (Set V)} {P D F : Set V} {x : V}
variable (t : IsTriangulation C P)
include t

lemma restrictCell (hd : D ∈ C) : IsTriangulation {F ∈ C | F ⊆ D} D := by
  refine ⟨⟨t.1.1.sep _, fun _ h => t.1.2.1 _ h.1, ?_,
    fun _ h _ k => t.1.2.2.2 _ h.1 _ k.1⟩, fun _ h => t.2.1 _ h.1, ?_⟩
  · exact fun _ h _ f n => ⟨t.1.2.2.1 _ h.1 _ f n, f.2.subset.trans h.2⟩
  exact Subset.antisymm (sUnion_subset fun _ h => h.2)
    (subset_sUnion_of_mem (show D ∈ {F ∈ C | F ⊆ D} from ⟨hd,Subset.rfl⟩))

lemma vertexSet (hd : D ∈ C) : complexVertices {F ∈ C | F ⊆ D} ∩ frontier D =
    D.extremePoints ℝ := by
  ext z
  rw [← isExtreme_singleton]
  constructor
  · exact fun h => (face t hd h.1.1 h.1.2).2
  intro h
  have hz := h.subset (mem_singleton z)
  refine ⟨⟨t.1.2.2.1 _ hd _ ⟨convex_singleton _,h⟩ (singleton_nonempty z),h.subset⟩,
    subset_closure hz, fun hi => ?_⟩
  have s := incident t hd (t.1.2.2.1 _ hd _ ⟨convex_singleton _,h⟩ (singleton_nonempty z))
    (interior_subset_intrinsicInterior hi) (mem_singleton z)
  have d := (dim_full (cv t hd)).mp ⟨z,hi⟩
  rw [dim_zero.mpr (fun _ a _ b => subsingleton_singleton (s a) (s b))] at d
  contradiction

lemma triCard (hd : D ∈ C) (dd : affineDim D = 2) : (D.extremePoints ℝ).ncard = 3 := by
  obtain ⟨S,fs,_,ai,eq⟩ := t.2.1 D hd
  let A := D.extremePoints ℝ
  have sub : A ⊆ S := by unfold A; rw [eq]; exact extremePoints_convexHull_subset
  have fa := fs.subset sub
  have k : convexHull ℝ A = D := by
    have h := closure_convexHull_extremePoints (compact_cell t hd) (cv t hd)
    rwa [(fa.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at h
  have na : A.Nonempty := by
    by_contra! he
    have g := (t.1.2.1 D hd).2
    rw [← k,he,convexHull_empty] at g
    exact g.ne_empty rfl
  letI := na.to_subtype
  letI := fa.fintype
  have a : AffineIndependent ℝ (fun x : A => (x : V)) :=
    ai.mono sub
  have q := a.finrank_vectorSpan_add_one
  rw [Subtype.range_coe, ← direction_affineSpan, ← affineSpan_convexHull, k,
    Set.fintypeCard_eq_ncard] at q
  exact q.symm.trans (congrArg (· + 1) dd)

def cells (C : Set (Set V)) (i : ℕ) := {D ∈ C | affineDim D = i}

lemma triEdges (hd : D ∈ C) (dd : affineDim D = 2) :
    {F ∈ cells C 1 | F ⊆ D}.ncard = 3 ∧
    ∀ x ∈ complexVertices C, x ∈ D → {F ∈ cells C 1 | x ∈ F ∧ F ⊆ D}.ncard = 2 := by
  have e : {F ∈ cells C 1 | F ⊆ D} = edges {F ∈ C | F ⊆ D} D := by
    ext F
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2, fun _ hy => ⟨subset_closure (h.2 hy),
      fun hi => disjoint_left.mp (away t h.1.1 h.1.2 hd dd h.2) hi hy⟩⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩⟩
  have hn := (dim_full (cv t hd)).mpr dd
  constructor
  · rw [e, edges, (boundaryEdges (restrictCell t hd) (cv t hd) hn).2, vertexSet t hd, triCard t hd dd]
  intro x vx xd
  have h := (vertexSet t hd).symm.subset
    (isExtreme_singleton.mp (face t hd vx (singleton_subset_iff.mpr xd)).2)
  convert degree (restrictCell t hd) (cv t hd) hn h.2 h.1 using 2
  rw [← e]
  ext
  simp [and_assoc,and_comm,and_left_comm]

lemma cf (i : ℕ) : (cells C i).Finite := t.1.1.sep _
lemma bf : (edges C P).Finite := t.1.1.sep _
lemma vf : (complexVertices C).Finite :=
  Set.Finite.of_injOn (f := fun x => {x}) (fun _ h => h)
    (fun _ _ _ _ e => singleton_injective e) t.1.1

omit t in
lemma sumTest {α : Type} {S : Set α} (s : S.Finite) (R : α → Prop) [DecidablePred R] :
    (∑ a ∈ s.toFinset, if R a then 1 else 0) = {a ∈ S | R a}.ncard := by
  rw [← Finset.card_filter, ← ncard_coe_finset]
  simp

variable (hc : Convex ℝ P) (hn : (interior P).Nonempty)
include hc hn
lemma flags (Q : Set V → Prop) (up : ∀ {F D}, F ⊆ D → Q F → Q D)
    (k : ℕ) (row : ∀ D ∈ cells C 2, Q D →
      {F ∈ cells C 1 | Q F ∧ F ⊆ D}.ncard = k) :
    k * {D ∈ cells C 2 | Q D}.ncard + {D ∈ edges C P | Q D}.ncard =
    2 * {D ∈ cells C 1 | Q D}.ncard := by
  classical
  let T := {D ∈ cells C 2 | Q D}
  let L := {D ∈ cells C 1 | Q D}
  have ft : T.Finite := (cf t 2).sep _
  have fl : L.Finite := (cf t 1).sep _
  have hr : k * T.ncard = ∑ D ∈ ft.toFinset, ∑ F ∈ fl.toFinset,
      if F ⊆ D then 1 else 0 := by
    rw [ncard_eq_toFinset_card T ft, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro D h
    have d := ft.mem_toFinset.mp h
    rw [sumTest, ← row D d.1 d.2]
    simp [L,and_assoc]
  have be : {D ∈ edges C P | Q D} = {D ∈ L | D ⊆ frontier P} := by
    ext; simp [L,edges,cells,and_assoc,and_comm,and_left_comm]
  rw [hr,Finset.sum_comm,be,← sumTest fl,← Finset.sum_add_distrib,
    ncard_eq_toFinset_card L fl,mul_comm,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro F h
  have d := fl.mem_toFinset.mp h
  have eq : {D ∈ T | F ⊆ D} = {D ∈ C | affineDim D = 2 ∧ F ⊆ D} :=
    Subset.antisymm (fun _ a => ⟨a.1.1.1,a.1.1.2,a.2⟩)
      (fun _ a => ⟨⟨⟨a.1,a.2.1⟩,up a.2.2 d.2⟩,a.2.2⟩)
  have a := edgeIncidence t hc hn F d.1.1 d.1.2
  rw [sumTest,eq]
  split
  · next h => rw [a.1 h]
  · next h => rw [a.2 h]

def atPt {α : Type} (S : Set (Set α)) (x : α) := {D ∈ S | x ∈ D}

lemma atVertex (v : x ∈ complexVertices C) :
    2 * (atPt (cells C 2) x).ncard + (atPt (edges C P) x).ncard =
    2 * (atPt (cells C 1) x).ncard :=
  flags t hc hn (fun D => x ∈ D) (fun h => @h x) 2
    (fun D d => (triEdges t d.1 d.2).2 x v)

omit hc hn in
lemma shared (nv : x ∉ complexVertices C) (f : F ∈ atPt (cells C 1) x)
    (d : D ∈ C) (xd : x ∈ D) : F ⊆ D := by
  have a : x ∈ F ∩ D := ⟨f.2,xd⟩
  obtain ⟨m,g,_⟩ := meet t f.1.1 d a
  by_cases e : F ∩ D = F
  · exact inter_eq_left.mp e
  have l := (g.dim_lt (cv t f.1.1) ⟨x,a⟩ e).trans_eq f.1.2
  have eq : F ∩ D = {x} := Subset.antisymm
    (fun _ b => dim_zero.mp (by omega : affineDim (F ∩ D) = 0) b a) (singleton_subset_iff.mpr a)
  exact (nv (show {x} ∈ C from eq ▸ m)).elim

open Classical in
lemma localIdentity (x : V) :
    (atPt (cells C 2) x).ncard + (atPt (edges C P) x).ncard +
      (if x ∈ complexVertices C \ frontier P then 1 else 0) =
    (atPt (cells C 1) x).ncard + (if x ∈ P then 1 else 0) := by
  have sb : atPt (edges C P) x ⊆ atPt (cells C 1) x :=
    fun _ h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩
  by_cases xp : x ∈ P
  swap
  · have z (i) : atPt (cells C i) x = ∅ :=
      eq_empty_of_forall_notMem fun _ h => xp (cell_sub t h.1.1 h.2)
    have b := eq_empty_of_subset_empty (sb.trans (z 1).subset)
    have nv : x ∉ complexVertices C := fun v => xp (cell_sub t v (mem_singleton x))
    simp [b,z,xp,nv]
  rw [if_pos xp]
  by_cases v : x ∈ complexVertices C
  · have a := atVertex t hc hn v
    by_cases b : x ∈ frontier P
    · have d : (atPt (edges C P) x).ncard = 2 := degree t hc hn b v
      rw [if_neg (fun h => h.2 b)]
      omega
    have e : atPt (edges C P) x = ∅ :=
      eq_empty_of_forall_notMem fun _ h => b (h.1.2.2 h.2)
    rw [e,ncard_empty] at a ⊢
    rw [if_pos (show x ∈ complexVertices C \ frontier P from ⟨v,b⟩)]
    omega
  rw [if_neg (fun h => v h.1),add_zero]
  rcases (atPt (cells C 1) x).eq_empty_or_nonempty with z|⟨F,f⟩
  · have b := eq_empty_of_subset_empty (sb.trans z.subset)
    obtain ⟨D,d,l,xd⟩ := cover t hc hn xp
    rw [z,b,ncard_empty,add_zero,zero_add]
    apply ncard_eq_one.mpr
    refine ⟨D,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨⟨d,l⟩,xd⟩)⟩
    intro G g
    by_contra ne
    have a : x ∈ G ∩ D := ⟨g.2,xd⟩
    have m := (meet t g.1.1 d a).1
    have k := cross_dim t g.1.1 d g.1.2 l ne a
    have p : affineDim (G ∩ D) ≠ 0 := by
      intro q
      have eq : G ∩ D = {x} := Subset.antisymm (fun _ y => dim_zero.mp q y a)
        (singleton_subset_iff.mpr a)
      exact v (show {x} ∈ C from eq ▸ m)
    exact (z.subset (show G ∩ D ∈ atPt (cells C 1) x from ⟨⟨m,by omega⟩,a⟩) : False)
  have e : atPt (cells C 1) x = {F} :=
    Subset.antisymm (fun _ g => Subset.antisymm (shared t v g f.1.1 f.2)
      (shared t v f g.1.1 g.2)) (singleton_subset_iff.mpr f)
  have eq : atPt (cells C 2) x = {D ∈ C | affineDim D = 2 ∧ F ⊆ D} :=
    Subset.antisymm (fun _ g => ⟨g.1.1,g.1.2,shared t v f g.1.1 g.2⟩)
      (fun _ g => ⟨⟨g.1,g.2.1⟩,g.2.2 f.2⟩)
  have a := edgeIncidence t hc hn F f.1.1 f.1.2
  rw [eq,e,ncard_singleton]
  by_cases b : F ⊆ frontier P
  · have u : atPt (edges C P) x = {F} := Subset.antisymm (sb.trans e.subset)
      (singleton_subset_iff.mpr ⟨⟨f.1.1,f.1.2,b⟩,f.2⟩)
    rw [a.1 b,u,ncard_singleton]
  have u : atPt (edges C P) x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro G g
    have r : G = F := e.subset (sb g)
    exact b (r ▸ g.1.2.2)
  rw [u,ncard_empty,a.2 b]

omit t hc hn
open Classical
noncomputable section

/-- A finite family of closed intervals can be counted by jumps from the left.
The same sample immediately to the left works for all intervals in the family. -/
lemma intervalCount {ι : Type} {S : Set ι} (fs : S.Finite)
    (R : (ι → ℤ) →+ ℤ) (loc : ∀ f g, EqOn f g S → R f = R g)
    (A : ι → Set ℝ) (ha : ∀ i ∈ S, IsCompact (A i) ∧ Convex ℝ (A i))
    (h : ∀ x, R (fun i => if x ∈ A i then 1 else 0) = 0) :
    R (fun i => if (A i).Nonempty then 1 else 0) = 0 := by
  let J := fun x : ℝ => fun i => if IsLeast (A i) x then (1 : ℤ) else 0
  let I := fun x : ℝ => fun i => if x ∈ A i then (1 : ℤ) else 0
  have jump (x : ℝ) : R (J x) = 0 := by
    have ev : ∀ᶠ y in 𝓝[<] x, ∀ i ∈ S, J x i = I x i - I y i := by
      apply fs.eventually_all.mpr
      intro i hi
      obtain ⟨c,v⟩ := ha i hi
      by_cases a : x ∈ A i
      · by_cases b : IsLeast (A i) x
        · filter_upwards [eventually_mem_nhdsWithin] with y hy
          have n : y ∉ A i := fun k => (not_le.mpr (show y < x from hy)) (b.2 k)
          simp [J,I,b,a,n]
        have u : ∃ z ∈ A i, z < x := by
          by_contra! g
          exact b ⟨a,fun _ k => g _ k⟩
        obtain ⟨z,hz,l⟩ := u
        filter_upwards [eventually_mem_nhdsWithin,
          (eventually_gt_nhds l).filter_mono nhdsWithin_le_nhds] with y hy yb
        have m := v.ordConnected.out hz a (show y ∈ Icc z x from ⟨yb.le,(show y < x from hy).le⟩)
        simp [J,I,a,b,m]
      filter_upwards [(c.isClosed.isOpen_compl.eventually_mem a).filter_mono
        nhdsWithin_le_nhds] with y hy
      have n : ¬ IsLeast (A i) x := fun w => a w.1
      simp [J,I,n,a,show y ∉ A i from hy]
    obtain ⟨y,hy⟩ := ev.exists
    rw [loc (J x) (I x - I y) (fun i hi => hy i hi),map_sub,h,h,sub_self]
  let L := fs.toFinset.image (fun i => sInf (A i))
  have eq : EqOn (fun i => if (A i).Nonempty then (1 : ℤ) else 0) (∑ x ∈ L, J x) S := by
    intro i hi
    rw [Finset.sum_apply]
    by_cases a : (A i).Nonempty
    · obtain ⟨z,hz⟩ := (ha i hi).1.exists_isLeast a
      have m : z ∈ L := Finset.mem_image.mpr ⟨i,fs.mem_toFinset.mpr hi,hz.csInf_eq⟩
      rw [Finset.sum_eq_single_of_mem z m]
      · simp [J,hz,a]
      intro y _ ne
      simp [J,show ¬ IsLeast (A i) y from fun k => ne (k.unique hz)]
    simp [J,a,show ∀ x, ¬ IsLeast (A i) x from fun x b => a ⟨x,b.1⟩]
  rw [loc _ _ eq,map_sum]
  exact Finset.sum_eq_zero fun x _ => jump x

lemma planeCount {S : Set (Set V)} (fs : S.Finite)
    (R : (Set V → ℤ) →+ ℤ) (loc : ∀ f g, EqOn f g S → R f = R g)
    (ha : ∀ D ∈ S, IsCompact D ∧ Convex ℝ D ∧ D.Nonempty)
    (h : ∀ x, R (fun D => if x ∈ D then 1 else 0) = 0) :
    R (fun _ => 1) = 0 := by
  let p : StrongDual ℝ V := EuclideanSpace.proj 0
  let q : StrongDual ℝ V := EuclideanSpace.proj 1
  rw [loc _ (fun D => if (p '' D).Nonempty then 1 else 0)
    (fun D d => (ite_eq_left ((ha D d).2.2.image p)).symm)]
  apply intervalCount fs R loc (fun D => p '' D)
  · exact fun D d => ⟨(ha D d).1.image p.continuous,(ha D d).2.1.linear_image p.toLinearMap⟩
  intro a
  let F := fun D : Set V => D ∩ {x | p x = a}
  rw [loc _ (fun D => if (q '' F D).Nonempty then 1 else 0) (by
    intro D _
    have e : a ∈ p '' D ↔ (q '' F D).Nonempty := by
      rw [image_nonempty]; rfl
    simp [e])]
  apply intervalCount fs R loc (fun D => q '' F D)
  · intro D d
    exact ⟨((ha D d).1.inter_right (isClosed_eq p.continuous continuous_const)).image q.continuous,
      ((ha D d).2.1.inter (convex_hyperplane p.isLinear a)).linear_image q.toLinearMap⟩
  intro b
  let x : V := !₂[a,b]
  have e (D : Set V) : b ∈ q '' F D ↔ x ∈ D := by
    constructor
    · rintro ⟨y,⟨yd,ya⟩,yb⟩
      have eq : y = x := by
        ext i
        fin_cases i
        · exact ya
        · exact yb
      exact eq ▸ yd
    exact fun xd => ⟨x,⟨xd,rfl⟩,rfl⟩
  simp_rw [e]
  exact h x

def total {α : Type} (s : Finset α) (f : α → Set V) : (Set V → ℤ) →+ ℤ :=
  ∑ i ∈ s, Pi.evalAddMonoidHom (fun _ => ℤ) (f i)

lemma total_apply {α : Type} (s : Finset α) (f : α → Set V) (g : Set V → ℤ) :
    total s f g = ∑ i ∈ s, g (f i) := by
  rw [total,AddMonoidHom.finset_sum_apply]
  rfl

lemma total_local {α : Type} (s : Finset α) (f : α → Set V) {g h : Set V → ℤ}
    (eq : EqOn g h (insert P C)) (sub : ∀ i ∈ s, f i ∈ C) :
    total s f g = total s f h := by
  rw [total_apply,total_apply]
  exact Finset.sum_congr rfl fun i hi => eq (mem_insert_of_mem _ (sub i hi))

lemma total_point {S : Set (Set V)} (fs : S.Finite) (x : V) :
    total fs.toFinset id (fun D => if x ∈ D then 1 else 0) = (atPt S x).ncard := by
  rw [total_apply]
  have h := congrArg (Nat.cast : ℕ → ℤ) (sumTest fs (fun D => x ∈ D))
  simpa [atPt] using h

include t hc hn in
lemma euler :
    (cells C 2).ncard + (edges C P).ncard + (complexVertices C \ frontier P).ncard =
      (cells C 1).ncard + 1 := by
  let W := complexVertices C \ frontier P
  have fw : W.Finite := (vf t).sdiff
  let R : (Set V → ℤ) →+ ℤ :=
    total (cf t 2).toFinset id + total (bf t).toFinset id +
    total fw.toFinset (fun x => {x}) - total (cf t 1).toFinset id -
    Pi.evalAddMonoidHom (fun _ => ℤ) P
  have a : R (fun _ => 1) = 0 := by
    apply planeCount (t.1.1.insert P)
    · intro g h eq
      have b (i) : total (cf t i).toFinset id g = total (cf t i).toFinset id h :=
        total_local _ _ eq fun _ d => ((cf t i).mem_toFinset.mp d).1
      have c : total (bf t).toFinset id g = total (bf t).toFinset id h :=
        total_local _ _ eq fun _ d => ((bf t).mem_toFinset.mp d).1
      have d : total fw.toFinset (fun x => {x}) g = total fw.toFinset (fun x => {x}) h :=
        total_local _ _ eq fun _ d => (fw.mem_toFinset.mp d).1
      have p : g P = h P := eq (mem_insert _ _)
      simp only [R,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,b,c,d]
      rw [show Pi.evalAddMonoidHom (fun _ : Set V => ℤ) P g = g P from rfl,p]
      rfl
    · intro D hd
      rcases hd with rfl|h
      · exact ⟨compact_hull t,hc,hn.mono interior_subset⟩
      exact ⟨compact_cell t h,cv t h,(t.1.2.1 _ h).2⟩
    intro x
    have w : total fw.toFinset (fun y => {y}) (fun D => if x ∈ D then 1 else 0) =
        if x ∈ W then 1 else 0 := by simp [total_apply]
    simp only [R,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,total_point,w]
    change _ - (if x ∈ P then (1 : ℤ) else 0) = 0
    have m := congrArg (Nat.cast : ℕ → ℤ) (localIdentity t hc hn x)
    push_cast at m
    unfold W
    linarith
  simp only [R,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,total_apply,
    Finset.sum_const,nsmul_eq_mul,mul_one] at a
  change _ - (1 : ℤ) = 0 at a
  rw [ncard_eq_toFinset_card _ (cf t 2),ncard_eq_toFinset_card _ (bf t),
    ncard_eq_toFinset_card _ fw,ncard_eq_toFinset_card _ (cf t 1)]
  omega

end

theorem counts :
  ∀ {C : Set (Set (E 2))} {P : Set (E 2)}, IsTriangulation C P →
    Convex ℝ P → (interior P).Nonempty →
    let n := (complexVertices C).ncard
    let h := (complexVertices C ∩ frontier P).ncard
    let e := complexFaceCount C 1
    let f := complexFaceCount C 2
    {F ∈ C | affineDim F = 1 ∧ F ⊆ frontier P}.ncard = h ∧
    3 * f + h = 2 * e ∧
    (f : ℝ) * Real.pi = 2 * ((n : ℝ) - h) * Real.pi + ((h : ℝ) - 2) * Real.pi := by

  intro C P t hc hn n h e f
  have bd : (edges C P).ncard = h := (boundaryEdges t hc hn).2
  have side : 3 * f + h = 2 * e := by
    have a := flags t hc hn (fun _ => True) (fun _ _ => trivial) 3
      (fun D d _ => by simpa using (triEdges t d.1 d.2).1)
    simpa [← bd, f,e,complexFaceCount,cells] using a
  refine ⟨bd,side,?_⟩
  have u : f + h + (complexVertices C \ frontier P).ncard = e + 1 := by
    rw [← bd]
    exact euler t hc hn
  have v : h + (complexVertices C \ frontier P).ncard = n :=
    ncard_inter_add_ncard_sdiff_eq_ncard _ _ (vf t)
  have r : f + h + 2 = 2 * n := by omega
  have r' : (f : ℝ) + h + 2 = 2 * n := by exact_mod_cast r
  linear_combination Real.pi * r'

end A056.Geometry.Planar
