import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseFilter
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_8

noncomputable section
namespace JointTopology.Decomposition
open SmoothManifolds ModelData MorseData HandleData SmoothHandle MorseFilter Set Filter Topology
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {l b : ℝ}

set_option maxHeartbeats 700000

def coord {A : Set M} (D : Domain S A) : D.body.X ≃ₜ A :=
  D.emb.toHomeomorph.trans (Homeomorph.setCongr D.image)

lemma back {A : Set M} (D : Domain S A) (x : A) :
    D.i ((coord D).symm x) = x.val :=
  congrArg Subtype.val ((coord D).apply_symm_apply x)

lemma renameStage {A B : Set M} (D : Domain S A) (E : Domain S B)
    (H : A ≃ₜ B) (h : ∀ x, matchesAt (RegularSlab.restricted S A)
      (RegularSlab.restricted S B) H x) :
    ∃ F, IsDiffeomorphism D.body.smooth E.body.smooth F ∧
      ∀ x, E.i (F x) = (H (coord D x)).val := by
  let F := (coord D).trans (H.trans (coord E).symm)
  have eq (x) : E.i (F x) = (H (coord D x)).val := back E _
  have m : ∀ x, matchesAt (charts D.body.smooth) (charts E.body.smooth) F x := by
    intro x d s g z _
    refine (D.induced _ d s g z rfl).trans (Iff.trans ?_ (E.induced _ d s (F ∘ g) z rfl).symm)
    have e : E.i ∘ (F ∘ g) = Subtype.val ∘ (H ∘ (coord D ∘ g)) := funext fun y => eq _
    rw [e]
    exact h _ d s (coord D ∘ g) z rfl
  refine ⟨F,⟨DGlue.smoothOfMatches F.continuous m,F.symm,
    DGlue.smoothOfMatches F.symm.continuous ?_,F.symm_apply_apply,F.apply_symm_apply⟩,eq⟩
  intro x d s g z _
  have h' := m _ d s (F.symm ∘ g) z rfl
  rw [show F ∘ (F.symm ∘ g) = g from funext fun _ => F.apply_symm_apply _] at h'
  exact h'.symm

variable {I : Type u} {W : Body.{u} n} {i : I → W.X} {P Q : Set I} {j : I → M}

/-- The marking on the original product agrees in ambient coordinates on Q.
Only its bottom P must avoid the attaching feet and rounding zones. -/
def Reached (P Q : Set I) (W : Body.{u} n) (i : I → W.X) (j : I → M)
    {A : Set M} (D : Domain S A) : Prop :=
  ∃ ks g, Nonempty (Presentation P W i ks D.body g) ∧ EqOn (D.i ∘ g) j Q

lemma regular [CompactSpace M] (hf : IsSmoothReal S f) (hl : l < b)
    (hd : Disjoint (slab f l b) (boundary S))
    (h : ∀ x ∈ slab f l b, ¬ IsCritical S f x)
    (D : Domain S (sublevel f l)) (E : Domain S (sublevel f b))
    (hr : Reached P Q W i j D) {c : ℝ} (hc₀ : c < l) (low : ∀ x ∈ Q, f (j x) ≤ c) :
    Reached P Q W i j E := by
  have hc := HandleBlock.scalarCont hf
  obtain ⟨H,fix,m⟩ := (RegularSlab.interior S f l b hd hl hf
    (isClosed_Icc.preimage hc).isCompact h).2
    (Set.disjoint_left.mpr fun x (hx : f x = l) => Set.disjoint_left.mp hd ⟨hx.ge,hx.le.trans hl.le⟩)
    {x | c < f x} (isOpen_lt continuous_const hc) (fun x hx => hc₀.trans_le hx.1)
  obtain ⟨F,hF,e⟩ := renameStage D E H m
  obtain ⟨ks,g,⟨pr⟩,eg⟩ := hr
  refine ⟨ks,F ∘ g,⟨.rename pr F hF⟩,?_⟩
  intro x hx
  have ex : D.i (g x) = j x := eg hx
  exact (e _).trans ((fix (coord D (g x)) (by
    change ¬ c < f (D.i (g x))
    rw [ex]
    exact (low x hx).not_gt)).trans ex)

/-- Start at t, possibly below the recorded left endpoint l. This allows
us to shrink each isolated slab to a radius supplied by the handle theorem
and absorb both leftover regular intervals in adjacent steps. -/
lemma assemble [CompactSpace M] (hm : IsMorse S f)
    {L : List (M × ℕ)} {bound : M → ℝ} (st : Steps S f bound b l L)
    {c : ℝ} (pq : P ⊆ Q) (low : ∀ x ∈ Q, f (j x) ≤ c)
    (E : Domain S (sublevel f b)) {t : ℝ} (D : Domain S (sublevel f t))
    (hr : Reached P Q W i j D) (ct : c < t) (tl : t ≤ l)
    (hd : Disjoint (slab f t b) (boundary S))
    (gap : ∀ x ∈ slab f t l, ¬ IsCritical S f x) :
    Reached P Q W i j E := by
  induction st generalizing t with
  | @finish l lt _ _ free =>
    apply regular hm.1 (tl.trans_lt lt) hd _ D E hr ct low
    intro x hx
    rcases le_total (f x) l with h|h
    · exact gap x ⟨hx.1,h⟩
    · exact free x ⟨h,hx.2⟩
  | @next l p k r tail pos _ gl ub _ _ free crit idx only _ ih =>
    have main : slab f (f p - r) (f p + r) ⊆ slab f t b :=
      fun x hx => ⟨(tl.trans gl.le).trans hx.1,hx.2.trans ub.le⟩
    obtain ⟨q,_,model,ev⟩ := CriticalChange.handle S f p r hm.1 (hm.2 p crit) idx pos
      (isClosed_Icc.preimage (HandleBlock.scalarCont hm.1)).isCompact
      (fun x hx => ⟨Set.disjoint_left.mp hd (main hx),only x hx⟩)
    obtain ⟨ε,ep,er,blk,_,_,_,C,T,H,F,hF,fix⟩ := ev.exists
    have h₁ : t < f p - ε := by linarith
    have h₂ : f p + ε < b := by linarith
    have a₁ : Reached P Q W i j T.A := by
      apply regular hm.1 h₁ (Set.disjoint_left.mpr fun x hx => Set.disjoint_left.mp hd ⟨hx.1,hx.2.trans (by linarith)⟩)
        _ D T.A hr ct low
      intro x hx h
      rcases le_total (f x) l with h'|h'
      · exact gap x ⟨hx.1,h'⟩ h
      rcases le_total (f x) (f p - r) with h''|h''
      · exact free x ⟨h',h''⟩ h
      have e := only x ⟨h'',hx.2.trans (by linarith)⟩ h
      subst x
      linarith [show f p ≤ f p - ε from hx.2]
    obtain ⟨ks,g,⟨pr⟩,eg⟩ := a₁
    have below (x) (hx : x ∈ Q) : f (T.A.i (g x)) ≤ f p - r := by
      rw [show T.A.i (g x) = j x from eg hx]
      exact (low x hx).trans (by linarith)
    have away : Disjoint (g '' P) (range H.foot) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨z,hz⟩
      have hh := below x (pq hx)
      rw [← hz,H.wallMap] at hh
      have eq := (blk.bounds (wall z)).1
      linarith
    have safe : Disjoint ((H.step.old ∘ g) '' P) H.step.rounding.zone := by
      rw [Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩
      exact (fix _ (below x (pq hx))).2
    apply ih T.T _ (by linarith) (by linarith)
      (Set.disjoint_left.mpr fun x hx => Set.disjoint_left.mp hd ⟨le_trans (by linarith) hx.1,hx.2⟩)
    · intro x hx h
      have e := only x ⟨le_trans (by linarith) hx.1,hx.2⟩ h
      subst x
      linarith [show f p + ε ≤ f p from hx.1]
    · exact ⟨_,_,⟨.rename (.attach pr H.step away safe) F hF⟩,
        fun x hx => (fix _ (below x hx)).1.trans (eg hx)⟩

lemma run [CompactSpace M] (hm : IsMorse S f) (fil : Filtration S f l b)
    {c : ℝ} (pq : P ⊆ Q) (low : ∀ x ∈ Q, f (j x) ≤ c) (cl : c < l)
    (D : Domain S (sublevel f l)) (E : Domain S (sublevel f b))
    (hr : Reached P Q W i j D) (free : ∀ x, f x = l → ¬ IsCritical S f x) :
    Reached P Q W i j E := by
  obtain ⟨_,_,_,st⟩ := fil.2.2 (fun _ => 1) (fun _ _ => one_pos)
  exact assemble hm st pq low E D hr cl le_rfl fil.2.1
    (fun x hx => free x (le_antisymm hx.2 hx.1))

theorem finiteClosed : Contracts.HandleDecomposition.finiteClosedType.{u} := by
  intro n W
  let := W.closed.1
  obtain ⟨_,hd,sep⟩ := Differential.morseGeneric W.smooth W.closed.2
  let := Separation.scalarSmoothTopology W.smooth
  let z : MorseOpen.Functions W.smooth := ⟨fun _ => 0,scalarContDiff_const _ _ _⟩
  obtain ⟨f,_,hf⟩ := mem_closure_iff_nhds.mp (hd z) univ univ_mem
  obtain ⟨g,_,hg,inj,_⟩ := (sep f hf).2 univ univ_mem
  obtain ⟨l,b,lo,hi,_,fil⟩ := closedFiltration W g.val hg ⟨(sep g hg).1,inj⟩
  obtain ⟨D⟩ : Nonempty (Domain W.smooth (sublevel g.val l)) := by
    rw [lo]
    exact Domains.domain (by simp) (by simp)
  let E : Domain W.smooth (sublevel g.val b) :=
    ⟨W.toBody,id,IsEmbedding.id,by rw [range_id,hi],fun _ _ _ _ _ _ => Iff.rfl,
      by rw [hi]; simp⟩
  let i : ULift.{u} Empty → D.body.X := fun x => x.down.elim
  let j : ULift.{u} Empty → W.X := fun x => x.down.elim
  have start : Reached ∅ ∅ D.body i j D := ⟨[],i,⟨.start _ _⟩,by simp⟩
  obtain ⟨ks,h,pr,_⟩ := run hg fil (empty_subset _) (fun _ hx => hx.elim)
    (sub_lt_self l one_pos) D E start (fun x hx => False.elim
      (Set.notMem_empty x (lo.subset (show x ∈ sublevel g.val l from hx.le))))
  have eq : h = j := funext fun x => x.down.elim
  subst h
  exact ⟨ks,D.body,⟨fun x => Set.notMem_empty _ (lo.subset (Tube.inDomain D x))⟩,pr⟩

section Ends
variable {A B : Closed.{u} n} {V : Body.{u} (n+1)} {ι : A.X → V.X}
    (J : Collar A.smooth V ι)

include J in
lemma compactEnd : IsCompact (range ι) := by
  let := A.closed.1
  have e : ι = J.j ∘ (fun x => (x,⟨0,le_rfl,J.pos⟩)) := funext fun x => (J.base x).symm
  rw [e]
  exact isCompact_range (J.product.1.continuous.comp (continuous_id.prodMk continuous_const))

/-- Restrict the collar inside a chosen neighborhood of its base while
retaining the end formula in the original coordinates. -/
lemma shorten {U : Set V.X} (ho : IsOpen U) (hu : range ι ⊆ U) :
    ∃ K : Collar A.smooth V ι, range K.j ⊆ U ∧
      ∀ g, EndFormula K g → EndFormula J g := by
  let := A.closed.1
  let z : Ico (0:ℝ) J.width := ⟨0,le_rfl,J.pos⟩
  obtain ⟨R,T,_,ot,hR,hT,h⟩ := generalized_tube_lemma
    (isCompact_univ (X := A.X)) (isCompact_singleton (x := z))
    (ho.preimage J.product.1.continuous) (by
      rintro ⟨x,t⟩ ⟨_,ht⟩
      change t = z at ht
      subst t
      exact hu ⟨x,(J.base x).symm⟩)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ot z (hT (mem_singleton z))
  let r := min J.width δ
  have hr : 0 < r := lt_min J.pos hδ
  let a : Ico (0:ℝ) r → Ico (0:ℝ) J.width :=
    fun t => ⟨t.val,t.property.1,t.property.2.trans_le (min_le_left _ _)⟩
  have ha : IsOpenEmbedding a := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal,?_⟩
    have eq : range a = {t | t.val < r} := by
      ext t
      exact ⟨by rintro ⟨t,rfl⟩; exact t.property.2,fun ht => ⟨⟨t.val,t.property.1,ht⟩,rfl⟩⟩
    rw [eq]
    exact isOpen_lt continuous_subtype_val continuous_const
  let K : Collar A.smooth V ι :=
    ⟨r,hr,J.j ∘ Prod.map id a,J.base,fun p => J.inward _,
      J.product.1.comp (IsOpenEmbedding.id.prodMap ha),
      fun _ _ _ g x _ => J.product.2 _ _ _ (Prod.map id a ∘ g) x rfl⟩
  refine ⟨K,?_,?_⟩
  · rintro _ ⟨⟨x,t⟩,rfl⟩
    apply h (a := (x,a t))
    refine ⟨hR (mem_univ _),hball ?_⟩
    change dist t.val (0:ℝ) < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact t.property.2.trans_le (min_le_right _ _)
  · rintro g ⟨e,d,hd,H⟩
    refine ⟨e,min d r,lt_min hd hr,?_⟩
    intro p hp
    exact H (p.1,⟨p.2.val,p.2.property.1,(lt_min_iff.mp hp).2⟩) (lt_min_iff.mp hp).1

variable {C : Cobordism A B}
lemma chooseMorse (P : Collared C) :
    ∃ f, IsMorse C.W.smooth f ∧ Separated C.W.smooth f ∧
      (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ EndFormula P.left f ∧
      EndFormula P.right (fun x => 1 - f x) := by
  let := C.compact
  let := C.W.smooth.topologicalManifold.hausdorff
  have hd : Disjoint (range C.incoming.map) (range C.outgoing.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact Set.disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext e⟩
  obtain ⟨U,T,o,v,u,t,h⟩ := normal_separation (compactEnd P.left).isClosed
    (compactEnd P.right).isClosed hd
  obtain ⟨L,hl,l⟩ := shorten P.left o u
  obtain ⟨R,hr,r⟩ := shorten P.right v t
  obtain ⟨f,d,pos,_,_,a,b,rangeF,_,e,g,m,fin,inj⟩ :=
    Differential.relativeMorse C ⟨L,R⟩ (h.mono hl hr)
  refine ⟨f,m,⟨fin,inj⟩,fun x => rangeF (mem_univ x),l _ ⟨e,d,pos,a⟩,
    r _ ⟨?_,d,pos,?_⟩⟩
  · rw [← g]
    ext x
    change 1 - f x = 0 ↔ f x = 1
    rw [sub_eq_zero,eq_comm]
  · intro p hp
    change 1 - f (R.j p) = _
    rw [show f (R.j p) = 1 - p.2.val from b p hp]
    ring

/-- Recover the foot immersion from the two-sided plot condition.
The test domain is the image of the foot in a target chart. -/
lemma plotEmbedding {m : ℕ} {X : Body.{u} n} {Y : Body.{u} m} {u : X.X → Y.X}
    (e : IsEmbedding u) (h : ∀ x, matchesAt (charts X.smooth) (charts Y.smooth) u x) :
    IsSmoothEmbedding X.smooth Y.smooth u := by
  have sm : IsSmooth X.smooth Y.smooth u := by
    intro x
    apply (Tube.goodIff (X := X) (S := Y.smooth) u x).mpr
    intro c hc hx
    apply (h _ n _ c.symm (c x) rfl).mp
    apply (DGlue.testChart X.smooth hc _ _ _ (c.map_target (c.map_source hx))).mpr
    exact ⟨c.symm.continuousAt (c.map_source hx),univ,isOpen_univ,mem_univ _,id,
      contDiff_id.contDiffOn,(c.open_target.eventually_mem (c.map_source hx)).mono
        fun _ hy => congrArg Subtype.val (c.right_inv hy).symm⟩
  refine ⟨sm,e.injective,?_,e.toHomeomorph,fun _ => rfl⟩
  intro x
  obtain ⟨c,hc,hx⟩ := X.smooth.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := Y.smooth.smoothStructure.property.1.1 (u x)
  apply SliceStructures.immersion_of_coordinate_retraction _ _ _ sm x c d hc hd hx hy
  classical
  let v := fun y => (d (u y)).val
  let s := v '' (u ⁻¹' d.source)
  let z : s := ⟨v x,x,hy,rfl⟩
  let g : s → X.X := fun p => p.property.choose
  have spec (p : s) : u (g p) ∈ d.source ∧ v (g p) = p.val := p.property.choose_spec
  have recover (p : s) (y) (hy : u y ∈ d.source) (eq : p.val = v y) : g p = y :=
    e.injective (d.injOn (spec p).1 hy (Subtype.ext ((spec p).2.trans eq)))
  have ct : ContinuousAt (d ∘ (u ∘ g)) z :=
    IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuousAt_subtype_val.congr (Eventually.of_forall fun p => (spec p).2.symm))
  have cg : ContinuousAt (u ∘ g) z :=
    ((d.symm.continuousAt (d.map_source (spec z).1)).comp (f := d ∘ (u ∘ g)) ct).congr
      (Eventually.of_forall fun p => d.left_inv (spec p).1)
  have plot := (h _ m s g z rfl).mpr ((DGlue.testChart Y.smooth hd s (u ∘ g) z
    (spec z).1).mpr ⟨cg,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
      Eventually.of_forall fun p => (spec p).2.symm⟩)
  obtain ⟨U,o,mem,G,dG,eq⟩ := plot.2 c hc (by rw [recover z x hy rfl]; exact hx)
  refine ⟨U,o,mem,G,dG,?_⟩
  have cv : ContinuousAt v x :=
    continuousAt_subtype_val.comp ((d.continuousAt hy).comp e.continuous.continuousAt)
  obtain ⟨O,hO,op,mz⟩ := mem_nhds_iff.mp eq
  obtain ⟨R,hr,rfl⟩ := isOpen_induced_iff.mp op
  filter_upwards [cv.eventually (hr.eventually_mem (show v x ∈ R from mz)),
    e.continuous.continuousAt.eventually (d.open_source.eventually_mem hy)] with y hR hY
  let p : s := ⟨v y,y,hY,rfl⟩
  exact (show G (v y) = (c (g p)).val from hO (a := p) hR).trans
    (congrArg (fun w => (c w).val) (recover p y hY rfl))

variable {t : ℝ} {g : V.X → ℝ}

lemma strip (ht : 0 < t) (tr : Truncated J g t) :
    ∃ k : A.X × unitInterval → V.X, IsEmbedding k ∧
      (∀ z, matchesAt (pair (charts A.smooth) (ambient Subtype.val)) (charts V.smooth) k z) ∧
      range k = sublevel g t ∧ (∀ z, g (k z) = t * z.2.val) ∧
      ∀ z (s : Ico (0:ℝ) J.width), s.val = t * z.2.val → k z = J.j (z.1,s) := by
  let := V.smooth.topologicalManifold.hausdorff
  let := A.closed.1
  have h (r : unitInterval) : t * r.val ≤ t := mul_le_of_le_one_right ht.le r.property.2
  let w : unitInterval → Ico (0:ℝ) J.width :=
    fun r => ⟨t*r.val,mul_nonneg ht.le r.property.1,(h r).trans_lt tr.1⟩
  have ew : IsEmbedding w := (Continuous.isClosedEmbedding
    (show Continuous w from (continuous_const.mul continuous_subtype_val).subtype_mk _)
    (fun _ _ e => Subtype.ext (mul_left_cancel₀ ht.ne' (congrArg Subtype.val e)))).isEmbedding
  let k := J.j ∘ Prod.map (id : A.X → A.X) w
  refine ⟨k,J.product.1.isEmbedding.comp (IsEmbedding.id.prodMap ew),?_,?_,
    fun z => tr.2.2 _ (h z.2),?_⟩
  · intro z d s f x _
    refine Iff.trans ?_ (J.product.2 _ d s (Prod.map id w ∘ f) x rfl)
    apply and_congr Iff.rfl
    constructor
    · rintro ⟨U,o,m,F,hF,e⟩
      exact ⟨U,o,m,fun y => t*F y,contDiffOn_const.mul hF,
        e.mono fun y hy => congrArg (t * ·) hy⟩
    · rintro ⟨U,o,m,F,hF,e⟩
      refine ⟨U,o,m,fun y => t⁻¹*F y,contDiffOn_const.mul hF,?_⟩
      filter_upwards [e] with y hy
      change F y.val = t * (f y).2.val at hy
      exact (congrArg (t⁻¹ * ·) hy).trans (inv_mul_cancel_left₀ ht.ne' _)
  · rw [tr.2.1]
    apply Set.Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      exact ⟨(z.1,w z.2),h z.2,rfl⟩
    · rintro _ ⟨⟨x,s⟩,hs,rfl⟩
      let r : unitInterval := ⟨s.val/t,div_nonneg s.property.1 ht.le,(div_le_one ht).mpr hs⟩
      have eq : w r = s := Subtype.ext (mul_div_cancel₀ _ ht.ne')
      exact ⟨(x,r),congrArg (fun y => J.j (x,y)) eq⟩
  · intro z s hs
    exact congrArg (fun y => J.j (z.1,y)) (show w z.2 = s from Subtype.ext hs.symm)

def rev (A : Closed.{u} n) : A.X × unitInterval → A.X × unitInterval :=
  Prod.map id unitInterval.symm

lemma reversed (A : Closed.{u} n) (z) :
    matchesAt (pair (charts A.smooth) (ambient Subtype.val))
      (pair (charts A.smooth) (ambient Subtype.val)) (rev A) z := by
  intro d s f x _
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨U,o,m,F,hF,e⟩
    exact ⟨U,o,m,fun y => 1-F y,contDiffOn_const.sub hF,
      e.mono fun y hy => congrArg (1 - ·) hy⟩
  · rintro ⟨U,o,m,F,hF,e⟩
    refine ⟨U,o,m,fun y => 1-F y,contDiffOn_const.sub hF,?_⟩
    filter_upwards [e] with y hy
    change F y.val = 1 - (f y).2.val at hy
    exact (congrArg (1 - ·) hy).trans (sub_sub_cancel _ _)

lemma atFront (hf : Continuous f) {x} (hx : x ∈ frontier (sublevel f l)) : f x = l := by
  refine le_antisymm ((show IsClosed (sublevel f l) from
    isClosed_le hf continuous_const).frontier_subset hx) ?_
  by_contra! h
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((isOpen_lt hf (continuous_const (y := l))).mem_nhds h) fun y hy => (show f y < l from hy).le))

lemma subDomain (hf : IsSmoothReal S f)
    (h : ∀ x, f x = l → x ∉ boundary S ∧ ¬ IsCritical S f x) :
    Nonempty (Domain S (sublevel f l)) := by
  apply Domains.domain (isClosed_le (HandleBlock.scalarCont hf) continuous_const).frontier_subset
  intro x hx
  have eq := atFront (HandleBlock.scalarCont hf) hx
  exact ⟨(h x eq).1,Domains.height hf (h x eq).2 eq (Eventually.of_forall fun _ => Iff.rfl)⟩

lemma endpoints {L : List (M × ℕ)} {bound : M → ℝ} (st : Steps S f bound b l L) :
    (∀ x, f x = l → ¬ IsCritical S f x) ∧ (∀ x, f x = b → ¬ IsCritical S f x) := by
  induction st with
  | finish lt _ _ h =>
    exact ⟨fun x e => h x ⟨e.ge,e.le.trans lt.le⟩,fun x e => h x ⟨lt.le.trans e.ge,e.le⟩⟩
  | next _ _ gap _ _ _ h _ _ _ _ ih =>
    exact ⟨fun x e => h x ⟨e.ge,e.le.trans gap.le⟩,ih.2⟩

lemma liftMap {K : Set M} (D : Domain S K) {Z : Type u} [TopologicalSpace Z]
    (P : Plots Z) (v : Z → M) (e : IsEmbedding v) (m : ∀ z, matchesAt P (charts S) v z)
    (r : range v ⊆ K) :
    ∃ w : Z → D.body.X, IsEmbedding w ∧ (∀ z, matchesAt P (charts D.body.smooth) w z) ∧
      ∀ z, D.i (w z) = v z := by
  let w := fun z => (coord D).symm ⟨v z,r (mem_range_self z)⟩
  have eq : D.i ∘ w = v := funext fun _ => back D _
  refine ⟨w,D.emb.of_comp_iff.mp (by rw [eq]; exact e),?_,congrFun eq⟩
  intro z d s g x _
  refine Iff.trans ?_ (D.induced _ d s (w ∘ g) x rfl).symm
  rw [← Function.comp_assoc,eq]
  exact m _ d s g x rfl

lemma initial (ht : 0 < t) (tr : Truncated J g t) (D : Domain V.smooth (sublevel g t)) :
    ∃ i : A.X × unitInterval → D.body.X, initialProduct A D.body i ∧
      (∀ z, g (D.i (i z)) = t * z.2.val) ∧
      ∀ z (s : Ico (0:ℝ) J.width), s.val = t * z.2.val → D.i (i z) = J.j (z.1,s) := by
  obtain ⟨k,e,m,r,h,p⟩ := strip J ht tr
  obtain ⟨i,ei,mi,eq⟩ := liftMap D _ k e m r.subset
  have sur : Function.Surjective i := by
    intro x
    obtain ⟨z,hz⟩ := r.symm.subset (Tube.inDomain D x)
    exact ⟨z,D.emb.injective ((eq z).trans hz)⟩
  exact ⟨i,⟨⟨ei.isOpenEmbedding_of_surjective sur,mi⟩,sur⟩,
    fun z => (congrArg g (eq z)).trans (h z),fun z s hs => (eq z).trans (p z s hs)⟩

/-- Use reversed collar time. The new foot is the frontier at the upper
cut and is separated from the inherited boundary of the sublevel. -/
lemma finalLayer (ht : 0 < t) (tr : Truncated J (fun x => 1 - g x) t)
    (hf : Continuous g) (hd : ∀ x, g x = 1-t → x ∉ boundary V.smooth)
    (D : Domain V.smooth (sublevel g (1-t))) :
    ∃ L : Layer D.body V A, L.old = D.i ∧
      (∀ x, g (D.i (L.foot x).val) = 1-t) ∧
      ∀ x (r : unitInterval) (s : Ico (0:ℝ) J.width), s.val = t * (1-r.val) →
        L.strip (x,r) = J.j (x,s) := by
  obtain ⟨k,e,m,r,h,p⟩ := strip J ht tr
  let u := k ∘ rev A
  have eu : IsEmbedding u :=
    e.comp (IsEmbedding.id.prodMap unitInterval.symmHomeomorph.isEmbedding)
  have mu : ∀ z, matchesAt (pair (charts A.smooth) (ambient Subtype.val)) (charts V.smooth) u z :=
    fun _ d s f x _ => (reversed A _ d s f x rfl).trans (m _ d s (rev A ∘ f) x rfl)
  have height (z) : g (u z) = 1 - t + t*z.2.val := by
    have e' : 1 - g (u z) = t*(1-z.2.val) := h (rev A z)
    linarith
  have meet (z) : u z ∈ range D.i ↔ z.2 = 0 := by
    rw [D.image]
    change g (u z) ≤ 1-t ↔ _
    rw [height]
    constructor
    · intro h'
      apply Subtype.ext
      change z.2.val = 0
      nlinarith [z.2.property.1]
    · intro hz
      rw [hz]
      simp
  have cover : range u ∪ range D.i = univ := by
    rw [D.image]
    apply Set.eq_univ_of_forall
    intro y
    by_cases hy : g y ≤ 1-t
    · exact Or.inr hy
    obtain ⟨z,rfl⟩ := r.symm.subset (show 1 - g y ≤ t by linarith)
    exact Or.inl ⟨rev A z,congrArg k (Prod.ext rfl (unitInterval.symm_symm z.2))⟩
  let v := fun x : A.X => u (x,0)
  let := A.closed.1
  let := A.smooth.topologicalManifold.hausdorff
  have ev : IsEmbedding v := eu.comp
    ((continuous_id.prodMk continuous_const).isClosedEmbedding
      (fun _ _ e => congrArg Prod.fst e)).isEmbedding
  have mv : ∀ x, matchesAt (charts A.smooth) (charts V.smooth) v x := by
    intro x d s f y _
    refine Iff.trans ?_ (mu _ d s (fun z => (f z,0)) y rfl)
    exact ⟨fun H => ⟨H,univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩,
      And.left⟩
  obtain ⟨w,ew,mw,eq⟩ := liftMap D _ v ev mv (by
    rintro _ ⟨x,rfl⟩
    rw [← D.image]
    exact (meet (x,0)).mpr rfl)
  have hw (x) : g (D.i (w x)) = 1-t := by
    rw [eq]
    simpa using height (x,0)
  have bw (x) : w x ∈ boundary D.body.smooth := by
    apply (Tube.faceMem D _).mpr
    refine Or.inr ⟨subset_closure (Tube.inDomain D _),?_⟩
    intro hi
    rw [eq] at hi
    have co : Continuous (fun r : unitInterval => u (x,r)) :=
      eu.continuous.comp (continuous_const.prodMk continuous_id)
    have nh : ∀ᶠ r : unitInterval in 𝓝[>] 0, u (x,r) ∈ sublevel g (1-t) :=
      (co.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hi)).filter_mono nhdsWithin_le_nhds
    let := nhdsGT_neBot_of_exists_gt (a := (0:unitInterval)) ⟨1,zero_lt_one⟩
    obtain ⟨s,hs,hpos⟩ := (nh.and (self_mem_nhdsWithin (s := Ioi (0:unitInterval)))).exists
    exact (show (0:unitInterval) < s from hpos).ne ((meet (x,s)).mp (D.image.symm.subset hs)).symm
  let foot := fun x => (⟨w x,bw x⟩ : boundary D.body.smooth)
  have ran : range foot = {x | g (D.i x.val) = 1-t} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact hw x
    · intro hy
      change g (D.i y.val) = 1-t at hy
      obtain ⟨⟨x,s⟩,hs⟩ := r.symm.subset (show 1 - g (D.i y.val) ≤ t by linarith)
      have e' := h (x,s)
      change 1 - g (k (x,s)) = t * s.val at e'
      rw [hs,hy] at e'
      have one : s = 1 := Subtype.ext (show s.val = 1 by nlinarith)
      subst s
      refine ⟨x,Subtype.ext (D.emb.injective ?_)⟩
      change D.i (w x) = _
      rw [eq]
      simpa [v,u,rev] using hs
  have cl : IsClopen (range foot) := by
    rw [ran]
    refine ⟨isClosed_eq (hf.comp (D.emb.continuous.comp continuous_subtype_val)) continuous_const,?_⟩
    have eq' : {x : boundary D.body.smooth | g (D.i x.val) = 1-t} =
        (D.i ∘ Subtype.val) ⁻¹' (boundary V.smooth)ᶜ := by
      ext x
      refine ⟨hd _,fun h' => ?_⟩
      rcases (Tube.faceMem D x.val).mp x.property with hh|hh
      · exact False.elim (h' hh.2)
      · exact atFront hf hh
    rw [eq']
    exact (isClosed_intrinsicBoundary V.smooth).isOpen_compl.preimage
      (D.emb.continuous.comp continuous_subtype_val)
  refine ⟨⟨D.i,foot,cl,plotEmbedding (X := A.toBody) (Y := D.body) ew mw,
    DGlue.embeddingOfMatches D.emb (DGlue.smoothOfMatches D.emb.continuous D.induced) D.induced,
    u,eu,mu,fun x => (eq x).symm,meet,cover,?_⟩,rfl,hw,fun x r s => p (rev A (x,r)) s⟩
  intro z
  have le : t * (1 - z.2.val) ≤ t := mul_le_of_le_one_right ht.le (by linarith [z.2.property.1])
  let s : Ico (0:ℝ) J.width :=
    ⟨t * (1-z.2.val),mul_nonneg ht.le (sub_nonneg.mpr z.2.property.2),le.trans_lt tr.1⟩
  rw [show u z = J.j (z.1,s) from p (rev A z) s rfl,J.inward]
  change t * (1-z.2.val) = 0 ↔ z.2 = 1
  rw [mul_eq_zero,or_iff_right ht.ne',sub_eq_zero]
  exact ⟨fun h => Subtype.ext h.symm,fun h => by rw [h]; rfl⟩

theorem finiteRelative : Contracts.HandleDecomposition.finiteRelativeType.{u} := by
  intro n A B C J
  let := C.compact
  obtain ⟨f,hm,hs,rangeF,hL,hR⟩ := chooseMorse J
  obtain ⟨t,ht,_,lt,left,right,fil⟩ :=
    relativeFiltration J f hm hs rangeF hL hR 1 one_pos
  obtain ⟨_,_,_,st⟩ := fil.2.2 (fun _ => 1) (fun _ _ => one_pos)
  obtain ⟨lo,hi⟩ := endpoints st
  have away (x) (e : f x = 1-t) : x ∉ boundary C.W.smooth :=
    Set.disjoint_left.mp fil.2.1 ⟨lt.le.trans e.ge,e.le⟩
  obtain ⟨D⟩ := subDomain (l := t) hm.1 (fun x e =>
    ⟨Set.disjoint_left.mp fil.2.1 ⟨e.ge,e.le.trans lt.le⟩,lo x e⟩)
  obtain ⟨E⟩ := subDomain hm.1 (fun x e => ⟨away x e,hi x e⟩)
  obtain ⟨i,prod,height,hj⟩ := initial J.left ht left D
  let P := {z : A.X × unitInterval | z.2 = 0}
  let Q := {z : A.X × unitInterval | z.2.val ≤ 1/2}
  have pq : P ⊆ Q := by
    intro z hz
    change z.2 = 0 at hz
    change z.2.val ≤ 1/2
    rw [hz]
    norm_num
  have small : ∀ z ∈ Q, f ((D.i ∘ i) z) ≤ t/2 := by
    intro z hz
    rw [Function.comp_apply,height]
    nlinarith [show z.2.val ≤ 1/2 from hz]
  have start : Reached P Q D.body i (D.i ∘ i) D := ⟨[],i,⟨.start _ _⟩,fun _ _ => rfl⟩
  obtain ⟨ks,j,pr,eq⟩ := run hm fil pq small (by linarith) D E start lo
  obtain ⟨L,hOld,hFoot,hStrip⟩ :=
    finalLayer J.right ht right (HandleBlock.scalarCont hm.1) away E
  refine ⟨ks,D.body,E.body,i,j,L,prod,pr,?_,⟨t,ht,right.1,hStrip⟩,
    t,1/2,ht,by norm_num,by norm_num,by linarith [left.1],?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨x,hx⟩
    have h := small z (pq hz)
    rw [← eq (pq hz),Function.comp_apply,← hx,Function.comp_apply,hFoot] at h
    linarith
  · intro x r s hr he
    rw [hOld]
    exact (eq (show (x,r) ∈ Q from hr)).trans (hj (x,r) s he)

end Ends
end JointTopology.Decomposition
