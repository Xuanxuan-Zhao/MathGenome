import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLevelIsotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeRimAlign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderGerms
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideCommute
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideBatchExchange

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Batching
open JointTopology HandleData MorseData Set Filter Topology Exchange
universe u
variable {d k q i j n m : ℕ} {C : Region.{u} d} {H K J : Height C}
  {a b c l r : ℝ} {g f : C.W.X → C.W.X → Prop}

def LocalChange (H K : Height C) (a b : ℝ) :=
  Fixed H K a b ∧ ∀ t ∉ Ioo a b, level K.h t = level H.h t

theorem LocalChange.weaken (h : LocalChange H K a b) (hl : l ≤ a) (hr : b ≤ r) :
    LocalChange H K l r := by
  obtain ⟨⟨U,o,m,s,e,w⟩,v⟩ := h
  exact ⟨⟨U,o,fun _ hx => m (fun z => hx (Ioo_subset_Ioo hl hr z)),s,e,w⟩,
    fun t ht => v t (fun z => ht (Ioo_subset_Ioo hl hr z))⟩

theorem LocalChange.trans (h : LocalChange H K a b) (k : LocalChange K J a b) :
    LocalChange H J a b := by
  obtain ⟨⟨U,o,m,⟨s,hs⟩,e,w⟩,v⟩ := h
  obtain ⟨⟨V,p,n,⟨t,ht⟩,f,y⟩,z⟩ := k
  refine ⟨⟨U ∩ V,o.inter p,?_,⟨min s t,fun x hx =>
    ⟨hs x (lt_min_iff.mp hx).1,ht x (lt_min_iff.mp hx).2⟩⟩,
    fun _ hx => (f hx.2).trans (e hx.1),?_⟩, fun u hu => (z u hu).trans (v u hu)⟩
  · intro x hx
    refine ⟨m hx,n ?_⟩
    change K.h x ∉ _
    rwa [e (m hx)]
  intro x hx
  have hy := y x hx.2
  rw [e hx.1] at hy
  exact hy.and (w x hx.1) |>.mono fun _ h => h.1.trans h.2

theorem LocalChange.keep (h : LocalChange H K a b) (sep : r ≤ a ∨ b ≤ l) :
    Preserved H K l r := by
  obtain ⟨⟨U,o,m,_,e,_⟩,v⟩ := h
  intro t ht
  have out : t ∉ Ioo a b := fun z => sep.elim (fun h => z.1.not_ge (ht.2.trans h))
    (fun h => z.2.not_ge (h.trans ht.1))
  refine ⟨v t out,fun x hx => e.eventuallyEq_of_mem (o.mem_nhds (m ?_))⟩
  change H.h x ∉ _
  rwa [show H.h x = t from hx]

theorem inc (B : Batch H k a b n g) : a < b :=
  (Preserved.batches (K := H) (fun _ _ => ⟨rfl,fun _ _ => .rfl⟩) B).1

theorem localSwap (P : Piece H a b k q) (Q : Piece H b c i j)
    (apart : Disjoint (range P.free) (range Q.foot)) :
    ∃ (K : Height C) (t : ℝ), LocalChange H K a c ∧
      Nonempty (Piece K a t i j) ∧ Nonempty (Piece K t c k q) := by
  obtain ⟨P',Q',S,_,pg,_,qf,_,_,p⟩ := prepare P Q apart
  have dis : Disjoint (range P'.free) (range Q'.foot) := by rwa [pg,qf]
  obtain ⟨K,e,fixed⟩ := p.realize
  obtain ⟨blocks⟩ := markedBlocks dis p
  obtain ⟨R,T,_⟩ := exchangeProducts dis p blocks e
  exact ⟨K,cut a b c,⟨fixed,by rw [e]; exact S.outsideLevel⟩,⟨R⟩,⟨T⟩⟩

/-- The only simultaneous positioning needed for merging is to move the
last free face of a single piece off the following batch's entire domain defect. -/
def Position (C : Region.{u} d) :=
  ∀ {H : Height C} {a b c k q i n g} (_P : Piece H a b k q),
    Batch H i b c n g → i ≤ k →
    ∃ D : Piece H a b k q, ∀ y ∈ range D.free, ∃ z, g y z

theorem merge (pos : Position C) (L : Batch H k a b n g) (R : Batch H k b c m f) :
    ∃ h, Batch H k a c (n+m) h := by
  induction L generalizing c m f with
  | single P =>
    obtain ⟨D,hD⟩ := pos P R le_rfl
    refine ⟨_,.join (.single D) R ?_⟩
    intro y hy
    by_cases h : y ∈ range D.free
    · exact .inr (hD y h)
    obtain ⟨x,hx,e⟩ := liftTop D hy h
    exact .inl ⟨x.val,hx,h,(x,last D),rfl,rfl,e⟩
  | join L M _ il im =>
    obtain ⟨_,B⟩ := im R
    rw [Nat.add_assoc]
    exact il B

theorem count (B : Batch H k a b n g) : 0 < n := by
  induction B with
  | single => exact Nat.one_pos
  | join _ _ _ l r => exact Nat.add_pos_left l _

theorem preparePair (pos : Position C) (P : Piece H a b k q) (Q : Piece H b c i j)
    (le : i ≤ k) : ∃ D : Piece H a b k q, Disjoint (range D.free) (range Q.foot) := by
  obtain ⟨D,hD⟩ := pos P (.single Q) le
  refine ⟨D,disjoint_left.mpr ?_⟩
  intro y hy
  obtain ⟨z,hz⟩ := hD y hy
  exact hz.1

/-- Internal swaps also need equality of whole level preimages outside
the slab. Use the schedule from the disjoint exchange to retain this. -/
theorem switch (pos : Position C) (L : Batch H k a b n g) (R : Batch H i b c m f)
    (le : i ≤ k) :
    ∃ (K : Height C) (t : ℝ), ∃ g' f', LocalChange H K a c ∧
      Batch K i a t m g' ∧ Batch K k t c n f' := by
  generalize eq : n + m = N
  induction N using Nat.strong_induction_on generalizing H a b c n m g f
  rename_i N ih
  cases L with
  | @join a u b n₁ n₂ g₁ g₂ A B _ =>
    obtain ⟨K,v,_,_,s,D,E⟩ := ih _ (by have ha := count A; have hb := count B; omega) B R rfl
    have A' := ((s.keep (.inl le_rfl)).batches A).2
    obtain ⟨J,t,_,_,z,F,G⟩ := ih _ (by have ha := count A; have hb := count B; omega) A' D rfl
    have E' := ((z.keep (.inr le_rfl)).batches E).2
    obtain ⟨h,T⟩ := merge pos G E'
    exact ⟨J,t,_,h,(s.weaken (inc A).le le_rfl).trans (z.weaken le_rfl (inc E).le),F,T⟩
  | single P =>
    cases R with
    | @join b u c m₁ m₂ f₁ f₂ A B _ =>
      obtain ⟨K,v,_,_,s,D,E⟩ := ih _ (by have ha := count A; have hb := count B; omega) (.single P) A rfl
      have B' := ((s.keep (.inr le_rfl)).batches B).2
      obtain ⟨J,t,_,_,z,F,G⟩ := ih _ (by have ha := count A; have hb := count B; omega) E B' rfl
      have D' := ((z.keep (.inl le_rfl)).batches D).2
      obtain ⟨h,T⟩ := merge pos D' F
      exact ⟨J,t,h,_,(s.weaken le_rfl (inc B).le).trans (z.weaken (inc D).le le_rfl),T,G⟩
    | single Q =>
      obtain ⟨D,dis⟩ := preparePair pos P Q le
      obtain ⟨K,t,s,⟨A⟩,⟨B⟩⟩ := localSwap D Q dis
      exact ⟨K,t,_,_,s,.single A,.single B⟩

theorem descent (pos : Position C) (L : Batch H k a b n g) (R : Batch H i b c m f)
    (le : i ≤ k) :
    ∃ K : Height C, Fixed H K a c ∧ Runs K a c [(i,m),(k,n)] ∧
      (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧
      (∀ ys, Runs H c 1 ys → Runs K c 1 ys) := by
  by_cases h : n + m = 2
  · cases L with
    | join A B _ => have := count A; have := count B; have := count R; omega
    | single P =>
      cases R with
      | join A B _ => have := count A; have := count B; omega
      | single Q =>
        obtain ⟨D,dis⟩ := preparePair pos P Q le
        obtain ⟨K,t,A,B,s,_,_,_,_,outside⟩ := commuteDisjoint D Q dis
        exact ⟨K,s,.cons (.single A) (.cons (.single B) (.nil _)),outside⟩
  obtain ⟨K,t,_,_,s,A,B⟩ := switch pos L R le
  exact ⟨K,s.1,.cons A (.cons B (.nil _)),fun _ => (s.keep (.inl le_rfl)).runs,
    fun _ => (s.keep (.inr le_rfl)).runs⟩

theorem assemble (pos : ∀ {d} (C : Region.{u} d), Position C) : exchangeType.{u} := by
  intro d C H a b c x y g f L R le
  unfold swapOrMerge
  split
  next e =>
    rw [← e] at R
    obtain ⟨_,T⟩ := merge (pos C) L R
    exact ⟨H,⟨univ,isOpen_univ,subset_univ _,⟨H.width,fun _ _ => mem_univ _⟩,
      fun _ _ => rfl,fun _ _ => Eventually.of_forall fun _ => rfl⟩,
      .cons T (.nil _),fun _ => id,fun _ => id⟩
  next => exact descent (pos C) L R le

end IndexGeometry.TOP08.SideMorse.Batching

namespace IndexGeometry.TOP08.SideMorse.Batching
open JointTopology HandleData MorseData Set Filter Topology Exchange
open SmoothManifolds.ModelData
open scoped ContDiff
universe u
variable {d k q i j n m : ℕ} {C : Region.{u} d} {H : Height C}
  {a b c l r : ℝ}

abbrev Cylinder (H : Height C) (b : ℝ) := level H.h b × unitInterval

def liftIso (F : Isotopy H b) : Cylinder H b ≃ₜ Cylinder H b :=
  F.smooth.2.1.toHomeomorphOfSurjective F.smooth.1.2

theorem liftTime (F : Isotopy H b) (x) : (liftIso F x).2 = x.2 := rfl

def reverseIso (F : Isotopy H b) : Isotopy H b where
  move p := ((liftIso F).symm p).1
  start x := congrArg Prod.fst ((liftIso F).symm_apply_eq.mpr
    (show (x,(0:unitInterval)) = liftIso F (x,0) from Prod.ext (F.start x).symm rfl))
  smooth := by
    have eq : (fun p => (((liftIso F).symm p).1,p.2)) = (liftIso F).symm := by
      funext p
      exact Prod.ext rfl (congrArg Prod.snd ((liftIso F).apply_symm_apply p)).symm
    dsimp only
    rw [eq]
    refine ⟨(liftIso F).symm.bijective,(liftIso F).symm.isEmbedding,?_⟩
    intro z n s g x _
    have h := F.smooth.2.2 _ n s ((liftIso F).symm ∘ g) x rfl
    have e : (fun p => (F.move p,p.2)) = liftIso F := rfl
    rw [e,← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at h
    exact h.symm
  fixed := by
    obtain ⟨r,h⟩ := F.fixed
    exact ⟨r,fun p hp x hx t => congrArg Prod.fst ((liftIso F).symm_apply_eq.mpr
      (show (x,t) = liftIso F (x,t) from Prod.ext (h p hp x hx t).symm rfl))⟩

theorem undoIso (F : Isotopy H b) (x) (t) :
    (reverseIso F).move (F.move (x,t),t) = x :=
  congrArg Prod.fst ((liftIso F).symm_apply_apply (x,t))

theorem redoIso (F : Isotopy H b) (x) (t) :
    F.move ((reverseIso F).move (x,t),t) = x := by
  have e : ((reverseIso F).move (x,t),t) = (liftIso F).symm (x,t) :=
    Prod.ext rfl (congrArg Prod.snd ((liftIso F).apply_symm_apply (x,t))).symm
  rw [e]
  exact congrArg Prod.fst ((liftIso F).apply_symm_apply (x,t))

structure Band (H : Height C) (a b : ℝ) where
  l : ℝ
  r : ℝ
  lo : 0 ≤ l
  hi : r ≤ 1
  mid : b ∈ Ioo l r
  gap : (a+b)/2 < l
  reg : regular C H.h l r
  bump : ContDiffBump b
  sub : tsupport bump ⊆ Ioo l r

namespace Band
variable (B : Band H a b) (F : Isotopy H b)

theorem existsBand (P : Piece H a b k q) (Q : Piece H b c i j) :
    Nonempty (Band H a b) := by
  obtain ⟨l,hl,lb⟩ := exists_between (show (a+b)/2 < b by linarith [P.interval.2.1])
  obtain ⟨r,br,hr⟩ := exists_between (show b < (b+c)/2 by linarith [Q.interval.2.1])
  obtain ⟨δ,hδ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_Ioo.mem_nhds (show b ∈ Ioo l r from ⟨lb,br⟩))
  let u : ContDiffBump b := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  exact ⟨⟨l,r,by linarith [P.interval.1,P.interval.2.1],by linarith [Q.interval.2.1,Q.interval.2.2],
    ⟨lb,br⟩,hl,regularGap P Q hl hr,u,by rw [u.tsupport_eq]; exact sub⟩⟩

def time (t : ℝ) : unitInterval := ⟨B.bump t,B.bump.nonneg' t,B.bump.le_one⟩

def base (x : C.W.X) (hx : H.h x ∈ Icc B.l B.r) : level H.h b :=
  ⟨_,((H.flow.travel _ _ B.lo B.hi B.reg).1 x hx b (Ioo_subset_Icc_self B.mid)).1⟩

def act (x : C.W.X) : C.W.X :=
  if h : H.h x ∈ Icc B.l B.r then
    H.flow.move (F.move (B.base x h,B.time (H.h x))).val (H.h x)
  else x

theorem moveEq (x : level H.h b) {t} (ht : t ∈ Icc B.l B.r) :
    B.act F (H.flow.move x.val t) = H.flow.move (F.move (x,B.time t)).val t := by
  have hb : H.h x.val = b := x.property
  have m : H.h x.val ∈ Icc B.l B.r := hb.symm ▸ Ioo_subset_Icc_self B.mid
  obtain ⟨e,h⟩ := (H.flow.travel _ _ B.lo B.hi B.reg).1 _ m t ht
  have ht' : H.h (H.flow.move x.val t) ∈ Icc B.l B.r := e.symm ▸ ht
  have q : B.base _ ht' = x := Subtype.ext ((h _ (Ioo_subset_Icc_self B.mid)).trans
    ((congrArg (H.flow.move x.val) hb.symm).trans (H.flow.stay _)))
  unfold act
  rw [dite_eq_left ht',q,e]

theorem unpack {x} (hx : H.h x ∈ Icc B.l B.r) :
    H.flow.move (B.base x hx).val (H.h x) = x :=
  (((H.flow.travel _ _ B.lo B.hi B.reg).1 x hx _ (Ioo_subset_Icc_self B.mid)).2 _ hx).trans
    (H.flow.stay x)

theorem atTop (x : level H.h b) : B.act F x.val = (F.move (x,1)).val := by
  have h (z : level H.h b) : H.flow.move z.val b = z.val := by
    exact (congrArg (H.flow.move z.val) (show H.h z.val = b from z.property).symm).trans (H.flow.stay _)
  have eq := B.moveEq F x (Ioo_subset_Icc_self B.mid)
  rw [h,h,show B.time b = 1 from Subtype.ext B.bump.eventuallyEq_one.eq_of_nhds] at eq
  exact eq

theorem height (x) : H.h (B.act F x) = H.h x := by
  unfold act
  split
  next h =>
    apply ((H.flow.travel _ _ B.lo B.hi B.reg).1 _ _ _ h).1
    change H.h (F.move (B.base x h,B.time (H.h x))).val ∈ Icc B.l B.r
    rw [show H.h (F.move (B.base x h,B.time (H.h x))).val = b from (F.move _).property]
    exact Ioo_subset_Icc_self B.mid
  exact rfl

theorem undo (G : Isotopy H b) (inv : ∀ x t, G.move (F.move (x,t),t) = x) :
    Function.LeftInverse (B.act G) (B.act F) := by
  intro x
  by_cases h : H.h x ∈ Icc B.l B.r
  · have e := B.unpack h
    calc
      _ = B.act G (B.act F (H.flow.move (B.base x h).val (H.h x))) :=
        congrArg (fun y => B.act G (B.act F y)) e.symm
      _ = x := by rw [B.moveEq F _ h,B.moveEq G _ h,inv,e]
  simp only [act,dite_eq_right h]

theorem away {x} (h : H.h x ∉ tsupport B.bump) : B.act F x = x := by
  unfold act
  split
  next hx =>
    have z : B.time (H.h x) = 0 := Subtype.ext (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
    rw [z,F.start,B.unpack]
  exact rfl

abbrev PathSpace := level H.h b × Icc B.l B.r
def run (p : B.PathSpace) := H.flow.move p.1.val p.2.val
def twist (p : B.PathSpace) : B.PathSpace := (F.move (p.1,B.time p.2.val),p.2)

theorem represent {X : Type*} [TopologicalSpace X] {g : X → C.W.X} {x : X}
    (cg : ContinuousAt g x) :
    B.act F ∘ g =ᶠ[𝓝 x] g ∨
    ∃ u : X → B.PathSpace, B.run ∘ u =ᶠ[𝓝 x] g ∧ B.run ∘ (B.twist F ∘ u) =ᶠ[𝓝 x] B.act F ∘ g := by
  by_cases h : H.h (g x) ∈ Ioo B.l B.r
  · right
    let u (y : X) : B.PathSpace :=
      if hy : H.h (g y) ∈ Icc B.l B.r then (B.base _ hy,⟨_,hy⟩)
      else (B.base _ (Ioo_subset_Icc_self h),⟨_,Ioo_subset_Icc_self h⟩)
    have e : B.run ∘ u =ᶠ[𝓝 x] g := by
      filter_upwards [((heightContinuous H).continuousAt.comp cg).eventually
        (isOpen_Ioo.eventually_mem h)] with y hy
      have m : H.h (g y) ∈ Icc B.l B.r := Ioo_subset_Icc_self hy
      simp only [Function.comp_apply,u,dite_eq_left m,run,B.unpack]
    refine ⟨u,e,?_⟩
    filter_upwards [e] with y hy
    exact (B.moveEq F (u y).1 (u y).2.property).symm.trans (congrArg (B.act F) hy)
  left
  filter_upwards [((heightContinuous H).continuousAt.comp cg).eventually
    (isOpen_compl_iff.mpr (isClosed_tsupport B.bump) |>.eventually_mem
      (show H.h (g x) ∉ tsupport B.bump from fun z => h (B.sub z)))] with y hy
  exact B.away F hy

theorem continuous : Continuous (B.act F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases B.represent F (g := id) (x := x) continuousAt_id with e|⟨u,h,e⟩
  · exact continuousAt_id.congr e.symm
  have emb : IsEmbedding B.run :=
    ((H.flow.travel _ _ B.lo B.hi B.reg).2 _ (Ioo_subset_Icc_self B.mid)).1
  have cu : ContinuousAt u x := emb.isInducing.continuousAt_iff.mpr (continuousAt_id.congr h.symm)
  have ct : Continuous B.time := B.bump.continuous.subtype_mk _
  have cm : Continuous F.move := F.smooth.2.1.continuous.fst
  have cw : Continuous (B.twist F) :=
    (cm.comp (continuous_fst.prodMk (ct.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      continuous_snd
  exact (emb.continuous.continuousAt.comp (cw.continuousAt.comp cu)).congr e

theorem plot {n} {s : Set (Euclidean n)} {g : s → C.W.X} {x}
    (h : charts C.W.smooth s g x) : charts C.W.smooth s (B.act F ∘ g) x := by
  rcases B.represent F h.1 with e|⟨u,hg,e⟩
  · exact (DGlue.chartsCongr _ e).mpr h
  have mat := ((H.flow.travel _ _ B.lo B.hi B.reg).2 _ (Ioo_subset_Icc_self B.mid)).2.2
  have cu := (mat _ n s u x rfl).mpr ((DGlue.chartsCongr _ hg).mpr h)
  have ct : Quadratic.Germ (fun y => (u y).2.val) x := cu.2
  have cm := (F.smooth.2.2 _ n s (fun y => ((u y).1,B.time (u y).2.val)) x rfl).mp
    ⟨cu.1,ct.map B.bump.contDiff⟩
  exact (DGlue.chartsCongr _ e).mp ((mat _ n s (B.twist F ∘ u) x rfl).mp ⟨cm.1,cu.2⟩)

def iso : C.W.X ≃ₜ C.W.X where
  toFun := B.act F
  invFun := B.act (reverseIso F)
  left_inv := B.undo F _ (undoIso F)
  right_inv := B.undo _ F (redoIso F)
  continuous_toFun := B.continuous F
  continuous_invFun := B.continuous _

theorem matchAct {X : Type*} [TopologicalSpace X] {p : Plots X} {j : X → C.W.X}
    (h : ∀ z, matchesAt p (charts C.W.smooth) j z) (z) :
    matchesAt p (charts C.W.smooth) (B.act F ∘ j) z := by
  intro n s g x hx
  refine (h z n s g x hx).trans ⟨B.plot F,fun h' => ?_⟩
  have e := B.plot (reverseIso F) h'
  have eq : B.act (reverseIso F) ∘ ((B.act F ∘ j) ∘ g) = j ∘ g :=
    funext fun _ => B.undo F _ (undoIso F) _
  rwa [eq] at e

theorem side : ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
    ∀ t : unitInterval, B.act F (C.side (p,t)) = C.side (p,t) := by
  obtain ⟨r,h⟩ := F.fixed
  refine ⟨min r H.width,fun p hp t => ?_⟩
  obtain ⟨hr,hw⟩ := lt_min_iff.mp hp
  unfold act
  split
  next hx =>
    let u : unitInterval := ⟨b,B.lo.trans B.mid.1.le,B.mid.2.le.trans B.hi⟩
    have e : (B.base _ hx).val = C.side (p,u) := (H.side p hw t).2.2 u
    rw [h (p,u) hr _ e,B.unpack]
  exact rfl

theorem modify (P : Piece H a b k q) :
    ∃ D : Piece H a b k q, D.free = B.act F ∘ P.free := by
  have inj := (B.iso F).injective
  have emb : IsEmbedding (B.act F) := (B.iso F).isEmbedding
  have bot (x) (h : H.h x = a) : B.act F x = x :=
    B.away F (fun m => by have := (B.sub m).1; linarith [B.gap,P.interval.2.1])
  have foot : B.act F ∘ P.foot = P.foot :=
    funext fun p => bot _ (P.left.2.1 (mem_range_self p))
  refine ⟨{
    dim := P.dim
    interval := P.interval
    size := P.size
    pos := P.pos
    inner := B.act F ∘ P.inner
    emb := emb.comp P.emb
    smooth := B.matchAct F P.smooth
    time := fun z => (B.height F _).trans (P.time z)
    foot := P.foot
    free := B.act F ∘ P.free
    low := by
      intro p
      obtain ⟨z,h,e⟩ := P.low p
      exact ⟨z,h,(congrArg (B.act F) e).trans (congrFun foot p)⟩
    high := by
      intro p
      obtain ⟨z,h,e⟩ := P.high p
      exact ⟨z,h,congrArg (B.act F) e⟩
    left := P.left
    right := ⟨emb.comp P.right.1,by
      rintro _ ⟨p,rfl⟩
      exact (B.height F _).trans (show H.h (P.free p) = b from P.right.2.1 (mem_range_self p)),
      B.matchAct F P.right.2.2⟩
    critical := by
      obtain ⟨z,h,i,u⟩ := P.critical
      have e : B.act F (P.inner z) = P.inner z := by
        apply B.away
        intro m
        have v := (B.sub m).1
        rw [P.time,h] at v
        simp [QuadraticData.f] at v
        linarith [B.gap]
      refine ⟨z,h,?_⟩
      rw [Function.comp_apply,e]
      exact ⟨i,u⟩
    outer := B.act F ∘ P.outer
    exterior := ⟨emb.comp P.exterior.1,B.matchAct F P.exterior.2⟩
    start := fun p e => (bot _ ((P.height p).trans e)).trans (P.start p e)
    height := fun p => (B.height F _).trans (P.height p)
    cover := by
      rw [range_comp,range_comp,← image_union,P.cover]
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change H.h (B.act F y) ∈ Icc a b
        rwa [B.height]
      intro hx
      obtain ⟨y,rfl⟩ := (B.iso F).surjective x
      change H.h (B.act F y) ∈ Icc a b at hx
      rw [B.height] at hx
      exact ⟨y,hx,rfl⟩
    meet := fun z p => inj.eq_iff.trans (P.meet z p)
    fixed := by
      obtain ⟨r,h⟩ := P.fixed
      obtain ⟨s,t⟩ := B.side F
      refine ⟨min r s,fun p hp u hu => ?_⟩
      obtain ⟨hr,hs⟩ := lt_min_iff.mp hp
      obtain ⟨out,z,e,w⟩ := h p hr u hu
      exact ⟨fun ⟨v,hv⟩ => out ⟨v,inj (hv.trans (t p hs u).symm)⟩,z,
        (congrArg (B.act F) e).trans (t p hs u),w⟩
  },rfl⟩

end Band
end IndexGeometry.TOP08.SideMorse.Batching

namespace IndexGeometry.TOP08.SideMorse.Simultaneous
open JointTopology HandleData MorseData Set Filter Topology SmoothManifolds Surgery QuadraticData Crossing
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

-- Adapted from the parent draft. The extension now avoids an arbitrary
-- closed obstacle, so several compressions can be performed independently.
namespace Avoidance
abbrev Track (H : Height C) (b : ℝ) := level H.h b × unitInterval
abbrev trackPlots (H : Height C) (b : ℝ) : Plots (Track H b) :=
  pair (plotsOn C _) (ambient Subtype.val)

/-- A diffeomorphism of the track preserving time and supported over
a compact portion of the open level. -/
structure Motion (H : Height C) (b : ℝ) where
  e : Track H b ≃ₜ Track H b
  smooth : ∀ z, matchesAt (trackPlots H b) (trackPlots H b) e z
  time : ∀ p, (e p).2 = p.2
  start : ∀ x, e (x,0) = (x,0)
  support : ∃ K : Set C.W.X, IsCompact K ∧ ∀ x t, x.val ∉ K → e (x,t) = (x,t)

def Motion.inverse (F : Motion H b) : Motion H b where
  e := F.e.symm
  smooth := by
    intro z n s g x h
    have test := F.smooth _ n s (F.e.symm ∘ g) x rfl
    rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at test
    exact test.symm
  time p := (F.time (F.e.symm p)).symm.trans (by rw [Homeomorph.apply_symm_apply])
  start x := F.e.symm_apply_eq.mpr (F.start x).symm
  support := by
    obtain ⟨K,hK,h⟩ := F.support
    exact ⟨K,hK,fun x t hx => F.e.symm_apply_eq.mpr (h x t hx).symm⟩

def Motion.thenDo (F G : Motion H b) : Motion H b where
  e := F.e.trans G.e
  smooth z n s g x h := (F.smooth _ n s g x h).trans
    (G.smooth _ n s (F.e ∘ g) x rfl)
  time p := (G.time _).trans (F.time p)
  start x := by rw [Homeomorph.trans_apply,F.start,G.start]
  support := by
    obtain ⟨K,hK,h⟩ := F.support
    obtain ⟨L,hL,m⟩ := G.support
    refine ⟨_,hK.union hL,fun x t hx => ?_⟩
    rw [Homeomorph.trans_apply,h x t (fun e => hx (.inl e)),m x t (fun e => hx (.inr e))]

def Motion.isotopy (F : Motion H b) : Isotopy H b where
  move p := (F.e p).1
  start x := congrArg Prod.fst (F.start x)
  smooth := by
    have eq : (fun p => ((F.e p).1,p.2)) = F.e := funext fun p => Prod.ext rfl (F.time p).symm
    dsimp only
    rw [eq]
    exact ⟨F.e.bijective,F.e.isEmbedding,F.smooth⟩
  fixed := by
    obtain ⟨K,hK,h⟩ := F.support
    obtain ⟨r,m⟩ := C.escape K hK
    exact ⟨r,fun p hp x hx t => congrArg Prod.fst (h x t (by rw [hx]; exact m p hp))⟩

def Compress (H : Height C) (b : ℝ) (j : Wall i k → C.W.X)
    (z : V k) (δ : ℝ) : Prop :=
  ∃ F : Motion H b, ∀ x : level H.h b, x.val ∈ range j →
    ∃ v : Wall i k, ‖v.2.val-z‖ < δ ∧ (F.e (x,1)).1.val = j v
end Avoidance
namespace Avoidance
variable {k : ℕ}
open scoped ContDiff

/-- A smooth isotopy of the whole normal space, expressed as a
diffeomorphism of space-time. The bound is uniform in time. -/
structure Squeeze (k : ℕ) (R : ℝ) where
  e : (V k × ℝ) ≃ₜ (V k × ℝ)
  smooth : ContDiff ℝ ∞ e
  back : ContDiff ℝ ∞ e.symm
  time : ∀ p, (e p).2 = p.2
  start : ∀ x, e (x,0) = (x,0)
  fixed : ∀ x t, R ≤ ‖x‖ → e (x,t) = (x,t)

variable {R : ℝ}

theorem smallStep (hR : 1 < R) (z : V k) :
    ∃ (F : Squeeze k R) (s : ℝ), 0 < s ∧ s < 1 ∧
      ∀ x, ‖x‖ ≤ 1 → F.e (x,1) = (s • x + (1-s) • z,1) := by
  let χ : ContDiffBump (0 : V k) := ⟨1,R,zero_lt_one,hR⟩
  let ψ : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,by norm_num⟩
  let f := fun p : ℝ × V k × ℝ =>
    let u := p.1 * p.2.2 * χ p.2.1 * ψ p.2.2
    ((1-u) • p.2.1 + u • z,p.2.2)
  have sm : ContDiff ℝ ∞ f := by
    have c : ContDiff ℝ ∞ χ := χ.contDiff
    have m : ContDiff ℝ ∞ ψ := ψ.contDiff
    unfold f
    fun_prop
  have out (t : ℝ) (x : V k) (y : ℝ) (h : R ≤ ‖x‖) : f (t,x,y) = (x,y) := by
    have e : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact h)
    simp [f,e]
  have near := BallTube.RimAlignment.ambientStep f
    ((isCompact_closedBall (0:V k) R).prod (isCompact_closedBall (0:ℝ) 2))
    (a := 0) (fun x => by simp [f])
    (fun t p hp => by
      by_cases h : R ≤ ‖p.1‖
      · exact out t _ _ h
      have e : ψ p.2 = 0 := ψ.zero_of_le_dist (le_of_not_gt fun m =>
        hp ⟨mem_closedBall_zero_iff.mpr (not_le.mp h).le,m.le⟩)
      simp [f,e]) (fun _ _ => ⟨univ,isOpen_univ,mem_univ _,sm.contDiffOn⟩)
  obtain ⟨u,hu,sub⟩ := Metric.nhds_basis_ball.mem_iff.mp near
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min hu zero_lt_one)
  obtain ⟨tu,t1⟩ := lt_min_iff.mp lt
  obtain ⟨F,eq,fw,bw⟩ := sub (show t ∈ Metric.ball (0:ℝ) u by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos ht]; exact tu)
  refine ⟨⟨F,fw,bw,fun p => by rw [eq],fun x => by rw [eq]; simp [f],
    fun x y h => (eq _).trans (out _ _ _ h)⟩,1-t,sub_pos.mpr t1,by linarith,?_⟩
  intro x hx
  have e : χ x = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
  have h : ψ 1 = 1 := ψ.one_of_mem_closedBall (by simp [ψ])
  change F (x,1) = _
  rw [eq]; simp [f,e,h]

def Squeeze.id (k : ℕ) (R : ℝ) : Squeeze k R :=
  ⟨Homeomorph.refl _,contDiff_id,contDiff_id,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

def Squeeze.trans (F G : Squeeze k R) : Squeeze k R where
  e := F.e.trans G.e
  smooth := G.smooth.comp F.smooth
  back := F.back.comp G.back
  time p := (G.time _).trans (F.time p)
  start x := by rw [Homeomorph.trans_apply,F.start,G.start]
  fixed x t h := by rw [Homeomorph.trans_apply,F.fixed x t h,G.fixed x t h]

theorem squeeze (hR : 1 < R) (z : V k) (hz : ‖z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Squeeze k R, ∀ x, ‖x‖ ≤ 1 →
      ‖(F.e (x,1)).1‖ ≤ 1 ∧ ‖(F.e (x,1)).1 - z‖ < δ := by
  obtain ⟨S,s,hs,lt,step⟩ := smallStep hR z
  have iter (n : ℕ) : ∃ F : Squeeze k R, ∀ x, ‖x‖ ≤ 1 →
      ‖(F.e (x,1)).1‖ ≤ 1 ∧ ‖(F.e (x,1)).1 - z‖ ≤ s^n * 2 := by
    induction n with
    | zero =>
      refine ⟨.id _ _,fun x hx => ⟨hx,?_⟩⟩
      change ‖x-z‖ ≤ _
      linarith [norm_sub_le x z]
    | succ n ih =>
      obtain ⟨F,h⟩ := ih
      refine ⟨F.trans S,fun x hx => ?_⟩
      obtain ⟨m,e⟩ := h x hx
      let y := (F.e (x,1)).1
      have eq : (F.trans S).e (x,1) = (s • y + (1-s) • z,1) :=
        (congrArg S.e (show F.e (x,1) = (y,1) from Prod.ext rfl (F.time _))).trans (step y m)
      rw [eq]
      constructor
      · exact mem_closedBall_zero_iff.mp ((convex_closedBall (0 : V k) 1)
          (mem_closedBall_zero_iff.mpr m) (mem_closedBall_zero_iff.mpr hz)
          hs.le (sub_nonneg.mpr lt.le) (by ring))
      change ‖s • y + (1-s) • z - z‖ ≤ _
      rw [show s • y + (1-s) • z - z = s • (y-z) by module,
        norm_smul,Real.norm_eq_abs,abs_of_pos hs,pow_succ]
      exact (mul_le_mul_of_nonneg_left e hs.le).trans_eq (by ring)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) lt
  obtain ⟨F,h⟩ := iter n
  exact ⟨F,fun x hx => ⟨(h x hx).1,(h x hx).2.trans_lt (by linarith)⟩⟩

end Avoidance

namespace Avoidance
open ReorderData.Lower
variable {H : Height C} {a b c : ℝ} {i j k q : ℕ} {R r : ℝ}

abbrev Tube (i k : ℕ) (r : ℝ) := HandleData.Sphere i × Metric.ball (0 : V k) r
abbrev tubePlots (i k : ℕ) (r : ℝ) : Plots (Tube i k r) :=
  pair (ambient Subtype.val) (ambient Subtype.val)
abbrev TubeTrack (i k : ℕ) (r : ℝ) := Tube i k r × unitInterval
abbrev ttPlots (i k : ℕ) (r : ℝ) : Plots (TubeTrack i k r) :=
  pair (tubePlots i k r) (ambient Subtype.val)
def includeWall (hr : 1 < r) (p : Wall i k) : Tube i k r :=
  (p.1,⟨p.2.val,mem_ball_zero_iff.mpr (p.2.property.trans_lt hr)⟩)

structure Extended (H : Height C) (b : ℝ) (w : Wall i k → C.W.X) where
  radius : ℝ
  large : 1 < radius
  chart : Tube i k radius → level H.h b
  product : openProduct (tubePlots i k radius) (plotsOn C _) chart
  onWall : ∀ p, (chart (includeWall large p)).val = w p

def Squeeze.inverse (F : Squeeze k R) : Squeeze k R where
  e := F.e.symm
  smooth := F.back
  back := F.smooth
  time p := (F.time (F.e.symm p)).symm.trans (by rw [Homeomorph.apply_symm_apply])
  start x := F.e.symm_apply_eq.mpr (F.start x).symm
  fixed x t h := F.e.symm_apply_eq.mpr (F.fixed x t h).symm

def Squeeze.act (F : Squeeze k R) (hr : R < r) (p : TubeTrack i k r) :
    TubeTrack i k r :=
  ((p.1.1,⟨(F.e (p.1.2.val,p.2.val)).1,by
    apply mem_ball_zero_iff.mpr
    by_contra! h
    let y := F.e (p.1.2.val,p.2.val)
    have m : F.e y = y := F.fixed y.1 y.2 (hr.le.trans h)
    have eq : y = (p.1.2.val,p.2.val) := F.e.injective m
    exact (mem_ball_zero_iff.mp p.1.2.property).not_ge
      ((congrArg (fun v : V k × ℝ => ‖v.1‖) eq) ▸ (show r ≤ ‖y.1‖ from h))⟩),p.2)

theorem Squeeze.undo (F : Squeeze k R) (hr : R < r) (p : TubeTrack i k r) :
    F.inverse.act hr (F.act hr p) = p := by
  have h : ((F.act hr p).1.2.val,(F.act hr p).2.val) = F.e (p.1.2.val,p.2.val) :=
    Prod.ext rfl (F.time (p.1.2.val,p.2.val)).symm
  exact Prod.ext (Prod.ext rfl (Subtype.ext (congrArg Prod.fst
    ((congrArg F.e.symm h).trans (F.e.symm_apply_apply _))))) rfl

theorem Squeeze.cont (F : Squeeze k R) (hr : R < r) :
    Continuous (F.act (i := i) hr) := by
  unfold act
  fun_prop

def Squeeze.move (F : Squeeze k R) (hr : R < r) (i : ℕ) :
    TubeTrack i k r ≃ₜ TubeTrack i k r where
  toFun := F.act hr
  invFun := F.inverse.act hr
  left_inv := F.undo hr
  right_inv := F.inverse.undo hr
  continuous_toFun := F.cont hr
  continuous_invFun := F.inverse.cont hr

theorem Squeeze.push (F : Squeeze k R) (hr : R < r)
    {n} {s : Set (ModelData.Euclidean n)} {g : s → TubeTrack i k r} {x : s}
    (h : ttPlots i k r s g x) : ttPlots i k r s (F.act hr ∘ g) x := by
  refine ⟨⟨h.1.1,?_⟩,h.2⟩
  have p : ambient (fun p : TubeTrack i k r => (p.1.2.val,p.2.val)) s g x :=
    (Quadratic.ambientPair g).mpr ⟨h.1.2,h.2⟩
  exact Surgery.Radial.ambient_comp p isOpen_univ (mem_univ _) F.smooth.fst.contDiffOn

theorem Squeeze.product (F : Squeeze k R) (hr : R < r) (i : ℕ) :
    openProduct (ttPlots i k r) (ttPlots i k r) (F.move hr i) := by
  refine ⟨(F.move hr i).isOpenEmbedding,?_⟩
  intro z n s g x _
  refine ⟨fun h => F.push hr h,fun h => ?_⟩
  have e := F.inverse.push hr (g := F.act hr ∘ g) h
  rw [show F.inverse.act hr ∘ F.act hr ∘ g = g from funext fun _ => F.undo hr _] at e
  exact e


theorem trackGerms (H : Height C) (b : ℝ) : GermPlots (trackPlots H b) := by
  intro n s f g x h
  have c := (chartGerms C.W (g := Subtype.val ∘ Prod.fst ∘ g) h.1)
  obtain ⟨U,o,m,G,hG,e⟩ := h.2
  have t : ContinuousAt (Prod.snd ∘ f) x := IsInducing.subtypeVal.continuousAt_iff.mpr
    (((hG.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr e)
  exact ⟨(IsInducing.subtypeVal.continuousAt_iff.mpr c.1).prodMk_nhds t,
    fun eq => ⟨c.2 (eq.fun_comp (Subtype.val ∘ Prod.fst)),U,o,m,G,hG,e.trans (eq.fun_comp (Subtype.val ∘ Prod.snd))⟩⟩

theorem Squeeze.extend {w : Wall i k → C.W.X} (D : Extended H b w)
    (F : Squeeze k R) (hr : R < D.radius) :
    ∃ M : Motion H b, (∀ x ∉ range D.chart, ∀ t, M.e (x,t) = (x,t)) ∧ ∀ p : TubeTrack i k D.radius,
      (M.e (D.chart p.1,p.2)).1 = D.chart (F.act hr p).1 := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere i) := Surgery.Radial.sphereCompact
  let j := Prod.map D.chart (_root_.id : unitInterval → unitInterval)
  have prod : openProduct (ttPlots i k D.radius) (trackPlots H b) j :=
    ⟨D.product.1.prodMap IsOpenEmbedding.id,fun _ n s f x _ =>
      and_congr (D.product.2 _ n s (Prod.fst ∘ f) x rfl) Iff.rfl⟩
  let K := {x : Metric.ball (0:V k) D.radius | ‖x.val‖ ≤ R}
  have cp : IsCompact K := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    convert isCompact_closedBall (0 : V k) R using 1
    ext x
    rw [mem_closedBall_zero_iff]
    exact ⟨by rintro ⟨z,h,rfl⟩; exact h,fun h =>
      ⟨⟨x,mem_ball_zero_iff.mpr (h.trans_lt hr)⟩,h,rfl⟩⟩
  let L : Set (TubeTrack i k D.radius) := (univ ×ˢ K) ×ˢ univ
  have hc : IsCompact L := (isCompact_univ.prod cp).prod isCompact_univ
  have fix (p : TubeTrack i k D.radius) (hp : p ∉ L) : F.move hr i p = p := by
    have h : R ≤ ‖p.1.2.val‖ :=
      le_of_not_gt fun e => hp ⟨⟨mem_univ _,e.le⟩,mem_univ _⟩
    exact Prod.ext (Prod.ext rfl (Subtype.ext (congrArg Prod.fst (F.fixed _ p.2.val h)))) rfl
  obtain ⟨e,he,onJ,off⟩ := extendMotion (trackGerms H b) prod _ (F.product hr i) hc fix
  have time (p) : (e p).2 = p.2 := by
    by_cases m : p ∈ range j
    · obtain ⟨z,rfl⟩ := m
      rw [onJ]; rfl
    rw [off _ m]
  have start (x) : e (x,0) = (x,0) := by
    by_cases m : x ∈ range D.chart
    · obtain ⟨z,rfl⟩ := m
      change e (j (z,0)) = j (z,0)
      rw [onJ]
      exact congrArg j (Prod.ext (Prod.ext rfl (Subtype.ext
        (congrArg Prod.fst (F.start z.2.val)))) rfl)
    exact off _ (by rintro ⟨p,h⟩; exact m ⟨p.1,congrArg Prod.fst h⟩)
  have support : ∃ K : Set C.W.X, IsCompact K ∧ ∀ x t, x.val ∉ K → e (x,t) = (x,t) := by
    let f := fun p : TubeTrack i k D.radius => (j p).1.val
    refine ⟨_,hc.image (show Continuous f from
      continuous_subtype_val.comp (continuous_fst.comp prod.1.continuous)),?_⟩
    intro x t h
    by_cases m : (x,t) ∈ range j
    · obtain ⟨p,hp⟩ := m
      have ne : p ∉ L := fun l => h ⟨p,l,congrArg (fun y => y.1.val) hp⟩
      rw [← hp,onJ,fix p ne]
    exact off _ m
  exact ⟨⟨e,he.2,time,start,support⟩,fun x hx t => off _ (by rintro ⟨p,hp⟩; exact hx ⟨p.1,congrArg Prod.fst hp⟩),fun p => congrArg Prod.fst (onJ p)⟩

theorem Extended.compress {w : Wall i k → C.W.X} (D : Extended H b w)
    (z : V k) (hz : ‖z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) : Compress H b w z δ := by
  obtain ⟨R,one,hr⟩ := exists_between D.large
  obtain ⟨F,fit⟩ := squeeze one z hz hδ
  obtain ⟨M,_,eq⟩ := F.extend D hr
  refine ⟨M,?_⟩
  rintro x ⟨p,hp⟩
  have ex : D.chart (includeWall D.large p) = x := Subtype.ext ((D.onWall p).trans hp)
  obtain ⟨m,h⟩ := fit p.2.val p.2.property
  refine ⟨(p.1,⟨_,m⟩),h,?_⟩
  rw [← ex,← D.onWall]
  exact congrArg Subtype.val (eq (includeWall D.large p,1))

end Avoidance


namespace Avoidance
open scoped ContDiff
open private JointTopology.RelativeTrace.compactPatch from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension
variable {H : Height C} {a b c : ℝ} {i j k q : ℕ}
abbrev Axis (d i k : ℕ) := (V i × V k) ≃L[ℝ] ModelData.Euclidean (d+1)

def encode (L : Axis d i k) (p : Wall i k) := L (p.1.val,p.2.val)

theorem axisExists (dim : i + k = d+1) : Nonempty (Axis d i k) := by
  exact ⟨FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (by simp [ModelData.Euclidean,dim]) |>.some⟩

theorem patch (L : Axis d i k) (left : a < b) (right : b < c) :
    ∃ K : Set (ModelData.Euclidean (d+1)), IsCompact K ∧ UniqueDiffOn ℝ K ∧
      range (encode L) ⊆ K ∧ ∀ x ∈ K, ‖(L.symm x).2‖ ≤ 1 ∧
        1/2 < ‖(L.symm x).1‖ ∧ ‖(L.symm x).1‖ - 1 + b ∈ Icc a c := by
  let : CompactSpace (HandleData.Sphere i) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk k) := Surgery.Radial.ballCompact
  let P := L '' Metric.closedBall 0 1
  let U := {x | 1/2 < ‖(L.symm x).1‖ ∧ ‖(L.symm x).1‖ - 1 + b ∈ Ioo a c}
  have cp : IsCompact P := (isCompact_closedBall _ _).image L.continuous
  have cv : Convex ℝ P := (convex_closedBall _ _).linear_image L.toLinearEquiv.toLinearMap
  have ip : (interior P).Nonempty := by
    refine ⟨L 0,interior_maximal (image_mono Metric.ball_subset_closedBall)
      (L.toHomeomorph.isOpenMap (Metric.ball 0 1) Metric.isOpen_ball) ?_⟩
    exact mem_image_of_mem _ (Metric.mem_ball_self zero_lt_one)
  have cs : IsCompact (range (encode L)) := isCompact_range (by unfold encode; fun_prop)
  have sp : range (encode L) ⊆ P := by
    rintro _ ⟨p,rfl⟩
    exact ⟨(p.1.val,p.2.val),mem_closedBall_zero_iff.mpr (max_le p.1.property.le p.2.property),rfl⟩
  have ou : IsOpen U := (isOpen_lt continuous_const
    (continuous_fst.comp L.symm.continuous).norm).inter (isOpen_Ioo.preimage (by fun_prop))
  have su : range (encode L) ⊆ U := by
    rintro _ ⟨p,rfl⟩
    simp [U,encode,p.1.property,left,right]
    norm_num
  obtain ⟨K,V,ck,ud,_,sv,sk,sub⟩ := JointTopology.RelativeTrace.compactPatch cp cv ip cs sp ou su
  refine ⟨K,ck,ud,(subset_inter sp sv).trans sk,?_⟩
  intro x hx
  obtain ⟨⟨v,hv,e⟩,h,m⟩ := sub hx
  refine ⟨?_,h,Ioo_subset_Icc_self m⟩
  rw [← e,L.symm_apply_apply]
  exact (le_max_right _ _).trans (mem_closedBall_zero_iff.mp hv)


structure Shell (L : Axis d i k) (a b c : ℝ) where
  K : Set (ModelData.Euclidean (d+1))
  compact : IsCompact K
  unique : UniqueDiffOn ℝ K
  contains : range (encode L) ⊆ K
  bounds : ∀ x ∈ K, ‖(L.symm x).2‖ ≤ 1 ∧
    1/2 < ‖(L.symm x).1‖ ∧ ‖(L.symm x).1‖ - 1 + b ∈ Icc a c

variable {L : Axis d i k}
namespace Shell
variable (S : Shell L a b c)

theorem pos (x : S.K) : 0 < ‖(L.symm x.val).1‖ :=
  lt_trans (by norm_num) (S.bounds _ x.property).2.1

def read (x : S.K) : Wall i k × Icc a c :=
  let u := (L.symm x.val).1
  ((⟨‖u‖⁻¹ • u,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (S.pos x)),inv_mul_cancel₀ (S.pos x).ne']⟩,
    ⟨_,(S.bounds _ x.property).1⟩),⟨_,(S.bounds _ x.property).2.2⟩)

theorem readWall (p : Wall i k) :
    (S.read ⟨encode L p,S.contains (mem_range_self _)⟩).1 = p ∧
    (S.read ⟨encode L p,S.contains (mem_range_self _)⟩).2.val = b := by
  refine ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),?_⟩ <;>
    simp [read,encode,p.1.property]

def pack (L : Axis d i k) (b : ℝ) (p : (V i × V k) × ℝ) :=
  L ((p.2-b+1) • p.1.1,p.1.2)

theorem packed (x : S.K) :
    pack L b (((S.read x).1.1.val,(S.read x).1.2.val),(S.read x).2.val) = x.val := by
  change L (((‖(L.symm x.val).1‖ - 1 + b)-b+1) •
    (‖(L.symm x.val).1‖⁻¹ • (L.symm x.val).1),(L.symm x.val).2) = _
  rw [add_sub_cancel_right,sub_add_cancel,smul_inv_smul₀ (S.pos x).ne']
  exact L.apply_symm_apply _

theorem embedding : IsEmbedding S.read := by
  let := isCompact_iff_compactSpace.mp S.compact
  have ct : Continuous S.read := by
    have ne : ∀ x : S.K, ‖(L.symm x.val).1‖ ≠ 0 := fun x => (S.pos x).ne'
    have c : Continuous (fun x : S.K => L.symm x.val) := L.symm.continuous.comp continuous_subtype_val
    exact ((((c.fst.norm.inv₀ ne).smul c.fst).subtype_mk _).prodMk (c.snd.subtype_mk _)).prodMk
      (((c.fst.norm.sub continuous_const).add continuous_const).subtype_mk _)
  apply (ct.isClosedEmbedding _).isEmbedding
  intro x y h
  exact Subtype.ext ((S.packed x).symm.trans (by rw [h,S.packed]))

def unpack (L : Axis d i k) (b : ℝ) (x : ModelData.Euclidean (d+1)) :=
  let u := (L.symm x).1
  ((‖u‖⁻¹ • u,(L.symm x).2),‖u‖ - 1 + b)

theorem smooth (x : S.K) :
    matchesAt (ambient Subtype.val) (pair (wallPlots i k) (ambient Subtype.val)) S.read x := by
  intro n s g y _
  let p := fun z : S.K => (((S.read z).1.1.val,(S.read z).1.2.val),(S.read z).2.val)
  have e : ambient p s g y ↔ pair (wallPlots i k) (ambient Subtype.val) s (S.read ∘ g) y :=
    Quadratic.ambientPair g
  refine Iff.trans ?_ e
  constructor
  · intro h
    let U := {v | (L.symm v).1 ≠ 0}
    have hu : IsOpen U := isOpen_ne.preimage (continuous_fst.comp L.symm.continuous)
    have m : (g y).val ∈ U := norm_pos_iff.mp (S.pos _)
    have sm : ContDiffOn ℝ ∞ (unpack L b) U := by
      have f := (L.symm.contDiff (n := ∞)).fst.contDiffOn (s := U)
      have r := f.norm ℝ (fun _ hx => hx)
      exact (((r.inv (fun _ hx => norm_ne_zero_iff.mpr hx)).smul f).prodMk
        L.symm.contDiff.snd.contDiffOn).prodMk ((r.sub contDiffOn_const).add contDiffOn_const)
    exact Surgery.Radial.ambient_comp h hu m sm
  intro h
  have sm : ContDiff ℝ ∞ (pack L b) := by unfold pack; fun_prop
  have hc := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) sm.contDiffOn
  rw [show pack L b ∘ p = Subtype.val from funext S.packed] at hc
  exact hc
end Shell


structure Band (H : Height C) (a b c : ℝ) where
  lo : 0 < a
  left : a < b
  right : b < c
  hi : c < 1
  reg : regular C H.h a c

theorem bandExists (H : Height C) (hb : b ∈ Ioo (0:ℝ) 1)
    (reg : ∀ x ∈ level H.h b, ¬ IsCritical C.W.smooth H.h x) :
    ∃ a c, Nonempty (Band H a b c) := by
  let U := Ioo (0:ℝ) 1 \ H.h '' {x | IsCritical C.W.smooth H.h x}
  have o : IsOpen U := isOpen_Ioo.sdiff (H.finite.image H.h).isClosed
  have m : b ∈ U := ⟨hb,by rintro ⟨x,h,e⟩; exact reg _ e h⟩
  obtain ⟨a,c,h,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds m)
  obtain ⟨l,al,lb⟩ := exists_between h.1
  obtain ⟨r,br,rc⟩ := exists_between h.2
  have u : Icc l r ⊆ U := (Icc_subset_Ioo al rc).trans sub
  refine ⟨l,r,⟨⟨(u (left_mem_Icc.mpr (lb.trans br).le)).1.1,lb,br,
    (u (right_mem_Icc.mpr (lb.trans br).le)).1.2,?_⟩⟩⟩
  intro x hx h
  exact (u hx).2 ⟨x,h,rfl⟩

namespace Band
variable (B : Band H a b c) {w : Wall i k → level H.h b}
include B in
theorem thicken (hw : Framed C _ w) (S : Shell L a b c) :
    ∃ j : S.K → C.W.X, IsEmbedding j ∧
      (∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) j z) ∧
      (∀ x, j x ∉ boundary C.W.smooth) ∧
      (∀ x, 1 + H.h (j x) - b = ‖(L.symm x.val).1‖) ∧
      ∀ p, j ⟨encode L p,S.contains (mem_range_self _)⟩ = (w p).val := by
  have hb : b ∈ Icc a c := ⟨B.left.le,B.right.le⟩
  obtain ⟨tr,prod⟩ := H.flow.travel a c B.lo.le B.hi.le B.reg
  obtain ⟨emb,_,mat⟩ := prod b hb
  let m := Prod.map w (id : Icc a c → Icc a c)
  let j := fun x : S.K => H.flow.move (w (S.read x).1).val (S.read x).2.val
  have height (x : S.K) : H.h (j x) = (S.read x).2.val := by
    have e : H.h (w (S.read x).1).val = b := (w _).property
    exact (tr _ (show H.h (w (S.read x).1).val ∈ Icc a c by rw [e]; exact hb)
      _ (S.read x).2.property).1
  refine ⟨j,emb.comp ((hw.1.prodMap IsEmbedding.id).comp S.embedding),?_,?_,?_,?_⟩
  · intro z n s g y he
    exact (S.smooth z n s g y he).trans ((and_congr
      (hw.2 _ n s (Prod.fst ∘ S.read ∘ g) y rfl) Iff.rfl).trans
        (mat _ n s (m ∘ S.read ∘ g) y rfl))
  · intro x
    rw [← C.ends,← H.bottom,← H.top]
    have h0 := B.lo.trans_le (S.read x).2.property.1
    have h1 := (S.read x).2.property.2.trans_lt B.hi
    exact fun hx => hx.elim (fun e => h0.ne' ((height x).symm.trans e))
      (fun e => h1.ne ((height x).symm.trans e))
  · intro x
    rw [height]
    change 1 + (‖(L.symm x.val).1‖ - 1 + b) - b = _
    ring
  intro p
  unfold j
  rw [(S.readWall p).1,(S.readWall p).2]
  exact (congrArg (H.flow.move _) (show H.h (w p).val = b from (w p).property).symm).trans
    (H.flow.stay _)
end Band


/-- Normalize the radial coordinate on the annulus. A bump at the
origin keeps the formula globally smooth. -/
theorem normalization (i : ℕ) :
    ∃ N : V i → V i, ContDiff ℝ ∞ N ∧ ∀ x, 1/2 < ‖x‖ → N x = ‖x‖⁻¹ • x := by
  let χ : ContDiffBump (0 : V i) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let f := fun x : V i => ‖x‖ ^ 2 + χ x
  have pos (x) : 0 < f x := by
    by_cases h : x = 0
    · subst x
      simp [f,χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) χ.nonneg
  have sm : ContDiff ℝ ∞ f := (contDiff_id.norm_sq ℝ).add χ.contDiff
  refine ⟨fun x => (Real.sqrt (f x))⁻¹ • x,
    ((sm.sqrt (fun x => (pos x).ne')).inv (fun x =>
      (Real.sqrt_pos_of_pos (pos x)).ne')).smul contDiff_id,?_⟩
  intro x hx
  have e : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  simp [f,e,Real.sqrt_sq (norm_nonneg x)]

/-- Extend the shell to an open chart. Its radial coordinate equals
one plus the height difference, also beyond the original wall. -/
theorem extendShell (B : Band H a b c) {w : Wall i k → level H.h b}
    (hw : Framed C _ w) (S : Shell L a b c) :
    ∃ (O : Set (ModelData.Euclidean (d+1))) (_ : IsOpen O)
      (inc : range (encode L) ⊆ O) (j : O → C.W.X),
        openProduct (ambient Subtype.val) (charts C.W.smooth) j ∧
        (∀ p, j ⟨encode L p,inc (mem_range_self _)⟩ = (w p).val) ∧
        ∀ x, ‖(L.symm x.val).1‖ = 1 + H.h (j x) - b := by
  obtain ⟨f,emb,test,inside,ht,eq⟩ := B.thicken hw S
  obtain ⟨g,eg,hg⟩ := RelativeTrace.inverseCoordinates (W := C.W) S.compact f emb test
  obtain ⟨N,hN,en⟩ := normalization i
  let A := fun p : ModelData.Euclidean (d+1) × ℝ =>
    L ((1+p.2-b) • N (L.symm p.1).1,(L.symm p.1).2)
  have sm : ContDiff ℝ ∞ A := by unfold A; fun_prop
  let G := fun x => A (g x,H.h x)
  have ret (x : S.K) : G (f x) = x.val := by
    unfold G A
    simp only [eg,ht,en _ (S.bounds _ x.property).2.1,
      smul_inv_smul₀ (S.pos x).ne',Prod.mk.eta,L.apply_symm_apply]
  have hs (x) : MapData.ManifoldContDiffToEuclideanAt ⊤ C.W.smooth.smoothStructure.val G x := by
    have cf : ContinuousAt H.h x := (continuousAt_pi.mp (H.morse.1 x).1 0)
    refine ⟨sm.continuous.continuousAt.comp ((hg x).1.prodMk_nhds cf),?_⟩
    intro e he hx
    obtain ⟨U,o,m,F,hF,eF⟩ := (hg x).2 e he hx
    obtain ⟨V,o',m',J,hJ,eJ⟩ := (H.morse.1 x).2 e he hx
    refine ⟨U ∩ V,o.inter o',⟨m,m'⟩,fun z => A (F z,J z 0),
      sm.comp_contDiffOn ((hF.mono inter_subset_left).prodMk
        ((contDiffOn_pi.mp hJ 0).mono inter_subset_right)),?_⟩
    filter_upwards [eF,eJ] with y h1 h2
    exact congrArg A (Prod.ext h1 (congrFun h2 0))
  obtain ⟨U,op,sub,J,hJ,onK,inv⟩ := RelativeTrace.extendInteriorWith (W := C.W)
    S.compact S.unique f emb test inside G ret hs
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).1
  let V := {x : U | 1/2 < ‖(L.symm (g (J x))).1‖}
  have ov : IsOpen V := isOpen_lt continuous_const
    ((L.symm.continuous.comp (cg.comp hJ.1.continuous)).fst.norm)
  let O : Set (ModelData.Euclidean (d+1)) := Subtype.val '' V
  have oi : IsOpen O := op.isOpenMap_subtype_val V ov
  have ou : O ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let l : O → U := Set.inclusion ou
  have inc : range (encode L) ⊆ O := by
    intro x hx
    let z : S.K := ⟨x,S.contains hx⟩
    refine ⟨⟨x,sub z.property⟩,?_,rfl⟩
    change 1/2 < ‖(L.symm (g (J ⟨z.val,sub z.property⟩))).1‖
    rw [onK z,eg]
    exact (S.bounds _ z.property).2.1
  refine ⟨O,oi,inc,J ∘ l,⟨hJ.1.comp (IsOpenEmbedding.of_comp l op.isOpenEmbedding_subtypeVal oi.isOpenEmbedding_subtypeVal),
    fun z n s p t h => hJ.2 (l z) n s (l ∘ p) t (congrArg l h)⟩,
    fun p => (onK ⟨_,S.contains (mem_range_self p)⟩).trans (eq p),?_⟩
  intro x
  have mx : l x ∈ V := by
    obtain ⟨v,hv,h⟩ := x.property
    exact (show v = l x from Subtype.ext h) ▸ hv
  let u := (L.symm (g (J (l x)))).1
  have p : 1/2 < ‖u‖ := mx
  have pos : 0 < 1+H.h (J (l x))-b := by
    linarith [(H.bounds (J (l x))).1,B.right,B.hi]
  have e : L.symm x.val = ((1+H.h (J (l x))-b) • N u,(L.symm (g (J (l x)))).2) :=
    (congrArg L.symm (inv (l x)).symm).trans (L.symm_apply_apply _)
  rw [e]
  change ‖(1+H.h (J (l x))-b) • N u‖ = _
  rw [en u p,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos pos,abs_of_pos (inv_pos.mpr (by linarith : 0 < ‖u‖)),
    inv_mul_cancel₀ (by linarith : ‖u‖ ≠ 0),mul_one]
  rfl


theorem tubeRadius (L : Axis d i k) {O : Set (ModelData.Euclidean (d+1))} (op : IsOpen O)
    (inc : range (encode L) ⊆ O) :
    ∃ r : ℝ, 1 < r ∧ ∀ p : Tube i k r, L (p.1.val,p.2.val) ∈ O := by
  let : CompactSpace (HandleData.Sphere i) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk k) := Surgery.Radial.ballCompact
  let F := fun p : ℝ × Wall i k => L (p.2.1.val,p.1 • p.2.2.val)
  have cf : Continuous F := by unfold F; fun_prop
  have sub : ({1} : Set ℝ) ×ˢ (univ : Set (Wall i k)) ⊆ F ⁻¹' O := by
    rintro ⟨t,x⟩ ⟨(rfl : t = 1),_⟩
    change L (x.1.val,(1:ℝ) • x.2.val) ∈ O
    rw [one_smul]
    exact inc (mem_range_self _)
  obtain ⟨U,V,o,_,mu,mv,m⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (op.preimage cf) sub
  obtain ⟨r,hr,hu⟩ := (show ∃ r : ℝ, 1 < r ∧ r ∈ U from
    (Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (o.mem_nhds (mu (mem_singleton 1)))) : ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r ∧ r ∈ U).exists)
  have pos := zero_lt_one.trans hr
  refine ⟨r,hr,fun p => ?_⟩
  let v : Disk k := ⟨r⁻¹ • p.2.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
    exact (mem_ball_zero_iff.mp p.2.property).le⟩
  have h := m (show (r,(p.1,v)) ∈ U ×ˢ V from ⟨hu,mv (mem_univ _)⟩)
  change L (p.1.val,r • r⁻¹ • p.2.val) ∈ O at h
  rwa [smul_inv_smul₀ pos.ne'] at h

theorem extendWall (B : Band H a b c) {w : Wall i k → C.W.X}
    (dim : i + k = d+1) (hw : IsEmbedding w) (sub : range w ⊆ level H.h b)
    (test : ∀ z, matchesAt (wallPlots i k) (charts C.W.smooth) w z) :
    ∀ K : Set C.W.X, IsClosed K → Disjoint (range w) K →
      ∃ D : Extended H b w, ∀ x ∈ range D.chart, x.val ∉ K := by
  intro obstacle cl dis
  obtain ⟨L⟩ := axisExists dim
  obtain ⟨K,hk,hd,sk,m⟩ := patch L B.left B.right
  let W : Wall i k → level H.h b := fun p => ⟨w p,sub (mem_range_self _)⟩
  have fr : Framed C _ W := ⟨IsEmbedding.subtypeVal.of_comp_iff.mp hw,test⟩
  obtain ⟨O,op,inc,J,hJ,onWall,height⟩ := extendShell B fr (⟨K,hk,hd,sk,m⟩ : Shell L a b c)
  let U := Subtype.val '' (J ⁻¹' obstacleᶜ)
  have ou : IsOpen U := op.isOpenMap_subtype_val _ (cl.isOpen_compl.preimage hJ.1.continuous)
  have su : range (encode L) ⊆ U := by
    rintro _ ⟨p,rfl⟩
    refine ⟨⟨_,inc (mem_range_self p)⟩,?_,rfl⟩
    change J _ ∉ obstacle
    rw [onWall p]
    exact disjoint_left.mp dis (mem_range_self p)
  obtain ⟨r,hr,fitU⟩ := tubeRadius L ou su
  have fit (p : Tube i k r) : L (p.1.val,p.2.val) ∈ O := by
    obtain ⟨x,_,e⟩ := fitU p
    exact e ▸ x.property
  let l : Tube i k r → O := fun p => ⟨_,fit p⟩
  have el : IsEmbedding l :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (L.toHomeomorph.isEmbedding.comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal))
  have eq (p : Tube i k r) : H.h (J (l p)) = b := by
    have e := height (l p)
    change ‖(L.symm (L (p.1.val,p.2.val))).1‖ = _ at e
    rw [L.symm_apply_apply] at e
    change ‖p.1.val‖ = _ at e
    linarith [p.1.property]
  let j : Tube i k r → level H.h b := fun p => ⟨_,eq p⟩
  have ej : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp (hJ.1.isEmbedding.comp el)
  have oj : IsOpen (range j) := by
    let V := {x : O | ‖(L.symm x.val).2‖ < r}
    have o : IsOpen V := isOpen_lt
      (L.symm.continuous.comp continuous_subtype_val).snd.norm continuous_const
    suffices range j = Subtype.val ⁻¹' (J '' V) by
      rw [this]; exact (hJ.1.isOpenMap V o).preimage continuous_subtype_val
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨l p,?_,rfl⟩
      change ‖(L.symm (L (p.1.val,p.2.val))).2‖ < r
      rw [L.symm_apply_apply]; exact mem_ball_zero_iff.mp p.2.property
    rintro ⟨x,hx,ex⟩
    have e := height x
    rw [ex,show H.h y.val = b from y.property,add_sub_cancel_right] at e
    let p : Tube i k r := (⟨_,e⟩,⟨_,mem_ball_zero_iff.mpr hx⟩)
    have ep : l p = x := Subtype.ext (L.apply_symm_apply x.val)
    exact ⟨p,Subtype.ext ((congrArg J ep).trans ex)⟩
  refine ⟨⟨r,hr,j,⟨⟨ej,oj⟩,?_⟩,onWall⟩,?_⟩
  case refine_2 =>
    rintro _ ⟨p,rfl⟩
    obtain ⟨x,hx,e⟩ := fitU p
    have ex : x = l p := Subtype.ext e
    subst x
    exact hx
  intro z n s f x hx
  refine Iff.trans ?_ (hJ.2 _ n s (l ∘ f) x rfl)
  let v := fun p : Tube i k r => (p.1.val,p.2.val)
  have e : ambient v s f x ↔ tubePlots i k r s f x := Quadratic.ambientPair f
  refine e.symm.trans ⟨fun h => Surgery.Radial.ambient_comp h isOpen_univ
    (mem_univ _) L.contDiff.contDiffOn,fun h => ?_⟩
  have inv := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) L.symm.contDiff.contDiffOn
  change ambient (L.symm ∘ Subtype.val) s (l ∘ f) x at inv
  unfold ambient at inv ⊢
  rw [← Function.comp_assoc,show (L.symm ∘ Subtype.val) ∘ l = v from
    funext fun p => L.symm_apply_apply _] at inv
  exact inv


end Avoidance

open Avoidance MeasureTheory
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

structure Mark (H : Height C) (b : ℝ) (i : ℕ) where
  j : ℕ
  dim : i + j = d+1
  w : Wall i j → C.W.X
  emb : IsEmbedding w
  sub : range w ⊆ level H.h b
  test : ∀ z, matchesAt (wallPlots i j) (charts C.W.smooth) w z

def hits (P : Piece H a b k q) (M : Mark H b i) : Set (V k) :=
  {z | ∃ w : Wall q k, ∃ v : HandleData.Sphere i,
    P.free w = M.w (v,Crossing.disk 0) ∧ w.2.val = z}

theorem pad (le : i ≤ k) : ∃ (u : V i → V k) (p : V k →L[ℝ] V i),
    (∀ x, p (u x) = x) ∧ ∀ x, ‖u x‖ = ‖x‖ := by
  let E := WithLp 2 (V i × V (k-i))
  have dim : Module.finrank ℝ E = k := by
    rw [(WithLp.linearEquiv 2 ℝ (V i × V (k-i))).finrank_eq]
    simp [Nat.add_sub_of_le le]
  let e : E ≃ₗᵢ[ℝ] V k := ((stdOrthonormalBasis ℝ E).reindex (finCongr dim)).repr
  let p := (ContinuousLinearMap.fst ℝ (V i) (V (k-i))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (V i) (V (k-i))).toContinuousLinearMap.comp
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨fun x => e (WithLp.toLp 2 (x,0)),p,?_,?_⟩
  · intro x
    change (e.symm (e (WithLp.toLp 2 (x,0)))).ofLp.1 = x
    rw [e.symm_apply_apply]
  intro x
  rw [e.norm_map,WithLp.norm_toLp_fst]

theorem hitsNull (P : Piece H a b k q) (M : Mark H b i) (le : i ≤ k) :
    volume (hits P M) = 0 := by
  classical
  obtain ⟨u,p,pu,nu⟩ := pad le
  let e := EuclideanSpace.equiv (Fin k) ℝ
  let D := {y : Fin k → ℝ | ∃ v : HandleData.Sphere i,
    e (u v.val) = y ∧ M.w (v,Crossing.disk 0) ∈ range P.free}
  choose v hv w hw using fun y : D => y.property
  have inv (y : D) : e.symm y.val = u (v y).val := by rw [← hv y]; simp
  let S := e ⁻¹' D
  let F (x : V k) := if h : e x ∈ D then (w ⟨_,h⟩).2.val else 0
  have null : volume S = 0 := by
    apply measure_mono_null _ (Measure.addHaar_sphere_of_ne_zero volume (0 : V k) one_ne_zero)
    intro x hx
    rw [Metric.mem_sphere,dist_zero_right]
    have h := inv ⟨e x,hx⟩
    rw [e.symm_apply_apply] at h
    exact (congrArg norm h).trans ((nu _).trans (v _).property)
  have diff : DifferentiableOn ℝ F S := by
    intro x hx
    let y : D := ⟨e x,hx⟩
    have eq : P.free ∘ w = M.w ∘ (fun z => (v z,Crossing.disk 0)) := funext hw
    have plot : wallPlots q k D w y := by
      apply (P.right.2.2 _ k D w y rfl).mpr
      rw [eq]
      apply (M.test _ k D _ y rfl).mp
      refine ⟨univ,isOpen_univ,mem_univ _,fun z => (p (e.symm z),(Crossing.disk (0 : V M.j)).val),
        ((p.contDiff.comp e.symm.contDiff).prodMk contDiff_const).contDiffOn,?_⟩
      exact Eventually.of_forall fun z => Prod.ext ((congrArg p (inv z)).trans (pu _)) rfl
    obtain ⟨U,o,m,G,hG,eqG⟩ := plot
    have dg : DifferentiableAt ℝ (fun z => (G (e z)).2) x :=
      (hG.snd.differentiableOn (by simp) _ m |>.differentiableAt (o.mem_nhds m)).comp (f := e) x
        e.differentiable.differentiableAt
    apply dg.differentiableWithinAt.congr_of_eventuallyEq_of_mem _ hx
    let t : S → D := fun z => ⟨_,z.property⟩
    have ct : Continuous t := (e.continuous.comp continuous_subtype_val).subtype_mk _
    apply (eventually_nhds_subtype_iff S ⟨x,hx⟩ _).mp
    have tend : Tendsto t (𝓝 (⟨x,hx⟩ : S)) (𝓝 y) := ct.continuousAt
    filter_upwards [eqG.comp_tendsto tend] with z hz
    simp only [F,dite_eq_left (show e z.val ∈ D from z.property)]
    exact (congrArg Prod.snd hz).symm
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume diff null)
  rintro _ ⟨z,t,h,rfl⟩
  have hy : e (u t.val) ∈ D := ⟨t,rfl,z,h⟩
  let y : D := ⟨_,hy⟩
  have et : v y = t := Subtype.ext (by
    have he := congrArg p (e.injective (show e (u (v y).val) = e (u t.val) from hv y))
    rwa [pu,pu] at he)
  have ew : w y = z := P.right.1.injective (by rw [hw,et,h])
  refine ⟨_,hy,?_⟩
  simp only [F,dite_eq_left hy]
  exact congrArg (fun z : Wall q k => z.2.val) ew

inductive Family (H : Height C) (b : ℝ) (i : ℕ) : Set C.W.X → Prop
  | one (M : Mark H b i) : Family H b i (range M.w)
  | join {U V} : Family H b i U → Family H b i V → Disjoint U V → Family H b i (U ∪ V)

variable {g f : C.W.X → C.W.X → Prop} {n m : ℕ} {U V' : Set C.W.X}

theorem Family.closed (A : Family H b i U) : IsClosed U := by
  let := C.W.smooth.topologicalManifold.hausdorff
  induction A with
  | one M => exact (isCompact_range M.emb.continuous).isClosed
  | join _ _ _ l r => exact l.union r

def pre (g : C.W.X → C.W.X → Prop) (U : Set C.W.X) := {x | ∃ y ∈ U, g x y}

theorem graphFacts (L : Batch H i a b n g) :
    (∀ x y, g x y → x ∈ level H.h a ∧ y ∈ level H.h b) ∧
    (∀ x y z, g x y → g x z → y = z) ∧ (∀ x y z, g x z → g y z → x = y) := by
  induction L with
  | single P =>
    refine ⟨?_,?_,?_⟩
    · rintro _ _ ⟨_,_,p,rfl,e,rfl⟩
      exact ⟨p.1.property.1,(P.height p).trans e⟩
    · rintro _ _ _ ⟨_,_,p,rfl,e,rfl⟩ ⟨_,_,q,h,t,rfl⟩
      exact congrArg P.outer (Prod.ext (Subtype.ext h.symm) (Subtype.ext (e.trans t.symm)))
    rintro _ _ _ ⟨_,_,p,rfl,_,rfl⟩ ⟨_,_,q,rfl,_,h⟩
    exact congrArg (fun z => z.1.val) (P.exterior.1.injective h.symm)
  | join _ _ _ l r =>
    refine ⟨?_,?_,?_⟩
    · rintro x y ⟨z,h,t⟩
      exact ⟨(l.1 _ _ h).1,(r.1 _ _ t).2⟩
    · rintro x y z ⟨u,h,t⟩ ⟨v,h',t'⟩
      obtain rfl := l.2.1 _ _ _ h h'
      exact r.2.1 _ _ _ t t'
    rintro x y z ⟨u,h,t⟩ ⟨v,h',t'⟩
    obtain rfl := r.2.2 _ _ _ t t'
    exact l.2.2 _ _ _ h h'

theorem pullOne (P : Piece H a b i j) (M : Mark H b i)
    (ok : ∀ y ∈ range M.w, ∃ x, P.graph x y) :
    Family H a i (pre P.graph (range M.w)) := by
  choose x hx using fun p => ok _ (mem_range_self (f := M.w) p)
  choose z hz ht he using fun p => (hx p).2.2
  let u := fun p => (z p).1
  have back : P.outer ∘ z = M.w := funext he
  have emb : IsEmbedding z := P.exterior.1.of_comp_iff.mp (back.symm ▸ M.emb)
  have e : (fun p => (u p,Exchange.last P)) = z := funext fun p =>
    Prod.ext rfl (Subtype.ext (ht p).symm)
  have eu : IsEmbedding u := by
    apply IsEmbedding.of_comp (g := fun y => (y,Exchange.last P)) emb.continuous.fst
      (continuous_id.prodMk continuous_const)
    exact e.symm ▸ emb
  have out (p) : (u p).val ∉ range P.foot := (hz p).symm ▸ (hx p).1
  have test (v) : matchesAt (wallPlots i M.j) (plotsOn C (level H.h a \ P.foot '' {p | ‖p.2.val‖ < 1})) u v := by
    intro n s f x h
    refine (M.test v n s f x h).trans ?_
    rw [← back,← e]
    refine (P.exterior.2 _ n s (fun y => (u (f y),Exchange.last P)) x rfl).symm.trans ?_
    exact ⟨And.left,fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => b,
      contDiffOn_const,Filter.EventuallyEq.rfl⟩⟩
  let T : Exchange.Track P i M.j := ⟨u,eu,test,out⟩
  let N : Mark H a i := ⟨_,M.dim,T.low,T.lowEmb,by
    rintro _ ⟨p,rfl⟩
    exact (u p).property.1,T.lowPlots⟩
  have eq : pre P.graph (range M.w) = range N.w := by
    ext y
    constructor
    · rintro ⟨_,⟨p,rfl⟩,h⟩
      exact ⟨p,(hz p).trans ((graphFacts (.single P)).2.2 _ _ _ (hx p) h)⟩
    rintro ⟨p,rfl⟩
    exact ⟨_,mem_range_self p,by change P.graph (z p).1.val _; rw [hz]; exact hx p⟩
  rw [eq]
  exact .one N

theorem pullFamily (L : Batch H i a b n g) (A : Family H b i U)
    (ok : ∀ y ∈ U, ∃ x, g x y) : Family H a i (pre g U) := by
  induction L generalizing U with
  | single P =>
    induction A with
    | one M => exact pullOne P M ok
    | @join S T _ _ dis l r =>
      have eq : pre P.graph (S ∪ T) = pre P.graph S ∪ pre P.graph T := by
        ext x
        simp only [pre,mem_ofPred_eq,mem_union]
        grind
      rw [eq]
      refine .join (l (fun y h => ok y (.inl h))) (r (fun y h => ok y (.inr h))) ?_
      apply disjoint_left.mpr
      rintro x ⟨y,hy,h⟩ ⟨z,hz,t⟩
      obtain rfl := (graphFacts (.single P)).2.1 _ _ _ h t
      exact disjoint_left.mp dis hy hz
  | @join a b c n m g f L R _ l r =>
    have eq : pre (fun x z => ∃ y, g x y ∧ f y z) U = pre g (pre f U) := by
      ext x
      simp only [pre,mem_ofPred_eq]
      grind
    rw [eq]
    refine l (r A ?_) ?_
    · intro z hz
      obtain ⟨_,y,_,h⟩ := ok z hz
      exact ⟨y,h⟩
    rintro y ⟨z,hz,h⟩
    obtain ⟨x,v,hv,t⟩ := ok z hz
    obtain rfl := (graphFacts R).2.2 _ _ _ h t
    exact ⟨x,hv⟩

def missing (H : Height C) (a : ℝ) (g : C.W.X → C.W.X → Prop) :=
  {x ∈ level H.h a | ¬ ∃ y, g x y}

theorem missingSingle (P : Piece H a b i j) : missing H a P.graph = range P.foot := by
  ext x
  constructor
  · intro h
    by_contra out
    let v : Exchange.Base P := ⟨x,h.1,fun m => out (image_subset_range _ _ m)⟩
    apply h.2
    refine ⟨_,out,?_,(v,Exchange.last P),rfl,rfl,rfl⟩
    rintro ⟨p,hp⟩
    obtain ⟨z,_,hz⟩ := P.high p
    obtain ⟨u,_,hu⟩ := (P.meet z (v,Exchange.last P)).mp (hz.trans hp)
    exact out ⟨_,hu.symm⟩
  exact fun h => ⟨P.left.2.1 h,fun ⟨_,t⟩ => t.1 h⟩

theorem domainFamily (L : Batch H i a b n g) : Family H a i (missing H a g) := by
  induction L with
  | @single a b j P =>
    let M : Mark H a i := ⟨j,P.dim,P.foot,P.left.1,P.left.2.1,P.left.2.2⟩
    rw [missingSingle]
    exact .one M
  | @join a b c n m g f L R apart l r =>
    have T := pullFamily L r (fun y hy => (apart y hy.1).resolve_right hy.2)
    have eq : missing H a (fun x z => ∃ y, g x y ∧ f y z) =
        missing H a g ∪ pre g (missing H b f) := by
      ext x
      constructor
      · intro h
        by_cases t : ∃ y, g x y
        · obtain ⟨y,hy⟩ := t
          exact .inr ⟨y,⟨(graphFacts L).1 _ _ hy |>.2,fun ⟨z,hz⟩ => h.2 ⟨z,y,hy,hz⟩⟩,hy⟩
        exact .inl ⟨h.1,t⟩
      rintro (h|⟨y,hy,h⟩)
      · exact ⟨h.1,fun ⟨_,y,t,_⟩ => h.2 ⟨y,t⟩⟩
      refine ⟨((graphFacts L).1 _ _ h).1,?_⟩
      rintro ⟨z,v,hv,t⟩
      obtain rfl := (graphFacts L).2.1 _ _ _ h hv
      exact hy.2 ⟨z,t⟩
    rw [eq]
    exact .join l T (disjoint_left.mpr fun _ h ⟨y,_,t⟩ => h.2 ⟨y,t⟩)

theorem separate (P : Piece H a b k q) (M : Mark H b i) (z : V k) (out : z ∉ hits P M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : Wall q k) (v : Wall i M.j),
      ‖u.2.val - z‖ < δ → ‖v.2.val‖ < δ → P.free u ≠ M.w v := by
  let E := {p : Wall q k × Wall i M.j | P.free p.1 = M.w p.2}
  let := C.W.smooth.topologicalManifold.hausdorff
  have comp : IsCompact E := (isClosed_eq (P.right.1.continuous.comp continuous_fst)
    (M.emb.continuous.comp continuous_snd)).isCompact
  have good (p) (hp : p ∈ E) : 0 < max ‖p.1.2.val-z‖ ‖p.2.2.val‖ := by
    by_contra! bad
    obtain ⟨l,r⟩ := max_le_iff.mp bad
    have eq : p.2.2 = Crossing.disk 0 := Subtype.ext (by
      simpa [Crossing.disk] using norm_le_zero_iff.mp r)
    apply out
    refine ⟨p.1,p.2.1,?_,sub_eq_zero.mp (norm_le_zero_iff.mp l)⟩
    rw [show P.free p.1 = M.w p.2 from hp,← eq]
  obtain ⟨δ,hδ,lb⟩ := comp.exists_forall_le'
    (f := fun p : Wall q k × Wall i M.j => max ‖p.1.2.val-z‖ ‖p.2.2.val‖)
    (by fun_prop) good
  exact ⟨δ,hδ,fun u v hu hv e => (max_lt hu hv).not_ge (lb (u,v) e)⟩

def Moved (P : Piece H a b k q) (U : Set C.W.X) (z : V k) : Prop :=
  ∀ K : Set C.W.X, IsClosed K → Disjoint U K →
    ∃ (F : Motion H b) (δ : ℝ), 0 < δ ∧
      (∀ x : level H.h b, x.val ∈ K → F.e (x,1) = (x,1)) ∧
      ∀ x : level H.h b, x.val ∈ U → (F.e (x,1)).1.val ∈ U ∧
        ∀ u : Wall q k, ‖u.2.val-z‖ < δ → P.free u ≠ (F.e (x,1)).1.val

theorem moveFamily {l r} (B : Avoidance.Band H l b r) (P : Piece H a b k q)
    (L : Family H b i U) (le : i ≤ k) : ∀ᵐ z ∂volume, Moved P U z := by
  induction L with
  | one M =>
    have ae : ∀ᵐ z ∂volume, z ∉ hits P M :=
      ae_iff.mpr (by simpa using hitsNull P M le)
    filter_upwards [ae] with z hz
    intro K cl dis
    obtain ⟨δ,hδ,sep⟩ := separate P M z hz
    obtain ⟨D,out⟩ := extendWall B M.dim M.emb M.sub M.test K cl dis
    obtain ⟨R,one,hr⟩ := exists_between D.large
    obtain ⟨F,fit⟩ := squeeze one (0 : V M.j) (by simp) hδ
    obtain ⟨N,off,eq⟩ := F.extend D hr
    refine ⟨N,δ,hδ,fun x hx => off x (fun m => out x m hx) _,?_⟩
    rintro x ⟨p,hp⟩
    have ex : D.chart (includeWall D.large p) = x := Subtype.ext ((D.onWall p).trans hp)
    obtain ⟨m,h⟩ := fit p.2.val p.2.property
    let v : Wall i M.j := (p.1,⟨_,m⟩)
    have e : (N.e (x,1)).1.val = M.w v := by
      rw [← ex,← D.onWall]
      exact congrArg Subtype.val (eq (includeWall D.large p,1))
    rw [e]
    exact ⟨mem_range_self _,fun u hu => sep u v hu (by simpa [v] using h)⟩
  | @join S T A D dis l r =>
    filter_upwards [l,r] with z hl hr
    intro K cl away
    obtain ⟨s,t⟩ := disjoint_union_left.mp away
    obtain ⟨F,δ,hδ,f,h⟩ := hl (K ∪ T) (cl.union D.closed) (disjoint_union_right.mpr ⟨s,dis⟩)
    obtain ⟨G,ε,hε,g,j⟩ := hr (K ∪ S) (cl.union A.closed) (disjoint_union_right.mpr ⟨t,dis.symm⟩)
    refine ⟨F.thenDo G,min δ ε,lt_min hδ hε,?_,?_⟩
    · intro x hx
      exact (congrArg G.e (f x (.inl hx))).trans (g x (.inl hx))
    intro x hx
    change (G.e (F.e (x,1))).1.val ∈ S ∪ T ∧ _
    simp only [Motion.thenDo,Homeomorph.trans_apply]
    rcases hx with hx|hx
    · obtain ⟨m,v⟩ := h x hx
      have e : G.e (F.e (x,1)) = F.e (x,1) := by
        have eq : ((F.e (x,1)).1,(1:unitInterval)) = F.e (x,1) := Prod.ext rfl (F.time (x,1)).symm
        exact (congrArg G.e eq.symm).trans ((g _ (.inr m)).trans eq)
      rw [e]
      exact ⟨.inl m,fun u hu => v u (lt_min_iff.mp hu).1⟩
    rw [f x (.inr hx)]
    exact ⟨.inr (j x hx).1,fun u hu => (j x hx).2 u (lt_min_iff.mp hu).2⟩

theorem avoidFamily {l r} (B : Avoidance.Band H l b r) (P : Piece H a b k q)
    (L : Family H b i U) (le : i ≤ k) :
    ∃ F : Isotopy H b, ∀ x : level H.h b, x.val ∈ U → (F.move (x,1)).val ∉ range P.free := by
  have ae := moveFamily B P L le
  have pos := (Metric.isOpen_ball.measure_pos (μ := volume)
    (Metric.nonempty_ball.mpr (show 0 < (1:ℝ) from zero_lt_one) :
      (Metric.ball (0 : V k) 1).Nonempty))
  obtain ⟨z,hz,h⟩ := not_subset.mp (show ¬ Metric.ball (0 : V k) 1 ⊆ {z | ¬ Moved P U z}
    from fun s => pos.ne' (measure_mono_null s (ae_iff.mp ae)))
  have good : Moved P U z := not_not.mp h
  obtain ⟨R,δ,hδ,_,move⟩ := good ∅ isClosed_empty (disjoint_empty _)
  obtain ⟨D,_⟩ := extendWall B ((Nat.add_comm _ _).trans P.dim)
    P.right.1 P.right.2.1 P.right.2.2 ∅ isClosed_empty (disjoint_empty _)
  obtain ⟨A,fit⟩ := D.compress z (mem_ball_zero_iff.mp hz).le hδ
  refine ⟨(R.thenDo A.inverse).isotopy,?_⟩
  intro x hx hp
  let y := A.e.symm (R.e (x,1))
  obtain ⟨u,hu,eu⟩ := fit y.1 hp
  have t : y.2 = 1 := (A.inverse.time (R.e (x,1))).trans (R.time (x,1))
  have e : A.e (y.1,1) = R.e (x,1) := by
    rw [show (y.1,(1:unitInterval)) = y from Prod.ext rfl t.symm]
    exact A.e.apply_symm_apply _
  exact (move x hx).2 u hu (eu.symm.trans (congrArg (fun w => w.1.val) e))

theorem firstPiece (L : Batch H i b c n g) :
    ∃ t j, Nonempty (Piece H b t i j) := by
  induction L with
  | single P => exact ⟨_,_,⟨P⟩⟩
  | join _ _ _ l _ => exact l

theorem avoiding (avoid : avoidType.{u}) (P : Piece H a b k q)
    (R : Batch H i b c n g) (le : i ≤ k) :
    ∃ F : Isotopy H b, ∀ x : level H.h b, x.val ∈ missing H b g →
      (F.move (x,1)).val ∉ range P.free := by
  obtain ⟨t,j,⟨Q⟩⟩ := firstPiece R
  have hb : b ∈ Ioo (0:ℝ) 1 :=
    ⟨P.interval.1.trans_lt P.interval.2.1,Q.interval.2.1.trans_le Q.interval.2.2⟩
  have reg : regular C H.h b b :=
    Exchange.regularGap P Q (by linarith [P.interval.2.1]) (by linarith [Q.interval.2.1])
  obtain ⟨l,r,⟨B⟩⟩ := bandExists H hb (fun x hx => reg x
    (show H.h x ∈ Icc b b by rw [show H.h x = b from hx]; exact ⟨le_rfl,le_rfl⟩))
  cases R with
  | single T =>
    obtain ⟨F,h⟩ := avoid P T le
    refine ⟨F,fun x hx => ?_⟩
    have mem : x.val ∈ range T.foot := by rw [← missingSingle]; exact hx
    obtain ⟨p,hp⟩ := mem
    rw [show x = ⟨T.foot p,T.left.2.1 (mem_range_self _)⟩ from Subtype.ext hp.symm]
    exact h p
  | join L R sep => exact avoidFamily B P (domainFamily (.join L R sep)) le

theorem position (avoid : avoidType.{u}) (C : Region.{u} d) : Batching.Position C := by
  intro H a b c k q i n g P R le
  obtain ⟨t,j,⟨Q⟩⟩ := firstPiece R
  obtain ⟨B⟩ := Batching.Band.existsBand P Q
  obtain ⟨F,h⟩ := avoiding avoid P R le
  obtain ⟨D,e⟩ := B.modify (Batching.reverseIso F) P
  refine ⟨D,fun y hy => ?_⟩
  by_contra out
  let x : level H.h b := ⟨y,D.right.2.1 hy⟩
  apply h x ⟨x.property,out⟩
  rw [e] at hy
  obtain ⟨p,hp⟩ := hy
  let v : level H.h b := ⟨P.free p,P.right.2.1 (mem_range_self _)⟩
  have eq : x = (Batching.reverseIso F).move (v,1) :=
    Subtype.ext (hp.symm.trans (B.atTop _ v))
  rw [eq,Batching.redoIso]
  exact mem_range_self _

end IndexGeometry.TOP08.SideMorse.Simultaneous

namespace IndexGeometry.TOP08.SideMorse
universe u

/-- Exchange adjacent marked batches by local changes on their common region. -/
theorem exchangeBatches : avoidType.{u} → exchangeType.{u} :=
  fun avoid => Batching.assemble (Simultaneous.position avoid)

end IndexGeometry.TOP08.SideMorse
