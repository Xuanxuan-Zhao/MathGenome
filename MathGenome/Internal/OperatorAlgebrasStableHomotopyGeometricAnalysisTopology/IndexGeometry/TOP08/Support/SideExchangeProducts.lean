import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideExchangeBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideExchangeProducts

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange.Products
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds.ModelData
open Quadratic (Germ)
universe u v
variable {d k q i j : ℕ} {C : Region.{u} d} {H K : Height C} {a b c : ℝ}
  {P : Piece H a b k q} {Q : Piece H b c i j} {S : Schedule P Q}
  {X : Type v} [TopologicalSpace X] {o : X}

/-- Test continuity and induced smooth plots by the same local product argument. -/
structure Test (C : Region.{u} d) {X : Type v} [TopologicalSpace X] (o : X) where
  pt : (X → C.W.X) → Prop
  tm : (X → ℝ) → Prop
  cont : ∀ {g}, pt g → ContinuousAt g o
  timeCont : ∀ {g}, tm g → ContinuousAt g o
  con : ∀ r, tm (fun _ => r)
  eq : ∀ {g h}, g =ᶠ[𝓝 o] h → (pt g ↔ pt h)
  realEq : ∀ {g h}, g =ᶠ[𝓝 o] h → (tm g ↔ tm h)
  scalar : ∀ {f g}, IsSmoothReal C.W.smooth f → pt g → tm (f ∘ g)
  tube : ∀ (T : Tube C) (p : X → T.U × T.I),
    pt (T.run ∘ p) ↔ pt (fun x => (p x).1.val) ∧ tm (fun x => (p x).2.val)
  inv : ∀ {l m r s t u : ℝ} (F : Clock l m r s) (G : Clock l m t u)
    {w : X → ℝ × ℝ} {h : X → ℝ}, (∀ᶠ x in 𝓝 o, Admissible (w x)) →
    tm (fun x => (w x).1) → tm (fun x => (w x).2) → tm h →
    tm (fun x => F.unmix G (w x) (h x))

def ctTest (C : Region.{u} d) (o : X) : Test C o where
  pt g := ContinuousAt g o
  tm g := ContinuousAt g o
  cont h := h
  timeCont h := h
  con _ := continuousAt_const
  eq e := ⟨fun h => h.congr e,fun h => h.congr e.symm⟩
  realEq e := ⟨fun h => h.congr e,fun h => h.congr e.symm⟩
  scalar h p := (continuousAt_pi.mp (h _).1 0).comp p
  tube T p := by
    rw [← T.emb.isInducing.continuousAt_iff]
    constructor
    · exact fun h => ⟨continuous_subtype_val.continuousAt.comp h.fst,
        continuous_subtype_val.continuousAt.comp h.snd⟩
    rintro ⟨h,g⟩
    exact (IsInducing.subtypeVal.continuousAt_iff.mpr h).prodMk
      (IsInducing.subtypeVal.continuousAt_iff.mpr g)
  inv F G _ _ h e f t := F.invCont G h (e.prodMk f) t

def smTest (C : Region.{u} d) {n} {s : Set (Euclidean n)} (x : s) : Test C x where
  pt g := charts C.W.smooth s g x
  tm g := Germ g x
  cont h := h.1
  timeCont h := h.cont
  con _ := Quadratic.germ_const _
  eq e := DGlue.chartsCongr _ e
  realEq e := ⟨fun h => h.congr e,fun h => h.congr e.symm⟩
  scalar h p := scalarPlot (C := C) h p
  tube T p := (T.plots _ n s p x rfl).symm
  inv F G _ _ h e f t := F.invPlot G h (e.pair f) t

def Link (T : Tube C) (x y : C.W.X) (r : ℝ) :=
  ∃ p : T.U × T.I, T.run (p.1,T.ref) = x ∧ T.run p = y ∧ p.2.val = r

theorem testLink (D : Test C o) (T : Tube C) {x y : X → C.W.X} {r : X → ℝ}
    (h : ∀ᶠ z in 𝓝 o, Link T (x z) (y z) (r z)) :
    D.pt y ↔ D.pt x ∧ D.tm r := by
  obtain ⟨p,hp⟩ := chooseNear h
  rw [← D.eq (g := T.run ∘ p) (hp.mono fun _ e => e.2.1),
    ← D.eq (g := T.run ∘ fun z => ((p z).1,T.ref)) (hp.mono fun _ e => e.1),
    ← D.realEq (g := fun z => (p z).2.val) (hp.mono fun _ e => e.2.2),
    D.tube,D.tube]
  simp only [D.con,and_true]

/-- A trajectory in both old exteriors, matched at the middle level. -/
structure Line (P : Piece H a b k q) (Q : Piece H b c i j) where
  l : Base P
  r : Base Q
  join : finish P l = r.val

namespace Line
variable (L : Line P Q)

def mid := L.r.val
def atPoint (y : C.W.X) :=
  (∃ t, P.outer (L.l,t) = y) ∨ (∃ t, Q.outer (L.r,t) = y)

theorem left {y} (h : L.atPoint y) (e : H.h y ≤ b) : ∃ t, P.outer (L.l,t) = y := by
  rcases h with h|⟨t,rfl⟩
  · exact h
  rw [Q.height] at e
  exact ⟨last P,L.join.trans (Q.start (L.r,t) (le_antisymm e t.property.1)).symm⟩

theorem right {y} (h : L.atPoint y) (e : b ≤ H.h y) : ∃ t, Q.outer (L.r,t) = y := by
  rcases h with ⟨t,rfl⟩|h
  · rw [P.height] at e
    have et : t = last P := Subtype.ext (le_antisymm t.property.2 e)
    subst t
    exact ⟨firstTime Q,(Q.start _ rfl).trans L.join.symm⟩
  exact h

theorem midHeight : H.h L.mid = b := L.r.property.1

theorem unique {y z} (h : L.atPoint y) (g : L.atPoint z) (e : H.h y = H.h z) : y = z := by
  rcases le_total (H.h y) b with l|l
  · obtain ⟨s,rfl⟩ := L.left h l
    obtain ⟨t,rfl⟩ := L.left g (e.symm.trans_le l)
    rw [P.height,P.height] at e
    rw [show s = t from Subtype.ext e]
  obtain ⟨s,rfl⟩ := L.right h l
  obtain ⟨t,rfl⟩ := L.right g (e.symm ▸ l)
  rw [Q.height,Q.height] at e
  rw [show s = t from Subtype.ext e]

theorem identify (N : Line P Q) {y} (h : L.atPoint y) (g : N.atPoint y) : L = N := by
  have hl : L.l = N.l ↔ L.r = N.r := by
    constructor
    · intro e
      exact Subtype.ext (L.join.symm.trans ((congrArg (finish P) e).trans N.join))
    intro e
    exact congrArg Prod.fst (P.exterior.1.injective (a₁ := (L.l,last P)) (a₂ := (N.l,last P))
      (L.join.trans ((congrArg Subtype.val e).trans N.join.symm)))
  suffices e : L.l = N.l from by
    have f := hl.mp e
    cases L; cases N; congr
  rcases le_total (H.h y) b with l|l
  · obtain ⟨s,hs⟩ := L.left h l
    obtain ⟨t,ht⟩ := N.left g l
    exact congrArg Prod.fst (P.exterior.1.injective (hs.trans ht.symm))
  obtain ⟨s,hs⟩ := L.right h l
  obtain ⟨t,ht⟩ := N.right g l
  exact hl.mpr (congrArg Prod.fst (Q.exterior.1.injective (hs.trans ht.symm)))

theorem label (p : Prepared P Q S) {y} (h : L.atPoint y) : S.weight y = S.weight L.mid := by
  rcases h with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact (p.left _ _ (last P)).trans (congrArg S.weight L.join)
  exact (p.right _ _ (firstTime Q)).trans (congrArg S.weight (Q.start _ rfl))

theorem existsAt {t} (ht : t ∈ Icc a c) : ∃ y, L.atPoint y ∧ H.h y = t := by
  rcases le_total t b with h|h
  · exact ⟨_,.inl ⟨⟨_,ht.1,h⟩,rfl⟩,P.height _⟩
  exact ⟨_,.inr ⟨⟨_,h,ht.2⟩,rfl⟩,Q.height _⟩


theorem localTube (p : Prepared P Q S) (t : ℝ) :
    ∃ T : Tube C, ∀ᶠ s in 𝓝 t, ∀ (N : Line P Q) y, N.atPoint y → H.h y = s →
      Link T N.mid y s := by
  rcases lt_trichotomy t b with e|rfl|e
  · refine ⟨exteriorTube P (last P),?_⟩
    filter_upwards [gt_mem_nhds e] with s hs N y h hy
    obtain ⟨v,rfl⟩ := N.left h (hy.trans_le hs.le)
    exact ⟨(N.l,v),N.join,rfl,(P.height _).symm.trans hy⟩
  · obtain ⟨l,hl,lb⟩ := exists_between (show (a+t)/2 < t by linarith [P.interval.2.1])
    obtain ⟨m,tm,hm⟩ := exists_between (show t < (t+c)/2 by linarith [Q.interval.2.1])
    have lo : 0 ≤ l := by linarith [P.interval.1,P.interval.2.1]
    have hi : m ≤ 1 := by linarith [Q.interval.2.2,Q.interval.2.1]
    have reg := regularGap P Q hl hm
    let u : Icc l m := ⟨t,lb.le,tm.le⟩
    have tr := (H.flow.travel _ _ lo hi reg).2 _ u.property
    let T : Tube C := ⟨level H.h t,Icc l m,u,fun z => H.flow.move z.1.val z.2.val,tr.1,tr.2.2⟩
    refine ⟨T,?_⟩
    filter_upwards [isOpen_Ioo.eventually_mem (show t ∈ Ioo l m from ⟨lb,tm⟩),
      p.lower.1,p.upper.1] with s hs he hf N y h hy
    refine ⟨(⟨N.mid,N.midHeight⟩,⟨s,Ioo_subset_Icc_self hs⟩),?_,?_,rfl⟩
    · change H.flow.move N.mid t = N.mid
      exact (congrArg (H.flow.move N.mid) N.midHeight.symm).trans (H.flow.stay _)
    change H.flow.move N.mid s = y
    rcases le_total s t with z|z
    · obtain ⟨v,rfl⟩ := N.left h (hy.trans_le z)
      exact ((he v ((P.height _).symm.trans hy) N.l).trans (congrArg (fun x => H.flow.move x s) N.join)).symm
    obtain ⟨v,rfl⟩ := N.right h (hy.symm ▸ z)
    exact ((hf v ((Q.height _).symm.trans hy) N.r).trans
      (congrArg (fun x => H.flow.move x s) (Q.start _ rfl))).symm
  refine ⟨exteriorTube Q (firstTime Q),?_⟩
  filter_upwards [lt_mem_nhds e] with s hs N y h hy
  obtain ⟨v,rfl⟩ := N.right h (hy.symm ▸ hs.le)
  exact ⟨(N.r,v),Q.start _ rfl,rfl,(Q.height _).symm.trans hy⟩

theorem transfer (p : Prepared P Q S) (D : Test C o) {N : X → Line P Q} {y : X → C.W.X}
    {t : X → ℝ} (h : ∀ᶠ x in 𝓝 o, (N x).atPoint (y x) ∧ H.h (y x) = t x)
    (ct : ContinuousAt t o) : D.pt y ↔ D.pt (fun x => (N x).mid) ∧ D.tm t := by
  obtain ⟨T,hT⟩ := localTube p (t o)
  apply testLink D T
  filter_upwards [ct.eventually hT,h] with x e g
  exact e _ _ g.1 g.2
end Line


theorem seam {x : Base P} {u : Rim k q} (e : x.val = P.foot (rim u)) (t : Icc a b) :
    P.outer (x,t) ∈ range P.inner := by
  have h := congrArg Prod.snd (Quadratic.coords_recover u (relativeTime a b t.val) _ P.pos)
  have he : f (recover (dirs u,relativeTime a b t.val,P.size)) = relativeTime a b t.val :=
    congrArg Prod.fst h
  refine ⟨⟨recover (dirs u,relativeTime a b t.val,P.size),
    by exact ⟨by rw [he]; exact rel_mem P.interval.2.1 t.property,(congrArg Prod.snd h).le⟩⟩,
    (P.meet _ _).mpr ⟨u,rfl,e⟩⟩

theorem seamAll {x : Base P} {s : Icc a b} (h : P.outer (x,s) ∈ range P.inner)
    (t : Icc a b) : P.outer (x,t) ∈ range P.inner := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨u,_,e⟩ := (P.meet _ _).mp hz
  exact seam e t

/-- A regular interval adjoining an unchanged end, with both old products straight. -/
structure Band (B : Piece H a b k q) where
  l : ℝ
  m : ℝ
  lo : a ≤ l
  hi : m ≤ b
  reg : regular C H.h l m
  ref : Icc a b
  mem : ref.val ∈ Icc l m
  straight : StraightOn B ref (Icc l m)
  interior : ∃ t ∈ Icc l m, t ∈ Ioo a b
  near : ∀ᶠ s in 𝓝 ref.val, s ∈ Icc a b → s ∈ Icc l m
  ends : ∀ t ∈ Icc l m, t = ref.val ∨ t ∈ Ioo a b

namespace Band
variable (B : Band P)

def tube : Tube C :=
  let tr := (H.flow.travel _ _ (P.interval.1.trans B.lo) (B.hi.trans P.interval.2.2) B.reg).2 _ B.mem
  ⟨level H.h B.ref.val,Icc B.l B.m,⟨_,B.mem⟩,fun z => H.flow.move z.1.val z.2.val,tr.1,tr.2.2⟩

theorem trip {x} (h : H.h x ∈ Icc B.l B.m) {t} (ht : t ∈ Icc B.l B.m) :
    H.h (H.flow.move x t) = t ∧ ∀ s ∈ Icc B.l B.m,
      H.flow.move (H.flow.move x t) s = H.flow.move x s :=
  (H.flow.travel _ _ (P.interval.1.trans B.lo) (B.hi.trans P.interval.2.2) B.reg).1 x h t ht

theorem link {x} (h : H.h x ∈ Icc B.l B.m) :
    Link B.tube (H.flow.move x B.ref.val) x (H.h x) := by
  have tr := B.trip h B.mem
  exact ⟨(⟨_,tr.1⟩,⟨_,h⟩), (tr.2 _ B.mem), (tr.2 _ h).trans (H.flow.stay _),rfl⟩

theorem outer {x : Base P} {t : Icc a b} (ht : t.val ∈ Icc B.l B.m) :
    H.flow.move (P.outer (x,t)) B.ref.val = P.outer (x,B.ref) := by
  have h := P.height (x,B.ref)
  have tr := B.trip (x := P.outer (x,B.ref)) (h.symm ▸ B.mem) ht
  rw [B.straight.1 t ht,tr.2 _ B.mem]
  exact (congrArg (H.flow.move _) h.symm).trans (H.flow.stay _)

theorem inner {x} (h : H.h x ∈ Icc B.l B.m) :
    x ∈ range P.inner ↔ H.flow.move x B.ref.val ∈ range P.inner := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨w,_,hw,e⟩ := B.straight.2 z h
    have tr := B.trip (x := P.inner w) (hw.symm ▸ B.mem) h
    exact ⟨w,by rw [e,tr.2 _ B.mem]; exact ((congrArg (H.flow.move _) hw.symm).trans
      (H.flow.stay _)).symm⟩
  intro e
  have m : x ∈ slab H.h a b := ⟨B.lo.trans h.1,h.2.trans B.hi⟩
  rw [← P.cover] at m
  rcases m with g|⟨⟨p,t⟩,rfl⟩
  · exact g
  rw [P.height] at h
  rw [B.outer h] at e
  exact seamAll e t

theorem propagate {x} (h : H.h x ∈ Icc B.l B.m) {t} (ht : t ∈ Icc B.l B.m)
    (hx : x ∈ range P.inner) : H.flow.move x t ∈ range P.inner := by
  have tr := B.trip h ht
  apply (B.inner (x := H.flow.move x t) (tr.1.symm ▸ ht)).mpr
  rw [tr.2 _ B.mem]
  exact (B.inner h).mp hx

theorem plateau {W : C.W.X → ℝ × ℝ} {v : ℝ × ℝ}
    (inside : ∀ z, W (P.inner z) = v) (al : Along P W)
    (edge : ∀ z p, P.inner z = P.outer p → ∀ᶠ q in 𝓝 p, W (P.outer q) = v)
    {x} (h : H.h x ∈ Icc B.l B.m) (hx : x ∈ range P.inner) :
    ∀ᶠ y in 𝓝 x, H.h y ∈ Icc a b → W y = v := by
  rcases B.ends _ h with e|e
  · obtain ⟨t,ht,hi⟩ := B.interior
    have hm := B.propagate h ht hx
    have hn := innerPlateau P inside edge (x := H.flow.move x t)
      (by rw [(B.trip h ht).1]; exact hi) hm
    let u : B.tube.U × B.tube.I := (⟨x,e⟩,⟨_,h⟩)
    have eu : B.tube.run u = x := H.flow.stay _
    have ce : Continuous (fun p : B.tube.U × B.tube.I => B.tube.run (p.1,⟨t,ht⟩)) :=
      B.tube.emb.continuous.comp (continuous_fst.prodMk continuous_const)
    have ne : ∀ᶠ p in 𝓝 u, W (B.tube.run (p.1,⟨t,ht⟩)) = v :=
      (ce.continuousAt (x := u)).eventually (p := fun y => W y = v) hn
    rw [B.tube.emb.isInducing.nhds_eq_comap u,eu,eventually_comap] at ne
    filter_upwards [ne,(heightContinuous H).continuousAt.eventually (show ∀ᶠ s in 𝓝 (H.h x),
      s ∈ Icc a b → s ∈ Icc B.l B.m by rw [e]; exact B.near)] with y hy he my
    have m := he my
    have cov : y ∈ slab H.h a b := my
    rw [← P.cover] at cov
    rcases cov with ⟨z,rfl⟩|⟨⟨p,s⟩,rfl⟩
    · exact inside z
    rw [P.height] at m
    let t' : Icc a b := ⟨t,B.lo.trans ht.1,ht.2.trans B.hi⟩
    refine (al p s t').trans ?_
    rw [B.straight.1 t' ht]
    exact hy (⟨P.outer (p,B.ref),P.height _⟩,⟨_,m⟩) (B.straight.1 s m p).symm
  exact (innerPlateau P inside edge e hx).mono fun _ g _ => g
end Band


variable {l m r s β : ℝ} {n o' : ℕ} {J : Piece H r s n o'}

structure System (S : Schedule P Q) (K : Height C) (l m : ℝ) (J : Piece H r s n o') where
  p : Prepared P Q S
  e : K.h = S.read
  sub : Icc l m ⊆ Icc a c
  B : Band J
  v : ℝ × ℝ
  inside : ∀ z, S.weight (J.inner z) = v
  times : ∀ t ∈ Icc a c, S.later.mix S.earlier v t ∈ Icc l m → t ∈ Icc B.l B.m
  proj : ∀ (N : Line P Q) y, N.atPoint y → H.h y ∈ Icc B.l B.m →
    ∃ z : Base J, J.outer (z,B.ref) = H.flow.move y B.ref.val ∧
      ∀ w, N.atPoint w → H.h w ∈ Icc B.l B.m → J.outer (z,B.ref) = H.flow.move w B.ref.val
  plateau : ∀ x ∈ range J.inner, H.h x ∈ Icc B.l B.m →
    ∀ᶠ y in 𝓝 x, H.h y ∈ Icc a c → S.weight y = v

namespace System
variable (A : System S K l m J) {x y z : C.W.X}

def Good (_A : System S K l m J) (x : C.W.X) := x ∈ range J.inner ∨ ∃ N : Line P Q, N.atPoint x

/-- Within the new slab, use either a common exterior trajectory or a flow
trajectory in the straight part of the other handle. The descriptions can
overlap on a rim. The special weight makes their projections agree. -/
def Same (x y : C.W.X) :=
  x ∈ slab K.h l m ∧ y ∈ slab K.h l m ∧
  ((∃ N : Line P Q, N.atPoint x ∧ N.atPoint y) ∨
    (x ∈ range J.inner ∧ y ∈ range J.inner ∧
      H.flow.move x A.B.ref.val = H.flow.move y A.B.ref.val))

include A in
theorem old (h : x ∈ slab K.h l m) : H.h x ∈ Icc a c := by
  have e : x ∈ slab K.h a c := A.sub h
  rw [A.e,S.wholeSlab] at e
  exact e

theorem mem (h : x ∈ slab K.h l m) (e : S.weight x = A.v) :
    H.h x ∈ Icc A.B.l A.B.m := by
  apply A.times _ (A.old h)
  rw [A.e] at h
  change S.later.mix S.earlier (S.weight x) (H.h x) ∈ Icc l m at h
  rwa [e] at h

theorem label (h : A.Same x y) : S.weight x = S.weight y := by
  rcases h.2.2 with ⟨N,hx,hy⟩|⟨⟨u,hu⟩,⟨w,hw⟩,_⟩
  · exact (N.label A.p hx).trans (N.label A.p hy).symm
  rw [← hu,← hw,A.inside,A.inside]

theorem symm (h : A.Same x y) : A.Same y x := by
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with ⟨N,hx,hy⟩|⟨hx,hy,e⟩
  · exact .inl ⟨N,hy,hx⟩
  exact .inr ⟨hy,hx,e.symm⟩

theorem special (h : A.Same x y) (e : S.weight x = A.v) :
    H.flow.move x A.B.ref.val = H.flow.move y A.B.ref.val := by
  rcases h.2.2 with ⟨N,hx,hy⟩|g
  · obtain ⟨_,u,w⟩ := A.proj N _ hx (A.mem h.1 e)
    exact u.symm.trans (w _ hy (A.mem h.2.1 ((A.label h).symm.trans e)))
  exact g.2.2

theorem ordinary (h : A.Same x y) (e : S.weight x ≠ A.v) :
    ∃ N : Line P Q, N.atPoint x ∧ N.atPoint y := by
  refine h.2.2.resolve_right ?_
  rintro ⟨⟨u,hu⟩,_⟩
  exact e (hu ▸ A.inside u)

theorem unique (h : A.Same x y) (g : A.Same x z) (eq : K.h y = K.h z) : y = z := by
  rw [A.e] at eq
  unfold Schedule.read at eq
  rw [← A.label h,← A.label g] at eq
  have t := (S.later.mono S.earlier (S.valid _ (A.old h.1))).injective eq
  by_cases e : S.weight x = A.v
  · have hy := A.mem h.2.1 ((A.label h).symm.trans e)
    have hz := A.mem g.2.1 ((A.label g).symm.trans e)
    have ey := ((A.B.trip hy A.B.mem).2 _ hy).trans (H.flow.stay _)
    have ez := ((A.B.trip hz A.B.mem).2 _ hz).trans (H.flow.stay _)
    rw [← A.special h e,t] at ey
    rw [← A.special g e] at ez
    exact ey.symm.trans ez
  obtain ⟨N,nx,ny⟩ := A.ordinary h e
  obtain ⟨M,mx,mz⟩ := A.ordinary g e
  cases N.identify M nx mx
  exact N.unique ny mz t

theorem reach (hx : x ∈ slab K.h l m) (g : A.Good x) {t} (ht : t ∈ Icc l m) :
    ∃ y, A.Same x y ∧ K.h y = t := by
  let w := S.weight x
  let u := S.later.unmix S.earlier w t
  have eq : S.later.mix S.earlier w u = t := S.later.right _ _ _
  have hu : u ∈ Icc a c := by
    have inc := S.later.invMono S.earlier (S.valid x (A.old hx))
    exact ⟨(S.later.invFixed _ (S.valid x (A.old hx)) a (by simp)).symm.trans_le
      (inc.monotone (A.sub ht).1),(inc.monotone (A.sub ht).2).trans_eq
      (S.later.invFixed _ (S.valid x (A.old hx)) c (by simp))⟩
  suffices f : ∃ y, H.h y = u ∧ S.weight y = w ∧
      ((∃ N : Line P Q, N.atPoint x ∧ N.atPoint y) ∨ (x ∈ range J.inner ∧ y ∈ range J.inner ∧
        H.flow.move x A.B.ref.val = H.flow.move y A.B.ref.val)) by
    obtain ⟨y,hy,ew,rel⟩ := f
    have e : K.h y = t := by rw [A.e,Schedule.read,hy,ew,eq]
    exact ⟨y,⟨hx,show K.h y ∈ Icc l m by rwa [e],rel⟩,e⟩
  rcases g with h|⟨N,h⟩
  · have ew : w = A.v := by obtain ⟨z,hz⟩ := h; unfold w; exact hz ▸ A.inside z
    have m₁ := A.mem hx ew
    have m₂ := A.times _ hu (by rw [← ew,eq]; exact ht)
    have tr := A.B.trip m₁ m₂
    have inn := A.B.propagate m₁ m₂ h
    refine ⟨_,tr.1,?_,.inr ⟨h,inn,(tr.2 _ A.B.mem).symm⟩⟩
    obtain ⟨z,hz⟩ := inn
    rw [← hz,A.inside,ew]
  obtain ⟨y,hy,ey⟩ := N.existsAt hu
  exact ⟨y,ey,(N.label A.p hy).trans (N.label A.p h).symm,.inl ⟨N,h,hy⟩⟩


theorem transfer (D : Test C o) {f g : X → C.W.X} (rel : ∀ x, A.Same (f x) (g x))
    (hf : D.pt f) (ht : D.tm (K.h ∘ g)) : D.pt g := by
  have oldTime (h₁ : D.tm (fun x => (S.weight (f x)).1))
      (h₂ : D.tm (fun x => (S.weight (f x)).2)) : D.tm (H.h ∘ g) := by
    have adm : ∀ᶠ x in 𝓝 o, Admissible (S.weight (f x)) :=
      Eventually.of_forall fun x => S.valid _ (A.old (rel x).1)
    apply (D.realEq _).mp (D.inv S.later S.earlier adm h₁ h₂ ht)
    filter_upwards [adm] with x hx
    simp only [Function.comp_apply,A.e,Schedule.read,← A.label (rel x)]
    exact S.later.left _ hx _
  by_cases h : f o ∈ range J.inner
  · obtain ⟨z,hz⟩ := h
    have ev := (D.cont hf).eventually (A.plateau _ ⟨z,hz⟩
      (A.mem (rel o).1 (hz ▸ A.inside z)))
    have eq : ∀ᶠ x in 𝓝 o, S.weight (f x) = A.v := ev.mono fun x e => e (A.old (rel x).1)
    have t := oldTime ((D.realEq (eq.mono fun _ e => congrArg Prod.fst e.symm)).mp (D.con _))
      ((D.realEq (eq.mono fun _ e => congrArg Prod.snd e.symm)).mp (D.con _))
    have a : ∀ᶠ x in 𝓝 o, Link A.B.tube (H.flow.move (f x) A.B.ref.val) (f x) (H.h (f x)) :=
      eq.mono fun x e => A.B.link (A.mem (rel x).1 e)
    have b : ∀ᶠ x in 𝓝 o, Link A.B.tube (H.flow.move (f x) A.B.ref.val) (g x) (H.h (g x)) := by
      filter_upwards [eq] with x e
      rw [A.special (rel x) e]
      exact A.B.link (A.mem (rel x).2.1 ((A.label (rel x)).symm.trans e))
    exact (testLink D _ b).mpr ⟨((testLink D _ a).mp hf).1,t⟩
  let := C.W.smooth.topologicalManifold.hausdorff
  have ev := (D.cont hf).eventually ((innerCompact J).isClosed.isOpen_compl.eventually_mem h)
  obtain ⟨N,hN⟩ := chooseNear (ev.mono fun x e =>
    (rel x).2.2.resolve_right fun u => e u.1)
  have hm := ((Line.transfer A.p D (N := N) (y := f) (t := H.h ∘ f)
    (hN.mono fun _ e => ⟨e.1,rfl⟩) (D.timeCont (D.scalar H.morse.1 hf))).mp hf).1
  obtain ⟨u,v,hu,hv,he,_⟩ := S.middle
  have eq : ∀ᶠ x in 𝓝 o, S.weight (f x) = (u (N x).mid,v (N x).mid) :=
    hN.mono fun x e => ((N x).label A.p e.1).trans (he (N x).midHeight)
  have t := oldTime ((D.realEq (eq.mono fun _ e => congrArg Prod.fst e.symm)).mp (D.scalar hu hm))
    ((D.realEq (eq.mono fun _ e => congrArg Prod.snd e.symm)).mp (D.scalar hv hm))
  exact (Line.transfer A.p D (N := N) (y := g) (t := H.h ∘ g)
    (hN.mono fun _ e => ⟨e.2,rfl⟩) (D.timeCont t)).mpr ⟨hm,t⟩
end System


variable {A : System S K l m J} {α γ : ℕ}
/-- Matching data for adjoining an inner block to the reparametrized exterior. -/
structure Fill (A : System S K l m J) (U : InnerBlock C S.read l m α γ β) where
  cover : ∀ x ∈ slab K.h l m, x ∉ range U.inner → A.Good x
  apart : Disjoint (range J.inner) (range U.inner)
  rimLine : Rim α γ → Line P Q
  touch : ∀ N : Line P Q, ∀ x ∈ range U.inner, N.atPoint x → ∃ w, N = rimLine w
  border : ∀ w (t : Icc l m), ∃ z, z.val = recover (dirs w,relativeTime l m t.val,β) ∧
    (rimLine w).atPoint (U.inner z)
  escape : ∃ r : Radius, ∀ p, p.1.2.val < r.val → C.side p ∉ range U.inner

namespace Fill
variable {U : InnerBlock C S.read l m α γ β} (F : Fill A U)

abbrev Domain (K : Height C) (U : InnerBlock C S.read l m α γ β) :=
  ↥(level K.h l \ U.foot '' {p | ‖p.2.val‖ < 1})

theorem stamp (A : System S K l m J) (U : InnerBlock C S.read l m α γ β) (z) : K.h (U.inner z) = absoluteTime l m (f z.val) := by
  rw [A.e]; exact U.time z

theorem low (w) : (F.rimLine w).atPoint (U.foot (rim w)) := by
  obtain ⟨z,h,e⟩ := F.border w ⟨l,le_rfl,U.interval.2.1.le⟩
  obtain ⟨u,hu,eu⟩ := U.low (rim w)
  change z.val = recover (dirs w,relativeTime l m l,β) at h
  rw [relLow,← Quadratic.rim_bottom U.pos,← hu] at h
  rwa [← eu,← show z = u from Subtype.ext h]

theorem rimAt (w) (t : Icc l m) :
    ∃ z, z.val = recover (dirs w,relativeTime l m t.val,β) ∧
      (F.rimLine w).atPoint (U.inner z) ∧ K.h (U.inner z) = t.val := by
  obtain ⟨z,h,e⟩ := F.border w t
  refine ⟨z,h,e,?_⟩
  rw [stamp A U z,h,show f (recover (dirs w,relativeTime l m t.val,β)) = relativeTime l m t.val
    from congrArg Prod.fst (congrArg Prod.snd (Quadratic.coords_recover _ _ _ U.pos)),
    absolute_relative U.interval.2.1]

include F in
theorem good (x : Domain K U) : A.Good x.val := by
  have h : K.h x.val = l := x.property.1
  by_cases m : x.val ∈ range U.inner
  · obtain ⟨z,hz⟩ := m
    rw [← hz,stamp A U] at h
    have ht : f z.val = -1 := by rw [← relative_absolute U.interval.2.1 (f z.val),h,relLow]
    have m : z.val ∈ range (@QuadraticData.bottom α γ β) := by
      rw [Quadratic.bottom_range U.pos]; exact ⟨z.property,ht⟩
    obtain ⟨p,hp⟩ := m
    obtain ⟨u,hu,eu⟩ := U.low p
    have e : U.foot p = x.val := eu.symm.trans ((congrArg U.inner
      (Subtype.ext (hu.trans hp))).trans hz)
    have hn : ‖p.2.val‖ = 1 := le_antisymm p.2.property (le_of_not_gt fun g =>
      x.property.2 ⟨p,g,e⟩)
    exact .inr ⟨_, e ▸ F.low (p.1,⟨p.2.val,hn⟩)⟩
  exact F.cover _ (show K.h x.val ∈ Icc l _ by rw [h]; exact ⟨le_rfl,U.interval.2.1.le⟩) m

include F in
theorem base {x} (hx : K.h x = l) (g : A.Good x) :
    x ∈ level K.h l \ U.foot '' {p | ‖p.2.val‖ < 1} := by
  refine ⟨hx,?_⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨z,_,ez⟩ := U.low p
  rcases g with h|⟨N,h⟩
  · exact disjoint_left.mp F.apart h ⟨z,ez⟩
  obtain ⟨w,rfl⟩ := F.touch N _ ⟨z,ez⟩ h
  have ht : K.h (U.foot (rim w)) = l := by rw [A.e]; exact U.left.2.1 (mem_range_self _)
  have eq : H.h (U.foot p) = H.h (U.foot (rim w)) := by
    have g : K.h (U.foot p) = K.h (U.foot (rim w)) := hx.trans ht.symm
    rw [A.e,Schedule.read,Schedule.read,(F.rimLine w).label A.p h,
      (F.rimLine w).label A.p (F.low w)] at g
    apply (S.later.mono S.earlier (S.valid _ (show H.h (F.rimLine w).mid ∈ Icc a c by
      rw [Line.midHeight]; exact ⟨P.interval.2.1.le,Q.interval.2.1.le⟩))).injective g
  have ep := U.left.1.injective ((F.rimLine w).unique h (F.low w) eq)
  subst p
  exact (not_lt_of_ge w.2.property.ge) hp

include F in
theorem run (p : Domain K U × Icc l m) : ∃ y, A.Same p.1.val y ∧ K.h y = p.2.val :=
  A.reach (show K.h p.1.val ∈ Icc l m by rw [show K.h p.1.val = l from p.1.property.1]
                                         exact ⟨le_rfl,U.interval.2.1.le⟩) (F.good _) p.2.property

def outer (p : Domain K U × Icc l m) := (F.run p).choose
theorem same (p) : A.Same p.1.val (F.outer p) := (F.run p).choose_spec.1
theorem height (p) : K.h (F.outer p) = p.2.val := (F.run p).choose_spec.2

theorem inj : Function.Injective F.outer := by
  intro x y e
  have g := A.symm (F.same x)
  rw [e] at g
  exact Prod.ext (Subtype.ext (A.unique g (A.symm (F.same y))
    ((show K.h x.1.val = l from x.1.property.1).trans (show K.h y.1.val = l from y.1.property.1).symm)))
    (Subtype.ext ((F.height x).symm.trans ((congrArg K.h e).trans (F.height y))))

theorem test (D : Test C o) (p : X → Domain K U × Icc l m) :
    D.pt (F.outer ∘ p) ↔ D.pt (fun x => (p x).1.val) ∧ D.tm (fun x => (p x).2.val) := by
  have e : K.h ∘ (F.outer ∘ p) = fun x => (p x).2.val := funext fun _ => F.height _
  rw [← e]
  exact ⟨fun h => ⟨A.transfer D (fun x => A.symm (F.same (p x))) h (by
    rw [show K.h ∘ (fun x => (p x).1.val) = fun _ => l from funext fun x => (p x).1.property.1]
    exact D.con _),D.scalar K.morse.1 h⟩,
    fun h => A.transfer D (fun x => F.same (p x)) h.1 h.2⟩

theorem embedding : IsEmbedding F.outer := by
  let E := Equiv.ofInjective F.outer F.inj
  have cf : Continuous E := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun x => (F.test (ctTest C x) id).mpr ?_
    exact ⟨(continuous_subtype_val.comp continuous_fst).continuousAt,
      (continuous_subtype_val.comp continuous_snd).continuousAt⟩
  have cg : Continuous E.symm := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have e : F.outer ∘ E.symm = Subtype.val := funext fun y =>
      congrArg Subtype.val (E.apply_symm_apply y)
    have h := (F.test (ctTest C x) E.symm).mp (by rw [e]; exact continuous_subtype_val.continuousAt)
    exact (IsInducing.subtypeVal.continuousAt_iff.mpr h.1).prodMk
      (IsInducing.subtypeVal.continuousAt_iff.mpr h.2)
  exact IsEmbedding.subtypeVal.comp (show IsEmbedding E from
    (Homeomorph.mk E cf cg).isEmbedding)


theorem coverEq : range U.inner ∪ range F.outer = slab K.h l m := by
  ext y
  constructor
  · rintro (⟨z,rfl⟩|⟨p,rfl⟩)
    · change K.h _ ∈ Icc l m
      rw [stamp A U]
      have h : f z.val ∈ Icc (-1:ℝ) 1 := z.property.1
      unfold absoluteTime
      constructor <;> nlinarith [h.1,h.2,U.interval.2.1]
    exact (F.same p).2.1
  intro hy
  by_cases g : y ∈ range U.inner
  · exact .inl g
  obtain ⟨x,hx,e⟩ := A.reach hy (F.cover _ hy g) (left_mem_Icc.mpr U.interval.2.1.le)
  have m : A.Good x := by
    rcases hx.2.2 with ⟨N,_,h⟩|⟨_,h,_⟩
    · exact .inr ⟨N,h⟩
    exact .inl h
  let p : Domain K U × Icc l _ := (⟨x,F.base e m⟩,⟨_,hy⟩)
  exact .inr ⟨p,A.unique (F.same p) (A.symm hx) (F.height p)⟩

theorem meet (z p) : U.inner z = F.outer p ↔ ∃ w : Rim α γ,
    z.val = recover (dirs w,relativeTime l m p.2.val,β) ∧ p.1.val = U.foot (rim w) := by
  constructor
  · intro e
    have h := F.same p
    rw [← e] at h
    obtain ⟨N,hx,hy⟩ := h.2.2.resolve_right fun g =>
      disjoint_left.mp F.apart g.2.1 (mem_range_self z)
    obtain ⟨w,rfl⟩ := F.touch N _ (mem_range_self z) hy
    obtain ⟨u,hu,gu,tu⟩ := F.rimAt w p.2
    have hh : K.h (U.inner z) = p.2.val := (congrArg K.h e).trans (F.height p)
    have ht : K.h (U.foot (rim w)) = l := by rw [A.e]; exact U.left.2.1 (mem_range_self _)
    have hs : A.Same p.1.val (U.inner u) :=
      ⟨h.1,show K.h _ ∈ Icc l m by rw [tu]; exact p.2.property,.inl ⟨_,hx,gu⟩⟩
    have hb : A.Same (U.inner z) (U.foot (rim w)) :=
      ⟨h.2.1,show K.h _ ∈ Icc l m by rw [ht]; exact ⟨le_rfl,U.interval.2.1.le⟩,
       .inl ⟨_,hy,F.low w⟩⟩
    exact ⟨w,(congrArg Subtype.val (U.emb.injective
      (A.unique h hs (hh.trans tu.symm)))).trans hu,
      A.unique (A.symm h) hb ((show K.h p.1.val = l from p.1.property.1).trans ht.symm)⟩
  rintro ⟨w,hw,e⟩
  obtain ⟨u,hu,gu,tu⟩ := F.rimAt w p.2
  have hz : z = u := Subtype.ext (hw.trans hu.symm)
  subst z
  have hs : A.Same p.1.val (U.inner u) :=
    ⟨(F.same p).1,show K.h _ ∈ Icc l m by rw [tu]; exact p.2.property,
     .inl ⟨_,e.symm ▸ F.low w,gu⟩⟩
  exact A.unique hs (F.same p) (tu.trans (F.height p).symm)

theorem sideLines (P : Piece H a b k q) (Q : Piece H b c i j) :
    ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
      ∃ N : Line P Q, ∀ t : unitInterval, t.val ∈ Icc a c → N.atPoint (C.side (p,t)) := by
  obtain ⟨r,hr⟩ := P.fixed
  obtain ⟨s,hs⟩ := Q.fixed
  refine ⟨min r (min s H.width),?_⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := (lt_min_iff.mp hp).imp_right lt_min_iff.mp
  let u : unitInterval := ⟨b,Q.interval.1,P.interval.2.2⟩
  let v : unitInterval := ⟨a,P.interval.1,P.interval.2.1.le.trans P.interval.2.2⟩
  obtain ⟨⟨x,t⟩,ex,hx⟩ := (hr p h₁ u (last P).property).2
  obtain ⟨⟨y,w⟩,ey,hy⟩ := (hs p h₂ u (firstTime Q).property).2
  have e : t = last P := Subtype.ext ((P.height (x,t)).symm.trans
    ((congrArg H.h ex).trans (H.side p h₃ u).1))
  subst t
  refine ⟨⟨x,y,ex.trans (hy u rfl).symm⟩,?_⟩
  intro z hz
  rcases le_total z.val b with h|h
  · obtain ⟨⟨x',t⟩,e',h'⟩ := (hr p h₁ z ⟨hz.1,h⟩).2
    have e : x' = x := Subtype.ext ((h' v rfl).trans (hx v rfl).symm)
    subst x'
    exact .inl ⟨_,e'⟩
  obtain ⟨⟨y',t⟩,e',h'⟩ := (hs p h₂ z ⟨h,hz.2⟩).2
  have e : y' = y := Subtype.ext ((h' u rfl).trans (hy u rfl).symm)
  subst y'
  exact .inr ⟨_,e'⟩

def piece : Piece K l m α γ where
  dim := U.dim
  interval := U.interval
  size := β
  pos := U.pos
  inner := U.inner
  emb := U.emb
  smooth := U.smooth
  time := stamp A U
  foot := U.foot
  free := U.free
  low := U.low
  high := U.high
  left := by rw [A.e]; exact U.left
  right := by rw [A.e]; exact U.right
  critical := by rw [A.e]; exact U.critical
  outer := F.outer
  exterior := ⟨F.embedding,fun _ _ _ g x _ => (F.test (smTest C x) g).symm⟩
  start := by
    intro p hp
    have h := F.same p
    have g : A.Same p.1.val p.1.val := by
      refine ⟨h.1,h.1,?_⟩
      rcases h.2.2 with ⟨N,n,_⟩|⟨e,_⟩
      · exact .inl ⟨N,n,n⟩
      exact .inr ⟨e,e,rfl⟩
    exact A.unique h g ((F.height p).trans (hp.trans (show K.h p.1.val = l from p.1.property.1).symm))
  height := F.height
  cover := F.coverEq
  meet := F.meet
  fixed := by
    obtain ⟨r,hr⟩ := sideLines P Q
    obtain ⟨s,hs⟩ := F.escape
    refine ⟨min r (min s K.width),?_⟩
    intro p hp t ht
    obtain ⟨h₁,h₂,h₃⟩ := (lt_min_iff.mp hp).imp_right lt_min_iff.mp
    obtain ⟨N,hN⟩ := hr p h₁
    let v : unitInterval := ⟨l,U.interval.1,U.interval.2.1.le.trans U.interval.2.2⟩
    have hv := hN v (A.sub (left_mem_Icc.mpr U.interval.2.1.le))
    have ev := (K.side p h₃ v).1
    have et := (K.side p h₃ t).1
    let z : Domain K U × Icc l m := (⟨_,F.base ev (.inr ⟨N,hv⟩)⟩,⟨_,ht⟩)
    have g : A.Same z.1.val (C.side (p,t)) :=
      ⟨(F.same z).1,show K.h _ ∈ Icc l m by rwa [et],.inl ⟨N,hv,hN _ (A.sub ht)⟩⟩
    exact ⟨hs _ h₂,z,A.unique (F.same z) g ((F.height z).trans et.symm),
      fun u hu => congrArg (fun w => C.side (p,w)) (Subtype.ext hu.symm)⟩

theorem graph {x y} (h : A.Same x y) (hx : K.h x = l) (hy : K.h y = m)
    (nx : x ∉ range U.inner) (ny : y ∉ range U.inner) : F.piece.graph x y := by
  let p : Domain K U × Icc l m :=
    (⟨x,F.base hx (F.cover x h.1 nx)⟩,⟨m,U.interval.2.1.le,le_rfl⟩)
  refine ⟨?_,?_,p,rfl,rfl,A.unique (F.same p) h ((F.height p).trans hy.symm)⟩
  · rintro ⟨u,e⟩
    obtain ⟨z,_,ez⟩ := U.low u
    exact nx ⟨z,ez.trans e⟩
  rintro ⟨u,e⟩
  obtain ⟨z,_,ez⟩ := U.high u
  exact ny ⟨z,ez.trans e⟩
end Fill


theorem firstEdge (p : Prepared P Q S) (z u) (e : P.inner z = P.outer u) :
    ∀ᶠ q in 𝓝 u, S.weight (P.outer q) = (1,0) := by
  obtain ⟨f,g,_,_,eq,h,_⟩ := S.middle
  obtain ⟨w,_,hw⟩ := (P.meet _ _).mp e
  have hn := h (rim w.swap)
  rw [← onSeam P _ _ hw] at hn
  have ct : Continuous (fun q : Base P × Icc a b => finish P q.1) :=
    P.exterior.1.continuous.comp (continuous_fst.prodMk continuous_const)
  filter_upwards [ct.continuousAt.eventually hn] with v hv
  exact (p.left v.1 v.2 (last P)).trans ((eq (P.height (v.1,last P))).trans hv)

theorem secondEdge (p : Prepared P Q S) (z u) (e : Q.inner z = Q.outer u) :
    ∀ᶠ q in 𝓝 u, S.weight (Q.outer q) = (0,1) := by
  obtain ⟨f,g,_,_,eq,_,h⟩ := S.middle
  obtain ⟨w,_,hw⟩ := (Q.meet _ _).mp e
  have hn := h (rim w)
  rw [← hw] at hn
  have ct : Continuous (fun q : Base Q × Icc b c => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  filter_upwards [(ct.continuousAt (x := u)).eventually hn] with v hv
  exact (p.right v.1 v.2 (firstTime Q)).trans ((congrArg S.weight (Q.start _ rfl)).trans
    ((eq v.1.property.1).trans hv))

theorem earlySystem (p : Prepared P Q S) (e : K.h = S.read) :
    ∃ A : System S K a (cut a b c) P, A.B.ref.val = a ∧ A.B.m < b := by
  obtain ⟨t,ht,et,g⟩ := p.bottom
  have tb : t < b := by linarith [ht.2,P.interval.2.1]
  let B : Band P := {
    l := a
    m := t
    lo := le_rfl
    hi := tb.le
    reg := regularSide P le_rfl tb.le fun h => ht.2.not_ge h.2
    ref := firstTime P
    mem := ⟨le_rfl,ht.1.le⟩
    straight := g
    interior := ⟨t,⟨ht.1.le,le_rfl⟩,ht.1,tb⟩
    near := by
      change ∀ᶠ s in 𝓝 a, _
      filter_upwards [gt_mem_nhds ht.1] with s hs h
      exact ⟨h.1,hs.le⟩
    ends := fun s h => h.1.eq_or_lt.imp Eq.symm (fun u => ⟨u,h.2.trans_lt tb⟩) }
  refine ⟨⟨p,e,fun _ h => ⟨h.1,h.2.trans (Schedule.cutBounds P Q).2.le⟩,
    B,(1,0),S.first,?_,?_,?_⟩,rfl,tb⟩
  · intro u hu h
    simp only [Clock.mix,sub_self,zero_mul,one_mul,zero_add,add_zero] at h
    exact ⟨hu.1,S.later.increasing.le_iff_le.mp (h.2.trans_eq et.symm)⟩
  · have f (N : Line P Q) y (h : N.atPoint y) (m : H.h y ∈ Icc B.l B.m) :
        P.outer (N.l,B.ref) = H.flow.move y B.ref.val := by
      obtain ⟨v,rfl⟩ := N.left h (m.2.trans B.hi)
      rw [P.height] at m
      exact (B.outer m).symm
    exact fun N y h m => ⟨_,f N y h m,f N⟩
  intro x hx h
  filter_upwards [B.plateau S.first p.left (firstEdge p) h hx,
    (heightContinuous H).continuousAt.eventually (gt_mem_nhds (h.2.trans_lt tb))] with y hy g m
  exact hy ⟨m.1,g.le⟩

theorem lateSystem (p : Prepared P Q S) (e : K.h = S.read) :
    ∃ A : System S K (cut a b c) c Q, A.B.ref.val = c ∧ b < A.B.l := by
  obtain ⟨t,ht,et,g⟩ := p.top
  have bt : b < t := by linarith [ht.1,Q.interval.2.1]
  let B : Band Q := {
    l := t
    m := c
    lo := bt.le
    hi := le_rfl
    reg := regularSide Q bt.le le_rfl fun h => ht.1.not_ge h.1
    ref := last Q
    mem := ⟨ht.2.le,le_rfl⟩
    straight := g
    interior := ⟨t,⟨le_rfl,ht.2.le⟩,bt,ht.2⟩
    near := by
      change ∀ᶠ s in 𝓝 c, _
      filter_upwards [lt_mem_nhds ht.2] with s hs h
      exact ⟨hs.le,h.2⟩
    ends := fun s h => h.2.eq_or_lt.imp id (fun u => ⟨bt.trans_le h.1,u⟩) }
  refine ⟨⟨p,e,fun _ h => ⟨(Schedule.cutBounds P Q).1.le.trans h.1,h.2⟩,
    B,(0,1),S.second,?_,?_,?_⟩,rfl,bt⟩
  · intro u hu h
    simp only [Clock.mix,sub_zero,sub_self,zero_mul,one_mul,zero_add] at h
    exact ⟨S.earlier.increasing.le_iff_le.mp (et.trans_le h.1),hu.2⟩
  · have f (N : Line P Q) y (h : N.atPoint y) (m : H.h y ∈ Icc B.l B.m) :
        Q.outer (N.r,B.ref) = H.flow.move y B.ref.val := by
      obtain ⟨v,rfl⟩ := N.right h (B.lo.trans m.1)
      rw [Q.height] at m
      exact (B.outer m).symm
    exact fun N y h m => ⟨_,f N y h m,f N⟩
  intro x hx h
  filter_upwards [B.plateau S.second p.right (secondEdge p) h hx,
    (heightContinuous H).continuousAt.eventually (lt_mem_nhds (bt.trans_le h.1))] with y hy g m
  exact hy ⟨g.le,m.2⟩


variable (M : MarkedBlocks P Q S)

theorem splitOld {x} (h : H.h x ∈ Icc a c) :
    x ∈ range P.inner ∪ range M.D.run ∨ x ∈ range M.L.run ∪ range Q.inner ∨
      ∃ N : Line P Q, N.atPoint x := by
  rcases le_total (H.h x) b with e|e
  · have m : x ∈ slab H.h a b := ⟨h.1,e⟩
    rw [← P.cover] at m
    rcases m with g|⟨⟨u,t⟩,rfl⟩
    · exact .inl (.inl g)
    by_cases f : finish P u ∈ range Q.foot
    · obtain ⟨p,hp⟩ := f
      rw [← M.linkL] at hp
      have eq : M.L.base p = u := congrArg Prod.fst
        (P.exterior.1.injective (a₁ := (M.L.base p,last P)) (a₂ := (u,last P)) hp)
      exact .inr (.inl (.inl ⟨(p,t),congrArg (fun z => P.outer (z,t)) eq⟩))
    let v : Base Q := ⟨finish P u,P.height (u,last P),fun g => f (image_subset_range _ _ g)⟩
    exact .inr (.inr ⟨⟨u,v,rfl⟩,.inl ⟨t,rfl⟩⟩)
  have m : x ∈ slab H.h b c := ⟨e,h.2⟩
  rw [← Q.cover] at m
  rcases m with g|⟨⟨v,t⟩,rfl⟩
  · exact .inr (.inl (.inr g))
  by_cases f : v.val ∈ range P.free
  · obtain ⟨p,hp⟩ := f
    rw [← M.linkD] at hp
    have eq : M.D.base p = v := Subtype.ext hp
    exact .inl (.inr ⟨(p,t),congrArg (fun z => Q.outer (z,t)) eq⟩)
  obtain ⟨u,_,hu⟩ := liftTop P v.property.1 f
  exact .inr (.inr ⟨⟨u,v,hu⟩,.inr ⟨t,rfl⟩⟩)

theorem firstTrack {x} (p : Prepared P Q S) (h : x ∈ range M.D.run) :
    ∃ z, S.weight x = S.weight (P.inner z) := by
  obtain ⟨⟨u,t⟩,rfl⟩ := h
  obtain ⟨z,_,hz⟩ := P.high u
  refine ⟨z,(p.right (M.D.base u) t (firstTime Q)).trans (congrArg S.weight ?_)⟩
  exact (Q.start _ rfl).trans ((congrFun M.linkD u).trans hz.symm)

theorem secondTrack {x} (p : Prepared P Q S) (h : x ∈ range M.L.run) :
    ∃ z, S.weight x = S.weight (Q.inner z) := by
  obtain ⟨⟨u,t⟩,rfl⟩ := h
  obtain ⟨z,_,hz⟩ := Q.low u
  exact ⟨z,(p.left (M.L.base u) t (last P)).trans
    (congrArg S.weight ((congrFun M.linkL u).trans hz.symm))⟩

def rimBase (P : Piece H a b k q) (w : Rim k q) : Base P :=
  ⟨P.foot (rim w),P.left.2.1 (mem_range_self _),by
    rintro ⟨p,h,e⟩
    have eq := P.left.1.injective e
    subst p
    exact (not_lt_of_ge w.2.property.ge) h⟩

def earlyLine (w : Rim i j) : Line P Q :=
  ⟨M.L.base (rim w),rimBase Q w,congrFun M.linkL _⟩
def lateLine (w : Rim k q) : Line P Q :=
  ⟨rimBase P w,M.D.base (rim w.swap),(onSeam P _ w rfl).trans (congrFun M.linkD _).symm⟩

theorem Line.midAt (N : Line P Q) : N.atPoint N.mid := .inl ⟨last P,N.join⟩

theorem earlyTouch (N : Line P Q) {x} (h : x ∈ range M.L.run ∪ range Q.inner)
    (g : N.atPoint x) : ∃ w, N = earlyLine M w := by
  have f : N.mid ∈ range Q.foot := by
    rcases h with ⟨⟨u,t⟩,rfl⟩|h
    · obtain ⟨v,ev⟩ := N.left g (M.L.slab (mem_range_self (u,t))).2
      have e : N.l = M.L.base u := congrArg Prod.fst
        (P.exterior.1.injective (a₂ := (M.L.base u,t)) ev)
      exact ⟨u,(congrFun M.linkL _).symm.trans ((congrArg (finish P) e.symm).trans N.join)⟩
    obtain ⟨v,rfl⟩ := N.right g (innerSlab Q h).1
    obtain ⟨z,hz⟩ := h
    obtain ⟨w,_,hw⟩ := (Q.meet _ _).mp hz
    exact ⟨_,hw.symm⟩
  obtain ⟨p,hp⟩ := f
  obtain ⟨z,_,hz⟩ := Q.low p
  obtain ⟨w,_,hw⟩ := (Q.meet z (N.r,firstTime Q)).mp
    (hz.trans (hp.trans (Q.start (N.r,firstTime Q) rfl).symm))
  exact ⟨w,N.identify _ N.midAt (.inr ⟨firstTime Q,(Q.start _ rfl).trans hw.symm⟩)⟩

theorem lateTouch (N : Line P Q) {x} (h : x ∈ range P.inner ∪ range M.D.run)
    (g : N.atPoint x) : ∃ w, N = lateLine M w := by
  have f : N.mid ∈ range P.free := by
    rcases h with h|⟨⟨u,t⟩,rfl⟩
    · obtain ⟨v,rfl⟩ := N.left g (innerSlab P h).2
      obtain ⟨z,hz⟩ := h
      obtain ⟨w,_,hw⟩ := (P.meet _ _).mp hz
      exact ⟨_,(onSeam P _ w hw).symm.trans N.join⟩
    obtain ⟨v,ev⟩ := N.right g (M.D.slab (mem_range_self (u,t))).1
    have e : N.r = M.D.base u := congrArg Prod.fst
      (Q.exterior.1.injective (a₂ := (M.D.base u,t)) ev)
    exact ⟨u,(congrFun M.linkD _).symm.trans (congrArg Subtype.val e.symm)⟩
  obtain ⟨p,hp⟩ := f
  obtain ⟨z,_,hz⟩ := P.high p
  obtain ⟨w,_,hw⟩ := (P.meet z (N.l,last P)).mp (hz.trans (hp.trans N.join.symm))
  have eq : (lateLine M w).l = N.l := Subtype.ext hw.symm
  exact ⟨w,N.identify _ N.midAt (.inl ⟨last P,(congrArg (finish P) eq).trans N.join⟩)⟩


theorem clockMem {x y t} (F : Clock a c x y) (h : F.map t ∈ Icc a c) : t ∈ Icc a c := by
  by_cases g : t ∈ Ioo a c
  · exact Ioo_subset_Icc_self g
  rw [(F.fixed t g).eq_of_nhds] at h
  exact h

theorem earlyInner {x} (h : x ∈ range M.advanced.inner) :
    x ∈ range M.L.run ∪ range Q.inner := by rw [M.earlyImage] at h; exact h.1
theorem lateInner {x} (h : x ∈ range M.postponed.inner) :
    x ∈ range P.inner ∪ range M.D.run := by rw [M.lateImage] at h; exact h.1

def earlyFill (A : System S K a (cut a b c) P) (hb : A.B.m < b) :
    Fill A M.advanced where
  cover := by
    intro x hx out
    have ne : x ∉ range M.L.run ∪ range Q.inner := by
      rw [M.earlyImage] at out
      rw [A.e] at hx
      exact fun h => out ⟨h,hx⟩
    rcases splitOld M (A.old hx) with (h|h)|h|h
    · exact .inl h
    · obtain ⟨z,hz⟩ := firstTrack M A.p h
      exact False.elim ((lt_of_le_of_lt (A.mem hx (hz.trans (A.inside z))).2 hb).not_ge
        (M.D.slab h).1)
    · exact False.elim (ne h)
    exact .inr h
  apart := disjoint_left.mpr fun _ h g => disjoint_left.mp M.apart (.inl h) (earlyInner M g)
  rimLine := earlyLine M
  touch N _ h g := earlyTouch M N (earlyInner M h) g
  border := by
    intro w t
    obtain ⟨v,z,e,h,f,g⟩ := M.earlyRim w t
    have hv := clockMem S.earlier (t := v) (by rw [e]; exact A.sub t.property)
    refine ⟨z,h,?_⟩
    rcases le_total v b with u|u
    · exact .inl ⟨⟨_,hv.1,u⟩,(g ⟨hv.1,u⟩).symm⟩
    obtain ⟨y,hy,ey⟩ := f ⟨u,hv.2⟩
    exact .inr ⟨⟨v,u,hv.2⟩,((Q.meet y ((earlyLine M w).r,⟨v,u,hv.2⟩)).mpr
      ⟨w,hy,rfl⟩).symm.trans ey.symm⟩
  escape := by
    obtain ⟨r,h⟩ := M.escape
    exact ⟨r,fun p hp g => h p hp (.inr (earlyInner M g))⟩

def lateFill (A : System S K (cut a b c) c Q) (hb : b < A.B.l) :
    Fill A M.postponed where
  cover := by
    intro x hx out
    have ne : x ∉ range P.inner ∪ range M.D.run := by
      rw [M.lateImage] at out
      rw [A.e] at hx
      exact fun h => out ⟨h,hx⟩
    rcases splitOld M (A.old hx) with h|(h|h)|h
    · exact False.elim (ne h)
    · obtain ⟨z,hz⟩ := secondTrack M A.p h
      exact False.elim ((hb.trans_le (A.mem hx (hz.trans (A.inside z))).1).not_ge
        (M.L.slab h).2)
    · exact .inl h
    exact .inr h
  apart := disjoint_left.mpr fun _ h g => disjoint_left.mp M.apart (lateInner M g) (.inr h)
  rimLine := lateLine M
  touch N _ h g := lateTouch M N (lateInner M h) g
  border := by
    intro w t
    obtain ⟨v,z,e,h,f,g⟩ := M.lateRim w t
    have hv := clockMem S.later (t := v) (by rw [e]; exact A.sub t.property)
    refine ⟨z,h,?_⟩
    rcases le_total v b with u|u
    · obtain ⟨y,hy,ey⟩ := f ⟨hv.1,u⟩
      exact .inl ⟨⟨v,hv.1,u⟩,((P.meet y ((lateLine M w).l,⟨v,hv.1,u⟩)).mpr
        ⟨w,hy,rfl⟩).symm.trans ey.symm⟩
    exact .inr ⟨⟨_,u,hv.2⟩,(g ⟨u,hv.2⟩).symm⟩
  escape := by
    obtain ⟨r,h⟩ := M.escape
    exact ⟨r,fun p hp g => h p hp (.inl (lateInner M g))⟩


theorem earlyGraph (A : System S K a (cut a b c) P) (ha : A.B.ref.val = a)
    (hb : A.B.m < b) (w : Wall k q) :
    (earlyFill M A hb).piece.graph (P.foot w) (M.postponed.foot w) := by
  obtain ⟨t,ht,_,_,f⟩ := M.bottom
  have tb : t < b := by linarith [ht.2,P.interval.2.1]
  have hx : H.h (P.foot w) = a := P.left.2.1 (mem_range_self _)
  have reg := regularSide P (x := a) le_rfl tb.le (fun h => ht.2.not_ge h.2)
  have tr := (H.flow.travel _ _ P.interval.1 (tb.le.trans P.interval.2.2) reg).1 (P.foot w)
    (show H.h _ ∈ Icc a t by rw [hx]; exact ⟨le_rfl,ht.1.le⟩) t ⟨ht.1.le,le_rfl⟩
  have hy : H.h (M.postponed.foot w) = t := by rw [f]; exact tr.1
  obtain ⟨z,_,ez⟩ := P.low w
  obtain ⟨u,_,eu⟩ := M.postponed.low w
  have mx : P.foot w ∈ range P.inner := ⟨z,ez⟩
  have my : M.postponed.foot w ∈ range P.inner :=
    (lateInner M ⟨u,eu⟩).resolve_right fun h => tb.not_ge ((M.D.slab h).1.trans_eq hy)
  have ex : K.h (P.foot w) = a := by
    rw [A.e,(S.unchanged (x := P.foot w) (by simp [hx])).eq_of_nhds,hx]
  have ey : K.h (M.postponed.foot w) = cut a b c := by
    rw [A.e]; exact M.postponed.left.2.1 (mem_range_self _)
  have ht' := (Schedule.cutBounds P Q).1.le
  apply (earlyFill M A hb).graph _ ex ey
    (fun h => disjoint_left.mp M.apart (.inl mx) (earlyInner M h))
    (fun h => disjoint_left.mp M.apart (.inl my) (earlyInner M h))
  refine ⟨show K.h _ ∈ Icc a (cut a b c) by rw [ex]; exact ⟨le_rfl,ht'⟩,
    show K.h _ ∈ Icc a (cut a b c) by rw [ey]; exact ⟨ht',le_rfl⟩,.inr ⟨mx,my,?_⟩⟩
  rw [ha,f,tr.2 a ⟨le_rfl,ht.1.le⟩]

theorem lateGraph (A : System S K (cut a b c) c Q) (hc : A.B.ref.val = c)
    (hb : b < A.B.l) (w : Wall j i) :
    (lateFill M A hb).piece.graph (M.advanced.free w) (Q.free w) := by
  obtain ⟨t,ht,_,_,f⟩ := M.top
  have bt : b < t := by linarith [ht.1,Q.interval.2.1]
  have hy : H.h (Q.free w) = c := Q.right.2.1 (mem_range_self _)
  have reg := regularSide Q bt.le (y := c) le_rfl (fun h => ht.1.not_ge h.1)
  have tr := (H.flow.travel _ _ (Q.interval.1.trans bt.le) Q.interval.2.2 reg).1 (Q.free w)
    (show H.h _ ∈ Icc t c by rw [hy]; exact ⟨ht.2.le,le_rfl⟩) t ⟨le_rfl,ht.2.le⟩
  have hx : H.h (M.advanced.free w) = t := by rw [f]; exact tr.1
  obtain ⟨z,_,ez⟩ := Q.high w
  obtain ⟨u,_,eu⟩ := M.advanced.high w
  have my : Q.free w ∈ range Q.inner := ⟨z,ez⟩
  have mx : M.advanced.free w ∈ range Q.inner :=
    (earlyInner M ⟨u,eu⟩).resolve_left fun h => bt.not_ge (hx.symm.trans_le (M.L.slab h).2)
  have ey : K.h (Q.free w) = c := by
    rw [A.e,(S.unchanged (x := Q.free w) (by simp [hy])).eq_of_nhds,hy]
  have ex : K.h (M.advanced.free w) = cut a b c := by
    rw [A.e]; exact M.advanced.right.2.1 (mem_range_self _)
  have ht' := (Schedule.cutBounds P Q).2.le
  apply (lateFill M A hb).graph _ ex ey
    (fun h => disjoint_left.mp M.apart (lateInner M h) (.inr mx))
    (fun h => disjoint_left.mp M.apart (lateInner M h) (.inr my))
  refine ⟨show K.h _ ∈ Icc (cut a b c) c by rw [ex]; exact ⟨le_rfl,ht'⟩,
    show K.h _ ∈ Icc (cut a b c) c by rw [ey]; exact ⟨ht',le_rfl⟩,.inr ⟨mx,my,?_⟩⟩
  rw [hc,f,tr.2 c ⟨ht.2.le,le_rfl⟩]

end IndexGeometry.TOP08.SideMorse.Exchange.Products

namespace IndexGeometry.TOP08.SideMorse.Exchange
open Products Set
universe u

theorem exchangeProducts :
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} {S : Schedule P Q},
    Disjoint (range P.free) (range Q.foot) → Prepared P Q S →
    ∀ (M : MarkedBlocks P Q S) {K : Height C}, K.h = S.read →
    ∃ (R : Piece K a (cut a b c) i j) (T : Piece K (cut a b c) c k q),
      (∀ p, P.graph (R.foot p) (Q.foot p)) ∧
      (∀ p, R.graph (P.foot p) (T.foot p)) ∧
      (∀ p, Q.graph (P.free p) (T.free p)) ∧
      (∀ p, T.graph (R.free p) (Q.free p)) ∧
      R.size = Q.size ∧ T.size = P.size ∧
      HEq R.inner M.advanced.inner ∧ HEq T.inner M.postponed.inner ∧
      R.foot = M.advanced.foot ∧ R.free = M.advanced.free ∧
      T.foot = M.postponed.foot ∧ T.free = M.postponed.free := by
  intro d k q i j C H a b c P Q S _ p M K e
  obtain ⟨A,ha,hb⟩ := earlySystem p e
  obtain ⟨B,hc,hd⟩ := lateSystem p e
  refine ⟨(earlyFill M A hb).piece,(lateFill M B hd).piece,?_,earlyGraph M A ha hb,
    ?_,lateGraph M B hc hd,rfl,rfl,HEq.rfl,HEq.rfl,rfl,rfl,rfl,rfl⟩
  · intro w
    change P.graph (M.advanced.foot w) _
    rw [M.foot]
    exact M.graphL w
  intro w
  change Q.graph _ (M.postponed.free w)
  rw [M.free]
  exact M.graphD w

end IndexGeometry.TOP08.SideMorse.Exchange

