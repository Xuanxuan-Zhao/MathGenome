import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FixedCollapse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FixedZero
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_A3

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec P202.Cellular
open scoped OnePoint Classical
namespace IndexGeometry.TOP08.NormalThom
open NormalSpec NormalMapSpec FixedCollapseSpec NormalThomSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : Oriented X} {n : ℕ}
variable {s t u : Stage n A} {R Q : FixedClosed n A}

/-- Based homotopy at one finite stage, allowing casts of both indices. -/
def Same (s t : Stage n A) : Prop :=
  ∃ hd : s.d = t.d, ∃ hj : s.j = t.j,
    (show MapAt A t.d t.j from hd ▸ hj ▸ s.map).HomotopicRel t.map {∞}

lemma Same.refl (s : Stage n A) : Same s s :=
  ⟨rfl,rfl,ContinuousMap.HomotopicRel.refl _⟩

lemma Same.symm (h : Same s t) : Same t s := by
  obtain ⟨d,j,a,b,c,f,hf⟩ := s
  obtain ⟨e,k,l,m,o,g,hg⟩ := t
  obtain ⟨hd,hj,h⟩ := h
  change d = e at hd
  change j = k at hj
  subst e k
  exact ⟨rfl,rfl,ContinuousMap.HomotopicRel.symm h⟩

lemma Same.trans (h : Same s t) (k : Same t u) : Same s u := by
  obtain ⟨d,j,_,_,_,_,_⟩ := s
  obtain ⟨e,k1,_,_,_,_,_⟩ := t
  obtain ⟨l,m,_,_,_,_,_⟩ := u
  obtain ⟨hd,hj,h⟩ := h
  obtain ⟨he,hk,k⟩ := k
  change d = e at hd
  change j = k1 at hj
  change e = l at he
  change k1 = m at hk
  subst l m e k1
  exact ⟨rfl,rfl,ContinuousMap.HomotopicRel.trans h k⟩

lemma Same.stable_eq (h : Same s t) : stable s = stable t :=
  Quotient.sound (Relation.EqvGen.rel _ _ (show Step s t from .inr h))

abbrev cls (R : FixedClosed n A) : FixedClasses n A := Quotient.mk _ R

def Matches (s : Stage n A) (R : FixedClosed n A) : Prop :=
  ∃ u, Represents R.val u ∧ Same s u

lemma Same.matches (h : Same s t) (m : Matches s R) : Matches t R := by
  obtain ⟨u,hu,he⟩ := m
  exact ⟨u,hu,h.symm.trans he⟩

open FixedZeroSpec in
lemma path_iff {D : FixedZeroSpec.Stage n A} {f g : Map D} :
    (∃ H, BasedPath D f g H) ↔ f.val.HomotopicRel g.val {∞} := by
  constructor
  · rintro ⟨H,h,k,l⟩
    refine ⟨{ toContinuousMap := H, map_zero_left := h, map_one_left := k, prop' := ?_ }⟩
    rintro t _ rfl
    exact (l t).trans f.property.symm
  · rintro ⟨H⟩
    exact ⟨H.toContinuousMap,H.map_zero_left,H.map_one_left,
      fun t => (H.eq_fst t (Set.mem_singleton _)).trans f.property⟩

def Total (n : ℕ) (A : Oriented X) := ∀ s : Stage n A, ∃ R, Matches s R
def UniqueClass (n : ℕ) (A : Oriented X) := ∀ {s : Stage n A} {R Q},
  Matches s R → Matches s Q → cls R = cls Q
def Padding (n : ℕ) (A : Oriented X) := ∀ {s t : Stage n A} {R p},
  Suspends s t p → Matches s R → ∃ Q, Matches t Q ∧ cls R = cls Q

lemma step_eq (hu : UniqueClass n A) (hp : Padding n A) (h : Step s t)
    (a : Matches s R) (b : Matches t Q) : cls R = cls Q := by
  rcases h with ⟨p,h⟩|h
  · obtain ⟨U,m,e⟩ := hp h a
    exact e.trans (hu m b)
  · exact hu (Same.matches h a) b

lemma stable_unique (ht : Total n A) (hu : UniqueClass n A) (hp : Padding n A)
    (h : stable s = stable t) (a : Matches s R) (b : Matches t Q) : cls R = cls Q := by
  have rel : Relation.EqvGen Step s t := Quotient.exact h
  clear h
  induction rel generalizing R Q with
  | rel _ _ h => exact step_eq hu hp h a b
  | refl => exact hu a b
  | symm _ _ _ ih => exact (ih b a).symm
  | trans _ v _ _ _ ih jh =>
    obtain ⟨U,m⟩ := ht v
    exact (ih a m).trans (jh m b)

def Descent (n : ℕ) (A : Oriented X) (F : FixedClasses n A → Stable n A) :=
  ∀ (R : FixedClosed n A) s, Represents R.val s → F (cls R) = stable s

lemma matched_value {F : FixedClasses n A → Stable n A} (hf : Descent n A F)
    (a : Matches s R) : F (cls R) = stable s := by
  obtain ⟨u,hu,h⟩ := a
  exact (hf R u hu).trans h.stable_eq.symm

theorem bijective {F : FixedClasses n A → Stable n A} (hf : Descent n A F)
    (hc : ∀ R : FixedClosed n A, ∃ s, Represents R.val s)
    (ht : Total n A) (hu : UniqueClass n A) (hp : Padding n A) :
    Function.Bijective F := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro R Q h
    obtain ⟨s,hs⟩ := hc R
    obtain ⟨t,ht'⟩ := hc Q
    exact stable_unique ht hu hp ((hf R s hs).symm.trans (h.trans (hf Q t ht')))
      ⟨s,hs,Same.refl _⟩ ⟨t,ht',Same.refl _⟩
  · intro y
    refine Quotient.inductionOn y ?_
    intro s
    obtain ⟨R,h⟩ := ht s
    exact ⟨cls R,matched_value hf h⟩

variable {D : FixedZeroSpec.Stage n A}
open FixedZeroSpec (dim B Y Map Regular BasedPath)

def Charts (n : ℕ) (A : Oriented X) : Prop :=
  ∀ D : FixedZeroSpec.Stage n A, ∃ e : Target A D.j ≃ₜ Y D,
    e ∞ = (Y D).point ∧ ∀ z, CollapseSpec.Geometry.radialClass (B D) D.g z = e z

lemma coordinates_of_size (charts : Charts n A) (s : Stage n A)
    (hd : s.d = dim D) (hj : s.j = D.j) : ∃ f, Coordinates s D f := by
  obtain ⟨e,he,hr⟩ := charts D
  obtain ⟨d,j,a,b,c,f,hf⟩ := s
  change d = dim D at hd
  change j = D.j at hj
  subst d j
  exact ⟨⟨(⟨e,e.continuous⟩ : C(Target A D.j,Y D)).comp f,by change e (f ∞) = _; rw [hf,he]⟩,rfl,rfl,
    fun x => hr (f x)⟩

lemma coordinates_exist (charts : Charts n A)
    (metrics : ∀ j, Nonempty (stabilized A j).Metric)
    (r : ℕ) (hr : ∀ x, A.bundle.rank x = r) (s : Stage n A) :
    ∃ D f, Coordinates s D f := by
  obtain ⟨k,hk,hj,hd⟩ : ∃ k, Even (k+s.j) ∧
      FixedZeroSpec.stageExtra X k s.j = s.j ∧ s.d = n + (k + s.j) ∧
      ∀ x, A.bundle.rank x = k := by
    cases isEmpty_or_nonempty X with
    | inl h =>
      obtain ⟨e,p⟩ := s.emptyStage h
      refine ⟨0,by simpa using p,by simp [FixedZeroSpec.stageExtra],
        by simpa using e,fun x => isEmptyElim x⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact ⟨r,hr x ▸ s.evenRank x,by simp [FixedZeroSpec.stageExtra,show Nonempty X from ⟨x⟩],
        by rw [← hr x]; exact s.size x,hr⟩
  let D : FixedZeroSpec.Stage n A := ⟨k,hd.2,s.j,hk,(metrics _).some⟩
  exact ⟨D,coordinates_of_size charts s hd.1 hj.symm⟩

lemma same_iff (charts : Charts n A) {f g : Map D}
    (a : Coordinates s D f) (b : Coordinates t D g) :
    Same s t ↔ f.val.HomotopicRel g.val {∞} := by
  obtain ⟨e,he,hr⟩ := charts D
  obtain ⟨d,j,_,_,_,F,_⟩ := s
  obtain ⟨l,m,_,_,_,G,_⟩ := t
  obtain ⟨hd,hj,a⟩ := a
  obtain ⟨hl,hm,b⟩ := b
  change d = dim D at hd
  change j = D.j at hj
  change l = dim D at hl
  change m = D.j at hm
  subst d j l m
  have af : (⟨e,e.continuous⟩ : C(Target A D.j,Y D)).comp F = f.val :=
    ContinuousMap.ext fun x => (hr (F x)).symm.trans (a x)
  have bg : (⟨e,e.continuous⟩ : C(Target A D.j,Y D)).comp G = g.val :=
    ContinuousMap.ext fun x => (hr (G x)).symm.trans (b x)
  rw [← af,← bg]
  constructor
  · rintro ⟨_,_,h⟩
    exact ContinuousMap.HomotopicRel.comp_continuousMap
      (show F.HomotopicRel G {∞} from h) (⟨e,e.continuous⟩ : C(Target A D.j,Y D))
  · intro h
    refine ⟨rfl,rfl,?_⟩
    have cancel (H : MapAt A (dim D) D.j) :
        (⟨e.symm,e.symm.continuous⟩ : C(Y D,Target A D.j)).comp ((⟨e,e.continuous⟩ : C(Target A D.j,Y D)).comp H) = H :=
      ContinuousMap.ext fun x => e.symm_apply_apply (H x)
    have k := h.comp_continuousMap (⟨e.symm,e.symm.continuous⟩ : C(Y D,Target A D.j))
    rw [cancel,cancel] at k
    exact k

/-- Disk coordinates of a tubular collapse represent exactly the prescribed marking
up to based homotopy, with a regular representative at that same stage. -/
def Comparison (n : ℕ) (A : Oriented X) : Prop :=
  ∀ {R : FixedClosed n A} {s D f}, Represents R.val s → Coordinates s D f →
    (∃ g : Map D, Nonempty (Regular g R)) ∧
    ∀ g : Map D, Regular g R → f.val.HomotopicRel g.val {∞}

lemma matches_of_regular (charts : Charts n A) (cmp : Comparison n A)
    (hc : ∀ R : FixedClosed n A, ∃ s, Represents R.val s)
    {f g : Map D} (a : Coordinates s D f)
    (h : f.val.HomotopicRel g.val {∞}) (G : Regular g R) : Matches s R := by
  obtain ⟨u,hu⟩ := hc R
  have ⟨c,hc',he,hd,hj,_⟩ := hu
  obtain ⟨k,hk⟩ := coordinates_of_size (D := D) charts u (hd.symm.trans G.spatial)
    (hj.symm.trans G.stage)
  have hku := (cmp (R := R) hu hk).2 g G
  exact ⟨u,hu,(same_iff charts a hk).mpr (h.trans hku.symm)⟩

lemma regular_of_matches (charts : Charts n A) (cmp : Comparison n A)
    {f : Map D} (a : Coordinates s D f) (m : Matches s R) :
    ∃ g : Map D, Nonempty (Regular g R) ∧ f.val.HomotopicRel g.val {∞} := by
  obtain ⟨u,hu,h⟩ := m
  have ⟨hd,hj,_⟩ := a
  have ⟨ed,ej,_⟩ := h
  obtain ⟨k,hk⟩ := coordinates_of_size (D := D) charts u (ed.symm.trans hd) (ej.symm.trans hj)
  obtain ⟨⟨g,⟨G⟩⟩,hg⟩ := cmp (R := R) hu hk
  exact ⟨g,⟨G⟩,((same_iff charts a hk).mp h).trans (hg g G)⟩

section Finite
variable [CWStructure X] [Finite (Σ k, Cell X k)]

lemma unique_of_comparison (charts : Charts n A) (cmp : Comparison n A)
    (coords : ∀ s : Stage n A, ∃ D f, Coordinates s D f)
    (rel : FixedZeroSpec.relativeType) : UniqueClass n A := by
  intro s R Q m l
  obtain ⟨D,f,a⟩ := coords s
  obtain ⟨g,⟨G⟩,hg⟩ := regular_of_matches charts cmp a m
  obtain ⟨k,⟨K⟩,hk⟩ := regular_of_matches charts cmp a l
  obtain ⟨H,hH⟩ := path_iff.mpr (hg.symm.trans hk)
  obtain ⟨w,_,_,_,hw,_⟩ := rel D g k R Q G K H hH
  exact Quotient.sound (show Nonempty (Gluing (fun R Q : FixedClosed n A =>
    {w : FixedBordism R.val Q.val // w.T.side = ∅}) R Q) from ⟨.single ⟨w,hw⟩⟩)

theorem assemble (charts : Charts n A) (cmp : Comparison n A) (pad : Padding n A)
    (coords : ∀ s : Stage n A, ∃ D f, Coordinates s D f)
    (hc : ∀ R : FixedClosed n A, ∃ s, Represents R.val s)
    (desc : ∃ F, Descent n A F)
    (rel : FixedZeroSpec.relativeType) (recov : FixedZeroSpec.recoveryType) :
    ∃ e : FixedClasses n A ≃ Stable n A,
      (∀ (R : FixedClosed n A) s, Represents R.val s →
        e (Quotient.mk _ R) = stable s) ∧
      (∀ s : Stage n A, ∃ D f, Coordinates s D f) ∧
      ∀ s D f, Coordinates (n := n) (A := A) s D f →
        ∀ g R H, BasedPath D f g H → Regular g R →
          e.symm (stable s) = Quotient.mk _ R := by
  have ht : Total n A := by
    intro s
    obtain ⟨D,f,a⟩ := coords s
    obtain ⟨g,R,H,h,⟨G⟩⟩ := recov D f
    exact ⟨R,matches_of_regular charts cmp hc a (path_iff.mp ⟨H,h⟩) G⟩
  obtain ⟨F,hF⟩ := desc
  let e := Equiv.ofBijective F (bijective hF hc ht (unique_of_comparison charts cmp coords rel) pad)
  refine ⟨e,hF,coords,?_⟩
  intro s D f a g R H h G
  exact e.symm_apply_eq.mpr (matched_value hF
    (matches_of_regular charts cmp hc a (path_iff.mp ⟨H,h⟩) G)).symm

end Finite

lemma append_nil {d : ℕ} (v : V d) (a : V 0) : Fin.append v a = v := by
  rw [Fin.append_right_nil v a rfl]
  rfl

lemma attach_nil (A : Oriented X) (j : ℕ) (v : (stabilized A j).Total) (a : V 0) :
    attach A j 0 v a = v := by
  unfold attach
  dsimp only
  rw [append_nil,Prod.mk.eta]
  let W := stabilized A j
  change W.point (W.proj v) (block A j _ ((block A j _).symm (W.vector v))) = v
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨_,⟨⟨_,rfl⟩,_⟩⟩ := v; rfl

lemma suspends_zero (s : Stage n A) : Suspends s s 0 := by
  refine ⟨⟨0,rfl⟩,rfl,rfl,?_⟩
  intro y a
  change s.map ↑(Fin.append y a) = OnePoint.map (fun v => attach A s.j 0 v a) (s.map ↑y)
  rw [append_nil]
  cases s.map ↑y using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (attach_nil _ _ z a).symm

lemma suspends_unique {p : ℕ} (h : Suspends s t p) (k : Suspends s u p) : t = u := by
  obtain ⟨d,j,a,b,c,f,hf⟩ := t
  obtain ⟨e,l,a',b',c',g,hg⟩ := u
  obtain ⟨_,hd,hj,h⟩ := h
  obtain ⟨_,he,hl,k⟩ := k
  change s.d + p = d at hd
  change s.j + p = j at hj
  change s.d + p = e at he
  change s.j + p = l at hl
  subst d j e l
  have fg : f = g := by
    ext x
    cases x using OnePoint.rec with
    | infty => exact hf.trans hg.symm
    | coe v =>
      obtain ⟨⟨y,z⟩,rfl⟩ := (Fin.appendHomeomorph (X := ℝ) s.d p).surjective v
      exact (h y z).trans (k y z).symm
  subst g
  rfl

def PadsByTrace (n : ℕ) (A : Oriented X) : Prop :=
  ∀ (R : FixedClosed n A) (p : ℕ), Even p →
    ∃ (Q : FixedClosed n A) (w : FixedBordism R.val Q.val),
      w.T.side = ∅ ∧ w.bottom.pad = p ∧ w.top.pad = 0

lemma same_collared (h : Collared s t) : Same s t := by
  obtain ⟨hd,hj,H,hinf,ε,hε,h₀,h₁⟩ := h
  refine ⟨hd,hj,⟨{ toContinuousMap := H, map_zero_left := h₀ 0 hε,
                    map_one_left := h₁ 1 (sub_lt_self 1 hε), prop' := ?_ }⟩⟩
  rintro u _ rfl
  exact (hinf u).trans ((hinf 0).symm.trans (h₀ 0 hε ∞))

def SuspendSame (n : ℕ) (A : Oriented X) : Prop :=
  ∀ {s t u : Stage n A} {p}, Suspends s t p → Same s u →
    ∀ v, Suspends u v p → Same t v

lemma padding_of_trace [T2Space X] [CompactSpace X] (tr : PadsByTrace n A)
    (sus : SuspendSame n A) (hc : constructionType) (hb : bordismType) : Padding n A := by
  intro s t R p h m
  obtain ⟨u,hu,k⟩ := m
  obtain ⟨Q,w,hw,ha,hb'⟩ := tr R p h.1
  obtain ⟨v,hv⟩ := (hc Q).1
  obtain ⟨a,b,ea,eb,l⟩ := hb R Q w hw u v hu hv
  rw [ha] at ea
  rw [hb'] at eb
  have e := suspends_unique eb (suspends_zero v)
  subst b
  refine ⟨Q,⟨v,hv,(sus h k a ea).trans (same_collared l)⟩,?_⟩
  exact Quotient.sound (show Nonempty (Gluing (fun R Q : FixedClosed n A =>
    {w : FixedBordism R.val Q.val // w.T.side = ∅}) R Q) from ⟨.single ⟨w,hw⟩⟩)

def extraEmb (R : FixedClosed n A) (p : ℕ) (x : R.val.M) :=
  Fin.append (R.val.b.emb x) (0 : V p)

def columns (R : FixedClosed n A) (x : R.val.M) (v : A.bundle.Fiber (R.val.f x))
    (a : V R.val.b.extra) :=
  ((R.val.b.iso x).symm (block A R.val.b.extra (R.val.f x) (v,a))).val

structure Padded (R Q : FixedClosed n A) (p : ℕ) where
  spatial : R.val.b.ambient + p = Q.val.b.ambient
  stage : R.val.b.extra + p = Q.val.b.extra
  points : R.val.M → Q.val.M
  onto : Function.Surjective points
  emb : ∀ x, resize spatial (extraEmb R p x) = Q.val.b.emb (points x)
  label : ∀ x, Q.val.f (points x) = R.val.f x
  mark : ∀ x (v : A.bundle.Fiber (R.val.f x)) (a : V R.val.b.extra) (c : V p),
    columns Q (points x) ((label x).symm ▸ v) (resize stage (Fin.append a c)) =
      resize spatial (Fin.append (columns R x v a) c)

lemma resize_twice {d e l : ℕ} (h : d = e) (k : e = l) (v : V d) :
    resize k (resize h v) = resize (h.trans k) v := by subst l e; rfl

lemma change_label {x y : X} (h : x = y) (v : A.bundle.Fiber y)
    {e l : ℕ} (k : e = l) (a : V e) (T : StableIso A A) (ht : l = T.right) :
    HEq (T.iso.inv.linear x (block A T.right x (h.symm ▸ v,resize ht (resize k a))))
      (T.iso.inv.linear y (block A T.right y (v,resize (k.trans ht) a))) := by
  subst y
  rw [resize_twice]

def unpad {p : ℕ} (P : Padded R Q p) (hp : Even p)
    {T : Trace n A} (C : Collar T Q.val 0) (hz : C.pad = 0) :
    Collar T R.val 0 := by
  obtain ⟨tr,k,hk,ht,hj,hd,r,hr,full,prod⟩ := C
  change k = 0 at hz
  subst k
  refine ⟨tr,p,hp,ht,P.stage.trans hj,P.spatial.trans hd,r,hr,?_,?_⟩
  · intro w hw
    obtain ⟨y,hy⟩ := full w hw
    obtain ⟨x,rfl⟩ := P.onto y
    rw [append_nil,← P.emb,resize_twice] at hy
    exact ⟨x,hy⟩
  · intro t h ht x
    obtain ⟨w,hw,hl,hs,hm⟩ := prod t h ht (P.points x)
    rw [append_nil,← P.emb,resize_twice] at hw
    refine ⟨w,hw,hl.trans (P.label x),?_,?_⟩
    · rw [R.property,Q.property] at *
      exact hs
    intro v a c
    obtain ⟨u,hu,he⟩ := hm ((P.label x).symm ▸ v) (resize P.stage (Fin.append a c)) 0
    rw [append_nil] at hu he
    change T.lift w u = (0,resize hd (columns Q _ _ _)) at he
    rw [P.mark,resize_twice] at he
    exact ⟨u,hu.trans (change_label (P.label x) v P.stage (Fin.append a c) tr hj),he⟩

def CanPad (n : ℕ) (A : Oriented X) : Prop :=
  ∀ (R : FixedClosed n A) (p : ℕ), Even p →
    ∃ Q, Nonempty (Padded R Q p)

lemma unpad_info {p : ℕ} (P : Padded R Q p) (hp : Even p)
    {T : Trace n A} (C : Collar T Q.val 0) (hz : C.pad = 0) :
    (unpad P hp C hz).transport = C.transport ∧ (unpad P hp C hz).pad = p := by
  cases C
  cases hz
  exact ⟨rfl,rfl⟩

/-- Apply the relative theorem to a constant path on the padded representative.
Only the bottom collar is reinterpreted in the original spatial coordinates. -/
lemma trace_of_padding [CWStructure X] [Finite (Σ k, Cell X k)]
    (pad : CanPad n A) (cmp : Comparison n A)
    (coords : ∀ s : Stage n A, ∃ D f, Coordinates s D f)
    (hc : ∀ R : FixedClosed n A, ∃ s, Represents R.val s) : PadsByTrace n A := by
  intro R p hp
  obtain ⟨Q,⟨P⟩⟩ := pad R p hp
  obtain ⟨s,hs⟩ := hc Q
  obtain ⟨D,f,hf⟩ := coords s
  obtain ⟨g,⟨G⟩⟩ := (cmp (R := Q) hs hf).1
  obtain ⟨H,hH⟩ := (path_iff (D := D) (f := g) (g := g)).mpr (ContinuousMap.HomotopicRel.refl _)
  obtain ⟨w,L,a,K,hs',_,_,_,_,_,_,_,real⟩ := FixedZero.relative D g g Q Q G G H hH
  have hd := real.2.choose
  have he := G.spatial
  have h₀ := w.bottom.spatial
  have h₁ := w.top.spatial
  have hbot : w.bottom.pad = 0 := by omega
  have htop : w.top.pad = 0 := by omega
  obtain ⟨ht,hp'⟩ := unpad_info P hp w.bottom hbot
  have hi : IdentityTransport (unpad P hp w.bottom hbot).transport := ht.symm ▸ w.initial
  exact ⟨Q,⟨⟨w.T,unpad P hp w.bottom hbot,w.top⟩,hi,w.terminal⟩,hs',hp',htop⟩

open NormalBundles (join join_inj padding)

def concat (d p : ℕ) : (V d × V p) ≃ₗ[ℝ] V (d+p) :=
  LinearEquiv.ofBijective join ⟨join_inj,(Fin.appendHomeomorph (X := ℝ) d p).surjective⟩

abbrev oldN (R : FixedClosed n A) (x : R.val.M) := normal R.val.M R.val.b.emb x
abbrev newN (R : FixedClosed n A) (p : ℕ) (x : R.val.M) :=
  normal R.val.M (extraEmb R p) x

lemma extra_normal (R : FixedClosed n A) (p : ℕ) (x : R.val.M)
    (v : V R.val.b.ambient) (a : V p) :
    Fin.append v a ∈ newN R p x ↔ v ∈ oldN R x := by
  have := R.val.compact
  exact (padding _ _ _ R.val.b.regular p).2 x v a

def normalJoin (R : FixedClosed n A) (p : ℕ) (x : R.val.M) :
    (oldN R x × V p) ≃ₗ[ℝ] newN R p x := by
  let f : (oldN R x × V p) →ₗ[ℝ] V (R.val.b.ambient + p) :=
    join.comp ((oldN R x).subtype.prodMap (LinearMap.id : V p →ₗ[ℝ] V p))
  let g := f.codRestrict (newN R p x) (fun z => (extra_normal R p x _ _).mpr z.1.property)
  refine LinearEquiv.ofBijective g ⟨?_,?_⟩
  · intro v w h
    have k : (v.1.val,v.2) = (w.1.val,w.2) := join_inj (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst k)) (Prod.mk.inj k).2
  · rintro ⟨v,hv⟩
    obtain ⟨⟨w,a⟩,rfl⟩ := (Fin.appendHomeomorph (X := ℝ) R.val.b.ambient p).surjective v
    exact ⟨(⟨w,(extra_normal R p x w a).mp hv⟩,a),rfl⟩

def paddedIso (R : FixedClosed n A) (p : ℕ) (x : R.val.M) :
    newN R p x ≃ₗ[ℝ] (stabilized A (R.val.b.extra + p)).Fiber (R.val.f x) :=
  (normalJoin R p x).symm.trans
    ((((R.val.b.iso x).trans (block A _ _).symm).prodCongr (LinearEquiv.refl ℝ (V p))).trans
      ((LinearEquiv.prodAssoc ℝ _ _ _).trans
        (((LinearEquiv.refl ℝ _).prodCongr (concat _ p)).trans (block A _ _))))

lemma padded_columns (R : FixedClosed n A) (p : ℕ) (x : R.val.M)
    (v : A.bundle.Fiber (R.val.f x)) (a : V R.val.b.extra) (c : V p) :
    ((paddedIso R p x).symm (block A _ _ (v,Fin.append a c))).val =
      Fin.append (columns R x v a) c := by
  change ((paddedIso R p x).symm (block A _ _ (v,concat _ p (a,c)))).val = _
  simp only [paddedIso,LinearEquiv.trans_symm,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_symm,LinearEquiv.prodCongr_apply]
  rfl

open Module
abbrev rk (A : Oriented X) (x : X) := finrank ℝ (A.bundle.part (A.bundle.rank x)).F

lemma block_order (A : Oriented X) (x : X) (j : ℕ) :
    (fun i => ((blockFrame A j x).reindex finSumFinEquiv) i) =
      Fin.append (fun i => block A j x (frame A x i,0))
        (fun i => block A j x (0,Pi.single i 1)) := by
  funext i
  cases i using Fin.addCases <;>
    simp [blockFrame,block,Basis.prod_apply,Pi.basisFun_apply] <;> rfl

abbrev oldFrame (R : FixedClosed n A) (x : R.val.M) :=
  ((blockFrame A R.val.b.extra (R.val.f x)).map (R.val.b.iso x).symm).reindex finSumFinEquiv

abbrev newFrame (R : FixedClosed n A) (p : ℕ) (x : R.val.M) :=
  (((blockFrame A (R.val.b.extra+p) (R.val.f x)).map
    (paddedIso R p x).symm).reindex finSumFinEquiv).reindex
      (finCongr (Nat.add_assoc (rk A (R.val.f x)) R.val.b.extra p).symm)

lemma single_left {j p : ℕ} (i : Fin j) :
    (Pi.single (Fin.castAdd p i) 1 : V (j+p)) = Fin.append (Pi.single i 1) (0 : V p) := by
  funext k
  cases k using Fin.addCases <;> simp [Pi.single_apply]
  intro he
  have hv := congrArg Fin.val he
  simp at hv
  omega

lemma single_right {j p : ℕ} (i : Fin p) :
    (Pi.single (Fin.natAdd j i) 1 : V (j+p)) = Fin.append (0 : V j) (Pi.single i 1) := by
  funext k
  cases k using Fin.addCases <;> simp [Pi.single_apply]
  intro he
  have hv := congrArg Fin.val he
  simp at hv
  omega

lemma frame_eq (R : FixedClosed n A) (p : ℕ) (x : R.val.M) :
    (fun i => (newFrame R p x i).val) =
      Fin.append (fun i => Fin.append (oldFrame R x i).val (0 : V p))
        (fun i => Fin.append (0 : V R.val.b.ambient) (fun l => (1 : Square p) l i)) := by
  let j := R.val.b.extra
  let k := rk A (R.val.f x)
  have ho (i : Fin (k+j)) : (oldFrame R x i).val =
      ((R.val.b.iso x).symm ((blockFrame A j (R.val.f x)).reindex finSumFinEquiv i)).val := rfl
  have hn (i : Fin (k+j+p)) : (newFrame R p x i).val =
      ((paddedIso R p x).symm ((blockFrame A (j+p) (R.val.f x)).reindex finSumFinEquiv
        (Fin.cast (Nat.add_assoc k j p) i))).val := by
    simp only [newFrame,Basis.reindex_apply,Basis.map_apply,finCongr_symm,finCongr_apply]
    rfl
  have hz : (0 : V (j+p)) = Fin.append (0 : V j) (0 : V p) := by
    funext i; cases i using Fin.addCases <;> simp
  funext i
  rw [hn,congrFun (block_order A _ _)]
  cases i using Fin.addCases with
  | left l =>
    rw [Fin.append_left,ho,congrFun (block_order A _ _)]
    cases l using Fin.addCases with
    | left i =>
      simp only [Fin.castAdd_castAdd,Fin.cast_cast,Fin.cast_refl,id_eq]
      dsimp only [j]
      rw [Fin.append_left,Fin.append_left,hz,padded_columns]
      rfl
    | right i =>
      simp only [Fin.castAdd_natAdd,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]
      rw [single_left,padded_columns]
      rfl
  | right l =>
    simp only [← Fin.natAdd_natAdd,Fin.append_right]
    rw [single_right,padded_columns]
    simp only [columns,Prod.mk_zero_zero,map_zero,ZeroMemClass.coe_zero]
    congr 1
    funext i
    simp [Matrix.one_apply,Pi.single_apply]

lemma ordered_reindex {M : GEO12.Manifold} {d k l : ℕ} (h : k = l)
    (hd : d = M.dim + k) (hl : d = M.dim + l) {x : M}
    (L : GEO12.Tangent M x →ₗ[ℝ] V d) (b : GEO12.Frame M x)
    (c : Basis (Fin k) ℝ (perp (LinearMap.range L))) :
    ordered hl L b (c.reindex (finCongr h)) = ordered hd L b c := by
  subst l
  simp

lemma padded_sign (R : FixedClosed n A) (p : ℕ) (x : R.val.M)
    (b : GEO12.Frame R.val.M x)
    (h : R.val.b.ambient+p = R.val.M.dim + (rk A (R.val.f x)+(R.val.b.extra+p))) :
    R.val.o.sign x b * chartSign A (R.val.f x) =
      polarity (ordered h (derivative R.val.M (extraEmb R p) x) b
        (((blockFrame A (R.val.b.extra+p) (R.val.f x)).map
          (paddedIso R p x).symm).reindex finSumFinEquiv)).det := by
  have := R.val.compact
  have hd : R.val.b.ambient+p = R.val.M.dim + (rk A (R.val.f x)+R.val.b.extra+p) := by
    rw [Nat.add_assoc (rk A _),h]
  rw [← ordered_reindex (Nat.add_assoc ..).symm h hd]
  have hn : R.val.o.sign x b ≠ 0 := by
    intro hz
    simpa [hz] using R.val.o.unit x b
  have eq := (NormalBundles.endpoint R.val.b.regular (R.val.b.size x) p x R.val.o b
    (oldFrame R x) (newFrame R p x) (frame_eq R p x) _ (_ / R.val.o.sign x b)
    (R.val.b.tangentFirst x b) (mul_div_cancel₀ _ hn))
  rw [← eq,mul_div_cancel₀ _ hn]

  rfl

open Transport

def BlockTopology (A : Oriented X) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (j : ℕ)
    (x : Z → X), Continuous x → ∀ (u : ∀ z, A.bundle.Fiber (x z)) (v : Z → V j),
    Continuous (fun z => (stabilized A j).point (x z) (block A j (x z) (u z,v z))) ↔
      Continuous (fun z => A.bundle.point (x z) (u z)) ∧ Continuous v

lemma columns_cont (R : FixedClosed n A)
    {Z : Type} [TopologicalSpace Z] (x : Z → R.val.M) (hx : Continuous x)
    (v : ∀ z, (stabilized A R.val.b.extra).Fiber (R.val.f (x z))) :
    Continuous (fun z => (stabilized A R.val.b.extra).point (R.val.f (x z)) (v z)) ↔
      Continuous (fun z => ((R.val.b.iso (x z)).symm (v z)).val) := by
  constructor
  · intro h
    exact R.val.b.inverse.comp ((pull_cont _ R.val.f x hx v).mpr h)
  · intro h
    let y := fun z => (R.val.b.iso (x z)).symm (v z)
    exact (R.val.b.forward.comp ((hx.prodMk h).subtype_mk
      (fun z => (y z).property))).congr fun z =>
        congrArg ((stabilized A R.val.b.extra).point _) ((R.val.b.iso _).apply_symm_apply _)

lemma coord_surj (A : Oriented X) (j p : ℕ) (x : X)
    (v : (stabilized A (j+p)).Fiber x) :
    ∃ w : A.bundle.Fiber x, ∃ a : V j, ∃ c : V p, block A (j+p) x (w,Fin.append a c) = v := by
  obtain ⟨⟨w,y⟩,rfl⟩ := (block A _ x).surjective v
  obtain ⟨⟨a,c⟩,rfl⟩ := (concat j p).surjective y
  exact ⟨w,a,c,rfl⟩

lemma padded_cont (h : BlockTopology A) (R : FixedClosed n A) (p : ℕ)
    {Z : Type} [TopologicalSpace Z] (x : Z → R.val.M) (hx : Continuous x)
    (v : ∀ z, (stabilized A (R.val.b.extra+p)).Fiber (R.val.f (x z))) :
    Continuous (fun z => (stabilized A (R.val.b.extra+p)).point (R.val.f (x z)) (v z)) ↔
      Continuous (fun z => ((paddedIso R p (x z)).symm (v z)).val) := by
  let j := R.val.b.extra
  choose w a c e using fun z => coord_surj A R.val.b.extra p _ (v z)
  have hf : Continuous (fun z => R.val.f (x z)) := R.val.f.continuous.comp hx
  simp_rw [← e,padded_columns]
  rw [h _ _ hf]
  have eq := (h R.val.b.extra _ hf w a).symm.trans (columns_cont R x hx (fun z => block A R.val.b.extra _ (w z,a z)))
  have app {d : ℕ} (u : Z → V d) : Continuous (fun z => Fin.append (u z) (c z)) ↔
      Continuous u ∧ Continuous c := by
    change Continuous ((Fin.appendHomeomorph (X := ℝ) d p) ∘ (fun z => (u z,c z))) ↔ _
    rw [← (Fin.appendHomeomorph (X := ℝ) d p).isInducing.continuous_iff]
    exact continuous_prodMk
  rw [app,app,← and_assoc,eq]
  rfl

def padId (h : BlockTopology A) (R : FixedClosed n A) (p : ℕ) :
    Identification R.val.M R.val.o A R.val.f where
  ambient := R.val.b.ambient + p
  emb := extraEmb R p
  extra := R.val.b.extra + p
  regular := by
    have := R.val.compact
    exact (padding _ _ _ R.val.b.regular p).1
  size x := by rw [R.val.b.size x,Nat.add_assoc,Nat.add_assoc]
  iso := paddedIso R p
  forward := by
    apply (padded_cont h R p _ continuous_subtype_val.fst _).mpr
    simp only [LinearEquiv.symm_apply_apply]
    exact continuous_subtype_val.snd
  inverse := by
    let P := stabilized A (R.val.b.extra+p)
    let W := P.pullback R.val.f
    exact (padded_cont h R p W.proj (proj_cont W) W.vector).mp
      ((pull_cont P R.val.f W.proj (proj_cont W) W.vector).mp (taut W))
  tangentFirst x b := padded_sign R p x b (by
    change R.val.b.ambient + p = _ + ((A.bundle.part _).rank + _)
    rw [R.val.b.size x,Nat.add_assoc,Nat.add_assoc])

lemma pad_fundamental (R : FixedClosed n A) (p : ℕ) :
    Fundamental R.val.M R.val.o (extraEmb R p) R.val.dim R.val.z := by
  have := R.val.compact
  intro x hx
  obtain ⟨b,P,r,s,c,k,hr,hk,hP,hs,ht,hc,h⟩ := R.val.fundamental x hx
  let L := (LinearMap.fst ℝ (V R.val.b.ambient) (V p)).comp
    (concat R.val.b.ambient p).symm.toLinearMap
  have eq (v : V R.val.b.ambient) : L (Fin.append v (0 : V p)) = v :=
    congrArg Prod.fst ((concat R.val.b.ambient p).symm_apply_apply (v,0))
  refine ⟨b,P.comp L,r,s,c,k,hr,hk,?_,hs,?_,hc,h⟩
  · intro i
    unfold extraEmb
    rw [NormalBundles.orientedPadding.2 _ _ _ R.val.b.regular,LinearMap.comp_apply,eq,hP]
  · intro t i
    unfold extraEmb
    rw [LinearMap.comp_apply,map_sub L,eq,eq,ht]

def padRep (h : BlockTopology A) (R : FixedClosed n A) (p : ℕ) (hp : Even p) :
    FixedClosed n A :=
  ⟨{ R.val with
      b := padId h R p
      size := fun x => by
        change R.val.b.ambient+p = n + (A.bundle.rank x + (R.val.b.extra+p))
        rw [R.val.size x,Nat.add_assoc,Nat.add_assoc]
      evenRank := fun x => by
        change Even (A.bundle.rank x + (R.val.b.extra+p))
        rw [← Nat.add_assoc]
        exact (R.val.evenRank x).add hp
      emptyStage := fun he => by
        obtain ⟨e,q⟩ := R.val.emptyStage he
        exact ⟨congrArg (· + p) e |>.trans (Nat.add_assoc ..),q.add hp⟩
      fundamental := pad_fundamental R p },R.property⟩

theorem canPad (h : BlockTopology A) : CanPad n A := by
  intro R p hp
  exact ⟨padRep h R p hp,⟨⟨rfl,rfl,id,Function.surjective_id,fun _ => rfl,
    fun _ => rfl,padded_columns R p⟩⟩⟩

section Disk
open FixedZeroSpec (S Tube Hit compress)
open FixedZero (DiskParam Mark N profile)
open FixedZeroClosed (scale)

/-- A common range of radii lets us compare the two constructions without
choosing a canonical tube size. -/
def SmallCollapses (f : Map D) (R : FixedClosed n A) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ δ →
    ∃ g : Map D, FixedZeroSpec.Collapse g R a ∧ f.val.HomotopicRel g.val {∞}

lemma collapse_unique {a : ℝ} {f g : Map D}
    (h : FixedZeroSpec.Collapse f R a) (k : FixedZeroSpec.Collapse g R a) : f = g := by
  obtain ⟨_,hd,_,hf⟩ := h
  obtain ⟨_,_,_,hg⟩ := k
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  cases x using OnePoint.rec with
  | infty => exact f.property.trans g.property.symm
  | coe x =>
    have iff (y) (hy : y ≠ (Y D).point) :=
      (hf x y hy).trans (hg x y hy).symm
    by_cases e : f.val x = (Y D).point
    · by_cases l : g.val x = (Y D).point
      · exact e.trans l.symm
      exact (iff _ l).mpr rfl
    exact ((iff _ e).mp rfl).symm

lemma SmallCollapses.same {f g : Map D} (h : SmallCollapses f R) (k : SmallCollapses g R) :
    f.val.HomotopicRel g.val {∞} := by
  obtain ⟨d,hd,H⟩ := h
  obtain ⟨e,he,K⟩ := k
  obtain ⟨u,hu,l⟩ := H _ (lt_min hd he) (min_le_left _ _)
  obtain ⟨v,hv,m⟩ := K _ (lt_min hd he) (min_le_right _ _)
  obtain rfl := collapse_unique hu hv
  exact l.trans m.symm

lemma regular_small {f : Map D} (F : Regular f R) : SmallCollapses f R := by
  obtain ⟨c,hc⟩ := FixedZero.tube_exists R
  obtain ⟨b,hb,hbc,J,hJ,he,hn⟩ := FixedZero.derivative_family F hc
  have ht := FixedZero.smaller_tube hc hb hbc
  obtain ⟨U,d,hd,hdb,ho,hs,hu,hr⟩ := FixedZero.position_neighborhood F ht
  refine ⟨d,hd,?_⟩
  intro a ha had
  let r : C(DiskParam R b,ℝ) := ⟨fun z => ‖z.val.2‖,continuous_subtype_val.snd.norm⟩
  obtain ⟨k,L,hL,hk⟩ := FixedZero.glue_family f _ (FixedZero.position_open F ht)
    (by rintro ⟨z,hz⟩; exact OnePoint.coe_ne_infty _ hz)
    J r a ha U ho hs hu (fun z hz => hr z (hz.trans_le had)) he
    (fun t z hz => hn t z (fun h => hz (norm_eq_zero.mpr h))) (FixedZero.position_hit F)
  exact ⟨k,FixedZero.collapse_of_profile F ht a ha (had.trans hdb) J hJ k hk,
    path_iff.mp ⟨L,hL⟩⟩

def spot (hd : R.val.b.ambient = dim D) {b : ℝ} (z : DiskParam R b) : S D :=
  ↑(resize hd (R.val.b.emb z.val.1 + z.val.2))

def marked (m : Mark R D) (x : R.val.M) (v : N R x) : (B D).Total :=
  (B D).point (R.val.f x) (m.e x v)

lemma marked_smul (m : Mark R D) (x : R.val.M) (v : N R x) (c : ℝ) :
    scale (B D) (marked m x v) c = marked m x (c • v) := by
  unfold marked
  rw [map_smul]
  rfl

lemma profile_collapse {a b : ℝ} (ht : Tube R b) (ha : 0 < a) (hab : a ≤ b)
    (hd : R.val.b.ambient = dim D) (hj : R.val.b.extra = D.j) (m : Mark R D) (k : Map D)
    (h : ∀ x y, y ≠ (Y D).point → (k.val x = y ↔
      ∃ z : DiskParam R b, spot hd z = x ∧ ‖z.val.2‖ < a ∧
        ∃ q : Thom.Disk (B D) D.g, q.val = marked m z.val.1
          ((profile a ‖z.val.2‖)⁻¹ • (⟨z.val.2,z.property.1⟩ : N R z.val.1)) ∧
          Thom.mk (B D) D.g q = y)) : FixedZeroSpec.Collapse k R a := by
  refine ⟨FixedZero.smaller_tube ht ha hab,hd,hj,?_⟩
  intro u y hy
  rw [h _ _ hy]
  have test (x : R.val.M) (v : N R x) (q : Thom.Disk (B D) D.g) :
      HEq q.val ((stabilized A R.val.b.extra).point (R.val.f x) (R.val.b.iso x v)) ↔
        q.val = marked m x v :=
    ⟨fun e => eq_of_heq (e.trans (m.point x v).symm),
      fun e => (heq_of_eq e).trans (m.point x v)⟩
  simp_rw [test]
  constructor
  · rintro ⟨⟨⟨x,w⟩,hw,_⟩,he,hl,q,hq,hy'⟩
    refine ⟨x,_,q,?_,hq,hy'⟩
    change resize hd (R.val.b.emb x + compress a ((profile a ‖w‖)⁻¹ • w)) = u
    rw [FixedZero.compress_expand ha w hl]
    exact OnePoint.coe_injective he
  · rintro ⟨x,v,q,he,hq,hy'⟩
    have hm := (Submodule.smul_mem _ _ v.property : compress a v.val ∈ oldN R x)
    have hl := FixedZero.compress_bound ha v.val
    refine ⟨⟨(x,compress a v.val),hm,hl.trans_le hab⟩,congrArg OnePoint.some he,hl,q,?_,hy'⟩
    exact hq.trans (congrArg (marked m x) (Subtype.ext (FixedZero.expand_compress ha v.val).symm))

lemma spot_open {b : ℝ} (hd : R.val.b.ambient = dim D) (ht : Tube R b) :
    Topology.IsOpenEmbedding (spot (D := D) hd (R := R) (b := b)) := by
  have h {d e : ℕ} (k : d = e) : Topology.IsOpenEmbedding (resize k) := by
    subst e
    exact Topology.IsOpenEmbedding.id
  exact OnePoint.isOpenEmbedding_coe.comp ((h hd).comp ht.2)

/-- A positive radial factor can be interpolated to one without changing the
zero locus. The profile then gives the disk collapse at each small radius. -/
lemma small_of_radial {b : ℝ} (ht : Tube R b) (hd : R.val.b.ambient = dim D)
    (hj : R.val.b.extra = D.j) (m : Mark R D) (f : Map D)
    (locus : ∀ u : V (dim D), Hit D (f.val u) ↔ ∃ x, resize hd (R.val.b.emb x) = u)
    (l : C(DiskParam R b,ℝ)) (hl : ∀ z, 0 < l z)
    (onDisk : ∀ z : DiskParam R b, ∃ q : Thom.Disk (B D) D.g,
      q.val = marked m z.val.1 (l z • (⟨z.val.2,z.property.1⟩ : N R z.val.1)) ∧
        Thom.mk (B D) D.g q = f.val (spot hd z)) :
    SmallCollapses f R := by
  let i := spot (R := R) (D := D) (b := b) hd
  have hi := spot_open (D := D) hd ht
  have hit0 (z : DiskParam R b) (hz : ‖z.val.2‖ = 0) : Hit D (f.val (i z)) := by
    apply (locus _).mpr
    exact ⟨z.val.1,by rw [norm_eq_zero.mp hz,add_zero]⟩
  have sub : f.val ⁻¹' {y | Hit D y} ⊆ Set.range i := by
    intro y hy
    change Hit D (f.val y) at hy
    cases y using OnePoint.rec with
    | infty => rw [f.property] at hy; exact (FixedZero.no_hit_point D hy).elim
    | coe u =>
      obtain ⟨x,rfl⟩ := (locus u).mp hy
      refine ⟨⟨(x,0),Submodule.zero_mem _,by simpa using ht.1⟩,?_⟩
      simp [i,spot]
  obtain ⟨U,ho,hu,hs⟩ := normal_exists_closure_subset
    ((FixedZero.hit_closed D).preimage f.val.continuous) hi.isOpen_range sub
  have := R.val.compact
  let e := fun z : R.val.M × V R.val.b.ambient =>
    (↑(resize hd (R.val.b.emb z.1 + z.2)) : S D)
  have ce : Continuous e := OnePoint.continuous_coe.comp ((FixedZero.resize_continuous hd).comp
    ((R.val.b.regular.2.1.continuous.comp continuous_fst).add continuous_snd))
  have core : (Set.univ : Set R.val.M) ×ˢ ({0} : Set (V R.val.b.ambient)) ⊆ e ⁻¹' U := by
    rintro ⟨x,v⟩ ⟨_,hv⟩
    change v = 0 at hv
    subst v
    exact hu (hit0 ⟨(x,0),Submodule.zero_mem _,by simpa using ht.1⟩ norm_zero)
  obtain ⟨_,_,_,op,h₁,h₂,he⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ho.preimage ce) core
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (h₂ (Set.mem_singleton 0)))
  let Z := Time × DiskParam R b
  let w := fun z : Z => (1-z.1.val) + z.1.val * l z.2
  have cw : Continuous w := (continuous_const.sub continuous_fst.subtype_val).add
    (continuous_fst.subtype_val.mul (l.continuous.comp continuous_snd))
  have hw (z : Z) : 0 < w z := by
    unfold w
    rcases z.1.property.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr z.1.property.2) (mul_pos h (hl _))
  let v := fun z : DiskParam R b => (⟨z.val.2,z.property.1⟩ : N R z.val.1)
  let J : C(Z,(B D).Total) :=
    ⟨fun z => marked m z.2.val.1 (w z • v z.2),
      m.continuous.comp ((continuous_snd.subtype_val.fst.prodMk
        (cw.smul continuous_snd.subtype_val.snd)).subtype_mk
        (fun z => Submodule.smul_mem _ _ z.2.property.1))⟩
  have hJ (z : DiskParam R b) : J (0,z) = marked m z.val.1 (v z) := by
    change marked m _ (w (0,z) • _) = _
    simp [w]
  have endJ (z : DiskParam R b) : J (1,z) = marked m z.val.1 (l z • v z) := by
    change marked m _ (w (1,z) • _) = _
    simp [w]
  let r : C(DiskParam R b,ℝ) := ⟨fun z => ‖z.val.2‖,continuous_subtype_val.snd.norm⟩
  refine ⟨min δ b,lt_min hδ ht.1,?_⟩
  intro a ha hab
  have near (z : DiskParam R b) (hz : r z < a) : i z ∈ U :=
    he (a := z.val) ⟨h₁ (Set.mem_univ _),ball (by simpa [Metric.mem_ball] using
      (show ‖z.val.2‖ < δ from hz.trans_le (hab.trans (min_le_left _ _))))⟩
  have pos (t : Time) (z : DiskParam R b) (hz : r z ≠ 0) :
      0 < Thom.normSq (B D) D.g (J (t,z)) := by
    have hv : v z ≠ 0 := fun h => hz (norm_eq_zero.mpr (congrArg Subtype.val h))
    exact (D.g _).pos ⟨R.val.f z.val.1,rfl⟩ _
      (fun eq => smul_ne_zero (hw (t,z)).ne' hv ((m.e _).map_eq_zero_iff.mp eq))
  obtain ⟨k,H,hH,hk⟩ := FixedZero.glue_family f i hi
    (by rintro ⟨z,hz⟩; exact OnePoint.coe_ne_infty _ hz)
    J r a ha U ho hs (fun _ hx => hu hx) near
    (fun z => by rw [endJ]; exact onDisk z) pos hit0
  refine ⟨k,profile_collapse ht ha (hab.trans (min_le_right _ _)) hd hj m k ?_,
    path_iff.mp ⟨H,hH⟩⟩
  intro x y hy
  have e' := hk x y hy
  have eval (z : DiskParam R b) : scale (B D) (J (0,z)) (profile a (r z))⁻¹ = marked m z.val.1 ((profile a (r z))⁻¹ • v z) := by rw [hJ,marked_smul]
  refine e'.trans (exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun q => and_congr_left fun _ => ?_)
  exact iff_of_eq (congrArg (q.val = ·) (eval z))

/-! ### Passing from full normal coordinates to disk coordinates -/
open CollapseSpec.Geometry (radialClass)

lemma cast_eval {d e j k : ℕ} (hd : d = e) (hj : j = k)
    (F : MapAt A d j) (v : V d) :
    HEq ((show MapAt A e k from hd ▸ hj ▸ F) ↑(resize hd v)) (F ↑v) := by
  subst e k
  rfl

lemma read_raw {c : ℝ} {f : Map D}
    (hd : R.val.b.ambient = s.d) (hj : R.val.b.extra = s.j)
    (hm : (show FixedCollapseSpec.Sphere s.d → Target A s.j from hd ▸ hj ▸ raw R.val c) = s.map)
    (a : Coordinates s D f) (h : R.val.b.ambient = dim D)
    (y : V R.val.b.ambient) (z : Target A D.j) (hz : HEq (raw R.val c ↑y) z) :
    f.val ↑(resize h y) = radialClass (B D) D.g z := by
  obtain ⟨ed,ej,e⟩ := a
  rw [← e]
  congr 1
  have k : HEq (s.map ↑(resize hd y)) (raw R.val c ↑y) := by
    rw [← hm]
    exact (show ∀ d j (l : R.val.b.ambient = d) (r : R.val.b.extra = j),
      HEq ((show FixedCollapseSpec.Sphere d → Target A j from l ▸ r ▸ raw R.val c) ↑(resize l y))
        (raw R.val c ↑y) from by rintro _ _ rfl rfl; rfl) _ _ hd hj
  rw [← resize_twice hd ed]
  exact eq_of_heq ((cast_eval ed ej s.map _).trans (k.trans hz))

def shrink (c : ℝ) {d : ℕ} (v : V d) := (1+c*‖v‖)⁻¹ • v
def weight (m : Mark R D) (x : R.val.M) (v : N R x) :=
  (1 + Real.sqrt (Thom.normSq (B D) D.g (marked m x v)))⁻¹

lemma weight_pos (m : Mark R D) (x : R.val.M) (v : N R x) : 0 < weight m x v := by
  unfold weight
  positivity

lemma ray (m : Mark R D) (x : R.val.M) (v : N R x) :
    ∃ q : Thom.Disk (B D) D.g, q.val = marked m x (weight m x v • v) ∧
      Thom.mk (B D) D.g q = radialClass (B D) D.g ↑(marked m x v) := by
  have h := (Collapse.radial_small (B D) D.g (marked m x v)).le
  refine ⟨⟨_,h⟩,?_,?_⟩
  · rw [← marked_smul]; rfl
  · simp only [radialClass,OnePoint.elim_some,dite_eq_left h]

lemma inside_marked {c : ℝ} (he : Topology.IsOpenEmbedding (tube R.val c))
    (x : R.val.M) (v : N R x) :
    raw R.val c ↑(R.val.b.emb x + shrink c v.val) =
      ↑((stabilized A R.val.b.extra).point (R.val.f x) (R.val.b.iso x v)) := by
  let P := stabilized A R.val.b.extra
  let z := (P.pullback R.val.f).point x (R.val.b.iso x v)
  have h : tube R.val c z = R.val.b.emb x + shrink c v.val := by
    change R.val.b.emb x + shrink c ((R.val.b.iso x).symm (R.val.b.iso x v)).val = _
    rw [LinearEquiv.symm_apply_apply]
  rw [← h]
  change OnePoint.map _ (CollapseSpec.inverse _ _) = _
  rw [Collapse.inside he.injective]
  rfl

lemma some_heq {j l : ℕ} (h : j = l)
    {u : (stabilized A j).Total} {v : (stabilized A l).Total} (e : HEq u v) :
    HEq (↑u : Target A j) (↑v : Target A l) := by
  subst l
  rw [eq_of_heq e]

lemma unshrink {c : ℝ} {d : ℕ} (v : V d) (h : 0 < 1-c*‖v‖) :
    shrink c ((1-c*‖v‖)⁻¹ • v) = v := by
  unfold shrink
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),smul_smul]
  have e : 1 + c * ((1-c*‖v‖)⁻¹ * ‖v‖) = (1-c*‖v‖)⁻¹ := by
    field_simp; ring
  rw [e,inv_inv,mul_inv_cancel₀ h.ne',one_smul]

lemma ray_hit (m : Mark R D) (x : R.val.M) (v : N R x) :
    Hit D (radialClass (B D) D.g ↑(marked m x v)) ↔ v = 0 := by
  obtain ⟨q,hq,e⟩ := ray m x v
  rw [← e,FixedZero.hit_mk_iff D _ _ q hq,(m.e x).map_eq_zero_iff,
    smul_eq_zero,or_iff_right (weight_pos m x v).ne']

lemma raw_cases (R : FixedClosed n A) (c : ℝ) (y : V R.val.b.ambient) :
    raw R.val c ↑y = ∞ ∨ ∃ (x : R.val.M) (v : N R x),
      y = R.val.b.emb x + shrink c v.val := by
  by_cases h : y ∈ Set.range (tube R.val c)
  · obtain ⟨z,rfl⟩ := h
    let P := (stabilized A R.val.b.extra).pullback R.val.f
    exact .inr ⟨P.proj z,(R.val.b.iso _).symm (P.vector z),rfl⟩
  exact .inl (FixedCollapse.raw_outside _ h)

lemma raw_small {f : Map D} (hR : Represents R.val s) (a : Coordinates s D f) :
    SmallCollapses f R := by
  obtain ⟨c,hc,he,hd,hj,hm⟩ := hR
  have ⟨ed,ej,_⟩ := a
  let d := hd.trans ed
  let j := hj.trans ej
  obtain ⟨m⟩ := FixedZero.mark_exists (D := D) R j
  have eval (x : R.val.M) (v : N R x) :
      f.val ↑(resize d (R.val.b.emb x + shrink c v.val)) =
        radialClass (B D) D.g ↑(marked m x v) := by
    apply read_raw (R := R) hd hj hm a d
    rw [inside_marked he]
    exact some_heq j (m.point x v).symm
  have locus (u : V (dim D)) :
      Hit D (f.val u) ↔ ∃ x, resize d (R.val.b.emb x) = u := by
    constructor
    · obtain ⟨y,rfl⟩ := FixedZeroTrace.resize_onto d u
      intro hy
      rcases raw_cases R c y with h|⟨x,v,rfl⟩
      · have h' : HEq (raw R.val c ↑y) (∞ : Target A D.j) :=
          (heq_of_eq h).trans (FixedCollapse.infinity_heq j)
        rw [read_raw hd hj hm a d _ _ h'] at hy
        exact (FixedZero.no_hit_point D hy).elim
      rw [eval,ray_hit] at hy
      exact ⟨x,by simp [hy,shrink]⟩
    · rintro ⟨x,rfl⟩
      have eq := eval x 0
      simp only [shrink,ZeroMemClass.coe_zero,smul_zero,add_zero] at eq
      rw [eq,ray_hit]
  obtain ⟨e,ht⟩ := FixedZero.tube_exists R
  let b := min e c⁻¹
  have hb := FixedZero.smaller_tube ht (lt_min ht.1 (inv_pos.mpr hc)) (min_le_left _ _)
  let v := fun z : DiskParam R b => (⟨z.val.2,z.property.1⟩ : N R z.val.1)
  let l := fun z : DiskParam R b => (1 - c * ‖z.val.2‖)⁻¹
  have pos (z : DiskParam R b) : 0 < 1 - c * ‖z.val.2‖ := by
    have k := (lt_min_iff.mp z.property.2).2
    rw [← one_div,lt_div_iff₀ hc,mul_comm] at k
    exact sub_pos.mpr k
  have cl : Continuous l := (continuous_const.sub (continuous_const.mul
    continuous_subtype_val.snd.norm)).inv₀ (fun z => (pos z).ne')
  let w := fun z : DiskParam R b => weight m z.val.1 (l z • v z)
  have cw : Continuous w := by
    have cm : Continuous (fun z : DiskParam R b => marked m z.val.1 (l z • v z)) :=
      m.continuous.comp ((continuous_subtype_val.fst.prodMk
        (cl.smul continuous_subtype_val.snd)).subtype_mk
        (fun z => Submodule.smul_mem _ _ z.property.1))
    exact (continuous_const.add ((FixedZero.normSq_continuous _ _).comp cm).sqrt).inv₀
      (fun z => (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne')
  refine small_of_radial hb d j m f locus ⟨fun z => w z * l z,cw.mul cl⟩
    (fun z => mul_pos (weight_pos ..) (inv_pos.mpr (pos z))) ?_
  intro z
  obtain ⟨q,hq,hq'⟩ := ray m z.val.1 (l z • v z)
  refine ⟨q,?_,hq'.trans ?_⟩
  · change q.val = marked m _ ((w z * l z) • v z)
    rw [mul_smul]
    exact hq
  · have eq := eval z.val.1 (l z • v z)
    change f.val ↑(resize d (R.val.b.emb z.val.1 + shrink c ((1-c*‖z.val.2‖)⁻¹ • z.val.2))) = _ at eq
    rw [unshrink _ (pos z)] at eq
    exact eq.symm

theorem comparison [CWStructure X] [Finite (Σ k, Cell X k)] : Comparison n A := by
  intro R s D f h a
  have hs := raw_small (R := R) h a
  refine ⟨?_,fun g G => hs.same (regular_small G)⟩
  obtain ⟨δ,hδ,H⟩ := hs
  obtain ⟨g,hg,_⟩ := H δ hδ le_rfl
  exact ⟨g,FixedZero.inverse D g R δ hg⟩

end Disk

section Suspension
open FixedCollapse Topology

variable [T2Space X] [CompactSpace X]

lemma suspend_path (s : Stage n A) {g : MapAt A s.d s.j} (hg : g ∞ = ∞)
    (H : s.map.HomotopyRel g {∞}) (p : ℕ) (hp : Even p) :
    Same (suspend s p hp) (suspend {s with map := g, based := hg} p hp) := by
  let F (u : Time) : Stage n A :=
    {s with map := H.toHomotopy.curry u, based := (H.eq_fst u (Set.mem_singleton _)).trans s.based}
  let J : Time × FixedCollapseSpec.Sphere (s.d+p) → Target A (s.j+p) := fun z => suspendMap (F z.1) p z.2
  have finite (u : Time) (y : V s.d) (a : V p) :
      J (u,↑(Fin.append y a)) =
        OnePoint.map (fun w => attach A s.j p w a) (H (u,↑y)) :=
    suspend_apply (F u) p y a
  have cj : Continuous J := by
    have := Collapse.locallyCompactTotal (stabilized A s.j)
    have := Collapse.totalHausdorff (stabilized A s.j)
    let E := Fin.appendHomeomorph (X := ℝ) s.d p
    have q : IsQuotientMap (E.onePointCongr ∘ smashPair) :=
      E.onePointCongr.isQuotientMap.comp smash_quotient
    apply q.continuous_lift_prod_right
    refine ((appendTotal A s.j p).onePointCongr.continuous.comp
      (smash_cont.comp ((H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        continuous_snd.snd))).congr ?_
    rintro ⟨u,y,b⟩
    change (appendTotal A s.j p).onePointCongr (smashPair (H (u,y),b)) =
      J (u,E.onePointCongr (smashPair (y,b)))
    cases b using OnePoint.rec with
    | infty => rw [smash_right,smash_right]; rfl
    | coe a =>
      cases y using OnePoint.rec with
      | infty =>
        rw [H.eq_fst u (Set.mem_singleton _),s.based,smash_left,smash_left]
        rfl
      | coe y =>
        rw [smash_finite]
        change _ = J (u,↑(Fin.append y a))
        rw [finite]
        cases H (u,↑y) using OnePoint.rec with
        | infty => rw [smash_left]; rfl
        | coe w => rw [smash_finite]; rfl
  refine ⟨rfl,rfl,⟨{ toContinuousMap := ⟨J,cj⟩, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩⟩
  · intro y
    change suspendMap (F 0) p y = suspendMap s p y
    exact congrArg (fun f : MapAt A s.d s.j =>
      y.elim (∞ : Target A (s.j+p)) fun v =>
        let z := (Fin.appendHomeomorph s.d p).symm v
        OnePoint.map (fun w => attach A s.j p w z.2) (f ↑z.1))
      (show H.toHomotopy.curry 0 = s.map from ContinuousMap.ext H.map_zero_left)
  · intro y
    exact congrArg (fun f : MapAt A s.d s.j =>
      y.elim (∞ : Target A (s.j+p)) fun v =>
        let z := (Fin.appendHomeomorph s.d p).symm v
        OnePoint.map (fun w => attach A s.j p w z.2) (f ↑z.1))
      (show H.toHomotopy.curry 1 = g from ContinuousMap.ext H.map_one_left)
  · rintro u _ rfl
    rfl

theorem suspend_same : SuspendSame n A := by
  intro s t u p ht h v hv
  rw [suspends_unique ht (suspends s ht.1),suspends_unique hv (suspends u hv.1)]
  obtain ⟨d,j,sz,ev,em,g,hg⟩ := u
  obtain ⟨hd,hj,⟨H⟩⟩ := h
  change s.d = d at hd
  change s.j = j at hj
  subst d j
  exact suspend_path s hg H p ht.1

end Suspension

theorem charts [T2Space X] [CompactSpace X] : Charts n A := by
  intro D
  exact ⟨Collapse.thomEquiv (B D) D.g,rfl,Collapse.Geometry.radial_eq _ _⟩

theorem correspondence : correspondenceType := by
  intro X _ hf n A r hr
  let := FixedCollapse.finite_base_compact hf
  have hc : ∀ R : FixedClosed n A, ∃ s, Represents R.val s :=
    fun R => (FixedCollapse.construction R).1
  have coords := coordinates_exist (n := n) (A := A) charts
    (fun j => NormalModel.metrics _) r hr
  have hp : CanPad n A := canPad (fun j => FixedCollapse.block_cont A j)
  have ht := trace_of_padding hp comparison coords hc
  exact assemble charts comparison (padding_of_trace ht suspend_same FixedCollapse.construction
    FixedCollapse.bordism) coords hc (FixedCollapse.descent n A)
      FixedZero.relative FixedZero.recovery

theorem normalThom : normalThomType :=
  ⟨correspondence,FixedCollapse.construction,FixedCollapse.image,FixedCollapse.bordism,
    FixedZero.recovery,FixedZero.linearization,FixedZero.inverse,FixedZero.relative⟩

end IndexGeometry.TOP08.NormalThom
