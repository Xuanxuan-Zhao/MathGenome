import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickFibre
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SerreJoin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SerreJoinFamilies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SerreJoinRows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SerreJoinCap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThickCap
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.AlexanderWhitney
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
namespace IndexGeometry.TOP08.ThickFibre

namespace Comparison
variable {k : ℕ} (D : Comparison k)

lemma columnCycles (t q : ℕ) : D.Z t 0 q = ⊤ := by
  induction t with
  | zero => exact (D.start 0 q).1
  | succ t ih => exact (D.left t 0 q (by omega)).trans ih

/-- No incoming boundaries when every possible source is a permanent cycle. -/
lemma noIncoming (p q : ℕ) (h : ∀ i j t, j < q → D.Z t i j = ⊤)
    (t : ℕ) : D.B t p q = ⊥ := by
  induction t with
  | zero => exact (D.start p q).2
  | succ t ih =>
    by_cases hq : q < t+1
    · exact (D.low t p q hq).trans ih
    have g := D.graph t (p+t+2) (q-t-1) p q rfl (by omega)
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨x,hx⟩ := (g.2.1 y).mpr hy
    have hx0 := (g.2.2.1 x).mpr (by rw [h _ _ _ (by omega)]; trivial)
    have hy0 := (g.2.2.2 y).mp (by
      simpa using (D.d _ _ _ _ _ _ _).sub_mem hx hx0)
    rw [ih] at hy0
    exact hy0

lemma emptyCycles (p q : ℕ) (h : ∀ x : D.E p q, x = 0) (t : ℕ) :
    D.Z t p q = ⊤ := by
  apply top_unique
  intro x _
  rw [h x]
  exact zero_mem _

lemma columnInjective (q : ℕ) (hb : ∀ t, D.B t 0 q = ⊥)
    (x : D.E 0 q) (y : D.H (0+q)) (h : (x,y) ∈ D.gr 0 q) (hy : y = 0) :
    x = 0 := by
  subst y
  obtain ⟨t,ht⟩ := ((D.limit 0 q).2.2.1 x).mp h
  rw [hb] at ht
  exact ht

lemma columnLift (q : ℕ) (x : D.E 0 q) : ∃ y, (x,y) ∈ D.gr 0 q :=
  ((D.limit 0 q).1 x).mpr fun t => by rw [columnCycles]; trivial

lemma below (H : TotalIso D) (q : ℕ) (hq : q < k) :
    ∀ p, ∀ x : D.E p q, x = 0 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    apply D.rowZero
    intro x
    obtain ⟨y,hy⟩ := D.columnLift q x
    exact D.columnInjective q (D.noIncoming 0 q fun i j t hj =>
      D.emptyCycles i j (ih j hj (by omega) i) t) x y hy (H.1 _ (by omega) y)

/-- A zero graded piece allows descent by one filtration step. -/
lemma descend (n p : ℕ) (hp : p ≤ n)
    (h : ∀ x : D.E p (n-p), x = 0) : D.F n (p+1) ≤ D.F n p := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left] at h
  intro y hy
  obtain ⟨x,hx⟩ := ((D.limit p q).2.1 y).mpr hy
  rw [h x] at hx
  exact ((D.limit p q).2.2.2 y).mp hx

lemma endsAt (H : TotalIso D) (p : ℕ) : D.F (p+k) (p+1) = ⊤ := by
  have aux : ∀ a, p ≤ a → a ≤ p+k → D.F (p+k) (a+1) = ⊤ := by
    intro a ha hb
    induction hb using Nat.decreasingInduction with
    | self => exact D.endF _
    | of_succ a h ih =>
      apply top_unique
      rw [← ih (by omega)]
      exact D.descend _ _ (by omega) (D.below H _ (by omega) _)
  exact aux p le_rfl (by omega)

lemma survivesOnto (H : TotalIso D) (p : ℕ) (z : D.T p) :
    ∃ x, D.layer p x = z ∧ ∀ t, x ∈ D.Z t p k := by
  obtain ⟨y,rfl⟩ := (H.2 p).2 z
  obtain ⟨x,hx⟩ := ((D.limit p k).2.1 y).mpr (by rw [D.endsAt H]; trivial)
  exact ⟨x,D.agrees p x y hx,((D.limit p k).1 x).mp ⟨y,hx⟩⟩

lemma edgeIso (H : TotalIso D) : Function.Bijective (D.layer 0) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨y,hy⟩ := D.columnLift k x
    apply D.columnInjective k (D.noIncoming 0 k fun i j t hj =>
      D.emptyCycles i j (D.below H j hj i) t) x y hy
    apply (H.2 0).1
    rw [map_zero,← D.agrees 0 x y hy,hx]
  · intro z
    obtain ⟨x,hx,_⟩ := D.survivesOnto H 0 z
    exact ⟨x,hx⟩

lemma permanent (H : TotalIso D) (t p : ℕ) : D.Z t p k = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy,hz⟩ := D.survivesOnto H p (D.layer p x)
  rw [← (D.coeff (D.edgeIso H) p).1 hy]
  exact hz t

lemma above (H : TotalIso D) (q : ℕ) (hq : k < q) :
    ∀ p, ∀ x : D.E p q, x = 0 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    apply D.rowZero
    intro x
    obtain ⟨y,hy⟩ := D.columnLift q x
    apply D.columnInjective q (D.noIncoming 0 q ?_) x y hy
    · have mem := ((D.limit 0 q).2.1 y).mp ⟨x,hy⟩
      suffices ∀ n, k < n → ∀ a : D.H n, a ∈ D.F n 1 → a = 0 from
        this _ (by omega) y mem
      intro n hn
      obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hn.le
      rw [add_comm] at hp
      subst n
      intro a ha
      apply (H.2 p).1
      rw [map_zero]
      apply D.filtered
      have mono : Monotone (D.F (p+k)) := monotone_nat_of_le_succ (D.inc _)
      exact mono (show 1 ≤ p by omega) ha
    · intro i j t hj
      rcases lt_trichotomy j k with h | rfl | h
      · exact D.emptyCycles i j (D.below H _ h i) t
      · exact D.permanent H _ _
      · exact D.emptyCycles i j (ih j hj h i) t

end Comparison

theorem collapse : comparisonTheorem := by
  intro k D H
  have off : ∀ q, q ≠ k → ∀ p, ∀ x : D.E p q, x = 0 := by
    intro q h
    rcases lt_or_gt_of_ne h with l | l
    · exact D.below H q l
    · exact D.above H q l
  have hb : ∀ t p q, D.B t p q = ⊥ := by
    intro t p q
    apply D.noIncoming
    intro i j s _
    by_cases hj : j = k
    · subst j; exact D.permanent H _ _
    exact D.emptyCycles i j (off j hj i) _
  refine ⟨off,D.edgeIso H,fun t p => ⟨D.permanent H t p,hb _ _ _⟩,?_⟩
  intro t p q a b h l x y hxy
  have hy := ((D.graph t p q a b h l).2.1 y).mp ⟨x,hxy⟩
  rw [hb] at hy
  exact hy

open DualCells ThickCap LocalSpec ContinuousMap
open scoped unitInterval
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X] {k : ℕ}

lemma subCycle {L : System.{0,0} X} {n} {x y : Cn L n}
    (hx : cycle L ∅ x) (hy : cycle L ∅ y) : cycle L ∅ (x-y) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro s hs
    rw [map_sub,DFinsupp.sub_apply,hx s hs,hy s hs,sub_zero]

theorem totalIso {f : C(N,X)} {A : Set N} {b : X}
    {U : Co (integers N) k} {j : C(Disk f A b,Fibre f b)} {D : Comparison k}
    (R : Realizes f A b U j D) (h : shiftedIso f A U (regular b)) : TotalIso D := by
  constructor
  · intro n hn x
    obtain ⟨z,hz,rfl⟩ := (R.abuts n).2.2 x
    exact ((R.abuts n).2.1 z hz).mpr (h.2 n hn z hz)
  intro p
  have H := h.1 (p+k) p (Nat.add_comm k p)
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (R.abuts _).2.2 x
    rw [R.compare p z hz] at hx
    obtain ⟨hc,hb⟩ := H.1 z hz
    exact ((R.abuts _).2.1 z hz).mpr (hb.mp (((R.shifted p).2.1 _ hc).mp hx))
  · intro y
    obtain ⟨t,ht,rfl⟩ := (R.shifted _).2.2 y
    obtain ⟨z,hz,hb⟩ := H.2 t ht
    refine ⟨R.total _ z,?_⟩
    rw [R.compare p z hz]
    have hc := (H.1 z hz).1
    have hs := subCycle ht hc
    have he := (R.shifted p).1 _ _ hs hc
    rw [sub_add_cancel,((R.shifted p).2.1 _ hs).mpr hb,zero_add] at he
    exact he.symm

private abbrev clip := Set.projIcc (0 : ℝ) 1 zero_le_one
private lemma clipVal (s : I) : clip s = s := Set.projIcc_val _ s
private lemma clipZero : clip 0 = 0 := clipVal 0
private lemma clipOne : clip 1 = 1 := clipVal 1

/-- Concatenate with the initial segment of the supplied homotopy,
giving that segment length t before rescaling the interval. -/
theorem pathFibration (f : C(N,X)) :
    ThomFamily.Fibration (A := TopCat.of (Paths f)) (X := TopCat.of X) (finish f) := by
  intro Z h g hg
  let u : (I × Z) × I → ℝ := fun w => (w.2 : ℝ) * (1 + (w.1.1 : ℝ))
  have hu : Continuous u := by unfold u; fun_prop
  have hc : Continuous clip := continuous_projIcc
  let L : C((I × Z) × I,X) :=
    ⟨fun w => if u w ≤ 1 then (g w.1.2).val.2 (clip (u w))
      else h (clip (u w - 1),w.1.2), by
      refine Continuous.if_le ?_ ?_ hu continuous_const ?_
      · exact ((g.continuous.comp continuous_fst.snd).subtype_val.snd).eval (hc.comp hu)
      · exact h.continuous.comp ((hc.comp (hu.sub continuous_const)).prodMk continuous_fst.snd)
      · intro w hw
        simp only [hw,sub_self,clipOne,clipZero]
        exact hg _⟩
  have start : ∀ w : I × Z, L.curry w 0 = f (g w.2).val.1 := by
    intro w
    change L (w,0) = _
    simpa [L,u,clipZero] using (g w.2).property
  refine ⟨⟨fun w => ⟨( (g w.2).val.1,L.curry w),start w⟩,
    (((g.continuous.comp continuous_snd).subtype_val.fst).prodMk
      L.curry.continuous).subtype_mk _⟩,?_,?_⟩
  · intro z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply ContinuousMap.ext
    intro s
    change L ((0,z),s) = _
    simp [L,u,s.property.2]
  · intro t z
    change L ((t,z),1) = _
    by_cases ht : t = 0
    · subst t
      simpa [L,u,clipOne] using (show (g z).val.2 1 = h (0,z) from hg z)
    have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))
    have hn : ¬ 1 + (t : ℝ) ≤ 1 := not_le.mpr (lt_add_of_pos_right _ hp)
    simp [L,u,hn]

namespace Tracks

open unitInterval
variable {W : Type} [TopologicalSpace W]

/-- Run the first track backwards from t to zero, then the second in full. -/
def splice (t : I) (a b : I → X) (s : I) : X :=
  let u := (t : ℝ) - (s : ℝ) * (1 + (t : ℝ))
  if 0 ≤ u then a (clip u) else b (clip (-u))

lemma splice_cont {t s : W → I} {a b : W → I → X}
    (ht : Continuous t) (hs : Continuous s)
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b))
    (e : ∀ w, a w 0 = b w 0) :
    Continuous fun w => splice (t w) (a w) (b w) (s w) := by
  let u : W → ℝ := fun w => (t w : ℝ) - (s w : ℝ) * (1 + (t w : ℝ))
  have hu : Continuous u := by unfold u; fun_prop
  have hc : Continuous clip := continuous_projIcc
  exact Continuous.if_le (ha.comp (continuous_id.prodMk (hc.comp hu)))
    (hb.comp (continuous_id.prodMk (hc.comp hu.neg))) continuous_const hu
    (by intro w hw; change (0 : ℝ) = u w at hw
        change a w (clip (u w)) = b w (clip (-u w))
        rw [← hw,neg_zero,clipZero,e])

omit [TopologicalSpace X] in
@[simp] lemma start (t : I) (a b : I → X) : splice t a b 0 = a t := by
  simp [splice,t.property.1]

omit [TopologicalSpace X] in
@[simp] lemma finishAt (t : I) (a b : I → X) : splice t a b 1 = b 1 := by
  simp [splice,show (t : ℝ) - (1 + t) = -1 by ring]

omit [TopologicalSpace X] in
lemma noDelay (a b : I → X) (e : a 0 = b 0) (s : I) : splice 0 a b s = b s := by
  by_cases hs : s = 0
  · subst s; simpa
  have hp : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (fun h => hs (Subtype.ext h.symm))
  simp [splice,not_le.mpr hp]

variable {f : C(N,X)} {b : X}
abbrev src (z : Fibre f b) := z.val.val.1
abbrev run (z : Fibre f b) := z.val.val.2
@[simp] lemma run0 (z : Fibre f b) : run z 0 = f (src z) := z.val.property
@[simp] lemma run1 (z : Fibre f b) : run z 1 = b := z.property

lemma src_cont : Continuous (src (f := f) (b := b)) :=
  continuous_subtype_val.subtype_val.fst
lemma run_cont : Continuous (run (f := f) (b := b)) :=
  continuous_subtype_val.subtype_val.snd

def bundle (f : C(N,X)) (b : X) (x : W → N) (p : W → I → X)
    (hx : Continuous x) (hp : Continuous (Function.uncurry p))
    (h₀ : ∀ w, p w 0 = f (x w)) (h₁ : ∀ w, p w 1 = b) : C(W,Fibre f b) :=
  let l : C(W × I,X) := ⟨_,hp⟩
  ⟨fun w => ⟨⟨(x w,l.curry w),h₀ w⟩,h₁ w⟩,
    ((hx.prodMk l.curry.continuous).subtype_mk _).subtype_mk _⟩

lemma equal {z w : Fibre f b} (hx : src z = src w) (hp : ∀ s, run z s = run w s) :
    z = w := Subtype.ext (Subtype.ext (Prod.ext hx (ContinuousMap.ext hp)))

def Null (u : C(W,X)) := ∃ y : X, u.Homotopic (.const W y)

lemma transfer {u : C(W,X)} {v : C(W,N)} (L : C(I × W,X))
    (L0 : ∀ w, L (0,w) = u w) (d : C(N,X)) (L1 : ∀ w, L (1,w) = d (v w))
    (hv : Null v) : Null u := by
  obtain ⟨y,hy⟩ := hv
  have h : u.Homotopic (d.comp v) := ⟨⟨L,L0,L1⟩⟩
  exact ⟨d y,h.trans ((Homotopic.refl d).comp hy)⟩

abbrev Ending (b : X) := {γ : C(I,X) // γ 1 = b}

lemma endingNull (b : X) : Null (ContinuousMap.id (Ending b)) := by
  let p : C((I × Ending b) × I,X) :=
    ⟨fun w => w.1.2.val (σ (σ w.1.1 * σ w.2)),
      continuous_fst.snd.subtype_val.eval (by fun_prop)⟩
  let L : C(I × Ending b,Ending b) :=
    ⟨fun w => ⟨p.curry w,by change p (w,1) = b; simp [p,w.2.property]⟩,
      p.curry.continuous.subtype_mk (fun w => by change p (w,1) = b; simp [p,w.2.property])⟩
  refine ⟨⟨.const _ b,rfl⟩,⟨⟨L,?_,?_⟩⟩⟩
  · intro w
    apply Subtype.ext
    ext s
    change p ((0,w),s) = w.val s
    simp [p]
  · intro w
    apply Subtype.ext
    ext s
    change p ((1,w),s) = b
    simp [p,w.property]


lemma Null.pre {u : C(N,X)} (h : Null u) (v : C(W,N)) : Null (u.comp v) := by
  obtain ⟨y,hy⟩ := h
  exact ⟨y,hy.comp (Homotopic.refl v)⟩

lemma alongId (g : C(N,N)) (b : N) (P : g.Homotopy (.id _)) :
    Null (ContinuousMap.id (Fibre g b)) := by
  let a (x : N) (s : I) := P (s,x)
  let c (x : N) (t s : I) := P (clip ((t : ℝ) - s),x)
  have h0 (x : N) (t : I) : c x t 0 = P (t,x) := by simp [c]
  have h1 (x : N) (t : I) : c x t t = g x := by simp [c]
  let inner (z : Fibre g b) (t : I) := splice t (a (src z)) (run z)
  have hi {Y : Type} [TopologicalSpace Y] {z : Y → Fibre g b} {t s : Y → I}
      (hz : Continuous z) (ht : Continuous t) (hs : Continuous s) :
      Continuous fun y => inner (z y) (t y) (s y) := by
    refine splice_cont (a := fun y => a (src (z y))) (b := fun y => run (z y)) ht hs ?_ ?_ ?_
    · exact P.continuous.comp (continuous_snd.prodMk (src_cont.comp (hz.comp continuous_fst)))
    · exact (run_cont.comp (hz.comp continuous_fst)).eval continuous_snd
    · intro y; simp [a]
  have hc : Continuous clip := continuous_projIcc
  let v : C(Fibre g b,Ending b) :=
    let m : C(Fibre g b × I,N) := ⟨fun w => inner w.1 1 w.2,
      hi continuous_fst continuous_const continuous_snd⟩
    let e : ∀ z, m.curry z 1 = b := by intro z; change inner z 1 1 = b; simp [inner]
    ⟨fun z => ⟨m.curry z,e z⟩,m.curry.continuous.subtype_mk e⟩
  let d : C(Ending b,Fibre g b) := bundle g b (fun z : Ending b => z.val 0)
    (fun z => splice 1 (c (z.val 0) 1) z.val)
    (continuous_subtype_val.eval continuous_const) (by
      refine splice_cont (a := fun w : Ending b × I => c (w.1.val 0) 1)
        (b := fun w => w.1.val) continuous_const continuous_snd ?_ ?_ ?_
      · exact P.continuous.comp ((hc.comp (continuous_const.sub continuous_snd.subtype_val)).prodMk
          (continuous_fst.fst.subtype_val.eval continuous_const))
      · exact continuous_fst.fst.subtype_val.eval continuous_snd
      · intro w; rw [h0]; simp)
    (fun z => by rw [start,h1]) (fun z => by rw [finishAt]; exact z.property)
  let L := bundle g b (fun w : I × Fibre g b => src w.2)
    (fun w => splice w.1 (c (src w.2) w.1) (inner w.2 w.1))
    (src_cont.comp continuous_snd) (by
      refine splice_cont (a := fun w : (I × Fibre g b) × I => c (src w.1.2) w.1.1)
        (b := fun w => inner w.1.2 w.1.1) continuous_fst.fst continuous_snd ?_ ?_ ?_
      · exact P.continuous.comp ((hc.comp (continuous_fst.fst.fst.subtype_val.sub
          continuous_snd.subtype_val)).prodMk (src_cont.comp continuous_fst.fst.snd))
      · exact hi continuous_fst.fst.snd continuous_fst.fst.fst continuous_snd
      · intro w; rw [h0]; simp [inner,a])
    (fun w => by rw [start,h1]) (fun w => by simp [inner])
  refine transfer (v := v) L ?_ d ?_ ((endingNull b).pre v)
  · intro z
    refine equal rfl ?_
    intro s
    change splice 0 (c (src z) 0) (inner z 0) s = run z s
    rw [noDelay _ _ (by rw [h0]; simp [inner,a])]
    exact noDelay _ _ (by simp [a]) _
  · intro z
    have hv : (v z).val 0 = src z := by change inner z 1 0 = _; simp [inner,a]
    refine equal hv.symm ?_
    intro s
    change splice 1 (c (src z) 1) (inner z 1) s = splice 1 (c ((v z).val 0) 1) (v z).val s
    rw [hv]
    rfl

variable {g : C(N,N)} {u : C(X,X)}

def before (Q : (ContinuousMap.id X).Homotopy u) (x : X) (t s : I) :=
  Q (clip ((t : ℝ) - s),x)

@[simp] lemma before_zero (Q : (ContinuousMap.id X).Homotopy u) (x : X) (t : I) :
    before Q x t 0 = Q (t,x) := by simp [before]
@[simp] lemma before_self (Q : (ContinuousMap.id X).Homotopy u) (x : X) (t : I) :
    before Q x t t = x := by simp [before]

def wrap (Q : (ContinuousMap.id X).Homotopy u) (f : C(N,X)) (b : X)
    (x : W → N) (t : W → I) (m : W → I → X)
    (hx : Continuous x) (ht : Continuous t) (hm : Continuous (Function.uncurry m))
    (h₀ : ∀ w, m w 0 = Q (t w,f (x w))) (h₁ : ∀ w, m w 1 = Q (t w,b)) :
    C(W,Fibre f b) := by
  let a (w : W) := before Q (f (x w)) (t w)
  let d (w : W) := before Q b (t w)
  let e (w : W) (s : I) := splice (t w) (d w) (fun i => m w (σ i)) (σ s)
  have hc : Continuous clip := continuous_projIcc
  have cont {Y : Type} [TopologicalSpace Y] {r : Y → I} {v : Y → X} {s : Y → I}
      (hr : Continuous r) (hv : Continuous v) (hs : Continuous s) :
      Continuous fun w => before Q (v w) (r w) (s w) :=
    Q.continuous.comp ((hc.comp (hr.subtype_val.sub hs.subtype_val)).prodMk hv)
  refine bundle f b x (fun w => splice (t w) (a w) (e w)) hx ?_ ?_ ?_
  · refine splice_cont (a := fun w : W × I => a w.1) (b := fun w => e w.1)
      (ht.comp continuous_fst) continuous_snd ?_ ?_ ?_
    · exact cont (ht.comp continuous_fst.fst) (f.continuous.comp (hx.comp continuous_fst.fst))
        continuous_snd
    · refine splice_cont (a := fun w : (W × I) × I => d w.1.1)
        (b := fun w i => m w.1.1 (σ i)) (ht.comp continuous_fst.fst)
        (continuous_symm.comp continuous_snd) ?_ ?_ ?_
      · exact cont (ht.comp continuous_fst.fst.fst) continuous_const continuous_snd
      · exact hm.comp (continuous_fst.fst.fst.prodMk (continuous_symm.comp continuous_snd))
      · intro w; simp [d,h₁]
    · intro w; simp [a,e,h₀]
  · intro w; simp [a]
  · intro w; simp [e,d]

lemma equivNull (r : HomotopyEquiv N X) (b : X) :
    Null (ContinuousMap.id (Fibre r.toFun b)) := by
  obtain ⟨P⟩ := r.left_inv
  obtain ⟨Q⟩ := r.right_inv.symm
  let B := Fibre (r.invFun.comp r.toFun) (r.invFun b)
  let A := Fibre r.toFun b
  let v : C(A,B) := bundle (r.invFun.comp r.toFun) (r.invFun b) src
    (fun z s => r.invFun (run z s)) src_cont
    (r.invFun.continuous.comp ((run_cont.comp continuous_fst).eval continuous_snd))
    (fun z => by rw [run0]; rfl) (fun z => by rw [run1])
  let d : C(B,A) := wrap Q r.toFun b src (fun _ => 1)
    (fun z s => r.toFun (run z s)) src_cont continuous_const
    (r.toFun.continuous.comp ((run_cont.comp continuous_fst).eval continuous_snd))
    (fun z => by rw [run0]; exact (Q.map_one_left _).symm)
    (fun z => by rw [run1]; exact (Q.map_one_left _).symm)
  let L : C(I × A,A) := wrap Q r.toFun b (fun z => src z.2) Prod.fst
    (fun z s => Q (z.1,run z.2 s)) (src_cont.comp continuous_snd) continuous_fst
    (Q.continuous.comp (continuous_fst.fst.prodMk
      ((run_cont.comp continuous_fst.snd).eval continuous_snd)))
    (fun z => by rw [run0]) (fun z => by rw [run1])
  refine transfer (v := v) L ?_ d ?_ ((alongId _ _ P).pre v)
  · intro z
    refine equal rfl ?_
    intro s
    change splice 0 (before Q (r.toFun (src z)) 0)
      (fun i => splice 0 (before Q b 0) (fun j => Q (0,run z (σ j))) (σ i)) s = run z s
    rw [noDelay _ _ (by simp)]
    rw [noDelay (before Q b 0) (fun j => Q (0,run z (σ j))) (by simp)] 
    simp
  · intro z
    refine equal rfl ?_
    intro s
    have he : (fun i : I => Q (1,run z (σ i))) =
        (fun i => r.toFun (run (v z) (σ i))) := by
      funext i
      exact Q.map_one_left _
    change splice 1 (before Q (r.toFun (src z)) 1)
      (fun i => splice 1 (before Q b 1) (fun j => Q (1,run z (σ j))) (σ i)) s = _
    rw [he]
    rfl

end Tracks

open P202.Topology.MappingCylinder in
theorem coneExtension (r : HomotopyEquiv N X) (A : Set N) (b : X) :
    ∃ j, Extends r.toFun A b j := by
  obtain ⟨c,⟨H⟩⟩ := Tracks.equivNull r b
  let i : C(BoundaryFibre r.toFun A b,Fibre r.toFun b) :=
    Tracks.bundle r.toFun b (fun z => (Tracks.src z).val) (fun z => Tracks.run z)
      Tracks.src_cont.subtype_val ((Tracks.run_cont.comp continuous_fst).eval continuous_snd)
      (fun z => z.val.property) (fun z => z.property)
  let l : C(BoundaryFibre r.toFun A b × I,Fibre r.toFun b) :=
    ⟨fun w => H (w.2,i w.1),H.continuous.comp
      (continuous_snd.prodMk (i.continuous.comp continuous_fst))⟩
  refine ⟨descend (pointMap _) l (.const _ c) (fun x => H.map_one_left (i x)),?_⟩
  intro a
  change (H (0,i a)).val.val = _
  exact congrArg (fun z : Fibre r.toFun b => z.val.val) (H.map_zero_left (i a))


namespace Edge
open Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open P202Specs.SingularChains P202.SingularChains P202Specs.Topology
open Tracks
variable {W : Type} [TopologicalSpace W] {f : C(N,X)} {b : X} {n : ℕ}
variable (j : C(W,Fibre f b))

abbrev down := (forget f b).comp j

def sweep : (ContinuousMap.const W b).Homotopy (f.comp (down j)) where
  toFun w := run (j w.2) (unitInterval.symm w.1)
  continuous_toFun := (run_cont.comp (j.continuous.comp continuous_snd)).eval
    (unitInterval.continuous_symm.comp continuous_fst)
  map_zero_left w := by simp
  map_one_left w := by simp; rfl

abbrev label (x : W) := Path.Homotopic.Quotient.mk ((sweep j).evalAt x)

lemma transport {x y : W} (p : Path x y) :
    (label j x).trans (.mk (p.map (f.comp (down j)).continuous)) = label j y := by
  have h : (Path.Homotopic.Quotient.mk (p.map (ContinuousMap.const W b).continuous)).trans
      (label j y) = (label j x).trans (.mk (p.map (f.comp (down j)).continuous)) :=
    Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt (sweep j) p)
  rw [← h]
  exact Path.Homotopic.Quotient.refl_trans _

def entry (s : S W n) (m : ℤ) :=
  incl (pull f (regular b)) (mapped (down j) s) (Finsupp.single (label j (pt s)) m)

def lift (n : ℕ) : ZChain W n →ₗ[ℤ] Cn (pull f (regular b)) n :=
  Finsupp.linearCombination ℤ (fun s => entry j s 1)

lemma onSingle (s : S W n) (m : ℤ) :
    lift j n (Finsupp.single s m) = entry j s m := by
  rw [lift,Finsupp.linearCombination_single,entry,entry,← map_zsmul,Finsupp.smul_single]
  simp

lemma faces (s : S W (n+1)) (m : ℤ) (i : Fin (n+2)) :
    edge (pull f (regular b)) (mapped (down j) s) i (Finsupp.single (label j (pt s)) m) =
    Finsupp.single (label j (pt (face i s))) m := by
  let p := (PathConnectedSpace.somePath (base (n+1)) (faceInclusion i (base n))).map
    (DualCells.eval s).continuous
  let q := Path.Homotopic.Quotient.mk (p.map (f.comp (down j)).continuous)
  exact (Finsupp.equivMapDomain_single (appendPath b q) (label j (pt s)) m).trans
    (congrArg (fun a => Finsupp.single a m) (transport j p))

private abbrev bdry : ZChain W (n+1) →ₗ[ℤ] ZChain W n := boundary ℤ ℤ (TopCat.of W) n
lemma chain (z : ZChain W (n+1)) :
    d (pull f (regular b)) n (lift j _ z) =
      lift j n (bdry z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s m =>
    have he : bdry (Finsupp.single s m) = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Finsupp.single (face i s) m := boundary_single ℤ ℤ _ _ s m
    rw [onSingle,entry,d,incl,insertCoeff,DirectSum.toModule_lof,
      he,map_sum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply,LinearMap.comp_apply,map_zsmul,onSingle]
    exact congrArg (fun a => (-1 : ℤ)^i.val •
      incl (pull f (regular b)) (face i (mapped (down j) s)) a) (faces j s m i)

variable {A : Set N} (J : C(Disk f A b,Fibre f b))

lemma inclusion (z : ZChain (Disk f A b) n) :
    includeChain f A b J z = lift J n z := by
  unfold includeChain lift
  rw [Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro s _
  exact (onSingle J s (z s)).symm.trans (Finsupp.linearCombination_single ℤ (z s) s)

lemma support (hJ : Extends f A b J) (z : ZChain (Disk f A b) n)
    (hz : supported (rim (BoundaryFibre f A b)) z) :
    onSet (pull f (regular b)) A (lift J n z) := by
  intro t ht
  rw [lift,Finsupp.linearCombination_apply,Finsupp.sum,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hi : inside A (mapped (down J) s) := by
    intro u
    obtain ⟨a,ha⟩ := hz s hs u
    change (J (DualCells.eval s u)).val.val.1 ∈ A
    rw [← ha,hJ]
    exact a.val.val.1.property
  rw [DFinsupp.smul_apply]
  have hv : entry J s 1 t = 0 := DirectSum.of_eq_of_ne _ _ _ (fun e => ht (e.symm ▸ hi))
  rw [hv,smul_zero]

lemma includeCycle (hJ : Extends f A b J) (z : ZChain (Disk f A b) n)
    (hz : relCycle (rim (BoundaryFibre f A b)) z) :
    cycle (pull f (regular b)) A (includeChain f A b J z) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [inclusion,cycle,chain]
    exact support J hJ _ hz

lemma includeZero (hJ : Extends f A b J) (z : ZChain (Disk f A b) n)
    (hz : relZero (rim (BoundaryFibre f A b)) z) :
    bounds (pull f (regular b)) A (includeChain f A b J z) := by
  obtain ⟨w,hw⟩ := hz
  refine ⟨lift J _ w,?_⟩
  rw [inclusion,chain,← map_sub]
  exact support J hJ _ hw

def aug (b : X) : Cn (regular b) 0 →ₗ[ℤ] ℤ :=
  DirectSum.toModule ℤ _ _ fun _ => sumCoefficients ℤ ℤ _

lemma aug_single (s : S X 0) (a : PathClass b (pt s)) (m : ℤ) :
    aug b (incl (regular b) s (Finsupp.single a m)) = m := by
  rw [aug,incl,insertCoeff,DirectSum.toModule_lof,sumCoefficients,Finsupp.lsum_single]
  rfl

lemma projection (U : Co (integers N) k) (s : S W k) (m : ℤ) :
    aug b (project f (regular b) (Nat.add_zero k) U (entry j s m)) =
      m * U (mapped (down j) s) := by
  unfold entry project incl insertCoeff
  rw [DirectSum.toModule_lof,LinearMap.smul_apply,LinearMap.comp_apply,map_zsmul]
  let y := mapped (down j) s
  let v := (SimplexCategory.toTop₀.map
    (P202Specs.AlexanderWhitney.intervalInclusion k 0 k (by omega))).hom (base 0)
  let q := ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (base k) v)).map
    (DualCells.eval y)).map f
  have h : move (pull f (regular b)) y (base k) v (Finsupp.single (label j (pt s)) m) =
      Finsupp.single (appendPath b q (label j (pt s))) m :=
    Finsupp.equivMapDomain_single _ _ _
  change (U (front (Nat.add_zero k) y) : ℤ) • aug b
    (incl (regular b) (mapped f (back (Nat.add_zero k) y))
    (move (pull f (regular b)) y (base k) v (Finsupp.single (label j (pt s)) m))) = _
  rw [h,aug_single,front,P202.AlexanderWhitney.interval_self]
  exact mul_comm _ _

theorem evaluate (U : Co (integers N) k) (z : ZChain (Disk f A b) k) :
    aug b (project f (regular b) (Nat.add_zero k) U (includeChain f A b J z)) =
      fibreValue f A b U J z := by
  rw [inclusion,lift,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [map_zsmul,map_zsmul,projection,one_mul]
  rfl

end Edge

namespace Upstairs
open Tracks unitInterval
variable {Y : Type} [TopologicalSpace Y] (f : C(N,X)) (p : C(Y,X))
  (hp : IsCoveringMap p) (y : Y)

abbrev Pull := CoveringSpec.Pull f p
def across : C(Pull f p,Y) := ⟨fun z => z.val.2,continuous_subtype_val.snd⟩

def projectFibre : C(Fibre (across f p) y,Fibre f (p y)) :=
  bundle f (p y) (fun z => (src z).val.1) (fun z s => p (run z s))
    src_cont.subtype_val.fst (p.continuous.comp ((run_cont.comp continuous_fst).eval continuous_snd))
    (fun z => by rw [run0]; exact (src z).property.symm) (fun z => by rw [run1])

include hp in
lemma project_injective : Function.Injective (projectFibre f p y) := by
  intro z w h
  have e : (run z : I → Y) = run w :=
    hp.eq_of_comp_eq (run z).continuous (run w).continuous
      (funext fun i => congrArg (fun a => run a i) h) 1 (by rw [run1,run1])
  refine equal ?_ (congrFun e)
  refine Subtype.ext (Prod.ext (congrArg src h) ?_)
  exact (run0 z).symm.trans ((congrFun e 0).trans (run0 w))

/-- Reverse the paths so the specified final sheet supplies initial data.
Lifting the family in a single homotopy proves continuity in the path. -/
def liftTrack : C(I × Fibre f (p y),Y) :=
  let H := Edge.sweep (f := f) (b := p y) (ContinuousMap.id _)
  hp.liftHomotopy H.toContinuousMap (.const _ y) (fun z => H.map_zero_left z)

lemma lift_end (z : Fibre f (p y)) : liftTrack f p hp y (0,z) = y :=
  hp.liftHomotopy_zero _ (.const _ y) (fun a => (Edge.sweep (f := f) (b := p y) (ContinuousMap.id _)).map_zero_left a) z

lemma lift_projects (z : Fibre f (p y)) (s : I) :
    p (liftTrack f p hp y (σ s,z)) = run z s := by
  let H := Edge.sweep (f := f) (b := p y) (ContinuousMap.id _)
  have he := congrFun (hp.liftHomotopy_lifts H.toContinuousMap (.const _ y)
    (fun z => H.map_zero_left z)) (σ s,z)
  change p (liftTrack f p hp y (σ s,z)) = run z (σ (σ s)) at he
  simpa using he

def raiseFibre : C(Fibre f (p y),Fibre (across f p) y) :=
  let e : ∀ z, f (src z) = p (liftTrack f p hp y (1,z)) := by
    intro z
    simpa using (lift_projects f p hp y z 0).symm
  bundle (across f p) y (fun z => ⟨(src z,liftTrack f p hp y (1,z)),e z⟩)
    (fun z s => liftTrack f p hp y (σ s,z))
    ((src_cont.prodMk ((liftTrack f p hp y).continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk e)
    ((liftTrack f p hp y).continuous.comp ((continuous_symm.comp continuous_snd).prodMk
      continuous_fst)) (fun _ => by rw [symm_zero]; rfl) (fun z => by rw [symm_one]; exact lift_end f p hp y z)

lemma lower_raise (z : Fibre f (p y)) :
    projectFibre f p y (raiseFibre f p hp y z) = z :=
  equal rfl (lift_projects f p hp y z)

def fibreHomeo : Fibre (across f p) y ≃ₜ Fibre f (p y) where
  toFun := projectFibre f p y
  invFun := raiseFibre f p hp y
  left_inv _ := project_injective f p hp y (lower_raise f p hp y _)
  right_inv := lower_raise f p hp y
  continuous_toFun := (projectFibre f p y).continuous
  continuous_invFun := (raiseFibre f p hp y).continuous

end Upstairs

/-- The remaining comparison construction, separated from the collapse.
Only the cap hypothesis on the regular coefficient system is needed. -/
def Construction : Prop :=
  ∀ {N X : Type} [TopologicalSpace N] [TopologicalSpace X] [P202.Cellular.CWStructure X]
    [ConnectedSpace X], Finite (Σ i, P202.Cellular.Cell X i) →
    ∀ (r : HomotopyEquiv N X) (A : Set N) (b : X) (k : ℕ)
      (U : Co (integers N) k), cocycle (integers N) A U →
    shiftedIso r.toFun A U (regular b) →
    ∀ j, Extends r.toFun A b j → ∃ S, Nonempty (Realizes r.toFun A b U j S)

theorem ofConstruction (h : Construction) : statement := by
  intro N X _ _ _ _ hf r A b k U hc hu
  obtain ⟨j,hj⟩ := coneExtension r A b
  obtain ⟨S,⟨R⟩⟩ := h hf r A b k U hc hu j hj
  have H := totalIso R hu
  exact ⟨pathFibration _,j,S,hj,⟨R⟩,H,collapse k S H⟩

/-- Evaluation on actual relative cycles, with the sign of the generator
fixed by the normalized front cap. -/
theorem dualGenerator {f : C(N,X)} {A : Set N} {b : X}
    {U : Co (integers N) k} {j : C(Disk f A b,Fibre f b)} {D : Comparison k}
    (R : Realizes f A b U j D) (h : shiftedIso f A U (regular b)) :
    (∀ q, q ≠ k → ∀ z : ZChain (Disk f A b) q,
      relCycle (rim (BoundaryFibre f A b)) z → relZero (rim (BoundaryFibre f A b)) z) ∧
    (∀ q, q+1 ≠ k → ∀ z : ZChain (BoundaryFibre f A b) q, reduced z → relZero ∅ z) ∧
    (∀ m : ℤ, ∃ z, relCycle (rim (BoundaryFibre f A b)) z ∧ fibreValue f A b U j z = m) ∧
    ∀ z, relCycle (rim (BoundaryFibre f A b)) z →
      (fibreValue f A b U j z = 0 ↔ relZero (rim (BoundaryFibre f A b)) z) := by
  obtain ⟨off,iso,_⟩ := collapse k D (totalIso R h)
  refine ⟨fun q hq z hz => ((R.pair q).2.1 z hz).mp (off q hq 0 _),
    fun q hq z hz => ((R.suspension q).2.1 z hz).mp (off _ hq 0 _),?_,?_⟩
  · intro m
    obtain ⟨x,hx⟩ := iso.2 (D.aug.symm m)
    obtain ⟨z,hz,rfl⟩ := (R.pair k).2.2 x
    exact ⟨z,hz,by rw [← R.evaluate z hz,hx,D.aug.apply_symm_apply]⟩
  · intro z hz
    rw [← R.evaluate z hz,← (R.pair k).2.1 z hz]
    exact ⟨fun he => iso.1 (D.aug.injective (by rw [he,map_zero,map_zero])),
      fun he => by rw [he,map_zero,map_zero]⟩


namespace Coefficients
open P202Specs.SingularChains P202.SingularChains
variable {G H T : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup T]
  {p : ℕ}

lemma trivialRow (π : ChainsAt X G p → H) (hπ : Presents cyc bnd π)
    (h : ∀ x : G, x = 0) : ∀ y : H, y = 0 := by
  intro y
  obtain ⟨z,hz,rfl⟩ := hπ.2.2 y
  apply (hπ.2.1 z hz).mpr
  refine ⟨0,?_⟩
  ext s
  exact (h _).trans (h _).symm

def changeCoeff (e : G ≃+ ℤ) (X : Type) [TopologicalSpace X] (p : ℕ) :
    ChainsAt X G p ≃+ ZChain X p := Finsupp.mapRange.addEquiv e

lemma single (e : G ≃+ ℤ) (s : S X p) (m : G) :
    changeCoeff e X p (Finsupp.single s m) = Finsupp.single s (e m) :=
  Finsupp.mapRange_single (hf := map_zero e)

lemma formula (e : G ≃+ ℤ) (z : ChainsAt X G p) :
    changeCoeff e X p z = z.sum (fun s m => Finsupp.single s (e m)) := by
  conv => lhs; arg 2; rw [← Finsupp.sum_single z]
  rw [Finsupp.sum,map_sum]
  exact Finset.sum_congr rfl fun s _ => single e _ _

abbrev boundaryZ (X : Type) [TopologicalSpace X] (p : ℕ) :
    ZChain X (p+1) →ₗ[ℤ] ZChain X p := boundary ℤ ℤ (TopCat.of X) p

lemma commute (e : G ≃+ ℤ) (z : ChainsAt X G (p+1)) :
    changeCoeff e X p (diff z) = boundaryZ X p (changeCoeff e X _ z) := by
  rw [formula e z,diff,Finsupp.sum,Finsupp.sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : boundaryZ X p (Finsupp.single s (e (z s))) =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • Finsupp.single (face i s) (e (z s)) :=
    boundary_single ℤ ℤ _ _ s _
  simp only [h,map_sum,map_zsmul,single]

lemma emptySupport (z : ZChain X p) : supported ∅ z ↔ z = 0 := by
  constructor
  · intro h
    ext s
    by_contra hs
    exact h s (Finsupp.mem_support_iff.mpr hs) (base _)
  · rintro rfl
    simp [supported]

lemma cycles (e : G ≃+ ℤ) (z : ChainsAt X G p) :
    relCycle ∅ (changeCoeff e X p z) ↔ cyc z := by
  cases p with
  | zero => exact Iff.rfl
  | succ p =>
    change supported ∅ (boundaryZ X p (changeCoeff e X _ z)) ↔ diff z = 0
    rw [emptySupport,← commute]
    exact map_eq_zero_iff _ (changeCoeff e X p).injective

lemma boundaries (e : G ≃+ ℤ) (z : ChainsAt X G p) :
    relZero ∅ (changeCoeff e X p z) ↔ bnd z := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := (changeCoeff e X _).surjective w
    exact ⟨v,(changeCoeff e X _).injective
      ((commute e v).trans (sub_eq_zero.mp ((emptySupport _).mp hw)).symm)⟩
  · rintro ⟨w,rfl⟩
    refine ⟨changeCoeff e X _ w,(emptySupport _).mpr ?_⟩
    exact sub_eq_zero.mpr (commute e w)

def sign (n : ℕ) : ℤ ≃+ ℤ where
  toFun x := (-1 : ℤ)^n * x
  invFun x := (-1 : ℤ)^n * x
  left_inv x := by dsimp only; rw [← mul_assoc,← mul_pow]; simp
  right_inv x := by dsimp only; rw [← mul_assoc,← mul_pow]; simp
  map_add' _ _ := mul_add _ _ _

/-- On every disk layer the cap convention introduces the sign (-1)^(pk).
For fixed p use the same coefficient change in the two adjacent degrees. -/
lemma layerIso (e : G ≃+ ℤ) (n : ℕ) (π : ChainsAt X G p → H) (ρ : ZChain X p → T)
    (hπ : Presents cyc bnd π) (hρ : Presents (relCycle ∅) (relZero ∅) ρ)
    (u : H →+ T) (hu : ∀ z, cyc z → u (π z) =
      ρ (z.sum fun s m => Finsupp.single s ((-1 : ℤ)^n * e m))) :
    Function.Bijective u := by
  let d := e.trans (sign n)
  have h (z : ChainsAt X G p) (hz : cyc z) :
      u (π z) = ρ (changeCoeff d X p z) := by rw [formula]; exact hu z hz
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hπ.2.2 x
    rw [h _ hz,(hρ.2.1 _ ((cycles d z).mpr hz)),boundaries] at hx
    exact (hπ.2.1 _ hz).mpr hx
  · intro y
    obtain ⟨z,hz,rfl⟩ := hρ.2.2 y
    obtain ⟨w,rfl⟩ := (changeCoeff d X p).surjective z
    exact ⟨π w,h _ ((cycles d w).mp hz)⟩

end Coefficients
/-! Filtered homological comparison. The single ambient group can be the
direct sum of all degrees. L n p consists of chains homogeneous of degree
n in the first p columns. We use the representative formulas of Stacks
012K, reversing grading and filtration. -/

structure Filtered where
  C : Ab.{0}
  d : C →+ C
  square : ∀ x, d (d x) = 0
  L : ℕ → ℕ → AddSubgroup C
  empty : ∀ n, L n 0 = ⊥
  mono : ∀ n, Monotone (L n)
  bound : ∀ n p, L n p ≤ L n (n+1)

namespace Filtered
variable (K : Filtered)

/-- Cycles for page t+2 before taking any quotient. -/
def reps (t p q : ℕ) : AddSubgroup K.C :=
  K.L (p+q) (p+1) ⊓ (K.L (p+q-1) (p-1-t)).comap K.d

def null (p q : ℕ) (x : K.C) : Prop :=
  ∃ w ∈ K.L (p+q+1) (p+2), x - K.d w ∈ K.L (p+q) p

def cycles (n p : ℕ) : AddSubgroup K.C := K.L n p ⊓ K.d.ker

def bounds (n : ℕ) (x : K.C) : Prop := ∃ w ∈ K.L (n+1) (n+2), K.d w = x

lemma repr {t p q : ℕ} {x : K.C} :
    x ∈ K.reps t p q ↔ x ∈ K.L (p+q) (p+1) ∧ K.d x ∈ K.L (p+q-1) (p-1-t) :=
  Iff.rfl

lemma smaller {s t : ℕ} (h : s ≤ t) (p q : ℕ) : K.reps t p q ≤ K.reps s p q := by
  intro x hx
  exact ⟨hx.1,K.mono _ (show p-1-t ≤ p-1-s by omega) hx.2⟩

lemma permanent {p q : ℕ} {x : K.C} (hx : x ∈ K.L (p+q) (p+1))
    (h : K.d x = 0) (t : ℕ) : x ∈ K.reps t p q :=
  ⟨hx,show K.d x ∈ K.L _ _ from h.symm ▸ zero_mem _⟩

lemma asCycle {n p : ℕ} {x : K.C} (h : x ∈ K.cycles n p) :
    x ∈ K.cycles n (n+1) := ⟨K.bound n p h.1,h.2⟩

def pre (t p q : ℕ) : AddSubgroup K.C :=
  K.L (p+q+1) (p+t+2) ⊓ (K.L (p+q) (p+1)).comap K.d

lemma fromPre {t p q : ℕ} {x : K.C} (hx : x ∈ K.pre t p q) (s : ℕ) :
    K.d x ∈ K.reps s p q := K.permanent hx.2 (K.square x) s

end Filtered

section Images
variable {C G : Type} [AddCommGroup C] [AddCommGroup G]
  {M : AddSubgroup C} {bd : C → Prop} {π : C → G}

lemma Presents.sub (P : Presents (· ∈ M) bd π) {x y} (hx : x ∈ M) (hy : y ∈ M) :
    π (x-y) = π x - π y := by
  have h := P.1 _ _ (M.sub_mem hx hy) hy
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

lemma Presents.zero (P : Presents (· ∈ M) bd π) : π 0 = 0 := by
  simpa using P.sub M.zero_mem M.zero_mem

lemma Presents.eq (P : Presents (· ∈ M) bd π) {x y} (hx : x ∈ M) (hy : y ∈ M) :
    π x = π y ↔ bd (x-y) := by
  rw [← P.2.1 _ (M.sub_mem hx hy),P.sub hx hy,sub_eq_zero]

def subImage (S : AddSubgroup C) (f : C → G)
    (h : ∀ x y, x ∈ S → y ∈ S → f (x-y) = f x - f y) : AddSubgroup G where
  carrier := {a | ∃ x ∈ S, f x = a}
  zero_mem' := ⟨0,S.zero_mem,by simpa using h 0 0 S.zero_mem S.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨x - (0-y), S.sub_mem hx (S.sub_mem S.zero_mem hy),?_⟩
    have h0 : f 0 = 0 := by simpa using h 0 0 S.zero_mem S.zero_mem
    rw [h _ _ hx (S.sub_mem S.zero_mem hy),h _ _ S.zero_mem hy,h0,zero_sub,sub_neg_eq_add]
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨0-x,S.sub_mem S.zero_mem hx,?_⟩
    have h0 : f 0 = 0 := by simpa using h 0 0 S.zero_mem S.zero_mem
    rw [h _ _ S.zero_mem hx,h0,zero_sub]
end Images

/-- Identify only E₂ and ordinary total homology. Subsequent pages,
their differentials and convergence will be constructed below. -/
structure Identification (K : Filtered) where
  E : ℕ → ℕ → Ab.{0}
  H : ℕ → Ab.{0}
  π : ∀ p q, K.C → E p q
  η : ∀ n, K.C → H n
  page : ∀ p q, Presents (· ∈ K.reps 0 p q) (K.null p q) (π p q)
  total : ∀ n, Presents (· ∈ K.cycles n (n+1)) (K.bounds n) (η n)

namespace Identification
variable {K : Filtered} (J : Identification K)

def Z (t p q : ℕ) : AddSubgroup (J.E p q) :=
  subImage (K.reps t p q) (J.π p q) fun _ _ hx hy =>
    (J.page p q).sub (K.smaller (Nat.zero_le t) p q hx) (K.smaller (Nat.zero_le t) p q hy)

def B (t p q : ℕ) : AddSubgroup (J.E p q) :=
  subImage (K.pre t p q) (fun x => J.π p q (K.d x)) fun x y hx hy => by
    rw [map_sub,(J.page p q).sub (K.fromPre hx 0) (K.fromPre hy 0)]

def F (n p : ℕ) : AddSubgroup (J.H n) :=
  subImage (K.cycles n p) (J.η n) fun _ _ hx hy =>
    (J.total n).sub (K.asCycle hx) (K.asCycle hy)

def gr (p q : ℕ) : AddSubgroup (J.E p q × J.H (p+q)) :=
  subImage (K.cycles (p+q) (p+1)) (fun x => (J.π p q x,J.η (p+q) x)) fun _ _ hx hy =>
    Prod.ext ((J.page p q).sub (K.permanent hx.1 hx.2 0) (K.permanent hy.1 hy.2 0))
      ((J.total _).sub (K.asCycle hx) (K.asCycle hy))

lemma start (p q : ℕ) : J.Z 0 p q = ⊤ ∧ J.B 0 p q = ⊥ := by
  constructor
  · exact top_unique fun x _ => (J.page p q).2.2 x
  · apply le_bot_iff.mp
    rintro _ ⟨w,hw,rfl⟩
    exact ((J.page p q).2.1 _ (K.fromPre hw 0)).mpr ⟨w,hw.1,by simp⟩

lemma nested (t p q : ℕ) : J.Z (t+1) p q ≤ J.Z t p q ∧
    J.B t p q ≤ J.B (t+1) p q ∧ J.B t p q ≤ J.Z t p q := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,K.smaller (Nat.le_succ t) p q hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨K.mono _ (show p+t+2 ≤ p+(t+1)+2 by omega) hx.1,hx.2⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨K.d x,K.fromPre hx t,rfl⟩

lemma left (t p q : ℕ) (h : p < t+2) : J.Z (t+1) p q = J.Z t p q := by
  refine le_antisymm (J.nested t p q).1 ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨hx.1,by rw [show p-1-(t+1) = p-1-t by omega]; exact hx.2⟩,rfl⟩

lemma low (t p q : ℕ) (h : q < t+1) : J.B (t+1) p q = J.B t p q := by
  refine le_antisymm ?_ (J.nested t p q).2.1
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨K.mono _ (show p+q+1+1 ≤ p+t+2 by omega) (K.bound _ _ hx.1),hx.2⟩,rfl⟩

lemma lower_zero {p q : ℕ} {x : K.C} (hx : x ∈ K.reps 0 p q)
    (hl : x ∈ K.L (p+q) p) : J.π p q x = 0 := by
  apply ((J.page p q).2.1 _ hx).mpr
  exact ⟨0,zero_mem _,by simpa using hl⟩

section Arrow
variable {t p q a b : ℕ} (h : p = a+t+2) (l : b = q+t+1)

include h l in
lemma shift : K.reps t p q = K.pre (t+1) a b := by
  unfold Filtered.reps Filtered.pre
  rw [show p+q-1 = a+b by omega,show p+q = a+b+1 by omega,
    show p+1 = a+(t+1)+2 by omega,show p-1-t = a+1 by omega]

def arrow (t p q a b : ℕ) (h : p = a+t+2) (l : b = q+t+1) :
    AddSubgroup (J.E p q × J.E a b) :=
  subImage (K.reps t p q) (fun x => (J.π p q x,J.π a b (K.d x))) fun x y hx hy => by
    refine Prod.ext ((J.page p q).sub (K.smaller (Nat.zero_le t) p q hx)
      (K.smaller (Nat.zero_le t) p q hy)) ?_
    rw [shift h l] at hx hy
    change J.π a b (K.d (x-y)) = J.π a b (K.d x) - J.π a b (K.d y)
    rw [map_sub,(J.page a b).sub (K.fromPre hx 0) (K.fromPre hy 0)]

lemma arrow_iff (x : J.E p q) (y : J.E a b) :
    (x,y) ∈ J.arrow t p q a b h l ↔
    ∃ z ∈ K.reps t p q, J.π p q z = x ∧ J.π a b (K.d z) = y := by
  change (∃ z ∈ K.reps t p q, (J.π p q z,J.π a b (K.d z)) = (x,y)) ↔ _
  simp only [Prod.mk.injEq]

lemma kernel (x : J.E p q) :
    (x,0) ∈ J.arrow t p q a b h l ↔ x ∈ J.Z (t+1) p q := by
  rw [J.arrow_iff]
  have n : p+q = a+b+1 := by omega
  have aux (z : K.C) (hz : z ∈ K.reps t p q) : K.d z ∈ K.reps 0 a b := by
    rw [shift h l] at hz
    exact K.fromPre hz 0
  constructor
  · rintro ⟨z,hz,rfl,he⟩
    obtain ⟨w,hw,hd⟩ := ((J.page a b).2.1 _ (aux z hz)).mp he
    have hw' : w ∈ K.L (p+q) p := by
      rw [n]
      exact K.mono _ (show a+2 ≤ p by omega) hw
    have hz' : z-w ∈ K.reps (t+1) p q := by
      rw [K.repr,map_sub,show p+q-1 = a+b by omega,show p-1-(t+1) = a by omega]
      exact ⟨(K.L _ _).sub_mem hz.1 (K.mono _ (Nat.le_succ p) hw'),hd⟩
    have h0 := K.smaller (Nat.zero_le t) p q hz
    have h1 := K.smaller (Nat.zero_le (t+1)) p q hz'
    have hw0 : w ∈ K.reps 0 p q := by simpa using (K.reps 0 p q).sub_mem h0 h1
    refine ⟨z-w,hz',?_⟩
    rw [(J.page p q).sub h0 hw0,J.lower_zero hw0 hw',sub_zero]
  · rintro ⟨z,hz,rfl⟩
    have ht := K.smaller (Nat.le_succ t) p q hz
    refine ⟨z,ht,rfl,J.lower_zero (aux z ht) ?_⟩
    rw [K.repr,show p+q-1 = a+b by omega,show p-1-(t+1) = a by omega] at hz
    exact hz.2

lemma indeterminacy (y : J.E a b) :
    (0,y) ∈ J.arrow t p q a b h l ↔ y ∈ J.B t a b := by
  rw [J.arrow_iff]
  have n : p+q = a+b+1 := by omega
  constructor
  · rintro ⟨z,hz,he,rfl⟩
    obtain ⟨w,_,hw⟩ := ((J.page p q).2.1 _ (K.smaller (Nat.zero_le t) p q hz)).mp he
    rw [shift h l] at hz
    have hd : K.d (z - K.d w) = K.d z := by rw [map_sub,K.square,sub_zero]
    refine ⟨z - K.d w,⟨?_,?_⟩,congrArg (J.π a b) hd⟩
    · rw [← h,← n]; exact hw
    · change K.d (z - K.d w) ∈ K.L (a+b) (a+1)
      rw [hd]; exact hz.2
  · rintro ⟨z,hz,rfl⟩
    have hl : z ∈ K.L (p+q) p := by rw [n,h]; exact hz.1
    have ht : z ∈ K.reps t p q := by
      rw [shift h l]
      exact ⟨K.mono _ (show a+t+2 ≤ a+(t+1)+2 by omega) hz.1,hz.2⟩
    exact ⟨z,ht,J.lower_zero (K.smaller (Nat.zero_le t) p q ht) hl,rfl⟩

lemma graph :
    (∀ x, (∃ y, (x,y) ∈ J.arrow t p q a b h l) ↔ x ∈ J.Z t p q) ∧
    (∀ y, (∃ x, (x,y) ∈ J.arrow t p q a b h l) ↔ y ∈ J.B (t+1) a b) ∧
    (∀ x, (x,0) ∈ J.arrow t p q a b h l ↔ x ∈ J.Z (t+1) p q) ∧
    (∀ y, (0,y) ∈ J.arrow t p q a b h l ↔ y ∈ J.B t a b) := by
  refine ⟨?_,?_,J.kernel h l,J.indeterminacy h l⟩
  · intro x
    simp only [J.arrow_iff]
    constructor
    · rintro ⟨_,z,hz,rfl,_⟩
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,z,hz,rfl,rfl⟩
  · intro y
    simp only [J.arrow_iff,shift h l]
    constructor
    · rintro ⟨_,z,hz,_,rfl⟩
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,z,hz,rfl,rfl⟩
end Arrow

lemma beginF (n : ℕ) : J.F n 0 = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨x,hx,rfl⟩
  have h : x ∈ K.L n 0 := hx.1
  rw [K.empty,AddSubgroup.mem_bot] at h
  subst x
  exact (J.total n).zero

lemma endF (n : ℕ) : J.F n (n+1) = ⊤ :=
  top_unique fun x _ => (J.total n).2.2 x

lemma inc (n p : ℕ) : J.F n p ≤ J.F n (p+1) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨K.mono n (Nat.le_succ p) hx.1,hx.2⟩,rfl⟩

lemma gr_iff {p q : ℕ} {x : J.E p q} {y : J.H (p+q)} :
    (x,y) ∈ J.gr p q ↔
    ∃ z ∈ K.cycles (p+q) (p+1), J.π p q z = x ∧ J.η (p+q) z = y := by
  change (∃ z ∈ K.cycles (p+q) (p+1), (J.π p q z,J.η (p+q) z) = (x,y)) ↔ _
  simp only [Prod.mk.injEq]

lemma limit (p q : ℕ) :
    (∀ x, (∃ y, (x,y) ∈ J.gr p q) ↔ ∀ t, x ∈ J.Z t p q) ∧
    (∀ y, (∃ x, (x,y) ∈ J.gr p q) ↔ y ∈ J.F (p+q) (p+1)) ∧
    (∀ x, (x,0) ∈ J.gr p q ↔ ∃ t, x ∈ J.B t p q) ∧
    (∀ y, (0,y) ∈ J.gr p q ↔ y ∈ J.F (p+q) p) := by
  simp only [J.gr_iff]
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨_,z,hz,rfl,_⟩ t
      exact ⟨z,K.permanent hz.1 hz.2 t,rfl⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := h p
      rw [K.repr,show p-1-p = 0 by omega,K.empty,AddSubgroup.mem_bot] at hz
      exact ⟨_,z,hz,rfl,rfl⟩
  · intro y
    constructor
    · rintro ⟨_,z,hz,_,rfl⟩
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,z,hz,rfl,rfl⟩
  · intro x
    constructor
    · rintro ⟨z,hz,rfl,he⟩
      obtain ⟨w,hw,rfl⟩ := ((J.total _).2.1 z (K.asCycle hz)).mp he
      exact ⟨q,w,⟨hw,hz.1⟩,rfl⟩
    · rintro ⟨t,w,hw,rfl⟩
      have h : K.d w ∈ K.cycles (p+q) (p+1) := ⟨hw.2,K.square _⟩
      exact ⟨K.d w,h,rfl,((J.total _).2.1 _ (K.asCycle h)).mpr
        ⟨w,K.bound _ _ hw.1,rfl⟩⟩
  · intro y
    constructor
    · rintro ⟨z,hz,he,rfl⟩
      obtain ⟨w,hw,hl⟩ := ((J.page p q).2.1 _ (K.permanent hz.1 hz.2 0)).mp he
      have hd : K.d (z-K.d w) = 0 := by
        rw [map_sub,K.square,show K.d z = 0 from hz.2,sub_zero]
      have h : z - K.d w ∈ K.cycles (p+q) p := ⟨hl,hd⟩
      refine ⟨_,h,((J.total _).eq (K.asCycle h) (K.asCycle hz)).mpr ?_⟩
      exact ⟨-w,neg_mem (K.bound _ _ hw),by rw [map_neg,sub_right_comm,sub_self,zero_sub]⟩
    · rintro ⟨z,hz,rfl⟩
      have ha := K.mono (p+q) (Nat.le_succ p) hz.1
      exact ⟨z,⟨ha,hz.2⟩,J.lower_zero (K.permanent ha hz.2 0) hz.1,rfl⟩

/-- A comparison into the shifted base complex is determined on the
associated graded by its value on total cycles of filtration p. -/
def comparison (k : ℕ) (T : ℕ → Ab.{0}) (aug : T 0 ≃+ ℤ)
    (cap : ∀ p, J.H (p+k) →+ T p) (layer : ∀ p, J.E p k →+ T p)
    (row : ∀ q, (∀ x : J.E 0 q, x = 0) → ∀ p, ∀ x : J.E p q, x = 0)
    (coeff : Function.Bijective (layer 0) → ∀ p, Function.Bijective (layer p))
    (compat : ∀ p x, x ∈ K.cycles (p+k) (p+1) →
      layer p (J.π p k x) = cap p (J.η (p+k) x)) : Comparison k where
  E := J.E
  H := J.H
  T := T
  Z := J.Z
  B := J.B
  start := J.start
  nested := J.nested
  left := J.left
  low := J.low
  d := J.arrow
  graph _ _ _ _ _ h l := J.graph h l
  F := J.F
  beginF := J.beginF
  endF := J.endF
  inc := J.inc
  gr := J.gr
  limit := J.limit
  rowZero := row
  aug := aug
  cap := cap
  layer := layer
  coeff := coeff
  filtered := by
    intro p y hy
    obtain ⟨x,hx,hπ,hη⟩ := J.gr_iff.mp (((J.limit p k).2.2.2 y).mpr hy)
    rw [← hη,← compat p x hx,hπ,map_zero]
  agrees := by
    intro p x y h
    obtain ⟨z,hz,rfl,rfl⟩ := J.gr_iff.mp h
    exact compat p z hz
  kills := by
    intro p t x hx
    obtain ⟨z,hz,hπ,hη⟩ := J.gr_iff.mp (((J.limit p k).2.2.1 x).mpr ⟨t,hx⟩)
    change layer p x = 0
    rw [← hπ,compat p z hz,hη,map_zero]

end Identification

namespace Filtered
variable (K : Filtered)

def vertical (p q : ℕ) : AddSubgroup K.C :=
  K.L (p+q) (p+1) ⊓ (K.L (p+q-1) p).comap K.d

def negligible (p q : ℕ) (x : K.C) : Prop :=
  ∃ w ∈ K.L (p+q+1) (p+1), x - K.d w ∈ K.L (p+q) p

lemma vertical_iff {p q : ℕ} {x : K.C} :
    x ∈ K.vertical p q ↔ x ∈ K.L (p+q) (p+1) ∧ K.d x ∈ K.L (p+q-1) p :=
  Iff.rfl

lemma reps_vertical (p q : ℕ) : K.reps 0 p q ≤ K.vertical p q :=
  fun _ hx => ⟨hx.1,K.mono _ (show p-1-0 ≤ p by omega) hx.2⟩

lemma next_column {p q : ℕ} {w : K.C} :
    w ∈ K.vertical (p+1) q ↔ w ∈ K.L (p+q+1) (p+2) ∧ K.d w ∈ K.L (p+q) (p+1) := by
  rw [K.vertical_iff,show p+1+q = p+q+1 by omega,Nat.add_sub_cancel]

lemma lower_boundary {p q : ℕ} {w : K.C} (hw : w ∈ K.vertical (p+1) q) :
    K.d w ∈ K.vertical p q :=
  ⟨(K.next_column.mp hw).2,show K.d (K.d w) ∈ K.L _ _ from (K.square w).symm ▸ zero_mem _⟩

end Filtered

/-- One row of the vertical homology of the filtered complex,
identified with singular chains on Y. -/
structure Row (K : Filtered) (Y G : Type) [TopologicalSpace Y] [AddCommGroup G] (q : ℕ) where
  top : ∀ p : ℕ, K.C → ChainsAt Y G p
  first : ∀ p, Presents (· ∈ K.vertical p q) (K.negligible p q) (top p)
  face : ∀ p w, w ∈ K.vertical (p+1) q → top p (K.d w) = diff (top (p+1) w)

namespace Row
variable {K : Filtered} {Y G : Type} [TopologicalSpace Y] [AddCommGroup G] {q p : ℕ}
  (R : Row K Y G q)

lemma lower {x : K.C} (h : x ∈ K.vertical p q) (hx : x ∈ K.L (p+q) p) :
    R.top p x = 0 :=
  ((R.first _).2.1 x h).mpr ⟨0,zero_mem _,by simpa using hx⟩

lemma closed {x : K.C} (hx : x ∈ K.reps 0 p q) : cyc (R.top p x) := by
  cases p with
  | zero => trivial
  | succ p =>
    have h := K.reps_vertical _ _ hx
    change diff (R.top (p+1) x) = 0
    rw [← R.face p x h]
    apply R.lower (K.lower_boundary h)
    rw [K.repr,show p+1+q-1 = p+q by omega,Nat.add_sub_cancel,Nat.sub_zero] at hx
    exact hx.2

/-- A horizontal cycle can be lifted by correcting a representative
one column down. -/
lemma lift_cycle (z : ChainsAt Y G p) (hz : cyc z) :
    ∃ x ∈ K.reps 0 p q, R.top p x = z := by
  obtain ⟨x,hx,rfl⟩ := (R.first p).2.2 z
  cases p with
  | zero => exact ⟨x,hx,rfl⟩
  | succ p =>
    change diff (R.top (p+1) x) = 0 at hz
    rw [← R.face _ _ hx] at hz
    obtain ⟨w,hw,hd⟩ := ((R.first p).2.1 _ (K.lower_boundary hx)).mp hz
    have hw' : w ∈ K.vertical (p+1) q := by
      apply K.next_column.mpr
      refine ⟨K.mono _ (Nat.le_succ _) hw,?_⟩
      have h := (K.L (p+q) (p+1)).sub_mem (K.next_column.mp hx).2
        (K.mono _ (Nat.le_succ p) hd)
      simpa using h
    have hr : x-w ∈ K.reps 0 (p+1) q := by
      rw [K.repr,map_sub,show p+1+q-1 = p+q by omega,Nat.add_sub_cancel,Nat.sub_zero]
      exact ⟨((K.vertical _ _).sub_mem hx hw').1,hd⟩
    refine ⟨x-w,hr,?_⟩
    rw [(R.first _).sub hx hw',R.lower hw' (by rw [show p+1+q = p+q+1 by omega]; exact hw),
      sub_zero]

lemma isBoundary {x : K.C} (hx : x ∈ K.reps 0 p q) :
    bnd (R.top p x) ↔ K.null p q x := by
  have hv := K.reps_vertical _ _ hx
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,hw,rfl⟩ := (R.first (p+1)).2.2 y
    rw [← R.face _ _ hw] at hy
    obtain ⟨u,hu,he⟩ := ((R.first p).eq hv (K.lower_boundary hw)).mp hy.symm
    refine ⟨w+u,add_mem (K.next_column.mp hw).1 (K.mono _ (Nat.le_succ _) hu),?_⟩
    rw [map_add,← sub_sub]
    exact he
  · rintro ⟨w,hw,he⟩
    have hw' : w ∈ K.vertical (p+1) q := by
      apply K.next_column.mpr
      refine ⟨hw,?_⟩
      simpa using (K.L (p+q) (p+1)).sub_mem hx.1 (K.mono _ (Nat.le_succ p) he)
    refine ⟨R.top (p+1) w,?_⟩
    rw [← R.face _ _ hw']
    exact (((R.first p).eq hv (K.lower_boundary hw')).mpr
      ⟨0,zero_mem _,by simpa using he⟩).symm

theorem second {H : Type} [AddCommGroup H] (π : ChainsAt Y G p → H)
    (hπ : Presents cyc bnd π) :
    Presents (· ∈ K.reps 0 p q) (K.null p q) (fun x => π (R.top p x)) := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx hy
    dsimp only
    rw [(R.first _).1 x y (K.reps_vertical _ _ hx) (K.reps_vertical _ _ hy)]
    exact hπ.1 _ _ (R.closed hx) (R.closed hy)
  · intro x hx
    exact (hπ.2.1 _ (R.closed hx)).trans (R.isBoundary hx)
  · intro a
    obtain ⟨z,hz,rfl⟩ := hπ.2.2 a
    obtain ⟨x,hx,rfl⟩ := R.lift_cycle z hz
    exact ⟨x,hx,rfl⟩

end Row

namespace Relative
open FlagComparison
variable {L : System.{0,0} N} {A : Set N} {n : ℕ}

def small (L : System.{0,0} N) (A : Set N) (n : ℕ) : AddSubgroup (Cn L n) where
  carrier := {x | onSet L A x}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy s hs
    rw [DFinsupp.add_apply,hx s hs,hy s hs,add_zero]
  neg_mem' := by
    intro x hx s hs
    rw [DFinsupp.neg_apply,hx s hs,neg_zero]

def cycles (L : System.{0,0} N) (A : Set N) : ∀ n, AddSubgroup (Cn L n)
  | 0 => ⊤
  | n+1 => (small L A n).comap (d L n).toAddMonoidHom

lemma mem_cycles {x : Cn L n} : x ∈ cycles L A n ↔ cycle L A x := by
  cases n <;> exact Iff.rfl

lemma small_cycles : small L A n ≤ cycles L A n := by
  cases n with
  | zero => exact le_top
  | succ n => exact fun _ hx => onSet_boundary hx

def boundaries (L : System.{0,0} N) (A : Set N) (n : ℕ) : AddSubgroup (Cn L n) :=
  small L A n ⊔ (d L n).toAddMonoidHom.range

lemma mem_boundaries {x : Cn L n} : x ∈ boundaries L A n ↔ bounds L A x := by
  rw [boundaries,AddSubgroup.mem_sup]
  constructor
  · rintro ⟨z,hz,_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,by change onSet L A (z + d L n w - d L n w); rw [add_sub_cancel_right]; exact hz⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,hw,_,⟨w,rfl⟩,sub_add_cancel _ _⟩

lemma small_bounds {x : Cn L n} (hx : onSet L A x) : bounds L A x :=
  ⟨0,by simpa using hx⟩

lemma congruent {G : Type} [AddCommGroup G] {π : Cn L n → G}
    (P : Presents (cycle L A) (bounds L A) π) {x y : Cn L n}
    (hy : cycle L A y) (e : onSet L A (x-y)) : cycle L A x ∧ π x = π y := by
  have hc : cycle L A (x-y) := mem_cycles.mp (small_cycles e)
  have h := P.1 _ _ hc hy
  rw [sub_add_cancel,(P.2.1 _ hc).mpr (small_bounds e),zero_add] at h
  have hh := (cycles L A n).add_mem (mem_cycles.mpr hc) (mem_cycles.mpr hy)
  rw [sub_add_cancel] at hh
  exact ⟨mem_cycles.mp hh,h⟩

end Relative

/-- An augmented horizontal resolution of relative singular chains.
R n i is the sum of rows of vertical degree less than i. The lifting
condition is exactness on each horizontal row, including the augmentation
at its last place. -/
structure Resolution (K : Filtered) (L : System.{0,0} N) (A : Set N) where
  ε : ∀ n, K.C →+ Cn L n
  onto : ∀ n z, ∃ x ∈ K.L n (n+1), onSet L A (ε n x - z)
  chain : ∀ n x, x ∈ K.L (n+1) (n+2) → onSet L A (ε n (K.d x) - d L n (ε (n+1) x))
  degree : ∀ n x, x ∈ K.L (n+1) (n+2) → K.d x ∈ K.L n (n+1)
  ground : ∀ x ∈ K.L 0 1, K.d x = 0
  R : ℕ → ℕ → AddSubgroup K.C
  empty : ∀ n, R n 0 = ⊥
  full : ∀ n, R n (n+1) = K.L n (n+1)
  fill : ∀ n i, i ≤ n → ∀ x ∈ R n (i+1), K.d x ∈ R (n-1) i →
    onSet L A (ε n x) → ∃ w ∈ K.L (n+1) (n+2), onSet L A (ε (n+1) w) ∧
      x - K.d w ∈ R n i

namespace Resolution
open FlagComparison
variable {K : Filtered} {L : System.{0,0} N} {A : Set N} (D : Resolution K L A) {n : ℕ}

/-- Remove the highest remaining row until the cycle is zero. -/
lemma kernel {x : K.C} (hx : x ∈ K.cycles n (n+1)) (he : onSet L A (D.ε n x)) :
    ∃ w ∈ K.L (n+1) (n+2), onSet L A (D.ε (n+1) w) ∧ K.d w = x := by
  suffices ∀ j, j ≤ n+1 → ∀ z ∈ D.R n j, K.d z = 0 → onSet L A (D.ε n z) →
      ∃ w ∈ K.L (n+1) (n+2), onSet L A (D.ε (n+1) w) ∧ K.d w = z from
    this _ le_rfl x (by rw [D.full]; exact hx.1) hx.2 he
  intro j
  induction j with
  | zero =>
    intro _ z hz _ _
    rw [D.empty,AddSubgroup.mem_bot] at hz
    subst z
    exact ⟨0,zero_mem _,by rw [map_zero]; exact (Relative.small _ _ _).zero_mem,map_zero _⟩
  | succ i ih =>
    intro hi z hz hd ha
    obtain ⟨w,hw,hw0,hl⟩ := D.fill n i (by omega) z hz (by rw [hd]; exact zero_mem _) ha
    have h0 : onSet L A (D.ε n (K.d w)) := by
      have h1 := D.chain n w hw
      have h2 := onSet_boundary hw0
      change _ ∈ Relative.small L A n
      simpa using (Relative.small L A n).add_mem h1 h2
    obtain ⟨v,hv,hv0,hv'⟩ := ih (by omega) _ hl
      (by rw [map_sub,K.square,hd,sub_zero]) (by rw [map_sub]; exact onSet_sub ha h0)
    exact ⟨v+w,add_mem hv hw,by rw [map_add]; exact (Relative.small _ _ _).add_mem hv0 hw0,
      by rw [map_add,hv',sub_add_cancel]⟩

lemma liftCycle (z : Cn L n) (hz : cycle L A z) :
    ∃ x ∈ K.cycles n (n+1), onSet L A (D.ε n x-z) := by
  obtain ⟨x,hx,he⟩ := D.onto n z
  cases n with
  | zero => exact ⟨x,⟨hx,D.ground _ hx⟩,he⟩
  | succ n =>
    have hd := D.chain n x hx
    have hb := onSet_boundary he
    rw [map_sub] at hb
    have h0 : onSet L A (D.ε n (K.d x)) := by
      have h1 := (Relative.small L A n).add_mem hb hz
      rw [sub_add_cancel] at h1
      change _ ∈ Relative.small L A n
      simpa using (Relative.small L A n).add_mem hd h1
    obtain ⟨w,hw,hw0,hw'⟩ := D.kernel (n := n) (x := K.d x)
      ⟨D.degree n x hx,K.square _⟩ h0
    refine ⟨x-w,⟨(K.L _ _).sub_mem hx hw,show K.d (x-w) = 0 by rw [map_sub,hw',sub_self]⟩,?_⟩
    rw [map_sub,sub_right_comm]
    exact onSet_sub he hw0

lemma closed {x : K.C} (hx : x ∈ K.cycles n (n+1)) : cycle L A (D.ε n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    have h := D.chain n _ hx.1
    rw [show K.d x = 0 from hx.2,map_zero,zero_sub] at h
    change d L n (D.ε (n+1) x) ∈ Relative.small L A n
    exact neg_mem_iff.mp h

lemma exact_iff {x : K.C} (hx : x ∈ K.cycles n (n+1)) :
    bounds L A (D.ε n x) ↔ K.bounds n x := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨w,hw,he⟩ := D.onto _ z
    have hb := onSet_boundary he
    rw [map_sub] at hb
    have ha := onSet_sub (onSet_sub hz hb) (D.chain n w hw)
    have h0 : onSet L A (D.ε n (x - K.d w)) := by
      rw [map_sub]
      convert ha using 1
      abel
    obtain ⟨v,hv,_,hd⟩ := D.kernel (n := n) (x := x-K.d w)
      ⟨(K.L _ _).sub_mem hx.1 (D.degree _ _ hw),show K.d (x-K.d w) = 0 by
        rw [map_sub,K.square,show K.d x = 0 from hx.2,sub_zero]⟩ h0
    exact ⟨v+w,add_mem hv hw,by rw [map_add,hd,sub_add_cancel]⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,D.chain n _ hw⟩

lemma presents {G : Type} [AddCommGroup G] {π : Cn L n → G}
    (P : Presents (cycle L A) (bounds L A) π) :
    Presents (· ∈ K.cycles n (n+1)) (K.bounds n) (fun x => π (D.ε n x)) := by
  refine ⟨?_,fun x hx => (P.2.1 _ (D.closed hx)).trans (D.exact_iff hx),?_⟩
  · intro x y hx hy
    dsimp only
    rw [map_add]
    exact P.1 _ _ (D.closed hx) (D.closed hy)
  · intro g
    obtain ⟨z,hz,rfl⟩ := P.2.2 g
    obtain ⟨x,hx,he⟩ := D.liftCycle z hz
    exact ⟨x,hx,(Relative.congruent P hz he).2⟩

end Resolution

section Presentations
open Classical
variable {C G T : Type} [AddCommGroup C] [AddCommGroup G] [AddCommGroup T]

lemma presentsQuotient (M B : AddSubgroup C) :
    ∃ (H : Ab.{0}) (π : C → H), Presents (· ∈ M) (· ∈ B) π := by
  let N := B.comap M.subtype
  let π (x : C) : M ⧸ N := if h : x ∈ M then QuotientAddGroup.mk (⟨x,h⟩ : M) else 0
  have he (x : C) (h : x ∈ M) : π x = QuotientAddGroup.mk (⟨x,h⟩ : M) := dite_eq_left h
  refine ⟨AddCommGrpCat.of (M ⧸ N),π,?_,?_,?_⟩
  · intro x y hx hy
    rw [he _ (M.add_mem hx hy),he _ hx,he _ hy]
    rfl
  · intro x hx
    rw [he _ hx]
    exact QuotientAddGroup.eq_zero_iff _
  · intro z
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (s := N) (show M ⧸ N from z)
    exact ⟨x.val,x.property,(he x.val x.property).trans hx⟩

lemma Presents.descend {M : AddSubgroup C} {bd : C → Prop} {π : C → G}
    (P : Presents (· ∈ M) bd π) (f : C → T)
    (ha : ∀ x y, x ∈ M → y ∈ M → f (x+y) = f x + f y)
    (hb : ∀ x, x ∈ M → bd x → f x = 0) :
    ∃ u : G →+ T, ∀ x ∈ M, u (π x) = f x := by
  choose r hr he using P.2.2
  have h (x : C) (hx : x ∈ M) : f (r (π x)) = f x := by
    have hs := M.sub_mem (hr (π x)) hx
    have hz := hb _ hs (((P.eq (hr _) hx)).mp (he _))
    have a := ha _ _ hs hx
    rwa [sub_add_cancel,hz,zero_add] at a
  refine ⟨⟨⟨fun z => f (r z),?_⟩,?_⟩,h⟩
  · exact hb _ (hr 0) ((P.2.1 _ (hr 0)).mp (he 0))
  · intro x y
    have hh := h _ (M.add_mem (hr x) (hr y))
    rw [P.1 _ _ (hr x) (hr y),he,he,ha _ _ (hr x) (hr y)] at hh
    exact hh

lemma Relative.presentation (L : System.{0,0} N) (A : Set N) (n : ℕ) :
    ∃ (H : Ab.{0}) (π : Cn L n → H), Presents (cycle L A) (bounds L A) π := by
  obtain ⟨H,π,hπ⟩ := presentsQuotient (Relative.cycles L A n) (Relative.boundaries L A n)
  exact ⟨H,π,by simpa only [Relative.mem_cycles,Relative.mem_boundaries] using hπ⟩
end Presentations

namespace Coefficients
open P202Specs.SingularChains P202.SingularChains
variable {G : Type} [AddCommGroup G] {p : ℕ}

abbrev linear (X G : Type) [TopologicalSpace X] [AddCommGroup G] (n : ℕ) :
    ChainsAt X G (n+1) →ₗ[ℤ] ChainsAt X G n := boundary ℤ G (TopCat.of X) n

lemma linear_single (s : S X (p+1)) (m : G) :
    linear X G p (Finsupp.single s m) =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • Finsupp.single (face i s) m :=
  boundary_single ℤ G (TopCat.of X) p s m

lemma diff_eq (z : ChainsAt X G (p+1)) : diff z = linear X G p z := by
  conv => rhs; arg 2; rw [← Finsupp.sum_single z]
  rw [Finsupp.sum,map_sum]
  exact Finset.sum_congr rfl fun s _ => (linear_single _ _).symm

def cyclesAt (X G : Type) [TopologicalSpace X] [AddCommGroup G] :
    ∀ n, AddSubgroup (ChainsAt X G n)
  | 0 => ⊤
  | n+1 => (linear X G n).toAddMonoidHom.ker

lemma mem_cyc {z : ChainsAt X G p} : z ∈ cyclesAt X G p ↔ cyc z := by
  cases p with
  | zero => exact Iff.rfl
  | succ p => rw [cyc,diff_eq]; exact Iff.rfl

lemma mem_bnd {z : ChainsAt X G p} :
    z ∈ (linear X G p).toAddMonoidHom.range ↔ bnd z := by
  simp only [bnd,diff_eq]
  exact Iff.rfl

lemma presentation (X G : Type) [TopologicalSpace X] [AddCommGroup G] (p : ℕ) :
    ∃ (H : Ab.{0}) (π : ChainsAt X G p → H), Presents cyc bnd π := by
  obtain ⟨H,π,hπ⟩ := presentsQuotient (cyclesAt X G p) (linear X G p).toAddMonoidHom.range
  exact ⟨H,π,by simpa only [mem_cyc,mem_bnd] using hπ⟩

lemma edge [PathConnectedSpace X] (s t : S X 0) :
    ∃ v : S X 1, face 0 v = s ∧ face 1 v = t := by
  let γ := PathConnectedSpace.somePath (pt t) (pt s)
  let v := (simplexEquiv (TopCat.of X) 1).symm
    (γ.toContinuousMap.comp ⟨_,Convexity.StdSimplex.homeomorphI.continuous⟩)
  refine ⟨v,?_,?_⟩
  · apply (simplexEquiv (TopCat.of X) 0).injective
    rw [simplexEquiv_face,show simplexEquiv (TopCat.of X) 1 v = _ from
      (simplexEquiv (TopCat.of X) 1).apply_symm_apply _]
    ext x
    rw [FlagComparison.zero_unique x,ContinuousMap.comp_apply,base,faceInclusion_vertex]
    change γ (Convexity.StdSimplex.homeomorphI (.single 1)) = pt s
    rw [Convexity.StdSimplex.homeomorphI_single_one,γ.target]
  · apply (simplexEquiv (TopCat.of X) 0).injective
    rw [simplexEquiv_face,show simplexEquiv (TopCat.of X) 1 v = _ from
      (simplexEquiv (TopCat.of X) 1).apply_symm_apply _]
    ext x
    rw [FlagComparison.zero_unique x,ContinuousMap.comp_apply,base,faceInclusion_vertex]
    change γ (Convexity.StdSimplex.homeomorphI (.single 0)) = pt t
    rw [Convexity.StdSimplex.homeomorphI_single_zero,γ.source]

abbrev sum0 (X G : Type) [TopologicalSpace X] [AddCommGroup G] :
    ChainsAt X G 0 →ₗ[ℤ] G := sumCoefficients ℤ G _

lemma sum0_single (s : S X 0) (m : G) : sum0 X G (Finsupp.single s m) = m := by
  rw [sum0,sumCoefficients,Finsupp.lsum_single]; rfl

lemma sum0_boundary (z : ChainsAt X G 1) : sum0 X G (linear X G 0 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single s m => simp [linear_single,Fin.sum_univ_two,sum0_single]

lemma augmentation [PathConnectedSpace X] : Presents cyc bnd (sum0 X G) := by
  let s : S X 0 := (simplexEquiv (TopCat.of X) 0).symm (.const _ (Classical.arbitrary X))
  refine ⟨fun x y _ _ => map_add _ _ _,?_,fun g => ⟨_,trivial,sum0_single s g⟩⟩
  intro z _
  rw [← mem_bnd]
  constructor
  · have h : z - Finsupp.single s (sum0 X G z) ∈ (linear X G 0).toAddMonoidHom.range := by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add,Finsupp.single_add,add_sub_add_comm]
        exact add_mem (hx trivial) (hy trivial)
      | single t m =>
        obtain ⟨v,hv,hw⟩ := edge t s
        refine ⟨Finsupp.single v m,?_⟩
        change linear X G 0 (Finsupp.single v m) = _
        simp [linear_single,Fin.sum_univ_two,hv,hw,sum0_single,sub_eq_add_neg]
    intro hz
    simpa [hz] using h
  · rintro ⟨w,rfl⟩
    exact sum0_boundary w

end Coefficients

namespace Coefficients
variable {G : Type} [AddCommGroup G] {p : ℕ}

def groups (X G : Type) [TopologicalSpace X] [PathConnectedSpace X] [AddCommGroup G] :
    (p : ℕ) → Σ H : Ab.{0}, {π : ChainsAt X G p → H // Presents cyc bnd π}
  | 0 => ⟨AddCommGrpCat.of G,sum0 X G,augmentation⟩
  | p+1 => ⟨(presentation X G (p+1)).choose,
      (presentation X G (p+1)).choose_spec.choose,
      (presentation X G (p+1)).choose_spec.choose_spec⟩

abbrev H (X G : Type) [TopologicalSpace X] [PathConnectedSpace X] [AddCommGroup G] (p : ℕ) :=
  (groups X G p).1

abbrev cls (X G : Type) [TopologicalSpace X] [PathConnectedSpace X] [AddCommGroup G] (p : ℕ) :=
  (groups X G p).2.val

lemma classes [PathConnectedSpace X] :
    Presents cyc bnd (cls X G p) := (groups X G p).2.property

lemma integral [PathConnectedSpace X] (p : ℕ) :
    Presents (relCycle (∅ : Set X)) (relZero ∅) (cls X ℤ p) := by
  have h : ∀ z : ZChain X p, changeCoeff (AddEquiv.refl ℤ) X p z = z := by
    intro z; ext; rfl
  have hc (z : ZChain X p) : relCycle ∅ z ↔ cyc z := by
    simpa only [h] using cycles (AddEquiv.refl ℤ) z
  have hb (z : ZChain X p) : relZero ∅ z ↔ bnd z := by
    simpa only [h] using boundaries (AddEquiv.refl ℤ) z
  unfold Presents
  simp only [hc,hb]
  exact classes

def applyCoeff (u : G →+ ℤ) (X : Type) [TopologicalSpace X] (p : ℕ) :
    ChainsAt X G p →+ ZChain X p := Finsupp.mapRange.addMonoidHom u

lemma apply_single (u : G →+ ℤ) (s : S X p) (m : G) :
    applyCoeff u X p (Finsupp.single s m) = Finsupp.single s (u m) :=
  Finsupp.mapRange_single (hf := map_zero u)

lemma apply_formula (u : G →+ ℤ) (z : ChainsAt X G p) :
    applyCoeff u X p z = z.sum (fun s m => Finsupp.single s (u m)) := by
  conv => lhs; arg 2; rw [← Finsupp.sum_single z]
  rw [Finsupp.sum,map_sum]
  exact Finset.sum_congr rfl fun s _ => apply_single u _ _

lemma natural (u : G →+ ℤ) (z : ChainsAt X G (p+1)) :
    applyCoeff u X p (linear X G p z) = linear X ℤ p (applyCoeff u X _ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single s m => simp only [linear_single,apply_single,map_sum,map_zsmul]

lemma induced [PathConnectedSpace X] (u : G →+ ℤ) (p : ℕ) :
    ∃ l : H X G p →+ H X ℤ p, ∀ z, cyc z →
      l (cls X G p z) = cls X ℤ p (applyCoeff u X p z) := by
  have h : Presents (· ∈ cyclesAt X G p) bnd (cls X G p) := by
    simpa only [Presents,mem_cyc] using (classes (X := X) (G := G) (p := p))
  have hc {z : ChainsAt X G p} (hz : z ∈ cyclesAt X G p) : cyc (applyCoeff u X p z) := by
    cases p with
    | zero => trivial
    | succ p =>
      change linear X G p z = 0 at hz
      rw [cyc,diff_eq,← natural,hz,map_zero]
  have hh := h.descend (fun z => cls X ℤ p (applyCoeff u X p z)) (by
    intro x y hx hy
    rw [map_add]
    exact classes.1 _ _ (hc hx) (hc hy)) (by
      rintro x hx ⟨w,rfl⟩
      exact (classes.2.1 _ (hc hx)).mpr
        ⟨applyCoeff u X _ w,by rw [diff_eq,diff_eq,natural]⟩)
  obtain ⟨l,hl⟩ := hh
  exact ⟨l,fun z hz => hl z (mem_cyc.mpr hz)⟩

def signed (u : G →+ ℤ) (n : ℕ) := (sign n).toAddMonoidHom.comp u

lemma layers [PathConnectedSpace X] (u : G →+ ℤ) (k : ℕ) :
    ∃ l : ∀ p, H X G p →+ H X ℤ p,
      (∀ m : G, l 0 m = u m) ∧
      (∀ p z, cyc z → l p (cls X G p z) =
        cls X ℤ p (z.sum fun s m => Finsupp.single s ((-1 : ℤ)^(p*k) * u m))) ∧
      (Function.Bijective (l 0) → ∀ p, Function.Bijective (l p)) := by
  choose l hl using fun p => induced (X := X) (signed u (p*k)) p
  have hz (m : G) : l 0 m = u m := by
    let s : S X 0 := (P202Specs.SingularChains.simplexEquiv (TopCat.of X) 0).symm
      (.const _ (Classical.arbitrary X))
    have e := hl 0 (Finsupp.single s m) trivial
    rw [apply_single] at e
    change l 0 (sum0 X G (Finsupp.single s m)) =
      sum0 X ℤ (Finsupp.single s (signed u (0*k) m)) at e
    rw [sum0_single,sum0_single] at e
    change l 0 m = ((-1 : ℤ)^(0*k)) * u m at e
    simpa using e
  have hf (p : ℕ) (z : ChainsAt X G p) (c : cyc z) :
      l p (cls X G p z) = cls X ℤ p (z.sum fun s m =>
        Finsupp.single s ((-1 : ℤ)^(p*k) * u m)) := by
    rw [hl p z c,apply_formula]
    rfl
  refine ⟨l,hz,hf,?_⟩
  intro h p
  have hu : Function.Bijective u := by
    have e : (fun x : G => (l 0 x : ℤ)) = u := funext hz
    rw [← e]
    exact h
  exact layerIso (AddEquiv.ofBijective u hu) (p*k) _ _ classes (integral p) (l p) (hf p)
end Coefficients

namespace Regular
open P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open private IndexGeometry.TOP08.ThickCap.Cover.classes from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThickCap
variable [LocallyPathConnectedSpace X] (b : X) (hs : SemilocallySimplyConnected X)
  [PathConnectedSpace (Total b)]

abbrev target (n : ℕ) (z : Cn (regular b) n) :=
  Coefficients.cls (Total b) ℤ n (liftChains b n hs z)

lemma target_presents (n : ℕ) :
    Presents (cycle (regular b) ∅) (bounds (regular b) ∅) (target b hs n) := by
  have h := IndexGeometry.TOP08.ThickCap.Cover.classes (F := regular b) ∅ (∅ : Set (Total b))
    (fun i => liftChains b i hs) (fun _ => lift_d hs) (fun _ => lift_support hs (∅ : Set X)) n
  have P := Coefficients.integral (X := Total b) n
  refine ⟨?_,fun x hx => (P.2.1 _ ((h x).1.mp hx)).trans (h x).2.symm,?_⟩
  · intro x y hx hy
    unfold target
    rw [map_add]
    exact P.1 _ _ ((h x).1.mp hx) ((h y).1.mp hy)
  · intro y
    obtain ⟨z,hz,rfl⟩ := P.2.2 y
    obtain ⟨x,rfl⟩ := (liftChains b n hs).surjective z
    exact ⟨x,(h x).1.mpr hz,rfl⟩

open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000 in
lemma target_zero (z : Cn (regular b) 0) : target b hs 0 z = Edge.aug b z := by
  change Coefficients.sum0 (Total b) ℤ (liftChains b 0 hs z) = _
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | of s x =>
    change PathClass b (pt s) →₀ ℤ at x
    change Coefficients.sum0 (Total b) ℤ (liftChains b 0 hs (incl (regular b) s x)) = Edge.aug b (incl (regular b) s x)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single a m => rw [lift_single hs,Coefficients.sum0_single,Edge.aug_single]

end Regular

open P202Specs.Topology JointTopology.Homotopy.HCover.Spec

lemma cap_descend {f : C(N,X)} {A : Set N} {b : X} {U : Co (integers N) k}
    {H T : Type} [AddCommGroup H] [AddCommGroup T] {p : ℕ}
    {π : Cn (pull f (regular b)) (p+k) → H} {ρ : Cn (regular b) p → T}
    (P : Presents (cycle (pull f (regular b)) A) (bounds (pull f (regular b)) A) π)
    (Q : Presents (cycle (regular b) ∅) (bounds (regular b) ∅) ρ)
    (h : shiftedIso f A U (regular b)) :
    ∃ c : H →+ T, ∀ z, cycle (pull f (regular b)) A z →
      c (π z) = ρ (project f (regular b) (Nat.add_comm k p) U z) := by
  have hπ : Presents (· ∈ Relative.cycles (pull f (regular b)) A (p+k))
      (bounds (pull f (regular b)) A) π := by simpa only [Presents,Relative.mem_cycles] using P
  have h' := (h.1 _ _ (Nat.add_comm k p)).1
  obtain ⟨c,hc⟩ := hπ.descend (fun z => ρ (project f (regular b) (Nat.add_comm k p) U z)) (by
    intro x y hx hy
    rw [map_add]
    exact Q.1 _ _ (h' x (Relative.mem_cycles.mp hx)).1 (h' y (Relative.mem_cycles.mp hy)).1)
    (by
      intro x hx he
      obtain ⟨hy,hb⟩ := h' x (Relative.mem_cycles.mp hx)
      exact (Q.2.1 _ hy).mpr (hb.mpr he))
  exact ⟨c,fun x hx => hc _ (Relative.mem_cycles.mpr hx)⟩

/-- Input at the level of horizontal and vertical chains. No higher
pages, convergence, collapse or cap isomorphism on fibre groups are
part of these data. -/
structure Model {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (f : C(N,X)) (A : Set N) (b : X)
    [PathConnectedSpace (Total b)] (hs : SemilocallySimplyConnected X)
    {k : ℕ} (U : Co (integers N) k) (j : C(Disk f A b,Fibre f b)) where
  K : Filtered
  resolution : Resolution K (pull f (regular b)) A
  G : ℕ → Ab.{0}
  fibre : ∀ q, ZChain (Disk f A b) q → G q
  pair : ∀ q, Presents (relCycle (rim (BoundaryFibre f A b)))
    (relZero (rim (BoundaryFibre f A b))) (fibre q)
  red : ∀ q, ZChain (BoundaryFibre f A b) q → G (q+1)
  suspension : ∀ q, Presents reduced (relZero ∅) (red q)
  row : ∀ q, Row K (Total b) (G q) q
  edge : ∀ q z, relCycle (rim (BoundaryFibre f A b)) z →
    ∃ x ∈ K.cycles (0+q) 1,
      Coefficients.sum0 (Total b) (G q) ((row q).top 0 x) = fibre q z ∧
      onSet (pull f (regular b)) A (resolution.ε (0+q) x -
        includeChain f A b j (cast (congrArg (ZChain (Disk f A b)) (Nat.zero_add q).symm) z))
  value : G k →+ ℤ
  cap : ∀ p x, x ∈ K.cycles (p+k) (p+1) →
    Coefficients.cls (Total b) ℤ p (((row k).top p x).sum fun s m =>
      Finsupp.single s ((-1 : ℤ)^(p*k) * value m)) =
    Regular.target b hs p
      (project f (regular b) (Nat.add_comm k p) U (resolution.ε (p+k) x))


section Assemble
variable [LocallyPathConnectedSpace X] {f : C(N,X)} {A : Set N} {b : X}
    [PathConnectedSpace (Total b)] {hs : SemilocallySimplyConnected X}
    {U : Co (integers N) k} {j : C(Disk f A b,Fibre f b)}

omit [LocallyPathConnectedSpace X] [PathConnectedSpace (Total b)] in
lemma edge_cycle_cast (hj : Extends f A b j) {q n : ℕ} (e : q = n)
    (z : ZChain (Disk f A b) q) (hz : relCycle (rim (BoundaryFibre f A b)) z) :
    cycle (pull f (regular b)) A (includeChain f A b j
      (cast (congrArg (ZChain (Disk f A b)) e) z)) := by
  subst n
  exact Edge.includeCycle j hj z hz

omit [LocallyPathConnectedSpace X] [PathConnectedSpace (Total b)] in
lemma evaluate_cast (U : Co (integers N) k) {n : ℕ} (e : k = n) (e' : k+0=n)
    (z : ZChain (Disk f A b) k) :
    Edge.aug b (project f (regular b) e' U (includeChain f A b j
      (cast (congrArg (ZChain (Disk f A b)) e) z))) = fibreValue f A b U j z := by
  subst n
  exact Edge.evaluate j U z

set_option maxHeartbeats 2400000 in
theorem Model.realize (M : Model f A b hs U j) (hj : Extends f A b j)
    (h : shiftedIso f A U (regular b)) :
    ∃ S, Nonempty (Realizes f A b U j S) := by
  choose H η hη using Relative.presentation (pull f (regular b)) A
  let Y := Total b
  let J : Identification M.K :=
    { E := fun p q => Coefficients.H Y (M.G q) p
      H := H
      π := fun p q x => Coefficients.cls Y (M.G q) p ((M.row q).top p x)
      η := fun n x => η n (M.resolution.ε n x)
      page := fun p q => (M.row q).second _ Coefficients.classes
      total := fun n => M.resolution.presents (hη n) }
  choose c hc using fun p => cap_descend (hη (p+k)) (Regular.target_presents b hs p) h
  obtain ⟨l,h0,hprod,hcoeff⟩ := Coefficients.layers (X := Y) M.value k
  have compat (p : ℕ) (x : M.K.C) (hx : x ∈ M.K.cycles (p+k) (p+1)) :
      l p (J.π p k x) = c p (J.η (p+k) x) := by
    have hv := (M.row k).closed (M.K.permanent (p := p) (q := k) hx.1 hx.2 0)
    exact (hprod p _ hv).trans ((M.cap p x hx).trans
      (hc p _ (M.resolution.closed (M.K.asCycle hx))).symm)
  have rz : ∀ q, (∀ x : J.E 0 q, x = 0) → ∀ p, ∀ x : J.E p q, x = 0 :=
    fun q hq p => Coefficients.trivialRow (Coefficients.cls Y (M.G q) p) Coefficients.classes hq
  let S := J.comparison k (Coefficients.H Y ℤ) (AddEquiv.refl ℤ) c l rz hcoeff compat
  have edge (q : ℕ) (z : ZChain (Disk f A b) q)
      (hz : relCycle (rim (BoundaryFibre f A b)) z) :
      (M.fibre q z, η (0+q) (includeChain f A b j
        (cast (congrArg (ZChain (Disk f A b)) (Nat.zero_add q).symm) z))) ∈ J.gr 0 q := by
    obtain ⟨x,hx,he,ha⟩ := M.edge q z hz
    exact J.gr_iff.mpr ⟨x,hx,he,(Relative.congruent (hη _)
      (edge_cycle_cast hj (Nat.zero_add q).symm z hz) ha).2⟩
  refine ⟨S,⟨{
    fibre := M.fibre
    pair := M.pair
    red := M.red
    suspension := M.suspension
    total := η
    abuts := hη
    target := Regular.target b hs
    shifted := Regular.target_presents b hs
    base := Coefficients.cls Y ℤ
    upstairs := Coefficients.integral
    augmentation := ?_
    second := fun p q => Coefficients.cls Y (M.G q) p
    page := fun _ _ => Coefficients.classes
    edge := fun q z hz => ⟨Edge.includeCycle j hj z hz,edge q z hz⟩
    evaluate := ?_
    product := ?_
    compare := hc }⟩⟩
  · intro z
    change Coefficients.sum0 Y ℤ z = _
    induction z using Finsupp.induction_linear with
    | zero => simp
    | single s m => rw [Coefficients.sum0_single,Finsupp.sum_single_index (by rfl)]
    | add x y hx hy =>
      rw [map_add,hx,hy,Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl)]
  · intro z hz
    have he := S.agrees 0 _ _ (edge k z hz)
    exact he.trans ((hc 0 _ (edge_cycle_cast hj (Nat.zero_add k).symm z hz)).trans
      ((Regular.target_zero b hs _).trans (evaluate_cast U (j := j) (Nat.zero_add k).symm (Nat.add_comm k 0) z)))
  · intro p z hz
    have hval : ∀ m : S.E 0 k, S.aug (S.layer 0 m) = M.value m := h0
    simp only [hval]
    exact hprod p z hz

end Assemble

def geometricConstruction : Prop :=
  ∀ {N X : Type} [TopologicalSpace N] [TopologicalSpace X] [P202.Cellular.CWStructure X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X], Finite (Σ i, P202.Cellular.Cell X i) →
    ∀ (r : HomotopyEquiv N X) (A : Set N) (b : X)
      [SimplyConnectedSpace (Total b)] (hs : SemilocallySimplyConnected X)
      (k : ℕ) (U : Co (integers N) k), cocycle (integers N) A U →
    ∀ j, Extends r.toFun A b j → Nonempty (Model r.toFun A b hs U j)

theorem ofGeometry (h : geometricConstruction) : statement := by
  apply ofConstruction
  intro N X _ _ _ _ hf r A b k U hu hi j hj
  obtain ⟨hl,_,hs,hc⟩ := Covering.cw X
  let : LocallyPathConnectedSpace X := hl
  let : SimplyConnectedSpace (Total b) := (hc b).1
  obtain ⟨M⟩ := h hf r A b hs k U hu j hj
  exact M.realize hj hi


namespace ConePair
open FlagComparison P202Specs.SingularChains P202.SingularChains
open P202.Topology.MappingCylinder
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {Y : Type} [TopologicalSpace Y] {p : ℕ} {A : Set X} {G : Type} [AddCommGroup G]

def sub (A : Set X) (p : ℕ) : AddSubgroup (ZChain X p) where
  carrier := {z | supported A z}
  zero_mem' := sup_zero
  add_mem' := by
    intro a b ha hb
    apply (sup_iff _).mpr
    intro s hs
    rw [Finsupp.add_apply,(sup_iff a).mp ha s hs,(sup_iff b).mp hb s hs,add_zero]
  neg_mem' := by
    intro a ha
    simpa using sup_sub (sup_zero (n := p) (A := A)) ha

def cycles (A : Set X) : ∀ n, AddSubgroup (ZChain X n)
  | 0 => ⊤
  | n+1 => (sub A n).comap (integralD X n).toAddMonoidHom

lemma mem {z : ZChain X p} : z ∈ cycles A p ↔ relCycle A z := by
  cases p <;> exact Iff.rfl

lemma presentation (A : Set X) (p : ℕ) :
    ∃ (H : Ab.{0}) (π : ZChain X p → H), Presents (relCycle A) (relZero A) π := by
  let B := sub A p ⊔ (integralD X p).toAddMonoidHom.range
  have he (x : ZChain X p) : x ∈ B ↔ relZero A x := by
    rw [show B = _ from rfl,AddSubgroup.mem_sup]
    constructor
    · rintro ⟨z,hz,_,⟨w,rfl⟩,rfl⟩
      exact ⟨w,by change z + integralD X p w - integralD X p w ∈ sub A p
                  rw [add_sub_cancel_right]; exact hz⟩
    · rintro ⟨w,hw⟩
      exact ⟨_,hw,_,⟨w,rfl⟩,sub_add_cancel _ _⟩
  obtain ⟨H,π,hπ⟩ := presentsQuotient (cycles A p) B
  exact ⟨H,π,by simpa only [Presents,mem,he] using hπ⟩

lemma square (x : ZChain X (p+2)) : integralD X p (integralD X (p+1) x) = 0 :=
  integralD_squared x

lemma reduced_iff (z : ZChain X p) : reduced z ↔ redCycle z := by
  cases p with
  | zero =>
    have h : z.sum (fun _ m => m) = Coefficients.sum0 X ℤ z := by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | single s m => rw [Coefficients.sum0_single,Finsupp.sum_single_index (by rfl)]
      | add x y hx hy => rw [map_add,← hx,← hy,Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl)]
    change z.sum (fun _ m => m) = 0 ↔ ULift.up (Coefficients.sum0 X ℤ z) = (0 : ULift.{0} ℤ)
    rw [h]
    exact ⟨fun e => congrArg ULift.up e,fun e => congrArg ULift.down e⟩
  | succ p => exact Coefficients.emptySupport (integralD X p z)

lemma absolute_zero (x : ZChain X p) : relZero ∅ x ↔ ∃ w, integralD X p w = x := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,(sub_eq_zero.mp ((Coefficients.emptySupport _).mp hw)).symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w,(Coefficients.emptySupport _).mpr (sub_self _)⟩

lemma push_boundary (i : C(Y,X)) (x : ZChain Y (p+1)) :
    integralD X p (pushZ i (p+1) x) = pushZ i p (integralD Y p x) :=
  congrArg (fun g => g.hom x) (chainMap_boundary ℤ ℤ (TopCat.ofHom i) p)

lemma injective {i : C(Y,X)} (hi : Topology.IsEmbedding i) (p : ℕ) :
    Function.Injective (mapped i (n := p)) := by
  intro s t he
  apply (simplexEquiv (TopCat.of Y) p).injective
  ext u
  apply hi.injective
  exact congrArg (fun z : S X p => DualCells.eval z u) he

lemma push_injective {i : C(Y,X)} (hi : Topology.IsEmbedding i) (p : ℕ) :
    Function.Injective (pushZ i p) := Finsupp.mapDomain_injective (injective hi p)

lemma support_iff {i : C(Y,X)} (hi : Topology.IsEmbedding i) (z : ZChain X p) :
    supported (Set.range i) z ↔ ∃ w, pushZ i p w = z := by
  change _ ↔ z ∈ Set.range (Finsupp.mapDomain (mapped i (n := p)))
  rw [sup_iff,Finsupp.mem_range_mapDomain_iff _ (injective hi p)]
  have e (s : S X p) : inside (Set.range i) s ↔ s ∈ Set.range (mapped i (n := p)) := by
    constructor
    · intro h
      choose a ha using h
      have hc : Continuous a := hi.continuous_iff.mpr (by
        change Continuous (fun u => i (a u))
        simp_rw [ha]; exact (DualCells.eval s).continuous)
      refine ⟨(simplexEquiv (TopCat.of Y) p).symm ⟨a,hc⟩,?_⟩
      apply (simplexEquiv (TopCat.of X) p).injective
      ext u
      exact ha u
    · rintro ⟨t,rfl⟩
      exact fun u => ⟨DualCells.eval t u,rfl⟩
  simp only [e]

lemma red_push {i : C(Y,X)} (hi : Topology.IsEmbedding i) (z : ZChain Y p) :
    redCycle (pushZ i p z) ↔ redCycle z := by
  cases p with
  | zero =>
    have he := congrArg (fun g => g.hom z) (augmentation_natural ℤ ℤ (TopCat.ofHom i))
    exact iff_of_eq (congrArg (· = 0) he)
  | succ p =>
    change integralD X p (pushZ i (p+1) z) = 0 ↔ integralD Y p z = 0
    rw [push_boundary,map_eq_zero_iff _ (push_injective hi p)]

lemma red_boundary (z : ZChain X (p+1)) : redCycle (integralD X p z) := by
  cases p with
  | zero =>
    exact congrArg (fun g => g.hom z) (augmentation_kills_boundaries ℤ ℤ (TopCat.of X))
  | succ p => exact square z


/-- In a contractible ambient space, a relative cycle bounds precisely
when its boundary bounds in the embedded subspace. -/
lemma boundary_test [ContractibleSpace X] {i : C(Y,X)} (hi : Topology.IsEmbedding i)
    {z : ZChain X (p+1)} {y : ZChain Y p} (h : integralD X p z = pushZ i p y) :
    relZero (Set.range i) z ↔ relZero ∅ y := by
  rw [absolute_zero]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu⟩ := (support_iff hi _).mp hw
    change pushZ i (p+1) u = z - integralD X (p+1) w at hu
    refine ⟨u,push_injective hi p ?_⟩
    rw [← push_boundary,hu,map_sub,square,sub_zero,h]
  · rintro ⟨u,rfl⟩
    have hr : redCycle (z-pushZ i (p+1) u) := by
      rw [redCycle,map_sub,push_boundary,h,sub_self]
    obtain ⟨w,hw⟩ := fill_contractible hr
    refine ⟨w,(support_iff hi _).mpr ⟨u,?_⟩⟩
    change _ = z - integralD X (p+1) w
    rw [hw,sub_sub_cancel]

lemma suspension [ContractibleSpace X] {i : C(Y,X)} (hi : Topology.IsEmbedding i)
    {π : ZChain X (p+1) → G}
    (P : Presents (relCycle (Set.range i)) (relZero (Set.range i)) π) :
    ∃ δ : ZChain Y p → G, Presents reduced (relZero ∅) δ ∧
      ∀ z y, integralD X p z = pushZ i p y → δ y = π z := by
  classical
  have fill (y : ZChain Y p) : ∃ z, reduced y → integralD X p z = pushZ i p y := by
    by_cases hy : reduced y
    · obtain ⟨z,hz⟩ := fill_contractible ((red_push hi y).mpr ((reduced_iff y).mp hy))
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hy h).elim⟩
  choose F hF using fill
  have cycle {z : ZChain X (p+1)} {y} (h : integralD X p z = pushZ i p y) :
      relCycle (Set.range i) z := (support_iff hi _).mpr ⟨_,h.symm⟩
  have eq (z : ZChain X (p+1)) (y) (h : integralD X p z = pushZ i p y) :
      π (F y) = π z := by
    have hy := red_boundary z
    rw [h,red_push hi,← reduced_iff] at hy
    have P' : Presents (· ∈ cycles (Set.range i) (p+1)) (relZero (Set.range i)) π := by
      simpa only [Presents,mem] using P
    apply (P'.eq (mem.mpr (cycle (hF y hy))) (mem.mpr (cycle h))).mpr
    have he : integralD X p (F y - z) = pushZ i p 0 := by rw [map_sub,hF y hy,h,sub_self,map_zero]
    exact (boundary_test hi he).mpr ((absolute_zero _).mpr ⟨0,map_zero _⟩)
  refine ⟨fun y => π (F y),⟨?_,?_,?_⟩,eq⟩
  · intro x y hx hy
    exact (eq (F x + F y) (x+y) (by rw [map_add,hF x hx,hF y hy,map_add])).trans
      (P.1 _ _ (cycle (hF x hx)) (cycle (hF y hy)))
  · intro x hx
    exact (P.2.1 _ (cycle (hF x hx))).trans (boundary_test hi (hF x hx))
  · intro g
    obtain ⟨z,hz,rfl⟩ := P.2.2 g
    obtain ⟨y,hy⟩ := (support_iff hi _).mp hz
    have hr := red_boundary z
    change pushZ i p y = integralD X p z at hy
    rw [← hy,red_push hi,← reduced_iff] at hr
    exact ⟨y,hr,eq _ _ hy.symm⟩

theorem cone_groups (Y : Type) [TopologicalSpace Y] :
    ∃ (H : ℕ → Ab.{0}) (π : ∀ q, ZChain (Cone Y) q → H q)
      (δ : ∀ q, ZChain Y q → H (q+1)),
      (∀ q, Presents (relCycle (rim Y)) (relZero (rim Y)) (π q)) ∧
      (∀ q, Presents reduced (relZero ∅) (δ q)) ∧
      ∀ q z y, integralD (Cone Y) q z = pushZ (bottom (pointMap Y)) q y →
        δ q y = π (q+1) z := by
  let : ContractibleSpace (Cone Y) := ⟨⟨retractEquivalence (pointMap Y)⟩⟩
  choose H π hπ using presentation (rim Y)
  choose δ hδ e using fun q => suspension (bottom_closedEmbedding (pointMap Y)).isEmbedding
    (hπ (q+1))
  exact ⟨H,π,δ,hπ,hδ,e⟩


lemma comp_push (i : C(Y,X)) (a : C(X,N)) (z : ZChain Y p) :
    pushZ a p (pushZ i p z) = pushZ (a.comp i) p z :=
  (congrArg (fun g => (g.f p).hom z)
    (chainMap_comp ℤ ℤ (TopCat.ofHom i) (TopCat.ofHom a))).symm

lemma aug_push (a : C(X,N)) (z : ZChain X 0) :
    Coefficients.sum0 N ℤ (pushZ a 0 z) = Coefficients.sum0 X ℤ z :=
  congrArg (fun g => (g.hom z).down) (augmentation_natural ℤ ℤ (TopCat.ofHom a))

lemma zero_test [ContractibleSpace X] {i : C(Y,X)} (hi : Topology.IsEmbedding i)
    (z : ZChain X 0) :
    relZero (Set.range i) z ↔ ∃ y : ZChain Y 0,
      Coefficients.sum0 X ℤ z = Coefficients.sum0 Y ℤ y := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨y,hy⟩ := (support_iff hi _).mp hw
    change pushZ i 0 y = z - integralD X 0 w at hy
    have hz : Coefficients.sum0 X ℤ (integralD X 0 w) = 0 :=
      congrArg ULift.down (red_boundary w)
    exact ⟨y,by rw [← aug_push i y,hy,map_sub,hz,sub_zero]⟩
  · rintro ⟨y,hy⟩
    have hr : redCycle (z - pushZ i 0 y) := by
      apply congrArg ULift.up
      rw [map_sub,aug_push,hy,sub_self]
    obtain ⟨w,hw⟩ := fill_contractible hr
    refine ⟨w,(support_iff hi _).mpr ⟨y,?_⟩⟩
    change _ = z - integralD X 0 w
    rw [hw,sub_sub_cancel]

section ContractiblePairs
variable [ContractibleSpace X] [ContractibleSpace N] {i : C(Y,X)} {a : C(X,N)}

lemma lift_relative (hi : Topology.IsEmbedding i) (hj : Topology.IsEmbedding (a.comp i))
    (w : ZChain N p) (hw : relCycle (Set.range (a.comp i)) w) :
    ∃ z : ZChain X p, relCycle (Set.range i) z ∧ redCycle (pushZ a p z - w) := by
  cases p with
  | zero =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    refine ⟨pushZ (.const N x) 0 w,trivial,?_⟩
    apply congrArg ULift.up
    rw [map_sub,aug_push,aug_push,sub_self]
  | succ p =>
    obtain ⟨y,hy⟩ := (support_iff hj _).mp hw
    change pushZ (a.comp i) p y = integralD N p w at hy
    have hr := red_boundary w
    rw [← hy,red_push hj] at hr
    obtain ⟨z,hz⟩ := fill_contractible ((red_push hi y).mpr hr)
    exact ⟨z,(support_iff hi _).mpr ⟨y,hz.symm⟩,by
      rw [redCycle,map_sub,push_boundary,hz,comp_push,hy,sub_self]⟩

lemma pull_pair (hi : Topology.IsEmbedding i) (hj : Topology.IsEmbedding (a.comp i))
    {π : ZChain N p → G}
    (P : Presents (relCycle (Set.range (a.comp i))) (relZero (Set.range (a.comp i))) π) :
    Presents (relCycle (Set.range i)) (relZero (Set.range i)) (fun z => π (pushZ a p z)) := by
  have h (z : ZChain X p) (hz : relCycle (Set.range i) z) :
      relCycle (Set.range (a.comp i)) (pushZ a p z) ∧
      (relZero (Set.range (a.comp i)) (pushZ a p z) ↔ relZero (Set.range i) z) := by
    cases p with
    | zero => exact ⟨trivial,by rw [zero_test hj,zero_test hi,aug_push]⟩
    | succ p =>
      obtain ⟨y,hy⟩ := (support_iff hi _).mp hz
      have e : integralD N p (pushZ a (p+1) z) = pushZ (a.comp i) p y := by
        rw [push_boundary,← comp_push,hy]; rfl
      exact ⟨(support_iff hj _).mpr ⟨y,e.symm⟩,
        (boundary_test hj e).trans (boundary_test hi hy.symm).symm⟩
  refine ⟨fun x y hx hy => ?_,fun z hz => (P.2.1 _ (h z hz).1).trans (h z hz).2,?_⟩
  · dsimp only; rw [map_add]; exact P.1 _ _ (h x hx).1 (h y hy).1
  · intro g
    obtain ⟨w,hw,rfl⟩ := P.2.2 g
    obtain ⟨z,hz,hr⟩ := lift_relative hi hj w hw
    obtain ⟨v,hv⟩ := fill_contractible hr
    have P' : Presents (· ∈ cycles (Set.range (a.comp i)) p)
        (relZero (Set.range (a.comp i))) π := by simpa only [Presents,mem] using P
    refine ⟨z,hz,(P'.eq (mem.mpr (h z hz).1) (mem.mpr hw)).mpr ⟨v,?_⟩⟩
    change supported _ (_ - integralD N p v)
    rw [hv,sub_self]
    exact sup_zero

end ContractiblePairs

open Topology in
lemma boundary_embedding {f : C(N,X)} {A : Set N} {b : X}
    {j : C(Disk f A b,Fibre f b)} (hj : Extends f A b j) :
    IsEmbedding (j.comp (bottom (pointMap _))) ∧
    Set.range (j.comp (bottom (pointMap _))) = (forget f b) ⁻¹' A := by
  let v : Fibre f b → N × C(I,X) := fun z => z.val.val
  constructor
  · apply IsEmbedding.of_comp (j.comp (bottom (pointMap _))).continuous
      (show Continuous v from continuous_subtype_val.subtype_val)
    have e : v ∘ (j.comp (bottom (pointMap _))) =
        Prod.map (Subtype.val : A → N) (id : C(I,X) → C(I,X)) ∘
          (fun z : BoundaryFibre f A b => z.val.val) := funext hj
    rw [e]
    exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  · ext z
    constructor
    · rintro ⟨y,rfl⟩
      change (j (bottom (pointMap _) y)).val.val.1 ∈ A
      rw [hj]
      exact y.val.val.1.property
    · intro hz
      let y : BoundaryFibre f A b := ⟨⟨(⟨z.val.val.1,hz⟩,z.val.val.2),z.val.property⟩,z.property⟩
      exact ⟨y,Subtype.ext (Subtype.ext (hj y))⟩

lemma fibre_pair {r : HomotopyEquiv N X} {A : Set N} {b : X}
    {j : C(Disk r.toFun A b,Fibre r.toFun b)} (hj : Extends r.toFun A b j)
    {π : ZChain (Fibre r.toFun b) p → G}
    (P : Presents (relCycle ((forget r.toFun b) ⁻¹' A))
      (relZero ((forget r.toFun b) ⁻¹' A)) π) :
    Presents (relCycle (rim (BoundaryFibre r.toFun A b)))
      (relZero (rim (BoundaryFibre r.toFun A b))) (fun z => π (pushZ j p z)) := by
  let : ContractibleSpace (Disk r.toFun A b) := ⟨⟨retractEquivalence (pointMap _)⟩⟩
  let : ContractibleSpace (Fibre r.toFun b) :=
    (contractible_iff_id_nullhomotopic _).mpr (Tracks.equivNull r b)
  obtain ⟨he,hr⟩ := boundary_embedding hj
  rw [← hr] at P
  exact pull_pair (bottom_closedEmbedding _).isEmbedding he P


lemma evaluation [LocallyPathConnectedSpace X] {f : C(N,X)} {A : Set N} {b : X}
    [PathConnectedSpace (Total b)] (hs : SemilocallySimplyConnected X)
    {j : C(Disk f A b,Fibre f b)} (hj : Extends f A b j)
    {U : Co (integers N) k} (h : shiftedIso f A U (regular b))
    {π : ZChain (Disk f A b) k → G}
    (P : Presents (relCycle (rim (BoundaryFibre f A b)))
      (relZero (rim (BoundaryFibre f A b))) π) :
    ∃ u : G →+ ℤ, ∀ z, relCycle (rim (BoundaryFibre f A b)) z →
      u (π z) = fibreValue f A b U j z := by
  have P' : Presents (· ∈ cycles (rim (BoundaryFibre f A b)) k)
      (relZero (rim (BoundaryFibre f A b))) π := by simpa only [Presents,mem] using P
  obtain ⟨u,hu⟩ := P'.descend (fibreValue f A b U j) (by
    intro x y _ _
    simp only [← Edge.evaluate,Edge.inclusion,map_add]) (by
    intro x hx he
    obtain ⟨hy,hb⟩ := (h.1 _ _ (Nat.add_zero k)).1 _
      (Edge.includeCycle j hj x (mem.mp hx))
    rw [← Edge.evaluate,← Regular.target_zero b hs]
    exact ((Regular.target_presents b hs 0).2.1 _ hy).mpr
      (hb.mpr (Edge.includeZero j hj x he)))
  exact ⟨u,fun x hx => hu x (mem.mpr hx)⟩

end ConePair

/-- First quadrant double complex with the totalization sign included in v. -/
structure Bicomplex where
  C : ℕ → ℕ → Ab.{0}
  h : ∀ p q, C (p+1) q →+ C p q
  v : ∀ p q, C p (q+1) →+ C p q
  hh : ∀ p q x, h p q (h (p+1) q x) = 0
  vv : ∀ p q x, v p q (v p (q+1) x) = 0
  hv : ∀ p q x, h p q (v (p+1) q x) + v p q (h p (q+1) x) = 0

namespace Bicomplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (D : Bicomplex)
abbrev Grid := ∀ p q, D.C p q

def boundary : D.Grid →+ D.Grid where
  toFun x p q := D.h p q (x (p+1) q) + D.v p q (x p (q+1))
  map_zero' := by funext p q; simp
  map_add' := by
    intro x y
    funext p q
    simp only [Pi.add_apply,map_add]
    abel

lemma square (x : D.Grid) : D.boundary (D.boundary x) = 0 := by
  funext p q
  simp [boundary,D.hh,D.vv,D.hv]

/-- Only finitely many entries on a given diagonal can contribute. -/
def part (n a b : ℕ) : AddSubgroup D.Grid where
  carrier := {x | ∀ p q, p+q ≠ n ∨ a ≤ p ∨ b ≤ q → x p q = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy p q e
    rw [Pi.add_apply,Pi.add_apply,hx p q e,hy p q e,zero_add]
  neg_mem' := by
    intro x hx p q e
    rw [Pi.neg_apply,Pi.neg_apply,hx p q e,neg_zero]

lemma part_empty (n a b : ℕ) (h : a = 0 ∨ b = 0) : D.part n a b = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  change x = 0
  funext p q
  exact hx p q (by omega)

def total : Filtered where
  C := AddCommGrpCat.of D.Grid
  d := D.boundary
  square := D.square
  L n a := D.part n a (n+1)
  empty n := D.part_empty n _ _ (.inl rfl)
  mono := by
    intro n a b h x hx p q e
    exact hx p q (by omega)
  bound := by
    intro n a x hx p q e
    exact hx p q (by omega)

def put (p q : ℕ) (z : D.C p q) : D.Grid := Pi.single p (Pi.single q z)

@[simp] lemma put_self (p q : ℕ) (z : D.C p q) : D.put p q z p q = z := by
  simp [put]

lemma put_other (p q : ℕ) (z : D.C p q) (i j : ℕ) (e : i ≠ p ∨ j ≠ q) :
    D.put p q z i j = 0 := by
  by_cases h : i = p
  · subst i
    simp [put,e.resolve_left (not_not.mpr rfl)]
  · simp [put,h]

lemma put_mem {p q n a b : ℕ} (z : D.C p q) (e : p+q = n) (h : p < a) (l : q < b) :
    D.put p q z ∈ D.part n a b :=
  fun i j hij => D.put_other _ _ _ _ _ (by omega)

lemma drops {x : D.Grid} {n a b : ℕ} (hx : x ∈ D.part n a b) :
    D.boundary x ∈ D.part (n-1) a b := by
  intro i j e
  change D.h i j _ + D.v i j _ = 0
  rw [hx (i+1) j (by omega),hx i (j+1) (by omega),map_zero,map_zero,add_zero]

lemma trim {x : D.Grid} {n a b : ℕ} (hx : x ∈ D.part n a b) :
    x ∈ D.part n (n+1) (n+1) := fun i j e => hx i j (by omega)

def closed (p : ℕ) : ∀ q, AddSubgroup (D.C p q)
  | 0 => ⊤
  | q+1 => (D.v p q).ker

lemma vertical_iff (x : D.Grid) (p q : ℕ) :
    x ∈ D.total.vertical p q ↔
      x ∈ D.part (p+q) (p+1) (p+q+1) ∧ x p q ∈ D.closed p q := by
  rw [D.total.vertical_iff (x := x)]
  refine and_congr_right fun hx => ?_
  change x ∈ D.part (p+q) (p+1) (p+q+1) at hx
  change D.boundary x ∈ D.part (p+q-1) p (p+q-1+1) ↔ _
  constructor
  · intro he
    cases q with
    | zero => trivial
    | succ q =>
      have h := he p q (by omega)
      change D.h p q (x (p+1) q) + D.v p q (x p (q+1)) = 0 at h
      rw [hx (p+1) q (by omega),map_zero,zero_add] at h
      exact h
  · intro he i j hij
    change D.h i j (x (i+1) j) + D.v i j (x i (j+1)) = 0
    rw [hx (i+1) j (by omega),map_zero,zero_add]
    by_cases e : i = p ∧ j+1 = q
    · obtain ⟨rfl,rfl⟩ := e
      exact he
    rw [hx i (j+1) (by omega),map_zero]


lemma negligible_iff {x : D.Grid} {p q : ℕ}
    (hx : x ∈ D.part (p+q) (p+1) (p+q+1)) :
    D.total.negligible p q x ↔ x p q ∈ (D.v p q).range := by
  constructor
  · rintro ⟨w,hw,h⟩
    change w ∈ D.part (p+q+1) (p+1) (p+q+1+1) at hw
    change x - D.boundary w ∈ D.part (p+q) p (p+q+1) at h
    have he := h p q (by omega)
    change x p q - (D.h p q (w (p+1) q) + D.v p q (w p (q+1))) = 0 at he
    rw [hw (p+1) q (by omega),map_zero,zero_add] at he
    exact ⟨_,(sub_eq_zero.mp he).symm⟩
  · rintro ⟨z,hz⟩
    have hw := D.put_mem z (n := p+q+1) (a := p+1) (b := p+q+1+1)
      (by omega) (by omega) (by omega)
    refine ⟨D.put p (q+1) z,hw,?_⟩
    change x - D.boundary (D.put p (q+1) z) ∈ D.part (p+q) p (p+q+1)
    intro i j e
    rw [Pi.sub_apply,Pi.sub_apply]
    by_cases he : i = p ∧ j = q
    · obtain ⟨rfl,rfl⟩ := he
      simp [boundary,D.put_other i (j+1) z (i+1) j (by omega),hz]
    rw [hx i j (by omega),D.drops hw i j (by omega),sub_zero]

variable {Y G : Type} [TopologicalSpace Y] [AddCommGroup G]

def row (q : ℕ) (π : ∀ p, D.C p q → ChainsAt Y G p)
    (P : ∀ p, Presents (· ∈ D.closed p q) (· ∈ (D.v p q).range) (π p))
    (F : ∀ p z, z ∈ D.closed (p+1) q → π p (D.h p q z) = diff (π (p+1) z)) :
    Row D.total Y G q where
  top p x := π p (x p q)
  first := by
    intro p
    refine ⟨fun x y hx hy => (P p).1 _ _ ((D.vertical_iff _ _ _).mp hx).2
      ((D.vertical_iff _ _ _).mp hy).2,?_,?_⟩
    · intro x hx
      obtain ⟨h,h'⟩ := (D.vertical_iff _ _ _).mp hx
      exact ((P p).2.1 _ h').trans (D.negligible_iff h).symm
    · intro g
      obtain ⟨z,hz,rfl⟩ := (P p).2.2 g
      refine ⟨D.put p q z,(D.vertical_iff _ _ _).mpr
        ⟨D.put_mem z rfl (by omega) (by omega),by simpa⟩,?_⟩
      exact congrArg (π p) (D.put_self _ _ _)
  face := by
    intro p w hw
    have h := ((D.vertical_iff _ _ _).mp hw).2
    have hv : D.v p q (w p (q+1)) ∈ D.closed p q := by
      cases q with
      | zero => trivial
      | succ q => exact D.vv _ _ _
    have hh : D.h p q (w (p+1) q) ∈ D.closed p q := by
      cases q with
      | zero => trivial
      | succ q =>
        change D.v (p+1) q _ = 0 at h
        have e := D.hv p q (w (p+1) (q+1))
        rw [h,map_zero,zero_add] at e
        exact e
    change π p (D.h p q _ + D.v p q _) = _
    rw [(P p).1 _ _ hh hv,((P p).2.1 _ hv).mpr ⟨_,rfl⟩,add_zero,F _ _ h]

/-- Exactness along the rows, augmented to relative chains. -/
structure Augmentation (L : System.{0,0} N) (A : Set N) where
  ε : ∀ n, D.C 0 n →+ Cn L n
  onto : ∀ n z, ∃ y, onSet L A (ε n y - z)
  horizontal : ∀ n y, onSet L A (ε n (D.h 0 n y))
  vertical : ∀ n y, onSet L A (ε n (D.v 0 n y) - d L n (ε (n+1) y))
  exact₀ : ∀ n y, onSet L A (ε n y) → ∃ z, D.h 0 n z = y
  exactS : ∀ p q y, D.h p q y = 0 → ∃ z, D.h (p+1) q z = y

variable {L : System.{0,0} N} {A : Set N}
def augment (a : D.Augmentation L A) (n : ℕ) : D.Grid →+ Cn L n where
  toFun x := a.ε n (x 0 n)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

lemma fill_row (a : D.Augmentation L A) (p i : ℕ) (x : D.Grid)
    (hx : x ∈ D.part (p+i) (p+i+1) (i+1))
    (hd : D.boundary x ∈ D.part (p+i-1) (p+i-1+1) i)
    (he : onSet L A (D.augment a (p+i) x)) :
    ∃ w ∈ D.part (p+i+1) (p+i+2) (p+i+2),
      onSet L A (D.augment a (p+i+1) w) ∧
      x - D.boundary w ∈ D.part (p+i) (p+i+1) i := by
  have h : ∃ z, D.h p i z = x p i := by
    cases p with
    | zero =>
      rw [Nat.zero_add] at he
      exact a.exact₀ i _ he
    | succ p =>
      have e := hd p i (by omega)
      change D.h p i (x (p+1) i) + D.v p i (x p (i+1)) = 0 at e
      rw [hx p (i+1) (by omega),map_zero,add_zero] at e
      exact a.exactS p i _ e
  obtain ⟨z,hz⟩ := h
  have hw := D.put_mem z (n := p+i+1) (a := p+i+2) (b := i+1)
    (by omega) (by omega) (by omega)
  refine ⟨_,D.trim hw,?_,?_⟩
  · change onSet L A (a.ε _ (D.put (p+1) i z 0 (p+i+1)))
    rw [hw 0 (p+i+1) (by omega),map_zero]
    exact (Relative.small L A _).zero_mem
  · intro u v e
    rw [Pi.sub_apply,Pi.sub_apply]
    by_cases h : u = p ∧ v = i
    · obtain ⟨rfl,rfl⟩ := h
      simp [boundary,D.put_other (u+1) v z u (v+1) (by omega),hz]
    rw [hx u v (by omega),D.drops hw u v (by omega),sub_zero]

def resolution (a : D.Augmentation L A) : Resolution D.total L A where
  ε := D.augment a
  onto := by
    intro n z
    obtain ⟨y,hy⟩ := a.onto n z
    refine ⟨D.put 0 n y,D.put_mem y (by omega) (by omega) (by omega),?_⟩
    change onSet L A (a.ε n (D.put 0 n y 0 n) - z)
    rw [put_self]; exact hy
  chain := by
    intro n x _
    change onSet L A (a.ε n (D.h 0 n (x 1 n) + D.v 0 n (x 0 (n+1))) -
      d L n (a.ε (n+1) (x 0 (n+1))))
    rw [map_add,add_sub_assoc]
    exact (Relative.small L A n).add_mem (a.horizontal n _) (a.vertical n _)
  degree := by
    intro n x hx
    exact D.trim (D.drops (n := n+1) (a := n+2) (b := n+2) (x := x) hx)
  ground := by
    intro x hx
    change x ∈ D.part 0 1 1 at hx
    change D.boundary x = 0
    funext i j
    simp [boundary,hx (i+1) j (by omega),hx i (j+1) (by omega)]
  R n i := D.part n (n+1) i
  empty n := D.part_empty _ _ _ (.inr rfl)
  full _ := rfl
  fill := by
    intro n i hi
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact D.fill_row a p i


lemma diagonal_induction (n a : ℕ) (M : AddSubgroup D.Grid)
    (h : ∀ i j, i+j = n → i < a → ∀ z, D.put i j z ∈ M) :
    D.part n a (n+1) ≤ M := by
  induction a with
  | zero => rw [D.part_empty _ _ _ (.inl rfl)]; exact bot_le
  | succ a ih =>
    intro x hx
    by_cases ha : a ≤ n
    · have he := h a (n-a) (by omega) (by omega) (x a (n-a))
      have ht : x - D.put a (n-a) (x a (n-a)) ∈ D.part n a (n+1) := by
        intro i j hij
        rw [Pi.sub_apply,Pi.sub_apply]
        by_cases e : i = a ∧ j = n-a
        · rw [e.1,e.2,put_self,sub_self]
        rw [hx i j (by omega),D.put_other a (n-a) (x a (n-a)) i j (by omega),sub_zero]
      have hh := M.add_mem (ih (fun i j e l => h i j e (by omega)) ht) he
      simpa using hh
    · exact ih (fun i j e l => h i j e (by omega)) (fun i j e => hx i j (by omega))

open Coefficients

/-- To compare two augmentations it suffices to compute a homotopy on
each bidegree. The homotopy on the differential cancels on total cycles. -/
lemma telescope {p k : ℕ} (u w H : D.Grid →+ ZChain Y p)
    (h : ∀ i j, i+j = p+k → i ≤ p → ∀ z, let x := D.put i j z
      bnd (u x - w x - H (D.boundary x)))
    {x : D.Grid} (hx : x ∈ D.total.cycles (p+k) (p+1)) :
    bnd (u x - w x) := by
  let M := (linear Y ℤ p).toAddMonoidHom.range.comap (u - w - H.comp D.boundary)
  have hm : x ∈ M := D.diagonal_induction (p+k) (p+1) M
    (fun i j e l z => mem_bnd.mpr (h i j e (by omega) z)) hx.1
  have hd : D.boundary x = 0 := hx.2
  change u x - w x - H (D.boundary x) ∈ (linear Y ℤ p).toAddMonoidHom.range at hm
  rw [hd,map_zero,sub_zero] at hm
  exact mem_bnd.mp hm

lemma class_of_difference [PathConnectedSpace Y] {p : ℕ} {z w : ZChain Y p}
    (hz : cyc z) (he : bnd (w-z)) : cls Y ℤ p z = cls Y ℤ p w := by
  have P : Presents (· ∈ cyclesAt Y ℤ p) bnd (cls Y ℤ p) := by
    simpa only [Presents,mem_cyc] using (classes (X := Y) (G := ℤ) (p := p))
  have hd : w-z ∈ cyclesAt Y ℤ p := by
    obtain ⟨t,ht⟩ := mem_bnd.mpr he
    rw [← ht]
    cases p with
    | zero => trivial
    | succ p => exact ConePair.square t
  have hw := (cyclesAt Y ℤ p).add_mem hd (mem_cyc.mpr hz)
  rw [sub_add_cancel] at hw
  exact ((P.eq hw (mem_cyc.mpr hz)).mpr he).symm

variable [LocallyPathConnectedSpace X] {f : C(N,X)} {b : X} [PathConnectedSpace (Total b)]

def liftedCap (a : D.Augmentation (pull f (regular b)) A)
    (hs : SemilocallySimplyConnected X) (U : Co (integers N) k) (p : ℕ) :
    D.Grid →+ ZChain (Total b) p :=
  (liftChains b p hs).toAddMonoidHom.comp
    ((project f (regular b) (Nat.add_comm k p) U).toAddMonoidHom.comp (D.augment a (p+k)))

lemma cap_formula (a : D.Augmentation (pull f (regular b)) A)
    (hs : SemilocallySimplyConnected X) (U : Co (integers N) k)
    (R : Row D.total (Total b) G k) (value : G →+ ℤ) (p : ℕ)
    (w H : D.Grid →+ ZChain (Total b) p)
    (hw : ∀ x ∈ D.total.vertical p k,
      w x = applyCoeff (signed value (p*k)) (Total b) p (R.top p x))
    (h : ∀ i j, i+j = p+k → i ≤ p → ∀ z, let x := D.put i j z
      bnd (D.liftedCap a hs U p x - w x - H (D.boundary x)))
    (x : D.Grid) (hx : x ∈ D.total.cycles (p+k) (p+1)) :
    cls (Total b) ℤ p ((R.top p x).sum fun s m =>
      Finsupp.single s ((-1 : ℤ)^(p*k) * value m)) =
    Regular.target b hs p
      (project f (regular b) (Nat.add_comm k p) U ((D.resolution a).ε (p+k) x)) := by
  have hr := D.total.permanent (p := p) (q := k) hx.1 hx.2 0
  have hc := R.closed hr
  have he := D.telescope (k := k) _ _ _ h hx
  rw [hw x (D.total.reps_vertical _ _ hr)] at he
  have hz : cyc (applyCoeff (signed value (p*k)) (Total b) p (R.top p x)) := by
    generalize R.top p x = z at hc ⊢
    cases p with
    | zero => trivial
    | succ p =>
      rw [cyc,diff_eq] at hc
      rw [cyc,diff_eq,← natural,hc,map_zero]
  have eq := class_of_difference hz he
  rw [apply_formula] at eq
  exact eq


lemma edge_cycle {q : ℕ} {z : D.C 0 q} (hz : z ∈ D.closed 0 q) :
    D.put 0 q z ∈ D.total.cycles (0+q) 1 := by
  have hv := (D.vertical_iff (D.put 0 q z) 0 q).mpr
    ⟨D.put_mem _ rfl (by omega) (by omega),by simpa⟩
  obtain ⟨h₁,h₂⟩ := D.total.vertical_iff.mp hv
  rw [D.total.empty] at h₂
  exact ⟨h₁,h₂⟩

lemma edge_representative (a : D.Augmentation (pull f (regular b)) A)
    {q : ℕ} (R : Row D.total (Total b) G q)
    (c : Cn (pull f (regular b)) q) (m : G)
    (z : D.C 0 q) (hz : z ∈ D.closed 0 q)
    (hr : sum0 (Total b) G (R.top 0 (D.put 0 q z)) = m)
    (he : onSet (pull f (regular b)) A (a.ε q z - c)) :
    ∃ x ∈ D.total.cycles (0+q) 1,
      sum0 (Total b) G (R.top 0 x) = m ∧
      onSet (pull f (regular b)) A ((D.resolution a).ε (0+q) x -
        cast (congrArg (Cn (pull f (regular b))) (Nat.zero_add q).symm) c) := by
  refine ⟨_,D.edge_cycle hz,hr,?_⟩
  suffices ∀ n (e : q = n), onSet (pull f (regular b)) A
      ((D.resolution a).ε n (D.put 0 q z) -
        cast (congrArg (Cn (pull f (regular b))) e) c) from this _ (Nat.zero_add q).symm
  intro n e
  subst n
  change onSet _ _ (a.ε q (D.put 0 q z 0 q) - c)
  rw [put_self]
  exact he

end Bicomplex

namespace Tracks
open unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {f : C(N,X)} {b c : X} {W : Type} [TopologicalSpace W]

/-- Homotopy through maps with the same projection to the starting data. -/
def Over (u v : C(W,Fibre f b)) : Prop :=
  ∃ H : u.Homotopy v, ∀ t w, src (H (t,w)) = src (u w)

def transport (f : C(N,X)) (P : Path b c) : C(Fibre f b,Fibre f c) :=
  bundle f c src (fun z s => splice 1 P (fun i => run z (σ i)) (σ s))
    src_cont (by
      refine splice_cont (W := Fibre f b × I) (a := fun _ => P) (b := fun w i => run w.1 (σ i))
        continuous_const (continuous_symm.comp continuous_snd) ?_ ?_ ?_
      · exact P.continuous.comp continuous_snd
      · exact (run_cont.comp continuous_fst.fst).eval (continuous_symm.comp continuous_snd)
      · intro w; simp)
    (by intro z; simp) (by intro z; simp)

@[simp] lemma transport_src (P : Path b c) (z : Fibre f b) :
    src (transport f P z) = src z := rfl

lemma transport_run (P : Path b c) (z : Fibre f b) (s : I) :
    run (transport f P z) s = splice 1 P (fun i => run z (σ i)) (σ s) := rfl

lemma transport_over (f : C(N,X)) {P Q : Path b c} (h : P.Homotopic Q) :
    Over (transport f P) (transport f Q) := by
  obtain ⟨H⟩ := h
  let L := bundle f c (fun w : I × Fibre f b => src w.2)
    (fun w s => splice 1 (fun i => H (w.1,i)) (fun i => run w.2 (σ i)) (σ s))
    (src_cont.comp continuous_snd) (by
      refine splice_cont (W := (I × Fibre f b) × I) (a := fun w i => H (w.1.1,i))
        (b := fun w i => run w.1.2 (σ i))
        continuous_const (continuous_symm.comp continuous_snd) ?_ ?_ ?_
      · exact H.continuous.comp (continuous_fst.fst.fst.prodMk continuous_snd)
      · exact (run_cont.comp continuous_fst.fst.snd).eval (continuous_symm.comp continuous_snd)
      · intro w; simp)
    (by intro w; simp) (by intro w; simp)
  refine ⟨⟨L,?_,?_⟩,fun _ _ => rfl⟩
  · intro z
    change transport f (H.eval 0) z = _
    rw [H.eval_zero]
  · intro z
    change transport f (H.eval 1) z = _
    rw [H.eval_one]

lemma round_trip (f : C(N,X)) (P : Path b c) :
    Over (ContinuousMap.id (Fibre f b)) ((transport f P.symm).comp (transport f P)) := by
  let rev (t s : I) := P (clip ((t : ℝ) - s))
  have h0 (t : I) : rev t 0 = P t := by simp [rev]
  have ht (t : I) : rev t t = b := by simp [rev]
  let inner (z : Fibre f b) (t : I) := splice t P (fun i => run z (σ i))
  have hi {Y : Type} [TopologicalSpace Y] {z : Y → Fibre f b} {t s : Y → I}
      (hz : Continuous z) (ht : Continuous t) (hs : Continuous s) :
      Continuous fun y => inner (z y) (t y) (s y) := by
    refine splice_cont (a := fun _ => P) (b := fun y i => run (z y) (σ i)) ht hs ?_ ?_ ?_
    · exact P.continuous.comp continuous_snd
    · exact (run_cont.comp (hz.comp continuous_fst)).eval (continuous_symm.comp continuous_snd)
    · intro y; simp
  have hc : Continuous clip := continuous_projIcc
  let L := bundle f b (fun w : I × Fibre f b => src w.2)
    (fun w s => splice w.1 (rev w.1) (inner w.2 w.1) (σ s))
    (src_cont.comp continuous_snd) (by
      refine splice_cont (a := fun w => rev w.1.1) (b := fun w => inner w.1.2 w.1.1)
        continuous_fst.fst (continuous_symm.comp continuous_snd) ?_ ?_ ?_
      · exact P.continuous.comp (hc.comp (continuous_fst.fst.fst.subtype_val.sub
          continuous_snd.subtype_val))
      · exact hi continuous_fst.fst.snd continuous_fst.fst.fst continuous_snd
      · intro w; simp [h0,inner])
    (by intro w; simp [inner]) (by intro w; simp [ht])
  refine ⟨⟨L,?_,?_⟩,fun _ _ => rfl⟩
  · intro z
    refine equal rfl ?_
    intro s
    change splice 0 (rev 0) (inner z 0) (σ s) = run z s
    rw [noDelay _ _ (by simp [h0,inner])]
    unfold inner
    rw [noDelay _ _ (by simp)]
    simp
  · intro z
    refine equal rfl ?_
    intro s
    have e : rev 1 = P.symm := by
      funext i
      change P (clip (1 - i)) = P (σ i)
      exact congrArg P (clipVal (σ i))
    have he : inner z 1 = fun i => run (transport f P z) (σ i) := by
      funext i
      rw [transport_run,symm_symm]
    change splice 1 (rev 1) (inner z 1) (σ s) = run (transport f P.symm (transport f P z)) s
    rw [e,he,transport_run]


abbrev constant (W : Type) [TopologicalSpace W] (f : C(N,X)) : C(N,C(W,X)) :=
  ContinuousMap.const'.comp f

abbrev Family (f : C(N,X)) (g : C(W,X)) := Fibre (constant W f) g

def ev (f : C(N,X)) (g : C(W,X)) (w : W) : C(Family f g,Fibre f (g w)) :=
  bundle f (g w) src (fun z s => run z s w)
    src_cont ((continuous_eval_const w).comp ((run_cont.comp continuous_fst).eval continuous_snd))
    (fun z => by rw [run0]; rfl) (fun z => by rw [run1])

def diagonal (W : Type) [TopologicalSpace W] (f : C(N,X)) (b : X) :
    C(Fibre f b,Family f (.const W b)) :=
  bundle (constant W f) (.const W b) src (fun z s => .const W (run z s)) src_cont
    (continuous_const'.comp ((run_cont.comp continuous_fst).eval continuous_snd))
    (fun z => by rw [run0]; rfl) (fun z => by rw [run1])

lemma ev_diagonal (w : W) (f : C(N,X)) (b : X) :
    (ev f (.const W b) w).comp (diagonal W f b) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro z
  exact equal rfl (fun _ => rfl)

variable [LocallyCompactSpace W]

lemma ev_over (f : C(N,X)) (b : X) {w w' : W} (P : Path w w') :
    Over (ev f (.const W b) w) (ev f (.const W b) w') := by
  let L := bundle f b (fun z : I × Family f (.const W b) => src z.2)
    (fun z s => run z.2 s (P z.1)) (src_cont.comp continuous_snd)
    (((run_cont.comp continuous_fst.snd).eval continuous_snd).eval
      (P.continuous.comp continuous_fst.fst))
    (fun z => by rw [run0]; rfl) (fun z => by rw [run1]; rfl)
  refine ⟨⟨L,?_,?_⟩,fun _ _ => rfl⟩
  · intro z
    change ev f (.const W b) (P 0) z = _
    rw [P.source]
  · intro z
    change ev f (.const W b) (P 1) z = _
    rw [P.target]; rfl

lemma diagonal_ev (f : C(N,X)) (b : X) {w : W}
    (H : (ContinuousMap.id W).Homotopy (.const W w)) :
    Over (ContinuousMap.id _) ((diagonal W f b).comp (ev f (.const W b) w)) := by
  let T := Family f (.const W b)
  let m : C(((I × T) × I) × W,X) :=
    ⟨fun u => run u.1.1.2 u.1.2 (H (u.1.1.1,u.2)),
      ((run_cont.comp continuous_fst.fst.snd).eval continuous_fst.snd).eval
        (H.continuous.comp (continuous_fst.fst.fst.prodMk continuous_snd))⟩
  let L := bundle (constant W f) (.const W b) (fun z : I × T => src z.2)
    (fun z s => m.curry (z,s)) (src_cont.comp continuous_snd) m.curry.continuous
    (by
      intro z
      apply ContinuousMap.ext
      intro u
      change run z.2 0 (H (z.1,u)) = _
      rw [run0]; rfl)
    (by
      intro z
      apply ContinuousMap.ext
      intro u
      change run z.2 1 (H (z.1,u)) = _
      rw [run1]; rfl)
  refine ⟨⟨L,?_,?_⟩,fun _ _ => rfl⟩
  · intro z
    refine equal rfl fun s => ContinuousMap.ext fun u => ?_
    change run z s (H (0,u)) = run z s u
    exact congrArg (run z s) (H.map_zero_left u)
  · intro z
    refine equal rfl fun s => ContinuousMap.ext fun u => ?_
    change run z s (H (1,u)) = run z s w
    exact congrArg (run z s) (H.map_one_left u)

def spaceEquiv (X : Type) [TopologicalSpace X] {w : W}
    (H : (ContinuousMap.id W).Homotopy (.const W w)) : HomotopyEquiv C(W,X) X where
  toFun := ⟨fun g => g w,continuous_eval_const _⟩
  invFun := .const'
  left_inv := by
    let m : C((I × C(W,X)) × W,X) :=
      ⟨fun u => u.1.2 (H (u.1.1,u.2)),
        continuous_fst.snd.eval (H.continuous.comp (continuous_fst.fst.prodMk continuous_snd))⟩
    apply Homotopic.symm
    refine ⟨⟨m.curry,?_,?_⟩⟩
    · intro g
      refine ContinuousMap.ext fun u => ?_
      change g (H (0,u)) = g u
      exact congrArg g (H.map_zero_left u)
    · intro g
      refine ContinuousMap.ext fun u => ?_
      change g (H (1,u)) = g w
      exact congrArg g (H.map_one_left u)
  right_inv := Homotopic.refl _

lemma family_paths [ContractibleSpace W] [SimplyConnectedSpace X] :
    SimplyConnectedSpace C(W,X) := by
  obtain ⟨w,⟨H⟩⟩ := id_nullhomotopic W
  exact (spaceEquiv X H).simplyConnectedSpace


variable {V : Type} [TopologicalSpace V]

omit [LocallyCompactSpace W] in
lemma Over.trans {u v w : C(W,Fibre f b)} (h : Over u v) (l : Over v w) : Over u w := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨L,hL⟩ := l
  refine ⟨H.trans L,?_⟩
  intro t z
  rw [Homotopy.trans_apply]
  split
  · exact hH _ z
  · have e := hH 1 z
    have ev : src (v z) = src (u z) := (congrArg src (H.map_one_left z)).symm.trans e
    exact (hL _ z).trans ev

omit [LocallyCompactSpace W] in
lemma Over.pre {u v : C(W,Fibre f b)} (h : Over u v) (l : C(V,W)) :
    Over (u.comp l) (v.comp l) := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H.compContinuousMap l,fun t z => hH t (l z)⟩

def reindex (f : C(N,X)) (g : C(W,X)) (l : C(V,W)) :
    C(Family f g, Family f (g.comp l)) :=
  bundle (constant V f) (g.comp l) src (fun z s => (run z s).comp l) src_cont
    ((continuous_precomp l).comp ((run_cont.comp continuous_fst).eval continuous_snd))
    (fun z => by rw [run0]; rfl) (fun z => by rw [run1])

def compare (f : C(N,X)) {g : C(W,X)} (P : Path g (.const W b)) (w : W) :
    C(Family f g,Fibre f b) :=
  (ev f (.const W b) w).comp (transport (constant W f) P)

lemma compare_eq (f : C(N,X)) {g : C(W,X)} (P : Path g (.const W b)) (w : W) :
    compare f P w = (transport f (P.map (continuous_eval_const w))).comp (ev f g w) := by
  apply ContinuousMap.ext
  intro z
  refine equal rfl fun s => ?_
  change splice 1 P (fun i => run z (σ i)) (σ s) w =
    splice 1 (fun i => P i w) (fun i => run z (σ i) w) (σ s)
  unfold splice
  dsimp only; split <;> rfl

lemma face_over [LocallyCompactSpace V] [SimplyConnectedSpace X] [PathConnectedSpace W]
    (f : C(N,X)) {g : C(W,X)} (l : C(V,W))
    (P : Path g (.const W b)) (Q : Path (g.comp l) (.const V b)) (w : W) (v : V) :
    Over ((compare f Q v).comp (reindex f g l)) (compare f P w) := by
  have h : Over (compare f P (l v)) (compare f P w) :=
    (ev_over f b (PathConnectedSpace.somePath (l v) w)).pre (transport (constant W f) P)
  refine Over.trans ?_ h
  rw [compare_eq,compare_eq]
  let R : Path (g (l v)) b := Q.map (continuous_eval_const v)
  let S : Path (g (l v)) b := P.map (continuous_eval_const (l v))
  exact (transport_over f (SimplyConnectedSpace.paths_homotopic R S)).pre (ev f g (l v))

omit [LocallyCompactSpace W] in
lemma Over.post {Y : Type} [TopologicalSpace Y] {g : C(N,Y)} {y : Y}
    {u v : C(W,Fibre f b)} (h : Over u v)
    (l : C(Fibre f b,Fibre g y)) (hl : ∀ z, src (l z) = src z) :
    Over (l.comp u) (l.comp v) := by
  obtain ⟨H,hH⟩ := h
  refine ⟨(ContinuousMap.Homotopy.refl l).comp H,fun t z => ?_⟩
  exact (hl _).trans ((hH t z).trans (hl _).symm)

def backMap (f : C(N,X)) {g : C(W,X)} (P : Path g (.const W b)) :
    C(Fibre f b,Family f g) :=
  (transport (constant W f) P.symm).comp (diagonal W f b)

lemma compare_inverse (f : C(N,X)) {g : C(W,X)} (P : Path g (.const W b)) {w : W}
    (H : (ContinuousMap.id W).Homotopy (.const W w)) :
    Over (ContinuousMap.id _) ((backMap f P).comp (compare f P w)) ∧
    Over (ContinuousMap.id _) ((compare f P w).comp (backMap f P)) := by
  constructor
  · exact (round_trip (constant W f) P).trans
      (((diagonal_ev f b H).pre (transport (constant W f) P)).post
        (transport (constant W f) P.symm) (fun _ => rfl))
  · have h := ((round_trip (constant W f) P.symm).pre (diagonal W f b)).post
      (ev f (.const W b) w) (fun _ => rfl)
    rw [Path.symm_symm] at h
    change Over ((ev f (.const W b) w).comp (diagonal W f b))
      ((compare f P w).comp (backMap f P)) at h
    rw [ev_diagonal] at h
    exact h

end Tracks

namespace Join
open Classical
open SerreJoin hiding pull
open P202Specs.SingularChains (face faceInclusion simplexEquiv)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {P Y G : Type} [TopologicalSpace P] [TopologicalSpace Y] [AddCommGroup G]
  {q : ℕ}

/-- Pulling back an integral relative cocycle preserves its vanishing on
the entire inverse image, including all sheets of a covering. -/
lemma pull_cocycle (f : C(P,Y)) {A : Set Y} {V : Co (integers Y) k}
    (hV : cocycle (integers Y) A V) :
    cocycle (integers P) (f ⁻¹' A) (fun s => V (mapped f s)) := by
  refine ⟨fun s hs => hV.1 _ hs,?_⟩
  funext s
  exact congrFun hV.2 (mapped f s)

/-- The pairing with a relative cocycle vanishes on relative boundaries. -/
lemma pairing_zero {B : Set P} {V : Co (integers P) k} (hV : cocycle (integers P) B V)
    {z : ZChain P k} (hz : relZero B z) : SerreJoin.extend (G := ℤ) V z = 0 := by
  obtain ⟨w,hw⟩ := hz
  change supported B (z - SerreJoin.bd P k w) at hw
  let L := SerreJoin.extend (G := ℤ) V
  have small (x : ZChain P k) (h : supported B x) : L x = 0 := by
    rw [SerreJoin.Families.expand x,map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_zsmul,SerreJoin.extend_single,hV.1 s (h s hs),smul_zero,smul_zero]
  have closed : L (SerreJoin.bd P k w) = 0 := by
    rw [SerreJoin.Families.expand w,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro s _
    have e : L (SerreJoin.bd P k (Finsupp.single s 1)) = 0 := by
      rw [SerreJoinCap.bd_single,map_sum]
      simp only [L,map_zsmul,SerreJoin.extend_single,one_smul]
      exact congrFun hV.2 s
    rw [map_zsmul,map_zsmul,e,smul_zero]
  have e := small _ hw
  rwa [map_sub,closed,sub_zero] at e

open SerreJoin.Families (push)

lemma fibre_evaluation {B : Set P} {V : Co (integers P) k}
    (hV : cocycle (integers P) B V) (f : C(X,P)) {c : ZChain X k → G}
    (hc : Presents (relCycle (f ⁻¹' B)) (relZero (f ⁻¹' B)) c) :
    ∃ u : G →+ ℤ, ∀ z, relCycle (f ⁻¹' B) z →
      u (c z) = (push f k z).sum (fun s m => m * V s) := by
  have hc' : Presents (· ∈ ConePair.cycles (f ⁻¹' B) k) (relZero (f ⁻¹' B)) c := by
    simpa only [Presents,ConePair.mem] using hc
  let L := (SerreJoin.extend (G := ℤ) V).comp (push f k).toAddMonoidHom
  obtain ⟨u,hu⟩ := hc'.descend L (fun x y _ _ => map_add L x y) (by
    intro z _ hz
    exact pairing_zero hV (Rows.boundsMap (p := .id P) (f := f) (a := f) (fun _ => rfl) hz))
  exact ⟨u,fun z hz => hu z (ConePair.mem.mpr hz)⟩

attribute [local instance] SerreJoin.Families.simplexT2

/-- Compare families over singular simplices by contracting the parameter
simplex and transporting to y. Path independence on Y makes the comparison
compatible with restriction along every face. -/
theorem transport_exists [SimplyConnectedSpace Y] (R : C(P,Y)) (y : Y) :
    Nonempty (Rows.Transport R y) := by
  have con (i : ℕ) : ContractibleSpace (D i) := P202.SpheresDisks.simplex_contractible i
  choose w hw using fun i => id_nullhomotopic (D i)
  have paths (i : ℕ) : SimplyConnectedSpace C(D i,Y) := Tracks.family_paths
  let L {i : ℕ} (s : S Y i) : Path (DualCells.eval s) (.const (D i) y) :=
    PathConnectedSpace.somePath _ _
  exact ⟨{
    u := fun {i} s => Tracks.compare R (L s) (w i)
    back := fun s => Tracks.backMap R (L s)
    forward := fun _ _ => rfl
    reverse := fun _ _ => rfl
    left := fun {i} s => (Tracks.compare_inverse R (L s) (hw i).some).1
    right := fun {i} s => (Tracks.compare_inverse R (L s) (hw i).some).2
    faces := fun {i} s a => Tracks.face_over R (faceInclusion a)
      (L s) (L (face a s)) (w (i+1)) (w i) }⟩

def complex (R : C(P,Y)) (B : Set P) : Bicomplex where
  C i j := AddCommGrpCat.of (J R B i j)
  h := SerreJoin.h R B
  v := SerreJoin.v R B
  hh := SerreJoin.hh R B
  vv := SerreJoin.vv R B
  hv := SerreJoin.hv R B

lemma closed_iff {R : C(P,Y)} {B : Set P} {i : ℕ} {z : J R B i q} :
    z ∈ (complex R B).closed i q ↔ z ∈ Rows.closed R B i q := by
  cases q <;> rfl

variable {R : C(P,Y)} {B : Set P} {y : Y} {E : Families.Encoding R}
    {T : Rows.Transport R y} {c : ZChain (Fibre R y) q → G}
    {π : ∀ i, J R B i q → ChainsAt Y G i}

def row (h : Rows.Result E B T c π) : Row (complex R B).total Y G q :=
  (complex R B).row q π
    (fun i => by cases q <;> exact h.row i)
    (fun i z hz => h.faces i z (closed_iff.mp hz))

section Cover
variable [LocallyPathConnectedSpace X] (f : C(N,X)) (A : Set N) (b : X)
    (hs : SemilocallySimplyConnected X)

abbrev upstairs := complex (Cover.across f b) (Cover.down f b ⁻¹' A)

def augmentation : (upstairs f A b).Augmentation (pull f (regular b)) A where
  ε n := (Cover.chains f b hs n).symm.toAddMonoidHom.comp
    (SerreJoin.ε (Cover.across f b) (Cover.down f b ⁻¹' A) n)
  onto n z := by
    obtain ⟨x,hx⟩ := SerreJoin.onto (Cover.across f b) (Cover.down f b ⁻¹' A) n
      (Cover.chains f b hs n z)
    refine ⟨x,(Cover.support_iff f b hs A _).mpr ?_⟩
    rw [map_sub,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply]
    exact hx
  horizontal n z := by
    apply (Cover.support_iff f b hs A _).mpr
    rw [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply]
    exact (SerreJoin.horizontal (Cover.across f b) (Cover.down f b ⁻¹' A) n z).symm ▸
      (FlagComparison.sup_zero (A := Cover.down f b ⁻¹' A) (n := n))
  vertical n z := by
    apply (Cover.support_iff f b hs A _).mpr
    rw [map_sub,Cover.boundary_chains]
    simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply]
    exact SerreJoin.vertical _ _ n z
  exact₀ n z hz := by
    have e := (Cover.support_iff f b hs A _).mp hz
    rw [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply] at e
    exact SerreJoin.exact₀ _ _ _ _ e
  exactS := SerreJoin.exactS (Cover.across f b) (Cover.down f b ⁻¹' A)

lemma chains_augmentation (n : ℕ) (z : (upstairs f A b).C 0 n) :
    Cover.chains f b hs n ((augmentation f A b hs).ε n z) =
      SerreJoin.ε (Cover.across f b) (Cover.down f b ⁻¹' A) n z :=
  (Cover.chains f b hs n).apply_symm_apply _

end Cover

/-- Totalize the homotopy over a finite square containing all the
bidegrees in question and their two faces. -/
def homotopySum (n : ℕ) {p : ℕ} (H : SerreJoinCap.Family R B p) :
    (complex R B).Grid →+ ZChain Y p where
  toFun x := ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), H i j (x i j)
  map_zero' := by simp
  map_add' _ _ := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]

lemma homotopy_put {p i j n : ℕ} (H : SerreJoinCap.Family R B p)
    (hi : i ≤ n) (hj : j ≤ n) (z : J R B i j) :
    homotopySum n H ((complex R B).put i j z) = H i j z := by
  let K := complex R B
  change (∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1), H a b (K.put i j z a b)) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),K.put_self]
    intro b _ hb
    rw [K.put_other i j z i b (.inr hb),map_zero]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    rw [K.put_other i j z a b (.inl ha),map_zero]

def hPart (D : Bicomplex) (x : D.Grid) : D.Grid := fun a b => D.h a b (x (a+1) b)
def vPart (D : Bicomplex) (x : D.Grid) : D.Grid := fun a b => D.v a b (x a (b+1))

lemma homotopy_horizontal {p n : ℕ} (H : SerreJoinCap.Family R B p)
    (i j : ℕ) (he : i+j = n) (z : J R B i j) :
    homotopySum n H (hPart (complex R B) ((complex R B).put i j z)) =
      SerreJoinCap.horizontal H i j z := by
  let K := complex R B
  cases i with
  | zero =>
    have e : hPart K (K.put 0 j z) = 0 := by
      funext a b
      rw [hPart,K.put_other 0 j z (a+1) b (.inl (by omega)),map_zero]
      rfl
    rw [e,map_zero]
    rfl
  | succ i =>
    have e : hPart K (K.put (i+1) j z) = K.put i j (K.h i j z) := by
      funext a b
      rw [hPart]
      by_cases h : a = i ∧ b = j
      · rw [h.1,h.2,K.put_self,K.put_self]
      rw [K.put_other (i+1) j z (a+1) b (by omega),map_zero,
        K.put_other i j _ a b (by omega)]
    rw [e,homotopy_put H (by omega) (by omega)]
    rfl

lemma homotopy_vertical {p n : ℕ} (H : SerreJoinCap.Family R B p)
    (i j : ℕ) (he : i+j = n) (z : J R B i j) :
    homotopySum n H (vPart (complex R B) ((complex R B).put i j z)) =
      SerreJoinCap.vertical H i j z := by
  let K := complex R B
  cases j with
  | zero =>
    have e : vPart K (K.put i 0 z) = 0 := by
      funext a b
      rw [vPart,K.put_other i 0 z a (b+1) (.inr (by omega)),map_zero]
      rfl
    rw [e,map_zero]
    rfl
  | succ j =>
    have e : vPart K (K.put i (j+1) z) = K.put i j (K.v i j z) := by
      funext a b
      rw [vPart]
      by_cases h : a = i ∧ b = j
      · rw [h.1,h.2,K.put_self,K.put_self]
      rw [K.put_other i (j+1) z a (b+1) (by omega),map_zero,
        K.put_other i j _ a b (by omega)]
    rw [e,homotopy_put H (by omega) (by omega)]
    rfl

lemma homotopy_boundary {p n : ℕ} (H : SerreJoinCap.Family R B p)
    (i j : ℕ) (he : i+j = n) (z : J R B i j) :
    homotopySum n H ((complex R B).boundary ((complex R B).put i j z)) =
      SerreJoinCap.horizontal H i j z + SerreJoinCap.vertical H i j z := by
  let K := complex R B
  rw [show K.boundary (K.put i j z) = hPart K (K.put i j z) + vPart K (K.put i j z)
        from rfl,map_add,homotopy_horizontal H i j he,homotopy_vertical H i j he]

open Coefficients (applyCoeff signed cls)

def signedRow (e : ∀ i, J R B i k →+ ZChain Y i) (p : ℕ) :
    (complex R B).Grid →+ ZChain Y p where
  toFun x := (-1 : ℤ)^(p*k) • e p (x p k)
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add]

lemma signedRow_put (e : ∀ i, J R B i k →+ ZChain Y i) (p i j : ℕ)
    (he : i+j = p+k) (z : J R B i j) :
    signedRow e p ((complex R B).put i j z) = SerreJoinCap.row e p i j z := by
  change (-1 : ℤ)^(p*k) • e p ((complex R B).put i j z p k) = _
  by_cases a : i = p
  · subst i
    have b : j = k := by omega
    subst j
    rw [Bicomplex.put_self]
    simp [SerreJoinCap.row]
  rw [Bicomplex.put_other _ _ _ _ _ _ (.inl (Ne.symm a)),map_zero,smul_zero]
  simp [SerreJoinCap.row,a]

lemma apply_signed (u : G →+ ℤ) (n p : ℕ) (z : ChainsAt Y G p) :
    applyCoeff (signed u n) Y p z = (-1 : ℤ)^n • applyCoeff u Y p z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | single s m =>
    rw [Coefficients.apply_single,Coefficients.apply_single,Finsupp.smul_single]
    rfl

lemma row_evaluation (h : Rows.Result E B T c π) {V : Co (integers P) q}
    (hV : cocycle (integers P) B V) (u : G →+ ℤ)
    (hu : ∀ z, relCycle (forget R y ⁻¹' B) z →
      u (c z) = (push (forget R y) q z).sum (fun s m => m * V s))
    (e : ∀ i, J R B i q →+ ZChain Y i)
    (he : ∀ i (s : SerreJoin.Simplex R i q), e i (gen B s) = Finsupp.single s.σ (V s.τ))
    (p : ℕ) (x : (complex R B).Grid) (hx : x ∈ (complex R B).total.vertical p q) :
    signedRow e p x = applyCoeff (signed u (p*q)) Y p ((row h).top p x) := by
  have hz := closed_iff.mp (((complex R B).vertical_iff _ _ _).mp hx).2
  rw [apply_signed,Coefficients.apply_formula]
  exact congrArg (fun z : ZChain Y p => (-1 : ℤ)^(p*q) • z)
    (h.evaluate V hV.1 u hu p (e p) (he p) (x p q) hz).symm

section LiftCap
variable [LocallyPathConnectedSpace X] {f : C(N,X)} {A : Set N} {b : X}
    (hs : SemilocallySimplyConnected X) [PathConnectedSpace (Total b)]
    {U : Co (integers N) k}

omit [PathConnectedSpace (Total b)] in
lemma lifted_put (U : Co (integers N) k) (p i j : ℕ)
    (he : i+j = p+k) (z : (upstairs f A b).C i j) :
    (upstairs f A b).liftedCap (augmentation f A b hs) hs U p
        ((upstairs f A b).put i j z) =
    SerreJoinCap.aug (R := Cover.across f b) (B := Cover.down f b ⁻¹' A)
      (fun s => U (mapped (Cover.down f b) s)) p i j z := by
  let K := upstairs f A b
  change liftChains b p hs (project f (regular b) (Nat.add_comm k p) U
    ((augmentation f A b hs).ε (p+k) (K.put i j z 0 (p+k)))) = _
  by_cases a : i = 0
  · subst i
    have h : j = p+k := by omega
    subst j
    rw [K.put_self,Cover.lift_project,Cover.capUp_eq,chains_augmentation]
    rw [SerreJoinCap.aug,dite_eq_left rfl,dite_eq_left (Nat.add_comm k p)]
  rw [K.put_other _ _ _ _ _ (.inl (Ne.symm a)),map_zero,map_zero,map_zero]
  simp [SerreJoinCap.aug,a]

variable {y₀ : Total b} {E₀ : Families.Encoding (Cover.across f b)}
  {T₀ : Rows.Transport (Cover.across f b) y₀}
  {c₀ : ZChain (Fibre (Cover.across f b) y₀) k → G}
  {π₀ : ∀ i, J (Cover.across f b) (Cover.down f b ⁻¹' A) i k → ChainsAt (Total b) G i}

set_option maxHeartbeats 1000000 in
/-- The two augmentations of front cap agree in homology. The homotopy
on the boundary cancels on the entire filtered total cycle. -/
lemma cap (h : Rows.Result E₀ (Cover.down f b ⁻¹' A) T₀ c₀ π₀)
    (hU : cocycle (integers N) A U) (u : G →+ ℤ)
    (hu : ∀ z, relCycle (forget (Cover.across f b) y₀ ⁻¹' (Cover.down f b ⁻¹' A)) z →
      u (c₀ z) = (push (forget (Cover.across f b) y₀) k z).sum
        (fun s m => m * U (mapped (Cover.down f b) s)))
    (p : ℕ) (x : (upstairs f A b).Grid) (hx : x ∈ (upstairs f A b).total.cycles (p+k) (p+1)) :
    cls (Total b) ℤ p (((row h).top p x).sum fun s m =>
        Finsupp.single s ((-1 : ℤ)^(p*k) * u m)) =
      Regular.target b hs p (project f (regular b) (Nat.add_comm k p) U
        (((upstairs f A b).resolution (augmentation f A b hs)).ε (p+k) x)) := by
  have hv := pull_cocycle (Cover.down f b) hU
  obtain ⟨e,he,hom⟩ := SerreJoinCap.comparison (Cover.across f b) _ _ hv
  obtain ⟨H,hH⟩ := hom p
  refine (upstairs f A b).cap_formula (augmentation f A b hs) hs U (row h) u p
    (signedRow e p) (homotopySum (p+k) H) (row_evaluation h hv u hu e he p) ?_ x hx
  intro i j hij hi z
  dsimp only
  obtain ⟨w,hw⟩ := hH i j hij hi z
  refine ⟨w,?_⟩
  rw [Coefficients.diff_eq,lifted_put hs U p i j hij,signedRow_put e p i j hij,
    homotopy_boundary H i j hij,← sub_sub]
  exact hw

end LiftCap

section Edge
open SubgroupCover P202.Topology.SubgroupCoverConstruction
open P202.Topology.MappingCylinder
variable [LocallyPathConnectedSpace X] (f : C(N,X)) (b : X)
    (hs : SemilocallySimplyConnected X)

abbrev origin (b : X) : Total b := basepoint ⊥

def projection : C(Total b,X) := ⟨endpoint ⊥,endpoint_continuous ⊥ hs⟩

variable [PathConnectedSpace X]
lemma covers : IsCoveringMap (projection b hs) :=
  P202.Topology.covering_to_library (covering X hs b ⊥)

/-- Reversal followed by lifting with prescribed final sheet identifies
the actual homotopy fibres, preserving their projections to N. -/
def liftHomeo : Fibre f b ≃ₜ Fibre (Cover.across f b) (origin b) :=
  (Upstairs.fibreHomeo f (projection b hs) (covers b hs) (origin b)).symm

variable {f b} {W : Type} [TopologicalSpace W]

def lifted (j : C(W,Fibre f b)) : C(W,Fibre (Cover.across f b) (origin b)) :=
  ⟨fun x => liftHomeo f b hs (j x),(liftHomeo f b hs).continuous.comp j.continuous⟩

/-- Compare the lift used in the homeomorphism with the canonical prefix
lift of the reversed path. This fixes the sheet of the edge map. -/
lemma sheet_label (j : C(W,Fibre f b)) (x : W) :
    Cover.across f b (forget (Cover.across f b) (origin b) (lifted hs j x)) = mkClass ⊥ (Edge.label j x) := by
  let γ := (Edge.sweep j).evalAt x
  let L := Upstairs.liftTrack f (projection b hs) (covers b hs) (origin b)
  obtain ⟨hγ,h₀,h₁,hp⟩ := prefixLift X hs b _ ⊥ γ
  have e : (fun t : I => L (t,j x)) = prefixClasses ⊥ γ := by
    apply (covers b hs).eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const)) hγ _ 0
    · exact (Upstairs.lift_end f _ _ _ _).trans h₀.symm
    funext t
    have h := Upstairs.lift_projects f (projection b hs) (covers b hs) (origin b)
      (j x) (unitInterval.symm t)
    rw [unitInterval.symm_symm] at h
    exact h.trans (hp t).symm
  exact (congrFun e 1).trans h₁

lemma upstairs_simplex (j : C(W,Fibre f b)) (s : S W q) :
    Cover.upstairs f b (⟨mapped (Edge.down j) s,Edge.label j (pt s)⟩ : Cover.Sheets f b q) =
      mapped ((forget (Cover.across f b) (origin b)).comp (lifted hs j)) s := by
  let t := mapped (f.comp (Edge.down j)) s
  let g := (Cover.across f b).comp ((forget (Cover.across f b) (origin b)).comp ((lifted hs j).comp
    (DualCells.eval s)))
  have e : liftMap t (Edge.label j (pt s)) = g := by
    apply same_lift hs
    · intro x
      exact ((forget (Cover.across f b) (origin b) (lifted hs j (DualCells.eval s x))).property)
    · exact (lift_base (⟨t,Edge.label j (pt s)⟩ : Label b q)).trans
        (sheet_label hs j (pt s)).symm
  apply (simplexEquiv _ _).injective
  ext x : 1
  exact Subtype.ext (Prod.ext rfl (DFunLike.congr_fun e x))

variable {A : Set N} {j : C(Disk f A b,Fibre f b)}

lemma chains_include (z : ZChain (Disk f A b) q) :
    Cover.chains f b hs q (includeChain f A b j z) =
      push (forget (Cover.across f b) (origin b)) q (push (lifted hs j) q z) := by
  rw [Edge.inclusion,Rows.comp,Families.expand z,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul,map_zsmul,map_zsmul,Edge.onSingle,Edge.entry,
    Cover.one_sheet,Families.push_single,upstairs_simplex]

lemma lifted_rim (hj : Extends f A b j) :
    Topology.IsEmbedding ((lifted hs j).comp (bottom (pointMap _))) ∧
    Set.range ((lifted hs j).comp (bottom (pointMap _))) =
      forget (Cover.across f b) (origin b) ⁻¹' (Cover.down f b ⁻¹' A) := by
  obtain ⟨he,hr⟩ := ConePair.boundary_embedding hj
  refine ⟨(liftHomeo f b hs).isEmbedding.comp he,?_⟩
  ext z
  obtain ⟨w,rfl⟩ := (liftHomeo f b hs).surjective z
  change (∃ x, liftHomeo f b hs ((j.comp (bottom (pointMap _))) x) = liftHomeo f b hs w) ↔
    w ∈ (forget f b) ⁻¹' A
  simp only [(liftHomeo f b hs).injective.eq_iff]
  exact Set.ext_iff.mp hr w

lemma lift_cycle (hj : Extends f A b j) {z : ZChain (Disk f A b) q}
    (hz : relCycle (rim (BoundaryFibre f A b)) z) :
    relCycle (forget (Cover.across f b) (origin b) ⁻¹' (Cover.down f b ⁻¹' A))
      (push (lifted hs j) q z) := by
  obtain ⟨he,hr⟩ := lifted_rim hs hj
  rw [← hr]
  cases q with
  | zero => trivial
  | succ q =>
    obtain ⟨w,hw⟩ := (ConePair.support_iff (bottom_closedEmbedding (pointMap _)).isEmbedding _).mp hz
    change supported _ (SerreJoin.bd _ q _)
    rw [Rows.natural]
    apply (ConePair.support_iff he _).mpr
    refine ⟨w,?_⟩
    exact (Rows.comp _ _ w).symm.trans (congrArg (push (lifted hs j) q) hw)

lemma disk_presentation {r : HomotopyEquiv N X}
    {j : C(Disk r.toFun A b,Fibre r.toFun b)} (hj : Extends r.toFun A b j)
    {c : ZChain (Fibre (Cover.across r.toFun b) (origin b)) q → G}
    (hc : Presents
      (relCycle (forget (Cover.across r.toFun b) (origin b) ⁻¹' (Cover.down r.toFun b ⁻¹' A)))
      (relZero (forget (Cover.across r.toFun b) (origin b) ⁻¹' (Cover.down r.toFun b ⁻¹' A))) c) :
    Presents (relCycle (rim (BoundaryFibre r.toFun A b)))
      (relZero (rim (BoundaryFibre r.toFun A b))) (fun z => c (push (lifted hs j) q z)) := by
  let : ContractibleSpace (Disk r.toFun A b) := ⟨⟨retractEquivalence (pointMap _)⟩⟩
  have hf : ContractibleSpace (Fibre r.toFun b) :=
    (contractible_iff_id_nullhomotopic _).mpr (Tracks.equivNull r b)
  have ht := (liftHomeo r.toFun b hs).contractibleSpace_iff.mp hf
  obtain ⟨he,hr⟩ := lifted_rim hs hj
  rw [← hr] at hc
  exact ConePair.pull_pair (bottom_closedEmbedding _).isEmbedding he hc

end Edge

lemma sum0_eq (z : ChainsAt Y G 0) :
    Coefficients.sum0 Y G z = z.sum (fun _ m => m) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | single s m => rw [Coefficients.sum0_single,Finsupp.sum_single_index (by rfl)]
  | add x y hx hy =>
    rw [map_add,hx,hy,Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl)]

lemma cast_include {f : C(N,X)} {A : Set N} {b : X} (j : C(Disk f A b,Fibre f b)) {n : ℕ}
    (e : q = n) (z : ZChain (Disk f A b) q) :
    cast (congrArg (Cn (pull f (regular b))) e) (includeChain f A b j z) =
      includeChain f A b j (cast (congrArg (ZChain (Disk f A b)) e) z) := by
  subst n
  rfl

section EdgeAssembly
variable [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    {f : C(N,X)} {A : Set N} {b : X} [PathConnectedSpace (Total b)]
    (hs : SemilocallySimplyConnected X) {j : C(Disk f A b,Fibre f b)}
    {E₀ : Families.Encoding (Cover.across f b)}
    {T₀ : Rows.Transport (Cover.across f b) (origin b)}
    {c₀ : ZChain (Fibre (Cover.across f b) (origin b)) q → G}
    {π₀ : ∀ i, J (Cover.across f b) (Cover.down f b ⁻¹' A) i q → ChainsAt (Total b) G i}

/-- A vertical cycle in column zero represents the class of the actual
cone inclusion with the sheet specified by its reversed path. -/
lemma edge (h : Rows.Result E₀ (Cover.down f b ⁻¹' A) T₀ c₀ π₀)
    (hj : Extends f A b j) (z : ZChain (Disk f A b) q)
    (hz : relCycle (rim (BoundaryFibre f A b)) z) :
    ∃ x ∈ (upstairs f A b).total.cycles (0+q) 1,
      Coefficients.sum0 (Total b) G ((row h).top 0 x) = c₀ (push (lifted hs j) q z) ∧
      onSet (pull f (regular b)) A
        (((upstairs f A b).resolution (augmentation f A b hs)).ε (0+q) x -
          includeChain f A b j (cast (congrArg (ZChain (Disk f A b)) (Nat.zero_add q).symm) z)) := by
  obtain ⟨w,hw,hm,he⟩ := h.edge _ (lift_cycle hs hj hz)
  rw [← cast_include j (Nat.zero_add q).symm z]
  refine (upstairs f A b).edge_representative (augmentation f A b hs) (row h) _ _
    w (closed_iff.mpr hw) ?_ ?_
  · change Coefficients.sum0 (Total b) G (π₀ 0 ((upstairs f A b).put 0 q w 0 q)) = _
    rw [Bicomplex.put_self,sum0_eq]
    exact hm
  · apply (Cover.support_iff f b hs A _).mpr
    rw [map_sub,chains_augmentation,chains_include]
    exact he

end EdgeAssembly

open P202.Topology.MappingCylinder
set_option maxHeartbeats 2200000 in
/-- The column filtration of the relative singular join complex gives
the comparison over the universal cover. Horizontal augmentation
resolves the pulled-back regular system. In each vertical degree we
use the same fibre group for the cone, the edge and every base simplex. -/
theorem geometry : geometricConstruction := by
  intro N X _ _ _ _ _ _ r A b _ hs k U hU j hj
  have : PathConnectedSpace X := (Covering.cw X).2.1
  let R := Cover.across r.toFun b
  let B := Cover.down r.toFun b ⁻¹' A
  let y := origin b
  obtain ⟨T⟩ := transport_exists R y
  obtain ⟨E,_⟩ := (Families.present R).2
  choose G c hc using ConePair.presentation (forget R y ⁻¹' B)
  choose π hπ using fun q => Rows.present E B T (c q) (hc q)
  have hpair (q : ℕ) := disk_presentation hs hj (hc q)
  have : ContractibleSpace (Disk r.toFun A b) := ⟨⟨retractEquivalence (pointMap _)⟩⟩
  choose red hred _ using fun q =>
    ConePair.suspension (bottom_closedEmbedding (pointMap _)).isEmbedding (hpair (q+1))
  obtain ⟨u,hu⟩ := fibre_evaluation (pull_cocycle (Cover.down r.toFun b) hU)
    (forget R y) (hc k)
  exact ⟨{
    K := (complex R B).total
    resolution := (complex R B).resolution (augmentation r.toFun A b hs)
    G := G
    fibre := fun q z => c q (push (lifted hs j) q z)
    pair := hpair
    red := red
    suspension := hred
    row := fun q => row (hπ q)
    edge := fun q => edge hs (hπ q) hj
    value := u
    cap := cap hs (hπ k) hU u hu }⟩

end Join

/-- Relative Serre comparison, identification of the dual fibre class
and collapse for the thickening. -/
theorem thickFibre : statement := ofGeometry Join.geometry

end IndexGeometry.TOP08.ThickFibre
