import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedArc
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddNullCollars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddNullRound
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddNullExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddNullStable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddNullCancel

noncomputable section
namespace IndexGeometry.TOP08.OddNullTrace
open GEO12 IndexGeometry.TOP08.Geometry IntersectionSpec Quadratic P202Specs.Topology
open JointTopology.Homotopy.HCover.Spec OddNullTraceSpec
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {F : Family} (t : Trace F)

theorem extendsOfComparison (h : Comparison t) : DoubleTraceSpec.Extends t.data := by
  obtain ⟨D,N,bij,cont,_,edge,_⟩ := h
  refine ⟨D,?_,cont,edge⟩
  intro x u v huv
  have e : ((u,0) : E t.T.dim × E F.P.dim) = (v,0) :=
    (bij x).injective (congrArg (fun a : E (W F).dim => a + N x 0) huv)
  exact congrArg Prod.fst e

theorem labels (p : F.P × F.P) (a : Pi1 (W F) F.b) :
    DoubleTraceSpec.label t.data p a ↔ prepend a (F.lift p.2) = F.lift p.1 := by
  change prepend a (t.lift (t.j.incl p.2)) = t.lift (t.j.incl p.1) ↔ _
  rw [t.rim,t.rim]

theorem represents_iff (r : Finset (F.P × F.P)) (a : Labels F) :
    DoubleTraceSpec.Represents t.data r a ↔ Represents F r a := by
  constructor
  · rintro ⟨h,u⟩
    exact ⟨fun p hp => ⟨(h p hp).1,(labels t p _).mp (h p hp).2⟩,u⟩
  · rintro ⟨h,u⟩
    exact ⟨fun p hp => ⟨(h p hp).1,(labels t p _).mpr (h p hp).2⟩,u⟩

theorem vanishing (hg : DoubleTraceSpec.Generic t.data) (hc : Comparison t) :
    (∃ r a, Represents F r a) ∧ ∀ r a, Represents F r a → total F r a = 0 := by
  obtain ⟨⟨r,a,h⟩,v⟩ := DoubleTrace.boundary t.data hg
  exact ⟨⟨r,a,(represents_iff t r a).mp h⟩,fun s b hs =>
    (v s b ((represents_iff t s b).mpr hs)).2 (extendsOfComparison t hc)⟩

open FramedSumSpec FramedCollar
variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {n : ℕ}

/-- Reverse the relative contraction and retract onto the bottom and sides.
The resulting lift on the top disk is a cap. The straight homotopy in
the cylinder fixes its rim, including its parametrization. -/
theorem cap {a : Fin n → Core S R b} {c : Core S R b} (h : SumCore a [] c) :
    ∃ (g : C(Disk P.dim, Total b)) (L : C(Time × Disk P.dim,X)),
      (∀ x, g (S.rim x) = c.lift x) ∧
      (∀ y, L (0,y) = c.fill y ∧ L (1,y) = R.f (down (g y))) ∧
      ∀ s x, L (s,S.rim x) = c.fill (S.rim x) := by
  cases h with
  | nil _ z p rel hl hf =>
    obtain ⟨H,K,edge⟩ := rel
    let B : C(Time × P,Total b) := ⟨fun q => H (unitInterval.symm q.1,q.2),by fun_prop⟩
    have seam (x) : (ContinuousMap.const (Disk P.dim) p) (S.rim x) = B (0,x) := by
      simp [B,hl]
    obtain ⟨u,bot,side⟩ := extend_disk S _ B seam
    obtain ⟨r,fix⟩ := retract_wall P.dim
    let w : C(Disk P.dim,Wall P.dim) := ⟨fun y => r (1,y),by fun_prop⟩
    have rim (x) : (w (S.rim x)).val = (1,S.rim x) := by
      have hx : S.rim x ∈ Set.range S.rim := Set.mem_range_self x
      rw [S.boundary] at hx
      exact congrArg Subtype.val (fix ⟨(1,S.rim x),Or.inr hx⟩)
    have agree (q : Wall P.dim) :
        K (unitInterval.symm q.val.1,q.val.2) = R.f (down (u q)) := by
      rcases q.property with h0|h1
      · rw [bot q h0,h0,unitInterval.symm_zero,K.apply_one,hf]
        rfl
      · have hz : q.val.2 ∈ Set.range S.rim := by rw [S.boundary]; exact h1
        obtain ⟨x,hx⟩ := hz
        rw [side q x hx.symm,← hx]
        exact edge _ _
    let d := fun y => unitInterval.symm (w y).val.1
    let v := fun y => (w y).val.2
    let time : Time × Disk P.dim → Time := fun q =>
      ⟨q.1.val * (d q.2).val, mul_nonneg q.1.property.1 (d q.2).property.1,
        (mul_le_of_le_one_right q.1.property.1 (d q.2).property.2).trans q.1.property.2⟩
    let disk : Time × Disk P.dim → Disk P.dim := fun q =>
      ⟨(1-q.1.val) • q.2.val + q.1.val • (v q.2).val,
        convex_closedBall (0 : E (P.dim+1)) 1 q.2.property (v q.2).property
          (sub_nonneg.mpr q.1.property.2) q.1.property.1 (sub_add_cancel _ _)⟩
    have ct : Continuous time := by unfold time d; fun_prop
    have cd : Continuous disk := by unfold disk v; fun_prop
    let L : C(Time × Disk P.dim,X) :=
      ⟨fun q => K (time q,disk q),K.continuous.comp (ct.prodMk cd)⟩
    refine ⟨u.comp w,L,?_,?_,?_⟩
    · intro x
      rw [ContinuousMap.comp_apply,side _ x (congrArg Prod.snd (rim x))]
      simp [B,rim]
    · intro y
      have t0 : time (0,y) = 0 := Subtype.ext (by simp [time])
      have t1 : time (1,y) = d y := Subtype.ext (by simp [time])
      have d0 : disk (0,y) = y := Subtype.ext (by simp [disk])
      have d1 : disk (1,y) = v y := Subtype.ext (by simp [disk])
      change K (time (0,y),disk (0,y)) = _ ∧ K (time (1,y),disk (1,y)) = _
      rw [t0,t1,d0,d1,K.apply_zero]
      exact ⟨rfl,agree (w y)⟩
    · intro s x
      have ts : time (s,S.rim x) = 0 := Subtype.ext (by simp [time,d,rim])
      have ds : disk (s,S.rim x) = S.rim x := by
        apply Subtype.ext
        simp [disk,v,rim,← add_smul]
      change K (time (s,S.rim x),disk (s,S.rim x)) = _
      rw [ts,ds,K.apply_zero]

theorem capJoined (h : Null F) :
    ∃ (c : Core F.sphere F.R F.b) (g : C(Disk F.S.dim,Total F.b))
      (L : C(Time × Disk F.S.dim,F.X)),
      SumCore F.core (List.ofFn fun i : Fin F.n => (i,1,false)) c ∧
      (∀ x, g (F.sphere.rim x) = c.lift x) ∧
      (∀ y, L (0,y) = c.fill y ∧ L (1,y) = F.R.f (down (g y))) ∧
      ∀ s x, L (s,F.sphere.rim x) = c.fill (F.sphere.rim x) := by
  obtain ⟨c,joined,hc⟩ := h
  obtain ⟨g,L,hg,hL,hs⟩ := cap hc
  exact ⟨c,g,L,joined,hg,hL,hs⟩

open JointTopology.Homotopy

def index (F : Family) (x : F.P) : Fin F.n :=
  ((Equiv.ofBijective _ F.union).symm x).1

theorem separate (emb : ∀ i, Function.Injective (F.g ∘ F.e i))
    {p : F.P × F.P} (hp : p ∈ hits F) : index F p.1 ≠ index F p.2 := by
  let e := Equiv.ofBijective _ F.union
  intro h
  have he : (e.symm p.1).1 = (e.symm p.2).1 := h
  have eq : F.g (F.e (e.symm p.1).1 (e.symm p.1).2) =
      F.g (F.e (e.symm p.2).1 (e.symm p.2).2) := by
    change F.g (e (e.symm p.1)) = F.g (e (e.symm p.2))
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact hp.2
  rw [he] at eq
  exact hp.1 (e.symm.injective (Prod.ext he (emb _ eq)))

/-- Each translated lift is obtained by prepending the inverse of
the right coefficient. The two coefficients need not agree. -/
theorem translated {u v : Total b} {a : Pi1 R.M b} (h : prepend a v = u)
    (g l : Pi1 R.M b) :
    prepend (g⁻¹ * a * l) (prepend l⁻¹ v) = prepend g⁻¹ u := by
  have pm (i j : Pi1 R.M b) (x : Total b) :
      prepend (i*j) x = prepend i (prepend j x) := HCover.prepend_mul i j x
  rw [← pm,mul_assoc,mul_inv_cancel,mul_one,pm,h]

def Construction : Prop :=
  ∀ F : Family, (∀ i, Compatible F i) → Null F →
    ∃ t : Trace F, Punctured t ∧ ProductEnds t ∧ Capped t ∧ Comparison t ∧
      DoubleTraceSpec.Generic t.data

theorem conclusionOfConstruction (build : Construction) : conclusion := by
  intro F h n
  obtain ⟨t,p,e,c,a,g⟩ := build F h n
  exact ⟨⟨t,p,e,c,a,g⟩,vanishing t g a⟩

namespace Tree
open OddNullExtensionSpec (Bounds Cut Cuts)

/-- Work in the homotopy fiber over a single point for all branches.
Projection gives the map to the ambient cover, evaluation the contraction. -/
abbrev Fiber (R : NormalMapSpec.Representative m A) (b : R.M) (p : X) :=
  {z : Total b × C(Time,X) // z.2 0 = R.f (down z.1) ∧ z.2 1 = p}

variable {p : X} {c d : Core S R b}

abbrev Cone (c : Core S R b) (p : X) :=
  c.fill.Homotopy (ContinuousMap.const _ p)

def decorate {Z : Type} [TopologicalSpace Z] (u : C(Z,Total b))
    (K : C(Z × Time,X)) (e : ∀ x, K (x,0) = R.f (down (u x))) (f : ∀ x, K (x,1) = p) :
    C(Z,Fiber R b p) :=
  ⟨fun x => ⟨(u x,K.curry x),e x,f x⟩,
    (u.continuous.prodMk K.curry.continuous).subtype_mk _⟩

def rim (U : Cone c p) : C(P,Fiber R b p) :=
  decorate c.lift ⟨fun z => U (z.2,S.rim z.1),by fun_prop⟩
    (fun x => (U.apply_zero _).trans (c.edge x)) (fun _ => U.apply_one _)

theorem rim_ext (U : Cone c p) (V : Cone d p) (x y : P)
    (h : c.lift x = d.lift y)
    (e : ∀ s, U (s,S.rim x) = V (s,S.rim y)) : rim U x = rim V y := by
  apply Subtype.ext
  exact Prod.ext h (ContinuousMap.ext e)

/-- Across a cylinder, first retrace the disk homotopy from time t
to zero and then follow U. Give these two pieces lengths t and 1
before rescaling, to preserve the original parametrization at t = 0. -/
theorem transport (U : Cone c p) (h : Related c d) :
    ∃ V : Cone d p, (rim U).Homotopic (rim V) := by
  obtain ⟨H,K,edge⟩ := h
  let a : Time × Time → ℝ := fun z => z.1.val - z.2.val * (1 + z.1.val)
  let B : C((Time × Time) × Disk P.dim,X) :=
    ⟨fun z => if 0 ≤ a z.1 then K.extend (a z.1) z.2 else U.extend (-a z.1) z.2,
      continuous_if_le continuous_const (by unfold a; fun_prop)
        (K.continuous.comp (by unfold a; fun_prop)).continuousOn
        (U.continuous.comp (by unfold a; fun_prop)).continuousOn
        (fun z hz => by rw [← hz]; simp)⟩
  have start (t : Time) (y) : B ((t,0),y) = K (t,y) := by
    simp only [B,ContinuousMap.coe_mk,a,show (0 : Time).val = 0 from rfl,zero_mul,sub_zero,
      ite_eq_left t.property.1]
    exact K.extend_apply_of_mem_I t.property _
  have finish (t : Time) (y) : B ((t,1),y) = p := by
    have he : a (t,1) = -1 := by simp [a]
    simp [B,he]
  have zero (s : Time) (y) : B ((0,s),y) = U (s,y) := by
    by_cases hs : s = 0
    · subst s
      rw [start,K.apply_zero,U.apply_zero]
    have neg : ¬ 0 ≤ -s.val := by
      have hne : s.val ≠ 0 := fun h => hs (Subtype.ext h)
      exact not_le.mpr (neg_lt_zero.mpr (lt_of_le_of_ne s.property.1 (Ne.symm hne)))
    simp only [B,ContinuousMap.coe_mk,a,show (0 : Time).val = 0 from rfl,add_zero,mul_one,
      zero_sub,ite_eq_right neg,neg_neg]
    exact U.extend_apply_of_mem_I s.property _
  let V : Cone d p :=
    ⟨⟨fun z => B ((1,z.1),z.2),by fun_prop⟩,fun y => (start 1 y).trans (K.apply_one y),
      fun y => finish 1 y⟩
  let G : C(Time × P,Fiber R b p) :=
    decorate H.toContinuousMap
      ⟨fun z => B ((z.1.1,z.2),S.rim z.1.2),by fun_prop⟩
      (fun z => (start z.1 _).trans (edge _ _)) (fun z => finish z.1 _)
  refine ⟨V,⟨G,?_,?_⟩⟩
  · intro x
    exact Subtype.ext (Prod.ext (H.apply_zero x) (ContinuousMap.ext fun s => zero s _))
  · intro x
    exact Subtype.ext (Prod.ext (H.apply_one x) rfl)

variable {Y : Type} [TopologicalSpace Y]

theorem bounds_of_homotopic {u v : C(P,Y)} (h : u.Homotopic v) (e : Bounds S v) :
    Bounds S u := by
  obtain ⟨g,hg⟩ := e
  obtain ⟨H⟩ := h.symm
  obtain ⟨f,_,side⟩ := extend_disk S g H.toContinuousMap
    (fun x => (hg x).trans (H.apply_zero x).symm)
  obtain ⟨r,fix⟩ := retract_wall P.dim
  refine ⟨⟨fun y => f (r (1,y)),by fun_prop⟩,fun x => ?_⟩
  have hx : S.rim x ∈ Set.range S.rim := Set.mem_range_self x
  rw [S.boundary] at hx
  let q : Wall P.dim := ⟨(1,S.rim x),Or.inr hx⟩
  change f (r q.val) = _
  rw [fix q]
  exact (side q x rfl).trans (H.apply_one x)

/-- The empty word bounds in the homotopy fiber for *any* chosen
contraction of its target disk, including restrictions from a parent. -/
theorem bounds_nil {a : Fin n → Core S R b} (h : SumCore a [] c) (U : Cone c p) :
    Bounds S (rim U) := by
  cases h with
  | nil _ z q rel hl hf =>
    obtain ⟨V,e⟩ := transport U rel
    apply bounds_of_homotopic e
    let g : C(Disk P.dim,Fiber R b p) := decorate (ContinuousMap.const _ q)
      ⟨fun x => V (x.2,x.1),by fun_prop⟩
      (fun y => (V.apply_zero y).trans (hf y)) (fun y => V.apply_one y)
    exact ⟨g,fun x => Subtype.ext (Prod.ext (hl x).symm rfl)⟩

def restrictCone (U : Cone c p) (f : C(Disk P.dim,Disk P.dim))
    (e : ∀ y, d.fill y = c.fill (f y)) : Cone d p :=
  ⟨⟨fun q => U (q.1,f q.2),by fun_prop⟩,fun y => (U.apply_zero _).trans (e y).symm,
    fun _ => U.apply_one _⟩

theorem cut_join {l r : Core S R b} (U : Cone c p) (h : Join l r c) :
    ∃ (Z L D : C(P,Fiber R b p)) (V : Cone l p) (W : Cone r p),
      (rim U).Homotopic Z ∧ Cut S Z L D ∧ L.Homotopic (rim V) ∧ D.Homotopic (rim W) := by
  obtain ⟨z,i,j,f,g,rel,hf,hg,common,hi,hj⟩ := h
  obtain ⟨B,hB⟩ := transport U rel
  let I := restrictCone B f hf.2.1
  let J := restrictCone B g hg.2.1
  obtain ⟨V,hV⟩ := transport I hi
  obtain ⟨W,hW⟩ := transport J hj
  refine ⟨rim B,rim I,rim J,V,W,hB,⟨f,g,hf.1,hg.1,?_,?_,?_⟩,hV,hW⟩
  · intro x y e
    exact rim_ext I B x y (hf.2.2 x y e) (fun s => congrArg (fun v => B (s,v)) e)
  · intro x y e
    exact rim_ext J B x y (hg.2.2 x y e) (fun s => congrArg (fun v => B (s,v)) e)
  · intro x y e
    exact rim_ext I J x y (common x y e) (fun s => congrArg (fun v => B (s,v)) e)

theorem copy_one (h : Copy c d 1 false) : Related d c := by
  obtain ⟨z,f,r,rel,hf,hz,hr⟩ := h
  have eq (y) : f y = y := by
    apply Subtype.ext
    funext i
    simp [hf]
  have el : z.lift = c.lift := by
    apply ContinuousMap.ext
    intro x
    have e := rim_injective S ((hr x).1.trans (eq _))
    rw [(hr x).2,e,inv_one]
    exact HCover.prepend_one _
  have ef : z.fill = c.fill := ContinuousMap.ext fun y => (hz y).trans (congrArg c.fill (eq y))
  have ez : z = c := by cases z; cases c; congr
  exact ez ▸ rel

def Leaf (a : Fin n → Core S R b) (p : X) (i : Fin n) (v : C(P,Fiber R b p)) : Prop :=
  ∃ U : Cone (a i) p, v = rim U

theorem cuts_of_sum (a : Fin n → Core S R b) (w : List (Fin n))
    (h : SumCore a (w.map fun i => (i,1,false)) c)
    (U : Cone c p) (u : C(P,Fiber R b p)) (e : u.Homotopic (rim U)) :
    Cuts S (Leaf a p) w u := by
  induction w generalizing c u with
  | nil => exact bounds_of_homotopic e (bounds_nil h U)
  | cons i w ih =>
    simp only [List.map_cons] at h
    cases h with
    | cons _ _ _ l r copy rest join =>
      obtain ⟨z,L,D,V,W,ez,cut,hL,hD⟩ := cut_join U join
      obtain ⟨V',hV⟩ := transport V (copy_one copy)
      exact ⟨z,L,D,rim V',e.trans ez,cut,hL.trans hV,⟨V',rfl⟩,ih rest W D hD⟩

theorem contraction {a : Fin n → Core S R b} (h : SumCore a [] c) :
    ∃ p : X, Nonempty (Cone c p) := by
  cases h with
  | nil _ z q rel hl hf =>
    obtain ⟨H,K,edge⟩ := rel
    exact ⟨R.f (down q),⟨K.cast rfl (ContinuousMap.ext hf)⟩⟩

theorem cappedTree (h : Null F) :
    ∃ (p : F.X) (u : C(F.S,Fiber F.R F.b p)),
      Bounds F.sphere u ∧ Cuts F.sphere (Leaf F.core p) (List.finRange F.n) u := by
  obtain ⟨c,hs,hn⟩ := h
  obtain ⟨p,⟨U⟩⟩ := contraction hn
  refine ⟨p,rim U,bounds_nil hn U,cuts_of_sum F.core _ ?_ U _ (.refl _)⟩
  simpa only [List.finRange,List.map_ofFn,Function.comp_def,id_eq] using hs

/-- Continuous stage of the null trace. This includes a single target
nullhomotopy on the capped space, expressed on its closed pieces. -/
theorem continuousTrace (m : OddNullRoundSpec.Round F) (h : Null F) :
    ∃ (g : C(m.T,Total F.b)) (p : F.X) (H : C(Time × m.T,F.X))
      (K : Fin F.n → C(Time × Disk F.S.dim,F.X)),
      (∀ x, g (m.j.incl x) = F.lift x) ∧
      (∀ x, H (0,x) = F.R.f (down (g x)) ∧ H (1,x) = p) ∧
      (∀ i y, K i (0,y) = (F.core i).fill y ∧ K i (1,y) = p) ∧
      ∀ i s x, H (s,m.j.incl (F.e i x)) = K i (s,F.sphere.rim x) := by
  obtain ⟨p,u,hu,cut⟩ := cappedTree h
  obtain ⟨v,hv⟩ := OddNullExtension.extension F m (Fiber F.R F.b p) (Leaf F.core p) u hu cut
  unfold Leaf at hv
  choose U eq using hv
  let g : C(m.T,Total F.b) := ⟨fun x => (v x).val.1,by fun_prop⟩
  let H : C(Time × m.T,F.X) := ⟨fun z => (v z.2).val.2 z.1,by fun_prop⟩
  refine ⟨g,p,H,fun i => (U i).toContinuousMap,?_,fun x => (v x).property,?_,?_⟩
  · intro y
    obtain ⟨⟨i,x⟩,rfl⟩ := F.union.surjective y
    change g (m.j.incl (F.e i x)) = F.lift (F.e i x)
    rw [F.component]
    exact congrArg (fun y => y.val.1) (DFunLike.congr_fun (eq i) x)
  · exact fun i y => ⟨(U i).apply_zero y,(U i).apply_one y⟩
  · intro i s x
    exact congrArg (fun y => y.val.2 s) (DFunLike.congr_fun (eq i) x)

/-- Relative homotopies of the trace transport the specified filling
homotopy on every disk, with a matching constant initial segment. -/
theorem transfer {Y : Type} [TopologicalSpace Y] (q : C(t.T,Y)) (p : F.X)
    (H : C(Time × Y,F.X)) (K : Fin F.n → C(Time × Disk F.S.dim,F.X))
    (J : C(Time × t.T,F.X))
    (endJ : ∀ x, J (0,x) = F.R.f (baseMap t.lift x) ∧ J (1,x) = H (0,q x))
    (fixed : ∀ s x, J (s,t.j.incl x) = J (1,t.j.incl x))
    (endH : ∀ y, H (1,y) = p)
    (endK : ∀ i y, K i (0,y) = (F.core i).fill y ∧ K i (1,y) = p)
    (glue : ∀ i s x, H (s,q (t.j.incl (F.e i x))) = K i (s,F.sphere.rim x)) :
    Capped t := by
  let f : C(t.T,F.X) := ⟨fun x => J (0,x),by fun_prop⟩
  let f' : C(t.T,F.X) := ⟨fun x => J (1,x),by fun_prop⟩
  let A : f.Homotopy f' := ⟨J,fun _ => rfl,fun _ => rfl⟩
  let B : f'.Homotopy (ContinuousMap.const _ p) :=
    ⟨⟨fun z => H (z.1,q z.2),by fun_prop⟩,
      fun x => (endJ x).2.symm,fun x => endH (q x)⟩
  let D (i) : Cone (F.core i) p :=
    ⟨K i,fun y => (endK i y).1,fun y => (endK i y).2⟩
  let C₀ (i) := ContinuousMap.Homotopy.refl (F.core i).fill
  refine ⟨p,(A.trans B).toContinuousMap,fun i => ((C₀ i).trans (D i)).toContinuousMap,
    fun x => ⟨((A.trans B).apply_zero x).trans (endJ x).1,(A.trans B).apply_one x⟩,
    fun i y => ⟨((C₀ i).trans (D i)).apply_zero y,((C₀ i).trans (D i)).apply_one y⟩,?_⟩
  intro i s x
  change (A.trans B) (s,t.j.incl (F.e i x)) =
    ((C₀ i).trans (D i)) (s,F.sphere.rim x)
  rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
  split
  · have e (a : Time) : J (a,t.j.incl (F.e i x)) = (F.core i).fill (F.sphere.rim x) := by
      rw [fixed,(endJ _).2,glue,(endK _ _).1]
    exact e _
  · have e (a : Time) : H (a,q (t.j.incl (F.e i x))) = K i (a,F.sphere.rim x) := by
      rw [glue]
    exact e _

end Tree

namespace Position

open JetSpec
open private zero_mem from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet

/-- For a static trace of dimension k+1 the rank stratum has
codimension r(k-1+r), where r is the corank in the source. -/
theorem corank_one {T M : Space} (h : M.dim + 1 = 2 * T.dim)
    (A : JetSpec.E T →ₗ[ℝ] JetSpec.E M)
    (L : (JetSpec.Time false × JetSpec.E T) →ₗ[ℝ] Normal (X := T) (Y := M) A)
    (sur : Function.Surjective L) (drop : ¬ Function.Injective A) :
    Module.finrank ℝ (LinearMap.ker A) = 1 := by
  have bnd := LinearMap.finrank_le_finrank_of_surjective sur
  rw [MultiJet.normalDimension (X := T) (M := M) A,Module.finrank_prod] at bnd
  rw [show Module.finrank ℝ (JetSpec.Time false) = 0 by simp [JetSpec.Time],
    show Module.finrank ℝ (JetSpec.E T) = T.dim by simp [JetSpec.E],zero_add] at bnd
  have rank := A.finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ (JetSpec.E T) = T.dim by simp [JetSpec.E]] at rank
  have pos := Submodule.one_le_finrank_iff.mpr (mt LinearMap.ker_eq_bot.mp drop)
  have hpos : 0 < T.dim - Module.finrank ℝ (LinearMap.range A) := by omega
  have := (Nat.le_mul_of_pos_left _ hpos).trans bnd
  omega

open Filter
open scoped Topology

abbrev static {T M : Space} (f : T → M) : MapsAt (fun _ : Fin 1 => T) M false :=
  fun _ z => f z.2

section Germ
variable {T M : Space} {f g : T → M} {x : T}

theorem spatial_eq (h : f =ᶠ[𝓝 x] g) :
    spatial (static (T := T) (M := M) f) 0 0 x = spatial (static g) 0 0 x := by
  have he := h.mfderiv_eq (I := T.model) (I' := M.model)
  exact congrArg (fun l : JetSpec.E T →L[ℝ] JetSpec.E M => l.toLinearMap) he

private def matrixAt (x : T) (f : T → M) (z : JetSpec.Time false × JetSpec.E T) :=
  let e := extChartAt T.model x
  let d := extChartAt M.model (f x)
  fderivWithin ℝ (fun w => d (f (e.symm w))) (Set.range T.model) z.2

theorem rank_test_eq (h : f =ᶠ[𝓝 x] g) :
    Function.Surjective (rankD (static (T := T) (M := M) f) 0 0 x) ↔
    Function.Surjective (rankD (static g) 0 0 x) := by
  let e := extChartAt T.model x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have he : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
    simpa only [ContinuousAt,e.left_inv (mem_extChartAt_source x)] using he
  have he : matrixAt (M := M) x f =ᶠ[𝓝 ((0 : JetSpec.Time false),e x)] matrixAt x g := by
    let d := extChartAt M.model (g x)
    have eq : (fun w => d (f (e.symm w))) =ᶠ[𝓝 (e x)] (fun w => d (g (e.symm w))) :=
      (h.comp_tendsto ht).fun_comp d
    filter_upwards [continuousAt_snd.preimage_mem_nhds (eventually_eventually_nhds.mpr eq)]
      with z hz
    unfold matrixAt
    rw [h.self_of_nhds]
    exact Filter.EventuallyEq.fderivWithin_eq_of_nhds hz
  have hd := he.fderivWithin_eq_of_nhds (𝕜 := ℝ)
    (s := cube false ×ˢ Set.range T.model)
  let test (A : JetSpec.E T →ₗ[ℝ] JetSpec.E M)
      (D : (JetSpec.Time false × JetSpec.E T) →L[ℝ] (JetSpec.E T →L[ℝ] JetSpec.E M)) :=
    ∀ h : JetSpec.Normal (X := T) (Y := M) A, ∃ v,
      (LinearMap.range A).mkQ.comp
        ((D v).toLinearMap.comp (LinearMap.ker A).subtype) = h
  change test (spatial (static f) 0 0 x) (fderivWithin ℝ (matrixAt x f)
    (cube false ×ˢ Set.range T.model) (0,e x)) ↔
    test (spatial (static g) 0 0 x) (fderivWithin ℝ (matrixAt x g)
    (cube false ×ˢ Set.range T.model) (0,e x))
  rw [spatial_eq h,hd]

end Germ

abbrev family (t : Trace F) : MapsAt (fun _ : Fin 1 => t.T) (W F) false :=
  fun _ p => baseMap t.lift p.2

theorem transverse_rank {T M : Space} (C : Fixed (fun _ : Fin 1 => T) false)
    (f : T → M) (hg : General C 2 (static f)) (x : T) (hx : (0,x) ∉ C 0) :
    Function.Surjective (rankD (static f) 0 0 x) := by
  have test := hg 0 zero_mem 1 (by decide) (fun _ => 0) (fun _ => x)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => rfl) Set.univ
  have reg := test (by
    intro a h
    exact ⟨0,0,0,fun j hj => False.elim (hx hj)⟩)
  intro h
  obtain ⟨u,w,v,hv⟩ := reg 0 (fun _ => h)
  exact ⟨(u,v 0),(hv 0 trivial).2 trivial⟩

/-- A variation may have been made after moving the whole target into
its interior. Restoring a smaller product collar preserves the tests if
the changed region is fixed and its image misses all free values. -/
theorem generic_of_germs (C : Fixed (fun _ : Fin 1 => t.T) false)
    (f : t.T → W F) (hg : General C 2 (static f))
    (germ : ∀ x y : t.T, (0,x) ∉ C 0 → baseMap t.lift x = baseMap t.lift y →
      baseMap t.lift =ᶠ[𝓝 y] f)
    (fixed : ∀ x : t.T, (0,x) ∈ C 0 → Function.Injective (derivative t.lift x))
    (pair : ∀ x y : t.T, x ≠ y → baseMap t.lift x = baseMap t.lift y →
      (0,x) ∈ C 0 → (0,y) ∈ C 0 →
      ∀ w : JetSpec.E (W F), ∃ u v, derivative t.lift x u - derivative t.lift y v = w) :
    DoubleTraceSpec.Generic t.data := by
  have free (x y : t.T) (hx : (0,x) ∉ C 0) (hne : x ≠ y)
      (hit : baseMap t.lift x = baseMap t.lift y) (w : JetSpec.E (W F)) :
      ∃ u v, derivative t.lift x u - derivative t.lift y v = w := by
    have ex := germ x x hx rfl
    have ey := germ x y hx hit
    have eq : f x = f y := ex.self_of_nhds.symm.trans (hit.trans ey.self_of_nhds)
    obtain ⟨u,v,e⟩ := FramedArc.pairFree hg 0 0 x y hx
      (fun e => hne (congrArg Prod.snd e)) eq w
    rw [← spatial_eq ex,← spatial_eq ey] at e
    exact ⟨u,v,e⟩
  refine ⟨fun p h => F.transverse _ _ h.1 h.2,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨hne,hit⟩ w
    change x ≠ y at hne
    change baseMap t.lift x = baseMap t.lift y at hit
    by_cases hx : (0,x) ∈ C 0
    · by_cases hy : (0,y) ∈ C 0
      · exact pair x y hne hit hx hy w
      · obtain ⟨u,v,e⟩ := free y x hy hne.symm hit.symm (-w)
        exact ⟨v,u,(neg_sub _ _).symm.trans ((congrArg Neg.neg e).trans (neg_neg w))⟩
    · exact free x y hx hne hit w
  · intro x hx
    have hd : (W F).dim + 1 = 2 * t.T.dim := by
      have := t.j.dim
      have he : (W F).dim = F.B.dim + 1 := F.l.dim
      have := F.dim
      omega
    have hfree : (0,x) ∉ C 0 := fun h => hx (fixed x h)
    have sur := (rank_test_eq (germ x x hfree rfl)).mpr (transverse_rank C f hg x hfree)
    exact ⟨corank_one (T := t.T) (M := W F) hd _ _ sur hx,sur⟩

theorem generic (C : Fixed (fun _ : Fin 1 => t.T) false)
    (hg : General C 2 (family t))
    (fixed : ∀ x : t.T, (0,x) ∈ C 0 → Function.Injective (derivative t.lift x))
    (pair : ∀ x y : t.T, x ≠ y → baseMap t.lift x = baseMap t.lift y →
      (0,x) ∈ C 0 → (0,y) ∈ C 0 →
      ∀ w : JetSpec.E (W F), ∃ u v, derivative t.lift x u - derivative t.lift y v = w) :
    DoubleTraceSpec.Generic t.data :=
  generic_of_germs t C (baseMap t.lift) hg (fun _ _ _ _ => .rfl) fixed pair

end Position

namespace Perturb
open Set Filter JetSpec
open scoped Topology
open private zero_mem from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
open private tube from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition

variable {T M : Space} [CompactSpace T] {f : T → M}

/-- Replace a smooth map by an interior map, keeping it exactly on
the complement of a prescribed boundary neighborhood. -/
theorem inward (hf : GEO12.Smooth T M f)
    (hi : MapsTo f (T.model.interior T) (M.model.interior M))
    {U : Set T} (ho : IsOpen U) (hb : T.model.boundary T ⊆ U) :
    ∃ g : T → M, GEO12.Smooth T M g ∧
      (∀ x, g x ∈ M.model.interior M) ∧ EqOn g f Uᶜ := by
  have cb := T.model.isClosed_boundary (M := T) (n := ∞) (by simp)
  obtain ⟨V,op,sub,cl⟩ := normal_exists_closure_subset cb ho hb
  obtain ⟨χ,h₀,h₁,r⟩ := exists_continuous_zero_one_of_isClosed op.isClosed_compl cb
    (disjoint_left.mpr fun _ hx hy => hx (sub hy))
  let τ : C(T,unitInterval) := ⟨fun x => ⟨χ x,r x⟩,χ.continuous.subtype_mk _⟩
  obtain ⟨e⟩ := SmoothManifolds.InteriorHomotopies.interior_inclusion_homotopy_equivalence
    M.presentation
  let u := fun x => e.homotopy (τ x,f x)
  have cu : Continuous u := e.smooth_homotopy.1.comp
    (τ.continuous.prodMk hf.continuous)
  have inside (x) : u x ∈ M.model.interior M := by
    rw [FramedArc.interior_iff]
    rcases T.model.isInteriorPoint_or_isBoundaryPoint x with hx|hx
    · exact e.preserves_interior (τ x) ⟨f x,(FramedArc.interior_iff M _).mp (hi hx)⟩
    · have eq : τ x = 1 := Subtype.ext (h₁ hx)
      unfold u
      rw [eq,show e.homotopy (1,f x) = (e.inverse (f x)).val from e.homotopy_one _]
      exact (e.inverse (f x)).property
  have eq : EqOn u f Vᶜ := by
    intro x hx
    have eq : τ x = 0 := Subtype.ext (h₀ hx)
    unfold u
    rw [eq]
    exact e.homotopy_zero _
  have su : ContMDiffOn T.model M.model ∞ u (closure V)ᶜ :=
    hf.contMDiffOn.congr (eq.mono (compl_subset_compl.mpr subset_closure))
  obtain ⟨H,⟨_,_,fixed,mem⟩,smooth⟩ := IndexGeometry.TOP08.Position.smoothing T M u Uᶜ
    (Prod.snd ⁻¹' M.model.interior M) cu ho.isClosed_compl
    ⟨_,isClosed_closure.isOpen_compl,compl_subset_compl.mpr cl,su⟩
    ((M.model.isOpen_interior (n := ∞) (by simp)).preimage continuous_snd) (fun x => inside x)
  exact ⟨_,smooth,fun x => mem 1 x,fun x hx => (fixed 1 x hx).trans
    (eq ((compl_subset_compl.mpr (subset_closure.trans cl)) hx))⟩

/-- Choose a short collar region with image disjoint from the image
of the entire closed region outside the longer collar. -/
theorem separate (hf : Continuous f)
    (hi : MapsTo f (T.model.interior T) (M.model.interior M))
    (hb : MapsTo f (T.model.boundary T) (M.model.boundary M))
    {D : Set T} (hd : T.model.boundary T ⊆ interior D) :
    ∃ U : Set T, IsOpen U ∧ T.model.boundary T ⊆ U ∧ closure U ⊆ interior D ∧
      ∀ x ∉ interior D, f x ∉ f '' closure U := by
  have closed := (isOpen_interior.isClosed_compl.isCompact.image hf
    (s := (interior D)ᶜ)).isClosed
  have sub : T.model.boundary T ⊆ interior D ∩ f ⁻¹' (f '' (interior D)ᶜ)ᶜ := by
    intro x hx
    refine ⟨hd hx,?_⟩
    rintro ⟨y,hy,hxy⟩
    have hy' : y ∈ T.model.interior T :=
      (T.model.isInteriorPoint_iff_not_isBoundaryPoint y).mpr fun e => hy (hd e)
    exact disjoint_left.mp M.model.disjoint_interior_boundary (hi hy')
      (hxy.symm ▸ hb hx)
  obtain ⟨U,o,s,c⟩ := normal_exists_closure_subset
    (T.model.isClosed_boundary (n := ∞) (by simp))
    (isOpen_interior.inter (closed.isOpen_compl.preimage hf)) sub
  refine ⟨U,o,s,fun _ h => (c h).1,?_⟩
  rintro x hx ⟨y,hy,e⟩
  exact (c hy).2 ⟨x,hx,e.symm⟩

abbrev region (T : Space) (D : Set T) : Fixed (fun _ : Fin 1 => T) false :=
  fun _ => Prod.snd ⁻¹' D

/-- The free part stays in a specified open set. The variation is
stationary on D for all times, including on the frontier of D. -/
theorem vary {D : Set T} (closed : IsClosed D) (bd : T.model.boundary T ⊆ D)
    (hf : GEO12.Smooth T M f) (hi : ∀ x, f x ∈ M.model.interior M)
    {O : Set M} (op : IsOpen O) (avoid : ∀ x ∉ interior D, f x ∈ O) :
    ∃ H : C(unitInterval × T,M),
      (∀ x, H (0,x) = f x) ∧ (∀ s x, x ∈ D → H (s,x) = f x) ∧
      (∀ x, H (1,x) ∈ M.model.interior M) ∧ (∀ x ∉ interior D, H (1,x) ∈ O) ∧
      GEO12.Smooth T M (fun x => H (1,x)) ∧
      (∀ x ∈ D, spatial (Position.static (fun y => H (1,y))) 0 0 x =
        spatial (Position.static f) 0 0 x) ∧
      General (region T D) 2 (Position.static (fun x => H (1,x))) := by
  have adm : Admissible (Position.static f) := fun _ =>
    ⟨(ContMDiff.comp hf contMDiff_snd).contMDiffOn,fun _ _ => ⟨hf,hi⟩⟩
  have rel : Relative (region T D) := by
    intro i
    refine ⟨closed.preimage continuous_snd,?_⟩
    intro t ht x hx
    have e : cube false = univ := by
      ext u
      exact iff_of_true ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩ trivial
    exact bd (hx.resolve_right (by simp [e]))
  obtain ⟨V,v0,sm,st,freq⟩ :=
    MultiJet.perturbation _ _ M false _ _ adm rel 2 0 Fin.elim0
  have cv : Continuous (fun z : ℝ × T => V z.1 0 (0,z.2)) :=
    (sm 0).continuousOn.comp_continuous
      (f:=fun z : ℝ × T => (z.1,(0,z.2)))
      (by fun_prop) (fun _ => ⟨trivial,zero_mem,trivial⟩)
  obtain ⟨r,hr,tub⟩ := tube (P := T) (A := (interior D)ᶜ)
    isOpen_interior.isClosed_compl.isCompact (fun z : ℝ × T => V z.1 0 (0,z.2) ∈ O)
    (fun x hx => cv.continuousAt.eventually (op.eventually_mem (by
      change V 0 0 (0,x) ∈ O
      rw [v0]
      exact avoid x hx)))
  obtain ⟨a,⟨gen,_⟩,ha⟩ := (freq.and_eventually
    ((gt_mem_nhds hr : ∀ᶠ u : ℝ in 𝓝 0, u < r).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  let H : C(unitInterval × T,M) := ⟨fun z => V (z.1.val*a) 0 (0,z.2),
    cv.comp (f := fun z : unitInterval × T => (z.1.val*a,z.2)) (by fun_prop)⟩
  have last : (fun x => H (1,x)) = (fun x => V a 0 (0,x)) := by
    funext x
    simp [H]
  refine ⟨H,?_,?_,?_⟩
  · intro x
    simp [H,v0,Position.static]
  · exact fun s x hx => ((st (s.val*a)).2 0).1 (show (0,x) ∈ region T D 0 from hx)
  · have norm : ‖a‖ < r := by
      have pos : 0 < a := ha.2
      rw [Real.norm_eq_abs,abs_of_pos pos]
      exact ha.1
    have eq : Position.static (fun x => H (1,x)) = V a := by
      rw [last]
      funext i z
      have h : z.1 = 0 := funext fun j => Fin.elim0 j
      have l : i = 0 := Subsingleton.elim _ _
      subst i; exact congrArg (V a 0) (Prod.ext h.symm rfl)
    have endpt (x) := congrFun last x
    refine ⟨fun x => (endpt x).symm ▸ (((st a).1 0).2 0 zero_mem).2 x,
      fun x hx => (endpt x).symm ▸ tub _ norm x hx,
      last.symm ▸ (((st a).1 0).2 0 zero_mem).1,?_,eq.symm ▸ gen⟩
    rw [eq]
    exact fun x hx => (((st a).2 0).2 0 zero_mem x hx).1

/-- Relative multijet perturbation for a map of manifolds with boundary.
The auxiliary interior map has the same germ at every point in any
fiber that meets the moving region. -/
theorem restore (hf : GEO12.Smooth T M f)
    (hi : MapsTo f (T.model.interior T) (M.model.interior M))
    (hb : MapsTo f (T.model.boundary T) (M.model.boundary M))
    {D : Set T} (closed : IsClosed D) (bd : T.model.boundary T ⊆ interior D) :
    ∃ (L : C(unitInterval × T,M)) (v : T → M),
      (∀ x, L (0,x) = f x) ∧ (∀ s x, x ∈ D → L (s,x) = f x) ∧
      GEO12.Smooth T M (fun x => L (1,x)) ∧
      MapsTo (fun x => L (1,x)) (T.model.interior T) (M.model.interior M) ∧
      (∀ x ∈ D, spatial (Position.static (fun y => L (1,y))) 0 0 x =
        spatial (Position.static f) 0 0 x) ∧
      General (region T D) 2 (Position.static v) ∧
      ∀ x y, x ∉ D → L (1,x) = L (1,y) → (fun z => L (1,z)) =ᶠ[𝓝 y] v := by
  obtain ⟨U,op,sub,cl,sep⟩ := separate hf.continuous hi hb bd
  obtain ⟨g,sg,ig,eg⟩ := inward hf hi op sub
  have avoid : ∀ x ∉ interior D, g x ∈ (f '' closure U)ᶜ := by
    intro x hx
    rw [eg (show x ∈ Uᶜ from fun h => hx (cl (subset_closure h)))]
    exact sep x hx
  obtain ⟨H,h0,fixH,inside,miss,sm,stationary,gen⟩ := vary closed
    (bd.trans interior_subset) sg ig
    (isClosed_closure.isCompact.image hf.continuous).isClosed.isOpen_compl avoid
  let R := fun z : unitInterval × T => if z.2 ∈ D then f z.2 else H z
  have fixed (s x) (h : x ∈ D) : R (s,x) = f x := ite_eq_left h
  have free (s x) (h : x ∉ U) : R (s,x) = H (s,x) := by
    by_cases d : x ∈ D
    · rw [fixed _ _ d,fixH _ _ d,eg h]
    · exact ite_eq_right d
  have near (x) (hx : x ∈ interior D) : (fun y => R (1,y)) =ᶠ[𝓝 x] f :=
    (isOpen_interior.eventually_mem hx).mono fun y hy => fixed 1 y (interior_subset hy)
  have far (x) (hx : x ∉ closure U) :
      (fun y => R (1,y)) =ᶠ[𝓝 x] fun y => H (1,y) :=
    (isClosed_closure.isOpen_compl.eventually_mem hx).mono fun y hy =>
      free 1 y (fun h => hy (subset_closure h))
  have cr : Continuous R := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.2 ∈ interior D
    · apply (hf.continuous.comp (show Continuous (Prod.snd : unitInterval × T → T) from continuous_snd)).continuousAt.congr
      filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_interior.mem_nhds hz)] with w hw
      exact (fixed w.1 w.2 (interior_subset hw)).symm
    · apply H.continuous.continuousAt.congr
      have he : z.2 ∈ (closure U)ᶜ := fun h => hz (cl h)
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds he)] with w hw
      exact (free w.1 w.2 (fun h => hw (subset_closure h))).symm
  refine ⟨⟨R,cr⟩,fun y => H (1,y),?_,fixed,?_,?_,?_,gen,?_⟩
  · intro x
    by_cases hx : x ∈ D
    · exact fixed _ _ hx
    · exact (ite_eq_right hx).trans ((h0 x).trans (eg (fun h => hx
        (interior_subset (cl (subset_closure h))))))
  · intro x
    by_cases hx : x ∈ interior D
    · exact (hf x).congr_of_eventuallyEq (near x hx)
    · exact (sm x).congr_of_eventuallyEq (far x fun h => hx (cl h))
  · intro x hx
    change R (1,x) ∈ M.model.interior M
    by_cases hd : x ∈ D
    · exact (fixed 1 x hd).symm ▸ hi hx
    · exact (free 1 x (fun h => hd (interior_subset (cl (subset_closure h))))).symm ▸ inside x
  · intro x hx
    by_cases hd : x ∈ interior D
    · exact Position.spatial_eq (near x hd)
    · have hu : x ∉ closure U := fun h => hd (cl h)
      have e : g =ᶠ[𝓝 x] f := (isClosed_closure.isOpen_compl.eventually_mem hu).mono
        fun y hy => eg (fun h => hy (subset_closure h))
      exact (Position.spatial_eq (far x hu)).trans
        ((stationary x hx).trans (Position.spatial_eq e))
  · intro x y hx eq
    apply far
    intro hy
    have hx' : x ∉ interior D := fun h => hx (interior_subset h)
    exact miss x hx' ⟨y,hy,(fixed 1 y (interior_subset (cl hy))).symm.trans
      (eq.symm.trans (free 1 x (fun h => hx' (cl (subset_closure h)))))⟩

open P202.Topology.SubgroupCoverConstruction

/-- A chart supplies arbitrarily small simply connected neighborhoods
also at a point of a half-space face. -/
theorem small (M : Space) (x : M) (U : Set M) (hu : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsSimplyConnected V := by
  let c := chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hcx := c.map_source hx
  have mem := inter_mem (c.open_target.mem_nhds hcx)
    ((c.symm.continuousAt hcx).preimage_mem_nhds
      (show U ∈ 𝓝 (c.symm (c x)) by rwa [c.left_inv hx]))
  have emb := M.model.isClosedEmbedding.isEmbedding
  obtain ⟨r,hr,sub⟩ := (emb.isInducing.basis_nhds
    (Metric.nhds_basis_ball (x := M.model (c x)))).mem_iff.mp mem
  let B := M.model ⁻¹' Metric.ball (M.model (c x)) r
  have hc : B ⊆ c.symm.source := fun _ h => (sub h).1
  have hb : c x ∈ B := Metric.mem_ball_self hr
  have sc : IsSimplyConnected B := by
    rw [← emb.isSimplyConnected_image]
    have cv : Convex ℝ (M.model '' B) := by
      unfold B
      rw [image_preimage_eq_inter_range]
      exact (convex_ball _ _).inter M.model.convex_range
    letI := cv.contractibleSpace ⟨_,mem_image_of_mem M.model hb⟩
    exact inferInstanceAs (SimplyConnectedSpace _)
  haveI := sc.simplyConnectedSpace
  refine ⟨c.symm '' B,image_subset_iff.mpr (fun _ h => (sub h).2),
    c.symm.isOpen_image_of_subset_source (Metric.isOpen_ball.preimage M.model.continuous) hc,
    ⟨_,hb,c.left_inv hx⟩,?_⟩
  let e := c.symm.homeomorphOfImageSubsetSource hc (rfl : c.symm '' B = c.symm '' B)
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

open Function in
/-- Convert one evenly covered neighborhood, allowing the sheet index to
be empty. The usual surjective covering bridge needs every fiber inhabited. -/
theorem sheets {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {f : E → B} {U : Set B} {x : B} (hx : x ∈ U) (hu : EvenlyCovered f U) :
    IsEvenlyCovered f x (f ⁻¹' {x}) := by
  obtain ⟨op,S,dis,cover⟩ := hu
  by_cases h : S.Nonempty
  · obtain ⟨s,hs⟩ := h
    letI : Nonempty S := ⟨⟨s,hs⟩⟩
    letI : Nonempty (B → E) := ⟨s.chart.symm⟩
    letI : TopologicalSpace S := ⊥
    let : DiscreteTopology S := ⟨rfl⟩
    let V := fun i : S => i.val.chart.source
    have exhaustion : f ⁻¹' U ⊆ ⋃ i, V i := by
      rw [← cover]
      exact iUnion₂_subset fun a ha => subset_iUnion V (⟨a,ha⟩ : S)
    have pair : Pairwise (Disjoint on V) := fun i j e =>
      dis i.property j.property (fun h => e (Subtype.ext h))
    have bij (i : S) : BijOn f (V i) U := by
      simpa only [V,i.val.projection,i.val.target_eq] using i.val.chart.bijOn
    have basis (i : S) {W : Set B} (hw : W ⊆ U) : IsOpen W ↔ IsOpen (f ⁻¹' W ∩ V i) := by
      have hsub : W ⊆ i.val.chart.target := by rwa [i.val.target_eq]
      simpa only [V,i.val.chart.symm_image_eq_source_inter_preimage hsub,
        i.val.projection,inter_comm] using
        (i.val.chart.isOpen_symm_image_iff_of_subset_target hsub).symm
    let d := op.trivializationDiscrete V U basis (fun i => (bij i).injOn)
      (fun i => (bij i).surjOn) pair exhaustion
    exact (IsEvenlyCovered.of_trivialization (t := d) hx).to_isEvenlyCovered_preimage
  · have empty : f ⁻¹' U = ∅ := by rw [← cover,not_nonempty_iff_eq_empty.mp h]; simp
    exact (IsEvenlyCovered.of_preimage_eq_empty Empty (op.mem_nhds hx) empty).to_isEvenlyCovered_preimage

theorem ambientCover (b : M) : IsCoveringMap (down (b := b)) := by
  let : LocallyPathConnectedSpace M := by
    constructor
    intro x
    rw [hasBasis_self]
    intro U hu
    obtain ⟨V,sub,op,mem,sc⟩ := small M x U hu
    exact ⟨V,op.mem_nhds mem,sc.isPathConnected,sub⟩
  have semi : SemilocallySimplyConnected M := by
    intro x
    obtain ⟨U,_,op,mem,sc⟩ := small M x _ univ_mem
    refine ⟨U,op,mem,fun a ha => ?_⟩
    obtain ⟨H,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp sc).2 x a ha
    exact congrArg ofClass (Path.Homotopic.Quotient.eq.mpr ⟨H⟩)
  intro x
  obtain ⟨U,mem,_,hu⟩ := neighborhoodBasis M semi x univ isOpen_univ trivial
  exact sheets mem (evenlyCovered (b := b) ⊥ semi hu)

theorem liftRelative {Z : Type} [TopologicalSpace Z] {b : M} (u : C(Z,Total b))
    (L : C(unitInterval × Z,M)) (h : ∀ x, L (0,x) = down (u x)) :
    ∃ v : C(Z,Total b), (∀ x, down (v x) = L (1,x)) ∧
      ∀ x, (∀ s, L (s,x) = down (u x)) → v x = u x := by
  have cov := ambientCover b
  let G := cov.liftHomotopy L u h
  have proj (s x) : down (G (s,x)) = L (s,x) :=
    congrFun (cov.liftHomotopy_lifts L u h) (s,x)
  refine ⟨⟨fun x => G (1,x),by fun_prop⟩,proj 1,?_⟩
  intro x hx
  exact (cov.const_of_comp (g := fun s => G (s,x))
    (G.continuous.comp (continuous_id.prodMk continuous_const))
    (fun s r => by rw [proj,proj,hx,hx]) 1 0).trans (cov.liftHomotopy_zero L u h x)

def FixedCollar (D : Set t.T) : Prop :=
  IsClosed D ∧ t.T.model.boundary t.T ⊆ interior D ∧
  (∀ x ∈ D, Function.Injective (derivative t.lift x)) ∧
  (∀ x y : t.T, x ≠ y → baseMap t.lift x = baseMap t.lift y →
    x ∈ D → y ∈ D → ∀ w : JetSpec.E (W F),
      ∃ u v, derivative t.lift x u - derivative t.lift y v = w) ∧
  ∃ (a : CollarChart t.j) (b : CollarChart F.l) (δ : ℝ),
    0 < δ ∧ δ ≤ a.width ∧ δ ≤ b.width ∧
    ∀ x s, s ∈ Set.Ico 0 δ → a.enter (x,s) ∈ D ∧
      baseMap t.lift (a.enter (x,s)) = b.enter (F.g x,s)

/-- Perturb and lift, retaining both the specified boundary lifts and
the whole fixed collar. -/
theorem relative {D : Set t.T} (hd : FixedCollar t D) (hp : Punctured t) :
    ∃ (r : Trace F) (e : C(r.T,t.T)) (L : C(unitInterval × r.T,W F)),
      r.T = t.T ∧ HEq r.j t.j ∧
      Punctured r ∧ ProductEnds r ∧ DoubleTraceSpec.Generic r.data ∧
      (∀ x, e (r.j.incl x) = t.j.incl x) ∧
      (∀ x, L (0,x) = baseMap t.lift (e x) ∧ L (1,x) = baseMap r.lift x) ∧
      ∀ s x, L (s,r.j.incl x) = baseMap t.lift (t.j.incl x) := by
  let := t.compact
  obtain ⟨closed,bd,inj,pairs,a,c,δ,pos,wa,wc,product⟩ := hd
  have rimD (x) : t.j.incl x ∈ D :=
    interior_subset (bd (t.full ▸ Set.mem_range_self x))
  have face : MapsTo (baseMap t.lift) (t.T.model.boundary t.T)
      ((W F).model.boundary (W F)) := by
    rw [← t.full]
    rintro _ ⟨x,rfl⟩
    obtain ⟨U,_,hU⟩ := F.l.face
    have hy := Set.mem_range_self (f := F.l.incl) (F.g x)
    rw [hU] at hy
    change down (t.lift (t.j.incl x)) ∈ _
    rw [t.rim,F.covers]
    exact hy.2
  obtain ⟨L,v,h0,fix,sm,hi,der,hg,germ⟩ := restore t.smooth t.inside face closed bd
  obtain ⟨u,hu,fu⟩ := liftRelative t.lift L h0
  have eq : baseMap u = (fun x => L (1,x)) := funext hu
  have base (x) (hx : x ∈ D) : baseMap u x = baseMap t.lift x :=
    (hu x).trans (fix _ _ hx)
  have diff (x) (hx : x ∈ D) : derivative u x = derivative t.lift x := by
    have e := der x hx
    rw [← eq] at e
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun e v
  have edge (x) : u (t.j.incl x) = F.lift x :=
    (fu _ (fun s => fix s _ (rimD x))).trans (t.rim x)
  have neat : ∀ x z, Outward t.T x z →
      Outward (W F) (baseMap u x) (derivative u x z) := by
    intro x z hz
    have h := interior_subset (bd hz.1)
    rw [diff x h,base x h]
    exact t.neat x z hz
  let r : Trace F := ⟨t.T,t.j,t.full,t.compact,t.o,t.induced,u,edge,
    eq.symm ▸ sm,eq.symm ▸ hi,neat⟩
  refine ⟨r,ContinuousMap.id _,L,rfl,HEq.rfl,hp,⟨a,c,δ,pos,wa,wc,?_⟩,?_,fun _ => rfl,
    fun x => ⟨h0 x,(hu x).symm⟩,fun s x => fix s _ (rimD x)⟩
  · intro x s hs
    exact (base _ (product x s hs).1).trans (product x s hs).2
  · apply Position.generic_of_germs r (region t.T D) v hg
    · change ∀ x y : t.T, x ∉ D → baseMap u x = baseMap u y → baseMap u =ᶠ[𝓝 y] v
      rw [eq]
      exact germ
    · intro x hx
      change Function.Injective (derivative u x)
      rw [diff x hx]
      exact inj x hx
    · intro x y ne hit hx hy w
      change baseMap u x = baseMap u y at hit
      rw [base x hx,base y hy] at hit
      obtain ⟨l,k,he⟩ := pairs x y ne hit hx hy w
      exact ⟨l,k,by change derivative u x l - derivative u y k = w
                    rw [diff x hx,diff y hy]; exact he⟩

section Coordinates
variable {B : Space} {j : BoundaryMarking B M} (c : CollarChart j)

abbrev stripModel (B : Space) := B.model.prod 𝓘(ℝ,ℝ)

def coord (z : B × ℝ) (y : M) : B × ℝ :=
  if h : y ∈ c.patch then c.coord ⟨y,h⟩ else z

theorem coord_at (z p : B × ℝ) (h : p.2 ∈ Ico 0 c.width) :
    coord c z (c.enter p) = p := by
  rw [coord,dite_eq_left (c.into p h),c.left p h]

theorem smooth_coord (z : B × ℝ) {x : M} (h : x ∈ c.patch) :
    ContMDiffAt M.model (stripModel B) ∞ (coord c z) x := by
  have he : (fun y : c.patch => coord c z y.val) = c.coord := by
    funext y
    rw [coord,dite_eq_left y.property]
  apply (contMDiffAt_subtype_iff (U := c.patch) (x := ⟨x,h⟩)).mp
  rw [he]
  exact c.inverseSmooth _

abbrev dcoord (z : B × ℝ) (x : M) :
    JetSpec.E M →L[ℝ] (JetSpec.E B × ℝ) :=
  mfderiv M.model (stripModel B) (coord c z) x

theorem bij_coord (z : B × ℝ) {x : M} (h : x ∈ c.patch) :
    Function.Bijective (dcoord c z x) := by
  let U := {p : B × ℝ | p.2 ∈ Ico 0 c.width}
  have maps : MapsTo (coord c z) (c.patch : Set M) U := by
    intro y hy
    rw [coord,dite_eq_left (show y ∈ c.patch from hy)]
    exact c.bounds _
  have din := ((smooth_coord c z h).mdifferentiableAt (by simp)).hasMFDerivAt
  have dout := ((c.smooth _ (maps h)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have comp := (dout.comp x din.hasMFDerivWithinAt maps).hasMFDerivAt (c.patch.2.mem_nhds h)
  have eq : id =ᶠ[𝓝 x] c.enter ∘ coord c z := by
    filter_upwards [c.patch.2.mem_nhds h] with y hy
    rw [Function.comp_apply,coord,dite_eq_left (show y ∈ c.patch from hy)]
    exact (c.right ⟨y,hy⟩).symm
  have deriv := (comp.congr_of_eventuallyEq eq).mfderiv
  rw [mfderiv_id] at deriv
  have inj : Function.Injective (dcoord c z x) := by
    intro u v huv
    have e := congrArg (mfderivWithin (stripModel B) M.model c.enter U (coord c z x)) huv
    exact (DFunLike.congr_fun deriv u).trans (e.trans (DFunLike.congr_fun deriv v).symm)
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (dcoord c z x).toLinearMap) ?_).mp inj⟩
  simp [JetSpec.E,Module.finrank_prod,j.dim]

theorem strip_neighborhood (p : B × ℝ) {δ : ℝ} (hδ : δ ≤ c.width)
    (hs : p.2 ∈ Ico 0 δ) :
    ∀ᶠ y in 𝓝 (c.enter p), ∃ q : B × ℝ, q.2 ∈ Ico 0 δ ∧ y = c.enter q ∧
      coord c p y = q := by
  have h : p.2 ∈ Ico 0 c.width := ⟨hs.1,hs.2.trans_le hδ⟩
  have hw := c.into p h
  have lt : (coord c p (c.enter p)).2 < δ := by rw [coord_at c _ _ h]; exact hs.2
  filter_upwards [c.patch.2.mem_nhds hw,
    (smooth_coord c p hw).continuousAt.snd.eventually (gt_mem_nhds lt)] with y hy yl
  refine ⟨coord c p y,⟨?_,yl⟩,?_,rfl⟩
  · rw [coord,dite_eq_left (show y ∈ c.patch from hy)]
    exact (c.bounds _).1
  · rw [coord,dite_eq_left (show y ∈ c.patch from hy)]
    exact (c.right ⟨y,hy⟩).symm

end Coordinates

section Product
variable (a : CollarChart t.j) (b : CollarChart F.l) {δ : ℝ}
    (ha : δ ≤ a.width) (hb : δ ≤ b.width)
    (prod : ∀ x s, s ∈ Ico 0 δ → baseMap t.lift (a.enter (x,s)) = b.enter (F.g x,s))

include ha hb prod in
theorem product_deriv (z : F.B × ℝ) (x : F.P) (s : ℝ) (hs : s ∈ Ico 0 δ)
    (v : JetSpec.E t.T) :
    let w := dcoord a (x,s) (a.enter (x,s)) v
    dcoord b z (baseMap t.lift (a.enter (x,s))) (derivative t.lift (a.enter (x,s)) v) =
      (OddNullTraceSpec.DG F x w.1,w.2) := by
  let p := a.enter (x,s)
  let f := baseMap t.lift
  let G := Prod.map F.g (id : ℝ → ℝ)
  have ia := a.into (x,s) ⟨hs.1,hs.2.trans_le ha⟩
  have ib : f p ∈ b.patch := by
    unfold f p
    rw [prod _ _ hs]
    exact b.into (F.g x,s) ⟨hs.1,hs.2.trans_le hb⟩
  have eq : coord b z ∘ f =ᶠ[𝓝 p] G ∘ coord a (x,s) := by
    filter_upwards [strip_neighborhood a (x,s) ha hs] with y hy
    obtain ⟨⟨u,r⟩,hr,hye,hco⟩ := hy
    rw [Function.comp_apply,Function.comp_apply,hco,hye,show f _ = _ from prod u r hr]
    exact coord_at b z (F.g u,r) ⟨hr.1,hr.2.trans_le hb⟩
  have da := (smooth_coord a (x,s) ia).mdifferentiableAt (by simp)
  have db := (smooth_coord b z ib).mdifferentiableAt (by simp)
  have df := (t.smooth p).mdifferentiableAt (by simp)
  have dg := (F.immersed.1 x).mdifferentiableAt (by simp)
  have idr : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) id s := mdifferentiableAt_id
  have dG : MDifferentiableAt (stripModel F.P) (stripModel F.B) G (x,s) := dg.prodMap idr
  have cp : coord a (x,s) p = (x,s) := coord_at a _ _ ⟨hs.1,hs.2.trans_le ha⟩
  have dc := mfderiv_comp_of_eq dG da cp
  have e := eq.mfderiv_eq (I := t.T.model) (I' := stripModel F.B)
  rw [mfderiv_comp p db df,dc] at e
  have ev := DFunLike.congr_fun e v
  change dcoord b z (f p) (derivative t.lift p v) =
      mfderiv (stripModel F.P) (stripModel F.B) G (coord a (x,s) p) (dcoord a (x,s) p v) at ev
  rw [cp] at ev
  have dm := mfderiv_prodMap (p := (x,s)) dg idr
  rw [mfderiv_id] at dm
  exact ev.trans (DFunLike.congr_fun dm _)

include ha hb prod in
theorem fixed_injection (x : F.P) (s : ℝ) (hs : s ∈ Ico 0 δ) :
    Function.Injective (derivative t.lift (a.enter (x,s))) := by
  let A := dcoord a (x,s) (a.enter (x,s))
  have inj := (bij_coord a (x,s) (a.into (x,s) ⟨hs.1,hs.2.trans_le ha⟩)).1
  let C := dcoord b (F.g x,s) (baseMap t.lift (a.enter (x,s)))
  intro v w e
  have eq := congrArg C e
  have de := product_deriv t a b ha hb prod (F.g x,s) x s hs
  have eq' : (OddNullTraceSpec.DG F x (A v).1,(A v).2) =
      (OddNullTraceSpec.DG F x (A w).1,(A w).2) := (de v).symm.trans (eq.trans (de w))
  exact inj (Prod.ext (F.immersed.2 x (congrArg Prod.fst eq')) (Prod.mk.inj eq').2)

include ha hb prod in
theorem fixed_spanning (x y : F.P) (s r : ℝ) (hs : s ∈ Ico 0 δ) (hr : r ∈ Ico 0 δ)
    (ne : a.enter (x,s) ≠ a.enter (y,r))
    (hit : baseMap t.lift (a.enter (x,s)) = baseMap t.lift (a.enter (y,r)))
    (w : JetSpec.E (W F)) :
    ∃ u v, derivative t.lift (a.enter (x,s)) u - derivative t.lift (a.enter (y,r)) v = w := by
  let z := (F.g x,s)
  have same : (F.g x,s) = (F.g y,r) := by
    have e := congrArg (coord b z) hit
    rw [prod x s hs,prod y r hr,coord_at b z _ ⟨hs.1,hs.2.trans_le hb⟩,
      coord_at b z _ ⟨hr.1,hr.2.trans_le hb⟩] at e
    exact e
  have xy : x ≠ y := fun h => ne (congrArg a.enter (Prod.ext h (Prod.mk.inj same).2))
  have hj := F.transverse x y xy (congrArg Prod.fst same)
  let C := dcoord b z (baseMap t.lift (a.enter (x,s)))
  have cin : Function.Injective C := by
    apply (bij_coord b z _).1
    rw [prod x s hs]
    exact b.into _ ⟨hs.1,hs.2.trans_le hb⟩
  obtain ⟨⟨l,k⟩,eq⟩ := (Intersections.diffLinear_bijective F.dim _ _ hj).2 (C w).1
  obtain ⟨u,hu⟩ := (bij_coord a (x,s) (a.into (x,s) ⟨hs.1,hs.2.trans_le ha⟩)).2
    (l,(C w).2)
  obtain ⟨v,hv⟩ := (bij_coord a (y,r) (a.into (y,r) ⟨hr.1,hr.2.trans_le ha⟩)).2 (k,0)
  have du := product_deriv t a b ha hb prod z x s hs u
  have dv := product_deriv t a b ha hb prod z y r hr v
  dsimp only at du dv
  rw [hu] at du
  rw [hv,← hit] at dv
  refine ⟨u,v,cin ?_⟩
  rw [map_sub]
  exact (congrArg₂ (· - ·) du dv).trans (Prod.ext eq (sub_zero _))

end Product

theorem fixed_of_product (hp : ProductEnds t) : ∃ D, FixedCollar t D := by
  obtain ⟨a,b,δ,pos,ha,hb,prod⟩ := hp
  let := OddNullRound.compactP F
  let I := Icc (0 : ℝ) (δ/2)
  let D := a.enter '' (univ ×ˢ I)
  have lt := half_lt_self pos
  have trim (s) (h : s ∈ I) : s ∈ Ico 0 δ := ⟨h.1,h.2.trans_lt lt⟩
  have cd : IsCompact D := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (a.smooth.continuousOn.mono fun p h => ⟨h.2.1,(trim _ h.2).2.trans_le ha⟩)
  refine ⟨D,cd.isClosed,?_,?_,?_,a,b,δ/2,half_pos pos,lt.le.trans ha,lt.le.trans hb,?_⟩
  · rw [← t.full]
    rintro _ ⟨x,rfl⟩
    rw [← a.zero x,mem_interior_iff_mem_nhds]
    filter_upwards [strip_neighborhood a (x,0) (lt.le.trans ha) ⟨le_rfl,half_pos pos⟩]
      with y hy
    obtain ⟨q,hq,e,_⟩ := hy
    exact ⟨q,⟨trivial,hq.1,hq.2.le⟩,e.symm⟩
  · rintro _ ⟨⟨x,s⟩,h,rfl⟩
    exact fixed_injection t a b ha hb prod x s (trim _ h.2)
  · rintro _ _ ne hit ⟨⟨x,s⟩,h,rfl⟩ ⟨⟨y,r⟩,k,rfl⟩
    exact fixed_spanning t a b ha hb prod x y s r (trim _ h.2) (trim _ k.2) ne hit
  · intro x s h
    exact ⟨⟨(x,s),⟨trivial,h.1,h.2.le⟩,rfl⟩,prod _ _ ⟨h.1,h.2.trans lt⟩⟩

/-- The genericity step on a smooth neat punctured trace preserves its
capped contraction and prescribed ends, with no connectedness assumption. -/
theorem generalPosition (hp : Punctured t) (he : ProductEnds t) (hc : Capped t) :
    ∃ r : Trace F, r.T = t.T ∧ HEq r.j t.j ∧ Punctured r ∧ ProductEnds r ∧
      Capped r ∧ DoubleTraceSpec.Generic r.data := by
  obtain ⟨D,hd⟩ := fixed_of_product t he
  obtain ⟨r,q,L,ht,hj,pr,pe,gen,holes,ends,fixed⟩ := relative t hd hp
  obtain ⟨p,H,K,endH,endK,glue⟩ := hc
  let J : C(unitInterval × r.T,F.X) :=
    ⟨fun z => F.R.f (L (unitInterval.symm z.1,z.2)),by fun_prop⟩
  refine ⟨r,ht,hj,pr,pe,Tree.transfer r q p H K J ?_ ?_ (fun x => (endH x).2) endK ?_,gen⟩
  · intro x
    simp only [J,ContinuousMap.coe_mk,unitInterval.symm_zero,unitInterval.symm_one,
      (ends x).1,(ends x).2,(endH (q x)).1,and_self]
  · intro s x
    simp only [J,ContinuousMap.coe_mk,fixed]
  · intro i s x
    rw [holes,glue]

/-- Smooth a continuous lifted map already smooth near the boundary.
The graph constraint allows boundary values only on an open subset of
the stationary set. Thus the entire deformation remains interior on
the interior, without requiring a global positive distance to the face. -/
theorem smoothing {b : M} (u : C(T,Total b))
    (hi : MapsTo (baseMap u) (T.model.interior T) (M.model.interior M))
    {V : Set T} (op : IsOpen V) (bd : T.model.boundary T ⊆ V)
    (sm : ContMDiffOn T.model M.model ∞ (baseMap u) V) :
    ∃ (v : C(T,Total b)) (L : C(unitInterval × T,M)) (U : Set T),
      IsOpen U ∧ T.model.boundary T ⊆ U ∧ EqOn v u U ∧
      GEO12.Smooth T M (baseMap v) ∧
      (∀ x, L (0,x) = baseMap u x ∧ L (1,x) = baseMap v x) ∧
      (∀ s x, x ∈ U → L (s,x) = baseMap u x) ∧
      ∀ s x, x ∈ T.model.interior T → L (s,x) ∈ M.model.interior M := by
  obtain ⟨U,ou,sub,cl⟩ := normal_exists_closure_subset
    (T.model.isClosed_boundary (n := ∞) (by simp)) op bd
  let O : Set (T × M) := Prod.fst ⁻¹' U ∪ Prod.snd ⁻¹' M.model.interior M
  have oo : IsOpen O := (ou.preimage continuous_fst).union
    ((M.model.isOpen_interior (n := ∞) (by simp)).preimage continuous_snd)
  have graph (x) : (x,baseMap u x) ∈ O :=
    (T.model.isInteriorPoint_or_isBoundaryPoint x).elim
      (fun h => Or.inr (hi h)) (fun h => Or.inl (sub h))
  obtain ⟨L,⟨c,z,fix,track⟩,reg⟩ := IndexGeometry.TOP08.Position.smoothing
    T M (baseMap u) (closure U) O ((ambientCover b).continuous.comp u.continuous)
    isClosed_closure ⟨V,op,cl,sm⟩ oo graph
  obtain ⟨v,hv,stat⟩ := liftRelative u ⟨L,c⟩ z
  have eq : baseMap v = fun x => L (1,x) := funext hv
  refine ⟨v,⟨L,c⟩,U,ou,sub,fun x h => stat x (fun s => fix s x (subset_closure h)),
    eq.symm ▸ reg,fun x => ⟨z x,(hv x).symm⟩,fun s x h => fix s x (subset_closure h),?_⟩
  intro s x hx
  rcases track s x with h|h
  · change L (s,x) ∈ _
    rw [fix s x (subset_closure h)]
    exact hi hx
  · exact h

end Perturb

namespace Perturb
open Set Filter
open scoped Topology
variable {T : Space} {j : BoundaryMarking F.P T}
    (a : CollarChart j) (b : CollarChart F.l)

def band (d : ℝ) := a.enter '' (univ ×ˢ Ico 0 d)
def slab (d : ℝ) := a.enter '' (univ ×ˢ Icc 0 d)

theorem band_open {d : ℝ} (hd : d ≤ a.width) : IsOpen (band a d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  filter_upwards [strip_neighborhood a p hd hp.2] with y hy
  obtain ⟨q,hq,e,_⟩ := hy
  exact ⟨q,⟨trivial,hq⟩,e.symm⟩

theorem slab_closed {d : ℝ} (hd : d < a.width) : IsClosed (slab a d) := by
  let := OddNullRound.compactP F
  exact ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (a.smooth.continuousOn.mono fun _ h => ⟨h.2.1,h.2.2.trans_lt hd⟩)).isClosed

/-- On a closed strip we run a short excursion along the target normal,
return to height zero, and then run the old map at a rescaled height. -/
theorem insert (f : C(T,W F)) (edge : ∀ x, f (j.incl x) = F.l.incl (F.g x))
    {d : ℝ} (pos : 0 < d) (ha : d < a.width) (hb : d < b.width) :
    ∃ H : C(unitInterval × T,W F), (∀ y, H (0,y) = f y) ∧
      (∀ t x, H (t,j.incl x) = f (j.incl x)) ∧
      ∀ x s, s ∈ Ico 0 (d/4) → H (1,a.enter (x,s)) = b.enter (F.g x,s) := by
  let K := slab a d
  have mem (y : K) : y.val ∈ a.patch := by
    obtain ⟨p,hp,e⟩ := y.property
    rw [← e]
    exact a.into p ⟨hp.2.1,hp.2.2.trans_lt ha⟩
  let q : K → F.P × ℝ := fun y => a.coord ⟨y.val,mem y⟩
  have cq : Continuous q := a.inverseSmooth.continuous.comp
    (continuous_subtype_val.subtype_mk mem)
  have atq (p : F.P × ℝ) (h : p.2 ∈ Icc 0 d) (k : a.enter p ∈ K) :
      q ⟨a.enter p,k⟩ = p := a.left p ⟨h.1,h.2.trans_lt ha⟩
  have bnd (y : K) : (q y).2 ∈ Icc 0 d := by
    rcases y with ⟨_,⟨p,hp,rfl⟩⟩
    rw [atq p hp.2]
    exact hp.2
  let G := fun z : unitInterval × K =>
    if (q z.2).2 ≤ z.1.val*d/2 then
      b.enter (F.g (q z.2).1,min (q z.2).2 (max 0 (z.1.val*d/2 - (q z.2).2)))
    else f (a.enter ((q z.2).1,min (q z.2).2 (max 0 (2*(q z.2).2 - z.1.val*d))))
  have cg : Continuous G := by
    have cf := F.immersed.1.continuous
    unfold G
    apply Continuous.if_le
    · apply b.smooth.continuousOn.comp_continuous (by fun_prop)
      intro z
      exact ⟨le_min (bnd z.2).1 (le_max_left _ _),
        (min_le_left _ _).trans_lt ((bnd z.2).2.trans_lt hb)⟩
    · apply f.continuous.comp
      apply a.smooth.continuousOn.comp_continuous (by fun_prop)
      intro z
      exact ⟨le_min (bnd z.2).1 (le_max_left _ _),
        (min_le_left _ _).trans_lt ((bnd z.2).2.trans_lt ha)⟩
    · fun_prop
    · fun_prop
    · intro z he
      have e : 2*(q z.2).2 - z.1.val*d = 0 := by linarith
      rw [e,← he,sub_self,max_self,min_eq_right (bnd z.2).1,b.zero,a.zero,edge]
  let H := fun z : unitInterval × T =>
    if h : z.2 ∈ K then G (z.1,⟨z.2,h⟩) else f z.2
  have onK (t : unitInterval) (p : F.P × ℝ) (h : p.2 ∈ Icc 0 d) :
      H (t,a.enter p) = if p.2 ≤ t.val*d/2 then
        b.enter (F.g p.1,min p.2 (max 0 (t.val*d/2 - p.2)))
      else f (a.enter (p.1,min p.2 (max 0 (2*p.2 - t.val*d)))) := by
    have k : a.enter p ∈ K := ⟨p,⟨trivial,h⟩,rfl⟩
    simp only [H,dite_eq_left k,G,atq p h k]
  have off (t : unitInterval) (y : T) (h : y ∉ band a d) : H (t,y) = f y := by
    by_cases k : y ∈ K
    · obtain ⟨⟨x,s⟩,hs,rfl⟩ := k
      have e : s = d := le_antisymm hs.2.2 (le_of_not_gt fun l =>
        h ⟨(x,s),⟨trivial,hs.2.1,l⟩,rfl⟩)
      subst s
      have lt := mul_le_of_le_one_left pos.le t.property.2
      rw [onK t _ hs.2]
      dsimp only
      rw [ite_eq_right (by linarith),min_eq_left (le_max_of_le_right (by linarith))]
    · exact dite_eq_right k
  have ch : Continuous H := by
    have c₁ : ContinuousOn H (Prod.snd ⁻¹' K) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (cg.comp (f := fun z : ↥(Prod.snd ⁻¹' K : Set (unitInterval × T)) =>
        (z.val.1,⟨z.val.2,z.property⟩)) (by fun_prop)).congr ?_
      intro z
      change G (z.val.1,⟨z.val.2,z.property⟩) = H z.val
      simp only [H,dite_eq_left (show z.val.2 ∈ K from z.property)]
    have c₂ : ContinuousOn H (Prod.snd ⁻¹' (band a d)ᶜ) :=
      (f.continuous.comp continuous_snd).continuousOn.congr fun z hz => off _ _ hz
    have all := c₁.union_of_isClosed c₂ ((slab_closed a ha).preimage continuous_snd)
      ((band_open a ha.le).isClosed_compl.preimage continuous_snd)
    apply continuous_iff_continuousAt.mpr
    intro z
    apply (all z _).continuousAt
    all_goals
      have sub : (univ : Set (unitInterval × T)) ⊆ Prod.snd ⁻¹' K ∪ Prod.snd ⁻¹' (band a d)ᶜ := by
        intro w _
        by_cases h : w.2 ∈ band a d
        · obtain ⟨p,hp,e⟩ := h
          exact Or.inl ⟨p,⟨trivial,hp.2.1,hp.2.2.le⟩,e⟩
        · exact Or.inr h
      first | exact sub trivial | exact mem_of_superset univ_mem sub
  have rim (t : unitInterval) (x) : H (t,j.incl x) = f (j.incl x) := by
    rw [edge,← a.zero,onK t _ ⟨le_rfl,pos.le⟩]
    dsimp only
    rw [ite_eq_left (div_nonneg (mul_nonneg t.property.1 pos.le) (by norm_num)),min_eq_left (le_max_left _ _),b.zero]
  refine ⟨⟨H,ch⟩,?_,rim,?_⟩
  · intro y
    change H (0,y) = _
    by_cases h : y ∈ band a d
    · obtain ⟨⟨x,s⟩,hs,rfl⟩ := h
      rcases (show 0 ≤ s from hs.2.1).eq_or_lt with e|l
      · subst s
        rw [a.zero,rim]
      rw [onK _ _ ⟨hs.2.1,hs.2.2.le⟩]
      simp only [show (0 : unitInterval).val = (0 : ℝ) from rfl,zero_mul,zero_div,sub_zero,ite_eq_right l.not_ge,
        min_eq_left (show s ≤ max 0 (2*s) from le_max_of_le_right (by linarith))]
    · exact off _ _ h
  · intro x s hs
    change H (1,_) = _
    rw [onK _ _ ⟨hs.1,by dsimp; linarith [hs.2]⟩]
    simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,one_mul]
    rw [ite_eq_left (by linarith [hs.2]),min_eq_left (le_max_of_le_right (by linarith [hs.2]))]

theorem push [CompactSpace T] (f : C(T,W F)) (edge : ∀ x, f (j.incl x) = F.l.incl (F.g x))
    (full : range j.incl = T.model.boundary T) :
    ∃ (L : C(unitInterval × T,W F)) (δ : ℝ), 0 < δ ∧ δ ≤ a.width ∧ δ ≤ b.width ∧
      (∀ y, L (0,y) = f y) ∧ (∀ t x, L (t,j.incl x) = f (j.incl x)) ∧
      (∀ x s, s ∈ Ico 0 δ → L (1,a.enter (x,s)) = b.enter (F.g x,s)) ∧
      MapsTo (fun y => L (1,y)) (T.model.interior T) ((W F).model.interior (W F)) := by
  obtain ⟨d,pos,lt⟩ := exists_between (lt_min a.positive b.positive)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp lt
  obtain ⟨H,h0,rim,prod⟩ := insert a b f edge pos ha hb
  have dis : Disjoint (slab a (d/8)) (band a (d/4))ᶜ := by
    apply disjoint_left.mpr
    rintro _ ⟨p,h,rfl⟩ hn
    exact hn ⟨p,⟨trivial,h.2.1,by linarith [h.2.2]⟩,rfl⟩
  obtain ⟨χ,zero,one,r⟩ := exists_continuous_zero_one_of_isClosed
    (slab_closed a (show d/8 < a.width by linarith))
    (band_open a (show d/4 ≤ a.width by linarith)).isClosed_compl dis
  let τ : C(T,unitInterval) := ⟨fun y => ⟨χ y,r y⟩,χ.continuous.subtype_mk _⟩
  obtain ⟨e⟩ := SmoothManifolds.InteriorHomotopies.interior_inclusion_homotopy_equivalence
    (W F).presentation
  let L : C(unitInterval × T,W F) := ⟨fun z => e.homotopy (z.1 * τ z.2,H z),
    e.smooth_homotopy.1.comp ((continuous_fst.mul
      (τ.continuous.comp continuous_snd)).prodMk H.continuous)⟩
  have keep (t : unitInterval) (y) (h : y ∈ slab a (d/8)) : L (t,y) = H (t,y) := by
    have z : τ y = 0 := Subtype.ext (zero h)
    change e.homotopy (t * τ y,H (t,y)) = _
    rw [z,mul_zero]
    exact e.homotopy_zero _
  refine ⟨L,d/8,by positivity,by linarith,by linarith,?_,?_,?_,?_⟩
  · intro y
    change e.homotopy (0 * τ y,H (0,y)) = _
    rw [zero_mul,h0]
    exact e.homotopy_zero _
  · intro t x
    exact (keep t _ ⟨(x,0),⟨trivial,le_rfl,by dsimp; positivity⟩,a.zero x⟩).trans (rim t x)
  · intro x s hs
    exact (keep 1 _ ⟨(x,s),⟨trivial,hs.1,hs.2.le⟩,rfl⟩).trans
      (prod x s ⟨hs.1,by linarith [hs.2]⟩)
  · intro y hy
    change e.homotopy (1 * τ y,H (1,y)) ∈ _
    rw [one_mul,FramedArc.interior_iff]
    by_cases h : y ∈ band a (d/4)
    · obtain ⟨⟨x,s⟩,hs,rfl⟩ := h
      have sp : 0 < s := lt_of_le_of_ne hs.2.1 (by
        intro h
        subst s
        rw [a.zero] at hy
        exact disjoint_left.mp (T.model.disjoint_interior_boundary (M := T)) hy
          (full ▸ (show j.incl x ∈ range j.incl from mem_range_self x)))
      rw [prod _ _ hs.2]
      exact e.preserves_interior _ ⟨_,(FramedArc.interior_iff (W F) _).mp
        (b.inside (F.g x,s) ⟨sp,by change s < _; linarith [show s < d/4 from hs.2.2]⟩)⟩
    · have z : τ y = 1 := Subtype.ext (one h)
      rw [z,show e.homotopy (1,H (1,y)) = (e.inverse _).val from e.homotopy_one _]
      exact (e.inverse _).property

theorem smooth_band {f : T → W F} {δ : ℝ} (ha : δ ≤ a.width) (hb : δ ≤ b.width)
    (prod : ∀ x s, s ∈ Ico 0 δ → f (a.enter (x,s)) = b.enter (F.g x,s)) :
    ContMDiffOn T.model (W F).model ∞ f (band a δ) := by
  intro y hy
  obtain ⟨z,hz⟩ := hy
  have sm : ContMDiffOn T.model (stripModel F.P) ∞ (coord a z) (band a δ) := by
    rintro _ ⟨p,hp,rfl⟩
    exact (smooth_coord a z (a.into p ⟨hp.2.1,hp.2.2.trans_le ha⟩)).contMDiffWithinAt
  have g : ContMDiff (stripModel F.P) (stripModel F.B) ∞ (Prod.map F.g id) :=
    F.immersed.1.prodMap (show ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (id : ℝ → ℝ) from contMDiff_id)
  have comp := g.comp_contMDiffOn sm
  have all : ContMDiffOn T.model (W F).model ∞ f (band a δ) := by
    refine (b.smooth.comp comp ?_).congr ?_
    · rintro _ ⟨p,hp,rfl⟩
      rw [mem_preimage,Function.comp_apply,coord_at a z p ⟨hp.2.1,hp.2.2.trans_le ha⟩]
      exact ⟨hp.2.1,hp.2.2.trans_le hb⟩
    · rintro _ ⟨⟨x,s⟩,hp,rfl⟩
      rw [Function.comp_apply,Function.comp_apply,coord_at a z _ ⟨hp.2.1,hp.2.2.trans_le ha⟩]
      exact prod x s hp.2
  exact all y ⟨z,hz⟩

open private tube from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition

theorem shrink_band {U : Set T} (op : IsOpen U) (bd : range j.incl ⊆ U)
    {δ : ℝ} (pos : 0 < δ) (ha : δ ≤ a.width) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∀ x s, s ∈ Ico 0 r → a.enter (x,s) ∈ U := by
  let := OddNullRound.compactP F
  let E := fun z : ℝ × F.P => a.enter (z.2,max 0 (min z.1 (δ/2)))
  have ce : Continuous E := by
    apply a.smooth.continuousOn.comp_continuous (by fun_prop)
    exact fun z => ⟨le_max_left _ _,max_lt (pos.trans_le ha)
      ((min_le_right _ _).trans_lt ((half_lt_self pos).trans_le ha))⟩
  obtain ⟨r,hr,tub⟩ := tube (P := F.P) isCompact_univ (fun z : ℝ × F.P => E z ∈ U)
    (fun x _ => ce.continuousAt.eventually (op.eventually_mem (by
      change a.enter (x,max 0 (min 0 (δ/2))) ∈ U
      rw [min_eq_left (half_pos pos).le,max_self,a.zero]
      exact bd (mem_range_self x))))
  refine ⟨min r (δ/2),lt_min hr (half_pos pos),
    (min_le_right _ _).trans (half_lt_self pos).le,?_⟩
  intro x s hs
  obtain ⟨l,h⟩ := lt_min_iff.mp hs.2
  have e := tub s (by rwa [Real.norm_eq_abs,abs_of_nonneg hs.1]) x trivial
  change a.enter (x,max 0 (min s (δ/2))) ∈ U at e
  rwa [min_eq_left h.le,max_eq_right hs.1] at e

theorem collared [CompactSpace T] (u : C(T,Total F.b))
    (rim : ∀ x, u (j.incl x) = F.lift x) (full : range j.incl = T.model.boundary T) :
    ∃ (v : C(T,Total F.b)) (J : C(Time × T,F.X)) (r : ℝ),
      (∀ x, v (j.incl x) = F.lift x) ∧ GEO12.Smooth T (W F) (baseMap v) ∧
      MapsTo (baseMap v) (T.model.interior T) ((W F).model.interior (W F)) ∧
      0 < r ∧ r ≤ a.width ∧ r ≤ b.width ∧
      (∀ x s, s ∈ Ico 0 r → baseMap v (a.enter (x,s)) = b.enter (F.g x,s)) ∧
      (∀ x, J (0,x) = F.R.f (baseMap v x) ∧ J (1,x) = F.R.f (baseMap u x)) ∧
      ∀ s x, J (s,j.incl x) = J (1,j.incl x) := by
  let f : C(T,W F) := ⟨baseMap u,(ambientCover F.b).continuous.comp u.continuous⟩
  have edge (x) : f (j.incl x) = F.l.incl (F.g x) :=
    (congrArg down (rim x)).trans (F.covers x)
  obtain ⟨L,d,pos,ha,hb,start,station,prod,inside⟩ := push a b f edge full
  obtain ⟨w,hw,fw⟩ := liftRelative u L start
  have eq : baseMap w = fun y => L (1,y) := funext hw
  have pw (x s) (h : s ∈ Ico 0 d) : baseMap w (a.enter (x,s)) = b.enter (F.g x,s) :=
    (hw _).trans (prod x s h)
  have bd : T.model.boundary T ⊆ band a d := by
    rw [← full]
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,0),⟨trivial,le_rfl,pos⟩,a.zero x⟩
  obtain ⟨v,H,U,op,sub,fix,sm,ends,stat,mem⟩ := smoothing (M := W F) w
    (by rw [eq]; exact inside) (band_open a ha) bd (smooth_band a b ha hb pw)
  rw [← full] at sub
  obtain ⟨r,hr,rd,small⟩ := shrink_band a op sub pos ha
  let g : C(T,W F) := ⟨baseMap w,(ambientCover F.b).continuous.comp w.continuous⟩
  let k : C(T,W F) := ⟨baseMap v,sm.continuous⟩
  let A : f.Homotopy g := ⟨L,start,fun x => (hw x).symm⟩
  let B : g.Homotopy k := ⟨H,fun x => (ends x).1,fun x => (ends x).2⟩
  let J : C(Time × T,F.X) := ⟨fun z => F.R.f ((A.trans B).symm z),by fun_prop⟩
  refine ⟨v,J,r,?_,sm,?_,hr,rd.trans ha,rd.trans hb,?_,fun x =>
    ⟨congrArg F.R.f ((A.trans B).symm.apply_zero x),
     congrArg F.R.f ((A.trans B).symm.apply_one x)⟩,?_⟩
  · intro x
    exact (fix (sub (mem_range_self x))).trans
      ((fw _ (fun s => station s x)).trans (rim x))
  · intro x hx
    rw [← (ends x).2]
    exact mem 1 x hx
  · intro x s hs
    exact (congrArg down (fix (small x s hs))).trans (pw x s ⟨hs.1,hs.2.trans_le rd⟩)
  · intro s x
    apply congrArg F.R.f
    rw [(A.trans B).symm.apply_one]
    change (A.trans B) (unitInterval.symm s,j.incl x) = f (j.incl x)
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact station _ _
    · exact (stat _ _ (sub (mem_range_self x))).trans ((hw _).trans (station 1 x))

open private half depthZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular

theorem outward_coord {B M : Space} {l : BoundaryMarking B M}
    (c : CollarChart l) (x : B) (y : M) (eq : y = l.incl x) (v : E M.dim) :
    Outward M y v ↔ (dcoord c (x,0) y v).2 < 0 := by
  have bd : y ∈ M.model.boundary M := by
    obtain ⟨U,_,e⟩ := l.face
    have h : y ∈ range l.incl := ⟨x,eq.symm⟩
    rw [e] at h
    exact h.2
  obtain ⟨i,hi,hr⟩ := half bd
  have hp : y ∈ c.patch := by
    rw [eq,← c.zero]
    exact c.into (x,0) ⟨le_rfl,c.positive⟩
  let p := (x,(0 : ℝ))
  let h := Prod.snd ∘ coord c p
  let L : E M.dim →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (JetSpec.E B) ℝ).comp
    (dcoord c p y)
  have dc := (smooth_coord c p hp).mdifferentiableAt (by simp)
  have ds : MDifferentiableAt (stripModel B) 𝓘(ℝ,ℝ) Prod.snd (coord c p y) :=
    mdifferentiableAt_snd
  have dh := (ds.comp y dc).hasMFDerivAt
  rw [mfderiv_comp y ds dc,mfderiv_snd] at dh
  let H := writtenInExtChartAt M.model 𝓘(ℝ,ℝ) y h
  have D : HasFDerivWithinAt H L (range M.model) (extChartAt M.model y y) := dh.2
  have he : H (extChartAt M.model y y) = 0 := by
    change (coord c p ((extChartAt M.model y).symm (extChartAt M.model y y))).2 = 0
    rw [(extChartAt M.model y).left_inv (mem_extChartAt_source y),eq,← c.zero,
      coord_at _ _ _ ⟨le_rfl,c.positive⟩]
  have hm : IsLocalMinOn H (range M.model) (extChartAt M.model y y) := by
    unfold IsLocalMinOn
    rw [← map_extChartAt_nhds]
    apply eventually_map.mpr
    filter_upwards [c.patch.2.mem_nhds hp,extChartAt_source_mem_nhds (I := M.model) y]
      with z hz hs
    change H (extChartAt M.model y y) ≤
      (coord c p ((extChartAt M.model y).symm (extChartAt M.model y z))).2
    rw [he,(extChartAt M.model y).left_inv hs,coord,dite_eq_left (show z ∈ c.patch from hz)]
    exact (c.bounds _).1
  have nn (u : E M.dim) (hu : 0 ≤ u i) : 0 ≤ L u := by
    apply hm.hasFDerivWithinAt_nonneg D
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hr,Pi.add_apply,depthZero bd hr,zero_add,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg (le_of_lt ht) hu
  have iff : Outward M y v ↔ v i < 0 := by
    refine ⟨?_,fun h => ⟨bd,i,hi,h⟩⟩
    rintro ⟨_,k,hk,neg⟩
    have e : k = i := Fin.ext (by omega)
    subst k
    exact neg
  rw [iff]
  change v i < 0 ↔ L v < 0
  refine ⟨?_,fun neg => lt_of_not_ge fun h => neg.not_ge (nn v h)⟩
  intro hv
  obtain ⟨w,hw⟩ := (bij_coord c p hp).2 (0,1)
  have h1 : L w = 1 := congrArg Prod.snd hw
  have pw : 0 < w i := lt_of_not_ge fun hw' => by
    have le := nn (-w) (by rw [Pi.neg_apply]; exact neg_nonneg.mpr hw')
    rw [map_neg,h1] at le
    linarith
  have le := nn (v i • w - w i • v) (by simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; nlinarith)
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h1] at le
  exact lt_of_not_ge fun h => by linarith [mul_nonneg pw.le h]

theorem neat_of_product {u : C(T,Total F.b)} (sm : GEO12.Smooth T (W F) (baseMap u))
    (full : range j.incl = T.model.boundary T)
    {δ : ℝ} (pos : 0 < δ) (ha : δ ≤ a.width) (hb : δ ≤ b.width)
    (prod : ∀ x s, s ∈ Ico 0 δ → baseMap u (a.enter (x,s)) = b.enter (F.g x,s)) :
    ∀ y v, Outward T y v → Outward (W F) (baseMap u y) (derivative u y v) := by
  intro y v h
  have hy := h.1
  rw [← full] at hy
  obtain ⟨x,hx⟩ := hy
  have ep : y = a.enter (x,0) := hx.symm.trans (a.zero x).symm
  have hs : (0 : ℝ) ∈ Ico 0 δ := ⟨le_rfl,pos⟩
  have et : baseMap u y = F.l.incl (F.g x) := by rw [ep,prod _ _ hs,b.zero]
  rw [outward_coord b (F.g x) _ et]
  rw [outward_coord a x _ hx.symm] at h
  have eq : (dcoord b (F.g x,0) (baseMap u y) (derivative u y v)).2 =
      (dcoord a (x,0) y v).2 := by
    clear hx
    subst y
    let z := (F.g x,(0 : ℝ))
    let p := a.enter (x,0)
    let f := baseMap u
    let G := Prod.map F.g (id : ℝ → ℝ)
    have ia := a.into (x,0) ⟨hs.1,hs.2.trans_le ha⟩
    have ib : f p ∈ b.patch := by
      unfold f p
      rw [prod _ _ hs]
      exact b.into (F.g x,0) ⟨hs.1,hs.2.trans_le hb⟩
    have eq : coord b z ∘ f =ᶠ[𝓝 p] G ∘ coord a (x,0) := by
      filter_upwards [strip_neighborhood a (x,0) ha hs] with y hy
      obtain ⟨⟨u,r⟩,hr,hye,hco⟩ := hy
      rw [Function.comp_apply,Function.comp_apply,hco,hye,show f _ = _ from prod u r hr]
      exact coord_at b z (F.g u,r) ⟨hr.1,hr.2.trans_le hb⟩
    have da := (smooth_coord a (x,0) ia).mdifferentiableAt (by simp)
    have db := (smooth_coord b z ib).mdifferentiableAt (by simp)
    have df := (sm p).mdifferentiableAt (by simp)
    have dg := (F.immersed.1 x).mdifferentiableAt (by simp)
    have idr : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) id (0 : ℝ) := mdifferentiableAt_id
    have dG : MDifferentiableAt (stripModel F.P) (stripModel F.B) G (x,0) := dg.prodMap idr
    have cp : coord a (x,0) p = (x,0) := coord_at a _ _ ⟨hs.1,hs.2.trans_le ha⟩
    have dc := mfderiv_comp_of_eq dG da cp
    have e := eq.mfderiv_eq (I := T.model) (I' := stripModel F.B)
    rw [mfderiv_comp p db df,dc] at e
    have ev := DFunLike.congr_fun e v
    change dcoord b z (f p) (derivative u p v) =
        mfderiv (stripModel F.P) (stripModel F.B) G (coord a (x,0) p) (dcoord a (x,0) p v) at ev
    rw [cp] at ev
    have dm := mfderiv_prodMap (p := (x,0)) dg idr
    rw [mfderiv_id] at dm
    exact congrArg Prod.snd (ev.trans (DFunLike.congr_fun dm _))
  exact eq.symm ▸ h

end Perturb

namespace Tree

/-- Smooth the extension in the homotopy fiber relative to its rim.
The time spent inserting and smoothing the product collars is matched
by a constant segment on each of the specified target disks. -/
theorem smoothTrace (m : OddNullRoundSpec.Round F) (h : Null F) :
    ∃ t : Trace F, t.T = m.T ∧ HEq t.j m.j ∧ Punctured t ∧ ProductEnds t ∧ Capped t := by
  let := m.compact
  obtain ⟨g,p,H,K,rimG,endH,endK,glue⟩ := continuousTrace m h
  obtain ⟨a⟩ := OddNullCollars.existence m.j
  obtain ⟨b⟩ := OddNullCollars.existence F.l
  obtain ⟨v,J,r,rv,sm,hi,hr,ha,hb,prod,ends,fix⟩ :=
    Perturb.collared a b g rimG m.full
  let t : Trace F := ⟨m.T,m.j,m.full,m.compact,m.o,m.induced,v,rv,sm,hi,
    Perturb.neat_of_product a b sm m.full hr ha hb prod⟩
  refine ⟨t,rfl,HEq.rfl,?_,⟨a,b,r,hr,ha,hb,prod⟩,?_⟩
  · exact ⟨m.u,m.c,m.r,m.pos,m.small,m.unit,m.apart,m.emb,m.smooth,m.regular,m.image,m.hole⟩
  · exact transfer t (ContinuousMap.id m.T) p H K J
      (fun x => ⟨(ends x).1,(ends x).2.trans (endH x).1.symm⟩)
      fix (fun y => (endH y).2) endK glue

end Tree

/-- Keep the two actual blocks of a comparison available when checking
the tangent-first orientation. -/
structure FrameComparison (t : Trace F) where
  D : t.T → E t.T.dim →L[ℝ] E (W F).dim
  N : t.T → E F.P.dim →L[ℝ] E (W F).dim
  bij : ∀ x, Function.Bijective (fun z : E t.T.dim × E F.P.dim =>
    @id (E (W F).dim) (D x z.1) + N x z.2)
  tangent : Continuous (fun z : TangentBundle t.T.model t.T =>
    (⟨baseMap t.lift z.1,D z.1 z.2⟩ : TangentBundle (W F).model (W F)))
  normal : Continuous (fun z : t.T × E F.P.dim =>
    (⟨baseMap t.lift z.1,N z.1 z.2⟩ : TangentBundle (W F).model (W F)))
  edgeD : ∀ x ∈ t.T.model.boundary t.T, D x = derivative t.lift x
  edgeN : ∀ p r, N (t.j.incl p) r = ambientN F p r

namespace FrameComparison
open OddNullStable
variable {t : Trace F} (A : FrameComparison t)

theorem comparison (A : FrameComparison t) : Comparison t :=
  ⟨A.D,A.N,A.bij,A.tangent,A.normal,A.edgeD,A.edgeN⟩

def iso (x : t.T) : (E t.T.dim × E F.P.dim) ≃ₗ[ℝ] E (W F).dim :=
  LinearEquiv.ofBijective ((A.D x).toLinearMap.coprod (A.N x).toLinearMap) (A.bij x)

/-- In the target frame d, the first columns are the images of b
and the remaining columns are the images of the standard normal basis. -/
def Matched (x : t.T) (b : Frame t.T x) (d : Frame (W F) (baseMap t.lift x)) : Prop :=
  ∀ v r, d.equivFun.symm (standard t v r) = A.D x (b.equivFun.symm v) + A.N x r

def Oriented (o : GEO12.Orientation t.T) : Prop :=
  ∀ x (b : Frame t.T x), ∃ d, A.Matched x b d ∧ o.sign x b = F.R.o.sign (baseMap t.lift x) d

theorem match_columns (x : t.T) (b : Frame t.T x) (d : Frame (W F) (baseMap t.lift x))
    (left : ∀ i, d (sourceIndex t i) = A.D x (b i))
    (right : ∀ i, d (normalIndex F i) = A.N x (Pi.single i 1)) :
    A.Matched x b d := by
  intro v r
  have hd (i : Fin (W F).dim) : d.equivFun.symm (Pi.single i 1) = d i := by
    simp [Module.Basis.equivFun_symm_apply,Pi.single_apply]
  have hr : ∑ i, r i • (Pi.single i 1 : E F.P.dim) = r := by
    ext j
    simp [Pi.single_apply]
  rw [standard,map_add,map_sum,map_sum,Module.Basis.equivFun_symm_apply b,map_sum]
  simp only [map_smul,hd,left,right]
  have hn := congrArg (A.N x) hr
  rw [map_sum] at hn
  simp only [map_smul] at hn
  rw [hn]

theorem matchFrame (x : t.T) (b : Frame t.T x) : ∃ d, A.Matched x b d := by
  have h : t.T.dim + F.P.dim = (W F).dim := by rw [t.j.dim,OddNullCancel.rank]; omega
  let e := finSumFinEquiv.trans (finCongr h)
  let d := ((b.prod (Pi.basisFun ℝ (Fin F.P.dim))).map (A.iso x)).reindex e
  have left (i) : d (sourceIndex t i) = A.D x (b i) := by
    have he : sourceIndex t i = e (.inl i) := by
      obtain ⟨i,rfl⟩ := (finCongr t.j.dim.symm).surjective i
      cases i using Fin.cases <;> apply Fin.ext <;>
        simp [sourceIndex,headCol,tailCol,leftIndex,e]
    rw [he]
    simp [d,iso]
    change A.D x (b i) + A.N x 0 = _
    rw [map_zero,add_zero]
  have right (i) : d (normalIndex F i) = A.N x (Pi.single i 1) := by
    have he : normalIndex F i = e (.inr i) := by
      apply Fin.ext
      simp [normalIndex,tailCol,rightIndex,e,t.j.dim]
      omega
    rw [he]
    simp [d,iso]
    change A.D x 0 + A.N x (Pi.single i 1) = _
    rw [map_zero,zero_add]
  exact ⟨d,A.match_columns x b d left right⟩

variable (c : Cap t)

/-- Use the same trivialized complement on both sides of the comparison. -/
def extended (x : t.T) :
    (Tangent t.T x × E F.P.dim × c.Fiber) ≃ₗ[ℝ] E F.R.b.ambient :=
  ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans
    ((A.iso x).prodCongr (LinearEquiv.refl ℝ c.Fiber))).trans (c.target x)

def src (x : t.T) (b : Frame t.T x) :=
  framed (M := t.T) id (A.extended c) x b

def dst (x : t.T) (d : Frame (W F) (baseMap t.lift x)) :=
  framed (M := W F) (baseMap t.lift) c.target x d

theorem matched_apply (x : t.T) (b : Frame t.T x) (d : Frame (W F) (baseMap t.lift x))
    (h : A.Matched x b d) (v : E t.T.dim) (r : E F.P.dim) (w : c.Fiber) :
    A.src c x b (v,r,w) = dst c x d (standard t v r,w) := by
  change c.target x (A.D x (b.equivFun.symm v) + A.N x r,w) =
    c.target x (d.equivFun.symm (standard t v r),w)
  rw [h v r]

variable [PreconnectedSpace t.T]

theorem sourceRatio (o : GEO12.Orientation t.T) (x y : t.T)
    (b : Frame t.T x) (b' : Frame t.T y) :
    ratio (A.src c x b) (A.src c y b') * o.sign x b = o.sign y b' := by
  apply frame_ratio (M := t.T) id (A.extended c) o continuous_id _ _ x y b b'
  · intro v
    change Continuous (fun y : t.T => c.target y (A.D y 0 + A.N y v.1,v.2))
    simp only [map_zero,zero_add]
    exact c.target_cont id continuous_id (fun y => A.N y v.1) (fun _ => v.2)
      (A.normal.comp (continuous_id.prodMk continuous_const)) continuous_const
  · intro U k hk i
    change ContinuousOn (fun y => c.target y (A.D y (k y i) + A.N y 0,0)) U
    simp only [map_zero,add_zero]
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact c.target_cont Subtype.val continuous_subtype_val (fun y : U => A.D y.val (k y.val i))
      (fun _ => 0) (A.tangent.comp (continuousOn_iff_continuous_domRestrict.mp
        (hk i).continuousOn)) continuous_const

theorem targetRatio (x y : t.T) (d : Frame (W F) (baseMap t.lift x))
    (d' : Frame (W F) (baseMap t.lift y)) :
    ratio (dst c x d) (dst c y d') * F.R.o.sign (baseMap t.lift x) d =
      F.R.o.sign (baseMap t.lift y) d' := by
  apply frame_ratio (M := W F) (baseMap t.lift) c.target F.R.o
    t.smooth.continuous _ _ x y d d'
  · intro v
    change Continuous (fun y => c.target y (0,v))
    simp only [Cap.target_apply,map_zero,zero_add]
    exact eval_pair (fun x n => (c.normalAt x n).val) c.normalAt_cont continuous_id
      (continuous_const (y := v))
  · intro U k hk i
    change ContinuousOn (fun y => c.target y (k (baseMap t.lift y) i,0)) (baseMap t.lift ⁻¹' U)
    simp only [Cap.target_apply,map_zero,Submodule.coe_zero,add_zero]
    exact NormalBundles.derivCont F.R.b.regular (baseMap t.lift) _
      (fun y => k (baseMap t.lift y) i) ((hk i).continuousOn.comp t.smooth.continuous.continuousOn
        (show Set.MapsTo (baseMap t.lift) (baseMap t.lift ⁻¹' U) U from fun _ h => h))

/-- A matching sign at any one frame propagates across the trace.
The change of frame in the fixed complement is the same on both sides. -/
theorem orientedFrom (c : Cap t) (o : GEO12.Orientation t.T)
    (x : t.T) (b : Frame t.T x) (d : Frame (W F) (baseMap t.lift x))
    (h : A.Matched x b d) (hs : o.sign x b = F.R.o.sign (baseMap t.lift x) d) :
    A.Oriented o := by
  intro y b'
  obtain ⟨d',h'⟩ := A.matchFrame y b'
  refine ⟨d',h',?_⟩
  have eq : (A.src c x b).symm.trans (A.src c y b') =
      (dst c x d).symm.trans (dst c y d') := by
    apply LinearEquiv.ext
    intro z
    obtain ⟨⟨v,r,w⟩,rfl⟩ := (A.src c x b).surjective z
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      A.matched_apply c x b d h,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact A.matched_apply c y b' d' h' _ _ _
  rw [← A.sourceRatio c o x y b b',← targetRatio c x y d d',hs,ratio,ratio,eq]

def scale (o : GEO12.Orientation t.T) (s : ℝ) (hs : |s| = 1) : GEO12.Orientation t.T where
  sign x b := s * o.sign x b
  unit x b := by rw [abs_mul,hs,o.unit,one_mul]
  change x b d := by rw [o.change x b d,mul_left_comm]
  continuous U h b hb := continuousOn_const.mul (o.continuous U h b hb)

/-- The prescribed frame fixes the sign if there is a boundary.
For an unpunctured sphere choose the orientation using one comparison frame. -/
theorem orient (hc : Capped t) :
    ∃ o, BoundaryOrientation t.j o F.sp ∧ A.Oriented o := by
  obtain ⟨c⟩ := OddNullStable.cap hc
  cases isEmpty_or_nonempty F.P with
  | inr hp =>
    obtain ⟨p⟩ := hp
    obtain ⟨q⟩ := aligned t p
    refine ⟨t.o,t.induced,A.orientedFrom c t.o _ q.b q.d ?_ q.sign⟩
    intro v r
    have bd : t.j.incl p ∈ t.T.model.boundary t.T := by rw [← t.full]; exact Set.mem_range_self _
    rw [A.edgeD _ bd,A.edgeN,q.standard_apply]
  | inl hp =>
    cases isEmpty_or_nonempty t.T with
    | inl ht => exact ⟨t.o,t.induced,fun x => isEmptyElim x⟩
    | inr ht =>
      obtain ⟨x⟩ := ht
      let b : Frame t.T x := Pi.basisFun ℝ _
      obtain ⟨d,hd⟩ := A.matchFrame x b
      let s := F.R.o.sign (baseMap t.lift x) d * t.o.sign x b
      have hs : |s| = 1 := by unfold s; rw [abs_mul,F.R.o.unit,t.o.unit,one_mul]
      let o := scale (t := t) t.o s hs
      refine ⟨o,(fun p => isEmptyElim p),A.orientedFrom c o x b d hd ?_⟩
      change (F.R.o.sign _ d * t.o.sign x b) * t.o.sign x b = _
      rw [mul_assoc]
      have hb := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (t.o.unit x b)
      rcases hb with hb|hb <;> simp [hb]

end FrameComparison

/-- Use the actual round marking throughout perturbation, stabilization
and cancellation. The comparison is oriented, with the tangent columns
followed by the specified normal columns. -/
theorem orientedConstruction (F : Family) (compatible : ∀ i, Compatible F i) (hn : Null F) :
    ∃ (t : Trace F) (A : FrameComparison t), Punctured t ∧ ProductEnds t ∧ Capped t ∧
      A.Oriented t.o ∧ DoubleTraceSpec.Generic t.data := by
  obtain ⟨m⟩ := OddNullRound.exists_round F
  obtain ⟨t,ht,hj,pt,et,ct⟩ := Tree.smoothTrace m hn
  obtain ⟨r,rt,rj,pr,er,cr,gen⟩ := Perturb.generalPosition t pt et ct
  have T : r.T = m.T := rt.trans ht
  have j : HEq r.j m.j := rj.trans hj
  have stable := OddNullStable.stable F m r T j compatible er cr
  obtain ⟨D,N,bij,cd,cn,bd,bn⟩ := OddNullCancel.cancel F m r T j stable er
  let A : FrameComparison r := ⟨D,N,bij,cd,cn,bd,bn⟩
  let : PreconnectedSpace r.T := T.symm ▸ OddNullStable.trace_preconnected m
  obtain ⟨o,ho,orient⟩ := A.orient cr
  let z : Trace F := { r with o := o, induced := ho }
  let B : FrameComparison z := ⟨D,N,bij,cd,cn,bd,bn⟩
  exact ⟨z,B,pr,er,cr,orient,gen⟩

theorem construction : Construction := by
  intro F compatible hn
  obtain ⟨t,A,p,e,c,_,g⟩ := orientedConstruction F compatible hn
  exact ⟨t,p,e,c,A.comparison,g⟩

theorem oddNullTrace : OddNullTraceSpec.conclusion :=
  conclusionOfConstruction construction

/-- Change from the ambient cover to the cover pulled back from the normal
target. No injectivity hypothesis on the induced group homomorphism is needed. -/
theorem targetVanishing (compatible : ∀ i, Compatible F i) (hn : Null F)
    (r : Finset (F.P × F.P)) (a : Labels F) (h : Represents F r a) :
    let φ := (⟨F.R.f,rfl⟩ : PointedMap (W F) F.X F.b (F.R.f F.b)).induced
    let v := fun x : F.P => SubgroupCover.mkClass ⊥ ((F.lift x).2.out.map F.R.f)
    (∀ p ∈ r, prepend (φ (a p)) (v p.2) = v p.1) ∧
    (∑ p ∈ r, project F.P.dim (MonoidAlgebra.single (φ (a p)) (weight F p))) = 0 := by
  intro φ v
  obtain ⟨t,_,_,_,hc,hg⟩ := construction F compatible hn
  refine ⟨?_,?_⟩
  · intro p hp
    have e := DoubleTrace.projectLabel t.data F.R.f
      (((represents_iff t r a).mpr h).1 p hp).2
    change prepend (φ (a p)) (DoubleTrace.projectLift t.data F.R.f (t.lift (t.j.incl p.2))) =
      DoubleTrace.projectLift t.data F.R.f (t.lift (t.j.incl p.1)) at e
    rw [t.rim,t.rim] at e
    exact e
  · have e := congrArg (DoubleTrace.changeLabels F.P.dim φ) ((vanishing t hg hc).2 r a h)
    unfold total at e
    rw [map_sum,map_zero] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro p _
    exact (DoubleTrace.changeLabels_term t.data φ (a p) (weight F p)).symm

/-- With embedded factors the count consists entirely of mutual terms.
The path changes may be chosen separately even for copies in one seam. -/
theorem seam (compatible : ∀ i, Compatible F i) (hn : Null F)
    (emb : ∀ i, Function.Injective (F.g ∘ F.e i))
    (u : F.P → Total F.b) (g : Fin F.n → Pi1 (W F) F.b)
    (paths : ∀ x, F.lift x = prepend (g (index F x))⁻¹ (u x))
    (a : Labels F) (base : ∀ p ∈ hits F, prepend (a p) (u p.2) = u p.1) :
    ∃ r : Finset (F.P × F.P),
      (∀ p, p ∈ r ↔ p ∈ hits F ∧ index F p.1 < index F p.2) ∧
      (∑ p ∈ r, project F.P.dim (MonoidAlgebra.single
        ((g (index F p.1))⁻¹ * a p * g (index F p.2)) (weight F p))) = 0 := by
  obtain ⟨t,_,_,_,hc,hg⟩ := construction F compatible hn
  have fin : (hits F).Finite := (DoubleTrace.compactification t.data hg).2.1
  let r := fin.toFinset.filter fun p => index F p.1 < index F p.2
  have mem (p) : p ∈ r ↔ p ∈ hits F ∧ index F p.1 < index F p.2 := by
    simp only [r,Finset.mem_filter,Set.Finite.mem_toFinset]
  refine ⟨r,mem,?_⟩
  apply (vanishing t hg hc).2 r (fun p => (g (index F p.1))⁻¹ * a p * g (index F p.2))
  constructor
  · intro p hp
    have h := ((mem p).mp hp).1
    refine ⟨h,?_⟩
    rw [paths,paths]
    exact translated (R := F.R) (base p h) _ _
  · intro p hp
    have hs : p.swap ∈ hits F := ⟨Ne.symm hp.1,hp.2.symm⟩
    rw [mem,mem,and_iff_right hp,and_iff_right hs,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (separate emb hp)⟩

end IndexGeometry.TOP08.OddNullTrace
