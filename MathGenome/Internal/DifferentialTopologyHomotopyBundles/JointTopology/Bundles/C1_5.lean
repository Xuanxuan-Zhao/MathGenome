import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPathPartition
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Sort
noncomputable section
namespace JointTopology.Covering
open unitInterval Grid Bundles Specs.Geo0702.Core.Principal Set Filter Topology
universe u v w
variable {B E X Y : Type u} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace Y] {D : B → Type v} [∀ b, TopologicalSpace (D b)] {A : Type u}
  {inc : ∀ b, D b → E} {op : A → ∀ b, D b → D b → D b}
  {H : C(X × I,B)}

def restrictH (H : C(X × I,B)) (U : Set X) : C(U × I,B) :=
  ⟨fun z => H (z.1.val,z.2), H.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

structure Patch (H : C(X × I,B)) (inc : ∀ b, D b → E)
    (op : A → ∀ b, D b → D b → D b) where
  U : X → Set X
  p : PartitionOfUnity X X univ
  sub : p.IsSubordinate U
  opened : ∀ i, IsOpen (U i)
  tr : ∀ i, Transport (restrictH H (U i)) inc op

namespace Patch
variable (P : Patch H inc op)
open Classical in
def step (i x : X) (s t : I) (h : x ∉ P.U i → s = t) :
    D (H (x,s)) ≃ₜ D (H (x,t)) :=
  if hx : x ∈ P.U i then (P.tr i).move ⟨x,hx⟩ s t
  else (h hx) ▸ (Homeomorph.refl (D (H (x,s))))

theorem inside (i x : X) (s t : I) (h : x ∉ P.U i → s = t) (hx : x ∈ P.U i) :
    P.step i x s t h = (P.tr i).move ⟨x,hx⟩ s t := dite_eq_left hx

theorem diag (i x : X) (s : I) (v : D (H (x,s))) :
    P.step i x s s (fun _ => rfl) v = v := by
  by_cases hx : x ∈ P.U i
  · rw [P.inside _ _ _ _ _ hx]
    exact (P.tr i).same _ _ _
  · simp [step,hx]

theorem outside (i x : X) (s t : I) (h : x ∉ P.U i → s = t)
    (he : s = t) (v : D (H (x,s))) : inc _ (P.step i x s t h v) = inc _ v := by
  subst t
  rw [P.diag]

theorem joint (i : X) (x : Y → X) (s t : Y → I)
    (h : ∀ y, x y ∉ P.U i → s y = t y)
    (eq : ∀ y, P.p i (x y) = 0 → s y = t y) (v : ∀ y, D (H (x y,s y)))
    (hx : Continuous x) (hs : Continuous s) (ht : Continuous t)
    (hv : Continuous fun y => inc _ (v y)) :
    Continuous fun y => inc _ (P.step i (x y) (s y) (t y) (h y) (v y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : x y ∈ P.U i
  · apply ContinuousOn.continuousAt (s := x ⁻¹' P.U i) _ ((P.opened i).preimage hx |>.mem_nhds hy)
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((P.tr i).joint (fun z : x ⁻¹' P.U i => ⟨x z.val,z.property⟩)
      (fun z => s z.val) (fun z => t z.val) (fun z => v z.val)
      ((hx.comp continuous_subtype_val).subtype_mk _) (hs.comp continuous_subtype_val)
      (ht.comp continuous_subtype_val) (hv.comp continuous_subtype_val)).congr ?_
    intro z
    exact congrArg (fun e : D (H (x z.val,s z.val)) ≃ₜ D (H (x z.val,t z.val)) =>
      inc _ (e (v z.val))) (P.inside _ _ _ _ _ z.property).symm
  · apply hv.continuousAt.congr
    have hn : x y ∈ (tsupport (P.p i))ᶜ := fun a => hy (P.sub i a)
    filter_upwards [hx.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with z hz
    exact (P.outside _ _ _ _ _ (eq z (not_ne_iff.mp fun hn => hz (subset_closure hn))) _).symm

theorem rev (i x : X) (s t : I) (h : x ∉ P.U i → s = t) :
    (P.step i x s t h).symm = P.step i x t s (fun a => (h a).symm) := by
  by_cases hx : x ∈ P.U i
  · rw [P.inside _ _ _ _ _ hx, P.inside _ _ _ _ _ hx]
    exact (P.tr i).reverse _ _ _
  · have := h hx
    subst t
    simp [step,hx]

def time (t : I) (r : ℝ) : I := projIcc 0 1 zero_le_one (t.val * r)
@[simp] theorem time_zero (t : I) : time t 0 = 0 := by simp [time]
@[simp] theorem time_one (t : I) : time t 1 = t := by simp [time]

abbrev State (H : C(X × I,B)) (D : B → Type v) [∀ b, TopologicalSpace (D b)] (x : X) (t : I) :=
  Σ r : ℝ, D (H (x,0)) ≃ₜ D (H (x,time t r))

theorem vanishes (i x : X) (hx : x ∉ P.U i) : P.p i x = 0 :=
  not_ne_iff.mp fun hn => hx (P.sub i (subset_closure hn))

def advance (i x : X) (t : I) (q : State H D x t) : State H D x t :=
  ⟨q.1 + P.p i x, q.2.trans (P.step i x (time t q.1) (time t (q.1 + P.p i x))
    (fun hx => by rw [P.vanishes i x hx, add_zero]))⟩

/-- The tail runs first, so sorting in decreasing order processes the
weights in increasing order. Each state records the weight already used
and the resulting isomorphism out of the initial fiber. -/
def run (x : X) (t : I) : List X → State H D x t
  | [] => ⟨0, by rw [time_zero]; exact Homeomorph.refl _⟩
  | i :: l => P.advance i x t (run x t l)

theorem run_nil (x : X) (t : I) (v : D (H (x,0))) :
    inc _ ((P.run x t []).2 v) = inc _ v := by
  change inc _ ((show D (H (x,0)) ≃ₜ D (H (x,time t 0)) from
    by rw [time_zero]; exact Homeomorph.refl _) v) = _
  generalize time_zero t = h
  generalize time t 0 = a at h ⊢
  subst a
  rfl

theorem run_sum (x : X) (t : I) (l : List X) :
    (P.run x t l).1 = (l.map (fun i => P.p i x)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [run,advance,ih,add_comm]

theorem skip (i x : X) (t : I) (q : State H D x t) (h : P.p i x = 0) :
    P.advance i x t q = q := by
  have e : ∀ a : ℝ, a = 0 → ∀ h : x ∉ P.U i → time t q.1 = time t (q.1+a),
      (⟨q.1+a,q.2.trans (P.step i x _ _ h)⟩ : State H D x t) = q := by
    intro a ha
    subst a
    rw [add_zero]
    intro h
    have he : q.2.trans (P.step i x _ _ h) = q.2 :=
      Homeomorph.ext fun v => P.diag _ _ _ _
    rw [he]
  exact e _ h _

/-- Enlarging the finite set of active indices only inserts identity steps. -/
theorem reduce [LinearOrder X] (x : X) (t : I) (s : Finset X)
    (hs : P.p.finsupport x ⊆ s) :
    P.run x t (s.sort (· ≥ ·)) = P.run x t ((P.p.finsupport x).sort (· ≥ ·)) := by
  let f := fun i => decide (i ∈ P.p.finsupport x)
  have e (l : List X) : P.run x t l = P.run x t (l.filter f) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases hi : i ∈ P.p.finsupport x
      · rw [List.filter_cons_of_pos (show f i = true from decide_eq_true hi),run,run,ih]
      · have hz : P.p i x = 0 := not_ne_iff.mp fun hn => hi ((P.p.mem_finsupport _).mpr hn)
        rw [List.filter_cons_of_neg (show ¬ f i = true by simp [f,hz]),run,P.skip _ _ _ _ hz,ih]
  rw [e (s.sort (· ≥ ·))]
  have eq : ((s.sort (· ≥ ·)).filter f).toFinset = P.p.finsupport x := by
    ext i
    simp [f]
    exact fun hn => hs ((P.p.mem_finsupport _).mpr hn)
  have hsort := (List.toFinset_sort (· ≥ ·)
    ((s.sort_nodup (· ≥ ·)).filter f)).mpr ((s.pairwise_sort (· ≥ ·)).filter f)
  rw [eq] at hsort
  rw [hsort]

theorem run_cont (x : Y → X) (t : Y → I) (hx : Continuous x) (ht : Continuous t)
    (v : ∀ y, D (H (x y,0))) (l : List X) :
    Continuous (fun y => (P.run (x y) (t y) l).1) ∧
    (Continuous (fun y => inc _ (v y)) ↔
      Continuous (fun y => inc _ ((P.run (x y) (t y) l).2 (v y)))) := by
  induction l with
  | nil =>
    refine ⟨continuous_const, ?_⟩
    simp only [P.run_nil]
  | cons i l ih =>
    let q := fun y => P.run (x y) (t y) l
    let s := fun y => time (t y) (q y).1
    let r := fun y => time (t y) ((q y).1 + P.p i (x y))
    have hc := ih.1.add ((P.p i).continuous.comp hx)
    have hs : Continuous s := continuous_projIcc.comp (ht.subtype_val.mul ih.1)
    have hr : Continuous r := continuous_projIcc.comp (ht.subtype_val.mul hc)
    have eq (y) (e : P.p i (x y) = 0) : s y = r y := by simp [s,r,e]
    have h (y) (a : x y ∉ P.U i) := eq y (P.vanishes i _ a)
    let w := fun y => (q y).2 (v y)
    refine ⟨hc, ih.2.trans ⟨P.joint i x s r h eq w hx hs hr, ?_⟩⟩
    intro hv
    refine (P.joint i x r s (fun y a => (h y a).symm) (fun y a => (eq y a).symm)
      (fun y => P.step i _ _ _ (h y) (w y)) hx hr hs hv).congr ?_
    intro y
    rw [← P.rev i _ _ _ (h y), Homeomorph.symm_apply_apply]

theorem run_rules (x : X) (t : I) (l : List X) :
    let q := P.run x t l
    ((∀ s r, H (x,s) = H (x,r)) → ∀ v, inc _ (q.2 v) = inc _ v) ∧
    ∀ a v w, q.2 (op a _ v w) = op a _ (q.2 v) (q.2 w) := by
  induction l with
  | nil =>
    refine ⟨fun _ => P.run_nil x t, ?_⟩
    change let e : D (H (x,0)) ≃ₜ D (H (x,time t 0)) := by rw [time_zero]; exact Homeomorph.refl _
           ∀ a v w, e (op a _ v w) = op a _ (e v) (e w)
    generalize time_zero t = h
    generalize time t 0 = a at h ⊢
    subst a
    exact fun _ _ _ => rfl
  | cons i l ih =>
    by_cases hx : x ∈ P.U i
    · simp only [run, advance, P.inside _ _ _ _ _ hx]
      exact ⟨fun hc v => ((P.tr i).stationary ⟨x,hx⟩ hc _ _ _).trans (ih.1 hc v),
        fun a v w => (congrArg ((P.tr i).move ⟨x,hx⟩ _ _) (ih.2 a v w)).trans ((P.tr i).respects _ _ _ _ _ _)⟩
    · rw [run,P.skip _ _ _ _ (P.vanishes i x hx)]
      exact ih

variable [LinearOrder X]
def full (x : X) (t : I) := P.run x t ((P.p.finsupport x).sort (· ≥ ·))

theorem endTime (x : X) (t : I) : time t (P.full x t).1 = t := by
  rw [full,run_sum,← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    P.p.sum_finsupport (mem_univ x),time_one]

theorem finish (x : X) (t : I) :
    ∃ e : D (H (x,0)) ≃ₜ D (H (x,t)),
      (∀ v, inc _ (e v) = inc _ ((P.full x t).2 v)) ∧
      ∀ a v w, e (op a _ v w) = op a _ (e v) (e w) := by
  have law : ∀ a v w, (P.full x t).2 (op a _ v w) =
      op a _ ((P.full x t).2 v) ((P.full x t).2 w) := (P.run_rules x t _).2
  have eq := P.endTime x t
  generalize (P.full x t).2 = e at law ⊢
  generalize time t (P.full x t).1 = s at eq e
  subst s
  exact ⟨e,fun _ => rfl,law⟩

/-- Use one finite list throughout a neighborhood. The equivalence of
continuity for sections encodes continuity in both directions. -/
theorem full_cont (x : Y → X) (t : Y → I) (hx : Continuous x) (ht : Continuous t)
    (v : ∀ y, D (H (x y,0))) :
    Continuous (fun y => inc _ (v y)) ↔
      Continuous (fun y => inc _ ((P.full (x y) (t y)).2 (v y))) := by
  let f := fun y => inc _ (v y)
  let g := fun y => inc _ ((P.full (x y) (t y)).2 (v y))
  have loc (y : Y) : ∃ S ∈ 𝓝 y, ContinuousOn f S ↔ ContinuousOn g S := by
    obtain ⟨s,hs⟩ := P.p.exists_finset_nhds (x y)
    let S := {z | P.p.finsupport (x z) ⊆ s}
    have mem : S ∈ 𝓝 y := by
      filter_upwards [hx.continuousAt.eventually hs] with z hz
      exact fun _ hi => hz.2 ((P.p.mem_finsupport _).mp hi)
    refine ⟨S,mem,?_⟩
    rw [continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
    have e : (fun z : S => g z.val) = (fun z : S =>
        inc _ ((P.run (x z.val) (t z.val) (s.sort (· ≥ ·))).2 (v z.val))) := by
      funext z
      rw [P.reduce _ _ _ z.property]
      rfl
    change _ ↔ Continuous (fun z : S => g z.val)
    rw [e]
    exact (P.run_cont _ _ (hx.comp continuous_subtype_val) (ht.comp continuous_subtype_val)
      (fun z : S => v z.val) _).2
  constructor <;> intro hc <;> apply continuous_iff_continuousAt.mpr <;> intro y <;>
    obtain ⟨S,hS,e⟩ := loc y
  · exact (e.mp hc.continuousOn).continuousAt hS
  · exact (e.mpr hc.continuousOn).continuousAt hS

theorem transport (P : Patch H inc op) : Nonempty (Transport H inc op) := by
  choose e he law using P.finish
  have cont {Z : Type u} [TopologicalSpace Z] (x : Z → X) (t : Z → I)
      (hx : Continuous x) (ht : Continuous t) (v : ∀ z, D (H (x z,0))) :
      Continuous (fun z => inc _ (v z)) ↔ Continuous (fun z => inc _ (e (x z) (t z) (v z))) := by
    simp only [he]
    exact P.full_cont x t hx ht v
  have fix (x) (h : ∀ s t, H (x,s) = H (x,t)) (t) (v) :
      inc _ (e x t v) = inc _ v := (he x t v).trans ((P.run_rules x t _).1 h v)
  refine ⟨fun x s t => (e x s).symm.trans (e x t), ?_, ?_, fun _ _ _ => rfl, ?_, ?_⟩
  · intro Z _ x s t v hx hs ht hv
    apply (cont x t hx ht (fun z => (e (x z) (s z)).symm (v z))).mp
    apply (cont x s hx hs _).mpr
    simpa using hv
  · exact fun x s v => (e x s).apply_symm_apply v
  · intro x h s t v
    refine (fix x h t _).trans ?_
    simpa using (fix x h s ((e x s).symm v)).symm
  · intro x s t a v w
    have inv : (e x s).symm (op a _ v w) =
        op a _ ((e x s).symm v) ((e x s).symm w) := by
      apply (e x s).injective
      simp [law]
    simp only [Homeomorph.trans_apply, inv, law]
end Patch

theorem glue {Cvr : Set B → Prop}
    (num : NumerableBy (fun U => ∀ S ⊆ U, Cvr S))
    (grid : ∀ {Z : Type u} [TopologicalSpace Z] (K : C(Z × I,B)),
      Subdivision K Cvr → Nonempty (Transport K inc op))
    (H : C(X × I,B)) : Nonempty (Transport H inc op) := by
  obtain ⟨ι,U,hU,c⟩ := num
  obtain ⟨V,p,hp,d⟩ := pathPartition hU H
  have tr (x : X) : Nonempty (Transport (restrictH H (V x)) inc op) := by
    apply grid
    obtain ⟨_,_,n,t,i,h0,hm,hn,h⟩ := d x
    refine ⟨n,t,h0,hn,fun k hk => ⟨hm (Nat.le_succ _), c (i ⟨k,hk⟩) _ ?_⟩⟩
    rintro _ ⟨⟨y,s⟩,⟨_,hs⟩,rfl⟩
    exact h ⟨k,hk⟩ y.val y.property s hs
  obtain ⟨ord,_⟩ := exists_wellFoundedLT X
  exact Patch.transport ⟨V,p,hp,fun x => (d x).1,fun x => (tr x).some⟩

def between (T : Transport H inc op) (x : Y → X) (s t : Y → I)
    (hx : Continuous x) (hs : Continuous s) (ht : Continuous t) :
    Over inc op (fun y => H (x y,s y)) (fun y => H (x y,t y)) where
  e y := T.move (x y) (s y) (t y)
  law y := T.respects _ _ _
  forward y v hy hv := T.joint _ _ _ v (hx.comp hy) (hs.comp hy) (ht.comp hy) hv
  backward := by
    intro Z _ y v hy hv
    simp only [T.reverse]
    exact T.joint _ _ _ v (hx.comp hy) (ht.comp hy) (hs.comp hy) hv

def AllTransport (inc : ∀ b, D b → E) (op : A → ∀ b, D b → D b → D b) :=
  ∀ {Z : Type u} [TopologicalSpace Z] (H : C(Z × I,B)), Nonempty (Transport H inc op)

/-- Apply transport once to the family of all paths with a marked lift of
the initial point. Reindexing this lift places no size bound on Y. -/
theorem liftAll {p : E → B} (base : ∀ b v, p (inc b v) = b)
    (onto : ∀ b e, p e = b → ∃ v, inc b v = e) (all : AllTransport inc op)
    (Y : Type w) [TopologicalSpace Y] : Lifts p Y := by
  intro H f h
  let Z := {z : C(I,B) × E // p z.2 = z.1 0}
  let K : C(Z × I,B) := ⟨fun z => z.1.val.1 z.2,
    ((continuous_subtype_val.comp continuous_fst).fst).eval continuous_snd⟩
  obtain ⟨T⟩ := all K
  choose v hv using fun z : Z => onto (K (z,0)) z.val.2 z.property
  let g : Y → Z := fun y => ⟨(H.curry y,f y),h y⟩
  have hg : Continuous g := (H.curry.continuous.prodMk f.continuous).subtype_mk _
  have hc : Continuous (fun z : Z => inc _ (v z)) := by
    simp only [hv]
    exact continuous_subtype_val.snd
  have hl := T.joint Prod.fst (fun _ : Z × I => 0) Prod.snd (fun z => v z.1)
    continuous_fst continuous_const continuous_snd (hc.comp continuous_fst)
  refine ⟨⟨fun y => inc _ (T.move (g y.1) 0 y.2 (v (g y.1))),
    hl.comp ((hg.comp continuous_fst).prodMk continuous_snd)⟩, ?_, ?_, ?_⟩
  · intro y
    exact (congrArg (inc _) (T.same _ _ _)).trans (hv (g y))
  · exact fun z => base _ _
  · exact fun y hy t => (T.stationary (g y) hy 0 t _).trans (hv (g y))

theorem conclude {p : E → B} (base : ∀ b v, p (inc b v) = b)
    (onto : ∀ b e, p e = b → ∃ v, inc b v = e) (all : AllTransport inc op) :
    Conclusion.{u,v,w} p inc op := by
  refine ⟨?_,liftAll base onto all,fun n => liftAll base onto all _⟩
  intro Y _ H
  obtain ⟨T⟩ := all H
  exact ⟨⟨T⟩,⟨between T Prod.fst (fun _ => 0) Prod.snd continuous_fst continuous_const
    continuous_snd,fun y v => T.same y 0 v⟩,⟨between T id (fun _ => 0) (fun _ => 1)
    continuous_id continuous_const continuous_const⟩⟩

theorem contract (all : AllTransport inc op) (h : Contracts B) :
    ∃ b, Nonempty (Over inc op id (fun _ : B => b)) := by
  obtain ⟨b,H,h0,h1⟩ := h
  obtain ⟨T⟩ := all H
  have e : Nonempty (Over inc op (fun x => H (x,1)) (fun x => H (x,0))) :=
    ⟨between T id (fun _ => 1) (fun _ => 0) continuous_id continuous_const continuous_const⟩
  exact ⟨b, by simpa only [show (fun x => H (x,1)) = id from funext h1,
    show (fun x => H (x,0)) = (fun _ => b) from funext h0] using e⟩

theorem ordinary : ordinaryType.{u,w} := by
  intro B E J _ _ F _ P num
  apply conclude (fun b v => v.property) (fun b e h => ⟨⟨e,h⟩,rfl⟩)
  let Q : LocalBundle F B E := { P with
    charts := fun i => {c | ∀ x ∈ c.baseSet, P.index x = i}
    constant_index := fun _ _ h => h
    covers := by
      intro x
      obtain ⟨c,h,hx⟩ := P.covers x
      exact ⟨c,P.constant_index _ _ h,hx⟩ }
  intro X _ H
  refine glue (Cvr := fun S => ∃ j, ∃ c ∈ Q.charts j, S ⊆ c.baseSet) ?_
    (fun K h => Grid.ordinary Q K h) H
  obtain ⟨ι,U,hu,h⟩ := num
  refine ⟨ι,U,hu,fun i S hs => ?_⟩
  obtain ⟨j,c,hc,hj⟩ := h i
  exact ⟨j,c,by change ∀ x ∈ c.baseSet, P.index x = j; rwa [hc],hc.symm ▸ hs⟩

open private restrictPoint fiberChart from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport

theorem principal : principalType.{u,w} := by
  intro B E G _ _ _ _ P num
  have all : AllTransport (D := Fiber P.proj) (fun _ v => v.val) (actOp P) := by
    let Q : PrincipalBundle G B E := { P with
      charts := univ
      covers := by
        intro x
        obtain ⟨c,_,hx⟩ := P.covers x
        exact ⟨c,mem_univ _,hx⟩ }
    intro X _ H
    refine glue (Cvr := fun S => ∃ c ∈ Q.charts, S ⊆ c.baseSet) ?_
      (fun K h => Grid.principal Q K h) H
    obtain ⟨ι,U,hu,h⟩ := num
    refine ⟨ι,U,hu,fun i S hs => ?_⟩
    obtain ⟨c,hc⟩ := h i
    exact ⟨c,mem_univ _,hc.symm ▸ hs⟩
  refine ⟨conclude (fun b v => v.property) (fun b e h => ⟨⟨e,h⟩,rfl⟩) all, ?_⟩
  intro h
  obtain ⟨b,⟨m⟩⟩ := contract all h
  obtain ⟨c,_,hb⟩ := P.covers b
  let d : LocalChart P.proj G :=
    ⟨c.baseSet,c.isOpen_baseSet,c.trivialization,c.over_base⟩
  let a := fiberChart d b hb
  let v : ∀ e, Fiber P.proj (P.proj e) := fun e => ⟨e,rfl⟩
  let f := fun e => (P.proj e,a (m.e (P.proj e) (v e)))
  let g := fun z : B × G => ((m.e z.1).symm (a.symm z.2)).val
  have cv := m.forward P.proj v P.continuous_proj continuous_id
  have cf : Continuous f := P.continuous_proj.prodMk
    (a.continuous.comp (cv.subtype_mk (fun e => (m.e (P.proj e) (v e)).property)))
  have cg : Continuous g := m.backward Prod.fst (fun z => a.symm z.2) continuous_fst
    (continuous_subtype_val.comp (a.symm.continuous.comp continuous_snd))
  have left (e) : g (f e) = e := by simp [g,f,v]
  have rightAux (x : B) (w : Fiber P.proj x) :
      f w.val = (x,a (m.e x w)) := by
    rcases w with ⟨e,rfl⟩
    rfl
  have right (z) : f (g z) = z := by
    unfold g
    rw [rightAux]
    change (z.1,a (m.e z.1 ((m.e z.1).symm (a.symm z.2)))) = z
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  refine ⟨⟨⟨f,g,left,right⟩,cf,cg⟩,fun _ => rfl,?_⟩
  intro e r
  change (f _).2 = (f _).2 * r
  have eq := congrArg Prod.snd (rightAux (P.proj e) (actOp P r _ (v e) (v e)))
  refine eq.trans ?_
  change a (m.e _ (actOp P r _ (v e) (v e))) = _
  rw [m.law]
  let w := m.e (P.proj e) (v e)
  exact c.equivariant (restrictPoint d hb w) r
    (restrictPoint d hb (actOp P r b w w)).property

theorem vector : vectorType.{u,w} := by
  intro B _ 𝕜 _ V num
  have all : AllTransport (D := V.E) (fun b v => (⟨b,v⟩ : V.Total)) (linOp V) := by
    intro X _ H
    refine glue (Cvr := fun S => ∃ c : Bundle.Trivialization V.F V.proj,
      c.IsLinear 𝕜 ∧ S ⊆ c.baseSet) ?_ (fun K h => Grid.vector V K h) H
    obtain ⟨ι,U,hu,h⟩ := num
    refine ⟨ι,U,hu,fun i S hs => ?_⟩
    obtain ⟨c,lin,hc⟩ := h i
    exact ⟨c,lin,hs.trans hc⟩
  refine ⟨conclude (fun b v => rfl) ?_ all, ?_⟩
  · rintro b ⟨x,v⟩ h
    change x = b at h
    subst b
    exact ⟨v,rfl⟩
  intro h
  obtain ⟨b,⟨m⟩⟩ := contract all h
  let f := fun z : V.Total => (z.1,m.e z.1 z.2)
  let g := fun z : B × V.E b => (⟨z.1,(m.e z.1).symm z.2⟩ : V.Total)
  have cp : Continuous V.proj := FiberBundle.continuous_proj V.F V.E
  have cv := m.forward V.proj (fun z => z.2) cp continuous_id
  have cf : Continuous f := cp.prodMk
    ((FiberBundle.totalSpaceMk_isInducing V.F V.E b).continuous_iff.mpr cv)
  have cg : Continuous g := m.backward Prod.fst Prod.snd continuous_fst
    ((FiberBundle.continuous_totalSpaceMk V.F V.E b).comp continuous_snd)
  have left (z) : g (f z) = z := by simp [g,f]
  have right (z) : f (g z) = z := by simp [g,f]
  exact ⟨b,⟨⟨f,g,left,right⟩,cf,cg⟩,fun _ => rfl,fun x v w => m.law x none v w,
    fun x r v => m.law x (some ⟨r⟩) v v⟩

open private assemble fromChart from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport

/-- A common set of operations suffices for gluing. Only the coordinate
model of each individual strip depends on the local rank. -/
private theorem linearGrid (𝕜 : Type) [RCLike 𝕜] (p : E → B)
    [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]
    (K : C(X × I,B)) (grid : Subdivision K (linearDomain 𝕜 p)) :
    Nonempty (Transport K (D := Fiber p) (fun _ v => v.val) (fiberOp 𝕜 p)) := by
  refine assemble.{u,u,u} K grid ?_
  rintro S ⟨n,c,hs,lin⟩
  let M := ULift.{u} (Fin n → 𝕜)
  let model : Option (ULift.{u} 𝕜) → M → M → M :=
    fun a v w => match a with
    | none => ⟨v.down + w.down⟩
    | some r => ⟨r.down • v.down⟩
  refine ⟨M, inferInstance, fromChart c (fiberOp 𝕜 p) model ?_, hs⟩
  intro b h a v w
  cases a with
  | none => exact congrArg ULift.up ((lin b h).map_add v w)
  | some r => exact congrArg ULift.up ((lin b h).map_smul r.down v)

theorem varyingVector : varyingVectorType.{u,w} := by
  intro B E _ _ 𝕜 _ p _ _ hp num
  have all : AllTransport (D := Fiber p) (fun _ v => v.val) (fiberOp 𝕜 p) := by
    intro X _ H
    refine glue (Cvr := linearDomain 𝕜 p) ?_ (fun K h => linearGrid 𝕜 p K h) H
    obtain ⟨ι,U,hu,h⟩ := num
    refine ⟨ι,U,hu,fun i S hs => ?_⟩
    obtain ⟨n,c,hc,lin⟩ := h i
    exact ⟨n,c,hs.trans hc,lin⟩
  refine ⟨conclude (fun b v => v.property) (fun b e h => ⟨⟨e,h⟩,rfl⟩) all, ?_⟩
  intro h
  obtain ⟨b,⟨m⟩⟩ := contract all h
  let v : ∀ e, Fiber p (p e) := fun e => ⟨e,rfl⟩
  let f := fun e => (p e,m.e (p e) (v e))
  let g := fun z : B × Fiber p b => ((m.e z.1).symm z.2).val
  have cf : Continuous f := hp.prodMk
    ((m.forward p v hp continuous_id).subtype_mk (fun e => (m.e (p e) (v e)).property))
  have cg : Continuous g := m.backward Prod.fst Prod.snd continuous_fst
    (continuous_subtype_val.comp continuous_snd)
  have left (e) : g (f e) = e := by simp [g,f,v]
  have eval (x : B) (w : Fiber p x) : f w.val = (x,m.e x w) := by
    rcases w with ⟨e,rfl⟩
    rfl
  have right (z) : f (g z) = z := by
    unfold g
    rw [eval]
    exact Prod.ext rfl ((m.e z.1).apply_symm_apply z.2)
  refine ⟨b,⟨⟨f,g,left,right⟩,cf,cg⟩,fun _ => rfl,?_⟩
  intro x
  change IsLinearMap 𝕜 (fun w : Fiber p x => (f w.val).2)
  simp only [eval]
  exact ⟨fun v w => m.law x none v w, fun r v => m.law x (some ⟨r⟩) v v⟩

/- Realize the fiberwise descriptions on the shared pullback spaces. -/
namespace Over

def total {p : E → B} {f g : X → B}
    {o : A → ∀ b, Fiber p b → Fiber p b → Fiber p b}
    (m : Over (D := Fiber p) (fun _ v => v.val) o f g) :
    BundlePullbackTotal p f ≃ₜ BundlePullbackTotal p g where
  toFun z := ⟨(z.val.1,(m.e z.val.1 ⟨z.val.2,z.property.symm⟩).val),
    (m.e z.val.1 ⟨z.val.2,z.property.symm⟩).property.symm⟩
  invFun z := ⟨(z.val.1,((m.e z.val.1).symm ⟨z.val.2,z.property.symm⟩).val),
    ((m.e z.val.1).symm ⟨z.val.2,z.property.symm⟩).property.symm⟩
  left_inv z := Subtype.ext (Prod.ext rfl (congrArg Subtype.val
    ((m.e z.val.1).symm_apply_apply ⟨z.val.2,z.property.symm⟩)))
  right_inv z := Subtype.ext (Prod.ext rfl (congrArg Subtype.val
    ((m.e z.val.1).apply_symm_apply ⟨z.val.2,z.property.symm⟩)))
  continuous_toFun := (continuous_subtype_val.fst.prodMk
    (m.forward (fun z : BundlePullbackTotal p f => z.val.1)
      (fun z => ⟨z.val.2,z.property.symm⟩) continuous_subtype_val.fst
      continuous_subtype_val.snd)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.fst.prodMk
    (m.backward (fun z : BundlePullbackTotal p g => z.val.1)
      (fun z => ⟨z.val.2,z.property.symm⟩) continuous_subtype_val.fst
      continuous_subtype_val.snd)).subtype_mk _

omit [TopologicalSpace B] in
/-- For varying rank, the total pullback homeomorphism acts on each
fiber by this linear equivalence. -/
theorem varyingLinear {𝕜 : Type} [RCLike 𝕜] {p : E → B}
    [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]
    {f g : X → B}
    (m : Over (D := Fiber p) (fun _ v => v.val) (fiberOp 𝕜 p) f g) (x : X) :
    ∃ l : Fiber p (f x) ≃ₗ[𝕜] Fiber p (g x), ∀ v : Fiber p (f x),
      (m.total ⟨(x,v.val),v.property.symm⟩).val = (x,(l v).val) :=
  ⟨{ toEquiv := (m.e x).toEquiv
     map_add' := fun v w => m.law x none v w
     map_smul' := fun r v => m.law x (some ⟨r⟩) v v }, fun _ => rfl⟩

def principalIso {G : Type u} [Group G] [TopologicalSpace G]
    {P : PrincipalBundle G B E} {f g : C(X,B)}
    (m : Over (D := Fiber P.proj) (fun _ v => v.val) (actOp P) f g) :
    PrincipalIso (pullback P f f.continuous) (pullback P g g.continuous) where
  toHomeomorph := m.total
  over_base _ := rfl
  equivariant z a := by
    let v : Fiber P.proj (f z.val.1) := ⟨z.val.2,z.property.symm⟩
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val (m.law z.val.1 a v v)))

open Bundle in
def vectorIso {𝕜 : Type} [RCLike 𝕜] {V : VBundle 𝕜 B} {f g : C(X,B)}
    (m : Over (D := V.E) (fun b v => (⟨b,v⟩ : V.Total)) (linOp V) f g) :
    VBundle.Iso (V.pullback f) (V.pullback g) where
  equiv x := {
    toEquiv := (m.e x).toEquiv
    map_add' := fun v w => m.law x none v w
    map_smul' := fun r v => m.law x (some ⟨r⟩) v v }
  continuous := (inducing_pullbackTotalSpaceEmbedding V.F V.E (g : X → B)).continuous_iff.mpr
    ((Pullback.continuous_proj V.F V.E (f : X → B)).prodMk
      (m.forward (fun z : (V.pullback f).Total => z.1) (fun z => z.2)
        (Pullback.continuous_proj V.F V.E (f : X → B))
        (Pullback.continuous_lift V.F V.E (f : X → B))))
  continuous_inv := (inducing_pullbackTotalSpaceEmbedding V.F V.E (f : X → B)).continuous_iff.mpr
    ((Pullback.continuous_proj V.F V.E (g : X → B)).prodMk
      (m.backward (fun z : (V.pullback g).Total => z.1) (fun z => z.2)
        (Pullback.continuous_proj V.F V.E (g : X → B))
        (Pullback.continuous_lift V.F V.E (g : X → B))))

end Over

/-- The ordinary cube lifting result also supplies TOP04's version, since
the cube times the interval is already compact Hausdorff. -/
theorem serre {p : C(E,B)} [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
    (h : ∀ n : ℕ, Lifts p (Fin n → I)) :
    JointTopology.Homotopy.C1_5.IsSerreFibration p := by
  intro n H f hf
  let Y := Fin n → I
  let e : (Y × I) ≃ₜ JointTopology.Homotopy.HCG.K (Y × I) := {
    toEquiv := JointTopology.Homotopy.HCG.forgetK.symm
    continuous_toFun := by
      change @Continuous (Y × I) (Y × I) _ (TopologicalSpace.compactlyGenerated (Y × I)) id
      rw [← eq_compactlyGenerated]
      exact continuous_id
    continuous_invFun := by
      change @Continuous (Y × I) (Y × I) (TopologicalSpace.compactlyGenerated (Y × I)) _ id
      rw [← eq_compactlyGenerated]
      exact continuous_id }
  obtain ⟨l,hl,he,_⟩ := h n (H.comp ⟨e,e.continuous⟩) f hf
  exact ⟨l.comp ⟨e.symm,e.symm.continuous⟩,hl,fun y t => he (y,t)⟩

end JointTopology.Covering
