import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesMayCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesMayStrata
import Batteries.Tactic.OpenPrivate
noncomputable section
open Set Topology KTheoryFoundations.QuasifibrationExcisionSpec KTheoryFoundations.Topology
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesApproximation.May
open Layout Whisker StrataSpec Strata
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Shrink
variable {r n : ℕ} {Z : Type} [TopologicalSpace Z] {L : Layout Z}
open private homotopyEquivalence_isWeakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

/-- A based homotopy collapsing an invariant open neighborhood of the pole. -/
structure Pinch (r : ℕ) where
  f : I → Sph r → Sph r
  cont : Continuous fun z : I × Sph r => f z.1 z.2
  start : ∀ x, f 0 x = x
  fixed : ∀ t, f t (pole r) = pole r
  U : Set (Sph r)
  opened : IsOpen U
  mem : pole r ∈ U
  stable : ∀ t x, x ∈ U → f t x ∈ U
  kill : ∀ x ∈ U, f 1 x = pole r

/-- Choose the omitted point of the chart outside the finite set and the pole.
Contract the chart ball radially, tapering to the identity on an outer annulus. -/
lemma pinch_exists (hr : 1 ≤ r) (s : Set (Sph r)) (hs : s.Finite) :
    ∃ P : Pinch r, s ⊆ P.U := by
  classical
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let : Infinite (Sph r) := Infinite.of_injective _ (Scan.finite_open r).injective
  obtain ⟨q,hq⟩ := (hs.insert (pole r)).exists_notMem
  let : Fact (Module.finrank ℝ (Coord (r+1)) = r+1) := ⟨by simp [Coord]⟩
  let e := stereographic' r (E := Coord (r+1)) q
  have he : ∀ x ∈ insert (pole r) s, x ∈ e.source := by
    intro x hx
    rw [show e.source = {q}ᶜ from stereographic'_source _]
    exact fun (h : x = q) => hq (h ▸ hx)
  have hp := he _ (mem_insert _ _)
  have ht (v : Coord r) : v ∈ e.target := by simp [e]
  have hc := (e.symm.isOpenEmbedding (by simp [e]))
  let c := e (pole r)
  obtain ⟨R,hR⟩ := ((hs.insert (pole r)).image e).isBounded.subset_ball c
  let U := e.symm '' Metric.ball c R
  have hu : insert (pole r) s ⊆ U := fun x hx =>
    ⟨e x,hR (mem_image_of_mem _ hx),e.left_inv (he x hx)⟩
  let g (t : I) (v : Coord r) := c + (1-t.val * min 1 (max 0 (R+1-dist v c))) • (v-c)
  have cg : Continuous fun z : I × Coord r => g z.1 z.2 := by unfold g; fun_prop
  let f (t : I) (x : Sph r) := if x ∈ e.source then e.symm (g t (e x)) else x
  have fe (t : I) (v : Coord r) : f t (e.symm v) = e.symm (g t v) := by
    simp only [f,ite_eq_left (e.map_target (ht v)),e.right_inv (ht v)]
  have cf : Continuous fun z : I × Sph r => f z.1 z.2 := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.2 ∈ e.source
    · apply (hc.continuous.continuousAt.comp (cg.continuousAt.comp
        (continuousAt_fst.prodMk ((e.continuousAt hz).comp continuousAt_snd)))).congr
      filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds hz] with w hw
      exact (ite_eq_left (show w.2 ∈ e.source from hw)).symm
    · have closed := (isCompact_closedBall c (R+1) |>.image hc.continuous).isClosed
      have hn : z.2 ∉ e.symm '' Metric.closedBall c (R+1) := by
        rintro ⟨v,_,h⟩
        exact hz (h ▸ e.map_target (ht v))
      apply continuousAt_snd.congr
      filter_upwards [(closed.isOpen_compl.preimage continuous_snd).mem_nhds hn] with w hw
      symm
      dsimp [f]
      split
      next h =>
        have hd : ¬dist (e w.2) c ≤ R+1 := fun a => hw ⟨_,a,e.left_inv h⟩
        simp [g,max_eq_left (sub_nonpos.mpr (le_of_not_ge hd)),e.left_inv h]
      · rfl
  have fg (t : I) (v : Coord r) (hv : v ∈ Metric.ball c R) :
      g t v = c + (1-t.val) • (v-c) := by
    have h : 1 ≤ max 0 (R+1-dist v c) :=
      le_max_of_le_right (by linarith [Metric.mem_ball.mp hv])
    simp [g,min_eq_left h]
  refine ⟨⟨f,cf,?_,?_,U,hc.isOpenMap _ Metric.isOpen_ball,hu (mem_insert _ _),?_,?_⟩,
    fun x hx => hu (mem_insert_of_mem _ hx)⟩
  · intro x
    dsimp [f]
    split
    next h => simp [g,e.left_inv h]
    · rfl
  · intro t
    simp [f,hp,g,c,e.left_inv hp]
  · rintro t _ ⟨v,hv,rfl⟩
    rw [fe,fg t v hv]
    refine ⟨_,?_,rfl⟩
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.property.1))
      (by rw [← dist_eq_norm]; exact hv)
  · rintro _ ⟨v,hv,rfl⟩
    rw [fe,fg 1 v hv]
    simp [c,e.left_inv hp]

/-- The label and height maps preserve dead particles and full height. -/
structure Motion (r : ℕ) where
  f : I → Sph r → Sph r
  h : I → I → I
  cf : Continuous fun z : I × Sph r => f z.1 z.2
  ch : Continuous fun z : I × I => h z.1 z.2
  sf : ∀ x, f 0 x = x
  sh : ∀ x, h 0 x = x
  pole_eq : ∀ t, f t (pole r) = pole r
  bot : ∀ t, h t 0 = 0
  top : ∀ t, h t 1 = 1

namespace Motion
variable (M : Motion r)

def point (t : I) (u : Particle Z (Sph r)) : Particle Z (Sph r) :=
  (u.1,M.f t u.2.1,M.h t u.2.2)

omit [TopologicalSpace Z] in
lemma refl_live (t : I) (u : Particle Z (Sph r)) (h : live (pole r) (M.point t u)) :
    live (pole r) u :=
  ⟨fun e => h.1 ((congrArg (M.f t) e).trans (M.pole_eq t)),
   fun e => h.2 ((congrArg (M.h t) e).trans (M.bot t))⟩

def act (t : I) (u : L.Ordered (pole r) n) : L.Ordered (pole r) n :=
  ⟨M.point t ∘ u.val, by
    intro i j hij a b
    rcases u.property i j hij (M.refl_live _ _ a) (M.refl_live _ _ b) with h|h|h
    · exact Or.inl h
    · exact Or.inr (.inl ⟨h.1,(congrArg (M.h t) h.2).trans (M.top t)⟩)
    · exact Or.inr (.inr ⟨h.1,(congrArg (M.h t) h.2).trans (M.top t)⟩)⟩

lemma raw (t : I) (u : L.Raw (pole r)) :
    L.graph _ ⟨u.1,M.act t u.2⟩ =
      {x | live (pole r) x ∧ x ∈ M.point t '' L.graph _ u} := by
  ext x
  constructor
  · rintro ⟨h,i,rfl⟩
    exact ⟨h,_,⟨M.refl_live _ _ h,i,rfl⟩,rfl⟩
  · rintro ⟨h,_,⟨_,i,rfl⟩,rfl⟩
    exact ⟨h,i,rfl⟩

def run (t : I) : L.Total (pole r) → L.Total (pole r) :=
  Quotient.lift (fun u : L.Raw (pole r) => L.pack _ ⟨u.1,M.act t u.2⟩) (by
    intro u v h
    apply Quotient.sound
    exact (M.raw t u).trans (by rw [show L.graph _ u = L.graph _ v from h]; exact (M.raw t v).symm))

lemma graph_run (t : I) (x : L.Total (pole r)) :
    particles L r (M.run t x) =
      {u | live (pole r) u ∧ u ∈ M.point t '' particles L r x} := by
  obtain ⟨u,rfl⟩ := (L.pack_quot _).surjective x
  exact M.raw t u

lemma cont (L : Layout Z) : Continuous fun z : I × L.Total (pole r) => M.run z.1 z.2 := by
  apply (L.pack_quot _).continuous_lift_prod_right
  suffices hc : Continuous fun z : Σ n, L.Ordered (pole r) n × I =>
      L.pack (pole r) ⟨z.1,M.act z.2.2 z.2.1⟩ from
    hc.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
  apply continuous_sigma_iff.mpr
  intro m
  apply (L.pack_quot _).continuous.comp (f := fun z : L.Ordered (pole r) m × I =>
    (⟨m,M.act z.2 z.1⟩ : L.Raw _))
  apply continuous_sigmaMk.comp (f := fun z : L.Ordered (pole r) m × I => M.act z.2 z.1)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have a : Continuous fun z : L.Ordered (pole r) m × I => z.1.val i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  exact a.fst.prodMk ((M.cf.comp (continuous_snd.prodMk a.snd.fst)).prodMk
    (M.ch.comp (continuous_snd.prodMk a.snd.snd)))

lemma start (x : L.Total (pole r)) : M.run 0 x = x := by
  apply particles_inj
  rw [M.graph_run,show M.point (Z := Z) 0 = id by funext x; simp [point,M.sf,M.sh],image_id]
  exact Set.ext fun u => ⟨fun h => h.2,fun h => ⟨particles_live h,h⟩⟩

lemma moving_run (t : I) (x : L.Total (pole r)) :
    moving (M.run t x) = {u | flying u ∧ u ∈ M.point t '' moving x} := by
  unfold moving
  rw [M.graph_run]
  ext u
  constructor
  · rintro ⟨⟨h,v,hv,rfl⟩,k⟩
    exact ⟨⟨h,k⟩,v,⟨hv,fun e => k ((congrArg _ e).trans (M.top t))⟩,rfl⟩
  · rintro ⟨⟨h,k⟩,v,⟨hv,_⟩,e⟩
    exact ⟨⟨h,v,hv,e⟩,k⟩

variable {B : Type} [TopologicalSpace B] {p : C(L.Total (pole r),B)} {b : B}
def zero (A : Model L r p b) (t : I) : C(StrictFiber p b,StrictFiber p b) :=
  ⟨fun x => ⟨M.run t x.val,(A.zero_iff _).mpr (by
    rw [M.moving_run,(A.zero_iff _).mp x.property]; simp)⟩,
    ((M.cont L).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

lemma zero_hom (A : Model L r p b) :
    (ContinuousMap.id _).Homotopic (M.zero A 1) :=
  ⟨{ toFun := fun z => M.zero A z.1 z.2
     continuous_toFun := ((M.cont L).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
     map_zero_left := fun x => Subtype.ext (M.start x.val)
     map_one_left := fun _ => rfl }⟩
end Motion

def clip (x : ℝ) : I := ⟨max 0 (min 1 x),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
def stretch (t x : I) := clip (x.val + t.val * (2*x.val-1))
def cone (P : Pinch r) : Motion r where
  f := P.f
  h := stretch
  cf := P.cont
  ch := by unfold stretch clip; fun_prop
  sf := P.start
  sh x := by
    apply Subtype.ext
    simp [stretch,clip,min_eq_right x.property.2,max_eq_right x.property.1]
  pole_eq := P.fixed
  bot t := by
    apply Subtype.ext
    simp [stretch,clip,show -t.val ≤ 0 by linarith [t.property.1]]
  top t := by
    apply Subtype.ext
    simp [stretch,clip,t.property.1]

open ContinuousMap
variable {B E D : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace D]

lemma compare (e : E ≃ₕ B) (d : D ≃ₕ B) (f : C(E,D))
    (h : (d.toFun.comp f).Homotopic e.toFun) :
    ∃ a : E ≃ₕ D, a.toFun = f := by
  have ha : f.Homotopic (e.trans d.symm).toFun :=
    (d.left_inv.symm.comp (Homotopic.refl f)).trans ((Homotopic.refl d.invFun).comp h)
  let k := e.trans d.symm
  exact ⟨⟨f,k.invFun,((Homotopic.refl k.invFun).comp ha).trans k.left_inv,
    (ha.comp (Homotopic.refl k.invFun)).trans k.right_inv⟩,rfl⟩

/-- Compare on the zero fiber by retaining full particles. At fixed y the moving
labels are determined by the base codes, hence form a finite set. A second based
pinch kills their endpoint labels simultaneously. On the old full particles both
pinches induce maps homotopic to the identity. This avoids choosing an ordering
or paths varying continuously with the base configuration. -/
lemma fiber_compare (hr : 1 ≤ r) {p : C(L.Total (pole r),B)} {b : B}
    (A : Model L r p b) (e : ∀ y, StrictFiber p y ≃ₕ StrictFiber p b)
    (he : ∀ y x, particles L r (e y x).val = tops x.val)
    (M : Motion r) (g : C(B,B)) (hc : ∀ x, p (M.run 1 x) = g (p x))
    (y : B) :
    ∃ a : StrictFiber p y ≃ₕ StrictFiber p (g y),
      ∀ x, (a x).val = M.run 1 x.val := by
  let f : C(StrictFiber p y,StrictFiber p (g y)) :=
    ⟨fun x => ⟨M.run 1 x.val,(hc _).trans (congrArg g x.property)⟩,
      ((M.cont L).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  suffices h : ((e (g y)).toFun.comp f).Homotopic (e y).toFun by
    obtain ⟨a,ha⟩ := compare _ _ _ h
    exact ⟨a,fun x => congrArg (fun m : C(_,StrictFiber p (g y)) => (m x).val) ha⟩
  let o : StrictFiber p b := ⟨L.pack _ (L.nil _),(A.zero_iff _).mpr
    (eq_empty_of_forall_notMem fun x hx =>
      (show x ∈ (∅ : Set _) from L.graph_nil (pole r) ▸
        (show x ∈ L.graph _ (L.nil (pole r)) from hx.1)).elim)⟩
  let a := (e y).invFun o
  have fin : (moving a.val).Finite := by
    obtain ⟨u,hu⟩ := (L.pack_quot _).surjective a.val
    rw [← hu]
    exact (finite_range u.2.val).subset fun _ h => h.1.2
  obtain ⟨P,hP⟩ := pinch_exists hr _ (fin.image fun u => M.f 1 u.2.1)
  let K := (cone P).zero A 1
  let G := (e (g y)).toFun.comp f
  let H := (M.zero A 1).comp (e y).toFun
  have eq : K.comp G = K.comp H := by
    ext x : 1
    apply Subtype.ext
    apply particles_inj
    change particles L r ((cone P).run 1 (e (g y) (f x)).val) =
      particles L r ((cone P).run 1 (M.run 1 (e y x).val))
    rw [Motion.graph_run,Motion.graph_run,he,Motion.graph_run,he]
    change {u | live _ u ∧ u ∈ _ '' tops (M.run 1 x.val)} = _
    unfold tops
    rw [Motion.graph_run]
    ext u
    constructor
    · rintro ⟨h,v,⟨⟨hv,w,hw,rfl⟩,ht⟩,rfl⟩
      refine ⟨h,_,⟨hv,w,⟨hw,?_⟩,rfl⟩,rfl⟩
      by_contra hn
      have hm : A.code w ∈ A.code '' moving a.val := by
        rw [← A.project,a.property,← x.property,A.project]
        exact ⟨w,⟨hw,hn⟩,rfl⟩
      obtain ⟨v,hv',ev⟩ := hm
      have ee := congrArg Prod.snd (A.unique v w
        ⟨particles_live hv'.1,hv'.2⟩ ⟨particles_live hw,hn⟩ ev)
      change v.2 = w.2 at ee
      exact h.1 (P.kill _ (hP ⟨v,hv',congrArg (fun z => M.f 1 z.1) ee⟩))
    · rintro ⟨h,v,⟨hv,w,⟨hw,ht⟩,rfl⟩,rfl⟩
      exact ⟨h,_,⟨⟨hv,w,hw,rfl⟩,(congrArg _ ht).trans (M.top 1)⟩,rfl⟩
  have hK := (cone P).zero_hom A
  have hG : G.Homotopic (K.comp H) := eq ▸ (hK.comp (Homotopic.refl G))
  exact (hG.trans (hK.symm.comp (Homotopic.refl H))).trans
    ((M.zero_hom A).symm.comp (Homotopic.refl (e y).toFun))

def rFiber (p : C(E,B)) (s : Set B) (y : s) :
    StrictFiber (restrictProjection p s) y ≃ₜ StrictFiber p y.val where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val,show p x.val ∈ s by rw [x.property]; exact y.property⟩,
    Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Restrict the two ambient homotopies to the open neighborhood and the old stage. -/
lemma build (p : C(E,B)) (F : ℕ → Set B) (monoF : Monotone F)
    (T : I → E → E) (G : I → B → B)
    (ct : Continuous fun z : I × E => T z.1 z.2)
    (cg : Continuous fun z : I × B => G z.1 z.2)
    (st : ∀ x, T 0 x = x) (sg : ∀ x, G 0 x = x)
    (cov : ∀ t x, p (T t x) = G t (p x))
    (fib : ∀ y, ∃ a : StrictFiber p y ≃ₕ StrictFiber p (G 1 y), ∀ x, (a x).val = T 1 x.val)
    (stages : ∀ n t, MapsTo (G t) (F n) (F n))
    (U : ℕ → Set B) (op : ∀ n, IsOpen (U n)) (inc : ∀ n, F n ⊆ U n)
    (stable : ∀ n t, MapsTo (G t) (U n) (U n))
    (last : ∀ n, MapsTo (G 1) (U n) (F n)) : CollarSpec.steps p F := by
  intro n
  let W : Set (F (n+1)) := Subtype.val ⁻¹' U n
  refine ⟨W,(op n).preimage continuous_subtype_val,eq_univ_iff_forall.mpr (fun z => ?_),?_⟩
  · by_cases h : z.val ∈ F n
    · exact Or.inl (inc n h)
    exact Or.inr h
  let q := restrictProjection p (F (n+1))
  let D' := q ⁻¹' W
  let i : C(F n,W) := ⟨fun x => ⟨⟨x.val,monoF (Nat.le_succ n) x.property⟩,inc n x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let j : C(p ⁻¹' F n,D') := ⟨fun x => ⟨⟨x.val,monoF (Nat.le_succ n) x.property⟩,inc n x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let g : C(W,F n) := ⟨fun x => ⟨G 1 x.val.val,last n x.property⟩,
    (cg.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩
  have ht (t : I) (x : E) : p (T t x) ∈ F n ↔ G t (p x) ∈ F n := by rw [cov]
  let f : C(D',p ⁻¹' F n) := ⟨fun x => ⟨T 1 x.val.val,(ht _ _).mpr (last n x.property)⟩,
    (ct.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩
  have cover : ∀ x, restrictProjection p (F n) (f x) = g (restrictProjection q W x) :=
    fun x => Subtype.ext (cov _ _)
  refine ⟨⟨⟨f,j,?_,?_⟩,⟨g,i,?_,?_⟩,cover,?_⟩⟩
  · apply Homotopic.symm
    exact ⟨{ toFun := fun z => ⟨⟨T z.1 z.2.val.val,show p _ ∈ F (n+1) by
                rw [cov]; exact stages _ _ z.2.val.property⟩,show p _ ∈ U n by
                rw [cov]; exact stable _ _ z.2.property⟩
             continuous_toFun := ((ct.comp (continuous_fst.prodMk (continuous_subtype_val.comp
               (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _
             map_zero_left := fun x => Subtype.ext (Subtype.ext (st _))
             map_one_left := fun _ => rfl }⟩
  · apply Homotopic.symm
    exact ⟨{ toFun := fun z => ⟨T z.1 z.2.val,(ht _ _).mpr (stages _ _ z.2.property)⟩
             continuous_toFun := (ct.comp (continuous_fst.prodMk
               (continuous_subtype_val.comp continuous_snd))).subtype_mk _
             map_zero_left := fun x => Subtype.ext (st _)
             map_one_left := fun _ => rfl }⟩
  · apply Homotopic.symm
    exact ⟨{ toFun := fun z => ⟨⟨G z.1 z.2.val.val,stages _ _ z.2.val.property⟩,stable _ _ z.2.property⟩
             continuous_toFun := ((cg.comp (continuous_fst.prodMk (continuous_subtype_val.comp
               (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _
             map_zero_left := fun x => Subtype.ext (Subtype.ext (sg _))
             map_one_left := fun _ => rfl }⟩
  · apply Homotopic.symm
    exact ⟨{ toFun := fun z => ⟨G z.1 z.2.val,stages _ _ z.2.property⟩
             continuous_toFun := (cg.comp (continuous_fst.prodMk
               (continuous_subtype_val.comp continuous_snd))).subtype_mk _
             map_zero_left := fun x => Subtype.ext (sg _)
             map_one_left := fun _ => rfl }⟩
  · intro y
    obtain ⟨a,ha⟩ := fib y.val.val
    let e := (((rFiber q W y).toHomotopyEquiv.trans
      (rFiber p _ y.val).toHomotopyEquiv).trans a).trans (rFiber p _ (g y)).symm.toHomotopyEquiv
    have eq : fiberAction f g cover y = e.toFun :=
      ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (ha ⟨x.val.val.val,
        congrArg (fun z : W => z.val.val) x.property⟩).symm)
    change IsWeakEquivalence (fiberAction f g cover y)
    rw [eq]
    exact homotopyEquivalence_isWeakEquivalence e

lemma rq (r : ℕ) : IsQuotientMap (raiseLabel r) := by
  apply (raise_cont r).isClosedMap.isQuotientMap (raise_cont r)
  intro y
  by_cases h : y = pole (r+1)
  · subst y
    exact ⟨(pole r,0),by by_contra k; exact ((raised _).mp k).1 rfl⟩
  exact ⟨_,unraise_eq (⟨y,h⟩ : ({pole (r+1)}ᶜ : Set (Sph (r+1))))⟩

variable (P : Pinch r)
open Classical in
def proj (t : I) (y : Sph (r+1)) :=
  if h : y = pole (r+1) then pole (r+1) else
    let u := unraise r ⟨y,h⟩
    raiseLabel r (P.f t u.1,stretch t u.2)

lemma proj_pole (t : I) : proj P t (pole (r+1)) = pole (r+1) := by simp [proj]

lemma proj_eq (t : I) (x : Sph r × I) :
    proj P t (raiseLabel r x) = raiseLabel r (P.f t x.1,stretch t x.2) := by
  by_cases h : raiseLabel r x = pole (r+1)
  · rw [h,proj_pole]
    symm
    by_contra hn
    obtain ⟨a,b,c⟩ := (raised _).mp hn
    exact (raised x).mpr ⟨fun e => a ((congrArg _ e).trans (P.fixed t)),
      fun e => b ((congrArg (stretch t) e).trans ((cone P).bot t)),
      fun e => c ((congrArg (stretch t) e).trans ((cone P).top t))⟩ h
  · have e : unraise r ⟨raiseLabel r x,h⟩ = x :=
      raise_inj ((raiseHomeo r).symm ⟨_,h⟩).property ((raised _).mp h) (unraise_eq _)
    simp [proj,h,e]

lemma proj_cont : Continuous fun z : I × Sph (r+1) => proj P z.1 z.2 := by
  apply (rq r).continuous_lift_prod_right
  simp only [proj_eq]
  exact (raise_cont r).comp ((P.cont.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    ((cone P).ch.comp (continuous_fst.prodMk continuous_snd.snd)))

lemma proj_start (y : Sph (r+1)) : proj P 0 y = y := by
  obtain ⟨x,rfl⟩ := (rq r).surjective y
  rw [proj_eq,P.start,show stretch 0 x.2 = x.2 from (cone P).sh _]

/-- A particle near either endpoint or the pole disappears from the base at time one. -/
def near := {x : Sph r × I | x.1 ∈ P.U ∨ x.2.val < 1/3 ∨ 2/3 < x.2.val}
def safe := (raiseLabel r '' (near P)ᶜ)ᶜ

lemma safe_open : IsOpen (safe P) := by
  have ho : IsOpen (near P) := (P.opened.preimage continuous_fst).union
    ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)))
  exact ((raise_cont r).isClosedMap _ ho.isClosed_compl).isOpen_compl

lemma outside {x : Sph r × I} (h : x ∉ near P) : raiseLabel r x ≠ pole (r+1) :=
  (raised x).mpr ⟨fun e => h (.inl (e.symm ▸ P.mem)),
    fun e => h (.inr (.inl (by rw [e]; norm_num))),
    fun e => h (.inr (.inr (by rw [e]; norm_num)))⟩

lemma safe_pole : pole (r+1) ∈ safe P := by
  rintro ⟨x,hx,e⟩
  exact outside P hx e

lemma safe_iff (x : Sph r × I) : raiseLabel r x ∈ safe P ↔ x ∈ near P := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h ⟨x,hn,rfl⟩
  · rintro h ⟨y,hy,e⟩
    have a := outside P hy
    have b : raiseLabel r x ≠ pole (r+1) := fun k => a (e.trans k)
    exact hy ((raise_inj ((raised _).mp a) ((raised _).mp b) e).symm ▸ h)

lemma safe_stable (t : I) : MapsTo (proj P t) (safe P) (safe P) := by
  intro y
  obtain ⟨x,rfl⟩ := (rq r).surjective y
  rw [safe_iff,proj_eq,safe_iff]
  rintro (h|h|h)
  · exact Or.inl (P.stable t _ h)
  · right; left
    change max 0 (min 1 (x.2.val + t.val * (2*x.2.val-1))) < 1/3
    exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _)
      (by linarith [mul_nonpos_of_nonneg_of_nonpos t.property.1 (show 2*x.2.val-1 ≤ 0 by linarith)]))
  · right; right
    change 2/3 < max 0 (min 1 (x.2.val + t.val * (2*x.2.val-1)))
    exact lt_of_lt_of_le (lt_min (by norm_num)
      (by linarith [mul_nonneg t.property.1 (show 0 ≤ 2*x.2.val-1 by linarith)])) (le_max_right _ _)

lemma safe_last (y : Sph (r+1)) (hy : y ∈ safe P) : proj P 1 y = pole (r+1) := by
  obtain ⟨x,rfl⟩ := (rq r).surjective y
  rw [proj_eq]
  by_contra h
  obtain ⟨a,b,c⟩ := (raised _).mp h
  rcases (safe_iff P x).mp hy with k|k|k
  · exact a (P.kill _ k)
  · apply b
    apply Subtype.ext
    change max 0 (min 1 (x.2.val + (1:I).val * (2*x.2.val-1))) = 0
    exact max_eq_left ((min_le_right _ _).trans (by simp; linarith))
  · apply c
    apply Subtype.ext
    change max 0 (min 1 (x.2.val + (1:I).val * (2*x.2.val-1))) = 1
    rw [min_eq_left (by simp; linarith),max_eq_right zero_le_one]

omit [TopologicalSpace Z] in
lemma point_eq (t : I) (x : Particle Z (Sph r)) :
    raiseLabel r ((cone P).point t x).2 = proj P t (raiseLabel r x.2) :=
  (proj_eq P t x.2).symm

omit [TopologicalSpace Z] in
lemma fly_iff (x : Particle Z (Sph r)) : flying x ↔ raiseLabel r x.2 ≠ pole (r+1) := by
  rw [raised]
  exact and_assoc

lemma first_cov (t : I) (x : TotalOne r) :
    first r ((cone P).run t x) = proj P t (first r x) := by
  apply (oneModel r).injective
  change singletonCode r _ = singletonCode r _
  rw [first_project,Motion.moving_run]
  ext y
  constructor
  · rintro ⟨u,⟨h,v,hv,rfl⟩,rfl⟩
    have a : raiseLabel r v.2 ∈ singletonCode r (first r x) := by
      rw [first_project]; exact ⟨v,hv,rfl⟩
    exact ⟨(congrArg _ a.1).trans (point_eq P t v).symm,(fly_iff _).mp h⟩
  · rintro ⟨e,h⟩
    have k : first r x ≠ pole (r+1) := fun a => h (e.symm.trans
      ((congrArg _ a).trans (proj_pole P t)))
    have m : first r x ∈ singletonCode r (first r x) := ⟨rfl,k⟩
    rw [first_project] at m
    obtain ⟨v,hv,w⟩ := m
    have b := (point_eq P t v).trans ((congrArg _ w).trans e)
    exact ⟨_,⟨(fly_iff _).mpr (fun a => h (b.symm.trans a)),v,hv,rfl⟩,b⟩

lemma first_steps (hr : 1 ≤ r) : CollarSpec.steps (first r) (firstStage r) := by
  obtain ⟨P,_⟩ := pinch_exists hr _ finite_empty
  let g : C(Sph (r+1),Sph (r+1)) := ⟨proj P 1,
    (proj_cont P).comp (continuous_const.prodMk continuous_id)⟩
  apply build _ _ (stages r).1.1 (cone P).run (proj P) ((cone P).cont horizontal)
    (proj_cont P) (cone P).start (proj_start P) (first_cov P)
    (fiber_compare hr (oneModel r) (firstFiberEquiv r) (fun _ => firstFiberEquiv_graph)
      (cone P) g (first_cov P 1)) _ (fun n => if n = 0 then safe P else univ)
  · intro n
    split
    · exact safe_open P
    · exact isOpen_univ
  · intro n
    unfold firstStage
    split
    · exact singleton_subset_iff.mpr (safe_pole P)
    · exact Subset.rfl
  · intro n t
    split
    · exact safe_stable P t
    · exact mapsTo_univ _ _
  · intro n
    unfold firstStage
    split
    · exact fun y h => safe_last P y h
    · exact mapsTo_univ _ _
  · intro n t
    unfold firstStage
    split
    · rintro _ rfl; exact proj_pole P t
    · exact mapsTo_univ _ _

def baseMotion : Motion (r+1) where
  f := proj P
  h _ x := x
  cf := proj_cont P
  ch := continuous_snd
  sf := proj_start P
  sh _ := rfl
  pole_eq := proj_pole P
  bot _ := rfl
  top _ := rfl

def baseRun (t : I) (y : Intervals (r+1)) : Intervals (r+1) :=
  (baseMotion P).zero (oneModel _) t y

lemma base_cont : Continuous fun z : I × Intervals (r+1) => baseRun P z.1 z.2 :=
  (((baseMotion P).cont horizontal).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

lemma second_cov (t : I) (x : TotalTwo r) :
    second r ((cone P).run t x) = baseRun P t (second r x) := by
  apply (twoModel r).injective
  have h (x : TotalTwo r) : particles horizontal (r+1) (second r x).val = drop '' moving x :=
    (twoModel r).project x
  change particles horizontal (r+1) (second r _).val =
    particles horizontal (r+1) ((baseMotion P).run t (second r x).val)
  have eq (v : Particle (Span × Span) (Sph r)) :
      drop ((cone P).point t v) = (baseMotion P).point t (drop v) :=
    Prod.ext rfl (Prod.ext (point_eq P t v) rfl)
  rw [h,Motion.moving_run,Motion.graph_run,h,image_image]
  ext u
  constructor
  · rintro ⟨_,⟨k,v,hv,rfl⟩,rfl⟩
    exact ⟨(drop_live _).mpr k,v,hv,(eq v).symm⟩
  · rintro ⟨k,v,hv,rfl⟩
    change live _ ((baseMotion P).point t (drop v)) at k
    rw [← eq] at k
    exact ⟨_,⟨(drop_live _).mp k,v,hv,rfl⟩,eq v⟩

/-- Count full base particles outside the open collar of the suspended pole.
Testing height one makes this count usable on the entire ambient quotient. -/
def bad (x : TotalOne (r+1)) :=
  {v ∈ particles horizontal (r+1) x | v.2.2 = 1 ∧ v.2.1 ∉ safe P}

lemma fin_part (x : TotalOne r) : (particles horizontal r x).Finite := by
  obtain ⟨u,rfl⟩ := (horizontal.pack_quot _).surjective x
  exact Filtration.finite_graph u

def idx (u : One (r+1) n) := {i | (u.val i).2.2 = 1 ∧ (u.val i).2.1 ∉ safe P}

lemma idx_live (u : One (r+1) n) (i : Fin n) (h : i ∈ idx P u) :
    live (pole (r+1)) (u.val i) :=
  ⟨fun e => h.2 (e.symm ▸ safe_pole P),fun e => one_ne_zero (h.1.symm.trans e)⟩

lemma bad_count (u : One (r+1) n) :
    (bad P (horizontal.pack _ ⟨n,u⟩)).ncard = (idx P u).ncard := by
  have eq : bad P (horizontal.pack _ ⟨n,u⟩) = u.val '' idx P u := by
    ext x
    constructor
    · rintro ⟨⟨_,i,rfl⟩,h⟩
      exact ⟨i,h,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨idx_live P u i h,i,rfl⟩,h⟩
  rw [eq]
  apply InjOn.ncard_image
  intro i hi j hj e
  by_contra hn
  have a := u.property i j hn (idx_live P u i hi) (idx_live P u j hj)
  rw [e] at a
  have k := (horizontal.width (u.val j).1).not_ge
  exact a.elim id (fun b => b.elim (fun h => k h.1) (fun h => k h.1))

/-- On each ordered chart the exceptional indices must be contained in some
set of size at most n. For each choice this is a finite intersection of open conditions. -/
lemma bad_open (n : ℕ) : IsOpen {x | (bad P x).ncard ≤ n} := by
  rw [← (horizontal.pack_quot (pole (r+1))).isCoinducing.isOpen_preimage,isOpen_sigma_iff]
  intro m
  let J := {s : Set (Fin m) // s.ncard ≤ n}
  have eq : Sigma.mk m ⁻¹' (horizontal.pack (pole (r+1)) ⁻¹' {x | (bad P x).ncard ≤ n}) =
      ⋃ s : J, ⋂ i : (s.valᶜ : Set (Fin m)), {u : One (r+1) m |
        (u.val i.val).2.2 ≠ 1 ∨ (u.val i.val).2.1 ∈ safe P} := by
    ext u
    change (bad P (horizontal.pack _ ⟨m,u⟩)).ncard ≤ n ↔ _
    rw [bad_count,mem_iUnion]
    constructor
    · intro h
      refine ⟨⟨idx P u,h⟩,mem_iInter.mpr fun i => ?_⟩
      by_cases e : (u.val i.val).2.2 = 1
      · exact Or.inr (Classical.byContradiction fun k => i.property ⟨e,k⟩)
      exact Or.inl e
    · rintro ⟨s,hs⟩
      have sub : idx P u ⊆ s.val := by
        intro i hi
        by_contra hn
        exact (mem_iInter.mp hs ⟨i,hn⟩).elim (fun k => k hi.1) hi.2
      exact (ncard_le_ncard sub).trans s.property
  rw [eq]
  apply isOpen_iUnion
  intro s
  apply isOpen_iInter_of_finite
  intro i
  have a : Continuous fun u : One (r+1) m => u.val i.val :=
    (continuous_apply _).comp continuous_subtype_val
  exact (isClosed_eq a.snd.snd continuous_const).isOpen_compl.union
    ((safe_open P).preimage a.snd.fst)

lemma bounded_image {X Y : Type} {s : Set X} {t : Set Y} (f : X → Y)
    (h : t ⊆ f '' s) (hs : s.Finite) : t.ncard ≤ s.ncard :=
  (ncard_le_ncard h (hs.image _)).trans (ncard_image_le hs)

lemma fin_bad (x : TotalOne (r+1)) : (bad P x).Finite :=
  (fin_part x).subset fun _ h => h.1

lemma base_graph (t : I) (y : Intervals (r+1)) :
    particles horizontal (r+1) (baseRun P t y).val =
      {v | live (pole (r+1)) v ∧ v ∈ (baseMotion P).point t '' particles horizontal (r+1) y.val} :=
  (baseMotion P).graph_run t y.val

lemma base_stages (n : ℕ) (t : I) :
    MapsTo (baseRun P t) (secondStage r n) (secondStage r n) := by
  intro y hy
  change (particles horizontal _ (baseRun P t y).val).ncard ≤ n
  rw [base_graph]
  exact (bounded_image ((baseMotion P).point t) (fun _ h => h.2) (fin_part y.val)).trans hy

def hood (n : ℕ) := {y : Intervals (r+1) | (bad P y.val).ncard ≤ n}

lemma hood_stable (n : ℕ) (t : I) : MapsTo (baseRun P t) (hood P n) (hood P n) := by
  intro y hy
  apply le_trans _ (show (bad P y.val).ncard ≤ n from hy)
  apply bounded_image ((baseMotion P).point t) _ (fin_bad P _)
  unfold bad
  rw [base_graph]
  rintro _ ⟨⟨_,v,hv,rfl⟩,a,b⟩
  exact ⟨v,⟨hv,a,fun h => b (safe_stable P t h)⟩,rfl⟩

lemma hood_last (n : ℕ) : MapsTo (baseRun P 1) (hood P n) (secondStage r n) := by
  intro y hy
  change (particles horizontal _ (baseRun P 1 y).val).ncard ≤ n
  rw [base_graph]
  apply le_trans _ (show (bad P y.val).ncard ≤ n from hy)
  apply bounded_image ((baseMotion P).point 1) _ (fin_bad P _)
  rintro _ ⟨h,v,hv,rfl⟩
  have ht : v ∈ tops y.val := by rw [(oneModel _).zero_full y]; exact hv
  exact ⟨v,⟨hv,ht.2,fun a => h.1 (safe_last P _ a)⟩,rfl⟩

lemma second_steps (hr : 1 ≤ r) : CollarSpec.steps (second r) (secondStage r) := by
  obtain ⟨P,_⟩ := pinch_exists hr _ finite_empty
  let g : C(Intervals (r+1),Intervals (r+1)) := ⟨baseRun P 1,
    (base_cont P).comp (continuous_const.prodMk continuous_id)⟩
  refine build _ _ (stages r).2.1 (cone P).run (baseRun P) ((cone P).cont plane)
    (base_cont P) (cone P).start (fun y => Subtype.ext ((baseMotion P).start y.val))
    (second_cov P)
    (fiber_compare hr (twoModel r) (secondFiberEquiv r) (fun _ => secondFiberEquiv_graph)
      (cone P) g (second_cov P 1)) (base_stages P) (hood P)
    (fun n => (bad_open P n).preimage continuous_subtype_val) ?_ (hood_stable P) (hood_last P)
  intro n y hy
  exact (ncard_le_ncard (show bad P y.val ⊆ particles horizontal _ y.val from
    fun _ h => h.1) (fin_part _)).trans hy

end Shrink

theorem firstCollar : CollarSpec.firstCollar := fun _ _ => Shrink.first_steps (Nat.succ_pos _)
theorem secondCollar : CollarSpec.secondCollar := fun _ hr => Shrink.second_steps hr

end IndexGeometry.TOP05.JamesApproximation.May
