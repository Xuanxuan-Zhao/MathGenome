import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_6
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.RealProjectiveHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenFrame
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.EvenNormalTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.EvenIsolatedKink
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.EvenKinkDegree

noncomputable section
open scoped unitInterval Topology
open Set Filter JointTopology.Kink
namespace IndexGeometry.TOP08.EvenFrame
set_option maxHeartbeats 1200000

theorem kink : EvenFrameSpec.kink := by
  intro k _ hk _ P M _ _ _ A B f hf e he c hc V hv hz hsub hu hsheet s hs
  obtain ⟨b,hb,pos,neg⟩ := smoothKink (by omega : 2 ≤ k) A B f hf e he c hc V hv hz hsub hu hsheet
  rcases hs with h | h
  · change s = -1 at h
    subst s
    refine ⟨-b,?_,neg⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hb ⊢
    rcases hb with rfl|rfl <;> simp
  · change s = 1 at h
    subst s
    exact ⟨b,hb,pos⟩

variable {k : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]

theorem continuous_of_immerses {A : SmoothAtlas (X k) P} {B : SmoothAtlas (Y k) M}
    {g : P → M} (hg : immerses A B g) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨e,_,c,_,d,x,hd,hx,rfl,hnear,hsm,_⟩ := hg p
  rw [e.continuousAt_iff_continuousAt_comp_right (e.map_source hx), e.left_inv hx]
  have h₁ : ContinuousAt (fun y => g (e (d • y))) x := by
    apply (c.symm.continuousAt_iff_continuousAt_comp_left hnear).mpr
    have h := (continuousAt_const (y := d)).smul hsm.continuousAt
    change ContinuousAt (fun y => d • written e c d g y) x at h
    simpa only [written,smul_inv_smul₀ hd.ne',Function.comp_def] using h
  have h₂ := h₁.comp_of_eq
    (show ContinuousAt (fun y : X k => d⁻¹ • y) (d • x) by fun_prop)
    (inv_smul_smul₀ hd.ne' x)
  simpa only [Function.comp_def,smul_inv_smul₀ hd.ne'] using h₂

open MiddleSpec

theorem update_of_collar (extension : MiddleSpec.collar) : EvenFrameSpec.update := by
  classical
  intro k P M Z _ _ _ f a g A B hg c V vo cv vs patch
  have cg := continuous_of_immerses hg
  let W := c '' V
  have wo : IsOpen W := c.isOpen_image_of_subset_source vo vs
  have coord {y} (hy : y ∈ W) : y ∈ c.target ∧ c.symm y ∈ V := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨c.map_source (vs hz),by rwa [c.left_inv (vs hz)]⟩
  have both {x} (hx : a.u x ∈ W) : g x ∈ W := by
    rcases patch x with h|h
    · rwa [h.eq_of_nhds]
    exact h.2
  let line (p : I × P) : Y k :=
    (1-p.1.val) • c.symm (a.u p.2) + p.1.val • c.symm (g p.2)
  have inside (p : I × P) (h : a.u p.2 ∈ W) : line p ∈ V :=
    cv (coord h).2 (coord (both h)).2 (sub_nonneg.mpr p.1.property.2)
      p.1.property.1 (sub_add_cancel _ _)
  let H (p : I × P) := if a.u p.2 ∈ W then c (line p) else a.u p.2
  have same (p : I × P) (h : g p.2 = a.u p.2) : H p = a.u p.2 := by
    unfold H
    split
    · next hx =>
      unfold line
      rw [h,← add_smul,sub_add_cancel,one_smul,c.right_inv (coord hx).1]
    · rfl
  have cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro p
    have cu : ContinuousAt (fun q : I × P => a.u q.2) p :=
      (a.u.continuous.comp continuous_snd).continuousAt
    by_cases h : a.u p.2 ∈ W
    · have t : ContinuousAt (fun q : I × P => q.1.val) p := by fun_prop
      have cl : ContinuousAt line p :=
        (continuousAt_const.sub t).smul ((c.continuousAt_symm (coord h).1).comp (f := fun q : I × P => a.u q.2) cu) |>.add
          (t.smul ((c.continuousAt_symm (coord (both h)).1).comp (f := fun q : I × P => g q.2)
            (cg.comp continuous_snd).continuousAt))
      apply ((c.continuousAt (vs (inside p h))).comp cl).congr
      filter_upwards [cu (wo.mem_nhds h)] with q hq
      exact (ite_eq_left hq : H q = _).symm
    · have eq := (patch p.2).resolve_right fun e => h e.1
      apply cu.congr
      filter_upwards [continuousAt_snd.eventually eq] with q hq
      exact (same q hq).symm
  let v : C(P,M) := ⟨g,cg⟩
  let hom : a.u.Homotopy v :=
    { toFun := H
      continuous_toFun := cont
      map_zero_left := by
        intro x
        by_cases h : a.u x ∈ W
        · simp [H,line,h,c.right_inv (coord h).1]
        · exact ite_eq_right h
      map_one_left := by
        intro x
        change H (1,x) = g x
        by_cases h : a.u x ∈ W
        · simp [H,line,h,c.right_inv (coord (both h)).1]
        · exact (ite_eq_right h : H (1,x) = _).trans
            ((patch x).resolve_right fun e => h e.1).eq_of_nhds.symm }
  obtain ⟨D,start,centre,rim⟩ := extension a v hom
  let b : Core P M Z f :=
    { u := v
      disk := ⟨fun q => D (1,q), D.continuous.comp (continuous_const.prodMk continuous_id)⟩
      centre := fun x y => (centre 1 x).trans ((a.centre x y).trans (centre 1 y).symm)
      rim := fun x => (rim 1 x).trans (congrArg f (hom.apply_one x)) }
  refine ⟨b,hom,D,fun _ => rfl,fun t x h => ite_eq_right h,?_,start,fun _ _ => rfl,centre,rim⟩
  intro t x h
  exact ⟨line (t,x),inside _ h,(ite_eq_left h : H (t,x) = _).symm⟩


open P202Specs.Topology P202Specs.SpheresDisks JointTopology.Homotopy
open P202.Homology.CellularDegrees.CoefficientAction
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

theorem null_of_degree_zero {n : ℕ} {p v : sphere (n+2)}
    (a : PointedMap _ _ p v) (ha : P202Specs.Degree.degree (n+2) (TopCat.ofHom a.map) = 0)
    (q : CubeMap (n+2) p) :
    cubeClass (cubeMap a q) = cubeClass (GenLoop.const : CubeMap (n+2) v) := by
  obtain ⟨_,_,f,_,_,_,_,_,_,_,_,abs,nat⟩ := C2_8.hurewicz.{0}
  obtain ⟨_,_,conn⟩ := HSphereConn.sphere (n+2) (by omega)
  let : PathConnectedSpace (sphere (n+2)) := conn.2.1 (by omega)
  have inj := (abs n (sphere (n+2)) v (fun x => PathConnectedSpace.joined x v)
    (fun r h => conn.2.2 r (by omega))).1.1
  let b : PointedMap _ _ p v := ⟨ContinuousMap.const _ v,rfl⟩
  have action (u : PointedMap _ _ p v) (h : P202Specs.Degree.degree (n+2)
      (TopCat.ofHom u.map) = 0) : f n _ v (cubeClass (cubeMap u q)) = 0 := by
    change f n _ v (higherInduced (n+1) u (cubeClass q)) = 0
    rw [nat]
    exact (ordinary_sphere_action ℤ ℤ (n+2) (by omega) (TopCat.ofHom u.map)
      (f n _ p (cubeClass q))).trans (by rw [h,zero_smul])
  exact inj ((action a ha).trans (action b (P202.Degree.constant _ v)).symm)

open Columns JointTopology.Bundles.Stages
open P202Specs.RealProjectiveHomology

private def act {n : ℕ} (g : GroupSpace (n+1) true) (v : sphere n) : sphere n :=
  ⟨iso g.val v.val, by simpa only [Metric.mem_sphere,dist_zero_right,
    LinearIsometryEquiv.norm_map] using v.property⟩

private theorem continuous_act {n : ℕ} {B : Type} [TopologicalSpace B]
    {g : B → GroupSpace (n+1) true} {v : B → sphere n}
    (hg : Continuous g) (hv : Continuous v) : Continuous fun x => act (g x) (v x) := by
  have h : Continuous (fun x => op (g x).val) :=
    (continuous_induced_rng (f := op) (g := fun x => (g x).val)).mp (continuous_subtype_val.comp hg)
  exact (h.clm_apply (continuous_subtype_val.comp hv)).subtype_mk _

theorem column_degree_zero {n : ℕ} (hn : 0 < n) (he : Even n)
    (g : C(sphere n, GroupSpace (n+1) true)) (v : sphere n) :
    P202Specs.Degree.degree n (TopCat.ofHom
      (⟨fun x => act (g x) v, continuous_act g.continuous continuous_const⟩ :
        C(sphere n,sphere n))) = 0 := by
  obtain ⟨_,_,conn⟩ := HSphereConn.sphere n hn
  let : PathConnectedSpace (sphere n) := conn.2.1 hn
  obtain ⟨p⟩ := PathConnectedSpace.joined v (antipodal n v)
  let a : sphere n ⟶ sphere n := TopCat.ofHom
    ⟨fun x => act (g x) v, continuous_act g.continuous continuous_const⟩
  let H : TopCat.Homotopy a (a ≫ antipodal n) :=
    { toFun := fun z => act (g z.2) (p z.1)
      continuous_toFun := continuous_act (g.continuous.comp continuous_snd)
        (p.continuous.comp continuous_fst)
      map_zero_left := fun x => congrArg (act (g x)) p.source
      map_one_left := fun x => by
        rw [p.target]
        exact Subtype.ext (map_neg (iso (g x).val) v.val) }
  have e := P202.Degree.homotopyInvariant n a _ H
  rw [P202.Degree.composition, P202.Homology.RealProjectiveHomology.antipodalDegree,
    pow_succ,he.neg_one_pow] at e
  change P202Specs.Degree.degree n a = 0
  omega

private def unitAxis {n : ℕ} (v : V ℝ (n+1) 1) : sphere n :=
  ⟨v.val 0, by rw [Metric.mem_sphere,dist_zero_right]; exact v.property.1 0⟩

private def asFrame (n : ℕ) : C(sphere n,V ℝ (n+1) 1) :=
  ⟨fun y => ⟨fun _ => y.val, by
      exact ⟨fun _ => by simpa only [Metric.mem_sphere, dist_zero_right] using y.property,
        fun i j h => (h (Subsingleton.elim i j)).elim⟩⟩,
    (continuous_pi fun _ => continuous_subtype_val).subtype_mk _⟩

theorem column_null {n : ℕ} (he : Even (n+2)) (v : V ℝ (n+2+1) 1)
    (x : Fix true v) (g : CubeMap (n+2) x.val) :
    let a : C(UnitCube (n+2),V ℝ (n+2+1) 1) :=
      (asFrame _).comp ⟨fun z => act (g.val z) (unitAxis v),
        continuous_act g.val.continuous continuous_const⟩
    a.HomotopicRel (ContinuousMap.const _ v) (CubeBoundary (n+2)) := by
  obtain ⟨p,q,hq,hp,hfib,_⟩ := C1_1.spheres.{0} (n+1)
  obtain ⟨F,hF,sur,_⟩ := HCubeSphere.descent.{0} (n+1) p q hq hp hfib _ x.val
  obtain ⟨G,rfl⟩ := sur g
  let Q : CubeMap (n+2) p := ⟨q,fun t ht => (hp t).mpr ht⟩
  let a : PointedMap _ _ p (unitAxis v) :=
    ⟨⟨fun z => act (G.map z) (unitAxis v),continuous_act G.map.continuous continuous_const⟩,
      by change act (G.map p) _ = _; rw [G.point]; exact Subtype.ext x.property⟩
  have e := null_of_degree_zero a (column_degree_zero (by omega) he G.map (unitAxis v)) Q
  obtain ⟨H⟩ := (P202.Topology.higherClassEquality _ _ _ _ _).mp e
  have h := H.compContinuousMap (asFrame (n+2))
  have hv : (asFrame (n+2)) (unitAxis v) = v :=
    Subtype.ext (funext fun i => congrArg v.val (Subsingleton.elim 0 i))
  dsimp only
  rw [hF]
  have h' : (asFrame (n+2)).comp (GenLoop.const (N := Fin (n+2))
      (x := unitAxis v)).val = ContinuousMap.const _ v := ContinuousMap.ext fun _ => hv
  rw [h'] at h
  exact ⟨h⟩

open private move positive from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange

/-- Lift the nullhomotopy of the last column relative to the boundary.
The ambient correction starts at the identity and preserves orientation. -/
theorem critical {n : ℕ} (he : Even (n+2)) (v : V ℝ (n+2+1) 1)
    (x : Fix true v) : Function.Surjective (induced x (n+2)) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ g =>
    obtain ⟨T,h0,hbd,h1⟩ := move (column_null he v x g)
    let U := UnitCube (n+2)
    let L (q : I × U) : Orth (n+2+1) :=
      (iso (g.val q.2).val).trans (iso (T q))
    have ct : Continuous (op ∘ T) := continuous_induced_rng.mp T.continuous
    have cg : Continuous (fun z => op (g.val z).val) :=
      (continuous_induced_rng (f := op) (g := fun z => (g.val z).val)).mp
        (continuous_subtype_val.comp g.val.continuous)
    have cl : Continuous L :=
      continuous_induced_rng.mpr (ct.clm_comp (cg.comp continuous_snd))
    have start (z : U) : L (0,z) = (g.val z).val :=
      LinearIsometryEquiv.ext fun _ => h0 z _
    let G : C(I × U,GroupSpace (n+2+1) true) :=
      ⟨fun q => ⟨L q,fun _ => positive (fun t => L (t,q.2))
        (cl.comp (continuous_id.prodMk continuous_const))
        (by rw [start]; exact (g.val q.2).property rfl) q.1⟩,cl.subtype_mk _⟩
    have bd (t : I) (z : U) (hz : z ∈ CubeBoundary (n+2)) : G (t,z) = g.val z :=
      Subtype.ext (LinearIsometryEquiv.ext fun _ => hbd t z hz _)
    let lift : CubeMap (n+2) x :=
      ⟨⟨fun z => ⟨G (1,z),h1 z 0⟩,
        (G.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
        fun z hz => Subtype.ext ((bd 1 z hz).trans (g.property z hz))⟩
    have rel : GenLoop.Homotopic g (cubeMap (inclusion x) lift) :=
      ⟨{ toFun := G
         continuous_toFun := G.continuous
         map_zero_left := fun z => Subtype.ext (start z)
         map_one_left := fun _ => rfl
         prop' := bd }⟩
    exact ⟨Quotient.mk _ lift,(Quotient.sound rel).symm⟩

theorem onto : EvenFrameSpec.onto := by
  intro k hk he r hr v x
  rcases hr.eq_or_lt with rfl | h
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    exact critical he v x
  · obtain ⟨bij,sur⟩ := prove_stability r true v x k
    rcases (show k+1 ≤ r by omega).eq_or_lt with e|e
    · exact sur e
    · exact (bij e).2

theorem update : EvenFrameSpec.update := update_of_collar MiddleImmersion.collar

open JointTopology.DoubleData
/-- Keep the signed surgery, the new core and the homotopy together.
In particular the normal change is computed on the new rim itself. -/
theorem kinkWithCore [NeZero k] (hk : 4 ≤ k) (he : Even k) [T2Space P]
    {Z : Type} [TopologicalSpace Z] {f : C(M,Z)} (a : Core P M Z f)
    (A : SmoothAtlas (X k) P) (B : SmoothAtlas (Y k) M) (hf : immerses A B a.u)
    (e : OpenPartialHomeomorph (X k) P) (he' : e ∈ A.charts)
    (c : OpenPartialHomeomorph (Y k) M) (hc : c ∈ B.charts)
    (V : Set (Y k)) (vo : IsOpen V) (vz : 0 ∈ V) (cv : Convex ℝ V) (vs : V ⊆ c.source)
    (ue : ∀ x : X k, (x,0) ∈ V → x ∈ e.source)
    (sheet : ∀ z ∈ V, ∀ p, a.u p = c z ↔ z.2 = 0 ∧ p = e z.1)
    (s : ℝ) (hs : s ∈ ({-1,1} : Set ℝ)) :
    ∃ (b : Core P M Z f) (h : a.u.Homotopy b.u) (D : C(I × I × P,Z)) (d : ℝ),
      0 < d ∧ immerses A B b.u ∧
      (∀ t x, a.u x ∉ c '' V → h (t,x) = a.u x) ∧
      (∀ t x, a.u x ∈ c '' V → h (t,x) ∈ c '' V) ∧
      (∀ r x, D (0,r,x) = a.disk (r,x)) ∧ (∀ r x, D (1,r,x) = b.disk (r,x)) ∧
      (∀ t x, D (t,0,x) = a.disk (0,x)) ∧ (∀ t x, D (t,1,x) = f (h (t,x))) ∧
      let U := fun x : X k => e (d • x)
      let i := axis k 1
      let j := axis k (-1)
      let G := written e c d b.u
      (∀ p, p ∉ U '' disk k → b.u =ᶠ[𝓝 p] a.u) ∧
      (∀ x ∈ JointTopology.Kink.disk k, 36 < radiusSq x → b.u =ᶠ[𝓝 (U x)] a.u) ∧
      a.u (U i) ≠ a.u (U j) ∧ DoublePair b.u (U i) (U j) ∧
      (∀ p q, DoublePair b.u p q ↔ DoublePair a.u p q ∨
        (p = U i ∧ q = U j) ∨ (p = U j ∧ q = U i)) ∧
      (joinFrames (frame G i) (frame G j)).det ≠ 0 ∧
      normalChange (written e c d a.u) G s := by
  obtain ⟨_,_,d,hd,g,hg,loc,out,ne,pair,pairs,det,_,changeN⟩ :=
    kink hk he A B a.u hf e he' c hc V vo vz vs ue sheet s hs
  have patch (p : P) : g =ᶠ[𝓝 p] a.u ∨ a.u p ∈ c '' V ∧ g p ∈ c '' V := by
    by_cases h : p ∈ (fun x : X k => e (d • x)) '' JointTopology.Kink.disk k
    · obtain ⟨x,hx,rfl⟩ := h
      have hv := (loc x hx).2.2.1
      exact .inr ⟨⟨_,hv,((sheet _ hv _).mpr ⟨rfl,rfl⟩).symm⟩,(loc x hx).2.1⟩
    · exact .inl (out p h)
  obtain ⟨b,h,D,eq,away,inside,start,finish,centre,rim⟩ :=
    update a g A B hg c V vo cv vs patch
  refine ⟨b,h,D,d,hd,?_,away,inside,start,finish,centre,rim,?_⟩
  · rwa [funext eq]
  · dsimp only
    rw [funext eq]
    exact ⟨out,fun x hx => (loc x hx).2.2.2.2,ne,pair,pairs,det,changeN⟩


private theorem concatenate {n : ℕ} {B : Type} [TopologicalSpace B] {x : B}
    (a b : CubeMap (n+1) x) :
    cubeClass (GenLoop.transAt 0 a b) = cubeClass a * cubeClass b := by
  apply MulOpposite.unop_injective
  exact (HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := b) (q := a)).symm

private theorem diagonal_cube {n : ℕ} {B : Type} [TopologicalSpace B] {x : B}
    (q : CubeMap (n+1) x) :
    let d : PointedMap B (B × B) x (x,x) := ⟨⟨fun z => (z,z),by fun_prop⟩,rfl⟩
    let l : PointedMap B (B × B) x (x,x) := ⟨⟨fun z => (z,x),by fun_prop⟩,rfl⟩
    let r : PointedMap B (B × B) x (x,x) := ⟨⟨fun z => (x,z),by fun_prop⟩,rfl⟩
    cubeClass (cubeMap d q) = cubeClass (cubeMap l q) * cubeClass (cubeMap r q) := by
  intro d l r
  let z : CubeMap (n+1) x := GenLoop.const
  have one : cubeClass z = 1 := rfl
  obtain ⟨H⟩ := (P202.Topology.higherClassEquality _ _ _ q (GenLoop.transAt 0 q z)).mp
    (by rw [concatenate,one,mul_one])
  obtain ⟨K⟩ := (P202.Topology.higherClassEquality _ _ _ q (GenLoop.transAt 0 z q)).mp
    (by rw [concatenate,one,one_mul])
  rw [← concatenate, P202.Topology.higherClassEquality]
  refine ⟨{ toFun := fun p => (H p,K p)
            continuous_toFun := H.continuous.prodMk K.continuous
            map_zero_left := fun t => Prod.ext (H.apply_zero t) (K.apply_zero t)
            map_one_left := ?_
            prop' := fun t _ h => Prod.ext (H.eq_fst t h) (K.eq_fst t h) }⟩
  intro t
  rw [H.apply_one,K.apply_one]
  simp only [GenLoop.transAt,GenLoop.copy,ContinuousMap.coe_mk]
  split <;> rfl

abbrev deg {n : ℕ} (a : C(sphere n,sphere n)) :=
  P202Specs.Degree.degree n (TopCat.ofHom a)

/-- Degree on a diagonal is the sum of the degrees on the two axes. -/
theorem degree_diagonal {n : ℕ} (p : sphere (n+2))
    (m : C(sphere (n+2) × sphere (n+2), sphere (n+2))) :
    deg (⟨fun x => m (x,x),by fun_prop⟩ : C(sphere (n+2),sphere (n+2))) =
    deg (⟨fun x => m (x,p),by fun_prop⟩ : C(sphere (n+2),sphere (n+2))) +
    deg (⟨fun x => m (p,x),by fun_prop⟩ : C(sphere (n+2),sphere (n+2))) := by
  let S := sphere (n+2)
  let e := (P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ S (n+2)
    (by omega)).toLinearEquiv.symm.trans (P202.Degree.sphereCoordinate (n+2))
  obtain ⟨_,_,f,_,_,_,_,_,spec,_,_,abs,nat⟩ := C2_8.hurewicz.{0}
  obtain ⟨_,_,conn⟩ := HSphereConn.sphere (n+2) (by omega)
  let : PathConnectedSpace S := conn.2.1 (by omega)
  obtain ⟨u,hu⟩ := (abs n S p (fun x => PathConnectedSpace.joined x p)
    (fun r h => conn.2.2 r (by omega))).1.2 (e.symm 1)
  obtain ⟨q,rfl⟩ := C1_1.representatives.1 (n+1) S p u
  let b := m (p,p)
  let M : PointedMap (S × S) S (p,p) b := ⟨m,rfl⟩
  have test (a : PointedMap S S p b) :
      e (f n S b (higherInduced (n+1) a (cubeClass q))) = deg a.map := by
    rw [nat,hu]
    have h := ordinary_sphere_action ℤ ℤ (n+2) (by omega) (TopCat.ofHom a.map) (e.symm 1)
    change (HDiskClass.Spec.H (n+2)).map (TopCat.ofHom a.map) (e.symm 1) = _ at h
    rw [h,map_zsmul,e.apply_symm_apply]
    simp [deg]
  have h := congrArg (higherInduced (n+1) M) (diagonal_cube q)
  rw [map_mul] at h
  have h' := congrArg (fun z => e (f n S b z)) h
  rw [(spec n S b).2.1, map_add] at h'
  let d : PointedMap S S p b := ⟨⟨fun x => m (x,x),by fun_prop⟩,rfl⟩
  let l : PointedMap S S p b := ⟨⟨fun x => m (x,p),by fun_prop⟩,rfl⟩
  let r : PointedMap S S p b := ⟨⟨fun x => m (p,x),by fun_prop⟩,rfl⟩
  exact (test d).symm.trans (h'.trans (congrArg₂ (· + ·) (test l) (test r)))


open Submodule
open scoped InnerProductSpace
open private refl_cont reflH from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange

def mirror {n : ℕ} (p x : sphere n) : sphere n :=
  ⟨(ℝ ∙ p.val)ᗮ.reflection x.val,by
    simpa only [Metric.mem_sphere,dist_zero_right,LinearIsometryEquiv.norm_map] using x.property⟩

theorem continuous_mirror {n : ℕ} {B : Type} [TopologicalSpace B] {p x : B → sphere n}
    (hp : Continuous p) (hx : Continuous x) : Continuous (fun z => mirror (p z) (x z)) := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro z
  apply refl_cont (continuous_subtype_val.comp hp).continuousAt
    (continuous_subtype_val.comp hx).continuousAt
  exact norm_ne_zero_iff.mp (by simp)

theorem mirror_self {n : ℕ} (p : sphere n) : mirror p p = antipodal n p := by
  apply Subtype.ext
  exact (reflection_orthogonal_apply _ _).trans
    (congrArg Neg.neg ((reflection_eq_self_iff _).mpr (mem_span_singleton_self _)))

def mir {n : ℕ} (p : sphere n) : C(sphere n,sphere n) :=
  ⟨mirror p,continuous_mirror continuous_const continuous_id⟩

section
open P202.Homology.RealProjectiveHomology AntipodalGeometry
open SmoothManifolds.SphereCohomology.PoleTopology (north south north_ne_south)
open P202Specs.SingularChains

private def pole (n : ℕ) := (coordinateMetricIso n).hom (north n)
private def swapPoles (n : ℕ) : TopCat.of (CSphere n) ⟶ TopCat.of (CSphere n) :=
  (coordinateMetricIso n).hom ≫ TopCat.ofHom (mir (pole n)) ≫ (coordinateMetricIso n).inv

private theorem swap_twice (n : ℕ) : Function.Involutive (swapPoles n) := by
  intro x
  apply Subtype.ext
  exact congrArg WithLp.ofLp (reflection_reflection (ℝ ∙ (pole n).val)ᗮ
    ((coordinateMetricIso n).hom x).val)

private theorem swap_north (n : ℕ) : swapPoles n (north n) = south n :=
  congrArg (coordinateMetricIso n).inv (mirror_self (pole n))

private def swapCover (n : ℕ) : SwappingCoverMap (P202.SpheresDisks.spherePoleCover n)
    (P202.SpheresDisks.spherePoleCover n) where
  map := ⟨swapPoles n, fun _ h => h.elim⟩
  left := fun x hx e => hx ((swap_twice n).injective (e.trans (swap_north n).symm))
  right := by
    intro x hx e
    have h : swapPoles n (south n) = north n := by rw [← swap_north]; exact swap_twice n _
    exact hx ((swap_twice n).injective (e.trans h.symm))

private theorem fixed_tail (n : ℕ) (x : CSphere (n+1)) (i : Fin (n+1)) :
    (swapPoles (n+1) x).val i.succ = x.val i.succ := by
  change ((ℝ ∙ (pole (n+1)).val)ᗮ.reflection ((coordinateMetricIso (n+1)).hom x).val)
    i.succ = _
  have hz : (pole (n+1)).val i.succ = 0 :=
    by change (if i.succ = 0 then (1 : ℝ) else 0) = 0; simp
  rw [reflection_orthogonal_apply,reflection_singleton_apply]
  simp [PiLp.sub_apply,PiLp.smul_apply,hz]
  rfl

private theorem swap_action (n : ℕ)
    (x : reducedHomology ℤ ℤ (TopCat.of (CSphere (n+1))) (↑(n+1 : ℕ))) :
    (reducedHomologyFunctor ℤ ℤ (↑(n+1 : ℕ))).map (swapPoles (n+1)) x = -x := by
  let C := P202.SpheresDisks.spherePoleCover (n+1)
  let F := P202Specs.MayerVietoris.theoryFunctor ℤ .reduced
  obtain ⟨⟨δ,he,_,hb⟩,hs,hl,_⟩ := P202.MayerVietoris.mayerVietoris.{0,0,0} ℤ .reduced
  have : ContractibleSpace C.leftPair.space := P202.SpheresDisks.spherePoleCover_left_contractible _
  have : ContractibleSpace C.rightPair.space := P202.SpheresDisks.spherePoleCover_right_contractible _
  have : Nonempty C.leftPair.space := ⟨⟨south _, (north_ne_south _).symm⟩⟩
  have : Nonempty C.rightPair.space := ⟨⟨north _, north_ne_south _⟩⟩
  have : IsIso (δ C (n : ℤ)) := P202.SpheresDisks.mvConnecting_isIso ℤ F δ he C (n : ℤ)
    (fun j _ => P202.PrismHomotopy.contractible ℤ ℤ C.leftPair.space j)
    (fun j _ => P202.PrismHomotopy.contractible ℤ ℤ C.rightPair.space j)
  have eq : (swapCover (n+1)).onIntersection.map ≫ equatorProjection n = equatorProjection n := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    funext i
    change (swapPoles (n+1) y.val).val i.succ / Real.sqrt (tailSquare n (swapPoles (n+1) y.val)) =
      y.val.val i.succ / Real.sqrt (tailSquare n y.val)
    have ht : tailSquare n (swapPoles (n+1) y.val) = tailSquare n y.val :=
      Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (fixed_tail n y.val j)
    rw [ht, fixed_tail n y.val i]
  let H := reducedHomologyFunctor ℤ ℤ (n : ℤ)
  have fix (z : reducedHomology ℤ ℤ (overlap n) (n : ℤ)) :
      H.map (swapCover (n+1)).onIntersection.map z = z := by
    apply equatorProjection_homology_injective n
    change H.map (equatorProjection n) _ = H.map (equatorProjection n) _
    rw [← ModuleCat.comp_apply,← H.map_comp,eq]
  apply (ModuleCat.mono_iff_injective (δ C (n : ℤ))).mp inferInstance
  have e := congrArg (fun q => q x) (connecting_swapping F δ hb hs hl (swapCover (n+1)) (n : ℤ))
  change δ C (n : ℤ) _ = -H.map (swapCover (n+1)).onIntersection.map (δ C (n : ℤ) x) at e
  rw [fix] at e
  exact e.trans (map_neg (δ C (n : ℤ)).hom x).symm

theorem degree_mirror {n : ℕ} (p : sphere (n+1)) : deg (mir p) = -1 := by
  obtain ⟨_,_,con⟩ := HSphereConn.sphere (n+1) (by omega)
  let : PathConnectedSpace (sphere (n+1)) := con.2.1 (by omega)
  obtain ⟨q⟩ := PathConnectedSpace.joined p (pole (n+1))
  let h : (mir p).Homotopy (mir (pole (n+1))) :=
    { toFun := fun z => mirror (q z.1) z.2
      continuous_toFun := continuous_mirror (q.continuous.comp continuous_fst) continuous_snd
      map_zero_left := fun x => congrArg (fun y => mirror y x) q.source
      map_one_left := fun x => congrArg (fun y => mirror y x) q.target }
  unfold deg
  rw [P202.Degree.homotopyInvariant _ (TopCat.ofHom (mir p)) (TopCat.ofHom (mir (pole (n+1)))) h]
  symm
  apply P202.Degree.scalar_unique
  let H := reducedHomologyFunctor ℤ ℤ (↑(n+1 : ℕ))
  let e := coordinateMetricIso (n+1)
  have eq : e.hom ≫ TopCat.ofHom (mir (pole (n+1))) = swapPoles (n+1) ≫ e.hom := by
    simp [swapPoles,e]
  intro x
  obtain ⟨y,rfl⟩ := (H.mapIso e).toLinearEquiv.surjective x
  change H.map (TopCat.ofHom _) (H.map e.hom y) = (-1 : ℤ) • H.map e.hom y
  rw [← ModuleCat.comp_apply,← H.map_comp,eq,H.map_comp,ModuleCat.comp_apply]
  have hneg : H.map (swapPoles (n+1)) y = -y := swap_action n y
  rw [hneg,map_neg,neg_zsmul,one_zsmul]
end

open EvenFrameSpec (tau)

theorem tangent_degree {n : ℕ} (he : Even (n+2+1)) (p : sphere (n+2)) :
    deg (⟨fun x => mirror x (mirror p p),
      continuous_mirror continuous_id continuous_const⟩ : C(sphere (n+2),sphere (n+2))) = 2 := by
  let S := sphere (n+2)
  let m : C(S × S,S) := ⟨fun z => mirror z.1 z.2,continuous_mirror continuous_fst continuous_snd⟩
  have e := degree_diagonal (mirror p p) m
  let a : C(S,S) := ⟨fun x => m (x,x),by fun_prop⟩
  let b : C(S,S) := ⟨fun x => m (x,mirror p p),by fun_prop⟩
  have ha : deg a = 1 := by
    have eq : TopCat.ofHom a = P202Specs.RealProjectiveHomology.antipodal (n+2) :=
      TopCat.hom_ext (ContinuousMap.ext mirror_self)
    unfold deg
    rw [eq,P202.Homology.RealProjectiveHomology.antipodalDegree,he.neg_one_pow]
  change deg a = deg b + deg (mir (mirror p p)) at e
  rw [ha,degree_mirror] at e
  change deg b = 2
  omega

set_option maxHeartbeats 140000
private theorem tau_diag {n : ℕ} (p : sphere n) : tau p p = 1 :=
  by
    apply LinearIsometryEquiv.ext
    intro y
    exact reflection_reflection (ℝ ∙ p.val)ᗮ y

private def orbit {n : ℕ} (p : sphere n) (j : ℤ) (x : sphere n) : sphere n :=
  ⟨(tau p x ^ j) p.val, by
    simpa only [Metric.mem_sphere,dist_zero_right,LinearIsometryEquiv.norm_map] using p.property⟩

private theorem orbit_step {n : ℕ} (p : sphere n) (j : ℤ) (x : sphere n) :
    orbit p (j+1) x = mirror x (mirror p (orbit p j x)) := by
  apply Subtype.ext
  change (tau p x ^ (j+1)) p.val = _
  rw [add_comm j,zpow_add,zpow_one,LinearIsometryEquiv.coe_mul]
  rfl

private theorem mirror_sq {n : ℕ} (p y : sphere n) : mirror p (mirror p y) = y :=
  Subtype.ext (reflection_reflection _ y.val)

private def orbitMap {n : ℕ} (p : sphere n) (j : ℤ) : C(sphere n,sphere n) :=
  ⟨orbit p j, by
    induction j using Int.induction_on with
    | zero =>
      have h : orbit p 0 = fun _ => p := by
        funext x
        apply Subtype.ext
        change (tau p x ^ (0 : ℤ)) p.val = _
        rw [zpow_zero]; rfl
      rw [h]
      exact continuous_const
    | succ i ih =>
      simp only [funext (orbit_step p (↑i : ℤ))]
      exact continuous_mirror continuous_id (continuous_mirror continuous_const ih)
    | pred i ih =>
      apply (continuous_mirror (continuous_const (y := p))
        (continuous_mirror continuous_id ih)).congr
      intro x
      have h := orbit_step p (-(i : ℤ)-1) x
      rw [sub_add_cancel] at h
      change mirror p (mirror x (orbit p (-↑i) x)) = _
      rw [h,mirror_sq,mirror_sq]⟩

theorem tangent_multiple_degree {n : ℕ} (he : Even (n+2+1)) (p : sphere (n+2))
    (j : ℤ) : deg (orbitMap p j) = 2*j := by
  have recurrence (i : ℤ) : deg (orbitMap p (i+1)) = 2 + deg (orbitMap p i) := by
    let S := sphere (n+2)
    let m : C(S × S,S) := ⟨fun z => mirror z.1 (mirror p (orbitMap p i z.2)),
      continuous_mirror continuous_fst (continuous_mirror continuous_const
        ((orbitMap p i).continuous.comp continuous_snd))⟩
    have h := degree_diagonal p m
    have hp : orbitMap p i p = p := by
      apply Subtype.ext
      change (tau p p ^ i) p.val = _
      rw [tau_diag,one_zpow]; rfl
    have d : (⟨fun x => m (x,x),by fun_prop⟩ : C(S,S)) = orbitMap p (i+1) :=
      ContinuousMap.ext fun x => (orbit_step p i x).symm
    have l : (⟨fun x => m (x,p),by fun_prop⟩ : C(S,S)) =
        (⟨fun x => mirror x (mirror p p), continuous_mirror continuous_id continuous_const⟩ :
          C(sphere (n+2),sphere (n+2))) :=
      ContinuousMap.ext fun x => congrArg (fun y => mirror x (mirror p y)) hp
    have r : (⟨fun x => m (p,x),by fun_prop⟩ : C(S,S)) = orbitMap p i :=
      ContinuousMap.ext fun x => mirror_sq p _
    rw [d,l,r,tangent_degree he] at h
    exact h
  induction j using Int.induction_on with
  | zero =>
    have h : orbitMap p 0 = ContinuousMap.const _ p := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      change (tau p x ^ (0 : ℤ)) p.val = _
      rw [zpow_zero]; rfl
    rw [h,mul_zero]
    exact P202.Degree.constant _ _
  | succ i ih => rw [recurrence,ih]; ring
  | pred i ih =>
    have h := recurrence (-↑i-1)
    rw [sub_add_cancel,ih] at h
    omega

theorem euler_of_tangent_multiple {n : ℕ} (he : Even (n+2+1)) (p : sphere (n+2))
    (a b : C(sphere (n+2), GroupSpace (n+2+1) true)) (j : ℤ)
    (hb : ∀ x, iso (b x).val = tau p x ^ j) (hab : a.Homotopic b) :
    ∃ f : C(sphere (n+2),sphere (n+2)), (∀ x, (f x).val = iso (a x).val p.val) ∧
      deg f = 2*j := by
  let f : C(sphere (n+2),sphere (n+2)) :=
    ⟨fun x => act (a x) p, continuous_act a.continuous continuous_const⟩
  obtain ⟨H⟩ := hab
  let h : f.Homotopy (orbitMap p j) :=
    { toFun := fun z => act (H z) p
      continuous_toFun := continuous_act H.continuous continuous_const
      map_zero_left := fun x => congrArg (fun u => act u p) (H.apply_zero x)
      map_one_left := fun x => by
        rw [H.apply_one]
        exact Subtype.ext (congrArg (fun L : E (n+2+1) ≃ₗᵢ[ℝ] E (n+2+1) => L p.val) (hb x)) }
  exact ⟨f,fun _ => rfl,(P202.Degree.homotopyInvariant _ (TopCat.ofHom f)
    (TopCat.ofHom (orbitMap p j)) h).trans (tangent_multiple_degree he p j)⟩

set_option maxHeartbeats 1000000

/-- The kernel calculation gives the transition class. Evaluation on a
unit section determines the signed exponent with the Euler normalization. -/
theorem clutching_of_kernel
    (kernel : ∀ n : ℕ, 4 ≤ n+1 → Even (n+1) → ∀ (p : sphere n)
      (a : C(sphere n, GroupSpace (n+1) true)), EvenFrameSpec.StablyNull a →
      ∃ (j : ℤ) (b : C(sphere n, GroupSpace (n+1) true)),
        (∀ x, iso (b x).val = tau p x ^ j) ∧ a.Homotopic b) :
    EvenFrameSpec.clutching := by
  intro n hn he p a h
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  obtain ⟨j,b,hb,hab⟩ := kernel _ hn he p a h
  obtain ⟨f,hf,hd⟩ := euler_of_tangent_multiple he p a b j hb hab
  exact ⟨f,j,b,hf,hd,hb,hab⟩

/-- When the clutching calculation applies, zero Euler obstruction
gives an actual nullhomotopy in rank k. -/
theorem null_of_euler_zero (calcEuler : EvenFrameSpec.clutching)
    {n : ℕ} (hn : 4 ≤ n+1) (he : Even (n+1)) (p : sphere n)
    (a : C(sphere n,GroupSpace (n+1) true)) (ha : EvenFrameSpec.StablyNull a)
    (zero : deg (⟨fun x => act (a x) p, continuous_act a.continuous continuous_const⟩ :
      C(sphere n,sphere n)) = 0) :
    ∃ u : GroupSpace (n+1) true, iso u.val = 1 ∧ a.Homotopic (ContinuousMap.const _ u) := by
  obtain ⟨f,j,b,hf,hj,hb,hab⟩ := calcEuler n hn he p a ha
  have eq : (⟨fun x => act (a x) p, continuous_act a.continuous continuous_const⟩ :
      C(sphere n,sphere n)) = f := ContinuousMap.ext fun x => Subtype.ext (hf x).symm
  rw [eq] at zero
  unfold deg at zero
  have h : j = 0 := by omega
  have one (x) : iso (b x).val = 1 := by rw [hb,h,zpow_zero]
  have const : b = ContinuousMap.const _ (b p) :=
    ContinuousMap.ext fun x => Subtype.ext ((one x).trans (one p).symm)
  exact ⟨b p,one p,const ▸ hab⟩

open GEO12 NormalMapSpec NormalSpec TOP05.BordismSpec
open scoped Manifold

/-- An explicit monomorphism homotopy is enough to recover the prescribed
comparison on the updated disk. The homotopy here is over the final map. -/
theorem frame_of_monomorphism_path {k : ℕ} (hk : 4 ≤ k)
    {Z : TopCat.{0}} {A : NormalSpec.Oriented Z} (R : Representative (2*k) A)
    (S : Sphere k) (c : Core S.P R.M Z R.f) (im : Immersion S.P R.M c.u)
    (path : ∀ L : S.P → MiddleSpec.Columns R,
      Actual R ⟨c.u,c.disk,c.rim⟩ L →
      ∃ J : I → ∀ x : S.P, Tangent S.P x →ₗ[ℝ] TOP05.BordismSpec.V R.b.ambient,
        Continuous (fun p : I × TangentBundle S.P.model S.P => J p.1 p.2.1 p.2.2) ∧
        (∀ t x, Function.Injective (J t x) ∧
          range (J t x) ⊆ range (derivative R.M R.b.emb (c.u x))) ∧
        (∀ x v, J 0 x v = L x (radial S (by omega) x v 0)) ∧
        ∀ x v, J 1 x v = derivative R.M R.b.emb (c.u x)
          (mfderiv S.P.model R.M.model c.u x v)) :
    let F : Family R S.P := ⟨c.u,c.disk,c.rim⟩
    (∃ r, Nonempty (Triv R F r (fun _ _ => True))) ∧
    ∀ r (T : Triv R F r (fun _ _ => True)), ∃ L H, Actual R F L ∧ Stable T L H ∧
      ∀ x v, L x (radial S (by omega) x v 0) = derivative R.M R.b.emb (F.u x)
        (mfderiv S.P.model R.M.model F.u x v) := by
  intro F
  obtain ⟨existsT,base⟩ := MiddleImmersion.single (by omega : 3 ≤ k) R S F c.centre
  refine ⟨existsT,?_⟩
  intro r T
  obtain ⟨L,H,hL,hH⟩ := base r T
  obtain ⟨J,hJ,inj,start,finish⟩ := path L hL
  obtain ⟨D,K,_,_,_,_,endpoints⟩ := MiddleImmersion.transport (by omega : 3 ≤ k)
    R S F c.centre im r T L H hL hH J hJ inj start finish
  obtain ⟨actual,stable,matchJ⟩ := endpoints 1
  exact ⟨D 1,K 1,actual,stable,fun x v => (matchJ x v).trans (finish x v)⟩

end IndexGeometry.TOP08.EvenFrame

open Filter
open scoped unitInterval Topology InnerProductSpace
open P202Specs.Topology JointTopology.Homotopy Set Function
namespace IndexGeometry.TOP08.EvenFrame.Kernel
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {B : Type} [TopologicalSpace B] {p : B}

private def applyCube (A : C(UnitCube n × B,B))
    (h : ∀ z ∈ CubeBoundary n, A (z,p) = p) (b : CubeMap n p) : CubeMap n p :=
  ⟨⟨fun z => A (z,b.val z), A.continuous.comp (continuous_id.prodMk b.val.continuous)⟩,
    fun z hz => (congrArg (fun y => A (z,y)) (b.property z hz)).trans (h z hz)⟩

private def delay (t s : I) : I :=
  projIcc (0 : ℝ) 1 zero_le_one (s.val + t.val * (s.val - 1))

private theorem delayFace (t : I) (z : UnitCube (n+1)) (hz : z ∈ CubeBoundary (n+1)) :
    Function.update z 0 (delay t (z 0)) ∈ CubeBoundary (n+1) := by
  obtain ⟨i,hi⟩ := hz
  refine ⟨i,?_⟩
  by_cases e : i = 0
  · subst i
    rw [update_self]
    rcases hi with h|h
    · left
      simp [h,delay,projIcc, t.property.1]
    · right
      simp [h,delay,projIcc]
  rwa [update_of_ne e]

/-- Multiplication of a disk lift shifts the class of the projected cube.
Only the action on the boundary basepoint is required to be constant. -/
theorem action_shift (A : C(UnitCube (n+1) × B,B))
    (h : ∀ z ∈ CubeBoundary (n+1), A (z,p) = p)
    (h0 : ∀ y, A (0,y) = y) (b : CubeMap (n+1) p) :
    cubeClass (applyCube A h b) =
      cubeClass b * cubeClass (applyCube A h GenLoop.const) := by
  let c : CubeMap (n+1) p := GenLoop.const
  let d := GenLoop.transAt 0 b c
  have hd : cubeClass b = cubeClass d := by
    unfold d
    rw [(C1_1.operations.1 n B p).1 0, show cubeClass c = 1 from rfl,mul_one]
  obtain ⟨H⟩ := (C1_1.representatives.2 _ B p _ _).mp hd
  let f : CubeMap (n+1) p :=
    ⟨⟨fun z => A (Function.update z 0 0,b.val z),A.continuous.comp
      ((continuous_id.update 0 continuous_const).prodMk b.val.continuous)⟩,
      fun z hz => (congrArg (fun y => A (Function.update z 0 0,y)) (b.property z hz)).trans
        (h _ ⟨0,.inl (update_self ..)⟩)⟩
  have hf : cubeClass f = cubeClass b := by
    apply (C1_1.representatives.2 _ B p _ _).mpr
    refine ⟨{ toFun := fun q => A (Function.update (fun i => σ q.1 * q.2 i) 0 0,b.val q.2)
              continuous_toFun := A.continuous.comp
                (((continuous_pi fun i => by fun_prop).update 0 continuous_const).prodMk
                 (b.val.continuous.comp continuous_snd))
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro z
      simp only [unitInterval.symm_zero,one_mul]; rfl
    · intro z
      simp only [unitInterval.symm_one,zero_mul]
      change A (Function.update (0 : UnitCube (n+1)) 0 0,_) = _
      rw [show Function.update (0 : UnitCube (n+1)) 0 0 = 0 from update_eq_self .., h0]
    · intro t z hz
      simp only [ContinuousMap.coe_mk]
      rw [show b.val z = p from b.property z hz]
      exact (h _ ⟨0,.inl (update_self ..)⟩).trans (f.property z hz).symm
  rw [← hf,← (C1_1.operations.1 n B p).1 0]
  apply (C1_1.representatives.2 _ B p _ _).mpr
  let T (q : I × UnitCube (n+1)) := Function.update q.2 0 (delay q.1 (q.2 0))
  have ct : Continuous T := continuous_snd.update 0 (by unfold delay; fun_prop)
  refine ⟨{ toFun := fun q => A (T q,H q)
            continuous_toFun := A.continuous.comp (ct.prodMk H.continuous)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    rw [H.apply_zero]
    have e : T (0,z) = z := by simp [T,delay,projIcc_of_mem _ (z 0).property]
    rw [e]; rfl
  · intro z
    rw [H.apply_one]
    have e : T (1,z) = Function.update z 0 (projIcc (0 : ℝ) 1 zero_le_one (2*(z 0).val-1)) := by
      simp only [T,delay,show (1 : I).val = 1 from rfl,one_mul]
      ring_nf
    rw [e]
    simp only [d,GenLoop.transAt,GenLoop.copy,ContinuousMap.coe_mk]
    split
    · next le =>
      have ez : projIcc (0 : ℝ) 1 zero_le_one (2*(z 0).val-1) = 0 := by
        apply Subtype.ext; simp [projIcc,show 2*(z 0).val-1 ≤ 0 by linarith]
      rw [ez]
      change A _ = A (Function.update (Function.update z 0 _) 0 0,_)
      rw [update_idem]
      rfl
    · rfl
  · intro t z hz
    simp only [ContinuousMap.coe_mk]
    rw [H.eq_fst t hz,show b.val z = p from b.property z hz]
    exact (h _ (delayFace t z hz)).trans ((applyCube A h b).property z hz).symm
open Submodule

abbrev U (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Ball (k : ℕ) := ↥(P202.Cellular.Disk k)
abbrev S (k : ℕ) := C1_1.Spec.Sphere k

variable {k : ℕ}

structure Axis (k : ℕ) where
  v : S k
  L : U k →ₗᵢ[ℝ] U (k+1)
  perp : ∀ y, ⟪L y,v.val⟫_ℝ = 0
  full : ∀ w, ⟪w,v.val⟫_ℝ = 0 → ∃ y, L y = w

namespace Axis
variable (a : Axis k)

def ht (z : Ball k) := Real.sqrt (1-‖z.val‖^2)
def normal (z : Ball k) := a.L z.val + ht z • a.v.val

lemma sum_one (z : Ball k) : ‖z.val‖^2 + ht z ^ 2 = 1 := by
  have h : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
  unfold ht
  rw [Real.sq_sqrt (by nlinarith [norm_nonneg z.val])]
  ring

lemma norm_add (z : U k) (r : ℝ) : ‖a.L z + r • a.v.val‖^2 = ‖z‖^2 + r^2 := by
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a.L z) (r • a.v.val)
    (by rw [inner_smul_right,a.perp,mul_zero] : ⟪a.L z,r • a.v.val⟫_ℝ = 0)
  simpa only [← sq,LinearIsometry.norm_map,norm_smul,norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs,sq_abs] using e

lemma norm_normal (z : Ball k) : ‖a.normal z‖ = 1 := by
  have h : ‖a.normal z‖ ^ 2 = 1 := (a.norm_add _ _).trans (sum_one z)
  nlinarith [norm_nonneg (a.normal z)]

lemma inner_normal (z : Ball k) : ⟪a.normal z,a.v.val⟫_ℝ = ht z := by
  simp [normal,inner_add_left,a.perp,real_inner_smul_left]

def column (z : Ball k) : S k :=
  ⟨(ℝ ∙ a.normal z)ᗮ.reflection a.v.val,by simp⟩

lemma difference (z : Ball k) :
    a.v.val - (a.column z).val = (2 * ht z) • a.normal z := by
  unfold column
  simp only [reflection_orthogonal_apply,reflection_singleton_apply,a.inner_normal,
    a.norm_normal,RCLike.ofReal_real_eq_id,id_eq,one_pow,div_one,sub_neg_eq_add,
    add_sub_cancel, mul_smul,two_smul]

lemma distance (z : Ball k) : ‖a.v.val - (a.column z).val‖ = 2 * ht z := by
  have h : 0 ≤ ht z := Real.sqrt_nonneg _
  rw [a.difference,norm_smul,a.norm_normal,mul_one,Real.norm_eq_abs,abs_of_nonneg (by linarith)]

lemma rim (z : Ball k) : a.column z = a.v ↔ z.val ∈ P202.Cellular.Sphere k := by
  have h := a.distance z
  rw [Metric.mem_sphere,dist_zero_right]
  constructor
  · intro e
    rw [e,sub_self,norm_zero] at h
    have hz : ht z = 0 := by linarith
    have eq := sum_one z
    rw [hz] at eq
    nlinarith [norm_nonneg z.val]
  · intro e
    apply Subtype.ext
    apply Eq.symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    simp [h,ht,e]

lemma fiber (z w : Ball k) (e : a.column z = a.column w) : z = w ∨ a.column z = a.v := by
  by_cases h : a.column z = a.v
  · exact .inr h
  have r : 2 * ht z ≠ 0 := by
    rw [← a.distance]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun b => h (Subtype.ext b.symm)))
  have eq : ht z = ht w := by
    have d := a.distance z
    rw [e,a.distance] at d
    linarith
  have s := a.difference z
  rw [e,a.difference,← eq] at s
  have same := smul_right_injective _ r s
  unfold normal at same
  rw [eq] at same
  exact .inl (Subtype.ext (a.L.injective (add_right_cancel same.symm)))

lemma surj_off (y : S k) (hy : y ≠ a.v) : ∃ z, a.column z = y := by
  let u := a.v.val - y.val
  have hu : u ≠ 0 := sub_ne_zero.mpr (fun h => hy (Subtype.ext h.symm))
  have hr := norm_pos_iff.mpr hu
  let r := ‖u‖ / 2
  let w := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,hr.ne']
  have h : ⟪u,a.v.val⟫_ℝ = ‖u‖^2 / 2 := by
    simp only [u,norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,real_inner_comm y.val a.v.val]
    ring
  have e : ⟪w - r • a.v.val,a.v.val⟫_ℝ = 0 := by
    simp only [w,inner_sub_left,real_inner_smul_left,h,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,r]
    field_simp
    ring
  obtain ⟨b,hb⟩ := a.full _ e
  have eq : a.L b + r • a.v.val = w := by rw [hb,sub_add_cancel]
  have hs := a.norm_add b r
  rw [eq,hw] at hs
  let z : Ball k := ⟨b,by rw [Metric.mem_closedBall,dist_zero_right]; nlinarith⟩
  have hz : ht z = r := by
    change Real.sqrt (1-‖b‖^2) = r
    rw [show 1-‖b‖^2 = r^2 by linarith,Real.sqrt_sq (by unfold r; positivity)]
  have hn : a.normal z = w := by unfold normal; rw [hz]; exact eq
  refine ⟨z,Subtype.ext ?_⟩
  suffices a.v.val - (a.column z).val = a.v.val - y.val from sub_right_injective this
  rw [a.difference,hz,hn]
  change (2 * (‖u‖ / 2)) • (‖u‖⁻¹ • u) = u
  rw [show 2 * (‖u‖ / 2) = ‖u‖ by ring, smul_inv_smul₀ hr.ne']

end Axis

abbrev O (k : ℕ) := U k ≃ₗᵢ[ℝ] U k
def Moving {X : Type} [TopologicalSpace X] (f : X → O k) :=
  Continuous (fun q : X × U k => f q.1 q.2)

namespace Moving
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → O k}

lemma eval (hf : Moving f) {b : Y → X} (hb : Continuous b)
    {w : Y → U k} (hw : Continuous w) : Continuous (fun y => f (b y) (w y)) :=
  Continuous.comp hf (hb.prodMk hw)

lemma mul (hf : Moving f) (hg : Moving g) : Moving (fun x => f x * g x) :=
  hf.eval continuous_fst hg

lemma inv (hf : Moving f) : Moving (fun x => (f x)⁻¹) := by
  rw [Moving,continuous_iff_continuousAt]
  intro q
  let w := (f q.1).symm q.2
  rw [Metric.continuousAt_iff']
  intro ε he
  have ct : Continuous (fun z : X × U k => dist z.2 (f z.1 w)) :=
    continuous_snd.dist (hf.eval continuous_fst continuous_const)
  have lt : dist q.2 (f q.1 w) < ε := by simp [w,he]
  filter_upwards [ct.continuousAt.eventually (gt_mem_nhds lt)] with z hz
  change dist ((f z.1).symm z.2) w < ε
  rw [← (f z.1).isometry.dist_eq,LinearIsometryEquiv.apply_symm_apply]
  exact hz

lemma pow (hf : Moving f) (m : ℤ) : Moving (fun x => f x ^ m) := by
  induction m using Int.induction_on with
  | zero => simp only [zpow_zero]; exact continuous_snd
  | succ i ih => simp only [zpow_add,zpow_one]; exact ih.mul hf
  | pred i ih => simp only [zpow_sub,zpow_one]; exact ih.mul hf.inv

lemma restrict {j : ℕ} (hf : Moving f) (L : U j →ₗᵢ[ℝ] U k)
    (stable : ∀ x v, ∃ w, L w = f x (L v)) :
    ∃ h : X → O j, Moving h ∧ ∀ x v, L (h x v) = f x (L v) := by
  choose h eq using stable
  let A (x : X) : U j →ₗᵢ[ℝ] U j :=
    { toFun := h x
      map_add' := by intros; apply L.injective; simp [eq]
      map_smul' := by intros; apply L.injective; simp [eq]
      norm_map' := fun v => by change ‖h x v‖ = ‖v‖; rw [← L.norm_map (h x v),eq]; simp }
  refine ⟨fun x => (A x).toLinearIsometryEquiv rfl,?_,eq⟩
  change Continuous (fun p : X × U j => h p.1 p.2)
  apply L.isometry.isEmbedding.continuous_iff.mpr
  simp only [comp_def,eq]
  exact hf.eval continuous_fst (L.continuous.comp continuous_snd)

end Moving

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
def ref {k : ℕ} (v : U k) := (ℝ ∙ v)ᗮ.reflection
lemma ref_cont {X : Type} [TopologicalSpace X] {v : X → U k}
    (hv : Continuous v) (hn : ∀ x, ‖v x‖ = 1) : Moving (fun x => ref (v x)) := by
  unfold Moving
  simp only [ref,reflection_orthogonal_apply,reflection_singleton_apply,hn,
    RCLike.ofReal_real_eq_id,id_eq,one_pow,div_one]
  fun_prop

namespace Axis
variable (a : Axis k)

def lift (p : U k) (z : Ball k) : O (k+1) :=
  ref (a.normal z) * ref (a.L p)

lemma continuous_lift (p : U k) : Moving (a.lift p) := by
  have h : Continuous a.normal :=
    (a.L.continuous.comp continuous_subtype_val).add
      (show Continuous (fun z : Ball k => ht z • a.v.val) by unfold ht; fun_prop)
  exact (ref_cont h a.norm_normal).mul
    (g := fun _ => ref (a.L p)) ((ref (a.L p)).continuous.comp continuous_snd)

lemma lift_column (p : U k) (z : Ball k) : a.lift p z a.v.val = (a.column z).val := by
  have e : ref (a.L p) a.v.val = a.v.val :=
    reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr (a.perp p))
  change ref (a.normal z) (ref (a.L p) a.v.val) = _
  rw [e]; rfl

lemma normal_bd (z : Ball k) (hz : z.val ∈ P202.Cellular.Sphere k) :
    a.normal z = a.L z.val := by
  have h : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  simp [normal,ht,h]

lemma ref_map (v w : U k) : ref (a.L v) (a.L w) = a.L (ref v w) := by
  simp only [ref,reflection_orthogonal_apply,reflection_singleton_apply,
    LinearIsometry.inner_map_map,LinearIsometry.norm_map,map_neg,map_sub,map_nsmul,map_smul]
end Axis

end IndexGeometry.TOP08.EvenFrame.Kernel

namespace IndexGeometry.TOP08.EvenFrame.Kernel.Axis
open EvenFrameSpec (tau)
open Submodule Set
open scoped InnerProductSpace Manifold EuclideanSpace
open private refl_cont from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : ℕ} (a : Axis k)

/-- Reflect the reference hyperplane into the plane perpendicular to z. -/
private def tangentChart (z : U (k+1)) : U k →ₗᵢ[ℝ] U (k+1) :=
  (ref (a.v.val - z)).toLinearIsometry.comp a.L

private lemma tangentChart_range (z : U (k+1)) (hz : ‖z‖ = 1) :
    range (a.tangentChart z) = {w | ⟪w,z⟫_ℝ = 0} := by
  let r := ref (a.v.val - z)
  have eq : r a.v.val = z := reflection_sub ((norm_eq_of_mem_sphere _).trans hz.symm)
  ext w
  constructor
  · rintro ⟨u,rfl⟩
    change ⟪r (a.L u),z⟫_ℝ = 0
    rw [← eq,r.inner_map_map,a.perp]
  · intro hw
    have perp : ⟪r.symm w,a.v.val⟫_ℝ = 0 := by
      rw [← r.inner_map_map,r.apply_symm_apply,eq]
      exact hw
    obtain ⟨u,hu⟩ := a.full _ perp
    exact ⟨u,(congrArg r hu).trans (r.apply_symm_apply w)⟩

private lemma tangentChart_cont {X : Type} [TopologicalSpace X] {z : X → U (k+1)}
    {u : X → U k} {x : X} (cz : Continuous z) (cu : Continuous u)
    (hx : ⟪z x,a.v.val⟫_ℝ ≤ 0) :
    ContinuousAt (fun t => a.tangentChart (z t) (u t)) x := by
  have ne : a.v.val - z x ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at hx
    norm_num at hx
  exact refl_cont (n := k+1) (u := fun t => a.v.val - z t) (w := fun t => a.L (u t))
    (x := x) (continuousAt_const.sub cz.continuousAt)
    (a.L.continuous.comp cu).continuousAt ne

private lemma tangentChart_change (x w : U k) (hx : ‖x‖ = 1) :
    a.tangentChart (-(a.L x)) (ref x w) = a.tangentChart (a.L x) w := by
  let t := ⟪x,w⟫_ℝ
  let u := w - t • x
  have orth : ⟪x,u⟫_ℝ = 0 := by
    simp [u,t,inner_sub_right,real_inner_smul_right,hx]
  have swap (z : U (k+1)) (hz : ‖z‖ = 1) : ref (a.v.val - z) z = a.v.val := by
    have e : ref (a.v.val - z) a.v.val = z :=
      reflection_sub ((norm_eq_of_mem_sphere _).trans hz.symm)
    exact (congrArg (ref (a.v.val - z)) e.symm).trans (reflection_reflection _ _)
  have fixed (z : U (k+1)) (hz : ⟪z,a.L u⟫_ℝ = 0) :
      ref (a.v.val - z) (a.L u) = a.L u := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right,inner_sub_left,hz,real_inner_comm,a.perp,sub_zero]
  have h : ⟪a.L x,a.L u⟫_ℝ = 0 := (a.L.inner_map_map x u).trans orth
  have e : ref x w = u + t • -x := by
    calc
      ref x w = ref x (u + t • x) := by simp [u]
      _ = _ := by
        rw [map_add,map_smul,
          show ref x u = u from reflection_mem_subspace_eq_self
            (mem_orthogonal_singleton_iff_inner_right.mpr orth)]
        exact congrArg (fun y => u + t • y) (reflection_orthogonalComplement_singleton_eq_neg x)
  change ref (a.v.val - -(a.L x)) (a.L (ref x w)) = ref (a.v.val - a.L x) (a.L w)
  rw [e,show a.L w = a.L u + t • a.L x by simp [u],
    map_add,map_smul,map_neg,map_add,map_add,map_smul,map_smul,
    fixed _ h,fixed _ (by rw [inner_neg_left,h,neg_zero]),
    swap _ (by simp [hx]),swap _ (by simp [hx])]

variable {n : ℕ}

/-- The actual tangent bundle in the ambient coordinates of the round
sphere has transition τ. Use the two closed hemispheres with pole a.v.
The constant reflection at p corrects the orientation of the south frame. -/
theorem tangentTransition (a : Axis (n+1)) (p : S n) :
    ∃ N D : S (n+1) → U (n+1) →ₗᵢ[ℝ] U (n+2),
      ContinuousOn (fun q : S (n+1) × U (n+1) => N q.1 q.2)
        {q | 0 ≤ ⟪q.1.val,a.v.val⟫_ℝ} ∧
      ContinuousOn (fun q : S (n+1) × U (n+1) => D q.1 q.2)
        {q | ⟪q.1.val,a.v.val⟫_ℝ ≤ 0} ∧
      (∀ y : S (n+1),
        let T := (mvfderiv (𝓡 (n+1)) (Subtype.val : S (n+1) → U (n+2)) y).range
        range (N y) = (T : Set _) ∧ range (D y) = (T : Set _)) ∧
      ∀ (x : S n) w, let y : S (n+1) := ⟨a.L x.val,by simp⟩
                     N y (tau p x w) = D y w := by
  let r := ref p.val
  refine ⟨fun y => a.tangentChart (-y.val),
    fun y => (a.tangentChart y.val).comp r.toLinearIsometry,?_,?_,?_,?_⟩
  · intro q hq
    apply ContinuousAt.continuousWithinAt
    apply a.tangentChart_cont (continuous_subtype_val.comp continuous_fst).neg continuous_snd
    change ⟪-q.1.val,a.v.val⟫_ℝ ≤ 0
    rw [inner_neg_left,neg_nonpos]
    exact hq
  · intro q hq
    exact (a.tangentChart_cont (continuous_subtype_val.comp continuous_fst)
      (r.continuous.comp continuous_snd) hq).continuousWithinAt
  · intro y T
    have e : T = (ℝ ∙ y.val)ᗮ := range_mvfderiv_subtypeVal (n := n+1) y
    rw [e]
    have d : range ((a.tangentChart y.val).comp r.toLinearIsometry) =
        range (a.tangentChart y.val) := r.surjective.range_comp (a.tangentChart y.val)
    rw [d,a.tangentChart_range _ (by simp),a.tangentChart_range _ (by simp)]
    constructor <;> ext w <;> simp [mem_orthogonal_singleton_iff_inner_left]
  · intro x w
    exact a.tangentChart_change x.val (r w) (norm_eq_of_mem_sphere _)

end IndexGeometry.TOP08.EvenFrame.Kernel.Axis

open Filter
open scoped unitInterval Topology InnerProductSpace
open P202Specs.Topology JointTopology.Homotopy Set Function Submodule
namespace IndexGeometry.TOP08.EvenFrame.Kernel
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


variable {k : ℕ}
def onSphere (f : O (k+1)) (v : S k) : S k := ⟨f v.val,by simp⟩

lemma zpow_fixed {g : O k} {v : U k} (h : g v = v) (j : ℤ) : (g ^ j) v = v := by
  induction j using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ i ih =>
    rw [zpow_add,zpow_one,LinearIsometryEquiv.coe_mul,comp_apply,h,ih]
  | pred i ih =>
    rw [zpow_sub,zpow_one,LinearIsometryEquiv.coe_mul,comp_apply,LinearIsometryEquiv.coe_inv,
      g.symm_apply_eq.mpr h.symm,ih]

namespace Axis
variable {n : ℕ} (a : Axis (n+2))

theorem compare (d : UnitCube (n+2) ≃ₜ Ball (n+2))
    (hd : ∀ t, (d t).val ∈ P202.Cellular.Sphere (n+2) ↔ t ∈ CubeBoundary (n+2))
    (f : CubeMap (n+2) a.v) :
    ∃ (j : ℤ) (g : CubeMap (n+2) a.v), cubeClass f = cubeClass g ∧
      ∀ z, (g.val z).val = (a.lift (d 0).val (d z) ^ j) a.v.val := by
  let R := a.lift (d 0).val
  have h0 : (d 0).val ∈ P202.Cellular.Sphere (n+2) := (hd 0).mpr ⟨0,.inl rfl⟩
  have hR (z) (hz : z ∈ CubeBoundary (n+2)) : R (d z) a.v.val = a.v.val :=
    (a.lift_column _ _).trans (congrArg Subtype.val ((a.rim _).mpr ((hd z).mpr hz)))
  let A : C(UnitCube (n+2) × S (n+2), S (n+2)) :=
    ⟨fun q => onSphere (R (d q.1)) q.2, ((a.continuous_lift _).eval
      (d.continuous.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have ha (z) (hz : z ∈ CubeBoundary (n+2)) : A (z,a.v) = a.v := Subtype.ext (hR z hz)
  have start (y) : A (0,y) = y := by
    apply Subtype.ext
    change ref (a.normal (d 0)) (ref (a.L (d 0).val) y.val) = y.val
    rw [a.normal_bd _ h0]
    exact reflection_reflection _ _
  let q := applyCube A ha GenLoop.const
  have eq (z) : q.val z = a.column (d z) := Subtype.ext (a.lift_column _ _)
  have sur : Surjective q.val := by
    intro y
    by_cases h : y = a.v
    · exact ⟨0,(q.property 0 ⟨0,.inl rfl⟩).trans h.symm⟩
    obtain ⟨z,rfl⟩ := a.surj_off y h
    exact ⟨d.symm z,(eq _).trans (congrArg a.column (d.apply_symm_apply _))⟩
  have pres : C2_6.Spec.presentation q := by
    refine ⟨.of_surjective_continuous sur q.val.continuous,fun z => ?_,?_⟩
    · rw [eq,a.rim,hd]
    intro z w e
    rw [eq,eq] at e
    rw [eq]
    exact (a.fiber (d z) (d w) e).imp_left (fun h => d.injective h)
  let Q (j : ℤ) : CubeMap (n+2) a.v :=
    ⟨⟨fun z => onSphere (R (d z) ^ j) a.v,
      (((a.continuous_lift _).pow j).eval d.continuous
        (continuous_const (y := a.v.val))).subtype_mk _⟩,
      fun z hz => Subtype.ext (zpow_fixed (hR z hz) j)⟩
  have step (j : ℤ) : cubeClass (Q (j+1)) = cubeClass (Q j) * cubeClass q := by
    have e : Q (j+1) = applyCube A ha (Q j) := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      change (R (d z) ^ (j+1)) a.v.val = R (d z) ((R (d z) ^ j) a.v.val)
      rw [add_comm j,zpow_add,zpow_one,LinearIsometryEquiv.coe_mul]; rfl
    rw [e]
    exact action_shift A ha start _
  obtain ⟨_,D,one,_⟩ := (C2_6.degree n a.v).2 q pres
  let degree (x : CubeMap (n+2) a.v) := D (Additive.ofMul (cubeClass x))
  have add (j : ℤ) : degree (Q (j+1)) = degree (Q j) + 1 := by
    unfold degree
    rw [step,ofMul_mul,map_add,one]
  have all (j : ℤ) : degree (Q j) = j := by
    induction j using Int.induction_on with
    | zero =>
      have e : Q 0 = GenLoop.const := by
        apply Subtype.ext
        apply ContinuousMap.ext
        intro z
        apply Subtype.ext
        change (R (d z) ^ (0 : ℤ)) a.v.val = a.v.val
        rw [zpow_zero]; rfl
      rw [e]
      exact map_zero D
    | succ i ih => rw [add,ih]
    | pred i ih =>
      have h := add (-↑i-1)
      rw [sub_add_cancel,ih] at h
      omega
  exact ⟨degree f,Q (degree f),congrArg Additive.toMul (D.injective (all (degree f)).symm),
    fun _ => rfl⟩
end Axis

open Columns JointTopology.Bundles.Stages
open private move positive from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange

lemma Moving.asOrth {X : Type} [TopologicalSpace X] {f : X → O k} (h : Moving f) :
    Continuous (show X → Orth k from f) := by
  apply continuous_induced_rng.mpr
  apply continuous_clm_apply.mpr
  intro w
  exact h.eval continuous_id continuous_const

lemma Moving.ofOrth {X : Type} [TopologicalSpace X] {f : X → Orth k}
    (h : Continuous f) : Moving (fun x => iso (f x)) :=
  ((show Continuous (op ∘ f) from continuous_induced_rng.mp h).comp continuous_fst).clm_apply
    continuous_snd

lemma Axis.exists_axis (k : ℕ) : Nonempty (Axis k) := by
  let v : S k := ⟨EuclideanSpace.single 0 1,by simp⟩
  let W := (ℝ ∙ v.val)ᗮ
  have e : Module.finrank ℝ W = k := by
    have hr := (ℝ ∙ v.val).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (by simp : ‖v.val‖ ≠ 0)),
      finrank_euclideanSpace_fin] at hr
    unfold W
    omega
  let f := ((stdOrthonormalBasis ℝ W).reindex (finCongr e)).repr.symm
  refine ⟨v,W.subtypeₗᵢ.comp f.toLinearIsometry,fun y =>
    mem_orthogonal_singleton_iff_inner_left.mp (f y).property,?_⟩
  intro w hw
  obtain ⟨y,hy⟩ := f.surjective ⟨w,mem_orthogonal_singleton_iff_inner_left.mpr hw⟩
  exact ⟨y,congrArg Subtype.val hy⟩

def bd (k : ℕ) := P202.Cellular.boundaryInclusion k

lemma Moving.reduce {m : ℕ} (a : Axis k) (G : Ball m → O (k+1)) (cg : Moving G)
    (d : UnitCube m ≃ₜ Ball m)
    (hd : ∀ t, (d t).val ∈ P202.Cellular.Sphere m ↔ t ∈ CubeBoundary m)
    (null : (⟨fun t => onSphere (G (d t)) a.v,
      (cg.eval d.continuous (continuous_const (y := a.v.val))).subtype_mk _⟩ :
      C(UnitCube m,S k)).HomotopicRel (ContinuousMap.const _ a.v) (CubeBoundary m)) :
    ∃ F : Ball m → O k, Moving F ∧
      ∀ x w, a.L (F (bd m x) w) = G (bd m x) (a.L w) := by
  obtain ⟨H⟩ := null
  let unit : C(S k,V ℝ (k+1) 1) :=
    ⟨fun y => ⟨fun _ => y.val,⟨fun _ => norm_eq_of_mem_sphere y,
      fun i j h => (h (Subsingleton.elim i j)).elim⟩⟩,
      (continuous_pi fun _ => continuous_subtype_val).subtype_mk _⟩
  obtain ⟨T,_,rel,last⟩ := move ⟨H.compContinuousMap unit⟩
  let B (z : Ball m) : O (k+1) := iso (T (1,d.symm z)) * G z
  have cB : Moving B := (Moving.ofOrth (T.continuous.comp
    (continuous_const.prodMk d.symm.continuous))).mul cg
  have e (z : Ball m) : B z a.v.val = a.v.val := by
    have e := last (d.symm z) 0
    change iso (T (1,d.symm z)) (G (d (d.symm z)) a.v.val) = a.v.val at e
    rw [d.apply_symm_apply] at e
    exact e
  have stable (z : Ball m) (y) : ∃ w, a.L w = B z (a.L y) := by
    apply a.full
    exact (congrArg (fun v => ⟪B z (a.L y),v⟫_ℝ) (e z).symm).trans
      (((B z).inner_map_map _ _).trans (a.perp y))
  obtain ⟨F,cF,hF⟩ := cB.restrict a.L stable
  refine ⟨F,cF,fun x w => (hF _ _).trans (rel _ _ ?_ _)⟩
  rw [← hd,d.apply_symm_apply]
  exact x.property


lemma commute_power {l : ℕ} (L : U k →ₗᵢ[ℝ] U l) (A : O k) (B : O l)
    (h : ∀ w, B (L w) = L (A w)) (j : ℤ) (w : U k) :
    (B ^ j) (L w) = L ((A ^ j) w) := by
  induction j using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero]; rfl
  | succ i ih =>
    rw [add_comm (i : ℤ),zpow_add,zpow_add,zpow_one,zpow_one,
      LinearIsometryEquiv.coe_mul,LinearIsometryEquiv.coe_mul,comp_apply,comp_apply,ih,h]
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm (-↑i : ℤ),zpow_add,zpow_add,zpow_neg_one,zpow_neg_one,
      LinearIsometryEquiv.coe_mul,LinearIsometryEquiv.coe_mul,comp_apply,comp_apply,ih,
      LinearIsometryEquiv.coe_inv,LinearIsometryEquiv.coe_inv]
    exact B.symm_apply_eq.mpr (by rw [h,A.apply_symm_apply])

open EvenFrameSpec (tau)
variable {n : ℕ}

/-- The last unstable cancellation. A transition on the equator which
extends after one stabilization differs from a tangent power by the
boundary of a disk of orthogonal maps. -/
theorem last_stage (a : Axis (n+2)) (u : S (n+1) → O (n+2))
    (G : Ball (n+2) → O (n+2+1)) (cg : Moving G)
    (fix : ∀ x, G (bd _ x) a.v.val = a.v.val)
    (rim : ∀ x w, G (bd _ x) (a.L w) = a.L (u x w)) :
    ∃ (p : S (n+1)) (j : ℤ) (F : Ball (n+2) → O (n+2)),
      Moving F ∧ ∀ x, (tau p x ^ j) * F (bd _ x) = u x := by
  obtain ⟨d,hd⟩ := HCubeSphere.disk (n+2)
  let p : S (n+1) := ⟨(d 0).val,(hd 0).mpr ⟨0,.inl rfl⟩⟩
  let f : CubeMap (n+2) a.v :=
    ⟨⟨fun z => onSphere (G (d z)) a.v,(cg.eval d.continuous
      (continuous_const (y := a.v.val))).subtype_mk _⟩,
      fun z hz => Subtype.ext (fix ⟨(d z).val,(hd z).mpr hz⟩)⟩
  obtain ⟨j,g,eq,hg⟩ := a.compare d hd f
  obtain ⟨H⟩ := (C1_1.representatives.2 _ _ _ f g).mp eq
  let R (z : Ball (n+2)) := a.lift p.val z ^ j
  have cR : Moving R := (a.continuous_lift _).pow _
  have c : Moving (fun z => (R z)⁻¹ * G z) := cR.inv.mul cg
  obtain ⟨F,cF,hF⟩ := Moving.reduce a _ c d hd
    ⟨{ toFun := fun z => onSphere ((R (d z.2))⁻¹) (H z)
       continuous_toFun := (cR.inv.eval (d.continuous.comp continuous_snd)
         (continuous_subtype_val.comp H.continuous)).subtype_mk _
       map_zero_left := fun z => by rw [H.apply_zero]; rfl
       map_one_left := fun z => by
         rw [H.apply_one]
         exact Subtype.ext ((R (d z)).symm_apply_eq.mpr (hg z))
       prop' := fun t z hz => by
         simp only [ContinuousMap.coe_mk,H.eq_fst t hz]; rfl }⟩
  refine ⟨p,j,F,cF,?_⟩
  intro x
  have intertwine (w) : a.lift p.val (bd _ x) (a.L w) = a.L (tau p x w) := by
    change ref (a.normal (bd _ x)) (ref (a.L p.val) (a.L w)) = _
    rw [a.normal_bd (bd (n+2) x) x.property,a.ref_map,a.ref_map]; rfl
  apply LinearIsometryEquiv.ext
  intro w
  apply a.L.injective
  change a.L ((tau p x ^ j) (F (bd _ x) w)) = _
  rw [← commute_power _ _ _ intertwine,hF]
  change R (bd _ x) ((R (bd _ x)).symm (G (bd _ x) (a.L w))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,rim]

end IndexGeometry.TOP08.EvenFrame.Kernel

open Filter
open scoped unitInterval Topology InnerProductSpace
open P202Specs.Topology JointTopology.Homotopy Set Function Submodule
namespace IndexGeometry.TOP08.EvenFrame.Kernel
open Columns JointTopology.Bundles.Stages InnerProductSpace
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {k n r N : ℕ}

lemma gs_segment (F : U k ≃ₗ[ℝ] U k) (G : O k)
    (hG : ∀ i, G (EuclideanSpace.basisFun (Fin k) ℝ i) =
      gramSchmidtNormed ℝ (fun j => F (EuclideanSpace.basisFun (Fin k) ℝ j)) i)
    (t : I) :
    Injective ((1-t.val) • F.toLinearMap + t.val • G.toLinearMap : U k →ₗ[ℝ] U k) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let v := fun j => F (b j)
  let w := gramSchmidt ℝ v
  let L := (1-t.val) • F.toLinearMap + t.val • G.toLinearMap
  let W := LinearMap.range L
  have ind : LinearIndependent ℝ v :=
    b.orthonormal.linearIndependent.map' F.toLinearMap
      (LinearMap.ker_eq_bot.mpr F.injective)
  have hw (i) : w i ∈ W := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have a : 0 < ‖w i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i ind)
      have e : v i - w i ∈ W := by
        rw [sub_eq_iff_eq_add'.mpr (gramSchmidt_def'' ℝ v i)]
        exact W.sum_mem fun j hj => W.smul_mem _ (ih j (Finset.mem_Iio.mp hj))
      have d : 0 < 1-t.val + t.val * ‖w i‖⁻¹ := by
        rcases t.property.1.eq_or_lt with h|h
        · rw [← h]; norm_num
        exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (by positivity)
      apply (W.smul_mem_iff d.ne').mp
      have g : G (b i) = ‖w i‖⁻¹ • w i := by
        simpa only [gramSchmidtNormed,RCLike.ofReal_real_eq_id,id_eq] using hG i
      have m : (1-t.val) • v i + t.val • G (b i) ∈ W := ⟨b i,rfl⟩
      rw [g] at m
      convert W.sub_mem m (W.smul_mem (1-t.val) e) using 1
      module
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  change y ∈ W
  obtain ⟨x,rfl⟩ := F.surjective y
  rw [← b.sum_repr x,map_sum]
  apply W.sum_mem
  intro i _
  rw [map_smul]
  apply W.smul_mem
  change v i ∈ W
  rw [gramSchmidt_def'' ℝ v i]
  exact W.add_mem (hw i) (W.sum_mem fun j _ => W.smul_mem _ (hw j))

lemma orthogonalizePath {X : Type} [TopologicalSpace X] (F : X → U k ≃ₗ[ℝ] U k)
    (cf : ∀ v, Continuous (fun x => F x v)) :
    ∃ G : X → O k, Moving G ∧
      (∀ x (t : I), Injective ((1-t.val) • (F x).toLinearMap + t.val • (G x).toLinearMap :
        U k →ₗ[ℝ] U k)) ∧ ∀ x, (∀ w, ‖F x w‖ = ‖w‖) → ∀ w, G x w = F x w := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let v (x : X) (i) := F x (b i)
  have ind (x) : LinearIndependent ℝ (v x) :=
    b.orthonormal.linearIndependent.map' (F x).toLinearMap
      (LinearMap.ker_eq_bot.mpr (F x).injective)
  have co (i) : Continuous (fun x => gramSchmidt ℝ (v x) i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      simp_rw [show ∀ x, gramSchmidt ℝ (v x) i = _ from
        fun x => eq_sub_of_add_eq (gramSchmidt_def'' ℝ (v x) i).symm]
      apply (cf (b i)).sub
      apply continuous_finsetSum
      intro j hj
      have d := ih j (Finset.mem_Iio.mp hj)
      exact ((d.inner (𝕜 := ℝ) (cf (b i))).div
        ((RCLike.continuous_ofReal.comp d.norm).pow 2)
          (fun x => pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr
            (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (ind x)))))).smul d
  have e : Module.finrank ℝ (U k) = Fintype.card (Fin k) := by simp [U]
  let B (x) := gramSchmidtOrthonormalBasis e (v x)
  have cB (i) : Continuous (fun x => B x i) := by
    have h (x) : B x i = gramSchmidtNormed ℝ (v x) i :=
      gramSchmidtOrthonormalBasis_apply e (norm_ne_zero_iff.mp
        (by rw [gramSchmidtNormed_unit_length i (ind x)]; norm_num))
    simp_rw [h]
    simp only [gramSchmidtNormed,RCLike.ofReal_real_eq_id,id_eq]
    exact ((co i).norm.inv₀ fun x => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (ind x))).smul (co i)
  refine ⟨fun x => b.equiv (B x) (Equiv.refl _),?_,?_,?_⟩
  · unfold Moving
    simp only [OrthonormalBasis.equiv_apply,Equiv.refl_apply]
    apply continuous_finsetSum
    intro i _
    exact (show Continuous (fun p : X × U k => b.repr p.2 i) by fun_prop).smul
      ((cB i).comp continuous_fst)
  · intro x
    apply gs_segment
    intro i
    rw [OrthonormalBasis.equiv_apply_basis,Equiv.refl_apply]
    exact gramSchmidtOrthonormalBasis_apply e (norm_ne_zero_iff.mp
      (by rw [gramSchmidtNormed_unit_length i (ind x)]; norm_num))
  intro x hx w
  let T : O k := { toLinearEquiv := F x, norm_map' := hx }
  have o : Orthonormal ℝ (v x) := b.orthonormal.comp_linearIsometry T.toLinearIsometry
  have h (i) : B x i = F x (b i) := by
    unfold B
    rw [gramSchmidtOrthonormalBasis_apply_of_orthogonal e o.2
      (norm_ne_zero_iff.mp (by rw [o.1 i]; norm_num)),o.1 i]
    simp [v]
  rw [OrthonormalBasis.equiv_apply]
  simp only [Equiv.refl_apply,h,← map_smul,← map_sum,b.sum_repr]

set_option synthInstance.maxHeartbeats 100000
def cone (n : ℕ) : C(I × S n,Ball (n+1)) :=
  ⟨fun q => ⟨q.1.val • q.2.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,norm_eq_of_mem_sphere,
      mul_one,Real.norm_eq_abs,abs_of_nonneg q.1.property.1]
    exact q.1.property.2⟩,by
      have t : Continuous (fun z : I × S n => z.1.val) := continuous_subtype_val.comp continuous_fst
      have w : Continuous (fun z : I × S n => z.2.val) := continuous_subtype_val.comp continuous_snd
      exact (t.smul w).subtype_mk _⟩

theorem fill (G : I × S n → O N) (cg : Moving G)
    (center : ∀ x w, G (1,x) w = w) :
    ∃ g : Ball (n+1) → O N, Moving g ∧ ∀ x, g (bd _ x) = G (0,x) := by
  have : CompactSpace (S n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have sur : Surjective (cone n) := by
    intro z
    by_cases h : z.val = 0
    · exact ⟨(0,⟨EuclideanSpace.single 0 1,by simp⟩),Subtype.ext (by
        change (0 : I).val • _ = z.val; simp [h])⟩
    have hp := norm_pos_iff.mpr h
    let t : I := ⟨‖z.val‖,hp.le,by
      simpa only [Metric.mem_closedBall,dist_zero_right] using z.property⟩
    exact ⟨(t,⟨‖z.val‖⁻¹ • z.val,by simp [norm_smul,h]⟩),
      Subtype.ext (smul_inv_smul₀ hp.ne' z.val)⟩
  have hq : Topology.IsQuotientMap (cone n) :=
    .of_surjective_continuous sur (cone n).continuous
  let g : C(I × S n, Orth N) := ⟨fun z => G (σ z.1,z.2),
    cg.asOrth.comp (by fun_prop : Continuous fun z : I × S n => (σ z.1,z.2))⟩
  have hg : FactorsThrough g (cone n) := by
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    have e : s.val • x.val = t.val • y.val := congrArg Subtype.val h
    have eq := congrArg norm e
    simp only [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,
      abs_of_nonneg s.property.1,abs_of_nonneg t.property.1] at eq
    obtain rfl : s = t := Subtype.ext eq
    by_cases hz : s.val = 0
    · obtain rfl : s = 0 := Subtype.ext hz
      change G (σ 0,x) = G (σ 0,y)
      rw [unitInterval.symm_zero]
      exact LinearIsometryEquiv.ext fun w => (center x w).trans (center y w).symm
    obtain rfl : x = y := Subtype.ext (smul_right_injective _ hz e)
    rfl
  refine ⟨fun z => iso (hq.lift g hg z),Moving.ofOrth (hq.lift g hg).continuous,?_⟩
  intro x
  have e : bd _ x = cone n (1,x) := Subtype.ext (by simp [cone,bd,P202.Cellular.boundaryInclusion])
  rw [e]
  change iso (((hq.lift g hg).comp (cone n)) (1,x)) = _
  rw [hq.lift_comp]
  change G (σ 1,x) = _
  rw [unitInterval.symm_one]

/-- Put the given stabilization in any isometric copy of the original
space. One spare axis is added even when the input already extends. -/
theorem extend_block (u : C(P202Specs.SpheresDisks.sphere n, GroupSpace (n+1) true))
    (st : EvenFrameSpec.StablyNull u) :
    ∃ r : ℕ, ∀ (N : ℕ), N = n+2+r → ∀ L : U (n+1) →ₗᵢ[ℝ] U N,
      ∃ F : Ball (n+1) → O N, Moving F ∧
        (∀ x w, F (bd _ x) (L w) = L (iso (u x).val w)) ∧
        ∀ x w, (∀ y, ⟪L y,w⟫_ℝ = 0) → F (bd _ x) w = w := by
  obtain ⟨r,H,cH,h0,h1⟩ := st
  refine ⟨r,?_⟩
  intro N hN L
  let P := LinearMap.range L.toLinearMap
  have rank : Module.finrank ℝ (U r × ℝ) = Module.finrank ℝ Pᗮ := by
    have e := P.finrank_add_finrank_orthogonal
    have dim : Module.finrank ℝ P = n+1 := L.equivRange.toLinearEquiv.finrank_eq.symm.trans
      finrank_euclideanSpace_fin
    rw [dim,finrank_euclideanSpace_fin] at e
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
    omega
  let C := LinearEquiv.ofFinrankEq (R := ℝ) (U r × ℝ) Pᗮ rank
  let E : ((U (n+1) × U r) × ℝ) ≃ₗ[ℝ] U N :=
    (LinearEquiv.prodAssoc ℝ _ _ _).trans
      ((L.equivRange.toLinearEquiv.prodCongr C).trans (P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal))
  have form (v : U (n+1)) (w : U r) (t : ℝ) :
      E ((v,w),t) = L v + (C (w,t)).val := rfl
  have sqE (v : U (n+1)) (w : U r) (t : ℝ) :
      ‖E ((v,w),t)‖^2 = ‖v‖^2 + ‖(C (w,t)).val‖^2 := by
    rw [form]
    have inn : ⟪L v,(C (w,t)).val⟫_ℝ = 0 := (C (w,t)).property _ ⟨v,rfl⟩
    simpa only [← sq,LinearIsometry.norm_map] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ inn
  let A (q : I × S n) :=
    E.symm.trans (((H q).prodCongr (LinearEquiv.refl ℝ ℝ)).trans E)
  have formula (q : I × S n) (w : (U (n+1) × U r) × ℝ) :
      A q (E w) = E (H q w.1,w.2) := by simp [A]
  have ca (w) : Continuous (fun q => A q w) := by
    obtain ⟨z,rfl⟩ := E.surjective w
    simp_rw [formula]
    exact E.toContinuousLinearEquiv.continuous.comp
      ((cH.comp (continuous_id.prodMk (continuous_const (y := z.1)))).prodMk continuous_const)
  obtain ⟨G,cG,_,hG⟩ := orthogonalizePath A ca
  have endA (x w) : A (1,x) w = w := by
    obtain ⟨z,rfl⟩ := E.surjective w
    rw [formula,h1]
  have startA (x w) : ‖A (0,x) w‖ = ‖w‖ := by
    obtain ⟨⟨⟨v,b⟩,t⟩,rfl⟩ := E.surjective w
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [formula,h0,sqE,sqE,LinearIsometryEquiv.norm_map]
  obtain ⟨F,cF,eq⟩ := fill G cG (fun x w =>
    (hG _ (fun y => by rw [endA]) w).trans (endA x w))
  refine ⟨F,cF,?_,?_⟩
  · intro x w
    have first (w) : E ((w,0),0) = L w := by
      rw [form,show C (0,0) = 0 from map_zero C]; simp
    rw [eq,hG _ (startA x),← first,formula,h0,first]
  intro x w hw
  have mem : w ∈ Pᗮ := by
    rintro _ ⟨v,rfl⟩
    exact hw v
  obtain ⟨⟨z,t⟩,e⟩ := C.surjective ⟨w,mem⟩
  have h : E ((0,z),t) = w := by rw [form,map_zero,zero_add,e]
  rw [eq,hG _ (startA x),← h,formula,h0,map_zero]

open private move from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange

theorem one_axis (u : C(P202Specs.SpheresDisks.sphere n, GroupSpace (n+1) true))
    (st : EvenFrameSpec.StablyNull u) (a : Axis (n+1)) :
    ∃ G : Ball (n+1) → O (n+2), Moving G ∧
      (∀ x, G (bd _ x) a.v.val = a.v.val) ∧
      ∀ x w, G (bd _ x) (a.L w) = a.L (iso (u x).val w) := by
  obtain ⟨r,ext⟩ := extend_block u st
  let N := n+2+r
  have conn := prove_stiefel N r (by unfold N; omega)
  obtain ⟨v⟩ := conn.1
  obtain ⟨W,hW,⟨j⟩⟩ := perpendicularCoordinates v
  have e : N-r = n+2 := by unfold N; omega
  let i : U (n+2) ≃ₗᵢ[ℝ] W := (show U (n+2) ≃ₗᵢ[ℝ] U (N-r) by rw [e]; exact LinearIsometryEquiv.refl ℝ _).trans j.symm
  let L := W.subtypeₗᵢ.comp i.toLinearIsometry
  have mem (w) : L w ∈ perp v := by rw [← hW]; exact (i w).property
  obtain ⟨F,cF,rim,fix⟩ := ext N rfl (L.comp a.L)
  obtain ⟨d,hd⟩ := HCubeSphere.disk (n+1)
  let b : C(UnitCube (n+1), V ℝ N r) :=
    ⟨fun z => ⟨fun m => F (d z) (v.val m),
      v.property.comp_linearIsometry (F (d z)).toLinearIsometry⟩,
      (continuous_pi fun m => cF.eval d.continuous (continuous_const (y := v.val m))).subtype_mk _⟩
  have hb (z) (hz : z ∈ CubeBoundary (n+1)) : b z = v := by
    apply Subtype.ext
    funext m
    exact fix ⟨(d z).val,(hd z).mpr hz⟩ _ (fun y =>
      (real_inner_comm _ _).trans (mem (a.L y) m))
  let q : CubeMap (n+1) v := ⟨b,hb⟩
  have null : b.HomotopicRel (ContinuousMap.const _ v) (CubeBoundary (n+1)) :=
    (P202.Topology.higherClassEquality _ _ _ q GenLoop.const).mp
      ((conn.2.2 n (by omega) v).elim _ _)
  obtain ⟨T,_,rel,last⟩ := move null
  let B (z : Ball (n+1)) : O N := iso (T (1,d.symm z)) * F z
  have cB : Moving B := (Moving.ofOrth (T.continuous.comp
    (continuous_const.prodMk d.symm.continuous))).mul cF
  have fixes (z : Ball (n+1)) (m) : B z (v.val m) = v.val m := by
    have h := last (d.symm z) m
    change iso (T (1,d.symm z)) (F (d (d.symm z)) (v.val m)) = v.val m at h
    rw [d.apply_symm_apply] at h
    exact h
  have stable (z : Ball (n+1)) (w) : ∃ y, L y = B z (L w) := by
    have hw : B z (L w) ∈ W := by
      change _ ∈ (W : Set (U N))
      rw [hW]
      intro m
      rw [← fixes z m,LinearIsometryEquiv.inner_map_map]
      exact mem w m
    obtain ⟨y,hy⟩ := i.surjective ⟨_,hw⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  obtain ⟨G,cG,hG⟩ := cB.restrict L stable
  have bdG (x w) : L (G (bd _ x) w) = F (bd _ x) (L w) := by
    refine (hG _ _).trans (rel _ _ ?_ _)
    rw [← hd,d.apply_symm_apply]
    exact x.property
  refine ⟨G,cG,fun x => L.injective ((bdG x _).trans (fix x _ ?_)),
    fun x w => L.injective ((bdG x _).trans (rim x w))⟩
  intro y
  exact (L.inner_map_map (a.L y) a.v.val).trans (a.perp y)

end IndexGeometry.TOP08.EvenFrame.Kernel

open scoped unitInterval Topology InnerProductSpace
open P202Specs.Topology JointTopology.Homotopy Set Function Submodule
namespace IndexGeometry.TOP08.EvenFrame.Kernel
open Columns
open EvenFrameSpec (tau)
open private positive from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

open private EvenNormalTransition.path_identity from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.EvenNormalTransition

lemma path_identity (hn : 0 < n) (p : S n) (A : O (n+1)) (hp : 0 < (op A).det) :
    ∃ P : I → O (n+1), Moving P ∧ P 0 = A ∧ P 1 = 1 :=
  EvenNormalTransition.path_identity hn p A hp

lemma homotopy_from_motion {X : Type} [TopologicalSpace X]
    (u : C(X, GroupSpace (n+1) true)) (F : I × X → O (n+1)) (c : Moving F)
    (h : ∀ x, F (0,x) = iso (u x).val) :
    ∃ b : C(X, GroupSpace (n+1) true), (∀ x, iso (b x).val = F (1,x)) ∧ u.Homotopic b := by
  let G : C(I × X,GroupSpace (n+1) true) :=
    ⟨fun z => ⟨F z,fun _ => positive (fun t => F (t,z.2))
      (c.asOrth.comp (continuous_id.prodMk continuous_const))
      (by rw [h]; exact (u z.2).property rfl) z.1⟩,c.asOrth.subtype_mk _⟩
  exact ⟨⟨fun x => G (1,x),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun _ => rfl,⟨{toFun := G, continuous_toFun := G.continuous,
                    map_zero_left := fun x => Subtype.ext (h x),map_one_left := fun _ => rfl}⟩⟩

theorem kernel (hn : 0 < n) (p : S n)
    (u : C(P202Specs.SpheresDisks.sphere n, GroupSpace (n+1) true))
    (st : EvenFrameSpec.StablyNull u) :
    ∃ (j : ℤ) (b : C(S n,GroupSpace (n+1) true)),
      (∀ x, iso (b x).val = tau p x ^ j) ∧ u.Homotopic b := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a⟩ := Axis.exists_axis (n+2)
    obtain ⟨G,cG,fix,rim⟩ := one_axis u st a
    obtain ⟨q,j,F,cF,e⟩ := last_stage a (fun x => iso (u x).val) G cG fix rim
    have eq : F (bd _ q) = iso (u q).val := by
      have h := e q
      have id : tau q q = 1 := reflection_mul_reflection _
      simpa only [id,one_zpow,one_mul] using h
    obtain ⟨P,cP,p0,p1⟩ := path_identity hn q _ ((u q).property rfl)
    obtain ⟨_,_,conn⟩ := HSphereConn.sphere (n+1) hn
    let : PathConnectedSpace (S (n+1)) := conn.2.1 hn
    obtain ⟨Q⟩ := PathConnectedSpace.joined q p
    let Y := I × S (n+1)
    let D (z : Y) : Ball (n+2) :=
      ⟨(1-z.1.val) • z.2.val + z.1.val • q.val,
        convex_closedBall (0 : U (n+2)) 1
          (Metric.sphere_subset_closedBall z.2.property)
          (Metric.sphere_subset_closedBall q.property)
          (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)⟩
    have cD : Continuous D := by
      have t : Continuous (fun z : Y => z.1.val) := continuous_subtype_val.comp continuous_fst
      have w : Continuous (fun z : Y => z.2.val) := continuous_subtype_val.comp continuous_snd
      exact (((continuous_const.sub t).smul w).add (t.smul continuous_const)).subtype_mk _
    have d0 (x) : D (0,x) = bd _ x := Subtype.ext (by simp [D,bd,P202.Cellular.boundaryInclusion])
    have d1 (x) : D (1,x) = bd _ q := Subtype.ext (by simp [D,bd,P202.Cellular.boundaryInclusion])
    let M (z : Y) := (tau (Q z.1) z.2 ^ j) * F (D z)
    have cM : Moving M := by
      have l : Moving (fun z : Y => ref z.2.val) :=
        ref_cont (continuous_subtype_val.comp continuous_snd) (fun _ => norm_eq_of_mem_sphere _)
      have r : Moving (fun z : Y => ref (Q z.1).val) :=
        ref_cont (continuous_subtype_val.comp (Q.continuous.comp continuous_fst))
          (fun _ => norm_eq_of_mem_sphere _)
      exact ((l.mul r).pow j).mul
        (g := fun z => F (D z)) (cF.eval (cD.comp continuous_fst) continuous_snd)
    obtain ⟨b,hb,h⟩ := homotopy_from_motion u M cM
      (fun x => by unfold M; rw [d0,Q.source]; exact e x)
    let N (z : Y) := (tau p z.2 ^ j) * P z.1
    have cN : Moving N := by
      have l : Moving (fun z : Y => ref z.2.val) :=
        ref_cont (continuous_subtype_val.comp continuous_snd) (fun _ => norm_eq_of_mem_sphere _)
      have r : Moving (fun _ : Y => ref p.val) :=
        ref_cont continuous_const (fun _ => norm_eq_of_mem_sphere _)
      exact ((l.mul r).pow j).mul
        (g := fun z : Y => P z.1) (cP.eval (show Continuous (fun z : Y × U (n+2) => z.1.1) from continuous_fst.fst) continuous_snd)
    obtain ⟨b',hb',h'⟩ := homotopy_from_motion b N cN
      (fun x => by rw [hb]; unfold M N; rw [d1,Q.target,p0,eq]; rfl)
    refine ⟨j,b',fun x => ?_,h.trans h'⟩
    rw [hb']
    unfold N
    rw [p1,mul_one]

end IndexGeometry.TOP08.EvenFrame.Kernel

namespace IndexGeometry.TOP08.EvenFrame

theorem clutching : EvenFrameSpec.clutching := by
  apply clutching_of_kernel
  intro n hn _ p u h
  exact Kernel.kernel (by omega) p u h

end IndexGeometry.TOP08.EvenFrame
open scoped unitInterval Topology InnerProductSpace
open Filter Set Function P202Specs.Topology JointTopology.Homotopy
namespace IndexGeometry.TOP08.EvenFrame.Adjustment
open Columns IndexGeometry.TOP08.EvenFrame.Kernel JointTopology.Bundles.Stages
open private move positive from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
variable {k n N : ℕ}

def carry (A : O N) (v : V ℝ N k) : V ℝ N k :=
  ⟨fun i => A (v.val i),v.property.comp_linearIsometry A.toLinearIsometry⟩

lemma carry_cont {X : Type} [TopologicalSpace X] {F : X → O N} (cf : Moving F)
    {v : X → V ℝ N k} (cv : Continuous v) : Continuous fun x => carry (F x) (v x) :=
  (continuous_pi fun i => cf.eval continuous_id
    ((continuous_apply i).comp (continuous_subtype_val.comp cv))).subtype_mk _

lemma carry_one (v : V ℝ N k) : carry 1 v = v := rfl

lemma carry_mul (A B : O N) (v : V ℝ N k) :
    carry (A * B) v = carry A (carry B v) := rfl

lemma carry_drop (A : O N) (v : V ℝ N (k+1)) :
    drop (carry A v) = carry A (drop v) := rfl

def fixed (F : UnitCube k → O N) : Prop := ∀ z ∈ CubeBoundary k, F z = 1

lemma critical_last (he : Even (n+2)) (hN : N = 2*(n+2))
    (v : V ℝ N (n+1+1)) (F : UnitCube (n+2) → O N) (cf : Moving F)
    (fr : fixed F) (hd : ∀ z, carry (F z) (drop v) = drop v) :
    (⟨fun z => carry (F z) v,carry_cont cf continuous_const⟩ :
      C(UnitCube (n+2),V ℝ N (n+2))).HomotopicRel (ContinuousMap.const _ v)
        (CubeBoundary (n+2)) := by
  obtain ⟨W,hW,⟨j⟩⟩ := perpendicularCoordinates (drop v)
  have e : N-(n+1) = n+2+1 := by omega
  let i : U (n+2+1) ≃ₗᵢ[ℝ] W := (show U (n+2+1) ≃ₗᵢ[ℝ] U (N-(n+1)) by
    rw [e]; exact LinearIsometryEquiv.refl ℝ _).trans j.symm
  let L := W.subtypeₗᵢ.comp i.toLinearIsometry
  have mem (w) : L w ∈ perp (drop v) := by rw [← hW]; exact (i w).property
  have full (w) (h : w ∈ perp (drop v)) : ∃ y, L y = w := by
    rw [← hW] at h
    obtain ⟨y,hy⟩ := i.surjective ⟨w,h⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  have stable (z w) : ∃ y, L y = F z (L w) := by
    apply full
    intro m
    have hm : F z ((drop v).val m) = (drop v).val m :=
      congrFun (congrArg Subtype.val (hd z)) m
    rw [← hm,LinearIsometryEquiv.inner_map_map]
    exact mem w m
  obtain ⟨B,cB,hB⟩ := cf.restrict L stable
  have fb (z) (hz : z ∈ CubeBoundary (n+2)) : B z = 1 := by
    apply LinearIsometryEquiv.ext
    intro y
    apply L.injective
    rw [hB,fr z hz]
    rfl
  have det1 : 0 < (op (1 : O (n+2+1))).det := by
    change 0 < LinearMap.det (LinearMap.id : U (n+2+1) →ₗ[ℝ] U (n+2+1))
    simp
  have pos (z) : 0 < (op (B z)).det := by
    let p : Path (0 : UnitCube (n+2)) z := ⟨⟨fun t i => t * z i,by fun_prop⟩, by ext; simp, by ext; simp⟩
    have h := positive (fun t => B (p t)) (cB.asOrth.comp p.continuous)
      (by rw [p.source,fb 0 ⟨0,.inl rfl⟩]; exact det1) 1
    rwa [p.target] at h
  obtain ⟨b,hb⟩ := full _ (last_mem v).2
  let w : S (n+2) := ⟨b,by rw [Metric.mem_sphere,dist_zero_right,← L.norm_map b,hb]; exact (last_mem v).1⟩
  let y : Fix true (asFrame _ w) := ⟨⟨(1 : O (n+2+1)),fun _ => det1⟩,rfl⟩
  let g : CubeMap (n+2) y.val :=
    ⟨⟨fun z => ⟨B z,fun _ => pos z⟩,cB.asOrth.subtype_mk _⟩,fun z hz => Subtype.ext (fb z hz)⟩
  obtain ⟨H⟩ := column_null he _ y g
  let J (u : V ℝ (n+2+1) 1) : UnitComplement (drop v) :=
    ⟨L (u.val 0),by rw [L.norm_map]; exact u.property.1 0,mem _⟩
  let f : C(V ℝ (n+2+1) 1,V ℝ N (n+2)) :=
    ⟨fun u => join (drop v) (J u),join_cont (a := fun _ => drop v) (v := J)
      continuous_const (L.continuous.comp ((continuous_apply 0).comp continuous_subtype_val))⟩
  have h0 (z) : f (H (0,z)) = carry (F z) v := by
    rw [H.apply_zero]
    apply extV
    · exact (drop_join ..).trans (hd z).symm
    · refine (last_join ..).trans ?_
      change L (B z b) = F z (last v)
      rw [hB,hb]
  refine ⟨{ toFun := fun z => f (H z)
            continuous_toFun := f.continuous.comp H.continuous
            map_zero_left := h0
            map_one_left := fun z => ?_
            prop' := fun t z hz => ?_ }⟩
  · rw [H.apply_one]
    exact extV (drop_join ..) ((last_join ..).trans hb)
  · simp only [ContinuousMap.coe_mk,H.eq_fst t hz]
    exact (congrArg f (H.apply_zero z).symm).trans (h0 z)

lemma constant_frame (he : Even (n+2)) (hN : N = 2*(n+2))
    (v : V ℝ N (n+2)) (F : UnitCube (n+2) → O N) (cf : Moving F) (fr : fixed F) :
    (⟨fun z => carry (F z) v,carry_cont cf continuous_const⟩ :
      C(UnitCube (n+2),V ℝ N (n+2))).HomotopicRel (ContinuousMap.const _ v)
        (CubeBoundary (n+2)) := by
  let b : C(UnitCube (n+2),V ℝ N (n+1)) :=
    ⟨fun z => carry (F z) (drop v),carry_cont cf continuous_const⟩
  let q : CubeMap (n+2) (drop v) :=
    ⟨b,fun z hz => by change carry (F z) _ = _; rw [fr z hz]; rfl⟩
  have conn := prove_stiefel N (n+1) (by omega)
  have null : b.HomotopicRel (ContinuousMap.const _ (drop v)) (CubeBoundary (n+2)) :=
    (P202.Topology.higherClassEquality _ _ _ q GenLoop.const).mp
      ((conn.2.2 (n+1) (by omega) (drop v)).elim _ _)
  obtain ⟨T,start,rel,last⟩ := move null
  let G (z) : O N := iso (T (1,z)) * F z
  have cg : Moving G := (Moving.ofOrth (T.continuous.comp
    (continuous_const.prodMk continuous_id))).mul cf
  have fg : fixed G := by
    intro z hz
    unfold G
    rw [fr z hz,mul_one]
    exact LinearIsometryEquiv.ext (rel 1 z hz)
  have step := critical_last he hN v G cg fg (fun z => Subtype.ext (funext (last z)))
  refine ContinuousMap.HomotopicRel.trans ?_ step
  have c : Moving (fun z : I × UnitCube (n+2) => iso (T z) * F z.2) :=
    (Moving.ofOrth T.continuous).mul (g := fun z : I × UnitCube (n+2) => F z.2)
      (cf.eval continuous_fst.snd continuous_snd)
  refine ⟨{ toFun := fun z => carry (iso (T z) * F z.2) v
            continuous_toFun := carry_cont c continuous_const
            map_zero_left := fun z => Subtype.ext (funext fun i => start z _)
            map_one_left := fun _ => rfl
            prop' := fun t z hz => Subtype.ext (funext fun i => rel t z hz _) }⟩

/-- The tangent frame only has to exist on the parameter cube. The
correction is the identity on its boundary and hence descends. -/
theorem adjust_cube (he : Even (n+2)) (hN : N = 2*(n+2))
    (v : C(UnitCube (n+2),V ℝ N (n+2))) (F : UnitCube (n+2) → O N)
    (cf : Moving F) (fr : fixed F) :
    ∃ G : I × UnitCube (n+2) → O N, Moving G ∧
      (∀ z, G (0,z) = F z) ∧ (∀ t z, z ∈ CubeBoundary (n+2) → G (t,z) = 1) ∧
      ∀ z, carry (G (1,z)) (v z) = v z := by
  have null : (ContinuousMap.const _ (v 0)).HomotopicRel v ∅ := by
    refine ⟨{ toFun := fun q => v (fun i => q.1 * q.2 i)
              continuous_toFun := v.continuous.comp (continuous_pi fun i => by fun_prop)
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_
              prop' := fun _ _ h => h.elim }⟩
    · simp only [zero_mul]; rfl
    · simp only [one_mul]
  obtain ⟨T,_,_,last⟩ := move null
  let R (z) := iso (T (1,z))
  have cr : Moving R := Moving.ofOrth (T.continuous.comp (continuous_const.prodMk continuous_id))
  let B (z) := (R z)⁻¹ * F z * R z
  have cb : Moving B := (cr.inv.mul cf).mul cr
  have fb : fixed B := by intro z hz; simp [B,fr z hz]
  obtain ⟨D,start,rel,fin⟩ := move (constant_frame he hN (v 0) B cb fb)
  let Q := UnitCube (n+2)
  let G (z : I × Q) := R z.2 * iso (D z) * (R z.2)⁻¹ * F z.2
  have r : Moving (fun z : I × Q => R z.2) := cr.eval continuous_fst.snd continuous_snd
  have f : Moving (fun z : I × Q => F z.2) := cf.eval continuous_fst.snd continuous_snd
  refine ⟨G,((r.mul (Moving.ofOrth D.continuous)).mul r.inv).mul f,?_,?_,?_⟩
  · intro z
    have e : iso (D (0,z)) = 1 := LinearIsometryEquiv.ext (start z)
    simp [G,e]
  · intro t z hz
    have e : iso (D (t,z)) = 1 := LinearIsometryEquiv.ext (rel t z hz)
    simp [G,e,fr z hz]
  intro z
  have h : carry (R z) (v 0) = v z := Subtype.ext (funext (last z))
  have e : carry (iso (D (1,z)) * B z) (v 0) = v 0 := Subtype.ext (funext (fin z))
  have eq : G (1,z) * R z = R z * (iso (D (1,z)) * B z) := by simp only [G,B,mul_assoc]
  calc
    _ = carry (G (1,z) * R z) (v 0) := by rw [carry_mul (G (1,z)) (R z),h]
    _ = v z := by rw [eq,carry_mul,e,h]

lemma complement_frame (hN : N = 2*k) (a : V ℝ N k) :
    ∃ v : V ℝ N k, ∀ y ∈ perp a, y ∈ Submodule.span ℝ (range v.val) := by
  obtain ⟨W,hW,⟨j⟩⟩ := perpendicularCoordinates a
  have e : N-k = k := by omega
  let i : U k ≃ₗᵢ[ℝ] W :=
    (show U k ≃ₗᵢ[ℝ] U (N-k) by rw [e]; exact LinearIsometryEquiv.refl ℝ _).trans j.symm
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).map i
  let v : V ℝ N k := ⟨fun t => (b t).val,b.orthonormal.comp_linearIsometry W.subtypeₗᵢ⟩
  refine ⟨v,?_⟩
  intro y hy
  rw [← hW] at hy
  let w : W := ⟨y,hy⟩
  have h : ∑ t, (b.repr w t) • v.val t = y := by
    have hw := congrArg W.subtype (b.sum_repr w)
    rw [map_sum] at hw
    simp only [map_smul] at hw
    exact hw
  rw [← h]
  exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self t)))

lemma fix_span {A : O N} {v : V ℝ N k} (h : carry A v = v)
    {w} (hw : w ∈ Submodule.span ℝ (range v.val)) : A w = w := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact congrFun (congrArg Subtype.val h) i
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add,ha,hb]
  | smul r a _ ha => rw [map_smul,ha]

/-- A frame change on the sphere deforms into the variable normal plane.
The normalization at the collapsed boundary is imposed on the input here. -/
theorem adjust_based (he : Even (n+2)) (hN : N = 2*(n+2))
    (a : C(S (n+2),V ℝ N (n+2))) (A : S (n+2) → O N)
    (cA : Moving A) (p : S (n+2)) (hA : A p = 1) :
    ∃ G : I × S (n+2) → O N, Moving G ∧ (∀ x, G (0,x) = A x) ∧
      ∀ x w, w ∈ perp (a x) → G (1,x) w = w := by
  obtain ⟨q,hq,hp,hf⟩ := (C2_6.degree n p).1
  obtain ⟨v,hv⟩ := complement_frame hN (a p)
  have null : (ContinuousMap.const _ (a p)).HomotopicRel (a.comp q.val) ∅ := by
    have h0 : q.val 0 = p := (hp 0).mpr ⟨0,.inl rfl⟩
    refine ⟨{ toFun := fun z => a (q.val (fun i => z.1 * z.2 i))
              continuous_toFun := a.continuous.comp (q.val.continuous.comp
                (continuous_pi fun i => by fun_prop))
              map_zero_left := fun z => ?_
              map_one_left := fun z => ?_
              prop' := fun _ _ h => h.elim }⟩
    · simp only [zero_mul]; exact congrArg a h0
    · simp only [one_mul]; rfl
  obtain ⟨T,_,_,last⟩ := move null
  let R (z) := iso (T (1,z))
  have cr : Moving R := Moving.ofOrth (T.continuous.comp (continuous_const.prodMk continuous_id))
  let b : C(UnitCube (n+2),V ℝ N (n+2)) :=
    ⟨fun z => carry (R z) v,carry_cont cr continuous_const⟩
  have fr : fixed (fun z => A (q.val z)) := fun z hz => (congrArg A ((hp z).mpr hz)).trans hA
  obtain ⟨B,cB,start,rel,finish⟩ := adjust_cube he hN b (fun z => A (q.val z)) (cA.eval
    (q.val.continuous.comp continuous_fst) continuous_snd) fr
  let Q : C(I × UnitCube (n+2),I × S (n+2)) :=
    ⟨fun z => (z.1,q.val z.2),continuous_fst.prodMk (q.val.continuous.comp continuous_snd)⟩
  have sur : Surjective Q := by
    rintro ⟨t,y⟩
    obtain ⟨z,rfl⟩ := hq.surjective y
    exact ⟨(t,z),rfl⟩
  have quo := Topology.IsQuotientMap.of_surjective_continuous sur Q.continuous
  let M : C(I × UnitCube (n+2),Orth N) := ⟨B,cB.asOrth⟩
  have fac : FactorsThrough M Q := by
    rintro ⟨s,z⟩ ⟨t,w⟩ e
    have hw : q.val z = q.val w := congrArg Prod.snd e
    obtain rfl : s = t := congrArg Prod.fst e
    rcases hf z w hw with e|e
    · rw [e]
    exact (rel s z ((hp z).mp e)).trans (rel s w ((hp w).mp (hw.symm.trans e))).symm
  let G (x) := iso (quo.lift M fac x)
  have eq (t z) : G (t,q.val z) = B (t,z) :=
    congrArg (fun g => iso (g (t,z))) (quo.lift_comp M fac)
  refine ⟨G,Moving.ofOrth (quo.lift M fac).continuous,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := hq.surjective x
    exact (eq 0 z).trans (start z)
  intro x w hw
  obtain ⟨z,rfl⟩ := hq.surjective x
  rw [eq]
  apply fix_span (finish z)
  have hp' : (R z).symm w ∈ perp (a p) := by
    intro i
    rw [← (R z).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
    have h : R z ((a p).val i) = (a (q.val z)).val i := last z i
    rw [h]
    exact hw i
  have hs := hv _ hp'
  suffices ∀ y ∈ Submodule.span ℝ (range v.val), R z y ∈ Submodule.span ℝ (range (b z).val) by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using this _ hs
  intro y hy
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

lemma adjust_positive {m : ℕ} (he : Even (n+2)) (hN : m+1 = 2*(n+2))
    (a : C(S (n+2),V ℝ (m+1) (n+2))) (A : S (n+2) → O (m+1))
    (cA : Moving A) (p : S (n+2)) (hA : 0 < (op (A p)).det) :
    ∃ G : I × S (n+2) → O (m+1), Moving G ∧ (∀ x, G (0,x) = A x) ∧
      ∀ x w, w ∈ perp (a x) → G (1,x) w = w := by
  let v : S m := ⟨(a p).val 0,by
    rw [Metric.mem_sphere,dist_zero_right]; exact (a p).property.1 _⟩
  obtain ⟨P,cP,h0,h1⟩ := path_identity (by omega) v (A p) hA
  let B (x) := (A p)⁻¹ * A x
  have cB : Moving B := Moving.mul (f := fun _ => (A p)⁻¹)
    (((A p)⁻¹).continuous.comp continuous_snd) cA
  obtain ⟨G,cG,start,finish⟩ := adjust_based he hN a B cB p (inv_mul_cancel _)
  refine ⟨fun z => P z.1 * G z,Moving.mul (f := fun z : I × S (n+2) => P z.1)
    (cP.eval continuous_fst.fst continuous_snd) cG,?_,?_⟩
  · intro x
    simp [h0,start,B]
  intro x w hw
  simp only [h1,one_mul]
  exact finish x w hw

theorem adjust_sphere (he : Even (n+2)) (hN : N = 2*(n+2))
    (a : C(S (n+2),V ℝ N (n+2))) (A : S (n+2) → O N) (cA : Moving A) :
    ∃ G : I × S (n+2) → O N, Moving G ∧ (∀ x, G (0,x) = A x) ∧
      ∀ x w, w ∈ perp (a x) → G (1,x) w = w := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+1 := ⟨N-1,by omega⟩
  let p : S (n+2) := ⟨EuclideanSpace.single 0 1,by simp⟩
  by_cases hp : 0 < (op (A p)).det
  · exact adjust_positive he hN a A cA p hp
  let R (x) := ref ((a x).val 0)
  have cr : Moving R := ref_cont ((continuous_apply 0).comp
    (continuous_subtype_val.comp a.continuous)) (fun x => (a x).property.1 0)
  have hn : LinearMap.det (A p).toLinearMap < 0 :=
    lt_of_le_of_ne (le_of_not_gt hp) (A p).toLinearEquiv.isUnit_det'.ne_zero
  have hr : LinearMap.det (R p).toLinearMap = -1 := by
    unfold R ref
    rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal,finrank_span_singleton
      (norm_ne_zero_iff.mp (by rw [(a p).property.1]; norm_num)),pow_one]
  have pos : 0 < (op (A p * R p)).det := by
    change 0 < LinearMap.det ((A p).toLinearMap.comp (R p).toLinearMap)
    rw [LinearMap.det_comp,hr,mul_neg_one]
    exact neg_pos.mpr hn
  obtain ⟨G,cG,start,finish⟩ := adjust_positive he hN a (fun x => A x * R x)
    (cA.mul cr) p pos
  refine ⟨fun z => G z * R z.2,cG.mul (g := fun z : I × S (n+2) => R z.2)
    (cr.eval continuous_fst.snd continuous_snd),?_,?_⟩
  · intro x
    simp only [start,mul_assoc,R,ref,Submodule.reflection_mul_reflection,mul_one]
  intro x w hw
  have e : R x w = w := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hw 0))
  change G (1,x) (R x w) = w
  rw [e]
  exact finish x w hw
end IndexGeometry.TOP08.EvenFrame.Adjustment

open scoped unitInterval Topology InnerProductSpace
open P202Specs.Topology JointTopology.Homotopy Set Function Submodule
namespace IndexGeometry.TOP08.EvenFrame.Kernel
open Columns JointTopology.Bundles.Stages InnerProductSpace
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {k n r N : ℕ}

open IndexGeometry.TOP08.EvenFrame.Adjustment
theorem adjust_linear (he : Even (n+2)) (hN : N = 2*(n+2))
    (a : C(S (n+2),V ℝ N (n+2))) (F : S (n+2) → U N ≃ₗ[ℝ] U N)
    (cF : Continuous (fun p : S (n+2) × U N => F p.1 p.2)) :
    ∃ G : I × S (n+2) → U N →ₗ[ℝ] U N,
      Continuous (fun p : (I × S (n+2)) × U N => G p.1 p.2) ∧
      (∀ z, Injective (G z)) ∧ (∀ x, G (0,x) = (F x).toLinearMap) ∧
      ∀ x w, w ∈ perp (a x) → G (1,x) w = w := by
  obtain ⟨A,cA,inj,_⟩ := orthogonalizePath F
    (fun w => cF.comp (continuous_id.prodMk (continuous_const (y := w))))
  obtain ⟨B,cB,start,finish⟩ := adjust_sphere he hN a A cA
  let l (t : I) := projIcc (0 : ℝ) 1 zero_le_one (2*t.val)
  let r (t : I) := projIcc (0 : ℝ) 1 zero_le_one (2*t.val-1)
  let L (z : I × S (n+2)) := (1-(l z.1).val) • (F z.2).toLinearMap +
    (l z.1).val • (A z.2).toLinearMap
  let R (z : I × S (n+2)) := (B (r z.1,z.2)).toLinearMap
  refine ⟨fun z => if z.1.val ≤ 1/2 then L z else R z,?_,?_,?_,?_⟩
  · have ee (p : (I × S (n+2)) × U N) : (if p.1.1.val ≤ 1/2 then L p.1 else R p.1) p.2 =
        if p.1.1.val ≤ 1/2 then L p.1 p.2 else R p.1 p.2 := by split_ifs <;> rfl
    simp_rw [ee]
    apply continuous_if_le (by fun_prop) continuous_const
    · have cl : Continuous l := by unfold l; fun_prop
      exact (((continuous_const.sub (continuous_subtype_val.comp
        (cl.comp continuous_fst.fst))).smul (cF.comp
          (continuous_fst.snd.prodMk continuous_snd))).add
          ((continuous_subtype_val.comp (cl.comp continuous_fst.fst)).smul
            (cA.eval continuous_fst.snd continuous_snd))).continuousOn
    · have cr : Continuous r := by unfold r; fun_prop
      exact (cB.eval ((cr.comp continuous_fst.fst).prodMk continuous_fst.snd)
        continuous_snd).continuousOn
    intro z hz
    simp [L,R,l,r,hz,start]
  · intro z
    by_cases h : z.1.val ≤ 1/2 <;> simp only [h,ite_true,ite_false]
    · exact inj _ _
    · exact (B _).injective
  · intro x
    simp [L,l]
  intro x w hw
  norm_num [R,r]
  exact finish x w hw
end IndexGeometry.TOP08.EvenFrame.Kernel

open scoped Manifold unitInterval Topology InnerProductSpace
open Set Filter Function
namespace IndexGeometry.TOP08.EvenFrame.Radial
open GEO12 NormalMapSpec NormalSpec TOP05.BordismSpec MiddleSpec MiddleImmersion
open IndexGeometry.TOP08.EvenFrame.Kernel
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ}

def eu (n : ℕ) : V n ≃ₗ[ℝ] U n := (WithLp.linearEquiv 2 ℝ (V n)).symm

lemma ip {n : ℕ} (x y : V n) :
    ⟪eu n x,eu n y⟫_ℝ = ∑ i, x i * y i := by
  change ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = _
  simp [EuclideanSpace.inner_toLp_toLp,dotProduct,mul_comm]

lemma block_ip {m r n : ℕ} (h : m+r=n) (x y : V m) (u v : V r) :
    ⟪eu n (resize h (Fin.append x u)),eu n (resize h (Fin.append y v))⟫_ℝ =
      ⟪eu m x,eu m y⟫_ℝ + ⟪eu r u,eu r v⟫_ℝ := by
  subst n
  simp [ip,resize,Fin.sum_univ_add]

variable (T : Sphere k)

lemma unit (x : T.P) : ∑ i, T.e x i * T.e x i = 1 := by
  have h := mem_range_self (f := T.e) x
  rw [T.image] at h
  exact h

def round : T.P ≃ₜ S k := by
  have iff (w : V (k+1)) : eu _ w ∈ Metric.sphere (0 : U (k+1)) 1 ↔
      ∑ i, w i * w i = 1 := by
    rw [Metric.mem_sphere,dist_zero_right,← ip,real_inner_self_eq_norm_sq]
    constructor
    · intro h; rw [h]; norm_num
    · intro h; nlinarith [norm_nonneg (eu (k+1) w)]
  let f : T.P → S k := fun x => ⟨eu _ (T.e x),(iff _).mpr (unit T x)⟩
  have c : Continuous f :=
    ((eu _).toContinuousLinearEquiv.continuous.comp T.smooth.2.1.continuous).subtype_mk _
  have b : Bijective f := by
    refine ⟨fun x y h => T.smooth.2.1.injective ((eu _).injective
      (congrArg Subtype.val h)),?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := (eu _).surjective z
    have h : w ∈ range T.e := by rw [T.image]; exact (iff w).mp hz
    obtain ⟨x,rfl⟩ := h
    exact ⟨x,rfl⟩
  letI : CompactSpace T.P := T.closed.1
  exact (Equiv.ofBijective f b).toHomeomorphOfContinuousClosed c c.isClosedMap

lemma orth (x : T.P) (v : Tangent T.P x) :
    ⟪eu _ (T.e x),eu _ (derivative T.P T.e x v)⟫_ℝ = 0 := by
  let e := (eu (k+1)).toContinuousLinearEquiv.toContinuousLinearMap
  let q (y : V (k+1)) := ‖e y‖ ^ 2
  have d : HasFDerivAt q (2 • (innerSL ℝ (e (T.e x))).comp e) (T.e x) :=
    e.hasFDerivAt.norm_sq
  have eq : q ∘ T.e = fun _ => 1 := by
    funext y
    change ‖eu _ (T.e y)‖ ^ 2 = 1
    rw [← real_inner_self_eq_norm_sq,ip,unit]
  have h : mfderiv T.P.model 𝓘(ℝ,ℝ) (q ∘ T.e) x = 0 := by rw [eq,mfderiv_const]
  rw [mfderiv_comp x d.differentiableAt.mdifferentiableAt
    (T.smooth.1.mdifferentiable (by simp) x),mfderiv_eq_fderiv,d.fderiv] at h
  have hv := DFunLike.congr_fun h v
  change (2 : ℕ) • ⟪eu _ (T.e x),eu _ (derivative T.P T.e x v)⟫_ℝ = 0 at hv
  rw [two_smul] at hv
  linarith

abbrev Frames (n k : ℕ) := JointTopology.Bundles.Stages.V ℝ n k

/-- The radial unit vector followed by the constant tail axes. -/
def axes (m : ℕ) : C(S (m+1), Frames (2*(m+1)) (m+1)) := by
  let h : m+1+1+m = 2*(m+1) := by omega
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let a (x : S (m+1)) (i : Fin (m+1)) : U (2*(m+1)) :=
    Fin.cases (eu _ (resize h (Fin.append ((eu _).symm x.val) (0 : V m))))
      (fun j => eu _ (resize h (Fin.append (0 : V (m+1+1)) ((eu _).symm (b j))))) i
  have o (x) : Orthonormal ℝ (a x) := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [a,Fin.cases_zero,Fin.cases_succ,block_ip] <;>
      simp [real_inner_self_eq_norm_sq,eq_comm (a := (0 : Fin (m+1))),
        (orthonormal_iff_ite.mp b.orthonormal),norm_eq_of_mem_sphere]
  refine ⟨fun x => ⟨a x,o x⟩, Continuous.subtype_mk (continuous_pi ?_) _⟩
  intro i
  cases i using Fin.cases
  · simp only [a,Fin.cases_zero]
    apply (eu _).toContinuousLinearEquiv.continuous.comp
    apply continuous_pi
    intro j
    unfold resize
    simp only [Function.comp_apply]
    generalize Fin.cast _ j = l
    cases l using Fin.addCases
    · simp only [Fin.append_left]
      exact (continuous_apply _).comp ((eu _).symm.toContinuousLinearEquiv.continuous.comp
        continuous_subtype_val)
    · simp only [Fin.append_right]; exact continuous_const
  · simp only [a,Fin.cases_succ]; exact continuous_const

lemma radial_perp {m : ℕ} (B : Sphere (m+1)) (hk : 3 ≤ m+1)
    (x : B.P) (v : Tangent B.P x) :
    eu _ (radial B hk x v 0) ∈ Columns.perp (axes m (round B x)) := by
  intro i
  have e : radial B hk x v 0 =
      resize (by omega : m+1+1+m = 2*(m+1))
        (Fin.append (derivative B.P B.e x v) (0 : V m)) := by
    simp [radial]
    rfl
  rw [e]
  have z : (round B x).val = eu _ (B.e x) := rfl
  cases i using Fin.cases <;>
    simp only [axes,ContinuousMap.coe_mk,Fin.cases_zero,Fin.cases_succ,block_ip,z] <;>
    simp [orth]

/-- Bring the adjustment on the round sphere back to the given sphere
and its prescribed thickening coordinates. -/
lemma adjust (hk : 4 ≤ k) (he : Even k) (F : T.P → V (2*k) ≃ₗ[ℝ] V (2*k))
    (cF : Continuous (fun p : T.P × V (2*k) => F p.1 p.2)) :
    ∃ G : I × T.P → V (2*k) →ₗ[ℝ] V (2*k),
      Continuous (fun p : (I × T.P) × V (2*k) => G p.1 p.2) ∧
      (∀ z, Injective (G z)) ∧ (∀ x, G (0,x) = (F x).toLinearMap) ∧
      ∀ x v, G (1,x) (radial T (by omega) x v 0) = radial T (by omega) x v 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  let e := eu (2*(m+2))
  let p := round T
  let A (x : S (m+2)) := (e.symm.trans (F (p.symm x))).trans e
  have cA : Continuous (fun q : S (m+2) × U (2*(m+2)) => A q.1 q.2) :=
    e.toContinuousLinearEquiv.continuous.comp (cF.comp
      ((p.symm.continuous.comp continuous_fst).prodMk
       (e.symm.toContinuousLinearEquiv.continuous.comp continuous_snd)))
  obtain ⟨G,cG,inj,start,finish⟩ := adjust_linear he rfl (axes (m+1)) A cA
  let H (z : I × T.P) := e.symm.toLinearMap.comp ((G (z.1,p z.2)).comp e.toLinearMap)
  refine ⟨H,?_,fun z => e.symm.injective.comp ((inj _).comp e.injective),?_,?_⟩
  · exact e.symm.toContinuousLinearEquiv.continuous.comp (cG.comp
      ((continuous_fst.fst.prodMk (p.continuous.comp continuous_fst.snd)).prodMk
        (e.toContinuousLinearEquiv.continuous.comp continuous_snd)))
  · intro x
    apply LinearMap.ext
    intro v
    simp [H,start,A]
  intro x v
  change e.symm (G (1,p x) (eu _ _)) = _
  rw [finish _ _ (radial_perp T (by omega) x v)]
  exact e.symm_apply_apply _

end IndexGeometry.TOP08.EvenFrame.Radial

open scoped Manifold unitInterval
open Set
namespace IndexGeometry.TOP08.EvenFrame
open MiddleSpec GEO12 NormalMapSpec TOP05.BordismSpec NormalSpec
open EvenNormalTransition P202Specs.SpheresDisks
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

section Core
variable {P M Z : Type} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Z]
    {f : C(M,Z)}

/-- A homotopy of relative representatives with the centre fixed. -/
def Deforms (a b : Core P M Z f) : Prop :=
  ∃ (h : a.u.Homotopy b.u) (D : C(I × I × P,Z)),
    (∀ r x, D (0,r,x) = a.disk (r,x)) ∧ (∀ r x, D (1,r,x) = b.disk (r,x)) ∧
    (∀ t x, D (t,0,x) = a.disk (0,x)) ∧ ∀ t x, D (t,1,x) = f (h (t,x))

lemma Deforms.refl (a : Core P M Z f) : Deforms a a :=
  ⟨ContinuousMap.Homotopy.refl a.u, ⟨fun p => a.disk p.2, a.disk.continuous.comp continuous_snd⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => a.rim⟩

/-- Run the two rim homotopies and the two disk homotopies on the same
half intervals. The centre of the intermediate disk is still the old centre. -/
lemma Deforms.trans {a b c : Core P M Z f} (h : Deforms a b) (k : Deforms b c) :
    Deforms a c := by
  obtain ⟨F,D,d0,d1,dc,dr⟩ := h
  obtain ⟨G,E,e0,e1,ec,er⟩ := k
  let U : a.disk.Homotopy b.disk :=
    ⟨D,fun p => d0 p.1 p.2,fun p => d1 p.1 p.2⟩
  let V : b.disk.Homotopy c.disk :=
    ⟨E,fun p => e0 p.1 p.2,fun p => e1 p.1 p.2⟩
  refine ⟨F.trans G,(U.trans V).toContinuousMap,
    fun r x => (U.trans V).apply_zero (r,x),fun r x => (U.trans V).apply_one (r,x),?_,?_⟩
  · intro t x
    change U.trans V (t,0,x) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact dc _ _
    · exact (ec _ _).trans ((d1 0 x).symm.trans (dc 1 x))
  · intro t x
    change U.trans V (t,1,x) = f (F.trans G (t,x))
    simp only [ContinuousMap.Homotopy.trans_apply]
    split
    · exact dr _ _
    · exact er _ _

end Core

/-- The normal summand is free, with a choice of frame not yet required
to induce the prescribed stable comparison. -/
def Adapted {k : ℕ} (hk : 4 ≤ k) {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*k) A) (S : Sphere k) (c : Core S.P R.M Z R.f) : Prop :=
  ∃ M, Actual R ⟨c.u,c.disk,c.rim⟩ M ∧
    ∀ x v, M x (radial S (by omega) x v 0) = derivative R.M R.b.emb (c.u x)
      (mfderiv S.P.model R.M.model c.u x v)

section Orientation
open Columns CategoryTheory
variable {m : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    {R : Representative (2*(m+1)) A} {S : Sphere (m+1)} {c : Core S.P R.M Z R.f}
    {h : 3 ≤ m+1}

/-- Reverse the normal coordinates on both hemispheres. Conjugation keeps
the transition in SO and reflection on the target reverses its section degree. -/
lemma reverseEuler (P : Presentation R S c h) (p : sphere m) :
    ∃ Q : Presentation R S c h, Q.euler p = -P.euler p := by
  let r : Kernel.O (m+1) := (ℝ ∙ p.val)ᗮ.reflection
  let b (x : sphere m) := (r.symm.trans (iso (P.a x).val)).trans r
  have pos (x) : 0 < (op (b x)).det := by
    have e := LinearMap.det_conj (iso (P.a x).val).toLinearMap r.toLinearEquiv
    exact lt_of_lt_of_eq ((P.a x).property rfl) e.symm
  have ca := Kernel.Moving.ofOrth (continuous_subtype_val.comp P.a.continuous)
  have cb : Kernel.Moving b := r.continuous.comp
    (ca.eval continuous_fst (r.symm.continuous.comp continuous_snd))
  let B : C(sphere m,GroupSpace (m+1) true) :=
    ⟨fun x => ⟨b x,fun _ => pos x⟩,cb.asOrth.subtype_mk _⟩
  let Q : Presentation R S c h :=
    { charts := P.charts
      split := P.split
      N := fun z => (P.N z).comp r.symm.toLinearIsometry
      cont := P.cont.comp (continuous_fst.prodMk (r.symm.continuous.comp continuous_snd))
      image := fun z => (r.symm.surjective.range_comp (fun w => (P.N z w).ofLp)).trans (P.image z)
      pole := fun a x y => congrArg (fun f => LinearIsometry.comp f r.symm.toLinearIsometry)
        (P.pole a x y)
      a := B
      change := fun x w => by
        change P.N (true,1,x) (r.symm (r (iso (P.a x).val (r.symm w)))) =
          P.N (false,1,x) (r.symm w)
        rw [r.symm_apply_apply,P.change] }
  let q : sphere m := ⟨r.symm p.val,by simp⟩
  have eq : TopCat.ofHom (Q.sectionMap p) =
      TopCat.ofHom (P.sectionMap q) ≫ TopCat.ofHom (mir p) := rfl
  have neg : deg (mir p) = -1 := by
    cases m with
    | zero => omega
    | succ n => exact degree_mirror p
  refine ⟨Q,?_⟩
  unfold Presentation.euler
  rw [eq,P202.Degree.composition]
  change deg (mir p) * P.euler q = -P.euler p
  rw [neg,neg_one_mul,EvenKinkDegree.euler_point P q p]

end Orientation

variable {m : ℕ} (hk : 4 ≤ m+1) (he : Even (m+1))
    {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*(m+1)) A) (S : Sphere (m+1)) {n : ℕ}

include he in
/-- In one isolated patch either signed Euler change is possible. The
factor ε converting to chart signs is fixed before the choice. The result
contains the homotopy of cores and general position of the updated family. -/
theorem signedKinks (a : Fin n → Core S.P R.M Z R.f)
    (pos : Position S.P R.M (fun j => (a j).u)) (i : Fin n)
    (P : Presentation R S (a i) (by omega)) (p : sphere m) :
    ∃ (L : EvenIsolatedKink.Patch (m+1) S.P R.M (fun j => (a j).u) i) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ ∀ s : ℤ, (s = 1 ∨ s = -1) →
        ∃ (D : EvenIsolatedKink.Patch.Result a L ((ε * s : ℤ) : ℝ))
          (Q : Presentation R S D.b (by omega)), Q.euler p = P.euler p + 2*s := by
  obtain ⟨L,make⟩ := EvenIsolatedKink.realize kink update hk he R S n a pos i
  obtain ⟨ε,hε,change⟩ := EvenKinkDegree.compare hk he R S n a pos i P p L
  refine ⟨L,ε,hε,?_⟩
  intro s hs
  have sign : ε*s = 1 ∨ ε*s = -1 := by
    rcases hε with rfl|rfl <;> rcases hs with rfl|rfl <;> norm_num
  have mem : ((ε*s : ℤ) : ℝ) ∈ ({-1,1} : Set ℝ) := by
    rcases sign with h|h <;> simp [h]
  obtain ⟨D⟩ := make _ mem
  obtain ⟨Q,hQ⟩ := change _ sign D
  rw [show ε * 2 * (ε*s) = 2*s by rcases hε with rfl|rfl <;> ring] at hQ
  rcases abs_eq_abs.mp hQ with h|h
  · exact ⟨D,Q,h⟩
  · obtain ⟨Q',h'⟩ := reverseEuler Q p
    exact ⟨D,Q',by rw [h',h,neg_neg]⟩

private lemma chooseSign (d : ℕ) (e : ℤ) (h : |e| = 2 * (↑(d+1 : ℕ) : ℤ)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ |e + 2 * s| = 2 * (d : ℤ) := by
  by_cases he : 0 ≤ e
  · rw [abs_of_nonneg he] at h
    exact ⟨-1,Or.inr rfl,by rw [abs_of_nonneg (by omega)]; omega⟩
  · rw [abs_of_neg (lt_of_not_ge he)] at h
    exact ⟨1,Or.inl rfl,by rw [abs_of_nonpos (by omega)]; omega⟩

include he in
/-- Kill the obstruction for one component in exactly half its absolute
Euler number of steps. Every step uses the current disk and immersion. -/
theorem reduceComponent (i : Fin n) (p : sphere m) (d : ℕ)
    (a : Fin n → Core S.P R.M Z R.f) (pos : Position S.P R.M (fun j => (a j).u))
    (size : ∃ P : Presentation R S (a i) (by omega), |P.euler p| = 2 * (d : ℤ)) :
    ∃ b : Core S.P R.M Z R.f,
      Position S.P R.M (fun j => (Function.update a i b j).u) ∧
      Deforms (a i) b ∧ Adapted hk R S b := by
  induction d generalizing a with
  | zero =>
    obtain ⟨P,hP⟩ := size
    have zero : P.euler p = 0 := by simpa using hP
    obtain ⟨im,inside⟩ := pos.1 i
    have stable := stableNull hk he R S (a i) im inside P
    obtain ⟨u,hu,hom⟩ := null_of_euler_zero clutching hk he p P.a stable zero
    have eq : u = identity m := Subtype.ext hu
    rw [eq] at hom
    refine ⟨a i,?_,Deforms.refl _,glue hk he R S (a i) im inside P hom⟩
    rwa [Function.update_eq_self]
  | succ d ih =>
    obtain ⟨P,hP⟩ := size
    obtain ⟨L,ε,_,make⟩ := signedKinks hk he R S a pos i P p
    obtain ⟨s,hs,reduce⟩ := chooseSign d (P.euler p) hP
    obtain ⟨D,Q,hQ⟩ := make s hs
    have step : Deforms (a i) D.b := ⟨D.h,D.D,D.start,D.finish,D.centre,D.rim⟩
    have nextSize : ∃ B : Presentation R S (Function.update a i D.b i) (by omega),
        |B.euler p| = 2 * (d : ℤ) := by
      rw [Function.update_self]
      exact ⟨Q,by rw [hQ,reduce]⟩
    obtain ⟨b,hb,track,frame⟩ := ih (Function.update a i D.b) D.position nextSize
    rw [Function.update_self] at track
    rw [Function.update_idem] at hb
    exact ⟨b,hb,step.trans track,frame⟩

include he in
/-- Process a finite set of components, retaining all previous frames
because the surgery changes just the selected component. -/
theorem adaptFamily (a : Fin n → Core S.P R.M Z R.f)
    (pos : Position S.P R.M (fun j => (a j).u)) (U : Finset (Fin n)) :
    ∃ b : Fin n → Core S.P R.M Z R.f, Position S.P R.M (fun j => (b j).u) ∧
      (∀ j, Deforms (a j) (b j)) ∧ ∀ j ∈ U, Adapted hk R S (b j) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨a,pos,fun j => Deforms.refl _,by simp⟩
  | @insert i U hi ih =>
    obtain ⟨b,hb,track,frame⟩ := ih
    obtain ⟨im,inside⟩ := hb.1 i
    obtain ⟨P⟩ := presentation hk he R S (b i) im inside
    let p : sphere m := ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨f,j,_,hf,deg,_,_⟩ := clutching m hk he p P.a (stableNull hk he R S (b i) im inside P)
    have eq : P.sectionMap p = f := ContinuousMap.ext fun x => Subtype.ext (hf x).symm
    have size : |P.euler p| = 2 * (j.natAbs : ℤ) := by
      unfold Presentation.euler
      rw [eq,deg,abs_mul,Int.natCast_natAbs,abs_of_pos (by decide : (0 : ℤ) < 2)]
    obtain ⟨c,hc,step,adapt⟩ := reduceComponent hk he R S i p j.natAbs b hb ⟨P,size⟩
    refine ⟨Function.update b i c,hc,?_,?_⟩
    · intro l
      by_cases hl : l = i
      · subst l
        rw [Function.update_self]
        exact (track i).trans step
      · rw [Function.update_of_ne hl]
        exact track l
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · rwa [Function.update_self]
      · have ne : l ≠ i := fun h => hi (h ▸ hl)
        rw [Function.update_of_ne ne]
        exact frame l hl

end IndexGeometry.TOP08.EvenFrame

namespace IndexGeometry.TOP08.EvenFrame
open scoped Manifold unitInterval
open MiddleSpec GEO12 NormalMapSpec TOP05.BordismSpec NormalSpec MiddleImmersion
open private MiddleTangentAdjustment.coordinates from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleTangentAdjustment

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    {R : Representative (2*k) A} {S : Sphere k} {c : Core S.P R.M Z R.f}

/-- Compute the change of basis in the source of the two sets of columns.
The Gram left inverse varies continuously and is an inverse on their common image. -/
lemma columnChange {B : Type} [TopologicalSpace B] {F : MiddleSpec.Family R B}
    {M L : B → MiddleSpec.Columns R} (hM : Actual R F M) (hL : Actual R F L) :
    ∃ A : B → V (2*k) ≃ₗ[ℝ] V (2*k),
      Continuous (fun p : B × V (2*k) => A p.1 p.2) ∧
      ∀ x v, M x (A x v) = L x v := by
  obtain ⟨C,cc,left,_⟩ := MiddleTangentAdjustment.coordinates M
    (continuous_clm_apply.mpr fun v => hM.1.comp (continuous_id.prodMk continuous_const))
    (fun x => (hM.2 x).1)
  let D (x) := (C x).comp (L x)
  have eq (x v) : M x (D x v) = L x v := by
    have mem : L x v ∈ range (M x) := by
      rw [(hM.2 x).2,← (hL.2 x).2]
      exact ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := mem
    change M x (C x (L x v)) = L x v
    rw [← hw,left]
  have inj (x) : Function.Injective (D x) := by
    intro v w h
    apply (hL.2 x).1
    rw [← eq,← eq,h]
  exact ⟨fun x => LinearEquiv.ofBijective (D x) ⟨inj x,LinearMap.surjective_of_injective (inj x)⟩,
    cc.comp (continuous_fst.prodMk hL.1),eq⟩

/-- In the coordinates of the glued frame, adjust the arbitrary columns
until they fix the tangent summand. Restrict the path to that summand. -/
theorem Adapted.path {hk : 4 ≤ k} (ha : Adapted hk R S c) (he : Even k)
    (L : S.P → MiddleSpec.Columns R) (hL : Actual R ⟨c.u,c.disk,c.rim⟩ L) :
    ∃ J : I → ∀ x : S.P, Tangent S.P x →ₗ[ℝ] V R.b.ambient,
      Continuous (fun p : I × TangentBundle S.P.model S.P => J p.1 p.2.1 p.2.2) ∧
      (∀ t x, Function.Injective (J t x) ∧
        range (J t x) ⊆ range (derivative R.M R.b.emb (c.u x))) ∧
      (∀ x v, J 0 x v = L x (radial S (by omega) x v 0)) ∧
      ∀ x v, J 1 x v = derivative R.M R.b.emb (c.u x)
        (mfderiv S.P.model R.M.model c.u x v) := by
  obtain ⟨M,hM,matchM⟩ := ha
  obtain ⟨F,cF,eq⟩ := columnChange hM hL
  obtain ⟨G,cG,inj,start,finish⟩ := Radial.adjust S hk he F cF
  have h : 3 ≤ k := by omega
  let J (t : I) (x : S.P) := ((M x).comp (G (t,x))).comp
    ((thickening S h x).comp (LinearMap.inl ℝ (Tangent S.P x) (V k)))
  have eval (t x v) : J t x v = M x (G (t,x) (radial S h x v 0)) :=
    congrArg (fun u => M x (G (t,x) u)) (thickening_apply S h x v 0)
  refine ⟨J,?_,fun t x => ⟨?_,?_⟩,?_,?_⟩
  · have proj : Continuous (fun p : TangentBundle S.P.model S.P => p.1) :=
      FiberBundle.continuous_proj _ _
    have cr : Continuous (fun p : TangentBundle S.P.model S.P => radial S h p.1 p.2 0) :=
      (continuous_radial S h).comp (continuous_id.prodMk continuous_const)
    simp_rw [eval]
    exact hM.1.comp ((proj.comp continuous_snd).prodMk (cG.comp
      ((continuous_fst.prodMk (proj.comp continuous_snd)).prodMk (cr.comp continuous_snd))))
  · intro v w e
    exact congrArg Prod.fst ((thickening_bijective S h x).1 (inj (t,x) ((hM.2 x).1 e)))
  · rw [← (hM.2 x).2]
    rintro _ ⟨v,rfl⟩
    exact ⟨_,(eval t x v).symm⟩
  · intro x v
    rw [eval,start]
    exact eq x _
  · intro x v
    rw [eval,finish]
    exact matchM x v

/-- Prescribe the stable comparison only after the cores have been
updated. Transport along the tangent homotopy keeps its entire GL path. -/
theorem framed : EvenFrameSpec.framed := by
  intro k hk he Z A R S n a pos
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  obtain ⟨b,hb,track,frames⟩ := adaptFamily hk he R S a pos Finset.univ
  exact ⟨b,hb,fun i => ⟨track i,frame_of_monomorphism_path hk R S (b i) (hb.1 i).1
    ((frames i (Finset.mem_univ i)).path he)⟩⟩

end IndexGeometry.TOP08.EvenFrame
end
