import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace JointTopology.Bundles.Stages
open JointTopology.Homotopy HSphereConn.Spec C1_8.Spec C1_4.Spec P202Specs.Topology
open P202.Cellular Module
open scoped InnerProductSpace
variable {K : Type} [RCLike K] {N j : ℕ}
set_option maxHeartbeats 800000

def last (x : V K N (j+1)) := x.val (Fin.last j)

theorem last_mem (x : V K N (j+1)) : ‖last x‖ = 1 ∧
    ∀ i, inner K ((drop x).val i) (last x) = 0 :=
  ⟨x.property.norm_eq_one _, fun i => x.property.inner_eq_zero (Fin.castSucc_ne_last i)⟩

def join (a : V K N j) (v : UnitComplement a) : V K N (j+1) :=
  ⟨Fin.snoc a.val v.val, by
    rw [orthonormal_iff_ite]
    intro i k
    cases i using Fin.lastCases <;> cases k using Fin.lastCases
    · simp [inner_self_eq_norm_sq_to_K,v.property.1]
    · simp [inner_eq_zero_symm.mpr (v.property.2 _), Ne.symm (Fin.castSucc_ne_last _)]
    · simp [v.property.2]
    · simp [orthonormal_iff_ite.mp a.property]⟩

@[simp] theorem drop_join (a : V K N j) (v : UnitComplement a) : drop (join a v) = a :=
  by apply Subtype.ext; funext i; simp [drop,join]
@[simp] theorem last_join (a : V K N j) (v : UnitComplement a) : last (join a v) = v.val :=
  by simp [last,join]

theorem extV {x y : V K N (j+1)} (h : drop x = drop y) (e : last x = last y) : x = y := by
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases
  · exact e
  · exact congrFun (congrArg Subtype.val h) _

variable {X : Type} [TopologicalSpace X]
lemma join_cont {a : X → V K N j} {v : ∀ x, UnitComplement (a x)}
    (ha : Continuous a) (hv : Continuous fun x => (v x).val) :
    Continuous fun x => join (a x) (v x) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hv
  | cast i => simpa [Function.comp_def] using (continuous_apply i).comp (continuous_subtype_val.comp ha)

lemma last_cont : Continuous (last (K := K) (N := N) (j := j)) :=
  (continuous_apply _).comp continuous_subtype_val

def fiberHomeo (a : V K N j) : {x : V K N (j+1) // drop x = a} ≃ₜ UnitComplement a where
  toFun x := ⟨last x.val, (last_mem x.val).1, by simpa only [x.property] using (last_mem x.val).2⟩
  invFun v := ⟨join a v,drop_join ..⟩
  left_inv x := Subtype.ext (extV ((drop_join ..).trans x.property.symm) (last_join ..))
  right_inv v := Subtype.ext (last_join ..)
  continuous_toFun := (last_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (join_cont (a := fun _ => a) (v := id) continuous_const continuous_subtype_val).subtype_mk _

lemma realModel (K E : Type) [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
    {d : ℕ} (h : finrank ℝ K * finrank K E = d+1) :
    ∃ b : E ≃ₜ Ambient ℝ (d+1), ∀ v, ‖b v‖ = ‖v‖ := by
  let := InnerProductSpace.rclikeToReal K E
  have hr : finrank ℝ E = d+1 := by rw [← finrank_mul_finrank ℝ K E,h]
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hr)
  exact ⟨b.repr.toHomeomorph,b.repr.norm_map⟩

lemma model (a : V K N j) {d : ℕ} (h : finrank ℝ K * (N-j) = d+1) :
    Nonempty (UnitComplement a ≃ₜ ↥(Sphere (d+1))) := by
  let W := (Submodule.span K (Set.range a.val))ᗮ
  have hr := (Submodule.span K (Set.range a.val)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card a.property.linearIndependent,Fintype.card_fin,finrank_euclideanSpace_fin] at hr
  have hd : finrank K W = N-j := by unfold W; omega
  obtain ⟨b,hb⟩ := realModel K W (by rw [hd,h] : finrank ℝ K * finrank K W = d+1)
  have hw (v : Ambient K N) : v ∈ W ↔ ∀ i, inner K (a.val i) v = 0 := by
    constructor
    · exact fun hv i => Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self i)) hv
    intro hv w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hv i
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left,hx,hy]
    | smul r x _ hx => simp [inner_smul_left,hx]
  let f (v : UnitComplement a) : W := ⟨v.val,(hw _).mpr v.property.2⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  refine ⟨{ toFun := fun v => ⟨b (f v), by
              rw [Metric.mem_sphere,dist_zero_right,hb]; exact v.property.1⟩
            invFun := fun w => ⟨(b.symm w.val).val, ?_, (hw _).mp (b.symm w.val).property⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := by apply Continuous.subtype_mk; exact b.continuous.comp cf
            continuous_invFun := (continuous_subtype_val.comp (b.symm.continuous.comp continuous_subtype_val)).subtype_mk _ }⟩
  · change ‖b.symm w.val‖ = 1
    rw [← hb, b.apply_symm_apply]
    simp
  · intro v
    apply Subtype.ext
    simp [f]
  · intro w
    apply Subtype.ext
    simp [f]

open scoped ComplexConjugate Topology
open Filter

/- A rank-one unitary transformation. The condition on c makes its inverse
   the same formula with conjugate denominator. -/
def twist (u : Ambient K N) (c : K) (v : Ambient K N) :=
  v - (inner K u v / c) • u

lemma twist_inner {u : Ambient K N} {c : K} (h : inner K u u = c + conj c)
    (hc : c ≠ 0) (v w : Ambient K N) :
    inner K (twist u c v) (twist u c w) = inner K v w := by
  have hc' : conj c ≠ 0 := by simpa
  simp only [twist,inner_sub_left,inner_sub_right,inner_smul_right,inner_smul_left,
    map_div₀,inner_conj_symm,h]
  field_simp
  ring

lemma twist_inv {u : Ambient K N} {c : K} (h : inner K u u = c + conj c)
    (hc : c ≠ 0) (v : Ambient K N) : twist u (conj c) (twist u c v) = v := by
  have hc' : conj c ≠ 0 := by simpa
  unfold twist
  rw [inner_sub_right,inner_smul_right,h,sub_sub,← add_smul]
  have eq : inner K u v / c + (inner K u v - inner K u v / c * (c + conj c)) / conj c = 0 := by
    field_simp
    ring
  rw [eq,zero_smul,sub_zero]

def Regular (f : X → Ambient K N → Ambient K N) (x : X) :=
  ∀ v, ContinuousAt (fun p : X × Ambient K N => f p.1 p.2) (x,v)

lemma Regular.eval {f : X → Ambient K N → Ambient K N} {x : X} (h : Regular f x)
    {Y : Type} [TopologicalSpace Y] {y : Y} {a : Y → X} {b : Y → Ambient K N}
    (ha : ContinuousAt a y) (hb : ContinuousAt b y) (e : a y = x) :
    ContinuousAt (fun z => f (a z) (b z)) y := by
  subst x
  exact (h (b y)).comp (f := fun z => (a z,b z)) (ha.prodMk_nhds hb)

structure Good (a : X → V K N j) (x : X) (f g : X → Ambient K N → Ambient K N)
    (y : X) : Prop where
  cf : Regular f y
  cg : Regular g y
  gf : Function.LeftInverse (g y) (f y)
  fg : Function.LeftInverse (f y) (g y)
  iso : ∀ v w, inner K (f y v) (f y w) = inner K v w
  col : ∀ i, f y ((a x).val i) = -(a y).val i

/- Successively send each fixed column to the negative of the moving one.
   At the center the maps fix the remaining orthogonal complement, so the
   next denominator is nonzero there. Signs do not change the complement. -/
lemma transport (a : X → V K N j) (ha : Continuous a) (x : X) :
    ∃ f g : X → Ambient K N → Ambient K N,
      (∀ v, (∀ i, inner K ((a x).val i) v = 0) → f x v = v) ∧
      ∀ᶠ y in 𝓝 x, Good a x f g y := by
  induction j with
  | zero =>
    exact ⟨fun _ => id,fun _ => id,fun _ _ => rfl,Eventually.of_forall fun _ =>
      ⟨fun _ => continuousAt_snd,fun _ => continuousAt_snd,fun _ => rfl,fun _ => rfl,
        fun _ _ => rfl,fun i => Fin.elim0 i⟩⟩
  | succ j ih =>
    obtain ⟨f,g,fix,hg⟩ := ih (fun y => drop (a y)) (drop.continuous.comp ha)
    let b y := last (a y)
    have cb : Continuous b := last_cont.comp ha
    let t y := f y (b x)
    let u y := t y + b y
    let c y := inner K (u y) (t y)
    have ct (y) (hy : Good (fun z => drop (a z)) x f g y) : ContinuousAt t y :=
      hy.cf.eval continuousAt_id continuousAt_const rfl
    have cc (y) (hy : Good (fun z => drop (a z)) x f g y) : ContinuousAt c y :=
      ((ct y hy).add cb.continuousAt).inner (ct y hy)
    have tx : t x = b x := fix _ (last_mem _).2
    have bn y : inner K (b y) (b y) = 1 := by
      rw [inner_self_eq_norm_sq_to_K,show ‖b y‖ = 1 from (last_mem _).1]; simp
    have cx : c x ≠ 0 := by
      simp only [c,u,tx,inner_add_left,bn]; norm_num
    refine ⟨fun y v => twist (u y) (c y) (f y v),fun y v => g y (twist (u y) (conj (c y)) v),?_,?_⟩
    · intro v hv
      have bv : inner K (b x) v = 0 := hv (Fin.last j)
      dsimp only
      rw [fix v (fun i => hv i.castSucc)]
      simp [twist,u,tx,inner_add_left,bv]
    filter_upwards [hg,(cc x hg.self_of_nhds).eventually_ne cx] with y hy hn
    have cu : ContinuousAt u y := (ct y hy).add cb.continuousAt
    have hu : inner K (u y) (u y) = c y + conj (c y) := by
      unfold c u
      rw [inner_conj_symm]
      simp only [inner_add_left,inner_add_right,bn,t,hy.iso]
      ring
    have hn' : conj (c y) ≠ 0 := by simpa
    refine ⟨?_,?_,?_,?_,fun v w => (twist_inner hu hn _ _).trans (hy.iso v w),?_⟩
    · intro v
      have h := hy.cf v
      have U := cu.comp (f := Prod.fst) (continuousAt_fst (p := (y,v)))
      exact h.sub (((U.inner h).div ((cc y hy).comp (g := c) (f := Prod.fst) (continuousAt_fst (p := (y,v)))) hn).smul U)
    · intro v
      have U := cu.comp (f := Prod.fst) (continuousAt_fst (p := (y,v)))
      apply hy.cg.eval continuousAt_fst _ rfl
      exact continuousAt_snd.sub (((U.inner continuousAt_snd).div
        ((cc y hy).star.comp (g := fun z => star (c z)) (f := Prod.fst) (continuousAt_fst (p := (y,v)))) hn').smul U)
    · intro v
      exact (congrArg (g y) (twist_inv hu hn (f y v))).trans (hy.gf v)
    · intro v
      have hu' : inner K (u y) (u y) = conj (c y) + conj (conj (c y)) := by rw [hu,starRingEnd_apply,starRingEnd_apply,star_star,add_comm]
      simpa only [starRingEnd_apply,star_star,hy.fg _] using twist_inv hu' hn' v
    · intro i
      cases i using Fin.lastCases with
      | last =>
        change twist (u y) (c y) (t y) = -b y
        unfold twist
        rw [show inner K (u y) (t y) = c y from rfl, div_self hn,one_smul]
        simp [u]
      | cast i =>
        have hz := hy.iso (b x) ((drop (a x)).val i)
        rw [hy.col i,inner_neg_right,inner_eq_zero_symm.mpr ((last_mem (a x)).2 i)] at hz
        have h1 : inner K (t y) ((drop (a y)).val i) = 0 := neg_eq_zero.mp hz
        have h2 : inner K (b y) ((drop (a y)).val i) = 0 :=
          inner_eq_zero_symm.mpr ((last_mem (a y)).2 i)
        change twist _ _ (f y ((drop (a x)).val i)) = -((drop (a y)).val i)
        rw [hy.col i]
        simp [twist,u,inner_neg_right,inner_add_left,h1,h2]

def valid (a : V K N j) (v : Ambient K N) := ‖v‖ = 1 ∧ ∀ i, inner K (a.val i) v = 0

lemma valid_iff {x y : V K N j} {f g : V K N j → Ambient K N → Ambient K N}
    (h : Good id x f g y) (v : Ambient K N) : valid y (f y v) ↔ valid x v := by
  have norm : ‖f y v‖ = ‖v‖ := by rw [norm_eq_sqrt_re_inner (𝕜 := K), h.iso,
    ← norm_eq_sqrt_re_inner]
  unfold valid
  rw [norm]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have hh := h.iso (x.val i) v
  have hc : f y (x.val i) = -y.val i := h.col i
  rw [hc,inner_neg_left] at hh
  rw [← hh,neg_eq_zero]

lemma chart (x : V K N j) {d : ℕ} (hd : finrank ℝ K * (N-j) = d+1) :
    ∃ e : LocalChart (drop (K := K) (N := N) (j := j)) (Sphere (d+1)), x ∈ e.baseSet := by
  obtain ⟨b⟩ := model x hd
  obtain ⟨f,g,_,hg⟩ := transport id continuous_id x
  obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp hg
  let S := ↥(drop (K := K) (N := N) (j := j) ⁻¹' U)
  let a (z : S) : U := ⟨drop z.val,z.property⟩
  let w (z : S) : UnitComplement x := ⟨g (a z) (last z.val),by
    apply (valid_iff (hU _ (a z).property) _).mp
    rw [(hU _ (a z).property).fg _]
    exact last_mem _⟩
  let v (p : U × UnitComplement x) : UnitComplement p.1.val :=
    ⟨f p.1 p.2.val,(valid_iff (hU _ p.1.property) _).mpr p.2.property⟩
  let r (p : U × UnitComplement x) : S := ⟨join p.1.val (v p),by
    change drop _ ∈ U
    rw [drop_join]; exact p.1.property⟩
  have ca : Continuous a := (drop.continuous.comp continuous_subtype_val).subtype_mk _
  have cw : Continuous w := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (hU _ (a z).property).cg.eval (continuous_subtype_val.comp ca).continuousAt
      (last_cont.comp continuous_subtype_val).continuousAt rfl
  have cr : Continuous r := by
    apply Continuous.subtype_mk
    apply join_cont (v := v) (continuous_subtype_val.comp continuous_fst)
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (hU _ p.1.property).cf.eval (continuous_subtype_val.comp continuous_fst).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt rfl
  let e : S ≃ₜ U × UnitComplement x := {
    toFun := fun z => (a z,w z)
    invFun := r
    continuous_toFun := ca.prodMk cw
    continuous_invFun := cr
    left_inv := by
      intro z
      apply Subtype.ext
      apply extV (drop_join _ _)
      exact (last_join _ _).trans ((hU _ (a z).property).fg _)
    right_inv := by
      intro p
      apply Prod.ext
      · exact Subtype.ext (drop_join _ _)
      · apply Subtype.ext
        change g (drop (join p.1.val (v p))) (last (join p.1.val (v p))) = p.2.val
        rw [drop_join,last_join]
        exact (hU _ p.1.property).gf _ }
  exact ⟨⟨U,ho,e.trans ((Homeomorph.refl _).prodCongr b),fun _ => rfl⟩,hx⟩

lemma bundle {d : ℕ} (hd : finrank ℝ K * (N-j) = d+1) : BundleAt K N j d := by
  choose e he using fun x : V K N j => chart x hd
  let B : OrdinaryBundle (Sphere (d+1)) (V K N j) (V K N (j+1)) := {
    proj := drop
    continuous_proj := drop.continuous
    index := fun _ => PUnit.unit
    charts := fun _ => Set.univ
    constant_index := fun _ _ _ _ _ => Subsingleton.elim _ _
    covers := fun x => ⟨e x,Set.mem_univ _,he x⟩ }
  refine ⟨⟨B,rfl,V K N j,fun x => (e x).baseSet,?_,fun x =>
    ⟨PUnit.unit,e x,rfl,fun _ _ => rfl⟩⟩,fun a => ⟨fiberHomeo a,fun _ => rfl,model a hd⟩⟩
  exact paracompactNumerable _ (fun x => (e x).isOpen_baseSet) (fun x => ⟨x,he x⟩)

open P202.Topology

lemma transfer {X : Type} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y] {d : ℕ}
    (e : X ≃ₜ Y) (h : ConnectedBelow d Y) : ConnectedBelow d X := by
  refine ⟨h.1.map e.symm,fun hd => ?_,fun n hn x => ?_⟩
  · let := h.2.1 hd
    exact e.symm.pathConnectedSpace
  let f : PointedMap X Y x (e x) := ⟨⟨e,e.continuous⟩,rfl⟩
  let g : PointedMap Y X (e x) x := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_apply _⟩
  have inv : Function.LeftInverse (higherInduced n g) (higherInduced n f) := by
    intro z
    obtain ⟨a,rfl⟩ := cubeClass_surjective z
    change cubeClass (cubeMap g (cubeMap f a)) = cubeClass a
    apply congrArg cubeClass
    exact Subtype.ext (ContinuousMap.ext fun t => e.symm_apply_apply _)
  exact ⟨fun u v => inv.injective ((h.2.2 n hn _).elim _ _)⟩

lemma sphereConn (d : ℕ) : ConnectedBelow d (Sphere (d+1)) := by
  cases d with
  | zero => exact HSphereConn.zero.{0}.2.1
  | succ n =>
    obtain ⟨_,_,h⟩ := HSphereConn.sphere (n+1) (by omega)
    exact h

lemma first (K : Type) [RCLike K] (N d : ℕ) : ConnectedBelow d (V K N 0) := by
  let : Nonempty (V K N 0) := ⟨⟨Fin.elim0,by rw [orthonormal_iff_ite]; intro i; exact i.elim0⟩⟩
  have : Subsingleton (V K N 0) := ⟨fun _ _ => Subtype.ext (funext fun i => i.elim0)⟩
  refine ⟨inferInstance, fun _ => ?_,fun n _ x => ⟨fun u v => ?_⟩⟩
  · exact ⟨inferInstance,fun x y => by rw [Subsingleton.elim y x]⟩
  obtain ⟨a,rfl⟩ := cubeClass_surjective u
  obtain ⟨b,rfl⟩ := cubeClass_surjective v
  exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))

lemma serre {d : ℕ} (h : BundleAt K N j d) :
    C1_5.IsSerreFibration (drop (K := K) (N := N) (j := j)) := by
  obtain ⟨B,hB,hnum⟩ := h.1
  apply Covering.serre
  have H := (Covering.ordinary.{0,0} B hnum).2.2
  rw [hB] at H
  exact H

/- Exactness at components supplies path connectedness. In higher degrees
   every class comes from the fiber since the base group vanishes. -/
lemma step {d r : ℕ} (h : BundleAt K N j d) (le : d ≤ r)
    (base : ConnectedBelow r (V K N j)) : ConnectedBelow d (V K N (j+1)) := by
  have fibers (a : V K N j) : ConnectedBelow d {x : V K N (j+1) // drop x = a} := by
    obtain ⟨e,_,⟨b⟩⟩ := h.2 a
    exact transfer (e.trans b) (sphereConn d)
  obtain ⟨a⟩ := base.1
  obtain ⟨⟨x,_⟩⟩ := (fibers a).1
  refine ⟨⟨x⟩,?_,?_⟩
  · intro hd
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ex⟩ := C1_8.sequence drop (serre h) x
    have hb := (pathConnectedSpace_iff_zerothHomotopy.mp (base.2.1 (by omega))).2
    have hf := (pathConnectedSpace_iff_zerothHomotopy.mp ((fibers (drop x)).2.1 hd)).2
    refine pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk x⟩,⟨fun u v => ?_⟩⟩
    obtain ⟨b,rfl⟩ := (ex u).mpr (hb.elim _ _)
    obtain ⟨c,rfl⟩ := (ex v).mpr (hb.elim _ _)
    exact congrArg _ (hf.elim b c)
  intro n hn y
  obtain ⟨_,_,_,_,_,_,_,ex,_⟩ := C1_8.sequence drop (serre h) y
  have hb := base.2.2 n (by omega) (drop y)
  have hf := (fibers (drop y)).2.2 n hn (pt drop y)
  constructor
  intro u v
  obtain ⟨b,rfl⟩ := (ex n u).mpr (hb.elim _ _)
  obtain ⟨c,rfl⟩ := (ex n v).mpr (hb.elim _ _)
  exact congrArg _ (hf.elim b c)

lemma conn (K : Type) [RCLike K] (N j : ℕ) (hj : j ≤ N) :
    ConnectedBelow (finrank ℝ K * (N+1-j)-1) (V K N j) := by
  induction j with
  | zero => exact first _ _ _
  | succ j ih =>
    rw [show N+1-(j+1) = N-j by omega]
    have hpos : 0 < finrank ℝ K := finrank_pos
    have hp := Nat.mul_pos hpos (show 0 < N-j by omega)
    exact step (bundle (by omega)) (Nat.sub_le_sub_right
      (Nat.mul_le_mul_left _ (by omega)) _) (ih (by omega))

theorem prove_realStages : realStages := by
  intro N j hj
  constructor
  · apply bundle
    rw [finrank_self,one_mul]; omega
  simpa [show N+1-(j+1) = N-j by omega,Nat.sub_sub] using conn ℝ N (j+1) hj

theorem prove_complexStages : complexStages := by
  intro N j hj
  constructor
  · apply bundle
    rw [Complex.finrank_real_complex]; omega
  simpa [Complex.finrank_real_complex] using conn ℂ N (j+1) hj

theorem prove_relations : relations := by
  intro N j n h x
  have hs := serre (prove_realStages N j (by omega)).1
  obtain ⟨L,hl,_,_,_,hm,hk,ex,_⟩ := C1_8.sequence drop hs x
  refine ⟨fun a => (ex n a).mpr ?_,L,hl,hm n,hk n⟩
  have hb := conn ℝ N j (by omega)
  rw [finrank_self,one_mul] at hb
  exact (hb.2.2 n (by omega) (drop x)).elim _ _

open Grass Frames

lemma pair_inner (v w : Ambient K N) :
    pairing v.ofLp w.ofLp = inner K v w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/- The upstream sequence model may witness orthonormality at a smaller
   stage. Padding to the given stage preserves the pairing. -/
lemma padded (a : Stiefel K j ↑N) :
    (∀ x i, N ≤ i → a.eval x i = 0) ∧
    ∀ x y, pairing (n := N) (fun i => a.eval x i.val) (fun i => a.eval y i.val) =
      pairing x y := by
  obtain ⟨m,hm,hz,hp⟩ := a.orth
  have h := WithTop.coe_le_coe.mp hm
  refine ⟨fun x i hi => hz x i (h.trans hi),fun x y => ?_⟩
  rw [← hp]
  let f i := star (a.eval x i) * a.eval y i
  change (∑ i : Fin N, f i.val) = ∑ i : Fin m, f i.val
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  simp [f,hz y i (le_of_not_gt (fun lt => hi (Finset.mem_range.mpr lt)))]

def readFrame (a : Stiefel K j ↑N) : V K N j :=
  ⟨fun i => WithLp.toLp 2 (fun k => columns a i k.val),by
    rw [orthonormal_iff_ite]
    intro i l
    rw [← pair_inner]
    refine ((padded a).2 (Pi.single i 1) (Pi.single l 1)).trans ?_
    simp [pairing,Pi.single_apply,eq_comm]⟩

def pad : Ambient K N →ₗ[K] (ℕ → K) where
  toFun v i := if h : i < N then v ⟨i,h⟩ else 0
  map_add' v w := by funext i; by_cases h : i < N <;> simp [h]
  map_smul' c v := by funext i; by_cases h : i < N <;> simp [h]

@[simp] lemma pad_fin (v : Ambient K N) (i : Fin N) : pad v i.val = v i := by
  simp [pad,i.isLt]

def writeFrame (a : V K N j) : Stiefel K j ↑N where
  eval := pad.comp (Fintype.linearCombination K a.val)
  inj := by
    change Function.Injective (pad (N := N) ∘ Fintype.linearCombination K a.val)
    refine Function.Injective.comp (g := pad (N := N)) ?_ a.property.linearIndependent.fintypeLinearCombination_injective
    intro v w h
    apply PiLp.ext
    intro i
    simpa using congrFun h i.val
  orth := by
    refine ⟨N,le_rfl,fun x i hi => ?_,fun x y => ?_⟩
    · simp [pad,not_lt.mpr hi]
    simp only [LinearMap.comp_apply,pad_fin]
    rw [← show inner K (Fintype.linearCombination K a.val x)
        (Fintype.linearCombination K a.val y) = pairing x y by
          rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply]
          exact a.property.inner_sum x y Finset.univ]
    exact pair_inner _ _

lemma write_col (a : V K N j) (i : Fin j) : columns (writeFrame a) i = pad (a.val i) := by
  simp [columns,writeFrame,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]

theorem prove_comparison : comparison := by
  intro K _ N j
  refine ⟨{ toFun := readFrame
            invFun := writeFrame
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ },fun _ _ _ => rfl⟩
  · intro a
    have eq : (writeFrame (readFrame a)).eval = a.eval := by
      apply (Pi.basisFun K (Fin j)).ext
      intro i
      rw [Pi.basisFun_apply]
      change columns _ i = columns _ i
      rw [write_col]
      funext k
      by_cases hk : k < N
      · exact pad_fin _ ⟨k,hk⟩
      simp [pad,hk,columns,(padded a).1 _ k (le_of_not_gt hk)]
    generalize writeFrame (readFrame a) = b at *
    cases a; cases b; congr
  · intro a
    apply Subtype.ext
    funext i
    apply PiLp.ext
    intro k
    change columns (writeFrame a) i k.val = _
    rw [write_col,pad_fin]
  · have hc : Continuous (columns (𝕜 := K) (r := j) (s := ↑N)) := continuous_induced_dom
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun k => (continuous_apply k.val).comp ((continuous_apply i).comp hc)
  · apply continuous_induced_rng.mpr
    change Continuous (fun a : V K N j => columns (writeFrame a))
    apply continuous_pi
    intro i
    simp_rw [write_col]
    apply continuous_pi
    intro k
    by_cases hk : k < N
    · simpa [pad,hk,Function.comp_def] using (PiLp.continuous_apply 2 (fun _ : Fin N => K) ⟨k,hk⟩).comp
        ((continuous_apply i).comp (continuous_subtype_val (p := Orthonormal K)))
    simp [pad,hk]
    exact continuous_const

end JointTopology.Bundles.Stages
