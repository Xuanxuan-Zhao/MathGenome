import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseNested
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseTransverse
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Topology JointTopology SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.CurveConnectionData Filter
open scoped OnePoint unitInterval Topology
namespace IndexGeometry.TOP05.Nested.Proof
open CollapseSpec Transverse Thom Transport Transverse.Moving
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {L B X : Type} [TopologicalSpace L] [TopologicalSpace B] [TopologicalSpace X]
  {A : Normal L B} {D : Normal B X} {C : Normal L X}

theorem lifts : Nested.lifts := by
  intro transport L B _ _ _ A a V
  let := A.T.topologicalManifold.hausdorff
  let b : C(A.P.Total,B) := ⟨_, A.i.continuous.comp (proj_cont A.P)⟩
  let H : C(A.P.Total × I,B) :=
    ⟨fun z => a.j (fiberScale A.P z.2 z.1), a.j.continuous.comp
      ((scale_cont A.P).comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))⟩
  let K := range (fun x => A.P.point x 0)
  have h0 (z) : H (z,0) = b z := by
    change a.j (fiberScale A.P 0 z) = _
    rw [scale_zero,a.zero]; rfl
  have h1 (z) : H (z,1) = a.j z := by
    change a.j (fiberScale A.P 1 z) = _
    rw [← point_vector A.P z,scale_point,one_smul]
  have hK : ∀ z ∈ K, ∀ s t, H (z,s) = H (z,t) := by
    rintro _ ⟨x,rfl⟩ s t
    change a.j (fiberScale A.P _ (A.P.point x 0)) = a.j (fiberScale A.P _ (A.P.point x 0))
    rw [scale_point,scale_point,smul_zero,smul_zero]
  obtain ⟨T,E,op,eq,fix,_⟩ := transport V b a.j K H h0 h1 hK a.op
  exact ⟨⟨b,fun _ => rfl,E,op,T,eq,fun x v => (eq _ _).trans (fix _ ⟨x,rfl⟩ v)⟩⟩

section
variable (P : PlaneBundle ℝ L)

lemma radius_cont (m : P.Metric) : Continuous (fun z => Real.sqrt (normSq P m z)) := by
  apply Continuous.sqrt
  refine continuous_sigma_iff.mpr fun i => ?_
  let W := P.part i
  apply (m i).continuous.comp (f := fun y : W.Total => (⟨y.proj,y.snd,y.snd⟩ : (W.sum W).Total))
  exact (FiberBundle.Prod.isInducing_diag W.F W.E W.F W.E).continuous_iff.mpr
    (continuous_id.prodMk continuous_id)

lemma radius_scale (m : P.Metric) (z : P.Total) (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt (normSq P m (fiberScale P t z)) = t * Real.sqrt (normSq P m z) := by
  rcases z with ⟨k,x,v⟩
  let g := m k
  have comm (a b : (P.part k).E x) : g.inner x a b = g.inner x b a := by
    simpa using g.symm x a b
  change Real.sqrt (g.inner x (t • v) (t • v)) = t * Real.sqrt (g.inner x v v)
  rw [g.smul,comm,g.smul,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht]

lemma compression (r : P.Total → ℝ) (cr : Continuous r) (hr : ∀ z, 0 ≤ r z)
    (scale : ∀ z t, 0 ≤ t → r (fiberScale P t z) = t * r z) :
    ∃ e : P.Total ≃ₜ {z // r z < 1}, ∀ z, (e z).val = fiberScale P (1 + r z)⁻¹ z := by
  let f := fun z => fiberScale P (1 + r z)⁻¹ z
  have pos z := add_pos_of_pos_of_nonneg zero_lt_one (hr z)
  have gap (z) : 1 - r (f z) = (1 + r z)⁻¹ := by
    unfold f
    rw [scale _ _ (inv_nonneg.mpr (pos z).le)]
    have := pos z
    field_simp
    ring
  have small z : r (f z) < 1 := sub_pos.mp ((gap z).symm ▸ inv_pos.mpr (pos z) : 0 < 1 - r (f z))
  let U := {z // r z < 1}
  have rest (z : U) : 0 < 1 - r z.val := sub_pos.mpr z.property
  refine ⟨{ toFun := fun z => ⟨f z,small z⟩
            invFun := fun z => fiberScale P (1 - r z.val)⁻¹ z.val
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl⟩
  · intro z
    change fiberScale P (1 - r (f z))⁻¹ (f z) = _
    rw [gap]
    exact scale_inverse P (inv_ne_zero (pos z).ne') z
  · intro z
    apply Subtype.ext
    let w := fiberScale P (1 - r z.val)⁻¹ z.val
    have eq : 1 + r w = (1 - r z.val)⁻¹ := by
      unfold w
      rw [scale _ _ (inv_nonneg.mpr (rest z).le)]
      have := rest z
      field_simp
      ring
    change fiberScale P (1 + r w)⁻¹ w = z.val
    rw [eq]
    exact scale_inverse P (inv_ne_zero (rest z).ne') z.val
  · exact ((scale_cont P).comp (((continuous_const.add cr).inv₀
      (fun z => (pos z).ne')).prodMk continuous_id)).subtype_mk _
  · exact (scale_cont P).comp (((continuous_const.sub (cr.comp continuous_subtype_val)).inv₀
      (fun z => (rest z).ne')).prodMk continuous_subtype_val)
end

open private both_cont first second pair decompose first_pair second_pair pair_scale
  splitHomeo unpack_pair insert move tubeMap tube_open from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseTransverse

theorem radial : Nested.radial := by
  intro L _ P Q m n r
  let S := P.sum Q
  have cont := both_cont P Q
  have cb : Continuous (box P Q m n) :=
    ((radius_cont P m).comp cont.1).max ((radius_cont Q n).comp cont.2)
  have hb (z) : 0 ≤ box P Q m n z := le_max_of_le_left (Real.sqrt_nonneg _)
  have hs (z : S.Total) (t : ℝ) (ht : 0 ≤ t) :
      box P Q m n (fiberScale S t z) = t * box P Q m n z := by
    have eq (w) : box P Q m n w = max (Real.sqrt (normSq P m (first P Q w)))
        (Real.sqrt (normSq Q n (second P Q w))) := rfl
    obtain ⟨x,u,v,rfl⟩ := decompose P Q z
    unfold S
    rw [eq,eq,pair_scale,first_pair,second_pair,first_pair,second_pair,
      ← scale_point,← scale_point,radius_scale _ _ _ _ ht,radius_scale _ _ _ _ ht,
      mul_max_of_nonneg _ _ ht]
  obtain ⟨p,hp⟩ := compression S _ cb hb hs
  obtain ⟨q,hq⟩ := compression S _ (radius_cont S r) (fun _ => Real.sqrt_nonneg _) (radius_scale S r)
  exact ⟨p,q,fun z => ⟨hp z,hq z⟩⟩

lemma move_eq (V : PlaneBundle ℝ B) {x y : B} (h : x = y) (v : V.Fiber x) :
    move V h v = Eq.ndrec (motive := V.Fiber) v h := by subst y; rfl

lemma insertion {a : Tube A} {V : PlaneBundle ℝ B} (p : Lift a V) :
    Insertion p (tubeMap p) := by
  refine ⟨tube_open p,splitHomeo p,rfl,?_⟩
  intro x u v
  exact (unpack_pair p x u v).trans (congrArg ((V.pullback p.origin).point (A.P.point x u))
    (move_eq V (p.base (A.P.point x u)).symm v))

theorem insertions : Nested.insertions := by
  intro L B _ _ A a V p
  exact ⟨_,insertion p⟩

open SmoothManifolds.FrameData SmoothManifolds.AtlasData SmoothManifolds.MapData
open P202.ConnectionData

lemma test {k : ℕ} (C : Normal L X) (x : L) (R : X → Euclidean k)
    (hr : VectorSmoothAt C.T.smoothStructure.val R (C.i x))
    (hz : ∀ᶠ y in 𝓝 x, R (C.i y) = 0) :
    ∃ f : C.P.Fiber x →ₗ[ℝ] Euclidean k,
      ∀ c v, ClassOf C x c v → HasDerivAt (R ∘ c) (f v) 0 := by
  obtain ⟨g,hg⟩ := (C.q x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (C.onto x))
  let r := fun (j : Fin k) (y : X) => R y j
  let d := fun j => scalarDerivative C.T (r j) (C.i x)
  refine ⟨LinearMap.pi (fun j => (d j).comp g),?_⟩
  rintro c v ⟨e,w,hw,rfl⟩
  let u := shift C.T e w
  apply hasDerivAt_pi.mpr
  intro j
  have h : VectorSmoothAt C.T.smoothStructure.val (r j) (C.i x) :=
    hr.postcomp (ContinuousLinearMap.proj j).contDiff
  have hh : u - g (C.q x u) ∈ LinearMap.range (C.di x) := by
    rw [← C.ker,LinearMap.mem_ker,map_sub (C.q x) u (g (C.q x u)),← LinearMap.comp_apply (C.q x) g,hg,LinearMap.id_apply,sub_self]
  obtain ⟨b,hb⟩ := hh
  have he : d j (C.di x b) = 0 := by
    have hs := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr h
    have he : Germ.ofFun (r j) = (scalarGerm C.T (r j) (C.i x)).val := by
      simp only [scalarGerm,dite_eq_left hs]
    have hf : Germ.ofFun (r j ∘ C.i) = (0 : SmoothGerm C.S x).val :=
      Germ.coe_eq.mpr (hz.mono fun y hy => congrFun hy j)
    exact (C.diff x b _ _ (r j) he hf).trans (map_zero b.val)
  rw [hb,map_sub (d j) u (g (C.q x u)),sub_eq_zero] at he
  change HasDerivAt (r j ∘ c) (d j (g (C.q x u))) 0
  rw [← he]
  exact scalar_along C.T hw e (r j) h

lemma change_smooth {m n k : ℕ} {S : SmoothManifold m .euclidean X}
    {T : SmoothManifold n .euclidean X} (h : m = n) (e : HEq S T)
    {f : X → Euclidean k} {x : X} (hf : VectorSmoothAt S.smoothStructure.val f x) :
    VectorSmoothAt T.smoothStructure.val f x := by
  subst n; cases eq_of_heq e; exact hf

lemma change_velocity {m n : ℕ} {S : SmoothManifold m .euclidean X}
    {T : SmoothManifold n .euclidean X} (h : m = n) (e : HEq S T)
    {c : ℝ → X} {w : TangentSpace S (c 0)} (hw : HasVelocityWithinAt S c univ 0 w) :
    ∃ u, HasVelocityWithinAt T c univ 0 u := by
  subst n; cases eq_of_heq e; exact ⟨w,hw⟩

section
variable (a : Tube A) (d : Tube D) (C : Normal L X)
  (hm : A.m = D.n) (hT : HEq A.T D.S) (hk : D.m = C.m) (hX : HEq D.T C.T)
  (h : ∀ x, C.i x = D.i (A.i x))
include hm hT hk hX h in
lemma inner_class (x : L) (u : A.P.Fiber x) :
    ∃ v, ClassOf C x (fun t => D.i (a.j (A.P.point x (t • u)))) v := by
  obtain ⟨e,w,hw,_⟩ := a.normalized x u
  obtain ⟨z,hz⟩ := change_velocity hm hT hw
  obtain ⟨y,hy⟩ := change_velocity hk hX
    (P202.Geometry.GaussLemma.velocity_smooth_postcomposition D.i D.emb.1 (mem_univ _) hz)
  exact ⟨_,(congrArg D.i e).trans (h x).symm,y,hy,rfl⟩

include hk hX h in
lemma outer_class (x : L) (u : D.P.Fiber (A.i x)) :
    ∃ v, ClassOf C x (fun t => d.j (D.P.point (A.i x) (t • u))) v := by
  obtain ⟨e,w,hw,_⟩ := d.normalized (A.i x) u
  obtain ⟨y,hy⟩ := change_velocity hk hX hw
  exact ⟨_,e.trans (h x).symm,y,hy,rfl⟩

variable [Nonempty A.P.Total] [Nonempty D.P.Total]
def baseCoord (i : A.ι) (y : X) := coord a i (d.back y).proj

include hm hT hk hX h in
lemma base_smooth (x : L) (i : A.ι) (hi : x ∈ A.bundle.baseSet i) :
    VectorSmoothAt C.T.smoothStructure.val (baseCoord a d i) (C.i x) := by
  rw [h]
  apply change_smooth hk hX
  have hp := SmoothManifolds.manifoldContDiffAt_comp
    D.bundle.totalManifold.smoothStructure.property.1.1 (back_smooth d (A.i x))
    (D.bundle.projection_smooth _)
  refine VectorSmoothAt.comp (f := coord a i) D.S.smoothStructure.property.1.1 ?_ hp
  rw [back_zero]
  exact change_smooth hm hT (coord_smooth a i x hi)
end
section
variable (a : Tube A) (d : Tube D) (C : Normal L X)
  (hm : A.m = D.n) (hT : HEq A.T D.S) (hk : D.m = C.m) (hX : HEq D.T C.T)
  (h : ∀ x, C.i x = D.i (A.i x))

def Inner (x : L) (u : A.P.Fiber x) (w : C.P.Fiber x) :=
  ClassOf C x (fun t => D.i (a.j (A.P.point x (t • u)))) w

def Outer (A : Normal L B) (x : L) (v : D.P.Fiber (A.i x)) (w : C.P.Fiber x) :=
  ClassOf C x (fun t => d.j (D.P.point (A.i x) (t • v))) w

abbrev Two (A : Normal L B) (D : Normal B X) (x : L) :=
  A.P.Fiber x × D.P.Fiber (A.i x)

def Reads (x : L) (f : C.P.Fiber x →ₗ[ℝ] Two A D x) :=
  (∀ u w, Inner (D := D) a C x u w → f w = (u,0)) ∧
  (∀ v w, Outer d C A x v w → f w = (0,v))

variable [Nonempty A.P.Total] [Nonempty D.P.Total]
include hm hT hk hX h in
lemma read_coordinates (x : L) (i : A.ι) (j : D.ι) (hi : x ∈ A.bundle.baseSet i)
    (hj : A.i x ∈ D.bundle.baseSet j) :
    ∃ f, Reads a d C x f ∧ ∀ c v, ClassOf C x c v →
      HasDerivAt (baseCoord a d i ∘ c) (frameInv A i x hi (f v).1) 0 ∧
      HasDerivAt (coord d j ∘ c) (frameInv D j (A.i x) hj (f v).2) 0 := by
  obtain ⟨p,hp⟩ := test C x _ (base_smooth a d C hm hT hk hX h x i hi) (by
    filter_upwards [(base_open A i).mem_nhds hi] with y hy
    rw [h,baseCoord,back_zero]
    exact coord_zero a i y hy)
  have hs : VectorSmoothAt C.T.smoothStructure.val (coord d j) (C.i x) := by
    rw [h]
    exact change_smooth hk hX (coord_smooth d j _ hj)
  obtain ⟨q,hq⟩ := test C x _ hs (by
    filter_upwards [((base_open D j).preimage A.i.continuous).mem_nhds hj] with y hy
    rw [h]; exact coord_zero d j _ hy)
  let U := frameInv A i x hi
  let V := frameInv D j (A.i x) hj
  let f := (U.symm.toLinearMap.comp p).prod (V.symm.toLinearMap.comp q)
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro u w hw
    have ep : p w = U u := by
      apply (hp _ w hw).unique
      have ht : HasDerivAt (fun t : ℝ => t • U u) (U u) 0 := by
        simpa using (hasDerivAt_id' (0:ℝ)).smul_const (U u)
      exact ht.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        rw [Function.comp_apply,baseCoord,back_zero]
        exact (coord_point a i x hi _).trans (map_smul U t u))
    have eq : q w = 0 := by
      apply (hq _ w hw).unique
      apply (hasDerivAt_const (0:ℝ) (0 : Euclidean (D.m-D.n))).congr_of_eventuallyEq
      obtain ⟨e,z,hz,_⟩ := a.normalized x u
      have hc := (continuousWithinAt_univ _ _).mp hz.1
      filter_upwards [hc.preimage_mem_nhds ((base_open D j).mem_nhds (by simpa only [zero_smul,a.zero] using hj))] with t ht
      exact coord_zero d j _ ht
    change (U.symm (p w), V.symm (q w)) = _
    rw [ep,eq,LinearEquiv.symm_apply_apply,map_zero]
  · intro v w hw
    have ep : p w = 0 := by
      apply (hp _ w hw).unique
      apply (hasDerivAt_const (0:ℝ) (0 : Euclidean (A.m-A.n))).congr_of_eventuallyEq
      exact Eventually.of_forall fun t => by
        rw [Function.comp_apply,baseCoord,back_point]
        exact coord_zero a i x hi
    have eq : q w = V v := by
      apply (hq _ w hw).unique
      have ht : HasDerivAt (fun t : ℝ => t • V v) (V v) 0 := by
        simpa using (hasDerivAt_id' (0:ℝ)).smul_const (V v)
      exact ht.congr_of_eventuallyEq (Eventually.of_forall fun t =>
        (coord_point d j _ hj _).trans (map_smul V t v))
    change (U.symm (p w), V.symm (q w)) = _
    rw [ep,eq,LinearEquiv.symm_apply_apply,map_zero]
  · intro c v hv
    change HasDerivAt _ (U (U.symm (p v))) _ ∧ HasDerivAt _ (V (V.symm (q v))) _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact ⟨hp _ _ hv,hq _ _ hv⟩
end

lemma dimension (A : Normal L B) (x : L) :
    FiniteDimensional ℝ (A.P.Fiber x) ∧ Module.finrank ℝ (A.P.Fiber x) = A.m - A.n := by
  obtain ⟨i,hi⟩ := A.bundle.covers x
  let e := frameInv A i x hi
  exact ⟨e.symm.finiteDimensional,e.finrank_eq.trans (by rw [Module.finrank_pi,Fintype.card_fin])⟩

section
variable (a : Tube A) (d : Tube D) (C : Normal L X)
  (hm : A.m = D.n) (hT : HEq A.T D.S) (hn : A.n = C.n)
  (hk : D.m = C.m) (hX : HEq D.T C.T)
  (h : ∀ x, C.i x = D.i (A.i x))

include hm hT hn hk hX h in
lemma splitting : ∃ s, Splitting a d C s := by
  suffices H : ∀ x, ∃ e : C.P.Fiber x ≃ₗ[ℝ] Two A D x,
      (∀ u, Inner (D := D) a C x u (e.symm (u,0))) ∧
      (∀ v, Outer d C A x v (e.symm (0,v))) by
    choose s hs using H
    exact ⟨s,hs⟩
  intro x
  let : Nonempty A.P.Total := ⟨A.P.point x 0⟩
  let : Nonempty D.P.Total := ⟨D.P.point (A.i x) 0⟩
  obtain ⟨i,hi⟩ := A.bundle.covers x
  obtain ⟨j,hj⟩ := D.bundle.covers (A.i x)
  obtain ⟨f,hf,_⟩ := read_coordinates a d C hm hT hk hX h x i j hi hj
  have sur : Function.Surjective f := by
    rintro ⟨u,v⟩
    obtain ⟨w,hw⟩ := inner_class a C hm hT hk hX h x u
    obtain ⟨z,hz⟩ := outer_class d C hk hX h x v
    exact ⟨w+z,by rw [map_add,hf.1 u w hw,hf.2 v z hz]; simp⟩
  obtain ⟨fa,ea⟩ := dimension A x
  obtain ⟨fd,ed⟩ := dimension D (A.i x)
  obtain ⟨fc,ec⟩ := dimension C x
  have eq : Module.finrank ℝ (C.P.Fiber x) = Module.finrank ℝ (Two A D x) := by
    apply le_antisymm _ (LinearMap.finrank_le_finrank_of_surjective sur)
    unfold Two
    rw [Module.finrank_prod,ea,ed,ec]
    omega
  let e := LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur,sur⟩
  refine ⟨e,?_,?_⟩
  · intro u
    obtain ⟨w,hw⟩ := inner_class a C hm hT hk hX h x u
    rw [show e.symm (u,0) = w from e.symm_apply_eq.mpr (hf.1 u w hw).symm]
    exact hw
  · intro v
    obtain ⟨z,hz⟩ := outer_class d C hk hX h x v
    rw [show e.symm (0,v) = z from e.symm_apply_eq.mpr (hf.2 v z hz).symm]
    exact hz

variable [Nonempty A.P.Total] [Nonempty D.P.Total]
include hm hT hk hX h in
lemma derivative (c : Tube C) (s : ∀ x, C.P.Fiber x ≃ₗ[ℝ] Two A D x)
    (hs : Splitting a d C s) (x : L) (i : A.ι) (j : D.ι)
    (hi : x ∈ A.bundle.baseSet i) (hj : A.i x ∈ D.bundle.baseSet j) (v : C.P.Fiber x) :
    let γ := fun t : ℝ => c.j (C.P.point x (t • v))
    HasDerivAt (baseCoord a d i ∘ γ) (frameInv A i x hi (s x v).1) 0 ∧
      HasDerivAt (coord d j ∘ γ) (frameInv D j (A.i x) hj (s x v).2) 0 := by
  obtain ⟨f,hf,hd⟩ := read_coordinates a d C hm hT hk hX h x i j hi hj
  have aux (u : A.P.Fiber x) (w : D.P.Fiber (A.i x)) : f ((s x).symm (u,w)) = (u,w) := by
    conv_lhs => rw [show (u,w) = (u,0) + (0,w) by simp,map_add,map_add,
      hf.1 u _ ((hs x).1 u),hf.2 w _ ((hs x).2 w)]
    simp
  have eq : f v = s x v := by
    simpa using aux (s x v).1 (s x v).2
  rw [← eq]
  exact hd _ _ (c.normalized x v)
end

open private join join_cont act unact_cont tube_fixed tube_pair move_point point_inj
  pair_zero tube_zero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseTransverse

variable {Z : Type} [TopologicalSpace Z]

def Track (P : PlaneBundle ℝ L) (f : Z → P.Total) (g : I × Z → P.Total) : Prop :=
  ∃ (k : ℕ) (b : I × Z → L) (e : ∀ q, Euclidean k ≃ₗ[ℝ] P.Fiber (b q))
    (F J : Z → ℝ → Euclidean k),
    Continuous (fun q : (I × Z) × Euclidean k => P.point (b q.1) (e q.1 q.2)) ∧
    (∀ z, F z 0 = 0) ∧ (∀ z t, t ∈ I → HasDerivAt (F z) (J z t) t) ∧
    Continuous (fun q : Z × I => J q.1 q.2) ∧
    (∀ z, f z = P.point (b (0,z)) (e (0,z) (J z 0))) ∧
    (∀ q, g q = P.point (b q) (e q (F q.2 q.1)))

lemma Track.pull {P : PlaneBundle ℝ L} {f : Z → P.Total} {g : I × Z → P.Total}
    (h : Track P f g) {Y : Type} [TopologicalSpace Y] (i : Y → Z) (ci : Continuous i) :
    Track P (f ∘ i) (g ∘ Prod.map id i) := by
  obtain ⟨k,b,e,F,J,ce,hz,hd,cj,h0,h1⟩ := h
  let q := Prod.map (id : I → I) i
  exact ⟨k,b ∘ q,fun x => e (q x),F ∘ i,J ∘ i,
    ce.comp ((continuous_id.prodMap ci).prodMap continuous_id),fun z => hz (i z),
    fun z => hd (i z),cj.comp (ci.prodMap continuous_id),fun z => h0 (i z),fun z => h1 (q z)⟩

section
variable {a : Tube A} {V : PlaneBundle ℝ B} (p : Lift a V)

lemma combine_zero {x y : L} (u : A.P.Fiber x) (v : V.Fiber (A.i x))
    (w : A.P.Fiber y) (b : B) (l : V.Fiber b)
    (hu : A.P.point x u = A.P.point y w) (hv : V.point (A.i x) v = V.point b l)
    (h : b = a.j (A.P.point y 0)) :
    pair A.P (V.pullback A.i) x u v = pair A.P (V.pullback A.i) y w
      ((act p (A.P.point y 0)).symm (move V h l)) := by
  have hy : x = y := congrArg A.P.proj hu
  subst y
  have hw := point_inj _ _ hu
  subst w
  apply congrArg (pair A.P (V.pullback A.i) x u)
  apply (point_inj V (A.i x))
  rw [hv,← tube_fixed p,tube_pair]
  rw [LinearEquiv.apply_symm_apply,move_point]

lemma combine (x : Z → L) (u : ∀ z, A.P.Fiber (x z)) (v : ∀ z, V.Fiber (A.i (x z)))
    (y : I × Z → A.P.Total) (w : I × Z → V.Total)
    (cy : Continuous y)
    (hy : Track A.P (fun z => A.P.point (x z) (u z)) y)
    (hw : Track V (fun z => V.point (A.i (x z)) (v z)) w)
    (comm : ∀ q, V.proj (w q) = a.j (y q)) :
    ∃ g, Track (SumOver A V) (fun z => pair A.P (V.pullback A.i) (x z) (u z) (v z)) g ∧
      ∀ q, tubeMap p (g q) = w q := by
  obtain ⟨k,b,e,F,J,ce,hz,hd,cj,h0,h1⟩ := hy
  obtain ⟨l,c,r,G,K,cr,gz,gd,ck,g0,g1⟩ := hw
  have cb : Continuous b := ((proj_cont A.P).comp cy).congr fun q => congrArg A.P.proj (h1 q)
  have he (q) : c q = a.j (y q) := (congrArg V.proj (g1 q)).symm.trans (comm q)
  let β := fun q => ((r q).trans (move V (he q))).trans (act p (y q)).symm
  let M := Euclidean k × Euclidean l
  let n := Module.finrank ℝ M
  let R : M ≃L[ℝ] Euclidean n := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_pi,Fintype.card_fin])
  have byq (q) : A.P.proj (y q) = b q := congrArg A.P.proj (h1 q)
  let α := fun q => (β q).trans (move V (congrArg A.i (byq q)))
  let E := fun q => (R.symm.toLinearEquiv.trans ((e q).prodCongr (α q))).trans
    (join A.P (V.pullback A.i) (b q))
  have ev (q : I × Z) (s : Euclidean k) (t : Euclidean l) :
      E q (R (s,t)) = join A.P (V.pullback A.i) (b q) (e q s, α q t) :=
    congrArg (fun z : M => join A.P (V.pullback A.i) (b q) (e q z.1, α q z.2))
      (R.symm_apply_apply (s,t))
  let g := fun q : I × Z => pair A.P (V.pullback A.i) (b q) (e q (F q.2 q.1)) (α q (G q.2 q.1))
  have aux (q : I × Z) (z : A.P.Total) (hz' : z = A.P.point (b q) (e q (F q.2 q.1)))
      (h : c q = a.j z) (hb : A.P.proj z = b q) (t : Euclidean l) :
      move V (congrArg A.i hb) ((act p z).symm (move V h (r q t))) =
        (act p (A.P.point (b q) (e q (F q.2 q.1)))).symm
          (move V (h.trans (congrArg a.j hz')) (r q t)) := by subst z; rfl
  refine ⟨g,⟨n,b,E,fun z t => R (F z t,G z t),fun z t => R (J z t,K z t),
    ?_,?_,?_,?_,?_,?_⟩,?_⟩
  · let s := fun q : (I × Z) × Euclidean n => (R.symm q.2).1
    let t := fun q : (I × Z) × Euclidean n => (R.symm q.2).2
    have cs : Continuous s := (R.symm.continuous.comp continuous_snd).fst
    have ct : Continuous t := (R.symm.continuous.comp continuous_snd).snd
    have hc := cb.comp (continuous_fst (Y := Euclidean n))
    apply (join_cont A.P (V.pullback A.i) _ hc (fun q => e q.1 (s q)) (fun q => α q.1 (t q))).mpr
    refine ⟨ce.comp (continuous_fst.prodMk cs),(pull_cont V A.i _ hc _).mpr ?_⟩
    have hβ := unact_cont p _ (cy.comp (continuous_fst (Y := Euclidean n)))
      (fun q => move V (he q.1) (r q.1 (t q)))
      ((cr.comp (continuous_fst.prodMk ct)).congr fun q => (move_point V (he q.1) _).symm)
    exact hβ.congr fun q => (move_point V (congrArg A.i (byq q.1)) _).symm
  · intro z; dsimp only; rw [hz,gz]; exact map_zero R
  · intro z t ht
    exact R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hd z t ht).prodMk (gd z t ht))
  · exact R.continuous.comp (cj.prodMk ck)
  · intro z
    dsimp only
    rw [ev]
    have ha : α (0,z) (K z 0) = _ := aux (0,z) _ (h1 _) (he _) (byq _) (K z 0)
    change α (0,z) (K z 0) = (act p (A.P.point (b (0,z)) (e (0,z) (F z 0)))).symm _ at ha
    rw [ha]
    have zero_case (w' : A.P.Fiber (b (0,z))) (hw' : w' = 0)
        (hh : c (0,z) = a.j (A.P.point (b (0,z)) w')) :
        pair A.P (V.pullback A.i) (x z) (u z) (v z) =
          pair A.P (V.pullback A.i) (b (0,z)) (e (0,z) (J z 0))
          ((act p (A.P.point (b (0,z)) w')).symm (move V hh (r (0,z) (K z 0)))) := by
      subst w'
      exact combine_zero p _ _ _ _ _ (h0 z) (g0 z) hh
    exact zero_case (e (0,z) (F z 0)) (by rw [hz,map_zero]) _
  · intro q; dsimp only; rw [ev]; rfl
  · intro q
    unfold g
    rw [tube_pair,g1]
    have ha : α q (G q.2 q.1) = _ := aux q _ (h1 _) (he _) (byq _) (G q.2 q.1)
    rw [ha,LinearEquiv.apply_symm_apply,move_point]
end
-- Local neighborhoods on which both successive inverse functions have smooth coordinates.
def ray (c : Tube C) (z : C.P.Total) (t : ℝ) := c.j (fiberScale C.P t z)

lemma ray_start (c : Tube C) (z : C.P.Total) : ray c z 0 = C.i (C.P.proj z) := by
  rw [ray,scale_zero,c.zero]

variable {Y : Type} [TopologicalSpace Y] {N : Normal Y B}
def Window [Nonempty N.P.Total] (c : Tube C) (R : X → B) (a : Tube N) (i : N.ι)
    (U : Set C.P.Total) : Prop :=
  ∃ J : C.P.Total × ℝ → Euclidean (N.m-N.n), ∀ z ∈ U, ∀ t : I,
    R (ray c z t) ∈ a.j '' (N.P.proj ⁻¹' N.bundle.baseSet i) ∧
    HasDerivAt (fun s => coord a i (R (ray c z s))) (J (z,t)) t ∧ ContinuousAt J (z,t.val)

section
variable [Nonempty N.P.Total]
lemma window (c : Tube C) (R : X → B) (a : Tube N) (x : L) (y : Y) (i : N.ι)
    (hi : y ∈ N.bundle.baseSet i) (he : R (C.i x) = N.i y) (hc : ContinuousAt R (C.i x))
    (hs : VectorSmoothAt C.T.smoothStructure.val (coord a i ∘ R) (C.i x)) :
    ∃ U, IsOpen U ∧ C.P.point x 0 ∈ U ∧ Window c R a i U := by
  have sm : VectorSmoothAt C.bundle.totalManifold.smoothStructure.val
      (((coord a i ∘ R) ∘ c.j) ∘ C.model.total) (⟨x,0⟩ : C.Z) := by
    refine VectorSmoothAt.comp (f := coord a i ∘ R) (g := c.j ∘ C.model.total)
      C.T.smoothStructure.property.1.1 ?_ (c.smooth _)
    rw [Function.comp_apply,C.model.formula,map_zero,c.zero]; exact hs
  obtain ⟨U,ho,hx,J,hJ⟩ := smooth_rays C _ x sm
  let H := a.j '' (N.P.proj ⁻¹' N.bundle.baseSet i)
  have oh : IsOpen H := a.op.isOpenMap _ ((base_open N i).preimage (proj_cont N.P))
  have hh : R (C.i x) ∈ H := ⟨N.P.point y 0,hi,(a.zero y).trans he.symm⟩
  have nh : (R ∘ c.j) ⁻¹' H ∈ 𝓝 (C.P.point x 0) := by
    refine c.j.continuous.continuousAt.preimage_mem_nhds (t := R ⁻¹' H) ?_
    rw [c.zero]; exact hc.preimage_mem_nhds (oh.mem_nhds hh)
  obtain ⟨W,sub,ow,mw⟩ := mem_nhds_iff.mp nh
  obtain ⟨V,hv,hz,hv'⟩ := shrink_rays C.P x _ (ho.inter ow) ⟨hx,mw⟩
  exact ⟨V,hv,hz,J,fun z hz t => ⟨sub (hv' z hz t).2,hJ z t (hv' z hz t).1⟩⟩
end

lemma window_track [Nonempty N.P.Total] (c : Tube C) (R : X → B) (a : Tube N) (i : N.ι)
    {U : Set C.P.Total} (W : Window c R a i U)
    (z : Z → C.P.Total) (cz : Continuous z) (hz : ∀ q, z q ∈ U)
    (x : Z → Y) (v : ∀ q, N.P.Fiber (x q))
    (he : ∀ q, R (C.i (C.P.proj (z q))) = N.i (x q))
    (cp : Continuous (fun q : I × Z => R (ray c (z q.2) q.1)))
    (der : ∀ q (h : x q ∈ N.bundle.baseSet i),
      HasDerivAt (fun t => coord a i (R (ray c (z q) t))) (frameInv N i _ h (v q)) 0) :
    ∃ y : I × Z → N.P.Total, Continuous y ∧ Track N.P (fun q => N.P.point (x q) (v q)) y ∧
      ∀ q, a.j (y q) = R (ray c (z q.2) q.1) := by
  obtain ⟨J,hJ⟩ := W
  let p := fun q : I × Z => R (ray c (z q.2) q.1)
  have hp (q : I × Z) : p q ∈ a.j '' (N.P.proj ⁻¹' N.bundle.baseSet i) :=
    (hJ _ (hz q.2) q.1).1
  let b := center a ∘ p
  have cb := center_cont a p cp (fun q => image_subset_range _ _ (hp q))
  have hb (q) : b q ∈ N.bundle.baseSet i := center_mem a (hp q)
  let F := fun q t => coord a i (R (ray c (z q) t))
  let y := fun q : I × Z => N.P.point (b q) ((frameInv N i _ (hb q)).symm (F q.2 q.1))
  have eq (q) : a.j (y q) = p q := by
    have hh : collapse a.j ↑(p q) = ↑(y q) := coord_collapse a (hp q)
    obtain ⟨w,hw⟩ := image_subset_range _ _ (hp q)
    rw [← hw,collapse_inside a.op.injective] at hh
    exact (congrArg a.j (OnePoint.coe_eq_coe.mp hh).symm).trans hw
  have h0 (q) : R (ray c (z q) 0) = N.i (x q) := by rw [ray_start,he]
  have bx (q) : b (0,q) = x q := by
    change center a (R (ray c (z q) 0)) = _
    rw [h0,← a.zero,center_j]; rfl
  refine ⟨y,a.op.isInducing.continuous_iff.mpr (cp.congr fun q => (eq q).symm),
    ⟨_,b,fun q => (frameInv N i _ (hb q)).symm,F,fun q t => J (z q,t),
      frame_cont N i b cb hb,?_,fun q t ht => (hJ _ (hz q) ⟨t,ht⟩).2.1,?_,?_,fun _ => rfl⟩,eq⟩
  · intro q
    have hx : x q ∈ N.bundle.baseSet i := (bx q) ▸ hb (0,q)
    rw [show F q 0 = coord a i (N.i (x q)) from congrArg (coord a i) (h0 q),coord_zero a i _ hx]
  · exact continuous_iff_continuousAt.mpr fun q =>
      (hJ _ (hz q.1) q.2).2.2.comp (f := Prod.map z (Subtype.val : I → ℝ))
        (cz.prodMap continuous_subtype_val).continuousAt
  · intro q
    exact recover i _ _ (bx q) (hb _) _ _ fun hx =>
      (hJ _ (hz q) 0).2.1.unique (der q hx)

section
variable (a : Tube A) (d : Tube D) (c : Tube C)
  (hm : A.m = D.n) (hT : HEq A.T D.S)
  (hk : D.m = C.m) (hX : HEq D.T C.T)
  (h : ∀ x, C.i x = D.i (A.i x))
  (s : ∀ x, C.P.Fiber x ≃ₗ[ℝ] Two A D x) (hs : Splitting a d C s)

def TwoTracks (U : Set C.P.Total) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (x : Z → L) (v : ∀ z, C.P.Fiber (x z)),
    let z := fun q => C.P.point (x q) (v q)
    Continuous z → (∀ q, z q ∈ U) →
    ∃ (y : I × Z → A.P.Total) (w : I × Z → D.P.Total), Continuous y ∧ Continuous w ∧
      Track A.P (fun q => A.P.point (x q) (s _ (v q)).1) y ∧
      Track D.P (fun q => D.P.point (A.i (x q)) (s _ (v q)).2) w ∧
      (∀ q, D.P.proj (w q) = a.j (y q)) ∧ ∀ q, d.j (w q) = ray c (z q.2) q.1

include hm hT hk hX h hs in
lemma neighborhoods (x : L) :
    ∃ U, IsOpen U ∧ C.P.point x 0 ∈ U ∧ TwoTracks a d c s U := by
  let : Nonempty A.P.Total := ⟨A.P.point x 0⟩
  let : Nonempty D.P.Total := ⟨D.P.point (A.i x) 0⟩
  let R := fun y => (d.back y).proj
  have hr (z) : R (C.i z) = A.i z := by unfold R; rw [h,back_zero]
  have rt (z) : R (d.j z) = D.P.proj z := by
    obtain ⟨y,v,rfl⟩ : ∃ y v, z = D.P.point y v := ⟨_,_,(point_vector _ z).symm⟩
    unfold R; rw [back_point]; rfl
  have rc : ContinuousAt R (C.i x) := by
    rw [h]
    exact (D.bundle.projection_smooth _).1.comp (back_smooth d _).1
  obtain ⟨i,hi⟩ := A.bundle.covers x
  obtain ⟨j,hj⟩ := D.bundle.covers (A.i x)
  obtain ⟨U,ho,hu,wu⟩ := window c R a x x i hi (hr x) rc (base_smooth a d C hm hT hk hX h x i hi)
  obtain ⟨V,hv,hx,wv⟩ := window c id d x (A.i x) j hj (h x) continuousAt_id (by
    rw [h]; exact change_smooth hk hX (coord_smooth d j _ hj))
  refine ⟨U ∩ V,ho.inter hv,⟨hu,hx⟩,?_⟩
  intro Z _ b v z cz sub
  have cp : Continuous (fun q : I × Z => ray c (z q.2) q.1) :=
    c.j.continuous.comp ((scale_cont C.P).comp (continuous_subtype_val.prodMap cz))
  obtain ⟨w,cw,tw,ew⟩ := window_track c id d j wv z cz (fun q => (sub q).2)
    (fun q => A.i (b q)) (fun q => (s _ (v q)).2) (fun q => h _) cp (fun q hj' => by
      obtain ⟨i',hi'⟩ := A.bundle.covers (b q)
      exact (derivative a d C hm hT hk hX h c s hs (b q) i' j hi' hj' (v q)).2)
  have eq (q : I × Z) : D.P.proj (w q) = R (ray c (z q.2) q.1) :=
    (rt (w q)).symm.trans (congrArg R (ew q))
  obtain ⟨y,cy,ty,ey⟩ := window_track c R a i wu z cz (fun q => (sub q).1) b
    (fun q => (s _ (v q)).1) (fun q => hr _) (((proj_cont _).comp cw).congr eq)
    (fun q hi' => by
      obtain ⟨j',hj'⟩ := D.bundle.covers (A.i (b q))
      exact (derivative a d C hm hT hk hX h c s hs (b q) i j' hi' hj' (v q)).1)
  exact ⟨y,w,cy,cw,ty,tw,fun q => (eq q).trans (ey q).symm,ew⟩
end

open private hausdorff localCompact zero_all from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseTransverse

section General
variable (P Q : PlaneBundle ℝ L) (e : P.Total → X) (k : Q.Total → X)
  (l : P.Total → Q.Total)

def Patch (U : Set P.Total) : Prop :=
  ∃ g : I × U → Q.Total, Track Q (fun z : U => l z.val) g ∧
    ∀ q, k (g q) = e (fiberScale P q.1 q.2.val)

lemma make_charts (op : IsOpenEmbedding k) (n : P.Metric)
    (patches : ∀ x, ∃ U, IsOpen U ∧ P.point x 0 ∈ U ∧ Patch P Q e k l U) :
    InCharts P n Q e k id (OnePoint.map l) := by
  let W := ⋃₀ {U | IsOpen U ∧ Patch P Q e k l U}
  refine ⟨W,isOpen_sUnion (fun _ h => h.1),?_,?_⟩
  · intro z hz
    rw [← point_vector P z] at hz ⊢
    rw [(zero_iff _ _ _ _).mp hz]
    obtain ⟨U,ho,hx,hu⟩ := patches (P.proj z)
    exact ⟨U,⟨ho,hu⟩,hx⟩
  intro z
  obtain ⟨U,⟨ho,g,hg,eq⟩,hz⟩ := z.property
  let O := (Subtype.val : W → P.Total) ⁻¹' U
  let i : O → U := fun y => ⟨y.val.val,y.property⟩
  have ci : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨r,b,E,F,J,ce,h0,hd,cj,hf,ht⟩ := hg.pull i ci
  refine ⟨O,ho.preimage continuous_subtype_val,hz,r,b,E,F,J,ce,h0,hd,cj,
    fun y => congrArg OnePoint.some (hf y),?_⟩
  intro t y
  change collapse k ↑(e (fiberScale P t (i y).val)) = _
  rw [← show k (g (t,i y)) = e (fiberScale P t (i y).val) from eq (t,i y),
    collapse_inside op.injective]
  exact congrArg OnePoint.some (ht (t,y))

omit [TopologicalSpace X] in
lemma cont_linear (n : P.Metric) (hc : InCharts P n Q e k id (OnePoint.map l))
    (hs : ∀ t z, l (fiberScale P t z) = fiberScale Q t (l z)) : Continuous l := by
  obtain ⟨W,ho,hw,h⟩ := hc
  have cw : ContinuousOn l W := continuousOn_iff_continuous_domRestrict.mpr
    (OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (ray_cont h))
  apply continuous_iff_continuousAt.mpr
  intro z
  have cz : Continuous (fun t => fiberScale P t z) :=
    (scale_cont P).comp (continuous_id.prodMk continuous_const)
  have hz : fiberScale P 0 z ∈ W := by
    rw [scale_zero]; exact hw ((zero_iff _ _ _ _).mpr rfl)
  obtain ⟨t,ht,htz⟩ := ((show ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 from self_mem_nhdsWithin).and
    ((cz.continuousAt.eventually (ho.eventually_mem hz)).filter_mono nhdsWithin_le_nhds)).exists
  have cs : Continuous (fiberScale P t) := (scale_cont P).comp (continuous_const.prodMk continuous_id)
  have ct : Continuous (fiberScale Q t⁻¹) := (scale_cont Q).comp (continuous_const.prodMk continuous_id)
  apply (ct.continuousAt.comp ((cw.continuousAt (ho.mem_nhds htz)).comp cs.continuousAt)).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => by simp only [Function.comp_apply,hs,scale_inverse _ ht]

lemma outside {M N : Type} {f : M → N} {x} (h : x ∉ range f) : collapse f ↑x = ∞ := by
  change inverse f x = _
  rw [inverse,dite_eq_right (show ¬∃ y, f y = x from h)]

lemma successive {M N R : Type} {f : M → N} {g : N → R} (hf : Function.Injective f)
    (hg : Function.Injective g) : collapse (g ∘ f) = collapse f ∘ collapse g := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe p =>
    by_cases h : p ∈ range g
    · obtain ⟨u,rfl⟩ := h
      rw [Function.comp_apply,collapse_inside hg]
      by_cases hu : u ∈ range f
      · obtain ⟨z,rfl⟩ := hu
        exact (collapse_inside (hg.comp hf) z).trans (collapse_inside hf z).symm
      rw [outside hu,outside (f := g ∘ f) (fun ⟨w,hw⟩ => hu ⟨w,hg hw⟩)]
    rw [Function.comp_apply,outside h,outside (f := g ∘ f) (fun ⟨w,hw⟩ => h ⟨_,hw⟩)]
    rfl

lemma total_point (s : ∀ x, P.Fiber x ≃ₗ[ℝ] Q.Fiber x) (x : L) (v : P.Fiber x) :
    totalLinear P Q s (P.point x v) = Q.point x (s x v) := rfl

lemma finish [T2Space L] [CompactSpace L] [LocallyCompactSpace X] [T2Space X]
    {M : Type} [TopologicalSpace M] (j : M → X) (d : Q.Total → M)
    (s : ∀ x, P.Fiber x ≃ₗ[ℝ] Q.Fiber x)
    (cmp : transverseChartComparison)
    (oe : IsOpenEmbedding e) (oj : IsOpenEmbedding j) (od : IsOpenEmbedding d)
    (agree : ∀ x, e (P.point x 0) = j (d (Q.point x 0)))
    (patches : ∀ x, ∃ U, IsOpen U ∧ P.point x 0 ∈ U ∧
      Patch P Q e (j ∘ d) (totalLinear P Q s) U) :
    Compare j d e (totalLinear P Q s) := by
  let := hausdorff P
  let := hausdorff Q
  let := localCompact P
  let := localCompact Q
  obtain ⟨n⟩ := NormalModel.metrics P
  obtain ⟨m⟩ := NormalModel.metrics Q
  let f := totalLinear P Q s
  have hc := make_charts P Q e _ _ (oj.comp od) n patches
  have hf : ∀ t z, f (fiberScale P t z) = fiberScale Q t (f z) := by
    intro t z
    unfold f
    rw [← point_vector P z,scale_point,total_point,total_point,scale_point,map_smul]
  have cz : f ⁻¹' zeros Q m = zeros P n := by
    ext z
    unfold f
    rw [← point_vector P z,mem_preimage,total_point,zero_iff,zero_iff,map_eq_zero_iff _ (s _).injective]
  have cf := cont_linear P Q e _ f n hc hf
  have cp := homogeneous_proper P Q n m f cf (zero_all P) cz hf
  have bij : Function.Bijective f := by
    let g := totalLinear Q P (fun x => (s x).symm)
    have hg : Function.LeftInverse g f := by
      intro z; unfold g f
      rw [← point_vector P z,total_point,total_point,LinearEquiv.symm_apply_apply]
    have hh : Function.RightInverse g f := by
      intro z; unfold g f
      rw [← point_vector Q z,total_point,total_point,LinearEquiv.apply_symm_apply]
    exact ⟨hg.injective,hh.surjective⟩
  have home : IsHomeomorph f := by
    rw [coclosedCompact_eq_cocompact,coclosedCompact_eq_cocompact] at cp
    exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨cf,(isProperMap_iff_tendsto_cocompact.mpr ⟨cf,cp⟩).isClosedMap,bij⟩
  have im : (j ∘ d) '' zeros Q m = e '' zeros P n := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [← point_vector Q z] at hz ⊢
      rw [(zero_iff _ _ _ _).mp hz]
      exact ⟨_,(zero_iff _ _ _ _).mpr rfl,agree _⟩
    · rintro _ ⟨z,hz,rfl⟩
      rw [← point_vector P z] at hz ⊢
      rw [(zero_iff _ _ _ _).mp hz]
      exact ⟨_,(zero_iff _ _ _ _).mpr rfl,(agree _).symm⟩
  have pre : OnePoint.map f ⁻¹' coreImage Q m = coreImage P n := by
    change OnePoint.map f ⁻¹' (OnePoint.some '' zeros Q m) = _
    rw [map_core_preimage,cz]; rfl
  obtain ⟨F,G,hF,hG,rel⟩ := cmp P n Q m e _ oe (oj.comp od) (.id _) ⟨_,OnePoint.continuous_map cf cp⟩
    rfl rfl (by rw [im]; rfl) pre hc
  exact ⟨home,F,G,hF,hG.trans (successive od.injective oj.injective),rel⟩
end General

open private act_cont act_fixed packV from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseTransverse

lemma tube_proj {a : Tube A} {V : PlaneBundle ℝ B} (p : Lift a V) (z : (SumOver A V).Total) :
    V.proj (tubeMap p z) = a.j (first A.P (V.pullback A.i) z) := by
  obtain ⟨x,u,v,rfl⟩ := decompose A.P (V.pullback A.i) z
  rw [first_pair]; exact congrArg V.proj (tube_pair p x u v)

lemma twist_track {c : Tube C} {V : PlaneBundle ℝ X} (t : Lift c V)
    (x : Z → L) (u : ∀ q, C.P.Fiber (x q))
    (cu : Continuous (fun q => C.P.point (x q) (u q)))
    (v : ∀ q, V.Fiber (C.i (x q))) {k : ℕ}
    (E : ∀ q, V.Fiber (C.i (x q)) ≃ₗ[ℝ] Euclidean k)
    (ce : Continuous (fun z : Z × Euclidean k => V.point (C.i (x z.1)) ((E z.1).symm z.2)))
    (cv : Continuous (fun q => E q (v q))) :
    Track V (fun q => V.point (C.i (x q)) (v q))
      (fun q => tubeMap t (fiberScale (SumOver C V) q.1
        (pair C.P (V.pullback C.i) (x q.2) (u q.2) (v q.2)))) := by
  let z := fun q : I × Z => C.P.point (x q.2) (q.1.val • u q.2)
  have cz : Continuous z := (scale_cont C.P).comp (continuous_subtype_val.prodMap cu)
  refine ⟨k,fun q => c.j (z q),fun q => (E q.2).symm.trans (act t (z q)),
    fun q s => s • E q (v q),fun q _ => E q (v q),?_,fun q => zero_smul _ _,?_,
    cv.comp continuous_fst,?_,?_⟩
  · exact act_cont t _ (cz.comp continuous_fst) (fun q => (E q.1.2).symm q.2)
      (ce.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  · intro q s _
    simpa using (hasDerivAt_id' s).smul_const (E q (v q))
  · intro q
    dsimp only [z,LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_apply]
    have aux (w : C.P.Fiber (x q)) (hw : w = 0) : V.point (C.i (x q)) (v q) =
        V.point (c.j (C.P.point (x q) w)) (act t (C.P.point (x q) w) (v q)) := by
      subst w; exact (act_fixed t _ _).symm
    exact aux _ (zero_smul ℝ (u q))
  · intro q
    dsimp only
    rw [pair_scale C.P (V.pullback C.i) (x q.2) (u q.2) (v q.2) q.1]
    dsimp only [LinearEquiv.trans_apply]
    rw [map_smul,LinearEquiv.symm_apply_apply]
    exact tube_pair t _ _ _

section
variable (A : Normal L B) (D : Normal B X) (C : Normal L X)
  (h : ∀ x, C.i x = D.i (A.i x)) (s : ∀ x, C.P.Fiber x ≃ₗ[ℝ] Two A D x)
  (V : PlaneBundle ℝ X)

def normalSum (x : L) : C.P.Fiber x ≃ₗ[ℝ] (SumOver A D.P).Fiber x :=
  (s x).trans (join A.P (D.P.pullback A.i) x)

def twistSum (x : L) : (SumOver C V).Fiber x ≃ₗ[ℝ] (SumOver A (SumOver D V)).Fiber x :=
  (join C.P (V.pullback C.i) x).symm.trans <|
    ((s x).prodCongr (move V (h x))).trans <|
    (LinearEquiv.prodAssoc ℝ (A.P.Fiber x) (D.P.Fiber (A.i x)) (V.Fiber (D.i (A.i x)))).trans <|
    ((LinearEquiv.refl ℝ (A.P.Fiber x)).prodCongr (join D.P (V.pullback D.i) (A.i x))).trans
      (join A.P ((SumOver D V).pullback A.i) x)

abbrev twistedMap := totalLinear _ _ (twistSum A D C h s V)

lemma twisted_pair (x : L) (u : C.P.Fiber x) (v : V.Fiber (C.i x)) :
    twistedMap A D C h s V (pair C.P (V.pullback C.i) x u v) =
    pair A.P ((SumOver D V).pullback A.i) x (s x u).1
      (join D.P (V.pullback D.i) (A.i x) ((s x u).2,move V (h x) v)) := by
  change (SumOver A (SumOver D V)).point x
    (twistSum A D C h s V x (join C.P (V.pullback C.i) x (u,v))) = _
  rw [twistSum,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl
end

section
variable (a : Tube A) (d : Tube D) (c : Tube C)
  (h : ∀ x, C.i x = D.i (A.i x))
  (s : ∀ x, C.P.Fiber x ≃ₗ[ℝ] Two A D x)
  (patches : ∀ x, ∃ U, IsOpen U ∧ C.P.point x 0 ∈ U ∧ TwoTracks a d c s U)

include patches in
lemma plain_patch (p : Lift a D.P) (x : L) :
    ∃ U, IsOpen U ∧ C.P.point x 0 ∈ U ∧
      Patch C.P (SumOver A D.P) c.j (d.j ∘ tubeMap p) (totalLinear _ _ (normalSum A D C s)) U := by
  obtain ⟨U,ho,hx,hu⟩ := patches x
  refine ⟨U,ho,hx,?_⟩
  let b := fun q : U => C.P.proj q.val
  let u := fun q : U => C.P.vector q.val
  obtain ⟨y,w,cy,_,ty,tw,hw,eq⟩ := hu b u ((taut C.P).comp continuous_subtype_val)
    (fun q => by dsimp only [b,u]; rw [point_vector]; exact q.property)
  obtain ⟨g,tg,eg⟩ := combine p b (fun q => (s _ (u q)).1) (fun q => (s _ (u q)).2)
    y w cy ty tw hw
  refine ⟨g,tg,fun q => ?_⟩
  rw [Function.comp_apply,eg,eq,ray]
  dsimp only [b,u]
  rw [point_vector]

include patches in
lemma twist_patch (V : PlaneBundle ℝ X) (r : Lift d V) (p : Lift a (SumOver D V))
    (t : Lift c V) (x : L) :
    ∃ U, IsOpen U ∧ (SumOver C V).point x 0 ∈ U ∧
      Patch (SumOver C V) (SumOver A (SumOver D V)) (tubeMap t)
        (tubeMap r ∘ tubeMap p) (twistedMap A D C h s V) U := by
  let P := SumOver C V
  let Q := V.pullback C.i
  obtain ⟨U,ho,hx,hu⟩ := patches x
  obtain ⟨O,oo,ox,k,E,ce,cv⟩ := local_coordinates Q x
  let W := first C.P Q ⁻¹' U ∩ P.proj ⁻¹' O
  have cont := both_cont C.P Q
  refine ⟨W,(ho.preimage cont.1).inter (oo.preimage (proj_cont P)),?_,?_⟩
  · refine ⟨?_,ox⟩
    change first C.P Q ((C.P.sum Q).point x 0) ∈ U
    rw [← pair_zero,first_pair]; exact hx
  let b := fun q : W => P.proj q.val
  let u := fun q : W => (components C.P Q q.val).1
  let v : ∀ q : W, V.Fiber (C.i (b q)) := fun q => (components C.P Q q.val).2
  have cb : Continuous b := (proj_cont P).comp continuous_subtype_val
  have cu : Continuous (fun q => C.P.point (b q) (u q)) := cont.1.comp continuous_subtype_val
  have rep (q : W) : q.val = pair C.P Q (b q) (u q) (v q) :=
    (point_vector P q.val).symm.trans (congrArg (P.point (b q))
      ((join C.P Q (b q)).apply_symm_apply _).symm)
  obtain ⟨y,w,cy,cw,ty,tw,hw,eq⟩ := hu b u cu (fun q => q.property.1)
  let z : W → O := fun q => ⟨b q,q.property.2⟩
  have cz : Continuous z := cb.subtype_mk _
  have frame := (pull_cont V C.i _ (cb.comp (continuous_fst (Y := Euclidean k)))
    (fun q => (E (z q.1)).symm q.2)).mp (ce.comp (cz.prodMap continuous_id))
  have coordV : Continuous (fun q => E (z q) (v q)) := by
    have cs := cont.2.comp (continuous_subtype_val (p := fun z => z ∈ W))
    exact cv.comp (cs.subtype_mk (fun q => q.property.2))
  let out := fun q : I × W => tubeMap t (fiberScale P q.1 q.2.val)
  have tv : Track V (fun q => V.point (D.i (A.i (b q))) (move V (h (b q)) (v q))) out := by
    have tt := twist_track t b u cu v (fun q => E (z q)) frame coordV
    have ef : (fun q => V.point (D.i (A.i (b q))) (move V (h (b q)) (v q))) =
        fun q => V.point (C.i (b q)) (v q) := funext fun q => move_point V (h (b q)) _
    rw [ef]
    convert tt using 1
    funext q
    unfold out
    rw [rep q.2]
  have comm (q : I × W) : V.proj (out q) = d.j (w q) := by
    rw [eq,ray]
    unfold out
    rw [tube_proj,rep q.2,pair_scale C.P Q,first_pair]
    rfl
  obtain ⟨g,tg,eg⟩ := combine r (fun q => A.i (b q)) (fun q => (s _ (u q)).2)
    (fun q => move V (h (b q)) (v q)) w out cw tw tv comm
  have hg (q) : (SumOver D V).proj (g q) = a.j (y q) := by
    have eg' : first D.P (V.pullback D.i) (g q) = w q := d.op.injective
      ((tube_proj r _).symm.trans ((congrArg V.proj (eg q)).trans (comm q)))
    exact (congrArg D.P.proj eg').trans (hw q)
  obtain ⟨l,tl,el⟩ := combine p b (fun q => (s _ (u q)).1)
    (fun q => join D.P (V.pullback D.i) (A.i (b q))
      ((s _ (u q)).2,move V (h (b q)) (v q))) y g cy ty tg hg
  refine ⟨l,?_,fun q => (congrArg (tubeMap r) (el q)).trans (eg q)⟩
  have ef : (fun q : W => twistedMap A D C h s V q.val) =
      fun q => pair A.P ((SumOver D V).pullback A.i) (b q) (s _ (u q)).1
        (join D.P (V.pullback D.i) (A.i (b q)) ((s _ (u q)).2,move V (h (b q)) (v q))) :=
    funext fun q => (congrArg (twistedMap A D C h s V) (rep q)).trans (twisted_pair _ _ _ _ _ _ _ _ _)
  rw [ef]
  exact tl
end

theorem comparison : Nested.comparison := by
  intro cmp L B X _ _ _ _ _ _ A D C hm hT hn _ hk hX h a d c
  let := C.S.topologicalManifold.hausdorff
  let := C.T.topologicalManifold.hausdorff
  obtain ⟨s,hs⟩ := splitting a d C hm hT hn hk hX h
  have patches := neighborhoods a d c hm hT hk hX h s hs
  refine ⟨s,hs,?_,?_⟩
  · intro p
    refine ⟨_,insertion p,finish C.P (SumOver A D.P) c.j d.j (tubeMap p)
      (normalSum A D C s) cmp c.op d.op (tube_open p) ?_ (plain_patch a d c s patches p)⟩
    intro x
    exact (c.zero x).trans ((h x).trans
      ((d.zero (A.i x)).symm.trans (congrArg d.j (tube_zero p x).symm)))
  · intro V r p t
    let := hausdorff V
    let := localCompact V
    refine ⟨_,_,_,insertion r,insertion p,insertion t,twistedMap A D C h s V,
      finish (SumOver C V) (SumOver A (SumOver D V)) (tubeMap t) (tubeMap r) (tubeMap p)
        (twistSum A D C h s V) cmp (tube_open t) (tube_open r) (tube_open p) ?_
        (twist_patch a d c h s patches V r p t),?_⟩
    · intro x
      exact (tube_zero t x).trans ((congrArg (fun y => V.point y 0) (h x)).trans
        ((tube_zero r (A.i x)).symm.trans (congrArg (tubeMap r) (tube_zero p x).symm)))
    · intro x w v
      exact (twisted_pair A D C h s V x w v).trans
        (congrArg (fun u : V.Fiber (D.i (A.i x)) =>
          pair A.P ((SumOver D V).pullback A.i) x (s x w).1
            (join D.P (V.pullback D.i) (A.i x) ((s x w).2,u))) (move_eq V (h x) v))
end IndexGeometry.TOP05.Nested.Proof
