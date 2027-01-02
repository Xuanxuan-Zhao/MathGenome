import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZeroPresentation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Complement
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec P202.Cellular
open Set Filter Topology
open scoped Classical
namespace IndexGeometry.TOP08.FixedZeroPresentation
open NormalSpec NormalMapSpec FixedZeroSpec FixedZeroPresentationSpec
set_option maxHeartbeats 800000

variable {X : TopCat.{0}} {A : Oriented X} {n N : ℕ} {D : Stage n A}

private theorem finiteCompact (X : TopCat.{0}) [CWStructure X] [Finite (Σ k, Cell X k)] :
    CompactSpace X := by
  let f := fun c : Σ k, Cell X k => closedCell X c.1 c.2
  have hc : IsCompact (⋃ c, f c) := isCompact_iUnion fun c =>
    isCompact_range (characteristic X c.1 c.2).continuous
  have he : (⋃ c, f c) = univ := by
    apply univ_subset_iff.mp
    rw [← CWStructure.cover (X := X)]
    apply iUnion_subset
    intro k
    apply iUnion_subset
    intro c
    rintro _ ⟨y,rfl⟩
    exact mem_iUnion.mpr ⟨⟨k,c⟩,interiorInclusion k y,rfl⟩
  exact ⟨he ▸ hc⟩

structure Frame (W : PlaneBundle ℝ X) (N : ℕ) where
  i : ∀ x, W.Fiber x →ₗ[ℝ] V N
  r : ∀ x, V N →ₗ[ℝ] W.Fiber x
  left : ∀ x v, r x (i x v) = v
  ci : Continuous fun p : W.Total => i (W.proj p) (W.vector p)
  cr : Continuous fun p : X × V N => W.point p.1 (r p.1 p.2)

/-- Compactness of the target gives a single finite splitting before pullback. -/
theorem frame [CWStructure X] [Finite (Σ k, Cell X k)] (W : PlaneBundle ℝ X) :
    ∃ N, Nonempty (Frame (X := X) W N) := by
  let : T2Space X := CWStructure.hausdorff
  let : CompactSpace X := finiteCompact X
  obtain ⟨_,g,N,P,_,h⟩ := Complement.compact W
  unfold Complement.Realizes at h
  choose i r hi hr hl _ using h
  refine ⟨N,⟨fun x => i (W.rank x) ⟨x,rfl⟩,fun x => r (W.rank x) ⟨x,rfl⟩,
    fun x => hl _ _,?_,?_⟩⟩
  · apply continuous_sigma_iff.mpr
    intro k
    apply (hi k).congr
    rintro ⟨⟨x,hx⟩,v⟩
    subst k
    rfl
  · apply Transport.local_rank (W.rank.comp ⟨Prod.fst,continuous_fst⟩)
    intro k
    let a : Level (W.rank.comp (⟨Prod.fst,continuous_fst⟩ : C(X × V N,X))) k →
        Level W.rank k × V N := fun p => (⟨p.val.1,p.property⟩,p.val.2)
    have ca : Continuous a :=
      (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
    apply (continuous_sigmaMk.comp ((hr k).comp ca)).congr
    rintro ⟨⟨x,v⟩,hx⟩
    change W.rank x = k at hx
    subst k
    rfl

variable {W : PlaneBundle ℝ X}
def Frame.Q (R : Frame (X := X) W N) (x : X) : V N →L[ℝ] V N :=
  ((R.i x).comp (R.r x)).toContinuousLinearMap

lemma Frame.cont (R : Frame (X := X) W N) : Continuous R.Q := by
  apply continuous_clm_apply.mpr
  intro v
  exact (R.ci.comp R.cr).comp (continuous_id.prodMk (continuous_const (y := v)))

section
variable {Z H J : Type} [TopologicalSpace Z] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- Coordinates for the range of Q. The decoding map d lands in that range,
 and c restricts to a right inverse of d there. -/
structure Split (Q : Z → V N →L[ℝ] V N) (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  c : Z → V N →L[ℝ] H
  d : Z → H →L[ℝ] V N
  cc : Continuous c
  cd : Continuous d
  dc : ∀ z v, d z (c z v) = Q z v
  qd : ∀ z v, Q z (d z v) = d z v

/-- Freeze c at x. Near x the operator T(z) = d(z)c(x) + 1 - Q(z) is invertible
 and c(z)T(z) = P(z)c(x), which exhibits c as a continuous function. -/
theorem contInverse (Q : Z → V N →L[ℝ] V N) (c : Z → V N →L[ℝ] H)
    (d : Z → H →L[ℝ] V N) (P : Z → H →L[ℝ] H)
    (cq : Continuous Q) (cd : Continuous d) (cp : Continuous P)
    (dc : ∀ z v, d z (c z v) = Q z v) (ce : ∀ z v, c z (Q z v) = c z v)
    (pc : ∀ z v, c z (d z v) = P z v) : Continuous c := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let T := fun z => (d z).comp (c x) + 1 - Q z
  have ct : Continuous T := ((cd.clm_comp continuous_const).add continuous_const).sub cq
  have te : T x = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change d x (c x v) + v - Q x v = v
    rw [dc,add_comm,add_sub_cancel_right]
  have hu : IsUnit (T x) := te.symm ▸ isUnit_one
  have ci : ContinuousAt (fun z => Ring.inverse (T z)) x :=
    (show ContinuousAt Ring.inverse (T x) from NormedRing.inverse_continuousAt hu.unit).comp
      ct.continuousAt
  apply (((cp.clm_comp (continuous_const (y := c x))).continuousAt).clm_comp ci).congr
  filter_upwards [ct.continuousAt (Units.isOpen.mem_nhds hu)] with z hz
  have he : (c z).comp (T z) = (P z).comp (c x) := by
    apply ContinuousLinearMap.ext
    intro v
    change c z (d z (c x v) + v - Q z v) = P z (c x v)
    rw [map_sub,map_add,pc,ce,add_sub_cancel_right]
  rw [← he]
  apply ContinuousLinearMap.ext
  intro v
  change c z ((T z * Ring.inverse (T z)) v) = _
  rw [Ring.mul_inverse_cancel _ hz]
  rfl

def weight (b t : ℝ) := max 0 (min 1 (2 - 4*t/b))

lemma weight_one {b t : ℝ} (hb : 0 < b) (ht : t < b/4) : weight b t = 1 := by
  have : 4*t/b ≤ 1 := (div_le_iff₀ hb).mpr (by linarith)
  unfold weight
  rw [min_eq_left (by linarith : 1 ≤ 2 - 4*t/b),max_eq_right zero_le_one]

lemma weight_zero {b t : ℝ} (hb : 0 < b) (ht : b/2 ≤ t) : weight b t = 0 := by
  have : 2 ≤ 4*t/b := (le_div_iff₀ hb).mpr (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

variable {t : Z → ℝ} {b : ℝ}

def cut (t : Z → ℝ) (b : ℝ) (f : {z // t z < b} → H) (z : Z) :=
  if h : t z < b then Real.sqrt (weight b (t z)) • f ⟨z,h⟩ else 0

lemma cut_cont (ct : Continuous t) (hb : 0 < b) {f : {z // t z < b} → H}
    (cf : Continuous f) : Continuous (cut t b f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : t z < b
  · have ho : IsOpen {z | t z < b} := isOpen_lt ct continuous_const
    apply ContinuousOn.continuousAt _ (ho.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have cw : Continuous fun y : {z // t z < b} => Real.sqrt (weight b (t y.val)) := by
      unfold weight
      fun_prop
    exact (cw.smul cf).congr fun y => by
      change _ = cut t b f y.val
      rw [cut,dite_eq_left y.property]
      rfl
  · apply (continuousAt_const (y := (0 : H))).congr
    filter_upwards [ct.continuousAt (lt_mem_nhds (show b/2 < t z by linarith))] with y hy
    change b/2 < t y at hy
    simp [cut,weight_zero hb hy.le]

variable {Q : Z → V N →L[ℝ] V N}

/-- Adjoin a local block. Using square roots on both sides of each block
 gives the weights 1 - w and w in the composite. -/
theorem glue [FiniteDimensional ℝ H] [FiniteDimensional ℝ J]
    (S : Split Q H) (ct : Continuous t) (hb : 0 < b)
    (L : Split (fun z : {z // t z < b} => Q z.val) J) :
    ∃ R : Split Q (H × J),
      (∀ z (_h : t z < b/4), ∃ k : t z < b,
        (∀ v, R.c z v = (0,L.c ⟨z,k⟩ v)) ∧ (∀ v, R.d z v = L.d ⟨z,k⟩ v.2)) ∧
      (∀ z, b ≤ t z → (∀ v, R.c z v = (S.c z v,0)) ∧ (∀ v, R.d z v = S.d z v.1)) := by
  let a := fun z => Real.sqrt (1 - weight b (t z))
  have ca : Continuous a := by unfold a weight; fun_prop
  let c := fun z => (a z • S.c z).prod (cut t b L.c z)
  let d := fun z => (a z • S.d z).coprod (cut t b L.d z)
  have ec (z v) : c z v = (a z • S.c z v,cut t b L.c z v) := rfl
  have ed (z v) : d z v = a z • S.d z v.1 + cut t b L.d z v.2 := rfl
  have cc : Continuous c := continuous_clm_apply.mpr fun v =>
    (ca.smul (S.cc.clm_apply continuous_const)).prodMk
      ((cut_cont ct hb L.cc).clm_apply continuous_const)
  have cd : Continuous d := continuous_clm_apply.mpr fun v =>
    (ca.smul (S.cd.clm_apply continuous_const)).add
      ((cut_cont ct hb L.cd).clm_apply continuous_const)
  have out (z) (h : b ≤ t z) :
      (∀ v, c z v = (S.c z v,0)) ∧ (∀ v, d z v = S.d z v.1) := by
    simp [ec,ed,cut,not_lt.mpr h,a,weight_zero hb (show b/2 ≤ t z by linarith)]
  refine ⟨⟨c,d,cc,cd,?_,?_⟩,?_,out⟩
  · intro z v
    by_cases h : t z < b
    · have h1 : weight b (t z) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [ed,ec]
      simp only [cut,dite_eq_left h,smul_apply,map_smul,S.dc,L.dc,
        smul_smul,a,Real.mul_self_sqrt (sub_nonneg.mpr h1),
        Real.mul_self_sqrt (show 0 ≤ weight b (t z) from le_max_left _ _)]
      rw [← add_smul,sub_add_cancel,one_smul]
    · rw [(out z (le_of_not_gt h)).2,(out z (le_of_not_gt h)).1]
      exact S.dc _ _
  · intro z v
    by_cases h : t z < b
    · rw [ed]
      have hh := L.qd ⟨z,h⟩ v.2
      change Q z _ = _ at hh
      simp only [cut,dite_eq_left h,smul_apply,map_add,map_smul,S.qd,hh]
    · rw [(out z (le_of_not_gt h)).2]
      exact S.qd _ _
  · intro z h
    have k : t z < b := by linarith
    refine ⟨k,?_⟩
    change (∀ v, c z v = _) ∧ (∀ v, d z v = _)
    simp [ec,ed,cut,k,a,weight_one hb h]

end

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {U : Set E}

def Frame.enc (R : Frame (X := X) W N) (p : W.Total) := R.i (W.proj p) (W.vector p)

lemma Frame.cancel (R : Frame (X := X) W N) (x : X) (v : W.Fiber x) :
    R.Q x (R.i x v) = R.i x v := congrArg (R.i x) (R.left x v)

def Frame.initial (R : Frame (X := X) W N) (w : C(U,W.Total)) :
    Split (fun z : U => R.Q (W.proj (w z))) (V N) where
  c := fun _ => 1
  d := fun z => R.Q (W.proj (w z))
  cc := continuous_const
  cd := R.cont.comp ((Transport.proj_cont W).comp w.continuous)
  dc := fun _ _ => rfl
  qd := fun _ v => R.cancel _ (R.r _ v)

theorem modelSplit (R : Frame (X := X) (B D) N) (F : Model D E) :
    ∃ S : Split (fun z : F.U => R.Q (F.base z)) (V F.m),
      (∀ z v, S.d z v = R.i (F.base z) (F.decode z v)) ∧
      (∀ z v, S.c z (S.d z v) = F.P z.val v) := by
  have aux (z : F.U) := (F.decode z).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (F.onto z))
  choose g hg using aux
  have right (z : F.U) (v) : F.decode z (g z v) = v := DFunLike.congr_fun (hg z) v
  let d := fun z : F.U => ((R.i (F.base z)).comp (F.decode z)).toContinuousLinearMap
  let c := fun z : F.U => (F.P z.val).comp
    ((g z).comp (R.r (F.base z))).toContinuousLinearMap
  have cd : Continuous d := continuous_clm_apply.mpr fun v =>
    (R.ci.comp F.continuous).comp (continuous_id.prodMk (continuous_const (y := v)))
  have dp (z : F.U) (v) : F.decode z (F.P z.val v) = F.decode z v := by
    rw [← sub_eq_zero,← map_sub,F.kernel,map_sub,F.idem _ z.property,sub_self]
  have dc (z : F.U) v : d z (c z v) = R.Q (F.base z) v := by
    change R.i _ (F.decode z (F.P z.val (g z (R.r _ v)))) = _
    rw [dp,right]
    rfl
  have pc (z : F.U) v : c z (d z v) = F.P z.val v := by
    change F.P z.val (g z (R.r _ (R.i _ (F.decode z v)))) = _
    rw [R.left,← sub_eq_zero,← map_sub,← F.kernel z,map_sub,right,sub_self]
  have ce (z : F.U) v : c z (R.Q (F.base z) v) = c z v := by
    change F.P z.val (g z (R.r _ (R.i _ (R.r _ v)))) = _
    rw [R.left]
    rfl
  have cc := contInverse _ c d (fun z : F.U => F.P z.val) (R.cont.comp F.base.continuous)
    cd (continuousOn_iff_continuous_domRestrict.mp F.smoothP.continuousOn) dc ce pc
  exact ⟨⟨c,d,cc,cd,dc,fun z v => R.cancel _ (F.decode z v)⟩,fun _ _ => rfl,pc⟩

def extendZero {Y : Type} [Zero Y] (f : U → Y) (x : E) : Y :=
  if h : x ∈ U then f ⟨x,h⟩ else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma extendZero_val {Y : Type} [Zero Y] (f : U → Y) (x : U) :
    extendZero f x.val = f x := by simp [extendZero,x.property]

lemma extendZero_cont {Y : Type} [Zero Y] [TopologicalSpace Y] {f : U → Y}
    (hf : Continuous f) : ContinuousOn (extendZero f) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hf.congr fun x => (extendZero_val f x).symm

variable {m : ℕ} (R : Frame (X := X) (B D) N) (w : C(U,(B D).Total))
  (S : Split (fun z : U => R.Q ((B D).proj (w z))) H) (e : H ≃L[ℝ] V m)

def present : Presentation D U m := by
  let f : C(U,X) := ⟨_,(Transport.proj_cont (B D)).comp w.continuous⟩
  let c := fun z => e.toContinuousLinearMap.comp (S.c z)
  let d := fun z => (S.d z).comp e.symm.toContinuousLinearMap
  have cc : Continuous c := continuous_const.clm_comp S.cc
  have cd : Continuous d := S.cd.clm_comp continuous_const
  have dc (z : U) v : d z (c z v) = R.Q (f z) v := by
    change S.d z (e.symm (e (S.c z v))) = _
    rw [e.symm_apply_apply]
    exact S.dc z v
  have qd (z : U) v : R.Q (f z) (d z v) = d z v := S.qd z (e.symm v)
  refine {
    base := f
    P := extendZero fun z => (c z).comp (d z)
    contP := extendZero_cont (cc.clm_comp cd)
    idem := ?_
    decode := fun z => (R.r (f z)).comp (d z).toLinearMap
    continuous := R.cr.comp ((f.continuous.comp continuous_fst).prodMk
      ((cd.comp continuous_fst).clm_apply continuous_snd))
    onto := ?_
    kernel := ?_
    s := extendZero fun z => c z (R.enc (w z))
    cont := extendZero_cont (cc.clm_apply (R.ci.comp w.continuous))
    fixed := ?_ }
  · intro x hx
    let z : U := ⟨x,hx⟩
    simp only [extendZero,dite_eq_left hx]
    apply ContinuousLinearMap.ext
    intro v
    change c z (d z (c z (d z v))) = c z (d z v)
    rw [dc,qd]
  · intro z v
    refine ⟨c z (R.i (f z) v),?_⟩
    change R.r (f z) (d z (c z _)) = _
    rw [dc,R.cancel,R.left]
  · intro z v
    rw [extendZero_val]
    change R.r (f z) (d z v) = 0 ↔ c z (d z v) = 0
    constructor
    · intro h
      have he := qd z v
      change R.i _ (R.r _ (d z v)) = d z v at he
      rw [h,map_zero] at he
      rw [← he,map_zero]
    · intro h
      have he := dc z (d z v)
      rw [h,map_zero,qd] at he
      rw [← he,map_zero]
  · intro x hx
    let z : U := ⟨x,hx⟩
    simp only [extendZero,dite_eq_left hx]
    change c z (d z (c z (R.enc (w z)))) = c z (R.enc (w z))
    rw [dc]
    exact congrArg (c z) (R.cancel _ ((B D).vector (w z)))

lemma represents : Represents w (Subset.rfl : U ⊆ U) (present R w S e) := by
  intro z
  change (B D).point ((B D).proj (w z))
    (R.r _ (S.d z (e.symm (extendZero (fun y => e (S.c y (R.enc (w y)))) z.val)))) = w z
  rw [extendZero_val,e.symm_apply_apply,S.dc]
  unfold Frame.enc
  rw [R.cancel,R.left,Transport.point_vector]

theorem splitting : splittingType := by
  intro X _ _ A n D E _ _ _ U K ho _ hs w
  obtain ⟨N,⟨R⟩⟩ := frame (X := X) (B D)
  exact ⟨U,Subset.rfl,N,_,ho,hs,represents R w (R.initial w) (ContinuousLinearEquiv.refl ℝ _)⟩

section Collar
variable {U : Set (Ambient (dim D))} {i b : ℝ}
  {w : C(U,(B D).Total)} {F : Model D (V (dim D))}

def distEnd (U : Set (Ambient (dim D))) (i : ℝ) (z : U) := |z.val.1 - i|

lemma distCont (U : Set (Ambient (dim D))) (i : ℝ) : Continuous (distEnd U i) :=
  (continuous_subtype_val.fst.sub continuous_const).abs

abbrev Strip (U : Set (Ambient (dim D))) (i b : ℝ) := {z : U // distEnd U i z < b}

lemma compareDecode (x y : X) (h : x = y) (v : (B D).Fiber y) :
    HEq (R.r x (R.i y v)) v := by
  subst x
  rw [R.left]

structure EndData (R : Frame (X := X) (B D) N) (w : C(U,(B D).Total))
    (F : Model D (V (dim D))) (i b : ℝ) where
  L : Split (fun z : Strip U i b => R.Q ((B D).proj (w z.val))) (V F.m)
  eqs : ∀ z : Strip U i b, ∃ k : z.val.val.2 ∈ F.U,
    L.c z (R.enc (w z.val)) = F.s z.val.val.2 ∧
    (B D).proj (w z.val) = F.base ⟨z.val.val.2,k⟩ ∧
    ∀ v, L.c z (L.d z v) = F.P z.val.val.2 v ∧
      HEq (R.r ((B D).proj (w z.val)) (L.d z v)) (F.decode ⟨z.val.val.2,k⟩ v)

lemma endData (h : Matches w F i b) : Nonempty (EndData R w F i b) := by
  obtain ⟨T,hd,hp⟩ := modelSplit R F
  choose k hk using fun z : Strip U i b => h z.val z.property
  let f : Strip U i b → F.U := fun z => ⟨z.val.val.2,k z⟩
  have cf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _
  have he (z : Strip U i b) : (B D).proj (w z.val) = F.base (f z) := by
    rw [hk]
    rfl
  let L : Split (fun z : Strip U i b => R.Q ((B D).proj (w z.val))) (V F.m) := {
    c := T.c ∘ f
    d := T.d ∘ f
    cc := T.cc.comp cf
    cd := T.cd.comp cf
    dc := fun z v => by rw [he]; exact T.dc _ _
    qd := fun z v => by rw [he]; exact T.qd _ _ }
  refine ⟨L,fun z => ⟨k z,?_,he z,fun v => ⟨hp _ _,?_⟩⟩⟩
  · have hs : R.enc (w z.val) = T.d (f z) (F.s z.val.val.2) := by
      rw [hk,hd]
      rfl
    rw [hs]
    exact (hp (f z) _).trans (F.section_mem _ (k z))
  · change HEq (R.r _ (T.d (f z) v)) (F.decode (f z) v)
    rw [hd]
    exact compareDecode R _ _ (he z) _

variable (S : Split (fun z : U => R.Q ((B D).proj (w z))) H)

lemma retains (L : EndData R w F i b)
    (j : V F.m →L[ℝ] H) (p : H →L[ℝ] V F.m) (hj : Function.LeftInverse p j)
    (eqs : ∀ z : U, distEnd U i z < b/4 → ∃ k : distEnd U i z < b,
      (∀ v, S.c z v = j (L.L.c ⟨z,k⟩ v)) ∧ (∀ v, S.d z v = L.L.d ⟨z,k⟩ (p v))) :
    Retains (present R w S e) F i (b/4) := by
  refine ⟨e.toLinearEquiv.toLinearMap.comp j.toLinearMap,
    p.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap,?_,?_⟩
  · intro v
    change p (e.symm (e (j v))) = v
    rw [e.symm_apply_apply,hj]
  intro z hz
  obtain ⟨k,hc,hd⟩ := eqs z hz
  obtain ⟨l,hs,hb,hv⟩ := L.eqs ⟨z,k⟩
  refine ⟨l,?_,hb,fun v => ⟨?_,?_⟩⟩
  · change extendZero (fun y => e (S.c y (R.enc (w y)))) z.val = e (j (F.s z.val.2))
    rw [extendZero_val,hc,hs]
  · let P := fun y => (e.toContinuousLinearMap.comp (S.c y)).comp
      ((S.d y).comp e.symm.toContinuousLinearMap)
    change extendZero P z.val v = e (j (F.P z.val.2 (p (e.symm v))))
    rw [extendZero_val]
    change e (S.c z (S.d z (e.symm v))) = _
    rw [hd,hc,(hv _).1]
  · change HEq (R.r _ (S.d z (e.symm v))) (F.decode ⟨z.val.2,l⟩ (p (e.symm v)))
    rw [hd]
    exact (hv _).2

end Collar

theorem relative : FixedZeroPresentationSpec.relativeType := by
  intro X _ _ A n D U K ho _ hs w F G b hb hb' hF hG
  obtain ⟨N,⟨R⟩⟩ := frame (X := X) (B D)
  obtain ⟨L⟩ := endData R hF
  obtain ⟨M⟩ := endData R hG
  obtain ⟨T,ht,_⟩ := glue (R.initial w) (distCont U 0) hb L.L
  obtain ⟨S,hi,hout⟩ := glue T (distCont U 1) hb M.L
  let H := (V N × V F.m) × V G.m
  let m := Module.finrank ℝ H
  let e : H ≃L[ℝ] V m := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_pi,Fintype.card_fin])
  refine ⟨U,Subset.rfl,m,present R w S e,b/4,ho,hs,represents R w S e,
    by linarith,by linarith,?_,?_⟩
  · let j := (ContinuousLinearMap.inl ℝ (V N × V F.m) (V G.m)).comp
      (ContinuousLinearMap.inr ℝ (V N) (V F.m))
    let p := (ContinuousLinearMap.snd ℝ (V N) (V F.m)).comp
      (ContinuousLinearMap.fst ℝ (V N × V F.m) (V G.m))
    refine retains R e S L j p (fun _ => rfl) ?_
    intro z hz
    have h : b ≤ distEnd U 1 z := by
      unfold distEnd at *
      linarith [le_abs_self (z.val.1 - 0),neg_le_abs (z.val.1 - 1)]
    obtain ⟨k,hc,hd⟩ := ht z hz
    obtain ⟨hc',hd'⟩ := hout z h
    refine ⟨k,fun v => ?_,fun v => ?_⟩
    · rw [hc',hc]; rfl
    · rw [hd',hd]; rfl
  · exact retains R e S M (ContinuousLinearMap.inr ℝ _ _) (ContinuousLinearMap.snd ℝ _ _)
      (fun _ => rfl) hi

end IndexGeometry.TOP08.FixedZeroPresentation
