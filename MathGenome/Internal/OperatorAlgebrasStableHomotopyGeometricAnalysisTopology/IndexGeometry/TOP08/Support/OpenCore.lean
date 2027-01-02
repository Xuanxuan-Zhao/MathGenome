import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OpenCoreArcs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OpenCoreTubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OpenCoreTwist
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OpenCoreReparametrize

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.OpenCore
open CoreSpec NormalSpec NormalMapSpec OpenCoreSpec
set_option maxHeartbeats 1500000
variable {k n m j d : ℕ} {X : TopCat.{0}} {A : Oriented X}
variable {R : Representative n A} {O : Set R.M} {Z : Set X}

theorem framedSpheres (R : Representative (2*k+1) A) {O : Set R.M}
    (u : Fin m → Request R O k) (j : Fin m → ℕ)
    (D : ∀ i, Triv (target R) (u i).c.g (j i)) :
    ∃ (a : Fin m → Tube R.M (k+1) (k+1)),
      Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2) ∧
      Nonempty (∀ i, Extension (u i).c (D i) (a i)) := by
  have h := (RelativeCore.realization R (k+1) (by omega) (by omega) m
    (fun i => (u i).c)).2 j D
  rw [show 2*k+1-(k+1-1) = k+1 by omega] at h
  obtain ⟨a,_,_,_,_,inj,exts⟩ := h
  exact ⟨a,inj,⟨fun i => (exts i).some⟩⟩

theorem transportTube {c : ClassData R (k+1)} {D : Triv (target R) c.g j}
    {a : Tube R.M (k+1) (k+1)} (e : Extension c D a)
    (tube : C(Time × Sphere (k+1),R.M))
    (start : ∀ x, tube (0,x) = attach a (x,center _)) :
    ∃ T : Triv (target R) (fun z => R.f (tube z)) j,
      ∀ x v, (target R).point _ (T.coord (0,x) v) =
        (target R).point _ (e.last.coord (x,center _) v) := by
  let F := RelativeCore.reindex e.last (fun x : Sphere (k+1) => (x,center (k+1)))
    (continuous_id.prodMk continuous_const)
  exact RelativeCore.extendFrame F (R.f.comp tube) (fun x => congrArg R.f (start x).symm)

/-- First collapse the normal disks. Then use the given nullhomotopy on the
axis. On the attaching face the first stage is constant by the rim condition. -/
theorem round_of_axis (L : Block k → FrameChange d)
    (hL : Continuous (fun z : Block k × V d => L z.1 z.2))
    (rimL : ∀ p : Block k, ‖p.1.val‖ = 1 → L p = LinearEquiv.refl ℝ _)
    (H : Time → Disk k → FrameChange d)
    (hH : Continuous (fun z : (Time × Disk k) × V d => H z.1.1 z.1.2 z.2))
    (h0 : ∀ x, H 0 x = L (axis x))
    (h1 : ∀ x, H 1 x = LinearEquiv.refl ℝ _)
    (hr : ∀ t x, ‖x.val‖ = 1 → H t x = LinearEquiv.refl ℝ _) :
    relRound L := by
  let s : Time → Time := fun t => ⟨max (1 - 2*t.val) 0, by
    constructor <;> simp
    linarith [t.property.1]⟩
  let r : Time → Time := fun t => ⟨max (2*t.val-1) 0, by
    constructor <;> simp
    linarith [t.property.2]⟩
  have cs : Continuous s := by unfold s; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  let f : Time → Block k → Block k := fun t p =>
    (p.1,RelativeCore.shrink _ (s t,p.2))
  refine ⟨fun t p => if t.val ≤ 1/2 then L (f t p) else H (r t) p.1,?_,?_,?_,?_⟩
  · have eq : (fun z : (Time × Block k) × V d =>
        (if z.1.1.val ≤ 1/2 then L (f z.1.1 z.1.2) else H (r z.1.1) z.1.2.1) z.2) =
        fun z => if z.1.1.val ≤ 1/2 then L (f z.1.1 z.1.2) z.2 else H (r z.1.1) z.1.2.1 z.2 := by
      funext z
      split <;> rfl
    refine Continuous.congr ?_ (congrFun eq.symm)
    refine Continuous.if_le ?_ ?_ continuous_fst.fst.subtype_val continuous_const ?_
    · exact hL.comp ((continuous_fst.snd.fst.prodMk ((RelativeCore.shrink _).continuous.comp
        ((cs.comp continuous_fst.fst).prodMk continuous_fst.snd.snd))).prodMk continuous_snd)
    · exact hH.comp (((cr.comp continuous_fst.fst).prodMk continuous_fst.snd.fst).prodMk continuous_snd)
    · intro z hz
      have es : s z.1.1 = 0 := Subtype.ext (by change max (1-2*z.1.1.val) 0 = (0:ℝ); rw [hz]; norm_num)
      have er : r z.1.1 = 0 := Subtype.ext (by change max (2*z.1.1.val-1) 0 = (0:ℝ); rw [hz]; norm_num)
      simp only [f,es,er,RelativeCore.shrink_zero,h0,axis]
  · intro p
    have es : s 0 = 1 := Subtype.ext (by norm_num [s])
    norm_num [f,es,RelativeCore.shrink_one]
  · intro p
    have er : r 1 = 1 := Subtype.ext (by norm_num [r])
    norm_num [er,h1]
  · intro t p hp
    dsimp only
    split
    · exact rimL (f t p) hp
    · exact hr _ _ hp


/-- Reparametrize the travel in the pullback bundle by a cutoff. Over the
stationary neighborhood all those parameter choices have the same label.
The parameter is zero on the fixed faces, forcing identity travel there. -/
theorem move_of_supported (R : Representative n A) (O : Set R.M) (Z : Set X)
    (F : C(R.M × Time,X)) (hf : ∀ w, F (w,0) = R.f w)
    (ho : ∀ w ∈ O, ∀ t, F (w,t) ∈ Z)
    (closed : IsClosed (bd R.M \ O)) (K : Set R.M) (hK : IsClosed K)
    (sep : Disjoint (bd R.M \ O) K) (supp : ∀ w ∉ K, ∀ t, F (w,t) = R.f w) :
    ∃ b : Move R O Z, b.F = F := by
  let : CompactSpace R.M := R.compact
  obtain ⟨χ,hχ,h1,hI⟩ := exists_continuous_zero_one_of_isClosed closed hK sep
  let s : R.M → Time → Time := fun w t => ⟨χ w * t.val, mul_nonneg (hI w).1 t.property.1,
    (mul_le_of_le_one_left t.property.1 (hI w).2).trans t.property.2⟩
  have hs (w : R.M) (t : Time) : F (w,s w t) = F (w,t) := by
    by_cases hw : w ∈ K
    · have eq : χ w = 1 := h1 hw
      exact congrArg (fun r => F (w,r)) (Subtype.ext (by simp [s,eq]))
    · exact (supp w hw _).trans (supp w hw t).symm
  let B := target R
  let P := B.pullback F
  let T := fun i => (Transport.moves P i).some
  let change : ∀ {x y : X}, x = y → B.Fiber x ≃ₗ[ℝ] B.Fiber y :=
    fun {_ _} h => h ▸ LinearEquiv.refl ℝ _
  have castPoint {x y : X} (h : x = y) (v : B.Fiber x) :
      B.point y (change h v) = B.point x v := by
    subst y
    rfl
  let carry := fun (w : R.M) (t : Time) =>
    ((change (hf w).symm).trans (Transport.travel P T w 0 (s w t))).trans (change (hs w t))
  have point (w : R.M) (t : Time) (v : B.Fiber (R.f w)) :
      B.point _ (carry w t v) = B.point (F (w,s w t))
        (Transport.travel P T w 0 (s w t) (change (hf w).symm v)) :=
    castPoint (hs w t) _
  have still (w : R.M) (t : Time) (e : s w t = 0) (v : B.Fiber (R.f w)) :
      B.point _ (carry w t v) = B.point _ v := by
    rw [point,e]
    exact (congrArg (B.point (F (w,0))) (Transport.travel_same P T w 0
      (change (hf w).symm v))).trans (castPoint _ _)
  refine ⟨⟨F,hf,fun w hw => supp w (Set.disjoint_left.mp sep hw),ho,carry,
    fun w => still w 0 (Subtype.ext (by simp [s])),?_,?_⟩,rfl⟩
  · intro w hw t
    have eq : χ w = 0 := hχ hw
    exact still w t (Subtype.ext (by simp [s,eq]))
  let Q := B.pullback R.f
  let x : Q.Total × Time → R.M := fun z => Q.proj z.1
  let v : ∀ z : Q.Total × Time, P.Fiber (x z,0) := fun z =>
    change (hf (x z)).symm (Q.vector z.1)
  have cx : Continuous x := (Transport.proj_cont Q).comp continuous_fst
  have cs : Continuous (fun z : Q.Total × Time => s (x z) z.2) :=
    ((χ.continuous.comp cx).mul continuous_snd.subtype_val).subtype_mk _
  have cv : Continuous (fun z => P.point (x z,0) (v z)) := by
    apply (Transport.pull_cont B F _ (cx.prodMk continuous_const) v).mpr
    refine ((Transport.pull_cont B R.f x cx (fun z => Q.vector z.1)).mp
      ((Transport.taut Q).comp continuous_fst)).congr ?_
    exact fun z => (castPoint (hf (x z)).symm _).symm
  exact ((Transport.pull_cont B F _ (cx.prodMk cs) _).mp
    (Transport.travel_cont P T x _ _ v cx continuous_const cs cv)).congr
      (fun z => (point (x z) z.2 _).symm)

theorem coreCollars {c : ClassData R (k+1)} {D : Triv (target R) c.g j}
    {a : Tube R.M (k+1) (k+1)} (e : Extension c D a)
    (tube : C(Time × Sphere (k+1),R.M))
    (start : ∀ x, tube (0,x) = attach a (x,center _)) :
    ∃ G J : C(Time × Disk (k+1),X),
      (∀ y, G (0,y) = c.g y) ∧ (∀ y, J (0,y) = G (1,y)) ∧
      (∀ t x, G (t,rim x) = R.f (e.H (t,x,center _))) ∧
      ∀ t x, J (t,rim x) = R.f (tube (t,x)) := by
  let b : C(Sphere (k+1) × Time,X) := ⟨fun z => R.f (e.H (z.2,z.1,center _)),
    R.f.continuous.comp (e.H.continuous.comp
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))⟩
  obtain ⟨g,g0,gb⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension (k+1)
    c.g b (fun x => (congrArg R.f (e.start (x,center _))).trans (c.matchesRim x).symm)
  let d : C(Disk (k+1),X) := ⟨fun x => g (x,1),g.continuous.comp
    (continuous_id.prodMk continuous_const)⟩
  let u : C(Sphere (k+1) × Time,X) := ⟨fun z => R.f (tube z.swap),
    R.f.continuous.comp (tube.continuous.comp continuous_swap)⟩
  obtain ⟨h,h0,hb⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension (k+1)
    d u (fun x => (congrArg R.f ((start x).trans (e.finish (x,center _)).symm)).trans
      (gb x 1).symm)
  exact ⟨⟨fun z => g z.swap,g.continuous.comp continuous_swap⟩,
    ⟨fun z => h z.swap,h.continuous.comp continuous_swap⟩,g0,h0,
    fun t x => gb x t,fun t x => hb x t⟩


/-- Vertical projection onto the negative hemisphere. -/
def floorPoint (x : Disk (k+1)) : E (k+1) :=
  x.val - (x.val 0 + Real.sqrt (1 - ‖x.val‖^2 + (x.val 0)^2)) •
    (PiLp.single 2 0 (1:ℝ) : E (k+1))

lemma floor_zero (x : Disk (k+1)) :
    floorPoint x 0 = -Real.sqrt (1 - ‖x.val‖^2 + (x.val 0)^2) := by
  simp [floorPoint]
lemma floor_succ (x : Disk (k+1)) (i : Fin k) :
    floorPoint x i.succ = x.val i.succ := by
  simp [floorPoint]

lemma floor_norm (x : Disk (k+1)) : ‖floorPoint x‖ = 1 := by
  have h := x.property
  rw [Metric.mem_closedBall,dist_zero_right] at h
  have hh : 0 ≤ 1 - ‖x.val‖^2 + (x.val 0)^2 := by
    nlinarith [norm_nonneg x.val,sq_nonneg (x.val 0)]
  have eq := EuclideanSpace.real_norm_sq_eq x.val
  rw [Fin.sum_univ_succ] at eq
  have e : ‖floorPoint x‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,floor_zero,neg_sq,Real.sq_sqrt hh]
    simp_rw [floor_succ]
    linarith
  nlinarith [norm_nonneg (floorPoint x)]

def lower (x : Disk (k+1)) : Sphere (k+1) :=
  ⟨floorPoint x,by rw [Metric.mem_sphere,dist_zero_right,floor_norm]⟩

lemma lower_fixed (x : Sphere (k+1)) (hx : x.val 0 ≤ 0) :
    lower (rim x) = x := by
  have h := x.property
  rw [Metric.mem_sphere,dist_zero_right] at h
  apply Subtype.ext
  change floorPoint (rim x) = _
  simp [floorPoint,rim,h,Real.sqrt_sq_eq_abs,abs_of_nonpos hx]

def compress (k : ℕ) : C(Time × Disk (k+1),Disk (k+1)) where
  toFun z := ⟨(1-z.1.val) • z.2.val + z.1.val • floorPoint z.2,
    (convex_closedBall (0 : E (k+1)) 1) z.2.property (lower z.2).property.le
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold floorPoint
    have h : Continuous (fun z : Time × Disk (k+1) => z.2.val 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_snd.subtype_val
    fun_prop

lemma compress_zero (x : Disk (k+1)) : compress k (0,x) = x := by
  apply Subtype.ext
  simp [compress]
lemma compress_one (x : Disk (k+1)) : compress k (1,x) = rim (lower x) := by
  apply Subtype.ext
  simp [compress,rim,lower]
lemma compress_fixed (t : Time) (x : Sphere (k+1)) (hx : x.val 0 ≤ 0) :
    compress k (t,rim x) = rim x := by
  have e : floorPoint (rim x) = (rim x).val := congrArg Subtype.val (lower_fixed x hx)
  apply Subtype.ext
  change (1-t.val) • (rim x).val + t.val • floorPoint (rim x) = _
  rw [e,← add_smul,sub_add_cancel,one_smul]

/-- Once the boundary cap is constant, the very same target core supplies
the disk deformation, fixed on the common rim, and a filling throughout. -/
theorem pushCore (g : C(Disk (k+1),X)) (x₀ : X)
    (h : ∀ x : Sphere (k+1), x.val 0 ≤ 0 → g (rim x) = x₀) :
    ∃ G : C(Time × Disk (k+1),X), (∀ y, G (0,y) = g y) ∧
      (∀ t x, x.val 0 ≤ 0 → G (t,rim x) = x₀) ∧
      ∀ y, G (1,y) = x₀ := by
  refine ⟨g.comp (compress k),fun y => congrArg g (compress_zero y),?_,?_⟩
  · intro t x hx
    exact (congrArg g (compress_fixed t x hx)).trans (h x hx)
  · intro y
    refine (congrArg g (compress_one y)).trans (h _ ?_)
    change floorPoint y 0 ≤ 0
    rw [floor_zero]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)

open OpenCoreTwist (polar_sq upper upper_zero upper_polar latitude)

lemma onRim (h : Handle R O k) (x : E k) (hx : ‖x‖ = 1) :
    h.disk (x,0) = cap h x := by
  let p : Block k := (⟨x,by rw [Metric.mem_closedBall,dist_zero_right,hx]⟩,center _)
  obtain ⟨r,_,hr,e⟩ := h.standard
  have eq : roundAt p = (0,x,0) := by
    simp [roundAt,p,center,hx]
    norm_num
    ext i
    simp
  exact (e p (show r < ‖x‖ by rw [hx]; exact hr)).trans (congrArg h.chart eq)

/-- Specialize the push to an opened disk after flattening the coordinate
cap. Its trace is specified at every point of the upper hemisphere. -/
theorem diskHomotopy (h : Handle R O k) (f : C(R.M,X)) (x₀ : X)
    (flat : ∀ x : Disk k, f (cap h x.val) = x₀) (g : C(Disk (k+1),X))
    (seam : ∀ z, g (rim z) = f (opened h z)) :
    ∃ G : C(Time × Disk (k+1),X), (∀ y, G (0,y) = g y) ∧
      (∀ y, G (1,y) = x₀) ∧ (∀ t z, z.val 0 ≤ 0 → G (t,rim z) = x₀) ∧
      ∃ D : C(Time × Disk k,X),
        (∀ x, D (0,x) = f (h.disk (x.val,0))) ∧
        (∀ x, D (1,x) = x₀) ∧ (∀ t x, ‖x.val‖ = 1 → D (t,x) = x₀) ∧
        ∀ t x, D (t,x) = G (t,rim (upper k x)) := by
  have fixed (x : Sphere (k+1)) (hx : x.val 0 ≤ 0) : g (rim x) = x₀ := by
    have sq := polar_sq x
    have norm : ‖polar x‖ ≤ 1 := by nlinarith [sq_nonneg (x.val 0)]
    have e := flat ⟨polar x,by rw [Metric.mem_closedBall,dist_zero_right]; exact norm⟩
    rw [seam,opened]
    split
    · rw [onRim h _ (by nlinarith [norm_nonneg (polar x)])]
      exact e
    · exact e
  obtain ⟨G,g0,gs,g1⟩ := pushCore g x₀ fixed
  refine ⟨G,g0,g1,gs,⟨fun z => G (z.1,rim (upper k z.2)),
    G.continuous.comp (continuous_fst.prodMk
      (((upper k).continuous.comp continuous_snd).subtype_val.subtype_mk _))⟩,?_,
    fun x => g1 _,?_,fun _ _ => rfl⟩
  · intro x
    change G (0,rim (upper k x)) = _
    rw [g0,seam,opened,ite_eq_left (by rw [upper_zero]; exact Real.sqrt_nonneg _),upper_polar]
  · intro t x hx
    exact gs t (upper k x) (by rw [upper_zero,hx]; norm_num)


/-- Do not lose the chosen relative class by selecting an unrelated
nullhomotopy of the thickening. During fibre contraction keep the core
unchanged, then push it to its negative hemisphere. -/
theorem thicken (h : Handle R O k) (f : C(R.M,X)) (x₀ : X)
    (flat : ∀ x : Disk k, f (cap h x.val) = x₀)
    (edge : ∀ p : Block k, ‖p.1.val‖ = 1 → f (blockMap h p) = x₀)
    (g : C(Disk (k+1),X)) (seam : ∀ z, g (rim z) = f (opened h z)) :
    ∃ (B : (f.comp (blockMap h)).Homotopy (ContinuousMap.const _ x₀))
      (G : g.Homotopy (ContinuousMap.const _ x₀)),
      (∀ t p, ‖p.1.val‖ = 1 → B (t,p) = x₀) ∧
      (∀ t z, z.val 0 ≤ 0 → G (t,rim z) = x₀) ∧
      ∀ t x, B (t,axis x) = G (t,rim (upper k x)) := by
  obtain ⟨G,g0,g1,gs,D,d0,d1,ds,trace⟩ := diskHomotopy h f x₀ flat g seam
  let u := f.comp (blockMap h)
  let v : C(Block k,X) := ⟨fun p => D (0,p.1),
    D.continuous.comp (continuous_const.prodMk continuous_fst)⟩
  let a : Time → Block k → Block k := fun t p =>
    (p.1,RelativeCore.shrink _ (unitInterval.symm t,p.2))
  have a0 (p : Block k) : a 0 p = p := by simp [a,RelativeCore.shrink_one]
  have a1 (p : Block k) : a 1 p = axis p.1 := by simp [a,axis,RelativeCore.shrink_zero]
  have ax (t : Time) (x : Disk k) : a t (axis x) = axis x := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (unitInterval.symm t).val • (0 : E (k+1)) = 0
    exact smul_zero _
  let C₁ : u.Homotopy v := ⟨⟨fun z => u (a z.1 z.2),u.continuous.comp
    (continuous_snd.fst.prodMk ((RelativeCore.shrink _).continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd.snd)))⟩,
    fun p => congrArg u (a0 p),fun p => (congrArg u (a1 p)).trans (d0 p.1).symm⟩
  let C₂ : v.Homotopy (ContinuousMap.const _ x₀) :=
    ⟨⟨fun z => D (z.1,z.2.1),D.continuous.comp (continuous_fst.prodMk continuous_snd.fst)⟩,
      fun _ => rfl,fun p => d1 p.1⟩
  let G₂ : g.Homotopy (ContinuousMap.const _ x₀) := ⟨G,g0,g1⟩
  refine ⟨C₁.trans C₂,(ContinuousMap.Homotopy.refl g).trans G₂,?_,?_,?_⟩
  · intro t p hp
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact edge (a _ p) hp
    · exact ds _ _ hp
  · intro t z hz
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact (g0 _).symm.trans (gs 0 z hz)
    · exact gs _ z hz
  · intro t x
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split
    · exact (congrArg u (ax _ x)).trans ((d0 x).symm.trans ((trace 0 x).trans (g0 _)))
    · exact trace _ x


/-- If the difference on the glued sphere extends across the core then
compressing the filling towards the model hemisphere gives a nullhomotopy
fixed on the equator. Fibre contraction makes it relative to the whole
attaching face, even if the original difference varies along the fibres. -/
theorem round_of_filling (L : Block k → FrameChange d)
    (hL : Continuous (fun z : Block k × V d => L z.1 z.2))
    (rimL : ∀ p : Block k, ‖p.1.val‖ = 1 → L p = LinearEquiv.refl ℝ _)
    (A : Disk (k+1) → FrameChange d)
    (hA : Continuous (fun z : Disk (k+1) × V d => A z.1 z.2))
    (actual : ∀ x, A (rim (upper k x)) = L (axis x))
    (model : ∀ x : Sphere (k+1), x.val 0 ≤ 0 → A (rim x) = LinearEquiv.refl ℝ _) :
    relRound L := by
  refine round_of_axis L hL rimL (fun t x => A (compress k (t,rim (upper k x))))
    ?_ ?_ ?_ ?_
  · exact hA.comp (((compress k).continuous.comp (continuous_fst.fst.prodMk
      (((upper k).continuous.comp continuous_fst.snd).subtype_val.subtype_mk _))).prodMk
        continuous_snd)
  · intro x
    rw [compress_zero,actual]
  · intro x
    rw [compress_one]
    apply model
    change floorPoint _ 0 ≤ 0
    rw [floor_zero]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  · intro t x hx
    have he : (upper k x).val 0 ≤ 0 := by rw [upper_zero,hx]; norm_num
    rw [compress_fixed _ _ he,model _ he]


lemma disk_bound (x : Disk k) : ‖x.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using x.property

lemma upper_latitude (x : Sphere (k+1)) (hx : 0 ≤ x.val 0) :
    upper k (latitude k x) = x := by
  apply Subtype.ext
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [upper_zero]
    change Real.sqrt (1-‖polar x‖^2) = _
    rw [show 1-‖polar x‖^2 = (x.val 0)^2 by linarith [polar_sq x], Real.sqrt_sq hx]
  | succ i => exact congrArg (fun y : E k => y i) (upper_polar (latitude k x))

lemma latitude_upper (x : Disk k) : latitude k (upper k x) = x :=
  Subtype.ext (upper_polar x)

/-- Push an outer annulus onto the rim, supported in a slightly larger
annulus. This operation never moves a point closer to the origin. -/
theorem radialCollar (k : ℕ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ W : C(Time × Disk k,Disk k), (∀ x, W (0,x) = x) ∧
      (∀ t x, ‖x.val‖ ≤ r → W (t,x) = x) ∧
      (∀ t x, ‖x.val‖ = 1 → W (t,x) = x) ∧
      (∀ t x, ‖x.val‖ ≤ ‖(W (t,x)).val‖) ∧
      ∀ x, s ≤ ‖x.val‖ → ‖(W (1,x)).val‖ = 1 := by
  obtain ⟨χ,h0,h1,hχ⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_le (show Continuous (fun x : Disk k => ‖x.val‖) from continuous_subtype_val.norm)
      (continuous_const (y := r)))
    (isClosed_le (continuous_const (y := s)) continuous_subtype_val.norm)
    (Set.disjoint_left.mpr (fun _ h l => hrs.not_ge (le_trans l h)))
  let a : Time × Disk k → ℝ := fun z => max ‖z.2.val‖ (1-z.1.val * χ z.2)
  have ha (z : Time × Disk k) : 0 < a z := by
    unfold a
    by_cases h : ‖z.2.val‖ ≤ r
    · have e : χ z.2 = 0 := h0 h
      simp [e]
    · exact lt_max_of_lt_left (hr.trans (lt_of_not_ge h))
  have hb (z : Time × Disk k) : a z ≤ 1 := max_le (disk_bound _)
    (sub_le_self _ (mul_nonneg z.1.property.1 (hχ _).1))
  have hn (z : Time × Disk k) :
      ‖(a z)⁻¹ • z.2.val‖ = ‖z.2.val‖ / a z := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ha z)),div_eq_inv_mul]
  let W : C(Time × Disk k,Disk k) := ⟨fun z => ⟨(a z)⁻¹ • z.2.val,by
    rw [Metric.mem_closedBall,dist_zero_right,hn,div_le_iff₀ (ha z),one_mul]
    exact le_max_left _ _⟩,
    by apply Continuous.subtype_mk; exact (((show Continuous a by unfold a; fun_prop).inv₀
      (fun z => (ha z).ne')).smul continuous_snd.subtype_val)⟩
  have fixed (t : Time) (x : Disk k) (h : a (t,x) = 1) : W (t,x) = x := by
    apply Subtype.ext
    change (a (t,x))⁻¹ • x.val = x.val
    rw [h,inv_one,one_smul]
  refine ⟨W,fun x => fixed 0 x ?_,?_,?_,?_,?_⟩
  · simp [a,max_eq_right (disk_bound x)]
  · intro t x hx
    have e : χ x = 0 := h0 hx
    exact fixed t x (by simp [a,e,max_eq_right (disk_bound x)])
  · intro t x hx
    exact fixed t x (le_antisymm (hb _) (hx.ge.trans (le_max_left _ _)))
  · intro t x
    exact (le_div_iff₀ (ha (t,x))).mpr
      (mul_le_of_le_one_right (norm_nonneg _) (hb _)) |>.trans_eq (hn (t,x)).symm
  · intro x hx
    have e : χ x = 1 := h1 hx
    exact (hn (1,x)).trans (by
      simp [a,e,div_self (hr.trans_le (hrs.le.trans hx)).ne'])


/-- Extend the change in the upper hemisphere over the parameter disk,
leaving the other hemisphere fixed. -/
lemma warpDisk (W : C(Time × Disk k,Disk k)) (w0 : ∀ x, W (0,x) = x)
    (wr : ∀ t x, ‖x.val‖ = 1 → W (t,x) = x) :
    ∃ Q : C(Time × Disk (k+1),Disk (k+1)), (∀ x, Q (0,x) = x) ∧
      (∀ t x, Q (t,rim (upper k x)) = rim (upper k (W (t,x)))) ∧
      (∀ t x, x.val 0 ≤ 0 → Q (t,rim x) = rim x) := by
  let f : Sphere (k+1) × Time → Disk (k+1) := fun z =>
    rim (upper k (W (z.2,latitude k z.1)))
  have eq (x : Sphere (k+1)) (t : Time) (h : x.val 0 = 0) : f (x,t) = rim x := by
    have hx : ‖(latitude k x).val‖ = 1 := by
      change ‖polar x‖ = 1
      nlinarith [polar_sq x,norm_nonneg (polar x)]
    unfold f
    dsimp only
    rw [wr _ _ hx,upper_latitude _ h.ge]
  let b : C(Sphere (k+1) × Time,Disk (k+1)) :=
    ⟨fun z => if 0 ≤ z.1.val 0 then f z else rim z.1,
      Continuous.if_le (((upper k).continuous.comp (W.continuous.comp
        (continuous_snd.prodMk ((latitude k).continuous.comp continuous_fst)))).subtype_val.subtype_mk _)
        (continuous_fst.subtype_val.subtype_mk _) continuous_const
        ((PiLp.continuous_apply 2 _ 0).comp continuous_fst.subtype_val)
        (fun z hz => eq z.1 z.2 hz.symm)⟩
  have b0 (x : Sphere (k+1)) : b (x,0) = rim x := by
    change (if 0 ≤ x.val 0 then f (x,0) else rim x) = _
    split
    · rename_i h
      simp only [f,w0,upper_latitude _ h]
    · rfl
  obtain ⟨Q,q0,qb⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension (k+1)
    (ContinuousMap.id _) b b0
  refine ⟨⟨fun z => Q z.swap,Q.continuous.comp continuous_swap⟩,q0,?_,?_⟩
  · intro t x
    refine (qb (upper k x) t).trans ?_
    change (if 0 ≤ (upper k x).val 0 then f (upper k x,t) else rim (upper k x)) = _
    rw [ite_eq_left (by rw [upper_zero]; exact Real.sqrt_nonneg _)]
    simp only [f,latitude_upper]
  · intro t x hx
    refine (qb x t).trans ?_
    change (if 0 ≤ x.val 0 then f (x,t) else rim x) = _
    split
    · exact eq x t (le_antisymm hx (by assumption))
    · rfl

theorem collaredThicken (h : Handle R O k) (f : C(R.M,X)) (x₀ : X)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < 1)
    (flat : ∀ x : Disk k, f (cap h x.val) = x₀)
    (edge : ∀ p : Block k, r ≤ ‖p.1.val‖ → f (blockMap h p) = x₀)
    (g : C(Disk (k+1),X)) (seam : ∀ z, g (rim z) = f (opened h z)) :
    ∃ (B : (f.comp (blockMap h)).Homotopy (ContinuousMap.const _ x₀))
      (G : g.Homotopy (ContinuousMap.const _ x₀)),
      (∀ t p, s ≤ ‖p.1.val‖ → B (t,p) = x₀) ∧
      (∀ t z, z.val 0 ≤ 0 → G (t,rim z) = x₀) ∧
      ∀ t x, B (t,axis x) = G (t,rim (upper k x)) := by
  obtain ⟨W,w0,win,wr,mono,w1⟩ := radialCollar k hr hrs
  obtain ⟨Q,q0,qu,ql⟩ := warpDisk W w0 wr
  obtain ⟨B,G,br,gl,bg⟩ := thicken h f x₀ flat
    (fun p e => edge p (by rw [e]; exact (hrs.trans hs).le)) g seam
  let b := f.comp (blockMap h)
  let P : C(Block k,Block k) := ⟨fun p => (W (1,p.1),p.2),
    (W.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd⟩
  have stays (t : Time) (p : Block k) : b (W (t,p.1),p.2) = b p := by
    rcases le_total ‖p.1.val‖ r with l|l
    · rw [win _ _ l]
    · exact (edge (W (t,p.1),p.2) (l.trans (mono t p.1))).trans (edge p l).symm
  let D : C(Disk (k+1),Disk (k+1)) := ⟨fun x => Q (1,x),
    Q.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let B₁ : b.Homotopy (b.comp P) :=
    ⟨⟨fun z => b z.2,b.continuous.comp continuous_snd⟩,fun _ => rfl,fun p => (stays 1 p).symm⟩
  let G₁ : g.Homotopy (g.comp D) :=
    ⟨g.comp Q,fun x => congrArg g (q0 x),fun _ => rfl⟩
  have seam' (x : Disk k) : b (axis x) = g (rim (upper k x)) :=
    (B.apply_zero _).symm.trans ((bg 0 x).trans (G.apply_zero _))
  have early (t : Time) (x : Disk k) : B₁ (t,axis x) = G₁ (t,rim (upper k x)) :=
    (stays t (axis x)).symm.trans ((seam' (W (t,x))).trans (congrArg g (qu t x).symm))
  have late (t : Time) (x : Disk k) : B (t,P (axis x)) = G (t,D (rim (upper k x))) :=
    (bg t (W (1,x))).trans (congrArg (fun y => G (t,y)) (qu 1 x).symm)
  have last (t : Time) (z : Sphere (k+1)) (hz : z.val 0 ≤ 0) :
      G (t,D (rim z)) = x₀ :=
    (congrArg (fun y => G (t,y)) (ql 1 z hz)).trans (gl t z hz)
  let B₂ : (b.comp P).Homotopy (ContinuousMap.const _ x₀) := B.compContinuousMap P
  let G₂ : (g.comp D).Homotopy (ContinuousMap.const _ x₀) := G.compContinuousMap D
  refine ⟨B₁.trans B₂,G₁.trans G₂,?_,?_,?_⟩
  · intro t p hp
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact edge p (hrs.le.trans hp)
    · exact br _ (P p) (w1 _ hp)
  · intro t z hz
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact (congrArg g (ql _ z hz)).trans ((G.apply_zero _).symm.trans (gl 0 _ hz))
    · exact last _ z hz
  · intro t x
    rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
    split
    · exact early _ x
    · exact late _ x

/-- Glue a compactly parametrized family of local deformations to the
stationary deformation off an open set. The parametrization may identify
points along seams. No separation condition on the target is needed. -/
theorem pasteTracks {M P Y : Type} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace Y] [T2Space M] [CompactSpace M] [CompactSpace P]
    (f : C(M,Y)) (p : C(P,M)) (U : Set M) (ho : IsOpen U)
    (hu : U ⊆ Set.range p) (H : C(Time × P,Y))
    (h0 : ∀ x, H (0,x) = f (p x))
    (hs : ∀ t x y, p x = p y → H (t,x) = H (t,y))
    (hf : ∀ t x, p x ∉ U → H (t,x) = f (p x)) :
    ∃ F : C(Time × M,Y), (∀ x, F (0,x) = f x) ∧
      (∀ t x, F (t,p x) = H (t,x)) ∧ ∀ t x, x ∉ U → F (t,x) = f x := by
  let : CompactSpace (↥(Uᶜ : Set M)) := isCompact_iff_compactSpace.mp ho.isClosed_compl.isCompact
  let q : C(P ⊕ (↥(Uᶜ : Set M)),M) := ⟨Sum.elim p Subtype.val,
    continuous_sum_dom.mpr ⟨p.continuous,continuous_subtype_val⟩⟩
  have hq : Topology.IsQuotientMap q := by
    apply Topology.IsQuotientMap.of_surjective_continuous _ q.continuous
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨y,rfl⟩ := hu hx
      exact ⟨Sum.inl y,rfl⟩
    · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩
  let h : C(P ⊕ (↥(Uᶜ : Set M)), C(Time,Y)) :=
    ⟨Sum.elim (fun x => (⟨fun t => H (t,x),H.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ : C(Time,Y)))
      (fun x => ContinuousMap.const _ (f x.val)),
      continuous_sum_dom.mpr ⟨ContinuousMap.continuous_of_continuous_uncurry _ (H.continuous.comp continuous_swap),
        ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp continuous_fst.subtype_val)⟩⟩
  have fac : Function.FactorsThrough h q := by
    rintro (a|a) (b|b) e <;> ext t
    · exact hs t a b e
    · change p a = b.val at e
      exact (hf t a (e.symm ▸ b.property)).trans (congrArg f e)
    · change a.val = p b at e
      exact (congrArg f e).trans (hf t b (e ▸ a.property)).symm
    · exact congrArg f e
  let l := hq.lift h fac
  have hl (x) : l (q x) = h x :=
    congrArg (fun m : C(_, C(Time,Y)) => m x) (hq.lift_comp h fac)
  let F : C(Time × M,Y) := ⟨fun z => l z.2 z.1,l.uncurry.continuous.comp continuous_swap⟩
  have inside (t : Time) (x : P) : F (t,p x) = H (t,x) :=
    DFunLike.congr_fun (hl (.inl x)) t
  have outside (t : Time) (x : M) (hx : x ∉ U) : F (t,x) = f x :=
    DFunLike.congr_fun (hl (.inr ⟨x,hx⟩)) t
  refine ⟨F,?_,inside,outside⟩
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨y,rfl⟩ := hu hx
    exact (inside 0 y).trans (h0 y)
  · exact outside 0 x hx

/-- Extend across an outside collar with parameter u from 0 to 1.
The moving interface is u = t(1-u). On that interface the outer
coordinate and inner time both vanish. -/
theorem collarSquare {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (f : C(Time × P,Y)) (H : C(Time × P,Y))
    (h0 : ∀ x, H (0,x) = f (0,x)) :
    ∃ K : C(Time × (Time × P),Y), (∀ x, K (0,x) = f x) ∧
      (∀ t x, K (t,0,x) = H (t,x)) ∧ (∀ t x, K (t,1,x) = f (1,x)) ∧
      ∀ x y, (∀ u, f (u,x) = y) → (∀ u, H (u,x) = y) →
        ∀ t u, K (t,u,x) = y := by
  let a : Time → Time → Time := fun t u => ⟨max (u.val - t.val*(1-u.val)) 0,
    le_max_right _ _,max_le ((sub_le_self _ (mul_nonneg t.property.1
      (sub_nonneg.mpr u.property.2))).trans u.property.2) zero_le_one⟩
  let b : Time → Time → Time := fun t u => ⟨max (t.val - 2*u.val) 0,
    le_max_right _ _,max_le ((sub_le_self _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      u.property.1)).trans t.property.2) zero_le_one⟩
  let K : Time × (Time × P) → Y := fun z =>
    if z.1.val * (1-z.2.1.val) ≤ z.2.1.val then
      f (a z.1 z.2.1,z.2.2) else H (b z.1 z.2.1,z.2.2)
  have hc : Continuous K := by
    unfold K
    refine Continuous.if_le ?_ ?_ (by fun_prop) (by fun_prop) ?_
    · exact f.continuous.comp ((show Continuous (fun z : Time × (Time × P) =>
        a z.1 z.2.1) by unfold a; fun_prop).prodMk continuous_snd.snd)
    · exact H.continuous.comp ((show Continuous (fun z : Time × (Time × P) =>
        b z.1 z.2.1) by unfold b; fun_prop).prodMk continuous_snd.snd)
    rintro ⟨t,u,x⟩ e
    change t.val * (1-u.val) = u.val at e
    have ea : a t u = 0 := Subtype.ext (by simp [a,e])
    have eb : b t u = 0 := Subtype.ext (by
      change max (t.val - 2*u.val) 0 = 0
      exact max_eq_right (by nlinarith [t.property.2,u.property.1]))
    simpa only [ea,eb] using (h0 x).symm
  refine ⟨⟨K,hc⟩,?_,?_,?_,?_⟩
  · rintro ⟨u,x⟩
    have eq : a 0 u = u := Subtype.ext (by simp [a,max_eq_left u.property.1])
    change K (0,u,x) = _
    simp [K,eq,u.property.1]
  · intro t x
    have ea : a t 0 = 0 := Subtype.ext (by simp [a,t.property.1])
    have eb : b t 0 = t := Subtype.ext (by simp [b,max_eq_left t.property.1])
    change K (t,0,x) = _
    simp only [K,ea,eb]
    split
    · rename_i ht
      have eq : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.property.1)
      rw [eq,h0]
    · rfl
  · intro t x
    have ea : a t 1 = 1 := Subtype.ext (by norm_num [a])
    change K (t,1,x) = _
    simp [K,ea]
  · intro x y h₁ h₂ t u
    change K (t,u,x) = _
    simp [K,h₁,h₂]

/-- Extension over a block with an exterior product collar. The open set
U can avoid a stationary part of the block, provided the corresponding
collar lines are also stationary. -/
theorem collarExtension {P D M Y : Type} [TopologicalSpace P] [TopologicalSpace D]
    [TopologicalSpace M] [TopologicalSpace Y] [CompactSpace P] [CompactSpace D]
    [CompactSpace M] [T2Space M] (f : C(M,Y)) (j : C(P,M)) (i : C(D,P))
    (a : C(Time × D,M)) (ja : ∀ x, a (0,x) = j (i x))
    (ij : Function.Injective j) (ia : Function.Injective a)
    (only : ∀ u x y, a (u,x) = j y → u = 0)
    (U : Set M) (ho : IsOpen U) (hu : U ⊆ Set.range j ∪ Set.range a)
    (H : C(Time × P,Y)) (h0 : ∀ x, H (0,x) = f (j x))
    (fix : ∀ t x, j x ∉ U → H (t,x) = f (j x))
    (edge : ∀ u x, a (u,x) ∉ U → u ≠ 1 →
      (∀ v, f (a (v,x)) = f (j (i x))) ∧ (∀ t, H (t,i x) = f (j (i x)))) :
    ∃ F : C(Time × M,Y), (∀ x, F (0,x) = f x) ∧
      (∀ t x, F (t,j x) = H (t,x)) ∧ ∀ t x, x ∉ U → F (t,x) = f x := by
  let B : C(Time × D,Y) := ⟨fun z => H (z.1,i z.2),
    H.continuous.comp (continuous_fst.prodMk (i.continuous.comp continuous_snd))⟩
  obtain ⟨K,k0,ki,ko,ks⟩ := collarSquare (f.comp a) B
    (fun x => (h0 (i x)).trans (congrArg f (ja x).symm))
  let q : C(P ⊕ (Time × D),M) := ⟨Sum.elim j a,
    continuous_sum_dom.mpr ⟨j.continuous,a.continuous⟩⟩
  let L : C(P ⊕ (Time × D),C(Time,Y)) := ⟨Sum.elim
    (fun x => (⟨fun t => H (t,x),H.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ : C(Time,Y)))
    (fun x => (⟨fun t => K (t,x),K.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ : C(Time,Y))),
    continuous_sum_dom.mpr ⟨ContinuousMap.continuous_of_continuous_uncurry _
      (H.continuous.comp continuous_swap),ContinuousMap.continuous_of_continuous_uncurry _
      (K.continuous.comp continuous_swap)⟩⟩
  let T : C(Time × (P ⊕ (Time × D)),Y) :=
    ⟨fun z => L z.2 z.1,L.uncurry.continuous.comp continuous_swap⟩
  have cover : U ⊆ Set.range q := by
    intro x hx
    rcases hu hx with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact ⟨.inl z,rfl⟩
    · exact ⟨.inr z,rfl⟩
  have join (t u : Time) (x : D) (y : P) (h : a (u,x) = j y) : K (t,u,x) = H (t,y) := by
    obtain rfl := only u x y h
    rw [← ij ((ja x).symm.trans h)]
    exact ki t x
  have agree : ∀ t x y, q x = q y → T (t,x) = T (t,y) := by
    rintro t (x|⟨u,x⟩) (y|⟨v,y⟩) e
    · exact congrArg (fun z => H (t,z)) (ij e)
    · exact (join t v y x e.symm).symm
    · exact join t u x y e
    · exact congrArg (fun z => K (t,z)) (ia e)
  have init : ∀ x, T (0,x) = f (q x) := by
    rintro (x|x)
    · exact h0 x
    · exact k0 x
  have still : ∀ t x, q x ∉ U → T (t,x) = f (q x) := by
    rintro t (x|⟨u,x⟩) e
    · exact fix t x e
    · by_cases h : u = 1
      · subst u
        exact ko t x
      obtain ⟨g,b⟩ := edge u x e h
      exact (ks x (f (j (i x))) g b t u).trans (g u).symm
  obtain ⟨F,hF,hT,hout⟩ := pasteTracks f q U ho cover T init agree still
  exact ⟨F,hF,fun t x => hT t (.inl x),hout⟩

lemma block_inj (h : Handle R O k) : Function.Injective (blockMap h) := by
  intro x y he
  have eq := h.smooth.2.1.injective
    (a₁ := ⟨pos x,x.1.property,x.2.property⟩)
    (a₂ := ⟨pos y,y.1.property,y.2.property⟩) he
  have p : pos x = pos y := congrArg Subtype.val eq
  exact Prod.ext (Subtype.ext (congrArg Prod.fst p)) (Subtype.ext (congrArg Prod.snd p))

theorem extendBlock (h : Handle R O k) {U V : Set R.M} (a : Outside h U V)
    (f : C(R.M,X)) (x₀ : X) (flat : ∀ x ∈ V, f x = x₀)
    (g : C(Disk (k+1),X)) (seam : ∀ z, g (rim z) = f (opened h z)) :
    ∃ (F : C(Time × R.M,X)) (G : g.Homotopy (ContinuousMap.const _ x₀)),
      (∀ w, F (0,w) = f w) ∧ (∀ t w, w ∉ U → F (t,w) = f w) ∧
      (∀ p, F (1,blockMap h p) = x₀) ∧
      ∀ t z, G (t,rim z) = F (t,opened h z) := by
  let : CompactSpace R.M := R.compact
  obtain ⟨B,G,bs,gl,bg⟩ := collaredThicken h f x₀ a.small.1 a.small.2.1 a.small.2.2
    (fun x => flat _ (a.caps x)) (fun p hp => flat _ (a.annulus p hp)) g seam
  have old (p : Block k) (hp : a.s ≤ ‖p.1.val‖) : f (blockMap h p) = x₀ :=
    flat _ (a.annulus p (a.small.2.1.le.trans hp))
  have fix (t : Time) (p : Block k) (hp : blockMap h p ∉ U) :
      B (t,p) = f (blockMap h p) := by
    have l := le_of_not_gt (fun e => hp (a.inner p e))
    exact (bs t p l).trans (old p l).symm
  obtain ⟨F,f0,fb,ff⟩ := collarExtension f (blockMap h) (wall k) a.a a.start
    (block_inj h) a.inj a.only U a.openedSet a.cover B.toContinuousMap B.apply_zero fix
    (fun u x hu ne => by
      have l : a.s ≤ ‖x.1.val‖ := le_of_not_gt (fun e => hu (a.band u ne x e))
      have h0 := old (wall k x) l
      exact ⟨fun v => (flat _ (a.outer v x l)).trans h0.symm,
        fun t => (bs t (wall k x) l).trans h0.symm⟩)
  refine ⟨F,G,f0,ff,fun p => (fb 1 p).trans (B.apply_one p),?_⟩
  intro t z
  rw [opened]
  split
  · rename_i hz
    exact ((fb t (axis (latitude k z))).trans ((bg t (latitude k z)).trans
      (congrArg (fun x => G (t,rim x)) (upper_latitude z hz)))).symm
  · rename_i hz
    let x := latitude k z
    exact (gl t z (le_of_not_ge hz)).trans
      ((ff t (cap h x.val) (a.protect x)).trans (flat _ (a.caps x))).symm

/-- Run deformations with disjoint open supports simultaneously. They
agree on intersections of the closures since each is stationary there. -/
theorem parallelTracks {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    [CompactSpace M] [T2Space M] {m : ℕ} (f : C(M,Y)) (U : Fin m → Set M)
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (H : Fin m → C(Time × M,Y)) (h0 : ∀ i x, H i (0,x) = f x)
    (hf : ∀ i t x, x ∉ U i → H i (t,x) = f x) :
    ∃ F : C(Time × M,Y), (∀ x, F (0,x) = f x) ∧
      (∀ i t x, (∀ j, i ≠ j → x ∉ U j) → F (t,x) = H i (t,x)) ∧
      ∀ t x, (∀ i, x ∉ U i) → F (t,x) = f x := by
  let P := Σ i, ↥(closure (U i))
  let : ∀ i, CompactSpace (↥(closure (U i))) := fun i =>
    isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let p : C(P,M) := ⟨fun z => z.2.val,
    continuous_sigma_iff.mpr (fun _ => continuous_subtype_val)⟩
  let K : C(P,C(Time,Y)) := ⟨fun z => ⟨fun t => H z.1 (t,z.2.val),
    (H z.1).continuous.comp (continuous_id.prodMk continuous_const)⟩,
    continuous_sigma_iff.mpr (fun i => ContinuousMap.continuous_of_continuous_uncurry _
      ((H i).continuous.comp (continuous_snd.prodMk continuous_fst.subtype_val)))⟩
  let T : C(Time × P,Y) := ⟨fun z => K z.2 z.1,K.uncurry.continuous.comp continuous_swap⟩
  have cover : (⋃ i, U i) ⊆ Set.range p := by
    intro x hx
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨i,x,subset_closure h⟩,rfl⟩
  have agree : ∀ t x y, p x = p y → T (t,x) = T (t,y) := by
    rintro t ⟨i,⟨x,hx⟩⟩ ⟨j,⟨y,hy⟩⟩ e
    change x = y at e
    subst y
    by_cases h : i = j
    · subst j
      rfl
    have ni : x ∉ U i := fun hi =>
      Set.disjoint_left.mp ((hd i j h).closure_right (ho i)) hi hy
    have nj : x ∉ U j := fun hj =>
      Set.disjoint_left.mp ((hd j i (Ne.symm h)).closure_right (ho j)) hj hx
    exact (hf i t x ni).trans (hf j t x nj).symm
  obtain ⟨F,f0,fp,ff⟩ := pasteTracks f p _ (isOpen_iUnion ho) cover T
    (fun z => h0 z.1 z.2.val) agree
    (fun t z h => hf z.1 t z.2.val (fun hz => h (Set.mem_iUnion.mpr ⟨z.1,hz⟩)))
  have out (t : Time) (x : M) (h : ∀ i, x ∉ U i) : F (t,x) = f x :=
    ff t x (by simpa using h)
  refine ⟨F,f0,?_,out⟩
  intro i t x h
  by_cases hx : x ∈ U i
  · exact fp t ⟨i,x,subset_closure hx⟩
  · refine (out t x ?_).trans (hf i t x hx).symm
    intro j
    by_cases e : i = j
    · exact e ▸ hx
    · exact h j e

variable {V₀ U₀ : Set R.M}

def endCenter (a : EndChart R O V₀ U₀ k) : R.M := a.q ⟨0,a.zero⟩

lemma center_outgoing (a : EndChart R O V₀ U₀ k) : endCenter a ∈ O :=
  (a.face _).mpr rfl

theorem flattenChart (a : EndChart R O V₀ U₀ k) :
    ∃ H : C(Time × R.M,R.M), (∀ x, H (0,x) = x) ∧
      (∀ t x, x ∉ U₀ → H (t,x) = x) ∧
      (∀ t x, x ∈ O → H (t,x) ∈ O) ∧
      ∀ x ∈ V₀, H (1,x) = endCenter a := by
  let : CompactSpace R.M := R.compact
  let : CompactSpace (↥a.S) := isCompact_iff_compactSpace.mp a.compact
  obtain ⟨χ,h0,h1,hχ⟩ := exists_continuous_zero_one_of_isClosed
    a.opened.isClosed_compl a.closed (Set.disjoint_left.mpr fun _ h g => h (a.inside g))
  let s : Time × (↥a.S) → Time := fun z => ⟨1-z.1.val*χ (a.q z.2),
    sub_nonneg.mpr ((mul_le_of_le_one_left (hχ _).1 z.1.property.2).trans (hχ _).2),
    sub_le_self _ (mul_nonneg z.1.property.1 (hχ _).1)⟩
  let w : C(Time × (↥a.S),↥a.S) :=
    ⟨fun z => ⟨(s z).val • z.2.val,a.radial _ z.2.property (s z)⟩,
      by apply Continuous.subtype_mk; unfold s; fun_prop⟩
  have init (x : ↥a.S) : w (0,x) = x := by
    apply Subtype.ext
    simp [w,s]
  have fix (t : Time) (x : ↥a.S) (hx : a.q x ∉ U₀) : w (t,x) = x := by
    have e : χ (a.q x) = 0 := h0 hx
    apply Subtype.ext
    simp [w,s,e]
  obtain ⟨H,hi,hq,ho⟩ := pasteTracks (ContinuousMap.id _) a.q U₀ a.opened a.cover
    (a.q.comp w) (fun x => congrArg a.q (init x))
    (fun t x y e => congrArg (fun z => a.q (w (t,z))) (a.injective e))
    (fun t x e => congrArg a.q (fix t x e))
  refine ⟨H,hi,ho,?_,?_⟩
  · intro t x hx
    by_cases h : x ∈ U₀
    · obtain ⟨z,rfl⟩ := a.cover h
      rw [hq]
      apply (a.face (w (t,z))).mpr
      change (s (t,z)).val • z.val.1 = 0
      rw [(a.face z).mp hx,smul_zero]
    · rw [ho t x h]
      exact hx
  · intro x hx
    obtain ⟨z,rfl⟩ := a.cover (a.inside hx)
    have e : χ (a.q z) = 1 := h1 hx
    rw [hq]
    exact congrArg a.q (show w (1,z) = ⟨0,a.zero⟩ by
      apply Subtype.ext
      simp [w,s,e])

variable {h : Fin m → Handle R O k}

theorem flattenFamily (N : ∀ i, Neighborhood (h i))
    (sep : ∀ i j, i ≠ j → Disjoint (N i).support (N j).support)
    (hz : Set.MapsTo R.f O Z) :
    ∃ F : C(Time × R.M,X), (∀ x, F (0,x) = R.f x) ∧
      (∀ t x, (∀ i, x ∉ (N i).support) → F (t,x) = R.f x) ∧
      (∀ t x, x ∈ O → F (t,x) ∈ Z) ∧
      ∀ i x, x ∈ (N i).innerBox → F (1,x) = R.f (endCenter (N i).chart) := by
  let : CompactSpace R.M := R.compact
  choose H hi ho hb he using fun i => flattenChart (N i).chart
  obtain ⟨K,k0,ki,ko⟩ := parallelTracks (ContinuousMap.id _) (fun i => (N i).outerBox)
    (fun i => (N i).chart.opened)
    (fun i j e => (sep i j e).mono (N i).boxSub (N j).boxSub) H hi ho
  have same (i) (t : Time) (x : R.M) (hx : x ∈ (N i).support) :
      K (t,x) = H i (t,x) := ki i t x (fun j e hy =>
        Set.disjoint_left.mp (sep i j e) hx ((N j).boxSub hy))
  refine ⟨R.f.comp K,fun x => congrArg R.f (k0 x),
    fun t x hx => congrArg R.f (ko t x (fun i e => hx i ((N i).boxSub e))),?_,?_⟩
  · intro t x hx
    apply hz
    by_cases hy : ∃ i, x ∈ (N i).support
    · obtain ⟨i,e⟩ := hy
      rw [same i t x e]
      exact hb i t x hx
    · push Not at hy
      rw [ko t x (fun i e => hy i ((N i).boxSub e))]
      exact hx
  · intro i x hx
    exact congrArg R.f ((same i 1 x ((N i).boxSub ((N i).chart.inside hx))).trans (he i x hx))

lemma opened_support {h : Handle R O k} (N : Neighborhood h) (z : Sphere (k+1)) :
    opened h z ∈ N.support := by
  unfold opened
  split
  · exact N.block ⟨axis (latitude k z),rfl⟩
  · exact N.boxSub (N.chart.inside (N.outside.caps (latitude k z)))

lemma mappedCollar {h : Handle R O k} (e : C(Sphere (k+1),R.M))
    (he : ∀ x, e x = opened h x) (g : C(Disk (k+1),X))
    (hg : ∀ x, g (rim x) = R.f (opened h x))
    (F : C(Time × R.M,X)) (hi : ∀ w, F (0,w) = R.f w) :
    ∃ B : C(Time × Disk (k+1),X), (∀ y, B (0,y) = g y) ∧
      ∀ t z, B (t,rim z) = F (t,opened h z) := by
  let b : C(Sphere (k+1) × Time,X) := ⟨fun z => F (z.2,e z.1),
    F.continuous.comp (continuous_snd.prodMk (e.continuous.comp continuous_fst))⟩
  obtain ⟨K,k0,kb⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension (k+1) g b
    (fun x => (hi (e x)).trans ((congrArg R.f (he x)).trans (hg x).symm))
  exact ⟨⟨fun z => K z.swap,K.continuous.comp continuous_swap⟩,k0,
    fun t z => (kb z t).trans (congrArg (fun y => F (t,y)) (he z))⟩

def atOne {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    (F : C(Time × M,Y)) : C(M,Y) :=
  ⟨fun x => F (1,x),F.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Perform the second stage simultaneously. In this stage the entire
boundary is fixed. Each parameter disk is deformed over the trace of its
own opened sphere. -/
theorem pushFamily (N : ∀ i, Neighborhood (h i))
    (sep : ∀ i j, i ≠ j → Disjoint (N i).support (N j).support)
    (f : C(R.M,X)) (l : Fin m → X) (flat : ∀ i x, x ∈ (N i).innerBox → f x = l i)
    (g : Fin m → C(Disk (k+1),X))
    (seam : ∀ i z, g i (rim z) = f (opened (h i) z)) :
    ∃ (F : C(Time × R.M,X)) (G : ∀ i, (g i).Homotopy (ContinuousMap.const _ (l i))),
      (∀ x, F (0,x) = f x) ∧ (∀ t x, (∀ i, x ∉ (N i).support) → F (t,x) = f x) ∧
      (∀ t x, x ∈ bd R.M → F (t,x) = f x) ∧
      (∀ i p, F (1,blockMap (h i) p) = l i) ∧
      (∀ i p, p ∈ box k → F (1,(h i).chart p) = l i) ∧
      ∀ i t z, G i (t,rim z) = F (t,opened (h i) z) := by
  let : CompactSpace R.M := R.compact
  choose H G hi ho he hg using fun i =>
    extendBlock (h i) (N i).outside f (l i) (flat i) (g i) (seam i)
  obtain ⟨F,fi,fh,fo⟩ := parallelTracks f (fun i => (N i).active)
    (fun i => (N i).outside.openedSet)
    (fun i j e => (sep i j e).mono (N i).actSub (N j).actSub) H hi ho
  have same (i) (t : Time) (x : R.M) (hx : x ∈ (N i).support) :
      F (t,x) = H i (t,x) := fh i t x (fun j e hy =>
        Set.disjoint_left.mp (sep i j e) hx ((N j).actSub hy))
  refine ⟨F,G,fi,fun t x hx => fo t x (fun i e => hx i ((N i).actSub e)),
    fun t x hx => fo t x (fun i => Set.disjoint_left.mp (N i).off hx),?_,?_,?_⟩
  · intro i p
    exact (same i 1 _ ((N i).block (Set.mem_range_self p))).trans (he i p)
  · intro i p hp
    have hv := (N i).round p hp
    exact (same i 1 _ ((N i).boxSub ((N i).chart.inside hv))).trans
      ((ho i 1 _ ((N i).avoid p hp)).trans (flat i _ hv))
  · intro i t z
    exact (hg i t z).trans (same i t _ (opened_support (N i) z)).symm

/-- Concatenation on the source and on the parameter disk uses the same
clock, including its value at the midpoint. -/
lemma sync {P M Y : Type} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Y]
    {a b c : C(P,Y)} {f g l : C(M,Y)}
    (A : a.Homotopy b) (B : b.Homotopy c) (F : f.Homotopy g) (L : g.Homotopy l)
    (x : P) (w : M) (e : ∀ t, A (t,x) = F (t,w)) (d : ∀ t, B (t,x) = L (t,w)) :
    ∀ t, (A.trans B) (t,x) = (F.trans L) (t,w) := by
  intro t
  rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
  split
  · exact e _
  · exact d _

lemma through {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    {f g l : C(M,Y)} (F : f.Homotopy g) (L : g.Homotopy l)
    (w : M) (P : Y → Prop) (e : ∀ t, P (F (t,w))) (d : ∀ t, P (L (t,w))) :
    ∀ t, P ((F.trans L) (t,w)) := by
  intro t
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact e _
  · exact d _

/-- For disjoint collared handles the map and its bundle comparison can
be moved simultaneously. The chosen caps are part of the input, and are
carried all the way to the constant disks at the target end. -/
theorem moveFamily (N : ∀ i, Neighborhood (h i))
    (sep : ∀ i j, i ≠ j → Disjoint (N i).support (N j).support)
    (out : O ⊆ bd R.M) (closed : IsClosed (bd R.M \ O)) (hz : Set.MapsTo R.f O Z)
    (co : ∀ i, Continuous (opened (h i)))
    (g : Fin m → C(Disk (k+1),X))
    (seam : ∀ i z, g i (rim z) = R.f (opened (h i) z)) :
    ∃ (b : Move R O Z) (l : Fin m → X)
      (G : ∀ i, (g i).Homotopy (ContinuousMap.const _ (l i))),
      (∀ i, l i ∈ Z) ∧
      (∀ i p, b.F (blockMap (h i) p,1) = l i) ∧
      (∀ i p, p ∈ box k → b.F ((h i).chart p,1) = l i) ∧
      ∀ i t z, G i (t,rim z) = b.F (opened (h i) z,t) := by
  obtain ⟨F,f0,fs,fo,ff⟩ := flattenFamily N sep hz
  let l := fun i => R.f (endCenter (N i).chart)
  choose C c0 cs using fun i =>
    mappedCollar (h := h i) ⟨opened (h i),co i⟩ (fun _ => rfl) (g i) (seam i) F f0
  obtain ⟨L,l0,l1,ls,lb,lm,lr,le⟩ := pushFamily N sep (atOne F) l ff
    (fun i => atOne (C i)) (fun i z => cs i 1 z)
  let F₁ : R.f.Homotopy (atOne F) := ⟨F,f0,fun _ => rfl⟩
  let L₁ : (atOne F).Homotopy (atOne L) := ⟨L,l1,fun _ => rfl⟩
  let G : ∀ i, (g i).Homotopy (atOne (C i)) := fun i => ⟨C i,c0 i,fun _ => rfl⟩
  let H := F₁.trans L₁
  let J : C(R.M × Time,X) := ⟨fun z => H z.swap,H.continuous.comp continuous_swap⟩
  let K := ⋃ i, (N i).support
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun i => (N i).closed)
  have hd : Disjoint (bd R.M \ O) K := by
    apply Set.disjoint_left.mpr
    intro x hx he
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    exact Set.disjoint_left.mp (N i).safe hx hi
  have ho (w : R.M) (hw : w ∈ O) (t : Time) : J (w,t) ∈ Z :=
    through F₁ L₁ w (fun x => x ∈ Z) (fun u => fo u w hw)
      (fun u => by change L (u,w) ∈ Z; rw [lb u w (out hw)]; exact fo 1 w hw) t
  have stay (w : R.M) (hw : w ∉ K) (t : Time) : J (w,t) = R.f w := by
    have he : ∀ i, w ∉ (N i).support := fun i h => hw (Set.mem_iUnion.mpr ⟨i,h⟩)
    exact through F₁ L₁ w (fun x => x = R.f w) (fun u => fs u w he)
      (fun u => (ls u w he).trans (fs 1 w he)) t
  obtain ⟨b,hb⟩ := move_of_supported R O Z J H.apply_zero ho closed K hK hd stay
  refine ⟨b,l,fun i => (G i).trans (l0 i),fun i => hz (center_outgoing (N i).chart),?_,?_,?_⟩
  · intro i p
    rw [hb]
    exact (H.apply_one _).trans (lm i p)
  · intro i p hp
    rw [hb]
    exact (H.apply_one _).trans (lr i p hp)
  · intro i t z
    rw [hb]
    exact sync (G i) (l0 i) F₁ L₁ (rim z) (opened (h i) z)
      (fun u => cs i u z) (fun u => le i u z) t

/-- Keep the original caps, the mapped sphere homotopies and the opening
homotopies in the comparison with the final end. -/
theorem moveCores (N : ∀ i, Neighborhood (h i))
    (sep : ∀ i j, i ≠ j → Disjoint (N i).support (N j).support)
    (out : O ⊆ bd R.M) (closed : IsClosed (bd R.M \ O)) (hz : Set.MapsTo R.f O Z)
    (u : Fin m → Request R O k) {j : Fin m → ℕ}
    {D : ∀ i, Triv (target R) (u i).c.g (j i)}
    {a : Fin m → Tube R.M (k+1) (k+1)}
    (e : ∀ i, Extension (u i).c (D i) (a i))
    (T : Fin m → C(Time × Sphere (k+1),R.M))
    (st : ∀ i x, T i (0,x) = attach (a i) (x,center _))
    (en : ∀ i x, T i (1,x) = opened (h i) x) :
    ∃ (b : Move R O Z) (l : Fin m → X) (G : Fin m → Fin 3 → C(Time × Disk (k+1),X)),
      (∀ i, l i ∈ Z) ∧
      (∀ i p, b.F (blockMap (h i) p,1) = l i) ∧
      (∀ i p, p ∈ box k → b.F ((h i).chart p,1) = l i) ∧
      (∀ i y, G i 0 (0,y) = (u i).c.g y) ∧
      (∀ i y, G i 0 (1,y) = G i 1 (0,y)) ∧
      (∀ i y, G i 1 (1,y) = G i 2 (0,y)) ∧
      (∀ i t x, G i 0 (t,rim x) = R.f ((e i).H (t,x,center _))) ∧
      (∀ i t x, G i 1 (t,rim x) = R.f (T i (t,x))) ∧
      (∀ i t x, G i 2 (t,rim x) = b.F (opened (h i) x,t)) ∧
      ∀ i y, G i 2 (1,y) = l i := by
  choose A₀ A₁ orig seam first second using fun i => coreCollars (e i) (T i) (st i)
  have co (i) : Continuous (opened (h i)) :=
    ((T i).continuous.comp (continuous_const.prodMk continuous_id)).congr (en i)
  obtain ⟨b,l,G,endPoint,moved,model,third⟩ := moveFamily N sep out closed hz co
    (fun i => atOne (A₁ i)) (fun i z => (second i 1 z).trans (congrArg R.f (en i z)))
  exact ⟨b,l,fun i => ![A₀ i,A₁ i,(G i).toContinuousMap],endPoint,moved,model,
    orig,fun i y => (seam i y).symm,fun i y => ((G i).apply_zero y).symm,
    first,second,third,fun i y => (G i).apply_one y⟩

/-- A change of normal coordinates preserves the separation of the handles
whenever the charts and the images of the blocks are unchanged. -/
theorem separation (N : ∀ i, Neighborhood (h i))
    (sep : ∀ i j, i ≠ j → Disjoint (N i).support (N j).support)
    (g : Fin m → Handle R O k) (charts : ∀ i, (g i).chart = (h i).chart)
    (images : ∀ i, (g i).disk '' region k = (h i).disk '' region k) :
    Function.Injective (fun z : Fin m × Block k => (g z.1).disk (pos z.2)) ∧
    ∀ i j, i ≠ j → Disjoint ((g i).chart '' box k ∪ (g i).disk '' region k)
      ((g j).chart '' box k ∪ (g j).disk '' region k) := by
  have sub (i) : (g i).chart '' box k ∪ (g i).disk '' region k ⊆ (N i).support := by
    rw [charts i,images i]
    rintro w (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact (N i).boxSub ((N i).chart.inside ((N i).round x hx))
    · exact (N i).block ⟨(⟨x.1,hx.1⟩,⟨x.2,hx.2⟩),rfl⟩
  have mem (i) (x : Block k) : blockMap (g i) x ∈ (N i).support :=
    sub i (.inr ⟨pos x,⟨x.1.property,x.2.property⟩,rfl⟩)
  refine ⟨?_,fun i j e => (sep i j e).mono (sub i) (sub j)⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  change blockMap (g i) x = blockMap (g j) y at e
  by_cases eq : i = j
  · subst j
    exact congrArg (Prod.mk i) (block_inj (g i) e)
  · exact False.elim (Set.disjoint_left.mp (sep i j eq) (mem i x) (e.symm ▸ mem j y))


/-- A change of outgoing point inside the chosen patch is allowed. The
arc class must first undo the motion of the original marked point. -/
theorem prescribedRoute {M : Type} [TopologicalSpace M] {x y w z : M}
    (route : Path x w) (motion : Path x y) (arc : Path y z) (δ : Path w z)
    (patch : Set M) (localδ : ∀ t, δ t ∈ patch)
    (classEq : arc.Homotopic (motion.symm.trans (route.trans δ))) :
    ∃ P : C(Time × Time,M),
      (∀ t, P (0,t) = route t) ∧ (∀ s, P (s,0) = x) ∧
      (∀ s, P (s,1) ∈ patch) ∧
      (∀ t : Time, P (1,⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩) =
        motion t) ∧
      ∀ t : Time, P (1,⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩) =
        arc t := by
  have half {a b c : M} (p : Path a b) (q : Path b c) (t : Time) :
      (p.trans q).extend (t.val/2) = p t := by
    rw [Path.extend_trans_of_le_half _ _ (by linarith [t.property.2]),
      show 2 * (t.val / 2) = t.val by ring,Path.extend_extends']
  have last {a b c : M} (p : Path a b) (q : Path b c) (t : Time) :
      (p.trans q).extend ((1+t.val)/2) = q t := by
    rw [Path.extend_trans_of_half_le _ _ (by linarith [t.property.1]),
      show 2 * ((1+t.val)/2)-1 = t.val by ring,Path.extend_extends']
  let p := route.trans δ
  have eq : (motion.trans arc).Homotopic p :=
    ((Path.Homotopic.refl motion).hcomp classEq).trans
      ((Path.Homotopic.trans_assoc motion motion.symm p).symm.trans
        (((Path.Homotopic.trans_symm motion).hcomp (Path.Homotopic.refl p)).trans
          (Path.Homotopic.refl_trans p)))
  obtain ⟨B⟩ := eq.symm
  let A : route.toContinuousMap.Homotopy p.toContinuousMap :=
    ⟨⟨fun a => p.extend ((1+a.1.val)/2 * a.2.val),
      p.continuous_extend.comp (by fun_prop)⟩,
      fun t => by
        change p.extend ((1+(0 : Time).val)/2*t.val) = route t
        rw [show (1+(0 : Time).val)/2*t.val = t.val/2 by simp; ring]
        exact half route δ t,
      fun t => by
        change p.extend ((1+(1 : Time).val)/2*t.val) = p t
        rw [show (1+(1 : Time).val)/2*t.val = t.val by norm_num,Path.extend_extends']⟩
  let F := A.trans B.toHomotopy
  refine ⟨F.toContinuousMap,F.apply_zero,?_,?_,?_,?_⟩
  · exact through A B.toHomotopy 0 (fun a => a = x)
      (fun t => by change p.extend (_ * (0 : Time).val) = x; simp)
      (fun t => B.source t)
  · have hz : z ∈ patch := δ.target ▸ localδ 1
    apply through A B.toHomotopy 1 (fun a => a ∈ patch) _ (fun t => by change B (t,1) ∈ patch; rw [B.target]; exact hz)
    intro t
    change p.extend ((1+t.val)/2*(1 : Time).val) ∈ patch
    rw [show (1 : Time).val = 1 by rfl,mul_one]
    exact (last route δ t).symm ▸ localδ t
  · intro t
    refine (F.apply_one _).trans ?_
    exact ((motion.trans arc).extend_extends' _).symm.trans (half motion arc t)
  · intro t
    refine (F.apply_one _).trans ?_
    exact ((motion.trans arc).extend_extends' _).symm.trans (last motion arc t)

variable {u : Request R O k} {a : Tube R.M (k+1) (k+1)}
    {D : Triv (target R) u.c.g j}

theorem routeClass (e : Extension u.c D a) {z : R.M} (δ : Path u.dest z)
    (patch : Set R.M) (localδ : ∀ t, δ t ∈ patch)
    (γ : Path (attach a (u.pole,center _)) z)
    (he : γ.Homotopic ((OpenCoreArcSpec.motion u e).symm.trans (u.route.trans δ))) :
    ∃ P : C(Time × Time,R.M),
      (∀ t, P (0,t) = u.route t) ∧ (∀ s, P (s,0) = u.c.e u.pole) ∧
      (∀ s, P (s,1) ∈ patch) ∧
      (∀ t : Time, P (1,⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩) =
        e.H (t,u.pole,center _)) ∧
      ∀ t : Time, P (1,⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩) =
        γ t :=
  prescribedRoute u.route (OpenCoreArcSpec.motion u e) γ δ patch localδ he


lemma round_mem (p : Block k) : roundAt p ∈ box k := by
  let v : E k := WithLp.toLp 2 (fun i => p.2.val i.succ)
  have norm := EuclideanSpace.real_norm_sq_eq p.2.val
  rw [Fin.sum_univ_succ] at norm
  have eq : ‖p.2.val‖ ^ 2 = (p.2.val 0)^2 + ‖v‖^2 := by
    rw [norm,EuclideanSpace.real_norm_sq_eq v]
  have b := disk_bound p.2
  have h : ‖p.2.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p.2.val]
  have hv : ‖v‖ ≤ 1 := by nlinarith [sq_nonneg (p.2.val 0)]
  have c : (p.2.val 0)^2 ≤ 1 := by nlinarith [sq_nonneg ‖v‖]
  let a := 1 + p.2.val 0 / 4
  have ha : 0 < a := by unfold a; nlinarith
  have ha' : a < 2 := by unfold a; nlinarith
  let t := ‖p.1.val‖
  have ht : 0 ≤ t := norm_nonneg _
  have ht' : t ≤ 1 := disk_bound _
  have den : 0 < 1 + t^2 := by positivity
  change 0 ≤ a * (1-t^2)/(1+t^2) ∧ a * (1-t^2)/(1+t^2) < 2 ∧
    ‖(2*a/(1+t^2)) • p.1.val‖ < 2 ∧ _
  refine ⟨div_nonneg (mul_nonneg ha.le (by nlinarith)) den.le,?_,?_,?_⟩
  · rw [div_lt_iff₀ den]
    nlinarith [mul_nonneg ha.le (sq_nonneg t)]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_eq_mul_div,div_lt_iff₀ den]
    change 2*a*t < _
    nlinarith [mul_le_mul_of_nonneg_left (show 2*t ≤ 1+t^2 by nlinarith [sq_nonneg (t-1)]) ha.le,
      mul_lt_mul_of_pos_right ha' den]
  · have e : (roundAt p).2.2 = (4:ℝ)⁻¹ • v := by
      ext i
      simp [roundAt,v,div_eq_inv_mul]
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith

lemma ref_at (h : Handle R O k) (p : Block k) :
    refDisk h (pos p) = h.chart (roundAt p) := by
  simp [refDisk,pos,p.1.property,p.2.property]

open scoped Topology in
lemma agrees_rim (b : Move R O Z) (h : Handle R O k) (p : Block k) (hp : ‖p.1.val‖ = 1) :
    agrees b h p (LinearEquiv.refl ℝ _) := by
  obtain ⟨r,_,hr,hs⟩ := h.standard
  have e : h.disk (pos p) = refDisk h (pos p) :=
    (hs p (hp.symm ▸ hr)).trans (ref_at h p).symm
  constructor
  · have ev : R.b.emb ∘ h.disk =ᶠ[𝓝[region k] (pos p)] R.b.emb ∘ refDisk h := by
      have hy : r < ‖(pos p).1‖ := by change r < ‖p.1.val‖; rw [hp]; exact hr
      have ho : IsOpen {z : Coord k | r < ‖z.1‖} :=
        isOpen_lt continuous_const continuous_fst.norm
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy)] with z hz h1
      let q : Block k := (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)
      exact congrArg R.b.emb ((hs q h1).trans (ref_at h q).symm)
    intro u
    exact DFunLike.congr_fun (ev.fderivWithin_eq_of_mem ⟨p.1.property,p.2.property⟩) u
  · have aux (x y : R.M) (he : x = y) (v : normal R.M R.b.emb x) :
        ∃ w : normal R.M R.b.emb y, v.val = w.val ∧
          (target R).point _ (b.carry x 1 (R.b.iso x v)) =
          (target R).point _ (b.carry y 1 (R.b.iso y w)) := by
        subst y
        exact ⟨v,rfl,rfl⟩
    exact aux _ _ e


abbrev Differential (R : Representative n A) (k : ℕ) :=
  Coord k →L[ℝ] V R.b.ambient

def jac (f : Coord k → R.M) (p : Block k) : Differential R k :=
  fderivWithin ℝ (R.b.emb ∘ f) (region k) (pos p)

def Full (R : Representative n A) (k : ℕ) (f : Coord k → R.M) : Prop :=
  ∀ p : Block k, Function.Injective (jac (R := R) f p) ∧
    LinearMap.range (jac (R := R) f p).toLinearMap =
      LinearMap.range (derivative R.M R.b.emb (f (pos p)))

lemma splitChart {f : Coord k → R.M} (h : Full R k f) (p : Block k) :
    ∃ J : (Coord k × normal R.M R.b.emb (f (pos p))) ≃ₗ[ℝ] V R.b.ambient,
      ∀ u w, J (u,w) = jac (R := R) f p u + w.val := by
  let : CompactSpace R.M := R.compact
  let L := LinearEquiv.ofInjective (jac (R := R) f p).toLinearMap (h p).1
  have hc : IsCompl (LinearMap.range (jac (R := R) f p).toLinearMap)
      (normal R.M R.b.emb (f (pos p))) := by
    rw [(h p).2]
    exact ((NormalBundles.ambient R.M).2 _ _ R.b.regular).1.2.2 _
  exact ⟨(L.prodCongr (LinearEquiv.refl ℝ _)).trans
    (Submodule.prodEquivOfIsCompl _ _ hc),fun _ _ => rfl⟩

lemma fiberMove (B : PlaneBundle ℝ X) {x y : X} (h : x = y) :
    ∃ J : B.Fiber x ≃ₗ[ℝ] B.Fiber y, ∀ v, B.point x v = B.point y (J v) := by
  subst y
  exact ⟨LinearEquiv.refl ℝ _,fun _ => rfl⟩

lemma matchNormal (b : Move R O Z) {x y : R.M} (h : b.F (x,1) = b.F (y,1)) :
    ∃ J : normal R.M R.b.emb x ≃ₗ[ℝ] normal R.M R.b.emb y,
      ∀ v w, (target R).point _ (b.carry x 1 (R.b.iso x v)) =
        (target R).point _ (b.carry y 1 (R.b.iso y w)) ↔ J v = w := by
  obtain ⟨D,hD⟩ := fiberMove (target R) h
  let e := fun z => (R.b.iso z).trans (b.carry z 1)
  refine ⟨((e x).trans D).trans (e y).symm,?_⟩
  intro v w
  change (target R).point _ (e x v) = (target R).point _ (e y w) ↔
    (e y).symm (D (e x v)) = w
  rw [hD,(RelativeCore.point_inj _ _).eq_iff,LinearEquiv.symm_apply_eq]

set_option synthInstance.maxHeartbeats 180000 in
lemma uniqueDifference (b : Move R O Z) (h : Handle R O k)
    (hd : Full R k h.disk) (hr : Full R k (refDisk h)) (p : Block k)
    (eq : b.F (blockMap h p,1) = b.F (refDisk h (pos p),1)) :
    ∃! L, agrees b h p L := by
  obtain ⟨J,hJ⟩ := splitChart hd p
  obtain ⟨K,hK⟩ := splitChart hr p
  obtain ⟨N,hN⟩ := matchNormal b (x := h.disk (pos p)) (y := refDisk h (pos p)) eq
  let L := (J.symm.trans ((LinearEquiv.refl ℝ _).prodCongr N)).trans K
  have val (u w) : L (J (u,w)) = K (u,N w) := by simp [L]
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · intro u
    simpa only [hJ,hK,map_zero,Submodule.coe_zero,add_zero,jac] using val u 0
  · intro v
    refine ⟨N v,?_,(hN v _).mpr rfl⟩
    simpa only [hJ,hK,map_zero,zero_add] using val 0 v
  · intro M hm
    apply LinearEquiv.ext
    intro v
    obtain ⟨⟨u,w⟩,rfl⟩ := J.surjective v
    obtain ⟨w',hw,hw'⟩ := hm.2 w
    have e := (hN w w').mp hw'
    rw [val,hK,hJ,map_add,hw,e]
    exact congrArg (· + w'.val) (hm.1 u)

lemma trivialBlock (B : PlaneBundle ℝ X) (f : C(Block k,X)) :
    ∃ j, Nonempty (Triv B f j) := by
  let H : C(Time × Block k,Block k) := ⟨fun z =>
    (RelativeCore.shrink _ (z.1,z.2.1),RelativeCore.shrink _ (z.1,z.2.2)),
    ((RelativeCore.shrink _).continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      ((RelativeCore.shrink _).continuous.comp (continuous_fst.prodMk continuous_snd.snd))⟩
  obtain ⟨D⟩ := RelativeCore.constantFrame (Y := Block k) B (f (center k,center _))
  obtain ⟨T,_⟩ := RelativeCore.extendFrame D (f.comp H) (fun y => by
    change f _ = f (H (0,y))
    simp [H,RelativeCore.shrink_zero])
  obtain ⟨L,_⟩ := RelativeCore.replaceBase (RelativeCore.reindex T
    (fun y : Block k => (1,y)) (continuous_const.prodMk continuous_id)) f (fun y => by
      change f (H (1,y)) = f y
      simp [H,RelativeCore.shrink_one])
  exact ⟨_,⟨L⟩⟩


lemma fiber_cont {P : Type} [TopologicalSpace P] (B : PlaneBundle ℝ X) (x : X)
    (v : P → B.Fiber x) (hv : Continuous (fun z => B.point x (v z))) : Continuous v := by
  let D := B.part (B.rank x)
  let b : Level B.rank (B.rank x) := ⟨x,rfl⟩
  apply (FiberBundle.totalSpaceMk_isInducing D.F D.E b).continuous_iff.mpr
  apply (Topology.IsEmbedding.sigmaMk (σ := fun i => (B.part i).Total)
    (i := B.rank x)).isInducing.continuous_iff.mpr
  exact hv

def fixedCoords (B : PlaneBundle ℝ X) (x : X) : B.Fiber x ≃L[ℝ] V (B.rank x) :=
  let D := B.part (B.rank x)
  let b : Level B.rank (B.rank x) := ⟨x,rfl⟩
  (VectorBundle.continuousLinearEquivAt ℝ D.F D.E b).trans
    (PlaneBundle.coordinates D _ (B.dimension (B.rank x)))

/-- Choose the initial frame on a block by pulling one fixed terminal
frame back under the actual transport. This uses no triviality on W. -/
theorem pullTerminal (b : Move R O Z) (f : C(Block k,R.M)) (x : X)
    (hx : ∀ p, b.F (f p,1) = x) :
    ∃ T : Triv (target R) (fun p => R.f (f p)) ((target R).rank x),
      ∀ p v, (target R).point _ (b.carry (f p) 1 (T.coord p v)) =
        (target R).point x ((fixedCoords (target R) x).symm v) := by
  let B := target R
  obtain ⟨j,⟨T⟩⟩ := trivialBlock B (R.f.comp f)
  choose D hd using fun p => fiberMove B (hx p)
  let E := fixedCoords B x
  let L := fun p => (T.coord p).trans (b.carry (f p) 1)
  let J := fun p => ((L p).trans (D p)).trans E.toLinearEquiv
  have hL : Continuous (fun z : Block k × V j => B.point _ (L z.1 z.2)) := by
    have hh := (Transport.pull_cont B R.f (fun z : Block k × V j => f z.1)
      (f.continuous.comp continuous_fst) (fun z => T.coord z.1 z.2)).mpr T.cont
    exact b.cont.comp (hh.prodMk (continuous_const (y := (1 : Time))))
  have hJ : Continuous (fun z : Block k × V j => J z.1 z.2) := by
    refine E.continuous.comp (fiber_cont B x (fun z : Block k × V j =>
      D z.1 (L z.1 z.2)) (hL.congr ?_))
    exact fun z => hd z.1 _
  refine ⟨⟨fun p => (J p).symm.trans (T.coord p),
    T.cont.comp (continuous_fst.prodMk (OpenCoreTwist.continuous_inverse_eval J hJ))⟩,?_⟩
  intro p v
  refine (hd p (L p ((J p).symm v))).trans (congrArg (B.point x) ?_)
  apply E.injective
  exact ((J p).apply_symm_apply v).trans (E.apply_symm_apply v).symm

open scoped ContDiff
set_option synthInstance.maxHeartbeats 180000
lemma regular_cont {f : Coord k → R.M} (hf : regular R f (region k)) :
    Continuous (fun p : Block k => f (pos p)) :=
  hf.2.1.continuous.comp ((continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).subtype_mk
    (fun p : Block k => (show pos p ∈ region k from ⟨p.1.property,p.2.property⟩)))

lemma uniqueRegion (k : ℕ) : UniqueDiffOn ℝ (region k) :=
  (Reduction.ArcJoin.ball_unique zero_lt_one).prod (Reduction.ArcJoin.ball_unique zero_lt_one)

lemma jac_cont {f : Coord k → R.M} (hf : regular R f (region k)) :
    Continuous (jac (R := R) f) := by
  have hu := uniqueRegion k
  exact (hf.1.continuousOn_fderivWithin hu (by simp)).comp_continuous
    (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)
    (fun p : Block k => ⟨p.1.property,p.2.property⟩)

set_option synthInstance.maxHeartbeats 180000 in
theorem ambientColumns {f : Coord k → R.M} (hf : regular R f (region k))
    (full : Full R k f) (T : Triv (target R) (fun p : Block k => R.f (f (pos p))) j) :
    ∃ L : Block k → (Coord k × V j) ≃ₗ[ℝ] V R.b.ambient,
      Continuous (fun z : Block k × (Coord k × V j) => L z.1 z.2) ∧
      ∀ p u w, L p (u,w) = jac (R := R) f p u +
        ((R.b.iso (f (pos p))).symm (T.coord p w)).val := by
  choose J hJ using splitChart full
  obtain ⟨N,hN,_⟩ := RelativeCore.normalFamily (R := R)
    (fun p => f (pos p)) (regular_cont hf) T
  let L := fun p => ((LinearEquiv.refl ℝ (Coord k)).prodCongr
    ((T.coord p).trans (R.b.iso (f (pos p))).symm)).trans (J p)
  have eq (p : Block k) (u : Coord k) (w : V j) :
      L p (u,w) = jac (R := R) f p u + ((R.b.iso (f (pos p))).symm (T.coord p w)).val :=
    hJ p u _
  refine ⟨L,?_,eq⟩
  refine (((jac_cont hf).comp continuous_fst |>.clm_apply continuous_snd.fst).add
    ((N.continuous.comp continuous_fst).clm_apply continuous_snd.snd)).congr ?_
  rintro ⟨p,u,w⟩
  exact (congrArg (jac (R := R) f p u + ·) (hN p w)).trans (eq p u w).symm

open scoped Manifold in
lemma full_of_smooth {f : Coord k → R.M} (dim : n = 2*k+1) (hf : regular R f (region k))
    (hs : ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ f (region k)) : Full R k f := by
  intro p
  have hp : pos p ∈ region k := ⟨p.1.property,p.2.property⟩
  have inj : Function.Injective (jac (R := R) f p).toLinearMap := hf.2.2 _ hp
  refine ⟨inj,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · have hu := uniqueRegion k
    have e := mfderiv_comp_mfderivWithin (pos p)
      (R.b.regular.1.mdifferentiable (by simp) _) ((hs _ hp).mdifferentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hu _ hp))
    rw [mfderivWithin_eq_fderivWithin] at e
    rintro _ ⟨v,rfl⟩
    exact ⟨mfderivWithin 𝓘(ℝ,Coord k) R.M.model f (region k) (pos p) v,
      (DFunLike.congr_fun e v).symm⟩
  · rw [LinearMap.finrank_range_of_inj inj]
    refine (LinearMap.finrank_range_le _).trans ?_
    change Module.finrank ℝ (Fin R.M.dim → ℝ) ≤ Module.finrank ℝ (E k × E (k+1))
    simp only [Module.finrank_pi,Fintype.card_fin,Module.finrank_prod,finrank_euclideanSpace_fin,R.dim]
    omega

set_option synthInstance.maxHeartbeats 180000 in
/-- Read the change of ambient frames in the actual transported target
coordinates. In particular a shared terminal label alone is insufficient
to compare the two original normal columns. -/
theorem frameDifference (b : Move R O Z) (h : Handle R O k) (l : X)
    (moved : ∀ p : Block k, b.F (blockMap h p,1) = l)
    (model : ∀ p ∈ box k, b.F (h.chart p,1) = l)
    (hd : Full R k h.disk) (hr : Full R k (refDisk h))
    (reg : regular R (refDisk h) (region k)) :
    ∃ L : Block k → FrameChange R.b.ambient,
      (∀ p, agrees b h p (L p)) ∧
      Continuous (fun z : Block k × V R.b.ambient => L z.1 z.2) ∧
      ∀ p, ‖p.1.val‖ = 1 → L p = LinearEquiv.refl ℝ _ := by
  let ref : C(Block k,R.M) := ⟨fun p => refDisk h (pos p),regular_cont reg⟩
  have href (p : Block k) : b.F (ref p,1) = l :=
    (congrArg (fun x => b.F (x,1)) (ref_at h p)).trans (model _ (round_mem p))
  obtain ⟨T,hT⟩ := pullTerminal b (blockMap h) l moved
  obtain ⟨S,hS⟩ := pullTerminal b ref l href
  obtain ⟨A₁,cA,hA⟩ := ambientColumns h.smooth hd T
  obtain ⟨A₂,cB,hB⟩ := ambientColumns reg hr S
  let L := fun p => (A₁ p).symm.trans (A₂ p)
  have val (p : Block k) u w : L p (A₁ p (u,w)) = A₂ p (u,w) := by simp [L]
  have compare (p : Block k) : agrees b h p (L p) := by
    constructor
    · intro u
      simpa only [hA,hB,map_zero,Submodule.coe_zero,add_zero,jac] using val p u 0
    · intro v
      let w := (T.coord p).symm (R.b.iso (h.disk (pos p)) v)
      have e : T.coord p w = R.b.iso (h.disk (pos p)) v :=
        (T.coord p).apply_symm_apply _
      refine ⟨(R.b.iso (ref p)).symm (S.coord p w),?_,?_⟩
      · have t := val p 0 w
        rw [hA,hB,map_zero,map_zero,zero_add,zero_add] at t
        have ev := (congrArg (R.b.iso (h.disk (pos p))).symm e).trans
          ((R.b.iso (h.disk (pos p))).symm_apply_apply v)
        exact (congrArg (fun z => L p z) (congrArg Subtype.val ev.symm)).trans t
      · have eq := (hT p w).trans (hS p w).symm
        rw [e] at eq
        change _ = (target R).point _ (b.carry (ref p) 1
          (R.b.iso (ref p) ((R.b.iso (ref p)).symm (S.coord p w))))
        rw [LinearEquiv.apply_symm_apply]
        exact eq
  refine ⟨L,compare,cB.comp (continuous_fst.prodMk (OpenCoreTwist.continuous_inverse_eval A₁ cA)),?_⟩
  intro p hp
  exact (uniqueDifference b h hd hr p ((moved p).trans (href p).symm)).unique
    (compare p) (agrees_rim b h p hp)

section Round
open scoped ContDiff
variable {k : ℕ}

def radialSize (z : Coord k) := 1 + z.2 0 / 4

def transverse (k : ℕ) : E (k+1) →ₗ[ℝ] E k where
  toFun v := WithLp.toLp 2 (fun i => v i.succ / 4)
  map_add' v w := by ext i; simp [add_div]
  map_smul' a v := by ext i; simp [mul_div_assoc]

def firstCoord (k : ℕ) : E (k+1) →ₗ[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def assemble (k : ℕ) : (ℝ × E k) →ₗ[ℝ] E (k+1) where
  toFun z := WithLp.toLp 2 (Fin.cons z.1 (fun i => z.2 i))
  map_add' v w := by ext i; cases i using Fin.cases <;> simp
  map_smul' a v := by ext i; cases i using Fin.cases <;> simp

def shell (z : Coord k) : Box k :=
  let r := ‖z.1‖^2
  let a := radialSize z
  (a * (1-r)/(1+r),(2*a/(1+r)) • z.1, transverse k z.2)

def radius (p : Box k) := Real.sqrt (p.1^2 + ‖p.2.1‖^2)
def unshell (p : Box k) : Coord k :=
  ((radius p + p.1)⁻¹ • p.2.1,assemble k (4*(radius p-1),(4:ℝ) • p.2.2))

lemma radial_pos (z : Coord k) (hz : z ∈ region k) : 0 < radialSize z := by
  have h := hz.2
  rw [Metric.mem_closedBall,dist_zero_right] at h
  have a : ‖z.2 0‖ ≤ 1 := (PiLp.norm_apply_le z.2 0).trans h
  rw [Real.norm_eq_abs] at a
  unfold radialSize
  linarith [(abs_le.mp a).1]

lemma shell_sq (z : Coord k) :
    (shell z).1^2 + ‖(shell z).2.1‖^2 = radialSize z ^ 2 := by
  simp only [shell,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hd : 1+‖z.1‖^2 ≠ 0 := by positivity
  field_simp
  ring

lemma radius_shell (z : Coord k) (hz : z ∈ region k) : radius (shell z) = radialSize z := by
  rw [radius,shell_sq,Real.sqrt_sq (radial_pos z hz).le]

lemma shell_den (z : Coord k) (hz : z ∈ region k) :
    radius (shell z) + (shell z).1 = 2*radialSize z/(1+‖z.1‖^2) := by
  rw [radius_shell z hz]
  simp only [shell]
  have hd : 1+‖z.1‖^2 ≠ 0 := by positivity
  field_simp
  ring

lemma unshell_shell (z : Coord k) (hz : z ∈ region k) : unshell (shell z) = z := by
  apply Prod.ext
  · simp only [unshell,shell_den z hz]
    have ha := radial_pos z hz
    exact inv_smul_smul₀ (by positivity : 2*radialSize z/(1+‖z.1‖^2) ≠ 0) z.1
  · ext i
    simp only [unshell,radius_shell z hz]
    cases i using Fin.cases <;>
      simp [assemble,radialSize,shell,transverse] <;> ring

lemma shell_smooth (k : ℕ) : ContDiff ℝ ∞ (@shell k) := by
  have hr : ContDiff ℝ ∞ (fun z : Coord k => ‖z.1‖^2) := contDiff_fst.norm_sq ℝ
  have ha : ContDiff ℝ ∞ (@radialSize k) :=
    contDiff_const.add (((firstCoord k).toContinuousLinearMap.contDiff.comp contDiff_snd).div_const _)
  have hd : ∀ z : Coord k, 1+‖z.1‖^2 ≠ 0 := fun z => by positivity
  exact ((ha.mul (contDiff_const.sub hr)).div (contDiff_const.add hr) hd).prodMk
    ((((contDiff_const.mul ha).div (contDiff_const.add hr) hd).smul contDiff_fst).prodMk
      ((transverse k).toContinuousLinearMap.contDiff.comp contDiff_snd))

lemma unshell_diff (z : Coord k) (hz : z ∈ region k) :
    DifferentiableAt ℝ unshell (shell z) := by
  have ha := radial_pos z hz
  have hr : ContDiffAt ℝ ∞ (@radius k) (shell z) :=
    ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)).contDiffAt.sqrt
      (by simp only [Function.comp_apply,shell_sq]; positivity)
  have hd : radius (shell z) + (shell z).1 ≠ 0 := by rw [shell_den z hz]; positivity
  have h : ContDiffAt ℝ ∞ unshell (shell z) :=
    (((hr.add contDiffAt_fst).inv hd).smul (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk
      ((assemble k).toContinuousLinearMap.contDiff.contDiffAt.comp _
        ((contDiffAt_const.mul (hr.sub contDiffAt_const)).prodMk
          (by fun_prop)))
  exact h.differentiableAt (by simp)

lemma shell_inj (z : Coord k) (hz : z ∈ region k) :
    Function.Injective (fderivWithin ℝ shell (region k) z) := by
  have hd := uniqueRegion k z hz
  have he := fderiv_comp_fderivWithin z (unshell_diff z hz)
    (((shell_smooth k).differentiable (by simp) z).differentiableWithinAt) hd
  have eq : Set.EqOn (unshell ∘ shell) id (region k) := fun x hx => unshell_shell x hx
  rw [fderivWithin_congr' eq hz,fderivWithin_id hd] at he
  intro v w e
  exact (DFunLike.congr_fun he v).trans
    ((congrArg (fderiv ℝ unshell (shell z)) e).trans (DFunLike.congr_fun he w).symm)

lemma shell_maps : Set.MapsTo (@shell k) (region k) (box k) := by
  intro x hx
  exact round_mem (k := k) (⟨x.1,hx.1⟩,⟨x.2,hx.2⟩)

lemma ref_eq (h : Handle R O k) : Set.EqOn (refDisk h) (h.chart ∘ shell) (region k) := by
  intro x hx
  exact ref_at h (⟨x.1,hx.1⟩,⟨x.2,hx.2⟩)

lemma regular_ref (h : Handle R O k) : regular R (refDisk h) (region k) := by
  have eq : Set.EqOn (R.b.emb ∘ refDisk h) ((R.b.emb ∘ h.chart) ∘ shell) (region k) :=
    fun _ hx => congrArg R.b.emb (ref_eq h hx)
  have hs := shell_smooth k
  refine ⟨(h.coordinates.1.comp hs.contDiffOn shell_maps).congr (fun _ hx => eq hx),?_,?_⟩
  · let q : (↥(region k)) → (↥(box k)) := fun x => ⟨shell x.val,shell_maps x.property⟩
    have hc : Continuous q := (hs.continuous.comp continuous_subtype_val).subtype_mk _
    have hi : Function.Injective q := by
      intro x y e
      apply Subtype.ext
      exact (unshell_shell x.val x.property).symm.trans
        ((congrArg unshell (congrArg Subtype.val e)).trans (unshell_shell y.val y.property))
    let : CompactSpace (↥(region k)) := isCompact_iff_compactSpace.mp
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have he : (region k).domRestrict (refDisk h) = ((box k).domRestrict h.chart) ∘ q :=
      funext fun x => ref_eq h x.property
    rw [he]
    exact h.coordinates.2.1.comp (hc.isClosedEmbedding hi).isEmbedding
  · intro z hz
    rw [fderivWithin_congr' eq hz, fderivWithin_comp z
      (h.coordinates.1.differentiableOn (by simp) _ (shell_maps hz))
      ((hs.differentiable (by simp) z).differentiableWithinAt) shell_maps (uniqueRegion k z hz)]
    exact (h.coordinates.2.2 _ (shell_maps hz)).comp (shell_inj z hz)

open scoped Manifold in
lemma smooth_ref (h : Handle R O k)
    (hc : ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ h.chart (box k)) :
    ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ (refDisk h) (region k) :=
  (hc.comp (contMDiff_iff_contDiff.mpr (shell_smooth k)).contMDiffOn shell_maps).congr
    (fun _ hx => ref_eq h hx)

end Round

open scoped Manifold in
theorem smoothDifference (b : Move R O Z) (h : Handle R O k) (l : X)
    (moved : ∀ p : Block k, b.F (blockMap h p,1) = l)
    (model : ∀ p ∈ box k, b.F (h.chart p,1) = l)
    (dim : n = 2*k+1)
    (hd : ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ h.disk (region k))
    (hc : ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ h.chart (box k)) :
    ∃ L : Block k → FrameChange R.b.ambient,
      (∀ p, agrees b h p (L p)) ∧
      Continuous (fun z : Block k × V R.b.ambient => L z.1 z.2) ∧
      ∀ p, ‖p.1.val‖ = 1 → L p = LinearEquiv.refl ℝ _ :=
  frameDifference b h l moved model (full_of_smooth dim h.smooth hd)
    (full_of_smooth dim (regular_ref h) (smooth_ref h hc)) (regular_ref h)

abbrev Changes (d : ℕ) := RelativeCore.Completion.IsoSpace (V d) (V d)

def encoded (A : FrameChange d) : Changes d :=
  ⟨A.toLinearMap.toContinuousLinearMap,A.bijective⟩

lemma encoded_cont {Y : Type} [TopologicalSpace Y] (L : Y → FrameChange d)
    (hl : Continuous (fun z : Y × V d => L z.1 z.2)) :
    Continuous (fun y => encoded (L y)) := by
  apply Continuous.subtype_mk
  exact continuous_clm_apply.mpr fun w => hl.comp (continuous_id.prodMk (continuous_const (y := w)))

/-- On the actual hemisphere compare the two frames. On the opposite
hemisphere use the identity. -/
def glued (L : Block k → FrameChange d)
    (hl : Continuous (fun z : Block k × V d => L z.1 z.2))
    (hr : ∀ p, ‖p.1.val‖ = 1 → L p = LinearEquiv.refl ℝ _) :
    C(Sphere (k+1),Changes d) where
  toFun z := if 0 ≤ z.val 0 then encoded (L (axis (latitude k z)))
    else encoded (LinearEquiv.refl ℝ _)
  continuous_toFun := by
    refine Continuous.if_le ((encoded_cont L hl).comp
      ((latitude k).continuous.prodMk continuous_const)) continuous_const continuous_const
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) ?_
    intro z hz
    apply congrArg encoded
    apply hr
    change ‖polar z‖ = 1
    nlinarith [polar_sq z,norm_nonneg (polar z)]

lemma glued_lower (L : Block k → FrameChange d)
    (hl : Continuous (fun z : Block k × V d => L z.1 z.2))
    (hr : ∀ p, ‖p.1.val‖ = 1 → L p = LinearEquiv.refl ℝ _)
    (z : Sphere (k+1)) (hz : z.val 0 ≤ 0) :
    glued L hl hr z = encoded (LinearEquiv.refl ℝ _) := by
  simp only [glued,ContinuousMap.coe_mk]
  split
  · apply congrArg encoded
    apply hr
    change ‖polar z‖ = 1
    nlinarith [polar_sq z,norm_nonneg (polar z)]
  · rfl

lemma round_of_null (L : Block k → FrameChange d)
    (hl : Continuous (fun z : Block k × V d => L z.1 z.2))
    (hr : ∀ p, ‖p.1.val‖ = 1 → L p = LinearEquiv.refl ℝ _)
    (hn : (glued L hl hr).Nullhomotopic) : relRound L := by
  obtain ⟨G,hG⟩ := P202.Topology.DiskBoundaryFilling.sphere_filling_of_nullhomotopic
    (upper k (center _)) (glued L hl hr) hn
  let F : C(Disk (k+1),Changes d) :=
    ⟨fun x => G ⟨x.val,disk_bound x⟩,
      G.continuous.comp (continuous_subtype_val.subtype_mk disk_bound)⟩
  let A := fun y => LinearEquiv.ofBijective (F y).val.toLinearMap (F y).property
  have eq (x : Sphere (k+1)) (M : FrameChange d) (e : glued L hl hr x = encoded M) :
      A (rim x) = M := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun j : Changes d => j.val v) ((hG x).trans e)
  refine round_of_filling L hl hr A ?_ ?_ (fun x hx => eq x _ (glued_lower L hl hr x hx))
  · exact (F.continuous.subtype_val.comp continuous_fst).clm_apply continuous_snd
  · intro x
    apply eq
    simp [glued,upper_zero,Real.sqrt_nonneg,latitude_upper]

/-- Restrict the actual tangent-first splitting to the core of the handle.
Any trivialization of the normal columns works for this conjugation. -/
theorem axisColumns (h : Handle R O k) (hd : Full R k h.disk) :
    ∃ (j : ℕ) (J : Disk k → (Coord k × V j) ≃ₗ[ℝ] V R.b.ambient),
      Continuous (fun z : Disk k × (Coord k × V j) => J z.1 z.2) ∧
      (∀ x u, J x (u,0) = jac (R := R) h.disk (axis x) u) ∧
      ∀ x w, J x (0,w) ∈ normal R.M R.b.emb (h.disk (pos (axis x))) := by
  obtain ⟨j,⟨T⟩⟩ := trivialBlock (target R) (R.f.comp (blockMap h))
  obtain ⟨J,cJ,hJ⟩ := ambientColumns h.smooth hd T
  have ca : Continuous (@axis k) := continuous_id.prodMk continuous_const
  refine ⟨j,fun x => J (axis x),cJ.comp ((ca.comp continuous_fst).prodMk continuous_snd),?_,?_⟩
  · intro x u
    rw [hJ,map_zero,map_zero,Submodule.coe_zero,add_zero]
  · intro x w
    rw [hJ,map_zero,zero_add]
    exact Subtype.property _

open scoped Manifold in
/-- Correct the relative frame class after moving the map. Only normal
coordinates in the joining annulus change. The endpoint labels, the mapped
sphere homotopy and the parametrized northern hemisphere are preserved. -/
theorem correctHandle (hk : 3 ≤ k) (dim : n = 2*k+1) (b : Move R O Z)
    (h : Handle R O k) (l : X)
    (moved : ∀ p : Block k, b.F (blockMap h p,1) = l)
    (model : ∀ p ∈ box k, b.F (h.chart p,1) = l)
    (hd : ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ h.disk (region k))
    (hc : ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ h.chart (box k))
    (a : Tube R.M (k+1) (k+1))
    (keep : ∀ x : Sphere (k+1), 0 ≤ x.val 0 → ∀ v : Disk (k+1),
      h.disk (((2 * (1+x.val 0))⁻¹ : ℝ) • polar x,v.val) = attach a (x,v)) :
    ∃ (g : Handle R O k) (L' : Block k → FrameChange R.b.ambient),
      g.chart = h.chart ∧ g.disk '' region k = h.disk '' region k ∧
      opened g = opened h ∧ cap g = cap h ∧
      (∀ x : Sphere (k+1), 0 ≤ x.val 0 → ∀ v : Disk (k+1),
        g.disk (((2 * (1+x.val 0))⁻¹ : ℝ) • polar x,v.val) = attach a (x,v)) ∧
      (∀ p : Block k, b.F (blockMap g p,1) = l) ∧
      (∀ p ∈ box k, b.F (g.chart p,1) = l) ∧
      (∀ p, agrees b g p (L' p)) ∧ relRound L' := by
  obtain ⟨L,cmp,cL,rimL⟩ := smoothDifference b h l moved model dim hd hc
  obtain ⟨j,J,cJ,tan,perp⟩ := axisColumns h (full_of_smooth dim h.smooth hd)
  have ca : Continuous (@axis k) := continuous_id.prodMk continuous_const
  obtain ⟨ρ,H,cH,h0,h1,hr⟩ := OpenCoreTwist.correction k hk j R.b.ambient J
    (fun x => L (axis x)) cJ (cL.comp ((ca.comp continuous_fst).prodMk continuous_snd))
    (fun x hx => rimL (axis x) hx)
  obtain ⟨g,chart,_,gd,gc,image,_,op,capEq,_,retain,_,change⟩ :=
    OpenCoreReparametrize.reparametrize h ρ hd hc
  have gm (p : Block k) : b.F (blockMap g p,1) = l := by
    have mem : blockMap g p ∈ g.disk '' region k := ⟨pos p,⟨p.1.property,p.2.property⟩,rfl⟩
    rw [image] at mem
    obtain ⟨y,hy,e⟩ := mem
    rw [← e]
    exact moved (⟨y.1,hy.1⟩,⟨y.2,hy.2⟩)
  have gr : ∀ p ∈ box k, b.F (g.chart p,1) = l := by rw [chart]; exact model
  obtain ⟨L',cmp',cL',rimL'⟩ := smoothDifference b g l gm gr dim gd gc
  refine ⟨g,L',chart,image,op,capEq,retain a keep,gm,gr,cmp',?_⟩
  refine round_of_axis L' cL' rimL' H cH ?_ h1 hr
  intro x
  exact (h0 x).trans (change b x _ _ (cmp (axis x)) (cmp' (axis x))
    (J x) (tan x) (perp x)).symm

/-- Open the chosen representatives simultaneously. All comparisons refer
to one common homotopy of the normal map, including its bundle transport. -/
theorem realization : OpenCoreSpec.realization := by
  intro X A k hk R O Z out closed hz m u j D
  obtain ⟨a₀,inj₀,⟨e₀⟩⟩ := framedSpheres R u j D
  obtain ⟨a,e,inj,⟨Q⟩⟩ := tubes k hk R O Z out closed hz m u j D a₀ e₀ inj₀
  have sep (i l) (ne : i ≠ l) : Disjoint (Q.N i).support (Q.N l).support := Q.separate ne
  obtain ⟨b,l,G,endPoint,moved,model,orig,s₁,s₂,first,second,third,final⟩ :=
    moveCores Q.N sep out closed hz u e Q.tube Q.start Q.finish
  choose T extFrame using fun i => transportTube (e i) (Q.tube i) (Q.start i)
  choose g L chart image op capEq keep gm gr cmp framed using fun i =>
    correctHandle hk rfl b (Q.h i) (l i) (moved i) (model i)
      (Q.diskSmooth i) (Q.chartSmooth i) (a i) (Q.retained i)
  let o : ∀ i, Opening (u i) (a i) (e i) b := fun i => {
    h := g i
    arc := Q.arcs.arc i
    smooth := Q.arcs.smooth i
    interior := Q.arcs.interior i
    tube := Q.tube i
    start := Q.start i
    finish := fun x => (Q.finish i x).trans (congrFun (op i).symm x)
    track := Q.track i
    endpoint := (Q.endpoint i).trans (congrFun (capEq i).symm 0)
    patch := Q.arcs.patch i
    small := Q.arcs.small i
    localPath := Q.arcs.localPath i
    prescribed := by
      obtain ⟨P,p0,ps,pe,pm,pa⟩ := routeClass (u := u i) (e i) (Q.arcs.δ i)
        (Q.arcs.patch i) (Q.arcs.localδ i) (Q.arcs.path i) (Q.arcs.prescribed i)
      exact ⟨P,p0,ps,pe,pm,fun t => (pa t).trans (Q.arcs.track i t)⟩
    retained := keep i
    transported := T i
    extendsFrame := extFrame i
    label := l i
    endPoint := endPoint i
    moved := gm i
    model := gr i
    core := G i
    original := orig i
    seam₁ := s₁ i
    seam₂ := s₂ i
    first := first i
    second := second i
    third := by rw [op i]; exact third i
    final := final i
    difference := L i
    comparison := cmp i
    framed := framed i }
  exact ⟨a,e,b,o,inj,Q.arcs.joint,Q.arcs.avoid,separation Q.N sep g chart image⟩

end IndexGeometry.TOP08.OpenCore
