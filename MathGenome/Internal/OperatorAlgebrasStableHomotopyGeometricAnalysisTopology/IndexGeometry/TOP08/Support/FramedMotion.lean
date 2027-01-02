import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedMotion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections

noncomputable section
namespace IndexGeometry.TOP08.FramedMotion
open FramedSumSpec FramedCollarSpec IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
open Set Filter
open IntersectionFundamental (mat coord triv mat_comp coord_unit frameSign_stable chartSign_eq sign_mul)
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {M : Space} (D : MultiJet.Motion M)

abbrev I := 𝓘(ℝ,D.V).prod M.model
abbrev shift (v : D.V) := fun y => D.move (v,y)
abbrev T (v : D.V) (y : M) : E M.dim →L[ℝ] E M.dim :=
  mfderiv M.model M.model (shift D v) y

theorem Tzero (y : M) : T D 0 y = ContinuousLinearMap.id ℝ _ := by
  unfold T
  rw [show shift D 0 = id from funext D.zero,mfderiv_id]
  rfl

theorem localInj (x : M) (hx : M.model.IsInteriorPoint x) :
    ∃ U ∈ 𝓝 ((0 : D.V),x), InjOn (fun z => (z.1,D.move z)) U := by
  let z : D.V × M := (0,x)
  let F := fun p : D.V × M => (p.1,D.move p)
  have d : ContMDiffAt (I D) M.model 1 D.move z :=
    (D.smooth x).self_of_nhds.of_le (by simp)
  have c : ContMDiffAt (I D) (I D) 1 F z := contMDiffAt_fst.prodMk d
  have inj : Function.Injective (mfderiv (I D) (I D) F z) := by
    have h := d.mdifferentiableAt one_ne_zero
    unfold F
    rw [mfderiv_prodMk mdifferentiableAt_fst h, mfderiv_fst]
    intro u v eq
    have a := congrArg Prod.fst eq
    change u.1 = v.1 at a
    have b : mfderiv (I D) M.model D.move z u = mfderiv (I D) M.model D.move z v :=
      congrArg Prod.snd eq
    rw [mfderiv_prod_eq_add_apply h, mfderiv_prod_eq_add_apply (v:=v) h,a] at b
    have q := add_left_cancel b
    change T D 0 x u.2 = T D 0 x v.2 at q
    rw [Tzero] at q
    exact Prod.ext a q
  let a := extChartAt (I D) z
  have r : range (I D) ∈ 𝓝 (a z) := by
    change range (Prod.map (𝓘(ℝ,D.V)) M.model) ∈ 𝓝 ((0 : D.V),extChartAt M.model x x)
    rw [range_prodMap,nhds_prod_eq]
    exact prod_mem_prod (by simp) (range_mem_nhds_isInteriorPoint hx)
  have e := (c.mdifferentiableAt one_ne_zero).mfderiv_abuse
  rw [fderivWithin_of_mem_nhds r] at e
  have hd := ((contMDiffAt_iff.mp c).2.contDiffAt r).hasStrictFDerivAt one_ne_zero
  erw [← e] at hd
  obtain ⟨s,hs,hi⟩ := Intersections.strictLocalInj hd inj
  refine ⟨a.source ∩ a ⁻¹' s,inter_mem ((isOpen_extChartAt_source z).mem_nhds
    (mem_extChartAt_source _)) (continuousAt_extChartAt z hs),?_⟩
  intro y hy w hw eq
  apply a.injOn hy.1 hw.1
  apply hi hy.2 hw.2
  change extChartAt (I D) (F z) (F (a.symm (a y))) =
    extChartAt (I D) (F z) (F (a.symm (a w)))
  rw [a.left_inv hy.1,a.left_inv hw.1,show F y = F w from eq]

theorem uniformNear {V Y : Type} [TopologicalSpace V] [TopologicalSpace Y]
    [CompactSpace Y] {v : V} {p : V × Y → Prop}
    (h : ∀ y, ∀ᶠ z in 𝓝 (v,y), p z) : ∀ᶠ w in 𝓝 v, ∀ y, p (w,y) := by
  have hr : {z | p z} ∈ 𝓝 v ×ˢ 𝓝ˢ (univ : Set Y) := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro y _
    rw [← nhds_prod_eq]
    exact h y
  obtain ⟨U,hu,W,hw,sub⟩ := mem_prod_iff.mp hr
  exact mem_of_superset hu fun w hw' y =>
    sub (show (w,y) ∈ U ×ˢ W from ⟨hw',subset_of_mem_nhdsSet hw trivial⟩)

theorem noNew {P : Space} [CompactSpace P] (f : P → M) (c : Continuous f)
    (hi : ∀ x, M.model.IsInteriorPoint (f x)) :
    ∀ᶠ v in 𝓝 (0 : D.V), ∀ x y, shift D v (f x) = shift D v (f y) → f x = f y := by
  suffices H : ∀ᶠ v in 𝓝 (0 : D.V), ∀ p : P × P,
      shift D v (f p.1) = shift D v (f p.2) → f p.1 = f p.2 from
    H.mono fun _ h x y => h (x,y)
  apply uniformNear (p:=fun z : D.V × P × P =>
    D.move (z.1,f z.2.1) = D.move (z.1,f z.2.2) → f z.2.1 = f z.2.2)
  rintro ⟨x,y⟩
  have a := (show Continuous (fun z : D.V × P × P => (z.1,f z.2.1)) by fun_prop).tendsto (0,x,y)
  have b := (show Continuous (fun z : D.V × P × P => (z.1,f z.2.2)) by fun_prop).tendsto (0,x,y)
  by_cases e : f x = f y
  · obtain ⟨s,hs,hin⟩ := localInj D (f x) (hi x)
    filter_upwards [a hs,b (show s ∈ 𝓝 ((0 : D.V),f y) by rw [← e]; exact hs)] with z hz hw eq
    exact congrArg Prod.snd (hin hz hw (Prod.ext rfl eq))
  have ha := (D.smooth (f x)).self_of_nhds.continuousAt.tendsto.comp a
  have hb := (D.smooth (f y)).self_of_nhds.continuousAt.tendsto.comp b
  rw [D.zero] at ha hb
  filter_upwards [(ha.prodMk_nhds hb) (isClosed_diagonal.isOpen_compl.mem_nhds
    (show (f x,f y) ∈ (diagonal M)ᶜ from e))] with z hz eq
  exact False.elim (hz eq)

def Good (o : GEO12.Orientation M) (z : D.V × M) : Prop :=
  ContMDiffAt (I D) M.model ∞ D.move z ∧ D.move z ∈ M.model.interior M ∧
  (mat (T D z.1 z.2)).det ≠ 0 ∧
  chartSign o (D.move z) * sign (mat (T D z.1 z.2)).det = chartSign o z.2

theorem stable (o : GEO12.Orientation M) (x : M) (hx : x ∈ M.model.interior M) :
    ∀ᶠ z in 𝓝 ((0 : D.V),x), Good D o z := by
  let p : D.V × M := (0,x)
  let F := fun w : D.V × M => shift D w.1
  let L := inTangentCoordinates M.model M.model Prod.snd D.move
    (fun z => T D z.1 z.2) p
  have sm : ContMDiffAt (I D) M.model ∞ D.move p := (D.smooth x).self_of_nhds
  have c : ContinuousAt L p := by
    have d : ContMDiffAt ((I D).prod M.model) M.model ∞ (Function.uncurry F) (p,x) :=
      sm.comp (f:=fun w : (D.V × M) × M => (w.1.1,w.2)) (p,x)
        ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
    have e : ContMDiffAt (I D) M.model ∞ Prod.snd p := contMDiffAt_snd
    exact (d.mfderiv F Prod.snd e (by simp)).continuousAt
  have eq (w : D.V × M) (hy : w.2 ∈ (triv x).baseSet) :
      (coord x (D.move w)).comp (T D w.1 w.2) = (L w).comp (coord x w.2) := by
    apply ContinuousLinearMap.ext
    intro v
    have he := (triv x).symmL_continuousLinearMapAt (R:=ℝ) hy v
    have h : (coord (D.move p) (D.move w)) (T D w.1 w.2 v) = L w (coord x w.2 v) :=
      congrArg (fun z => coord (D.move p) (D.move w) (T D w.1 w.2 z)) he.symm
    rw [show D.move p = x from D.zero x] at h
    exact h
  have de (w : D.V × M) (hy : w.2 ∈ (triv x).baseSet) :=
    congrArg (fun A : E M.dim →L[ℝ] E M.dim => (mat A).det) (eq w hy)
  simp only [mat_comp,Matrix.det_mul] at de
  have hp : x ∈ (triv x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have one : (mat (L p)).det = 1 := by
    have q := de p hp
    change (mat (coord x (D.move (0,x)))).det * (mat (T D 0 x)).det =
      _ * (mat (coord x x)).det at q
    rw [D.zero,Tzero] at q
    have hi : (mat (ContinuousLinearMap.id ℝ (E M.dim))).det = 1 := by
      change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E M.dim))).det = 1
      rw [LinearMap.toMatrix'_id,Matrix.det_one]
    rw [hi,mul_one] at q
    exact mul_right_cancel₀ (coord_unit hp) (q.symm.trans (one_mul _).symm)
  have dc : ContinuousAt (fun w => (mat (L w)).det) p := by
    have cm : Continuous (fun A : E M.dim →L[ℝ] E M.dim => (mat A).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      simp only [mat,LinearMap.toMatrix'_apply]
      change Continuous (fun A : E M.dim →L[ℝ] E M.dim => A (Pi.single j 1) i)
      fun_prop
    exact cm.continuousAt.comp c
  have ct := sm.continuousAt.tendsto
  rw [show D.move p = x from D.zero x] at ct
  filter_upwards [D.smooth x, ct ((M.model.isOpen_interior (n:=∞) (by simp)).mem_nhds hx),
    ct.eventually (frameSign_stable o x),
    (show ContinuousAt (@Prod.snd D.V M) p from continuousAt_snd).eventually (frameSign_stable o x),
    IntersectionFundamental.sign_stable dc (one.trans_ne one_ne_zero)]
    with w hw hi a b s
  have q := de w b.1
  have st := Intersections.sign_transfer (q.trans (congrArg (_ * ·) (mul_one _).symm)) (coord_unit b.1)
    one_ne_zero (coord_unit a.1)
  refine ⟨hw,hi,st.1.mpr s.1,?_⟩
  have sg := st.2 s.1
  rw [s.2,one] at sg
  rw [chartSign_eq o a.1,chartSign_eq o b.1,a.2,b.2,sg]
  have sq (r : ℝ) : sign r ^ 2 = 1 := by unfold sign; split <;> norm_num
  have si : sign 1 = 1 := by simp [sign]
  rw [si]
  ring_nf
  simp only [sq,one_mul]

theorem smoothShift {v : D.V} {x : M}
    (h : ContMDiffAt (I D) M.model ∞ D.move (v,x)) :
    ContMDiffAt M.model M.model ∞ (shift D v) x :=
  h.comp (f:=fun y => (v,y)) x (contMDiffAt_const.prodMk contMDiffAt_id)

theorem pushContinuous {Y : Type} [TopologicalSpace Y] (v : Y → D.V)
    (W : Y → TangentBundle M.model M) (cv : Continuous v) (cw : Continuous W)
    (hs : ∀ y, ContMDiffAt (I D) M.model ∞ D.move (v y,(W y).1)) :
    Continuous fun y => (⟨D.move (v y,(W y).1),T D (v y) (W y).1 (W y).2⟩ :
      TangentBundle M.model M) := by
  let L := fun y => (⟨(v y,(W y).1),(0,(W y).2)⟩ : TangentBundle (I D) (D.V × M))
  have cz : Continuous (fun y => (⟨v y,0⟩ : TangentBundle 𝓘(ℝ,D.V) D.V)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,D.V)).symm.continuous.comp
      (cv.prodMk (continuous_const (y:=(0:D.V))))
  have ce : Continuous (equivTangentBundleProd 𝓘(ℝ,D.V) D.V M.model M).symm :=
    (contMDiff_equivTangentBundleProd_symm (n:=∞)).continuous
  have cl : Continuous L := ce.comp (cz.prodMk cw)
  have ct : Continuous (tangentMap (I D) M.model D.move ∘ L) :=
    continuous_iff_continuousAt.mpr fun y =>
      ((hs y).continuousAt_tangentMap (x₀:=L y) (by simp)).comp cl.continuousAt
  refine ct.congr fun y => ?_
  have he := mfderiv_prod_eq_add_apply (v:=(L y).2)
    ((hs y).mdifferentiableAt (by simp))
  simp only [L,map_zero,zero_add] at he
  exact congrArg (fun w : E M.dim =>
    (⟨D.move (v y,(W y).1),w⟩ : TangentBundle M.model M)) he

theorem bij {k : ℕ} {A : E k →L[ℝ] E k} (h : (mat A).det ≠ 0) :
    Function.Bijective A := by
  have hu : IsUnit A.toLinearMap.det := by
    rw [← LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr h
  change Function.Bijective A.toLinearMap
  rw [← LinearMap.coe_equivOfIsUnitDet hu]
  exact (LinearMap.equivOfIsUnitDet hu).bijective

theorem post_det {M : Space} {k : ℕ} (h : k+k=M.dim)
    (A B : E k →L[ℝ] E M.dim) (T : E M.dim →L[ℝ] E M.dim) :
    (block h (T.comp A) (T.comp B)).det = (mat T).det * (block h A B).det := by
  have eq := Intersections.block_change h A (T.comp A) B (T.comp B)
    (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) T rfl rfl
  have one : (mat (ContinuousLinearMap.id ℝ (E k))).det = 1 := by
    change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E k))).det = 1
    rw [LinearMap.toMatrix'_id,Matrix.det_one]
  rw [one,one_mul,mul_one] at eq
  exact eq.symm

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
def columns {k m : ℕ} (u : Fin k → E m) : E k →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
    ∑ j, (u j i) • LinearMap.proj j)

theorem columns_apply {k m : ℕ} (u : Fin k → E m) (v : E k) :
    columns u v = ∑ i, v i • u i := by
  ext i
  simp [columns,LinearMap.sum_apply,Finset.sum_apply,mul_comm]

theorem frame_det (a : Sheet S R b h) (x : P) :
    (block h (derivative a.lift x) (columns (fun i => a.N i x))).det ≠ 0 := by
  let M := block h (derivative a.lift x) (columns (fun i => a.N i x))
  have onto : Function.Surjective M.mulVecLin := by
    intro y
    obtain ⟨⟨u,v⟩,rfl⟩ := (a.framed.2 x).2 y
    change derivative a.lift x u + ∑ i, v i • a.N i x ∈ LinearMap.range M.mulVecLin
    apply Submodule.add_mem
    · have eu : ∑ i, u i • (Pi.single i 1 : E P.dim) = u := by
        simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin P.dim)).sum_repr u
      rw [← eu,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr h (Fin.castAdd P.dim i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp [Matrix.col,M,block,finCongr]
    · apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr h (Fin.natAdd P.dim i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp only [Matrix.col,Matrix.transpose_apply,M,block,Matrix.of_apply,finCongr,Equiv.coe_fn_mk,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]
      have col : columns (fun i => a.N i x) (Pi.single i 1) = a.N i x := by
        rw [columns_apply]; simp [Pi.single_apply]
      exact congrFun col j
  exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_surjective_iff_isUnit.mp onto)).ne_zero

variable (e : Sheet S R b h) (B : MultiJet.Motion R.M)

abbrev ray (v : B.V) (t : Time) := t.val • v

theorem rayGood :
    ∀ᶠ v in 𝓝 (0 : B.V), ∀ t x, Good B R.o (ray B v t,baseMap e.lift x) := by
  let := S.closed.1
  suffices H : ∀ᶠ v in 𝓝 (0 : B.V), ∀ z : Time × P,
      Good B R.o (ray B v z.1,baseMap e.lift z.2) from
    H.mono fun _ hv t x => hv (t,x)
  apply uniformNear (p:=fun z : B.V × Time × P =>
    Good B R.o (ray B z.1 z.2.1,baseMap e.lift z.2.2))
  rintro ⟨t,x⟩
  have cf : Continuous (baseMap e.lift) := e.immersed.1.continuous
  have c : Continuous (fun z : B.V × Time × P =>
      (ray B z.1 z.2.1,baseMap e.lift z.2.2)) :=
    ((continuous_subtype_val.comp continuous_snd.fst).smul continuous_fst).prodMk (cf.comp continuous_snd.snd)
  have ht := c.tendsto (0,t,x)
  simp only [ray,smul_zero] at ht
  exact ht.eventually (stable B R.o _ (e.inside (mem_range_self x)))

theorem lifted [ConnectedSpace R.M] (v : B.V)
    (hg : ∀ t x, Good B R.o (ray B v t,baseMap e.lift x)) :
    ∃ H : C(Time × P,Total b), slice H 0 = e.lift ∧
      (∀ t, baseMap (slice H t) = shift B (ray B v t) ∘ baseMap e.lift) ∧
      ∀ (l : Pi1 R.M b) x y, prepend l (e.lift y) = e.lift x →
        prepend l (H (1,y)) = H (1,x) := by
  have cov : IsCoveringMap (down (b:=b)) := IntersectionFundamental.covering b
  have cf : Continuous (baseMap e.lift) := e.immersed.1.continuous
  let F := fun z : Time × P => (ray B v z.1,baseMap e.lift z.2)
  have c : Continuous F :=
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk (cf.comp continuous_snd)
  let G : C(Time × P,R.M) := ⟨B.move ∘ F,continuous_iff_continuousAt.mpr
    fun z => (hg z.1 z.2).1.continuousAt.comp (f:=F) c.continuousAt⟩
  have h0 : ∀ x, G (0,x) = down (e.lift x) := by
    intro x
    change B.move ((0:ℝ) • v,_) = _
    rw [zero_smul,B.zero]
  let H := cov.liftHomotopy G e.lift h0
  have start := cov.liftHomotopy_zero G e.lift h0
  have proj (t : Time) (x : P) : down (H (t,x)) = B.move (ray B v t,baseMap e.lift x) :=
    congrFun (cov.liftHomotopy_lifts G e.lift h0) (t,x)
  refine ⟨H,ContinuousMap.ext start,fun t => funext (proj t),?_⟩
  intro l x y he
  have hit : baseMap e.lift y = baseMap e.lift x := by
    have q := congrArg (down (b:=b)) he
    exact q
  have eq : (fun t : Time => prepend l (H (t,y))) = fun t => H (t,x) := by
    apply cov.eq_of_comp_eq ((JointTopology.Homotopy.HCover.continuous_prepend l).comp
      (H.continuous.comp (continuous_id.prodMk continuous_const)))
      (H.continuous.comp (continuous_id.prodMk continuous_const)) _ 0
    · change prepend l (H (0,y)) = H (0,x)
      exact (congrArg (prepend l) (start y)).trans (he.trans (start x).symm)
    · funext t
      exact (proj t y).trans ((congrArg (shift B (ray B v t)) hit).trans (proj t x).symm)
  exact congrFun eq 1

abbrev normals (v : B.V) (i : Fin P.dim) (x : P) :=
  T B v (baseMap e.lift x) (e.N i x)

section Endpoint
variable {v : B.V} {f : C(P,Total b)}
  (good : ∀ x, Good B R.o (v,baseMap e.lift x))
  (base : baseMap f = shift B v ∘ baseMap e.lift)
include good base

theorem chain (x : P) :
    derivative f x = (T B v (baseMap e.lift x)).comp (derivative e.lift x) := by
  unfold derivative
  rw [base]
  exact mfderiv_comp x ((smoothShift B (good x).1).mdifferentiableAt (by simp))
    ((e.immersed.1 x).mdifferentiableAt (by simp))

theorem immersion : Immersion P R.M (baseMap f) := by
  constructor
  · rw [base]
    exact fun x => (smoothShift B (good x).1).comp x (e.immersed.1 x)
  intro x
  change Function.Injective (derivative f x)
  rw [chain e B good base]
  exact (bij (good x).2.2.1).1.comp (e.immersed.2 x)

theorem framing : Framing f (normals e B v) := by
  constructor
  · intro i
    let W := fun x => (⟨baseMap e.lift x,e.N i x⟩ : TangentBundle R.M.model R.M)
    rw [base]
    intro x
    exact ((smoothShift B (good x).1).contMDiffAt_tangentMap (X:=W x) (m:=∞)
      (by simp)).comp (f:=W) x (e.framed.1 i x)
  intro x
  have hb := (bij (good x).2.2.1).comp (e.framed.2 x)
  rw [chain e B good base]
  convert hb using 1
  funext z
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,normals,map_add,map_sum,map_smul]

theorem oriented (x : P) :
    chartSign S.u x * chartSign R.o (baseMap f x) *
      sign (block h (derivative f x) (columns (fun i => normals e B v i x))).det = 1 := by
  have eq : columns (fun i => normals e B v i x) =
      (T B v (baseMap e.lift x)).comp (columns (fun i => e.N i x)) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply,columns_apply,columns_apply,map_sum]
    simp only [normals,map_smul]
  rw [eq,chain e B good base,post_det,sign_mul (good x).2.2.1 (frame_det e x)]
  have sg : chartSign R.o (baseMap f x) * sign (mat (T B v (baseMap e.lift x))).det =
      chartSign R.o (baseMap e.lift x) := by rw [base]; exact (good x).2.2.2
  rw [← mul_assoc,mul_assoc (chartSign S.u x),sg]
  exact e.oriented x
end Endpoint

theorem deform (v : B.V) (hg : ∀ t x, Good B R.o (ray B v t,baseMap e.lift x))
    (H : C(Time × P,Total b)) (start : slice H 0 = e.lift)
    (base : ∀ t, baseMap (slice H t) = shift B (ray B v t) ∘ baseMap e.lift)
    (inj : ∀ x y, baseMap (slice H 1) x = baseMap (slice H 1) y →
        baseMap e.lift x = baseMap e.lift y) :
    ∃ d : Deformation e, d.H = H ∧ ∀ i x, d.N i (1,x) = normals e B v i x := by
  let N := fun i (z : Time × P) => normals e B (ray B v z.1) i z.2
  have proj (t : Time) (x : P) : down (H (t,x)) = B.move (ray B v t,baseMap e.lift x) :=
    congrFun (base t) x
  refine ⟨⟨H,N,start,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i x
    change T B ((0:ℝ) • v) (baseMap e.lift x) (e.N i x) = _
    rw [zero_smul,Tzero]
    rfl
  · rintro _ ⟨⟨t,x⟩,rfl⟩
    change down (H (t,x)) ∈ R.M.model.interior R.M
    rw [proj]
    exact (hg t x).2.1
  · exact fun t => immersion e B (hg t) (base t)
  · exact fun t => framing e B (hg t) (base t)
  · intro i
    have c := pushContinuous B (fun z : Time × P => ray B v z.1)
      (fun z => (⟨baseMap e.lift z.2,e.N i z.2⟩ : TangentBundle R.M.model R.M))
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const) ((e.framed.1 i).continuous.comp continuous_snd)
      (fun z => (hg z.1 z.2).1)
    refine c.congr ?_
    rintro ⟨t,x⟩
    exact congrArg (fun y => (⟨y,N i (t,x)⟩ : TangentBundle R.M.model R.M)) (proj t x).symm
  · have c := pushContinuous B (fun z : Time × TangentBundle P.model P => ray B v z.1)
      (fun z => tangentMap P.model R.M.model (baseMap e.lift) z.2)
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const) ((e.immersed.1.continuous_tangentMap (by simp)).comp continuous_snd)
      (fun z => (hg z.1 z.2.1).1)
    refine c.congr ?_
    rintro ⟨t,⟨x,u⟩⟩
    exact congrArg₂ (fun y (w : E R.M.dim) => (⟨y,w⟩ : TangentBundle R.M.model R.M))
      (proj t x).symm (DFunLike.congr_fun (chain e B (hg t) (base t) x).symm u)
  · dsimp only [N]
    have q := oriented e B (hg 1) (base 1)
    unfold columns at q
    exact q
  · intro x y ne eq
    have hit := inj x y eq
    rw [chain e B (hg 1) (base 1),chain e B (hg 1) (base 1),hit,post_det]
    exact mul_ne_zero (hg 1 y).2.2.1 (e.transverse x y ne hit)
  · exact fun x y z a b => e.simple x y z (inj x y a) (inj x z b)
  · rfl
  · intro i x
    change normals e B ((1:ℝ) • v) i x = _
    rw [one_smul]

theorem smallMotion [ConnectedSpace R.M] {a : Sheet S R b h} {g : Pi1 R.M b} {neg : Bool}
    (par : Parallel a e g neg) :
    ∀ᶠ v in 𝓝 (0 : B.V), ∃ c : Sheet S R b h, Parallel a c g neg ∧
      (∀ x, baseMap c.lift x = B.move (v,baseMap e.lift x)) ∧
      (∀ x y, baseMap e.lift x = baseMap e.lift y ↔ baseMap c.lift x = baseMap c.lift y) ∧
      (∀ (l : Pi1 R.M b) x y, prepend l (e.lift y) = e.lift x →
        prepend l (c.lift y) = c.lift x) ∧
      ∃ L : R.M → E R.M.dim →L[ℝ] E R.M.dim,
        (∀ x, derivative c.lift x = (L (baseMap e.lift x)).comp (derivative e.lift x)) ∧
        ∀ i x, c.N i x = L (baseMap e.lift x) (e.N i x) := by
  let := S.closed.1
  filter_upwards [rayGood e B,noNew B (baseMap e.lift) e.immersed.1.continuous
    (fun x => e.inside (mem_range_self x))] with v hg hi
  obtain ⟨H,start,base,label⟩ := lifted e B v hg
  have endv : ray B v 1 = v := one_smul ℝ v
  have last := base 1
  rw [endv] at last
  have inj (x y : P) (eq : baseMap (slice H 1) x = baseMap (slice H 1) y) :
      baseMap e.lift x = baseMap e.lift y := by
    rw [last] at eq
    exact hi x y eq
  obtain ⟨d,dh,dn⟩ := deform e B v hg H start base inj
  obtain ⟨c,hc,hn,pc,_⟩ := FramedCollar.transport par d
  rw [dh] at hc
  refine ⟨c,pc,?_,?_,?_,T B v,?_,fun i x => (hn i x).trans (dn i x)⟩
  · rw [hc,last]
    exact fun _ => rfl
  · rw [hc]
    intro x y
    refine ⟨fun eq => ?_,inj x y⟩
    rw [last,Function.comp_apply,Function.comp_apply,eq]
  · rw [hc]
    exact label
  · rw [hc]
    have good := hg 1
    rw [endv] at good
    exact chain e B good last

theorem small : FramedMotionSpec.smallType := by
  intro X A m R _ b P S h a e g neg par V _ _ _ move zero smooth
  exact smallMotion e { V := V, move := move, zero := zero, smooth := smooth } par

end IndexGeometry.TOP08.FramedMotion
