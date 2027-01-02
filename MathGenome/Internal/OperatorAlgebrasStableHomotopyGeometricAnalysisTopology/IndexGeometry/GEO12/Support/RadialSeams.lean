import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RadialSeams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace IndexGeometry.GEO12.RadialSeams
open IndexGeometry.TOP05 Thom SymbolSpec JointExpansions.AN19
open scoped ContDiff _root_.Manifold Topology unitInterval
open Filter
set_option maxHeartbeats 1200000
variable {M : Manifold} (C : SymbolSpec.Model M)

def form (x : M) : Cotangent M x →ₗ[ℝ] Cotangent M x →ₗ[ℝ] ℝ := by
  let b := fun u v : Cotangent M x =>
    (C.g (C.V.rank x)).inner ⟨x,rfl⟩ ((C.dual x).symm u) ((C.dual x).symm v)
  have sym (u v) : b u v = b v u := by
    unfold b
    rw [← (C.g _).symm, star_trivial]
  let f (u) : Cotangent M x →ₗ[ℝ] ℝ := {
    toFun := b u
    map_add' := by intro a d; unfold b; rw [map_add,(C.g _).add]
    map_smul' := by intro a d; unfold b; rw [map_smul,(C.g _).smul]; rfl }
  exact {
    toFun := f
    map_add' := by
      intro a d
      ext v
      change b (a+d) v = b a v + b d v
      rw [sym,sym a,sym d]
      exact map_add (f v) a d
    map_smul' := by
      intro a d
      ext v
      change b (a • d) v = a • b d v
      rw [sym,sym d]
      exact map_smul (f v) a d }

lemma polar (x : M) (u v : Cotangent M x) :
    form C x u v = (square C x (u+v) - square C x u - square C x v) / 2 := by
  have e : form C x v u = form C x u v := by
    change (C.g (C.V.rank x)).inner ⟨x,rfl⟩ ((C.dual x).symm v) ((C.dual x).symm u) =
      (C.g (C.V.rank x)).inner ⟨x,rfl⟩ ((C.dual x).symm u) ((C.dual x).symm v)
    rw [← (C.g _).symm,star_trivial]
  change _ = (form C x (u+v) (u+v) - form C x u u - form C x v v) / 2
  simp only [map_add,LinearMap.add_apply,e]
  ring

lemma direction_smul (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) (r : ℝ) (hr : 0 < r) :
    direction C x (r • ξ) (smul_ne_zero hr.ne' hn) = direction C x ξ hn := by
  have hs : square C x (r • ξ) = r^2 * square C x ξ := by
    change form C x (r • ξ) (r • ξ) = r^2 * form C x ξ ξ
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,sq,mul_assoc]
  apply Subtype.ext
  apply Subtype.ext
  change C.V.point x ((Real.sqrt (square C x (r • ξ)))⁻¹ • (C.dual x).symm (r • ξ)) =
    C.V.point x ((Real.sqrt (square C x ξ))⁻¹ • (C.dual x).symm ξ)
  rw [hs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le,map_smul,smul_smul,
    mul_inv_rev,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

def readCov (a x : M) (z : E M.dim) : Cotangent M x :=
  (chartBasis a x).constr ℝ (fun k => z k)

lemma read_ne (a x : M) {z : E M.dim} (hz : z ≠ 0) : readCov a x z ≠ 0 := by
  intro h
  apply hz
  ext k
  simpa [readCov] using DFunLike.congr_fun h (chartBasis a x k)

lemma expand (a x : M) (z : E M.dim) :
    readCov a x z = ∑ k, z k • (chartBasis a x).coord k := by
  apply (chartBasis a x).ext
  intro i
  simp [readCov,LinearMap.sum_apply,Module.Basis.coord_apply,Finsupp.single_apply]

lemma quadratic (a x : M) (z : E M.dim) :
    square C x (readCov a x z) =
    ∑ j, ∑ k, z j * (z k * form C x ((chartBasis a x).coord k) ((chartBasis a x).coord j)) := by
  change form C x (readCov a x z) (readCov a x z) = _
  rw [expand]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]

set_option backward.isDefEq.respectTransparency false in
lemma dualSmooth (a : M) (i : Fin M.dim) :
    CovectorFieldOn M (chartDomain a) (fun x => (chartBasis a x).coord i) := by
  intro V _ hs X hX
  let e := trivializationAt (Model M) (TangentSpace M.model) a
  have hb : ∀ y ∈ V, y ∈ e.baseSet := by
    unfold e
    rw [TangentBundle.trivializationAt_baseSet]
    intro y hy
    simpa [chartDomain,extChartAt_source] using hs hy
  have h := e.contMDiffOn.comp (f := fun y => (⟨y,X y⟩ : TangentBundle M.model M))
    hX (by intro y hy; rw [Bundle.Trivialization.source_eq]; exact hb y hy)
  apply ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn h)).congr
  intro y hy
  have he := hb y hy
  unfold e at he
  unfold chartBasis
  simp only [dite_eq_left he,Module.Basis.coord_apply,Module.Basis.map_repr]
  rfl

lemma metricAt (hM : Closed M) {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U)
    (v : ∀ x, Cotangent M x) (hv : CovectorFieldOn M U v) :
    ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (fun y => square C y (v y)) x := by
  let := hM.1
  obtain ⟨ρ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) ho.isClosed_compl (isClosed_singleton (x := x)) (by simp [hx])
  let w := fun y => (C.dual y).symm (ρ y • v y)
  have hw : CovectorFieldOn M (C.patch x) (fun y => C.dual y (w y)) := by
    intro V op _ X hX y hy
    simp only [w,LinearEquiv.apply_symm_apply,LinearMap.smul_apply,smul_eq_mul]
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : y ∈ U
    · have hf := hv (V ∩ U) (op.inter ho) Set.inter_subset_right X
        (hX.mono Set.inter_subset_left)
      exact (ρ.contMDiff y).mul (hf.contMDiffAt ((op.inter ho).mem_nhds ⟨hy,h⟩))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet h)] with z hz
    simp [hz]
  apply ((C.metric x w hw).contMDiffAt ((C.opened x).mem_nhds (C.covers x))).congr_of_eventuallyEq
  filter_upwards [h1.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))] with z hz
  simp [w,hz,square]

lemma gramAt (hM : Closed M) {a x : M} (hx : x ∈ chartDomain a) (i j : Fin M.dim) :
    ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞
      (fun y => form C y ((chartBasis a y).coord i) ((chartBasis a y).coord j)) x := by
  simp only [polar,div_eq_mul_inv]
  have h := metricAt C hM (isOpen_extChartAt_source a) hx
  refine (((h _ ?_).sub (h _ (dualSmooth a i))).sub (h _ (dualSmooth a j))).mul contMDiffAt_const
  intro V ho hs X hX
  exact (dualSmooth a i V ho hs X hX).add (dualSmooth a j V ho hs X hX)

section Param
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {x : Y → M} {z : Y → E M.dim} {y : Y} {a : M}

lemma eval_eq (a x : M) (z : E M.dim) (v : Tangent M x) :
    readCov a x z v = ∑ k, z k * (chartBasis a x).coord k v := by
  rw [expand]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

lemma normSmooth (hM : Closed M) (hx : ContMDiffAt 𝓘(ℝ,Y) M.model ∞ x y)
    (hz : ContDiffAt ℝ ∞ z y) (ha : x y ∈ chartDomain a) :
    ContDiffAt ℝ ∞ (fun t => square C (x t) (readCov a (x t) (z t))) y := by
  have e (j : Fin M.dim) := (EuclideanSpace.proj j : E M.dim →L[ℝ] ℝ).contDiff.contDiffAt.comp y hz
  simp only [quadratic]
  exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    (e j).mul ((e k).mul (((gramAt C hM ha k j).comp y hx).contDiffAt))

def coords (a b x : M) (z : E M.dim) (j : Fin M.dim) :=
  (Real.sqrt (square C x (readCov a x z)))⁻¹ * readCov a x z (C.frame b x j)

lemma coordsSmooth (hM : Closed M) (hx : ContMDiffAt 𝓘(ℝ,Y) M.model ∞ x y)
    (hz : ContDiffAt ℝ ∞ z y) (ha : x y ∈ chartDomain a) (hn : z y ≠ 0)
    {b : M} (hb : x y ∈ C.patch b) (j : Fin M.dim) :
    ContDiffAt ℝ ∞ (fun t => coords C a b (x t) (z t) j) y := by
  have hp := positive C _ _ (read_ne a (x y) hn)
  have hs := ((normSmooth C hM hx hz ha).sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  refine hs.mul ?_
  simp only [eval_eq]
  refine ContDiffAt.sum fun k _ =>
    ((EuclideanSpace.proj k : E M.dim →L[ℝ] ℝ).contDiff.contDiffAt.comp y hz).mul ?_
  have ho := (show IsOpen (chartDomain a) from isOpen_extChartAt_source a).inter (C.opened b)
  have h := dualSmooth a k _ ho Set.inter_subset_left _
    ((C.regular b j).mono Set.inter_subset_right)
  exact ((h.contMDiffAt (ho.mem_nhds ⟨ha,hb⟩)).comp y hx).contDiffAt

lemma coord_eq (a b x : M) (z : E M.dim) (hn : z ≠ 0) :
    coord C b (direction C x _ (read_ne a x hn)) = coords C a b x z := by
  funext j
  let ξ := readCov a x z
  change C.dual x ((Real.sqrt (square C x ξ))⁻¹ • (C.dual x).symm ξ) (C.frame b x j) = _
  rw [map_smul,LinearEquiv.apply_symm_apply]
  rfl

lemma pullRegular (hM : Closed M) {U : Set Y}
    (hx : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ,Y) M.model ∞ x y)
    (hz : ∀ y ∈ U, ContDiffAt ℝ ∞ z y)
    (ha : ∀ y ∈ U, x y ∈ chartDomain a) (hn : ∀ y ∈ U, z y ≠ 0)
    (s : Y → ℝ) (hs : ∀ y ∈ U, ContDiffAt ℝ ∞ s y) (ht : ∀ y ∈ U, s y ∈ I)
    {f : S C → I → ℂ} (hf : Regular C f) (F : Y → ℂ)
    (he : ∀ y, ∀ hy : y ∈ U,
      F y = f (direction C (x y) _ (read_ne a _ (hn y hy))) ⟨s y,ht y hy⟩) :
    ContDiffOn ℝ ∞ F U := by
  intro y hy
  let b := x y
  let V := U ∩ x ⁻¹' C.patch b
  have hv : y ∈ V := ⟨hy,C.covers b⟩
  let X : C(↥V,M) := ⟨fun t => x t,continuous_iff_continuousAt.mpr fun t =>
    (hx t t.prop.1).continuousAt.comp continuous_subtype_val.continuousAt⟩
  let d : ↥V → S C := fun t => direction C (x t) _ (read_ne a _ (hn t t.prop.1))
  let r : ↥V → I := fun t => ⟨s t,ht t t.prop.1⟩
  have cr : Continuous r := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun t =>
      (hs t t.prop.1).continuousAt.comp continuous_subtype_val.continuousAt
  have cd : Continuous d := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    apply (C.topology b _ X (fun t => t.prop.2) (fun t => C.V.vector (d t).val.val)).mpr
    intro j
    have e : (fun t : ↥V => coord C b (d t) j) =
        fun t : ↥V => coords C a b (x t) (z t) j :=
      funext fun t => congrFun (coord_eq C a b _ _ (hn t t.prop.1)) j
    change Continuous (fun t => coord C b (d t) j)
    rw [e]
    exact continuous_iff_continuousAt.mpr fun t =>
      (coordsSmooth C hM (hx t t.prop.1) (hz t t.prop.1) (ha t t.prop.1)
        (hn t t.prop.1) (show x t ∈ C.patch b from t.prop.2) j).continuousAt.comp
          continuous_subtype_val.continuousAt
  let w : ↥V := ⟨y,hv⟩
  obtain ⟨g,cg,eg⟩ := hf b (d w) (r w) (C.covers b)
  have hc : ContDiffAt ℝ ∞ (fun t => coords C a b (x t) (z t)) y :=
    contDiffAt_pi.mpr (coordsSmooth C hM (hx y hy) (hz y hy) (ha y hy) (hn y hy) (C.covers b))
  have H := (cg.contMDiffAt.comp y ((hx y hy).prodMk
    (hc.prodMk (hs y hy)).contMDiffAt)).contDiffAt
  apply H.contDiffWithinAt.congr_of_eventuallyEq
  · have ev : V ∈ 𝓝[U] y := inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((hx y hy).continuousAt.preimage_mem_nhds
        ((C.opened b).mem_nhds (C.covers b))))
    apply Filter.Eventually.filter_mono (show 𝓝[U] y ≤ 𝓝[V] y from
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ev))
    rw [nhdsWithin_eq_map_subtype_coe hv,Filter.eventually_map]
    filter_upwards [((cd.prodMk cr).continuousAt (x := w)).eventually eg] with t et
    change g (x t,coord C b (d t),s t) = f (d t) (r t) at et
    rw [show coord C b (d t) = _ from coord_eq C a b (x t) (z t) (hn t t.prop.1)] at et
    exact (he t t.prop.1).trans et.symm
  · have e := eg.self_of_nhds
    change g (x y,coord C b (d w),s y) = f (d w) (r w) at e
    rw [show coord C b (d w) = _ from coord_eq C a b (x y) (z y) (hn y hy)] at e
    exact (he y hy).trans e.symm
end Param

open LocalCalculus
variable {C} {D T : B M} (P : Summand D) (Q : Summand T)
  (R : Psi.Presentation (ambient P) (ambient Q))
abbrev Zone (i : R.atlas.Index) :=
  (patch R.atlas i : Set (E M.dim)) ×ˢ {ξ : E M.dim | ξ ≠ 0}

def localMap (sig : Psi.Symbol (ambient P) (ambient Q)) (i : R.atlas.Index)
    (z : E M.dim × E M.dim) : (Fin P.n → ℂ) →ₗ[ℂ] (Fin Q.n → ℂ) :=
  sig (backPoint R i z.1) (readCov (R.center i) _ z.2)

def field (sig : Psi.Symbol (ambient P) (ambient Q)) :
    BundleCalculus.Field R.atlas (ambient Q).rank (ambient P).rank :=
  fun i z => LinearMap.toMatrix' (localMap P Q R sig i z)

lemma field_eq (sig : Psi.Symbol (ambient P) (ambient Q)) (i : R.atlas.Index) {x : M}
    (hx : R.base x ∈ (R.atlas.chart i).source) (ξ : Cotangent M x) :
    field P Q R sig i (R.atlas.chart i (R.base x),covector R i x ξ) =
      LinearMap.toMatrix' (sig x ξ) := by
  unfold field localMap
  dsimp only
  rw [back_chart R i hx]
  have e : readCov (R.center i) x (covector R i x ξ) = ξ := by
    apply (chartBasis (R.center i) x).ext
    intro j
    simp [readCov,covector]
  rw [e]
  rfl

lemma compatible (hM : Closed M) (sig : Psi.Symbol (ambient P) (ambient Q))
    (i j : R.atlas.Index) (t) (ht : t ∈ overlap R.atlas i j) (z : E M.dim) :
    field P Q R sig i (transition R.atlas i j t,cotangentTransition R.atlas i j t z) *
      R.src.S i j t = R.dst.S i j t * field P Q R sig j (t,z) := by
  let x := backPoint R j t
  have hj := back_mem R j ht.1
  have hx : R.base x = (R.atlas.chart j).symm t := R.base.apply_symm_apply _
  have hi : R.base x ∈ (R.atlas.chart i).source := hx.symm ▸ ht.2
  let ξ := readCov (R.center j) x z
  have eq : covector R j x ξ = z := by ext k; simp [ξ,readCov,covector]
  have he : R.atlas.chart j (R.base x) = t := by rw [hx,(R.atlas.chart j).right_inv ht.1]
  have hc := covector_change R hM hi hj ξ
  rw [he,eq] at hc
  have src : R.src.S i j t = 1 := by
    rw [← he]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_one]
    exact LinearMap.ext (R.src_change i j x hi hj)
  have dst : R.dst.S i j t = 1 := by
    rw [← he]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_one]
    exact LinearMap.ext (R.dst_change i j x hi hj)
  rw [src,dst,Matrix.mul_one,Matrix.one_mul,hc,
    show transition R.atlas i j t = R.atlas.chart i (R.base x) by rw [hx]; rfl,
    field_eq P Q R sig i hi,← he,← eq,field_eq P Q R sig j hj]

lemma extend_eval (u : Seam C D T) (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0)
    (v : Fin P.n → ℂ) :
    extend P Q u x ξ v = Q.i x (u.e (direction C x ξ hn) (P.r x v)) := by
  erw [extend,dite_eq_left hn]
  rfl

def Nice (u : Seam C D T) :=
  ∀ i, ∀ v : Fin P.n → ℂ, ∀ j, ContDiffOn ℝ ∞
    (fun z => localMap P Q R (extend P Q u) i z v j) (Zone P Q R i)

lemma bundle (hM : Closed M) (u : Seam C D T) (hu : Nice P Q R u) :
    BundleCalculus.Symbol R.src R.dst 0 (field P Q R (extend P Q u)) ∧
    Psi.Represents R (field P Q R (extend P Q u)) (extend P Q u) := by
  refine ⟨⟨fun i => ⟨?_,?_⟩,fun i j t ht z _ => compatible P Q R hM _ i j t ht z⟩,?_⟩
  · intro j k t _ z hz c hc
    rw [Real.rpow_zero,one_smul]
    let x := backPoint R i t
    let ξ := readCov (R.center i) x z
    have hn : ξ ≠ 0 := read_ne _ _ hz
    have he : readCov (R.center i) x (c • z) = c • ξ := by
      apply (chartBasis (R.center i) x).ext
      intro l
      simp [ξ,readCov]
    have e : extend P Q u x (readCov (R.center i) x (c • z)) = extend P Q u x ξ := by
      rw [he]
      apply LinearMap.ext
      intro v
      erw [extend,dite_eq_left (smul_ne_zero hc.ne' hn),extend,dite_eq_left hn]
      exact congrArg (fun p : S C => Q.i _ (u.e p (P.r _ v))) (direction_smul C x ξ hn c hc)
    exact congrArg (fun L : (Fin P.n → ℂ) →ₗ[ℂ] (Fin Q.n → ℂ) =>
      LinearMap.toMatrix' L j k) e
  · intro j k
    exact hu i (Pi.single k 1) j
  · intro i x hx ξ _ v
    change extend P Q u x ξ v = Matrix.toLin' (field P Q R _
      i (R.atlas.chart i (R.base x),covector R i x ξ)) v
    erw [field_eq P Q R _ i hx,Matrix.toLin'_toMatrix']
    rfl

lemma forward (hM : Closed M) (u : Seam C D T) (hu : SmoothSeam C P Q u) :
    Nice P Q R u := by
  intro i v j
  apply pullRegular C hM (x := fun z => backPoint R i z.1) (z := Prod.snd)
    (a := R.center i) (s := fun _ => 0) _ _ _ _ _ (fun _ _ => unitInterval.zero_mem)
    (hu v j)
  · exact fun z hz => congrFun (extend_eval P Q u _ _ (read_ne _ _ hz.2) v) j
  · exact fun z hz => (smoothBack R hM i hz.1).comp z contDiffAt_fst.contMDiffAt
  · exact fun _ _ => contDiffAt_snd
  · exact fun _ hz => (R.domain i _ (back_mem R i hz.1)).1.1
  · exact fun _ hz => hz.2
  · exact fun _ _ => contDiffAt_const

def flip : Psi.Presentation (ambient Q) (ambient P) where
  atlas := R.atlas
  base := R.base
  center := R.center
  domain := R.domain
  coordinates := R.coordinates
  src := R.dst
  dst := R.src
  src_change := R.dst_change
  dst_change := R.src_change

abbrev Vec (P : Summand D) := Fin P.n → ℂ
abbrev EndV (P : Summand D) := Vec P →L[ℂ] Vec P

lemma assembleAt {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Y → EndV P) (y : Y) (h : ∀ v, ContDiffAt ℝ ∞ (fun t => K t v) y) :
    ContDiffAt ℝ ∞ K y := by
  let b := Pi.basisFun ℂ (Fin P.n)
  let L : EndV P →ₗ[ℝ] (Fin P.n → Vec P) :=
    { toFun := fun A j => A (b j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    intro A B e
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun
      (show A.toLinearMap = B.toLinearMap from b.ext (congrFun e)) v
  obtain ⟨J,hJ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have c : ContDiffAt ℝ ∞ (fun t => L (K t)) y :=
    contDiffAt_pi.mpr fun j => h (b j)
  apply (J.toContinuousLinearMap.contDiff.contDiffAt.comp y c).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => (DFunLike.congr_fun hJ (K t)).symm

def proj (x : M) : EndV P := ((P.i x).comp (P.r x)).toContinuousLinearMap

lemma projSmooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y → M} {y : Y} (hx : ContMDiffAt 𝓘(ℝ,Y) M.model ∞ x y) (v : Vec P) :
    ContDiffAt ℝ ∞ (fun t => proj P (x t) v) y :=
  contDiffAt_pi.mpr fun j =>
    (((contMDiffOn_univ.mp (P.regular v j)).contMDiffAt).comp y hx).contDiffAt

lemma cancel (u : Seam C D T) (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) (v : Vec P) :
    extend Q P (inverse u) x ξ (extend P Q u x ξ v) = proj P x v := by
  erw [extend_eval Q P _ _ _ hn,extend_eval P Q _ _ _ hn]
  let p := direction C x ξ hn
  change P.i x ((u.e p).symm (Q.r x (Q.i x (u.e p (P.r x v))))) = P.i x (P.r x v)
  erw [Q.left,LinearEquiv.symm_apply_apply]

lemma supported (u : Seam C D T) (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) (v : Vec P) :
    proj Q x (extend P Q u x ξ v) = extend P Q u x ξ v := by
  erw [extend_eval P Q _ _ _ hn]
  exact congrArg (Q.i x) (Q.left _ _)

lemma backward (hM : Closed M) (u : Seam C D T) (hu : Nice P Q R u) :
    Nice Q P (flip P Q R) (inverse u) := by
  intro i v j y hy
  let X := E M.dim × E M.dim
  let x : X → M := fun z => backPoint R i z.1
  let A : X → Vec P →L[ℂ] Vec Q :=
    fun t => (localMap P Q R (extend P Q u) i t).toContinuousLinearMap
  let B' : X → Vec Q →L[ℂ] Vec P :=
    fun t => (localMap Q P (flip P Q R) (extend Q P (inverse u)) i t).toContinuousLinearMap
  let K : X → EndV P := fun t => 1 - proj P (x t) + (B' y).comp (A t)
  have op : IsOpen (Zone P Q R i) := (patch R.atlas i).isOpen.prod (isOpen_ne_fun continuous_id continuous_const)
  have hx : ContMDiffAt 𝓘(ℝ,X) M.model ∞ x y :=
    (smoothBack R hM i hy.1).comp y contDiffAt_fst.contMDiffAt
  have ca (w : Vec P) : ContDiffAt ℝ ∞ (fun t => A t w) y :=
    contDiffAt_pi.mpr fun k => (hu i w k).contDiffAt (op.mem_nhds hy)
  have ck : ContDiffAt ℝ ∞ K y := by
    apply assembleAt
    intro w
    exact ((contDiffAt_const (c := w)).sub (projSmooth P hx w)).add
      ((B' y).restrictScalars ℝ |>.contDiff.contDiffAt.comp y (ca w))
  have ky : K y = 1 := by
    ext w : 1
    change w - proj P (x y) w + B' y (A y w) = w
    have e : B' y (A y w) = proj P (x y) w :=
      cancel P Q u _ _ (read_ne (R.center i) (x y) hy.2) w
    rw [e,sub_add_cancel]
  have ci : ContDiffAt ℝ ∞ Ring.inverse (K y) := by
    rw [ky]
    exact contDiffAt_ringInverse ℝ (1 : (EndV P)ˣ)
  let L : EndV P →ₗ[ℝ] (Vec P →L[ℝ] Vec P) :=
    { toFun := fun F => F.restrictScalars ℝ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ch := (L.toContinuousLinearMap.contDiff.contDiffAt.comp y (ci.comp y ck)).clm_apply
    (((B' y).restrictScalars ℝ).contDiff.contDiffAt.comp y (projSmooth Q hx v))
  apply ContDiffAt.contDiffWithinAt
  apply (contDiffAt_pi.mp ch j).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hy, ck.continuousAt.eventually
    (Units.isOpen.eventually_mem (show IsUnit (K y) by rw [ky]; exact isUnit_one))] with t ht hk
  have hn := read_ne (R.center i) (x t) ht.2
  have h1 : proj P (x t) (B' t v) = B' t v := supported Q P (inverse u) _ _ hn v
  have h2 : A t (B' t v) = proj Q (x t) v := cancel Q P (inverse u) _ _ hn v
  have e : K t (B' t v) = B' y (proj Q (x t) v) := by
    change B' t v - proj P (x t) (B' t v) + B' y (A t (B' t v)) = _
    rw [h1,h2,sub_self,zero_add]
  change B' t v j = Ring.inverse (K t) (B' y (proj Q (x t) v)) j
  rw [← e]
  exact congrArg (fun m : EndV P => m (B' t v) j) (Ring.inverse_mul_cancel _ hk).symm

theorem seam : Spec.seam := by
  intro M hM C D T P Q u hu
  obtain ⟨R⟩ := LocalCalculus.frames hM (ambient P) (ambient Q)
  have h := forward P Q R hM u hu
  exact ⟨⟨R,_,bundle P Q R hM u h⟩,
    ⟨flip P Q R,_,bundle Q P _ hM _ (backward P Q R hM u h)⟩⟩

open Classical in
def time (t : ℝ) : I := if h : t ∈ I then ⟨t,h⟩ else 0

lemma time_eq (t : I) : time t = t := by
  unfold time
  rw [dite_eq_left t.prop]

def family (J : PathIso C D T) (t : ℝ) := extend P Q (slice J (time t))

lemma joint (hM : Closed M) (J : PathIso C D T) (hJ : SymbolSpec.SmoothPath C P Q J)
    (i : R.atlas.Index) (v : Vec P) (j : Fin Q.n) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E M.dim × E M.dim =>
      localMap P Q R (family P Q J z.1) i z.2 v j) (I ×ˢ Zone P Q R i) := by
  apply pullRegular C hM (x := fun z => backPoint R i z.2.1) (z := fun z => z.2.2)
    (a := R.center i) (s := Prod.fst) _ _ _ _ _ (fun _ h => h.1) (hJ v j)
  · intro z hz
    have e : time z.1 = ⟨z.1,hz.1⟩ := time_eq ⟨z.1,hz.1⟩
    unfold family
    rw [e]
    exact congrFun (extend_eval P Q (slice J ⟨z.1,hz.1⟩) _ _
      (read_ne (R.center i) _ hz.2.2) v) j
  · intro z hz
    have h : ContDiffAt ℝ ∞ (fun w : ℝ × E M.dim × E M.dim => w.2.1) z :=
      contDiffAt_fst.comp z contDiffAt_snd
    exact (smoothBack R hM i hz.2.1).comp (f := fun w => w.2.1) z h.contMDiffAt
  · exact fun z _ => contDiffAt_snd.comp z contDiffAt_snd
  · exact fun _ hz => (R.domain i _ (back_mem R i hz.2.1)).1.1
  · exact fun _ hz => hz.2.2
  · exact fun _ _ => contDiffAt_fst

lemma frozen (hM : Closed M) (J : PathIso C D T) (hJ : SymbolSpec.SmoothPath C P Q J)
    (t : I) : Nice P Q R (slice J t) := by
  intro i v j
  have h := (joint P Q R hM J hJ i v j).comp
    (f := fun z => ((t : ℝ),z)) (s := Zone P Q R i)
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨t.prop,hz⟩)
  simpa only [Function.comp_def,family,time_eq] using h

theorem path : Spec.path := by
  intro M hM C D T P Q J hJ
  obtain ⟨R⟩ := LocalCalculus.frames hM (ambient P) (ambient Q)
  refine ⟨family P Q J,⟨R,fun t => field P Q R (family P Q J t),?_,?_⟩,?_,?_⟩
  · intro t ht
    exact bundle P Q R hM _ (frozen P Q R hM J hJ (time t))
  · intro i j k
    exact joint P Q R hM J hJ i (Pi.single k 1) j
  · intro t
    rw [family,time_eq]
  · intro t
    exact ⟨flip P Q R,_,bundle Q P _ hM _
      (backward P Q R hM _ (frozen P Q R hM J hJ t))⟩

end IndexGeometry.GEO12.RadialSeams
