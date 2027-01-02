import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImageIndependence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IndexNormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Support
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_9

noncomputable section
open scoped unitInterval
open IndexGeometry.GEO12 Topology
namespace IndexGeometry.TOP05.DirectImageIndependence
open DirectImageSpec IndexNormalSpec ProductSpec ThomIsoSpec GluingSpec Gluing BundleGroup
open Products (space cube)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

theorem product_eq (B B' : Theory) : B.m = B'.m := by
  funext P Q x y
  obtain ⟨a,rfl⟩ : ∃ a : RelativeKSpec.Triple P.sub, RelativeKSpec.mk a = x := Quotient.exists_rep x
  obtain ⟨b,rfl⟩ : ∃ b : RelativeKSpec.Triple Q.sub, RelativeKSpec.mk b = y := Quotient.exists_rep y
  obtain ⟨_,_,d,hd⟩ := B.laws.extension P a
  obtain ⟨_,_,k,hk⟩ := B.laws.extension Q b
  obtain ⟨⟨s⟩,hs⟩ := B.laws.computes P Q a b d k hd hk
  exact (hs s).trans ((B'.laws.computes P Q a b d k hd hk).2 s).symm

theorem canonicalPull (B : Theory) : B.r = ProductOperator.pullback := by
  funext P Q f h y
  obtain ⟨b,rfl⟩ : ∃ b : RelativeKSpec.Triple Q.sub, RelativeKSpec.mk b = y := Quotient.exists_rep y
  exact (B.laws.pull P Q f h b _).mpr ((Products.concreteLaws.pull P Q f h b _).mp rfl)

theorem canonicalCompare (B : Theory) : B.e = Products.compareK := by
  funext P n
  obtain ⟨_,d,p,hd,hd',hp,hp'⟩ := B.graded.comparison P n
  obtain ⟨_,e,q,he,he',hq,hq'⟩ := Products.comparison P n
  have de : d = e := by
    ext x
    rcases (Products.spaceModel (cube P n)).onto x with rfl|⟨⟨v,y⟩,rfl⟩
    · exact hd.trans he.symm
    exact (hd' v y).trans (he' v y).symm
  subst e
  let : CompactSpace (space (cube P n)) := compactPair (cube P n).closed
  let : T2Space (space (cube P n)) := hausdorffPair (cube P n).closed
  let := d.compactSpace
  let := d.t2Space
  have pq : p = q := (BundleGroup.pull (⟨d,d.continuous⟩ :
    C(space (cube P n),BundleKSpec.suspended n (space P)))).unique hp hq
  subst q
  apply Equiv.ext
  intro x
  obtain ⟨a,ha⟩ : ∃ a : RelativeKSpec.Triple (cube P n).sub,
    RelativeKSpec.mk a = Products.compareK P n x := Quotient.exists_rep _
  exact ((hp' x a).mpr ((hq' x a).mp ha.symm)).trans ha

variable {M : Manifold} {n : ℕ} {i : M → V n} {C D : TM M → EndV n}
  {g : RiemannianMetric M} [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)]
  {T : Tube i C} {f : Kc (Cot M g) →+ Kc (Ambient n)}

theorem changeTheory {B : Theory} (B' : Theory) {h : RiemannianMetric M}
    (hf : Computes B g h T f) : Computes B' g h T f := by
  obtain ⟨d,b,a,hd,hb,ha,hf⟩ := hf
  refine ⟨d,b,a,hd,hb,ha,?_⟩
  rw [canonicalCompare B', canonicalPull B', ← canonicalCompare B, ← canonicalPull B, ← product_eq B B']
  exact hf

section
open scoped Manifold ContDiff
open IndexNormal (E chartTM smoothLift smoothCLM)
open Bundle Filter

def musical (k : RiemannianMetric M) (x : M) : Tangent M x ≃ₗ[ℝ] Cotangent M x :=
  LinearEquiv.ofBijective (k.g x) (by
    have inj : Function.Injective (k.g x) := by
      refine (injective_iff_map_eq_zero _).mpr fun v hv => by_contra fun h => ?_
      exact (k.positive x v h).ne' (by rw [hv]; rfl)
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp inj⟩)

def convertMetric (k l : RiemannianMetric M) (z : TM M) : TM M :=
  ⟨z.1,(musical l z.1).symm (musical k z.1 z.2)⟩

lemma convert_back (k l : RiemannianMetric M) (z : TM M) :
    convertMetric l k (convertMetric k l z) = z := by
  simp [convertMetric]

abbrev DualE (M : Manifold) := E M →L[ℝ] ℝ

def matrixAt (k : RiemannianMetric M) (x y : M) : E M →L[ℝ] DualE M :=
  let s := ((chartTM x).symmL ℝ y).toLinearMap
  (LinearMap.toContinuousLinearMap.toLinearMap.comp ((k.g y).compl₁₂ s s)).toContinuousLinearMap

lemma matrix_cont (k : RiemannianMetric M) (x y : M) (hy : y ∈ (chartTM x).baseSet) :
    ContinuousAt (matrixAt k x) y := by
  have sectionSmooth (w : E M) :
      VectorFieldOn M (chartTM x).baseSet (fun z => (chartTM x).symmL ℝ z w) :=
    fun z hz => ((smoothLift x z hz w).comp z
      (contMDiffAt_id.prodMk contMDiffAt_const)).contMDiffWithinAt
  suffices h : ContMDiffAt M.model 𝓘(ℝ, E M →L[ℝ] DualE M) ∞ (matrixAt k x) y from h.continuousAt
  apply smoothCLM
  intro v
  apply smoothCLM
  intro w
  exact (k.smooth _ (chartTM x).open_baseSet _ _ (sectionSmooth v) (sectionSmooth w)).contMDiffAt
    ((chartTM x).open_baseSet.mem_nhds hy)

lemma matrix_inv (k : RiemannianMetric M) (x y : M) (hy : y ∈ (chartTM x).baseSet) :
    (matrixAt k x y).IsInvertible := by
  let A := matrixAt k x y
  let s := (chartTM x).symmL ℝ y
  have inj : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hz : s v = 0 := by
      by_contra h
      exact (k.positive y _ h).ne' (show A v v = 0 by rw [hv]; rfl)
    have eq := congrArg ((chartTM x).continuousLinearMapAt ℝ y) hz
    simpa only [s,Trivialization.continuousLinearMapAt_symmL _ hy,map_zero] using eq
  have dim : Module.finrank ℝ (E M) = Module.finrank ℝ (DualE M) := by
    let e : (E M →ₗ[ℝ] ℝ) ≃ₗ[ℝ] DualE M := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq]
    simp
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv,rfl⟩

def Varies (k : I → RiemannianMetric M) : Prop :=
  ∀ x y, y ∈ (chartTM x).baseSet → ∀ t,
    ContinuousAt (fun p : I × M => matrixAt (k p.1) x p.2) (t,y)

lemma varies_const (k : RiemannianMetric M) : Varies (fun _ => k) :=
  fun x y hy t => (matrix_cont k x y hy).comp_of_eq (show ContinuousAt Prod.snd (t,y) from continuousAt_snd) rfl

lemma blend {X U W : Type} [TopologicalSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {x : X} {a : X → ℝ}
    {A B : X → U →L[ℝ] W} (ha : ContinuousAt a x) (hA : ContinuousAt A x) (hB : ContinuousAt B x) :
    ContinuousAt (fun p => (1 - a p) • A p + a p • B p) x :=
  ((continuousAt_const.sub ha).smul hA).add (ha.smul hB)
lemma varies_path (g h : RiemannianMetric M) : Varies (IndexNormal.path g h) := by
  intro x y hy t
  have e : (fun p : I × M => matrixAt (IndexNormal.path g h p.1) x p.2) =
      fun p => (1 - p.1.val) • matrixAt g x p.2 + p.1.val • matrixAt h x p.2 := by
    funext p
    ext v w
    rfl
  rw [e]
  have c : ContinuousAt (fun p : I × M => p.1.val) (t,y) := by fun_prop
  have A := (matrix_cont g x y hy).comp_of_eq (show ContinuousAt Prod.snd (t,y) from continuousAt_snd) rfl
  have B := (matrix_cont h x y hy).comp_of_eq (show ContinuousAt Prod.snd (t,y) from continuousAt_snd) rfl
  exact blend c A B

lemma convert_cont {k l : I → RiemannianMetric M} (hk : Varies k) (hl : Varies l) :
    Continuous (fun p : TM M × I => convertMetric (k p.2) (l p.2) p.1) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨z,t⟩
  let x := z.1
  let e := chartTM x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let b := fun p : TM M × I => p.1.1
  have cb : Continuous b := (FiberBundle.continuous_proj (E M) (TangentSpace M.model)).comp continuous_fst
  have ct : ContinuousAt (fun p : TM M × I => (p.2,b p)) (z,t) :=
    (continuous_snd.prodMk cb).continuousAt
  have ck := (hk x x hx t).comp_of_eq ct rfl
  have cl := ((matrix_inv (l t) x x hx).contDiffAt_map_inverse (n := ∞)).continuousAt.comp_of_eq
    ((hl x x hx t).comp_of_eq ct rfl) rfl
  have ce : ContinuousAt (fun p : TM M × I => (e p.1).2) (z,t) :=
    (e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr (show z.1 ∈ e.baseSet from hx))).snd.comp_of_eq (show ContinuousAt Prod.fst (z,t) from continuousAt_fst) rfl
  let v := fun p : TM M × I =>
    (matrixAt (l p.2) x (b p)).inverse (matrixAt (k p.2) x (b p) (e p.1).2)
  have cv : ContinuousAt v (z,t) := cl.clm_apply (ck.clm_apply ce)
  have h := (e.toOpenPartialHomeomorph.continuousAt_symm
    (e.mem_target.mpr (show (b (z,t),v (z,t)).1 ∈ e.baseSet from hx))).comp_of_eq
    (cb.continuousAt.prodMk cv) rfl
  apply h.congr_of_eventuallyEq
  filter_upwards [cb.continuousAt.eventually (e.open_baseSet.eventually_mem hx)] with p hp
  have eq : v p = e.continuousLinearMapAt ℝ (b p) (convertMetric (k p.2) (l p.2) p.1).2 := by
    apply (matrix_inv (l p.2) x (b p) hp).inverse_apply_eq.mpr
    ext w
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp p.1.2]
    symm
    change musical (l p.2) (b p) (e.symmL ℝ (b p) (e.continuousLinearMapAt ℝ (b p)
      ((musical (l p.2) (b p)).symm (musical (k p.2) (b p) p.1.2)))) (e.symmL ℝ (b p) w) =
      musical (k p.2) (b p) (e.symmL ℝ (b p) (e.continuousLinearMapAt ℝ (b p) p.1.2)) (e.symmL ℝ (b p) w)
    rw [e.symmL_continuousLinearMapAt hp,e.symmL_continuousLinearMapAt hp,LinearEquiv.apply_symm_apply]
  change _ = e.toOpenPartialHomeomorph.symm (b p,v p)
  rw [eq,← e.mk_symm hp,← e.symmL_apply (R := ℝ) hp,e.symmL_continuousLinearMapAt hp]
  rfl
end
open scoped OnePoint

section
variable {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]

/-- A continuous family of open embeddings induces a homotopy of collapse maps. -/
lemma cylinderCollapse {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (j : I → Y → Z) (hj : IsOpenEmbedding (fun p : Y × I => (j p.2 p.1,p.2))) :
    ∃ c : C(Z × I,OnePoint Y), (∀ t y, c (j t y,t) = ↑y) ∧
      ∀ t z, z ∉ Set.range (j t) → c (z,t) = ∞ := by
  obtain ⟨c,hc,ho⟩ := Support.collapseOpen _ hj
  have h : Continuous (OnePoint.map (Prod.fst : Y × I → Y)) := by
    apply OnePoint.continuous_map continuous_fst
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp isProperMap_fst_of_compactSpace).2
  refine ⟨⟨_,h.comp c.continuous⟩,fun t y => congrArg (OnePoint.map Prod.fst) (hc (y,t)),?_⟩
  intro t z hz
  apply congrArg (OnePoint.map Prod.fst) (ho (z,t) ?_)
  rintro ⟨⟨y,s⟩,he⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact hz ⟨y,rfl⟩

lemma readsPath (P : Pair.{0}) (j : Y → P.space) (b : Kc Y ≃+ KU P 0)
    (hb : Reads P j b) (F : I → Y ≃ₜ Y) (h0 : ∀ y, F 0 y = y)
    (hc : Continuous (fun p : Y × I => F p.2 p.1))
    (hi : Continuous (fun p : Y × I => (F p.2).symm p.1)) :
    Reads P (j ∘ (F 1).symm) b := by
  obtain ⟨d,p,hd,hj,hp,hb⟩ := hb
  let e : Y × I ≃ₜ Y × I := {
    toFun := fun q => ((F q.2).symm q.1,q.2)
    invFun := fun q => (F q.2 q.1,q.2)
    left_inv := by intro q; simp
    right_inv := by intro q; simp
    continuous_toFun := hi.prodMk continuous_snd
    continuous_invFun := hc.prodMk continuous_snd }
  obtain ⟨c,cc,co⟩ := cylinderCollapse (fun t y => (↑((F t).symm y) : OnePoint Y))
    ((OnePoint.isOpenEmbedding_coe.prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding)
  have top (t : I) : c (∞,t) = ∞ := co t _ (by simp)
  have val (t : I) (y : Y) : c (↑y,t) = ↑(F t y) := by simpa using cc t (F t y)
  let H : C(space P × I,OnePoint Y) :=
    ⟨fun q => c (d q.1,q.2),c.continuous.comp ((d.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have eq0 (x) : H (x,0) = d x := by
    change c (d x,0) = d x
    generalize d x = u
    induction u using OnePoint.rec with
    | infty => exact top 0
    | coe y => rw [val,h0]
  let E1 := (F 1).onePointCongr
  have eq1 (x) : H (x,1) = E1 (d x) := by
    change c (d x,1) = E1 (d x)
    generalize d x = u
    induction u using OnePoint.rec with
    | infty => exact top 1
    | coe y => exact val 1 y
  let := compactPair P.closed
  let := hausdorffPair P.closed
  let D := d.trans E1
  refine ⟨D,p,?_,?_,?_,hb⟩
  · change E1 (d _) = _
    rw [hd]
    rfl
  · intro y
    change E1 (d (collapse _ _ (j ((F 1).symm y)))) = _
    rw [hj]
    exact congrArg ((↑) : Y → OnePoint Y) ((F 1).apply_symm_apply y)
  · intro A
    have h := BundleGroup.ends A H
    rw [show (⟨fun x => H (x,0),H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(space P,OnePoint Y)) =
      ⟨d,d.continuous⟩ from ContinuousMap.ext eq0,
      show (⟨fun x => H (x,1),H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(space P,OnePoint Y)) =
      ⟨D,D.continuous⟩ from ContinuousMap.ext eq1] at h
    exact (hp A).trans h
end

theorem changeMetric {B : Theory} (h : RiemannianMetric M)
    (hf : Computes B g g T f) : Computes B g h T f := by
  obtain ⟨d,b,a,hd,hb,ha,hf⟩ := hf
  let k := IndexNormal.path g h
  have c := convert_cont (varies_path g h) (varies_const g)
  have c' := convert_cont (varies_const g) (varies_path g h)
  let u : I → TM M ≃ₜ TM M := fun t => {
    toFun := convertMetric (k t) g
    invFun := convertMetric g (k t)
    left_inv := convert_back _ _
    right_inv := convert_back _ _
    continuous_toFun := c.comp (continuous_id.prodMk (continuous_const (y := t)))
    continuous_invFun := c'.comp (continuous_id.prodMk (continuous_const (y := t))) }
  let F := fun t => (d.symm.trans (u t)).trans d
  have zero (y) : F 0 y = y := by
    change d (convertMetric (k 0) g (d.symm y)) = y
    have k0 : k 0 = g := by cases g; simp [k,IndexNormal.path]
    simp [k0,convertMetric]
    exact d.apply_symm_apply y
  have cf : Continuous (fun p : Cot M g × I => F p.2 p.1) :=
    d.continuous.comp (c.comp ((d.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  have ci : Continuous (fun p : Cot M g × I => (F p.2).symm p.1) :=
    d.continuous.comp (c'.comp ((d.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  refine ⟨d.trans (F 1),b,a,?_,readsPath T.P _ b hb F zero cf ci,ha,hf⟩
  intro z
  change d (convertMetric (k 1) g (d.symm (d z))) = _
  have k1 : k 1 = h := by cases h; simp [k,IndexNormal.path]
  rw [d.symm_apply_apply,k1,hd]
  change (⟨z.1,musical g z.1 ((musical g z.1).symm (musical h z.1 z.2))⟩ : Cot M g) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Each derivative identifies its disk fiber with the same doubled normal quotient. -/
def normalCoordinates (T : Tube i C) (z : TM M) :
    T.E.Fiber (T.j z) ≃ₗ[ℝ] DoubleNormal i z :=
  LinearEquiv.ofBijective {
    toFun := fun v => shear i C z (T.L z v)
    map_add' := by
      intro v w
      simp only [shear,map_add,Prod.fst_add,Prod.snd_add,add_sub_add_comm,Prod.mk_add_mk]
    map_smul' := by
      intro r v
      simp only [shear,map_smul,Prod.smul_fst,Prod.smul_snd,← smul_sub, RingHom.id_apply]
      rfl } (T.normal z)

def normalChange (T : Tube i C) (U : Tube i D) (z : TM M) :
    T.E.Fiber (T.j z) ≃ₗ[ℂ] U.E.Fiber (U.j z) := by
  let a := normalCoordinates T z
  let b := normalCoordinates U z
  let l := a.trans b.symm
  have eq (v) : b (l v) = a v := b.apply_symm_apply _
  have comm (v) : l (Complex.I • v) = Complex.I • l v := by
    apply b.injective
    rw [eq,show b (Complex.I • l v) = rot (b (l v)) from U.complex z _,eq]
    exact T.complex z _
  refine { l.toAddEquiv with map_smul' := ?_ }
  intro r v
  change l (r • v) = r • l v
  rw [← Complex.re_add_im r,add_smul,add_smul,mul_smul,mul_smul,
    Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,
    map_add,map_smul,map_smul,comm]

lemma normalChange_spec (T : Tube i C) (U : Tube i D) (z : TM M) (v) :
    shear i D z (U.L z (normalChange T U z v)) = shear i C z (T.L z v) :=
  (normalCoordinates U z).apply_symm_apply (normalCoordinates T z v)

section
variable {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]

theorem extensionPath (P : Pair.{0}) (k : I → Inside P → Z)
    (hk : IsOpenEmbedding (fun p : Inside P × I => (k p.2 p.1,p.2)))
    {a b : KU P 0 →+ Kc Z} (ha : ExtendsByZero P (k 0) a) (hb : ExtendsByZero P (k 1) b) :
    a = b := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  have hj : IsOpenEmbedding (Subtype.val : Inside P → P.space) :=
    P.closed.isOpen_compl.isOpenEmbedding_subtypeVal
  let : LocallyCompactSpace (Inside P) := hj.locallyCompactSpace
  obtain ⟨d,hd,hv⟩ := Support.pairHomeo P.closed _ hj
    (by ext x; exact ⟨fun ⟨u,hu⟩ => hu ▸ u.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩)
  obtain ⟨c,onK,offK⟩ := cylinderCollapse
    (fun t u => (↑(k t u) : OnePoint Z))
    ((OnePoint.isOpenEmbedding_coe.prodMap IsOpenEmbedding.id).comp hk)
  let H : C(OnePoint Z × I,space P) := ⟨_,d.symm.continuous.comp c.continuous⟩
  have eq (t : I) (q : C(OnePoint Z,space P))
      (onQ : ∀ u, q ↑(k t u) = collapse P.sub P.closed u.val)
      (offQ : ∀ z, z ∉ Set.range (fun u => (↑(k t u) : OnePoint Z)) → q z = (space P).point) :
      q = H.comp (RelativeKSpec.endpoint _ t) := by
    ext z
    change q z = d.symm (c (z,t))
    apply d.eq_symm_apply.mpr
    by_cases h : z ∈ Set.range (fun u => (↑(k t u) : OnePoint Z))
    · obtain ⟨u,rfl⟩ := h
      rw [onQ,hv,onK]
    rw [offQ z h,hd,offK t z h]
  obtain ⟨q,p,hq,ho,hp,ha⟩ := ha
  obtain ⟨q',p',hq',ho',hp',hb⟩ := hb
  have ep : p = p' := by
    apply (BundleGroup.pull q).unique hp
    intro A
    rw [hp',eq 0 q hq ho,eq 1 q' hq' ho']
    exact (BundleGroup.ends A H).symm
  apply AddMonoidHom.ext
  intro x
  exact Subtype.ext ((ha x).trans ((DFunLike.congr_fun ep _).trans (hb x).symm))
end

def TubeComparison : Prop :=
  ∀ {M : Manifold} (g : RiemannianMetric M)
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)], Closed M →
    ∀ {n : ℕ} (i : M → V n), Embedded i →
    ∀ C D, Splitting i C → Splitting i D →
    ∀ (T : Tube i C) (U : Tube i D), DiskBase T →
    ∀ (B : Theory) f, Computes B g g T f → Computes B g g U f

theorem ofTubeComparison (hc : TubeComparison) : DirectImageIndependenceSpec.result := by
  intro M g _ _ hm n i hi C D hC hD T U ht B B' h f hf
  exact changeMetric h (changeTheory B' (hc g hm i hi C D hC hD T U ht B f hf))


/-- Radial compression with parameter zero equal to the identity. -/
lemma radialOpen {X : Type} [TopologicalSpace X] (s : ℝ → X → X) (r : X → ℝ)
    (cs : Continuous (Function.uncurry s)) (cr : Continuous r) (hr : ∀ x, 0 ≤ r x)
    (rs : ∀ a, 0 < a → ∀ x, r (s a x) = a * r x)
    (ss : ∀ a b, a*b = 1 → ∀ x, s a (s b x) = x) :
    IsOpenEmbedding (fun p : X × I => (s (1 + p.2.val * r p.1)⁻¹ p.1,p.2)) := by
  let m := fun p : X × I => p.2.val * r p.1
  have cm : Continuous m := (continuous_subtype_val.comp continuous_snd).mul (cr.comp continuous_fst)
  have ms (a) (ha : 0 < a) (p : X × I) : m (s a p.1,p.2) = a * m p := by
    unfold m
    rw [rs a ha,mul_left_comm]
  let U := {p | m p < 1}
  have ho : IsOpen U := isOpen_lt cm continuous_const
  let A := fun p => 1 + m p
  let B := fun p : U => 1 - m p.val
  have ha (p) : 0 < A p := add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.2.property.1 (hr p.1))
  have hb (p : U) : 0 < B p := sub_pos.mpr p.property
  let f : X × I → U := fun p => ⟨(s (A p)⁻¹ p.1,p.2),by
    change m (s (A p)⁻¹ p.1,p.2) < 1
    rw [ms _ (inv_pos.mpr (ha p)),inv_mul_lt_iff₀ (ha p),mul_one]
    exact lt_add_of_pos_left _ one_pos⟩
  let k := fun p : U => (s (B p)⁻¹ p.val.1,p.val.2)
  have cf : Continuous f :=
    ((cs.comp (((continuous_const.add cm).inv₀ (fun p => (ha p).ne')).prodMk
      continuous_fst)).prodMk continuous_snd).subtype_mk _
  have ck : Continuous k :=
    (cs.comp (((continuous_const.sub (cm.comp continuous_subtype_val)).inv₀
      (fun p => (hb p).ne')).prodMk continuous_subtype_val.fst)).prodMk continuous_subtype_val.snd
  have l (p) : k (f p) = p := by
    have e : B (f p) = (A p)⁻¹ := by
      change 1 - m (s (A p)⁻¹ p.1,p.2) = _
      rw [ms _ (inv_pos.mpr (ha p))]
      have h := inv_mul_cancel₀ (ha p).ne'
      unfold A at *
      rw [mul_add,mul_one] at h
      linarith
    exact Prod.ext (ss (B (f p))⁻¹ (A p)⁻¹ (by rw [e,inv_inv,mul_inv_cancel₀ (ha p).ne']) p.1) rfl
  have u (p : U) : f (k p) = p := by
    have e : A (k p) = (B p)⁻¹ := by
      change 1 + m (s (B p)⁻¹ p.val.1,p.val.2) = _
      rw [ms _ (inv_pos.mpr (hb p))]
      have h := inv_mul_cancel₀ (hb p).ne'
      unfold B at *
      rw [mul_sub,mul_one] at h
      linarith
    exact Subtype.ext (Prod.ext (ss (A (k p))⁻¹ (B p)⁻¹ (by rw [e,inv_inv,mul_inv_cancel₀ (hb p).ne']) p.val.1) rfl)
  let d : X × I ≃ₜ U := ⟨⟨f,k,l,u⟩,cf,ck⟩
  exact ho.isOpenEmbedding_subtypeVal.comp d.isOpenEmbedding

def compress (i : M → V n) (t : I) (z : TM M) : TM M :=
  ⟨z.1,(1 + t.val * ‖(di i z).2‖)⁻¹ • z.2⟩

lemma compress_open (hc : Closed M) (hi : Embedded i) :
    IsOpenEmbedding (fun p : TM M × I => (compress i p.2 p.1,p.2)) := by
  let s := fun a : ℝ => fun z : TM M => (⟨z.1,a • z.2⟩ : TM M)
  have h := (IndexNormal.closedEmbedding hc hi).isEmbedding.isInducing
  have c := h.continuous
  refine radialOpen s (fun z => ‖(di i z).2‖) ?_ c.snd.norm (fun _ => norm_nonneg _) ?_ ?_
  · apply h.continuous_iff.mpr
    apply ((c.fst.comp continuous_snd).prodMk (continuous_fst.smul (c.snd.comp continuous_snd))).congr
    intro p
    exact Prod.ext rfl (map_smul (D i p.2.1) p.1 p.2.2).symm
  · intro a ha z
    change ‖D i z.1 (a • z.2)‖ = _
    rw [map_smul,norm_smul,Real.norm_of_nonneg ha.le]
    rfl
  · rintro a b hab ⟨x,v⟩
    simp [s,smul_smul,hab]

/-- A representative of the input pullback supported on the induced tangent disk.
This uses only the chosen interior parametrization of the compact pair. -/
theorem localReads (hc : Closed M) (hi : Embedded i)
    (d : TM M ≃ₜ Cot M g) (b : Kc (Cot M g) ≃+ KU T.P 0)
    (hb : Reads T.P (T.j ∘ d.symm) b) :
    ∃ (c : C(space T.P,OnePoint (Cot M g)))
      (p : BundleKSpec.K0 (OnePoint (Cot M g)) →+ BundleKSpec.K0 (space T.P)),
      c (space T.P).point = ∞ ∧
      (∀ z, c (collapse T.P.sub T.P.closed (T.j (compress i 1 z))) = ↑(d z)) ∧
      (∀ z, 1 ≤ ‖(di i z).2‖ → c (collapse T.P.sub T.P.closed (T.j z)) = ∞) ∧
      BundleGroup.Pulls c p ∧ ∀ x, (b x).val = p x.val := by
  obtain ⟨e,p,he,hj,hp,hb⟩ := hb
  let := compactPair T.P.closed
  let := hausdorffPair T.P.closed
  let j := fun t : I => fun y : Cot M g => (↑(d (compress i t (d.symm y))) : OnePoint (Cot M g))
  have oj : IsOpenEmbedding (fun q : Cot M g × I => (j q.2 q.1,q.2)) :=
    ((OnePoint.isOpenEmbedding_coe.comp d.isOpenEmbedding).prodMap IsOpenEmbedding.id).comp
      ((compress_open hc hi).comp (d.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  obtain ⟨c,onJ,offJ⟩ := cylinderCollapse j oj
  let H : C(space T.P × I,OnePoint (Cot M g)) :=
    ⟨fun q => c (e q.1,q.2),c.continuous.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have top (t : I) : c (∞,t) = ∞ := offJ t _ (by simp [j])
  have z0 (y) : c (y,0) = y := by
    induction y using OnePoint.rec with
    | infty => exact top 0
    | coe y =>
      have eq : compress i 0 (d.symm y) = d.symm y := by
        generalize d.symm y = z
        cases z
        simp [compress]
      simpa only [j,eq,d.apply_symm_apply] using onJ 0 y
  have read (z) : e (collapse T.P.sub T.P.closed (T.j z)) = ↑(d z) := by
    simpa only [Function.comp_apply,d.symm_apply_apply] using hj (d z)
  refine ⟨H.comp (RelativeKSpec.endpoint _ 1),p,?_,?_,?_,?_,hb⟩
  · change c (e (space T.P).point,1) = _
    rw [he,top]
  · intro z
    change c (e (collapse T.P.sub T.P.closed (T.j (compress i 1 z))),1) = _
    rw [read]
    simpa only [j,d.symm_apply_apply] using onJ 1 (d z)
  · intro z hz
    change c (e (collapse T.P.sub T.P.closed (T.j z)),1) = _
    rw [read]
    apply offJ
    rintro ⟨y,hy⟩
    have eq : compress i 1 (d.symm y) = z := d.injective (OnePoint.coe_injective hy)
    rw [← eq] at hz
    let v := d.symm y
    have h : 0 < 1 + ‖D i v.1 v.2‖ := by positivity
    change 1 ≤ ‖D i v.1 ((1 + (1 : I).val * ‖D i v.1 v.2‖)⁻¹ • v.2)‖ at hz
    rw [show (1 : I).val = 1 from rfl,one_mul,map_smul,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr h).le,le_inv_mul_iff₀ h,mul_one] at hz
    linarith
  · intro A
    have h := BundleGroup.ends A H
    have eq : (⟨fun x => H (x,0),H.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
        C(space T.P,OnePoint (Cot M g))) = ⟨e,e.continuous⟩ := ContinuousMap.ext fun x => z0 (e x)
    rw [eq] at h
    exact (hp A).trans h

lemma disk_compact (hT : DiskBase T) :
    IsCompact {z : TM M | ‖(di i z).2‖ ≤ 1} := by
  obtain ⟨d,_⟩ := hT
  exact isCompact_iff_compactSpace.mpr d.compactSpace


open JointGeometry.Spectra.Specs

lemma pullZero (B : Theory) (P Q : Pair.{0}) (u : C(P.space,Q.space))
    (h : Set.MapsTo u P.sub Q.sub) (v : BasedMap (space P) (space Q))
    (hv : ∀ x, v (collapse P.sub P.closed x) = collapse Q.sub Q.closed (u x))
    (p : BundleKSpec.K0 (space Q) →+ BundleKSpec.K0 (space P))
    (hp : BundleGroup.Pulls v.hom p) (x : KU Q 0) :
    (Products.pull B.e B.r P Q 0 u h x).val = p x.val := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  let := compactPair Q.closed
  let := hausdorffPair Q.closed
  have ep := (BundleGroup.pull v.hom).unique (Products.pb_of _) hp
  rw [canonicalCompare B, canonicalPull B, ← PeriodicTheory.quotient_pull P Q u h v hv]
  exact DFunLike.congr_fun ep x.val


/-- If a map of pairs identifies the smaller chart on its interior, pulling
back its class and extending along the larger chart gives the same result. -/
theorem extendPull {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
    (B : Theory) (P Q : Pair.{0}) (u : C(P.space,Q.space)) (h : Set.MapsTo u P.sub Q.sub)
    (k : Inside P → Z) (j : Inside Q → Z)
    (matchOn : ∀ (x : Inside P) (y : Inside Q), u x.val = y.val ↔ k x = j y)
    (cover : Set.range j ⊆ Set.range k)
    {a : KU P 0 →+ Kc Z} {b : KU Q 0 →+ Kc Z}
    (ha : ExtendsByZero P k a) (hb : ExtendsByZero Q j b) (x : KU Q 0) :
    a (Products.pull B.e B.r P Q 0 u h x) = b x := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  let := compactPair Q.closed
  let := hausdorffPair Q.closed
  obtain ⟨l,hl,lt⟩ := (Products.spaceModel P).lift ((collapse Q.sub Q.closed).comp u)
    (space Q).point (fun x hx => collapse_on Q.closed ⟨_,h hx⟩)
  obtain ⟨c,p,hc,oc,hp,ha⟩ := ha
  obtain ⟨d,q,hd,od,hq,hb⟩ := hb
  have eq : l.comp c = d := by
    apply ContinuousMap.ext
    intro z
    change l (c z) = d z
    by_cases hx : z ∈ Set.range (fun y => (↑(k y) : OnePoint Z))
    · obtain ⟨y,rfl⟩ := hx
      rw [hc,hl,ContinuousMap.comp_apply]
      by_cases hy : u y.val ∈ Q.sub
      · rw [collapse_on Q.closed ⟨_,hy⟩]
        symm
        apply od
        rintro ⟨w,hw⟩
        exact w.property (((matchOn y w).mpr (OnePoint.coe_injective hw).symm) ▸ hy)
      let w : Inside Q := ⟨_,hy⟩
      change collapse Q.sub Q.closed (u y.val) = d ↑(k y)
      rw [(matchOn y w).mp rfl,hd]
    rw [oc z hx,lt]
    symm
    apply od
    rintro ⟨y,rfl⟩
    obtain ⟨w,hw⟩ := cover (Set.mem_range_self y)
    exact hx ⟨w,congrArg ((↑) : Z → OnePoint Z) hw⟩
  obtain ⟨r,hr,_⟩ := BundleGroup.pull l
  have he := composition c l p r hp hr
  rw [eq] at he
  have ep := (BundleGroup.pull d).unique he hq
  apply Subtype.ext
  rw [ha,hb,pullZero B P Q u h ⟨l,lt⟩ hl r hr]
  exact DFunLike.congr_fun ep x.val

section
variable {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]

lemma extensionExists (P : Pair.{0}) (k : Inside P → Y) (hk : IsOpenEmbedding k) :
    ∃ a, ExtendsByZero P k a := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  have hj : IsOpenEmbedding (Subtype.val : Inside P → P.space) :=
    P.closed.isOpen_compl.isOpenEmbedding_subtypeVal
  let : LocallyCompactSpace (Inside P) := hj.locallyCompactSpace
  obtain ⟨d,hd,hv⟩ := Support.pairHomeo P.closed _ hj
    (by ext x; exact ⟨fun ⟨u,hu⟩ => hu ▸ u.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩)
  obtain ⟨c,hc,ho⟩ := Support.collapseOpen _ (OnePoint.isOpenEmbedding_coe.comp hk)
  let q : C(OnePoint Y,space P) := ⟨_,d.symm.continuous.comp c.continuous⟩
  have off (y : OnePoint Y) (hy : y ∉ Set.range (fun u => (↑(k u) : OnePoint Y))) :
      q y = (space P).point := d.symm_apply_eq.mpr ((ho y hy).trans hd.symm)
  obtain ⟨p,hp,_⟩ := BundleGroup.pull q
  exact ⟨Support.restrict q p hp _ _ (off ∞ (by simp)),q,p,
    fun u => d.symm_apply_eq.mpr ((hc u).trans (hv u).symm),off,hp,fun _ => rfl⟩

lemma readsExists (P : Pair.{0}) (j : Y → P.space) (hj : IsOpenEmbedding j)
    (r : Set.range j = P.subᶜ) : ∃ b, Reads P j b := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  obtain ⟨d,a,b⟩ := Support.pairHomeo P.closed j hj r
  let u : C(space P,OnePoint Y) := ⟨d,d.continuous⟩
  let v : C(OnePoint Y,space P) := ⟨d.symm,d.symm.continuous⟩
  obtain ⟨p,hp,_⟩ := BundleGroup.pull u
  obtain ⟨q,hq,_⟩ := BundleGroup.pull v
  let e : Kc Y ≃+ KU P 0 :=
    { toFun := Support.restrict u p hp _ _ a
      invFun := Support.restrict v q hq _ _ (d.symm_apply_eq.mpr a.symm)
      left_inv := fun z => Subtype.ext (Support.roundtrip v u q p hq hp d.apply_symm_apply z.val)
      right_inv := fun z => Subtype.ext (Support.roundtrip u v p q hp hq d.symm_apply_apply z.val)
      map_add' := fun z w => Subtype.ext (map_add p z.val w.val) }
  exact ⟨e,d,p,a,b,hp,fun _ => rfl⟩

lemma pullReads (B : Theory) (P Q : Pair.{0}) (u : C(P.space,Q.space))
    (h : Set.MapsTo u P.sub Q.sub) (c : C(space P,OnePoint Y)) (d : C(space Q,OnePoint Y))
    (hc : c (space P).point = ∞) (hd : d (space Q).point = ∞)
    (eq : ∀ x, c (collapse P.sub P.closed x) = d (collapse Q.sub Q.closed (u x)))
    (p : BundleKSpec.K0 (OnePoint Y) →+ BundleKSpec.K0 (space P))
    (q : BundleKSpec.K0 (OnePoint Y) →+ BundleKSpec.K0 (space Q))
    (hp : BundleGroup.Pulls c p) (hq : BundleGroup.Pulls d q)
    (x : Kc Y) (a : KU P 0) (b : KU Q 0) (ha : a.val = p x.val) (hb : b.val = q x.val) :
    Products.pull B.e B.r P Q 0 u h b = a := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  let := compactPair Q.closed
  let := hausdorffPair Q.closed
  obtain ⟨l,hl,lt⟩ := (Products.spaceModel P).lift ((collapse Q.sub Q.closed).comp u)
    (space Q).point (fun x hx => collapse_on Q.closed ⟨_,h hx⟩)
  obtain ⟨r,hr,_⟩ := BundleGroup.pull l
  have he := composition l d r q hr hq
  have e : d.comp l = c := by
    apply ContinuousMap.ext
    intro z
    change d (l z) = c z
    rcases (Products.spaceModel P).onto z with rfl|⟨t,rfl⟩
    · rw [lt,hd,hc]
    rw [hl,eq]
    rfl
  rw [e] at he
  apply Subtype.ext
  rw [pullZero B P Q u h ⟨l,lt⟩ hl r hr,hb,ha]
  exact DFunLike.congr_fun ((BundleGroup.pull c).unique he hp) x.val
end

open KoszulSpec Thom

def cut (P : Pair.{0}) (S : Set P.space) (o : IsOpen S) : Pair.{0} :=
  ⟨P.space,Sᶜ,o.isClosed_compl⟩

def recut {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {k : E.Metric} (A : Data P E k)
    {S : Set P.space} (o : IsOpen S) : Data (cut P S o) E k :=
  ⟨A.compact,A.haus,A.closed,A.model⟩

section
variable {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {k : E.Metric} (A : Data P E k)
    {S : Set P.space} (o : IsOpen S) (s : S ⊆ P.subᶜ)

def includeCut (s : S ⊆ P.subᶜ) : Inside (relative (recut A o)) → Inside (relative A) :=
  fun x => ⟨x.val,by
    rintro (h|h)
    · exact x.property (Or.inl h)
    exact x.property (Or.inr (show base E k x.val ∉ S from fun u => s u h))⟩

lemma includeCut_open (s : S ⊆ P.subᶜ) : IsOpenEmbedding (includeCut A o s) :=
  IsOpenEmbedding.of_comp _ (show IsOpenEmbedding (Subtype.val : Inside (relative A) →
    (relative A).space) from (relative A).closed.isOpen_compl.isOpenEmbedding_subtypeVal)
    (relative (recut A o)).closed.isOpen_compl.isOpenEmbedding_subtypeVal

lemma cutThom {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
    (B : Theory) (s : S ⊆ P.subᶜ) (j : Inside (relative A) → Z)
    (hj : IsOpenEmbedding j)
    {a : KU (relative A) 0 →+ Kc Z} {b : KU (relative (recut A o)) 0 →+ Kc Z}
    (ha : ExtendsByZero _ j a) (hb : ExtendsByZero _ (j ∘ includeCut A o s) b)
    (x : KU (cut P S o) 0) :
    a (thom A B.e B.r B.m 0 (Products.pull B.e B.r P (cut P S o) 0
      (ContinuousMap.id _) (fun _ h u => s u h) x)) =
      b (thom (recut A o) B.e B.r B.m 0 x) := by
  let m : E.MapOver E (ContinuousMap.id _) :=
    ⟨fun _ => LinearMap.id,continuous_id.congr fun p => (Transport.point_vector E p).symm⟩
  obtain ⟨d,hd,l,hn⟩ := B.natural A (recut A o) (ContinuousMap.id _) (fun _ h u => s u h)
    m (fun _ => Function.bijective_id) (fun _ _ _ => rfl)
  refine (congrArg a (hn 0 x)).trans ?_
  refine extendPull B _ _ d l _ _ ?_ (Set.range_comp_subset_range _ _) ha hb _
  intro y z
  have eq : d y.val = y.val := Subtype.ext ((hd _).trans (Transport.point_vector E _))
  change d y.val = z.val ↔ j y = j (includeCut A o s z)
  rw [eq,hj.injective.eq_iff]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
end

def smallBase (T : Tube i C) : Set T.P.space :=
  T.j '' {z | ‖(di i z).2‖ < 1}

lemma smallBase_open (hc : Closed M) (hi : Embedded i) (T : Tube i C) :
    IsOpen (smallBase T) :=
  T.opened.isOpenMap _ (isOpen_lt (IndexNormal.closedEmbedding hc hi).continuous.snd.norm continuous_const)

lemma smallBase_sub (T : Tube i C) : smallBase T ⊆ T.P.subᶜ := by
  rw [← T.image]
  exact Set.image_subset_range _ _

lemma localizedInput (hc : Closed M) (hi : Embedded i) (B : Theory)
    (d : TM M ≃ₜ Cot M g) (b : Kc (Cot M g) ≃+ KU T.P 0)
    (hb : Reads T.P (T.j ∘ d.symm) b) :
    let Q := cut T.P _ (smallBase_open hc hi T)
    ∃ (v : C(space Q,OnePoint (Cot M g)))
      (q : BundleKSpec.K0 (OnePoint (Cot M g)) →+ BundleKSpec.K0 (space Q))
      (a : Kc (Cot M g) →+ KU Q 0),
      v (space Q).point = ∞ ∧
      (∀ z, v (collapse Q.sub Q.closed (T.j (compress i 1 z))) = ↑(d z)) ∧
      BundleGroup.Pulls v q ∧ (∀ x, (a x).val = q x.val) ∧
      ∀ x, Products.pull B.e B.r T.P Q 0 (ContinuousMap.id _)
        (fun _ h u => smallBase_sub T u h) (a x) = b x := by
  intro Q
  obtain ⟨c,p,hc',onC,offC,hp,hb'⟩ := localReads hc hi d b hb
  have off : ∀ y ∈ Q.sub, c (collapse T.P.sub T.P.closed y) = ∞ := by
    intro y hy
    by_cases h : y ∈ T.P.sub
    · rw [collapse_on T.P.closed ⟨y,h⟩]
      exact hc'
    obtain ⟨z,rfl⟩ := (show y ∈ Set.range T.j by rw [T.image]; exact h)
    exact offC z (le_of_not_gt fun lt => hy ⟨z,lt,rfl⟩)
  obtain ⟨v,hv,ht⟩ := (Products.spaceModel Q).lift (c.comp (collapse T.P.sub T.P.closed)) ∞ off
  let := compactPair Q.closed
  let := hausdorffPair Q.closed
  obtain ⟨q,hq,_⟩ := BundleGroup.pull v
  refine ⟨v,q,Support.restrict v q hq _ _ ht,ht,fun z => (hv _).trans (onC z),hq,
    fun _ => rfl,fun x => ?_⟩
  exact pullReads B T.P Q (ContinuousMap.id _) (fun _ h u => smallBase_sub T u h) c v hc' ht (fun y => (hv y).symm) p q hp hq x _ _ (hb' x) rfl

structure DiskChart (T : Tube i C) where
  coord : T.P.space ≃ₜ {z : TM M // ‖(di i z).2‖ ≤ 1}
  onJ : ∀ z, (coord (T.j z)).val = compress i 1 z
  face : ∀ x, x ∈ T.P.sub ↔ ‖(di i (coord x).val).2‖ = 1

lemma diskChart (h : DiskBase T) : Nonempty (DiskChart T) := by
  obtain ⟨e,a,b⟩ := h
  refine ⟨e,?_,b⟩
  intro z
  rw [a]
  simp [compress]

namespace DiskChart
variable (R : DiskChart T) (U : Tube i D)

def leg (R : DiskChart T) (U : Tube i D) : C(T.P.space,U.P.space) :=
  ⟨fun x => U.j (R.coord x).val,U.opened.continuous.comp
    (continuous_subtype_val.comp R.coord.continuous)⟩

lemma inj : Function.Injective (R.leg U) :=
  U.opened.injective.comp (Subtype.val_injective.comp R.coord.injective)

lemma inside (x : T.P.space) : R.leg U x ∈ smallBase U ↔ x ∉ T.P.sub := by
  rw [R.face]
  constructor
  · rintro ⟨z,hz,e⟩
    have eq : z = (R.coord x).val := U.opened.injective e
    subst z
    exact ne_of_lt hz
  · exact fun h => ⟨_,lt_of_le_of_ne (R.coord x).property h,rfl⟩

lemma covers {y : U.P.space} (hy : y ∈ smallBase U) : ∃ x, R.leg U x = y := by
  obtain ⟨z,hz,rfl⟩ := hy
  refine ⟨R.coord.symm ⟨z,le_of_lt hz⟩,?_⟩
  simp [leg]

lemma maps (hc : Closed M) (hi : Embedded i) :
    Set.MapsTo (R.leg U) T.P.sub (cut U.P _ (smallBase_open hc hi U)).sub :=
  fun x hx h => (R.inside U x).mp h hx

end DiskChart

lemma commonInput (hc : Closed M) (hi : Embedded i) (B : Theory)
    (R : DiskChart T) (U : Tube i D)
    (d : TM M ≃ₜ Cot M g) (b : Kc (Cot M g) ≃+ KU T.P 0)
    (a : Kc (Cot M g) ≃+ KU U.P 0)
    (hb : Reads T.P (T.j ∘ d.symm) b) (ha : Reads U.P (U.j ∘ d.symm) a) :
    let Q := cut U.P _ (smallBase_open hc hi U)
    ∃ w : Kc (Cot M g) →+ KU Q 0, ∀ x,
      Products.pull B.e B.r U.P Q 0 (ContinuousMap.id _)
        (fun _ h u => smallBase_sub U u h) (w x) = a x ∧
      Products.pull B.e B.r T.P Q 0 (R.leg U) (R.maps U hc hi) (w x) = b x := by
  intro Q
  obtain ⟨v,q,w,ht,hv,hq,hw,hu⟩ := localizedInput hc hi B d a ha
  obtain ⟨e,p,he,hj,hp,hb⟩ := hb
  refine ⟨w,fun x => ⟨hu x,?_⟩⟩
  refine pullReads B T.P Q (R.leg U) (R.maps U hc hi) ⟨e,e.continuous⟩ v he ht ?_
    p q hp hq x _ _ (hb x) (hw x)
  intro y
  by_cases hy : y ∈ T.P.sub
  · exact ((congrArg e (collapse_on T.P.closed ⟨y,hy⟩)).trans he).trans
      ((congrArg v (collapse_on Q.closed ⟨_,R.maps U hc hi hy⟩)).trans ht).symm
  obtain ⟨z,rfl⟩ := (show y ∈ Set.range T.j by rw [T.image]; exact hy)
  have eq : R.leg U (T.j z) = U.j (compress i 1 z) := congrArg U.j (R.onJ z)
  refine Eq.trans ?_ ((congrArg (fun y : U.P.space => v (collapse Q.sub Q.closed y)) eq).trans (hv z)).symm
  have h := hj (d z)
  rw [Function.comp_apply,d.symm_apply_apply] at h
  exact h

section
variable {P Q : Pair.{0}} {E : PlaneBundle ℂ Q.space} {k : E.Metric}
    (A : Data Q E k) (u : C(P.space,Q.space))

def pulledData (P : Pair.{0}) {Q : Pair.{0}} {E : PlaneBundle ℂ Q.space} {k : E.Metric}
    (_A : Data Q E k) (u : C(P.space,Q.space)) :=
  ThomIso.data P (E.pullback u) (pullbackMetric E k u)

def diskProjection (P : Pair.{0}) {Q : Pair.{0}} {E : PlaneBundle ℂ Q.space} {k : E.Metric}
    (A : Data Q E k) (u : C(P.space,Q.space)) :
    C((relative (pulledData P A u)).space,(relative A).space) :=
  diskMap _ _ _ _ (pullbackTotal E u) (fun _ => rfl)

lemma diskProjection_homeo (hu : Function.Injective u)
    (face : ∀ x, u x ∈ Q.sub ↔ x ∈ P.sub)
    (cover : ∀ y, y ∉ Q.sub → ∃ x, u x = y) :
    ∃ d : Inside (relative (pulledData P A u)) ≃ₜ Inside (relative A),
      ∀ x, (d x).val = diskProjection P A u x.val := by
  let D := pulledData P A u
  let p := diskProjection P A u
  have inj : Function.Injective p := by
    rintro ⟨⟨n,⟨⟨x,hx⟩,v⟩⟩,hv⟩ ⟨⟨m,⟨⟨y,hy⟩,w⟩⟩,hw⟩ e
    subst n m
    have eq : u x = u y := congrArg (fun z : Disk E k => E.proj z.val) e
    have := hu eq
    subst y
    have ev : v = w := ThomIso.point_injective (P := Q) E (u x) (congrArg Subtype.val e)
    subst w
    rfl
  have side (x : (relative D).space) : p x ∈ (relative A).sub ↔ x ∈ (relative D).sub :=
    or_congr Iff.rfl (face ((E.pullback u).proj x.val))
  let j : Inside (relative D) → Inside (relative A) :=
    fun x => ⟨p x.val,fun h => x.property ((side _).mp h)⟩
  have emb : IsEmbedding j := by
    apply (IsEmbedding.of_comp_iff (f := j) (g := Subtype.val) IsEmbedding.subtypeVal).mp
    exact ((p.continuous.isClosedEmbedding inj).isEmbedding.comp IsEmbedding.subtypeVal)
  have surj : Function.Surjective j := by
    rintro ⟨⟨⟨n,⟨⟨y,hy⟩,w⟩⟩,hw⟩,hs⟩
    subst n
    obtain ⟨x,rfl⟩ := cover y (fun h => hs (Or.inr h))
    let z : (relative D).space := ⟨(E.pullback u).point x w,hw⟩
    exact ⟨⟨z,fun h => hs ((side z).mpr h)⟩,rfl⟩
  have op : IsOpenEmbedding j := ⟨emb,by rw [Set.range_eq_univ.mpr surj]; exact isOpen_univ⟩
  exact ⟨(Equiv.ofBijective j ⟨emb.injective,surj⟩).toHomeomorphOfContinuousOpen emb.continuous op.isOpenMap,fun _ => rfl⟩
end

lemma pullThom {P Q : Pair.{0}} {E : PlaneBundle ℂ Q.space} {k : E.Metric}
    (A : Data Q E k) (u : C(P.space,Q.space)) (hu : Function.Injective u)
    (face : ∀ x, u x ∈ Q.sub ↔ x ∈ P.sub)
    (cover : ∀ y, y ∉ Q.sub → ∃ x, u x = y)
    {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
    (B : Theory) (j : Inside (relative A) → Z) (hj : IsOpenEmbedding j)
    {a : KU (relative A) 0 →+ Kc Z} (ha : ExtendsByZero _ j a) :
    let D := pulledData P A u
    ∃ (d : Inside (relative D) ≃ₜ Inside (relative A)) (b : KU (relative D) 0 →+ Kc Z),
      (∀ x, (d x).val = diskProjection P A u x.val) ∧
      ExtendsByZero _ (j ∘ d) b ∧
      ∀ x, b (thom D B.e B.r B.m 0 (Products.pull B.e B.r P Q 0 u
        (fun y h => (face y).mpr h) x)) = a (thom A B.e B.r B.m 0 x) := by
  intro D
  obtain ⟨d,hd⟩ := diskProjection_homeo A u hu face cover
  obtain ⟨b,hb⟩ := extensionExists _ _ (hj.comp d.isOpenEmbedding)
  refine ⟨d,b,hd,hb,fun x => ?_⟩
  obtain ⟨l,hl,r,hn⟩ := B.natural D A u (fun y h => (face y).mpr h)
    (ThomIso.projection (P := P) (Q := Q) u E) (fun _ => Function.bijective_id)
    (fun _ _ _ => rfl)
  refine (congrArg b (hn 0 x)).trans ?_
  refine extendPull B _ _ l r _ _ ?_ ?_ hb ha _
  · intro y z
    have eq : l y.val = (d y).val := by
      rw [hd]
      apply Subtype.ext
      exact (hl _).trans (show _ = pullbackTotal E u y.val.val by
        obtain ⟨⟨⟨n,⟨⟨t,ht⟩,w⟩⟩,hw⟩,hy⟩ := y
        subst n
        rfl)
    change l y.val = z.val ↔ j (d y) = j z
    rw [eq,hj.injective.eq_iff]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨d.symm y,congrArg j (d.apply_symm_apply y)⟩

def localData (R : DiskChart T) (U : Tube i D) :=
  pulledData T.P U.A (R.leg U)

/-- Compute any presentation on the same compact disk and with the same input. -/
theorem onDisk (hc : Closed M) (hi : Embedded i) (B : Theory)
    (R : DiskChart T) (U : Tube i D)
    (d : TM M ≃ₜ Cot M g) (b : Kc (Cot M g) ≃+ KU T.P 0)
    (a : Kc (Cot M g) ≃+ KU U.P 0)
    (hb : Reads T.P (T.j ∘ d.symm) b) (ha : Reads U.P (U.j ∘ d.symm) a)
    {c : KU (relative U.A) 0 →+ Kc (Ambient n)} (hc' : ExtendsByZero _ U.k c) :
    ∃ (j : Inside (relative (localData R U)) → Ambient n)
      (l : KU (relative (localData R U)) 0 →+ Kc (Ambient n)),
      IsOpenEmbedding j ∧ ExtendsByZero _ j l ∧
      (∀ x, ∃ y : Inside (relative U.A),
        y.val = diskProjection T.P U.A (R.leg U) x.val ∧ j x = U.k y) ∧
      ∀ x, l (thom (localData R U) B.e B.r B.m 0 (b x)) =
        c (thom U.A B.e B.r B.m 0 (a x)) := by
  let o := smallBase_open hc hi U
  let Q := cut U.P _ o
  let A := recut U.A o
  let u : C(T.P.space,Q.space) := R.leg U
  let j := U.k ∘ includeCut U.A o (smallBase_sub U)
  have hj : IsOpenEmbedding j := U.tube.comp (includeCut_open U.A o _)
  obtain ⟨c',hc''⟩ := extensionExists _ _ hj
  have face (x) : u x ∈ Q.sub ↔ x ∈ T.P.sub := by
    change R.leg U x ∉ smallBase U ↔ _
    rw [R.inside,not_not]
  have cover (y) (hy : y ∉ Q.sub) : ∃ x, u x = y := R.covers U (not_not.mp hy)
  obtain ⟨e,l,he,hl,hth⟩ := pullThom A u (R.inj U) face cover B j hj hc''
  refine ⟨j ∘ e,l,hj.comp e.isOpenEmbedding,hl,fun x =>
    ⟨includeCut U.A o (smallBase_sub U) (e x),he x,rfl⟩,?_⟩
  obtain ⟨w,hw⟩ := commonInput hc hi B R U d b a hb ha
  intro x
  refine (congrArg (fun z => l (thom (localData R U) B.e B.r B.m 0 z)) (hw x).2.symm).trans ?_
  refine (hth (w x)).trans ?_
  exact (cutThom U.A o B (smallBase_sub U) U.k U.tube hc' hc'' (w x)).symm.trans
    (congrArg (fun z => c (thom U.A B.e B.r B.m 0 z)) (hw x).1)

def Presents (R : DiskChart T) (U : Tube i D)
    (j : Inside (relative (localData R U)) → Ambient n) : Prop :=
  IsOpenEmbedding j ∧ ∀ x, ∃ y : Inside (relative U.A),
    y.val = diskProjection T.P U.A (R.leg U) x.val ∧ j x = U.k y

def DiskComparison : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {n : ℕ} (i : M → V n), Embedded i →
    ∀ C D, Splitting i C → Splitting i D →
    ∀ (T : Tube i C) (U : Tube i D) (R : DiskChart T) (B : Theory)
      j k a b, Presents R T j → Presents R U k →
      ExtendsByZero (relative (localData R T)) j a →
      ExtendsByZero (relative (localData R U)) k b →
      ∀ x : KU T.P 0, a (thom (localData R T) B.e B.r B.m 0 x) =
        b (thom (localData R U) B.e B.r B.m 0 x)

theorem ofDiskComparison (H : DiskComparison) : DirectImageIndependenceSpec.result := by
  apply ofTubeComparison
  intro M g _ _ hc n i hi C D hC hD T U hT B f hf
  obtain ⟨d,b,a,hd,hb,ha,hf⟩ := hf
  obtain ⟨R⟩ := diskChart hT
  obtain ⟨b',hb'⟩ := readsExists U.P (U.j ∘ d.symm) (U.opened.comp d.symm.isOpenEmbedding)
    (by rw [Set.range_comp, d.symm.surjective.range_eq,Set.image_univ,U.image])
  obtain ⟨a',ha'⟩ := extensionExists _ _ U.tube
  obtain ⟨j,l,oj,hl,hj,et⟩ := onDisk hc hi B R T d b b hb hb ha
  obtain ⟨k,m,ok,hm,hk,eu⟩ := onDisk hc hi B R U d b b' hb hb' ha'
  refine ⟨d,b',a',hd,hb',ha',fun x => ?_⟩
  exact ((hf x).trans (et x).symm).trans
    ((H hc i hi C D hC hD T U R B j k l m ⟨oj,hj⟩ ⟨ok,hk⟩ hl hm (b x)).trans (eu x))

/-- The straight segment between corresponding fiber derivatives is transverse.
When the first normal component is zero, the two corrections agree modulo
the tangent image by the splitting identities. -/
lemma segment_transverse (hC : Splitting i C) (hD : Splitting i D)
    (T : Tube i C) (U : Tube i D) (z : TM M) (v : T.E.Fiber (T.j z)) (hv : v ≠ 0)
    (a b : ℝ) (hab : a + b ≠ 0) :
    a • T.L z v + b • U.L z (normalChange T U z v) ∉ LinearMap.range (DD i z) := by
  let q := (LinearMap.range (IndexNormalSpec.D i z.1)).mkQ
  let x := T.L z v
  let y := U.L z (normalChange T U z v)
  have e := normalChange_spec T U z v
  have e₁ : q y.1 = q x.1 := congrArg Prod.fst e
  have e₂ : q (y.2 - D z y.1) = q (x.2 - C z x.1) := congrArg Prod.snd e
  have zero (w : V n) : q w = 0 ↔ w ∈ LinearMap.range (IndexNormalSpec.D i z.1) :=
    Submodule.Quotient.mk_eq_zero _
  intro h
  obtain ⟨f,s⟩ := (hC.2 z (a • x.1 + b • y.1) (a • x.2 + b • y.2)).mp h
  have hx : q x.1 = 0 := by
    have he := (zero _).mpr f
    rw [map_add,map_smul,map_smul,e₁,← add_smul] at he
    exact (smul_eq_zero.mp he).resolve_left hab
  have hy := (zero _).mp (e₁.trans hx)
  have ht := (hD.2 z y.1 (D z y.1)).mpr ⟨hy,by rw [sub_self]; exact Submodule.zero_mem _⟩
  have hc := (zero _).mpr ((hC.2 z _ _).mp ht).2
  have ey : q (y.2 - C z y.1) = q (x.2 - C z x.1) := by
    rw [← e₂,← sub_add_sub_cancel y.2 (D z y.1) (C z y.1),map_add,hc,add_zero]
  have hs := (zero _).mpr s
  rw [map_add,map_smul,map_smul,add_sub_add_comm,← smul_sub,← smul_sub,
    map_add,map_smul,map_smul,ey,← add_smul] at hs
  apply hv
  apply (normalCoordinates T z).injective
  rw [map_zero]
  exact Prod.ext hx ((smul_eq_zero.mp hs).resolve_left hab)

section
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] {E : PlaneBundle ℂ X} (k : E.Metric)

def rad (v : E.Total) := Real.sqrt (normSq E k v)

lemma rad_cont : Continuous (rad k) := (Koszul.norm_cont E k).sqrt

lemma rad_sq (v : E.Total) : rad k v ^ 2 = normSq E k v := by
  apply Real.sq_sqrt
  by_cases h : E.vector v = 0
  · exact ((Koszul.norm_zero k v).mpr h).ge
  exact (Koszul.norm_pos k v h).le

lemma rad_scale (v : E.Total) (r : ℝ) (hr : 0 ≤ r) :
    rad k (scale E r v) = r * rad k v := by
  unfold rad
  rw [Koszul.norm_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

def shrink (v : E.Total) := (1 + rad k v)⁻¹

lemma shrink_pos (v : E.Total) : 0 < shrink k v :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))

lemma shrink_lt (v : E.Total) : normSq E k (scale E (shrink k v) v) < 1 := by
  have h := shrink_pos k v
  have e : rad k (scale E (shrink k v) v) < 1 := by
    rw [rad_scale _ _ _ h.le,shrink,inv_mul_lt_iff₀ (add_pos_of_pos_of_nonneg one_pos
      (show 0 ≤ rad k v from Real.sqrt_nonneg _)),mul_one]
    exact lt_add_of_pos_left _ one_pos
  rw [← rad_sq]
  exact pow_lt_one₀ (Real.sqrt_nonneg _) e (by decide)

def shrinkDisk (v : E.Total) : Disk E k := ⟨_,(shrink_lt k v).le⟩

lemma shrink_iff (v : E.Total) (w : Disk E k) :
    shrinkDisk k v = w ↔ scale E (1 - rad k w.val) v = w.val := by
  have h : 0 < 1 + rad k v := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  constructor
  · rintro rfl
    change scale E (1 - rad k (scale E (shrink k v) v)) v = scale E (shrink k v) v
    rw [rad_scale _ _ _ (shrink_pos k v).le]
    congr 1
    have e := inv_mul_cancel₀ h.ne'
    rw [mul_add,mul_one] at e
    exact sub_eq_iff_eq_add.mpr e.symm
  intro e
  have hle : rad k w.val ≤ 1 := by
    have a := w.property
    rw [← rad_sq] at a
    nlinarith
  have eq := congrArg (rad k) e
  rw [rad_scale _ _ _ (sub_nonneg.mpr hle)] at eq
  have he : shrink k v = 1 - rad k w.val := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  exact Subtype.ext ((congrArg (fun t => scale E t v) he).trans e)

lemma continuous_of_scaled_graph (f : Y → E.Total)
    (h : IsClosed {p : Y × Disk E k | scale E (1 - rad k p.2.val) (f p.1) = p.2.val}) :
    Continuous f := by
  let := Koszul.disk_compact E k
  have c : Continuous (shrinkDisk k ∘ f) := by
    apply continuous_of_isClosed_graph
    convert h using 1
    ext p
    exact shrink_iff k (f p.1) p.2
  have cv := continuous_subtype_val.comp c
  have eq (y) : 1 - rad k (shrinkDisk k (f y)).val = shrink k (f y) := by
    change 1 - rad k (scale E (shrink k (f y)) (f y)) = _
    rw [rad_scale _ _ _ (shrink_pos k _).le]
    have e := inv_mul_cancel₀ (show 0 < 1 + rad k (f y) from
      add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
    rw [mul_add,mul_one] at e
    exact sub_eq_iff_eq_add.mpr e.symm
  have ct : Continuous (fun y => shrink k (f y)) :=
    (continuous_const.sub ((rad_cont k).comp cv)).congr eq
  apply (Koszul.scale_cont (ct.inv₀ (fun y => (shrink_pos k _).ne')) cv).congr
  intro y
  exact Support.scale_scale _ _ _ (inv_mul_cancel₀ (shrink_pos k _).ne')
end

section
variable {X : Type} [TopologicalSpace X] (p : C(X,TM M))

def tubeBase (T : Tube i C) : C(X,T.P.space) := ⟨_,T.opened.continuous.comp p.continuous⟩

abbrev normalBundle (T : Tube i C) := T.E.pullback (tubeBase p T)
abbrev normalMetric (T : Tube i C) := pullbackMetric T.E T.g (tubeBase p T)

def derivative (T : Tube i C) (v : (normalBundle p T).Total) : Ambient n :=
  T.L (p ((normalBundle p T).proj v)) ((normalBundle p T).vector v)

lemma not_sub (T : Tube i C) (z : TM M) : T.j z ∉ T.P.sub := by
  change T.j z ∈ T.P.subᶜ
  rw [← T.image]
  exact Set.mem_range_self z

lemma derivative_cont (T : Tube i C) : Continuous (derivative p T) := by
  let E := normalBundle p T
  let w := pullbackTotal T.E (tubeBase p T)
  let a := fun v : E.Total => shrink T.g (w v)
  let u : E.Total → Inside (relative T.A) := fun v =>
    ⟨shrinkDisk T.g (w v),by
      rintro (h|h)
      · exact (shrink_lt T.g (w v)).ne h
      exact not_sub T (p (E.proj v)) h⟩
  have ca : Continuous a := (continuous_const.add ((rad_cont T.g).comp w.continuous)).inv₀
    (fun v => (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne')
  have cu : Continuous u := ((Koszul.scale_cont ca w.continuous).subtype_mk _).subtype_mk _
  obtain ⟨H,hH⟩ := T.expansion
  have ha (v) : a v ≠ 0 := (shrink_pos T.g _).ne'
  apply ((ca.inv₀ ha).smul (H.continuous.comp ((continuous_const (y := (0 : I))).prodMk cu))).congr
  intro v
  change (a v)⁻¹ • H (0,u v) = _
  have ev : (u v).val.val = T.E.point (T.j (p (E.proj v))) ((a v : ℂ) • E.vector v) := by
    obtain ⟨n,⟨⟨x,hx⟩,y⟩⟩ := v
    subst n
    rfl
  rw [(hH _ _ _ ev).1,Complex.coe_smul,map_smul,inv_smul_smul₀ (ha v)]
  rfl

def corrected (T : Tube i C) (v : (normalBundle p T).Total) : Ambient n :=
  ((derivative p T v).1,(derivative p T v).2 -
    C (p ((normalBundle p T).proj v)) (derivative p T v).1)

lemma corrected_cont (hC : Splitting i C) (T : Tube i C) : Continuous (corrected p T) :=
  (derivative_cont p T).fst.prodMk ((derivative_cont p T).snd.sub
    ((hC.1.continuous.comp (p.continuous.comp (Transport.proj_cont _))).clm_apply
      (derivative_cont p T).fst))

lemma tangent_closed (hc : Closed M) (hi : Embedded i) :
    IsClosed {a : M × V n | a.2 ∈ LinearMap.range (IndexNormalSpec.D i a.1)} := by
  have e : {a : M × V n | a.2 ∈ LinearMap.range (IndexNormalSpec.D i a.1)} =
      (fun a : M × V n => (i a.1,a.2)) ⁻¹' Set.range (di i) := by
    ext ⟨x,w⟩
    constructor
    · rintro ⟨v,h⟩
      exact ⟨⟨x,v⟩,Prod.ext rfl h⟩
    rintro ⟨⟨y,v⟩,h⟩
    have hy : y = x := hi.2.2.injective (congrArg Prod.fst h)
    subst y
    exact ⟨v,congrArg Prod.snd h⟩
  rw [e]
  exact (IndexNormal.closedEmbedding hc hi).isClosed_range.preimage
    ((hi.2.2.continuous.comp continuous_fst).prodMk continuous_snd)

def changeTotal (T : Tube i C) (U : Tube i D) (v : (normalBundle p T).Total) :
    (normalBundle p U).Total :=
  let x := (normalBundle p T).proj v
  (normalBundle p U).point x (normalChange T U (p x) ((normalBundle p T).vector v))

lemma changeTotal_scale (T : Tube i C) (U : Tube i D) (v : (normalBundle p T).Total) (r : ℝ) :
    changeTotal p T U (scale _ r v) = scale _ r (changeTotal p T U v) := by
  obtain ⟨n,⟨⟨x,hx⟩,y⟩⟩ := v
  subst n
  exact congrArg ((normalBundle p U).point x) (map_smul (normalChange T U (p x)) (r : ℂ) y)

variable [T2Space X] [CompactSpace X]

lemma changeTotal_closed (hc : Closed M) (hi : Embedded i)
    (hC : Splitting i C) (hD : Splitting i D) (T : Tube i C) (U : Tube i D) :
    IsClosed (Function.graph (changeTotal p T U)) := by
  let E := normalBundle p T
  let F := normalBundle p U
  let m := fun a : E.Total × F.Total => (p (E.proj a.1)).1
  have cm : Continuous m :=
    (FiberBundle.continuous_proj (IndexNormal.E M) (TangentSpace M.model)).comp
      (p.continuous.comp ((Transport.proj_cont E).comp continuous_fst))
  have c := ((corrected_cont p hC T).comp (continuous_fst (Y := F.Total))).sub
    ((corrected_cont p hD U).comp continuous_snd)
  have h := (isClosed_eq ((Transport.proj_cont E).comp (continuous_fst (Y := F.Total)))
    ((Transport.proj_cont F).comp continuous_snd)).inter
      (((tangent_closed hc hi).preimage (cm.prodMk c.fst)).inter
       ((tangent_closed hc hi).preimage (cm.prodMk c.snd)))
  convert h using 1
  ext ⟨⟨n,⟨⟨x,hx⟩,v⟩⟩,⟨l,⟨⟨y,hy⟩,w⟩⟩⟩
  subst n l
  change F.point x (normalChange T U (p x) v) = F.point y w ↔ x = y ∧ _
  by_cases hxy : x = y
  · subst y
    rw [and_iff_right rfl]
    have eq : Function.Injective (F.point x) := by
      intro a b hab
      exact eq_of_heq (Bundle.TotalSpace.mk.inj (eq_of_heq (Sigma.mk.inj hab).2)).2
    rw [eq.eq_iff,← (normalCoordinates U (p x)).injective.eq_iff]
    have e : normalCoordinates U (p x) (normalChange T U (p x) v) = normalCoordinates T (p x) v :=
      normalChange_spec T U _ _
    rw [e,Prod.ext_iff]
    exact and_congr (Submodule.Quotient.eq _) (Submodule.Quotient.eq _)
  · exact ⟨fun e => (hxy (congrArg F.proj e)).elim,fun e => (hxy e.1).elim⟩

lemma changeTotal_cont (hc : Closed M) (hi : Embedded i)
    (hC : Splitting i C) (hD : Splitting i D) (T : Tube i C) (U : Tube i D) :
    Continuous (changeTotal p T U) := by
  apply continuous_of_scaled_graph (normalMetric p U)
  let E := normalBundle p T
  let F := normalBundle p U
  let k := normalMetric p U
  have cv : Continuous (fun a : E.Total × Disk F k => a.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have cs := Koszul.scale_cont (continuous_const (y := (1 : ℝ)) |>.sub ((rad_cont k).comp cv))
    (continuous_fst (X := E.Total))
  convert (changeTotal_closed p hc hi hC hD T U).preimage (cs.prodMk cv) using 1
  ext a
  exact (congrArg (· = a.2.val) (changeTotal_scale p T U a.1 (1 - rad k a.2.val)).symm).to_iff

def normalIso (hc : Closed M) (hi : Embedded i)
    (hC : Splitting i C) (hD : Splitting i D) (T : Tube i C) (U : Tube i D) :
    (normalBundle p T).Iso (normalBundle p U) where
  hom := ⟨fun x => (normalChange T U (p x)).toLinearMap,changeTotal_cont p hc hi hC hD T U⟩
  inv := ⟨fun x => (normalChange U T (p x)).toLinearMap,changeTotal_cont p hc hi hD hC U T⟩
  left x v := (normalChange T U (p x)).symm_apply_apply v
  right x v := (normalChange U T (p x)).symm_apply_apply v
end

section
variable {P Q : Pair.{0}} {E F : PlaneBundle ℂ P.space} {k : E.Metric} {l : F.Metric}
    {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]

def restrictHomeo (P Q : Pair.{0}) (d : P.space ≃ₜ Q.space)
    (h : ∀ x, x ∈ P.sub ↔ d x ∈ Q.sub) : Inside P ≃ₜ Inside Q :=
  d.subtype fun x => not_congr (h x)

lemma extendHomeo (B : Theory) (d : P.space ≃ₜ Q.space)
    (h : ∀ x, x ∈ P.sub ↔ d x ∈ Q.sub) (s : Set.MapsTo d P.sub Q.sub)
    (j : Inside Q → Z) (hj : IsOpenEmbedding j)
    {a : KU P 0 →+ Kc Z} {b : KU Q 0 →+ Kc Z}
    (ha : ExtendsByZero P (j ∘ restrictHomeo P Q d h) a)
    (hb : ExtendsByZero Q j b) (x : KU Q 0) :
    a (Products.pull B.e B.r P Q 0 ⟨d,d.continuous⟩ s x) = b x := by
  refine extendPull B _ _ _ _ _ _ ?_ ?_ ha hb x
  · intro y z
    rw [Function.comp_apply,hj.injective.eq_iff]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [Set.range_comp,(restrictHomeo P Q d h).surjective.range_eq,Set.image_univ]

def transportTotal (e : E.Iso F) (v : E.Total) : F.Total :=
  F.point (E.proj v) (e.hom.linear _ (E.vector v))

def radialTotal (k : E.Metric) (l : F.Metric) (e : E.Iso F) (v : E.Total) :=
  transportTotal e (Koszul.radial k (ThomIso.transfer e l) v)

lemma transport_norm (e : E.Iso F) (v : E.Total) :
    normSq F l (transportTotal e v) = normSq E (ThomIso.transfer e l) v := by
  obtain ⟨n,⟨⟨x,hx⟩,w⟩⟩ := v
  subst n
  rfl

lemma radialTotal_norm (e : E.Iso F) (v : E.Total) :
    normSq F l (radialTotal k l e v) = normSq E k v :=
  (transport_norm e _).trans (Koszul.radial_norm _ _ _)

lemma radialTotal_scale (e : E.Iso F) (v : E.Total) (t : ℝ) (ht : t ≠ 0) :
    radialTotal k l e (scale E t v) = scale F t (radialTotal k l e v) := by
  unfold radialTotal Koszul.radial
  rw [Koszul.norm_scale,Koszul.norm_scale,mul_div_mul_left _ _ (pow_ne_zero 2 ht),
    Koszul.scale_scale,mul_comm _ t,← Koszul.scale_scale]
  exact congrArg (F.point _) (map_smul (e.hom.linear _) (t : ℂ) _)

lemma radialThom (B : Theory) (A : Data P E k) (G : Data P F l) (e : E.Iso F)
    (j : Inside (relative G) → Z) (hj : IsOpenEmbedding j)
    {b : KU (relative G) 0 →+ Kc Z} (hb : ExtendsByZero _ j b) :
    ∃ (J : Inside (relative A) ≃ₜ Inside (relative G)) (a : KU (relative A) 0 →+ Kc Z),
      (∀ x, (J x).val.val = radialTotal k l e x.val.val) ∧
      ExtendsByZero _ (j ∘ J) a ∧
      ∀ x, a (thom A B.e B.r B.m 0 x) = b (thom G B.e B.r B.m 0 x) := by
  let W := ThomIso.data P E (ThomIso.transfer e l)
  obtain ⟨d,hd,s,u⟩ := B.natural W G (ContinuousMap.id _) (fun _ t => t) e.hom
    (fun x => ⟨Function.LeftInverse.injective (e.left x),Function.RightInverse.surjective (e.right x)⟩)
    (fun _ _ _ => rfl)
  let := W.compact
  let := G.haus
  let D := (Equiv.ofBijective d ⟨fun x y => ThomIso.disk_ext e (hd x) (hd y),
    ThomIso.disk_onto e d hd⟩).toHomeomorphOfContinuousClosed d.continuous d.continuous.isClosedMap
  have hD (y) : y ∈ (relative W).sub ↔ D y ∈ (relative G).sub := by
    change _ ↔ (normSq F l (d y).val = 1 ∨ F.proj (d y).val ∈ P.sub)
    rw [hd]
    exact or_congr (congrArg (· = 1) (transport_norm e y.val).symm).to_iff Iff.rfl
  let L := restrictHomeo (relative W) (relative G) D hD
  obtain ⟨w,hw,fw,r,hr⟩ := B.independent A W
  let R := restrictHomeo (relative A) (relative W) w fw
  have oj := hj.comp L.isOpenEmbedding
  obtain ⟨c,hc⟩ := extensionExists _ _ oj
  obtain ⟨a,ha⟩ := extensionExists _ _ (oj.comp R.isOpenEmbedding)
  refine ⟨R.trans L,a,?_,ha,?_⟩
  · intro x
    exact (hd (w x.val)).trans (congrArg (transportTotal e) (hw x.val))
  intro x
  have H : ThomIso.Functorial B.r := by rw [canonicalPull]; exact ThomIso.functorial
  have idp : Products.pull B.e B.r P P 0 (ContinuousMap.id _) (fun _ v => v) x = x := by
    unfold Products.pull
    exact (congrArg (B.e _ _).symm (H.id _ _)).trans (Equiv.symm_apply_apply _ _)
  refine (congrArg a (hr 0 x)).trans ?_
  refine (extendHomeo (P := relative A) (Q := relative W) B w fw r _ oj ha hc _).trans ?_
  refine (congrArg c ((congrArg (thom W B.e B.r B.m 0) idp.symm).trans (u 0 x))).trans ?_
  exact extendHomeo (P := relative W) (Q := relative G) B D hD s j hj hc hb _
end

def diskBaseMap (R : DiskChart T) : C(T.P.space,TM M) :=
  ⟨fun x => (R.coord x).val,continuous_subtype_val.comp R.coord.continuous⟩

def RadialComparison : Prop :=
  ∀ {M : Manifold} (hc : Closed M) {n : ℕ} (i : M → V n) (hi : Embedded i)
    C D (hC : Splitting i C) (hD : Splitting i D)
    (T : Tube i C) (U : Tube i D) (R : DiskChart T)
    (J : Inside (relative (localData R T)) ≃ₜ Inside (relative (localData R U))),
    (∀ x, (J x).val.val = radialTotal (normalMetric (diskBaseMap R) T)
      (normalMetric (diskBaseMap R) U) (normalIso (diskBaseMap R) hc hi hC hD T U) x.val.val) →
    ∀ j k a b, Presents R T j → Presents R U k →
      ExtendsByZero (relative (localData R T)) j a →
      ExtendsByZero (relative (localData R T)) (k ∘ J) b → a = b

theorem ofRadialComparison (H : RadialComparison) : DirectImageIndependenceSpec.result := by
  apply ofDiskComparison
  intro M hc n i hi C D hC hD T U R B j k a b hj hk ha hb x
  let e := normalIso (diskBaseMap R) hc hi hC hD T U
  obtain ⟨J,l,hJ,hl,h⟩ := radialThom B (localData R T) (localData R U) e k hk.1 hb
  have eq := H hc i hi C D hC hD T U R J hJ j k a l hj hk ha hl
  exact (DFunLike.congr_fun eq _).trans (h x)

section
variable {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]

lemma extensionDeform (P : Pair.{0}) (j k : Inside P → Z)
    {a b : KU P 0 →+ Kc Z} (ha : ExtendsByZero P j a) (hb : ExtendsByZero P k b)
    (H : C(OnePoint Z × I,OnePoint Z)) (h0 : ∀ z, H (z,0) = z)
    (h1 : ∀ z x, H (z,1) = ↑(k x) ↔ z = ↑(j x)) :
    a = b := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  obtain ⟨c,p,hc,oc,hp,ha⟩ := ha
  obtain ⟨d,q,hd,od,hq,hb⟩ := hb
  let F := d.comp H
  have f0 : F.comp (RelativeKSpec.endpoint _ 0) = d :=
    ContinuousMap.ext fun z => congrArg d (h0 z)
  have f1 : F.comp (RelativeKSpec.endpoint _ 1) = c := by
    apply ContinuousMap.ext
    intro z
    change d (H (z,1)) = c z
    by_cases h : z ∈ Set.range (fun x => (↑(j x) : OnePoint Z))
    · obtain ⟨x,rfl⟩ := h
      rw [(h1 _ x).mpr rfl,hd,hc]
    rw [oc z h]
    apply od
    rintro ⟨x,hx⟩
    exact h ⟨x,((h1 _ x).mp hx.symm).symm⟩
  have eq : p = q := by
    apply (BundleGroup.pull c).unique hp
    intro A
    rw [hq,← f0,← f1]
    exact BundleGroup.ends A F
  exact AddMonoidHom.ext fun x => Subtype.ext
    ((ha x).trans ((DFunLike.congr_fun eq _).trans (hb x).symm))
end

section
variable {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {k : E.Metric} (A : Data P E k)

lemma inside_lt (x : Inside (relative A)) : normSq E k x.val.val < 1 :=
  lt_of_le_of_ne x.val.property fun h => x.property (Or.inl h)

lemma inside_open :
    IsOpenEmbedding (fun x : Inside (relative A) => x.val.val) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
  have e : Set.range (fun x : Inside (relative A) => x.val.val) =
      {v : E.Total | normSq E k v < 1} ∩ E.proj ⁻¹' P.subᶜ := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨inside_lt A x,fun h => x.property (Or.inr h)⟩
    rintro ⟨h,s⟩
    exact ⟨⟨⟨v,h.le⟩,fun u => u.elim h.ne s⟩,rfl⟩
  rw [e]
  exact (isOpen_lt (Koszul.norm_cont E k) continuous_const).inter
    (P.closed.isOpen_compl.preimage (Transport.proj_cont E))

lemma inside_scale_lt (t : I) (x : Inside (relative A)) :
    normSq E k (scale E t.val x.val.val) < 1 := by
  rw [Koszul.norm_scale]
  have h : 0 ≤ normSq E k x.val.val := (rad_sq k x.val.val) ▸ sq_nonneg _
  exact lt_of_le_of_lt (mul_le_of_le_one_left h (pow_le_one₀ t.property.1 t.property.2))
    (inside_lt A x)

def contractDisk (t : I) (x : Inside (relative A)) : Inside (relative A) :=
  ⟨⟨_,(inside_scale_lt A t x).le⟩,fun h => h.elim (inside_scale_lt A t x).ne
    (fun u => x.property (Or.inr u))⟩

lemma contract_one : contractDisk A 1 = id := by
  funext x
  exact Subtype.ext (Subtype.ext (Koszul.scale_one _))

lemma contract_open (t : I) (ht : 0 < t.val) : IsOpenEmbedding (contractDisk A t) := by
  let e : E.Total ≃ₜ E.Total :=
    { toFun := scale E t.val
      invFun := scale E t.val⁻¹
      left_inv := fun v => Support.scale_scale _ _ _ (inv_mul_cancel₀ ht.ne')
      right_inv := fun v => Support.scale_scale _ _ _ (mul_inv_cancel₀ ht.ne')
      continuous_toFun := Koszul.scale_cont continuous_const continuous_id
      continuous_invFun := Koszul.scale_cont continuous_const continuous_id }
  exact IsOpenEmbedding.of_comp _ (inside_open A) (e.isOpenEmbedding.comp (inside_open A))

lemma contract_cylinder (t : I → I) (ct : Continuous t) (ht : ∀ s, 0 < (t s).val) :
    IsOpenEmbedding (fun q : Inside (relative A) × I => (contractDisk A (t q.2) q.1,q.2)) := by
  have c : Continuous (fun q : E.Total × I => (t q.2).val) :=
    continuous_subtype_val.comp (ct.comp continuous_snd)
  let e : E.Total × I ≃ₜ E.Total × I :=
    { toFun := fun q => (scale E (t q.2).val q.1,q.2)
      invFun := fun q => (scale E (t q.2).val⁻¹ q.1,q.2)
      left_inv := fun q => Prod.ext (Support.scale_scale _ _ _ (inv_mul_cancel₀ (ht q.2).ne')) rfl
      right_inv := fun q => Prod.ext (Support.scale_scale _ _ _ (mul_inv_cancel₀ (ht q.2).ne')) rfl
      continuous_toFun := (Koszul.scale_cont c continuous_fst).prodMk continuous_snd
      continuous_invFun := (Koszul.scale_cont (c.inv₀ (fun q => (ht q.2).ne')) continuous_fst).prodMk
        continuous_snd }
  have op := (inside_open A).prodMap (IsOpenEmbedding.id (X := I))
  exact IsOpenEmbedding.of_comp _ op (e.isOpenEmbedding.comp op)

variable {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]

lemma extensionContract (j : Inside (relative A) → Z) (hj : IsOpenEmbedding j)
    {a : KU (relative A) 0 →+ Kc Z} (ha : ExtendsByZero _ j a)
    (r : I) (hr : 0 < r.val) : ExtendsByZero _ (j ∘ contractDisk A r) a := by
  let t : I → I := fun s => ⟨1 - s.val * (1 - r.val),by
    constructor <;> nlinarith [s.property.1,s.property.2,r.property.2]⟩
  have ct : Continuous t := by unfold t; fun_prop
  have ht (s) : 0 < (t s).val := by
    change 0 < 1 - s.val * (1 - r.val)
    nlinarith [s.property.2,r.property.2]
  have h0 : t 0 = 1 := Subtype.ext (by simp [t])
  have h1 : t 1 = r := Subtype.ext (by simp [t])
  obtain ⟨b,hb⟩ := extensionExists _ _ (hj.comp (contract_open A r hr))
  have e : a = b := by
    apply extensionPath (relative A) (fun s => j ∘ contractDisk A (t s))
      ((hj.prodMap IsOpenEmbedding.id).comp (contract_cylinder A t ct ht))
    · rw [h0,contract_one]
      exact ha
    · rw [h1]
      exact hb
  exact e.symm ▸ hb

lemma extensionSmall (j k : Inside (relative A) → Z) (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    {a b : KU (relative A) 0 →+ Kc Z} (ha : ExtendsByZero _ j a) (hb : ExtendsByZero _ k b)
    (r : I) (hr : 0 < r.val)
    (H : C(OnePoint Z × I,OnePoint Z)) (h0 : ∀ z, H (z,0) = z)
    (h1 : ∀ z x, H (z,1) = ↑(k (contractDisk A r x)) ↔ z = ↑(j (contractDisk A r x))) :
    a = b :=
  extensionDeform _ _ _ (extensionContract A j hj ha r hr) (extensionContract A k hk hb r hr) H h0 h1
end

section
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]

/-- Cut off a deformation in a chart which creates no extra inverse images of K.
Compactness then gives the same inverse-image formula on a neighborhood of K. -/
theorem cutOff (j k : X → Z) (hj : IsOpenEmbedding j) (hk : Function.Injective k)
    (K : Set Z) (hK : IsCompact K) (G : C(X × I,Z))
    (g0 : ∀ x, G (x,0) = j x) (g1 : ∀ x, G (x,1) = k x)
    (S : Set X) (oS : IsOpen S) (hS : K ⊆ j '' S)
    (avoid : ∀ x ∈ S, ∀ t, G (x,t) ∈ K → j x ∈ K) :
    ∃ (H : C(Z × I,Z)) (V : Set Z), IsOpen V ∧ K ⊆ V ∧
      (∀ z, H (z,0) = z) ∧ ∀ z x, j x ∈ V → k x ∈ V → (H (z,1) = k x ↔ z = j x) := by
  obtain ⟨U,oU,hU,cU⟩ := hK.exists_isOpen_closure_subset
    ((hj.isOpenMap S oS).mem_nhdsSet.mpr hS)
  obtain ⟨W,oW,hW,cW⟩ := hK.exists_isOpen_closure_subset (oU.mem_nhdsSet.mpr hU)
  obtain ⟨a,az,ao,ha⟩ := exists_continuous_zero_one_of_isClosed oU.isClosed_compl
    (isClosed_closure (s := W)) (Set.disjoint_left.mpr fun _ h g => h (cW g))
  let r : Z → I := fun z => ⟨a z,ha z⟩
  have cr : Continuous r := a.continuous.subtype_mk _
  let J : X × I → Z × I := Prod.map j id
  have oJ : IsOpenEmbedding J := hj.prodMap IsOpenEmbedding.id
  let F := fun q : X × I => G (q.1,r (j q.1) * q.2)
  have cf : Continuous F := G.continuous.comp
    (continuous_fst.prodMk (((cr.comp hj.continuous).comp continuous_fst).mul continuous_snd))
  let H := Function.extend J F Prod.fst
  have onJ (x t) : H (j x,t) = G (x,r (j x) * t) := oJ.injective.extend_apply _ _ (x,t)
  have offJ (z t) (hz : z ∉ Set.range j) : H (z,t) = z :=
    Function.extend_apply' _ _ _ (fun ⟨p,h⟩ => hz ⟨p.1,congrArg Prod.fst h⟩)
  have idle (z t) (hz : z ∉ U) : H (z,t) = z := by
    by_cases h : z ∈ Set.range j
    · obtain ⟨x,rfl⟩ := h
      have e : r (j x) = 0 := Subtype.ext (az hz)
      rw [onJ,e,zero_mul,g0]
    exact offJ z t h
  have ch : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨z,t⟩
    by_cases h : z ∈ closure U
    · obtain ⟨x,_,rfl⟩ := cU h
      apply (oJ.continuousAt_iff (x := (x,t))).mp
      exact (cf.congr fun q => (onJ q.1 q.2).symm).continuousAt
    apply continuous_fst.continuousAt.congr
    filter_upwards [(isClosed_closure.isOpen_compl.preimage
      (continuous_fst (Y := I))).eventually_mem (x := (z,t)) h] with q hq
    exact (idle _ _ (fun m => hq (subset_closure m))).symm
  let L := fun z => H (z,1)
  have cl : Continuous L := ch.comp (continuous_id.prodMk continuous_const)
  have pre (z) (hz : L z ∈ K) : z ∈ K := by
    by_cases h : z ∈ U
    · obtain ⟨x,hx,rfl⟩ := cU (subset_closure h)
      change H (j x,1) ∈ K at hz
      rw [onJ] at hz
      exact avoid x hx _ hz
    exact (idle z 1 h) ▸ hz
  have full (x) (hx : j x ∈ W) : L (j x) = k x := by
    have e : r (j x) = 1 := Subtype.ext (ao (subset_closure hx))
    unfold L
    rw [onJ,e,one_mul,g1]
  have c := (oW.isClosed_compl.isCompact.image cl).isClosed
  refine ⟨⟨H,ch⟩,W ∩ (L '' Wᶜ)ᶜ,oW.inter c.isOpen_compl,?_,?_,?_⟩
  · intro z hz
    refine ⟨hW hz,?_⟩
    rintro ⟨w,hw,rfl⟩
    exact hw (hW (pre w hz))
  · intro z
    by_cases h : z ∈ U
    · obtain ⟨x,_,rfl⟩ := cU (subset_closure h)
      change H (j x,0) = _
      rw [onJ,mul_zero,g0]
    exact idle _ _ h
  intro z x hx hy
  change L z = k x ↔ _
  constructor
  · intro e
    have hz : z ∈ W := Classical.byContradiction fun h => hy.2 ⟨z,h,e⟩
    obtain ⟨y,_,rfl⟩ := cU (subset_closure (cW (subset_closure hz)))
    exact congrArg j (hk ((full y hz).symm.trans e))
  · rintro rfl
    exact full x hx.1
end

section
open Filter Asymptotics
/-- Secants of a strict immersion can only have tangent limits. -/
lemma strictSecants {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {L : E →L[ℝ] F} {x : E} (hg : HasStrictFDerivAt g L x)
    (hin : Function.Injective L) {α : Type} {l : Filter α} [l.NeBot]
    {a b : α → E} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x))
    (r : α → ℝ) {w : F} (hw : Tendsto (fun i => r i • (g (a i) - g (b i))) l (𝓝 w)) :
    w ∈ LinearMap.range L.toLinearMap := by
  obtain ⟨K,_,hK⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hin
  let d := fun i => a i - b i
  let u := fun i => g (a i) - g (b i)
  have bound : d =O[l] fun i => L (d i) := by
    refine IsBigO.of_bound K (Eventually.of_forall fun i => ?_)
    simpa only [dist_zero_right,map_zero] using! hK.le_mul_dist (d i) 0
  have h : (fun i => u i - L (d i)) =o[l] fun i => L (d i) :=
    (hg.isLittleO.comp_tendsto (ha.prodMk_nhds hb)).trans_isBigO bound
  have h' : (fun i => u i - L (d i)) =o[l] u :=
    h.trans_isBigO (h.right_isBigO_add.congr (fun _ => rfl) (fun i => sub_add_cancel _ _))
  have ht : Tendsto (fun i => r i • (u i - L (d i))) l (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (((isBigO_refl r l).smul_isLittleO h').trans_isBigO
      (IsBigO.of_bound (‖w‖ + 1) (by
        filter_upwards [hw.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))] with i hi
        rw [norm_one,mul_one]
        exact le_of_lt hi)))
  have hlim := hw.sub ht
  rw [sub_zero] at hlim
  apply (LinearMap.range L.toLinearMap).closed_of_finiteDimensional.mem_of_tendsto hlim
  filter_upwards with i
  refine ⟨r i • d i,?_⟩
  change L (r i • d i) = r i • u i - r i • (u i - L (d i))
  rw [map_smul,← smul_sub,sub_sub_cancel]
end

section
open Filter
open scoped Manifold ContDiff

lemma tangent_interior (hc : Closed M) (z : TM M) :
    Set.range M.model.tangent ∈ 𝓝 (extChartAt M.model.tangent z z) := by
  have hx : M.model.IsInteriorPoint z.1 := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change z.1 ∉ M.model.boundary M
    rw [hc.2]
    simp
  have h := range_mem_nhds_isInteriorPoint hx
  have he : (extChartAt M.model.tangent z z).1 = extChartAt M.model z.1 z.1 := by
    exact congrArg M.model (TangentBundle.coe_chartAt_fst z z)
  apply Filter.mem_of_superset (continuous_fst.continuousAt.preimage_mem_nhds
    (show Set.range M.model ∈ 𝓝 (extChartAt M.model.tangent z z).1 from he.symm ▸ h))
  rintro ⟨x,y⟩ ⟨a,ha⟩
  change M.model a = x at ha
  subst x
  exact ⟨(a,y),rfl⟩

lemma di_secants (hc : Closed M) (hi : Embedded i) {α : Type} {l : Filter α} [l.NeBot]
    {z : TM M} {a b : α → TM M} (ha : Tendsto a l (𝓝 z)) (hb : Tendsto b l (𝓝 z))
    (r : α → ℝ) {w : Ambient n}
    (hw : Tendsto (fun t => r t • (di i (a t) - di i (b t))) l (𝓝 w)) :
    w ∈ LinearMap.range (DD i z) := by
  let e := extChartAt M.model.tangent z
  let g := writtenInExtChartAt M.model.tangent 𝓘(ℝ, Ambient n) z (di i)
  have hd := (IndexNormal.smooth_di hi).contMDiffAt (x := z)
  have cg : ContDiffAt ℝ 1 g (e z) :=
    ((contMDiffAt_iff.mp hd).2.contDiffAt (tangent_interior hc z)).of_le (by simp)
  let L := fderiv ℝ g (e z)
  have eq (v : TangentSpace M.model.tangent z) : DD i z v = L (tangentSpaceCastModel M.model.tangent z v) := by
    unfold DD mfderiv
    rw [if_pos (hd.mdifferentiableAt (by simp)),fderivWithin_of_mem_nhds (tangent_interior hc z)]
    rfl
  have inj : Function.Injective L := by
    intro x y h
    let d := tangentSpaceCastModel M.model.tangent z
    have hx := eq (d.symm x)
    have hy := eq (d.symm y)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hx hy
    exact d.symm.injective ((IndexNormal.properEmbedding i hc hi).2.2.2 z
      (hx.trans (h.trans hy.symm)))
  have ce : ContinuousAt e z := continuousAt_extChartAt z
  have u : Tendsto (fun t => r t • (g (e (a t)) - g (e (b t)))) l (𝓝 w) := by
    apply hw.congr'
    have s : e.source ∈ 𝓝 z := extChartAt_source_mem_nhds z
    filter_upwards [ha.eventually s,hb.eventually s] with t ht ht'
    change _ = r t • (extChartAt 𝓘(ℝ, Ambient n) (di i z) (di i (e.symm (e (a t)))) -
      extChartAt 𝓘(ℝ, Ambient n) (di i z) (di i (e.symm (e (b t)))))
    rw [e.left_inv ht,e.left_inv ht']
    rfl
  obtain ⟨v,hv⟩ := strictSecants (cg.hasStrictFDerivAt (by simp)) inj
    (ce.tendsto.comp ha) (ce.tendsto.comp hb) r u
  refine ⟨(tangentSpaceCastModel M.model.tangent z).symm v,?_⟩
  rw [eq,ContinuousLinearEquiv.apply_symm_apply]
  exact hv
end

section
open Filter
lemma avoidTransverse (hc : Closed M) (hi : Embedded i)
    {X : Type} [TopologicalSpace X] [CompactSpace X] (p : C(X,TM M))
    (H : C(I × X,Ambient n)) (h : ∀ x, H (0,x) ∉ LinearMap.range (DD i (p x))) :
    ∀ᶠ t : I in 𝓝 0, t.val ≠ 0 → ∀ x, di i (p x) + t.val • H (t,x) ∉ Set.range (di i) := by
  let F := fun q : I × X => di i (p q.2) + q.1.val • H q
  let S := {q : I × X | q.1.val ≠ 0 ∧ F q ∈ Set.range (di i)}
  have out (x : X) : (0,x) ∉ closure S := by
    intro hs
    let l := 𝓝[S] ((0 : I),x)
    have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs
    have mem : ∀ᶠ q in l, q ∈ S := self_mem_nhdsWithin
    have cF : Continuous F := ((IndexNormal.smooth_di hi).continuous.comp
      (p.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul H.continuous)
    letI : Nonempty (TM M) := ⟨p x⟩
    let a := Function.invFun (di i) ∘ F
    have e : ∀ᶠ q in l, di i (a q) = F q :=
      mem.mono fun q hq => Function.invFun_eq hq.2
    have ca : Tendsto a l (𝓝 (p x)) := by
      apply (IndexNormal.closedEmbedding hc hi).tendsto_nhds_iff.mpr
      have eq : F (0,x) = di i (p x) := by simp [F]
      rw [← eq]
      exact (cF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (e.mono
        (fun _ he => he.symm))
    have cb : Tendsto (fun q : I × X => p q.2) l (𝓝 (p x)) :=
      (p.continuous.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply h x
    apply di_secants hc hi ca cb (fun q => q.1.val⁻¹)
    apply (H.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [mem,e] with q hq eq
    rw [eq]
    simp only [F,add_sub_cancel_left,inv_smul_smul₀ hq.1]
  have ho := (isClosedMap_fst_of_compactSpace (closure S) isClosed_closure).isOpen_compl
  have hz : (0 : I) ∈ (Prod.fst '' closure S)ᶜ := by
    rintro ⟨⟨t,x⟩,hx,ht⟩
    change t = 0 at ht
    subst t
    exact out x hx
  filter_upwards [ho.eventually_mem hz] with t ht
  exact fun he x hx => ht ⟨(t,x),subset_closure (show (t,x) ∈ S from ⟨he,hx⟩),rfl⟩
end

section
variable {P : Pair.{0}} (p : C(P.space,TM M)) (T : Tube i C) (U : Tube i D)

abbrev pulledTube (P : Pair.{0}) (p : C(P.space,TM M)) (T : Tube i C) :=
  pulledData P T.A (tubeBase p T)

def liftTube (v : (normalBundle p T).Total) (hv : normSq _ (normalMetric p T) v < 1) :
    Inside (relative T.A) :=
  ⟨⟨pullbackTotal T.E (tubeBase p T) v,hv.le⟩,fun h => h.elim hv.ne
    (not_sub T (p ((normalBundle p T).proj v)))⟩

lemma liftTube_cont {Y : Type} [TopologicalSpace Y] (v : Y → (normalBundle p T).Total)
    (hv : ∀ y, normSq _ (normalMetric p T) (v y) < 1) (c : Continuous v) :
    Continuous (fun y => liftTube p T (v y) (hv y)) :=
  (((pullbackTotal T.E (tubeBase p T)).continuous.comp c).subtype_mk _).subtype_mk _

def chartEval (x : Inside (relative (pulledTube P p T))) :=
  T.k (liftTube p T x.val.val (inside_lt _ x))

lemma chartEval_open (hp : Function.Injective p) (op : IsOpen (p '' P.subᶜ)) :
    IsOpenEmbedding (chartEval (P := P) p T) := by
  let S := T.j '' (p '' P.subᶜ)
  have o : IsOpen S := T.opened.isOpenMap _ op
  have s : S ⊆ T.P.subᶜ := by
    rw [← T.image]
    exact Set.image_subset_range _ _
  let Q := cut T.P S o
  let A := recut T.A o
  let u : C(P.space,Q.space) := tubeBase p T
  have hu : Function.Injective u := T.opened.injective.comp hp
  have face (x) : u x ∈ Q.sub ↔ x ∈ P.sub := by
    change T.j (p x) ∉ T.j '' (p '' P.subᶜ) ↔ _
    constructor
    · exact fun h => Classical.byContradiction fun hx => h ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rintro hx ⟨_,⟨y,hy,rfl⟩,eq⟩
    exact hy ((hp (T.opened.injective eq)).symm ▸ hx)
  have cover (y) (hy : y ∉ Q.sub) : ∃ x, u x = y := by
    obtain ⟨z,⟨x,hx,rfl⟩,rfl⟩ := (show y ∈ S from not_not.mp hy)
    exact ⟨x,rfl⟩
  obtain ⟨d,hd⟩ := diskProjection_homeo A u hu face cover
  have eq : chartEval (P := P) p T = T.k ∘ includeCut T.A o s ∘ d := by
    funext x
    exact congrArg T.k (Subtype.ext (hd x).symm)
  rw [eq]
  exact T.tube.comp ((includeCut_open T.A o s).comp d.isOpenEmbedding)

variable (e : (normalBundle p T).Iso (normalBundle p U))
abbrev move := radialTotal (normalMetric p T) (normalMetric p U) e

lemma move_cont {Y : Type} [TopologicalSpace Y] (v : Y → (normalBundle p T).Total)
    (hv : ∀ y, normSq _ (normalMetric p T) (v y) ≤ 1) (c : Continuous v) :
    Continuous (fun y => move p T U e (v y)) :=
  e.hom.continuous.comp (continuous_subtype_val.comp
    ((Koszul.radial_cont (normalMetric p T) (ThomIso.transfer e (normalMetric p U))).comp
      (c.subtype_mk hv)))

lemma move_inj : Function.Injective (move p T U e) := by
  let E := normalBundle p T
  let F := normalBundle p U
  let B := fun w : F.Total => E.point (F.proj w) (e.inv.linear _ (F.vector w))
  have left (v : E.Total) : B (transportTotal e v) = v := by
    change E.point (E.proj v) (e.inv.linear _ (e.hom.linear _ (E.vector v))) = _
    rw [e.left,Transport.point_vector]
  exact (Function.LeftInverse.injective left).comp
    (Function.LeftInverse.injective (Koszul.radial_left (normalMetric p T)
      (ThomIso.transfer e (normalMetric p U))))

def movedPoint (x : Inside (relative (pulledTube P p T))) :
    Inside (relative (pulledTube P p U)) :=
  let h : normSq _ (normalMetric p U) (move p T U e x.val.val) < 1 :=
    (radialTotal_norm e x.val.val).symm ▸ inside_lt _ x
  ⟨⟨_,h.le⟩,fun a => a.elim h.ne (fun b => x.property (Or.inr b))⟩

lemma movedPoint_inj : Function.Injective (movedPoint (P := P) p T U e) :=
  fun _ _ h => Subtype.ext (Subtype.ext (move_inj p T U e (congrArg (fun a => a.val.val) h)))

lemma movedPoint_cont : Continuous (movedPoint (P := P) p T U e) :=
  ((move_cont p T U e _ (fun x : Inside (relative (pulledTube P p T)) => x.val.property)
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
end

section
variable {P : Pair.{0}} (p : C(P.space,TM M)) (T : Tube i C) (U : Tube i D)
    {Y : Type} [TopologicalSpace Y]

lemma tubeExpansion (v : Y → (normalBundle p T).Total)
    (hv : ∀ y, normSq _ (normalMetric p T) (v y) < 1) (c : Continuous v) :
    ∃ H : C(I × Y,Ambient n), (∀ y, H (0,y) = derivative p T (v y)) ∧
      ∀ t : I, ∀ y (u : Inside (relative T.A)),
        u.val.val = pullbackTotal T.E (tubeBase p T) (scale _ t.val (v y)) →
        T.k u = di i (p ((normalBundle p T).proj (v y))) + t.val • H (t,y) := by
  obtain ⟨H,h⟩ := T.expansion
  let f := fun y => liftTube p T (v y) (hv y)
  have eq (w : (normalBundle p T).Total) :
      pullbackTotal T.E (tubeBase p T) w = T.E.point (T.j (p ((normalBundle p T).proj w)))
        ((normalBundle p T).vector w) := by
    obtain ⟨n,⟨⟨x,hx⟩,z⟩⟩ := w
    subst n
    rfl
  let G : C(I × Y,Ambient n) := ⟨fun q => H (q.1,f q.2),
    H.continuous.comp (continuous_fst.prodMk ((liftTube_cont p T v hv c).comp continuous_snd))⟩
  refine ⟨G,fun y => (h _ _ (f y) (eq _)).1,fun t y u hu => ?_⟩
  exact (h _ _ (f y) (eq _)).2 t u hu

def line (a b : Ambient n) (s : I) : Ambient n := (1 - s.val) • a + s.val • b

lemma line_shift (a b z : Ambient n) (r : ℝ) (s : I) :
    line (z + r • a) (z + r • b) s = z + r • line a b s := by
  unfold line
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,one_smul,
    smul_comm _ r,smul_comm s.val r,← smul_add]

variable (hc : Closed M) (hi : Embedded i) (hC : Splitting i C) (hD : Splitting i D)

lemma moved_transverse (v : (normalBundle p T).Total) (hv : (normalBundle p T).vector v ≠ 0)
    (s : I) :
    line (derivative p T v)
      (derivative p U (move p T U (normalIso p hc hi hC hD T U) v)) s ∉
      LinearMap.range (DD i (p ((normalBundle p T).proj v))) := by
  let e := normalIso p hc hi hC hD T U
  let E := normalBundle p T
  let x := E.proj v
  let r := Real.sqrt (normSq E (normalMetric p T) v /
    normSq E (ThomIso.transfer e (normalMetric p U)) v)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (Koszul.norm_pos _ _ hv) (Koszul.norm_pos _ _ hv))
  have eq : derivative p U (move p T U e v) =
      r • U.L (p x) (normalChange T U (p x) (E.vector v)) := by
    change U.L (p x) (normalChange T U (p x) ((r : ℂ) • E.vector v)) = _
    rw [map_smul,Complex.coe_smul,map_smul]
  change line _ (derivative p U (move p T U e v)) _ ∉ _
  rw [eq,line,smul_smul]
  apply segment_transverse hC hD T U (p x) _ hv
  by_cases hs : s.val = 0
  · simp [hs]
  exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2)
    (mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm hs)) hr)).ne'

open Filter
lemma scaledAvoid [CompactSpace Y] (v : Y → (normalBundle p T).Total)
    (hv : ∀ y, normSq _ (normalMetric p T) (v y) = 1/4) (c : Continuous v) :
    let e := normalIso p hc hi hC hD T U
    ∀ᶠ t : I in 𝓝 0, t.val ≠ 0 → ∀ y (a : Inside (relative T.A)) (b : Inside (relative U.A)),
      a.val.val = pullbackTotal T.E (tubeBase p T) (scale _ t.val (v y)) →
      b.val.val = pullbackTotal U.E (tubeBase p U) (scale _ t.val (move p T U e (v y))) →
      ∀ s, line (T.k a) (U.k b) s ∉ Set.range (di i) := by
  intro e
  let w := fun y => move p T U e (v y)
  have lt (y) : normSq _ (normalMetric p T) (v y) < 1 := by rw [hv]; norm_num
  have lt' (y) : normSq _ (normalMetric p U) (w y) < 1 :=
    lt_of_eq_of_lt (radialTotal_norm e _) (lt y)
  obtain ⟨F,f0,f1⟩ := tubeExpansion p T v lt c
  obtain ⟨G,g0,g1⟩ := tubeExpansion p U w lt' (move_cont p T U e v (fun y => (lt y).le) c)
  let H : C(I × Y × I,Ambient n) :=
    ⟨fun q => line (F (q.1,q.2.1)) (G (q.1,q.2.1)) q.2.2,by unfold line; fun_prop⟩
  let b : C(Y × I,TM M) := ⟨fun q => p ((normalBundle p T).proj (v q.1)),
    p.continuous.comp ((Transport.proj_cont _).comp (c.comp continuous_fst))⟩
  have ht (q : Y × I) : H (0,q) ∉ LinearMap.range (DD i (b q)) := by
    change line (F (0,q.1)) (G (0,q.1)) q.2 ∉ _
    rw [f0,g0]
    apply moved_transverse p T U hc hi hC hD
    intro h
    have he := (Koszul.norm_zero (normalMetric p T) _).mpr h
    rw [hv] at he
    norm_num at he
  filter_upwards [avoidTransverse hc hi b H ht] with t h
  intro ne y a d ha hd s
  rw [f1 t y a ha,g1 t y d hd]
  change line (di i (b (y,s)) + _) (di i (b (y,s)) + _) s ∉ _
  rw [line_shift]
  exact h ne (y,s)
end

section
variable {P : Pair.{0}} (p : C(P.space,TM M)) (T : Tube i C) (U : Tube i D)
  (hc : Closed M) (hi : Embedded i) (hC : Splitting i C) (hD : Splitting i D)

lemma nearZeroAvoid :
    let e := normalIso p hc hi hC hD T U
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Inside (relative (pulledTube P p T)),
      2 * rad (normalMetric p T) x.val.val < δ →
      (normalBundle p T).vector x.val.val ≠ 0 →
      ∀ s, line (chartEval p T x) (chartEval p U (movedPoint p T U e x)) s ∉ Set.range (di i) := by
  intro e
  let E := normalBundle p T
  let g := normalMetric p T
  let S := {v : Disk E g | normSq E g v.val = 1/4}
  let := Koszul.disk_compact E g
  have : CompactSpace S := isCompact_iff_compactSpace.mp
    (isClosed_eq ((Koszul.norm_cont E g).comp continuous_subtype_val) continuous_const).isCompact
  have ev := scaledAvoid p T U hc hi hC hD (fun y : S => y.val.val) (fun y => y.property)
    (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro x hx ne s
  let v := x.val.val
  have hp : 0 < 2 * rad g v := mul_pos (by norm_num) (Real.sqrt_pos.mpr (Koszul.norm_pos g v ne))
  let t : I := ⟨2 * rad g v,hp.le,(lt_min_iff.mp hx).2.le⟩
  have ht : t.val ≠ 0 := hp.ne'
  have hw : normSq E g (scale E t.val⁻¹ v) = 1/4 := by
    rw [Koszul.norm_scale,← rad_sq]
    change (2 * rad g v)⁻¹ ^ 2 * rad g v ^ 2 = _
    have hr : rad g v ≠ 0 := (Real.sqrt_pos.mpr (Koszul.norm_pos g v ne)).ne'
    field_simp
    <;> ring
  let y : S := ⟨⟨_,hw.le.trans (by norm_num)⟩,hw⟩
  have he : scale E t.val y.val.val = v :=
    Support.scale_scale _ _ _ (mul_inv_cancel₀ ht)
  have hd : dist t 0 < δ := by
    change dist t.val (0 : ℝ) < _
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hp.le]
    exact (lt_min_iff.mp hx).1
  refine h hd ht y (liftTube p T _ (inside_lt _ x))
    (liftTube p U _ (inside_lt _ (movedPoint p T U e x))) ?_ ?_ s
  · exact congrArg (pullbackTotal T.E (tubeBase p T)) he.symm
  · apply congrArg (pullbackTotal U.E (tubeBase p U))
    exact ((radialTotal_scale (k := g) (l := normalMetric p U) e y.val.val _ ht).symm.trans
      (congrArg (move p T U e) he)).symm

lemma tubeZero (z : TM M) (a : Inside (relative T.A))
    (ha : a.val.val = T.E.point (T.j z) 0) : T.k a = di i z := by
  obtain ⟨H,h⟩ := T.expansion
  have e := (h z 0 a ha).2 0 a (by rw [smul_zero]; exact ha)
  simpa using e

lemma chartZero (x : Inside (relative (pulledTube P p T)))
    (hx : (normalBundle p T).vector x.val.val = 0) :
    chartEval p T x = di i (p ((normalBundle p T).proj x.val.val)) := by
  apply tubeZero T
  obtain ⟨⟨⟨n,⟨⟨y,hy⟩,w⟩⟩,hw⟩,hs⟩ := x
  subst n
  change w = 0 at hx
  subst w
  rfl

lemma chartZeroBoth (e : (normalBundle p T).Iso (normalBundle p U))
    (x : Inside (relative (pulledTube P p T)))
    (hx : (normalBundle p T).vector x.val.val = 0) :
    chartEval p U (movedPoint p T U e x) = chartEval p T x := by
  rw [chartZero p T x hx]
  apply chartZero
  let E := normalBundle p T
  let r := Real.sqrt (normSq E (normalMetric p T) x.val.val /
    normSq E (ThomIso.transfer e (normalMetric p U)) x.val.val)
  change e.hom.linear _ ((r : ℂ) • E.vector x.val.val) = 0
  rw [hx,smul_zero,map_zero]
end

section
variable {P : Pair.{0}} (p : C(P.space,TM M)) (T : Tube i C) (U : Tube i D)
  (hc : Closed M) (hi : Embedded i) (hC : Splitting i C) (hD : Splitting i D)

def zeroSet (i : M → V n) (p : C(P.space,TM M)) : Set (OnePoint (Ambient n)) :=
  Set.range fun x => (↑(di i (p x)) : OnePoint (Ambient n))

lemma zero_compact (hi : Embedded i) : IsCompact (zeroSet i p) :=
  isCompact_range (OnePoint.continuous_coe.comp ((IndexNormal.smooth_di hi).continuous.comp p.continuous))

lemma zeroAbove (x : P.space) (hx : x ∉ P.sub) :
    ∃ y : Inside (relative (pulledTube P p T)),
      rad (normalMetric p T) y.val.val = 0 ∧ chartEval p T y = di i (p x) := by
  let E := normalBundle p T
  let g := normalMetric p T
  have hz : normSq E g (E.point x 0) = 0 := (Koszul.norm_zero _ _).mpr rfl
  have lt := hz.trans_lt zero_lt_one
  let y : Inside (relative (pulledTube P p T)) :=
    ⟨⟨_,lt.le⟩,fun h => h.elim lt.ne hx⟩
  exact ⟨y,by change Real.sqrt (normSq E g (E.point x 0)) = 0; rw [hz,Real.sqrt_zero],
    chartZero p T y rfl⟩

lemma largeDeformation {Q : Pair.{0}} (q : C(Q.space,TM M)) (hp : Function.Injective p)
    (op : IsOpen (p '' P.subᶜ)) (inc : Set.range q ⊆ p '' P.subᶜ) :
    let e := normalIso p hc hi hC hD T U
    ∃ (H : C(OnePoint (Ambient n) × I,OnePoint (Ambient n))) (V : Set (OnePoint (Ambient n))),
      IsOpen V ∧ zeroSet i q ⊆ V ∧ (∀ z, H (z,0) = z) ∧
      ∀ z (x : Inside (relative (pulledTube P p T))),
        (↑(chartEval p T x) : OnePoint (Ambient n)) ∈ V →
        (↑(chartEval p U (movedPoint p T U e x)) : OnePoint (Ambient n)) ∈ V →
        (H (z,1) = ↑(chartEval p U (movedPoint p T U e x)) ↔ z = ↑(chartEval p T x)) := by
  intro e
  let X := Inside (relative (pulledTube P p T))
  let j := chartEval p T
  let k := chartEval p U ∘ movedPoint p T U e
  have oj := chartEval_open p T hp op
  have ok := chartEval_open p U hp op
  have ck : Continuous k := ok.continuous.comp (movedPoint_cont p T U e)
  let G : C(X × I,OnePoint (Ambient n)) :=
    ⟨fun a => ↑(line (j a.1) (k a.1) a.2),OnePoint.continuous_coe.comp (by
      have cj : Continuous j := oj.continuous
      unfold line
      fun_prop)⟩
  obtain ⟨δ,hδ,hd⟩ := nearZeroAvoid p T U hc hi hC hD
  let S := {x : X | 2 * rad (normalMetric p T) x.val.val < δ}
  refine cutOff (fun x : X => ↑(j x)) (fun x : X => ↑(k x))
    (OnePoint.isOpenEmbedding_coe.comp oj)
    (OnePoint.coe_injective.comp (ok.injective.comp (movedPoint_inj p T U e)))
    (zeroSet i q) (zero_compact q hi) G ?_ ?_ S ?_ ?_ ?_
  · intro x
    change (↑(line (j x) (k x) 0) : OnePoint (Ambient n)) = ↑(j x)
    simp [line]
  · intro x
    change (↑(line (j x) (k x) 1) : OnePoint (Ambient n)) = ↑(k x)
    simp [line]
  · exact isOpen_lt (continuous_const.mul ((rad_cont _).comp
      (continuous_subtype_val.comp continuous_subtype_val))) continuous_const
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,hx,ex⟩ := inc (Set.mem_range_self y)
    obtain ⟨v,hv,ev⟩ := zeroAbove p T x hx
    exact ⟨v,by change 2 * _ < δ; rw [hv,mul_zero]; exact hδ,
      congrArg ((↑) : Ambient n → OnePoint (Ambient n)) (ev.trans (congrArg (di i) ex))⟩
  intro x hx s he
  by_cases h : (normalBundle p T).vector x.val.val = 0
  · have eq : k x = j x := chartZeroBoth p T U e x h
    have a : line (j x) (k x) s = j x := by
      rw [eq,line,← add_smul,sub_add_cancel,one_smul]
    change (↑(line (j x) (k x) s) : OnePoint (Ambient n)) ∈ _ at he
    rwa [a] at he
  obtain ⟨y,ey⟩ := he
  exact (hd x hx h s ⟨q y,OnePoint.coe_injective ey⟩).elim
end

section
open Filter
variable {P : Pair.{0}} (p : C(P.space,TM M)) (T : Tube i C) (U : Tube i D)

lemma smallChart {V : Set (OnePoint (Ambient n))} (o : IsOpen V) (h : zeroSet i p ⊆ V) :
    ∀ᶠ t : I in 𝓝 0, ∀ x : Inside (relative (pulledTube P p T)),
      (↑(chartEval p T (contractDisk _ t x)) : OnePoint (Ambient n)) ∈ V := by
  let E := normalBundle p T
  let g := normalMetric p T
  let := Koszul.disk_compact E g
  let v := fun a : I × Disk E g => scale E (min a.1.val (1/2)) a.2.val
  have cv : Continuous v := Koszul.scale_cont
    ((continuous_subtype_val.comp continuous_fst).min continuous_const)
    (continuous_subtype_val.comp continuous_snd)
  have hv (a) : normSq E g (v a) < 1 := by
    unfold v
    rw [Koszul.norm_scale]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) a.2.property) ?_
    exact pow_lt_one₀ (le_min a.1.property.1 (by norm_num))
      ((min_le_right _ _).trans_lt (by norm_num)) (by decide)
  let f := fun a => (↑(T.k (liftTube p T (v a) (hv a))) : OnePoint (Ambient n))
  have cf : Continuous f := OnePoint.continuous_coe.comp
    (T.tube.continuous.comp (liftTube_cont p T v hv cv))
  have closed := isClosedMap_fst_of_compactSpace _ (o.isClosed_compl.preimage cf)
  have hz : (0 : I) ∈ (Prod.fst '' (f ⁻¹' Vᶜ))ᶜ := by
    rintro ⟨⟨t,x⟩,hx,he⟩
    change t = 0 at he
    subst t
    apply hx
    apply h
    refine ⟨E.proj x.val,congrArg ((↑) : Ambient n → OnePoint (Ambient n)) ?_⟩
    symm
    apply tubeZero
    change pullbackTotal T.E (tubeBase p T) (scale E (min (0 : I).val (1/2)) x.val) = _
    rw [show min (0 : I).val (1/2 : ℝ) = 0 by norm_num,scale,Complex.ofReal_zero,zero_smul]
    rfl
  have hs : ∀ᶠ t : I in 𝓝 0, t.val < 1/2 :=
    continuous_subtype_val.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [closed.isOpen_compl.eventually_mem hz,hs] with t ht hlt
  intro x
  have eq : liftTube p T (v (t,x.val)) (hv _) =
      liftTube p T (contractDisk _ t x).val.val (inside_lt _ _) := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (pullbackTotal T.E (tubeBase p T))
      (congrArg (fun r => scale E r x.val.val) (min_eq_left hlt.le))
  by_contra hn
  apply ht
  refine ⟨(t,x.val),?_,rfl⟩
  change (↑(T.k (liftTube p T (v (t,x.val)) (hv _))) : OnePoint (Ambient n)) ∉ V
  rw [eq]
  exact hn

lemma moved_contract (e : (normalBundle p T).Iso (normalBundle p U))
    (t : I) (ht : t.val ≠ 0) (x : Inside (relative (pulledTube P p T))) :
    movedPoint p T U e (contractDisk _ t x) = contractDisk _ t (movedPoint p T U e x) :=
  Subtype.ext (Subtype.ext (radialTotal_scale e x.val.val t.val ht))
end

section
variable {P Q : Pair.{0}} (p : C(P.space,TM M)) (q : C(Q.space,TM M))
    (T : Tube i C) (U : Tube i D)
    (hc : Closed M) (hi : Embedded i) (hC : Splitting i C) (hD : Splitting i D)

def fiberMove (z : TM M) (v : T.E.Fiber (T.j z)) : U.E.Total :=
  let r := Real.sqrt (normSq T.E T.g (T.E.point (T.j z) v) /
    normSq U.E U.g (U.E.point (U.j z) (normalChange T U z v)))
  U.E.point (U.j z) (normalChange T U z ((r : ℂ) • v))

lemma liftSmall (inc : Set.range q ⊆ p '' P.subᶜ)
    (x : Inside (relative (pulledTube Q q T))) :
    ∃ y : Inside (relative (pulledTube P p T)),
      chartEval p T y = chartEval q T x ∧
      chartEval p U (movedPoint p T U (normalIso p hc hi hC hD T U) y) =
        chartEval q U (movedPoint q T U (normalIso q hc hi hC hD T U) x) := by
  obtain ⟨⟨⟨n,⟨⟨z,hz⟩,v⟩⟩,hv⟩,hs⟩ := x
  subst n
  obtain ⟨w,hw,eq⟩ := inc (Set.mem_range_self z)
  have hlt : normSq T.E T.g (T.E.point (T.j (q z)) v) < 1 :=
    lt_of_le_of_ne hv (fun h => hs (Or.inl h))
  obtain ⟨v',a,b⟩ : ∃ v' : T.E.Fiber (T.j (p w)),
      T.E.point (T.j (p w)) v' = T.E.point (T.j (q z)) v ∧
      fiberMove T U (p w) v' = fiberMove T U (q z) v := by
    rw [eq]
    exact ⟨v,rfl,rfl⟩
  let u := (normalBundle p T).point w v'
  have lt : normSq _ (normalMetric p T) u < 1 := by
    change normSq T.E T.g (T.E.point (T.j (p w)) v') < 1
    rw [a]
    exact hlt
  let y : Inside (relative (pulledTube P p T)) :=
    ⟨⟨u,lt.le⟩,fun h => h.elim lt.ne hw⟩
  refine ⟨y,congrArg T.k (Subtype.ext (Subtype.ext a)),?_⟩
  apply congrArg U.k
  apply Subtype.ext
  apply Subtype.ext
  exact b
end

open Filter in
theorem compareViaLarger {P Q : Pair.{0}} (p : C(P.space,TM M)) (q : C(Q.space,TM M))
    (T : Tube i C) (U : Tube i D)
    (hc : Closed M) (hi : Embedded i) (hC : Splitting i C) (hD : Splitting i D)
    (hp : Function.Injective p) (op : IsOpen (p '' P.subᶜ)) (inc : Set.range q ⊆ p '' P.subᶜ) :
    let e := normalIso q hc hi hC hD T U
    let A := pulledTube Q q T
    let j := chartEval q T
    let k := chartEval q U ∘ movedPoint q T U e
    IsOpenEmbedding j → IsOpenEmbedding k →
    ∀ a b, ExtendsByZero (relative A) j a → ExtendsByZero (relative A) k b → a = b := by
  intro e A j k hj hk a b ha hb
  obtain ⟨H,V,oV,hV,h0,h1⟩ := largeDeformation p T U hc hi hC hD q hp op inc
  have near := (smallChart q T oV hV).and (smallChart q U oV hV)
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  obtain ⟨t,⟨ht,hu⟩,pos⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : I)))).and
    self_mem_nhdsWithin).exists
  have hpos : 0 < t.val := pos
  apply extensionSmall A j k hj hk ha hb t hpos H h0
  intro z x
  obtain ⟨y,hy,hy'⟩ := liftSmall p q T U hc hi hC hD inc (contractDisk A t x)
  have eq : chartEval p U (movedPoint p T U (normalIso p hc hi hC hD T U) y) =
      k (contractDisk A t x) := hy'
  have eq' : chartEval p T y = j (contractDisk A t x) := hy
  have hv : (↑(k (contractDisk A t x)) : OnePoint (Ambient n)) ∈ V := by
    unfold k
    rw [Function.comp_apply,moved_contract q T U e t hpos.ne']
    exact hu _
  rw [← eq,← eq']
  exact h1 z y (by rw [eq']; exact ht x) (by rw [eq]; exact hv)

lemma largerBase (hc : Closed M) (hi : Embedded i) (R : DiskChart T) :
    ∃ p : C(T.P.space,TM M), Function.Injective p ∧ IsOpen (p '' T.P.subᶜ) ∧
      Set.range (diskBaseMap R) ⊆ p '' T.P.subᶜ := by
  let s := fun (t : ℝ) (z : TM M) => (⟨z.1,t • z.2⟩ : TM M)
  have cd := IndexNormal.closedEmbedding hc hi
  have cs (t : ℝ) : Continuous (s t) := by
    apply cd.isEmbedding.isInducing.continuous_iff.mpr
    apply (cd.continuous.fst.prodMk (continuous_const (y := t) |>.smul cd.continuous.snd)).congr
    intro z
    exact Prod.ext rfl (map_smul (IndexNormalSpec.D i z.1) t z.2).symm
  let d : TM M ≃ₜ TM M :=
    { toFun := s 2
      invFun := s (2 : ℝ)⁻¹
      left_inv := by rintro ⟨x,v⟩; simp [s,smul_smul]
      right_inv := by rintro ⟨x,v⟩; simp [s,smul_smul]
      continuous_toFun := cs _
      continuous_invFun := cs _ }
  let q := diskBaseMap R
  have e : q '' T.P.subᶜ = {z | ‖(di i z).2‖ < 1} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact lt_of_le_of_ne (R.coord x).property (fun he => hx ((R.face x).mpr he))
    intro hz
    let x := R.coord.symm ⟨z,le_of_lt hz⟩
    have he : q x = z := congrArg Subtype.val (R.coord.apply_symm_apply _)
    refine ⟨x,?_,he⟩
    intro hx
    have h : ‖(di i (q x)).2‖ = 1 := (R.face x).mp hx
    rw [he] at h
    exact (ne_of_lt hz) h
  let p : C(T.P.space,TM M) := ⟨d ∘ q,d.continuous.comp q.continuous⟩
  have ep : p '' T.P.subᶜ = d '' {z | ‖(di i z).2‖ < 1} := by
    rw [← e,Set.image_image]
    rfl
  refine ⟨p,d.injective.comp (Subtype.val_injective.comp R.coord.injective),?_,?_⟩
  · rw [ep]
    exact d.isOpenMap _ (isOpen_lt cd.continuous.snd.norm continuous_const)
  rw [ep]
  rintro _ ⟨x,rfl⟩
  refine ⟨d.symm (q x),?_,d.apply_symm_apply _⟩
  change ‖IndexNormalSpec.D i (q x).1 ((2 : ℝ)⁻¹ • (q x).2)‖ < 1
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  have h : ‖IndexNormalSpec.D i (q x).1 (q x).2‖ ≤ 1 := (R.coord x).property
  linarith

lemma presents_eq (R : DiskChart T) (U : Tube i D)
    {j : Inside (relative (localData R U)) → Ambient n} (hj : Presents R U j) :
    j = chartEval (diskBaseMap R) U := by
  funext x
  obtain ⟨y,hy,h⟩ := hj.2 x
  exact h.trans (congrArg U.k (Subtype.ext hy))

/-- Changing the splitting, tube, theory and metric preserves the direct image. -/
theorem changeData : DirectImageIndependenceSpec.result := by
  apply ofRadialComparison
  intro M hc n i hi C D hC hD T U R J hJ j k a b hj hk ha hb
  obtain ⟨p,hp,op,inc⟩ := largerBase hc hi R
  let q := diskBaseMap R
  let e := normalIso q hc hi hC hD T U
  have ej := presents_eq R T hj
  have ek : k ∘ J = chartEval q U ∘ movedPoint q T U e := by
    funext x
    exact (congrFun (presents_eq R U hk) (J x)).trans
      (congrArg (chartEval q U) (Subtype.ext (Subtype.ext (hJ x))))
  have oj := hj.1
  have ok := hk.1.comp J.isOpenEmbedding
  rw [ej] at oj ha
  rw [ek] at ok hb
  exact compareViaLarger p q T U hc hi hC hD hp op inc oj ok a b ha hb
end IndexGeometry.TOP05.DirectImageIndependence
