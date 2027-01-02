import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrderChange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_04

noncomputable section
namespace IndexGeometry.GEO12.OrderChange
namespace ParametrixProof
open JointExpansions.AN19 Bookkeeping MicrolocalInverse BundleCalculus TopologicalSpace Topology Set
set_option maxHeartbeats 1500000
variable {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q} {m : ℝ}
  {V : Opens (E n)} {a : Mat n q q}

private lemma uniformCone {S : Set (E n × E n)} (hc : IsCompact S)
    (he : ∀ z ∈ S, MatrixEllipticAt V m a z) :
    ∃ G, OpenCone V G ∧ S ⊆ G ∧ ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
      ∀ z ∈ G, r ≤ ‖z.2‖ → LeastSingularValueGe (a z) (c * rho z.2 ^ m) := by
  refine hc.induction_on (p := fun T => ∃ G, OpenCone V G ∧ T ⊆ G ∧
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ z ∈ G, r ≤ ‖z.2‖ →
      LeastSingularValueGe (a z) (c * rho z.2 ^ m)) ?_ ?_ ?_ ?_
  · exact ⟨∅,⟨isOpen_empty,by simp⟩,Subset.rfl,1,1,one_pos,one_pos,by simp⟩
  · rintro _ _ h ⟨G,hg,ht,hb⟩
    exact ⟨G,hg,h.trans ht,hb⟩
  · rintro _ _ ⟨G,hg,hg',c,r,hc,hr,f⟩ ⟨H,hh,hh',d,s,hd,hs,g⟩
    refine ⟨G ∪ H,⟨hg.1.union hh.1,?_⟩,union_subset_union hg' hh',min c d,max r s,
      lt_min hc hd,lt_max_of_lt_left hr,?_⟩
    · rintro z (hz|hz)
      · obtain ⟨h,k,l⟩ := hg.2 z hz
        exact ⟨h,k,fun t ht => .inl (l t ht)⟩
      · obtain ⟨h,k,l⟩ := hh.2 z hz
        exact ⟨h,k,fun t ht => .inr (l t ht)⟩
    · intro z hz h v hv
      have hp : 0 ≤ rho z.2 ^ m := Real.rpow_nonneg (by unfold rho; positivity) _
      rcases hz with hz|hz
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans (f z hz (max_le_iff.mp h).1 v hv)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans (g z hz (max_le_iff.mp h).2 v hv)
  · intro z hz
    obtain ⟨_,G,⟨hg,h⟩,hb⟩ := he z hz
    exact ⟨G,mem_nhdsWithin_of_mem_nhds (hg.1.mem_nhds h),G,hg,Subset.rfl,hb⟩

private lemma localInverse {x : E n} (hx : x ∈ V)
    (ha : EntrywiseSym (ClassicalSymbol V m) a)
    (he : ∀ z : E n × E n, z.1 ∈ V → z.2 ≠ 0 → MatrixEllipticAt V m a z) :
    ∃ W : Opens (E n), x ∈ W ∧ W ≤ V ∧ (∃ χ : TestSpace V, ∀ y ∈ W, χ y = 1) ∧ ∃ b : Mat n q q,
      EntrywiseSym (ClassicalSymbol V (-m)) b ∧
      RapidRemainders W ((W : Set _) ×ˢ {ξ | ξ ≠ 0}) a b := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (V.isOpen.mem_nhds hx)
  let S := Metric.closedBall x r ×ˢ Metric.sphere (0 : E n) 1
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hn : ∀ z ∈ S, ‖z.2‖ = 1 := fun z hz => by simpa using Metric.mem_sphere.mp hz.2
  have hpatch : InverseRecursion.Patch V m a S := by
    refine ⟨V.isOpen,?_,hc,hn,uniformCone hc ?_⟩
    · intro i j
      obtain ⟨_,_,h,_⟩ := ha i j
      exact h
    · intro z hz
      exact he z (hsub hz.1) (norm_pos_iff.mp (by rw [hn z hz]; norm_num))
  obtain ⟨_,b,_,hb,_,h⟩ := InverseRecursion.inverses hpatch
  obtain ⟨p,hp⟩ := principalOfClassical ha
  obtain ⟨_,hd,_⟩ := hb.2 p hp
  let W : Opens (E n) := ⟨Metric.ball x r,Metric.isOpen_ball⟩
  have hw : W ≤ V := Metric.ball_subset_closedBall.trans hsub
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := V) (isCompact_closedBall x r) hsub
  refine ⟨W,Metric.mem_ball_self hr,hw,⟨χ,fun y hy => (hχ y (Metric.ball_subset_closedBall hy)).self_of_nhds⟩,b,classicalOfPrincipal hd,shrinkRemainders hw ?_ ?_ h⟩
  · refine ⟨W.isOpen.prod (isOpen_ne_fun continuous_id continuous_const),?_⟩
    exact fun z hz => ⟨hz.1,hz.2,fun t ht => ⟨hz.1,smul_ne_zero ht.ne' hz.2⟩⟩
  · intro z hz
    exact ⟨Metric.ball_subset_closedBall hz.1,Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact direction_unit hz.2)⟩

variable {P : BundleKernel D R} {B C : BundleKernel R D}
private lemma compareInverse {J : BundleKernel D D} {F : BundleKernel R R}
    (hp : Proper m P) (hb : Proper (-m) B) (hc : Proper (-m) C)
    (hj : Proper 0 J) (hs : BundleCalculus.Smooth J) (hf : Proper 0 F)
    (hl : Error B P J) (hr : Error P C F)
    (w : PuncturedCotangent A) (hw : BundleRapidAt F w) :
    BundleRapidAt (difference C B) w := by
  obtain ⟨BP,hbp,ej⟩ := hl
  obtain ⟨PC,hpc,ef⟩ := hr
  obtain ⟨X,hx⟩ := (BundleCalculus.composition ((BundleCalculus.composition hb hp).2 BP hbp).1 hc).1
  obtain ⟨Y,hy⟩ := (BundleCalculus.composition hb ((BundleCalculus.composition hp hc).2 PC hpc).1).1
  obtain ⟨⟨BF,hbf⟩,lbf⟩ := BundleCalculus.composition hb hf
  obtain ⟨⟨JC,hjc⟩,ljc⟩ := BundleCalculus.composition hj hc
  have pbf : Proper (-m) BF := by simpa only [add_zero] using (lbf BF hbf).1
  have pjc : Proper (-m) JC := by simpa only [zero_add] using (ljc JC hjc).1
  have eq : difference C B = difference BF JC := by
    apply Parametrix.actionExt
    intro i j u v
    rw [difference_action,difference_action]
    exact inverseDifference hbp hpc ej ef hx hy hbf hjc i j u v
  have hjw : BundleRapidAt J w := by
    obtain ⟨i,hi⟩ := A.cover w.val.1
    exact (Conic.bundle.1 hj.2 w i hi).mpr fun j k =>
      LocalProduct.smoothRapidAt (hs.2 i j k) ((A.chart i).map_source hi) (w.property i hi)
  rw [eq]
  exact rapidDifference Conic.bundle pbf pjc w
    (rapidProduct MicroIdeal.product hb hf hbf (.inr hw))
    (rapidProduct MicroIdeal.product hj hc hjc (.inl hjw))

private lemma localClassical (hb : Proper (-m) B) (hc : Proper (-m) C)
    (i : A.Index) (hv : V ≤ patch A i)
    (hr : ∀ w ∈ liftCone A i ((V : Set _) ×ˢ {ξ | ξ ≠ 0}), BundleRapidAt (difference C B) w)
    (ha : Composition.LocalMatrixSymbol V (-m) (diagonalKernel C i) a)
    (hcl : EntrywiseSym (ClassicalSymbol V (-m)) a) (j k : Fin q) :
    HasLocalLeftSymbol V (-m) (diagonalKernel B i j k) (fun z => a z j k) ∧
      ClassicalSymbol V (-m) (fun z => a z j k) := by
  obtain ⟨L,⟨_,e⟩,ht,N,hN,hs⟩ := ha j k
  let T := restrictKernel V (diagonalKernel B i j k)
  have et : KernelRestriction (diagonalKernel B i j k) T := ⟨hv,fun φ => (restrictApply hv _ φ).symm⟩
  have hd := (properDifference hc hb).2
  have he : KernelRestriction (diagonalKernel (difference C B) i j k) (L-T) := by
    refine ⟨hv,fun φ => ?_⟩
    change diagonalKernel C i j k _ - diagonalKernel B i j k _ = L φ - T φ
    rw [e,et.2]
  have h : IsSmoothingKernel (L-T) := by
    apply MicroIdeal.localSmoothing (hd.2 i j k) he
    rintro ⟨x,ξ⟩ ⟨hx,hξ,hn⟩ hx'
    obtain ⟨w,hw,ew,ew'⟩ := realizeCoord ((A.chart i).map_target hx) hξ
    have ex : A.chart i w.val.1 = x := ew ▸ (A.chart i).right_inv hx
    apply hn
    have hh := (Conic.bundle.1 hd w i hw).mp (hr w ⟨hw,by rw [ex,ew']; exact ⟨hx',hξ⟩⟩) j k
    rwa [ex,ew'] at hh
  exact ⟨⟨T,et,ht,N,hN,by rw [show T-N = (L-N)-(L-T) by abel]; exact ProperCalculus.smoothing_sub hs h⟩,hcl j k⟩

theorem classicalParametrix {J : BundleKernel D D} (hp : Proper m P)
    (hcl : IsClassicalBundlePsi m P) (he : ∀ w, BundleEllipticAt m P w)
    (hb : Proper (-m) B) (hj : BundleProperlySupported J) (hs : BundleCalculus.Smooth J)
    (hl : Error B P J) : IsClassicalBundlePsi (-m) B := by
  refine ⟨hb.2.1,fun i j k => ⟨hb.2.2 i j k,?_⟩⟩
  intro x hx
  obtain ⟨U,a,hu,ha,hca⟩ := Change.common_symbols (hcl.2 i) hx
  let V := patch A i ⊓ U
  have hv : V ≤ patch A i := inf_le_left
  have ha' : Composition.LocalMatrixSymbol V m (diagonalKernel P i) a :=
    fun j k => restrictLeft inf_le_right (ha j k)
  have hm : ∀ z : E n × E n, z.1 ∈ V → z.2 ≠ 0 → MatrixEllipticAt V m a z := by
    rintro ⟨y,ξ⟩ hy hn
    obtain ⟨w,hw,ew,ew'⟩ := realizeCoord ((A.chart i).map_target (hv hy)) hn
    have ey : A.chart i w.val.1 = y := ew ▸ (A.chart i).right_inv (hv hy)
    have e := (Conic.bundle.2 hp.2 w i hw V a (ey.symm ▸ hy) hv ha').mp (he w)
    rwa [ey,ew'] at e
  obtain ⟨T,hxS,htv,⟨χ,hχ⟩,b,hb',rr⟩ := localInverse (V := V) (x := x) ⟨hx,hu⟩
    (fun j k => restrictClassical inf_le_right (hca j k)) hm
  obtain ⟨K,hK⟩ := compactModel htv χ hχ
    (b := b) (m := -m) (fun j k => by obtain ⟨_,_,h,_⟩ := hb' j k; exact h)
  obtain ⟨C,ec,pc,_,sc⟩ := Extension.extendModel R D i hv hK
  have hc : Proper (-m) C := ⟨pc,(Extension.orderOfModel R D i hv hK ec).1⟩
  obtain ⟨F,hf,ef,rf⟩ := realizeError InverseProductExpansion.error hp hc
    (htv.trans hv) (a := a) (fun j k => restrictLeft htv (ha' j k)) sc rr
  refine ⟨T,hxS,_,localClassical hb hc i (htv.trans hv) (fun w hw =>
    compareInverse hp hb hc ⟨hj,(smoothing J).mpr hs 0⟩ hs hf hl ef w (rf w hw))
    sc (fun j k => restrictClassical htv (hb' j k)) j k⟩

end ParametrixProof
open JointExpansions.AN19 Psi LocalCalculus EllipticRegularity
open private smoothDefect from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticRegularity

theorem classicalInverse {M : Manifold} {D : SmoothBundle M ℂ} {m : ℝ} {P : Action D D}
    (hM : Closed M) (hp : Elliptic m P) :
    ∃ G : Action D D, HasOrder (-m) G ∧ IsClassical (-m) G ∧
      Psi.Smoothing (G.comp P - LinearMap.id) ∧ Psi.Smoothing (P.comp G - LinearMap.id) := by
  obtain ⟨C⟩ := frames hM D D
  obtain ⟨K,hk,hcl,pk,he⟩ := EllipticRegularity.kernel hM hp C
  have hell : ∀ z, BundleEllipticAt m K z := fun z => (he z).choose_spec
  obtain ⟨B,pb,J,F,hj,sj,hf,sf⟩ := Parametrix.globalInverse pk hell
  have pj := proper hM (outerPair C (⟨C.src,fitsSrc C,C.src_change⟩ : Third C D)) J
  have cb := ParametrixProof.classicalParametrix pk hcl hell pb pj sj hj
  obtain ⟨W⟩ := BundleCalculus.cutoffs C.atlas
  obtain ⟨G,hg,_⟩ := action_of_regular (reversePair C) hM
    (BundleProductKernel.Local.regular pb.2) (BundleProductKernel.Local.dual_regular W pb)
  exact ⟨G,⟨reversePair C,B,hg,pb⟩,⟨reversePair C,B,hg,cb⟩,
    smoothDefect hM C hk hg ⟨J,sj,hj⟩,smoothDefect hM (reversePair C) hg hk ⟨F,sf,hf⟩⟩

end IndexGeometry.GEO12.OrderChange

namespace IndexGeometry.GEO12.OrderChange
open Psi Sobolev.Scale ExpandedFA.Fredholm C01_04 EllipticRegularity Quantize
open Set
set_option maxHeartbeats 1500000
variable {M : Manifold} {D : SmoothBundle M ℂ} {d : PositiveDensity M}
  {ν : Sobolev.DensityMeasure d} {h : D.Metric} {A : Sobolev.Partition D univ}
  {r s t : ℝ} {Q : Action D D}

lemma nullEq (hM : Closed M) (A : Sobolev.Partition D univ) (hs : Symmetric ν h Q) :
    ∀ v, Null ν h Q v ↔ v ∈ LinearMap.ker Q :=
  null_iff_adjoint hM A h h Q hs

lemma zeroIndex (hM : Closed M) (hq : Elliptic r Q) (hs : Symmetric ν h Q)
    (X : Sobolev.Scale.Model d A (s+r)) (Y : Sobolev.Scale.Model d A s) :
    ∃ L, ExtendsAction ν X Y Q L ∧ ∃ hf : IsFredholm L, fredholmIndex L hf = 0 := by
  obtain ⟨K,hK,_,_,_,H⟩ := (elliptic hM hq ν h h A A).2.2
  have e : K = LinearMap.ker Q := Submodule.ext fun v => (hK v).trans (nullEq hM A hs v)
  obtain ⟨Z⟩ := model_exists (d := d) hM A (-s)
  obtain ⟨_,_,_,_,L,_,_,_,_,hl,hf,_,_,_,hi⟩ := H s X Y Z
  exact ⟨L,hl,hf,by rw [hi,e,sub_self]⟩

theorem composition : Spec.composition := by
  intro M hM D T g d ν h A B m r Q P σ hq eq hs hp ep
  refine ⟨⟨_,LocalCalculus.composition hM hq hp,?_⟩,?_⟩
  · intro x ξ hx
    simp [radial,hx]
  intro s X Y Z
  obtain ⟨U,hu,fu,hi⟩ := zeroIndex hM eq hs X Y
  obtain ⟨V,hv,fv,_⟩ := fredholmMap hM ep ν Y Z
  have fw := isFredholm_comp U V fu fv
  exact ⟨U,V,hu,hv,fun f x hx => hv _ _ (hu f x hx),fu,fv,fw,
    by rw [fredholmIndex_comp U V fu fv fw,hi,add_zero]⟩

section Projection
variable {K : Submodule ℂ D.sections} {n : ℕ} {b : Module.Basis (Fin n) ℂ K}

variable {X : Sobolev.Scale.Model d A s} {Z : Sobolev.Scale.Model d A (-s)}

def coeff (p : DualData ν h X Z) (b : Module.Basis (Fin n) ℂ K) : X.V →ₗ[ℂ] K :=
  ∑ i, (innerSL ℂ (p.U (p.k (b i).val))).toLinearMap.smulRight (b i)

lemma coeff_apply (p : DualData ν h X Z) (x : X.V) :
    coeff p b x = ∑ i, inner ℂ (p.U (p.k (b i).val)) x • b i := by
  simp [coeff,LinearMap.sum_apply]

lemma coeff_left (p : DualData ν h X Z) (hb : ON ν h K b) (v : K) :
    coeff p b (p.j v.val) = v := by
  have e : (coeff p b).comp (p.j.comp K.subtype) = LinearMap.id := by
    apply b.ext
    intro i
    unfold ON at hb
    simp only [LinearMap.comp_apply,Submodule.subtype_apply,coeff_apply,p.pair,hb,
      LinearMap.id_apply]
    simp
  exact LinearMap.congr_fun e v

def Projects (ν : Sobolev.DensityMeasure d) (h : D.Metric)
    (b : Module.Basis (Fin n) ℂ K) (J : Action D D) :=
  ∀ f, J f = ∑ i, Sobolev.l2Pair ν h univ f.val (b i).val.val • (b i).val

lemma makeProjection (hM : Closed M) (A : Sobolev.Partition D univ)
    (ν : Sobolev.DensityMeasure d) (h : D.Metric) (b : Module.Basis (Fin n) ℂ K) :
    ∃ J, Projects ν h b J := by
  obtain ⟨Y⟩ := model_exists (d := d) hM A 0
  obtain ⟨W⟩ := model_exists (d := d) hM A (-0)
  obtain ⟨p⟩ := dualData hM ν h Y W
  refine ⟨K.subtype.comp ((coeff p b).comp p.j),fun f => ?_⟩
  simp only [LinearMap.comp_apply,coeff_apply,p.pair,map_sum,map_smul,Submodule.subtype_apply]

variable {J : Action D D}

lemma projExtension (p : DualData ν h X Z) (hJ : Projects ν h b J)
    {Y : Sobolev.Scale.Model d A t} {j : D.sections →ₗ[ℂ] Y.V}
    (hj : SmoothCoordinates ν Y j) :
    ∃ F : X.V →L[ℂ] Y.V, ExtendsAction ν X Y J F ∧
      ∀ x, F x = j (coeff p b x).val := by
  let F : X.V →L[ℂ] Y.V := ∑ i, (innerSL ℂ (p.U (p.k (b i).val))).smulRight (j (b i).val)
  have he (x : X.V) : F x = j (coeff p b x).val := by
    change F x = (j.comp K.subtype) _
    simp [F,coeff_apply]
  refine ⟨F,?_,he⟩
  intro f x hx
  rw [hj.2.2,← (p.hj.2.2 _ _).mp hx,he,hJ,coeff_apply]
  simp [p.pair]

lemma regularProj (hM : Closed M) (A : Sobolev.Partition D univ)
    (hJ : Projects ν h b J) : Regularizing ν A J := by
  intro s t X Y
  obtain ⟨Z⟩ := model_exists (d := d) hM A (-s)
  obtain ⟨W⟩ := model_exists (d := d) hM A (-t)
  obtain ⟨p⟩ := dualData hM ν h X Z
  obtain ⟨q⟩ := dualData hM ν h Y W
  obtain ⟨F,hf,_⟩ := projExtension p hJ q.hj
  exact ⟨F,hf⟩

lemma correctedIso (hM : Closed M) (hq : Elliptic r Q) (hs : Symmetric ν h Q)
    {b : Module.Basis (Fin n) ℂ (LinearMap.ker Q)} (hb : ON ν h _ b)
    (hJ : Projects ν h b J)
    (X : Sobolev.Scale.Model d A (s+r)) (Y : Sobolev.Scale.Model d A s) :
    ∃ e : X.V ≃L[ℂ] Y.V, ExtendsAction ν X Y (Q+J) e.toContinuousLinearMap := by
  obtain ⟨Z⟩ := model_exists (d := d) hM A (-s)
  obtain ⟨W⟩ := model_exists (d := d) hM A (-(s+r))
  obtain ⟨p⟩ := dualData hM ν h X W
  obtain ⟨q⟩ := dualData hM ν h Y Z
  obtain ⟨L,hl,hf,sm⟩ := fredholmMap hM hq ν X Y
  obtain ⟨F,hf',ef⟩ := projExtension p hJ q.hj
  obtain ⟨a,ha⟩ := kerEquiv q p.hj hl sm
  obtain ⟨e,he⟩ := cokerEquiv hM q hf (annihilator hM hq q p.hj hl
    (fun v => (nullEq hM A hs v).symm))
  have ey (y) : e (L.range.mkQ y) = coeff q b y := (he n b hb y).trans (coeff_apply q y).symm
  have zero (x) : coeff q b (L x) = 0 := by
    rw [← ey,show L.range.mkQ (L x) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩,map_zero]
  have inj : Function.Injective (L + F) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh := congrArg (coeff q b) hx
    rw [add_apply,ef,map_add,zero,zero_add,coeff_left q hb,map_zero] at hh
    rw [add_apply,ef,hh,Submodule.coe_zero,map_zero,add_zero] at hx
    obtain ⟨v,hv⟩ := a.surjective ⟨x,hx⟩
    have ex : p.j v.val = x := (ha v).symm.trans (congrArg Subtype.val hv)
    rw [← ex,coeff_left p hb] at hh
    rw [← ex,hh,Submodule.coe_zero,map_zero]
  have sur : Function.Surjective (L + F) := by
    intro y
    have mem : y - q.j (coeff q b y).val ∈ L.range := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change L.range.mkQ _ = 0
      apply e.injective
      rw [ey,map_sub,coeff_left q hb,sub_self,map_zero]
    obtain ⟨x,hx⟩ := mem
    change L x = y - q.j (coeff q b y).val at hx
    let v := coeff q b y - coeff p b x
    have hv : L (p.j v.val) = 0 := by rw [← ha]; exact (a v).property
    refine ⟨x + p.j v.val,?_⟩
    rw [add_apply,ef,map_add,hv,add_zero,map_add,coeff_left p hb,
      show coeff p b x + v = coeff q b y by unfold v; abel,hx,sub_add_cancel]
  refine ⟨ContinuousLinearEquiv.ofBijective (L+F) (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur),?_⟩
  intro f x hx
  rw [q.hj.2.2,LinearMap.add_apply,map_add,(q.hj.2.2 _ _).mp (hl f x hx),
    (q.hj.2.2 _ _).mp (hf' f x hx)]
  rfl
end Projection

lemma smoothBijective (hM : Closed M) (h : D.Metric)
    (iso : ∀ s (X : Sobolev.Scale.Model d A (s+r)) (Y : Sobolev.Scale.Model d A s),
      ∃ e : X.V ≃L[ℂ] Y.V, ExtendsAction ν X Y Q e.toContinuousLinearMap) :
    Function.Bijective Q := by
  obtain ⟨X⟩ := model_exists (d := d) hM A (0+r)
  obtain ⟨Y⟩ := model_exists (d := d) hM A 0
  obtain ⟨W⟩ := model_exists (d := d) hM A (-(0+r))
  obtain ⟨Z⟩ := model_exists (d := d) hM A (-0)
  obtain ⟨p⟩ := dualData hM ν h X W
  obtain ⟨q⟩ := dualData hM ν h Y Z
  obtain ⟨e,he⟩ := iso 0 X Y
  have eq (u) : q.j (Q u) = e (p.j u) :=
    (q.hj.2.2 _ _).mp (he u _ ((p.hj.2.2 _ _).mpr rfl))
  refine ⟨fun u v huv => p.hj.1 (e.injective (by rw [← eq,← eq,huv])),?_⟩
  intro f
  let x := e.symm (q.j f)
  suffices ∀ n : ℕ, (X.e.symm x).val ∈ Sobolev.H A n by
    obtain ⟨u,hu⟩ := ((regularity M hM ℂ D d ν A).2.1 _).mp this
    exact ⟨u,q.hj.1 ((eq u).trans (by rw [(p.hj.2.2 _ _).mp hu]; exact e.apply_symm_apply _))⟩
  intro n
  let t := max 0 ((n : ℝ)-r)
  have ht : 0 ≤ t := le_max_left _ _
  obtain ⟨U⟩ := model_exists (d := d) hM A (t+r)
  obtain ⟨V⟩ := model_exists (d := d) hM A t
  obtain ⟨a,ha⟩ := iso t U V
  obtain ⟨I,_,hi⟩ := model_inclusion X U (by linarith)
  obtain ⟨J,_,hj⟩ := model_inclusion Y V ht
  have l : ExtendsAction ν U Y Q (e.toContinuousLinearMap.comp I) := by
    intro u y hy
    exact he u (I y) (by rwa [hi])
  have k : ExtendsAction ν U Y Q (J.comp a.toContinuousLinearMap) := by
    intro u y hy
    rw [ContinuousLinearMap.comp_apply,hj]
    exact ha u y hy
  obtain ⟨j,_,hh⟩ := smoothMap hM ν V
  let z := a.symm (j f)
  have ez : I z = x := by
    apply e.injective
    change (e.toContinuousLinearMap.comp I) z = e (e.symm _)
    rw [uniqueExtension hM l k,e.apply_symm_apply,ContinuousLinearMap.comp_apply]
    change J (a (a.symm _)) = _
    rw [a.apply_symm_apply]
    exact ((q.hj.2.2 _ _).mp (by rw [hj]; exact (hh f _).mpr rfl)).symm
  rw [← ez,hi]
  exact (inclusion A (show (n:ℝ) ≤ t+r by have := le_max_right (0:ℝ) (n-r); unfold t; linarith)).1
    (U.e.symm z).property

lemma inverseExt {X : Sobolev.Scale.Model d A s} {Y : Sobolev.Scale.Model d A t}
    {e : X.V ≃L[ℂ] Y.V} (he : ExtendsAction ν X Y Q e.toContinuousLinearMap)
    (a : D.sections ≃ₗ[ℂ] D.sections) (ha : ∀ f, Q (a f) = f) (hM : Closed M) :
    ExtendsAction ν Y X a.toLinearMap e.symm.toContinuousLinearMap := by
  intro f y hy
  obtain ⟨i,_,hi⟩ := smoothMap hM ν X
  have hx := (hi (a f) _).mpr rfl
  have hq := he _ _ hx
  rw [ha] at hq
  have eq : e (i (a f)) = y := Y.e.symm.injective (Subtype.ext (regular_unique hq hy))
  change Regular ν (a f).val (X.e.symm (e.symm y)).val
  rwa [← eq,e.symm_apply_apply]

open scoped _root_.Manifold ContDiff
open Matrix
open LocalCalculus
section Radial
variable (g : RiemannianMetric M) {x : M}

lemma gramUnit (b : Frame M x) : IsUnit (Geometry.gram g x b) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have hz : Geometry.gram g x b *ᵥ (u-v) = 0 := by rw [mulVec_sub,huv,sub_self]
  let w := ∑ j, (u-v) j • b j
  have hw (i) : g.g x (b i) w = 0 := by
    simpa [w,Geometry.gram,mulVec,dotProduct,mul_comm] using congrFun hz i
  have he : w = 0 := by
    by_contra hn
    have h0 : g.g x w w = 0 := by
      conv => lhs; arg 1; unfold w
      simp [map_sum,LinearMap.sum_apply,hw]
    exact (g.positive x w hn).ne' h0
  apply sub_eq_zero.mp
  funext i
  simpa [w,Finsupp.single_apply] using congrArg (fun z => b.repr z i) he

def raiseIn (b : Frame M x) (ξ : Cotangent M x) :=
  ∑ i, ∑ j, ((Geometry.gram g x b)⁻¹ i j * ξ (b j)) • b i

lemma dual (b : Frame M x) (ξ : Cotangent M x) : g.g x (raiseIn g b ξ) = ξ := by
  let H := Geometry.gram g x b
  apply b.ext
  intro i
  rw [g.symm]
  have hm : (H *ᵥ (H⁻¹ *ᵥ fun j => ξ (b j))) i = ξ (b i) := by
    rw [mulVec_mulVec,H.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp (gramUnit g b)),one_mulVec]
  rw [← hm]
  simp only [raiseIn,map_sum,map_smul,smul_eq_mul,mulVec,dotProduct,H,Geometry.gram,
    Matrix.of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma dualPos {ξ : Cotangent M x} (hn : ξ ≠ 0) :
    0 < ξ (Geometry.sharp g x ξ) := by
  have e : g.g x (Geometry.sharp g x ξ) = ξ := dual g (Geometry.basis x) ξ
  have hne : Geometry.sharp g x ξ ≠ 0 := fun h => hn (by rw [← e,h,map_zero])
  simpa only [e] using g.positive x _ hne

open JointExpansions.AN19
def square (b : Frame M x) (z : E M.dim) :=
  ∑ i, ∑ j, ((Geometry.gram g x b)⁻¹ i j * z j) * z i

lemma square_eq (b : Frame M x) (ξ : Cotangent M x) :
    square g b (WithLp.toLp 2 (fun i => ξ (b i))) = ξ (Geometry.sharp g x ξ) := by
  have inj : Function.Injective (g.g x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    exact (g.positive x v hn).ne' (by rw [hv]; rfl)
  have eq : Geometry.sharp g x ξ = raiseIn g b ξ :=
    inj ((dual g (Geometry.basis x) ξ).trans (dual g b ξ).symm)
  rw [eq]
  simp [square,raiseIn]

lemma square_pos (b : Frame M x) {z : E M.dim} (hz : z ≠ 0) : 0 < square g b z := by
  let ξ : Cotangent M x := b.constr ℝ (fun i => z i)
  have eq : WithLp.toLp 2 (fun i => ξ (b i)) = z := by ext i; simp [ξ]
  rw [← eq,square_eq]
  exact dualPos g (fun h => hz (by rw [← eq,h]; rfl))

open scoped Matrix.Norms.Operator in
lemma gramSmooth (a : M) (hx : x ∈ chartDomain a) (i j : Fin M.dim) :
    ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞
      (fun y => (Geometry.gram g y (chartBasis a y))⁻¹ i j) x := by
  let L : (Fin M.dim → Fin M.dim → ℝ) →L[ℝ] Matrix (Fin M.dim) (Fin M.dim) ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  let R : Matrix (Fin M.dim) (Fin M.dim) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ i j)
  let F := fun y => Geometry.gram g y (chartBasis a y)
  let T := fun y i j => F y i j
  have ht : ContMDiffAt M.model 𝓘(ℝ, Fin M.dim → Fin M.dim → ℝ) ∞ T x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro u
    apply contMDiffAt_pi_module_iff.mpr
    intro v
    exact (g.smooth _ (isOpen_extChartAt_source a) _ _ (SymbolRules.chartFrame a u)
      (SymbolRules.chartFrame a v) x hx).contMDiffAt (extChartAt_source_mem_nhds' hx)
  have hi : ContDiffAt ℝ ∞ Ring.inverse (F x) := by
    obtain ⟨u,hu⟩ := gramUnit g (chartBasis a x)
    unfold F
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  have H : ContDiffAt ℝ ∞ (R ∘ Ring.inverse ∘ L) (T x) :=
    R.contDiff.contDiffAt.comp (T x) (ContDiffAt.comp (f := L) (T x) hi L.contDiff.contDiffAt)
  exact H.contMDiffAt.comp x ht

variable (C : Presentation D D)
def weight (i : C.atlas.Index) (r : ℝ) (z : E M.dim × E M.dim) : ℂ :=
  (Real.sqrt (square g (chartBasis (C.center i) (backPoint C i z.1)) z.2) ^ r : ℝ)

lemma weightSmooth (hM : Closed M) (i : C.atlas.Index) (r : ℝ) {z : E M.dim × E M.dim}
    (ht : z.1 ∈ patch C.atlas i) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (weight g C i r) z := by
  let B := fun t => chartBasis (C.center i) (backPoint C i t)
  have h (j k) : ContDiffAt ℝ ∞ (fun t => (Geometry.gram g _ (B t))⁻¹ j k) z.1 :=
    ((gramSmooth g _ (C.domain i _ (back_mem C i ht)).1.1 j k).comp _ (smoothBack C hM i ht)).contDiffAt
  have e (j : Fin M.dim) : ContDiffAt ℝ ∞ (fun y : E M.dim × E M.dim => y.2 j) z :=
    (EuclideanSpace.proj j : E M.dim →L[ℝ] ℝ).contDiff.contDiffAt.comp z contDiffAt_snd
  have H : ContDiffAt ℝ ∞ (fun y : E M.dim × E M.dim => square g (B y.1) y.2) z :=
    ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
      (((h j k).comp z contDiffAt_fst).mul (e k)).mul (e j)
  have hp := square_pos g (B z.1) hz
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    ((H.sqrt hp.ne').rpow_const_of_ne (Real.sqrt_pos.mpr hp).ne')

lemma weight_eq (i : C.atlas.Index) (r : ℝ) (hx : C.base x ∈ (C.atlas.chart i).source)
    (ξ : Cotangent M x) :
    weight g C i r (C.atlas.chart i (C.base x),covector C i x ξ) =
      ((Real.sqrt (ξ (Geometry.sharp g x ξ)) ^ r : ℝ) : ℂ) := by
  unfold weight
  dsimp only
  erw [back_chart C i hx,covector,square_eq]

lemma weight_change (hM : Closed M) (i j : C.atlas.Index) (r : ℝ)
    (t) (ht : t ∈ overlap C.atlas i j) (z : E M.dim) :
    weight g C i r (transition C.atlas i j t,cotangentTransition C.atlas i j t z) =
      weight g C j r (t,z) := by
  let x := backPoint C j t
  have hj := back_mem C j ht.1
  have hx : C.base x = (C.atlas.chart j).symm t := C.base.apply_symm_apply _
  have hi : C.base x ∈ (C.atlas.chart i).source := hx.symm ▸ ht.2
  let ξ : Cotangent M x := (chartBasis (C.center j) x).constr ℝ (fun k => z k)
  have eq : covector C j x ξ = z := by ext k; simp [ξ,covector]
  have he : C.atlas.chart j (C.base x) = t := by rw [hx,(C.atlas.chart j).right_inv ht.1]
  have hc := covector_change C hM hi hj ξ
  rw [he,eq] at hc
  rw [hc,show transition C.atlas i j t = C.atlas.chart i (C.base x) by rw [hx]; rfl,
    weight_eq g C i r hi,← he,← eq,weight_eq g C j r hj]

lemma scalarSymbol (hM : Closed M) (D : SmoothBundle M ℂ) (r : ℝ) :
    HomogeneousSymbol r (radial g D r) := by
  obtain ⟨U⟩ := LocalCalculus.frames hM D D
  let C : Presentation D D := { U with dst := U.src, dst_change := U.src_change }
  let a : BundleCalculus.Field C.atlas D.rank D.rank :=
    fun i z => weight g C i r z • (1 : Matrix (Fin D.rank) (Fin D.rank) ℂ)
  refine ⟨C,a,⟨fun i => ⟨?_,?_⟩,?_⟩,?_⟩
  · intro u v t ht z hz c hc
    let b := chartBasis (C.center i) (backPoint C i t)
    have eq : square g b (c • z) = c^2 * square g b z := by
      simp only [square,Finset.mul_sum,PiLp.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp only [a,Matrix.smul_apply,smul_eq_mul,weight,Complex.real_smul]
    dsimp only [b] at eq
    rw [eq,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le,
      Real.mul_rpow hc.le (Real.sqrt_nonneg _),Complex.ofReal_mul,mul_assoc]
  · intro u v z hz
    exact ((weightSmooth g C hM i r hz.1 hz.2).mul
      (contDiffAt_const (c := (1 : Matrix (Fin D.rank) (Fin D.rank) ℂ) u v))).contDiffWithinAt
  · intro i j t ht z _
    simp only [a,weight_change g C hM i j r t ht,smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
    rfl
  · intro i x hx ξ hξ v
    change D.coord _ _ _ = Matrix.toLin' (weight g C i r
      (C.atlas.chart i (C.base x),covector C i x ξ) • 1) _
    rw [weight_eq g C i r hx]
    simp only [radial,LinearMap.smul_apply,LinearMap.id_apply,map_smul,Matrix.toLin'_apply,one_mulVec]

end Radial

section Pairing
open MeasureTheory
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma integrateChart (hM : Closed M) (ν : Sobolev.DensityMeasure d) (a : M)
    (F : M → ℂ) (hf : Continuous F) (hz : ∀ x ∉ chartDomain a, F x = 0) :
    (∫ x in univ, F x ∂ν.μ) = chartIntegral d a F := by
  let c := openChart hM a
  let f := F ∘ c.symm
  let w := fun y => ENNReal.ofReal (Sobolev.rho d a (c.symm y))
  have hw : AEMeasurable w (volume.restrict c.target) :=
    (((rho_smooth d a).continuousOn.comp c.continuousOn_symm c.mapsTo_symm).aemeasurable
      c.open_target.measurableSet).ennreal_ofReal
  have ht : ∀ᵐ y ∂volume.restrict c.target, w y < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hc : AEMeasurable c (ν.μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have eq : Measure.map c (ν.μ.restrict c.source) = (volume.restrict c.target).withDensity w :=
    ν.formula a
  have hg : AEStronglyMeasurable f (Measure.map c (ν.μ.restrict c.source)) := by
    rw [eq]
    exact (hf.comp_continuousOn c.continuousOn_symm |>.aestronglyMeasurable
      c.open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have ef : f ∘ c =ᵐ[ν.μ.restrict c.source] F := by
    filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
    exact congrArg F (c.left_inv hx)
  rw [Measure.restrict_univ,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.source) hz,
    ← integral_congr_ae ef]
  change (∫ x in c.source, f (c x) ∂ν.μ) = ∫ y in c.target,
    d.value (c.symm y) (chartBasis a (c.symm y)) • f y
  rw [← integral_map hc hg,eq,integral_withDensity_eq_integral_toReal_smul₀ hw ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.open_target.measurableSet] with y hy
  have hx := c.map_target hy
  dsimp only [w]
  rw [ENNReal.toReal_ofReal (rho_pos d a hx).le,rho_adapted d a hx]
  rfl

lemma pairChart (hM : Closed M) (ν : Sobolev.DensityMeasure d) (h : D.Metric) (a : M)
    (u v : D.sections) (hs : sectionSupport u ⊆ chartDomain a ∨ sectionSupport v ⊆ chartDomain a) :
    Sobolev.l2Pair ν h univ u.val v.val =
      chartIntegral d a (fun x => h.h x (u.val x) (v.val x)) := by
  apply integrateChart hM ν a
  · exact continuousOn_univ.mp (h.smooth _ isOpen_univ _ _ u.property v.property).continuousOn
  intro x hx
  have hz (w : D.sections) (hw : sectionSupport w ⊆ chartDomain a) : w.val x = 0 :=
    by_contra fun hn => hx (hw (subset_closure hn))
  rcases hs with hs|hs
  · rw [hz u hs,metric_zero]
  · rw [hz v hs,h.hermitian,metric_zero,star_zero]

lemma globalPair (hM : Closed M) (ν : Sobolev.DensityMeasure d) (h : D.Metric)
    (P Q : Action D D)
    (had : ∀ a b (s t : D.sections), sectionSupport s ⊆ chartDomain a →
      sectionSupport t ⊆ chartDomain b →
      chartIntegral d b (fun x => h.h x ((P s).val x) (t.val x)) =
        chartIntegral d a (fun x => h.h x (s.val x) ((Q t).val x))) (u v : D.sections) :
    Sobolev.l2Pair ν h univ (P u).val v.val = Sobolev.l2Pair ν h univ u.val (Q v).val := by
  obtain ⟨C⟩ := LocalCalculus.frames hM D D
  obtain ⟨A⟩ := partition_exists hM D
  obtain ⟨X⟩ := model_exists (d := d) hM A 0
  obtain ⟨Z⟩ := model_exists (d := d) hM A (-0)
  obtain ⟨p⟩ := dualData hM ν h X Z
  obtain ⟨I,s,hs,_,es⟩ := section_decomposition C hM u
  obtain ⟨J,t,ht,_,et⟩ := section_decomposition C hM v
  rw [← es,← et,← p.pair,← p.pair]
  simp only [map_sum,sum_inner,inner_sum,p.pair]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hi : sectionSupport (s i) ⊆ chartDomain (C.center i.val) :=
    fun x hx => (C.domain i.val x (hs i hx)).1.1
  have hj : sectionSupport (t j) ⊆ chartDomain (C.center j.val) :=
    fun x hx => (C.domain j.val x (ht j hx)).1.1
  rw [pairChart hM ν h _ _ _ (.inr hj),pairChart hM ν h _ _ _ (.inl hi)]
  exact had _ _ _ _ hi hj
end Pairing

open scoped ComplexConjugate
lemma conjugatePair (ν : Sobolev.DensityMeasure d) (h : D.Metric) (u v : D.sections) :
    conj (Sobolev.l2Pair ν h univ u.val v.val) = Sobolev.l2Pair ν h univ v.val u.val := by
  let : MeasurableSpace M := borel M
  unfold Sobolev.l2Pair
  rw [← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  exact (h.hermitian x _ _).symm

/-- Quantize the half power and form its formal adjoint times itself
(Joshi, Introduction to pseudo-differential operators, Prop. 11.11). -/
theorem quantization : Spec.quantization := by
  intro M hM D g d ν h r
  obtain ⟨B,hB⟩ := Quantize.quantize hM (scalarSymbol g hM D (r/2))
  obtain ⟨P,τ,hP,hτ,had⟩ := LocalCalculus.adjointIndependentCharts hM d h h hB
  have eq (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) (v : D.fiber x) :
      τ x ξ v = radial g D (r/2) x ξ v := by
    apply SymbolRules.metric_ext d h x x
    intro j
    rw [← hτ x ξ hn]
    simp only [radial,LinearMap.smul_apply,LinearMap.id_apply,h.linear]
    rw [h.hermitian x (_ • v) (SymbolRules.frameVector D x j x),h.linear,star_mul,
      ← h.hermitian,Complex.star_def,Complex.conj_ofReal,mul_comm]
  have ps : PrincipalSymbol r (P.comp B) (radial g D r) := by
    obtain ⟨C,K,a,ha,hk,hl,hr⟩ := LocalCalculus.composition hM hB hP
    rw [add_halves] at hk hl
    refine ⟨C,K,a,ha,hk,hl,?_⟩
    intro i x hx ξ hn v
    rw [← hr i x hx ξ hn v,LinearMap.comp_apply,eq x ξ hn]
    simp only [radial,LinearMap.smul_apply,LinearMap.id_apply,smul_smul,← Complex.ofReal_mul,
      ← Real.rpow_add (Real.sqrt_pos.mpr (dualPos g hn)),add_halves]
  refine ⟨P.comp B,ps,⟨_,ps,?_⟩,?_⟩
  · intro x ξ hn
    have nz : ((Real.sqrt (ξ (Geometry.sharp g x ξ)) ^ r : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (dualPos g hn)) _).ne'
    exact (LinearEquiv.smulOfNeZero ℂ (D.fiber x) _ nz).bijective
  · intro u v
    change Sobolev.l2Pair ν h univ (P (B u)).val v.val =
      Sobolev.l2Pair ν h univ u.val (P (B v)).val
    rw [← globalPair hM ν h B P had u (B v),← conjugatePair ν h v (P (B u)),
      ← globalPair hM ν h B P had v (B u),conjugatePair]

end IndexGeometry.GEO12.OrderChange


namespace IndexGeometry.GEO12.OrderChange.KernelProof
open JointExpansions.AN19.BundleProductSymbols hiding single
open JointExpansions.AN19 BundleCalculus TopologicalSpace MeasureTheory
open scoped ContDiff Topology
set_option maxHeartbeats 1800000
section
open MicrolocalInverse.Extension
variable {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q} {K : BundleKernel D R}

lemma smoothEntry (hk : BundleCalculus.Smooth K) (i j : A.Index) (a b : Fin q)
    (χ : TestSpace (patch A i)) (η : TestSpace (patch A j)) :
    Soft (piece (K.val i j a b) χ η) := by
  let U := rectangle (patch A i) (patch A j)
  suffices ∀ z ∈ U, RegularAt (K.val i j a b) z by
    obtain ⟨g,hg,eg⟩ := BundleProductSymbols.glue U.isOpen (Set.Subset.refl _) this
    exact smooth_piece U.isOpen hg eg (Set.prod_mono χ.tsupport_subset η.tsupport_subset)
  intro z hz
  by_cases e : (A.chart i).symm z.1 = (A.chart j).symm z.2
  · have h : z ∈ domain i i i j := ⟨⟨hz.1,(A.chart i).map_target hz.1⟩,
      hz.2,Set.mem_preimage.mpr (e ▸ (A.chart i).map_target hz.1)⟩
    choose g hg eg using hk.2 i
    let G := fun c d => density D R i j i 1 (g c d) a b c d
    have hs (c d) : ContDiffOn ℝ ∞ (G c d) (domain i i i j) := by
      have hj : ContDiffOn ℝ ∞ (fun z : E n × E n =>
          (absJacobian (transition A i i) z.1 : ℂ) *
          (absJacobian (transition A i j) z.2 : ℂ)) (domain i i i j) :=
        ((jacSmooth i i).comp contDiffOn_fst (fun _ h => h.1)).mul
          ((jacSmooth i j).comp contDiffOn_snd (fun _ h => h.2))
      have sub : Set.MapsTo (coord i i i j) (domain i i i j) (kernelDomain (patch A i)) :=
        fun _ h => ⟨(coordMaps i i i j h).1.1,(coordMaps i i i j h).2.1⟩
      apply (hj.mul (((hg c d).comp (coordSmooth i i i j) sub).mul
        ((MicrolocalInverse.Extension.weightSmooth D R i j i i a b c d).comp (coordSmooth i i i j)
          (fun _ h => coordMaps i i i j h)))).congr
      intro y hy
      simp only [G,density,Set.indicator_of_mem hy,Pi.one_apply,one_mul,Function.comp_apply]
    have ho := domainOpen i i i j
    refine ⟨_,fun z => ∑ c, ∑ d, G c d z,ho,h,
      ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => hs c d,?_⟩
    intro φ hφ
    obtain ⟨ψ,hψ,eq⟩ := K.glue i j i i a b φ hφ
    have hi (c d) := PositiveSquare.tested ho (hs c d) hφ
    rw [eq]
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun d _ => hi c d)]
    apply Finset.sum_congr rfl
    intro c _
    rw [integral_finsetSum _ (fun d _ => hi c d)]
    apply Finset.sum_congr rfl
    intro d _
    erw [eg c d (ψ c d)]
    apply cutIntegral D R i j i 1 _ a b c d φ (ψ c d)
    erw [hψ]
    funext y
    unfold cut weighted domain MicrolocalInverse.Extension.weight coord
    simp only [Pi.one_apply,one_mul]
    simp [Set.indicator,mul_right_comm]
  · obtain ⟨g,hg,eg⟩ := hk.1 i j a b
    exact ⟨_,g,awayOpen i j,⟨hz,e⟩,hg,eg⟩
end

open Psi LocalCalculus Quantize EllipticRegularity
open private Sample probe integ WT moveOut sumRows pieces entry probe_read readCut readVal
  adjointPair Transposable from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticRegularity
open private pairCLM pair_apply pair_comm TestBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {M : Manifold} {D : SmoothBundle M ℂ} {C : Presentation D D} {P : Action D D}
  {K : BundleKernel C.src C.dst}
lemma toLocal (ha : Acts C K P) (hk : BundleCalculus.Smooth K) : Blocks.LocalSmooth C C P := by
  intro i j a b χ η
  obtain ⟨H,⟨g,hg,eg⟩,_,e⟩ := (smoothEntry hk i j a b χ η).realize
  refine ⟨g,contDiffOn_univ.mp (by simpa [kernelDomain,Set.prod_univ] using hg),?_⟩
  intro u v f hs hf
  have h := congrFun (congrFun e u) v
  unfold piece kernelAction at h
  erw [eg,← BundleProductKernel.action_single,ha i j f hs _ hf] at h
  exact h

lemma fromLocal (ha : Acts C K P) (hl : Blocks.LocalSmooth C C P) : BundleCalculus.Smooth K := by
  have reg (i j : C.atlas.Index) (a b : Fin D.rank) (z) (hz : z ∈ rectangle (patch C.atlas i) (patch C.atlas j)) :
      RegularAt (K.val i j a b) z := by
    obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := patch C.atlas i)
      isCompact_singleton (Set.singleton_subset_iff.mpr hz.1)
    obtain ⟨η,hη⟩ := ProperAction.compact_cutoff (U := patch C.atlas j)
      isCompact_singleton (Set.singleton_subset_iff.mpr hz.2)
    obtain ⟨g,hg,eg⟩ := hl i j a b χ η
    have sub : rectangle (nearOne χ) (nearOne η) ≤ rectangle (patch C.atlas i) (patch C.atlas j) :=
      Set.prod_mono Set.inter_subset_left Set.inter_subset_left
    apply regular_of_products (show z.1 ∈ nearOne χ from ⟨hz.1,mem_interior_iff_mem_nhds.mpr (hχ _ rfl)⟩)
      (show z.2 ∈ nearOne η from ⟨hz.2,mem_interior_iff_mem_nhds.mpr (hη _ rfl)⟩) sub hg.contDiffOn
    intro v u
    obtain ⟨f,hs,hf⟩ := realizeTest C j b (clip η (widen le_top u))
    have e := eg (widen le_top u) (widen le_top v) f hs hf
    have h := ha i j f hs _ hf (BundleProductKernel.single a (clip χ (widen le_top v)))
    rw [BundleProductKernel.action_single] at h
    refine Eq.trans ?_ (h.trans e)
    rw [clip_one,clip_one]
    apply congrArg (K.val i j a b)
    ext t
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,sub⟩]
    rfl
  constructor
  · intro i j a b
    exact BundleProductSymbols.glue (MicrolocalInverse.Extension.awayOpen i j)
      (fun _ h => h.1) (fun z h => reg i j a b z h.1)
  · intro i a b
    obtain ⟨g,hg,eg⟩ := BundleProductSymbols.glue (kernelDomain (patch C.atlas i)).isOpen
      (Set.Subset.refl _) (reg i i a b)
    exact ⟨g,hg,fun φ => eg φ φ.tsupport_subset⟩

open BundleProductKernel (single)
variable (C : Presentation D D)
def ChartInput (j : C.atlas.Index) (u : Tests C.atlas j D.rank) (s : D.sections) :=
  sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source ∧
    ∀ x, C.base x ∈ (C.atlas.chart j).source → ∀ b,
      u b (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (s.val x) b

lemma inputExists (j : C.atlas.Index) (u : Tests C.atlas j D.rank) :
    ∃ s, ChartInput C j u s := by
  choose s hs es using fun b => realizeTest C j b (u b)
  refine ⟨∑ b, s b,?_,?_⟩
  · apply Set.Subset.trans _ (Set.iUnion_subset hs)
    apply closure_minimal _ (isClosed_iUnion_of_finite fun b => isClosed_closure)
    intro x hx
    by_contra hn
    have hz (b) : (s b).val x = 0 := by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨b,subset_closure h⟩)
    apply hx
    simp [Finset.sum_apply,hz]
  · intro x hx b
    simp only [Submodule.coe_sum,Finset.sum_apply,map_sum,← es _ x hx b,single]
    rw [Fintype.sum_eq_single b]
    · simp
    · intro c hc; simp [Ne.symm hc]

def draw (j : C.atlas.Index) (u : Tests C.atlas j D.rank) := (inputExists C j u).choose
lemma drawn (j : C.atlas.Index) (u : Tests C.atlas j D.rank) :
    ChartInput C j u (draw C j u) := (inputExists C j u).choose_spec

open scoped ComplexConjugate
lemma dualSingle {n q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q}
    (G : JointExpansions.AN19.HermitianMetric B) (μ : JointExpansions.AN19.PositiveDensity A)
    (i : A.Index) (a : Fin q) (v : TestSpace (patch A i)) :
    ∃ u, DualTest G μ i u (single a v) := by
  let W := FormalAdjoint.weight G μ i
  let f := fun b x => (W x)⁻¹ b a * conj (v x)
  have hs (b) : tsupport (f b) ⊆ tsupport v := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by simp [f,image_eq_zero_of_notMem_tsupport hn])
  have hd (b) : ContDiff ℝ ∞ (f b) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ patch A i
    · exact ((FormalAdjoint.invRegular G μ i b a).contDiffAt ((patch A i).isOpen.mem_nhds hx)).mul
        (Complex.conjCLE.toContinuousLinearMap.contDiff.comp v.contDiff).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (v.tsupport_subset (hs b h))))
  refine ⟨fun b => ⟨f b,hd b,v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hs b),
    (hs b).trans v.tsupport_subset⟩,?_⟩
  intro x hx b
  have e := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M b a)
    (Matrix.mul_nonsing_inv (W x) (isUnit_iff_ne_zero.mpr (FormalAdjoint.nonsing G μ i x hx)))
  have eq : (W x).mulVec (fun c => f c x) b = (1 : Matrix (Fin q) (Fin q) ℂ) b a * conj (v x) := by
    rw [← show (W x * (W x)⁻¹) b a = _ from e]
    simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,f,Finset.sum_mul,mul_assoc]
  have h := congrArg (starRingEnd ℂ) eq
  unfold W FormalAdjoint.weight at h
  rw [Matrix.smul_mulVec] at h
  change single a v b x = (μ.weight i x : ℂ) * conj ((G.gram i x).mulVec (fun c => f c x) b)
  by_cases he : b = a <;> simpa [single,Matrix.one_apply,he] using h.symm
variable {d : IndexGeometry.GEO12.PositiveDensity M}
  {ν : Sobolev.DensityMeasure d} {h : D.Metric}
lemma valuesSmooth (hM : Closed M) (j : C.atlas.Index) (w : D.sections) (a : Fin D.rank) :
    ContDiffOn ℝ ∞ (values C D j w a) (patch C.atlas j : Set _) := by
  intro y hy
  exact ((SymbolRules.coordSmooth w (C.domain j _ (back_mem C j hy)).1.2 a).comp y
      (smoothBack C hM j hy)).contDiffAt.contDiffWithinAt

lemma readPair (hM : Closed M) (ν : Sobolev.DensityMeasure d) (h : D.Metric)
    (j : C.atlas.Index) (b : Fin D.rank) (w : D.sections) :
    ∃ g : E M.dim → ℂ, ContDiffOn ℝ ∞ g (patch C.atlas j : Set _) ∧
      ∀ u : TestSpace (patch C.atlas j), Sobolev.l2Pair ν h Set.univ
        (draw C j (single b u)).val w.val = testPairing g u := by
  let G := localMetric C hM h
  let μ := localDensity C hM d
  let W := FormalAdjoint.weight G μ j
  let g := fun t => ∑ a, conj (values C D j w a t) * W t a b
  refine ⟨g,ContDiffOn.sum fun a _ =>
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (valuesSmooth C hM j w a)).mul
      (FormalAdjoint.regular G μ j a b),?_⟩
  intro u
  let s := draw C j (single b u)
  have hs := drawn C j (single b u)
  obtain ⟨v,hv⟩ := FormalAdjoint.dual G μ j (single b u)
  rw [← conjugatePair,pairChart hM ν h _ _ _ (.inr (show sectionSupport s ⊆ chartDomain (C.center j)
    from fun x hx => (C.domain j x (hs.1 hx)).1.1)),← pair_integral C hM d h j s w hs.1 _ v hs.2 hv]
  change conj (∑ a, testPairing (values C D j w a) (v a)) = _
  unfold testPairing
  rw [← integral_finsetSum _ (fun a _ => values_integrable C (fitsSrc C) j w a (v a)),← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ patch C.atlas j
  · simp only [map_sum,map_mul,FormalAdjoint.dual_apply G μ j _ v hv t ht,g,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      simp only [Matrix.mulVec,dotProduct,W]
      rw [Fintype.sum_eq_single b]
      · simp [single,mul_assoc]
      · intro c hc; simp [single,hc]
  · have hz (a) : v a t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht ((v a).tsupport_subset h))
    simp [hz,image_eq_zero_of_notMem_tsupport (show t ∉ tsupport u from fun h => ht (u.tsupport_subset h))]

def Pair (i : C.atlas.Index) (a : Fin D.rank) (v : TestSpace (patch C.atlas i)) :=
  pairSection C (fitsDst C) i (single a v)

lemma pairValue (i : C.atlas.Index) (a : Fin D.rank) (v : TestSpace (patch C.atlas i)) (f : D.sections) :
    Pair C i a v f = testPairing (values C D i f a) v := by
  change ∑ c, testPairing _ (single a v c) = _
  rw [Fintype.sum_eq_single a]
  · simp [single]
  · intro c hc; simp [single,hc,testPairing]

def Adjoints (ν : Sobolev.DensityMeasure d) (h : D.Metric) (P T : Action D D) :=
  ∀ f w, Sobolev.l2Pair ν h Set.univ (P f).val w.val =
    Sobolev.l2Pair ν h Set.univ f.val (T w).val

lemma transpose {T : Action D D} (hM : Closed M) (hp : Adjoints ν h P T)
    (i j : C.atlas.Index) (a b : Fin D.rank) (v : TestSpace (patch C.atlas i)) :
    ∃ g : E M.dim → ℂ, ContDiffOn ℝ ∞ g (patch C.atlas j : Set _) ∧
      ∀ u, Pair C i a v (P (draw C j (single b u))) = testPairing g u := by
  obtain ⟨t,ht⟩ := dualSingle (localMetric C hM h) (localDensity C hM d) i a v
  have hs := drawn C i t
  obtain ⟨g,hg,eg⟩ := readPair C hM ν h j b (T (draw C i t))
  refine ⟨g,hg,fun u => ?_⟩
  rw [← eg,← hp,pairChart hM ν h (C.center i) _ _ (.inr (fun x hx => (C.domain i x (hs.1 hx)).1.1))]
  exact pair_integral C hM d h i _ _ hs.1 _ _ hs.2 ht

end IndexGeometry.GEO12.OrderChange.KernelProof

namespace IndexGeometry.GEO12.OrderChange.KernelProof
open JointExpansions.AN19 BundleCalculus TopologicalSpace MeasureTheory
open scoped ContDiff Topology
open Psi LocalCalculus Quantize EllipticRegularity
set_option maxHeartbeats 1800000
variable {M : Manifold} {D : SmoothBundle M ℂ} {C : Presentation D D} {P T : Action D D}
  {d : IndexGeometry.GEO12.PositiveDensity M} {ν : Sobolev.DensityMeasure d} {h : D.Metric}

open BundleProductKernel BundleProductKernel.Extension
open private identityKernel identityKernelAction from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_03
open private common common_le transferMap tensor_pull pull_formula from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleProductKernel
variable (C)
def unitK := identityKernel (MicrolocalInverse.LocalProduct.null C.src)
lemma unitEval (i j : C.atlas.Index) (u : Tests C.atlas j D.rank) (v : Tests C.atlas i D.rank)
    {f : D.sections} (hf : ChartInput C j u f) :
    bundleKernelAction (unitK C) i j u v = pairSection C (fitsDst C) i v f := by
  rw [unitK,identityKernelAction]
  exact Finset.sum_congr rfl fun a _ => testPairing_eq (v a) fun _ ht =>
    components_eq C j f hf.1 u hf.2 i ht a

lemma drawSum (hM : Closed M) (j : C.atlas.Index) (u : Tests C.atlas j D.rank)
    {f : D.sections} (hf : ChartInput C j u f) :
    ∑ b, draw C j (single b (u b)) = f := by
  apply output_ext C hM
  intro i v
  change pairSection C (fitsDst C) i v _ = pairSection C (fitsDst C) i v f
  rw [map_sum,← unitEval C i j u v hf,← split_input]
  exact Finset.sum_congr rfl fun b _ => (unitEval C i j _ v (drawn C _ _)).symm

lemma outputChange (hM : Closed M) {i k : C.atlas.Index} {a : Fin D.rank}
    {v : TestSpace (patch C.atlas i)} {w : Tests C.atlas k D.rank}
    (hv : tsupport v ⊆ overlap C.atlas k i) (hw : OutTest C.dst i k a v w)
    (s : D.sections) :
    Pair C i a v s = pairSection C (fitsDst C) k w s := by
  let H := reversePair C
  obtain ⟨J,t,ht,_,e⟩ := section_decomposition H hM s
  rw [← e,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨u,hu⟩ := input_tests H hM j.val _ (ht j)
  exact (unitEval H i j.val u (single a v) ⟨ht j,hu⟩).symm.trans
    ((output_change (unitK H) hv hw _ u).trans (unitEval H k _ u w ⟨ht j,hu⟩))

lemma inputChange (hM : Closed M) {j l : C.atlas.Index} {b : Fin D.rank}
    {u : TestSpace (patch C.atlas j)} {z : Tests C.atlas l D.rank}
    (hu : tsupport u ⊆ overlap C.atlas l j) (hz : InTest C.src j l b u z) :
    draw C j (single b u) = draw C l z := by
  apply output_ext C hM
  intro i v
  exact (unitEval C i j _ v (drawn C _ _)).symm.trans
    ((input_change (unitK C) hu hz _ v).trans (unitEval C i l z v (drawn C _ _)))

lemma splitPair (i : C.atlas.Index) (v : Tests C.atlas i D.rank) (s : D.sections) :
    ∑ a, Pair C i a (v a) s = pairSection C (fitsDst C) i v s := by
  exact Finset.sum_congr rfl fun a _ => pairValue C i a (v a) s

lemma distribution {n : ℕ} {U : Opens (E n)} {g : E n → ℂ}
    (hg : ContDiffOn ℝ ∞ g (U : Set _)) :
    ∃ f : DistributionSpace U, ∀ v, f v = testPairing g v := by
  refine ⟨TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume g,fun v => ?_⟩
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    (hg.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)]
  exact integral_congr_ae (.of_forall fun z => mul_comm (v z) (g z))

lemma makeEntries (hM : Closed M) (hp : Adjoints ν h P T)
    (i j : C.atlas.Index) (a b : Fin D.rank) :
    ∃ Q : Entry (patch C.atlas i) (patch C.atlas j), ∀ v u,
      Q (productTest v u) = Pair C i a v (P (draw C j (single b u))) := by
  apply separated_entry
  · intro u
    obtain ⟨f,hf⟩ := distribution (valuesSmooth C hM i (P (draw C j (single b u))) a)
    exact ⟨f,fun v => (hf v).trans (pairValue C i a v _).symm⟩
  · intro v
    obtain ⟨g,hg,eg⟩ := transpose C hM hp i j a b v
    obtain ⟨f,hf⟩ := distribution hg
    exact ⟨f,fun u => (hf u).trans (eg u).symm⟩

lemma actionKernel (hM : Closed M) (hp : Adjoints ν h P T) :
    ∃ K : BundleKernel C.src C.dst, Acts C K P := by
  choose Q eq using makeEntries C hM hp
  have test (i j : C.atlas.Index) (s) (u : Tests C.atlas j D.rank)
      (hs : ChartInput C j u s) (v : Tests C.atlas i D.rank) :
      ∑ a, ∑ b, Q i j a b (productTest (v a) (u b)) =
        pairSection C (fitsDst C) i v (P s) := by
    rw [← splitPair C]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [eq,← map_sum,drawSum C hM j u hs]
  refine ⟨⟨Q,?_⟩,fun i j s hs u hu v => test i j s u ⟨hs,hu⟩ v⟩
  intro i j k l a b φ hφ
  choose L hL using transferMap C.src C.dst (i,j) (k,l) a b
  let X := common C.atlas k i
  let Y := common C.atlas l j
  let ext : RectangleTest X Y →L[ℂ] RectangleTest (patch C.atlas i) (patch C.atlas j) :=
    TestFunction.monoCLM ℂ
  have val (f : RectangleTest X Y) : ⇑(ext f) = ⇑f := by
    have sub : rectangle X Y ≤ rectangle (patch C.atlas i) (patch C.atlas j) :=
      Set.prod_mono (common_le _ _ _) (common_le _ _ _)
    unfold ext
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,sub⟩]
  have law : (Q i j a b).comp ext = ∑ c, ∑ d, (Q k l c d).comp (L c d) := by
    apply entry_ext
    intro v u
    let v' : TestSpace (patch C.atlas i) := ⟨v,v.contDiff,v.hasCompactSupport,
      v.tsupport_subset.trans (common_le _ _ _)⟩
    let u' : TestSpace (patch C.atlas j) := ⟨u,u.contDiff,u.hasCompactSupport,
      u.tsupport_subset.trans (common_le _ _ _)⟩
    obtain ⟨w,hw⟩ := outTest C.dst i k a v' v.tsupport_subset
    obtain ⟨z,hz⟩ := inTest C.src j l b u' u.tsupport_subset
    have ev : ext (productTest v u) = productTest v' u' := TestFunction.ext (congrFun (val _))
    simp only [ContinuousLinearMap.comp_apply,ev,sum_apply,eq]
    rw [outputChange C hM v.tsupport_subset hw,inputChange C hM u.tsupport_subset hz,
      ← test k l _ z (drawn C l z) w]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
    exact TestFunction.ext (congrFun ((tensor_pull hw hz c d).symm.trans (hL c d (productTest v u)).symm))
  let f : RectangleTest X Y := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  refine ⟨fun c d => L c d f,fun c d => (hL c d f).trans
    (pull_formula (B := C.src) (R := C.dst) (i := i) (j := j) (k := k) (l := l)
      (a := a) (b := b) φ c d),?_⟩
  have he : ext f = φ := TestFunction.ext (congrFun (val f))
  simpa only [ContinuousLinearMap.comp_apply,he,sum_apply] using DFunLike.congr_fun law f

lemma drawUnique (hM : Closed M) {j : C.atlas.Index} {u : Tests C.atlas j D.rank}
    {s : D.sections} (hs : ChartInput C j u s) : draw C j u = s :=
  (drawSum C hM j u (drawn C j u)).symm.trans (drawSum C hM j u hs)

end IndexGeometry.GEO12.OrderChange.KernelProof

namespace IndexGeometry.GEO12.OrderChange.KernelProof
open JointExpansions.AN19 BundleCalculus TopologicalSpace MeasureTheory
open scoped ContDiff Topology
open Psi LocalCalculus Quantize EllipticRegularity
set_option maxHeartbeats 1800000
variable {M : Manifold} {D : SmoothBundle M ℂ} {C : Presentation D D} {P T : Action D D}
  {d : IndexGeometry.GEO12.PositiveDensity M} {ν : Sobolev.DensityMeasure d} {h : D.Metric}

open BundleProductKernel (single localPiece)
open JointExpansions.AN19.Fredholm (cutBy ambientTest)
open ClosedDuality (larger)
open private Sample probe integ WT moveOut sumRows pieces entry probe_read readCut readVal
  adjointPair Transposable from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticRegularity
open private pairCLM pair_apply pair_comm TestBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable (C)
lemma localizedTranspose (hM : Closed M) (hp : Adjoints ν h P T)
    {i j : C.atlas.Index} (a b : Fin D.rank)
    (χ : TestSpace (patch C.atlas i)) (η : TestSpace (patch C.atlas j)) :
    ∃ G : WT M.dim →L[ℂ] WT M.dim, Transposable G ∧
      ∀ u v f, Sample C b η u f → probe C a χ v (P f) = pairCLM u (G v) := by
  choose g hg eg using fun v : WT M.dim => transpose C hM hp i j a b (cutBy χ v)
  let L (v : WT M.dim) := ambientTest (localPiece η (g v) (hg v))
  let F (u : WT M.dim) := readCut C hM a χ (P (draw C j (single b (cutBy η u))))
  have hL : TestBound L := fun _ _ _ =>
    ⟨tsupport η,Set.subset_univ _,η.hasCompactSupport,fun v _ => tsupport_mul_subset_left⟩
  have hF : TestBound F := fun _ _ _ =>
    ⟨tsupport χ,Set.subset_univ _,χ.hasCompactSupport,fun u _ => inputCut_sup hM C _ _ _⟩
  have he (u v : WT M.dim) : probe C a χ v (P (draw C j (single b (cutBy η u)))) =
      pairCLM u (L v) := by
    refine (eg v (cutBy η u)).trans ?_
    rw [pair_apply]
    apply integral_congr_ae
    filter_upwards with t
    change g v t * (u t * η t) = η t * g v t * u t
    ring
  obtain ⟨G,hG,eG⟩ := adjointPair L F hL hF (by
    intro v u
    rw [← he,pair_comm v (F u)]
    exact probe_read C hM a χ _ v)
  refine ⟨G,hG,fun u v f hf => ?_⟩
  rw [eG,← he,drawUnique C hM (show ChartInput C j (single b (cutBy η u)) f from hf)]

lemma postLocal (hM : Closed M) (hp : Adjoints ν h P T)
    {S : Action D D} (hs : Blocks.LocalSmooth C C S) :
    Blocks.LocalSmooth C C (P.comp S) := by
  let := hM.1
  let : CompactSpace C.atlas.Base := C.base.compactSpace
  obtain ⟨L⟩ := ClosedDuality.localization C.atlas
  intro i j a b χ η
  choose G hG eG using fun l c => localizedTranspose C hM hp a c χ (larger (L.cut l))
  choose g hg eg using fun l c => entry C C hs c b (L.cut l) η
  choose w hw ew using fun l c => moveOut rfl (hG l c) (hg l c)
  obtain ⟨p,hp',ep⟩ := sumRows w hw
  refine ⟨p,hp',fun u v f hf ef => ?_⟩
  change probe C a χ v (P (S f)) = integ p u v
  obtain ⟨z,hz,ez⟩ := pieces C hM L (S f)
  rw [← hz,map_sum,map_sum,ep]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eG l c _ v _ (ez l c),ew,← eg l c u _ f ⟨hf,ef⟩]
  exact (pair_comm _ _).trans (probe_read C hM c (L.cut l) (S f) _).symm

lemma subLocal {S : Action D D} (hp : Blocks.LocalSmooth C C P)
    (hs : Blocks.LocalSmooth C C S) : Blocks.LocalSmooth C C (P-S) := by
  intro i j a b χ η
  obtain ⟨g,hg,eg⟩ := entry C C hp a b χ η
  obtain ⟨k,hk,ek⟩ := entry C C hs a b χ η
  refine ⟨g-k,hg.sub hk,fun u v f hf ef => ?_⟩
  change probe C a χ v (P f - S f) = integ (g-k) u v
  rw [map_sub,eg u v f ⟨hf,ef⟩,ek u v f ⟨hf,ef⟩]
  have hi (w : E M.dim × E M.dim → ℂ) (hw : ContDiff ℝ ∞ w) :
      Integrable (fun z => w z * (v z.1 * u z.2))
        ((euclideanVolume M.dim).prod (euclideanVolume M.dim)) := by
    unfold euclideanVolume
    apply Continuous.integrable_of_hasCompactSupport
    · exact hw.continuous.mul ((v.continuous.comp continuous_fst).mul (u.continuous.comp continuous_snd))
    · apply (v.hasCompactSupport.prod u.hasCompactSupport).of_isClosed_subset
        (isClosed_tsupport _)
      apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
      intro z hz
      change w z * (v z.1 * u z.2) ≠ 0 at hz
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hz)),
        subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hz))⟩
  unfold integ
  rw [← integral_sub (hi g hg) (hi k hk)]
  simp only [Pi.sub_apply,sub_mul]

open private preSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticRegularity
lemma preLocal {G : Action D D} {m : ℝ} (hM : Closed M) (hg : IsClassical m G)
    (hp : Blocks.LocalSmooth C C P) : Blocks.LocalSmooth C C (P.comp G) := by
  obtain ⟨K,_,_,hk,hc,_⟩ := LocalCalculus.transport hM hg (reversePair C)
  exact preSmooth C C hM rfl hp (Q := G)
    (.inr ⟨m,K,hk,hc.1,fun i a b => (hc.2 i a b).1⟩)

end IndexGeometry.GEO12.OrderChange.KernelProof

namespace IndexGeometry.GEO12.OrderChange.KernelProof
open JointExpansions.AN19 BundleCalculus TopologicalSpace MeasureTheory
open scoped ContDiff Topology
open Psi LocalCalculus Quantize EllipticRegularity
set_option maxHeartbeats 1800000
variable {M : Manifold} {D : SmoothBundle M ℂ} {C : Presentation D D} {P T : Action D D}
  {d : IndexGeometry.GEO12.PositiveDensity M} {ν : Sobolev.DensityMeasure d} {h : D.Metric}

open Sobolev.Scale C01_04
variable {Q J R G : Action D D} {n : ℕ}
  {b : Module.Basis (Fin n) ℂ (LinearMap.ker Q)}
open scoped ComplexConjugate
lemma projectionSymm (hM : Closed M) (A : Sobolev.Partition D Set.univ)
    (hj : Projects ν h b J) : Symmetric ν h J := by
  obtain ⟨Y⟩ := model_exists (d := d) hM A 0
  obtain ⟨W⟩ := model_exists (d := d) hM A (-0)
  obtain ⟨p⟩ := dualData hM ν h Y W
  intro u v
  rw [hj u,hj v,← p.pair,← p.pair]
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,p.pair,
    conjugatePair]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma inverseSymm (hM : Closed M) (A : Sobolev.Partition D Set.univ)
    (hq : Symmetric ν h Q) (hj : Symmetric ν h J)
    (hr : ∀ u, (Q+J) (R u) = u) : Symmetric ν h R := by
  obtain ⟨Y⟩ := model_exists (d := d) hM A 0
  obtain ⟨W⟩ := model_exists (d := d) hM A (-0)
  obtain ⟨p⟩ := dualData hM ν h Y W
  have hs : Symmetric ν h (Q+J) := by
    intro u v
    rw [← p.pair,← p.pair]
    simp only [LinearMap.add_apply,map_add,inner_add_left,inner_add_right,p.pair,hq u v,hj u v]
  intro u v
  simpa only [hr] using (hs (R u) (R v)).symm

lemma subtractAdjoint (hM : Closed M) (A : Sobolev.Partition D Set.univ)
    (hr : Symmetric ν h R) {m : ℝ} (hg : IsClassical m G) :
    ∃ B, Adjoints ν h (R-G) B := by
  obtain ⟨Y⟩ := model_exists (d := d) hM A 0
  obtain ⟨W⟩ := model_exists (d := d) hM A (-0)
  obtain ⟨p⟩ := dualData hM ν h Y W
  obtain ⟨C⟩ := frames hM D D
  obtain ⟨K,a,σ,hk,hc,ha,he,_⟩ := LocalCalculus.transport hM hg C
  have ps : PrincipalSymbol m G σ := ⟨C,K,a,hk,hc,ha,he⟩
  obtain ⟨B,_,_,_,had⟩ := LocalCalculus.adjointIndependentCharts hM d h h ps
  refine ⟨R-B,fun u v => ?_⟩
  rw [← p.pair,← p.pair]
  simp only [LinearMap.sub_apply,map_sub,inner_sub_left,inner_sub_right,p.pair,hr u v,globalPair hM ν h G B had]

lemma inverseError (hM : Closed M) (A : Sobolev.Partition D Set.univ)
    (hq : Symmetric ν h Q) (hb : ON ν h _ b) (hj : Projects ν h b J)
    (hl : ∀ u, R ((Q+J) u) = u) :
    R-G = (J.comp (Q.comp G - LinearMap.id)).comp G - R.comp (Q.comp G - LinearMap.id) := by
  have jq (u) : J (Q u) = 0 := by
    rw [hj]
    apply Finset.sum_eq_zero
    intro i _
    rw [(nullEq hM A hq (b i).val).mpr (b i).property u,zero_smul]
  have qj (u) : Q (J u) = 0 := by
    rw [hj,map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,show Q (b i).val = 0 from (b i).property,smul_zero]
  have jj (u) : J (J u) = J u := by
    obtain ⟨Y⟩ := model_exists (d := d) hM A 0
    obtain ⟨W⟩ := model_exists (d := d) hM A (-0)
    obtain ⟨p⟩ := dualData hM ν h Y W
    have eq (v) : J v = (coeff p b (p.j v)).val := by
      rw [hj,coeff_apply]
      simp [p.pair]
    rw [eq,eq u,coeff_left p hb]
  have rj (u) : R (J u) = J u := by
    simpa only [LinearMap.add_apply,qj,jj,zero_add] using hl (J u)
  apply LinearMap.ext
  intro u
  have eq := hl (G u)
  rw [LinearMap.add_apply,map_add,rj] at eq
  change R u - G u = J (Q (G (G u)) - G u) - R (Q (G u) - u)
  rw [map_sub,jq,map_sub,show R (Q (G u)) = G u - J (G u) from eq_sub_of_add_eq eq]
  abel

end IndexGeometry.GEO12.OrderChange.KernelProof

namespace IndexGeometry.GEO12.OrderChange
open Psi Sobolev.Scale ExpandedFA.Fredholm C01_04 EllipticRegularity Quantize KernelProof
set_option maxHeartbeats 1800000

/-- For F = QG - I the inverse error is JFG - RF. The transposes of
J and R act continuously on localized tests, so the smooth kernel of F
remains smooth when J or R acts on the output variable. -/
lemma smoothInverseError {M : Manifold} {D : SmoothBundle M ℂ} {d : PositiveDensity M}
    {ν : Sobolev.DensityMeasure d} {h : D.Metric} {Q J R G : Action D D}
    {n : ℕ} {b : Module.Basis (Fin n) ℂ (LinearMap.ker Q)} {m : ℝ}
    (hM : Closed M) (A : Sobolev.Partition D Set.univ)
    (hq : Symmetric ν h Q) (hb : ON ν h _ b) (hj : Projects ν h b J)
    (hr : ∀ u, (Q+J) (R u) = u) (hl : ∀ u, R ((Q+J) u) = u)
    (hg : IsClassical m G) (hf : Smoothing (Q.comp G - LinearMap.id)) :
    Smoothing (R-G) := by
  have sj := projectionSymm hM A hj
  have sr := inverseSymm hM A hq sj hr
  obtain ⟨B,hB⟩ := subtractAdjoint hM A sr hg
  obtain ⟨C,K,hk,sk⟩ := hf
  obtain ⟨L,hl'⟩ := actionKernel C hM hB
  refine ⟨C,L,hl',fromLocal hl' ?_⟩
  have loc := toLocal hk sk
  have lj := postLocal C hM (show Adjoints ν h J J from sj) loc
  have lr := postLocal C hM (show Adjoints ν h R R from sr) loc
  rw [inverseError (G := G) hM A hq hb hj hl]
  exact subLocal C (preLocal C hM hg lj) lr

theorem classicalCorrection : Spec.classicalCorrection := by
  intro M hM D d ν h A r Q hq hs
  obtain ⟨K,hK,_,fd,⟨n,b,hb⟩,_⟩ := (elliptic hM hq ν h h A A).2.2
  have eq : K = LinearMap.ker Q := Submodule.ext fun v => (hK v).trans (nullEq hM A hs v)
  subst K
  obtain ⟨J,hJ⟩ := makeProjection hM A ν h b
  have reg : Regularizing ν A J := regularProj hM A hJ
  have iso := fun s => correctedIso (A := A) (s := s) hM hq hs hb hJ
  let a := (LinearEquiv.ofBijective (Q+J) (smoothBijective hM h iso)).symm
  have ha (f) : (Q+J) (a f) = f := a.symm_apply_apply f
  obtain ⟨G,hg,hcl,hl,hr⟩ := classicalInverse hM hq
  refine ⟨nullEq hM A hs,fd,J,a.toLinearMap,G,⟨n,b,hb,hJ⟩,reg,hg,hcl,hr,hl,?_,
    smoothInverseError hM A hs hb hJ ha (fun u => a.apply_symm_apply u) hcl hr,?_⟩
  · intro u v X Y
    let t := v-r
    obtain ⟨U⟩ := model_exists (d := d) hM A (u+r)
    obtain ⟨V⟩ := model_exists (d := d) hM A t
    obtain ⟨L,hL⟩ := orderMapping hM hg ν X U (by ring)
    obtain ⟨F,hF⟩ := reg U V
    obtain ⟨B,hB,_⟩ := Quantize.compact hM ν X V (.inl hr)
    obtain ⟨e,he⟩ : ∃ e : Y.V ≃L[ℂ] V.V, ExtendsAction ν Y V (Q+J) e.toContinuousLinearMap := by
      have aux (w : ℝ) (hw : w = t+r) (Z : Sobolev.Scale.Model d A w) :
          ∃ e : Z.V ≃L[ℂ] V.V, ExtendsAction ν Z V (Q+J) e.toContinuousLinearMap := by
        subst w
        exact iso t Z V
      exact aux v (by unfold t; ring) Y
    have hi := inverseExt he a ha hM
    have h0 : ExtendsAction ν X V (0 : Action D D) 0 := by
      obtain ⟨j,_,hj⟩ := smoothMap hM ν V
      intro f x _
      rw [hj]; simp
    have h1 : ExtendsAction ν X V (J.comp G) (F.comp L) := fun f x hx => hF _ _ (hL f x hx)
    have h2 := extensionSub hM ν X V (extensionSub hM ν X V h0 hB) h1
    have er : a.toLinearMap - G = a.toLinearMap.comp
        (0 - (Q.comp G - LinearMap.id) - J.comp G) := by
      apply LinearMap.ext
      intro f
      change a f - G f = a (0 - (Q (G f) - f) - J (G f))
      rw [show 0 - (Q (G f) - f) - J (G f) = f - a.symm (G f) by
            change _ = f - (Q (G f) + J (G f)); abel,map_sub,a.apply_symm_apply]
    rw [er]
    exact ⟨e.symm.toContinuousLinearMap.comp _,fun f x hx => hi _ _ (h2 f x hx)⟩
  · intro s X Y
    obtain ⟨e,he⟩ := iso s X Y
    exact ⟨zeroIndex hM hq hs X Y,e,he,inverseExt he a ha hM⟩

theorem correction : Spec.correction := by
  intro M hM D d ν h A r Q hq hs
  obtain ⟨hn,fd,J,R,G,hj,rj,hg,_,hr,hl,reg,_,iso⟩ := classicalCorrection hM ν h A hq hs
  exact ⟨hn,fd,J,R,G,hj,rj,hg,hr,hl,reg,iso⟩

end IndexGeometry.GEO12.OrderChange
