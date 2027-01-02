import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductFredholm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProductHomotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LimitFredholm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_01

noncomputable section
namespace IndexGeometry.GEO12.ProductFredholm
open CompactProduct LiftBundleGeometry Psi ProductSumApproximation ProductHomotopy
open Sobolev.Scale C01_04 ExpandedFA.Fredholm Set Filter CalkinSymbol OrderChange
open scoped Topology
set_option maxHeartbeats 1200000
variable {M : Manifold} {D T : SmoothBundle M ℂ} {d : PositiveDensity M}
  {ν : Sobolev.DensityMeasure d} {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ}
  {P : Action D T} {Q : Action T D} {k : T.Metric} {s : ℝ}

lemma canonical (hm : Closed M) (B : Sobolev.Partition T univ)
    (hn : ∀ v, Null ν k P v ↔ Q v = 0)
    [FiniteDimensional ℂ (T.sections ⧸ LinearMap.range P)]
    (he : Nonempty ((T.sections ⧸ LinearMap.range P) ≃ₗ[ℂ] LinearMap.ker Q)) :
    Function.Bijective ((LinearMap.range P).mkQ.comp (LinearMap.ker Q).subtype) := by
  obtain ⟨e⟩ := he
  let q := (LinearMap.range P).mkQ.comp (LinearMap.ker Q).subtype
  have inj : Function.Injective q := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have mem : v.val ∈ LinearMap.range P := (Submodule.Quotient.mk_eq_zero _).mp hv
    obtain ⟨f,hf⟩ := mem
    have h := (hn v.val).mpr v.property f
    rw [hf] at h
    exact Subtype.ext ((positivePair hm ν k B v.val).2 h)
  exact (LinearEquiv.ofInjectiveOfFinrankEq (K := ℂ) (V := ↥(LinearMap.ker Q)) (V' := T.sections ⧸ LinearMap.range P) q inj e.symm.finrank_eq).bijective

theorem factor : Spec.factor := by
  intro M hm D T P σ _ ep a
  obtain ⟨A⟩ := partition_exists hm D
  obtain ⟨B⟩ := partition_exists hm T
  obtain ⟨X⟩ := model_exists (d := a.δ) hm A (0+1)
  obtain ⟨Y⟩ := model_exists (d := a.δ) hm B 0
  obtain ⟨Z⟩ := model_exists (d := a.δ) hm B (-0)
  obtain ⟨K,hK,_,_,_,H⟩ := (elliptic hm ep a.μ a.h a.k A B).2.2
  obtain ⟨i,j,_,_,L,hi,hj,_,_,hl,hf,_,_,⟨b,_⟩,_⟩ := H 0 X Y Z
  obtain ⟨c⟩ := D01_01.smoothCokernel hm ep hl hf hi hj
  have hn := null_iff_adjoint hm A a.h a.k a.op a.adj
  have e : K = LinearMap.ker a.op := Submodule.ext fun v => (hK v).trans (hn v)
  have : FiniteDimensional ℂ (Y.V ⧸ L.range) := hf.2.2
  have : FiniteDimensional ℂ (T.sections ⧸ LinearMap.range P) := c.symm.finiteDimensional
  exact canonical hm B hn ⟨(c.trans b).trans (LinearEquiv.ofEq _ _ e)⟩

structure Comparison (ν : Sobolev.DensityMeasure d) (k : T.Metric) (P : Action D T)
    (Q : Action T D) (A : Sobolev.Partition D univ) (B : Sobolev.Partition T univ)
    (s : ℝ) where
  X : Sobolev.Scale.Model d A (s+1)
  Y : Sobolev.Scale.Model d B s
  i : D.sections →ₗ[ℂ] X.V
  j : T.sections →ₗ[ℂ] Y.V
  hi : SmoothCoordinates ν X i
  hj : SmoothCoordinates ν Y j
  L : X.V →L[ℂ] Y.V
  hl : ExtendsAction ν X Y P L
  hf : IsFredholm L
  smooth : ∀ x, L x = 0 → ∃ f : D.sections, Regular ν f.val (X.e.symm x).val
  ker : Nonempty (LinearMap.ker P ≃ₗ[ℂ] L.ker)
  coker : Nonempty ((Y.V ⧸ L.range) ≃ₗ[ℂ] LinearMap.ker Q)
  range : ∀ v, j v ∈ L.range ↔ ∀ w : LinearMap.ker Q, Sobolev.l2Pair ν k univ v.val w.val.val = 0

lemma compare (hm : Closed M) (h : D.Metric) (hn : ∀ v, Null ν k P v ↔ Q v = 0)
    (X : Sobolev.Scale.Model d A (s+1)) (Y : Sobolev.Scale.Model d B s)
    (L : X.V →L[ℂ] Y.V) (hl : ExtendsAction ν X Y P L) (hf : IsFredholm L)
    (hs : ∀ x, L x = 0 → ∃ f : D.sections, Regular ν f.val (X.e.symm x).val)
    (hd : ∀ y, L.adjoint y = 0 → ∃ v : T.sections, ∀ (f : T.sections) z,
        Regular ν f.val (Y.e.symm z).val →
        inner ℂ y z = Sobolev.l2Pair ν k univ f.val v.val) :
    ∃ C : Comparison ν k P Q A B s, fredholmIndex C.L C.hf = fredholmIndex L hf := by
  obtain ⟨Z⟩ := model_exists (d := d) hm B (-s)
  obtain ⟨W⟩ := model_exists (d := d) hm A (-(s+1))
  obtain ⟨p⟩ := dualData hm ν k Y Z
  obtain ⟨u⟩ := dualData hm ν h X W
  obtain ⟨a,_⟩ := kerEquiv p u.hj hl hs
  have eq (f) : p.j (P f) = L (u.j f) :=
    (p.hj.2.2 _ _).mp (hl f _ ((u.hj.2.2 f _).mpr rfl))
  have ann : ∀ z, (∀ x, inner ℂ (p.U z) (L x) = 0) ↔
      ∃ v : LinearMap.ker Q, p.k v.val = z := by
    intro z
    constructor
    · intro hz
      have zero : L.adjoint (p.U z) = 0 := by
        apply ext_inner_right ℂ
        intro x
        rw [ContinuousLinearMap.adjoint_inner_left,hz,inner_zero_left]
      obtain ⟨v,hv⟩ := hd _ zero
      have ev (f) := hv f (p.j f) ((p.hj.2.2 f _).mpr rfl)
      refine ⟨⟨v,(hn v).mp (fun f => (ev (P f)).symm.trans (by rw [eq,hz]))⟩,?_⟩
      apply p.U.injective
      apply ext_inner_right ℂ
      intro x
      refine congrFun (p.hj.2.1.equalizer
        ((continuous_const (y := p.U (p.k v))).inner continuous_id)
        ((continuous_const (y := p.U z)).inner continuous_id) ?_) x
      exact funext fun f => (p.pair f v).trans (ev f).symm
    · rintro ⟨v,rfl⟩ x
      refine congrFun (u.hj.2.1.equalizer
        ((continuous_const (y := p.U (p.k v.val))).inner L.continuous)
        (continuous_const (y := (0 : ℂ))) ?_) x
      funext f
      change inner ℂ _ (L (u.j f)) = 0
      rw [← eq,p.pair]
      exact (hn _).mpr v.property f
  obtain ⟨b,hb⟩ := cokerEquiv hm p hf ann
  have : FiniteDimensional ℂ (Y.V ⧸ L.range) := hf.2.2
  have : FiniteDimensional ℂ (LinearMap.ker Q) := b.finiteDimensional
  obtain ⟨n,basis,hb'⟩ := onExists hm p (LinearMap.ker Q)
  refine ⟨⟨X,Y,u.j,p.j,u.hj,p.hj,L,hl,hf,hs,⟨a⟩,⟨b⟩,?_⟩,rfl⟩
  intro v
  constructor
  · rintro ⟨x,hx⟩ w
    rw [← p.pair,← hx]
    exact (ann _).mpr ⟨w,rfl⟩ x
  intro hv
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply b.injective
  rw [map_zero,← Submodule.mkQ_apply,hb n basis hb']
  exact Finset.sum_eq_zero fun i _ => by rw [p.pair,hv,zero_smul]

lemma smoothLift (hm : Closed M) (C : Comparison ν k P Q A B 0)
    (all : ∀ r, Nonempty (Comparison ν k P Q A B r))
    (v : T.sections) (hv : C.j v ∈ C.L.range) : v ∈ LinearMap.range P := by
  obtain ⟨x,hx⟩ := hv
  change C.L x = C.j v at hx
  have reg : ∃ f : D.sections, Regular ν f.val (C.X.e.symm x).val := by
    apply ((regularity M hm ℂ D d ν A).2.1 _).mp
    intro n
    obtain ⟨R⟩ := all n
    obtain ⟨y,hy⟩ := (R.range v).mpr ((C.range v).mp ⟨x,hx⟩)
    change R.L y = R.j v at hy
    obtain ⟨a,_,ea⟩ := model_inclusion C.X R.X (by simp)
    obtain ⟨b,_,eb⟩ := model_inclusion C.Y R.Y (by simp)
    have comm : C.L.comp a = b.comp R.L := by
      apply EllipticRegularity.uniqueExtension hm (ν := ν) (P := P) (X := R.X) (Y := C.Y)
      · intro f z hz
        exact C.hl f (a z) (by rw [ea]; exact hz)
      intro f z hz
      rw [ContinuousLinearMap.comp_apply,eb]
      exact R.hl f z hz
    have e : C.j v = b (R.j v) := (C.hj.2.2 _ _).mp (by
      rw [eb]; exact (R.hj.2.2 _ _).mpr rfl)
    obtain ⟨f,hf⟩ := C.smooth (x-a y) (by
      rw [map_sub,← ContinuousLinearMap.comp_apply,comm,ContinuousLinearMap.comp_apply,hy,hx,e,sub_self])
    have ex : x = a (R.i f + y) := by
      have ee : C.i f = a (R.i f) := (C.hi.2.2 _ _).mp (by
        rw [ea]; exact (R.hi.2.2 _ _).mpr rfl)
      rw [map_add,← ee,(C.hi.2.2 _ _).mp hf,sub_add_cancel]
    rw [ex,ea]
    exact (Sobolev.Scale.inclusion A (show (n : ℝ) ≤ n+1 by linarith)).1 (R.X.e.symm _).property
  obtain ⟨f,hf⟩ := reg
  exact ⟨f,C.hj.1 (((C.hj.2.2 _ _).mp (C.hl f x hf)).trans hx)⟩

lemma quotient (hm : Closed M) (C : Comparison ν k P Q A B 0)
    (all : ∀ r, Nonempty (Comparison ν k P Q A B r)) :
    Nonempty ((T.sections ⧸ LinearMap.range P) ≃ₗ[ℂ] (C.Y.V ⧸ C.L.range)) := by
  let q := C.L.range.mkQ.comp C.j
  have ker : LinearMap.ker q = LinearMap.range P := by
    ext v
    change C.L.range.mkQ (C.j v) = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    refine ⟨smoothLift hm C all v,?_⟩
    rintro ⟨f,rfl⟩
    exact ⟨C.i f,((C.hj.2.2 _ _).mp (C.hl f _ ((C.hi.2.2 f _).mpr rfl))).symm⟩
  have hd : DenseRange q :=
    C.L.range.mkQ_surjective.denseRange.comp C.hj.2.1 C.L.range.continuous_mkQ
  have : IsClosed (C.L.range : Set C.Y.V) := C.hf.1
  have : FiniteDimensional ℂ (C.Y.V ⧸ C.L.range) := C.hf.2.2
  have sur : Function.Surjective q := by
    intro y
    change y ∈ (LinearMap.range q : Set (C.Y.V ⧸ C.L.range))
    rw [← (LinearMap.range q).closed_of_finiteDimensional.closure_eq]
    exact hd y
  rw [← ker]
  exact ⟨q.quotKerEquivOfSurjective sur⟩

open SymbolRules in
def bundleLength (h : D.Metric) : BundleNorm D where
  size := lengthAt h
  zero x := by
    have e : h.h x 0 0 = 0 := by simpa using h.linear x 0 0 0
    simp [lengthAt,e]
  pos x v hv := Real.sqrt_pos.mpr (h.positive _ _ hv)
  scale x t v := by
    let := fiberCore h x
    let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ) (F := D.fiber x)
    let := InnerProductSpace.Core.toNormedSpace (𝕜 := ℂ) (F := D.fiber x)
    exact norm_smul t v
  triangle := lengthAdd h
  cont a := by
    refine ContinuousOn.congr (f := fun p : M × (Fin D.rank → ℂ) =>
      Real.sqrt (localEnergy h a p.1 p.2 p.2)) ?_ ?_
    · exact (localEnergyContinuous h a continuous_fst.continuousOn
        (fun p hp => hp.1) continuous_snd.continuousOn continuous_snd.continuousOn).sqrt
    intro p _
    obtain ⟨x,v⟩ := p
    obtain ⟨w,rfl⟩ := (D.coord a x).surjective v
    simp only [LinearEquiv.symm_apply_apply,coordEnergy,lengthAt]

@[instance_reducible] def cotCore (g : RiemannianMetric M) (x : M) :
    PreInnerProductSpace.Core ℝ (Cotangent M x) where
  inner u v := u (Geometry.sharp g x v)
  conj_inner_symm u v := by
    symm
    change u (Geometry.sharp g x v) = v (Geometry.sharp g x u)
    have h := g.symm x (Geometry.sharp g x u) (Geometry.sharp g x v)
    rwa [show g.g x (Geometry.sharp g x u) = u from dual g (Geometry.basis x) u,
      show g.g x (Geometry.sharp g x v) = v from dual g (Geometry.basis x) v] at h
  re_inner_nonneg u := by
    by_cases hu : u = 0
    · subst u; exact le_refl 0
    exact (dualPos g hu).le
  add_left _ _ _ := rfl
  smul_left _ _ _ := rfl

def cotLength (g : RiemannianMetric M) : CotNorm M where
  size x ξ := Real.sqrt (ξ (Geometry.sharp g x ξ))
  zero _ := Real.sqrt_zero
  pos _ _ h := Real.sqrt_pos.mpr (dualPos g h)
  scale x t v := by
    let := cotCore g x
    let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := Cotangent M x)
    let := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ) (F := Cotangent M x)
    exact norm_smul t v
  triangle x v w := by
    let := cotCore g x
    let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := Cotangent M x)
    exact norm_add_le v w
  cont a := by
    apply ContinuousOn.sqrt
    refine ContinuousOn.congr (f := fun p : M × (Fin M.dim → ℝ) =>
      ∑ i, ∑ j, ((Geometry.gram g p.1 (chartBasis a p.1))⁻¹ i j * p.2 j) * p.2 i) ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have h : ContinuousOn (fun x => (Geometry.gram g x (chartBasis a x))⁻¹ i j)
          (chartDomain a) := fun x hx => (gramSmooth g a hx i j).continuousAt.continuousWithinAt
      exact ((h.comp continuous_fst.continuousOn (fun _ hp => hp.1)).mul
        ((continuous_apply j).comp continuous_snd).continuousOn).mul
          ((continuous_apply i).comp continuous_snd).continuousOn
    intro p _
    refine (square_eq g (chartBasis a p.1) (dualCoord a p.1 p.2)).symm.trans ?_
    simp [square,dualCoord]

lemma uniform (g : RiemannianMetric M) (h : D.Metric) (k : T.Metric)
    {σ : Symbol D T} {R a} (ha : Approximation P σ R a)
    (he : ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ))
    (r : ℕ → ℝ) (hr : ∀ n, r n ∈ Ioo (0:ℝ) 1) (ht : Tendsto r atTop (𝓝 0)) :
    (∃ τ, LimitFredholm.Inverse g σ τ) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Bound g h k (a (r n) - σ) ε := by
  constructor
  · apply LimitFredholm.inverseOfBijective
    · intro b i j
      exact (ha.1 b i).comp (f := fun p : M × (Fin M.dim → ℝ) =>
        (p.1,p.2,Pi.single j 1)) (continuous_fst.prodMk
          (continuous_snd.prodMk continuous_const)).continuousOn (fun _ hp => ⟨hp.1,trivial⟩)
    intro x ξ hx
    apply he
    intro hz
    simp [hz] at hx
  obtain ⟨C,hC,H⟩ := ha.2.2.1 (cotLength g) (bundleLength h) (bundleLength k)
  intro ε hε
  have t : Tendsto (fun n => C * r n) atTop (𝓝 0) := by simpa using ht.const_mul C
  filter_upwards [t.eventually (gt_mem_nhds hε)] with n hn
  apply Bound.mono (b := ε) (a := C*r n) _ hn.le
  apply (boundIff (mul_nonneg hC (hr n).1.le)).mpr
  intro x ξ hx v
  exact H _ (hr n) x ξ (by change Real.sqrt _ = 1; rw [hx,Real.sqrt_one]) v

lemma converge (hm : Closed M) (ν : Sobolev.DensityMeasure d)
    (X : Sobolev.Scale.Model d A (s+1)) (Y : Sobolev.Scale.Model d B s)
    {σ : Symbol D T} {R a} (ha : Approximation P σ R a)
    (r : ℕ → ℝ) (hr : ∀ n, r n ∈ Ioo (0:ℝ) 1) (ht : Tendsto r atTop (𝓝 0)) :
    ∃ (L : X.V →L[ℂ] Y.V) (U : ℕ → X.V →L[ℂ] Y.V), ExtendsAction ν X Y P L ∧
      (∀ n, ExtendsAction ν X Y (R (r n)) (U n)) ∧ Tendsto U atTop (𝓝 L) := by
  have err := ha.2.2.2 ν (O := B) X
  rw [add_sub_cancel_right] at err
  obtain ⟨C,hC,H⟩ := err Y
  have ex (n : ℕ) : ∃ U, ExtendsAction ν X Y (R (r n)) U := by
    obtain ⟨J,K,_,act,hK,_⟩ := ha.2.1 _ (hr n)
    have e := Quantize.mapping hm (show IsClassical 1 (R (r n)) from ⟨J,K,act,hK⟩) ν (B := B) X
    rw [add_sub_cancel_right] at e
    exact e Y
  choose U hu using ex
  obtain ⟨V,hv,_⟩ := H _ (hr 0)
  let L := V + U 0
  have hl : ExtendsAction ν X Y P L := by
    obtain ⟨j,_,hj⟩ := Quantize.smoothMap hm ν Y
    intro f x hx
    have e := (hj _ _).mp (hv f x hx)
    rw [LinearMap.sub_apply,map_sub,(hj _ _).mp (hu 0 f x hx)] at e
    exact (hj _ _).mpr (sub_eq_iff_eq_add.mp e)
  refine ⟨L,U,hl,hu,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have t : Tendsto (fun n => C * r n) atTop (𝓝 0) := by simpa using ht.const_mul C
  filter_upwards [t.eventually (gt_mem_nhds hε)] with n hn
  obtain ⟨W,hw,hw'⟩ := H _ (hr n)
  have e := EllipticRegularity.uniqueExtension hm hw (Quantize.extensionSub hm ν X Y hl (hu n))
  rw [dist_comm,dist_eq_norm,← e]
  exact hw'.trans_lt hn

lemma fullIndex (hm : Closed M) (ν : Sobolev.DensityMeasure d) (h : D.Metric) (k : T.Metric)
    (hn : ∀ v, Null ν k P v ↔ Q v = 0)
    {σ : Symbol D T} {R a} (ha : Approximation P σ R a)
    (he : ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ)) :
    D01_01.HasIndex 1 P ((Module.finrank ℂ (LinearMap.ker P) : ℤ) - Module.finrank ℂ (LinearMap.ker Q)) ∧
    FiniteDimensional ℂ (LinearMap.ker P) ∧ FiniteDimensional ℂ (LinearMap.ker Q) ∧
    Function.Bijective ((LinearMap.range P).mkQ.comp (LinearMap.ker Q).subtype) := by
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hm
  obtain ⟨A⟩ := partition_exists hm D
  obtain ⟨B⟩ := partition_exists hm T
  let r := fun n : ℕ => 1 / ((n+1 : ℕ) + 1 : ℝ)
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hr (n) : r n ∈ Ioo (0:ℝ) 1 := by
    unfold r
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by simp; positivity)⟩
  obtain ⟨⟨τ,inv⟩,hu⟩ := uniform g h k ha he r hr ht
  have hp (n) := ha.2.1 _ (hr n)
  let X := fun s : ℝ => (model_exists (d := d) hm A (s+1)).some
  let Y := fun s : ℝ => (model_exists (d := d) hm B s).some
  choose L U hL hU hlim using fun s => converge hm ν (X s) (Y s) ha r hr ht
  obtain ⟨ell,m,H⟩ := LimitFredholm.limit hm ν g h k 1 A B X Y
    (fun n => R (r n)) (fun n => a (r n)) σ hp hu ⟨τ,inv⟩ U L hU hlim
  have cmp (s) : ∃ C : Comparison ν k P Q A B s, fredholmIndex C.L C.hf = m := by
    obtain ⟨hf,eq,_,hs,hd⟩ := H s
    obtain ⟨C,e⟩ := compare hm h hn (X s) (Y s) (L s) (hL s) hf hs hd
    exact ⟨C,e.trans eq⟩
  obtain ⟨C,ec⟩ := cmp 0
  obtain ⟨u⟩ := C.ker
  obtain ⟨v⟩ := C.coker
  obtain ⟨w⟩ := quotient hm C (fun s => ⟨(cmp s).choose⟩)
  have : FiniteDimensional ℂ C.L.ker := C.hf.2.1
  have : FiniteDimensional ℂ (C.Y.V ⧸ C.L.range) := C.hf.2.2
  have : FiniteDimensional ℂ (T.sections ⧸ LinearMap.range P) := w.symm.finiteDimensional
  refine ⟨?_,u.symm.finiteDimensional,v.finiteDimensional,canonical hm B hn ⟨w.trans v⟩⟩
  rw [u.finrank_eq,← v.finrank_eq]
  change D01_01.HasIndex 1 P (fredholmIndex C.L C.hf)
  rw [ec]
  intro δ μ I J s W Z
  obtain ⟨N,V,hN,hV,tV⟩ := converge hm μ W Z ha r hr ht
  have hf := LimitFredholm.atLevel hm μ W Z (by ring : s+1-s = 1)
    (P := fun n => R (r n)) (ρ := fun n => a (r n)) hp hu inv V N hV tV
  refine ⟨N,hN,hf,?_⟩
  obtain ⟨_,_,near,_⟩ := H 0
  obtain ⟨n,en,⟨fn',eq⟩,fv,ev⟩ := (ell.and (near.and
    (tV.eventually (IndexGeometry.AN10.Fredholm.localConstancy N hf)))).exists
  obtain ⟨K,hK,_,eK⟩ := D01_01.smoothIndex hm en ν A B 0 (X 0) (Y 0)
  obtain ⟨J',hJ,_,eJ⟩ := D01_01.smoothIndex hm en μ I J s W Z
  have ek := EllipticRegularity.uniqueExtension hm hK (hU 0 n)
  have ej := EllipticRegularity.uniqueExtension hm hJ (hV n)
  subst K J'
  exact ev.symm.trans (eJ.trans (eK.symm.trans eq))

open LiftLocalization.Results MeasureTheory
lemma sectionMap (F : Spatial.Map D T) {U : Set M} {v : ∀ x, D.fiber x}
    (hv : D.SectionOn U v) : T.SectionOn U (fun x => F.val x (v x)) := by
  intro a i
  exact Spatial.contraction (G := D) v
    (fun x => (LinearMap.proj i).comp ((T.coord a x).toLinearMap.comp (F.val x)))
    (fun c j => (hv c j).mono fun _ h => ⟨h.1.1,h.2⟩)
    (fun c u => (F.smooth a c u i).mono fun _ h => ⟨h.1.2,h.2⟩)

def joinedMetric {S : SumBundle D T} (hs : SmoothSum S) (h : D.Metric) (k : T.Metric) :
    S.bundle.Metric where
  h x v w := h.h x (hs.first.val x v) (hs.first.val x w) +
    k.h x (hs.second.val x v) (hs.second.val x w)
  add x u v w := by simp only [map_add,h.add,k.add]; abel
  linear x c v w := by simp only [map_smul,h.linear,k.linear,mul_add]
  hermitian x v w := by rw [h.hermitian x _ _,k.hermitian x _ _,star_add]
  positive x v hv := by
    change 0 < (_ + _ : ℂ).re
    rw [Complex.add_re]
    by_cases e : hs.first.val x v = 0
    · have e' : hs.second.val x v ≠ 0 := by
        intro hz
        apply hv
        apply (S.fiber x).symm.injective
        rw [map_zero]
        exact Prod.ext e hz
      exact add_pos_of_nonneg_of_pos (energyNN _ _ _) (k.positive _ _ e')
    exact add_pos_of_pos_of_nonneg (h.positive _ _ e) (energyNN _ _ _)
  smooth U ho s t hu hv :=
    (h.smooth U ho _ _ (sectionMap hs.first hu) (sectionMap hs.first hv)).add
      (k.smooth U ho _ _ (sectionMap hs.second hu) (sectionMap hs.second hv))

lemma pairJoined (hm : Closed M) (ν : Sobolev.DensityMeasure d)
    {S : SumBundle D T} (hs : SmoothSum S) (h : D.Metric) (k : T.Metric)
    (u v : D.sections × T.sections) :
    Sobolev.l2Pair ν (joinedMetric hs h k) univ (S.join u).val (S.join v).val =
    Sobolev.l2Pair ν h univ u.1.val v.1.val + Sobolev.l2Pair ν k univ u.2.val v.2.val := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let := hm.1
  let := LiftAveraging.finite_density hm ν
  have eq (x) : (joinedMetric hs h k).h x ((S.join u).val x) ((S.join v).val x) =
      h.h x (u.1.val x) (v.1.val x) + k.h x (u.2.val x) (v.2.val x) := by
    simp [joinedMetric,SmoothSum.first,SmoothSum.second,S.pointwise]
  simp only [Sobolev.l2Pair,eq,Measure.restrict_univ]
  apply integral_add
  · exact (continuousOn_univ.mp (h.smooth _ isOpen_univ _ _ u.1.property v.1.property).continuousOn).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (continuousOn_univ.mp (k.smooth _ isOpen_univ _ _ u.2.property v.2.property).continuousOn).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

section
variable {E F G H : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G] [AddCommGroup H] [Module ℂ H]

lemma kerMap (e : E ≃ₗ[ℂ] G) (f : F ≃ₗ[ℂ] H) (a : E →ₗ[ℂ] F) (b : G →ₗ[ℂ] H)
    (eq : ∀ x, b (e x) = f (a x)) :
    (LinearMap.ker a).map e.toLinearMap = LinearMap.ker b := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [LinearMap.mem_ker,eq,← map_zero f,f.injective.eq_iff]
  constructor
  · rintro ⟨z,hz,h⟩
    exact (e.injective h) ▸ (show a z = 0 from hz)
  exact fun h => ⟨x,h,rfl⟩

lemma transportBij (e : E ≃ₗ[ℂ] G) (f : F ≃ₗ[ℂ] H)
    (a : E →ₗ[ℂ] F) (b : G →ₗ[ℂ] H) (u : F →ₗ[ℂ] E) (v : H →ₗ[ℂ] G)
    (eq : ∀ x, b (e x) = f (a x)) (eq' : ∀ y, v (f y) = e (u y))
    (hb : Function.Bijective ((LinearMap.range b).mkQ.comp (LinearMap.ker v).subtype)) :
    Function.Bijective ((LinearMap.range a).mkQ.comp (LinearMap.ker u).subtype) := by
  have hr : (LinearMap.range a).map f.toLinearMap = LinearMap.range b := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨e x,eq x⟩
    rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective z
    exact ⟨a x,⟨x,rfl⟩,(eq x).symm⟩
  let j := Submodule.Quotient.equiv _ _ f hr
  let i := f.ofSubmodules _ _ (kerMap f e u v eq')
  apply (Function.Bijective.of_comp_iff' j.bijective _).mp
  exact hb.comp i.bijective
end

set_option backward.isDefEq.respectTransparency false in
theorem product : Spec.product := by
  intro d c p energy S T hs ht path approx
  obtain ⟨δ,μ,u,v,h,k,adj,_⟩ := energy
  have hm := LiftBundleGeometry.Results.closed d.Z d.hX d.hF
  let Q : Action T.bundle S.bundle :=
    S.join.toLinearMap.comp (p.minus.graded.comp T.join.symm.toLinearMap)
  have ep (x) : p.operator S T (S.join x) = T.join (p.plus.graded x) := by
    simp [Grid.operator]
  have em (y) : Q (T.join y) = S.join (p.minus.graded y) := by simp [Q]
  have ha : ∀ x y, Sobolev.l2Pair μ (joinedMetric ht h k) univ
      (p.operator S T x).val y.val =
      Sobolev.l2Pair μ (joinedMetric hs u v) univ x.val (Q y).val := by
    intro x y
    obtain ⟨s,rfl⟩ := S.join.surjective x
    obtain ⟨t,rfl⟩ := T.join.surjective y
    rw [ep,em,pairJoined hm μ ht,pairJoined hm μ hs]
    exact adj s t
  obtain ⟨A⟩ := partition_exists hm S.bundle
  have hn := null_iff_adjoint hm A _ _ Q ha
  obtain ⟨R,a,hr⟩ := approx
  obtain ⟨hi,hp,hq,hb⟩ := fullIndex hm μ (joinedMetric hs u v) _ hn hr (path.2 0 ⟨le_rfl,zero_le_one⟩)
  have bij := transportBij S.join T.join _ _ _ _ ep em hb
  let i := S.join.ofSubmodules _ _ (kerMap S.join T.join _ _ ep)
  let j := T.join.ofSubmodules _ _ (kerMap T.join S.join _ _ em)
  refine ⟨⟨_,S,T,⟨R,a,hr⟩,path.1,path.2,hi,LinearEquiv.finiteDimensional (V := ↥(LinearMap.ker (p.operator S T))) i.symm,
    LinearEquiv.finiteDimensional (V := ↥(LinearMap.ker Q)) j.symm,⟨(LinearEquiv.ofBijective _ bij).symm⟩,?_⟩,bij⟩
  rw [i.finrank_eq,j.finrank_eq]

end IndexGeometry.GEO12.ProductFredholm
