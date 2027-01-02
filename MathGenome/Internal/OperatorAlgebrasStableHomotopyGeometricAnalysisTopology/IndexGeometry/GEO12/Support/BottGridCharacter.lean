import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottGridCharacter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantIndex

noncomputable section
namespace IndexGeometry.GEO12.Support.BottGridCharacter
open CompactProduct LiftBundleGeometry Equivariant.Relative ProductSumApproximation D01_03
open scoped _root_.Manifold ContDiff
open LinearMap
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

private lemma trace_transport {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (e : X ≃ₗ[ℂ] Y) (a : Module.End ℂ X)
    (b : Module.End ℂ Y) (h : ∀ x, e (a x) = b (e x)) :
    trace ℂ Y b = trace ℂ X a := by
  have eq : b = e.conj a := by
    ext y
    change b y = e (a (e.symm y))
    rw [h, e.apply_symm_apply]
  rw [eq, trace_conj']

variable {d : BundleData} {J : ProductAction d} {c : Corners d} {p : Grid c}
  {Z : LinearAction J.z c.fourth.total}

/-- The negative representation is transported through the smooth quotient. No equivariance of an arbitrary identification by dimension is needed. -/
lemma regular_character {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : E →L[ℂ] F} (R : Equivariant.RegularModel J.group.G p.plus.graded A)
    (hs : ∀ g x, PairTranslates J.src Z g x (R.src g x))
    (ht : ∀ g y, PairTranslates J.hor J.ver g y (R.dst g y))
    {u : Representation ℂ J.group.G (ker p.plus.graded)}
    {v : Representation ℂ J.group.G (ker p.minus.graded)}
    (hu : PairAction (T := p.plus.graded) J.src Z u)
    (hv : CokerAction (G := J.group) (PairTranslates J.hor J.ver) p.plus.graded p.minus.graded v)
    (g : J.group.G) :
    char (Equivariant.index R.A R.B A R.fred R.inter) g =
      trace ℂ _ (u g) - trace ℂ _ (v g) := by
  obtain ⟨⟨e,he⟩,⟨f,hf⟩,_⟩ := Equivariant.smoothComparison R
  obtain ⟨q,hq⟩ := hv
  unfold char
  rw [Equivariant.character R.A R.B A R.fred R.inter g]
  congr 1
  · refine trace_transport (X := ↥(ker p.plus.graded)) (Y := ↥A.ker) e (u g) (Equivariant.kernelRep R.inter g) ?_
    intro x
    have h : u g x = R.onKer g x := Subtype.ext
      ((translatePair_eq (hu g x)).trans (translatePair_eq (hs g x.val)).symm)
    rw [h,he]
  · refine trace_transport (X := ↥(ker p.minus.graded)) (Y := ↥A.adjoint.ker) (q.symm.trans f) (v g) (Equivariant.kernelRep R.inter.adjoint g) ?_
    intro x
    obtain ⟨y,rfl⟩ := q.surjective x
    obtain ⟨z,rfl⟩ := (LinearMap.range p.plus.graded).mkQ_surjective y
    rw [← hq g _ _ (ht g z)]
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact hf g ((LinearMap.range p.plus.graded).mkQ z)

open ProductFredholm C01_04 Set Filter
open scoped Topology

section
variable {M : Manifold} {D T : SmoothBundle M ℂ} {δ : PositiveDensity M}
  {ν : Sobolev.DensityMeasure δ} {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ}
  {P : Psi.Action D T} {Q : Psi.Action T D} {k : T.Metric}

/-- Lift smooth range vectors and use smoothness of the kernel to recover every preimage. -/
lemma comparison_regular (hm : Closed M) (C : Comparison ν k P Q I O 0)
    (all : ∀ r, Nonempty (Comparison ν k P Q I O r)) (x : C.X.V)
    (hx : C.L x ∈ LinearMap.range C.j) : x ∈ LinearMap.range C.i := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨f,hf⟩ := smoothLift hm C all v ⟨x,hv.symm⟩
  have he : C.L (C.i f) = C.L x := by
    rw [← hv,← hf]
    exact ((C.hj.2.2 _ _).mp (C.hl f _ ((C.hi.2.2 f _).mpr rfl))).symm
  obtain ⟨s,hs⟩ := C.smooth (x - C.i f) (by rw [map_sub,he,sub_self])
  refine ⟨s + f,?_⟩
  rw [map_add, (C.hi.2.2 _ _).mp hs, sub_add_cancel]

lemma comparison_all (hm : Closed M) (ν : Sobolev.DensityMeasure δ)
    (h : D.Metric) (k : T.Metric)
    (hn : ∀ v, Null ν k P v ↔ Q v = 0)
    {σ : Psi.Symbol D T} {R a} (ha : Approximation P σ R a)
    (he : ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ))
    (I : Sobolev.Partition D univ) (O : Sobolev.Partition T univ) :
    ∀ r, Nonempty (Comparison ν k P Q I O r) := by
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hm
  let r := fun n : ℕ => 1 / ((n+1 : ℕ) + 1 : ℝ)
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hr (n) : r n ∈ Ioo (0:ℝ) 1 := by
    unfold r
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by simp; positivity)⟩
  obtain ⟨⟨τ,inv⟩,hu⟩ := ProductFredholm.uniform g h k ha he r hr ht
  let X := fun s : ℝ => (Sobolev.Scale.model_exists (d := δ) hm I (s+1)).some
  let Y := fun s : ℝ => (Sobolev.Scale.model_exists (d := δ) hm O s).some
  choose L U hL hU hlim using fun s => converge hm ν (X s) (Y s) ha r hr ht
  obtain ⟨_,_,H⟩ := LimitFredholm.limit hm ν g h k 1 I O X Y
    (fun n => R (r n)) (fun n => a (r n)) σ (fun n => ha.2.1 _ (hr n)) hu ⟨τ,inv⟩ U L hU hlim
  intro s
  obtain ⟨hf,_,_,hs,hd⟩ := H s
  exact ⟨(ProductFredholm.compare hm h hn (X s) (Y s) (L s) (hL s) hf hs hd).choose⟩
end

section
variable {K : CompactGroup} {M : Manifold} [MulAction K.G M] {z : BaseAction K M}
    {D E : SmoothBundle M ℂ} {a : LinearAction z D} {b : LinearAction z E}
    {S : SumBundle D E} {F : Full S.bundle}
    {A : Equivariant.SummandAction (G := K.G) K.G.model F.obj}

lemma full_act {B : SmoothBundle M ℂ} (F : Full B) (s : B.sections) : F.e.act s = s := by
  apply Subtype.ext
  funext x
  rw [F.point,F.identity,id_apply]

lemma induced_translate (h : Induced a b S F A) (hz : ∀ (g : K.G) x, g • x = z.act g x)
    (g : K.G) (s : D.sections × E.sections) (x : M) :
    (A.act g x (F.obj.project _ ((S.join s).val _))).val =
      (S.join (translatePair a b g s)).val x := by
  rw [S.pointwise (translatePair a b g s)]
  apply h
  change HEq (F.e.symbol _ 0 ((S.join s).val _)) _
  rw [F.identity,id_apply,S.pointwise]
  change HEq _ (S.fiber _ (a.map g⁻¹ x ((a.map g⁻¹ x).symm (s.1.val _)),
    b.map g⁻¹ x ((b.map g⁻¹ x).symm (s.2.val _))))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hz]
end

lemma grid_commutes (W : GridSeam J p Z)
    (hp : ∀ g s t, PairTranslates J.src Z g s t →
      PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t))
    (g : J.group.G) (s : d.D.total.sections × c.fourth.total.sections) :
    p.plus.graded (translatePair J.src Z g s) =
      translatePair J.hor J.ver g (p.plus.graded s) :=
  translatePair_eq (hp g s _ ⟨LiftAveraging.translates J.src g s.1,
    LiftAveraging.translates Z g s.2⟩)

lemma grid_bijective (W : GridSeam J p Z) (x : d.M) (ξ : Cotangent d.M x) (hξ : ξ ≠ 0) :
    Function.Bijective (p.path W.S W.T 0 x ξ) := by
  letI := W.base
  letI := W.smooth
  have hi := W.seam.iso x 1 ξ ⟨⟨zero_le_one,le_rfl⟩,Or.inl rfl,Or.inr hξ⟩
  have bij (B : SmoothBundle d.M ℂ) (F : Full B) :
      Function.Bijective (F.obj.project x) := by
    have h (w : B.fiber x) : (F.obj.project x w).val = w := by
      change F.e.symbol x 0 w = w
      rw [F.identity,id_apply]
    exact ⟨fun u v e => (h u).symm.trans ((congrArg Subtype.val e).trans (h v)),
      fun v => ⟨v.val,Subtype.ext (h v.val)⟩⟩
  have ht : Function.Bijective (W.E.obj.fiber x).subtype := by
    refine ⟨Subtype.val_injective,fun v => ⟨W.E.obj.project x v,?_⟩⟩
    change W.E.e.symbol x 0 v = v
    rw [W.E.identity]; rfl
  have h : Function.Bijective (Psi.Summand.extendSym (W.seam.s 1) x ξ) :=
    ht.comp (hi.comp (bij _ W.D))
  rw [W.outer x ξ hξ] at h
  change Function.Bijective (((W.norm.size x ξ : ℂ)⁻¹) • p.path W.S W.T 0 x ξ) at h
  have hn : (W.norm.size x ξ : ℂ) ≠ 0 := by exact_mod_cast (W.norm.pos x ξ hξ).ne'
  constructor
  · intro u v eq
    apply h.1
    rw [LinearMap.smul_apply,LinearMap.smul_apply,eq]
  · intro v
    obtain ⟨u,hu⟩ := h.2 ((W.norm.size x ξ : ℂ)⁻¹ • v)
    refine ⟨u,?_⟩
    rw [LinearMap.smul_apply] at hu
    simpa only [smul_inv_smul₀ hn] using congrArg (fun w => (W.norm.size x ξ : ℂ) • w) hu

def reverseGrid (W : GridSeam J p Z) : Psi.Action W.T.bundle W.S.bundle :=
  W.S.join.toLinearMap.comp (p.minus.graded.comp W.T.join.symm.toLinearMap)

open Sobolev.Scale

theorem grid_comparisons (W : GridSeam J p Z) (hr : p.Result) :
    ∃ (δ : PositiveDensity d.M) (ν : Sobolev.DensityMeasure δ) (m : W.T.bundle.Metric)
      (I : Sobolev.Partition W.S.bundle univ) (O : Sobolev.Partition W.T.bundle univ),
      ∀ r, Nonempty (Comparison ν m (p.operator W.S W.T) (reverseGrid W) I O r) := by
  obtain ⟨δ,ν,u,v,h,k,adj,_⟩ := hr.1
  obtain ⟨I⟩ := partition_exists W.closed W.S.bundle
  obtain ⟨O⟩ := partition_exists W.closed W.T.bundle
  have ha : ∀ x y, Sobolev.l2Pair ν (joinedMetric W.smoothT h k) univ
      (p.operator W.S W.T x).val y.val =
      Sobolev.l2Pair ν (joinedMetric W.smoothS u v) univ x.val (reverseGrid W y).val := by
    intro x y
    obtain ⟨s,rfl⟩ := W.S.join.surjective x
    obtain ⟨t,rfl⟩ := W.T.join.surjective y
    simp only [Grid.operator,reverseGrid,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rw [pairJoined W.closed ν W.smoothT,pairJoined W.closed ν W.smoothS]
    exact adj s t
  have hn := null_iff_adjoint W.closed I _ _ (reverseGrid W) ha
  obtain ⟨R,a,ha'⟩ := ProductSumApproximation.approximation p W.S W.T W.smoothS W.smoothT
  exact ⟨δ,ν,_,I,O,comparison_all W.closed ν (joinedMetric W.smoothS u v) _ hn ha'
    (grid_bijective W) I O⟩

section
open LiftAveraging
variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
  {D E : SmoothBundle M ℂ} (a : LinearAction z D) (b : LinearAction z E)

def pairRep : Representation ℂ K.G (D.sections × E.sections) where
  toFun := translatePair a b
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (translate_one a x.1) (translate_one b x.2)
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (translate_mul a g h x.1) (translate_mul b g h x.2)

variable {δ : PositiveDensity M} {ν : Sobolev.DensityMeasure δ} {s : ℝ}
  {I : Sobolev.Partition D univ} {X : Sobolev.Scale.Model δ I s}
  {a} (U : UnitaryModel a ν X)

def modelAction : Equivariant.Action K.G X.V where
  toFun := U.u
  map_one' := by
    ext x
    apply (U.u 1).injective
    exact (U.mul 1 1 x).symm.trans (by rw [one_mul]; rfl)
  map_mul' g h := by ext x; exact U.mul g h x

lemma model_translate (i : D.sections →ₗ[ℂ] X.V) (hi : SmoothCoordinates ν X i)
    (g : K.G) (v : D.sections) :
    U.l (i (translate a g v)) = modelAction U g (U.l (i v)) := by
  have eq := (hi.2.2 _ _).mp (U.extendsTranslation g v _ ((hi.2.2 _ _).mpr rfl))
  change i _ = U.l.symm (U.u g (U.l (i v))) at eq
  rw [eq,ContinuousLinearEquiv.apply_symm_apply]
  rfl
end

open LiftAveraging ExpandedFA.Fredholm
section
variable (W : GridSeam J p Z)
  {δ : PositiveDensity d.M} {ν : Sobolev.DensityMeasure δ} {m : W.T.bundle.Metric}
  {I : Sobolev.Partition W.S.bundle univ} {O : Sobolev.Partition W.T.bundle univ}
  (C : Comparison ν m (p.operator W.S W.T) (reverseGrid W) I O 0)
  {a : LinearAction J.z W.S.bundle} {b : LinearAction J.z W.T.bundle}
  (U : UnitaryModel a ν C.X) (V : UnitaryModel b ν C.Y)

lemma build_model (all : ∀ r, Nonempty (Comparison ν m (p.operator W.S W.T) (reverseGrid W) I O r))
    (ha : ∀ g x, translate a g (W.S.join x) = W.S.join (translatePair J.src Z g x))
    (hb : ∀ g y, translate b g (W.T.join y) = W.T.join (translatePair J.hor J.ver g y))
    (hp : ∀ g s t, PairTranslates J.src Z g s t →
      PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t)) :
    ∃ R : Equivariant.RegularModel J.group.G p.plus.graded (changeNorm U.l V.l C.L),
      R.src = pairRep J.src Z ∧ R.dst = pairRep J.hor J.ver ∧
      R.A = modelAction U ∧ R.B = modelAction V := by
  let i := U.l.toLinearEquiv.toLinearMap.comp (C.i.comp W.S.join.toLinearMap)
  let j := V.l.toLinearEquiv.toLinearMap.comp (C.j.comp W.T.join.toLinearMap)
  let L := changeNorm U.l V.l C.L
  have di : DenseRange i := U.l.surjective.denseRange.comp
    (by
      intro x
      change x ∈ closure (Set.range (fun y => C.i (W.S.join y)))
      rw [show Set.range (fun y => C.i (W.S.join y)) = Set.range C.i from
        W.S.join.surjective.range_comp C.i]
      exact C.hi.2.1 x) U.l.continuous
  have dj : DenseRange j := V.l.surjective.denseRange.comp
    (by
      intro x
      change x ∈ closure (Set.range (fun y => C.j (W.T.join y)))
      rw [show Set.range (fun y => C.j (W.T.join y)) = Set.range C.j from
        W.T.join.surjective.range_comp C.j]
      exact C.hj.2.1 x) V.l.continuous
  have ei (g x) : i (pairRep J.src Z g x) = modelAction U g (i x) := by
    change U.l (C.i (W.S.join (translatePair J.src Z g x))) = _
    rw [← ha,model_translate U C.i C.hi]
    rfl
  have ej (g y) : j (pairRep J.hor J.ver g y) = modelAction V g (j y) := by
    change V.l (C.j (W.T.join (translatePair J.hor J.ver g y))) = _
    rw [← hb,model_translate V C.j C.hj]
    rfl
  have ex (x) : L (i x) = j (p.plus.graded x) := by
    change V.l (C.L (U.l.symm (U.l (C.i (W.S.join x))))) = V.l (C.j _)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have e := (C.hj.2.2 _ _).mp (C.hl (W.S.join x) _ ((C.hi.2.2 _ _).mpr rfl))
    rw [← e]
    simp [Grid.operator]
  refine ⟨⟨pairRep J.src Z,pairRep J.hor J.ver,modelAction U,modelAction V,i,j,
    U.l.injective.comp (C.hi.1.comp W.S.join.injective),
    V.l.injective.comp (C.hj.1.comp W.T.join.injective),di,dj,ei,ej,ex,
    isFredholm_comp _ _ (isFredholm_comp _ _ (isFredholm_of_native U.l.symm.isFredholm)
      C.hf) (isFredholm_of_native V.l.isFredholm),?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro g x
    refine di.induction_on x (isClosed_eq (L.continuous.comp (modelAction U g).continuous)
      ((modelAction V g).continuous.comp L.continuous)) ?_
    intro s
    have eq : p.plus.graded (pairRep J.src Z g s) =
        pairRep J.hor J.ver g (p.plus.graded s) := grid_commutes W hp g s
    change L (modelAction U g (i s)) = modelAction V g (L (i s))
    simp only [← ei,ex,eq,ej]
  · intro x
    obtain ⟨w,rfl⟩ := U.l.surjective x
    rintro ⟨y,hy⟩
    change V.l (C.j (W.T.join y)) = V.l (C.L (U.l.symm (U.l w))) at hy
    rw [ContinuousLinearEquiv.symm_apply_apply] at hy
    obtain ⟨u,hu⟩ := comparison_regular W.closed C all w ⟨_,V.l.injective hy⟩
    refine ⟨W.S.join.symm u,?_⟩
    change U.l (C.i (W.S.join _)) = _
    rw [LinearEquiv.apply_symm_apply,hu]
end

section
variable {K : CompactGroup} {M : Manifold} [MulAction K.G M] {z : BaseAction K M}
    {D E : SmoothBundle M ℂ} {a : LinearAction z D} {b : LinearAction z E}
    {S : SumBundle D E} {F : Full S.bundle}
    {A : Equivariant.SummandAction (G := K.G) K.G.model F.obj}

private lemma fiber_heq {x y : M} (h : x = y) {u : D.fiber x} {v : E.fiber x}
    {w : D.fiber y} {t : E.fiber y} (hu : HEq u w) (hv : HEq v t) :
    HEq (S.fiber x (u,v)) (S.fiber y (w,t)) := by
  subst y
  rw [eq_of_heq hu,eq_of_heq hv]

def sumMap (a : LinearAction z D) (b : LinearAction z E) (S : SumBundle D E)
    (g : K.G) (x : M) : S.bundle.fiber x ≃ₗ[ℂ] S.bundle.fiber (z.act g x) :=
  (S.fiber x).symm.trans (((a.map g x).prodCongr (b.map g x)).trans (S.fiber _))

lemma sumMap_apply (g : K.G) (x : M) (u : D.fiber x) (v : E.fiber x) :
    sumMap a b S g x (S.fiber x (u,v)) = S.fiber _ (a.map g x u,b.map g x v) := by
  simp [sumMap]

lemma sumMap_mul (g h : K.G) (x : M) (v : S.bundle.fiber x) :
    HEq (sumMap a b S (g*h) x v) (sumMap a b S g _ (sumMap a b S h x v)) := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (S.fiber x).surjective v
  rw [sumMap_apply,sumMap_apply,sumMap_apply]
  exact fiber_heq (z.mul g h x) (a.mul g h x u) (b.mul g h x w)

lemma sumMap_one (x : M) (v : S.bundle.fiber x) : HEq (sumMap a b S 1 x v) v := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (S.fiber x).surjective v
  rw [sumMap_apply]
  exact fiber_heq (z.one x) (a.one x u) (b.one x w)

lemma forward (h : Induced a b S F A) (hz : ∀ (g : K.G) x, g • x = z.act g x)
    (g : K.G) (x c : M) (v : Fin S.bundle.rank → ℂ) :
    (A.act g (z.act g x) (F.obj.project _ ((S.bundle.coord c _).symm v))).val =
      sumMap a b S g x ((S.bundle.coord c x).symm v) := by
  let u := (S.bundle.coord c x).symm v
  obtain ⟨⟨r,t⟩,he⟩ := (S.fiber _).surjective (sumMap a b S g x u)
  change _ = sumMap a b S g x u
  rw [← he]
  apply h
  change HEq (F.e.symbol _ 0 ((S.bundle.coord c _).symm v)) _
  rw [F.identity,id_apply,← sumMap_apply,he]
  refine HEq.trans (b := u) ?_ ?_
  · unfold u
    rw [hz,← z.mul,inv_mul_cancel,z.one]
  · refine HEq.trans ?_ (sumMap_mul g⁻¹ g x u)
    rw [inv_mul_cancel]
    exact (sumMap_one x u).symm

def sumAction (h : Induced a b S F A) (hz : ∀ (g : K.G) x, g • x = z.act g x) :
    LinearAction z S.bundle where
  map := sumMap a b S
  one := sumMap_one
  mul := sumMap_mul
  smooth := by
    intro c e v i p hp
    have hx : p.1⁻¹ • z.act p.1 p.2 ∈ F.obj.B.patch c := by
      rw [hz,← z.mul,inv_mul_cancel,z.one]
      exact hp.1
    have reg := contMDiffAt_pi_module_iff.mp (A.regular e c v p.1 _ hp.2 hx) i
    have comp := reg.comp p ((contMDiff_fst.prodMk z.smooth) p)
    apply ContMDiffAt.contMDiffWithinAt
    refine comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    change S.bundle.coord e _ (sumMap a b S q.1 q.2 _) i =
      S.bundle.coord e _ (A.act q.1 (z.act q.1 q.2) (F.obj.project _ _)).val i
    exact congrArg (fun w => S.bundle.coord e (z.act q.1 q.2) w i) (forward h hz q.1 q.2 c v).symm

lemma sum_translate (h : Induced a b S F A) (hz : ∀ (g : K.G) x, g • x = z.act g x)
    (g : K.G) (s : D.sections × E.sections) :
    translate (sumAction h hz) g (S.join s) = S.join (translatePair a b g s) := by
  symm
  apply translate_eq
  intro x
  rw [S.pointwise,S.pointwise]
  change S.fiber _ ((translate a g s.1).val _,(translate b g s.2).val _) =
    sumMap a b S g x (S.fiber x _)
  rw [translates,translates,sumMap_apply]
end

section
variable (W : GridSeam J p Z)
def sourceAction : LinearAction J.z W.S.bundle :=
  letI := W.base
  sumAction W.source W.agrees
def targetAction : LinearAction J.z W.T.bundle :=
  letI := W.base
  sumAction W.target W.agrees

lemma source_eq (g x) : translate (sourceAction W) g (W.S.join x) =
    W.S.join (translatePair J.src Z g x) := by
  letI := W.base
  exact sum_translate W.source W.agrees g x

lemma target_eq (g y) : translate (targetAction W) g (W.T.join y) =
    W.T.join (translatePair J.hor J.ver g y) := by
  letI := W.base
  exact sum_translate W.target W.agrees g y

lemma operator_equivariant
    (hp : ∀ g s t, PairTranslates J.src Z g s t →
      PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t)) :
    Intertwines (sourceAction W) (targetAction W) (p.operator W.S W.T) := by
  apply (intertwines_iff _ _ _).mpr
  intro g s
  obtain ⟨x,rfl⟩ := W.S.join.surjective s
  simp only [source_eq,Grid.operator,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,target_eq,grid_commutes W hp]

/-- Use the all-orders comparison at order zero and conjugate both Sobolev actions to unitary actions. -/
theorem grid_regular (hr : p.Result)
    (hp : ∀ g s t, PairTranslates J.src Z g s t →
      PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t)) :
    ∃ (δ : PositiveDensity d.M) (ν : Sobolev.DensityMeasure δ) (m : W.T.bundle.Metric)
      (I : Sobolev.Partition W.S.bundle univ) (O : Sobolev.Partition W.T.bundle univ)
      (C : Comparison ν m (p.operator W.S W.T) (reverseGrid W) I O 0)
      (U : UnitaryModel (sourceAction W) ν C.X) (V : UnitaryModel (targetAction W) ν C.Y)
      (R : Equivariant.RegularModel J.group.G p.plus.graded (changeNorm U.l V.l C.L)),
      R.src = pairRep J.src Z ∧ R.dst = pairRep J.hor J.ver ∧
      R.A = modelAction U ∧ R.B = modelAction V := by
  obtain ⟨δ,ν,m,I,O,all⟩ := grid_comparisons W hr
  obtain ⟨C⟩ := all 0
  obtain ⟨U⟩ := unitarizable W.closed (sourceAction W) ν C.X
  obtain ⟨V⟩ := unitarizable W.closed (targetAction W) ν C.Y
  exact ⟨δ,ν,m,I,O,C,U,V,build_model W C U V all (source_eq W) (target_eq W) hp⟩
end

section
open Equivariant
variable {K : CompactGroup} {M : Manifold} [MulAction K.G M] {z : BaseAction K M}
    {D E : SmoothBundle M ℂ} {a : LinearAction z D} {b : LinearAction z E}
    {S : SumBundle D E} {F : Full S.bundle}
    {A : SummandAction (G := K.G) K.G.model F.obj}

lemma inverse_val [ContMDiffSMul K.G.model M.model ∞ K.G M] (h : Induced a b S F A) (hz : ∀ (g : K.G) x, g • x = z.act g x)
    (g : K.G) (x : M) (w : F.obj.fiber x) :
    HEq (inverseAct A g x w).val (sumMap a b S g⁻¹ x w.val) := by
  obtain ⟨⟨u,v⟩,he⟩ := (S.fiber x).surjective w.val
  obtain ⟨r,hr⟩ : ∃ r : S.bundle.fiber (g⁻¹ • x), HEq r (sumMap a b S g⁻¹ x w.val) := by
    rw [hz]
    exact ⟨_,HEq.rfl⟩
  let t := F.obj.project (g⁻¹ • x) r
  have ht : HEq t.val (sumMap a b S g⁻¹ x w.val) := by
    change HEq (F.e.symbol _ 0 r) _
    rw [F.identity,id_apply]
    exact hr
  have eq : A.act g x t = w := by
    apply Subtype.ext
    refine (h g x t (u,v) ?_).trans he
    rw [← he,sumMap_apply] at ht
    exact ht
  rw [← show t = inverseAct A g x w from by rw [← eq,inverseAct_act]]
  exact ht

lemma push_eq (i : D01_02.Inclusion M M) (k : K.G) (hi : i.f = z.act k)
    (x : M) (ξ : Cotangent M x) :
    HEq (Excision.push i x ξ) (pushCov (z := z) k x ξ) := by
  unfold Excision.push
  generalize i.regular x = h
  revert h
  rw [hi]
  intro h
  apply heq_of_eq
  ext v
  obtain ⟨w,rfl⟩ := h.2 v
  exact (congrArg ξ ((LinearEquiv.ofBijective _ h).symm_apply_apply w)).trans
    (push_apply (z := z) k x ξ w).symm

private lemma sym_heq {D T : Psi.Summand M} (σ : D.Symb T)
    {x y : M} (h : x = y) {ξ : Cotangent M x} {η : Cotangent M y} (he : HEq ξ η)
    (w : D.fiber x) (v : D.B.fiber y) (hv : HEq w.val v) :
    HEq (σ x ξ w).val (Psi.Summand.extendSym σ y η v) := by
  subst y
  rw [← eq_of_heq hv,← eq_of_heq he]
  have hw : D.project x w.val = w := Subtype.ext (sub_eq_zero.mp w.property)
  change HEq _ (σ x ξ (D.project x w.val)).val
  rw [hw]

lemma normalized_equivariant (W : GridSeam J p Z) :
    letI := W.base
    letI := W.smooth
    SymbolIntertwines (sourceAction W) (targetAction W)
      (Psi.Summand.extendSym (W.seam.s 1)) := by
  letI := W.base
  letI := W.smooth
  intro k x ξ hn w
  obtain ⟨g,rfl⟩ : ∃ g : J.group.G, g⁻¹ = k := ⟨k⁻¹,inv_inv _⟩
  let i := backMap (M := d.M) J.group.G.model g
  have hi : i.f = J.z.act g⁻¹ := funext (W.agrees _)
  let u := W.D.obj.project x w
  have hu : u.val = w := by
    change W.D.e.symbol x 0 w = w
    rw [W.D.identity]; rfl
  have ht := inverse_val W.source W.agrees g x u
  rw [hu] at ht
  have eq := sym_heq (W.seam.s 1) (W.agrees g⁻¹ x) (push_eq i g⁻¹ hi x ξ)
    (inverseAct W.a g x u) _ ht
  have e := LinearMap.congr_fun (W.seam.boundaryInvariant g x ξ hn) u
  change W.b.act g x (W.seam.s 1 _ (Excision.push i x ξ) (inverseAct W.a g x u)) =
    W.seam.s 1 x ξ u at e
  have es := congrArg (inverseAct W.b g x) e
  erw [inverseAct_act] at es
  erw [es] at eq
  exact eq_of_heq (eq.symm.trans (inverse_val W.target W.agrees g x (W.seam.s 1 x ξ u)))
end

lemma path_equivariant (W : GridSeam J p Z) :
    SymbolIntertwines (sourceAction W) (targetAction W) (p.path W.S W.T 0) := by
  intro g x ξ hn w
  have e := normalized_equivariant W g x ξ hn w
  rw [W.outer _ _ (push_ne g x hn),W.outer _ _ hn,W.invariant] at e
  change (W.norm.size x ξ : ℂ)⁻¹ • _ = (targetAction W).map g x
    ((W.norm.size x ξ : ℂ)⁻¹ • _) at e
  rw [map_smul] at e
  have nz : (W.norm.size x ξ : ℂ) ≠ 0 := by exact_mod_cast (W.norm.pos x ξ hn).ne'
  simpa only [smul_inv_smul₀ nz] using congrArg (fun y => (W.norm.size x ξ : ℂ) • y) e

lemma averaged_grid (W : GridSeam J p Z)
    (hp : ∀ g s t, PairTranslates J.src Z g s t →
      PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t)) :
    ∃ R a, Approximation (p.operator W.S W.T) (p.path W.S W.T 0) R a ∧
      ∀ ε ∈ Ioo (0:ℝ) 1, Intertwines (sourceAction W) (targetAction W) (R ε) := by
  obtain ⟨Q,b,h⟩ := ProductSumApproximation.approximation p W.S W.T W.smoothS W.smoothT
  obtain ⟨_,R,a,_,ha,_,he,_⟩ := averageApproximation LiftApproximation.averaging W.closed
    _ _ (operator_equivariant W hp) (path_equivariant W) h
  exact ⟨R,a,ha,he⟩

/-- Within a Fredholm ball the segment between intertwining operators stays equivariant. -/
lemma stable_index {G E F : Type} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : Equivariant.Action G E} {B : Equivariant.Action G F}
    {T : E →L[ℂ] F} (hf : IsFredholm T) (he : Equivariant.Intertwines A B T) :
    ∀ᶠ S in 𝓝 T, ∀ es : Equivariant.Intertwines A B S, ∃ fs : IsFredholm S,
      Equivariant.index A B S fs es = Equivariant.index A B T hf he := by
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (IndexGeometry.AN10.Fredholm.localConstancy T hf)
  filter_upwards [Metric.ball_mem_nhds T hε] with S hs es
  let X := segment ℝ S T
  have inside : X ⊆ Metric.ball T ε :=
    (convex_ball T ε).segment_subset hs (Metric.mem_ball_self hε)
  letI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp
    (convex_segment S T).isPreconnected
  have fr (x : X) : IsFredholm x.val := (ball (inside x.property)).choose
  have eq (x : X) : Equivariant.Intertwines A B x.val := by
    rcases x with ⟨L,α,β,_,_,_,rfl⟩
    intro g v
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,es g v,he g v,
      map_add,← Complex.coe_smul,map_smul]
  let s : X := ⟨S,left_mem_segment ℝ S T⟩
  let t : X := ⟨T,right_mem_segment ℝ S T⟩
  exact ⟨fr s,Equivariant.path G E F A B Subtype.val continuous_subtype_val fr eq s t⟩

section
variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
    {D E : SmoothBundle M ℂ} {a : LinearAction z D} {b : LinearAction z E}
    {δ : PositiveDensity M} {ν : Sobolev.DensityMeasure δ} {s t : ℝ}
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition E univ}
    {X : Sobolev.Scale.Model δ I s} {Y : Sobolev.Scale.Model δ O t}
    (U : UnitaryModel a ν X) (V : UnitaryModel b ν Y)

lemma extended_intertwines {P : Psi.Action D E} {L : X.V →L[ℂ] Y.V}
    (i : D.sections →ₗ[ℂ] X.V) (hi : SmoothCoordinates ν X i)
    (j : E.sections →ₗ[ℂ] Y.V) (hj : SmoothCoordinates ν Y j)
    (he : Intertwines a b P) (hl : Psi.ExtendsAction ν X Y P L) :
    Equivariant.Intertwines (modelAction U) (modelAction V) (changeNorm U.l V.l L) := by
  let T := changeNorm U.l V.l L
  have dense : DenseRange (fun f => U.l (i f)) :=
    U.l.surjective.denseRange.comp hi.2.1 U.l.continuous
  have ex (f) : T (U.l (i f)) = V.l (j (P f)) := by
    change V.l (L (U.l.symm (U.l (i f)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,(hj.2.2 _ _).mp (hl f _ ((hi.2.2 _ _).mpr rfl))]
  intro g x
  refine dense.induction_on x (isClosed_eq (T.continuous.comp (modelAction U g).continuous)
    ((modelAction V g).continuous.comp T.continuous)) ?_
  intro f
  change T (modelAction U g (U.l (i f))) = modelAction V g (T (U.l (i f)))
  rw [← model_translate U i hi,ex,ex,(intertwines_iff a b P).mp he,model_translate V j hj]

lemma norm_continuous : Continuous (changeNorm U.l V.l) :=
  (continuous_id.clm_comp_const U.l.symm.toContinuousLinearMap).const_clm_comp
    V.l.toContinuousLinearMap
end

/-- In one fixed pair of invariant norms the classical approximants converge and eventually have the smooth signed character, simultaneously for all group elements. -/
theorem limit_character (W : GridSeam J p Z) (hr : p.Result)
    (hp : ∀ g s t, PairTranslates J.src Z g s t →
      PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t))
    {u : Representation ℂ J.group.G (ker p.plus.graded)}
    {v : Representation ℂ J.group.G (ker p.minus.graded)}
    (hu : PairAction (T := p.plus.graded) J.src Z u)
    (hv : CokerAction (G := J.group) (PairTranslates J.hor J.ver) p.plus.graded p.minus.graded v)
    {Q a} (ha : Approximation (p.operator W.S W.T) (p.path W.S W.T 0) Q a)
    (he : ∀ ε ∈ Ioo (0:ℝ) 1, Intertwines (sourceAction W) (targetAction W) (Q ε))
    (r : ℕ → ℝ) (hr' : ∀ n, r n ∈ Ioo (0:ℝ) 1) (ht : Tendsto r atTop (𝓝 0)) :
    ∃ (δ : PositiveDensity d.M) (ν : Sobolev.DensityMeasure δ) (m : W.T.bundle.Metric)
      (I : Sobolev.Partition W.S.bundle univ) (O : Sobolev.Partition W.T.bundle univ)
      (C : Comparison ν m (p.operator W.S W.T) (reverseGrid W) I O 0)
      (U : UnitaryModel (sourceAction W) ν C.X) (V : UnitaryModel (targetAction W) ν C.Y)
      (L : ℕ → C.X.V →L[ℂ] C.Y.V),
      (∀ n, Psi.ExtendsAction ν C.X C.Y (Q (r n)) (L n)) ∧
      Tendsto (fun n => changeNorm U.l V.l (L n)) atTop (𝓝 (changeNorm U.l V.l C.L)) ∧
      ∀ᶠ n in atTop, ∃ (f : IsFredholm (changeNorm U.l V.l (L n)))
        (e : Equivariant.Intertwines (modelAction U) (modelAction V) (changeNorm U.l V.l (L n))),
        ∀ g, char (Equivariant.index _ _ _ f e) g =
          trace ℂ _ (u g) - trace ℂ _ (v g) := by
  obtain ⟨δ,ν,m,I,O,C,U,V,R,hs,hd,hA,hB⟩ := grid_regular W hr hp
  have hsrc : ∀ g x, PairTranslates J.src Z g x (R.src g x) := by
    rw [hs]
    exact fun g x => ⟨translates J.src g x.1,translates Z g x.2⟩
  have hdst : ∀ g y, PairTranslates J.hor J.ver g y (R.dst g y) := by
    rw [hd]
    exact fun g y => ⟨translates J.hor g y.1,translates J.ver g y.2⟩
  obtain ⟨T,L,hT,hL,tL⟩ := converge W.closed ν C.X C.Y ha r hr' ht
  have eq := EllipticRegularity.uniqueExtension W.closed hT C.hl
  subst T
  have lim := ((norm_continuous U V).tendsto _).comp tL
  refine ⟨δ,ν,m,I,O,C,U,V,L,hL,lim,?_⟩
  have inter := extended_intertwines U V C.i C.hi C.j C.hj (operator_equivariant W hp) C.hl
  filter_upwards [lim.eventually (stable_index R.fred inter)] with n hn
  have en := extended_intertwines U V C.i C.hi C.j C.hj (he _ (hr' n)) (hL n)
  obtain ⟨fn',eqn⟩ := hn en
  refine ⟨fn',en,fun g => ?_⟩
  dsimp only [Function.comp_apply] at eqn
  rw [eqn]
  have hc := regular_character R hsrc hdst hu hv g
  have same : Equivariant.index R.A R.B _ R.fred R.inter =
      Equivariant.index (modelAction U) (modelAction V) _ R.fred inter := by
    unfold Equivariant.index
    rw [hA,hB]
  rw [← same]
  exact hc

section
open ProductOrderReduction OrderChange
variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
    {D E : SmoothBundle M ℂ} (a : LinearAction z D) (b : LinearAction z E)

lemma inverse_order (hm : Closed M) :
    ∃ (g : RiemannianMetric M) (Q : Psi.Action D D), IsInvariant z g ∧
      Psi.PrincipalSymbol (-1) Q (radial g D (-1)) ∧ Function.Bijective Q ∧
      Intertwines a a Q := by
  obtain ⟨g,hg⟩ := invariantMetric hm z
  obtain ⟨ν,h,hi⟩ := invariantPairExists hm a hg
  obtain ⟨Q,hq,he⟩ := invariantQuantization hm a hg ((-1)/2)
  obtain ⟨R,hr,hs,er⟩ := equivariantSquare hm g hi hq he
  obtain ⟨A⟩ := partition_exists hm D
  obtain ⟨J,hj,hb,jq,qj,jj⟩ := correct hm A hr (radialElliptic g hr) hs
  exact ⟨g,_,hg,hj,hb,equivariantCorrection a er hb jq qj jj⟩

def sectionRep : Representation ℂ K.G D.sections where
  toFun := translate a
  map_one' := LinearMap.ext (translate_one a)
  map_mul' g h := LinearMap.ext (translate_mul a g h)

variable {δ : PositiveDensity M} {ν : Sobolev.DensityMeasure δ}
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition E univ}
    {X : Sobolev.Scale.Model δ I (0+1)} {Y : Sobolev.Scale.Model δ O 0}
    {a b} (U : UnitaryModel a ν X) (V : UnitaryModel b ν Y)

def classicalModel (hm : Closed M) {P : Psi.Action D E} {L : X.V →L[ℂ] Y.V}
    (i : D.sections →ₗ[ℂ] X.V) (hi : SmoothCoordinates ν X i)
    (j : E.sections →ₗ[ℂ] Y.V) (hj : SmoothCoordinates ν Y j)
    (ep : Psi.Elliptic 1 P) (he : Intertwines a b P) (hl : Psi.ExtendsAction ν X Y P L)
    (hf : IsFredholm (changeNorm U.l V.l L)) :
    Equivariant.RegularModel K.G P (changeNorm U.l V.l L) where
  src := sectionRep a
  dst := sectionRep b
  A := modelAction U
  B := modelAction V
  i := U.l.toLinearEquiv.toLinearMap.comp i
  j := V.l.toLinearEquiv.toLinearMap.comp j
  injI := U.l.injective.comp hi.1
  injJ := V.l.injective.comp hj.1
  denseI := U.l.surjective.denseRange.comp hi.2.1 U.l.continuous
  denseJ := V.l.surjective.denseRange.comp hj.2.1 V.l.continuous
  equivI := model_translate U i hi
  equivJ := model_translate V j hj
  extend := by
    intro f
    change V.l (L (U.l.symm (U.l (i f)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,← (hj.2.2 _ _).mp (hl f _ ((hi.2.2 _ _).mpr rfl))]
    rfl
  fred := hf
  inter := extended_intertwines U V i hi j hj he hl
  regular := by
    intro x
    obtain ⟨w,rfl⟩ := U.l.surjective x
    rintro ⟨y,hy⟩
    change V.l (j y) = V.l (L (U.l.symm (U.l w))) at hy
    rw [ContinuousLinearEquiv.symm_apply_apply] at hy
    obtain ⟨u,hu⟩ := D01_01.smoothPreimage hm ep hl w y ((hj.2.2 _ _).mpr (V.l.injective hy))
    exact ⟨u,congrArg U.l ((hi.2.2 _ _).mp hu)⟩
end

section
variable {M : Manifold} {D : SmoothBundle M ℂ} (F : Full D)

def sectionsEquiv : F.obj.sections ≃ₗ[ℂ] D.sections where
  toFun := Subtype.val
  invFun s := ⟨s,sub_eq_zero.mpr (full_act F s)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end

section
open Equivariant
lemma transfer_equiv {G X Y E F U V H K : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P : X →ₗ[ℂ] Y} {T : E →L[ℂ] F} {Q : U →ₗ[ℂ] V} {S : H →L[ℂ] K}
    (M : RegularModel G P T) (N : RegularModel G Q S)
    (e : X ≃ₗ[ℂ] U) (f : Y ≃ₗ[ℂ] V)
    (h : ∀ x, Q (e x) = f (P x))
    (he : ∀ g x, e (M.src g x) = N.src g (e x))
    (hf : ∀ g y, f (M.dst g y) = N.dst g (f y)) :
    index M.A M.B T M.fred M.inter = index N.A N.B S N.fred N.inter := by
  refine smoothTransferUnbundled M N e.toLinearMap f.toLinearMap e.symm.toLinearMap
    f.symm.toLinearMap h ?_ he hf (fun _ _ => e.symm_apply_apply _) ?_
    (fun _ _ => e.apply_symm_apply _) ?_
  · intro u
    apply f.injective
    simp [← h]
  · intro y
    simp
  · intro v
    simp

variable {K : CompactGroup} {M : Manifold} [MulAction K.G M] {z : BaseAction K M}
    {D E : SmoothBundle M ℂ} {a : LinearAction z D} {b : LinearAction z E}
    {S : SumBundle D E} {F : Full S.bundle}
    {A : SummandAction (G := K.G) K.G.model F.obj}
    {δ : PositiveDensity M} {ν : Sobolev.DensityMeasure δ}

lemma equiv_sections (h : Induced a b S F A) (hz : ∀ (g : K.G) x, g • x = z.act g x)
    (X : InvariantSpace ν A) (g : K.G) (s : F.obj.sections) :
    sectionsEquiv F (X.rep g s) = translate (sumAction h hz) g (sectionsEquiv F s) := by
  apply Subtype.ext
  funext x
  refine (X.translates g s x).trans ?_
  change (A.act g x (F.obj.project _ ((sectionsEquiv F s).val _))).val = _
  generalize sectionsEquiv F s = w
  obtain ⟨v,rfl⟩ := S.join.surjective w
  rw [sum_translate]
  exact induced_translate h hz g v x
end

section
open Psi.Summand
variable (W : GridSeam J p Z)
  {P : Psi.Action W.S.bundle W.T.bundle} {Q : Psi.Action W.S.bundle W.S.bundle}
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {L : E →L[ℂ] F}

/-- Change order by a bijection on smooth sections, then transfer the regular model to the chosen full summands. -/
lemma classical_closed (hm : MatrixGroup J.group)
    (R : Equivariant.RegularModel J.group.G P L)
    (hs : R.src = sectionRep (sourceAction W)) (ht : R.dst = sectionRep (targetAction W))
    (hb : Function.Bijective Q) (hq : Intertwines (sourceAction W) (sourceAction W) Q) :
    letI := W.base
    letI := W.smooth
    ∀ q : Seam W.a W.b, Path W.seam q →
      Psi.PrincipalSymbol 0 (P.comp Q) (extendSym (q.s 1)) →
      ClosedValue W.seam (Equivariant.index R.A R.B L R.fred R.inter) := by
  letI := W.base
  letI := W.smooth
  letI : ContMDiffMul J.group.G.model ∞ J.group.G := { contMDiff_mul := J.group.mul }
  letI : LieGroup J.group.G.model ∞ J.group.G := { contMDiff_inv := J.group.inv }
  obtain ⟨ι,ft,ρ,hc,_,hi⟩ := hm
  letI := Equivariant.secondCountableOfMatrix ρ hc hi
  intro q path pr
  obtain ⟨δ,ν,spaces⟩ := Equivariant.invariantModels (G := J.group.G) J.group.G.model W.closed
  obtain ⟨X⟩ := spaces _ W.a
  obtain ⟨Y⟩ := spaces _ W.b
  let B := compress W.D.obj W.E.obj (P.comp Q)
  let e := (sectionsEquiv W.D).trans (LinearEquiv.ofBijective Q hb)
  let f := sectionsEquiv W.E
  have comm (x) : P (e x) = f (B x) :=
    (full_act W.E (P (Q (sectionsEquiv W.D x)))).symm
  have src (g x) : e (X.rep g x) = R.src g (e x) := by
    rw [hs]
    change Q (sectionsEquiv W.D (X.rep g x)) = translate (sourceAction W) g (Q _)
    rw [equiv_sections W.source W.agrees]
    exact (intertwines_iff _ _ _).mp hq g _
  have dst (g x) : f (Y.rep g x) = R.dst g (f x) := by
    rw [ht]
    exact equiv_sections W.target W.agrees Y g x
  have eqv (g x) : B (X.rep g x) = Y.rep g (B x) := by
    apply f.injective
    rw [← comm,src,R.commutes,comm,dst]
  have principal : Principal 0 B (q.s 1) :=
    Equivariant.Quantization.compressed LocalCalculus.compression W.closed pr
  obtain ⟨l,el⟩ := liftSpecified X Y W.closed principal eqv
  have el' (x) : P (e x) = f (l.P x) := by rw [el,comm]
  have eq : l.value = Equivariant.index R.A R.B L R.fred R.inter :=
    transfer_equiv l.model R e f el' (by rw [l.src]; exact src) (by rw [l.dst]; exact dst)
  obtain ⟨C,N,r,_,_,hr,hrep⟩ := pr
  refine ⟨q,path,⟨C,r,hr.1,hrep⟩,?_⟩
  rw [← eq]
  exact l.computes Equivariant.perturbation W.closed
end

section
open LocalCalculus JointExpansions.AN19 Psi.Summand
open private localChart source invSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
variable {M : Manifold} {D T : Psi.Summand M}

lemma univ_edge {x : M} {r : ℝ} {ξ : Cotangent M x} (h : Edge univ x r ξ) :
    r = 1 ∧ ξ ≠ 0 := by
  have hr := h.2.1.resolve_right (not_not.mpr (mem_univ x))
  exact ⟨hr,h.2.2.resolve_left (by rw [hr]; exact one_ne_zero)⟩

lemma principal_cont (hm : Closed M) {σ : D.Symb T}
    (hs : Psi.HomogeneousSymbol 0 (extendSym σ)) :
    ContinuousSeam univ (fun _ _ => σ) := by
  let V : M → View D.B T.B := fun a =>
    ⟨a,localChart D.B T.B hm a,
      fun x hx => and_assoc.mpr ((source D.B T.B hm a x).mp hx),
      fun _ _ _ => rfl,invSmooth D.B T.B hm a⟩
  have cover (x : M) : ∃ a, x ∈ (V a).chart.source :=
    ⟨x,(source D.B T.B hm x x).mpr ⟨mem_extChartAt_source x,D.B.covers x,T.B.covers x⟩⟩
  let C := grid hm V cover
  intro a v z hz
  have hx : C.base z.2.1 ∈ (C.atlas.chart a).source :=
    (source D.B T.B hm a _).mpr (and_assoc.mp hz.2.1)
  have hn : WithLp.toLp 2 z.2.2.2 ≠ (0 : E M.dim) := by
    intro eq
    have : z.2.2.2 = 0 := congrArg WithLp.ofLp eq
    exact (univ_edge hz.2.2).2 (by rw [this]; exact map_zero _)
  let f := fun p : ℝ × M × ℝ × (Fin M.dim → ℝ) =>
    (C.atlas.chart a (C.base p.2.1), (WithLp.toLp 2 p.2.2.2 : E M.dim))
  have cx : ContinuousAt (fun p : ℝ × M × ℝ × (Fin M.dim → ℝ) => p.2.1) z :=
    continuous_snd.fst.continuousAt
  have cf : ContinuousAt f z := by
    have ha : ContinuousAt (V a).chart z.2.1 := (V a).chart.continuousAt hx
    exact (ha.comp (f := fun p : ℝ × M × ℝ × (Fin M.dim → ℝ) => p.2.1) cx).prodMk_nhds
      ((PiLp.continuous_toLp 2 (fun _ : Fin M.dim => ℝ)).comp
        continuous_snd.snd.snd).continuousAt
  have cm (i j) : ContinuousAt (fun p => BoundaryField.field C σ a (f p) i j) z := by
    have o : IsOpen ((C.atlas.chart a).target ×ˢ {η : E M.dim | η ≠ 0}) :=
      (C.atlas.chart a).open_target.prod isOpen_ne
    exact ((BoundaryField.regularOfHomogeneous C hm hs a i j).continuousOn.continuousAt
      (o.mem_nhds (x := f z) ⟨(C.atlas.chart a).map_source hx,hn⟩)).comp (f := f) cf
  apply ContinuousAt.continuousWithinAt
  refine ContinuousAt.congr (show ContinuousAt
    (fun p => Matrix.toLin' (BoundaryField.field C σ a (f p)) v) z from ?_) ?_
  · apply continuousAt_pi.mpr
    intro i
    simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
    exact tendsto_finsetSum _ fun j _ => (cm i j).mul continuousAt_const

  · filter_upwards [cx.preimage_mem_nhds
      ((V a).chart.open_source.mem_nhds hx)] with p hp
    simp only [f,BoundaryField.field,back_chart C a hp,Matrix.toLin'_toMatrix']
    rfl

lemma make_seam {K : CompactGroup} [MulAction K.G M]
    [ContMDiffSMul K.G.model M.model ∞ K.G M]
    {a : Equivariant.SummandAction (G := K.G) K.G.model D}
    {b : Equivariant.SummandAction (G := K.G) K.G.model T}
    (hm : Closed M) {P : Psi.Action D.B T.B} {σ : D.Symb T}
    (hs : Psi.PrincipalSymbol 0 P (extendSym σ))
    (hi : Equivariant.InvariantSymbol a b σ) (he : Equivariant.SymbolInvertible σ) :
    ∃ q : Seam a b, q.s 1 = σ := by
  have hh : Psi.HomogeneousSymbol 0 (extendSym σ) := by
    obtain ⟨C,N,r,_,_,hr,hr'⟩ := hs
    exact ⟨C,r,hr.1,hr'⟩
  let := hm.1
  refine ⟨⟨univ,isCompact_univ,fun _ _ _ => trivial,fun _ => σ,principal_cont hm hh,
    fun x _ ξ h => he x ξ (univ_edge h).2,?_,fun _ h => (h trivial).elim,
    fun g x _ ξ h => hi g x ξ (univ_edge h).2⟩,rfl⟩
  intro x r ξ h c hc
  have e := CalkinSymbol.homogeneous hs x ξ (univ_edge h).2 hc
  simp only [Real.rpow_zero,Complex.ofReal_one,one_smul] at e
  apply LinearMap.ext
  intro v
  have hv : D.project x v.val = v := Subtype.ext (sub_eq_zero.mp v.property)
  have eq := LinearMap.congr_fun e v.val
  simp only [extendSym,LinearMap.comp_apply,hv] at eq
  exact Subtype.ext eq
end

section
open Psi.Summand
variable (W : GridSeam J p Z)

lemma invariant_of_symbol {σ : W.D.obj.Symb W.E.obj}
    (hσ : SymbolIntertwines (sourceAction W) (targetAction W) (extendSym σ)) :
    letI := W.base
    letI := W.smooth
    Equivariant.InvariantSymbol W.a W.b σ := by
  letI := W.base
  letI := W.smooth
  intro g x ξ hn
  apply LinearMap.ext
  intro u
  let i := Equivariant.backMap (M := d.M) J.group.G.model g
  have hi : i.f = J.z.act g⁻¹ := funext (W.agrees _)
  have ht := inverse_val W.source W.agrees g x u
  have eq := sym_heq σ (W.agrees g⁻¹ x) (push_eq i g⁻¹ hi x ξ)
    (Equivariant.inverseAct W.a g x u) _ ht
  have e := hσ g⁻¹ x ξ hn u.val
  have hu : W.D.obj.project x u.val = u := Subtype.ext (sub_eq_zero.mp u.property)
  have ev : extendSym σ x ξ u.val = (σ x ξ u).val := by
    simp only [extendSym,LinearMap.comp_apply,hu]; rfl
  erw [ev] at e
  have eb := inverse_val W.target W.agrees g x (σ x ξ u)
  have es : σ _ (Excision.push i x ξ) (Equivariant.inverseAct W.a g x u) =
      Equivariant.inverseAct W.b g x (σ x ξ u) :=
    Subtype.ext (eq_of_heq ((eq.trans (heq_of_eq e)).trans eb.symm))
  change W.b.act g x (σ _ (Excision.push i x ξ) (Equivariant.inverseAct W.a g x u)) = _
  rw [es,Control.act_inverseAct]

lemma full_project {M : Manifold} {B : SmoothBundle M ℂ} (F : Full B) (x : M)
    (v : B.fiber x) : (F.obj.project x v).val = v := by
  change F.e.symbol x 0 v = v
  rw [F.identity,id_apply]

lemma extend_restrict (σ : Psi.Symbol W.S.bundle W.T.bundle) :
    extendSym (restrictSym W.D.obj W.E.obj σ) = σ := by
  funext x ξ
  apply LinearMap.ext
  intro v
  change (W.E.obj.project x (σ x ξ (W.D.obj.project x v).val)).val = _
  erw [full_project,full_project]
  rfl
end

section
open CalkinSymbol
variable {M : Manifold} {D T : SmoothBundle M ℂ}

def PositiveMix (σ ρ : Psi.Symbol D T) : Prop :=
  ∀ x ξ, ξ ≠ 0 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
    Function.Bijective ((a : ℂ) • σ x ξ + (b : ℂ) • ρ x ξ)

/-- On the unit cosphere the inverse symbol times the approximation error has norm less than one. A kernel vector of a positive combination would contradict this bound. -/
lemma eventual_mix (hm : Closed M) {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ}
    (X : Sobolev.Scale.Model δ I (0+1)) (Y : Sobolev.Scale.Model δ O 0)
    {P : Psi.Action D T} {σ : Psi.Symbol D T} {Q a}
    (ha : Approximation P σ Q a) (he : ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ))
    (r : ℕ → ℝ) (hr : ∀ n, r n ∈ Ioo (0:ℝ) 1) (ht : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, PositiveMix σ (a (r n)) := by
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hm
  let h := D01_01.partitionMetric I
  let k := D01_01.partitionMetric O
  obtain ⟨⟨τ,inv⟩,hu⟩ := ProductFredholm.uniform g h k ha he r hr ht
  obtain ⟨W,wh,_,_⟩ := levels hm ν g D h _ I X
  obtain ⟨Z,zk,_,_⟩ := levels hm ν g T k _ O Y
  obtain ⟨K,hK⟩ := (extension hm Z W).1 τ inv.1
  obtain ⟨B,hB⟩ := quantizedBound hm Z W hK
  rw [wh,zk] at hB
  have bn := hB.1
  let ε := (B+1)⁻¹
  have ep : 0 < ε := by unfold ε; positivity
  have small : B * ε < 1 := by
    rw [show ε = (B+1)⁻¹ from rfl,← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  filter_upwards [hu ε ep] with n hn
  intro x ξ hξ s t hs ht' hst
  let e := LinearEquiv.ofBijective (σ x ξ) (he x ξ hξ)
  let := Module.Finite.equiv (D.coord x x).symm
  let := Module.Finite.equiv e
  rw [Function.Bijective,← LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq,and_self]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hne
  obtain ⟨c,hc,hξ'⟩ := normalize g x ξ hξ
  let η := c • ξ
  have eq : (s:ℂ) • σ x η v + (t:ℂ) • a (r n) x η v = 0 := by
    change (s:ℂ) • σ x ξ v + (t:ℂ) • a (r n) x ξ v = 0 at hv
    unfold η
    rw [limit_order_one ha (cotLength g) (bundleLength h) (bundleLength k) x ξ hξ c hc,
      order_one (ha.2.1 _ (hr n)) x ξ hξ c hc,smul_comm (s:ℂ),smul_comm (t:ℂ),
      ← smul_add,hv,smul_zero]
  have idv : τ x η (σ x η v) = v := LinearMap.congr_fun (inv.2 x η hξ').1 v
  let w := τ x η (σ x η v - a (r n) x η v)
  have bound : lengthAt h x w ≤ B * ε * lengthAt h x v :=
    (boundIff (g := g) (hB.comp hn.flip).1).mp (hB.comp hn.flip) x η hξ' v
  have pos := (bundleLength h).pos x v hne
  have lt : (bundleLength h).size x w < (bundleLength h).size x v :=
    bound.trans_lt (mul_lt_of_lt_one_left pos small)
  have rel : ((s+t:ℝ) : ℂ) • v = (t:ℂ) • w := by
    have ee := congrArg (τ x η) eq
    rw [map_add,map_smul,map_smul,idv,map_zero] at ee
    unfold w
    rw [map_sub,idv,smul_sub,Complex.ofReal_add,add_smul,eq_neg_of_add_eq_zero_left ee]
    abel
  have el := congrArg ((bundleLength h).size x) rel
  rw [(bundleLength h).scale,(bundleLength h).scale,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hst.le,Real.norm_of_nonneg ht'] at el
  have nw : 0 ≤ (bundleLength h).size x w := Real.sqrt_nonneg _
  nlinarith [mul_lt_mul_of_pos_left lt hst,mul_nonneg hs nw]
end

section
open Psi.Summand OrderChange
variable (W : GridSeam J p Z)

lemma full_bijective {M : Manifold} {B : SmoothBundle M ℂ} (F : Full B) (x : M) :
    Function.Bijective (F.obj.project x) :=
  ⟨fun u v e => (full_project F x u).symm.trans
    ((congrArg Subtype.val e).trans (full_project F x v)),
    fun v => ⟨v.val,Subtype.ext (full_project F x v.val)⟩⟩

lemma recover_bijective (σ : W.D.obj.Symb W.E.obj) (x : d.M) (ξ : Cotangent d.M x)
    (h : Function.Bijective (extendSym σ x ξ)) : Function.Bijective (σ x ξ) := by
  constructor
  · intro v w e
    obtain ⟨r,rfl⟩ := (full_bijective W.D x).2 v
    obtain ⟨s,rfl⟩ := (full_bijective W.D x).2 w
    exact congrArg _ (h.1 (congrArg Subtype.val e))
  · intro v
    obtain ⟨r,hr⟩ := h.2 v.val
    exact ⟨W.D.obj.project x r,Subtype.ext hr⟩

def lowered {M : Manifold} {D T : SmoothBundle M ℂ} (g : RiemannianMetric M)
    (ρ : Psi.Symbol D T) : Psi.Symbol D T :=
  fun x ξ => (ρ x ξ).comp (radial g D (-1) x ξ)

lemma lowered_eq {M : Manifold} {D T : SmoothBundle M ℂ} (g : RiemannianMetric M)
    (ρ : Psi.Symbol D T) (x : M) (ξ : Cotangent M x) :
    lowered g ρ x ξ = (((cotLength g).size x ξ : ℂ)⁻¹) • ρ x ξ := by
  apply LinearMap.ext
  intro v
  simp only [lowered,radial,cotLength,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,map_smul,Real.rpow_neg_one,Complex.ofReal_inv]

/-- The two positive radial denominators can differ. Absorb their reciprocals into the two coefficients of the segment. -/
lemma segment_bijective {ρ : Psi.Symbol W.S.bundle W.T.bundle}
    (h : PositiveMix (p.path W.S W.T 0) ρ) (g : RiemannianMetric d.M) :
    letI := W.base
    letI := W.smooth
    ∀ (q : Seam W.a W.b), extendSym (q.s 1) = lowered g ρ →
      Path W.seam q := by
  letI := W.base
  letI := W.smooth
  intro q he
  let := W.closed.1
  apply Path.ofSegment (K := univ) isCompact_univ (fun _ _ _ => trivial)
    (subset_univ _) (subset_univ _)
  intro t ht x r ξ hx
  obtain ⟨rfl,hn⟩ := univ_edge hx
  apply recover_bijective W (Equivariant.Relative.segment W.seam q t 1) x ξ
  have eq : extendSym (Equivariant.Relative.segment W.seam q t 1) x ξ =
      (1-(t:ℂ)) • extendSym (W.seam.s 1) x ξ + (t:ℂ) • extendSym (q.s 1) x ξ := by
    apply LinearMap.ext
    intro v
    rfl
  erw [eq,he,lowered_eq,W.outer x ξ hn,smul_smul,smul_smul]
  have na := W.norm.pos x ξ hn
  have nb := (cotLength g).pos x ξ hn
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h2 := ht.1
  have pos : 0 < (1-t)*(W.norm.size x ξ)⁻¹ + t*((cotLength g).size x ξ)⁻¹ := by
    rcases h2.eq_or_lt with h0|hp
    · rw [← h0]; simp [na]
    · positivity
  simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv]
    using! h x ξ hn _ _ (mul_nonneg h1 (inv_nonneg.mpr na.le))
      (mul_nonneg h2 (inv_nonneg.mpr nb.le)) pos

lemma positive_right {M : Manifold} {D T : SmoothBundle M ℂ} {σ ρ : Psi.Symbol D T}
    (h : PositiveMix σ ρ) (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) :
    Function.Bijective (ρ x ξ) := by
  simpa using h x ξ hn 0 1 le_rfl zero_le_one (by norm_num)
end

section
open Psi.Summand ProductOrderReduction
variable (W : GridSeam J p Z)

lemma close_approximant {P : Psi.Action W.S.bundle W.T.bundle}
    {ρ : Psi.Symbol W.S.bundle W.T.bundle}
    (hp : Psi.PrincipalSymbol 1 P ρ)
    (he : Intertwines (sourceAction W) (targetAction W) P)
    (hmix : PositiveMix (p.path W.S W.T 0) ρ) :
    letI := W.base
    letI := W.smooth
    ∃ (Q : Psi.Action W.S.bundle W.S.bundle) (q : Seam W.a W.b),
      Function.Bijective Q ∧ Intertwines (sourceAction W) (sourceAction W) Q ∧
      Path W.seam q ∧ Psi.PrincipalSymbol 0 (P.comp Q) (extendSym (q.s 1)) := by
  letI := W.base
  letI := W.smooth
  obtain ⟨g,Q,hg,hq,hb,eq⟩ := inverse_order (sourceAction W) W.closed
  obtain ⟨_,hav⟩ := classicalAveraging W.closed (sourceAction W) (targetAction W) hp
  have hρ := symbol_of_fixed (sourceAction W) (targetAction W) W.closed hp he hav
  have hlow : SymbolIntertwines (sourceAction W) (targetAction W) (lowered g ρ) := by
    intro k x ξ hn w
    simp only [lowered,LinearMap.comp_apply,radialInvariant hg (sourceAction W) (-1) k x ξ hn,
      hρ k x ξ hn]
  let σ := restrictSym W.D.obj W.E.obj (lowered g ρ)
  have ext : extendSym σ = lowered g ρ := extend_restrict W _
  have principal : Psi.PrincipalSymbol 0 (P.comp Q) (extendSym σ) := by
    rw [ext]
    have e := LocalCalculus.composition W.closed hq hp
    rw [show (1:ℝ) + -1 = 0 by norm_num] at e
    exact e
  have inv : Equivariant.InvariantSymbol W.a W.b σ :=
    invariant_of_symbol W (by rw [ext]; exact hlow)
  have iso : Equivariant.SymbolInvertible σ := by
    intro x ξ hn
    apply recover_bijective W σ x ξ
    rw [ext,lowered_eq]
    simpa only [Complex.ofReal_zero,zero_smul,zero_add,Complex.ofReal_inv] using!
      hmix x ξ hn 0 ((cotLength g).size x ξ)⁻¹ le_rfl
        (inv_nonneg.mpr ((cotLength g).pos x ξ hn).le)
        (by simpa using inv_pos.mpr ((cotLength g).pos x ξ hn))
  obtain ⟨q,hq'⟩ := make_seam (K := J.group) W.closed principal inv iso
  refine ⟨Q,q,hb,eq,segment_bijective W hmix g q (by rw [hq',ext]),?_⟩
  rw [hq']
  exact principal
end

/-- The external hypotheses supply the smooth equivariance and the grid comparison needed here. The proof also works when the principal bundle has additional charts. -/
theorem character : Spec.character := by
  intro d J c p Z hm _ _ hr _ _ _ hp W u v hu hv
  letI := W.base
  letI := W.smooth
  obtain ⟨P,a,ha,he⟩ := averaged_grid W hp
  let r := fun n : ℕ => 1 / ((n+1 : ℕ) + 1 : ℝ)
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hn (n) : r n ∈ Ioo (0:ℝ) 1 := by
    unfold r
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by simp; positivity)⟩
  obtain ⟨δ,ν,m,I,O,C,U,V,L,hL,_,hc⟩ := limit_character W hr hp hu hv ha he r hn ht
  have mix := eventual_mix W.closed ν C.X C.Y ha (grid_bijective W) r hn ht
  obtain ⟨n,⟨f,e,eq⟩,hpos⟩ := (hc.and mix).exists
  have hpr := ha.2.1 _ (hn n)
  have hact := he _ (hn n)
  obtain ⟨Q,q,hb,hq,path,principal⟩ := close_approximant W hpr hact hpos
  have ell : Psi.Elliptic 1 (P (r n)) := ⟨_,hpr,positive_right hpos⟩
  let R := classicalModel U V W.closed C.i C.hi C.j C.hj ell hact (hL n) f
  exact ⟨_,classical_closed W hm R rfl rfl hb hq q path principal,eq⟩

end IndexGeometry.GEO12.Support.BottGridCharacter
