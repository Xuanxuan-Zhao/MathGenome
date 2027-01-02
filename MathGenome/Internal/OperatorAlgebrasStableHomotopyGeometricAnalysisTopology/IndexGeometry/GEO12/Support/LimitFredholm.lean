import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LimitFredholm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantIndex

noncomputable section
namespace IndexGeometry.GEO12.LimitFredholm
open Psi Sobolev.Scale CalkinSymbol ExpandedFA.Fredholm Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 1000000
variable {M : Manifold} {D T : SmoothBundle M ℂ} {d : PositiveDensity M}
  {ν : Sobolev.DensityMeasure d} {g : RiemannianMetric M} {s t : ℝ}

lemma identityClass (hM : Closed M) (X : Level ν g D s) {σ L}
    (hl : Quantized X X σ L)
    (he : ∀ x (ξ : Cotangent M x), ξ (Geometry.sharp g x ξ) = 1 → σ x ξ = LinearMap.id) :
    IsCompactOperator (L - ContinuousLinearMap.id ℂ X.V) := by
  have hp : PrincipalSymbol (s-s) (LinearMap.id : Action D D) (fun _ _ => LinearMap.id) := by
    simpa using scalarId hM D 1
  have hi := CalkinSymbol.classical X X hp (L := ContinuousLinearMap.id ℂ X.X.V)
    (fun _ _ hx => hx)
  have e : CalkinSymbol.transport X X (ContinuousLinearMap.id ℂ X.X.V) = ContinuousLinearMap.id ℂ X.V := by
    ext x
    simp [CalkinSymbol.transport]
  rw [e] at hi
  have hb : Bound g X.h X.h (σ - fun _ _ => LinearMap.id) 0 := by
    refine ⟨le_rfl,fun x ξ h v => ?_⟩
    have hz : X.h.h x 0 0 = 0 := by simpa using X.h.linear x 0 0 0
    simp [he x ξ h,hz]
  let : IsClosed (ideal X.V X.V : Set (X.V →L[ℂ] X.V)) := (quotient (E := X.V) (F := X.V) (G := X.V)).1
  exact (cls_eq_iff _ _).mp (sub_eq_zero.mp (norm_le_zero_iff.mp (lipschitz hM X X hl hi hb)))

theorem lift : Spec.lift := by
  intro M hm D T d ν g s t X Y σ τ L hl hi
  obtain ⟨K,hk⟩ := (extension hm Y X).1 τ hi.1
  have a := identityClass hm X (multiplication hm X Y X hl hk) (fun x ξ h => (hi.2 x ξ h).1)
  have b := identityClass hm Y (multiplication hm Y X Y hk hl) (fun x ξ h => (hi.2 x ξ h).2)
  exact ⟨⟨K,hk,a,b⟩,(IndexGeometry.AN10.Fredholm.atkinson L).mpr ⟨K,
    (ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr a,
    (ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr b⟩⟩

section
variable {G E F H K : Type} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
open Equivariant

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] [CompleteSpace K] in
lemma kerMono (T : E →L[ℂ] F) (S : H →L[ℂ] K) (ht : IsFredholm T) (hs : IsFredholm S)
    (a : E →L[ℂ] H) (ha : Function.Injective a) (h : ∀ x, T x = 0 → S (a x) = 0) :
    Module.finrank ℂ T.ker ≤ Module.finrank ℂ S.ker ∧
    (Module.finrank ℂ T.ker = Module.finrank ℂ S.ker →
      ∀ y, S y = 0 → ∃ x, T x = 0 ∧ a x = y) := by
  have := ht.2.1
  have := hs.2.1
  let f : T.ker →ₗ[ℂ] S.ker := (a.toLinearMap.comp T.ker.subtype).codRestrict S.ker
    fun x => h _ x.property
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (ha (congrArg Subtype.val e))
  refine ⟨LinearMap.finrank_le_finrank_of_injective inj,fun he y hy => ?_⟩
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp inj ⟨y,hy⟩
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

lemma adjInj (b : F →L[ℂ] K) (hb : DenseRange b) : Function.Injective b.adjoint := by
  intro x y e
  apply ext_inner_right ℂ
  intro z
  refine congrFun (hb.equalizer ((continuous_const (y := x)).inner continuous_id)
    ((continuous_const (y := y)).inner continuous_id) ?_) z
  funext v
  change inner ℂ x (b v) = inner ℂ y (b v)
  rw [← ContinuousLinearMap.adjoint_inner_left,e,ContinuousLinearMap.adjoint_inner_left]

lemma nested (T : E →L[ℂ] F) (S : H →L[ℂ] K) (ht : IsFredholm T) (hs : IsFredholm S)
    (a : E →L[ℂ] H) (b : F →L[ℂ] K) (ha : Function.Injective a) (hb : DenseRange b)
    (e : S.comp a = b.comp T) (hi : fredholmIndex T ht = fredholmIndex S hs) :
    (∀ y, S y = 0 ↔ ∃ x, T x = 0 ∧ a x = y) ∧
    (∀ x, T.adjoint x = 0 ↔ ∃ y, S.adjoint y = 0 ∧ b.adjoint y = x) := by
  have p (x) (hx : T x = 0) : S (a x) = 0 := by
    rw [← ContinuousLinearMap.comp_apply,e,ContinuousLinearMap.comp_apply,hx,map_zero]
  have q (y) (hy : S.adjoint y = 0) : T.adjoint (b.adjoint y) = 0 := by
    have r := congrArg ContinuousLinearMap.adjoint e
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp] at r
    rw [← ContinuousLinearMap.comp_apply,← r,ContinuousLinearMap.comp_apply,hy,map_zero]
  obtain ⟨u,v⟩ := kerMono T S ht hs a ha p
  obtain ⟨w,z⟩ := kerMono _ _ hs.adjoint ht.adjoint _ (adjInj b hb) q
  rw [IndexGeometry.AN10.Fredholm.hilbertIndex,IndexGeometry.AN10.Fredholm.hilbertIndex] at hi
  refine ⟨fun y => ⟨v (by omega) y,?_⟩,fun x => ⟨z (by omega) x,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    exact p x hx
  · rintro ⟨y,hy,rfl⟩
    exact q y hy

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] [CompleteSpace K] in
lemma multEq {A : Equivariant.Action G E} {C : Equivariant.Action G H}
    (T : E →L[ℂ] F) (S : H →L[ℂ] K) (a : E →L[ℂ] H)
    (ha : Function.Injective a) (ea : Intertwines A C a)
    (h : ∀ y, S y = 0 ↔ ∃ x, T x = 0 ∧ a x = y) (g : G) (z : ℂ) :
    multiplicity T (A g) z = multiplicity S (C g) z := by
  let f : (T.comp (weight (A g) z).subtypeL).ker →ₗ[ℂ]
      (S.comp (weight (C g) z).subtypeL).ker := {
    toFun x := ⟨⟨a x.val.val,ea.maps g z _ x.val.property⟩,(h _).mpr ⟨_,x.property,rfl⟩⟩
    map_add' x y := Subtype.ext (Subtype.ext (map_add a _ _))
    map_smul' c x := Subtype.ext (Subtype.ext (map_smul a _ _)) }
  suffices Function.Bijective f from congrArg Nat.cast (LinearEquiv.ofBijective f this).finrank_eq
  constructor
  · exact fun _ _ e => Subtype.ext (Subtype.ext (ha (congrArg (fun v => v.val.val) e)))
  · intro y
    obtain ⟨x,hx,ex⟩ := (h y.val.val).mp y.property
    have wx : x ∈ weight (A g) z := by
      apply mem_weight.mpr
      apply ha
      rw [ea,map_smul,ex,mem_weight.mp y.val.property]
    exact ⟨⟨⟨x,wx⟩,hx⟩,Subtype.ext (Subtype.ext ex)⟩

theorem compare : Spec.compare := by
  intro G E F H K _ _ _ _ _ _ _ _ _ _ _ _ _ A B C D T S ht hs et es a b ea eb ha hb e hi
  obtain ⟨u,v⟩ := nested T S ht hs a b ha hb e hi
  funext g z
  exact congrArg₂ (· - ·) (multEq T S a ha ea u g z) (multEq _ _ _ (adjInj b hb) eb.adjoint v g z).symm
end

theorem average : Spec.average := by
  intro G E F _ _ _ _ _ _ μ _ _ _ _ _ _ _ _ A B ha hb L hf e U hu
  obtain ⟨R,hr,h⟩ := Equivariant.strongAverage μ A B ha hb
  have fix := (h L).2.2.1 e
  have rc : Tendsto R (𝓝 L) (𝓝 L) := by
    simpa only [fix] using R.continuous.tendsto L
  refine ⟨fun n => R (U n),fun n => (h _).1,fun n => ?_,rc.comp hu,?_⟩
  · calc
      _ = ‖R (U n - L)‖ := by rw [map_sub,fix]
      _ ≤ ‖U n - L‖ := (R.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hr)
  obtain ⟨r,hr',hs⟩ := Metric.mem_nhds_iff.mp
    (rc.eventually (IndexGeometry.AN10.Fredholm.localConstancy L hf))
  let : PreconnectedSpace (Metric.ball L r) := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball L r).isPreconnected
  let S := fun x : Metric.ball L r => R x.val
  have fs (x) : IsFredholm (S x) := (hs x.property).choose
  have es (x) : Equivariant.Intertwines A B (S x) := (h _).2.1
  filter_upwards [hu.eventually (Metric.ball_mem_nhds L hr')] with n hn
  let x : Metric.ball L r := ⟨U n,hn⟩
  let y : Metric.ball L r := ⟨L,Metric.mem_ball_self hr'⟩
  refine ⟨fs x,es x,(Equivariant.path G E F A B S
    (R.continuous.comp continuous_subtype_val) fs es x y).trans ?_⟩
  funext g z
  unfold Equivariant.index
  rw [show S y = L from fix]

variable {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ}
    {h : D.Metric} {k : T.Metric} {m : ℝ} {σ : Symbol D T} {τ : Symbol T D}
    {P : ℕ → Action D T} {ρ : ℕ → Symbol D T}

lemma atLevel (hm : Closed M) (ν : Sobolev.DensityMeasure d)
    (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B t)
    (he : s-t = m) (hp : ∀ n, PrincipalSymbol m (P n) (ρ n))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Bound g h k (ρ n - σ) ε)
    (hi : Inverse g σ τ) (U : ℕ → X.V →L[ℂ] Y.V) (L : X.V →L[ℂ] Y.V)
    (ha : ∀ n, ExtendsAction ν X Y (P n) (U n)) (hl : Tendsto U atTop (𝓝 L)) :
    IsFredholm L := by
  obtain ⟨W,wh,wa,wx⟩ := levels hm ν g D h s A X
  obtain ⟨Z,zk,zb,zy⟩ := levels hm ν g T k t B Y
  subst A B h k m
  have ex := eq_of_heq wx
  have ey := eq_of_heq zy
  subst X Y
  have hc : Continuous (CalkinSymbol.transport W Z) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have q : Quantized W Z σ (CalkinSymbol.transport W Z L) :=
    ⟨P,ρ,U,fun n => ⟨hp n,ha n⟩,hu,
      ((ideal W.V Z.V).continuous_mkQ.tendsto _).comp ((hc.tendsto _).comp hl)⟩
  have hf := (lift hm W Z q hi).2
  obtain ⟨hf',_⟩ := IndexGeometry.AN10.Fredholm.transportIndex _ hf
    (W.change.trans W.l2) (Z.change.trans Z.l2).symm
  convert hf' using 1
  ext x
  simp [CalkinSymbol.transport]

lemma eventuallyElliptic (hm : Closed M) (ν : Sobolev.DensityMeasure d)
    (A : Sobolev.Partition D univ) (B : Sobolev.Partition T univ)
    (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B t)
    (hp : ∀ n, PrincipalSymbol m (P n) (ρ n))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Bound g h k (ρ n - σ) ε)
    (hi : Inverse g σ τ) : ∀ᶠ n in atTop, Elliptic m (P n) := by
  obtain ⟨W,wh,_,_⟩ := levels hm ν g D h s A X
  obtain ⟨Z,zk,_,_⟩ := levels hm ν g T k t B Y
  obtain ⟨K,hK⟩ := (extension hm Z W).1 τ hi.1
  obtain ⟨b,hb⟩ := quantizedBound hm Z W hK
  rw [wh,zk] at hb
  have bn := hb.1
  let ε := (b+1)⁻¹
  have ep : 0 < ε := by unfold ε; positivity
  have small : b * ε < 1 := by
    rw [show ε = (b+1)⁻¹ from rfl,← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  filter_upwards [hu ε ep] with n hn
  refine ⟨ρ n,hp n,fun x ξ hξ => ?_⟩
  obtain ⟨c,hc,he⟩ := normalize g x ξ hξ
  obtain ⟨l,r⟩ := hi.2 x _ he
  let e : D.fiber x ≃ₗ[ℂ] T.fiber x :=
    { σ x (c • ξ) with
      invFun := τ x (c • ξ)
      left_inv := fun v => DFunLike.congr_fun l v
      right_inv := fun v => DFunLike.congr_fun r v }
  let := Module.Finite.equiv (D.coord x x).symm
  let := Module.Finite.equiv e
  rw [Function.Bijective,← LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq,and_self]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hne
  have h0 := (boundIff (g := g) (hb.comp hn.flip).1).mp (hb.comp hn.flip) x _ he v
  change lengthAt h x (τ x _ (σ x _ v - ρ n x _ v)) ≤ _ at h0
  rw [homogeneous (hp n) x ξ hξ hc,LinearMap.smul_apply,hv,smul_zero,sub_zero,
    ← LinearMap.comp_apply,l,LinearMap.id_apply] at h0
  exact (not_lt.mpr h0) (mul_lt_of_lt_one_left (Real.sqrt_pos.mpr (h.positive x v hne)) small)

section
variable (hm : Closed M) (ν : Sobolev.DensityMeasure d)
    (X : ∀ s : ℝ, Sobolev.Scale.Model d A (s+m)) (Y : ∀ s : ℝ, Sobolev.Scale.Model d B s)
    (U : ∀ s, ℕ → (X s).V →L[ℂ] (Y s).V) (L : ∀ s, (X s).V →L[ℂ] (Y s).V)
    (ha : ∀ s n, ExtendsAction ν (X s) (Y s) (P n) (U s n))
    (hl : ∀ s, Tendsto (U s) atTop (𝓝 (L s)))
    (hf : ∀ s, IsFredholm (L s))
    (hi : ∀ s t, fredholmIndex (L s) (hf s) = fredholmIndex (L t) (hf t))

include hm ha hl in
lemma commute (a : (X t).V →L[ℂ] (X s).V) (b : (Y t).V →L[ℂ] (Y s).V)
    (ea : ∀ x, ((X s).e.symm (a x)).val = ((X t).e.symm x).val)
    (eb : ∀ y, ((Y s).e.symm (b y)).val = ((Y t).e.symm y).val) :
    (L s).comp a = b.comp (L t) := by
  have eq (n) : (U s n).comp a = b.comp (U t n) := by
    apply EllipticRegularity.uniqueExtension hm (ν := ν) (P := P n) (X := X t) (Y := Y s)
    · intro f x hx
      exact ha s n f (a x) (by rw [ea]; exact hx)
    · intro f x hx
      rw [ContinuousLinearMap.comp_apply,eb]
      exact ha t n f x hx
  have c : Continuous (fun R : (X s).V →L[ℂ] (Y s).V => R.comp a) :=
    continuous_id.clm_comp continuous_const
  have c' : Continuous (fun R : (X t).V →L[ℂ] (Y t).V => b.comp R) :=
    continuous_const.clm_comp continuous_id
  exact tendsto_nhds_unique_of_eventuallyEq ((c.tendsto _).comp (hl s))
    ((c'.tendsto _).comp (hl t)) (Eventually.of_forall eq)

include hm ha hl in
lemma inclusions (hst : s ≤ t) :
    ∃ (a : (X t).V →L[ℂ] (X s).V) (b : (Y t).V →L[ℂ] (Y s).V),
      (∀ x, ((X s).e.symm (a x)).val = ((X t).e.symm x).val) ∧
      (∀ y, ((Y s).e.symm (b y)).val = ((Y t).e.symm y).val) ∧
      Function.Injective a ∧ DenseRange b ∧ (L s).comp a = b.comp (L t) := by
  obtain ⟨a,_,ea⟩ := model_inclusion (X s) (X t) (add_le_add_left hst m)
  obtain ⟨b,_,eb⟩ := model_inclusion (Y s) (Y t) hst
  have inj : Function.Injective a := by
    intro x y e
    apply (X t).e.symm.injective
    apply Subtype.ext
    rw [← ea,← ea,e]
  have dense : DenseRange b := by
    obtain ⟨j,dj,hj⟩ := Quantize.smoothMap hm ν (Y s)
    obtain ⟨k,_,hk⟩ := Quantize.smoothMap hm ν (Y t)
    refine Dense.mono (s₁ := range j) ?_ dj
    rintro _ ⟨f,rfl⟩
    exact ⟨k f,((hj f _).mp (by rw [eb]; exact (hk f _).mpr rfl)).symm⟩
  exact ⟨a,b,ea,eb,inj,dense,commute hm ν X Y U L ha hl a b ea eb⟩

include hm ha hl hi in
/-- Compare the limits themselves using arbitrary equivalent invariant Hilbert
norms. The actions on the original models need only respect inclusion. -/
theorem invariantOrders {G : Type} [Group G] [TopologicalSpace G]
    (R : ∀ r, G →* ((X r).V →L[ℂ] (X r).V))
    (S : ∀ r, G →* ((Y r).V →L[ℂ] (Y r).V))
    (V : ∀ r, Equivariant.UnitaryModel (R r)) (W : ∀ r, Equivariant.UnitaryModel (S r))
    (hst : s ≤ t)
    (er : ∀ g x y, ((X s).e.symm x).val = ((X t).e.symm y).val →
      ((X s).e.symm (R s g x)).val = ((X t).e.symm (R t g y)).val)
    (es : ∀ g x y, ((Y s).e.symm x).val = ((Y t).e.symm y).val →
      ((Y s).e.symm (S s g x)).val = ((Y t).e.symm (S t g y)).val)
    (el : ∀ r g x, L r (R r g x) = S r g (L r x)) :
    let F := fun r => (W r).e.toContinuousLinearMap.comp
      ((L r).comp (V r).e.symm.toContinuousLinearMap)
    ∃ (ft : IsFredholm (F t)) (fs : IsFredholm (F s))
      (et : Equivariant.Intertwines (V t).u (W t).u (F t))
      (eu : Equivariant.Intertwines (V s).u (W s).u (F s)),
      Equivariant.index _ _ _ ft et = Equivariant.index _ _ _ fs eu := by
  intro F
  have eqv (r) : Equivariant.Intertwines (V r).u (W r).u (F r) := by
    intro g x
    obtain ⟨z,rfl⟩ := (V r).e.surjective x
    simp [F,(V r).eq,(W r).eq,el]
  obtain ⟨ft,it⟩ := IndexGeometry.AN10.Fredholm.transportIndex _ (hf t) (V t).e.symm (W t).e
  obtain ⟨fs,is'⟩ := IndexGeometry.AN10.Fredholm.transportIndex _ (hf s) (V s).e.symm (W s).e
  obtain ⟨a,b,ea,eb,inj,dense,comm⟩ := inclusions hm ν X Y U L ha hl hst
  let i := (V s).e.toContinuousLinearMap.comp (a.comp (V t).e.symm.toContinuousLinearMap)
  let j := (W s).e.toContinuousLinearMap.comp (b.comp (W t).e.symm.toContinuousLinearMap)
  refine ⟨ft,fs,eqv t,eqv s,compare _ _ _ _ (F t) (F s) ft fs (eqv t) (eqv s) i j
    ?_ ?_ ?_ ?_ ?_ (it.trans ((hi t s).trans is'.symm))⟩
  · intro g x
    obtain ⟨z,rfl⟩ := (V t).e.surjective x
    have e : a (R t g z) = R s g (a z) :=
      (X s).e.symm.injective (Subtype.ext ((ea _).trans (er g _ _ (ea z)).symm))
    simp [i,(V t).eq,(V s).eq,e]
  · intro g x
    obtain ⟨z,rfl⟩ := (W t).e.surjective x
    have e : b (S t g z) = S s g (b z) :=
      (Y s).e.symm.injective (Subtype.ext ((eb _).trans (es g _ _ (eb z)).symm))
    simp [j,(W t).eq,(W s).eq,e]
  · exact (V s).e.injective.comp (inj.comp (V t).e.symm.injective)
  · exact (W s).e.surjective.denseRange.comp
      (dense.comp (W t).e.symm.surjective.denseRange b.continuous) (W s).e.continuous
  · ext x
    have e (z) : L s (a z) = b (L t z) := DFunLike.congr_fun comm z
    simp [i,j,F,e]

include hm ha hl hi in
lemma across (hst : s ≤ t) :
    (∀ x, L s x = 0 → ((X s).e.symm x).val ∈ Sobolev.H A (t+m)) ∧
    ∃ b : (Y t).V →L[ℂ] (Y s).V,
      (∀ y, ((Y s).e.symm (b y)).val = ((Y t).e.symm y).val) ∧
      ∀ y, (L t).adjoint y = 0 → ∃ z, b.adjoint z = y := by
  obtain ⟨a,b,ea,eb,inj,dense,comm⟩ := inclusions hm ν X Y U L ha hl hst
  obtain ⟨u,v⟩ := nested _ _ (hf t) (hf s) a b inj dense
    comm (hi t s)
  refine ⟨fun x hx => ?_,b,eb,fun y hy => ?_⟩
  · obtain ⟨z,_,rfl⟩ := (u x).mp hx
    rw [ea]
    exact ((X t).e.symm z).property
  · obtain ⟨z,_,e⟩ := (v y).mp hy
    exact ⟨z,e⟩

include hm ha hl hi in
lemma smoothDual (k : T.Metric) (y : (Y t).V) (hy : (L t).adjoint y = 0) :
    ∃ v : T.sections, ∀ (f : T.sections) z,
      Regular ν f.val ((Y t).e.symm z).val →
      inner ℂ y z = Sobolev.l2Pair ν k univ f.val v.val := by
  obtain ⟨Z⟩ := model_exists (d := d) hm B (-t)
  obtain ⟨p⟩ := C01_04.dualData hm ν k (Y t) Z
  suffices ∀ n : ℕ, (Z.e.symm (p.U.symm y)).val ∈ Sobolev.H B n by
    obtain ⟨v,hv⟩ := ((regularity M hm ℂ T d ν B).2.1 _).mp this
    have ev := (p.hk.2.2 v _).mp hv
    refine ⟨v,fun f z hz => ?_⟩
    have e := p.pair f v
    rw [ev,ContinuousLinearEquiv.apply_symm_apply,(p.hj.2.2 f _).mp hz] at e
    exact e
  intro n
  let r := min t (-(n : ℝ))
  have le : r ≤ t := min_le_left _ _
  obtain ⟨b,eb,liftY⟩ := (across hm ν X Y U L ha hl hf hi le).2
  obtain ⟨z,ez⟩ := liftY y hy
  obtain ⟨W⟩ := model_exists (d := d) hm B (-r)
  obtain ⟨q⟩ := C01_04.dualData hm ν k (Y r) W
  obtain ⟨I,_,ei⟩ := model_inclusion Z W (neg_le_neg le)
  have eq (w : W.V) : p.U (I w) = b.adjoint (q.U w) := by
    apply ext_inner_right ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left]
    refine congrFun (p.hj.2.1.equalizer
      ((continuous_const (y := p.U (I w))).inner continuous_id)
      ((continuous_const (y := q.U w)).inner b.continuous) ?_) x
    funext f
    refine congrFun (q.hk.2.1.equalizer
      ((p.U.continuous.comp I.continuous).inner (continuous_const (y := p.j f)))
      (q.U.continuous.inner (continuous_const (y := b (p.j f)))) ?_) w
    funext v
    have e1 : p.k v = I (q.k v) := (p.hk.2.2 v _).mp (by
      rw [ei]; exact (q.hk.2.2 v _).mpr rfl)
    have e2 : q.j f = b (p.j f) := (q.hj.2.2 f _).mp (by
      rw [eb]; exact (p.hj.2.2 f _).mpr rfl)
    change inner ℂ (p.U (I (q.k v))) (p.j f) = inner ℂ (q.U (q.k v)) (b (p.j f))
    rw [← e1,← e2,p.pair,q.pair]
  have e : p.U.symm y = I (q.U.symm z) := by
    apply p.U.injective
    rw [eq,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,ez]
  rw [e,ei]
  exact (Sobolev.Scale.inclusion B (show (n : ℝ) ≤ -r by
    have : r ≤ -(n : ℝ) := min_le_right _ _
    linarith)).1 (W.e.symm _).property
end

theorem limit : Spec.limit := by
  intro M hm D T d ν g h k m A B X Y P ρ σ hp hu inv U L ha hl
  obtain ⟨τ,hi⟩ := inv
  have ell := eventuallyElliptic hm ν A B (X 0) (Y 0) hp hu hi
  have hf (s) := atLevel hm ν (X s) (Y s) (by ring) hp hu hi (U s) (L s) (ha s) (hl s)
  have near (s) := (hl s).eventually (IndexGeometry.AN10.Fredholm.localConstancy _ (hf s))
  have eq (s t) : fredholmIndex (L s) (hf s) = fredholmIndex (L t) (hf t) := by
    obtain ⟨n,hen,⟨hs,es⟩,ht,et⟩ := (ell.and ((near s).and (near t))).exists
    obtain ⟨K,_,_,_,_,all⟩ := (C01_04.elliptic hm hen ν h k A B).2.2
    have same (r) (hr : IsFredholm (U r n)) :
        fredholmIndex (U r n) hr =
          (Module.finrank ℂ (LinearMap.ker (P n)) : ℤ) - Module.finrank ℂ K := by
      obtain ⟨Z⟩ := model_exists (d := d) hm B (-r)
      obtain ⟨_,_,_,_,V,_,_,_,_,hv,hf',_,_,_,e⟩ := all r (X r) (Y r) Z
      have ev := EllipticRegularity.uniqueExtension hm hv (ha r n)
      subst V
      exact e
    exact es.symm.trans ((same s hs).trans ((same t ht).symm.trans et))
  refine ⟨ell,fredholmIndex (L 0) (hf 0),fun s =>
    ⟨hf s,eq s 0,?_,?_,smoothDual hm ν X Y U L ha hl hf eq k⟩⟩
  · filter_upwards [near s] with n hn
    exact ⟨hn.choose,hn.choose_spec.trans (eq s 0)⟩
  · intro x hx
    apply ((regularity M hm ℂ D d ν A).2.1 _).mp
    intro n
    let t := max s ((n : ℝ)-m)
    have le : (n : ℝ) ≤ t+m := sub_le_iff_le_add.mp (le_max_right _ _)
    exact (Sobolev.Scale.inclusion A le).1
      ((across hm ν X Y U L ha hl hf eq (show s ≤ t from le_max_left _ _)).1 x hx)

private lemma continuousInverse {X : Type} [TopologicalSpace X] {n m : ℕ}
    (A : X → (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (B : X → (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (ha : ∀ i j, Continuous (fun x => A x (Pi.single j 1) i))
    (hl : ∀ x, (B x).comp (A x) = LinearMap.id)
    (hr : ∀ x, (A x).comp (B x) = LinearMap.id) :
    ∀ i j, Continuous (fun x => B x (Pi.single j 1) i) := by
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro x
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) :=
    { A x with
      invFun := B x
      left_inv := fun v => DFunLike.congr_fun (hl x) v
      right_inv := fun v => DFunLike.congr_fun (hr x) v }
  have en : n = m := by simpa using e.finrank_eq
  subst m
  let F := fun z => LinearMap.toMatrix' (A z)
  have cf : Continuous F := continuous_matrix ha
  have h (z) : LinearMap.toMatrix' (B z) * F z = 1 := by
    unfold F
    rw [← LinearMap.toMatrix'_comp,hl,LinearMap.toMatrix'_id]
  have u := (Matrix.isUnit_det_of_left_inverse (h x))
  have ci : ContinuousAt Ring.inverse (F x).det := NormedRing.inverse_continuousAt u.unit
  have c : ContinuousAt (fun z => (F z)⁻¹) x :=
    (continuousAt_matrix_inv (F x) ci).comp cf.continuousAt
  have eq : (fun z => (F z)⁻¹) = fun z => LinearMap.toMatrix' (B z) :=
    funext fun z => Matrix.inv_eq_left_inv (h z)
  rw [eq] at c
  exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp c)

/-- Pointwise invertibility of a continuous symbol supplies the continuous
inverse used in both the lift and the norm-limit theorem. -/
theorem inverseOfBijective (hc : OnSphere g σ)
    (hb : ∀ x (ξ : Cotangent M x), ξ (Geometry.sharp g x ξ) = 1 →
      Function.Bijective (σ x ξ)) : ∃ τ, Inverse g σ τ := by
  classical
  let τ : Symbol T D := fun x ξ => if h : ξ (Geometry.sharp g x ξ) = 1 then
    (LinearEquiv.ofBijective (σ x ξ) (hb x ξ h)).symm.toLinearMap else 0
  have hi (x) (ξ : Cotangent M x) (h : ξ (Geometry.sharp g x ξ) = 1) :
      (τ x ξ).comp (σ x ξ) = LinearMap.id ∧ (σ x ξ).comp (τ x ξ) = LinearMap.id := by
    let e := LinearEquiv.ofBijective (σ x ξ) (hb x ξ h)
    unfold τ
    rw [dite_eq_left h]
    exact ⟨LinearMap.ext e.symm_apply_apply,LinearMap.ext e.apply_symm_apply⟩
  refine ⟨τ,?_,hi⟩
  intro a i j
  let S : Set (M × (Fin M.dim → ℝ)) := {p | p.1 ∈ operatorPatch T D a ∧
    cov a p.1 p.2 (Geometry.sharp g p.1 (cov a p.1 p.2)) = 1}
  let u := fun p : S => D.coord a p.val.1
  let v := fun p : S => T.coord a p.val.1
  let ξ := fun p : S => cov a p.val.1 p.val.2
  let A := fun p : S => (v p).toLinearMap.comp
    ((σ _ (ξ p)).comp (u p).symm.toLinearMap)
  let B := fun p : S => (u p).toLinearMap.comp
    ((τ _ (ξ p)).comp (v p).symm.toLinearMap)
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine continuousInverse A B ?_ ?_ ?_ i j
  · intro i j
    apply continuousOn_iff_continuous_domRestrict.mp ((hc a i j).mono (show S ⊆ _ from ?_))
    rintro p ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    exact ⟨⟨⟨h1,h3⟩,h2⟩,h4⟩
  · intro p
    apply LinearMap.ext
    intro w
    simp only [A,B,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply (τ _ _) (σ _ _),(hi _ (ξ p) p.property.2).1]
    simp
  · intro p
    apply LinearMap.ext
    intro w
    simp only [A,B,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply (σ _ _) (τ _ _),(hi _ (ξ p) p.property.2).2]
    simp
end IndexGeometry.GEO12.LimitFredholm
