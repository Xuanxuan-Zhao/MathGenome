import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.IdealProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Full
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.IdealProduct
open MeasureTheory Covariance.Spec Filter
open scoped InnerProductSpace CStarAlgebra Topology
universe u v w z t
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
set_option maxHeartbeats 900000

theorem realize : Spec.realizeType.{u,v} := by
  intro A _ G _ _ _ _ _ α I hi
  let S : NonUnitalStarSubalgebra ℂ A := {
    carrier := I
    zero_mem' := I.toSubmodule.zero_mem
    add_mem' := fun hx hy => I.toSubmodule.add_mem hx hy
    smul_mem' := fun c _ hx => I.toSubmodule.smul_mem c hx
    mul_mem' := fun {_ _} _ hy => I.mul_mem_left _ _ hy
    star_mem' := fun hx => (C02.ideals_and_approximate_identities A I).1 _ hx }
  letI : IsClosed (S : Set A) := I.isClosed
  let F (s : G) (x : S) : S := ⟨α.val s x, hi s x x.property⟩
  have mul (s t : G) (x : S) : F (s*t) x = F s (F t x) := by
    apply Subtype.ext
    simp [F, map_mul]
  have one (x : S) : F 1 x = x := by
    apply Subtype.ext
    simp [F]
  let T (s : G) : S ≃⋆ₐ[ℂ] S := {
    toFun := F s
    invFun := F s⁻¹
    left_inv := fun x => by rw [← mul, inv_mul_cancel, one]
    right_inv := fun x => by rw [← mul, mul_inv_cancel, one]
    map_add' := fun x y => Subtype.ext (map_add (α.val s) (x : A) y)
    map_mul' := fun x y => Subtype.ext (map_mul (α.val s) (x : A) y)
    map_star' := fun x => Subtype.ext (map_star (α.val s) (x : A))
    map_smul' := fun c x => Subtype.ext (map_smul (α.val s) c (x : A)) }
  let R : G →* (S ≃⋆ₐ[ℂ] S) := {
    toFun := T
    map_one' := DFunLike.ext _ _ one
    map_mul' := fun s t => DFunLike.ext _ _ (mul s t) }
  exact ⟨S, inferInstance, ⟨R, fun x => (α.property x).subtype_mk _⟩, rfl, fun _ _ => rfl⟩

variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {S : NonUnitalStarSubalgebra ℂ A} [IsClosed (S : Set A)] {β : System S G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open private testBound from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RecoverPair

local notation "Op" => H →L[ℂ] H
private theorem op_ext {R : Star.Spec.Representation S H} (hd : Star.Spec.Nondegenerate S H R)
    {L M : Op} (h : ∀ (i : S) x, L (R i x) = M (R i x)) : L = M := by
  ext x
  refine closure_minimal ?_ (isClosed_eq L.continuous M.continuous) (hd x)
  exact (Submodule.span_le (p := LinearMap.eqLocus L.toLinearMap M.toLinearMap)).mpr
    (by rintro _ ⟨i,y,rfl⟩; exact h i y)

private theorem liftOp {R : Star.Spec.Representation S H} (hd : Star.Spec.Nondegenerate S H R)
    (a : A) (L : A → S → S) (hl : ∀ b i, (L b i : A) = b * i) :
    ∃ T : Op, ∀ i x, T (R i x) = R (L a i) x := by
  let W := ⨅ b : S, LinearMap.eqLocus
    ((R (star b)).toLinearMap.comp (LinearMap.snd ℂ H H))
    ((R (star (L (star a) b))).toLinearMap.comp (LinearMap.fst ℂ H H))
  let E := (LinearMap.fst ℂ H H).comp W.subtype
  let F := (LinearMap.snd ℂ H H).comp W.subtype
  have gen (i : S) (x : H) : (R i x,R (L a i) x) ∈ W := by
    apply (Submodule.mem_iInf _).mpr
    intro b
    have h : star b * L a i = star (L (star a) b) * i := by
      apply Subtype.ext
      change star (b : A) * (L a i : A) = star (L (star a) b : A) * i
      rw [hl,hl,star_mul,star_star,mul_assoc]
    exact DFunLike.congr_fun (show R (star b) * R (L a i) = R (star (L (star a) b)) * R i by
      rw [← map_mul,h,map_mul]) x
  have dense : DenseRange E := by
    apply hd.mono
    change _ ≤ E.range
    apply Submodule.span_le.mpr
    rintro _ ⟨i,x,rfl⟩
    exact ⟨⟨_,gen i x⟩,rfl⟩
  have bound (p : W) : ‖F p‖ ≤ ‖a‖ * ‖E p‖ := by
    apply testBound hd (norm_nonneg _)
    intro b
    have eq : R (star b) (F p) = R (star (L (star a) b)) (E p) :=
      (Submodule.mem_iInf _).mp p.property b
    rw [eq]
    refine ((R _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((C02.Homomorphisms.quotientAndControl.2.1 S (Op) R _).trans ?_) (norm_nonneg _))
    rw [norm_star]
    change ‖(L (star a) b : A)‖ ≤ ‖a‖ * ‖(b : A)‖
    rw [hl]
    exact (norm_mul_le _ _).trans (by rw [norm_star])
  exact ⟨F.extendOfNorm E, fun i x => LinearMap.extendOfNorm_eq (f := F) dense
    ⟨‖a‖,bound⟩ ⟨_,gen i x⟩⟩

private theorem intertwine (p : CovariantPair α H) (s : G) (a : A) (x : H) :
    p.val.2.val s (p.val.1 a x) = p.val.1 (α.val s a) (p.val.2.val s x) := by
  simpa using p.property.2 s a (p.val.2.val s x)

theorem extend : Spec.extendType.{u,v,w} := by
  intro A _ G _ _ _ _ _ α S _ β hi hb H _ _ _ p
  let R := p.val.1
  have hd : Star.Spec.Nondegenerate S H R := p.property.1
  let L (a : A) (i : S) : S := ⟨a * i,hi a i⟩
  choose T act using fun a => liftOp hd a L (fun _ _ => rfl)
  have right (a : A) (i : S) : R (star i) * T a = R (star (L (star a) i)) := by
    apply op_ext hd
    intro j x
    have he : star i * L a j = star (L (star a) i) * j := by
      apply Subtype.ext
      change star (i : A) * (a * j) = star (star a * (i : A)) * j
      rw [star_mul,star_star,mul_assoc]
    change R _ (T a (R j x)) = _
    rw [act]
    exact DFunLike.congr_fun (show R (star i) * R (L a j) = R (star (L (star a) i)) * R j by
      rw [← map_mul,he,map_mul]) x
  let π : Star.Spec.Representation A H := {
    toFun := T
    map_zero' := by
      apply op_ext hd
      intro i x
      rw [act, show L 0 i = 0 from Subtype.ext (zero_mul (i : A)),map_zero]
      rfl
    map_add' := by
      intro a b
      apply op_ext hd
      intro i x
      simp only [add_apply,act,
        show L (a+b) i = L a i + L b i from Subtype.ext (add_mul a b (i : A)),map_add]
    map_smul' := by
      intro c a
      apply op_ext hd
      intro i x
      simp only [smul_apply,act,
        show L (c • a) i = c • L a i from Subtype.ext (smul_mul_assoc c a (i : A)),map_smul]
      rfl
    map_mul' := by
      intro a b
      apply op_ext hd
      intro i x
      change T _ _ = T a (T b _)
      rw [act,act,act,show L (a*b) i = L a (L b i) from Subtype.ext (mul_assoc a b (i : A))]
    map_star' := by
      intro a
      apply op_ext hd
      intro i x
      have e := congrArg star (right a i)
      rw [star_mul,← map_star,star_star,← map_star,star_star] at e
      rw [act]
      exact DFunLike.congr_fun e.symm x }
  have res (i : S) : π i = R i := by
    apply op_ext hd
    intro j x
    exact (act i j x).trans (DFunLike.congr_fun (map_mul R i j) x)
  have nd : Star.Spec.Nondegenerate A H π := by
    apply hd.mono
    apply Submodule.span_mono
    rintro _ ⟨i,x,rfl⟩
    exact ⟨i,x,by rw [res]⟩
  have cov (s : G) (a : A) (x : H) :
      p.val.2.val s (π a ((p.val.2.val s).symm x)) = π (α.val s a) x := by
    let U : H →L[ℂ] H := p.val.2.val s
    have e : U * T a = T (α.val s a) * U := by
      apply op_ext hd
      intro i y
      change p.val.2.val s (T a (p.val.1 i y)) = T _ (p.val.2.val s (p.val.1 i y))
      have h : β.val s (L a i) = L (α.val s a) (β.val s i) := by
        apply Subtype.ext
        rw [hb]
        change α.val s (a * (i : A)) = α.val s a * (β.val s i : A)
        rw [map_mul,hb]
      unfold R at act
      rw [act,intertwine,intertwine,act,h]
    have h := DFunLike.congr_fun e ((p.val.2.val s).symm x)
    change p.val.2.val s (π a _) = π _ (p.val.2.val s ((p.val.2.val s).symm x)) at h
    simpa using h
  refine ⟨⟨(π,p.val.2),nd,cov⟩,rfl,res,C02.Homomorphisms.quotientAndControl.2.1 A
    (H →L[ℂ] H) π,?_⟩
  intro a i j hj x
  exact (act a i x).trans (by rw [show L a i = j from Subtype.ext hj.symm])

private abbrev essential (S : NonUnitalStarSubalgebra ℂ A) (p : CovariantPair α H) :=
  (Submodule.span ℂ {y : H | ∃ (i : S) (x : H), p.val.1 i x = y}).topologicalClosure

private theorem invariant (hb : ∀ s (i : S), (β.val s i : A) = α.val s i)
    (p : CovariantPair α H) (s : G) (x : H) (hx : x ∈ essential S p) :
    p.val.2.val s x ∈ essential S p := by
  let K := essential S p
  refine closure_minimal ?_ (K_closed.preimage (p.val.2.val s).continuous) hx
  change _ ≤ K.comap (p.val.2.val s).toLinearEquiv.toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨i,y,rfl⟩
  change p.val.2.val s (p.val.1 i y) ∈ K
  rw [intertwine,← hb]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_,_,rfl⟩)
where
  K_closed : IsClosed (essential S p : Set H) := Submodule.isClosed_topologicalClosure _

private theorem annihilate (p : CovariantPair α H) (x : H) (hx : x ∈ (essential S p)ᗮ)
    (i : S) : p.val.1 i x = 0 := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  exact hx _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨star i,y,rfl⟩))

theorem restrict : Spec.restrictType.{u,v,w} := by
  intro A _ G _ _ _ _ _ α S _ β hb H _ _ _ p
  let K := essential S p
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let P (i : S) : K →L[ℂ] K :=
    ((p.val.1 i).comp K.subtypeL).codRestrict K fun x =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,x,rfl⟩)
  have hp (i : S) (x : K) : (P i x : H) = p.val.1 i x := rfl
  let R : Star.Spec.Representation S K := {
    toFun := P
    map_zero' := by ext x; simp [hp]
    map_add' := by intros; ext x; simp [hp]
    map_mul' := by intros; ext x; simp [hp]
    map_smul' := by intros; ext x; simp [hp]
    map_star' := by
      intro i
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
      change ⟪p.val.1 (star (i : A)) x,(y : H)⟫_ℂ = ⟪(x : H),p.val.1 i y⟫_ℂ
      rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] }
  have nd : Star.Spec.Nondegenerate S K R := by
    let D := Submodule.span ℂ {y : K | ∃ (i : S) (x : K), R i x = y}
    have hle : Submodule.span ℂ {y : H | ∃ (i : S) (x : H), p.val.1 i x = y} ≤
        D.comap K.orthogonalProjectionOnto.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,x,rfl⟩
      have he := annihilate p _ (Submodule.sub_starProjection_mem_orthogonal (K := K) x) i
      rw [map_sub,sub_eq_zero] at he
      rw [he]
      change K.orthogonalProjectionOnto ((R i (K.orthogonalProjectionOnto x) : K) : H) ∈ D
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      exact Submodule.subset_span ⟨_,_,rfl⟩
    intro x
    have h : K.orthogonalProjectionOnto x ∈ closure (D : Set K) :=
      closure_minimal (t := K.orthogonalProjectionOnto ⁻¹' closure (D : Set K)) (fun _ hy => subset_closure (hle hy))
        (isClosed_closure.preimage K.orthogonalProjectionOnto.continuous) x.property
    rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h
  let V (s : G) : K →ₗᵢ[ℂ] K := {
    toLinearMap := ((p.val.2.val s).toLinearEquiv.toLinearMap.comp K.subtype).codRestrict K
      (fun x => invariant hb p s _ x.property)
    norm_map' := fun x => (p.val.2.val s).norm_map (x : H) }
  have mul (s t : G) (x : K) : V (s*t) x = V s (V t x) := by
    apply Subtype.ext
    change p.val.2.val (s*t) x = p.val.2.val s (p.val.2.val t x)
    rw [map_mul]; rfl
  have one (x : K) : V 1 x = x := by
    apply Subtype.ext
    change p.val.2.val 1 x = (x : H)
    rw [map_one]; rfl
  let U : Haar.Spec.UnitaryRep G K := {
    toFun := fun s => LinearIsometryEquiv.ofSurjective (V s)
      (fun x => ⟨V s⁻¹ x,by rw [← mul,mul_inv_cancel,one]⟩)
    map_one' := LinearIsometryEquiv.ext one
    map_mul' := fun s t => LinearIsometryEquiv.ext (mul s t) }
  have hu (s : G) (x : K) : (U s x : H) = p.val.2.val s x := rfl
  have hc : Haar.Spec.StronglyContinuous U := fun x =>
    (p.val.2.property (x : H)).subtype_mk _
  refine ⟨⟨(R,⟨U,hc⟩),nd,?_⟩,hp,hu⟩
  intro s i x
  apply Subtype.ext
  change (U s (P i ((U s).symm x)) : H) = (P _ x : H)
  rw [hu,hp,hp,intertwine,← hu,LinearIsometryEquiv.apply_symm_apply,hb]

variable {B : Type z} [NonUnitalCStarAlgebra B] {C : Type t} [NonUnitalCStarAlgebra C]
    {μ : Measure G} {hμ : Haar.Spec.LeftHaar μ}
    {j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B}
    {k : CompactlySupportedContinuousMap G S →ₗ[ℂ] C}

private theorem repContract (T : Star.Spec.Representation B H) (b : B) : ‖T b‖ ≤ ‖b‖ :=
  C02.Homomorphisms.quotientAndControl.2.1 B (H →L[ℂ] H) T b

private theorem repBound (T : Star.Spec.Representation B H) (b : B) (x : H) {r : ℝ}
    (h : ‖x‖ ≤ r) : ‖T b x‖ ≤ ‖b‖ * r :=
  ((T b).le_opNorm x).trans (mul_le_mul (repContract T b) h (norm_nonneg _) (norm_nonneg _))

private theorem norm_eq
    (hi : ∀ a : A, ∀ i : S, a * (i : A) ∈ S)
    (hb : ∀ s (i : S), (β.val s i : A) = α.val s i)
    (hj : FullNorm.Spec.IsFull α μ hμ j) (hk : FullNorm.Spec.IsFull β μ hμ k)
    (f : CompactlySupportedContinuousMap G S) (g : CompactlySupportedContinuousMap G A)
    (hg : ∀ s, g s = (f s : A)) : ‖j g‖ = ‖k f‖ := by
  apply le_antisymm
  · obtain ⟨H,n,d,c,R,p,hr,_,he,_⟩ :=
      (D02.Full.universal.{u,v,0,z}.2.2 μ hμ j hj).2
    let K := essential S p
    letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    obtain ⟨q,hq,hu⟩ := restrict α S β hb p
    obtain ⟨T,⟨_,ht,_⟩,_⟩ := FullNorm.extension μ hμ k hk q
    have hnorm : ‖R (j g)‖ = ‖j g‖ := by simpa using hr.dist_eq (j g) 0
    rw [← hnorm]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let y := K.orthogonalProjectionOnto x
    have e : R (j g) x = K.subtypeₗᵢ (T (k f) y) := by
      rw [he.1,ht]
      unfold integrated
      rw [← LinearIsometry.integral_comp_comm]
      apply integral_congr_ae
      filter_upwards with s
      change p.val.1 (g s) (p.val.2.val s x) = (q.val.1 (f s) (q.val.2.val s y) : H)
      rw [hq,hu,hg]
      obtain ⟨i,hi'⟩ := (β.val s).surjective (f s)
      change β.val s i = f s at hi'
      rw [← hi',hb,← intertwine,← intertwine]
      have h := annihilate p _ (Submodule.sub_starProjection_mem_orthogonal (K := K) x) i
      rw [map_sub,sub_eq_zero] at h
      exact congrArg (p.val.2.val s) h
    rw [e,LinearIsometry.norm_map]
    exact repBound T (k f) y (K.norm_orthogonalProjectionOnto_apply_le x)
  · obtain ⟨H,n,d,c,R,p,hr,_,he,_⟩ :=
      (D02.Full.universal.{u,v,0,t}.2.2 μ hμ k hk).2
    obtain ⟨q,hu,hq,_⟩ := extend α S β hi hb p
    obtain ⟨T,⟨_,ht,_⟩,_⟩ := FullNorm.extension μ hμ j hj q
    have e : R (k f) = T (j g) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [he.1,ht]
      unfold integrated
      apply integral_congr_ae
      filter_upwards with s
      rw [hg,hq,hu]
    have hnorm : ‖R (k f)‖ = ‖k f‖ := by simpa using hr.dist_eq (k f) 0
    rw [← hnorm,e]
    exact repContract T (j g)

local notation "D" => CompactlySupportedContinuousMap G A
local notation "E" => CompactlySupportedContinuousMap G S

private def embed : S →ₗᵢ[ℂ] A where
  toFun i := i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private def push : E →ₗ[ℂ] D where
  toFun f := ⟨⟨fun s => (f s : A),continuous_subtype_val.comp f.continuous⟩,
    f.hasCompactSupport.comp_left (g := fun i : S => (i : A)) rfl⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ => rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ => rfl

private theorem push_mul
    (hb : ∀ s (i : S), (β.val s i : A) = α.val s i)
    (hj : FullNorm.Spec.IsFull α μ hμ j) (f g h : E)
    (hh : ⇑h = Twist.Spec.convolution β μ f g) :
    j (push h) = j (push f) * j (push g) := by
  apply hj.2.2.1
  funext s
  change embed (h s) = _
  rw [hh]
  unfold Twist.Spec.convolution
  rw [← LinearIsometry.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards with r
  change (f r : A) * (β.val r (g (r⁻¹ * s)) : A) =
    (f r : A) * α.val r (g (r⁻¹ * s))
  rw [hb]

private theorem push_star
    (hb : ∀ s (i : S), (β.val s i : A) = α.val s i)
    (hj : FullNorm.Spec.IsFull α μ hμ j) (f h : E)
    (hh : ⇑h = Twist.Spec.involution β μ f) :
    j (push h) = star (j (push f)) := by
  apply hj.2.2.2.1
  funext s
  change (h s : A) = _
  rw [hh]
  unfold Twist.Spec.involution
  change (Haar.Spec.delta μ s)⁻¹ • (β.val s (star (f s⁻¹)) : A) = _
  rw [hb]
  rfl

private theorem mixed
    (hi : ∀ a : A, ∀ i : S, a * (i : A) ∈ S)
    (hb : ∀ s (i : S), (β.val s i : A) = α.val s i)
    (hj : FullNorm.Spec.IsFull α μ hμ j) (g : D) (f : E) :
    ∃ h : E, j (push h) = j g * j (push f) := by
  obtain ⟨l,hl⟩ := (Twist.closed α μ hμ g (push f)).1
  have mem (s : G) : l s ∈ S := by
    let F (r : G) : S := ⟨g r * (β.val r (f (r⁻¹*s)) : A),hi _ _⟩
    have e : l s = embed (∫ r, F r ∂μ) := by
      rw [hl,← LinearIsometry.integral_comp_comm]
      unfold Twist.Spec.convolution
      apply integral_congr_ae
      filter_upwards with r
      change g r * α.val r (f (r⁻¹*s)) = g r * (β.val r (f (r⁻¹*s)) : A)
      rw [hb]
    rw [e]
    exact (∫ r, F r ∂μ).property
  let h : E := ⟨⟨fun s => ⟨l s,mem s⟩,l.continuous.subtype_mk _⟩,by
    apply HasCompactSupport.intro l.hasCompactSupport
    intro s hs
    apply Subtype.ext
    change l s = 0
    exact image_eq_zero_of_notMem_tsupport hs⟩
  exact ⟨h,hj.2.2.1 g (push f) (push h) hl⟩

private theorem imageIdeal
    (hi : ∀ a : A, ∀ i : S, a * (i : A) ∈ S)
    (hb : ∀ s (i : S), (β.val s i : A) = α.val s i)
    (hj : FullNorm.Spec.IsFull α μ hμ j) (hk : FullNorm.Spec.IsFull β μ hμ k)
    (φ : C →⋆ₙₐ[ℂ] B) (his : Isometry φ) (he : ∀ f, φ (k f) = j (push f)) :
    ∃ J : Star.Spec.ClosedTwoSidedIdeal B, (J : Set B) = Set.range φ := by
  have hc : IsClosed (Set.range φ) := his.isClosedEmbedding.isClosed_range
  have left (b : B) (c : C) : b * φ c ∈ Set.range φ := by
    induction b using hj.2.1.induction_on
    · exact hc.preimage (continuous_id.mul continuous_const)
    rename_i g
    induction c using hk.2.1.induction_on
    · exact hc.preimage (continuous_const.mul his.continuous)
    rename_i f
    obtain ⟨h,hh⟩ := mixed hi hb hj g f
    exact ⟨k h,by rw [he,he,hh]⟩
  let F : C →ₗ[ℂ] B := {
    toFun := φ
    map_add' := map_add φ
    map_smul' := map_smul φ }
  refine ⟨⟨F.range,hc,?_,?_⟩,rfl⟩
  · rintro b _ ⟨c,rfl⟩
    exact left b c
  · rintro _ b ⟨c,rfl⟩
    obtain ⟨x,hx⟩ := left (star b) (star c)
    refine ⟨star x,?_⟩
    change φ (star x) = φ c * b
    rw [map_star,hx,map_star,star_mul,star_star,star_star]

theorem inclusion : Spec.inclusionType.{u,v,z,t} := by
  intro A _ G _ _ _ _ _ α S _ β hi hb μ hμ B _ C _ j k hj hk
  let F := j.comp (push (S := S))
  have hn (f) : ‖F f‖ = ‖k f‖ := norm_eq hi hb hj hk f (push f) (fun _ => rfl)
  let L := F.extendOfIsometry hk.2.1 hn
  have he (f) : L (k f) = j (push f) := F.extendOfIsometry_eq hk.2.1 hn f
  have hm (x y : C) : L (x*y) = L x * L y := by
    induction x,y using hk.2.1.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    rename_i f g
    obtain ⟨h,hh⟩ := (Twist.closed β μ hμ f g).1
    rw [← hk.2.2.1 f g h hh,he,he,he]
    exact push_mul hb hj f g h hh
  have hs (x : C) : L (star x) = star (L x) := by
    induction x using hk.2.1.induction_on
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    rename_i f
    obtain ⟨h,hh⟩ := (Twist.closed β μ hμ f f).2
    rw [← hk.2.2.2.1 f h hh,he,he]
    exact push_star hb hj f h hh
  let φ : C →⋆ₙₐ[ℂ] B := {
    toFun := L
    map_zero' := map_zero L
    map_add' := map_add L
    map_smul' := map_smul L
    map_mul' := hm
    map_star' := hs }
  refine ⟨φ,L.isometry,?_,imageIdeal hi hb hj hk φ L.isometry he⟩
  intro f g hg
  exact (he f).trans (congrArg j (DFunLike.ext _ _ fun s => (hg s).symm))

end IndexGeometry.AN10.IdealProduct
