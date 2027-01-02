import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FullNorm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Regular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Completion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StrongUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Translations
import Mathlib.Analysis.Normed.Module.Shrink

noncomputable section
namespace IndexGeometry.AN10.FullNorm
open MeasureTheory Covariance.Spec Spec
open scoped InnerProductSpace CStarAlgebra Topology
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
set_option maxHeartbeats 350000

variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ) (p : CovariantPair α H)

local notation "D" => CompactlySupportedContinuousMap G A

private theorem restrictPair (e : K →ₗᵢ[ℂ] H)
    (ha : ∀ a x, p.val.1 a (e x) ∈ e.toLinearMap.range)
    (ht : ∀ t x, p.val.2.val t (e x) ∈ e.toLinearMap.range) :
    ∃ q : CovariantPair α K, (∀ a x, e (q.val.1 a x) = p.val.1 a (e x)) ∧
      ∀ t x, e (q.val.2.val t x) = p.val.2.val t (e x) := by
  let L := e.toContinuousLinearMap
  let r := e.equivRange.symm.toLinearIsometry.toContinuousLinearMap
  let P (a : A) := r.comp (((p.val.1 a).comp L).codRestrict _ (ha a))
  have hp (a : A) (x : K) : e (P a x) = p.val.1 a (e x) :=
    congrArg Subtype.val (e.equivRange.apply_symm_apply ⟨_,ha a x⟩)
  let ρ : Star.Spec.Representation A K := {
    toFun := P
    map_zero' := by ext x; apply e.injective; simp [hp]
    map_add' := by intros; ext x; apply e.injective; simp [hp]
    map_smul' := by intros; ext x; apply e.injective; simp [hp]
    map_mul' := by intros; ext x; apply e.injective; simp [hp]
    map_star' := by
      intro a
      ext x
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← e.inner_map_map (P _ _) _, ← e.inner_map_map x _, hp, hp, map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] }
  let U (t : G) : K →ₗᵢ[ℂ] K := {
    toLinearMap := (r.comp (((p.val.2.val t).toLinearIsometry.toContinuousLinearMap.comp L
      ).codRestrict _ (ht t))).toLinearMap
    norm_map' := by
      intro x
      change ‖e.equivRange.symm ⟨_,ht t x⟩‖ = _
      rw [LinearIsometryEquiv.norm_map, ← Submodule.norm_coe]
      exact ((p.val.2.val t).norm_map _).trans (e.norm_map x) }
  have hu (t : G) (x : K) : e (U t x) = p.val.2.val t (e x) :=
    congrArg Subtype.val (e.equivRange.apply_symm_apply ⟨_,ht t x⟩)
  have mul (s t : G) (x : K) : U (s*t) x = U s (U t x) := by
    apply e.injective
    rw [hu, hu, hu, map_mul]
    rfl
  have one (x : K) : U 1 x = x := by
    apply e.injective
    rw [hu, map_one]
    rfl
  let V : Haar.Spec.UnitaryRep G K := {
    toFun := fun t => LinearIsometryEquiv.ofSurjective (U t)
      (fun x => ⟨U t⁻¹ x, by rw [← mul, mul_inv_cancel, one]⟩)
    map_one' := LinearIsometryEquiv.ext one
    map_mul' := fun s t => LinearIsometryEquiv.ext (mul s t) }
  have hv (t : G) (x : K) : e (V t x) = p.val.2.val t (e x) := hu t x
  have hc : Haar.Spec.StronglyContinuous V := by
    intro x
    apply e.isometry.isEmbedding.isInducing.continuous_iff.mpr
    simpa only [Function.comp_def, hv] using p.val.2.property (e x)
  refine ⟨⟨(ρ,⟨V,hc⟩), ?_, ?_⟩, hp, hv⟩
  · let I : Star.Spec.ClosedTwoSidedIdeal A :=
      ⟨⊤,isClosed_univ,⟨fun _ _ _ => trivial,fun _ _ _ => trivial⟩⟩
    obtain ⟨ι,o,n,d,b,hb⟩ := (C02.ideals_and_approximate_identities A I).2
    intro x
    have h : Filter.Tendsto (fun i => P (b i) x) Filter.atTop (𝓝 x) := by
      apply e.isometry.isEmbedding.isInducing.tendsto_nhds_iff.mpr
      simp only [Function.comp_def, hp]
      exact StrongUnit.strongConvergence A H p.val.1 p.property.1 ι b hb (e x)
    exact mem_closure_of_tendsto h (Filter.Eventually.of_forall fun i =>
      Submodule.subset_span ⟨b i,x,rfl⟩)
  · intro t a x
    change V t (P a ((V t).symm x)) = P _ x
    apply e.injective
    have h : e ((V t).symm x) = (p.val.2.val t).symm (e x) := by
      apply (p.val.2.val t).injective
      rw [← hv, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hv, hp, hp, h, p.property.2]

-- Inner products against a total family distinguish points of its closed span.
-- Shrink via these coordinates, transporting the Hilbert structure isometrically.
private theorem smallSpan {I : Type z} (b : I → H) :
    ∃ (K : Type z) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (e : K →ₗᵢ[ℂ] H),
      e.toLinearMap.range = (Submodule.span ℂ (Set.range b)).topologicalClosure ∧
      ∃ d : I → K, Dense (Submodule.span ℂ (Set.range d) : Set K) := by
  let M := (Submodule.span ℂ (Set.range b)).topologicalClosure
  let : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let coord (x : M) (i : I) := ⟪b i, (x : H)⟫_ℂ
  have hi : Function.Injective coord := by
    intro x y h
    have he (v : M) : ⟪(v : H), (x : H)⟫_ℂ = ⟪(v : H), (y : H)⟫_ℂ := by
      refine closure_minimal (s := (Submodule.span ℂ (Set.range b) : Set H))
        (t := {w : H | ⟪w,(x : H)⟫_ℂ = ⟪w,(y : H)⟫_ℂ}) ?_
        (isClosed_eq (by fun_prop) (by fun_prop)) v.property
      intro w hw
      change ⟪w,(x : H)⟫_ℂ = ⟪w,(y : H)⟫_ℂ
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨i,rfl⟩ := hw; exact congrFun h i
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
      | smul c a _ ha => rw [inner_smul_left, inner_smul_left, ha]
    exact ext_inner_left ℂ he
  let : Small.{z} M := small_of_injective hi
  let K := Shrink.{z} M
  let l : K ≃ₗ[ℂ] M := AddEquiv.linearEquiv ℂ (Shrink.addEquiv (α := M))
  let : InnerProductSpace ℂ K := InnerProductSpace.induced l
  let r := l.isometryOfInner (fun _ _ => rfl)
  let : CompleteSpace K := r.toIsometryEquiv.completeSpace_iff.mpr inferInstance
  let e := M.subtypeₗᵢ.comp r.toLinearIsometry
  have hr : e.toLinearMap.range = M := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (r y).property
    · intro hx
      exact ⟨r.symm ⟨x,hx⟩, congrArg Subtype.val (r.apply_symm_apply ⟨x,hx⟩)⟩
  refine ⟨K,inferInstance,inferInstance,inferInstance,e,hr,?_⟩
  have hb (i : I) : b i ∈ e.toLinearMap.range := by
    rw [hr]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
  choose d hd using hb
  refine ⟨d,fun x => ?_⟩
  rw [e.isometry.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  change e x ∈ closure (Submodule.map e.toLinearMap (Submodule.span ℂ (Set.range d)) : Set H)
  rw [Submodule.map_span, ← Set.range_comp, show e.toLinearMap ∘ d = b from funext hd]
  exact (r x).property

theorem reduction : Spec.reduction.{u,v,w} := by
  intro A _ G _ _ _ _ _ α H _ _ _ μ hμ p x
  let op : A ⊕ G → H →L[ℂ] H := Sum.elim p.val.1
    (fun t => (p.val.2.val t).toLinearIsometry.toContinuousLinearMap)
  let b (l : List (A ⊕ G)) := l.foldr (fun a => op a) x
  obtain ⟨K,n,i,c,e,hr,ht⟩ := smallSpan b
  have inv (a : A ⊕ G) (y : K) : op a (e y) ∈ e.toLinearMap.range := by
    have hy : e y ∈ e.toLinearMap.range := ⟨y,rfl⟩
    rw [hr] at hy ⊢
    have h : Submodule.map (op a).toLinearMap (Submodule.span ℂ (Set.range b)) ≤
        Submodule.span ℂ (Set.range b) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_,⟨l,rfl⟩,rfl⟩
      exact ⟨a::l,rfl⟩
    exact Submodule.topologicalClosure_mono h
      (Submodule.topologicalClosure_map (op a) _ ⟨e y,hy,rfl⟩)
  obtain ⟨q,ha,hu⟩ := restrictPair p e (fun a => inv (.inl a)) (fun t => inv (.inr t))
  obtain ⟨T,hT,_⟩ := Twist.integratedRep μ hμ q
  have hx : x ∈ e.toLinearMap.range := by
    rw [hr]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨[],rfl⟩)
  obtain ⟨y,hy⟩ := hx
  change e y = x at hy
  refine ⟨{H := K, total := ht, pair := q, T := T, eval := hT}, y,
    (e.norm_map y).symm.trans (congrArg norm hy), fun f => ?_⟩
  change ‖T f y‖ = _
  rw [← e.norm_map, hT]
  unfold integrated
  rw [← show ⇑e.toContinuousLinearMap = ⇑e from rfl,
    ← e.toContinuousLinearMap.integral_comp_comm (Covariance.integrable μ hμ q f y)]
  simp only [LinearIsometry.coe_toContinuousLinearMap, ha, hu, hy]

private theorem separating (α : System A G) :
    Nonempty (Model α μ hμ) ∧
    ∀ f g : D, (∀ i : Model α μ hμ, i.T f = i.T g) → f = g := by
  obtain ⟨H,n,i,c,_,_,ρ,_,_,hi,hn⟩ := C03.Faithful.faithfulSum A
  obtain ⟨q,_,_,hq⟩ := RegularPair.regular α μ hμ ρ hn
  obtain ⟨m,_⟩ := reduction μ hμ q 0
  refine ⟨⟨m⟩, fun f g h => (hq hi.injective).2 ?_⟩
  funext x
  obtain ⟨k,y,_,he⟩ := reduction μ hμ q x
  obtain ⟨T,hT,_⟩ := Twist.integratedRep μ hμ q
  have hz := he (f - g)
  rw [map_sub, h, sub_self, zero_apply, norm_zero, ← hT, map_sub,
    sub_apply] at hz
  rw [← hT, ← hT]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz.symm)

-- Build this generically to avoid inheriting pointwise multiplication on C_c.
private abbrev twistedRing {V : Type*} [AddCommGroup V] (m : V → V → V)
    (ha : ∀ x y z, m (m x y) z = m x (m y z))
    (hr : ∀ x y z, m (x+y) z = m x z + m y z)
    (hl : ∀ x y z, m x (y+z) = m x y + m x z) : NonUnitalRing V where
  mul := m
  mul_assoc := ha
  left_distrib := hl
  right_distrib := hr
  zero_mul := by
    intro f
    have h := hr 0 0 f
    rw [zero_add] at h
    exact add_left_cancel ((add_zero _).trans h).symm
  mul_zero := by
    intro f
    have h := hl f 0 0
    rw [zero_add] at h
    exact add_left_cancel ((add_zero _).trans h).symm

theorem construction : Spec.construction.{u,v} := by
  intro A _ G _ _ _ _ _ α μ hμ
  let SpaceD := CompactlySupportedContinuousMap G A
  obtain ⟨hn,hsep⟩ := separating μ hμ α
  obtain ⟨m,s,hm,hs,assoc,addm,madd,sm,ms,ss,st,sa,sc⟩ := D02.Regular.algebra α μ hμ
  let ringD : NonUnitalRing SpaceD := twistedRing m assoc addm madd
  let : NonUnitalNonAssocSemiring SpaceD := ringD.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring
  let : SMul SpaceD SpaceD := ⟨m⟩
  let : Mul SpaceD := ⟨m⟩
  let : Star SpaceD := ⟨s⟩
  let : StarRing SpaceD := { star := s, star_involutive := ss, star_mul := st, star_add := sa }
  let : IsScalarTower ℂ SpaceD SpaceD := ⟨sm⟩
  let : SMulCommClass ℂ SpaceD SpaceD := ⟨fun c f g => (ms c f g).symm⟩
  let : StarModule ℂ SpaceD := ⟨sc⟩
  let I := Model α μ hμ
  let E (k : I) := k.H →L[ℂ] k.H
  have laws (k : I) : (∀ f g, k.T (m f g) = k.T f * k.T g) ∧
      (∀ f, k.T (s f) = star (k.T f)) ∧ ∀ f, ‖k.T f‖ ≤ ∫ t, ‖f t‖ ∂μ := by
    obtain ⟨T,hT,h1,h2,h3⟩ := Twist.integratedRep μ hμ k.pair
    have he : k.T = T := by ext f x; rw [k.eval,hT]
    rw [he]
    exact ⟨fun f g => h1 f g _ (hm f g),fun f => h2 f _ (hs f),h3⟩
  let ρ (k : I) : SpaceD →⋆ₙₐ[ℂ] E k := {
    toFun := k.T
    map_zero' := map_zero k.T
    map_add' := map_add k.T
    map_smul' := map_smul k.T
    map_mul' := (laws k).1
    map_star' := (laws k).2.1 }
  have ub (f : SpaceD) : (∫ t, ‖f t‖ ∂μ) ∈ upperBounds (Set.range fun k => ‖ρ k f‖) := by
    rintro _ ⟨k,rfl⟩
    exact (laws k).2.2 f
  have hb (f : SpaceD) : BddAbove (Set.range fun k => ‖ρ k f‖) := ⟨_,ub f⟩
  obtain ⟨B,b,j,hj,hd,hnorm,_⟩ := Completion.construction SpaceD I E ρ hb hsep
  let J : SpaceD →ₗ[ℂ] B := { toFun := j, map_add' := map_add j, map_smul' := map_smul j }
  have lub (f : SpaceD) : IsLUB (Set.range fun k => ‖ρ k f‖) ‖j f‖ := by
    rw [hnorm]
    exact isLUB_ciSup (hb f)
  refine ⟨B,b,J,hj,hd,?_,?_,lub,fun f => (lub f).2 (ub f)⟩
  · intro f g k h
    have eq : k = m f g := DFunLike.coe_injective (h.trans (hm f g).symm)
    subst k
    exact map_mul j f g
  · intro f k h
    have eq : k = s f := DFunLike.coe_injective (h.trans (hs f).symm)
    subst k
    exact map_star j f

private theorem leftCoeff (a : A) (f : D) :
    ∃ k : D, (∀ s, k s = a * f s) ∧
      ∀ x, p.val.1 a (integrated μ hμ p f x) = integrated μ hμ p k x := by
  let k : D := ⟨⟨fun s => a * f s, continuous_const.mul f.continuous⟩,
    f.hasCompactSupport.mul_left (f := fun _ => a)⟩
  refine ⟨k,fun _ => rfl, fun x => ?_⟩
  unfold integrated
  rw [← (p.val.1 a).integral_comp_comm (Covariance.integrable μ hμ p f x)]
  apply integral_congr_ae
  filter_upwards with s
  rw [show k s = a * f s from rfl, map_mul]
  rfl

private theorem leftGroup (t : G) (f : D) :
    ∃ k : D, (∀ s, k s = α.val t (f (t⁻¹ * s))) ∧
      ∀ x, p.val.2.val t (integrated μ hμ p f x) = integrated μ hμ p k x := by
  have hc : HasCompactSupport (fun s => α.val t (f (t⁻¹ * s))) := by
    apply HasCompactSupport.intro (f.hasCompactSupport.image (continuous_const_mul t))
    intro s hs
    have hz : f (t⁻¹ * s) = 0 := by
      by_contra hn
      exact hs ⟨_,subset_tsupport f hn,mul_inv_cancel_left t s⟩
    rw [hz,map_zero]
  let k : D := ⟨⟨_, (map_continuous (α.val t)).comp
    (f.continuous.comp (continuous_const_mul t⁻¹))⟩,hc⟩
  refine ⟨k,fun _ => rfl, fun x => ?_⟩
  let L := (p.val.2.val t).toLinearIsometry.toContinuousLinearMap
  refine (L.integral_comp_comm (Covariance.integrable μ hμ p f x)).symm.trans ?_
  refine Eq.trans ?_ ((HaarIntegration.changes μ hμ
    (fun s => p.val.1 (k s) (p.val.2.val s x))).1 t)
  apply integral_congr_ae
  filter_upwards with s
  rw [show k (t*s) = α.val t (f (t⁻¹ * (t*s))) from rfl, inv_mul_cancel_left, map_mul]
  change _ = p.val.1 _ (p.val.2.val t (p.val.2.val s x))
  rw [← p.property.2, LinearIsometryEquiv.symm_apply_apply]
  rfl

-- A normalized cutoff on a small orbit neighborhood approximates a coefficient vector.
private theorem approx (a : A) (x : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : D, dist (p.val.1 a x) (integrated μ hμ p f x) < ε := by
  let y := p.val.1 a x
  let F (t : G) := p.val.1 a (p.val.2.val t x)
  have hc : Continuous F := (p.val.1 a).continuous.comp (p.val.2.property x)
  have h1 : F 1 = y := by unfold F; rw [map_one]; rfl
  let V := F ⁻¹' Metric.ball y (ε/2)
  have hv : V ∈ 𝓝 (1 : G) := hc.continuousAt.preimage_mem_nhds
    (by rw [h1]; exact Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨u,hu⟩ := Translations.cutoffs μ hμ
  let W := OrderDual.toDual (⟨V,hv⟩ : {V : Set G // V ∈ 𝓝 (1 : G)})
  let g := u W
  obtain ⟨hs,hpos,hi⟩ := hu W
  have hg := (HaarIntegration.vectorIntegral.{v,0,0} μ hμ g g.continuous g.hasCompactSupport).1
  have hnorm : (∫ t, ‖g t‖ ∂μ) = 1 := by
    have he (t : G) : ‖g t‖ = RCLike.re (g t) := by
      obtain ⟨r,hr,he⟩ := hpos t
      change ‖u W t‖ = (u W t).re
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.ofReal_re]
    simp only [he, integral_re hg, g, hi, RCLike.one_re]
  let f : D := ⟨⟨fun t => g t • a, g.continuous.smul continuous_const⟩,
    g.hasCompactSupport.smul_right (f' := fun _ => a)⟩
  refine ⟨f, ?_⟩
  rw [dist_comm,dist_eq_norm]
  have hy : (∫ t, g t • y ∂μ) = y := by rw [integral_smul_const, show (∫ t,g t ∂μ) = 1 from hi,one_smul]
  change ‖(∫ t, p.val.1 (f t) (p.val.2.val t x) ∂μ) - y‖ < ε
  conv_lhs => arg 1; rhs; rw [← hy]
  rw [← integral_sub (Covariance.integrable μ hμ p f x) (hg.smul_const y)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hg.norm.mul_const (ε/2)) ?_) ?_
  · filter_upwards with t
    rw [show f t = g t • a from rfl, map_smul, smul_apply, ← smul_sub, norm_smul]
    by_cases ht : g t = 0
    · simp [ht]
    have h : dist (F t) y < ε/2 := hs (subset_tsupport g ht)
    rw [dist_eq_norm] at h
    exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
  · rw [integral_mul_const, hnorm, one_mul]
    exact half_lt_self hε

private theorem denseRep {B : Type z} [NonUnitalCStarAlgebra B]
    (j : D →ₗ[ℂ] B) (R : Star.Spec.Representation B H)
    (he : ∀ f x, R (j f) x = integrated μ hμ p f x) :
    Star.Spec.Nondegenerate B H R := by
  let S := Submodule.span ℂ {y : H | ∃ (b : B) (x : H), R b x = y}
  have hle : Submodule.span ℂ {y : H | ∃ (a : A) (x : H), p.val.1 a x = y} ≤
      S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,x,rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨f,hf⟩ := approx μ hμ p a x ε hε
    exact ⟨_,Submodule.subset_span ⟨j f,x,he f x⟩,hf⟩
  intro y
  exact Submodule.topologicalClosure_minimal _ hle S.isClosed_topologicalClosure
    (show y ∈ closure _ from p.property.1 y)

theorem extension : Spec.extension.{u,v,w,z} := by
  intro A _ G _ _ _ _ _ α μ hμ B _ j hj H _ _ _ p
  let SpaceD := CompactlySupportedContinuousMap G A
  obtain ⟨_,hd,hjm,hjs,lub,_⟩ := hj
  obtain ⟨T,hT,hTm,hTs,_⟩ := Twist.integratedRep μ hμ p
  have bound (f : SpaceD) : ‖T f‖ ≤ ‖j f‖ := by
    apply (T f).opNorm_le_bound (norm_nonneg _)
    intro x
    obtain ⟨k,y,hy,hk⟩ := reduction μ hμ p x
    rw [hT, ← hk, ← hy]
    exact ((k.T f).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right ((lub f).1 (Set.mem_range_self k)) (norm_nonneg _))
  obtain ⟨m,s,hm,hs,assoc,addm,madd,sm,ms,ss,st,sa,sc⟩ := D02.Regular.algebra α μ hμ
  let ringD : NonUnitalRing SpaceD := twistedRing m assoc addm madd
  let : NonUnitalNonAssocSemiring SpaceD := ringD.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring
  let : SMul SpaceD SpaceD := ⟨m⟩
  let : Mul SpaceD := ⟨m⟩
  let : Star SpaceD := ⟨s⟩
  let : StarRing SpaceD := { star := s, star_involutive := ss, star_mul := st, star_add := sa }
  let : IsScalarTower ℂ SpaceD SpaceD := ⟨sm⟩
  let : SMulCommClass ℂ SpaceD SpaceD := ⟨fun c f g => (ms c f g).symm⟩
  let : StarModule ℂ SpaceD := ⟨sc⟩
  let J : SpaceD →⋆ₙₐ[ℂ] B := {
    toFun := j
    map_zero' := map_zero j
    map_add' := map_add j
    map_smul' := map_smul j
    map_mul' := fun f g => hjm f g _ (hm f g)
    map_star' := fun f => hjs f _ (hs f) }
  let F : SpaceD →⋆ₙₐ[ℂ] (H →L[ℂ] H) := {
    toFun := T
    map_zero' := map_zero T
    map_add' := map_add T
    map_smul' := map_smul T
    map_mul' := fun f g => hTm f g _ (hm f g)
    map_star' := fun f => hTs f _ (hs f) }
  obtain ⟨R,hR,uniq⟩ := Completion.extension SpaceD B J hd _ F bound
  have he (f : SpaceD) (x : H) : R (j f) x = integrated μ hμ p f x :=
    (congrArg (fun L : H →L[ℂ] H => L x) (hR f)).trans (hT f x)
  refine ⟨R,⟨denseRep μ hμ p j R he, he, ?_, ?_⟩, ?_⟩
  · intro a f
    obtain ⟨k,hk,ha⟩ := leftCoeff μ hμ p a f
    exact ⟨k,hk,fun x => by rw [he,he,ha]⟩
  · intro t f
    obtain ⟨k,hk,ht⟩ := leftGroup μ hμ p t f
    exact ⟨k,hk,fun x => by rw [he,he,ht]⟩
  · intro R' hr
    exact uniq R' fun f => ContinuousLinearMap.ext fun x => (hr.2.1 f x).trans (hT f x).symm

end IndexGeometry.AN10.FullNorm
