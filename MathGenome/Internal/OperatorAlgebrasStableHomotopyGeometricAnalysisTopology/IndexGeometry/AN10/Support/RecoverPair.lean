import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RecoverPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FullNorm
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
namespace IndexGeometry.AN10.RecoverPair
open MeasureTheory Covariance.Spec FullNorm.Spec Filter
open scoped InnerProductSpace CStarAlgebra Topology
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
set_option maxHeartbeats 800000
variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : Type z} [NonUnitalCStarAlgebra B]
    {μ : Measure G} {hμ : Haar.Spec.LeftHaar μ}
local notation "D" => CompactlySupportedContinuousMap G A
local notation "Op" => H →L[ℂ] H
variable {j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B} (hj : IsFull α μ hμ j)
    {R : Star.Spec.Representation B H} (hr : Star.Spec.Nondegenerate B H R)

private theorem contract (π : Star.Spec.Representation B H) (b : B) :
    ‖π b‖ ≤ ‖b‖ := C02.Homomorphisms.quotientAndControl.2.1 B (Op) π b

include hj hr in
private theorem denseVec : Dense (Submodule.span ℂ
    {y : H | ∃ (f : D) (x : H), R (j f) x = y} : Set H) := by
  let S := Submodule.span ℂ {y : H | ∃ (f : D) (x : H), R (j f) x = y}
  have hle : Submodule.span ℂ {y : H | ∃ (b : B) (x : H), R b x = y} ≤
      S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,x,rfl⟩
    exact hj.2.1.induction_on b (S.isClosed_topologicalClosure.preimage (show Continuous (fun b => R b x) by fun_prop))
      (fun f => S.le_topologicalClosure (Submodule.subset_span ⟨f,x,rfl⟩))
  intro y
  exact Submodule.topologicalClosure_minimal _ hle S.isClosed_topologicalClosure (hr y)

include hj hr in
private theorem opExt {L M : Op} (h : ∀ f x, L (R (j f) x) = M (R (j f) x)) : L = M := by
  apply ContinuousLinearMap.ext
  intro x
  refine (closure_minimal ?_ (isClosed_eq L.continuous M.continuous)) (denseVec hj hr x)
  exact Submodule.span_le (p := LinearMap.eqLocus L.toLinearMap M.toLinearMap) |>.mpr
    (by rintro _ ⟨f,y,rfl⟩; exact h f y)

include hr in
private theorem testBound {x y : H} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ b : B, ‖R (star b) y‖ ≤ C * ‖b‖ * ‖x‖) : ‖y‖ ≤ C * ‖x‖ := by
  let I : Star.Spec.ClosedTwoSidedIdeal B :=
    ⟨⊤,isClosed_univ,⟨fun _ _ _ => trivial,fun _ _ _ => trivial⟩⟩
  obtain ⟨ι,o,n,d,e,he⟩ := (C02.ideals_and_approximate_identities B I).2
  change Star.Spec.ApproximateUnit B ι e at he
  apply le_of_tendsto (StrongUnit.strongConvergence B H R hr ι e he y).norm
  filter_upwards with i
  have hi := h (star (e i))
  rw [star_star,norm_star] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hc (he.1 i).2.2) (norm_nonneg _))

include hj hr in
-- The graph span encodes all finite sums. Testing its second projection
-- against R(b*) and using a contractive approximate unit bounds it by the first.
private theorem liftAction (T S : D → D) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ g, ‖j (S g)‖ ≤ C * ‖j g‖)
    (ha : ∀ g f, star (j g) * j (T f) = star (j (S g)) * j f) :
    ∃ L : Op, ∀ f x, L (R (j f) x) = R (j (T f)) x := by
  let W := Submodule.span ℂ {p : H × H | ∃ (f : D) (x : H), (R (j f) x,R (j (T f)) x) = p}
  let E : W →ₗ[ℂ] H := (LinearMap.fst ℂ H H).comp W.subtype
  let F : W →ₗ[ℂ] H := (LinearMap.snd ℂ H H).comp W.subtype
  have gen (f : D) (x : H) : (R (j f) x,R (j (T f)) x) ∈ W :=
    Submodule.subset_span ⟨f,x,rfl⟩
  have hd : DenseRange E := by
    have hle : Submodule.span ℂ {y : H | ∃ (f : D) (x : H), R (j f) x = y} ≤ E.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f,x,rfl⟩
      exact ⟨⟨_,gen f x⟩,rfl⟩
    exact (denseVec hj hr).mono hle
  have bd (p : W) : ‖F p‖ ≤ C * ‖E p‖ := by
    apply testBound hr hc
    intro b
    refine hj.2.1.induction_on b (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro g
    have eq : R (star (j g)) (F p) = R (star (j (S g))) (E p) := by
      have sub : W ≤ LinearMap.eqLocus
          ((R (star (j g))).toLinearMap.comp (LinearMap.snd ℂ H H))
          ((R (star (j (S g)))).toLinearMap.comp (LinearMap.fst ℂ H H)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨f,x,rfl⟩
        exact DFunLike.congr_fun (show R (star (j g)) * R (j (T f)) =
          R (star (j (S g))) * R (j f) by rw [← map_mul,ha,map_mul]) x
      exact sub p.property
    rw [eq]
    exact ((R _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((contract R _).trans (by rw [norm_star]; exact hb g)) (norm_nonneg _))
  exact ⟨F.extendOfNorm E, fun f x => LinearMap.extendOfNorm_eq (f := F) hd
    ⟨C,bd⟩ ⟨_,gen f x⟩⟩

private def P (a : A) (f : D) : D :=
  ⟨⟨fun s => a * f s, continuous_const.mul f.continuous⟩,
    f.hasCompactSupport.mul_left (f := fun _ => a)⟩

private def V (α : System A G) (t : G) (f : D) : D :=
  ⟨⟨fun s => α.val t (f (t⁻¹ * s)), (map_continuous (α.val t)).comp
    (f.continuous.comp (continuous_const_mul t⁻¹))⟩, by
    apply HasCompactSupport.intro (f.hasCompactSupport.image (continuous_const_mul t))
    intro s hs
    have hz : f (t⁻¹ * s) = 0 := by
      by_contra hn
      exact hs ⟨_,subset_tsupport f hn,mul_inv_cancel_left t s⟩
    exact (congrArg (α.val t) hz).trans (map_zero _)⟩

private def Acts {μ : Measure G} {hμ : Haar.Spec.LeftHaar μ} (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B)
    (p : CovariantPair α H) (Q : Star.Spec.Representation B H) : Prop :=
  (∀ f x, Q (j f) x = integrated μ hμ p f x) ∧
  (∀ a f x, p.val.1 a (Q (j f) x) = Q (j (P a f)) x) ∧
  (∀ t f x, p.val.2.val t (Q (j f) x) = Q (j (V α t f)) x)

include hj in
private theorem realization (p : CovariantPair α H) :
    ∃ Q : Star.Spec.Representation B H, Acts (hμ := hμ) j p Q := by
  obtain ⟨Q,⟨_,hi,hp,hv⟩,_⟩ := FullNorm.extension μ hμ j hj p
  refine ⟨Q,hi,?_,?_⟩
  · intro a f
    obtain ⟨k,hk,he⟩ := hp a f
    rw [← show k = P a f from DFunLike.coe_injective (funext hk)]
    exact he
  · intro t f
    obtain ⟨k,hk,he⟩ := hv t f
    rw [← show k = V α t f from DFunLike.coe_injective (funext hk)]
    exact he

local notation "Models" => Model α μ hμ
include hj in
private theorem sep {b c : B} (h : ∀ (m : Models) (Q : Star.Spec.Representation B m.H),
    Acts (hμ := hμ) j m.pair Q → Q b = Q c) : b = c := by
  have aux (f : D) : ‖j f‖ ≤ ‖j f - (b-c)‖ := by
    apply (hj.2.2.2.2.1 f).2
    rintro _ ⟨m,rfl⟩
    obtain ⟨Q,hQ⟩ := realization hj m.pair
    have eq : Q (j f) = m.T f := ContinuousLinearMap.ext fun x =>
      (hQ.1 f x).trans (m.eval f x).symm
    simpa only [map_sub,h m Q hQ,sub_self,sub_zero,eq] using contract Q (j f - (b-c))
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hh : ∀ d : B, ‖d‖ ≤ ‖d - (b-c)‖ := fun d =>
    hj.2.1.induction_on d (isClosed_le (by fun_prop) (by fun_prop)) aux
  simpa using hh (b-c)

include hj hr in
private theorem transfer (T S : D → D) (C : ℝ) (hc : 0 ≤ C)
    (model : ∀ (m : Models) (Q : Star.Spec.Representation B m.H),
      Acts (hμ := hμ) j m.pair Q → ∃ L : m.H →L[ℂ] m.H, ‖L‖ ≤ C ∧
        (∀ f, Q (j (T f)) = L * Q (j f)) ∧
        (∀ f, Q (j (S f)) = star L * Q (j f))) :
    ∃ L : Op, (∀ f x, L (R (j f) x) = R (j (T f)) x) ∧
      (∀ f x, star L (R (j f) x) = R (j (S f)) x) := by
  have hb (g : D) : ‖j (S g)‖ ≤ C * ‖j g‖ := by
    apply (hj.2.2.2.2.1 _).2
    rintro _ ⟨m,rfl⟩
    obtain ⟨Q,hQ⟩ := realization hj m.pair
    obtain ⟨L,hL,_,hs⟩ := model m Q hQ
    have eq : Q (j (S g)) = m.T (S g) := ContinuousLinearMap.ext fun x =>
      (hQ.1 _ x).trans (m.eval _ x).symm
    change ‖m.T (S g)‖ ≤ _
    rw [← eq, hs]
    exact (norm_mul_le _ _).trans (mul_le_mul (by rwa [norm_star]) (contract Q _) (norm_nonneg _) hc)
  have ha (g f : D) : star (j g) * j (T f) = star (j (S g)) * j f := by
    apply sep hj
    intro m Q hQ
    obtain ⟨L,_,ht,hs⟩ := model m Q hQ
    rw [map_mul,map_mul,map_star,map_star,ht,hs,star_mul,star_star,mul_assoc]
  obtain ⟨L,hL⟩ := liftAction hj hr T S C hc hb ha
  refine ⟨L,hL,fun g x => ?_⟩
  suffices star (R (j g)) * L = star (R (j (S g))) by
    have he := congrArg star this
    rw [star_mul,star_star,star_star] at he
    exact DFunLike.congr_fun he x
  apply opExt hj hr
  intro f y
  change star (R (j g)) (L (R (j f) y)) = _
  rw [hL]
  exact DFunLike.congr_fun (show star (R (j g)) * R (j (T f)) =
    star (R (j (S g))) * R (j f) by rw [← map_star R,← map_star R,← map_mul,ha,map_mul]) y

include hj hr in
private theorem coeff :
    ∃ π : Star.Spec.Representation A H, ∀ a f x, π a (R (j f) x) = R (j (P a f)) x := by
  have ex (a : A) := transfer hj hr (P a) (P (star a)) ‖a‖ (norm_nonneg _) (by
    intro m Q h
    refine ⟨m.pair.val.1 a, contract _ _,fun f => ContinuousLinearMap.ext fun x =>
      (h.2.1 a f x).symm,fun f => ?_⟩
    rw [← map_star m.pair.val.1]
    exact ContinuousLinearMap.ext fun x => (h.2.1 _ f x).symm)
  choose L hL using ex
  have act := fun a => (hL a).1
  refine ⟨{ toFun := L
            map_zero' := ?_
            map_add' := ?_
            map_mul' := ?_
            map_smul' := ?_
            map_star' := ?_ }, act⟩
  · intro c a
    apply opExt hj hr
    intro f x
    rw [smul_apply,act,act,show P (c • a) f = c • P a f from
      DFunLike.ext _ _ fun s => smul_mul_assoc c a (f s),map_smul,map_smul,smul_apply]
    rfl
  · apply opExt hj hr
    intro f x
    rw [act,show P 0 f = 0 from DFunLike.ext _ _ fun s => zero_mul (f s),map_zero,map_zero]
    rfl
  · intro a b
    apply opExt hj hr
    intro f x
    rw [add_apply,act,act,act,show P (a+b) f = P a f + P b f from
      DFunLike.ext _ _ fun s => add_mul a b (f s),map_add,map_add,add_apply]
  · intro a b
    apply opExt hj hr
    intro f x
    change L _ _ = L a (L b _)
    rw [act,act,act, show P (a*b) f = P a (P b f) from
      DFunLike.ext _ _ fun s => mul_assoc a b (f s)]
  · intro a
    exact opExt hj hr fun f x => (act _ f x).trans ((hL a).2 f x).symm

private theorem Vmul (α : System A G) (s t : G) (f : D) :
    V α (s*t) f = V α s (V α t f) := by
  apply DFunLike.ext
  intro r
  change α.val (s*t) (f ((s*t)⁻¹*r)) = α.val s (α.val t (f (t⁻¹*(s⁻¹*r))))
  rw [map_mul,mul_inv_rev,mul_assoc]
  rfl

include hj hr in
private theorem groupAction :
    ∃ U : Haar.Spec.UnitaryRep G H, ∀ t f x, U t (R (j f) x) = R (j (V α t f)) x := by
  have ex (t : G) := transfer hj hr (V α t) (V α t⁻¹) 1 zero_le_one (by
    intro m Q h
    let U := m.pair.val.2.val
    refine ⟨(U t : m.H →L[ℂ] m.H), ?_,fun f => ContinuousLinearMap.ext fun x =>
      (h.2.2 t f x).symm,fun f => ?_⟩
    · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      exact (U t).norm_map x |>.le
    · rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
      apply ContinuousLinearMap.ext
      intro x
      have ht := (h.2.2 t⁻¹ f x).symm
      rw [map_inv,LinearIsometryEquiv.inv_def] at ht
      exact ht)
  choose L hL using ex
  have act := fun t => (hL t).1
  have one : L 1 = 1 := by
    apply opExt hj hr
    intro f x
    have e : V α 1 f = f := by
      apply DFunLike.ext
      intro s
      change α.val 1 (f (1⁻¹ * s)) = f s
      rw [map_one,inv_one,one_mul]
      rfl
    rw [act,e]
    rfl
  have mul (s t : G) : L (s*t) = L s * L t := by
    apply opExt hj hr
    intro f x
    change L _ _ = L s (L t _)
    rw [act,act,act,Vmul]
  have adj (t : G) : star (L t) = L t⁻¹ :=
    opExt hj hr fun f x => ((hL t).2 f x).trans (act _ f x).symm
  let W (t : G) : H →ₗᵢ[ℂ] H := {
    toLinearMap := (L t).toLinearMap
    norm_map' := (L t).norm_map_iff_adjoint_comp_self.mpr (by
      change star (L t) * L t = 1
      rw [adj,← mul,inv_mul_cancel,one]) }
  have surj (t : G) : Function.Surjective (W t) := fun x =>
    ⟨L t⁻¹ x, DFunLike.congr_fun (show L t * L t⁻¹ = 1 by rw [← mul,mul_inv_cancel,one]) x⟩
  exact ⟨{ toFun := fun t => LinearIsometryEquiv.ofSurjective (W t) (surj t)
           map_one' := LinearIsometryEquiv.ext fun x => DFunLike.congr_fun one x
           map_mul' := fun s t => LinearIsometryEquiv.ext fun x => DFunLike.congr_fun (mul s t) x },
    act⟩

include hj in
private theorem contJ (g : D) (F : G → D)
    (hc : Continuous (fun p : G × G => F p.1 p.2))
    (hz : ∀ t s, g (t⁻¹*s) = 0 → F t s = 0) : Continuous (fun t => j (F t)) := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨K,hK,hkt⟩ := exists_compact_mem_nhds t
  let S := (fun p : G × G => p.1*p.2) '' (K ×ˢ tsupport g)
  have hs : IsCompact S := (hK.prod g.hasCompactSupport).image
    (continuous_fst.mul continuous_snd)
  have van (r s : G) (hr : r ∈ K) (h : s ∉ S) : F r s = 0 := by
    apply hz
    by_contra hn
    exact h ⟨(r,r⁻¹*s),⟨hr,subset_tsupport g hn⟩,mul_inv_cancel_left r s⟩
  have hcont : ContinuousOn (fun r => ∫ s, ‖F r s - F t s‖ ∂μ) K :=
    continuousOn_integral_of_compact_support (f := fun r s => ‖F r s - F t s‖) hs
      (hc.sub ((F t).continuous.comp continuous_snd)).norm.continuousOn
      (by intro r s hr h; rw [van r s hr h,van t s (mem_of_mem_nhds hkt) h,sub_self,norm_zero])
  have ht := (hcont.continuousAt hkt).tendsto
  simp only [sub_self,norm_zero,integral_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) ht
  rw [dist_eq_norm,← map_sub]
  exact hj.2.2.2.2.2 _

private theorem contV (α : System A G) (g : D) :
    Continuous (fun p : G × G => V α p.1 g p.2) :=
  (Twist.joint α).comp (continuous_fst.prodMk
    (g.continuous.comp (continuous_fst.inv.mul continuous_snd)))

include hj hr in
private theorem strong (U : Haar.Spec.UnitaryRep G H)
    (hu : ∀ t f x, U t (R (j f) x) = R (j (V α t f)) x) :
    Haar.Spec.StronglyContinuous U := by
  suffices Continuous (fun z : H × G => U z.2 z.1) from
    fun x => this.comp (continuous_const.prodMk continuous_id)
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1 (denseVec hj hr) ?_
    (fun t => (U t).isometry.lipschitzWith)
  intro x hx
  change Continuous (fun t => U t x)
  change x ∈ Submodule.span ℂ {y : H | ∃ (f : D) (x : H), R (j f) x = y} at hx
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul c x _ hx => simp only [map_smul]; exact hx.const_smul c
  | mem x hx =>
    obtain ⟨g,y,rfl⟩ := hx
    simp_rw [hu]
    exact ((map_continuous R).comp (contJ hj g (fun t => V α t g) (contV α g)
      (fun t s h => (congrArg (α.val t) h).trans (map_zero _)))).clm_apply continuous_const

private def evalAt (Q : Star.Spec.Representation B H) (x : H) : B →L[ℂ] H where
  toFun a := Q a x
  map_add' a b := by rw [map_add,add_apply]
  map_smul' c a := by rw [map_smul,smul_apply,RingHom.id_apply]
  cont := (map_continuous Q).clm_apply continuous_const

include hj in
-- Test the completion-valued integral on model vectors, where the two
-- left actions reduce to the integrated form applied to Q(j(g)) x.
private theorem productIntegral (f g : D) :
    Integrable (fun t => j (P (f t) (V α t g))) μ ∧
    (∫ t, j (P (f t) (V α t g)) ∂μ) = j f * j g := by
  let F (t : G) := P (f t) (V α t g)
  have hc : Continuous (fun t => j (F t)) := contJ hj g F
    ((f.continuous.comp continuous_fst).mul (contV α g)) (by
      intro t s h
      change f t * α.val t (g (t⁻¹*s)) = 0
      rw [h,map_zero,mul_zero])
  have hk : HasCompactSupport (fun t => j (F t)) := by
    apply HasCompactSupport.intro f.hasCompactSupport
    intro t ht
    have hz : f t = 0 := by
      by_contra hn
      exact ht (subset_tsupport _ hn)
    have eq : F t = 0 := by
      apply DFunLike.ext
      intro s
      change f t * V α t g s = 0
      rw [hz,zero_mul]
    exact (congrArg j eq).trans (map_zero _)
  have hi := (HaarIntegration.vectorIntegral.{v,z,0} μ hμ _ hc hk).1
  refine ⟨hi,sep hj ?_⟩
  intro m Q h
  rw [map_mul]
  apply ContinuousLinearMap.ext
  intro x
  refine ((evalAt Q x).integral_comp_comm hi).symm.trans ?_
  change (∫ t, Q (j (P (f t) (V α t g))) x ∂μ) = Q (j f) (Q (j g) x)
  rw [h.1 f]
  unfold integrated
  apply integral_congr_ae
  filter_upwards with t
  rw [h.2.2,h.2.1]

include hj hr in
-- The quotient by the closed coefficient span kills every integrand,
-- hence also the products of two represented test functions.
private theorem nondeg (π : Star.Spec.Representation A H) (U : Haar.Spec.UnitaryRep G H)
    (hp : ∀ a f x, π a (R (j f) x) = R (j (P a f)) x)
    (hu : ∀ t f x, U t (R (j f) x) = R (j (V α t f)) x) :
    Star.Spec.Nondegenerate A H π := by
  let S := Submodule.span ℂ {y : H | ∃ (a : A) (x : H), π a x = y}
  let K := S.topologicalClosure
  have : IsClosed (K : Set H) := S.isClosed_topologicalClosure
  have zero (f : D) (y : H) : K.mkQL (R (j f) y) = 0 := by
    have eq : K.mkQL.comp (R (j f)) = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      refine (closure_minimal ?_ (isClosed_eq (K.mkQL.comp (R (j f))).continuous
        (0 : H →L[ℂ] H ⧸ K).continuous)) (denseVec hj hr z)
      apply Submodule.span_le (p := (K.mkQL.comp (R (j f))).ker) |>.mpr
      rintro _ ⟨g,x,rfl⟩
      obtain ⟨hi,he⟩ := productIntegral hj f g
      let L := K.mkQL.comp (evalAt R x)
      change K.mkQL ((R (j f) * R (j g)) x) = 0
      rw [← map_mul]
      change L (j f * j g) = 0
      rw [← he,← L.integral_comp_comm hi]
      have hz (t : G) : L (j (P (f t) (V α t g))) = 0 := by
        change K.mkQ (R (j (P (f t) (V α t g))) x) = 0
        rw [← hp,← hu]
        exact (Submodule.Quotient.mk_eq_zero K).mpr
          (S.le_topologicalClosure (Submodule.subset_span ⟨_,_,rfl⟩))
      simp only [hz,integral_zero]
    exact DFunLike.congr_fun eq y
  intro y
  refine (closure_minimal ?_ S.isClosed_topologicalClosure) (denseVec hj hr y)
  apply Submodule.span_le.mpr
  rintro _ ⟨f,x,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero K).mp (zero f x)

include hj hr in
private theorem pairExists :
    ∃ p : CovariantPair α H, Acts (hμ := hμ) j p R := by
  obtain ⟨π,hp⟩ := coeff hj hr
  obtain ⟨U,hu⟩ := groupAction hj hr
  have cov (t : G) (a : A) (x : H) : U t (π a ((U t).symm x)) = π (α.val t a) x := by
    let L : Op := U t
    have eq : L * π a = π (α.val t a) * L := by
      apply opExt hj hr
      intro f y
      change U t (π a (R (j f) y)) = π (α.val t a) (U t (R (j f) y))
      have e : V α t (P a f) = P (α.val t a) (V α t f) :=
        DFunLike.ext _ _ fun s => map_mul (α.val t) a (f (t⁻¹*s))
      rw [hp,hu,hu,hp,e]
    have he := DFunLike.congr_fun eq ((U t).symm x)
    change U t (π a ((U t).symm x)) = π (α.val t a) (U t ((U t).symm x)) at he
    rwa [LinearIsometryEquiv.apply_symm_apply] at he
  let p : CovariantPair α H :=
    ⟨(π,⟨U,strong hj hr U hu⟩),nondeg hj hr π U hp hu,cov⟩
  obtain ⟨Q,hQ⟩ := realization hj p
  refine ⟨p,?_,hp,hu⟩
  intro f x
  suffices R (j f) = Q (j f) by rw [this,hQ.1]
  apply opExt hj hr
  intro g y
  change (R (j f) * R (j g)) y = _
  rw [← map_mul,hQ.1]
  obtain ⟨hi,he⟩ := productIntegral hj f g
  rw [← he]
  refine ((evalAt R y).integral_comp_comm hi).symm.trans ?_
  change (∫ t, R (j (P (f t) (V α t g))) y ∂μ) =
    ∫ t, π (f t) (U t (R (j g) y)) ∂μ
  apply integral_congr_ae
  filter_upwards with t
  rw [hu,hp]

theorem recovery : Spec.recovery.{u,v,w,z} := by
  intro A _ G _ _ _ _ _ α μ hμ B _ j hj H _ _ _ R hr
  obtain ⟨p,hp⟩ := pairExists hj hr
  refine ⟨p,hp.1,?_⟩
  intro q hq
  obtain ⟨Q,hQ⟩ := realization hj q
  have eq : Q = R := by
    apply DFunLike.ext
    intro b
    refine hj.2.1.induction_on b (isClosed_eq (map_continuous Q) (map_continuous R)) ?_
    intro f
    exact ContinuousLinearMap.ext fun x => (hQ.1 f x).trans (hq f x).symm
  subst Q
  apply Subtype.ext
  apply Prod.ext
  · apply DFunLike.ext
    intro a
    exact opExt hj hr fun f x => (hQ.2.1 a f x).trans (hp.2.1 a f x).symm
  · apply Subtype.ext
    apply DFunLike.ext
    intro t
    have e : (q.val.2.val t : H →L[ℂ] H) = (p.val.2.val t : H →L[ℂ] H) :=
      opExt hj hr fun f x => (hQ.2.2 t f x).trans (hp.2.2 t f x).symm
    exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun e x

end IndexGeometry.AN10.RecoverPair
