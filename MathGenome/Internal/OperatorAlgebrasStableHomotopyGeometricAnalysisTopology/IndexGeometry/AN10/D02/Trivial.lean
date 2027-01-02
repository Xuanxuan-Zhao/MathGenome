import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Trivial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Amenable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Reiter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TrivialDetects

noncomputable section
namespace IndexGeometry.AN10.D02.Trivial
open MeasureTheory Haar.Spec C04.GroupCstar Covariance.Spec
open scoped CStarAlgebra
universe u v w
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def action (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] : System ℂ G := ⟨1, fun _ => continuous_const⟩

private def scalar (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Star.Spec.Representation ℂ H where
  toFun a := a • (1 : H →L[ℂ] H)
  map_zero' := zero_smul _ _
  map_add' := fun _ _ => add_smul _ _ _
  map_mul' := by intros; simp [mul_smul]; exact smul_comm _ _ _
  map_smul' := by intros; simp [smul_smul]
  map_star' := by intros; simp [star_smul]

private lemma nd : Star.Spec.Nondegenerate ℂ H (scalar H) := by
  intro x
  apply subset_closure
  apply Submodule.subset_span
  exact ⟨1,x,one_smul ℂ x⟩

private def pair (U : Representation G H) : CovariantPair (action G) H :=
  ⟨(scalar H,U),nd,by
    intro s a x
    change U.val s (a • (U.val s).symm x) = a • x
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply]⟩

private lemma scalar_apply (p : CovariantPair (action G) H) (a : ℂ) (x : H) :
    p.val.1 a x = a • x := by
  have h : p.val.1 1 x = x := by
    refine closure_minimal ?_ (isClosed_eq (p.val.1 1).continuous continuous_id) (p.property.1 x)
    intro y hy
    change p.val.1 1 y = y
    change y ∈ Submodule.span ℂ {z : H | ∃ (b : ℂ) (w : H), p.val.1 b w = z} at hy
    induction hy using Submodule.span_induction with
    | zero => exact map_zero _
    | add _ _ _ _ h k => rw [map_add,h,k]
    | smul _ _ _ h => rw [map_smul,h]
    | mem y hy =>
      obtain ⟨b,w,rfl⟩ := hy
      change (p.val.1 1 * p.val.1 b) w = _
      rw [← map_mul, one_mul]
  have e := map_smul p.val.1 a (1 : ℂ)
  rw [smul_eq_mul,mul_one] at e
  rw [e,smul_apply,h]

variable {μ : Measure G} (hμ : LeftHaar μ)
    {m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1}
    {j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1} (L : Laws μ m j)
    {B : Type v} [NonUnitalCStarAlgebra B] (b : Inclusion μ m j B)

private lemma eval_cc (p : CovariantPair (action G) H) (f : Cc G) (x : H) :
    integrated μ hμ p f x = ∫ t, L.i f t • p.val.2.val t x ∂μ := by
  unfold integrated
  apply integral_congr_ae
  filter_upwards [L.rep f] with t ht
  rw [ht,scalar_apply]

private lemma full_cc (hb : ∀ f, ‖b.emb f‖ = full μ f) :
    FullNorm.Spec.IsFull (action G) μ hμ (b.emb.toLinearMap.comp L.i) := by
  refine ⟨b.inj.comp ?_,b.dense.comp L.hd b.emb.continuous,?_,?_,?_,?_⟩
  · let : μ.IsOpenPosMeasure :=
      ⟨fun U ho hn => (D11.Ch21.HaarPositiveOpen.positive_open μ (.inl hμ) U ho hn).ne'⟩
    intro f g h
    have e := L.rep f
    rw [h] at e
    exact DFunLike.coe_injective (((map_continuous f).ae_eq_iff_eq μ
      (map_continuous g)).mp (e.symm.trans (L.rep g)))
  · intro f g k hk
    have e : k = L.c f g := DFunLike.coe_injective
      (hk.trans (funext fun s => (L.cv f g s).symm))
    change b.emb (L.i k) = b.emb (L.i f) * b.emb (L.i g)
    rw [e,← L.mi,b.mul]
  · intro f k hk
    have e : k = L.a f := DFunLike.coe_injective
      (hk.trans (funext fun s => (L.ad f s).symm))
    change b.emb (L.i k) = star (b.emb (L.i f))
    rw [e,← L.ji,b.adj]
  · intro f
    change IsLUB _ ‖b.emb (L.i f)‖
    rw [hb]
    constructor
    · rintro _ ⟨X,rfl⟩
      apply (C04.GroupCstar.universal.{u,u,v} μ hμ (H := X.H)).1 X.pair.val.2
      exact fun x => (X.eval f x).trans (eval_cc hμ L X.pair f x)
    · intro r hr
      obtain ⟨T,hT⟩ : ∃ T, Evaluates μ (leftRegular μ hμ) (L.i f) T := by
        let U : Representation G (ScalarLp μ 2) :=
          ⟨leftRegular μ hμ,(C04.convolution.1 μ hμ 2 (by simp)).2⟩
        obtain ⟨e,he⟩ := (C04.GroupCstar.universal μ hμ (H := ScalarLp μ 2)).2 m j L B b hb
        exact ⟨_,he U _⟩
      let R : Model G := { H := ScalarLp μ 2, U := ⟨leftRegular μ hμ,(C04.convolution.1 μ hμ 2 (by simp)).2⟩ }
      apply csSup_le
      · exact ⟨‖T‖,R,T,hT,rfl⟩
      rintro _ ⟨X,S,hS,rfl⟩
      have aux (x : X.H) := FullNorm.reduction μ hμ (pair X.U) x
      obtain ⟨Y,_,_,_⟩ := aux 0
      have ub (Z : FullNorm.Spec.Model (action G) μ hμ) : ‖Z.T f‖ ≤ r :=
        hr ⟨Z,rfl⟩
      apply S.opNorm_le_bound ((norm_nonneg _).trans (ub Y))
      intro x
      obtain ⟨Z,y,hy,hz⟩ := aux x
      have eq : S x = integrated μ hμ (pair X.U) f x :=
        (hS x).trans (eval_cc hμ L (pair X.U) f x).symm
      rw [eq,← hz,← hy]
      exact (Z.T f).le_of_opNorm_le (ub Z) y
  · intro f
    refine (b.bound (L.i f)).trans_eq ?_
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((L.rep f).fun_comp norm)

private lemma scalar_bij : Function.Bijective (scalar ℂ) := by
  constructor
  · intro a b h
    have he := DFunLike.congr_fun h (1 : ℂ)
    change a * 1 = b * 1 at he
    simpa using he
  · intro T
    refine ⟨T 1, ContinuousLinearMap.ext fun z => ?_⟩
    change T 1 * z = T z
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

private lemma reduced_cc (hr : ∀ f, ∃ T, Evaluates μ (leftRegular μ hμ) f T ∧
    ‖b.emb f‖ = ‖T‖) (f : Cc G) (T : ScalarLp μ 2 →L[ℂ] ScalarLp μ 2)
    (ht : RegularComparison.Spec.Regular (action G) μ hμ (scalar ℂ) f T) :
    ‖b.emb (L.i f)‖ = ‖T‖ := by
  obtain ⟨S,hs,hn⟩ := hr (L.i f)
  obtain ⟨p,_,hu,he⟩ := ht
  suffices T = S by rw [this,hn]
  apply ContinuousLinearMap.ext
  intro x
  rw [he,eval_cc hμ L,hs]
  apply integral_congr_ae
  filter_upwards with t
  have e : p.val.2.val t x = leftRegular μ hμ t x := by
    apply Lp.ext
    exact (hu t x).trans (Lp.coeFn_compMeasurePreserving x _).symm
  rw [e]

theorem criterion : Spec.criterion.{u,v,w} := by
  intro G _ _ _ _ _ μ hμ m j L B _ b C _ c q hsur hq hb hc
  have forward (hm : Amenability.Spec.Amenable G) : Function.Bijective q := by
    refine ⟨(Amenable.isometric (action G) μ hμ hm (scalar ℂ) nd scalar_bij.1
      _ (full_cc hμ L b hb) q ?_).injective,hsur⟩
    intro f T ht
    change ‖q (b.emb (L.i f))‖ = _
    rw [hq]
    exact reduced_cc hμ L c hc f T ht
  have factor (h : Function.Bijective q) :
      ∃ χ : C →⋆ₙₐ[ℂ] ℂ, ∀ f, χ (c.emb f) = ∫ x, f x ∂μ := by
    let U : Representation G ℂ := ⟨1,fun _ => continuous_const⟩
    obtain ⟨e,he⟩ := (C04.GroupCstar.universal μ hμ (H := ℂ)).2 m j L B b hb
    let Q : B ≃⋆ₐ[ℂ] C := StarAlgEquiv.ofBijective q h
    let E : ℂ ≃⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) := StarAlgEquiv.ofBijective (scalar ℂ) scalar_bij
    refine ⟨E.symm.toNonUnitalStarAlgHom.comp
      ((e U).val.comp Q.symm.toNonUnitalStarAlgHom),fun f => ?_⟩
    change E.symm ((e U).val (Q.symm (c.emb f))) = _
    rw [← hq]
    change E.symm ((e U).val (Q.symm (Q (b.emb f)))) = _
    rw [Q.symm_apply_apply]
    apply (show Function.Injective E from E.injective)
    rw [E.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro x
    rw [he U f x]
    change (∫ t, f t • x ∂μ) = (∫ t, f t ∂μ) • x
    exact integral_smul_const _ _
  have backward (h : ∃ χ : C →⋆ₙₐ[ℂ] ℂ, ∀ f, χ (c.emb f) = ∫ x, f x ∂μ) :
      Amenability.Spec.Amenable G := by
    obtain ⟨χ,hχ⟩ := h
    obtain ⟨a,d⟩ := reiter.1 μ hμ
    apply a.mpr
    apply d.mpr
    apply TrivialDetects.almostInvariant μ hμ m j L C c hc χ
    intro f
    rw [hχ]
    exact integral_congr_ae (L.rep f)
  exact ⟨⟨factor ∘ forward,backward⟩,⟨forward,backward ∘ factor⟩⟩

end IndexGeometry.AN10.D02.Trivial
