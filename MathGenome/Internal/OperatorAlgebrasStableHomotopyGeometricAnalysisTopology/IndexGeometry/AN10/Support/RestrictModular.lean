import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RestrictModular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D03.Kms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.NormalStateModel
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.D03
open Modular.Spec Star.Spec C05.Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open Complex Topology MeasureTheory
open Filter hiding ker
open scoped InnerProductSpace
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : StarSubalgebra ℂ (Operator H)} {Ω : H}
  {K : Submodule ℂ H} [CompleteSpace K] {A : StarSubalgebra ℂ (Operator K)} {ω : K}

set_option maxHeartbeats 500000

-- Normality follows by lifting both square-summable sequences of test vectors.
private lemma cyclicSpaceAux (hs : Setting H M Ω) (hn : isVonNeumann H N) (h : N ≤ M)
    (B : Submodule ℂ H) [CompleteSpace B] (hb : (B : Set H) = closure (Set.range fun x : N => x.val Ω)) :
    ∃ (K : Submodule ℂ H) (_ : CompleteSpace K) (A : StarSubalgebra ℂ (Operator K))
      (ω : K) (e : N ≃⋆ₐ[ℂ] A),
      (K : Set H) = closure (Set.range fun x : N => x.val Ω) ∧ (ω : H) = Ω ∧
      Setting K A ω ∧ (∀ x v, ((e x).val v : H) = x.val (v : H)) := by
  have ho : Ω ∈ B := by rw [← SetLike.mem_coe,hb]; exact subset_closure (show Ω ∈ Set.range (fun x : N => x.val Ω) from ⟨1,rfl⟩)
  let w : B := ⟨Ω,ho⟩
  have inv (x : N) (v : H) (hv : v ∈ B) : x.val v ∈ B := by
    have hc : IsClosed (B : Set H) := hb.symm ▸ isClosed_closure
    rw [← SetLike.mem_coe,hb] at hv
    refine closure_minimal (s := Set.range fun x : N => x.val Ω)
      (t := x.val ⁻¹' (B : Set H)) ?_ (hc.preimage
        x.val.continuous) hv
    rintro _ ⟨y,rfl⟩
    change x.val (y.val Ω) ∈ (B : Set H)
    rw [hb]
    exact subset_closure (show x.val (y.val Ω) ∈ Set.range (fun x : N => x.val Ω) from ⟨x*y,rfl⟩)
  let T (x : N) : Operator B := (x.val.comp B.subtypeL).codRestrict B (fun v => inv x v v.property)
  let π : N →⋆ₐ[ℂ] Operator B :=
    { toFun := T
      map_zero' := by exact ContinuousLinearMap.ext fun v => Subtype.ext rfl
      map_one' := by exact ContinuousLinearMap.ext fun v => Subtype.ext rfl
      map_add' := by intros; exact ContinuousLinearMap.ext fun v => Subtype.ext rfl
      map_mul' := by intros; exact ContinuousLinearMap.ext fun v => Subtype.ext rfl
      commutes' := by intro c; exact ContinuousLinearMap.ext fun v => Subtype.ext rfl
      map_star' := by
        intro a
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_right ℂ
        intro y
        exact (ContinuousLinearMap.adjoint_inner_left a.val (y : H) (x : H)).trans
          (ContinuousLinearMap.adjoint_inner_left (T a) y x).symm }
  have inj : Function.Injective π := by
    intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hs.2.2.1 _ (h (N.sub_mem x.property y.property))
    change x.val Ω - y.val Ω = 0
    apply sub_eq_zero.mpr
    exact congrArg (fun a : Operator B => (a w : H)) eq
  let lift (x : Vectors B) : Vectors H :=
    ⟨fun i => (x i : H), (lp.memℓp x).mono' (fun _ => le_rfl)⟩
  have hc : @Continuous N (Operator B) (.induced Subtype.val (ultraweak H)) (ultraweak B) π := by
    let : TopologicalSpace N := .induced Subtype.val (ultraweak H)
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro p
    have hv : @Continuous N (Operator H) (.induced Subtype.val (ultraweak H)) (ultraweak H)
        Subtype.val := continuous_induced_dom
    unfold ultraweak at hv
    exact continuous_pi_iff.mp (continuous_induced_rng.mp hv) (lift p.1,lift p.2)
  have ha := (C05.normalImage H B N hn π hc).1
  let e := StarAlgEquiv.ofInjective π inj
  refine ⟨B, inferInstance, π.range,w,e,hb,rfl,⟨ha,?_,?_,hs.2.2.2⟩,fun _ _ => rfl⟩
  · intro v
    apply closure_subtype.mpr
    apply closure_mono _ (show (v : H) ∈ closure (Set.range fun x : N => x.val Ω) from hb ▸ (show (v : H) ∈ (B : Set H) from v.property))
    rintro _ ⟨x,rfl⟩
    exact ⟨π x w,⟨π x,⟨x,rfl⟩,rfl⟩,rfl⟩
  · rintro _ ⟨x,rfl⟩ hx
    have hz : x.val = 0 := hs.2.2.1 _ (h x.property) (congrArg (fun v : B => (v : H)) hx)
    rw [show x = 0 from Subtype.ext hz,map_zero]

private lemma cyclicSpace (hs : Setting H M Ω) (hn : isVonNeumann H N) (h : N ≤ M) :
    ∃ (K : Submodule ℂ H) (_ : CompleteSpace K) (A : StarSubalgebra ℂ (Operator K))
      (ω : K) (e : N ≃⋆ₐ[ℂ] A),
      (K : Set H) = closure (Set.range fun x : N => x.val Ω) ∧ (ω : H) = Ω ∧
      Setting K A ω ∧ (∀ x v, ((e x).val v : H) = x.val (v : H)) := by
  let L : N →ₗ[ℂ] H := { toFun := fun x => x.val Ω
                         map_add' := fun _ _ => rfl
                         map_smul' := fun _ _ => rfl }
  let B := (LinearMap.range L).topologicalClosure
  let : CompleteSpace B := (LinearMap.range L).isClosed_topologicalClosure.completeSpace_coe
  have hb : (B : Set H) = closure (Set.range fun x : N => x.val Ω) := rfl
  exact cyclicSpaceAux hs hn h B hb

-- Transport the ambient action along the faithful compression and restrict both strip variables.
private lemma restrictKms (hs : Setting H M Ω) (h : N ≤ M)
    (σ : ℝ → M ≃⋆ₐ[ℂ] M) (hg : Spec.modularGroup H M σ)
    (hm : Spec.implementsModular H M Ω σ)
    (hi : ∀ t (x : N), (σ t ⟨x.val,h x.property⟩).val ∈ N)
    (e : N ≃⋆ₐ[ℂ] A) (hw : (ω : H) = Ω) (ha : Setting K A ω)
    (he : ∀ x v, ((e x).val v : H) = x.val (v : H))
    (τ : ℝ → A ≃⋆ₐ[ℂ] A) (ht : Spec.modularGroup K A τ)
    (hu : Spec.implementsModular K A ω τ) :
    ∀ t x, τ t (e x) = e ⟨_, hi t x⟩ := by
  let i := StarSubalgebra.inclusion h
  let F := i.comp e.symm.toStarAlgHom
  have fi : Function.Injective F := fun x y eq => e.symm.injective
    (Subtype.ext (congrArg (fun a : M => a.val) eq))
  have fe (x : N) : F (e x) = i x := congrArg i (e.symm_apply_apply x)
  have fv (a : A) (v : K) : (a.val v : H) = (F a).val v := by
    obtain ⟨x,rfl⟩ := (show Function.Surjective e from e.surjective) a
    rw [fe,he]; rfl
  let f (t : ℝ) (a : A) : A := e ⟨_, hi t (e.symm a)⟩
  have ff (t a) : F (f t a) = σ t (F a) := fe _
  have add (s t a) : f (s+t) a = f s (f t a) := by
    apply fi; rw [ff,ff,ff,hg.2.1]
  have zero (a) : f 0 a = a := by apply fi; rw [ff,hg.1]
  let α (t : ℝ) : A ≃⋆ₐ[ℂ] A :=
    { toFun := f t
      invFun := f (-t)
      left_inv := fun a => by rw [← add, neg_add_cancel, zero]
      right_inv := fun a => by rw [← add, add_neg_cancel, zero]
      map_add' := fun a b => by apply fi; simp only [ff,map_add]
      map_mul' := fun a b => by apply fi; simp only [ff,map_mul]
      map_star' := fun a => by apply fi; simp only [ff,map_star]
      map_smul' := fun c a => by apply fi; simp only [ff,map_smul] }
  obtain ⟨φ,hφ,k⟩ := kms H M Ω hs
  obtain ⟨ψ,hψ,l⟩ := kms K A ω ha
  have fp (a) : ψ a = φ (F a) := by
    rw [hψ,hφ,phi,phi]
    change ⟪(ω : H),(a.val ω : H)⟫_ℂ = _
    rw [fv,hw]
  have fa (t a) : F (α t a) = σ t (F a) := ff t a
  have eq : α = τ := by
    apply (l τ ht hu).2.1
    refine ⟨(l τ ht hu).1.1,⟨zero,add,?_⟩,?_⟩
    · intro a
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro p
      change Continuous (fun t => ⟪(p.2 : H),((α t a).val p.1 : H)⟫_ℂ)
      simp only [fv,fa]
      exact continuous_const.inner (hg.2.2 (F a) p.1).1
    · intro a b
      obtain ⟨g,hb,hc,hd,hg'⟩ := (k σ hg hm).1.2.2 (F a) (F b)
      refine ⟨g,hb,hc,hd,fun t => ?_⟩
      simp only [fp,map_mul,fa]
      exact hg' t
  intro t x
  rw [← eq]
  apply fi
  rw [fa,fe,fe]; rfl

open ScalarStripIntegral
open private U from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TomitaInclusion
open private fixedVector diagF diagData ker strip from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.KMSExistence
open private anti_inner from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositivePowers

-- At i/2 the diagonal strip integral is the quadratic form of the square root.
private lemma halfValue {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)
    {x y : H} (hx : (x,y) ∈ (power C (1/2)).graph) :
    diagF C x (I/2) = ⟪x,y⟫_ℂ := by
  obtain ⟨v,rfl,rfl⟩ := (power C (1/2)).mem_graph_iff.mp hx
  have hk : ker (I/2) = symbol (1/2) := by
    unfold ker
    rw [← mul_div_assoc,I_mul_I,neg_div,neg_neg]
  unfold diagF
  rw [hk]
  let f := symbol (1/2)
  have hf : Measurable f := symbol_measurable _
  have := C.finite (v : H)
  have hi : Integrable (fun r => 1 + ‖f r‖^2) (C.measure v) :=
    (integrable_const (1 : ℝ)).add (unbounded_integrable_norm_sq C hf v)
  have lim : Tendsto (fun n => ∫ r, truncation f n r ∂C.measure v) Filter.atTop
      (𝓝 (∫ r, f r ∂C.measure v)) := by
    apply tendsto_integral_of_dominated_convergence _
      (fun n => (boundedMeasurable_truncation hf n).1.aestronglyMeasurable) hi
    · intro n
      filter_upwards with r
      have hb : ‖f r‖ ≤ 1 + ‖f r‖ ^ 2 := by nlinarith [sq_nonneg (‖f r‖ - 1)]
      unfold truncation
      exact (norm_indicator_le_norm_self (s := {s | ‖f s‖ ≤ (n : ℝ)}) f r).trans hb
    · filter_upwards with r
      apply tendsto_const_nhds.congr'
      filter_upwards [truncation_eventually_eq f r] with n hn using hn.symm
  refine tendsto_nhds_unique lim ((tendsto_const_nhds.inner (𝕜 := ℂ)
    (measurableIntegral_tendsto C f v)).congr' ?_)
  filter_upwards with n
  exact (moment C (boundedMeasurable_truncation hf n) v).symm

private lemma diagCompare {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)
    {D : ProjectionValuedMeasure ℝ K} (B : BoundedRealization D)
    (hu : ∀ t (x : K), (U B t x : H) = U C t x)
    {x y : K} {z : H} (hy : (x,y) ∈ (power B (1/2)).graph)
    (hz : ((x : H),z) ∈ (power C (1/2)).graph) :
    ⟪x,y⟫_ℂ = ⟪(x : H),z⟫_ℂ := by
  obtain ⟨⟨_,hc,hd⟩,hf⟩ := diagData B hy
  obtain ⟨⟨_,hc',hd'⟩,hg⟩ := diagData C hz
  rw [← halfValue B hy, ← halfValue C hz]
  apply StripGluing.unique 0 1 zero_lt_one _ _ hc hd hc' hd' (.inl ?_) (by norm_num)
  intro w hw
  have ew : (w.re : ℂ) = w := Complex.ext rfl hw.symm
  conv_lhs => rw [← ew,(hf w.re).1]
  conv_rhs => rw [← ew,(hg w.re).1,← hu]
  rfl

-- Polarize the midpoint identity on the two graphs simultaneously.
private lemma mixedCompare {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)
    {D : ProjectionValuedMeasure ℝ K} (B : BoundedRealization D)
    (hu : ∀ t (x : K), (U B t x : H) = U C t x)
    {x y a b : K} {z c : H} (hy : (x,y) ∈ (power B (1/2)).graph)
    (hz : ((x : H),z) ∈ (power C (1/2)).graph)
    (hb : (a,b) ∈ (power B (1/2)).graph)
    (hc : ((a : H),c) ∈ (power C (1/2)).graph) :
    ⟪a,y⟫_ℂ = ⟪(a : H),z⟫_ℂ := by
  have test (d : ℂ) :
      ⟪a+d • x,b+d • y⟫_ℂ = ⟪(a : H)+d • (x : H),c+d • z⟫_ℂ :=
    diagCompare C B hu (x := a+d • x) (y := b+d • y)
      ((power B (1/2)).graph.add_mem hb ((power B (1/2)).graph.smul_mem d hy))
      ((power C (1/2)).graph.add_mem hc ((power C (1/2)).graph.smul_mem d hz))
  have p := test 1
  have q := test I
  simp only [one_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_I,diagCompare C B hu hb hc,diagCompare C B hu hy hz] at p q
  linear_combination (norm := (ring_nf; simp [I_sq])) p / 2 - I * q / 2

private lemma rootCore {J : H ≃ₗᵢ⋆[ℂ] H} {R : Set (H × H)}
    (hp : IsPolar H M Ω J R) (a : M) : (a.val Ω,J (star a.val Ω)) ∈ R := by
  have ha : (a.val Ω,star a.val Ω) ∈ S H M Ω := subset_closure ⟨a,rfl⟩
  rw [hp.2.2.2.2.2.2.2.2] at ha
  obtain ⟨⟨v,w⟩,hw,eq⟩ := ha
  change (v,J w) = (a.val Ω,star a.val Ω) at eq
  rw [← (Prod.mk.inj eq).1, ← (Prod.mk.inj eq).2, hp.2.2.2.1]
  exact hw

private lemma orbitDense (e : N ≃⋆ₐ[ℂ] A) (ha : Setting K A ω) :
    DenseRange fun x : N => (e x).val ω := by
  intro x
  apply closure_mono _ (ha.2.1 x)
  rintro _ ⟨a,h,rfl⟩
  obtain ⟨b,hb⟩ := e.surjective ⟨a,h⟩
  exact ⟨b,congrArg (fun x : A => x.val ω) hb⟩

-- The two conjugations have identical coefficients on the cyclic orbit.
-- Equality of norms excludes an additional component orthogonal to K.
private lemma compareJ {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)
    {D : ProjectionValuedMeasure ℝ K} (B : BoundedRealization D)
    (hu : ∀ t (x : K), (U B t x : H) = U C t x)
    {J : H ≃ₗᵢ⋆[ℂ] H} {j : K ≃ₗᵢ⋆[ℂ] K}
    (hp : IsPolar H M Ω J (power C (1/2)).graph)
    (hq : IsPolar K A ω j (power B (1/2)).graph)
    (h : N ≤ M) (e : N ≃⋆ₐ[ℂ] A) (hw : (ω : H) = Ω) (ha : Setting K A ω)
    (he : ∀ x v, ((e x).val v : H) = x.val (v : H)) :
    ∀ x : K, (j x : H) = J x := by
  have hd := orbitDense e ha
  have pair (a : N) :
      (((e a).val ω : H), J (((e (star a)).val ω : K) : H)) ∈ (power C (1/2)).graph := by
    rw [he,he,hw]
    exact rootCore hp ⟨a.val,h a.property⟩
  have small (a : N) : ((e a).val ω,j ((e (star a)).val ω)) ∈ (power B (1/2)).graph := by
    rw [map_star]; exact rootCore hq (e a)
  suffices (fun x : K => (j x : H)) = (fun x : K => J x) from congrFun this
  apply hd.equalizer (continuous_subtype_val.comp j.continuous) (J.continuous.comp continuous_subtype_val)
  funext a
  let x := (e a).val ω
  have eq : (fun y : K => ⟪y,j x⟫_ℂ) = fun y : K => ⟪(y : H),J x⟫_ℂ := by
    apply hd.equalizer (continuous_id.inner continuous_const) (continuous_subtype_val.inner continuous_const)
    funext b
    have p := small (star a)
    have q := pair (star a)
    rw [star_star] at p q
    exact mixedCompare C B hu p q (small b) (pair b)
  change (j x : H) = J x
  symm
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
  · rw [J.norm_map,Submodule.norm_coe,Submodule.norm_coe,j.norm_map]
  · rw [← inner_conj_symm, RCLike.conj_re]
    change (⟪(j x : H),J x⟫_ℂ).re = _
    rw [← show ⟪j x,j x⟫_ℂ = ⟪(j x : H),J x⟫_ℂ from congrFun eq (j x)]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (j x)

omit [CompleteSpace H] in
private lemma projectJ {J : H ≃ₗᵢ⋆[ℂ] H} {j : K ≃ₗᵢ⋆[ℂ] K}
    (hj : ∀ x : K, (j x : H) = J x) (x : H) :
    K.starProjection (J x) = J (K.starProjection x) := by
  rw [K.starProjection_apply,K.starProjection_apply,← hj]
  apply congrArg Subtype.val
  apply ext_inner_right ℂ
  intro z
  obtain ⟨y,rfl⟩ := j.surjective z
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,hj,anti_inner J,anti_inner j,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

private lemma rootLift {J : H ≃ₗᵢ⋆[ℂ] H} {j : K ≃ₗᵢ⋆[ℂ] K}
    {R : Set (H × H)} {r : Set (K × K)}
    (hp : IsPolar H M Ω J R) (hq : IsPolar K A ω j r)
    (hj : ∀ x : K, (j x : H) = J x)
    (h : N ≤ M) (e : N ≃⋆ₐ[ℂ] A) (hw : (ω : H) = Ω)
    (he : ∀ x v, ((e x).val v : H) = x.val (v : H))
    (x y : K) (hr : (x,y) ∈ r) : ((x : H),(y : H)) ∈ R := by
  have hs : (x,j y) ∈ S K A ω := by
    rw [hq.2.2.2.2.2.2.2.2]
    exact ⟨(x,y),hr,rfl⟩
  let f (p : K × K) : H × H := (p.1,p.2)
  have hf : Set.MapsTo f (S₀ K A ω) (S₀ H M Ω) := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := (show Function.Surjective e from e.surjective) a
    refine ⟨⟨b.val,h b.property⟩,?_⟩
    change (b.val Ω,star b.val Ω) = (((e b).val ω : H),((star (e b)).val ω : H))
    rw [← map_star,he,he,hw]; rfl
  have ht : ((x : H),(j y : H)) ∈ S H M Ω := hf.closure (by unfold f; fun_prop) hs
  rw [hj,hp.2.2.2.2.2.2.2.2] at ht
  obtain ⟨⟨a,b⟩,hb,eq⟩ := ht
  change (a,J b) = ((x : H),J y) at eq
  rw [← (Prod.mk.inj eq).1,← J.injective (Prod.mk.inj eq).2]
  exact hb

-- Self-adjointness on K turns graph inclusion into a projection identity.
-- Composing the projected square-root graph with itself handles the domain of Δ.
private lemma reduceGraphs {J : H ≃ₗᵢ⋆[ℂ] H} {j : K ≃ₗᵢ⋆[ℂ] K}
    {R : Set (H × H)} {r : Set (K × K)}
    (hp : IsPolar H M Ω J R) (hq : IsPolar K A ω j r)
    (lift : ∀ x y : K, (x,y) ∈ r → ((x : H),(y : H)) ∈ R) :
    (∀ x y : K, (x,y) ∈ r ↔ ((x : H),(y : H)) ∈ R) ∧
    (∀ x y : K, (x,y) ∈ Delta K A ω ↔ ((x : H),(y : H)) ∈ Delta H M Ω) ∧
    ∀ x y : H, (x,y) ∈ Delta H M Ω → (K.starProjection x,K.starProjection y) ∈ Delta H M Ω := by
  let P := K.orthogonalProjectionOnto
  have proj (x y : H) (hr : (x,y) ∈ R) : (P x,P y) ∈ r := by
    rw [hq.2.2.2.2.2.1]
    rintro ⟨a,b⟩ hab
    change ⟪K.orthogonalProjectionOnto x,b⟫_ℂ = ⟪K.orthogonalProjectionOnto y,a⟫_ℂ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rw [hp.2.2.2.2.2.1] at hr
    exact hr _ (lift _ _ hab)
  have dl (x y : K) (hd : (x,y) ∈ Delta K A ω) : ((x : H),(y : H)) ∈ Delta H M Ω := by
    rw [hq.2.2.2.2.2.2.2.1] at hd
    rw [hp.2.2.2.2.2.2.2.1]
    obtain ⟨z,hz,hy⟩ := hd
    exact ⟨z,lift _ _ hz,lift _ _ hy⟩
  have dp (x y : H) (hd : (x,y) ∈ Delta H M Ω) : (P x,P y) ∈ Delta K A ω := by
    rw [hp.2.2.2.2.2.2.2.1] at hd
    rw [hq.2.2.2.2.2.2.2.1]
    obtain ⟨z,hz,hy⟩ := hd
    exact ⟨P z,proj _ _ hz,proj _ _ hy⟩
  refine ⟨fun x y => ⟨lift x y,fun h => ?_⟩,fun x y => ⟨dl x y,fun h => ?_⟩,
    fun x y h => dl _ _ (dp _ _ h)⟩
  · simpa only [P,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using proj _ _ h
  · simpa only [P,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using dp _ _ h

private lemma factors {σ : ℝ → M ≃⋆ₐ[ℂ] M} (hm : Spec.implementsModular H M Ω σ) :
    ∃ (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E)
      (J : H ≃ₗᵢ⋆[ℂ] H), Spec.restrictionData H M Ω σ J (power C (1/2)).graph (U C) ∧
      ∀ t (x : M), U C t (x.val Ω) = (σ t x).val Ω := by
  obtain ⟨E,C,J,hE,hd,_,_,_,hp,_,ho,_,_,_,_,hc,hu⟩ := hm
  rw [hd] at ho
  have hv (t : ℝ) (x : M) : U C t (x.val Ω) = (σ t x).val Ω := by
    rw [hu,mul_apply_eq_comp,mul_apply_eq_comp,← Complex.ofReal_neg]
    change _ = U C t (x.val (U C (-t) Ω))
    rw [fixedVector C ho]
  exact ⟨E,C,J,⟨hp,hc,E,C,hE,hd,rfl,fun t => ⟨rfl,hv t⟩⟩,hv⟩

theorem restrictModular : Spec.restrictModular.{u} := by
  intro H _ _ _ M Ω hs σ hg hm N hn h hi
  obtain ⟨K,comp,A,ω,e,hk,hw,ha,he⟩ := cyclicSpace hs hn h
  obtain ⟨en,es⟩ := C05.normalIso H K N A hn ha.1 e
  obtain ⟨τ,ht,ht'⟩ := tomita K A ω ha
  have eq := restrictKms hs h σ hg hm hi e hw ha he τ ht ht'
  obtain ⟨E,C,J,hC,hU⟩ := factors hm
  obtain ⟨D,B,j,hB,hV⟩ := factors ht'
  have hu (t : ℝ) : ∀ x : K, (U B t x : H) = U C t x := by
    suffices (fun x : K => (U B t x : H)) = fun x : K => U C t x from congrFun this
    apply (orbitDense e ha).equalizer (continuous_subtype_val.comp (U B t).continuous)
      ((U C t).continuous.comp continuous_subtype_val)
    funext a
    change (U B t ((e a).val ω) : H) = U C t ((e a).val ω : H)
    rw [hV,eq,he,he,hw]
    exact (hU t ⟨a.val,h a.property⟩).symm
  have hj := compareJ C B hu hC.1 hB.1 h e hw ha he
  exact ⟨K,comp,A,ω,e,τ,J,j,_,_,U C,U B,hk,hw,ha,he,en,es,ht,ht',eq,hC,hB,hu,hj,
    projectJ hj,reduceGraphs hC.1 hB.1 (rootLift hC.1 hB.1 hj h e hw he)⟩

end IndexGeometry.AN10.D03
