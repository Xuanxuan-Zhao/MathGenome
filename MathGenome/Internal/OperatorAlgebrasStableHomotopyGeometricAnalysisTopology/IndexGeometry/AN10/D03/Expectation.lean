import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Expectation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RestrictModular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.ExpectedInvariant
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MatrixNorm
import Mathlib.Analysis.CStarAlgebra.Hom
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.D03
open Modular.Spec Star.Spec C05.Spec ExpectedInvariant.Spec MatrixNorm.Spec
open scoped InnerProductSpace ComplexOrder
open private closedNorm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositiveLift
open private sandwich sandwich_apply from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TomitaInclusion
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : StarSubalgebra ℂ (Operator H)} {Ω : H}
  {K : Submodule ℂ H} [CompleteSpace K] {A : StarSubalgebra ℂ (Operator K)}
set_option maxHeartbeats 800000

private def cut (K : Submodule ℂ H) [CompleteSpace K] (x : Operator H) : Operator K :=
  K.orthogonalProjectionOnto.comp (x.comp K.subtypeL)

private lemma intertwine (e : N ≃⋆ₐ[ℂ] A)
    (he : ∀ x v, ((e x).val v : H) = x.val (v : H)) (y : N) (v : H) :
    (e y).val (K.orthogonalProjectionOnto v) = K.orthogonalProjectionOnto (y.val v) := by
  apply ext_inner_right ℂ
  intro w
  have hs : ((star (e y).val) w : H) = star y.val (w : H) := by
    simpa only [map_star] using! he (star y) w
  rw [← ContinuousLinearMap.adjoint_inner_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪v, ((star (e y).val) w : H)⟫_ℂ = _
  rw [hs]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

private lemma cut_mem (h : N ≤ M) (e : N ≃⋆ₐ[ℂ] A)
    (he : ∀ x v, ((e x).val v : H) = x.val (v : H))
    {σ τ J j R r U V} {ω : K}
    (D : Spec.restrictionData H M Ω σ J R U)
    (d : Spec.restrictionData K A ω τ j r V)
    (hj : ∀ x : K, (j x : H) = J x)
    (hp : ∀ x, K.starProjection (J x) = J (K.starProjection x))
    (x : M) : cut K x.val ∈ A := by
  let b := sandwich J x.val
  have hb := (D.2.1 b).mpr ⟨x,sandwich_apply J D.1.2.2.2.1 _⟩
  have hc : cut K b ∈ Set.centralizer (A : Set (Operator K)) := by
    rw [Set.mem_centralizer_iff]
    intro a ha
    obtain ⟨y,hy⟩ := e.surjective ⟨a,ha⟩
    rw [← show (e y).val = a from congrArg Subtype.val hy]
    apply ContinuousLinearMap.ext
    intro w
    change (e y).val (K.orthogonalProjectionOnto (b w)) =
      K.orthogonalProjectionOnto (b ((e y).val w))
    rw [intertwine e he,he]
    exact congrArg (fun T : Operator H => K.orthogonalProjectionOnto (T w))
      (Set.mem_centralizer_iff.mp hb _ (h y.property))
  obtain ⟨z,hz⟩ := (d.2.1 _).mp hc
  suffices cut K x.val = z.val by rw [this]; exact z.property
  apply ContinuousLinearMap.ext
  intro w
  apply j.injective
  have hi := d.1.2.2.2.1
  have hzw := hz (j w)
  rw [hi] at hzw
  rw [← hzw]
  apply Subtype.ext
  rw [hj]
  change J (K.starProjection (x.val w)) = K.starProjection (b (j w))
  rw [← hp,hj,sandwich_apply J D.1.2.2.2.1,D.1.2.2.2.1]

private lemma normalCut (F : M →ₗ[ℂ] A) (hf : ∀ x, (F x).val = cut K x.val) :
    isNormal H K M A F := by
  let lift (x : Vectors K) : Vectors H :=
    ⟨fun i => (x i : H), (lp.memℓp x).mono' (fun _ => le_rfl)⟩
  let : TopologicalSpace M := .induced Subtype.val (ultraweak H)
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro p
  have hv : @Continuous M (Operator H) (.induced Subtype.val (ultraweak H)) (ultraweak H)
      Subtype.val := continuous_induced_dom
  unfold ultraweak at hv
  have hc := continuous_pi_iff.mp (continuous_induced_rng.mp hv) (lift p.1,lift p.2)
  refine hc.congr fun x => tsum_congr fun i => ?_
  change ⟪(p.2 i : H), x.val (p.1 i)⟫_ℂ = ⟪p.2 i, (F x).val (p.1 i)⟫_ℂ
  rw [hf]
  exact (K.inner_orthogonalProjectionOnto_eq_of_mem_left _ _).symm

private lemma reflectPositive {B L : Type u} [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (π : Representation B L) (hi : Function.Injective π) (b : B)
    (hp : 0 ≤ π b) : Positive B b := by
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  apply (C02.Positivity.starSquare _ _).mpr
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
  exact (NonUnitalStarAlgHom.map_le_map_iff π hi).mp (by rw [map_zero]; exact hp)

private lemma cutPositive (e : N ≃⋆ₐ[ℂ] A)
    (hn : isVonNeumann H N) (x : Operator H) (y : N)
    (hy : (e y).val = cut K x) (hx : 0 ≤ x) : 0 ≤ y.val := by
  let : IsClosed (N : Set (Operator H)) := closedNorm N hn
  let : CStarAlgebra N := {}
  let π := (A.subtype.comp e.toStarAlgHom).toNonUnitalStarAlgHom
  have hi : Function.Injective π := fun _ _ h => e.injective (Subtype.ext h)
  suffices hh : Positive N y by
    obtain ⟨z,hz⟩ := (C02.Positivity.starSquare _ _).mp hh
    rw [hz]
    exact star_mul_self_nonneg z.val
  apply reflectPositive π hi
  change 0 ≤ (e y).val
  rw [hy,ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff_complex]
  intro v
  simp only [cut,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact (ContinuousLinearMap.isPositive_iff_complex x).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hx) v

private lemma matrixPositive [IsClosed (M : Set (Operator H))]
    [IsClosed (N : Set (Operator H))] (e : N ≃⋆ₐ[ℂ] A)
    (E : M →ₗ[ℂ] N) (hc : ∀ x, (e (E x)).val = cut K x.val) :
    letI : CStarAlgebra M := {}
    letI : CStarAlgebra N := {}
    Expectation.Spec.CompletelyPositive M N E := by
  let : CStarAlgebra M := {}
  let : CStarAlgebra N := {}
  let := CStarAlgebra.spectralOrder M
  let := CStarAlgebra.spectralOrderedRing M
  let := CStarAlgebra.spectralOrder N
  let := CStarAlgebra.spectralOrderedRing N
  intro n X hx
  let π := (A.subtype.comp e.toStarAlgHom).toNonUnitalStarAlgHom
  have hi : Function.Injective π := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨ρ,_,hr,_⟩ := MatrixNorm.action M H M.subtype.toNonUnitalStarAlgHom
    (fun _ _ h => Subtype.ext h) n
  obtain ⟨τ,ht,hs,_⟩ := MatrixNorm.action N K π hi n
  have hρ : 0 ≤ ρ X := by
    obtain ⟨Y,hy⟩ := (C02.Positivity.starSquare _ _).mp hx
    rw [hy,map_mul,map_star]
    exact star_mul_self_nonneg _
  apply reflectPositive τ ht
  rw [ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff_complex]
  intro v
  let w : Power n H := WithLp.toLp 2 fun i => (v i : H)
  have eq : ⟪τ (X.map E) v,v⟫_ℂ = ⟪ρ X w,w⟫_ℂ := by
    simp only [PiLp.inner_apply,hr,hs,sum_inner]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ⟪(e (E (X i j))).val (v j),v i⟫_ℂ = ⟪(X i j).val (v j),(v i : H)⟫_ℂ
    rw [hc]
    exact K.inner_orthogonalProjectionOnto_eq_of_mem_right _ _
  rw [eq]
  exact (ContinuousLinearMap.isPositive_iff_complex _).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hρ) w

private lemma construct (hs : Setting H M Ω) (hn : isVonNeumann H N)
    (h : N ≤ M) (e : N ≃⋆ₐ[ℂ] A) (ω : K) (hw : (ω : H) = Ω)
    (he : ∀ x v, ((e x).val v : H) = x.val (v : H))
    (hnorm : isNormal K H A N e.symm.toAlgEquiv.toLinearEquiv.toLinearMap)
    (hm : ∀ x : M, cut K x.val ∈ A) :
    ∃ E, Spec.expectationConditions h Ω E ∧
      ∃ (_ : IsClosed (M : Set (Operator H))) (_ : IsClosed (N : Set (Operator H))),
        letI : CStarAlgebra M := {}
        letI : CStarAlgebra N := {}
        Expectation.Spec.CompletelyPositive M N E := by
  let F : M →ₗ[ℂ] A :=
    { toFun := fun x => ⟨_,hm x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro v
        exact map_add K.orthogonalProjectionOnto (x.val v) (y.val v)
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro v
        exact map_smul K.orthogonalProjectionOnto c (x.val v) }
  let E := e.symm.toAlgEquiv.toLinearEquiv.toLinearMap.comp F
  have hc (x : M) : (e (E x)).val = cut K x.val :=
    congrArg Subtype.val (e.apply_symm_apply (F x))
  have einj : Function.Injective e := e.injective
  have fixN (y : N) : E ⟨y.val,h y.property⟩ = y := by
    apply einj
    apply Subtype.ext
    rw [hc]
    apply ContinuousLinearMap.ext
    intro w
    change K.orthogonalProjectionOnto (y.val w) = _
    rw [← he,K.orthogonalProjectionOnto_mem_subspace_eq_self]
  refine ⟨E,⟨?_,fixN 1,fun x => cutPositive e hn _ _ (hc x),fixN,?_,?_⟩,?_⟩
  · exact @Continuous.comp M A N (.induced Subtype.val (ultraweak H)) (.induced Subtype.val (ultraweak K)) (.induced Subtype.val (ultraweak H)) F e.symm hnorm (normalCut F (fun _ => rfl))
  · intro y x
    constructor
    · apply einj
      rw [map_mul e]
      apply Subtype.ext
      change (e _).val = (e y).val * (e (E x)).val
      rw [hc,hc]
      exact ContinuousLinearMap.ext fun w => (intertwine e he y (x.val w)).symm
    · apply einj
      rw [map_mul e]
      apply Subtype.ext
      change (e _).val = (e (E x)).val * (e y).val
      rw [hc,hc]
      apply ContinuousLinearMap.ext
      intro w
      change K.orthogonalProjectionOnto (x.val (y.val w)) =
        K.orthogonalProjectionOnto (x.val ((e y).val w))
      rw [he]
  · intro x
    change ⟪Ω,(E x).val Ω⟫_ℂ = ⟪Ω,x.val Ω⟫_ℂ
    rw [← hw,← he,hc]
    exact K.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  · let : IsClosed (M : Set (Operator H)) := closedNorm M hs.1
    let : IsClosed (N : Set (Operator H)) := closedNorm N hn
    exact ⟨inferInstance,inferInstance,matrixPositive e E hc⟩

private def included (h : N ≤ M) (E : M →ₗ[ℂ] N) : M →ₗ[ℂ] M where
  toFun x := ⟨(E x).val,h (E x).property⟩
  map_add' x y := Subtype.ext (congrArg (fun z : N => z.val) (map_add E x y))
  map_smul' c x := Subtype.ext (congrArg (fun z : N => z.val) (map_smul E c x))

private lemma algebraic (h : N ≤ M) (E : M →ₗ[ℂ] N)
    (hp : Spec.expectationConditions h Ω E) :
    preserves (N.comap M.subtype) Ω (included h E) := by
  refine ⟨fun x => (E x).property,?_,hp.2.2.2.2.2⟩
  intro y hy x
  obtain ⟨l,r⟩ := hp.2.2.2.2.1 ⟨y.val,hy⟩ x
  exact ⟨Subtype.ext (congrArg (fun z : N => z.val) l),Subtype.ext (congrArg (fun z : N => z.val) r)⟩

theorem expectation : Spec.expectation.{u} := by
  intro H _ _ _ M Ω hs σ hg hu N hn h B
  have aux (E : M →ₗ[ℂ] N) (hp : Spec.expectationConditions h Ω E) :=
    ExpectedInvariant.expectedInvariant H M Ω hs B (included h E) (algebraic h E hp)
  have build (inv : ∀ t, σ t '' (B : Set M) = (B : Set M)) :
      ∃ E, Spec.expectationConditions h Ω E ∧
        ∃ (_ : IsClosed (M : Set (Operator H))) (_ : IsClosed (N : Set (Operator H))),
          letI : CStarAlgebra M := {}
          letI : CStarAlgebra N := {}
          Expectation.Spec.CompletelyPositive M N E := by
    have hi (t : ℝ) (x : N) : (σ t ⟨x.val,h x.property⟩).val ∈ N := by
      change σ t ⟨x.val,h x.property⟩ ∈ (B : Set M)
      exact (inv t).le ⟨_,x.property,rfl⟩
    obtain ⟨K,cK,A,ω,e,τ,J,j,R,r,U,V,_,hw,_,he,_,hnorm,_,_,_,D,d,_,hj,hp,_⟩ :=
      restrictModular H M Ω hs σ hg hu N hn h hi
    exact construct hs hn h e ω hw he hnorm (cut_mem h e he D d hj hp)
  constructor
  · constructor
    · rintro ⟨E,hE⟩
      exact (aux E hE).2.2 σ hg hu
    · intro inv
      obtain ⟨E,hE,_⟩ := build inv
      exact ⟨E,hE⟩
  · intro E hE
    have uniq (F) (hf : Spec.expectationConditions h Ω F) : F = E := by
      have eq := (aux E hE).2.1 _ (algebraic h F hf)
      exact LinearMap.ext fun x => Subtype.ext (congrArg (fun z : M => z.val) (LinearMap.congr_fun eq x))
    refine ⟨uniq,(aux E hE).1,?_⟩
    obtain ⟨F,hf,cp⟩ := build ((aux E hE).2.2 σ hg hu)
    rwa [← uniq F hf]

end IndexGeometry.AN10.D03
