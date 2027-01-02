import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.TypeI
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.NormalImage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.TypeSplitting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MatrixUnits
import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.Unbounded
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C06
open IndexGeometry.AN10.Star Projections HilbertTensor
open scoped InnerProductSpace
open private supports under under' from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.ProjectionDefinition
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {p q r : Operator K}

private abbrev Ran (p : Operator K) := LinearMap.range p.toLinearMap

private lemma ranComplete (hp : isProjection K ⊤ p) : CompleteSpace (Ran p) :=
  (ContinuousLinearMap.IsIdempotentElem.isClosed_range (p := p) hp.2.2).completeSpace_coe

private lemma fixes (hp : isProjection K ⊤ p) (a : Ran p) : p a = a := by
  obtain ⟨_,x,rfl⟩ := a
  exact DFunLike.congr_fun hp.2.2 x

private lemma restrictPartial (h : equivalent K ⊤ p r) (hr : subprojection K ⊤ r q) :
    ∃ T : Ran p →L[ℂ] Ran q, Function.Injective T ∧ (Function.Surjective T → r = q) := by
  obtain ⟨hp,ha,v,_,hi,hf⟩ := h
  have hv : r * v = v := by rw [← hf,mul_assoc,hi,supports hp hi]
  have mem (x : Ran p) : v x ∈ Ran q :=
    hr.2.2 (show v x ∈ Set.range (fun y => r y) from ⟨v x,DFunLike.congr_fun hv x.val⟩)
  let T := (v.comp (Ran p).subtypeL).codRestrict (Ran q) mem
  have ht (x : Ran p) : (T x).val = v x := rfl
  refine ⟨T,?_,?_⟩
  · intro x y e
    have aux (a : Ran p) : star v (T a).val = a.val :=
      (DFunLike.congr_fun hi a.val).trans (fixes hp a)
    exact Subtype.ext (by rw [← aux x,e,aux])
  · intro hs
    suffices r * q = q by rw [← this,under' hr]
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨a,ea⟩ := hs (q.rangeRestrict x)
    have he : v a = q x := congrArg Subtype.val ea
    change r (q x) = q x
    rw [← he]
    exact DFunLike.congr_fun hv a.val

private lemma extendRange (hp : isProjection K ⊤ p) (hq : isProjection K ⊤ q)
    (T : Ran p →ₗᵢ[ℂ] Ran q) :
    ∃ r, subprojection K ⊤ r q ∧ equivalent K ⊤ p r ∧ (r = q ↔ Function.Surjective T) := by
  let v : Operator K := (Ran q).subtypeL.comp (T.toContinuousLinearMap.comp p.rangeRestrict)
  have hi : star v * v = p := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change ⟪y,ContinuousLinearMap.adjoint v (v x)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    calc
      _ = ⟪p y,p x⟫_ℂ := T.inner_map_map (p.rangeRestrict y) (p.rangeRestrict x)
      _ = ⟪y,star p (p x)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right p y (p x)).symm
      _ = _ := by rw [hp.2.1, show p (p x) = p x from DFunLike.congr_fun hp.2.2 x]
  let r := v * star v
  have hr : isProjection K ⊤ r := by
    refine ⟨by simp,by simp [r],?_⟩
    unfold r
    rw [← mul_assoc,mul_assoc v (star v),hi,supports hp hi]
  have hsub : subprojection K ⊤ r q := by
    refine ⟨hr,hq,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (T (p.rangeRestrict (star v x))).property
  refine ⟨r,hsub,⟨hp,hr,v,by simp,hi,rfl⟩,?_,?_⟩
  · intro he y
    refine ⟨p.rangeRestrict (star v y.val),Subtype.ext ?_⟩
    change r y = y
    rw [he,fixes hq]
  · intro hs
    have hv : r * v = v := by unfold r; rw [mul_assoc,hi,supports hp hi]
    have e : r * q = q := by
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨a,ha⟩ := hs (q.rangeRestrict x)
      have he : v a = q x := by
        change (T (p.rangeRestrict a)).val = q x
        rw [show p.rangeRestrict a = a from Subtype.ext (fixes hp a),ha]
        rfl
      change r (q x) = q x
      rw [← he]
      exact DFunLike.congr_fun hv a.val
    exact (under' hsub).symm.trans e

private lemma rangeBound {I J : Type u} (b : HilbertBasis I ℂ (Ran p))
    (c : HilbertBasis J ℂ (Ran q)) (h : subequivalent K ⊤ p q) :
    Cardinal.mk I ≤ Cardinal.mk J := by
  obtain ⟨r,hr,he⟩ := h
  have := ranComplete he.1
  have := ranComplete hr.2.1
  obtain ⟨T,hi,_⟩ := restrictPartial he hr
  exact ExpandedFA.Unbounded.hilbertBasis_card_le_of_injective b c T hi

theorem projectionDimension : Spec.projectionDimension.{u} := by
  intro K _ _ _ p q hp hq I J b c
  have := ranComplete hp
  have := ranComplete hq
  refine ⟨⟨?_,?_⟩,rangeBound b c,?_⟩
  · intro h
    exact le_antisymm (rangeBound b c ⟨q,⟨hq,hq,Set.Subset.rfl⟩,h⟩)
      (rangeBound c b ⟨p,⟨hp,hp,Set.Subset.rfl⟩,(projectionLaws K ⊤).2.1 p q h⟩)
  · intro h
    obtain ⟨e⟩ := Cardinal.eq.mp h
    have hv := c.orthonormal.comp e e.injective
    have hr : Set.range (c ∘ e) = Set.range c := e.surjective.range_comp _
    let d := HilbertBasis.mk hv (by rw [hr,c.dense_span])
    let T := b.repr.trans d.repr.symm
    obtain ⟨r,_,he,hs⟩ := extendRange hp hq T.toLinearIsometry
    rwa [← hs.mpr T.surjective]
  · rintro ⟨e⟩
    let T := (c.orthonormal.comp e e.injective).orthogonalFamily.linearIsometry
    obtain ⟨r,hr,he,_⟩ := extendRange hp hq (T.comp b.repr.toLinearIsometry)
    exact ⟨r,hr,he⟩

private lemma shiftRange {E I : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Infinite I] (b : HilbertBasis I ℂ E) :
    ∃ T : E →ₗᵢ[ℂ] E, ¬ Function.Surjective T := by
  classical
  obtain ⟨e⟩ := Cardinal.eq.mp (show Cardinal.mk (Option I) = Cardinal.mk I by
    rw [Cardinal.mk_option,Cardinal.add_one_eq (Cardinal.aleph0_le_mk I)])
  let j := fun i : I => e (some i)
  have hj : Function.Injective j := e.injective.comp (fun _ _ h => Option.some.inj h)
  have ho := (b.orthonormal.comp j hj).orthogonalFamily
  let T := ho.linearIsometry.comp b.repr.toLinearIsometry
  have ht (i : I) : T (b i) = b (j i) := by
    change ho.linearIsometry (b.repr (b i)) = _
    rw [b.repr_self,ho.linearIsometry_apply_single,LinearIsometry.toSpanSingleton_apply,one_smul]
    rfl
  refine ⟨T,fun hs => ?_⟩
  obtain ⟨x,hx⟩ := hs (b (e none))
  have hz : x = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    rw [b.repr_apply_apply,← T.inner_map_map,ht,hx]
    exact b.orthonormal.2 (show j i ≠ e none from fun h => (by have : some i = none := e.injective h; contradiction))
  have h := b.orthonormal.1 (e none)
  rw [← hx,hz,map_zero,norm_zero] at h
  exact zero_ne_one h

theorem finiteProjection : Spec.finiteProjection.{u} := by
  intro K _ _ _ p hp
  have := ranComplete hp
  constructor
  · intro hf
    obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ (Ran p)
    cases finite_or_infinite w with
    | inl h =>
      let := Fintype.ofFinite w
      exact FiniteDimensional.of_finite_basis b.toOrthonormalBasis.toBasis h
    | inr h =>
      obtain ⟨T,ht⟩ := shiftRange b
      obtain ⟨r,hr,he,hs⟩ := extendRange hp hp T
      exact (ht (hs.mp (hf.2 r hr he))).elim
  · intro hd
    refine ⟨hp,fun q hq he => ?_⟩
    obtain ⟨T,hi,hs⟩ := restrictPartial he hq
    exact hs (LinearMap.surjective_of_injective (f := T.toLinearMap) hi)

private lemma spatialEquiv {H L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (M : StarSubalgebra ℂ (Operator H)) (U : Tensor K L ≃ₗᵢ[ℂ] H)
    (y : L) (hy : y ≠ 0)
    (h : ∀ x : Operator H, x ∈ M ↔ ∃ X : Operator K, ∀ z, x (U z) = U (amp L X z)) :
    ∃ e : M ≃⋆ₐ[ℂ] (⊤ : StarSubalgebra ℂ (Operator K)),
      ∀ (x : M) z, x.val (U z) = U (amp L (e x).val z) := by
  choose f hf using fun x : M => (h x.val).mp x.property
  let T : K →L[ℂ] H := U.toContinuousLinearEquiv.toContinuousLinearMap.comp (simpleLeft y)
  have ti (a b : K) : ⟪T a,T b⟫_ℂ = ⟪a,b⟫_ℂ * ⟪y,y⟫_ℂ :=
    (U.inner_map_map (simple a y) (simple b y)).trans (productInner K L a b y y)
  have inj : Function.Injective T := by
    intro a b e
    apply ext_inner_left ℂ
    intro v
    apply mul_right_cancel₀ (inner_self_ne_zero (𝕜 := ℂ) |>.mpr hy)
    rw [← ti,← ti,e]
  have ht (x : M) (a : K) : T (f x a) = x.val (T a) := by
    change U (simple (f x a) y) = x.val (U (simple a y))
    rw [hf,amp_simple]
  let g : M → (⊤ : StarSubalgebra ℂ (Operator K)) := fun x => ⟨f x,by simp⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x w e
      have eq : f x = f w := congrArg Subtype.val e
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro a
      obtain ⟨z,rfl⟩ := U.surjective a
      rw [hf,hf,eq]
    · intro X
      let A := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((amp L X.val).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      have ha (z) : A (U z) = U (amp L X.val z) := by
        change U (amp L X.val (U.symm (U z))) = _
        rw [U.symm_apply_apply]
      let x : M := ⟨A,(h A).mpr ⟨X.val,ha⟩⟩
      refine ⟨x,Subtype.ext (ContinuousLinearMap.ext fun a => inj ?_)⟩
      change T (f x a) = T (X.val a)
      rw [ht]
      change A (U (simple a y)) = U (simple (X.val a) y)
      rw [ha,amp_simple]
  let e : M ≃⋆ₐ[ℂ] (⊤ : StarSubalgebra ℂ (Operator K)) :=
    { Equiv.ofBijective g bij with
      map_add' := by
        intro x w
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro a
        apply inj
        change T (f (x+w) a) = T (f x a + f w a)
        rw [map_add,ht,ht,ht]
        rfl
      map_mul' := by
        intro x w
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro a
        apply inj
        change T (f (x*w) a) = T (f x (f w a))
        rw [ht,ht,ht]
        rfl
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro a
        apply inj
        change T (f (c • x) a) = T (c • f x a)
        rw [map_smul,ht,ht]
        rfl
      map_star' := by
        intro x
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro a
        apply ext_inner_left ℂ
        intro b
        change ⟪b,f (star x) a⟫_ℂ = ⟪b,ContinuousLinearMap.adjoint (f x) a⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right]
        apply mul_right_cancel₀ (inner_self_ne_zero (𝕜 := ℂ) |>.mpr hy)
        rw [← ti,← ti,ht,ht]
        exact ContinuousLinearMap.adjoint_inner_right x.val (T b) (T a) }
  exact ⟨e,hf⟩

theorem typeIModel : Spec.typeIModel.{u} := by
  intro H _ _ _ M hm ht
  obtain ⟨p,hp⟩ := (factorTypes H M hm).1.mp ht
  obtain ⟨I,_,U,_,_,_,_,h⟩ := MatrixUnits.model H M hm p hp
  have hc : CompleteSpace (Ran p) :=
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range (p := p) hp.1.2.2).completeSpace_coe
  have ex : ∃ x, p x ≠ 0 := by
    by_contra! hzero
    exact hp.2.1 (ContinuousLinearMap.ext hzero)
  obtain ⟨x,hx⟩ := ex
  let y : Ran p := ⟨p x,x,rfl⟩
  have hy : y ≠ 0 := fun e => hx (congrArg Subtype.val e)
  obtain ⟨e,he⟩ := spatialEquiv M U y hy h
  have htop : C05.isVonNeumann (Scalar I) ⊤ :=
    @isClosed_univ _ (C05.wot (Scalar I))
  obtain ⟨hn,hn'⟩ := C05.normalIso H (Scalar I) M ⊤ hm.1 htop e
  exact ⟨I,Ran p,_,_,hc,U,e,hn,hn',he⟩

end IndexGeometry.AN10.C06
