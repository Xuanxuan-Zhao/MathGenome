import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.GroupCstar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.Integrated
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RegularFaithful
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Completion
import Mathlib.Algebra.Module.TransferInstance

noncomputable section
namespace IndexGeometry.AN10.C04.GroupCstar
open MeasureTheory Haar.Spec
open scoped InnerProductSpace
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {μ : Measure G} (hμ : LeftHaar μ)
    {m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1}
    {j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1} (L : Laws μ m j)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev Forms (μ : Measure G)
    (m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1)
    (j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1) (H : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  {R : ScalarLp μ 1 →L[ℂ] H →L[ℂ] H //
    (∀ f, R (j f) = (R f).adjoint) ∧
    (∀ f g, R (m f g) = (R f).comp (R g)) ∧
    Dense (Submodule.span ℂ (Set.range fun p : ScalarLp μ 1 × H => R p.1 p.2) : Set H)}

include hμ L in
private lemma forms :
    ∃ e : Representation G H ≃ Forms μ m j H, ∀ U,
      (∀ f, Evaluates μ U.val f ((e U).val f)) ∧
      (∀ (f : ScalarLp μ 1) x, Integrable (fun t => f t • U.val t x) μ) ∧
      ∀ f, ‖(e U).val f‖ ≤ ‖f‖ := by
  obtain ⟨e,he⟩ := integrated μ hμ L.i L.c L.a m j L.hd L.rep L.cv L.ad L.mi L.ji (H := H)
  exact ⟨e,fun U => ⟨fun f x => ((he U).1 f x).2, fun f x => ((he U).1 f x).1,
    (he U).2.2⟩⟩

private def reg (hμ : LeftHaar μ) : Representation G (ScalarLp μ 2) :=
  ⟨leftRegular μ hμ, (convolution.1 μ hμ 2 (by simp)).2⟩

private def regularModel (hμ : LeftHaar μ) : Model G :=
  { H := ScalarLp μ 2, U := reg hμ }

include hμ L in
private lemma family :
    ∃ R : ∀ X : Model G, Forms μ m j X.H,
      (∀ X f, Evaluates μ X.U.val f ((R X).val f)) ∧
      (∀ X f, ‖(R X).val f‖ ≤ ‖f‖) ∧
      ∀ f, full μ f = ⨆ X, ‖(R X).val f‖ := by
  choose e he using fun X : Model G => forms hμ L (H := X.H)
  let R := fun X => e X X.U
  refine ⟨R, fun X => (he X X.U).1, fun X => (he X X.U).2.2, fun f => ?_⟩
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨X,T,hT,rfl⟩
    have eq : (R X).val f = T :=
      ContinuousLinearMap.ext fun x => ((he X X.U).1 f x).trans (hT x).symm
    exact ⟨X,congrArg norm eq⟩
  · rintro ⟨X,rfl⟩
    exact ⟨X,_,(he X X.U).1 f,rfl⟩

private lemma transport (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (D : Type u) (e : D ≃ K) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E),
      Nonempty (E ≃ₗᵢ[ℂ] K) := by
  letI := e.addCommGroup
  let a := e.addEquiv
  letI := a.module ℂ
  let b := a.linearEquiv ℂ
  letI := NormedAddCommGroup.induced D K b b.injective
  letI := InnerProductSpace.induced b
  let c : D ≃ₗᵢ[ℂ] K := { b with norm_map' := fun _ => rfl }
  exact ⟨D, _, _, c.toIsometryEquiv.completeSpace_iff.mpr inferInstance, ⟨c⟩⟩

private lemma cyclic (U : Representation G H) (x : H) :
    ∃ (X : Model G) (J : X.H →ₗᵢ[ℂ] H) (y : X.H), J y = x ∧
      ∀ t z, J (X.U.val t z) = U.val t (J z) := by
  let S := Submodule.span ℂ (Set.range fun t => U.val t x)
  let K := S.topologicalClosure
  have hclosed : IsClosed (K : Set H) := S.isClosed_topologicalClosure
  letI : CompleteSpace K := hclosed.completeSpace_coe
  have hx : x ∈ K := S.le_topologicalClosure (Submodule.subset_span ⟨1, by simp⟩)
  have stable (t : G) (z : K) : U.val t z.val ∈ K := by
    refine closure_minimal (s := (S : Set H)) (t := (U.val t) ⁻¹' (K : Set H))
      ?_ (hclosed.preimage (U.val t).continuous) z.property
    change S ≤ K.comap (U.val t).toLinearEquiv.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact S.le_topologicalClosure (Submodule.subset_span ⟨t*s, by simp⟩)
  let coeff := fun z : K => fun t => ⟪z.val, U.val t x⟫_ℂ
  have hi : Function.Injective coeff := by
    intro z w h
    let A := innerSL ℂ (z.val - w.val)
    have hk : K ≤ A.ker := by
      apply S.topologicalClosure_minimal _ A.isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      change ⟪z.val - w.val, U.val t x⟫_ℂ = 0
      rw [inner_sub_left, sub_eq_zero]
      exact congrFun h t
    apply Subtype.ext
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪z.val-w.val,z.val-w.val⟫_ℂ = 0 from
      hk (K.sub_mem z.property w.property)))
  obtain ⟨D,ng,ip,cs,⟨e⟩⟩ := transport K (Set.range coeff) (Equiv.ofInjective coeff hi).symm
  let J : D →ₗᵢ[ℂ] H := K.subtypeₗᵢ.comp e.toLinearIsometry
  let V (t : G) : D →ₗᵢ[ℂ] D :=
    e.symm.toLinearIsometry.comp (show D →ₗᵢ[ℂ] K from
      { toLinearMap := ((U.val t).toLinearIsometry.comp J).toLinearMap.codRestrict K
          (fun z => stable t (e z))
        norm_map' := fun z => ((U.val t).toLinearIsometry.comp J).norm_map z })
  have hv (t : G) (z : D) : J (V t z) = U.val t (J z) := by
    change (e (e.symm (⟨_,stable t (e z)⟩ : K))).val = _
    rw [e.apply_symm_apply]
    rfl
  let W (t : G) := LinearIsometryEquiv.ofSurjective (V t) (by
    intro z
    exact ⟨V t⁻¹ z, J.injective (by rw [hv,hv]; simp)⟩)
  let P : UnitaryRep G D :=
    { toFun := W
      map_one' := LinearIsometryEquiv.ext fun z => J.injective (by
        change J (V 1 z) = J z
        rw [hv]; simp)
      map_mul' := fun s t => LinearIsometryEquiv.ext fun z => J.injective (by
        change J (V (s*t) z) = J (V s (V t z))
        rw [hv,hv,hv]; simp) }
  have hp : StronglyContinuous P := by
    intro z
    apply J.isometry.isEmbedding.continuous_iff.mpr
    change Continuous (fun t => J (V t z))
    simp_rw [hv]
    exact U.property _
  refine ⟨{ H := D, U := ⟨P,hp⟩ },J,e.symm ⟨x,hx⟩,?_,hv⟩
  change (e (e.symm ⟨x,hx⟩)).val = x
  rw [e.apply_symm_apply]

include hμ L in
private lemma dominates (U : Representation G H) (f : ScalarLp μ 1) (T : H →L[ℂ] H)
    (hT : Evaluates μ U.val f T) : ‖T‖ ≤ full μ f := by
  obtain ⟨R,he,hb,hs⟩ := family hμ L
  have le (X : Model G) : ‖(R X).val f‖ ≤ full μ f := by
    rw [hs]
    exact le_ciSup (show BddAbove (Set.range fun X => ‖(R X).val f‖) from
      ⟨‖f‖,by rintro _ ⟨Y,rfl⟩; exact hb Y f⟩) X
  apply T.opNorm_le_bound ((norm_nonneg _).trans (le (regularModel hμ)))
  intro x
  obtain ⟨X,J,y,rfl,hJ⟩ := cyclic U x
  have eq : T (J y) = J ((R X).val f y) := by
    rw [hT, he, ← J.integral_comp_comm]
    simp_rw [map_smul,hJ]
  rw [eq,J.norm_map,J.norm_map]
  exact ((R X).val f).le_of_opNorm_le (le X) y

private abbrev ringL (L : Laws μ m j) : NonUnitalRing (ScalarLp μ 1) :=
  { (inferInstance : AddCommGroup (ScalarLp μ 1)) with
    mul := fun x y => m x y
    mul_assoc := L.assoc
    zero_mul := fun x => by change m 0 x = 0; simp
    mul_zero := fun x => map_zero (m x)
    left_distrib := fun x y z => map_add (m x) y z
    right_distrib := fun x y z => by change m (x+y) z = _; rw [map_add]; rfl }

private abbrev starL (L : Laws μ m j) :
    letI := ringL L
    StarRing (ScalarLp μ 1) :=
  letI := ringL L
  { star := j
    star_involutive := L.inv
    star_mul := L.rev
    star_add := map_add j }

private abbrev asHom (L : Laws μ m j) (R : Forms μ m j H) :
    letI := ringL L
    letI := starL L
    letI : Star (ScalarLp μ 1) := ⟨j⟩
    ScalarLp μ 1 →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  letI := ringL L
  letI := starL L
  letI : Star (ScalarLp μ 1) := ⟨j⟩
  { toFun := R.val
    map_zero' := map_zero R.val
    map_add' := map_add R.val
    map_smul' := map_smul R.val
    map_mul' := R.property.2.1
    map_star' := R.property.1 }

private def bundle (L : Laws μ m j) {B : Type w} [NonUnitalCStarAlgebra B] :
    letI := ringL L
    letI := starL L
    letI : Star (ScalarLp μ 1) := ⟨j⟩
    ∀ p : ScalarLp μ 1 →⋆ₙₐ[ℂ] B, Function.Injective p → DenseRange p →
      (∀ f, ‖p f‖ ≤ ‖f‖) → Inclusion μ m j B := by
  letI := ringL L
  letI := starL L
  letI : Star (ScalarLp μ 1) := ⟨j⟩
  intro p hi hd hb
  let l : ScalarLp μ 1 →ₗ[ℂ] B :=
    { toFun := p, map_add' := map_add p, map_smul' := map_smul p }
  refine ⟨l.mkContinuous 1 (fun f => by rw [one_mul]; exact hb f),hi,hd,
    map_mul p,map_star p,hb,fun x => ?_⟩
  change ‖p (star x * x)‖ = ‖p x‖ ^ 2
  rw [map_mul,map_star,CStarRing.norm_star_mul_self,sq]

include hμ in
private lemma laws : ∃ m j, Nonempty (Laws μ m j) := by
  obtain ⟨i,c,a,m,j,_,hd,rep,cv,ad,_,_,mi,ji,ha,_,_,iv,rv,_⟩ := convolution.2 μ hμ
  exact ⟨m,j,⟨⟨i,c,a,hd,rep,cv,ad,mi,ji,ha,iv,rv⟩⟩⟩

theorem construction : Spec.construction.{u} := by
  intro G _ _ _ _ _ μ hμ
  obtain ⟨m,j,⟨L⟩⟩ := laws hμ
  refine ⟨m,j,⟨L⟩,?_⟩
  letI := ringL L
  letI := starL L
  letI : Star (ScalarLp μ 1) := ⟨j⟩
  letI : IsScalarTower ℂ (ScalarLp μ 1) (ScalarLp μ 1) :=
    ⟨fun r x y => by change m (r • x) y = r • m x y; rw [map_smul]; rfl⟩
  letI : SMulCommClass ℂ (ScalarLp μ 1) (ScalarLp μ 1) :=
    ⟨fun r x y => (map_smul (m x) r y).symm⟩
  letI : StarModule ℂ (ScalarLp μ 1) := ⟨fun r x => map_smulₛₗ j r x⟩
  obtain ⟨R,he,hb,hs⟩ := family hμ L
  let E := fun X : Model G => X.H →L[ℂ] X.H
  let ρ : ∀ X : Model G, ScalarLp μ 1 →⋆ₙₐ[ℂ] E X := fun X => asHom L (R X)
  let Y := regularModel hμ
  letI : Nonempty (Model G) := ⟨Y⟩
  have hi : Function.Injective (ρ Y) := by
    intro f g eq
    apply RegularFaithful.injective μ hμ
    funext x
    exact (he Y f x).symm.trans ((DFunLike.congr_fun eq x).trans (he Y g x))
  have bdd (f) : BddAbove (Set.range fun X => ‖ρ X f‖) :=
    ⟨‖f‖, by rintro _ ⟨X,rfl⟩; exact hb X f⟩
  obtain ⟨B,ib,b,bi,bd,bn,_⟩ := Completion.construction _ _ E ρ bdd
    (fun _ _ h => hi (h Y))
  obtain ⟨C,ic,c,ci,cd,cn,_⟩ := Completion.construction (ScalarLp μ 1) Unit
    (fun _ => E Y) (fun _ => ρ Y) (fun f => by simp) (fun _ _ h => hi (h ()))
  have cn' (f) : ‖c f‖ = ‖ρ Y f‖ := by simpa using cn f
  have bb (f) : ‖b f‖ ≤ ‖f‖ := (bn f).le.trans (ciSup_le (fun X => hb X f))
  have cb (f) : ‖c f‖ ≤ ‖b f‖ := by
    rw [cn',bn]
    exact le_ciSup (bdd f) Y
  obtain ⟨q,hq,eq⟩ := Completion.comparison _ B b bd C c cd cb
  exact ⟨B,ib,bundle L b bi bd bb,C,ic,bundle L c ci cd (fun f => (cb f).trans (bb f)),
    q,hq,eq,fun f => (bn f).trans (hs f).symm,fun f => ⟨_,he Y f,cn' f⟩⟩

private lemma denseForms {A : Type*} (R : A → H →L[ℂ] H) :
    Dense (Submodule.span ℂ {y : H | ∃ (a : A) (x : H), R a x = y} : Set H) ↔
    Dense (Submodule.span ℂ (Set.range fun p : A × H => R p.1 p.2) : Set H) := by
  simp only [Set.range, Prod.exists]

theorem universal : Spec.universal.{u,v,w} := by
  intro G _ _ _ _ _ μ hμ H _ _ _
  obtain ⟨m₀,j₀,⟨L₀⟩⟩ := laws hμ
  refine ⟨dominates hμ L₀,?_⟩
  intro m j L B ib b bn
  letI := ringL L
  letI := starL L
  letI : Star (ScalarLp μ 1) := ⟨j⟩
  letI : IsScalarTower ℂ (ScalarLp μ 1) (ScalarLp μ 1) :=
    ⟨fun r x y => by change m (r • x) y = r • m x y; rw [map_smul]; rfl⟩
  letI : SMulCommClass ℂ (ScalarLp μ 1) (ScalarLp μ 1) :=
    ⟨fun r x y => (map_smul (m x) r y).symm⟩
  letI : StarModule ℂ (ScalarLp μ 1) := ⟨fun r x => map_smulₛₗ j r x⟩
  let p : ScalarLp μ 1 →⋆ₙₐ[ℂ] B :=
    { toFun := b.emb
      map_zero' := map_zero b.emb
      map_add' := map_add b.emb
      map_smul' := map_smul b.emb
      map_mul' := b.mul
      map_star' := b.adj }
  obtain ⟨e,he⟩ := forms hμ L (H := H)
  have extend (U : Representation G H) :
      ∃! π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H), ∀ f, π (b.emb f) = (e U).val f := by
    apply Completion.extension _ B p b.dense _ (asHom L (e U))
    intro f
    exact (dominates hμ L U f _ ((he U).1 f)).trans (bn f).ge
  choose F hF using fun U => (extend U).exists
  have hn (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
      Star.Spec.Nondegenerate B H π ↔ Dense (Submodule.span ℂ
        (Set.range fun z : ScalarLp μ 1 × H => π (b.emb z.1) z.2) : Set H) :=
    (Completion.representations _ B p b.dense H π).2.trans
      (denseForms fun f => π (b.emb f))
  let Φ := fun U => (⟨F U,(hn _).mpr (by
    simp_rw [hF]
    exact (e U).property.2.2)⟩ : {π // Star.Spec.Nondegenerate B H π})
  have inj : Function.Injective Φ := by
    intro U V h
    have eq : F U = F V := congrArg Subtype.val h
    apply e.injective
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro f
    rw [← hF,← hF,eq]
  have surj : Function.Surjective Φ := by
    rintro ⟨π,hπ⟩
    let r : ScalarLp μ 1 →ₗ[ℂ] H →L[ℂ] H :=
      { toFun := fun f => π (b.emb f)
        map_add' := fun x y => by rw [map_add,map_add]
        map_smul' := fun a x => by rw [map_smul,map_smul]; rfl }
    let R := r.mkContinuous 1 (fun f => by
      rw [one_mul]
      exact ((Completion.representations _ B p b.dense H π).1 f).trans (b.bound f))
    have adj (f) : R (j f) = (R f).adjoint := by
      change π (b.emb (j f)) = _
      rw [b.adj,map_star]
      rfl
    have mul (f g) : R (m f g) = (R f).comp (R g) := by
      change π (b.emb (m f g)) = _
      rw [b.mul,map_mul]
      rfl
    obtain ⟨U,hU⟩ := e.surjective ⟨R,adj,mul,(hn π).mp hπ⟩
    refine ⟨U,Subtype.ext ((extend U).unique (hF U) ?_)⟩
    intro f
    rw [hU]
    rfl
  refine ⟨Equiv.ofBijective Φ ⟨inj,surj⟩, fun U f => ?_⟩
  change Evaluates μ U.val f (F U (b.emb f))
  rw [hF]
  exact (he U).1 f

end IndexGeometry.AN10.C04.GroupCstar
