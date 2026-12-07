import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalRegularSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.StrongNullstellensatz
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalAffineEquivalence
import Batteries.Tactic.OpenPrivate

open CategoryTheory Opposite TopologicalSpace
open SchemeFoundations.ClassicalAffineSets AlgebraicSet
open Specs.SchemeFoundations.ClassicalAffineEquivalence
open SchemeFoundations.ClassicalRegularSheaf (coordinateEvaluation global_evaluation_equivalence)

noncomputable section

namespace SchemeFoundations.ClassicalAffineEquivalence

universe u v

variable {k : Type u} [Field k] {n m l : ℕ}
variable {Z : AlgebraicSet k n} {W : AlgebraicSet k m} {T : AlgebraicSet k l}

@[simp] private theorem eval_coordinate (x : Z.Points) (i : Fin n) :
    eval x (coordinate Z i) = x.val i := MvPolynomial.aeval_X x.val i

private theorem regular_of_pullback (f : Z.Points → W.Points)
    (α : W.CoordinateRing →ₐ[k] Z.CoordinateRing)
    (hα : ∀ (x : Z.Points) (a : W.CoordinateRing), eval x (α a) = eval (f x) a) :
    IsRegularMap f := by
  have hf : Continuous f := by
    rw [continuous_iff_isClosed]
    intro S hS
    obtain ⟨J, rfl⟩ := (isClosed_iff_relativeZeroLocus S).mp hS
    let a (p : J) : Z.CoordinateRing :=
      α (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal k W.carrier) p.val)
    have hpre :
        f ⁻¹' (Subtype.val ⁻¹' MvPolynomial.zeroLocus k J : Set W.Points) =
          ⋂ p : J, ((distinguishedOpen (a p) : Set Z.Points)ᶜ) := by
      ext x
      simp only [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff, Set.mem_iInter,
        Set.mem_compl_iff]
      constructor
      · intro hx p
        change ¬ eval x (a p) ≠ 0
        rw [hα, eval_mk]
        exact not_not_intro (hx p.val p.property)
      · intro hx p hp
        have h := hx ⟨p, hp⟩
        change ¬ eval x (a ⟨p, hp⟩) ≠ 0 at h
        rw [hα, eval_mk] at h
        exact not_not.mp h
    rw [hpre]
    exact isClosed_iInter fun p => (distinguishedOpen (a p)).isOpen.isClosed_compl
  refine ⟨hf, ?_⟩
  let F : C(Z.Points, W.Points) := ⟨f, hf⟩
  intro U g hg x
  obtain ⟨V, hVU, hxV, a, b, hab⟩ := hg ⟨f x.val, x.property⟩
  refine ⟨Opens.comap F V, fun _ hy => hVU hy, hxV, α a, α b, fun y => ?_⟩
  have h := hab ⟨f y.val, y.property⟩
  rw [hα y.val a, hα y.val b]
  exact h

private theorem regular_comp_eval (f : RegularMap Z W) (a : W.CoordinateRing) :
    IsRegular (⊤ : Opens Z.Points) (fun x => eval (f x.val) a) := by
  obtain ⟨hf, hreg⟩ := f.property
  exact hreg ⊤ _ ((coordinateEvaluation (⊤ : Opens W.Points)) a).property

variable [IsAlgClosed k]

private def globalEvaluation (Z : AlgebraicSet k n) :
    Z.CoordinateRing ≃ₐ[k] regularFunctions (⊤ : Opens Z.Points) :=
  (global_evaluation_equivalence Z).choose

private theorem globalEvaluation_apply (a : Z.CoordinateRing) (x : (⊤ : Opens Z.Points)) :
    (globalEvaluation Z a).val x = eval x.val a := by
  have h := (global_evaluation_equivalence Z).choose_spec
  exact congrArg (fun φ : Z.CoordinateRing →ₐ[k] regularFunctions (⊤ : Opens Z.Points) =>
    (φ a).val x) h

theorem isRegularMap_iff_coordinates : RegularIffCoordinates.{u} := by
  intro k _ _ n m Z W f
  constructor
  · intro hf i
    simpa only [eval_coordinate] using regular_comp_eval (⟨f, hf⟩ : RegularMap Z W)
      (coordinate W i)
  · intro hf
    let c (i : Fin m) : Z.CoordinateRing :=
      (globalEvaluation Z).symm ⟨fun x => (f x.val).val i, hf i⟩
    have hc (x : Z.Points) (i : Fin m) : eval x (c i) = (f x).val i := by
      rw [← globalEvaluation_apply (c i) ⟨x, trivial⟩]
      exact congrArg (fun s : regularFunctions (⊤ : Opens Z.Points) => s.val ⟨x, trivial⟩)
        ((globalEvaluation Z).apply_symm_apply ⟨fun x => (f x.val).val i, hf i⟩)
    let β : MvPolynomial (Fin m) k →ₐ[k] Z.CoordinateRing := MvPolynomial.aeval c
    have hβ (x : Z.Points) : (eval x).comp β = MvPolynomial.aeval (f x).val := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [β, AlgHom.comp_apply, MvPolynomial.aeval_X, hc]
    let I := MvPolynomial.vanishingIdeal k W.carrier
    let α := Ideal.Quotient.liftₐ I β (fun p hp => by
      apply eval_ext
      intro x
      rw [← AlgHom.comp_apply, hβ, map_zero]
      exact hp (f x).val (f x).property)
    apply regular_of_pullback f α
    intro x a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun (hβ x) p

/-- Pullback of coordinate functions through the global evaluation isomorphism. -/
def coordinateRingPullback (f : RegularMap Z W) :
    W.CoordinateRing →ₐ[k] Z.CoordinateRing :=
  (globalEvaluation Z).symm.toAlgHom.comp
    { toFun := fun a => ⟨fun x => eval (f x.val) a, regular_comp_eval f a⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      commutes' := fun a => Subtype.ext (funext fun x => (eval (f x.val)).commutes a) }

@[simp] theorem eval_coordinateRingPullback (f : RegularMap Z W)
    (x : Z.Points) (a : W.CoordinateRing) :
    eval x (coordinateRingPullback f a) = eval (f x) a := by
  rw [← globalEvaluation_apply (coordinateRingPullback f a) ⟨x, trivial⟩]
  exact congrArg (fun b : regularFunctions (⊤ : Opens Z.Points) => b.val ⟨x, trivial⟩)
    ((globalEvaluation Z).apply_symm_apply ⟨fun y => eval (f y.val) a, regular_comp_eval f a⟩)

open private eval_of_algHom from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalRegularSheaf in
private theorem coordinateRingPullback_bijective (Z : AlgebraicSet k n) (W : AlgebraicSet k m) :
    Function.Bijective (coordinateRingPullback (Z := Z) (W := W)) := by
  constructor
  · intro f g h
    apply Subtype.ext
    funext x
    apply Subtype.ext
    funext i
    simpa only [eval_coordinateRingPullback, eval_coordinate] using
      congrArg (fun φ : W.CoordinateRing →ₐ[k] Z.CoordinateRing =>
        eval x (φ (coordinate W i))) h
  · intro α
    let f (x : Z.Points) : W.Points := (eval_of_algHom ((eval x).comp α)).choose
    have hf (x : Z.Points) (a : W.CoordinateRing) : eval x (α a) = eval (f x) a :=
      (DFunLike.congr_fun (eval_of_algHom ((eval x).comp α)).choose_spec a).symm
    refine ⟨⟨f, regular_of_pullback f α hf⟩, AlgHom.ext fun a => eval_ext fun x => ?_⟩
    rw [eval_coordinateRingPullback]
    exact (hf x a).symm

/-- The hom-set equivalences, together with the evaluation and functoriality laws. -/
def coordinatePullbacks (k : Type u) [Field k] [IsAlgClosed k] : CoordinatePullbacks k where
  homEquiv Z W := Equiv.ofBijective coordinateRingPullback (coordinateRingPullback_bijective Z W)
  eval_homEquiv := eval_coordinateRingPullback
  homEquiv_id Z := AlgHom.ext fun a => eval_ext fun x =>
    eval_coordinateRingPullback (RegularMap.id Z) x a
  homEquiv_comp f g := AlgHom.ext fun a => eval_ext fun x => by
    change eval x (coordinateRingPullback (RegularMap.comp g f) a) =
      eval x (coordinateRingPullback f (coordinateRingPullback g a))
    rw [eval_coordinateRingPullback, eval_coordinateRingPullback, eval_coordinateRingPullback]
    rfl

theorem presentation_realization : PresentationRealization.{u, v} := by
  intro k _ _ A _ _ hA n φ hφ
  have hJ := (RingHom.ker_isRadical_iff_reduced_of_surjective hφ).mpr hA
  refine ⟨hJ, ?_⟩
  have hI := (StrongNullstellensatz.vanishingIdeal_zeroLocus_eq_radical k n
    (RingHom.ker φ)).trans hJ.radical
  refine ⟨(Ideal.quotientEquivAlgOfEq k hI).trans (Ideal.quotientKerAlgEquivOfSurjective hφ), ?_⟩
  intro p
  rfl

theorem every_reduced_finiteType_algebra : EveryReducedFiniteTypeAlgebra.{u, v} := by
  intro k _ _ A _ _ _ hA
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hA
  exact ⟨n, φ, hφ, presentation_realization φ hφ⟩

private def coordinateFunctorFullyFaithful (k : Type u) [Field k] [IsAlgClosed k] :
    (coordinateFunctor (coordinatePullbacks k)).FullyFaithful where
  preimage {X Y} f := by
    let g : Y.unop ⟶ X.unop :=
      ((coordinatePullbacks k).homEquiv Y.unop.algebraicSet X.unop.algebraicSet).symm f.hom.hom
    exact g.op
  map_preimage {X Y} f := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact ((coordinatePullbacks k).homEquiv Y.unop.algebraicSet X.unop.algebraicSet).apply_symm_apply _
  preimage_map {X Y} f := by
    apply Quiver.Hom.unop_inj
    exact ((coordinatePullbacks k).homEquiv Y.unop.algebraicSet X.unop.algebraicSet).symm_apply_apply _

private theorem coordinateFunctor_essSurj (k : Type u) [Field k] [IsAlgClosed k] :
    (coordinateFunctor (coordinatePullbacks k)).EssSurj where
  mem_essImage A := by
    let : IsReduced A.obj := A.property.1
    let : Algebra.FiniteType k A.obj := A.property.2
    obtain ⟨n, φ, _, _, e, _⟩ := every_reduced_finiteType_algebra (k := k) (A.obj : Type u)
    let Z : AffineSetCat k := ⟨n, AlgebraicSet.ofIdeal (RingHom.ker φ)⟩
    refine ⟨op Z, ⟨?_⟩⟩
    exact ObjectProperty.isoMk (reducedFiniteType k) (CommAlgCat.isoMk e)

/-- Classical affine algebraic sets are contravariantly equivalent to reduced
finite-type algebras. -/
def coordinateRingEquivalence (k : Type u) [Field k] [IsAlgClosed k] :
    (AffineSetCat k)ᵒᵖ ≌ ReducedFiniteTypeAlgCat.{u, u} k :=
  letI : (coordinateFunctor (coordinatePullbacks k)).IsEquivalence :=
    ⟨(coordinateFunctorFullyFaithful k).faithful, (coordinateFunctorFullyFaithful k).full,
      coordinateFunctor_essSurj k⟩
  (coordinateFunctor (coordinatePullbacks k)).asEquivalence

theorem affine_duality : AffineDuality.{u} := by
  intro k _ _
  exact ⟨coordinatePullbacks k, coordinateRingEquivalence k, rfl⟩

end SchemeFoundations.ClassicalAffineEquivalence
