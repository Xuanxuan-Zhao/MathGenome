import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveAutomorphismClass
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveAutomorphismPresentation
import Batteries.Tactic.OpenPrivate

/-! The presentation of `K₁` by isomorphism classes of projective automorphisms. -/

noncomputable section

universe u v w

namespace KTheoryFoundations.ProjectiveAutomorphismPresentation

open MulOpposite
open ProjectiveAutomorphismClass (automorphismClass class_eq_of_intertwining
  class_eq_of_complement class_mul class_prodCongr)
open Specs.ProjectiveAutomorphismPresentation (Isomorphic pairSetoid rawGenerator relators
  liftProjective RespectsIso RespectsComposition RespectsDirectSum)
open scoped QuotientGroup

abbrev Pair := Specs.ProjectiveAutomorphismPresentation.Pair
abbrev IsoClass := Specs.ProjectiveAutomorphismPresentation.IsoClass
abbrev Presentation := Specs.ProjectiveAutomorphismPresentation.Presentation
abbrev generator := @Specs.ProjectiveAutomorphismPresentation.generator
abbrev finiteGenerator := @Specs.ProjectiveAutomorphismPresentation.finiteGenerator

variable {R : Type u} [Ring R]

theorem generator_iso (R : Type u) [Ring R] : RespectsIso (generator.{u,v} (R := R)) := by
  intro P Q a b e h
  have hc : (⟦⟨P, a⟩⟧ : IsoClass R) = ⟦⟨Q, b⟩⟧ :=
    Quotient.sound (s := pairSetoid R) (show Isomorphic ⟨P, a⟩ ⟨Q, b⟩ from ⟨e, h⟩)
  unfold generator Specs.ProjectiveAutomorphismPresentation.generator rawGenerator
  rw [hc]

private theorem relator_zero {z : FreeAbelianGroup (IsoClass.{u,v} R)} (hz : z ∈ relators R) :
    QuotientAddGroup.mk' (AddSubgroup.closure (relators R)) z = 0 :=
  (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.subset_closure hz)

theorem generator_mul (R : Type u) [Ring R] :
    RespectsComposition (generator.{u,v} (R := R)) := by
  intro P a b
  have h := relator_zero (show
    rawGenerator P (a * b) - (rawGenerator P a + rawGenerator P b) ∈ relators R from
      Or.inl ⟨P, a, b, rfl⟩)
  rw [map_sub, map_add] at h
  exact sub_eq_zero.mp h

theorem generator_directSum (R : Type u) [Ring R] :
    RespectsDirectSum (generator.{u,v} (R := R)) := by
  intro P Q a b
  have h := relator_zero (show
    rawGenerator (FiniteProjective.directSum P Q) (a.prodCongr b) -
      (rawGenerator P a + rawGenerator Q b) ∈ relators R from Or.inr ⟨P, Q, a, b, rfl⟩)
  rw [map_sub, map_add] at h
  exact sub_eq_zero.mp h

@[simp]
theorem generator_one (P : FiniteProjective.{u,v} R) : generator P 1 = 0 := by
  have h := generator_mul R P 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

section Lift

variable {G : Type w} [AddCommGroup G]
variable (f : ∀ (P : FiniteProjective.{u,v} R), (P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) → G)

private def onIsoClasses (hIso : RespectsIso f) : IsoClass.{u,v} R → G :=
  Quotient.lift (fun x : Pair R => f x.1 x.2) (by
    rintro x y ⟨e, h⟩
    exact hIso x.1 y.1 x.2 y.2 e h)

private theorem rawLift_generator (hIso : RespectsIso f) (P : FiniteProjective.{u,v} R)
    (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    FreeAbelianGroup.lift (onIsoClasses f hIso) (rawGenerator P a) = f P a :=
  FreeAbelianGroup.lift_apply_of _ _

/-- Extend a function of pairs to the presentation using the three compatibility laws. -/
def lift (hIso : RespectsIso f) (hMul : RespectsComposition f)
    (hSum : RespectsDirectSum f) : Presentation.{u,v} R →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (onIsoClasses f hIso)) (by
    rw [AddSubgroup.closure_le]
    change ∀ z ∈ relators R, FreeAbelianGroup.lift (onIsoClasses f hIso) z = 0
    rintro z (⟨P, a, b, rfl⟩ | ⟨P, Q, a, b, rfl⟩)
    · rw [map_sub, map_add, rawLift_generator, rawLift_generator, rawLift_generator,
        hMul P a b, sub_self]
    · rw [map_sub, map_add, rawLift_generator, rawLift_generator, rawLift_generator,
        hSum P Q a b, sub_self])

@[simp]
theorem lift_generator (hIso : RespectsIso f) (hMul : RespectsComposition f)
    (hSum : RespectsDirectSum f) (P : FiniteProjective.{u,v} R)
    (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    lift f hIso hMul hSum (generator P a) = f P a :=
  rawLift_generator f hIso P a

@[ext]
theorem hom_ext {F H : Presentation.{u,v} R →+ G}
    (h : ∀ (P : FiniteProjective.{u,v} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj),
      F (generator P a) = H (generator P a)) : F = H := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro c
  refine Quotient.inductionOn c ?_
  rintro ⟨P, a⟩
  exact h P a

theorem lift_existsUnique : Specs.ProjectiveAutomorphismPresentation.LiftExistsUnique.{u,v,w} := by
  intro R _ G _ f hIso hMul hSum
  exact ⟨lift f hIso hMul hSum, lift_generator f hIso hMul hSum,
    fun F h => hom_ext (fun P a => (h P a).trans (lift_generator f hIso hMul hSum P a).symm)⟩

end Lift

section Comparison

private def classOfPair (P : FiniteProjective.{u,v} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    Additive (KOne R) :=
  automorphismClass a

/-- The comparison taking each generator to its class in the stable abelianization. -/
def toKOne : Presentation.{u,v} R →+ Additive (KOne R) :=
  lift classOfPair
    (fun _ _ a b e h => class_eq_of_intertwining a b e h)
    (fun _ a b => class_mul a b)
    (fun _ _ a b => class_prodCongr a b)

@[simp]
theorem toKOne_generator (P : FiniteProjective.{u,v} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    toKOne (generator P a) = automorphismClass a :=
  lift_generator _ _ _ _ P a

private abbrev free (R : Type u) [Ring R] (n : ℕ) : FiniteProjective.{u,max u v} R :=
  liftProjective.{u,u,v} (FiniteProjective.freeColumns R n)

private abbrev down (R : Type u) [Ring R] (n : ℕ) :
    (free.{u,v} R n).obj ≃ₗ[Rᵐᵒᵖ] (Fin n → R) := ULift.moduleEquiv

private abbrev freeAction {n : ℕ} (g : FiniteGL R n) :
    (free.{u,v} R n).obj ≃ₗ[Rᵐᵒᵖ] (free.{u,v} R n).obj :=
  (down R n).trans ((FiniteGL.columnEquiv R n g).trans (down R n).symm)

private theorem freeAction_one (n : ℕ) : freeAction.{u,v} (1 : FiniteGL R n) = 1 := by
  ext1 z
  simp [freeAction]

private theorem freeAction_mul {n : ℕ} (g h : FiniteGL R n) :
    freeAction.{u,v} (g * h) = freeAction.{u,v} g * freeAction.{u,v} h := by
  ext1 z
  simp [freeAction]

open private splitColumns splitColumns_blockDiagonal from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveAutomorphismClass

private theorem finiteGenerator_pad {n k : ℕ} (g : FiniteGL R n) :
    finiteGenerator.{u,v} (n + k) (blockGL (Nat.le_add_right n k) g) = finiteGenerator.{u,v} n g := by
  rw [← ElementaryBlockFactorization.blockDiagonal_one]
  let e : (free.{u,v} R (n + k)).obj ≃ₗ[Rᵐᵒᵖ]
      ((free.{u,v} R n).obj × (free.{u,v} R k).obj) :=
    ((down R (n + k)).trans (splitColumns R n k)).trans
      ((down R n).symm.prodCongr (down R k).symm)
  let h : FiniteGL R k := 1
  have he : (freeAction (ElementaryBlockFactorization.blockDiagonal g h)).trans e =
      e.trans ((freeAction g).prodCongr (freeAction h)) := by
    ext1 z
    have hz := LinearEquiv.congr_fun (splitColumns_blockDiagonal g h) (down R (n + k) z)
    simpa [e, freeAction] using
      congrArg ((down.{u,v} R n).symm.prodCongr (down.{u,v} R k).symm) hz
  change generator (free R (n + k)) (freeAction (ElementaryBlockFactorization.blockDiagonal g h)) =
    generator (free R n) (freeAction g)
  rw [generator_iso R (free R (n + k)) (FiniteProjective.directSum (free R n) (free R k)) _ _ e he,
    generator_directSum R, show freeAction.{u,v} h = 1 from freeAction_one k,
    generator_one, add_zero]

private def finiteHom (n : ℕ) : FiniteGL R n →* Multiplicative (Presentation.{u,max u v} R) where
  toFun g := Multiplicative.ofAdd (finiteGenerator n g)
  map_one' := by
    change generator (free R n) (freeAction (1 : FiniteGL R n)) = 0
    rw [freeAction_one, generator_one]
  map_mul' g h := by
    change generator (free R n) (freeAction (g * h)) =
      generator (free R n) (freeAction g) + generator (free R n) (freeAction h)
    rw [freeAction_mul, generator_mul R]

private theorem finiteHom_compat {n m : ℕ} (h : n ≤ m) (g : FiniteGL R n) :
    finiteHom.{u,v} m (blockGL h g) = finiteHom.{u,v} n g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact congrArg Multiplicative.ofAdd (finiteGenerator_pad.{u,v} (k := k) g)

/-- The inverse comparison obtained from the presentation's finite matrix classes. -/
def ofKOne : Additive (KOne R) →+ Presentation.{u,max u v} R :=
  (Abelianization.lift (StableGL.lift finiteHom (fun h g => finiteHom_compat h g))).toAdditiveLeft

@[simp]
theorem ofKOne_addClass_ofFinite (n : ℕ) (g : FiniteGL R n) :
    ofKOne.{u,v} (KOne.addClass (StableGL.ofFinite n g)) = finiteGenerator.{u,v} n g := rfl

private theorem class_columnEquiv {n : ℕ} (g : FiniteGL R n) :
    letI : Module.Finite Rᵐᵒᵖ (FiniteProjective.freeColumns R n).obj :=
      (FiniteProjective.freeColumns R n).property.1
    letI : Module.Projective Rᵐᵒᵖ (FiniteProjective.freeColumns R n).obj :=
      (FiniteProjective.freeColumns R n).property.2
    automorphismClass (FiniteGL.columnEquiv R n g) = KOne.addClass (StableGL.ofFinite n g) := by
  let : Module.Finite Rᵐᵒᵖ (FiniteProjective.freeColumns R n).obj :=
    (FiniteProjective.freeColumns R n).property.1
  let : Module.Projective Rᵐᵒᵖ (FiniteProjective.freeColumns R n).obj :=
    (FiniteProjective.freeColumns R n).property.2
  let a := FiniteGL.columnEquiv R n g
  let e : ((Fin n → R) × (PUnit : Type u)) ≃ₗ[Rᵐᵒᵖ] (Fin n → R) := LinearEquiv.prodUnique
  rw [class_eq_of_complement a e]
  have he : e.symm.trans ((a.prodCongr (LinearEquiv.refl Rᵐᵒᵖ (PUnit : Type u))).trans e) = a := by
    ext1 z
    rfl
  unfold Specs.ProjectiveAutomorphismClass.ofComplement
  rw [he]
  change KOne.addClass (StableGL.ofFinite n ((FiniteGL.columnEquiv R n).symm a)) = _
  rw [MulEquiv.symm_apply_apply]

@[simp]
theorem toKOne_finiteGenerator {n : ℕ} (g : FiniteGL R n) :
    toKOne (finiteGenerator.{u,v} n g) = KOne.addClass (StableGL.ofFinite n g) := by
  let : Module.Finite Rᵐᵒᵖ (free.{u,v} R n).obj := (free R n).property.1
  let : Module.Projective Rᵐᵒᵖ (free.{u,v} R n).obj := (free R n).property.2
  let : Module.Finite Rᵐᵒᵖ (FiniteProjective.freeColumns R n).obj :=
    (FiniteProjective.freeColumns R n).property.1
  let : Module.Projective Rᵐᵒᵖ (FiniteProjective.freeColumns R n).obj :=
    (FiniteProjective.freeColumns R n).property.2
  change toKOne (generator (free R n) (freeAction g)) = _
  rw [toKOne_generator]
  trans automorphismClass (FiniteGL.columnEquiv R n g)
  · apply class_eq_of_intertwining _ _ (down R n)
    ext1 z
    simp [freeAction]
  · exact class_columnEquiv g

private theorem ofKOne_leftInverse : Function.LeftInverse
    (ofKOne.{u,v} (R := R)) (toKOne (R := R)) := by
  have h : ofKOne.{u,v}.comp (toKOne (R := R)) = AddMonoidHom.id _ := by
    apply hom_ext
    intro P a
    change ofKOne (toKOne (generator P a)) = generator P a
    rw [toKOne_generator]
    obtain ⟨n, Q, ⟨e⟩⟩ :=
      (projective_iff_exists_finiteProjective_summand R P.obj).mp inferInstance
    let Q' := liftProjective.{u,u,v} Q
    let f : (P.obj × Q'.obj) ≃ₗ[Rᵐᵒᵖ] (Fin n → R) :=
      ((LinearEquiv.refl Rᵐᵒᵖ P.obj).prodCongr ULift.moduleEquiv).trans e
    let a' := a.prodCongr (1 : Q'.obj ≃ₗ[Rᵐᵒᵖ] Q'.obj)
    let g := (FiniteGL.columnEquiv R n).symm (f.symm.trans (a'.trans f))
    have hg : FiniteGL.columnEquiv R n g = f.symm.trans (a'.trans f) :=
      (FiniteGL.columnEquiv R n).apply_symm_apply _
    have hc : automorphismClass a = KOne.addClass (StableGL.ofFinite n g) :=
      class_eq_of_complement a f
    rw [hc, ofKOne_addClass_ofFinite]
    let i : (P.obj × Q'.obj) ≃ₗ[Rᵐᵒᵖ] (free.{u,v} R n).obj := f.trans (down R n).symm
    have hi : a'.trans i = i.trans (freeAction g) := by
      ext1 z
      simp [i, freeAction, hg]
    have he := generator_iso R (FiniteProjective.directSum P Q') (free R n) a' _ i hi
    rw [generator_directSum R, generator_one, add_zero] at he
    exact he.symm
  exact DFunLike.congr_fun h

private theorem ofKOne_rightInverse : Function.RightInverse
    (ofKOne.{u,v} (R := R)) (toKOne (R := R)) := by
  intro x
  refine QuotientGroup.induction_on
    (C := fun z : KOne R => toKOne (ofKOne.{u,v} (Additive.ofMul z)) = Additive.ofMul z)
    (Additive.toMul x) ?_
  intro a
  obtain ⟨n, g, rfl⟩ := StableGL.exists_ofFinite a
  change toKOne (ofKOne (KOne.addClass (StableGL.ofFinite n g))) = _
  rw [ofKOne_addClass_ofFinite, toKOne_finiteGenerator]
  rfl

/-- The presentation group is canonically isomorphic to additive stable `K₁`. -/
theorem presentation (R : Type u) [Ring R] :
    ∃ e : Presentation.{u,max u v} R ≃+ Additive (KOne R),
      (∀ (P : FiniteProjective.{u,max u v} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj),
        e (generator P a) = automorphismClass a) ∧
      ∀ (n : ℕ) (g : FiniteGL R n),
        e.symm (KOne.addClass (StableGL.ofFinite n g)) = finiteGenerator.{u,v} n g := by
  let e : Presentation.{u,max u v} R ≃+ Additive (KOne R) :=
    { toKOne (R := R) with
      invFun := ofKOne
      left_inv := ofKOne_leftInverse
      right_inv := ofKOne_rightInverse }
  exact ⟨e, toKOne_generator, ofKOne_addClass_ofFinite⟩

end Comparison

end KTheoryFoundations.ProjectiveAutomorphismPresentation
