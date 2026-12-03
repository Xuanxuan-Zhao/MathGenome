import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveSummands
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.WhiteheadLemma
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveAutomorphismClass

/-! Automorphisms of finite projective right modules in additive `K₁`. -/

noncomputable section

universe u v w x y

namespace KTheoryFoundations.ProjectiveAutomorphismClass

open MulOpposite
open Specs.ProjectiveAutomorphismClass (ofFreeCoordinates ofComplement)
open ElementaryBlockFactorization (blockDiagonal)
open scoped Matrix

variable {R : Type u} [Ring R]

/-- The stable matrix class of an automorphism after extending it by the identity
on a finite projective complement. -/
abbrev automorphismClass {P : Type v} [AddCommGroup P] [Module Rᵐᵒᵖ P]
    [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P] (a : P ≃ₗ[Rᵐᵒᵖ] P) :
    Additive (KOne R) :=
  Specs.ProjectiveAutomorphismClass.automorphismClass a

private theorem ofFreeCoordinates_mul {n : ℕ}
    (a b : (Fin n → R) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) :
    ofFreeCoordinates (a * b) = ofFreeCoordinates a + ofFreeCoordinates b := by
  change KOne.addClass (StableGL.ofFinite n ((FiniteGL.columnEquiv R n).symm (a * b))) = _
  rw [map_mul, map_mul, KOne.addClass_mul]
  rfl

@[simp]
private theorem ofFreeCoordinates_one (R : Type u) [Ring R] (n : ℕ) :
    ofFreeCoordinates (1 : (Fin n → R) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) = 0 := by
  change KOne.addClass (StableGL.ofFinite n ((FiniteGL.columnEquiv R n).symm 1)) = 0
  rw [map_one, map_one]
  exact congrArg Additive.ofMul (map_one KOne.of)

private theorem ofFreeCoordinates_eq_of_intertwining {n : ℕ}
    (a b f : (Fin n → R) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (h : a.trans f = f.trans b) :
    ofFreeCoordinates a = ofFreeCoordinates b := by
  have hb : b = f * a * f⁻¹ := by
    ext1 z
    simpa using (LinearEquiv.congr_fun h (f.symm z)).symm
  let φ := (KOne.of.comp (StableGL.ofFinite n)).comp (FiniteGL.columnEquiv R n).symm.toMonoidHom
  change Additive.ofMul (φ a) = Additive.ofMul (φ b)
  apply congrArg Additive.ofMul
  rw [hb, map_mul, map_mul, map_inv, mul_comm (φ f) (φ a), mul_assoc, mul_inv_cancel, mul_one]

/-- Split the standard columns into the initial and final blocks. -/
private def splitColumns (R : Type u) [Ring R] (n m : ℕ) :
    (Fin (n + m) → R) ≃ₗ[Rᵐᵒᵖ] ((Fin n → R) × (Fin m → R)) :=
  (LinearEquiv.funCongrLeft Rᵐᵒᵖ R finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) Rᵐᵒᵖ R)

private theorem splitColumns_apply {n m : ℕ} (z : Fin (n + m) → R) :
    splitColumns R n m z = (z ∘ finSumFinEquiv ∘ Sum.inl, z ∘ finSumFinEquiv ∘ Sum.inr) :=
  rfl

private theorem splitColumns_blockDiagonal {n m : ℕ} (g : FiniteGL R n) (h : FiniteGL R m) :
    (FiniteGL.columnEquiv R (n + m) (blockDiagonal g h)).trans (splitColumns R n m) =
      (splitColumns R n m).trans
        ((FiniteGL.columnEquiv R n g).prodCongr (FiniteGL.columnEquiv R m h)) := by
  ext1 z
  change splitColumns R n m ((blockDiagonal g h).val *ᵥ z) =
    (g.val *ᵥ (splitColumns R n m z).1, h.val *ᵥ (splitColumns R n m z).2)
  have action :
      (blockDiagonal g h).val *ᵥ z =
        Sum.elim (g.val *ᵥ (z ∘ finSumFinEquiv ∘ Sum.inl))
          (h.val *ᵥ (z ∘ finSumFinEquiv ∘ Sum.inr)) ∘
            (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).symm := by
    change (Matrix.fromBlocks g.val 0 0 h.val).submatrix
      (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).symm
      (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).symm *ᵥ z = _
    rw [Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec]
    simp [Function.comp_def]
  simp only [action, splitColumns_apply, Function.comp_def,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

section Coordinates

variable {P : Type v} {Q : Type w} {P' : Type x} {Q' : Type y}
  [AddCommGroup P] [Module Rᵐᵒᵖ P] [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
  [AddCommGroup P'] [Module Rᵐᵒᵖ P'] [AddCommGroup Q'] [Module Rᵐᵒᵖ Q']

/-- Express an automorphism in coordinates given by a linear equivalence. -/
private def inCoordinates (e : P ≃ₗ[Rᵐᵒᵖ] Q) (a : P ≃ₗ[Rᵐᵒᵖ] P) : Q ≃ₗ[Rᵐᵒᵖ] Q :=
  e.symm.trans (a.trans e)

@[simp]
private theorem inCoordinates_apply (e : P ≃ₗ[Rᵐᵒᵖ] Q) (a : P ≃ₗ[Rᵐᵒᵖ] P) (z : Q) :
    inCoordinates e a z = e (a (e.symm z)) := rfl

@[simp]
private theorem inCoordinates_one (e : P ≃ₗ[Rᵐᵒᵖ] Q) : inCoordinates e 1 = 1 := by
  ext1 z
  exact e.apply_symm_apply z

private theorem inCoordinates_mul (e : P ≃ₗ[Rᵐᵒᵖ] Q) (a b : P ≃ₗ[Rᵐᵒᵖ] P) :
    inCoordinates e (a * b) = inCoordinates e a * inCoordinates e b := by
  ext1 z
  simp

private theorem class_inCoordinates_eq {n : ℕ}
    (a : P ≃ₗ[Rᵐᵒᵖ] P) (b : Q ≃ₗ[Rᵐᵒᵖ] Q)
    (e : P ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (f : Q ≃ₗ[Rᵐᵒᵖ] (Fin n → R))
    (i : P ≃ₗ[Rᵐᵒᵖ] Q) (h : a.trans i = i.trans b) :
    ofFreeCoordinates (inCoordinates e a) = ofFreeCoordinates (inCoordinates f b) := by
  apply ofFreeCoordinates_eq_of_intertwining _ _ (e.symm.trans (i.trans f))
  ext1 z
  have hz := LinearEquiv.congr_fun h (e.symm z)
  simp only [LinearEquiv.trans_apply] at hz
  simp [hz]

/-- Concatenate two free coordinate systems, in block order. -/
private def prodCoordinates {n m : ℕ}
    (e : P ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (f : Q ≃ₗ[Rᵐᵒᵖ] (Fin m → R)) :
    (P × Q) ≃ₗ[Rᵐᵒᵖ] (Fin (n + m) → R) :=
  (e.prodCongr f).trans (splitColumns R n m).symm

private theorem class_inCoordinates_prod {n m : ℕ}
    (e : P ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (f : Q ≃ₗ[Rᵐᵒᵖ] (Fin m → R))
    (a : P ≃ₗ[Rᵐᵒᵖ] P) (b : Q ≃ₗ[Rᵐᵒᵖ] Q) :
    ofFreeCoordinates (inCoordinates (prodCoordinates e f) (a.prodCongr b)) =
      ofFreeCoordinates (inCoordinates e a) + ofFreeCoordinates (inCoordinates f b) := by
  let g := (FiniteGL.columnEquiv R n).symm (inCoordinates e a)
  let h := (FiniteGL.columnEquiv R m).symm (inCoordinates f b)
  have hg : FiniteGL.columnEquiv R n g = inCoordinates e a := by simp [g]
  have hh : FiniteGL.columnEquiv R m h = inCoordinates f b := by simp [h]
  have hblock := splitColumns_blockDiagonal g h
  rw [hg, hh] at hblock
  have hcoords : inCoordinates (prodCoordinates e f) (a.prodCongr b) =
      FiniteGL.columnEquiv R (n + m) (blockDiagonal g h) := by
    ext1 z
    apply (splitColumns R n m).injective
    have hz := LinearEquiv.congr_fun hblock z
    simpa [prodCoordinates, LinearEquiv.trans_symm] using hz.symm
  rw [hcoords]
  change KOne.addClass (StableGL.ofFinite (n + m)
      ((FiniteGL.columnEquiv R (n + m)).symm
        (FiniteGL.columnEquiv R (n + m) (blockDiagonal g h)))) =
    KOne.addClass (StableGL.ofFinite n g) + KOne.addClass (StableGL.ofFinite m h)
  rw [MulEquiv.symm_apply_apply]
  exact KOne.addClass_blockDiagonal g h

/-- Compare two free extensions by interchanging the two copies of `P`. -/
private theorem ofComplement_eq {n m : ℕ} (a : P ≃ₗ[Rᵐᵒᵖ] P)
    (e : (P × Q) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (f : (P × Q') ≃ₗ[Rᵐᵒᵖ] (Fin m → R)) :
    ofComplement a e = ofComplement a f := by
  let a₁ := a.prodCongr (LinearEquiv.refl Rᵐᵒᵖ Q)
  let a₂ := a.prodCongr (LinearEquiv.refl Rᵐᵒᵖ Q')
  let swap : ((P × Q) × (P × Q')) ≃ₗ[Rᵐᵒᵖ] ((P × Q) × (P × Q')) :=
    (LinearEquiv.prodProdProdComm Rᵐᵒᵖ P Q P Q').trans
      (((LinearEquiv.prodComm Rᵐᵒᵖ P P).prodCongr (LinearEquiv.refl Rᵐᵒᵖ (Q × Q'))).trans
        (LinearEquiv.prodProdProdComm Rᵐᵒᵖ P Q P Q').symm)
  have h : (a₁.prodCongr 1).trans swap = swap.trans (LinearEquiv.prodCongr 1 a₂) := by
    ext1 z
    rfl
  have hc := class_inCoordinates_eq _ _ (prodCoordinates e f) (prodCoordinates e f) swap h
  simp only [class_inCoordinates_prod, inCoordinates_one, ofFreeCoordinates_one,
    add_zero, zero_add] at hc
  exact hc

end Coordinates

section Projective

variable {P : Type v}

private theorem exists_complement [AddCommGroup P] [Module Rᵐᵒᵖ P]
    [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P] :
    ∃ (n : ℕ) (Q : FiniteProjective.{u,u} R),
      Nonempty ((P × Q.obj) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) :=
  (projective_iff_exists_finiteProjective_summand R P).mp inferInstance

/-- Any complement and any free coordinates give the class of the automorphism. -/
theorem class_eq_of_complement {Q : Type w}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
    {n : ℕ} (a : P ≃ₗ[Rᵐᵒᵖ] P) (e : (P × Q) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) :
    automorphismClass a = ofComplement a e := by
  obtain ⟨m, Q', ⟨f⟩⟩ := exists_complement (R := R) (P := P)
  have h : ∃ k, ∃ (j : ℕ) (C : FiniteProjective.{u,u} R)
      (g : (P × C.obj) ≃ₗ[Rᵐᵒᵖ] (Fin j → R)), k = ofComplement a g :=
    ⟨ofComplement a f, m, Q', f, rfl⟩
  obtain ⟨_, _, g, hg⟩ := Classical.epsilon_spec h
  exact hg.trans (ofComplement_eq a g e)

/-- The class depends only on the isomorphism class of the module with its automorphism. -/
theorem class_eq_of_intertwining {P' : Type w}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    [AddCommGroup P'] [Module Rᵐᵒᵖ P']
    [Module.Finite Rᵐᵒᵖ P'] [Module.Projective Rᵐᵒᵖ P']
    (a : P ≃ₗ[Rᵐᵒᵖ] P) (a' : P' ≃ₗ[Rᵐᵒᵖ] P') (f : P ≃ₗ[Rᵐᵒᵖ] P')
    (h : a.trans f = f.trans a') :
    automorphismClass a = automorphismClass a' := by
  obtain ⟨n, Q, ⟨e⟩⟩ := exists_complement (R := R) (P := P)
  let i := f.prodCongr (LinearEquiv.refl Rᵐᵒᵖ Q.obj)
  let e' := i.symm.trans e
  rw [class_eq_of_complement a e, class_eq_of_complement a' e']
  apply class_inCoordinates_eq _ _ e e' i
  ext1 z
  exact Prod.ext (LinearEquiv.congr_fun h z.1) rfl

/-- The class of a composition is the sum of the classes. -/
theorem class_mul
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    (a b : P ≃ₗ[Rᵐᵒᵖ] P) :
    automorphismClass (a * b) = automorphismClass a + automorphismClass b := by
  obtain ⟨n, Q, ⟨e⟩⟩ := exists_complement (R := R) (P := P)
  rw [class_eq_of_complement (a * b) e, class_eq_of_complement a e,
    class_eq_of_complement b e]
  let extend := fun c : P ≃ₗ[Rᵐᵒᵖ] P => c.prodCongr (LinearEquiv.refl Rᵐᵒᵖ Q.obj)
  have h : extend (a * b) = extend a * extend b := by
    ext1 z
    rfl
  change ofFreeCoordinates (inCoordinates e (extend (a * b))) =
    ofFreeCoordinates (inCoordinates e (extend a)) + ofFreeCoordinates (inCoordinates e (extend b))
  rw [h, inCoordinates_mul, ofFreeCoordinates_mul]

/-- The class of a direct sum is the sum of the two classes. -/
theorem class_prodCongr {P' : Type w}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    [AddCommGroup P'] [Module Rᵐᵒᵖ P']
    [Module.Finite Rᵐᵒᵖ P'] [Module.Projective Rᵐᵒᵖ P']
    (a : P ≃ₗ[Rᵐᵒᵖ] P) (a' : P' ≃ₗ[Rᵐᵒᵖ] P') :
    automorphismClass (a.prodCongr a') = automorphismClass a + automorphismClass a' := by
  obtain ⟨n, Q, ⟨e⟩⟩ := exists_complement (R := R) (P := P)
  obtain ⟨m, Q', ⟨e'⟩⟩ := exists_complement (R := R) (P := P')
  let reorder := LinearEquiv.prodProdProdComm Rᵐᵒᵖ P Q.obj P' Q'.obj
  let both := prodCoordinates e e'
  rw [class_eq_of_complement (a.prodCongr a') (reorder.symm.trans both),
    class_eq_of_complement a e, class_eq_of_complement a' e']
  let a₁ := a.prodCongr (LinearEquiv.refl Rᵐᵒᵖ Q.obj)
  let a₂ := a'.prodCongr (LinearEquiv.refl Rᵐᵒᵖ Q'.obj)
  calc
    _ = ofFreeCoordinates (inCoordinates both (a₁.prodCongr a₂)) := by
      apply class_inCoordinates_eq _ _ (reorder.symm.trans both) both reorder.symm
      ext1 z
      rfl
    _ = _ := class_inCoordinates_prod e e' a₁ a₂

end Projective

end KTheoryFoundations.ProjectiveAutomorphismClass
