import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.ScalarColumnComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteProjective

/-! The matrix and common-addition equations for scalar extension. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Matrix

universe uR uS uM uD vD uE vE

namespace KTheoryFoundations.ScalarColumnComparison

open KTheoryFoundations.Specs (RightModuleCat)
open KTheoryFoundations.Specs.ScalarColumnComparison

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]
variable {D : Type uD} {E : Type uE} [Category.{vD} D] [Category.{vE} E]
variable {f : R →+* S} {F : D ⥤ E}
variable {U_R : D ⥤ RightModuleCat.{uR,uM} R}
variable {U_S : E ⥤ RightModuleCat.{uS,max uM uS} S}
variable {P : ℕ → D} {Q : ℕ → E}
variable {r : ∀ n, U_R.obj (P n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)}
variable {s : ∀ n, U_S.obj (Q n) ≃ₗ[Sᵐᵒᵖ] (Fin n → S)}

private def tensorColumns (τ : F ⋙ U_S ≅ U_R ⋙ Specs.BaseChange.functor f)
    (e : ∀ n, F.obj (P n) ≅ Q n) (n : ℕ) :
    (U_R ⋙ Specs.BaseChange.functor f).obj (P n) ≅ U_S.obj (Q n) :=
  (τ.app (P n)).symm ≪≫ U_S.mapIso (e n)

private theorem transferCoordinates
    {τ : F ⋙ U_S ≅ U_R ⋙ Specs.BaseChange.functor f}
    {e : ∀ n, F.obj (P n) ≅ Q n}
    (h : PureTensorCoordinates f τ e r s)
    {k l : ℕ} (a : P k ⟶ P l) (b : U_S.obj (Q k) ⟶ U_S.obj (Q l))
    (hb : ∀ (x : U_R.obj (P k)) (t : S) (i : Fin l),
      s l (b ((tensorColumns τ e k).hom (Specs.BaseChange.tmul f x t))) i =
        f (r l (U_R.map a x) i) * t) :
    U_S.map ((e k).inv ≫ F.map a ≫ (e l).hom) = b := by
  apply (cancel_epi (tensorColumns τ e k).hom).mp
  have naturality : (U_R ⋙ Specs.BaseChange.functor f).map a ≫ (τ.app (P l)).inv =
      (τ.app (P k)).inv ≫ U_S.map (F.map a) :=
    τ.inv.naturality a
  have transport :
      (tensorColumns τ e k).hom ≫ U_S.map ((e k).inv ≫ F.map a ≫ (e l).hom) =
        (U_R ⋙ Specs.BaseChange.functor f).map a ≫ (tensorColumns τ e l).hom := by
    simp only [tensorColumns, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
      Category.assoc]
    have cancel : U_S.map (e k).hom ≫ U_S.map (e k).inv = 𝟙 (U_S.obj (F.obj (P k))) := by
      rw [← U_S.map_comp, Iso.hom_inv_id, U_S.map_id]
    rw [reassoc_of% cancel]
    simpa only [Category.assoc] using
      congrArg (fun z => z ≫ U_S.map (e l).hom) naturality.symm
  rw [transport]
  apply Specs.BaseChange.hom_ext f
  intro x t
  apply (s l).injective
  funext i
  change s l ((tensorColumns τ e l).hom
    (Specs.BaseChange.map f (U_R.map a) (Specs.BaseChange.tmul f x t))) i =
      s l (b ((tensorColumns τ e k).hom (Specs.BaseChange.tmul f x t))) i
  rw [Specs.BaseChange.map_tmul]
  exact (h l (U_R.map a x) t i).trans (hb x t i).symm

private theorem intertwines_of_map_eq [U_S.Faithful]
    {e : ∀ n, F.obj (P n) ≅ Q n} {k l : ℕ} {a : P k ⟶ P l} {b : Q k ⟶ Q l}
    (h : U_S.map ((e k).inv ≫ F.map a ≫ (e l).hom) = U_S.map b) :
    F.map a ≫ (e l).hom = (e k).hom ≫ b := by
  rw [← U_S.map_injective h, Iso.hom_inv_id_assoc]

/-- The conjugated morphism acts by applying the ring map to each matrix entry. -/
theorem matrixComparison : MatrixComparison := by
  intro R S _ _ D E _ _ f F U_R U_S τ P Q e r s h n g a ha
  let b : U_S.obj (Q n) ⟶ U_S.obj (Q n) :=
    ModuleCat.ofHom ((s n).symm.toLinearMap.comp
      ((Specs.matrixToEnd S n (g.map f)).comp (s n).toLinearMap))
  have hb (y : U_S.obj (Q n)) : s n (b y) = (g.map f) *ᵥ s n y := by
    change s n ((s n).symm (Specs.matrixToEnd S n (g.map f) (s n y))) = _
    rw [LinearEquiv.apply_symm_apply, KTheoryFoundations.FiniteProjective.matrixToEnd_apply]
  have eq := transferCoordinates h a b (fun x t i => by
    rw [hb, ha, f.map_mulVec]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show s n ((tensorColumns τ e n).hom (Specs.BaseChange.tmul f x t)) j =
      f (r n x j) * t from h n x t j, mul_assoc])
  intro y
  rw [eq, hb]

/-- The actual source and target morphisms with the prescribed matrices intertwine. -/
theorem matrixIntertwining : MatrixIntertwining := by
  intro R S _ _ D E _ _ f F U_R U_S _ P Q r s τ e h n g a b ha hb
  apply intertwines_of_map_eq (U_S := U_S)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  apply (s n).injective
  exact (matrixComparison f F U_R U_S τ P Q e r s h n g a ha y).trans (hb y).symm

/-- The square for finite general linear groups uses their canonical entrywise homomorphism. -/
theorem finiteGLComparison : FiniteGLComparison := by
  intro R S _ _ D E _ _ f F U_R U_S _ P Q r s τ e h n g a b ha hb
  apply Iso.ext
  exact matrixIntertwining τ e h n g.val a.hom b.hom ha hb

private theorem map_comp_apply {A : Type uD} [Category.{vD} A]
    (U : A ⥤ RightModuleCat.{uR,uM} R) {X Y Z : A}
    (a : X ⟶ Y) (b : Y ⟶ Z) (x : U.obj X) :
    U.map b (U.map a x) = U.map (a ≫ b) x := by
  rw [U.map_comp, ModuleCat.comp_apply]

-- Realization sends the zero maps between column objects to zero, as they factor
-- through the rank-zero object and its realization is a zero module.
private theorem map_zero_on_columns {A : Type uD} [Category.{vD} A] [Preadditive A]
    {U : A ⥤ RightModuleCat.{uR,uM} R} {L : ℕ → A}
    (coords : ∀ n, U.obj (L n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (k l : ℕ) :
    U.map (0 : L k ⟶ L l) = 0 := by
  have : Subsingleton (U.obj (L 0)) := (coords 0).injective.subsingleton
  have h : U.map (0 : L k ⟶ L 0) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  have factor : (0 : L k ⟶ L 0) ≫ (0 : L 0 ⟶ L l) = 0 := zero_comp
  rw [← factor, U.map_comp, h, zero_comp]

/-- The sum square keeps the first block and appends the common summand. -/
theorem blockSumComparison : BlockSumComparison := by
  intro R S _ _ D E _ _ _ _ _ _ f F _ U_R U_S _ P Q r s τ e ht n m h c_R c_S hR hS
  let := preservesBinaryBiproducts_of_preservesBiproducts F
  have inl : F.map (biprod.inl ≫ c_R.hom) ≫ (e m).hom =
      (e (m - n)).hom ≫ biprod.inl ≫ c_S.hom := by
    apply intertwines_of_map_eq (transferCoordinates ht _ _ ?_)
    intro x t i
    simp only [Functor.map_comp, ModuleCat.comp_apply]
    rw [hR _ _, hS _ _]
    simp only [map_comp_apply, biprod.inl_fst, biprod.inl_snd]
    split
    · simp [map_zero_on_columns r, map_zero_on_columns s]
    · rw [U_S.map_id, U_R.map_id]
      exact ht (m - n) x t _
  have inr : F.map (biprod.inr ≫ c_R.hom) ≫ (e m).hom =
      (e n).hom ≫ biprod.inr ≫ c_S.hom := by
    apply intertwines_of_map_eq (transferCoordinates ht _ _ ?_)
    intro x t i
    simp only [Functor.map_comp, ModuleCat.comp_apply]
    rw [hR _ _, hS _ _]
    simp only [map_comp_apply, biprod.inr_fst, biprod.inr_snd]
    split
    · rw [U_S.map_id, U_R.map_id]
      exact ht n x t _
    · simp [map_zero_on_columns r, map_zero_on_columns s]
  apply (cancel_epi (F.mapBiprod (P (m - n)) (P n)).inv).mp
  simp only [Iso.inv_hom_id_assoc]
  apply biprod.hom_ext'
  · simpa only [Functor.map_comp, Category.assoc, Functor.mapBiprod_inv,
      biprod.inl_desc_assoc, biprod.inl_map_assoc] using inl
  · simpa only [Functor.map_comp, Category.assoc, Functor.mapBiprod_inv,
      biprod.inr_desc_assoc, biprod.inr_map_assoc] using inr

end KTheoryFoundations.ScalarColumnComparison
