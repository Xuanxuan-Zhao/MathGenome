import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveBaseChange
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableGeneralLinear
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Scalar extension on prescribed finite free coordinates and block isomorphisms. -/

open CategoryTheory CategoryTheory.Limits
open scoped Matrix

universe uR uS uM uD vD uE vE

namespace KTheoryFoundations.Specs.ScalarColumnComparison

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]
variable {D : Type uD} {E : Type uE} [Category.{vD} D] [Category.{vE} E]

/-- On a pure tensor, the chosen free-coordinate comparison applies the ring map
coordinatewise and multiplies by the tensor's scalar on the right. -/
def PureTensorCoordinates (f : R →+* S) {F : D ⥤ E}
    {U_R : D ⥤ RightModuleCat.{uR,uM} R}
    {U_S : E ⥤ RightModuleCat.{uS,max uM uS} S}
    (τ : F ⋙ U_S ≅ U_R ⋙ BaseChange.functor f)
    {P : ℕ → D} {Q : ℕ → E} (e : ∀ n, F.obj (P n) ≅ Q n)
    (r : ∀ n, U_R.obj (P n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R))
    (s : ∀ n, U_S.obj (Q n) ≃ₗ[Sᵐᵒᵖ] (Fin n → S)) : Prop :=
  ∀ n (x : U_R.obj (P n)) (t : S) (i : Fin n),
    s n (U_S.map (e n).hom ((τ.app (P n)).inv (BaseChange.tmul f x t))) i =
      f (r n x i) * t

/-- The coordinate action is left matrix multiplication on right-module columns. -/
def ActsByMatrix {n : ℕ} {U : D ⥤ RightModuleCat.{uR,uM} R} {P : D}
    (r : U.obj P ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (a : P ⟶ P)
    (g : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ x : U.obj P, r (U.map a x) = g *ᵥ r x

/-- In common addition the new summand is on the left of the categorical biproduct,
and occupies the final coordinates of the resulting column. -/
def IsBlockSum [Preadditive D] [HasFiniteBiproducts D] {U : D ⥤ RightModuleCat.{uR,uM} R}
    {P : ℕ → D} (r : ∀ n, U.obj (P n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R))
    {n m : ℕ} (h : n ≤ m) (c : P (m - n) ⊞ P n ≅ P m) : Prop :=
  ∀ (x : U.obj (P (m - n) ⊞ P n)) (i : Fin m),
    r m (U.map c.hom x) i =
      if hi : i.val < n then
        r n (U.map (biprod.snd : P (m - n) ⊞ P n ⟶ P n) x) ⟨i.val, hi⟩
      else
        r (m - n) (U.map (biprod.fst : P (m - n) ⊞ P n ⟶ P (m - n)) x)
          ⟨i.val - n, by omega⟩

/-- The conjugated scalar extension has the entrywise image as its matrix. -/
def MatrixComparison : Prop :=
  ∀ {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    {D : Type uD} {E : Type uE} [Category.{vD} D] [Category.{vE} E]
    (f : R →+* S) (F : D ⥤ E)
    (U_R : D ⥤ RightModuleCat.{uR,uM} R) (U_S : E ⥤ RightModuleCat.{uS,max uM uS} S)
    (τ : F ⋙ U_S ≅ U_R ⋙ BaseChange.functor f)
    (P : ℕ → D) (Q : ℕ → E) (e : ∀ n, F.obj (P n) ≅ Q n)
    (r : ∀ n, U_R.obj (P n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R))
    (s : ∀ n, U_S.obj (Q n) ≃ₗ[Sᵐᵒᵖ] (Fin n → S)),
    PureTensorCoordinates f τ e r s →
      ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) R) (a : P n ⟶ P n),
        ActsByMatrix (U := U_R) (r n) a g →
        ActsByMatrix (U := U_S) (s n) ((e n).inv ≫ F.map a ≫ (e n).hom) (g.map f)

/-- Scalar extension intertwines the prescribed morphism and its entrywise image. -/
def MatrixIntertwining : Prop :=
  ∀ {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    {D : Type uD} {E : Type uE} [Category.{vD} D] [Category.{vE} E]
    {f : R →+* S} {F : D ⥤ E}
    {U_R : D ⥤ RightModuleCat.{uR,uM} R} {U_S : E ⥤ RightModuleCat.{uS,max uM uS} S}
    [U_S.Faithful] {P : ℕ → D} {Q : ℕ → E}
    {r : ∀ n, U_R.obj (P n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)}
    {s : ∀ n, U_S.obj (Q n) ≃ₗ[Sᵐᵒᵖ] (Fin n → S)}
    (τ : F ⋙ U_S ≅ U_R ⋙ BaseChange.functor f) (e : ∀ n, F.obj (P n) ≅ Q n),
    PureTensorCoordinates f τ e r s →
      ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) R) (a : P n ⟶ P n) (b : Q n ⟶ Q n),
        ActsByMatrix (U := U_R) (r n) a g →
        ActsByMatrix (U := U_S) (s n) b (g.map f) →
        F.map a ≫ (e n).hom = (e n).hom ≫ b

/-- In particular the intertwining uses the prescribed entrywise map of finite GL. -/
def FiniteGLComparison : Prop :=
  ∀ {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    {D : Type uD} {E : Type uE} [Category.{vD} D] [Category.{vE} E]
    {f : R →+* S} {F : D ⥤ E}
    {U_R : D ⥤ RightModuleCat.{uR,uM} R} {U_S : E ⥤ RightModuleCat.{uS,max uM uS} S}
    [U_S.Faithful] {P : ℕ → D} {Q : ℕ → E}
    {r : ∀ n, U_R.obj (P n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)}
    {s : ∀ n, U_S.obj (Q n) ≃ₗ[Sᵐᵒᵖ] (Fin n → S)}
    (τ : F ⋙ U_S ≅ U_R ⋙ BaseChange.functor f) (e : ∀ n, F.obj (P n) ≅ Q n),
    PureTensorCoordinates f τ e r s →
      ∀ (n : ℕ) (g : StableLinear.FiniteGL R n) (a : P n ≅ P n) (b : Q n ≅ Q n),
        ActsByMatrix (U := U_R) (r n) a.hom g.val →
        ActsByMatrix (U := U_S) (s n) b.hom (StableLinear.finiteMap f n g).val →
        F.mapIso a ≪≫ e n = e n ≪≫ b

/-- Scalar extension carries the common-addition coordinates through its actual
binary biproduct comparison. -/
def BlockSumComparison : Prop :=
  ∀ {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    {D : Type uD} {E : Type uE} [Category.{vD} D] [Category.{vE} E]
    [Preadditive D] [Preadditive E] [HasFiniteBiproducts D] [HasFiniteBiproducts E]
    {f : R →+* S} {F : D ⥤ E} [F.Additive]
    {U_R : D ⥤ RightModuleCat.{uR,uM} R} {U_S : E ⥤ RightModuleCat.{uS,max uM uS} S}
    [U_S.Faithful] {P : ℕ → D} {Q : ℕ → E}
    {r : ∀ n, U_R.obj (P n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)}
    {s : ∀ n, U_S.obj (Q n) ≃ₗ[Sᵐᵒᵖ] (Fin n → S)}
    (τ : F ⋙ U_S ≅ U_R ⋙ BaseChange.functor f) (e : ∀ n, F.obj (P n) ≅ Q n),
    PureTensorCoordinates f τ e r s →
      ∀ {n m : ℕ} (h : n ≤ m)
        (c_R : P (m - n) ⊞ P n ≅ P m) (c_S : Q (m - n) ⊞ Q n ≅ Q m),
        IsBlockSum (U := U_R) r h c_R →
        IsBlockSum (U := U_S) s h c_S →
        letI := preservesBinaryBiproducts_of_preservesBiproducts F
        F.map c_R.hom ≫ (e m).hom =
          (F.mapBiprod _ _).hom ≫ biprod.map (e (m - n)).hom (e n).hom ≫ c_S.hom

end KTheoryFoundations.Specs.ScalarColumnComparison
