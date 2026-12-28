import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Complexes

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe v u

noncomputable section

abbrev Cochains (A : Type u) [Category.{v} A] [Preadditive A] :
    Type (max u v) :=
  CochainComplex A ℤ

abbrev CochainMap (A : Type u) [Category.{v} A] [Preadditive A] (X Y : CochainComplex A ℤ) :
    Type v :=
  X ⟶ Y

abbrev CochainHomotopy {A : Type u} [Category.{v} A] [Preadditive A] {X Y : CochainComplex A ℤ} (f g : X ⟶ Y) :
    Type v :=
  Homotopy f g

abbrev CochainHomotopyCategory (A : Type u) [Category.{v} A] [Preadditive A] :
    Type (max u v) :=
  HomotopyCategory A (ComplexShape.up ℤ)

abbrev cochainQuotient (A : Type u) [Category.{v} A] [Preadditive A] :
    CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient A (ComplexShape.up ℤ)

abbrev cohomology (A : Type u) [Category.{v} A] [Abelian A] (n : ℤ) :
    CochainComplex A ℤ ⥤ A :=
  HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n

abbrev homotopyCohomology (A : Type u) [Category.{v} A] [Abelian A] (n : ℤ) :
    HomotopyCategory A (ComplexShape.up ℤ) ⥤ A :=
  HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n

abbrev IsQuasiIsomorphism {A : Type u} [Category.{v} A] [Abelian A] {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    Prop :=
  QuasiIso f

theorem cochainQuotient_map_eq_iff {A : Type u} [Category.{v} A] [Preadditive A] {X Y : CochainComplex A ℤ} (f g : X ⟶ Y) :
    (cochainQuotient A).map f = (cochainQuotient A).map g ↔
      Nonempty (CochainHomotopy (f - g) 0) := by
  rw [← sub_eq_zero, ← Functor.map_sub]
  exact HomotopyCategory.quotient_map_eq_zero_iff (f - g)

theorem cohomologyPresentation (A : Type u) [Category.{v} A] [Abelian A] (X : CochainComplex A ℤ) (n : ℤ) :
    Nonempty (IsLimit (KernelFork.ofι (X.iCycles n) (X.iCycles_d n (n + 1)))) ∧
    X.toCycles (n - 1) n ≫ X.iCycles n = X.d (n - 1) n ∧
    Nonempty (IsColimit (CokernelCofork.ofπ (X.homologyπ n)
      (X.toCycles_comp_homologyπ (n - 1) n))) ∧
    (cohomology A n).obj X = X.homology n := by
  refine ⟨⟨X.cyclesIsKernel n (n + 1) ?_⟩, X.toCycles_i (n - 1) n,
    ⟨X.homologyIsCokernel (n - 1) n ?_⟩, rfl⟩
  · exact ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
  · exact ComplexShape.prev_eq' _ (ComplexShape.up_mk _ _ (sub_add_cancel n 1))

theorem isQuasiIsomorphism_iff {A : Type u} [Category.{v} A] [Abelian A] {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    IsQuasiIsomorphism f ↔ ∀ n : ℤ, IsIso ((cohomology A n).map f) := by
  exact (quasiIso_iff f).trans (forall_congr' fun n =>
    quasiIsoAt_iff_isIso_homologyMap f n)

end

end JointFoundations.FND08
