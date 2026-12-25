import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_TensorScalarCycle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_SkeletalPages

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open AdvancedHomologicalAlgebra.FiniteFiltrationConvergence

universe u

namespace JointGeometry.PathSerre

open TensorRowSpecs (scalarClass)
open SkeletalSpecs (baseFiltration firstPageLayerIso skeletalLayerComparison)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.FilteredPages.Specs (object)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
set_option Elab.async false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

section ClosedRepresentatives

open FilteredPage

variable {K : CochainComplex (ModuleCat.{u} F₂) ℤ} {F : Filtration K}
variable (D : F03Specs.PageData F) (C : PageCohomology.Data F D)

private abbrev firstShort (p k : ℤ) :=
  PageCohomology.shortComplex F D 1 (by omega) p k

private def closedPageCycle (p k : ℤ) :
    (closed F (p+1) (k+1) : ModuleCat F₂) ⟶ (firstShort D p k).cycles :=
  Subobject.ofLE _ _ (closed_le_almost F 2 (p+1) (k+1)) ≫
    (firstShort D p k).liftCycles
      (PageCohomology.nextRepresentative F D 1 (p+1) (k+1))
      (C.next_cycle 1 (by omega) p k)

private theorem closedPageCycle_homologyπ (p k : ℤ) :
    closedPageCycle D C p k ≫ (firstShort D p k).homologyπ =
      closedToPage F D 2 (p+1) (k+1) ≫ (C.nextIso 1 (by omega) p k).hom := by
  have h := C.nextIso_formula 1 (by omega) p k
  have hh := congrArg (fun f => Subobject.ofLE (closed F (p+1) (k+1))
    (almost F 2 (p+1) (k+1)) (closed_le_almost F 2 (p+1) (k+1)) ≫ f) h.symm
  simpa only [closedPageCycle, closedToPage, Category.assoc] using! hh

private theorem closedPageCycle_iCycles (p k : ℤ) :
    closedPageCycle D C p k ≫ (firstShort D p k).iCycles =
      closedToPage F D 1 (p+1) (k+1) := by
  simp only [closedPageCycle, Category.assoc, ShortComplex.liftCycles_i]
  change Subobject.ofLE (closed F (p+1) (k+1)) (almost F 2 (p+1) (k+1)) _ ≫
    (Subobject.ofLE _ _ (PageCohomology.almost_succ_le F 1 (p+1) (k+1)) ≫ _) = _
  rw [← Category.assoc, Subobject.ofLE_comp_ofLE]
  rfl

private theorem closedToPage_first (p k : ℤ) :
    closedToPage F D 1 p k ≫ (C.firstIso p k).hom =
      closedCycles F p k ≫ (F.step p).homologyπ k ≫
        HomologicalComplex.homologyMap (F.projection p) k := by
  unfold closedToPage
  rw [Category.assoc, C.firstIso_formula]
  dsimp only [PageCohomology.firstClass]
  rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono ((F.graded p).iCycles k)).mp
  simp only [Category.assoc, HomologicalComplex.liftCycles_i, HomologicalComplex.cyclesMap_i]
  simp only [closedCycles, gradedRepresentative, ← Category.assoc, Subobject.ofLE_comp_ofLE,
    HomologicalComplex.liftCycles_i]

private def closedPageCycleAt (s n p k : ℤ) (hs : p = s+1) (hn : k = n+1) :
    (closed F p k : ModuleCat F₂) ⟶ (firstShort D s n).cycles :=
  eqToHom (congrArg₂ (fun i j => (closed F i j : ModuleCat F₂)) hs hn) ≫
    closedPageCycle D C s n

private theorem closedPageCycleAt_homologyπ (s n p k : ℤ)
    (hs : p = s+1) (hn : k = n+1) :
    closedPageCycleAt D C s n p k hs hn ≫ (firstShort D s n).homologyπ =
      closedToPage F D 2 p k ≫ eqToHom (congrArg₂ (object D 2) hs hn) ≫
        (C.nextIso 1 (by omega) s n).hom := by
  subst p; subst k
  simpa only [closedPageCycleAt, eqToHom_refl, Category.id_comp] using
    closedPageCycle_homologyπ D C s n

private theorem closedPageCycleAt_iCycles (s n p k : ℤ)
    (hs : p = s+1) (hn : k = n+1) :
    closedPageCycleAt D C s n p k hs hn ≫ (firstShort D s n).iCycles =
      closedToPage F D 1 p k ≫ eqToHom (congrArg₂ (object D 1) hs hn) := by
  subst p; subst k
  simpa only [closedPageCycleAt, eqToHom_refl, Category.id_comp, Category.comp_id] using
    closedPageCycle_iCycles D C s n

private theorem closedPageCycleAt_formulas (s n p k : ℤ)
    (hs : p = s+1) (hn : k = n+1) (c : (closed F p k : ModuleCat F₂)) :
    let T := firstShort D s n
    let z := closedPageCycleAt D C s n p k hs hn c
    reindex (object D 2) hs.symm hn.symm ((C.nextIso 1 (by omega) s n).inv (T.homologyπ z)) =
      closedToPage F D 2 p k c ∧
    reindex (object D 1) hs.symm hn.symm (T.iCycles z) = closedToPage F D 1 p k c := by
  subst p; subst k
  dsimp only
  have hπ := ConcreteCategory.congr_hom (closedPageCycleAt_homologyπ D C s n
    (s+1) (n+1) rfl rfl) c
  have hi := ConcreteCategory.congr_hom (closedPageCycleAt_iCycles D C s n
    (s+1) (n+1) rfl rfl) c
  simp only [congrArg₂, eqToHom_refl, Category.id_comp, Category.comp_id,
    ModuleCat.comp_apply] at hπ hi
  simp only [reindex, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  exact ⟨(congrArg (fun x => (C.nextIso 1 (by omega) s n).inv x) hπ).trans
    ((C.nextIso 1 (by omega) s n).hom_inv_id_apply _), hi⟩

private theorem closedPageCycle_nat (p : ℕ) (c : (closed F p p : ModuleCat F₂)) :
    TensorScalarSpecs.HasScalarCycle D C p c := by
  unfold TensorScalarSpecs.HasScalarCycle
  dsimp only
  have hs : (p : ℤ) = (p : ℤ) - 1 + 1 := by omega
  exact ⟨closedPageCycleAt D C _ _ p p hs hs c,
    closedPageCycleAt_formulas D C _ _ p p hs hs c⟩

end ClosedRepresentatives

/-- One scalar first-page cycle realizes both readings of the closed cochain. -/
theorem scalarCycle : TensorScalarSpecs.ScalarCycle.{u} :=
  fun _ A C₀ p c => closedPageCycle_nat A C₀ p c

section Normalization

variable {B : BasedCW.{u}}
variable (A : F03Specs.PageData (baseFiltration B))
variable (C₀ : PageCohomology.Data (baseFiltration B) A)

/-- The second-page reading maps to the ordinary class of the closed cochain. -/
theorem closedBaseClass (p : ℕ) (c : (closed (baseFiltration B) p p : ModuleCat F₂)) :
    (baseSecondPageIso B A p).hom (closedToPage (baseFiltration B) A 2 p p c) =
      scalarClass (B := B) p c := by
  have h := baseSecondPage_closed B A p
  unfold closedClass at h
  rw [Category.assoc, Category.assoc, imageSubobject_arrow_comp] at h
  exact ConcreteCategory.congr_hom h c

/-- A closed scalar cochain evaluates on the first page through its layer class. -/
theorem closedBaseLayer (p : ℕ) (c : (closed (baseFiltration B) p p : ModuleCat F₂)) :
    (firstPageLayerIso (𝟙 B.space) C₀ p p).hom (closedToPage (baseFiltration B) A 1 p p c) =
      HomologicalComplex.homologyMap ((baseFiltration B).projection p ≫
        ((skeletalLayerComparison (𝟙 B.space)).iso p).hom) p
        (((baseFiltration B).step p).homologyπ p (closedCycles (baseFiltration B) p p c)) := by
  have h := closedToPage_first A C₀ p p
  have h₀ := ConcreteCategory.congr_hom h c
  simp only [ModuleCat.comp_apply] at h₀
  rw [HomologicalComplex.homologyMap_comp]
  let m := (HomologicalComplex.homologyFunctor _ _ (p : ℤ)).map
    ((skeletalLayerComparison (𝟙 B.space)).iso p).hom
  exact congrArg (fun v => m v) h₀

end Normalization

end JointGeometry.PathSerre
