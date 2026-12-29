import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Sheaves
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Category.Ring.Colimits
noncomputable section
universe u
namespace FourVolumes.AN05.Realization
abbrev AbSheaf := @FourVolumes.AN05.AbSheaf.{u}
abbrev Rings := @FourVolumes.AN05.Rings.{u}
abbrev Modules := @FourVolumes.AN05.Modules.{u}
abbrev directImage := @FourVolumes.AN05.directImage.{u}
abbrev inclusion := @FourVolumes.AN05.inclusion.{u}
abbrev inverseImage := @FourVolumes.AN05.inverseImage.{u}
abbrev inverseImageStalk := @FourVolumes.AN05.inverseImageStalk.{u}
abbrev underlying := @FourVolumes.AN05.underlying.{u}
abbrev abKernel := @FourVolumes.AN05.abKernel.{u}
abbrev abImage := @FourVolumes.AN05.abImage.{u}
abbrev abCokernel := @FourVolumes.AN05.abCokernel.{u}
abbrev modKernel := @FourVolumes.AN05.modKernel.{u}
abbrev modImage := @FourVolumes.AN05.modImage.{u}
abbrev modCokernel := @FourVolumes.AN05.modCokernel.{u}
abbrev flabby := @FourVolumes.AN05.flabby.{u}
abbrev abEpi := @FourVolumes.AN05.abEpi.{u}
abbrev modEpi := @FourVolumes.AN05.modEpi.{u}
abbrev abExact := @FourVolumes.AN05.abExact.{u}
abbrev modExact := @FourVolumes.AN05.modExact.{u}
abbrev Scalars := @FourVolumes.AN05.Scalars.{u}
abbrev Sections := @FourVolumes.AN05.Sections.{u}
abbrev restrict := @FourVolumes.AN05.restrict.{u}
abbrev familyMap := @FourVolumes.AN05.familyMap.{u}
abbrev relations := @FourVolumes.AN05.relations.{u}
abbrev generates := @FourVolumes.AN05.generates.{u}
abbrev locallyFG := @FourVolumes.AN05.locallyFG.{u}
abbrev restrictTuple := @FourVolumes.AN05.restrictTuple.{u}
abbrev finiteRelationsOn := @FourVolumes.AN05.finiteRelationsOn.{u}
abbrev coherent := @FourVolumes.AN05.coherent.{u}
abbrev finitelyPresented := @FourVolumes.AN05.finitelyPresented.{u}
abbrev idealInclusion := @FourVolumes.AN05.idealInclusion.{u}
abbrev ringQuotient := @FourVolumes.AN05.ringQuotient.{u}
end FourVolumes.AN05.Realization

open CategoryTheory TopologicalSpace Opposite
namespace FourVolumes.AN05
variable {X : TopCat.{u}} {A B : AbSheaf X} {R : Rings X} {F G : Modules R}

theorem abLocalLift (f : A ⟶ B) (hf : abEpi f) :
    TopCat.Presheaf.IsLocallySurjective f.hom :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks f.hom).mpr hf

theorem modLocalLift (f : F ⟶ G) (hf : modEpi f) :
    TopCat.Presheaf.IsLocallySurjective ((SheafOfModules.toSheaf R).map f).hom :=
  abLocalLift ((SheafOfModules.toSheaf R).map f) hf

variable {U V W : Opens X} {n : ℕ}

theorem familyMap_restrict (F : Modules R) {U V W : Opens X} {n : ℕ} (s : Fin n → Sections F U)
    (h : V ≤ U) (k : W ≤ V) (a : Fin n → Scalars R V) :
    restrict F k (familyMap F s h a) = familyMap F s (k.trans h) (restrictTuple R k a) := by
  change F.val.restrictₛₗ (homOfLE k).op (∑ i, a i • restrict F h (s i)) =
    ∑ i, restrictTuple R k a i • restrict F (k.trans h) (s i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (F.val.map_smul (homOfLE k).op (a i) (F.val.map (homOfLE h).op (s i))).trans
    (congrArg (fun t : Sections F W => R.obj.map (homOfLE k).op (a i) • t)
      (F.val.map_comp_apply (homOfLE h).op (homOfLE k).op (s i)).symm)

theorem relations_restrict (F : Modules R) (s : Fin n → Sections F U)
    (h : V ≤ U) (k : W ≤ V) (a : Fin n → Scalars R V) (ha : a ∈ relations F s h) :
    restrictTuple R k a ∈ relations F s (k.trans h) := by
  change familyMap F s h a = 0 at ha
  change familyMap F s (k.trans h) _ = 0
  rw [← familyMap_restrict F s h k a, ha]
  exact map_zero (F.val.restrictₛₗ (homOfLE k).op)

/-- The sectionwise kernels form a sheaf on the opens below U. -/
theorem relations_glue (F : Modules R) (s : Fin n → Sections F U) (h : V ≤ U)
    {ι : Type*} (O : ι → Opens X) (k : ∀ i, O i ≤ V) (cover : V ≤ iSup O)
    (r : ∀ i, ↥(relations F s ((k i).trans h)))
    (compat : ∀ i j, restrictTuple R (inf_le_left : O i ⊓ O j ≤ O i) (r i).val =
      restrictTuple R inf_le_right (r j).val) :
    ∃! a : ↥(relations F s h), ∀ i, restrictTuple R (k i) a.val = (r i).val := by
  have hg (l : Fin n) : ∃! b : Scalars R V, ∀ i,
      R.obj.map (homOfLE (k i)).op b = (r i).val l := by
    apply TopCat.Sheaf.existsUnique_gluing' (C := RingCat.{u}) R O V
      (fun i => homOfLE (k i)) cover (fun i => (r i).val l)
    intro i j
    exact congrFun (compat i j) l
  choose a ha using fun l => (hg l).exists
  have e (i : ι) : restrictTuple R (k i) a = (r i).val := funext fun l => ha l i
  have mem : a ∈ relations F s h := by
    change familyMap F s h a = 0
    apply TopCat.Sheaf.eq_of_locally_eq' (underlying F) O V (fun i => homOfLE (k i)) cover
    intro i
    change restrict F (k i) (familyMap F s h a) = restrict F (k i) 0
    rw [familyMap_restrict, e, show restrict F (k i) 0 = 0 from
      map_zero (F.val.restrictₛₗ (homOfLE (k i)).op)]
    exact (r i).property
  refine ⟨⟨a, mem⟩, e, ?_⟩
  intro b hb
  exact Subtype.ext (funext fun l => (hg l).unique (fun i => congrFun (hb i) l) (ha l))

end FourVolumes.AN05

namespace FourVolumes.AN05
variable {X : TopCat.{u}} (K : Set X)
abbrev inverseAbSheaf (A : AbSheaf X) : AbSheaf (TopCat.of K) := inverseImage K A
abbrev inverseRings (R : Rings X) : Rings (TopCat.of K) := inverseImage K R
end FourVolumes.AN05
