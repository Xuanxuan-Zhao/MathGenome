import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.StrongArcPruning
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Images
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.Shrink

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.Images
namespace TopicsUA.CSP

open UniversalAlgebra Strong
open OperationIdentitiesSpec (signature)
open Strong.SurjectivePreimagesSpec (relationRestriction)

open private arcConsistent_iff_support rootValues_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees

section

universe u v w

private theorem treeCover_solutionClosed {V : Type v} {W : Type w} {D : V → Type u}
    {n : ℕ} {A : ∀ x, Algebra (signature n) (D x)}
    {I : TableInstance D} {parent : W → V}
    {J : TableInstance (fun x => D (parent x))}
    (ht : ExpandedCoverSpec.treeCover I parent J) (hI : I.CompatibleSpec A) :
    IsSubuniverse (Algebra.pi (fun x => A (parent x))) J.solutionsSpec := by
  intro σ assignments hassignments k
  obtain ⟨l, h, hbij, hrows⟩ := ht.1 k
  let e : (J.table k).scope ≃ (I.table l).scope := Equiv.ofBijective
    (fun i => ⟨parent i.val, h i⟩) hbij
  let reindex := Equiv.piCongrLeft (fun j : (I.table l).scope => D j.val) e
  let row (i : Fin n) : ScopeTuple D (I.table l).scope :=
    reindex (fun j => assignments i j.val)
  have hcopy (i : Fin n) : ExpandedCoverSpec.copyRow parent h (row i) =
      (fun j : (J.table k).scope => assignments i j.val) := by
    exact reindex.symm_apply_apply (fun j : (J.table k).scope => assignments i j.val)
  have hrow (i : Fin n) : row i ∈ (I.table l).rows := by
    apply (hrows (row i)).mpr
    rw [hcopy]
    exact hassignments i k
  let r := (Algebra.pi (fun i : (I.table l).scope => A i.val)).op σ row
  have hr : r ∈ (I.table l).rows := hI l σ row hrow
  have he : (fun j : (J.table k).scope => (Algebra.pi (fun x => A (parent x))).op σ
      assignments j.val) = ExpandedCoverSpec.copyRow parent h r := by
    funext j
    change (A (parent j.val)).op σ (fun i => assignments i j.val) =
      (A (parent j.val)).op σ (fun i => ExpandedCoverSpec.copyRow parent h (row i) j)
    exact congrArg ((A (parent j.val)).op σ) (funext fun i => (congrFun (hcopy i) j).symm)
  change (fun j : (J.table k).scope =>
    (Algebra.pi (fun x => A (parent x))).op σ assignments j.val) ∈ (J.table k).rows
  rw [he]
  exact (hrows r).mp hr

private theorem treeCover_subdirect {V : Type v} {W : Type w} {D : V → Type u}
    [Finite W] {I : TableInstance D} {parent : W → V}
    {J : TableInstance (fun x => D (parent x))}
    (ht : ExpandedCoverSpec.treeCover I parent J) (hI : I.ArcConsistentSpec) :
    J.SubdirectSolutionsSpec := by
  have hcap : I.ArcConsistentCapSpec (fun x => (Set.univ : Set (D x))) := by
    apply (arcConsistent_iff_support I _).mpr
    intro k i a _
    obtain ⟨r, hr, he⟩ := (Table.subdirect_iff _).mp (hI k) i a
    exact ⟨r, hr, fun _ => Set.mem_univ _, he⟩
  intro j a
  obtain ⟨s, hs, he⟩ :=
    treeCover_capSubdirectSolutions ht hcap j ⟨a, Set.mem_univ a⟩
  exact ⟨fun i => (s i).val, (J.cap_solutions_iff _ s).mp hs, congrArg Subtype.val he⟩

/-- Recode a finite source algebra in the universe of the destination before applying
the chain image premise. The recoding homomorphism is bijective. -/
private theorem strongChainImageOfFiniteSource
    (imageChain : ImagesSpec.strongChainImage.{u, u})
    {n : ℕ} {X : Type v} {Y : Type u} [Finite X] [Finite Y]
    {M : Algebra (signature n) X} {N : Algebra (signature n) Y}
    (f : Hom M N) (hf : Function.Surjective f)
    {B C : Set X} (hB : IsStrong M () B) (hC : IsStrongIn M () C B) :
    IsStrongIn N () (f '' C) (f '' B) := by
  let X₀ := Shrink.{u} X
  let e : X ≃ X₀ := equivShrink.{u, v} X
  let M₀ : Algebra (signature n) X₀ :=
    ⟨fun σ a => e (M.op σ (fun i => e.symm (a i)))⟩
  let g : Hom M₀ M := ⟨e.symm, fun _ _ => e.symm_apply_apply _⟩
  let q : Hom M M₀ := ⟨e, fun σ a => by
    change e (M.op σ a) = e (M.op σ (fun i => e.symm (e (a i))))
    simp⟩
  have hg : Function.Surjective g := e.symm.surjective
  have hM₀ := IsStrongAmbient.of_surjective hB.some.ambient q e.surjective
  have himage := imageChain (f.comp g) (hf.comp hg)
    (IsStrong.preimage g hg hM₀ hB) (IsStrongIn.preimage g hg hM₀ hC)
  have hset (E : Set X) : (f.comp g) '' (g ⁻¹' E) = f '' E := by
    calc
      (f.comp g) '' (g ⁻¹' E) = f '' (g '' (g ⁻¹' E)) := (Set.image_image f g _).symm
      _ = f '' E := congrArg (Set.image f) (Set.image_preimage_eq E hg)
  change StepsSpec.isStrongIn N () (f '' C) (f '' B)
  simpa only [hset] using himage

end

/-- V207 conditional on the ordered, full SA03 propositions. -/
theorem strongArcPruning_conditional.{u, v}
    (_imageMultiple : ImagesSpec.multipleStepImage.{u, u})
    (imageChain : ImagesSpec.strongChainImage.{u, u}) :
    StrongArcPruningSpec.strongArcPruning.{u, v} := by
  classical
  intro n V D _ _ A I U hcompat harc hU hnonempty x
  refine ⟨?_, hU x⟩
  obtain ⟨W, hW, parent, J, root, hroot, htree, hvalues⟩ :=
    arcPruning_treeWitness I U x
  let _ : Finite W := hW
  subst x
  let P := fun j => A (parent j)
  let R := J.solutionsSpec
  have hR : IsSubuniverse (Algebra.pi P) R := treeCover_solutionClosed htree hcompat
  have hsub := treeCover_subdirect htree harc
  let f := relationProjection hR
  have hf (j : W) : Function.Surjective (f j) := by
    intro a
    obtain ⟨s, hs, he⟩ := hsub j a
    exact ⟨⟨s, hs⟩, he⟩
  let C : Set R := relationRestriction (fun j => U (parent j))
  have hCimage : f root '' C = ArcPruningTreesSpec.arcClosure I U (parent root) := by
    rw [← hvalues]
    ext a
    change a ∈ f root '' C ↔ a ∈ treeRootValues J root U
    rw [rootValues_iff]
    exact ⟨fun ⟨s, hs, he⟩ => ⟨s.val, s.property, hs, he⟩,
      fun ⟨s, hs, hc, he⟩ => ⟨⟨s, hs⟩, hc, he⟩⟩
  have hCne : C.Nonempty := by
    obtain ⟨a, ha⟩ := hnonempty (parent root)
    rw [← hCimage] at ha
    obtain ⟨s, hs, _⟩ := ha
    exact ⟨s, hs⟩
  have hn : 2 ≤ n := (hU (parent root)).some.ambient.2.1.1
  have hC : IsStrong hR.algebra () C :=
    isStrong_relationRestriction hR (fun j => U (parent j)) hn hf
      (fun j => hU (parent j)) hCne
  let B : Set R := f root ⁻¹' U (parent root)
  have hB : IsStrong hR.algebra () B :=
    IsStrong.preimage (f root) (hf root) hC.some.ambient (hU (parent root))
  have hBC : B ∩ C = C := Set.inter_eq_right.mpr (fun _ hs => hs root)
  have hchain : StepsSpec.isStrongIn hR.algebra () C B := by
    have hne : (B ∩ C).Nonempty := hBC.symm ▸ hCne
    simpa only [hBC] using (strongIntersection hB hC hne).1
  have hBimage : f root '' B = U (parent root) :=
    Set.image_preimage_eq _ (hf root)
  have himage : StepsSpec.isStrongIn (A (parent root)) () (f root '' C) (f root '' B) :=
    strongChainImageOfFiniteSource imageChain (f root) (hf root) hB hchain
  rwa [hCimage, hBimage] at himage

end TopicsUA.CSP

universe v8_closure_92ebd5932b2830c5_u0 v8_closure_92ebd5932b2830c5_u1
theorem _root_.«TopicsUA».«CSP».«strongArcPruning» : _root_.«TopicsUA».«CSP».«StrongArcPruningSpec».«strongArcPruning».{v8_closure_92ebd5932b2830c5_u0, v8_closure_92ebd5932b2830c5_u1} :=
  @_root_.«TopicsUA».«CSP».«strongArcPruning_conditional».{v8_closure_92ebd5932b2830c5_u0, v8_closure_92ebd5932b2830c5_u1} (@_root_.«TopicsUA».«CSP».«Strong».«multiple_step_image».{v8_closure_92ebd5932b2830c5_u0, v8_closure_92ebd5932b2830c5_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«strong_chain_image».{v8_closure_92ebd5932b2830c5_u0, v8_closure_92ebd5932b2830c5_u0})
