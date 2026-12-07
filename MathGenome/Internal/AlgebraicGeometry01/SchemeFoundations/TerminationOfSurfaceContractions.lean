import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.TerminationOfSurfaceContractions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DifferentialChernClasses
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ContractedCurveCartierDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeClosedPoints
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CastelnuovoContraction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

set_option linter.style.haveILetI false

namespace SchemeFoundations.TerminationOfSurfaceContractions

open Specs.SchemeFoundations.TerminationOfSurfaceContractions
open Specs.SchemeFoundations.DifferentialChernClasses (HOne)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentials)

variable {k : Type u} [Field k]

/-- The numerical bound is the dimension of a finite-dimensional space. -/
theorem finiteDifferentialCohomology (X : Surface k) : Module.Finite k (HOne X.map) := by
  haveI : LocallyOfFiniteType X.map := by
    haveI := X.smooth
    infer_instance
  have hcoh := CoherentDifferentials.coherent X.map
  rcases X.projective with ⟨n, i, hi, hp⟩
  haveI := hi
  have finite := SerreVanishingFiniteness.finiteCohomology (.of k) n i _ hcoh 1
  rwa [hp] at finite

private theorem ContractionSequence.append {r s : ℕ} {X Y Z : Surface k}
    (seq : ContractionSequence r X Y) (tail : ContractionSequence s Y Z) :
    ContractionSequence (r + s) X Z := by
  induction seq with
  | nil => simpa using tail
  | @cons n A B C E i f step seq ih =>
    rw [Nat.add_right_comm]
    exact .cons i f step (ih tail)

variable [IsAlgClosed k]

/-- A largest realizable length gives a terminal surface once the uniform bound
and the existence of a step at any chosen curve are established. -/
private theorem termination_of_bound
    (existsStep : contractionExistsType.{u}) (bound : lengthBoundType.{u}) :
    terminationType.{u} := by
  classical
  intro k _ _ X
  let P (n : ℕ) : Prop := ∃ Y : Surface k, ContractionSequence n X Y
  let d := Module.finrank k (HOne X.map)
  let r := Nat.findGreatest P d
  obtain ⟨Y, seq⟩ : P r := Nat.findGreatest_spec (Nat.zero_le d) ⟨X, .nil X⟩
  refine ⟨r, Y, seq, bound seq, ?_⟩
  intro E i hi
  obtain ⟨Z, f, hf⟩ := existsStep Y i hi
  have longer := ContractionSequence.append seq (.cons i f hf (.nil Z))
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) (bound longer) ⟨Z, longer⟩

private theorem disjoint_open_sets {X : Scheme.{u}} {U V : X.Opens} (h : Disjoint U V) :
    Disjoint (U : Set X) (V : Set X) :=
  Set.disjoint_iff_inter_eq_empty.mpr (congrArg (fun W : X.Opens => (W : Set X)) (disjoint_iff.mp h))

private theorem dimension_of_integral_cover {J : Type u} {X : Scheme.{u}}
    {Y : J → Scheme.{u}} (j : ∀ a, Y a ⟶ X) [∀ a, IsOpenImmersion (j a)]
    (hcov : ⨆ a, (j a).opensRange = ⊤) (hirr : ∀ a, IrreducibleSpace (Y a))
    (hclosed : ∀ a, IsClosed (Set.range (j a))) (hd : ∀ a, topologicalKrullDim (Y a) = 2)
    (C : irreducibleComponents X) : topologicalKrullDim ↥C.1 = 2 := by
  obtain ⟨x, hx⟩ := C.2.1.nonempty
  have hxt : x ∈ ⨆ a, (j a).opensRange := hcov ▸ Opens.mem_top x
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hxt
  have hpre : (C.1 ∩ Set.range (j a)).Nonempty := ⟨x, hx, ha⟩
  haveI := hirr a
  have hC : (j a) ⁻¹' C.1 = Set.univ := by
    have h := preimage_mem_irreducibleComponents C.2 (j a).isOpenEmbedding hpre
    rwa [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at h
  have hsub : Set.range (j a) ⊆ C.1 := by
    rintro _ ⟨z, rfl⟩
    have : z ∈ (j a) ⁻¹' C.1 := hC ▸ Set.mem_univ z
    exact this
  have hrev : C.1 ⊆ Set.range (j a) := by
    have h := subset_closure_inter_of_isPreirreducible_of_isOpen C.2.1.2
      (j a).isOpenEmbedding.isOpen_range hpre
    exact h.trans (closure_minimal Set.inter_subset_right (hclosed a))
  have he := (j a).isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _
  rw [hsub.antisymm hrev] at he
  exact he.symm.trans (hd a)

private theorem topCartier (X : Scheme.{u}) :
    _root_.SchemeFoundations.DivisorSpecs.IsEffectiveCartier (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hx, 1, one_mem _, Ideal.span_singleton_one.symm⟩

private theorem comap_ker_eq_top_of_disjoint {A B Z : Scheme.{u}}
    (i : A ⟶ Z) (j : B ⟶ Z) [IsClosedImmersion i]
    (h : Disjoint (Set.range i) (Set.range j)) : i.ker.comap j = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply SetLike.coe_injective
  rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq, Closeds.coe_bot]
  exact Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
    Set.disjoint_left.mp h hx ⟨x, rfl⟩

private theorem closedSection {X Y : Scheme.{u}} (p : Y ⟶ X) [IsSeparated p]
    (i : X ⟶ Y) (h : i ≫ p = 𝟙 X) : IsClosedImmersion i := by
  haveI : IsClosedImmersion (i ≫ p) := h ▸ inferInstance
  exact IsClosedImmersion.of_comp i p

omit [IsAlgClosed k] in
private theorem pullback_center {Y P : Scheme.{u}} (i : P ⟶ Y) [IsClosedImmersion i]
    (y : Spec (.of k) ⟶ Y) [IsClosedImmersion y] :
    y.ker.comap i = ⊤ ∨ ∃ x : P, IsClosed ({x} : Set P) ∧
      y.ker.comap i = (P.fromSpecResidueField x).ker := by
  let f := pullback.fst i y
  let g := pullback.snd i y
  haveI : IsClosedImmersion f := inferInstance
  haveI : IsClosedImmersion g := inferInstance
  have hker : f.ker = y.ker.comap i := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion y i
  by_cases h : Nonempty (pullback i y : Scheme)
  · obtain ⟨z⟩ := h
    haveI : Surjective g := ⟨fun w => ⟨z, Subsingleton.elim _ _⟩⟩
    haveI : IsIso g := isIso_of_isClosedImmersion_of_surjective g
    let j : Spec (.of k) ⟶ P := inv g ≫ f
    let x : P := j (IsLocalRing.closedPoint k)
    have hj : j.ker = f.ker := Scheme.Hom.ker_comp_of_isIso _ _
    haveI : IsClosedImmersion j := inferInstance
    have hr : Set.range j = {x} := by
      ext w
      constructor
      · rintro ⟨a, rfl⟩
        exact Set.mem_singleton_iff.mpr (congrArg j (Subsingleton.elim a _))
      · rintro (rfl : w = x)
        exact ⟨_, rfl⟩
    have hx := j.isClosedEmbedding.isClosed_range
    rw [hr] at hx
    have hf : Spec.map (P.descResidueField (Scheme.stalkClosedPointTo j)) ≫
        P.fromSpecResidueField x = j :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k P j
    haveI : IsClosedImmersion (P.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    haveI : IsClosedImmersion (Spec.map (P.descResidueField (Scheme.stalkClosedPointTo j))) := by
      haveI : IsClosedImmersion (Spec.map (P.descResidueField (Scheme.stalkClosedPointTo j)) ≫
          P.fromSpecResidueField x) := Eq.mpr (congrArg IsClosedImmersion hf) inferInstance
      exact IsClosedImmersion.of_comp_isClosedImmersion
        (Spec.map (P.descResidueField (Scheme.stalkClosedPointTo j))) (P.fromSpecResidueField x)
    haveI : Surjective (Spec.map (P.descResidueField (Scheme.stalkClosedPointTo j))) :=
      ⟨fun w => ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩
    haveI : IsIso (Spec.map (P.descResidueField (Scheme.stalkClosedPointTo j))) :=
      isIso_of_isClosedImmersion_of_surjective _
    exact Or.inr ⟨x, hx, hker.symm.trans (hj.symm.trans (hf ▸ Scheme.Hom.ker_comp_of_isIso
      (Spec.map (P.descResidueField (Scheme.stalkClosedPointTo j))) (P.fromSpecResidueField x)))⟩
  · haveI : IsEmpty (pullback i y : Scheme) := not_nonempty_iff.mp h
    left
    rw [← hker]
    exact Scheme.Hom.ker_eq_top_iff_isEmpty f |>.mpr inferInstance

omit [IsAlgClosed k] in
private theorem linearIndependent_of_triangular {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {n : ℕ} (v : Fin n → V) (test : Fin n → V →ₗ[k] W)
    (diag : ∀ j, test j (v j) ≠ 0) (upper : ∀ j i, j < i → test j (v i) = 0) :
    LinearIndependent k v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let P (m : ℕ) := ∀ j : Fin n, j.val = m → a j = 0
  have hP : ∀ m, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj
      have hs := congrArg (test j) ha
      rw [map_sum, map_zero] at hs
      have he : (∑ i : Fin n, test j (a i • v i)) = test j (a j • v j) :=
        Finset.sum_eq_single j (fun i _ hne => by
          rw [map_smul]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ih i.val (by rw [← hj]; exact show i.val < j.val from hlt) i rfl, zero_smul]
          · rw [upper j i hgt, smul_zero]) (fun h => (h (Finset.mem_univ _)).elim)
      rw [he, map_smul] at hs
      exact (smul_eq_zero.mp hs).resolve_right (diag j)
  exact hP j.val j rfl

open Specs.SchemeFoundations.BlowupOfIdeal (blowup imageIdeal)
open Specs.SchemeFoundations.BlowupUniversalProperty (FlatBaseChangeStatement)

private theorem ker_comp_comap_open {P X Y : Scheme.{u}} (g : P ⟶ X) (j : X ⟶ Y)
    [IsClosedImmersion g] [IsClosedImmersion j] : (g ≫ j).ker.comap j = g.ker := by
  have hsq : IsPullback g (𝟙 P) j (g ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  calc
    (g ≫ j).ker.comap j = (pullback.fst j (g ≫ j)).ker :=
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _).symm
    _ = (hsq.isoPullback.hom ≫ pullback.fst j (g ≫ j)).ker :=
      (Scheme.Hom.ker_comp_of_isIso _ _).symm
    _ = g.ker := congrArg Scheme.Hom.ker hsq.isoPullback_hom_fst

private theorem ideals_eq_of_open_cover {J : Type u} {X : Scheme.{u}}
    {S : J → Scheme.{u}} (a : ∀ j, S j ⟶ X) [∀ j, IsOpenImmersion (a j)]
    (ha : ⨆ j, (a j).opensRange = ⊤) {I K : X.IdealSheafData}
    (h : ∀ j, I.comap (a j) = K.comap (a j)) : I = K := by
  let U (j : Σ j, (S j).affineOpens) : X.affineOpens :=
    ⟨a j.1 ''ᵁ j.2.1, j.2.2.image_of_isOpenImmersion (a j.1)⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U ?_ fun ⟨i, V⟩ => ?_
  · rw [← ha]
    apply le_antisymm
    · rw [iSup_le_iff]
      exact fun ⟨i, V⟩ ↦ (a i).image_le_opensRange V.1 |>.trans (le_iSup (fun j => (a j).opensRange) i)
    · rw [iSup_le_iff]
      intro i x hx
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨_, ⟨V, hV, rfl⟩, hz, _⟩ := (S i).isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ z) isOpen_univ
      exact Opens.mem_iSup.mpr ⟨⟨i, V, hV⟩, z, hz, rfl⟩
  · have hV := congrArg (fun M : (S i).IdealSheafData => M.ideal V) (h i)
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hV
    exact Ideal.comap_injective_of_surjective ((a i).appIso V.1).inv.hom
      ((a i).appIso V.1).symm.commRingCatIsoToRingEquiv.surjective hV

private theorem glueBlowup (flatBC : FlatBaseChangeStatement.{u})
    {J : Type u} {X Y : Scheme.{u}} {S T : J → Scheme.{u}}
    (a : ∀ j, S j ⟶ X) (b : ∀ j, T j ⟶ Y)
    [∀ j, IsOpenImmersion (a j)] [∀ j, IsOpenImmersion (b j)]
    (ha : ⨆ j, (a j).opensRange = ⊤)
    (hda : Pairwise (fun i j => Disjoint (a i).opensRange (a j).opensRange))
    (hb : ⨆ j, (b j).opensRange = ⊤)
    (hdb : Pairwise (fun i j => Disjoint (b i).opensRange (b j).opensRange))
    (I : Y.IdealSheafData) (f : X ⟶ Y) (g : ∀ j, S j ⟶ T j)
    (hfg : ∀ j, a j ≫ f = g j ≫ b j)
    (hlocal : ∀ j, ∃ e : S j ≅ (blowup (T j) (I.comap (b j))).left,
      e.hom ≫ (blowup (T j) (I.comap (b j))).hom = g j) :
    ∃ e : X ≅ (blowup Y I).left, e.hom ≫ (blowup Y I).hom = f := by
  classical
  let π := (blowup Y I).hom
  let J' (j : J) := I.comap (b j)
  let π' (j : J) := (blowup (T j) (J' j)).hom
  have hbc (j : J) : ∃ l, IsPullback l (π' j) π (b j) := by
    obtain ⟨_, _, _, _, _, _, _, ⟨l, hl, _⟩⟩ := flatBC I (b j)
    exact ⟨l, hl.2⟩
  choose l hl using hbc
  choose e he using hlocal
  let c (j : J) : S j ⟶ (blowup Y I).left := (e j).hom ≫ l j
  haveI hop (j : J) : IsOpenImmersion (l j) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hl j).flip inferInstance
  haveI (j : J) : IsOpenImmersion (c j) := inferInstanceAs
    (IsOpenImmersion ((e j).hom ≫ l j))
  have hr (j : J) : (c j).opensRange = π ⁻¹ᵁ (b j).opensRange := by
    let w := (e j) ≪≫ (hl j).isoPullback
    have hw : w.hom ≫ pullback.fst π (b j) = c j := by
      change ((e j).hom ≫ (hl j).isoPullback.hom) ≫ pullback.fst π (b j) = _
      rw [Category.assoc, IsPullback.isoPullback_hom_fst]
    apply Opens.ext
    change Set.range (c j) = _
    rw [← hw]
    exact (w.hom.homeomorph.surjective.range_comp (pullback.fst π (b j))).trans
      (congrArg (fun U : (blowup Y I).left.Opens => (U : Set (blowup Y I).left))
        (Scheme.Hom.opensRange_pullbackFst (f := b j) (g := π)))
  have hc : (⨆ j, (c j).opensRange) = ⊤ := by
    simp_rw [hr]
    rw [← π.preimage_iSup, hb, π.preimage_top]
  have hdc : Pairwise (fun i j => Disjoint (c i).opensRange (c j).opensRange) := by
    intro i j hij
    rw [hr, hr, disjoint_iff, ← π.preimage_inf, disjoint_iff.mp (hdb hij), π.preimage_bot]
  obtain ⟨ha'⟩ := nonempty_isColimit_cofanMk_of a ha hda
  obtain ⟨hc'⟩ := nonempty_isColimit_cofanMk_of c hc hdc
  let E := ha'.coconePointUniqueUpToIso hc'
  refine ⟨E, ha'.hom_ext fun j => ?_⟩
  obtain ⟨j⟩ := j
  change a j ≫ (E.hom ≫ π) = a j ≫ f
  have hE : a j ≫ E.hom = c j := ha'.comp_coconePointUniqueUpToIso_hom hc' (Discrete.mk j)
  rw [← Category.assoc, hE, hfg]
  change ((e j).hom ≫ l j) ≫ π = g j ≫ b j
  rw [Category.assoc, (hl j).w, ← Category.assoc, he]

open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.ProjectiveSurfaceComponents
  (ProjectiveComponentsStatement CoproductSurfaceStatement)
open Specs.SchemeFoundations.ProjectiveMorphismCalculus (properStatement)
open Specs.SchemeFoundations.CastelnuovoContraction (contractionType)

private theorem contraction_of_components
    (components : ProjectiveComponentsStatement.{u}) (coproduct : CoproductSurfaceStatement.{u})
    (proper : properStatement.{u}) (flatBC : FlatBaseChangeStatement.{u})
    (boundary : Specs.SchemeFoundations.BlowupUniversalProperty.BoundaryCasesStatement.{u})
    (contract : contractionType.{u}) : contractionExistsType.{u} := by
  classical
  intro k _ _ X E i hi
  haveI : Smooth X.map := X.smooth
  obtain ⟨hfinite, Us, hUs, hpart, hmaps, _⟩ := components X.map X.projective X.dimension
  have hiFull := hi
  obtain ⟨hiClosed, hirat, C, U, hU, hUint, hdU, j, hjClosed, hji, hjSelf⟩ := hi
  have hUsC : Us C = U := Opens.ext ((hUs C).trans hU.symm)
  subst U
  haveI : IsClosedImmersion i := hiClosed
  haveI : IsClosedImmersion j := hjClosed
  haveI : IsIntegral (Us C).toScheme := hUint
  haveI : Smooth ((Us C).ι ≫ X.map) := (hmaps C).1
  have hjrat : Nonempty
      (Over.mk (j ≫ (Us C).ι ≫ X.map) ≅
       Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec (.of k)) 1) := by
    rwa [← Category.assoc, hji]
  obtain ⟨Yc, qc, hYint, hYsmooth, hYproj, hYdim, yc, hyc, hyclosed, ec, hec, hExc⟩ :=
    contract ((Us C).ι ≫ X.map) (hmaps C).2 hdU j hjrat hjSelf
  let J := Option {D : irreducibleComponents X.scheme // D ≠ C}
  let index : J ≃ irreducibleComponents X.scheme := Equiv.optionSubtypeNe C
  haveI : Finite J := Finite.of_equiv _ index.symm
  let S (o : J) := (Us (index o)).toScheme
  let a (o : J) : S o ⟶ X.scheme := (Us (index o)).ι
  haveI (o : J) : IsOpenImmersion (a o) := inferInstanceAs (IsOpenImmersion (Us (index o)).ι)
  have hda : Pairwise (fun o p => Disjoint (a o).opensRange (a p).opensRange) := by
    intro o p hop
    simpa only [a, Scheme.Opens.opensRange_ι] using hpart.disjoint (index.injective.ne hop)
  have hca : (⨆ o, (a o).opensRange) = ⊤ := by
    simp only [a, Scheme.Opens.opensRange_ι]
    exact (index.surjective.iSup_comp Us).trans hpart.cover
  let T : J → Scheme.{u}
    | none => Yc
    | some o => (Us o.1).toScheme
  let q : ∀ o, T o ⟶ Spec (.of k)
    | none => qc
    | some o => (Us o.1).ι ≫ X.map
  have hs (o : J) : Smooth (q o) := by cases o; exacts [hYsmooth, (hmaps _).1]
  have hp (o : J) : ClassicallyProjective (q o) := by cases o; exacts [hYproj, (hmaps _).2]
  have ht (o : J) : IsIntegral (T o) := by cases o; exacts [hYint, hpart.integral _]
  have hd (o : J) : topologicalKrullDim (T o) = 2 := by
    cases o with
    | none => exact hYdim
    | some o =>
      change topologicalKrullDim ↥(Us o.1) = 2
      exact ((congrArg (fun V : Set X.scheme => topologicalKrullDim ↥V) (hUs o.1)).trans
        (X.dimension o.1))
  let b (o : J) : T o ⟶ ∐ T := Sigma.ι T o
  haveI (o : J) : IsOpenImmersion (b o) := inferInstanceAs (IsOpenImmersion (Sigma.ι T o))
  obtain ⟨hys, hyp, hparts, _, _⟩ := coproduct q hs hp ht hd
  have ht' (o : J) : IrreducibleSpace (T o) := by
    haveI := ht o
    infer_instance
  have hclosed (o : J) : IsClosed (Set.range (b o)) := hparts.closed o
  haveI (o : J) : IsClosedImmersion (b o) := .of_isPreimmersion _ (hclosed o)
  let Y : Surface k :=
    ⟨∐ T, Sigma.desc q, hys, hyp,
      dimension_of_integral_cover b hparts.cover ht' hclosed hd⟩
  let y : Spec (.of k) ⟶ Y.scheme := yc ≫ b none
  have hyo : y ≫ Y.map = 𝟙 _ := by
    change (yc ≫ Sigma.ι T none) ≫ Sigma.desc q = 𝟙 _
    rw [Category.assoc, Sigma.ι_comp_desc]
    exact hyc
  haveI : IsSeparated qc := (proper qc hYproj).toIsSeparated
  haveI : IsClosedImmersion yc := closedSection qc yc hyc
  haveI : IsClosedImmersion y := inferInstanceAs (IsClosedImmersion (yc ≫ b none))
  have hyc' : IsClosed ({y (IsLocalRing.closedPoint k)} : Set Y.scheme) := by
    have eq : Set.range y = {y (IsLocalRing.closedPoint k)} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz⟩ => hz.symm.trans (congrArg y (Subsingleton.elim z _)),
        fun h => ⟨_, h.symm⟩⟩
    rw [← eq]
    exact y.isClosedEmbedding.isClosed_range
  let g : ∀ o, S o ⟶ T o
    | none => ec.hom ≫ (blowup Yc yc.ker).hom
    | some _ => 𝟙 _
  have hgo (o : J) : g o ≫ q o = a o ≫ X.map := by
    cases o with
    | none => exact hec
    | some o => exact Category.id_comp _
  obtain ⟨col⟩ := nonempty_isColimit_cofanMk_of a hca hda
  let f : X.scheme ⟶ Y.scheme := col.desc (Cofan.mk _ fun o => g o ≫ b o)
  have hf (o : J) : a o ≫ f = g o ≫ b o := col.fac _ (Discrete.mk o)
  have hfo : f ≫ Y.map = X.map := by
    apply col.hom_ext
    rintro ⟨o⟩
    change a o ≫ (f ≫ Sigma.desc q) = a o ≫ X.map
    rw [← Category.assoc, hf o, Category.assoc]
    change g o ≫ Sigma.ι T o ≫ Sigma.desc q = a o ≫ X.map
    rw [Sigma.ι_comp_desc, hgo]
  let I := y.ker
  have hInone : I.comap (b none) = yc.ker := ker_comp_comap_open yc _
  have hIother (o : {D : irreducibleComponents X.scheme // D ≠ C}) :
      I.comap (b (some o)) = ⊤ := by
    apply comap_ker_eq_top_of_disjoint
    have hd' : Disjoint (Set.range (b none)) (Set.range (b (some o))) := by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange]
      exact disjoint_open_sets (hparts.disjoint (by simp : (none : J) ≠ some o))
    apply hd'.mono_left
    rintro _ ⟨z, rfl⟩
    exact ⟨yc z, rfl⟩
  have hlocal (o : J) : ∃ e : S o ≅ (blowup (T o) (I.comap (b o))).left,
      e.hom ≫ (blowup (T o) (I.comap (b o))).hom = g o := by
    cases o with
    | none =>
      rw [hInone]
      exact ⟨ec, rfl⟩
    | some o =>
      rw [hIother]
      let π := (blowup (T (some o)) ⊤).hom
      haveI : IsIso π := boundary.2.1 (T (some o))
      exact ⟨(asIso π).symm, IsIso.inv_hom_id π⟩
  obtain ⟨e, he⟩ := glueBlowup flatBC a b hca hda hparts.cover hparts.disjoint I f g hf hlocal
  refine ⟨Y, f, hiFull, y, hyo, hyc', e, he, hfo, ?_⟩
  change (I.comap _).comap e.hom = _
  rw [← Scheme.IdealSheafData.comap_comp, he]
  apply ideals_eq_of_open_cover a hca
  intro o
  rw [← Scheme.IdealSheafData.comap_comp, hf, Scheme.IdealSheafData.comap_comp]
  cases o with
  | none =>
    rw [hInone, ← hji]
    change yc.ker.comap (ec.hom ≫ (blowup Yc yc.ker).hom) = (j ≫ (Us C).ι).ker.comap ((Us C).ι)
    haveI : IsClosedImmersion (Us C).ι := .of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι]; exact hpart.closed C)
    rw [Scheme.IdealSheafData.comap_comp, hExc, ker_comp_comap_open]
  | some o =>
    rw [hIother, Scheme.IdealSheafData.comap_top]
    symm
    apply comap_ker_eq_top_of_disjoint
    rw [← hji]
    have hdis : Disjoint (Set.range (Us C).ι) (Set.range (a (some o))) := by
      change Disjoint (Set.range (Us C).ι) (Set.range (Us o.1).ι)
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      exact disjoint_open_sets (hpart.disjoint o.2.symm)
    apply hdis.mono_left
    rintro _ ⟨z, rfl⟩
    exact ⟨j z, rfl⟩

open Specs.SchemeFoundations.DifferentialChernClasses (projectiveLine lineStructure
  ChernFamily IsChernFamily ClosedCompatibility)
open _root_.SchemeFoundations.LineBundleSpecs (LineBundle IsLineBundle unit picClass)

omit [IsAlgClosed k] in
private theorem exceptional_factors {X Y : Surface k} {E : Scheme.{u}}
    {i : E ⟶ X.scheme} {f : X.scheme ⟶ Y.scheme} (hf : Contracts X Y i f)
    (proper : properStatement.{u}) : ∃ (y : Spec (.of k) ⟶ Y.scheme) (b : E ⟶ Spec (.of k)),
      i ≫ f = b ≫ y := by
  obtain ⟨_, y, hy, _, e, hef, _, heI⟩ := hf
  haveI : IsSeparated Y.map := (proper Y.map Y.projective).toIsSeparated
  haveI := closedSection Y.map y hy
  have hi : y.ker.comap f = i.ker := by
    rw [← hef, Scheme.IdealSheafData.comap_comp, heI]
  have hle : y.ker ≤ (i ≫ f).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le, hi]
  exact ⟨y, IsClosedImmersion.lift y _ hle, (IsClosedImmersion.lift_fac y _ hle).symm⟩

open Specs.SchemeFoundations.BlowupUniversalProperty (UniversalPropertyStatement)
open _root_.SchemeFoundations.DivisorSpecs (IsEffectiveCartier)

omit [IsAlgClosed k] in
private theorem lift_closed_projectiveLine
    (proper : properStatement.{u}) (universal : UniversalPropertyStatement.{u})
    (separated : ∀ (X : Scheme.{u}) (I : X.IdealSheafData), IsSeparated (blowup X I).hom)
    (pointCartier : ∀ x : projectiveLine k, IsClosed ({x} : Set (projectiveLine k)) →
      IsEffectiveCartier ((projectiveLine k).fromSpecResidueField x).ker)
    {X Y : Surface k} {E : Scheme.{u}}
    {i : E ⟶ X.scheme} {f : X.scheme ⟶ Y.scheme} (step : Contracts X Y i f)
    (j : projectiveLine k ⟶ Y.scheme) [IsClosedImmersion j] :
    ∃ l : projectiveLine k ⟶ X.scheme, IsClosedImmersion l ∧ l ≫ f = j := by
  obtain ⟨_, y, hy, _, e, hef, _, _⟩ := step
  haveI : IsSeparated Y.map := (proper Y.map Y.projective).toIsSeparated
  haveI := closedSection Y.map y hy
  have hI : IsEffectiveCartier (y.ker.comap j) := by
    rcases pullback_center j y with h | ⟨x, hx, h⟩
    · rw [h]
      exact topCartier _
    · rw [h]
      exact pointCartier x hx
  obtain ⟨m, hm, _⟩ := universal y.ker j hI
  let l := m ≫ e.inv
  have hl : l ≫ f = j := by
    rw [← hef]
    simpa [l, Category.assoc] using hm
  haveI : IsSeparated (blowup Y.scheme y.ker).hom := separated _ _
  haveI : IsSeparated f := Eq.mp (congrArg IsSeparated hef) inferInstance
  haveI : IsClosedImmersion (l ≫ f) := Eq.mpr (congrArg IsClosedImmersion hl) inferInstance
  exact ⟨l, IsClosedImmersion.of_comp l f, hl⟩

omit [IsAlgClosed k] in
private theorem line_on_field_trivial {L : (Spec (.of k)).Modules}
    (h : IsLineBundle L)
    (pbUnit : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
      Nonempty ((Scheme.Modules.pullback f).obj (unit Y) ≅ unit X)) :
    Nonempty (L ≅ unit (Spec (.of k))) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := h (IsLocalRing.closedPoint k)
  have hU : U = ⊤ := eq_top_iff.mpr fun x _ => (Subsingleton.elim (IsLocalRing.closedPoint k) x) ▸ hx
  subst U
  let a := (⊤ : (Spec (.of k)).Opens).ι
  haveI : IsIso a := inferInstanceAs (IsIso (Spec (.of k)).topIso.hom)
  obtain ⟨eb⟩ := pbUnit (inv a)
  have hcomp : inv a ≫ a = 𝟙 _ := IsIso.inv_hom_id a
  exact ⟨((Scheme.Modules.pullbackId _).app L).symm ≪≫
    ((Scheme.Modules.pullbackCongr hcomp).app L).symm ≪≫
    ((Scheme.Modules.pullbackComp (inv a) a).app L).symm ≪≫
    (Scheme.Modules.pullback (inv a)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback a).symm.app L ≪≫ e) ≪≫ eb⟩

omit [IsAlgClosed k] in
private theorem line_pullback_from_field
    (pulls : _root_.SchemeFoundations.LineBundleSpecs.PullbackIsLineBundle.{u})
    (units : _root_.SchemeFoundations.LineBundleSpecs.PullbackUnit.{u})
    {X Y : Scheme.{u}} (j : X ⟶ Y) (b : X ⟶ Spec (.of k)) (y : Spec (.of k) ⟶ Y)
    (h : j = b ≫ y) (L : LineBundle Y) :
    Nonempty ((Scheme.Modules.pullback j).obj L.val ≅ unit X) := by
  obtain ⟨e⟩ := line_on_field_trivial (pulls y L.val L.property) (fun f => units f)
  obtain ⟨eu⟩ := units b
  exact ⟨(Scheme.Modules.pullbackCongr h).app _ ≪≫
    ((Scheme.Modules.pullbackComp b y).app _).symm ≪≫
    (Scheme.Modules.pullback b).mapIso e ≪≫ eu⟩

open Specs.SchemeFoundations.ProjectiveTwistSheaves (twist)
open Specs.SchemeFoundations.ContractedCurveCartierDegree (inverseCartier_on_curveType)
open Specs.SchemeFoundations.FiniteTypeClosedPoints
  (closed_iff_residue_scalar_bijective residueScalarMap)
open _root_.SchemeFoundations.DivisorSpecs (AssociatedLine associatedModule)
open _root_.SchemeFoundations.LineBundleSpecs (PullbackIsLineBundle)

private theorem exists_field_point {X : Scheme.{u}} [Nonempty X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (closedPoints : closed_iff_residue_scalar_bijective.{u}) :
    Nonempty (Spec (.of k) ⟶ X) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty : (Set.univ : Set X).Nonempty)
    isClosed_univ.isLocallyClosed
  let e := RingEquiv.ofBijective (residueScalarMap p x).hom
    ((closedPoints k X p inferInstance x).mp hx)
  exact ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ X.fromSpecResidueField x⟩

private theorem component_retraction {J : Type u} {X B : Scheme.{u}}
    (U : J → X.Opens) (hcov : ⨆ d, U d = ⊤) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (p : X ⟶ B) (C : J) (s : B ⟶ (U C).toScheme) :
    ∃ r : X ⟶ (U C).toScheme, (U C).ι ≫ r = 𝟙 _ := by
  classical
  let f (d : J) : (U d).toScheme ⟶ (U C).toScheme :=
    if h : d = C then eqToHom (congrArg (fun e => (U e).toScheme) h)
    else (U d).ι ≫ p ≫ s
  obtain ⟨col⟩ := nonempty_isColimit_cofanMk_of (fun d => (U d).ι)
    (by simpa only [Scheme.Opens.opensRange_ι] using hcov)
    (by
      intro i j hij
      simpa only [Function.onFun_apply, Scheme.Opens.opensRange_ι] using hdisj hij)
  let r := col.desc (Cofan.mk _ f)
  have hr : (U C).ι ≫ r = f C := col.fac _ (Discrete.mk C)
  exact ⟨r, by rw [hr]; simp [f]⟩

private theorem diagonal_line (components : ProjectiveComponentsStatement.{u})
    (closedPoints : closed_iff_residue_scalar_bijective.{u}) (inverse : inverseCartier_on_curveType.{u})
    (assocLine : AssociatedLine.{u}) (pulls : PullbackIsLineBundle.{u})
    (X : Surface k) {E : Scheme.{u}} {i : E ⟶ X.scheme} (hi : IsMinusOneCurve X i) :
    ∃ (M : LineBundle X.scheme) (a : projectiveLine k ⟶ E),
      IsIso a ∧ (a ≫ i) ≫ X.map = lineStructure k ∧
      Nonempty ((Scheme.Modules.pullback (a ≫ i)).obj M.val ≅ twist (.of k) 1 1) := by
  classical
  haveI := X.smooth
  obtain ⟨_, U, hU, hpart, hmaps, _⟩ := components X.map X.projective X.dimension
  obtain ⟨_, ⟨e⟩, C, V, hV, hVint, hdV, j, hj, hij, hself⟩ := hi
  have heq : V = U C := Opens.ext (hV.trans (hU C).symm)
  subst V
  haveI : IsIntegral (U C).toScheme := hVint
  haveI : Smooth ((U C).ι ≫ X.map) := (hmaps C).1
  haveI : IsClosedImmersion j := hj
  have eqp : j ≫ (U C).ι ≫ X.map = i ≫ X.map := by rw [← Category.assoc, hij]
  let ep : Over.mk (j ≫ (U C).ι ≫ X.map) ≅ Over.mk (i ≫ X.map) :=
    Over.isoMk (Iso.refl E) (by simpa using eqp.symm)
  obtain ⟨_, _, D, _, ⟨eD⟩⟩ :=
    inverse ((U C).ι ≫ X.map) (hmaps C).2 hdV j (ep ≪≫ e) hself
  obtain ⟨s⟩ := exists_field_point ((U C).ι ≫ X.map) closedPoints
  obtain ⟨r, hr⟩ := component_retraction U hpart.cover hpart.disjoint X.map C s
  let L := associatedModule (-D)
  let M : LineBundle X.scheme := ⟨_, pulls r L (assocLine _ (-D))⟩
  let a : projectiveLine k ⟶ E := e.inv.left
  have hdiag : (a ≫ i) ≫ r = a ≫ j := by
    rw [← hij, Category.assoc a, Category.assoc, hr, Category.comp_id]
  have hiD : ((ep ≪≫ e).hom.left : E ⟶ projectiveLine k) = e.hom.left := by simp [ep]
  refine ⟨M, a, inferInstance, ?_, ?_⟩
  · exact Category.assoc _ _ _ |>.trans (Over.w e.inv)
  · refine ⟨(Scheme.Modules.pullbackComp (a ≫ i) r).app L ≪≫
      (Scheme.Modules.pullbackCongr hdiag).app L ≪≫
      ((Scheme.Modules.pullbackComp a j).app L).symm ≪≫
      (Scheme.Modules.pullback a).mapIso eD ≪≫
      (Scheme.Modules.pullbackComp a (ep ≪≫ e).hom.left).app _ ≪≫
      (Scheme.Modules.pullbackCongr ?_).app _ ≪≫ (Scheme.Modules.pullbackId _).app _⟩
    rw [hiD]
    exact congrArg (fun f => f.left) e.inv_hom_id

open _root_.SchemeFoundations.LineBundleSpecs (PullbackUnit)

/-- Closed copies of the projective line that test the pulled-back Cartier lines.
The diagonal is the positive twist and the entries above it are trivial. -/
private structure LineTests (X : Surface k) (r : ℕ) where
  curve : Fin r → (projectiveLine k ⟶ X.scheme)
  line : Fin r → LineBundle X.scheme
  closed : ∀ j, IsClosedImmersion (curve j)
  over_base : ∀ j, curve j ≫ X.map = lineStructure k
  diagonal : ∀ j, Nonempty ((Scheme.Modules.pullback (curve j)).obj (line j).val ≅ twist (.of k) 1 1)
  upper : ∀ j i, j < i →
    Nonempty ((Scheme.Modules.pullback (curve j)).obj (line i).val ≅ unit (projectiveLine k))

/-- Pull back the tail's lines and lift its test curves through the first blowup. -/
private theorem sequenceLineTests
    (components : ProjectiveComponentsStatement.{u}) (points : closed_iff_residue_scalar_bijective.{u})
    (inverse : inverseCartier_on_curveType.{u}) (assocLine : AssociatedLine.{u})
    (pulls : PullbackIsLineBundle.{u}) (units : PullbackUnit.{u})
    (proper : properStatement.{u}) (universal : UniversalPropertyStatement.{u})
    (separated : ∀ (X : Scheme.{u}) (I : X.IdealSheafData), IsSeparated (blowup X I).hom)
    (pointCartier : ∀ x : projectiveLine k, IsClosed ({x} : Set (projectiveLine k)) →
      IsEffectiveCartier ((projectiveLine k).fromSpecResidueField x).ker)
    {X Y : Surface k} {r : ℕ} (seq : ContractionSequence r X Y) :
    Nonempty (LineTests X r) := by
  classical
  induction seq with
  | nil X =>
    exact ⟨⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩⟩
  | @cons n X Y Z E i f step seq ih =>
    obtain ⟨M, a, ha, hao, hd⟩ := diagonal_line components points inverse assocLine pulls X step.1
    obtain ⟨y, b, hb⟩ := exceptional_factors step proper
    obtain ⟨A⟩ := ih
    have lift (j : Fin n) : ∃ l : projectiveLine k ⟶ X.scheme,
        IsClosedImmersion l ∧ l ≫ f = A.curve j := by
      haveI := A.closed j
      exact lift_closed_projectiveLine proper universal separated pointCartier step (A.curve j)
    choose l hl hlf using lift
    let cur : Fin (n + 1) → (projectiveLine k ⟶ X.scheme) := Fin.cons (a ≫ i) l
    let L : Fin (n + 1) → LineBundle X.scheme :=
      Fin.cons M (fun j => ⟨_, pulls f (A.line j).val (A.line j).property⟩)
    have hfo : f ≫ Y.map = X.map := by
      obtain ⟨_, _, _, _, _, _, ho, _⟩ := step
      exact ho
    have htest (j i : Fin n) : (Scheme.Modules.pullback (l j)).obj
        ((Scheme.Modules.pullback f).obj (A.line i).val) ≅
        (Scheme.Modules.pullback (A.curve j)).obj (A.line i).val :=
      (Scheme.Modules.pullbackComp (l j) f).app _ ≪≫ (Scheme.Modules.pullbackCongr (hlf j)).app _
    refine ⟨⟨cur, L, ?_, ?_, ?_, ?_⟩⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · haveI := ha
        haveI := step.1.1
        simpa [cur] using (inferInstance : IsClosedImmersion (a ≫ i))
      · simpa [cur] using hl j
    · intro j
      refine Fin.cases (by simpa [cur] using hao) (fun j => ?_) j
      simp only [cur, Fin.cons_succ, ← hfo, ← Category.assoc, hlf, A.over_base]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hd
      · obtain ⟨ed⟩ := A.diagonal j
        exact ⟨htest j j ≪≫ ed⟩
    · intro j i'
      refine Fin.cases (fun h => ?_) (fun j h => ?_) j
      · revert h
        refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun i' _ => ?_) i'
        have hba : (a ≫ i) ≫ f = (a ≫ b) ≫ y := by rw [Category.assoc, hb, Category.assoc]
        obtain ⟨et⟩ := line_pullback_from_field pulls units _ _ _ hba (A.line i')
        exact ⟨(Scheme.Modules.pullbackComp (a ≫ i) f).app _ ≪≫ et⟩
      · revert h
        refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun i' h => ?_) i'
        obtain ⟨et⟩ := A.upper j i' (Fin.succ_lt_succ_iff.mp h)
        exact ⟨htest j i' ≪≫ et⟩

open Specs.SchemeFoundations.DifferentialChernClassAssembly
  (ProjectiveLineNormalization DifferentialChernClassStatement)
open Specs.SchemeFoundations.DifferentialChernClasses (base negativeTwist line_eq_proj)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (TwistStatement modelTwist polynomialAlgebra)
open _root_.SchemeFoundations.LineBundleSpecs (tensor dual UnitIsLineBundle TensorIsLineBundle)

private theorem cast_line {X Y : Scheme.{u}} (e : X = Y) {M : X.Modules} (h : IsLineBundle M) :
    IsLineBundle (cast (congrArg Scheme.Modules e) M) := by
  subst Y
  exact h

private def cast_tensor_trivial {X Y : Scheme.{u}} (e : X = Y) {M N : X.Modules}
    (h : tensor M N ≅ unit X) :
    tensor (cast (congrArg Scheme.Modules e) M) (cast (congrArg Scheme.Modules e) N) ≅ unit Y := by
  subst Y
  exact h

omit [IsAlgClosed k] in
private theorem positiveTwist_inverse (twists : TwistStatement.{u}) (C : StandardCharts (base k) 1) :
    ∃ N : LineBundle (projectiveLine k), N.val = twist (.of k) 1 1 ∧
      Nonempty (tensor (negativeTwist k C) N.val ≅ unit (projectiveLine k)) := by
  let p := C.pieces
  let V := Specs.SchemeFoundations.ProjectiveTwistSheaves.P p
  let B := Specs.SchemeFoundations.ProjTwistingLine.twisting (base k) (polynomialAlgebra p)
  let e : V = projectiveLine k := congrArg (fun T : Over (base k) => T.left) (line_eq_proj C)
  have hL := (twists (.of k) 1 p).1 1
  let uB : modelTwist p 1 ≅ B := LineBundles.tensorUnitLeft B
  have hb : IsLineBundle B := by
    intro x
    obtain ⟨U, hx, ⟨hU⟩⟩ := hL x
    exact ⟨U, hx, ⟨((Scheme.Modules.restrictFunctor U.ι).mapIso uB).symm ≪≫ hU⟩⟩
  obtain ⟨ev, _, hev⟩ := LineBundles.dualEvaluation V B hb
  let ev' : tensor (dual B) (modelTwist p 1) ≅ unit V :=
    LineBundles.tensorIso (Iso.refl (dual B)) uB ≪≫ @asIso _ _ _ _ ev hev
  let N : LineBundle (projectiveLine k) := ⟨_, cast_line e hL⟩
  refine ⟨N, ?_, ⟨cast_tensor_trivial e ev'⟩⟩
  unfold twist
  rw [dite_eq_left p]

omit [IsAlgClosed k] in
private theorem positiveTwist_nonzero (c : ChernFamily.{u})
    (hc : IsChernFamily c) (hn : ProjectiveLineNormalization c) (twists : TwistStatement.{u})
    (unitLine : UnitIsLineBundle.{u}) (tensorLine : TensorIsLineBundle.{u}) :
    ∃ (hs : IsSeparated (lineStructure k)) (hf : LocallyOfFiniteType (lineStructure k))
      (hq : QuasiCompact (lineStructure k)) (N : LineBundle (projectiveLine k)),
      N.val = twist (.of k) 1 1 ∧
      @c k _ _ (lineStructure k) hs hf hq (picClass N) ≠ 0 := by
  obtain ⟨hs, hf, hq, C, M, A, e, hM, _, hres⟩ := hn k
  haveI : IsSeparated (lineStructure k) := hs
  haveI : LocallyOfFiniteType (lineStructure k) := hf
  haveI : QuasiCompact (lineStructure k) := hq
  obtain ⟨N, hN, ⟨ev⟩⟩ := positiveTwist_inverse twists C
  refine ⟨hs, hf, hq, N, hN, ?_⟩
  intro hzero
  have hnz : c (lineStructure k) (picClass M) ≠ 0 := by
    intro h
    change A.cechResidue ((e 1).hom (c (lineStructure k) (picClass M))) = (-1 : k) at hres
    rw [h, map_zero, map_zero] at hres
    exact neg_ne_zero.mpr one_ne_zero hres.symm
  have ht := tensorLine _ M.val N.val M.property N.property
  have hu := unitLine (projectiveLine k)
  have hclass : picClass ⟨tensor M.val N.val, ht⟩ = picClass ⟨unit _, hu⟩ := by
    apply Quotient.sound
    change Nonempty (tensor M.val N.val ≅ unit _)
    rw [hM]
    exact ⟨ev⟩
  have hadd : c (lineStructure k) (picClass ⟨tensor M.val N.val, ht⟩) =
      c (lineStructure k) (picClass M) + c (lineStructure k) (picClass N) :=
    (hc (lineStructure k)).2.1 M N ht
  have hunit : c (lineStructure k) (picClass ⟨unit _, hu⟩) = 0 :=
    (hc (lineStructure k)).2.2 hu
  rw [hclass, hunit, hzero, add_zero] at hadd
  exact hnz hadd.symm

omit [IsAlgClosed k] in
private theorem chern_restriction (c : ChernFamily.{u}) (hc : ClosedCompatibility c)
    {X E : Scheme.{u}} (p : X ⟶ Spec (.of k)) (q : E ⟶ Spec (.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated q] [LocallyOfFiniteType q] [QuasiCompact q]
    (i : E ⟶ X) [IsClosedImmersion i] (hi : i ≫ p = q) :
    ∃ r : HOne p ⟶ HOne q, ∀ L : LineBundle X,
      ∃ h : IsLineBundle ((Scheme.Modules.pullback i).obj L.val),
        r (c p (picClass L)) = c q (picClass ⟨_, h⟩) := by
  subst q
  obtain ⟨_, r, _, _, hr⟩ := hc p i
  exact ⟨r, hr⟩

omit [IsAlgClosed k] in
private theorem length_bound_of_tests (proper : properStatement.{u})
    (finiteH : ∀ {k : Type u} [Field k] (X : Surface k), Module.Finite k (HOne X.map))
    (unitLine : UnitIsLineBundle.{u}) (tensorLine : TensorIsLineBundle.{u})
    (chern : DifferentialChernClassStatement.{u}) (twists : TwistStatement.{u})
    {X : Surface k} {r : ℕ} (A : LineTests X r) :
    r ≤ Module.finrank k (HOne X.map) := by
  classical
  obtain ⟨_, _, _, c, hc, hcc, hn⟩ := chern
  obtain ⟨hs, hf, hq, N, hN, hnz⟩ := positiveTwist_nonzero c hc hn twists unitLine tensorLine (k := k)
  haveI : IsSeparated (lineStructure k) := hs
  haveI : LocallyOfFiniteType (lineStructure k) := hf
  haveI : QuasiCompact (lineStructure k) := hq
  letI : IsProper X.map := proper X.map X.projective
  have hr (j : Fin r) : ∃ ρ : HOne X.map ⟶ HOne (lineStructure k), ∀ L : LineBundle X.scheme,
      ∃ h : IsLineBundle ((Scheme.Modules.pullback (A.curve j)).obj L.val),
        ρ (c X.map (picClass L)) = c (lineStructure k) (picClass ⟨_, h⟩) := by
    haveI := A.closed j
    exact chern_restriction c hcc X.map (lineStructure k) (A.curve j) (A.over_base j)
  choose ρ hρ using hr
  let v (j : Fin r) := c X.map (picClass (A.line j))
  have hli : LinearIndependent k v := by
    apply linearIndependent_of_triangular v (fun j => (ρ j).hom)
    · intro j
      obtain ⟨h, hρj⟩ := hρ j (A.line j)
      obtain ⟨e⟩ := A.diagonal j
      have hPic : picClass ⟨_, h⟩ = picClass N := by
        apply Quotient.sound
        change Nonempty (_ ≅ N.val)
        rw [hN]
        exact ⟨e⟩
      change ρ j (c X.map (picClass (A.line j))) ≠ 0
      rwa [hρj, hPic]
    · intro j i hlt
      obtain ⟨h, hρj⟩ := hρ j (A.line i)
      obtain ⟨e⟩ := A.upper j i hlt
      let hu := unitLine (projectiveLine k)
      have hPic : picClass ⟨_, h⟩ = picClass ⟨unit _, hu⟩ := Quotient.sound ⟨e⟩
      change ρ j (c X.map (picClass (A.line i))) = 0
      rw [hρj, hPic]
      exact (hc (lineStructure k)).2.2 hu
  haveI := finiteH X
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

open Specs.SchemeFoundations.RegularSurfacePointBlowupGlobalization
  (HeightOnePointStatement IsRegularScheme)
open _root_.SchemeFoundations.Specs.IntegralSchemeDimension
  (stalkDimensionType residueFieldAlgebra)

private theorem point_cartier_on_line (proper : properStatement.{u})
    (closedPoints : closed_iff_residue_scalar_bijective.{u})
    (stalkDimension : stalkDimensionType.{u})
    (heightOne : HeightOnePointStatement.{u})
    (hInt : IsIntegral (projectiveLine k))
    (hdim : topologicalKrullDim (projectiveLine k) = 1)
    (hreg : IsRegularScheme (projectiveLine k))
    (x : projectiveLine k) (hx : IsClosed ({x} : Set (projectiveLine k))) :
    IsEffectiveCartier ((projectiveLine k).fromSpecResidueField x).ker := by
  let P := projectiveLine k
  let p := lineStructure k
  haveI : IsIntegral P := hInt
  have hproj : ClassicallyProjective p := ⟨1, 𝟙 _, inferInstance, Category.id_comp _⟩
  haveI : IsProper p := proper p hproj
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsNoetherian P := ⟨⟩
  letI := residueFieldAlgebra p x
  have hsurj := ((closedPoints k P p inferInstance x).mp hx).surjective
  haveI halg : Algebra.IsAlgebraic k (P.residueField x) := by
    constructor
    intro v
    rw [residueScalarMap, Scheme.Hom.residueFieldIsoOfField_inv_residueFieldMap] at hsurj
    obtain ⟨a, rfl⟩ := hsurj v
    exact isAlgebraic_algebraMap a
  obtain ⟨d, h, r, hd, hh, hr, hsum⟩ := stalkDimension k P p x
  have h0 : r = 0 := by
    rw [trdeg_eq_zero] at hr
    exact_mod_cast hr.symm
  have h1 : d = 1 := by exact_mod_cast hd.symm.trans hdim
  have hheight : h = 1 := by omega
  have hlocal : ringKrullDim (P.presheaf.stalk x) = 1 := by simpa [hheight] using hh
  exact (heightOne hreg x hx hlocal).1

open private blowup_isSeparated from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

private theorem projectiveLine_pointCartier (x : projectiveLine k)
    (hx : IsClosed ({x} : Set (projectiveLine k))) :
    IsEffectiveCartier ((projectiveLine k).fromSpecResidueField x).ker := by
  let proper : properStatement.{u} := ProjectiveMorphismCalculus.isProper_of_classicallyProjective
  have hp : ClassicallyProjective (lineStructure k) := ⟨1, 𝟙 _, inferInstance, Category.id_comp _⟩
  haveI : IsProper (lineStructure k) := proper _ hp
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (base k) 1
  have hInt : IsIntegral (projectiveLine k) := MovingByProjectiveTranslation.projective_isIntegral 1
  have hdim : topologicalKrullDim (projectiveLine k) = 1 := by
    simpa using MovingByProjectiveTranslation.projective_dimension C
  haveI : Smooth (lineStructure k) := MovingByProjectiveTranslation.projectiveProjection_smooth C
  exact point_cartier_on_line proper FiniteTypeClosedPoints.closed_iff_residue_scalar_bijective
    IntegralSchemeDimension.stalk_dimension RegularSurfacePointBlowupGlobalization.heightOnePoint
    hInt hdim (regularStalks_of_smooth (lineStructure k)) x hx

/-- Contract a chosen curve using the integral Castelnuovo contraction and the
projective coproduct of the unchanged components and the contracted component. -/
theorem contractionExists_conditional (contract : contractionType.{u}) :
    contractionExistsType.{u} :=
  contraction_of_components ProjectiveSurfaceComponents.projectiveComponents
    ProjectiveSurfaceComponents.coproductSurface
    ProjectiveMorphismCalculus.isProper_of_classicallyProjective BlowupUniversalProperty.flatBaseChange
    BlowupUniversalProperty.boundaryCases contract

/-- Every contraction produces an independent class in the initial differential cohomology. -/
theorem lengthBound_conditional : lengthBoundType.{u} := by
  intro k _ _ X Y r seq
  obtain ⟨A⟩ := sequenceLineTests ProjectiveSurfaceComponents.projectiveComponents
    FiniteTypeClosedPoints.closed_iff_residue_scalar_bijective ContractedCurveCartierDegree.inverseCartier_on_curve
    CartierAndWeilDivisors.associatedLine LineBundles.pullbackIsLineBundle LineBundles.pullbackUnit
    ProjectiveMorphismCalculus.isProper_of_classicallyProjective BlowupUniversalProperty.universalProperty
    (fun _ I => blowup_isSeparated I) projectiveLine_pointCartier seq
  exact length_bound_of_tests ProjectiveMorphismCalculus.isProper_of_classicallyProjective
    (fun X => finiteDifferentialCohomology X) LineBundles.unitIsLineBundle LineBundles.tensorIsLineBundle
    DifferentialChernClasses.differentialChernClass ProjectiveTwistSheaves.twistCoordinates A

/-- A sequence of maximal length ends at a surface with no smooth rational
curve of self-intersection minus one. -/
theorem termination_conditional (contract : contractionType.{u}) : terminationType.{u} :=
  termination_of_bound (contractionExists_conditional contract) lengthBound_conditional

end SchemeFoundations.TerminationOfSurfaceContractions

universe v8_closure_6fede386f6b65d2b_u0
theorem _root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«contractionExists» : _root_.«Specs».«SchemeFoundations».«TerminationOfSurfaceContractions».«contractionExistsType».{v8_closure_6fede386f6b65d2b_u0} :=
  @_root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«contractionExists_conditional».{v8_closure_6fede386f6b65d2b_u0} (@_root_.«SchemeFoundations».«CastelnuovoContraction».«contraction».{v8_closure_6fede386f6b65d2b_u0})
theorem _root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«lengthBound» : _root_.«Specs».«SchemeFoundations».«TerminationOfSurfaceContractions».«lengthBoundType».{v8_closure_6fede386f6b65d2b_u0} :=
  @_root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«lengthBound_conditional».{v8_closure_6fede386f6b65d2b_u0}
theorem _root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«termination» : _root_.«Specs».«SchemeFoundations».«TerminationOfSurfaceContractions».«terminationType».{v8_closure_6fede386f6b65d2b_u0} :=
  @_root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«termination_conditional».{v8_closure_6fede386f6b65d2b_u0} (@_root_.«SchemeFoundations».«CastelnuovoContraction».«contraction».{v8_closure_6fede386f6b65d2b_u0})
