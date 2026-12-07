import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowMovingLemma
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionResidualCycle
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationTorAlgebra
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Mathlib.RingTheory.KrullDimension.Polynomial

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingByProjectiveTranslation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ChowMovingLemma

open ChowCycleSpecs
open Specs.SchemeFoundations.ChowMovingLemma
open Specs.SchemeFoundations.MovingByProjectiveTranslation
  (Projective projectiveProjection TestSubvariety movingDeformationType)
open Specs.SchemeFoundations.MovingProjectionResidualCycle
  (P projectiveSpace dimensionPred)
open Specs.SchemeFoundations.ProperIntersectionTorCycle
  (ProperIn IntersectionSupport intersectionι intersectionCycle cycleProduct)
open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)

open private embeddingNoetherian from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionResidualCycle
open private topologicalKrullDim_eq_iSup_openCover from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension
open private properIn_iff_dim range_reducedClosureι from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections
open private residueFieldMap_bijective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

noncomputable section

private theorem dimension_mono {X : Scheme.{u}} {S T : Set X} (h : S ⊆ T) :
    topologicalKrullDim S ≤ topologicalKrullDim T :=
  (IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

private theorem dimBound_mono : Monotone dimBound := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · rw [dimBound, ite_eq_left ha, dimBound, ite_eq_left (ha.trans hab)]
    exact_mod_cast Int.toNat_le_toNat hab
  · rw [dimBound, ite_eq_right ha]
    exact bot_le

private theorem dimensionPred_le (a : ℤ) (D : WithBot ℕ∞) (h : D ≤ dimBound a) :
    dimensionPred D ≤ dimBound (a - 1) := by
  unfold dimensionPred
  apply iSup_le
  intro m
  split_ifs with hm
  · have hma : (m : WithBot ℕ∞) < dimBound a := hm.trans_le h
    have ha : 0 ≤ a := by
      by_contra hn
      rw [dimBound, ite_eq_right hn] at hma
      exact not_lt_bot hma
    rw [dimBound, ite_eq_left ha] at hma
    have hlt : m < a.toNat := by exact_mod_cast hma
    rw [dimBound, ite_eq_left (by omega : 0 ≤ a - 1)]
    exact_mod_cast (show m ≤ (a - 1).toNat by omega)
  · exact bot_le

private theorem residual_bound_step {a : ℤ} {e : ℕ} {D D' : WithBot ℕ∞}
    (h : D ≤ dimBound (a + (e + 1 : ℕ))) (h' : D' ≤ max (dimBound a) (dimensionPred D)) :
    D' ≤ dimBound (a + e) := by
  refine h'.trans (max_le (dimBound_mono (by omega)) ?_)
  have hp := dimensionPred_le _ _ h
  rwa [show a + ((e + 1 : ℕ) : ℤ) - 1 = a + e by omega] at hp

private theorem meetsTests_add {X : Scheme.{u}} {ι : Type u} {n : ℕ}
    {T : ι → TestSubvariety X} {d : ℤ} {a b : Cycles X d}
    (ha : MeetsTests n T a) (hb : MeetsTests n T b) : MeetsTests n T (a + b) := by
  classical
  intro x hx j
  rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx | hx
  · exact ha x hx j
  · exact hb x hx j

private theorem meetsTests_smul {X : Scheme.{u}} {ι : Type u} {n : ℕ}
    {T : ι → TestSubvariety X} {d : ℤ} {a : Cycles X d}
    (m : ℤ) (ha : MeetsTests n T a) : MeetsTests n T (m • a) :=
  fun x hx ↦ ha x (Finsupp.support_smul hx)

private theorem move_sum {X : Scheme.{u}} [IsNoetherian X] {ι : Type u} {n : ℕ}
    {T : ι → TestSubvariety X} {d : ℤ} (a : Cycles X d)
    (h : ∀ x ∈ a.support, ∃ b : Cycles X d, MeetsTests n T b ∧
      QuotientAddGroup.mk' (RationalEquivalence X d) b =
        QuotientAddGroup.mk' (RationalEquivalence X d) (Finsupp.single x 1)) :
    ∃ b : Cycles X d, MeetsTests n T b ∧
      QuotientAddGroup.mk' (RationalEquivalence X d) b =
        QuotientAddGroup.mk' (RationalEquivalence X d) a := by
  classical
  let q := QuotientAddGroup.mk' (RationalEquivalence X d)
  induction a using Finsupp.induction with
  | zero =>
      exact ⟨0, by simp [MeetsTests], rfl⟩
  | single_add x m a hx hm ih =>
      have hs : (Finsupp.single x m + a).support = {x} ∪ a.support := by
        rw [Finsupp.support_add_eq, Finsupp.support_single _ hm]
        rw [Finsupp.support_single _ hm]
        exact Finset.disjoint_singleton_left.mpr hx
      obtain ⟨b₁, hb₁, hq₁⟩ := h x (by rw [hs]; simp)
      obtain ⟨b₂, hb₂, hq₂⟩ := ih (fun y hy ↦ h y (by rw [hs]; exact Finset.mem_union_right _ hy))
      refine ⟨m • b₁ + b₂, meetsTests_add (meetsTests_smul m hb₁) hb₂, ?_⟩
      change q (m • b₁ + b₂) = q (Finsupp.single x m + a)
      rw [map_add, map_add, map_zsmul, hq₁, hq₂, ← map_zsmul,
        Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem test_intersection_le {X : Scheme.{u}} (T : TestSubvariety X) (S : Set X) :
    topologicalKrullDim ↥(S ∩ Set.range T.ι) ≤ (T.dim : WithBot ℕ∞) := by
  letI := T.closed
  refine (dimension_mono Set.inter_subset_right).trans_eq ?_
  exact ((T.ι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
    _).symm).trans T.dimension

private theorem singleton_meetsTests {X : Scheme.{u}} {ι : Type u} {n : ℕ}
    {T : ι → TestSubvariety X} {d : ℤ} (x : CyclePoint X d)
    (h : ∀ j, topologicalKrullDim ↥(closure ({x.1} : Set X) ∩ Set.range (T j).ι) ≤
      dimBound (d + (T j).dim - n)) :
    MeetsTests n T (Finsupp.single x 1) := by
  classical
  intro y hy
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hy
  subst y
  exact h

private theorem projective_dimension (k : Type u) [Field k] (N : ℕ) :
    topologicalKrullDim (Projective k N) = (N : WithBot ℕ∞) := by
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts (Spec (.of k)) N
  let cover := (Projective k N).openCoverOfIsOpenCover D.opens D.cover
  rw [topologicalKrullDim_eq_iSup_openCover cover]
  have hchart (i : cover.I₀) :
      topologicalKrullDim (cover.X i) = (N : WithBot ℕ∞) := by
    obtain ⟨e⟩ := RelativeProjectiveSpace.standardChartDimension D i
    obtain ⟨f⟩ := RelativeProjectiveSpace.affineSpecialization (.of k) (ULift.{u} (Fin N))
    let g : (D.opens i).toScheme ≅ Spec (.of (MvPolynomial (ULift.{u} (Fin N)) k)) :=
      (Over.forget _).mapIso (e ≪≫ f)
    change topologicalKrullDim (D.opens i).toScheme = _
    rw [g.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (ULift.{u} (Fin N)) k)) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  letI : Nonempty cover.I₀ := inferInstanceAs (Nonempty (Fin (N + 1)))
  simp [hchart]

private theorem projective_smooth (k : Type u) [Field k] (N : ℕ) :
    Smooth (projectiveProjection k N) := by
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts (Spec (.of k)) N
  letI : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) D.opens D.cover
  intro j
  obtain ⟨e, he, _⟩ := D.affineCoordinates j
  rw [← D.over j, ← he, ← Category.assoc]
  infer_instance

open Specs.SchemeFoundations.SpecializationCycleTransport (closedCyclePoint pushClosedCycle)
open SpecializationCycleTransport (closedCycle_comp)
open Specs.SchemeFoundations.ProperIntersectionTorCycle (stalkModule torCoefficient)
open private torCongr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationTorAlgebra
open private intersectionCycle_apply_eq_torCoefficient from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle

private theorem properPush_eq_pushClosedCycle {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsClosedImmersion j] (d : ℤ) : properPush j d = pushClosedCycle j d := by
  classical
  apply Finsupp.addHom_ext
  intro x m
  simp only [properPush, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  have hdeg : j.residueDegree x.1 = 1 := by
    have h := residueFieldMap_bijective j x.1
    letI := (j.residueFieldMap x.1).hom.toAlgebra
    change Module.finrank (Y.residueField (j x.1)) (X.residueField x.1) = 1
    exact (LinearEquiv.ofBijective (Algebra.linearMap _ _) h).symm.finrank_eq.trans
      (CommSemiring.finrank_self _)
  change m • pushGenerator j x = Finsupp.mapDomain (closedCyclePoint j d) (Finsupp.single x m)
  rw [Finsupp.mapDomain_single]
  have hd : HasDimension (pointDim (j x.1)) d := (closedCyclePoint j d x).2
  rw [pushGenerator, dite_eq_left hd, hdeg, Nat.cast_one, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact congrArg (fun y : CyclePoint Y d ↦ Finsupp.single y m)
    (Subtype.ext (show j x.1 = (closedCyclePoint j d x).1 from rfl))

private theorem toCycle_inj {X : Scheme.{u}} {d : ℤ} :
    Function.Injective (toCycle (X := X) (r := d)) := by
  intro a b h
  ext x
  simpa using DFunLike.congr_fun h x.1

private theorem intersection_image {P Q U V : Scheme.{u}} (f : P ⟶ Q)
    [IsClosedImmersion f] (a : U ⟶ P) (b : V ⟶ P) :
    f '' IntersectionSupport a b = IntersectionSupport (a ≫ f) (b ≫ f) := by
  rw [IntersectionSupport, IntersectionSupport, Set.image_inter f.isClosedEmbedding.injective,
    ← Set.range_comp (f := ⇑a) (g := ⇑f), ← Set.range_comp (f := ⇑b) (g := ⇑f)]
  rfl

private theorem dimension_image {P Q : Scheme.{u}} (f : P ⟶ Q)
    [IsClosedImmersion f] (S : Set P) :
    topologicalKrullDim ↥(f '' S) = topologicalKrullDim S :=
  ((f.isClosedEmbedding.isEmbedding.homeomorphImage S).isHomeomorph.topologicalKrullDim_eq _).symm

private theorem dimension_range {P Q : Scheme.{u}} (f : P ⟶ Q)
    [IsClosedImmersion f] :
    topologicalKrullDim ↥(Set.range f) = topologicalKrullDim P :=
  (f.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm

private theorem dim_intersection_postcomp {P Q U V : Scheme.{u}} (f : P ⟶ Q)
    [IsClosedImmersion f] (a : U ⟶ P) (b : V ⟶ P) :
    topologicalKrullDim (IntersectionSupport (a ≫ f) (b ≫ f)) =
      topologicalKrullDim (IntersectionSupport a b) := by
  rw [← intersection_image, dimension_image]

private theorem intersection_closed {P U V : Scheme.{u}} (a : U ⟶ P) (b : V ⟶ P)
    [IsClosedImmersion a] [IsClosedImmersion b] : IsClosed (IntersectionSupport a b) :=
  a.isClosedEmbedding.isClosed_range.inter b.isClosedEmbedding.isClosed_range

private theorem closedStalk_postcomp {P Q Z : Scheme.{u}} (f : P ⟶ Q)
    [IsClosedImmersion f] (a : Z ⟶ P) [IsClosedImmersion a] (x : P) (hx : x ∈ Set.range a) :
    Nonempty (((ModuleCat.restrictScalars (f.stalkMap x).hom).obj
      (stalkModule (closedModule a) x)) ≅ stalkModule (closedModule (a ≫ f)) (f x)) := by
  obtain ⟨z, rfl⟩ := hx
  letI : Module (P.presheaf.stalk (a z)) (Z.presheaf.stalk z) :=
    Module.compHom _ (a.stalkMap z).hom
  letI : Module (Q.presheaf.stalk ((a ≫ f) z)) (Z.presheaf.stalk z) :=
    Module.compHom _ ((a ≫ f).stalkMap z).hom
  obtain ⟨e₁⟩ := ProperIntersectionTorCycle.closedModuleStalkEquiv a z
  obtain ⟨e₂⟩ := ProperIntersectionTorCycle.closedModuleStalkEquiv (a ≫ f) z
  let M : ModuleCat.{u} (Q.presheaf.stalk ((a ≫ f) z)) :=
    (ModuleCat.restrictScalars (f.stalkMap (a z)).hom).obj (stalkModule (closedModule a) (a z))
  let N := stalkModule (closedModule (a ≫ f)) ((a ≫ f) z)
  refine ⟨(show M ≃ₗ[Q.presheaf.stalk ((a ≫ f) z)] N from
    { e₁.toAddEquiv.trans e₂.symm.toAddEquiv with
      map_smul' := ?_ }).toModuleIso⟩
  intro r m
  change e₂.symm (e₁ ((f.stalkMap (a z) r) • m)) = r • e₂.symm (e₁ m)
  apply e₂.injective
  calc
    _ = e₁ ((f.stalkMap (a z) r) • m) := e₂.apply_symm_apply _
    _ = (f.stalkMap (a z) r) • e₁ m := e₁.map_smul _ _
    _ = r • e₁ m := by
      change (a.stalkMap z (f.stalkMap (a z) r)) * e₁ m =
        ((a ≫ f).stalkMap z r) * e₁ m
      exact congrArg (fun h : Q.presheaf.stalk ((a ≫ f) z) ⟶ Z.presheaf.stalk z ↦
        h r * e₁ m) (Scheme.Hom.stalkMap_comp a f z).symm
    _ = _ := ((e₂.map_smul r _).trans
      (congrArg (r • ·) (e₂.apply_symm_apply _))).symm

private theorem torCoefficient_postcomp_iso {P Q U V : Scheme.{u}} (e : P ≅ Q)
    (a : U ⟶ P) (b : V ⟶ P) [IsClosedImmersion a] [IsClosedImmersion b]
    (x : P) (hx : x ∈ IntersectionSupport a b) :
    torCoefficient (closedModule (a ≫ e.hom)) (closedModule (b ≫ e.hom)) (e.hom x) =
      torCoefficient (closedModule a) (closedModule b) x := by
  let E := (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  letI := (e.hom.stalkMap x).hom.toAlgebra
  obtain ⟨hA⟩ := closedStalk_postcomp e.hom a x hx.1
  obtain ⟨hB⟩ := closedStalk_postcomp e.hom b x hx.2
  have hc := Ideal.spanFinrank_map_eq_of_ringEquiv E (IsLocalRing.maximalIdeal _)
  rw [IsLocalRing.map_ringEquiv_maximalIdeal] at hc
  unfold torCoefficient CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs.cutoffEuler
  rw [← hc]
  apply Finset.sum_congr rfl
  intro q _
  have heq := (torCongr hA hB q).length_eq
  have hlen := SpecializationTorAlgebra.torLength_of_bijective_algebraMap E.bijective
    (stalkModule (closedModule a) x) (stalkModule (closedModule b) x) q
  exact congrArg (fun l : ℕ∞ ↦ (-1 : ℤ) ^ q * (l.toNat : ℤ)) (heq.symm.trans hlen)

private theorem intersectionCycle_postcomp_iso {k : Type u} [Field k] {P Q U V : Scheme.{u}}
    [IsNoetherian P] [IsNoetherian Q] (e : P ≅ Q)
    (p : P ⟶ Spec (.of k)) (q : Q ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [LocallyOfFiniteType q] [QuasiCompact q]
    (d : ℤ) (a : U ⟶ P) [IsClosedImmersion a] (b : V ⟶ P) [IsClosedImmersion b]
    (h : topologicalKrullDim (IntersectionSupport a b) ≤ dimBound d) :
    pushClosedCycle e.hom d (intersectionCycle d a b) =
      intersectionCycle d (a ≫ e.hom) (b ≫ e.hom) := by
  classical
  have h' : topologicalKrullDim (IntersectionSupport (a ≫ e.hom) (b ≫ e.hom)) ≤ dimBound d := by
    rwa [dim_intersection_postcomp]
  ext y
  let x : CyclePoint P d := closedCyclePoint e.inv d y
  have he : closedCyclePoint e.hom d x = y := by
    apply Subtype.ext
    change e.hom (e.inv y.1) = y.1
    exact congrArg (fun f : Q ⟶ Q ↦ f y.1) e.inv_hom_id
  rw [← he]
  change Finsupp.mapDomain (closedCyclePoint e.hom d) (intersectionCycle d a b)
    (closedCyclePoint e.hom d x) = _
  rw [Finsupp.mapDomain_apply_of_injective (closedCyclePoint e.hom d).injective]
  by_cases hx : x.1 ∈ IntersectionSupport a b
  · rw [intersectionCycle_apply_eq_torCoefficient p d a b h,
      intersectionCycle_apply_eq_torCoefficient q d _ _ h']
    exact (torCoefficient_postcomp_iso e a b x.1 hx).symm
  · have hx' : e.hom x.1 ∉ IntersectionSupport (a ≫ e.hom) (b ≫ e.hom) := by
      rw [← intersection_image]
      rintro ⟨z, hz, hz'⟩
      exact hx ((e.hom.isClosedEmbedding.injective hz') ▸ hz)
    have zero_of_not_mem {A B Y : Scheme.{u}} [IsNoetherian Y] (f : A ⟶ Y) (g : B ⟶ Y)
        (z : CyclePoint Y d) (hz : z.1 ∉ IntersectionSupport f g) :
        intersectionCycle d f g z = 0 := by
      change (if z.1 ∈ genericPointsIn (IntersectionSupport f g) then _ else _) = _
      refine ite_eq_right ?_
      rintro ⟨w, _, hw⟩
      exact hz (hw ▸ w.property)
    rw [zero_of_not_mem a b x hx, zero_of_not_mem _ _ _ hx']

private theorem supported_push {P X C : Scheme.{u}} (i : X ⟶ P) (c : C ⟶ P)
    [IsClosedImmersion i] {d : ℤ} (a : Cycles X d)
    (h : cycleSupport (pushClosedCycle i d a) ⊆ Set.range c) :
    ∀ x ∈ a.support, ∀ z ∈ closure ({x.1} : Set X), i z ∈ Set.range c := by
  classical
  intro x hx z hz
  apply h
  refine Set.mem_iUnion₂.mpr ⟨closedCyclePoint i d x, ?_, ?_⟩
  · change closedCyclePoint i d x ∈ (Finsupp.mapDomain (closedCyclePoint i d) a).support
    rw [Finsupp.support_mapDomain_embedding]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  · change i z ∈ closure ({i x.1} : Set P)
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq]
    exact ⟨z, hz, rfl⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem projective_integral (k : Type u) [Field k] (N : ℕ) :
    IsIntegral (Projective k N) := by
  obtain ⟨E⟩ := RelativeProjectiveSpace.fieldModel k N
  let e : Projective k N ≅ P k N := (Over.forget _).mapIso E
  letI : IrreducibleSpace (P k N) := by
    let G := Specs.SchemeFoundations.MovingProjectionResidualCycle.grading k N
    let η : ProjectiveSpectrum G :=
      ⟨⊥, Ideal.isPrime_bot, by
        intro h
        let j : ULift.{u} (Fin (N + 1)) := ULift.up 0
        have hm : MvPolynomial.X j ∈ HomogeneousIdeal.irrelevant G :=
          HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (MvPolynomial.isHomogeneous_X k j)
        exact MvPolynomial.X_ne_zero j (h hm)⟩
    have hd : closure ({η} : Set (ProjectiveSpectrum G)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact (ProjectiveSpectrum.le_iff_mem_closure G η x).mp
        (show η.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
    change IrreducibleSpace (ProjectiveSpectrum G)
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum G))
    rw [← hd]
    exact isIrreducible_singleton.closure
  letI : IrreducibleSpace (Projective k N) :=
    e.inv.homeomorph.surjective.irreducibleSpace e.inv.continuous
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts (Spec (.of k)) N
  let cover := (Projective k N).openCoverOfIsOpenCover D.opens D.cover
  letI (j : cover.I₀) : IsReduced (cover.X j) := by
    obtain ⟨F⟩ := RelativeProjectiveSpace.affineSpecialization (.of k)
      (ULift.{u} (Specs.SchemeFoundations.RelativeProjectiveSpace.CoordinateIndices j))
    let g : (D.opens j).toScheme ≅ Spec (.of (MvPolynomial
        (ULift.{u} (Specs.SchemeFoundations.RelativeProjectiveSpace.CoordinateIndices j)) k)) :=
      D.affineIso j ≪≫ (Over.forget _).mapIso F
    change IsReduced (D.opens j).toScheme
    exact isReduced_of_isOpenImmersion g.hom
  letI : IsReduced (Projective k N) := IsReduced.of_openCover _ cover
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem deformation_step
    (deform : movingDeformationType.{u}) {k : Type u} [Field k] [IsAlgClosed k]
    {N n d : ℕ} {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C]
    (i : X ⟶ P k N) [IsClosedImmersion i] [Smooth (i ≫ (projectiveSpace k N).hom)]
    (c : C ⟶ P k N) [IsClosedImmersion c]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (hN : n ≤ N) (hdC : topologicalKrullDim C = ((d + N - n : ℕ) : WithBot ℕ∞))
    {ι : Type u} [Finite ι] (T : ι → TestSubvariety X)
    (hproper : ProperIn (IntersectionSupport i c) d)
    (hcycle : intersectionCycle (d : ℤ) c i = closedCycle d (intersectionι i c)) :
    letI := embeddingNoetherian i
    ∃ b : Cycles X d, MeetsTests n T b ∧
      QuotientAddGroup.mk' (RationalEquivalence X d) b =
        QuotientAddGroup.mk' (RationalEquivalence X d) (closedCycle d (pullback.fst i c)) := by
  classical
  letI := embeddingNoetherian i
  let P' := Projective k N
  let p' := projectiveProjection k N
  obtain ⟨E⟩ := RelativeProjectiveSpace.fieldModel k N
  let e : P k N ≅ P' := (Over.forget _).mapIso E.symm
  have he : e.hom ≫ p' = (projectiveSpace k N).hom := Over.w E.symm.hom
  let x := i ≫ e.hom
  let v := c ≫ e.hom
  haveI : Smooth (x ≫ p') := by
    simpa only [x, Category.assoc, he] using
      (inferInstance : Smooth (i ≫ (projectiveSpace k N).hom))
  letI : IsIntegral P' := projective_integral k N
  letI : Smooth p' := projective_smooth k N
  letI : IsProper p' := ProperProjectiveSpace.isProper _ _
  letI : IsProper (projectiveSpace k N).hom := by
    rw [← he]
    infer_instance
  letI : IsNoetherian P' := Specs.ProperPushforwardOnChow.noetherianOfFiniteType p'
  have hXc : topologicalKrullDim (IntersectionSupport i c) ≤ dimBound d :=
    (properIn_iff_dim (intersection_closed i c)).mp hproper
  have hXV : topologicalKrullDim (IntersectionSupport x v) ≤ dimBound d :=
    (dim_intersection_postcomp e.hom i c).trans_le hXc
  let m := d + N - n
  have hm : (n : ℤ) + (m : ℤ) - N = (d : ℤ) := by dsimp [m]; omega
  have hP : ProperIn (IntersectionSupport x v) ((n : ℤ) + m - N) := by
    rw [hm]
    exact (properIn_iff_dim (intersection_closed x v)).mpr hXV
  have endpoints :
      ∃ (v' : C ⟶ P') (_ : IsClosedImmersion v'),
        let r := (n : ℤ) + m - N
        (∀ j, ProperIn (IntersectionSupport ((T j).ι ≫ x) v') ((T j).dim + (m : ℤ) - N)) ∧
        ∃ a b : Cycles X r,
          properPush x r a = cycleProduct N (closedCycle n x) (closedCycle m v) ∧
          properPush x r b = cycleProduct N (closedCycle n x) (closedCycle m v') ∧
          QuotientAddGroup.mk' (RationalEquivalence X r) a =
            QuotientAddGroup.mk' (RationalEquivalence X r) b := by
    obtain ⟨g, F, _, htests, _, _, _, _, _, hPn, hXn, γ, _, _, ha, hb, hq⟩ :=
      deform N n m x v hn hdC T hP
    refine ⟨v ≫ F.translate.hom, inferInstance, htests, ?_⟩
    let ps := x ≫ p'
    let a := Specs.SchemeFoundations.ProperIntersectionSpecialization.fiberCycle ps γ
      (F.parameter.endpoint (0 : k))
    let b := Specs.SchemeFoundations.ProperIntersectionSpecialization.fiberCycle ps γ
      (F.parameter.endpoint (1 : k))
    let endpointCycles (s : ℤ) : Prop :=
      ∃ a b : Cycles X s,
        toCycle (properPush x s a) = toCycle (cycleProduct N (closedCycle n x) (closedCycle m v)) ∧
        toCycle (properPush x s b) = toCycle
          (cycleProduct N (closedCycle n x) (closedCycle m (v ≫ F.translate.hom))) ∧
        QuotientAddGroup.mk' (RationalEquivalence X s) a =
          QuotientAddGroup.mk' (RationalEquivalence X s) b
    have h' : endpointCycles (((n : ℤ) + m - N) + 1 - 1) := ⟨a, b, ha, hb, hq⟩
    have ht : ((n : ℤ) + m - N) + 1 - 1 = (n : ℤ) + m - N := by omega
    have h'' : endpointCycles ((n : ℤ) + m - N) := ht ▸ h'
    obtain ⟨a', b', ha', hb', hq'⟩ := h''
    exact ⟨a', b', toCycle_inj ha', toCycle_inj hb', hq'⟩
  obtain ⟨v', hv', htests, a, b, ha, hb, hq⟩ := endpoints
  letI := hv'
  have hB : MeetsTests n T b := by
    intro y hy j
    have hs : cycleSupport (pushClosedCycle x _ b) ⊆ Set.range v' := by
      rw [← properPush_eq_pushClosedCycle, hb]
      exact (AssociativityOfProperIntersections.cycleSupport_cycleProduct_subset N _ _).trans
        (Set.inter_subset_right.trans (SpecializationCycleTransport.cycleSupport_closedCycle_subset _ _))
    letI := (T j).closed
    have hpro := (properIn_iff_dim (intersection_closed ((T j).ι ≫ x) v')).mp (htests j)
    have hsub : x '' (closure ({y.1} : Set X) ∩ Set.range (T j).ι) ⊆
        IntersectionSupport ((T j).ι ≫ x) v' := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, ht⟩ := hw.2
      exact ⟨⟨t, congrArg x ht⟩, supported_push x v' b hs y hy w hw.1⟩
    have hdim := (dimension_mono hsub).trans hpro
    rw [dimension_image, show ((T j).dim : ℤ) + m - N = ((n : ℤ) + m - N) + (T j).dim - n by
      omega] at hdim
    exact hdim
  have hprod : cycleProduct N (closedCycle n x) (closedCycle m v) =
      intersectionCycle ((n : ℤ) + m - N) x v := by
    apply SpecializationCycleTransport.closedProduct_eq_intersection p' N (projective_dimension k N)
    · rw [dimension_range, hn]
      simp [dimBound]
    · rw [dimension_range, hdC]
      simp [dimBound, m]
    · rwa [hm]
  have hA :
      a = closedCycle ((n : ℤ) + m - N) (pullback.fst i c) := by
    apply SpecializationCycleTransport.pushClosedCycle_injective x _
    rw [← properPush_eq_pushClosedCycle, ha, hprod, properPush_eq_pushClosedCycle]
    have hCX : topologicalKrullDim (IntersectionSupport c i) ≤ dimBound d := by
      rw [show IntersectionSupport c i = IntersectionSupport i c from Set.inter_comm _ _]
      exact hXc
    have hw : intersectionCycle (d : ℤ) x v =
        pushClosedCycle x (d : ℤ) (closedCycle d (pullback.fst i c)) := by
      rw [ProperIntersectionTorCycle.intersectionSymm, ← intersectionCycle_postcomp_iso e
        (projectiveSpace k N).hom p' (d : ℤ) c i hCX,
        hcycle]
      have hdim : topologicalKrullDim (Set.range (pullback.fst i c)) ≤ dimBound d := by
        rw [← dimension_image i, ← Set.range_comp (f := pullback.fst i c) (g := i)]
        change topologicalKrullDim ↥(Set.range (intersectionι i c)) ≤ dimBound d
        rwa [Scheme.Pullback.range_fst_comp]
      have hdim' : topologicalKrullDim ↥(Set.range (intersectionι i c)) ≤ dimBound d := by
        rwa [Scheme.Pullback.range_fst_comp]
      rw [closedCycle_comp _ _ _ hdim, closedCycle_comp _ _ _ hdim']
      simp only [intersectionι, Category.assoc, x]
    exact hm.symm ▸ hw
  have hmove : ∃ b : Cycles X ((n : ℤ) + m - N), MeetsTests n T b ∧
      QuotientAddGroup.mk' (RationalEquivalence X _) b =
        QuotientAddGroup.mk' (RationalEquivalence X _)
          (closedCycle ((n : ℤ) + m - N) (pullback.fst i c)) :=
    ⟨b, hB, hq.symm.trans (congrArg _ hA)⟩
  exact hm ▸ hmove

/-- The moving lemma from the residual cone theorem and a projective
translation deformation. -/
theorem movingLemma_conditional
    (deform : movingDeformationType.{u}) : movingLemmaType.{u} := by
  classical
  intro k _ _ N n X _ i _ _ hn ι _ T r
  letI := embeddingNoetherian i
  intro a
  apply move_sum a
  intro x _
  have hr : 0 ≤ r := x.2.1
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  let q := QuotientAddGroup.mk' (RationalEquivalence X (d : ℤ))
  by_cases hd : d < n
  swap
  · refine ⟨Finsupp.single x 1, singleton_meetsTests x (fun j ↦ ?_), rfl⟩
    refine (test_intersection_le (T j) _).trans ?_
    have h := dimBound_mono (show ((T j).dim : ℤ) ≤ (d : ℤ) + (T j).dim - n by omega)
    simpa [dimBound] using h
  have hN : n ≤ N := by
    obtain ⟨E⟩ := RelativeProjectiveSpace.fieldModel k N
    let e := (Over.forget _).mapIso E.symm
    have h := (i ≫ e.hom).isClosedEmbedding.isInducing.topologicalKrullDim_le
    change topologicalKrullDim X ≤ topologicalKrullDim (Projective k N) at h
    rw [hn, projective_dimension] at h
    exact_mod_cast h
  letI (j : ι) : IsIntegral (T j).scheme := (T j).integral
  letI (j : ι) : IsClosedImmersion (T j).ι := (T j).closed
  have move_component (e : ℕ) (y : CyclePoint X (d : ℤ))
      (hy : ∀ j, topologicalKrullDim ↥(closure ({y.1} : Set X) ∩ Set.range (T j).ι) ≤
        dimBound ((d : ℤ) + (T j).dim - n + e)) :
      ∃ b : Cycles X d, MeetsTests n T b ∧ q b = q (Finsupp.single y 1) := by
    induction e generalizing y with
    | zero =>
        exact ⟨Finsupp.single y 1, singleton_meetsTests y (by simpa using hy), rfl⟩
    | succ e ih =>
        let Z := reducedClosure y.1
        let z := reducedClosureι y.1
        letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral y.1
        have hz : topologicalKrullDim Z = (d : WithBot ℕ∞) := by
          rw [ChowCycleGroups.reducedClosureDimension y.1, y.2.2]
          rfl
        obtain ⟨C, hC, c, hc, R, hdim, hproper, htor, hR, hbound, _, _⟩ :=
          MovingProjectionResidualCycle.residualCone.{u} k N n d hN hd i z hn hz (fun j ↦ (T j).ι)
            (fun j ↦ (T j).dim) (fun j ↦ (T j).dimension)
        letI := hC
        letI := hc
        obtain ⟨b, hb, hqb⟩ := deformation_step deform i c hn hN hdim T hproper htor
        obtain ⟨R', hR', hqR'⟩ := move_sum R (fun w hw ↦ ih w (fun j ↦ by
          apply residual_bound_step (hy j)
          have h := (hbound w hw).2.2 j
          rw [show Set.range z = closure ({y.1} : Set X) from range_reducedClosureι y.1] at h
          exact h))
        have hzcycle : closedCycle d z = Finsupp.single y 1 :=
          AssociativityOfProperIntersections.moduleCycle_reducedClosure y
        rw [hR, hzcycle] at hqb
        refine ⟨b - R', ?_, ?_⟩
        · rw [sub_eq_add_neg, ← neg_one_zsmul]
          exact meetsTests_add hb (meetsTests_smul (-1) hR')
        · rw [map_sub, hqb, hqR', map_add, add_sub_cancel_right]
  refine move_component n x (fun j ↦ ?_)
  refine (test_intersection_le (T j) _).trans ?_
  have h := dimBound_mono
    (show ((T j).dim : ℤ) ≤ (d : ℤ) + (T j).dim - n + n by omega)
  simpa [dimBound] using h

end

end SchemeFoundations.ChowMovingLemma

universe v8_closure_922f4fc2b11d44ae_u0
theorem _root_.«SchemeFoundations».«ChowMovingLemma».«movingLemma» : _root_.«Specs».«SchemeFoundations».«ChowMovingLemma».«movingLemmaType».{v8_closure_922f4fc2b11d44ae_u0} :=
  @_root_.«SchemeFoundations».«ChowMovingLemma».«movingLemma_conditional».{v8_closure_922f4fc2b11d44ae_u0} (@_root_.«SchemeFoundations».«MovingByProjectiveTranslation».«movingDeformation».{v8_closure_922f4fc2b11d44ae_u0})
