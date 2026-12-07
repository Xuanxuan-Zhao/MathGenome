import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionResidualCycle
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionGoodCentre
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionSampleMultiplicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.ProjectiveSpaces
import MathGenome.Internal.AlgebraCore.P103.Ch11.VanishingAndFlatness
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.AffineSpace
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.MiracleFlatness
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalStructure

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionGoodCentre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.MovingProjectionResidualCycle

open Specs.SchemeFoundations.MovingProjectionResidualCycle

noncomputable section

variable {Y : Type u} [TopologicalSpace Y]

/-- Regard an irreducible closed contained in a subspace as an irreducible
closed of that subspace. -/
private def inSubspace {S : Set Y} (D : IrreducibleCloseds Y) (hD : (D : Set Y) ⊆ S) :
    IrreducibleCloseds S where
  carrier := Subtype.val ⁻¹' (D : Set Y)
  isClosed' := D.isClosed.preimage continuous_subtype_val
  isIrreducible' := by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := D.isIrreducible.nonempty
      exact ⟨⟨x, hD hx⟩, hx⟩
    · rintro U V ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
      obtain ⟨a, ha, hau, hav⟩ := D.isIrreducible.isPreirreducible u v hu hv
        ⟨x.1, hx, hxu⟩ ⟨y.1, hy, hyv⟩
      exact ⟨⟨a, hD ha⟩, ha, hau, hav⟩

private lemma inSubspace_lt {S : Set Y} {D F : IrreducibleCloseds Y}
    (hD : (D : Set Y) ⊆ S) (hF : (F : Set Y) ⊆ S) (h : D < F) :
    inSubspace D hD < inSubspace F hF := by
  refine lt_of_le_not_ge ?_ (fun hle => h.not_ge ?_)
  · change (Subtype.val ⁻¹' (D : Set Y)) ⊆ Subtype.val ⁻¹' (F : Set Y)
    exact Set.preimage_mono (show (D : Set Y) ⊆ F from h.le)
  · change (Subtype.val ⁻¹' (F : Set Y)) ⊆ Subtype.val ⁻¹' (D : Set Y) at hle
    intro x hx
    exact hle (a := ⟨x, hF hx⟩) hx

private lemma series_mem_last (p : LTSeries (IrreducibleCloseds Y)) (i : Fin (p.length + 1)) :
    p i ≤ p.last := p.monotone (Fin.le_last i)

private def seriesInSubspace (p : LTSeries (IrreducibleCloseds Y)) {S : Set Y}
    (hS : (p.last : Set Y) ⊆ S) : LTSeries (IrreducibleCloseds S) :=
  LTSeries.mk p.length
    (fun j => inSubspace (p j) (subset_trans (series_mem_last p j) hS))
    (fun _ _ h => inSubspace_lt _ _ (p.strictMono h))

@[simp] theorem dimensionPred_bot : dimensionPred ⊥ = ⊥ := by
  simp [dimensionPred]

@[simp] theorem dimensionPred_zero : dimensionPred 0 = ⊥ := by
  simp [dimensionPred]

theorem dimensionPred_succ (n : ℕ) : dimensionPred ((n + 1 : ℕ) : WithBot ℕ∞) =
    (n : WithBot ℕ∞) := by
  unfold dimensionPred
  refine le_antisymm (iSup_le fun m => ?_) (le_iSup_of_le n ?_)
  · split
    · rename_i h
      exact_mod_cast Nat.lt_succ_iff.mp (show m < n + 1 by exact_mod_cast h)
    · exact bot_le
  · rw [ite_eq_left (by exact_mod_cast Nat.lt_succ_self n)]

/-- If every component of the original intersection has a point outside the
residual intersection, the latter either lies in the collision locus or loses
at least one dimension. The proof works with chains, including empty sets. -/
theorem residualDimensionBound {A B E : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (hE : IsClosed E) (hcover : A ⊆ B ∪ E)
    (hsamples : ∀ D : irreducibleComponents B, ∃ b : B, b ∈ D.1 ∧ b.1 ∉ A) :
    topologicalKrullDim A ≤ max (topologicalKrullDim E) (dimensionPred (topologicalKrullDim B)) := by
  rw [topologicalKrullDim, Order.krullDim]
  refine sSup_le ?_
  rintro _ ⟨p, rfl⟩
  change (p.length : WithBot ℕ∞) ≤ _
  let ps : LTSeries (IrreducibleCloseds Y) := p.map _ (IrreducibleCloseds.map_strictMono_of_isInducing
    (IsInducing.subtypeVal (t := A)))
  have hpA : (ps.last : Set Y) ⊆ A := by
    change closure (Subtype.val '' (p.last : Set A)) ⊆ A
    exact hA.closure_subset_iff.mpr (fun _ ⟨a, _, ha⟩ => ha ▸ a.property)
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp ps.last.isIrreducible.isPreirreducible
      B E hB hE (hpA.trans hcover) with hpsB | hpsE
  · let q := seriesInSubspace ps hpsB
    obtain ⟨D, hD, hqD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (q.last : Set B) q.last.isIrreducible
    obtain ⟨b, hbD, hbA⟩ := hsamples ⟨D, hD⟩
    let F : IrreducibleCloseds B := ⟨D, hD.1, isClosed_of_mem_irreducibleComponents D hD⟩
    have hlt : q.last < F := by
      refine lt_of_le_not_ge hqD (fun hle => hbA (hpA ?_))
      exact hle hbD
    have hdim := Order.LTSeries.length_le_krullDim (q.snoc F hlt)
    have hstrict : (p.length : WithBot ℕ∞) < topologicalKrullDim B := by
      refine lt_of_lt_of_le ?_ hdim
      exact_mod_cast Nat.lt_succ_self p.length
    refine le_max_of_le_right ?_
    unfold dimensionPred
    exact le_iSup_of_le p.length (by rw [ite_eq_left hstrict])
  · exact le_max_of_le_left (Order.LTSeries.length_le_krullDim (seriesInSubspace ps hpsE))

/-- Every point of the pullback of the projected image on a test subvariety
lies in the original intersection or the closure of the off-diagonal collisions. -/
theorem collisionCover {X Y Z : Scheme.{u}} [JacobsonSpace X]
    (f : X ⟶ Y) [IsFinite f] (z : Z ⟶ X) [IsClosedImmersion z]
    {T : Set X} (hT : IsClosed T) :
    T ∩ f ⁻¹' Set.range (z ≫ f) ⊆
      (Set.range z ∩ T) ∪ collisionClosure f z T := by
  have hclosed : IsClosed (T ∩ f ⁻¹' Set.range (z ≫ f)) := hT.inter
    ((z ≫ f).isClosedMap.isClosed_range.preimage f.continuous)
  rw [← closure_inter_closedPoints hclosed]
  have hcollision : IsClosed (collisionClosure f z T) := isClosed_closure
  apply ((z.isClosedEmbedding.isClosed_range.inter hT).union hcollision).closure_subset_iff.mpr
  rintro x ⟨⟨hxT, a, ha⟩, hx⟩
  by_cases hz : x ∈ Set.range z
  · exact Or.inl ⟨hz, hxT⟩
  · have hfx : IsClosed ({f x} : Set Y) := by
      simpa only [Set.image_singleton] using f.isClosedMap {x} hx
    have hfx' : f (z a) = f x := ha
    have hza : IsClosed ({z a} : Set X) := by
      have hfiber : (f ⁻¹' {f x}).Finite :=
        (locallyQuasiFinite_iff_finite_preimage_singleton (f := f)).mp
          inferInstance (f x)
      have : JacobsonSpace ↥(f ⁻¹' {f x}) :=
        JacobsonSpace.of_isClosedEmbedding ((hfx.preimage f.continuous).isClosedEmbedding_subtypeVal)
      have : Finite ↥(f ⁻¹' {f x}) := hfiber
      have hclosedPt : IsClosed ({⟨z a, hfx'⟩} : Set ↥(f ⁻¹' {f x})) := isClosed_discrete _
      simpa only [Set.image_singleton] using
        (hfx.preimage f.continuous).isClosedEmbedding_subtypeVal.isClosedMap _ hclosedPt
    exact Or.inr (subset_closure ⟨hxT, hx, a, hza, fun h => hz ⟨a, h⟩, hfx'⟩)

/-- A component in the finite inverse image satisfies the residual estimate
when it misses the samples and the off-diagonal collisions obey the expected bound. -/
theorem projectionResidualDimensionBound {X Y Z : Scheme.{u}} [JacobsonSpace X]
    (f : X ⟶ Y) [IsFinite f] (z : Z ⟶ X) [IsClosedImmersion z]
    {T : Set X} (hT : IsClosed T) {a : X} (b : WithBot ℕ∞)
    (hcomponent : closure ({a} : Set X) ⊆ f ⁻¹' Set.range (z ≫ f))
    (hcollision : topologicalKrullDim (collisionClosure f z T) ≤ b)
    (hsamples : ∀ D : irreducibleComponents ↥(Set.range z ∩ T),
      ∃ x : ↥(Set.range z ∩ T), x ∈ D.1 ∧ x.1 ∉ closure ({a} : Set X)) :
    topologicalKrullDim ↥(closure ({a} : Set X) ∩ T) ≤
      max b (dimensionPred (topologicalKrullDim ↥(Set.range z ∩ T))) := by
  refine (residualDimensionBound (isClosed_closure.inter hT)
    (z.isClosedEmbedding.isClosed_range.inter hT) isClosed_closure ?_ ?_).trans
    (max_le_max hcollision le_rfl)
  · intro x hx
    exact collisionCover f z hT ⟨hx.2, hcomponent hx.1⟩
  · intro D
    obtain ⟨x, hxD, hx⟩ := hsamples D
    exact ⟨x, hxD, fun h => hx h.1⟩

/-- Miracle flatness for a quasi-finite local map of regular local rings of the
same dimension. The local source algebra need only be quasi-finite. -/
theorem flatOfQuasiFiniteLocal {R S : Type u} [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.QuasiFinite R S]
    (hdim : ringKrullDim S = ringKrullDim R) : Module.Flat R S := by
  let m := IsLocalRing.maximalIdeal R
  let J := m.map (algebraMap R S)
  let e : m.Fiber S ≃ₐ[R] S ⧸ J :=
    (Algebra.TensorProduct.congr
      (.symm (.ofBijective _ (Ideal.bijective_algebraMap_quotient_residueField m))) .refl).trans
      ((Algebra.TensorProduct.comm _ _ _).trans
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S m).symm.restrictScalars _))
  have : IsArtinianRing (S ⧸ J) := e.toRingEquiv.isArtinianRing
  have : Nontrivial (S ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.map_maximalIdeal_lt_top (algebraMap R S)).ne
  refine AdvCommAlg.CohenMacaulay.miracleFlatnessRing R S
    (AdvCommAlg.CohenMacaulay.regularLocal_cohenMacaulay S) ?_
  change ringKrullDim S = ringKrullDim R + ringKrullDim (S ⧸ J)
  rw [(ringKrullDimZero_iff_ringKrullDim_eq_zero (R := S ⧸ J)).mp inferInstance, add_zero]
  exact hdim

/-- A locally quasi-finite morphism with regular local rings and equal stalk
dimensions is flat. This applies before any residue degree computation. -/
theorem flatOfQuasiFiniteStalks {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (hY : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (hdim : ∀ x : X, ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x))) :
    Flat f := by
  apply Flat.of_stalkMap
  intro x
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  let g : R →+* S := (f.stalkMap x).hom
  let := g.toAlgebra
  have : IsRegularLocalRing R := hY (f x)
  have : IsRegularLocalRing S := hX x
  have : IsLocalHom (algebraMap R S) := show IsLocalHom (f.stalkMap x).hom by infer_instance
  have : Algebra.QuasiFinite R S := RingHom.quasiFinite_algebraMap.mp (f.quasiFiniteAt x)
  exact RingHom.flat_algebraMap_iff.mpr (flatOfQuasiFiniteLocal (hdim x))

open ChowCycleSpecs
open private pointDim_residue_trdeg pointDim_add_fiber from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

private lemma pointDim_fiber_eq_zero {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) : pointDim (f.asFiber x) = 0 := by
  let F := f.fiber (f x)
  let t := f.asFiber x
  change topologicalKrullDim (closure ({t} : Set F)) = _
  rw [isClosed_singleton.closure_eq]
  apply le_antisymm (topologicalKrullDim_zero_of_discreteTopology _)
  have : Nonempty (IrreducibleCloseds ({t} : Set F)) :=
    ⟨{(⟨t, rfl⟩ : ↥({t} : Set F))}⟩
  exact Order.krullDim_nonneg

/-- Finite morphisms between smooth integral varieties of the same dimension
over the same field are flat. Compare the stalk dimensions using the finite fibres. -/
theorem flatOfFiniteSmooth {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (f : X ⟶ Y) [IsFinite f] [Smooth (f ≫ p)] (hdim : topologicalKrullDim X = topologicalKrullDim Y) :
    Flat f := by
  refine flatOfQuasiFiniteStalks f
    (_root_.SchemeFoundations.ProperIntersectionTorCycle.smoothStalks (f ≫ p))
    (_root_.SchemeFoundations.ProperIntersectionTorCycle.smoothStalks p) ?_
  intro x
  obtain ⟨r, hpointY, htrY⟩ := pointDim_residue_trdeg p (f x)
  obtain ⟨s, hpointX, htrX⟩ := pointDim_residue_trdeg (f ≫ p) x
  have hpointX' := pointDim_add_fiber p f x hpointY
    (show pointDim (f.asFiber x) = ((0 : ℕ) : WithBot ℕ∞) from pointDim_fiber_eq_zero f x)
  have hpointXr : pointDim x = (r : WithBot ℕ∞) := by simpa using hpointX'
  have hrs : s = r := by exact_mod_cast hpointX.symm.trans hpointXr
  obtain ⟨a, u, v, ha, hu, hv, hav⟩ := IntegralSchemeDimension.stalk_dimension k X (f ≫ p) x
  obtain ⟨b, w, t, hb, hw, ht, hbt⟩ := IntegralSchemeDimension.stalk_dimension k Y p (f x)
  have hab : a = b := by exact_mod_cast ha.symm.trans (hdim.trans hb)
  have hvs : v = s := by exact_mod_cast hv.symm.trans htrX
  have htr : t = r := by exact_mod_cast ht.symm.trans htrY
  have huw : u = w := by omega
  exact hu.trans (huw ▸ hw.symm)

private lemma exists_closed_mem_of_component [JacobsonSpace Y] {S : Set Y}
    (hS : IsClosed S) (D : irreducibleComponents S) :
    ∃ x : S, x ∈ D.1 ∧ IsClosed ({x.1} : Set Y) := by
  have hD : IsClosed D.1 := isClosed_of_mem_irreducibleComponents _ D.2
  have hclosed : IsClosed (Subtype.val '' D.1 : Set Y) :=
    hS.isClosedEmbedding_subtypeVal.isClosedMap _ hD
  obtain ⟨x, ⟨a, ha, rfl⟩, hx⟩ := nonempty_inter_closedPoints
    (D.2.1.nonempty.image Subtype.val) hclosed.isLocallyClosed
  exact ⟨a, ha, hx⟩

/-- A finite list of tests requires only finitely many closed sample points,
even when individual intersections are reducible or empty. -/
theorem chooseSamplePoints [JacobsonSpace Y] [NoetherianSpace Y] {ι : Type u} [Finite ι]
    {Z : Set Y} (hZ : IsClosed Z) (hne : Z.Nonempty) (T : ι → Set Y)
    (hT : ∀ j, IsClosed (T j)) :
    ∃ S : Finset Y, (∃ x ∈ S, x ∈ Z) ∧
      (∀ j (D : irreducibleComponents ↥(Z ∩ T j)),
        ∃ x : ↥(Z ∩ T j), x ∈ D.1 ∧ x.1 ∈ S) ∧
      ∀ x ∈ S, IsClosed ({x} : Set Y) ∧ x ∈ Z := by
  classical
  obtain ⟨z, hz, hzclosed⟩ := nonempty_inter_closedPoints hne hZ.isLocallyClosed
  let D := fun j => irreducibleComponents ↥(Z ∩ T j)
  have (j : ι) : Finite (D j) :=
    (NoetherianSpace.finite_irreducibleComponents (α := ↥(Z ∩ T j))).to_subtype
  let I := Σ j : ι, D j
  let := Fintype.ofFinite I
  choose x hxD hxClosed using fun a : I => exists_closed_mem_of_component
    (hZ.inter (hT a.1)) a.2
  let S : Finset Y := insert z (Finset.univ.image (fun a : I => (x a).1))
  refine ⟨S, ⟨z, Finset.mem_insert_self .., hz⟩, ?_, ?_⟩
  · intro j B
    exact ⟨x ⟨j, B⟩, hxD ⟨j, B⟩, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨hzclosed, hz⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨hxClosed a, (x a).property.1⟩

attribute [local instance] MvPolynomial.gradedAlgebra

open LinearAlgebraicGroups.Specs.ProjectiveSpaces (constants coordinateOpen chartInclusion)
open LinearAlgebraicGroups.ProjectiveSpaces (coordinateOpenCover polynomialChartCoordinates)
open private constantsEquiv from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.ProjectiveSpaces
open private finiteTypeOverDegreeZero projNoetherian embeddingNoetherian from
  MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionResidualCycle

theorem projectiveStructureProper (k : Type u) [Field k] (N : ℕ) :
    IsProper (projectiveSpace k N).hom := by
  let ι := ULift.{u} (Fin (N + 1))
  have : Algebra.FiniteType (grading k N 0) (Coordinates k N) := finiteTypeOverDegreeZero k N
  have : IsIso (CommRingCat.ofHom (constants k ι)) :=
    (constantsEquiv k ι).toCommRingCatIso.isIso_hom
  change IsProper (Proj.toSpecZero (grading k N) ≫ Spec.map (CommRingCat.ofHom (constants k ι)))
  infer_instance

/-- The homogeneous zero ideal is the generic point of this polynomial Proj. -/
private def projectiveGenericPoint (k : Type u) [Field k] (N : ℕ) : P k N where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le := by
    intro h
    let v := coordinate k (0 : Fin (N + 1))
    have hv : v ∈ HomogeneousIdeal.irrelevant (grading k N) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (MvPolynomial.isHomogeneous_X _ _)
    have hz : v = 0 := Ideal.mem_bot.mp (h hv : v ∈ (⊥ : Ideal (Coordinates k N)))
    exact MvPolynomial.X_ne_zero _ hz

theorem projectiveIntegral (k : Type u) [Field k] (N : ℕ) : IsIntegral (P k N) := by
  let η := projectiveGenericPoint k N
  have hη : closure ({η} : Set (P k N)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (ProjectiveSpectrum.le_iff_mem_closure (grading k N) η x).mp (show (⊥ : HomogeneousIdeal (grading k N)) ≤
      x.asHomogeneousIdeal from bot_le)
  have : IrreducibleSpace (P k N) :=
    (irreducibleSpace_def _).mpr (show IsIrreducible (Set.univ : Set (P k N)) from
      hη ▸ (isIrreducible_singleton (x := η)).closure)
  have (x : P k N) : _root_.IsReduced ((P k N).presheaf.stalk x) := by
    let e := Proj.stalkIso (grading k N) x
    let I := x.asHomogeneousIdeal.toIdeal
    have : I.IsPrime := x.isPrime
    let B := HomogeneousLocalization.AtPrime (grading k N) I
    let R := Localization.AtPrime I
    let g := (algebraMap B R).comp e.hom.hom
    exact isReduced_of_injective g ((HomogeneousLocalization.val_injective _).comp
      (ConcreteCategory.bijective_of_isIso e.hom).injective)
  have : IsReduced (P k N) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem projectiveDimension (k : Type u) [Field k] (N : ℕ) :
    topologicalKrullDim (P k N) = (N : WithBot ℕ∞) := by
  classical
  let ι := ULift.{u} (Fin (N + 1))
  let j : ι := ULift.up 0
  let W := coordinateOpen k ι j
  let p := (projectiveSpace k N).hom
  have : IsProper p := projectiveStructureProper k N
  have : IsIntegral (P k N) := projectiveIntegral k N
  have : Nonempty W :=
    ⟨⟨projectiveGenericPoint k N, fun h =>
      MvPolynomial.X_ne_zero j (by exact Ideal.mem_bot.mp h)⟩⟩
  have hdim := IntegralSchemeDimension.open_dimension k (P k N) p W
  obtain ⟨e, _, _⟩ := polynomialChartCoordinates k ι j
  let e' := Proj.basicOpenIsoSpec (grading k N) (MvPolynomial.X j)
    (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos
  have hW := (TopCat.homeoOfIso ((Scheme.forgetToTop).mapIso e')).isHomeomorph.topologicalKrullDim_eq _
  have hcard : Nat.card {i : ι // i ≠ j} = N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have : Unique {i : ι // i = j} :=
      ⟨⟨⟨j, rfl⟩⟩, fun x => Subtype.ext x.property⟩
    rw [Fintype.card_unique (α := {i : ι // i = j})]
    change Fintype.card (ULift.{u} (Fin (N + 1))) - 1 = N
    simp
  rw [← hdim]
  change topologicalKrullDim W = _
  rw [hW]
  change topologicalKrullDim (PrimeSpectrum _) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← e.ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, hcard]


set_option backward.isDefEq.respectTransparency false in
theorem projectiveStructureSmooth (k : Type u) [Field k] (N : ℕ) :
    Smooth (projectiveSpace k N).hom := by
  let ι := ULift.{u} (Fin (N + 1))
  let p := (projectiveSpace k N).hom
  have : MorphismProperty.RespectsIso (@Smooth.{u}) := by
    rw [HasRingHomProperty.eq_affineLocally (@Smooth.{u}) (Q := @RingHom.Smooth.{u, u})]
    exact affineLocally_respectsIso _ RingHom.Smooth.propertyIsLocal.respectsIso
  have : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth.{u, u})
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth.{u}) (f := p)
    (fun j : ι => Proj.basicOpen (grading k N) (MvPolynomial.X j))
    (coordinateOpenCover k ι) ?_
  intro j
  obtain ⟨e, he, _⟩ := polynomialChartCoordinates k ι j
  let ê := CommRingCat.ofHom e.toRingHom
  have : IsIso ê := e.toCommRingCatIso.isIso_hom
  let e' := Proj.basicOpenIsoSpec (grading k N) (MvPolynomial.X j)
    (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth.{u}) e'.inv, ← Category.assoc]
  change Smooth (chartInclusion k ι j ≫ p)
  change Smooth (Proj.awayι (grading k N) (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X _ _)
    Nat.one_pos ≫ (Proj.toSpecZero (grading k N) ≫ Spec.map (CommRingCat.ofHom (constants k ι))))
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  let g := CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial {i : ι // i ≠ j} k)
  have hcomp : g ≫ ê =
      CommRingCat.ofHom (constants k ι) ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (grading k N)
          (Submonoid.powers (MvPolynomial.X j))) :=
    CommRingCat.hom_ext (RingHom.ext he)
  rw [← hcomp, Spec.map_comp, MorphismProperty.cancel_left_of_respectsIso (P := @Smooth.{u})]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

open Specs.SchemeFoundations.ProperIntersectionTorCycle
open private closedModuleStalkQuotientAt from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle

private lemma canonicalTor_vanishes_of_right_flat {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) [Module.Flat R N] (q : ℕ) (hq : 0 < q) :
    Subsingleton (CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs.Tor M N q) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let A := (P103.Specs.Ch11.TorBalance.commRightFunctor R).obj M
  let D := P103.Ch11.ExtTorDefinitions.resolutionFamily Rᵐᵒᵖ A
  exact P103.Ch11.VanishingAndFlatness.tor_left_flat R A N
    ((P103.Ch02.FlatnessTests.commutative_flat_iff R N).mpr ‹_›) D.val D.property j

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private lemma closedCycle_comp_iso {A B Y : Scheme.{u}} [IsNoetherian Y] (d : ℤ)
    (e : A ⟶ B) [IsIso e] (j : B ⟶ Y) [IsClosedImmersion j] :
    closedCycle d (e ≫ j) = closedCycle d j := by
  classical
  have hr : range (e ≫ j) = range j := by
    rw [show (⇑(e ≫ j) : A → Y) = j ∘ e from rfl, Set.range_comp,
      Set.range_eq_univ.mpr (show Function.Surjective e from e.homeomorph.surjective), Set.image_univ]
  ext x
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule (e ≫ j)))) then _ else 0) =
    (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule j))) then _ else 0)
  rw [ChowCycleGroups.closedModuleSupport, ChowCycleGroups.closedModuleSupport, hr,
    j.isClosedEmbedding.isClosed_range.closure_eq]
  split
  · rename_i hx
    rcases hx with ⟨a, _, hax⟩
    obtain ⟨t, ht⟩ := hr.symm ▸ (hax ▸ a.property)
    have ht' : j (e t) = x.1 := ht
    let R := Y.presheaf.stalk (j (e t))
    let f : R →+* A.presheaf.stalk t := ((e ≫ j).stalkMap t).hom
    let g : R →+* B.presheaf.stalk (e t) := (j.stalkMap (e t)).hom
    have hf : f = (e.stalkMap t).hom.comp g := congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp e j t)
    have hker : RingHom.ker f = RingHom.ker g := by
      rw [hf]
      exact RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso (e.stalkMap t)).injective
    obtain ⟨l⟩ := closedModuleStalkQuotientAt (e ≫ j) t
    obtain ⟨r⟩ := closedModuleStalkQuotientAt j (e t)
    change ModuleStalk (closedModule (e ≫ j)) (j (e t)) ≃ₗ[R] R ⧸ RingHom.ker f at l
    change ModuleStalk (closedModule j) (j (e t)) ≃ₗ[R] R ⧸ RingHom.ker g at r
    let eqQuot : (R ⧸ RingHom.ker f) ≃ₗ[R] (R ⧸ RingHom.ker g) :=
      Submodule.quotEquivOfEq _ _ hker
    let E := l.trans (eqQuot.trans r.symm)
    have he := E.length_eq
    change Module.length (Y.presheaf.stalk (j (e t))) (ModuleStalk (closedModule (e ≫ j)) (j (e t))) =
      Module.length (Y.presheaf.stalk (j (e t))) (ModuleStalk (closedModule j) (j (e t))) at he
    rw [← ht', he]
  · rfl

private lemma closedImmersion_iso_of_equal_finite_dim {X Y : Scheme.{u}} [IsIntegral Y]
    (i : X ⟶ Y) [IsClosedImmersion i] (N : ℕ)
    (hX : topologicalKrullDim X = (N : WithBot ℕ∞))
    (hY : topologicalKrullDim Y = (N : WithBot ℕ∞)) : IsIso i := by
  have h : Function.Surjective i := by
    by_contra hns
    obtain ⟨p, hp⟩ := (Order.le_krullDim_iff (α := IrreducibleCloseds X) (n := N)).mp hX.ge
    let q := p.map _ (IrreducibleCloseds.map_strictMono_of_isInducing i.isClosedEmbedding.isInducing)
    let F : IrreducibleCloseds Y := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hq : q.last < F := by
      refine lt_of_le_not_ge (Set.subset_univ _) ?_
      intro hle
      have hs : (q.last : Set Y) ⊆ Set.range i :=
        i.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr (Set.image_subset_range _ _)
      exact hns (fun y => hs (hle (Set.mem_univ y)))
    have hdim := Order.LTSeries.length_le_krullDim (q.snoc F hq)
    change ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Y at hdim
    rw [hp, hY] at hdim
    exact (Nat.not_succ_le_self N) (by exact_mod_cast hdim)
  have : Surjective i := ⟨h⟩
  exact isIso_of_isClosedImmersion_of_surjective i

/-- In equal dimension the embedding identifies the source with the ambient
projective space. Its intersection with the cycle is the original cycle. -/
theorem residualConeSameDimension {k : Type u} [Field k] (N d : ℕ)
    {X Z : Scheme.{u}} [IsIntegral Z] (i : X ⟶ P k N) [IsClosedImmersion i]
    (z : Z ⟶ X) [IsClosedImmersion z]
    (hX : topologicalKrullDim X = (N : WithBot ℕ∞))
    (hZ : topologicalKrullDim Z = (d : WithBot ℕ∞)) :
    letI := embeddingNoetherian i
    let c := z ≫ i
    ProperIn (IntersectionSupport i c) d ∧
      intersectionCycle d c i = closedCycle d (intersectionι i c) ∧
      closedCycle d (pullback.fst i c) = closedCycle d z := by
  dsimp only
  let c := z ≫ i
  have : IsNoetherian X := embeddingNoetherian i
  have : IsIntegral (P k N) := projectiveIntegral k N
  have : IsIso i := closedImmersion_iso_of_equal_finite_dim i N hX (projectiveDimension k N)
  have hdim : topologicalKrullDim ↥(Set.range c) = (d : WithBot ℕ∞) := by
    rw [← c.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _, hZ]
  have hTor : ∀ x : P k N, ∀ q : ℕ, 0 < q →
      Subsingleton (stalkTor (closedModule c) (closedModule i) x q) := by
    intro x q hq
    obtain ⟨a, rfl⟩ := (show Function.Surjective i from i.homeomorph.surjective) x
    let R := (P k N).presheaf.stalk (i a)
    obtain ⟨e⟩ := closedModuleStalkQuotientAt i a
    have hk := (RingHom.injective_iff_ker_eq_bot (i.stalkMap a).hom).mp
      (ConcreteCategory.bijective_of_isIso (i.stalkMap a)).injective
    have : Module.Flat R (ModuleStalk (closedModule i) (i a)) :=
      Module.Flat.of_linearEquiv (e.trans (Submodule.quotEquivOfEqBot _ hk))
    exact canonicalTor_vanishes_of_right_flat _ _ q hq
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨a, _, rfl⟩
    have hsub : closure ({a.1} : Set (P k N)) ⊆ Set.range c :=
      c.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr a.2.2)
    rw [dimBound, ite_eq_left (Int.natCast_nonneg d), Int.toNat_natCast, ← hdim]
    exact (IsInducing.subtypeVal.of_comp_iff.mp
      (show IsInducing (Subtype.val ∘ Set.inclusion hsub) from IsInducing.subtypeVal)).topologicalKrullDim_le
  · rw [SchemeFoundations.ProperIntersectionTorCycle.torIndependent d c i (fun x _ => hTor x)]
    have he : intersectionι c i = (pullbackSymmetry c i).hom ≫ intersectionι i c := by
      simp only [intersectionι, ← Category.assoc, pullbackSymmetry_hom_comp_fst]
      exact pullback.condition
    change moduleCycle d (closedModule (intersectionι c i)) = _
    rw [he]
    exact closedCycle_comp_iso d (pullbackSymmetry c i).hom (intersectionι i c)
  · have hcomp : pullback.fst i c = pullback.snd i c ≫ z := by
      apply (cancel_mono i).mp
      rw [Category.assoc]
      exact pullback.condition
    change moduleCycle d (closedModule (pullback.fst i c)) = _
    rw [hcomp]
    exact closedCycle_comp_iso d (pullback.snd i c) z

/-- An affine map over a field from a proper scheme to a separated scheme is
finite. For a linear projection, affineness follows on the standard
coordinate charts of its target. -/
theorem finiteOfAffineOverField {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsSeparated p] (f : X ⟶ Y) [IsAffineHom f]
    [IsProper (f ≫ p)] : IsFinite f :=
  IsFinite.iff_isProper_and_isAffineHom.mpr ⟨IsProper.of_comp f p, inferInstance⟩

/-- A finite map of integral varieties of equal dimension is surjective. -/
theorem surjectiveOfFiniteSameDimension {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [IsFinite f] (hdim : topologicalKrullDim X = topologicalKrullDim Y) :
    Function.Surjective f := by
  let x := genericPoint X
  let W := reducedClosure (f x)
  let w := reducedClosureι (f x)
  obtain ⟨n, hn, _⟩ := pointDim_residue_trdeg p (f x)
  have hx := pointDim_add_fiber p f x hn
    (show pointDim (f.asFiber x) = ((0 : ℕ) : WithBot ℕ∞) from pointDim_fiber_eq_zero f x)
  have hclosure : closure ({x} : Set X) = Set.univ := (genericPoint_spec X).def
  change topologicalKrullDim (closure ({x} : Set X)) = ((n + 0 : ℕ) : WithBot ℕ∞) at hx
  rw [hclosure, Nat.add_zero] at hx
  have hX : topologicalKrullDim X = (n : WithBot ℕ∞) :=
    ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).symm.trans hx
  have hW : topologicalKrullDim W = (n : WithBot ℕ∞) :=
    (ChowCycleGroups.reducedClosureDimension (f x)).trans hn
  have : IsIso w := closedImmersion_iso_of_equal_finite_dim w n hW (hdim.symm.trans hX)
  have hr : range w = closure ({f x} : Set Y) := by
    rw [Scheme.IdealSheafData.range_subschemeι, reducedClosureIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hsub : closure ({f x} : Set Y) ⊆ range f :=
    f.isClosedMap.isClosed_range.closure_subset_iff.mpr (singleton_subset_iff.mpr ⟨x, rfl⟩)
  intro y
  exact hsub (hr ▸ (show y ∈ range w from (show Function.Surjective w from w.homeomorph.surjective) y))

open scoped TensorProduct
open P103.Ch12.TorBaseChange (extendedResolution extendedResolution_projective firstTorEquiv)
open P103.Specs.Ch12.TorBaseChange (restrictedTor coefficientComplex)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (torLeftEquiv)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)

set_option maxHeartbeats 400000 in
/-- Flat extension of the first module and flatness of the second module over
the original ring kill the higher Tor over the extended ring. -/
theorem torVanishesOfMixedFlatBaseChange {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (M : ModuleCat.{u} R) (L N : ModuleCat.{u} S)
    (e : (S ⊗[R] M) ≃ₗ[S] L)
    [Module R N] [IsScalarTower R S N] [Module.Flat R N] (q : ℕ) (hq : 0 < q) :
    Subsingleton (Tor L N q) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let D := P103.Ch11.ExtTorDefinitions.resolutionFamily R M
  let E := extendedResolution (S := S) D.val
  let F : P103.Specs.Ch10.Comparison.LeftResolution S L :=
    { complex := E.complex
      ε := e.toLinearMap.comp E.ε
      surjective := e.surjective.comp E.surjective
      exact_zero := by
        rw [E.exact_zero]
        ext v
        change E.ε v = 0 ↔ e (E.ε v) = 0
        exact ⟨fun h => h ▸ e.map_zero, fun h => e.injective (h.trans e.map_zero.symm)⟩
      exact_succ := E.exact_succ }
  let iso := (torLeftEquiv L N F
    (extendedResolution_projective D.val D.property) (j+1)).trans
      (firstTorEquiv (S := S) D.val N (j+1))
  have : Subsingleton (restrictedTor (S := S) D.val N (j+1)) := by
    apply P103.Ch11.VanishingAndFlatness.homology_subsingleton_of_exact
    rw [ChainComplex.prev, ChainComplex.next_nat_succ]
    have h := Module.Flat.lTensor_exact N (LinearMap.exact_iff.mpr (D.val.exact_succ j).symm)
    exact h
  exact iso.injective.subsingleton

open HomogeneousLocalization

set_option backward.isDefEq.respectTransparency false in
private lemma map_awayMap {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n)
    {s t : Coordinates k n} (hs : s ∈ grading k n 1) (ht : t ∈ grading k n 1)
    {v : Coordinates k n} (hv : v = s * t) :
    (Away.map L.forms v).comp (awayMap (grading k n) ht hv) =
      (awayMap (grading k N) (L.forms.2 ht) (show L.forms v = L.forms s * L.forms t by
        rw [hv, map_mul])).comp (Away.map L.forms s) := by
  ext x : 1
  obtain ⟨m, a, ha, rfl⟩ := x.mk_surjective _ hs
  simp only [RingHom.comp_apply, awayMap_mk, Away.map_mk, map_mul, map_pow]
  rfl

private abbrev chartPoint {k : Type u} [Field k] {n : ℕ} (j : Fin (n + 1)) :
    coordinate k j ∈ grading k n 1 := MvPolynomial.isHomogeneous_X _ _

private abbrev sourceChart {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n)
    (j : Fin (n + 1)) : Scheme.{u} :=
  Spec (.of (Away (grading k N) (L.forms (coordinate k j))))

private abbrev sourceChartι {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n)
    (j : Fin (n + 1)) : sourceChart L j ⟶ P k N :=
  Proj.awayι (grading k N) _ (L.forms.2 (chartPoint (k := k) j)) Nat.one_pos

private abbrev chartProjection {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n)
    (j : Fin (n + 1)) : sourceChart L j ⟶ P k n :=
  Spec.map (CommRingCat.ofHom (Away.map L.forms (coordinate k j))) ≫
    Proj.awayι (grading k n) _ (chartPoint (k := k) j) Nat.one_pos

set_option backward.isDefEq.respectTransparency false in
private def liftedChart {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n)
    (j : Fin (n + 1)) : sourceChart L j ⟶ L.domain.toScheme :=
  IsOpenImmersion.lift L.domain.ι (sourceChartι L j) (by
    change (sourceChartι L j).opensRange.1 ⊆ L.domain.ι.opensRange.1
    rw [Proj.opensRange_awayι, Scheme.Opens.opensRange_ι]
    exact le_iSup (fun j : Fin (n+1) => Proj.basicOpen _ (L.forms (coordinate k j))) j)

@[reassoc]
private lemma liftedChart_fac {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n)
    (j : Fin (n + 1)) : liftedChart L j ≫ L.domain.ι = sourceChartι L j :=
  IsOpenImmersion.lift_fac ..

set_option backward.isDefEq.respectTransparency false in
private def projectionCover {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n) :
    L.domain.toScheme.OpenCover where
  I₀ := Fin (n + 1)
  X := sourceChart L
  f := liftedChart L
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      obtain ⟨j, hx⟩ := Opens.mem_iSup.mp x.2
      have hmem : x.1 ∈ (sourceChartι L j).opensRange := by
        rw [Proj.opensRange_awayι]
        exact hx
      obtain ⟨y, hy⟩ := hmem
      refine ⟨j, ⟨y, L.domain.ι.isOpenEmbedding.injective ?_⟩⟩
      rw [← Scheme.Hom.comp_apply, liftedChart_fac]
      exact hy
    · intro j
      change IsOpenImmersion (liftedChart L j)
      have : IsOpenImmersion (liftedChart L j ≫ L.domain.ι) := by
        rw [liftedChart_fac]
        exact Proj.instIsOpenImmersionAwayι _ _ _ _
      exact IsOpenImmersion.of_comp (liftedChart L j) L.domain.ι

set_option backward.isDefEq.respectTransparency false in
private lemma projectionChartOverlap {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j l : Fin (n + 1)) :
    pullback.fst (sourceChartι L j) (sourceChartι L l) ≫ chartProjection L j =
      pullback.snd (sourceChartι L j) (sourceChartι L l) ≫ chartProjection L l := by
  let s := coordinate k j
  let t := coordinate k l
  let hs := chartPoint (k := k) j
  let ht := chartPoint (k := k) l
  let h : L.forms (s * t) = L.forms s * L.forms t := map_mul L.forms s t
  let e := Proj.pullbackAwayιIso (grading k N) (L.forms.2 hs) Nat.one_pos
    (L.forms.2 ht) Nat.one_pos h
  rw [← cancel_epi e.inv]
  change e.inv ≫ pullback.fst _ _ ≫ (Spec.map _ ≫ _) =
    e.inv ≫ pullback.snd _ _ ≫ (Spec.map _ ≫ _)
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
  have eqLeft :
      (CommRingCat.ofHom (Away.map L.forms s)) ≫
          CommRingCat.ofHom (awayMap (grading k N) (L.forms.2 ht) h) =
        CommRingCat.ofHom (awayMap (grading k n) ht (rfl : s*t = s*t)) ≫
          CommRingCat.ofHom (Away.map L.forms (s*t)) :=
    CommRingCat.hom_ext (map_awayMap L hs ht rfl).symm
  have eqRight :
      (CommRingCat.ofHom (Away.map L.forms t)) ≫
          CommRingCat.ofHom (awayMap (grading k N) (L.forms.2 hs) (h.trans (mul_comm _ _))) =
        CommRingCat.ofHom (awayMap (grading k n) hs (mul_comm s t)) ≫
          CommRingCat.ofHom (Away.map L.forms (s*t)) :=
    CommRingCat.hom_ext (map_awayMap L ht hs (mul_comm s t)).symm
  rw [← Category.assoc, ← Spec.map_comp, eqLeft, Spec.map_comp, Category.assoc,
      Proj.SpecMap_awayMap_awayι, ← Category.assoc, ← Spec.map_comp, eqRight, Spec.map_comp,
      Category.assoc, Proj.SpecMap_awayMap_awayι]

set_option backward.isDefEq.respectTransparency false in
private lemma projectionCoverOverlap {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j l : Fin (n + 1)) :
    pullback.fst (liftedChart L j) (liftedChart L l) ≫ chartProjection L j =
      pullback.snd (liftedChart L j) (liftedChart L l) ≫ chartProjection L l := by
  let m : pullback (liftedChart L j) (liftedChart L l) ⟶
      pullback (sourceChartι L j) (sourceChartι L l) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
      rw [← liftedChart_fac, ← liftedChart_fac, ← Category.assoc, ← Category.assoc,
        pullback.condition])
  simpa only [m, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
    congrArg (m ≫ ·) (projectionChartOverlap L j l)

/-- The morphism from the complement of the centre, characterized by the
degree-zero localization maps on its standard source charts. -/
def linearProjection {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n) :
    L.domain.toScheme ⟶ P k n :=
  (projectionCover L).glueMorphisms (chartProjection L) (projectionCoverOverlap L)

/-- A linear projection has precisely the prescribed chart maps. -/
theorem linearProjection_isMap {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n) :
    L.IsMap (linearProjection L) := by
  intro j
  exact ⟨liftedChart L j, liftedChart_fac L j,
    (projectionCover L).ι_glueMorphisms _ _ j⟩

@[reassoc]
private theorem liftedChart_linearProjection {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j : Fin (n + 1)) :
    liftedChart L j ≫ linearProjection L = chartProjection L j :=
  (projectionCover L).ι_glueMorphisms _ _ j

private lemma map_localizationElem {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j l : Fin (n + 1)) :
    Away.map L.forms (coordinate k j) (Away.isLocalizationElem (chartPoint (k := k) j)
      (chartPoint (k := k) l)) =
    Away.isLocalizationElem (L.forms.2 (chartPoint (k := k) j)) (L.forms.2 (chartPoint (k := k) l)) := by
  simp only [Away.isLocalizationElem, Away.map_mk, map_pow]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of a target chart is the restriction of the source chart
defined by the corresponding linear form. -/
theorem linearProjection_preimage_chart {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j : Fin (n + 1)) :
    linearProjection L ⁻¹ᵁ Proj.basicOpen (grading k n) (coordinate k j) =
      L.domain.ι ⁻¹ᵁ Proj.basicOpen (grading k N) (L.forms (coordinate k j)) := by
  ext x
  obtain ⟨l, y, rfl⟩ := (projectionCover L).exists_eq x
  change Fin (n + 1) at l
  change (sourceChart L l : Type u) at y
  change y ∈ (liftedChart L l ≫ linearProjection L) ⁻¹ᵁ _ ↔
    y ∈ (liftedChart L l ≫ L.domain.ι) ⁻¹ᵁ _
  rw [liftedChart_linearProjection, liftedChart_fac]
  have hright : sourceChartι L l ⁻¹ᵁ Proj.basicOpen (grading k N) (L.forms (coordinate k j)) =
      PrimeSpectrum.basicOpen (Away.isLocalizationElem (L.forms.2 (chartPoint (k := k) l))
        (L.forms.2 (chartPoint (k := k) j))) :=
    Proj.awayι_preimage_basicOpen _ (L.forms.2 (chartPoint (k := k) l)) Nat.one_pos
      (L.forms.2 (chartPoint (k := k) j)) Nat.one_pos
  rw [hright]
  change y ∈ (Spec.map _ ≫ Proj.awayι _ _ _ _) ⁻¹ᵁ _ ↔ _
  rw [Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (chartPoint (k := k) l) Nat.one_pos
      (chartPoint (k := k) j) Nat.one_pos, SpecMap_preimage_basicOpen]
  change y ∈ PrimeSpectrum.basicOpen (Away.map L.forms _ _) ↔ _
  rw [map_localizationElem]

set_option backward.isDefEq.respectTransparency false in
private lemma liftedChart_opensRange {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j : Fin (n + 1))
    [IsOpenImmersion (liftedChart L j)] : (liftedChart L j).opensRange =
      L.domain.ι ⁻¹ᵁ Proj.basicOpen (grading k N) (L.forms (coordinate k j)) := by
  ext a
  change a ∈ (liftedChart L j).opensRange ↔ a ∈ L.domain.ι ⁻¹ᵁ _
  constructor
  · rintro ⟨b, rfl⟩
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, liftedChart_fac]
    exact (Proj.opensRange_awayι (grading k N) _ (L.forms.2 (chartPoint (k := k) j))
      Nat.one_pos) ▸ ⟨b, rfl⟩
  · intro ha
    have heq : (sourceChartι L j).opensRange =
        Proj.basicOpen (grading k N) (L.forms (coordinate k j)) :=
      Proj.opensRange_awayι _ _ _ _
    obtain ⟨b, hb⟩ : L.domain.ι a ∈ (sourceChartι L j).opensRange :=
      heq.symm ▸ (L.domain.ι.mem_preimage.mp ha)
    exact ⟨b, L.domain.ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, liftedChart_fac]
      exact hb)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem projectionChart_isPullback {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j : Fin (n + 1)) :
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map L.forms (coordinate k j))))
      (liftedChart L j) (Proj.awayι (grading k n) _ (chartPoint (k := k) j) Nat.one_pos)
      (linearProjection L) := by
  have : IsOpenImmersion (liftedChart L j) := (projectionCover L).map_prop j
  refine IsOpenImmersion.isPullback _ _ _ _ (liftedChart_linearProjection L j) ?_
  rw [liftedChart_opensRange, Proj.opensRange_awayι, linearProjection_preimage_chart]

set_option backward.isDefEq.respectTransparency false in
theorem linearProjection_affine {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) : IsAffineHom (linearProjection L) := by
  let U (j : Fin (n + 1)) := Proj.basicOpen (grading k n) (coordinate k j)
  have hU (j) : IsAffineOpen (U j) :=
    Proj.isAffineOpen_basicOpen _ _ (chartPoint (k := k) j) Nat.one_pos
  have hcover : iSup U = ⊤ := by
    rw [← ULift.down_surjective.iSup_comp U]
    exact LinearAlgebraicGroups.ProjectiveSpaces.coordinateOpenCover k _
  apply isAffineHom_of_forall_exists_isAffineOpen (f := linearProjection L)
  intro x
  have hmem : x ∈ iSup U := by rw [hcover]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hmem
  refine ⟨U j, hj, hU j, ?_⟩
  rw [linearProjection_preimage_chart]
  have : IsOpenImmersion (liftedChart L j) := (projectionCover L).map_prop j
  rw [← liftedChart_opensRange L j]
  exact isAffineOpen_opensRange (liftedChart L j)



set_option backward.isDefEq.respectTransparency false in
private lemma chartProjection_over {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j : Fin (n + 1)) :
    chartProjection L j ≫ (projectiveSpace k n).hom =
      sourceChartι L j ≫ (projectiveSpace k N).hom := by
  let s := coordinate k j
  let hs := chartPoint (k := k) j
  change (Spec.map (CommRingCat.ofHom (Away.map L.forms s)) ≫ Proj.awayι _ s hs _) ≫
    (Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (constants k _))) =
      Proj.awayι _ (L.forms s) (L.forms.2 hs) _ ≫
        (Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (constants k _)))
  simp only [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change Away.map L.forms s (fromZeroRingHom (grading k n) _ (constants k _ a)) =
    fromZeroRingHom (grading k N) _ (constants k _ a)
  change Away.map L.forms s (Away.mk (grading k n) hs 0 (MvPolynomial.C a)
    (MvPolynomial.isHomogeneous_C _ _)) =
    Away.mk (grading k N) (L.forms.2 hs) 0 (MvPolynomial.C a) (MvPolynomial.isHomogeneous_C _ _)
  simp only [Away.map_mk, L.map_C]

/-- The projection is a morphism over the ground field. -/
theorem linearProjection_over {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) :
    linearProjection L ≫ (projectiveSpace k n).hom =
      L.domain.ι ≫ (projectiveSpace k N).hom := by
  apply (projectionCover L).hom_ext
  intro j
  change Fin (n + 1) at j
  change liftedChart L j ≫ _ = liftedChart L j ≫ _
  rw [liftedChart_linearProjection_assoc, liftedChart_fac_assoc]
  exact chartProjection_over L j


/-- The chart formulas determine the morphism on the whole projection domain. -/
theorem linearProjection_unique {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (p : L.domain.toScheme ⟶ P k n) (h : L.IsMap p) :
    p = linearProjection L := by
  apply (projectionCover L).hom_ext
  intro j
  change Fin (n + 1) at j
  obtain ⟨e, he, hp⟩ := h j
  have hel : e = liftedChart L j :=
    (cancel_mono L.domain.ι).mp (he.trans (liftedChart_fac L j).symm)
  change liftedChart L j ≫ p = liftedChart L j ≫ linearProjection L
  exact (congrArg (· ≫ p) hel.symm).trans (hp.trans (liftedChart_linearProjection L j).symm)

/-- A closed projective embedding contained in the projection domain has an
actual finite flat projection to projective space of the same dimension. -/
theorem restrictedLinearProjection {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) {X : Scheme.{u}} [IsIntegral X]
    (i : X ⟶ P k N) [IsClosedImmersion i] [Smooth (i ≫ (projectiveSpace k N).hom)]
    (hX : topologicalKrullDim X = (n : WithBot ℕ∞))
    (h : Set.range i ⊆ (L.domain : Set (P k N))) :
    ∃ (j : X ⟶ L.domain.toScheme), j ≫ L.domain.ι = i ∧
      IsClosedImmersion j ∧ IsFinite (j ≫ linearProjection L) ∧ Flat (j ≫ linearProjection L) ∧
      Function.Surjective (j ≫ linearProjection L) := by
  let hr : Set.range i ⊆ Set.range L.domain.ι := by simpa using h
  let j := IsOpenImmersion.lift L.domain.ι i hr
  have hj : j ≫ L.domain.ι = i := IsOpenImmersion.lift_fac ..
  have : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (IsOpenImmersion.isPullback_lift_id i L.domain.ι hr).flip inferInstance
  let π := j ≫ linearProjection L
  let p := (projectiveSpace k n).hom
  let q := (projectiveSpace k N).hom
  have he : π ≫ p = i ≫ q := by
    change (j ≫ _) ≫ p = i ≫ q
    rw [Category.assoc, linearProjection_over, ← Category.assoc, hj]
  have : IsProper p := projectiveStructureProper k n
  have : IsProper q := projectiveStructureProper k N
  have : IsProper (π ≫ p) := he.symm ▸ (inferInstance : IsProper (i ≫ q))
  have : IsAffineHom (linearProjection L) := linearProjection_affine L
  have : IsAffineHom π := inferInstanceAs (IsAffineHom (j ≫ linearProjection L))
  have hf : IsFinite π := finiteOfAffineOverField p π
  have : IsIntegral (P k n) := projectiveIntegral k n
  have : Smooth p := projectiveStructureSmooth k n
  have : Smooth (π ≫ p) := he.symm ▸ (inferInstance : Smooth (i ≫ q))
  have hd := hX.trans (projectiveDimension k n).symm
  exact ⟨j, hj, inferInstance, hf, flatOfFiniteSmooth p π hd,
    surjectiveOfFiniteSameDimension p π hd⟩

open private closedModuleStalkQuotient from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Two flat maps to the target give Tor independence with the ambient inverse
image of a closed subscheme of the target. This is the local calculation on
the domain of the projection. -/
theorem torVanishesOfFlatInverseImage {P X Y C W : Scheme.{u}}
    (p : P ⟶ Y) [Flat p] (i : X ⟶ P) [IsClosedImmersion i] [Flat (i ≫ p)]
    (c : C ⟶ P) [IsClosedImmersion c] (w : W ⟶ Y) [IsClosedImmersion w]
    {g : C ⟶ W} (hc : IsPullback c g p w)
    (v : C) (x : X) (h : c v = i x) (m : ℕ) (hm : 0 < m) :
    Subsingleton (stalkTor (closedModule c) (closedModule i) (c v) m) := by
  let R := Y.presheaf.stalk (p (c v))
  let S := P.presheaf.stalk (c v)
  let B := X.presheaf.stalk x
  let f : R →+* S := (p.stalkMap (c v)).hom
  let ψ : S →+* B := ((P.presheaf.stalkCongr (.of_eq h)).hom ≫ i.stalkMap x).hom
  let : Algebra R S := f.toAlgebra
  let : Algebra S B := ψ.toAlgebra
  let : Algebra R B := (ψ.comp f).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (Flat.stalkMap p (c v))
  have hcomp : ψ.comp f = (((Y.presheaf.stalkCongr (.of_eq (congrArg p h))).hom) ≫
      (i ≫ p).stalkMap x).hom := by
    change ((p.stalkMap (c v)) ≫ (P.presheaf.stalkCongr (.of_eq h)).hom ≫ i.stalkMap x).hom = _
    rw [← Category.assoc, p.stalkMap_congr_point _ _ h, Category.assoc, Scheme.Hom.stalkMap_comp]
  have hB : Module.Flat R B := by
    apply RingHom.flat_algebraMap_iff.mp
    change RingHom.Flat (ψ.comp f)
    rw [hcomp]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _))
      (Flat.stalkMap (i ≫ p) x)
  let M := stalkModule (closedModule c) (c v)
  let N := stalkModule (closedModule i) (c v)
  let : Module R N := Module.compHom N f
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  obtain ⟨eN⟩ := closedModuleStalkQuotient i x (c v) h
  have hψ : Function.Surjective ψ :=
    (i.stalkMap_surjective x).comp (ConcreteCategory.bijective_of_isIso _).surjective
  let bIso : (S ⧸ RingHom.ker ψ) ≃ₐ[S] B :=
    AlgEquiv.ofRingEquiv (f := RingHom.quotientKerEquivOfSurjective hψ) (fun _ => rfl)
  have : Module.Flat R N :=
    Module.Flat.of_linearEquiv ((eN.trans bIso.toLinearEquiv).restrictScalars R)
  let η := congrArg (fun a : C ⟶ Y => a v) hc.w
  let J : Ideal R := RingHom.ker ((Y.presheaf.stalkCongr (.of_eq η)).hom ≫ w.stalkMap (g v)).hom
  have hcKer : RingHom.ker (c.stalkMap v).hom = J.map f :=
    SchemeFoundations.ProperIntersectionTorCycle.ker_stalkMap_of_isPullback hc v η
  obtain ⟨eC⟩ := closedModuleStalkQuotientAt c v
  let eQ : (S ⧸ J.map f) ≃ₗ[S] (S ⧸ RingHom.ker (c.stalkMap v).hom) :=
    Submodule.quotEquivOfEq _ _ hcKer.symm
  let eM : S ⊗[R] (R ⧸ J) ≃ₗ[S] M :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J).symm.toLinearEquiv ≪≫ₗ
      eQ ≪≫ₗ eC.symm
  exact torVanishesOfMixedFlatBaseChange (ModuleCat.of R (R ⧸ J)) M N eM m hm

set_option backward.isDefEq.respectTransparency false in
/-- The factorization through the scheme-theoretic image is schematically
dominant for a quasi-compact morphism. -/
theorem toImage_schematicallyDominant {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  let V (U : Y.affineOpens) : f.image.affineOpens :=
    ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩
  have hcover : ⨆ U, (V U).1 = ⊤ := f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V hcover fun U => ?_
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
    ← RingHom.injective_iff_ker_eq_bot]
  exact f.toImage_app_injective U

/-- The scheme-theoretic image of an integral scheme under a quasi-compact
morphism is integral and has support equal to the closure of the image. -/
theorem integralImage {X Y : Scheme.{u}} [IsIntegral X] (f : X ⟶ Y) [QuasiCompact f] :
    IsIntegral f.image ∧ Set.range f.imageι = closure (Set.range f) := by
  have : IsSchemeTheoreticallyDominant f.toImage := toImage_schematicallyDominant f
  have : IsReduced f.image := IsSchemeTheoreticallyDominant.isReduced f.toImage
  have hi : IsIrreducible (Set.range f.toImage) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ X).image _ f.toImage.continuous.continuousOn
  have : IrreducibleSpace f.image :=
    (irreducibleSpace_def _).mpr (show IsIrreducible (Set.univ : Set f.image) from
      f.toImage.denseRange.closure_eq ▸ hi.closure)
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _, by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]⟩

/-- A finite map from an integral scheme has closed integral image and
the induced morphism to the image is finite and surjective. -/
theorem integralFiniteImage {X Y : Scheme.{u}} [IsIntegral X] (f : X ⟶ Y) [IsFinite f] :
    IsIntegral f.image ∧ Set.range f.imageι = Set.range f ∧
      IsFinite f.toImage ∧ Function.Surjective f.toImage := by
  obtain ⟨hW, hWrange⟩ := integralImage f
  have hf : IsFinite (f.toImage ≫ f.imageι) := by simpa only [Scheme.Hom.toImage_imageι]
  have hf' : IsFinite f.toImage := IsFinite.of_comp _ f.imageι
  exact ⟨hW, hWrange.trans f.isClosedMap.isClosed_range.closure_eq, hf', fun x => by
    have h := f.toImage.denseRange.closure_eq
    rw [f.toImage.isClosedMap.isClosed_range.closure_eq] at h
    change x ∈ Set.range f.toImage
    rw [h]
    exact Set.mem_univ x⟩

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic closure of a closed immersion into an open subscheme
restricts back to the given closed subscheme on that open. -/
theorem imageOfOpenClosed {U P F : Scheme.{u}}
    (j : U ⟶ P) [IsOpenImmersion j] (f : F ⟶ U) [IsClosedImmersion f]
    [QuasiCompact (f ≫ j)] :
    IsPullback (f ≫ j).toImage f (f ≫ j).imageι j := by
  let g := f ≫ j
  let c := g.imageι
  let a := pullback.fst c j
  let b := pullback.snd c j
  have hw : g.toImage ≫ c = f ≫ j := g.toImage_imageι
  let m := pullback.lift g.toImage f hw
  have hma : m ≫ a = g.toImage := pullback.lift_fst _ _ _
  have hmb : m ≫ b = f := pullback.lift_snd _ _ _
  have hbot : IsPullback a b c j := IsPullback.of_hasPullback _ _
  have hout : IsPullback (𝟙 F) (m ≫ b) (g.toImage ≫ c) j :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [hmb, Category.id_comp, hw]⟩
  have htop : IsPullback (𝟙 F) m g.toImage a :=
    hout.of_bot (by rw [Category.id_comp, hma]) hbot
  have : IsSchemeTheoreticallyDominant g.toImage := toImage_schematicallyDominant g
  have : Flat a := inferInstanceAs (Flat (pullback.fst c j))
  have : IsSchemeTheoreticallyDominant m := IsSchemeTheoreticallyDominant.of_isPullback htop
  have : IsClosedImmersion (m ≫ b) := hmb.symm ▸ (inferInstance : IsClosedImmersion f)
  have : IsClosedImmersion b := inferInstanceAs (IsClosedImmersion (pullback.snd c j))
  have : IsClosedImmersion m := IsClosedImmersion.of_comp_isClosedImmersion m b
  have : IsIso m := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr m.ker_eq_bot
  change IsPullback g.toImage f c j
  exact hbot.of_iso' (asIso m) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa using hma) (by simpa using hmb) (by simp) (by simp)

open private eq_of_generic_specializes pointDim_closedImmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

/-- Every component of a finite flat scheme over an integral variety has the
dimension of the base. -/
theorem pointDim_of_generic_finite_flat {k : Type u} [Field k] {F W : Scheme.{u}} [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : F ⟶ W) [IsFinite f] [Flat f]
    (x : F) (hx : x ∈ genericPoints F) :
    pointDim x = topologicalKrullDim W := by
  have hf : f x = genericPoint W := by
    obtain ⟨y, hy, hfy⟩ := Flat.generalizingMap f (genericPoint_specializes (f x))
    simpa only [eq_of_generic_specializes hx hy] using hfy
  obtain ⟨n, hn, _⟩ := pointDim_residue_trdeg p (f x)
  have hW : pointDim (f x) = topologicalKrullDim W := by
    change topologicalKrullDim (closure ({f x} : Set W)) = _
    rw [hf, (genericPoint_spec W).def]
    exact (Homeomorph.Set.univ W).isHomeomorph.topologicalKrullDim_eq _
  have hzero : pointDim (f.asFiber x) = ((0 : ℕ) : WithBot ℕ∞) := pointDim_fiber_eq_zero f x
  have h := pointDim_add_fiber p f x hn hzero
  rw [Nat.add_zero] at h
  exact h.trans (hn.symm.trans hW)

/-- A scheme-theoretic intersection finite over a variety of dimension d
has the required upper dimension bound in the ambient scheme. -/
theorem properInOfFiniteIntersection {k : Type u} [Field k] {P X C W : Scheme.{u}}
    (i : X ⟶ P) [IsClosedImmersion i] (c : C ⟶ P) [IsClosedImmersion c]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : pullback i c ⟶ W) [IsFinite f] (d : ℕ)
    (hd : topologicalKrullDim W = (d : WithBot ℕ∞)) :
    ProperIn (IntersectionSupport i c) d := by
  rintro x ⟨z, _, rfl⟩
  have hx : z.1 ∈ Set.range (intersectionι i c) :=
    (Scheme.Pullback.range_fst_comp i c).symm ▸ z.2
  obtain ⟨u, hu⟩ := hx
  obtain ⟨r, hr, _⟩ := pointDim_residue_trdeg p (f u)
  have h := pointDim_add_fiber p f u hr
    (show pointDim (f.asFiber u) = ((0 : ℕ) : WithBot ℕ∞) from pointDim_fiber_eq_zero f u)
  have hu' : ChowCycleGroups.pointDim u = ChowCycleGroups.pointDim (f u) := by simpa only [Nat.add_zero, hr] using h
  rw [← hu]
  change ChowCycleGroups.pointDim ((intersectionι i c) u) ≤ dimBound d
  rw [pointDim_closedImmersion (intersectionι i c), hu', dimBound,
    ite_eq_left (Int.natCast_nonneg d), Int.toNat_natCast, ← hd]
  exact topologicalKrullDim_subspace_le _ _

private def variablesBasis (k ι : Type u) [Field k] :
    Module.Basis ι k (MvPolynomial.homogeneousSubmodule ι k 1) :=
  (Module.Basis.span (MvPolynomial.linearIndependent_X (R := k) (σ := ι))).map
    (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_one_eq_span_X (σ := ι) (R := k)).symm)

@[simp] private lemma variablesBasis_apply (k ι : Type u) [Field k] (j : ι) :
    ((variablesBasis k ι j : MvPolynomial.homogeneousSubmodule ι k 1) :
      MvPolynomial ι k) = MvPolynomial.X j := by
  simp [variablesBasis, Module.Basis.span_apply]

private abbrev formsInDegreeOne {k : Type u} [Field k] {N n : ℕ} (L : Projection (k := k) N n)
    (j : Fin (n + 1)) : grading k N 1 :=
  ⟨L.forms (coordinate k j), L.forms.2 (MvPolynomial.isHomogeneous_X _ _)⟩

private lemma formsInDegreeOne_independent {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) :
    LinearIndependent k (formsInDegreeOne L) :=
  L.linearIndependent.of_comp (grading k N 1).subtype

private lemma changeOfBasis_X {k I J H : Type u} [Field k] [AddCommGroup H] [Module k H]
    (b : Module.Basis I k H) (c : Module.Basis J k H) (i : I) :
    ((SymmetricAlgebra.equivMvPolynomial b).symm.trans
      (SymmetricAlgebra.equivMvPolynomial c)) (MvPolynomial.X i) =
      c.constr k MvPolynomial.X (b i) := by
  simp [SymmetricAlgebra.equivMvPolynomial]

private lemma basisConstruction_degree_one {k I H : Type u}
    [Field k] [AddCommGroup H] [Module k H] (b : Module.Basis I k H) (x : H) :
    b.constr k (MvPolynomial.X (R := k)) x ∈ MvPolynomial.homogeneousSubmodule I k 1 := by
  let V := MvPolynomial.homogeneousSubmodule I k 1
  let φ := b.constr k (fun i => (⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X k i⟩ : V))
  have hφ : V.subtype.comp φ = b.constr k MvPolynomial.X := by
    apply b.ext
    intro j
    simp [φ]
  rw [← hφ]
  exact (φ x).property

/-- Independent projection coordinates extend to polynomial coordinates,
with a homogeneous inverse change of variables. -/
theorem linearProjectionCoordinateBasis {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) :
    ∃ (J : Type u) (_ : Finite J)
      (e : MvPolynomial (Fin (n + 1) ⊕ J) k ≃ₐ[k] Coordinates k N),
      Nat.card J = N - n ∧
      (∀ j, e (MvPolynomial.X (Sum.inl j)) = L.forms (coordinate k j)) ∧
      (∀ m (x : MvPolynomial (Fin (n + 1) ⊕ J) k), x.IsHomogeneous m →
        (e x).IsHomogeneous m) ∧
      (∀ m (x : Coordinates k N), x.IsHomogeneous m → (e.symm x).IsHomogeneous m) := by
  classical
  let V := grading k N 1
  let I := ULift.{u} (Fin (N + 1))
  let b₀ := variablesBasis k I
  let h := formsInDegreeOne_independent L
  let J := ↥(Module.Basis.sumExtendIndex h)
  let b : Module.Basis (Fin (n + 1) ⊕ J) k V := Module.Basis.sumExtend h
  have : Module.Finite k V := Module.Finite.of_basis b₀
  have : Finite (Fin (n + 1) ⊕ J) := b.linearIndependent.finite
  have : Finite J := Finite.of_injective (Sum.inr : J → Fin (n + 1) ⊕ J) Sum.inr_injective
  let e := (SymmetricAlgebra.equivMvPolynomial b).symm.trans (SymmetricAlgebra.equivMvPolynomial b₀)
  have hb₀ : b₀.constr k MvPolynomial.X = V.subtype := by
    apply b₀.ext
    intro i
    rw [Module.Basis.constr_basis]
    exact (variablesBasis_apply k I i).symm
  have heX (j : Fin (n + 1) ⊕ J) : e (MvPolynomial.X j) = (b j : Coordinates k N) := by
    rw [show e (MvPolynomial.X j) = b₀.constr k MvPolynomial.X (b j) from changeOfBasis_X b b₀ j,
      hb₀]
    rfl
  have hinv (j : I) : (e.symm (MvPolynomial.X j)).IsHomogeneous 1 := by
    change ((SymmetricAlgebra.equivMvPolynomial b₀).symm.trans
      (SymmetricAlgebra.equivMvPolynomial b)) (MvPolynomial.X j) ∈
        MvPolynomial.homogeneousSubmodule (Fin (n + 1) ⊕ J) k 1
    rw [changeOfBasis_X]
    exact basisConstruction_degree_one b (b₀ j)
  have hcard : Nat.card (Fin (n + 1) ⊕ J) = Nat.card I :=
    (Module.finrank_eq_nat_card_basis b).symm.trans (Module.finrank_eq_nat_card_basis b₀)
  have hcard' : Nat.card J = N - n := by
    simp [Nat.card_sum, I] at hcard
    omega
  refine ⟨J, inferInstance, e, hcard', fun j => ?_, ?_, ?_⟩
  · rw [heX]
    change ((Module.Basis.sumExtend h (Sum.inl j) : V) : Coordinates k N) = _
    simp only [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
    rfl
  · intro m x hx
    have hmap : e.toAlgHom = MvPolynomial.aeval (fun j => e (MvPolynomial.X j)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    change (e.toAlgHom x).IsHomogeneous m
    rw [hmap]
    simpa only [one_mul] using hx.aeval (fun j => e (MvPolynomial.X j))
      (fun j => show (e (MvPolynomial.X j)).IsHomogeneous 1 from
        (heX j).symm ▸ (b j).property)
  · intro m x hx
    have hmap : e.symm.toAlgHom = MvPolynomial.aeval (fun j => e.symm (MvPolynomial.X j)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    change (e.symm.toAlgHom x).IsHomogeneous m
    rw [hmap]
    simpa only [one_mul] using hx.aeval (fun j => e.symm (MvPolynomial.X j)) hinv

private abbrev homogeneousGrading (k I : Type u) [Field k] :=
  MvPolynomial.homogeneousSubmodule I k

/-- A homogeneous change of variables preserves a homogeneous localization. -/
private def awayOfHomogeneousEquiv {k I J : Type u} [Field k]
    (e : MvPolynomial I k ≃ₐ[k] MvPolynomial J k)
    (he : ∀ m x, x ∈ homogeneousGrading k I m → e x ∈ homogeneousGrading k J m)
    (he' : ∀ m x, x ∈ homogeneousGrading k J m → e.symm x ∈ homogeneousGrading k I m)
    (s : MvPolynomial I k) (t : MvPolynomial J k) (hst : e s = t) :
    Away (homogeneousGrading k I) s ≃+* Away (homogeneousGrading k J) t := by
  let f : homogeneousGrading k I →+*ᵍ homogeneousGrading k J :=
    ⟨e.toRingHom, fun {m x} hx => he m x hx⟩
  let g : homogeneousGrading k J →+*ᵍ homogeneousGrading k I :=
    ⟨e.symm.toRingHom, fun {m x} hx => he' m x hx⟩
  have hgf : g.comp f = .id (homogeneousGrading k I) := by
    apply GradedRingHom.ext
    intro x
    exact e.symm_apply_apply x
  have hfg : f.comp g = .id (homogeneousGrading k J) := by
    apply GradedRingHom.ext
    intro x
    exact e.apply_symm_apply x
  have hst' : f s = t := hst
  have hs : g t = s := by
    rw [← hst']
    exact e.symm_apply_apply s
  let P := Submonoid.powers s
  let Q := Submonoid.powers t
  have hf : P ≤ Q.comap f := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by simp [hst']⟩
  have hg : Q ≤ P.comap g := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by simp [hs]⟩
  refine RingEquiv.ofBijective (HomogeneousLocalization.map f hf) ⟨?_, ?_⟩
  · intro a b hab
    have h := congrArg (HomogeneousLocalization.map g hg) hab
    have hcomp : (HomogeneousLocalization.map g hg).comp (HomogeneousLocalization.map f hf) =
        RingHom.id (HomogeneousLocalization (homogeneousGrading k I) P) := by
      rw [← HomogeneousLocalization.map_comp]
      simp [hgf]
    exact congrFun (congrArg DFunLike.coe hcomp).symm a |>.trans
      (h.trans (congrFun (congrArg DFunLike.coe hcomp) b))
  · intro y
    refine ⟨HomogeneousLocalization.map g hg y, ?_⟩
    change ((HomogeneousLocalization.map f hf).comp (HomogeneousLocalization.map g hg)) y = y
    rw [← HomogeneousLocalization.map_comp]
    simp [hfg]

/-- A finite surjective map of integral varieties preserves dimension. -/
theorem dimensionOfFiniteSurjective {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [IsFinite f] (hf : Function.Surjective f) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  let x := genericPoint X
  have hfx : IsGenericPoint (f x) (Set.univ : Set Y) := by
    simpa [Set.image_univ, hf.range_eq] using (genericPoint_spec X).image f.continuous
  obtain ⟨n, hn, _⟩ := pointDim_residue_trdeg p (f x)
  have h := pointDim_add_fiber p f x hn (pointDim_fiber_eq_zero f x)
  change topologicalKrullDim (closure ({x} : Set X)) = _ at h
  change topologicalKrullDim (closure ({f x} : Set Y)) = _ at hn
  rw [(genericPoint_spec X).def, Nat.add_zero] at h
  rw [hfx.def] at hn
  exact ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).symm.trans
    (h.trans (hn.symm.trans ((Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq _)))

open LinearAlgebraicGroups.Specs.ProjectiveSpaces (chartRing coordinateRatio)

local notation "Grade" => LinearAlgebraicGroups.Specs.ProjectiveSpaces.grading

private def gradedInclusion (k I J : Type u) [Field k] :
    Grade k I →+*ᵍ Grade k (I ⊕ J) :=
  ⟨(MvPolynomial.rename Sum.inl).toRingHom,
    fun hx => MvPolynomial.IsHomogeneous.rename_isHomogeneous hx⟩

private lemma gradedInclusion_X (k I J : Type u) [Field k] (i : I) :
    gradedInclusion k I J (MvPolynomial.X i) = MvPolynomial.X (Sum.inl i) :=
  MvPolynomial.rename_X _ _

private def standardChartMap (k I J : Type u) [Field k] (i : I) :
    chartRing k I i →+* chartRing k (I ⊕ J) (Sum.inl i) :=
  HomogeneousLocalization.map (gradedInclusion k I J) (by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by simp [gradedInclusion_X]⟩)

private def chartIndices {I J : Type u} (i : I) :
    {a : I ⊕ J // a ≠ Sum.inl i} ≃ J ⊕ {a : I // a ≠ i} where
  toFun a := match a with
    | ⟨.inl j, h⟩ => .inr ⟨j, fun hji => h (congrArg Sum.inl hji)⟩
    | ⟨.inr j, _⟩ => .inl j
  invFun a := match a with
    | .inl j => ⟨.inr j, Sum.inr_ne_inl⟩
    | .inr j => ⟨.inl j.1, fun h => j.2 (Sum.inl_injective h)⟩
  left_inv := by
    rintro ⟨j | j, h⟩ <;> rfl
  right_inv := by
    rintro (j | j) <;> rfl

/-- On a chart whose distinguished variable is among the retained variables,
the standard projection adjoins the other variables freely. -/
private theorem standardProjectionChart {k I J : Type u} [Field k] [Finite I] [Finite J] (i : I) :
    ∃ es : chartRing k (I ⊕ J) (Sum.inl i) ≃+*
        MvPolynomial J (MvPolynomial {a : I // a ≠ i} k),
      ∃ et : chartRing k I i ≃+* MvPolynomial {a : I // a ≠ i} k,
      ∀ x, es (standardChartMap k I J i x) =
        MvPolynomial.C (et x) := by
  classical
  obtain ⟨s, hsC, hsX⟩ := polynomialChartCoordinates k (I ⊕ J) (Sum.inl i)
  obtain ⟨t, htC, htX⟩ := polynomialChartCoordinates k I i
  let r := (MvPolynomial.renameEquiv k (chartIndices (J := J) i)).trans
    (MvPolynomial.sumAlgEquiv k J {a : I // a ≠ i})
  refine ⟨s.symm.trans r.toRingEquiv, t.symm, fun x => ?_⟩
  change r (s.symm (standardChartMap k I J i x)) = MvPolynomial.C (t.symm x)
  obtain ⟨p, rfl⟩ := t.surjective x
  simp only [RingEquiv.symm_apply_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [htC]
    have hm : standardChartMap k I J i (HomogeneousLocalization.fromZeroRingHom (Grade k I) _ (constants k I a)) =
        HomogeneousLocalization.fromZeroRingHom (Grade k (I ⊕ J)) _ (constants k (I ⊕ J) a) := by
      change HomogeneousLocalization.map (gradedInclusion k I J) _
          (HomogeneousLocalization.mk ⟨0, constants k I a, 1, _⟩) =
        HomogeneousLocalization.mk ⟨0, constants k (I ⊕ J) a, 1, _⟩
      rw [HomogeneousLocalization.map_mk]
      congr 2
      · exact Subtype.ext (MvPolynomial.rename_C _ _)
      · exact Subtype.ext (map_one (gradedInclusion k I J))
    rw [hm, ← hsC, RingEquiv.symm_apply_apply]
    simp [r]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
  | mul_X x j hx =>
    simp only [map_mul, hx]
    congr 1
    rw [htX]
    let j' : {a : I ⊕ J // a ≠ Sum.inl i} :=
      ⟨Sum.inl j.1, fun h => j.2 (Sum.inl_injective h)⟩
    have hm : standardChartMap k I J i (coordinateRatio k I i j.1) = coordinateRatio k (I ⊕ J) (Sum.inl i) j'.1 := by
      simp [standardChartMap, coordinateRatio, HomogeneousLocalization.Away.mk,
        HomogeneousLocalization.map_mk, gradedInclusion_X, j']
    rw [hm, ← hsX j', RingEquiv.symm_apply_apply]
    simp [r, j', chartIndices]

/-- Each source chart of a linear projection is polynomial over its actual
target chart, with one variable for each complementary degree-one coordinate. -/
theorem linearProjectionChartPolynomial {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j : Fin (n + 1)) :
    ∃ (J : Type u) (_ : Finite J)
      (es : Away (grading k N) (L.forms (coordinate k j)) ≃+*
        MvPolynomial J (MvPolynomial {a : ULift.{u} (Fin (n + 1)) // a ≠ ULift.up j} k))
      (et : Away (grading k n) (coordinate k j) ≃+*
        MvPolynomial {a : ULift.{u} (Fin (n + 1)) // a ≠ ULift.up j} k),
      Nat.card J = N - n ∧
      ∀ x, es (Away.map L.forms (coordinate k j) x) = MvPolynomial.C (et x) := by
  classical
  obtain ⟨J, hJ, e, hcard, hX, he, he'⟩ := linearProjectionCoordinateBasis L
  let I := ULift.{u} (Fin (n + 1))
  let a : I := ULift.up j
  let r : I ⊕ J ≃ Fin (n + 1) ⊕ J := Equiv.sumCongr Equiv.ulift (Equiv.refl J)
  let E := (MvPolynomial.renameEquiv k r).trans e
  have hE (m : ℕ) (x : MvPolynomial (I ⊕ J) k) (hx : x.IsHomogeneous m) :
      (E x).IsHomogeneous m :=
    he m _ (MvPolynomial.IsHomogeneous.rename_isHomogeneous hx)
  have hE' (m : ℕ) (x : Coordinates k N) (hx : x.IsHomogeneous m) : (E.symm x).IsHomogeneous m :=
    MvPolynomial.IsHomogeneous.rename_isHomogeneous (he' m x hx)
  have hE_X (i : I) : E (MvPolynomial.X (Sum.inl i)) = L.forms (MvPolynomial.X i) := by
    change e (MvPolynomial.rename r (MvPolynomial.X (Sum.inl i))) = _
    rw [MvPolynomial.rename_X]
    exact hX i.down
  let Egr : MvPolynomial.homogeneousSubmodule (I ⊕ J) k →+*ᵍ grading k N :=
    ⟨E.toRingHom, fun {m x} hx => hE m x hx⟩
  have hcomp : Egr.comp (gradedInclusion k I J) = L.forms := by
    apply GradedRingHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro c
      change E (MvPolynomial.rename Sum.inl (MvPolynomial.C c)) = L.forms (MvPolynomial.C c)
      rw [MvPolynomial.rename_C, L.map_C]
      exact E.commutes c
    · intro i
      change E (MvPolynomial.rename Sum.inl (MvPolynomial.X i)) = L.forms (MvPolynomial.X i)
      rw [MvPolynomial.rename_X]
      exact hE_X i
  let b := awayOfHomogeneousEquiv E hE hE' (MvPolynomial.X (Sum.inl a))
    (L.forms (coordinate k j)) (hE_X a)
  have hmap : b.toRingHom.comp (standardChartMap k I J a) =
      Away.map L.forms (coordinate k j) := by
    have hsub : Submonoid.powers (MvPolynomial.X (Sum.inl a)) ≤
        (Submonoid.powers (L.forms (coordinate k j))).comap Egr := by
      rintro _ ⟨m, rfl⟩
      exact ⟨m, by simp [show Egr (MvPolynomial.X (Sum.inl a)) = L.forms (coordinate k j) from
        hE_X a]⟩
    have hb : b.toRingHom = HomogeneousLocalization.map Egr hsub := rfl
    rw [hb]
    unfold standardChartMap
    rw [← HomogeneousLocalization.map_comp]
    simp only [hcomp, Away.map]
  obtain ⟨es, et, hs⟩ := standardProjectionChart (k := k) (J := J) a
  refine ⟨J, hJ, b.symm.trans es, et, hcard, fun x => ?_⟩
  have h := DFunLike.congr_fun hmap x
  change es (b.symm (Away.map L.forms (coordinate k j) x)) = _
  rw [← h]
  change es (b.symm (b (standardChartMap k I J a x))) = _
  rw [RingEquiv.symm_apply_apply]
  exact hs x

private theorem projectionChart_flat {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j : Fin (n + 1)) :
    Flat (Spec.map (CommRingCat.ofHom (Away.map L.forms (coordinate k j)))) := by
  apply Flat.SpecMap_iff.mpr
  obtain ⟨J, _, es, et, _, h⟩ := linearProjectionChartPolynomial L j
  let R := MvPolynomial {a : ULift.{u} (Fin (n + 1)) // a ≠ ULift.up j} k
  have hC : (MvPolynomial.C : R →+* MvPolynomial J R).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have heq : Away.map L.forms (coordinate k j) =
      es.symm.toRingHom.comp (MvPolynomial.C.comp et.toRingHom) := by
    apply RingHom.ext
    intro x
    apply es.injective
    change es (Away.map L.forms (coordinate k j) x) =
      es (es.symm (MvPolynomial.C (et x)))
    rw [es.apply_symm_apply]
    exact h x
  rw [heq]
  exact ((RingHom.Flat.of_bijective et.bijective).comp hC).comp
    (RingHom.Flat.of_bijective es.symm.bijective)

set_option backward.isDefEq.respectTransparency false in
private theorem projectionOfLocalChartProperty {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (Q : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget Q]
    (hQ : ∀ j : Fin (n + 1),
      Q (Spec.map (CommRingCat.ofHom (Away.map L.forms (coordinate k j))))) :
    Q (linearProjection L) := by
  let U (j : Fin (n + 1)) := Proj.basicOpen (grading k n) (coordinate k j)
  have hcover : iSup U = ⊤ := by
    rw [← ULift.down_surjective.iSup_comp U]
    exact coordinateOpenCover k _
  refine IsZariskiLocalAtTarget.of_iSup_eq_top U hcover fun j => ?_
  let v := Proj.awayι (grading k n) _ (chartPoint (k := k) j) Nat.one_pos
  let q := Spec.map (CommRingCat.ofHom (Away.map L.forms (coordinate k j)))
  have hv : v.opensRange = U j := Proj.opensRange_awayι _ _ _ _
  let e : Arrow.mk q ≅ Arrow.mk (pullback.snd (linearProjection L) v) :=
    Arrow.isoMk (projectionChart_isPullback L j).flip.isoPullback (Iso.refl _)
      (by simp [q, v])
  rw [← hv]
  exact (Q.arrow_mk_iso_iff ((morphismRestrictOpensRange (linearProjection L) v) ≪≫ e.symm)).mpr
    (hQ j)

/-- Linear projection on the complement of its centre is flat. -/
theorem linearProjection_flat {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) : Flat (linearProjection L) := by
  let : IsZariskiLocalAtTarget (@Flat.{u} : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat.{u})
  exact projectionOfLocalChartProperty L (@Flat.{u}) (projectionChart_flat L)

private def projectionChartAffineSpace {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (j : Fin (n + 1))
    (J : Type u)
    (es : Away (grading k N) (L.forms (coordinate k j)) ≃+*
      MvPolynomial J (MvPolynomial {a : ULift.{u} (Fin (n + 1)) // a ≠ ULift.up j} k))
    (et : Away (grading k n) (coordinate k j) ≃+*
      MvPolynomial {a : ULift.{u} (Fin (n + 1)) // a ≠ ULift.up j} k)
    (h : ∀ x, es (Away.map L.forms (coordinate k j) x) = MvPolynomial.C (et x)) :
    let R := CommRingCat.of (MvPolynomial {a : ULift.{u} (Fin (n + 1)) // a ≠ ULift.up j} k)
    Arrow.mk (𝔸(J; Spec R) ↘ Spec R) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom (Away.map L.forms (coordinate k j)))) := by
  intro R
  let m := AffineSpace.SpecIso J R
  let s := Scheme.Spec.mapIso es.toCommRingCatIso.op
  let t := Scheme.Spec.mapIso et.toCommRingCatIso.op
  refine Arrow.isoMk (m ≪≫ s) t ?_
  dsimp only [Iso.trans_hom]
  have heq : (CommRingCat.ofHom (Away.map L.forms (coordinate k j))) ≫
      CommRingCat.ofHom es.toRingHom = CommRingCat.ofHom et.toRingHom ≫
      CommRingCat.ofHom MvPolynomial.C :=
    CommRingCat.hom_ext (RingHom.ext h)
  rw [Category.assoc]
  change m.hom ≫ Spec.map (CommRingCat.ofHom es.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Away.map L.forms (coordinate k j))) =
    (𝔸(J; Spec R) ↘ Spec R) ≫ Spec.map (CommRingCat.ofHom et.toRingHom)
  rw [← Spec.map_comp, heq, Spec.map_comp]
  rw [← AffineSpace.SpecIso_inv_over (n := J) R]
  dsimp only [m]
  rw [← Category.assoc, Iso.hom_inv_id_assoc]

/-- The affine-chart descriptions make linear projection smooth. -/
theorem linearProjection_smooth {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) : Smooth (linearProjection L) := by
  let : IsZariskiLocalAtTarget (@Smooth.{u} : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Smooth.{u})
  refine projectionOfLocalChartProperty L (@Smooth.{u}) fun j => ?_
  apply (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).mpr
  obtain ⟨J, _, es, et, _, h⟩ := linearProjectionChartPolynomial L j
  let R := MvPolynomial {a : ULift.{u} (Fin (n + 1)) // a ≠ ULift.up j} k
  have hC : (MvPolynomial.C : R →+* MvPolynomial J R).Smooth :=
    RingHom.smooth_algebraMap.mpr inferInstance
  have heq : Away.map L.forms (coordinate k j) =
      es.symm.toRingHom.comp (MvPolynomial.C.comp et.toRingHom) := by
    apply RingHom.ext
    intro x
    apply es.injective
    change es (Away.map L.forms (coordinate k j) x) =
      es (es.symm (MvPolynomial.C (et x)))
    rw [es.apply_symm_apply]
    exact h x
  change (Away.map L.forms (coordinate k j)).Smooth
  rw [heq]
  exact ((RingHom.Smooth.of_bijective et.bijective).comp hC).comp
    (RingHom.Smooth.of_bijective es.symm.bijective)

/-- The inverse image of a geometric point of the target is integral. -/
theorem linearProjection_geometricallyIntegral {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) : GeometricallyIntegral (linearProjection L) := by
  let : ObjectProperty.IsClosedUnderIsomorphisms (IsIntegral : Scheme.{u} → Prop) :=
    ⟨fun e h => @IsIntegral.of_isIso _ _ h e.hom inferInstance⟩
  let Q : MorphismProperty Scheme.{u} := geometrically IsIntegral
  let : IsZariskiLocalAtTarget Q := by unfold Q; infer_instance
  rw [geometricallyIntegral_iff]
  refine projectionOfLocalChartProperty L Q fun j => ?_
  obtain ⟨J, hJ, es, et, _, h⟩ := linearProjectionChartPolynomial L j
  apply (Q.arrow_mk_iso_iff (projectionChartAffineSpace L j J es et h)).mp
  exact GeometricallyIntegral.geometrically_isIntegral

/-- An integral locally Noetherian base has integral inverse image under the
linear projection on its domain. -/
theorem linearProjection_integralInverseImage {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    (w : W ⟶ P k n) : IsIntegral (Limits.pullback (linearProjection L) w) := by
  let := linearProjection_smooth L
  let := linearProjection_geometricallyIntegral L
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Every field-valued fibre of linear projection is an affine space of the
complementary dimension. -/
theorem linearProjectionFieldFiber {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) {K : Type u} [Field K] (v : Spec (.of K) ⟶ P k n) :
    ∃ (J : Type u) (_ : Finite J),
      Nat.card J = N - n ∧ Nonempty (pullback (linearProjection L) v ≅ 𝔸(J; Spec (.of K))) := by
  let U (j : Fin (n + 1)) := Proj.basicOpen (grading k n) (coordinate k j)
  have hcover : iSup U = ⊤ := by
    rw [← ULift.down_surjective.iSup_comp U]
    exact LinearAlgebraicGroups.ProjectiveSpaces.coordinateOpenCover k _
  let x : Spec (CommRingCat.of K) := Nonempty.some inferInstance
  have hx : v x ∈ iSup U := by rw [hcover]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  let a := Proj.awayι (grading k n) _ (chartPoint (k := k) j) Nat.one_pos
  have ha : a.opensRange = U j := Proj.opensRange_awayι _ _ _ _
  have hsub : Set.range v ⊆ Set.range a := by
    rintro _ ⟨z, rfl⟩
    change v z ∈ a.opensRange
    rw [ha, Subsingleton.elim z x]
    exact hj
  let b := IsOpenImmersion.lift a v hsub
  have hb : b ≫ a = v := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨J, hJ, es, et, hcard, h⟩ := linearProjectionChartPolynomial L j
  let e := projectionChartAffineSpace L j J es et h
  let e₁ := Arrow.leftFunc.mapIso e
  let e₂ := Arrow.rightFunc.mapIso e
  let b' := b ≫ e₂.inv
  have hsq : IsPullback (AffineSpace.map J b' ≫ e₁.hom)
      (𝔸(J; Spec (.of K)) ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (Away.map L.forms (coordinate k j)))) b := by
    refine (AffineSpace.isPullback_map (n := J) b').of_iso
      (Iso.refl _) e₁ (Iso.refl _) e₂ (by simp) (by simp) (Arrow.w e.hom).symm ?_
    change (b ≫ e₂.inv) ≫ e₂.hom = (𝟙 _) ≫ b
    simp [Category.assoc]
  have hp := hsq.paste_horiz (projectionChart_isPullback L j).flip
  rw [hb] at hp
  exact ⟨J, hJ, hcard, ⟨hp.isoPullback.symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse image of an integral d-dimensional variety has the
dimension of that variety plus the affine fibre dimension. -/
theorem linearProjection_inverseImageDimension
    {k : Type u} [Field k] {N n d : ℕ} (L : Projection (k := k) N n)
    {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] (w : W ⟶ P k n)
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hd : topologicalKrullDim W = (d : WithBot ℕ∞)) :
    topologicalKrullDim ↥(pullback (linearProjection L) w) =
      ((d + (N - n) : ℕ) : WithBot ℕ∞) := by
  let F := pullback (linearProjection L) w
  let f : F ⟶ W := pullback.snd (linearProjection L) w
  let := linearProjection_smooth L
  let := linearProjection_geometricallyIntegral L
  let := linearProjection_affine L
  have : IsIntegral F := linearProjection_integralInverseImage L w
  let x := genericPoint F
  have hfx : IsGenericPoint (f x) (Set.univ : Set W) := by
    simpa [Set.image_univ, Set.range_eq_univ.mpr f.surjective] using
      (genericPoint_spec F).image f.continuous
  have hdfx : pointDim (f x) = (d : WithBot ℕ∞) := by
    change topologicalKrullDim (closure ({f x} : Set W)) = _
    rw [hfx.def, ← hd]
    exact (Homeomorph.Set.univ W).isHomeomorph.topologicalKrullDim_eq _
  let g := W.fromSpecResidueField (f x)
  obtain ⟨J, hJ, hcard, ⟨iso⟩⟩ := linearProjectionFieldFiber L (g ≫ w)
  let a := (pullbackLeftPullbackSndIso (linearProjection L) w g) ≪≫ iso ≪≫
    AffineSpace.SpecIso J (CommRingCat.of (W.residueField (f x)))
  have hl : topologicalKrullDim (f.fiber (f x)) = ((N - n : ℕ) : WithBot ℕ∞) := by
    change topologicalKrullDim ↥(pullback f g) = _
    rw [a.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial J (W.residueField (f x)))) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, hcard]
  have hgeneric : IsGenericPoint (f.asFiber x) (Set.univ : Set (f.fiber (f x))) := by
    rw [isGenericPoint_iff_specializes]
    intro y
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    apply (f.fiberι (f x)).isEmbedding.isInducing.specializes_iff.mp
    rw [Scheme.Hom.fiberι_asFiber]
    exact genericPoint_specializes _
  have hdimFiber : pointDim (f.asFiber x) = ((N - n : ℕ) : WithBot ℕ∞) := by
    change topologicalKrullDim (closure ({f.asFiber x} : Set (f.fiber (f x)))) = _
    rw [hgeneric.def, ← hl]
    exact (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq _
  have h := pointDim_add_fiber p f x hdfx hdimFiber
  change topologicalKrullDim (closure ({x} : Set F)) = _ at h
  rw [(genericPoint_spec F).def] at h
  exact ((Homeomorph.Set.univ F).isHomeomorph.topologicalKrullDim_eq _).symm.trans h

set_option backward.isDefEq.respectTransparency false in
/-- The projective closure of the inverse image is an integral cone and
restricts to the same closed inverse image on the projection domain. -/
theorem linearProjectionConeClosure
    {k : Type u} [Field k] {N n d : ℕ} (L : Projection (k := k) N n)
    {W : Scheme.{u}} [IsIntegral W] (w : W ⟶ P k n) [IsClosedImmersion w]
    (hd : topologicalKrullDim W = (d : WithBot ℕ∞)) :
    let _F := pullback (linearProjection L) w
    let f := pullback.fst (linearProjection L) w
    let g := f ≫ L.domain.ι
    IsIntegral g.image ∧
      topologicalKrullDim g.image = ((d + (N - n) : ℕ) : WithBot ℕ∞) ∧
      Set.range g.imageι = closure (L.domain.ι '' ((linearProjection L) ⁻¹' Set.range w)) ∧
      IsPullback g.toImage f g.imageι L.domain.ι := by
  intro F f g
  let := projNoetherian k N
  let := projNoetherian k n
  let := embeddingNoetherian w
  have hg : IsImmersion g := by dsimp [g, f]; infer_instance
  have : NoetherianSpace F := hg.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact g := inferInstance
  have : IsIntegral F := linearProjection_integralInverseImage L w
  obtain ⟨hi, hr⟩ := integralImage g
  have : IsIntegral g.image := hi
  let p := (projectiveSpace k n).hom
  have := projectiveStructureProper k n
  have := projectiveStructureProper k N
  have hfd := linearProjection_inverseImageDimension L w (w ≫ p) hd
  have he : IsOpenImmersion g.toImage := inferInstance
  let U := g.toImage.opensRange
  have : Nonempty U := ⟨⟨g.toImage (genericPoint F), ⟨_, rfl⟩⟩⟩
  have e : F ≅ U := IsOpenImmersion.isoOfRangeEq g.toImage U.ι (by
    change g.toImage.opensRange.1 = U.ι.opensRange.1
    rw [Scheme.Opens.opensRange_ι])
  have hdim : topologicalKrullDim g.image = topologicalKrullDim F := by
    rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    symm
    exact IntegralSchemeDimension.open_dimension k g.image
      (g.imageι ≫ (projectiveSpace k N).hom) U
  refine ⟨hi, hdim.trans hfd, ?_, imageOfOpenClosed L.domain.ι f⟩
  rw [hr]
  change closure (Set.range (L.domain.ι ∘ f)) = _
  rw [Set.range_comp, Scheme.Pullback.range_fst]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The Tor calculation on the projection domain transported to the original
ambient stalk. The two open-immersion stalk maps are ring isomorphisms. -/
theorem ambientTorOfFlatInverseImage {U P X Y D C W : Scheme.{u}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : U ⟶ Y) [Flat p]
    (i : X ⟶ U) [IsClosedImmersion (i ≫ j)] [Flat (i ≫ p)]
    (c : C ⟶ P) [IsClosedImmersion c] (a : D ⟶ C) [IsOpenImmersion a]
    (c' : D ⟶ U) (w : W ⟶ Y) [IsClosedImmersion w] {g : D ⟶ W}
    (hc : IsPullback c' g p w) (ha : c' ≫ j = a ≫ c)
    (v : D) (x : X) (h : c' v = i x) (m : ℕ) (hm : 0 < m) :
    Subsingleton (stalkTor (closedModule c) (closedModule (i ≫ j)) (j (c' v)) m) := by
  let u := c' v
  let y := j u
  let R := Y.presheaf.stalk (p u)
  let S := P.presheaf.stalk y
  let S' := U.presheaf.stalk u
  let B := X.presheaf.stalk x
  let e : S ≅ S' := asIso (j.stalkMap u)
  let f' : R →+* S' := (p.stalkMap u).hom
  let f : R →+* S := e.inv.hom.comp f'
  let hX : y = (i ≫ j) x := congrArg j h
  let ψ : S →+* B := ((P.presheaf.stalkCongr (.of_eq hX)).hom ≫ (i ≫ j).stalkMap x).hom
  let : Algebra R S := f.toAlgebra
  let : Algebra S B := ψ.toAlgebra
  let : Algebra R B := (ψ.comp f).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp
    ((Flat.stalkMap p u).comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)))
  have hreorder : (P.presheaf.stalkCongr (.of_eq hX)).hom ≫ j.stalkMap (i x) =
      j.stalkMap u ≫ (U.presheaf.stalkCongr (.of_eq h)).hom :=
    (j.stalkMap_congr_point u (i x) h).symm
  have hcomp : ψ.comp f = (((Y.presheaf.stalkCongr (.of_eq (congrArg p h))).hom) ≫
      (i ≫ p).stalkMap x).hom := by
    change (p.stalkMap u ≫ e.inv ≫ (P.presheaf.stalkCongr (.of_eq hX)).hom ≫
      (i ≫ j).stalkMap x).hom = _
    rw [Scheme.Hom.stalkMap_comp, ← Category.assoc
      (P.presheaf.stalkCongr (.of_eq hX)).hom, hreorder]
    change (p.stalkMap u ≫ e.inv ≫ (e.hom ≫ _) ≫ _).hom = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (p.stalkMap u),
      p.stalkMap_congr_point u (i x) h, Category.assoc, Scheme.Hom.stalkMap_comp]
  have hB : Module.Flat R B := by
    apply RingHom.flat_algebraMap_iff.mp
    change RingHom.Flat (ψ.comp f)
    rw [hcomp]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _))
      (Flat.stalkMap (i ≫ p) x)
  let M := stalkModule (closedModule c) y
  let N := stalkModule (closedModule (i ≫ j)) y
  let : Module R N := Module.compHom N f
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  obtain ⟨eN⟩ := closedModuleStalkQuotient (i ≫ j) x y hX
  have hψ : Function.Surjective ψ :=
    ((i ≫ j).stalkMap_surjective x).comp (ConcreteCategory.bijective_of_isIso _).surjective
  let bIso : (S ⧸ RingHom.ker ψ) ≃ₐ[S] B :=
    AlgEquiv.ofRingEquiv (f := RingHom.quotientKerEquivOfSurjective hψ) (fun _ => rfl)
  have : Module.Flat R N :=
    Module.Flat.of_linearEquiv ((eN.trans bIso.toLinearEquiv).restrictScalars R)
  let hC : y = c (a v) := congrArg (fun z : D ⟶ P => z v) ha
  let φ := ((P.presheaf.stalkCongr (.of_eq hC)).hom ≫ c.stalkMap (a v)).hom
  let η := congrArg (fun q : D ⟶ Y => q v) hc.w
  let J : Ideal R := RingHom.ker ((Y.presheaf.stalkCongr (.of_eq η)).hom ≫ w.stalkMap (g v)).hom
  have hcKer : RingHom.ker (c'.stalkMap v).hom = J.map f' :=
    SchemeFoundations.ProperIntersectionTorCycle.ker_stalkMap_of_isPullback hc v η
  have hCcomp : (c'.stalkMap v).hom.comp e.hom.hom = (a.stalkMap v).hom.comp φ := by
    change (j.stalkMap u ≫ c'.stalkMap v).hom =
      (((P.presheaf.stalkCongr (.of_eq hC)).hom ≫ c.stalkMap (a v)) ≫ a.stalkMap v).hom
    rw [← Scheme.Hom.stalkMap_comp, Category.assoc, ← Scheme.Hom.stalkMap_comp]
    exact congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_congr_hom _ _ ha v)
  have hker : RingHom.ker φ = J.map f := by
    have hker' := congrArg RingHom.ker hCcomp
    rw [RingHom.ker_comp_of_injective φ (ConcreteCategory.bijective_of_isIso (a.stalkMap v)).injective,
      ← RingHom.comap_ker, hcKer] at hker'
    calc
      RingHom.ker φ = (J.map f').comap e.hom.hom := hker'.symm
      _ = (((J.map f').comap e.hom.hom).map e.hom.hom).map e.inv.hom := by
        rw [Ideal.map_map]
        change (J.map f').comap e.hom.hom =
          ((J.map f').comap e.hom.hom).map (e.hom ≫ e.inv).hom
        rw [e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
      _ = (J.map f').map e.inv.hom := by
        rw [Ideal.map_comap_of_surjective e.hom.hom
          (ConcreteCategory.bijective_of_isIso e.hom).surjective]
      _ = J.map f := by rw [Ideal.map_map]
  obtain ⟨eC⟩ := closedModuleStalkQuotient c (a v) y hC
  let eQ : (S ⧸ J.map f) ≃ₗ[S] (S ⧸ RingHom.ker φ) :=
    Submodule.quotEquivOfEq _ _ hker.symm
  let eM : S ⊗[R] (R ⧸ J) ≃ₗ[S] M :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J).symm.toLinearEquiv ≪≫ₗ
      eQ ≪≫ₗ eC.symm
  exact torVanishesOfMixedFlatBaseChange (ModuleCat.of R (R ⧸ J)) M N eM m hm

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the cone to a subscheme in the projection domain gives
the actual base change of its image along the restricted projection. -/
theorem intersectionOfProjectionCone {U P Y X C W : Scheme.{u}}
    (i' : X ⟶ U) (j : U ⟶ P) (p : U ⟶ Y) (w : W ⟶ Y) (c : C ⟶ P)
    (a : pullback p w ⟶ C) (h : IsPullback a (pullback.fst p w) c j) :
    ∃ q : pullback (i' ≫ j) c ⟶ W,
      IsPullback (pullback.fst (i' ≫ j) c) q (i' ≫ p) w := by
  let f := pullback.fst p w
  let b := pullback.snd p w
  let g₁ := pullback.fst i' f
  let g₂ := pullback.snd i' f
  have ht : IsPullback g₂ g₁ f i' := (IsPullback.of_hasPullback i' f).flip
  have hC := (ht.paste_horiz h).flip
  have hW := (ht.paste_horiz (IsPullback.of_hasPullback p w).flip).flip
  let e := hC.isoPullback
  refine ⟨e.inv ≫ g₂ ≫ b, hW.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp [e]
  · simp [e, b]
  · simp
  · simp

open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (torSymmetryEquiv)

set_option backward.isDefEq.respectTransparency false in
/-- Off-centre flatness gives the ambient proper intersection cycle with
the scheme-theoretic cone. -/
theorem cycleIntersectionOfProjectionCone {k : Type u} [Field k]
    {U P Y X C W : Scheme.{u}} [IsNoetherian P]
    (i' : X ⟶ U) (j : U ⟶ P) [IsOpenImmersion j] [IsClosedImmersion (i' ≫ j)]
    (p : U ⟶ Y) [Flat p] [Flat (i' ≫ p)] [IsFinite (i' ≫ p)]
    (w : W ⟶ Y) [IsClosedImmersion w] (c : C ⟶ P) [IsClosedImmersion c]
    (a : pullback p w ⟶ C) (h : IsPullback a (pullback.fst p w) c j)
    (s : W ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (hd : topologicalKrullDim W = (d : WithBot ℕ∞)) :
    let i := i' ≫ j
    ProperIn (IntersectionSupport i c) d ∧
    intersectionCycle d c i = closedCycle d (intersectionι i c) ∧
    (∀ x ∈ IntersectionSupport i c, ∀ q : ℕ, 0 < q →
      Subsingleton (stalkTor (closedModule i) (closedModule c) x q)) := by
  intro i
  have hTor : ∀ x ∈ IntersectionSupport i c, ∀ q : ℕ, 0 < q →
      Subsingleton (stalkTor (closedModule c) (closedModule i) x q) := by
    rintro y ⟨⟨x, rfl⟩, hy⟩ q hq
    have hx : i' x ∈ Set.range (pullback.snd c j) := by
      rw [Scheme.Pullback.range_snd]
      exact hy
    obtain ⟨v, hv⟩ := hx
    let v' := h.isoPullback.inv v
    have hv' : pullback.fst p w v' = i' x := by
      change ((h.isoPullback.inv ≫ pullback.fst p w) v) = _
      rw [h.isoPullback_inv_snd]
      exact hv
    have hy' : j (pullback.fst p w v') = i x := congrArg j hv'
    rw [← hy']
    have : IsOpenImmersion a := MorphismProperty.of_isPullback h.flip
      (inferInstance : IsOpenImmersion j)
    exact ambientTorOfFlatInverseImage j p i' c a (pullback.fst p w) w
      (IsPullback.of_hasPullback p w) h.w.symm v' x hv' q hq
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := intersectionOfProjectionCone i' j p w c a h
    have : IsFinite r := MorphismProperty.of_isPullback hr (inferInstance : IsFinite (i' ≫ p))
    exact properInOfFiniteIntersection i c s r d hd
  · rw [SchemeFoundations.ProperIntersectionTorCycle.torIndependent d c i (fun x hx => ?_)]
    · have he : intersectionι c i = (pullbackSymmetry c i).hom ≫ intersectionι i c := by
        simp only [intersectionι, ← Category.assoc, pullbackSymmetry_hom_comp_fst]
        exact pullback.condition
      change moduleCycle d (closedModule (intersectionι c i)) = _
      rw [he]
      exact closedCycle_comp_iso d (pullbackSymmetry c i).hom (intersectionι i c)
    · obtain ⟨z, _, rfl⟩ := hx
      exact hTor z.1 ⟨z.2.2, z.2.1⟩
  · intro x hx q hq
    have := hTor x hx q hq
    exact (torSymmetryEquiv _ _ q).injective.subsingleton

set_option backward.isDefEq.respectTransparency false in
/-- For any projection finite and flat on the embedded variety, form the
actual image of Z and its integral cone with the proper intersection cycle. -/
theorem coneDataForLinearProjection {k : Type u} [Field k] {N n d : ℕ} (hn : n ≤ N)
    (L : Projection (k := k) N n) {X Z : Scheme.{u}} [IsIntegral Z]
    (i' : X ⟶ L.domain.toScheme) [IsClosedImmersion (i' ≫ L.domain.ι)]
    [IsFinite (i' ≫ linearProjection L)] [Flat (i' ≫ linearProjection L)]
    (z : Z ⟶ X) [IsClosedImmersion z] (hd : topologicalKrullDim Z = (d : WithBot ℕ∞)) :
    let i := i' ≫ L.domain.ι
    let π := i' ≫ linearProjection L
    let W := (z ≫ π).image
    let w := (z ≫ π).imageι
    ∃ (C : Scheme.{u}) (_ : IsIntegral C) (c : C ⟶ P k N) (_ : IsClosedImmersion c),
      topologicalKrullDim C = ((d + N - n : ℕ) : WithBot ℕ∞) ∧
      Set.range w = Set.range (z ≫ π) ∧
      Set.range c = closure (L.domain.ι '' (linearProjection L ⁻¹' Set.range w)) ∧
      (∃ f : pullback i c ⟶ W, IsPullback (pullback.fst i c) f π w) ∧
      ProperIn (IntersectionSupport i c) d ∧
      intersectionCycle d c i = closedCycle d (intersectionι i c) ∧
      (∀ x ∈ IntersectionSupport i c, ∀ q : ℕ, 0 < q →
        Subsingleton (stalkTor (closedModule i) (closedModule c) x q)) := by
  intro i π W w
  let := projNoetherian k N
  let := projNoetherian k n
  let := embeddingNoetherian w
  let p := linearProjection L
  let h := (projectiveSpace k n).hom
  let := projectiveStructureProper k n
  have : Flat p := linearProjection_flat L
  have : IsFinite (z ≫ π) := inferInstanceAs (IsFinite (z ≫ i' ≫ p))
  obtain ⟨hW, hWr, hfin, hsurj⟩ := integralFiniteImage (z ≫ π)
  have : IsIntegral W := hW
  have hdW : topologicalKrullDim W = (d : WithBot ℕ∞) :=
    (dimensionOfFiniteSurjective (w ≫ h) (z ≫ π).toImage hsurj).symm.trans hd
  let g := pullback.fst p w ≫ L.domain.ι
  obtain ⟨hc, hcd, hcr, hs⟩ := linearProjectionConeClosure L w hdW
  have ⟨hP, hcycl, hTor⟩ :=
    cycleIntersectionOfProjectionCone i' L.domain.ι p w g.imageι g.toImage hs (w ≫ h) d hdW
  refine ⟨g.image, hc, g.imageι, inferInstance, ?_, hWr, hcr, ?_, hP, hcycl, hTor⟩
  · have he : d + N - n = d + (N - n) := by omega
    rwa [he]
  · exact intersectionOfProjectionCone i' L.domain.ι p w g.imageι g.toImage hs

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The residual cone construction from the good-centre theorem. -/
theorem residualCone_conditional
    (good : Specs.SchemeFoundations.MovingProjectionGoodCentre.goodCentreType.{u}) :
    ResidualConeStatement.{u} := by
  intro k _ _ N n d hn hd X Z _ _ i _ _ z _ hX hZ ι _ T _ t _ tdim ht
  dsimp only
  have : IsNoetherian X := embeddingNoetherian i
  rcases eq_or_lt_of_le hn with heq | hn'
  · subst n
    obtain ⟨hp, hc, hz⟩ := residualConeSameDimension N d i z hX hZ
    refine ⟨Z, inferInstance, z ≫ i, inferInstance, 0, ?_, hp, hc, ?_, ?_, ?_, ?_⟩
    · have he : d + N - N = d := by omega
      rwa [he]
    · simpa only [add_zero] using hz
    · simp
    · simp
    · intro h
      exact (Nat.lt_irrefl _ h).elim
  · have := projectiveStructureProper k N
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (i ≫ (projectiveSpace k N).hom)
    have hnonempty : (Set.range z).Nonempty := ⟨z (genericPoint Z), ⟨_, rfl⟩⟩
    obtain ⟨S, hS, hsamples, hclosed⟩ := chooseSamplePoints z.isClosedEmbedding.isClosed_range
      hnonempty (fun j => Set.range (t j)) (fun j => (t j).isClosedEmbedding.isClosed_range)
    obtain ⟨L₀, i₀, hi₀, hgood⟩ := good k N n d hn' hd i z hX hZ t tdim ht S hclosed
    let L : Projection (k := k) N n := ⟨L₀.forms, L₀.map_C, L₀.linearIndependent⟩
    have hrange : Set.range i ⊆ (L.domain : Set (P k N)) := by
      rintro _ ⟨x, rfl⟩
      rw [← hi₀]
      exact (i₀ x).property
    obtain ⟨i', hi, hic, hf, hflat, hsurj⟩ := restrictedLinearProjection L i hX hrange
    have hi' : i₀ = i' := (cancel_mono L.domain.ι).mp (hi₀.trans hi.symm)
    subst i₀
    obtain ⟨hcol, huniq, hetale⟩ :=
      hgood (linearProjection L) (linearProjection_isMap L)
    let π := i' ≫ linearProjection L
    let w := (z ≫ π).imageι
    let p := (projectiveSpace k n).hom
    let := projNoetherian k n
    have := projectiveStructureProper k n
    have : IsClosedImmersion (i' ≫ L.domain.ι) := hi.symm ▸ (inferInstance : IsClosedImmersion i)
    obtain ⟨C, hC, c, hcc, hdim, hWr, hCr, ⟨g, hg⟩, hproper, hcycle, hTor⟩ :=
      coneDataForLinearProjection hn L i' z hZ
    have hdata x (hx : x ∈ S) :
        IsClosed ({x} : Set X) ∧ x ∈ Set.range z ∧
        (∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ π)) ∧
        ∀ s : Z, π (z s) = π x → z s = x :=
      ⟨(hclosed x hx).1, (hclosed x hx).2, hetale hf hflat x hx, huniq x hx⟩
    have hS' : S.Nonempty := by
      obtain ⟨x, hx, _⟩ := hS
      exact ⟨x, hx⟩
    obtain ⟨hW, _, _, _, _, _, r, hr, hrs⟩ :=
      MovingProjectionSampleMultiplicity.sampleMultiplicity.{u} k d p π z hZ S hS' hdata
        (pullback.fst (i' ≫ L.domain.ι) c) g hg
    have hpreimage : Set.range (pullback.fst (i' ≫ L.domain.ι) c) ⊆
        π ⁻¹' Set.range (z ≫ π) := by
      rintro _ ⟨a, rfl⟩
      rw [Set.mem_preimage, ← hWr]
      exact ⟨g a, congrArg (fun f : pullback (i' ≫ L.domain.ι) c ⟶ P k n => f a) hg.w.symm⟩
    subst i
    refine ⟨C, hC, c, hcc, r, hdim, hproper, hcycle, hr, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨hpos, hne, hsupport, hav⟩ := hrs y hy
      refine ⟨hpos, hne, fun j => ?_⟩
      apply projectionResidualDimensionBound π z (t j).isClosedEmbedding.isClosed_range
        _ (hsupport.trans hpreimage) (hcol j)
      intro D
      obtain ⟨x, hxD, hxS⟩ := hsamples j D
      exact ⟨x, hxD, hav x.1 hxS⟩
    · intro h
      exact (Nat.ne_of_gt hn' h).elim
    · intro _
      refine ⟨L, linearProjection L, i', (z ≫ π).image, w,
        linearProjection_isMap L, rfl, linearProjection_over L, hf, hflat, hsurj,
        hW, inferInstance, hWr, hCr, ⟨g, hg⟩, ?_, hcol, S, hS, hsamples, ?_⟩
      · intro x hx q hq
        obtain ⟨a, _, rfl⟩ := hx
        exact hTor a.1 a.2 q hq
      · intro x hx
        obtain ⟨hxc, hxz, hxe, hxuniq⟩ := hdata x hx
        exact ⟨hxc, hxz, hxe, hxuniq, fun y hy => (hrs y hy).2.2.2 x hx⟩

end

end SchemeFoundations.MovingProjectionResidualCycle

universe v8_closure_b6573c0c5afa939a_u0
theorem _root_.«SchemeFoundations».«MovingProjectionResidualCycle».«residualCone» : _root_.«Specs».«SchemeFoundations».«MovingProjectionResidualCycle».«ResidualConeStatement».{v8_closure_b6573c0c5afa939a_u0} :=
  @_root_.«SchemeFoundations».«MovingProjectionResidualCycle».«residualCone_conditional».{v8_closure_b6573c0c5afa939a_u0} (@_root_.«SchemeFoundations».«MovingProjectionGoodCentre».«goodCentre».{v8_closure_b6573c0c5afa939a_u0})
