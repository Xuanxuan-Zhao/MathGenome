import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.EtaleMorphisms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DimensionAtPointComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothJacobianCharts
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Smooth.FiberDimension
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeFoundations.EtaleMorphisms

universe u v

theorem etaleIffSmoothOfRelativeDimensionZero {X S : Scheme.{u}} (f : X ⟶ S) :
    Etale f ↔ SmoothOfRelativeDimension 0 f :=
  Etale.iff_smoothOfRelativeDimension_zero f

theorem etaleIffFlatFormallyUnramified {X S : Scheme.{u}} (f : X ⟶ S) :
    Etale f ↔ Flat f ∧ FormallyUnramified f ∧ LocallyOfFinitePresentation f :=
  Etale.iff_flat_and_formallyUnramified

open private squareZeroThickening_spec from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothJacobianCharts

theorem formallyUnramifiedIffSquareZeroUniqueness {X S : Scheme.{u}} (f : X ⟶ S)
    (_ : LocallyOfFinitePresentation f) :
    FormallyUnramified f ↔
      ∀ {T₀ T : Scheme.{u}} (i : T₀ ⟶ T), IsSquareZeroThickening i →
        ∀ a b : T ⟶ X, i ≫ a = i ≫ b → a ≫ f = b ≫ f → a = b := by
  constructor
  · intro hf T₀ T i hi a b hab hbase
    let : IsClosedImmersion i := hi.1
    exact FormallyUnramified.hom_ext i ⟨2, hi.2⟩ f hab hbase
  · intro h
    apply FormallyUnramified.of_hom_ext f
    intro R T q hq hsq a b hab hbase
    exact h (Spec.map q) (squareZeroThickening_spec q hq hsq) a b hab hbase

theorem standardSmoothChartDimension {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Nontrivial B] {n r d : ℕ}
    (P : Algebra.SubmersivePresentation A B (Fin n) (Fin r)) :
    Algebra.IsStandardSmoothOfRelativeDimension d A B ↔ d = n - r := by
  have hP : P.dimension = n - r := by simp [Algebra.Presentation.dimension]
  constructor
  · intro hd
    have h := (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      (R := A) (S := B) d).symm.trans P.rank_kaehlerDifferential
    rw [hP] at h
    exact_mod_cast h
  · intro h
    exact P.isStandardSmoothOfRelativeDimension (hP.trans h.symm)

theorem emptyStandardSmoothChart {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Subsingleton B] :
    Algebra.IsStandardSmoothOfRelativeDimension 0 A B :=
  inferInstance

private theorem dimensionAt_eq_zero_of_discrete {Z : Scheme.{u}} [DiscreteTopology Z] (x : Z) :
    Z.dimensionAt x = 0 := by
  unfold Scheme.dimensionAt
  apply le_antisymm
  · exact (iInf_le _ ⟨⊤, Opens.mem_top x⟩).trans (topologicalKrullDim_zero_of_discreteTopology _)
  · apply le_iInf
    intro U
    let y : U.val := ⟨x, U.property⟩
    exact Order.krullDim_nonneg_iff.mpr
      ⟨⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩⟩

private theorem discreteTopology_of_dimensionAt_eq_zero {k : Type u} [Field k]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (h : ∀ x : Z, Z.dimensionAt x = 0) : DiscreteTopology Z := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  obtain ⟨d, _, r, _, hd, _, _, hxV, hdim, _⟩ :=
    DimensionAtPointComponents.dimensionAtComponents g U hU ⟨x, hxU⟩
  let V := U.toScheme.basicOpen r
  have hdimV : topologicalKrullDim V.toScheme ≤ 0 := by
    change topologicalKrullDim ↥V ≤ 0
    rw [hdim, ← hd, h x]
  let j := V.ι ≫ U.ι
  have : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian (j ≫ g)
  have : IsLocallyArtinian V.toScheme := .of_topologicalKrullDim_le_zero hdimV
  let y : V.toScheme := ⟨⟨x, hxU⟩, hxV⟩
  have hy := j.isOpenEmbedding.isOpenMap _ (isOpen_discrete ({y} : Set V.toScheme))
  rw [Set.image_singleton] at hy
  exact hy

private theorem standardSmoothDimZero_of_quasiFinite {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsStandardSmooth A B]
    [Algebra.QuasiFinite A B] :
    Algebra.IsStandardSmoothOfRelativeDimension 0 A B := by
  classical
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact emptyStandardSmoothChart
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth A B).out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  let Q := P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm
  let q : PrimeSpectrum B := Classical.choice inferInstance
  let p := PrimeSpectrum.comap (algebraMap A B) q
  let z := PrimeSpectrum.preimageEquivFiber A B p ⟨q, rfl⟩
  have hminor : Specs.AdvCommAlg.Smooth.presentationStandardSmooth Q.toPresentation := by
    refine ⟨⟨Q.map, Q.map_inj⟩, ?_⟩
    convert Q.jacobian_isUnit using 1
    rw [Q.jacobian_eq_jacobiMatrix_det, RingHom.map_det]
    congr 1
    ext i j : 1
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Q.jacobiMatrix_apply]
    exact (Q.toPresentation.toGenerators.algebraMap_apply _).symm
  have hd := AdvCommAlg.Smooth.standard_smooth_fiber_dimension Q.toPresentation hminor z.nontrivial
  have hArt : IsArtinianRing (p.asIdeal.Fiber B) := .of_finite p.asIdeal.ResidueField _
  have hle : ringKrullDim (p.asIdeal.Fiber B) ≤ 0 := by
    simpa [Ring.KrullDimLE, Order.krullDimLE_iff, ringKrullDim] using
      (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mp hArt).2
  change ringKrullDim (p.asIdeal.Fiber B) = _ at hd
  rw [hd] at hle
  apply (standardSmoothChartDimension Q).mpr
  exact (Nat.eq_zero_of_le_zero (by exact_mod_cast hle)).symm

private theorem locallyQuasiFinite_of_etale {X S : Scheme.{u}} (f : X ⟶ S) [Etale f] :
    LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  let φ := (f.appLE U V e).hom
  have hEt := f.etale_appLE hU hV e
  let := φ.toAlgebra
  have : Algebra.Etale Γ(S, U) Γ(X, V) := hEt
  change Algebra.QuasiFinite Γ(S, U) Γ(X, V)
  infer_instance

theorem etaleIffSmoothZeroDimensionalFibers {X S : Scheme.{u}} (f : X ⟶ S) :
    Etale f ↔ Smooth f ∧ ∀ (s : S) (x : f.fiber s), (f.fiber s).dimensionAt x = 0 := by
  constructor
  · intro h
    have := locallyQuasiFinite_of_etale f
    exact ⟨inferInstance, fun _ x => dimensionAt_eq_zero_of_discrete x⟩
  · rintro ⟨hs, hdim⟩
    have hq : LocallyQuasiFinite f := by
      apply locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
      intro s
      have hft : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
        inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField s)))
      have : DiscreteTopology (f.fiber s) :=
        @discreteTopology_of_dimensionAt_eq_zero (S.residueField s) _ _
          (f.fiberToSpecResidueField s) hft (hdim s)
      exact isDiscrete_iff_discreteTopology.mpr (f.fiberHomeo s).discreteTopology
    apply (etaleIffSmoothOfRelativeDimensionZero f).mpr
    constructor
    intro x
    obtain ⟨U, hU, V, hV, hx, e, hstandard⟩ :=
      (Smooth.iff_forall_exists_isStandardSmooth f).mp hs x
    refine ⟨U, hU, V, hV, hx, e, ?_⟩
    have hqChart := hq.quasiFinite_appLE hU hV e
    let := (f.appLE U V e).hom.toAlgebra
    have : Algebra.QuasiFinite Γ(S, U) Γ(X, V) := hqChart
    have : Algebra.IsStandardSmooth Γ(S, U) Γ(X, V) := hstandard
    exact standardSmoothDimZero_of_quasiFinite

end SchemeFoundations.EtaleMorphisms
