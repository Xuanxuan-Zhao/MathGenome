import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DifferentialForms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CotangentBundles
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorAlgebra
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.ExteriorDerivative

/-! The ordinary exterior cotangent bundle and its regular sections. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo06.DifferentialForms

open SmoothManifolds (ModelKind scalarContDiffAt_iff)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.CovectorData SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
open SmoothManifolds.ExteriorDerivativeResults
open Specs.Geo06.DifferentialForms
open Specs.Geo06.SmoothBundleOperations (exteriorIndex exteriorModelCoordinates)
open Module Set Filter
open scoped Topology

universe u

def support : supportType.{u} := @supportValue
def scalarEquiv : scalarEquivType.{u} := @scalarEquivValue

theorem exists_formBundle : exists_formBundleType.{u} := by
  intro n a M _ S C k
  letI := (cotangentSpace C).topology
  exact Geo06.SmoothBundleOperations.exists_exterior (cotangentSpace C).bundle k

theorem exists_formBundles : exists_formBundlesType.{u} := by
  intro n a M _ S
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
  choose B hB using fun k => exists_formBundle C k
  exact ⟨C, B, hB⟩

theorem coefficient_expansion : coefficient_expansionType.{u} :=
  SmoothManifolds.ExteriorAlgebraResults.coefficient_expansion

theorem exteriorMap_coefficients : exteriorMap_coefficientsType := by
  classical
  intro m n k A x I
  let b := (Pi.basisFun ℝ (Fin m)).exteriorPower k
  let d := (Pi.basisFun ℝ (Fin n)).exteriorPower k
  change d.repr (exteriorPower.map k A x) I = _
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro J _
  change b.repr x J * d.repr (exteriorPower.map k A (b J)) I = _
  congr 1
  dsimp only [b, d]
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_repr, Pi.basisFun_apply]

theorem bundle_coordinates : bundle_coordinatesType.{u} := by
  intro n a M _ S C k B hB c hc ω p I
  letI := (cotangentSpace C).topology
  letI := B.space.topology
  have h := congrFun
    (SmoothManifolds.ExteriorAlgebraResults.coefficients_coordinates C B c hc ω p) I
  rw [hB] at h
  rw [h]
  let z := SmoothManifolds.Frames.sectionCoordinates B.space.bundle c.source ⟨c, hc⟩
    (fun q => ω q.val) p
  change z (exteriorIndex n k I) =
    ((Pi.basisFun ℝ (Fin n)).exteriorPower k).equivFun ((exteriorModelCoordinates n k).symm z) I
  have he (x : ⋀[ℝ]^k (Euclidean n)) :
      exteriorModelCoordinates n k x (exteriorIndex n k I) =
        ((Pi.basisFun ℝ (Fin n)).exteriorPower k).equivFun x I := by
    simp only [exteriorModelCoordinates, Basis.equivFun_apply, Basis.repr_reindex_apply,
      Equiv.symm_apply_apply]
  rw [← he, LinearEquiv.apply_symm_apply]

theorem smooth_iff_regular : smooth_iff_regularType.{u} :=
  SmoothManifolds.ExteriorDerivativeResults.smooth_coefficients

theorem continuous_iff_section : continuous_iff_sectionType.{u} :=
  continuous_field_section_iff

theorem wedge_smooth : wedge_smoothType.{u} :=
  SmoothManifolds.ExteriorAlgebraResults.wedge_smooth

theorem wedge_regular : wedge_regularType.{u} := by
  intro n a M _ S C r k l α β hα hβ c hc p
  obtain ⟨U, hU, hpU, F, hF, heF⟩ := hα c hc p
  obtain ⟨V, hV, hpV, G, hG, heG⟩ := hβ c hc p
  let W := SmoothManifolds.ExteriorDerivativeResults.CoefficientCalculus.coefficientWedge n k l
  refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, fun z => W (F z) (G z), ?_, ?_⟩
  · exact (W.contDiff.comp_contDiffOn (hF.mono inter_subset_left)).clm_apply
      (hG.mono inter_subset_right)
  · intro q hq
    change W (F (c q.val).val) (G (c q.val).val) =
      coefficients C (k+l) c hc (fieldWedge α β) q
    rw [heF q hq.1, heG q hq.2]
    exact (SmoothManifolds.ExteriorDerivativeResults.CoefficientCalculus.exterior_coefficients_wedge
      (coordinateCoframe C c hc q) (α q.val) (β q.val)).symm

private theorem exterior_basis_coordinates {V : Type u}
    [AddCommGroup V] [Module ℝ V] {n : ℕ} (b : Basis (Fin n) ℝ V) (k : ℕ)
    (x : ⋀[ℝ]^k V) :
    ((Pi.basisFun ℝ (Fin n)).exteriorPower k).equivFun
      (exteriorPower.map k b.equivFun.toLinearMap x) = (b.exteriorPower k).equivFun x := by
  calc
    _ = ((Pi.basisFun ℝ (Fin n)).exteriorPower k).equivFun
        (SmoothManifolds.BundleOperations.exteriorEquiv k b.equivFun x) := rfl
    _ = (((Pi.basisFun ℝ (Fin n)).exteriorPower k).map
        (SmoothManifolds.BundleOperations.exteriorEquiv k b.equivFun.symm)).equivFun x := by
      rw [Basis.map_equivFun, LinearEquiv.trans_apply]
      rfl
    _ = _ := by
      rw [← SmoothManifolds.ExteriorAlgebraResults.exteriorBasis_map]
      have hb : (Pi.basisFun ℝ (Fin n)).map b.equivFun.symm = b := by
        apply DFunLike.ext
        intro j
        simp [Basis.equivFun_symm_apply]
      rw [hb]

private theorem exterior_basis_change {n : ℕ} {V : Type u}
    [AddCommGroup V] [Module ℝ V] (b e : Basis (Fin n) ℝ V) (k : ℕ)
    (x : ⋀[ℝ]^k V) (I : Index n k) :
    (e.exteriorPower k).equivFun x I =
      minorTransport k (b.equivFun.symm.trans e.equivFun).toLinearMap
        ((b.exteriorPower k).equivFun x) I := by
  let A := (b.equivFun.symm.trans e.equivFun).toLinearMap
  have hA : A.comp b.equivFun.toLinearMap = e.equivFun.toLinearMap := by
    apply LinearMap.ext
    intro v
    change e.equivFun (b.equivFun.symm (b.equivFun v)) = e.equivFun v
    rw [LinearEquiv.symm_apply_apply]
  have hmap : exteriorPower.map k A (exteriorPower.map k b.equivFun.toLinearMap x) =
      exteriorPower.map k e.equivFun.toLinearMap x := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hA]
  have hm := exteriorMap_coefficients k A (exteriorPower.map k b.equivFun.toLinearMap x) I
  rw [hmap] at hm
  simpa only [← Basis.equivFun_apply, exterior_basis_coordinates] using hm

theorem change_coefficients : change_coefficientsType.{u} := by
  intro n a M _ S C k c d hc hd ω p hp hq I
  exact exterior_basis_change (coordinateCoframe C c hc ⟨p, hp⟩)
    (coordinateCoframe C d hd ⟨p, hq⟩) k (ω p) I

private theorem dual_exterior_basis_evaluate {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (t : Basis (Fin n) ℝ V) (k : ℕ) (x : Fiber V k) (I : Index n k) :
    (t.dualBasis.exteriorPower k).repr x I =
      evaluate V k x (fun j => t (Set.powersetCard.ofFinEmbEquiv.symm I j)) := by
  let v := fun j => t (Set.powersetCard.ofFinEmbEquiv.symm I j)
  let L := (t.dualBasis.exteriorPower k).coord I
  let R : Fiber V k →ₗ[ℝ] ℝ :=
    { toFun := fun y => evaluate V k y v
      map_add' := by intro x y; simp
      map_smul' := by intro r x; simp }
  change L x = R x
  suffices L = R by rw [this]
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro α
  change (t.dualBasis.exteriorPower k).repr (exteriorPower.ιMulti ℝ k α) I =
    evaluate V k (exteriorPower.ιMulti ℝ k α) v
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    SmoothManifolds.ExteriorAlgebraResults.determinant_normalization]
  simp only [Module.Basis.coord_apply, Module.Basis.dualBasis_repr, v]

theorem coefficients_evaluate : coefficients_evaluateType.{u} := by
  intro n a M _ S C k c hc ω p I
  let E := C.tangent.fiberCoordinates.equiv c hc p.val p.property
  let t := (Pi.basisFun ℝ (Fin n)).map E.symm
  have ht (j : Fin n) : t j = E.symm (Pi.single j 1) := by
    change ((Pi.basisFun ℝ (Fin n)).map E.symm) j = _
    rw [Basis.map_apply, Pi.basisFun_apply]
  have h := @dual_exterior_basis_evaluate n (TangentSpace S p.val) _ _ t k (ω p.val) I
  simp only [ht] at h
  exact h

/-- The algebraic evaluation is an identification on the actual tangent fiber,
including at boundary points. -/
theorem fiber_evaluation_bijective {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} (C : CotangentBundle S) (p : M) (k : ℕ) :
    Function.Bijective (evaluate (TangentSpace S p) k) := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let E := C.tangent.fiberCoordinates.equiv c hc p hp
  letI : FiniteDimensional ℝ (TangentSpace S p) :=
    FiniteDimensional.of_injective (V₂ := Euclidean n) E.toLinearMap E.injective
  exact Geo06.ExteriorAlgebra.alternating_interpretation (TangentSpace S p) k

private theorem exists_modelRetraction (n : ℕ) (a : ModelKind) :
    ∃ R : Euclidean n → ModelSpace n a, Continuous R ∧ ∀ x : ModelSpace n a, R x.val = x := by
  cases a with
  | euclidean =>
    exact ⟨fun x => ⟨x, mem_univ x⟩, continuous_id.subtype_mk _, fun _ => Subtype.ext rfl⟩
  | halfSpace =>
    cases n with
    | zero =>
      exact ⟨fun x => ⟨x, mem_univ x⟩, continuous_id.subtype_mk _, fun _ => Subtype.ext rfl⟩
    | succ n =>
      let clamp (x : Euclidean (n+1)) (i : Fin (n+1)) :=
        if i = Fin.last n then max 0 (x i) else x i
      have hmem (x : Euclidean (n+1)) : clamp x ∈ modelSet (n+1) .halfSpace := by
        change 0 ≤ clamp x (Fin.last n)
        simp [clamp]
      refine ⟨fun x => ⟨clamp x, hmem x⟩, ?_, ?_⟩
      · apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        by_cases hi : i = Fin.last n
        · simpa only [clamp, ite_eq_left hi] using continuous_const.max (continuous_apply i)
        · simpa only [clamp, ite_eq_right hi] using (continuous_apply i : Continuous fun x : Euclidean (n+1) => x i)
      · intro x
        apply Subtype.ext
        funext i
        by_cases hi : i = Fin.last n
        · subst i
          exact ite_eq_left rfl |>.trans (max_eq_right x.property)
        · exact ite_eq_right hi

private theorem continuous_chart_extension {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ModelChart n a M) (f : c.source → F) (hf : Continuous f) :
    LocallyContDiffAlong 0 (fun p : c.source => (c p.val).val) f := by
  classical
  obtain ⟨R, hR, hleft⟩ := exists_modelRetraction n a
  let U := R ⁻¹' c.target
  let G (z : Euclidean n) := if hz : R z ∈ c.target then
    f ⟨c.symm (R z), c.map_target hz⟩ else 0
  have hG : ContinuousOn G U := by
    rw [continuousOn_iff_continuous_domRestrict]
    let K : U → c.source := fun z => ⟨c.symm (R z.val), c.map_target z.property⟩
    have hK : Continuous K := by
      apply Continuous.subtype_mk
      exact c.symm.continuousOn.comp_continuous (hR.comp continuous_subtype_val)
        (fun z => z.property)
    have he : U.domRestrict G = f ∘ K := by
      funext z
      exact dite_eq_left z.property
    rw [he]
    exact hf.comp hK
  intro p
  refine ⟨U, c.open_target.preimage hR, ?_, G, contDiffOn_zero.mpr hG, ?_⟩
  · change R (c p.val).val ∈ c.target
    rw [hleft]
    exact c.map_source p.property
  · intro q hq
    change G (c q.val).val = f q
    dsimp only [G]
    have hh : R (c q.val).val ∈ c.target := hq
    rw [dite_eq_left hh]
    congr 1
    apply Subtype.ext
    change c.symm (R (c q.val).val) = q.val
    rw [hleft, c.left_inv q.property]

theorem regular_iff_continuous : regular_iff_continuousType.{u} := by
  intro n a M _ S C k ω
  refine ⟨regular_continuous C k 0 ω, ?_⟩
  intro h c hc
  exact continuous_chart_extension c _ (continuous_pi (h c hc))

theorem wedge_continuous : wedge_continuousType.{u} := by
  intro n a M _ S C k l α β hα hβ
  exact (regular_iff_continuous C (k+l) _).mp
    (wedge_regular C 0 k l α β ((regular_iff_continuous C k α).mpr hα)
      ((regular_iff_continuous C l β).mpr hβ))

section Scalars

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} (C : CotangentBundle S)

private theorem scalar_coefficient (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (ω : Field S 0) (p : c.source) (I : Index n 0) :
    coefficients C 0 c hc ω p I = scalarEquivValue S ω p.val := by
  have h : SmoothManifolds.FormPullbackData.scalarField S (scalarEquivValue S ω) = ω := by
    funext q
    exact (exteriorPower.zeroEquiv ℝ (CotangentFiber S q)).symm_apply_apply (ω q)
  conv_lhs => rw [← h]
  exact scalarField_coefficient C c hc _ p I

private def emptyIndex (n : ℕ) : Index n 0 := ⟨∅, rfl⟩

end Scalars

theorem scalar_continuous : scalar_continuousType.{u} := by
  intro n a M _ S C ω
  constructor
  · intro h
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    let q : c.source := ⟨p, hp⟩
    apply (c.open_source.isOpenEmbedding_subtypeVal.continuousAt_iff (x := q)).mp
    simpa only [scalar_coefficient, Function.comp_def] using (h c hc (emptyIndex n)).continuousAt (x := q)
  · intro h c hc I
    simpa only [scalar_coefficient, Function.comp_def] using h.comp continuous_subtype_val

theorem scalar_regular : scalar_regularType.{u} := by
  intro n a M _ S C r ω
  classical
  let f := scalarEquivValue S ω
  constructor
  · intro h p
    apply (scalarContDiffAt_iff r S.smoothStructure.val f p).mpr
    refine ⟨((scalar_continuous C ω).mp (regular_continuous C 0 r ω h)).continuousAt, ?_⟩
    intro c hc hp
    obtain ⟨U, hU, hpU, F, hF, he⟩ := h c hc ⟨p, hp⟩
    let I := emptyIndex n
    refine ⟨U, hU, hpU, fun z => F z I, (contDiffOn_pi.mp hF) I, ?_⟩
    have hcoord : ContinuousAt (fun q => (c q).val) p :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt hp)
    filter_upwards [c.open_source.mem_nhds hp,
      hcoord.preimage_mem_nhds (hU.mem_nhds hpU)] with q hq hqU
    exact (congrFun (he ⟨q, hq⟩ hqU) I).trans (scalar_coefficient C c hc ω ⟨q, hq⟩ I)
  · intro h c hc p
    obtain ⟨U, hU, hpU, F, hF, he⟩ :=
      ((scalarContDiffAt_iff r S.smoothStructure.val f p.val).mp (h p.val)).2 c hc p.property
    obtain ⟨O, hOsub, hO, hpO⟩ := mem_nhds_iff.mp he
    obtain ⟨V, hV, hVT⟩ := isOpen_induced_iff.mp (c.symm.isOpen_inter_preimage hO)
    have hpV : (c p.val).val ∈ V := by
      change c p.val ∈ Subtype.val ⁻¹' V
      rw [hVT]
      exact ⟨c.map_source p.property, by
        change c.symm (c p.val) ∈ O
        simpa only [c.left_inv p.property] using hpO⟩
    refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩,
      fun z _ => F z, contDiffOn_pi.mpr (fun _ => hF.mono inter_subset_left), ?_⟩
    intro q hq
    have hz : c q.val ∈ c.symm.source ∩ c.symm ⁻¹' O := by
      rw [← hVT]
      exact hq.2
    have hqO : q.val ∈ O := by
      have hh : c.symm (c q.val) ∈ O := hz.2
      simpa only [c.left_inv q.property] using hh
    funext I
    exact (hOsub hqO).trans (scalar_coefficient C c hc ω q I).symm

theorem scalar_smooth : scalar_smoothType.{u} := by
  intro n a M _ S C B ω
  exact (smooth_iff_regular C 0 B ω).trans (scalar_regular C ⊤ ω)

end Geo06.DifferentialForms
