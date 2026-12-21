import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityDefs

open Module
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.DensityDefs

abbrev FrameValues := @Specs.GeoEleven.DensityDefs.FrameValues
abbrev Density := @DensityValue
noncomputable abbrev coordinateAbsDet := @Specs.GeoEleven.DensityDefs.coordinateAbsDet

namespace Density

abbrev IsPositive {V : Type*} [AddCommGroup V] [Module ℝ V] (d : Density V) : Prop :=
  IsPositiveValue d
noncomputable abbrev pullback := @pullbackValue
noncomputable abbrev ratio := @ratioValue
noncomputable abbrev fromBasisValues := @Specs.GeoEleven.DensityDefs.fromBasisValues
noncomputable abbrev productValues := @Specs.GeoEleven.DensityDefs.productValues

end Density

abbrev DensityField := @DensityFieldValue

namespace DensityField

abbrev IsPositive := @PositiveFieldValue
noncomputable abbrev chartFrame := @chartFrameValue
noncomputable abbrev chartCoefficient := @chartCoefficientValue
abbrev IsSmooth := @SmoothFieldValue

end DensityField

noncomputable abbrev absJacobian := @absJacobianValue

local notation "coordDet" => Specs.GeoEleven.DensityDefs.coordinateAbsDet

section Linear

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

theorem coordinateAbsDet_reindex : coordinateAbsDet_reindexType := by
  intro V W _ _ _ _ ι κ ι' κ' _ _ _ _ b c L e p q e'
  classical
  unfold Specs.GeoEleven.DensityDefs.coordinateAbsDet
  let r : ι' ≃ ι := (e'.trans q.symm).trans e.symm
  have hm : ((c.reindex q).toMatrix (L ∘ b.reindex p)).submatrix e' id =
      ((c.toMatrix (L ∘ b)).submatrix e id).submatrix r p.symm := by
    ext i j
    simp [r, Basis.toMatrix_apply]
  rw [hm, Matrix.abs_det_submatrix_equiv_equiv]

open Classical in
private theorem coordinateAbsDet_same {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) (c : Basis ι ℝ W) (L : V →ₗ[ℝ] W) :
    coordDet b c (Equiv.refl ι) L = |(LinearMap.toMatrix b c L).det| := by
  classical
  simp [Specs.GeoEleven.DensityDefs.coordinateAbsDet, LinearMap.toMatrix_eq_basisToMatrix, Matrix.submatrix_id_id]

private theorem coordinateAbsDet_comp {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
    (b : Basis ι ℝ V) (c : Basis κ ℝ W) (d : Basis η ℝ Z)
    (e : ι ≃ κ) (e' : κ ≃ η) (L : V →ₗ[ℝ] W) (P : W →ₗ[ℝ] Z) :
    coordDet b d (e.trans e') (P.comp L) =
      coordDet c d e' P * coordDet b c e L := by
  classical
  let c' := c.reindex e.symm
  let d' := d.reindex (e.trans e').symm
  have h₁ : coordDet b d' (Equiv.refl ι) (P.comp L) = coordDet b d (e.trans e') (P.comp L) := by
    simpa only [Basis.reindex_refl] using coordinateAbsDet_reindex b d (P.comp L)
      (e.trans e') (Equiv.refl ι) (e.trans e').symm (Equiv.refl ι)
  have h₂ : coordDet c' d' (Equiv.refl ι) P = coordDet c d e' P :=
    coordinateAbsDet_reindex c d P e' e.symm (e.trans e').symm (Equiv.refl ι)
  have h₃ : coordDet b c' (Equiv.refl ι) L = coordDet b c e L := by
    simpa only [Basis.reindex_refl] using coordinateAbsDet_reindex b c L e
      (Equiv.refl ι) e.symm (Equiv.refl ι)
  rw [← h₁, ← h₂, ← h₃]
  simp only [coordinateAbsDet_same, LinearMap.toMatrix_comp b c' d', Matrix.det_mul, abs_mul]

private theorem coordinateAbsDet_id_self {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) (e : ι ≃ ι) :
    coordDet b b e LinearMap.id = 1 := by
  classical
  have he : coordDet b b (Equiv.refl ι) LinearMap.id = coordDet b b e LinearMap.id := by
    simpa only [Basis.reindex_refl] using coordinateAbsDet_reindex b b LinearMap.id e
      (Equiv.refl ι) (Equiv.refl ι) (Equiv.refl ι)
  rw [← he]
  simp [coordinateAbsDet_same]

/-- The determinant in two empty frames is one. -/
theorem coordinateAbsDet_empty (b : Basis (Fin 0) ℝ V) (c : Basis (Fin 0) ℝ W)
    (L : V →ₗ[ℝ] W) : coordDet b c (Equiv.refl _) L = 1 := by
  unfold Specs.GeoEleven.DensityDefs.coordinateAbsDet
  exact (congrArg abs (@Matrix.det_isEmpty (Fin 0) (Classical.decEq _) _ ℝ _ _ _)).trans abs_one

namespace Density

/-- The determinant transformation also holds between frames with different finite indices. -/
theorem change {ι κ : Type} [Fintype ι] [Fintype κ] (d : Density V)
    (b : Basis ι ℝ V) (c : Basis κ ℝ V) (e : κ ≃ ι) :
    d.val c = coordDet c b e LinearMap.id * d.val b := by
  have he : coordDet c (b.reindex e.symm) (Equiv.refl κ) LinearMap.id =
      coordDet c b e LinearMap.id := by
    simpa only [Basis.reindex_refl] using coordinateAbsDet_reindex c b LinearMap.id e
      (Equiv.refl κ) e.symm (Equiv.refl κ)
  rw [d.property.change (b.reindex e.symm) c, d.property.reindex, he]

theorem fromBasis_isDensity : fromBasis_isDensityType := by
  intro V _ _ ι _ b a
  constructor
  · intro κ _ c d
    change coordDet d b (frameEquiv d b) LinearMap.id * a =
      coordDet d c (Equiv.refl κ) LinearMap.id *
        (coordDet c b (frameEquiv c b) LinearMap.id * a)
    have he : coordDet d b (frameEquiv d b) LinearMap.id =
        coordDet d b ((Equiv.refl κ).trans (frameEquiv c b)) LinearMap.id := by
      simpa only [Basis.reindex_refl] using coordinateAbsDet_reindex d b LinearMap.id
        ((Equiv.refl κ).trans (frameEquiv c b)) (Equiv.refl κ) (Equiv.refl ι) (frameEquiv d b)
    have hm := coordinateAbsDet_comp d c b (Equiv.refl κ) (frameEquiv c b) LinearMap.id LinearMap.id
    rw [LinearMap.id_comp] at hm
    rw [he, hm]
    ring
  · intro κ η _ _ c e
    change coordDet (c.reindex e) b (frameEquiv (c.reindex e) b) LinearMap.id * a =
      coordDet c b (frameEquiv c b) LinearMap.id * a
    have he := coordinateAbsDet_reindex c b LinearMap.id (frameEquiv c b) e
      (Equiv.refl ι) (frameEquiv (c.reindex e) b)
    rw [Basis.reindex_refl] at he
    rw [he]

theorem fromBasis_apply_self : fromBasis_apply_selfType := by
  intro V _ _ ι _ b a
  change coordDet b b _ LinearMap.id * a = a
  rw [coordinateAbsDet_id_self, one_mul]

/-- Prescribe the value of a density on one frame. -/
noncomputable def fromBasis {ι : Type} [Fintype ι] (b : Basis ι ℝ V) (a : ℝ) : Density V :=
  ⟨fromBasisValues b a, fromBasis_isDensity b a⟩

theorem ratio_apply : ratio_applyType := by
  intro V _ _ _ d u hu ι _ b
  let b₀ := Module.finBasis ℝ V
  let e := frameEquiv b b₀
  have h := change u b₀ b e
  have hne : coordDet b b₀ e LinearMap.id ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact (ne_of_gt (hu b)) h
  change d.val b₀ / u.val b₀ = _
  rw [change d b₀ b e, h, mul_div_mul_left _ _ hne]

theorem product_isDensity : product_isDensityType := by
  intro V W _ _ _ _ _ _ d u
  exact fromBasis_isDensity _ _

private theorem coordinateAbsDet_prod_id {ι κ : Type} [Fintype ι] [Fintype κ]
    (b b' : Basis ι ℝ V) (c c' : Basis κ ℝ W) :
    coordDet (b.prod c) (b'.prod c') (Equiv.refl _) LinearMap.id =
      coordDet b b' (Equiv.refl _) LinearMap.id *
        coordDet c c' (Equiv.refl _) LinearMap.id := by
  classical
  simp only [coordinateAbsDet_same, LinearMap.toMatrix_id_eq_basis_toMatrix]
  have hm : (b'.prod c').toMatrix (b.prod c) =
      Matrix.fromBlocks (b'.toMatrix b) 0 0 (c'.toMatrix c) := by
    ext i j
    cases i <;> cases j <;> simp [Basis.toMatrix_apply]
  rw [hm, ← abs_mul]
  congr 1
  have hdet := Matrix.det_fromBlocks_zero₂₁ (b'.toMatrix b) (0 : Matrix ι κ ℝ) (c'.toMatrix c)
  convert hdet using 1
  congr 1

theorem product_apply : product_applyType := by
  intro V W _ _ _ _ _ _ d u ι κ _ _ b c
  let b₀ := Module.finBasis ℝ V
  let c₀ := Module.finBasis ℝ W
  let e := frameEquiv b₀ b
  let e' := frameEquiv c₀ c
  have hre : (b₀.prod c₀).reindex (Equiv.sumCongr e e') =
      (b₀.reindex e).prod (c₀.reindex e') := by
    apply DFunLike.ext
    intro i
    cases i <;> simp [Basis.prod_apply]
  change coordDet (b.prod c) (b₀.prod c₀) (frameEquiv (b.prod c) (b₀.prod c₀))
    LinearMap.id * (d.val b₀ * u.val c₀) = _
  have he := coordinateAbsDet_reindex (b.prod c) (b₀.prod c₀) LinearMap.id
    (frameEquiv (b.prod c) (b₀.prod c₀)) (Equiv.refl _) (Equiv.sumCongr e e') (Equiv.refl _)
  rw [Basis.reindex_refl, hre] at he
  rw [← he, coordinateAbsDet_prod_id]
  rw [change d (b₀.reindex e) b (Equiv.refl _), change u (c₀.reindex e') c (Equiv.refl _),
    d.property.reindex, u.property.reindex]
  ring

/-- Product on the direct product, with the first frame followed by the second. -/
noncomputable def prod [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (d : Density V)
    (u : Density W) : Density (V × W) :=
  ⟨productValues d u, product_isDensity d u⟩

@[simp]
theorem prod_apply [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (d : Density V)
    (u : Density W) {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : Basis ι ℝ V) (c : Basis κ ℝ W) :
    (d.prod u).val (b.prod c) = d.val b * u.val c :=
  product_apply d u b c

/-- Two densities agreeing on one frame agree on every frame. -/
theorem ext_at {ι : Type} [Fintype ι] (b : Basis ι ℝ V) {d u : Density V}
    (h : d.val b = u.val b) : d = u := by
  apply Subtype.ext
  funext κ _ c
  rw [change d b c (frameEquiv c b), change u b c (frameEquiv c b), h]

end Density

private theorem coordinateAbsDet_eq_zero_iff {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) (c : Basis ι ℝ W) (L : V →ₗ[ℝ] W) :
    coordDet b c (Equiv.refl ι) L = 0 ↔ ¬ Function.Injective L := by
  classical
  rw [coordinateAbsDet_same, abs_eq_zero]
  constructor
  · intro hdet hinj
    let : FiniteDimensional ℝ V := Module.Finite.of_basis b
    let : FiniteDimensional ℝ W := Module.Finite.of_basis c
    have hdim : finrank ℝ V = finrank ℝ W :=
      (Module.finrank_eq_card_basis b).trans (Module.finrank_eq_card_basis c).symm
    let L' := L.linearEquivOfInjective hinj hdim
    have he : (L' : V →ₗ[ℝ] W) = L := by
      ext x
      exact LinearMap.linearEquivOfInjective_apply hinj hdim x
    exact (L'.isUnit_det b c).ne_zero (by rwa [he])
  · intro hinj
    by_contra hdet
    exact hinj (LinearEquiv.ofIsUnitDet (isUnit_iff_ne_zero.mpr hdet)).injective

/-- Changing both frames leaves the density-weighted determinant ratio invariant. -/
private theorem weightedDet_change {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
    (d : Density V) (u : Density W) (hd : Density.IsPositive d)
    (b₀ : Basis η ℝ V) (c₀ : Basis η ℝ W) (b : Basis ι ℝ V) (c : Basis κ ℝ W)
    (e : ι ≃ κ) (L : V →ₗ[ℝ] W) :
    u.val c₀ * coordDet b₀ c₀ (Equiv.refl η) L / d.val b₀ =
      u.val c * coordDet b c e L / d.val b := by
  let p := frameEquiv b b₀
  let q := e.symm.trans p
  have h₁ := coordinateAbsDet_comp b c c₀ e q L LinearMap.id
  have h₂ := coordinateAbsDet_comp b b₀ c₀ p (Equiv.refl η) LinearMap.id L
  have hp : e.trans q = p := by ext i; simp [q]
  rw [hp, LinearMap.id_comp] at h₁
  rw [Equiv.trans_refl, LinearMap.comp_id] at h₂
  have h₃ := Density.change d b₀ b p
  have h₄ := Density.change u c₀ c q
  apply (div_eq_div_iff (ne_of_gt (hd b₀)) (ne_of_gt (hd b))).2
  rw [h₃, h₄]
  calc
    _ = u.val c₀ * (coordDet b₀ c₀ (Equiv.refl η) L *
        coordDet b b₀ p LinearMap.id) * d.val b₀ := by ring
    _ = u.val c₀ * (coordDet c c₀ q LinearMap.id * coordDet b c e L) * d.val b₀ :=
      by rw [← h₂, h₁]
    _ = _ := by ring

end Linear

namespace DensityField

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem mvfderiv_chartFrame {ι : Type} (b : Basis ι ℝ E) {p x : M}
    (hx : x ∈ (extChartAt I p).source) (i : ι) :
    mvfderiv I (extChartAt I p) x (chartFrame I b hx i) = b i := by
  let L := (isInvertible_mfderiv_extChartAt hx).choose
  have hL := (isInvertible_mfderiv_extChartAt hx).choose_spec
  change L.toContinuousLinearMap = _ at hL
  rw [mvfderiv, ← hL]
  exact (L.trans (tangentSpaceCastModel (𝓘(ℝ, E)) (extChartAt I p x))).apply_symm_apply (b i)

theorem chartCoefficient_of_mem {ι : Type} [Fintype ι] (d : DensityField (M := M) I)
    (b : Basis ι ℝ E) {p x : M} (hx : x ∈ (extChartAt I p).source) :
    chartCoefficient I d b p x = (d x).val (chartFrame I b hx) := by
  unfold chartCoefficient chartCoefficientValue
  exact dite_eq_left hx

end DensityField

theorem absJacobian_apply : absJacobian_applyType := by
  intro E F H K M N _ _ _ _ _ _ _ _ _ _ _ _ I J h f d u hd x ι κ _ _ b c e
  exact weightedDet_change (d x) (u (f x)) (hd x) _ _ b c e _

theorem absJacobian_eq_zero_iff : absJacobian_eq_zero_iffType := by
  intro E F H K M N _ _ _ _ _ _ _ _ _ _ _ _ I J h f d u hd hu x
  unfold absJacobianValue
  dsimp only
  rw [div_eq_zero_iff, or_iff_left (ne_of_gt (hd x _)), mul_eq_zero,
    or_iff_right (ne_of_gt (hu (f x) _)), coordinateAbsDet_eq_zero_iff]
  rfl

end GeoEleven
