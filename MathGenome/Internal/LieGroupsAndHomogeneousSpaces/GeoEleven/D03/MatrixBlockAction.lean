import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.MatrixBlockAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHarmonics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.BochnerTranslations

namespace GeoEleven.D03.MatrixBlockAction

open AN06.Groups MeasureTheory InnerProductSpace Module
open Specs.GeoEleven.D03.MatrixBlockAction
open scoped ComplexConjugate

noncomputable section

abbrev HilbertDual := @Specs.GeoEleven.D03.MatrixBlockAction.HilbertDual
abbrev contragredient := @Specs.GeoEleven.D03.MatrixBlockAction.contragredient
abbrev matrixBlock := @Specs.GeoEleven.D03.MatrixBlockAction.matrixBlock
abbrev columnBlock := @Specs.GeoEleven.D03.MatrixBlockAction.columnBlock
abbrev rowBlock := @Specs.GeoEleven.D03.MatrixBlockAction.rowBlock

variable {G V W : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private theorem contragredient_riesz [CompleteSpace V] (ρ : UnitaryRepresentation G V)
    (a : G) (v : V) : contragredient ρ a (riesz v) = riesz (ρ a v) := by
  change riesz (ρ a (riesz.symm (riesz v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem action_mul (ρ : UnitaryRepresentation G V) (a b : G) (v : V) :
    ρ (a * b) v = ρ a (ρ b v) := by
  rw [map_mul]
  rfl

private theorem action_inv_cancel (ρ : UnitaryRepresentation G V) (a : G) (v : V) :
    ρ a (ρ a⁻¹ v) = v := by
  rw [← action_mul, mul_inv_cancel]
  change ρ.toMonoidHom 1 v = v
  rw [map_one]
  rfl

theorem contragredientFormula :
    Specs.GeoEleven.D03.MatrixBlockAction.contragredientFormulaFor (G := G) (V := V) := by
  intro _ ρ a ℓ v
  obtain ⟨x, rfl⟩ := (riesz (V := V)).surjective ℓ
  rw [contragredient_riesz]
  change inner ℂ (ρ a x) v = inner ℂ x (ρ a⁻¹ v)
  rw [← (ρ a).inner_map_map x (ρ a⁻¹ v), action_inv_cancel]

theorem contragredientIrreducible :
    Specs.GeoEleven.D03.MatrixBlockAction.contragredientIrreducibleFor (G := G) (V := V) := by
  intro _ ρ hρ
  let R := riesz (V := V)
  let f := R.toLinearEquiv.toLinearMap
  let := hρ.1
  refine ⟨R.injective.nontrivial, ?_⟩
  intro S hS hInv
  have hPull : ρ.IsInvariant (S.comap f) := by
    intro a v hv
    change R (ρ a v) ∈ S
    rw [← contragredient_riesz]
    exact hInv a (R v) hv
  have closedPull : IsClosed ((S.comap f : Submodule ℂ V) : Set V) :=
    hS.preimage R.continuous
  have hinj := Submodule.comap_injective_of_surjective (f := f) R.surjective
  rcases hρ.2 (S.comap f) closedPull hPull with h | h
  · left
    apply hinj
    rw [h]
    ext v
    change (v = 0) ↔ (R v = 0)
    exact ⟨fun hv => by simp [hv], fun hv => R.injective (by simpa using hv)⟩
  · right
    exact hinj (h.trans (Submodule.comap_top f).symm)

theorem contragredientEquivalent :
    Specs.GeoEleven.D03.MatrixBlockAction.contragredientEquivalentFor (G := G) (V := V) (W := W) := by
  intro _ _ ρ σ h
  obtain ⟨U, hU⟩ := h
  let R := riesz (V := V)
  let S := riesz (V := W)
  refine ⟨R.symm.trans (U.trans S), ?_⟩
  intro a ℓ
  obtain ⟨v, rfl⟩ := R.surjective ℓ
  change (R.symm.trans (U.trans S)) (contragredient ρ a (riesz v)) =
    contragredient σ a ((R.symm.trans (U.trans S)) (riesz v))
  simp only [contragredient_riesz, LinearIsometryEquiv.trans_apply]
  change S (U (R.symm (R (ρ a v)))) = contragredient σ a (S (U (R.symm (R v))))
  rw [R.symm_apply_apply, R.symm_apply_apply, contragredient_riesz]
  exact congrArg S (hU a v)

theorem contragredientInvolutive :
    Specs.GeoEleven.D03.MatrixBlockAction.contragredientInvolutiveFor (G := G) (V := V) := by
  intro _ ρ
  refine ⟨(riesz (V := V)).trans (riesz (V := HilbertDual V)), ?_⟩
  intro a v
  change riesz (riesz (ρ a v)) = contragredient (contragredient ρ) a (riesz (riesz v))
  rw [contragredient_riesz, contragredient_riesz]

/-- Finite-dimensional unitary equivalence classes are closed under contragredients. -/
theorem hilbertDual_finiteDimensional [FiniteDimensional ℂ V] :
    FiniteDimensional ℂ (HilbertDual V) := by
  let := FiniteDimensional.complete ℂ V
  let R := riesz (V := V)
  exact Module.Finite.of_surjective R.toLinearEquiv.toLinearMap R.surjective

private theorem dimension_pos {d : ℕ} {ρ : UnitaryRepresentation G V} (h : ρ.IsIrreducible) (b : OrthonormalBasis (Fin d) ℂ V) :
    0 < d := by
  let := h.1
  let := b.toBasis.finiteDimensional_of_finite
  have hd : Module.finrank ℂ V = d := by
    simpa using Module.finrank_eq_card_basis b.toBasis
  rw [← hd]
  exact Module.finrank_pos

private theorem normalizer_ne_zero {d : ℕ} {ρ : UnitaryRepresentation G V} (h : ρ.IsIrreducible)
    (b : OrthonormalBasis (Fin d) ℂ V) : (Real.sqrt (d : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast dimension_pos h b : (0 : ℝ) < d)).ne'

section Blocks

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
  {ρ : UnitaryRepresentation G V} {b : OrthonormalBasis (Fin d) ℂ V}

local notation "toL2" => BochnerTranslations.continuousToL2 G ℂ

theorem normalizedCoefficientsOrthonormal :
    Specs.GeoEleven.D03.MatrixBlockAction.normalizedCoefficientsOrthonormalFor ρ b := by
  intro h
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨k, l⟩
  have hInner : inner ℂ (coefficientClass ρ b i j) (coefficientClass ρ b k l) =
      if k = i ∧ l = j then (d : ℂ)⁻¹ else 0 := by
    unfold coefficientClass
    change inner ℂ (ContinuousMap.toLp 2 (Haar.compactHaar G) ℂ _)
      (ContinuousMap.toLp 2 (Haar.compactHaar G) ℂ _) = _
    rw [ContinuousMap.inner_toLp]
    exact CompactHarmonics.selfOrthogonality G ρ h b k l i j
  have hSq : (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = d := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ d by positivity)
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (dimension_pos h b).ne'
  simp only [normalizedCoefficient, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hInner, ← mul_assoc, hSq]
  by_cases hp : k = i ∧ l = j
  · have he : (i, j) = (k, l) := Prod.ext hp.1.symm hp.2.symm
    simp [hp, he, hd]
  · have he : (i, j) ≠ (k, l) := fun he => hp ⟨(congrArg Prod.fst he).symm,
        (congrArg Prod.snd he).symm⟩
    simp [hp, he]

private theorem span_normalized (h : ρ.IsIrreducible) :
    (Submodule.span ℂ (Set.range fun p : Fin d × Fin d =>
      normalizedCoefficient ρ b p.1 p.2)) = Specs.GeoEleven.D03.MatrixBlockAction.matrixBlock ρ b := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hm : normalizedCoefficient ρ b i j ∈ Submodule.span ℂ
        (Set.range fun p : Fin d × Fin d => normalizedCoefficient ρ b p.1 p.2) :=
      Submodule.subset_span ⟨(i, j), rfl⟩
    change coefficientClass ρ b i j ∈ Submodule.span ℂ
      (Set.range fun p : Fin d × Fin d => normalizedCoefficient ρ b p.1 p.2)
    simpa only [normalizedCoefficient, inv_smul_smul₀ (normalizer_ne_zero h b)] using
      Submodule.smul_mem _ (Real.sqrt (d : ℝ) : ℂ)⁻¹ hm

theorem matrixBlockFinrank :
    Specs.GeoEleven.D03.MatrixBlockAction.matrixBlockFinrankFor ρ b := by
  intro h
  rw [← span_normalized (b := b) h]
  simpa [pow_two] using finrank_span_eq_card ((normalizedCoefficientsOrthonormal (b := b) h).linearIndependent)

private theorem orthogonal_spans {ι κ : Type*}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (f : ι → M) (g : κ → M) (h : ∀ i j, inner ℂ (g j) (f i) = 0) :
    Submodule.span ℂ (Set.range f) ≤ (Submodule.span ℂ (Set.range g))ᗮ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have hy' : y ∈ (Submodule.span ℂ ({f i} : Set M))ᗮ := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range g) ≤ _) hy
    rintro _ ⟨j, rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_smul_left, ← inner_conj_symm, h, map_zero, mul_zero]
  have hz := (Submodule.mem_orthogonal _ _).mp hy' _ (Submodule.subset_span (Set.mem_singleton (f i)))
  rw [← inner_conj_symm, hz, map_zero]

theorem columnDecomposition :
    Specs.GeoEleven.D03.MatrixBlockAction.columnDecompositionFor ρ b := by
  intro h
  constructor
  · rw [← span_normalized (b := b) h]
    unfold Specs.GeoEleven.D03.MatrixBlockAction.columnBlock
    rw [Submodule.iSup_span]
    apply congrArg (Submodule.span ℂ)
    ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨j, i, hi⟩ => ⟨(i, j), hi⟩,
      fun ⟨⟨i, j⟩, hi⟩ => ⟨j, i, hi⟩⟩
  · intro j k hjk
    change Submodule.span ℂ (Set.range fun i => normalizedCoefficient ρ b i j) ≤
      (Submodule.span ℂ (Set.range fun i => normalizedCoefficient ρ b i k))ᗮ
    apply orthogonal_spans
    intro i l
    have hon : Orthonormal ℂ (fun p : Fin d × Fin d => normalizedCoefficient ρ b p.1 p.2) :=
      normalizedCoefficientsOrthonormal (b := b) h
    have hn : (l, k) ≠ (i, j) := fun e => hjk (congrArg Prod.snd e).symm
    have hh := (orthonormal_iff_ite.mp hon) (l, k) (i, j)
    rw [ite_eq_right hn] at hh
    exact hh

theorem rowDecomposition :
    Specs.GeoEleven.D03.MatrixBlockAction.rowDecompositionFor ρ b := by
  intro h
  constructor
  · rw [← span_normalized (b := b) h]
    unfold Specs.GeoEleven.D03.MatrixBlockAction.rowBlock
    rw [Submodule.iSup_span]
    apply congrArg (Submodule.span ℂ)
    ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨i, j, hi⟩ => ⟨(i, j), hi⟩,
      fun ⟨⟨i, j⟩, hi⟩ => ⟨i, j, hi⟩⟩
  · intro i k hik
    change Submodule.span ℂ (Set.range fun j => normalizedCoefficient ρ b i j) ≤
      (Submodule.span ℂ (Set.range fun j => normalizedCoefficient ρ b k j))ᗮ
    apply orthogonal_spans
    intro j l
    have hon : Orthonormal ℂ (fun p : Fin d × Fin d => normalizedCoefficient ρ b p.1 p.2) :=
      normalizedCoefficientsOrthonormal (b := b) h
    have hn : (k, l) ≠ (i, j) := fun e => hik (congrArg Prod.fst e).symm
    have hh := (orthonormal_iff_ite.mp hon) (k, l) (i, j)
    rw [ite_eq_right hn] at hh
    exact hh

private def dualBasis [CompleteSpace V] (b : OrthonormalBasis (Fin d) ℂ V) :
    OrthonormalBasis (Fin d) ℂ (HilbertDual V) :=
  OrthonormalBasis.mk (v := fun i => riesz (b i)) (by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (riesz.symm (riesz (b j))) (riesz.symm (riesz (b i))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      orthonormal_iff_ite.mp b.orthonormal]
    simp only [eq_comm (a := j) (b := i)])
    (by
      let R := (riesz (V := V)).toLinearEquiv.toLinearMap
      have hImage : Set.range (fun i => riesz (b i)) = R '' Set.range b.toBasis := by
        rw [← Set.range_comp]
        rfl
      rw [hImage, ← Submodule.map_span, b.toBasis.span_eq, Submodule.map_top,
        LinearMap.range_eq_top_of_surjective R riesz.surjective])

private theorem dualBasis_apply [CompleteSpace V] (b : OrthonormalBasis (Fin d) ℂ V)
    (i : Fin d) : dualBasis b i = riesz (b i) := by
  unfold dualBasis
  rw [OrthonormalBasis.coe_mk]

private def columnMap [CompleteSpace V] (ρ : UnitaryRepresentation G V) (v : V) :
    HilbertDual V →ₗ[ℂ] BochnerTranslations.HaarL2 G ℂ where
  toFun ℓ := toL2 (coefficientFunction (d := d) ρ (functional ℓ) v)
  map_add' x y := by
    rw [← map_add]
    apply congrArg toL2
    ext g
    change (Real.sqrt (d : ℝ) : ℂ) * (functional x (ρ g v) + functional y (ρ g v)) = _
    apply mul_add
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg toL2
    ext g
    change (Real.sqrt (d : ℝ) : ℂ) * (c * functional x (ρ g v)) =
      c * ((Real.sqrt (d : ℝ) : ℂ) * functional x (ρ g v))
    exact mul_left_comm _ _ _

private def rowMap (ρ : UnitaryRepresentation G V) (ℓ : StrongDual ℂ V) :
    V →ₗ[ℂ] BochnerTranslations.HaarL2 G ℂ where
  toFun v := toL2 (coefficientFunction (d := d) ρ ℓ v)
  map_add' x y := by
    rw [← map_add]
    apply congrArg toL2
    ext g
    change (Real.sqrt (d : ℝ) : ℂ) * ℓ (ρ g (x + y)) = _
    rw [map_add, map_add, mul_add]
    rfl
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg toL2
    ext g
    change (Real.sqrt (d : ℝ) : ℂ) * ℓ (ρ g (c • x)) =
      c * ((Real.sqrt (d : ℝ) : ℂ) * ℓ (ρ g x))
    rw [map_smul, map_smul, smul_eq_mul, mul_left_comm]

private theorem coefficient_basis (i j : Fin d) :
    toL2 (coefficientFunction (d := d) ρ (innerSL ℂ (b i)) (b j)) =
      normalizedCoefficient ρ b i j := by
  unfold coefficientFunction normalizedCoefficient coefficientClass
  rw [map_smul]
  rfl

private theorem range_eq_span_basis {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (F : X →ₗ[ℂ] Y) (β : Basis (Fin d) ℂ X) :
    F.range = Submodule.span ℂ (Set.range (F ∘ β)) := by
  rw [Set.range_comp, ← Submodule.map_span, β.span_eq, Submodule.map_top]

theorem columnCopy : Specs.GeoEleven.D03.MatrixBlockAction.columnCopyFor ρ b := by
  unfold Specs.GeoEleven.D03.MatrixBlockAction.columnCopyFor
  let := b.toBasis.finiteDimensional_of_finite
  let := FiniteDimensional.complete ℂ V
  intro h left hLeft j
  let F := columnMap (d := d) ρ (b j)
  let β := dualBasis b
  have hF : ⇑F ∘ (β : Fin d → HilbertDual V) = fun i => normalizedCoefficient ρ b i j := by
    funext i
    change F (dualBasis b i) = _
    rw [dualBasis_apply]
    exact coefficient_basis i j
  have hOrtho :
      Orthonormal ℂ (⇑F ∘ (β : Fin d → HilbertDual V)) := by
    rw [hF]
    have hon : Orthonormal ℂ (fun p : Fin d × Fin d => normalizedCoefficient ρ b p.1 p.2) :=
      normalizedCoefficientsOrthonormal (b := b) h
    exact hon.comp (fun i : Fin d => (i, j))
      (fun _ _ e => congrArg Prod.fst e)
  refine ⟨F.isometryOfOrthonormal (v := β.toBasis) β.orthonormal hOrtho, ?_, fun _ => rfl, ?_⟩
  · change F.range = Submodule.span ℂ (Set.range fun i => normalizedCoefficient ρ b i j)
    rw [range_eq_span_basis F β.toBasis]
    exact congrArg (fun f => Submodule.span ℂ (Set.range f)) hF
  · intro a ℓ
    change toL2 (coefficientFunction (d := d) ρ (functional (contragredient ρ a ℓ)) (b j)) =
      left a (toL2 (coefficientFunction (d := d) ρ (functional ℓ) (b j)))
    rw [hLeft]
    apply congrArg toL2
    ext g
    change (Real.sqrt (d : ℝ) : ℂ) * functional (contragredient ρ a ℓ) (ρ g (b j)) =
      (Real.sqrt (d : ℝ) : ℂ) * functional ℓ (ρ (a⁻¹ * g) (b j))
    rw [contragredientFormula, action_mul]

theorem rowCopy : Specs.GeoEleven.D03.MatrixBlockAction.rowCopyFor ρ b := by
  unfold Specs.GeoEleven.D03.MatrixBlockAction.rowCopyFor
  intro h right hRight i
  let F := rowMap (d := d) ρ (innerSL ℂ (b i))
  have hF : ⇑F ∘ (b : Fin d → V) = fun j => normalizedCoefficient ρ b i j :=
    funext fun j => coefficient_basis i j
  have hOrtho : Orthonormal ℂ (⇑F ∘ (b : Fin d → V)) := by
    rw [hF]
    have hon : Orthonormal ℂ (fun p : Fin d × Fin d => normalizedCoefficient ρ b p.1 p.2) :=
      normalizedCoefficientsOrthonormal (b := b) h
    exact hon.comp (fun j : Fin d => (i, j))
      (fun _ _ e => congrArg Prod.snd e)
  refine ⟨F.isometryOfOrthonormal (v := b.toBasis) b.orthonormal hOrtho, ?_, fun _ => rfl, ?_⟩
  · change F.range = Submodule.span ℂ (Set.range fun j => normalizedCoefficient ρ b i j)
    rw [range_eq_span_basis F b.toBasis]
    exact congrArg (fun f => Submodule.span ℂ (Set.range f)) hF
  · intro a v
    change toL2 (coefficientFunction (d := d) ρ (innerSL ℂ (b i)) (ρ a v)) =
      right a (toL2 (coefficientFunction (d := d) ρ (innerSL ℂ (b i)) v))
    rw [hRight]
    apply congrArg toL2
    ext g
    change (Real.sqrt (d : ℝ) : ℂ) * (innerSL ℂ (b i)) (ρ g (ρ a v)) =
      (Real.sqrt (d : ℝ) : ℂ) * (innerSL ℂ (b i)) (ρ (g * a) v)
    rw [action_mul]

/-- The column copy for the left regular representation on Haar L². -/
theorem leftRegular_column (h : ρ.IsIrreducible) (j : Fin d) :
    ∃ T : HilbertDual V →ₗᵢ[ℂ] BochnerTranslations.HaarL2 G ℂ,
      T.toLinearMap.range = columnBlock ρ b j ∧
      (∀ ℓ, T ℓ = toL2 (coefficientFunction (d := d) ρ (functional ℓ) (b j))) ∧
      (letI : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
       letI : CompleteSpace V := FiniteDimensional.complete ℂ V
       ∀ a ℓ, T (contragredient ρ a ℓ) = BochnerTranslations.leftRegular a (T ℓ)) :=
  columnCopy (b := b) h BochnerTranslations.leftRegular
    BochnerTranslations.leftRegular_continuousToL2 j

/-- The row copy for the right regular representation on Haar L². -/
theorem rightRegular_row (h : ρ.IsIrreducible) (i : Fin d) :
    ∃ T : V →ₗᵢ[ℂ] BochnerTranslations.HaarL2 G ℂ,
      T.toLinearMap.range = rowBlock ρ b i ∧
      (∀ v, T v = toL2 (coefficientFunction (d := d) ρ (innerSL ℂ (b i)) v)) ∧
      (∀ a v, T (ρ a v) = BochnerTranslations.rightRegular a (T v)) :=
  rowCopy (b := b) h BochnerTranslations.rightRegular
    BochnerTranslations.rightRegular_continuousToL2 i

end Blocks
end
end GeoEleven.D03.MatrixBlockAction
