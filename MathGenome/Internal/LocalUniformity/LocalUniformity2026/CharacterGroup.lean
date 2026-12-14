import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CharacterGroup
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterTest
import Batteries.Tactic.OpenPrivate

open Filter
open scoped RealInnerProductSpace Matrix

namespace LocalUniformity.CharacterGroup

open CharacterGroupSpec CharacterTestSpec SpGapsSpec SpGaussianSpec
universe u v w

noncomputable section

private def coordinates {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) : G.Algebra ≃ₗ[ℝ] Space d :=
  B.equivFun.trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv

private theorem norm_coordinates {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (x : G.Algebra) :
    ‖coordinates B x‖ = coordinateNorm B x := rfl

private theorem latticePoint_one {d : ℕ} (z : Indices d) :
    latticePoint (1 : Mat d) z = integerVector z := by
  simp [latticePoint]

open private law_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

private theorem abelian_log_mul (G : NilpotentLieGroup.{v,w})
    (hG : G.lowerCentral 2 = ⊥) (g h : G.G) :
    G.log (g * h) = G.log g + G.log h := by
  rw [Bch.coordinateLaw G 1 hG, law_one BchPolynomial.firstTerms]

private theorem abelian_log_inv (G : NilpotentLieGroup.{v,w})
    (hG : G.lowerCentral 2 = ⊥) (g : G.G) :
    G.log g⁻¹ = -G.log g := by
  have h := abelian_log_mul G hG g g⁻¹
  rw [mul_inv_cancel, ← (ExpDerivative.exponential G).1.1,
    (Bch.diffeomorphism G).1] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem abelian_log_orderedExponential {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (hG : G.lowerCentral 2 = ⊥) (b : Module.Basis (Fin d) ℝ G.Algebra)
    (x : Fin d → ℝ) :
    G.log (orderedExponential b x) = b.equivFun.symm x := by
  classical
  let f : G.G →* Multiplicative G.Algebra :=
    { toFun := fun g => Multiplicative.ofAdd (G.log g)
      map_one' := by
        change G.log 1 = 0
        rw [← (ExpDerivative.exponential G).1.1]
        exact (Bch.diffeomorphism G).1 0
      map_mul' := abelian_log_mul G hG }
  unfold orderedExponential
  have he := map_list_prod f (List.ofFn (fun j => G.exp (x j • b j)))
  change Multiplicative.ofAdd (G.log _) = _ at he
  apply Multiplicative.ofAdd.injective
  rw [he, List.map_ofFn]
  have hb (j : Fin d) : f (G.exp (x j • b j)) = Multiplicative.ofAdd (x j • b j) :=
    congrArg Multiplicative.ofAdd ((Bch.diffeomorphism G).1 _)
  change (List.ofFn (fun j => f (G.exp (x j • b j)))).prod = _
  simp_rw [hb]
  change (List.ofFn (Multiplicative.ofAdd ∘ (fun j => x j • b j))).prod = _
  rw [← List.map_ofFn, ← ofAdd_list_prod, List.sum_ofFn,
    b.equivFun_symm_apply]

/-- In adapted integral coordinates the logarithms of an abelian lattice
are exactly the standard integer lattice. -/
theorem abelian_lattice_coordinates {G : NilpotentLieGroup.{v,w}} {d k : ℕ}
    (hG : G.lowerCentral 2 = ⊥) {X : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis X d) (g : G.G) :
    g ∈ X.lattice ↔ ∃ z : Indices d, coordinates B.basis (G.log g) = integerVector z := by
  change g ∈ (X.lattice : Set G.G) ↔ _
  rw [← B.integral]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [abelian_log_orderedExponential hG]
    change (EuclideanSpace.equiv (Fin d) ℝ).symm
      (B.basis.equivFun (B.basis.equivFun.symm _)) = _
    rw [B.basis.equivFun.apply_symm_apply]
    rfl
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply (Bch.diffeomorphism G).2.1.injective
    rw [abelian_log_orderedExponential hG]
    apply (coordinates B.basis).injective
    rw [hz]
    change (EuclideanSpace.equiv (Fin d) ℝ).symm
      (B.basis.equivFun (B.basis.equivFun.symm _)) = _
    rw [B.basis.equivFun.apply_symm_apply]
    rfl

private theorem exp_basis_mem_lattice {G : NilpotentLieGroup.{v,w}} {d k : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (j : Fin d) :
    G.exp (B.basis j) ∈ X.lattice := by
  change G.exp (B.basis j) ∈ (X.lattice : Set G.G)
  rw [← B.integral]
  refine ⟨Pi.single j (1 : ℤ), ?_⟩
  classical
  let f : Fin d → G.G := fun i => G.exp ((((Pi.single j (1 : ℤ) : Fin d → ℤ) i : ℤ) : ℝ) • B.basis i)
  change (List.ofFn f).prod = _
  have hf (i : Fin d) : f i = if i = j then G.exp (B.basis j) else 1 := by
    by_cases hi : i = j
    · subst i
      simp [f]
    · simp [f, hi, (ExpDerivative.exponential G).1.1]
  rw [show f = _ from funext hf, List.ofFn_eq_map]
  have hj := List.mem_finRange j
  have hn := List.nodup_finRange d
  generalize List.finRange d = l at *
  induction l with
  | nil => simp at hj
  | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [ite_eq_left rfl]
        have htail : List.map (fun i => if i = j then G.exp (B.basis j) else 1) l =
            List.replicate l.length 1 := by
          apply List.map_eq_replicate_iff.mpr
          intro y hy
          have hne : y ≠ j := fun h => (List.nodup_cons.mp hn).1 (h ▸ hy)
          simp [hne]
        simp [htail]
      · have hne : i ≠ j := fun h => (List.nodup_cons.mp hn).1 (h.symm ▸ hj)
        rw [ite_eq_right hne, one_mul, ih hj (List.nodup_cons.mp hn).2]


private theorem pullback_character {G : NilpotentLieGroup.{v,w}} {d a k : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (P : G.Algebra →ₗ[ℝ] Space a) (hP : Function.Surjective P)
    (hbracket : ∀ x y : G.Algebra, P ⁅x, y⁆ = 0)
    (hlattice : ∀ g ∈ X.lattice, ∃ z : Indices a, P (G.log g) = integerVector z)
    (χ : Space a) (hχ : χ ≠ 0) (hint : IsCharacter (1 : Mat a) χ)
    (R : ℝ) (hOne : 1 ≤ R) (hR : ∀ j, ‖χ‖ * ‖P (B.basis j)‖ ≤ R) :
    ∃ ψ : G.Algebra →ₗ[ℝ] ℝ, ψ ≠ 0 ∧ IsHorizontalCharacter X.lattice ψ ∧
      (∀ j, ∃ q : ℚ, (q : ℝ) = ψ (B.basis j) ∧ (RationalOpsSpec.height q : ℝ) ≤ R) ∧
      ∀ x, ψ x = inner ℝ χ (P x) := by
  let ψ := (innerSL ℝ χ).toLinearMap.comp P
  have heval (x) : ψ x = inner ℝ χ (P x) := rfl
  have hne : ψ ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := hP χ
    have he := heval x
    rw [hx, hz, LinearMap.zero_apply] at he
    exact hχ (inner_self_eq_zero.mp he.symm)
  have hhor : IsHorizontalCharacter X.lattice ψ := by
    refine ⟨fun x y => by rw [heval, hbracket, inner_zero_right], ?_⟩
    intro g hg
    obtain ⟨z, hz⟩ := hlattice g hg
    simpa only [heval, hz, latticePoint_one] using hint z
  refine ⟨ψ, hne, hhor, ?_, heval⟩
  intro j
  obtain ⟨n, hn⟩ := hhor.2 (G.exp (B.basis j)) (exp_basis_mem_lattice B j)
  rw [(Bch.diffeomorphism G).1] at hn
  refine ⟨(n : ℚ), by simpa using hn.symm, ?_⟩
  have hab := (abs_real_inner_le_norm χ (P (B.basis j))).trans (hR j)
  rw [← heval, hn, ← Int.cast_abs, Int.abs_eq_natAbs] at hab
  simpa [RationalOpsSpec.height, Nat.cast_max] using max_le hab hOne

/-- Jacobi gives the factorization through the horizontal space when the
adjoint map has central image. -/
theorem bracket_derived_zero {L : Type v} [LieRing L] {V : L}
    (hV : ∀ x y : L, ⁅⁅V, x⁆, y⁆ = 0) (x y : L) :
    ⁅V, ⁅x, y⁆⁆ = 0 := by
  rw [leibniz_lie, hV x y, ← lie_skew x ⁅V, y⁆, hV y x, neg_zero, add_zero]

/-- A real specialization of a rational generalized inverse gives a kernel
representative, together with the same bounded correction map. -/
theorem rational_matrix_kernel_correction {p d M : ℕ} (A : Matrix (Fin p) (Fin d) ℚ)
    (hM : 1 ≤ M) (hA : RationalOpsSpec.MatrixBounded M A) :
    ∃ J : Matrix (Fin d) (Fin p) ℚ,
      RationalOpsSpec.MatrixBounded (RationalOpsSpec.inverseBound d M) J ∧
      ∀ x : Fin d → ℝ,
        x - (J.map (Rat.castHom ℝ)) *ᵥ ((A.map (Rat.castHom ℝ)) *ᵥ x) ∈
          LinearMap.ker (A.map (Rat.castHom ℝ)).mulVecLin := by
  obtain ⟨J, hJ, hAJA, _⟩ := RationalOps.section A M hM hA
  refine ⟨J, by simpa using hJ, fun x => ?_⟩
  have h := congrArg (fun B : Matrix (Fin p) (Fin d) ℚ => B.map (Rat.castHom ℝ)) hAJA
  rw [Matrix.map_mul, Matrix.map_mul] at h
  change A.map (Rat.castHom ℝ) *ᵥ (x - J.map (Rat.castHom ℝ) *ᵥ
    (A.map (Rat.castHom ℝ) *ᵥ x)) = 0
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, sub_self]

private theorem matrix_one_toEuclideanLin (d : ℕ) :
    (1 : Mat d).toEuclideanLin = LinearMap.id := by
  ext x j
  simp [Matrix.toEuclideanLin]

/-- A realization of the horizontal quotient in Euclidean lattice
coordinates, with an additive logarithmic projection. -/
structure HorizontalCoordinates {k : ℕ} {G : NilpotentLieGroup.{v,w}}
    (X : FilteredNilmanifold G k) (a : ℕ) where
  project : G.Algebra →ₗ[ℝ] Space a
  surjective : Function.Surjective project
  bracket_zero : ∀ x y : G.Algebra, project ⁅x, y⁆ = 0
  log_mul : ∀ g h : G.G, project (G.log (g * h)) = project (G.log g) + project (G.log h)
  integrality : ∀ g ∈ X.lattice, ∃ z : Indices a, project (G.log g) = integerVector z

private theorem HorizontalCoordinates.project_defect {k a n : ℕ} {G : NilpotentLieGroup.{v,w}}
    {X : FilteredNilmanifold G k} (P : HorizontalCoordinates X a)
    (N : ℝ) (z : Fin n → ℝ) (c ε U : ℝ) (W : G.Algebra)
    (γ : Record n → G.G) (e : Record n) :
    P.project (logDefect N z c ε U W γ e) =
      normalizedGap N z c ε U e • P.project W - P.project (G.log (γ e)) := by
  have hz : P.project (G.log (1 : G.G)) = 0 := by
    have hlog : G.log (1 : G.G) = (0 : G.Algebra) := by
      rw [← (ExpDerivative.exponential G).1.1]
      exact (Bch.diffeomorphism G).1 0
    rw [hlog]
    exact P.project.map_zero
  have hi : P.project (G.log (γ e)⁻¹) = -P.project (G.log (γ e)) := by
    have h := P.log_mul (γ e) (γ e)⁻¹
    rw [mul_inv_cancel, hz] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  rw [logDefect, P.log_mul, (Bch.diffeomorphism G).1, map_smul, hi, sub_eq_add_neg]

/-- Apply the frozen F.1 premise in the horizontal coordinates.
The lattice matrix is the identity because the coordinates use a basis
of the projected lattice. -/
theorem horizontal_test (hf : characterTestStatement.{u}) (a : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (m D : ℕ) (Δ b C K H p : ℝ),
      1 ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta →
      1 ≤ b → C₀ ≤ C → 1 ≤ K → 0 ≤ H → 0 ≤ p →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type u} (l : Filter ι) (N T r c ε U : ι → ℝ)
      (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
      (E : (i : ι) → Finset (Record (n i)))
      (G : ι → NilpotentLieGroup.{v,w}) (k d : ℕ)
      (X : (i : ι) → FilteredNilmanifold (G i) k)
      (B : (i : ι) → AdaptedIntegralBasis (X i) d)
      (P : (i : ι) → HorizontalCoordinates (X i) a)
      (W : (i : ι) → (G i).Algebra) (γ : (i : ι) → Record (n i) → (G i).G)
      (M : ι → Space a →L[ℝ] Space m),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T →
      (∀ᶠ i in l,
        1 ≤ Real.log (N i) ∧
        IsCharacterTestList D K (N i) (T i) (r i) (z i) (c i) (ε i) (U i) (E i) ∧
        ‖(P i).project (W i)‖ ≤ N i ^ H ∧ ‖M i‖ ≤ N i ^ H ∧
        (∀ j, ‖(P i).project ((B i).basis j)‖ ≤ Real.log (N i) ^ p) ∧
        ∀ e ∈ E i, γ i e ∈ (X i).lattice ∧
          let x := (P i).project (logDefect (N i) (z i) (c i) (ε i) (U i) (W i) (γ i) e)
          ‖x‖ + ‖M i x‖ ≤ Real.log (N i) ^ b) →
      ∀ᶠ i in l,
        let S := Real.log (N i)
        let Q := S ^ (C * (1 + b + (SpScaleSpec.a0 D : ℝ) + (SpScaleSpec.A1 D : ℝ)))
        ‖M i‖ ≤ Q ∨
        ∃ χ : (G i).Algebra →ₗ[ℝ] ℝ, χ ≠ 0 ∧ IsHorizontalCharacter (X i).lattice χ ∧
          (∀ j : Fin d, ∃ q : ℚ, (q : ℝ) = χ ((B i).basis j) ∧
            (RationalOpsSpec.height q : ℝ) ≤ Q * S ^ p) ∧
          |χ (W i)| ≤ K₁ * (U i / r i) ∧
          ∀ e ∈ E i,
            |χ (logDefect (N i) (z i) (c i) (ε i) (U i) (W i) (γ i) e)| ≤
              K₂ * Real.sqrt (Real.log S) := by
  classical
  obtain ⟨C₀, hC₀, ha⟩ := hf a
  refine ⟨C₀, hC₀, ?_⟩
  intro m D Δ b C K H p hD hΔ hΔ₀ hb hC hK hH hp
  obtain ⟨K₁, K₂, hK₁, hK₂, hF⟩ := ha m D Δ b C K H hD hΔ hΔ₀ hb hC hK hH
  refine ⟨K₁, K₂, hK₁, hK₂, ?_⟩
  intro ι l N T r c ε U n z E G k d X B P W γ M hN hGram hData
  let index (i : ι) (e : Record (n i)) : Indices a :=
    if h : γ i e ∈ (X i).lattice then Classical.choose ((P i).integrality (γ i e) h)
    else 0
  have hindex (i : ι) (e : Record (n i)) (h : γ i e ∈ (X i).lattice) :
      (P i).project ((G i).log (γ i e)) = integerVector (index i e) := by
    change _ = integerVector (if hh : γ i e ∈ (X i).lattice then Classical.choose ((P i).integrality (γ i e) hh) else 0)
    rw [dite_eq_left h]
    exact Classical.choose_spec ((P i).integrality (γ i e) h)
  have hDef (i : ι) (e : Record (n i)) (h : γ i e ∈ (X i).lattice) :
      (P i).project (logDefect (N i) (z i) (c i) (ε i) (U i) (W i) (γ i) e) =
        defect (N i) (z i) (c i) (ε i) (U i) 1 ((P i).project (W i)) (index i) e := by
    rw [(P i).project_defect, defect, hindex i e h, latticePoint_one]
  have hI : ‖(1 : Mat a).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    rw [matrix_one_toEuclideanLin]
    exact ContinuousLinearMap.norm_id_le
  have hRes := hF l N T r c ε U n z E (fun _ => 1)
    (fun i => (P i).project (W i)) M index hN hGram (by
    filter_upwards [hData] with i hi
    obtain ⟨hS, hlist, hw, hm, _, he⟩ := hi
    have hbS := Real.one_le_rpow hS (by linarith : 0 ≤ b)
    refine ⟨hlist, by simp, hI.trans hbS, ?_, hw, hm, ?_⟩
    · simpa using hI.trans hbS
    · intro e hem
      obtain ⟨hγ, hh⟩ := he e hem
      dsimp only at hh ⊢
      rwa [← hDef i e hγ])
  filter_upwards [hData, hRes] with i hi hr
  obtain ⟨hS, _, _, _, hPnorm, he⟩ := hi
  rcases hr with hm | ⟨χ, hχ, hint, hnorm, hw, hall⟩
  · exact Or.inl hm
  · right
    obtain ⟨ψ, hψ, hhor, hheight, hval⟩ :=
      pullback_character (B i) (P i).project (P i).surjective (P i).bracket_zero
        (P i).integrality χ hχ hint _
        (one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow hS (mul_nonneg (hC₀.le.trans hC) (by positivity))) (Real.one_le_rpow hS hp)) (fun j =>
          mul_le_mul hnorm (hPnorm j) (norm_nonneg _) (by positivity))
    refine ⟨ψ, hψ, hhor, hheight, ?_, ?_⟩
    · simpa only [hval] using hw
    · intro e hem
      rw [hval, hDef i e (he e hem).1]
      exact hall e hem

private theorem bracket_mem_lowerCentral_two (G : NilpotentLieGroup.{v,w})
    (x y : G.Algebra) : ⁅x, y⁆ ∈ G.lowerCentral 2 := by
  change ⁅x, y⁆ ∈ LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra 1
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

private theorem span_basis_brackets {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) :
    Submodule.span ℝ (Set.range (fun ij : Fin d × Fin d => ⁅b ij.1, b ij.2⁆)) =
      (G.lowerCentral 2).toSubmodule := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact bracket_mem_lowerCentral_two G (b i) (b j)
  · change (LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra 1).toSubmodule ≤ _
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, _, rfl⟩
    let J := Submodule.span ℝ (Set.range (fun ij : Fin d × Fin d => ⁅b ij.1, b ij.2⁆))
    change ⁅x, y⁆ ∈ J
    have hX : ∀ i : Fin d, ⁅b i, y⁆ ∈ J := by
      intro i
      have hsum : ⁅b i, y⁆ = ∑ j, b.repr y j • ⁅b i, b j⁆ := by
        simpa only [map_sum, map_smul, LieModule.toEnd_apply_apply] using
          (congrArg (LieModule.toEnd ℝ G.Algebra G.Algebra (b i)) (b.sum_repr y)).symm
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j), rfl⟩)
    let Fy : G.Algebra →ₗ[ℝ] G.Algebra :=
      { toFun := fun x => ⁅x, y⁆
        map_add' := fun _ _ => add_lie _ _ _
        map_smul' := fun _ _ => smul_lie _ _ _ }
    have hx := congrArg Fy (b.sum_repr x)
    rw [map_sum] at hx
    simp only [map_smul] at hx
    change (∑ i, b.repr x i • ⁅b i, y⁆) = ⁅x, y⁆ at hx
    rw [← hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hX i)

/-- The first derived ideal has a rational basis drawn from the brackets
of basis elements, so its input height need not be increased. -/
theorem rational_derived_basis {G : NilpotentLieGroup.{v,w}} {d M : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (hb : ChartSpec.RationalBasis b M) :
    ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (G.lowerCentral 2)),
      ∀ i j, RationalEntryHeightAtMost (b.repr (a i : G.Algebra) j) M := by
  classical
  let I := G.lowerCentral 2
  let f : Fin (d * d) → I := fun t =>
    let (i,j) := finProdFinEquiv.symm t
    ⟨⁅b i, b j⁆, bracket_mem_lowerCentral_two G (b i) (b j)⟩
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    let incl := I.toSubmodule.subtype
    apply Submodule.map_injective_of_injective (f := incl) Subtype.val_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    refine Eq.trans (congrArg (Submodule.span ℝ) ?_) (span_basis_brackets b)
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨finProdFinEquiv.symm t, rfl⟩
    · rintro ⟨ij, rfl⟩
      refine ⟨f (finProdFinEquiv ij), ⟨_, rfl⟩, ?_⟩
      change (f (finProdFinEquiv ij) : G.Algebra) = _
      unfold f
      rw [finProdFinEquiv.symm_apply_apply]
  obtain ⟨e, p, a, _, ha, _⟩ := GridsInducedCoordinates.orderedBasisOfSurjective f hspan
  refine ⟨e, a, fun i j => ?_⟩
  rw [ha]
  exact hb _ _ _

/-- A surjective Lie morphism with the derived ideal as kernel makes the
target Lie algebra abelian. -/
private theorem abelian_of_kernel_derived {G P : NilpotentLieGroup.{v,w}}
    (L : G.Algebra →ₗ⁅ℝ⁆ P.Algebra) (hL : Function.Surjective L)
    (hKer : L.toLinearMap.ker = (G.lowerCentral 2).toSubmodule) :
    P.lowerCentral 2 = ⊥ := by
  change LieModule.lowerCentralSeries ℝ P.Algebra P.Algebra 1 = ⊥
  rw [← LieIdeal.lowerCentralSeries_map_eq 1 hL, LieIdeal.map_eq_bot_iff]
  intro x hx
  have hk : x ∈ L.toLinearMap.ker := hKer ▸ hx
  exact hk

/-- Construct horizontal coordinates from the actual projected lattice
of the abelianization. The projection and lifting matrices in the
reference quotient basis retain their height bounds. -/
theorem horizontal_coordinates_from_grids (s k : ℕ) :
    ∃ C : ℕ, ∀ {G : NilpotentLieGroup.{v,w}} {d M : ℕ}
      {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d),
      G.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∃ (a : ℕ) (P : NilpotentLieGroup.{v,w}) (Y : FilteredNilmanifold P k)
        (A : AdaptedIntegralBasis Y a) (b : Module.Basis (Fin a) ℝ P.Algebra)
        (L : G.Algebra →ₗ⁅ℝ⁆ P.Algebra) (J : P.Algebra →ₗ[ℝ] G.Algebra)
        (Q : HorizontalCoordinates X a),
        a ≤ d ∧ Q.project = (coordinates A.basis).toLinearMap.comp L.toLinearMap ∧
        L.toLinearMap.ker = (G.lowerCentral 2).toSubmodule ∧ Function.RightInverse J L ∧
        let H := GridsSpec.budget d M C
        GridsSpec.BoundedChange b A.basis H ∧
        (∀ i j, RationalEntryHeightAtMost (b.repr (L (B.basis i)) j) H) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (b i)) j) H) := by
  classical
  obtain ⟨C, hC⟩ := Grids.quotientGrids.{v,w} s k
  refine ⟨C, ?_⟩
  intro G d M X B hs hM hB
  obtain ⟨e, a, ha⟩ := rational_derived_basis B.basis hB
  obtain ⟨U, hn, _, _, _, P, Y, f, L, J, r, b, hr, _, _, _, hker, hJL, hexp, _,
    hlat, _, hL, hJ, _, _, _, A, hAB, _⟩ :=
      hC G d M X B (G.lowerCentral 2) e a hs hM hB ha
  let g : G.G →* P.G := f.symm.toMonoidHom.comp (QuotientGroup.mk' U)
  have hExp (x : G.Algebra) : g (G.exp x) = P.exp (L x) :=
    f.symm_apply_eq.mpr (hexp x).symm
  have hLog (x : G.G) : P.log (g x) = L (G.log x) := by
    conv_lhs => rw [← (Bch.diffeomorphism G).2.1 x]
    rw [hExp, (Bch.diffeomorphism P).1]
  have hsurj : Function.Surjective L := hJL.surjective
  have hab := abelian_of_kernel_derived L hsurj hker
  let Q : HorizontalCoordinates X r :=
    { project := (coordinates A.basis).toLinearMap.comp L.toLinearMap
      surjective := (coordinates A.basis).surjective.comp hsurj
      bracket_zero := by
        intro x y
        have hx : ⁅x, y⁆ ∈ L.toLinearMap.ker := hker.symm ▸ bracket_mem_lowerCentral_two G x y
        change (coordinates A.basis) (L ⁅x, y⁆) = 0
        have hz : L ⁅x, y⁆ = 0 := hx
        rw [hz, map_zero]
      log_mul := by
        intro a b
        change (coordinates A.basis) (L (G.log (a * b))) =
          (coordinates A.basis) (L (G.log a)) + (coordinates A.basis) (L (G.log b))
        rw [← hLog, ← hLog, ← hLog, map_mul, abelian_log_mul P hab, map_add]
      integrality := by
        intro x hx
        have hx' : g x ∈ Y.lattice := by
          have hmem : f (g x) ∈ Y.lattice.map f.toMonoidHom := by
            rw [hlat]
            exact ⟨x, hx, (f.apply_symm_apply _).symm⟩
          obtain ⟨y, hy, hey⟩ := hmem
          exact f.injective hey ▸ hy
        obtain ⟨z, hz⟩ := (abelian_lattice_coordinates hab A (g x)).mp hx'
        exact ⟨z, by simpa [hLog] using hz⟩ }
  exact ⟨r, P, Y, A, b, L, J, Q, hr, rfl, hker, hJL, hAB, hL, hJ⟩

/-- The central-valued adjoint of a vector factors through the horizontal
coordinates obtained from the derived quotient. -/
theorem factor_adjoint {G : NilpotentLieGroup.{v,w}} {a k : ℕ}
    {X : FilteredNilmanifold G k} (Q : HorizontalCoordinates X a)
    (hker : Q.project.ker = (G.lowerCentral 2).toSubmodule)
    (V : G.Algebra) (hV : ∀ x y : G.Algebra, ⁅⁅V, x⁆, y⁆ = 0) :
    ∃ M : Space a →ₗ[ℝ] G.Algebra, ∀ x : G.Algebra, M (Q.project x) = ⁅V, x⁆ := by
  let A : G.Algebra →ₗ[ℝ] G.Algebra := LieModule.toEnd ℝ G.Algebra G.Algebra V
  have hA : Q.project.ker ≤ A.ker := by
    rw [hker]
    change (LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra 1).toSubmodule ≤ _
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, _, rfl⟩
    exact LinearMap.mem_ker.mpr (bracket_derived_zero hV x y)
  exact ⟨LinearMap.liftOfSurjective Q.surjective ⟨A, hA⟩,
    fun x => LinearMap.equivOfSurjective_apply _ hA⟩

/-- The central alternative holds with zero error if the group is abelian. -/
theorem abelian_central_alternative {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (hG : G.lowerCentral 2 = ⊥) (B : Module.Basis (Fin d) ℝ G.Algebra)
    (W : G.Algebra) {R : ℝ} (hR : 0 ≤ R) :
    ∃ V : G.Algebra, (∀ x : G.Algebra, ⁅V, x⁆ = 0) ∧ coordinateNorm B (W - V) ≤ R := by
  refine ⟨W, ?_, ?_⟩
  · intro x
    have hx := bracket_mem_lowerCentral_two G W x
    simpa [hG] using hx
  · simpa [coordinateNorm] using hR

private theorem coordinate_le_norm {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (x : G.Algebra) (i : Fin d) :
    ‖b.repr x i‖ ≤ coordinateNorm b x :=
  PiLp.norm_apply_le (coordinates b x) i

private theorem coordinateNorm_le_of_entries {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (x : G.Algebra) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ i, ‖b.repr x i‖ ≤ R) :
    coordinateNorm b x ≤ Real.sqrt d * R := by
  rw [← norm_coordinates, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    ∑ i, ‖coordinates b x i‖ ^ 2 ≤ ∑ _i : Fin d, R ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = _ := by simp [nsmul_eq_mul]

/-- The rational matrix of the adjoint evaluation on a coordinate basis.
The coordinates of its output are indexed by the vector evaluated and
then the corresponding output coordinate. -/
theorem adjoint_coordinate_matrix {G : NilpotentLieGroup.{v,w}} {d M : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (hb : ChartSpec.RationalBasis b M) :
    ∃ A : Matrix (Fin (d*d)) (Fin d) ℚ, RationalOpsSpec.MatrixBounded M A ∧
      ∀ (x : G.Algebra) (j k : Fin d),
        ((A.map (Rat.castHom ℝ)) *ᵥ b.equivFun x) (finProdFinEquiv (j,k)) =
          b.repr ⁅x, b j⁆ k := by
  classical
  choose q hq hh using hb
  let A : Matrix (Fin (d*d)) (Fin d) ℚ := fun t i =>
    q i (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  refine ⟨A, fun t i => ?_, ?_⟩
  · exact_mod_cast hh i (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  · intro x j k
    let F : G.Algebra →ₗ[ℝ] ℝ :=
      { toFun := fun x => b.repr ⁅x, b j⁆ k
        map_add' := fun _ _ => by simp [add_lie]
        map_smul' := fun c x => by simp [smul_lie] }
    have hx := congrArg F (b.sum_repr x)
    rw [map_sum] at hx
    simp only [map_smul] at hx
    change ∑ i, b.repr x i * b.repr ⁅b i, b j⁆ k = b.repr ⁅x, b j⁆ k at hx
    rw [← hx]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change (q i (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2 : ℝ) * b.repr x i = _
    rw [finProdFinEquiv.symm_apply_apply, hq, mul_comm]

/-- Controlled distance to the Lie centre using the rational generalized
inverse of the adjoint coordinate matrix. -/
theorem distance_to_centre {G : NilpotentLieGroup.{v,w}} {d M : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (hM : 1 ≤ M) (hb : ChartSpec.RationalBasis b M)
    (x : G.Algebra) {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ j : Fin d, coordinateNorm b ⁅x, b j⁆ ≤ R) :
    ∃ z : G.Algebra, (∀ y : G.Algebra, ⁅z, y⁆ = 0) ∧
      coordinateNorm b (x - z) ≤
        Real.sqrt d * ((d * d : ℕ) : ℝ) * RationalOpsSpec.inverseBound d M * R := by
  classical
  obtain ⟨A, hA, hAb⟩ := adjoint_coordinate_matrix b hb
  obtain ⟨J, hJ, hcorr⟩ := rational_matrix_kernel_correction A hM hA
  let u := (A.map (Rat.castHom ℝ)) *ᵥ b.equivFun x
  let y := (J.map (Rat.castHom ℝ)) *ᵥ u
  let z := b.equivFun.symm (b.equivFun x - y)
  have hz : b.equivFun z = b.equivFun x - y := b.equivFun.apply_symm_apply _
  have hzero : (A.map (Rat.castHom ℝ)) *ᵥ b.equivFun z = 0 := by
    rw [hz]
    exact hcorr (b.equivFun x)
  have hzb (j : Fin d) : ⁅z, b j⁆ = 0 := by
    apply b.equivFun.injective
    ext k
    have hh := hAb z j k
    rw [hzero] at hh
    change b.repr ⁅z, b j⁆ k = b.repr 0 k
    simpa only [map_zero, Finsupp.zero_apply, Pi.zero_apply] using hh.symm
  have hu : ‖u‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro t
    obtain ⟨⟨j,k⟩, rfl⟩ := finProdFinEquiv.surjective t
    change ‖((A.map (Rat.castHom ℝ)) *ᵥ b.equivFun x) (finProdFinEquiv (j,k))‖ ≤ R
    rw [hAb]
    exact (coordinate_le_norm b _ k).trans (hx j)
  have hy : ‖y‖ ≤ ((d * d : ℕ) : ℝ) * RationalOpsSpec.inverseBound d M * R := by
    have hh := RationalOps.realSize J (RationalOpsSpec.inverseBound d M) hJ u
    simp only [Fintype.card_fin] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  refine ⟨z, ?_, ?_⟩
  · intro t
    let F := LieModule.toEnd ℝ G.Algebra G.Algebra z
    have hF : F = 0 := by
      apply b.ext
      exact fun i => hzb i
    exact LinearMap.congr_fun hF t
  · rw [mul_assoc, mul_assoc]
    apply coordinateNorm_le_of_entries b _ (by positivity)
    intro i
    have hc : b.equivFun (x - z) = y := by rw [map_sub, hz, sub_sub_cancel]
    have he : b.repr (x - z) i = y i := congrFun hc i
    rw [he]
    exact (norm_le_pi_norm y i).trans (by simpa only [mul_assoc] using hy)

/-- A realized quotient and a linear section, with the actual lattice image. -/
structure QuotientData {G P : NilpotentLieGroup.{v,w}} {k : ℕ}
    (X : FilteredNilmanifold G k) (Y : FilteredNilmanifold P k) where
  groupMap : G.G →* P.G
  lieMap : G.Algebra →ₗ⁅ℝ⁆ P.Algebra
  lift : P.Algebra →ₗ[ℝ] G.Algebra
  rightInverse : Function.RightInverse lift lieMap
  mapExp : ∀ x, groupMap (G.exp x) = P.exp (lieMap x)
  mapLattice : X.lattice.map groupMap = Y.lattice

namespace QuotientData

variable {G P : NilpotentLieGroup.{v,w}} {k : ℕ}
  {X : FilteredNilmanifold G k} {Y : FilteredNilmanifold P k} (Q : QuotientData X Y)

theorem mapLog (g : G.G) : P.log (Q.groupMap g) = Q.lieMap (G.log g) := by
  conv_lhs => rw [← (Bch.diffeomorphism G).2.1 g]
  rw [Q.mapExp, (Bch.diffeomorphism P).1]

theorem lattice_mem {g : G.G} (hg : g ∈ X.lattice) :
    Q.groupMap g ∈ Y.lattice :=
  Q.mapLattice ▸ Subgroup.mem_map_of_mem Q.groupMap hg

theorem map_logDefect {n : ℕ} (N : ℝ) (z : Fin n → ℝ) (c ε U : ℝ)
    (W : G.Algebra) (γ : Record n → G.G) (e : Record n) :
    Q.lieMap (logDefect N z c ε U W γ e) =
      logDefect N z c ε U (Q.lieMap W) (fun e => Q.groupMap (γ e)) e := by
  rw [logDefect, ← Q.mapLog, map_mul, Q.mapExp, map_smul, map_inv, logDefect]

theorem pullback {χ : P.Algebra →ₗ[ℝ] ℝ}
    (hχ : χ ≠ 0) (hχY : IsHorizontalCharacter Y.lattice χ) :
    χ.comp Q.lieMap.toLinearMap ≠ 0 ∧
      IsHorizontalCharacter X.lattice (χ.comp Q.lieMap.toLinearMap) := by
  constructor
  · intro h
    apply hχ
    ext x
    have hx := LinearMap.congr_fun h (Q.lift x)
    change χ (Q.lieMap (Q.lift x)) = 0 at hx
    change χ x = 0
    simpa only [Q.rightInverse x] using hx
  · refine ⟨?_, ?_⟩
    · intro x y
      change χ (Q.lieMap ⁅x, y⁆) = 0
      rw [LieHom.map_lie]
      exact hχY.1 _ _
    · intro g hg
      change ∃ a : ℤ, χ (Q.lieMap (G.log g)) = (a : ℝ)
      rw [← Q.mapLog]
      exact hχY.2 _ (Q.lattice_mem hg)

/-- Lift a central vector in the quotient with an error equal to the lift
of the difference. The resulting adjoint takes values in the kernel. -/
theorem lift_central_approximation (W : G.Algebra) (Z : P.Algebra)
    (hZ : ∀ y : P.Algebra, ⁅Z, y⁆ = 0) :
    ∃ V : G.Algebra,
      W - V = Q.lift (Q.lieMap W - Z) ∧
      ∀ y : G.Algebra, ⁅V, y⁆ ∈ Q.lieMap.toLinearMap.ker := by
  let V := W - Q.lift (Q.lieMap W - Z)
  have hV : Q.lieMap V = Z := by
    change Q.lieMap (W - Q.lift (Q.lieMap W - Z)) = Z
    rw [map_sub, Q.rightInverse (Q.lieMap W - Z), sub_sub_cancel]
  refine ⟨V, sub_sub_cancel _ _, ?_⟩
  intro y
  change Q.lieMap ⁅V, y⁆ = 0
  rw [LieHom.map_lie, hV, hZ]

end QuotientData

private theorem mem_centre_iff {G : NilpotentLieGroup.{v,w}} (x : G.Algebra) :
    x ∈ LieAlgebra.center ℝ G.Algebra ↔ ∀ y : G.Algebra, ⁅x, y⁆ = 0 := by
  change x ∈ LieModule.maxTrivSubmodule ℝ G.Algebra G.Algebra ↔ _
  rw [LieModule.mem_maxTrivSubmodule]
  simp only [← lie_skew x, neg_eq_zero]

private theorem central_iff_adjoint_test {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra)
    (A : Matrix (Fin (d*d)) (Fin d) ℚ)
    (hA : ∀ (x : G.Algebra) (j k : Fin d),
      ((A.map (Rat.castHom ℝ)) *ᵥ b.equivFun x) (finProdFinEquiv (j,k)) =
        b.repr ⁅x, b j⁆ k) (x : G.Algebra) :
    x ∈ LieAlgebra.center ℝ G.Algebra ↔ (A.map (Rat.castHom ℝ)) *ᵥ b.equivFun x = 0 := by
  rw [mem_centre_iff]
  constructor
  · intro hx
    ext t
    obtain ⟨⟨j,k⟩, rfl⟩ := finProdFinEquiv.surjective t
    rw [hA, hx (b j), map_zero]
    rfl
  · intro hx y
    let f := LieModule.toEnd ℝ G.Algebra G.Algebra x
    have hzero : f = 0 := by
      apply b.ext
      intro j
      change ⁅x, b j⁆ = 0
      apply b.equivFun.injective
      ext k
      have h := hA x j k
      rw [hx] at h
      change b.repr ⁅x, b j⁆ k = b.repr 0 k
      simpa only [map_zero, Finsupp.zero_apply, Pi.zero_apply] using h.symm
    exact LinearMap.congr_fun hzero y

/-- A basis of the centre with height bounded by the rational projection
onto the kernel of the adjoint coordinate matrix. -/
theorem rational_centre_basis {G : NilpotentLieGroup.{v,w}} {d M : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (hM : 1 ≤ M) (hb : ChartSpec.RationalBasis b M) :
    ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (LieAlgebra.center ℝ G.Algebra)),
      ∀ i j, RationalEntryHeightAtMost (b.repr (a i : G.Algebra) j)
        (2 * (RationalOpsSpec.sumBound (d*d)
          (RationalOpsSpec.inverseBound d M * M)) : ℕ) := by
  classical
  obtain ⟨A, hA, hAb⟩ := adjoint_coordinate_matrix b hb
  obtain ⟨J, hJ, hcorr⟩ := rational_matrix_kernel_correction A hM hA
  let Z := LieAlgebra.center ℝ G.Algebra
  let T := RationalOpsSpec.inverseBound d M
  let AR := A.map (Rat.castHom ℝ)
  let JR := J.map (Rat.castHom ℝ)
  let f : (Fin d → ℝ) →ₗ[ℝ] G.Algebra :=
    b.equivFun.symm.toLinearMap.comp (LinearMap.id - JR.mulVecLin.comp AR.mulVecLin)
  have hf (x : Fin d → ℝ) : b.equivFun (f x) = x - JR *ᵥ (AR *ᵥ x) :=
    b.equivFun.apply_symm_apply _
  have hZ (x : Fin d → ℝ) : f x ∈ Z := by
    apply (central_iff_adjoint_test b A hAb _).mpr
    rw [hf]
    exact hcorr x
  let v : Fin d → Z := fun i => ⟨f (Pi.single i 1), hZ _⟩
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    intro z _
    have hz : f (b.equivFun z.val) = z.val := by
      apply b.equivFun.injective
      rw [hf, (central_iff_adjoint_test b A hAb _).mp z.property,
        Matrix.mulVec_zero, sub_zero]
    have huv : (∑ i, b.repr z.val i • (Pi.single i 1 : Fin d → ℝ)) = b.equivFun z.val := by
      ext j
      simp [Pi.single_apply]
    have hs : ∑ i, b.repr z.val i • v i = z := by
      apply Subtype.val_injective
      change Z.toSubmodule.subtype (∑ i, b.repr z.val i • v i) = z.val
      rw [map_sum]
      simp only [map_smul]
      change ∑ i, b.repr z.val i • f (Pi.single i 1) = z.val
      simp_rw [← map_smul]
      rw [← map_sum, huv, hz]
    rw [← hs]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨e, p, a, _, ha, _⟩ := GridsInducedCoordinates.orderedBasisOfSurjective v hspan
  have hT : 1 ≤ T := by
    unfold T RationalOpsSpec.inverseBound RationalOpsSpec.detBound
    exact Nat.succ_le_of_lt (by positivity)
  have hJA := RationalOps.matrixProduct J A T M hT hM hJ hA
  have castJA : (J * A).map (Rat.castHom ℝ) = JR * AR := Matrix.map_mul
  refine ⟨e, a, fun i j => ?_⟩
  let K : Matrix (Fin d) (Fin d) ℚ := 1 - J * A
  refine ⟨K j (p i), ?_, ?_⟩
  · rw [ha]
    have hcoord := congrFun (hf (Pi.single (p i) (1 : ℝ))) j
    change b.repr (v (p i) : G.Algebra) j = _ at hcoord
    rw [hcoord]
    simp only [K, Matrix.sub_apply, Rat.cast_sub]
    change ((1 : Matrix (Fin d) (Fin d) ℚ) j (p i) : ℝ) -
      ((J * A) j (p i) : ℝ) = _
    rw [Matrix.mulVec_mulVec, ← castJA]
    by_cases h : j = p i <;> simp [Matrix.one_apply, h]
  · have h₁ : RationalOpsSpec.height ((1 : Matrix (Fin d) (Fin d) ℚ) j (p i)) = 1 := by
      by_cases h : j = p i <;> simp [Matrix.one_apply, RationalOpsSpec.height, h]
    have h := (RationalOps.arithmetic ((1 : Matrix (Fin d) (Fin d) ℚ) j (p i))
      ((J * A) j (p i))).2.2.1
    rw [h₁, one_mul] at h
    exact_mod_cast h.trans (Nat.mul_le_mul_left 2 (by simpa using hJA j (p i)))

private theorem norm_rat_cast_le_height (q : ℚ) :
    ‖(q : ℝ)‖ ≤ (RationalOpsSpec.height q : ℝ) := by
  have hn : (q.num.natAbs : ℝ) ≤ (RationalOpsSpec.height q : ℝ) := by
    exact_mod_cast le_max_left q.num.natAbs q.den
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have hq := congrArg (fun r : ℚ => (r : ℝ)) (Rat.num_div_den q)
  push_cast at hq
  rw [← hq, Real.norm_eq_abs, abs_div, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q.den : ℝ))]
  exact (div_le_self (by positivity) hd).trans hn

/-- Euclidean operator control from an entrywise height bound in two
specified coordinate bases. -/
theorem coordinateMap_norm_bound {G P : NilpotentLieGroup.{v,w}} {d a : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (c : Module.Basis (Fin a) ℝ P.Algebra)
    (L : G.Algebra →ₗ[ℝ] P.Algebra) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) R)
    (x : G.Algebra) :
    coordinateNorm c (L x) ≤ Real.sqrt a * ((d : ℝ) * R * coordinateNorm b x) := by
  apply coordinateNorm_le_of_entries c (L x) (mul_nonneg (mul_nonneg (by positivity) hR) (norm_nonneg _))
  intro j
  have hs := congrArg (c.coord j ∘ L) (b.sum_repr x)
  change c.coord j (L (∑ i, b.repr x i • b i)) = c.coord j (L x) at hs
  rw [map_sum, map_sum] at hs
  simp only [map_smul] at hs
  change (∑ i, b.repr x i * c.repr (L (b i)) j) = c.repr (L x) j at hs
  rw [← hs]
  calc
    _ ≤ ∑ i, ‖b.repr x i * c.repr (L (b i)) j‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, coordinateNorm b x * R := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨q, hq, hh⟩ := h i j
      rw [norm_mul, ← hq]
      exact mul_le_mul (coordinate_le_norm b x i) ((norm_rat_cast_le_height q).trans hh)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      change (∑ _i : Fin d, coordinateNorm b x * R) = (d : ℝ) * R * coordinateNorm b x
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The bracket has a polynomial bilinear norm bound in the original
integral coordinates. -/
theorem bracket_norm_bound {G : NilpotentLieGroup.{v,w}} {d M : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (hb : ChartSpec.RationalBasis b M)
    (x y : G.Algebra) :
    coordinateNorm b ⁅x, y⁆ ≤
      Real.sqrt d * ((d : ℝ)^2 * M * coordinateNorm b x * coordinateNorm b y) := by
  have hM : (0 : ℝ) ≤ M := by positivity
  have hX : ∀ j : Fin d, coordinateNorm b ⁅x, b j⁆ ≤
      Real.sqrt d * (d * M * coordinateNorm b x) := by
    intro j
    let L : G.Algebra →ₗ[ℝ] G.Algebra :=
      { toFun := fun x => ⁅x, b j⁆
        map_add' := fun _ _ => add_lie _ _ _
        map_smul' := fun _ _ => smul_lie _ _ _ }
    exact coordinateMap_norm_bound b b L M hM (fun i l => hb i j l) x
  have hsum : ⁅x, y⁆ = ∑ i, b.repr y i • ⁅x, b i⁆ := by
    simpa only [map_sum, map_smul, LieModule.toEnd_apply_apply] using
      (congrArg (LieModule.toEnd ℝ G.Algebra G.Algebra x) (b.sum_repr y)).symm
  change ‖coordinates b ⁅x, y⁆‖ ≤ _
  rw [hsum, map_sum]
  simp only [map_smul]
  calc
    _ ≤ ∑ i, ‖b.repr y i • coordinates b ⁅x, b i⁆‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, coordinateNorm b y * (Real.sqrt d * (d * M * coordinateNorm b x)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, norm_coordinates]
      exact mul_le_mul (coordinate_le_norm b y i) (hX i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Passage to the centre quotient lowers the lower-central cutoff. -/
theorem lowerCentral_centre_quotient {G P : NilpotentLieGroup.{v,w}} (s : ℕ)
    (L : G.Algebra →ₗ⁅ℝ⁆ P.Algebra) (hL : Function.Surjective L)
    (hker : L.toLinearMap.ker = (LieAlgebra.center ℝ G.Algebra).toSubmodule)
    (hs : G.lowerCentral (s + 2) = ⊥) :
    P.lowerCentral (s + 1) = ⊥ := by
  have hs' : LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra (s + 1) = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral, Nat.add_sub_cancel] using hs
  change LieModule.lowerCentralSeries ℝ P.Algebra P.Algebra s = ⊥
  rw [← LieIdeal.lowerCentralSeries_map_eq s hL, LieIdeal.map_eq_bot_iff]
  rw [LieModule.lowerCentralSeries_succ] at hs'
  have hc : LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra s ≤
      LieAlgebra.center ℝ G.Algebra := (LieModule.le_max_triv_iff_bracket_eq_bot ℝ _ _).mpr hs'
  intro x hx
  have hz : x ∈ (LieAlgebra.center ℝ G.Algebra).toSubmodule := hc hx
  have hzero : x ∈ L.toLinearMap.ker := hker.symm ▸ hz
  exact hzero

/-- Controlled coordinate data from quotient grids, stated in the two
adapted integral bases used by the group statement. -/
theorem centre_quotient_coordinates (s k : ℕ) :
    ∃ C : ℕ, ∀ {G : NilpotentLieGroup.{v,w}} {d M : ℕ}
      {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d),
      G.lowerCentral (s + 2) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∃ (a : ℕ) (P : NilpotentLieGroup.{v,w}) (Y : FilteredNilmanifold P k)
        (A : AdaptedIntegralBasis Y a) (b : Module.Basis (Fin a) ℝ P.Algebra)
        (Q : QuotientData X Y),
        a ≤ d ∧ P.lowerCentral (s + 1) = ⊥ ∧
        Q.lieMap.toLinearMap.ker = (LieAlgebra.center ℝ G.Algebra).toSubmodule ∧
        let M' := M + 2 * RationalOpsSpec.sumBound (d*d) (RationalOpsSpec.inverseBound d M * M)
        let H := GridsSpec.budget d M' C
        GridsSpec.BoundedChange b A.basis H ∧ ChartSpec.RationalBasis A.basis H ∧
        (∀ i j, RationalEntryHeightAtMost (b.repr (Q.lieMap (B.basis i)) j) H) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (Q.lift (b i)) j) H) := by
  classical
  obtain ⟨C, hC⟩ := Grids.quotientGrids.{v,w} (s + 1) k
  refine ⟨C, ?_⟩
  intro G d M X B hs hM hB
  let M' := M + 2 * RationalOpsSpec.sumBound (d*d) (RationalOpsSpec.inverseBound d M * M)
  have hMM' : M ≤ M' := Nat.le_add_right _ _
  have hM' : 1 ≤ M' := hM.trans hMM'
  have hB' : ChartSpec.RationalBasis B.basis M' := by
    intro i j l
    obtain ⟨q, hq, hheight⟩ := hB i j l
    exact ⟨q, hq, hheight.trans (by exact_mod_cast hMM')⟩
  obtain ⟨e, a, ha⟩ := rational_centre_basis B.basis hM hB
  have ha' (i j) : RationalEntryHeightAtMost (B.basis.repr (a i : G.Algebra) j) M' := by
    obtain ⟨q, hq, hh⟩ := ha i j
    have hm : 2 * RationalOpsSpec.sumBound (d*d) (RationalOpsSpec.inverseBound d M * M) ≤ M' :=
      Nat.le_add_left _ _
    exact ⟨q, hq, hh.trans (by exact_mod_cast hm)⟩
  obtain ⟨U, hn, _, _, _, P, Y, f, L, J, r, b, hr, _, _, _, hker, hJL, hexp, _,
    hlat, _, hL, hJ, _, _, _, A, hAB, hA⟩ :=
      hC G d M' X B (LieAlgebra.center ℝ G.Algebra) e a hs hM' hB' ha'
  let g : G.G →* P.G := f.symm.toMonoidHom.comp (QuotientGroup.mk' U)
  have hExp (x : G.Algebra) : g (G.exp x) = P.exp (L x) :=
    f.symm_apply_eq.mpr (hexp x).symm
  have hlat' : X.lattice.map g = Y.lattice := by
    unfold g
    rw [← Subgroup.map_map, ← hlat, Subgroup.map_map]
    have hf : f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id _ := by
      ext x
      exact f.symm_apply_apply x
    rw [hf, Subgroup.map_id]
  exact ⟨r, P, Y, A, b, ⟨g, L, J, hJL, hExp, hlat'⟩, hr,
    lowerCentral_centre_quotient s L hJL.surjective hker hs, hker, hAB, hA, hL, hJ⟩

/-- A factor of the central-valued adjoint in Euclidean horizontal coordinates.
The estimate uses the chosen section of the quotient. -/
theorem adjoint_test_operator {G : NilpotentLieGroup.{v,w}} {a k d : ℕ}
    {X : FilteredNilmanifold G k} (Q : HorizontalCoordinates X a)
    (hker : Q.project.ker = (G.lowerCentral 2).toSubmodule)
    (B : Module.Basis (Fin d) ℝ G.Algebra)
    (J : Space a →ₗ[ℝ] G.Algebra) (hJ : Function.RightInverse J Q.project)
    (V : G.Algebra) (hV : ∀ x y : G.Algebra, ⁅⁅V, x⁆, y⁆ = 0)
    {L A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hJn : ∀ u, coordinateNorm B (J u) ≤ L * ‖u‖)
    (hBracket : ∀ x y : G.Algebra,
      coordinateNorm B ⁅x, y⁆ ≤ A * coordinateNorm B x * coordinateNorm B y) :
    ∃ M : Space a →L[ℝ] Space d,
      (∀ x, M (Q.project x) = coordinates B ⁅V, x⁆) ∧
      ‖M‖ ≤ A * coordinateNorm B V * L := by
  obtain ⟨F, hF⟩ := factor_adjoint Q hker V hV
  let M := ((coordinates B).toLinearMap.comp F).toContinuousLinearMap
  have hM (x : G.Algebra) : M (Q.project x) = coordinates B ⁅V, x⁆ := by
    change (coordinates B) (F (Q.project x)) = _
    rw [hF]
  refine ⟨M, hM, ?_⟩
  apply M.opNorm_le_bound (mul_nonneg (mul_nonneg hA (norm_nonneg _)) hL)
  intro u
  rw [← hJ u, hM, norm_coordinates, hJ u]
  calc
    _ ≤ A * coordinateNorm B V * coordinateNorm B (J u) := hBracket V (J u)
    _ ≤ A * coordinateNorm B V * (L * ‖u‖) :=
      mul_le_mul_of_nonneg_left (hJn u) (mul_nonneg hA (norm_nonneg _))
    _ = _ := by
      change _ = A * coordinateNorm B V * L * ‖u‖
      ring

/-- Estimate the lifted test on a defect using the original commutator
hypothesis and the size of the correction from the centre quotient. -/
theorem adjoint_test_defect_bound {G : NilpotentLieGroup.{v,w}} {a k d : ℕ}
    {X : FilteredNilmanifold G k} (Q : HorizontalCoordinates X a)
    (B : Module.Basis (Fin d) ℝ G.Algebra)
    (M : Space a →L[ℝ] Space d) (V W x : G.Algebra)
    (hM : ∀ x, M (Q.project x) = coordinates B ⁅V, x⁆)
    {A b p ε : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p)
    (hBracket : ∀ x y : G.Algebra,
      coordinateNorm B ⁅x, y⁆ ≤ A * coordinateNorm B x * coordinateNorm B y)
    (hData : coordinateNorm B x + coordinateNorm B ⁅W, x⁆ ≤ b)
    (hClose : coordinateNorm B (W - V) ≤ ε)
    (hProject : ‖Q.project x‖ ≤ p * coordinateNorm B x) :
    ‖Q.project x‖ + ‖M (Q.project x)‖ ≤ (p + 1 + A * ε) * b := by
  have hx : coordinateNorm B x ≤ b := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hData
  have hw : coordinateNorm B ⁅W, x⁆ ≤ b := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hData
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hClose
  have hv : ⁅V, x⁆ = ⁅W, x⁆ - ⁅W - V, x⁆ := by rw [sub_lie, sub_sub_cancel]
  have hDiff : coordinateNorm B ⁅W - V, x⁆ ≤ A * ε * b := by
    exact (hBracket (W - V) x).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hClose hA) hx (norm_nonneg _) (mul_nonneg hA hε))
  rw [hM, norm_coordinates, hv, ← norm_coordinates, map_sub]
  calc
    _ ≤ p * b + (coordinateNorm B ⁅W, x⁆ + coordinateNorm B ⁅W - V, x⁆) :=
      add_le_add (hProject.trans (mul_le_mul_of_nonneg_left hx hp)) (norm_sub_le _ _)
    _ ≤ p * b + (b + A * ε * b) := add_le_add (le_refl _) (add_le_add hw hDiff)
    _ = _ := by ring

/-- Finish the central branch once F.1 bounds the factored adjoint. -/
theorem centre_from_small_adjoint_test {G : NilpotentLieGroup.{v,w}} {a k d H : ℕ}
    {X : FilteredNilmanifold G k} (Q : HorizontalCoordinates X a)
    (B : Module.Basis (Fin d) ℝ G.Algebra)
    (M : Space a →L[ℝ] Space d) (V W : G.Algebra)
    (hM : ∀ x, M (Q.project x) = coordinates B ⁅V, x⁆)
    (hH : 1 ≤ H) (hB : ChartSpec.RationalBasis B H)
    {L R ε : ℝ} (hL : 0 ≤ L) (hR : ‖M‖ ≤ R)
    (hP : ∀ j, ‖Q.project (B j)‖ ≤ L) (hClose : coordinateNorm B (W - V) ≤ ε) :
    ∃ Z : G.Algebra, (∀ y : G.Algebra, ⁅Z, y⁆ = 0) ∧
      coordinateNorm B (W - Z) ≤ ε +
        Real.sqrt d * ((d * d : ℕ) : ℝ) * RationalOpsSpec.inverseBound d H * (R * L) := by
  have hV (j : Fin d) : coordinateNorm B ⁅V, B j⁆ ≤ R * L := by
    rw [← norm_coordinates, ← hM]
    exact (M.le_opNorm _).trans (mul_le_mul hR (hP j) (norm_nonneg _) ((norm_nonneg _).trans hR))
  obtain ⟨Z, hZ, hdist⟩ := distance_to_centre B hH hB V
    (mul_nonneg ((norm_nonneg _).trans hR) hL) hV
  refine ⟨Z, hZ, ?_⟩
  have hsum : W - Z = (W - V) + (V - Z) := by abel
  rw [hsum, ← norm_coordinates, map_add]
  exact (norm_add_le _ _).trans (add_le_add hClose hdist)


/-- Subtype restrictions let quotient groups and basis choices depend on
pointwise data proved only eventually in the original family. -/
theorem eventually_of_subtype_cases {ι : Type u} {t : Type*} [Finite t]
    {l : Filter ι} {good p : ι → Prop} {tag : ι → t}
    (hg : ∀ᶠ i in l, good i)
    (h : ∀ j : t, ∀ᶠ i : {i : ι // good i ∧ tag i = j}
      in Filter.comap Subtype.val l, p i.val) :
    ∀ᶠ i in l, p i := by
  have h' (j : t) : ∀ᶠ i in l, good i ∧ tag i = j → p i := by
    filter_upwards [Filter.eventually_comap.mp (h j)] with i hi hgood
    exact hi ⟨i, hgood⟩ rfl
  filter_upwards [hg, Filter.eventually_all.mpr h'] with i hgood hi
  exact hi (tag i) ⟨hgood, rfl⟩

/-- Restriction to a subtype preserves divergence and the Gram hypothesis.
The index universe stays the same, as required for the frozen F.1 type. -/
theorem subtype_scale_restriction {ι : Type u} {l : Filter ι} (good : ι → Prop)
    {N T : ι → ℝ} {D : ℕ} {Δ : ℝ} (hN : Tendsto N l atTop)
    (hGram : SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T) :
    Tendsto (N ∘ (Subtype.val : Subtype good → ι)) (Filter.comap Subtype.val l) atTop ∧
    SpScaleSpec.GramRequirement (Filter.comap Subtype.val l) D Δ
      (fun i : Subtype good => Real.log (N i)) (T ∘ Subtype.val) := by
  have hsub : Tendsto (Subtype.val : Subtype good → ι) (Filter.comap Subtype.val l) l :=
    tendsto_comap
  exact ⟨hN.comp hsub, Asymptotics.IsLittleO.comp_tendsto hGram hsub⟩

/-- In an integral basis a horizontal character has integral coordinates.
The rational height therefore follows from the absolute size bound. -/
theorem character_height_of_bound {G : NilpotentLieGroup.{v,w}} {d k : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (χ : G.Algebra →ₗ[ℝ] ℝ) (hχ : IsHorizontalCharacter X.lattice χ)
    (H : ℝ) (hH : 1 ≤ H) (h : ∀ j, |χ (B.basis j)| ≤ H) :
    ∀ j, ∃ q : ℚ, (q : ℝ) = χ (B.basis j) ∧ (RationalOpsSpec.height q : ℝ) ≤ H := by
  intro j
  obtain ⟨n, hn⟩ := hχ.2 (G.exp (B.basis j)) (exp_basis_mem_lattice B j)
  rw [(Bch.diffeomorphism G).1] at hn
  refine ⟨(n : ℚ), by simpa using hn.symm, ?_⟩
  have hh := h j
  rw [hn, ← Int.cast_abs, Int.abs_eq_natAbs] at hh
  simpa [RationalOpsSpec.height, Nat.cast_max] using max_le hh hH

/-- Extend a height bound on the coefficients of a real character to a
bound on its evaluations on arbitrary vectors. -/
theorem character_eval_le_of_height {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (χ : G.Algebra →ₗ[ℝ] ℝ)
    {R : ℝ}
    (hheight : ∀ j, RationalEntryHeightAtMost (χ (B j)) R)
    (x : G.Algebra) : |χ x| ≤ (d : ℝ) * R * coordinateNorm B x := by
  have he := congrArg χ (B.sum_repr x)
  rw [map_sum] at he
  simp only [map_smul] at he
  change ∑ j, B.repr x j * χ (B j) = χ x at he
  rw [← Real.norm_eq_abs, ← he]
  calc
    _ ≤ ∑ j, ‖B.repr x j * χ (B j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, coordinateNorm B x * R := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨q, hq, hh⟩ := hheight j
      rw [norm_mul, ← hq]
      exact mul_le_mul (coordinate_le_norm B x j) ((norm_rat_cast_le_height q).trans hh)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Pullback of the quotient character with a controlled height in the
original adapted integral basis. Integrality preserves denominator one. -/
theorem QuotientData.pullback_height {G P : NilpotentLieGroup.{v,w}} {d a k : ℕ}
    {X : FilteredNilmanifold G k} {Y : FilteredNilmanifold P k}
    (Q : QuotientData X Y) (B : AdaptedIntegralBasis X d) (A : AdaptedIntegralBasis Y a)
    (χ : P.Algebra →ₗ[ℝ] ℝ) (hχ : χ ≠ 0) (hχY : IsHorizontalCharacter Y.lattice χ)
    {R L H : ℝ} (hR : 0 ≤ R) (hH : 1 ≤ H)
    (hchar : ∀ j, RationalEntryHeightAtMost (χ (A.basis j)) R)
    (hL : ∀ j, coordinateNorm A.basis (Q.lieMap (B.basis j)) ≤ L)
    (hRL : (a : ℝ) * R * L ≤ H) :
    let ψ := χ.comp Q.lieMap.toLinearMap
    ψ ≠ 0 ∧ IsHorizontalCharacter X.lattice ψ ∧
      ∀ j, RationalEntryHeightAtMost (ψ (B.basis j)) H := by
  obtain ⟨hn, hX⟩ := Q.pullback hχ hχY
  refine ⟨hn, hX, ?_⟩
  apply character_height_of_bound B _ hX H hH
  intro j
  change |χ (Q.lieMap (B.basis j))| ≤ H
  exact (character_eval_le_of_height A.basis χ hchar _).trans
    ((mul_le_mul_of_nonneg_left (hL j) (by positivity)).trans hRL)

private def PolynomialHeightBound (f : ℕ → ℕ) : Prop :=
  ∃ e : ℕ, ∀ M : ℕ, 1 ≤ M → f M ≤ (2 * M) ^ e

namespace PolynomialHeightBound

private theorem constant (a : ℕ) : PolynomialHeightBound (fun _ => a) := by
  refine ⟨a, fun M hM => ?_⟩
  exact (Nat.lt_pow_self (n := a) (by decide : 1 < (2 : ℕ))).le.trans (Nat.pow_le_pow_left (by omega) a)

private theorem identity : PolynomialHeightBound id :=
  ⟨1, by intro M hM; simp; omega⟩

private theorem mul {f g : ℕ → ℕ} (hf : PolynomialHeightBound f)
    (hg : PolynomialHeightBound g) : PolynomialHeightBound (fun M => f M * g M) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun M hM => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha M hM) (hb M hM)

private theorem add {f g : ℕ → ℕ} (hf : PolynomialHeightBound f)
    (hg : PolynomialHeightBound g) : PolynomialHeightBound (fun M => f M + g M) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun M hM => ?_⟩
  have h₂ : 1 ≤ 2 * M := by omega
  have hf' := (ha M hM).trans (Nat.pow_le_pow_right h₂ (le_max_left a b))
  have hg' := (hb M hM).trans (Nat.pow_le_pow_right h₂ (le_max_right a b))
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left ((2 * M) ^ max a b) (show 2 ≤ 2 * M by omega)]

private theorem pow {f : ℕ → ℕ} (hf : PolynomialHeightBound f) (r : ℕ) :
    PolynomialHeightBound (fun M => f M ^ r) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * r, fun M hM => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha M hM) r⟩

private theorem inverseBound (d : ℕ) : PolynomialHeightBound (RationalOpsSpec.inverseBound d) :=
  (identity.pow (d * d)).mul ((constant d.factorial).mul ((identity.pow (d * d + 1)).pow d))

private theorem budget {f : ℕ → ℕ} (hf : PolynomialHeightBound f) (d C : ℕ) :
    PolynomialHeightBound (fun M => GridsSpec.budget d (f M) C) :=
  ((constant (d+2)).mul hf).pow ((d + 2) ^ (3 * C))

private theorem centreInput (d : ℕ) : PolynomialHeightBound
    (fun M => M + 2 * RationalOpsSpec.sumBound (d*d) (RationalOpsSpec.inverseBound d M * M)) :=
  identity.add ((constant 2).mul ((constant (max 1 (d*d))).mul
    (((inverseBound d).mul identity).pow (d * d))))

private theorem eventually_rpow {f : ℕ → ℕ} (hf : PolynomialHeightBound f) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ S b : ℝ, 2 ≤ S → 1 ≤ b → ∀ M : ℕ,
      1 ≤ M → (M : ℝ) ≤ S ^ b → (f M : ℝ) ≤ S ^ (c * b) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨2 * ((a : ℝ) + 1), by linarith [Nat.cast_nonneg (α := ℝ) a], ?_⟩
  intro S b hS hb M hM hMs
  have hs : 0 ≤ S := by linarith
  have h1 : 1 ≤ S := by linarith
  have hSb : 2 ≤ S ^ b := hS.trans (by simpa using Real.rpow_le_rpow_of_exponent_le h1 hb)
  have hMult : (2 * (M : ℝ)) ≤ S ^ (b + b) := by
    rw [Real.rpow_add (by linarith : 0 < S)]
    exact mul_le_mul hSb hMs (by positivity) (by positivity)
  calc
    (f M : ℝ) ≤ (2 * (M : ℝ)) ^ a := by exact_mod_cast ha M hM
    _ ≤ (S ^ (b + b)) ^ a := pow_le_pow_left₀ (by positivity) hMult _
    _ ≤ S ^ (2 * (a + 1) * b) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
      apply Real.rpow_le_rpow_of_exponent_le h1
      nlinarith

end PolynomialHeightBound

/-- One structural exponent controls both quotient-grid budgets and the
rational generalized inverse used for the adjoint. -/
theorem geometry_height_envelope (d C₁ C₂ : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ S b : ℝ, 2 ≤ S → 1 ≤ b → ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ S ^ b →
      (GridsSpec.budget d M C₁ : ℝ) ≤ S ^ (c*b) ∧
      (GridsSpec.budget d
        (M + 2 * RationalOpsSpec.sumBound (d*d) (RationalOpsSpec.inverseBound d M * M)) C₂ : ℝ)
        ≤ S ^ (c*b) ∧
      (RationalOpsSpec.inverseBound d M : ℝ) ≤ S ^ (c*b) := by
  let f := fun M => GridsSpec.budget d M C₁
  let g := fun M => GridsSpec.budget d
    (M + 2 * RationalOpsSpec.sumBound (d*d) (RationalOpsSpec.inverseBound d M * M)) C₂
  let h := RationalOpsSpec.inverseBound d
  have hf : PolynomialHeightBound f := PolynomialHeightBound.identity.budget d C₁
  have hg : PolynomialHeightBound g := (PolynomialHeightBound.centreInput d).budget d C₂
  have hh : PolynomialHeightBound h := PolynomialHeightBound.inverseBound d
  obtain ⟨c, hc, hC⟩ := ((hf.add hg).add hh).eventually_rpow
  refine ⟨c, hc, fun S b hs hb M hm hM => ?_⟩
  have ht := hC S b hs hb M hm hM
  change ((f M + g M + h M : ℕ) : ℝ) ≤ _ at ht
  push_cast at ht
  change (f M : ℝ) ≤ _ ∧ (g M : ℝ) ≤ _ ∧ (h M : ℝ) ≤ _
  constructor
  · linarith [show 0 ≤ (g M : ℝ) by positivity, show 0 ≤ (h M : ℝ) by positivity]
  · constructor
    · linarith [show 0 ≤ (f M : ℝ) by positivity, show 0 ≤ (h M : ℝ) by positivity]
    · linarith [show 0 ≤ (f M : ℝ) by positivity, show 0 ≤ (g M : ℝ) by positivity]

/-- Apply the entrywise bounds on a quotient projection and its section,
including the coordinate change from the rational reference basis to
the adapted integral basis. -/
theorem quotient_coordinate_norms {G P : NilpotentLieGroup.{v,w}} {a d H : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (A b : Module.Basis (Fin a) ℝ P.Algebra)
    (L : G.Algebra →ₗ[ℝ] P.Algebra) (J : P.Algebra →ₗ[ℝ] G.Algebra)
    (hAB : GridsSpec.BoundedChange b A H)
    (hL : ∀ i j, RationalEntryHeightAtMost (b.repr (L (B i)) j) H)
    (hJ : ∀ i j, RationalEntryHeightAtMost (B.repr (J (b i)) j) H) :
    (∀ x, coordinateNorm A (L x) ≤
      (Real.sqrt a * (a : ℝ) * Real.sqrt a * (d : ℝ) * (H : ℝ)^2) * coordinateNorm B x) ∧
    (∀ x, coordinateNorm B (J x) ≤
      (Real.sqrt d * (a : ℝ) * Real.sqrt a * (a : ℝ) * (H : ℝ)^2) * coordinateNorm A x) := by
  have hH : 0 ≤ (H : ℝ) := by positivity
  have h₁ (x : P.Algebra) : coordinateNorm A x ≤
      Real.sqrt a * ((a : ℝ) * H * coordinateNorm b x) := by
    simpa only [LinearMap.id_apply] using coordinateMap_norm_bound b A LinearMap.id H hH
      (fun i j => hAB.2 i j) x
  have h₂ (x : P.Algebra) : coordinateNorm b x ≤
      Real.sqrt a * ((a : ℝ) * H * coordinateNorm A x) := by
    simpa only [LinearMap.id_apply] using coordinateMap_norm_bound A b LinearMap.id H hH
      (fun i j => hAB.1 i j) x
  constructor
  · intro x
    calc
      _ ≤ Real.sqrt a * ((a : ℝ) * H * coordinateNorm b (L x)) := h₁ (L x)
      _ ≤ Real.sqrt a * ((a : ℝ) * H *
            (Real.sqrt a * ((d : ℝ) * H * coordinateNorm B x))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (coordinateMap_norm_bound B b L H hH hL x) (by positivity))
          (by positivity)
      _ = _ := by ring
  · intro x
    calc
      _ ≤ Real.sqrt d * ((a : ℝ) * H * coordinateNorm b x) :=
        coordinateMap_norm_bound b B J H hH hJ x
      _ ≤ Real.sqrt d * ((a : ℝ) * H *
            (Real.sqrt a * ((a : ℝ) * H * coordinateNorm A x))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ x) (by positivity))
          (by positivity)
      _ = _ := by ring

theorem coordinateNorm_basis {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (j : Fin d) :
    coordinateNorm B (B j) = 1 := by
  have he : coordinates B (B j) = PiLp.single 2 j (1 : ℝ) := by
    ext i
    change B.repr (B j) i = (PiLp.single 2 j (1 : ℝ) : Space d) i
    rw [B.repr_self, PiLp.single_apply]
    by_cases h : i = j <;> simp [h]
  rw [← norm_coordinates, he, PiLp.norm_single, norm_one]

/-- The projection preserves the lattice hypothesis and transports both
norm terms in every retained record with the same operator bound. -/
theorem QuotientData.project_record {G P : NilpotentLieGroup.{v,w}} {d a n k : ℕ}
    {X : FilteredNilmanifold G k} {Y : FilteredNilmanifold P k}
    (Q : QuotientData X Y) (B : Module.Basis (Fin d) ℝ G.Algebra)
    (A : Module.Basis (Fin a) ℝ P.Algebra) {L : ℝ} (hL : 0 ≤ L)
    (hMap : ∀ x, coordinateNorm A (Q.lieMap x) ≤ L * coordinateNorm B x)
    (N : ℝ) (z : Fin n → ℝ) (c ε U : ℝ) (W : G.Algebra)
    (γ : Record n → G.G) (e : Record n) (hγ : γ e ∈ X.lattice) {R : ℝ}
    (hrec : let x := logDefect N z c ε U W γ e
      coordinateNorm B x + coordinateNorm B ⁅W, x⁆ ≤ R) :
    Q.groupMap (γ e) ∈ Y.lattice ∧
    let x' := logDefect N z c ε U (Q.lieMap W) (fun j => Q.groupMap (γ j)) e
    coordinateNorm A x' + coordinateNorm A ⁅Q.lieMap W, x'⁆ ≤ L * R := by
  refine ⟨Q.lattice_mem hγ, ?_⟩
  dsimp only
  rw [← Q.map_logDefect, ← LieHom.map_lie]
  exact (add_le_add (hMap _) (hMap _)).trans (by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hrec hL)

private def exponentBase (D : ℕ) (b : ℝ) : ℝ :=
  1 + b + (SpScaleSpec.a0 D : ℝ) + (SpScaleSpec.A1 D : ℝ)

private theorem base_ge_b (D : ℕ) (b : ℝ) : b ≤ exponentBase D b := by
  unfold exponentBase
  linarith [show 0 ≤ (SpScaleSpec.a0 D : ℝ) by positivity,
    show 0 ≤ (SpScaleSpec.A1 D : ℝ) by positivity]

private theorem base_scale (D : ℕ) {a b : ℝ} (ha : 1 ≤ a) :
    exponentBase D (a * b) ≤ a * exponentBase D b := by
  unfold exponentBase
  nlinarith [mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ (SpScaleSpec.a0 D : ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (SpScaleSpec.A1 D : ℝ) by positivity)]

private theorem finite_real_bound {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ a, f a ≤ A := by
  obtain ⟨A, hA⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 A, le_max_left _ _, fun a =>
    (hA (Set.mem_range_self a)).trans (le_max_right _ _)⟩

private theorem eventually_on_subtype {ι : Type*} {l : Filter ι} {p q : ι → Prop}
    (h : ∀ᶠ i : Subtype p in Filter.comap Subtype.val l, q i.val)
    (hp : ∀ᶠ i in l, p i) : ∀ᶠ i in l, q i := by
  filter_upwards [Filter.eventually_comap.mp h, hp] with i hi hpi
  exact hi ⟨i, hpi⟩ rfl

private theorem eventually_by_dimension {ι : Type u} {l : Filter ι}
    {d : ℕ} (tag : ι → Fin (d + 1)) {p : ι → Prop}
    (h : ∀ a, ∀ᶠ i : {i // tag i = a} in Filter.comap Subtype.val l, p i.val) :
    ∀ᶠ i in l, p i := by
  have h' (a : Fin (d + 1)) : ∀ᶠ i in l, tag i = a → p i := by
    filter_upwards [Filter.eventually_comap.mp (h a)] with i hi eq
    exact hi ⟨i, eq⟩ rfl
  exact (Filter.eventually_all.mpr h').mono fun i hi => hi (tag i) rfl

private theorem eventually_log_ge {ι : Type*} {l : Filter ι} {N : ι → ℝ}
    (hN : Tendsto N l atTop) (A : ℝ) : ∀ᶠ i in l, A ≤ Real.log (N i) :=
  (tendsto_atTop.1 (Real.tendsto_log_atTop.comp hN)) A

private theorem log_rpow_le {N e : ℝ} (hN : 0 ≤ N) (hS : 1 ≤ Real.log N) (he : 0 ≤ e) :
    Real.log N ^ e ≤ N ^ e :=
  Real.rpow_le_rpow (by linarith) (Real.log_le_self hN) he

private theorem rpow_mono_exp {S a b : ℝ} (hS : 1 ≤ S) (h : a ≤ b) :
    S ^ a ≤ S ^ b := Real.rpow_le_rpow_of_exponent_le hS h

private theorem log_power_add_bound {S x y z : ℝ}
    (hS : 2 ≤ S) (hx : x ≤ z) (hy : y ≤ z) :
    S ^ x + S ^ y ≤ S ^ (1 + z) := by
  have hs : 1 ≤ S := by linarith
  calc
    _ ≤ 2 * S ^ z := by linarith [rpow_mono_exp hs hx, rpow_mono_exp hs hy]
    _ ≤ S * S ^ z := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = _ := by rw [Real.rpow_add (by positivity), Real.rpow_one]

private def CentreApprox {G : NilpotentLieGroup.{v,w}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (W : G.Algebra) (R : ℝ) : Prop :=
  ∃ V : G.Algebra, (∀ x : G.Algebra, ⁅V, x⁆ = 0) ∧ coordinateNorm B (W - V) ≤ R

private def CharacterAlternative {G : NilpotentLieGroup.{v,w}} {k d n : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (N r c ε U : ℝ) (z : Fin n → ℝ) (E : Finset (Record n))
    (W : G.Algebra) (γ : Record n → G.G) (R K₁ K₂ : ℝ) : Prop :=
  ∃ χ : G.Algebra →ₗ[ℝ] ℝ, χ ≠ 0 ∧ IsHorizontalCharacter X.lattice χ ∧
    (∀ j : Fin d, RationalEntryHeightAtMost (χ (B.basis j)) R) ∧
    |χ W| ≤ K₁ * (U / r) ∧
    ∀ e ∈ E, |χ (logDefect N z c ε U W γ e)| ≤ K₂ * Real.sqrt (Real.log (Real.log N))

private def RecordBounds {G : NilpotentLieGroup.{v,w}} {k d n : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (N c ε U : ℝ) (z : Fin n → ℝ) (E : Finset (Record n))
    (W : G.Algebra) (γ : Record n → G.G) (R : ℝ) : Prop :=
  ∀ e ∈ E, γ e ∈ X.lattice ∧
    let x := logDefect N z c ε U W γ e
    coordinateNorm B.basis x + coordinateNorm B.basis ⁅W, x⁆ ≤ R

private theorem characterAlternative_mono {G : NilpotentLieGroup.{v,w}} {k d n : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {N r c ε U : ℝ} {z : Fin n → ℝ} {E : Finset (Record n)}
    {W : G.Algebra} {γ : Record n → G.G} {R R' K₁ K₂ K₁' K₂' : ℝ}
    (h : CharacterAlternative B N r c ε U z E W γ R K₁ K₂)
    (hR : R ≤ R') (h₁ : K₁ ≤ K₁') (h₂ : K₂ ≤ K₂') (hUr : 0 ≤ U / r) :
    CharacterAlternative B N r c ε U z E W γ R' K₁' K₂' := by
  obtain ⟨χ, hχ, hhor, hh, hw, he⟩ := h
  exact ⟨χ, hχ, hhor, fun j => by
    obtain ⟨q, hq, hb⟩ := hh j
    exact ⟨q, hq, hb.trans hR⟩,
    hw.trans (mul_le_mul_of_nonneg_right h₁ hUr),
    fun e hem => (he e hem).trans (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))⟩

private theorem list_ratio_nonneg {D n : ℕ} {K N T r c ε U : ℝ}
    {z : Fin n → ℝ} {E : Finset (Record n)}
    (h : IsCharacterTestList D K N T r z c ε U E) (hS : 1 ≤ Real.log N) :
    0 ≤ U / r := by
  have hr := h.1
  have hU := h.2.1.2.2.1
  unfold smallGapCutoff at hU
  exact div_nonneg (le_trans (by positivity) hU) (by
    exact le_trans (show (0 : ℝ) ≤ 1 by norm_num) hr.2.2.2.2.1)

private structure CentreQuotient {G : NilpotentLieGroup.{v,w}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (a s : ℕ) (R : ℝ) where
  group : NilpotentLieGroup.{v,w}
  model : FilteredNilmanifold group k
  basis : AdaptedIntegralBasis model a
  map : QuotientData X model
  cutoff : group.lowerCentral (s + 1) = ⊥
  kernel : map.lieMap.toLinearMap.ker = (LieAlgebra.center ℝ G.Algebra).toSubmodule
  height : ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ R ∧ ChartSpec.RationalBasis basis.basis M
  project_bound : ∀ x, coordinateNorm basis.basis (map.lieMap x) ≤ R * coordinateNorm B.basis x
  lift_bound : ∀ x, coordinateNorm B.basis (map.lift x) ≤ R * coordinateNorm basis.basis x

private structure HorizontalQuotient {G : NilpotentLieGroup.{v,w}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (a : ℕ) (R : ℝ) where
  coord : HorizontalCoordinates X a
  kernel : coord.project.ker = (G.lowerCentral 2).toSubmodule
  lift : Space a →ₗ[ℝ] G.Algebra
  inverse : Function.RightInverse lift coord.project
  project_bound : ∀ x, ‖coord.project x‖ ≤ R * coordinateNorm B.basis x
  lift_bound : ∀ x, coordinateNorm B.basis (lift x) ≤ R * ‖x‖

/-- Common polynomial bounds for the two quotient constructions and the adjoint system. -/
private theorem geometry_bounds (d s k : ℕ) :
    ∃ p F : ℝ, 1 ≤ p ∧ 2 ≤ F ∧ (d : ℝ) ≤ F ∧
    ∀ {G : NilpotentLieGroup.{v,w}} {X : FilteredNilmanifold G k}
      (B : AdaptedIntegralBasis X d) {M : ℕ} {S b : ℝ},
      G.lowerCentral (s + 2) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      F ≤ S → 1 ≤ b → (M : ℝ) ≤ S ^ b →
      (∃ a : Fin (d+1), Nonempty (CentreQuotient B a.val s (S ^ (p*b)))) ∧
      (∃ a : Fin (d+1), Nonempty (HorizontalQuotient B a.val (S ^ (p*b)))) ∧
      (∀ x y : G.Algebra, coordinateNorm B.basis ⁅x, y⁆ ≤
        S ^ (p*b) * coordinateNorm B.basis x * coordinateNorm B.basis y) ∧
      Real.sqrt d * ((d*d : ℕ) : ℝ) * RationalOpsSpec.inverseBound d M ≤ S ^ (p*b) := by
  obtain ⟨C₁, hC₁⟩ := horizontal_coordinates_from_grids.{v,w} (s+1) k
  obtain ⟨C₂, hC₂⟩ := centre_quotient_coordinates.{v,w} s k
  obtain ⟨c, hc, hc'⟩ := geometry_height_envelope d C₁ C₂
  obtain ⟨F₁, _, hF₁⟩ := finite_real_bound (fun a : Fin (d+1) =>
    max (Real.sqrt a.val * a.val * Real.sqrt a.val * d)
        (Real.sqrt d * a.val * Real.sqrt a.val * a.val))
  let F : ℝ := max (max 2 (d : ℝ)) (max F₁ (Real.sqrt d * (d : ℝ)^2))
  have h2 : 2 ≤ F := (le_max_left _ _).trans (le_max_left _ _)
  have hd : (d : ℝ) ≤ F := (le_max_right _ _).trans (le_max_left _ _)
  have hf : F₁ ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hbr : Real.sqrt d * (d : ℝ)^2 ≤ F :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2*c+2, F, by linarith, h2, hd, ?_⟩
  intro G X B M S b hs hM hB hFS hb hMb
  have hS : 1 ≤ S := by linarith
  obtain ⟨hh, hq, hi⟩ := hc' S b (h2.trans hFS) hb M hM hMb
  have hspos : 0 < S := by linarith
  have hpow : S ≤ S ^ b := by simpa using rpow_mono_exp hS hb
  have hR : S ^ (c*b) ≤ S ^ ((2*c+2)*b) :=
    rpow_mono_exp hS (by nlinarith)
  have hnorm (a : Fin (d+1)) (H : ℕ) (hH : (H : ℝ) ≤ S ^ (c*b)) :
      (Real.sqrt a.val * a.val * Real.sqrt a.val * d) * (H : ℝ)^2 ≤
          S ^ ((2*c+2)*b) ∧
      (Real.sqrt d * a.val * Real.sqrt a.val * a.val) * (H : ℝ)^2 ≤
          S ^ ((2*c+2)*b) := by
    have ht : S ^ b * (S ^ (c*b)) ^ 2 ≤ S ^ ((2*c+2)*b) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hspos.le, ← Real.rpow_add hspos]
      apply rpow_mono_exp hS
      push_cast
      nlinarith
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul (((le_max_left _ _).trans (hF₁ a)).trans
        (hf.trans (hFS.trans hpow))) (pow_le_pow_left₀ (by positivity) hH 2)
        (by positivity) (by positivity)).trans ht
    · exact (mul_le_mul (((le_max_right _ _).trans (hF₁ a)).trans
        (hf.trans (hFS.trans hpow))) (pow_le_pow_left₀ (by positivity) hH 2)
        (by positivity) (by positivity)).trans ht
  constructor
  · obtain ⟨a, P, Y, A, bas, Q, ha, hcut, hker, hab, hra, hL, hJ⟩ := hC₂ B hs hM hB
    let M' := M + 2 * RationalOpsSpec.sumBound (d*d) (RationalOpsSpec.inverseBound d M * M)
    let H := GridsSpec.budget d M' C₂
    let j : Fin (d+1) := ⟨a, by omega⟩
    obtain ⟨hproj, hlift⟩ := quotient_coordinate_norms B.basis A.basis bas Q.lieMap.toLinearMap Q.lift hab hL hJ
    obtain ⟨hp, hj⟩ := hnorm j H hq
    have hH : 1 ≤ H := by
      exact hM.trans ((Nat.le_add_right _ _).trans (GridsInducedCoordinates.inputHeight_le_budget
        (show 1 ≤ M' from hM.trans (Nat.le_add_right _ _))))
    exact ⟨j, ⟨⟨P, Y, A, Q, hcut, hker, ⟨H, hH, hq.trans hR, hra⟩,
      fun x => (hproj x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)),
      fun x => (hlift x).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))⟩⟩⟩
  constructor
  · obtain ⟨a, P, Y, A, bas, L, J, Q, ha, hproj_eq, hker, hJL, hab, hL, hJ⟩ :=
      hC₁ B hs hM hB
    let j : Fin (d+1) := ⟨a, by omega⟩
    obtain ⟨hproj, hlift⟩ := quotient_coordinate_norms B.basis A.basis bas L.toLinearMap J hab hL hJ
    obtain ⟨hp, hj⟩ := hnorm j _ hh
    refine ⟨j, ⟨⟨Q, ?_, J.comp (coordinates A.basis).symm.toLinearMap, ?_, ?_, ?_⟩⟩⟩
    · rw [hproj_eq]
      ext x
      simp [LinearMap.mem_ker]
      exact Iff.of_eq (congrArg (x ∈ ·) hker)
    · intro x
      rw [hproj_eq]
      change coordinates A.basis (L (J ((coordinates A.basis).symm x))) = x
      rw [hJL _, LinearEquiv.apply_symm_apply]
    · intro x
      rw [hproj_eq]
      change ‖coordinates A.basis (L x)‖ ≤ _
      rw [norm_coordinates]
      exact (hproj x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    · intro x
      change coordinateNorm B.basis (J ((coordinates A.basis).symm x)) ≤ _
      exact (hlift _).trans (by
        rw [← norm_coordinates, LinearEquiv.apply_symm_apply]
        exact mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  constructor
  · intro x y
    have ht : S ^ b * S ^ b ≤ S ^ ((2*c+2)*b) := by
      rw [← Real.rpow_add hspos]
      exact rpow_mono_exp hS (by nlinarith)
    refine (bracket_norm_bound B.basis hB x y).trans ?_
    have hcoef := (mul_le_mul (hbr.trans (hFS.trans hpow)) hMb
      (show 0 ≤ (M : ℝ) by positivity) (by positivity)).trans ht
    calc
      _ = (Real.sqrt d * (d : ℝ)^2 * M) * coordinateNorm B.basis x * coordinateNorm B.basis y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) (norm_nonneg _)
  · push_cast
    have ht : S ^ b * S ^ (c*b) ≤ S ^ ((2*c+2)*b) := by
      rw [← Real.rpow_add hspos]
      exact rpow_mono_exp hS (by nlinarith)
    convert (mul_le_mul (hbr.trans (hFS.trans hpow)) hi
      (show (0 : ℝ) ≤ RationalOpsSpec.inverseBound d M by positivity) (by positivity)).trans ht using 1
    ring

private def GroupBound (d s k : ℕ) (C : ℝ) : Prop :=
    ∀ (D : ℕ) (Δ b K H : ℝ),
      1 ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta → 1 ≤ b → 1 ≤ K → 0 ≤ H →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type u} (l : Filter ι) (N T r c ε U : ι → ℝ)
      (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
      (E : (i : ι) → Finset (Record (n i)))
      (G : ι → NilpotentLieGroup.{v,w}) (X : (i : ι) → FilteredNilmanifold (G i) k)
      (B : (i : ι) → AdaptedIntegralBasis (X i) d)
      (W : (i : ι) → (G i).Algebra) (γ : (i : ι) → Record (n i) → (G i).G),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T →
      (∀ᶠ i in l,
        IsCharacterTestList D K (N i) (T i) (r i) (z i) (c i) (ε i) (U i) (E i) ∧
        (G i).lowerCentral (s + 1) = ⊥ ∧
        (∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ Real.log (N i) ^ b ∧
          ChartSpec.RationalBasis (B i).basis M) ∧
        coordinateNorm (B i).basis (W i) ≤ N i ^ H ∧
        RecordBounds (B i) (N i) (c i) (ε i) (U i) (z i) (E i) (W i) (γ i)
          (Real.log (N i) ^ b)) →
      ∀ᶠ i in l,
        let S := Real.log (N i)
        let a := C * exponentBase D b
        CentreApprox (B i).basis (W i) (S ^ a) ∨
        CharacterAlternative (B i) (N i) (r i) (c i) (ε i) (U i)
          (z i) (E i) (W i) (γ i) (S ^ a) K₁ K₂

private theorem projected_direction_bound {G P : NilpotentLieGroup.{v,w}} {d a : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (A : Module.Basis (Fin a) ℝ P.Algebra)
    (L : G.Algebra →ₗ[ℝ] P.Algebra) {N p H : ℝ} {W : G.Algebra}
    (hN : 0 ≤ N) (hS : 1 ≤ Real.log N) (hp : 0 ≤ p)
    (hW : coordinateNorm B W ≤ N ^ H)
    (hL : ∀ x, coordinateNorm A (L x) ≤ Real.log N ^ p * coordinateNorm B x) :
    coordinateNorm A (L W) ≤ N ^ (p + H) := by
  have hn : 0 < N := lt_of_lt_of_le (by linarith) (Real.log_le_self hN)
  rw [Real.rpow_add hn]
  exact (hL W).trans (mul_le_mul (log_rpow_le hN hS hp) hW (norm_nonneg _) (by positivity))

private theorem test_direction_bound {G : NilpotentLieGroup.{v,w}} {k d a : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {N p H e : ℝ} (P : HorizontalQuotient B a (Real.log N ^ p))
    (W V : G.Algebra) (M : Space a →L[ℝ] Space d)
    (hS : 2 ≤ Real.log N) (hN : 0 ≤ N) (hp : 0 ≤ p) (hH : 0 ≤ H) (he : 0 ≤ e)
    (hW : coordinateNorm B.basis W ≤ N ^ H)
    (hV : coordinateNorm B.basis (W - V) ≤ Real.log N ^ e)
    (hM : ‖M‖ ≤ Real.log N ^ p * coordinateNorm B.basis V * Real.log N ^ p) :
    ‖P.coord.project W‖ ≤ N ^ (2*p+H+e+1) ∧ ‖M‖ ≤ N ^ (2*p+H+e+1) := by
  have hn : 2 ≤ N := hS.trans (Real.log_le_self hN)
  have hn₁ : 1 ≤ N := by linarith
  have hs₁ : 1 ≤ Real.log N := by linarith
  have hwp : ‖P.coord.project W‖ ≤ N ^ p * N ^ H :=
    (P.project_bound W).trans
      (mul_le_mul (log_rpow_le hN hs₁ hp) hW (norm_nonneg _) (by positivity))
  constructor
  · exact hwp.trans (by rw [← Real.rpow_add (by positivity)]; exact rpow_mono_exp hn₁ (by linarith))
  · have hV' : coordinateNorm B.basis V ≤ N ^ (1 + (H + e)) := by
      calc
        _ = coordinateNorm B.basis (W - (W - V)) := by rw [sub_sub_cancel]
        _ ≤ coordinateNorm B.basis W + coordinateNorm B.basis (W - V) := by
          simp only [← norm_coordinates, map_sub]
          exact norm_sub_le _ _
        _ ≤ N ^ H + N ^ e := add_le_add hW (hV.trans (log_rpow_le hN hs₁ he))
        _ ≤ _ := log_power_add_bound hn (by linarith) (by linarith)
    refine hM.trans ?_
    calc
      _ ≤ N ^ p * N ^ (1 + (H+e)) * N ^ p := by
        have hp' := log_rpow_le hN hs₁ hp
        exact mul_le_mul (mul_le_mul hp' hV' (norm_nonneg _) (by positivity))
          hp' (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
        congr 1
        ring

private theorem adjoint_defect_power {S b g e : ℝ} (hS : 3 ≤ S)
    (hg : 0 ≤ g) (he : 0 ≤ e) :
    (S ^ g + 1 + S ^ g * S ^ e) * S ^ b ≤ S ^ (1 + g + e + b) := by
  have hs : 1 ≤ S := by linarith
  have hspos : 0 < S := by linarith
  calc
    _ ≤ (3 * S ^ (g + e)) * S ^ b := by
      rw [← Real.rpow_add hspos]
      exact mul_le_mul_of_nonneg_right
        (by linarith [rpow_mono_exp hs (show g ≤ g + e by linarith),
          Real.one_le_rpow hs (show 0 ≤ g + e by linarith)]) (by positivity)
    _ ≤ (S * S ^ (g + e)) * S ^ b := by gcongr
    _ = _ := by
      rw [show S * S ^ (g+e) = S ^ (1 + (g+e)) by rw [Real.rpow_add hspos 1 (g+e), Real.rpow_one]]
      rw [← Real.rpow_add hspos]
      congr 1
      ring

set_option maxHeartbeats 1400000 in
private theorem groupBound_succ (hf : characterTestStatement.{u}) {s k : ℕ}
    (ih : ∀ d, ∃ C : ℝ, 0 < C ∧ GroupBound.{u,v,w} d s k C) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ GroupBound.{u,v,w} d (s+1) k C := by
  classical
  obtain ⟨p, F, hp, hF, hd, hgeometry⟩ := geometry_bounds.{v,w} d s k
  choose ci hci hi using fun a : Fin (d+1) => ih a.val
  obtain ⟨I, hI, hIc⟩ := finite_real_bound ci
  choose cf hcf htest using fun a : Fin (d+1) => horizontal_test.{u,v,w} hf a.val
  obtain ⟨J, hJ, hJc⟩ := finite_real_bound cf
  let q := p + 1
  let e := p + I*q
  let t := p + e + 3
  let C := e + J*(t+1) + 2*p + 4
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have he : 1 ≤ e := by dsimp [e]; nlinarith
  have ht : 1 ≤ t := by dsimp [t]; linarith
  refine ⟨C, by dsimp [C]; nlinarith, ?_⟩
  intro D Δ b K H hD hΔ hΔ₀ hb hK hH
  let β := exponentBase D b
  have hβb : b ≤ β := base_ge_b D b
  have hβ : 1 ≤ β := hb.trans hβb
  let g := p*b
  let e' := e*β
  let b' := t*β
  let H' := 2*g+H+e'+1
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have he' : 0 ≤ e' := by dsimp [e']; positivity
  have hb' : 1 ≤ b' := by dsimp [b']; nlinarith
  have hH' : 0 ≤ H' := by dsimp [H']; linarith
  have hgb : g + b = q*b := by dsimp [g,q]; ring
  have hqb : 1 ≤ q*b := by nlinarith
  have hhq : 0 ≤ g + H := by linarith
  have hbase : exponentBase D (q*b) ≤ q*β := base_scale D hq
  have htbase : exponentBase D b' ≤ (t+1)*β := by
    have hu := base_ge_b D b
    unfold exponentBase at hu ⊢
    dsimp [b']
    change 1 + t*β + (SpScaleSpec.a0 D : ℝ) + (SpScaleSpec.A1 D : ℝ) ≤ (t+1)*β
    unfold β exponentBase
    nlinarith
  choose ki₁ ki₂ hki₁ hki₂ hquot using fun a =>
    hi a D Δ (q*b) K (g+H) hD hΔ hΔ₀ hqb hK hhq
  choose kf₁ kf₂ hkf₁ hkf₂ hhor using fun a =>
    htest a d D Δ b' J K H' g hD hΔ hΔ₀ hb' (hJc a) hK hH' hg
  obtain ⟨K₁, hK₁, hK₁c⟩ := finite_real_bound (fun a => max (ki₁ a) (kf₁ a))
  obtain ⟨K₂, hK₂, hK₂c⟩ := finite_real_bound (fun a => max (ki₂ a) (kf₂ a))
  refine ⟨K₁, K₂, by linarith, by linarith, ?_⟩
  intro ι l N T r c ε U n z E G X B W γ hN hGram hData
  let S := fun i => Real.log (N i)
  let good := fun i => (F ≤ S i ∧ 3 ≤ S i ∧ 2 ≤ N i) ∧
    IsCharacterTestList D K (N i) (T i) (r i) (z i) (c i) (ε i) (U i) (E i) ∧
    (G i).lowerCentral ((s+1)+1) = ⊥ ∧
    (∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ S i ^ b ∧ ChartSpec.RationalBasis (B i).basis M) ∧
    coordinateNorm (B i).basis (W i) ≤ N i ^ H ∧
    RecordBounds (B i) (N i) (c i) (ε i) (U i) (z i) (E i) (W i) (γ i) (S i ^ b)
  have hgood : ∀ᶠ i in l, good i := by
    filter_upwards [eventually_log_ge hN F, eventually_log_ge hN 3,
      (tendsto_atTop.1 hN) 2, hData] with i h1 h2 h3 hi
    exact ⟨⟨h1,h2,h3⟩, hi⟩
  let ι₀ := Subtype good
  let l₀ : Filter ι₀ := Filter.comap Subtype.val l
  have hS₀ (i : ι₀) : 1 ≤ S i := by have := i.property.1.2.1; linarith
  have hN₀ (i : ι₀) : 0 ≤ N i := by have := i.property.1.2.2; linarith
  choose m hm hmS hmB using fun i : ι₀ => i.property.2.2.2.1
  have geo (i : ι₀) := hgeometry (B i) i.property.2.2.1 (hm i) (hmB i) i.property.1.1 hb (hmS i)
  choose aq haq using fun i : ι₀ => (geo i).1
  choose ah hah using fun i : ι₀ => (geo i).2.1
  let Q (i : ι₀) : CentreQuotient (B i) (aq i).val s (S i ^ g) := (haq i).some
  let P (i : ι₀) : HorizontalQuotient (B i) (ah i).val (S i ^ g) := (hah i).some
  let outcome (i : ι) := CharacterAlternative (B i) (N i) (r i) (c i) (ε i) (U i)
          (z i) (E i) (W i) (γ i) (S i ^ (C*β)) K₁ K₂
  let lifted (i : ι) := ∃ V : (G i).Algebra,
    (∀ x y : (G i).Algebra, ⁅⁅V,x⁆,y⁆ = 0) ∧
    coordinateNorm (B i).basis (W i - V) ≤ S i ^ e'
  -- The centre quotient lowers the cutoff and keeps the original records.
  have hclose : ∀ᶠ i : ι₀ in l₀, lifted i.val ∨ outcome i.val := by
    apply eventually_by_dimension aq
    intro a
    let ι₁ := {i : ι₀ // aq i = a}
    let j (i : ι₁) : ι := i.val.val
    let l₁ : Filter ι₁ := Filter.comap Subtype.val l₀
    have hj : Tendsto j l₁ l := tendsto_comap.comp tendsto_comap
    let Q' (i : ι₁) : CentreQuotient (B (j i)) a.val s (S (j i) ^ g) :=
      i.property ▸ Q i.val
    have hres := hquot a l₁ (N ∘ j) (T ∘ j) (r ∘ j) (c ∘ j) (ε ∘ j) (U ∘ j)
      (n ∘ j) (fun i => z (j i)) (fun i => E (j i))
      (fun i => (Q' i).group) (fun i => (Q' i).model) (fun i => (Q' i).basis)
      (fun i => (Q' i).map.lieMap (W (j i))) (fun i x => (Q' i).map.groupMap (γ (j i) x))
      (hN.comp hj) (hGram.comp_tendsto hj) (Filter.Eventually.of_forall (fun i => by
        have hi := i.val.property
        refine ⟨hi.2.1, (Q' i).cutoff, ?_, ?_, ?_⟩
        · obtain ⟨M, hM, hMb, hB⟩ := (Q' i).height
          exact ⟨M, hM, hMb.trans (rpow_mono_exp (hS₀ i.val) (by rw [← hgb]; linarith)), hB⟩
        · exact projected_direction_bound (B (j i)).basis (Q' i).basis.basis
            (Q' i).map.lieMap.toLinearMap (hN₀ i.val) (hS₀ i.val) hg hi.2.2.2.2.1 (Q' i).project_bound
        · intro x hx
          obtain ⟨hγ, hx'⟩ := hi.2.2.2.2.2 x hx
          obtain ⟨hγ', hx''⟩ := (Q' i).map.project_record (B (j i)).basis
            (Q' i).basis.basis (Real.rpow_nonneg (by linarith [hS₀ i.val]) _) (Q' i).project_bound (N (j i)) (z (j i))
            (c (j i)) (ε (j i)) (U (j i)) (W (j i)) (γ (j i)) x hγ hx'
          refine ⟨hγ', hx''.trans ?_⟩
          exact (Real.rpow_add (by linarith [hS₀ i.val]) g b).symm.le.trans (by rw [hgb]; rfl)))
    filter_upwards [hres] with i hi
    have hs := hS₀ i.val
    have hsp : 0 < S (j i) := by linarith
    have hic : ci a * exponentBase D (q*b) ≤ I*q*β := by
      calc
        _ ≤ I * (q*β) := mul_le_mul (hIc a) hbase (by
          exact le_trans (le_trans (by norm_num) hqb) (base_ge_b D _)) (by linarith)
        _ = _ := by ring
    rcases hi with ⟨Z, hZ, hdist⟩ | ⟨χ, hχ, hχY, hheight, hw, hχe⟩
    · left
      obtain ⟨V, hV, hker⟩ := (Q' i).map.lift_central_approximation (W (j i)) Z hZ
      refine ⟨V, fun x y => ?_, ?_⟩
      · have hx := hker x
        rw [(Q' i).kernel] at hx
        exact (mem_centre_iff _).mp hx y
      · rw [hV]
        refine ((Q' i).lift_bound _).trans ?_
        calc
          _ ≤ S (j i) ^ g * S (j i) ^ (I*q*β) := by
            exact mul_le_mul_of_nonneg_left (hdist.trans (rpow_mono_exp hs hic)) (by positivity)
          _ ≤ _ := by
            rw [← Real.rpow_add hsp]
            exact rpow_mono_exp hs (by dsimp [e',e,g]; nlinarith)
    · right
      have ha : (a.val : ℝ) ≤ S (j i) := by
        have ha' : a.val ≤ d := Nat.le_of_lt_succ a.isLt
        exact (show (a.val : ℝ) ≤ d by exact_mod_cast ha').trans (hd.trans i.val.property.1.1)
      have hh := (Q' i).map.pullback_height (B (j i)) (Q' i).basis χ hχ hχY
        (show 0 ≤ S (j i) ^ (ci a * exponentBase D (q*b)) by positivity)
        (H := S (j i) ^ (C*β)) (Real.one_le_rpow hs (by dsimp [C]; positivity)) hheight
        (L := S (j i) ^ g) (fun x => by simpa [coordinateNorm_basis] using (Q' i).project_bound ((B (j i)).basis x))
        (by
          calc
            _ ≤ S (j i) * S (j i) ^ (I*q*β) * S (j i) ^ g := by
              gcongr
            _ ≤ _ := by
              conv_lhs => lhs; lhs; rw [← Real.rpow_one (S (j i))]
              rw [← Real.rpow_add hsp, ← Real.rpow_add hsp]
              exact rpow_mono_exp hs (by dsimp [C,e,g]; nlinarith [mul_nonneg (show 0 ≤ J*(t+1) by positivity) (show 0 ≤ β by linarith)]))
      obtain ⟨hn, hh, hhheight⟩ := hh
      apply characterAlternative_mono (K₁ := ki₁ a) (K₂ := ki₂ a) ?_ le_rfl
        ((le_max_left _ _).trans (hK₁c a)) ((le_max_left _ _).trans (hK₂c a))
        (list_ratio_nonneg i.val.property.2.1 hs)
      refine ⟨χ.comp (Q' i).map.lieMap.toLinearMap, hn, hh, hhheight, hw, ?_⟩
      intro x hx
      change |χ ((Q' i).map.lieMap (logDefect _ _ _ _ _ _ _ _))| ≤ _
      rw [(Q' i).map.map_logDefect]
      exact hχe x hx
  -- On the scales with a lifted direction, test its induced horizontal adjoint.
  have hfinish : ∀ᶠ i : ι₀ in l₀, CentreApprox (B i).basis (W i) (S i ^ (C*β)) ∨ outcome i := by
    let able := fun i : ι₀ => lifted i.val
    have hab : ∀ᶠ i : Subtype able in Filter.comap Subtype.val l₀,
        CentreApprox (B i.val).basis (W i.val) (S i.val ^ (C*β)) ∨ outcome i.val := by
      apply eventually_by_dimension (fun i : Subtype able => ah i.val)
      intro a
      let ι₂ := {i : Subtype able // ah i.val = a}
      let l₂ : Filter ι₂ := Filter.comap Subtype.val (Filter.comap Subtype.val l₀)
      let j (i : ι₂) : ι := i.val.val.val
      have hj : Tendsto j l₂ l := tendsto_comap.comp (tendsto_comap.comp tendsto_comap)
      let P' (i : ι₂) : HorizontalQuotient (B (j i)) a.val (S (j i) ^ g) :=
        i.property ▸ P i.val.val
      choose V hV hv using fun i : ι₂ => i.val.property
      choose A hA hAn using fun i : ι₂ =>
        adjoint_test_operator (P' i).coord (P' i).kernel (B (j i)).basis (P' i).lift (P' i).inverse
          (V i) (hV i) (Real.rpow_nonneg (by linarith [hS₀ i.val.val]) _)
          (Real.rpow_nonneg (by linarith [hS₀ i.val.val]) _) (P' i).lift_bound (geo i.val.val).2.2.1
      have hpb (i : ι₂) (x : Fin d) : ‖(P' i).coord.project ((B (j i)).basis x)‖ ≤ S (j i) ^ g := by
        simpa [coordinateNorm_basis] using (P' i).project_bound ((B (j i)).basis x)
      have hres := hhor a l₂ (N ∘ j) (T ∘ j) (r ∘ j) (c ∘ j) (ε ∘ j) (U ∘ j)
        (n ∘ j) (fun i => z (j i)) (fun i => E (j i)) (G ∘ j) k d
        (fun i => X (j i)) (fun i => B (j i)) (fun i => (P' i).coord)
        (fun i => W (j i)) (fun i => γ (j i)) A (hN.comp hj) (hGram.comp_tendsto hj)
        (Filter.Eventually.of_forall (fun i => by
          have hi := i.val.val.property
          have hs := hS₀ i.val.val
          have ⟨hw, hAnorm⟩ := test_direction_bound (P' i) (W (j i)) (V i) (A i)
            (show 2 ≤ S (j i) by linarith [hi.1.2.1]) (hN₀ i.val.val) hg hH he'
            hi.2.2.2.2.1 (hv i) (hAn i)
          refine ⟨hs, hi.2.1, hw, hAnorm, hpb i, ?_⟩
          intro x hx
          obtain ⟨hγ, hx'⟩ := hi.2.2.2.2.2 x hx
          refine ⟨hγ, (adjoint_test_defect_bound (P' i).coord (B (j i)).basis (A i) (V i)
            (W (j i)) _ (hA := by positivity) (hp := by positivity) (hM := hA i)
            (geo i.val.val).2.2.1 hx' (hv i) ((P' i).project_bound _)).trans ?_⟩
          exact (adjoint_defect_power hi.1.2.1 hg he').trans
            (rpow_mono_exp hs (by dsimp [g,e',b',t]; nlinarith))))
      filter_upwards [hres] with i hi
      have hs := hS₀ i.val.val
      have hsp : 0 < S (j i) := by linarith
      have hJb : J * exponentBase D b' ≤ J*(t+1)*β := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left htbase (by linarith)
      have hpow : S (j i) ^ (J * exponentBase D b') ≤ S (j i) ^ (J*(t+1)*β) :=
        rpow_mono_exp hs hJb
      rcases hi with hsmall | hchar
      · left
        obtain ⟨Z, hZ, herror⟩ := centre_from_small_adjoint_test (P' i).coord (B (j i)).basis
          (A i) (V i) (W (j i)) (hA i) (hm i.val.val) (hmB i.val.val)
          (show 0 ≤ S (j i) ^ g by positivity) (hsmall.trans hpow) (hpb i) (hv i)
        refine ⟨Z, hZ, herror.trans ?_⟩
        calc
          _ ≤ S (j i) ^ e' + S (j i) ^ g * (S (j i) ^ (J*(t+1)*β) * S (j i) ^ g) := by
            gcongr
            exact (geo i.val.val).2.2.2
          _ ≤ _ := by
            rw [← Real.rpow_add hsp, ← Real.rpow_add hsp]
            refine (log_power_add_bound (show 2 ≤ S (j i) by linarith [i.val.val.property.1.2.1])
              (show e' ≤ e' + (g + (J*(t+1)*β + g)) by linarith [show 0 ≤ J*(t+1)*β by positivity])
              (show g + (J*(t+1)*β + g) ≤ e' + (g + (J*(t+1)*β + g)) by linarith)).trans ?_
            exact rpow_mono_exp hs (by dsimp [C,e',g]; nlinarith)
      · right
        apply characterAlternative_mono (K₁ := kf₁ a) (K₂ := kf₂ a) hchar
          ?_ ((le_max_right _ _).trans (hK₁c a)) ((le_max_right _ _).trans (hK₂c a))
          (list_ratio_nonneg i.val.val.property.2.1 hs)
        calc
          _ ≤ S (j i) ^ (J*(t+1)*β) * S (j i) ^ g :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          _ ≤ _ := by
            rw [← Real.rpow_add hsp]
            exact rpow_mono_exp hs (by dsimp [C,g]; nlinarith [mul_nonneg (show 0 ≤ e by linarith) (show 0 ≤ β by linarith)])
    filter_upwards [hclose, Filter.eventually_comap.mp hab] with i hc hi
    exact hc.elim (fun h => hi ⟨i, h⟩ rfl) Or.inr
  exact eventually_on_subtype hfinish hgood

private theorem groupBound_all (hf : characterTestStatement.{u}) (s k : ℕ) :
    ∀ d, ∃ C : ℝ, 0 < C ∧ GroupBound.{u,v,w} d s k C := by
  induction s with
  | zero =>
    intro d
    refine ⟨1, by norm_num, ?_⟩
    intro D Δ b K H hD hΔ hΔ₀ hb hK hH
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro ι l N T r c ε U n z E G X B W γ hN hGram hData
    filter_upwards [hData, eventually_log_ge hN 1] with i hi hS
    left
    have hG : (G i).lowerCentral 2 = ⊥ := by
      apply le_antisymm _ bot_le
      rw [← hi.2.1]
      exact LieModule.antitone_lowerCentralSeries _ _ _ (by decide : 0 ≤ 1)
    exact abelian_central_alternative hG (B i).basis (W i) (by positivity)
  | succ s ih => exact groupBound_succ hf ih

private theorem characterGroup_of_test (hf : characterTestStatement.{u}) :
    characterGroupStatement.{u,v,w} := by
  intro d s k
  exact groupBound_all hf s k d

/-- Corollary F.2, using the Euclidean character test of Lemma F.1. -/
theorem characterGroup : characterGroupStatement.{u,v,w} :=
  characterGroup_of_test CharacterTest.characterTest

end

end LocalUniformity.CharacterGroup
