import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelCharacter
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsSubgroup
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

open Filter
open scoped BigOperators ContDiff Matrix Topology

namespace LocalUniformity.SpKernelCharacter

open SpInvariantSpec SpInterpolateSpec SpKernelSpec SpGapsSpec SpKernelCharacterSpec

universe w u v

noncomputable section

open LieAlgebrasAndRepresentations.NilpotentBCH
open scoped BchPolynomialSpec

private theorem bch_one {L : Type*} [LieRing L] [LieAlgebra ℝ L] (x y : L) :
    BchPolynomialSpec.lawValue 1 x y = x + y := by
  have hh := BchPolynomial.firstTerms x y
  change product (k := ℚ) 1 x y = x + y
  rw [show (1 : ℕ) = 0 + 1 from rfl, product_succ]
  have hzero : product (k := ℚ) 0 x y = 0 := by
    simpa [product, truncatedPolynomial] using hh.1
  rw [hzero, zero_add]
  exact hh.2.1

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A linear functional annihilating Lie brackets is additive on the
group law in exponential coordinates. -/
theorem horizontal_log_mul {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥)
    (χ : N.Algebra →ₗ[ℝ] ℝ) (hχ : ∀ x y : N.Algebra, χ ⁅x, y⁆ = 0) (g h : N.G) :
    χ (N.log (g * h)) = χ (N.log g) + χ (N.log h) := by
  let f : N.Algebra →ₗ⁅ℝ⁆ ℝ :=
    { χ with
      map_lie' := fun {x y} => by
        change χ ⁅x, y⁆ = ⁅χ x, χ y⁆
        rw [hχ]
        simp [LieRing.of_associative_ring_bracket, mul_comm] }
  have ht : LieModule.lowerCentralSeries ℝ ℝ ℝ 1 = ⊥ := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
    let : LieModule.IsTrivial ℝ ℝ := ⟨fun x y => by
      simp [LieRing.of_associative_ring_bracket, mul_comm]⟩
    exact LieSubmodule.trivial_lie_oper_zero _ _
  have hx : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hB := BchPolynomial.naturality s 1 hx ht f (N.log g) (N.log h)
  rw [Bch.coordinateLaw N s hs]
  change f (BchPolynomialSpec.lawValue s (N.log g) (N.log h)) =
    f (N.log g) + f (N.log h)
  rw [hB, bch_one]


/-- The horizontal character as a homomorphism to the additive real group,
written multiplicatively for the group kernel API. -/
def horizontalLogHom {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥)
    (χ : N.Algebra →ₗ[ℝ] ℝ) (hχ : ∀ x y : N.Algebra, χ ⁅x, y⁆ = 0) :
    N.G →* Multiplicative ℝ :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (χ (N.log g))) fun g h =>
    horizontal_log_mul hs χ hχ g h


private theorem long_word_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (x y : L) (hxy : ⁅x, y⁆ = 0)
    (a : Word (LieAlgebrasAndRepresentations.FormalBCH.Two ℚ)) (ha : 1 < a.length) :
    a.eval (k := ℚ) (inputMap (k := ℚ) x y) = 0 := by
  induction a with
  | letter i => simp [Word.length] at ha
  | bracket a b iha ihb =>
    by_cases h₁ : 1 < a.length
    · simp [Word.eval, iha h₁]
    by_cases h₂ : 1 < b.length
    · simp [Word.eval, ihb h₂]
    cases a with
    | bracket a₁ a₂ =>
      have hpos₁ := a₁.length_pos
      have hpos₂ := a₂.length_pos
      simp only [Word.length] at h₁
      omega
    | letter i =>
      cases b with
      | bracket b₁ b₂ =>
        have hpos₁ := b₁.length_pos
        have hpos₂ := b₂.length_pos
        simp only [Word.length] at h₂
        omega
      | letter j =>
        have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
        change ⁅i 0 • x + i 1 • y, j 0 • x + j 1 • y⁆ = 0
        simp [lie_add, add_lie, smul_lie, lie_smul, lie_self, hxy, hyx]

private theorem bch_eq_add_of_lie_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {s : ℕ} (hs : 1 ≤ s) (x y : L) (hxy : ⁅x, y⁆ = 0) :
    BchPolynomialSpec.lawValue s x y = x + y := by
  change product (k := ℚ) s x y = x + y
  induction s, hs using Nat.le_induction with
  | base => exact bch_one x y
  | succ s hs ih =>
    rw [product_succ, ih]
    suffices (coefficientPolynomial ℚ (s + 1)).eval (inputMap x y) = 0 by rw [this, add_zero]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    have hl := (coefficient_spec ℚ (s + 1)).1 a ha
    rw [long_word_zero x y hxy a.2 (by omega), smul_zero]

/-- Exponentials of two commuting Lie directions multiply by adding their
arguments. This applies when one direction is central in the current subgroup. -/
theorem exp_add_of_lie_eq_zero {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) (x y : N.Algebra) (hxy : ⁅x, y⁆ = 0) :
    N.exp (x + y) = N.exp x * N.exp y := by
  by_cases h : 1 ≤ s
  · rw [← BchPolynomial.exponential N s hs, bch_eq_add_of_lie_eq_zero h x y hxy]
  have he : s = 0 := by omega
  subst s
  have hbot : (⊤ : LieIdeal ℝ N.Algebra) = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hx : x = 0 := by
    have hmem : x ∈ (⊤ : LieIdeal ℝ N.Algebra) := LieSubmodule.mem_top _
    rwa [hbot, LieSubmodule.mem_bot] at hmem
  have hy : y = 0 := by
    have hmem : y ∈ (⊤ : LieIdeal ℝ N.Algebra) := LieSubmodule.mem_top _
    rwa [hbot, LieSubmodule.mem_bot] at hmem
  rw [hx, hy, add_zero, ← BchPolynomial.exponential N 0 hs]
  congr 1
  simpa [BchPolynomialSpec.lawValue, product, truncatedPolynomial] using
    (BchPolynomial.firstTerms (0 : N.Algebra) 0).1.symm



section SubgroupCoordinates

variable {N P : NilpotentLieGroup.{u,v}} {H : Subgroup N.G}
  {S : LieSubalgebra ℝ N.Algebra} (f : P.G ≃* H) (L : P.Algebra ≃ₗ⁅ℝ⁆ S)
  (hexp : ∀ z, (f (P.exp z) : N.G) = N.exp (L z : N.Algebra))

include hexp

/-- The exponential-compatible subgroup chart intertwines logarithms. -/
theorem subgroup_chart_log (p : P.G) :
    N.log (f p : N.G) = (L (P.log p) : N.Algebra) := by
  conv_lhs => rw [← (Bch.diffeomorphism P).2.1 p, hexp, (Bch.diffeomorphism N).1]

/-- The order of the factors in the defect is preserved by restriction to the
subgroup model with its actual lattice. -/
theorem subgroup_chart_defect (W : P.Algebra) (σ : ℝ) (γ : P.G) :
    N.log (N.exp (σ • (L W : N.Algebra)) * (f γ : N.G)⁻¹) =
      (L (P.log (P.exp (σ • W) * γ⁻¹)) : N.Algebra) := by
  rw [← subgroup_chart_log f L hexp]
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hexp, map_smul]
  rfl

/-- A nonzero horizontal character on the subgroup model restricts to a
nonzero linear form on the corresponding Lie subalgebra in ambient coordinates.
The left inverse extends this form linearly to the ambient algebra. -/
theorem extend_subgroup_character {X : FilteredNilmanifold P k}
    (Γ : Subgroup N.G) (hΓ : X.lattice.map f.toMonoidHom = Γ.subgroupOf H)
    (hS : (H : Set N.G) = N.exp '' (S : Set N.Algebra))
    (J : N.Algebra →ₗ[ℝ] P.Algebra)
    (hJ : ∀ z, J (L z : N.Algebra) = z)
    (χ : P.Algebra →ₗ[ℝ] ℝ) (hχ : χ ≠ 0)
    (horiz : CharacterGroupSpec.IsHorizontalCharacter X.lattice χ) :
    let Ψ := χ.comp J
    (∃ r : N.Algebra, N.exp r ∈ H ∧ Ψ r = 1) ∧
    (∀ x y : N.Algebra, N.exp x ∈ H → N.exp y ∈ H → Ψ ⁅x, y⁆ = 0) ∧
    (∀ g ∈ Γ ⊓ H, ∃ n : ℤ, Ψ (N.log g) = (n : ℝ)) := by
  dsimp only
  have hmem : ∀ x : N.Algebra, N.exp x ∈ H → x ∈ S := by
    intro x hx
    change N.exp x ∈ (H : Set N.G) at hx
    rw [hS] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    have hh := congrArg N.log hzx
    rw [(Bch.diffeomorphism N).1, (Bch.diffeomorphism N).1] at hh
    simpa [← hh] using hz
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : P.Algebra, χ z ≠ 0 := by
      contrapose! hχ
      ext z
      exact hχ z
    let r := (χ z)⁻¹ • z
    refine ⟨(L r : N.Algebra), ?_, ?_⟩
    · rw [← hexp]
      exact (f (P.exp r)).property
    · rw [LinearMap.comp_apply, hJ]
      simp [r, hz, smul_eq_mul]
  · intro x y hx hy
    let x' : S := ⟨x, hmem x hx⟩
    let y' : S := ⟨y, hmem y hy⟩
    let x₀ := L.symm x'
    let y₀ := L.symm y'
    have hxy : (L ⁅x₀, y₀⁆ : N.Algebra) = ⁅x, y⁆ := by
      rw [L.map_lie]
      simp [x₀, y₀, x', y']
    rw [← hxy, LinearMap.comp_apply, hJ]
    exact horiz.1 x₀ y₀
  · intro g hg
    have hg' : (⟨g, hg.2⟩ : H) ∈ Γ.subgroupOf H := hg.1
    rw [← hΓ] at hg'
    obtain ⟨p, hp, hpg⟩ := Subgroup.mem_map.mp hg'
    obtain ⟨n, hn⟩ := horiz.2 p hp
    refine ⟨n, ?_⟩
    have hpg' : (f p : N.G) = g := congrArg Subtype.val hpg
    rw [← hpg', subgroup_chart_log f L hexp, LinearMap.comp_apply, hJ, hn]


omit hexp in
/-- A single nonzero rational basis value gives a normalized rational lift. -/
theorem normalized_lift_height {d e : ℕ} (B : Module.Basis (Fin d) ℝ N.Algebra)
    (b : Module.Basis (Fin e) ℝ P.Algebra) (χ : P.Algebra →ₗ[ℝ] ℝ) (hχ : χ ≠ 0)
    (M Q : ℝ) (hM : ∀ j, RationalEntryHeightAtMost (χ (b j)) M)
    (hQ : ∀ j m, RationalEntryHeightAtMost (B.repr (L (b j) : N.Algebra) m) Q) :
    ∃ z : P.Algebra, χ z = 1 ∧
      ∀ m, RationalEntryHeightAtMost (B.repr (L z : N.Algebra) m) (M * Q) := by
  obtain ⟨j, hj⟩ : ∃ j, χ (b j) ≠ 0 := by
    by_contra! h
    exact hχ (b.ext fun j => by simpa using h j)
  obtain ⟨c, hc, hcH⟩ := hM j
  use (χ (b j))⁻¹ • b j
  constructor
  · simp [hj, smul_eq_mul]
  · intro m
    obtain ⟨a, ha, haH⟩ := hQ j m
    refine ⟨c⁻¹ * a, ?_, ?_⟩
    · simp [Rat.cast_mul, Rat.cast_inv, map_smul, smul_eq_mul, hc, ha]
    · have h₁ := (RationalOps.arithmetic c a).2.2.2
      have h₂ := (RationalOps.arithmetic c⁻¹ a).1
      change (RationalOpsSpec.height (c⁻¹ * a) : ℝ) ≤ M * Q
      have h₁' : (RationalOpsSpec.height c⁻¹ : ℝ) ≤ M :=
        (by exact_mod_cast h₁ : (RationalOpsSpec.height c⁻¹ : ℝ) ≤
          (RationalOpsSpec.height c : ℝ)).trans hcH
      exact (by exact_mod_cast h₂ : (RationalOpsSpec.height (c⁻¹ * a) : ℝ) ≤
        (RationalOpsSpec.height c⁻¹ : ℝ) * (RationalOpsSpec.height a : ℝ)).trans
        (mul_le_mul h₁' haH (by positivity) ((show 0 ≤ (RationalOpsSpec.height c : ℝ) by positivity).trans hcH))


end SubgroupCoordinates

/-- Restrict the ambient Lie algebra to the kernel inside the current subgroup
Lie algebra. The bracket condition is needed only on the current subalgebra. -/
def characterLieKernel {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : LieSubalgebra ℝ L) (χ : L →ₗ[ℝ] ℝ)
    (hχ : ∀ x ∈ S, ∀ y ∈ S, χ ⁅x, y⁆ = 0) : LieSubalgebra ℝ L where
  toSubmodule := S.toSubmodule ⊓ LinearMap.ker χ
  lie_mem' := fun {x y} hx hy => ⟨S.lie_mem hx.1 hy.1, LinearMap.mem_ker.mpr (hχ x hx.1 y hy.1)⟩

theorem character_lie_kernel_finrank {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : LieSubalgebra ℝ L) [Module.Finite ℝ S] (χ : L →ₗ[ℝ] ℝ)
    (hχ : ∀ x ∈ S, ∀ y ∈ S, χ ⁅x, y⁆ = 0) (r : S) (hr : χ r = 1) :
    Module.finrank ℝ (characterLieKernel S χ hχ) + 1 = Module.finrank ℝ S := by
  let Ψ := χ.comp S.toSubmodule.subtype
  have hΨ : LinearMap.range Ψ = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨a • r, ?_⟩
    change χ (a • (r : L)) = a
    simp [hr, smul_eq_mul]
  let E : characterLieKernel S χ hχ ≃ₗ[ℝ] LinearMap.ker Ψ :=
    { toFun := fun x => ⟨⟨x, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [E.finrank_eq, add_comm]
  have hf := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hΨ, finrank_top, Module.finrank_self] at hf
  exact hf

theorem kernel_exponential_member {N : NilpotentLieGroup.{u,v}}
    {S : LieSubalgebra ℝ N.Algebra} {H B : Subgroup N.G}
    (hH : (H : Set N.G) = N.exp '' (S : Set N.Algebra))
    (χ : N.Algebra →ₗ[ℝ] ℝ) (hχ : ∀ x ∈ S, ∀ y ∈ S, χ ⁅x, y⁆ = 0)
    (hB : (B : Set N.G) = N.exp '' (characterLieKernel S χ hχ : Set N.Algebra))
    (g : N.G) : g ∈ B ↔ g ∈ H ∧ χ (N.log g) = 0 := by
  change g ∈ (B : Set N.G) ↔ g ∈ (H : Set N.G) ∧ χ (N.log g) = 0
  rw [hB, hH]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, rfl⟩, by
      rw [(Bch.diffeomorphism N).1]
      exact LinearMap.mem_ker.mp hz.2⟩
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    rw [(Bch.diffeomorphism N).1] at h
    exact ⟨z, ⟨hz, LinearMap.mem_ker.mpr h⟩, rfl⟩


/-- The rational kernel calculation supplies an actual real basis: casting
the complementary projection proves spanning after extending the scalars. -/
theorem rational_matrix_real_kernel {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (M : ℕ) (hM : 1 ≤ M) (hA : RationalOpsSpec.MatrixBounded M A) :
    ∃ (r : ℕ) (K : Matrix κ (Fin r) ℚ), r ≤ Fintype.card κ ∧
      LinearIndependent ℝ (K.map (Rat.castHom ℝ)).col ∧
      LinearMap.range (K.map (Rat.castHom ℝ)).mulVecLin =
        LinearMap.ker (A.map (Rat.castHom ℝ)).mulVecLin ∧
      RationalOpsSpec.MatrixBounded
        (RationalOpsSpec.projectionBound (Fintype.card ι) M
          (RationalOpsSpec.inverseBound (Fintype.card κ) M)) K := by
  classical
  obtain ⟨r, K, hr, hli, hker, hK⟩ := RationalOps.kernelBasis A M hM hA
  obtain ⟨S, _, hAS, _⟩ := RationalOps.section A M hM hA
  let P : Matrix κ κ ℚ := 1 - S * A
  have hAP : A * P = 0 := by
    dsimp [P]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAS, sub_self]
  have hAK : A * K = 0 := by
    ext i j
    have hh : K *ᵥ Pi.single j (1 : ℚ) ∈ LinearMap.ker A.mulVecLin :=
      hker ▸ ⟨Pi.single j 1, rfl⟩
    have h := congrFun (LinearMap.mem_ker.mp hh) i
    change (A *ᵥ (K *ᵥ Pi.single j 1)) i = 0 at h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h
    exact h
  have hPcol : ∀ j, ∃ v, K *ᵥ v = P.col j := by
    intro j
    have hmem : P.col j ∈ LinearMap.ker A.mulVecLin := by
      change A *ᵥ P.col j = 0
      rw [← Matrix.mulVec_single_one P j, Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec]
    rw [← hker] at hmem
    exact hmem
  choose T hT using hPcol
  let W : Matrix (Fin r) κ ℚ := fun i j => T j i
  have hKW : K * W = P := by
    ext i j
    exact congrFun (hT j) i
  let A' := A.map (Rat.castHom ℝ)
  let K' := K.map (Rat.castHom ℝ)
  let S' := S.map (Rat.castHom ℝ)
  let W' := W.map (Rat.castHom ℝ)
  have hAK' : A' * K' = 0 := by
    have h := congrArg (fun T : Matrix ι (Fin r) ℚ => T.map (Rat.castHom ℝ)) hAK
    rw [Matrix.map_mul] at h
    exact h.trans (by ext i j; simp)
  have hKW' : K' * W' = 1 - S' * A' := by
    have h := congrArg (fun T : Matrix κ κ ℚ => T.map (Rat.castHom ℝ)) hKW
    rw [Matrix.map_mul] at h
    refine h.trans ?_
    change (1 - S * A).map (Rat.castHom ℝ) = _
    rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_one] <;> simp
  refine ⟨r, K, hr, ?_, ?_, hK⟩
  · exact (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ)).mpr hli
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      change A' *ᵥ (K' *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, hAK', Matrix.zero_mulVec]
    · intro hx
      change A' *ᵥ x = 0 at hx
      refine ⟨W' *ᵥ x, ?_⟩
      change K' *ᵥ (W' *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hKW', Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, sub_zero]


/-- Realize the current subgroup using its intersection lattice. The reference
and adapted bases are both retained, together with the coordinate retraction
needed to transfer the commutator data. -/
theorem realize_current_subgroup (s k : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
      (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
      (H : Subgroup N.G) (S : LieSubalgebra ℝ N.Algebra),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      (H : Set N.G) = N.exp '' (S : Set N.Algebra) → B.subgroupHeightAtMost H M →
      let Q := GridsSpec.budget d M C
      ∃ (e : ℕ) (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
        (f : P.G ≃* H) (L : P.Algebra ≃ₗ⁅ℝ⁆ S)
        (J : N.Algebra →ₗ[ℝ] P.Algebra)
        (b : Module.Basis (Fin e) ℝ P.Algebra) (B' : AdaptedIntegralBasis Y e),
        e ≤ d ∧ Module.finrank ℝ S = e ∧ P.lowerCentral (s + 1) = ⊥ ∧
        (∀ z, (f (P.exp z) : N.G) = N.exp (L z : N.Algebra)) ∧
        Y.lattice.map f.toMonoidHom = X.lattice.subgroupOf H ∧
        (∀ z, J (L z : N.Algebra) = z) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (L (b i) : N.Algebra) j) Q) ∧
        (∀ i j, RationalEntryHeightAtMost (b.repr (J (B.basis i)) j) Q) ∧
        GridsSpec.BoundedChange b B'.basis Q ∧ ChartSpec.RationalBasis B'.basis Q := by
  obtain ⟨C, hgrid⟩ := GridsSubgroup.subgroupGrids.{u,v} s k
  refine ⟨C, ?_⟩
  intro N d M X B H S hs hM hB hHS hHeight
  obtain ⟨_, V, e, a, hV, ha⟩ := hHeight
  have hVS : V = S.toSubmodule := by
    ext x
    change x ∈ (V : Set N.Algebra) ↔ x ∈ (S : Set N.Algebra)
    rw [hV, Set.mem_preimage, hHS]
    constructor
    · rintro ⟨y, hy, heq⟩
      have h := congrArg N.log heq
      rw [(Bch.diffeomorphism N).1, (Bch.diffeomorphism N).1] at h
      simpa [← h] using hy
    · exact Set.mem_image_of_mem N.exp
  subst V
  obtain ⟨U, hU, _, _, _, P, Y, f, L, b, J, _, _, hsP, hed, hexp, hlat, _, _,
    hJ, hLbound, hJbound, _, _, _, _, B', _, hChange, hRat, _⟩ :=
    hgrid N d M X B S e a hs hM hB ha
  have hUH : U = H := SetLike.coe_injective (hU.trans hHS.symm)
  subst U
  have he : Module.finrank ℝ S = e := by
    change Module.finrank ℝ S.toSubmodule = e
    simpa using Module.finrank_eq_card_basis a
  exact ⟨e, P, Y, f, L, J, b, B', hed, he, hsP, hexp, hlat, hJ, hLbound, hJbound, hChange, hRat⟩

open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

/-- Bounds for a linear map in the coordinate sup norm. -/
theorem basis_linear_map_norm {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {d e : ℕ}
    (a : Module.Basis (Fin d) ℝ V) (b : Module.Basis (Fin e) ℝ V')
    (L : V →ₗ[ℝ] V') (M : ℝ) (hM : 0 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (b.repr (L (a i)) j) M) (x : V) :
    ‖b.equivFun (L x)‖ ≤ (d : ℝ) * M * ‖a.equivFun x‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  have hh : b.equivFun (L x) j = ∑ i, a.equivFun x i * b.equivFun (L (a i)) j := by
    have h := congrArg (fun z => b.equivFun (L z) j) (a.sum_repr x).symm
    change _ = ∑ i, a.repr x i * b.equivFun (L (a i)) j
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  rw [hh]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, ‖a.equivFun x‖ * M := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨q, hq, hqM⟩ := hL i j
      rw [norm_mul]
      refine mul_le_mul (norm_le_pi_norm _ i) ?_ (norm_nonneg _) (norm_nonneg _)
      change ‖b.repr (L (a i)) j‖ ≤ M
      rw [← hq]
      exact (rational_norm_le_height q).trans hqM
    _ = _ := by simp; ring

/-- A retraction sends both the logarithmic defect and its bracket with
the reference vector to the corresponding quantities in subgroup coordinates. -/
theorem subgroup_commutator_transfer {N P : NilpotentLieGroup.{u,v}}
    {H : Subgroup N.G} {S : LieSubalgebra ℝ N.Algebra}
    (f : P.G ≃* H) (L : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (hexp : ∀ z, (f (P.exp z) : N.G) = N.exp (L z : N.Algebra))
    (J : N.Algebra →ₗ[ℝ] P.Algebra) (hJ : ∀ z, J (L z : N.Algebra) = z)
    (X : P.Algebra) (σ : ℝ) (γ : P.G) :
    let b := N.exp (σ • (L X : N.Algebra)) * (f γ : N.G)⁻¹
    let b' := P.exp (σ • X) * γ⁻¹
    J (N.log b) = P.log b' ∧ J ⁅(L X : N.Algebra), N.log b⁆ = ⁅X, P.log b'⁆ := by
  dsimp only
  rw [subgroup_chart_defect f L hexp, ← LieSubalgebra.coe_bracket, ← L.map_lie]
  exact ⟨hJ _, hJ _⟩


/-- Coordinatewise sup size is bounded by the Euclidean size used in F.2. -/
theorem sup_norm_le_character_norm {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (x : N.Algebra) :
    ‖B.equivFun x‖ ≤ CharacterGroupSpec.coordinateNorm B x := by
  apply (pi_norm_le_iff_of_nonneg (by
    unfold CharacterGroupSpec.coordinateNorm
    positivity)).2
  intro j
  exact PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin d) ℝ).symm (B.equivFun x)) j

/-- Charts of a fixed dimension, for applying the uniform statement of F.2.
The lattice in each chart is identified with the intersection lattice. -/
structure CharacterChart {ι : Type w} (R : RootData.{w,u,v} ι) (A : DescentData R)
    (e : ℕ) (i : ι) where
  subalgebra : LieSubalgebra ℝ (R.group i).Algebra
  subgroup_eq : (A.subgroup i : Set (R.group i).G) =
    (R.group i).exp '' (subalgebra : Set (R.group i).Algebra)
  model : NilpotentLieGroup.{u,v}
  space : FilteredNilmanifold model R.filtrationDegree
  basis : AdaptedIntegralBasis space e
  groupMap : model.G ≃* A.subgroup i
  lieMap : model.Algebra ≃ₗ⁅ℝ⁆ subalgebra
  retract : (R.group i).Algebra →ₗ[ℝ] model.Algebra
  exp_eq : ∀ z, (groupMap (model.exp z) : (R.group i).G) =
    (R.group i).exp (lieMap z : (R.group i).Algebra)
  lattice_eq : space.lattice.map groupMap.toMonoidHom =
    (R.model i).lattice.subgroupOf (A.subgroup i)
  left_inv : ∀ z, retract (lieMap z : (R.group i).Algebra) = z

/-- Uniform estimates on finitely many dimension strata combine even for
filters which are not eventually concentrated on a single dimension. -/
theorem eventually_of_fin_partition {ι : Type*} {l : Filter ι} {d : ℕ}
    (dimension : ι → Fin d) {p : ι → Prop}
    (h : ∀ k : Fin d, ∀ᶠ i in l ⊓ 𝓟 {i | dimension i = k}, p i) :
    ∀ᶠ i in l, p i := by
  have hh := (eventually_all (ι := Fin d)).mpr
    (fun k => eventually_inf_principal.mp (h k))
  exact hh.mono fun i hi => hi (dimension i) rfl

theorem eventually_split_disjunction {ι : Type*} {l : Filter ι} {p q : ι → Prop}
    (h : ∀ᶠ i in l, p i ∨ q i) :
    ∃ I : Set ι, (∀ᶠ i in l ⊓ 𝓟 I, p i) ∧ (∀ᶠ i in l ⊓ 𝓟 Iᶜ, q i) := by
  refine ⟨{i | p i}, eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi), ?_⟩
  exact eventually_inf_principal.mpr (h.mono fun i hi hp => hi.resolve_left hp)


open private entryHeight_sum_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

/-- A rational map carries a vector of bounded rational coordinates to one
with a fixed polynomial height bound in the target coordinates. -/
theorem rational_coordinate_image {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {d e M : ℕ}
    (a : Module.Basis (Fin d) ℝ V) (b : Module.Basis (Fin e) ℝ V')
    (L : V →ₗ[ℝ] V') (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (b.repr (L (a i)) j) M)
    (x : V) (hx : ∀ i, RationalEntryHeightAtMost (a.repr x i) M) :
    ∀ j, RationalEntryHeightAtMost (b.repr (L x) j)
      (RationalOpsSpec.sumBound d (M * M) : ℕ) := by
  intro j
  have hsum : (∑ i, a.repr x i * b.repr (L (a i)) j) = b.repr (L x) j := by
    have h := congrArg (fun y => b.repr (L y) j) (a.sum_repr x)
    simpa only [map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] using h
  rw [← hsum]
  exact entryHeight_sum_mul hM _ _ hx (fun i => hL i j)

/-- Realize the centre or character kernel once its bounded rational basis
is available. The subgroup height uses the original ambient lattice. -/
theorem exponential_subgroup_height {N : NilpotentLieGroup.{u,v}} {s k d e M : ℕ}
    (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
    (S : LieSubalgebra ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ S)
    (hs : N.lowerCentral (s + 1) = ⊥) (hM : 1 ≤ M)
    (hB : ChartSpec.RationalBasis B.basis M)
    (ha : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M) :
    ∃ U : Subgroup N.G, (U : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
      B.subgroupHeightAtMost U M := by
  obtain ⟨_, hgrid⟩ := Grids.subgroupGrids.{u,v} s k
  obtain ⟨U, hU, hRat, _⟩ := hgrid N d M X B S e a hs hM hB ha
  refine ⟨U, hU, hRat, S.toSubmodule, e, a, ?_, ha⟩
  ext x
  rw [Set.mem_preimage, hU]
  constructor
  · exact Set.mem_image_of_mem _
  · rintro ⟨y, hy, heq⟩
    have h := congrArg N.log heq
    rw [(Bch.diffeomorphism N).1, (Bch.diffeomorphism N).1] at h
    simpa [← h] using hy

section ChartPreparation

variable {ι : Type w} {R : RootData.{w,u,v} ι} {A : DescentData R}


theorem chart_finrank {e : ℕ} {i : ι} (c : CharacterChart R A e i) :
    Module.finrank ℝ c.subalgebra = e := by
  rw [← c.lieMap.toLinearEquiv.finrank_eq]
  simpa using Module.finrank_eq_card_basis c.basis.basis

/-- Lift the lattice constants into a chart identified with the original
intersection lattice. Off the retained list the lifts can be arbitrary. -/
theorem chart_lattice_lifts {e : ℕ} {i : ι} (c : CharacterChart R A e i)
    (h : ∀ r ∈ A.retained i, A.latticeConstant i r ∈ intersectionLattice A i) :
    ∃ γ : Record (R.vertices i) → c.model.G, ∀ r ∈ A.retained i,
      γ r ∈ c.space.lattice ∧ (c.groupMap (γ r) : (R.group i).G) = A.latticeConstant i r := by
  classical
  let γ := fun r => if hr : r ∈ A.retained i then
    c.groupMap.symm ⟨A.latticeConstant i r, (h r hr).2⟩ else 1
  refine ⟨γ, ?_⟩
  intro r hr
  have he : c.groupMap (γ r) = ⟨A.latticeConstant i r, (h r hr).2⟩ := by
    simp [γ, hr]
  refine ⟨?_, congrArg Subtype.val he⟩
  have hmem : c.groupMap (γ r) ∈ (R.model i).lattice.subgroupOf (A.subgroup i) := by
    rw [he]
    exact (h r hr).1
  simpa only [← c.lattice_eq, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] using hmem

theorem CharacterChart.log_mem_subalgebra {e : ℕ} {i : ι} (c : CharacterChart R A e i)
    {x : (R.group i).G} (hx : x ∈ A.subgroup i) :
    (R.group i).log x ∈ c.subalgebra := by
  change x ∈ (A.subgroup i : Set (R.group i).G) at hx
  rw [c.subgroup_eq] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [(Bch.diffeomorphism (R.group i)).1]
  exact hz

theorem CharacterChart.chart_lift_direction {e : ℕ} {i : ι} (c : CharacterChart R A e i)
    {x : (R.group i).Algebra} (hx : x ∈ c.subalgebra) :
    (c.lieMap (c.retract x) : (R.group i).Algebra) = x := by
  let z : c.subalgebra := ⟨x, hx⟩
  have he := c.left_inv (c.lieMap.symm z)
  rw [LieEquiv.apply_symm_apply] at he
  change c.retract x = c.lieMap.symm z at he
  rw [he, LieEquiv.apply_symm_apply]

end ChartPreparation

section HeightEnvelopes

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

/-- Any fixed logarithmic power is absorbed by one power of the real scale.
The power of the real scale can therefore be fixed before the height budget. -/
private theorem eventually_logPower_le_scale (hN : Tendsto R.scale l atTop) (b : ℕ) :
    ∀ᶠ i in l, logScale R i ^ b ≤ R.scale i := by
  have h := ((isLittleO_log_rpow_rpow_atTop (b : ℝ)
    (s := 1) (by norm_num)).comp_tendsto hN).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 0,
    hN.eventually_ge_atTop 0] with i hi hS hN
  change 0 ≤ Real.log (R.scale i) at hS
  simpa only [Function.comp_apply, Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hS b), abs_of_nonneg hN, one_mul, logScale] using hi

private theorem heightEnvelope (d C : ℕ) :
    ∃ c : ℕ, ∀ (S : ℝ) (b M : ℕ), max 2 (d + 2 : ℝ) ≤ S →
      1 ≤ M → (M : ℝ) ≤ 2 * S ^ b →
      (GridsSpec.budget d M C : ℝ) ≤ S ^ (c * (1 + b)) := by
  refine ⟨2 * (d + 2) ^ (3 * C), ?_⟩
  intro S b M hS hM hMS
  have hS₁ : 1 ≤ S := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left ..).trans hS)
  have hS₂ : (d + 2 : ℝ) ≤ S := (le_max_right ..).trans hS
  have hbound : (d + 2 : ℝ) * (M : ℝ) ≤ S ^ (2 * (1 + b)) := by
    calc
      _ ≤ S * (2 * S ^ b) := mul_le_mul hS₂ hMS (by positivity) (by linarith)
      _ ≤ S * (S * S ^ b) := by gcongr; exact (le_max_left ..).trans hS
      _ = S ^ (2 + b) := by rw [pow_add, pow_two]; ring
      _ ≤ _ := pow_le_pow_right₀ hS₁ (by omega)
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  push_cast
  calc
    _ ≤ (S ^ (2 * (1 + b))) ^ ((d + 2) ^ (3 * C)) :=
      pow_le_pow_left₀ (by positivity) hbound _
    _ = _ := by rw [← pow_mul]; congr 1; ring

end HeightEnvelopes

/-- The exponential image of an abelian Lie subalgebra is commutative. -/
theorem exponential_abelian {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hN : N.lowerCentral (s + 1) = ⊥) (Z : LieSubalgebra ℝ N.Algebra)
    (hcomm : ∀ x ∈ Z, ∀ y ∈ Z, ⁅x, y⁆ = 0)
    (B : Subgroup N.G) (hB : (B : Set N.G) = N.exp '' (Z : Set N.Algebra)) :
    ∀ x y : B, x * y = y * x := by
  intro x y
  apply Subtype.ext
  have hx : (x : N.G) ∈ N.exp '' (Z : Set N.Algebra) := hB ▸ x.property
  have hy : (y : N.G) ∈ N.exp '' (Z : Set N.Algebra) := hB ▸ y.property
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  change (x : N.G) * (y : N.G) = (y : N.G) * (x : N.G)
  rw [← hxu, ← hyv, ← exp_add_of_lie_eq_zero hN u v (hcomm u hu v hv),
    ← exp_add_of_lie_eq_zero hN v u (hcomm v hv u hu), add_comm]



/-- A subspace cut out by bounded rational equations has a basis with
bounded rational coordinates in the original basis. -/
theorem basis_of_rational_equations {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} {I : Type} [Fintype I] (b : Module.Basis (Fin d) ℝ V)
    (A : Matrix I (Fin d) ℚ) (T : Submodule ℝ V) (M : ℕ)
    (hM : 1 ≤ M) (hA : RationalOpsSpec.MatrixBounded M A)
    (hT : ∀ x : V, x ∈ T ↔ (A.map (Rat.castHom ℝ)) *ᵥ b.equivFun x = 0) :
    ∃ (r : ℕ) (a : Module.Basis (Fin r) ℝ T), r ≤ d ∧
      ∀ j m, RationalEntryHeightAtMost (b.repr (a j : V) m)
        (RationalOpsSpec.projectionBound (Fintype.card I) M (RationalOpsSpec.inverseBound d M) : ℕ) := by
  classical
  obtain ⟨r, K, hr, hli, hker, hK⟩ := rational_matrix_real_kernel A M hM hA
  let K' := K.map (Rat.castHom ℝ)
  let V₀ := Submodule.span ℝ (Set.range K'.col)
  have hVk : V₀ = LinearMap.ker (A.map (Rat.castHom ℝ)).mulVecLin :=
    (Matrix.range_mulVecLin K').symm.trans hker
  have hmap : T.map b.equivFun.toLinearMap = V₀ := by
    ext y
    rw [hVk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hT x).mp hx
    · intro hy
      have he := b.equivFun.apply_symm_apply y
      refine ⟨b.equivFun.symm y, (hT _).2 ?_, he⟩
      rw [he]
      exact hy
  let L : T ≃ₗ[ℝ] V₀ := b.equivFun.ofSubmodules T V₀ hmap
  let a := (Module.Basis.span hli).map L.symm
  refine ⟨r, a, by simpa using hr, fun j m => ⟨K m j, ?_, ?_⟩⟩
  · have he : (L (a j) : Fin d → ℝ) = K'.col j := by
      simp only [a, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
      exact Module.Basis.coe_span_apply hli j
    exact (congrFun he m).symm
  · change (RationalOpsSpec.height (K m j) : ℝ) ≤ _
    exact_mod_cast (by simpa using hK m j :
      RationalOpsSpec.height (K m j) ≤ RationalOpsSpec.projectionBound
        (Fintype.card I) M (RationalOpsSpec.inverseBound d M))

/-- The real kernel of a rational horizontal functional has a bounded
rational basis in the coordinates of its current subgroup. -/
theorem basis_of_character_kernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (B : Module.Basis (Fin d) ℝ V) (χ : V →ₗ[ℝ] ℝ) (M : ℕ) (hM : 1 ≤ M)
    (hχ : ∀ j, RationalEntryHeightAtMost (χ (B j)) M) :
    ∃ (r : ℕ) (a : Module.Basis (Fin r) ℝ (LinearMap.ker χ)), r ≤ d ∧
      ∀ j m, RationalEntryHeightAtMost (B.repr (a j : V) m)
        (RationalOpsSpec.projectionBound 1 M (RationalOpsSpec.inverseBound d M) : ℕ) := by
  classical
  choose c hc hbound using hχ
  let A : Matrix Unit (Fin d) ℚ := fun _ => c
  have hT (x : V) : x ∈ LinearMap.ker χ ↔ (A.map (Rat.castHom ℝ)) *ᵥ B.equivFun x = 0 := by
    have h := congrArg χ (B.sum_repr x)
    have hsum : (∑ j, (c j : ℝ) * B.equivFun x j) = χ x := by
      simpa only [map_sum, map_smul, smul_eq_mul, hc, Module.Basis.equivFun_apply,
        mul_comm] using h
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      funext u
      change (∑ j, (c j : ℝ) * B.equivFun x j) = 0
      exact hsum.trans hx
    · intro hx
      have hx' := congrFun hx ()
      change (∑ j, (c j : ℝ) * B.equivFun x j) = 0 at hx'
      exact hsum.symm.trans hx'
  simpa using basis_of_rational_equations B A (LinearMap.ker χ) M hM
    (fun _ j => by exact_mod_cast hbound j) hT

/-- The centre is cut out by the rational structure constants of the
current Lie algebra, so its basis height has a fixed polynomial bound. -/
theorem basis_of_center {V : Type*} [LieRing V] [LieAlgebra ℝ V]
    {d : ℕ} (B : Module.Basis (Fin d) ℝ V) (M : ℕ) (hM : 1 ≤ M)
    (hbr : ∀ i j m, RationalEntryHeightAtMost (B.repr ⁅B i, B j⁆ m) M) :
    ∃ (r : ℕ) (a : Module.Basis (Fin r) ℝ (LieAlgebra.center ℝ V)), r ≤ d ∧
      ∀ j m, RationalEntryHeightAtMost (B.repr (a j : V) m)
        (RationalOpsSpec.projectionBound (d * d) M (RationalOpsSpec.inverseBound d M) : ℕ) := by
  classical
  choose c hc hbound using hbr
  let A : Matrix (Fin d × Fin d) (Fin d) ℚ := fun jm k => c k jm.1 jm.2
  have hT (x : V) : x ∈ (LieAlgebra.center ℝ V).toSubmodule ↔
      (A.map (Rat.castHom ℝ)) *ᵥ B.equivFun x = 0 := by
    have hcoord (j m : Fin d) :
        ((A.map (Rat.castHom ℝ)) *ᵥ B.equivFun x) (j, m) = B.repr ⁅x, B j⁆ m := by
      have h := congrArg (fun v => B.repr ⁅v, B j⁆ m) (B.sum_repr x)
      change (∑ k, (c k j m : ℝ) * B.repr x k) = B.repr ⁅x, B j⁆ m
      simpa only [hc, sum_lie, smul_lie, map_sum, map_smul,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm] using h
    change x ∈ LieAlgebra.center ℝ V ↔ _
    rw [LieModule.mem_maxTrivSubmodule]
    constructor
    · intro hx
      funext jm
      rw [hcoord]
      simp only [← lie_skew x (B jm.1), hx, neg_zero, map_zero, Finsupp.zero_apply, Pi.zero_apply]
    · intro hx y
      have hBj (j : Fin d) : ⁅x, B j⁆ = 0 := by
        apply B.equivFun.injective
        funext m
        have hm := congrFun hx (j, m)
        rw [hcoord] at hm
        simpa only [Module.Basis.equivFun_apply, map_zero, Pi.zero_apply] using hm
      have hxy : ⁅x, y⁆ = 0 := by
        rw [← B.sum_repr y, lie_sum]
        simp [lie_smul, hBj]
      rw [← lie_skew, hxy, neg_zero]
  obtain ⟨r, a, hr, ha⟩ := basis_of_rational_equations B A (LieAlgebra.center ℝ V).toSubmodule
    M hM (fun jm j => by exact_mod_cast hbound j jm.1 jm.2) hT
  exact ⟨r, a, hr, by simpa using ha⟩


open private gram_limit gram_eventually_two primeBand_nonempty from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterTest
open private coordinateNorm_le_of_entries from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup
open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

open private root_nilpotency from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate

section Reference

variable {ι : Type w} {l : Filter ι} {R : RootData.{w,u,v} ι} {A : DescentData R}
  {D : ℕ} {Δ K : ℝ} {U : ι → ℝ}

/-- The density bound is strictly positive eventually because the full prime
band contains a prime. -/
theorem retained_eventually_nonempty (hΔ : 0 < Δ) (hN : Tendsto R.scale l atTop)
    (hGram : SpScaleSpec.GramRequirement l D Δ (logScale R) R.primeScale)
    (hList : ∀ᶠ i in l,
      IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
        (A.center i) (A.sign i) (U i) (A.retained i)) :
    ∀ᶠ i in l, (A.retained i).Nonempty := by
  have hT := hList.mono fun i hi => hi.1.2.2.1
  have hband := gram_eventually_two hΔ hN hT (gram_limit hN hGram)
  filter_upwards [hList, hband] with i hi hTi
  have hN' : 1 < R.scale i := hi.1.2.1
  have hv : 0 < (R.vertices i : ℝ) := by exact_mod_cast hi.1.2.2.2.1
  have hp : 0 < (primeCount (R.primeScale i) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (primeBand_nonempty hTi)
  have hpos : 0 < densityThreshold D (R.scale i) (R.primeScale i) (R.vertices i) := by
    unfold densityThreshold
    have hs := Real.log_pos hN'
    positivity
  have hcard := hpos.trans_le hi.2.2.1
  exact Finset.card_pos.mp (by exact_mod_cast hcard)

end Reference

private theorem height_mono {x M N : ℝ} (h : M ≤ N) :
    RationalEntryHeightAtMost x M → RationalEntryHeightAtMost x N :=
  fun ⟨q, hq, hM⟩ => ⟨q, hq, hM.trans h⟩

private theorem subgroup_height_mono {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {B : AdaptedIntegralBasis X d} {G : Subgroup N.G}
    {M Q : ℝ} (h : M ≤ Q) :
    B.subgroupHeightAtMost G M → B.subgroupHeightAtMost G Q := by
  rintro ⟨hr, V, e, a, hV, ha⟩
  exact ⟨hr, V, e, a, hV, fun j m => height_mono h (ha j m)⟩

private theorem coordinates_apply_bound {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (x : N.Algebra) :
    CharacterGroupSpec.coordinateNorm B x ≤ Real.sqrt d * ‖B.equivFun x‖ :=
  coordinateNorm_le_of_entries B x (norm_nonneg _) fun j => norm_le_pi_norm _ j

section RationalChart

variable {ι : Type w} {R : RootData.{w,u,v} ι} {A : DescentData R}

/-- Use the same bound for the adapted chart, its immersion, and its coordinate
retraction. The change from the reference basis to the adapted basis is
included in this bound. -/
structure RationalChart (i : ι) (e : ℕ) (Q : ℕ) extends CharacterChart R A e i where
  nilpotency : model.lowerCentral (R.filtrationDegree + 1) = ⊥
  rationalBasis : ChartSpec.RationalBasis basis.basis Q
  lift_height : ∀ j m, RationalEntryHeightAtMost
    ((R.basis i).basis.repr (lieMap (basis.basis j) : (R.group i).Algebra) m) Q
  retract_height : ∀ m j, RationalEntryHeightAtMost
    (basis.basis.repr (retract ((R.basis i).basis m)) j) Q

theorem rationalCharacterChart (d k : ℕ) :
    ∃ C : ℕ, 0 < C ∧
    ∀ {ι : Type w} (R : RootData.{w,u,v} ι) (A : DescentData R) (i : ι) (b : ℕ),
      R.dimension = d → R.filtrationDegree = k →
      max 2 (d + 2 : ℝ) ≤ logScale R i →
      (∃ e, HasLieDimension R i (A.subgroup i) (e + 1)) →
      (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b) →
      (R.basis i).subgroupHeightAtMost (A.subgroup i) (logScale R i ^ b) →
    ∃ (e : Fin (d + 1)) (Q : ℕ), 1 ≤ Q ∧ (Q : ℝ) ≤ logScale R i ^ (C * (1 + b)) ∧
      Nonempty (RationalChart (R := R) (A := A) i e Q) := by
  obtain ⟨c, hc⟩ := realize_current_subgroup.{u,v} k k
  obtain ⟨a, ha⟩ := heightEnvelope d (c + 1)
  refine ⟨a + 1, by omega, ?_⟩
  intro ι R A i b hd hk hS hdimen hB hG
  let S := logScale R i
  have hS2 : 2 ≤ S := (le_max_left ..).trans hS
  have hS1 : 1 ≤ S := by linarith
  let M := ⌈S ^ b⌉₊
  have hM : 1 ≤ M := by
    exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) from
      (one_le_pow₀ hS1).trans (Nat.le_ceil _))
  have hMS : (M : ℝ) ≤ 2 * S ^ b := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ S ^ b by positivity)
    have hp : 1 ≤ S ^ b := one_le_pow₀ hS1
    dsimp only [M]
    linarith
  obtain ⟨_, V, hV, _⟩ := hdimen
  have hn := root_nilpotency R i
  rcases hd with rfl
  rcases hk with rfl
  obtain ⟨e, P, Y, f, L, J, a₀, B, hed, he, hnP, hexp, hlat, hJ,
    hL, hJb, hChange, hBR⟩ :=
    hc (R.group i) R.dimension M (R.model i) (R.basis i) (A.subgroup i) V
      hn hM (fun j m n => height_mono (Nat.le_ceil _) (hB j m n)) hV
      (subgroup_height_mono (Nat.le_ceil _) hG)
  let Q₀ := GridsSpec.budget R.dimension M c
  have hQ₀ : 1 ≤ Q₀ := hM.trans (GridsInducedCoordinates.inputHeight_le_budget hM)
  let Q := GridsSpec.budget R.dimension M (c + 1)
  have hg : RationalOpsSpec.BoundsAt e Q₀ Q :=
    (RationalOps.iteratedGrowth R.dimension M c e hM hed).1
  have hQ : 1 ≤ Q := hQ₀.trans hg.1
  have hQbound : (Q : ℝ) ≤ S ^ ((a + 1) * (1 + b)) :=
    (ha S b M hS hM hMS).trans (pow_le_pow_right₀ hS1 (by gcongr; omega))
  let chart : CharacterChart R A e i := ⟨V, hV, P, Y, B, f, L, J, hexp, hlat, hJ⟩
  refine ⟨⟨e, by omega⟩, Q, hQ, hQbound, ⟨{
    toCharacterChart := chart
    nilpotency := hnP
    rationalBasis := fun j m n => height_mono (by exact_mod_cast hg.1) (hBR j m n)
    lift_height := ?_
    retract_height := ?_ }⟩⟩
  · intro j m
    let L₀ := V.toSubmodule.subtype.comp L.toLinearEquiv.toLinearMap
    exact height_mono (by exact_mod_cast hg.2.2.1)
      (rational_coordinate_image a₀ (R.basis i).basis L₀ hQ₀ hL _ (hChange.1 j) m)
  · intro m j
    exact height_mono (by exact_mod_cast hg.2.2.1)
      (rational_coordinate_image a₀ B.basis (LinearMap.id : P.Algebra →ₗ[ℝ] P.Algebra)
        hQ₀ hChange.2 (J ((R.basis i).basis m)) (hJb m) j)

end RationalChart

section ExponentialImages

variable {ι : Type w} {R : RootData.{w,u,v} ι} {A : DescentData R}
  {i : ι} {e Q : ℕ}

private def CharacterChart.ambientMap (c : CharacterChart R A e i) :
    c.model.Algebra →ₗ⁅ℝ⁆ (R.group i).Algebra :=
  c.subalgebra.incl.comp c.lieMap.toLieHom

private theorem CharacterChart.ambientMap_injective (c : CharacterChart R A e i) :
    Function.Injective c.ambientMap :=
  Subtype.val_injective.comp c.lieMap.injective

private theorem CharacterChart.exp_mem_iff (c : CharacterChart R A e i)
    (x : (R.group i).Algebra) :
    (R.group i).exp x ∈ A.subgroup i ↔ x ∈ c.subalgebra := by
  constructor
  · intro h
    have hh := c.log_mem_subalgebra h
    rw [(Bch.diffeomorphism (R.group i)).1] at hh
    exact hh
  · intro h
    change _ ∈ (A.subgroup i : Set (R.group i).G)
    rw [c.subgroup_eq]
    exact Set.mem_image_of_mem _ h

/-- An ambient extension of a horizontal form is additive on the current
subgroup. Its values on other group elements do not enter this homomorphism. -/
theorem subgroup_horizontal_log_hom (l : Filter ι) (h : IsDescentState l R A)
    (χ : (i : ι) → (R.group i).Algebra →ₗ[ℝ] ℝ)
    (hχ : ∀ᶠ i in l, ∀ x y, (R.group i).exp x ∈ A.subgroup i →
      (R.group i).exp y ∈ A.subgroup i → χ i ⁅x, y⁆ = 0) :
    ∀ᶠ i in l, ∃ ψ : A.subgroup i →* Multiplicative ℝ,
      ∀ g : A.subgroup i, ψ g = Multiplicative.ofAdd (χ i ((R.group i).log g)) := by
  obtain ⟨b, hb⟩ := h.2.1.2
  filter_upwards [hχ, hb] with j hj hV
  obtain ⟨_, V, d, a, _, hV, _, P, X, f, L, b', _, _, he, hl, _, _⟩ := hV
  have hm (x : P.Algebra) : (R.group j).exp (L x : (R.group j).Algebra) ∈ A.subgroup j := by
    rw [← he]
    exact (f (P.exp x)).property
  let χ₀ := (χ j).comp (V.toSubmodule.subtype.comp L.toLinearEquiv.toLinearMap)
  have hbr (x y : P.Algebra) : χ₀ ⁅x, y⁆ = 0 := by
    change χ j (L ⁅x, y⁆ : (R.group j).Algebra) = 0
    rw [L.map_lie]
    exact hj _ _ (hm x) (hm y)
  obtain ⟨F, hF⟩ := Bch.logarithmFiltration P R.filtrationDegree X.toFilteredLieGroup
  exact ⟨(horizontalLogHom (lowerCentral_eq_bot F) χ₀ hbr).comp
    f.symm.toMonoidHom, fun g => by
      change Multiplicative.ofAdd (χ j (L (P.log (f.symm g)) : (R.group j).Algebra)) = _
      rw [← subgroup_chart_log f L he, MulEquiv.apply_symm_apply]⟩

private theorem chart_transport_basis (c : CharacterChart R A e i) {M r : ℕ}
    (T : LieSubalgebra ℝ c.model.Algebra) (a : Module.Basis (Fin r) ℝ T) (hM : 1 ≤ M)
    (hL : ∀ j m, RationalEntryHeightAtMost
      ((R.basis i).basis.repr (c.ambientMap (c.basis.basis j)) m) M)
    (ha : ∀ j m, RationalEntryHeightAtMost (c.basis.basis.repr (a j : c.model.Algebra) m) M) :
    ∃ b : Module.Basis (Fin r) ℝ (T.map c.ambientMap),
      ∀ j m, RationalEntryHeightAtMost
        ((R.basis i).basis.repr (b j : (R.group i).Algebra) m)
        (RationalOpsSpec.sumBound e (M * M) : ℕ) := by
  let L := Submodule.equivMapOfInjective c.ambientMap.toLinearMap
    c.ambientMap_injective T.toSubmodule
  exact ⟨a.map L, fun j m =>
    rational_coordinate_image c.basis.basis (R.basis i).basis c.ambientMap.toLinearMap
      hM hL (a j) (ha j) m⟩

private theorem rational_form_comp {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {d e M : ℕ}
    (a : Module.Basis (Fin d) ℝ V) (b : Module.Basis (Fin e) ℝ V')
    (L : V →ₗ[ℝ] V') (χ : V' →ₗ[ℝ] ℝ) (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (b.repr (L (a i)) j) M)
    (hχ : ∀ j, RationalEntryHeightAtMost (χ (b j)) M) :
    ∀ i, RationalEntryHeightAtMost ((χ.comp L) (a i))
      (RationalOpsSpec.sumBound e (M * M) : ℕ) := by
  intro i
  have heq : (∑ j, b.repr (L (a i)) j * χ (b j)) = χ (L (a i)) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg χ (b.sum_repr (L (a i)))
  change RationalEntryHeightAtMost (χ (L (a i))) _
  rw [← heq]
  exact entryHeight_sum_mul hM _ _ (hL i) hχ

end ExponentialImages

section GeometryBudget

open private inverseBound_mono sumBound_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private theorem basis_height_budget {d e M rows : ℕ}
    (he : e ≤ d) (hr : rows ≤ d) (hM : 1 ≤ M) :
    RationalOpsSpec.projectionBound rows M (RationalOpsSpec.inverseBound e M) ≤
      GridsSpec.budget d M 2 := by
  let G (j : ℕ) := GridsSpec.budget d M j
  have hM₀ : M ≤ G 0 := GridsInducedCoordinates.inputHeight_le_budget hM
  have hM₁ : M ≤ G 1 := GridsInducedCoordinates.inputHeight_le_budget hM
  have hI := (inverseBound_mono (n := e) hM₀).trans
    (RationalOps.iteratedGrowth d M 0 e hM he).1.2.2.2.2.1
  exact (Nat.mul_le_mul_left 2 (sumBound_mono (Nat.mul_le_mul hM₁ hI))).trans
    (RationalOps.iteratedGrowth d M 1 rows hM hr).1.2.2.2.2.2.1

private theorem square_le_budget {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    M * M ≤ GridsSpec.budget d M 3 := by
  have hh : M ≤ GridsSpec.budget d M 2 := GridsInducedCoordinates.inputHeight_le_budget hM
  have h := (RationalOps.iteratedGrowth d M 2 1 hM hd).1.2.2.1
  exact (Nat.mul_le_mul hh hh).trans (by simpa [RationalOpsSpec.sumBound] using h)

end GeometryBudget

section Payloads

open private sumBound_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

variable {ι : Type w} {R : RootData.{w,u,v} ι} {A : DescentData R}
  {i : ι} {e Q : ℕ} {U : ι → ℝ}

private theorem central_payload_of_chart (c : RationalChart (R := R) (A := A) i e Q)
    (e₀ : ↥(A.retained i)) (Z : c.model.Algebra)
    (hZ : ∀ x : c.model.Algebra, ⁅Z, x⁆ = 0) (M b H : ℕ)
    (hM : 1 ≤ M) (he : e ≤ R.dimension)
    (hQ : Q ≤ M)
    (hB : ChartSpec.RationalBasis (R.basis i).basis M)
    (hBudget : (GridsSpec.budget (R.dimension ^ 2 + 1) M 3 : ℝ) ≤ logScale R i ^ b)
    (hclose : ‖(R.basis i).basis.equivFun (W A U i e₀ - c.ambientMap Z)‖ ≤ logScale R i ^ b)
    (hsize : ‖(R.basis i).basis.equivFun ((R.scale i / U i) • c.ambientMap Z)‖ ≤ R.scale i ^ H) :
    CentralPayload A U i e₀ b H := by
  let Z₀ : LieSubalgebra ℝ c.model.Algebra := (LieAlgebra.center ℝ c.model.Algebra).toLieSubalgebra
  let Z' := Z₀.map c.ambientMap
  have hz0 (x : c.model.Algebra) : x ∈ Z₀ ↔ ∀ y : c.model.Algebra, ⁅x, y⁆ = 0 := by
    change x ∈ LieAlgebra.center ℝ c.model.Algebra ↔ _
    rw [LieModule.mem_maxTrivSubmodule]
    constructor
    · intro h y
      rw [← lie_skew x y, h y, neg_zero]
    · intro h y
      rw [← lie_skew y x, h y, neg_zero]
  have hset : (Z' : Set (R.group i).Algebra) =
      {x | (R.group i).exp x ∈ A.subgroup i ∧
        ∀ y, (R.group i).exp y ∈ A.subgroup i → ⁅x, y⁆ = 0} := by
    ext x
    change x ∈ Z' ↔ _
    rw [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(c.exp_mem_iff _).2 (c.lieMap z).property, fun y hy => ?_⟩
      have h := c.toCharacterChart.chart_lift_direction ((c.exp_mem_iff _).1 hy)
      change c.ambientMap (c.retract y) = y at h
      rw [← h, ← c.ambientMap.map_lie, (hz0 z).1 hz, map_zero]
    · rintro ⟨hx, h⟩
      refine ⟨c.retract x, (hz0 _).2 fun y => c.ambientMap_injective ?_,
        c.toCharacterChart.chart_lift_direction ((c.exp_mem_iff _).1 hx)⟩
      rw [map_zero, c.ambientMap.map_lie]
      have hx' : c.ambientMap (c.retract x) = x :=
        c.toCharacterChart.chart_lift_direction ((c.exp_mem_iff _).1 hx)
      rw [hx']
      exact h _ ((c.exp_mem_iff _).2 (c.lieMap y).property)
  obtain ⟨r, a, hr, ha⟩ := basis_of_center c.basis.basis M hM
    (fun j m n => height_mono (by exact_mod_cast hQ) (c.rationalBasis j m n))
  let d' := R.dimension ^ 2 + 1
  let B (j : ℕ) := GridsSpec.budget d' M j
  have hed : e ≤ d' := by dsimp [d']; nlinarith
  have hrows : e * e ≤ d' := by dsimp [d']; nlinarith
  have hM₂ : M ≤ B 2 := GridsInducedCoordinates.inputHeight_le_budget hM
  obtain ⟨a', ha'⟩ := chart_transport_basis c.toCharacterChart Z₀ a (hM.trans hM₂)
    (fun j m => height_mono (by exact_mod_cast hQ.trans hM₂) (c.lift_height j m))
    (fun j m => height_mono (by exact_mod_cast basis_height_budget hed hrows hM) (ha j m))
  have hGrow := (RationalOps.iteratedGrowth d' M 2 e hM hed).1
  obtain ⟨GZ, hGZ, hheight⟩ := exponential_subgroup_height (R.model i) (R.basis i) Z' a'
    (root_nilpotency R i) (hM.trans (hM₂.trans hGrow.1))
    (fun j m n => height_mono (by exact_mod_cast hM₂.trans hGrow.1) (hB j m n))
    (fun j m => height_mono (by exact_mod_cast hGrow.2.2.1) (ha' j m))
  refine ⟨c.ambientMap Z, GZ, ?_, hGZ.trans (congrArg (Set.image _) hset),
    subgroup_height_mono hBudget hheight, ?_, hclose, hsize⟩
  · rw [← hset]
    exact (LieSubalgebra.mem_map _ _ _).2 ⟨Z, (hz0 _).2 hZ, rfl⟩
  · apply exponential_abelian (root_nilpotency R i) Z' _ GZ hGZ
    intro x hx y hy
    change x ∈ (Z' : Set (R.group i).Algebra) at hx
    change y ∈ (Z' : Set (R.group i).Algebra) at hy
    rw [hset] at hx hy
    exact hx.2 y hy.1

private theorem kernel_payload_of_chart (c : RationalChart (R := R) (A := A) i e Q)
    (e₀ : ↥(A.retained i)) (χ : c.model.Algebra →ₗ[ℝ] ℝ) (hχ : χ ≠ 0)
    (horiz : CharacterGroupSpec.IsHorizontalCharacter c.space.lattice χ)
    (M b : ℕ) (K₁ K₂ : ℝ) (hM : 1 ≤ M) (he : e ≤ R.dimension) (hQ : Q ≤ M)
    (hB : ChartSpec.RationalBasis (R.basis i).basis M)
    (hBudget : (GridsSpec.budget (R.dimension ^ 2 + 1) M 3 : ℝ) ≤ logScale R i ^ b)
    (hχM : ∀ j, RationalEntryHeightAtMost (χ (c.basis.basis j)) M)
    (hW : |(χ.comp c.retract) (W A U i e₀)| ≤ K₁ * (U i / R.radius i))
    (hdef : ∀ r : ↥(A.retained i), |(χ.comp c.retract)
        ((R.group i).log (SpCommutatorSpec.discrepancy A U i e₀ r))| ≤
      K₂ * Real.sqrt (Real.log (logScale R i))) :
    KernelPayload A U i e₀ b K₁ K₂ := by
  let Ψ := χ.comp c.retract
  obtain ⟨_, hh, hi⟩ := extend_subgroup_character c.groupMap c.lieMap c.exp_eq
    (R.model i).lattice c.lattice_eq c.subgroup_eq c.retract c.left_inv χ hχ horiz
  have hbr : ∀ x ∈ c.subalgebra, ∀ y ∈ c.subalgebra, Ψ ⁅x, y⁆ = 0 :=
    fun x hx y hy => hh x y ((c.exp_mem_iff _).2 hx) ((c.exp_mem_iff _).2 hy)
  obtain ⟨z, hz, hzr⟩ := normalized_lift_height c.lieMap (R.basis i).basis c.basis.basis
    χ hχ M M hχM (fun j m => height_mono (by exact_mod_cast hQ) (c.lift_height j m))
  have hΨz : Ψ (c.lieMap z) = 1 := by simpa only [Ψ, LinearMap.comp_apply, c.left_inv] using hz
  let T : LieSubalgebra ℝ c.model.Algebra :=
    { toSubmodule := LinearMap.ker χ
      lie_mem' := fun {x y} _ _ => LinearMap.mem_ker.mpr (horiz.1 x y) }
  let T' := T.map c.ambientMap
  let K := characterLieKernel c.subalgebra Ψ hbr
  have heq : T' = K := by
    ext x
    change x ∈ T.map c.ambientMap ↔ _
    rw [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(c.lieMap y).property, by
        change χ (c.retract (c.lieMap y)) = 0
        rw [c.left_inv]
        exact LinearMap.mem_ker.mp hy⟩
    · intro hx
      have h := c.toCharacterChart.chart_lift_direction (show x ∈ c.subalgebra from hx.1)
      exact ⟨c.retract x, hx.2, h⟩
  obtain ⟨r, a, hr, ha⟩ := basis_of_character_kernel c.basis.basis χ M hM hχM
  let d' := R.dimension ^ 2 + 1
  let B (j : ℕ) := GridsSpec.budget d' M j
  have hed : e ≤ d' := by dsimp [d']; nlinarith
  have hd' : 1 ≤ d' := by dsimp [d']; omega
  have hM₂ : M ≤ B 2 := GridsInducedCoordinates.inputHeight_le_budget hM
  obtain ⟨a', ha'⟩ := chart_transport_basis c.toCharacterChart T a (hM.trans hM₂)
    (fun j m => height_mono (by exact_mod_cast hQ.trans hM₂) (c.lift_height j m))
    (fun j m => height_mono (by exact_mod_cast basis_height_budget hed hd' hM) (ha j m))
  have hGrow := (RationalOps.iteratedGrowth d' M 2 e hM hed).1
  obtain ⟨Gχ, hGχ, hheight⟩ := exponential_subgroup_height (R.model i) (R.basis i) T' a'
    (root_nilpotency R i) (hM.trans (hM₂.trans hGrow.1))
    (fun j m n => height_mono (by exact_mod_cast hM₂.trans hGrow.1) (hB j m n))
    (fun j m => height_mono (by exact_mod_cast hGrow.2.2.1) (ha' j m))
  have hK : (Gχ : Set (R.group i).G) = (R.group i).exp '' (K : Set (R.group i).Algebra) :=
    hGχ.trans (by rw [heq])
  have hBnd : (M : ℝ) * M ≤ logScale R i ^ b :=
    (by exact_mod_cast square_le_budget hd' hM :
      (M : ℝ) * M ≤ (B 3 : ℝ)).trans hBudget
  have hχheight := rational_form_comp (R.basis i).basis c.basis.basis c.retract χ hM
    (fun j m => height_mono (by exact_mod_cast hQ) (c.retract_height j m)) hχM
  have hsum : (RationalOpsSpec.sumBound e (M * M) : ℝ) ≤ logScale R i ^ b :=
    (by exact_mod_cast (sumBound_mono (Nat.mul_le_mul hM₂ hM₂)).trans hGrow.2.2.1 :
        (RationalOpsSpec.sumBound e (M * M) : ℝ) ≤ (B 3 : ℝ)).trans hBudget
  refine ⟨Ψ, c.lieMap z, Gχ, fun m => height_mono hsum (hχheight m),
    (c.exp_mem_iff _).2 (c.lieMap z).property, hΨz, fun m => height_mono hBnd (hzr m),
    hh, hi, ?_, kernel_exponential_member c.subgroup_eq Ψ hbr hK,
    subgroup_height_mono hBudget hheight, ?_, hW, hdef⟩
  · rw [hK]
    congr 1
    ext x
    exact and_congr_left fun _ => (c.exp_mem_iff x).symm
  · letI : Module.Finite ℝ c.model.Algebra := Module.Finite.of_basis c.basis.basis
    letI : Module.Finite ℝ c.subalgebra := Module.Finite.equiv c.lieMap.toLinearEquiv
    refine ⟨Module.finrank ℝ K, ⟨c.subalgebra, c.subgroup_eq, ?_⟩, K, hK, rfl⟩
    exact (character_lie_kernel_finrank _ Ψ hbr (c.lieMap z) hΨz).symm

end Payloads

section ChartApplication

variable {ι : Type w} {l : Filter ι} {R : RootData.{w,u,v} ι} {A : DescentData R}
  {U : ι → ℝ} {i : ι} {e Q : ℕ}

private theorem chart_reference (c : CharacterChart R A e i) (e₀ : ↥(A.retained i))
    (h : A.latticeConstant i e₀ ∈ intersectionLattice A i) :
    c.ambientMap (c.retract (W A U i e₀)) = W A U i e₀ :=
  c.chart_lift_direction (c.subalgebra.smul_mem _ (c.log_mem_subalgebra h.2))

private theorem chart_norm_bound (c : RationalChart (R := R) (A := A) i e Q)
    (x : (R.group i).Algebra) :
    CharacterGroupSpec.coordinateNorm c.basis.basis (c.retract x) ≤
      (Real.sqrt e * R.dimension * Q) * ‖(R.basis i).basis.equivFun x‖ := by
  calc
    _ ≤ Real.sqrt e * ‖c.basis.basis.equivFun (c.retract x)‖ :=
      coordinates_apply_bound _ _
    _ ≤ Real.sqrt e * ((R.dimension : ℝ) * Q * ‖(R.basis i).basis.equivFun x‖) :=
      mul_le_mul_of_nonneg_left
        (basis_linear_map_norm (R.basis i).basis c.basis.basis c.retract Q
          (by positivity) c.retract_height x) (by positivity)
    _ = _ := by ring

private theorem chart_defect (c : CharacterChart R A e i) (e₀ : ↥(A.retained i))
    (h : A.latticeConstant i e₀ ∈ intersectionLattice A i)
    (γ : Record (R.vertices i) → c.model.G)
    (hγ : ∀ r ∈ A.retained i,
      (c.groupMap (γ r) : (R.group i).G) = A.latticeConstant i r)
    (r : ↥(A.retained i)) :
    let w := W A U i e₀
    let z := (R.group i).log (SpCommutatorSpec.discrepancy A U i e₀ r)
    let v := c.retract w
    let y := CharacterGroupSpec.logDefect (R.scale i) (R.positions i) (A.center i)
      (A.sign i) (U i) v (γ) r
    c.retract z = y ∧ c.retract ⁅w, z⁆ = ⁅v, y⁆ := by
  have ht := subgroup_commutator_transfer c.groupMap c.lieMap c.exp_eq c.retract c.left_inv
    (c.retract (W A U i e₀)) (sigma A U i r) (γ r)
  dsimp only at ht ⊢
  have hw : (c.lieMap (c.retract (W A U i e₀)) : (R.group i).Algebra) = W A U i e₀ :=
    chart_reference c e₀ h
  rw [hw, hγ r r.property] at ht
  exact ht

private theorem eventually_scale_div (hN : Tendsto R.scale l atTop) (D : ℕ)
    (hU : ∀ᶠ i in l, smallGapCutoff D (R.scale i) / 2 ≤ U i) :
    ∀ᶠ i in l, 0 < U i ∧ R.scale i / U i ≤ R.scale i ^ 2 := by
  filter_upwards [hU, eventually_logPower_le_scale (R := R) hN (SpScaleSpec.K0 D + 1),
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 2,
    hN.eventually_ge_atTop 2] with j hUj hp hS hNj
  change 2 ≤ logScale R j at hS
  change logScale R j ^ (-(SpScaleSpec.K0 D : ℝ)) / 2 ≤ U j at hUj
  have hSpos : 0 < logScale R j := by linarith
  have h0 : 0 < logScale R j ^ (-(SpScaleSpec.K0 D : ℝ)) / 2 := by positivity
  have hUpos := h0.trans_le hUj
  refine ⟨hUpos, ?_⟩
  have hinv := inv_anti₀ h0 hUj
  rw [Real.rpow_neg hSpos.le, Real.rpow_natCast, inv_div, div_inv_eq_mul] at hinv
  have hpow : 2 * logScale R j ^ SpScaleSpec.K0 D ≤ R.scale j := by
    calc
      _ ≤ logScale R j * logScale R j ^ SpScaleSpec.K0 D := by gcongr
      _ = logScale R j ^ (SpScaleSpec.K0 D + 1) := by rw [pow_succ']
      _ ≤ _ := hp
  rw [div_eq_mul_inv, pow_two]
  exact mul_le_mul_of_nonneg_left (hinv.trans hpow) (by linarith)

end ChartApplication

set_option maxHeartbeats 1500000 in
/-- Apply F.2 on a fixed dimension stratum and construct the two exponential
subgroups in ambient coordinates with a structural height bound. -/
theorem character_in_charts (hF₂ : CharacterGroupSpec.characterGroupStatement.{w,u,v})
    (d k e c : ℕ) (he : e ≤ d) :
    ∃ C : ℕ, 0 < C ∧
    ∀ (D b H : ℕ) (Δ K : ℝ), 1 ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta → 1 ≤ K →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
      (U : ι → ℝ) (ref : (i : ι) → ↥(A.retained i)) (Q : ι → ℕ)
      (chart : (i : ι) → RationalChart (R := R) (A := A) i e (Q i)),
      R.dimension = d → R.filtrationDegree = k → Tendsto R.scale l atTop →
      SpScaleSpec.GramRequirement l D Δ (logScale R) R.primeScale →
      (∀ᶠ i in l, IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i)
          (R.positions i) (A.center i) (A.sign i) (U i) (A.retained i) ∧
        (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b) ∧
        1 ≤ Q i ∧ (Q i : ℝ) ≤ logScale R i ^ (c * (1 + b)) ∧
        ∀ r ∈ A.retained i, A.latticeConstant i r ∈ intersectionLattice A i) →
      ReferenceBounds l A U b H →
      ∀ᶠ i in l, CentralPayload A U i (ref i)
          (C * (1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D)) (5 * (1 + H)) ∨
        KernelPayload A U i (ref i) (C * (1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D)) K₁ K₂ := by
  classical
  obtain ⟨F, hF, hF₂⟩ := hF₂ e k k
  obtain ⟨a, ha⟩ := heightEnvelope (d ^ 2 + 1) 3
  let f := ⌈F⌉₊
  let G := (f + 1) * (c + 5)
  let C := (a + 2) * (G + c + 3)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro D b H Δ K hD hΔ hΔ' hK
  let p := c * (1 + b) + b + 2
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by dsimp [p]; omega)
  obtain ⟨K₁, K₂, hK₁, hK₂, hchar⟩ := hF₂ D Δ p K (H + 1 : ℕ) hD hΔ hΔ' hp hK
    (by positivity)
  refine ⟨K₁, K₂, hK₁, hK₂, ?_⟩
  intro ι l R A U ref Q chart hd hk hN hGram hdata href
  subst k
  choose γ hγ using fun i (h : ∀ r ∈ A.retained i, A.latticeConstant i r ∈ intersectionLattice A i) =>
    chart_lattice_lifts (chart i).toCharacterChart h
  let γ' (i : ι) : Record (R.vertices i) → (chart i).model.G :=
    if h : ∀ r ∈ A.retained i, A.latticeConstant i r ∈ intersectionLattice A i then γ i h else fun _ => 1
  have hγ' (i : ι) (h : ∀ r ∈ A.retained i, A.latticeConstant i r ∈ intersectionLattice A i) :
      ∀ r ∈ A.retained i, γ' i r ∈ (chart i).space.lattice ∧
        ((chart i).groupMap (γ' i r) : (R.group i).G) = A.latticeConstant i r := by
    simpa only [γ', dif_pos h] using hγ i h
  let x (i : ι) := (chart i).retract (W A U i (ref i))
  have hlarge : ∀ᶠ i in l, max 2 (d ^ 2 + 3 : ℝ) ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop _
  have hnrm : ∀ᶠ i in l, Real.sqrt e * R.dimension * Q i ≤ logScale R i ^ (c * (1 + b) + 2) := by
    filter_upwards [hlarge, hdata] with i hs hi
    have hS₁ : 1 ≤ logScale R i := by have := (le_max_left ..).trans hs; linarith
    have hSd : (d : ℝ) ≤ logScale R i := by
      have hh := (le_max_right ..).trans hs
      nlinarith
    have hSe : Real.sqrt e ≤ logScale R i := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by linarith, (by exact_mod_cast he : (e : ℝ) ≤ d).trans
        (hSd.trans (by nlinarith))⟩
    rw [pow_add, pow_two, hd]
    calc
      _ ≤ logScale R i * logScale R i * logScale R i ^ (c * (1 + b)) := by
        exact mul_le_mul (mul_le_mul hSe hSd (by positivity) (by positivity)) hi.2.2.2.1
          (by positivity) (by positivity)
      _ = _ := by ring
  have hmodel :
      ∀ᶠ i in l,
        IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
          (A.center i) (A.sign i) (U i) (A.retained i) ∧
        (chart i).model.lowerCentral (R.filtrationDegree + 1) = ⊥ ∧
        (∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ Real.log (R.scale i) ^ (p : ℝ) ∧
          ChartSpec.RationalBasis (chart i).basis.basis M) ∧
        CharacterGroupSpec.coordinateNorm (chart i).basis.basis (x i) ≤ R.scale i ^ ((H + 1 : ℕ) : ℝ) ∧
        ∀ r ∈ A.retained i, γ' i r ∈ (chart i).space.lattice ∧
          let y := CharacterGroupSpec.logDefect (R.scale i) (R.positions i) (A.center i)
            (A.sign i) (U i) (x i) (γ' i) r
          CharacterGroupSpec.coordinateNorm (chart i).basis.basis y +
            CharacterGroupSpec.coordinateNorm (chart i).basis.basis ⁅x i, y⁆ ≤ Real.log (R.scale i) ^ (p : ℝ) := by
    filter_upwards [hlarge, hdata, href, hnrm,
      eventually_logPower_le_scale (R := R) hN (c * (1 + b) + 2)] with i hs hi hw hnorm hlog
    obtain ⟨hlist, hb, hQ, hQb, hlat⟩ := hi
    have hS₁ : 1 ≤ logScale R i := by have := (le_max_left ..).trans hs; linarith
    have hwb := hw (ref i)
    refine ⟨hlist, (chart i).nilpotency, ⟨Q i, hQ, ?_, (chart i).rationalBasis⟩, ?_, ?_⟩
    · rw [Real.rpow_natCast]
      exact hQb.trans (pow_le_pow_right₀ hS₁ (by dsimp [p]; omega))
    · rw [Real.rpow_natCast]
      calc
        _ ≤ (Real.sqrt e * R.dimension * Q i) * ‖(R.basis i).basis.equivFun (W A U i (ref i))‖ :=
          chart_norm_bound (chart i) _
        _ ≤ R.scale i * R.scale i ^ H := mul_le_mul (hnorm.trans hlog) hwb.1
          (norm_nonneg _) ((by positivity : 0 ≤ Real.sqrt e * R.dimension * Q i).trans (hnorm.trans hlog))
        _ = _ := by rw [pow_succ']
    · intro r hr
      refine ⟨(hγ' i hlat r hr).1, ?_⟩
      have ht := chart_defect (U := U) (chart i).toCharacterChart (ref i) (hlat _ (ref i).property)
        (γ' i) (fun r hr => (hγ' i hlat r hr).2) ⟨r, hr⟩
      dsimp only at ht
      let w := W A U i (ref i)
      let z := (R.group i).log (SpCommutatorSpec.discrepancy A U i (ref i) ⟨r, hr⟩)
      change CharacterGroupSpec.coordinateNorm (chart i).basis.basis _ +
        CharacterGroupSpec.coordinateNorm (chart i).basis.basis _ ≤ _
      dsimp only [x]
      rw [← ht.2, ← ht.1, Real.rpow_natCast]
      calc
        _ ≤ (Real.sqrt e * R.dimension * Q i) *
            (‖(R.basis i).basis.equivFun z‖ + ‖(R.basis i).basis.equivFun ⁅w, z⁆‖) := by
          rw [mul_add]
          exact add_le_add (chart_norm_bound (chart i) _) (chart_norm_bound (chart i) _)
        _ ≤ logScale R i ^ (c * (1 + b) + 2) * logScale R i ^ b :=
          mul_le_mul hnorm (hwb.2 ⟨r, hr⟩) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; dsimp [p]; omega
  have ha' := hchar l R.scale R.primeScale R.radius A.center A.sign U R.vertices R.positions
    A.retained (fun i => (chart i).model) (fun i => (chart i).space)
    (fun i => (chart i).basis) x γ' hN hGram hmodel
  let T := 1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D
  have hT : 1 ≤ T := by dsimp [T]; omega
  let B := G * T
  have hcBT : c * (1 + b) ≤ B := by
    have hbT : 1 + b ≤ T := by dsimp [T]; omega
    have hcG : c ≤ G := by dsimp [G]; nlinarith
    exact Nat.mul_le_mul hcG hbT
  have hqBT : F * (1 + (p : ℝ) + SpScaleSpec.a0 D + SpScaleSpec.A1 D) ≤ (B : ℕ) := by
    have hFf : F ≤ f := Nat.le_ceil _
    have hpre : 1 + (p : ℝ) + SpScaleSpec.a0 D + SpScaleSpec.A1 D ≤ (c + 5 : ℝ) * T := by
      dsimp [p, T]; push_cast; nlinarith
    dsimp [B, G]; push_cast
    rw [mul_assoc]
    exact mul_le_mul (by linarith) hpre (by positivity) (by positivity)
  have hCB : 1 + c * (1 + b) + B ≤ C * T := by
    calc
      _ ≤ (1 + c + G) * T := by
        dsimp only [B]
        rw [Nat.add_mul, Nat.add_mul, one_mul]
        have hbT : 1 + b ≤ T := by dsimp [T]; omega
        have hb := Nat.mul_le_mul_left c hbT
        omega
      _ ≤ C * T := Nat.mul_le_mul_right T (by dsimp [C]; nlinarith)
  have hCgeom : a * (1 + B) ≤ C * T := by
    have hh : 1 + B ≤ (G + 1) * T := by
      dsimp [B]; rw [Nat.add_mul, one_mul]; omega
    exact (Nat.mul_le_mul_left a hh).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right T (by dsimp [C]; nlinarith))
  have hThin := eventually_scale_div (R := R) hN D (U := U)
    (hdata.mono fun _ h => h.1.2.1.2.2.1)
  filter_upwards [ha', hdata, href, hlarge, hThin, hN.eventually_ge_atTop 2,
    eventually_logPower_le_scale (R := R) hN (C * T)] with i hi hdi hri hs hU hn hLog
  let S := logScale R i
  have hS₁ : 1 ≤ S := by have := (le_max_left ..).trans hs; linarith
  have hSb : (d : ℝ) ≤ S := by have := (le_max_right ..).trans hs; nlinarith
  have hWB := hri (ref i)
  let M := ⌈S ^ B⌉₊
  have hM : 1 ≤ M := by
    exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) from (one_le_pow₀ hS₁).trans (Nat.le_ceil _))
  have hMS : (M : ℝ) ≤ 2 * S ^ B := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ S ^ B by positivity)
    have hp : 1 ≤ S ^ B := one_le_pow₀ hS₁
    dsimp only [M]
    linarith
  have hQ' : Q i ≤ M := by
    exact_mod_cast (hdi.2.2.2.1.trans ((pow_le_pow_right₀ hS₁ hcBT).trans (Nat.le_ceil _)))
  have hbB : b ≤ B := by
    have hG : 1 ≤ G := Nat.mul_pos (by omega) (by omega)
    exact (show b ≤ T by dsimp [T]; omega).trans (Nat.le_mul_of_pos_left _ hG)
  have hMB : ChartSpec.RationalBasis (R.basis i).basis M :=
    fun j m n => height_mono
      ((pow_le_pow_right₀ hS₁ hbB).trans (Nat.le_ceil _))
      (hdi.2.1 j m n)
  have hgeom : (GridsSpec.budget (R.dimension ^ 2 + 1) M 3 : ℝ) ≤ S ^ (C * T) := by
    rw [hd]
    exact (ha S B M (by push_cast; convert hs using 2 <;> ring) hM hMS).trans (pow_le_pow_right₀ hS₁ hCgeom)
  have hq : S ^ (F * (1 + (p : ℝ) + SpScaleSpec.a0 D + SpScaleSpec.A1 D)) ≤ S ^ B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hS₁ hqBT
  let c₀ := chart i
  have hw : c₀.ambientMap (x i) = W A U i (ref i) :=
    chart_reference c₀.toCharacterChart (ref i) (hdi.2.2.2.2 _ (ref i).property)
  rcases hi with ⟨Z, hZ, hz⟩ | ⟨χ, hχ, hhorizontal, hrational, hbW, hbdef⟩
  · left
    have hnorm := basis_linear_map_norm c₀.basis.basis (R.basis i).basis
      c₀.ambientMap.toLinearMap (Q i) (by positivity) c₀.lift_height (x i - Z)
    rw [show c₀.ambientMap.toLinearMap (x i - Z) =
        W A U i (ref i) - c₀.ambientMap Z by
          rw [map_sub]; exact congrArg (fun a => a - c₀.ambientMap Z) hw] at hnorm
    have hclose : ‖(R.basis i).basis.equivFun (W A U i (ref i) - c₀.ambientMap Z)‖ ≤ S ^ (C * T) := by
      calc
        _ ≤ (e : ℝ) * Q i * S ^ B :=
          hnorm.trans (mul_le_mul_of_nonneg_left
            ((sup_norm_le_character_norm _ _).trans (hz.trans hq)) (by positivity))
        _ ≤ S * S ^ (c * (1 + b)) * S ^ B := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul ((by exact_mod_cast he : (e : ℝ) ≤ d).trans hSb)
              hdi.2.2.2.1 (by positivity) (by positivity)) (by positivity)
        _ ≤ _ := by
          have heq : S * S ^ (c * (1 + b)) * S ^ B = S ^ (1 + c * (1 + b) + B) := by
            rw [pow_add, pow_add, pow_one]
          rw [heq]
          exact pow_le_pow_right₀ hS₁ hCB
    have hZsize : ‖(R.basis i).basis.equivFun (c₀.ambientMap Z)‖ ≤ R.scale i ^ (H + 2) := by
      let w := W A U i (ref i)
      let z := c₀.ambientMap Z
      have hh : z = w - (w - z) := by abel
      have hn' : 1 ≤ R.scale i := by linarith
      calc
        _ ≤ ‖(R.basis i).basis.equivFun w‖ + ‖(R.basis i).basis.equivFun (w - z)‖ := by
          change ‖(R.basis i).basis.equivFun z‖ ≤ _
          conv_lhs => rw [hh, map_sub]
          exact norm_sub_le _ _
        _ ≤ R.scale i ^ H + R.scale i := add_le_add hWB.1 (hclose.trans hLog)
        _ ≤ R.scale i ^ (H + 2) := by
          have ha := pow_le_pow_right₀ hn' (show H ≤ H + 1 by omega)
          have hb : R.scale i ≤ R.scale i ^ (H + 1) := by
            simpa using pow_le_pow_right₀ hn' (show 1 ≤ H + 1 by omega)
          rw [show H + 2 = (H + 1) + 1 by omega, pow_succ]
          nlinarith
    refine central_payload_of_chart c₀ (ref i) Z hZ M (C * T) _ hM (by omega) hQ'
      hMB hgeom hclose ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hU.1.le)]
    exact (mul_le_mul hU.2 hZsize (norm_nonneg _) (by positivity)).trans (by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by omega))
  · right
    apply kernel_payload_of_chart c₀ (ref i) χ hχ hhorizontal M (C * T) K₁ K₂
      hM (by omega) hQ' hMB hgeom
    · intro j
      obtain ⟨q, heq, hheight⟩ := hrational j
      exact ⟨q, heq, (hheight.trans hq).trans (Nat.le_ceil _)⟩
    · exact hbW
    · intro r
      have ht := chart_defect (U := U) c₀.toCharacterChart (ref i)
        (hdi.2.2.2.2 _ (ref i).property) (γ' i) (fun r hr => (hγ' i hdi.2.2.2.2 r hr).2) r
      change |χ (c₀.retract _)| ≤ _
      rw [ht.1]
      exact hbdef r r.property

section Reindex

variable {ι κ : Type w}

/-- Restrict a root family along an index map, leaving every pointwise datum
unchanged. -/
private def reindexRoot (R : RootData.{w,u,v} ι) (f : κ → ι) : RootData.{w,u,v} κ where
  group := R.group ∘ f
  filtrationDegree := R.filtrationDegree
  dimension := R.dimension
  model i := R.model (f i)
  basis i := R.basis (f i)
  scale := R.scale ∘ f
  radius := R.radius ∘ f
  root := R.root ∘ f
  primeScale := R.primeScale ∘ f
  vertices := R.vertices ∘ f
  positions i := R.positions (f i)
  records i := R.records (f i)
  trajectory i := R.trajectory (f i)

private def reindexState {R : RootData.{w,u,v} ι} (A : DescentData R) (f : κ → ι) :
    DescentData (reindexRoot R f) where
  subgroup i := A.subgroup (f i)
  g i := A.g (f i)
  factorCount := A.factorCount
  factor i := A.factor (f i)
  center := A.center ∘ f
  sign := A.sign ∘ f
  retained i := A.retained (f i)
  error i := A.error (f i)
  latticeConstant i := A.latticeConstant (f i)

private def reindexChart {R : RootData.{w,u,v} ι} {A : DescentData R} {e Q : ℕ}
    (f : κ → ι) (i : κ) (c : RationalChart (R := R) (A := A) (f i) e Q) :
    RationalChart (R := reindexRoot R f) (A := reindexState A f) i e Q :=
  { toCharacterChart := ⟨c.subalgebra, c.subgroup_eq, c.model, c.space, c.basis,
      c.groupMap, c.lieMap, c.retract, c.exp_eq, c.lattice_eq, c.left_inv⟩
    nilpotency := c.nilpotency
    rationalBasis := c.rationalBasis
    lift_height := c.lift_height
    retract_height := c.retract_height }

end Reindex

private theorem central_payload_mono {ι : Type w} {R : RootData.{w,u,v} ι}
    {A : DescentData R} {U : ι → ℝ} {i : ι} {e₀ : ↥(A.retained i)} {b b' H H' : ℕ}
    (hS : 1 ≤ logScale R i) (hN : 1 ≤ R.scale i) (hb : b ≤ b') (hH : H ≤ H') :
    CentralPayload A U i e₀ b H → CentralPayload A U i e₀ b' H' := by
  rintro ⟨Z, GZ, hZ, hGZ, hheight, hcomm, hW, hsize⟩
  have hb' := pow_le_pow_right₀ hS hb
  exact ⟨Z, GZ, hZ, hGZ, subgroup_height_mono hb' hheight, hcomm, hW.trans hb',
    hsize.trans (pow_le_pow_right₀ hN hH)⟩

private theorem kernel_payload_mono {ι : Type w} {R : RootData.{w,u,v} ι}
    {A : DescentData R} {U : ι → ℝ} {i : ι} {e₀ : ↥(A.retained i)}
    {b b' : ℕ} {K₁ K₂ K₁' K₂' : ℝ}
    (hS : 1 ≤ logScale R i) (hb : b ≤ b') (h₁ : K₁ ≤ K₁') (h₂ : K₂ ≤ K₂')
    (hU : 0 ≤ U i) (hr : 0 ≤ R.radius i) :
    KernelPayload A U i e₀ b K₁ K₂ → KernelPayload A U i e₀ b' K₁' K₂' := by
  rintro ⟨χ, z, G, hχ, hz, hn, hzr, hh, hi, hG, hK, hheight, hd, hW, hdef⟩
  have hb' := pow_le_pow_right₀ hS hb
  exact ⟨χ, z, G, fun m => height_mono hb' (hχ m), hz, hn,
    fun m => height_mono hb' (hzr m), hh, hi, hG, hK,
    subgroup_height_mono hb' hheight, hd, hW.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),
    fun r => (hdef r).trans (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))⟩

set_option maxHeartbeats 1500000 in
private theorem kernelCharacter_of_characterGroup
    (hF₂ : CharacterGroupSpec.characterGroupStatement.{w,u,v}) :
    kernelCharacterStatement.{w,u,v} := by
  classical
  intro d k
  obtain ⟨c, hc, hchart⟩ := rationalCharacterChart.{w,u,v} d k
  choose C hC hfixed using fun e : Fin (d + 1) =>
    character_in_charts.{w,u,v} hF₂ d k e.val c (by omega)
  let C' := 5 + ∑ e, C e
  refine ⟨C', by dsimp [C']; positivity, ?_⟩
  intro D b H Δ K hD hΔ hΔ' hK
  choose K₁ K₂ hK₁ hK₂ hpayload using fun e =>
    hfixed e D b H Δ K hD hΔ hΔ' hK
  let K₁' := 1 + ∑ e, K₁ e
  let K₂' := 1 + ∑ e, K₂ e
  have hmax₁ (e : Fin (d + 1)) : K₁ e ≤ K₁' := by
    have hh := Finset.single_le_sum (f := K₁) (fun e _ => (hK₁ e).le) (Finset.mem_univ e)
    dsimp only [K₁']; linarith
  have hmax₂ (e : Fin (d + 1)) : K₂ e ≤ K₂' := by
    have hh := Finset.single_le_sum (f := K₂) (fun e _ => (hK₂ e).le) (Finset.mem_univ e)
    dsimp only [K₂']; linarith
  have hs₁ : 0 ≤ ∑ e, K₁ e := Finset.sum_nonneg fun e _ => (hK₁ e).le
  have hs₂ : 0 ≤ ∑ e, K₂ e := Finset.sum_nonneg fun e _ => (hK₂ e).le
  refine ⟨K₁', K₂', by dsimp [K₁']; linarith, by dsimp [K₂']; linarith, ?_⟩
  intro ι l R A U hd hk hs hGram hdata href
  let T := 1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D
  let β := C' * T
  let H' := C' * (1 + H)
  have hN := hs.1.1
  have hlist := hdata.mono fun i h => h.1
  have hne := retained_eventually_nonempty hΔ hN hGram hlist
  let ref (i : ι) : Option ↥(A.retained i) :=
    if h : (A.retained i).Nonempty then some ⟨h.choose, h.choose_spec⟩ else none
  let Good (i : ι) (e : Fin (d + 1)) : Prop :=
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ logScale R i ^ (c * (1 + b)) ∧
      Nonempty (RationalChart (R := R) (A := A) i e Q)
  have hGood : ∀ᶠ i in l, ∃ e, Good i e := by
    filter_upwards [hdata, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (max 2 (d + 2 : ℝ))]
      with i hi hS
    exact hchart R A i b hd hk hS hi.2.1 hi.2.2.1 hi.2.2.2
  let dim (i : ι) : Fin (d + 1) := if h : ∃ e, Good i e then h.choose else 0
  have hdim : ∀ᶠ i in l, Good i (dim i) :=
    hGood.mono fun i h => by simpa only [dim, dif_pos h] using h.choose_spec
  let P (i : ι) : Prop := ∃ e₀, ref i = some e₀ ∧ CentralPayload A U i e₀ β H'
  let RQ (i : ι) : Prop := ∃ e₀, ref i = some e₀ ∧ KernelPayload A U i e₀ β K₁' K₂'
  suffices h : ∀ᶠ i in l, P i ∨ RQ i by
    obtain ⟨I, hI, hIc⟩ := eventually_split_disjunction h
    exact ⟨I, ref, hI, hIc⟩
  apply eventually_of_fin_partition dim
  intro e
  let J : Set ι := {i | dim i = e ∧ Good i e ∧ (A.retained i).Nonempty}
  let f : J → ι := Subtype.val
  let l' : Filter J := Filter.comap f l
  have hf : Tendsto f l' l := Filter.map_comap_le
  choose Q hQ hQbound hcharts using fun i : J => i.property.2.1
  let R' := reindexRoot R f
  let A' := reindexState A f
  let ref' (i : J) : ↥(A.retained (f i)) := ⟨i.property.2.2.choose, i.property.2.2.choose_spec⟩
  let charts (i : J) := reindexChart f i (hcharts i).some
  have href' : ReferenceBounds l' A' (U ∘ f) b H := hf.eventually href
  have hd' : R'.dimension = d := hd
  have hk' : R'.filtrationDegree = k := hk
  have hn' : Tendsto R'.scale l' atTop := hN.comp hf
  have hGram' : SpScaleSpec.GramRequirement l' D Δ (logScale R') R'.primeScale :=
    hGram.comp_tendsto hf
  have hdata' :
      ∀ᶠ i in l',
        IsCharacterTestList D K (R'.scale i) (R'.primeScale i) (R'.radius i) (R'.positions i)
          (A'.center i) (A'.sign i) ((U ∘ f) i) (A'.retained i) ∧
        (R'.basis i).structureConstantsHeightAtMost (logScale R' i ^ b) ∧
        1 ≤ Q i ∧ (Q i : ℝ) ≤ logScale R' i ^ (c * (1 + b)) ∧
        ∀ r ∈ A'.retained i, A'.latticeConstant i r ∈ intersectionLattice A' i := by
    have hlat := hf.eventually hs.2.2.2.2.2.2.2
    filter_upwards [hf.eventually hdata, hlat] with i hi hl
    exact ⟨hi.1, hi.2.2.1, hQ i, hQbound i, fun r hr => (hl.2.2.2 r hr).1⟩
  have hbranch := hpayload e l' R' A' (U ∘ f) ref' Q charts hd' hk' hn' hGram' hdata' href'
  have hCe : C e ≤ C' := by
    have hh := Finset.single_le_sum (f := C) (fun e _ => Nat.zero_le (C e)) (Finset.mem_univ e)
    dsimp only [C']; omega
  have hH' : 5 * (1 + H) ≤ H' := Nat.mul_le_mul_right _ (by dsimp [C']; omega)
  have hBe : C e * T ≤ β := Nat.mul_le_mul_right _ hCe
  have hOut : ∀ᶠ i in l', P (f i) ∨ RQ (f i) := by
    filter_upwards [hbranch, hf.eventually hlist,
      hf.eventually ((Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1)] with i hi hlu hS
    have hrf : ref (f i) = some (ref' i) := by
      have h : (A.retained (f i)).Nonempty := i.property.2.2
      simp only [ref, ref', dif_pos h]
    obtain ⟨hlist, hsel, _⟩ := hlu
    have hN₁ : 1 ≤ R.scale (f i) := hlist.2.1.le
    have hr : 0 ≤ R.radius (f i) := (zero_le_one.trans hlist.2.2.2.2.1)
    have hpos : 0 < Real.log (R.scale (f i)) := Real.log_pos hlist.2.1
    have hU : 0 ≤ U (f i) := (by unfold smallGapCutoff; positivity :
      0 ≤ smallGapCutoff D (R.scale (f i)) / 2).trans hsel.2.2.1
    rcases hi with hi | hi
    · exact Or.inl ⟨ref' i, hrf, central_payload_mono hS hN₁ hBe hH' hi⟩
    · exact Or.inr ⟨ref' i, hrf, kernel_payload_mono hS hBe (hmax₁ e) (hmax₂ e) hU hr hi⟩
  have hOnJ : ∀ᶠ i in l ⊓ 𝓟 J, P i ∨ RQ i := by
    rw [← Filter.subtype_coe_map_comap]
    exact hOut
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_inf_principal.mp hOnJ, hdim, hne] with i hi hiG hiN he
  exact hi ⟨he, he ▸ hiG, hiN⟩

/-- The character alternative at a selected descent step. -/
theorem kernelCharacter : kernelCharacterStatement.{w,u,v} :=
  kernelCharacter_of_characterGroup CharacterGroup.characterGroup

end

end LocalUniformity.SpKernelCharacter
