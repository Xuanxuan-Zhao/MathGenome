import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsSubgroup
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
namespace LocalUniformity.GridsSubgroup

open GridsInducedCoordinatesSpec GridsSubgroupSpec
open scoped Manifold ContDiff
universe u v

noncomputable section

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem ambientCentralTails {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) :
    ∀ j (x y : N.Algebra), y ∈ basisTail (fun i => B.basis i) j →
      ⁅x, y⁆ ∈ basisTail (fun i => B.basis i) (j + 1) := by
  intro j x y hy
  by_cases hj : j < d
  · exact Basis.bracket_mem_next_tail Bch.logarithmFiltration B ⟨j, hj⟩ x y hy
  · have hy0 : y = 0 := by
      apply B.basis.equivFun.injective
      ext i
      simpa using (mem_tail_iff_coords B.basis j y).mp hy i (by omega)
    simp [hy0]

private theorem height_mono {x : ℝ} {a b : ℕ} (h : a ≤ b)
    (hx : RationalEntryHeightAtMost x a) : RationalEntryHeightAtMost x b :=
  ⟨hx.choose, hx.choose_spec.1, hx.choose_spec.2.trans (by exact_mod_cast h)⟩

private theorem budget_base {d M C : ℕ} (_hM : 1 ≤ M) : M ≤ budget d M C := by
  apply (Nat.le_mul_of_pos_left M (by omega : 0 < d + 2)).trans
  apply Nat.le_self_pow
  positivity

private theorem budget_mono_depth {d M C D : ℕ} (hM : 1 ≤ M) (h : C ≤ D) :
    budget d M C ≤ budget d M D := by
  unfold budget RationalOpsSpec.iteratedBudget
  exact Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) (by omega))

private theorem budget_mono_dim {d e M C : ℕ} (hM : 1 ≤ M) (h : e ≤ d) :
    budget e M C ≤ budget d M C := by
  unfold budget RationalOpsSpec.iteratedBudget
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : e + 2 ≤ d + 2)) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left (by omega) _))

private theorem budget_comp {d M C D : ℕ} (hM : 1 ≤ M) :
    budget d (budget d M C) D ≤ budget d M (C + D + 1) := by
  let B := (d + 2) * M
  let e := (d + 2) ^ (3 * C)
  let f := (d + 2) ^ (3 * D)
  have hB : 0 < B := by dsimp [B]; positivity
  have he : 1 ≤ e := Nat.one_le_pow _ _ (by omega)
  change ((d + 2) * B ^ e) ^ f ≤ B ^ ((d + 2) ^ (3 * (C + D + 1)))
  calc
    _ ≤ (B ^ (e + 1)) ^ f := by
      rw [pow_succ, mul_comm (B ^ e) B]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hM)) _
    _ = B ^ ((e + 1) * f) := by rw [pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right hB
      rw [show 3 * (C + D + 1) = 3 * C + 3 + 3 * D by omega, pow_add, pow_add]
      change (e + 1) * f ≤ (e * (d + 2) ^ 3) * f
      have h : 2 ≤ (d + 2) ^ 3 :=
        (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left (by omega) _)
      have hmul := Nat.mul_le_mul_left e h
      exact Nat.mul_le_mul_right _ (by omega)

private def inducedLieFiltration {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (F : BchSpec.LieFiltration N k) (I : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hI : Function.Injective I) : BchSpec.LieFiltration P k where
  layer i := (F.layer i).comap I
  layer_zero := by rw [F.layer_zero]; ext; simp
  layer_one := by rw [F.layer_one]; ext; simp
  decreasing i j hij _ hx := F.decreasing hij hx
  trivial i hi := by
    rw [F.trivial i hi]
    ext x
    change I x = 0 ↔ x = 0
    rw [← map_zero I, hI.eq_iff]
  bracket_mem i j x y hx hy := by
    change I ⁅x, y⁆ ∈ F.layer (i + j)
    rw [I.map_lie]
    exact F.bracket_mem i j hx hy

private theorem comap_map_equiv {G K : Type v} [Group G] [Group K]
    (f : G ≃* K) (Λ : Subgroup K) :
    (Λ.comap f.toMonoidHom).map f.toMonoidHom = Λ :=
  Subgroup.map_comap_eq_self_of_surjective f.surjective Λ

private theorem lattice_of_equiv {G K : Type v} [Group G] [Group K]
    [TopologicalSpace G] [TopologicalSpace K] (f : G ≃* K)
    (hf : Continuous f) (hg : Continuous f.symm)
    (Λ : Subgroup G) (Δ : Subgroup K) (h : Λ.map f.toMonoidHom = Δ)
    (hΛ : IsLattice Λ) : IsLattice Δ := by
  let : DiscreteTopology Λ := hΛ.1
  let : CompactSpace (G ⧸ Λ) := hΛ.2
  let E : G ≃ₜ K := ⟨f.toEquiv, hf, hg⟩
  let F := (f.subgroupMap Λ).trans (MulEquiv.subgroupCongr h)
  have hgF : Topology.IsEmbedding (F.symm : Δ → Λ) := by
    apply (Topology.IsEmbedding.of_comp_iff (g := ((↑) : Λ → G))
      Topology.IsEmbedding.subtypeVal).mp
    exact E.symm.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  refine ⟨hgF.discreteTopology, ?_⟩
  let Q : G ⧸ Λ → K ⧸ Δ := Quotient.map' f fun x y hxy => by
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    rw [← h, ← map_inv, ← map_mul]
    exact ⟨_, hxy, rfl⟩
  have hQ : Continuous Q := (QuotientGroup.isQuotientMap_mk Λ).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hf)
  have hsurj : Function.Surjective Q := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := f.surjective z
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact isCompact_univ_iff.mp (by
    rw [← Set.range_eq_univ.mpr hsurj, ← Set.image_univ]
    exact isCompact_univ.image hQ)

private theorem lattice_in_mapped_layer {G K : Type v} [Group G] [Group K]
    [TopologicalSpace G] [TopologicalSpace K] (f : G ≃* K)
    (hf : Continuous f) (hg : Continuous f.symm)
    (Λ A : Subgroup G) (Δ D : Subgroup K) (h : Λ.map f.toMonoidHom = Δ)
    (hA : A.map f.toMonoidHom = D)
    (hΛ : IsLattice (Λ.subgroupOf A)) : IsLattice (Δ.subgroupOf D) := by
  let fA := (f.subgroupMap A).trans (MulEquiv.subgroupCongr hA)
  apply lattice_of_equiv fA ((hf.comp continuous_subtype_val).subtype_mk _)
    ((hg.comp continuous_subtype_val).subtype_mk _) _ _ _ hΛ
  ext x
  rw [Subgroup.mem_map, ← h]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, heq⟩
    refine ⟨fA.symm x, ?_, fA.apply_symm_apply x⟩
    have hz : f (fA.symm x : G) = f y :=
      (congrArg Subtype.val (fA.apply_symm_apply x)).trans heq.symm
    exact show (fA.symm x : G) ∈ Λ from (f.injective hz).symm ▸ hy

private theorem layer_mem_iff {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (F : FilteredLieGroup N k) (E : FilteredLieGroup P k)
    (U : Subgroup N.G) (f : P.G ≃* U) (I : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hexp : ∀ x, (f (P.exp x) : N.G) = N.exp (I x))
    (hLie : ∀ i, E.lieLayer i = I ⁻¹' F.lieLayer i) (i : ℕ) (x : P.G) :
    x ∈ E.layer i ↔ (f x : N.G) ∈ F.layer i := by
  rw [← (Bch.diffeomorphism P).2.1 x]
  change P.log x ∈ E.lieLayer i ↔ (f (P.exp (P.log x)) : N.G) ∈ F.layer i
  rw [hLie, hexp]
  rfl

private theorem pivot_projection {N P : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra)
    (b : Module.Basis (Fin e) ℝ P.Algebra) (p : Fin e ↪o Fin d)
    (I : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hp : ∀ x i, b.repr x i = B.repr (I x) (p i)) :
    ∃ J : N.Algebra →ₗ[ℝ] P.Algebra,
      Function.LeftInverse J I ∧ ∀ j,
        (∃ i, J (B j) = b i) ∨ J (B j) = 0 := by
  classical
  let select : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ) :=
    { toFun := fun x i => x (p i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let J := b.equivFun.symm.toLinearMap.comp (select.comp B.equivFun.toLinearMap)
  refine ⟨J, ?_, ?_⟩
  · intro x
    apply b.equivFun.injective
    ext i
    rw [show b.equivFun (J (I x)) = select (B.equivFun (I x)) from
      b.equivFun.apply_symm_apply _]
    exact (hp x i).symm
  · intro j
    have hJ (i : Fin e) : b.equivFun (J (B j)) i = B.repr (B j) (p i) :=
      congrFun (b.equivFun.apply_symm_apply _) i
    by_cases hj : ∃ i, p i = j
    · obtain ⟨i, rfl⟩ := hj
      left
      refine ⟨i, b.equivFun.injective ?_⟩
      ext l
      rw [hJ]
      change B.repr (B (p i)) (p l) = b.repr (b i) l
      simp [Finsupp.single_apply, p.injective.eq_iff]
    · right
      apply b.equivFun.injective
      ext i
      rw [hJ]
      simp [show j ≠ p i from Ne.symm (fun hi => hj ⟨i, hi⟩)]

open private exp_zero_of_integerPower from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem ordered_fundamental_box {P : NilpotentLieGroup.{u,v}} {k e : ℕ}
    {Y : FilteredNilmanifold P k} (A : AdaptedIntegralBasis Y e) :
    let E := orderedExponential (fun i => A.basis i)
    Set.BijOn (fun x => QuotientGroup.mk (s := Y.lattice) (E x))
      {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} Set.univ := by
  classical
  let E := orderedExponential (fun i => A.basis i)
  let m (x y : Fin e → ℝ) := A.orderedChart (E x * E y)
  have hc (x : Fin e → ℝ) : A.orderedChart (E x) = x :=
    A.orderedChart.apply_symm_apply x
  have hmE (x y : Fin e → ℝ) : E (m x y) = E x * E y :=
    A.orderedChart.symm_apply_apply (E x * E y)
  have hE0 : E 0 = 1 := by
    simp [E, orderedExponential, exp_zero_of_integerPower Bch.integerPower]
  have h0 (x : Fin e → ℝ) : m x 0 = x := by
    dsimp [m]
    rw [hE0, mul_one, hc]
  obtain ⟨_, _, hmul, _⟩ := Basis.triangularChartLaws A
  have hdiff (x y z : Fin e → ℝ) (j : Fin e) (h : ∀ i < j, y i = z i) :
      m x y j = m x z j + (y j - z j) := by
    obtain ⟨p, hp, heq⟩ := hmul j
    let t (v : Fin e → ℝ) (q : Bool × Fin e) := if q.1 then v q.2 else x q.2
    have hpol : p.eval (t y) = p.eval (t z) := by
      apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
      intro i hi _
      obtain ⟨a, ha, hai⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
      simp [t, h i.2 ((hp a ha).2 i (Finsupp.mem_support_iff.mp hai))]
    have hy := heq (t y)
    have hz := heq (t z)
    change m x y j = x j + y j + p.eval (t y) at hy
    change m x z j = x j + z j + p.eval (t z) at hz
    rw [hy, hz, hpol]
    ring
  let R (z : Fin e → ℤ) : Fin e → ℝ := fun j => (z j : ℝ)
  have hint (z : Fin e → ℤ) : E (R z) ∈ Y.lattice := by
    change E (R z) ∈ (Y.lattice : Set P.G)
    rw [← A.integral]
    exact ⟨z, rfl⟩
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro x hx y hy heq
    change QuotientGroup.mk (s := Y.lattice) (E x) = QuotientGroup.mk (E y) at heq
    rw [QuotientGroup.eq] at heq
    change (E x)⁻¹ * E y ∈ (Y.lattice : Set P.G) at heq
    rw [← A.integral] at heq
    obtain ⟨z, hz⟩ := heq
    change E (R z) = (E x)⁻¹ * E y at hz
    have hmy : m x (R z) = y := by
      dsimp [m]
      rw [hz, mul_inv_cancel_left, hc]
    have hz0 (n : ℕ) : ∀ i : Fin e, i.val < n → z i = 0 := by
      induction n with
      | zero => omega
      | succ n ih =>
        intro i hi
        by_cases hin : i.val < n
        · exact ih i hin
        have h := hdiff x (R z) 0 i (fun j hj => by
          have hj' : j.val < i.val := hj
          simp [R, ih j (by omega)])
        rw [hmy, h0] at h
        simp only [R, Pi.zero_apply, sub_zero] at h
        have hxi := hx i
        have hyi := hy i
        have hlow : (-1 : ℝ) < z i := by linarith [hxi.2, hyi.1]
        have hhigh : (z i : ℝ) < 1 := by linarith [hyi.2, hxi.1]
        exact Int.abs_lt_one_iff.mp (by exact_mod_cast (abs_lt.mpr ⟨hlow, hhigh⟩))
    have hz' : R z = 0 := by ext j; simp [R, hz0 e j j.isLt]
    rw [hz', h0] at hmy
    exact hmy
  · intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := A.bijective.2 g
    have hex (n : ℕ) : n ≤ e → ∃ z : Fin e → ℤ,
        ∀ i : Fin e, i.val < n → m x (R z) i ∈ Set.Ico (0 : ℝ) 1 := by
      induction n with
      | zero =>
        intro _
        refine ⟨0, fun i hi => ?_⟩
        omega
      | succ n ih =>
        intro hn
        obtain ⟨z, hz⟩ := ih (by omega)
        let j : Fin e := ⟨n, by omega⟩
        let z' := Function.update z j (z j - ⌊m x (R z) j⌋)
        refine ⟨z', fun i hi => ?_⟩
        have hi' : i.val ≤ j.val := by dsimp [j]; omega
        have h := hdiff x (R z') (R z) i (fun l hl => by
          have hl' : l.val < i.val := hl
          have hne : l ≠ j := fun h => by subst l; omega
          simp [R, z', Function.update_of_ne hne])
        by_cases hij : i = j
        · subst i
          simp only [R, z', Function.update_self, Int.cast_sub] at h
          rw [show m x (R z) j + ((z j : ℝ) - (⌊m x (R z) j⌋ : ℤ) - (z j : ℝ)) =
              m x (R z) j - (⌊m x (R z) j⌋ : ℤ) by ring] at h
          rw [h]
          exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (m x (R z) j)]⟩
        · have hin : i.val < n := by
            have hne := Fin.val_ne_of_ne hij
            dsimp [j] at hne
            omega
          simp [R, z', Function.update_of_ne hij] at h
          exact h ▸ hz i hin
    obtain ⟨z, hz⟩ := hex e le_rfl
    refine ⟨m x (R z), fun i => hz i i.isLt, ?_⟩
    symm
    change QuotientGroup.mk (s := Y.lattice) (E x) = QuotientGroup.mk (E (m x (R z)))
    rw [QuotientGroup.eq, hmE, inv_mul_cancel_left]
    exact hint z

private theorem chart_respects_layers {P : NilpotentLieGroup.{u,v}} {e k : ℕ}
    {Y : FilteredNilmanifold P k} (A : AdaptedIntegralBasis Y e) :
    ChartSpec.RespectsFiltration A.basis Y.toFilteredLieGroup := by
  intro i
  obtain ⟨j, _, hj⟩ := A.adapted_tail i
  exact ⟨_, hj⟩

/-- Read the grids in the supplied basis directly in the ambient group. -/
theorem gridsInSubalgebraCoordinates {N P : NilpotentLieGroup.{u,v}}
    {S : LieSubalgebra ℝ N.Algebra} {U : Subgroup N.G} {e inner outer : ℕ}
    (Γ : Subgroup N.G) (Λ : Subgroup P.G) (a : Module.Basis (Fin e) ℝ S)
    (f : P.G ≃* U) (L : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (hexp : ∀ z, (f (P.exp z) : N.G) = N.exp (L z : S))
    (hΛ : Λ.map f.toMonoidHom = Γ.subgroupOf U)
    (hgrid : GridsSpec.HasLogarithmicGrids (a.map L.toLinearEquiv.symm) Λ outer inner) :
    0 < inner ∧ 0 < outer ∧
    (∀ z : Fin e → ℤ, N.exp (a.equivFun.symm (fun i => (inner : ℝ) * (z i : ℝ)) : S) ∈ Γ) ∧
    ∀ x : Fin e → ℝ, N.exp (a.equivFun.symm x : S) ∈ Γ →
      ∃ z : Fin e → ℤ, ∀ i, (outer : ℝ) * x i = (z i : ℝ) := by
  let b := a.map L.toLinearEquiv.symm
  have hx (x : Fin e → ℝ) : L (b.equivFun.symm x) = a.equivFun.symm x := by
    apply a.equivFun.injective
    rw [a.equivFun.apply_symm_apply]
    exact b.equivFun.apply_symm_apply x
  have hmem (g : P.G) : g ∈ Λ ↔ (f g : N.G) ∈ Γ := by
    change g ∈ Λ ↔ f g ∈ Γ.subgroupOf U
    rw [← hΛ]
    exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨p, hp, heq⟩ => f.injective heq ▸ hp⟩
  have hex (x : Fin e → ℝ) :
      P.exp (b.equivFun.symm x) ∈ Λ ↔ N.exp (a.equivFun.symm x : S) ∈ Γ := by
    rw [hmem, hexp, hx]
  refine ⟨hgrid.2.1, hgrid.1, ?_, ?_⟩
  · intro z
    exact (hex _).mp (by
      rw [b.equivFun_symm_apply]
      exact hgrid.2.2.1 z)
  · intro x h
    obtain ⟨z, hz⟩ := hgrid.2.2.2 _ ((hex x).mpr h)
    refine ⟨z, fun i => ?_⟩
    have hi := hz i
    change b.equivFun (P.log (P.exp (b.equivFun.symm x))) i = _ at hi
    rw [(Bch.diffeomorphism P).1, b.equivFun.apply_symm_apply] at hi
    have ho : (outer : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hgrid.1
    rw [mul_comm, ← eq_div_iff ho]
    exact hi

private theorem basis_equivFun_symm_single {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (j : Fin d) :
    b.equivFun.symm (Pi.single j 1) = b j := by
  apply b.equivFun.injective
  rw [b.equivFun.apply_symm_apply]
  ext i
  change (Pi.single j 1 : Fin d → ℝ) i = b.repr (b j) i
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

private theorem transfer_grids
    (transfer : logarithmicGrids_comapStatement.{u,v})
    {N P : NilpotentLieGroup.{u,v}} {d e M inner outer : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (b : Module.Basis (Fin e) ℝ P.Algebra)
    (Γ : Subgroup N.G) (f : P.G →* N.G)
    (I : P.Algebra →ₗ[ℝ] N.Algebra) (J : N.Algebra →ₗ[ℝ] P.Algebra)
    (hJ : Function.LeftInverse J I)
    (hexp : ∀ z, f (P.exp z) = N.exp (I z))
    (hM : 1 ≤ M) (he : e ≤ d) (hi : inner ≤ M) (ho : outer ≤ M)
    (hI : ∀ i j, RationalEntryHeightAtMost (B.repr (I (b i)) j) M)
    (hproj : ∀ i j, RationalEntryHeightAtMost (b.repr (J (B i)) j) M)
    (hgrids : GridsSpec.HasLogarithmicGrids B Γ outer inner) :
    ∃ q r : ℕ, q ≤ budget d M 1 ∧ r ≤ budget d M 1 ∧
      GridsSpec.HasLogarithmicGrids b (Γ.comap f) r q := by
  let L := B.equivFun.toLinearMap.comp (I.comp b.equivFun.symm.toLinearMap)
  let K := b.equivFun.toLinearMap.comp (J.comp B.equivFun.symm.toLinearMap)
  apply transfer B b Γ f L K _ hM he hi ho _ _ _ hgrids
  · intro x
    change b.equivFun (J (B.equivFun.symm (B.equivFun (I (b.equivFun.symm x))))) = x
    rw [LinearEquiv.symm_apply_apply, hJ _, LinearEquiv.apply_symm_apply]
  · intro i j
    change RationalEntryHeightAtMost (B.repr (I (b.equivFun.symm (Pi.single j 1))) i) M
    rw [basis_equivFun_symm_single]
    exact hI j i
  · intro i j
    change RationalEntryHeightAtMost (b.repr (J (B.equivFun.symm (Pi.single j 1))) i) M
    rw [basis_equivFun_symm_single]
    exact hproj j i
  · intro x
    change f (P.exp (b.equivFun.symm x)) =
      N.exp (B.equivFun.symm (B.equivFun (I (b.equivFun.symm x))))
    rw [LinearEquiv.symm_apply_apply]
    exact hexp _

theorem subgroupGrids_conditional.{a,b}
    (ambient : ambientGridsFromChartStatement.{a,b})
    (realize : realizeExponentialSubgroupStatement.{a,b})
    (reference : controlledSubgroupBasisStatement.{a,b})
    (transfer : logarithmicGrids_comapStatement.{a,b})
    (reduce : adaptedBasisFromGridsFromChartStatement.{a,b}) :
    subgroupGridsStatement.{a,b} := by
  intro s k
  obtain ⟨Ca, ambient⟩ := ambient s k
  obtain ⟨Cl, reduce⟩ := reduce s k
  obtain ⟨_, Cb, boxBound⟩ := Chart.coordinateChanges.{a,b} s k
  let C := max Ca 16
  let D := (C + 2) + Cl + 1
  refine ⟨D + Cb + 1, ?_⟩
  intro N d M X B S e a hs hM hB ha
  let H₀ := budget d M C
  let H₁ := budget d M (C + 2)
  let H₂ := budget d M D
  let H := budget d M (D + Cb + 1)
  have hM₀ : M ≤ H₀ := budget_base hM
  have hH₀ : 1 ≤ H₀ := hM.trans hM₀
  have h₀₁ : H₀ ≤ H₁ := budget_mono_depth hM (by omega)
  have h₁₂ : H₁ ≤ H₂ := budget_mono_depth hM (by dsimp [D]; omega)
  have h₂H : H₂ ≤ H := budget_mono_depth hM (by omega)
  have ha₀ : budget d M Ca ≤ H₀ := budget_mono_depth hM (le_max_left ..)
  have hr₀ : budget d M 16 ≤ H₀ := budget_mono_depth hM (le_max_right ..)
  obtain ⟨qi, qo, hqi, hqo, hgrids, _⟩ := ambient N d M X B hs hM hB
  obtain ⟨U, hU, hclosed, hconn⟩ := Bch.subalgebra N S
  obtain ⟨P, f, L, hf, hfs, hsP, hExp⟩ := realize hs S U hU
  let I : P.Algebra →ₗ⁅ℝ⁆ N.Algebra := S.incl.comp L.toLieHom
  let Finc : P.G →* N.G := U.subtype.comp f.toMonoidHom
  let Γ : Subgroup P.G := X.lattice.comap Finc
  let a₀ : Module.Basis (Fin e) ℝ P.Algebra := a.map L.toLinearEquiv.symm
  have hI : Function.Injective I := Subtype.val_injective.comp L.injective
  have hExpI (z : P.Algebra) : Finc (P.exp z) = N.exp (I z) := hExp z
  have haI (i : Fin e) (j : Fin d) :
      RationalEntryHeightAtMost (B.basis.repr (I (a₀ i)) j) M := by
    have heq : I (a₀ i) = (a i : N.Algebra) := by
      change (L (a₀ i) : N.Algebra) = _
      rw [show a₀ i = L.toLinearEquiv.symm (a i) from Module.Basis.map_apply _ _ _]
      exact congrArg Subtype.val (L.toLinearEquiv.apply_symm_apply _)
    rw [heq]
    exact ha i j
  have hBflag : IsAdaptedFlag X.toFilteredLieGroup B.basis :=
    ⟨ambientCentralTails B, B.adapted_tail⟩
  obtain ⟨p, b₀, J, hed, hp, hJ, hinc, hproj, hchange, hrat, hcentral, htail⟩ :=
    reference B.basis a₀ I hI hM hBflag hB haI
  obtain ⟨J₀, hJ₀, hcols⟩ := pivot_projection B.basis b₀ p I hp
  have hproj₀ (i : Fin e) (j : Fin d) :
      RationalEntryHeightAtMost (a₀.repr (J₀ (B.basis j)) i) H₀ := by
    rcases hcols j with ⟨l, hl⟩ | hz
    · rw [hl]
      exact height_mono hr₀ (hchange.1 l i)
    · rw [hz, map_zero, Finsupp.zero_apply]
      exact ⟨0, by simp, by simpa [rationalHeight] using (show (1 : ℝ) ≤ H₀ by exact_mod_cast hH₀)⟩
  obtain ⟨qi₀, qo₀, hqi₀, hqo₀, hg₀⟩ :=
    transfer_grids transfer B.basis a₀ X.lattice Finc I.toLinearMap J₀
      hJ₀ hExpI hH₀ hed (hqi.trans ha₀) (hqo.trans ha₀)
      (fun i j => height_mono hM₀ (haI i j)) (fun i j => hproj₀ j i) hgrids
  obtain ⟨qi₁, qo₁, hqi₁, hqo₁, hg₁⟩ :=
    transfer_grids transfer B.basis b₀ X.lattice Finc I.toLinearMap J
      hJ hExpI hH₀ hed (hqi.trans ha₀) (hqo.trans ha₀)
      (fun i j => height_mono hr₀ (hinc i j)) (fun i j => height_mono hr₀ (hproj i j)) hgrids
  have htransfer : budget d H₀ 1 ≤ H₁ := budget_comp hM
  have hqi₁' := hqi₁.trans htransfer
  have hqo₁' := hqo₁.trans htransfer
  obtain ⟨LF, hLF⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  let LP := inducedLieFiltration LF I hI
  obtain ⟨F, hF⟩ := Bch.exponentiateFiltration P k LP
  have hLie (i : ℕ) : F.lieLayer i = I ⁻¹' X.lieLayer i := by
    exact (hF i).2.trans (congrArg (Set.preimage I) (hLF i).1)
  have hflag : IsAdaptedFlag F b₀ := by
    refine ⟨hcentral, fun i => ?_⟩
    obtain ⟨j, _, hj⟩ := B.adapted_tail i
    obtain ⟨l, hl, ht⟩ := htail j
    refine ⟨l, hl, ?_⟩
    rw [hLie i, hj]
    exact congrArg (fun W : Submodule ℝ P.Algebra => (W : Set P.Algebra)) ht
  obtain ⟨Y, A, hΓ, hY, hAtail, hAb, hAr⟩ :=
    reduce P e H₁ F Γ b₀ hsP (hH₀.trans h₀₁)
      (fun i j l => height_mono (hr₀.trans h₀₁) (hrat i j l)) hflag
      qi₁ qo₁ hqi₁' hqo₁' hg₁
  have hred : budget e H₁ Cl ≤ H₂ :=
    (budget_mono_dim (hH₀.trans h₀₁) hed).trans (budget_comp hM)
  have hYΓ : Y.lattice.map f.toMonoidHom = X.lattice.subgroupOf U := by
    rw [hΓ]
    have heq : Γ = (X.lattice.subgroupOf U).comap f.toMonoidHom := by ext; rfl
    rw [heq]
    exact comap_map_equiv f _
  have hYlayers (i : ℕ) : (Y.layer i).map f.toMonoidHom = (X.layer i).subgroupOf U := by
    rw [hY i, show F.layer i = ((X.layer i).subgroupOf U).comap f.toMonoidHom from
      Subgroup.ext (layer_mem_iff X.toFilteredLieGroup F U f I hExpI hLie i)]
    exact comap_map_equiv f _
  have hYflag : IsAdaptedFlag Y.toFilteredLieGroup b₀ := by
    refine ⟨hcentral, fun i => ?_⟩
    obtain ⟨l, hl, ht⟩ := hflag.2 i
    refine ⟨l, hl, ?_⟩
    change P.exp ⁻¹' (Y.layer i : Set P.G) = _
    rw [hY i]
    exact ht
  have hA₂ : ChartSpec.RationalBasis A.basis H₂ :=
    fun i j l => height_mono hred (hAr i j l)
  obtain ⟨_, _, _, hbox, _, _, _⟩ := boxBound P e H₂ Y.toFilteredLieGroup A.basis
    hsP (hH₀.trans (h₀₁.trans h₁₂)) hA₂ (chart_respects_layers A)
  have hboxH : budget e H₂ Cb ≤ H :=
    (budget_mono_dim (hH₀.trans (h₀₁.trans h₁₂)) hed).trans (budget_comp hM)
  have hbox' : BoundedFundamentalBox A H := by
    refine ⟨ordered_fundamental_box A, ?_⟩
    intro x hx
    obtain ⟨_, _, _, _, _, hnorm⟩ := hbox
    have hunit : ‖x‖ ≤ (H₂ : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hi := hx i
      rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
      exact hi.2.le.trans (by exact_mod_cast hH₀.trans (h₀₁.trans h₁₂))
    exact (hnorm x hunit).1.trans (by exact_mod_cast hboxH)
  have h₀H := h₀₁.trans (h₁₂.trans h₂H)
  have h₁H := h₁₂.trans h₂H
  have hgiven : BoundedChange a (b₀.map L.toLinearEquiv) H := by
    have hl : a₀.map L.toLinearEquiv = a := by
      ext i : 1
      simp [a₀, L.toLinearEquiv.apply_symm_apply]
    rw [← hl]
    constructor
    · intro i j
      change RationalEntryHeightAtMost
        (a₀.repr (L.toLinearEquiv.symm (L.toLinearEquiv (b₀ i))) j) H
      rw [LinearEquiv.symm_apply_apply]
      exact height_mono (hr₀.trans h₀H) (hchange.1 i j)
    · intro i j
      change RationalEntryHeightAtMost
        (b₀.repr (L.toLinearEquiv.symm (L.toLinearEquiv (a₀ i))) j) H
      rw [LinearEquiv.symm_apply_apply]
      exact height_mono (hr₀.trans h₀H) (hchange.2 i j)
  refine ⟨U, hU, hclosed, ⟨hconn, lattice_of_equiv f hf hfs _ _ hYΓ Y.isLattice⟩,
    fun i => lattice_in_mapped_layer f hf hfs _ _ _ _ hYΓ (hYlayers i) (Y.rational i),
    P, Y, f, L, b₀, J, hf, hfs, hsP, hed, hExp, hYΓ, hYlayers, ?_, hJ,
    (fun i j => height_mono (hr₀.trans h₀H) (hinc i j)),
    (fun i j => height_mono (hr₀.trans h₀H) (hproj i j)), hgiven, hYflag,
    (fun i j l => height_mono (hr₀.trans h₀H) (hrat i j l)), ?_, A, hAtail,
    ⟨fun i j => height_mono (hred.trans h₂H) (hAb.1 i j),
      fun i j => height_mono (hred.trans h₂H) (hAb.2 i j)⟩,
    (fun i j l => height_mono h₂H (hA₂ i j l)), hbox'⟩
  · exact ⟨qi₀, qo₀, hqi₀.trans (htransfer.trans h₁H),
      hqo₀.trans (htransfer.trans h₁H), hΓ ▸ hg₀⟩
  · exact ⟨qi₁, qo₁, hqi₁'.trans h₁H, hqo₁'.trans h₁H, hΓ ▸ hg₁⟩

end

end LocalUniformity.GridsSubgroup

universe v8_closure_3bc1efcbfca0b6cc_u0 v8_closure_3bc1efcbfca0b6cc_u1
theorem _root_.«LocalUniformity».«GridsSubgroup».«subgroupGrids» : _root_.«LocalUniformity».«GridsSubgroupSpec».«subgroupGridsStatement».{v8_closure_3bc1efcbfca0b6cc_u0, v8_closure_3bc1efcbfca0b6cc_u1} :=
  @_root_.«LocalUniformity».«GridsSubgroup».«subgroupGrids_conditional».{v8_closure_3bc1efcbfca0b6cc_u0, v8_closure_3bc1efcbfca0b6cc_u1} (@_root_.«LocalUniformity».«GridsInducedCoordinates».«ambientGridsFromChart».{v8_closure_3bc1efcbfca0b6cc_u0, v8_closure_3bc1efcbfca0b6cc_u1}) (@_root_.«LocalUniformity».«GridsInducedCoordinates».«realizeExponentialSubgroup».{v8_closure_3bc1efcbfca0b6cc_u0, v8_closure_3bc1efcbfca0b6cc_u1}) (@_root_.«LocalUniformity».«GridsInducedCoordinates».«controlledSubgroupBasis».{v8_closure_3bc1efcbfca0b6cc_u0, v8_closure_3bc1efcbfca0b6cc_u1}) (@_root_.«LocalUniformity».«GridsInducedCoordinates».«logarithmicGrids_comap».{v8_closure_3bc1efcbfca0b6cc_u0, v8_closure_3bc1efcbfca0b6cc_u1}) (@_root_.«LocalUniformity».«GridsInducedCoordinates».«adaptedBasisFromGridsFromChart».{v8_closure_3bc1efcbfca0b6cc_u0, v8_closure_3bc1efcbfca0b6cc_u1})
