import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpPairGraph
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridD
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Substitute
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import Mathlib.Algebra.BigOperators.Module
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace LocalUniformity.SpPairGraph

universe u v

open LieModule SpecdefSpec GridDSpec SpPairGraphSpec

/-- A nonzero Lie ideal of a nilpotent Lie algebra contains a nonzero central vector. -/
theorem exists_central_mem_ideal {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing.IsNilpotent L] (I : LieIdeal K L) (hI : I ≠ ⊥) :
    ∃ x : L, x ∈ I ∧ x ≠ 0 ∧ ∀ y : L, ⁅y, x⁆ = 0 := by
  classical
  have hle (j : ℕ) : LieSubmodule.lcs j I ≤ lowerCentralSeries K L L j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [LieSubmodule.lcs_succ, lowerCentralSeries_succ]
      exact LieSubmodule.mono_lie_right _ ih
  obtain ⟨s, hs⟩ := LieModule.IsNilpotent.nilpotent (R := K) (L := L) (M := L)
  have hex : ∃ j : ℕ, LieSubmodule.lcs j I = ⊥ := ⟨s, le_bot_iff.mp (hs ▸ hle s)⟩
  have hj : LieSubmodule.lcs (Nat.find hex) I = ⊥ := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero => exact (hI (by simpa [h] using hj)).elim
  | succ j =>
    have hn : LieSubmodule.lcs j I ≠ ⊥ := Nat.find_min hex (by omega)
    obtain ⟨x, hx, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (LieSubmodule.lcs j I).toSubmodule) (by simpa using hn)
    refine ⟨x, LieSubmodule.lcs_le_self j I hx, hnz, fun y => ?_⟩
    have hb : ⁅y, x⁆ ∈ LieSubmodule.lcs (j + 1) I := by
      rw [LieSubmodule.lcs_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hx
    simpa [← h, hj] using hb

/-- Surjectivity on the abelianization detects the full algebra in the
nilpotent case. -/
theorem eq_top_of_sup_commutator_eq_top {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [LieRing.IsNilpotent L] (S : LieSubalgebra K L)
    (hS : S.toSubmodule ⊔ (lowerCentralSeries K L L 1).toSubmodule = ⊤) : S = ⊤ := by
  let C (n : ℕ) := lowerCentralSeries K L L n
  have hs (n : ℕ) : S.toSubmodule ⊔ (C n).toSubmodule = ⊤ := by
    induction n with
    | zero => simp [C]
    | succ n ih =>
      let P := S.toSubmodule ⊔ (C (n + 1)).toSubmodule
      suffices hh : (C 1).toSubmodule ≤ P by
        exact top_unique (hS ▸ sup_le le_sup_left hh)
      have decompose (x : L) : ∃ a ∈ S, ∃ b ∈ C n, a + b = x :=
        Submodule.mem_sup.mp (ih.symm ▸ Submodule.mem_top (R := K) (x := x))
      change (lowerCentralSeries K L L (0 + 1)).toSubmodule ≤ P
      rw [lowerCentralSeries_succ, lowerCentralSeries_zero,
        LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨x, _, y, _, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := decompose x
      obtain ⟨c, hc, d, hd, rfl⟩ := decompose y
      have hright (u w : L) (hw : w ∈ C n) : ⁅u, w⁆ ∈ (C (n + 1)).toSubmodule := by
        change ⁅u, w⁆ ∈ lowerCentralSeries K L L (n + 1)
        rw [lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hw
      have hleft : ⁅b, c⁆ ∈ (C (n + 1)).toSubmodule := by
        rw [← lie_skew b c]
        exact (C (n + 1)).toSubmodule.neg_mem (hright c b hb)
      rw [add_lie, lie_add, lie_add]
      exact P.add_mem
        (P.add_mem (Submodule.mem_sup_left (S.lie_mem ha hc))
          (Submodule.mem_sup_right (hright a d hd)))
        (P.add_mem (Submodule.mem_sup_right hleft)
          (Submodule.mem_sup_right (hright b d hd)))
  obtain ⟨s, hs₀⟩ := LieModule.IsNilpotent.nilpotent (R := K) (L := L) (M := L)
  have ht : S.toSubmodule = ⊤ := by simpa [C, hs₀] using hs s
  apply top_unique
  intro x _
  change x ∈ S.toSubmodule
  rw [ht]
  trivial

/-- A proper subalgebra of a nilpotent Lie algebra has a horizontal annihilator. -/
theorem exists_horizontal_annihilator {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [LieRing.IsNilpotent L] (S : LieSubalgebra K L) (hS : S ≠ ⊤) :
    ∃ χ : L →ₗ[K] K, χ ≠ 0 ∧ (∀ x y : L, χ ⁅x, y⁆ = 0) ∧ ∀ x ∈ S, χ x = 0 := by
  let P := S.toSubmodule ⊔ (lowerCentralSeries K L L 1).toSubmodule
  have hp : P < ⊤ := lt_top_iff_ne_top.mpr (fun h => hS (eq_top_of_sup_commutator_eq_top S h))
  obtain ⟨χ, hn, hχ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hp inferInstance
  have hz (x : L) (hx : x ∈ P) : χ x = 0 := by
    have hm : χ x ∈ P.map χ := Submodule.mem_map_of_mem hx
    simpa [hχ] using hm
  refine ⟨χ, hn, fun x y => hz _ (Submodule.mem_sup_right ?_), fun x hx => ?_⟩
  · change ⁅x, y⁆ ∈ lowerCentralSeries K L L (0 + 1)
    rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  · exact hz x (Submodule.mem_sup_left hx)

/-- A subdirect Lie algebra disjoint from the central line in its first coordinate
is the graph of an automorphism, with the second coordinate as input. -/
theorem exists_lieEquiv_of_subdirect {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing.IsNilpotent L] [FiniteDimensional K L]
    (S : LieSubalgebra K (L × L)) (Z : L)
    (hZ : ∀ Y : L, (∀ W : L, ⁅W, Y⁆ = 0) → ∃ t : K, Y = t • Z)
    (hdisj : (Z, 0) ∉ S)
    (hfst : ∀ x : L, ∃ y : L, (x, y) ∈ S)
    (hsnd : ∀ y : L, ∃ x : L, (x, y) ∈ S) :
    ∃ e : L ≃ₗ⁅K⁆ L, ∀ x y : L, (x, y) ∈ S ↔ x = e y := by
  let I : LieIdeal K L :=
    { carrier := {x | (x, 0) ∈ S}
      zero_mem' := S.zero_mem
      add_mem' := by
        intro x y hx hy
        change (x + y, 0) ∈ S
        simpa only [Prod.mk_add_mk, add_zero] using S.add_mem hx hy
      smul_mem' := by
        intro c x hx
        change (c • x, 0) ∈ S
        simpa only [Prod.smul_mk, smul_zero] using S.smul_mem c hx
      lie_mem := by
        intro x y hy
        obtain ⟨a, ha⟩ := hfst x
        change (⁅x, y⁆, 0) ∈ S
        simpa only [LieAlgebra.Prod.bracket_apply, lie_zero] using S.lie_mem ha hy }
  have hbot : I = ⊥ := by
    by_contra hI
    obtain ⟨x, hx, hnz, hc⟩ := exists_central_mem_ideal I hI
    obtain ⟨t, rfl⟩ := hZ x hc
    have ht : t ≠ 0 := by
      intro ht
      exact hnz (by simp [ht])
    change (t • Z, 0) ∈ S at hx
    have hsmul := S.smul_mem t⁻¹ hx
    exact hdisj (by simpa [smul_smul, ht] using hsmul)
  let g := (LieHom.snd K L L).comp S.incl
  let f := (LieHom.fst K L L).comp S.incl
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have ha : (a.val.1 - b.val.1, 0) ∈ S := by
        have hh := S.sub_mem a.property b.property
        change a.val.2 = b.val.2 at hab
        change (a.val.1 - b.val.1, a.val.2 - b.val.2) ∈ S at hh
        simpa only [hab, sub_self] using hh
      change a.val.1 - b.val.1 ∈ I at ha
      rw [hbot, LieSubmodule.mem_bot, sub_eq_zero] at ha
      exact Prod.ext ha hab
    · intro y
      obtain ⟨x, hx⟩ := hsnd y
      exact ⟨⟨(x, y), hx⟩, rfl⟩
  let e₂ := LieEquiv.ofBijective g hg
  let m := f.comp e₂.symm.toLieHom
  have hm : Function.Surjective m := by
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨y, hy⟩ := hfst x
      exact ⟨⟨(x, y), hy⟩, rfl⟩
    exact hf.comp e₂.symm.surjective
  let e := LieEquiv.ofBijective m ⟨LinearMap.injective_iff_surjective.mpr (show Function.Surjective m.toLinearMap from hm), hm⟩
  refine ⟨e, fun x y => ⟨fun hx => ?_, fun he => ?_⟩⟩
  · let a : S := ⟨(x, y), hx⟩
    have ha : e₂ a = y := rfl
    change x = f (e₂.symm y)
    rw [← ha, e₂.symm_apply_apply]
    rfl
  · obtain ⟨x', hx'⟩ := hsnd y
    let a : S := ⟨(x', y), hx'⟩
    have ha : e₂ a = y := rfl
    change x = f (e₂.symm y) at he
    rw [← ha, e₂.symm_apply_apply] at he
    change x = x' at he
    exact he ▸ hx'

open scoped Matrix in
/-- Recover the bounded rational matrix of a graph map from rational spanning
columns of its graph. The second projection may be represented by a rectangular matrix. -/
theorem rational_matrix_of_graph {ι κ : Type} [Fintype κ] [Fintype ι]
    (A B : Matrix ι κ ℚ) (M : ℕ) (hM : 1 ≤ M)
    (hA : RationalOpsSpec.MatrixBounded M A) (hB : RationalOpsSpec.MatrixBounded M B)
    (φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (honto : Function.Surjective (B.map (Rat.castHom ℝ)).mulVec)
    (hgraph : ∀ x : κ → ℝ,
      (A.map (Rat.castHom ℝ)) *ᵥ x = φ ((B.map (Rat.castHom ℝ)) *ᵥ x)) :
    ∃ F : Matrix ι ι ℚ,
      RationalOpsSpec.MatrixBounded
        (RationalOpsSpec.sumBound (Fintype.card κ)
          (M * RationalOpsSpec.inverseBound (Fintype.card κ) M)) F ∧
      ∀ x : ι → ℝ, (F.map (Rat.castHom ℝ)) *ᵥ x = φ x := by
  classical
  obtain ⟨S, hS, hBS, _⟩ := RationalOps.section B M hM hB
  have hN : 1 ≤ RationalOpsSpec.inverseBound (Fintype.card κ) M := by
    have hMpos : 0 < M := hM
    change 0 < RationalOpsSpec.inverseBound (Fintype.card κ) M
    unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
    positivity
  refine ⟨A * S, RationalOps.matrixProduct A S M _ hM hN hA hS, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := honto x
  have hBSR : B.map (Rat.castHom ℝ) * S.map (Rat.castHom ℝ) * B.map (Rat.castHom ℝ) =
      B.map (Rat.castHom ℝ) := by
    simpa only [Matrix.map_mul] using congrArg (fun D : Matrix ι κ ℚ => D.map (Rat.castHom ℝ)) hBS
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hgraph]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBSR]

/-- Exponentiating a Lie automorphism gives a group automorphism. -/
theorem exists_groupEquiv_of_lieEquiv (N : NilpotentLieGroup.{u,v})
    (L : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra) :
    ∃ φ : N.G ≃* N.G, ∀ x, φ (N.exp x) = N.exp (L x) := by
  obtain ⟨hl, hr, _, _⟩ := Bch.diffeomorphism N
  let e : N.Algebra ≃ N.G := ⟨N.exp, N.log, hl, hr⟩
  let _ := ExpDerivative.nilpotentAlgebra N
  obtain ⟨s, hs⟩ := LieModule.IsNilpotent.nilpotent (R := ℝ) (L := N.Algebra) (M := N.Algebra)
  have hs' : N.lowerCentral (s + 1) = ⊥ := by simpa [NilpotentLieGroup.lowerCentral] using hs
  refine ⟨{ (e.symm.trans L.toLinearEquiv.toEquiv).trans e with map_mul' := ?_ }, fun x => ?_⟩
  · intro x y
    change N.exp (L (N.log (x * y))) = N.exp (L (N.log x)) * N.exp (L (N.log y))
    rw [Bch.coordinateLaw N s hs']
    have he := BchPolynomial.naturality s s hs hs L.toLieHom (N.log x) (N.log y)
    change L (BchPolynomialSpec.lawValue s (N.log x) (N.log y)) =
      BchPolynomialSpec.lawValue s (L (N.log x)) (L (N.log y)) at he
    rw [he]
    exact BchPolynomial.exponential N s hs' _ _
  · change N.exp (L (N.log (N.exp x))) = N.exp (L x)
    rw [hl]

/-- Every group automorphism preserves the stretched lower central filtration. -/
theorem preserves_characteristicLayer (N : NilpotentLieGroup.{u,v})
    (φ : N.G ≃* N.G) (D k r i : ℕ) (g : N.G) :
    φ g ∈ SpecdefSpec.characteristicLayer N D k r i ↔
      g ∈ SpecdefSpec.characteristicLayer N D k r i := by
  let H := SpecdefSpec.characteristicLayer N D k r i
  have hmap : H.map φ.toMonoidHom = H := by
    unfold H SpecdefSpec.characteristicLayer
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top, MonoidHom.range_eq_top.mpr φ.surjective]
  change φ g ∈ H ↔ g ∈ H
  constructor
  · intro h
    rw [← hmap] at h
    obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp h
    exact φ.injective he ▸ hx
  · intro h
    rw [← hmap]
    exact Subgroup.mem_map_of_mem _ h

/-- Identify a connected middle subgroup in the product by its logarithmic
projections and its intersection with the distinguished central line. -/
theorem middle_subgroup_is_graph {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {Y : FilteredNilmanifold P k} (B : AdaptedIntegralBasis Y d)
    (f : P.G ≃* N.G × N.G) (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2))
    (H : Subgroup P.G) (Z : N.Algebra) (Q : ℝ)
    (hcenter : ∀ z : N.Algebra,
      (∀ x : N.Algebra, ⁅z, x⁆ = 0) → ∃ t : ℝ, z = t • Z)
    (hH : B.subgroupHeightAtMost H Q)
    (hmiss : P.exp (L.symm (Z, 0)) ∉ H)
    (honto₁ : ∀ x : N.G, ∃ y ∈ H, (f y).1 = x)
    (honto₂ : ∀ x : N.G, ∃ y ∈ H, (f y).2 = x) :
    ∃ (φ : N.G ≃* N.G) (l : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra),
      (∀ z, φ (N.exp z) = N.exp (l z)) ∧ ∀ g : P.G, g ∈ H ↔ (f g).1 = φ (f g).2 := by
  let _ := ExpDerivative.nilpotentAlgebra N
  let _ : NormedAddCommGroup P.Algebra := inferInstanceAs (NormedAddCommGroup P.Model)
  let _ : NormedSpace ℝ P.Algebra := inferInstanceAs (NormedSpace ℝ P.Model)
  let _ : FiniteDimensional ℝ P.Algebra := P.finiteDimensional
  let _ : FiniteDimensional ℝ N.Algebra := N.finiteDimensional
  obtain ⟨hleft, hright, _, hLog⟩ := Bch.diffeomorphism P
  obtain ⟨hleftN, _, _, _⟩ := Bch.diffeomorphism N
  obtain ⟨⟨hconn, _⟩, V, _, _, hV, _⟩ := hH
  have hclosed : IsClosed (H : Set P.G) := by
    have hs : (H : Set P.G) = P.log ⁻¹' (V : Set P.Algebra) := by
      ext g
      rw [hV]
      change g ∈ H ↔ P.exp (P.log g) ∈ H
      rw [hright]
    rw [hs]
    exact (Submodule.closed_of_finiteDimensional V).preimage hLog.continuous
  obtain ⟨S, hS, _⟩ := Bch.subgroup P H hclosed hconn
  let W := S.map L.toLieHom
  have hmem (x : P.Algebra) : L x ∈ W ↔ P.exp x ∈ H := by
    change (∃ y ∈ S, L y = L x) ↔ P.exp x ∈ H
    have hx : x ∈ S ↔ P.exp x ∈ H :=
      Set.ext_iff.mp hS x
    exact ⟨fun ⟨y, hy, hyx⟩ => hx.mp (L.injective hyx ▸ hy),
      fun h => ⟨x, hx.mpr h, rfl⟩⟩
  have hmiss' : (Z, 0) ∉ W := fun h =>
    hmiss ((hmem _).mp (by simpa only [L.apply_symm_apply] using h))
  have hv₁ (x : N.Algebra) : ∃ y, (x, y) ∈ W := by
    obtain ⟨g, hg, hx⟩ := honto₁ (N.exp x)
    let y := L (P.log g)
    have hfy := he (P.log g)
    rw [hright] at hfy
    have hxy : y.1 = x := hleftN.injective ((congrArg Prod.fst hfy).symm.trans hx)
    exact ⟨y.2, by rw [← hxy]; exact (hmem _).mpr (by rw [hright]; exact hg)⟩
  have hv₂ (x : N.Algebra) : ∃ y, (y, x) ∈ W := by
    obtain ⟨g, hg, hx⟩ := honto₂ (N.exp x)
    let y := L (P.log g)
    have hfy := he (P.log g)
    rw [hright] at hfy
    have hxy : y.2 = x := hleftN.injective ((congrArg Prod.snd hfy).symm.trans hx)
    exact ⟨y.1, by rw [← hxy]; exact (hmem _).mpr (by rw [hright]; exact hg)⟩
  have hc (z : N.Algebra) (hz : ∀ x : N.Algebra, ⁅x, z⁆ = 0) : ∃ t : ℝ, z = t • Z := by
    apply hcenter z
    intro x
    rw [← lie_skew z x, hz, neg_zero]
  obtain ⟨l, hl⟩ := exists_lieEquiv_of_subdirect W Z hc hmiss' hv₁ hv₂
  obtain ⟨φ, hφ⟩ := exists_groupEquiv_of_lieEquiv N l
  refine ⟨φ, l, hφ, fun g => ?_⟩
  have hg := he (P.log g)
  rw [hright] at hg
  rw [hg, hφ, hleftN.injective.eq_iff, ← hl]
  have hh := (hmem (P.log g)).symm
  rw [show P.exp (P.log g) = g from hright g] at hh
  simpa only [Prod.mk.eta] using hh

open scoped Matrix in
/-- The Lie map of the middle graph has bounded rational entries in the
original basis. Only the spanning columns of the middle subgroup are needed. -/
private theorem graph_automorphism_height {N P : NilpotentLieGroup.{u,v}} {k d m : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    {X : FilteredNilmanifold P k} (E : AdaptedIntegralBasis X m) (hm : m ≤ 2 * d)
    (f : P.G ≃* N.G × N.G)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2))
    (H : Subgroup P.G) (φ : N.G ≃* N.G) (l : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra)
    (hφ : ∀ z, φ (N.exp z) = N.exp (l z))
    (hgraph : ∀ g : P.G, g ∈ H ↔ (f g).1 = φ (f g).2)
    (honto : ∀ y : N.G, ∃ x ∈ H, (f x).2 = y)
    (U : ℕ) (hU : 1 ≤ U)
    (idx₁ idx₂ : Fin d → Fin m)
    (hidx₁ : ∀ x i, B.basis.repr (L x).1 i = E.basis.repr x (idx₁ i))
    (hidx₂ : ∀ x i, B.basis.repr (L x).2 i = E.basis.repr x (idx₂ i))
    (hH : E.subgroupHeightAtMost H U) :
    ∀ i j, RationalEntryHeightAtMost (B.basis.repr (l (B.basis i)) j)
      (RationalOpsSpec.sumBound (2 * d) (U * RationalOpsSpec.inverseBound (2 * d) U)) := by
  classical
  obtain ⟨_, V, e, b, hV, hb⟩ := hH
  have he' : e ≤ 2 * d := by
    have h₁ : Module.finrank ℝ V = e := by simpa using Module.finrank_eq_card_basis b
    have h₂ : Module.finrank ℝ P.Algebra = m := by
      simpa using Module.finrank_eq_card_basis E.basis
    have h := Submodule.finrank_le V
    omega
  have hA (i : Fin d) (j : Fin e) :
      RationalEntryHeightAtMost (B.basis.repr (L (b j : P.Algebra)).1 i) U := by
    rw [hidx₁]
    exact hb j _
  have hB (i : Fin d) (j : Fin e) :
      RationalEntryHeightAtMost (B.basis.repr (L (b j : P.Algebra)).2 i) U := by
    rw [hidx₂]
    exact hb j _
  choose A hAeq hAb using hA
  choose C hCeq hCb using hB
  let LA : Matrix (Fin d) (Fin e) ℚ := A
  let LC : Matrix (Fin d) (Fin e) ℚ := C
  have hLA : RationalOpsSpec.MatrixBounded U LA := fun i j => by exact_mod_cast hAb i j
  have hLC : RationalOpsSpec.MatrixBounded U LC := fun i j => by exact_mod_cast hCb i j
  let W (t : Fin e → ℝ) : P.Algebra := ↑(∑ j, t j • b j : V)
  have hleft (t : Fin e → ℝ) : (LA.map (Rat.castHom ℝ)) *ᵥ t =
      B.basis.equivFun (L (W t)).1 := by
    ext i
    change ∑ j, (↑(A i j) : ℝ) * t j = B.basis.repr (L (W t)).1 i
    have hlin : B.basis.repr (L (W t)).1 i =
        ∑ j, t j * B.basis.repr (L (b j : P.Algebra)).1 i := by
      change ((B.basis.coord i).comp ((LinearMap.fst ℝ N.Algebra N.Algebra).comp
        (L.toLinearEquiv.toLinearMap.comp V.subtype))) (∑ j, t j • b j) = _
      simp [map_sum, map_smul, smul_eq_mul]
    simp_rw [hAeq, hlin, mul_comm]
  have hright (t : Fin e → ℝ) : (LC.map (Rat.castHom ℝ)) *ᵥ t =
      B.basis.equivFun (L (W t)).2 := by
    ext i
    change ∑ j, (↑(C i j) : ℝ) * t j = B.basis.repr (L (W t)).2 i
    have hlin : B.basis.repr (L (W t)).2 i =
        ∑ j, t j * B.basis.repr (L (b j : P.Algebra)).2 i := by
      change ((B.basis.coord i).comp ((LinearMap.snd ℝ N.Algebra N.Algebra).comp
        (L.toLinearEquiv.toLinearMap.comp V.subtype))) (∑ j, t j • b j) = _
      simp [map_sum, map_smul, smul_eq_mul]
    simp_rw [hCeq, hlin, mul_comm]
  have honto' : Function.Surjective (LC.map (Rat.castHom ℝ)).mulVec := by
    intro x
    obtain ⟨g, hg, hproj⟩ := honto (N.exp (B.basis.equivFun.symm x))
    have hmem : P.log g ∈ V := by
      change P.log g ∈ (V : Set P.Algebra)
      rw [hV]
      change P.exp (P.log g) ∈ H
      rwa [(Bch.diffeomorphism P).2.1]
    let u : V := ⟨P.log g, hmem⟩
    refine ⟨b.equivFun u, ?_⟩
    rw [hright]
    have hW : W (b.equivFun u) = P.log g := by
      change (↑(∑ j, b.repr u j • b j : V) : P.Algebra) = _
      rw [b.sum_repr]
    rw [hW]
    have h := congrArg Prod.snd (he (P.log g))
    rw [(Bch.diffeomorphism P).2.1, hproj] at h
    have h' := (Bch.diffeomorphism N).1.injective h
    change B.basis.equivFun.symm x = (L (P.log g)).2 at h'
    rw [← h', B.basis.equivFun.apply_symm_apply]
  let l' := (B.basis.equivFun.toLinearMap.comp l.toLinearEquiv.toLinearMap).comp
    B.basis.equivFun.symm.toLinearMap
  have hg' (t : Fin e → ℝ) :
      (LA.map (Rat.castHom ℝ)) *ᵥ t = l' ((LC.map (Rat.castHom ℝ)) *ᵥ t) := by
    rw [hleft, hright]
    have hmem : P.exp (W t) ∈ H := by
      change W t ∈ P.exp ⁻¹' (H : Set P.G)
      rw [← hV]
      exact (∑ j, t j • b j : V).property
    have h := (hgraph _).mp hmem
    rw [he, hφ] at h
    have h' := (Bch.diffeomorphism N).1.injective h
    change B.basis.equivFun (L (W t)).1 =
      B.basis.equivFun (l (B.basis.equivFun.symm (B.basis.equivFun (L (W t)).2))) 
    rw [B.basis.equivFun.symm_apply_apply, h']
  obtain ⟨F, hF, hFeq⟩ := rational_matrix_of_graph LA LC U hU hLA hLC l' honto' hg'
  intro i j
  refine ⟨F j i, ?_, ?_⟩
  · have h := congrFun (hFeq (Pi.single i 1)) j
    rw [Matrix.mulVec_single_one] at h
    have hi' : Pi.single i (1 : ℝ) = B.basis.equivFun (B.basis i) := by
      ext a
      rw [Pi.single_apply]
      change _ = B.basis.repr (B.basis i) a
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : a = i
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hi'] at h
    change (F j i : ℝ) = B.basis.equivFun (l (B.basis.equivFun.symm
      (B.basis.equivFun (B.basis i)))) j at h
    rwa [LinearEquiv.symm_apply_apply] at h
  · have hsumMono : Monotone (fun n => RationalOpsSpec.sumBound n
        (U * RationalOpsSpec.inverseBound n U)) := by
      intro n m hnm
      have hpos : ∀ n, 1 ≤ RationalOpsSpec.inverseBound n U := by
        intro n
        change 0 < RationalOpsSpec.inverseBound n U
        unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
        positivity
      have hmono : RationalOpsSpec.inverseBound n U ≤ RationalOpsSpec.inverseBound m U := by
        unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
        gcongr
        exact Nat.one_le_pow _ _ hU
      unfold RationalOpsSpec.sumBound
      apply Nat.mul_le_mul (max_le_max le_rfl hnm)
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hmono) _).trans
        (Nat.pow_le_pow_right (by have := hpos m; positivity) hnm)
    exact_mod_cast (hF j i).trans (hsumMono (by simpa using he'))

/-- Extend a smooth coefficient estimate to a window of comparable length and offset. -/
theorem smoothOn_of_subinterval {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (g : ℝ → N.G) (I J : ShortInterval) (Q R : ℝ)
    (hg : B.smoothOn g I Q) (hQ : 0 ≤ Q) (hR : 1 ≤ R)
    (hJ : 0 < J.length) (hLength : J.length ≤ R * I.length)
    (hOffset : |J.v - I.v| ≤ R * I.length) :
    B.smoothOn g J (SubstituteSpec.smoothBound k Q R) := by
  have hI := hg.2.1
  simpa only [one_mul, add_zero] using
    Substitute.smooth_affine B g I J Q R 1 0 hg hQ hR hJ
      (by simpa only [one_mul, abs_of_nonneg (div_nonneg hJ.le hI.le)]
        using (div_le_iff₀ hI).mpr hLength)
      (by simpa only [one_mul, add_zero, abs_div, abs_of_pos hI]
        using (div_le_iff₀ hI).mpr hOffset)

section ProjectFactors

private theorem project_log {N P : NilpotentLieGroup.{u,v}}
    (π : P.G →* N.G) (F : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hπ : ∀ x, π (P.exp x) = N.exp (F x)) (x : P.G) :
    N.log (π x) = F (P.log x) := by
  have h := hπ (P.log x)
  rw [(Bch.diffeomorphism P).2.1] at h
  rw [h, (Bch.diffeomorphism N).1]

private theorem project_adapted {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (π : P.G →* N.G) (F : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hπ : ∀ x, π (P.exp x) = N.exp (F x))
    (hLayer : ∀ i x, x ∈ Y.layer i → π x ∈ X.layer i)
    {g : ℝ → P.G} (hg : Y.IsAdapted g) : X.IsAdapted (π ∘ g) := by
  obtain ⟨w, rfl⟩ := hg
  let w' : X.AdaptedPolynomial :=
    { coefficient := fun i => F (w.coefficient i)
      mem_layer := by
        intro i
        change N.exp (F (w.coefficient i)) ∈ X.layer i
        rw [← hπ]
        exact hLayer _ _ (w.mem_layer i) }
  refine ⟨w', funext fun t => ?_⟩
  change N.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • F (w.coefficient i)) =
    π (P.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • w.coefficient i))
  rw [hπ, map_sum]
  simp only [map_smul]

private theorem project_smooth_and_denominator {N P : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
    (π : P.G →* N.G) (F : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hπ : ∀ x, π (P.exp x) = N.exp (F x))
    (hLayer : ∀ i x, x ∈ Y.layer i → π x ∈ X.layer i)
    (idx : Fin d → Fin e)
    (hidx : ∀ x i, B.basis.repr (F x) i = E.basis.repr x (idx i))
    {ε γ : ℝ → P.G} {I : ShortInterval} {S D : ℝ}
    (he : E.smoothOn ε I S) (hγ : E.denominatorAtMost γ D) :
    B.smoothOn (π ∘ ε) I S ∧ B.denominatorAtMost (π ∘ γ) D := by
  obtain ⟨hE, hI, u, hu, hu'⟩ := he
  obtain ⟨hG, q, hq, hqD, v, hv, hv'⟩ := hγ
  refine ⟨⟨project_adapted π F hπ hLayer hE, hI, F ∘ u, ?_, ?_⟩,
    ⟨project_adapted π F hπ hLayer hG, q, hq, hqD, F ∘ v, ?_, ?_⟩⟩
  · intro j
    have hS := (norm_nonneg _).trans (hu j)
    apply (pi_norm_le_iff_of_nonneg hS).mpr
    intro i
    change ‖B.basis.repr (F (u j)) i‖ ≤ S
    rw [hidx]
    exact (norm_le_pi_norm (fun l => E.basis.repr (u j) l) _).trans (hu j)
  · intro t
    change N.log (π (ε t)) = _
    rw [project_log π F hπ, hu', map_sum]
    simp only [map_smul, Function.comp_apply]
  · intro j i
    simpa only [Function.comp_apply, hidx] using hv j (idx i)
  · intro t
    change N.log (π (γ t)) = _
    rw [project_log π F hπ, hv', map_sum]
    simp only [map_smul, Function.comp_apply]

/-- A sampled window containing the first progression point is at controlled
relative distance from the real progression span. -/
theorem progression_span_comparison : progressionSpanComparisonStatement := by
  intro I r s n hs hn K hK hI hm
  obtain ⟨hleft, hright⟩ := Finset.mem_Ioc.mp hm
  have ha := Int.floor_lt.mp hleft
  have hb := Int.le_floor.mp hright
  push_cast at ha hb
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hv : 0 < I.length := by linarith
  have hl : (n : ℝ) ≤ (s : ℝ) * n := by nlinarith
  have hlength : I.length ≤ K * ((s : ℝ) * n) :=
    hI.trans (mul_le_mul_of_nonneg_left hl hK)
  have hstep : (s : ℝ) ≤ (s : ℝ) * n := by nlinarith
  have h₁ : I.v - (r : ℝ) ≤ (s : ℝ) := by linarith
  have h₂ : -(I.v - (r : ℝ)) ≤ I.length := by linarith
  refine ⟨hv, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    nlinarith [mul_nonneg hK (show 0 ≤ (s : ℝ) * n by positivity)]
end ProjectFactors

section HorizontalObstruction

open GridDSpec NewtonGridSpec

open scoped Matrix in
/-- A nonzero real nullspace of a bounded rational matrix contains a bounded
nonzero integer vector. Projecting onto the kernel commutes with casting. -/
private theorem integer_kernel_vector {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (U : ℕ) (hU : 1 ≤ U) (hA : RationalOpsSpec.MatrixBounded U A)
    (x : κ → ℝ) (hx : x ≠ 0) (hxA : (A.map (Rat.castHom ℝ)) *ᵥ x = 0) :
    let R := RationalOpsSpec.projectionBound (Fintype.card ι) U
      (RationalOpsSpec.inverseBound (Fintype.card κ) U)
    ∃ z : κ → ℤ, z ≠ 0 ∧ (A.map (Rat.castHom ℝ)) *ᵥ (fun i => (z i : ℝ)) = 0 ∧
      ∀ i, |(z i : ℝ)| ≤ (R : ℝ) ^ (Fintype.card κ + 1) := by
  classical
  obtain ⟨S, hS, hASA, _⟩ := RationalOps.section A U hU hA
  let V := RationalOpsSpec.inverseBound (Fintype.card κ) U
  let J : Matrix κ κ ℚ := 1 - S * A
  let R := RationalOpsSpec.projectionBound (Fintype.card ι) U V
  have hV : 1 ≤ V := by
    change 0 < V
    unfold V RationalOpsSpec.inverseBound RationalOpsSpec.detBound
    positivity
  have hR : 1 ≤ R := by
    change 0 < R
    unfold R RationalOpsSpec.projectionBound RationalOpsSpec.sumBound
    positivity
  have hJ : RationalOpsSpec.MatrixBounded R J := by
    intro i j
    have hprod := RationalOps.matrixProduct S A V U hV hU hS hA i j
    have h₁ : RationalOpsSpec.height ((1 : Matrix κ κ ℚ) i j) = 1 := by
      by_cases h : i = j
      · subst j
        simp [RationalOpsSpec.height]
      · simp [h, RationalOpsSpec.height]
    change RationalOpsSpec.height ((1 : Matrix κ κ ℚ) i j - (S * A) i j) ≤ R
    refine ((RationalOps.arithmetic _ _).2.2.1).trans ?_
    rw [h₁, one_mul]
    simpa only [R, RationalOpsSpec.projectionBound, mul_comm U V] using Nat.mul_le_mul_left 2 hprod
  have hAJ : A * J = 0 := by rw [show J = 1 - S * A from rfl, Matrix.mul_sub,
    Matrix.mul_one, ← Matrix.mul_assoc, hASA, sub_self]
  have hJx : (J.map (Rat.castHom ℝ)) *ᵥ x = x := by
    rw [show J = 1 - S * A from rfl, Matrix.map_sub _ (map_sub _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hxA, Matrix.mulVec_zero, sub_zero]
  have hJne : J ≠ 0 := by
    intro h
    apply hx
    simpa [h, Matrix.zero_mulVec] using hJx.symm
  obtain ⟨i, j, hij⟩ : ∃ i j, J i j ≠ 0 := by
    by_contra! h
    exact hJne (Matrix.ext fun i j => h i j)
  obtain ⟨D, hD, hD₀, hclear⟩ := RationalOps.commonDenominator (J.col j) R hR
    (fun l => (le_max_right _ _).trans (hJ l j))
  choose z hz using hclear
  have hDz : (0 : ℝ) < D := by exact_mod_cast hD₀
  have hz' (l : κ) : (z l : ℝ) = (D : ℝ) * (J l j : ℝ) := by
    have h := congrArg ((↑) : ℚ → ℝ) (hz l)
    push_cast at h
    change (J l j : ℝ) = _ at h
    exact ((eq_div_iff hDz.ne').mp h).symm.trans (mul_comm _ _)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro h
    have hi : (J i j : ℝ) ≠ 0 := by exact_mod_cast hij
    apply (mul_ne_zero hDz.ne' hi)
    rw [← hz', h]
    norm_num
  · have hAJ' : A.map (Rat.castHom ℝ) * J.map (Rat.castHom ℝ) = 0 := by
      rw [← Matrix.map_mul, hAJ, Matrix.map_zero _ (map_zero _)]
    rw [show (fun l => (z l : ℝ)) = (D : ℝ) • (J.map (Rat.castHom ℝ)).col j from funext hz']
    rw [Matrix.mulVec_smul, ← Matrix.col_mul_eq_mulVec_col, hAJ']
    ext i
    simp [Matrix.col_apply]
  · intro l
    have hval : |(J l j : ℝ)| ≤ (R : ℝ) := by
      have hn : ((J l j).num.natAbs : ℝ) ≤ R := by
        exact_mod_cast (le_max_left _ _).trans (hJ l j)
      have hd : (1 : ℝ) ≤ (J l j).den := by exact_mod_cast (J l j).pos
      have h := congrArg ((↑) : ℚ → ℝ) (Rat.num_div_den (J l j))
      push_cast at h
      rw [← h, abs_div, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((J l j).den : ℝ))]
      exact (div_le_self (by positivity) hd).trans hn
    rw [hz', abs_mul, abs_of_pos hDz, pow_succ]
    exact mul_le_mul (by exact_mod_cast hD) hval (abs_nonneg _) (by positivity)

open scoped Matrix in
/-- A proper rational Lie image admits a bounded horizontal annihilator
taking integer values on the ambient integral basis. -/
private theorem bounded_horizontal_annihilator {N P : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (V : LieSubalgebra ℝ P.Algebra) (b : Module.Basis (Fin e) ℝ V)
    (F : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (hproper : V.map F ≠ ⊤)
    (he : e ≤ 2 * d) (U : ℕ) (hU : 1 ≤ U) (hB : B.structureConstantsHeightAtMost U)
    (hF : ∀ j i, RationalEntryHeightAtMost (B.basis.repr (F (b j : P.Algebra)) i) U) :
    let S := RationalOpsSpec.projectionBound (2 * d + d * d) U
      (RationalOpsSpec.inverseBound d U)
    ∃ χ : N.Algebra →ₗ[ℝ] ℝ, χ ≠ 0 ∧ IsHorizontal χ ∧
      (∀ x ∈ V, χ (F x) = 0) ∧ (∀ i, χ (B.basis i) ∈ integerLattice) ∧
      ∀ i, |χ (B.basis i)| ≤ (S : ℝ) ^ (d + 1) := by
  classical
  let _ := ExpDerivative.nilpotentAlgebra N
  let rows := Fin (2 * d) ⊕ (Fin d × Fin d)
  let v : rows → N.Algebra := Sum.elim
    (fun j => if hj : j.val < e then F (b ⟨j.val, hj⟩ : P.Algebra) else 0)
    (fun j => ⁅B.basis j.1, B.basis j.2⁆)
  have hV (j : rows) (i : Fin d) : RationalEntryHeightAtMost (B.basis.repr (v j) i) U := by
    cases j with
    | inl j =>
      dsimp only [v, Sum.elim_inl]
      split
      · exact hF _ _
      · simp only [map_zero, Finsupp.zero_apply]
        exact ⟨0, by norm_num, by simpa [rationalHeight] using hU⟩
    | inr j => exact hB _ _ _
  choose a ha haU using hV
  let A : Matrix rows (Fin d) ℚ := a
  have hAU : RationalOpsSpec.MatrixBounded U A := fun j i => by exact_mod_cast haU j i
  have eval (χ : N.Algebra →ₗ[ℝ] ℝ) (y : N.Algebra) :
      χ y = ∑ i : Fin d, (B.basis.repr y i) * χ (B.basis i) := by
    conv_lhs => rw [← B.basis.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hmatrix (w : Fin d → ℝ) (j : rows) :
      ((A.map (Rat.castHom ℝ)) *ᵥ w) j = ∑ i : Fin d, (B.basis.repr (v j) i) * w i := by
    change ∑ i : Fin d, (a j i : ℝ) * w i = _
    simp_rw [ha]
  obtain ⟨ξ, hξ, hξB, hξV⟩ := exists_horizontal_annihilator (V.map F) hproper
  let x (i : Fin d) := ξ (B.basis i)
  have hx : x ≠ 0 := by
    intro hzero
    apply hξ
    apply B.basis.ext
    intro i
    exact congrFun hzero i
  have hxA : (A.map (Rat.castHom ℝ)) *ᵥ x = 0 := by
    funext j
    rw [hmatrix, ← eval ξ]
    change ξ (v j) = 0
    cases j with
    | inl j =>
      dsimp only [v, Sum.elim_inl]
      split
      · exact hξV _ ⟨_, (b _).property, rfl⟩
      · exact map_zero _
    | inr j => exact hξB _ _
  obtain ⟨z, hz, hzA, hzsize⟩ := integer_kernel_vector A U hU hAU x hx hxA
  let χ : N.Algebra →ₗ[ℝ] ℝ := B.basis.constr ℝ (fun i => (z i : ℝ))
  have hχeval (i : Fin d) : χ (B.basis i) = (z i : ℝ) :=
    B.basis.constr_basis ℝ _ i
  have hχrow (j : rows) : χ (v j) = 0 := by
    have h := congrFun hzA j
    rw [hmatrix] at h
    simp_rw [eval χ (v j), hχeval]
    exact h
  refine ⟨χ, ?_, ?_, ?_, fun i => ⟨z i, (hχeval i).symm⟩, ?_⟩
  · intro hz'
    apply hz
    funext i
    have hi := hχeval i
    rw [hz', LinearMap.zero_apply] at hi
    exact_mod_cast hi.symm
  · intro x y
    rw [← B.basis.sum_repr x, ← B.basis.sum_repr y, sum_lie, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [smul_lie, map_smul, lie_sum, map_sum]
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    rw [lie_smul, map_smul]
    exact smul_eq_zero_of_right _ (hχrow (.inr (i, j)))
  · intro y hy
    let y' : V := ⟨y, hy⟩
    change χ (F (y' : P.Algebra)) = 0
    rw [← b.sum_repr y', Submodule.coe_sum]
    simp only [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    let i : Fin (2 * d) := ⟨j.val, j.isLt.trans_le he⟩
    have h := hχrow (.inl i)
    change χ (if hj : j.val < e then F (b ⟨j.val, hj⟩ : P.Algebra) else 0) = 0 at h
    change χ (F (b.repr y' j • (b j : P.Algebra))) = 0
    rw [map_smul, map_smul]
    exact smul_eq_zero_of_right _ (by simpa only [dite_eq_left j.isLt, Fin.eta] using h)
  · intro i
    rw [hχeval]
    simpa only [rows, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hzsize i

private theorem character_polynomial {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (χ : N.Algebra →ₗ[ℝ] ℝ) {g : ℝ → N.G}
    (hg : M.IsAdapted g) : HasDegreeAtMost k (fun t => characterValue χ (g t)) := by
  obtain ⟨p, rfl⟩ := hg
  refine ⟨fun i => if hi : i < k + 1 then χ (p.coefficient ⟨i, hi⟩) else 0, fun t => ?_⟩
  change χ (N.log (N.exp _)) = _
  rw [(Bch.diffeomorphism N).1, map_sum]
  simp only [evalCoefficients, ← Fin.sum_univ_eq_sum_range, Fin.isLt, dite_eq_left, map_smul]

private theorem horizontal_integral_of_basis {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (additive : horizontalAdditiveStatement.{u,v}) (χ : N.Algebra →ₗ[ℝ] ℝ)
    (hχ : IsHorizontal χ) (hz : ∀ i, χ (B.basis i) ∈ integerLattice) :
    IntegralOn χ M.lattice := by
  intro g hg
  change g ∈ (M.lattice : Set N.G) at hg
  rw [← B.integral] at hg
  obtain ⟨z, rfl⟩ := hg
  have step (i : Fin d) :
      characterValue χ (N.exp ((z i : ℝ) • B.basis i)) ∈ integerLattice := by
    change χ (N.log (N.exp _)) ∈ integerLattice
    rw [(Bch.diffeomorphism N).1, map_smul, smul_eq_mul, ← zsmul_eq_mul]
    exact (integerLattice.zsmul_mem (hz i) (z i))
  change characterValue χ (List.ofFn (fun i => N.exp ((z i : ℝ) • B.basis i))).prod ∈
    integerLattice
  generalize hv : List.ofFn (fun i => N.exp ((z i : ℝ) • B.basis i)) = v
  have hv' (x : N.G) (hx : x ∈ v) : characterValue χ x ∈ integerLattice := by
    rw [← hv, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact step i
  clear hv
  induction v with
  | nil =>
    have hz : N.log 1 = 0 := by
      rw [← (ExpDerivative.exponential N).1.1, (Bch.diffeomorphism N).1]
      rfl
    simpa only [List.prod_nil, characterValue, hz, map_zero] using integerLattice.zero_mem
  | cons b v ih =>
    rw [List.prod_cons, additive χ hχ]
    exact integerLattice.add_mem (hv' b List.mem_cons_self)
      (ih fun x hx => hv' x (List.mem_cons_of_mem _ hx))

/-- Clearing the common denominator of the right error converts a horizontal
annihilator of the middle factor into an obstruction on the divided window. -/
private theorem obstruction_of_horizontal_annihilator {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (additive : horizontalAdditiveStatement.{u,v}) (χ : N.Algebra →ₗ[ℝ] ℝ)
    (g ε w γ : ℝ → N.G) (I : ShortInterval) (S D U R : ℝ)
    (hχ₀ : χ ≠ 0) (hχ : IsHorizontal χ) (hχI : ∀ i, χ (B.basis i) ∈ integerLattice)
    (hχU : ∀ i, |χ (B.basis i)| ≤ U)
    (hg : M.IsAdapted g) (he : B.smoothOn ε I S) (hγ : B.denominatorAtMost γ D)
    (hw : ∀ t, characterValue χ (w t) = 0) (hfac : ∀ t, g t = ε t * w t * γ t)
    (hS : 0 ≤ S) (hR : 1 ≤ R)
    (hH : D * U ≤ R) (hB : D * ((d : ℝ) * (S * U)) ≤ R) :
    UnitGridObstruction M B.basis g I R := by
  obtain ⟨hep, hI, e, hsize, heval⟩ := he
  obtain ⟨hγp, a, ha, haD, v, hDv, hlog⟩ := hγ
  let χ' : N.Algebra →ₗ[ℝ] ℝ := (a : ℝ) • χ
  have ha₀ : 0 < (a : ℝ) := by exact_mod_cast ha
  have hχ'₀ : χ' ≠ 0 := smul_ne_zero ha₀.ne' hχ₀
  have hχ' : IsHorizontal χ' := fun x y => by
    change (a : ℝ) * χ ⁅x, y⁆ = 0
    rw [hχ, mul_zero]
  have hχ'I (i : Fin d) : χ' (B.basis i) ∈ integerLattice := by
    change (a : ℝ) * χ (B.basis i) ∈ integerLattice
    rw [← nsmul_eq_mul]
    exact integerLattice.nsmul_mem (hχI i) a
  have hheight : CharacterHeightAtMost B.basis χ' R := by
    intro i
    obtain ⟨z, hz⟩ := hχ'I i
    change (z : ℝ) = χ' (B.basis i) at hz
    refine ⟨(z : ℚ), by simpa using hz, ?_⟩
    rw [rationalHeight, Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one, max_le_iff]
    refine ⟨?_, hR⟩
    rw [Nat.cast_natAbs, Int.cast_abs, hz]
    change |(a : ℝ) * χ (B.basis i)| ≤ R
    rw [abs_mul, abs_of_pos ha₀]
    exact (mul_le_mul haD (hχU i) (abs_nonneg _) (ha₀.le.trans haD)).trans hH
  refine ⟨χ', Nat.one_pos, hI, hR, hg, hχ'₀, hχ',
    horizontal_integral_of_basis B additive χ' hχ' hχ'I, hheight,
    fun t => characterValue χ' (ε t), fun t => characterValue χ' (γ t),
    character_polynomial χ' hep, character_polynomial χ' hγp, ?_, ?_, ?_⟩
  · refine ⟨fun j => if hj : j < k + 1 then χ' (e ⟨j, hj⟩) else 0, ?_, ?_⟩
    · intro t
      change χ' (N.log (ε (I.v + I.length * t))) = _
      rw [heval, add_sub_cancel_left, mul_div_cancel_left₀ _ hI.ne', map_sum]
      simp only [evalCoefficients, ← Fin.sum_univ_eq_sum_range, Fin.isLt, dite_eq_left, map_smul]
    · intro j hj
      dsimp only
      rw [dite_eq_left (by omega : j < k + 1)]
      let b := e ⟨j, by omega⟩
      change |(a : ℝ) * χ b| ≤ R
      rw [abs_mul, abs_of_pos ha₀]
      have hlin : |χ b| ≤ (d : ℝ) * (S * U) := by
        conv_lhs => rw [← B.basis.sum_repr b]
        simp only [map_sum, map_smul, smul_eq_mul, ← Real.norm_eq_abs]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _i : Fin d, S * U := Finset.sum_le_sum fun i _ => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            have hcoord : |B.basis.repr b i| ≤ S := by
              simpa only [Real.norm_eq_abs] using
                (norm_le_pi_norm (fun j => B.basis.repr b j) i).trans (hsize ⟨j, by omega⟩)
            exact mul_le_mul hcoord (hχU i) (abs_nonneg _) hS
          _ = _ := by simp
      exact (mul_le_mul haD hlin (abs_nonneg _) (ha₀.le.trans haD)).trans hB
  · intro z
    change χ' (N.log (γ (((1 : ℕ) : ℝ) * (z : ℝ)))) ∈ integerLattice
    rw [Nat.cast_one, one_mul, hlog, map_sum]
    apply integerLattice.sum_mem
    intro i _
    rw [map_smul]
    have hcoef : χ' (v i) ∈ integerLattice := by
      change (a : ℝ) • χ (v i) ∈ integerLattice
      rw [← map_smul, ← B.basis.sum_repr ((a : ℝ) • v i), map_sum]
      apply integerLattice.sum_mem
      intro l _
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      obtain ⟨b, hb⟩ := hDv i l
      rw [hb, ← zsmul_eq_mul]
      exact integerLattice.zsmul_mem (hχI l) b
    rw [smul_eq_mul, ← Int.cast_pow, ← zsmul_eq_mul]
    exact integerLattice.zsmul_mem hcoef _
  · intro t
    rw [hfac, additive χ' hχ', additive χ' hχ']
    have hzero : characterValue χ' (w t) = 0 := by
      change (a : ℝ) * characterValue χ (w t) = 0
      rw [hw, mul_zero]
    rw [hzero, add_zero]

/-- The excluded unit-grid obstruction forces a rational middle subgroup
to project onto the common model. -/
private theorem middle_projection_surjective {N P : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e) (hed : e ≤ 2 * d)
    (π : P.G →* N.G) (F : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hπ : ∀ x, π (P.exp x) = N.exp (F x))
    (hLayer : ∀ i x, x ∈ Y.layer i → π x ∈ X.layer i)
    (idx : Fin d → Fin e)
    (hidx : ∀ x i, B.basis.repr (F x) i = E.basis.repr x (idx i))
    (H : Subgroup P.G) (g ε w γ : ℝ → P.G) (I : ShortInterval)
    (additive : horizontalAdditiveStatement.{u,v})
    (U : ℕ) (S D R : ℝ)
    (hU : 1 ≤ U) (hB : B.structureConstantsHeightAtMost U)
    (hH : E.subgroupHeightAtMost H U)
    (hg : Y.IsAdapted g) (he : E.smoothOn ε I S) (hr : E.denominatorAtMost γ D)
    (hfac : ∀ t, g t = ε t * w t * γ t) (hw : ∀ t, w t ∈ H)
    (hS : 0 ≤ S) (hR : 1 ≤ R)
    (hBounds :
      let J := RationalOpsSpec.projectionBound (2 * d + d * d) U
        (RationalOpsSpec.inverseBound d U)
      let A := (J : ℝ) ^ (d + 1)
      D * A ≤ R ∧ D * ((d : ℝ) * (S * A)) ≤ R)
    (hNo : ¬ UnitGridObstruction X B.basis (π ∘ g) I R) :
    ∀ x : N.G, ∃ y ∈ H, π y = x := by
  let _ : NormedAddCommGroup P.Algebra := inferInstanceAs (NormedAddCommGroup P.Model)
  let _ : NormedSpace ℝ P.Algebra := inferInstanceAs (NormedSpace ℝ P.Model)
  let _ : FiniteDimensional ℝ P.Algebra := P.finiteDimensional
  obtain ⟨⟨hconn, _⟩, V, l, b, hV, hb⟩ := hH
  obtain ⟨_, hright, _, hLog⟩ := Bch.diffeomorphism P
  have hclosed : IsClosed (H : Set P.G) := by
    have hs : (H : Set P.G) = P.log ⁻¹' (V : Set P.Algebra) := by
      ext g
      rw [hV]
      change g ∈ H ↔ P.exp (P.log g) ∈ H
      rw [hright]
    rw [hs]
    exact (Submodule.closed_of_finiteDimensional V).preimage hLog.continuous
  obtain ⟨W, hW, _⟩ := Bch.subgroup P H hclosed hconn
  have hVW : V = W.toSubmodule := SetLike.coe_injective (hV.trans hW.symm)
  subst V
  by_cases honto : W.map F = ⊤
  · intro x
    have hx : N.log x ∈ W.map F := honto ▸ LieSubalgebra.mem_top (N.log x)
    obtain ⟨y, hy, hy'⟩ := hx
    refine ⟨P.exp y, (Set.ext_iff.mp hW y).mp hy, ?_⟩
    change F y = N.log x at hy'
    rw [hπ, hy', (Bch.diffeomorphism N).2.1]
  · exfalso
    have hl : l ≤ 2 * d := by
      have h₁ : Module.finrank ℝ W.toSubmodule = l := by simpa using Module.finrank_eq_card_basis b
      have h₂ : Module.finrank ℝ P.Algebra = e := by simpa using Module.finrank_eq_card_basis E.basis
      have hh := Submodule.finrank_le W.toSubmodule
      omega
    obtain ⟨χ, hχ₀, hχ, hχW, hχI, hχU⟩ := bounded_horizontal_annihilator B W b F honto hl U hU hB
      (fun j i => by rw [hidx]; exact hb j (idx i))
    obtain ⟨he', hr'⟩ := project_smooth_and_denominator B E π F hπ hLayer idx hidx he hr
    have hw' (t) : characterValue χ ((π ∘ w) t) = 0 := by
      change χ (N.log (π (w t))) = 0
      rw [project_log π F hπ]
      apply hχW
      change P.log (w t) ∈ (W : Set P.Algebra)
      rw [hW]
      change P.exp (P.log (w t)) ∈ H
      rw [hright]
      exact hw t
    have hf' (t) : (π ∘ g) t = (π ∘ ε) t * (π ∘ w) t * (π ∘ γ) t := by
      change π (g t) = _
      rw [hfac, map_mul, map_mul]
      rfl
    exact hNo (obstruction_of_horizontal_annihilator B additive χ (π ∘ g) (π ∘ ε) (π ∘ w)
      (π ∘ γ) I S D _ R hχ₀ hχ hχI hχU (project_adapted π F hπ hLayer hg) he' hr'
      hw' hf' hS hR hBounds.1 hBounds.2)

end HorizontalObstruction

/-- The outer factors of a graph-valued pair decomposition give a comparison
between the two trajectories. -/
theorem comparison_of_graph_factorization {G : Type*} [Group G]
    (φ : G ≃* G) (a b u v r s g₁ g₂ : G)
    (h₁ : g₁ = a * u * r) (h₂ : g₂ = b * v * s) (hu : u = φ v) :
    g₁ = (a * (φ b)⁻¹) * φ g₂ * ((φ s)⁻¹ * r) := by
  rw [h₁, h₂, hu, map_mul, map_mul]
  group

/-- The absence of the two unit-grid obstructions forces the middle factor
to determine the desired comparison automorphism. -/
theorem comparison_from_product_factorization : comparisonFromProductFactorizationStatement.{u,v} := by
  intro N P k d e M X B E f L he hLayer idx₁ idx₂ hidx₁ hidx₂ Z hZ hcenter D₀ k₀ hlayers
    g hg I J₁ J₂ J U S A K R hU hB hSU hS hK hwin hRbound hNo₁ hNo₂ hfac
  have hed : e ≤ 2 * d := by
    let _ : FiniteDimensional ℝ N.Algebra := N.finiteDimensional
    have hN : Module.finrank ℝ N.Algebra = d := by
      simpa using Module.finrank_eq_card_basis B.basis
    have hP : Module.finrank ℝ P.Algebra = e := by
      simpa using Module.finrank_eq_card_basis E.basis
    have h := L.toLinearEquiv.finrank_eq
    rw [hP, Module.finrank_prod, hN] at h
    omega
  unfold obstructionBound at hRbound
  obtain ⟨hR, hBounds⟩ := max_le_iff.mp hRbound
  have hBounds := max_le_iff.mp hBounds
  let π₁ : P.G →* N.G := (MonoidHom.fst _ _).comp f.toMonoidHom
  let π₂ : P.G →* N.G := (MonoidHom.snd _ _).comp f.toMonoidHom
  let F₁ : P.Algebra →ₗ⁅ℝ⁆ N.Algebra := (LieHom.fst ℝ _ _).comp L.toLieHom
  let F₂ : P.Algebra →ₗ⁅ℝ⁆ N.Algebra := (LieHom.snd ℝ _ _).comp L.toLieHom
  have hπ₁ (x) : π₁ (P.exp x) = N.exp (F₁ x) := congrArg Prod.fst (he x)
  have hπ₂ (x) : π₂ (P.exp x) = N.exp (F₂ x) := congrArg Prod.snd (he x)
  have hLayer₁ (i) (x) (hx : x ∈ X.layer i) : π₁ x ∈ M.layer i := (hLayer i x hx).1
  have hLayer₂ (i) (x) (hx : x ∈ X.layer i) : π₂ x ∈ M.layer i := (hLayer i x hx).2
  obtain ⟨H, ε, w, γ, hH, hε, _, hγ, hprod, hw, hmiss, _⟩ := hfac
  have hH' : E.subgroupHeightAtMost H U := by
    obtain ⟨hrat, V, e, b, hV, h⟩ := hH
    exact ⟨hrat, V, e, b, hV, fun j l =>
      let ⟨r, hr, hh⟩ := h j l
      ⟨r, hr, hh.trans hSU⟩⟩
  have hε' (W) (hW : W ∈ ({J₁, J₂, J} : Set ShortInterval)) :=
    smoothOn_of_subinterval E ε I W S K hε hS hK (hwin W hW).1 (hwin W hW).2.1 (hwin W hW).2.2
  have hS' : 0 ≤ SubstituteSpec.smoothBound k S K := by
    unfold SubstituteSpec.smoothBound
    positivity
  have honto₁ := middle_projection_surjective B E hed
    π₁ F₁ hπ₁ hLayer₁ idx₁ hidx₁ H g ε w γ J₁ GridD.horizontalAdditive U _ A R hU hB hH' hg
    (hε' J₁ (by simp)) hγ hprod hw hS' hR hBounds hNo₁
  have honto₂ := middle_projection_surjective B E hed
    π₂ F₂ hπ₂ hLayer₂ idx₂ hidx₂ H g ε w γ J₂ GridD.horizontalAdditive U _ A R hU hB hH' hg
    (hε' J₂ (by simp)) hγ hprod hw hS' hR hBounds hNo₂
  have hmiss' : P.exp (L.symm (Z, 0)) ∉ H := by
    intro h
    have hn := hmiss ⟨_, Submodule.mem_span_singleton_self _⟩ h
    apply hZ
    change P.exp (L.symm (Z, 0)) = 1 at hn
    have h' := he (L.symm (Z, 0))
    rw [hn, map_one, L.apply_symm_apply] at h'
    have hp : N.exp Z = 1 := (congrArg Prod.fst h').symm
    apply (Bch.diffeomorphism N).1.injective
    exact hp.trans (ExpDerivative.exponential N).1.1.symm
  obtain ⟨φ, l, hφ, hgraph⟩ :=
    middle_subgroup_is_graph E f L he H Z S hcenter hH hmiss' honto₁ honto₂
  have hhφ := graph_automorphism_height B E hed f L he H φ l hφ hgraph honto₂ U hU idx₁ idx₂ hidx₁ hidx₂ hH'
  have hφlayer (i) (x) : φ x ∈ M.layer i ↔ x ∈ M.layer i := by
    rw [hlayers]
    exact preserves_characteristicLayer N φ D₀ k₀ d i x
  obtain ⟨hε₁, hγ₁⟩ := project_smooth_and_denominator B E π₁ F₁ hπ₁ hLayer₁ idx₁ hidx₁
    (hε' J (by simp)) hγ
  obtain ⟨hε₂, hγ₂⟩ := project_smooth_and_denominator B E π₂ F₂ hπ₂ hLayer₂ idx₂ hidx₂
    (hε' J (by simp)) hγ
  refine ⟨φ, l, π₁ ∘ ε, π₂ ∘ ε, π₁ ∘ γ, π₂ ∘ γ, hφ, hhφ, hφlayer, hε₁, hε₂, hγ₁, hγ₂, ?_⟩
  intro t
  exact comparison_of_graph_factorization φ (π₁ (ε t)) (π₂ (ε t)) (π₁ (w t)) (π₂ (w t))
    (π₁ (γ t)) (π₂ (γ t)) (π₁ (g t)) (π₂ (g t))
    (by rw [hprod, map_mul, map_mul]) (by rw [hprod, map_mul, map_mul]) ((hgraph _).mp (hw t))

end LocalUniformity.SpPairGraph
