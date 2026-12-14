import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.VerticalModels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.State
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Mathlib.Data.Fin.Tuple.Sort
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.VerticalModels

open scoped BigOperators Topology commutatorElement
open Filter StateSpec VerticalModelsSpec

universe u v

noncomputable section

open private exponential_coordinates_smul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarSubgroupGeometry
open private exists_cutoff_ge_two scaledCorrection scaledCorrection_continuous law_scaled
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

set_option maxHeartbeats 1000000 in
/-- The linear and bracket-preserving exponential coordinates of a continuous
homomorphism. Continuity alone is sufficient for the subgroup models in the
state, because their group inclusion is a topological embedding. -/
theorem exponentialCoordinatesHom (H G : NilpotentLieGroup.{u,v})
    (f : H.G →* G.G) (hf : Continuous f) :
    ∃ L : H.Algebra →ₗ⁅ℝ⁆ G.Algebra, ∀ x, G.exp (L x) = f (H.exp x) := by
  let J : H.Algebra → G.Algebra := fun x => G.log (f (H.exp x))
  have hJ : Continuous J := (Bch.diffeomorphism G).2.2.2.continuous.comp
    (hf.comp (Bch.diffeomorphism H).2.2.1.continuous)
  have hExp (x : H.Algebra) : G.exp (J x) = f (H.exp x) := (Bch.diffeomorphism G).2.1 _
  have hsmul (t : ℝ) (x : H.Algebra) : J (t • x) = t • J x := by
    let J' : H.Algebra → (⊤ : Submodule ℝ G.Model) := fun y => ⟨J y, Submodule.mem_top⟩
    have hJ' : Continuous J' := hJ.subtype_mk _
    exact congrArg Subtype.val
      (exponential_coordinates_smul ⊤ f J' hJ' hExp x t)
  obtain ⟨sH, hsH, hcH⟩ := exists_cutoff_ge_two ExpDerivative.nilpotentAlgebra H
  obtain ⟨sG, hsG, hcG⟩ := exists_cutoff_ge_two ExpDerivative.nilpotentAlgebra G
  have halfLine_limit {N : NilpotentLieGroup.{u,v}} {s : ℕ}
      (x y : N.Algebra) :
      Tendsto (fun t : ℝ => x + y + t • scaledCorrection s t x y) (𝓝[≠] 0) (𝓝 (x + y)) := by
    have ht : Continuous (fun t : ℝ => (t, (x, y))) :=
      continuous_id.prodMk continuous_const
    have hc : Continuous (fun t : ℝ => scaledCorrection s t x y) :=
      (scaledCorrection_continuous N s).comp ht
    have hv : Continuous (fun t : ℝ => x + y + t • scaledCorrection s t x y) :=
      continuous_const.add (continuous_id.smul hc)
    simpa only [ContinuousWithinAt, zero_smul, add_zero] using
      hv.continuousWithinAt (s := ({0}ᶜ : Set ℝ)) (x := 0)
  have hscaled {N : NilpotentLieGroup.{u,v}} {s : ℕ} (hs : 2 ≤ s)
      (hcl : N.lowerCentral (s + 1) = ⊥) (x y : N.Algebra) (t : ℝ) :
      N.log (N.exp (t • x) * N.exp (t • y)) = t • (x + y + t • scaledCorrection s t x y) := by
    rw [Bch.coordinateLaw N s hcl, (Bch.diffeomorphism N).1, (Bch.diffeomorphism N).1,
      law_scaled BchPolynomial.firstTerms hs]
  have hmul (x y : H.Algebra) :
      J (H.log (H.exp x * H.exp y)) = G.log (G.exp (J x) * G.exp (J y)) := by
    dsimp only [J]
    rw [(Bch.diffeomorphism H).2.1, map_mul, (Bch.diffeomorphism G).2.1,
      (Bch.diffeomorphism G).2.1]
  have hadd (x y : H.Algebra) : J (x + y) = J x + J y := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (hJ.continuousAt.tendsto.comp (halfLine_limit (s := sH) x y))
      (halfLine_limit (s := sG) (J x) (J y))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    apply smul_right_injective G.Algebra ht'
    change t • J (x + y + t • scaledCorrection sH t x y) =
      t • (J x + J y + t • scaledCorrection sG t (J x) (J y))
    rw [← hsmul t, ← hscaled hsH hcH, hmul, hsmul t x, hsmul t y, hscaled hsG hcG]
  have hbracket (x y : H.Algebra) : J ⁅x, y⁆ = ⁅J x, J y⁆ := by
    obtain ⟨cH, hh, hH0, hH⟩ := Bch.commutator_quadratic Bch.coordinateLaw BchPolynomial.group
      BchPolynomial.firstTerms Bch.diffeomorphism H hsH hcH x y
    obtain ⟨cG, hg, hG0, hG⟩ := Bch.commutator_quadratic Bch.coordinateLaw BchPolynomial.group
      BchPolynomial.firstTerms Bch.diffeomorphism G hsG hcG (J x) (J y)
    rw [← hH0, ← hG0]
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hJ.comp hh).continuousWithinAt (s := ({0}ᶜ : Set ℝ)) (x := 0))
      (hg.continuousWithinAt (s := ({0}ᶜ : Set ℝ)) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    apply smul_right_injective G.Algebra (pow_ne_zero 2 ht')
    change (t ^ 2) • J (cH t) = (t ^ 2) • cG t
    rw [← hsmul (t ^ 2), ← hH, ← hG]
    change G.log (f (H.exp (H.log ⁅H.exp (t • x), H.exp (t • y)⁆))) = _
    rw [(Bch.diffeomorphism H).2.1, map_commutatorElement, ← hExp (t • x),
      ← hExp (t • y), hsmul t x, hsmul t y]
  exact ⟨{ toFun := J, map_add' := hadd, map_smul' := hsmul, map_lie' := @hbracket }, hExp⟩

/-- The actual group inclusion identifies every layer with its logarithmic
image, allowing reference bases to be pulled back without replacing the
state's filtration by an ambient intersection. -/
theorem exponentialCoordinates_layer {G : NilpotentLieGroup.{u,v}} {k : ℕ}
    {X : FilteredNilmanifold G k} {d Q₀ : ℕ} {B : AdaptedIntegralBasis X d}
    (A : SubgroupModel X B Q₀) :
    ∃ J : A.H.Algebra →ₗ⁅ℝ⁆ G.Algebra, Function.Injective J ∧
      (∀ x, G.exp (J x) = A.incl (A.H.exp x)) ∧
      ∀ i, J '' A.Y.lieLayer i = G.exp ⁻¹' (↑((A.Y.layer i).map A.incl) : Set G.G) := by
  obtain ⟨J, hJ⟩ := exponentialCoordinatesHom A.H G A.incl A.embedding.continuous
  refine ⟨J, ?_, hJ, ?_⟩
  · intro x y hxy
    apply (Bch.diffeomorphism A.H).1.injective
    apply A.embedding.injective
    rw [← hJ, ← hJ, hxy]
  · intro i
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨A.H.exp x, hx, (hJ x).symm⟩
    · rintro ⟨g, hg, he⟩
      refine ⟨A.H.log g, ?_, (Bch.diffeomorphism G).1.injective ?_⟩
      · change A.H.exp (A.H.log g) ∈ A.Y.layer i
        rw [(Bch.diffeomorphism A.H).2.1]
        exact hg
      · rw [hJ, (Bch.diffeomorphism A.H).2.1]
        exact he


open private basis_equivFun_symm_single from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsSubgroup
open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word

/-- Transfer a reference flag for the state's own filtration to the actual
intersection lattice. All height losses are in the fixed-depth grid budget. -/
theorem integralBasis_of_reference (k : ℕ) :
    ∃ C : ℕ, ∀ {G H : NilpotentLieGroup.{u,v}} {d e : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (Y : FilteredLieGroup H k)
    (b : Module.Basis (Fin e) ℝ H.Algebra) (_hFlag : GridsSpec.IsAdaptedFlag Y b)
    (j : H.G →* G.G) (L : H.Algebra →ₗ⁅ℝ⁆ G.Algebra)
    (_hL : Function.Injective L) (_hExp : ∀ x, G.exp (L x) = j (H.exp x))
    {M inner outer : ℕ} (_hM : 1 ≤ M) (_hB : ChartSpec.RationalBasis B.basis M)
    (_hentry : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (L (b i)) j) M)
    (Γ : Subgroup G.G) (_hi : inner ≤ M) (_ho : outer ≤ M)
    (_hgrid : GridsSpec.HasLogarithmicGrids B.basis Γ outer inner),
    let M' := max M (RationalOpsSpec.inverseBound e M)
      let N := max (GridsSpec.budget d M' 1) (GridsSpec.budget d M' 11)
      ∃ (Z : FilteredNilmanifold H k) (D : AdaptedIntegralBasis Z e),
        e ≤ d ∧ Z.lattice = Γ.comap j ∧ (∀ i, Z.layer i = Y.layer i) ∧
        GridsSpec.BoundedChange b D.basis (GridsSpec.budget e N C) ∧
        ChartSpec.RationalBasis D.basis (GridsSpec.budget e N C) := by
  obtain ⟨C, hreduce⟩ := Grids.adaptedBasisFromGrids.{u,v} k k
  refine ⟨C, ?_⟩
  intro G H d e X B Y b hFlag j L hL hExp M inner outer hM hB hentry Γ hi ho hgrid
  classical
  let a := B.basis
  let A : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    a.equivFun.toLinearMap.comp (L.toLinearMap.comp b.equivFun.symm.toLinearMap)
  have hA : Function.Injective A := a.equivFun.injective.comp
    (hL.comp b.equivFun.symm.injective)
  have hed : e ≤ d := by
    simpa using A.finrank_le_finrank_of_injective hA
  have hAentry (i : Fin d) (j : Fin e) : RationalEntryHeightAtMost (A (Pi.single j 1) i) M := by
    change RationalEntryHeightAtMost (a.repr (L (b.equivFun.symm (Pi.single j 1))) i) M
    rw [basis_equivFun_symm_single]
    exact hentry j i
  obtain ⟨J, hJA, hJentry⟩ := GridsInducedCoordinates.bounded_coordinate_leftInverse A hA hM hAentry
  let M' := max M (RationalOpsSpec.inverseBound e M)
  have hM' : M ≤ M' := le_max_left ..
  have hm' : 1 ≤ M' := hM.trans hM'
  have hmono {x : ℝ} {p q : ℕ} (hpq : p ≤ q) :
      RationalEntryHeightAtMost x p → RationalEntryHeightAtMost x q := by
    rintro ⟨z, hz, h⟩
    exact ⟨z, hz, h.trans (by exact_mod_cast hpq)⟩
  have hJentry' (i : Fin e) (j : Fin d) :
      RationalEntryHeightAtMost (J (Pi.single j 1) i) M' :=
    hmono (le_max_right M (RationalOpsSpec.inverseBound e M)) (hJentry i j)
  have hAentry' (i : Fin d) (j : Fin e) :
      RationalEntryHeightAtMost (A (Pi.single j 1) i) M' := hmono hM' (hAentry i j)
  have hcomm (x : Fin e → ℝ) : j (GridsSpec.expCoords b x) = GridsSpec.expCoords a (A x) := by
    unfold GridsSpec.expCoords
    change j (H.exp (b.equivFun.symm x)) =
      G.exp (a.equivFun.symm (a.equivFun (L (b.equivFun.symm x))))
    rw [LinearEquiv.symm_apply_apply, hExp]
  obtain ⟨q, r, hq, hr, hgrid'⟩ := GridsInducedCoordinates.logarithmicGrids_comap a b Γ j
    A J hJA hm' hed (hi.trans hM') (ho.trans hM') hAentry' hJentry' hcomm hgrid
  let U : G.Algebra →ₗ[ℝ] H.Algebra :=
    b.equivFun.symm.toLinearMap.comp (J.comp a.equivFun.toLinearMap)
  have hUL (x : H.Algebra) : U (L x) = x := by
    change b.equivFun.symm (J (a.equivFun (L x))) = x
    have ht := hJA (b.equivFun x)
    change J (a.equivFun (L (b.equivFun.symm (b.equivFun x)))) = b.equivFun x at ht
    rw [LinearEquiv.symm_apply_apply] at ht
    rw [ht, LinearEquiv.symm_apply_apply]
  have hUentry (i : Fin d) (j : Fin e) :
      RationalEntryHeightAtMost (b.repr (U (a i)) j) M' := by
    change RationalEntryHeightAtMost (b.equivFun
      (b.equivFun.symm (J (a.equivFun (a i)))) j) M'
    rw [LinearEquiv.apply_symm_apply]
    have ha : a.equivFun (a i) = Pi.single i 1 := by
      rw [← basis_equivFun_symm_single a i, LinearEquiv.apply_symm_apply]
    rw [ha]
    exact hJentry' j i
  have hb := Chart.transport G H d e M' a b L.toLinearMap U hm'
    (fun i j l => hmono hM' (hB i j l)) (fun i j => hmono hM' (hentry i j)) hUentry
    (fun x y => by
      change U ⁅L x, L y⁆ = ⁅x, y⁆
      rw [← L.map_lie]
      exact hUL _)
  obtain ⟨Y', hY'⟩ := Bch.logarithmFiltration H k Y
  have hs := lowerCentral_trivial Y'
  let N := max (GridsSpec.budget d M' 1) (GridsSpec.budget d M' 11)
  have hN : 1 ≤ N := by
    apply le_trans _ (le_max_left ..)
    apply Nat.succ_le_iff.mpr
    unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
    positivity
  obtain ⟨Z, D, hΓ, hLayer, _, hChange, hRat⟩ :=
    hreduce H e N Y (Γ.comap j) b hs hN (fun i j l => hmono (le_max_right ..) (hb i j l))
      hFlag q r (hq.trans (le_max_left ..)) (hr.trans (le_max_left ..)) hgrid'
  exact ⟨Z, D, hed, hΓ, hLayer, hChange, hRat⟩

private theorem nested_spanning_sets {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : ℕ → Set V) (hs : Monotone s) (n : ℕ) :
    ∃ u : ℕ → Set V, Monotone u ∧
      ∀ i ≤ n, u i ⊆ s i ∧ Submodule.span ℝ (u i) = Submodule.span ℝ (s i) ∧
        LinearIndepOn ℝ id (u i) := by
  classical
  induction n with
  | zero =>
    obtain ⟨t, ht, hs, hi⟩ := exists_linearIndependent ℝ (s 0)
    refine ⟨fun _ => t, fun _ _ _ => le_rfl, fun i h => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    exact ⟨ht, hs, hi⟩
  | succ n ih =>
    obtain ⟨u, hu, hb⟩ := ih
    obtain ⟨t, ht, hut, hspan, hind⟩ :=
      exists_linearIndepOn_id_extension (hb n le_rfl).2.2
        ((hb n le_rfl).1.trans (hs (Nat.le_succ n)))
    refine ⟨fun i => if i ≤ n then u i else t, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j ≤ n
      · simpa only [ite_eq_left hj, ite_eq_left (hij.trans hj)] using hu hij
      · by_cases hi : i ≤ n
        · simpa only [ite_eq_left hi, ite_eq_right hj] using (hu hi).trans hut
        · simp [hi, hj]
    · intro i hi
      by_cases h : i ≤ n
      · simpa only [ite_eq_left h] using hb i h
      · obtain rfl : i = n + 1 := by omega
        simp only [ite_eq_right (Nat.not_succ_le_self n)]
        exact ⟨ht, le_antisymm (Submodule.span_mono ht) (Submodule.span_le.mpr hspan), hind⟩

set_option maxHeartbeats 1200000 in
/-- Choose a central flag by extending bounded spanning sets from the deepest
layer up and ordering the chosen vectors by their last nonzero layer. -/
theorem referenceBasis_of_layers {H : NilpotentLieGroup.{u,v}} {k : ℕ}
    (Y : FilteredLieGroup H k) (good : Set H.Algebra)
    (hgood : ∀ i, Submodule.span ℝ (good ∩ Y.lieLayer i) =
      Submodule.span ℝ (Y.lieLayer i)) :
    ∃ (e : ℕ) (b : Module.Basis (Fin e) ℝ H.Algebra),
      GridsSpec.IsAdaptedFlag Y b ∧ ∀ i, b i ∈ good := by
  classical
  obtain ⟨F, hF⟩ := Bch.logarithmFiltration H k Y
  let s (n : ℕ) := good ∩ Y.lieLayer (k - n)
  have hs : Monotone s := by
    intro i j hij x hx
    exact ⟨hx.1, Y.decreasing (Nat.sub_le_sub_left hij k) hx.2⟩
  have hspan (n : ℕ) : Submodule.span ℝ (s n) = (F.layer (k - n)).toSubmodule := by
    change Submodule.span ℝ (good ∩ Y.lieLayer (k - n)) = _
    rw [hgood, ← (hF (k - n)).1]
    exact Submodule.span_eq _
  obtain ⟨u, hu, hU⟩ := nested_spanning_sets s hs k
  have htop : Submodule.span ℝ (u k) = ⊤ := by
    rw [(hU k le_rfl).2.1, hspan, Nat.sub_self, F.layer_zero]
    rfl
  let a : Module.Basis (u k) ℝ H.Algebra := Module.Basis.mk (hU k le_rfl).2.2 (by
    change ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : u k → H.Algebra))
    rw [Subtype.range_coe, htop])
  have : Finite (u k) := Module.Finite.finite_basis a
  let := Fintype.ofFinite (u k)
  let e := Fintype.card (u k)
  let a₀ := a.reindex (Fintype.equivFin (u k))
  have ha₀ (i : Fin e) : a₀ i ∈ u k := by
    simp only [a₀, Module.Basis.reindex_apply, a, Module.Basis.mk_apply, id_eq]
    exact ((Fintype.equivFin (u k)).symm i).property
  let birth (i : Fin e) := Nat.find (show ∃ n, a₀ i ∈ u n from ⟨k, ha₀ i⟩)
  have hbirth (i : Fin e) (n : ℕ) : birth i ≤ n ↔ a₀ i ∈ u n := by
    constructor
    · intro h
      exact hu h (Nat.find_spec (show ∃ n, a₀ i ∈ u n from ⟨k, ha₀ i⟩))
    · exact Nat.find_min' (show ∃ n, a₀ i ∈ u n from ⟨k, ha₀ i⟩)
  have hbk (i : Fin e) : birth i ≤ k := (hbirth i k).mpr (ha₀ i)
  let depth (i : Fin e) := k - birth i
  let σ := Tuple.sort depth
  let b : Module.Basis (Fin e) ℝ H.Algebra := a₀.reindex σ.symm
  let rank (i : Fin e) := depth (σ i)
  have hrank : Monotone rank := Tuple.monotone_sort depth
  have hbi (i : Fin e) : b i = a₀ (σ i) := by simp [b]
  have hmem (i : Fin e) (n : ℕ) : b i ∈ F.layer n ↔ n ≤ rank i := by
    by_cases hn : n ≤ k
    · have he : Submodule.span ℝ (u (k - n)) = (F.layer n).toSubmodule := by
        rw [(hU _ (Nat.sub_le ..)).2.1, hspan, Nat.sub_sub_self hn]
      have hiff : a₀ (σ i) ∈ F.layer n ↔ a₀ (σ i) ∈ u (k - n) := by
        constructor
        · intro hm
          let I : Set (Fin e) := a₀ ⁻¹' u (k - n)
          have hI : a₀ '' I = u (k - n) := by
            refine Set.image_preimage_eq_of_subset ?_
            intro x hx
            have hux : x ∈ u k := hu (Nat.sub_le ..) hx
            refine ⟨(Fintype.equivFin (u k)) ⟨x, hux⟩, ?_⟩
            simp [a₀, a]
          have hms : a₀ (σ i) ∈ Submodule.span ℝ (a₀ '' I) := by
            rw [hI, he]
            exact hm
          exact (a₀.mem_span_image.mp hms) (by simp)
        · intro hm
          change a₀ (σ i) ∈ (F.layer n).toSubmodule
          rw [← he]
          exact Submodule.subset_span hm
      rw [hbi, hiff, ← hbirth]
      change birth (σ i) ≤ k - n ↔ n ≤ k - birth (σ i)
      have hh := hbk (σ i)
      omega
    · rw [F.trivial n (by omega)]
      constructor
      · intro h
        exact (b.ne_zero i ((LieSubalgebra.mem_bot _).mp h)).elim
      · intro h
        have hh : rank i ≤ k := Nat.sub_le ..
        omega
  have hlayer (n : ℕ) : (F.layer n).toSubmodule =
      Submodule.span ℝ (b '' {i : Fin e | n ≤ rank i}) := by
    by_cases hn : n ≤ k
    · have hset : b '' {i : Fin e | n ≤ rank i} = u (k - n) := by
        ext x
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [hbi, ← hbirth]
          change n ≤ k - birth (σ i) at hi
          have hh := hbk (σ i)
          omega
        · intro hx
          have hux : x ∈ u k := hu (Nat.sub_le ..) hx
          let i := (Fintype.equivFin (u k)) ⟨x, hux⟩
          have hi : a₀ i = x := by simp [i, a₀, a]
          refine ⟨σ.symm i, ?_, by simpa only [hbi, Equiv.apply_symm_apply] using hi⟩
          change n ≤ k - birth (σ (σ.symm i))
          rw [Equiv.apply_symm_apply]
          have hx' : a₀ i ∈ u (k-n) := hi.symm ▸ hx
          have hh := (hbirth i (k-n)).mpr hx'
          omega
      rw [hset, (hU _ (Nat.sub_le ..)).2.1, hspan, Nat.sub_sub_self hn]
    · have hset : {i : Fin e | n ≤ rank i} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hh : rank i ≤ k := Nat.sub_le ..
        exact (not_le_of_gt (lt_of_not_ge hn)) ((show n ≤ rank i from hi).trans hh)
      rw [hset, Set.image_empty, Submodule.span_empty, F.trivial n (by omega)]
      rfl
  refine ⟨e, b, ⟨?_, ?_⟩, ?_⟩
  · intro j x y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      have hix : ⁅x, b i⁆ ∈ F.layer (rank i + 1) := by
        rw [Nat.add_comm (rank i) 1]
        exact F.bracket_mem 1 (rank i) (by rw [F.layer_one]; exact LieSubalgebra.mem_top x)
          ((hmem i (rank i)).mpr le_rfl)
      apply (GridsInducedCoordinates.mem_tail_iff b (j+1) _).mpr
      intro l hl
      let I : Set (Fin e) := {v | rank i + 1 ≤ rank v}
      have hI : (F.layer (rank i+1)).toSubmodule = Submodule.span ℝ (b '' I) := hlayer _
      have hbr := b.mem_span_image.mp (show ⁅x, b i⁆ ∈ Submodule.span ℝ (b '' I) from hI ▸ hix)
      by_contra hn
      have ht : l ∈ I := hbr (Finsupp.mem_support_iff.mpr hn)
      have hil : l ≤ i := Fin.le_iff_val_le_val.mpr (by
        change j ≤ i.val at hi
        omega)
      have hr := hrank hil
      change rank i + 1 ≤ rank l at ht
      omega
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [lie_add]; exact Submodule.add_mem _ hy hz
    | smul t y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ t hy
  · intro n
    let j := (Finset.univ.filter (fun i : Fin e => rank i < n)).card
    have hje : j ≤ e := by simpa [j] using Finset.card_filter_le Finset.univ (fun i : Fin e => rank i < n)
    refine ⟨j, hje, ?_⟩
    have hset : {i : Fin e | n ≤ rank i} = {i : Fin e | j ≤ (i : ℕ)} := by
      ext i
      change n ≤ rank i ↔ j ≤ i.val
      simpa only [not_lt, j] using
        (not_congr (Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := i) (a := n) hrank)).symm
    rw [← (hF n).1, ← LieSubalgebra.coe_toSubmodule, hlayer, hset]
    rfl
  · intro i
    rw [hbi]
    exact ((hU k le_rfl).1 (ha₀ (σ i))).1

/-- Use the state's height certificates to choose a bounded reference basis
for its recorded filtration. -/
theorem referenceBasis_of_state {G : NilpotentLieGroup.{u,v}} {k d M : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    (A : SubgroupModel X B M) :
    ∃ (L : A.H.Algebra →ₗ⁅ℝ⁆ G.Algebra)
      (e : ℕ) (b : Module.Basis (Fin e) ℝ A.H.Algebra),
      Function.Injective L ∧ (∀ x, G.exp (L x) = A.incl (A.H.exp x)) ∧
      GridsSpec.IsAdaptedFlag A.Y.toFilteredLieGroup b ∧
      ∀ i j, RationalEntryHeightAtMost (B.basis.repr (L (b i)) j) M := by
  obtain ⟨L, hL, he, hImage⟩ := exponentialCoordinates_layer A
  let good := {x : A.H.Algebra | ∀ i, RationalEntryHeightAtMost (B.basis.repr (L x) i) M}
  suffices hg : ∀ i, Submodule.span ℝ (good ∩ A.Y.lieLayer i) =
      Submodule.span ℝ (A.Y.lieLayer i) by
    obtain ⟨e, b, hb, hbg⟩ := referenceBasis_of_layers A.Y.toFilteredLieGroup good hg
    exact ⟨L, e, b, hL, he, hb, hbg⟩
  intro i
  obtain ⟨_, V, e, c, hc, hheight⟩ := A.layer_height i
  have hv : Submodule.span ℝ (Set.range fun j => (c j : G.Algebra)) = V := by
    change Submodule.span ℝ (Set.range (V.subtype ∘ c)) = V
    rw [Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_subtype_top]
  apply Submodule.map_injective_of_injective (f := L.toLinearMap) hL
  rw [Submodule.map_span, Submodule.map_span]
  have hset : L.toLinearMap '' A.Y.lieLayer i = (V : Set G.Algebra) :=
    (hImage i).trans hc.symm
  rw [hset, Submodule.span_eq]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · exact Set.image_mono Set.inter_subset_right |>.trans hset.subset
  · rw [← hv]
    apply Submodule.span_mono
    rintro z ⟨j, rfl⟩
    obtain ⟨x, hx, heq⟩ := hset.symm.subset (c j).property
    refine ⟨x, ⟨?_, hx⟩, heq⟩
    intro l
    change RationalEntryHeightAtMost (B.basis.repr (L.toLinearMap x) l) M
    rw [heq]
    exact hheight j l

/-- The successive ideals in the relative lower central series, starting at
the designated normal subgroup's Lie ideal. -/
def relativeCentralSeries (H : NilpotentLieGroup.{u,v}) (I : LieIdeal ℝ H.Algebra) :
    ℕ → LieIdeal ℝ H.Algebra
  | 0 => I
  | j+1 => ⁅(⊤ : LieIdeal ℝ H.Algebra), relativeCentralSeries H I j⁆

/-- This group series terminates in the trivial group by the degree of the
retained filtration. Every term is the exponential of the corresponding Lie
ideal. -/
theorem relativeSeries_exponential {H : NilpotentLieGroup.{u,v}} {k : ℕ}
    (Y : FilteredLieGroup H k) (K : Subgroup H.G) (I : LieIdeal ℝ H.Algebra)
    (hK : (K : Set H.G) = H.exp '' (I : Set H.Algebra)) :
    ∃ U : ℕ → Subgroup H.G,
      U 0 = K ∧ (∀ j, U (j+1) = ⁅(⊤ : Subgroup H.G), U j⁆) ∧
      (∀ j, (U j).carrier = H.exp '' (↑(relativeCentralSeries H I j) : Set H.Algebra)) ∧
      U k = ⊥ := by
  let U : ℕ → Subgroup H.G :=
    Nat.rec K (fun _ V => ⁅(⊤ : Subgroup H.G), V⁆)
  have hU (j : ℕ) : (U j).carrier = H.exp '' (↑(relativeCentralSeries H I j) : Set H.Algebra) := by
    induction j with
    | zero => exact hK
    | succ j ih => exact Bch.idealCommutator H (relativeCentralSeries H I j) (U j) ih
  obtain ⟨Y', _⟩ := Bch.logarithmFiltration H k Y
  have hk := lowerCentral_trivial Y'
  have hi (j : ℕ) : relativeCentralSeries H I j ≤ H.lowerCentral (j+1) := by
    induction j with
    | zero => rw [(ExpDerivative.lowerCentral H).1]; exact le_top
    | succ j ih =>
      change ⁅(⊤ : LieIdeal ℝ H.Algebra), relativeCentralSeries H I j⁆ ≤ H.lowerCentral (j+1+1)
      rw [(ExpDerivative.lowerCentral H).2 (j+1) (by omega)]
      exact LieSubmodule.mono_lie le_rfl ih
  refine ⟨U, rfl, fun _ => rfl, hU, ?_⟩
  have hbot : relativeCentralSeries H I k = ⊥ := by
    rw [← le_bot_iff, ← hk]
    exact hi k
  apply le_antisymm _ bot_le
  intro x hx
  change x ∈ (U k).carrier at hx
  rw [hU, hbot] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hz0 : z = 0 := (LieSubmodule.mem_bot z).mp hz
  rw [hz0, (ExpDerivative.exponential H).1.1]
  exact Subgroup.one_mem _

/-- Height of a matrix-vector product with bounded rational entries. -/
theorem linearMap_coordinate_height {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e M N : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (c : Module.Basis (Fin e) ℝ W)
    (L : V →ₗ[ℝ] W) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) M)
    {x : V} (hx : ∀ i, RationalEntryHeightAtMost (b.repr x i) N) (j : Fin e) :
    RationalEntryHeightAtMost (c.repr (L x) j) (RationalOpsSpec.sumBound d (M*N) : ℕ) := by
  classical
  choose α hα ha using fun i => hL i j
  choose β hβ hb using hx
  have hsum : c.repr (L x) j = ∑ i : Fin d, c.repr (L (b i)) j * b.repr x i := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hi (i : Fin d) : RationalOpsSpec.height (α i * β i) ≤ M * N :=
    (RationalOps.arithmetic (α i) (β i)).1.trans (Nat.mul_le_mul
      (by exact_mod_cast ha i) (by exact_mod_cast hb i))
  have hh := (RationalOps.sumProduct (fun i => α i * β i) (M*N) (Nat.mul_le_mul hM hN) hi).1
  exact ⟨∑ i, α i * β i, by simp only [hsum, Rat.cast_sum, Rat.cast_mul, hα, hβ],
    by exact_mod_cast (show RationalOpsSpec.height (∑ i, α i * β i) ≤
      RationalOpsSpec.sumBound d (M*N) by simpa using hh)⟩

/-- A bounded basis of the image is selected from the columns of the
projection of a bounded basis of the source subspace. -/
theorem basisOf_image_height {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e r M N : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (c : Module.Basis (Fin e) ℝ W)
    (L : V →ₗ[ℝ] W) (I : Submodule ℝ V) (a : Module.Basis (Fin r) ℝ I)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) M)
    (ha : ∀ p i, RationalEntryHeightAtMost (b.repr (a p : V) i) N) :
    ∃ (f : ℕ) (A : Module.Basis (Fin f) ℝ (I.map L)), f ≤ r ∧
      ∀ i j, RationalEntryHeightAtMost (c.repr (A i : W) j) (RationalOpsSpec.sumBound d (M*N) : ℕ) := by
  classical
  let v (i : Fin r) := L (a i : V)
  obtain ⟨ι, inj, hinj, hspan, hind⟩ := exists_linearIndependent' ℝ v
  have ht : Submodule.span ℝ (Set.range (v ∘ inj)) = I.map L := by
    rw [hspan]
    change Submodule.span ℝ (Set.range ((L.comp I.subtype) ∘ a)) = _
    rw [Set.range_comp, ← Submodule.map_span, a.span_eq, Submodule.map_comp, Submodule.map_subtype_top]
  let : Finite ι := Finite.of_injective inj hinj
  let : Fintype ι := Fintype.ofFinite ι
  let q := Fintype.equivFin ι
  let A := ((Module.Basis.span hind).map (LinearEquiv.ofEq _ _ ht)).reindex q
  refine ⟨Fintype.card ι, A, ?_, ?_⟩
  · simpa using Fintype.card_le_of_injective inj hinj
  · intro i j
    have hh : (A i : W) = L (a (inj (q.symm i)) : V) := by simp [A, Module.Basis.span_apply, v]
    rw [hh]
    exact linearMap_coordinate_height b c L hM hN hL (ha _) j


/-- Pairwise brackets of the two bases span the next term in the
relative central series. -/
theorem relative_bracket_span {H : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (I : LieIdeal ℝ H.Algebra) (b : Module.Basis (Fin d) ℝ H.Algebra)
    (a : Module.Basis (Fin e) ℝ I) :
    (⁅(⊤ : LieIdeal ℝ H.Algebra), I⁆ : LieIdeal ℝ H.Algebra).toSubmodule =
      Submodule.span ℝ (Set.range fun p : Fin d × Fin e => ⁅b p.1, (a p.2 : H.Algebra)⁆) := by
  let W := Submodule.span ℝ (Set.range fun p : Fin d × Fin e => ⁅b p.1, (a p.2 : H.Algebra)⁆)
  apply le_antisymm
  · rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro z ⟨x, -, y, hy, rfl⟩
    change ⁅x, y⁆ ∈ W
    let Y : I := ⟨y, hy⟩
    have hx := b.sum_repr x
    have hY : (∑ j : Fin e, a.repr Y j • (a j : H.Algebra)) = y := by
      have h := congrArg I.toSubmodule.subtype (a.sum_repr Y)
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using h
    rw [← hx, ← hY, sum_lie_sum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    rw [smul_lie, lie_smul]
    exact W.smul_mem _ (W.smul_mem _ (Submodule.subset_span ⟨(i,j), rfl⟩))
  · apply Submodule.span_le.mpr
    rintro z ⟨⟨i,j⟩, rfl⟩
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (a j).property

/-- One step of the relative series preserves rationality with the height
budget for a matrix product in the original basis. -/
theorem relative_bracket_basis {H : NilpotentLieGroup.{u,v}} {d e M N : ℕ}
    (I : LieIdeal ℝ H.Algebra) (b : Module.Basis (Fin d) ℝ H.Algebra)
    (a : Module.Basis (Fin e) ℝ I) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hB : ChartSpec.RationalBasis b M)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : H.Algebra) j) N) :
    ∃ (f : ℕ) (c : Module.Basis (Fin f) ℝ ↥(⁅(⊤ : LieIdeal ℝ H.Algebra), I⁆ : LieIdeal ℝ H.Algebra)),
      f ≤ d ∧ ∀ i j, RationalEntryHeightAtMost (b.repr (c i : H.Algebra) j)
        (RationalOpsSpec.sumBound d (M*N) : ℕ) := by
  classical
  let J : LieIdeal ℝ H.Algebra := ⁅(⊤ : LieIdeal ℝ H.Algebra), I⁆
  let v (p : Fin d × Fin e) : H.Algebra := ⁅b p.1, (a p.2 : H.Algebra)⁆
  obtain ⟨ι, inj, hinj, hspan, hind⟩ := exists_linearIndependent' ℝ v
  have ht : Submodule.span ℝ (Set.range (v ∘ inj)) = J.toSubmodule :=
    hspan.trans (relative_bracket_span I b a).symm
  let : Finite ι := Finite.of_injective inj hinj
  let : Fintype ι := Fintype.ofFinite ι
  let q := Fintype.equivFin ι
  let c := ((Module.Basis.span hind).map (LinearEquiv.ofEq _ _ ht)).reindex q
  have hc (i : Fin (Fintype.card ι)) : (c i : H.Algebra) = v (inj (q.symm i)) := by
    simp [c, Module.Basis.span_apply]
  have hd : Fintype.card ι ≤ d := by
    simpa [Module.finrank_eq_card_basis b] using hind.fintype_card_le_finrank
  refine ⟨Fintype.card ι, c, hd, ?_⟩
  intro i l
  generalize hpj : inj (q.symm i) = p₀
  obtain ⟨p,j⟩ := p₀
  have hsum : b.repr ⁅b p, (a j : H.Algebra)⁆ l =
      ∑ h : Fin d, b.repr ⁅b p, b h⁆ l * b.repr (a j : H.Algebra) h := by
    conv_lhs => rw [← b.sum_repr (a j : H.Algebra)]
    simp only [lie_sum, lie_smul, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  choose α hα hαB using fun h : Fin d => hB p h l
  choose β hβ hβB using ha j
  have hprod (h : Fin d) : RationalOpsSpec.height (α h * β h) ≤ M*N :=
    (RationalOps.arithmetic (α h) (β h)).1.trans (Nat.mul_le_mul
      (by exact_mod_cast hαB h) (by exact_mod_cast hβB h))
  have hheight := (RationalOps.sumProduct (fun h => α h * β h) (M*N)
    (Nat.mul_le_mul hM hN) hprod).1
  refine ⟨∑ h, α h * β h, ?_, ?_⟩
  · rw [hc, hpj]
    change ((∑ h, α h * β h : ℚ) : ℝ) = b.repr ⁅b p, (a j : H.Algebra)⁆ l
    rw [hsum, Rat.cast_sum]
    simp only [Rat.cast_mul, hα, hβ]
  · exact_mod_cast (show RationalOpsSpec.height (∑ h, α h * β h) ≤
      RationalOpsSpec.sumBound d (M*N) by simpa using hheight)


private def relativeHeight (d M : ℕ) : ℕ → ℕ
  | 0 => M
  | j+1 => max M (RationalOpsSpec.sumBound d (M * relativeHeight d M j))

/-- Every ideal in the relative lower central series has a controlled
rational basis in the fixed input coordinates. -/
theorem relativeSeries_basis {H : NilpotentLieGroup.{u,v}} {d e M : ℕ}
    (I : LieIdeal ℝ H.Algebra) (b : Module.Basis (Fin d) ℝ H.Algebra)
    (a : Module.Basis (Fin e) ℝ I) (hM : 1 ≤ M)
    (hb : ChartSpec.RationalBasis b M)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : H.Algebra) j) M)
    (n : ℕ) :
    ∃ (f : ℕ) (c : Module.Basis (Fin f) ℝ (relativeCentralSeries H I n)),
      f ≤ d ∧ ∀ i j, RationalEntryHeightAtMost (b.repr (c i : H.Algebra) j) (relativeHeight d M n : ℕ) := by
  have hN (n : ℕ) : 1 ≤ relativeHeight d M n := by
    cases n with
    | zero => exact hM
    | succ _ => exact hM.trans (le_max_left ..)
  induction n with
  | zero =>
    have hd := (a.linearIndependent.map' I.toSubmodule.subtype
      (Submodule.ker_subtype _)).fintype_card_le_finrank
    exact ⟨e, a, by simpa [Module.finrank_eq_card_basis b] using hd, ha⟩
  | succ n ih =>
    obtain ⟨f, c, _, hc⟩ := ih
    obtain ⟨r, a', hr, ha'⟩ := relative_bracket_basis (relativeCentralSeries H I n) b c hM
      (hN n) hb hc
    refine ⟨r, a', hr, fun i j => ?_⟩
    obtain ⟨q, hq, hqh⟩ := ha' i j
    have hbound : RationalOpsSpec.sumBound d (M * relativeHeight d M n) ≤
        relativeHeight d M (n + 1) := le_max_right _ _
    exact ⟨q, hq, hqh.trans (by exact_mod_cast hbound)⟩


/-- The map of right coset spaces induced by a group homomorphism. -/
def map_rightCosets {V W : Type v} [Group V] [Group W]
    (Λ : Subgroup V) (Δ : Subgroup W) (f : V →* W) (hΛ : Λ ≤ Δ.comap f) :
    (V ⧸ Λ) → W ⧸ Δ :=
  Quotient.lift (fun x => QuotientGroup.mk (f x)) (by
    intro x y h
    have hx : x⁻¹ * y ∈ Λ :=
      QuotientGroup.eq.mp (Quotient.sound h : (QuotientGroup.mk x : V ⧸ Λ) = QuotientGroup.mk y)
    apply QuotientGroup.eq.mpr
    have hxy : f (x⁻¹ * y) ∈ Δ := hΛ hx
    simpa only [map_mul, map_inv] using hxy)

/-- Pass to a group model of the quotient while retaining the image lattice
and image filtration. The supplied linear section is adapted layer by layer. -/
theorem realize_filtered_quotient :
    ∀ s k : ℕ, ∃ C : ℕ,
      ∀ {G : NilpotentLieGroup.{u,v}} {d M e : ℕ}
        {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
        (I : LieIdeal ℝ G.Algebra) (a : Module.Basis (Fin e) ℝ I),
        G.lowerCentral (s+1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : G.Algebra) j) M) →
        let R := GridsSpec.budget d M C
        ∃ (H : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold H k)
          (f : G.G →* H.G) (L : G.Algebra →ₗ⁅ℝ⁆ H.Algebra) (J : H.Algebra →ₗ[ℝ] G.Algebra)
          (n : ℕ) (b : Module.Basis (Fin n) ℝ H.Algebra),
          Continuous f ∧ Function.Surjective f ∧
          (f.ker : Set G.G) = G.exp '' (I : Set G.Algebra) ∧
          H.lowerCentral (s+1) = ⊥ ∧ n ≤ d ∧
          (∀ z, f (G.exp z) = H.exp (L z)) ∧
          (∀ z, f (G.exp (J z)) = H.exp z) ∧
          (∀ i z, z ∈ Y.lieLayer i → J z ∈ X.lieLayer i) ∧
          (∀ i z, z ∈ X.lieLayer i → L z ∈ Y.lieLayer i) ∧
          L.toLinearMap.ker = I.toSubmodule ∧ Function.RightInverse J L ∧
          Y.lattice = X.lattice.map f ∧ (∀ i, Y.layer i = (X.layer i).map f) ∧
          (∀ i j, RationalEntryHeightAtMost (b.repr (L (B.basis i)) j) R) ∧
          (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (b i)) j) R) ∧
          GridsSpec.ControlledLattice Y b R := by
  intro s k
  obtain ⟨C, h⟩ := Grids.quotientGrids.{u,v} s k
  refine ⟨C, ?_⟩
  intro G d M e X B I a hs hM hB ha R
  obtain ⟨U, hUn, hU, _, _, H, Y, p, L, J, n, b, hn, hp, hp', hh,
    hker, hJL, hL, hJ, hΛ, hY, hheightL, hheightJ, hlat⟩ :=
    h G d M X B I e a hs hM hB ha
  let : U.Normal := hUn
  let f : G.G →* H.G := p.symm.toMonoidHom.comp (QuotientGroup.mk' U)
  have hf : Continuous f := hp'.comp QuotientGroup.continuous_mk
  have he (z : G.Algebra) : f (G.exp z) = H.exp (L z) := by
    apply p.injective
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    exact (hL z).symm
  have hsJ (z : H.Algebra) : f (G.exp (J z)) = H.exp z := by
    rw [he, show L (J z) = z from hJL z]
  have hK : f.ker = U := by
    ext g
    change p.symm (QuotientGroup.mk' U g) = 1 ↔ g ∈ U
    rw [← p.symm.map_one, p.symm.injective.eq_iff]
    exact QuotientGroup.eq_one_iff g
  have hpcomp : p.symm.toMonoidHom.comp p.toMonoidHom = MonoidHom.id H.G := by
    ext z
    exact p.symm_apply_apply z
  have hlattice : Y.lattice = X.lattice.map f := by
    rw [← Subgroup.map_map, ← hΛ, Subgroup.map_map, hpcomp, Subgroup.map_id]
  have hlayers (i : ℕ) : Y.layer i = (X.layer i).map f := by
    rw [← Subgroup.map_map, ← hY, Subgroup.map_map, hpcomp, Subgroup.map_id]
  refine ⟨H, Y, f, L, J, n, b, hf, p.symm.surjective.comp (QuotientGroup.mk'_surjective U),
    hK ▸ hU, hh, hn, he, hsJ, hJ, ?_, hker, hJL, hlattice, hlayers, hheightL, hheightJ, hlat⟩
  intro i z hz
  change H.exp (L z) ∈ Y.layer i
  rw [← he, hlayers]
  exact ⟨G.exp z, hz, rfl⟩


/-- Killing the relative commutator ideal makes the image of the designated
subgroup central, with exactly the image Lie space in logarithmic coordinates. -/
theorem central_relative_image {G H : NilpotentLieGroup.{u,v}}
    (K : Subgroup G.G) (I : LieIdeal ℝ G.Algebra)
    (f : G.G →* H.G) (L : G.Algebra →ₗ⁅ℝ⁆ H.Algebra)
    (hK : (K : Set G.G) = G.exp '' (I : Set G.Algebra))
    (hL : Function.Surjective L)
    (hker : L.toLinearMap.ker = (⁅(⊤ : LieIdeal ℝ G.Algebra), I⁆ : LieIdeal ℝ G.Algebra).toSubmodule)
    (hf : ∀ z, f (G.exp z) = H.exp (L z)) :
    let T := I.toSubmodule.map L.toLinearMap
    (T : Set H.Algebra) = H.exp ⁻¹' (↑(K.map f) : Set H.G) ∧
    ∀ z : T, ∀ y : H.Algebra, ⁅(z : H.Algebra), y⁆ = 0 := by
  intro T
  constructor
  · ext a
    change a ∈ I.toSubmodule.map L.toLinearMap ↔ H.exp a ∈ K.map f
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨G.exp b, hK.symm.subset ⟨b, hb, rfl⟩, hf b⟩
    · rintro ⟨g, hg, he⟩
      obtain ⟨b, hb, rfl⟩ := hK.subset hg
      rw [hf] at he
      exact ⟨b, hb, (Bch.diffeomorphism H).1.injective he⟩
  · intro z y
    obtain ⟨v, hv, hve⟩ := Submodule.mem_map.mp z.property
    obtain ⟨w, rfl⟩ := hL y
    change L v = (z : H.Algebra) at hve
    rw [← hve, ← L.map_lie]
    change ⁅v, w⁆ ∈ L.toLinearMap.ker
    rw [hker, ← lie_skew v w]
    exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top w) hv)



open GridsSpec (budget)

open private budget_comp budget_mono_dim budget_mono_depth
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsSubgroup
open private sumBound_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private theorem entry_mono {x : ℝ} {M Q : ℕ} (h : M ≤ Q)
    (hx : RationalEntryHeightAtMost x M) : RationalEntryHeightAtMost x Q :=
  ⟨hx.choose, hx.choose_spec.1, hx.choose_spec.2.trans (by exact_mod_cast h)⟩

private theorem budget_height_mono {d M Q C : ℕ} (h : M ≤ Q) :
    budget d M C ≤ budget d Q C :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _

private theorem budget_pos {d M C : ℕ} (h : 1 ≤ M) : 1 ≤ budget d M C :=
  h.trans (GridsInducedCoordinates.inputHeight_le_budget h)

private theorem budget_of_le {d e M N C D : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (he : e ≤ d) (h : N ≤ budget d M C) :
    budget e N D ≤ budget d M (C + D + 1) :=
  (budget_mono_dim hN he).trans ((budget_height_mono h).trans (budget_comp hM))

private theorem budget_step (d M C : ℕ) (hM : 1 ≤ M) :
    RationalOpsSpec.BoundsAt d (budget d M C) (budget d M (C + 1)) :=
  (RationalOps.iteratedGrowth_conditional d M C d hM le_rfl).1

private theorem sum_le_budget {d e M : ℕ} (hM : 1 ≤ M) (hed : e ≤ d) :
    RationalOpsSpec.sumBound e (M * M) ≤ budget d M 1 :=
  (sumBound_mono (Nat.mul_le_mul
    (GridsInducedCoordinates.inputHeight_le_budget (C := 0) hM)
    (GridsInducedCoordinates.inputHeight_le_budget (C := 0) hM))).trans
    (RationalOps.iteratedGrowth_conditional d M 0 e hM hed).1.2.2.1

private theorem sum_budget_step {d e M j : ℕ} (hM : 1 ≤ M) (hed : e ≤ d) :
    RationalOpsSpec.sumBound e (budget d M j * budget d M j) ≤ budget d M (j + 1) :=
  (RationalOps.iteratedGrowth_conditional d M j e hM hed).1.2.2.1

private theorem bounded_leftInverse {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e M : ℕ}
    (b : Module.Basis (Fin e) ℝ V) (a : Module.Basis (Fin d) ℝ W)
    (L : V →ₗ[ℝ] W) (hL : Function.Injective L) (hM : 1 ≤ M)
    (hentry : ∀ i j, RationalEntryHeightAtMost (a.repr (L (b i)) j) M) :
    ∃ J : W →ₗ[ℝ] V, Function.LeftInverse J L ∧
      ∀ i j, RationalEntryHeightAtMost (b.repr (J (a i)) j) (RationalOpsSpec.inverseBound e M : ℕ) := by
  let C := a.equivFun.toLinearMap.comp (L.comp b.equivFun.symm.toLinearMap)
  have hc (i : Fin d) (j : Fin e) : RationalEntryHeightAtMost (C (Pi.single j 1) i) M := by
    change RationalEntryHeightAtMost (a.repr (L (b.equivFun.symm (Pi.single j 1))) i) M
    rw [Basis.equivFun_symm_single]
    exact hentry j i
  obtain ⟨S, hSC, hs⟩ := GridsInducedCoordinates.bounded_coordinate_leftInverse C
    (a.equivFun.injective.comp (hL.comp b.equivFun.symm.injective)) hM hc
  let J := b.equivFun.symm.toLinearMap.comp (S.comp a.equivFun.toLinearMap)
  refine ⟨J, ?_, ?_⟩
  · intro x
    have ht := hSC (b.equivFun x)
    change S (a.equivFun (L (b.equivFun.symm (b.equivFun x)))) = b.equivFun x at ht
    rw [LinearEquiv.symm_apply_apply] at ht
    change b.equivFun.symm (S (a.equivFun (L x))) = x
    rw [ht, LinearEquiv.symm_apply_apply]
  · intro i j
    change RationalEntryHeightAtMost (b.equivFun
      (b.equivFun.symm (S (a.equivFun (a i)))) j) _
    rw [LinearEquiv.apply_symm_apply]
    have ha : a.equivFun (a i) = Pi.single i 1 := by
      rw [← Basis.equivFun_symm_single a i, LinearEquiv.apply_symm_apply]
    rw [ha]
    exact hs j i

/-- Express the state's normal Lie ideal in intrinsic coordinates. -/
private theorem ideal_basis_of_state {G : NilpotentLieGroup.{u,v}} {k d e M : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    (A : SubgroupModel X B M) (K : Subgroup A.H.G) (I : LieIdeal ℝ A.H.Algebra)
    (hI : (I : Set A.H.Algebra) = A.H.exp ⁻¹' (K : Set A.H.G))
    (hK : B.subgroupHeightAtMost (K.map A.incl) M)
    (b : Module.Basis (Fin e) ℝ A.H.Algebra)
    (L : A.H.Algebra →ₗ⁅ℝ⁆ G.Algebra) (J : G.Algebra →ₗ[ℝ] A.H.Algebra)
    (hJL : Function.LeftInverse J L)
    (hExp : ∀ x, G.exp (L x) = A.incl (A.H.exp x))
    {N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hJ : ∀ i j, RationalEntryHeightAtMost (b.repr (J (B.basis i)) j) N) :
    ∃ r : ℕ, ∃ c : Module.Basis (Fin r) ℝ I,
      ∀ i j, RationalEntryHeightAtMost (b.repr (c i : A.H.Algebra) j)
        (RationalOpsSpec.sumBound d (N * M) : ℕ) := by
  obtain ⟨_, V, r, a, hV, ha⟩ := hK
  have himage : ∀ z : V, ∃ x : I, L x = z := by
    intro z
    have hz : (z : G.Algebra) ∈ (V : Set G.Algebra) := z.property
    rw [hV] at hz
    change G.exp (z : G.Algebra) ∈ K.map A.incl at hz
    obtain ⟨g, hg, he⟩ := hz
    refine ⟨⟨A.H.log g, ?_⟩, (Bch.diffeomorphism G).1.injective ?_⟩
    · change A.H.log g ∈ (I : Set A.H.Algebra)
      rw [hI]
      change A.H.exp (A.H.log g) ∈ K
      rwa [(Bch.diffeomorphism A.H).2.1]
    · rw [hExp, (Bch.diffeomorphism A.H).2.1]
      exact he
  have hLmem (x : I) : L x ∈ V := by
    change L x ∈ (V : Set G.Algebra)
    rw [hV]
    change G.exp (L x) ∈ K.map A.incl
    rw [hExp]
    refine ⟨A.H.exp x, ?_, rfl⟩
    have hx := x.property
    change (x : A.H.Algebra) ∈ (I : Set A.H.Algebra) at hx
    rwa [hI] at hx
  let E : I ≃ₗ[ℝ] V :=
    LinearEquiv.ofBijective
      ((L.toLinearMap.comp I.toSubmodule.subtype).codRestrict V hLmem)
      ⟨fun x y h => Subtype.ext (hJL.injective (congrArg Subtype.val h)),
        fun z => by
          obtain ⟨x, hx⟩ := himage z
          exact ⟨x, Subtype.ext hx⟩⟩
  let c := a.map E.symm
  refine ⟨r, c, ?_⟩
  intro i j
  have hci : (c i : A.H.Algebra) = J (a i : G.Algebra) := by
    rw [← hJL (c i : A.H.Algebra)]
    congr 1
    exact congrArg Subtype.val (E.apply_symm_apply (a i))
  rw [hci]
  exact linearMap_coordinate_height B.basis b J hN hM hJ (ha i) j

private theorem budget_max {d M a b : ℕ} (hM : 1 ≤ M) :
    budget d M a ≤ budget d M (max a b) ∧ budget d M b ≤ budget d M (max a b) :=
  ⟨budget_mono_depth hM (le_max_left ..), budget_mono_depth hM (le_max_right ..)⟩

/-- Construct the lattice basis on the original filtered state group. -/
theorem intrinsicModel :
    ∀ k : ℕ, ∃ C : ℕ,
      ∀ {G : NilpotentLieGroup.{u,v}} {d M : ℕ}
        {X Xstar : FilteredNilmanifold G k}
        {B : AdaptedIntegralBasis X d} (Bs : AdaptedIntegralBasis Xstar d)
        (A : SubgroupModel X B M),
        1 ≤ M → ChartSpec.RationalBasis Bs.basis M →
        GridsSpec.BoundedChange B.basis Bs.basis M →
        ∃ D : IntrinsicModel A Xstar.lattice (budget d M C), Function.Injective D.inclLie := by
  intro k
  obtain ⟨Cg, hg⟩ := Grids.ambientGrids.{u,v} k k
  obtain ⟨Cb, hb⟩ := integralBasis_of_reference.{u,v} k
  let t := max Cg 1
  let n := t + 13
  let bnd := n + Cb + 1
  refine ⟨bnd + 1, ?_⟩
  intro G d M X Xstar B Bs A hM hBs hchange
  obtain ⟨F, _⟩ := Bch.logarithmFiltration G k Xstar.toFilteredLieGroup
  obtain ⟨Fh, _⟩ := Bch.logarithmFiltration A.H k A.Y.toFilteredLieGroup
  obtain ⟨inner, outer, hi, ho, hgrid, _⟩ :=
    hg G d M Xstar Bs (lowerCentral_trivial F) hM hBs
  obtain ⟨L, e, b, hL, hExp, hFlag, hEntries⟩ := referenceBasis_of_state A
  let N₀ := budget d M t
  have hN₀ : 1 ≤ N₀ := budget_pos hM
  have hM₀ : M ≤ N₀ := GridsInducedCoordinates.inputHeight_le_budget hM
  have hToStar (i : Fin e) (j : Fin d) :
      RationalEntryHeightAtMost (Bs.basis.repr (L (b i)) j) N₀ :=
    entry_mono ((sum_le_budget hM (e := d) le_rfl).trans (budget_max (a := Cg) hM).2)
      (linearMap_coordinate_height B.basis Bs.basis (LinearMap.id (R := ℝ)) hM hM
        hchange.2 (hEntries i) j)
  obtain ⟨Y, D, hed, hΛ, hF, hD, hDrat⟩ :=
    hb Bs A.Y.toFilteredLieGroup b hFlag A.incl L hL hExp hN₀
      (fun i j l => entry_mono hM₀ (hBs i j l)) hToStar Xstar.lattice
      (hi.trans (budget_max (b := 1) hM).1) (ho.trans (budget_max (b := 1) hM).1) hgrid
  let N₁ := max N₀ (RationalOpsSpec.inverseBound e N₀)
  let N₂ := max (budget d N₁ 1) (budget d N₁ 11)
  have hN₁ : 1 ≤ N₁ := hN₀.trans (le_max_left ..)
  have hN₂ : 1 ≤ N₂ := (budget_pos hN₁ : 1 ≤ budget d N₁ 1).trans (le_max_left ..)
  have hN₁le : N₁ ≤ budget d M (t + 1) :=
    max_le ((budget_step d M t hM).1)
      (RationalOps.iteratedGrowth_conditional d M t e hM hed).1.2.2.2.2.1
  have hN₂le : N₂ ≤ budget d M n := by
    apply max_le
    · exact (budget_of_le hM hN₁ le_rfl hN₁le (D := 1)).trans
        (budget_mono_depth hM (by dsimp [n]; omega))
    · exact budget_of_le hM hN₁ le_rfl hN₁le (D := 11)
  have hDle : budget e N₂ Cb ≤ budget d M bnd := budget_of_le hM hN₂ hed hN₂le
  have hLarge : budget d M bnd ≤ budget d M (bnd + 1) := (budget_step d M bnd hM).1
  have hFiltration : Y.toFilteredLieGroup = A.Y.toFilteredLieGroup := by
    cases hY : Y.toFilteredLieGroup
    cases hA : A.Y.toFilteredLieGroup
    have h : Y.toFilteredLieGroup.layer = A.Y.toFilteredLieGroup.layer := funext hF
    rw [hY, hA] at h
    cases h
    rfl
  refine ⟨{
    Y := Y, dim := e, basis := D, dim_le := hed, lattice_eq := hΛ
    filtration_eq := hFiltration, nilpotence := lowerCentral_trivial Fh
    rationalBasis := fun i j l => entry_mono (hDle.trans hLarge) (hDrat i j l)
    inclLie := L, incl_exp := hExp, incl_height := ?_ }, hL⟩
  intro i j
  have hMbnd : M ≤ budget d M bnd := GridsInducedCoordinates.inputHeight_le_budget hM
  exact entry_mono (sum_budget_step hM hed)
    (linearMap_coordinate_height b B.basis L.toLinearMap (budget_pos hM) (budget_pos hM)
      (fun i j => entry_mono hMbnd (hEntries i j))
      (fun j => entry_mono hDle (hD.1 i j)) j)


private theorem map_inf_of_ker_le {V W : Type*} [Group V] [Group W]
    (L U : Subgroup V) (f : V →* W) (hf : f.ker ≤ U) :
    L.map f ⊓ U.map f = (L ⊓ U).map f := by
  refine le_antisymm ?_ (Subgroup.map_inf_le L U f)
  intro z hz
  obtain ⟨x, hx, hxe⟩ := hz.1
  obtain ⟨y, hy, hye⟩ := hz.2
  refine ⟨x, ⟨hx, ?_⟩, hxe⟩
  have hh : y⁻¹ * x ∈ f.ker := by
    change f (y⁻¹ * x) = 1
    rw [map_mul, map_inv, hxe, hye, inv_mul_cancel]
  simpa using U.mul_mem hy (hf hh)

/-- Construct one quotient with its adapted integral basis and its central periods. -/
theorem quotientModel :
    ∀ k : ℕ, ∃ C : ℕ,
      ∀ {H : NilpotentLieGroup.{u,v}} {d M e f : ℕ} {Y : FilteredNilmanifold H k}
        (B : AdaptedIntegralBasis Y d) (U V : Subgroup H.G)
        (I : LieIdeal ℝ H.Algebra)
        (a : Module.Basis (Fin e) ℝ I)
        (c : Module.Basis (Fin f) ℝ (⁅(⊤ : LieIdeal ℝ H.Algebra), I⁆ : LieIdeal ℝ H.Algebra)),
        (U : Set H.G) = H.exp '' (I : Set H.Algebra) →
        (V : Set H.G) = H.exp '' (↑(⁅(⊤ : LieIdeal ℝ H.Algebra), I⁆ : LieIdeal ℝ H.Algebra) : Set H.Algebra) →
        V = ⁅(⊤ : Subgroup H.G), U⁆ → V ≤ U →
        H.lowerCentral (k + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : H.Algebra) j) M) →
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (c i : H.Algebra) j) M) →
        ∀ Q : ℕ, budget d M C ≤ Q → Nonempty (QuotientModel B U V Q) := by
  intro k
  obtain ⟨Cq, hq⟩ := realize_filtered_quotient.{u,v} k k
  obtain ⟨Cs, hsub⟩ := Grids.subgroupGrids.{u,v} k k
  let depth := Cq + 2 + Cs + 1
  refine ⟨depth, ?_⟩
  intro H d M e f Y B U V I a c hU hV hnext hVU hs hM hB ha hc Q hQ
  let R₀ := budget d M Cq
  let R₁ := budget d M (Cq + 1)
  let R₂ := budget d M (Cq + 2)
  have hR₀ : 1 ≤ R₀ := budget_pos hM
  have hR₁ : 1 ≤ R₁ := budget_pos hM
  have hR₂ : 1 ≤ R₂ := budget_pos hM
  have h01 : R₀ ≤ R₁ := (budget_step d M Cq hM).1
  have h12 : R₁ ≤ R₂ := (budget_step d M (Cq + 1) hM).1
  have hM₀ : M ≤ R₀ := GridsInducedCoordinates.inputHeight_le_budget hM
  have h₂Q : R₂ ≤ Q := (budget_mono_depth hM (by dsimp [depth]; omega)).trans hQ
  obtain ⟨R, Z, π, L, J, r, b, hπ, hsurj, hker, hRs, hrd, hExp, _, hJlayer,
    hLlayer, hkerL, hJL, hΛ, hLayers, hLheight, hJheight, _, _, _, E, hChange, hE⟩ :=
    hq B _ c hs hM hB hc
  have hker' : π.ker = V := SetLike.coe_injective (hker.trans hV.symm)
  have hL' (i : Fin d) (j : Fin r) :
      RationalEntryHeightAtMost (E.basis.repr (L (B.basis i)) j) R₁ :=
    entry_mono (sum_budget_step hM hrd)
      (linearMap_coordinate_height b E.basis (LinearMap.id (R := ℝ)) hR₀ hR₀
        hChange.2 (hLheight i) j)
  have hJ' (i : Fin r) (j : Fin d) :
      RationalEntryHeightAtMost (B.basis.repr (J (E.basis i)) j) R₁ :=
    entry_mono (sum_budget_step hM hrd)
      (linearMap_coordinate_height b B.basis J hR₀ hR₀ hJheight (hChange.1 i) j)
  let T := I.toSubmodule.map L.toLinearMap
  obtain ⟨hT, hCentral⟩ := central_relative_image U I π L hU hJL.surjective hkerL hExp
  obtain ⟨n, A, _, hA⟩ := basisOf_image_height B.basis E.basis L.toLinearMap
    I.toSubmodule a hR₁ hR₁ hL' (fun i j => entry_mono (hM₀.trans h01) (ha i j))
  have hA' (i : Fin n) (j : Fin r) :
      RationalEntryHeightAtMost (E.basis.repr (A i : R.Algebra) j) R₂ :=
    entry_mono (sum_budget_step hM (e := d) le_rfl) (hA i j)
  have hnr : n ≤ r := by
    have hh := (A.linearIndependent.map' T.subtype (Submodule.ker_subtype _)).fintype_card_le_finrank
    simpa [Module.finrank_eq_card_basis E.basis] using hh
  let S : LieSubalgebra ℝ R.Algebra :=
    { toSubmodule := T
      lie_mem' := by
        intro x y hx hy
        change ⁅x, y⁆ ∈ T
        rw [hCentral ⟨x,hx⟩ y]
        exact T.zero_mem }
  obtain ⟨W, hW, hrW, _, ⟨inner, outer, hi, ho, hiB, hoB, hinner, houter⟩, _⟩ :=
    hsub R r R₂ Z E S n A hRs hR₂
      (fun i j l => entry_mono (h01.trans h12) (hE i j l)) hA'
  have hW' : W = U.map π := by
    apply SetLike.coe_injective
    rw [hW]
    change R.exp '' (T : Set R.Algebra) = _
    rw [hT, Set.image_preimage_eq _ (Bch.diffeomorphism R).2.1.surjective]
  have hPeriodBound : budget r R₂ Cs ≤ Q :=
    (budget_of_le hM hR₂ hrd (C := Cq + 2) le_rfl).trans hQ
  have hComm : U.map π ≤ Subgroup.center R.G := by
    apply Subgroup.commutator_top_left_eq_bot_iff_le_center.mp
    rw [← Subgroup.map_top_of_surjective π hsurj, ← Subgroup.map_commutator, ← hnext, ← hker']
    exact Subgroup.map_ker_self π
  exact ⟨{
    R := R, Z := Z, dim := r, basis := E, dim_le := hrd, nilpotence := hRs
    rationalBasis := fun i j l => entry_mono (h01.trans (h12.trans h₂Q)) (hE i j l)
    proj := π, continuous_proj := hπ, surjective_proj := hsurj, ker_proj := hker'
    lattice_eq := hΛ, layers_eq := hLayers, projLie := L, sectionLie := J
    proj_exp := hExp, rightInverse := hJL, proj_layer := hLlayer, section_layer := hJlayer
    proj_height := fun i j => entry_mono (h12.trans h₂Q) (hL' i j)
    section_height := fun i j => entry_mono (h12.trans h₂Q) (hJ' i j)
    centralSpace := T, centralSpace_eq := hT, central_lie := hCentral, central := hComm
    rationalCentral := hW' ▸ hrW, centralDim := n, centralBasis := A, centralDim_le := hnr
    central_height := fun i j => entry_mono h₂Q (hA' i j)
    periods_eq := hΛ ▸ map_inf_of_ker_le Y.lattice U π (hker' ▸ hVU)
    periodGrids := ⟨inner, outer, hi, ho, hiB.trans hPeriodBound, hoB.trans hPeriodBound,
      hinner, houter⟩ }⟩

private theorem relativeHeight_le_budget {d e M : ℕ} (hM : 1 ≤ M) (hed : e ≤ d)
    (i : ℕ) : relativeHeight e M i ≤ budget d M i := by
  induction i with
  | zero => exact GridsInducedCoordinates.inputHeight_le_budget hM
  | succ i ih =>
    apply max_le (GridsInducedCoordinates.inputHeight_le_budget hM)
    exact (sumBound_mono (Nat.mul_le_mul
      (GridsInducedCoordinates.inputHeight_le_budget hM) ih)).trans (sum_budget_step hM hed)

theorem models : modelsStatement.{u,v} := by
  intro k
  obtain ⟨Ci, hi⟩ := intrinsicModel.{u,v} k
  obtain ⟨Cq, hq⟩ := quotientModel.{u,v} k
  obtain ⟨Cs, hs⟩ := Grids.subgroupGrids.{u,v} k k
  let init := Ci + 2
  let tower := init + k + 1
  let total := tower + max Cq Cs + 1
  refine ⟨total, ?_⟩
  intro G d M X Xstar B Bs A K hKn hKr hKh hM hB hBs hChange
  let Q := budget d M total
  obtain ⟨D, hD⟩ := hi Bs A hM hBs hChange
  let N₀ := budget d M Ci
  let N₁ := budget d M (Ci + 1)
  let N₂ := budget d M init
  let N := budget d M tower
  have hN₀ : 1 ≤ N₀ := budget_pos hM
  have hN₁ : 1 ≤ N₁ := budget_pos hM
  have hN₂ : 1 ≤ N₂ := budget_pos hM
  have hN : 1 ≤ N := budget_pos hM
  have h01 : N₀ ≤ N₁ := (budget_step d M Ci hM).1
  have h02 : N₀ ≤ N₂ := budget_mono_depth hM (by dsimp [init]; omega)
  have h0Q : N₀ ≤ Q := budget_mono_depth hM (by dsimp [total, tower, init]; omega)
  have hNQ : N ≤ Q := budget_mono_depth hM (by dsimp [total]; omega)
  have hN₂N : N₂ ≤ N := budget_mono_depth hM (by dsimp [tower]; omega)
  let : K.Normal := hKn
  obtain ⟨I, hI, hIK⟩ := State.normalSubgroupLieIdeal A.Y K hKr
  obtain ⟨J, hJ, hJheight⟩ := bounded_leftInverse D.basis.basis B.basis D.inclLie.toLinearMap
    hD hN₀ D.incl_height
  have hJ' (i : Fin d) (j : Fin D.dim) :
      RationalEntryHeightAtMost (D.basis.basis.repr (J (B.basis i)) j) N₁ :=
    entry_mono (RationalOps.iteratedGrowth_conditional d M Ci D.dim hM D.dim_le).1.2.2.2.2.1
      (hJheight i j)
  obtain ⟨e, a, ha⟩ := ideal_basis_of_state A K I hI hKh D.basis.basis D.inclLie J hJ
    D.incl_exp hM hN₁ hJ'
  have ha' (i : Fin e) (j : Fin D.dim) :
      RationalEntryHeightAtMost (D.basis.basis.repr (a i : A.H.Algebra) j) N₂ :=
    entry_mono ((sumBound_mono (Nat.mul_le_mul_left N₁
      (GridsInducedCoordinates.inputHeight_le_budget hM))).trans
      (sum_budget_step hM (e := d) le_rfl)) (ha i j)
  obtain ⟨U, hU₀, hNext, hU, hLast⟩ := relativeSeries_exponential D.Y.toFilteredLieGroup K I hIK.symm
  have hNormal : ∀ i, (U i).Normal := by
    intro i
    induction i with
    | zero => exact hU₀ ▸ hKn
    | succ i ih =>
      rw [hNext]
      let := ih
      infer_instance
  have hDec : Antitone U := by
    apply antitone_nat_of_succ_le
    intro i
    rw [hNext]
    let := hNormal i
    exact Subgroup.commutator_le_right _ _
  have hRatN : ChartSpec.RationalBasis D.basis.basis N :=
    fun i j l => entry_mono (h02.trans hN₂N) (D.rationalBasis i j l)
  have hBasis (i : ℕ) (hik : i ≤ k) :
      ∃ (r : ℕ) (c : Module.Basis (Fin r) ℝ (relativeCentralSeries A.H I i)),
        r ≤ D.dim ∧ ∀ p j, RationalEntryHeightAtMost (D.basis.basis.repr (c p : A.H.Algebra) j) N := by
    obtain ⟨r, c, hr, hc⟩ := relativeSeries_basis I D.basis.basis a hN₂
      (fun i j l => entry_mono h02 (D.rationalBasis i j l)) ha' i
    refine ⟨r, c, hr, fun p j => entry_mono ?_ (hc p j)⟩
    exact (relativeHeight_le_budget hN₂ D.dim_le i).trans
      (budget_of_le hM hN₂ le_rfl (C := init) le_rfl (D := i) |>.trans
        (budget_mono_depth hM (by dsimp [tower]; omega)))
  let D' : IntrinsicModel A Xstar.lattice Q := {
    D with
    rationalBasis := fun i j l => entry_mono h0Q (D.rationalBasis i j l)
    incl_height := fun i j => entry_mono h0Q (D.incl_height i j) }
  have hQuot (i : Fin k) : Nonempty (QuotientModel D.basis (U i) (U (i + 1)) Q) := by
    obtain ⟨r, b, _, hb⟩ := hBasis i i.isLt.le
    obtain ⟨s, c, _, hc⟩ := hBasis (i + 1) (Nat.succ_le_of_lt i.isLt)
    exact hq D.basis (U i) (U (i + 1)) _ b c (hU i) (hU (i + 1)) (hNext i)
      (hDec (Nat.le_succ _)) D.nilpotence hN hRatN hb hc Q
      ((budget_of_le hM hN D.dim_le (C := tower) le_rfl).trans
        (budget_mono_depth hM (by dsimp [total]; omega)))
  exact ⟨D', ⟨{
    group := U, initial := hU₀, next := hNext, last := hLast, normal := hNormal, decreasing := hDec
    ideal := relativeCentralSeries A.H I, exp_ideal := hU
    rational := by
      intro i h
      obtain ⟨r, c, _, hc⟩ := hBasis i h
      obtain ⟨V, hV, hRat, _⟩ := hs A.H D.dim N D.Y D.basis
        (relativeCentralSeries A.H I i).toLieSubalgebra r c D.nilpotence hN hRatN hc
      exact (SetLike.coe_injective (hV.trans (hU i).symm) : V = U i) ▸ hRat
    idealBasis := by
      intro i h
      obtain ⟨r, c, hr, hc⟩ := hBasis i h
      exact ⟨r, c, hr, fun p j => entry_mono hNQ (hc p j)⟩
    quotient := fun i => Classical.choice (hQuot i) }⟩⟩

end

end LocalUniformity.VerticalModels
