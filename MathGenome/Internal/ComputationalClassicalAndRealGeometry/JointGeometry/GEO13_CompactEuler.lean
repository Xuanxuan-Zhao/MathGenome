import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerSwap
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SimplicialEuler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Triangulation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Pure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CompactEuler
import MathGenome.Internal.D07.Appendix.RealOddExtensions
import Mathlib.Analysis.Real.Sqrt

namespace JointGeometry.GEO13

open Set CategoryTheory
open scoped BigOperators

noncomputable section

open private dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private ScalarDefinable scalar_const scalar_coord scalar_add scalar_mul scalar_div scalar_lt
  definable_restrict_map from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private dOpenSimplex from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StackGluing

universe u

private def positiveOrthant (F : Type*) [Zero F] [LT F] (d : ℕ) : Set (Fin d → F) :=
  {x | ∀ i, 0 < x i}

private theorem euler_positiveOrthant {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] (E : Expansion F) (ho : IsOMinimal E) (d : ℕ) :
    eulerCharacteristic (positiveOrthant F d) = (-1 : ℤ)^d := by
  classical
  have hd (k : ℕ) : Definable E (positiveOrthant F k) :=
    dFiniteAll fun i : Fin k => scalar_lt (scalar_const 0) (scalar_coord i)
  have hI : openInterval ((0 : F) : WithBot F) (⊤ : WithTop F) = Ioi (0 : F) := by
    ext t
    simp [openInterval, Specs.JointGeometry.GEO13_OMin.openInterval]
  have h1 : eulerCharacteristic (positiveOrthant F 1) = -1 := by
    change unaryEulerIntegral (fun t : F =>
      Specs.JointGeometry.GEO13_EulerIntegral.eulerIndicator (positiveOrthant F 1)
        (Fin.snoc Fin.elim0 t)) = -1
    have hi := unaryEulerIntegral_openInterval (F := F) ((0 : F) : WithBot F) ⊤
      (by rw [hI]; exact ⟨1, zero_lt_one⟩)
    change unaryEulerIntegral (Specs.JointGeometry.GEO13_EulerIntegral.eulerIndicator
      (openInterval ((0 : F) : WithBot F) (⊤ : WithTop F))) = -1 at hi
    rw [hI] at hi
    convert hi using 2
    ext t
    simp [positiveOrthant, Fin.forall_fin_one, Fin.snoc_zero, Set.indicator_apply,
      Specs.JointGeometry.GEO13_EulerIntegral.eulerIndicator]
  induction d with
  | zero =>
    change Specs.JointGeometry.GEO13_EulerIntegral.eulerIndicator
      (positiveOrthant F 0) Fin.elim0 = _
    simp [positiveOrthant, Specs.JointGeometry.GEO13_EulerIntegral.eulerIndicator]
  | succ d ih =>
    have he : positiveOrthant F (d + 1) =
        Set.image2 Fin.append (positiveOrthant F d) (positiveOrthant F 1) := by
      ext z
      constructor
      · intro hz
        exact ⟨_, fun i => hz (i.castAdd 1), _, fun i => hz (i.natAdd d),
          Fin.append_castAdd_natAdd⟩
      · rintro ⟨x, hx, y, hy, rfl⟩ i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa using hx j
        · simpa using hy j
    calc
      _ = eulerCharacteristic (Set.image2 Fin.append (positiveOrthant F d)
          (positiveOrthant F 1)) := congrArg eulerCharacteristic he
      _ = eulerCharacteristic (positiveOrthant F d) * eulerCharacteristic (positiveOrthant F 1) :=
        eulerProduct E ho _ _ (hd d) (hd 1)
      _ = _ := by rw [h1, ih, pow_succ]

private theorem scalar_sum {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] {E : Expansion F} {ι α : Type*} (s : Finset α)
    (f : α → (ι → F) → F) (hf : ∀ i ∈ s, ScalarDefinable E (f i)) :
    ScalarDefinable E (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (scalar_const (E := E) (ι := ι) 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact scalar_add (hf i (Finset.mem_insert_self ..))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem euler_openSimplex {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] {n : ℕ} {s : Finset (Fin n → F)}
    (E : Expansion F) (ho : IsOMinimal E) (hs : s.Nonempty)
    (ha : AffineIndependent F ((↑) : s → Fin n → F)) :
    eulerCharacteristic (openSimplex s) = (-1 : ℤ)^(s.card - 1) := by
  classical
  let d := s.card - 1
  let e : Fin (d + 1) ≃ s :=
    (s.equivFinOfCardEq (Nat.sub_add_cancel hs.card_pos).symm).symm
  let v : Fin (d + 1) → Fin n → F := fun i => (e i).val
  have hv : AffineIndependent F v := AffineIndependent.comp_embedding e.toEmbedding ha
  -- Use ratios against vertex zero. The inverse normalizes the tuple (1, z).
  let a (z : Fin d → F) : Fin (d + 1) → F := Fin.cons 1 z
  let T (z : Fin d → F) : F := ∑ i, a z i
  let w (z : Fin d → F) (i : Fin (d + 1)) := a z i / T z
  let b (z : Fin d → F) : Fin n → F := ∑ i, w z i • v i
  have ha_pos {z : Fin d → F} (hz : z ∈ positiveOrthant F d) (i : Fin (d + 1)) :
      0 < a z i :=
    Fin.cases (by exact zero_lt_one) (fun j => hz j) i
  have hT {z : Fin d → F} (hz : z ∈ positiveOrthant F d) : 0 < T z :=
    Finset.sum_pos (fun i _ => ha_pos hz i) Finset.univ_nonempty
  have hw {z : Fin d → F} (hz : z ∈ positiveOrthant F d) : ∑ i, w z i = 1 := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (hT hz).ne'
  have reindex {M : Type u} [AddCommMonoid M] (f : (Fin n → F) → M) :
      (∑ i, f (v i)) = ∑ p ∈ s, f p := by
    exact (Fintype.sum_equiv e (fun i => f (v i)) (fun p => f p.val)
      (fun _ => rfl)).trans (Finset.sum_attach s f)
  have hb {z : Fin d → F} (hz : z ∈ positiveOrthant F d) : b z ∈ openSimplex s := by
    let c (p : Fin n → F) : F := if hp : p ∈ s then w z (e.symm ⟨p, hp⟩) else 0
    have hc (i : Fin (d + 1)) : c (v i) = w z i := by simp [c, v, (e i).property]
    refine ⟨c, fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
      have h : v i = p := congrArg Subtype.val hi
      rw [← h, hc]
      exact div_pos (ha_pos hz i) (hT hz)
    · rw [← reindex c]
      simp only [hc, hw hz]
    · rw [← reindex (fun p => c p • p)]
      simp only [hc, b]
  let f : positiveOrthant F d → openSimplex s := fun z => ⟨b z, hb z.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hweights : ∀ i, w x i = w y i := fun i =>
        hv.eq_of_sum_eq_sum ((hw x.property).trans (hw y.property).symm)
          (congrArg Subtype.val hxy) i (Finset.mem_univ _)
      apply Subtype.ext
      funext j
      have ratio (z : positiveOrthant F d) : w z j.succ / w z 0 = z.val j := by
        change (z.val j / T z) / (1 / T z) = _
        field_simp [(hT z.property).ne']
      rw [← ratio x, ← ratio y, hweights, hweights]
    · rintro ⟨p, c, hc, hcSum, hp⟩
      let u (i : Fin (d + 1)) := c (v i)
      have hu (i : Fin (d + 1)) : 0 < u i := hc _ (e i).property
      have huSum : ∑ i, u i = 1 := (reindex c).trans hcSum
      let z (j : Fin d) := u j.succ / u 0
      have hz : z ∈ positiveOrthant F d := fun j => div_pos (hu _) (hu _)
      have hnorm (i : Fin (d + 1)) : a z i = u i / u 0 := by
        refine Fin.cases ?_ (fun j => rfl) i
        exact (div_self (hu 0).ne').symm
      have htotal : T z = 1 / u 0 := by
        simp only [T, hnorm, div_eq_mul_inv, ← Finset.sum_mul, huSum]
      have hweight (i : Fin (d + 1)) : w z i = u i := by
        rw [show w z i = a z i / T z from rfl, hnorm, htotal]
        field_simp [(hu 0).ne']
      refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
      change b z = p
      simp only [b, hweight, u]
      exact (reindex (fun q => c q • q)).trans hp
  let g := Equiv.ofBijective f hf
  have hd : DefinableMap E (fun x => (g x).val) := by
    change DefinableMap E (fun x : positiveOrthant F d => b x.val)
    have hpos : Definable E (positiveOrthant F d) :=
      dFiniteAll fun i : Fin d => scalar_lt (scalar_const 0) (scalar_coord i)
    apply definable_restrict_map (f := b) hpos
    have haDef (i : Fin (d + 1)) : ScalarDefinable E (fun z => a z i) :=
      Fin.cases (scalar_const 1) (fun j => scalar_coord j) i
    have hTDef : ScalarDefinable E T := scalar_sum _ _ (fun i _ => haDef i)
    intro j
    change ScalarDefinable E (fun z => b z j)
    simpa only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      scalar_sum (E := E) Finset.univ (fun i z => w z i * v i j)
        (fun i _ => scalar_mul (scalar_div (haDef i) hTDef) (scalar_const (v i j)))
  exact (eulerBijection E ho g hd).symm.trans
    (euler_positiveOrthant E ho d)

private theorem euler_realization {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] {n : ℕ} (K : FiniteSimplicialComplex F n) :
    eulerCharacteristic K.realization =
      ∑ s ∈ K.finite_faces.toFinset, (-1 : ℤ)^(s.card - 1) := by
  classical
  let E := pureExpansion F
  let I := K.finite_faces.toFinset
  have hI : (I : Set (Finset (Fin n → F))) = K.faces := K.finite_faces.coe_toFinset
  have hdis : (I : Set (Finset (Fin n → F))).PairwiseDisjoint (openSimplex (F := F)) := by
    rw [hI]
    intro s hs t ht hne
    change Disjoint (openSimplex s) (openSimplex t)
    rw [Set.disjoint_left]
    intro x hx hy
    let a : Specs.JointGeometry.GEO13_PolyhedralStacks.Face K := ⟨s, hs⟩
    let b : Specs.JointGeometry.GEO13_PolyhedralStacks.Face K := ⟨t, ht⟩
    exact hne (Finset.Subset.antisymm
      (PolyhedralStacks.closedBase_openBase_faceLE (t := a) (s := b) hx
        (PolyhedralStacks.openBase_subset_closedBase b hy))
      (PolyhedralStacks.closedBase_openBase_faceLE (t := b) (s := a) hy
        (PolyhedralStacks.openBase_subset_closedBase a hx)))
  have hunion : (⋃ s ∈ I, openSimplex s) = K.realization := by
    change openFaceUnion (I : Set (Finset (Fin n → F))) = _
    rw [hI, K.openFaceUnion_faces]
  calc
    _ = eulerCharacteristic (⋃ s ∈ I, openSimplex s) :=
      congrArg eulerCharacteristic hunion.symm
    _ = ∑ s ∈ I, eulerCharacteristic (openSimplex s) :=
      eulerCharacteristic_biUnion (E := E) (GEO13_Pure.pureIsOMinimal F)
        I openSimplex (fun s _ => dOpenSimplex s) hdis
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' : s ∈ K.faces := K.finite_faces.mem_toFinset.mp hs
      exact euler_openSimplex E (GEO13_Pure.pureIsOMinimal F)
        (K.toSimplicialComplex.nonempty_of_mem_faces hs')
        (K.toSimplicialComplex.indep hs')

private theorem realCoordinateTopology (n : ℕ) :
    (inferInstance : TopologicalSpace (Fin n → ℝ)) =
      Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n :=
  congrArg (fun t : TopologicalSpace ℝ =>
    @Pi.topologicalSpace (Fin n) (fun _ => ℝ) (fun _ => t))
    (OrderTopology.topology_eq_generate_intervals (α := ℝ))

private theorem singularEuler_homeomorph (F : Type u) [Field F]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hX : Homology.FiniteType F (fun j : ℕ => Homology.H F (TopCat.of X) (j : ℤ))) :
    ∃ hY : Homology.FiniteType F (fun j : ℕ => Homology.H F (TopCat.of Y) (j : ℤ)),
      Homology.ordinaryEuler F (TopCat.of X) hX =
        Homology.ordinaryEuler F (TopCat.of Y) hY := by
  let i : TopCat.of X ≅ TopCat.of Y := TopCat.isoOfHomeo e
  let h (j : ℕ) := (Homology.homologyFunctor F (j : ℤ)).mapIso i
  obtain ⟨N, hN⟩ := hX.2
  refine ⟨⟨fun j => ?_, N, fun j hj => (hN j hj).of_iso (h j).symm⟩, ?_⟩
  · let := hX.1 j
    exact FiniteDimensional.of_injective (h j).toLinearEquiv.symm.toLinearMap
      (h j).toLinearEquiv.symm.injective
  · change (∑ᶠ j : ℕ, (-1 : ℤ)^j *
        (Module.finrank F (Homology.H F (TopCat.of X) (j : ℤ)) : ℤ)) =
      ∑ᶠ j : ℕ, (-1 : ℤ)^j *
        (Module.finrank F (Homology.H F (TopCat.of Y) (j : ℤ)) : ℤ)
    congr 1
    funext j
    rw [(h j).toLinearEquiv.finrank_eq]

/-- On compact real semialgebraic sets the geometric characteristic counts the
ordinary singular Betti numbers with alternating signs over any field. -/
theorem compactEuler_eq_ordinaryEuler : Specs.JointGeometry.GEO13_CompactEuler.statement.{u} := by
  intro n X hX hsa F _
  let : IsRealClosed ℝ := IsRealClosed.of_linearOrderedField
    (fun hx => Real.isSquare_iff.mpr hx)
    (fun hp => D07.Appendix.RealOddExtensions.odd_polynomial_has_real_zero _ hp)
  let E := pureExpansion ℝ
  have ho : IsOMinimal E := GEO13_Pure.pureIsOMinimal ℝ
  have hd : Definable E X := (GEO13_Pure.definableIffSemialgebraic X).mpr hsa
  have hc : @IsClosed _ (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n) X := by
    rw [← realCoordinateTopology]
    exact hX.isClosed
  obtain ⟨b, hb⟩ := hX.isBounded.exists_norm_le
  have hb' : ∃ b : ℝ, ∀ x ∈ X, ∀ j, |x j| ≤ b := by
    refine ⟨b, fun x hx j => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x j).trans (hb x hx)
  obtain ⟨K, -, h, hh, -⟩ :=
    closed_triangulation E ho X (fun i : Fin 0 => i.elim0) hd hc hb'
      (fun i => i.elim0)
  have e : K.realization ≃ₜ X := by
    change @Homeomorph _ _ (TopologicalSpace.induced Subtype.val inferInstance)
      (TopologicalSpace.induced Subtype.val inferInstance)
    rw [realCoordinateTopology n]
    exact h
  obtain ⟨hK, heK⟩ := FiniteSimplicialComplex.ordinaryEuler_eq_faceSum F K
  obtain ⟨hfin, he⟩ := singularEuler_homeomorph F e hK
  let t := Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n
  let f : K.realization ≃ X :=
    @Homeomorph.toEquiv _ _ (TopologicalSpace.induced Subtype.val t)
      (TopologicalSpace.induced Subtype.val t) h
  exact ⟨hfin, (eulerBijection E ho f hh).symm.trans
    ((euler_realization K).trans (heK.symm.trans he))⟩

end

end JointGeometry.GEO13
