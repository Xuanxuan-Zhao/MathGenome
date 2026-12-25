import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Induction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Discard
import Batteries.Tactic.OpenPrivate

open CategoryTheory
open Specs.CommutativeAlgebraNotes.IdealTorsion (localCohomology)

namespace JointGeometry.Induction

open Specs.JointGeometry.Induction
open Residual
open JointGeometry.Discard (localCohomologyBound cutShortExact residualIdealAnnihilated)
open GEO02_D03_A02_Cohomology GEO02_D03_A02_Dimension

open private saturate_cut minimalAssociated from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Purity
open private affineDimensionFinite from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Dimension

universe u

noncomputable section

variable {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
  {G : List (S K n)}

private theorem J_succ (G : List (S K n)) (j : Fin G.length) :
    J G (j.val + 1) = J G j.val ⊔ Ideal.span {G.get j} := by
  change Ideal.ofList (G.take (j.val + 1)) = Ideal.ofList (G.take j.val) ⊔ _
  rw [List.take_succ_eq_append_getElem j.isLt, Ideal.ofList_append, Ideal.ofList_singleton]
  rfl

private theorem cut_le_residual (G : List (S K n)) (j : Fin G.length) :
    cutIdeal G j ≤ I G (j.val + 1) := by
  rw [← saturate_cut G j]
  intro x hx
  exact mem_saturation_iff.mpr ⟨0, by simpa using hx⟩

/-- The closed set cut out by a proper ideal has finite, nonnegative dimension. -/
private theorem closedDimension (L : Ideal (S K n)) (hL : L ≠ ⊤) :
    ∃ e : ℕ, ringKrullDim (S K n ⧸ L) = e := by
  let : Nontrivial (S K n ⧸ L) := Ideal.Quotient.nontrivial_iff.mpr hL
  obtain ⟨_, _, hmax⟩ := P103.Ch06.AffineDimension.dimension_maximal_components K (S K n ⧸ L)
  obtain ⟨p, hp, hdim⟩ := hmax.1
  let : p.IsPrime := hp.isPrime
  obtain ⟨e, he⟩ := affineDimensionFinite K ((S K n ⧸ L) ⧸ p)
  exact ⟨e, hdim.symm.trans he⟩

private theorem residualSupportHeight (hadm : Admissible d V G) {i : ℕ}
    (hi : i ≤ G.length) (hin : i ≤ n + 1) {L : Ideal (S K n)} (hIL : I G i ≤ L)
    (hL : L ≠ ⊤) {e : ℕ} (he : ringKrullDim (S K n ⧸ L) = e) :
    (L.map (Ideal.Quotient.mk (I G i))).height = (n + 1 - i - e : ℕ) := by
  let H := I G i
  let π := Ideal.Quotient.mk H
  have hproper : H ≠ ⊤ := fun h => hL (top_le_iff.mp (h ▸ hIL))
  have hmap : (L.map π).comap π = L := Ideal.comap_map_mk hIL
  have hmapProper : L.map π ≠ ⊤ := by
    intro ht
    exact hL (by rw [← hmap, ht, Ideal.comap_top])
  have hdim : ringKrullDim (A G i ⧸ L.map π) = e :=
    (ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIL)).trans he
  refine equidimensionalCodimension K (A G i) (L.map π) (n + 1 - i) e hmapProper
    (Purity.residualDimension hadm hi hin hproper) ?_ hdim
  intro p hp
  have hmem : p.comap π ∈ H.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨p, hp, rfl⟩
  have hle : H ≤ p.comap π := hmem.le
  rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective p,
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle)]
  exact (Purity.residualPure hadm hi hin _ (minimalAssociated hmem)).2.2

private theorem previousHeight (hadm : Admissible d V G) (j : Fin G.length)
    (hj : j.val < n) {L : Ideal (S K n)} (hL : L ≠ ⊤)
    (hNext : I G (j.val + 1) ≤ L) {q : ℕ}
    (hq : (q : ℕ∞) < (L.map (Ideal.Quotient.mk (I G (j.val + 1)))).height) :
    ((q + 1 : ℕ) : ℕ∞) < (L.map (Ideal.Quotient.mk (I G j.val))).height := by
  have hPrev : I G j.val ≤ L := le_sup_left.trans ((cut_le_residual G j).trans hNext)
  obtain ⟨e, he⟩ := closedDimension L hL
  rw [residualSupportHeight hadm (by omega) (by omega) hNext hL he] at hq
  rw [residualSupportHeight hadm (by omega) (by omega) hPrev hL he]
  have hq' : q < n + 1 - (j.val + 1) - e := by exact_mod_cast hq
  exact_mod_cast (show q + 1 < n + 1 - j.val - e by omega)

theorem cutCohomologyBound : cutCohomologyBoundType.{u} := by
  intro K _ n d V G hadm j hj c hc L hNext ht q hq x
  by_cases hL : L = ⊤
  · subst L
    exact (localCohomologyEmptySupport (ModuleCat.of (S K n) (B G j)) (q : ℤ)).elim _ _
  have hPrev : I G j.val ≤ L := le_sup_left.trans ((cut_le_residual G j).trans hNext)
  have hq1 := previousHeight hadm j hj hL hNext hq
  have hq0 : (q : ℕ∞) < (L.map (Ideal.Quotient.mk (I G j.val))).height :=
    (show (q : ℕ∞) ≤ ((q + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.le_succ q).trans_lt hq1
  have h := (localCohomologyAnnihilatorPowers L (cutShortExact hadm j)
    (q : ℤ) (t K n) c c).2.2
  rw [two_mul]
  apply h (hc L hPrev ht q hq0) _ x
  have hcast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by omega
  rw [← hcast]
  exact hc L hPrev ht (q + 1) hq1

private theorem cutQuotientStep (G : List (S K n)) (j : Fin G.length) (r : ℕ)
    (hr : ∀ x ∈ I G j.val, t K n ^ r * x ∈ J G j.val) :
    ∀ x ∈ cutIdeal G j, t K n ^ r * x ∈ J G (j.val + 1) := by
  intro x hx
  change x ∈ I G j.val ⊔ Ideal.span {G.get j} at hx
  rw [sup_comm, Ideal.mem_span_singleton_sup] at hx
  obtain ⟨z, y, hy, rfl⟩ := hx
  rw [J_succ, mul_add, ← mul_assoc]
  exact Submodule.add_mem _
    ((le_sup_right : Ideal.span {G.get j} ≤ J G j.val ⊔ Ideal.span {G.get j})
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))))
    ((le_sup_left : J G j.val ≤ J G j.val ⊔ Ideal.span {G.get j}) (hr y hy))

theorem saturationStep : saturationStepType.{u} := by
  intro K _ n G j s hs r c hr hc x hx
  let π := Ideal.Quotient.mk (cutIdeal G j)
  have hP : (P (π (t K n)) s).comap π = I G (j.val + 1) :=
    Purity.cutResidualQuotient G j s hs
  have hxP : π x ∈ P (π (t K n)) s := by
    change x ∈ (P (π (t K n)) s).comap π
    rwa [hP]
  have hcx : t K n ^ c * x ∈ cutIdeal G j := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (t K n ^ c * x) = 0
    rw [map_mul, map_pow]
    exact hc _ hxP
  rw [pow_add, mul_assoc]
  exact cutQuotientStep G j r hr _ hcx

private theorem quotientBotCohomology {R : Type u} [CommRing R] [IsNoetherianRing R]
    (H L : Ideal R) (hH : H = ⊥) (q : ℕ)
    (hq : (q : ℕ∞) < (L.map (Ideal.Quotient.mk H)).height)
    (hvanish : (q : ℕ∞) < L.height →
      Subsingleton ((localCohomology L (q : ℤ)).obj (ModuleCat.of R R))) :
    Subsingleton ((localCohomology L (q : ℤ)).obj (ModuleCat.of R (R ⧸ H))) := by
  subst H
  let e := RingEquiv.quotientBot R
  have hh : (L.map (Ideal.Quotient.mk (⊥ : Ideal R))).height = L.height :=
    e.symm.height_map L
  have h := hvanish (hq.trans_eq hh)
  let e₀ : (R ⧸ (⊥ : Ideal R)) ≃ₐ[R] R := AlgEquiv.quotientBot R R
  let eH := ((localCohomology L (q : ℤ)).mapIso e₀.toLinearEquiv.toModuleIso).toLinearEquiv
  exact ⟨fun x y => eH.injective (h.elim (eH x) (eH y))⟩

private theorem nextCohomologyBound (hadm : Admissible d V G) (j : Fin G.length)
    (hj : j.val < n) (s : Finset (Ideal (B G j))) (hs : IsDecomposition (cutIdeal G j) s)
    (c : ℕ) (hc : localCohomologyBound G j.val c) :
    localCohomologyBound G (j.val + 1) (3 * c + k (cutIdeal G j) s) := by
  let π := Ideal.Quotient.mk (cutIdeal G j)
  let τ := π (t K n)
  let U := (P τ s).restrictScalars (S K n)
  let e := k (cutIdeal G j) s + c
  have hP : (P τ s).comap π = I G (j.val + 1) :=
    Purity.cutResidualQuotient G j s hs
  let f := (Ideal.Quotient.factorₐ (S K n) (cut_le_residual G j)).toLinearMap
  have hker (y : B G j) : f y = 0 ↔ y ∈ U := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk (I G (j.val + 1)) z = 0 ↔ z ∈ (P τ s).comap π
    rw [Ideal.Quotient.eq_zero_iff_mem, hP]
  let T : ShortComplex (ModuleCat.{u} (S K n)) :=
    ShortComplex.mk (ModuleCat.ofHom U.subtype) (ModuleCat.ofHom f) (by
      apply ModuleCat.hom_ext
      ext y
      exact (hker y.val).mpr y.property)
  have hT : T.ShortExact := by
    refine { exact := (ShortComplex.moduleCat_exact_iff T).mpr ?_
             mono_f := (ModuleCat.mono_iff_injective T.f).mpr Subtype.val_injective
             epi_g := (ModuleCat.epi_iff_surjective T.g).mpr ?_ }
    · intro y hy
      exact ⟨⟨y, (hker y).mp hy⟩, rfl⟩
    · intro y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨π z, rfl⟩
  have hU : ∀ y : U, t K n ^ e • y = 0 := by
    intro y
    apply Subtype.ext
    change π (t K n ^ e) * y.val = 0
    rw [map_pow]
    exact residualIdealAnnihilated hadm j hj s hs c hc _ y.property
  intro L hL ht q hq y
  have hB := cutCohomologyBound hadm j hj c hc L hL ht q hq
  have hUcoh := scalarAnnihilatesLocalCohomology L (ModuleCat.of (S K n) U)
    ((q : ℤ) + 1) (t K n ^ e) hU
  have h := (localCohomologyAnnihilatorPowers L hT (q : ℤ) (t K n) (2 * c) e).2.2
    hB hUcoh y
  have he : 2 * c + e = 3 * c + k (cutIdeal G j) s := by dsimp [e]; omega
  rwa [he] at h

theorem prefixAnnihilators : prefixAnnihilatorsType.{u} := by
  intro K _ n d V G hadm s ks hs hk i
  induction i with
  | zero =>
      intro _ _
      refine ⟨?_, ?_⟩
      · intro L _ _ q hq x
        exact (quotientBotCohomology (I G 0) L (I_zero G) q hq
          (localCohomologyBelowHeight (polynomialCohenMacaulay K (n + 1)) L q)).elim _ _
      · intro x hx
        change x ∈ I G 0 at hx
        rw [I_zero, ← J_zero G] at hx
        change t K n ^ (0 : ℕ) * x ∈ J G 0
        simpa only [pow_zero, one_mul] using hx
  | succ i ih =>
      intro hi hin
      let j : Fin G.length := ⟨i, by omega⟩
      have hj : j.val < n := by exact Nat.lt_of_succ_le hin
      obtain ⟨hc, hr⟩ := ih (by omega) (by omega)
      have hdec := hs j hj
      have hcount := hk j hj
      change ks (j.val + 1) = k (cutIdeal G j) (s j) at hcount
      change localCohomologyBound G (j.val + 1) (b ks (j.val + 1)) ∧
        ∀ x ∈ I G (j.val + 1), t K n ^ a ks (j.val + 1) * x ∈ J G (j.val + 1)
      rw [b_succ, a_succ, hcount, Nat.add_assoc]
      exact ⟨nextCohomologyBound hadm j hj (s j) hdec (b ks i) hc,
        saturationStep G j (s j) hdec (a ks i) _ hr
          (residualIdealAnnihilated hadm j hj (s j) hdec (b ks i) hc)⟩

theorem zeroResidualPower : zeroResidualPowerType.{u} := by
  intro K _ n d V G hadm s ks hs hk i hi hin hzero
  have h1 : (1 : S K n) ∈ I G i := by
    change (1 : S K n) ∈ (Specs.JointGeometry.Residual.I G i)
    rw [hzero]
    exact Submodule.mem_top
  simpa only [mul_one] using (prefixAnnihilators hadm s ks hs hk i hi hin).2 1 h1

end
end JointGeometry.Induction
