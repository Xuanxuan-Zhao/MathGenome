import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealBanach
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealRepresenter

noncomputable section
namespace FourVolumeAnalysis.AN09
open ContinuousLinearMap InnerProductSpace
open FourVolumeAnalysis.AN09.Specs (schattenNormValue idealTraceValue)
open scoped ENNReal ComplexConjugate
open private finiteBound from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealBanach
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
private lemma rankOne_le (v : K) (u : H) :
    (rankOne ℂ v u).toLinearMap.rank ≤ 1 := by
  have h : (rankOne ℂ v u).range ≤ Submodule.span ℂ ({v} : Set K) := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.smul_mem _ (inner ℂ u x) (Submodule.subset_span (Set.mem_singleton v))
  exact (Submodule.rank_mono h).trans ((rank_span_le _).trans (by simp))

omit [CompleteSpace H] [CompleteSpace K] in
private lemma finiteOne (v : K) (u : H) :
    FiniteDimensional ℂ (rankOne ℂ v u).range :=
  (Module.rank_lt_aleph0_iff (R := ℂ) (M := (rankOne ℂ v u).range)).mp
    ((rankOne_le v u).trans_lt Cardinal.one_lt_aleph0)

theorem schattenRankOne (v : K) (u : H) {p : ℝ} (hp : 1 ≤ p) :
    schattenNormValue p (rankOne ℂ v u) = ‖v‖ * ‖u‖ := by
  let A := rankOne ℂ v u
  have hc : IsCompactOperator A := (memSchatten_finiteRank A p (finiteOne v u) hp).2.1
  have pos := zero_lt_one.trans_le hp
  change (∑' n, Specs.singularSeqValue A n ^ p) ^ (1 / p) = _
  rw [tsum_eq_single 0, singularSeq_zero A hc, one_div, Real.rpow_rpow_inv (norm_nonneg _) pos.ne',
    norm_rankOne]
  intro n hn
  have hz : Specs.singularSeqValue A n ≤ 0 := by
    rw [singularSeq_best A hc]
    have hr : A.toLinearMap.rank < ((n+1 : ℕ) : Cardinal) :=
      (rankOne_le v u).trans_lt (by exact_mod_cast Nat.succ_lt_succ (Nat.pos_of_ne_zero hn))
    simpa using ExpandedFA.CompactSpectral.SingularApproximation.approximationNumber_le_error
      ℂ H K A A (n+1) hr
  rw [hz.antisymm ((singularSeq_properties A hc).1 n), Real.zero_rpow pos.ne']

omit [CompleteSpace H] in
private lemma rieszForm (L : (H →L[ℂ] K) → ℂ) (C : ℝ) (hc : 0 ≤ C)
    (ha : ∀ A D : H →L[ℂ] K, FiniteDimensional ℂ A.range → FiniteDimensional ℂ D.range →
      L (A + D) = L A + L D)
    (hs : ∀ (c : ℂ) (A : H →L[ℂ] K), FiniteDimensional ℂ A.range → L (c • A) = c * L A)
    (hb : ∀ v u, ‖L (rankOne ℂ v u)‖ ≤ C * (‖v‖ * ‖u‖)) :
    ∃ B : H →L[ℂ] K, (∀ v u, L (rankOne ℂ v u) = inner ℂ (B u) v) ∧ ‖B‖ ≤ C := by
  let f (u : H) : K →ₗ[ℂ] ℂ :=
    { toFun := fun v => L (rankOne ℂ v u)
      map_add' := fun v w => by
        rw [map_add, add_apply, ha _ _ (finiteOne v u) (finiteOne w u)]
      map_smul' := fun c v => by
        rw [map_smul, smul_apply, hs _ _ (finiteOne v u)]
        rfl }
  have hf (u : H) (v : K) : ‖f u v‖ ≤ C * ‖u‖ * ‖v‖ := by
    rw [mul_assoc, mul_comm ‖u‖]
    exact hb v u
  let g (u : H) := (f u).mkContinuous (C * ‖u‖) (hf u)
  let b (u : H) := (toDual ℂ K).symm (g u)
  have he (u : H) (v : K) : inner ℂ (b u) v = L (rankOne ℂ v u) :=
    toDual_symm_apply
  let T : H →ₗ[ℂ] K :=
    { toFun := b
      map_add' := fun x y => by
        apply ext_inner_right ℂ
        intro v
        rw [inner_add_left, he, he, he, map_add, ha _ _ (finiteOne v x) (finiteOne v y)]
      map_smul' := fun c x => by
        apply ext_inner_right ℂ
        intro v
        simp only [RingHom.id_apply, inner_smul_left, he, map_smulₛₗ, hs _ _ (finiteOne v x)] }
  have ht (u : H) : ‖T u‖ ≤ C * ‖u‖ := by
    change ‖(toDual ℂ K).symm (g u)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (f u).mkContinuous_norm_le (mul_nonneg hc (norm_nonneg u)) (hf u)
  exact ⟨T.mkContinuous C ht, fun v u => (he u v).symm, T.mkContinuous_norm_le hc ht⟩

omit [CompleteSpace H] [CompleteSpace K] in
private lemma uniqueForm (L : (H →L[ℂ] K) → ℂ) (B : H →L[ℂ] K)
    (hr : ∀ v u, L (rankOne ℂ v u) = inner ℂ (B u) v)
    (D : H →L[ℂ] K) (hd : ∀ v u, L (rankOne ℂ v u) = inner ℂ (D u) v) : D = B :=
  ContinuousLinearMap.ext fun u => ext_inner_right ℂ fun v => (hd v u).symm.trans (hr v u)

private lemma finiteTrace (L : (H →L[ℂ] K) → ℂ) (B : H →L[ℂ] K)
    (ha : ∀ A D : H →L[ℂ] K, FiniteDimensional ℂ A.range → FiniteDimensional ℂ D.range →
      L (A + D) = L A + L D)
    (hr : ∀ v u, L (rankOne ℂ v u) = inner ℂ (B u) v)
    (A : H →L[ℂ] K) (hf : FiniteDimensional ℂ A.range) :
    L A = idealTrace (B.adjoint.comp A) := by
  classical
  let b := stdOrthonormalBasis ℂ A.range
  let v := fun i => (b i : K)
  let F := fun i => rankOne ℂ (v i) (A.adjoint (v i))
  have e : A = ∑ i, F i := by
    ext x
    calc
      A x = A.range.starProjection (A x) :=
        (Submodule.starProjection_eq_self_iff.mpr (show A x ∈ A.range from ⟨x,rfl⟩)).symm
      _ = _ := by
        rw [b.starProjection_eq_sum_rankOne]
        simp only [F, v, sum_apply, rankOne_apply, adjoint_inner_left]
  have fin (s : Finset (Fin (Module.finrank ℂ A.range))) :
      FiniteDimensional ℂ (∑ i ∈ s, F i).range := by
    apply Submodule.finiteDimensional_of_le (S₂ := A.range)
    rintro _ ⟨x,rfl⟩
    change (∑ i ∈ s, F i) x ∈ _
    rw [sum_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).property
  have mem (T : H →L[ℂ] K) (h : FiniteDimensional ℂ T.range) :=
    (idealTrace_cyclic T B.adjoint (.inl (memSchatten_finiteRank T 1 h le_rfl))).1
  have one (v : K) (u : H) :
      L (rankOne ℂ v u) = idealTrace (B.adjoint.comp (rankOne ℂ v u)) := by
    rw [hr, comp_rankOne, rankOne_def, idealTrace_rankOne, adjoint_inner_right]
  suffices ∀ s : Finset (Fin (Module.finrank ℂ A.range)),
      L (∑ i ∈ s, F i) = idealTrace (B.adjoint.comp (∑ i ∈ s, F i)) by
    exact e.symm ▸ this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using one (0 : K) (0 : H)
  | @insert i s hi ih =>
    have fi : FiniteDimensional ℂ (F i).range := finiteOne _ _
    rw [Finset.sum_insert hi, ha _ _ fi (fin s), comp_add,
      (idealTrace_add _ _ (mem _ fi) (mem _ (fin s))).2, ih]
    exact congrArg (· + _) (one _ _)

omit [CompleteSpace H] [CompleteSpace K] in
private lemma finiteCompression (A : H →L[ℂ] K) (E : Submodule ℂ H)
    [FiniteDimensional ℂ E] : FiniteDimensional ℂ (A.comp E.starProjection).range := by
  change FiniteDimensional ℂ (A.toLinearMap.comp E.starProjection.toLinearMap).range
  rw [LinearMap.range_comp, Submodule.range_starProjection]
  infer_instance

private lemma compressionTest (L : (H →L[ℂ] K) → ℂ) (B : H →L[ℂ] K)
    (ht : ∀ A : H →L[ℂ] K, FiniteDimensional ℂ A.range → L A = idealTrace (B.adjoint.comp A))
    (E : Submodule ℂ H) [FiniteDimensional ℂ E] (A : H →L[ℂ] K) :
    ‖idealTraceValue (A.adjoint.comp (B.comp E.starProjection))‖ =
      ‖L (A.comp E.starProjection)‖ := by
  have hp : E.starProjection.adjoint = E.starProjection := isSelfAdjoint_starProjection E
  have hm := (idealTrace_cyclic (B.comp E.starProjection) A.adjoint
    (.inl (memSchatten_finiteRank _ 1 (finiteCompression B E) le_rfl))).1
  have hf : FiniteDimensional ℂ E.starProjection.range := by
    rw [Submodule.range_starProjection]
    infer_instance
  have cyc := (idealTrace_cyclic (B.adjoint.comp A) E.starProjection
    (.inr (memSchatten_finiteRank _ 1 hf le_rfl))).2.2
  change ‖idealTrace _‖ = _
  rw [ht _ (finiteCompression A E), ← RCLike.norm_conj (idealTrace _),
    ← idealTrace_adjoint _ hm, adjoint_comp, adjoint_comp, hp, adjoint_adjoint,
    comp_assoc, cyc, comp_assoc]

theorem schattenRepresenter : Specs.schattenRepresenter := by
  intro H K _ _ _ _ _ _ L C p hp hc ha hs hb
  obtain ⟨B,hr,hn⟩ := rieszForm L C hc ha hs (fun v u => by
    simpa only [schattenRankOne v u hp] using hb _ (finiteOne v u))
  have ht := finiteTrace L B ha hr
  refine ⟨B,hr,uniqueForm L B hr,ht,hn,?_⟩
  intro E hE
  refine ⟨(B.opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg B) E.starProjection_norm_le).trans hn),?_⟩
  intro q hq he
  have hk : IsCompactOperator (B.comp E.starProjection) :=
    (memSchatten_finiteRank _ q (finiteCompression B E) hq).2.1
  apply And.right ((finiteBound _ hq hk hc).mp ?_)
  rw [schattenTests _ hq hp (he.trans (add_comm _ _)) hk]
  refine iSup_le fun A => iSup_le fun hf => iSup_le fun hA => ENNReal.ofReal_le_ofReal ?_
  rw [compressionTest L B ht E A]
  apply (hb _ (finiteCompression A E)).trans
  apply mul_le_of_le_one_right hc
  exact (schattenHolderRightInfty A E.starProjection (memSchatten_finiteRank A p hf hp)
    (Set.mem_univ _)).2.trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans E.starProjection_norm_le)

theorem compactRepresenter : Specs.compactRepresenter := by
  intro H K _ _ _ _ _ _ L C hc ha hs hb
  obtain ⟨B,hr,hn⟩ := rieszForm L C hc ha hs (fun v u => by
    simpa only [norm_rankOne] using hb _ (finiteOne v u))
  have ht := finiteTrace L B ha hr
  refine ⟨B,hr,uniqueForm L B hr,ht,hn,?_⟩
  intro E hE
  have hk : IsCompactOperator (B.comp E.starProjection) :=
    (memSchatten_finiteRank _ 1 (finiteCompression B E) le_rfl).2.1
  apply And.right ((finiteBound _ le_rfl hk hc).mp ?_)
  rw [schattenTestsOne _ hk]
  refine iSup_le fun A => iSup_le fun hf => iSup_le fun hA => ENNReal.ofReal_le_ofReal ?_
  rw [compressionTest L B ht E A]
  exact (hb _ (finiteCompression A E)).trans (mul_le_of_le_one_right hc
    ((A.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans E.starProjection_norm_le)))

end FourVolumeAnalysis.AN09
