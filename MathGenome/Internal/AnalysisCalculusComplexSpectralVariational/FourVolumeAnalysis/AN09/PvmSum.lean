import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmSum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CyclicPvm

noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace FourVolumeAnalysis.AN09
universe u v
variable {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def orbitSpace (E : ProjectionValuedMeasure Ω H) (x : H) :=
  (Submodule.span ℂ {y : H | ∃ B, MeasurableSet B ∧ E B x = y}).topologicalClosure

private theorem totalOrbits (E : ProjectionValuedMeasure Ω H) :
    ∃ S : Set H, (∀ x ∈ S, x ≠ 0) ∧
      S.Pairwise (fun x y => orbitSpace E x ⟂ orbitSpace E y) ∧
      (⨆ i : S, orbitSpace E i.val).topologicalClosure = ⊤ := by
  let K := orbitSpace E
  let R := fun x y => K x ⟂ K y
  have : Std.Symm R := ⟨fun _ _ h => Submodule.IsOrtho.symm h⟩
  let A := {S : Set H | (∀ x ∈ S, x ≠ 0) ∧ S.Pairwise R}
  have hz : ∃ S, Maximal (fun S => S ∈ A) S := by
    apply zorn_subset
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    · intro x hx
      obtain ⟨s, hs, h⟩ := Set.mem_sUnion.mp hx
      exact (hc hs).1 x h
    · intro x hx y hy hne
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      obtain ⟨t, ht, hyt⟩ := Set.mem_sUnion.mp hy
      obtain ⟨w, hw, hsw, htw⟩ := hchain.directedOn s hs t ht
      exact (hc hw).2 (hsw hxs) (htw hyt) hne
  obtain ⟨S, hs⟩ := hz
  refine ⟨S, hs.1.1, hs.1.2, ?_⟩
  let M := ⨆ i : S, K i.val
  suffices Mᗮ = ⊥ by
    change M.topologicalClosure = ⊤
    rw [← Submodule.orthogonal_orthogonal_eq_closure, this, Submodule.bot_orthogonal_eq_top]
  apply eq_bot_iff.mpr
  intro y hy
  change y = 0
  by_contra hne
  have he (x) (hx : x ∈ S) : y ∈ (K x)ᗮ :=
    Submodule.orthogonal_le (le_iSup (fun i : S => K i.val) (⟨x,hx⟩ : S)) hy
  have ha : insert y S ∈ A := by
    refine ⟨Set.forall_mem_insert.mpr ⟨hne, hs.1.1⟩,
      Set.pairwise_insert_of_symm.mpr ⟨hs.1.2, ?_⟩⟩
    intro x hx _
    obtain ⟨_, _, h⟩ := cyclicPvm E x
    apply Submodule.topologicalClosure_minimal _ _ (K x).isClosed_orthogonal
    apply Submodule.span_le.mpr
    rintro _ ⟨B, hB, rfl⟩
    exact (h B hB).2.1 y (he x hx)
  have hyS : y ∈ S := hs.2 ha (Set.subset_insert _ _) (Set.mem_insert _ _)
  have hyy : y ∈ K y := Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨Set.univ, MeasurableSet.univ, by rw [E.univ]; rfl⟩)
  exact hne (inner_self_eq_zero.mp (((K y).mem_orthogonal y).mp (he y hyS) y hyy))

private def cutLp (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω) (hB : MeasurableSet B) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2
    (indicatorConstLp ∞ hB (measure_ne_top μ B) (1 : ℂ))

private lemma cutNorm (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω)
    (hB : MeasurableSet B) (f : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖cutLp μ B hB f‖ ^ 2) = ∫⁻ s in B, ‖f s‖ₑ ^ 2 ∂μ := by
  let g := cutLp μ B hB f
  have hn : ‖g‖ₑ ^ 2 = ∫⁻ s, ‖g s‖ₑ ^ 2 ∂μ := by
    rw [Lp.enorm_def]
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by simp) (Lp.aestronglyMeasurable g)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hn, ← lintegral_indicator hB]
  let a := indicatorConstLp ∞ hB (measure_ne_top μ B) (1 : ℂ)
  have ha : a =ᵐ[μ] B.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hg : g =ᵐ[μ] fun s => a s * f s :=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) a f
  apply lintegral_congr_ae
  filter_upwards [hg, ha] with s hs he
  simp only [hs, he]
  by_cases h : s ∈ B <;> simp [h]

omit [CompleteSpace H] in
private lemma sumSquares {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] {V : ∀ i, G i →ₗᵢ[ℂ] H}
    (ho : OrthogonalFamily ℂ G V) (g : ∀ i, G i) {y : H}
    (hs : HasSum (fun i => V i (g i)) y) :
    ENNReal.ofReal (‖y‖ ^ 2) = ∑' i, ENNReal.ofReal (‖g i‖ ^ 2) := by
  have h : HasSum (fun i => ‖g i‖ ^ 2) (‖y‖ ^ 2) :=
    (hs.norm.pow 2).congr (ho.norm_sum g)
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable]

theorem pvmSum : PVMSpec.pvmSum.{u,v} := by
  intro Ω H _ _ _ _ E
  obtain ⟨S, hn, ho, hd⟩ := totalOrbits E
  let μ := fun i : S => E.diagonalMeasure i.val
  let G : S → Type u := fun i => Lp ℂ 2 (μ i)
  let K := fun i : S => orbitSpace E i.val
  let W : ∀ i : S, G i ≃ₗᵢ[ℂ] K i := fun i => (cyclicPvm E i.val).choose
  let V : ∀ i : S, G i →ₗᵢ[ℂ] H := fun i =>
    (K i).subtypeₗᵢ.comp (W i).toLinearIsometry
  have hr (i : S) : LinearMap.range (V i).toLinearMap = K i := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      exact (W i g).property
    · intro y hy
      obtain ⟨g, hg⟩ := (W i).surjective ⟨y, hy⟩
      exact ⟨g, congrArg Subtype.val hg⟩
  have orth : OrthogonalFamily ℂ G V := by
    intro i j hij g f
    have h : K j ≤ (K i)ᗮ := ho j.property i.property (fun e => hij (Subtype.ext e.symm))
    exact ((K i).mem_orthogonal _).mp (h (W j f).property) _ (W i g).property
  have total : IsHilbertSum ℂ G V := by
    apply IsHilbertSum.mk orth
    simp_rw [hr]
    exact le_of_eq hd.symm
  have cut (i : S) (B) (hB : MeasurableSet B) (g : G i) :
      V i (cutLp (μ i) B hB g) = E B (V i g) :=
    ((cyclicPvm E i.val).choose_spec.2 B hB).2.2 g
  let U := total.linearIsometryEquiv.symm
  refine ⟨S, hn, V, hr, total, cut, U, ?_⟩
  intro h
  have hs := total.hasSum_linearIsometryEquiv_symm h
  refine ⟨hs, hs.summable.countable_support.mono ?_, ?_⟩
  · intro i hi he
    exact hi ((V i).injective (he.trans (map_zero (V i)).symm))
  intro B hB
  let g : ∀ i, G i := fun i => cutLp (μ i) B hB (h i)
  have hproj : HasSum (fun i => V i (g i)) (E B (U h)) := by
    simp only [g, cut]
    exact hs.mapL (E B)
  rw [E.diagonalMeasure_apply _ B hB, sumSquares orth g hproj]
  exact tsum_congr fun i => cutNorm (μ i) B hB (h i)

end FourVolumeAnalysis.AN09
