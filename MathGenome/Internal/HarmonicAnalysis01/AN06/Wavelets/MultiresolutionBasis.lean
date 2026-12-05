import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.MultiresolutionData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.MultiresolutionBasis

noncomputable section

open scoped InnerProductSpace

namespace AN06.Wavelets

private theorem map_dyadicDilation_succ {V : ℤ → Submodule ℂ L2} {φ : L2}
    (h : IsMultiresolution V φ) (j : ℤ) :
    (V 1).map (dyadicDilation j).toLinearEquiv.toLinearMap = V (j + 1) := by
  rw [← IsMultiresolution.map_dyadicDilation h 1, ← Submodule.map_comp,
    ← IsMultiresolution.map_dyadicDilation h (j + 1)]
  congr 1
  ext1 u
  exact dyadicTranslate_comp_dilation j 1 0 u

private theorem map_dyadicDilation_detailSpace {V : ℤ → Submodule ℂ L2} {φ : L2}
    (h : IsMultiresolution V φ) (j : ℤ) :
    (detailSpace V 0).map (dyadicDilation j).toLinearEquiv.toLinearMap = detailSpace V j := by
  change (V (0 + 1) ⊓ (V 0)ᗮ).map (dyadicDilation j).toLinearEquiv.toLinearMap =
    V (j + 1) ⊓ (V j)ᗮ
  rw [zero_add, Submodule.map_inf _ (dyadicDilation j).injective,
    Submodule.map_orthogonal_equiv, map_dyadicDilation_succ h,
    IsMultiresolution.map_dyadicDilation h]

private theorem exists_detail_hilbertBasis {V : ℤ → Submodule ℂ L2} {φ ψ : L2}
    (h : IsMultiresolution V φ) (hψ : IsWavelet V ψ) (j : ℤ) :
    ∃ b : HilbertBasis ℤ ℂ (detailSpace V j),
      ∀ k : ℤ, (b k : L2) = dyadicTranslate j k ψ := by
  obtain ⟨b, hb⟩ := hψ
  let e : detailSpace V 0 ≃ₗᵢ[ℂ] detailSpace V j :=
    ((dyadicDilation j).submoduleMap (detailSpace V 0)).trans
      (LinearIsometryEquiv.ofEq _ _ (map_dyadicDilation_detailSpace h j))
  refine ⟨HilbertBasis.ofRepr (e.symm.trans b.repr), ?_⟩
  intro k
  have he : (e (b k) : L2) = dyadicTranslate j 0 (b k : L2) := rfl
  change (e (b k) : L2) = _
  rw [he, hb, dyadicTranslate_comp_dilation, add_zero]

/-- Orthogonality to all details forces every level projection to have the
same value. The zero intersection and dense union then force the vector to vanish. -/
private theorem eq_zero_of_mem_detail_orthogonal {V : ℤ → Submodule ℂ L2} {φ x : L2}
    (h : IsMultiresolution V φ) (hx : ∀ j, x ∈ (detailSpace V j)ᗮ) :
    x = 0 := by
  let (j : ℤ) : CompleteSpace (V j) := (h.isClosed j).completeSpace_coe
  let P (j : ℤ) : L2 := (V j).starProjection x
  have hmem (j : ℤ) : P j ∈ V j := Submodule.starProjection_apply_mem _ _
  have hres (j : ℤ) : x - P j ∈ (V j)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hstep (j : ℤ) : P j = P (j + 1) := by
    have hle : V j ≤ V (j + 1) := h.monotone (by omega)
    have hr : x - P (j + 1) ∈ (detailSpace V j)ᗮ :=
      Submodule.orthogonal_le inf_le_left (hres (j + 1))
    have hp : P (j + 1) ∈ (detailSpace V j)ᗮ := by
      simpa only [sub_sub_cancel] using (detailSpace V j)ᗮ.sub_mem (hx j) hr
    have hpj : P (j + 1) ∈ V j := by
      rw [← Submodule.orthogonal_inf_orthogonal_inf_of_le hle]
      rw [inf_comm ((V j)ᗮ) (V (j + 1))]
      exact ⟨hp, hmem (j + 1)⟩
    exact Submodule.eq_starProjection_of_mem_orthogonal hpj
      (Submodule.orthogonal_le hle (hres (j + 1)))
  have heq (j : ℤ) : P j = P 0 := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hstep n).symm.trans ih
    | pred n ih =>
      have hs := hstep (-(n : ℤ) - 1)
      rw [sub_add_cancel] at hs
      exact hs.trans ih
  have hp0 : P 0 = 0 := by
    have hp : P 0 ∈ ⨅ j, V j :=
      (Submodule.mem_iInf V).mpr fun j => heq j ▸ hmem j
    rwa [h.iInf_eq_bot, Submodule.mem_bot] at hp
  have hxSup : x ∈ (⨆ j, V j)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro j
    simpa only [heq j, hp0, sub_zero] using hres j
  have hDense : Dense (↑(⨆ j, V j) : Set L2) := by
    refine h.dense_union.mono ?_
    intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact (le_iSup V j) hj
  have htop : (⨆ j, V j).topologicalClosure = ⊤ := by
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, hDense.closure_eq, Submodule.top_coe]
  rwa [← Submodule.orthogonal_closure, htop, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at hxSup

/-- The normalized dilates and translates of a wavelet for an orthonormal
multiresolution form an orthonormal Hilbert basis of Lebesgue L². -/
theorem exists_wavelet_hilbertBasis (V : ℤ → Submodule ℂ L2) (φ ψ : L2)
    (h : IsMultiresolution V φ) (hψ : IsWavelet V ψ) :
    ∃ b : HilbertBasis (ℤ × ℤ) ℂ L2, ∀ j k : ℤ, b (j, k) = dyadicTranslate j k ψ := by
  classical
  choose b hb using fun j => exists_detail_hilbertBasis h hψ j
  let v (p : ℤ × ℤ) : L2 := b p.1 p.2
  have hlt {j l : ℤ} (hjl : j < l) (k m : ℤ) :
      ⟪v (j, k), v (l, m)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (h.monotone (show j + 1 ≤ l by omega) (b j k).property.1) (b l m).property.2
  have hv : Orthonormal ℂ v := by
    refine ⟨fun ⟨j, k⟩ => (b j).orthonormal.norm_eq_one k, ?_⟩
    rintro ⟨j, k⟩ ⟨l, m⟩ hne
    rcases lt_trichotomy j l with hjl | rfl | hlj
    · exact hlt hjl k m
    · exact (b j).orthonormal.inner_eq_zero (fun hkm : k = m => hne (by rw [hkm]))
    · exact inner_eq_zero_symm.mp (hlt hlj m k)
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    apply eq_zero_of_mem_detail_orthogonal h
    intro j
    let : CompleteSpace (detailSpace V j) :=
      (IsMultiresolution.isClosed_detailSpace h j).completeSpace_coe
    have hs := (b j).hasSum_orthogonalProjectionOnto x
    have hinner (k : ℤ) : ⟪(b j k : L2), x⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (f := v) (j, k))) hx
    simp only [hinner, zero_smul] at hs
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (hs.unique hasSum_zero)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv hspan, fun j k => by
    change (HilbertBasis.mkOfOrthogonalEqBot hv hspan : ℤ × ℤ → L2) (j, k) = _
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact hb j k⟩

end AN06.Wavelets
