import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ConeSums
import Mathlib.Tactic.Abel

open Set Metric

namespace JointAnalysis.AN11.ConeSums

private theorem compactOnTranslate
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S P : Set X} (hS : IsClosed S) (hP : IsClosed P)
    (scale : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ P, t • x ∈ P)
    (a : X) (ha : ∀ x ∈ S, x - a ∈ P)
    (f : X → E) (hf : Continuous f)
    (sub : ∀ x, f (x - a) = f x - f a)
    (hom : ∀ (t : ℝ) x, f (t • x) = t • f x)
    (ker : ∀ x ∈ P, f x = 0 → x = 0)
    {K : Set E} (hK : IsCompact K) :
    IsCompact (S ∩ f ⁻¹' K) := by
  let := FiniteDimensional.proper ℝ X
  have lower : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ sphere (0 : X) 1 ∩ P, c ≤ ‖f x‖ := by
    by_cases h : (sphere (0 : X) 1 ∩ P).Nonempty
    · obtain ⟨x, hx, hm⟩ := ((isCompact_sphere 0 1).inter_right hP).exists_isMinOn h
        hf.norm.continuousOn
      refine ⟨‖f x‖, norm_pos_iff.mpr ?_, fun y hy => hm hy⟩
      intro he
      have hn := mem_sphere_zero_iff_norm.mp hx.1
      simp [ker x hx.2 he] at hn
    · exact ⟨1, one_pos, fun x hx => (h ⟨x, hx⟩).elim⟩
  obtain ⟨c, hc, hl⟩ := lower
  obtain ⟨R, hR⟩ := (hK.image (continuous_id.sub (continuous_const (y := f a)))).isBounded.exists_norm_le
  refine (isCompact_closedBall a (max 0 (R / c))).of_isClosed_subset
    (hS.inter (hK.isClosed.preimage hf)) ?_
  rintro x ⟨hx, hk⟩
  rw [mem_closedBall, dist_eq_norm]
  by_cases hz : x - a = 0
  · rw [hz, norm_zero]
    exact le_max_left _ _
  have hn := norm_pos_iff.mpr hz
  have hu : ‖x - a‖⁻¹ • (x - a) ∈ sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have h := hl _ ⟨hu, scale _ (inv_nonneg.mpr hn.le) _ (ha x hx)⟩
  rw [hom, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_eq_div, sub] at h
  exact le_max_of_le_right ((le_div_iff₀' hc).mpr
    (((le_div_iff₀ hn).mp h).trans (hR _ ⟨f x, hk, rfl⟩)))

private theorem zeroPair {E : Type*} [AddCommGroup E] {C : Set E}
    (hp : ∀ x ∈ C, -x ∈ C → x = 0) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have ey := hp y hy ((neg_eq_of_add_eq_zero_left h).symm ▸ hx)
  exact ⟨by simpa [ey] using h, ey⟩

theorem pairCone : Specs.pairCone := by
  intro E _ _ _ A B C hA hB hC hs _ hp ta tb K hK
  obtain ⟨a, ha⟩ := ta
  obtain ⟨b, hb⟩ := tb
  refine compactOnTranslate (hA.prod hB) (hC.prod hC)
    (fun t ht p h => ⟨hs t ht _ h.1, hs t ht _ h.2⟩)
    (a, b) (fun p h => ⟨ha _ h.1, hb _ h.2⟩)
    (fun p => p.1 + p.2) (continuous_fst.add continuous_snd)
    (by intro p; simp; abel) (by intro t p; simp [smul_add]) ?_ hK
  intro p h e
  obtain ⟨hx, hy⟩ := zeroPair hp h.1 h.2 e
  exact Prod.ext hx hy

theorem tripleCone : Specs.tripleCone := by
  intro E _ _ _ A B D C hA hB hD hC hs hadd hp ta tb td K hK
  obtain ⟨a, ha⟩ := ta
  obtain ⟨b, hb⟩ := tb
  obtain ⟨d, hd⟩ := td
  refine compactOnTranslate (hA.prod (hB.prod hD)) (hC.prod (hC.prod hC))
    (fun t ht p h => ⟨hs t ht _ h.1, hs t ht _ h.2.1, hs t ht _ h.2.2⟩)
    (a, b, d) (fun p h => ⟨ha _ h.1, hb _ h.2.1, hd _ h.2.2⟩)
    (fun p => p.1 + p.2.1 + p.2.2)
    ((continuous_fst.add continuous_snd.fst).add continuous_snd.snd)
    (by intro p; simp; abel) (by intro t p; simp [smul_add]) ?_ hK
  intro p h e
  obtain ⟨hxy, hz⟩ := zeroPair hp (hadd _ h.1 _ h.2.1) h.2.2 e
  obtain ⟨hx, hy⟩ := zeroPair hp h.1 h.2.1 hxy
  exact Prod.ext hx (Prod.ext hy hz)

theorem pairCompact : Specs.pairCompact := by
  intro E _ _ _ A B hA hB hc K hK
  have closed := (hA.prod hB).inter
    (hK.isClosed.preimage (continuous_fst.add continuous_snd : Continuous
      (fun p : E × E => p.1 + p.2)))
  rcases hc with ca | cb
  · refine ((ca.prod hK).image (f := fun p => (p.1, p.2 - p.1))
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst))).of_isClosed_subset closed ?_
    rintro ⟨x, y⟩ ⟨⟨hx, _⟩, hk⟩
    exact ⟨(x, x + y), ⟨hx, hk⟩, by simp⟩
  · refine ((cb.prod hK).image (f := fun p => (p.2 - p.1, p.1))
      ((continuous_snd.sub continuous_fst).prodMk continuous_fst)).of_isClosed_subset closed ?_
    rintro ⟨x, y⟩ ⟨⟨_, hy⟩, hk⟩
    exact ⟨(y, x + y), ⟨hy, hk⟩, by simp⟩

theorem tripleCompact : Specs.tripleCompact := by
  intro E _ _ _ A B D hA hB hD hc K hK
  have closed := (hA.prod (hB.prod hD)).inter
    (hK.isClosed.preimage (show Continuous (fun p : E × E × E => p.1 + p.2.1 + p.2.2)
      from (continuous_fst.add continuous_snd.fst).add continuous_snd.snd))
  have recover : Continuous (fun p : E × E × E => p.1 - (p.2.1 + p.2.2)) :=
    continuous_fst.sub (continuous_snd.fst.add continuous_snd.snd)
  rcases hc with ⟨ca, cb⟩ | ⟨ca, cd⟩ | ⟨cb, cd⟩
  · refine ((hK.prod (ca.prod cb)).image
      (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk recover))).of_isClosed_subset closed ?_
    rintro ⟨x, y, z⟩ ⟨⟨hx, hy, _⟩, hk⟩
    exact ⟨(x + y + z, x, y), ⟨hk, hx, hy⟩, by simp⟩
  · refine ((hK.prod (ca.prod cd)).image
      (continuous_snd.fst.prodMk (recover.prodMk continuous_snd.snd))).of_isClosed_subset closed ?_
    rintro ⟨x, y, z⟩ ⟨⟨hx, _, hz⟩, hk⟩
    exact ⟨(x + y + z, x, z), ⟨hk, hx, hz⟩, by simp [add_right_comm x y z]⟩
  · refine ((hK.prod (cb.prod cd)).image
      (recover.prodMk continuous_snd)).of_isClosed_subset closed ?_
    rintro ⟨x, y, z⟩ ⟨⟨_, hy, hz⟩, hk⟩
    exact ⟨(x + y + z, y, z), ⟨hk, hy, hz⟩, by simp [add_assoc]⟩

end JointAnalysis.AN11.ConeSums
