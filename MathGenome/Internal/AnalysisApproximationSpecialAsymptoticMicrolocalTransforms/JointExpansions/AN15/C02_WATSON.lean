import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_WATSON
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_GAMMA_MOMENT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.SectorData

open MeasureTheory Set Complex Filter Specs.JointExpansions.AN15
namespace JointExpansions.AN15
noncomputable section
universe u

private def L (z : ℂ) (f : ℝ → ℂ) (t : ℝ) := exp (-(z * t)) * f t

private lemma normL (z : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    ‖L z f t‖ = Real.exp (-z.re * t) * ‖f t‖ := by
  simp [L, norm_exp]

theorem watsonTail : Specs.JointExpansions.AN15.watsonTail := by
  intro F η σ B θ z hη h hB hz hσ
  let a := -η * ‖z‖ * Real.cos θ / 2
  let w := fun t => Real.exp (-σ * t) * ‖F t‖
  let g := fun t => Real.exp ((σ - z.re) * t) * w t
  have he : (fun t => ‖L z F t‖) = g := by
    funext t
    rw [normL]
    dsimp [g, w]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hm : ∀ᵐ t ∂volume.restrict (Ioi η), g t ≤ Real.exp a * w t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : η ≤ t := le_of_lt ht
    apply mul_le_mul_of_nonneg_right _ (by unfold w; positivity)
    apply Real.exp_le_exp.mpr
    have h₀ : 0 ≤ ‖z‖ * Real.cos θ := by linarith [le_max_right σ 0]
    calc
      _ ≤ (-(‖z‖ * Real.cos θ) / 2) * t :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left σ 0]) (hη.le.trans ht')
      _ ≤ (-(‖z‖ * Real.cos θ) / 2) * η :=
        mul_le_mul_of_nonpos_left ht' (by linarith)
      _ = a := by unfold a; ring
  have hw : IntegrableOn w (Ioi η) := h
  have hg : IntegrableOn g (Ioi η) := by
    refine (hw.integrable.const_mul (Real.exp a)).mono_nonneg
      (AEStronglyMeasurable.mul (by fun_prop) hw.aestronglyMeasurable) ?_ hm
    exact Eventually.of_forall fun t => by dsimp [g,w]; positivity
  change IntegrableOn (fun t => ‖L z F t‖) _ ∧ (∫ t in Ioi η, ‖L z F t‖) ≤ _
  rw [he]
  refine ⟨hg, (integral_mono_ae hg (hw.integrable.const_mul _) hm).trans ?_⟩
  rw [integral_const_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left hB (Real.exp_pos a).le

private def poly (b : ℕ → ℝ) (c : ℕ → ℂ) (N : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range N, c j * ↑(t ^ (b j - 1))

private def mon (b : ℕ → ℝ) (z : ℂ) (j : ℕ) (t : ℝ) :=
  exp (-(z * t)) * ↑(t ^ (b j - 1))

private lemma polyL (b : ℕ → ℝ) (c : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    L z (poly b c N) = fun t => ∑ j ∈ Finset.range N, c j * mon b z j t := by
  funext t
  simp only [L, poly, Finset.mul_sum, mon]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private lemma model (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (c : ℕ → ℂ) (N : ℕ)
    (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (L z (poly b c N)) (Ioi 0) ∧
    (∫ t in Ioi 0, L z (poly b c N) t) =
      ∑ j ∈ Finset.range N, c j * (↑(Real.Gamma (b j)) *
        JointExpansions.AN15.rightHalfPlanePower z (-↑(b j))) := by
  have hi (j : ℕ) (_ : j ∈ Finset.range N) :
      IntegrableOn (fun t => c j * mon b z j t) (Ioi 0) :=
    (JointExpansions.AN15.laplaceGammaMoment _ (hb j) z hz).2.1.integrable.const_mul _
  rw [polyL]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  exact congrArg (c j * ·) (JointExpansions.AN15.laplaceGammaMoment _ (hb j) z hz).2.2

private lemma residualTail {P : Type u} (F : P → ℝ → ℂ) (b : ℕ → ℝ)
    (hb : ∀ j, 0 < b j) (c : ℕ → P → ℂ) (N : ℕ) {η : ℝ} (hη : 0 < η)
    (hf : ∀ p, LocallyIntegrableOn (F p) (Ioi 0))
    (hc : ∀ j < N, ∃ D : ℝ, ∀ p, ‖c j p‖ ≤ D)
    (ht : WatsonTailBound F η) :
    WatsonTailBound (fun p => F p - poly b (fun j => c j p) N) η := by
  obtain ⟨σ,B,h⟩ := ht
  let r := max σ 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd : ∀ j, ∃ D : ℝ, j < N → ∀ p, ‖c j p‖ ≤ D := by
    intro j
    by_cases hj : j < N
    · obtain ⟨D,hD⟩ := hc j hj
      exact ⟨D, fun _ => hD⟩
    exact ⟨0, fun hj' => (hj hj').elim⟩
  choose D hD using hd
  let M := fun t => ∑ j ∈ Finset.range N, D j * ‖mon b r j t‖
  have hs : Ioi η ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hη.le
  have hi : IntegrableOn M (Ioi η) := by
    refine integrable_finsetSum _ fun j _ => ?_
    have hj : IntegrableOn (mon b r j) (Ioi 0) :=
      (JointExpansions.AN15.laplaceGammaMoment _ (hb j) r hr).2.1
    exact (hj.mono_set hs).integrable.norm.const_mul _
  refine ⟨r, B + ∫ t in Ioi η, M t, fun p => ?_⟩
  let q := poly b (fun j => c j p) N
  let w := fun t => Real.exp (-σ * t) * ‖F p t‖
  have hw : IntegrableOn w (Ioi η) := (h p).1
  have hle : ∀ᵐ t ∂volume.restrict (Ioi η), ‖L r (F p - q) t‖ ≤ w t + M t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    rw [show L r (F p - q) t = L r (F p) t - L r q t by simp [L,mul_sub]]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [normL, ofReal_re]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left σ 1)) (hη.trans ht').le))
        (norm_nonneg _)
    · unfold q
      rw [polyL]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hD j (Finset.mem_range.mp hj) p) (norm_nonneg _)
  have hsum := hw.integrable.add hi.integrable
  have hg : IntegrableOn (L r (F p - q)) (Ioi η) := by
    apply hsum.mono' _ hle
    have hmeas := (hf p).aestronglyMeasurable.mono_set hs
    unfold L q poly
    apply AEStronglyMeasurable.mul (by fun_prop)
    exact hmeas.sub (by fun_prop)
  have he : (fun t => Real.exp (-r * t) * ‖(F p - q) t‖) =
      fun t => ‖L r (F p - q) t‖ := by simp only [normL, ofReal_re]
  change IntegrableOn (fun t => Real.exp (-r * t) * ‖(F p - q) t‖) _ ∧
    (∫ t in Ioi η, Real.exp (-r * t) * ‖(F p - q) t‖) ≤ _
  rw [he]
  refine ⟨hg.integrable.norm, (integral_mono_ae hg.integrable.norm hsum hle).trans ?_⟩
  simp only [Pi.add_apply, integral_add hw hi]
  exact add_le_add_left (h p).2 _

private lemma estimate (g : ℝ → ℂ) (η β A σ B θ : ℝ) (z : ℂ)
    (hη : 0 < η) (hβ : 0 < β) (hA : 0 ≤ A)
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hl : ∀ t, 0 < t → t ≤ η → ‖g t‖ ≤ A * t ^ (β - 1))
    (ht : IntegrableOn (fun t => Real.exp (-σ * t) * ‖g t‖) (Ioi η) ∧
      (∫ t in Ioi η, Real.exp (-σ * t) * ‖g t‖) ≤ B)
    (hz : ‖z‖ * Real.cos θ ≤ z.re) (hr : 0 < ‖z‖ * Real.cos θ)
    (hs : 2 * max σ 0 ≤ ‖z‖ * Real.cos θ) :
    IntegrableOn (L z g) (Ioi 0) ∧
    ‖∫ t in Ioi 0, L z g t‖ ≤
      A * ((1 / (‖z‖ * Real.cos θ)) ^ β * Real.Gamma β) +
      B * Real.exp (-η * ‖z‖ * Real.cos θ / 2) := by
  let r := ‖z‖ * Real.cos θ
  let M := fun t : ℝ => t ^ (β - 1) * Real.exp (-(r * t))
  have hi : IntegrableOn M (Ioi 0) := by
    simpa [M,r,neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < β - 1 by linarith) (show (0 : ℝ) < 1 by norm_num) hr
  have hsub : Ioc 0 η ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hd : ∀ᵐ t ∂volume.restrict (Ioc 0 η), ‖L z g t‖ ≤ A * M t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    rw [normL]
    calc
      _ ≤ Real.exp (-(r * t)) * (A * t ^ (β - 1)) := by
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hl t ht'.1 ht'.2)
          (norm_nonneg _) (Real.exp_pos _).le
        rw [neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right hz ht'.1.le)
      _ = _ := by unfold M; ring
  have hmeas : AEStronglyMeasurable (L z g) (volume.restrict (Ioi 0)) :=
    AEStronglyMeasurable.mul (by fun_prop) hm
  have hmaj := (hi.mono_set hsub).integrable.const_mul A
  have hlocal := hmaj.mono' (hmeas.mono_set hsub) hd
  have tail := JointExpansions.AN15.watsonTail g η σ B θ z hη ht.1 ht.2 hz hs
  have htail : IntegrableOn (L z g) (Ioi η) :=
    (integrable_norm_iff (hmeas.mono_set (Ioi_subset_Ioi hη.le))).mp tail.1
  have hdis : Disjoint (Ioc 0 η) (Ioi η) :=
    disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂
  rw [← Ioc_union_Ioi_eq_Ioi hη.le, integrableOn_union,
    setIntegral_union hdis measurableSet_Ioi hlocal htail]
  refine ⟨⟨hlocal, htail⟩, (norm_add_le _ _).trans (add_le_add ?_
    ((norm_integral_le_integral_norm _).trans tail.2))⟩
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hlocal.norm hmaj hd).trans ?_)
  rw [integral_const_mul, ← Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hr]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hi ?_ (Eventually.of_forall hsub)) hA
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht') _) (Real.exp_pos _).le

private lemma threshold (η β A σ B θ : ℝ) (hη : 0 < η) (hθ : 0 < Real.cos θ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r : ℝ, R < r →
      2 * max σ 0 ≤ r * Real.cos θ ∧
      A * ((1 / (r * Real.cos θ)) ^ β * Real.Gamma β) +
        B * Real.exp (-η * r * Real.cos θ / 2) ≤ C * r ^ (-β) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β
    (η * Real.cos θ / 2) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  let D := A * ((Real.cos θ) ^ (-β) * Real.Gamma β)
  refine ⟨|D| + |B| + 1, max 1 (max T (2 * max σ 0 / Real.cos θ)),
    by positivity, by positivity, fun r hr => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  have hr₀ := zero_lt_one.trans hr₁
  obtain ⟨hrt,hrs⟩ := max_lt_iff.mp hr₂
  refine ⟨((div_lt_iff₀ hθ).mp hrs).le, ?_⟩
  have he : Real.exp (-η * r * Real.cos θ / 2) ≤ r ^ (-β) := by
    rw [Real.rpow_neg hr₀.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hr₀ β),
      mul_comm, show -η * r * Real.cos θ / 2 = -(η * Real.cos θ / 2) * r by ring]
    exact (hT r hrt.le).le
  have hp : 0 < r ^ (-β) := Real.rpow_pos_of_pos hr₀ _
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    Real.mul_rpow hr₀.le hθ.le]
  calc
    _ = D * r ^ (-β) + B * Real.exp (-η * r * Real.cos θ / 2) := by unfold D; ring
    _ ≤ |D| * r ^ (-β) + |B| * r ^ (-β) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
        (mul_le_mul (le_abs_self _) he (Real.exp_pos _).le (abs_nonneg _))
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hp.le

theorem watsonFinite : Specs.JointExpansions.AN15.watsonFinite := by
  intro P F c α δ η θ N hα hδ hη hθ hπ hf hc hl ht
  let b := fun j : ℕ => α + j * δ
  have hb (j : ℕ) : 0 < b j := by unfold b; positivity
  let q := fun p => poly b (fun j => c j p) N
  let g := fun p => F p - q p
  obtain ⟨A,hA,hlocal⟩ := hl
  obtain ⟨σ,B,hB⟩ := residualTail F b hb c N hη hf hc ht
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  obtain ⟨C,R,hC,hR,hbound⟩ := threshold η (b N) A σ B θ hη hcos
  have main (z : ℂ) (hz : |z.arg| ≤ θ) (hr : R < ‖z‖) (p : P) :
      IntegrableOn (L z (F p)) (Ioi 0) ∧
      ‖(∫ t in Ioi 0, L z (F p) t) -
        ∑ j ∈ Finset.range N, c j p * (↑(Real.Gamma (b j)) *
          rightHalfPlanePower z (-↑(b j)))‖ ≤ C * ‖z‖ ^ (-(b N)) := by
    have hsector : ‖z‖ * Real.cos θ ≤ z.re := by
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hz
      rw [Real.cos_abs] at h
      exact (mul_le_mul_of_nonneg_left h (norm_nonneg z)).trans_eq (norm_mul_cos_arg z)
    have hpos := mul_pos (hR.trans hr) hcos
    obtain ⟨hs,hd⟩ := hbound ‖z‖ hr
    have hm : AEStronglyMeasurable (g p) (volume.restrict (Ioi 0)) := by
      apply (hf p).aestronglyMeasurable.sub
      unfold q poly
      fun_prop
    obtain ⟨hi,he⟩ := estimate (g p) η (b N) A σ B θ z hη (hb N) hA hm
      (hlocal p) (hB p) hsector hpos hs
    obtain ⟨hq,eq⟩ := model b hb (fun j => c j p) N z (hpos.trans_le hsector)
    have e : L z (F p) = fun t => L z (g p) t + L z (q p) t := by
      funext t
      simp [L,g,mul_sub]
    rw [e, integral_add hi hq, ← eq, add_sub_cancel_right]
    exact ⟨hi.integrable.add hq.integrable, he.trans hd⟩
  refine ⟨⟨R, fun z hz hr p => (main z hz hr p).1⟩, ?_, C,R,hC,hR,?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact Real.rpow_pos_of_pos hr _
  intro z hz hr
  exact iSup_le fun p => ENNReal.ofReal_le_ofReal (main z hz hr p).2

theorem watson : Specs.JointExpansions.AN15.watson := by
  intro P F c α δ η hα hδ hη hf hc hl ht θ hθ hπ N hN
  exact JointExpansions.AN15.watsonFinite F c α δ η θ N hα hδ hη hθ hπ hf
    (fun j _ => hc j) (hl N hN) ht

end
end JointExpansions.AN15
