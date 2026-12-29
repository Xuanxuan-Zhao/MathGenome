import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Periodic

noncomputable section
open Filter Topology
namespace JointExpansions.AN13.C05_KOROVKIN
open JointExpansions.AN13.Periodic

universe u

private lemma bound {K : Type u} [TopologicalSpace K] [CompactSpace K] {d : ℕ}
    (φ : Fin d → C(K, ℝ)) (hinj : Function.Injective (fun x : K => fun i => φ i x))
    (f : C(K, ℝ)) (e : ℝ) (he : 0 < e) :
    ∃ A : ℝ, ∀ x y, |f y - f x| ≤ e + A * ∑ i, (φ i y - φ i x)^2 := by
  let D : K × K → ℝ := fun p => ∑ i, (φ i p.2 - φ i p.1)^2
  let S : Set (K × K) := {p | e ≤ |f p.2 - f p.1|}
  have hS : IsCompact S := (isClosed_le continuous_const
    ((f.continuous.comp continuous_snd).sub (f.continuous.comp continuous_fst)).abs).isCompact
  by_cases h : S.Nonempty
  · obtain ⟨⟨a,b⟩, hab, hm⟩ := hS.exists_isMinOn h (f := D) (by unfold D; fun_prop)
    have hd : 0 < D (a,b) := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
      intro hz
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun i => (φ i b - φ i a)^2)
        (fun i _ => sq_nonneg _)).mp hz.symm
      have eq : b = a := hinj (funext fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp
        (hall i (Finset.mem_univ i))))
      change e ≤ |f b - f a| at hab
      simp [eq, he.not_ge] at hab
    refine ⟨2 * ‖f‖ / D (a,b), fun x y => ?_⟩
    change _ ≤ e + _ * D (x,y)
    by_cases hxy : e ≤ |f y - f x|
    · have h1 := f.norm_coe_le_norm x
      have h2 := f.norm_coe_le_norm y
      rw [Real.norm_eq_abs] at h1 h2
      have h3 := mul_le_mul_of_nonneg_left (show D (a,b) ≤ D (x,y) from hm hxy)
        (show 0 ≤ 2 * ‖f‖ / D (a,b) by positivity)
      rw [div_mul_cancel₀ _ hd.ne'] at h3
      linarith [abs_sub (f y) (f x)]
    · have : 0 ≤ D (x,y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact le_add_of_le_of_nonneg (le_of_not_ge hxy) (by positivity)
  · refine ⟨0, fun x y => ?_⟩
    rw [zero_mul, add_zero]
    exact le_of_not_ge fun hxy => h ⟨(x,y), hxy⟩

theorem finiteKorovkin {K : Type u} [TopologicalSpace K] [CompactSpace K] {d : ℕ}
    (φ : Fin d → C(K, ℝ)) (hinj : Function.Injective (fun x : K => fun i => φ i x))
    (L : ℕ → C(K, ℝ) →ₗ[ℝ] C(K, ℝ))
    (hp : ∀ n, Monotone (L n))
    (ho : Tendsto (fun n => L n 1) atTop (𝓝 1))
    (hc : ∀ i, Tendsto (fun n => L n (φ i)) atTop (𝓝 (φ i)))
    (hq : Tendsto (fun n => L n (∑ i, φ i ^ 2)) atTop (𝓝 (∑ i, φ i ^ 2))) :
    ∀ f : C(K, ℝ), Tendsto (fun n => L n f) atTop (𝓝 f) := by
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε / 4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨A, hA⟩ := bound φ hinj f e he
  let q := ∑ i, φ i ^ 2
  let B := fun n => ∑ i, φ i * L n (φ i)
  have hb : Tendsto B atTop (𝓝 q) := by
    unfold B q
    simp only [sq]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hc i)
  let R := fun n => e • L n 1 + A • (L n q - (B n + B n) + q * L n 1)
  have hr : Tendsto R atTop (𝓝 (e • (1 : C(K, ℝ)))) := by
    have ht := (ho.const_smul e).add (((hq.sub (hb.add hb)).add
      (tendsto_const_nhds.mul ho : Tendsto (fun n => q * L n 1) atTop (𝓝 (q * 1)))).const_smul A)
    change Tendsto R atTop (𝓝 (e • (1 : C(K, ℝ)) + A • (q - (q + q) + q * 1))) at ht
    rw [show q - (q + q) + q * 1 = 0 by rw [mul_one]; abel, smul_zero, add_zero] at ht
    exact ht
  have hf : Tendsto (fun n => f * L n 1) atTop (𝓝 f) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := f) |>.mul ho)
  filter_upwards [Metric.tendsto_nhds.mp hr e he, Metric.tendsto_nhds.mp hf e he] with n hn hn'
  rw [dist_eq_norm] at hn hn' ⊢
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (show 0 ≤ 3 * e by positivity)).mpr ?_)
    (by unfold e; linarith)
  intro x
  let g := ∑ i, φ i x • φ i
  let r := e • (1 : C(K, ℝ)) + A • (q - (g + g) + q x • (1 : C(K, ℝ)))
  have hbound : ∀ y, |f y - f x| ≤ r y := by
    intro y
    have eq : ∑ i, (φ i y - φ i x)^2 = q y - (g y + g y) + q x := by
      simp only [q, g, ContinuousMap.sum_apply, ContinuousMap.pow_apply,
        ContinuousMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simpa only [eq, r, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] using hA x y
  have hle : f - f x • (1 : C(K, ℝ)) ≤ r := by
    intro y
    simpa using (le_abs_self _).trans (hbound y)
  have hge : -(f - f x • (1 : C(K, ℝ))) ≤ r := by
    intro y
    simpa using (neg_le_abs _).trans (hbound y)
  have hx : L n r x = R n x := by
    simp only [r, g, R, B, map_add, map_sub, map_smul, map_sum,
      ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.sum_apply, ContinuousMap.mul_apply, smul_eq_mul]
  have h₁ := ContinuousMap.le_def.mp (hp n hle) x
  have h₂ := ContinuousMap.le_def.mp (hp n hge) x
  have h₃ := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm _ x) hn
  have h₄ := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm _ x) hn'
  simp only [hx, map_neg, map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.neg_apply,
    ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.one_apply, smul_eq_mul,
    mul_one, Real.norm_eq_abs, abs_lt] at h₁ h₂ h₃ h₄ ⊢
  rw [abs_le]
  constructor <;> linarith

theorem intervalKorovkin (a b : ℝ)
    (L : ℕ → C(Set.Icc a b, ℝ) →ₗ[ℝ] C(Set.Icc a b, ℝ))
    (hp : ∀ n, Monotone (L n))
    (ho : Tendsto (fun n => L n 1) atTop (𝓝 1))
    (hx : Tendsto (fun n => L n (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))) atTop (𝓝 (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))))
    (hs : Tendsto (fun n => L n ((⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ)) ^ 2)) atTop (𝓝 ((⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ)) ^ 2))) :
    ∀ f : C(Set.Icc a b, ℝ), Tendsto (fun n => L n f) atTop (𝓝 f) := by
  let X : C(Set.Icc a b, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  refine finiteKorovkin (fun _ : Fin 1 => X) ?_ L hp ho (fun _ => hx) ?_
  · exact fun x y h => Subtype.ext (congrFun h 0)
  · simpa only [Fin.sum_univ_one] using hs

theorem circleKorovkin 
    (L : ℕ → C(Periodic.Circle, ℝ) →ₗ[ℝ] C(Periodic.Circle, ℝ))
    (hp : ∀ n, Monotone (L n))
    (ho : Tendsto (fun n => L n 1) atTop (𝓝 1))
    (hc : Tendsto (fun n => L n (cosMode 1)) atTop (𝓝 (cosMode 1)))
    (hs : Tendsto (fun n => L n (sinMode 1)) atTop (𝓝 (sinMode 1))) :
    ∀ f : C(Periodic.Circle, ℝ), Tendsto (fun n => L n f) atTop (𝓝 f) := by
  let φ : Fin 2 → C(Periodic.Circle, ℝ) := ![cosMode 1, sinMode 1]
  refine finiteKorovkin φ ?_ L hp ho ?_ ?_
  · intro x y h
    have hh : fourier (1 : ℤ) x = fourier 1 y := by
      exact Complex.ext (congrFun h 0) (congrFun h 1)
    rw [fourier_one, fourier_one] at hh
    apply AddCircle.injective_toCircle (T := 2 * Real.pi) (by positivity)
    exact Subtype.ext hh
  · intro i
    fin_cases i
    · exact hc
    · exact hs
  · have eq : ∑ i, φ i ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      ext x
      change (fourier 1 x).re ^ 2 + (fourier 1 x).im ^ 2 = 1
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, fourier_one,
        Circle.norm_coe, one_pow]
    rw [eq]
    exact ho

end JointExpansions.AN13.C05_KOROVKIN
