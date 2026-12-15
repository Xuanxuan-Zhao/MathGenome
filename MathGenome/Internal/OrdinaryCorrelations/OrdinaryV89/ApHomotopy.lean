import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApHomotopy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPrimitive

open Set Metric MeasureTheory
open scoped unitInterval Interval BigOperators

namespace OrdinaryV89.ApHomotopy

open ApHomotopySpec (DiskPiece Subdivision PiecewiseC1On onReal)

noncomputable def integral : ApHomotopySpec.integralType := ApHomotopySpec.integral

private theorem Subdivision.ordered {P : ℝ → ℝ → ℂ → Prop} {a b : ℝ} {v : ℂ}
    (h : Subdivision P a b v) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | cons h _ _ ih => exact h.trans ih

private theorem Subdivision.append {P : ℝ → ℝ → ℂ → Prop} {a b c : ℝ} {v w : ℂ}
    (h : Subdivision P a b v) (k : Subdivision P b c w) : Subdivision P a c (v + w) := by
  induction h with
  | refl => simpa using k
  | cons hab he _ ih =>
    rw [add_assoc]
    exact .cons hab he (ih k)

private theorem Subdivision.of_nodes {P : ℝ → ℝ → ℂ → Prop} (t : ℕ → ℝ)
    (ht : Monotone t) (v : ℕ → ℂ) (hv : ∀ i, P (t i) (t (i + 1)) (v i)) (n : ℕ) :
    Subdivision P (t 0) (t n) (∑ i ∈ Finset.range n, v i) := by
  induction n with
  | zero => simpa using Subdivision.refl (piece := P) (t 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    apply Subdivision.append ih
    simpa using Subdivision.cons (ht (Nat.le_succ n)) (hv n)
      (Subdivision.refl (piece := P) (t (n + 1)))

private theorem DiskPiece.split {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b c : ℝ} {v : ℂ}
    (h : DiskPiece U f γ a c v) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ x y, DiskPiece U f γ a b x ∧ DiskPiece U f γ b c y ∧ v = x + y := by
  obtain ⟨z, r, F, hU, hγ, hF, rfl⟩ := h
  exact ⟨_, _, ⟨z, r, F, hU, fun t ht ↦ hγ t ⟨ht.1, ht.2.trans hbc⟩, hF, rfl⟩,
    ⟨z, r, F, hU, fun t ht ↦ hγ t ⟨hab.trans ht.1, ht.2⟩, hF, rfl⟩, by abel⟩

private theorem Subdivision.split {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b c : ℝ} {v : ℂ}
    (h : Subdivision (DiskPiece U f γ) a c v) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ x y, Subdivision (DiskPiece U f γ) a b x ∧ Subdivision (DiskPiece U f γ) b c y ∧
      v = x + y := by
  induction h with
  | refl a =>
    obtain rfl := hab.antisymm hbc
    exact ⟨0, 0, .refl _, .refl _, by simp⟩
  | @cons a d c v w had hp hs ih =>
    by_cases hbd : b ≤ d
    · obtain ⟨x, y, hx, hy, hxy⟩ := DiskPiece.split hp hab hbd
      exact ⟨x + 0, y + w, .cons hab hx (.refl b), .cons hbd hy hs, by rw [hxy]; abel⟩
    · obtain ⟨x, y, hx, hy, hxy⟩ := ih (le_of_not_ge hbd) hbc
      exact ⟨v + x, y, .cons had hp hx, hy, by rw [hxy, add_assoc]⟩

private theorem primitive_increment_eq {f F G : ℂ → ℂ} {s t : Set ℂ}
    (hs : IsOpen s) (ht : IsOpen t) (hsc : Convex ℝ s) (htc : Convex ℝ t)
    (hF : ∀ z ∈ s, HasDerivAt F (f z) z) (hG : ∀ z ∈ t, HasDerivAt G (f z) z)
    {x y : ℂ} (hx : x ∈ s ∩ t) (hy : y ∈ s ∩ t) : F y - F x = G y - G x := by
  have h := (hs.inter ht).exists_eq_add_of_deriv_eq
    (hsc.inter htc).isPreconnected
    (fun z (hz : z ∈ s ∩ t) ↦ (hF z hz.1).differentiableAt.differentiableWithinAt)
    (fun z (hz : z ∈ s ∩ t) ↦ (hG z hz.2).differentiableAt.differentiableWithinAt)
    (fun z (hz : z ∈ s ∩ t) ↦ (hF z hz.1).deriv.trans (hG z hz.2).deriv.symm)
  obtain ⟨k, hk⟩ := h
  rw [hk hx, hk hy]
  exact add_sub_add_right_eq_sub _ _ _

private theorem Subdivision.in_disk {U : Set ℂ} {f F : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    {v : ℂ} {z : ℂ} {r : ℝ} (h : Subdivision (DiskPiece U f γ) a b v)
    (hF : ∀ w ∈ ball z r, HasDerivAt F (f w) w) (hγ : MapsTo γ (Icc a b) (ball z r)) :
    v = F (γ b) - F (γ a) := by
  induction h with
  | refl => simp
  | @cons a d b u w had hp hs ih =>
    have hdb := Subdivision.ordered hs
    obtain ⟨z', r', G, _, hGγ, hG, rfl⟩ := hp
    have hinc := primitive_increment_eq isOpen_ball isOpen_ball (convex_ball z r)
      (convex_ball z' r') hF hG
      ⟨hγ ⟨le_rfl, had.trans hdb⟩, hGγ a ⟨le_rfl, had⟩⟩
      ⟨hγ ⟨had, hdb⟩, hGγ d ⟨had, le_rfl⟩⟩
    rw [← hinc, ih (hγ.mono (Icc_subset_Icc_left had) Subset.rfl)]
    abel

private theorem Subdivision.zero_of_eq {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} {v : ℂ} (h : Subdivision (DiskPiece U f γ) a b v) (hab : a = b) :
    v = 0 := by
  induction h with
  | refl => rfl
  | @cons a d b u v had hp hs ih =>
    have hdb := Subdivision.ordered hs
    have he : d = b := hdb.antisymm (hab ▸ had)
    subst b
    subst d
    obtain ⟨_, _, F, _, _, _, rfl⟩ := hp
    simp [ih rfl]

private theorem Subdivision.unique_value {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} {v w : ℂ}
    (h : Subdivision (DiskPiece U f γ) a b v) (k : Subdivision (DiskPiece U f γ) a b w) :
    v = w := by
  induction h generalizing w with
  | refl a =>
    exact (Subdivision.zero_of_eq k rfl).symm
  | @cons a d b u v had hp hs ih =>
    obtain ⟨x, y, hx, hy, rfl⟩ := Subdivision.split k had (Subdivision.ordered hs)
    obtain ⟨z, r, F, _, hγ, hF, rfl⟩ := hp
    rw [Subdivision.in_disk hx hF hγ, ih hy]

theorem integral_eq_of_subdivision : ApHomotopySpec.integral_eq_of_subdivision := by
  intro U f γ a b v h
  unfold ApHomotopySpec.integral
  simp only [ite_eq_left (Subdivision.ordered h)]
  have hex : ∃ w, Subdivision (DiskPiece U f γ) a b w := ⟨v, h⟩
  rw [dite_eq_left hex]
  exact Subdivision.unique_value (Classical.choose_spec hex) h

private theorem integral_self (U : Set ℂ) (f : ℂ → ℂ) (γ : ℝ → ℂ) (a : ℝ) :
    integral U f γ a a = 0 :=
  integral_eq_of_subdivision (.refl a)

theorem integral_reverse : ApHomotopySpec.integral_reverse := by
  intro U f γ a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [ApHomotopySpec.integral, h.le, h.not_ge]
  · simp [show ApHomotopySpec.integral U f γ a a = 0 from integral_self _ _ _ _]
  · simp [ApHomotopySpec.integral, h.le, h.not_ge]

private abbrev DiskIn (U : Set ℂ) := {p : ℂ × ℝ // ball p.1 p.2 ⊆ U}

private theorem disk_cover {X : Type*} (U : Set ℂ) (hU : IsOpen U) (g : X → ℂ)
    (hg : ∀ x, g x ∈ U) : univ ⊆ ⋃ p : DiskIn U, g ⁻¹' ball p.val.1 p.val.2 := by
  intro x _
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU _ (hg x)
  exact mem_iUnion.mpr ⟨⟨(g x, r), hsub⟩, mem_ball_self hr⟩

theorem existsSubdivision : ApHomotopySpec.existsSubdivision := by
  intro U f γ a b hU hf hab hγ hmaps
  let g : Icc a b → ℂ := γ ∘ Subtype.val
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hγ
  let cover (p : DiskIn U) : Set (Icc a b) := g ⁻¹' ball p.val.1 p.val.2
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab
      (c := cover) (fun _ ↦ isOpen_ball.preimage hg) (disk_cover U hU g fun x ↦ hmaps x.2)
  have hpiece (i : ℕ) : ∃ v, DiskPiece U f γ (t i) (t (i + 1)) v := by
    obtain ⟨p, hp⟩ := hcell i
    obtain ⟨F, hF⟩ := ApPrimitive.primitiveOnBall hU hf p.property
    refine ⟨_, p.val.1, p.val.2, F, p.property, ?_, hF, rfl⟩
    intro x hx
    have hx' : x ∈ Icc a b := ⟨(t i).2.1.trans hx.1, hx.2.trans (t (i + 1)).2.2⟩
    exact hp (show (⟨x, hx'⟩ : Icc a b) ∈ Icc (t i) (t (i + 1)) from hx)
  choose v hv using hpiece
  have hchain := Subdivision.of_nodes (fun i ↦ (t i : ℝ)) hmono v hv n
  rw [ht0, hn n le_rfl] at hchain
  exact ⟨_, hchain⟩

theorem integral_add : ApHomotopySpec.integral_add := by
  intro U f γ a b c hU hf hab hbc hγ hmaps
  have h₁ : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have h₂ : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  obtain ⟨v, hv⟩ := existsSubdivision hU hf hab (hγ.mono h₁) (hmaps.mono h₁ Subset.rfl)
  obtain ⟨w, hw⟩ := existsSubdivision hU hf hbc (hγ.mono h₂) (hmaps.mono h₂ Subset.rfl)
  rw [integral_eq_of_subdivision hv, integral_eq_of_subdivision hw,
    integral_eq_of_subdivision (Subdivision.append hv hw)]

private theorem smooth_integrable {a b : ℝ} {f : ℂ → ℂ} {γ : ℝ → ℂ}
    (hab : a ≤ b) (hf : ContinuousOn (f ∘ γ) (Icc a b)) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  have hcont := hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  apply ((hf.mul hcont).intervalIntegrable_of_Icc (μ := volume) hab).congr_ae
  rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change f (γ x) * derivWithin γ (Icc a b) x = f (γ x) * deriv γ x
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

private theorem DiskPiece.eq_integral {U : Set ℂ} {a b : ℝ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {v : ℂ}
    (h : DiskPiece U f γ a b v) (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hf : ContinuousOn (f ∘ γ) (Icc a b)) :
    v = ∫ t in a..b, f (γ t) * deriv γ t := by
  obtain ⟨z, r, F, _, hmap, hF, rfl⟩ := h
  symm
  have hFc : ContinuousOn F (ball z r) := fun w hw ↦ (hF w hw).continuousAt.continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hFc.comp hγ.continuousOn hmap) _ (smooth_integrable hab hf hγ)
  intro t ht
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hdiff := (hγ t ht').differentiableWithinAt one_ne_zero
    |>.differentiableAt (Icc_mem_nhds ht.1 ht.2)
  simpa only [smul_eq_mul, mul_comm] using (hF _ (hmap t ht')).scomp t hdiff.hasDerivAt

private theorem Subdivision.eq_integral {U : Set ℂ} {a b : ℝ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {v : ℂ}
    (h : Subdivision (DiskPiece U f γ) a b v) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hf : ContinuousOn (f ∘ γ) (Icc a b)) :
    v = ∫ t in a..b, f (γ t) * deriv γ t := by
  induction h with
  | refl => simp
  | @cons a b c v w hab hv hw ih =>
    have hbc := Subdivision.ordered hw
    have hl : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
    have hr : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
    rw [DiskPiece.eq_integral hv hab (hγ.mono hl) (hf.mono hl), ih (hγ.mono hr) (hf.mono hr)]
    exact intervalIntegral.integral_add_adjacent_intervals
      (smooth_integrable hab (hf.mono hl) (hγ.mono hl))
      (smooth_integrable hbc (hf.mono hr) (hγ.mono hr))

private theorem smooth_subdivision_agrees {U : Set ℂ} {a b : ℝ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {v : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (h : Subdivision (fun s t v ↦ ContDiffOn ℝ 1 γ (Icc s t) ∧ v = 0) a b v)
    (hγ : ContinuousOn γ (Icc a b)) (hmap : MapsTo γ (Icc a b) U) :
    IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b ∧
    integral U f γ a b = ∫ t in a..b, f (γ t) * deriv γ t := by
  induction h with
  | refl a => simp [integral_self, IntervalIntegrable.refl]
  | @cons a b c v w hab hv hw ih =>
    have hbc := Subdivision.ordered hw
    have hl : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
    have hr : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
    have hfc := hf.continuousOn.comp (hγ.mono hl) (hmap.mono hl Subset.rfl)
    have hli := smooth_integrable hab hfc hv.1
    obtain ⟨hri, hre⟩ := ih (hγ.mono hr) (hmap.mono hr Subset.rfl)
    obtain ⟨j, hj⟩ := existsSubdivision hU hf hab (hγ.mono hl) (hmap.mono hl Subset.rfl)
    refine ⟨hli.trans hri, ?_⟩
    change ApHomotopySpec.integral U f γ a c = _
    rw [← integral_add hU hf hab hbc hγ hmap,
      integral_eq_of_subdivision hj, Subdivision.eq_integral hj hv.1 hfc]
    change _ + integral U f γ b c = _
    rw [hre, intervalIntegral.integral_add_adjacent_intervals hli hri]

theorem integral_eq_intervalIntegral : ApHomotopySpec.integral_eq_intervalIntegral := by
  intro U f γ a b hU hf hγ hmaps h
  exact (smooth_subdivision_agrees hU hf h hγ hmaps).2

private theorem Subdivision.map_mono {P Q : ℝ → ℝ → ℂ → Prop} {a b : ℝ} {v : ℂ}
    (h : Subdivision P a b v) (φ : ℝ → ℝ) (hm : Monotone φ)
    (hp : ∀ s t w, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → P s t w → Q (φ s) (φ t) w) :
    Subdivision Q (φ a) (φ b) v := by
  induction h with
  | refl => exact .refl _
  | @cons a b c v w hab hv hw ih =>
    have hbc := Subdivision.ordered hw
    exact .cons (hm hab) (hp a b v ⟨le_rfl, hab.trans hbc⟩ ⟨hab, hbc⟩ hab hv)
      (ih fun s t w hs ht ↦ hp s t w ⟨hab.trans hs.1, hs.2⟩ ⟨hab.trans ht.1, ht.2⟩)

private theorem Subdivision.map_anti {P Q : ℝ → ℝ → ℂ → Prop} {a b : ℝ} {v : ℂ}
    (h : Subdivision P a b v) (φ : ℝ → ℝ) (hm : Antitone φ)
    (hp : ∀ s t w, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → P s t w → Q (φ t) (φ s) (-w)) :
    Subdivision Q (φ b) (φ a) (-v) := by
  induction h with
  | refl => simpa using Subdivision.refl (piece := Q) _
  | @cons a b c v w hab hv hw ih =>
    have hbc := Subdivision.ordered hw
    have ht : Subdivision Q (φ b) (φ a) (-v) := by
      simpa using Subdivision.cons (hm hab)
        (hp a b v ⟨le_rfl, hab.trans hbc⟩ ⟨hab, hbc⟩ hab hv) (.refl _)
    have hs := Subdivision.append
      (ih fun s t w hs ht ↦ hp s t w ⟨hab.trans hs.1, hs.2⟩ ⟨hab.trans ht.1, ht.2⟩) ht
    rwa [← neg_add_rev] at hs

private theorem integral_reparam_ordered {U : Set ℂ} {f : ℂ → ℂ} {γ η : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hab : a ≤ b)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hmono : Monotone φ ∨ Antitone φ)
    (hγ : ContinuousOn γ (uIcc (φ a) (φ b))) (hmap : MapsTo γ (uIcc (φ a) (φ b)) U)
    (heq : EqOn η (γ ∘ φ) (Icc a b)) :
    integral U f η a b = integral U f γ (φ a) (φ b) := by
  have hφmap : MapsTo φ (Icc a b) (uIcc (φ a) (φ b)) := by
    intro t ht
    rcases hmono with hm | hm
    · rw [uIcc_of_le (hm hab)]
      exact ⟨hm ht.1, hm ht.2⟩
    · rw [uIcc_of_ge (hm hab)]
      exact ⟨hm ht.2, hm ht.1⟩
  obtain ⟨v, hv⟩ := existsSubdivision hU hf hab
    ((hγ.comp hφ.continuousOn hφmap).congr heq)
    (fun x hx ↦ by rw [heq hx]; exact hmap (hφmap hx))
  have hpiece (s t : ℝ) (w : ℂ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
      (hp : DiskPiece U f η s t w) :
      ∃ z r F, ball z r ⊆ U ∧ MapsTo γ (uIcc (φ s) (φ t)) (ball z r) ∧
        (∀ x ∈ ball z r, HasDerivAt F (f x) x) ∧ w = F (γ (φ t)) - F (γ (φ s)) := by
    obtain ⟨z, r, F, hz, hg, hF, rfl⟩ := hp
    refine ⟨z, r, F, hz, ?_, hF, by simp only [heq hs, heq ht, Function.comp_apply]⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := intermediate_value_uIcc hφ.continuousOn hx
    rw [uIcc_of_le hst] at hy
    have hyab := Icc_subset_Icc hs.1 ht.2 hy
    have h := hg y hy
    rwa [heq hyab] at h
  change ApHomotopySpec.integral U f η a b = _
  rw [integral_eq_of_subdivision hv]
  rcases hmono with hm | hm
  · have hh := Subdivision.map_mono hv φ hm (Q := DiskPiece U f γ) (fun s t w hs ht hst hp ↦ by
      obtain ⟨z, r, F, hz, hg, hF, hw⟩ := hpiece s t w hs ht hst hp
      rw [uIcc_of_le (hm hst)] at hg
      exact ⟨z, r, F, hz, fun x hx ↦ hg hx, hF, hw⟩)
    exact (integral_eq_of_subdivision hh).symm
  · have hh := Subdivision.map_anti hv φ hm (Q := DiskPiece U f γ) (fun s t w hs ht hst hp ↦ by
      obtain ⟨z, r, F, hz, hg, hF, hw⟩ := hpiece s t w hs ht hst hp
      rw [uIcc_of_ge (hm hst)] at hg
      exact ⟨z, r, F, hz, fun x hx ↦ hg hx, hF, by rw [hw, neg_sub]⟩)
    change v = ApHomotopySpec.integral U f γ (φ a) (φ b)
    rw [integral_reverse U f γ (φ b) (φ a), integral_eq_of_subdivision hh, neg_neg]

theorem integral_affine : ApHomotopySpec.integral_affine := by
  intro U f γ η a b p q hU hf hγ hmaps heq
  let φ (x : ℝ) := p * x + q
  have hc : Continuous φ := by fun_prop
  have hm : Monotone φ ∨ Antitone φ := by
    rcases le_total 0 p with hp | hp
    · exact Or.inl (fun _ _ h ↦ add_le_add (mul_le_mul_of_nonneg_left h hp) le_rfl)
    · exact Or.inr (fun _ _ h ↦ add_le_add (mul_le_mul_of_nonpos_left h hp) le_rfl)
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at heq
    exact integral_reparam_ordered hU hf hab φ hc hm hγ hmaps heq
  · rw [uIcc_comm] at hγ hmaps
    rw [uIcc_of_ge hba] at heq
    have h := integral_reparam_ordered hU hf hba φ hc hm hγ hmaps heq
    change ApHomotopySpec.integral U f η a b = ApHomotopySpec.integral U f γ (φ a) (φ b)
    rw [integral_reverse U f η b a, integral_reverse U f γ (φ b) (φ a)]
    exact congrArg Neg.neg h

private noncomputable def chord (U : Set ℂ) (f : ℂ → ℂ) (x y : ℂ) : ℂ :=
  integral U f (AffineMap.lineMap x y) 0 1

private theorem chord_eq_increment {U : Set ℂ} {f F : ℂ → ℂ} {z x y : ℂ} {r : ℝ}
    (hU : ball z r ⊆ U) (hF : ∀ w ∈ ball z r, HasDerivAt F (f w) w)
    (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    chord U f x y = F y - F x := by
  have hp : DiskPiece U f (AffineMap.lineMap x y) 0 1 (F y - F x) :=
    ⟨z, r, F, hU, fun t ht ↦ (convex_ball z r).lineMap_mem hx hy ht, hF, by simp⟩
  exact integral_eq_of_subdivision (by simpa using Subdivision.cons zero_le_one hp (.refl 1))

private theorem grid_row_step (A B V : ℕ → ℂ) (n : ℕ)
    (hcell : ∀ j < n, A j + V (j + 1) = V j + B j) :
    (∑ j ∈ Finset.range n, A j) + V n = V 0 + ∑ j ∈ Finset.range n, B j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun j hj ↦ hcell j (Nat.lt_succ_of_lt hj))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, hcell n (Nat.lt_succ_self n),
      ← add_assoc, ih', add_assoc]

theorem closed_homotopy : ApHomotopySpec.closed_homotopy := by
  intro U f hU hf H hH hside
  let cover (p : DiskIn U) : Set (I × I) := H ⁻¹' ball p.val.1 p.val.2
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (c := cover) (fun _ ↦ isOpen_ball.preimage H.continuous) (disk_cover U hU H hH)
  let x (i j : ℕ) : ℂ := H (t i, t j)
  let row (i : ℕ) : ℂ := ∑ j ∈ Finset.range n, chord U f (x i j) (x i (j + 1))
  have ht₁ := hn n le_rfl
  have hleft (i : ℕ) : t i ∈ Icc (t i) (t (i + 1)) := ⟨le_rfl, hmono (Nat.le_succ i)⟩
  have hright (i : ℕ) : t (i + 1) ∈ Icc (t i) (t (i + 1)) := ⟨hmono (Nat.le_succ i), le_rfl⟩
  have hrow (i : ℕ) : integral U f (onReal (fun u ↦ H (t i, u))) 0 1 = row i := by
    let γ := onReal (fun u ↦ H (t i, u))
    have hp (j : ℕ) :
        DiskPiece U f γ (t j) (t (j + 1)) (chord U f (x i j) (x i (j + 1))) := by
      obtain ⟨p, hp⟩ := hcell i j
      obtain ⟨F, hF⟩ := ApPrimitive.primitiveOnBall hU hf p.property
      refine ⟨p.val.1, p.val.2, F, p.property, ?_, hF, ?_⟩
      · intro y hy
        have hyI : y ∈ I := ⟨(t j).2.1.trans hy.1, hy.2.trans (t (j + 1)).2.2⟩
        change H (t i, projIcc 0 1 zero_le_one y) ∈ _
        rw [projIcc_of_mem _ hyI]
        exact hp ⟨hleft i, show (⟨y, hyI⟩ : I) ∈ Icc (t j) (t (j + 1)) from hy⟩
      · simpa only [γ, onReal, projIcc_val] using
          chord_eq_increment p.property hF (hp ⟨hleft i, hleft j⟩) (hp ⟨hleft i, hright j⟩)
    have hs := Subdivision.of_nodes (fun j ↦ (t j : ℝ)) hmono _ hp n
    rw [ht0, ht₁] at hs
    exact integral_eq_of_subdivision hs
  have hstep (i : ℕ) : row i = row (i + 1) := by
    let V (j : ℕ) := chord U f (x i j) (x (i + 1) j)
    have hc (j : ℕ) (_ : j < n) :
        chord U f (x i j) (x i (j + 1)) + V (j + 1) =
        V j + chord U f (x (i + 1) j) (x (i + 1) (j + 1)) := by
      obtain ⟨p, hp⟩ := hcell i j
      obtain ⟨F, hF⟩ := ApPrimitive.primitiveOnBall hU hf p.property
      have h00 : x i j ∈ ball p.val.1 p.val.2 := hp ⟨hleft i, hleft j⟩
      have h01 : x i (j + 1) ∈ ball p.val.1 p.val.2 := hp ⟨hleft i, hright j⟩
      have h10 : x (i + 1) j ∈ ball p.val.1 p.val.2 := hp ⟨hright i, hleft j⟩
      have h11 : x (i + 1) (j + 1) ∈ ball p.val.1 p.val.2 := hp ⟨hright i, hright j⟩
      dsimp [V]
      rw [chord_eq_increment p.property hF h00 h01, chord_eq_increment p.property hF h01 h11,
        chord_eq_increment p.property hF h00 h10, chord_eq_increment p.property hF h10 h11]
      abel
    have htel := grid_row_step _ _ V n hc
    have hs : V 0 = V n := by simp [V, x, ht0, ht₁, hside]
    rw [← hs, add_comm (V 0)] at htel
    exact add_right_cancel htel
  have hrows (j : ℕ) : row 0 = row j := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (hstep j)
  change integral U f (onReal (fun u ↦ H (0, u))) 0 1 =
    integral U f (onReal (fun u ↦ H (1, u))) 0 1
  simpa only [ht0, ht₁] using
    (calc
      integral U f (onReal (fun u ↦ H (t 0, u))) 0 1 = row 0 := hrow 0
      _ = row n := hrows n
      _ = integral U f (onReal (fun u ↦ H (t n, u))) 0 1 := (hrow n).symm)

private theorem path_extend_maps {U : Set ℂ} {x y : ℂ} (γ : Path x y) (hγ : range γ ⊆ U) :
    MapsTo γ.extend (Icc (0 : ℝ) 1) U := by
  intro t _
  apply hγ
  rw [← γ.extend_range]
  exact mem_range_self t

theorem pathIntegral_trans : ApHomotopySpec.pathIntegral_trans := by
  intro U f x y z γ η hU hf hγ hη
  have hmap : range (γ.trans η) ⊆ U := by
    rw [Path.trans_range, union_subset_iff]
    exact ⟨hγ, hη⟩
  have hfirst :
      ApHomotopySpec.integral U f (γ.trans η).extend 0 (1/2) =
        ApHomotopySpec.integral U f γ.extend 0 1 := by
    have h := integral_affine (a := 0) (b := 1/2) (p := 2) (q := 0)
      (γ := γ.extend) (η := (γ.trans η).extend) hU hf
    norm_num at h
    exact h γ.continuous_extend.continuousOn (path_extend_maps γ hγ)
      (fun _ _ ht ↦ γ.extend_trans_of_le_half η ht)
  have hlast :
      ApHomotopySpec.integral U f (γ.trans η).extend (1/2) 1 =
        ApHomotopySpec.integral U f η.extend 0 1 := by
    have h := integral_affine (a := 1/2) (b := 1) (p := 2) (q := -1)
      (γ := η.extend) (η := (γ.trans η).extend) hU hf
    norm_num at h
    refine h η.continuous_extend.continuousOn (path_extend_maps η hη) ?_
    intro t ht _
    simpa only [sub_eq_add_neg] using γ.extend_trans_of_half_le η ht
  rw [← integral_add hU hf (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)
    (γ.trans η).continuous_extend.continuousOn (path_extend_maps _ hmap), hfirst, hlast]

theorem pathIntegral_symm : ApHomotopySpec.pathIntegral_symm := by
  intro U f x y γ hU hf hγ
  have h := integral_affine (a := 0) (b := 1) (p := -1) (q := 1)
    (γ := γ.extend) (η := γ.symm.extend) hU hf
  norm_num at h
  have he := h γ.continuous_extend.continuousOn (path_extend_maps γ hγ) (fun t _ _ ↦ by
    rw [sub_eq_add_neg, add_comm])
  simpa only [← Path.extend_symm_apply] using he.trans (integral_reverse U f γ.extend 0 1)

theorem pathIntegral_eq_curveIntegral : ApHomotopySpec.pathIntegral_eq_curveIntegral := by
  intro U f x y γ hU hf hγ hC1
  rw [integral_eq_intervalIntegral hU hf γ.continuous_extend.continuousOn
    (path_extend_maps γ hγ) hC1, curveIntegral_eq_intervalIntegral_deriv]
  congr 1
  funext t
  simp [mul_comm]

end OrdinaryV89.ApHomotopy
