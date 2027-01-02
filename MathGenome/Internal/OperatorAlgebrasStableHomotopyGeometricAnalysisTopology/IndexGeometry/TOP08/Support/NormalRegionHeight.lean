import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology
namespace IndexGeometry.TOP08.NormalRegionHeight

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x v : E} {C : (E → ℝ) → Prop} {I : Type}

private def Rep (x v : E) (C : (E → ℝ) → Prop) (P : E → Prop) : Prop :=
  ∃ p : E → ℝ, Continuous p ∧ C p ∧
    (∀ y : E, ∀ t : ℝ, p (y + t • v) = p y + t) ∧
    (∀ᶠ y in 𝓝 x, P y ↔ 0 ≤ p y)

private lemma repAll (P : I → E → Prop) (s : Finset I) (hs : s.Nonempty)
    (hm : ∀ {f g}, C f → C g → C (fun y => min (f y) (g y)))
    (h : ∀ i ∈ s, Rep x v C (P i)) :
    Rep x v C (fun y => ∀ i ∈ s, P i y) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (by simp)
  | cons a s ha _ ih =>
    obtain ⟨f,hf,cf,tf,ef⟩ := h a (by simp)
    obtain ⟨g,hg,cg,tg,eg⟩ := ih (fun i hi => h i (by simp [hi]))
    refine ⟨_, hf.min hg, hm cf cg, ?_, ?_⟩
    · intro y t
      simp only [tf, tg, min_add_add_right]
    · filter_upwards [ef,eg] with y hy hz
      simp only [Finset.mem_cons, or_imp, forall_and, forall_eq, le_min_iff, hy, hz]

private lemma repAny (P : I → E → Prop) (s : Finset I) (hs : s.Nonempty)
    (hm : ∀ {f g}, C f → C g → C (fun y => max (f y) (g y)))
    (h : ∀ i ∈ s, Rep x v C (P i)) :
    Rep x v C (fun y => ∃ i ∈ s, P i y) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (by simp)
  | cons a s ha _ ih =>
    obtain ⟨f,hf,cf,tf,ef⟩ := h a (by simp)
    obtain ⟨g,hg,cg,tg,eg⟩ := ih (fun i hi => h i (by simp [hi]))
    refine ⟨_, hf.max hg, hm cf cg, ?_, ?_⟩
    · intro y t
      simp only [tf, tg, max_add_add_right]
    · filter_upwards [ef,eg] with y hy hz
      simp only [Finset.mem_cons, or_and_right, exists_or, exists_eq_left, le_max_iff, hy, hz]

private lemma normalized [FiniteDimensional ℝ E] (l : E →ᵃ[ℝ] ℝ) {w : E}
    (hx : l x = 0) (hw : 0 < l w) (hc : ∀ f : E →ᵃ[ℝ] ℝ, C f) :
    Rep x (w-x) C (fun y => 0 ≤ l y) := by
  let f := (l w)⁻¹ • l
  refine ⟨f, f.continuous_of_finiteDimensional, hc f, ?_, ?_⟩
  · intro y t
    have he : l.linear (w-x) = l w - l x := l.linear_apply_vsub w x
    have ht : l (t • (w-x) + y) = l.linear (t • (w-x)) + l y := l.map_vadd y _
    change (l w)⁻¹ * l (y + t • (w-x)) = (l w)⁻¹ * l y + t
    rw [add_comm y, ht, map_smul, he, hx, sub_zero, smul_eq_mul, mul_add,
      mul_comm t, inv_mul_cancel_left₀ hw.ne', add_comm]
  · exact Eventually.of_forall fun y => (mul_nonneg_iff_of_pos_left (inv_pos.mpr hw)).symm
end

theorem exists_height :
  ∀ {n : ℕ} {J K : Type} (F : Finset J) (G : Finset K),
    let E := Fin (n+1) → ℝ
    ∀ (l : J → K → E →ᵃ[ℝ] ℝ) (Y : Set E) (x : E), x ∈ Y →
    (∀ᶠ y in 𝓝 x, y ∈ Y ↔ ∃ a ∈ F, ∀ b ∈ G, 0 ≤ l a b y) →
    (x ∈ frontier Y → ∃ w : E, ∀ a ∈ F, (∀ b ∈ G, 0 ≤ l a b x) →
      ∀ b ∈ G, 0 < l a b w) →
    ∀ C : (E → ℝ) → Prop, (∀ f : E →ᵃ[ℝ] ℝ, C f) →
    (∀ {f g}, C f → C g → C (fun y => min (f y) (g y))) →
    (∀ {f g}, C f → C g → C (fun y => max (f y) (g y))) →
    ∃ (v : E) (p : E → ℝ), v ≠ 0 ∧ Continuous p ∧ C p ∧
      (∀ y : E, ∀ t : ℝ, p (y + t • v) = p y + t) ∧
      (∀ᶠ y in 𝓝 x, y ∈ Y ↔ 0 ≤ p y) := by
  classical
  intro n J K F G E l Y x hx hY hw C hc hmin hmax
  by_cases hi : x ∈ interior Y
  · let r : E →ₗ[ℝ] ℝ := LinearMap.proj 0
    let f := r.toAffineMap + AffineMap.const ℝ E (1 - x 0)
    have hf := f.continuous_of_finiteDimensional
    have hp : 0 < f x := by
      change 0 < x 0 + (1 - x 0)
      rw [add_sub_cancel]
      exact zero_lt_one
    refine ⟨fun _ => 1, f, ?_, hf, hc f, ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 0 : (1 : ℝ) = 0)
    · intro y t
      change y 0 + t * 1 + (1 - x 0) = y 0 + (1 - x 0) + t
      rw [mul_one, add_right_comm]
    · filter_upwards [mem_interior_iff_mem_nhds.mp hi,
        hf.continuousAt.eventually (lt_mem_nhds hp)] with y hy hfy
      exact iff_of_true hy (le_of_lt hfy)
  have hb : x ∈ frontier Y := ⟨subset_closure hx, hi⟩
  obtain ⟨w,hw'⟩ := hw hb
  let P := fun (a : J) (y : E) => ∀ b ∈ G, 0 ≤ l a b y
  let A := F.filter (fun a => P a x)
  obtain ⟨a₀,ha₀,ha₁⟩ := hY.self_of_nhds.mp hx
  have hA : A.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀,ha₁⟩⟩
  -- A violated inequality remains violated on a neighborhood.
  have stable : ∀ᶠ y in 𝓝 x, ∀ a ∈ F, P a y → P a x := by
    apply (eventually_all_finset F).mpr
    intro a _
    by_cases h : P a x
    · exact Eventually.of_forall fun _ _ => h
    unfold P at h
    push Not at h
    obtain ⟨b,hb',hlt⟩ := h
    filter_upwards [(l a b).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds hlt)] with y hy
    exact fun hpy => False.elim (hy.not_ge (hpy b hb'))
  have site : ∀ a ∈ A, Rep x (w-x) C (P a) := by
    intro a ha
    obtain ⟨haF,hax⟩ := Finset.mem_filter.mp ha
    let B := G.filter (fun b => l a b x = 0)
    have strict : ∀ᶠ y in 𝓝 x, ∀ b ∈ G, l a b x ≠ 0 → 0 ≤ l a b y := by
      apply (eventually_all_finset G).mpr
      intro b hbg
      by_cases he : l a b x = 0
      · exact Eventually.of_forall fun _ hn => False.elim (hn he)
      have hp := lt_of_le_of_ne (hax b hbg) (Ne.symm he)
      filter_upwards [(l a b).continuous_of_finiteDimensional.continuousAt.eventually
        (lt_mem_nhds hp)] with y hy
      exact fun _ => le_of_lt hy
    have hB : B.Nonempty := by
      by_contra hn
      apply hi
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hY,strict] with y hy hs
      exact hy.mpr ⟨a,haF,fun b hbg => hs b hbg fun he =>
        hn ⟨b,Finset.mem_filter.mpr ⟨hbg,he⟩⟩⟩
    have each : ∀ b ∈ B, Rep x (w-x) C (fun y => 0 ≤ l a b y) := by
      intro b hb'
      obtain ⟨hbg,he⟩ := Finset.mem_filter.mp hb'
      exact normalized (l a b) he (hw' a haF hax b hbg) hc
    obtain ⟨p,hp,cp,tp,ep⟩ := repAll (fun b y => 0 ≤ l a b y) B hB hmin each
    refine ⟨p,hp,cp,tp,?_⟩
    filter_upwards [ep,strict] with y hy hs
    refine Iff.trans ?_ hy
    constructor
    · exact fun h b hbb => h b (Finset.mem_filter.mp hbb).1
    · intro h b hbg
      by_cases he : l a b x = 0
      · exact h b (Finset.mem_filter.mpr ⟨hbg,he⟩)
      · exact hs b hbg he
  obtain ⟨p,hp,cp,tp,ep⟩ := repAny P A hA hmax site
  refine ⟨w-x,p,?_,hp,cp,tp,?_⟩
  · intro hz
    have h := tp x 1
    simp [hz] at h
  · filter_upwards [hY,ep,stable] with y hy he hs
    rw [hy, ← he]
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,hs a ha h⟩,h⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨a,(Finset.mem_filter.mp ha).1,h⟩

end IndexGeometry.TOP08.NormalRegionHeight
