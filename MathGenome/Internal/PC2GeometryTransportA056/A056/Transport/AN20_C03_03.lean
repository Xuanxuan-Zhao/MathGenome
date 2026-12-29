import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_03
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Ring

noncomputable section
open scoped RealInnerProductSpace
namespace A056.Rockafellar
open OTPotential
variable {d : ℕ} {Γ : Set (E d × E d)} {p : E d × E d}

theorem minorant (hp : p ∈ Γ) (x : E d) :
    (⟪p.2, x - p.1⟫ : EReal) ≤ potential Γ p x := by
  let c : Chain Γ p := ⟨0, fun _ => p, rfl, fun _ => hp⟩
  unfold potential
  apply le_iSup_of_le c
  simp [value, c]

theorem normalized (h : InnerCyclicallyMonotone Γ) (hp : p ∈ Γ) :
    potential Γ p p.1 = 0 := by
  refine le_antisymm (iSup_le ?_) (by simpa using minorant hp p.1)
  rintro ⟨n, z, hz, hm⟩
  have H := h n z hm
  have rot (i : Fin n) : finRotate (n+1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  rw [Fin.sum_univ_castSucc, finRotate_last, hz] at H
  simp only [rot] at H
  exact_mod_cast (show value z p.1 ≤ 0 from H)

private theorem value_snoc {n : ℕ} (z : Fin (n+1) → E d × E d)
    (q : E d × E d) (x : E d) :
    value (n := n+1) (Fin.snoc z q) x = value z q.1 + ⟪q.2, x - q.1⟫ := by
  unfold value
  rw [Fin.sum_univ_castSucc]
  simp only [← Fin.castSucc_succ, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

theorem support (q : E d × E d) (hq : q ∈ Γ) (x : E d) :
    potential Γ p q.1 + (⟪q.2, x - q.1⟫ : EReal) ≤ potential Γ p x := by
  rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  apply iSup_le
  rintro ⟨n, z, hz, hm⟩
  let w : Fin (n+2) → E d × E d := Fin.snoc z q
  have hw : w 0 = p := by simpa [w, Fin.snoc_apply_zero] using hz
  have hw' : ∀ i, w i ∈ Γ := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa [w] using hq
    | cast i => simpa [w] using hm i
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  apply le_iSup_of_le (⟨n+1, w, hw, hw'⟩ : Chain Γ p)
  change (value z q.1 : EReal) + _ ≤ (value w x : EReal)
  rw [← EReal.coe_add, show value w x = _ from value_snoc z q x]

private theorem affine_value {n : ℕ} (z : Fin (n+1) → E d × E d)
    (x y : E d) (a b : ℝ) (hab : a + b = 1) :
    value z (a • x + b • y) = a * value z x + b * value z y := by
  unfold value
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
  rw [show b = 1 - a by rw [← hab]; ring]
  ring

theorem convex_epigraph : Convex ℝ (epigraph (potential Γ p)) := by
  intro x hx y hy a b ha hb hab
  change potential Γ p x.1 ≤ (x.2 : EReal) at hx
  change potential Γ p y.1 ≤ (y.2 : EReal) at hy
  change potential Γ p (a • x.1 + b • y.1) ≤ ((a*x.2 + b*y.2 : ℝ) : EReal)
  apply iSup_le
  intro c
  have h₁ : value c.2.val x.1 ≤ x.2 :=
    EReal.coe_le_coe_iff.mp ((le_iSup (fun t : Chain Γ p =>
      (value t.2.val x.1 : EReal)) c).trans hx)
  have h₂ : value c.2.val y.1 ≤ y.2 :=
    EReal.coe_le_coe_iff.mp ((le_iSup (fun t : Chain Γ p =>
      (value t.2.val y.1 : EReal)) c).trans hy)
  apply EReal.coe_le_coe_iff.mpr
  rw [affine_value _ _ _ _ _ hab]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

theorem lsc : LowerSemicontinuous (potential Γ p) := by
  unfold potential
  apply lowerSemicontinuous_iSup
  intro c
  apply Continuous.lowerSemicontinuous
  apply continuous_coe_real_ereal.comp
  unfold value
  exact continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))

theorem construction {d : ℕ} {Γ : Set (E d × E d)} (h : InnerCyclicallyMonotone Γ)
    {p} (hp : p ∈ Γ) :
    ProperConvex (potential Γ p) ∧ LowerSemicontinuous (potential Γ p) ∧
    potential Γ p p.1 = 0 ∧
    (∀ x, (⟪p.2, x - p.1⟫ : EReal) ≤ potential Γ p x) ∧
    ∀ q ∈ Γ, q.2 ∈ subdifferential (potential Γ p) q.1 := by
  have hn := normalized h hp
  have hb (x) : potential Γ p x ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (minorant hp x)
  refine ⟨⟨hb, ⟨p.1, hb _, by rw [hn]; simp⟩, convex_epigraph⟩,
    lsc, hn, minorant hp, ?_⟩
  intro q hq
  refine ⟨⟨hb _, ?_⟩, support q hq⟩
  have H := support (p := p) q hq p.1
  rw [hn, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _)), zero_sub, ← EReal.coe_neg] at H
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) H

theorem cycles_of_subgradients {φ : E d → EReal}
    (h : ∀ q ∈ Γ, q.2 ∈ subdifferential φ q.1) : InnerCyclicallyMonotone Γ := by
  intro n z hz
  let f (i : Fin (n+1)) := (φ (z i).1).toReal
  let r := finRotate (n+1)
  have hf (i) : (f i : EReal) = φ (z i).1 :=
    EReal.coe_toReal (h _ (hz i)).1.2 (h _ (hz i)).1.1
  calc
    _ ≤ ∑ i, (f (r i) - f i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [le_sub_iff_add_le, add_comm, ← EReal.coe_le_coe_iff, EReal.coe_add, hf, hf]
      exact (h _ (hz i)).2 _
    _ = 0 := by rw [Finset.sum_sub_distrib, Equiv.sum_comp r f, sub_self]

theorem characterization {d : ℕ} {Γ : Set (E d × E d)} (hΓ : Γ.Nonempty) :
    InnerCyclicallyMonotone Γ ↔
      ∃ φ : E d → EReal, ProperConvex φ ∧ LowerSemicontinuous φ ∧
        ∀ q ∈ Γ, q.2 ∈ subdifferential φ q.1 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hΓ
    obtain ⟨hc, hl, _, _, hs⟩ := construction h hp
    exact ⟨potential Γ p, hc, hl, hs⟩
  · rintro ⟨φ, _, _, hs⟩
    exact cycles_of_subgradients hs

end A056.Rockafellar
