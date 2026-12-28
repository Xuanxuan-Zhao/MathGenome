import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C03_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.FenchelMax
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C03_01
import Mathlib.Tactic.Linarith

namespace FourVolumeAnalysis.AN17

universe u v

theorem qualifiedFenchelDuality : Specs.qualifiedFenchelDuality.{u,v} :=
  ⟨fenchelMaxBanach, fenchelMaxFinite⟩

private theorem singleGap {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (f : X → WithTop ℝ) (hf : Proper f) (hc : IsConvex f)
    (x : X) (ξ : X →L[ℝ] ℝ) (a c : ℝ)
    (hx : f x = a) (hξ : conjugate f ξ = c) :
    0 ≤ a + c - ξ x ∧ (a + c - ξ x = 0 ↔ ξ ∈ subdifferential f x) := by
  have hdom : x ∈ effectiveDomain f := by
    change f x < ⊤
    rw [hx]
    exact WithTop.coe_lt_top a
  have ha : toEReal (f x) = (a : EReal) := by rw [hx]; rfl
  constructor
  · have h : (ξ x : EReal) - toEReal (f x) ≤ conjugate f ξ := by
      rw [conjugate_eq_iSup_sub]
      exact le_iSup (fun z => (ξ z : EReal) - toEReal (f z)) x
    rw [ha, hξ, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    linarith
  · have h := fenchel_equality_iff_subgradient f hf hc x ξ hdom ⟨c, hξ⟩
    rw [ha, hξ, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    exact sub_eq_zero.trans h

theorem fenchelGap : Specs.fenchelGap.{u,v} := by
  intro X Y _ _ _ _ _ _ A f g hf hfc hg hgc x q a b c d ha hb hc hd
  obtain ⟨hF, eF⟩ := singleGap f hf hfc x (-(q.comp A)) a c ha hc
  obtain ⟨hG, eG⟩ := singleGap g hg hgc (A x) q b d hb hd
  have cancel : (-(q.comp A)) x = -q (A x) := rfl
  refine ⟨hF, hG, by linarith, ?_⟩
  rw [← eF, ← eG]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h, k⟩
    linarith

end FourVolumeAnalysis.AN17
