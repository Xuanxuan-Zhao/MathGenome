import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Inverse
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Energy

import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Graph
/-! R057-P2-01-059. The zero-shift resolvent on the complex Sobolev space. -/
open MeasureTheory P201 P201Specs.Dirichlet P201.Elliptic
open scoped ENNReal Matrix.Norms.Elementwise ComplexConjugate
namespace NotesR057.P201.U059
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

private theorem inverse_properties {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (a : DenseForm ℂ H) (j : V →L[ℂ] H) (b : V →L[ℂ] V →L⋆[ℂ] ℂ)
    (hs : ∀ u v, conj (b u v) = b v u)
    (hp : ∀ u, 0 ≤ (b u u).re)
    (hr : NonsymmetricExpected.ResolventAt a j b 0) :
    ∃ T : H →L[ℂ] V,
      (∀ f u, (∀ v, b u v = inner ℂ (j v) f) ↔ u = T f) ∧
      let S := j.comp T
      let l := a.associatedOperator
      (∀ x f, (x, f) ∈ l.graph ↔ S f = x) ∧
      Function.Injective S ∧ DenseRange S ∧ S.adjoint = S ∧
      (∀ f, 0 ≤ (inner ℂ f (S f)).re) ∧
      (IsCompactOperator j → IsCompactOperator S) ∧
      (∀ x f, (x, f) ∈ l.adjoint.graph ↔ S.adjoint f = x) ∧
      l = l.adjoint ∧ (l.domain : Set H) = Set.range S ∧
      Dense (l.domain : Set H) ∧
      (∀ x : l.domain, 0 ≤ (inner ℂ (x : H) (l x)).re) := by
  obtain ⟨T, ht, hu, hinj, hd, hdL, _, hdom, hg, hag, hcomp⟩ := hr
  simp only [RCLike.ofReal_zero, zero_mul, add_zero, zero_smul, sub_zero,
    paperInner] at ht hu hg hag
  let S := (j).comp T
  have htest (f g : H) : b (T f) (T g) = inner ℂ (S g) f := ht f (T g)
  have hadj : S.adjoint = S := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [S.adjoint_inner_right, ← inner_conj_symm g (S f), ← htest, ← htest]
    exact (hs (T g) (T f)).symm
  have hpos (f : H) : 0 ≤ (inner ℂ (S f) f).re := by
    rw [← htest]
    exact hp (T f)
  refine ⟨T, ?_, hg, hinj, hd, hadj, ?_, hcomp, hag, ?_,
    Set.ext hdom, hdL, ?_⟩
  · intro f u
    exact ⟨hu f u, fun h => h.symm ▸ ht f⟩
  · intro f
    exact (hpos f).trans_eq (inner_re_symm (𝕜 := ℂ) (S f) f)
  · change ∀ x f, (x, f) ∈ (a.associatedOperator).adjoint.graph ↔ S.adjoint f = x at hag
    rw [hadj] at hag
    apply le_antisymm
    · apply LinearPMap.le_of_le_graph
      rintro ⟨x, f⟩ h
      exact (hag x f).mpr ((hg x f).mp h)
    · apply LinearPMap.le_of_le_graph
      rintro ⟨x, f⟩ h
      exact (hg x f).mpr ((hag x f).mp h)
  · intro x
    have hx : S (a.associatedOperator x) = (x : H) := (hg _ _).mp ((a.associatedOperator).mem_graph x)
    simpa only [hx] using hpos (a.associatedOperator x)

theorem inverse_conditional
    (components : Specs.NotesR057.P201.U059.variational_components) :
    Specs.NotesR057.P201.U059.inverse := by
  intro m Ω hΩ A hA κ hk he hs a ha
  obtain ⟨hi, _, hcompact, _⟩ := Nonsymmetric.sobolev_bridge m Ω hΩ ℂ
  obtain ⟨C, _, _, hc⟩ := B_coercive Ω (Dirichlet.lipschitz_isBounded Ω hΩ)
  obtain ⟨hp, hbound⟩ := hc A hA κ hk he
  obtain ⟨b, hb⟩ := B_bounded Ω A hA
  let e : Vℂ Ω ≃ₗ[ℂ] a.domain :=
    (LinearEquiv.ofInjective (Jℂ Ω).toLinearMap hi).trans
      (LinearEquiv.ofEq _ _ ha.1.symm)
  have hform (u v : Vℂ Ω) : b u v = a.form (e u) (e v) :=
    (hb u v).trans (ha.2 u v (e u).property (e v).property).symm
  have hr : NonsymmetricExpected.ResolventAt (V := Vℂ Ω) (H := Hℂ Ω) (𝕜 := ℂ) a (Jℂ Ω) b 0 := by
    refine Nonsymmetric.abstract_resolvent (V := Vℂ Ω) (H := Hℂ Ω) (𝕜 := ℂ) a e (Jℂ Ω) (fun _ => rfl)
      b hform 0 (κ / C ^ 2) hp ?_
    intro v
    simp only [RCLike.ofReal_zero, zero_mul, add_zero, hb]
    exact hbound v
  obtain ⟨T, ht, hg, hinj, hd, hadj, hpos, hcomp, hag, hl, hdom, hdL, hposL⟩ :=
    inverse_properties (V := Vℂ Ω) (H := Hℂ Ω) a (Jℂ Ω) b
      (fun u v => by rw [hb, hb]; exact B_hermitian Ω A hA hs u v)
      (fun u => by rw [hb]; exact (mul_nonneg hp.le (sq_nonneg _)).trans (hbound u)) hr
  simp only [hb] at ht
  refine ⟨T, ht, ?_, hg, hinj, hd, hadj, hpos, hcomp, hcomp hcompact, hag, hl,
    hdom, hdL, hposL⟩
  · obtain ⟨R, _, hR, _⟩ := DirichletResolvent.inverse m Ω hΩ A hA κ hk he hs
    refine ⟨R, hR, ?_⟩
    intro f
    obtain ⟨hr, hi'⟩ := (components Ω A hA (T f) f).mp ((ht f (T f)).mpr rfl)
    exact (reconstructV Ω (T f)).trans
      (congrArg₂ (pairV Ω) ((hR _ _).mp hr) ((hR _ _).mp hi'))

end NotesR057.P201.U059

theorem _root_.«NotesR057».«P201».«U059».«inverse» : _root_.«Specs».«NotesR057».«P201».«U059».«inverse» :=
  @_root_.«NotesR057».«P201».«U059».«inverse_conditional» (@_root_.«NotesR057».«P201».«U059».«variational_components»)
