import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Energy
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletResolvent

/-! R057-P2-01-059. Transport the energy to its dense domain and identify
the graph by testing the two real equations. -/
open MeasureTheory P201 P201Specs.Dirichlet P201.Elliptic P201.DirichletResolvent
open scoped ENNReal Matrix.Norms.Elementwise
namespace NotesR057.P201.U059
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1))

private theorem exists_embedded {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (j : E →L[ℂ] F) (hi : Function.Injective j) (hd : DenseRange j)
    (b : E → E → ℂ) (hb : ∃ T : E →L[ℂ] E →L⋆[ℂ] ℂ, ∀ u v, T u v = b u v) :
    ∃ a : DenseForm ℂ F, a.domain = j.range ∧
      ∀ (u v : E) (hu : j u ∈ a.domain) (hv : j v ∈ a.domain),
        a.form ⟨j u, hu⟩ ⟨j v, hv⟩ = b u v := by
  obtain ⟨T, ht⟩ := hb
  refine ⟨NonsymmetricExpected.embeddedForm j hi hd T, rfl, ?_⟩
  intro u v hu hv
  let e := LinearEquiv.ofInjective j.toLinearMap hi
  change T (e.symm (e u)) (e.symm (e v)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, ht]

theorem exists_coefficientFormC (hA : MemLp A ∞ (domainMeasure Ω)) :
    ∃ a : DenseForm ℂ (Hℂ Ω), IsCoefficientFormC Ω A a := by
  have hi : Function.Injective (Jℂ Ω) := Nonsymmetric.sobolev_injective ℂ Ω
  have hd : DenseRange (Jℂ Ω) := Nonsymmetric.sobolev_denseRange ℂ Ω
  unfold IsCoefficientFormC Specs.NotesR057.P201.U059.IsCoefficientFormC
  change Function.Injective (Specs.NotesR057.P201.U059.Jℂ Ω) at hi
  change DenseRange (Specs.NotesR057.P201.U059.Jℂ Ω) at hd
  -- Keep the inclusion abstract during transport to avoid reducing the Sobolev projections.
  generalize Specs.NotesR057.P201.U059.Jℂ Ω = j at hi hd ⊢
  exact exists_embedded j hi hd (B Ω A) (B_bounded Ω A hA)

theorem graph_variational (a : DenseForm ℂ (Hℂ Ω)) (ha : IsCoefficientFormC Ω A a)
    (x f : Hℂ Ω) : (x, f) ∈ (L Ω a).graph ↔
      ∃ u : Vℂ Ω, Jℂ Ω u = x ∧ ∀ v : Vℂ Ω, B Ω A u v = inner ℂ (Jℂ Ω v) f := by
  have mem (v : Vℂ Ω) : Jℂ Ω v ∈ a.domain := by
    rw [ha.1]
    exact ⟨v, rfl⟩
  have repr (y : Hℂ Ω) (hy : y ∈ a.domain) : ∃ v, Jℂ Ω v = y := by
    rw [ha.1] at hy
    exact hy
  change (x, f) ∈ a.associatedOperator.graph ↔ _
  rw [DenseForm.mem_associated_graph]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨u, rfl⟩ := repr x hx
    exact ⟨u, rfl, fun v => (ha.2 u v hx (mem v)).symm.trans (h ⟨_, mem v⟩)⟩
  · rintro ⟨u, rfl, h⟩
    refine ⟨mem u, ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := repr y hy
    exact (ha.2 u v (mem u) hy).trans (h v)

theorem variational_components (hA : MemLp A ∞ (domainMeasure Ω))
    (u : Vℂ Ω) (f : Hℂ Ω) :
    (∀ v : Vℂ Ω, B Ω A u v = inner ℂ (Jℂ Ω v) f) ↔
      Solves Ω A (pivot Ω (reH Ω f)) (reV Ω u).val ∧
      Solves Ω A (pivot Ω (imH Ω f)) (imV Ω u).val := by
  change (∀ v : Vℂ Ω, B Ω A u v = paperInnerC Ω f (Jℂ Ω v)) ↔
    (∀ w : Vℝ Ω, ellipticEnergyForm Ω A (reV Ω u).val w.val = inner ℝ (reH Ω f) (Jℝ Ω w)) ∧
    (∀ w : Vℝ Ω, ellipticEnergyForm Ω A (imV Ω u).val w.val = inner ℝ (imH Ω f) (Jℝ Ω w))
  simp only [B_split Ω A hA, paperInnerC_split, ← J_re, ← J_im]
  constructor
  · intro h
    have hz (w : Vℝ Ω) :
        ellipticEnergyForm Ω A w.val (0 : Vℝ Ω).val = 0 := by
      rw [← Dirichlet.form_apply Ω A hA]
      exact map_zero _
    have test (w : Vℝ Ω) := h (pairV Ω w 0)
    simp only [reV_pair, imV_pair, hz, map_zero, inner_zero_right,
      add_zero, sub_zero] at test
    constructor
    · intro w
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
        Complex.ofReal_im, neg_zero, add_zero] using congrArg Complex.re (test w)
    · intro w
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
        Complex.ofReal_re, zero_add] using congrArg Complex.im (test w)
  · rintro ⟨hr, hi⟩ v
    rw [hr, hi, hi, hr]

theorem graph_components (hA : MemLp A ∞ (domainMeasure Ω))
    (a : DenseForm ℂ (Hℂ Ω)) (ha : IsCoefficientFormC Ω A a) (x f : Hℂ Ω) :
    (x, f) ∈ (L Ω a).graph ↔
      (reH Ω x, reH Ω f) ∈ (coefficientForm Ω A hA).associatedOperator.graph ∧
      (imH Ω x, imH Ω f) ∈ (coefficientForm Ω A hA).associatedOperator.graph := by
  rw [graph_variational Ω A a ha, coefficient_graph, coefficient_graph]
  constructor
  · rintro ⟨u, rfl, h⟩
    obtain ⟨hr, hi⟩ := (variational_components Ω A hA u f).mp h
    exact ⟨⟨_, J_re Ω u, hr⟩, ⟨_, J_im Ω u, hi⟩⟩
  · rintro ⟨⟨r, er, hr⟩, ⟨i, ei, hi⟩⟩
    refine ⟨pairV Ω r i, ?_, (variational_components Ω A hA _ f).mpr ?_⟩
    · rw [J_pair, er, ei]
      exact (reconstructH Ω x).symm
    · rw [reV_pair, imV_pair]
      exact ⟨hr, hi⟩

end NotesR057.P201.U059
