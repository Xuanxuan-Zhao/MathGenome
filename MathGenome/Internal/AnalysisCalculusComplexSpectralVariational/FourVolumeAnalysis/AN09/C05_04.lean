import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.GraphRoot
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Symmetric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

open ExpandedFA.Unbounded ContinuousLinearMap OperatorDomainsSpec
namespace FourVolumeAnalysis.AN09
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem commuteTransform (A D : Operator ℂ H H) (R Q C : H →L[ℂ] H)
    (right : ∀ x : H, ∃ h : R x ∈ (productValue A D).domain,
      R x + productValue A D ⟨R x, h⟩ = x)
    (left : ∀ y : (productValue D A).domain, R ((y : H) + productValue D A y) = (y : H))
    (sq : Q ^ 2 = R)
    (act : ∀ x, ∃ h : Q x ∈ D.domain, C x = D ⟨Q x, h⟩) :
    Commute R C := by
  have qr : Commute Q R := sq ▸ (Commute.refl Q).pow_right 2
  show R * C = C * R
  ext y
  change R (C y) = C (R y)
  obtain ⟨hy, ey⟩ := act y
  obtain ⟨hz, ez⟩ := act (R y)
  obtain ⟨h, e⟩ := right (Q y)
  let u : D.domain := ⟨R (Q y), h.choose⟩
  let v : A.domain := ⟨D u, h.choose_spec⟩
  change R (Q y) + A v = Q y at e
  have hv : A v ∈ D.domain := by
    rw [show A v = Q y - R (Q y) from eq_sub_of_add_eq' e]
    exact D.domain.sub_mem hy u.property
  let w : (productValue D A).domain := ⟨D u, v.property, hv⟩
  have sum : (⟨Q y, hy⟩ : D.domain) = u + ⟨A v, hv⟩ := Subtype.ext e.symm
  have eu : (⟨Q (R y), hz⟩ : D.domain) = u :=
    Subtype.ext (DFunLike.congr_fun qr.eq y)
  rw [ey, ez, eu, sum, D.map_add]
  exact left w

private theorem identifyAdjoint (N : Operator ℂ H H) (hd : Dense (N.domain : Set H))
    (Q B C : H →L[ℂ] H) (hs : adjoint Q = Q) (dq : DenseRange Q)
    (comm : Commute Q C)
    (b : ∀ x, ∃ h : Q x ∈ N.domain, B x = N ⟨Q x, h⟩)
    (c : ∀ x, ∃ h : Q x ∈ N.adjoint.domain, C x = N.adjoint ⟨Q x, h⟩) :
    adjoint B = C := by
  have e : ⇑(adjoint B) = ⇑C := by
    apply dq.equalizer (adjoint B).continuous C.continuous
    funext x
    change adjoint B (Q x) = C (Q x)
    apply ext_inner_right ℂ
    intro y
    obtain ⟨hx, ex⟩ := c x
    obtain ⟨hy, ey⟩ := b y
    have eq : Q (C x) = C (Q x) := DFunLike.congr_fun comm.eq x
    rw [adjoint_inner_left, ← eq, ← show adjoint Q (C x) = Q (C x) by rw [hs],
      adjoint_inner_left, ex, ey]
    exact (adjoint_graph_iff N hd _ _).mp (N.adjoint.mem_graph ⟨Q x, hx⟩) ⟨Q y, hy⟩
  exact DFunLike.coe_injective e

theorem boundedTransform : GraphSpec.boundedTransform := by
  intro H _ _ _ N hd hc
  obtain ⟨c, j, _, hr, hi, hb, right, left, hp, sq, _, ran, B, b, bound, bb⟩ :=
    graphRoot N hd hc
  let R := j.comp (adjoint j)
  let Q := CFC.sqrt R
  refine ⟨R, hr, hi, hb, right, left, hp, sq, ran, B, b, bound, bb, ?_⟩
  intro hn
  have products : productValue N.adjoint N = productValue N N.adjoint := hn.2.2
  have dd : N.adjoint.adjoint = N := by
    rw [← closure_eq_double_adjoint N hd hc.isClosable]
    apply LinearPMap.eq_of_eq_graph
    rw [← hc.isClosable.graph_closure_eq_closure_graph]
    exact IsClosed.submodule_topologicalClosure_eq hc
  have hd' := (closable_iff_dense_adjoint N hd).mp hc.isClosable
  obtain ⟨d, k, _, _, _, _, right', _, _, _, _, _, C, act, _, cc⟩ :=
    graphRoot N.adjoint hd' (adjoint_closed N hd)
  let S := k.comp (adjoint k)
  change ∀ x : H, ∃ h : S x ∈ (productValue N.adjoint.adjoint N.adjoint).domain,
    S x + productValue N.adjoint.adjoint N.adjoint ⟨S x, h⟩ = x at right'
  rw [dd, ← products] at right'
  have same : S = R := by
    ext x
    obtain ⟨h, e⟩ := right' x
    have l := left ⟨S x, h⟩
    change R (S x + productValue N.adjoint N ⟨S x, h⟩) = S x at l
    rw [e] at l
    exact l.symm
  change ∀ x, ∃ h : CFC.sqrt S x ∈ N.adjoint.domain,
    C x = N.adjoint ⟨CFC.sqrt S x, h⟩ at act
  change adjoint C * C = 1 - S at cc
  rw [same] at act cc
  have rc : Commute R C := by
    apply commuteTransform N N.adjoint R Q C _ left sq act
    rw [← products]
    exact right
  have qc : Commute Q C := by
    unfold Q
    rw [CFC.sqrt_eq_cfc]
    exact rc.cfc_nnreal _
  have dq : DenseRange Q := by
    change Dense (Set.range Q)
    rw [show Set.range Q = (N.domain : Set H) from ran]
    exact hd
  have eq := identifyAdjoint N hd Q B C hp.isSelfAdjoint.adjoint_eq dq qc b act
  have rev : B * adjoint B = 1 - R := by
    rw [← eq, adjoint_adjoint] at cc
    exact cc
  exact ⟨eq.symm ▸ act, rev, ⟨bb.trans rev.symm⟩⟩

end FourVolumeAnalysis.AN09
