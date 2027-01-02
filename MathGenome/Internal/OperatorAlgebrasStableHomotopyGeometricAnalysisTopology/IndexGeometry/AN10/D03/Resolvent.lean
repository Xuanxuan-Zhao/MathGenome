import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Resolvent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D03.Polar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CommutantResolvent
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.D03
open Star.Spec Modular.Spec PositivePowers ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open private IndexGeometry.AN10.PositivePowers.anti_inner from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositivePowers
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {Ω : H}

private lemma initialS (x : M) : (x.val Ω, star x.val Ω) ∈ S H M Ω :=
  subset_closure ⟨x,rfl⟩

private lemma adjPair {u w v t : H} (h : (u,w) ∈ Sadj H M Ω)
    (k : (v,t) ∈ S H M Ω) : ⟪v,w⟫_ℂ = ⟪u,t⟫_ℂ :=
  (h _ k).symm

private lemma adjSwap {u w : H} (h : (u,w) ∈ Sadj H M Ω) : (w,u) ∈ Sadj H M Ω := by
  rintro ⟨a,b⟩ k
  change ⟪w,b⟫_ℂ = ⟪a,u⟫_ℂ
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ)
    (adjPair h ((swap_graph M Ω a b).mp k))

private lemma adjSub {u w v t : H} (h : (u,w) ∈ Sadj H M Ω)
    (k : (v,t) ∈ Sadj H M Ω) : (u-v,w-t) ∈ Sadj H M Ω := by
  rintro ⟨a,b⟩ ha
  change ⟪u-v,b⟫_ℂ = ⟪a,w-t⟫_ℂ
  rw [inner_sub_left, inner_sub_right, adjPair h ha, adjPair k ha]

private def core (M : StarSubalgebra ℂ (Operator H)) (Ω : H) : Set (H × H × H) :=
  {p | ∃ y : M, p.1 = y.val Ω ∧ p.2.1 = star y.val Ω ∧ (p.1,p.2.2) ∈ Sadj H M Ω}

-- Solve at angle zero for b* to prescribe the sum of S and S* on a core vector.
private lemma liftCore (h : Setting H M Ω) (b : Operator H)
    (hb : b ∈ Set.centralizer (M : Set (Operator H))) :
    ∃ p ∈ core M Ω, p.2.1 + p.2.2 = b Ω := by
  have hs := Set.star_mem_centralizer' (fun _ ha => star_mem (s := M) ha) hb
  obtain ⟨x,v,hv,hw⟩ := commutantResolvent H M Ω h 0 (by simpa using Real.pi_pos)
    Real.pi_pos (star b) hs
  change (x.val Ω,v) ∈ S H M Ω at hv
  change (v,star b Ω - Complex.exp (Complex.I * (0 : ℝ)) • x.val Ω) ∈ Sadj H M Ω at hw
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hw
  have he := Modular.closedFunctional H M Ω h _ _ _ hv (initialS x)
  subst v
  have ht := adjSub (comm_adj M Ω b hb) hw
  rw [sub_sub_cancel] at ht
  exact ⟨(x.val Ω,star x.val Ω,b Ω - star x.val Ω),⟨x,rfl,rfl,adjSwap ht⟩,
    add_sub_cancel _ _⟩

-- The cross term in ‖Su + S*u‖² is 2‖u‖² by the graph involution.
private lemma jointClosure (h : Setting H M Ω) {u v w : H}
    (hv : (u,v) ∈ S H M Ω) (hw : (u,w) ∈ Sadj H M Ω) :
    (u,v,w) ∈ closure (core M Ω) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hd := (C05.separating_iff_cyclic_commutant H M h.1 Ω).mp h.2.2.1
  obtain ⟨_,⟨b,hb,rfl⟩,he⟩ := Metric.mem_closure_iff.mp (hd (v+w)) ε hε
  obtain ⟨⟨a,c,d⟩,hp,hs⟩ := liftCore h b hb
  refine ⟨(a,c,d),hp,?_⟩
  obtain ⟨y,rfl,rfl,hy⟩ := hp
  have ht := adjSub hw hy
  have hi : ⟪v - star y.val Ω,w - d⟫_ℂ = ⟪u - y.val Ω,u - y.val Ω⟫_ℂ := by
    rw [inner_sub_left, adjPair ht ((swap_graph M Ω _ _).mp hv),
      adjPair ht ((swap_graph M Ω _ _).mp (initialS y)), inner_sub_right (𝕜 := ℂ) (u - y.val Ω)]
  change dist (v+w) (b Ω) < ε at he
  change star y.val Ω + d = b Ω at hs
  rw [← hs, dist_eq_norm, add_sub_add_comm] at he
  have hn := pow_lt_pow_left₀ he (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [@norm_add_sq ℂ, hi, inner_self_eq_norm_sq] at hn
  simp only [Prod.dist_eq, max_lt_iff]
  simp only [dist_eq_norm]
  have ha := sq_nonneg ‖u - y.val Ω‖
  have hc := sq_nonneg ‖v - star y.val Ω‖
  have hd' := sq_nonneg ‖w - d‖
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

private lemma onCore (x y z : M) {w t : H} {l : ℂ} {b : Operator H}
    (hb : b ∈ Set.centralizer (M : Set (Operator H)))
    (hx : (star x.val Ω,b Ω - l • x.val Ω) ∈ Sadj H M Ω)
    (hy : (y.val Ω,w) ∈ Sadj H M Ω) (hz : (z.val Ω,t) ∈ Sadj H M Ω) :
    ⟪y.val Ω,b (z.val Ω)⟫_ℂ =
      ⟪t,x.val (star y.val Ω)⟫_ℂ + l * ⟪star z.val Ω,x.val w⟫_ℂ := by
  have pair (a c : M) : (a.val (star c.val Ω),c.val (star a.val Ω)) ∈ S H M Ω := by
    have hh := initialS (Ω := Ω) (a * star c)
    change (a.val (star c.val Ω),star (a.val * star c.val) Ω) ∈ S H M Ω at hh
    rwa [star_mul,star_star] at hh
  have k := adjPair hx (initialS (Ω := Ω) (star z * y))
  change ⟪star z.val (y.val Ω),b Ω - l • x.val Ω⟫_ℂ =
    ⟪star x.val Ω,star (star z.val * y.val) Ω⟫_ℂ at k
  rw [star_mul,star_star,mul_apply_eq_comp,inner_sub_right,inner_smul_right,sub_eq_iff_eq_add] at k
  have k₁ := congrArg (starRingEnd ℂ) (adjPair hz (pair x y))
  simp only [inner_conj_symm] at k₁
  have k₂ := adjPair hy (pair (star x) z)
  change ⟪star x.val (star z.val Ω),w⟫_ℂ = ⟪y.val Ω,z.val (star (star x.val) Ω)⟫_ℂ at k₂
  rw [star_star, star_eq_adjoint, adjoint_inner_left] at k₂
  rw [show b (z.val Ω) = z.val (b Ω) from
    congrArg (fun A : Operator H => A Ω) (Set.mem_centralizer_iff.mp hb _ z.property).symm,
    k₁,k₂]
  rw [star_eq_adjoint z.val, adjoint_inner_left, adjoint_inner_left,
    star_eq_adjoint y.val, adjoint_inner_right] at k
  exact k

private lemma extended (x : M) {l : ℂ} {b : Operator H}
    (hb : b ∈ Set.centralizer (M : Set (Operator H)))
    (hx : (star x.val Ω,b Ω - l • x.val Ω) ∈ Sadj H M Ω)
    (p q : H × H × H) (hp : p ∈ closure (core M Ω)) (hq : q ∈ closure (core M Ω)) :
    ⟪p.1,b q.1⟫_ℂ =
      ⟪q.2.2,x.val p.2.1⟫_ℂ + l * ⟪q.2.1,x.val p.2.2⟫_ℂ := by
  let f := fun r : (H × H × H) × (H × H × H) => ⟪r.1.1,b r.2.1⟫_ℂ
  let g := fun r : (H × H × H) × (H × H × H) =>
    ⟪r.2.2.2,x.val r.1.2.1⟫_ℂ + l * ⟪r.2.2.1,x.val r.1.2.2⟫_ℂ
  have hd : (p,q) ∈ closure (core M Ω ×ˢ core M Ω) := by
    rw [closure_prod_eq]
    exact ⟨hp,hq⟩
  refine closure_minimal (t := {r | f r = g r}) ?_
    (isClosed_eq (by unfold f; fun_prop) (by unfold g; fun_prop)) hd
  rintro ⟨⟨a,c,w⟩,⟨d,e,t⟩⟩ ⟨⟨y,rfl,rfl,hy⟩,⟨z,rfl,rfl,hz⟩⟩
  exact onCore x y z hb hx hy hz

theorem resolvent : Spec.resolvent.{u} := by
  intro H _ _ _ M Ω h θ h₁ h₂ b hb
  obtain ⟨x,hx⟩ := commutantResolvent H M Ω h θ h₁ h₂ b hb
  refine ⟨x,hx,?_⟩
  intro E C J hp ha
  obtain ⟨v,hv,hw⟩ := hx
  have he := Modular.closedFunctional H M Ω h _ _ _ hv (initialS x)
  subst v
  obtain ⟨_,_,_,ji,_,_,_,_,hs⟩ := hp
  let Y := (J.toContinuousLinearEquiv.arrowCongrSL J.toContinuousLinearEquiv) (star x.val)
  have hY (u : H) : Y u = J (star x.val (J u)) := by
    change J (star x.val (J.symm u)) = _
    rw [show J.symm u = J u from J.injective ((J.apply_symm_apply u).trans (ji u).symm)]
  refine ⟨Y,hY,?_⟩
  let A := power C (1/2)
  let B := power C (-(1/2))
  let F := fun ξ : FormEquation.Spec.domain C => A ⟨ξ,ξ.property.1⟩
  let G := fun ξ : FormEquation.Spec.domain C => B ⟨ξ,ξ.property.2⟩
  have approx (ξ : FormEquation.Spec.domain C) :
      ((ξ : H),J (F ξ),J (G ξ)) ∈ closure (core M Ω) := by
    apply jointClosure h
    · rw [hs]
      exact ⟨_,A.mem_graph ⟨ξ,ξ.property.1⟩,rfl⟩
    · rw [ha,ji _]
      exact B.mem_graph ⟨ξ,ξ.property.2⟩
  have flip (a c : H) : ⟪a,Y c⟫_ℂ = ⟪J c,x.val (J a)⟫_ℂ := by
    rw [hY, ← ji a, IndexGeometry.AN10.PositivePowers.anti_inner, ji a]
    change conj ⟪J a,star x.val (J c)⟫_ℂ = _
    rw [inner_conj_symm,star_eq_adjoint,adjoint_inner_left]
  intro ξ η
  rw [flip,flip]
  exact extended x hb hw _ _ (approx ξ) (approx η)

end IndexGeometry.AN10.D03
