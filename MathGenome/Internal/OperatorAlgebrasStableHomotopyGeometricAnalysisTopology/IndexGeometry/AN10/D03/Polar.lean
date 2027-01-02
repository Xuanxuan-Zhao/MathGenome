import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Polar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Modular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Antilinear

noncomputable section
namespace IndexGeometry.AN10.D03
open Modular Antilinear PositivePowers ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus FourVolumeAnalysis.AN09
open OperatorDomainsSpec UnboundedNormalSpectralTheorem
open scoped InnerProductSpace ComplexOrder
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : StarSubalgebra ℂ (Star.Spec.Operator H)) (Ω : H) (h : Setting H M Ω)

theorem swap_graph (x y : H) : (x,y) ∈ S H M Ω ↔ (y,x) ∈ S H M Ω := by
  have a : Set.MapsTo Prod.swap (S₀ H M Ω) (S₀ H M Ω) := by
    rintro _ ⟨b,rfl⟩
    refine ⟨star b, Prod.ext rfl ?_⟩
    change star (star b.val) Ω = b.val Ω
    rw [star_star]
  exact ⟨fun hx => a.closure continuous_swap hx,fun hy => a.closure continuous_swap hy⟩

theorem comm_adj (b : Star.Spec.Operator H) (hb : b ∈ Set.centralizer (M : Set (Star.Spec.Operator H))) :
    (b Ω,star b Ω) ∈ Sadj H M Ω := by
  intro p hp
  refine closure_minimal (s := S₀ H M Ω)
    (t := {q : H × H | ⟪b Ω,q.2⟫_ℂ = ⟪q.1,star b Ω⟫_ℂ}) ?_
    (isClosed_eq (continuous_const.inner continuous_snd) (continuous_fst.inner continuous_const)) hp
  rintro _ ⟨a,rfl⟩
  change ⟪b Ω,star a.val Ω⟫_ℂ = ⟪a.val Ω,star b Ω⟫_ℂ
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (fun T : Star.Spec.Operator H => ⟪T Ω,Ω⟫_ℂ)
    (Set.mem_centralizer_iff.mp hb a.val a.property)

include h in
theorem realize : ∃ A : PartialAnti H, A.graph = S H M Ω ∧ Dense (A.domain : Set H) := by
  have add (p q : H × H) (hp : p ∈ S H M Ω) (hq : q ∈ S H M Ω) :
      p + q ∈ S H M Ω := by
    have a : Set.MapsTo (fun r : (H × H) × (H × H) => r.1 + r.2)
        (S₀ H M Ω ×ˢ S₀ H M Ω) (S₀ H M Ω) := by
      rintro ⟨_,_⟩ ⟨⟨b,rfl⟩,⟨c,rfl⟩⟩
      refine ⟨b+c,Prod.ext rfl ?_⟩
      change star (b.val + c.val) Ω = star b.val Ω + star c.val Ω
      rw [star_add]; rfl
    exact a.closure (continuous_fst.add continuous_snd) (x := (p,q))
      (by rw [closure_prod_eq]; exact ⟨hp,hq⟩)
  have sm (c : ℂ) (p : H × H) (hp : p ∈ S H M Ω) :
      (c • p.1, star c • p.2) ∈ S H M Ω := by
    have a : Set.MapsTo (fun r : H × H => (c • r.1,star c • r.2)) (S₀ H M Ω) (S₀ H M Ω) := by
      rintro _ ⟨b,rfl⟩
      refine ⟨c • b,Prod.ext rfl ?_⟩
      change star (c • b.val) Ω = star c • star b.val Ω
      rw [star_smul]; rfl
    exact a.closure (by fun_prop) hp
  let D : Submodule ℂ H := {
    carrier := {x | ∃ y, (x,y) ∈ S H M Ω}
    zero_mem' := ⟨_,subset_closure ⟨(0 : M),rfl⟩⟩
    add_mem' := by
      rintro x z ⟨y,hy⟩ ⟨w,hw⟩
      exact ⟨y+w,add _ _ hy hw⟩
    smul_mem' := by
      rintro c x ⟨y,hy⟩
      exact ⟨star c • y,sm c _ hy⟩ }
  choose f hf using (show ∀ x : D, ∃ y, ((x : H),y) ∈ S H M Ω from fun x => x.property)
  have uniq := closedFunctional H M Ω h
  let A : PartialAnti H := ⟨D, {
    toFun := f
    map_add' := fun x y => uniq _ _ _ (hf (x+y)) (add _ _ (hf x) (hf y))
    map_smul' := fun c x => uniq _ _ _ (hf (c • x)) (sm c _ (hf x)) }⟩
  refine ⟨A,Set.Subset.antisymm ?_ ?_, Dense.mono ?_ h.2.1⟩
  · rintro _ ⟨x,rfl⟩
    exact hf x
  · rintro ⟨x,y⟩ hp
    let u : D := ⟨x,y,hp⟩
    exact ⟨u,Prod.ext rfl (uniq _ _ _ (hf u) hp)⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact ⟨_,subset_closure ⟨(⟨b,hb⟩ : M),rfl⟩⟩

open MeasureTheory
theorem imaginary_comm {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)
    (h0 : E (Set.Iic 0) = 0) (J : H ≃ₗᵢ⋆[ℂ] H)
    (jd : ∀ x y, (x,y) ∈ (measurableIntegral C Complex.ofReal).graph ↔
      (J y,J x) ∈ (measurableIntegral C Complex.ofReal).graph)
    (t : ℝ) (x y : H) :
    (x,y) ∈ (power C (Complex.I*t)).graph ↔ (J x,J y) ∈ (power C (Complex.I*t)).graph := by
  let p : ℝ → ℝ := fun r => r⁻¹
  have hp : Measurable p := measurable_id.inv
  let F := E.map p hp
  let L : BoundedRealization F := C.map p hp
  have a := ((realizationLaws E).2 C).2.2
  have b := ((realizationLaws F).2 L).2.2
  have inv : measurableIntegral L Complex.ofReal = power C (-1) := by
    change measurableIntegral C (Complex.ofReal ∘ p) = measurableIntegral C (symbol (-1))
    apply C.measurableIntegral_congr_ae _ _ (Complex.measurable_ofReal.comp hp) (symbol_measurable _)
    intro v
    have ht : ∀ᵐ r ∂C.measure v, 0 < r := by
      rw [ae_iff]
      change C.measure v {r | ¬ 0 < r} = 0
      simp only [not_lt]
      exact (C.measure_apply v (Set.Iic 0) measurableSet_Iic).trans (by simp [h0])
    filter_upwards [ht] with r hr
    simp [p,symbol,logSymbol,Complex.exp_neg,← Complex.ofReal_exp,Real.exp_log hr]
  have h (v w : H) : (v,w) ∈ (PVMSpec.pvmIntegralValue E Complex.ofReal).graph ↔
      (J v,J w) ∈ (PVMSpec.pvmIntegralValue F Complex.ofReal).graph := by
    rw [← a _ Complex.measurable_ofReal,← b _ Complex.measurable_ofReal,inv,jd,← power_one C h0]
    refine ⟨power_reverse C 1 _ _,fun k => ?_⟩
    simpa only [neg_neg] using power_reverse C (-1) _ _ k
  let z := Complex.I * t
  have k := (PositivePowers.covariance E F J h).2 _ (symbol_measurable z) x y
  rw [← a _ (symbol_measurable z),star_symbol,← b _ (symbol_measurable _)] at k
  have e : symbol (star z) ∘ p = symbol z := by
    funext r
    simp [symbol,logSymbol,p,z,Real.log_inv]
  change (x,y) ∈ (power C z).graph ↔
    (J x,J y) ∈ (measurableIntegral C (symbol (star z) ∘ p)).graph at k
  rw [e] at k
  exact k

theorem root_fixed (B : Operator ℂ H H)
    (hb : SymmetricSpec.selfAdjoint B)
    (bp : ∀ x : B.domain, 0 ≤ (inner ℂ (x : H) (B x)).re)
    (h : (Ω,Ω) ∈ (productValue B B).graph) : (Ω,Ω) ∈ B.graph := by
  obtain ⟨v,hv,hv'⟩ := (mem_product_graph_iff B B _ _).mp h
  have k : (Ω-v,v-Ω) ∈ B.graph := B.graph.sub_mem hv hv'
  have i := positive_graph B hb bp k
  rw [← neg_sub Ω v,inner_neg_right,Complex.neg_re] at i
  have e : ‖Ω-v‖ ^ 2 ≤ 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact neg_nonneg.mp i
  have eq : Ω = v := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  rwa [← eq] at hv

theorem polar_graph (B : Operator ℂ H H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hb : SymmetricSpec.selfAdjoint B)
    (bp : ∀ x : B.domain, 0 ≤ (inner ℂ (x : H) (B x)).re)
    (ji : Function.Involutive J)
    (sq : Modular.Spec.Delta H M Ω = ((productValue B B).graph : Set (H × H)))
    (fac : ∀ x y, (x,y) ∈ B.graph ↔ (x,J y) ∈ S H M Ω) :
    IsPolar H M Ω J B.graph := by
  refine ⟨map_add J, fun c x => J.map_smulₛₗ c x, J.norm_map, ji,
    Dense.mono ?_ hb.1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨_,B.mem_graph ⟨x,hx⟩,rfl⟩
  · ext ⟨x,y⟩
    change (x,y) ∈ B.graph ↔ ∀ q ∈ B.graph, inner ℂ x q.2 = inner ℂ y q.1
    constructor
    · intro hx q hq
      exact (symmetric_graph B hb hx hq).symm
    · intro hh
      have e : B.adjoint = B := hb.2.symm
      have k := (adjoint_graph_iff B hb.1 x y).mpr (fun v => hh _ (B.mem_graph v))
      rwa [e] at k
  · rintro ⟨x,y⟩ hx
    refine Complex.nonneg_iff.mpr ⟨positive_graph B hb bp hx,?_⟩
    have e : star (inner ℂ x y) = inner ℂ x y := by
      change (starRingEnd ℂ) (inner ℂ x y) = inner ℂ x y
      rw [inner_conj_symm]
      exact symmetric_graph B hb hx hx
    have ei := congrArg Complex.im e
    change -(inner ℂ x y).im = (inner ℂ x y).im at ei
    linarith
  · rw [sq]
    ext ⟨x,y⟩
    exact mem_product_graph_iff B B x y
  · apply Set.Subset.antisymm
    · rintro ⟨x,y⟩ hy
      exact ⟨(x,J y),(fac x _).mpr (by rwa [ji]),Prod.ext rfl (ji y)⟩
    · rintro _ ⟨⟨x,y⟩,hx,rfl⟩
      exact (fac x y).mp hx

set_option maxHeartbeats 800000 in
theorem polar : Spec.polar.{u} := by
  intro H _ _ _ M Ω h
  have sw := swap_graph M Ω
  have uniq := closedFunctional H M Ω h
  refine ⟨initialFormula H M Ω h,uniq,sw,
    (C05.separating_iff_cyclic_commutant H M h.1 Ω).mp h.2.2.1,comm_adj M Ω,?_⟩
  obtain ⟨A,ag,ad⟩ := realize M Ω h
  have aa (x y : H) : A.adj x y ↔ (x,y) ∈ Sadj H M Ω := by
    change A.adj x y ↔ ∀ q ∈ S H M Ω, inner ℂ x q.2 = inner ℂ q.1 y
    rw [← ag]
    constructor
    · rintro ha _ ⟨v,rfl⟩
      exact ha v
    · exact fun ha v => ha _ ⟨v,rfl⟩
  have sym (x y : H) : (x,y) ∈ A.graph ↔ (y,x) ∈ A.graph := by rw [ag,sw]
  have rev (x : A.domain) : (A.act x,(x : H)) ∈ A.graph :=
    (sym _ _).mp ⟨x,rfl⟩
  have ai : Function.Injective A.act := by
    intro x y he
    have hx := rev x
    rw [he] at hx
    exact Subtype.ext (s_unique A hx (rev y))
  have ar : DenseRange A.act := by
    apply Dense.mono _ ad
    intro x hx
    obtain ⟨v,hv⟩ := rev ⟨x,hx⟩
    exact ⟨v,congrArg Prod.snd hv⟩
  have ac : IsClosed A.graph := by rw [ag]; exact isClosed_closure
  obtain ⟨D,E,C,J,R,gd,ds,dp,di,ce,h0,_,_,bs,bp,bb,_,_,_,fac,_,_,_,adj,inv⟩ :=
    Antilinear.polar A ad ac ai ar
  obtain ⟨ji,jd,ja⟩ := inv sym
  have de : Modular.Spec.Delta H M Ω = (D.graph : Set (H × H)) := by
    ext ⟨x,z⟩
    change (∃ y, (x,y) ∈ S H M Ω ∧ (y,z) ∈ Sadj H M Ω) ↔ (x,z) ∈ D.graph
    simp_rw [gd,aa,ag]
  have f (x y : H) : (x,y) ∈ (power C (1/2)).graph ↔ (x,J y) ∈ S H M Ω := by
    rw [← ag]; exact fac x y
  have so : (Ω,Ω) ∈ S H M Ω := by
    apply subset_closure
    refine ⟨(1 : M),Prod.ext rfl ?_⟩
    change star (1 : Star.Spec.Operator H) Ω = Ω
    rw [star_one]; rfl
  have ao : (Ω,Ω) ∈ Sadj H M Ω := by
    have k := comm_adj M Ω 1 Set.one_mem_centralizer
    rw [star_one] at k
    exact k
  have do' : (Ω,Ω) ∈ Modular.Spec.Delta H M Ω := ⟨Ω,so,ao⟩
  have sq : Modular.Spec.Delta H M Ω = ((productValue (power C (1/2)) (power C (1/2))).graph : Set (H × H)) := by
    rw [bb,de]
  have co := do'
  rw [sq] at co
  have bo := root_fixed Ω _ bs bp co
  have j (x : H) : J.symm x = J x := J.injective ((J.apply_symm_apply x).trans (ji x).symm)
  refine ⟨E,C,J,h0,?_,?_,?_,?_,polar_graph M Ω _ J bs bp ji sq f,
    uniq _ _ _ ((f _ _).mp bo) so,do',?_,?_,?_,imaginary_comm C h0 J ?_⟩
  · rw [ce,de]
  · rwa [ce]
  · rwa [ce]
  · rwa [ce]
  · rw [de]; exact jd
  · intro x y
    rw [← aa,adj,j]
  · intro x y
    rw [← aa,ja,j]
  · rw [ce]; exact jd

end IndexGeometry.AN10.D03
