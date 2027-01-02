import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Antilinear
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositivePowers
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.PositiveAdjointProduct
import Mathlib.Analysis.InnerProductSpace.l2Space
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus FourVolumeAnalysis.AN09
open PositiveAdjointProduct PositiveAdjointProductSpec OperatorDomainsSpec
namespace IndexGeometry.AN10.Antilinear
open PositivePowers
open private IndexGeometry.AN10.PositivePowers.anti_inner from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositivePowers
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : PartialAnti H) (C : H ≃ₗᵢ⋆[ℂ] H)

theorem exists_anti : Nonempty (H ≃ₗᵢ⋆[ℂ] H) := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ H
  exact ⟨(b.repr.trans (starₗᵢ ℂ)).trans b.repr.symm⟩

def linearize : Operator ℂ H H :=
  ⟨S.domain, C.toLinearEquiv.toLinearMap.comp S.act⟩

omit [CompleteSpace H] in
theorem lin_graph (x y : H) :
    (x,C y) ∈ (linearize S C).graph ↔ (x,y) ∈ S.graph := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z,h,k⟩
    exact ⟨z,Prod.ext h (C.injective k)⟩
  · rintro ⟨z,h⟩
    exact ⟨z,congrArg Prod.fst h,congrArg C (congrArg Prod.snd h)⟩

theorem lin_adj (hd : Dense (S.domain : Set H)) (y z : H) :
    (C y,z) ∈ (linearize S C).adjoint.graph ↔ S.adj y z := by
  rw [adjoint_graph_iff _ hd]
  apply forall_congr'
  intro x
  change inner ℂ (C y) (C (S.act x)) = inner ℂ z (x : H) ↔ _
  rw [IndexGeometry.AN10.PositivePowers.anti_inner, ← inner_conj_symm (𝕜 := ℂ) z (x : H)]
  exact (star_injective (R := ℂ)).eq_iff

def coord := (Homeomorph.refl H).prodCongr C.toHomeomorph

theorem coord_image : coord C '' S.graph = ((linearize S C).graph : Set (H × H)) := by
  ext ⟨x,y⟩
  obtain ⟨y,rfl⟩ := C.surjective y
  exact (coord C).injective.mem_set_image.trans (lin_graph S C x y).symm

theorem criterion : Spec.criterion.{u} := by
  intro H _ _ _ S hd
  obtain ⟨C⟩ := exists_anti (H := H)
  let A := linearize S C
  have hcl (y : H) : (0,C y) ∈ A.graph.topologicalClosure ↔ (0,y) ∈ closure S.graph := by
    change coord C (0,y) ∈ closure ((linearize S C).graph : Set (H × H)) ↔ _
    rw [← coord_image, ← Homeomorph.image_closure]
    exact (coord C).injective.mem_set_image
  have ha : C.toHomeomorph '' {y | ∃ z, S.adj y z} = (A.adjoint.domain : Set H) := by
    ext y
    obtain ⟨y,rfl⟩ := C.surjective y
    refine (C.toHomeomorph.injective.mem_set_image (a := y)).trans ?_
    constructor
    · rintro ⟨z,h⟩
      obtain ⟨x,hx,_⟩ := A.adjoint.mem_graph_iff.mp ((lin_adj S C hd y z).mpr h)
      change (x : H) = C y at hx
      exact hx ▸ x.property
    · intro h
      exact ⟨_,(lin_adj S C hd y _).mp (A.adjoint.mem_graph ⟨C y,h⟩)⟩
  have de : Dense (A.adjoint.domain : Set H) ↔ Dense {y | ∃ z, S.adj y z} := by
    rw [← ha, dense_iff_closure_eq, dense_iff_closure_eq, ← C.toHomeomorph.image_closure]
    have e : C.toHomeomorph '' Set.univ = Set.univ := Set.image_univ.trans C.toHomeomorph.surjective.range_eq
    rw [← e, (Set.image_injective.mpr C.toHomeomorph.injective).eq_iff,e]
  rw [← de, ← closable_iff_dense_adjoint A hd]
  constructor
  · intro h
    use A.graph.topologicalClosure.toLinearPMap
    rw [Submodule.toLinearPMap_graph_eq]
    rintro ⟨x,y⟩ hy hx
    change x = 0 at hx
    subst x
    obtain ⟨y,rfl⟩ := C.surjective y
    exact (congrArg C (h y ((hcl y).mp hy))).trans (map_zero C)
  · intro h y hy
    have hg := (hcl y).mpr hy
    rw [h.graph_closure_eq_closure_graph] at hg
    exact C.injective ((A.closure.graph_fst_eq_zero_snd hg rfl).trans (map_zero C).symm)

omit [CompleteSpace H] in
theorem graph_unique {A : Operator ℂ H H} {x y z : H}
    (h : (x,y) ∈ A.graph) (k : (x,z) ∈ A.graph) : y = z := by
  obtain ⟨u,hu,rfl⟩ := A.mem_graph_iff.mp h
  obtain ⟨v,hv,rfl⟩ := A.mem_graph_iff.mp k
  exact congrArg A (Subtype.ext (hu.trans hv.symm))

/-- Equal adjoint products give equal image norms first on their common
product domain, then on the whole domain by graph closure. -/
theorem graph_norm (A B : Operator ℂ H H)
    (hd : Dense (A.domain : Set H)) (hc : A.IsClosed) (bc : B.IsClosed)
    (he : adjointProduct A = adjointProduct B) (bd : Dense (B.domain : Set H))
    (x : A.domain) : ∃ y : B.domain, (y : H) = x ∧ ‖B y‖ = ‖A x‖ := by
  have hle : (adjointProduct A).domain ≤ B.domain :=
    fun z hz => (base B ⟨z,(le_of_eq he).1 hz⟩).property
  apply norm_extension_from_core A B _ (graph_core A hd hc) hle bc _ x
  intro d
  let e : (adjointProduct B).domain := ⟨d,(le_of_eq he).1 d.property⟩
  have eq : adjointProduct A d = adjointProduct B e := (le_of_eq he).2 rfl
  have h := product_inner A hd d (base A d)
  rw [eq] at h
  have ht := congrArg RCLike.re (h.symm.trans (product_inner B bd e (base B e)))
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at ht
  change ‖A (base A d)‖ = ‖B (base B e)‖
  nlinarith [norm_nonneg (A (base A d)), norm_nonneg (B (base B e))]

section Powers
variable {E : ProjectionValuedMeasure ℝ H} (L : BoundedRealization E)

theorem power_comp (a b : ℂ) (x z : H) :
    (∃ y, (x,y) ∈ (power L b).graph ∧ (y,z) ∈ (power L a).graph) ↔
    x ∈ (power L b).domain ∧ (x,z) ∈ (power L (a+b)).graph := by
  rw [← mem_product_graph_iff]
  have h : symbol a * symbol b = symbol (a+b) := by
    funext r
    simp [symbol,add_mul,Complex.exp_add]
  unfold PositivePowers.power
  rw [SpectralProductAndSumDomains.product_graph L (symbol_measurable _) (symbol_measurable _), h]

theorem power_reverse (a : ℂ) (x y : H) (h : (x,y) ∈ (power L a).graph) :
    (y,x) ∈ (power L (-a)).graph := by
  obtain ⟨U,_,hu⟩ := imaginary_group L
  have h0 := hu 0
  simp only [Complex.ofReal_zero, mul_zero] at h0
  have hx : (x,x) ∈ (power L (-a+a)).graph := by
    rw [neg_add_cancel,h0]
    rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨x,Submodule.mem_top⟩,rfl,U.at_zero x⟩
  obtain ⟨w,hw,_⟩ := (power L a).mem_graph_iff.mp h
  have hm : x ∈ (power L a).domain := by
    change (w : H) = x at hw
    exact hw ▸ w.property
  obtain ⟨z,hz,h'⟩ := (power_comp L (-a) a x x).mpr ⟨hm,hx⟩
  rwa [graph_unique hz h] at h'

theorem root_props :
    let B := power L (1/2)
    SymmetricSpec.selfAdjoint B ∧ (∀ x : B.domain, 0 ≤ (inner ℂ (x : H) (B x)).re) ∧
    productValue B B = power L 1 := by
  have he (r : ℝ) : symbol (1/2) r = ↑(Real.exp ((1/2) * Real.log r)) := by
    simp [symbol, logSymbol]
  have hr (r : ℝ) : (symbol (1/2) r).im = 0 := by rw [he]; rfl
  refine ⟨⟨measurableIntegral_dense L (symbol_measurable _),
    (measurableIntegral_selfAdjoint L (symbol_measurable _) hr).symm⟩,
    RealNonnegativeSpectralCalculus.PositivityWork.measurableIntegral_nonnegative L
      (symbol_measurable _) hr (fun r => by rw [he]; exact (Real.exp_pos _).le), ?_⟩
  have hg : (power L 1).domain ≤ (power L (1/2)).domain := by
    apply RealNonnegativeSpectralCalculus.ComplexCalculus.domain_growth L
      (symbol_measurable _) (symbol_measurable _)
    refine ⟨1,1,zero_le_one,zero_le_one,fun r => ?_⟩
    have hh : symbol 1 r = symbol (1/2) r ^ 2 := by
      rw [sq, symbol, symbol, ← Complex.exp_add]
      congr 1
      ring
    rw [hh,norm_pow]
    nlinarith [sq_nonneg (‖symbol (1/2) r‖ ^ 2 - 1)]
  apply (show Function.Injective (fun A : Operator ℂ H H => A.graph) from fun _ _ h =>
    le_antisymm (LinearPMap.le_graph_iff.mp h.le) (LinearPMap.le_graph_iff.mp h.ge))
  ext ⟨x,z⟩
  rw [mem_product_graph_iff,power_comp,show (1/2+1/2 : ℂ) = 1 by norm_num]
  refine and_iff_right_of_imp fun hx => hg ?_
  obtain ⟨w,hw,_⟩ := (power L 1).mem_graph_iff.mp hx
  change (w : H) = x at hw
  exact hw ▸ w.property
end Powers

omit [CompleteSpace H] in
theorem s_unique {x y z : H} (h : (x,y) ∈ S.graph) (k : (x,z) ∈ S.graph) : y = z := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  have e : u = v := Subtype.ext ((congrArg Prod.fst hu).trans (congrArg Prod.fst hv).symm)
  subst v
  exact congrArg Prod.snd (hu.symm.trans hv)

theorem extend_factor (B : Operator ℂ H H) (hb : DenseRange B)
    (hs : DenseRange S.act) (he : B.domain = S.domain)
    (hn : ∀ x : S.domain, ∀ y : B.domain, (x : H) = y → ‖S.act x‖ = ‖B y‖) :
    ∃ J, Factors S B J ∧ ∀ K, Factors S B K → K = J := by
  let e : S.domain →ₗ[ℂ] H := B.toFun.comp (Submodule.inclusion he.ge)
  have hd : DenseRange e := by
    apply Dense.mono _ (show Dense (Set.range B) from hb)
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x, he.le x.property⟩,rfl⟩
  have hh (x : S.domain) : ‖S.act x‖ = ‖e x‖ := hn x _ rfl
  let U := S.act.extendOfIsometry hd hh
  have hu (x : S.domain) : U (e x) = S.act x := S.act.extendOfIsometry_eq hd hh x
  have sur : Function.Surjective U := by
    intro y
    change y ∈ Set.range U
    exact U.isometry.isClosedEmbedding.isClosed_range.closure_eq ▸
      (show y ∈ closure (Set.range U) from closure_mono
        (show Set.range S.act ⊆ Set.range U from by
          rintro _ ⟨x,rfl⟩
          exact ⟨e x,hu x⟩) (hs y))
  let J := LinearIsometryEquiv.ofSurjective U sur
  have hj (x : S.domain) : J (e x) = S.act x := hu x
  refine ⟨J,?_,?_⟩
  · intro x y
    rw [LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨u,h,k⟩
      change B u = y at k
      subst y
      exact ⟨⟨u,he.le u.property⟩,Prod.ext h (hj _).symm⟩
    · rintro ⟨u,h⟩
      exact ⟨⟨u,he.ge u.property⟩,congrArg Prod.fst h,
        J.injective ((hj u).trans (congrArg Prod.snd h))⟩
  · intro K hk
    ext y
    refine hd.induction_on y (isClosed_eq K.continuous J.continuous) ?_
    intro x
    rw [hj]
    exact s_unique S ((hk x _).mp (B.mem_graph ⟨x,he.ge x.property⟩)) ⟨x,rfl⟩

theorem factor_adj (B : Operator ℂ H H) (hb : SymmetricSpec.selfAdjoint B)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hf : Factors S B J) (x y : H) :
    S.adj x y ↔ (J.symm x,y) ∈ B.graph := by
  obtain ⟨x,rfl⟩ := J.surjective x
  rw [J.symm_apply_apply]
  have eq : B.adjoint = B := hb.2.symm
  refine Iff.trans ?_ (show (x,y) ∈ B.adjoint.graph ↔ _ by rw [eq])
  rw [adjoint_graph_iff B hb.1]
  constructor
  · intro h u
    obtain ⟨v,hv⟩ := (hf _ _).mp (B.mem_graph u)
    have hv1 : (v : H) = u := congrArg Prod.fst hv
    have hv2 : S.act v = J (B u) := congrArg Prod.snd hv
    have t := h v
    rw [hv1,hv2,IndexGeometry.AN10.PositivePowers.anti_inner,
      ← inner_conj_symm (𝕜 := ℂ) (x := (u : H)) (y := y)] at t
    exact (star_injective (R := ℂ)) t
  · intro h v
    obtain ⟨w,hw⟩ := J.surjective (S.act v)
    obtain ⟨u,hu,ku⟩ := B.mem_graph_iff.mp ((hf v w).mpr ⟨v,Prod.ext rfl hw.symm⟩)
    change (u : H) = v at hu
    change B u = w at ku
    rw [← hw,← ku,← hu,IndexGeometry.AN10.PositivePowers.anti_inner,h]
    exact inner_conj_symm _ _

theorem product_inj (A : Operator ℂ H H) (hd : Dense (A.domain : Set H))
    (hi : Function.Injective A) : Function.Injective (adjointProduct A) := by
  intro x y h
  have hz : adjointProduct A (x-y) = 0 := by rw [LinearPMap.map_sub,h,sub_self]
  have t := product_inner A hd (x-y) (base A (x-y))
  rw [hz,inner_zero_right] at t
  have eq := hi ((inner_self_eq_zero.mp t.symm).trans A.map_zero.symm)
  exact sub_eq_zero.mp (Subtype.ext (congrArg (fun u : A.domain => (u : H)) eq))

theorem product_graph_anti (hd : Dense (S.domain : Set H)) (x z : H) :
    (x,z) ∈ (adjointProduct (linearize S C)).graph ↔ ∃ y, (x,y) ∈ S.graph ∧ S.adj y z := by
  rw [adjointProduct,mem_product_graph_iff]
  constructor
  · rintro ⟨w,h,k⟩
    obtain ⟨y,rfl⟩ := C.surjective w
    exact ⟨y,(lin_graph S C x y).mp h,(lin_adj S C hd y z).mp k⟩
  · rintro ⟨y,h,k⟩
    exact ⟨C y,(lin_graph S C x y).mpr h,(lin_adj S C hd y z).mpr k⟩

theorem resolvent (A : Operator ℂ H H) (hd : Dense (A.domain : Set H)) (hc : A.IsClosed) :
    ∃ R : H →L[ℂ] H, R.IsPositive ∧
    (∀ x y, (x,y) ∈ (adjointProduct A).graph ↔ R (x+y) = x) ∧
    Set.range (CFC.sqrt R : H →L[ℂ] H) = (A.domain : Set H) := by
  obtain ⟨R,hp,_,_,hr,hl,_,_,he,_⟩ := boundedTransform A hd hc
  refine ⟨R,hp,?_,he⟩
  intro x y
  constructor
  · intro h
    obtain ⟨v,hv,kv⟩ := (adjointProduct A).mem_graph_iff.mp h
    change (v : H) = x at hv
    change adjointProduct A v = y at kv
    subst x y
    exact hl v
  · intro h
    obtain ⟨hv,kv⟩ := hr (x+y)
    let v : (adjointProduct A).domain := ⟨_,hv⟩
    exact ((adjointProduct A).mem_graph_iff).mpr ⟨v,h,
      add_left_cancel (show x + adjointProduct A v = x+y from by
        calc
          _ = R (x+y) + adjointProduct A v := by rw [h]
          _ = _ := kv)⟩

section Involution
variable (B : Operator ℂ H H) (hb : SymmetricSpec.selfAdjoint B)
  (bp : ∀ x : B.domain, 0 ≤ (inner ℂ (x : H) (B x)).re)
include hb

theorem symmetric_graph {x y z w : H} (h : (x,y) ∈ B.graph) (k : (z,w) ∈ B.graph) :
    inner ℂ y z = inner ℂ x w := by
  have e : B.adjoint = B := hb.2.symm
  obtain ⟨u,hu,ku⟩ := B.mem_graph_iff.mp k
  change (u : H) = z at hu
  change B u = w at ku
  subst z w
  exact ((adjoint_graph_iff B hb.1 x y).mp (e.symm ▸ h) u).symm

include bp in
theorem positive_graph {x y : H} (h : (x,y) ∈ B.graph) :
    0 ≤ (inner ℂ x y).re := by
  obtain ⟨u,hu,ku⟩ := B.mem_graph_iff.mp h
  change (u : H) = x at hu
  change B u = y at ku
  subst x y
  exact bp u

open private FourVolumeAnalysis.AN09.denseAdjointOfInjective from
  MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.GraphRoot

include bp in
/-- The off-diagonal operator T = B(1+B²)⁻¹ is positive with dense range.
Its square is R(1-R), where R is the resolvent of B² at -1. -/
theorem middle (bi : Function.Injective B) :
    ∃ R T : H →L[ℂ] H, T.IsPositive ∧ DenseRange T ∧
      (∀ x, (R x,T x) ∈ B.graph) ∧ (∀ x, (T x,x - R x) ∈ B.graph) ∧
      (∀ x y, (x,y) ∈ (productValue B B).graph → R (x+y) = x) ∧
      ∀ x, T (T x) = R (x - R x) := by
  obtain ⟨bc,eq,_⟩ := UnboundedSpectral.spectral B hb
  obtain ⟨R,rp,ri,_,hr,hl,_,sq,_,U,hu,_⟩ := boundedTransform B hb.1 bc
  rw [eq] at hr hl
  let Q : H →L[ℂ] H := CFC.sqrt R
  let T := U.comp Q
  have h1 (x : H) : (R x,T x) ∈ B.graph := by
    obtain ⟨hx,h⟩ := hu (Q x)
    have e : Q (Q x) = R x := by
      change (Q * Q) x = R x
      rw [← pow_two, show Q^2 = R from sq]
    exact B.mem_graph_iff.mpr ⟨⟨_,hx⟩,e,h.symm⟩
  have h2 (x : H) : (T x,x - R x) ∈ B.graph := by
    obtain ⟨hx,h⟩ := hr x
    let v : (productValue B B).domain := ⟨R x,hx⟩
    have he : productValue B B v = x - R x := eq_sub_of_add_eq' h
    have hg := (productValue B B).mem_graph v
    rw [he,mem_product_graph_iff] at hg
    obtain ⟨w,hw,kw⟩ := hg
    rwa [graph_unique hw (h1 x)] at kw
  have symm (x y : H) : inner ℂ (T x) y = inner ℂ x (T y) := by
    have h := symmetric_graph B hb (h2 x) (h2 y)
    rw [inner_sub_left,inner_sub_right] at h
    rw [symmetric_graph B hb (h1 x) (h1 y)] at h
    exact (sub_left_inj.mp h).symm
  have tp : T.IsPositive := by
    refine ⟨symm, fun x => ?_⟩
    change 0 ≤ (inner ℂ (T x) x).re
    have h := positive_graph B hb bp (h2 x)
    rw [inner_sub_right,Complex.sub_re,symmetric_graph B hb (h1 x) (h1 x)] at h
    exact le_trans (positive_graph B hb bp (h1 x)) (sub_nonneg.mp h)
  have ti : Function.Injective T := by
    intro x y h
    obtain ⟨u,a,b⟩ := B.mem_graph_iff.mp (h1 x)
    obtain ⟨v,c,d⟩ := B.mem_graph_iff.mp (h1 y)
    have e := bi (b.trans (h.trans d.symm))
    exact ri (a.symm.trans ((congrArg Subtype.val e).trans c))
  have td := FourVolumeAnalysis.AN09.denseAdjointOfInjective T ti
  rw [tp.isSelfAdjoint.adjoint_eq] at td
  refine ⟨R,T,tp,td,h1,h2,?_,?_⟩
  · intro x y h
    obtain ⟨v,hv,kv⟩ := (productValue B B).mem_graph_iff.mp h
    change (v : H) = x at hv
    change productValue B B v = y at kv
    subst x y
    exact hl v
  · intro x
    apply ext_inner_left ℂ
    intro y
    rw [← symm, symmetric_graph B hb (h1 y) (h2 x),rp.inner_left_eq_inner_right]

omit hb in
theorem commute_root (T : H →L[ℂ] H) (tp : T.IsPositive) (J : H ≃ₗᵢ⋆[ℂ] H)
    (h : ∀ x, T (T (J x)) = J (T (T x))) (x : H) : T (J x) = J (T x) := by
  let V := (J.toContinuousLinearEquiv.arrowCongrSL J.toContinuousLinearEquiv) T
  have hv (y : H) : V (J y) = J (T y) := by
    change J (T (J.symm (J y))) = _
    rw [J.symm_apply_apply]
  have vp : V.IsPositive := by
    constructor
    · intro a b
      obtain ⟨a,rfl⟩ := J.surjective a
      obtain ⟨b,rfl⟩ := J.surjective b
      change inner ℂ (V (J a)) (J b) = inner ℂ (J a) (V (J b))
      rw [hv,hv,IndexGeometry.AN10.PositivePowers.anti_inner,
        IndexGeometry.AN10.PositivePowers.anti_inner,tp.inner_left_eq_inner_right]
    · intro a
      obtain ⟨a,rfl⟩ := J.surjective a
      change 0 ≤ (inner ℂ (V (J a)) (J a)).re
      rw [hv,IndexGeometry.AN10.PositivePowers.anti_inner]
      exact tp.re_inner_nonneg_left a
  have he : V ^ 2 = T ^ 2 := by
    ext y
    obtain ⟨y,rfl⟩ := J.surjective y
    rw [sq,sq]
    change V (V (J y)) = T (T (J y))
    rw [hv,hv,h]
  have eq : T = V := by
    rw [← CFC.sqrt_sq T (ContinuousLinearMap.nonneg_iff_isPositive.mpr tp),
      ← he,CFC.sqrt_sq V (ContinuousLinearMap.nonneg_iff_isPositive.mpr vp)]
  exact (congrArg (fun A : H →L[ℂ] H => A (J x)) eq).trans (hv x)

include bp in
theorem involution (bi : Function.Injective B) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hf : Factors S B J) (hs : ∀ x y, (x,y) ∈ S.graph ↔ (y,x) ∈ S.graph) :
    Function.Involutive J ∧
    (∀ x y, (x,y) ∈ (productValue B B).graph ↔ (J y,J x) ∈ (productValue B B).graph) := by
  have ha (x y : H) : S.adj x y → S.adj y x := by
    intro h u
    obtain ⟨v,hv⟩ := (hs u (S.act u)).mp ⟨u,rfl⟩
    have e : (v : H) = S.act u := congrArg Prod.fst hv
    have k : S.act v = u := congrArg Prod.snd hv
    have t := h v
    rw [e,k] at t
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) t.symm
  have hd (x z : H) (h : (x,z) ∈ (productValue B B).graph) :
      (J z,J x) ∈ (productValue B B).graph := by
    rw [mem_product_graph_iff] at h ⊢
    obtain ⟨y,h,k⟩ := h
    have t := (hf (J z) (J.symm y)).mpr (by
      rw [J.apply_symm_apply]
      exact (hs _ _).mp ((hf _ _).mp k))
    have l := (factor_adj S B hb J hf y (J x)).mp (ha _ _ ((factor_adj S B hb J hf (J x) y).mpr
      (by rw [J.symm_apply_apply]; exact h)))
    exact ⟨_,t,l⟩
  obtain ⟨R,T,tp,td,h1,h2,hr,ht⟩ := middle B hb bp bi
  have rj (x : H) : R (J x) = J (x - R x) := by
    have t := hr _ _ (hd _ _ ((mem_product_graph_iff B B _ _).mpr ⟨_,h1 x,h2 x⟩))
    rwa [← map_add,sub_add_cancel] at t
  -- The swap exchanges R and 1-R, hence fixes T² and its positive root T.
  have tj (x : H) : T (J x) = J (T x) := by
    apply commute_root T tp J _ x
    intro y
    rw [ht,ht,rj,← map_sub,sub_sub_cancel,rj,map_sub R]
  have ji : Function.Involutive J := by
    intro y
    refine td.induction_on y (isClosed_eq (J.continuous.comp J.continuous) continuous_id) ?_
    intro x
    have u := (hf _ _).mp (h1 (J x))
    rw [rj,tj] at u
    exact s_unique S u ((hs _ _).mp ((hf _ _).mp (h2 x)))
  refine ⟨ji,fun x y => ⟨hd x y,fun h => ?_⟩⟩
  simpa only [ji x,ji y] using hd _ _ h
end Involution

theorem same_domain (A B : Operator ℂ H H)
    (hd : Dense (A.domain : Set H)) (hc : A.IsClosed) (bc : B.IsClosed)
    (he : adjointProduct A = adjointProduct B) (bd : Dense (B.domain : Set H)) :
    A.domain ≤ B.domain := by
  intro x hx
  obtain ⟨y,hy,_⟩ := graph_norm A B hd hc bc he bd ⟨x,hx⟩
  change (y : H) = x at hy
  exact hy ▸ y.property

theorem polar : Spec.polar.{u} := by
  intro H _ _ _ S hd hc hi hs
  obtain ⟨C⟩ := exists_anti (H := H)
  let A := linearize S C
  have ad : Dense (A.domain : Set H) := hd
  have ac : A.IsClosed := by
    change IsClosed ((linearize S C).graph : Set (H × H))
    rw [← coord_image]
    exact (coord C).isClosedMap _ hc
  have ai : Function.Injective A := fun _ _ h => hi (C.injective h)
  let D := adjointProduct A
  have ds : SymmetricSpec.selfAdjoint D :=
    ⟨product_dense A ad ac,product_selfAdjoint A ad ac⟩
  have dp : ∀ x : D.domain, 0 ≤ (inner ℂ (x : H) (D x)).re := product_nonnegative A ad
  have di := product_inj A ad ai
  obtain ⟨E,L,hl,h0,_,_,_,ho,_⟩ := PositivePowers.calculus D ds dp di
  let B := power L (1/2)
  let I := power L (-(1/2))
  obtain ⟨hb,bp,bs⟩ := root_props L
  have bb : productValue B B = D := bs.trans ho
  have bc := (UnboundedSpectral.spectral B hb).1
  have he : adjointProduct A = adjointProduct B := by
    change D = productValue B.adjoint B
    rw [show B.adjoint = B from hb.2.symm,bb]
  have dom : B.domain = S.domain :=
    le_antisymm (same_domain B A hb.1 bc ac he.symm ad) (same_domain A B ad ac bc he hb.1)
  have hn (x : S.domain) (y : B.domain) (h : (x : H) = y) : ‖S.act x‖ = ‖B y‖ := by
    obtain ⟨z,hz,k⟩ := graph_norm A B ad ac bc he hb.1 x
    have e : z = y := Subtype.ext (hz.trans h)
    subst z
    exact (C.norm_map (S.act x)).symm.trans k.symm
  have rev (x y : H) : (x,y) ∈ I.graph ↔ (y,x) ∈ B.graph := by
    refine ⟨fun h => ?_,power_reverse L _ _ _⟩
    simpa only [neg_neg] using power_reverse L (-(1/2)) x y h
  have br : DenseRange B := by
    have iden : Dense (I.domain : Set H) := measurableIntegral_dense L (symbol_measurable _)
    apply Dense.mono _ iden
    intro x hx
    obtain ⟨v,_,k⟩ := B.mem_graph_iff.mp ((rev x _).mp (I.mem_graph ⟨x,hx⟩))
    exact ⟨v,k⟩
  have bi : Function.Injective B := by
    intro x y h
    have k := (rev _ _).mpr (B.mem_graph x)
    rw [h] at k
    exact Subtype.ext (graph_unique k ((rev _ _).mpr (B.mem_graph y)))
  obtain ⟨J,hf,hj⟩ := extend_factor S B br hs dom hn
  obtain ⟨R,rp,rr,rd⟩ := resolvent A ad ac
  have ha := factor_adj S B hb J hf
  refine ⟨D,E,L,J,R,product_graph_anti S C hd,ds,dp,di,hl,h0,rp,rr,hb,bp,bb,
    dom,rd,hn,hf,hj,rev,?_,ha,?_⟩
  · intro x y
    rw [rev,hf,J.apply_symm_apply]
  · intro h
    obtain ⟨ji,jd⟩ := involution S B hb bp bi J hf h
    refine ⟨ji,by rw [← bb]; exact jd,?_⟩
    intro x y
    have j (z : H) : J.symm z = J z := J.injective ((J.apply_symm_apply z).trans (ji z).symm)
    rw [ha,rev,hf,hf,j x,j y]
    exact h _ _

end IndexGeometry.AN10.Antilinear
