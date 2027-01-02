import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalTriple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolTriples

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec IndexGeometry.TOP05.BundleKSpec
open IndexGeometry.GEO12.SymbolSpec IndexGeometry.GEO12.Support.SymbolTriples
open scoped unitInterval Topology ContDiff
namespace IndexGeometry.GEO12.LocalTriple
open LocalTripleSpec
set_option maxHeartbeats 1200000
variable {M : Manifold} (D : SymbolSpec.Model M)

theorem openDomain : LocalTripleSpec.openDomain := by
  intro M hm D U ho
  obtain ⟨ht,hc,_,_,j,hj,hr,he,_⟩ := comparison hm D
  have h := (ho.preimage (Transport.proj_cont D.V)).isOpenEmbedding_subtypeVal
  refine ⟨ht,hc,h.locallyCompactSpace,j ∘ Subtype.val,hj.comp h,?_,fun y => he y.val⟩
  have e (p : D.V.Total) : πd D (j p) = D.V.proj p := by
    change D.V.proj (j p).val = _
    rw [he]
    rfl
  rw [← hr]
  ext p
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y.val,rfl⟩,show πd D (j y.val) ∈ U by rw [e]; exact y.property⟩
  · rintro ⟨⟨v,rfl⟩,hv⟩
    change πd D (j v) ∈ U at hv
    rw [e] at hv
    exact ⟨⟨v,hv⟩,rfl⟩

lemma buffer [CompactSpace M] {K U : Set M} (hk : IsCompact K) (ho : IsOpen U)
    (hs : K ⊆ U) :
    ∃ (L : Set M) (f : M → ℝ), IsCompact L ∧ K ⊆ interior L ∧ L ⊆ U ∧
      ScalarOn M Set.univ f ∧ Set.range f ⊆ Set.Icc 0 1 ∧ (∀ x ∈ K, f x = 1) ∧
      ∀ x ∉ L, f x = 0 := by
  obtain ⟨V,hv,hkv,hvu⟩ := normal_exists_closure_subset hk.isClosed ho hs
  obtain ⟨f,hf,hr,he,h1⟩ := exists_contMDiff_support_eq_eq_one_iff M.model
    (n := ⊤) hv hk.isClosed hkv
  refine ⟨closure V,f,isClosed_closure.isCompact,hkv.trans
    (interior_maximal subset_closure hv),hvu,hf.contMDiffOn,hr,fun x h => (h1 x).mp h,?_⟩
  intro x hx
  by_contra hn
  exact hx (subset_closure (he ▸ (show x ∈ Function.support f from hn) : x ∈ V))

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
  {E : B M} {G : PlaneBundle ℂ X} {c : C(Ball D,X)} {W : Set X} {n : ℕ}

def readFrame (l : Identification (single E) (single G) (πd D) c)
    (r : Identification (single G) (single (trivial X n)) (inc W) (inc W))
    (q : C(Z,Ball D)) (h : ∀ z, c (q z) ∈ W) :
    Identification (single E) (single (trivial M n)) ((πd D).comp q) ((πd D).comp q) where
  e z := (l.e (q z)).trans (r.e ⟨_,h z⟩)
  cont := by
    intro T _ b v hv
    let p : C(Z,W) := ⟨_, (c.continuous.comp q.continuous).subtype_mk h⟩
    let a := ((πd D).comp q).comp b
    let d := (c.comp q).comp b
    exact (BundleGroup.trivialGood n a a.continuous _).mpr
      ((BundleGroup.trivialGood n d d.continuous _).mp
        (r.cont (p.comp b) _ (l.cont (q.comp b) v hv)))
  back := by
    intro T _ b v hv
    let p : C(Z,W) := ⟨_, (c.continuous.comp q.continuous).subtype_mk h⟩
    let a := ((πd D).comp q).comp b
    let d := (c.comp q).comp b
    exact l.back (q.comp b) _ (r.back (p.comp b) v
      ((BundleGroup.trivialGood n d d.continuous _).mpr
        ((BundleGroup.trivialGood n a a.continuous _).mp hv)))

lemma diskTransport [CompactSpace (Ball D)] [T2Space D.V.Total]
    (c : C(Ball D,X)) (G : PlaneBundle ℂ X) :
    ∃ E : B M, Nonempty (Identification (single E) (single G) (πd D) c) := by
  obtain ⟨E,⟨l⟩⟩ := descend D (Presented.atom (G.pullback c))
  refine ⟨E,⟨⟨fun p => (l.e p).symm,?_,?_⟩⟩⟩
  · intro T _ b v hv
    exact (Transport.pull_cont G c _ b.continuous _).mp (l.back b v hv)
  · intro T _ b v hv
    exact l.cont b v ((Transport.pull_cont G c _ b.continuous v).mpr hv)

theorem arrange : LocalTripleSpec.arrange := by
  intro M hm D U ho Y _ _ _ j hj hr z
  let := hm.1
  obtain ⟨ht,hb⟩ := compactPair D
  obtain ⟨c,ci,co⟩ := TOP05.Support.collapseOpen j hj
  obtain ⟨G,hg⟩ := @TOP05.Support.reducedForm (OnePoint Y) inferInstance inferInstance
    inferInstance OnePoint.infty z
  obtain ⟨W,hw,hi,⟨r⟩⟩ := TOP05.Support.frameNear G OnePoint.infty
  obtain ⟨E,⟨l⟩⟩ := diskTransport D c G
  let K := πd D '' (c ⁻¹' W)ᶜ
  have hk : IsCompact K :=
    (hw.preimage c.continuous).isClosed_compl.isCompact.image (πd D).continuous
  have good (p) (h : πd D p ∉ K) : c p ∈ W :=
    by_contra fun hn => h ⟨p,hn,rfl⟩
  have ks : K ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    by_contra h
    have e := co p (by rw [hr]; exact fun a => h a.2)
    exact hp (show c p ∈ W from e.symm ▸ hi)
  obtain ⟨L,f,hl,hkl,hlu,hf,hf',h1,h0⟩ := buffer hk ho ks
  let g : C(M,I) := ⟨fun x => ⟨f x,hf' (Set.mem_range_self x)⟩,
    (contMDiffOn_univ.mp hf).continuous.subtype_mk _⟩
  let t : C(Ball D × I,I) :=
    ⟨fun a => unitInterval.symm (a.2 * unitInterval.symm (g (πd D a.1))),by fun_prop⟩
  let q : C(Ball D × I,Ball D) :=
    (contraction D).comp (ContinuousMap.fst.prodMk t)
  have q0 (p) : q (p,0) = p := by
    change contraction D (p,unitInterval.symm (0 * _)) = p
    rw [zero_mul,unitInterval.symm_zero,end_eq]
  have q1 (p) (hp : πd D p ∈ K) (s) : q (p,s) = p := by
    have e : g (πd D p) = 1 := Subtype.ext (h1 _ hp)
    change contraction D (p,unitInterval.symm (s * unitInterval.symm (g (πd D p)))) = p
    rw [e,unitInterval.symm_one,mul_zero,unitInterval.symm_zero,end_eq]
  have qout (p) (hp : πd D p ∉ L) : q (p,1) = zero D (πd D p) := by
    have e : g (πd D p) = 0 := Subtype.ext (h0 _ hp)
    change contraction D (p,unitInterval.symm (1 * unitInterval.symm (g (πd D p)))) = _
    rw [e,unitInterval.symm_zero,one_mul,unitInterval.symm_one,start_eq]
  have collar (p) (hp : p ∈ edge D L) (s) : c (q (p,s)) ∈ W := by
    by_cases h : πd D p ∈ K
    · rw [q1 p h s,co p (by
        rw [hr]
        exact fun a => hp.elim a.1 (fun b => b (interior_subset (hkl h))))]
      exact hi
    exact good _ h
  let d := q.comp (endpoint _ 1)
  let m := d.comp (inc (edge D L))
  let a := (zero D).comp (inc Lᶜ)
  have ha (x : ↥(Lᶜ)) : c (a x) ∈ W :=
    good _ (fun h => x.property (interior_subset (hkl h)))
  refine ⟨⟨L,hl,hlu,G,_,hg,W,hw,hi,r,c.comp q,?_,?_,?_,collar,E,
    ⟨fun p => l.e (d p),?_,?_⟩,readFrame D l r m (fun p => collar _ p.property 1),
    fun _ _ => rfl,readFrame D l r a ha,?_⟩⟩
  · intro y
    exact (congrArg c (q0 _)).trans (ci y)
  · intro p hp
    exact (congrArg c (q0 _)).trans (co _ hp)
  · intro p hp s
    apply co
    rw [hr]
    exact fun h => hp h.2
  · intro T _ b v hv
    exact l.cont (d.comp b) v hv
  · intro T _ b v hv
    exact l.back (d.comp b) v hv
  · intro p hp
    change (l.e (q (p,1))).trans (r.e ⟨_,collar p (Or.inr hp) 1⟩) =
      (l.e (zero D (πd D p))).trans (r.e ⟨_,ha ⟨_,hp⟩⟩)
    have eq (x y : Ball D) (hx : c x ∈ W) (hy : c y ∈ W) (e : x = y) :
        HEq ((l.e x).trans (r.e ⟨_,hx⟩)) ((l.e y).trans (r.e ⟨_,hy⟩)) := by
      subst y
      rfl
    exact eq_of_heq (eq _ _ (collar p (Or.inr hp) 1) (ha ⟨_,hp⟩) (qout p hp))

-- analytic part
open JointExpansions.AN19 TopologicalSpace Psi
variable {n p q : ℕ} {U : Opens (JointExpansions.AN19.E n)} {m : ℝ}

lemma localSub {K L : Kernel U} (hk : IsClassicalPsi m K) (hl : IsClassicalPsi m L)
    (x) (hx : x ∈ U) :
    ∃ V : Opens (JointExpansions.AN19.E n), x ∈ V ∧ ∃ a b : Sym n,
      HasLocalLeftSymbol V m (K-L) (a-b) ∧ ∃ χ f g,
      ClassicalExpansion V m (a-b) χ (f-g) ∧
      ∀ ξ, Change.PrincipalAt K m x ξ (f 0 (x,ξ)) ∧ Change.PrincipalAt L m x ξ (g 0 (x,ξ)) := by
  obtain ⟨V,hv,a,ha,χ,f,hf⟩ := hk.2 x hx
  obtain ⟨W,hw,b,hb,ψ,g,hg⟩ := hl.2 x hx
  have F := Change.expansion_mono hf (inf_le_left (b := W))
  have G := C01_01.change_cutoff (Change.expansion_mono hg (inf_le_right (a := V))) F.2.1
  have h := MicrolocalInverse.leftSub (Change.left_mono ha (inf_le_left (b := W)))
    (Change.left_mono hb inf_le_right)
  rw [max_self] at h
  refine ⟨V ⊓ W,⟨hv,hw⟩,a,b,h,χ,f,g,?_,fun ξ =>
    ⟨⟨V,a,f 0,hv,ha,⟨χ,f,hf,fun _ _ _ _ => rfl⟩,rfl⟩,
     ⟨W,b,g 0,hw,hb,⟨ψ,g,hg,fun _ _ _ _ => rfl⟩,rfl⟩⟩⟩
  refine ⟨ProperCalculus.symbol_sub F.1 G.1 le_rfl le_rfl,F.2.1,?_,?_⟩
  · intro j
    refine ⟨?_,(F.2.2.1 j).2.sub (G.2.2.1 j).2⟩
    intro y hy ξ hξ r hr
    simp only [Pi.sub_apply,(F.2.2.1 j).1 y hy ξ hξ r hr,
      (G.2.2.1 j).1 y hy ξ hξ r hr,smul_sub]
  · intro N hn
    apply PositiveSquare.symbol_congr
      (ProperCalculus.symbol_sub (F.2.2.2 N hn) (G.2.2.2 N hn) le_rfl le_rfl)
    intro y hy ξ
    simp only [remainderSym,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    abel

lemma subLeading {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
    {K L : BundleKernel B R} {a b} (hk : ClassicalKernel m K) (hl : ClassicalKernel m L)
    (ha : Leading m K a) (hb : Leading m L b) :
    ClassicalKernel m (MicrolocalInverse.difference K L) ∧
    ∃ c, Leading m (MicrolocalInverse.difference K L) c ∧
      ∀ i x, x ∈ patch A i → ∀ ξ, ξ ≠ 0 → c i (x,ξ) = a i (x,ξ) - b i (x,ξ) := by
  have hp : IsBundlePsi m K := ⟨hk.1, fun i u v => (hk.2 i u v).1⟩
  have hq : IsBundlePsi m L := ⟨hl.1, fun i u v => (hl.2 i u v).1⟩
  have d := MicrolocalInverse.bundlePsiDifference hp hq
  have hd : ClassicalKernel m (MicrolocalInverse.difference K L) := by
    refine ⟨d.1,fun i u v => ⟨d.2 i u v,?_⟩⟩
    intro x hx
    obtain ⟨V,hV,s,t,h,χ,f,g,e,_⟩ := localSub (hk.2 i u v) (hl.2 i u v) x hx
    exact ⟨V,hV,s-t,h,χ,f-g,e⟩
  obtain ⟨c,hc⟩ := BundleCalculus.principal_conditional hd
  refine ⟨hd,c,hc,?_⟩
  intro i x hx ξ hξ
  ext u v
  obtain ⟨V,hV,s,t,h,χ,f,g,e,r⟩ := localSub (hk.2 i u v) (hl.2 i u v) x hx
  have he := (hc.2 i x hx ξ hξ u v ((f-g) 0 (x,ξ))).mp
    ⟨V,s-t,(f-g) 0,hV,h,⟨χ,f-g,e,fun _ _ _ _ => rfl⟩,rfl⟩
  exact he.symm.trans (congrArg₂ (· - ·) ((ha.2 i x hx ξ hξ u v _).mp (r ξ).1)
    ((hb.2 i x hx ξ hξ u v _).mp (r ξ).2))

open LocalCalculus Psi.Summand

lemma principalSub {D T : SmoothBundle M ℂ} (hM : Closed M) {P Q : Action D T}
    {a b s : Psi.Symbol D T} (hp : PrincipalSymbol m P a) (hq : PrincipalSymbol m Q b)
    (he : ∀ x ξ, ξ ≠ 0 → s x ξ = a x ξ - b x ξ) :
    PrincipalSymbol m (P-Q) s := by
  obtain ⟨C,K,f,hP,hK,hf,ha⟩ := hp
  obtain ⟨L,g,hQ,hL,hg,hb⟩ := presentSymbol C LocalCalculus.transport hM hq
  obtain ⟨hd,c,hc,eq⟩ := subLeading hK hL hf hg
  refine ⟨C,_,c,actsDifference C hP hQ,hd,hc,?_⟩
  intro i x hi ξ hn v
  rw [he x ξ hn,LinearMap.sub_apply,map_sub,ha i x hi ξ hn,hb i x hi ξ hn]
  have e := eq i _ ((C.atlas.chart i).map_source hi) _ (covector_ne C i hn)
  unfold covector at e
  rw [e,map_sub,LinearMap.sub_apply]

lemma project_fixed {D : Psi.Summand M} {x : M} (v : D.fiber x) :
    D.project x v.val = v := Subtype.ext (sub_eq_zero.mp v.property)

lemma section_fixed {D : Psi.Summand M} (s : D.sections) : D.proj s.val = s :=
  Subtype.ext (sub_eq_zero.mp s.property)

theorem cutoff : LocalTripleSpec.cutoff := by
  intro M hm U K ho hk hs D T sym b P _ hp hd he
  let := hm.1
  obtain ⟨L,f,hl,hkl,hlu,hf,_,h1,h0⟩ := buffer hk ho hs
  let g : M → ℂ := fun x => f x
  have cg : ScalarOn M Set.univ g := Complex.ofRealCLM.contMDiff.comp_contMDiffOn hf
  have sg : tsupport g ⊆ L := closure_minimal (fun x hx => by
    by_contra h
    exact hx (by simp [g,h0 x h])) hl.isClosed
  obtain ⟨A,hA,hR⟩ := Quantize.localized hm hd g g cg cg
  have hQ : PrincipalSymbol 0 (extendOp P - A) (extendSym sym) := by
    apply principalSub hm hp hA
    intro x ξ hn
    ext v : 1
    change (sym x ξ (D.project x v)).val =
      (b x (D.project x v)).val - (g x * g x) •
        ((b x - sym x ξ) (D.project x v)).val
    by_cases h : x ∈ K
    · simp [g,h1 x h]
    · simp [he x h ξ hn]
  obtain ⟨hq,hq'⟩ := compression hm D T hQ
  have e : restrictSym D T (extendSym sym) = sym := by
    funext x ξ
    ext v : 1
    exact (project_fixed _).trans (congrArg (sym x ξ) (project_fixed v))
  rw [e] at hq
  refine ⟨L,compress D T A,_,hl,hkl,hlu,hq,?_,?_⟩
  · intro s x
    rw [hq',LinearMap.sub_apply,(compression hm D T hA).2]
    change T.p x (((extendOp P) s.val).val x - (A s.val).val x) = _
    rw [map_sub]
    change T.p x ((P (D.proj s.val)).val.val x) - _ = _
    rw [section_fixed,← T.point]
    exact congrArg (fun y : T.B.sections => y.val x - T.p x ((A s.val).val x))
      (show T.e.act (P s).val = (P s).val from sub_eq_zero.mp (P s).property)
  · intro s
    constructor
    · apply closure_minimal _ hl.isClosed
      intro x hx
      apply sg
      apply (hR s.val).1
      apply subset_closure
      intro h
      apply hx
      rw [(compression hm D T hA).2,show (A s.val).val x = 0 from h,map_zero]
    · intro h
      change T.proj (A s.val) = 0
      rw [(hR s.val).2 (h.mono_right sg),map_zero]

namespace MatrixModel
open scoped _root_.Manifold
abbrev V (r : ℕ) := Fin r → ℂ

abbrev flat (M : Manifold) (r : ℕ) : SmoothBundle M ℂ where
  rank := r
  fiber _ := V r
  patch _ := Set.univ
  opened _ := isOpen_univ
  covers _ := Set.mem_univ _
  coord _ _ := LinearEquiv.refl _ _
  transition := by intros; exact contMDiffOn_const

variable {r s : ℕ}
def multiplication (a : M → V r →L[ℂ] V s)
    (ha : ContMDiff M.model 𝓘(ℝ,V r →L[ℂ] V s) ∞ a) :
    DifferentialOperator (flat M r) (flat M s) 0 where
  act := {
    toFun u := ⟨fun x => a x (u.val x),by
      intro b i
      have h : ContMDiff M.model 𝓘(ℝ,V r) ∞ u.val :=
        contMDiff_pi_module_iff.mpr fun j => contMDiffOn_univ.mp
          (show ScalarOn M Set.univ (fun x => u.val x j) by
            simpa only [flat,Set.inter_univ,LinearEquiv.refl_apply] using u.property b j)
      let A : (V r →L[ℂ] V s) →ₗ[ℝ] (V r →L[ℝ] V s) :=
        ⟨⟨fun f => f.restrictScalars ℝ,fun _ _ => rfl⟩,fun _ _ => rfl⟩
      exact (contMDiff_pi_module_iff.mp
        ((A.toContinuousLinearMap.contMDiff.comp ha).clm_apply h) i).contMDiffOn⟩
    map_add' u v := Subtype.ext (funext fun x => (a x).map_add _ _)
    map_smul' c u := Subtype.ext (funext fun x => (a x).map_smul c _) }
  coeff _ x _ _ := LinearMap.toMatrix' (a x).toLinearMap
  smooth := by
    intro b k hk w i j
    let F : (V r →L[ℂ] V s) →ₗ[ℝ] ℂ :=
      ⟨⟨fun f => f (Pi.single j 1) i,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    exact (F.toContinuousLinearMap.contMDiff.comp ha).contMDiffOn
  formula := by
    intro b x hx u i
    simp only [zero_add,Finset.sum_range_one,Finset.univ_unique,Finset.sum_singleton,
      SymbolRules.jetZero hx.1.1]
    exact (congrFun (LinearMap.toMatrix'_mulVec (a x).toLinearMap (u.val x)) i).symm

lemma multiplication_symbol (a : M → V r →L[ℂ] V s)
    (ha : ContMDiff M.model 𝓘(ℝ,V r →L[ℂ] V s) ∞ a) (x : M) (ξ : Cotangent M x) :
    (multiplication a ha).symbol x ξ = (a x).toLinearMap := by
  have h : (multiplication a ha).symbolMatrix x ξ = LinearMap.toMatrix' (a x).toLinearMap := by
    ext i j
    simp [DifferentialOperator.symbolMatrix,multiplication,flat,RCLike.re_to_complex,
      RCLike.im_to_complex]
  unfold DifferentialOperator.symbol
  rw [h, Matrix.toLin'_toMatrix']
  rfl

variable {W : B M} (P : SymbolSpec.Summand W)

abbrev imageBundle : Psi.Summand M where
  B := flat M P.n
  e := multiplication (Base.proj P) (Base.smooth_proj P)
  point := by intros; rw [multiplication_symbol]; rfl
  idem := by
    intro x v
    rw [multiplication_symbol]
    change P.i x (P.r x (P.i x (P.r x v))) = P.i x (P.r x v)
    rw [P.left]

lemma image_proj (x : M) (v : V P.n) :
    ((imageBundle P).project x v).val = P.i x (P.r x v) := by
  change (multiplication (Base.proj P) (Base.smooth_proj P)).symbol x 0 v = _
  rw [multiplication_symbol]
  rfl

def coordinates : Coordinates W (imageBundle P) where
  P := P
  chart _ := LinearEquiv.refl _ _
  regular := by intros; exact contMDiffOn_const
  inverse := by intros; exact contMDiffOn_const
  iso x := {
    toFun v := (imageBundle P).project x (P.i x v)
    invFun v := P.r x v.val
    map_add' u v := by rw [map_add,map_add]
    map_smul' c v := by rw [map_smul,map_smul]; rfl
    left_inv v := by dsimp only; rw [image_proj,P.left,P.left]
    right_inv v := by
      dsimp only
      have e := image_proj P x v.val
      rw [project_fixed] at e
      rw [← e,project_fixed] }
  incl x v := by
    change ((imageBundle P).project x (P.i x v)).val = _
    rw [image_proj,P.left]
  proj x v := by
    change (imageBundle P).project x (P.i x (P.r x v)) = _
    rw [← image_proj,project_fixed]

end MatrixModel

namespace Rays
open scoped _root_.Manifold
open IndexGeometry.GEO12.Geometry (TangentField)
open Support.BundlePairs
open TOP05.Thom
variable {J : Type} [Fintype J] (X : J → TangentField M)
def length (v : J → ℝ) : ℝ := Real.sqrt (∑ j, (v j)^2)
def unit (v : J → ℝ) := (length v)⁻¹ • v
lemma positive {v : J → ℝ} (hv : v ≠ 0) : 0 < length v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩)

lemma unit_scale (v : J → ℝ) {r : ℝ} (hr : 0 < r) : unit (r • v) = unit v := by
  have e : length (r • v) = r * length v := by
    simp only [length,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]
  unfold unit
  rw [e,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

def Spans := ∀ x (η : Cotangent M x), (∀ j, η (X j x) = 0) → η = 0
def eval (x : M) (η : Cotangent M x) : J → ℝ := fun j => η (X j x)
omit [Fintype J] in
lemma eval_ne (sp : Spans X) {x} {η : Cotangent M x} (h : η ≠ 0) : eval X x η ≠ 0 :=
  fun e => h (sp x η (congrFun e))

def ray (p : S D) := D.dual (πs D p) (D.V.vector p.val.val)

lemma ray_ne (p : S D) : ray D p ≠ 0 := by
  intro e
  have h : ¬ nz D.V p.val.val := fun k => k ((D.dual _).injective (e.trans (map_zero _).symm))
  have t := norm_zero D.g _ h
  exact zero_ne_one (t.symm.trans p.property)

def record (p : S D) := unit (eval X (πs D p) (ray D p))

lemma record_cont (sp : Spans X) (hx : ∀ j, VectorFieldOn M Set.univ (X j)) :
    Continuous (record D X) := by
  have c : Continuous (fun p : S D => eval X (πs D p) (ray D p)) :=
    continuous_pi fun j => Approx.value_cont D _ (hx j)
  exact (Continuous.inv₀ (Continuous.sqrt (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp c).pow 2)) (fun p => (positive (eval_ne X sp (ray_ne D p))).ne')).smul c

lemma record_inj (sp : Spans X) (p q : S D) (h : πs D p = πs D q)
    (e : record D X p = record D X q) : p = q := by
  have hp := positive (eval_ne X sp (ray_ne D p))
  have hq := positive (eval_ne X sp (ray_ne D q))
  let a := length (eval X (πs D p) (ray D p))
  let b := length (eval X (πs D q) (ray D q))
  let r := a * b⁻¹
  have hr : 0 ≤ r := (mul_pos hp (inv_pos.mpr hq)).le
  have k : eval X (πs D p) (ray D p) = r • eval X (πs D q) (ray D q) := by
    unfold record unit at e
    exact (smul_inv_smul₀ hp.ne' _).symm.trans
      ((congrArg (a • ·) e).trans (smul_smul _ _ _))
  have same (v w : D.V.Total) (h : D.V.proj v = D.V.proj w)
      (k : eval X _ (D.dual _ (D.V.vector v)) = r • eval X _ (D.dual _ (D.V.vector w))) :
      v = scale D.V r w := by
    obtain ⟨n,⟨⟨x,hx⟩,u⟩⟩ := v
    obtain ⟨m,⟨⟨y,hy⟩,v⟩⟩ := w
    subst n m
    change x = y at h
    subst y
    have t : D.dual x u - r • D.dual x v = 0 := sp x _ fun j => sub_eq_zero.mpr (congrFun k j)
    rw [← map_smul] at t
    have := (D.dual x).injective (sub_eq_zero.mp t)
    subst u
    rfl
  have d := same p.val.val q.val.val h k
  have eq := congrArg (rad D) d
  rw [rad_scale D _ hr,show rad D p.val.val = 1 from
      (congrArg Real.sqrt p.property).trans Real.sqrt_one,
      show rad D q.val.val = 1 from (congrArg Real.sqrt q.property).trans Real.sqrt_one,mul_one] at eq
  rw [← eq] at d
  exact Subtype.ext (Subtype.ext (d.trans (congrArg Subtype.val (end_eq D q.val))))

end Rays

-- interpolation
open scoped _root_.Manifold
open Perturb
variable {J : Type} [Fintype J] (X : J → Geometry.TangentField M)

lemma approximate [CompactSpace M] {Z F : Type} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Z → M × (J → ℝ)) (ce : Continuous e) (a : Z → F) (ca : Continuous a)
    (eq : ∀ x y, e x = e y → a x = a y) {δ : ℝ} (hd : 0 < δ) :
    ∃ g : M × (J → ℝ) → F, ContMDiff (M.model.prod 𝓘(ℝ,J → ℝ)) 𝓘(ℝ,F) ∞ g ∧
      ∀ z, dist (g (e z)) (a z) < δ := by
  classical
  let r := Set.rangeFactorization e
  let v : Set.range e → F := fun x => a x.property.choose
  have ev (z) : v (r z) = a z := eq _ _ (r z).property.choose_spec
  have cr : Continuous r := ce.subtype_mk _
  have cv : Continuous v := (cr.isClosedMap.isQuotientMap cr
    (Set.rangeFactorization_surjective)).continuous_iff.mpr (ca.congr fun z => (ev z).symm)
  let : CompactSpace (Set.range e) := isCompact_iff_compactSpace.mp (isCompact_range ce)
  obtain ⟨g,cg,hg⟩ := Approx.interpolate (M := M) (L := J → ℝ) (inc (Set.range e))
    continuous_subtype_val Subtype.val_injective v (fun _ => 0) (fun _ => 1)
    cv continuous_const continuous_const (fun _ h => (one_ne_zero h).elim) hd
  refine ⟨g,cg,fun z => ?_⟩
  have h := hg (r z)
  rw [one_smul,zero_add,ev] at h
  exact h

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  {U : Set M} {j : Y → Ball D} {z : compactSupport 0 Y}
  (a : Arrangement D U j z)

def shrinkEdge {K L : Set M} (h : K ⊆ L) : C(edge D L,edge D K) :=
  ⟨fun p => ⟨p.val,p.property.imp_right (fun b c => b (h c))⟩,
    continuous_subtype_val.subtype_mk _⟩

def restrictIso {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    {E F : B M} {x : C(Z,M)} (u : Iso E F x) (f : C(Z',Z)) : Iso E F (x.comp f) where
  e p := u.e (f p)
  cont := by intro T _ b v hv; exact u.cont (f.comp b) v hv
  back := by intro T _ b v hv; exact u.back (f.comp b) v hv

def enlarge {L : Set M} (hl : IsCompact L) (hs : a.K ⊆ L) (hu : L ⊆ U) :
    Arrangement D U j z where
  K := L
  compact := hl
  sub := hu
  G := a.G
  n := a.n
  class_eq := a.class_eq
  W := a.W
  opened := a.opened
  infinity := a.infinity
  frame := a.frame
  H := a.H
  inside := a.inside
  outside := a.outside
  fixed := a.fixed
  collar p h := a.collar p (shrinkEdge D hs ⟨p,h⟩).property
  E := a.E
  transport := a.transport
  seam := restrictIso a.seam (shrinkEdge D hs)
  represents p := a.represents (shrinkEdge D hs p)
  exterior := restrictIso a.exterior
    (⟨fun x : ↥(Lᶜ) => ⟨x.val,fun k => x.property (hs k)⟩,continuous_subtype_val.subtype_mk _⟩ :
      C(↥(Lᶜ),↥(a.Kᶜ)))
  identity p h := a.identity p (fun k => h (hs k))

open Rays
variable {L N : Set M} (f : M → ℝ)
open Classical in
def tag (p : edge D L) : J → ℝ :=
  if h : p.val ∈ A D then f (foot D L p) • record D X ⟨p.val,h⟩ else 0

lemma tag_cont (sp : Spans X) (hx : ∀ j, VectorFieldOn M Set.univ (X j))
    (cf : Continuous f) (hn : IsClosed N) (hl : IsOpen L) (hs : N ⊆ L)
    (hf : ∀ x ∉ N, f x = 0) : Continuous (tag D X (L := L) f) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  let x := foot D L
  by_cases h : x p ∈ L
  · let V := x ⁻¹' L
    have hv : ∀ y : V, y.val.val ∈ A D :=
      fun y => y.val.property.resolve_right (fun k => k y.property)
    let b : C(V,S D) := ⟨fun y => ⟨_,hv y⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    apply ContinuousOn.continuousAt (s := V) _ ((hl.preimage x.continuous).mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (((cf.comp x.continuous).comp continuous_subtype_val).smul
      ((record_cont D X sp hx).comp b.continuous)).congr fun y => by
        change _ = tag D X f y.val
        rw [tag,dite_eq_left (hv y)]
        rfl
  · apply (continuousAt_const (y := (0 : J → ℝ))).congr
    filter_upwards [(hn.isOpen_compl.preimage x.continuous).mem_nhds (mt (@hs _) h)] with y hy
    unfold tag
    split
    · rw [hf (foot D L y) hy,zero_smul]
    · rfl

variable (P : SymbolSpec.Summand a.E) (Q : SymbolSpec.Summand (trivial M a.n))

lemma tag_eq (sp : Spans X) (hs : a.K ⊆ L) (h1 : ∀ x ∈ a.K, f x = 1)
    (p q : edge D L) (e : foot D L p = foot D L q) (h : tag D X f p = tag D X f q) :
    matrix P Q (restrictIso a.seam (shrinkEdge D hs)) p =
    matrix P Q (restrictIso a.seam (shrinkEdge D hs)) q := by
  by_cases hp : foot D L p ∈ a.K
  · have hq : foot D L q ∈ a.K := e ▸ hp
    have bp : p.val ∈ A D := p.property.resolve_right (fun k => k (hs hp))
    have bq : q.val ∈ A D := q.property.resolve_right (fun k => k (hs hq))
    rw [tag,dite_eq_left bp,tag,dite_eq_left bq,h1 _ hp,h1 _ hq,one_smul,one_smul] at h
    have d := record_inj D X sp ⟨_,bp⟩ ⟨_,bq⟩ e h
    rw [show p = q from Subtype.ext (congrArg (fun y : S D => y.val) d)]
  have hq : foot D L q ∉ a.K := e ▸ hp
  have extEq (y : edge D L) (hy : foot D L y ∉ a.K) :
      matrix P Q (restrictIso a.seam (shrinkEdge D hs)) y =
        matrix P Q a.exterior ⟨foot D L y,hy⟩ := by
    ext v : 1
    change Q.i _ (a.seam.e ⟨y.val,Or.inr hy⟩ (P.r _ v)) = _
    rw [a.identity y.val hy]
    rfl
  exact (extEq p hp).trans ((congrArg (matrix P Q a.exterior)
    (Subtype.ext e)).trans (extEq q hq).symm)

abbrev homBase (K : Set M) := (foot D K).comp (ContinuousMap.fst : C(edge D K × I,edge D K))

structure Approximation where
  cut : M → ℝ
  smooth : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ cut
  off : ∀ x ∉ a.K, cut x = 0
  g : M × (J → ℝ) → Mat P Q
  regular : ContMDiff (M.model.prod 𝓘(ℝ,J → ℝ)) 𝓘(ℝ,Mat P Q) ∞ g
  H : Iso a.E (trivial M a.n) (homBase D a.K)
  start : ∀ p, H.e (p,0) = a.seam.e p
  finish : ∀ p v, H.e (p,1) v = Q.r _ (g (foot D a.K p,tag D X cut p) (P.i _ v))

/-- Keep the usual smooth structure on the trivial side of the triple. -/
def standard (M : Manifold) (n : ℕ) : SymbolSpec.Summand (trivial M n) where
  n := n
  i _ := LinearMap.id
  r _ := LinearMap.id
  left _ _ := rfl
  embed := (BundleGroup.trivialGood n _ (Transport.proj_cont (trivial M n))
    (trivial M n).vector).mp (Transport.taut _)
  retract := (BundleGroup.trivialGood n (Prod.fst : M × (Fin n → ℂ) → M)
    continuous_fst Prod.snd).mpr continuous_snd
  regular _ _ := contMDiffOn_const

include a in
lemma approx_exists (hm : Closed M) (ho : IsOpen U) (sp : Spans X)
    (hx : ∀ j, VectorFieldOn M Set.univ (X j)) :
    ∃ (b : Arrangement D U j z) (P : SymbolSpec.Summand b.E), Nonempty (Approximation D X b P (standard M b.n)) := by
  let := hm.1
  obtain ⟨ht,hb⟩ := compactPair D
  obtain ⟨a⟩ := show Nonempty (Arrangement D U j z) from ⟨a⟩
  obtain ⟨P⟩ := bundles hm a.E
  let Q := standard M a.n
  obtain ⟨N,f,hn,hk,hu,hf,_,h1,h0⟩ := buffer a.compact ho a.sub
  obtain ⟨L,_,hl,hs,hlu,_⟩ := buffer hn ho hu
  let K := interior L
  have hK : a.K ⊆ K := (hk.trans interior_subset).trans hs
  have cl : IsClosed (A D) := isClosed_eq
    ((Support.BundlePairs.norm_cont D.g).comp continuous_subtype_val) continuous_const
  have hc : IsClosed (edge D K) :=
    cl.union (isOpen_interior.isClosed_compl.preimage (πd D).continuous)
  let : CompactSpace (edge D K) := isCompact_iff_compactSpace.mp hc.isCompact
  let u := restrictIso a.seam (shrinkEdge D hK)
  obtain ⟨δ,hd,k⟩ := perturb P Q u
  have cf := contMDiffOn_univ.mp hf
  obtain ⟨g,cg,hg⟩ := approximate (fun p => (foot D K p,tag D X f p))
    ((foot D K).continuous.prodMk (tag_cont D X f sp hx cf.continuous hn.isClosed isOpen_interior hs h0))
    _ (matrix_cont P Q u)
    (fun p q e => tag_eq D X a f P Q sp hK h1 p q (congrArg Prod.fst e) (congrArg Prod.snd e)) hd
  obtain ⟨w,H,ew,e0,e1,_⟩ := k _ (cg.continuous.comp ((foot D K).continuous.prodMk
    (tag_cont D X f sp hx cf.continuous hn.isClosed isOpen_interior hs h0))) hg
  let d := shrinkEdge D (show K ⊆ L from interior_subset)
  let b := enlarge D a hl (hK.trans interior_subset) hlu
  let d' : C(edge D L × I,edge D K × I) :=
    ⟨fun y => (d y.1,y.2),(d.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨b,P,⟨⟨f,cf,fun x h => h0 x (fun t => h (interior_subset (hs t))),
    g,cg,restrictIso H d',fun p => e0 (d p),?_⟩⟩⟩
  intro p v
  exact (DFunLike.congr_fun (e1 (d p)) v).trans (ew (d p) v)

-- homogeneous
open scoped _root_.Manifold
open JointExpansions.AN19 LocalCalculus Psi Psi.Summand Rays MatrixModel
namespace Charts
variable {J : Type} [Fintype J] (X : J → Geometry.TangentField M)
  {r s : ℕ} (C : Presentation (flat M r) (flat M s))
  (i : C.atlas.Index)

abbrev Space (M : Manifold) := JointExpansions.AN19.E M.dim

def signal (t : Space M) (ξ : Space M) : J → ℝ :=
  fun j => ∑ l, (chartBasis (C.center i) (backPoint C i t)).repr
    (X j (backPoint C i t)) l * ξ l

omit [Fintype J] in
lemma signal_at (x : M) (h : C.base x ∈ (C.atlas.chart i).source)
    (η : Cotangent M x) :
    signal X C i (C.atlas.chart i (C.base x)) (covector C i x η) = eval X x η := by
  funext j
  unfold signal
  rw [back_chart C i h]
  have e := congrArg η ((chartBasis (C.center i) x).sum_repr (X j x))
  simpa only [covector,eval,map_sum,map_smul,smul_eq_mul,WithLp.ofLp_toLp] using e

lemma recover {t : Space M} (ht : t ∈ patch C.atlas i) (ξ : Space M) (hn : ξ ≠ 0) :
    ∃ (x : M) (η : Cotangent M x), C.base x ∈ (C.atlas.chart i).source ∧
      C.atlas.chart i (C.base x) = t ∧ covector C i x η = ξ ∧ η ≠ 0 := by
  let x := backPoint C i t
  let η : Cotangent M x := (chartBasis (C.center i) x).constr ℝ (fun k => ξ k)
  have e : covector C i x η = ξ := by
    ext k
    change η (chartBasis (C.center i) x k) = _
    simp [η]
  refine ⟨x,η,back_mem C i ht,?_,e,?_⟩
  · unfold x backPoint
    rw [Homeomorph.apply_symm_apply,(C.atlas.chart i).right_inv ht]
  · intro h
    apply hn
    rw [← e,h]
    ext k
    rfl

lemma signal_smooth (hm : Closed M) (hx : ∀ j, VectorFieldOn M Set.univ (X j))
    (z : Space M × Space M) (hz : z.1 ∈ patch C.atlas i) :
    ContDiffAt ℝ ∞ (fun y : Space M × Space M => signal X C i y.1 y.2) z := by
  apply contDiffAt_pi.mpr
  intro j
  apply ContDiffAt.sum
  intro l _
  have h := (Approx.coeff (isOpen_extChartAt_source (C.center i)) _
    (SymbolRules.chartFrame (C.center i)) _ (hx j) l).contMDiffAt
      ((isOpen_extChartAt_source _).mem_nhds (C.domain i _ (back_mem C i hz)).1.1)
  exact (((h.comp _ (smoothBack C hm i hz)).contDiffAt).comp z contDiffAt_fst).mul
    (((EuclideanSpace.proj l : Space M →L[ℝ] ℝ).contDiff.contDiffAt).comp z contDiffAt_snd)

lemma normalized (hm : Closed M) (hx : ∀ j, VectorFieldOn M Set.univ (X j))
    (sp : Spans X) (z : Space M × Space M) (hz : z.1 ∈ patch C.atlas i) (hn : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Space M × Space M => unit (signal X C i y.1 y.2)) z := by
  have h := signal_smooth X C i hm hx z hz
  have pos : 0 < length (signal X C i z.1 z.2) := by
    obtain ⟨x,η,hi,ht,e,hη⟩ := recover C i hz _ hn
    rw [← ht,← e,signal_at X C i x hi]
    exact positive (eval_ne X sp hη)
  have hl : ContDiffAt ℝ ∞ (fun y : Space M × Space M => length (signal X C i y.1 y.2)) z := by
    apply ContDiffAt.sqrt
    · apply ContDiffAt.sum
      exact fun j _ => (contDiffAt_pi.mp h j).pow 2
    · exact (Real.sqrt_pos.mp pos).ne'
  exact (hl.inv pos.ne').smul h

abbrev Field (M : Manifold) (J : Type) (r s : ℕ) := M × (J → ℝ) → V r →L[ℂ] V s
abbrev SmoothField (g : Field M J r s) :=
  ContMDiff (M.model.prod 𝓘(ℝ,J → ℝ)) 𝓘(ℝ,V r →L[ℂ] V s) ∞ g

def field (g : Field M J r s) : BundleCalculus.Field C.atlas s r :=
  fun k z => LinearMap.toMatrix'
    (g (backPoint C k z.1,unit (signal X C k z.1 z.2))).toLinearMap

lemma at_coord (g : Field M J r s) (x : M) (h : C.base x ∈ (C.atlas.chart i).source)
    (η : Cotangent M x) :
    field X C g i (C.atlas.chart i (C.base x),covector C i x η) =
      LinearMap.toMatrix' (g (x,unit (eval X x η))).toLinearMap := by
  unfold field
  rw [signal_at X C i _ h,back_chart C i h]

lemma symbol (hm : Closed M) (hx : ∀ j, VectorFieldOn M Set.univ (X j))
    (sp : Spans X) {g : Field M J r s} (hg : SmoothField g) :
    BundleCalculus.Symbol C.src C.dst 0 (field X C g) := by
  constructor
  · intro k
    constructor
    · intro u v t ht ξ hn c hc
      have e : signal X C k t (c • ξ) = c • signal X C k t ξ := by
        funext j
        simp only [signal,Pi.smul_apply,smul_eq_mul,PiLp.smul_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
      simp only [field,e,unit_scale _ hc,Real.rpow_zero,one_smul]
    · intro u v z hz
      let F : (V r →L[ℂ] V s) →ₗ[ℝ] ℂ :=
        ⟨⟨fun f => f (Pi.single v 1) u,fun _ _ => rfl⟩,fun _ _ => rfl⟩
      have h := (smoothBack C hm k hz.1).comp z contDiffAt_fst.contMDiffAt
      have q := (normalized X C k hm hx sp z hz.1 hz.2).contMDiffAt
      exact ((F.toContinuousLinearMap.contMDiff.comp hg).contMDiffAt.comp z
        (h.prodMk q)).contDiffAt.contDiffWithinAt
  · intro k l t ht ξ hn
    obtain ⟨x,η,hl,rfl,rfl,hη⟩ := recover C l ht.1 ξ hn
    have hk : C.base x ∈ (C.atlas.chart k).source := by
      rw [← (C.atlas.chart l).left_inv hl]
      exact ht.2
    rw [covector_change C hm hk hl]
    unfold transition
    rw [(C.atlas.chart l).left_inv hl,at_coord X C k g x hk,at_coord X C l g x hl]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
    apply LinearMap.ext
    intro v
    exact (congrArg (Matrix.toLin' (LinearMap.toMatrix' (g (x,unit (eval X x η))).toLinearMap))
      (C.src_change k l x hk hl v)).trans (C.dst_change k l x hk hl _).symm

lemma homogeneous (hm : Closed M) (hx : ∀ j, VectorFieldOn M Set.univ (X j))
    (sp : Spans X) {g : Field M J r s} (hg : SmoothField g) :
    HomogeneousSymbol 0 (D := flat M r) (T := flat M s)
      (fun x η => (g (x,unit (eval X x η))).toLinearMap) := by
  obtain ⟨C⟩ := LocalCalculus.frames hm (flat M r) (flat M s)
  refine ⟨C,field X C g,symbol X C hm hx sp hg,?_⟩
  intro k x hk η hn v
  have e := at_coord X C k g x hk η
  unfold covector at e
  rw [e, Matrix.toLin'_toMatrix']
  rfl
end Charts

namespace Construction
open Perturb
variable {J : Type} [Fintype J] (X : J → Geometry.TangentField M)
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  {U : Set M} {j : Y → Ball D} {z : compactSupport 0 Y}
  {a : Arrangement D U j z}
  {P : SymbolSpec.Summand a.E} {Q : SymbolSpec.Summand (trivial M a.n)}
  (d : Approximation D X a P Q)

def field : Charts.Field M J P.n Q.n := fun y => d.g (y.1,d.cut y.1 • y.2)

lemma regular : Charts.SmoothField (field D X d) := by
  exact d.regular.comp (contMDiff_fst.prodMk ((d.smooth.comp contMDiff_fst).smul contMDiff_snd))

def exterior (x : M) : Mat P Q := (1 - d.cut x) • d.g (x,0)

lemma exterior_smooth : ContMDiff M.model 𝓘(ℝ,Mat P Q) ∞ (exterior D X d) :=
  (contMDiff_const.sub d.smooth).smul (d.regular.comp (contMDiff_id.prodMk contMDiff_const))

def sym : (imageBundle P).Symb (imageBundle Q) :=
  restrictSym _ _ fun x η => (field D X d (x,unit (eval X x η))).toLinearMap

def base (x : M) : (imageBundle P).fiber x →ₗ[ℂ] (imageBundle Q).fiber x :=
  ((imageBundle Q).project x).comp ((exterior D X d x).toLinearMap.comp
    ((imageBundle P).fiber x).subtype)

def mult : (imageBundle P).Op (imageBundle Q) :=
  compress _ _ (multiplication _ (exterior_smooth D X d)).act

lemma mult_value (s : (imageBundle P).sections) (x : M) :
    (mult D X d s).val.val x = (base D X d x ((imageBundle P).project x (s.val.val x))).val := by
  have e : (imageBundle P).p x (s.val.val x) = s.val.val x := by
    rw [← (imageBundle P).point]
    exact congrArg (fun y => y.val x) (show (imageBundle P).e.act s.val = s.val from
      sub_eq_zero.mp s.property)
  let A := multiplication _ (exterior_smooth D X d)
  refine ((imageBundle Q).point (A.act s.val) x).trans ?_
  change (imageBundle Q).p x (exterior D X d x (s.val.val x)) =
    (imageBundle Q).p x (exterior D X d x ((imageBundle P).p x (s.val.val x)))
  rw [e]

lemma mult_principal (hm : Closed M) :
    Principal 0 (mult D X d) (fun x _ => base D X d x) := by
  have h := LocalCalculus.imageDifferential hm (imageBundle P) (imageBundle Q)
    (multiplication _ (exterior_smooth D X d))
  rw [Nat.cast_zero] at h
  have e : (multiplication _ (exterior_smooth D X d)).symbol =
      fun x (_ : Cotangent M x) => (exterior D X d x).toLinearMap :=
    funext fun x => funext fun η => multiplication_symbol _ _ x η
  rw [e] at h
  exact h

lemma principal_hom {S T : Psi.Summand M} {R : S.Op T} {u} (h : Principal 0 R u) :
    HomogeneousSymbol 0 (extendSym u) := by
  obtain ⟨C,K,b,_,_,hb,he⟩ := h
  exact ⟨C,b,hb.1,he⟩

lemma analytic (hm : Closed M) (hx : ∀ j, VectorFieldOn M Set.univ (X j))
    (sp : Spans X) :
    HomogeneousSymbol 0 (extendSym (sym D X d)) ∧
    HomogeneousSymbol 0 (extendSym (D := imageBundle P) (T := imageBundle Q)
      (fun x ξ => base D X d x - sym D X d x ξ)) := by
  obtain ⟨A,hA⟩ := Quantize.quantize hm (Charts.homogeneous X hm hx sp (regular D X d))
  have hh : Principal 0 (compress (imageBundle P) (imageBundle Q) A) (sym D X d) :=
    (compression hm _ _ hA).1
  refine ⟨principal_hom hh,?_⟩
  have eq (x : M) (ξ : Cotangent M x) (_ : ξ ≠ 0) :
      extendSym (D := imageBundle P) (T := imageBundle Q)
        (fun y η => base D X d y - sym D X d y η) x ξ =
      extendSym (D := imageBundle P) (T := imageBundle Q)
        (fun y _ => base D X d y) x ξ - extendSym (sym D X d) x ξ := by
    apply LinearMap.ext
    intro v
    rfl
  obtain ⟨C,K,b,_,_,hb,he⟩ := principalSub hm (mult_principal D X d hm) hh eq
  exact ⟨C,b,hb.1,he⟩

lemma outside (x : M) (h : x ∉ a.K) (ξ : Cotangent M x) :
    sym D X d x ξ = base D X d x := by
  unfold sym restrictSym base field exterior
  simp only [d.off x h,zero_smul,sub_zero,one_smul]

lemma incl {W : SymbolSpec.B M} (R : SymbolSpec.Summand W) (x : M) (v : W.Fiber x) :
    ((coordinates R).iso x v).val = R.i x v :=
  (coordinates R).incl x v

lemma boundary (p : S D) (v : a.E.Fiber (πs D p)) :
    sym D X d (πs D p) (ray D p) ((coordinates P).iso _ v) =
      (coordinates Q).iso _ (d.H.e (⟨p.val,Or.inl p.property⟩,1) v) := by
  erw [d.finish,tag,dite_eq_left p.property,(coordinates Q).proj]
  change (imageBundle Q).project _ (d.g (πs D p,d.cut _ • record D X p)
    ((coordinates P).iso _ v).val) = _
  rw [incl]
  rfl

lemma exterior_eq (p : Ball D) (h : πd D p ∈ a.Kᶜ) (v : a.E.Fiber (πd D p)) :
    base D X d _ ((coordinates P).iso _ v) =
      (coordinates Q).iso _ (d.H.e (⟨p,Or.inr h⟩,1) v) := by
  have e : tag D X d.cut (⟨p,Or.inr h⟩ : edge D a.K) = 0 := by
    unfold tag
    split
    · erw [d.off _ h,zero_smul]
    · rfl
  erw [d.finish,e,(coordinates Q).proj]
  change (imageBundle Q).project _ (exterior D X d (πd D p)
    ((coordinates P).iso _ v).val) = _
  rw [incl,exterior,d.off _ h,sub_zero,one_smul]
  rfl

open Support.BundlePairs TOP05.Thom
lemma bijective (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) :
    Function.Bijective (sym D X d x ξ) := by
  let v := (D.dual x).symm ξ
  let y := D.V.point x v
  have hv : nz D.V y := by
    change v ≠ 0
    exact (map_ne_zero_iff _ (D.dual x).symm.injective).mpr hn
  have hp := norm_pos D.g y hv
  let t := (Real.sqrt (normSq D.V D.g y))⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have h : normSq D.V D.g (scale D.V t y) = 1 := by
    rw [norm_scale,show t = (Real.sqrt (normSq D.V D.g y))⁻¹ from rfl,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  let p : S D := ⟨⟨_,h.le⟩,h⟩
  have e : ray D p = t • ξ := by
    change D.dual x (t • (D.dual x).symm ξ) = t • ξ
    rw [map_smul,LinearEquiv.apply_symm_apply]
  have he : sym D X d (πs D p) (ray D p) = sym D X d x ξ := by
    rw [e]
    change sym D X d x (t • ξ) = _
    have eg : eval X x (t • ξ) = t • eval X x ξ := rfl
    simp only [sym,restrictSym]
    rw [eg,unit_scale _ ht]
  rw [← he]
  let l := (coordinates P).iso (πs D p)
  let r := (coordinates Q).iso (πs D p)
  let u := d.H.e (⟨p.val,Or.inl p.property⟩,1)
  have eq : ⇑(sym D X d (πs D p) (ray D p)) = ⇑(l.symm.trans (u.trans r)) := by
    funext w
    obtain ⟨v,rfl⟩ := l.surjective w
    erw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact boundary D X d p v
  erw [eq]
  exact LinearEquiv.bijective _

end Construction

theorem realize : LocalTripleSpec.realize := by
  intro M hm D U ho Y _ _ _ j hj hr z
  let := hm.1
  obtain ⟨a⟩ := arrange hm D U ho j hj hr z
  obtain ⟨J,inst,X,hx,sp⟩ := Frames.spanning M
  obtain ⟨b,P,⟨d⟩⟩ := approx_exists D X a hm ho sp hx
  let Q := standard M b.n
  obtain ⟨h1,h2⟩ := Construction.analytic D X d hm hx sp
  have hval := Construction.mult_value D X d
  have hmult := Construction.mult_principal D X d hm
  have hout := fun x h ξ (_ : ξ ≠ 0) => Construction.outside D X d x h ξ
  have hcut := cutoff hm ho b.compact b.sub (Construction.sym D X d) (Construction.base D X d)
    (Construction.mult D X d) hval hmult h2 hout
  exact ⟨b,imageBundle P,imageBundle Q,coordinates P,coordinates Q,
    Construction.sym D X d,Construction.base D X d,Construction.mult D X d,
    d.H,d.start,Construction.boundary D X d,Construction.exterior_eq D X d,
    Construction.bijective D X d,h1,Construction.mult_value D X d,
    hmult,h2,hout,fun _ _ => contMDiffOn_const,fun _ _ => contMDiffOn_const,hcut⟩

end IndexGeometry.GEO12.LocalTriple
