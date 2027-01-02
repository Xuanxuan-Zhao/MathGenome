import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CalkinSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrderChange
import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.CStar

noncomputable section
namespace IndexGeometry.GEO12.CalkinSymbol
open Psi OrderChange Set Filter
open scoped Topology

section
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

lemma cls_zero_iff (T : E →L[ℂ] F) : cls T = 0 ↔ IsCompactOperator T :=
  Submodule.Quotient.mk_eq_zero _

lemma cls_eq_iff (T S : E →L[ℂ] F) : cls T = cls S ↔ IsCompactOperator (T-S) := by
  rw [← cls_zero_iff]
  unfold cls
  rw [map_sub,sub_eq_zero]

lemma norm_cls (T : E →L[ℂ] F) :
    ‖cls T‖ = sInf ((fun K => ‖T - K‖) '' (ideal E F : Set _)) := by
  change ‖(T : (E →L[ℂ] F) ⧸ (ideal E F).toAddSubgroup)‖ = _
  rw [QuotientAddGroup.norm_mk, Metric.infDist_eq_iInf, sInf_image']
  simp only [dist_eq_norm]
  rfl

theorem quotient : Spec.quotient := by
  intro E F G _ _ _ _ _ _ _
  refine ⟨isClosed_setOfPred_isCompactOperator,fun T => ⟨norm_cls T,cls_zero_iff T,?_⟩⟩
  intro h
  exact ⟨fun U => h.clm_comp U, fun V => h.comp_clm V⟩

lemma contract (p : G →L[ℂ] E) (j : F →L[ℂ] H) (hp : ‖p‖ ≤ 1) (hj : ‖j‖ ≤ 1)
    (T : E →L[ℂ] F) : ‖cls (j.comp (T.comp p))‖ ≤ ‖cls T‖ := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨S,hs,hn⟩ := Submodule.Quotient.norm_mk_lt (cls T) he
  have hk := (cls_eq_iff T S).mp hs.symm
  have h : cls (j.comp (T.comp p)) = cls (j.comp (S.comp p)) := by
    apply (cls_eq_iff _ _).mpr
    rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    exact (hk.comp_clm p).clm_comp j
  rw [h]
  refine (Submodule.Quotient.norm_mk_le _ _).trans ((j.opNorm_comp_le _).trans ?_)
  refine (mul_le_of_le_one_left (norm_nonneg _) hj).trans ((S.opNorm_comp_le _).trans ?_)
  exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans hn.le

theorem corner : Spec.corner := by
  intro E F G _ _ _ _ _ _ i p j q hi hp hj hq hpi hqj T
  apply le_antisymm (contract p j hp hj T)
  have h := contract i q hi hq (j.comp (T.comp p))
  have eq : q.comp ((j.comp (T.comp p)).comp i) = T := by
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpi,
      ← ContinuousLinearMap.comp_assoc, hqj]
    rfl
  rwa [eq] at h
end

variable {M : Manifold} {D T U : SmoothBundle M ℂ} {d : PositiveDensity M}
  {ν : Sobolev.DensityMeasure d} {g : RiemannianMetric M} {s t r : ℝ}

lemma classical (X : Level ν g D s) (Y : Level ν g T t)
    {P : Action D T} {σ : Symbol D T} (hP : PrincipalSymbol (s-t) P σ)
    {L} (hL : ExtendsAction ν X.X Y.X P L) :
    Quantized X Y σ (transport X Y L) := by
  refine ⟨fun _ => P, fun _ => σ, fun _ => L, fun _ => ⟨hP,hL⟩,?_,tendsto_const_nhds⟩
  intro ε he
  refine Eventually.of_forall fun _ => ⟨he.le,?_⟩
  intro x ξ _ v
  have hz : Y.h.h x 0 0 = 0 := by simpa using Y.h.linear x 0 0 0
  rw [sub_self]
  change (Y.h.h x 0 0).re ≤ _
  rw [hz,Complex.zero_re]
  apply mul_nonneg (sq_nonneg _)
  by_cases hv : v = 0
  · subst v
    have h : X.h.h x 0 0 = 0 := by simpa using X.h.linear x 0 0 0
    rw [h,Complex.zero_re]
  exact (X.h.positive x v hv).le

open ExpandedFA.CStar.OrderNormMonotonicity
open scoped ComplexConjugate

lemma realizePair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : E ≃L[ℂ] E) {ι : Type} (j : ι → E) (hd : DenseRange j)
    (hi : ∀ f, conj (inner ℂ (U (j f)) (j f)) = inner ℂ (U (j f)) (j f))
    (hr : ∀ f, 0 ≤ (inner ℂ (U (j f)) (j f)).re) :
    ∃ W : E ≃L[ℂ] E, ∀ x y, inner ℂ (W x) (W y) = inner ℂ (U x) y := by
  have hp := (operator_quadratic_characterization E U.toContinuousLinearMap).mpr (by
    intro x
    refine hd.induction_on x ?_ ?_
    · have hc : Continuous (fun x => inner ℂ x (U x)) := by fun_prop
      exact (isClosed_eq (Complex.continuous_im.comp hc) (continuous_const (y := (0:ℝ)))).inter
        (isClosed_le (continuous_const (y := (0:ℝ))) (Complex.continuous_re.comp hc))
    · intro f
      change (inner ℂ (j f) (U (j f))).im = 0 ∧ 0 ≤ (inner ℂ (j f) (U (j f))).re
      rw [← inner_conj_symm, hi]
      exact ⟨Complex.conj_eq_iff_im.mp (hi f),hr f⟩)
  obtain ⟨R,hR,eq⟩ := (selfAdjoint_square_characterization _ _).mp hp
  have e (x : E) : U x = R (R x) := DFunLike.congr_fun eq x
  have inj : Function.Injective R := by
    intro x y h
    apply U.injective
    rw [e,e y,h]
  have sur : Function.Surjective R := by
    intro y
    obtain ⟨x,rfl⟩ := U.surjective y
    exact ⟨R x,(e x).symm⟩
  refine ⟨ContinuousLinearEquiv.ofBijective R (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur),?_⟩
  intro x y
  change inner ℂ (R x) (R y) = inner ℂ (U x) y
  have ha : R.adjoint = R := hR
  rw [e,← ContinuousLinearMap.adjoint_inner_left,ha]


lemma cornerUnit {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (q : A →⋆ₙₐ[ℂ] B)
    (z : ℂ) (hz : z ≠ 0) (a S : A)
    (hl : q ((z • (1 : A) - a) * S) = q 1)
    (hr : q (S * (z • (1 : A) - a)) = q 1) :
    IsUnit (z • (1 : B) - q a) := by
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,map_mul] at hl
  rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,map_mul] at hr
  refine isUnit_iff_exists.mpr ⟨q S + z⁻¹ • (1 - q 1),?_,?_⟩
  · rw [mul_add,sub_mul,smul_mul_assoc,one_mul,hl,sub_mul,smul_mul_assoc,one_mul,
      smul_inv_smul₀ hz,mul_smul_comm,mul_sub,mul_one,← map_mul,mul_one,sub_self,
      smul_zero,sub_zero,add_sub_cancel]
  · rw [add_mul,mul_sub,mul_smul_comm,mul_one,hr,mul_sub,mul_smul_comm,mul_one,
      smul_inv_smul₀ hz,smul_mul_assoc,sub_mul,one_mul,← map_mul,one_mul,sub_self,
      smul_zero,sub_zero,add_sub_cancel]


open Sobolev.Scale C01_04
set_option maxHeartbeats 1500000

lemma l2Model (hM : Closed M) (ν : Sobolev.DensityMeasure d) (h : D.Metric)
    {A : Sobolev.Partition D univ} (Z : Sobolev.Scale.Model d A 0) :
    ∃ W : Z.V ≃L[ℂ] Z.V, ∀ (u v : D.sections) (x y : Z.V),
      Regular ν u.val (Z.e.symm x).val → Regular ν v.val (Z.e.symm y).val →
      inner ℂ (W y) (W x) = Sobolev.l2Pair ν h univ u.val v.val := by
  have dual := model_dual hM h A ν Z
  rw [neg_zero] at dual
  obtain ⟨U,hu⟩ := dual Z
  have pair (u v : D.sections) (x y : Z.V) (hx : Regular ν u.val (Z.e.symm x).val)
      (hy : Regular ν v.val (Z.e.symm y).val) :
      inner ℂ (U y) x = Sobolev.l2Pair ν h univ u.val v.val := by
    simpa only [Equiv.apply_symm_apply] using hu (Z.e.symm x) (Z.e.symm y) u v hx hy
  obtain ⟨j,hd,hj⟩ := Quantize.smoothMap hM ν Z
  have e (f : D.sections) := pair f f (j f) (j f) ((hj f _).mpr rfl) ((hj f _).mpr rfl)
  obtain ⟨W,hw⟩ := realizePair U j hd (fun f => by rw [e,conjugatePair])
    (fun f => by rw [e]; exact (positivePair hM ν h A f).1)
  exact ⟨W,fun u v x y hx hy => (hw y x).trans (pair u v x y hx hy)⟩

theorem levels : Spec.levels := by
  intro M hM d ν g D h s A X
  obtain ⟨Z⟩ := model_exists (d := d) hM A 0
  obtain ⟨W,hw⟩ := l2Model hM ν h Z
  obtain ⟨Q,hQ,he,hs⟩ := quantization hM D g ν h s
  obtain ⟨_,_,J,R,G,_,hj,_,_,_,_,hiso⟩ := correction hM ν h A he hs
  specialize hiso 0
  rw [zero_add] at hiso
  obtain ⟨_,e,he,_⟩ := hiso X Z
  exact ⟨{ h := h, A := A, X := X, Z := Z, V := Z.V, l2 := W, pair := hw,
           change := e, scalar := ⟨Q,J,hQ,hj,he⟩ },rfl,rfl,HEq.rfl⟩

section
open ExpandedFA ExpandedFA.CStar ExpandedFA.Fredholm
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def compactIdeal (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    CStar.Quotient.Spec.ClosedTwoSidedIdeal (E →L[ℂ] E) where
  toSubmodule := ideal E E
  isClosed := isClosed_setOfPred_isCompactOperator
  isTwoSided := by
    constructor
    · intro a x hx
      exact IsCompactOperator.clm_comp (f := x) hx a
    · intro x a hx
      exact IsCompactOperator.comp_clm (f := x) hx a

lemma normSquare (T : E →L[ℂ] E) : ‖cls (T.adjoint.comp T)‖ = ‖cls T‖^2 := by
  let := CStar.Quotient.quotientCStarAlgebra (compactIdeal E)
  exact (CStarRing.norm_star_mul_self (x := (compactIdeal E).toSubmodule.mkQ T)).trans
    (sq _).symm

lemma positiveBound (a : E →L[ℂ] E) (ha : a.IsPositive) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ r : ℝ, b < r → IsFredholm ((r : ℂ) • (1 : E →L[ℂ] E) - a)) :
    ‖cls a‖ ≤ b := by
  let I := compactIdeal E
  let := CStar.Quotient.quotientCStarAlgebra I
  let q : (E →L[ℂ] E) →⋆ₙₐ[ℂ] ((E →L[ℂ] E) ⧸ I.toSubmodule) :=
    { toFun := I.toSubmodule.mkQ
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := map_smul _
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  have hp := (operator_quadratic_characterization E a).mpr (fun x => by
    have h := ha.inner_nonneg_right x
    exact ⟨(Complex.nonneg_iff.mp h).2.symm,(Complex.nonneg_iff.mp h).1⟩)
  obtain ⟨c,hc⟩ := (star_square_characterization _ _).mp hp
  have hq := (star_square_characterization _ (q a)).mpr ⟨q c,by rw [hc,map_mul,map_star]⟩
  change ‖q a‖ ≤ b
  rw [← SelfAdjointSpectrumNormalRadius.nonunital_normal_radius _ _ hq.1.isStarNormal]
  apply Real.sSup_le _ hb
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hi,hr⟩ := hq.2 hz
  have ez : (z.re : ℂ) = z := Complex.ext rfl (by simp [hi])
  change ‖z‖ ≤ b
  rw [← ez,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  by_contra! h
  have hn : z ≠ 0 := by
    intro e
    rw [e,Complex.zero_re] at h
    exact (not_lt.mpr hb) h
  have f := hf _ h
  rw [ez] at f
  obtain ⟨S,hl,hr'⟩ := (AN10.Fredholm.atkinson _).mp f
  apply (Conventions.mem_nonunitalSpectrum_iff _ _ _).mp hz
  let u := Unitization.inrNonUnitalStarAlgHom ℂ ((E →L[ℂ] E) ⧸ I.toSubmodule)
  apply cornerUnit (u.comp q) z hn a S
  · exact congrArg u ((cls_eq_iff _ _).mpr ((Compactness.compact_iff_isCompactOperator _).mp hr'))
  · exact congrArg u ((cls_eq_iff _ _).mpr ((Compactness.compact_iff_isCompactOperator _).mp hl))

open ContinuousLinearMap in
lemma rectangularSquare (T : E →L[ℂ] F) : ‖cls (T.adjoint.comp T)‖ = ‖cls T‖^2 := by
  let p := WithLp.fstL 2 ℂ E F
  let q := WithLp.sndL 2 ℂ E F
  have hp : ‖p‖ ≤ 1 := p.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact WithLp.norm_fst_le E x
  have hq : ‖q‖ ≤ 1 := q.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact WithLp.norm_snd_le E x
  have hi : ‖p.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hp
  have hj : ‖q.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hq
  have pi : p.comp p.adjoint = ContinuousLinearMap.id ℂ E := by
    ext x
    have e : p.adjoint x = WithLp.toLp 2 (x,(0:F)) := by
      apply ext_inner_right ℂ
      intro y
      rw [adjoint_inner_left,WithLp.prod_inner_apply]
      change inner ℂ x y.fst = inner ℂ x y.fst + inner ℂ (0:F) y.snd
      rw [inner_zero_left,add_zero]
    rw [comp_apply,e]; rfl
  have qj : q.comp q.adjoint = ContinuousLinearMap.id ℂ F := by
    ext x
    have e : q.adjoint x = WithLp.toLp 2 ((0:E),x) := by
      apply ext_inner_right ℂ
      intro y
      rw [adjoint_inner_left,WithLp.prod_inner_apply]
      change inner ℂ x y.snd = inner ℂ (0:E) y.fst + inner ℂ x y.snd
      rw [inner_zero_left,zero_add]
    rw [comp_apply,e]; rfl
  rw [← corner _ _ _ _ hi hp hj hq pi qj T,← normSquare,adjoint_comp,adjoint_adjoint,
      adjoint_comp,comp_assoc,← comp_assoc q, qj]
  exact (corner _ _ _ _ hi hp hi hp pi pi (T.adjoint.comp T)).symm

lemma fredholmBound (T : E →L[ℂ] F) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ r : ℝ, b^2 < r → IsFredholm ((r : ℂ) • (1 : E →L[ℂ] E) - T.adjoint.comp T)) :
    ‖cls T‖ ≤ b := by
  have h := positiveBound _ (ContinuousLinearMap.isPositive_adjoint_comp_self T) _
    (sq_nonneg b) hf
  rw [rectangularSquare] at h
  exact le_of_sq_le_sq h hb
end

section
open JointExpansions.AN19 TopologicalSpace LocalCalculus

lemma localSub {n : ℕ} {U : Opens (E n)} {m : ℝ} {K L : Kernel U}
    (hk : IsClassicalPsi m K) (hl : IsClassicalPsi m L) (x : E n) (hx : x ∈ U) :
    ∃ (V : Opens (E n)), x ∈ V ∧ ∃ (a : Sym n), HasLocalLeftSymbol V m (K-L) a ∧
      ∃ χ f, ClassicalExpansion V m a χ f ∧ ∀ ξ : E n, ∃ c d : ℂ,
        Change.PrincipalAt K m x ξ c ∧ Change.PrincipalAt L m x ξ d ∧ f 0 (x,ξ) = c-d := by
  obtain ⟨V,hv,a,hka,χ,f,ha⟩ := hk.2 x hx
  obtain ⟨W,hw,b,hlb,ψ,g,hb⟩ := hl.2 x hx
  have h := MicrolocalInverse.leftSub (Change.left_mono hka (inf_le_left (b := W)))
    (Change.left_mono hlb inf_le_right)
  rw [max_self] at h
  refine ⟨V ⊓ W,⟨hv,hw⟩,a-b,h,χ,f-g,?_,fun ξ => ⟨f 0 (x,ξ),g 0 (x,ξ),
    ⟨V,a,f 0,hv,hka,⟨χ,f,ha,fun _ _ _ _ => rfl⟩,rfl⟩,
    ⟨W,b,g 0,hw,hlb,⟨ψ,g,hb,fun _ _ _ _ => rfl⟩,rfl⟩,rfl⟩⟩
  have A := Change.expansion_mono ha (inf_le_left (b := W))
  have B := C01_01.change_cutoff (Change.expansion_mono hb (inf_le_right (a := V))) A.2.1
  refine ⟨ProperCalculus.symbol_sub A.1 B.1 le_rfl le_rfl,A.2.1,fun j =>
    ⟨?_,(A.2.2.1 j).2.sub (B.2.2.1 j).2⟩,?_⟩
  · intro y hy ξ hn r hr
    simp only [Pi.sub_apply,(A.2.2.1 j).1 y hy ξ hn r hr,(B.2.2.1 j).1 y hy ξ hn r hr,smul_sub]
  intro N hn
  have e : remainderSym (a-b) χ (f-g) N = remainderSym a χ f N - remainderSym b χ g N := by
    funext z
    simp only [remainderSym,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [e]
  exact ProperCalculus.symbol_sub (A.2.2.2 N hn) (B.2.2.2 N hn) le_rfl le_rfl

lemma principalSub (hM : Closed M) {m : ℝ} {P Q : Action D T} {σ τ}
    (hp : PrincipalSymbol m P σ) (hq : PrincipalSymbol m Q τ) :
    PrincipalSymbol m (P-Q) (σ-τ) := by
  obtain ⟨C,K,a,hP,hK,ha,hs⟩ := hp
  obtain ⟨L,b,hQ,hL,hb,ht⟩ := presentSymbol C LocalCalculus.transport hM hq
  have h := MicrolocalInverse.bundlePsiDifference
    (show IsBundlePsi m K from ⟨hK.1,fun i u v => (hK.2 i u v).1⟩)
    (show IsBundlePsi m L from ⟨hL.1,fun i u v => (hL.2 i u v).1⟩)
  have hc : ClassicalKernel m (MicrolocalInverse.difference K L) := by
    refine ⟨h.1,fun i u v => ⟨h.2 i u v,?_⟩⟩
    intro x hx
    obtain ⟨V,hv,f,hf,χ,g,hg,_⟩ := localSub (hK.2 i u v) (hL.2 i u v) x hx
    exact ⟨V,hv,f,hf,χ,g,hg⟩
  obtain ⟨c,hc'⟩ := BundleCalculus.principal hc
  refine ⟨C,_,c,actsDifference C hP hQ,hc,hc',?_⟩
  intro i x hx ξ hn w
  let y := C.atlas.chart i (C.base x)
  have hy : y ∈ patch C.atlas i := (C.atlas.chart i).map_source hx
  let z := covector C i x ξ
  have hz := covector_ne C i hn
  have eq : c i (y,z) = a i (y,z) - b i (y,z) := by
    ext u v
    obtain ⟨V,hv,f,hf,χ,g,hg,he⟩ := localSub (hK.2 i u v) (hL.2 i u v) y hy
    obtain ⟨l,r,hl,hr,eg⟩ := he z
    have e := (hc'.2 i y hy z hz u v (g 0 (y,z))).mp
      ⟨V,f,g 0,hv,hf,⟨χ,g,hg,fun _ _ _ _ => rfl⟩,rfl⟩
    rw [← e,eg,(ha.2 i y hy z hz u v l).mp hl,(hb.2 i y hy z hz u v r).mp hr]
    rfl
  change _ = Matrix.toLin' (c i (y,z)) _
  rw [eq,map_sub,LinearMap.sub_apply,Pi.sub_apply,Pi.sub_apply,LinearMap.sub_apply,map_sub,
    hs i x hx ξ hn,ht i x hx ξ hn]
  rfl
end

open LocalCalculus
set_option maxHeartbeats 240000
lemma homogeneous {m : ℝ} {P : Action D T} {σ} (hp : PrincipalSymbol m P σ)
    (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) {c : ℝ} (hc : 0 < c) :
    σ x (c • ξ) = ((c ^ m : ℝ) : ℂ) • σ x ξ := by
  obtain ⟨C,K,a,_,_,ha,hs⟩ := hp
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base x)
  let y := C.atlas.chart i (C.base x)
  let z := covector C i x ξ
  have e : a i (y,c • z) = ((c ^ m : ℝ) : ℂ) • a i (y,z) := by
    ext u v
    exact (ha.1.1 i).1 u v y ((C.atlas.chart i).map_source hi) z (covector_ne C i hn) c hc
  apply LinearMap.ext
  intro v
  apply (T.coord (C.center i) x).injective
  rw [hs i x hi _ (smul_ne_zero hc.ne' hn),LinearMap.smul_apply,map_smul,hs i x hi ξ hn]
  change Matrix.toLin' (a i (y,c • z)) _ = _ • Matrix.toLin' (a i (y,z)) _
  rw [e,map_smul,LinearMap.smul_apply]

lemma normalize (g : RiemannianMetric M) (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (c • ξ) (Geometry.sharp g x (c • ξ : Cotangent M x)) = 1 := by
  have hp := dualPos g hn
  let c := (Real.sqrt (ξ (Geometry.sharp g x ξ)))⁻¹
  refine ⟨c,inv_pos.mpr (Real.sqrt_pos.mpr hp),?_⟩
  have inj : Function.Injective (g.g x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    exact (g.positive x v h).ne' (by rw [hv]; rfl)
  have e : Geometry.sharp g x (c • ξ : Cotangent M x) = c • Geometry.sharp g x ξ := by
    apply inj
    rw [map_smul,show g.g x (Geometry.sharp g x ξ) = ξ from dual g (Geometry.basis x) ξ]
    exact dual g (Geometry.basis x) (c • ξ)
  rw [e,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  unfold c
  rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

lemma scalarId (hM : Closed M) (D : SmoothBundle M ℂ) (c : ℂ) :
    PrincipalSymbol 0 (c • (LinearMap.id : Action D D)) (fun _ _ => c • LinearMap.id) := by
  have hc : ScalarOn M univ (fun _ => c) := contMDiffOn_const
  have h := differential hM (orderZero D hc)
  rw [Nat.cast_zero] at h
  have e : (orderZero D hc).symbol = fun _ _ => c • LinearMap.id := by
    funext x ξ
    exact LinearMap.ext (orderZero_symbol D hc x ξ)
  rw [e] at h
  exact h

lemma ellipticSquare (hM : Closed M) {P : Action D T} {Q : Action T D} {σ τ}
    (hp : PrincipalSymbol 0 P σ) (hq : PrincipalSymbol 0 Q τ)
    {h : D.Metric} {k : T.Metric}
    (had : ∀ x ξ, ξ ≠ 0 → ∀ v w, k.h x (σ x ξ v) w = h.h x v (τ x ξ w))
    {b : ℝ} (hb : Bound g h k σ b) {l : ℝ} (hl : b^2 < l) :
    Elliptic 0 ((l : ℂ) • (LinearMap.id : Action D D) - Q.comp P) := by
  have hh := LocalCalculus.composition hM hp hq
  rw [zero_add] at hh
  refine ⟨_,principalSub hM (scalarId hM D l) hh,?_⟩
  intro x ξ hn
  let := Module.Finite.equiv (D.coord x x).symm
  rw [Function.Bijective,← LinearMap.injective_iff_surjective,and_self]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change (l : ℂ) • v - τ x ξ (σ x ξ v) = 0 at hv
  by_contra hne
  obtain ⟨c,hc,he⟩ := normalize g x ξ hn
  have H := hb.2 x _ he v
  rw [homogeneous hp x ξ hn hc,Real.rpow_zero,Complex.ofReal_one,one_smul,
    had x ξ hn,← sub_eq_zero.mp hv,h.hermitian,h.linear,star_mul,← h.hermitian,
    Complex.star_def,Complex.conj_ofReal,mul_comm,Complex.re_ofReal_mul] at H
  exact (not_lt.mpr H) (mul_lt_mul_of_pos_right hl (h.positive x v hne))

lemma globalAdjoint (hM : Closed M) (X : Level ν g D s) (Y : Level ν g T t)
    (P : Action D T) (Q : Action T D)
    (had : ∀ a b (u : D.sections) (v : T.sections), sectionSupport u ⊆ chartDomain a →
      sectionSupport v ⊆ chartDomain b →
      chartIntegral d b (fun x => Y.h.h x ((P u).val x) (v.val x)) =
        chartIntegral d a (fun x => X.h.h x (u.val x) ((Q v).val x)))
    (u : D.sections) (v : T.sections) :
    Sobolev.l2Pair ν Y.h univ (P u).val v.val = Sobolev.l2Pair ν X.h univ u.val (Q v).val := by
  obtain ⟨C⟩ := frames hM D D
  obtain ⟨B⟩ := frames hM T T
  obtain ⟨i,_,hi⟩ := Quantize.smoothMap hM ν X.Z
  obtain ⟨j,_,hj⟩ := Quantize.smoothMap hM ν Y.Z
  have ex (a b : D.sections) := X.pair a b (i a) (i b) ((hi a _).mpr rfl) ((hi b _).mpr rfl)
  have ey (a b : T.sections) := Y.pair a b (j a) (j b) ((hj a _).mpr rfl) ((hj b _).mpr rfl)
  obtain ⟨I,w,hw,_,ew⟩ := section_decomposition C hM u
  obtain ⟨J,z,hz,_,ez⟩ := section_decomposition B hM v
  rw [← ew,← ez,← ey,← ex]
  simp only [map_sum,sum_inner,inner_sum,ex,ey]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have hw' : sectionSupport (w k) ⊆ chartDomain (C.center k.val) :=
    fun x hx => (C.domain k.val x (hw k hx)).1.1
  have hz' : sectionSupport (z l) ⊆ chartDomain (B.center l.val) :=
    fun x hx => (B.domain l.val x (hz l hx)).1.1
  rw [pairChart hM ν Y.h _ _ _ (.inr hz'),pairChart hM ν X.h _ _ _ (.inl hw')]
  exact had _ _ _ _ hw' hz'

set_option maxHeartbeats 800000
lemma adjointExtension (hM : Closed M) (X : Level ν g D s) (Y : Level ν g T t)
    {P : Action D T} {Q : Action T D}
    (had : ∀ u v, Sobolev.l2Pair ν Y.h univ (P u).val v.val =
      Sobolev.l2Pair ν X.h univ u.val (Q v).val)
    {L} (hl : ExtendsAction ν X.Z Y.Z P L) :
    let B := Y.l2.toContinuousLinearMap.comp (L.comp X.l2.symm.toContinuousLinearMap)
    ExtendsAction ν Y.Z X.Z Q
      (X.l2.symm.toContinuousLinearMap.comp (B.adjoint.comp Y.l2.toContinuousLinearMap)) := by
  intro B v y hy
  obtain ⟨i,hd,hi⟩ := Quantize.smoothMap hM ν X.Z
  rw [hi]
  apply X.l2.injective
  change X.l2 (i (Q v)) = X.l2 (X.l2.symm (B.adjoint (Y.l2 y)))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply ext_inner_right ℂ
  intro z
  obtain ⟨w,rfl⟩ := X.l2.surjective z
  refine hd.induction_on (p := fun w => inner ℂ (X.l2 (i (Q v))) (X.l2 w) =
    inner ℂ (B.adjoint (Y.l2 y)) (X.l2 w)) w (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  have hu := (hi u _).mpr rfl
  rw [ContinuousLinearMap.adjoint_inner_left,X.pair u (Q v) _ _ hu ((hi _ _).mpr rfl),← had,
    ← Y.pair (P u) v _ _ (hl u _ hu) hy]
  simp [B]

theorem l2Estimate : Spec.l2Estimate := by
  intro M hM d ν g D T s t X Y P σ hp L hl b hb
  obtain ⟨Q,τ,hq,ha,had⟩ := adjointIndependentCharts hM d X.h Y.h hp
  have hk := adjointExtension hM X Y (globalAdjoint hM X Y P Q had) hl
  let B := Y.l2.toContinuousLinearMap.comp (L.comp X.l2.symm.toContinuousLinearMap)
  apply fredholmBound B b hb.1
  intro l he
  have hell := ellipticSquare hM hp hq ha hb he
  let R := (l : ℂ) • (1 : X.V →L[ℂ] X.V) - B.adjoint.comp B
  let W := X.l2.symm.toContinuousLinearMap.comp (R.comp X.l2.toContinuousLinearMap)
  have hw : ExtendsAction ν X.Z X.Z
      ((l : ℂ) • (LinearMap.id : Action D D) - Q.comp P) W := by
    obtain ⟨i,_,hi⟩ := Quantize.smoothMap hM ν X.Z
    intro f x hx
    have k := (hi _ _).mp (hk _ _ (hl f x hx))
    rw [hi,LinearMap.sub_apply,map_sub,LinearMap.smul_apply,LinearMap.id_apply,map_smul,
      (hi _ _).mp hx,LinearMap.comp_apply,k]
    simp [W,R,B]
  have hf := fredholmMap (A := X.A) (B := X.A) (s := 0) hM hell ν
  rw [zero_add] at hf
  obtain ⟨A,hA,hf',_⟩ := hf X.Z X.Z
  rw [EllipticRegularity.uniqueExtension hM hA hw] at hf'
  obtain ⟨h,_⟩ := AN10.Fredholm.transportIndex W hf' X.l2.symm X.l2
  have e : X.l2.toContinuousLinearMap.comp (W.comp X.l2.symm.toContinuousLinearMap) = R := by
    ext x
    simp [W]
  rw [e] at h
  exact h

lemma levelClassical (hM : Closed M) (X : Level ν g D s) :
    ∃ (Q : Action D D) (A : X.X.V →L[ℂ] X.Z.V),
      PrincipalSymbol s Q (radial g D s) ∧ ExtendsAction ν X.X X.Z Q A ∧
      cls X.change.toContinuousLinearMap = cls A := by
  obtain ⟨Q,J,hq,hj,he⟩ := X.scalar
  obtain ⟨Z⟩ := model_exists (d := d) hM X.A 1
  obtain ⟨K,hK⟩ := hj X.X Z
  obtain ⟨I,hI,hi⟩ := compact_inclusion hM Z X.Z zero_lt_one
  have hk : ExtendsAction ν X.X X.Z J (I.comp K) := by
    intro f x hx
    rw [ContinuousLinearMap.comp_apply,hi]
    exact hK f x hx
  have h := Quantize.extensionSub hM ν X.X X.Z he hk
  rw [show Q + J - J = Q by abel] at h
  refine ⟨Q,_,hq,h,(cls_eq_iff _ _).mpr ?_⟩
  rw [sub_sub_cancel]
  exact hI.comp_clm K

lemma cls_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {U V : F →L[ℂ] G} {P Q : E →L[ℂ] F} (hu : cls U = cls V) (hp : cls P = cls Q) :
    cls (U.comp P) = cls (V.comp Q) := by
  apply (cls_eq_iff _ _).mpr
  rw [← sub_add_sub_cancel (U.comp P) (V.comp P),← ContinuousLinearMap.sub_comp,
    ← ContinuousLinearMap.comp_sub]
  exact (((cls_eq_iff _ _).mp hu).comp_clm P).add (((cls_eq_iff _ _).mp hp).clm_comp V)

lemma lowerCompact (hM : Closed M) (X : Level ν g D s) (Y : Level ν g T t)
    {P Q : Action D T} {σ} (hp : PrincipalSymbol s P σ) (hq : PrincipalSymbol s Q σ)
    {L K} (hl : ExtendsAction ν X.X Y.Z P L) (hk : ExtendsAction ν X.X Y.Z Q K) :
    cls L = cls K := by
  obtain ⟨U,hu,hc⟩ := Quantize.compact hM ν X.X Y.Z
    (.inr ⟨_,remainder hM hp hq,by linarith⟩)
  rw [EllipticRegularity.uniqueExtension hM hu (Quantize.extensionSub hM ν X.X Y.Z hl hk)] at hc
  exact (cls_eq_iff _ _).mpr hc

lemma l2Mapping (hM : Closed M) (X : Level ν g D s) (Y : Level ν g T t)
    {P : Action D T} {σ} (hp : PrincipalSymbol 0 P σ) : ∃ L, ExtendsAction ν X.Z Y.Z P L := by
  obtain ⟨C,K,_,ha,hk,_⟩ := hp
  have hm := Quantize.mapping (B := Y.A) hM (show IsClassical 0 P from ⟨C,K,ha,hk⟩) ν X.Z
  rw [sub_zero] at hm
  exact hm Y.Z

theorem estimate : Spec.estimate := by
  intro M hM d ν g D T s t X Y P σ hp L hl b hb
  obtain ⟨Q,A,hq,ha,ea⟩ := levelClassical hM X
  obtain ⟨R,B,hr,hB,eb⟩ := levelClassical hM Y
  obtain ⟨G,hg⟩ := Quantize.quantize hM (scalarSymbol g hM D (-s))
  have h := LocalCalculus.composition hM hp hr
  rw [show t + (s-t) = s by ring] at h
  have hu := LocalCalculus.composition hM hg h
  rw [add_neg_cancel] at hu
  obtain ⟨U,hU⟩ := l2Mapping hM X Y hu
  have hv := LocalCalculus.composition hM hq hu
  rw [zero_add] at hv
  have hv' : PrincipalSymbol s ((R.comp P).comp G |>.comp Q)
      (fun x ξ => (radial g T t x ξ).comp (σ x ξ)) := by
    obtain ⟨C,K,a,h1,h2,h3,h4⟩ := hv
    refine ⟨C,K,a,h1,h2,h3,?_⟩
    intro i x hx ξ hn v
    rw [← h4 i x hx ξ hn v]
    simp only [LinearMap.comp_apply,radial,LinearMap.smul_apply,LinearMap.id_apply,
      smul_smul,← Complex.ofReal_mul,← Real.rpow_add (Real.sqrt_pos.mpr (dualPos g hn)),
      neg_add_cancel,Real.rpow_zero,Complex.ofReal_one,one_smul]

  have ec := lowerCompact hM X Y h hv' (L := B.comp L) (K := U.comp A)
    (fun f x hx => hB _ _ (hl f x hx)) (fun f x hx => hU _ _ (ha f x hx))
  have e : cls (Y.change.toContinuousLinearMap.comp L) =
      cls (U.comp X.change.toContinuousLinearMap) :=
    (cls_comp eb rfl).trans (ec.trans (cls_comp rfl ea.symm))
  have e' := cls_comp (U := Y.l2.toContinuousLinearMap) rfl
    (cls_comp e (P := (X.change.trans X.l2).symm.toContinuousLinearMap) rfl)
  have eq1 : (U.comp X.change.toContinuousLinearMap).comp
      (X.change.trans X.l2).symm.toContinuousLinearMap =
      U.comp X.l2.symm.toContinuousLinearMap := by ext x; simp
  rw [eq1] at e'
  refine le_trans (le_of_eq (congrArg norm e')) ?_
  apply l2Estimate hM X Y hu U hU
  refine ⟨hb.1,?_⟩
  intro x ξ hx v
  simpa [radial,hx] using hb.2 x ξ hx v

def lengthAt (h : D.Metric) (x : M) (v : D.fiber x) := Real.sqrt (h.h x v v).re

lemma energyNN (h : D.Metric) (x : M) (v : D.fiber x) : 0 ≤ (h.h x v v).re := by
  by_cases hv : v = 0
  · subst v
    have e : h.h x 0 0 = 0 := by simpa using h.linear x 0 0 0
    rw [e,Complex.zero_re]
  exact (h.positive x v hv).le

@[instance_reducible] def fiberCore (h : D.Metric) (x : M) : PreInnerProductSpace.Core ℂ (D.fiber x) where
  inner u v := h.h x v u
  conj_inner_symm u v := (h.hermitian x _ _).symm
  re_inner_nonneg := energyNN h x
  add_left u v w := by
    rw [h.hermitian x (u+v) w,h.add,star_add,← h.hermitian,← h.hermitian]
  smul_left u v c := by
    rw [h.hermitian x (c • u) v,h.linear,star_mul,← h.hermitian]; exact mul_comm _ _

lemma lengthAdd (h : D.Metric) (x : M) (v w : D.fiber x) :
    lengthAt h x (v+w) ≤ lengthAt h x v + lengthAt h x w := by
  let := fiberCore h x
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ) (F := D.fiber x)
  exact norm_add_le v w

section
variable {h : D.Metric} {k : T.Metric} {j : U.Metric}
  {σ τ : Symbol D T} {a b : ℝ}

lemma boundIff (ha : 0 ≤ a) : Bound g h k σ a ↔
    ∀ x (ξ : Cotangent M x), ξ (Geometry.sharp g x ξ) = 1 →
      ∀ v, lengthAt k x (σ x ξ v) ≤ a * lengthAt h x v := by
  constructor
  · intro H x ξ he v
    have e := Real.sqrt_le_sqrt (H.2 x ξ he v)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha] at e
  · refine fun H => ⟨ha,fun x ξ he v => ?_⟩
    have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) (H x ξ he v) 2
    unfold lengthAt at e
    rwa [mul_pow,Real.sq_sqrt (energyNN _ _ _),Real.sq_sqrt (energyNN _ _ _)] at e

lemma Bound.mono (H : Bound g h k σ a) (e : a ≤ b) : Bound g h k σ b :=
  (boundIff (H.1.trans e)).mpr fun x ξ he v =>
    ((boundIff H.1).mp H x ξ he v).trans (mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg _))

lemma Bound.add (H : Bound g h k σ a) (K : Bound g h k τ b) :
    Bound g h k (σ+τ) (a+b) := by
  apply (boundIff (add_nonneg H.1 K.1)).mpr
  intro x ξ he v
  rw [add_mul]
  exact (lengthAdd k x (σ x ξ v) (τ x ξ v)).trans
    (add_le_add ((boundIff H.1).mp H x ξ he v) ((boundIff K.1).mp K x ξ he v))

lemma Bound.flip (H : Bound g h k (σ-τ) a) : Bound g h k (τ-σ) a := by
  refine ⟨H.1,fun x ξ he v => ?_⟩
  have e := H.2 x ξ he v
  rw [← neg_sub σ τ]
  change (k.h x (-((σ-τ) x ξ v)) (-((σ-τ) x ξ v))).re ≤ _
  rw [← neg_one_smul ℂ,k.linear,k.hermitian x (_ • _) _,k.linear,star_mul,← k.hermitian,star_neg,star_one,neg_one_mul,mul_neg_one,neg_neg]
  exact e

lemma Bound.comp {ρ : Symbol T U} (H : Bound g k j ρ b) (K : Bound g h k σ a) :
    Bound g h j (fun x ξ => (ρ x ξ).comp (σ x ξ)) (b*a) := by
  apply (boundIff (mul_nonneg H.1 K.1)).mpr
  intro x ξ he v
  rw [mul_assoc]
  exact ((boundIff H.1).mp H x ξ he _).trans
    (mul_le_mul_of_nonneg_left ((boundIff K.1).mp K x ξ he v) H.1)
end

lemma diffEstimate (hM : Closed M) (X : Level ν g D s) (Y : Level ν g T t)
    {P Q : Action D T} {σ τ} (hp : PrincipalSymbol (s-t) P σ) (hq : PrincipalSymbol (s-t) Q τ)
    {L K} (hl : ExtendsAction ν X.X Y.X P L) (hk : ExtendsAction ν X.X Y.X Q K)
    {b} (hb : Bound g X.h Y.h (σ-τ) b) :
    ‖cls (transport X Y L) - cls (transport X Y K)‖ ≤ b := by
  have e := estimate hM X Y (principalSub hM hp hq) _
    (Quantize.extensionSub hM ν X.X Y.X hl hk) b hb
  unfold transport cls at *
  rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,map_sub] at e
  exact e

lemma lipschitz (hM : Closed M) (X : Level ν g D s) (Y : Level ν g T t)
    {σ τ L K} (hl : Quantized X Y σ L) (hk : Quantized X Y τ K)
    {b} (hb : Bound g X.h Y.h (σ-τ) b) : ‖cls L - cls K‖ ≤ b := by
  obtain ⟨P,u,A,ha,hu,hA⟩ := hl
  obtain ⟨Q,v,B,hc,hv,hB⟩ := hk
  apply le_of_forall_pos_le_add
  intro ε he
  have ht := hA.sub hB
  have hnrm := (continuous_norm (E := ((X.V →L[ℂ] Y.V) ⧸ ideal X.V Y.V))).continuousAt.tendsto.comp ht
  apply le_of_tendsto hnrm
  filter_upwards [hu (ε/2) (half_pos he),hv (ε/2) (half_pos he)] with n hn hm
  have hh := (hn.add hb).add hm.flip
  rw [show u n - σ + (σ - τ) + (τ - v n) = u n - v n by abel,
      show ε/2 + b + ε/2 = b + ε by ring] at hh
  exact diffEstimate hM X Y (ha n).1 (hc n).1 (ha n).2 (hc n).2 hh

lemma quantizedOfSequence (hM : Closed M) (X : Level ν g D s) (Y : Level ν g T t)
    {σ : Symbol D T} (τ : ℕ → Symbol D T)
    (ha : ∀ n, HomogeneousSymbol (s-t) (τ n))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Bound g X.h Y.h (τ n - σ) ε) :
    ∃ L, Quantized X Y σ L := by
  choose P hp using fun n => Quantize.quantize hM (ha n)
  have hex (n) : ∃ A, ExtendsAction ν X.X Y.X (P n) A := by
    obtain ⟨C,K,_,h1,h2,_⟩ := hp n
    have e := Quantize.mapping (B := Y.A) hM
      (show IsClassical (s-t) (P n) from ⟨C,K,h1,h2⟩) ν X.X
    rw [sub_sub_cancel] at e
    exact e Y.X
  choose A hA using hex
  have hc : CauchySeq (fun n => cls (transport X Y (A n))) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hu (ε/3) (by positivity))
    refine ⟨N,fun m hm n hn => ?_⟩
    have hh := (hN m hm).add (hN n hn).flip
    rw [show τ m - σ + (σ - τ n) = τ m - τ n by abel] at hh
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (diffEstimate hM X Y (hp m) (hp n) (hA m) (hA n) hh) (by linarith)
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨L,rfl⟩ := (ideal X.V Y.V).mkQ_surjective l
  exact ⟨L,P,τ,A,fun n => ⟨hp n,hA n⟩,hu,hl⟩

lemma tendstoComp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {U : ℕ → F →L[ℂ] G} {P : ℕ → E →L[ℂ] F} {V : F →L[ℂ] G} {Q : E →L[ℂ] F}
    (h : Tendsto (fun n => cls (U n)) atTop (𝓝 (cls V)))
    (k : Tendsto (fun n => cls (P n)) atTop (𝓝 (cls Q))) :
    Tendsto (fun n => cls ((U n).comp (P n))) atTop (𝓝 (cls (V.comp Q))) := by
  -- Representatives give a continuous map after passage to the product quotient.
  let u := Function.surjInv (ideal F G).mkQ_surjective
  let p := Function.surjInv (ideal E F).mkQ_surjective
  let c := fun z : ((F →L[ℂ] G) ⧸ ideal F G) × ((E →L[ℂ] F) ⧸ ideal E F) =>
    cls ((u z.1).comp (p z.2))
  have e (A : F →L[ℂ] G) (B : E →L[ℂ] F) : c (cls A,cls B) = cls (A.comp B) :=
    cls_comp (Function.surjInv_eq _ _) (Function.surjInv_eq _ _)
  have hc : Continuous c := by
    rw [← ((ideal F G).isOpenQuotientMap_mkQ.prodMap (ideal E F).isOpenQuotientMap_mkQ).continuous_comp_iff]
    exact ((ideal E G).continuous_mkQ.comp (continuous_fst.clm_comp continuous_snd)).congr
      (fun z => (e z.1 z.2).symm)
  have ht := (hc.tendsto _).comp (h.prodMk_nhds k)
  simpa only [Function.comp_def,e] using ht

section
open JointExpansions.AN19 SymbolRules
lemma coordEnergy (h : D.Metric) (a x : M) (v : D.fiber x) :
    localEnergy h a x (D.coord a x v) (D.coord a x v) = (h.h x v v).re := by
  have e := metricColumn h a x v v
  have c (z : ℂ) : SymbolRules.complexify ℂ z = z := by
    simp [SymbolRules.complexify]
  have e' : column D a x v = D.coord a x v := funext fun i => c _
  rw [e', c] at e
  exact congrArg Complex.re e.symm

lemma coordBound (h : D.Metric) (a : M) {S : Set M} (hc : IsCompact S)
    (hs : S ⊆ D.patch a) : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ S, ∀ v : D.fiber x,
      ‖D.coord a x v‖ ≤ b * lengthAt h x v ∧ lengthAt h x v ≤ b * ‖D.coord a x v‖ := by
  let A := S ×ˢ Metric.sphere (0 : Fin D.rank → ℂ) 1
  have ha : IsCompact A := hc.prod (isCompact_sphere _ _)
  let f := fun p : M × (Fin D.rank → ℂ) => Real.sqrt (localEnergy h a p.1 p.2 p.2)
  have hf : ContinuousOn f A := (localEnergyContinuous h a continuous_fst.continuousOn
    (fun p hp => hs hp.1) continuous_snd.continuousOn continuous_snd.continuousOn).sqrt
  have hp (p) (hpa : p ∈ A) : 0 < f p := by
    obtain ⟨x,v⟩ := p
    obtain ⟨w,rfl⟩ := (D.coord a x).surjective v
    change 0 < Real.sqrt (localEnergy _ _ _ _ _)
    rw [coordEnergy]
    apply Real.sqrt_pos.mpr (h.positive _ _ _)
    intro hw
    have h1 := hpa.2
    simp [hw] at h1
  obtain ⟨c,hc',h1⟩ := compactComparison ha hf (continuousOn_const (c := (1:ℝ))) hp
  obtain ⟨d,hd,h2⟩ := compactComparison ha (continuousOn_const (c := (1:ℝ))) hf (fun _ _ => one_pos)
  refine ⟨max c⁻¹ d⁻¹,lt_max_of_lt_left (inv_pos.mpr hc'),?_⟩
  intro x hx v
  let w := D.coord a x v
  by_cases hw : w = 0
  · change ‖w‖ ≤ _ ∧ _ ≤ _ * ‖w‖
    have e : lengthAt h x v = 0 := by
      unfold lengthAt
      rw [← coordEnergy h a]
      change Real.sqrt (localEnergy h a x w w) = _
      simp [hw,localEnergy]
    simp [e,hw]
  let r := ‖w‖⁻¹
  have hr := inv_pos.mpr (norm_pos_iff.mpr hw)
  have ht : (x,(r:ℂ) • w) ∈ A := ⟨hx,by simp [norm_smul,r,hw]⟩
  have e : f (x,(r:ℂ) • w) = r * lengthAt h x v := by
    unfold f lengthAt w
    dsimp only
    rw [localEnergy_scale,coordEnergy,Real.sqrt_mul (mul_nonneg hr.le hr.le),Real.sqrt_mul_self hr.le]
  have l := h1 _ ht
  have u := h2 _ ht
  rw [abs_one,mul_one,e] at l
  rw [e,abs_of_pos (e ▸ hp _ ht : 0 < r * lengthAt h x v)] at u
  change ‖w‖ ≤ _ ∧ _ ≤ _ * ‖w‖
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    rw [le_inv_mul_iff₀ hc',mul_comm]
    exact (mul_le_mul_iff_right₀ hr).mp (by
      rw [← mul_assoc,show r * ‖w‖ = 1 from inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw),one_mul]
      exact l)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [le_inv_mul_iff₀ hd]
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_left_comm,show r * ‖w‖ = 1 from inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    exact u
end

section
open JointExpansions.AN19
open scoped Matrix.Norms.Operator

lemma matrixBound (h : D.Metric) (k : T.Metric) (a : M) {S : Set M} (hc : IsCompact S)
    (hs : S ⊆ operatorPatch D T a) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ S, ∀ (A : Matrix (Fin T.rank) (Fin D.rank) ℂ)
      (v : D.fiber x) (w : T.fiber x), T.coord a x w = Matrix.toLin' A (D.coord a x v) →
      lengthAt k x w ≤ b * ‖A‖ * lengthAt h x v := by
  obtain ⟨c,hc',h1⟩ := coordBound h a hc (fun _ hx => (hs hx).1.2)
  obtain ⟨e,he,h2⟩ := coordBound k a hc (fun _ hx => (hs hx).2)
  refine ⟨e*c,mul_pos he hc',?_⟩
  intro x hx A v w hw
  refine (h2 x hx w).2.trans ?_
  rw [hw,Matrix.toLin'_apply]
  refine le_trans (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec A _) he.le) ?_
  rw [show e*c*‖A‖*lengthAt h x v = e*(‖A‖*(c*lengthAt h x v)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 x hx v).1 (norm_nonneg _)) he.le

def LocalBound (h : D.Metric) (k : T.Metric) (σ : Symbol D T) (S : Set M) :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ S, ∀ ξ : Cotangent M x, ξ ≠ 0 →
    ∀ v, lengthAt k x (σ x ξ v) ≤ b * lengthAt h x v

lemma smoothBoundZero (hM : Closed M) (h : D.Metric) (k : T.Metric)
    {P : Action D T} {σ} (hp : PrincipalSymbol 0 P σ) : LocalBound h k σ univ := by
  obtain ⟨C,K,a,_,_,ha,hs⟩ := hp
  let _ := hM.1
  apply IsCompact.induction_on isCompact_univ (p := LocalBound h k σ)
  · exact ⟨0,le_rfl,fun x hx => False.elim hx⟩
  · rintro S T hst ⟨b,hb,hB⟩
    exact ⟨b,hb,fun x hx => hB x (hst hx)⟩
  · rintro S W ⟨b,hb,hB⟩ ⟨c,hc,hC⟩
    refine ⟨max b c,hb.trans (le_max_left _ _),?_⟩
    intro x hx ξ hn v
    rcases hx with hx | hx
    · exact (hB x hx ξ hn v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    exact (hC x hx ξ hn v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  intro x _
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base x)
  let U := C.base ⁻¹' (C.atlas.chart i).source
  have ho : IsOpen U := (C.atlas.chart i).open_source.preimage C.base.continuous
  obtain ⟨S,hc,hx,hu⟩ := exists_compact_subset ho hi
  refine ⟨S,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx),?_⟩
  obtain ⟨b,hb,hB⟩ := matrixBound h k (C.center i) hc (fun y hy => C.domain i y (hu hy))
  let V := (C.atlas.chart i ∘ C.base) '' S
  have hv : IsCompact V := hc.image_of_continuousOn
    ((C.atlas.chart i).continuousOn.comp C.base.continuous.continuousOn hu)
  let W := V ×ˢ Metric.sphere (0 : E M.dim) 1
  have hw : IsCompact W := hv.prod (isCompact_sphere _ _)
  have hsub : W ⊆ (patch C.atlas i : Set _) ×ˢ {z | z ≠ 0} := by
    rintro ⟨y,z⟩ ⟨⟨w,hw,rfl⟩,hz⟩
    exact ⟨(C.atlas.chart i).map_source (hu hw),by change z ≠ 0; intro e; simp [e] at hz⟩
  have cont : ContinuousOn (a i) W :=
    continuousOn_pi.mpr fun u => continuousOn_pi.mpr fun v =>
      ((ha.1.1 i).2 u v).continuousOn.mono hsub
  obtain ⟨c,hc'⟩ := hw.exists_bound_of_continuousOn cont
  refine ⟨b * max c 0,mul_nonneg hb.le (le_max_right _ _),?_⟩
  intro y hy ξ hn v
  let t := C.atlas.chart i (C.base y)
  let z := covector C i y ξ
  have hz : z ≠ 0 := covector_ne C i hn
  have ht : t ∈ patch C.atlas i := (C.atlas.chart i).map_source (hu hy)
  have e : a i (t,‖z‖⁻¹ • z) = a i (t,z) := by
    ext u v
    have eq := (ha.1.1 i).1 u v t ht z hz _ (inv_pos.mpr (norm_pos_iff.mpr hz))
    simpa using eq
  have bound := hc' (t,‖z‖⁻¹ • z) ⟨⟨y,hy,rfl⟩,by simp [norm_smul,hz]⟩
  rw [e] at bound
  exact (hB y hy (a i (t,z)) v _ (hs i y (hu hy) ξ hn v)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound.trans (le_max_left _ _)) hb.le)
      (Real.sqrt_nonneg _))

lemma smoothBound (hM : Closed M) (g : RiemannianMetric M) (h : D.Metric) (k : T.Metric)
    {m : ℝ} {P : Action D T} {σ} (hp : PrincipalSymbol m P σ) : ∃ b, Bound g h k σ b := by
  obtain ⟨Q,hQ⟩ := Quantize.quantize hM (scalarSymbol g hM D (-m))
  have hc := LocalCalculus.composition hM hQ hp
  rw [add_neg_cancel] at hc
  obtain ⟨b,hb,hB⟩ := smoothBoundZero hM h k hc
  refine ⟨b,(boundIff hb).mpr ?_⟩
  intro x ξ he v
  have hn : ξ ≠ 0 := fun h => by simp [h] at he
  simpa [radial,he] using hB x (mem_univ _) ξ hn v
end

lemma quantizedBound (hM : Closed M) (X : Level ν g D s) (Y : Level ν g T t)
    {σ L} (hl : Quantized X Y σ L) : ∃ b, Bound g X.h Y.h σ b := by
  obtain ⟨P,u,A,ha,hu,_⟩ := hl
  obtain ⟨n,hn⟩ := (hu 1 one_pos).exists
  obtain ⟨b,hb⟩ := smoothBound hM g X.h Y.h (ha n).1
  have hh := hn.flip.add hb
  rw [sub_add_cancel] at hh
  exact ⟨_,hh⟩

theorem multiplication : Spec.multiplication := by
  intro M hM d ν g D T U s t r X Y Z σ τ L K hl hk
  obtain ⟨a,ha⟩ := quantizedBound hM X Y hl
  obtain ⟨b,hb⟩ := quantizedBound hM Y Z hk
  obtain ⟨P,u,A,hP,hu,hA⟩ := hl
  obtain ⟨Q,v,B,hQ,hv,hB⟩ := hk
  refine ⟨fun n => (Q n).comp (P n),fun n x ξ => (v n x ξ).comp (u n x ξ),
    fun n => (B n).comp (A n),?_,?_,?_⟩
  · intro n
    have e := LocalCalculus.composition hM (hP n).1 (hQ n).1
    rw [show t-r+(s-t) = s-r by ring] at e
    exact ⟨e,fun f x hx => (hQ n).2 _ _ ((hP n).2 f x hx)⟩
  · intro ε he
    have hpos : 0 < 1 + a + b := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg one_pos ha.1) hb.1
    let δ := ε / (1+a+b)
    have hd : 0 < δ := div_pos he hpos
    filter_upwards [hu 1 one_pos,hu δ hd,hv δ hd] with n h1 h2 h3
    have h4 := h1.add ha
    rw [sub_add_cancel] at h4
    have e := (h3.comp h4).add (hb.comp h2)
    have eq : (fun x ξ => ((v n - τ) x ξ).comp (u n x ξ)) +
        (fun x ξ => (τ x ξ).comp ((u n - σ) x ξ)) =
        (fun x ξ => (v n x ξ).comp (u n x ξ)) - (fun x ξ => (τ x ξ).comp (σ x ξ)) := by
      funext x ξ
      apply LinearMap.ext
      intro w
      simp only [Pi.add_apply,Pi.sub_apply,LinearMap.add_apply,LinearMap.sub_apply,
        LinearMap.comp_apply,map_sub]
      abel
    rw [eq,show δ*(1+a)+b*δ = ε by rw [mul_comm b,← mul_add]; exact div_mul_cancel₀ ε hpos.ne'] at e
    exact e
  · have e (n) : transport X Z ((B n).comp (A n)) =
        (transport Y Z (B n)).comp (transport X Y (A n)) := by
      ext x
      simp [transport]
    simp_rw [e]
    exact tendstoComp hB hA

section Density
open JointExpansions.AN19
open scoped Matrix.Norms.Operator ContDiff _root_.Manifold

lemma approxMatrix {n p q : ℕ} {S : Set (E n × E n)} (hs : IsCompact S)
    (f : E n × E n → Matrix (Fin p) (Fin q) ℂ) (hf : ContinuousOn f S)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ F : E n × E n → Matrix (Fin p) (Fin q) ℂ,
    (∀ i j, ContDiff ℝ ∞ (fun z => F z i j)) ∧ ∀ z ∈ S, ‖F z - f z‖ ≤ δ := by
  classical
  have hex (x : S) : ∃ U : Set (E n × E n), IsOpen U ∧ x.val ∈ U ∧
      ∀ y ∈ S, y ∈ U → ‖f x.val - f y‖ ≤ δ := by
    have h := (hf x.val x.property).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hd)
    obtain ⟨V,hv,he⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
    obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hv
    exact ⟨U,ho,hx,fun y hy hz => by
      rw [← dist_eq_norm,dist_comm]
      exact (Metric.mem_ball.mp (he ⟨hu hz,hy⟩)).le⟩
  choose U ho hu he using hex
  obtain ⟨J,hJ⟩ := hs.elim_finite_subcover U ho (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E n × E n) hs.isClosed
    (fun j : J => U j.val) (fun _ => ho _) (by simpa only [Set.iUnion_subtype] using hJ)
  refine ⟨fun z => ∑ j : J, (ρ j z : ℂ) • f j.val.val,?_,?_⟩
  · intro a b
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact ContDiff.sum fun j _ =>
      (Complex.ofRealCLM.contDiff.comp (ρ j).contMDiff.contDiff).mul contDiff_const
  intro z hz
  have h := ρ.sum_eq_one hz
  rw [finsum_eq_sum_of_fintype] at h
  have e : ∑ j : J, (ρ j z : ℂ) • f j.val.val - f z =
      ∑ j : J, (ρ j z : ℂ) • (f j.val.val - f z) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,← Complex.ofReal_sum,h,
      Complex.ofReal_one,one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : J, ρ j z * δ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ρ.nonneg j z)]
      by_cases hj : ρ j z = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_left (he j.val z hz (hρ j (subset_closure hj))) (ρ.nonneg j z)
    _ = δ := by rw [← Finset.sum_mul,h,one_mul]

variable (C : Presentation D T)

lemma transitionSmooth (i j : C.atlas.Index) (z : E M.dim × E M.dim)
    (ht : z.1 ∈ overlap C.atlas i j) :
    ContDiffAt ℝ ∞ (fun w : E M.dim × E M.dim =>
      cotangentTransition C.atlas i j w.1 w.2) z := by
  have he := Conic.transMaps C.atlas i j ht
  have hf : ContDiffAt ℝ ∞ (transition C.atlas i j) z.1 :=
    (C.atlas.smooth i j).contDiffAt ((Conic.overlapOpen C.atlas i j).isOpen.mem_nhds ht)
  have hg : ContDiffAt ℝ ∞ (transition C.atlas j i) (transition C.atlas i j z.1) :=
    (C.atlas.smooth j i).contDiffAt ((Conic.overlapOpen C.atlas j i).isOpen.mem_nhds he)
  have h := (hg.fderiv_right (m := ∞) (by simp)).comp z (hf.comp z contDiffAt_fst)
  exact (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.contDiff.contDiffAt.comp z h).clm_apply
    contDiffAt_snd

abbrev Mat (D T : SmoothBundle M ℂ) := Matrix (Fin T.rank) (Fin D.rank) ℂ
abbrev Phase (M : Manifold) := E M.dim × E M.dim

def encode (a x : M) (L : D.fiber x →ₗ[ℂ] T.fiber x) : Mat D T :=
  LinearMap.toMatrix' ((T.coord a x).toLinearMap.comp (L.comp (D.coord a x).symm.toLinearMap))

def decode (a x : M) (A : Mat D T) : D.fiber x →ₗ[ℂ] T.fiber x :=
  (T.coord a x).symm.toLinearMap.comp ((Matrix.toLin' A).comp (D.coord a x).toLinearMap)

lemma matrixLaw (hM : Closed M) {a : BundleCalculus.Field C.atlas T.rank D.rank}
    {σ : Symbol D T} (ha : Represents C a σ)
    (i j : C.atlas.Index) (t) (ht : t ∈ overlap C.atlas i j) (z) (hz : z ≠ 0) :
    a i (transition C.atlas i j t,cotangentTransition C.atlas i j t z) * C.src.S i j t =
      C.dst.S i j t * a j (t,z) := by
  let x := backPoint C j t
  have hj := back_mem C j ht.1
  have hx : C.base x = (C.atlas.chart j).symm t := C.base.apply_symm_apply _
  have hi : C.base x ∈ (C.atlas.chart i).source := hx.symm ▸ ht.2
  let ξ : Cotangent M x := cov (C.center j) x (fun k => z k)
  have eq : covector C j x ξ = z := by ext k; simp [ξ,covector,cov]
  have hn : ξ ≠ 0 := by
    intro h
    apply hz
    rw [← eq,h]
    rfl
  have he : C.atlas.chart j (C.base x) = t := chart_back C j ht.1
  have hc := covector_change C hM hi hj ξ
  rw [he,eq] at hc
  rw [hc,show transition C.atlas i j t = C.atlas.chart i (C.base x) by rw [hx]; rfl]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (D.coord (C.center j) x).surjective w
  have e := ha j x hj ξ hn v
  change _ = Matrix.toLin' (a j (_,covector C j x ξ)) _ at e
  rw [eq,he] at e
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← he,C.src_change _ _ _ hi hj,he,← e,
    ← he,C.dst_change _ _ _ hi hj]
  exact (ha i x hi ξ hn v).symm

def unitDir (z : E M.dim) := ‖z‖⁻¹ • z

def piece (i : C.atlas.Index) (F : Phase M → Mat D T) : Symbol D T :=
  fun x ξ => decode (C.center i) x (F (C.atlas.chart i (C.base x),unitDir (covector C i x ξ)))

def pieceField (i : C.atlas.Index) (f : M → ℝ) (F : Phase M → Mat D T) :
    BundleCalculus.Field C.atlas T.rank D.rank :=
  fun j z =>
    let t := transition C.atlas i j z.1
    let ζ := cotangentTransition C.atlas i j z.1 z.2
    (f (backPoint C j z.1) : ℂ) •
      (C.dst.S j i t * F (t,unitDir ζ) * C.src.S i j z.1)

lemma pieceRep (hM : Closed M) (i : C.atlas.Index) (f : M → ℝ)
    (hs : tsupport f ⊆ C.base ⁻¹' (C.atlas.chart i).source) (F : Phase M → Mat D T) :
    Represents C (pieceField C i f F) (fun x ξ => (f x : ℂ) • piece C i F x ξ) := by
  intro j x hj ξ hn v
  change _ = Matrix.toLin' (pieceField C i f F j (_,covector C j x ξ)) _
  simp only [pieceField,back_chart C j hj,LinearMap.smul_apply,map_smul]
  by_cases hi : C.base x ∈ (C.atlas.chart i).source
  · rw [covector_change C hM hi hj]
    unfold transition
    rw [(C.atlas.chart j).left_inv hj,Matrix.toLin'_mul,LinearMap.comp_apply,
      C.src_change i j x hi hj,Matrix.toLin'_mul,LinearMap.comp_apply]
    rw [← C.dst_change j i x hj hi]
    simp only [piece,decode,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  · have h : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hi (hs hx))
    simp [h]

lemma unitDir_smul {n : ℕ} (z : E n) {c : ℝ} (hc : 0 < c) :
    ‖c • z‖⁻¹ • c • z = ‖z‖⁻¹ • z := by
  rw [norm_smul,Real.norm_of_nonneg hc.le,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ hc.ne',mul_one]

lemma cotNonzero (hM : Closed M) (i j : C.atlas.Index) (t)
    (ht : t ∈ overlap C.atlas i j) (z) (hz : z ≠ 0) :
    cotangentTransition C.atlas i j t z ≠ 0 := by
  let x := backPoint C j t
  have hj := back_mem C j ht.1
  have hx : C.base x = (C.atlas.chart j).symm t := C.base.apply_symm_apply _
  have hi : C.base x ∈ (C.atlas.chart i).source := hx.symm ▸ ht.2
  let ξ : Cotangent M x := cov (C.center j) x (fun k => z k)
  have eq : covector C j x ξ = z := by ext k; simp [ξ,covector,cov]
  have hc := covector_change C hM hi hj ξ
  rw [chart_back C j ht.1,eq] at hc
  rw [hc]
  apply covector_ne
  intro h
  apply hz
  rw [← eq,h]
  rfl

lemma pieceSmooth (hM : Closed M) (i : C.atlas.Index) (f : M → ℝ)
    (hf : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ f)
    (hs : tsupport f ⊆ C.base ⁻¹' (C.atlas.chart i).source)
    (F : Phase M → Mat D T) (hF : ∀ u v, ContDiff ℝ ∞ (fun z => F z u v)) :
    BundleCalculus.Symbol C.src C.dst 0 (pieceField C i f F) := by
  refine ⟨fun j => ⟨?_,?_⟩,matrixLaw C hM (pieceRep C hM i f hs F)⟩
  · intro u v t ht z hz c hc
    simp only [pieceField,cotangentTransition,map_smul,unitDir,unitDir_smul _ hc,
      Real.rpow_zero,one_smul]
  intro u v z hz
  have ht := hz.1
  apply ContDiffAt.contDiffWithinAt
  have hback := smoothBack C hM j ht
  by_cases hm : backPoint C j z.1 ∈ tsupport f
  · have ho : z.1 ∈ overlap C.atlas i j := by
      have h : C.base (backPoint C j z.1) ∈ (C.atlas.chart i).source := hs hm
      rw [backPoint,Homeomorph.apply_symm_apply] at h
      exact ⟨ht,h⟩
    have hn := cotNonzero C hM i j _ ho z.2 hz.2
    have hψ := transitionSmooth C i j z ho
    have H := (hψ.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)
    have htr : ContDiffAt ℝ ∞ (fun y : Phase M => transition C.atlas i j y.1) z :=
      ((C.atlas.smooth i j).contDiffAt ((Conic.overlapOpen C.atlas i j).isOpen.mem_nhds ho)).comp z
        contDiffAt_fst
    have hζ := htr.prodMk (H.smul hψ)
    have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (((hf _).comp _ hback).contDiffAt.comp z contDiffAt_fst)
    have hji := Conic.transMaps C.atlas i j ho
    simp only [pieceField,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    apply hc.mul
    apply ContDiffAt.sum
    intro l _
    apply ContDiffAt.mul
    · apply ContDiffAt.sum
      intro m _
      exact (((C.dst.smooth j i u m).contDiffAt ((Conic.overlapOpen C.atlas j i).isOpen.mem_nhds hji)).comp z
        htr).mul ((hF m l).contDiffAt.comp z hζ)
    exact ((C.src.smooth i j l v).contDiffAt ((Conic.overlapOpen C.atlas i j).isOpen.mem_nhds ho)).comp z
      contDiffAt_fst
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have e := (hback.continuousAt.comp (continuousAt_fst (p := z))).eventually
      ((isClosed_tsupport f).isOpen_compl.mem_nhds hm)
    filter_upwards [e] with y hy
    have he : f (backPoint C j y.1) = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [pieceField,he]

def factorAt (g : RiemannianMetric M) (i : C.atlas.Index) (z : Phase M) : ℝ :=
  (Real.sqrt (square g (chartBasis (C.center i) (backPoint C i z.1)) z.2))⁻¹

def chartArg (g : RiemannianMetric M) (i : C.atlas.Index) (z : Phase M) :
    M × (Fin M.dim → ℝ) :=
  (backPoint C i z.1,fun k => factorAt C g i z * z.2 k)

lemma argCont (hM : Closed M) (g : RiemannianMetric M) (i : C.atlas.Index) (z : Phase M)
    (ht : z.1 ∈ patch C.atlas i) (hz : z.2 ≠ 0) : ContinuousAt (chartArg C g i) z := by
  let B := fun t => chartBasis (C.center i) (backPoint C i t)
  have h (j k) : ContinuousAt (fun t => (Geometry.gram g _ (B t))⁻¹ j k) z.1 :=
    ((gramSmooth g _ (C.domain i _ (back_mem C i ht)).1.1 j k).comp _ (smoothBack C hM i ht)).continuousAt
  have e (j : Fin M.dim) : ContinuousAt (fun y : Phase M => y.2 j) z :=
    (EuclideanSpace.proj j : E M.dim →L[ℝ] ℝ).continuous.continuousAt.comp continuousAt_snd
  have H : ContinuousAt (fun y : Phase M => square g (B y.1) y.2) z :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
      (((h j k).comp continuousAt_fst).mul (e k)).mul (e j)
  have hf : ContinuousAt (factorAt C g i) z :=
    H.sqrt.inv₀ (Real.sqrt_pos.mpr (square_pos g (B z.1) hz)).ne'
  exact ((smoothBack C hM i ht).continuousAt.comp continuousAt_fst).prodMk_nhds
    (continuousAt_pi.mpr fun j => hf.mul (e j))

lemma argUnit (g : RiemannianMetric M) (i : C.atlas.Index) (z : Phase M) (hz : z.2 ≠ 0) :
    let p := chartArg C g i z
    cov (C.center i) p.1 p.2 (Geometry.sharp g p.1 (cov (C.center i) p.1 p.2)) = 1 := by
  let x := backPoint C i z.1
  let b := chartBasis (C.center i) x
  let ξ := cov (C.center i) x (fun k => factorAt C g i z * z.2 k)
  have e : WithLp.toLp 2 (fun k => ξ (b k)) = factorAt C g i z • z.2 := by
    ext k
    simp [ξ,cov,b]
  change ξ (Geometry.sharp g x ξ) = 1
  rw [← square_eq g b,e]
  have eq (c : ℝ) : square g b (c • z.2) = c^2 * square g b z.2 := by
    simp only [square,Finset.mul_sum,PiLp.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [eq]
  have hp := square_pos g b hz
  change (Real.sqrt (square g b z.2))⁻¹ ^ 2 * _ = 1
  rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

def chartValue (g : RiemannianMetric M) (i : C.atlas.Index) (σ : Symbol D T)
    (z : Phase M) : Mat D T :=
  let p := chartArg C g i z
  encode (C.center i) p.1 (σ p.1 (cov (C.center i) p.1 p.2))

lemma valueCont (hM : Closed M) (g : RiemannianMetric M) (i : C.atlas.Index)
    {σ : Symbol D T} (hσ : OnSphere g σ) {S : Set (Phase M)}
    (hs : ∀ z ∈ S, z.1 ∈ patch C.atlas i ∧ z.2 ≠ 0) :
    ContinuousOn (chartValue C g i σ) S := by
  apply continuousOn_pi.mpr
  intro u
  apply continuousOn_pi.mpr
  intro v
  exact (hσ (C.center i) u v).comp
    (show ContinuousOn (chartArg C g i) S from fun z hz =>
      (argCont C hM g i z (hs z hz).1 (hs z hz).2).continuousWithinAt)
    (fun z hz => ⟨C.domain i _ (back_mem C i (hs z hz).1),argUnit C g i z (hs z hz).2⟩)

lemma valueEq (g : RiemannianMetric M) (i : C.atlas.Index)
    (σ : Symbol D T) (x : M) (hx : C.base x ∈ (C.atlas.chart i).source)
    (ξ : Cotangent M x) (he : ξ (Geometry.sharp g x ξ) = 1) :
    chartValue C g i σ (C.atlas.chart i (C.base x),unitDir (covector C i x ξ)) =
      encode (C.center i) x (σ x ξ) := by
  have hn : ξ ≠ 0 := fun h => by simp [h] at he
  let z := covector C i x ξ
  have hz : z ≠ 0 := covector_ne C i hn
  let b := chartBasis (C.center i) x
  have e : square g b z = 1 := (square_eq g b ξ).trans he
  have eq : square g b (unitDir z) = (‖z‖⁻¹)^2 * square g b z := by
    simp only [unitDir,square,Finset.mul_sum,PiLp.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have a : chartArg C g i (C.atlas.chart i (C.base x),unitDir z) = (x, fun k => z k) := by
    unfold chartArg factorAt
    dsimp only
    rw [back_chart C i hx]
    change (x, fun k => (Real.sqrt (square g b (unitDir z)))⁻¹ * unitDir z k) = _
    rw [eq,e,mul_one,Real.sqrt_sq (by positivity),inv_inv]
    congr 1
    funext k
    simp [unitDir,hz]
  have c : cov (C.center i) x (fun k => z k) = ξ := by
    apply b.ext
    intro k
    simp [cov,b,z,covector]
  unfold chartValue
  rw [a]
  dsimp only
  rw [c]

lemma pieceApprox (hM : Closed M) (g : RiemannianMetric M) (h : D.Metric) (k : T.Metric)
    {σ : Symbol D T} (hσ : OnSphere g σ) {ε : ℝ} (he : 0 < ε) (i : C.atlas.Index)
    {S : Set M} (hc : IsCompact S) (hs : S ⊆ C.base ⁻¹' (C.atlas.chart i).source) :
    ∃ F : Phase M → Mat D T, (∀ u v, ContDiff ℝ ∞ (fun z => F z u v)) ∧
      ∀ x ∈ S, ∀ ξ : Cotangent M x, ξ (Geometry.sharp g x ξ) = 1 →
        ∀ v, lengthAt k x (piece C i F x ξ v - σ x ξ v) ≤ ε * lengthAt h x v := by
  obtain ⟨b,hb,hB⟩ := matrixBound h k (C.center i) hc (fun y hy => C.domain i y (hs hy))
  let V := (C.atlas.chart i ∘ C.base) '' S
  have hv : IsCompact V := hc.image_of_continuousOn
    ((C.atlas.chart i).continuousOn.comp C.base.continuous.continuousOn hs)
  let W := V ×ˢ Metric.sphere (0 : E M.dim) 1
  have hw : IsCompact W := hv.prod (isCompact_sphere _ _)
  have hsub : ∀ z ∈ W, z.1 ∈ patch C.atlas i ∧ z.2 ≠ 0 := by
    rintro ⟨y,z⟩ ⟨⟨w,hw,rfl⟩,hz⟩
    exact ⟨(C.atlas.chart i).map_source (hs hw),by change z ≠ 0; intro e; simp [e] at hz⟩
  obtain ⟨F,hF,hf⟩ := approxMatrix hw _ (valueCont C hM g i hσ hsub) (div_pos he hb)
  refine ⟨F,hF,?_⟩
  intro x hx ξ hξ v
  have hn : ξ ≠ 0 := fun h => by simp [h] at hξ
  let z := covector C i x ξ
  have hz : z ≠ 0 := covector_ne C i hn
  let p := (C.atlas.chart i (C.base x),unitDir z)
  have hp : p ∈ W := ⟨⟨x,hx,rfl⟩,by simp [p,unitDir,norm_smul,hz]⟩
  have hf' := hf p hp
  have eq : chartValue C g i σ p = encode (C.center i) x (σ x ξ) := valueEq C g i σ x (hs hx) ξ hξ
  rw [eq] at hf'
  refine (hB x hx (F p - encode (C.center i) x (σ x ξ)) v _ ?_).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀' hb).mp hf') (Real.sqrt_nonneg _))
  simp only [piece,decode,encode,map_sub,LinearMap.sub_apply,Matrix.toLin'_toMatrix',
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  rfl

lemma sumField (hM : Closed M) {ι : Type} [Fintype ι]
    (a : ι → BundleCalculus.Field C.atlas T.rank D.rank) (σ : ι → Symbol D T)
    (ha : ∀ l, BundleCalculus.Symbol C.src C.dst 0 (a l))
    (hs : ∀ l, Represents C (a l) (σ l)) :
    HomogeneousSymbol 0 (fun x ξ => ∑ l, σ l x ξ) := by
  let b : BundleCalculus.Field C.atlas T.rank D.rank := fun i z => ∑ l, a l i z
  have hr : Represents C b (fun x ξ => ∑ l, σ l x ξ) := by
    intro i x hx ξ hn v
    simp only [b,LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun l _ => hs l i x hx ξ hn v
  refine ⟨C,b,⟨fun i => ⟨?_,?_⟩,matrixLaw C hM hr⟩,hr⟩
  · intro u v t ht z hz r hr
    simp only [b,Matrix.sum_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => ((ha l).1 i).1 u v t ht z hz r hr
  · intro u v
    simp only [b,Matrix.sum_apply]
    exact ContDiffOn.sum fun l _ => ((ha l).1 i).2 u v

lemma weightedError {ι : Type} [Fintype ι] (k : T.Metric) (x : M)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (u : ι → T.fiber x) (v : T.fiber x) (δ : ℝ)
    (hu : ∀ i, w i ≠ 0 → lengthAt k x (u i - v) ≤ δ) :
    lengthAt k x ((∑ i, (w i : ℂ) • u i) - v) ≤ δ := by
  let := fiberCore k x
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ) (F := T.fiber x)
  let := InnerProductSpace.Core.toNormedSpace (𝕜 := ℂ) (F := T.fiber x)
  have e : (∑ i, (w i : ℂ) • u i) - v = ∑ i, (w i : ℂ) • (u i - v) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,← Complex.ofReal_sum,hs,
      Complex.ofReal_one,one_smul]
  rw [e]
  change ‖∑ i, (w i : ℂ) • (u i - v)‖ ≤ δ
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i)]
      by_cases he : w i = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_left (hu i he) (hw i)
    _ = δ := by rw [← Finset.sum_mul,hs,one_mul]

lemma denseZero (hM : Closed M) (g : RiemannianMetric M) (h : D.Metric) (k : T.Metric)
    {σ : Symbol D T} (hσ : OnSphere g σ) {ε : ℝ} (he : 0 < ε) :
    ∃ τ, HomogeneousSymbol 0 τ ∧ Bound g h k (τ-σ) ε := by
  classical
  let _ := hM.1
  obtain ⟨C⟩ := frames hM D T
  let W := fun i => C.base ⁻¹' (C.atlas.chart i).source
  have ho (i) : IsOpen (W i) := (C.atlas.chart i).open_source.preimage C.base.continuous
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover W ho (fun x _ =>
    Set.mem_iUnion.mpr (C.atlas.cover (C.base x)))
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun j : J => W j.val) (fun _ => ho _) (by simpa only [Set.iUnion_subtype] using hJ)
  choose F hF hB using fun j : J => pieceApprox C hM g h k hσ he j.val
    (isClosed_tsupport (ρ j)).isCompact (hρ j)
  let a := fun j : J => pieceField C j.val (ρ j) (F j)
  let τ : J → Symbol D T := fun j x ξ => (ρ j x : ℂ) • piece C j.val (F j) x ξ
  have ht := sumField C hM a τ
    (fun j => pieceSmooth C hM j.val (ρ j) (ρ j).contMDiff (hρ j) (F j) (hF j))
    (fun j => pieceRep C hM j.val (ρ j) (hρ j) (F j))
  refine ⟨_,ht,(boundIff he.le).mpr ?_⟩
  intro x ξ hx v
  have e := ρ.sum_eq_one (Set.mem_univ x)
  rw [finsum_eq_sum_of_fintype] at e
  simp only [Pi.sub_apply,LinearMap.sub_apply,LinearMap.sum_apply,τ,LinearMap.smul_apply]
  exact weightedError k x (fun j => ρ j x) (fun j => ρ.nonneg j x) e
    (fun j => piece C j.val (F j) x ξ v) (σ x ξ v) _ fun j hj =>
      hB j x (subset_closure hj) ξ hx v

lemma denseOrder (hM : Closed M) (g : RiemannianMetric M) (h : D.Metric) (k : T.Metric)
    (m : ℝ) {σ : Symbol D T} (hσ : OnSphere g σ) {ε : ℝ} (he : 0 < ε) :
    ∃ τ, HomogeneousSymbol m τ ∧ Bound g h k (τ-σ) ε := by
  obtain ⟨τ,ht,hb⟩ := denseZero hM g h k hσ he
  obtain ⟨P,hp⟩ := Quantize.quantize hM ht
  obtain ⟨Q,hq⟩ := Quantize.quantize hM (scalarSymbol g hM D m)
  have hc := LocalCalculus.composition hM hq hp
  rw [zero_add] at hc
  obtain ⟨C,K,a,_,_,ha,hr⟩ := hc
  refine ⟨fun x ξ => (τ x ξ).comp (radial g D m x ξ),⟨C,a,ha.1,hr⟩,he.le,?_⟩
  intro x ξ hx v
  simpa [radial,hx] using hb.2 x ξ hx v

theorem extension : Spec.extension := by
  intro M hM d ν g D T s t X Y
  refine ⟨?_,fun hp L hl => classical X Y hp hl,?_⟩
  · intro σ hσ
    choose τ ht hb using fun n : ℕ => denseOrder hM g X.h Y.h (s-t) hσ
      (show 0 < 1 / ((n:ℝ)+1) by positivity)
    apply quantizedOfSequence hM X Y τ ht
    intro ε he
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn
    exact (hb n).mono (le_of_lt hn)
  · intro σ τ L K hl hk b hb
    exact lipschitz hM X Y hl hk hb
end Density
end IndexGeometry.GEO12.CalkinSymbol
