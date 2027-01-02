import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Realization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.UnboundedSpectral
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

noncomputable section
namespace IndexGeometry.GEO12.Realization
open Psi Sobolev.Scale C01_04 ExpandedFA.Unbounded FourVolumeAnalysis.AN09
open ExpandedFA.Fredholm Set MeasureTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {M : Manifold} {D : SmoothBundle M ℂ} {d : PositiveDensity M}
  {A : Sobolev.Partition D Set.univ}

private lemma dualZero (hM : Closed M) (ν : Sobolev.DensityMeasure d) (g : D.Metric)
    (Y : Sobolev.Scale.Model d A 0) {t : ℝ} (ht : t = -0)
    (Z : Sobolev.Scale.Model d A t) :
    ∃ (j : D.sections →ₗ[ℂ] Y.V) (k : D.sections →ₗ[ℂ] Z.V) (U : Z.V ≃L[ℂ] Y.V),
      SmoothCoordinates ν Y j ∧ SmoothCoordinates ν Z k ∧
      ∀ f v, inner ℂ (U (k v)) (j f) = Sobolev.l2Pair ν g univ f.val v.val := by
  subst t
  obtain ⟨p⟩ := dualData hM ν g Y Z
  exact ⟨_,_,_,p.hj,p.hk,p.pair⟩

theorem coordinates : Spec.coordinates := by
  intro M hM D d ν g A Y
  obtain ⟨j,k,U,hj,hk,hp⟩ := dualZero hM ν g Y (neg_zero.symm) Y
  have eq : k = j := by
    ext f
    exact (hk.2.2 f _).mp ((hj.2.2 f _).mpr rfl)
  subst k
  let B := U.toContinuousLinearMap
  have pos : 0 ≤ B := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have c : Continuous (fun y => inner ℂ (B y) y) := B.continuous.inner continuous_id
    refine hj.2.1.induction_on (p := fun y => ((inner ℂ (B y) y).re : ℂ) = inner ℂ (B y) y ∧ 0 ≤ (inner ℂ (B y) y).re) x ?_ ?_
    · exact (isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp c)) c).inter (isClosed_le continuous_const (Complex.continuous_re.comp c))
    intro f
    change ((inner ℂ (U (j f)) (j f)).re : ℂ) = _ ∧ 0 ≤ (inner ℂ (U (j f)) (j f)).re
    change ((inner ℂ (U (j f)) (j f)).re : ℂ) = inner ℂ (U (j f)) (j f) ∧ _
    rw [hp]
    refine ⟨?_,(positivePair hM ν g A f).1⟩
    let : MeasurableSpace M := borel M
    have hc : conj (Sobolev.l2Pair ν g univ f.val f.val) = Sobolev.l2Pair ν g univ f.val f.val := by
      unfold Sobolev.l2Pair
      rw [← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (g.hermitian x _ _).symm)
    exact Complex.conj_eq_iff_re.mp hc
  let S := CFC.sqrt B
  have sq (x) : S (S x) = U x :=
    DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self B pos) x
  have inj : Function.Injective S := fun x y h =>
    U.injective (by rw [← sq,← sq,h])
  have sur : Function.Surjective S := fun y =>
    ⟨S (U.symm y),(sq _).trans (U.apply_symm_apply _)⟩
  let e := ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  refine ⟨e,e.toLinearEquiv.toLinearMap.comp j,?_,?_⟩
  · convert hj using 1
    ext f
    exact e.symm_apply_apply _
  · intro f v
    change inner ℂ (S (j v)) (S (j f)) = _
    have hs := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (show 0 ≤ S from CFC.sqrt_nonneg B)).isSymmetric
    exact (hs (S (j v)) (j f)).symm.trans (by change inner ℂ (S (S _)) _ = _; rw [sq,hp])

private lemma indexZero {m t : ℝ} {P : Action D D} (hM : Closed M) (hp : Elliptic m P)
    (ν : Sobolev.DensityMeasure d) (g : D.Metric)
    (hs : ∀ f v, Sobolev.l2Pair ν g univ (P f).val v.val =
      Sobolev.l2Pair ν g univ f.val (P v).val) (ht : t = 0+m)
    (X : Sobolev.Scale.Model d A t) (Y : Sobolev.Scale.Model d A 0) :
    ∃ L, ExtendsAction ν X Y P L ∧ ∃ hf : IsFredholm L, fredholmIndex L hf = 0 := by
  subst t
  obtain ⟨K,hK,_,_,_,h⟩ := (elliptic hM hp ν g g A A).2.2
  have eq : K = LinearMap.ker P := by
    ext v
    exact (hK v).trans (null_iff_adjoint hM A g g P hs v)
  obtain ⟨Z⟩ := model_exists (d := d) hM A (-0)
  obtain ⟨_,_,_,_,L,_,_,_,_,he,hf,_,_,_,hi⟩ := h 0 X Y Z
  exact ⟨L,he,hf,hi.trans (by rw [eq,sub_self])⟩

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I L : E →L[ℂ] H}

private lemma shift (hc : IsCompactOperator I) (hf : IsFredholm L)
    (hi : fredholmIndex L hf = 0) (z : ℂ)
    (hin : ∀ x, L x + z • I x = 0 → x = 0) :
    ∃ e : E ≃L[ℂ] H, ∀ x, e x = L x + z • I x := by
  let F := L + z • I
  obtain ⟨hF,hz⟩ := IndexGeometry.AN10.Fredholm.compactPerturbation L hf (z • I)
    ((ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr (hc.smul z))
  have hk : F.ker = ⊥ := LinearMap.ker_eq_bot.mpr
    ((injective_iff_map_eq_zero F).mpr hin)
  have ht : F.range = ⊤ := by
    have h : (Module.finrank ℂ F.ker : ℤ) - Module.finrank ℂ (H ⧸ F.range) = 0 := hz.trans hi
    rw [hk,finrank_bot] at h
    have : FiniteDimensional ℂ (H ⧸ F.range) := hF.2.2
    have : Subsingleton (H ⧸ F.range) := Module.finrank_zero_iff.mp (by omega : Module.finrank ℂ (H ⧸ F.range) = 0)
    exact top_unique fun y _ => (Submodule.Quotient.mk_eq_zero F.range).mp (Subsingleton.elim _ _)
  exact ⟨ContinuousLinearEquiv.ofBijective F hk ht,fun _ => rfl⟩

private lemma imaginaryShift (hc : IsCompactOperator I) (hf : IsFredholm L)
    (hi : fredholmIndex L hf = 0) (hin : Function.Injective I)
    (hs : ∀ x y, inner ℂ (L x) (I y) = inner ℂ (I x) (L y))
    (z : ℂ) (hz : conj z ≠ z) :
    ∃ e : E ≃L[ℂ] H, ∀ x, e x = L x + z • I x := by
  apply shift hc hf hi z
  intro x hx
  have h := hs x x
  rw [eq_neg_of_add_eq_zero_left hx, inner_neg_left,inner_neg_right,
    inner_smul_left,inner_smul_right,neg_inj] at h
  have he := (mul_eq_zero.mp (show (conj z - z) * inner ℂ (I x) (I x) = 0 by
    rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hz)
  exact hin ((inner_self_eq_zero.mp he).trans (map_zero I).symm)

private lemma maximal (hc : IsCompactOperator I) (hf : IsFredholm L)
    (hi : fredholmIndex L hf = 0) (hin : Function.Injective I)
    (hs : ∀ x y, inner ℂ (L x) (I y) = inner ℂ (I x) (L y)) :
    (∀ u v, (∃ x, I x = u ∧ L x = v) ↔ ∀ y, inner ℂ v (I y) = inner ℂ u (L y)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * (‖I x‖ + ‖L x‖) := by
  have hn : conj Complex.I ≠ Complex.I := by
    intro h
    have he := congrArg Complex.im h
    norm_num at he
  obtain ⟨a,ha⟩ := imaginaryShift hc hf hi hin hs Complex.I hn
  obtain ⟨b,hb⟩ := imaginaryShift hc hf hi hin hs (conj Complex.I) (by rw [starRingEnd_self_apply]; exact Ne.symm hn)
  constructor
  · intro u v
    constructor
    · rintro ⟨x,rfl,rfl⟩
      exact hs x
    intro hv
    obtain ⟨x,hx⟩ := a.surjective (v + Complex.I • u)
    rw [ha] at hx
    have hu : I x = u := by
      apply ext_inner_right ℂ
      intro w
      obtain ⟨y,rfl⟩ := b.surjective w
      have eq := congrArg (fun t => inner ℂ t (I y)) hx
      simp only [inner_add_left,inner_smul_left,hs,hv] at eq
      rw [hb,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right]
      exact eq
    rw [hu] at hx
    exact ⟨x,hu,add_right_cancel hx⟩
  · refine ⟨‖a.symm.toContinuousLinearMap‖ + 1,by positivity,fun x => ?_⟩
    calc
      ‖x‖ = ‖a.symm.toContinuousLinearMap (a x)‖ := by simp
      _ ≤ _ := a.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := by
        apply mul_le_mul (by linarith) _ (norm_nonneg _) (by positivity)
        rw [ha,add_comm ‖I x‖]
        simpa [norm_smul] using norm_add_le (L x) (Complex.I • I x)

private lemma makeOperator (hin : Function.Injective I) (hd : DenseRange I)
    (hm : ∀ u v, (∃ x, I x = u ∧ L x = v) ↔ ∀ y, inner ℂ v (I y) = inner ℂ u (L y)) :
    ∃ T : Operator ℂ H H, T.domain = I.range ∧
      (∀ u v, (u,v) ∈ T.graph ↔ ∃ x, I x = u ∧ L x = v) ∧ SymmetricSpec.selfAdjoint T := by
  let r := LinearEquiv.ofInjective I.toLinearMap hin
  let T : Operator ℂ H H := ⟨I.range,L.toLinearMap.comp r.symm.toLinearMap⟩
  have hg (u v) : (u,v) ∈ T.graph ↔ ∃ x, I x = u ∧ L x = v := by
    rw [LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨y,hy,hv⟩
      exact ⟨r.symm y,(congrArg Subtype.val (r.apply_symm_apply y)).trans hy,hv⟩
    · rintro ⟨x,rfl,rfl⟩
      exact ⟨r x,rfl,congrArg L (r.symm_apply_apply x)⟩
  have den : Dense (T.domain : Set H) := hd
  refine ⟨T,rfl,hg,den,?_⟩
  change T = T.adjoint
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint den]
  ext ⟨u,v⟩
  rw [hg,hm,Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    obtain ⟨x,rfl,rfl⟩ := (hg _ _).mp hab
    apply sub_eq_zero.mpr
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (h x).symm
  · intro h x
    have eq := sub_eq_zero.mp (h _ _ ((hg _ _).mpr ⟨x,rfl,rfl⟩))
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) eq.symm

theorem realization : Spec.realization := by
  intro M hM D m P hm hp d ν g hs A X Y H _ _ _ e j hj
  obtain ⟨J,hc,hJ⟩ := compact_inclusion hM X Y hm
  obtain ⟨K,hK,hf,hi⟩ := indexZero hM hp ν g hs (zero_add m).symm X Y
  let I := e.toContinuousLinearMap.comp J
  let L := e.toContinuousLinearMap.comp K
  have ci : IsCompactOperator I := hc.clm_comp e.toContinuousLinearMap
  have inj : Function.Injective I := by
    intro x y h
    have he : J x = J y := e.injective h
    apply X.e.symm.injective
    apply Subtype.ext
    rw [← hJ,← hJ,he]
  have fi : ∃ h : IsFredholm L, fredholmIndex L h = 0 := by
    obtain ⟨h,hh⟩ := IndexGeometry.AN10.Fredholm.transportIndex K hf
      (ContinuousLinearEquiv.refl ℂ X.V) e
    exact ⟨h,hh.trans hi⟩
  obtain ⟨fl,il⟩ := fi
  obtain ⟨i,di,hi'⟩ := Quantize.smoothMap hM ν X
  have ei (f) : I (i f) = j f := by
    apply e.symm.injective
    change e.symm (e (J (i f))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ((hj.1.2.2 f _).mp (by rw [hJ]; exact (hi' f _).mpr rfl)).symm
  have el (f) : L (i f) = j (P f) := by
    apply e.symm.injective
    change e.symm (e (K (i f))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ((hj.1.2.2 _ _).mp (hK f _ ((hi' f _).mpr rfl))).symm
  have den : DenseRange I := by
    have dj : DenseRange j := by
      have he := e.surjective.denseRange.comp hj.1.2.1 e.continuous
      change DenseRange (fun x => e (e.symm (j x))) at he
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using he
    exact dj.mono (by rintro _ ⟨f,rfl⟩; exact ⟨_,ei f⟩)
  have sym (x y) : inner ℂ (L x) (I y) = inner ℂ (I x) (L y) := by
    refine di.induction_on₂ (p := fun x y => inner ℂ (L x) (I y) = inner ℂ (I x) (L y))
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
    intro f v
    rw [el,ei,ei,el,hj.2,hj.2,hs]
  obtain ⟨hmax,bound⟩ := maximal ci fl il inj sym
  obtain ⟨T,ht,hg,sa⟩ := makeOperator inj den hmax
  have closed := (IndexGeometry.AN10.UnboundedSpectral.spectral T sa).1
  refine ⟨I,L,T,inj,ci,?_,?_,ht,hg,?_,?_,sa,closed,bound,?_⟩
  · intro x
    change (Y.e.symm (e.symm (e (J x)))).val = _
    rw [ContinuousLinearEquiv.symm_apply_apply,hJ]
  · intro f x hx
    change Regular ν _ (Y.e.symm (e.symm (e (K x)))).val
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hK f x hx
  · intro u v
    rw [hg,hmax]
    constructor
    · intro h f
      rw [← ei,← el,h]
    · intro h y
      refine di.induction_on (p := fun x => inner ℂ v (I x) = inner ℂ u (L x)) y
        (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro f
      rw [ei,el,h]
  · apply Set.Subset.antisymm
    · apply closure_minimal _ closed
      rintro _ ⟨f,rfl⟩
      exact (hg _ _).mpr ⟨_,ei f,el f⟩
    · rintro ⟨u,v⟩ huv
      obtain ⟨x,rfl,rfl⟩ := (hg _ _).mp huv
      refine di.induction_on (p := fun x => (I x,L x) ∈ closure (Set.range
        (fun f => (j f,j (P f))))) x (isClosed_closure.preimage
          (I.continuous.prodMk L.continuous)) ?_
      intro f
      rw [ei,el]
      exact subset_closure ⟨f,rfl⟩
  · intro a ha
    obtain ⟨b,hb⟩ := shift ci fl il a (by
      intro x hx
      by_contra hn
      have h := ha x hn
      rw [hx,inner_zero_right] at h
      exact lt_irrefl 0 h)
    exact ⟨b.symm.toContinuousLinearMap,ci.comp_clm _,fun y =>
      (hb _).symm.trans (b.apply_symm_apply y),fun x => by
        rw [← hb]; exact b.symm_apply_apply _⟩

end IndexGeometry.GEO12.Realization
