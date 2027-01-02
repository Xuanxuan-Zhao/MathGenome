import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC02_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Realization
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.C02_01
open Psi Sobolev.Scale Realization ExpandedFA.Fredholm Operators C01_04
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

open private indexZero shift from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Realization
open private ip addIP symmIP adjBlock lapEll lapSym from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma partialInverse (I L : E →L[ℂ] H) (hin : Function.Injective I)
    (hc : IsCompactOperator I) (hf : IsFredholm L) (hi : fredholmIndex L hf = 0)
    (sym : ∀ x y, inner ℂ (L x) (I y) = inner ℂ (I x) (L y))
    (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    (hk : ∀ y, y ∈ K ↔ ∃ x, I x = y ∧ L x = 0) :
    ∃ G : H →L[ℂ] E,
      (∀ y z, inner ℂ (I (G y)) z = inner ℂ y (I (G z))) ∧
      (∀ y ∈ K, G y = 0) ∧
      (∀ y, L (G y) = y - K.starProjection y) ∧
      ∀ x, I (G (L x)) = I x - K.starProjection (I x) := by
  let p := K.starProjection
  have fixp {y} (hy : y ∈ K) : p y = y := Submodule.starProjection_eq_self_iff.mpr hy
  have pp (y) : p (p y) = p y := fixp (K.starProjection_apply_mem y)
  have pl (x) : p (L x) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff K).mpr
    intro y hy
    obtain ⟨z,rfl,hz⟩ := (hk y).mp hy
    rw [← sym,hz,inner_zero_left]
  -- The projection repairs the kernel without changing the index.
  obtain ⟨b,hb⟩ := shift (I := p.comp I) (L := L) (hc.clm_comp p) hf hi 1 (by
    intro x hx
    simp only [one_smul,ContinuousLinearMap.comp_apply] at hx
    have he := congrArg p hx
    rw [map_add,pl,pp,zero_add,map_zero] at he
    rw [he,add_zero] at hx
    apply hin
    rw [map_zero,← fixp ((hk _).mpr ⟨x,rfl,hx⟩),he])
  have be (x) : b x = L x + p (I x) := by simpa using hb x
  let G := b.symm.toContinuousLinearMap.comp (ContinuousLinearMap.id ℂ H - p)
  have eq (y) : L (G y) + p (I (G y)) = y - p y := by
    rw [← be]
    exact b.apply_symm_apply _
  have pg (y) : p (I (G y)) = 0 := by
    have h := congrArg p (eq y)
    rwa [map_add,pl,zero_add,pp,map_sub,pp,sub_self] at h
  have lg (y) : L (G y) = y - p y := by simpa only [pg,add_zero] using eq y
  have orth (y z) : inner ℂ (I (G y)) (p z) = 0 := by
    have h := Submodule.starProjection_inner_eq_zero (I (G y)) _ (K.starProjection_apply_mem z)
    change inner ℂ (I (G y) - p (I (G y))) (p z) = 0 at h
    rwa [pg,sub_zero] at h
  refine ⟨G,?_,?_,lg,?_⟩
  · intro y z
    have h := sym (G y) (G z)
    rw [lg,lg,inner_sub_left,inner_sub_right,orth,
      inner_eq_zero_symm.mp (orth z y),sub_zero,sub_zero] at h
    exact h.symm
  · intro y hy
    change b.symm (y - p y) = 0
    rw [fixp hy,sub_self,map_zero]
  · intro x
    have hx : L (x - G (L x)) = 0 := by rw [map_sub,lg,pl,sub_zero,sub_self]
    have he := fixp ((hk _).mpr ⟨_,rfl,hx⟩)
    rw [map_sub,map_sub,pg,sub_zero] at he
    rw [he,sub_sub_cancel]

variable {M : Manifold} {D : SmoothBundle M ℂ} {d : PositiveDensity M}
  {B : Sobolev.Partition D Set.univ} {ν : Sobolev.DensityMeasure d}

private lemma graphAt {t : ℝ} (ht : t = 2 - 2)
    {X : Sobolev.Scale.Model d B 2} {Y : Sobolev.Scale.Model d B t}
    {P : Action D D} {L : X.V →L[ℂ] Y.V} (ext : ExtendsAction ν X Y P L) (x : X.V) :
    DistributionGraph ν B B 2 P (X.e.symm x).val (Y.e.symm (L x)).val := by
  subst t
  exact ⟨2,X,Y,L,x,ext,rfl,rfl⟩

omit [CompleteSpace H] in
private lemma smoothPreimage (hM : Closed M) {P : Action D D} (hp : Elliptic 2 P)
    (g : D.Metric) {X : Sobolev.Scale.Model d B 2} {Y : Sobolev.Scale.Model d B 0}
    {e : Y.V ≃L[ℂ] H} {j : D.sections →ₗ[ℂ] H} (hj : L2Coordinates ν g Y e j)
    {I L : X.V →L[ℂ] H}
    (inc : ∀ x, (Y.e.symm (e.symm (I x))).val = (X.e.symm x).val)
    (ext : ExtendsAction ν X Y P (e.symm.toContinuousLinearMap.comp L))
    (x : X.V) (f : D.sections) (hx : L x = j f) : ∃ u, I x = j u := by
  have hg := graphAt (by norm_num) ext x
  change DistributionGraph ν B B 2 P _ (Y.e.symm (e.symm (L x))).val at hg
  rw [hx] at hg
  obtain ⟨v,hv,hs⟩ := (regularity M hM ℂ D d ν B).1 f
  have hr : Regular ν f.val (Y.e.symm (e.symm (j f))).val := (hj.1.2.2 f _).mpr rfl
  rw [regular_unique hr hv] at hg
  have hu : ∀ k : ℕ, (X.e.symm x).val ∈ Sobolev.H B (k : ℝ) := by
    intro k
    obtain ⟨_,_,he⟩ := (elliptic hM hp ν g g B B).2.1 (k - 2)
    simpa only [sub_add_cancel] using (he _ _ hg (hs _)).1
  obtain ⟨u,hu⟩ := ((regularity M hM ℂ D d ν B).2.1 _).mp hu
  refine ⟨u,e.symm.injective (Eq.symm ?_)⟩
  apply (hj.1.2.2 u _).mp
  rwa [inc]

private lemma energy (hM : Closed M) {n : ℕ} {C : FirstOrderComplex M ℂ n}
    {A : C.Adjoints} (μ : Sobolev.DensityMeasure A.density)
    (i : Fin n) (f : (C.B i).sections) :
    0 ≤ (ip μ (A.metric i) (C.laplacian A i f) f).re := by
  obtain ⟨U⟩ := partition_exists hM (C.B (prev i))
  obtain ⟨V⟩ := partition_exists hM (C.B (nextDeg i))
  simp only [FirstOrderComplex.laplacian,LinearMap.add_apply,LinearMap.comp_apply,addIP hM]
  rw [adjBlock hM,symmIP μ _ (C.adjointBlock A i _ _),← adjBlock hM μ i (nextDeg i),
    Complex.add_re,Complex.conj_re]
  exact add_nonneg (positivePair hM μ _ U _).1 (positivePair hM μ _ V _).1

theorem green : result := by
  intro M hM n C hell A μ i B X Y H _ _ _ e j hj
  have hp := lapEll hM hell A i
  have hs := lapSym hM μ i
  obtain ⟨I,L,T,hin,hc,inc,ext,dom,graph,_,_,sa,_,_,res⟩ :=
    Realization.realization hM (by norm_num : (0:ℝ) < 2) hp μ (A.metric i) hs X Y e j hj
  obtain ⟨a,da,ha⟩ := Quantize.smoothMap hM μ X
  have ia (f) : I (a f) = j f := by
    apply e.symm.injective
    symm
    apply (hj.1.2.2 f _).mp
    rw [inc]
    exact (ha f _).mpr rfl
  have la (f) : L (a f) = j (C.laplacian A i f) := by
    apply e.symm.injective
    exact ((hj.1.2.2 _ _).mp (ext f _ ((ha f _).mpr rfl))).symm
  have sym (x y) : inner ℂ (L x) (I y) = inner ℂ (I x) (L y) := by
    refine da.induction_on₂ (p := fun x y => inner ℂ (L x) (I y) = inner ℂ (I x) (L y))
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
    intro f g
    rw [la,ia,ia,la,hj.2,hj.2]
    exact (hs g f).symm
  have nn (x) : 0 ≤ (inner ℂ (I x) (L x)).re := by
    refine da.induction_on (p := fun x => 0 ≤ (inner ℂ (I x) (L x)).re) x
      (isClosed_le continuous_const (by fun_prop)) ?_
    intro f
    rw [ia,la,hj.2]
    exact energy hM μ i f
  refine ⟨I,L,T,hin,hc,inc,ext,dom,graph,sa,nn,?_,?_⟩
  · have hpos (x : X.V) (hx : x ≠ 0) :
        0 < (inner ℂ (I x) (L x + ((1:ℝ) : ℂ) • I x)).re := by
      have hix : I x ≠ 0 := fun h => hx (hin (h.trans (map_zero I).symm))
      rw [Complex.ofReal_one,one_smul,inner_add_right,Complex.add_re]
      exact add_pos_of_nonneg_of_pos (nn x) ((re_inner_self_pos (𝕜 := ℂ)).mpr hix)
    simpa only [Complex.ofReal_one,one_smul] using res 1 hpos
  obtain ⟨F,hF,hf,hidx⟩ := indexZero hM hp μ (A.metric i) hs (zero_add _).symm X Y
  obtain ⟨hf',hi'⟩ := IndexGeometry.AN10.Fredholm.transportIndex F hf
    (ContinuousLinearEquiv.refl ℂ X.V) e
  have eq : e.toContinuousLinearMap.comp (F.comp
      (ContinuousLinearEquiv.refl ℂ X.V).toContinuousLinearMap) = L := by
    rw [EllipticRegularity.uniqueExtension hM hF ext]
    apply ContinuousLinearMap.ext
    intro x
    exact e.apply_symm_apply _
  have fl : ∃ h : IsFredholm L, fredholmIndex L h = 0 := by
    rw [← eq]
    exact ⟨hf',hi'.trans hidx⟩
  obtain ⟨hl,il⟩ := fl
  let K := (C.harmonic A i).map j
  obtain ⟨_,_,_,fin,_⟩ := (elliptic hM hp μ (A.metric i) (A.metric i) B B).2.2
  let : FiniteDimensional ℂ (C.harmonic A i) := fin
  let : FiniteDimensional ℂ K := by unfold K; infer_instance
  have smooth := smoothPreimage hM hp (A.metric i) hj inc ext
  have hk (y) : y ∈ K ↔ ∃ x, I x = y ∧ L x = 0 := by
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨a f,ia f,by rw [la,show C.laplacian A i f = 0 from hf,map_zero]⟩
    · rintro ⟨x,rfl,hx⟩
      obtain ⟨f,hf⟩ := smooth x 0 (hx.trans (map_zero j).symm)
      have ax := hin ((ia f).trans hf.symm)
      refine ⟨f,?_,hf.symm⟩
      change C.laplacian A i f = 0
      apply hj.1.1
      change e.symm (j (C.laplacian A i f)) = e.symm (j 0)
      rw [← la,ax,hx,map_zero j]
  obtain ⟨G,hG,hz,lg,gl⟩ := partialInverse I L hin hc hl il sym K hk
  refine ⟨K.starProjection,G,K.starProjection_apply_mem,
    fun y v hv => Submodule.starProjection_inner_eq_zero y v hv,hG,hz,lg,gl,?_⟩
  intro f
  obtain ⟨v,_,hv⟩ := K.starProjection_apply_mem (j f)
  apply smooth _ (f-v)
  rw [lg,map_sub,hv]

end IndexGeometry.GEO12.C02_01
