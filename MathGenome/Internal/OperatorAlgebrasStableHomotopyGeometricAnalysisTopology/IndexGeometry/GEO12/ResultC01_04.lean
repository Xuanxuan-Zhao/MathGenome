import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Fredholm

noncomputable section
namespace IndexGeometry.GEO12.C01_04
open Psi Sobolev.Scale ExpandedFA.Fredholm Quantize EllipticRegularity
open Set MeasureTheory
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 1200000

section
open JointExpansions.AN19
-- Positivity on sections, including pointwise definiteness.
lemma positiveAtlas {n r : ℕ} {A : SmoothAtlas n} {R : FrameBundle A r}
    (L : FiniteLocalization A) (H : JointExpansions.AN19.HermitianMetric R)
    (μ : JointExpansions.AN19.PositiveDensity A)
    (v : BundleSection R) (hv : SmoothSection v) :
    0 ≤ (hermitianPairing L H μ v v).re ∧
    (hermitianPairing L H μ v v = 0 → ∀ k x, L.cut k x ≠ 0 →
      chartValue v (L.idx k) x = 0) := by
  let F (k : Fin L.count) (x : E n) := L.cut k x *
    fiberPair (H.gram (L.idx k) x) (chartValue v (L.idx k) x)
      (chartValue v (L.idx k) x) * (μ.weight (L.idx k) x : ℂ)
  have hc (k) : Continuous (F k) := Fredholm.pair_cont H μ v hv _ _
  have hi (k) : Integrable (F k) volume :=
    pair_integrable H μ hv hv _ _
  have pos (k x) (hχ : L.cut k x ≠ 0) (hx : chartValue v (L.idx k) x ≠ 0) :
      0 < (F k x).re := by
    have ht := (L.cut k).tsupport_subset (subset_closure (s := Function.support (L.cut k)) hχ)
    obtain ⟨him,hr⟩ := L.nonneg k x
    have hp := lt_of_le_of_ne hr (fun e => hχ (Complex.ext e.symm him))
    simp only [F,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,him,zero_mul,mul_zero,sub_zero]
    exact mul_pos (mul_pos hp (H.positive _ _ ht _ hx)) (μ.positive _ _ ht)
  have hn (k) : 0 ≤ fun x => (F k x).re := by
    intro x
    by_cases h : L.cut k x = 0
    · simp [F,h]
    by_cases e : chartValue v (L.idx k) x = 0
    · simp [F,e,fiberPair]
    exact (pos k x h e).le
  have eq : (∑ k, ∫ x, (F k x).re) = (hermitianPairing L H μ v v).re := by
    have he (k) : (∫ x, (F k x).re) = (∫ x, F k x).re := integral_re (hi k)
    simp_rw [he]
    rw [← Complex.re_sum]
    rfl
  refine ⟨eq ▸ Finset.sum_nonneg (fun k _ => integral_nonneg (hn k)),?_⟩
  intro hz k x hx
  rw [hz,Complex.zero_re] at eq
  have zero : (fun y => (F k y).re) = 0 := by
    apply (Continuous.ae_eq_iff_eq volume (Complex.continuous_re.comp (hc k))
      (continuous_const (y := (0 : ℝ)))).mp
    apply (integral_eq_zero_iff_of_nonneg (hn k) (hi k).re).mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => integral_nonneg (hn j))).mp eq k
      (Finset.mem_univ k)
  by_contra hh
  exact (pos k x hx hh).ne' (congrFun zero x)
end

variable {M : Manifold} {D T : SmoothBundle M ℂ} {d : PositiveDensity M}
  {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s m : ℝ}
  {P : Action D T} {ν : Sobolev.DensityMeasure d}

lemma positivePair (hM : Closed M) (ν : Sobolev.DensityMeasure d) (g : T.Metric)
    (B : Sobolev.Partition T univ) (v : T.sections) :
    0 ≤ (Sobolev.l2Pair ν g univ v.val v.val).re ∧
    (Sobolev.l2Pair ν g univ v.val v.val = 0 → v = 0) := by
  have hp := positiveAtlas (localization hM B) (atlasMetric hM g) (atlasDensity T hM d)
    _ (smooth_fieldSection hM v)
  rw [atlas_pair hM g B ν v v] at hp
  refine ⟨hp.1,fun hz => ?_⟩
  apply Subtype.ext
  funext x
  obtain ⟨j,hj⟩ : ∃ j, B.cut j x ≠ 0 := by
    by_contra! he
    simpa [he] using B.unity x (mem_univ x)
  let a := B.center j
  let c := bundleChart T hM a
  have hx := B.subordinate j (subset_closure (s := Function.support (B.cut j)) hj)
  have hs := (bundleSource T hM a x).mpr hx
  have hh := hp.2 hz j (c x) (by
    change localCut hM B j (WithLp.toLp 2 (Sobolev.chart (B.center j) x)) ≠ 0
    rw [localCut_apply hM B j x hx]
    exact_mod_cast hj)
  erw [JointExpansions.AN19.chartValue, dite_eq_left (c.map_source hs)] at hh
  apply (T.coord a x).injective
  change T.coord a x (v.val x) = T.coord a x 0
  rw [map_zero]
  funext i
  have e := congrFun hh i
  change T.coord a (c.symm (c x)) (v.val (c.symm (c x))) i = 0 at e
  rwa [c.left_inv hs] at e

/-- For a formal adjoint on smooth sections, the weak null equation
defines precisely its ordinary kernel. -/
lemma null_iff_adjoint (hM : Closed M) (A : Sobolev.Partition D univ)
    (h : D.Metric) (g : T.Metric) (Q : Action T D)
    (adj : ∀ f v, Sobolev.l2Pair ν g univ (P f).val v.val =
      Sobolev.l2Pair ν h univ f.val (Q v).val) (v : T.sections) :
    Null ν g P v ↔ Q v = 0 := by
  constructor
  · intro hv
    exact (positivePair hM ν h A (Q v)).2 ((adj (Q v) v).symm.trans (hv (Q v)))
  · intro hv f
    let : MeasurableSpace M := borel M
    rw [adj,hv]
    have hz (x : M) : h.h x (f.val x) 0 = 0 := by
      have e := h.linear x 0 (f.val x) (f.val x)
      rw [zero_smul,zero_mul] at e
      rw [h.hermitian,e,star_zero]
    change (∫ x in univ, h.h x (f.val x) 0 ∂ν.μ) = 0
    simp [hz]

structure DualData (ν : Sobolev.DensityMeasure d) (g : T.Metric)
    (Y : Sobolev.Scale.Model d B s) (Z : Sobolev.Scale.Model d B (-s)) where
  j : T.sections →ₗ[ℂ] Y.V
  k : T.sections →ₗ[ℂ] Z.V
  U : Z.V ≃L[ℂ] Y.V
  hj : SmoothCoordinates ν Y j
  hk : SmoothCoordinates ν Z k
  pair : ∀ f v, inner ℂ (U (k v)) (j f) = Sobolev.l2Pair ν g univ f.val v.val

lemma dualData (hM : Closed M) (ν : Sobolev.DensityMeasure d) (g : T.Metric)
    (Y : Sobolev.Scale.Model d B s) (Z : Sobolev.Scale.Model d B (-s)) :
    Nonempty (DualData ν g Y Z) := by
  obtain ⟨j,dj,hj⟩ := smoothMap hM ν Y
  obtain ⟨k,dk,hk⟩ := smoothMap hM ν Z
  obtain ⟨U,hu⟩ := model_dual hM g B ν Y Z
  have pair (f v : T.sections) :
      inner ℂ (U (k v)) (j f) = Sobolev.l2Pair ν g univ f.val v.val := by
    simpa only [Equiv.apply_symm_apply] using hu (Y.e.symm (j f)) (Z.e.symm (k v))
      f v ((hj f _).mpr rfl) ((hk v _).mpr rfl)
  refine ⟨j,k,U,⟨?_,dj,hj⟩,⟨?_,dk,hk⟩,pair⟩
  · apply (injective_iff_map_eq_zero j).mpr
    intro f hf
    apply (positivePair hM ν g B f).2
    rw [← pair,hf,inner_zero_right]
  · apply (injective_iff_map_eq_zero k).mpr
    intro f hf
    apply (positivePair hM ν g B f).2
    rw [← pair,hf,map_zero,inner_zero_left]

variable {g : T.Metric} {Y : Sobolev.Scale.Model d B s}
  {Z : Sobolev.Scale.Model d B (-s)}

/-- On the annihilator, the transpose of the right defect acts by minus
the identity. Taking its input order arbitrarily negative recovers the
same representing distribution in every positive Sobolev space. -/
lemma smoothAnnihilator (hM : Closed M) (p : DualData ν g Y Z)
    {Q : Action T D} (hr : Psi.Smoothing (P.comp Q - LinearMap.id))
    (z : Z.V) (hz : ∀ f, inner ℂ (p.U z) (p.j (P f)) = 0) :
    ∃ v, p.k v = z := by
  suffices ∀ n : ℕ, (Z.e.symm z).val ∈ Sobolev.H B n by
    obtain ⟨v,hv⟩ := ((regularity M hM ℂ T d ν B).2.1 _).mp this
    exact ⟨v,(p.hk.2.2 v z).mp hv⟩
  intro n
  let t := min s (-(n : ℝ))
  obtain ⟨V⟩ := model_exists (d := d) hM B t
  obtain ⟨W⟩ := model_exists (d := d) hM B (-t)
  obtain ⟨q⟩ := dualData hM ν g V W
  obtain ⟨I,_,hi⟩ := model_inclusion Z W (neg_le_neg (min_le_left _ _))
  have test (w : W.V) (f : T.sections) :
      inner ℂ (p.U (I w)) (p.j f) = inner ℂ (q.U w) (q.j f) := by
    refine congrFun (q.hk.2.1.equalizer
      ((p.U.continuous.comp I.continuous).inner (continuous_const (y := p.j f)))
      (q.U.continuous.inner (continuous_const (y := q.j f))) ?_) w
    funext v
    have e : p.k v = I (q.k v) := (p.hk.2.2 v _).mp (by
      rw [hi]
      exact (q.hk.2.2 v _).mpr rfl)
    change inner ℂ (p.U (I (q.k v))) (p.j f) = inner ℂ (q.U (q.k v)) (q.j f)
    rw [← e,p.pair,q.pair]
  obtain ⟨R,hR,_⟩ := Quantize.compact hM ν V Y (.inl hr)
  let w := q.U.symm (-(ContinuousLinearMap.adjoint R (p.U z)))
  have eq : I w = z := by
    apply p.U.injective
    apply ext_inner_right ℂ
    intro y
    refine congrFun (p.hj.2.1.equalizer
      ((continuous_const (y := p.U (I w))).inner continuous_id)
      ((continuous_const (y := p.U z)).inner continuous_id) ?_) y
    funext f
    have he := (p.hj.2.2 _ _).mp (hR f _ ((q.hj.2.2 f _).mpr rfl))
    change inner ℂ (p.U (I w)) (p.j f) = inner ℂ (p.U z) (p.j f)
    rw [test]
    unfold w
    rw [ContinuousLinearEquiv.apply_symm_apply,inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left,← he,LinearMap.sub_apply,
      LinearMap.comp_apply,LinearMap.id_apply,map_sub,inner_sub_right,hz,zero_sub,neg_neg]
  rw [← eq,hi]
  exact (inclusion B (show (n : ℝ) ≤ -t by
    have := min_le_right s (-(n : ℝ))
    unfold t
    linarith)).1 (W.e.symm w).property

lemma onExists (hM : Closed M) (p : DualData ν g Y Z) (K : Submodule ℂ T.sections)
    [FiniteDimensional ℂ K] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ K), ON ν g K b := by
  let : MeasurableSpace M := borel M
  let c : InnerProductSpace.Core ℂ K := {
    inner := fun x y => inner ℂ (p.U (p.k x.val)) (p.j y.val)
    conj_inner_symm := by
      intro x y
      rw [p.pair,p.pair,Sobolev.l2Pair,Sobolev.l2Pair,← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
        (g.hermitian a (x.val.val a) (y.val.val a)).symm)
    re_inner_nonneg := by
      intro x
      rw [p.pair]
      exact (positivePair hM ν g B x.val).1
    add_left := by
      intro x y z
      rw [Submodule.coe_add,map_add,map_add,inner_add_left]
    smul_left := by
      intro x y r
      rw [Submodule.coe_smul_of_tower,map_smul,map_smul,inner_smul_left]
    definite := by
      intro x hx
      rw [p.pair] at hx
      exact Subtype.ext ((positivePair hM ν g B x.val).2 hx) }
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ K)
  let b := stdOrthonormalBasis ℂ K
  refine ⟨_,b.toBasis,?_⟩
  intro i j
  rw [← p.pair]
  exact (b.inner_eq_ite j i).trans (by by_cases h : i = j <;> simp [h,Ne.symm])

lemma nullSpace (p : DualData ν g Y Z) (P : Action D T) :
    ∃ K : Submodule ℂ T.sections, ∀ v, v ∈ K ↔ Null ν g P v := by
  refine ⟨(LinearMap.range (p.j.comp P))ᗮ.comap (p.U.toLinearEquiv.toLinearMap.comp p.k),?_⟩
  intro v
  rw [Submodule.mem_comap,Submodule.mem_orthogonal']
  constructor
  · intro h f
    rw [← p.pair]
    exact h _ ⟨f,rfl⟩
  · rintro h _ ⟨f,rfl⟩
    exact (p.pair (P f) v).trans (h f)

lemma fredholmMap (hM : Closed M) (hp : Elliptic m P) (ν : Sobolev.DensityMeasure d)
    (X : Sobolev.Scale.Model d A (s+m)) (Y : Sobolev.Scale.Model d B s) :
    ∃ L, ExtendsAction ν X Y P L ∧ IsFredholm L ∧
      ∀ x : X.V, L x = 0 → ∃ f : D.sections, Regular ν f.val (X.e.symm x).val := by
  obtain ⟨Q,hq,hl,hr⟩ := inverse hM hp
  obtain ⟨L,hL⟩ : ∃ L, ExtendsAction ν X Y P L := by
    obtain ⟨K,ha,_,hk,_⟩ := kernel hM hp (Classical.choose (classical hp))
    exact orderMapping hM ⟨_,K,ha,hk⟩ ν X Y (by ring)
  obtain ⟨G,hG⟩ := orderMapping hM hq ν Y X (by ring)
  have left : ExtendsAction ν X X (Q.comp P - LinearMap.id)
      (G.comp L - ContinuousLinearMap.id ℂ X.V) :=
    extensionSub hM ν X X (fun f x hx => hG _ _ (hL f x hx)) (fun _ _ hx => hx)
  have right : ExtendsAction ν Y Y (P.comp Q - LinearMap.id)
      (L.comp G - ContinuousLinearMap.id ℂ Y.V) :=
    extensionSub hM ν Y Y (fun f y hy => hL _ _ (hG f y hy)) (fun _ _ hy => hy)
  obtain ⟨R,hR,cr⟩ := Quantize.compact hM ν X X (.inl hl)
  obtain ⟨S,hS,cs⟩ := Quantize.compact hM ν Y Y (.inl hr)
  rw [uniqueExtension hM hR left] at cr
  rw [uniqueExtension hM hS right] at cs
  refine ⟨L,hL,(IndexGeometry.AN10.Fredholm.atkinson L).mpr ⟨G,
    (ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr cr,
    (ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr cs⟩,?_⟩
  intro x hx
  apply ((regularity M hM ℂ D d ν A).2.1 _).mp
  intro n
  obtain ⟨V⟩ := model_exists (d := d) hM A (max (s+m) n)
  obtain ⟨I,_,hi⟩ := model_inclusion X V (le_max_left _ _)
  obtain ⟨U,hu,_⟩ := Quantize.compact hM ν X V (.inl hl)
  have ext : ExtendsAction ν X X (Q.comp P - LinearMap.id) (I.comp U) := by
    intro f y hy
    rw [ContinuousLinearMap.comp_apply,hi]
    exact hu f y hy
  have e : I (-(U x)) = x := by
    rw [map_neg,← ContinuousLinearMap.comp_apply,uniqueExtension hM ext left]
    simp [hx]
  have eq : (V.e.symm (-(U x))).val = (X.e.symm x).val := (hi _).symm.trans (by rw [e])
  rw [← eq]
  exact (inclusion A (le_max_right _ _)).1 (V.e.symm _).property

variable {K : Submodule ℂ T.sections} {X : Sobolev.Scale.Model d A (s+m)}
  {L : X.V →L[ℂ] Y.V} {i : D.sections →ₗ[ℂ] X.V}

lemma kerEquiv (p : DualData ν g Y Z) (hi : SmoothCoordinates ν X i)
    (hL : ExtendsAction ν X Y P L)
    (hs : ∀ x : X.V, L x = 0 → ∃ f : D.sections, Regular ν f.val (X.e.symm x).val) :
    ∃ e : LinearMap.ker P ≃ₗ[ℂ] L.ker, ∀ f, (e f).val = i f.val := by
  have eq (f) : p.j (P f) = L (i f) :=
    (p.hj.2.2 _ _).mp (hL f _ ((hi.2.2 f _).mpr rfl))
  let a := (i.comp (LinearMap.ker P).subtype).codRestrict L.ker (by
    intro f
    change L (i f.val) = 0
    rw [← eq,show P f.val = 0 from f.property,map_zero])
  have sur : Function.Surjective a := by
    rintro ⟨x,hx⟩
    obtain ⟨f,hf⟩ := hs x hx
    have he := (hi.2.2 _ _).mp hf
    have hz : P f = 0 := p.hj.1 (by rw [eq,he,map_zero]; exact hx)
    exact ⟨⟨f,hz⟩,Subtype.ext he⟩
  exact ⟨LinearEquiv.ofBijective a
    ⟨fun _ _ h => Subtype.ext (hi.1 (congrArg Subtype.val h)),sur⟩,fun _ => rfl⟩

lemma annihilator (hM : Closed M) (hp : Elliptic m P)
    (p : DualData ν g Y Z) (hi : SmoothCoordinates ν X i)
    (hL : ExtendsAction ν X Y P L) (hK : ∀ v, v ∈ K ↔ Null ν g P v) :
    ∀ z, (∀ x, inner ℂ (p.U z) (L x) = 0) ↔ ∃ v : K, p.k v.val = z := by
  obtain ⟨Q,_,_,hr⟩ := inverse hM hp
  have eq (f) : p.j (P f) = L (i f) :=
    (p.hj.2.2 _ _).mp (hL f _ ((hi.2.2 f _).mpr rfl))
  intro z
  constructor
  · intro hz
    have e (f) : inner ℂ (p.U z) (p.j (P f)) = 0 := by rw [eq,hz]
    obtain ⟨v,rfl⟩ := smoothAnnihilator hM p hr z e
    exact ⟨⟨v,(hK v).mpr fun f => (p.pair _ _).symm.trans (e f)⟩,rfl⟩
  · rintro ⟨v,rfl⟩ x
    refine congrFun (hi.2.1.equalizer
      ((continuous_const (y := p.U (p.k v.val))).inner L.continuous)
      (continuous_const (y := (0 : ℂ))) ?_) x
    funext f
    change inner ℂ _ (L (i f)) = 0
    rw [← eq,p.pair]
    exact (hK _).mp v.property f

/-- Duality gives the dimension of the quotient. Positivity then makes
the class map on smooth adjoint solutions an isomorphism. Its inverse
has the stated expansion even for the empty basis. -/
lemma cokerEquiv (hM : Closed M) (p : DualData ν g Y Z) (hf : IsFredholm L)
    (ha : ∀ z, (∀ x, inner ℂ (p.U z) (L x) = 0) ↔ ∃ v : K, p.k v.val = z) :
    ∃ e : (Y.V ⧸ L.range) ≃ₗ[ℂ] K, ∀ n (b : Module.Basis (Fin n) ℂ K), ON ν g K b →
      ∀ y, e (L.range.mkQ y) = ∑ a, inner ℂ (p.U (p.k (b a).val)) y • b a := by
  have orth (v : K) : p.U (p.k v.val) ∈ L.rangeᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨x,rfl⟩
    exact (ha _).mpr ⟨v,rfl⟩ x
  let a : K →ₗ[ℂ] L.rangeᗮ :=
    (p.U.toLinearEquiv.toLinearMap.comp (p.k.comp K.subtype)).codRestrict _ orth
  have bij : Function.Bijective a := by
    refine ⟨fun _ _ e => Subtype.ext (p.hk.1 (p.U.injective (congrArg Subtype.val e))),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨v,hv⟩ := (ha (p.U.symm y)).mp (by
      intro x
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (L.range.mem_orthogonal' y).mp hy _ ⟨x,rfl⟩)
    exact ⟨v,Subtype.ext ((congrArg p.U hv).trans (p.U.apply_symm_apply y))⟩
  have : CompleteSpace L.range := hf.1.completeSpace_coe
  let e := (LinearEquiv.ofBijective a bij).trans L.range.quotientEquivOrthogonal.symm.toLinearEquiv
  have : FiniteDimensional ℂ (Y.V ⧸ L.range) := hf.2.2
  have : FiniteDimensional ℂ K := e.symm.finiteDimensional
  let q : K →ₗ[ℂ] (Y.V ⧸ L.range) := L.range.mkQ.comp (p.j.comp K.subtype)
  have inj : Function.Injective q := by
    intro x y he
    apply sub_eq_zero.mp
    let v := x - y
    have hv : q v = 0 := (q.map_sub x y).trans (sub_eq_zero.mpr he)
    have mem : p.j v.val ∈ L.range := (Submodule.Quotient.mk_eq_zero _).mp hv
    exact Subtype.ext ((positivePair hM ν g B v.val).2
      ((p.pair _ _).symm.trans ((L.range.mem_orthogonal' _).mp (orth v) _ mem)))
  let E := LinearEquiv.ofInjectiveOfFinrankEq (K := ℂ) (V := ↥K) (V' := Y.V ⧸ L.range) q inj e.finrank_eq
  refine ⟨E.symm,?_⟩
  intro n b hb y
  let v := E.symm (L.range.mkQ y)
  have mem : p.j v.val - y ∈ L.range := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change L.range.mkQ (p.j v.val - y) = 0
    rw [map_sub,sub_eq_zero]
    exact E.apply_symm_apply _
  have coeff (i : Fin n) : inner ℂ (p.U (p.k (b i).val)) y = b.repr v i := by
    have he := (L.range.mem_orthogonal' _).mp (orth (b i)) _ mem
    rw [inner_sub_right,sub_eq_zero] at he
    rw [← he]
    have hsum : p.j v.val = ∑ l, b.repr v l • p.j (b l).val := by
      simpa only [LinearMap.comp_apply,map_sum,map_smul,Submodule.subtype_apply] using
        congrArg (p.j.comp K.subtype) (b.sum_repr v) |>.symm
    rw [hsum,inner_sum]
    unfold ON at hb
    simp_rw [inner_smul_right,p.pair,hb]
    simp
  simp_rw [coeff]
  exact (b.sum_repr v).symm

theorem elliptic : result := by
  intro M hM D T m P hp d ν h g A B
  refine ⟨graph hM (classical hp) ν A B,estimate hM hp ν A B,?_⟩
  obtain ⟨Y₀⟩ := model_exists (d := d) hM B 0
  obtain ⟨Z₀⟩ := model_exists (d := d) hM B (-0)
  obtain ⟨p₀⟩ := dualData hM ν g Y₀ Z₀
  obtain ⟨K,hK⟩ := nullSpace p₀ P
  have dims : FiniteDimensional ℂ K ∧ FiniteDimensional ℂ (LinearMap.ker P) := by
    obtain ⟨X⟩ := model_exists (d := d) hM A (0+m)
    obtain ⟨W⟩ := model_exists (d := d) hM A (-(0+m))
    obtain ⟨u⟩ := dualData hM ν h X W
    obtain ⟨L,hL,hf,hs⟩ := fredholmMap hM hp ν X Y₀
    obtain ⟨a,_⟩ := kerEquiv p₀ u.hj hL hs
    obtain ⟨b,_⟩ := cokerEquiv hM p₀ hf (annihilator hM hp p₀ u.hj hL hK)
    have : FiniteDimensional ℂ L.ker := hf.2.1
    have : FiniteDimensional ℂ (Y₀.V ⧸ L.range) := hf.2.2
    exact ⟨b.finiteDimensional,a.symm.finiteDimensional⟩
  have : FiniteDimensional ℂ K := dims.1
  refine ⟨K,hK,dims.1,dims.2,onExists hM p₀ K,?_⟩
  intro s X Y Z
  obtain ⟨W⟩ := model_exists (d := d) hM A (-(s+m))
  obtain ⟨u⟩ := dualData hM ν h X W
  obtain ⟨p⟩ := dualData hM ν g Y Z
  obtain ⟨L,hL,hf,hs⟩ := fredholmMap hM hp ν X Y
  obtain ⟨a,ha⟩ := kerEquiv p u.hj hL hs
  have ann := annihilator hM hp p u.hj hL hK
  obtain ⟨b,hb⟩ := cokerEquiv hM p hf ann
  refine ⟨u.j,p.j,p.k,p.U,L,u.hj,p.hj,p.hk,p.pair,hL,hf,⟨a,ha⟩,ann,⟨b,hb⟩,?_⟩
  rw [a.finrank_eq,← b.finrank_eq]
  rfl

end IndexGeometry.GEO12.C01_04
