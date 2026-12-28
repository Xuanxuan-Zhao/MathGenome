import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Transverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary

noncomputable section
namespace JointTopology.PullbackOrientation
open SmoothManifolds ModelData TangentData DifferentialData OrientationData
  BoundaryOrientationData DetData TangentBundleData OrientationProducts
  OrientationProductData BoundaryOrientations Module LinearMap
open scoped SmoothManifolds.BoundaryConeData
universe u
set_option maxHeartbeats 600000

section
variable {X Q Z : Type u} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Q] [Module ℝ Q] [AddCommGroup Z] [Module ℝ Z]
  {r d m : ℕ}

theorem inclusion_range {K : Z →ₗ[ℝ] X} {q : X →ₗ[ℝ] Q}
    (hk : range K = ker q) (l : Q →ₗ[ℝ] X) (hl : q.comp l = LinearMap.id)
    (hi : Function.Injective K) : Function.Bijective (l.coprod K) := by
  have hq (v : Q) : q (l v) = v := DFunLike.congr_fun hl v
  have hz (z : Z) : q (K z) = 0 := mem_ker.mp (hk ▸ (mem_range_self K z) : K z ∈ ker q)
  constructor
  · rintro ⟨v,z⟩ ⟨w,t⟩ e
    change l v + K z = l w + K t at e
    have hv := congrArg q e
    simp only [map_add,hq,hz,add_zero] at hv
    subst w
    exact Prod.ext rfl (hi (add_left_cancel e))
  · intro x
    have hx : x - l (q x) ∈ range K := by rw [hk, mem_ker,map_sub,hq,sub_self]
    obtain ⟨z,hz'⟩ := hx
    exact ⟨(q x,z), by change l (q x) + K z = x; rw [hz']; abel⟩

def join (l : Q →ₗ[ℝ] X) (K : Z →ₗ[ℝ] X) (v : ⋀[ℝ]^r Q) (w : ⋀[ℝ]^d Z) :=
  exteriorPower.wedge ℝ X r d (exteriorPower.map r l v) (exteriorPower.map d K w)

theorem map_join {Y : Type u} [AddCommGroup Y] [Module ℝ Y]
    (F : X →ₗ[ℝ] Y) (l : Q →ₗ[ℝ] X) (K : Z →ₗ[ℝ] X)
    (v : ⋀[ℝ]^r Q) (w : ⋀[ℝ]^d Z) :
    exteriorPower.map (r+d) F (join l K v w) = join (F.comp l) (F.comp K) v w := by
  apply Subtype.ext
  simp only [join, exteriorPower.coe_map, exteriorPower.wedge,
    DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, map_mul, exteriorMap_comp_apply]

theorem join_ne_zero [FiniteDimensional ℝ Q] [FiniteDimensional ℝ Z]
    (hr : finrank ℝ Q = r) (hd : finrank ℝ Z = d)
    {K : Z →ₗ[ℝ] X} {q : X →ₗ[ℝ] Q} (hi : Function.Injective K)
    (hk : range K = ker q) (l : Q →ₗ[ℝ] X) (hl : q.comp l = LinearMap.id)
    {v : ⋀[ℝ]^r Q} {w : ⋀[ℝ]^d Z} (hv : v ≠ 0) (hw : w ≠ 0) :
    join l K v w ≠ 0 := by
  have h := (exteriorPower.map_injective_field (n := r+d)
    (inclusion_range hk l hl hi).1).ne (orderedWedge_ne_zero hr hd hv hw)
  change exteriorPower.map (r+d) (l.coprod K)
    (join (inl ℝ Q Z) (inr ℝ Q Z) v w) ≠ exteriorPower.map (r+d) (l.coprod K) 0 at h
  simpa only [map_join, coprod_inl, coprod_inr, map_zero] using h

theorem positive_scale {o : Ray ℝ X} {x : X} (hx : IsPositive o x)
    {a : ℝ} (ha : 0 < a) : IsPositive o (a • x) := by
  obtain ⟨h,rfl⟩ := hx
  exact (OrientationResults.positive_iff_pos_smul x h _).mpr ⟨a,ha,rfl⟩

theorem scale_of_positive {o : Ray ℝ X} {x y : X} (hx : IsPositive o x)
    (hy : IsPositive o y) : ∃ a : ℝ, 0 < a ∧ y = a • x := by
  obtain ⟨h,rfl⟩ := hx
  exact (OrientationResults.positive_iff_pos_smul x h _).mp hy

/-- Changing lifts acts by the square of the half-shear, hence preserves
each ray of the determinant line. -/
theorem change_lift [FiniteDimensional ℝ X] (hm : finrank ℝ X = r+d)
    {K : Z →ₗ[ℝ] X} {q : X →ₗ[ℝ] Q} (hk : range K = ker q)
    {l l' : Q →ₗ[ℝ] X} (hl : q.comp l = LinearMap.id) (hl' : q.comp l' = LinearMap.id)
    {v : ⋀[ℝ]^r Q} {w : ⋀[ℝ]^d Z} {o : Ray ℝ (⋀[ℝ]^(r+d) X)}
    (hp : IsPositive o (join l K v w)) : IsPositive o (join l' K v w) := by
  let F := (LinearMap.id : X →ₗ[ℝ] X) + (2⁻¹ : ℝ) • ((l' - l).comp q)
  have hq (x : X) : q (F x) = q x := by
    simp [F, show ∀ v, q (l v) = v from fun v => DFunLike.congr_fun hl v,
      show ∀ v, q (l' v) = v from fun v => DFunLike.congr_fun hl' v]
  have hF : Function.Injective F := by
    intro x y e
    have h := (hq x).symm.trans ((congrArg q e).trans (hq y))
    simpa [F,h] using e
  have hK : F.comp K = K := by
    ext z
    have hz : q (K z) = 0 := mem_ker.mp (by rw [← hk]; exact mem_range_self _ _)
    simp [F,hz]
  have hL : F.comp (F.comp l) = l' := by
    apply LinearMap.ext
    intro v
    change F (l v) + (2⁻¹ : ℝ) • ((l' - l) (q (F (l v)))) = _
    rw [hq]
    have hv : q (l v) = v := DFunLike.congr_fun hl v
    simp only [F, LinearMap.add_apply, id_apply, LinearMap.smul_apply, comp_apply, hv, LinearMap.sub_apply]
    rw [add_assoc, ← add_smul, show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, one_smul]
    abel
  let G := exteriorPower.map (r+d) F
  have dim : finrank ℝ (⋀[ℝ]^(r+d) X) = 1 := by simp [exteriorPower.finrank_eq,hm]
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one dim hp.choose (G (join l K v w))
  have hn : a ≠ 0 := by
    intro e
    rw [e, zero_smul] at ha
    exact hp.choose (exteriorPower.map_injective_field hF (ha.symm.trans G.map_zero.symm))
  have e : join l' K v w = a • a • join l K v w := by
    calc
      _ = G (G (join l K v w)) := by simp only [G,map_join,hK,hL]
      _ = _ := by rw [← ha, map_smul, ← ha]
  rw [e, smul_smul]
  exact positive_scale hp (mul_self_pos.mpr hn)

theorem exists_normalFirst [FiniteDimensional ℝ X] [FiniteDimensional ℝ Q]
    [FiniteDimensional ℝ Z] (hx : finrank ℝ X = m)
    (hr : finrank ℝ Q = r) (hd : finrank ℝ Z = d) (hm : r+d=m)
    {K : Z →ₗ[ℝ] X} {q : X →ₗ[ℝ] Q} (hi : Function.Injective K)
    (hk : range K = ker q) (hs : Function.Surjective q)
    (normal : Ray ℝ (⋀[ℝ]^r Q)) (o : Ray ℝ (⋀[ℝ]^m X)) :
    ∃ z : Ray ℝ (⋀[ℝ]^d Z), NormalFirst K q normal z o := by
  subst hm
  obtain ⟨l,hl⟩ := q.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  let b := finBasisOfFinrankEq ℝ Z hd
  let w := exteriorPower.ιMulti ℝ d b
  have hw : w ≠ 0 := basisWedge_ne_zero b
  have hn := join_ne_zero hr hd hi hk l hl normal.someVector_ne_zero hw
  have dim : finrank ℝ (⋀[ℝ]^(r+d) X) = 1 := by simp [exteriorPower.finrank_eq,hx]
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one dim hn o.someVector
  have hcw : c • w ≠ 0 := smul_ne_zero (by
    intro e
    rw [e,zero_smul] at hc
    exact o.someVector_ne_zero hc.symm) hw
  have hp : IsPositive o (join l K normal.someVector (c • w)) := by
    have e : join l K normal.someVector (c • w) = o.someVector := by
      simpa only [join,map_smul] using hc
    rw [e]
    exact ⟨o.someVector_ne_zero,o.someVector_ray⟩
  refine ⟨rayOfNeZero ℝ _ hcw, hi,hk,hs,rfl,?_⟩
  intro l' hl' v t hv ht
  obtain ⟨a,ha,rfl⟩ := scale_of_positive
    (show IsPositive normal normal.someVector from
      ⟨normal.someVector_ne_zero,normal.someVector_ray⟩) hv
  obtain ⟨b',hb,rfl⟩ := (OrientationResults.positive_iff_pos_smul _ hcw t).mp ht
  change IsPositive o (join l' K (a • normal.someVector) (b' • c • w))
  apply change_lift hx hk hl hl'
  simpa only [join,map_smul,LinearMap.smul_apply, smul_smul, mul_comm, mul_left_comm, mul_assoc] using
    (positive_scale (positive_scale hp hb) ha)

theorem join_zero (l : Q →ₗ[ℝ] X) (K : Z →ₗ[ℝ] X) (v : ⋀[ℝ]^r Q) (a : ℝ) :
    join l K v ((exteriorPower.zeroEquiv ℝ Z).symm a) = a • exteriorPower.map r l v := by
  have he : (exteriorPower.zeroEquiv ℝ Z).symm a =
      a • exteriorPower.ιMulti ℝ 0 (fun _ => 0 : Fin 0 → Z) := by
    apply (exteriorPower.zeroEquiv ℝ Z).injective
    simp
  rw [he]
  simp only [join, map_smul, exteriorPower.map_apply_ιMulti]
  congr 1
  apply Subtype.ext
  change (exteriorPower.map r l v).val * ExteriorAlgebra.ιMulti ℝ 0 _ = _
  rw [ExteriorAlgebra.ιMulti_zero_apply,mul_one]

theorem signed_unit [FiniteDimensional ℝ Z] (z : Ray ℝ (⋀[ℝ]^0 Z)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      IsPositive z ((exteriorPower.zeroEquiv ℝ Z).symm (ε : ℝ)) := by
  let v := (exteriorPower.zeroEquiv ℝ Z).symm 1
  have hv : v ≠ 0 := by simp [v]
  have dim : finrank ℝ (⋀[ℝ]^0 Z) = 1 := by simp [exteriorPower.finrank_eq]
  rcases rays_eq_or_neg dim z (rayOfNeZero ℝ v hv) with e|e
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [Int.cast_one,e]
    exact ⟨hv,rfl⟩
  · refine ⟨-1,Or.inr rfl,?_⟩
    rw [Int.cast_neg,Int.cast_one,map_neg,e,neg_rayOfNeZero]
    exact ⟨neg_ne_zero.mpr hv,rfl⟩

theorem pointSign_of_normalFirst [FiniteDimensional ℝ Z] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Q] (dim : finrank ℝ X = finrank ℝ Q)
    {K : Z →ₗ[ℝ] X} {q : X →ₗ[ℝ] Q}
    {normal : Ray ℝ (⋀[ℝ]^r Q)} {o : Ray ℝ (⋀[ℝ]^m X)} {z : Ray ℝ (⋀[ℝ]^d Z)}
    (hn : NormalFirst K q normal z o) (h : m = r) (hd : d = 0) :
    PointSign q o normal z h hd := by
  subst h
  subst hd
  obtain ⟨_,_,hs,_,hw⟩ := hn
  obtain ⟨l,hl⟩ := q.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  obtain ⟨ε,he,hz⟩ := signed_unit z
  refine ⟨⟨(injective_iff_surjective_of_finrank_eq_finrank dim).mpr hs,hs⟩,ε,he,hz,?_,?_⟩
  · intro v hv
    have hp : IsPositive normal normal.someVector :=
      ⟨normal.someVector_ne_zero, normal.someVector_ray⟩
    have ht : IsPositive o (join l K normal.someVector
        ((exteriorPower.zeroEquiv ℝ Z).symm (ε : ℝ))) := hw l hl _ _ hp hz
    rw [join_zero] at ht
    obtain ⟨a,ha,rfl⟩ := scale_of_positive ht hv
    have hmap : (exteriorPower.map m q).comp (exteriorPower.map m l) = LinearMap.id := by
      rw [← exteriorPower.map_comp,hl,exteriorPower.map_id]
    have heq : (ε : ℝ) * (ε : ℝ) = 1 := by rcases he with rfl|rfl <;> norm_num
    change IsPositive normal ((ε : ℝ) • exteriorPower.map m q
      (a • (ε : ℝ) • exteriorPower.map m l normal.someVector))
    rw [map_smul,map_smul,← comp_apply,hmap,id_apply,smul_comm (ε : ℝ) a,
      smul_smul (ε : ℝ) (ε : ℝ),heq,one_smul]
    exact positive_scale hp ha
  · rcases he with rfl|rfl <;> norm_num
    decide
end

theorem coorientation_differential {n k : ℕ} {b c : ModelKind} {N : Type u}
    [TopologicalSpace N] (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val)
    (co : Coorientation R T Subtype.val D) (y : s) :
    IsDifferential R T Subtype.val y (D y) := by
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists R
  obtain ⟨L⟩ := TangentBundle.fiberCoordinates_exists T
  obtain ⟨e,he,hy⟩ := R.smoothStructure.property.1.1 y
  obtain ⟨d,hd,hy'⟩ := T.smoothStructure.property.1.1 y.val
  obtain ⟨I,hI,_⟩ := differential_exists R T Subtype.val co.property.1.1.1 y
  have h : D y = I := by
    apply LinearMap.ext
    intro v
    apply (L.equiv d hd y.val hy').injective
    rw [(co.property.1.2 y).2 K L e he d hd hy hy' v]
    exact (FiniteRegularity.smooth_jacobian_coordinateDerivative R T Subtype.val
      co.property.1.1.1 y I hI e d he hd hy hy' _ _
      (K.isCoordinates e he y hy) (L.isCoordinates d hd y.val hy') v).symm
  rw [h]
  exact hI

section
variable {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N}
    (R : Manifold k c s) (f : M → N)
    (o : SmoothOrientation A)
    (D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val)
    (co : Coorientation R T Subtype.val D)
    (P : Manifold (m - (n - k)) a (f ⁻¹' s))

def AtPoint (p : f ⁻¹' s) (z : DeterminantRay P p) : Prop :=
  ∃ (L : TangentData.TangentSpace A p.val →ₗ[ℝ] TangentData.TangentSpace T (f p.val))
    (K : TangentData.TangentSpace P p →ₗ[ℝ] TangentData.TangentSpace A p.val),
    IsDifferential A T f p.val L ∧ IsDifferential P A Subtype.val p K ∧
    let y : s := ⟨f p.val, p.property⟩
    let q := (range (D y)).mkQ.comp L
    NormalFirst K q (co.val y) z (o.val p.val) ∧
    ∀ h : m = n - k, p.val ∉ boundary A ∧
      PointSign q (o.val p.val) (co.val y) z h (by omega)

end
open Filter Topology FiniteRegularityData
local notation "E" => ModelData.Euclidean
theorem chart_cont {m n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Manifold m a M} {T : Manifold n b N} {f : M → N}
    (hf : IsSmooth A T f) {x : M} {c : ModelData.ModelChart m a M} {d : ModelData.ModelChart n b N}
    (hc : c ∈ A.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hx : x ∈ c.source) (hy : f x ∈ d.source) :
    ContinuousAt (chartDerivative c d f) x := by
  obtain ⟨U,hU,hxU,F,hF,he⟩ := (hf x).2 c hc d hd hx hy
  have hcx : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  have hder : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  apply ((hder.continuousOn.continuousAt (hU.mem_nhds hxU)).comp (f := fun y => (c y).val) hcx).congr
  filter_upwards [hcx.preimage_mem_nhds (hU.mem_nhds hxU),c.open_source.mem_nhds hx,
    he.eventuallyEq_nhds] with y hy hyc hyF
  exact (FiniteRegularity.coordinateDerivative_eq c _ y hyc _
    ⟨F, ((hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt, hyF⟩).symm

def coeff (m : ℕ) : (⋀[ℝ]^m (E m)) →ₗ[ℝ] ℝ :=
  exteriorPower.alternatingMapLinearEquiv (Pi.basisFun ℝ (Fin m)).det

theorem coeff_ne {m : ℕ} {v : ⋀[ℝ]^m (E m)} (hv : v ≠ 0) : coeff m v ≠ 0 := by
  intro h
  let b := Pi.basisFun ℝ (Fin m)
  have dim : finrank ℝ (⋀[ℝ]^m (E m)) = 1 := by simp [exteriorPower.finrank_eq, ModelData.Euclidean]
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one dim (basisWedge_ne_zero b) v
  have hb : coeff m (exteriorPower.ιMulti ℝ m b) = 1 := by
    exact (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _).trans b.det_self
  have ha : a = 0 := by simpa only [map_smul,hb,smul_eq_mul,mul_one] using h
  exact hv (by rw [ha,zero_smul])

theorem coeff_join_cont {U : Type u} [TopologicalSpace U] {p : U}
    {n m r d : ℕ} (h : r+d=m)
    {B : U → E n →L[ℝ] E m} {J : U → E d →L[ℝ] E m}
    (hB : ContinuousAt B p) (hJ : ContinuousAt J p)
    (v : ⋀[ℝ]^r (E n)) (w : ⋀[ℝ]^d (E d)) :
    ContinuousAt (fun x => coeff m (castExterior h
      (join (B x).toLinearMap (J x).toLinearMap v w))) p := by
  subst h
  have hv : v ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ r (M := E n))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  have hw : w ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ d (M := E d))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  unfold castExterior
  induction hv using Submodule.span_induction with
  | zero => simp only [join,map_zero,LinearMap.zero_apply]; exact continuousAt_const
  | add x y _ _ hx hy => simp only [join,map_add,LinearMap.add_apply]; exact hx.add hy
  | smul a x _ hx => simp only [join,map_smul,LinearMap.smul_apply]; exact hx.const_smul a
  | mem v h =>
    obtain ⟨v,rfl⟩ := h
    induction hw using Submodule.span_induction with
    | zero => simp only [join,map_zero]; exact continuousAt_const
    | add x y _ _ hx hy => simp only [join,map_add]; exact hx.add hy
    | smul a x _ hx => simp only [join,map_smul]; exact hx.const_smul a
    | mem w h =>
      obtain ⟨w,rfl⟩ := h
      let A (x : U) := Fin.append (fun i => B x (v i)) (fun j => J x (w j))
      have eq (x : U) : join (B x).toLinearMap (J x).toLinearMap
          (exteriorPower.ιMulti ℝ r v) (exteriorPower.ιMulti ℝ d w) =
          exteriorPower.ιMulti ℝ (r+d) (A x) := by
        simp only [join,exteriorPower.map_apply_ιMulti]
        apply Subtype.ext
        exact ExteriorAlgebra.ιMulti_mul_ιMulti _ _
      simp only [eq,coeff,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        Pi.basisFun_det_apply]
      have hA : ContinuousAt A p := by
        apply continuousAt_pi.mpr
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simp only [A,Fin.append_left]
          exact hB.clm_apply continuousAt_const
        · intro j
          simp only [A,Fin.append_right]
          exact hJ.clm_apply continuousAt_const
      exact (continuous_id.matrix_det.continuousAt.comp hA)

/-- A fixed complement at the center extends via an inverse near the identity. -/
theorem local_lifts {U : Type u} [TopologicalSpace U] {p : U}
    {m n k : ℕ} {L : U → E m →L[ℝ] E n} {I : U → E k →L[ℝ] E n}
    (hL : ContinuousAt L p) (hI : ContinuousAt I p)
    (hi : Function.Injective (I p))
    (hs : ∀ y, ∃ x z, L p x + I p z = y) :
    ∃ B : U → E n →L[ℝ] E m, ContinuousAt B p ∧
      ∀ᶠ t in 𝓝 p, (∀ z, B t (I t z) = 0) ∧ ∀ y, ∃ z, L t (B t y) + I t z = y := by
  let j := (I p).toLinearMap
  let l := (L p).toLinearMap
  let q := (range j).mkQ
  have sur : Function.Surjective (q.comp l) := by
    intro a
    obtain ⟨y,rfl⟩ := (range j).mkQ_surjective a
    obtain ⟨x,z,e⟩ := hs y
    refine ⟨x,?_⟩
    change q (L p x) = q y
    rw [← e,map_add,show q (I p z) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self j z),add_zero]
  obtain ⟨b,hb⟩ := (q.comp l).exists_rightInverse_of_surjective (range_eq_top.mpr sur)
  obtain ⟨c,hc⟩ := j.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  let B₀ := (b.comp q).toContinuousLinearMap
  let C₀ := (c.comp (LinearMap.id - l.comp (b.comp q))).toContinuousLinearMap
  have bz (z) : B₀ (I p z) = 0 := by
    change b (q (I p z)) = 0
    rw [show q (I p z) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr
      (mem_range_self j z),map_zero]
  have cz (z) : c (I p z) = z := DFunLike.congr_fun hc z
  have cz' (z) : C₀ (I p z) = z := by
    change c (I p z - L p (B₀ (I p z))) = z
    rw [bz,map_zero,sub_zero,cz]
  let H (t : U) := (L t).comp B₀ + (I t).comp C₀
  have h0 : H p = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    change L p (B₀ y) + I p (c (y - L p (B₀ y))) = y
    have hy : y - L p (B₀ y) ∈ range j := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change q (y - L p (B₀ y)) = 0
      rw [map_sub,show q (L p (B₀ y)) = q y from DFunLike.congr_fun hb (q y),sub_self]
    obtain ⟨z,hz⟩ := hy
    change I p z = _ at hz
    rw [← hz,cz,hz]
    abel
  have hH : ContinuousAt H p :=
    (hL.clm_comp continuousAt_const).add (hI.clm_comp continuousAt_const)
  have hu : IsUnit (H p) := h0.symm ▸ isUnit_one
  have hInv : ContinuousAt Ring.inverse (H p) := NormedRing.inverse_continuousAt hu.unit
  refine ⟨fun t => B₀.comp (Ring.inverse (H t)),
    continuousAt_const.clm_comp (hInv.comp hH), ?_⟩
  filter_upwards [hH.preimage_mem_nhds (Units.isOpen.mem_nhds hu)] with t ht
  have right (y) : H t (Ring.inverse (H t) y) = y :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ ht) y
  have left (y) : Ring.inverse (H t) (H t y) = y :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ ht) y
  refine ⟨fun z => ?_, fun y => ⟨C₀ (Ring.inverse (H t) y),right y⟩⟩
  have e : H t (I p z) = I t z := by
    change L t (B₀ (I p z)) + I t (C₀ (I p z)) = _
    rw [bz,cz',map_zero,zero_add]
  change B₀ (Ring.inverse (H t) (I t z)) = 0
  rw [← e,left,bz]

section
variable {X Y S Z : Type u} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup Z] [Module ℝ Z] {r d m n k : ℕ}

theorem join_coordinates (h : r+d=m) (u : X ≃ₗ[ℝ] E m) (v : Y ≃ₗ[ℝ] E n)
    (w : Z ≃ₗ[ℝ] E d) (F : Y →ₗ[ℝ] X) (K : Z →ₗ[ℝ] X)
    (B : E n →L[ℝ] E m) (J : E d →L[ℝ] E m)
    (hB : ∀ y, u (F y) = B (v y)) (hJ : ∀ z, u (K z) = J (w z))
    (ξ : ⋀[ℝ]^r (E n)) (η : ⋀[ℝ]^d (E d)) :
    determinantMap m u (castExterior h (join F K
      (exteriorPower.map r v.symm.toLinearMap ξ) (exteriorPower.map d w.symm.toLinearMap η))) =
      castExterior h (join B.toLinearMap J.toLinearMap ξ η) := by
  subst h
  have e : u.toLinearMap.comp (F.comp v.symm.toLinearMap) = B.toLinearMap := by
    apply LinearMap.ext
    intro y
    change u (F (v.symm y)) = B y
    rw [hB,LinearEquiv.apply_symm_apply]
  have e' : u.toLinearMap.comp (K.comp w.symm.toLinearMap) = J.toLinearMap := by
    apply LinearMap.ext
    intro z
    change u (K (w.symm z)) = J z
    rw [hJ,LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  simp only [castExterior,join,coe_determinantMap,exteriorPower.coe_map,exteriorPower.wedge,
    DirectSum.gMulLHom_apply_apply,SetLike.coe_gMul,map_mul,exteriorMap_comp_apply,e,e']

theorem positive_in_chart {Q : Type u} [AddCommGroup Q] [Module ℝ Q] (h : r+d=m) (u : X ≃ₗ[ℝ] E m) (v : Y ≃ₗ[ℝ] E n)
    (s : S ≃ₗ[ℝ] E k) (w : Z ≃ₗ[ℝ] E d)
    (D : S →ₗ[ℝ] Y) (L : X →ₗ[ℝ] Y) (K : Z →ₗ[ℝ] X)
    (I : E k →L[ℝ] E n) (A : E m →L[ℝ] E n) (J : E d →L[ℝ] E m)
    (hI : ∀ t, v (D t) = I (s t)) (hA : ∀ x, v (L x) = A (u x))
    (hJ : ∀ z, u (K z) = J (w z))
    (B : E n →L[ℝ] E m) (hb : ∀ t, B (I t) = 0)
    (hl : ∀ y, ∃ t, A (B y) + I t = y)
    (π : Y →ₗ[ℝ] Q) (hs : Function.Surjective π) (hker : ker π = range D)
    (normal : Ray ℝ (⋀[ℝ]^r Q))
    (z : Ray ℝ (⋀[ℝ]^d Z)) (o : Ray ℝ (⋀[ℝ]^m X))
    (hn : NormalFirst K (π.comp L) normal z o)
    (ξ : ⋀[ℝ]^r (E n)) (η : ⋀[ℝ]^d (E d))
    (hx : IsPositive normal (exteriorPower.map r
      (π.comp v.symm.toLinearMap) ξ))
    (hy : IsPositive (Ray.map (determinantMap d w) z) η) :
    IsPositive (Ray.map (determinantMap m u) o)
      (castExterior h (join B.toLinearMap J.toLinearMap ξ η)) := by
  let F := u.symm.toLinearMap.comp (B.toLinearMap.comp v.toLinearMap)
  have hf (y) : u (F y) = B (v y) := u.apply_symm_apply _
  have hk : range D ≤ ker F := by
    rintro _ ⟨t,rfl⟩
    change F (D t) = 0
    apply u.injective
    rw [hf,hI,hb,map_zero]
  obtain ⟨j,hj⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  let l := F.comp j
  have el : l.comp π = F := by
    apply LinearMap.ext
    intro y
    change F (j (π y)) = F y
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
    apply hk
    rw [← hker, LinearMap.mem_ker, map_sub, show π (j (π y)) = π y from
      DFunLike.congr_fun hj _,sub_self]
  have he : (π.comp L).comp l = LinearMap.id := by
    apply LinearMap.ext
    intro a
    obtain ⟨y,rfl⟩ := hs a
    change π (L ((l.comp π) y)) = π y
    rw [el]
    obtain ⟨t,ht⟩ := hl (v y)
    have eq : L (F y) + D (s.symm t) = y := by
      apply v.injective
      rw [map_add,hA,hf,hI,LinearEquiv.apply_symm_apply,ht]
    exact (show π (L (F y)) = π (L (F y) + D (s.symm t)) by
      rw [map_add,show π (D (s.symm t)) = 0 from
        LinearMap.mem_ker.mp (by rw [hker]; exact mem_range_self _ _),add_zero]).trans
      (congrArg π eq)
  have hy' := determinantMap_isPositive d w.symm hy
  rw [rayMap_determinant_symm_apply_apply] at hy'
  obtain ⟨_,_,_,_,hp⟩ := hn
  have e := hp l he _ _ hx hy'
  rw [← join_coordinates h u v w F K B J hf hJ ξ η]
  apply determinantMap_isPositive
  rw [exteriorPower.map_comp v.symm.toLinearMap π,comp_apply] at e
  rw [← comp_apply (exteriorPower.map r l) (exteriorPower.map r π),
    ← exteriorPower.map_comp,el] at e
  exact e
end

theorem stable_ray {U : Type u} [TopologicalSpace U] {p : U}
    {n m r d : ℕ} (h : r+d=m)
    {B : U → E n →L[ℝ] E m} {J : U → E d →L[ℝ] E m}
    (hB : ContinuousAt B p) (hJ : ContinuousAt J p)
    (ξ : ⋀[ℝ]^r (E n)) (z : U → Ray ℝ (⋀[ℝ]^d (E d))) (o : Ray ℝ (⋀[ℝ]^m (E m)))
    (hp : ∀ᶠ t in 𝓝 p, ∀ η, IsPositive (z t) η →
      IsPositive o (castExterior h (join (B t).toLinearMap (J t).toLinearMap ξ η))) :
    ∀ᶠ t in 𝓝 p, z t = z p := by
  subst h
  let w := (z p).someVector
  have hw : IsPositive (z p) w := ⟨(z p).someVector_ne_zero,(z p).someVector_ray⟩
  let V (t : U) := join (B t).toLinearMap (J t).toLinearMap ξ w
  let g (t : U) := coeff (r+d) (V t)
  have hg : ContinuousAt g p := coeff_join_cont rfl hB hJ ξ w
  have hv : IsPositive o (V p) := hp.self_of_nhds w hw
  have hpos : 0 < g p * g p := mul_self_pos.mpr (coeff_ne hv.choose)
  have ev : ∀ᶠ t in 𝓝 p, 0 < g t * g p :=
    (hg.mul continuousAt_const).eventually (lt_mem_nhds hpos)
  filter_upwards [ev,hp] with t ht ht'
  have dim : finrank ℝ (⋀[ℝ]^d (E d)) = 1 := by simp [exteriorPower.finrank_eq,ModelData.Euclidean]
  rcases rays_eq_or_neg dim (z t) (z p) with e|e
  · exact e
  have hw' : IsPositive (z t) (-w) := by
    rw [e,← (z p).someVector_ray,neg_rayOfNeZero]
    exact ⟨neg_ne_zero.mpr (z p).someVector_ne_zero,rfl⟩
  have hneg : IsPositive o (-V t) := by
    simpa only [castExterior,V,join,map_neg] using ht' _ hw'
  obtain ⟨a,ha,he⟩ := scale_of_positive hv hneg
  have e' : -(g t * g p) = a * (g p * g p) := by
    rw [← neg_mul, ← mul_assoc]
    exact congrArg (· * g p) (by simpa only [g,map_neg,map_smul,smul_eq_mul] using congrArg (coeff (r+d)) he)
  exact False.elim ((not_lt_of_ge (neg_nonpos.mpr ht.le)) (e'.symm ▸ mul_pos ha hpos))
section
variable {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N}
    (R : Manifold k c s) (f : M → N)
    (o : SmoothOrientation A)
    (D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val)
    (co : Coorientation R T Subtype.val D)
    (P : Manifold (m - (n - k)) a (f ⁻¹' s))

theorem ambient_event (U : FiberCoordinates A) (e : ModelData.ModelChart m a M)
    (he : e ∈ A.smoothStructure.val) (x : M) (hx : x ∈ e.source) :
    ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ e.source,
      Ray.map (determinantMap m (U.equiv e he y hy)) (o.val y) =
      Ray.map (determinantMap m (U.equiv e he x hx)) (o.val x) := by
  refine Filter.Eventually.filter_mono (nhdsWithin_eq_nhds.mpr (e.open_source.mem_nhds hx)).ge ?_
  apply (eventually_nhds_subtype_iff e.source ⟨x,hx⟩ _).mp
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (o.property U e he) ⟨x,hx⟩]
    with y hy
  exact ⟨y.property,hy⟩

set_option maxHeartbeats 1600000 in
theorem patch (hf : IsSmooth A T f) (ht : IsTransverse A T R f)
    (hP : IsSmoothEmbedding P A Subtype.val)
    (z : RayField P) (hz : ∀ p, AtPoint A T R f o D co P p (z p)) :
    IsContinuousRayField z := by
  intro W c' hc
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  let x (t : c'.source) : M := t.val.val
  let y (t : c'.source) : s := ⟨f (x t),t.val.property⟩
  have cx : ContinuousAt x p := (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have cy : ContinuousAt y p := tendsto_subtype_rng.mpr ((hf (x p)).1.comp (f := x) cx)
  let U := Classical.choice (TangentBundle.fiberCoordinates_exists A)
  let S := Classical.choice (TangentBundle.fiberCoordinates_exists R)
  let e := (A.smoothStructure.property.1.1 (x p)).choose; have he := (A.smoothStructure.property.1.1 (x p)).choose_spec.1; have hx := (A.smoothStructure.property.1.1 (x p)).choose_spec.2
  let r := (R.smoothStructure.property.1.1 (y p)).choose; have hr := (R.smoothStructure.property.1.1 (y p)).choose_spec.1; have hy := (R.smoothStructure.property.1.1 (y p)).choose_spec.2
  have hvd := co.property.2 (y p); let V := hvd.choose; let d := hvd.choose_spec.choose; have hd := hvd.choose_spec.choose_spec.choose; let ξ := hvd.choose_spec.choose_spec.choose_spec.choose; have hξ := hvd.choose_spec.choose_spec.choose_spec.choose_spec
  have hdp := hξ.self_of_nhds.choose
  let L (t : c'.source) := chartDerivative e d f (x t)
  let I (t : c'.source) := chartDerivative r d Subtype.val (y t)
  let J (t : c'.source) := chartDerivative c' e Subtype.val t.val
  have hemb := co.property.1.1
  have hL : ContinuousAt L p := (chart_cont hf he hd hx hdp).comp (f := x) cx
  have hI : ContinuousAt I p := (chart_cont hemb.1 hr hd hy hdp).comp (f := y) cy
  have hJ : ContinuousAt J p :=
    (chart_cont hP.1 hc he p.property hx).comp (f := Subtype.val) continuous_subtype_val.continuousAt
  have hi : Function.Injective (I p) := by
    have hi1 := manifoldContDiff_of_le ⊤ 1 _ _ Subtype.val (by simp) hemb.1
    exact (MapClasses.chart_invariants R T Subtype.val hi1 (y p) r d hr hd hy hdp).2.1.mp
      (hemb.2.2.1 _)
  have hs : ∀ v, ∃ l i, L p l + I p i = v := by
    have hsum := (DTransversality.chartTest A T R f hf hemb (x p) p.val.property
      e d r he hd hr hx hdp hy).1.mp (ht (x p))
    intro v
    obtain ⟨_,⟨l,rfl⟩,_,⟨i,rfl⟩,h⟩ := Submodule.mem_sup.mp (hsum.ge (show v ∈ (⊤ : Submodule ℝ (E n)) from Submodule.mem_top))
    exact ⟨l,i,h⟩
  have hlift := local_lifts hL hI hi hs; let B := hlift.choose; have hB := hlift.choose_spec.1; have hl := hlift.choose_spec.2
  have hn := (hz p.val).choose_spec.choose_spec.2.2.1
  have hm := hn.2.2.2.choose
  let z' (t : c'.source) := Ray.map (determinantMap _ (W.equiv c' hc t.val t.property)) (z t.val)
  let o' := Ray.map (determinantMap m (U.equiv e he (x p) hx)) (o.val (x p))
  apply stable_ray hm hB hJ ξ z' o'
  filter_upwards [hl,cy.eventually hξ,cy.eventually (r.open_source.eventually_mem hy),
    cx.eventually (ambient_event A o U e he (x p) hx)] with t htB htξ htr hto
  have hdt := htξ.choose; have hv := htξ.choose_spec
  have het := hto.choose; have ho := hto.choose_spec
  intro η hη
  let F := (hz t.val).choose; let K := (hz t.val).choose_spec.choose; have hkf := (hz t.val).choose_spec.choose_spec; have hF := hkf.1; have hK := hkf.2.1; have hn' := hkf.2.2.1
  refine (congrArg (fun r => IsPositive r (castExterior hm (join (B t).toLinearMap (J t).toLinearMap ξ η))) ho).mp ?_
  have H := positive_in_chart (Q := NormalFiber R T Subtype.val D (y t)) (X := TangentData.TangentSpace A (x t)) (Y := TangentData.TangentSpace T (f (x t))) (S := TangentData.TangentSpace R (y t)) (Z := TangentData.TangentSpace P t.val) hm (U.equiv e he (x t) het) (V.equiv d hd (f (x t)) hdt)
    (S.equiv r hr (y t) htr) (W.equiv c' hc t.val t.property)
    (D (y t)) F K (I t) (L t) (J t)
    ((co.property.1.2 (y t)).2 S V r hr d hd htr hdt)
    (FiniteRegularity.smooth_jacobian_coordinateDerivative A T f hf (x t) F hF e d he hd
      het hdt _ _ (U.isCoordinates e he _ het) (V.isCoordinates d hd _ hdt))
    (FiniteRegularity.smooth_jacobian_coordinateDerivative P A Subtype.val hP.1 t.val K hK
      c' e hc he t.property het _ _ (W.isCoordinates c' hc _ t.property) (U.isCoordinates e he _ het))
    (B t) htB.1 htB.2 (range (D (y t))).mkQ (range (D (y t))).mkQ_surjective (Submodule.ker_mkQ _)
  exact H (co.val (y t)) (z t.val) (o.val (x t)) hn' ξ η hv hη
end
theorem pullback : pullbackType.{u} := by
  intro m n k a b c M N _ _ A T s R f hT hR hf ht hb o D co
  have he := co.property.1.1
  obtain ⟨_,hface,P,hP,hbd,hdim,htan⟩ := Transverse.preimage A T R f hT hR he hf ht hb
  have hz : ∀ p : f ⁻¹' s, ∃ z, AtPoint A T R f o D co P p z := by
    intro p
    let y : s := ⟨f p.val,p.property⟩
    obtain ⟨L,I,K,hL,hI,hK,hi,hk⟩ := htan p
    have e : I = D y := (differential_exists R T Subtype.val he.1 y).unique hI
      (coorientation_differential T R D co y)
    subst I
    let q := (range (D y)).mkQ.comp L
    have hs : Function.Surjective q := by
      unfold q
      rw [← range_eq_top,range_comp,Submodule.map_mkQ_eq_top,sup_comm]
      exact (DTransversality.p104 A T R f hf he).mp ht p.val p.property L (D y) hL hI
    have hk' : range K = ker q := by rw [hk,show ker q = _ from LinearMap.ker_comp _ _,Submodule.ker_mkQ]
    obtain ⟨fx,dx⟩ := tangent_dimension A p.val
    obtain ⟨fy,dy⟩ := tangent_dimension T y.val
    obtain ⟨fs,ds⟩ := tangent_dimension R y
    obtain ⟨fz,dz⟩ := tangent_dimension P p
    have dq : finrank ℝ (NormalFiber R T Subtype.val D y) = n-k := by
      unfold NormalFiber
      rw [Submodule.finrank_quotient,finrank_range_of_inj (co.property.1.2 y).1,dy,ds]
    have hm := (hdim ⟨p.val,p.property⟩).2.2
    obtain ⟨z,hn⟩ := exists_normalFirst dx dq dz (by omega) hi hk' hs (co.val y) (o.val p.val)
    refine ⟨z,L,K,hL,hK,hn,?_⟩
    intro h
    refine ⟨fun hbd' => ?_,pointSign_of_normalFirst (dx.trans (h.trans dq.symm)) hn h _⟩
    have := hface ⟨p.val,p.property,hbd'⟩
    omega
  choose z hz using hz
  exact ⟨P,hP,hbd,⟨z,patch A T R f o D co P hf ht hP z hz⟩,hz⟩

end JointTopology.PullbackOrientation
