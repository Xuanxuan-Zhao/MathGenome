import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationLocalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationPlane
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationSphere
noncomputable section
namespace IndexGeometry.GEO12.RotationLocalization
open Equivariant Equivariant.Relative RotationSphere Complex Set Filter Topology
open scoped _root_.Manifold ContDiff ComplexConjugate
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable (P : RotationSphere.Model)
lemma invD (j : Bool) (x : P.M) (hx : x ∈ (P.c j).source) :
    ((P.c j).d x).IsInvertible := by
  let c := P.c j
  have hc := (c.forward.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hb := c.backward.mdifferentiableAt (x := c.toFun x) (by simp)
  have e : c.invFun ∘ c.toFun =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy using c.left_inv hy
  have h := e.mfderiv_eq (I := P.M.model) (I' := P.M.model)
  rw [mfderiv_comp x hb hc, mfderiv_id] at h
  have inj : Function.Injective (c.d x) := by
    intro u v huv
    have hu := DFunLike.congr_fun h u
    have hv := DFunLike.congr_fun h v
    change mfderiv 𝓘(ℝ,ℂ) P.M.model c.invFun (c.toFun x) (c.d x u) = u at hu
    change mfderiv 𝓘(ℝ,ℂ) P.M.model c.invFun (c.toFun x) (c.d x v) = v at hv
    rw [huv] at hu
    exact hu.symm.trans hv
  have hd : Module.finrank ℝ (Tangent P.M x) = Module.finrank ℝ ℂ := by
    rw [(tangentSpaceCastModel P.M.model x).finrank_eq]
    change Module.finrank ℝ (Fin P.M.dim → ℝ) = _
    simp [P.dim]
  have bij : Function.Bijective (c.d x).toLinearMap :=
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp inj⟩
  exact ⟨(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv, rfl⟩

lemma d_inv (j : Bool) (x : P.M) (hx : x ∈ (P.c j).source) (v : ℂ) :
    (P.c j).d x (((P.c j).d x).inverse v) = v :=
  ((invD P j x hx).inverse_apply_eq.mp rfl).symm

lemma recover {M : Manifold} {x : M} (d : Tangent M x →L[ℝ] ℂ) (hd : d.IsInvertible)
    (ξ : Cotangent M x) :
    (Vertical.metricDual ℂ ((ξ (d.inverse 1) : ℂ) + I * (ξ (d.inverse I) : ℂ))).toLinearMap.comp
      d.toLinearMap = ξ := by
  ext v
  have hv : v = (d v).re • d.inverse 1 + (d v).im • d.inverse I := by
    rw [← map_smul, ← map_smul, ← map_add, eq_comm, hd.inverse_apply_eq]
    simp [real_smul]
  change (InnerProductSpace.toDual ℝ ℂ _) (d v) = ξ v
  rw [InnerProductSpace.toDual_apply_apply, Complex.inner]
  conv_rhs => rw [hv,map_add,map_smul,map_smul]
  simp

lemma coeff_ne (j : Bool) (x : P.M) (hx : x ∈ (P.c j).source) {ξ : Cotangent P.M x}
    (h : ξ ≠ 0) : (P.c j).coeff x ξ ≠ 0 := by
  intro he
  apply h
  have e := recover (M := P.M) (x := x) _ (invD P j x hx) ξ
  unfold Chart.coeff at he
  rw [he] at e
  simpa [Vertical.metricDual] using e.symm

lemma inv_cont (j : Bool) (v : ℂ) :
    ContinuousOn (fun x : P.M => (⟨x, ((P.c j).d x).inverse v⟩ : TangentBundle P.M.model P.M))
      (P.c j).source := by
  let c := P.c j
  have hc : ContinuousOn (fun x => (c.toFun x,v) : P.M → ModelProd ℂ ℂ) c.source :=
    c.forward.continuousOn.prodMk continuousOn_const
  refine ((c.backward.continuous_tangentMap (by simp)).comp_continuousOn
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℂ)).symm.continuous.comp_continuousOn hc)).congr ?_
  intro x hx
  have hd := (c.forward.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hb := c.backward.mdifferentiableAt (x := c.toFun x) (by simp)
  have e : c.invFun ∘ c.toFun =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy using c.left_inv hy
  have h := e.mfderiv_eq (I := P.M.model) (I' := P.M.model)
  rw [mfderiv_comp x hb hd, mfderiv_id] at h
  have hh := DFunLike.congr_fun h ((c.d x).inverse v)
  change mfderiv 𝓘(ℝ,ℂ) P.M.model c.invFun (c.toFun x)
    (c.d x ((c.d x).inverse v)) = (c.d x).inverse v at hh
  rw [show c.d x ((c.d x).inverse v) = v from d_inv P j x hx v] at hh
  exact Bundle.TotalSpace.ext (c.left_inv hx).symm (heq_of_eq hh.symm)

lemma coeff_cont {X : Type} [TopologicalSpace X] (a : P.M) (j : Bool)
    {x : X → P.M} {w : X → Fin P.M.dim → ℝ} {y : X}
    (hx : ContinuousAt x y) (hw : ContinuousAt w y)
    (hc : x y ∈ (P.c j).source) (ha : x y ∈ chartDomain a) :
    ContinuousAt (fun z => (P.c j).coeff (x z) (cov a (x z) (w z))) y := by
  let e := trivializationAt (Model P.M) (TangentSpace P.M.model) a
  have he : x y ∈ e.baseSet := by
    unfold e
    rw [TangentBundle.trivializationAt_baseSet]
    simpa [chartDomain] using ha
  have H (v : ℂ) : ContinuousAt (fun z => cov a (x z) (w z) (((P.c j).d (x z)).inverse v)) y := by
    let V (z : X) : TangentBundle P.M.model P.M := ⟨x z, ((P.c j).d (x z)).inverse v⟩
    have hV : ContinuousAt V y :=
      ((inv_cont P j v).continuousAt ((P.c j).open_source.mem_nhds hc)).comp hx
    have ht : ContinuousAt (fun z => (e (V z)).2) y :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr he)) |>.comp hV).snd
    have h : ContinuousAt (fun z => ∑ k, (e (V z)).2 k • w z k) y :=
      tendsto_finsetSum _ fun k _ => ((continuous_apply k).continuousAt.comp ht).smul ((continuous_apply k).continuousAt.comp hw)
    apply h.congr
    filter_upwards [hx.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with z hz
    change x z ∈ e.baseSet at hz
    unfold cov chartBasis
    rw [Module.Basis.constr_apply_fintype, dite_eq_left hz]
    apply Finset.sum_congr rfl
    intro k _
    rw [Module.Basis.equivFun_apply, Module.Basis.map_repr]
    simp [Bundle.Trivialization.continuousLinearEquivAt_apply, V, e]
  exact (continuous_ofReal.continuousAt.comp (H 1)).add
    (continuousAt_const.mul (continuous_ofReal.continuousAt.comp (H I)))

lemma mass_change (z : ℂ) (hz : z ≠ 0) :
    mass false z = phase z * mass true z⁻¹ := by
  have hn := norm_pos_iff.mpr hz
  simp only [mass, Bool.false_eq_true, ↓reduceIte, norm_inv, phase]
  rcases le_total 1 ‖z‖ with h|h
  · rw [max_eq_right h, max_eq_left (inv_le_one_of_one_le₀ h)]
    simp
  · rw [max_eq_left h, max_eq_right (one_le_inv₀ hn |>.mpr h)]
    simp [hz]

def spin (m η : ℂ) : Pair →ₗ[ℂ] Pair where
  toFun u := (I * η * u.1 + m * u.2, conj m * u.1 + I * conj η * u.2)
  map_add' := by intros; ext1 <;> simp <;> ring
  map_smul' := by intros; ext1 <;> simp <;> ring

def loc (j : Bool) (t r : ℝ) : P.D.Symb P.T := fun x ξ =>
  ((P.F j).e x).symm.toLinearMap.comp ((spin
    (t * mass j ((P.c j).toFun x)) (r * phase ((P.c j).coeff x ξ))).comp
      ((P.E j).e x).toLinearMap)

lemma glue (x : P.M) (hz : x ∈ (P.c false).source) (hw : x ∈ (P.c true).source)
    (t r : ℝ) (ξ : Cotangent P.M x) : loc P false t r x ξ = loc P true t r x ξ := by
  ext v : 1
  apply ((P.F true).e x).injective
  have hn := (P.overlap false x hz).mp hw
  have hm := mass_change _ hn
  have hwz : (P.c true).toFun x = ((P.c false).toFun x)⁻¹ := P.reciprocal false x hz hw
  rw [P.changeT x hz hw]
  simp only [loc, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    P.changeD x hz hw, direction_change P.toBase x hz hw, hwz, hm, spin, diag,
    LinearMap.coe_mk, AddHom.coe_mk, map_mul, one_mul]
  apply Prod.ext
  · dsimp; ring
  · dsimp only
    linear_combination conj (t : ℂ) * conj (mass true ((P.c false).toFun x)⁻¹) *
      ((P.E false).e x v).1 * phase_unit hn -
      I * conj (r : ℂ) * conj (phase ((P.c false).coeff x ξ)) *
      phase ((P.c false).toFun x) * ((P.E false).e x v).2 * tau_unit hn

def sym (t r : ℝ) : P.D.Symb P.T := fun x => loc P (P.pick x) t r x

lemma formula (j : Bool) (x : P.M) (hx : x ∈ (P.c j).source) (t r : ℝ)
    (ξ : Cotangent P.M x) : sym P t r x ξ = loc P j t r x ξ := by
  have h := P.mem_pick x
  unfold sym
  cases he : P.pick x <;> rw [he] at h <;> cases j
  · rfl
  · exact glue P x h hx t r ξ
  · exact (glue P x hx h t r ξ).symm
  · rfl

lemma read_sym (j : Bool) (x : P.M) (hx : x ∈ (P.c j).source) (t r : ℝ)
    (ξ : Cotangent P.M x) v :
    (P.F j).e x (sym P t r x ξ v) = spin (t * mass j ((P.c j).toFun x))
      (r * phase ((P.c j).coeff x ξ)) ((P.E j).e x v) := by
  simp [formula P j x hx, loc]

lemma ray_eq (r : ℝ) (z : ℂ) : RotationPlane.ray r z = r * phase z := by
  simp [RotationPlane.ray, phase, real_smul]; ring

lemma mass_cont (j : Bool) : Continuous (mass j) := by
  have h (z : ℂ) : (↑(max 1 ‖z‖) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  unfold mass; cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact Continuous.div (by fun_prop) (by fun_prop) h

lemma sym_cont (K : Set P.M) (t : ℝ → ℝ) (ht : Continuous t) :
    ContinuousSeam K (fun u => sym P (t u)) := by
  intro a v y hy
  let X := ℝ × P.M × ℝ × (Fin P.M.dim → ℝ)
  let x (z : X) := z.2.1
  let w (z : X) := z.2.2.2
  let r (z : X) := z.2.2.1
  let j := P.pick (x y)
  have hx : ContinuousAt x y := continuousAt_snd.fst
  have hj : x y ∈ (P.c j).source := P.mem_pick _
  have hw : ContinuousAt w y := continuousAt_snd.snd.snd
  let η (z : X) := (P.c j).coeff (x z) (cov a (x z) (w z))
  have hc : ContinuousAt η y := coeff_cont P a j hx hw hj hy.2.1.1.1
  have hr := RotationPlane.ray_cont (r := r) continuousAt_snd.snd.fst hc
    (hy.2.2.2.2.imp_right (coeff_ne P j _ hj))
  simp only [ray_eq] at hr
  let m (z : X) := (t z.1 : ℂ) * mass j ((P.c j).toFun (x z))
  have hm : ContinuousAt m y := (continuous_ofReal.continuousAt.comp
    (ht.continuousAt.comp continuousAt_fst)).mul ((mass_cont j).continuousAt.comp
      (((P.c j).forward.continuousOn.continuousAt ((P.c j).open_source.mem_nhds hj)).comp hx))
  let u (z : X) := (P.E j).e (x z) (P.D.project _ ((P.D.B.coord a (x z)).symm v))
  have hu : ContinuousAt u y := (((P.E j).read a v).continuousOn.continuousAt
    (((P.c j).open_source.inter (P.D.B.opened a)).mem_nhds ⟨hj,hy.2.1.1.2⟩)).comp hx
  let L (z : P.M) := ((P.T.B.coord a z).toLinearMap.comp
    ((P.T.fiber z).subtype.comp ((P.F j).e z).symm.toLinearMap)).toContinuousLinearMap
  have hl : ContinuousAt L (x y) := continuousAt_clm_apply.mpr fun b =>
    ((P.F j).write a b).continuousOn.continuousAt
      (((P.c j).open_source.inter (P.T.B.opened a)).mem_nhds ⟨hj,hy.2.1.2⟩)
  have hs : ContinuousAt (fun z => spin (m z) (↑(r z) * phase (η z)) (u z)) y := by
    exact (((continuousAt_const.mul hr).mul hu.fst).add (hm.mul hu.snd)).prodMk_nhds
      (((continuousAt_star.comp hm).mul hu.fst).add
        ((continuousAt_const.mul (continuousAt_star.comp hr)).mul hu.snd))
  apply ContinuousAt.continuousWithinAt
  apply ((hl.comp hx).clm_apply hs).congr
  filter_upwards [hx.preimage_mem_nhds ((P.c j).open_source.mem_nhds hj)] with z hz
  change x z ∈ (P.c j).source at hz
  change _ = P.T.B.coord a (x z) (sym P (t z.1) (r z) (x z) (cov a (x z) (w z))
    (P.D.project _ ((P.D.B.coord a (x z)).symm v))).val
  rw [formula P j _ hz]
  rfl

lemma push_coeff {U : Manifold} (i : D01_02.Inclusion U P.M) (j : Bool)
    (x : U) (hx : i.f x ∈ (P.c j).source) (ξ : Cotangent U x)
    (d : Tangent U x →L[ℝ] ℂ) (hd : d.IsInvertible) (g : Circle)
    (h : ∀ v, (P.c j).d (i.f x) (mfderiv U.model P.M.model i.f x v) = (g : ℂ) * d v) :
    (P.c j).coeff (i.f x) (Excision.push i x ξ) =
      (g : ℂ) * ((ξ (d.inverse 1) : ℂ) + I * (ξ (d.inverse I) : ℂ)) := by
  let L := LinearEquiv.ofBijective (mfderiv U.model P.M.model i.f x).toLinearMap (i.regular x)
  have hv (v : ℂ) : L.symm (((P.c j).d (i.f x)).inverse v) = d.inverse (↑g⁻¹ * v) := by
    apply L.injective
    rw [L.apply_symm_apply, (invD P j _ hx).inverse_apply_eq]
    change v = (P.c j).d (i.f x) (mfderiv U.model P.M.model i.f x _)
    rw [h, show d (d.inverse ((↑g⁻¹ : ℂ) * v)) = _ from
      (hd.inverse_apply_eq.mp rfl).symm, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one, one_mul]
  unfold Chart.coeff Excision.push
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  change (ξ (L.symm _) : ℂ) + I * (ξ (L.symm _) : ℂ) = _
  rw [hv,hv,mul_one]
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Circle.coe_inv_eq_conj,
    starRingEnd_self_apply] using coeff_mul (ξ.comp d.inverse.toLinearMap) (↑g⁻¹)

lemma move_e {M : Manifold} {D : Psi.Summand M} (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair)
    {x y : M} (h : x = y) (v : D.fiber x) : E y (moveFiber D h v) = E x v := by
  subst y; rfl

lemma weight_spin (j : Bool) (g : Circle) (z η : ℂ) (t r : ℝ) (v : Pair) :
    let k : Circle := if j then g else g⁻¹
    diag (if j then ↑(g⁻¹) else ↑g) (if j then 1 else ↑(g⁻¹))
      (spin (t * mass j (k * z)) (r * phase (k * η))
        (diag 1 (if j then ↑((g⁻¹)⁻¹) else 1) v)) =
      spin (t * mass j z) (r * phase η) v := by
  have unit : conj (↑g : ℂ) * ↑g = 1 := by rw [Complex.conj_mul']; simp
  have mg : mass false (↑g⁻¹ * z) = (↑g⁻¹ : ℂ) * mass false z := by
    simp [mass, mul_div_assoc]
  have mw : mass true (g * z) = mass true z := by simp [mass]
  have ph (u : Circle) : phase (u * η) = u * phase η := by
    rw [phase_mul, show phase u = u by simp [phase]]
  cases j <;> simp only [Bool.false_eq_true, ↓reduceIte, inv_inv, ph, mg, mw] <;> simp only [
    Circle.coe_inv_eq_conj, diag, spin, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
    starRingEnd_self_apply, one_mul] <;> apply Prod.ext <;> dsimp only
  · linear_combination (I * r * phase η * v.1 + t * mass false z * v.2) * unit
  · linear_combination (conj (t : ℂ) * conj (mass false z) * v.1 +
      I * conj (r : ℂ) * conj (phase η) * v.2) * unit
  · linear_combination (I * r * phase η * v.1 + t * mass true z * v.2) * unit
  · linear_combination I * conj (r : ℂ) * conj (phase η) * v.2 * unit

lemma invariant (t r : ℝ) (g : Circle) (x : P.M) (ξ : Cotangent P.M x) :
    symbolOrbit P.a P.b (sym P t r) g x ξ = sym P t r x ξ := by
  let j := P.pick x
  have hx : x ∈ (P.c j).source := P.mem_pick x
  let i := backMap (𝓡 1) g (M := P.M)
  let k : Circle := if j then g else g⁻¹
  have hy : g⁻¹ • x ∈ (P.c j).source := (P.rotate j g⁻¹ x hx).1
  have hk : (if j then (↑((g⁻¹)⁻¹) : ℂ) else ↑g⁻¹) = k := by unfold k; split <;> simp
  have hz : (P.c j).toFun (g⁻¹ • x) = k * (P.c j).toFun x := by
    rw [← hk]; exact (P.rotate j g⁻¹ x hx).2
  have hc : (P.c j).coeff (g⁻¹ • x) (Excision.push i x ξ) = k * (P.c j).coeff x ξ := by
    apply push_coeff P i j x hy ξ _ (invD P j x hx) k
    intro v
    rw [← hk]; exact P.d_rotate j g⁻¹ x hx v
  ext v : 1
  apply ((P.F j).e x).injective
  change (P.F j).e x (P.b.act g x (sym P t r (g⁻¹ • x) (Excision.push i x ξ)
    (inverseAct P.a g x v))) = _
  erw [P.weightT j g x hx, read_sym P j _ hy, read_sym P j _ hx, hz, hc]
  unfold inverseAct
  erw [LinearMap.comp_apply, P.weightD j g⁻¹ _ hy, move_e]
  exact weight_spin j g _ _ _ _ _

open RotationPlane in
def out : Pair ≃ₗ[ℂ] Pair :=
  let L : Pair →ₗ[ℂ] Pair := {
    toFun v := (plus v, minus v)
    map_add' := by intros; ext1 <;> simp [plus,minus] <;> ring
    map_smul' := by intros; ext1 <;> simp [plus,minus] <;> ring }
  have hi : Function.Injective L := fun _ _ h => pair_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def inp := out.trans (LinearEquiv.prodComm ℂ ℂ ℂ)

lemma spin_block (z η : ℂ) (v : Pair) :
    spin z η (inp v) = out (RotationPlane.block z η v) :=
  Prod.ext (RotationPlane.plus_block z η v).symm (RotationPlane.minus_block z η v).symm

lemma spin_iso {z η : ℂ} (h : z ≠ 0 ∨ η ≠ 0) : Function.Bijective (spin z η) := by
  have eq : ⇑(spin z η) = out ∘ (RotationPlane.mat z η) ∘ inp.symm := by
    funext v
    simpa [RotationPlane.mat] using spin_block z η (inp.symm v)
  rw [eq]
  exact out.bijective.comp ((RotationPlane.mat_iso h).comp inp.symm.bijective)

def core : Set P.M := {x | x ∈ (P.c false).source ∧ (P.c false).toFun x = 0}

lemma mem_inv (z : ℂ) : (P.c false).invFun z ∈ (P.c false).source :=
  (P.c false).map_target (by rw [(P.c false).onto]; trivial)

lemma coord_inv (z : ℂ) : (P.c false).toFun ((P.c false).invFun z) = z :=
  (P.c false).right_inv (by rw [(P.c false).onto]; trivial)

lemma core_eq : core P = {(P.c false).invFun 0} := by
  ext x
  constructor
  · rintro ⟨h,e⟩
    exact (show x = _ from ((P.c false).left_inv h).symm.trans (congrArg _ e))
  · rintro rfl
    exact ⟨mem_inv P _, coord_inv P _⟩

lemma stable_core (g : Circle) (x : P.M) (hx : x ∈ core P) : g • x ∈ core P :=
  ⟨(P.rotate false g x hx.1).1, by rw [(P.rotate false g x hx.1).2, hx.2, mul_zero]⟩

def seam (K : Set P.M) (hc : IsCompact K) (hs : ∀ g : Circle, ∀ x ∈ K, g • x ∈ K)
    (t : ℝ) (ht : ∀ x ∉ K, t = 1 ∧ x ∉ core P) : Seam P.a P.b where
  K := K
  compact := hc
  stable := hs
  s := sym P t
  continuous := sym_cont P K _ continuous_const
  iso x r ξ he := by
    let j := P.pick x
    have hx : x ∈ (P.c j).source := P.mem_pick x
    have h : (t : ℂ) * mass j ((P.c j).toFun x) ≠ 0 ∨
        (r : ℂ) * phase ((P.c j).coeff x ξ) ≠ 0 := by
      rcases he.2.1 with hr|hk
      · subst r
        have hn := coeff_ne P j x hx (he.2.2.resolve_left one_ne_zero)
        right; simp [phase, hn]
      · obtain ⟨h1,h2⟩ := ht x hk
        left
        rw [h1,ofReal_one,one_mul]
        unfold mass
        have hn : (↑(max 1 ‖(P.c j).toFun x‖) : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
        split
        · exact div_ne_zero one_ne_zero hn
        · rename_i hfalse
          apply div_ne_zero _ hn
          have hj : j = false := Bool.eq_false_iff.mpr hfalse
          rw [hj] at hx ⊢
          exact fun h => h2 ⟨hx,h⟩
    exact ((P.F j).e x).symm.bijective.comp ((spin_iso h).comp ((P.E j).e x).bijective)
  rays x r ξ _ c hc := by
    unfold sym loc
    have h (j : Bool) : (P.c j).coeff x (c • ξ) = c • (P.c j).coeff x ξ := by
      simp [Chart.coeff, real_smul]; ring
    rw [h, ← ray_eq, RotationPlane.ray_scale _ _ _ hc, ray_eq]
  center x _ ξ := by simp [sym,loc]
  invariant g x r ξ _ := invariant P t r g x ξ

def initial := seam P (core P) (by rw [core_eq]; exact isCompact_singleton)
  (stable_core P) 1 (fun _ h => ⟨rfl,h⟩)

def hom (t : ℝ) := seam P univ (by
  let := P.closed.1
  exact isCompact_univ) (fun _ _ _ => trivial) (1-t) (fun x h => (h trivial).elim)

lemma path : Path (initial P) (hom P 1) := by
  let := P.closed.1
  refine ⟨univ,isCompact_univ,fun _ _ _ => trivial,subset_univ _,subset_univ _,
    hom P,sym_cont P univ (fun t => 1-t) (by fun_prop),fun _ _ => subset_univ _,?_⟩
  intro x r ξ _
  change sym P (1-0) r x ξ = sym P 1 r x ξ ∧ _
  rw [sub_zero]
  exact ⟨rfl,rfl⟩

lemma terminal (x : P.M) (ξ : Cotangent P.M x) : (hom P 1).s 1 x ξ = P.symbol x ξ := by
  rw [compatible P _ _ (P.mem_pick x)]
  change sym P (1-1) 1 x ξ = _
  ext v : 1
  apply ((P.F (P.pick x)).e x).injective
  rw [read_sym P _ _ (P.mem_pick x)]
  simp [RotationSphere.Model.localSymbol,spin,diag]

section
variable {U : Manifold} (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,ℂ)⟯ ℂ)

def incl (x : U) := (P.c false).invFun (f x)

lemma incl_smooth : ContMDiff U.model P.M.model ∞ (incl P f) :=
  (P.c false).backward.comp f.contMDiff

lemma incl_d (x : U) (v : Tangent U x) :
    (P.c false).d (incl P f x) (mfderiv U.model P.M.model (incl P f) x v) =
      mfderiv U.model 𝓘(ℝ,ℂ) f x v := by
  have eq : (P.c false).toFun ∘ incl P f = f := funext fun y => coord_inv P (f y)
  have h := congrArg (fun k => mfderiv U.model 𝓘(ℝ,ℂ) k x v : (U → ℂ) → ℂ) eq
  rw [mfderiv_comp x (((P.c false).forward.contMDiffAt
    ((P.c false).open_source.mem_nhds (mem_inv P (f x)))).mdifferentiableAt (by simp))
    ((incl_smooth P f).mdifferentiableAt (by simp))] at h
  exact h

def inclusion : D01_02.Inclusion U P.M where
  f := incl P f
  smooth := incl_smooth P f
  embedding := ((P.c false).toOpenPartialHomeomorph.symm.isOpenEmbedding
    (P.c false).onto).comp f.toHomeomorph.isOpenEmbedding
  regular x := by
    have hd := (invD P false _ (mem_inv P (f x))).bijective
    have hf : Function.Bijective (mfderiv U.model 𝓘(ℝ,ℂ) f x) :=
      (f.mfderivToContinuousLinearEquiv (by simp) x).bijective
    constructor
    · intro u v h
      apply hf.1
      rw [← incl_d P f x u, ← incl_d P f x v, h]
    · intro w
      obtain ⟨v,h⟩ := hf.2 ((P.c false).d _ w)
      exact ⟨v,hd.1 ((incl_d P f x v).trans h)⟩

lemma incl_mem (x : U) : (inclusion P f).f x ∈ (P.c false).source := mem_inv P _
lemma incl_eq (x : U) : (P.c false).toFun ((inclusion P f).f x) = f x := coord_inv P _

lemma incl_range : range (inclusion P f).f = (P.c false).source := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact incl_mem P f y
  · intro h
    obtain ⟨y,hy⟩ := f.surjective ((P.c false).toFun x)
    exact ⟨y,(congrArg (P.c false).invFun hy).trans ((P.c false).left_inv h)⟩

lemma incl_coeff (x : U) (ξ : Cotangent U x) :
    (Vertical.metricDual ℂ ((P.c false).coeff ((inclusion P f).f x)
      (Excision.push (inclusion P f) x ξ))).toLinearMap.comp
      (mfderiv U.model 𝓘(ℝ,ℂ) f x).toLinearMap = ξ := by
  have hd : (mfderiv U.model 𝓘(ℝ,ℂ) f x).IsInvertible :=
    ⟨f.mfderivToContinuousLinearEquiv (by simp) x,rfl⟩
  rw [push_coeff P _ false x (incl_mem P f x) ξ _ hd 1 (by
    intro v; rw [Circle.coe_one,one_mul]; exact incl_d P f x v), Circle.coe_one,one_mul]
  exact recover (M := U) (x := x) _ hd ξ

variable [MulAction Circle U]

lemma equiv (hf : ∀ (g : Circle) x, f (g • x) = (g : ℂ) * f x) (g : Circle) (x : U) :
    (inclusion P f).f (g • x) = g • (inclusion P f).f x := by
  apply (P.c false).toOpenPartialHomeomorph.injOn (incl_mem P f _) (P.rotate false g _ (incl_mem P f x)).1
  change (P.c false).toFun _ = (P.c false).toFun _
  rw [incl_eq, (P.rotate false g _ (incl_mem P f x)).2, incl_eq,hf]
  rfl
end

variable {U : Manifold} (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,ℂ)⟯ ℂ)
  {D T : Psi.Summand U} {S : Psi.Summand P.M} {h : S.B.Metric}

def disk : Set U := {x | ‖f x‖ < 1}

def identify (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) (A : UnitFrame S h (P.c false))
    (L : Pair ≃ₗ[ℂ] Pair) (x : U) : D.fiber x ≃ₗ[ℂ] S.fiber ((inclusion P f).f x) :=
  ((E x).trans L).trans (A.e _).symm

lemma identify_read (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) (A : UnitFrame S h (P.c false))
    (L : Pair ≃ₗ[ℂ] Pair) (x : U) (v : D.fiber x) :
    A.e _ (identify P f E A L x v) = L (E x v) := by simp [identify]

lemma identify_cont (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) (A : UnitFrame S h (P.c false))
    (L : Pair ≃ₗ[ℂ] Pair) (he : RotationBlock.Frame D E) (u : U) (v : P.M) w :
    ContinuousOn (fun x => S.B.coord v ((inclusion P f).f x)
      (identify P f E A L x (D.project x ((D.B.coord u x).symm w))).val)
      (disk f ∩ (D.B.patch u ∩ (inclusion P f).f ⁻¹' S.B.patch v)) := by
  intro x hx
  let J (y : P.M) := ((S.B.coord v y).toLinearMap.comp
    ((S.fiber y).subtype.comp (A.e y).symm.toLinearMap)).toContinuousLinearMap
  have hj : ContinuousAt J ((inclusion P f).f x) := continuousAt_clm_apply.mpr fun b =>
    (A.write v b).continuousOn.continuousAt
      (((P.c false).open_source.inter (S.B.opened v)).mem_nhds ⟨incl_mem P f x,hx.2.2⟩)
  have hl := L.toContinuousLinearEquiv.continuous.continuousAt.comp
    ((he.1 u w).continuousAt ((D.B.opened u).mem_nhds hx.2.1))
  exact ((hj.comp (inclusion P f).embedding.continuous.continuousAt).clm_apply hl).continuousWithinAt

lemma back_cont (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) (A : UnitFrame S h (P.c false))
    (L : Pair ≃ₗ[ℂ] Pair) (he : RotationBlock.Frame D E) (u : P.M) (v : U) w :
    ContinuousOn (fun x => D.B.coord v x
      ((identify P f E A L x).symm
        (S.project _ ((S.B.coord u ((inclusion P f).f x)).symm w))).val)
      (disk f ∩ ((inclusion P f).f ⁻¹' S.B.patch u ∩ D.B.patch v)) := by
  intro x hx
  let J (y : U) := ((D.B.coord v y).toLinearMap.comp
    ((D.fiber y).subtype.comp (E y).symm.toLinearMap)).toContinuousLinearMap
  have hj : ContinuousAt J x := continuousAt_clm_apply.mpr fun b =>
    (he.2 v b).continuousAt ((D.B.opened v).mem_nhds hx.2.2)
  have hl := L.symm.toContinuousLinearEquiv.continuous.continuousAt.comp
    (((A.read u w).continuousOn.continuousAt
      (((P.c false).open_source.inter (S.B.opened u)).mem_nhds ⟨incl_mem P f x,hx.2.1⟩)).comp
        (inclusion P f).embedding.continuous.continuousAt)
  exact (hj.clm_apply hl).continuousWithinAt

variable [MulAction Circle U] [ContMDiffSMul (𝓡 1) U.model ∞ Circle U]
  {a : SummandAction (G := Circle) (𝓡 1) D}
  {b : SummandAction (G := Circle) (𝓡 1) T}

omit [ContMDiffSMul (𝓡 1) U.model ∞ Circle U] in
lemma stable_disk (hf : ∀ (g : Circle) x, f (g • x) = (g : ℂ) * f x) (g : Circle)
    (x : U) (hx : x ∈ disk f) : g • x ∈ disk f := by
  change ‖f (g • x)‖ < 1
  simpa [hf] using (show ‖f x‖ < 1 from hx)

omit [ContMDiffSMul (𝓡 1) U.model ∞ Circle U] in
lemma along_read (hf : ∀ (g : Circle) x, f (g • x) = (g : ℂ) * f x)
    (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) (A : UnitFrame S h (P.c false))
    (L : Pair ≃ₗ[ℂ] Pair) (g : Circle) (x : U) (hx : x ∈ disk f)
    (s : ∀ y, D.fiber y) (t : ∀ y, S.fiber y)
    (ht : ∀ y ∈ disk f, t ((inclusion P f).f y) = identify P f E A L y (s y)) :
    A.e _ (t (g⁻¹ • (inclusion P f).f x)) = L (E _ (s (g⁻¹ • x))) := by
  rw [← equiv P f hf, ht _ (stable_disk f hf _ x hx), identify_read]

def src (hf : ∀ (g : Circle) x, f (g • x) = (g : ℂ) * f x)
    (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) (he : RotationBlock.Frame D E)
    (ha : ∀ g x v, E x (a.act g x v) = E _ v) :
    Along (inclusion P f) (disk f) a P.a where
  f x := (identify P f E (P.E false) inp x).toLinearMap
  continuous := identify_cont P f E _ inp he
  equiv g x hx s t ht := by
    apply ((P.E false).e _).injective
    simp only [LinearEquiv.coe_coe,identify_read,ha,P.weightD false g _ (incl_mem P f x),
      along_read P f hf E (P.E false) inp g x hx s t ht]
    simp [diag]

def dst (hf : ∀ (g : Circle) x, f (g • x) = (g : ℂ) * f x)
    (F : ∀ x, T.fiber x ≃ₗ[ℂ] Pair) (he : RotationBlock.Frame T F)
    (hb : ∀ g x v, F x (b.act g x v) = RotationBlock.rotate g (F _ v)) :
    Along (inclusion P f) (disk f) b P.b where
  f x := (identify P f F (P.F false) out x).toLinearMap
  continuous := identify_cont P f F _ out he
  equiv g x hx s t ht := by
    apply ((P.F false).e _).injective
    simp only [LinearEquiv.coe_coe,identify_read,hb,P.weightT false g _ (incl_mem P f x),
      along_read P f hf F (P.F false) out g x hx s t ht]
    rw [Circle.coe_inv_eq_conj]
    exact Prod.ext (RotationPlane.plus_rotate g _) (RotationPlane.minus_rotate g _)

lemma match_block (p : Seam a b)
    (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) (F : ∀ x, T.fiber x ≃ₗ[ℂ] Pair)
    (hp : ∀ x r (η : ℂ),
      let ξ : Cotangent U x := ((Vertical.metricDual ℂ η).toLinearMap).comp
        (mfderiv U.model 𝓘(ℝ,ℂ) f x).toLinearMap
      Edge p.K x r ξ → ∀ v, RotationBlock.odd (F x (p.s r x ξ v)) =
        Vertical.bott orthonormalBasisOneI (f x) ((r / ‖η‖) • η) (RotationBlock.even (E x v)))
    (x : U) (hx : x ∈ disk f) (r : ℝ) (ξ : Cotangent U x) (he : Edge p.K x r ξ)
    (v : D.fiber x) :
    (initial P).s r ((inclusion P f).f x) (Excision.push (inclusion P f) x ξ)
      (identify P f E (P.E false) inp x v) =
      identify P f F (P.F false) out x (p.s r x ξ v) := by
  let η := (P.c false).coeff ((inclusion P f).f x) (Excision.push (inclusion P f) x ξ)
  have hb := hp x r η
  dsimp only [η] at hb
  rw [incl_coeff] at hb
  have eq : F x (p.s r x ξ v) = RotationPlane.block (f x) (RotationPlane.ray r η) (E x v) :=
    RotationPlane.odd_injective ((hb he v).trans (RotationPlane.block_bott _ _ _).symm)
  have hm : mass false (f x) = f x := by
    simp [mass, max_eq_left (show ‖f x‖ < 1 from hx).le]
  apply ((P.F false).e _).injective
  change (P.F false).e _ (sym P 1 r _ _ _) = _
  rw [read_sym P false _ (incl_mem P f x), identify_read, identify_read, eq, incl_eq,
    hm, ofReal_one, one_mul, ray_eq]
  exact spin_block _ _ _

lemma ker_zero {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (L : X ≃ₗ[ℂ] Y) (w : LinearMap.ker L.toLinearMap) : w.val = 0 :=
  L.injective (w.property.trans (map_zero L).symm)

theorem result : Spec.result := by
  intro P U _ _ D T a b p hp
  obtain ⟨f,E,F,hf,hE,hF,ha,hb,hK,hp⟩ := hp
  refine ⟨inclusion P f,initial P,hom P 1,equiv P f hf,incl_range P f,?_,?_,path P,
    fun x ξ _ => terminal P x ξ⟩
  · let A := identify P f E (P.E false) inp
    let B := identify P f F (P.F false) out
    refine ⟨{
      W := disk f
      opened := isOpen_lt f.continuous.norm continuous_const
      stable := stable_disk f hf
      core := ?_
      image := ?_
      src := src P f hf E hE ha
      dst := dst P f hf F hF hb
      back := fun x => (A x).symm.toLinearMap
      retract := fun x _ => (A x).symm_apply_apply
      continuous := back_cont P f E (P.E false) inp hE
      equiv := ?_
      extra := fun _ => 0
      regular := ?_
      intertwine := ?_
      target := ?_
      block := ?_
    }, ?_⟩
    · rw [hK]
      intro x hx
      change f x = 0 at hx
      change ‖f x‖ < 1
      simp [hx]
    · change core P = _
      rw [hK,core_eq]
      ext y
      constructor
      · rintro rfl
        exact ⟨f.symm 0,f.apply_symm_apply _,congrArg (P.c false).invFun (f.apply_symm_apply _)⟩
      · rintro ⟨x,hx,rfl⟩
        exact congrArg (P.c false).invFun (show f x = 0 from hx)
    · intro g x hx t s hs
      have ht : ∀ y ∈ disk f, t ((inclusion P f).f y) = A y (s y) := by
        intro y hy
        rw [hs y hy]
        exact ((A y).apply_symm_apply _).symm
      apply (A x).injective
      change A x ((A x).symm _) = _
      rw [LinearEquiv.apply_symm_apply]
      exact ((src P f hf E hE ha).equiv g x hx s t ht).symm
    · intro u v w
      simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero]
      exact continuousOn_const
    · intro g x hx t s hs
      have h : s (g⁻¹ • (inclusion P f).f x) = 0 := by
        rw [← equiv P f hf, hs _ (stable_disk f hf _ x hx)]
        rfl
      rw [h,map_zero]
      rfl
    · intro x _
      constructor
      · intro u v huv
        apply Prod.ext
        · apply (B x).injective
          simp only [LinearMap.zero_apply, add_zero] at huv
          exact huv
        · exact Subtype.ext ((ker_zero (A x).symm u.2).trans (ker_zero (A x).symm v.2).symm)
      · intro v
        refine ⟨((B x).symm v,0),?_⟩
        simp only [LinearMap.zero_apply,add_zero]
        exact (B x).apply_symm_apply _
    · intro x hx r ξ he v w
      rw [ker_zero (A x).symm w,add_zero,LinearMap.zero_apply,add_zero]
      exact match_block P f p E F hp x hx r ξ he v
    · ext x
      change ‖f x‖ < 1 ↔ ‖(P.c false).toFun ((inclusion P f).f x)‖ < 1
      rw [incl_eq]
  · intro j x hx r ξ v
    change (P.F j).e x (sym P 1 r x ξ v) = _
    rw [read_sym P j x hx, ofReal_one,one_mul]
    rfl

end IndexGeometry.GEO12.RotationLocalization
