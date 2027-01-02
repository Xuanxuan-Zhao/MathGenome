import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0305Trace

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter
namespace IndexGeometry.GEO12.Heat.C03_05
open Geometry Sobolev Radial Radial.C0303 Transport.Native TensorCalculus
set_option maxHeartbeats 1200000
variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
  (μ : Volume A.g) {r : ℝ} (P : Normal A.g r)

include P in
private lemma shortNear (y : M) (v : X M) :
    ∀ᶠ t : ℝ in 𝓝 0, radius A.g y (t • v) < r := by
  have h : Continuous (fun t : ℝ => radius A.g y (t • v)) := by
    have aux (z : Tangent M y) : Continuous (fun t : ℝ =>
        Real.sqrt (A.g.g y (t • z) (t • z))) := by
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
      fun_prop
    exact aux v
  refine h.continuousAt.eventually (p := fun z => z < r) ?_
  apply gt_mem_nhds
  dsimp only
  rw [zero_smul]
  change Real.sqrt (A.g.g y (0 : Tangent M y) 0) < r
  simpa using P.pos

private def path (y : M) (v : X M) (t : ℝ) := P.e y (t • v)

private lemma pathSmooth (y : M) (v : X M) {t : ℝ} (h : radius A.g y (t • v) < r) :
    ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ (path A P y v) t := by
  have he := (P.smooth y).contMDiffAt ((P.e y).open_source.mem_nhds (normal_mem P h))
  exact he.comp t (f := fun t : ℝ => t • v)
    (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))

private lemma pathSpeed (y : M) (v : X M) {t : ℝ} (h : radius A.g y (t • v) < r) :
    speedAt (path A P y v) t = mfderiv 𝓘(ℝ,X M) M.model (P.e y) (t • v) v := by
  have hd : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using! (hasDerivAt_id' t).smul_const v
  have e := mfderiv_comp t ((normal_differentiable P y).mdifferentiableAt (normal_mem P h))
    (mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt)
  rw [mfderiv_eq_fderiv] at e
  unfold speedAt path
  rw [show (fun t : ℝ => P.e y (t • v)) = (P.e y) ∘ (fun t : ℝ => t • v) from rfl,e]
  exact congrArg (mfderiv 𝓘(ℝ,X M) M.model (P.e y) (t • v)) hd.deriv

private lemma leadEq {c τ : Coeff E} (hl : leading A P c) (ht : RadialTransport P τ)
    (y x : M) (h : tube A P x y) (w : E.fiber y) :
    c x y w = C0303.weight P y x • τ x y w := by
  suffices ∀ v, radius A.g y v < r →
      c (P.e y v) y w = C0303.weight P y (P.e y v) • τ (P.e y v) y w by
    have H := this _ h.2
    rwa [(P.e y).right_inv h.1] at H
  intro v hv
  obtain ⟨h0,h1,L,hL,he⟩ := hl.2 y v hv
  have hp := endpoints (A := A) (s := fun x => τ x y w) h0 h1 (ht.2.2 y v hv w)
  rw [ht.1,LinearMap.id_apply] at hp
  have hu := transport_unique A (hL w) hp
  have eq : L w = τ (P.e y v) y w := by
    have aux {a b : M} (e : a = b) (u z : E.fiber b)
        (h : (e.symm ▸ u : E.fiber a) = e.symm ▸ z) : u = z := by subst b; exact h
    exact aux h1 _ _ hu
  rw [he _ (frame_exists A.g y).choose_spec]
  simp only [LinearMap.smul_apply,LinearEquiv.coe_coe,eq,Complex.ofReal_inv,C0303.weight,densityRatio,
    (P.e y).left_inv (normal_mem P hv)]

include μ in
private lemma flatSpeed {τ : Coeff E} (ht : RadialTransport P τ)
    (y : M) (w : E.fiber y) (v : X M) {t : ℝ} (hn : t ≠ 0)
    (h : radius A.g y (t • v) < r) :
    covD A.D (fun z => τ z y w) (path A P y v t) (speedAt (path A P y v) t) = 0 := by
  let u := t • v
  let S := fun z => τ z y w
  let d := path A P y u
  have he : d 1 = P.e y u := by simp [d,path]
  have hz : ∀ h' : tube A P (d 1) y, covD A.D S (d 1) (radialVector A P h') = 0 := by
    intro h'
    erw [← velocity_one P h h']
    exact parallel_covD A (c := d) (tubeOpen P μ y) (coeff_section A P μ ht.2.1 y w)
      h' (ht.2.2 y u h w) (right_mem_Icc.mpr zero_le_one)
      (unitUnique (right_mem_Icc.mpr zero_le_one))
  rw [he] at hz
  have H := hz (normal_tube P h)
  rw [radialVector_exp P h] at H
  rw [pathSpeed A P y v h]
  unfold covD at H ⊢
  change A.D.D S (P.e y u) (mfderiv 𝓘(ℝ,X M) M.model (P.e y) u (t • v)) = 0 at H
  let L : X M →ₗ[ℝ] RestrictScalars ℝ ℂ (E.fiber (P.e y u)) :=
    (A.D.D S (P.e y u)).comp (mfderiv 𝓘(ℝ,X M) M.model (P.e y) u).toLinearMap
  have H' : (t : ℂ) • (show E.fiber _ from L v) = 0 := (map_smul L t v).symm.trans H
  exact (smul_eq_zero.mp H').resolve_left (Complex.ofReal_ne_zero.mpr hn)

include μ in
private lemma rayFormula {c τ : Coeff E} (hl : leading A P c) (hc : smoothCoeff A P c)
    (ht : RadialTransport P τ) (y : M) (w : E.fiber y) (v : X M) :
    let d := path A P y v
    let f := fun t : ℝ => (Real.sqrt (jac A P y (t • v) (frame_exists A.g y).choose))⁻¹
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), covD A.D (fun z => c z y w) (d t) (speedAt d t) =
      ((deriv f t : ℝ) : ℂ) • τ (d t) y w := by
  intro d f
  have ho := tubeOpen P μ y
  have hs := coeff_section A P μ ht.2.1 y w
  have hw := weight_smooth P μ y
  have he : (fun t => C0303.weight P y (d t)) =ᶠ[𝓝 0] fun t => (f t : ℂ) := by
    filter_upwards [shortNear A P y v] with t h
    unfold C0303.weight densityRatio d path
    rw [(P.e y).left_inv (normal_mem P h)]
  filter_upwards [eventually_mem_nhdsWithin, (shortNear A P y v).filter_mono nhdsWithin_le_nhds,
    he.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds] with t hn h he'
  have hx : tube A P (d t) y := normal_tube P h
  have hd := scalar_along ho hx hw ((pathSmooth A P y v h).mdifferentiableAt (by simp))
  have hf : DifferentiableAt ℝ f t := by
    apply (Complex.reCLM.differentiableAt.comp t hd.differentiableAt).congr_of_eventuallyEq
    filter_upwards [he'] with s e
    exact (congrArg Complex.re e).symm
  have eq := hd.unique (hf.hasDerivAt.ofReal_comp.congr_of_eventuallyEq he')
  have hz := flatSpeed A μ P ht y w v hn h
  unfold covD at hz ⊢
  rw [A.D.locality _ ho _ _ (coeff_section A P μ hc y w) (section_scale hw hs)
    (fun z hz => leadEq A P hl ht y z hz w) _ hx, A.D.leibniz _ ho _ _ hw hs _ hx]
  erw [hz,eq,smul_zero,add_zero]

private lemma speedDiff {d : ℝ → M} {y : M} (he : d 0 = y)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ d t) (i : Fin M.dim) :
    DifferentiableAt ℝ (fun t => components y (d t) (speedAt d t) i) 0 := by
  let C := fun _ : ℝ => d
  have h : ∀ᶠ q in 𝓝 ((0:ℝ),(0:ℝ)), PathRegular C q := by
    have tp : Tendsto Prod.snd (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 (0:ℝ)) := continuousAt_snd
    filter_upwards [tp.eventually hd] with q hq
    exact ContMDiffAt.comp q (f := Prod.snd) (g := d) hq
      (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))
  have ha : d 0 ∈ (chart y).source := by rw [he]; exact mem_extChartAt_source _
  have H := (smooth_speed C y h ha).differentiableAt (by simp)
  exact (differentiableAt_apply i _).comp 0 (H.comp 0 (f := fun t : ℝ => ((0:ℝ),t)) (by fun_prop))

-- The coordinate second derivative. The Levi-Civita correction vanishes
-- at a point where the first covariant derivative is zero.
private def Hess (s : Field E) (y : M) (u v : Tangent M y) : E.fiber y :=
  ∑ j, (components y y v j : ℂ) • covD A.D (bundleNabla A.D (coordField y j) s) y u

-- Differentiate the velocity components and the section columns separately.
-- The velocity derivative contributes only through the first covariant derivative.
private lemma motion {s : Field E} {U : Set M} (ho : IsOpen U) (hs : E.SectionOn U s)
    {d : ℝ → M} {y : M} (hy : y ∈ U) (he : d 0 = y)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ d t)
    (v : X M) (hv : @id (X M) (speedAt d 0) = v) (k : Fin E.rank) :
    let F := fun t => E.coord y (d t) (covD A.D s (d t) (speedAt d t)) k
    ContinuousAt F 0 ∧ ((∀ u, covD A.D s y u = 0) →
      HasDerivAt F (E.coord y y (Hess A s y v v) k) 0) := by
  subst y v
  intro F
  let a := d 0
  let W := U ∩ (chart a).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source a)
  have ha : a ∈ (chart a).source := mem_extChartAt_source _
  have hm : a ∈ W := ⟨hy,ha⟩
  have h0 := hd.self_of_nhds.mdifferentiableAt (by simp)
  let S := fun j => bundleNabla A.D (coordField a j) s
  let B := fun j t => E.coord a (d t) (S j (d t)) k
  let C := fun (j : Fin M.dim) t => components a (d t) (speedAt d t) j
  have hS (j) : E.SectionOn W (S j) :=
    A.D.smooth W hw _ _ (restrict_section hs inter_subset_left)
      ((extend_smooth a (basis a j)).mono inter_subset_right)
  have hB (j) := scalar_along (hw.inter (E.opened a)) ⟨hm,E.covers a⟩ (hS j a k) h0
  have hC (j) : DifferentiableAt ℝ (C j) 0 := speedDiff rfl hd j
  have eq : F =ᶠ[𝓝 0] fun t => ∑ j, C j t • B j t := by
    filter_upwards [h0.continuousAt ((isOpen_extChartAt_source a).mem_nhds ha)] with t ht
    unfold F
    rw [coord_expand A.D a ht s (speedAt d t),Finset.sum_apply]
    rfl
  constructor
  · apply ContinuousAt.congr _ eq.symm
    exact tendsto_finsetSum _ (fun j _ => (hC j).continuousAt.smul (hB j).continuousAt)
  intro hz
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  unfold Hess
  rw [map_sum,Finset.sum_apply]
  apply HasDerivAt.fun_sum
  intro j _
  have z : S j a = 0 := hz _
  have hb : HasDerivAt (B j) (E.coord a a (covD A.D (S j) a (speedAt d 0)) k) 0 := by
    rw [coord_covD A.D hw hm (hS j) a (E.covers a),z,map_zero,map_zero,Pi.zero_apply,add_zero]
    exact hB j
  have H := (hC j).hasDerivAt.smul hb
  have bz : B j 0 = 0 := by change E.coord a a (S j a) k = 0; rw [z,map_zero]; rfl
  rw [bz,smul_zero,add_zero] at H
  rw [map_smul,Complex.coe_smul,Pi.smul_apply]
  exact H

include μ in
private lemma jet {c τ : Coeff E} (hl : leading A P c) (hc : smoothCoeff A P c)
    (ht : RadialTransport P τ) (y : M) (w : E.fiber y) (v : X M)
    (hf : let f := fun t : ℝ => (Real.sqrt (jac A P y (t • v) (frame_exists A.g y).choose))⁻¹
          HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) (ricci A.g y v v / 6) 0) :
    let s := fun z => c z y w
    covD A.D s y v = 0 ∧ ((∀ u, covD A.D s y u = 0) →
      Hess A s y v v = ((ricci A.g y v v / 6 : ℝ) : ℂ) • w) := by
  intro s
  let d := path A P y v
  let f := fun t : ℝ => (Real.sqrt (jac A P y (t • v) (frame_exists A.g y).choose))⁻¹
  have he : d 0 = y := by simp [d,path,center_eq P]
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ d t :=
    (shortNear A P y v).mono fun _ h => pathSmooth A P y v h
  have h := (shortNear A P y v).self_of_nhds
  have hv : @id (X M) (speedAt d 0) = v := by
    rw [show speedAt d 0 = _ from pathSpeed A P y v h]
    change @id (X M) (mfderiv 𝓘(ℝ,X M) M.model (P.e y) ((0:ℝ) • v) v) = v
    rw [zero_smul]
    exact derivative_zero P y v
  have hm : tube A P y y := by
    have hx : tube A P (d 0) y := normal_tube P h
    rwa [he] at hx
  have ho := tubeOpen P μ y
  have hs := coeff_section A P μ hc y w
  have hu := coeff_section A P μ ht.2.1 y w
  have H (k : Fin E.rank) :
      E.coord y y (covD A.D s y v) k = 0 ∧ ((∀ u, covD A.D s y u = 0) →
      E.coord y y (Hess A s y v v) k = E.coord y y (((ricci A.g y v v / 6 : ℝ) : ℂ) • w) k) := by
    let F := fun t => E.coord y (d t) (covD A.D s (d t) (speedAt d t)) k
    let B := fun t => E.coord y (d t) (τ (d t) y w) k
    have m := motion A ho hs hm he hd v hv k
    have hb := scalar_along (ho.inter (E.opened y)) (c := d) (t := 0)
      (by rw [he]; exact ⟨hm,E.covers y⟩) (hu y k) (hd.self_of_nhds.mdifferentiableAt (by simp))
    have db : DifferentiableAt ℝ B 0 := hb.differentiableAt
    have h0 : deriv f 0 = 0 := hf.1.deriv
    have h2 : HasDerivAt (deriv f) (ricci A.g y v v / 6) 0 := hf.2
    have dg := h2.ofReal_comp.mul db.hasDerivAt
    -- Continuity extends the punctured transport identity across the center.
    have eq : F =ᶠ[𝓝 0] fun t => ((deriv f t : ℝ) : ℂ) * B t := by
      apply (m.1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE dg.continuousAt).mp
      filter_upwards [rayFormula A μ P hl hc ht y w v] with t ht'
      erw [ht', map_smul, Pi.smul_apply,smul_eq_mul]
      rfl
    constructor
    · have z := eq.eq_of_nhds
      rw [h0,Complex.ofReal_zero,zero_mul] at z
      have aux (x : M) (p : X M) (ex : x = y) (ep : p = v)
          (e : E.coord y x (covD A.D s x p) k = 0) :
          E.coord y y (covD A.D s y v) k = 0 := by subst x p; exact e
      exact aux _ _ he hv z
    intro hz
    have e := (m.2 hz).unique (dg.congr_of_eventuallyEq eq)
    have b0 : B 0 = E.coord y y w k := by unfold B; rw [he,ht.1,LinearMap.id_apply]
    rw [h0,Complex.ofReal_zero,zero_mul,add_zero,b0] at e
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact e
  constructor
  · apply (E.coord y y).injective
    rw [map_zero]
    exact funext fun k => (H k).1
  intro hz
  exact (E.coord y y).injective (funext fun k => (H k).2 hz)

private lemma hessBasis (s : Field E) (y : M) (i j : Fin M.dim) :
    Hess A s y (basis y i) (basis y j) =
      covD A.D (bundleNabla A.D (coordField y j) s) y (basis y i) := by
  simp [Hess,coord_basis,Pi.basisFun_apply,Pi.single_apply,ite_smul]

private lemma mixed (s : Field E) (y : M) (w : E.fiber y)
    (H : ∀ v : Tangent M y, Hess A s y v v = ((ricci A.g y v v / 6 : ℝ) : ℂ) • w)
    (u v : Tangent M y) :
    Hess A s y u v + Hess A s y v u =
      ((ricci A.g y u v / 6 : ℝ) : ℂ) • w + ((ricci A.g y v u / 6 : ℝ) : ℂ) • w := by
  have left (p q z : Tangent M y) :
      Hess A s y (p+q) z = Hess A s y p z + Hess A s y q z := by
    have e (S : Field E) : covD A.D S y (p+q) = covD A.D S y p + covD A.D S y q :=
      map_add (A.D.D S y) p q
    simp only [Hess,e,smul_add,Finset.sum_add_distrib]
  have right (p q z : Tangent M y) :
      Hess A s y z (p+q) = Hess A s y z p + Hess A s y z q := by
    have e : components y y (p+q) = components y y p + components y y q :=
      map_add (mfderiv M.model 𝓘(ℝ,Model M) (extChartAt M.model y) y) p q
    simp only [Hess,e,Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]
  have radd : ricci A.g y (u+v) (u+v) =
      ricci A.g y u u + ricci A.g y u v + (ricci A.g y v u + ricci A.g y v v) := by
    change ricciForm A.g y (u+v) (u+v) = _
    rw [map_add (ricciForm A.g y) u v,LinearMap.add_apply,map_add,map_add]
    rfl
  have h := H (u+v)
  rw [left,right,right,H u,H v,radd] at h
  simp only [add_div,Complex.ofReal_add,add_smul] at h
  simp only [add_assoc] at h
  have e := add_left_cancel h
  simp only [← add_assoc] at e
  exact add_right_cancel e

private lemma contract (s : Field E) (y : M) (w : E.fiber y)
    (hz : ∀ u, covD A.D s y u = 0)
    (H : ∀ v : Tangent M y, Hess A s y v v = ((ricci A.g y v v / 6 : ℝ) : ℂ) • w) :
    roughLaplacian A.g A.D s y = -(((scalar A.g y / 6 : ℝ) : ℂ) • w) := by
  let G := (gram A.g y (basis y))⁻¹
  let B := fun i j => Hess A s y (basis y i) (basis y j)
  let R := fun i j => ((ricci A.g y (basis y i) (basis y j) / 6 : ℝ) : ℂ) • w
  let tr := fun F : Fin M.dim → Fin M.dim → E.fiber y =>
    ∑ i, ∑ j, (G i j : ℂ) • F i j
  have sym : G.IsSymm := by
    apply Matrix.IsSymm.inv
    ext i j
    exact A.g.symm y _ _
  -- Symmetrization suffices because the inverse Gram matrix is symmetric.
  have twice (F : Fin M.dim → Fin M.dim → E.fiber y) :
      (2 : ℂ) • tr F = tr (fun i j => F i j + F j i) := by
    have eq : tr F = tr (fun i j => F j i) := by
      unfold tr
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show G j i = G i j from congrArg (fun m : Matrix (Fin M.dim) (Fin M.dim) ℝ => m i j) sym]
    rw [two_smul]
    conv_lhs => rhs; rw [eq]
    simp only [tr,smul_add,Finset.sum_add_distrib]
  have eq : tr B = tr R := by
    apply smul_right_injective (E.fiber y) (show (2 : ℂ) ≠ 0 by norm_num)
    dsimp only
    rw [twice,twice]
    exact congrArg tr (funext fun i => funext fun j => mixed A s y w H (basis y i) (basis y j))
  have e1 : roughLaplacian A.g A.D s y = -(tr B) := by
    simp only [roughLaplacian,hz,sub_zero,tr,B,hessBasis,G]
    rfl
  rw [e1,eq]
  simp only [scalar,traceMetric,tr,R,G,Finset.sum_div,Complex.ofReal_sum,Finset.sum_smul,
    mul_div_assoc,Complex.ofReal_mul,mul_smul]

theorem traceOfJet {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g)
    {r : ℝ} (P : Normal A.g r) :
    (∀ (y : M) (v : X M) (b : Frame M y), orthonormal A.g y b →
      let f := fun t : ℝ => (Real.sqrt (jac A P y (t • v) b))⁻¹
      HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) (ricci A.g y v v / 6) 0) →
    ∀ (c : Coeff E), leading A P c → smoothCoeff A P c →
    ∀ y (w : E.fiber y), roughLaplacian A.g A.D (fun z => c z y w) y =
      -(((scalar A.g y / 6 : ℝ) : ℂ) • w) := by
  intro W c hl hc y w
  obtain ⟨τ,hτ⟩ := transports_exists P
  have ht := radial_transport P hτ
  have H (v : X M) := jet A μ P hl hc ht y w v (W y v _ (frame_exists A.g y).choose_spec)
  have hz : ∀ u, covD A.D (fun z => c z y w) y u = 0 := fun u => (H u).1
  exact contract A _ y w hz (fun v => (H v).2 hz)

end IndexGeometry.GEO12.Heat.C03_05
