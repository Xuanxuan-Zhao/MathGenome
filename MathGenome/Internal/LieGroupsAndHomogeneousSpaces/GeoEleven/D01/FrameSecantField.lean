import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameSecantField
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameInterpolation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open scoped Manifold ContDiff Topology Bundle
open Set Filter Bundle
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.FrameInterpolation
open Specs.GeoEleven.IsometryFrames Specs.GeoEleven.FrameSecantField

namespace GeoEleven.FrameSecantField

noncomputable section

private theorem normalized_difference
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℕ → A} {b w : A} {G : A → F} {L : A →L[ℝ] F}
    (hs : Tendsto s atTop (𝓝 b))
    (hw : Tendsto (fun i => ‖s i - b‖⁻¹ • (s i - b)) atTop (𝓝 w))
    (hG : HasFDerivAt G L b) :
    Tendsto (fun i => ‖s i - b‖⁻¹ • (G (s i) - G b)) atTop (𝓝 (L w)) := by
  have err := (hG.isLittleO.comp_tendsto hs).norm_right.tendsto_inv_smul_nhds_zero
  have lin := (L.continuous.tendsto w).comp hw
  simpa only [Function.comp_apply, map_smul, ← smul_add, sub_add_cancel, zero_add]
    using err.add lin

private theorem mixed_derivative
    {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : A × E → F} {b w : A} {y : E}
    (hG : ContDiffAt ℝ ∞ G (b, y)) :
    fderiv ℝ (fun a => fderiv ℝ (fun z => G (a, z)) y) b w =
      fderiv ℝ (fun z => fderiv ℝ (fun a => G (a, z)) b w) y := by
  ext e
  let S := fderiv ℝ (fderiv ℝ G) (b, y)
  let l := ContinuousLinearMap.inl ℝ A E
  let r := ContinuousLinearMap.inr ℝ A E
  have hD : ∀ᶠ q in 𝓝 (b, y), DifferentiableAt ℝ G q :=
    (hG.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp) |>.mono
      (fun _ h => h.differentiableAt (by simp))
  have left (z : E) : HasFDerivAt (fun a : A => (a, z)) l b :=
    (hasFDerivAt_id b).prodMk (hasFDerivAt_const z b)
  have right (a : A) : HasFDerivAt (fun z : E => (a, z)) r y :=
    (hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)
  have hR : (fun a => fderiv ℝ (fun z => G (a, z)) y) =ᶠ[𝓝 b]
      (fun a => (fderiv ℝ G (a, y)).comp r) := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto b).eventually hD] with a ha
    exact (ha.hasFDerivAt.comp y (right a)).fderiv
  have hL : (fun z => fderiv ℝ (fun a => G (a, z)) b w) =ᶠ[𝓝 y]
      (fun z => fderiv ℝ G (b, z) (l w)) := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto y).eventually hD] with z hz
    exact congrArg (fun T : A →L[ℝ] F => T w) (hz.hasFDerivAt.comp b (left z)).fderiv
  rw [hR.fderiv_eq, hL.fderiv_eq]
  have hS : HasFDerivAt (fderiv ℝ G) S (b, y) :=
    (hG.fderiv_right (m := 1) (by simp)).differentiableAt (by simp) |>.hasFDerivAt
  have hSr := ((ContinuousLinearMap.compL ℝ E (A × E) F).flip r).hasFDerivAt.comp b
    (hS.comp b (left y))
  have hSl := (ContinuousLinearMap.apply ℝ F (l w)).hasFDerivAt.comp y
    (hS.comp y (right b))
  have hr : fderiv ℝ (fun a => (fderiv ℝ G (a, y)).comp r) b = _ := hSr.fderiv
  have hl : fderiv ℝ (fun z => fderiv ℝ G (b, z) (l w)) y = _ := hSl.fderiv
  rw [hr, hl]
  change S (l w) (r e) = S (r e) (l w)
  exact (hG.isSymmSndFDerivAt (by simp)).eq _ _

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IE" => 𝓘(ℝ, E)
local notation "B" => frameModel E
local notation "A" => E × (E →L[ℝ] E)
local notation "IA" => 𝓘(ℝ, A)
local notation "TM" => TangentBundle IE M

private theorem smooth_chart_inverse
    {D H N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (J : ModelWithCorners ℝ D H) [J.Boundaryless] [IsManifold J ∞ N]
    (c : N) {y : D} (hy : y ∈ (extChartAt J c).target) :
    ContMDiffAt 𝓘(ℝ, D) J ∞ (extChartAt J c).symm y :=
  (contMDiffWithinAt_extChartAt_symm_target c hy).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds hy)

variable {h : IsOpen (frameSet E M)} {u : frameOpen h}
  {U : Set (frameOpen h)} {W : Set M} {Φ : frameOpen h × M → M}

private def variation (u : frameOpen h) (Φ : frameOpen h × M → M) (w : A)
    (x : M) : TangentSpace IE x :=
  -- Tangent spaces of a manifold with a vector-space model have a common
  -- underlying model. On the interpolation domain the image point is x.
  mfderiv IA IE (fun b => Φ ((extChartAt B u).symm b, x)) (extChartAt B u u) w

private theorem coordinate_family_smooth
    {g : _root_.GeoEleven.RiemannianMetricData (M := M) IE}
    (hU : IsOpen U) (hu : u ∈ U) (hW : IsOpen W) (hΦ : IsInterpolation (g := g) u U W Φ)
    {c x : M} (hx : x ∈ W) (hkx : x ∈ (extChartAt IE c).source) :
    ContDiffAt ℝ ∞ (fun q : A × E => interpolationInCharts u c Φ q.1 q.2)
      (extChartAt B u u, extChartAt IE c x) := by
  let κ := extChartAt B u
  let k := extChartAt IE c
  have hκ := smooth_chart_inverse B u (κ.map_source (mem_extChartAt_source u))
  have hk := smooth_chart_inverse IE c (k.map_source hkx)
  have hκu : κ.symm (κ u) = u := κ.left_inv (mem_extChartAt_source u)
  have hkk : k.symm (k x) = x := k.left_inv hkx
  have hfst : ContMDiffAt 𝓘(ℝ, A × E) IA ∞ (Prod.fst : A × E → A) (κ u, k x) :=
    contDiffAt_fst.contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, A × E) IE ∞ (Prod.snd : A × E → E) (κ u, k x) :=
    contDiffAt_snd.contMDiffAt
  have hpair := (hκ.comp (κ u, k x) hfst).prodMk (hk.comp (κ u, k x) hsnd)
  have hsm := (hΦ.1 (u, x) ⟨hu, hx⟩).contMDiffAt ((hU.prod hW).mem_nhds ⟨hu, hx⟩)
  have hcomp := hsm.comp_of_eq hpair (by
    change (κ.symm (κ u), k.symm (k x)) = (u, x)
    rw [hκu, hkk])
  have hchart := contMDiffAt_extChartAt' (I := IE) (n := ∞)
    (show x ∈ (chartAt E c).source by rwa [← extChartAt_source IE])
  have H := hchart.comp_of_eq hcomp (by
    change Φ (κ.symm (κ u), k.symm (k x)) = x
    rw [hκu, hkk]; exact hΦ.2.1 x hx)
  exact H.contDiffAt

private theorem variation_coordinates
    {g : _root_.GeoEleven.RiemannianMetricData (M := M) IE}
    (hU : IsOpen U) (hu : u ∈ U) (hW : IsOpen W) (hΦ : IsInterpolation (g := g) u U W Φ)
    (w : A) {c x : M} (hx : x ∈ W) (hkx : x ∈ (extChartAt IE c).source) :
    fieldInChart c (variation u Φ w) (extChartAt IE c x) =
      fderiv ℝ (fun b => interpolationInCharts u c Φ b (extChartAt IE c x)) (extChartAt B u u) w := by
  let κ := extChartAt B u
  let k := extChartAt IE c
  have hκ := smooth_chart_inverse B u (κ.map_source (mem_extChartAt_source u))
  have hκu : κ.symm (κ u) = u := κ.left_inv (mem_extChartAt_source u)
  have hkk : k.symm (k x) = x := k.left_inv hkx
  let P : A → M := fun b => Φ (κ.symm b, x)
  have hP : ContMDiffAt IA IE ∞ P (κ u) :=
    ((hΦ.1 (u, x) ⟨hu, hx⟩).contMDiffAt ((hU.prod hW).mem_nhds ⟨hu, hx⟩)).comp_of_eq
      (hκ.prodMk contMDiffAt_const) (by rw [hκu])
  have hPx : P (κ u) = x := by dsimp only [P]; rw [hκu]; exact hΦ.2.1 x hx
  have hchart := mdifferentiableAt_extChartAt (I := IE) (show x ∈ (chartAt E c).source by rwa [← extChartAt_source IE])
  have hd := mfderiv_comp_of_eq hchart (hP.mdifferentiableAt (by simp)) hPx
  rw [mfderiv_eq_fderiv] at hd
  change mfderiv IE IE k (k.symm (k x)) (variation u Φ w (k.symm (k x))) =
    fderiv ℝ (fun y => k (Φ (κ.symm y, k.symm (k x)))) (κ u) w
  rw [hkk]
  change mfderiv IE IE k x (mfderiv IA IE P (κ u) w) = fderiv ℝ (k ∘ P) (κ u) w
  have hd' := congrArg (fun L : A →L[ℝ] E => L w) hd
  change fderiv ℝ (k ∘ P) (κ u) w = mfderiv IE IE k (P (κ u)) (mfderiv IA IE P (κ u) w) at hd'
  rw [hPx] at hd'
  exact hd'.symm

private theorem variation_smooth
    {g : _root_.GeoEleven.RiemannianMetricData (M := M) IE}
    (hU : IsOpen U) (hu : u ∈ U) (hW : IsOpen W) (hΦ : IsInterpolation (g := g) u U W Φ)
    (w : A) {x : M} (hx : x ∈ W) :
    ContMDiffAt IE (IE).tangent ∞ (fun z => (⟨z, variation u Φ w z⟩ : TM)) x := by
  let κ := extChartAt B u
  let P : A × M → M := fun q => Φ (κ.symm q.1, q.2)
  have hκ := smooth_chart_inverse B u (κ.map_source (mem_extChartAt_source u))
  have hκu : κ.symm (κ u) = u := κ.left_inv (mem_extChartAt_source u)
  have hP {z : M} (hz : z ∈ W) : ContMDiffAt ((IA).prod IE) IE ∞ P (κ u, z) :=
    ((hΦ.1 (u, z) ⟨hu, hz⟩).contMDiffAt ((hU.prod hW).mem_nhds ⟨hu, hz⟩)).comp_of_eq
      ((hκ.comp (κ u, z) contMDiffAt_fst).prodMk contMDiffAt_snd) (by
        change (κ.symm (κ u), z) = (u, z); rw [hκu])
  let Z := fun z : M => (⟨(κ u, z), (w, 0)⟩ : TangentBundle ((IA).prod IE) (A × M))
  let t : TangentBundle IA A := ⟨κ u, w⟩
  have hprod : ContMDiffAt IE ((IA).tangent.prod (IE).tangent) ∞
      (fun z => (t, (⟨z, 0⟩ : TM))) x :=
    contMDiffAt_const.prodMk (Bundle.contMDiffAt_zeroSection ℝ (TangentSpace IE))
  have hZ : ContMDiffAt IE ((IA).prod IE).tangent ∞ Z x :=
    (contMDiff_equivTangentBundleProd_symm (I := IA) (I' := IE) (M := A) (M' := M)
      (n := ∞)).contMDiffAt.comp x hprod
  have hs := ((hP hx).contMDiffAt_tangentMap (X := Z x) (m := ∞) (by simp)).comp x hZ
  apply hs.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hx] with z hz
  have hin : MDifferentiableAt IA ((IA).prod IE) (fun a : A => (a, z)) (κ u) :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd := mfderiv_comp (κ u) ((hP hz).mdifferentiableAt (by simp)) hin
  rw [mfderiv_prod_left] at hd
  change (⟨z, variation u Φ w z⟩ : TM) =
    ⟨Φ (κ.symm (κ u), z), mfderiv ((IA).prod IE) IE P (κ u, z) (w, 0)⟩
  have he : Φ (κ.symm (κ u), z) = z := hκu.symm ▸ hΦ.2.1 z hz
  rw [he]
  exact congrArg (fun e : E => (⟨z, e⟩ : TM))
    (congrArg (fun L : A →L[ℝ] E => L w) hd)

private theorem local_limits
    {g : _root_.GeoEleven.RiemannianMetricData (M := M) IE}
    (hU : IsOpen U) (hu : u ∈ U) (hW : IsOpen W) (hΦ : IsInterpolation (g := g) u U W Φ)
    (f : ℕ → isometryGroupValue (I := IE) g) (v : ℕ → frameOpen h) (w : A)
    (hj : ∀ i, (v i).val = spatialJet (f i).val u.val)
    (hv : Tendsto v atTop (𝓝 u))
    (hw : Tendsto (fun i => ‖extChartAt B u (v i) - extChartAt B u u‖⁻¹ •
      (extChartAt B u (v i) - extChartAt B u u)) atTop (𝓝 w))
    {c x : M} (hx : x ∈ W) (hkx : x ∈ (extChartAt IE c).source) :
    let κ := extChartAt B u
    let k := extChartAt IE c
    let a := fun i => ‖κ (v i) - κ u‖
    let F := fun i y => k ((f i).val (k.symm y))
    Tendsto (fun i => (a i)⁻¹ • (F i (k x) - k x)) atTop
      (𝓝 (fieldInChart c (variation u Φ w) (k x))) ∧
    Tendsto (fun i => (a i)⁻¹ • (fderiv ℝ (F i) (k x) -
      ContinuousLinearMap.id ℝ E)) atTop
      (𝓝 (fderiv ℝ (fieldInChart c (variation u Φ w)) (k x))) := by
  dsimp only
  let κ := extChartAt B u
  let k := extChartAt IE c
  let G := fun b y => interpolationInCharts u c Φ b y
  let F := fun i y => k ((f i).val (k.symm y))
  let z := k x
  let b := κ u
  have hs : Tendsto (fun i => κ (v i)) atTop (𝓝 b) :=
    ((contMDiffAt_extChartAt (I := B) (n := ∞)).continuousAt).tendsto.comp hv
  have hku : κ.symm b = u := κ.left_inv (mem_extChartAt_source u)
  have hkz : k.symm z = x := k.left_inv hkx
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ k.target ∧ k.symm y ∈ W :=
    (show ∀ᶠ y in 𝓝 z, y ∈ k.target from
      (isOpen_extChartAt_target c).mem_nhds (k.map_source hkx)).and
      ((smooth_chart_inverse IE c (k.map_source hkx)).continuousAt.tendsto.eventually
        (show W ∈ 𝓝 (k.symm z) by rw [hkz]; exact hW.mem_nhds hx))
  have hGeq : ∀ᶠ i in atTop, G (κ (v i)) =ᶠ[𝓝 z] F i := by
    filter_upwards [hv.eventually (hU.mem_nhds hu),
      hv.eventually (extChartAt_source_mem_nhds (I := B) u)] with i hiU hiκ
    filter_upwards [hnear] with y hy
    change k (Φ (κ.symm (κ (v i)), k.symm y)) = k ((f i).val (k.symm y))
    rw [κ.left_inv hiκ, hΦ.2.2 (f i) (v i) (hj i) hiU _ hy.2]
  have hGid : G b =ᶠ[𝓝 z] id := by
    filter_upwards [hnear] with y hy
    change k (Φ (κ.symm b, k.symm y)) = y
    rw [hku, hΦ.2.1 _ hy.2, k.right_inv hy.1]
  have hsm : ContDiffAt ℝ ∞ (Function.uncurry G) (b, z) :=
    coordinate_family_smooth hU hu hW hΦ hx hkx
  have hd : DifferentiableAt ℝ (fun a => G a z) b :=
    (hsm.comp b (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hval := normalized_difference hs hw hd.hasFDerivAt
  have hspace : (fun y => fderiv ℝ (fun a => G a y) b w) =ᶠ[𝓝 z]
      fieldInChart c (variation u Φ w) := by
    filter_upwards [hnear] with y hy
    have hh := variation_coordinates hU hu hW hΦ w hy.2 (k.map_target hy.1)
    rwa [k.right_inv hy.1, eq_comm] at hh
  have hsd := (hsm.fderiv (g := fun _ : A => z) (m := 1) contDiffAt_const
    (by simp)).differentiableAt (by simp)
  have hderiv := normalized_difference hs hw hsd.hasFDerivAt
  have hmix : fderiv ℝ (fun a => fderiv ℝ (G a) z) b w =
      fderiv ℝ (fun y => fderiv ℝ (fun a => G a y) b w) z := mixed_derivative hsm
  rw [hmix, hspace.fderiv_eq] at hderiv
  refine ⟨?_, ?_⟩
  · rw [variation_coordinates hU hu hW hΦ w hx hkx]
    apply hval.congr'
    filter_upwards [hGeq] with i hi
    rw [hi.eq_of_nhds, hGid.eq_of_nhds]
    rfl
  · apply hderiv.congr'
    filter_upwards [hGeq] with i hi
    rw [hi.fderiv_eq, hGid.fderiv_eq, fderiv_id]

private theorem first_jet
    {g : _root_.GeoEleven.RiemannianMetricData (M := M) IE}
    (hU : IsOpen U) (hu : u ∈ U) (hW : IsOpen W) (hΦ : IsInterpolation (g := g) u U W Φ)
    (hp : u.val.1 ∈ W) (hj : ∀ v ∈ U, spatialJet (fun x => Φ (v, x)) u.val = v.val)
    (w : A) :
    let p := u.val.1
    let κ := extChartAt B u
    let k := extChartAt IE p
    let L : E →L[ℝ] E := (mfderiv IE IE k p).comp u.val.2
    fderiv ℝ (fun b => frameInChart p (κ.symm b).val) (κ u) w =
      (fieldInChart p (variation u Φ w) (k p),
        (fderiv ℝ (fieldInChart p (variation u Φ w)) (k p)).comp L) := by
  dsimp only
  let p := u.val.1
  let κ := extChartAt B u
  let k := extChartAt IE p
  let b := κ u
  let z := k p
  let G := fun a y => interpolationInCharts u p Φ a y
  let L : E →L[ℝ] E := (mfderiv IE IE k p).comp u.val.2
  have hkp : p ∈ k.source := mem_extChartAt_source p
  have hkz : k.symm z = p := k.left_inv hkp
  have hκu : κ.symm b = u := κ.left_inv (mem_extChartAt_source u)
  have hκ := smooth_chart_inverse B u (κ.map_source (mem_extChartAt_source u))
  have hP : ContMDiffAt IA IE ∞ (fun a => Φ (κ.symm a, p)) b :=
    ((hΦ.1 (u, p) ⟨hu, hp⟩).contMDiffAt ((hU.prod hW).mem_nhds ⟨hu, hp⟩)).comp_of_eq
      (hκ.prodMk contMDiffAt_const) (by rw [hκu])
  have heq : (fun a => frameInChart p (κ.symm a).val) =ᶠ[𝓝 b]
      (fun a => (G a z, (fderiv ℝ (G a) z).comp L)) := by
    have hnU : ∀ᶠ a in 𝓝 b, κ.symm a ∈ U := hκ.continuousAt.tendsto.eventually
      (show U ∈ 𝓝 (κ.symm b) by rw [hκu]; exact hU.mem_nhds hu)
    have hnK : ∀ᶠ a in 𝓝 b, Φ (κ.symm a, p) ∈ k.source := hP.continuousAt.tendsto.eventually
      (show k.source ∈ 𝓝 (Φ (κ.symm b, p)) by
        rw [show Φ (κ.symm b, p) = p by rw [hκu]; exact hΦ.2.1 p hp]
        exact extChartAt_source_mem_nhds (I := IE) p)
    filter_upwards [hnU, hnK] with a haU haK
    rw [← hj (κ.symm a) haU]
    let Q : M → M := fun x => Φ (κ.symm a, x)
    have hQ : MDifferentiableAt IE IE Q p :=
      (((hΦ.1 (κ.symm a, p) ⟨haU, hp⟩).contMDiffAt ((hU.prod hW).mem_nhds ⟨haU, hp⟩)).comp
        p (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hkQ := mdifferentiableAt_extChartAt (I := IE) (show Φ (κ.symm a, p) ∈ (chartAt E p).source by rwa [← extChartAt_source IE])
    have hkinv := (smooth_chart_inverse IE p (k.map_source hkp)).mdifferentiableAt (by simp)
    let D : M → E →L[ℝ] E := fun x => mfderiv IE IE (k ∘ Q) x
    let K : E →L[ℝ] E := mfderiv IE IE k.symm z
    have hd' : fderiv ℝ (G a) z = (D (k.symm z)).comp K := by
      have hh := mfderiv_comp z
        (show MDifferentiableAt IE IE (k ∘ Q) (k.symm z) by
          rw [hkz]; exact hkQ.comp p hQ) hkinv
      rw [mfderiv_eq_fderiv] at hh
      exact hh
    have hInv0 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := IE) hkp
    rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at hInv0
    let C : E →L[ℝ] E := mfderiv IE IE k p
    let J : E →L[ℝ] E := u.val.2
    have hInv : K.comp C = ContinuousLinearMap.id ℝ E := hInv0
    have hL : L = C.comp J := rfl
    have hDQ : D p = (mfderiv IE IE k (Q p)).comp (mfderiv IE IE Q p) :=
      mfderiv_comp p hkQ hQ
    refine Prod.ext ?_ ?_
    · change k (Q p) = k (Q (k.symm z))
      rw [hkz]
    · change (mfderiv IE IE k (Q p)).comp ((mfderiv IE IE Q p).comp u.val.2) =
        (fderiv ℝ (G a) z).comp L
      change ((mfderiv IE IE k (Q p)).comp (mfderiv IE IE Q p)).comp J =
        (fderiv ℝ (G a) z).comp L
      rw [← hDQ, hd', hkz, hL]
      ext e
      exact (congrArg (fun t : E => D p t)
        (congrArg (fun T : E →L[ℝ] E => T (J e)) hInv)).symm

  have hsm : ContDiffAt ℝ ∞ (Function.uncurry G) (b, z) :=
    coordinate_family_smooth hU hu hW hΦ hp hkp
  have hval : DifferentiableAt ℝ (fun a => G a z) b :=
    (hsm.comp b (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hder := (hsm.fderiv (g := fun _ : A => z) (m := 1) contDiffAt_const
    (by simp)).differentiableAt (by simp)
  have hcont : (fun y => fderiv ℝ (fun a => G a y) b w) =ᶠ[𝓝 z]
      fieldInChart p (variation u Φ w) := by
    have hnear := (show ∀ᶠ y in 𝓝 z, y ∈ k.target from
      (isOpen_extChartAt_target p).mem_nhds (k.map_source hkp)).and
      ((smooth_chart_inverse IE p (k.map_source hkp)).continuousAt.tendsto.eventually
        (show W ∈ 𝓝 (k.symm z) by rw [hkz]; exact hW.mem_nhds hp))
    filter_upwards [hnear] with y hy
    have hh := variation_coordinates hU hu hW hΦ w hy.2 (k.map_target hy.1)
    rwa [k.right_inv hy.1, eq_comm] at hh
  let post := (ContinuousLinearMap.compL ℝ E E E).flip L
  have hpost := post.hasFDerivAt.comp b hder.hasFDerivAt
  have hdjet : fderiv ℝ (fun a => (G a z, (fderiv ℝ (G a) z).comp L)) b = _ :=
    (hval.hasFDerivAt.prodMk hpost).fderiv
  rw [heq.fderiv_eq, hdjet]
  change (fderiv ℝ (fun a => G a z) b w,
    (fderiv ℝ (fun a => fderiv ℝ (G a) z) b w).comp L) = _
  have hmix : fderiv ℝ (fun a => fderiv ℝ (G a) z) b w =
      fderiv ℝ (fun y => fderiv ℝ (fun a => G a y) b w) z := mixed_derivative hsm
  change _ = (fieldInChart p (variation u Φ w) z,
    (fderiv ℝ (fieldInChart p (variation u Φ w)) z).comp L)
  rw [hmix, hcont.fderiv_eq]
  exact Prod.ext (variation_coordinates hU hu hW hΦ w hp hkp).symm rfl

private theorem fieldInChart_self (x : M) (V : ∀ y : M, TangentSpace IE y) :
    fieldInChart x V (extChartAt IE x x) = V x := by
  let k := extChartAt IE x
  let eval : M → E := fun y => mfderiv IE IE k y (V y)
  change eval (k.symm (k x)) = V x
  rw [k.left_inv (mem_extChartAt_source x)]
  have hd : (mfderiv IE IE k x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self
  exact congrArg (fun L : E →L[ℝ] E => L (V x)) hd

set_option maxHeartbeats 600000 in
/-- Normalized secants of the frame orbit give a single smooth field. -/
theorem secantField : secantFieldType := by
  classical
  intro E M _ _ _ _ _ _ _ _ _ g h u f v w hj hv
  dsimp only
  intro _ hw
  have ex := fun x => GeoEleven.FrameInterpolation.localInterpolation g h u x
  choose U W Φ hU hu hW hx hΦ hjet using ex
  let V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x := fun x => variation u (Φ x) w x
  have agree {U' : Set (frameOpen h)} {W' : Set M} {Ψ : frameOpen h × M → M}
      (hU' : IsOpen U') (hu' : u ∈ U') (hW' : IsOpen W')
      (hΨ : IsInterpolation (g := g) u U' W' Ψ) {x : M} (hx' : x ∈ W') :
      V x = variation u Ψ w x := by
    have hsrc := mem_extChartAt_source (I := 𝓘(ℝ, E)) x
    have h₁ := (local_limits (hU x) (hu x) (hW x) (hΦ x) f v w hj hv hw (hx x) hsrc).1
    have h₂ := (local_limits hU' hu' hW' hΨ f v w hj hv hw hx' hsrc).1
    have he := tendsto_nhds_unique h₁ h₂
    simp only [fieldInChart_self] at he
    exact congrArg (tangentSpaceCastModel 𝓘(ℝ, E) x).symm he
  have nearField {U' : Set (frameOpen h)} {W' : Set M} {Ψ : frameOpen h × M → M}
      (hU' : IsOpen U') (hu' : u ∈ U') (hW' : IsOpen W')
      (hΨ : IsInterpolation (g := g) u U' W' Ψ) {c x : M}
      (hx' : x ∈ W') (hkx : x ∈ (extChartAt 𝓘(ℝ, E) c).source) :
      fieldInChart c V =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) c x)]
        fieldInChart c (variation u Ψ w) := by
    let k := extChartAt 𝓘(ℝ, E) c
    have hh := (smooth_chart_inverse 𝓘(ℝ, E) c (k.map_source hkx)).continuousAt.tendsto
    filter_upwards [hh.eventually (show W' ∈ 𝓝 (k.symm (k x)) by
      rw [k.left_inv hkx]; exact hW'.mem_nhds hx')] with y hy
    exact congrArg (fun T : TangentSpace 𝓘(ℝ, E) (k.symm y) =>
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) k (k.symm y) T : E)) (agree hU' hu' hW' hΨ hy)
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro x
    apply (variation_smooth (hU x) (hu x) (hW x) (hΦ x) w (hx x)).congr_of_eventuallyEq
    filter_upwards [(hW x).mem_nhds (hx x)] with y hy
    exact congrArg (fun e => (⟨y, e⟩ : TangentBundle 𝓘(ℝ, E) M))
      (agree (hU x) (hu x) (hW x) (hΦ x) hy)
  · intro c x hkx
    have hh := nearField (hU x) (hu x) (hW x) (hΦ x) (hx x) hkx
    rw [hh.eq_of_nhds, hh.fderiv_eq]
    exact local_limits (hU x) (hu x) (hW x) (hΦ x) f v w hj hv hw (hx x) hkx
  · intro U' W' Ψ hU' hu' hW' hΨ c x hx' hkx
    rw [(nearField hU' hu' hW' hΨ hx' hkx).eq_of_nhds]
    exact variation_coordinates hU' hu' hW' hΨ w hx' hkx
  · let p := u.val.1
    have hh := nearField (hU p) (hu p) (hW p) (hΦ p) (hx p)
      (mem_extChartAt_source (I := 𝓘(ℝ, E)) p)
    rw [hh.eq_of_nhds, hh.fderiv_eq]
    exact first_jet (hU p) (hu p) (hW p) (hΦ p) (hx p) (hjet p rfl) w

end
end GeoEleven.FrameSecantField
