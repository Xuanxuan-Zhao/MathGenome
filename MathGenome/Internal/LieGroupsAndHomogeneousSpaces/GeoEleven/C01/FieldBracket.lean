import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Fields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.FieldBracket

open Set Filter VectorField
open scoped ContDiff Manifold Topology

namespace GeoEleven

set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "𝓘E" => 𝓘(ℝ, E)
local notation "B" => fieldBracketWithin 𝓘E

theorem smoothFieldOn_bracket [FiniteDimensional ℝ E] :
  ∀ {s : Set M}, IsOpen s →
    ∀ {X Y : (x : M) → TangentSpace 𝓘E x},
      SmoothFieldOn 𝓘E X s → SmoothFieldOn 𝓘E Y s →
      SmoothFieldOn 𝓘E (B X Y s) s := by
  intro s hs X Y hX hY
  let : IsManifold 𝓘E (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold 𝓘E (∞ + 1) M := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ from rfl]
    infer_instance
  exact ContMDiffOn.mlieBracketWithin_vectorField (n := ⊤) (m := ⊤)
    hX hY (hs.uniqueMDiffOn) (by simp)

theorem fieldBracketWithin_chart :
  ∀ {s : Set M}, IsOpen s → ∀ {x : M}, x ∈ s →
    ∀ (X Y : (y : M) → TangentSpace 𝓘E y),
      let c := extChartAt 𝓘E x
      let Xc : E → E := VectorField.mpullback 𝓘E 𝓘E c.symm X
      let Yc : E → E := VectorField.mpullback 𝓘E 𝓘E c.symm Y
      mfderiv 𝓘E 𝓘E c x (B X Y s x) =
        fderiv ℝ Yc (c x) (Xc (c x)) - fderiv ℝ Xc (c x) (Yc (c x)) := by
  intro s hs x hx X Y
  dsimp only
  change mfderiv 𝓘E 𝓘E (extChartAt 𝓘E x) x (mlieBracketWithin 𝓘E X Y s x) = _
  rw [mlieBracketWithin_of_isOpen hs hx, ← mlieBracketWithin_univ, mlieBracketWithin_apply,
    mfderiv_extChartAt_self]
  simp only [ContinuousLinearMap.inverse_id, preimage_univ,
    modelWithCornersSelf_coe, range_id, inter_univ, mpullbackWithin_univ, lieBracketWithin_univ]
  rfl

omit [IsManifold 𝓘E ∞ M] in
theorem fieldBracketWithin_swap :
  ∀ (X Y : (x : M) → TangentSpace 𝓘E x) (s : Set M), B X Y s = -B Y X s := by
  intro X Y s
  exact mlieBracketWithin_swap

omit [IsManifold 𝓘E ∞ M] in
theorem fieldBracketWithin_self :
  ∀ (X : (x : M) → TangentSpace 𝓘E x) (s : Set M), B X X s = 0 := by
  intro X s
  funext x
  change mlieBracketWithin 𝓘E X X s x = 0
  rw [mlieBracketWithin_apply]
  simp only [lieBracketWithin, sub_self, map_zero]

theorem fieldBracketWithin_add_left [FiniteDimensional ℝ E] :
  ∀ {s : Set M}, IsOpen s →
    ∀ {X Y : (x : M) → TangentSpace 𝓘E x},
      SmoothFieldOn 𝓘E X s → SmoothFieldOn 𝓘E Y s →
      ∀ (Z : (x : M) → TangentSpace 𝓘E x), ∀ x ∈ s,
        B (X + Y) Z s x = B X Z s x + B Y Z s x := by
  intro s hs X Y hX hY Z x hx
  exact mlieBracketWithin_add_left ((hX x hx).mdifferentiableWithinAt (by simp))
    ((hY x hx).mdifferentiableWithinAt (by simp)) (hs.uniqueMDiffOn x hx)

theorem fieldBracketWithin_add_right [FiniteDimensional ℝ E] :
  ∀ {s : Set M}, IsOpen s →
    ∀ {Y Z : (x : M) → TangentSpace 𝓘E x},
      SmoothFieldOn 𝓘E Y s → SmoothFieldOn 𝓘E Z s →
      ∀ (X : (x : M) → TangentSpace 𝓘E x), ∀ x ∈ s,
        B X (Y + Z) s x = B X Y s x + B X Z s x := by
  intro s hs Y Z hY hZ X x hx
  exact mlieBracketWithin_add_right ((hY x hx).mdifferentiableWithinAt (by simp))
    ((hZ x hx).mdifferentiableWithinAt (by simp)) (hs.uniqueMDiffOn x hx)

theorem fieldBracketWithin_const_smul_left [FiniteDimensional ℝ E] :
  ∀ {s : Set M}, IsOpen s →
    ∀ {X : (x : M) → TangentSpace 𝓘E x}, SmoothFieldOn 𝓘E X s →
      ∀ (a : ℝ) (Y : (x : M) → TangentSpace 𝓘E x), ∀ x ∈ s,
        B (a • X) Y s x = a • B X Y s x := by
  intro s hs X hX a Y x hx
  exact mlieBracketWithin_const_smul_left ((hX x hx).mdifferentiableWithinAt (by simp))
    (hs.uniqueMDiffOn x hx)

theorem fieldBracketWithin_const_smul_right [FiniteDimensional ℝ E] :
  ∀ {s : Set M}, IsOpen s →
    ∀ {Y : (x : M) → TangentSpace 𝓘E x}, SmoothFieldOn 𝓘E Y s →
      ∀ (a : ℝ) (X : (x : M) → TangentSpace 𝓘E x), ∀ x ∈ s,
        B X (a • Y) s x = a • B X Y s x := by
  intro s hs Y hY a X x hx
  exact mlieBracketWithin_const_smul_right ((hY x hx).mdifferentiableWithinAt (by simp))
    (hs.uniqueMDiffOn x hx)

theorem fieldBracketWithin_jacobi [FiniteDimensional ℝ E] :
  ∀ {s : Set M}, IsOpen s →
    ∀ {X Y Z : (x : M) → TangentSpace 𝓘E x},
      SmoothFieldOn 𝓘E X s → SmoothFieldOn 𝓘E Y s →
      SmoothFieldOn 𝓘E Z s → ∀ x ∈ s,
        B X (B Y Z s) s x = B (B X Y s) Z s x + B Y (B X Z s) s x := by
  intro s hs X Y Z hX hY hZ x hx
  let : IsManifold 𝓘E (minSmoothness ℝ 3) M :=
    IsManifold.of_le (n := ∞) (by simp)
  exact leibniz_identity_mlieBracketWithin_apply (hs.uniqueMDiffOn)
    (subset_closure (by rwa [hs.interior_eq])) hx ((hX x hx).of_le (by simp))
    ((hY x hx).of_le (by simp)) ((hZ x hx).of_le (by simp))

theorem fieldBracketWithin_smul_right [FiniteDimensional ℝ E] :
  ∀ {s : Set M}, IsOpen s →
    ∀ {a : M → ℝ}, ContMDiffOn 𝓘E 𝓘(ℝ, ℝ) ∞ a s →
      ∀ {Y : (x : M) → TangentSpace 𝓘E x}, SmoothFieldOn 𝓘E Y s →
        ∀ (X : (x : M) → TangentSpace 𝓘E x), ∀ x ∈ s,
          B X (a • Y) s x = (show ℝ from mfderiv 𝓘E 𝓘(ℝ, ℝ) a x (X x)) • Y x + a x • B X Y s x := by
  intro s hs a ha Y hY X x hx
  have hu : UniqueMDiffWithinAt 𝓘E s x := hs.uniqueMDiffOn x hx
  have hd := (ha x hx).mdifferentiableWithinAt (by simp)
  have hda := hd.mdifferentiableAt (hs.mem_nhds hx)
  have h := mlieBracketWithin_smul_right (V := X) hd
    ((hY x hx).mdifferentiableWithinAt (by simp)) hu
  rw [mvfderivWithin, mfderivWithin_eq_mfderiv hu hda] at h
  exact h

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

local notation "𝓘F" => 𝓘(ℝ, F)

private theorem fderiv_lieBracket_of_related {f : E → F} {x : E}
    {X Y : E → E} {U V : F → F} (hf : ContDiffAt ℝ 2 f x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hU : DifferentiableAt ℝ U (f x)) (hV : DifferentiableAt ℝ V (f x))
    (hXU : (fun z ↦ fderiv ℝ f z (X z)) =ᶠ[𝓝 x] U ∘ f)
    (hYV : (fun z ↦ fderiv ℝ f z (Y z)) =ᶠ[𝓝 x] V ∘ f) :
    fderiv ℝ f x (lieBracket ℝ X Y x) = lieBracket ℝ U V (f x) := by
  have hd := hf.differentiableAt (by decide : (2 : ℕ∞ω) ≠ 0)
  rw [fderiv_apply_lieBracket hf (by simp) hY hX, hXU.fderiv_eq, hYV.fderiv_eq,
    fderiv_comp x hV hd, fderiv_comp x hU hd]
  change fderiv ℝ V (f x) (fderiv ℝ f x (X x)) -
    fderiv ℝ U (f x) (fderiv ℝ f x (Y x)) = _
  rw [hXU.eq_of_nhds, hYV.eq_of_nhds]
  rfl

private theorem contMDiffAt_inverseChart {x : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘E x).target) :
    ContMDiffAt 𝓘E 𝓘E ∞ (extChartAt 𝓘E x).symm z := by
  rw [← contMDiffWithinAt_univ]
  have h := contMDiffWithinAt_extChartAt_symm_range (I := 𝓘E) (n := ∞) x hz
  simpa using h

private theorem chartField_apply {x : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘E x).target) (X : (y : M) → TangentSpace 𝓘E y) :
    mpullback 𝓘E 𝓘E (extChartAt 𝓘E x).symm X z =
      mfderiv 𝓘E 𝓘E (extChartAt 𝓘E x) ((extChartAt 𝓘E x).symm z) (X ((extChartAt 𝓘E x).symm z)) := by
  have hi : (mfderiv 𝓘E 𝓘E (extChartAt 𝓘E x).symm z).IsInvertible := by
    simpa using isInvertible_mfderivWithin_extChartAt_symm hz
  have hc : (mfderiv 𝓘E 𝓘E (extChartAt 𝓘E x).symm z).comp
      (mfderiv 𝓘E 𝓘E (extChartAt 𝓘E x) ((extChartAt 𝓘E x).symm z)) = ContinuousLinearMap.id ℝ _ := by
    simpa using mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz
  rw [mpullback_apply]
  apply hi.inverse_apply_eq.mpr
  exact (congrArg (fun A : TangentSpace 𝓘E ((extChartAt 𝓘E x).symm z) →L[ℝ]
    TangentSpace 𝓘E ((extChartAt 𝓘E x).symm z) ↦ A (X ((extChartAt 𝓘E x).symm z))) hc).symm

theorem fieldBracketWithin_in_chart [FiniteDimensional ℝ E] :
  ∀ {s : Set M}, IsOpen s → ∀ {X Y : (x : M) → TangentSpace 𝓘E x},
    SmoothFieldOn 𝓘E X s → SmoothFieldOn 𝓘E Y s →
    ∀ {p x : M}, x ∈ s → x ∈ (extChartAt 𝓘E p).source →
      let c := extChartAt 𝓘E p
      let Xc : E → E := VectorField.mpullback 𝓘E 𝓘E c.symm X
      let Yc : E → E := VectorField.mpullback 𝓘E 𝓘E c.symm Y
      mfderiv 𝓘E 𝓘E c x (B X Y s x) =
        fderiv ℝ Yc (c x) (Xc (c x)) - fderiv ℝ Xc (c x) (Yc (c x)) := by
  intro s hs X Y hX hY p x hx hp
  let c := extChartAt 𝓘E p
  have hz : c x ∈ c.target := c.map_source hp
  have hcx : c.symm (c x) = x := c.left_inv hp
  have hX' : MDifferentiableAt 𝓘E (𝓘E).tangent
      (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘E M)) (c.symm (c x)) := by
    rw [hcx]
    exact (hX x hx).mdifferentiableWithinAt (by simp)
      |>.mdifferentiableAt (hs.mem_nhds hx)
  have hY' : MDifferentiableAt 𝓘E (𝓘E).tangent
      (fun y ↦ (⟨y, Y y⟩ : TangentBundle 𝓘E M)) (c.symm (c x)) := by
    rw [hcx]
    exact (hY x hx).mdifferentiableWithinAt (by simp)
      |>.mdifferentiableAt (hs.mem_nhds hx)
  let : IsManifold 𝓘E (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hr := mpullback_mlieBracket (n := ∞) hX' hY' (contMDiffAt_inverseChart hz) (by simp)
  rw [chartField_apply hz, hcx] at hr
  have he (A C : E → E) : mlieBracket 𝓘E A C = lieBracket ℝ A C := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  rw [he] at hr
  change mfderiv 𝓘E 𝓘E c x (mlieBracketWithin 𝓘E X Y s x) = _
  rw [mlieBracketWithin_of_isOpen hs hx]
  exact hr

private theorem differentiableAt_chartField [FiniteDimensional ℝ E] {x : M}
    {X : (y : M) → TangentSpace 𝓘E y}
    (hX : ContMDiffAt 𝓘E (𝓘E).tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘E M)) x) :
    DifferentiableAt ℝ (mpullback 𝓘E 𝓘E (extChartAt 𝓘E x).symm X : E → E) (extChartAt 𝓘E x x) := by
  have hx : extChartAt 𝓘E x x ∈ (extChartAt 𝓘E x).target := mem_extChartAt_target x
  have hi : (mfderiv 𝓘E 𝓘E (extChartAt 𝓘E x).symm (extChartAt 𝓘E x x)).IsInvertible := by
    simpa using isInvertible_mfderivWithin_extChartAt_symm hx
  have hX' : ContMDiffAt 𝓘E (𝓘E).tangent ∞
      (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘E M)) ((extChartAt 𝓘E x).symm (extChartAt 𝓘E x x)) := by
    simpa only [extChartAt_to_inv] using hX
  have h := hX'.mpullback_vectorField_preimage
    (contMDiffAt_inverseChart hx) hi (show ∞ + 1 ≤ ∞ by simp)
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp h).differentiableAt (by simp)

private theorem chartField_related {f : M → N} {s : Set M} {x : M}
    (hs : IsOpen s) (hx : x ∈ s) (hf : ContMDiffOn 𝓘E 𝓘F ∞ f s)
    {X : (y : M) → TangentSpace 𝓘E y} {U : (y : N) → TangentSpace 𝓘F y}
    (hXU : ∀ y ∈ s, mfderiv 𝓘E 𝓘F f y (X y) = U (f y)) :
    let c := extChartAt 𝓘E x
    let d := extChartAt 𝓘F (f x)
    let g := writtenInExtChartAt 𝓘E 𝓘F x f
    (fun z ↦ fderiv ℝ g z (mpullback 𝓘E 𝓘E c.symm X z)) =ᶠ[𝓝 (c x)]
      (mpullback 𝓘F 𝓘F d.symm U) ∘ g := by
  intro c d g
  have hc : c x ∈ c.target := mem_extChartAt_target x
  have hcx : c.symm (c x) = x := extChartAt_to_inv x
  have hci := (contMDiffAt_inverseChart hc).continuousAt
  have hnear : ∀ᶠ z in 𝓝 (c x), c.symm z ∈ s := by
    apply hci
    rw [hcx]
    exact hs.mem_nhds hx
  have hcont : ContinuousAt (f ∘ c.symm) (c x) := by
    apply ContinuousAt.comp _ hci
    rw [hcx]
    exact (hf x hx).continuousWithinAt.continuousAt (hs.mem_nhds hx)
  have hsource : ∀ᶠ z in 𝓝 (c x), f (c.symm z) ∈ d.source := by
    apply hcont
    change d.source ∈ 𝓝 (f (c.symm (c x)))
    rw [hcx]
    exact extChartAt_source_mem_nhds (I := 𝓘F) (f x)
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds hc, hsource, hnear] with z hz hzy hzs
  have hcd : MDifferentiableAt 𝓘E 𝓘E c.symm z :=
    (contMDiffAt_inverseChart hz).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt 𝓘E 𝓘F f (c.symm z) :=
    ((hf _ hzs).contMDiffAt (hs.mem_nhds hzs)).mdifferentiableAt (by simp)
  have hdd : MDifferentiableAt 𝓘F 𝓘F d (f (c.symm z)) :=
    (contMDiffAt_extChartAt' (I := 𝓘F) (x := f x) (n := ∞)
      (by simpa only [d, extChartAt_source] using hzy)).mdifferentiableAt (by simp)
  have hg : g z = d (f (c.symm z)) := rfl
  have hdz : d.symm (g z) = f (c.symm z) := d.left_inv hzy
  have hcomp : (mfderiv 𝓘E 𝓘E c.symm z).comp (mfderiv 𝓘E 𝓘E c (c.symm z)) =
      ContinuousLinearMap.id ℝ _ := by
    simpa [c] using mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz
  have hvec : mfderiv 𝓘E 𝓘E c.symm z (mfderiv 𝓘E 𝓘E c (c.symm z) (X (c.symm z))) =
      X (c.symm z) := congrArg (fun A : TangentSpace 𝓘E (c.symm z) →L[ℝ]
        TangentSpace 𝓘E (c.symm z) ↦ A (X (c.symm z))) hcomp
  change fderiv ℝ g z (mpullback 𝓘E 𝓘E c.symm X z) = mpullback 𝓘F 𝓘F d.symm U (g z)
  rw [chartField_apply hz, chartField_apply (show g z ∈ d.target from hg.symm ▸ d.map_source hzy)]
  have he (v : TangentSpace 𝓘E z) : (mfderiv 𝓘E 𝓘F g z v : F) = fderiv ℝ g z v := by
    rw [mfderiv_eq_fderiv]
    rfl
  refine (he (mfderiv 𝓘E 𝓘E c (c.symm z) (X (c.symm z)))).symm.trans ?_
  change mfderiv 𝓘E 𝓘F (d ∘ (f ∘ c.symm)) z (mfderiv 𝓘E 𝓘E c (c.symm z) (X (c.symm z))) = _
  rw [mfderiv_comp_apply z hdd (hfd.comp z hcd), mfderiv_comp_apply z hfd hcd,
    hvec, hdz]
  exact congrArg (mfderiv 𝓘F 𝓘F d (f (c.symm z))) (hXU (c.symm z) hzs)

omit [IsManifold 𝓘E ∞ M] [IsManifold 𝓘F ∞ N] in
private theorem mfderiv_eq_fderiv_in_charts {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘E 𝓘F f x) (v : TangentSpace 𝓘E x) :
    (mfderiv 𝓘E 𝓘F f x v : F) =
      fderiv ℝ (writtenInExtChartAt 𝓘E 𝓘F x f) (extChartAt 𝓘E x x) v := by
  simp [mfderiv, hf]
  rfl

/-- Smooth maps preserve the relatedness of local smooth fields under bracketing. -/
theorem fieldsRelatedOn_bracket [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
  ∀ {s : Set M} {t : Set N}, IsOpen s → IsOpen t →
    ∀ {f : M → N}, MapsTo f s t → ContMDiffOn 𝓘E 𝓘F ∞ f s →
      ∀ {X Y : (x : M) → TangentSpace 𝓘E x} {U V : (y : N) → TangentSpace 𝓘F y},
        SmoothFieldOn 𝓘E X s → SmoothFieldOn 𝓘E Y s →
        SmoothFieldOn 𝓘F U t → SmoothFieldOn 𝓘F V t →
        (∀ x ∈ s, mfderiv 𝓘E 𝓘F f x (X x) = U (f x)) →
        (∀ x ∈ s, mfderiv 𝓘E 𝓘F f x (Y x) = V (f x)) →
        ∀ x ∈ s, mfderiv 𝓘E 𝓘F f x (B X Y s x) = fieldBracketWithin 𝓘F U V t (f x) := by
  intro s t hs ht f hst hf X Y U V hX hY hU hV hXU hYV x hx
  have hfx := hst hx
  have hfAt := (hf x hx).contMDiffAt (hs.mem_nhds hx)
  let c := extChartAt 𝓘E x
  let d := extChartAt 𝓘F (f x)
  let g := writtenInExtChartAt 𝓘E 𝓘F x f
  have hg : g (c x) = d (f x) := writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hg2 : ContDiffAt ℝ 2 g (c x) := by
    apply contMDiffAt_iff_contDiffAt.mp
    have hci := contMDiffAt_inverseChart (mem_extChartAt_target (I := 𝓘E) x)
    have hdi : ContMDiffAt 𝓘F 𝓘F ∞ d (f x) := contMDiffAt_extChartAt
    have hp : f (c.symm (c x)) = f x := congrArg f (extChartAt_to_inv x)
    have hfi : ContMDiffAt 𝓘E 𝓘F ∞ f (c.symm (c x)) := by
      simpa only [c, extChartAt_to_inv] using hfAt
    rw [← hp] at hdi
    have hw : ContMDiffAt 𝓘E 𝓘F ∞ g (c x) :=
      hdi.comp (c x) (hfi.comp (c x) hci)
    exact hw.of_le (by simp)
  have hu := differentiableAt_chartField ((hU (f x) hfx).contMDiffAt (ht.mem_nhds hfx))
  have hv := differentiableAt_chartField ((hV (f x) hfx).contMDiffAt (ht.mem_nhds hfx))
  change DifferentiableAt ℝ (mpullback 𝓘F 𝓘F d.symm U : F → F) (d (f x)) at hu
  change DifferentiableAt ℝ (mpullback 𝓘F 𝓘F d.symm V : F → F) (d (f x)) at hv
  rw [← hg] at hu hv
  have hr := fderiv_lieBracket_of_related hg2
    (differentiableAt_chartField ((hX x hx).contMDiffAt (hs.mem_nhds hx)))
    (differentiableAt_chartField ((hY x hx).contMDiffAt (hs.mem_nhds hx))) hu hv
    (chartField_related hs hx hf hXU) (chartField_related hs hx hf hYV)
  rw [hg] at hr
  have hsrc := fieldBracketWithin_chart (E := E) (M := M) hs hx X Y
  have htgt := fieldBracketWithin_chart (E := F) (M := N) ht hfx U V
  simp only [mfderiv_extChartAt_self] at hsrc htgt
  change mlieBracketWithin 𝓘E X Y s x = lieBracket ℝ (mpullback 𝓘E 𝓘E c.symm X)
    (mpullback 𝓘E 𝓘E c.symm Y) (c x) at hsrc
  change mlieBracketWithin 𝓘F U V t (f x) = lieBracket ℝ (mpullback 𝓘F 𝓘F d.symm U)
    (mpullback 𝓘F 𝓘F d.symm V) (d (f x)) at htgt
  change mfderiv 𝓘E 𝓘F f x (mlieBracketWithin 𝓘E X Y s x) = mlieBracketWithin 𝓘F U V t (f x)
  rw [mfderiv_eq_fderiv_in_charts (hfAt.mdifferentiableAt (by simp)), hsrc, htgt]
  exact hr

/-- Relatedness of global smooth fields is preserved by the bracket for any smooth map. -/
theorem fieldsRelated_bracket [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : M → N} (hf : ContMDiff 𝓘E 𝓘F ∞ f)
    {X Y : (x : M) → TangentSpace 𝓘E x} {U V : (y : N) → TangentSpace 𝓘F y}
    (hX : SmoothField 𝓘E X) (hY : SmoothField 𝓘E Y)
    (hU : SmoothField 𝓘F U) (hV : SmoothField 𝓘F V)
    (hXU : FieldsRelated 𝓘E 𝓘F f X U) (hYV : FieldsRelated 𝓘E 𝓘F f Y V) :
    FieldsRelated 𝓘E 𝓘F f (fieldBracket 𝓘E X Y) (fieldBracket 𝓘F U V) := by
  intro x
  have hX' : SmoothFieldOn 𝓘E X univ := ContMDiff.contMDiffOn hX
  have hY' : SmoothFieldOn 𝓘E Y univ := ContMDiff.contMDiffOn hY
  have hU' : SmoothFieldOn 𝓘F U univ := ContMDiff.contMDiffOn hU
  have hV' : SmoothFieldOn 𝓘F V univ := ContMDiff.contMDiffOn hV
  exact fieldsRelatedOn_bracket (E := E) (M := M) (F := F) (N := N)
    isOpen_univ isOpen_univ (mapsTo_univ _ _) hf.contMDiffOn hX' hY' hU' hV'
    (fun y _ ↦ hXU y) (fun y _ ↦ hYV y) x (mem_univ x)

end GeoEleven
