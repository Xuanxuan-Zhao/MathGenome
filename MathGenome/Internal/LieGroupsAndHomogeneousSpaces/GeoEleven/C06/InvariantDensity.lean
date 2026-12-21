import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarModular
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantDensity
import Batteries.Tactic.OpenPrivate

open Function Set MeasureTheory Module
open scoped ContDiff Manifold Topology

open private chartMap chartMap_det contDiff_det_clm from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityChange
open private coordinateAbsDet_same coordinateAbsDet_eq_zero_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityDefs

namespace GeoEleven.InvariantDensity

open Specs.GeoEleven.InvariantDensity Specs.GeoEleven.DensityDefs
open Specs.D11.Ch21.ModularFunction (modularFunction_value)

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

section Pullback

variable {V W Z : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module ℝ V] [Module ℝ W] [Module ℝ Z]

private theorem pullback_trans (a : V ≃ₗ[ℝ] W) (b : W ≃ₗ[ℝ] Z) (d : DensityValue Z) :
    pullbackValue (a.trans b) d = pullbackValue a (pullbackValue b d) := by
  apply Subtype.ext
  funext ι inst c
  change d.val (c.map (a.trans b)) = d.val ((c.map a).map b)
  congr 1

private theorem pullback_refl (d : DensityValue V) :
    pullbackValue (LinearEquiv.refl ℝ V) d = d := by
  apply Subtype.ext
  funext ι inst b
  change d.val (b.map (LinearEquiv.refl ℝ V)) = d.val b
  congr 1

private theorem positive_pullback (e : V ≃ₗ[ℝ] W) (u : DensityValue W) :
    IsPositiveValue (pullbackValue e u) ↔ IsPositiveValue u := by
  constructor
  · intro h ι inst b
    have he : (b.map e.symm).map e = b := by
      ext i
      simp
    have hb : 0 < u.val ((b.map e.symm).map e) := h (b.map e.symm)
    rwa [he] at hb
  · intro h ι inst b
    exact h (b.map e)

private theorem density_map_eq_det [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] V) (u : DensityValue V) {ι : Type} [Fintype ι] (b : Basis ι ℝ V) :
    u.val (b.map e) = |e.toLinearMap.det| * u.val b := by
  classical
  rw [u.property.change b (b.map e), coordinateAbsDet_same, ← LinearMap.det_toMatrix b]
  congr 2

private theorem fixed_iff_det [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] V) (u : DensityValue V) (hu : IsPositiveValue u) :
    pullbackValue e u = u ↔ |e.toLinearMap.det| = 1 := by
  constructor
  · intro h
    let b := finBasis ℝ V
    have he := congrArg (fun w : DensityValue V => w.val b) h
    change u.val (b.map e) = u.val b at he
    rw [density_map_eq_det] at he
    exact (mul_left_inj' (hu b).ne').mp (he.trans (one_mul _).symm)
  · intro h
    apply Subtype.ext
    funext ι inst b
    change u.val (b.map e) = u.val b
    rw [density_map_eq_det, h, one_mul]

private theorem exists_positive_value [FiniteDimensional ℝ V] :
    ∃ u : DensityValue V, IsPositiveValue u := by
  let b := finBasis ℝ V
  let u : DensityValue V := ⟨fromBasisValues b 1, Density.fromBasis_isDensity b 1⟩
  refine ⟨u, ?_⟩
  intro ι inst c
  have hb : u.val b = 1 := Density.fromBasis_apply_self b 1
  rw [Density.change u b c (frameEquiv c b), hb, mul_one]
  let d := b.reindex (frameEquiv c b).symm
  have hd := coordinateAbsDet_reindex c b LinearMap.id (frameEquiv c b)
    (Equiv.refl ι) (frameEquiv c b).symm (Equiv.refl ι)
  rw [← hd, Basis.reindex_refl]
  have hn := (not_congr (coordinateAbsDet_eq_zero_iff c d (LinearMap.id (R := ℝ)
    (M := V)))).mpr (not_not_intro Function.injective_id)
  rw [coordinateAbsDet_same] at hn ⊢
  exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)

end Pullback

section Evaluation

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (H : Subgroup G)
  [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
  [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

local notation "Q" => G ⧸ H
local notation "GI" => 𝓘(ℝ, E)
local notation "QI" => 𝓘(ℝ, F)
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "o" => π 1

variable (hs : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G (G ⧸ H))

include hs

private theorem action_smooth (g : G) : ContMDiff QI QI ∞ (fun x : Q => g • x) :=
  (actionDiffeomorph H hs g).contMDiff

private theorem actionDifferential_apply (g : G) (x : Q) (v : TangentSpace QI x) :
    actionDifferential H hs g x v = mfderiv QI QI (fun y : Q => g • y) x v := rfl

private theorem actionDifferential_comp (a g : G) (x : Q) :
    (actionDifferential H hs g x).trans (actionDifferential H hs a (g • x)) =
      actionDifferential H hs (a * g) x := by
  ext v
  simp only [LinearEquiv.trans_apply, actionDifferential_apply]
  have hh := mfderiv_comp x
    ((action_smooth H hs a).mdifferentiableAt (by simp) (x := g • x))
    ((action_smooth H hs g).mdifferentiableAt (by simp) (x := x))
  rw [show (fun y : Q => a • y) ∘ (fun y : Q => g • y) = fun y => (a * g) • y
    from funext fun y => (mul_smul a g y).symm] at hh
  exact (DFunLike.congr_fun hh v).symm

private theorem actionDifferential_one (x : Q) :
    (actionDifferential H hs 1 x : TangentSpace QI x ≃ₗ[ℝ] TangentSpace QI x) = LinearEquiv.refl ℝ _ := by
  ext v
  rw [actionDifferential_apply, show (fun y : Q => (1 : G) • y) = id
    from funext (one_smul G), mfderiv_id]
  rfl

omit hs in
private theorem smul_mk (a g : G) : a • π g = π (a * g) := rfl

private noncomputable def translateValue (u : DensityValue (TangentSpace QI o)) (g : G) :
    DensityValue (TangentSpace QI (π g)) :=
  pullbackValue (actionDifferential H hs g⁻¹ (π g)) u

private theorem translateValue_at_base (u : DensityValue (TangentSpace QI o)) :
    translateValue H hs u 1 = u := by
  unfold translateValue
  erw [inv_one, actionDifferential_one, pullback_refl]

private theorem translateValue_eq (u : DensityValue (TangentSpace QI o))
    (hu : ∀ h : H, pullbackValue (actionDifferential H hs (h : G) o) u = u)
    (g k : G) (hgk : π g = π k) :
    (translateValue H hs u g : DensityValue F) = translateValue H hs u k := by
  let h : H := ⟨g⁻¹ * k, QuotientGroup.eq.mp hgk⟩
  have hk : k = g * (h : G) := by simp [h]
  have hc : (actionDifferential H hs g⁻¹ (π k)).trans
      (actionDifferential H hs (↑(h⁻¹) : G) o) = actionDifferential H hs k⁻¹ (π k) := by
    have ho : g⁻¹ • π k = o := by rw [← hgk, smul_mk H, inv_mul_cancel]
    have hmul : (↑(h⁻¹) : G) * g⁻¹ = k⁻¹ := by
      rw [Subgroup.coe_inv, ← mul_inv_rev, ← hk]
    erw [← ho, actionDifferential_comp, hmul]
  change pullbackValue (actionDifferential H hs g⁻¹ (π g)) u = pullbackValue (actionDifferential H hs k⁻¹ (π k)) u
  erw [hgk, ← hc, pullback_trans]
  exact congrArg (fun d : DensityValue (TangentSpace QI o) =>
    pullbackValue (actionDifferential H hs g⁻¹ (π k)) d) (hu h⁻¹).symm

private noncomputable def extend (u : DensityValue (TangentSpace QI o)) :
    DensityFieldValue (M := Q) QI :=
  fun x => translateValue H hs u (QuotientGroup.mk_surjective x).choose

private theorem extend_mk (u : DensityValue (TangentSpace QI o))
    (hu : ∀ h : H, pullbackValue (actionDifferential H hs (h : G) o) u = u) (g : G) :
    extend H hs u (π g) = translateValue H hs u g :=
  translateValue_eq H hs u hu _ _ (QuotientGroup.mk_surjective (π g)).choose_spec

private theorem extend_invariant (u : DensityValue (TangentSpace QI o))
    (hu : ∀ h : H, pullbackValue (actionDifferential H hs (h : G) o) u = u) :
    IsInvariant H hs (extend H hs u) := by
  intro a x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [smul_mk H, extend_mk H hs u hu, extend_mk H hs u hu]
  unfold translateValue
  erw [← pullback_trans]
  congr 1
  erw [← smul_mk H, actionDifferential_comp]
  have hmul : (a * g)⁻¹ * a = g⁻¹ := by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  ext v
  simp only [actionDifferential_apply]
  exact congrArg (fun k : G => (mfderiv QI QI (fun y : Q => k • y) (π g) v : F)) hmul

private theorem invariant_eq_extend (d : DensityFieldValue (M := Q) QI)
    (hd : IsInvariant H hs d)
    (hu : ∀ h : H, pullbackValue (actionDifferential H hs (h : G) o) (d o) = d o) :
    extend H hs (d o) = d := by
  funext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [extend_mk H hs _ hu]
  have h := hd g⁻¹ (π g)
  rw [smul_mk H, inv_mul_cancel] at h
  exact h

local notation "φ" => extChartAt QI

/-- Express the action of the inverse of a local representative in chart coordinates. -/
private noncomputable def actionInCharts (s : Q → G) (p : Q) (y z : F) : F :=
  φ o ((s ((φ p).symm y))⁻¹ • (φ p).symm z)

omit hs in
private theorem inverseRepresentative_smul (s : Q → G) {x : Q} (hsec : π (s x) = x) :
    (s x)⁻¹ • x = o := by
  calc
    _ = (s x)⁻¹ • π (s x) := congrArg ((s x)⁻¹ • ·) hsec.symm
    _ = o := by rw [smul_mk H, inv_mul_cancel]

private theorem actionInCharts_contDiffAt (s : Q → G) {p x : Q}
    (hx : x ∈ (φ p).source) (hsx : ContMDiffAt QI GI ∞ s x)
    (hsec : π (s x) = x) :
    ContDiffAt ℝ ∞ (Function.uncurry (actionInCharts (F := F) H s p)) (φ p x, φ p x) := by
  let y := φ p x
  have hy : y ∈ (φ p).target := (φ p).map_source hx
  have hc := (contMDiffOn_extChartAt_symm (I := QI) (n := ∞) p _ hy).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hy)
  have hfst : ContMDiffAt 𝓘(ℝ, F × F) QI ∞ Prod.fst (y, y) :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, F × F) QI ∞ Prod.snd (y, y) :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have hleft : ContMDiffAt 𝓘(ℝ, F × F) GI ∞ (fun z => (s ((φ p).symm z.1))⁻¹) (y, y) :=
    (hsx.comp_of_eq (hc.comp (y, y) hfst) ((φ p).left_inv hx)).inv
  have ha := hs.contMDiff_smul.contMDiffAt.comp (y, y)
    (hleft.prodMk (hc.comp (y, y) hsnd))
  have he : (s ((φ p).symm y))⁻¹ • (φ p).symm y = o := by
    rw [(φ p).left_inv hx]
    exact inverseRepresentative_smul H s hsec
  have hout : ContMDiffAt QI QI ∞ (φ o) o :=
    (contMDiffOn_extChartAt (I := QI) (n := ∞) (x := o) _
      (by simp)).contMDiffAt
      (by simpa using ((isOpen_extChartAt_source (I := QI) o).mem_nhds
        (mem_extChartAt_source (I := QI) o)))
  exact contMDiffAt_iff_contDiffAt.mp (hout.comp_of_eq ha he)

private theorem extend_chart (u : DensityValue (TangentSpace QI o))
    (hu : ∀ h : H, pullbackValue (actionDifferential H hs (h : G) o) u = u)
    (s : Q → G) {p x : Q} (hx : x ∈ (φ p).source) (hsec : π (s x) = x) :
    chartCoefficientValue QI (extend H hs u) (finBasis ℝ F) p x =
      |(fderiv ℝ (actionInCharts (F := F) H s p (φ p x)) (φ p x)).det| *
        u.val (chartFrameValue QI (finBasis ℝ F) (mem_extChartAt_source (I := QI) o)) ∧
    (fderiv ℝ (actionInCharts (F := F) H s p (φ p x)) (φ p x)).det ≠ 0 := by
  let b := finBasis ℝ F
  let f : Q → Q := fun z => (s x)⁻¹ • z
  have he : f x = o := by
    change (s x)⁻¹ • x = o
    exact inverseRepresentative_smul H s hsec
  have hq : f x ∈ (φ o).source := he ▸ mem_extChartAt_source (I := QI) o
  let a := chartFrameValue QI b hx
  let c := chartFrameValue QI b hq
  let L := actionDifferential H hs (s x)⁻¹ x
  have hL : L.toLinearMap = (mfderiv QI QI f x).toLinearMap := rfl
  have hf : ContMDiffAt QI QI ∞ f x := (action_smooth H hs (s x)⁻¹).contMDiffAt
  have hdet := chartMap_det b b (ContinuousLinearEquiv.refl ℝ F) (fun _ => rfl) hx hq hf
  have hmap : chartMap (ContinuousLinearEquiv.refl ℝ F) f p o =
      actionInCharts H s p (φ p x) := by
    funext z
    change φ o ((s x)⁻¹ • (φ p).symm z) = _
    simp only [actionInCharts, (φ p).left_inv hx]
  rw [hmap, ← hL] at hdet
  have hdet' : coordinateAbsDet a c (Equiv.refl _) L.toLinearMap =
      |(fderiv ℝ (actionInCharts (F := F) H s p (φ p x)) (φ p x)).det| := hdet
  have hu' : extend H hs u x = pullbackValue L u := by
    have hh := extend_mk H hs u hu (s x)
    unfold translateValue at hh
    rw [hsec] at hh
    exact hh
  have hc : u.val c = u.val (chartFrameValue QI b (mem_extChartAt_source (I := QI) o)) := by
    generalize hf' : f x = z at hq c ⊢
    obtain rfl : z = o := hf' ▸ he
    rfl
  constructor
  · unfold chartCoefficientValue
    rw [dite_eq_left hx]
    change (extend H hs u x).val a = _
    rw [hu', ← hc]
    change u.val (a.map L) = _
    rw [u.property.change c (a.map L), ← hdet']
    rfl
  · have hn := (not_congr (coordinateAbsDet_eq_zero_iff a c L.toLinearMap)).mpr
      (not_not_intro L.injective)
    exact fun hz => hn (hdet'.trans (abs_eq_zero.mpr hz))

private theorem extend_smooth (hp : SmoothSubmersion GI QI π)
    (u : DensityValue (TangentSpace QI o))
    (hu : ∀ h : H, pullbackValue (actionDifferential H hs (h : G) o) u = u) :
    SmoothFieldValue QI (extend H hs u) := by
  intro p x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨V, s, hV, hg, hsm, -, hsec⟩ := cosetLocalSection H hp g
  let x := π g
  let W := (φ p).source ∩ V
  have hW : IsOpen W := (isOpen_extChartAt_source p).inter hV
  have hxW : x ∈ W := ⟨hx, hg⟩
  let B := u.val (chartFrameValue QI (finBasis ℝ F) (mem_extChartAt_source (I := QI) o))
  let K := actionInCharts (F := F) H s p
  have hdiff : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (K y) y) (φ p x) :=
    (actionInCharts_contDiffAt H hs s hx (hsm.contMDiffAt (hV.mem_nhds hg))
      (hsec _ hg)).fderiv contDiffAt_id (by simp)
  have hdet : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ (K y) y).det) (φ p x) :=
    contDiff_det_clm.contDiffAt.comp _ hdiff
  have hn := (extend_chart H hs u hu s hx (hsec _ hg)).2
  have hf : ContDiffAt ℝ ∞ (fun y => |(fderiv ℝ (K y) y).det| * B) (φ p x) :=
    (hdet.abs hn).mul contDiffAt_const
  have hchart : ContMDiffAt QI QI ∞ (φ p) x :=
    (contMDiffOn_extChartAt (I := QI) (n := ∞) (x := p) _ (by simpa using hx)).contMDiffAt
      (by simpa using ((isOpen_extChartAt_source p).mem_nhds hx))
  have hform : ContMDiffWithinAt QI 𝓘(ℝ, ℝ) ∞
      (chartCoefficientValue QI (extend H hs u) (finBasis ℝ F) p) W x :=
    ((contMDiffAt_iff_contDiffAt.mpr hf).comp x hchart).contMDiffWithinAt.congr
      (fun z hz => (extend_chart H hs u hu s hz.1 (hsec z hz.2)).1)
      (extend_chart H hs u hu s hx (hsec _ hg)).1
  exact (hform.contMDiffAt (hW.mem_nhds hxW)).contMDiffWithinAt

omit hs

private theorem evaluationImpl : evaluationStatement (E := E) (F := F) H := by
  intro hp hs A e ρ hρ
  have he (h : H) : (ρ h).trans e = e.trans (actionDifferential H hs (h : G) o) := by
    ext w
    exact hρ h w
  have ho (h : H) : (h : G) • o = o := by
    rw [smul_mk H, mul_one]
    exact QuotientGroup.eq.mpr (by simp [H.inv_mem h.prop])
  have toFixed (d : DensityFieldValue (M := Q) QI) (hd : IsInvariant H hs d) (h : H) :
      pullbackValue (ρ h) (pullbackValue e (d o)) = pullbackValue e (d o) := by
    have hh := hd (h : G) o
    rw [ho] at hh
    erw [← pullback_trans, he, pullback_trans, hh]
  have fromFixed (u : DensityValue (E ⧸ A)) (hu : ∀ h : H, pullbackValue (ρ h) u = u)
      (h : H) :
      pullbackValue (actionDifferential H hs (h : G) o) (pullbackValue e.symm u) = pullbackValue e.symm u := by
    have hh : (actionDifferential H hs (h : G) o).trans e.symm = e.symm.trans (ρ h) := by
      ext v
      have hv := DFunLike.congr_fun (he h) (e.symm v)
      change e.symm (actionDifferential H hs (h : G) o v) = (ρ h) (e.symm v)
      change e ((ρ h) (e.symm v)) = actionDifferential H hs (h : G) o (e (e.symm v)) at hv
      rw [e.apply_symm_apply] at hv
      rw [← hv, e.symm_apply_apply]
    erw [← pullback_trans, hh, pullback_trans, hu]
  refine ⟨{
    toFun := fun d => ⟨pullbackValue e (d.val o), toFixed d.val d.property.2⟩
    invFun := fun u =>
      ⟨extend H hs (pullbackValue e.symm u.val),
        extend_smooth H hs hp _ (fromFixed u.val u.property),
        extend_invariant H hs _ (fromFixed u.val u.property)⟩
    left_inv := ?_
    right_inv := ?_ }, ?_⟩
  · intro d
    apply Subtype.ext
    change extend H hs (pullbackValue e.symm (pullbackValue e (d.val o))) = d.val
    erw [← pullback_trans, LinearEquiv.symm_trans_self, pullback_refl]
    exact invariant_eq_extend H hs d.val d.property.2 (fun h => by
      have hh := d.property.2 (h : G) o
      rwa [ho] at hh)
  · intro u
    apply Subtype.ext
    change pullbackValue e (extend H hs (pullbackValue e.symm u.val) o) = u.val
    rw [extend_mk H hs _ (fromFixed u.val u.property), translateValue_at_base,
      ← pullback_trans, LinearEquiv.self_trans_symm, pullback_refl]
  · intro d
    refine ⟨rfl, ?_⟩
    change IsPositiveValue (pullbackValue e (d.val o)) ↔ PositiveFieldValue QI d.val
    rw [positive_pullback]
    refine ⟨?_, fun h => h o⟩
    intro h x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hh := d.property.2 g⁻¹ (π g)
    rw [smul_mk H, inv_mul_cancel] at hh
    rw [← hh]
    intro ι inst b
    exact h (b.map (actionDifferential H hs g⁻¹ (π g)))

private theorem positive_iff_detImpl : positive_iff_detStatement (E := E) (F := F) H := by
  intro hs A e ρ hΦ
  obtain ⟨Φ, hΦ⟩ := hΦ
  constructor
  · rintro ⟨d, hd, hi, hp⟩ h
    let x := (⟨d, hd, hi⟩ : {d : DensityFieldValue QI // SmoothFieldValue QI d ∧ IsInvariant H hs d})
    exact (fixed_iff_det (ρ h) (Φ x).val ((hΦ x).2.mpr hp)).mp ((Φ x).property h)
  · intro h
    let : FiniteDimensional ℝ (E ⧸ A) := inferInstance
    obtain ⟨u, hu⟩ := exists_positive_value (V := E ⧸ A)
    let x := Φ.symm ⟨u, fun h' => (fixed_iff_det (ρ h') u hu).mpr (h h')⟩
    refine ⟨x.val, x.property.1, x.property.2, (hΦ x).2.mp ?_⟩
    dsimp [x]
    rw [Φ.apply_symm_apply]
    exact hu

end Evaluation

section Modular

open Specs.GeoEleven.DensityQuotient (ShortExactSequence)
open Specs.GeoEleven.Adjoint (adjointLinearValue)
open Specs.GeoEleven.LieGroups (groupHomDifferentialValue)

variable {E G U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G)
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [ChartedSpace U H] [IsManifold 𝓘(ℝ, U) ∞ H] [LieGroup 𝓘(ℝ, U) ∞ H]

private theorem modular_quotientImpl : modular_quotientStatement (E := E) (U := U) H := by
  unfold modular_quotientStatement
  intro A ρ hi hA hρ μG μH hG hH
  let i : U →ₗ[ℝ] E := (groupHomDifferentialValue (E := U) (F := E) H.subtype).toLinearMap
  have hi' : Injective i := by
    have h := hi.1.2 1
    intro v w hvw
    apply h
    exact ((groupHomDifferential_apply H.subtype v).symm.trans hvw).trans
      (groupHomDifferential_apply H.subtype w)
  let S : ShortExactSequence U E (E ⧸ A) :=
    ⟨i, A.mkQ, hi', A.mkQ_surjective, hA.trans A.ker_mkQ.symm⟩
  have hdet (h : H) :
      |(adjointLinearValue (E := E) (h : G)).det| =
        |(adjointLinearValue (E := U) h).det| * |(ρ h).toLinearMap.det| := by
    apply GeoEleven.ShortExactSequence.abs_det_eq_mul S
    refine ⟨?_, fun v => (hρ h v).symm⟩
    intro v
    exact (DFunLike.congr_fun (adjoint_natural H.subtype hi.1.1 h) v).symm
  have hg := HaarModular.modularFunction_eq_abs_det_adjoint_inv (E := E) μG hG
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : IsTopologicalGroup H := topologicalGroup_of_lieGroup 𝓘(ℝ, U) ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace U H
  let : SecondCountableTopology H := hi.2.isInducing.secondCountableTopology
  have hh := HaarModular.modularFunction_eq_abs_det_adjoint_inv (E := U) (G := H) μH hH
  have hpos := (HaarModular.modularFunction_properties (E := U) (G := H) μH hH).1
  have hr (h : H) : modularFunction_value μG (h : G) / modularFunction_value μH h =
      |(ρ h⁻¹).toLinearMap.det| := by
    apply (div_eq_iff (hpos h).ne').mpr
    rw [hg, hh, ← Subgroup.coe_inv, hdet, mul_comm]
  refine ⟨hr, ?_⟩
  constructor
  · intro hd h
    have he := (div_eq_iff (hpos h).ne').mp ((hr h).trans (hd h⁻¹))
    simpa using he
  · intro he h
    have ht := hr h⁻¹
    rw [he, div_self (hpos h⁻¹).ne', inv_inv] at ht
    exact ht.symm

end Modular

/-- An invariant density is determined by its value at the base coset, and each
isotropy-fixed value extends to a smooth invariant field. -/
theorem evaluation : evaluationSpec := by
  intro E G F _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _
  exact evaluationImpl (E := E) (F := F) H

/-- A positive point density is fixed precisely when the quotient action
has unit absolute determinant. -/
theorem positive_iff_det : positive_iff_detSpec := by
  intro E G F _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _
  exact positive_iff_detImpl (E := E) (F := F) H

/-- Compare the right-set modular functions using naturality of the adjoint
action on the short exact sequence of tangent spaces. -/
theorem modular_quotient : modular_quotientSpec := by
  intro E G U _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _
  exact modular_quotientImpl (E := E) (U := U) H

/-- Apply evaluation and the modular comparison to the canonical homogeneous
quotient and embedded subgroup structures. -/
theorem homogeneous_density : homogeneous_densitySpec := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨t, s, A, B, hA, hAB, c, m, -, hp, hs, -, -, e, ρ, he, hρ, hint⟩ :=
    exists_cosetIsotropy (E := E) H hH
  let := t
  let := s
  let := c
  let := m
  obtain ⟨A', hA', cH, mH, lH, hi, ⟨eH, heH⟩, -⟩ := exists_cosetProduct (E := E) H hH
  have hEq : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  let := cH
  let := mH
  let := lH
  have hRange : LinearMap.range
      (Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := A) (F := E) H.subtype).toLinearMap =
        A := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      change Specs.GeoEleven.LieGroups.groupHomDifferentialValue H.subtype w ∈ A
      rw [← heH w]
      exact (eH w).prop
    · intro hv
      let w := eH.symm ⟨v, hv⟩
      exact ⟨w, (heH w).symm.trans (congrArg Subtype.val (eH.apply_symm_apply ⟨v, hv⟩))⟩
  have hEval := evaluationImpl (E := E) (F := B) H hp hs A e ρ hint
  have hDet := positive_iff_detImpl (E := E) (F := B) H hs A e ρ hEval
  refine ⟨t, s, A, B, hA, hAB, c, cH, m, mH, lH, hp, hi, hs, e, ρ, he, hρ, hEval, hDet, ?_⟩
  intro μG μH hG hH'
  have hMod := modular_quotientImpl H A ρ hi hRange hρ μG μH hG hH'
  exact ⟨hMod.1, hDet.trans hMod.2⟩

end GeoEleven.InvariantDensity
