import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_06_Axes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_06

namespace JointGeometry.SemilinearCollineation

open Projective RightChart CollineationAxes
open SemilinearCollineationSpec (Coordinates entrywise action)

variable {F : Type*} [Field F] {n : ℕ}

local notation "Affine" => (Fin n → F)
local notation "P" => (Projectivization F (Coordinates F n))

private theorem finite_injective : Function.Injective (finitePoint (K := F) (T := Affine)) :=
  (finite_chart F Affine).1

private theorem finite_not_ideal (x : Affine) {v : Affine} (hv : v ≠ 0) :
    finitePoint (K := F) x ≠ idealPoint v hv := by
  intro h
  have hx := Set.mem_range_self (f := finitePoint (K := F)) x
  rw [(finite_chart F Affine).2, h] at hx
  exact hx ((ideal_exhaustion _).mpr ⟨v, hv, rfl⟩)

private theorem closure_eq_finite_join (x v : Affine) (hv : v ≠ 0) :
    lineClosure (K := F) x v =
      (finitePoint (K := F) x).submodule ⊔ (finitePoint (K := F) (x + v)).submodule := by
  have hne : finitePoint (K := F) x ≠ finitePoint (x + v) := by
    intro h
    exact hv (add_eq_left.mp (finite_injective h).symm)
  have hm (t : F) : finitePoint (K := F) (x + t • v) ∈ pointSet (lineClosure x v) := by
    change x + t • v ∈ trace (lineClosure (K := F) x v)
    rw [trace_lineClosure]
    exact ⟨t, rfl⟩
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le
    · change finitePoint (K := F) x ∈ pointSet (lineClosure x v)
      simpa using hm 0
    · change finitePoint (K := F) (x + v) ∈ pointSet (lineClosure x v)
      simpa using hm 1
  · have h₁ := (line_through_points _ _ hne).1
    have h₂ := lineClosure_isLine (K := F) x v hv
    change Module.finrank F _ = 2 at h₁ h₂
    rw [h₁, h₂]

private theorem image_closure_origin {f : P ≃ P} (hf : IsCollineation f)
    {g : Affine → Affine} (hg : ∀ x, f (finitePoint x) = finitePoint (g x)) (hg0 : g 0 = 0)
    {v : Affine} (hv : v ≠ 0) (hw : g v ≠ 0) :
    f '' pointSet (lineClosure 0 v) = pointSet (lineClosure 0 (g v)) := by
  rw [closure_eq_finite_join 0 v hv, closure_eq_finite_join 0 (g v) hw, zero_add, zero_add,
    image_join_points hf (fun h => hv (finite_injective h).symm), hg, hg, hg0]

private theorem image_ideal {f : P ≃ P} (hf : IsCollineation f)
    (hinf : f '' pointSet (infinity (K := F) (T := Affine)) = pointSet infinity)
    {g : Affine → Affine} (hg : ∀ x, f (finitePoint x) = finitePoint (g x)) (hg0 : g 0 = 0)
    {v w : Affine} (hv : v ≠ 0) (hw : w ≠ 0) (hgw : g v = w) :
    f (idealPoint v hv) = idealPoint w hw := by
  subst w
  have h := Set.image_inter f.injective (s := pointSet (lineClosure (K := F) 0 v))
    (t := pointSet infinity)
  rw [lineClosure_ideal (0 : Affine) v hv, image_closure_origin hf hg hg0 hv hw, hinf,
    lineClosure_ideal (0 : Affine) (g v) hw, Set.image_singleton] at h
  exact Set.singleton_injective h

private theorem image_closure_parallel {f : P ≃ P} (hf : IsCollineation f)
    {x y v w : Affine} (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : f (finitePoint x) = finitePoint y) (hd : f (idealPoint v hv) = idealPoint w hw) :
    f '' pointSet (lineClosure x v) = pointSet (lineClosure y w) := by
  rw [lineClosure_eq_join x v hv, lineClosure_eq_join y w hw,
    image_join_points hf (finite_not_ideal x hv), hx, hd]

private theorem affine_image_mem {f : P ≃ P} {g : Affine → Affine}
    (hg : ∀ x, f (finitePoint x) = finitePoint (g x))
    {x v y w : Affine} (h : f '' pointSet (lineClosure x v) = pointSet (lineClosure y w))
    (t : F) : g (x + t • v) ∈ affineLine (K := F) y w := by
  have hm : x + t • v ∈ trace (lineClosure (K := F) x v) := by
    rw [trace_lineClosure]
    exact ⟨t, rfl⟩
  change finitePoint (K := F) (x + t • v) ∈ pointSet (lineClosure x v) at hm
  have hm' := Set.mem_image_of_mem f hm
  rw [h, hg] at hm'
  rw [← trace_lineClosure (K := F)]
  exact hm'


private def pairVector (i j : Fin n) (a b : F) : Affine :=
  Pi.single i a + Pi.single j b

private theorem pair_left {i j : Fin n} (hij : i ≠ j) (a b : F) :
    pairVector i j a b i = a := by
  simp [pairVector, hij]

private theorem pair_right {i j : Fin n} (hij : i ≠ j) (a b : F) :
    pairVector i j a b j = b := by
  simp [pairVector, Ne.symm hij]

private theorem coord_pair (σ : Fin n → F ≃ F) (hzero : ∀ i, σ i 0 = 0)
    {i j : Fin n} (hij : i ≠ j) (a b : F) :
    (fun k => σ k (pairVector i j a b k)) = pairVector i j (σ i a) (σ j b) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp only [pair_left hij]
  by_cases hkj : k = j
  · subst k
    simp only [pair_right hij]
  simp [pairVector, hki, hkj, hzero]

private theorem pair_line {i j : Fin n} (hij : i ≠ j) (a b c d t : F) :
    pairVector i j a b + t • pairVector i j c d = pairVector i j (a + t * c) (b + t * d) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [pair_left hij]
  by_cases hkj : k = j
  · subst k
    simp [pair_right hij]
  simp [pairVector, hki, hkj]

private theorem coordinate_field_automorphism (hn : 2 ≤ n)
    {f : P ≃ P} (hf : IsCollineation f)
    (hinf : f '' pointSet (infinity (K := F) (T := Affine)) = pointSet infinity)
    (σ : Fin n → F ≃ F) (hσ : ∀ i, σ i 0 = 0 ∧ σ i 1 = 1)
    (hchart : ∀ x : Affine, f (finitePoint x) = finitePoint (fun i => σ i (x i))) :
    ∃ τ : F ≃+* F, ∀ (i : Fin n) (t : F), σ i t = τ t := by
  let g (x : Affine) : Affine := fun k => σ k (x k)
  have hg0 : g 0 = 0 := funext fun k => (hσ k).1
  have hpair {i j : Fin n} (hij : i ≠ j) (a b : F) :
      g (pairVector i j a b) = pairVector i j (σ i a) (σ j b) :=
    coord_pair σ (fun k => (hσ k).1) hij a b
  -- The diagonal through the origin identifies the two axis bijections.
  have hdiag {i j : Fin n} (hij : i ≠ j) :
      g (pairVector i j 1 1) = pairVector i j 1 1 := by
    rw [hpair hij, (hσ i).2, (hσ j).2]
  have hnonzero {i j : Fin n} (hij : i ≠ j) (b : F) :
      pairVector i j 1 b ≠ 0 := by
    intro h
    have e := congrFun h i
    rw [pair_left hij] at e
    exact one_ne_zero e
  have hcommon (i j : Fin n) (t : F) : σ i t = σ j t := by
    by_cases hij : i = j
    · subst j
      rfl
    let v : Affine := pairVector i j 1 1
    have hv : v ≠ 0 := hnonzero hij 1
    have hgv : g v = v := hdiag hij
    have hl := image_closure_origin (g := g) hf hchart hg0 hv (hgv.symm ▸ hv)
    rw [hgv] at hl
    obtain ⟨s, hs⟩ := affine_image_mem (g := g) hchart hl t
    have hinput : (0 : Affine) + t • v = pairVector i j t t := by
      simpa [v, pairVector] using pair_line hij 0 0 1 1 t
    have hi := congrFun (show g (0 + t • v) = 0 + s • v from hs) i
    have hj := congrFun (show g (0 + t • v) = 0 + s • v from hs) j
    rw [hinput, hpair hij] at hi hj
    exact (by simpa [v, pair_left hij] using hi : σ i t = s).trans
      (by simpa [v, pair_right hij] using hj : σ j t = s).symm
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let v : Affine := pairVector i j 1 1
  have hv : v ≠ 0 := hnonzero hij 1
  have hgv : g v = v := hdiag hij
  have hdir := image_ideal (g := g) hf hinf hchart hg0 hv hv hgv
  -- A translated diagonal is determined by its base point and the same ideal point.
  have hadd (t b : F) : σ i (t + b) = σ i t + σ i b := by
    let x : Affine := pairVector i j 0 b
    let y : Affine := pairVector i j 0 (σ j b)
    have hy : g x = y := by rw [hpair hij, (hσ i).1]
    have hbase : f (finitePoint x) = finitePoint y := (hchart x).trans (congrArg finitePoint hy)
    have hl := image_closure_parallel hf hv hv hbase hdir
    have hinput : x + t • v = pairVector i j t (b + t) := by
      simpa [x, v] using pair_line hij 0 b 1 1 t
    obtain ⟨s, hs⟩ := affine_image_mem (g := g) hchart hl t
    have he : pairVector i j (σ i t) (σ j (b + t)) = pairVector i j s (σ j b + s) := by
      rw [hinput, hpair hij] at hs
      simpa [y, v, pair_line hij] using hs
    have hi := congrFun he i
    have hj := congrFun he j
    rw [pair_left hij, pair_left hij] at hi
    rw [pair_right hij, pair_right hij, ← hi, ← hcommon i j (b + t), ← hcommon i j b] at hj
    simpa [add_comm] using hj
  -- A slope line through the origin is determined by its point with first coordinate one.
  have hmul (t a : F) : σ i (t * a) = σ i t * σ i a := by
    let w : Affine := pairVector i j 1 a
    have hw : w ≠ 0 := hnonzero hij a
    have hgw : g w = pairVector i j 1 (σ j a) := by rw [hpair hij, (hσ i).2]
    have hl := image_closure_origin (g := g) hf hchart hg0 hw (hgw.symm ▸ hnonzero hij (σ j a))
    rw [hgw] at hl
    have hinput : (0 : Affine) + t • w = pairVector i j t (t * a) := by
      simpa [w, pairVector] using pair_line hij 0 0 1 a t
    obtain ⟨s, hs⟩ := affine_image_mem (g := g) hchart hl t
    have he : pairVector i j (σ i t) (σ j (t * a)) = pairVector i j s (s * σ j a) := by
      rw [hinput, hpair hij] at hs
      have hscaled := pair_line hij (0 : F) 0 1 (σ j a) s
      have hzero : pairVector i j (0 : F) 0 = 0 := by simp [pairVector]
      rw [zero_add] at hs
      exact hs.trans (by simpa only [hzero, mul_one, zero_add] using hscaled)
    have hi := congrFun he i
    have hj := congrFun he j
    rw [pair_left hij, pair_left hij] at hi
    rw [pair_right hij, pair_right hij, ← hi, ← hcommon i j (t * a), ← hcommon i j a] at hj
    exact hj
  exact ⟨{ σ i with map_add' := hadd, map_mul' := hmul }, fun k t => hcommon k i t⟩


local instance (σ : F ≃+* F) : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ

local instance (σ : F ≃+* F) : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

private def fieldAction (σ : F ≃+* F) : P → P :=
  Projectivization.map (entrywise (n := n) σ).toLinearMap (entrywise σ).injective

private theorem fieldAction_finite (σ : F ≃+* F) (x : Affine) :
    fieldAction σ (finitePoint x) = finitePoint (fun i => σ (x i)) := by
  change Projectivization.mk F (σ 1, fun i => σ (x i)) _ = _
  simp [σ.map_one, RightChart.finitePoint, RightChartSpec.finitePoint]

private theorem fieldAction_ideal (σ : F ≃+* F) (v : Affine) (hv : v ≠ 0)
    (hw : (fun i => σ (v i)) ≠ 0) :
    fieldAction σ (idealPoint v hv) = idealPoint (fun i => σ (v i)) hw := by
  change Projectivization.mk F (σ 0, fun i => σ (v i)) _ = _
  simp [σ.map_zero, RightChart.idealPoint, RightChartSpec.idealPoint]

private theorem normalized_action (hn : 2 ≤ n) {f : P ≃ P} (hf : IsCollineation f)
    (hfix : ∀ i, f (coordinateFrame n i) = coordinateFrame n i) :
    ∃ σ : F ≃+* F, ∀ p, f p = fieldAction σ p := by
  obtain ⟨hinf, σ, hσ, hchart⟩ := normalized_coordinates hn f hf hfix
  obtain ⟨τ, hτ⟩ := coordinate_field_automorphism hn hf hinf σ hσ hchart
  have hfinite (x : Affine) : f (finitePoint x) = finitePoint (fun i => τ (x i)) := by
    rw [hchart, show (fun i => σ i (x i)) = (fun i => τ (x i)) from funext fun i => hτ i (x i)]
  refine ⟨τ, fun p => ?_⟩
  by_cases hp : p ∈ pointSet (infinity (K := F) (T := Affine))
  · obtain ⟨v, hv, rfl⟩ := (ideal_exhaustion p).mp hp
    let g (x : Affine) : Affine := fun i => τ (x i)
    have hg0 : g 0 = 0 := funext fun _ => τ.map_zero
    have hw : g v ≠ 0 := by
      intro he
      apply hv
      funext i
      exact τ.injective ((congrFun he i).trans τ.map_zero.symm)
    exact (image_ideal (g := g) hf hinf hfinite hg0 hv hw rfl).trans
      (fieldAction_ideal τ v hv hw).symm
  · have hp' : p ∈ Set.range (finitePoint (K := F)) := by
      rw [(finite_chart F Affine).2]
      exact hp
    obtain ⟨x, rfl⟩ := hp'
    exact (hfinite x).trans (fieldAction_finite τ x).symm

private theorem comp_collineation {f g : P ≃ P} (hf : IsCollineation f)
    (hg : IsCollineation g) : IsCollineation (f.trans g) := by
  intro L hL
  obtain ⟨U, hU, hfU⟩ := hf L hL
  obtain ⟨W, hW, hgW⟩ := hg U hU
  refine ⟨W, hW, ?_⟩
  change (g ∘ f) '' pointSet L = pointSet W
  rw [Set.image_comp, hfU, hgW]

private theorem projectivity_symm_apply (M : Coordinates F n ≃ₗ[F] Coordinates F n) (p : P) :
    projectivity M.symm (projectivity M p) = p := by
  induction p using Projectivization.ind with
  | h v hv => simp only [projectivity_mk, LinearEquiv.symm_apply_apply]

/-- The fundamental theorem of projective geometry over a commutative field. -/
theorem semilinear_collineation : SemilinearCollineationSpec.existence := by
  intro F _ n hn f hf
  obtain ⟨_, ⟨⟨M, rfl⟩, hM⟩, _⟩ := unique_normalization hn f hf
  let e := Equiv.ofBijective _ (projectivity_bijective M)
  have he : IsCollineation e := projectivity_collineation ⟨M, rfl⟩
  obtain ⟨σ, hσ⟩ := normalized_action hn (comp_collineation hf he) hM
  refine ⟨M.symm, σ, fun p => ?_⟩
  have hp := hσ p
  change projectivity M (f p) = fieldAction σ p at hp
  exact (projectivity_symm_apply M (f p)).symm.trans (congrArg (projectivity M.symm) hp)

private theorem fieldAction_frame (σ : F ≃+* F) (i : Fin (n + 2)) :
    fieldAction σ (coordinateFrame n i) = coordinateFrame n i := by
  induction i using Fin.lastCases with
  | last =>
    rw [coordinateFrame_unit, fieldAction_finite]
    simp
  | cast i =>
    induction i using Fin.cases with
    | zero =>
      rw [coordinateFrame_origin, fieldAction_finite]
      congr 1
      exact funext fun _ => σ.map_zero
    | succ i =>
      rw [coordinateFrame_axis]
      have h : (fun k => σ (axisVector i k)) = axisVector i := by
        funext k
        by_cases hki : k = i
        · subst k
          simp [axisVector, CollineationAxesSpec.axisVector]
        · simp [axisVector, CollineationAxesSpec.axisVector, hki]
      have hw : (fun k => σ (axisVector i k)) ≠ 0 := h.symm ▸
        CollineationAxesSpec.axisVector_ne_zero i
      rw [fieldAction_ideal σ _ _ hw]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr
        ⟨1, by rw [one_smul]; exact congrArg (fun v : Affine => ((0 : F), v)) h.symm⟩

/-- Two semilinear formulas with the same point action differ only by a scalar
in their linear factors. -/
theorem semilinear_collineation_unique : SemilinearCollineationSpec.uniqueness := by
  intro F _ n hn M N σ τ h
  have hp := coordinate_frame_isFrame (F := F) (n := n) (by omega)
  let e := Equiv.ofBijective _ (projectivity_bijective M)
  have he : IsCollineation e := projectivity_collineation ⟨M, rfl⟩
  have hq := frames_preserved he hp
  have hframe (i : Fin (n + 2)) :
      projectivity N (coordinateFrame n i) = e (coordinateFrame n i) := by
    have hh := h (coordinateFrame n i)
    change projectivity M (fieldAction σ _) = projectivity N (fieldAction τ _) at hh
    rw [fieldAction_frame, fieldAction_frame] at hh
    exact hh.symm
  obtain ⟨a, ha, hMN⟩ := frame_linearEquiv_unique_up_to_scalar hp hq M N (fun _ => rfl) hframe
  have hproj (p : Projectivization F (Coordinates F n)) : projectivity M p = projectivity N p := by
    induction p using Projectivization.ind with
    | h v hv =>
      rw [projectivity_mk, projectivity_mk]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨a, (hMN v).symm⟩
  have hfield (p : Projectivization F (Coordinates F n)) : fieldAction σ p = fieldAction τ p := by
    apply (projectivity_bijective N).injective
    rw [← hproj (fieldAction σ p)]
    exact h p
  let i : Fin n := ⟨0, by omega⟩
  refine ⟨RingEquiv.ext fun t => ?_, a, ha, hMN⟩
  have hh := hfield (finitePoint (fun _ : Fin n => t))
  rw [fieldAction_finite, fieldAction_finite] at hh
  exact congrFun (finite_injective hh) i

private theorem fieldAction_bijective (σ : F ≃+* F) :
    Function.Bijective (fieldAction (n := n) σ) := by
  let e := entrywise (n := n) σ
  refine ⟨Projectivization.map_injective e.toLinearMap e.injective, ?_⟩
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    let w := e.symm v
    have hw : w ≠ 0 := map_zero e.symm ▸ e.symm.injective.ne hv
    refine ⟨Projectivization.mk F w hw, ?_⟩
    change Projectivization.mk F (e (e.symm v)) _ = _
    simp only [LinearEquiv.apply_symm_apply]

private theorem fieldAction_collineation (σ : F ≃+* F) :
    IsCollineation (Equiv.ofBijective _ (fieldAction_bijective (n := n) σ)) := by
  let e := entrywise (n := n) σ
  intro L hL
  refine ⟨L.map e.toLinearMap, ?_, ?_⟩
  · let r := e.submoduleMap L
    have hr := rank_eq_of_equiv_equiv σ r.toAddEquiv σ.bijective (fun a v => r.map_smulₛₗ a v)
    change Module.finrank F (L.map e.toLinearMap) = 2
    rw [Module.finrank, ← hr, ← Module.finrank]
    exact hL
  · ext p
    induction p using Projectivization.ind with
    | h v hv =>
      change _ ∈ Set.image (fieldAction σ) _ ↔ _
      rw [mem_pointSet_mk, Set.mem_image]
      constructor
      · rintro ⟨q, hq, heq⟩
        induction q using Projectivization.ind with
        | h w hw =>
          rw [mem_pointSet_mk] at hq
          change Projectivization.mk F (e w) _ = Projectivization.mk F v hv at heq
          have hm : e w ∈ L.map e.toLinearMap := Submodule.mem_map_of_mem hq
          have hw' : e w ≠ 0 := map_zero e ▸ e.injective.ne hw
          have hm' := (mem_pointSet_mk _ _ hw').mpr hm
          rw [heq, mem_pointSet_mk] at hm'
          exact hm'
      · intro hm
        obtain ⟨w, hw, hew⟩ := Submodule.mem_map.mp hm
        have hw0 : w ≠ 0 := by
          intro h
          apply hv
          rw [← hew, h, map_zero]
        refine ⟨Projectivization.mk F w hw0, (mem_pointSet_mk _ _ _).mpr hw, ?_⟩
        change Projectivization.mk F (e w) _ = _
        exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, (one_smul F v).trans hew.symm⟩

/-- Every invertible formula of the stated form induces a collineation. -/
theorem semilinear_collineation_converse : SemilinearCollineationSpec.converse := by
  intro F _ n M σ
  let s := Equiv.ofBijective _ (fieldAction_bijective (n := n) σ)
  let e := Equiv.ofBijective _ (projectivity_bijective M)
  exact ⟨s.trans e, comp_collineation (fieldAction_collineation σ)
    (projectivity_collineation ⟨M, rfl⟩), fun _ => rfl⟩

end JointGeometry.SemilinearCollineation
