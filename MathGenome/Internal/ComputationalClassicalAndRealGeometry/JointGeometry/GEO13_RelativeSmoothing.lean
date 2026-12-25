import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeSmoothing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Matrix Topology Function Metric Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold

namespace JointGeometry.RelativeSmoothing

open UniversalBundle Grassmann

open private compactDisk from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private continuousSquaredLength from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private theorem continuousDiskCoordinates (n N : ℕ) :
    Continuous (diskCoordinates : Disk n (Fin N) → ThomCoordinates N) := by
  have hp : Continuous (fun d : Disk n (Fin N) => d.val.val.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hv : Continuous (fun d : Disk n (Fin N) => d.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have ha : Continuous (fun d : Disk n (Fin N) => 1 - squaredLength d.val.val.2) :=
    continuous_const.sub (continuousSquaredLength.comp hv)
  exact ha.prodMk ((ha.smul hp).prodMk (ha.smul hv))

theorem continuousCoordinates (n N : ℕ) :
    Continuous (coordinates : FiniteThom n (Fin N) → ThomCoordinates N) :=
  continuous_quot_lift _ (continuous_const.sumElim (continuousDiskCoordinates _ _))

@[simp] private theorem coordinates_basepoint (n N : ℕ) :
    coordinates (basepoint (@onSphere n (Fin N) _)) = 0 := rfl

private theorem diskClass_of_first_zero {n N : ℕ} {d : Disk n (Fin N)}
    (hd : (diskCoordinates d).1 = 0) : diskClass onSphere d = basepoint onSphere :=
  Quot.sound ⟨sub_eq_zero.mp hd |>.symm, trivial⟩

private theorem diskCoordinates_inj_off_sphere {n N : ℕ} {d q : Disk n (Fin N)}
    (hn : (diskCoordinates d).1 ≠ 0) (h : diskCoordinates d = diskCoordinates q) : d = q := by
  have ha := congrArg Prod.fst h
  have hp := congrArg (fun z : ThomCoordinates N => z.2.1) h
  have hv := congrArg (fun z : ThomCoordinates N => z.2.2) h
  change (diskCoordinates d).1 • d.val.val.1.val =
    (diskCoordinates q).1 • q.val.val.1.val at hp
  change (diskCoordinates d).1 • d.val.val.2 = (diskCoordinates q).1 • q.val.val.2 at hv
  rw [← ha, smul_right_inj hn] at hp hv
  exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext hp) hv))

theorem coordinates_injective (n N : ℕ) :
    Injective (coordinates : FiniteThom n (Fin N) → ThomCoordinates N) := by
  intro x y
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
  cases a <;> cases b
  all_goals intro h
  · rfl
  · exact (diskClass_of_first_zero (congrArg Prod.fst h).symm).symm
  · exact diskClass_of_first_zero (congrArg Prod.fst h)
  · rename_i d q
    change diskCoordinates d = diskCoordinates q at h
    by_cases hd : (diskCoordinates d).1 = 0
    · exact (diskClass_of_first_zero hd).trans
        (diskClass_of_first_zero ((congrArg Prod.fst h).symm.trans hd)).symm
    · exact congrArg (diskClass onSphere) (diskCoordinates_inj_off_sphere hd h)

theorem coordinates_isClosedEmbedding (n N : ℕ) :
    IsClosedEmbedding (coordinates : FiniteThom n (Fin N) → ThomCoordinates N) := by
  let := compactDisk (ι := Fin N) n
  exact (continuousCoordinates n N).isClosedEmbedding (coordinates_injective n N)

private theorem compact_zeroSection (n N : ℕ) : IsCompact (zeroSection n N) := by
  let := compactDisk (ι := Fin N) n
  apply IsCompact.image _ (continuous_quot_mk.comp continuous_inr)
  apply IsClosed.isCompact
  exact isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
    continuous_const

theorem isClosed_zeroSection (n N : ℕ) : IsClosed (zeroSection n N) := by
  have hclosed := ((compact_zeroSection n N).image (continuousCoordinates n N)).isClosed
  rw [← (coordinates_injective n N).preimage_image (zeroSection n N)]
  exact hclosed.preimage (continuousCoordinates n N)

theorem basepoint_not_mem_zeroSection (n N : ℕ) :
    basepoint onSphere ∉ zeroSection n N := by
  rintro ⟨d, hd, h⟩
  have hfirst := congrArg (fun y : FiniteThom n (Fin N) => (coordinates y).1) h
  change 1 - squaredLength d.val.val.2 = 0 at hfirst
  change d.val.val.2 = 0 at hd
  simp [hd, squaredLength] at hfirst

/-- The required nested neighborhoods exist whenever the fixed set meets the
original zero locus only in the given open smooth region. In particular any
source point sent to the collapsed point lies outside both neighborhoods. -/
theorem exists_smoothingNeighborhoods {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] {n N : ℕ} (f : C(M, FiniteThom n (Fin N))) {A F : Set M}
    (hA : IsOpen A) (hF : IsClosed F) (hFA : F ∩ f ⁻¹' zeroSection n N ⊆ A) :
    ∃ V U : Set M, IsOpen V ∧ IsOpen U ∧ f ⁻¹' zeroSection n N ⊆ V ∧
      closure V ⊆ U ∧ U ⊆ {x | f x ≠ basepoint onSphere} ∧ F ∩ closure V ⊆ A := by
  let U : Set M := {x | f x ≠ basepoint onSphere} \ (F \ A)
  have hopen : IsOpen {x | f x ≠ basepoint onSphere} := by
    let e : FiniteThom n (Fin N) → ThomCoordinates N := coordinates
    have hc : Continuous (e ∘ f) := (continuousCoordinates n N).comp f.continuous
    convert isOpen_ne_fun hc (continuous_const (y := e (basepoint onSphere))) using 1
    exact Set.ext fun x => (coordinates_injective n N).ne_iff.symm
  have hU : IsOpen U := hopen.sdiff (hF.sdiff hA)
  have hK : IsCompact (f ⁻¹' zeroSection n N) :=
    ((isClosed_zeroSection n N).preimage f.continuous).isCompact
  have hKU : f ⁻¹' zeroSection n N ⊆ U := by
    intro x hx
    refine ⟨fun he => basepoint_not_mem_zeroSection n N ?_, fun hh => hh.2 (hFA ⟨hh.1, hx⟩)⟩
    exact show basepoint onSphere ∈ zeroSection n N from he ▸ (show f x ∈ zeroSection n N from hx)
  obtain ⟨V, hV, hKV, hVU, _⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  exact ⟨V, U, hV, hU, hKV, hVU, fun _ hx => hx.1,
    fun _ hx => by_contra fun ha => (hVU hx.2).2 ⟨hx.1, ha⟩⟩

private theorem exists_disk_of_ne_basepoint {n N : ℕ} {y : FiniteThom n (Fin N)}
    (hy : y ≠ basepoint onSphere) :
    ∃ d : Disk n (Fin N), diskClass onSphere d = y ∧ 0 < (diskCoordinates d).1 := by
  revert hy
  refine Quot.inductionOn y ?_
  rintro (⟨⟩ | d) hy
  · exact (hy rfl).elim
  · refine ⟨d, rfl, lt_of_le_of_ne (sub_nonneg.mpr d.property) ?_⟩
    exact fun h => hy (diskClass_of_first_zero h.symm)


open private smoothMulAt smoothInvAt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

private theorem contDiffAt_changeCoordinates {E ι κ : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] [Fintype κ] {A : E → Matrix ι ι ℝ} {x : E}
    (e : ι ≃ κ) (h : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun z => changeCoordinates e (A z)) x := by
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (e.symm i) (e.symm j)).contDiffAt.comp x h

private theorem contDiffAt_mulVec {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {A : E → Matrix ι ι ℝ} {v : E → ι → ℝ} {x : E}
    (hA : ContDiffAt ℝ ∞ A x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z => A z *ᵥ v z) x := by
  apply contDiffAt_pi.2
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine ContDiffAt.sum fun j _ => ?_
  exact ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) i j).contDiffAt.comp x hA).mul
    ((contDiff_apply ℝ (fun _ : ι => ℝ) j).contDiffAt.comp x hv)

private theorem contDiffAt_diskFormula {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {A : E → Matrix ι ι ℝ} {v : E → ι → ℝ} {x : E}
    (hA : ContDiffAt ℝ ∞ A x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z =>
      (1 - squaredLength (v z), (1 - squaredLength (v z)) • A z,
        (1 - squaredLength (v z)) • v z)) x := by
  have hsq : ContDiffAt ℝ ∞ (fun z => squaredLength (v z)) x := by
    unfold squaredLength
    exact ContDiffAt.sum fun i _ =>
      ((contDiff_apply ℝ (fun _ : ι => ℝ) i).contDiffAt.comp x hv).pow 2
  have ha := (contDiffAt_const (c := (1 : ℝ))).sub hsq
  exact ha.prodMk ((ha.smul hA).prodMk (ha.smul hv))

/-- A smooth ambient retraction near any point of the open disk bundle. -/
private theorem exists_localRetraction {n N : ℕ} (y : FiniteThom n (Fin N))
    (hy : y ≠ basepoint onSphere) :
    ∃ (D : Set (ThomCoordinates N)) (r : ThomCoordinates N → ThomCoordinates N),
      IsOpen D ∧ coordinates y ∈ D ∧ ContDiffOn ℝ ∞ r D ∧
      MapsTo r D (range (coordinates : FiniteThom n (Fin N) → ThomCoordinates N)) ∧
      EqOn r id (D ∩ range (coordinates : FiniteThom n (Fin N) → ThomCoordinates N)) := by
  classical
  obtain ⟨d, rfl, hd⟩ := exists_disk_of_ne_basepoint hy
  obtain ⟨κ, _, e, he⟩ := chartCover.1 n N d.val.val.1
  let P (z : ThomCoordinates N) : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ :=
    changeCoordinates e (z.1⁻¹ • z.2.1)
  let Q' (z : ThomCoordinates N) : Projectors n (Fin n ⊕ κ) :=
    changeRank (Fintype.card_fin n) ⟨graphProjector (graphCoordinate (P z)),
      graphProjector_condition _⟩
  let Q (z : ThomCoordinates N) : Projectors n (Fin N) := reindex e.symm (Q' z)
  let v (z : ThomCoordinates N) : Fin N → ℝ := (Q z).val *ᵥ (z.1⁻¹ • z.2.2)
  let D₁ : Set (ThomCoordinates N) := {z | 0 < z.1}
  let D₂ : Set (ThomCoordinates N) := D₁ ∩ {z | (P z).toBlocks₁₁.det ≠ 0}
  let D : Set (ThomCoordinates N) := D₂ ∩ {z | squaredLength (v z) < 1}
  let r (z : ThomCoordinates N) : ThomCoordinates N :=
    (1 - squaredLength (v z), (1 - squaredLength (v z)) • (Q z).val,
      (1 - squaredLength (v z)) • v z)
  have hP : ∀ z ∈ D₁, ContDiffAt ℝ ∞ P z := by
    intro z hz
    exact contDiffAt_changeCoordinates e
      ((contDiff_fst.contDiffAt.inv (ne_of_gt hz)).smul
        (contDiff_fst.comp contDiff_snd).contDiffAt)
  have hblock : ∀ z ∈ D₁, ContDiffAt ℝ ∞ (fun w => (P w).toBlocks₁₁) z := by
    intro z hz
    apply contDiffAt_pi.2
    intro i
    apply contDiffAt_pi.2
    intro j
    exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (Sum.inl i) (Sum.inl j)).contDiffAt.comp z
      (hP z hz)
  have hQ : ∀ z ∈ D₂, ContDiffAt ℝ ∞ (fun w => (Q w).val) z := by
    intro z hz
    have hother : ContDiffAt ℝ ∞ (fun w => (P w).toBlocks₂₁) z := by
      apply contDiffAt_pi.2
      intro i
      apply contDiffAt_pi.2
      intro j
      exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (Sum.inr i) (Sum.inl j)).contDiffAt.comp z
        (hP z hz.1)
    exact contDiffAt_changeCoordinates e.symm <|
      (smoothGraphProjector (Fin n) κ).contDiffAt.comp z
        (smoothMulAt hother (smoothInvAt (hblock z hz.1) hz.2))
  have hv : ∀ z ∈ D₂, ContDiffAt ℝ ∞ v z := by
    intro z hz
    exact contDiffAt_mulVec (hQ z hz)
      ((contDiff_fst.contDiffAt.inv (ne_of_gt hz.1)).smul
        (contDiff_snd.comp contDiff_snd).contDiffAt)
  have fixedCoordinates (p : Disk n (Fin N)) (hp : diskCoordinates p ∈ D₁) :
      P (diskCoordinates p) = changeCoordinates e p.val.val.1.val ∧
      (diskCoordinates p).1⁻¹ • (diskCoordinates p).2.2 = p.val.val.2 := by
    have hp' : (diskCoordinates p).1 ≠ 0 := ne_of_gt hp
    constructor
    · simp only [P, diskCoordinates] at *
      rw [smul_smul, inv_mul_cancel₀ hp', one_smul]
    · change (diskCoordinates p).1⁻¹ • ((diskCoordinates p).1 • p.val.val.2) = _
      rw [smul_smul, inv_mul_cancel₀ hp', one_smul]
  have fixedPair (p : Disk n (Fin N)) (hp : diskCoordinates p ∈ D₂) :
      (Q (diskCoordinates p)).val = p.val.val.1.val ∧
      v (diskCoordinates p) = p.val.val.2 := by
    have hp' := fixedCoordinates p hp.1
    let p' := changeRank (Fintype.card_fin n).symm (reindex e p.val.val.1)
    have hp'val : P (diskCoordinates p) = p'.val := hp'.1
    have hd' : IsUnit p'.val.toBlocks₁₁.det :=
      isUnit_iff_ne_zero.mpr (hp'val ▸ hp.2)
    have hgraph := projector_graphCoordinate p' hd'
    have hQp : (Q (diskCoordinates p)).val = p.val.val.1.val := by
      change changeCoordinates e.symm (graphProjector (graphCoordinate (P (diskCoordinates p)))) = _
      rw [hp'val, hgraph]
      ext i j
      simp [p', changeRank, UniversalBundle.reindex, changeCoordinates, Matrix.reindex_apply]
    exact ⟨hQp, by simpa only [v, hQp, hp'.2] using p.val.property⟩
  have ho₁ : IsOpen D₁ := isOpen_lt continuous_const continuous_fst
  have ho₂ : IsOpen D₂ := (show ContinuousOn (fun z => (P z).toBlocks₁₁) D₁ from
      fun z hz => (hblock z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage ho₁
      (isOpen_ne_fun continuous_id.matrix_det continuous_const)
  have hD : IsOpen D := ContinuousOn.isOpen_inter_preimage (continuousSquaredLength.comp_continuousOn
      (show ContinuousOn v D₂ from fun z hz => (hv z hz).continuousAt.continuousWithinAt))
      ho₂ (isOpen_lt continuous_id continuous_const)
  have hd₂ : diskCoordinates d ∈ D₂ := ⟨hd, by
    change (P (diskCoordinates d)).toBlocks₁₁.det ≠ 0
    rwa [(fixedCoordinates d hd).1]⟩
  have hd₃ : diskCoordinates d ∈ D := ⟨hd₂, by
    change squaredLength (v (diskCoordinates d)) < 1
    rw [show v (diskCoordinates d) = d.val.val.2 from (fixedPair d hd₂).2]
    exact sub_pos.mp hd⟩
  refine ⟨D, r, hD, hd₃, fun z hz => (contDiffAt_diskFormula
    (hQ z hz.1) (hv z hz.1)).contDiffWithinAt, ?_, ?_⟩
  · intro z hz
    let p : Disk n (Fin N) := ⟨⟨((Q z), v z), by
      simp only [v, Matrix.mulVec_mulVec, (Q z).property.2.1]⟩, hz.2.le⟩
    exact ⟨diskClass onSphere p, rfl⟩
  · rintro z ⟨hz, q, rfl⟩
    obtain ⟨p, rfl, hp⟩ := exists_disk_of_ne_basepoint (y := q) (by
      intro h
      subst q
      exact (lt_irrefl (0 : ℝ)) hz.1.1)
    rcases fixedPair p hz.1 with ⟨h₁, h₂⟩
    exact show r (diskCoordinates p) = diskCoordinates p by
      dsimp only [r]
      rw [h₁, h₂]
      rfl


section Approximation

variable {E H M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ B] in
private theorem dist_add_smul_sub_le (a b : B) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (a + s • (b - a)) a ≤ dist b a := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1, dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

/-- One smoothing step and its homotopy in ambient coordinates. -/
private theorem smooth_near_closedSet {S : Set B} {f : C(M, B)} {K W : Set M}
    (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W)
    {c : B} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf : ∀ x, f x ∈ S) (hbound : MapsTo f W (ball c (R / 2)))
    {r : B → B} (hr : ContDiffOn ℝ ∞ r (ball c R))
    (hrS : MapsTo r (ball c R) S) (hfix : EqOn r id (ball c R ∩ S)) :
    ∃ (g : C(M, B)) (h : f.HomotopyRel g Wᶜ),
      (∀ t : unitInterval, ∀ x, h (t, x) ∈ S ∧ dist (h (t, x)) (f x) < ε) ∧
      ∀ x, (x ∈ K ∨ ContMDiffAt I 𝓘(ℝ, B) ∞ f x) →
        ContMDiffAt I 𝓘(ℝ, B) ∞ g x := by
  classical
  obtain ⟨W', hW', hKW', hWW', _⟩ :=
    exists_open_between_and_isCompact_closure hK.isCompact hW hKW
  obtain ⟨ρ, hρone, hρzero, hρrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hK
      (by rwa [hW'.interior_eq])
  have hsmall : closedBall c (3 * R / 4) ⊆ ball c R :=
    fun z hz => (mem_closedBall.mp hz).trans_lt (by linarith)
  obtain ⟨δ, hδ, hδr⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall c (3 * R / 4)).uniformContinuousOn_of_continuous
      (hr.continuousOn.mono hsmall)) ε hε
  let η := min δ (R / 4)
  have hη : 0 < η := lt_min hδ (by positivity)
  obtain ⟨a, ha, _⟩ := f.continuous.exists_contMDiff_approx I ⊤
    (ε := fun _ => η) continuous_const (fun _ => hη)
  let L (p : unitInterval × M) : B :=
    f p.2 + ((p.1 : ℝ) * ρ p.2) • (a p.2 - f p.2)
  have hLc : Continuous L :=
    (f.continuous.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst |>.mul (ρ.contMDiff.continuous.comp continuous_snd)).smul
        ((a.contMDiff.continuous.comp continuous_snd).sub (f.continuous.comp continuous_snd)))
  have hLdist (t : unitInterval) (x : M) : dist (L (t,x)) (f x) < η := by
    apply (dist_add_smul_sub_le _ _ ⟨mul_nonneg t.property.1 (hρrange x).1, ?_⟩).trans_lt (ha x)
    exact (mul_le_mul_of_nonneg_right t.property.2 (hρrange x).1).trans (by simpa using (hρrange x).2)
  have hLball (t : unitInterval) {x : M} (hx : x ∈ W) : L (t,x) ∈ closedBall c (3 * R / 4) := by
    have h₁ := (hLdist t x).trans_le (min_le_right _ _)
    have h₂ := mem_ball.mp (hbound hx)
    exact mem_closedBall.mpr ((dist_triangle _ (f x) _).trans (by linarith))
  have hfball {x : M} (hx : x ∈ W) : f x ∈ closedBall c (3 * R / 4) :=
    mem_closedBall.mpr ((mem_ball.mp (hbound hx)).le.trans (by linarith))
  let p (w : unitInterval × M) := if w.2 ∈ W then r (L w) else f w.2
  have hpeq (t : unitInterval) {x : M} (hx : x ∉ W') : p (t,x) = f x := by
    by_cases hWmem : x ∈ W
    · have heq : L (t,x) = f x := by simp [L, hρzero x hx]
      simpa only [p, ite_eq_left hWmem, heq, id_eq] using hfix ⟨hsmall (hfball hWmem), hf x⟩
    · exact ite_eq_right hWmem
  have hOut {w : unitInterval × M} (hw : w.2 ∉ closure W') :
      p =ᶠ[𝓝 w] f ∘ Prod.snd :=
    ((isClosed_closure.isOpen_compl.preimage continuous_snd).eventually_mem hw).mono
      fun z hz => hpeq z.1 (fun hz' => hz (subset_closure hz'))
  have hIn {w : unitInterval × M} (hw : w.2 ∈ W) :
      p =ᶠ[𝓝 w] r ∘ L :=
    ((hW.preimage continuous_snd).eventually_mem hw).mono fun z hz => ite_eq_left hz
  have hpc : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro w
    by_cases hw : w.2 ∈ W
    · exact ((hr.contDiffAt (isOpen_ball.mem_nhds (hsmall (hLball w.1 hw)))).continuousAt.comp
        hLc.continuousAt).congr (hIn hw).symm
    · exact (f.continuous.comp continuous_snd).continuousAt.congr
        (hOut (fun h => hw (hWW' h))).symm
  let g : C(M, B) := ⟨fun x => p (1,x), hpc.comp (continuous_const.prodMk continuous_id)⟩
  have hpzero (x : M) : p (0,x) = f x := by
    by_cases hx : x ∈ W
    · have heq : L (0,x) = f x := by simp [L]
      simpa only [p, ite_eq_left hx, heq, id_eq] using hfix ⟨hsmall (hfball hx), hf x⟩
    · exact ite_eq_right hx
  let h : f.HomotopyRel g Wᶜ :=
    { toHomotopy := { toContinuousMap := ⟨p, hpc⟩, map_zero_left := hpzero, map_one_left := fun _ => rfl }
      prop' := fun t x hx => show p (t,x) = f x from
        hpeq t (fun hw' => hx (hWW' (subset_closure hw'))) }
  refine ⟨g, h, ?_, ?_⟩
  · intro t x
    change p (t,x) ∈ S ∧ dist (p (t,x)) (f x) < ε
    by_cases hx : x ∈ W
    · have hfr : r (f x) = f x := hfix ⟨hsmall (hfball hx), hf x⟩
      refine ⟨?_, ?_⟩
      · simpa only [p, ite_eq_left hx] using hrS (hsmall (hLball t hx))
      · simpa only [p, ite_eq_left hx, hfr] using
          hδr _ (hLball t hx) _ (hfball hx) ((hLdist t x).trans_le (min_le_left _ _))
    · have hpx : p (t,x) = f x := ite_eq_right hx
      rw [hpx, dist_self]
      exact ⟨hf x, hε⟩
  · intro x hx
    by_cases hw : x ∈ W
    · have hrg := (hr.contDiffAt (isOpen_ball.mem_nhds (hsmall (hLball 1 hw)))).contMDiffAt
      have hLg : ContMDiffAt I 𝓘(ℝ, B) ∞ (fun y => L (1,y)) x := by
        rcases hx with hx | hx
        · apply a.contMDiff.contMDiffAt.congr_of_eventuallyEq
          filter_upwards [mem_nhdsSet_iff_forall.mp hρone x hx] with y hy
          simp [L, hy, sub_eq_add_neg]
        · change ContMDiffAt I 𝓘(ℝ, B) ∞ (fun y => f y + (1 * ρ y) • (a y - f y)) x
          simp only [one_mul]
          exact hx.add ((ρ.contMDiff.contMDiffAt (x := x)).smul (a.contMDiff.contMDiffAt.sub hx))
      apply (hrg.comp x hLg).congr_of_eventuallyEq
      filter_upwards [hW.eventually_mem hw] with y hy
      exact ite_eq_left hy
    · have hx' : ContMDiffAt I 𝓘(ℝ, B) ∞ f x :=
        hx.resolve_left (fun hk => hw (hKW hk))
      apply hx'.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem
        (show x ∉ closure W' from fun h => hw (hWW' h))] with y hy
      exact hpeq 1 (fun hz => hy (subset_closure hz))

private theorem smooth_near_compactSet {S : Set B} {f : C(M, B)} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ∀ x, f x ∈ S)
    (hret : ∀ x ∈ K, ∃ (D : Set B) (r : B → B),
      IsOpen D ∧ f x ∈ D ∧ ContDiffOn ℝ ∞ r D ∧ MapsTo r D S ∧ EqOn r id (D ∩ S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : C(M, B)) (h : f.HomotopyRel g Uᶜ),
      (∀ t : unitInterval, ∀ x, h (t, x) ∈ S ∧ dist (h (t, x)) (f x) < ε) ∧
      ∀ x, (x ∈ K ∨ ContMDiffAt I 𝓘(ℝ, B) ∞ f x) →
        ContMDiffAt I 𝓘(ℝ, B) ∞ g x := by
  classical
  have localData (x : K) : ∃ (R : ℝ) (r : B → B) (V : Set M),
      0 < R ∧ ContDiffOn ℝ ∞ r (ball (f x) R) ∧ MapsTo r (ball (f x) R) S ∧
      EqOn r id (ball (f x) R ∩ S) ∧ IsOpen V ∧ x.val ∈ V ∧
      closure V ⊆ U ∩ f ⁻¹' ball (f x) (R / 4) := by
    obtain ⟨D, r, hD, hfx, hr, hrS, hfix⟩ := hret x x.property
    obtain ⟨R, hR, hRD⟩ := Metric.isOpen_iff.mp hD (f x) hfx
    have ho : IsOpen (U ∩ f ⁻¹' ball (f x) (R / 4)) :=
      hU.inter (isOpen_ball.preimage f.continuous)
    have hx : ({x.val} : Set M) ⊆ U ∩ f ⁻¹' ball (f x) (R / 4) :=
      singleton_subset_iff.mpr ⟨hKU x.property, mem_ball_self (by positivity)⟩
    obtain ⟨V, hV, hxV, hVV, _⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton ho hx
    exact ⟨R, r, V, hR, hr.mono hRD, hrS.mono_left hRD,
      hfix.mono (inter_subset_inter_left _ hRD), hV, hxV (mem_singleton _), hVV⟩
  choose R r V hR hr hrS hfix hV hxV hVV using localData
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover V hV (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hxV ⟨x,hx⟩⟩)
  have finiteSteps (J' : Finset K) (δ : ℝ) (hδ : 0 < δ) :
      ∃ (g : C(M, B)) (h : f.HomotopyRel g Uᶜ),
        (∀ t : unitInterval, ∀ x, h (t,x) ∈ S ∧ dist (h (t,x)) (f x) < δ) ∧
        ∀ x, ((∃ j ∈ J', x ∈ closure (V j)) ∨ ContMDiffAt I 𝓘(ℝ, B) ∞ f x) →
          ContMDiffAt I 𝓘(ℝ, B) ∞ g x := by
    induction J' using Finset.induction_on generalizing δ with
    | empty =>
      refine ⟨f, ContinuousMap.HomotopyRel.refl f Uᶜ, ?_, ?_⟩
      · intro t x
        exact ⟨hf x, by simpa using hδ⟩
      · simp
    | insert j J' _ ih =>
      let η := min (δ / 2) (R j / 4)
      have hη : 0 < η := lt_min (by positivity) (by have := hR j; positivity)
      obtain ⟨f', h', hdist', hsmooth'⟩ := ih η hη
      let W := U ∩ f ⁻¹' ball (f j) (R j / 4)
      have hWo : IsOpen W := hU.inter (isOpen_ball.preimage f.continuous)
      have hdend (x : M) : f' x ∈ S ∧ dist (f' x) (f x) < η := by
        simpa using hdist' 1 x
      have hbound : MapsTo f' W (ball (f j) (R j / 2)) := by
        intro x hx
        have ha := (hdend x).2.trans_le (min_le_right (δ / 2) (R j / 4))
        have hb := mem_ball.mp hx.2
        exact mem_ball.mpr ((dist_triangle _ (f x) _).trans_lt (by linarith))
      obtain ⟨g, h'', hdist'', hsmooth''⟩ := smooth_near_closedSet I
        isClosed_closure hWo (hVV j) (hR j) (show 0 < δ / 2 by positivity)
        (fun x => (hdend x).1) hbound (hr j) (hrS j) (hfix j)
      let h₂ : f'.HomotopyRel g Uᶜ :=
        { toHomotopy := h''.toHomotopy
          prop' := fun t x hx => h''.eq_fst t (fun h => hx h.1) }
      refine ⟨g, h'.trans h₂, ?_, ?_⟩
      · intro t x
        rw [ContinuousMap.HomotopyRel.trans_apply]
        split
        · exact ⟨(hdist' _ x).1, (hdist' _ x).2.trans_le
            ((min_le_left _ _).trans (by linarith))⟩
        · let u : unitInterval := ⟨2 * (t : ℝ) - 1,
              unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.mp ‹¬ (t : ℝ) ≤ 1 / 2›).le,
                t.property.2⟩⟩
          change h'' (u,x) ∈ S ∧ dist (h'' (u,x)) (f x) < δ
          have h₁ := hdist'' u x
          exact ⟨h₁.1, (dist_triangle _ (f' x) _).trans_lt
            (by linarith [h₁.2, (hdend x).2.trans_le (min_le_left (δ / 2) (R j / 4))])⟩
      · intro x hx
        apply hsmooth''
        rcases hx with ⟨i, hi, hx⟩ | hx
        · rcases Finset.mem_insert.mp hi with rfl | hi
          · exact Or.inl hx
          · exact Or.inr (hsmooth' _ (Or.inl ⟨_, hi, hx⟩))
        · exact Or.inr (hsmooth' _ (Or.inr hx))
  obtain ⟨g, h, hdist, hg⟩ := finiteSteps J ε hε
  refine ⟨g, h, hdist, fun x hx => hg x ?_⟩
  rcases hx with hx | hx
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hJ hx)
    exact Or.inl ⟨j, hj, subset_closure hxj⟩
  · exact Or.inr hx

end Approximation


private theorem positive_separation {B : Type} [MetricSpace B] {S T : Set B}
    (hS : IsCompact S) (hT : IsClosed T) (hd : Disjoint S T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ T, δ < dist x y := by
  obtain ⟨r, hr, hd⟩ := Metric.exists_pos_forall_lt_edist hS hT hd
  refine ⟨r, hr, fun x hx y hy => ?_⟩
  have hh := hd x hx y hy
  rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg] at hh

theorem relativeSmoothing : relativeSmoothingType := by
  classical
  intro n N E H M _ _ _ _ I _ _ _ _ _ f V U A F ε hV hU hA hF hz hVU hUbp hFA hfA hε
  let e : FiniteThom n (Fin N) → ThomCoordinates N := coordinates
  let f' : C(M, ThomCoordinates N) := ⟨e ∘ f, (continuousCoordinates n N).comp f.continuous⟩
  have he := (coordinates_isClosedEmbedding n N).isEmbedding
  obtain ⟨U', hU', hVU', hUU', hUc⟩ :=
    exists_open_between_and_isCompact_closure (isClosed_closure.isCompact (s := closure V))
      hU hVU
  let K := closure V \ A
  let W := U' \ F
  have hK : IsCompact K := (isClosed_closure.sdiff hA).isCompact
  have hW : IsOpen W := hU'.sdiff hF
  have hKW : K ⊆ W := fun _ hx => ⟨hVU' hx.1, fun h => hx.2 (hFA ⟨h,hx.1⟩)⟩
  have hf'U (x : M) : f' x ∈ range e := ⟨f x, rfl⟩
  have hret : ∀ x ∈ K, ∃ (D : Set (ThomCoordinates N)) (r : ThomCoordinates N → ThomCoordinates N),
      IsOpen D ∧ f' x ∈ D ∧ ContDiffOn ℝ ∞ r D ∧ MapsTo r D (range e) ∧
      EqOn r id (D ∩ range e) := by
    intro x hx
    exact exists_localRetraction (f x) (hUbp (hVU hx.1))
  have hzClosed : IsClosed (e '' zeroSection n N) :=
    ((compact_zeroSection n N).image (continuousCoordinates n N)).isClosed
  have hzDisjoint : Disjoint (f' '' Vᶜ) (e '' zeroSection n N) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h : y = f x := he.injective hxy
    exact hx (hz (show f x ∈ zeroSection n N from h ▸ hy))
  obtain ⟨δz, hδz, hsepz⟩ := positive_separation
    (hV.isClosed_compl.isCompact.image f'.continuous) hzClosed hzDisjoint
  have hbDisjoint : Disjoint (f' '' closure U') {e (basepoint onSphere)} := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hy
    exact hUbp (hUU' hx) (he.injective (mem_singleton_iff.mp hy))
  obtain ⟨δb, hδb, hsepb⟩ := positive_separation
    (hUc.image f'.continuous) isClosed_singleton hbDisjoint
  let δ := min ε (min δz δb)
  have hδ : 0 < δ := lt_min hε (lt_min hδz hδb)
  obtain ⟨g', h', hdist, hsmooth⟩ := smooth_near_compactSet I hK hW hKW hf'U hret hδ
  choose L hL using (fun p : unitInterval × M => (hdist p.1 p.2).1)
  have hLc : Continuous L := he.continuous_iff.mpr (by
    have hcomp : e ∘ L = h'.toHomotopy.toContinuousMap := funext fun p => hL p
    rw [hcomp]
    exact h'.toHomotopy.continuous)
  let g : C(M, FiniteThom n (Fin N)) :=
    ⟨fun x => L (1,x), hLc.comp (continuous_const.prodMk continuous_id)⟩
  have hg' : e ∘ g = g' := funext fun x => (hL (1,x)).trans (h'.apply_one x)
  let h : f.HomotopyRel g (Uᶜ ∪ F) :=
    { toHomotopy :=
        { toContinuousMap := ⟨L, hLc⟩
          map_zero_left := fun x => he.injective ((hL (0,x)).trans (h'.apply_zero x))
          map_one_left := fun _ => rfl }
      prop' := fun t x hx => he.injective ((hL (t,x)).trans (h'.eq_fst t (by
        intro hw
        exact hx.elim (fun hn => hn (hUU' (subset_closure hw.1))) hw.2))) }
  refine ⟨g, h, ?_, ?_, ?_, ?_⟩
  · change smoothOn I (e ∘ g) V
    rw [hg']
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hxa : x ∈ A
    · exact hsmooth x (Or.inr (hfA.contMDiffAt (hA.mem_nhds hxa)))
    · exact hsmooth x (Or.inl ⟨subset_closure hx, hxa⟩)
  · intro t x
    change dist (e (L (t,x))) (f' x) < ε
    rw [hL]
    exact (hdist t x).2.trans_le (min_le_left _ _)
  · intro t x hx hb
    change L (t,x) = basepoint onSphere at hb
    by_cases hx' : x ∈ closure U'
    · have hd := hsepb _ (mem_image_of_mem f' hx') _ (mem_singleton _)
      have hclose := (hdist t x).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [← hL (t,x), hb, dist_comm] at hclose
      exact (not_lt_of_ge hd.le) hclose
    · have hsame := h'.eq_fst t (show x ∈ Wᶜ from
        fun hw => hx' (subset_closure hw.1))
      exact hUbp hx (he.injective (hsame.symm.trans ((hL (t,x)).symm.trans (congrArg e hb))))
  · intro t x hzero
    by_contra hx
    change L (t,x) ∈ zeroSection n N at hzero
    have hd := hsepz _ (mem_image_of_mem f' hx) _ (mem_image_of_mem e hzero)
    have hclose := (hdist t x).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [← hL (t,x), dist_comm] at hclose
    exact (not_lt_of_ge hd.le) hclose

end JointGeometry.RelativeSmoothing
