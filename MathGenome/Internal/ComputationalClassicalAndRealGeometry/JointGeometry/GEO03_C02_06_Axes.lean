import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_06_Axes

namespace JointGeometry.CollineationAxes

open Projective RightChart
open scoped BigOperators

abbrev axisVector := @CollineationAxesSpec.axisVector
abbrev coordinateFrame := @CollineationAxesSpec.coordinateFrame

section Incidence

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem pointSet_injective : Function.Injective (pointSet (K := F) (V := V)) :=
  fun U W h => le_antisymm ((pointSet_subset_iff U W).mp h.le)
    ((pointSet_subset_iff W U).mp h.ge)

private theorem pointSet_point (p : Projectivization F V) [FiniteDimensional F V] :
    pointSet p.submodule = {p} := by
  ext q
  change q.submodule ≤ p.submodule ↔ q = p
  constructor
  · intro h
    apply Projectivization.submodule_injective
    exact Submodule.eq_of_le_of_finrank_le h (by simp [Projectivization.finrank_submodule])
  · rintro rfl
    exact le_rfl

theorem projectivity_collineation : CollineationAxesSpec.projectivityCollineation := by
  intro F V _ _ _ g hg
  obtain ⟨e, he⟩ := hg
  intro L hL
  refine ⟨L.map e.toLinearMap, (coordinate_incidence e L).1.mpr hL, ?_⟩
  ext q
  obtain ⟨p, rfl⟩ := g.surjective q
  rw [Set.mem_image, ← he]
  exact ⟨fun ⟨x, hx, hxg⟩ => (coordinate_incidence e L).2 p |>.mpr
      ((projectivity_bijective e).injective hxg ▸ hx),
    fun hp => ⟨p, (coordinate_incidence e L).2 p |>.mp hp, rfl⟩⟩

/-- A collineation maps the joining line of two distinct points to the joining line of their images. -/
theorem image_join_points [FiniteDimensional F V]
    {f : Projectivization F V ≃ Projectivization F V} (hf : IsCollineation f)
    {p q : Projectivization F V} (hpq : p ≠ q) :
    f '' pointSet (p.submodule ⊔ q.submodule) =
      pointSet ((f p).submodule ⊔ (f q).submodule) := by
  obtain ⟨L, hL, h⟩ := hf _ (line_through_points p q hpq).1
  change f '' pointSet (p.submodule ⊔ q.submodule) = pointSet L at h
  have hp : f p ∈ pointSet L := by
    rw [← h]
    exact Set.mem_image_of_mem f (show p.submodule ≤ p.submodule ⊔ q.submodule from le_sup_left)
  have hq : f q ∈ pointSet L := by
    rw [← h]
    exact Set.mem_image_of_mem f (show q.submodule ≤ p.submodule ⊔ q.submodule from le_sup_right)
  have hr := (line_through_points (f p) (f q) (fun he => hpq (f.injective he))).1
  have he : (f p).submodule ⊔ (f q).submodule = L :=
    Submodule.eq_of_le_of_finrank_le (sup_le hp hq) (by
      change Module.finrank F _ = 2 at hL hr
      rw [hL, hr])
  rw [he, h]

private theorem two_points_on_line [FiniteDimensional F V] (L : Submodule F V) (hL : IsLine L) :
    ∃ p q : Projectivization F V, p ≠ q ∧ L = p.submodule ⊔ q.submodule := by
  change Module.finrank F L = 2 at hL
  have hLne : L ≠ ⊥ := by
    intro h
    have hz : Module.finrank F L = 0 := h.symm ▸ finrank_bot F V
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
  let p := Projectivization.mk F v hv0
  have hp : p.submodule ≤ L := (mem_pointSet_mk L v hv0).mpr hv
  have hn : ¬ L ≤ p.submodule := by
    intro h
    have hh := Submodule.finrank_mono h
    rw [hL, Projectivization.finrank_submodule] at hh
    omega
  obtain ⟨w, hw, hwp⟩ := Set.not_subset.mp hn
  have hw0 : w ≠ 0 := fun he => hwp (he ▸ p.submodule.zero_mem)
  let q := Projectivization.mk F w hw0
  have hq : q.submodule ≤ L := (mem_pointSet_mk L w hw0).mpr hw
  have hpq : p ≠ q := by
    intro h
    have hle : q.submodule ≤ p.submodule := (congrArg Projectivization.submodule h.symm).le
    exact hwp ((mem_pointSet_mk p.submodule w hw0).mp hle)
  refine ⟨p, q, hpq, (Submodule.eq_of_le_of_finrank_le (sup_le hp hq) ?_).symm⟩
  have h := (line_through_points p q hpq).1
  change Module.finrank F _ = 2 at h
  rw [h, hL]

theorem inverse_collineation : CollineationAxesSpec.inverseCollineation := by
  intro F V _ _ _ _ f hf L hL
  obtain ⟨p, q, hpq, rfl⟩ := two_points_on_line L hL
  have hne : f.symm p ≠ f.symm q := fun h => hpq (f.symm.injective h)
  refine ⟨(f.symm p).submodule ⊔ (f.symm q).submodule,
    (line_through_points _ _ hne).1, ?_⟩
  have h := image_join_points hf hne
  have hcomp : (f.symm : _ → _) ∘ f = id := funext f.symm_apply_apply
  simpa only [Equiv.apply_symm_apply, ← Set.image_comp, hcomp, Set.image_id] using
    (congrArg (Set.image f.symm) h).symm

private theorem preimage_subspace [FiniteDimensional F V]
    {f : Projectivization F V ≃ Projectivization F V} (hf : IsCollineation f)
    (U : Submodule F V) : ∃ W : Submodule F V, f ⁻¹' pointSet U = pointSet W := by
  let W : Submodule F V := {
    carrier := {v | ∀ hv : v ≠ 0, f (Projectivization.mk F v hv) ∈ pointSet U}
    zero_mem' := fun h => (h rfl).elim
    add_mem' := by
      intro v w hv hw ht
      by_cases hv0 : v = 0
      · subst v
        simpa only [zero_add] using hw (by simpa only [zero_add] using ht)
      by_cases hw0 : w = 0
      · subst w
        simpa only [add_zero] using hv (by simpa only [add_zero] using ht)
      let p := Projectivization.mk F v hv0
      let q := Projectivization.mk F w hw0
      have hvp : v ∈ p.submodule := (mem_pointSet_mk _ _ _).mp
        (show p.submodule ≤ p.submodule from le_rfl)
      have hwq : w ∈ q.submodule := (mem_pointSet_mk _ _ _).mp
        (show q.submodule ≤ q.submodule from le_rfl)
      by_cases he : p = q
      · have hsum := p.submodule.add_mem hvp (he.symm ▸ hwq)
        have hm := (mem_pointSet_mk p.submodule _ ht).mpr hsum
        rw [pointSet_point] at hm
        rw [Set.mem_singleton_iff.mp hm]
        exact hv hv0
      · have hsum := (p.submodule ⊔ q.submodule).add_mem
          (le_sup_left (b := q.submodule) hvp) (le_sup_right (a := p.submodule) hwq)
        have hm := Set.mem_image_of_mem f ((mem_pointSet_mk _ _ ht).mpr hsum)
        rw [image_join_points hf he] at hm
        exact (pointSet_subset_iff _ _).mpr (sup_le (hv hv0) (hw hw0)) hm
    smul_mem' := by
      intro a v hv ht
      have hv0 : v ≠ 0 := fun he => ht (by simp [he])
      let p := Projectivization.mk F v hv0
      have hvp : v ∈ p.submodule := (mem_pointSet_mk _ _ _).mp
        (show p.submodule ≤ p.submodule from le_rfl)
      have he := (mem_pointSet_mk p.submodule _ ht).mpr (p.submodule.smul_mem a hvp)
      rw [pointSet_point] at he
      rw [Set.mem_singleton_iff.mp he]
      exact hv hv0 }
  refine ⟨W, ?_⟩
  ext p
  induction p using Projectivization.ind with
  | h v hv =>
    rw [mem_pointSet_mk]
    exact ⟨fun h _ => h, fun h => h hv⟩

theorem subspaces_preserved : CollineationAxesSpec.subspacesPreserved := by
  classical
  intro F V _ _ _ _ f hf
  have hImage (U : Submodule F V) :
      ∃ W : Submodule F V, f '' pointSet U = pointSet W := by
    rw [Equiv.image_eq_preimage_symm]
    exact preimage_subspace (inverse_collineation hf) U
  choose e he using hImage
  have hord (U W : Submodule F V) : e U ≤ e W ↔ U ≤ W := by
    rw [← pointSet_subset_iff, ← he, ← he, Set.image_subset_image_iff f.injective,
      pointSet_subset_iff]
  have hinj : Function.Injective e := fun U W h =>
    le_antisymm ((hord U W).mp h.le) ((hord W U).mp h.ge)
  have hsurj : Function.Surjective e := by
    intro W
    obtain ⟨U, hU⟩ := preimage_subspace hf W
    refine ⟨U, pointSet_injective ?_⟩
    rw [← he, ← hU, Set.image_preimage_eq _ f.surjective]
  exact ⟨{ Equiv.ofBijective e ⟨hinj, hsurj⟩ with map_rel_iff' := hord _ _ }, he⟩

private theorem subspace_orderIso_point [FiniteDimensional F V]
    {f : Projectivization F V ≃ Projectivization F V} {e : Submodule F V ≃o Submodule F V}
    (he : ∀ U, f '' pointSet U = pointSet (e U)) (p : Projectivization F V) :
    e p.submodule = (f p).submodule := by
  apply pointSet_injective
  rw [← he, pointSet_point, pointSet_point, Set.image_singleton]

theorem generated_joins_preserved : CollineationAxesSpec.generatedJoinsPreserved := by
  intro F V _ _ _ _ f hf S
  obtain ⟨e, he⟩ := subspaces_preserved hf
  rw [he, map_iSup]
  simp only [subspace_orderIso_point he]

theorem frames_preserved : CollineationAxesSpec.framesPreserved := by
  intro F V _ _ _ _ n f p hf hp
  obtain ⟨e, he⟩ := subspaces_preserved hf
  refine ⟨hp.1, hp.2.1, fun i => ?_⟩
  rw [Projectivization.independent_iff_iSupIndep]
  have h := (Projectivization.independent_iff_iSupIndep.mp (hp.2.2 i)).map_orderIso e
  have hh : (e ∘ fun j => (p (i j)).submodule) =
      (fun j => (f (p (i j))).submodule) := funext (fun j => subspace_orderIso_point he (p (i j)))
  exact hh ▸ h

end Incidence

section Coordinates

variable {F : Type*} [Field F] {n : ℕ}

local notation "T" => (Fin n → F)
local notation "P" => Projectivization F (F × T)

private def frameVector (F : Type*) [Field F] (n : ℕ) : Fin (n + 2) → F × (Fin n → F) :=
  Fin.lastCases (1, fun _ => 1) (Fin.cases (1, 0) (fun i => (0, axisVector i)))

private theorem frameVector_ne_zero (i : Fin (n + 2)) : frameVector F n i ≠ 0 := by
  cases i using Fin.lastCases with
  | last =>
    intro h
    exact one_ne_zero (by simpa only [frameVector, Fin.lastCases_last,
      Fin.lastCases_castSucc, Fin.cases_zero, Prod.fst_zero] using congrArg Prod.fst h)
  | cast i =>
    cases i using Fin.cases with
    | zero =>
      intro h
      exact one_ne_zero (by simpa only [frameVector, Fin.lastCases_last,
      Fin.lastCases_castSucc, Fin.cases_zero, Prod.fst_zero] using congrArg Prod.fst h)
    | succ i =>
      intro h
      exact CollineationAxesSpec.axisVector_ne_zero i (by simpa only [frameVector,
        Fin.lastCases_castSucc, Fin.cases_succ, Prod.snd_zero] using congrArg Prod.snd h)

private theorem coordinateFrame_mk (i : Fin (n + 2)) :
    coordinateFrame (F := F) n i = Projectivization.mk F (frameVector F n i) (frameVector_ne_zero i) := by
  cases i using Fin.lastCases with
  | last => simp only [coordinateFrame, CollineationAxesSpec.coordinateFrame, frameVector,
      Fin.lastCases_last]; rfl
  | cast i => cases i using Fin.cases <;>
      (simp only [coordinateFrame, CollineationAxesSpec.coordinateFrame, frameVector,
        Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ]; rfl)

@[simp] theorem coordinateFrame_origin :
    coordinateFrame (F := F) n (Fin.castSucc 0) = finitePoint 0 := by
  simp only [coordinateFrame, CollineationAxesSpec.coordinateFrame, Fin.lastCases_castSucc,
    Fin.cases_zero]

@[simp] theorem coordinateFrame_axis (i : Fin n) :
    coordinateFrame (F := F) n i.succ.castSucc =
      idealPoint (axisVector i) (CollineationAxesSpec.axisVector_ne_zero i) := by
  simp only [coordinateFrame, CollineationAxesSpec.coordinateFrame, Fin.lastCases_castSucc,
    Fin.cases_succ]

@[simp] theorem coordinateFrame_unit :
    coordinateFrame (F := F) n (Fin.last (n + 1)) = finitePoint (fun _ => 1) := by
  simp only [coordinateFrame, CollineationAxesSpec.coordinateFrame, Fin.lastCases_last]

private def homogeneousCoord (k : Fin (n + 1)) : (F × T) →ₗ[F] F :=
  Fin.cases (LinearMap.fst F F T)
    (fun i => (LinearMap.proj i).comp (LinearMap.snd F F T)) k

private theorem homogeneousCoord_frameVector (k : Fin (n + 1)) (i : Fin (n + 2)) :
    homogeneousCoord k (frameVector F n i) =
      (if i = k.castSucc then 1 else 0) + (if i = Fin.last (n + 1) then 1 else 0) := by
  cases i using Fin.lastCases with
  | last =>
    simp only [frameVector, Fin.lastCases_last, (Fin.castSucc_ne_last k).symm, ite_false,
      ite_true, zero_add]
    cases k using Fin.cases <;> simp [homogeneousCoord]
  | cast i =>
    simp only [frameVector, Fin.lastCases_castSucc, Fin.castSucc_ne_last, ite_false, add_zero,
      Fin.castSucc_inj]
    cases i using Fin.cases <;> cases k using Fin.cases <;>
      simp [homogeneousCoord, CollineationAxesSpec.axisVector, Pi.single_apply, eq_comm]

theorem coordinate_frame_isFrame : CollineationAxesSpec.coordinateFrameIsFrame := by
  classical
  intro F _ n hn
  refine ⟨hn, by rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Nat.add_comm], ?_⟩
  intro j
  have hli : LinearIndependent F (frameVector F n ∘ j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hcoord (k : Fin (n + 1)) :
        (∑ b, if j b = k.castSucc then c b else 0) +
          (∑ b, if j b = Fin.last (n + 1) then c b else 0) = 0 := by
      have h := congrArg (homogeneousCoord (F := F) k) hc
      simpa only [map_sum, map_smul, map_zero, Function.comp_apply,
        homogeneousCoord_frameVector, smul_add, smul_ite, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib] using h
    have hnot : ¬ Function.Surjective j := by
      intro h
      have hh := Fintype.card_le_of_surjective j h
      simp only [Fintype.card_fin] at hh
      omega
    have hmiss : ∃ m, ∀ b, j b ≠ m := by
      simpa only [Function.Surjective, not_forall, not_exists] using hnot
    obtain ⟨m, hm⟩ := hmiss
    -- An omitted coordinate forces the coefficient of the all-ones vector to vanish.
    have hlast : (∑ b, if j b = Fin.last (n + 1) then c b else 0) = 0 := by
      cases m using Fin.lastCases with
      | last => simp [fun b => hm b]
      | cast k => simpa [fun b => hm b] using hcoord k
    cases ha : j a using Fin.lastCases with
    | last =>
      rw [Finset.sum_eq_single a] at hlast
      · simpa [ha] using hlast
      · intro b _ hba
        simp [show j b ≠ Fin.last (n + 1) from fun h => hba (j.injective (h.trans ha.symm))]
      · simp
    | cast k =>
      have hk := hcoord k
      rw [hlast, add_zero, Finset.sum_eq_single a] at hk
      · simpa [ha] using hk
      · intro b _ hba
        simp [show j b ≠ k.castSucc from fun h => hba (j.injective (h.trans ha.symm))]
      · simp
  have hp := Projectivization.Independent.mk (frameVector F n ∘ j)
    (fun i => frameVector_ne_zero (j i)) hli
  change Projectivization.Independent (fun i => coordinateFrame (F := F) n (j i))
  simpa only [Function.comp_apply, ← coordinateFrame_mk] using hp

theorem unique_normalization : CollineationAxesSpec.uniqueNormalization := by
  intro F _ n hn f hf
  have hframe := coordinate_frame_isFrame (F := F) (n := n) (by omega)
  exact unique_frame_projectivity (frames_preserved hf hframe) hframe

private theorem infinity_eq_axis_join :
    (infinity : Submodule F (F × T)) =
      ⨆ i : Fin n, (idealPoint (K := F) (axisVector i)
        (CollineationAxesSpec.axisVector_ne_zero i)).submodule := by
  let E (i : Fin n) : P :=
    idealPoint (axisVector i) (CollineationAxesSpec.axisVector_ne_zero i)
  change infinity = ⨆ i, (E i).submodule
  have haxis (i : Fin n) : (E i).submodule = Submodule.span F {(0, axisVector i)} :=
    Projectivization.submodule_mk _ _
  apply le_antisymm
  · rintro ⟨a, x⟩ ha
    change a = 0 at ha
    subst a
    have hsum : (∑ i : Fin n, x i • ((0 : F), axisVector i)) = (0, x) := by
      let ι := LinearMap.inr F F T
      change (∑ i, x i • ι (axisVector i)) = ι x
      simp_rw [← map_smul, ← map_sum]
      exact congrArg ι (pi_eq_sum_univ' x).symm
    rw [← hsum]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (le_iSup
      (fun k => (E k).submodule) i (by rw [haxis]; exact Submodule.subset_span (by simp))))
  · refine iSup_le fun i => ?_
    rw [haxis, Submodule.span_singleton_le_iff_mem]
    rfl

/-- The closure of an affine line joins its finite base point to its ideal direction. -/
theorem lineClosure_eq_join (x v : T) (hv : v ≠ 0) :
    lineClosure (K := F) x v = (finitePoint (K := F) x).submodule ⊔
      (idealPoint (K := F) v hv).submodule := by
  change Submodule.span F {((1 : F), x), (0, v)} =
    (Projectivization.mk F ((1 : F), x) _).submodule ⊔
    (Projectivization.mk F ((0 : F), v) _).submodule
  rw [Projectivization.submodule_mk, Projectivization.submodule_mk, Submodule.span_insert]

private theorem coordinate_update_on_axis (x : T) (i : Fin n) (t : F) :
    Function.update x i t ∈ affineLine (K := F) x (axisVector i) := by
  refine ⟨t - x i, funext fun k => ?_⟩
  by_cases hk : k = i
  · subst k
    simp [CollineationAxesSpec.axisVector, add_sub_cancel]
  · simp [Function.update_of_ne hk, CollineationAxesSpec.axisVector, Ne.symm hk]

theorem normalized_coordinates : CollineationAxesSpec.normalizedCoordinates := by
  classical
  intro F _ n _ f hf hfix
  let E (i : Fin n) : Projectivization F (F × (Fin n → F)) :=
    idealPoint (axisVector i) (CollineationAxesSpec.axisVector_ne_zero i)
  change ∀ i, f (coordinateFrame (F := F) n i) = coordinateFrame n i at hfix
  have hE (i : Fin n) : f (E i) = E i := by
    simpa only [coordinateFrame_axis, E] using hfix i.succ.castSucc
  obtain ⟨e, he⟩ := subspaces_preserved hf
  have hinfinity : f '' pointSet (infinity : Submodule F (F × (Fin n → F))) = pointSet infinity := by
    rw [he, infinity_eq_axis_join, map_iSup]
    change pointSet (⨆ i, e (E i).submodule) = pointSet (⨆ i, (E i).submodule)
    simp only [subspace_orderIso_point he, hE]
  have hmInfinity (p : Projectivization F (F × (Fin n → F))) :
      f p ∈ pointSet (infinity : Submodule F (F × (Fin n → F))) ↔ p ∈ pointSet infinity := by
    nth_rw 1 [← hinfinity]
    exact ⟨fun ⟨q, hq, heq⟩ => f.injective heq ▸ hq, Set.mem_image_of_mem f⟩
  obtain ⟨hinj, hrange⟩ := finite_chart F (Fin n → F)
  have hfinite (x : Fin n → F) : finitePoint (K := F) x ∉ pointSet infinity := by
    have h := Set.mem_range_self (f := finitePoint (K := F)) x
    rwa [hrange] at h
  have hg (x : Fin n → F) : ∃ y : Fin n → F, finitePoint (K := F) y = f (finitePoint x) := by
    change f (finitePoint x) ∈ Set.range (finitePoint (K := F))
    rw [hrange]
    exact fun h => hfinite x ((hmInfinity _).mp h)
  choose g hg using hg
  have hgBij : Function.Bijective g := by
    refine ⟨fun x y h => hinj (f.injective ?_), ?_⟩
    · rw [← hg, ← hg, h]
    · intro y
      have hx : f.symm (finitePoint (K := F) y) ∈ Set.range (finitePoint (K := F)) := by
        rw [hrange]
        exact fun h => hfinite y (by simpa using (hmInfinity _).mpr h)
      obtain ⟨x, hx⟩ := hx
      exact ⟨x, hinj (by rw [hg, hx, Equiv.apply_symm_apply])⟩
  have g0 : g 0 = 0 := hinj ((hg 0).trans (by simpa only [coordinateFrame_origin] using hfix (Fin.castSucc 0)))
  have g1 : g (fun _ => 1) = (fun _ => 1) :=
    hinj ((hg _).trans (by simpa only [coordinateFrame_unit] using hfix (Fin.last (n + 1))))
  have hupdate (x : Fin n → F) (i j : Fin n) (t : F) (hji : j ≠ i) :
      g (Function.update x i t) j = g x j := by
    have hEInfinity : E i ∈ pointSet (infinity : Submodule F (F × (Fin n → F))) :=
      (ideal_exhaustion (E i)).mpr ⟨axisVector i, CollineationAxesSpec.axisVector_ne_zero i, rfl⟩
    have hne : finitePoint (K := F) x ≠ E i := fun h => hfinite x (h.symm ▸ hEInfinity)
    have hline := image_join_points hf hne
    rw [← hg, hE] at hline
    change f '' pointSet ((finitePoint (K := F) x).submodule ⊔ (E i).submodule) =
      pointSet ((finitePoint (K := F) (g x)).submodule ⊔ (E i).submodule) at hline
    rw [← lineClosure_eq_join, ← lineClosure_eq_join] at hline
    have hmem := coordinate_update_on_axis x i t
    rw [← trace_lineClosure] at hmem
    change finitePoint (K := F) (Function.update x i t) ∈ pointSet _ at hmem
    have hmem' := Set.mem_image_of_mem f hmem
    rw [hline, ← hg] at hmem'
    change g (Function.update x i t) ∈ trace (lineClosure (K := F) (g x) (axisVector i)) at hmem'
    rw [trace_lineClosure] at hmem'
    obtain ⟨a, ha⟩ := hmem'
    simpa [CollineationAxesSpec.axisVector, Pi.single_apply, Ne.symm hji] using congrFun ha j
  let σ (i : Fin n) (t : F) : F := g (Pi.single i t) i
  -- Replace the coordinates other than i one at a time.
  have hcoord (x : Fin n → F) (i : Fin n) : g x i = σ i (x i) := by
    let y : (Fin n → F) := Pi.single i (x i)
    let patch (s : Finset (Fin n)) : (Fin n → F) := fun j => if j ∈ s then x j else y j
    have hpatch (s : Finset (Fin n)) : g (patch s) i = g y i := by
      induction s using Finset.induction_on with
      | empty => simp [patch]
      | insert j s _ ih =>
        by_cases hji : j = i
        · subst j
          have hp : patch (insert i s) = patch s := by
            funext k
            by_cases hk : k = i
            · subst k
              simp [patch, y]
            · simp [patch, hk]
          rwa [hp]
        · have hp : patch (insert j s) = Function.update (patch s) j (x j) := by
            funext k
            by_cases hk : k = j
            · subst k
              simp [patch]
            · simp [patch, hk]
          rw [hp, hupdate _ _ _ _ (Ne.symm hji), ih]
    simpa [patch, σ, y] using hpatch Finset.univ
  have hσ (i : Fin n) : Function.Bijective (σ i) := by
    constructor
    · intro a b hab
      have hh : g (Pi.single i a) = g (Pi.single i b) := by
        funext j
        by_cases hji : j = i
        · subst j
          exact hab
        · rw [hcoord, hcoord]
          simp [Ne.symm hji]
      simpa using congrFun (hgBij.injective hh) i
    · intro a
      obtain ⟨x, hx⟩ := hgBij.surjective (Pi.single i a)
      exact ⟨x i, by simpa [hx] using (hcoord x i).symm⟩
  refine ⟨hinfinity, fun i => Equiv.ofBijective (σ i) (hσ i), fun i => ?_, fun x => ?_⟩
  · exact ⟨by simpa [g0] using (hcoord 0 i).symm, by simpa [g1] using (hcoord (fun _ => 1) i).symm⟩
  · rw [← hg x]
    exact congrArg (finitePoint (K := F)) (funext (hcoord x))

end Coordinates

end JointGeometry.CollineationAxes
