import Mathlib.Data.Fintype.Prod
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CubeSubstitution
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

noncomputable section
namespace JointFoundations.FND08
universe w
namespace CubeDeformation
variable {n : ℕ} {I J : Type w} [Finite I] [Finite J]

abbrev Test (n : ℕ) (I : Type w) :=
  Option ((I × Fin n) ⊕ {p : I × I // p.1 ≠ p.2})

def gap : Test n I → CubeConfigurations n I → ℝ
  | none, _ => 1
  | some (.inl (i,j)), c => min (c.val i j) (1 - c.val i j)
  | some (.inr p), c => dist (c.val p.val.1) (c.val p.val.2)

def clearance (c : CubeConfigurations n I) : ℝ :=
  letI := Fintype.ofFinite I
  letI := Classical.decEq I
  Finset.univ.inf' Finset.univ_nonempty (fun a => gap a c)

def δ (c : CubeConfigurations n I) := clearance c / 4

theorem continuous_delta : Continuous (δ (n := n) (I := I)) := by
  apply Continuous.div_const
  classical
  let _ := Fintype.ofFinite I
  apply Continuous.finset_inf'_apply (f := gap (n := n) (I := I)) Finset.univ_nonempty
  have ev (i : I) : Continuous (fun c : CubeConfigurations n I => c.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  rintro (_ | (⟨i,j⟩ | p)) _
  · exact continuous_const
  · have h := (continuous_apply j).comp (ev i)
    exact h.min (continuous_const.sub h)
  · exact (ev p.val.1).dist (ev p.val.2)

theorem delta_pos (c : CubeConfigurations n I) : 0 < δ c := by
  apply div_pos _ (by norm_num : (0:ℝ) < 4)
  classical
  let _ := Fintype.ofFinite I
  unfold clearance
  apply (Finset.lt_inf'_iff _).2
  rintro (_ | (⟨i,j⟩ | p)) _
  · exact zero_lt_one
  · exact lt_min (c.property.1 i j).1 (sub_pos.mpr (c.property.1 i j).2)
  · exact dist_pos.mpr (c.property.2.ne p.property)

theorem bound (c : CubeConfigurations n I) (a : Test n I) : clearance c ≤ gap a c := by
  classical
  let _ := Fintype.ofFinite I
  unfold clearance
  exact Finset.inf'_le _ (Finset.mem_univ a)

theorem clearance_le (e : J ≃ I) (c : CubeConfigurations n I) :
    clearance c ≤ clearance (configReindex e c) := by
  classical
  let _ := Fintype.ofFinite I
  unfold clearance
  apply (Finset.le_inf'_iff _ _).2
  rintro (_ | (⟨i,j⟩ | p)) _
  · exact bound c none
  · exact bound c (some (.inl (e i,j)))
  · exact bound c (some (.inr ⟨(e p.val.1,e p.val.2),e.injective.ne p.property⟩))

theorem delta_reindex (e : J ≃ I) (c : CubeConfigurations n I) :
    δ (configReindex e c) = δ c := by
  have h := clearance_le e.symm (configReindex e c)
  rw [configReindex_trans, Equiv.symm_trans_self, configReindex_refl] at h
  exact congrArg (· / 4) (le_antisymm h (clearance_le e c))

def standard (c : CubeConfigurations n I) : LittleCubes n I := by
  have hd := delta_pos c
  refine ⟨fun i j => (c.val i j - δ c, c.val i j + δ c), ?_, ?_⟩
  · intro i j
    have h : 4 * δ c ≤ min (c.val i j) (1 - c.val i j) := by
      unfold δ
      rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact bound c (some (.inl (i,j)))
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
    dsimp
    constructor
    · linarith
    constructor <;> linarith
  · intro i k hik x hi hk
    have h : clearance c ≤ dist (c.val i) (c.val k) :=
      bound c (some (.inr ⟨(i,k),hik⟩))
    apply (not_lt_of_ge h)
    have he : clearance c = 4 * δ c := by unfold δ; ring
    rw [he, dist_pi_lt_iff (by linarith : 0 < 4 * δ c)]
    intro j
    obtain ⟨a,b⟩ := hi j
    obtain ⟨d,f⟩ := hk j
    dsimp at a b d f
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

theorem continuous_standard : Continuous (standard (n := n) (I := I)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h : Continuous (fun c : CubeConfigurations n I => c.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact (h.sub continuous_delta).prodMk (h.add continuous_delta)

theorem centers_standard (c : CubeConfigurations n I) : cubeCenters (standard c) = c := by
  apply Subtype.ext
  funext i j
  change (c.val i j - δ c + (c.val i j + δ c)) / 2 = c.val i j
  ring

theorem standard_reindex (e : J ≃ I) (c : CubeConfigurations n I) :
    standard (configReindex e c) = cubeReindex e (standard c) := by
  apply Subtype.ext
  funext i j
  change (c.val (e i) j - δ (configReindex e c), c.val (e i) j + δ (configReindex e c)) =
    (c.val (e i) j - δ c, c.val (e i) j + δ c)
  rw [delta_reindex]

def radius (b : LittleCubes n I) (i : I) (j : Fin n) :=
  ((b.val i j).2 - (b.val i j).1) / 2

theorem radius_standard (c : CubeConfigurations n I) (i : I) (j : Fin n) :
    radius (standard c) i j = δ c := by
  change (c.val i j + δ c - (c.val i j - δ c)) / 2 = δ c
  ring

/-- The two positive parts activate on opposite halves of the interval. -/
def interpolate (t r d : ℝ) :=
  min r d + max (1 - 2*t) 0 * (r - min r d) + max (2*t - 1) 0 * (d - min r d)

theorem first (t : unitInterval) (ht : 2 * t.val ≤ 1) (r d : ℝ) :
    interpolate t r d ≤ r := by
  unfold interpolate
  rw [max_eq_left (by linarith : 0 ≤ 1 - 2*t.val),
    max_eq_right (by linarith : 2*t.val - 1 ≤ 0), zero_mul, add_zero]
  have h := mul_le_mul_of_nonneg_right (show 1 - 2*t.val ≤ 1 by linarith [t.property.1])
    (sub_nonneg.mpr (min_le_left r d))
  linarith

theorem second (t : unitInterval) (ht : 1 ≤ 2 * t.val) (r d : ℝ) :
    interpolate t r d ≤ d := by
  unfold interpolate
  rw [max_eq_right (by linarith : 1 - 2*t.val ≤ 0),
    max_eq_left (by linarith : 0 ≤ 2*t.val - 1), zero_mul, add_zero]
  have h := mul_le_mul_of_nonneg_right (show 2*t.val - 1 ≤ 1 by linarith [t.property.2])
    (sub_nonneg.mpr (min_le_right r d))
  linarith

def width (t : unitInterval) (b : LittleCubes n I) (i : I) (j : Fin n) :=
  interpolate t (radius b i j) (δ (cubeCenters b))

theorem width_pos (t : unitInterval) (b : LittleCubes n I) (i : I) (j : Fin n) :
    0 < width t b i j := by
  have hr : 0 < radius b i j := half_pos (sub_pos.mpr (b.property.1 i j).2.1)
  unfold width interpolate
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (lt_min hr (delta_pos _)) (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (min_le_left _ _))))
    (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (min_le_right _ _)))

def deform (p : unitInterval × LittleCubes n I) : LittleCubes n I := by
  let t := p.1
  let b := p.2
  let c := cubeCenters b
  let f := fun i j => (c.val i j - width t b i j, c.val i j + width t b i j)
  have container : ∃ B : LittleCubes n I, cubeCenters B = c ∧
      ∀ i j, width t b i j ≤ radius B i j := by
    rcases le_total (2 * t.val) 1 with h | h
    · exact ⟨b,rfl,fun i j => first t h _ _⟩
    · refine ⟨standard c, centers_standard _, fun i j => ?_⟩
      rw [radius_standard]
      exact second t h _ _
  refine ⟨f, ?_⟩
  obtain ⟨B,hB,h⟩ := container
  have inc (i : I) (j : Fin n) :
      (B.val i j).1 ≤ (f i j).1 ∧ (f i j).2 ≤ (B.val i j).2 := by
    have he : ((B.val i j).1 + (B.val i j).2) / 2 = c.val i j :=
      congrArg (fun z : CubeConfigurations n I => z.val i j) hB
    have hw := h i j
    unfold radius at hw
    dsimp only [f]
    constructor <;> linarith
  constructor
  · intro i j
    refine ⟨(B.property.1 i j).1.trans (inc i j).1, ?_,
      (inc i j).2.trans (B.property.1 i j).2.2⟩
    dsimp only [f]
    linarith [width_pos t b i j]
  · have sub (i : I) : boxInterior (f i) ⊆ boxInterior (B.val i) :=
      fun _ hx j => ⟨(inc i j).1.trans_lt (hx j).1, (hx j).2.trans_le (inc i j).2⟩
    exact fun i k hik x hi hk => B.property.2 i k hik x (sub i hi) (sub k hk)

theorem continuous_deform : Continuous (deform (n := n) (I := I)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  let X := unitInterval × LittleCubes n I
  have he : Continuous (fun p : X => p.2.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd))
  have hr : Continuous (fun p : X => radius p.2 i j) := (he.snd.sub he.fst).div_const 2
  have hc : Continuous (fun p : X => (cubeCenters p.2).val i j) :=
    (he.fst.add he.snd).div_const 2
  have hd : Continuous (fun p : X => δ (cubeCenters p.2)) :=
    continuous_delta.comp (continuous_cubeCenters.comp continuous_snd)
  have ht : Continuous (fun p : X => 2 * p.1.val) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have hm := hr.min hd
  have hw : Continuous (fun p : X => width p.1 p.2 i j) :=
    (hm.add (((continuous_const.sub ht).max continuous_const).mul (hr.sub hm))).add
      (((ht.sub continuous_const).max continuous_const).mul (hd.sub hm))
  exact (hc.sub hw).prodMk (hc.add hw)

theorem deform_coord (t : unitInterval) (b : LittleCubes n I) (i : I) (j : Fin n) :
    (deform (t,b)).val i j =
      ((cubeCenters b).val i j - width t b i j, (cubeCenters b).val i j + width t b i j) := rfl

theorem deform_start (b : LittleCubes n I) : deform (0,b) = b := by
  apply Subtype.ext
  funext i j
  have hw : width 0 b i j = radius b i j := by
    unfold width interpolate
    norm_num
  rw [deform_coord, hw]
  apply Prod.ext <;> dsimp [radius, cubeCenters, Specs.JointFoundations.FND08.cubeCenters] <;> ring

theorem deform_end (b : LittleCubes n I) : deform (1,b) = standard (cubeCenters b) := by
  apply Subtype.ext
  funext i j
  have hw : width 1 b i j = δ (cubeCenters b) := by
    unfold width interpolate
    norm_num
  rw [deform_coord, hw]
  rfl

theorem deform_fixed (t : unitInterval) (c : CubeConfigurations n I) :
    deform (t,standard c) = standard c := by
  apply Subtype.ext
  funext i j
  have hw : width t (standard c) i j = δ c := by
    simp [width, radius_standard, centers_standard, interpolate]
  rw [deform_coord, hw, centers_standard]
  rfl

theorem centers_deform (t : unitInterval) (b : LittleCubes n I) :
    cubeCenters (deform (t,b)) = cubeCenters b := by
  apply Subtype.ext
  funext i j
  change ((deform (t,b) |>.val i j).1 + (deform (t,b) |>.val i j).2) / 2 =
    (cubeCenters b).val i j
  rw [deform_coord]
  dsimp only
  ring

theorem deform_reindex (e : J ≃ I) (t : unitInterval) (b : LittleCubes n I) :
    deform (t,cubeReindex e b) = cubeReindex e (deform (t,b)) := by
  apply Subtype.ext
  funext i j
  change (deform (t,cubeReindex e b)).val i j = (deform (t,b)).val (e i) j
  rw [deform_coord, deform_coord]
  unfold width
  rw [cubeCenters_reindex, delta_reindex]
  rfl

end CubeDeformation

open CubeDeformation in
theorem centersEquivariantEquivalence :
    Specs.JointFoundations.FND08.centersEquivariantEquivalenceType.{w} := by
  intro n _
  refine ⟨fun _ => standard, fun _ => deform, ?_, ?_⟩
  · intro I _
    exact ⟨continuous_cubeCenters, continuous_standard, continuous_deform,
      centers_standard, deform_start, deform_end, deform_fixed, centers_deform⟩
  · intro I J _ _ e
    exact ⟨cubeCenters_reindex e, standard_reindex e, deform_reindex e⟩

end JointFoundations.FND08
