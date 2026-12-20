import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Clifford
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinAction
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin
import Batteries.Tactic.OpenPrivate

noncomputable section

open scoped InnerProductSpace
open LinearAlgebraicGroups.Arithmetic.RealDefiniteSpinSpec

open private vectorUnit twists_reflection reflection_word wordUnits wordUnits_cons word_det
  word_twists pair_mem mem_spinSubgroup twists_mul twists_inv vector_injective Twists
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin

namespace Geo0702.Spin

open SpinActionSpec
open CliffordAlgebra (involute_ι involute_eq_of_mem_even)

private abbrev SphereVector (n : ℕ) := {u : V n // ‖u‖ = 1}

private def vectorUnitOf {n : ℕ} (u : SphereVector n) : (Cl n)ˣ :=
  unitVector n u.1 u.2

private def wordUnit {n : ℕ} (l : List (SphereVector n)) : (Cl n)ˣ :=
  (l.map vectorUnitOf).prod

private theorem wordUnit_val {n : ℕ} (l : List (SphereVector n)) :
    (wordUnit l : Cl n) = wordValue l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change ι n u.1 * (wordUnit l : Cl n) = ι n u.1 * wordValue l
    rw [ih]

private def negSphereVector {n : ℕ} (u : SphereVector n) : SphereVector n :=
  ⟨-u.1, by simp [u.2]⟩

private theorem vectorUnitOf_neg {n : ℕ} (u : SphereVector n) :
    vectorUnitOf (negSphereVector u) = (vectorUnitOf u)⁻¹ := by
  apply Units.ext
  change ι n (-u.1) = -ι n u.1
  exact map_neg _ _

private theorem unit_pair_mem {n : ℕ} (u v : SphereVector n) :
    vectorUnitOf u * vectorUnitOf v ∈ spinSubgroup n :=
  Subgroup.subset_closure ⟨u.1, v.1, u.2, v.2, rfl⟩

private theorem even_wordUnit_mem {n : ℕ} (l : List (SphereVector n)) (he : Even l.length) :
    wordUnit l ∈ spinSubgroup n := by
  induction l using List.twoStepInduction with
  | nil => exact one_mem _
  | singleton u => simp at he
  | cons_cons u v l ih _ =>
    have he' : Even l.length := by simpa [Nat.even_add, Nat.add_assoc] using he
    change vectorUnitOf u * (vectorUnitOf v * wordUnit l) ∈ spinSubgroup n
    rw [← mul_assoc]
    exact mul_mem (unit_pair_mem u v) (ih he')

theorem mem_spin_iff_even_word : MemSpinIffEvenWord := by
  intro n a
  constructor
  · intro ha
    change a ∈ Subgroup.closure (spinGenerators n) at ha
    suffices ∃ l : List (SphereVector n), Even l.length ∧ a = wordUnit l by
      obtain ⟨l, he, rfl⟩ := this
      exact ⟨l, he, wordUnit_val l⟩
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨u, v, hu, hv, h⟩ := ha
      exact ⟨[⟨u, hu⟩, ⟨v, hv⟩], by simp, Units.ext (by
        change (a : Cl n) = ι n u * (ι n v * 1)
        rw [mul_one, h])⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨l, hl, rfl⟩ := ha
      obtain ⟨k, hk, rfl⟩ := hb
      exact ⟨l ++ k, by simpa using hl.add hk, by simp [wordUnit, List.prod_append]⟩
    | inv a _ ha =>
      obtain ⟨l, he, rfl⟩ := ha
      refine ⟨(l.map negSphereVector).reverse, by simpa using he, ?_⟩
      simp [wordUnit, List.prod_inv_reverse, List.map_reverse, List.map_map,
        Function.comp_def, vectorUnitOf_neg]
  · rintro ⟨l, he, h⟩
    have ha : a = wordUnit l := Units.ext (h.trans (wordUnit_val l).symm)
    rw [ha]
    exact even_wordUnit_mem l he

private theorem q_eq_neg_norm_sq {n : ℕ} (u : V n) :
    quadraticForm n u = -(‖u‖ ^ 2) := by
  rw [quadraticForm_apply, real_inner_self_eq_norm_sq]

private theorem unit_q {n : ℕ} (u : V n) (hu : ‖u‖ = 1) :
    quadraticForm n u = -1 := by
  rw [q_eq_neg_norm_sq, hu]
  norm_num

private theorem q_definite (n : ℕ) : IsDefinite (quadraticForm n) := by
  right
  intro u hu
  rw [q_eq_neg_norm_sq]
  linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)]

private theorem negative_sign_sq : (-1 : ℝ) * (-1) = 1 := by norm_num

private theorem euclidean_inner {n : ℕ} (u v : V n) :
    ⟪u, v⟫_ℝ = (-1 / 2 : ℝ) * (quadraticForm n).polarBilin u v := by
  rw [QuadraticMap.polarBilin_apply_apply, quadraticForm_polar]
  ring

private theorem vectorUnit_eq {n : ℕ} (u : V n) (hu : ‖u‖ = 1) :
    vectorUnit (quadraticForm n) (-1) negative_sign_sq u (unit_q u hu) =
      unitVector n u hu :=
  Units.ext rfl

theorem reflection_action : ReflectionAction := by
  intro n u hu a ha v
  have hac : a = vectorUnit (quadraticForm n) (-1) negative_sign_sq u (unit_q u hu) :=
    Units.ext ha
  subst a
  have h := twists_reflection (quadraticForm n) (-1) negative_sign_sq euclidean_inner
    u (unit_q u hu) (x := v)
  change ι n ((ℝ ∙ u)ᗮ.reflection v) =
    CliffordAlgebra.involute (ι n u) * ι n v *
      ↑(vectorUnit (quadraticForm n) (-1) negative_sign_sq u (unit_q u hu))⁻¹ at h
  change ι n ((ℝ ∙ u)ᗮ.reflection v) = -(ι n u * ι n v *
    ↑(vectorUnit (quadraticForm n) (-1) negative_sign_sq u (unit_q u hu))⁻¹)
  simpa only [CliffordSpec.ι, involute_ι, neg_mul] using h

private theorem neg_one_unit_mem (n : ℕ) (hn : 2 ≤ n) :
    ∃ a ∈ spinSubgroup n, (a : Cl n) = -1 := by
  let i : Fin n := ⟨0, by omega⟩
  let u : V n := EuclideanSpace.basisFun (Fin n) ℝ i
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i
  refine ⟨vectorUnitOf ⟨u, hu⟩ * vectorUnitOf ⟨u, hu⟩, unit_pair_mem _ _, ?_⟩
  change ι n u * ι n u = -1
  rw [show ι n u * ι n u = algebraMap ℝ (Cl n) (quadraticForm n u) from
    CliffordAlgebra.ι_sq_scalar _ _, unit_q u hu, map_neg, map_one]

theorem neg_one_mem_spin : NegOneMemSpin := by
  intro n hn
  obtain ⟨a, ha, hv⟩ := neg_one_unit_mem n hn
  exact ⟨⟨a, ha⟩, hv⟩

private theorem spin_mem_points {n : ℕ} {a : (Cl n)ˣ} (ha : a ∈ spinSubgroup n) :
    a ∈ spinPoints (quadraticForm n) := by
  change a ∈ Subgroup.closure (spinGenerators n) at ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨u, v, hu, hv, h⟩ := ha
    have h' : a = unitVector n u hu * unitVector n v hv := Units.ext h
    rw [h', ← vectorUnit_eq u hu, ← vectorUnit_eq v hv]
    exact pair_mem (quadraticForm n) (-1) negative_sign_sq euclidean_inner
      u v (unit_q u hu) (unit_q v hv)
  | one => exact (mem_spinSubgroup (quadraticForm n) 1).mp (one_mem _)
  | mul a b _ _ ha hb =>
    exact (mem_spinSubgroup (quadraticForm n) _).mp
      (mul_mem ((mem_spinSubgroup (quadraticForm n) _).mpr ha)
        ((mem_spinSubgroup (quadraticForm n) _).mpr hb))
  | inv a _ ha =>
    exact (mem_spinSubgroup (quadraticForm n) _).mp
      (inv_mem ((mem_spinSubgroup (quadraticForm n) _).mpr ha))

private theorem wordUnits_mem_spin {n : ℕ} (l : List (V n))
    (hl : ∀ u ∈ l, quadraticForm n u = -1) (he : Even l.length) :
    wordUnits (quadraticForm n) (-1) negative_sign_sq l hl ∈ spinSubgroup n := by
  induction l using List.twoStepInduction with
  | nil => exact one_mem _
  | singleton u => simp at he
  | cons_cons u v l ih _ =>
    have hu : ‖u‖ = 1 := by
      have h := hl u (by simp)
      rw [q_eq_neg_norm_sq] at h
      nlinarith [norm_nonneg u]
    have hv : ‖v‖ = 1 := by
      have h := hl v (by simp)
      rw [q_eq_neg_norm_sq] at h
      nlinarith [norm_nonneg v]
    have he' : Even l.length := by simpa [Nat.even_add, Nat.add_assoc] using he
    rw [wordUnits_cons, wordUnits_cons, ← mul_assoc]
    have hpair :
        vectorUnit (quadraticForm n) (-1) negative_sign_sq u (unit_q u hu) *
          vectorUnit (quadraticForm n) (-1) negative_sign_sq v (unit_q v hv) ∈ spinSubgroup n := by
      rw [vectorUnit_eq u hu, vectorUnit_eq v hv]
      exact unit_pair_mem ⟨u, hu⟩ ⟨v, hv⟩
    exact mul_mem hpair (ih _ he')

theorem spinPoints_eq : SpinPointsEq := by
  intro n hn
  ext a
  change a ∈ spinSubgroup n ↔ a ∈ spinPoints (quadraticForm n)
  refine ⟨spin_mem_points, ?_⟩
  intro ha
  have action := LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin.vectorAction
    (quadraticForm n) (q_definite n)
  obtain ⟨g, hg, -⟩ := (action.1 a ha).1
  obtain ⟨hgq, hgdet, -⟩ := (action.1 a ha).2 g hg
  obtain ⟨l, hl, hgl⟩ := reflection_word (quadraticForm n) (-1) negative_sign_sq
    euclidean_inner g hgq
  rw [hgl, word_det (quadraticForm n) (-1) negative_sign_sq l hl] at hgdet
  have he := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hgdet
  let b := wordUnits (quadraticForm n) (-1) negative_sign_sq l hl
  have hb : b ∈ spinSubgroup n := wordUnits_mem_spin l hl he
  have hbp := spin_mem_points hb
  have hbt := word_twists (quadraticForm n) (-1) negative_sign_sq euclidean_inner l hl
  rw [← hgl] at hbt
  have hcp := (mem_spinSubgroup (quadraticForm n) _).mp
    (mul_mem ((mem_spinSubgroup (quadraticForm n) _).mpr ha)
      (inv_mem ((mem_spinSubgroup (quadraticForm n) _).mpr hbp)))
  change Twists (quadraticForm n) b g at hbt
  have hct := twists_mul (quadraticForm n) (a := a) (g := g) (fun x => by
    simpa only [involute_eq_of_mem_even ha.1] using hg x) (twists_inv (quadraticForm n) hbt)
  rw [mul_inv_cancel] at hct
  have hca : Acts (quadraticForm n) (a * b⁻¹) 1 := fun x => by
    simpa only [involute_eq_of_mem_even hcp.1] using hct x
  have hval := ((action.1 _ hcp).2 1 hca).2.2.mp rfl
  have hc : a * b⁻¹ ∈ spinSubgroup n := by
    rcases hval with h | h
    · have hh : a * b⁻¹ = 1 := Units.ext h
      rw [hh]
      exact one_mem _
    · obtain ⟨z, hz, hv⟩ := neg_one_unit_mem n hn
      have hh : a * b⁻¹ = z := Units.ext (h.trans hv.symm)
      exact hh ▸ hz
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using mul_mem hc hb

abbrev SO := SpinActionSpec.SO

abbrev q : CoverHomType := SpinActionSpec.q

private theorem q_preserving_norm {n : ℕ} (g : V n ≃ₗ[ℝ] V n)
    (hg : ∀ x, quadraticForm n (g x) = quadraticForm n x) (x : V n) :
    ‖g x‖ = ‖x‖ := by
  have h := hg x
  rw [q_eq_neg_norm_sq, q_eq_neg_norm_sq] at h
  nlinarith [norm_nonneg (g x), norm_nonneg x]

private theorem so_det {n : ℕ} (g : V n ≃ₗᵢ[ℝ] V n) :
    g ∈ specialOrthogonal n ↔ LinearMap.det g.toLinearMap = 1 := by
  change LinearEquiv.det g.toLinearEquiv = 1 ↔ _
  rw [← Units.val_inj, LinearEquiv.coe_det, Units.val_one]

private theorem acts_unique {n : ℕ} {a : (Cl n)ˣ} {g h : SO n}
    (hg : Acts (quadraticForm n) a g.1.toLinearEquiv)
    (hh : Acts (quadraticForm n) a h.1.toLinearEquiv) : g = h := by
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro x
  exact vector_injective (quadraticForm n) ((hg x).trans (hh x).symm)

private theorem exists_so_action {n : ℕ} (s : SpinGroup n) :
    ∃ g : SO n, Acts (quadraticForm n) s.1 g.1.toLinearEquiv := by
  have hs := spin_mem_points s.2
  have h := (LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin.vectorAction
    (quadraticForm n) (q_definite n)).1 s.1 hs
  obtain ⟨g, hg, -⟩ := h.1
  obtain ⟨hgq, hdet, -⟩ := h.2 _ hg
  let G : V n ≃ₗᵢ[ℝ] V n := { g with norm_map' := q_preserving_norm g hgq }
  exact ⟨⟨G, (so_det G).mpr hdet⟩, hg⟩

private theorem exists_conjugation_hom (n : ℕ) :
    ∃ f : SpinGroup n →* SO n, CoversByConjugation f := by
  let f (s : SpinGroup n) := (exists_so_action s).choose
  have hf (s : SpinGroup n) : Acts (quadraticForm n) s.1 (f s).1.toLinearEquiv :=
    (exists_so_action s).choose_spec
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, hf⟩
  · apply acts_unique (hf 1)
    intro x
    change ι n x = (1 : Cl n) * ι n x * 1
    rw [one_mul, mul_one]
  · intro a b
    apply acts_unique (hf (a * b))
    intro x
    let j := CliffordAlgebra.ι (quadraticForm n)
    change j ((f a).1.toLinearEquiv ((f b).1.toLinearEquiv x)) =
      (↑(a.1 * b.1) : Cl n) * j x * ↑(a.1 * b.1)⁻¹
    dsimp only [j]
    rw [hf a, hf b, mul_inv_rev]
    simp only [Units.val_mul, mul_assoc]

theorem q_conjugation : QConjugation := by
  intro n hn
  unfold SpinActionSpec.q
  rw [dite_eq_left (exists_conjugation_hom n)]
  exact (exists_conjugation_hom n).choose_spec

theorem q_surjective : QSurjective := by
  intro n hn g
  have hdet := (so_det g.1).mp g.2
  have hpres (x : V n) : quadraticForm n (g.1 x) = quadraticForm n x := by
    simp only [q_eq_neg_norm_sq, LinearIsometryEquiv.norm_map]
  obtain ⟨a, ha, hg⟩ := (LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin.vectorAction
    (quadraticForm n) (q_definite n)).2 g.1.toLinearEquiv hpres hdet
  let s : SpinGroup n := ⟨a, by
    rw [← spinPoints_eq n hn] at ha
    exact ha⟩
  exact ⟨s, acts_unique (q_conjugation n hn s) hg⟩

theorem q_kernel : QKernel := by
  intro n hn s
  have hs := spin_mem_points s.2
  have h := (LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin.vectorAction
    (quadraticForm n) (q_definite n)).1 s.1 hs
  have hk := (h.2 _ (q_conjugation n hn s)).2.2
  refine Iff.trans ⟨fun he => by rw [he]; rfl, fun he => ?_⟩ hk
  apply Subtype.ext
  exact LinearIsometryEquiv.toLinearEquiv_injective he

theorem spin_pathConnected : SpinPathConnected := by
  intro n hn
  have h := LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin.pathConnected
    (quadraticForm n) (q_definite n) (by simpa only [finrank_euclideanSpace_fin] using hn)
  have hr : Set.range (@spinVal n) = cliffordPoints (quadraticForm n) := by
    rw [cliffordPoints, ← spinPoints_eq n hn]
    ext x
    exact ⟨fun ⟨s, hs⟩ => ⟨s.1, s.2, hs⟩,
      fun ⟨a, ha, hx⟩ => ⟨⟨a, ha⟩, hx⟩⟩
  have hi : Topology.IsInducing (@spinVal n) := ⟨rfl⟩
  rw [pathConnectedSpace_iff_univ, hi.isPathConnected_iff, Set.image_univ, hr]
  exact h

end Geo0702.Spin
