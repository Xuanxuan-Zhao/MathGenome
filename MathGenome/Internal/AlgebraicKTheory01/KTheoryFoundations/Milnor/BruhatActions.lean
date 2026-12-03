import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.BruhatActions
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.BruhatNormalForm
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.MonomialExtension
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Group

noncomputable section

universe u

namespace KTheoryFoundations.BruhatActions

open KTheoryFoundations.Specs.Bruhat
open KTheoryFoundations.Bruhat
open _root_.Specs.KTheoryFoundations.Milnor
open _root_.Specs.KTheoryFoundations.Milnor.BruhatActions hiding Pullback
open Monomial (Model)
open KTheoryFoundations.Milnor
open Matrix

open private cell_unique upper_one root_lt diagonal_matrix
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.BruhatNormalForm

variable {F : Type u} [Field F] {n k : ℕ} (M : Model F n)

abbrev Pullback (M : Model F n) := _root_.Specs.KTheoryFoundations.Milnor.BruhatActions.Pullback M

theorem pullbackCriterion : PullbackCriterion := by
  intro F _ n M g d m hm
  constructor
  · rintro ⟨p, hp, hc⟩
    exact (cell_unique hc hm) ▸ hp
  · exact fun h => ⟨m, h, hm⟩

private def project : M.E →* Mat F n :=
  ((Units.coeHom _).comp (Monomial.monomialGroup F n).subtype).comp M.p

private theorem project_eq (x : M.E) : project M x = M.matrixOf x := rfl

private def projectSL : M.specialSubgroup →* SL F n where
  toFun := diagonalSL M
  map_one' := Subtype.ext (map_one (project M))
  map_mul' x y := Subtype.ext (map_mul (project M) x.val y.val)

private def pivotSL (g : SL F n) : SL F n := ⟨(p g).val.matrix, (p g).prop⟩

private theorem pivot_matrix {g : SL F n} {m : Monomial F n}
    (h : Cell (g : Mat F n) m) : (pivotSL g : Mat F n) = m.matrix :=
  congrArg KTheoryFoundations.Specs.Bruhat.Monomial.matrix ((cell_iff_p g m).mp h)

private theorem mem_pullback (x : SL F n × M.specialSubgroup) :
    (∃ m : Monomial F n, M.matrixOf x.2.val = m.matrix ∧ Cell (x.1 : Mat F n) m) ↔
      projectSL M x.2 = pivotSL x.1 := by
  exact (pullbackCriterion M x.1 x.2 _ (p_cell x.1)).trans
    ⟨fun e => by apply Subtype.ext; exact e,
      fun e => congrArg (fun a : SL F n => (a : Mat F n)) e⟩

private theorem point_matrix (x : Pullback M) {m : Monomial F n}
    (h : Cell (x.val.1 : Mat F n) m) : M.matrixOf x.val.2.val = m.matrix :=
  (pullbackCriterion M x.val.1 x.val.2 m h).mp x.prop

private theorem point_ext {x y : Pullback M} (hg : x.val.1 = y.val.1)
    (hm : x.val.2.val = y.val.2.val) : x = y :=
  Subtype.ext (Prod.ext hg (Subtype.ext hm))

/-- A matrix translation lifts to a fiberwise translation whenever the multiplier
projects to the ratio of the two pivots. Cancellation gives the inverse on the pullback. -/
private def leftAffine (s : SL F n) (f : SL F n → M.specialSubgroup)
    (hf : ∀ g, projectSL M (f g) * pivotSL g = pivotSL (s * g)) :
    Equiv.Perm (Pullback M) :=
  let e : Equiv.Perm (SL F n × M.specialSubgroup) :=
    { toFun := fun (g, x) => (s * g, f g * x)
      invFun := fun (g, x) => (s⁻¹ * g, (f (s⁻¹ * g))⁻¹ * x)
      left_inv := by rintro ⟨g,x⟩; simp
      right_inv := by rintro ⟨g,x⟩; simp }
  e.subtypeEquiv fun (g, x) => by
    refine (mem_pullback M (g, x)).trans (Iff.trans ?_ (mem_pullback M (s * g, f g * x)).symm)
    change projectSL M x = pivotSL g ↔ projectSL M (f g * x) = pivotSL (s * g)
    rw [map_mul, ← hf, mul_right_inj]

private def rightAffine (s : SL F n) (f : SL F n → M.specialSubgroup)
    (hf : ∀ g, pivotSL g * projectSL M (f g) = pivotSL (g * s)) :
    Equiv.Perm (Pullback M) :=
  let e : Equiv.Perm (SL F n × M.specialSubgroup) :=
    { toFun := fun (g, x) => (g * s, x * f g)
      invFun := fun (g, x) => (g * s⁻¹, x * (f (g * s⁻¹))⁻¹)
      left_inv := by rintro ⟨g,x⟩; simp
      right_inv := by rintro ⟨g,x⟩; simp }
  e.subtypeEquiv fun (g, x) => by
    refine (mem_pullback M (g, x)).trans (Iff.trans ?_ (mem_pullback M (g * s, x * f g)).symm)
    change projectSL M x = pivotSL g ↔ projectSL M (x * f g) = pivotSL (g * s)
    rw [map_mul, ← hf, mul_left_inj]

private def signedSwap (α : SimpleRoot n) (t : Fˣ) : SL F n :=
  ⟨(α.w t).matrix, signedSwap_det α t⟩

private theorem Wmat (α : SimpleRoot n) (t : Fˣ) :
    Monomial.rootMatrix α.row α.col t = (α.w t).matrix := by
  ext i j
  rw [Monomial.rootMatrix, Monomial.matrix_apply]
  change (if i = α.swap j then (Monomial.rootWeights α.row α.col t i : F) else 0) =
    (if i = α.swap j then
      ((if j = α.row then -t⁻¹ else if j = α.col then t else 1 : Fˣ) : F) else 0)
  by_cases hi : i = α.swap j
  · subst i
    by_cases hr : j = α.row
    · subst j
      simp [Monomial.rootWeights, SimpleRoot.swap, Diagonal.coordinateTuple, (rootNe α).symm]
    · by_cases hc : j = α.col
      · subst j
        simp [Monomial.rootWeights, SimpleRoot.swap, Diagonal.coordinateTuple, rootNe α,
          (rootNe α).symm]
      · simp [Monomial.rootWeights, SimpleRoot.swap, Diagonal.coordinateTuple, hr, hc,
          Equiv.swap_apply_of_ne_of_ne hr hc]
  · simp [hi]

private theorem Hmat (α : SimpleRoot n) (t : Fˣ) :
    Monomial.diagonalMatrix α.row α.col t = (α.h t).matrix := by
  ext i j
  rw [Monomial.diagonalMatrix, Monomial.matrix_apply]
  change (if i = j then (Monomial.diagonalWeights α.row α.col t i : F) else 0) =
    (if i = j then
      ((if j = α.row then t else if j = α.col then t⁻¹ else 1 : Fˣ) : F) else 0)
  by_cases h : i = j
  · subst i
    by_cases hr : j = α.row <;> by_cases hc : j = α.col
    <;> simp [Monomial.diagonalWeights, Diagonal.coordinateTuple, hr, hc, rootNe α, (rootNe α).symm]
  · simp [h]

private theorem Hmat_inv (roots : M.RootLaws) (α : SimpleRoot n) (t : Fˣ) :
    project M (M.H α.row α.col (rootNe α) t)⁻¹ = (α.h t⁻¹).matrix := by
  have h : (α.h t).matrix * (α.h t⁻¹).matrix = 1 := by
    rw [SimpleRoot.h, SimpleRoot.h, diagonal_matrix, diagonal_matrix, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i = α.row <;> by_cases hj : i = α.col
    <;> simp [hi, hj, (rootNe α).symm, Units.val_inv_eq_inv_val, Units.ne_zero]
  calc
    project M (M.H α.row α.col (rootNe α) t)⁻¹ =
        project M (M.H α.row α.col (rootNe α) t)⁻¹ * 1 := (mul_one _).symm
    _ = (α.h t⁻¹).matrix := by
      rw [← h, ← Hmat, ← roots.2.1 α.row α.col (rootNe α), ← project_eq, ← mul_assoc, ← map_mul,
        inv_mul_cancel, map_one, one_mul]

private theorem z_project (z : Diagonal.Center F) : project M (M.Z z) = 1 := by
  have hz : M.Z z ∈ M.p.ker := by
    rw [← M.extension.range_inl_eq_ker_rightHom]
    exact ⟨_, rfl⟩
  change ((Units.coeHom _).comp (Monomial.monomialGroup F n).subtype) (M.p (M.Z z)) = 1
  rw [MonoidHom.mem_ker.mp hz, map_one]

private def centralPoint (z : Diagonal.Center F) : M.specialSubgroup :=
  ⟨M.Z z, by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change (project M (M.Z z)).det = 1
    rw [z_project, det_one]⟩

private def lReflection (roots : M.RootLaws) (α : SimpleRoot n) (m : Monomial F n) (u : F) :
    M.specialSubgroup :=
  ⟨leftFactor M α m u, by
    unfold leftFactor
    split_ifs
    · exact roots.2.2.1 _ _ _ _
    · exact roots.2.2.1 _ _ _ _
    · exact M.specialSubgroup.inv_mem (roots.2.2.2.1 _ _ _ _)⟩

private def rReflection (roots : M.RootLaws) (β : SimpleRoot n) (m : Monomial F n) (v : F) :
    M.specialSubgroup :=
  ⟨rightFactor M β m v, by
    unfold rightFactor
    split_ifs
    · exact roots.2.2.1 _ _ _ _
    · exact roots.2.2.1 _ _ _ _
    · exact roots.2.2.2.1 _ _ _ _⟩

private theorem left_projects (roots : M.RootLaws) (α : SimpleRoot n)
    (m : Monomial F n) (u : F) :
    project M (leftFactor M α m u) * m.matrix = (leftPivot α m u).matrix := by
  classical
  unfold leftFactor leftPivot
  split_ifs
  · rw [project_eq, roots.1, Wmat, monomialProduct]
  · rw [project_eq, roots.1, Wmat, monomialProduct]
  · rw [Hmat_inv M roots, monomialProduct]

private theorem right_projects (roots : M.RootLaws) (β : SimpleRoot n)
    (m : Monomial F n) (v : F) :
    m.matrix * project M (rightFactor M β m v) = (rightPivot β m v).matrix := by
  classical
  unfold rightFactor rightPivot
  split_ifs
  · rw [project_eq, roots.1, Wmat, monomialProduct]
  · rw [project_eq, roots.1, Wmat, monomialProduct]
  · rw [project_eq, roots.2.1, Hmat, monomialProduct]

private def leftCoordinate (α : SimpleRoot n) (g : SL F n) :
    {u : F // LeftCoordinate α (g : Mat F n) (p g).val u} :=
  let hex : ∃ u, LeftCoordinate α (g : Mat F n) (p g).val u := by
    obtain ⟨a,b,ha,hb,he⟩ := p_cell g
    exact ⟨-a α.row α.col, a,b,ha,hb,he,rfl⟩
  ⟨hex.choose, hex.choose_spec⟩

private def rightCoordinate (β : SimpleRoot n) (g : SL F n) :
    {v : F // RightCoordinate β (g : Mat F n) (p g).val v} :=
  let hex : ∃ v, RightCoordinate β (g : Mat F n) (p g).val v := by
    obtain ⟨a,b,ha,hb,he⟩ := p_cell g
    exact ⟨b β.row β.col, a,b,ha,hb,he,rfl⟩
  ⟨hex.choose, hex.choose_spec⟩

private theorem left_independent {α : SimpleRoot n} {g : Mat F n} {m : Monomial F n}
    {u v : F} (hu : LeftCoordinate α g m u) (hv : LeftCoordinate α g m v) :
    leftFactor M α m u = leftFactor M α m v := by
  classical
  by_cases hp : LeftPositive α m
  · by_cases h₁ : u = 0 <;> by_cases h₂ : v = 0 <;> simp [leftFactor, hp, h₁, h₂]
  · rw [(coordinateUniqueness g m α).1 hp u v hu hv]

private theorem right_independent {β : SimpleRoot n} {g : Mat F n} {m : Monomial F n}
    {u v : F} (hu : RightCoordinate β g m u) (hv : RightCoordinate β g m v) :
    rightFactor M β m u = rightFactor M β m v := by
  classical
  by_cases hp : RightPositive β m
  · by_cases h₁ : u = 0 <;> by_cases h₂ : v = 0 <;> simp [rightFactor, hp, h₁, h₂]
  · rw [(coordinateUniqueness g m β).2 hp u v hu hv]

private def left (roots : M.RootLaws) : Generator M → Equiv.Perm (Pullback M)
  | .upper a ha => leftAffine M a (fun _ => 1) fun g => by
      rw [map_one, one_mul]
      apply Subtype.ext
      symm
      apply pivot_matrix
      simpa only [mul_one, SpecialLinearGroup.coe_mul] using
        (unipotentUpdate (a : Mat F n) 1 (g : Mat F n) _ ha upper_one (p_cell g)).1
  | .diagonal d hd => leftAffine M (diagonalSL M d) (fun _ => d) fun g => by
      obtain ⟨w, hw⟩ := hd
      have h := (diagonalUpdate (g : Mat F n) (p g).val w (p_cell g)).1
      apply Subtype.ext
      change M.matrixOf d.val * (p g).val.matrix = _
      rw [hw, ← monomialProduct]
      exact (pivot_matrix (by
        change Cell (M.matrixOf d.val * (g : Mat F n)) _
        rw [hw]
        exact h)).symm
  | .central z => leftAffine M 1 (fun _ => centralPoint M z) fun g => by
      have hc : projectSL M (centralPoint M z) = 1 := Subtype.ext (z_project M z)
      rw [hc, one_mul, one_mul]
  | .reflection α => leftAffine M (signedSwap α 1)
      (fun g => lReflection M roots α (p g).val (leftCoordinate α g).val) fun g => by
      apply Subtype.ext
      change project M (leftFactor M α (p g).val (leftCoordinate α g).val) * (p g).val.matrix = _
      rw [left_projects M roots]
      exact (pivot_matrix ((reflectionUpdate (g : Mat F n) (p g).val α _).1
        (leftCoordinate α g).prop)).symm

private def right (roots : M.RootLaws) : Generator M → Equiv.Perm (Pullback M)
  | .upper a ha => rightAffine M a (fun _ => 1) fun g => by
      rw [map_one, mul_one]
      apply Subtype.ext
      symm
      apply pivot_matrix
      simpa only [one_mul, SpecialLinearGroup.coe_mul] using
        (unipotentUpdate 1 (a : Mat F n) (g : Mat F n) _ upper_one ha (p_cell g)).1
  | .diagonal d hd => rightAffine M (diagonalSL M d) (fun _ => d) fun g => by
      obtain ⟨w, hw⟩ := hd
      have h := (diagonalUpdate (g : Mat F n) (p g).val w (p_cell g)).2.1
      apply Subtype.ext
      change (p g).val.matrix * M.matrixOf d.val = _
      rw [hw, ← monomialProduct]
      exact (pivot_matrix (by
        change Cell ((g : Mat F n) * M.matrixOf d.val) _
        rw [hw]
        exact h)).symm
  | .central z => rightAffine M 1 (fun _ => centralPoint M z) fun g => by
      have hc : projectSL M (centralPoint M z) = 1 := Subtype.ext (z_project M z)
      rw [hc, mul_one, mul_one]
  | .reflection β => rightAffine M (signedSwap β (-1))
      (fun g => rReflection M roots β (p g).val (rightCoordinate β g).val) fun g => by
      apply Subtype.ext
      change (p g).val.matrix * project M (rightFactor M β (p g).val (rightCoordinate β g).val) = _
      rw [right_projects M roots]
      exact (pivot_matrix ((reflectionUpdate (g : Mat F n) (p g).val β _).2
        (rightCoordinate β g).prop)).symm

private theorem left_matrix (roots : M.RootLaws) (s : Generator M) (x : Pullback M) :
    (left M roots s x).val.1 = generatorMatrix (fun α => signedSwap α 1) s * x.val.1 := by
  cases s <;> rfl

private theorem right_matrix (roots : M.RootLaws) (s : Generator M) (x : Pullback M) :
    (right M roots s x).val.1 = x.val.1 * generatorMatrix (fun β => signedSwap β (-1)) s := by
  cases s <;> rfl

private theorem left_reflection (roots : M.RootLaws) (α : SimpleRoot n) (x : Pullback M)
    (m : Monomial F n) (u : F) (hc : LeftCoordinate α (x.val.1 : Mat F n) m u) :
    (left M roots (.reflection α) x).val.2.val = leftFactor M α m u * x.val.2.val := by
  have hm := (cell_iff_p x.val.1 m).mp (by
    obtain ⟨a,b,ha,hb,h,_⟩ := hc
    exact ⟨a,b,ha,hb,h⟩)
  subst m
  change leftFactor M α (p x.val.1).val (leftCoordinate α x.val.1).val * x.val.2.val = _
  rw [left_independent M (leftCoordinate α x.val.1).prop hc]

private theorem right_reflection (roots : M.RootLaws) (β : SimpleRoot n) (x : Pullback M)
    (m : Monomial F n) (v : F) (hc : RightCoordinate β (x.val.1 : Mat F n) m v) :
    (right M roots (.reflection β) x).val.2.val = x.val.2.val * rightFactor M β m v := by
  have hm := (cell_iff_p x.val.1 m).mp (by
    obtain ⟨a,b,ha,hb,h,_⟩ := hc
    exact ⟨a,b,ha,hb,h⟩)
  subst m
  change x.val.2.val * rightFactor M β (p x.val.1).val (rightCoordinate β x.val.1).val = _
  rw [right_independent M (rightCoordinate β x.val.1).prop hc]


private abbrev w (α : SimpleRoot n) := M.W α.row α.col (rootNe α)
private abbrev h (α : SimpleRoot n) := M.H α.row α.col (rootNe α)
local notation "c" => MilnorAlgebra.Diagonal.pair F

open private c_mul_left c_mul_right c_inv_left c_inv_right c_switch c_diagonal
  c_neg_left c_neg_right_sum from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.MonomialExtension
open private pair_steinberg from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Switching

private theorem z_comm (central : M.extension.inl.range ≤ Subgroup.center M.E)
    (z : Diagonal.Center F) (x : M.E) : M.Z z * x = x * M.Z z :=
  (Subgroup.mem_center_iff.mp (central ⟨_, rfl⟩) x).symm

private theorem z_add (a b : Diagonal.Center F) : M.Z (a + b) = M.Z a * M.Z b :=
  map_mul M.extension.inl _ _

private theorem z_neg (a : Diagonal.Center F) : M.Z (-a) = (M.Z a)⁻¹ :=
  map_inv M.extension.inl _

private theorem slide {G : Type*} [Group G] {x y z : G} (e : x * y * x⁻¹ = z) :
    x * y = z * x := by rw [← e]; group

private theorem w_slide (roots : M.RootLaws) {x : M.E} {m : Monomial F n}
    (hx : M.matrixOf x = m.matrix) (β : SimpleRoot n) (t : Fˣ) :
    x * w M β t = M.W (m.perm β.row) (m.perm β.col) (m.perm.injective.ne (rootNe β))
      ((m.weight β.row / m.weight β.col) * t) * x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc⟩ := roots
  have hm : m.matrix = Monomial.matrix (m.weight ∘ m.perm.symm) m.perm := by
    ext i j
    rw [Monomial.matrix_apply]
    change (if i = m.perm j then (m.weight j : F) else 0) = _
    by_cases e : i = m.perm j <;> simp [e]
  exact slide (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    (hc x _ m.perm (hx.trans hm) β.row β.col (rootNe β) t))

private theorem w_forward (roots : M.RootLaws) {x : M.E} {m : Monomial F n}
    (hx : M.matrixOf x = m.matrix) {α β : SimpleRoot n}
    (hr : m.perm β.row = α.row) (hc : m.perm β.col = α.col) (t : Fˣ) :
    x * w M β t = w M α ((m.weight β.row / m.weight β.col) * t) * x := by
  have hh := w_slide M roots hx β t
  have hindices (i j : Fin n) (hne : i ≠ j) (ei : i = α.row) (ej : j = α.col) (a : Fˣ) :
      M.W i j hne a = w M α a := by
    subst i
    subst j
    rfl
  rw [hindices _ _ _ hr hc] at hh
  exact hh

private theorem w_reverse_slide (roots : M.RootLaws) {x : M.E} {m : Monomial F n}
    (hx : M.matrixOf x = m.matrix) {α β : SimpleRoot n}
    (hr : m.perm β.row = α.col) (hc : m.perm β.col = α.row) (t : Fˣ) :
    x * w M β t = w M α (-(m.weight β.col / m.weight β.row) / t) * x := by
  have hh := w_slide M roots hx β t
  have hindices (i j : Fin n) (hne : i ≠ j) (ei : i = α.col) (ej : j = α.row) (a : Fˣ) :
      M.W i j hne a = w M α (-a⁻¹) := by
    subst i
    subst j
    exact roots.2.2.2.2.1 α.row α.col (rootNe α) a
  rw [hindices _ _ _ hr hc] at hh
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hh

private theorem h_reverse_slide (roots : M.RootLaws) {x : M.E} {m : Monomial F n}
    (hx : M.matrixOf x = m.matrix) {α β : SimpleRoot n}
    (hr : m.perm β.row = α.col) (hc : m.perm β.col = α.row) (t : Fˣ) :
    x * h M β t =
      (h M α (-(m.weight β.col / m.weight β.row) / t) *
        (h M α (-(m.weight β.col / m.weight β.row)))⁻¹) * x := by
  have hn := roots.2.2.2.2.2.1 α.row α.col (rootNe α)
  let f := m.weight β.col / m.weight β.row
  have h₁ := w_reverse_slide M roots hx hr hc t
  have h₂ : x * w M β (-1) = w M α f * x := by
    simpa [f] using w_reverse_slide M roots hx hr hc (-1)
  change x * (w M β t * w M β (-1)) = (h M α (-f / t) * (h M α (-f))⁻¹) * x
  rw [← mul_assoc, h₁, mul_assoc, h₂]
  change w M α (-f / t) * (w M α f * x) =
    ((w M α (-f / t) * w M α (-1)) * (w M α (-f) * w M α (-1))⁻¹) * x
  rw [show w M α (-f) = (w M α f)⁻¹ from hn f]
  group

private theorem h_ratio (roots : M.RootLaws) (α : SimpleRoot n) (a b : Fˣ) :
    h M α (a * b) * (h M α a)⁻¹ = M.Z (c a b) * h M α b := by
  obtain ⟨_, _, _, _, _, _, _, hmul, _, _, _, _⟩ := roots
  have e := hmul α.row α.col (rootNe α) b a
  change h M α b * h M α a = M.Z (c b a) * h M α (b * a) at e
  rw [mul_comm b a, c_switch b a, z_neg] at e
  calc
    _ = M.Z (c a b) * ((M.Z (c a b))⁻¹ * h M α (a * b)) * (h M α a)⁻¹ := by group
    _ = _ := by rw [← e]; group

private theorem h_reverse_symbol (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E)
    (α : SimpleRoot n) (f v : Fˣ) :
    h M α (-f / v) * (h M α (-f))⁻¹ = M.Z (-c f v) * (h M α v)⁻¹ := by
  have hneg := roots.2.2.2.2.2.1
  have hmul := roots.2.2.2.2.2.2.2.1
  have hone : h M α 1 = 1 := by
    change w M α 1 * w M α (-1) = 1
    rw [show w M α (-1) = (w M α 1)⁻¹ from hneg _ _ (rootNe α) 1]
    exact mul_inv_cancel _
  have e := hmul α.row α.col (rootNe α) v v⁻¹
  change h M α v * h M α v⁻¹ = M.Z (c v v⁻¹) * h M α (v * v⁻¹) at e
  rw [mul_inv_cancel, hone, mul_one, c_inv_right, c_diagonal] at e
  have ev : h M α v⁻¹ = M.Z (-c v (-1)) * (h M α v)⁻¹ := by
    calc
      _ = (h M α v)⁻¹ * (h M α v * h M α v⁻¹) := by group
      _ = _ := by rw [e, z_comm M central]
  rw [show -f / v = -f * v⁻¹ from div_eq_mul_inv _ _,
    h_ratio M roots, ev, ← mul_assoc, ← z_add]
  congr 2
  rw [c_inv_right, c_neg_left, c_switch (-1 : Fˣ) v]
  abel

private theorem h_inverse_mul (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E)
    (α : SimpleRoot n) (a b : Fˣ) :
    (h M α a)⁻¹ * (h M α b)⁻¹ = M.Z (c a b) * (h M α (a * b))⁻¹ := by
  obtain ⟨_, _, _, _, _, _, _, hmul, _, _, _, _⟩ := roots
  have e : h M α b * h M α a = M.Z (c b a) * h M α (b * a) :=
    hmul α.row α.col (rootNe α) b a
  rw [← _root_.mul_inv_rev, e, mul_comm b a, c_switch b a, z_neg,
    _root_.mul_inv_rev, inv_inv, ← z_comm M central]

/-- The difference of the two central corrections is the Steinberg symbol
of (z = f/(uv)) and (1-z). -/
private theorem steinberg_difference (f u v d e z s : Fˣ)
    (hz : z = f / (u * v)) (hs : (s : F) = 1 - (z : F))
    (hd : d = u * s) (he : e = v * s) :
    c d v - c f v - c u e + c f e = 0 := by
  have hne : z ≠ 1 := by
    intro h
    exact s.ne_zero (by simp [hs, h])
  have hst : c z s = 0 := by
    change MilnorAlgebra.symbol F (Fin.cons z (fun _ => s)) = 0
    simpa only [show MilnorAlgebra.rightUnit ⟨(z : F), z.ne_zero,
        fun h => hne (Units.ext h)⟩ = s from Units.ext hs.symm] using pair_steinberg F z hne
  subst d
  subst e
  rw [c_mul_left, c_mul_right, c_mul_right, c_switch s v]
  rw [hz, div_eq_mul_inv, c_mul_left, c_inv_left, c_mul_left] at hst
  abel_nf at hst ⊢
  exact hst


private theorem w_one_mul (roots : M.RootLaws) (α : SimpleRoot n) (t : Fˣ) :
    w M α 1 * w M α t = (h M α (-t))⁻¹ :=
  roots.2.2.2.2.2.2.2.2.2.1 _ _ (rootNe α) t

private theorem forward_products (roots : M.RootLaws) {x : M.E} {m : Monomial F n}
    (hx : M.matrixOf x = m.matrix) {α β : SimpleRoot n}
    (hr : m.perm β.row = α.row) (hc : m.perm β.col = α.col) (q : Fˣ) :
    (h M α (-(m.weight β.row / m.weight β.col * q)))⁻¹ * (x * w M β (-1)) =
      (w M α 1 * x) * h M β q := by
  calc
    _ = (w M α 1 * w M α (m.weight β.row / m.weight β.col * q)) *
        (x * w M β (-1)) := by rw [w_one_mul M roots]
    _ = _ := by
      change _ = (w M α 1 * x) * (w M β q * w M β (-1))
      calc
        _ = w M α 1 * ((w M α (m.weight β.row / m.weight β.col * q) * x) *
            w M β (-1)) := by group
        _ = _ := by rw [← w_forward M roots hx hr hc q]; group

private theorem reverse_degenerate (roots : M.RootLaws) {x : M.E} {m : Monomial F n}
    (hx : M.matrixOf x = m.matrix) {α β : SimpleRoot n}
    (hr : m.perm β.row = α.col) (hc : m.perm β.col = α.row) (u v : Fˣ)
    (he : u * v = m.weight β.col / m.weight β.row) :
    (w M α 1 * x) * h M β v = (h M α u)⁻¹ * (x * w M β (-1)) := by
  let f := m.weight β.col / m.weight β.row
  have hw : x * w M β (-1) = w M α f * x := by
    simpa [f] using w_reverse_slide M roots hx hr hc (-1)
  have hdiv : -f / v = -u := by dsimp [f]; rw [← he, neg_div, mul_div_cancel_right]
  have hh := h_reverse_slide M roots hx hr hc v
  change x * h M β v = (h M α (-f / v) * (h M α (-f))⁻¹) * x at hh
  rw [hdiv] at hh
  have hswap : M.matrixOf (w M α 1) = (α.w (1 : Fˣ)).matrix :=
    (roots.1 _ _ (rootNe α) 1).trans (Wmat α 1)
  have hslide (t : Fˣ) : w M α 1 * w M α t = w M α t⁻¹ * w M α 1 := by
    have hrs : (α.w (1 : Fˣ)).perm α.row = α.col := Equiv.swap_apply_left _ _
    have hcs : (α.w (1 : Fˣ)).perm α.col = α.row := Equiv.swap_apply_right _ _
    simpa [SimpleRoot.w, rootNe α, (rootNe α).symm, div_eq_mul_inv] using
      w_reverse_slide M roots hswap hrs hcs t
  have hsl : w M α 1 * h M α (-u) = h M α (-u⁻¹) * w M α 1 := by
    change w M α 1 * (w M α (-u) * w M α (-1)) =
      (w M α (-u⁻¹) * w M α (-1)) * w M α 1
    rw [← mul_assoc, hslide, mul_assoc, hslide (-(1 : Fˣ)), inv_neg, inv_neg, inv_one, ← mul_assoc]
  have hsq : w M α 1 * (h M α (-f))⁻¹ = (h M α (-1))⁻¹ * w M α f := by
    rw [← w_one_mul M roots α f, ← mul_assoc, w_one_mul M roots α 1]
  have hinv := roots.2.2.2.2.2.2.2.2.2.2.1 α.row α.col (rootNe α) u
  calc
    _ = w M α 1 * (x * h M β v) := mul_assoc _ _ _
    _ = (h M α (-u⁻¹) * (h M α (-1))⁻¹) * (w M α f * x) := by
      rw [hh, ← mul_assoc, ← mul_assoc, hsl, mul_assoc (h M α (-u⁻¹)), hsq]
      group
    _ = _ := by rw [hinv, hw]

private theorem reverse_nondegenerate (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) {x : M.E} {m : Monomial F n}
    (hx : M.matrixOf x = m.matrix) {α β : SimpleRoot n}
    (hr : m.perm β.row = α.col) (hc : m.perm β.col = α.row) (u v d e : Fˣ)
    (hd : (d : F) = (u : F) - (m.weight β.col / m.weight β.row : Fˣ).val / (v : F))
    (he : (e : F) = (v : F) - (m.weight β.col / m.weight β.row : Fˣ).val / (u : F)) :
    (h M α d)⁻¹ * (x * h M β v) = ((h M α u)⁻¹ * x) * h M β e := by
  let f : Fˣ := m.weight β.col / m.weight β.row
  let z : Fˣ := f / (u * v)
  let s : Fˣ := d / u
  have hs : (s : F) = 1 - (z : F) := by
    change ((d / u : Fˣ) : F) = 1 - ((f / (u * v) : Fˣ) : F)
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, Units.val_mul, hd]
    change ((u : F) - (f : F) / (v : F)) / (u : F) = _
    field_simp [u.ne_zero, v.ne_zero]
  have hds : d = u * s := by
    simp [s, div_eq_mul_inv]
  have hes : e = v * s := by
    apply Units.ext
    rw [Units.val_mul, hs, he]
    change (v : F) - (f : F) / (u : F) =
      (v : F) * (1 - ((f / (u * v) : Fˣ) : F))
    simp only [Units.val_div_eq_div_val, Units.val_mul]
    field_simp [u.ne_zero, v.ne_zero]
  have hp : d * v = u * e := by rw [hds, hes]; ac_rfl
  have hsum : -c f v + c d v = -c f e + c u e := by
    apply sub_eq_zero.mp
    convert steinberg_difference f u v d e z s rfl hs hds hes using 1
    abel
  have transport (t : Fˣ) : x * h M β t = (M.Z (-c f t) * (h M α t)⁻¹) * x := by
    rw [h_reverse_slide M roots hx hr hc, h_reverse_symbol M roots central]
  have collect (a b : Fˣ) :
      (h M α a)⁻¹ * (x * h M β b) =
        M.Z (-c f b + c a b) * (h M α (a * b))⁻¹ * x := by
    rw [transport, ← mul_assoc, ← mul_assoc, ← z_comm M central]
    calc
      _ = M.Z (-c f b) * ((h M α a)⁻¹ * (h M α b)⁻¹) * x := by group
      _ = _ := by rw [h_inverse_mul M roots central, ← mul_assoc, ← z_add]
  rw [mul_assoc, collect, collect, hsum, hp]

private theorem left_at (roots : M.RootLaws) (α : SimpleRoot n) (x : Pullback M)
    (m : Monomial F n) (u : F) (hm : Cell (x.val.1 : Mat F n) m)
    (hc : ¬ LeftPositive α m → LeftCoordinate α (x.val.1 : Mat F n) m u) :
    (left M roots (.reflection α) x).val.2.val = leftFactor M α m u * x.val.2.val := by
  classical
  by_cases hp : LeftPositive α m
  · have e := (cell_iff_p x.val.1 m).mp hm
    subst m
    change leftFactor M α (p x.val.1).val (leftCoordinate α x.val.1).val * x.val.2.val = _
    have factor (t : F) : leftFactor M α (p x.val.1).val t = w M α 1 := by
      by_cases ht : t = 0 <;> simp [leftFactor, hp, ht]
    simp only [factor]
  · exact left_reflection M roots α x m u (hc hp)

private theorem right_at (roots : M.RootLaws) (β : SimpleRoot n) (x : Pullback M)
    (m : Monomial F n) (v : F) (hm : Cell (x.val.1 : Mat F n) m)
    (hc : ¬ RightPositive β m → RightCoordinate β (x.val.1 : Mat F n) m v) :
    (right M roots (.reflection β) x).val.2.val = x.val.2.val * rightFactor M β m v := by
  classical
  by_cases hp : RightPositive β m
  · have e := (cell_iff_p x.val.1 m).mp hm
    subst m
    change x.val.2.val * rightFactor M β (p x.val.1).val (rightCoordinate β x.val.1).val = _
    have factor (t : F) : rightFactor M β (p x.val.1).val t = w M β (-1) := by
      by_cases ht : t = 0 <;> simp [rightFactor, hp, ht]
    simp only [factor]
  · exact right_reflection M roots β x m v (hc hp)

private theorem leftFactor_pos (α : SimpleRoot n) {m : Monomial F n} (u : F)
    (hp : LeftPositive α m) : leftFactor M α m u = w M α 1 := by
  classical
  by_cases hu : u = 0 <;> simp [leftFactor, hu, hp]

private theorem rightFactor_pos (β : SimpleRoot n) {m : Monomial F n} (v : F)
    (hp : RightPositive β m) : rightFactor M β m v = w M β (-1) := by
  classical
  by_cases hv : v = 0 <;> simp [rightFactor, hv, hp]

private theorem reflection_commute (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E)
    (α β : SimpleRoot n) (x : Pullback M) :
    left M roots (.reflection α) (right M roots (.reflection β) x) =
      right M roots (.reflection β) (left M roots (.reflection α) x) := by
  classical
  apply point_ext M
  · simp only [left_matrix, right_matrix, generatorMatrix, mul_assoc]
  let m := (p x.val.1).val
  let y := x.val.2.val
  have hx : M.matrixOf y = m.matrix := point_matrix M x (p_cell x.val.1)
  obtain ⟨a,b,ha,hb,hg⟩ := p_cell x.val.1
  change (x.val.1 : Mat F n) = a * m.matrix * b at hg
  let u := -a α.row α.col
  let v := b β.row β.col
  have hlu : LeftCoordinate α (x.val.1 : Mat F n) m u := ⟨a,b,ha,hb,hg,rfl⟩
  have hrv : RightCoordinate β (x.val.1 : Mat F n) m v := ⟨a,b,ha,hb,hg,rfl⟩
  let xl := left M roots (.reflection α) x
  let xr := right M roots (.reflection β) x
  have hxl : (xl.val.1 : Mat F n) = (α.w (1 : Fˣ)).matrix * (x.val.1 : Mat F n) := rfl
  have hxr : (xr.val.1 : Mat F n) = (x.val.1 : Mat F n) * (β.w (-1 : Fˣ)).matrix := rfl
  have hyl : xl.val.2.val = leftFactor M α m u * y := left_reflection M roots α x m u hlu
  have hyr : xr.val.2.val = y * rightFactor M β m v := right_reflection M roots β x m v hrv
  let ml := leftPivot α m u
  let mr := rightPivot β m v
  have cl : Cell (xl.val.1 : Mat F n) ml := (reflectionUpdate _ m α u).1 hlu
  have cr : Cell (xr.val.1 : Mat F n) mr := (reflectionUpdate _ m β v).2 hrv
  have hres := residualCoordinates m α β a b ha hb
  dsimp only at hres
  change (left M roots (.reflection α) xr).val.2.val =
    (right M roots (.reflection β) xl).val.2.val
  by_cases hf : m.perm β.row = α.row ∧ m.perm β.col = α.col
  · let f : Fˣ := m.weight β.row / m.weight β.col
    let q : F := v - u / (f : F)
    obtain ⟨hpr,hpl,hqr,hql⟩ := hres.2.1 hf
    have hqr' : RightCoordinate β (xl.val.1 : Mat F n) ml q := by
      rw [hxl, hg]
      simpa only [q, f, Units.val_div_eq_div_val] using hqr
    have hql' : LeftCoordinate α (xr.val.1 : Mat F n) mr (-((f : F) * q)) := by
      rw [hxr, hg]
      simpa only [q, f, Units.val_div_eq_div_val] using hql
    have hpL : ¬ LeftPositive α mr := hpl
    have hpR : ¬ RightPositive β ml := hpr
    have hpl₀ : LeftPositive α m := by
      unfold LeftPositive
      rw [← hf.1, ← hf.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact root_lt β
    have hpr₀ : RightPositive β m := by
      unfold RightPositive
      rw [hf.1, hf.2]
      exact root_lt α
    rw [left_reflection M roots α xr mr _ hql', right_reflection M roots β xl ml _ hqr',
      hyr, hyl, leftFactor_pos M α u hpl₀, rightFactor_pos M β v hpr₀]
    by_cases hq : q = 0
    · simp [leftFactor, rightFactor, hq, mul_assoc]
    · let Q := Units.mk0 q hq
      have hq' : -((f : F) * q) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero f.ne_zero hq)
      have he : Units.mk0 (-((f : F) * q)) hq' = -(f * Q) := Units.ext rfl
      simpa only [leftFactor, rightFactor, dite_eq_right hq, dite_eq_right hq', ite_eq_right hpR, ite_eq_right hpL, he]
        using forward_products M roots hx hf.1 hf.2 Q
  · by_cases hb' : m.perm β.row = α.col ∧ m.perm β.col = α.row
    · let f : Fˣ := m.weight β.col / m.weight β.row
      let d : F := u - (f : F) / v
      let e : F := v - (f : F) / u
      obtain ⟨hpr,hpl,hqr,hql⟩ := hres.2.2 hb'
      have hqr' (hu : u ≠ 0) : RightCoordinate β (xl.val.1 : Mat F n) ml e := by
        rw [hxl, hg]
        simpa only [e, f, Units.val_div_eq_div_val] using hqr hu
      have hql' (hv : v ≠ 0) : LeftCoordinate α (xr.val.1 : Mat F n) mr d := by
        rw [hxr, hg]
        simpa only [d, f, Units.val_div_eq_div_val] using hql hv
      have hpr' : RightPositive β ml ↔ u = 0 := hpr
      have hpl' : LeftPositive α mr ↔ v = 0 := hpl
      have hpl₀ : ¬ LeftPositive α m := by
        unfold LeftPositive
        rw [← hb'.2, ← hb'.1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact not_lt_of_ge (root_lt β).le
      have hpr₀ : ¬ RightPositive β m := by
        unfold RightPositive
        rw [hb'.1, hb'.2]
        exact not_lt_of_ge (root_lt α).le
      rw [left_at M roots α xr mr d cr (fun hh => hql' (fun hv => hh (hpl'.mpr hv))),
        right_at M roots β xl ml e cl (fun hh => hqr' (fun hu => hh (hpr'.mpr hu))),
        hyr, hyl]
      have hwr : y * w M β (-1) = w M α f * y := by
        simpa [f] using w_reverse_slide M roots hx hb'.1 hb'.2 (-1)
      have hhr (t : Fˣ) : y * h M β t = (h M α (-f / t) * (h M α (-f))⁻¹) * y :=
        h_reverse_slide M roots hx hb'.1 hb'.2 t
      by_cases hu : u = 0
      · rw [rightFactor_pos M β e (hpr'.mpr hu)]
        by_cases hv : v = 0
        · rw [leftFactor_pos M α d (hpl'.mpr hv)]
          simp [leftFactor, rightFactor, hu, hv, mul_assoc]
        · let V := Units.mk0 v hv
          have hd : d ≠ 0 := by simpa [d, hu] using div_ne_zero f.ne_zero hv
          have hD : Units.mk0 d hd = -f / V := by
            apply Units.ext
            simp [d, hu, V, Units.val_div_eq_div_val, neg_div]
          simp only [leftFactor, rightFactor, dite_eq_left hu, dite_eq_right hv, dite_eq_right hd, ite_eq_right hpr₀,
            ite_eq_right (fun h => hv (hpl'.mp h)), hD]
          change (h M α (-f / V))⁻¹ * (y * h M β V) = (w M α 1 * y) * w M β (-1)
          rw [hhr, mul_assoc (w M α 1), hwr, ← mul_assoc (w M α 1), w_one_mul M roots]
          group
      · let U := Units.mk0 u hu
        have hneg₁ : ¬ RightPositive β ml := fun hh => hu (hpr'.mp hh)
        by_cases hv : v = 0
        · rw [leftFactor_pos M α d (hpl'.mpr hv)]
          have he : e ≠ 0 := by simpa [e, hv] using div_ne_zero f.ne_zero hu
          let E := Units.mk0 e he
          have hE : -f / E = U := by
            apply Units.ext
            simp only [Units.val_div_eq_div_val, Units.val_neg, Units.val_mk0, E, U, e, hv, zero_sub]
            field_simp [hu, f.ne_zero]
          simp only [leftFactor, rightFactor, dite_eq_left hv, dite_eq_right hu, dite_eq_right he, ite_eq_right hpl₀, ite_eq_right hneg₁]
          change w M α 1 * (y * w M β (-1)) = ((h M α U)⁻¹ * y) * h M β E
          rw [hwr, ← mul_assoc, w_one_mul M roots, mul_assoc ((h M α U)⁻¹), hhr, hE]
          group
        · let V := Units.mk0 v hv
          have hneg₂ : ¬ LeftPositive α mr := fun hh => hv (hpl'.mp hh)
          by_cases hp : u * v = (f : F)
          · have hd : d = 0 := by unfold d; field_simp; linear_combination hp
            have he : e = 0 := by unfold e; field_simp; linear_combination hp
            simp only [leftFactor, rightFactor, dite_eq_right hu, dite_eq_right hv, dite_eq_left hd, dite_eq_left he,
              ite_eq_right hpl₀, ite_eq_right hpr₀]
            simpa only [mul_assoc] using reverse_degenerate M roots hx hb'.1 hb'.2 U V (Units.ext hp)
          · have hd : d ≠ 0 := by
              intro eq
              apply hp
              unfold d at eq
              field_simp at eq
              linear_combination eq
            have he : e ≠ 0 := by
              intro eq
              apply hp
              unfold e at eq
              field_simp at eq
              linear_combination eq
            simp only [leftFactor, rightFactor, dite_eq_right hu, dite_eq_right hv, dite_eq_right hd, dite_eq_right he,
              ite_eq_right hpl₀, ite_eq_right hpr₀, ite_eq_right hneg₁, ite_eq_right hneg₂]
            exact reverse_nondegenerate M roots central hx hb'.1 hb'.2 U V
              (Units.mk0 d hd) (Units.mk0 e he) rfl rfl
    · obtain ⟨hpr,hpl,hqr,hql⟩ := hres.1 hf hb'
      rw [left_at M roots α xr mr u cr (fun hh => by
            rw [hxr, hg]
            exact hql (fun hp => hh (hpl.mpr hp))),
          right_at M roots β xl ml v cl (fun hh => by
            rw [hxl, hg]
            exact hqr (fun hp => hh (hpr.mpr hp))),
          hyr, hyl]
      have hpl' : LeftPositive α mr ↔ LeftPositive α m := hpl
      have hpr' : RightPositive β ml ↔ RightPositive β m := hpr
      by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
        simp [leftFactor, rightFactor, hpl', hpr', hu, hv, mul_assoc]


private theorem left_upper (roots : M.RootLaws) (a : SL F n) (ha) (x : Pullback M) :
    (left M roots (.upper a ha) x).val.2.val = x.val.2.val := by
  change 1 * x.val.2.val = _
  exact one_mul _

private theorem right_upper (roots : M.RootLaws) (a : SL F n) (ha) (x : Pullback M) :
    (right M roots (.upper a ha) x).val.2.val = x.val.2.val := by
  change x.val.2.val * 1 = _
  exact mul_one _

private theorem left_diagonal (roots : M.RootLaws) (d : M.specialSubgroup) (hd)
    (x : Pullback M) :
    (left M roots (.diagonal d hd) x).val.2.val = d.val * x.val.2.val := rfl

private theorem right_diagonal (roots : M.RootLaws) (d : M.specialSubgroup) (hd)
    (x : Pullback M) :
    (right M roots (.diagonal d hd) x).val.2.val = x.val.2.val * d.val := rfl

private theorem left_central (roots : M.RootLaws) (z : Diagonal.Center F) (x : Pullback M) :
    (left M roots (.central z) x).val.2.val = M.Z z * x.val.2.val := rfl

private theorem right_central (roots : M.RootLaws) (z : Diagonal.Center F) (x : Pullback M) :
    (right M roots (.central z) x).val.2.val = x.val.2.val * M.Z z := rfl

private theorem rightCoordinate_move (β : SimpleRoot n) {g g' : Mat F n}
    {m : Monomial F n} {v : F} (hc : RightCoordinate β g m v)
    (move : (∃ a, Upper a ∧ g' = a * g) ∨
      (∃ d : Fin n → Fˣ, g' = (Monomial.diagonal d).matrix * g)) :
    ∃ m' : Monomial F n, m'.perm = m.perm ∧ RightCoordinate β g' m' v := by
  have hm : Cell g m := by
    obtain ⟨a,b,ha,hb,e,_⟩ := hc
    exact ⟨a,b,ha,hb,e⟩
  rcases move with ⟨a,ha,rfl⟩ | ⟨d,rfl⟩
  · exact ⟨m,rfl,(unipotentUpdate a 1 g m ha upper_one hm).2.2 β v hc⟩
  · exact ⟨(Monomial.diagonal d).mul m, Equiv.ext fun _ => rfl,
      (diagonalUpdate g m d hm).2.2.2 β v hc⟩

private theorem leftCoordinate_move (α : SimpleRoot n) {g g' : Mat F n}
    {m : Monomial F n} {u : F} (hc : LeftCoordinate α g m u)
    (move : (∃ a, Upper a ∧ g' = g * a) ∨
      (∃ d : Fin n → Fˣ, g' = g * (Monomial.diagonal d).matrix)) :
    ∃ m' : Monomial F n, m'.perm = m.perm ∧ LeftCoordinate α g' m' u := by
  have hm : Cell g m := by
    obtain ⟨a,b,ha,hb,e,_⟩ := hc
    exact ⟨a,b,ha,hb,e⟩
  rcases move with ⟨a,ha,rfl⟩ | ⟨d,rfl⟩
  · exact ⟨m,rfl,(unipotentUpdate 1 a g m upper_one ha hm).2.1 α u hc⟩
  · exact ⟨m.mul (Monomial.diagonal d), Equiv.ext fun _ => rfl,
      (diagonalUpdate g m d hm).2.2.1 α u hc⟩

private theorem right_mixed (roots : M.RootLaws) (s : Generator M) (β : SimpleRoot n)
    (x : Pullback M) (z : M.E)
    (hz : ∀ t, (left M roots s t).val.2.val = z * t.val.2.val)
    (move : (∃ a, Upper a ∧ ((left M roots s x).val.1 : Mat F n) = a * (x.val.1 : Mat F n)) ∨
      (∃ d : Fin n → Fˣ, ((left M roots s x).val.1 : Mat F n) =
        (Monomial.diagonal d).matrix * (x.val.1 : Mat F n))) :
    (left M roots s (right M roots (.reflection β) x)).val.2.val =
      (right M roots (.reflection β) (left M roots s x)).val.2.val := by
  classical
  let m := (p x.val.1).val
  let v := (rightCoordinate β x.val.1).val
  have hc : RightCoordinate β (x.val.1 : Mat F n) m v := (rightCoordinate β x.val.1).prop
  obtain ⟨m',hp,hc'⟩ := rightCoordinate_move β hc move
  have hs : RightPositive β m' ↔ RightPositive β m := by unfold RightPositive; rw [hp]
  have he : rightFactor M β m' v = rightFactor M β m v := by
    by_cases hv : v = 0 <;> simp [rightFactor, hv, hs]
  rw [hz, right_reflection M roots β x m v hc, right_reflection M roots β _ m' v hc', hz,
    he, mul_assoc]

private theorem left_mixed (roots : M.RootLaws) (α : SimpleRoot n) (s : Generator M)
    (x : Pullback M) (z : M.E)
    (hz : ∀ t, (right M roots s t).val.2.val = t.val.2.val * z)
    (move : (∃ a, Upper a ∧ ((right M roots s x).val.1 : Mat F n) = (x.val.1 : Mat F n) * a) ∨
      (∃ d : Fin n → Fˣ, ((right M roots s x).val.1 : Mat F n) =
        (x.val.1 : Mat F n) * (Monomial.diagonal d).matrix)) :
    (left M roots (.reflection α) (right M roots s x)).val.2.val =
      (right M roots s (left M roots (.reflection α) x)).val.2.val := by
  classical
  let m := (p x.val.1).val
  let u := (leftCoordinate α x.val.1).val
  have hc : LeftCoordinate α (x.val.1 : Mat F n) m u := (leftCoordinate α x.val.1).prop
  obtain ⟨m',hp,hc'⟩ := leftCoordinate_move α hc move
  have hs : LeftPositive α m' ↔ LeftPositive α m := by unfold LeftPositive; rw [hp]
  have he : leftFactor M α m' u = leftFactor M α m u := by
    by_cases hu : u = 0 <;> simp [leftFactor, hu, hs]
  rw [hz, left_reflection M roots α x m u hc, left_reflection M roots α _ m' u hc', hz,
    he, mul_assoc]

private theorem commute (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E)
    (s t : Generator M) (x : Pullback M) :
    left M roots s (right M roots t x) = right M roots t (left M roots s x) := by
  apply point_ext M
  · simp only [left_matrix, right_matrix, mul_assoc]
  cases s <;> cases t
  all_goals try
    solve
    | simp only [left_upper, right_upper, left_diagonal, right_diagonal, left_central,
        right_central, mul_assoc]
  · rename_i a ha β
    exact right_mixed M roots (.upper a ha) β x 1
      (fun y => (left_upper M roots a ha y).trans (one_mul _).symm)
      (Or.inl ⟨(a : Mat F n),ha,rfl⟩)
  · rename_i d hd β
    apply right_mixed M roots (.diagonal d hd) β x d.val (left_diagonal M roots d hd)
    obtain ⟨a,ha⟩ := hd
    exact Or.inr ⟨a, congrArg (· * (x.val.1 : Mat F n)) ha⟩
  · rename_i α a ha
    exact left_mixed M roots α (.upper a ha) x 1
      (fun y => (right_upper M roots a ha y).trans (mul_one _).symm)
      (Or.inl ⟨(a : Mat F n),ha,rfl⟩)
  · rename_i α d hd
    apply left_mixed M roots α (.diagonal d hd) x d.val (right_diagonal M roots d hd)
    obtain ⟨a,ha⟩ := hd
    exact Or.inr ⟨a, congrArg ((x.val.1 : Mat F n) * ·) ha⟩
  · rename_i α β
    exact congrArg (fun y : Pullback M => y.val.2.val)
      (reflection_commute M roots central α β x)
  · rename_i α z
    exact left_mixed M roots α (.central z) x (M.Z z) (right_central M roots z)
      (Or.inl ⟨1,upper_one,rfl⟩)
  · rename_i z β
    exact right_mixed M roots (.central z) β x (M.Z z) (left_central M roots z)
      (Or.inl ⟨1,upper_one,rfl⟩)

private def actions (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) : Actions M where
  left := left M roots
  right := right M roots
  leftSwap α := signedSwap α 1
  rightSwap β := signedSwap β (-1)
  leftSwap_matrix _ := rfl
  rightSwap_matrix _ := rfl
  left_matrix := left_matrix M roots
  right_matrix := right_matrix M roots
  left_upper a ha x := Subtype.ext (left_upper M roots a ha x)
  right_upper a ha x := Subtype.ext (right_upper M roots a ha x)
  left_diagonal _ _ _ := rfl
  right_diagonal _ _ _ := rfl
  left_central := left_central M roots
  right_central := right_central M roots
  left_reflection α x m u _ := left_reflection M roots α x m u
  right_reflection β x m v _ := right_reflection M roots β x m v
  commute := commute M roots central


section Padding

private def splitBlock (hnk : n ≤ k) : Fin n ⊕ Fin (k - n) ≃ Fin k :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnk))

private theorem splitBlock_left (hnk : n ≤ k) (i : Fin n) :
    splitBlock hnk (Sum.inl i) = i.castLE hnk := rfl

private theorem splitBlock_right (hnk : n ≤ k) (i : Fin (k - n)) :
    n ≤ (splitBlock hnk (Sum.inr i) : ℕ) :=
  show n ≤ n + (i : ℕ) from Nat.le_add_right _ _

private theorem pad_entry (A : Mat F n) (hnk : n ≤ k) (i j : Fin n) :
    padMatrix A hnk (i.castLE hnk) (j.castLE hnk) = A i j := by
  unfold padMatrix
  simp only [of_apply, dite_eq_left (show (i.castLE hnk : ℕ) < n from i.isLt),
    dite_eq_left (show (j.castLE hnk : ℕ) < n from j.isLt)]
  rfl

private theorem pad_as_blocks (A : Mat F n) (hnk : n ≤ k) :
    padMatrix A hnk = reindex (splitBlock hnk) (splitBlock hnk)
      (fromBlocks A 0 0 (1 : Mat F (k - n))) := by
  ext i j
  obtain ⟨i, rfl⟩ := (splitBlock hnk).surjective i
  obtain ⟨j, rfl⟩ := (splitBlock hnk).surjective j
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · simpa only [splitBlock_left, fromBlocks_apply₁₁] using pad_entry A hnk i j
  · simp [padMatrix, splitBlock_left, not_lt_of_ge (splitBlock_right hnk j)]
  · simp [padMatrix, splitBlock_left, not_lt_of_ge (splitBlock_right hnk i)]
  · simp only [padMatrix, of_apply, not_lt_of_ge (splitBlock_right hnk i),
      not_lt_of_ge (splitBlock_right hnk j), dite_false, ite_false, fromBlocks_apply₂₂,
      Matrix.one_apply, (splitBlock hnk).injective.eq_iff, Sum.inr.injEq]

private theorem pad_mul (A B : Mat F n) (hnk : n ≤ k) :
    padMatrix (A * B) hnk = padMatrix A hnk * padMatrix B hnk := by
  simp only [pad_as_blocks, reindex_apply]
  rw [submatrix_mul_equiv]
  simp [fromBlocks_multiply]

private theorem pad_det (A : Mat F n) (hnk : n ≤ k) : (padMatrix A hnk).det = A.det := by
  rw [pad_as_blocks, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

private theorem pad_upper (A : Mat F n) (hnk : n ≤ k) (ha : Upper A) :
    Upper (padMatrix A hnk) := by
  constructor
  · intro i j hij
    unfold padMatrix
    simp only [of_apply]
    split_ifs with hi hj hj
    · exact ha.1 _ _ hij
    · rfl
    · rfl
    · exact Matrix.one_apply_ne (ne_of_gt hij)
  · intro i
    by_cases hi : (i : ℕ) < n
    · simpa [padMatrix, hi] using ha.2 (i.castLT hi)
    · simp [padMatrix, hi]

private def padSL (hnk : n ≤ k) (g : SL F n) : SL F k :=
  ⟨padMatrix (g : Mat F n) hnk, (pad_det _ _).trans g.prop⟩

private theorem padSL_mul (hnk : n ≤ k) (g t : SL F n) :
    padSL hnk (g * t) = padSL hnk g * padSL hnk t :=
  Subtype.ext (pad_mul (g : Mat F n) (t : Mat F n) hnk)

private theorem padSL_one (hnk : n ≤ k) : padSL hnk (1 : SL F n) = 1 := by
  apply Subtype.ext
  change padMatrix (1 : Mat F n) hnk = 1
  ext i j
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
  · simp [padMatrix, hi, hj, Matrix.one_apply, Fin.ext_iff]
  · have hne : i ≠ j := fun e => hj (e ▸ hi)
    simp [padMatrix, hi, hj, Matrix.one_apply, hne]
  · have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp [padMatrix, hi, hj, Matrix.one_apply, hne]
  · simp [padMatrix, hi, hj]

private def padMonomial (hnk : n ≤ k) (m : Monomial F n) : Monomial F k :=
  ⟨m.perm.viaEmbedding (Fin.castLEEmb hnk), Diagonal.padTuple m.weight⟩

private theorem pad_perm (hnk : n ≤ k) (m : Monomial F n) (j : Fin n) :
    (padMonomial hnk m).perm (j.castLE hnk) = (m.perm j).castLE hnk :=
  Equiv.Perm.viaEmbedding_apply m.perm (Fin.castLEEmb hnk) j

private theorem pad_perm_out (hnk : n ≤ k) (m : Monomial F n) (j : Fin k)
    (hj : ¬ (j : ℕ) < n) : (padMonomial hnk m).perm j = j :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ fun ⟨i, hi⟩ => hj (hi ▸ i.isLt)

private theorem pad_perm_symm (hnk : n ≤ k) (m : Monomial F n) (j : Fin n) :
    (padMonomial hnk m).perm.symm (j.castLE hnk) = (m.perm.symm j).castLE hnk :=
  (Equiv.symm_apply_eq _).mpr (by rw [pad_perm, Equiv.apply_symm_apply])

private theorem pad_weight (hnk : n ≤ k) (m : Monomial F n) (j : Fin n) :
    (padMonomial hnk m).weight (j.castLE hnk) = m.weight j :=
  MilnorAlgebra.Diagonal.padTuple_castLE hnk m.weight j

private theorem pad_monomial_matrix (hnk : n ≤ k) (m : Monomial F n) :
    (padMonomial hnk m).matrix = padMatrix m.matrix hnk := by
  ext i j
  change (if i = (padMonomial hnk m).perm j then ((padMonomial hnk m).weight j : F) else 0) = _
  by_cases hj : (j : ℕ) < n
  · obtain ⟨j, rfl⟩ : ∃ j₀ : Fin n, j₀.castLE hnk = j := ⟨j.castLT hj, rfl⟩
    rw [pad_perm, pad_weight]
    by_cases hi : (i : ℕ) < n
    · obtain ⟨i, rfl⟩ : ∃ i₀ : Fin n, i₀.castLE hnk = i := ⟨i.castLT hi, rfl⟩
      rw [pad_entry]
      simp [KTheoryFoundations.Specs.Bruhat.Monomial.matrix, Fin.ext_iff]
    · have hne : i ≠ (m.perm j).castLE hnk := fun e => hi (e.symm ▸ (m.perm j).isLt)
      simp [padMatrix, hi, j.isLt, hne]
  · rw [pad_perm_out hnk m j hj]
    have hw : (padMonomial hnk m).weight j = 1 := by
      simp [padMonomial, Diagonal.padTuple, hj]
    rw [hw]
    by_cases hi : (i : ℕ) < n
    · have hne : i ≠ j := fun e => hj (e ▸ hi)
      simp [padMatrix, hi, hj, hne]
    · simp [padMatrix, hi, hj, Matrix.one_apply]

private theorem pad_diagonal (hnk : n ≤ k) (d : Fin n → Fˣ) :
    padMatrix (Monomial.diagonal d).matrix hnk =
      (Monomial.diagonal (Diagonal.padTuple d : Fin k → Fˣ)).matrix := by
  rw [← pad_monomial_matrix]
  have hp : (padMonomial hnk (Monomial.diagonal d)).perm = Equiv.refl _ := by
    apply Equiv.ext
    intro j
    by_cases hj : (j : ℕ) < n
    · obtain ⟨j, rfl⟩ : ∃ j₀ : Fin n, j₀.castLE hnk = j := ⟨j.castLT hj, rfl⟩
      exact pad_perm hnk _ j
    · exact pad_perm_out hnk _ j hj
  apply congrArg KTheoryFoundations.Specs.Bruhat.Monomial.matrix
  exact congrArg (fun x => (⟨x, Diagonal.padTuple d⟩ : Monomial F k)) hp

private theorem pad_w (hnk : n ≤ k) (α : SimpleRoot n) (t : Fˣ) :
    padMatrix (α.w t).matrix hnk = ((padRoot hnk α).w t).matrix := by
  rw [← pad_monomial_matrix]
  apply congrArg KTheoryFoundations.Specs.Bruhat.Monomial.matrix
  have hp : (padMonomial hnk (α.w t)).perm = (padRoot hnk α).swap := by
    apply Equiv.ext
    intro j
    by_cases hj : (j : ℕ) < n
    · obtain ⟨j, rfl⟩ : ∃ j₀ : Fin n, j₀.castLE hnk = j := ⟨j.castLT hj, rfl⟩
      rw [pad_perm]
      change (Equiv.swap α.row α.col j).castLE hnk =
        Equiv.swap (α.row.castLE hnk) (α.col.castLE hnk) (j.castLE hnk)
      by_cases hr : j = α.row
      · subst j
        simp
      · by_cases hc : j = α.col
        · subst j
          simp
        · have hri := (Fin.castLEEmb hnk).injective.ne hr
          have hci := (Fin.castLEEmb hnk).injective.ne hc
          rw [Equiv.swap_apply_of_ne_of_ne hr hc]
          exact (Equiv.swap_apply_of_ne_of_ne hri hci).symm
    · have hr : j ≠ α.row.castLE hnk := fun e => hj (e.symm ▸ α.row.isLt)
      have hc : j ≠ α.col.castLE hnk := fun e => hj (e.symm ▸ α.col.isLt)
      rw [pad_perm_out _ _ _ hj]
      exact (Equiv.swap_apply_of_ne_of_ne hr hc).symm
  have hw : (padMonomial hnk (α.w t)).weight = ((padRoot hnk α).w t).weight := by
    funext j
    by_cases hj : (j : ℕ) < n
    · obtain ⟨j, rfl⟩ : ∃ j₀ : Fin n, j₀.castLE hnk = j := ⟨j.castLT hj, rfl⟩
      rw [pad_weight]
      simp [SimpleRoot.w, padRoot, Fin.ext_iff]
    · have hr : j ≠ α.row.castLE hnk := fun e => hj (e.symm ▸ α.row.isLt)
      have hc : j ≠ α.col.castLE hnk := fun e => hj (e.symm ▸ α.col.isLt)
      change Diagonal.padTuple (α.w t).weight j =
        if j = α.row.castLE hnk then -t⁻¹ else if j = α.col.castLE hnk then t else 1
      simp [Diagonal.padTuple, hj, hr, hc]
  exact (congrArg₂ Monomial.mk hp hw : _ = _)

private theorem pad_cell (hnk : n ≤ k) {g : Mat F n} {m : Monomial F n} (hm : Cell g m) :
    Cell (padMatrix g hnk) (padMonomial hnk m) := by
  obtain ⟨a,b,ha,hb,e⟩ := hm
  refine ⟨padMatrix a hnk, padMatrix b hnk, pad_upper a hnk ha, pad_upper b hnk hb, ?_⟩
  rw [e, pad_mul, pad_mul, pad_monomial_matrix]

private theorem pad_leftCoordinate (hnk : n ≤ k) {α : SimpleRoot n} {g : Mat F n}
    {m : Monomial F n} {u : F} (hc : LeftCoordinate α g m u) :
    LeftCoordinate (padRoot hnk α) (padMatrix g hnk) (padMonomial hnk m) u := by
  obtain ⟨a,b,ha,hb,e,hu⟩ := hc
  refine ⟨_,_,pad_upper a hnk ha,pad_upper b hnk hb,?_,?_⟩
  · rw [e, pad_mul, pad_mul, pad_monomial_matrix]
  · simpa only [padRoot, pad_entry] using hu

private theorem pad_rightCoordinate (hnk : n ≤ k) {β : SimpleRoot n} {g : Mat F n}
    {m : Monomial F n} {v : F} (hc : RightCoordinate β g m v) :
    RightCoordinate (padRoot hnk β) (padMatrix g hnk) (padMonomial hnk m) v := by
  obtain ⟨a,b,ha,hb,e,hv⟩ := hc
  refine ⟨_,_,pad_upper a hnk ha,pad_upper b hnk hb,?_,?_⟩
  · rw [e, pad_mul, pad_mul, pad_monomial_matrix]
  · simpa only [padRoot, pad_entry] using hv

end Padding


section Compatibility

variable {M : Model F n} {N : Model F k} (hnk : n ≤ k) (b : M.E →* N.E)

private theorem pad_leftPositive (α : SimpleRoot n) (m : Monomial F n) :
    LeftPositive (padRoot hnk α) (padMonomial hnk m) ↔ LeftPositive α m := by
  simp only [LeftPositive, padRoot, pad_perm_symm]
  rfl

private theorem pad_rightPositive (β : SimpleRoot n) (m : Monomial F n) :
    RightPositive (padRoot hnk β) (padMonomial hnk m) ↔ RightPositive β m := by
  simp only [RightPositive, padRoot, pad_perm]
  rfl

variable (bw : ∀ (α : SimpleRoot n) (t : Fˣ), b (w M α t) = w N (padRoot hnk α) t)

include bw in
private theorem pad_leftFactor (α : SimpleRoot n) (m : Monomial F n) (u : F) :
    b (leftFactor M α m u) = leftFactor N (padRoot hnk α) (padMonomial hnk m) u := by
  classical
  have bh (t : Fˣ) : b (h M α t) = h N (padRoot hnk α) t := by
    change b (w M α t * w M α (-1)) = w N _ t * w N _ (-1)
    rw [map_mul, bw, bw]
  by_cases hu : u = 0
  · simp only [leftFactor, dite_eq_left hu]
    exact bw α 1
  · by_cases hp : LeftPositive α m
    · have hp' := (pad_leftPositive hnk α m).mpr hp
      simp only [leftFactor, dite_eq_right hu, ite_eq_left hp, ite_eq_left hp']
      exact bw α 1
    · have hp' := mt (pad_leftPositive hnk α m).mp hp
      simp only [leftFactor, dite_eq_right hu, ite_eq_right hp, ite_eq_right hp', map_inv]
      exact congrArg Inv.inv (bh (Units.mk0 u hu))

include bw in
private theorem pad_rightFactor (β : SimpleRoot n) (m : Monomial F n) (v : F) :
    b (rightFactor M β m v) = rightFactor N (padRoot hnk β) (padMonomial hnk m) v := by
  classical
  have bh (t : Fˣ) : b (h M β t) = h N (padRoot hnk β) t := by
    change b (w M β t * w M β (-1)) = w N _ t * w N _ (-1)
    rw [map_mul, bw, bw]
  by_cases hv : v = 0
  · simp only [rightFactor, dite_eq_left hv]
    exact bw β (-1)
  · by_cases hp : RightPositive β m
    · have hp' := (pad_rightPositive hnk β m).mpr hp
      simp only [rightFactor, dite_eq_right hv, ite_eq_left hp, ite_eq_left hp']
      exact bw β (-1)
    · have hp' := mt (pad_rightPositive hnk β m).mp hp
      simp only [rightFactor, dite_eq_right hv, ite_eq_right hp, ite_eq_right hp']
      exact bh (Units.mk0 v hv)

variable (bmat : ∀ x, N.matrixOf (b x) = padMatrix (M.matrixOf x) hnk)
variable (bmem : ∀ {x}, x ∈ M.specialSubgroup → b x ∈ N.specialSubgroup)

private def padPoint (x : Pullback M) : Pullback N :=
  ⟨⟨padSL hnk x.val.1, ⟨b x.val.2.val, bmem x.val.2.prop⟩⟩, by
    obtain ⟨m,hm,hc⟩ := x.prop
    refine ⟨padMonomial hnk m, ?_, pad_cell hnk hc⟩
    rw [bmat, hm, pad_monomial_matrix]⟩

include bmat in
private theorem padded_matrix {s : Generator M} {t : Generator N} (hs : PaddedGenerator hnk b s t)
    (S : SimpleRoot n → SL F n) (T : SimpleRoot k → SL F k) (e : Fˣ)
    (hS : ∀ α, (S α : Mat F n) = (α.w e).matrix)
    (hT : ∀ β, (T β : Mat F k) = (β.w e).matrix) :
    padSL hnk (generatorMatrix S s) = generatorMatrix T t := by
  cases hs with
  | @upper a a' ha ha' eq => exact Subtype.ext eq.symm
  | @diagonal d d' hd hd' eq =>
    apply Subtype.ext
    change padMatrix (M.matrixOf d.val) hnk = N.matrixOf d'.val
    rw [eq, bmat]
  | reflection α =>
    apply Subtype.ext
    change padMatrix (S α : Mat F n) hnk = (T (padRoot hnk α) : Mat F k)
    rw [hS, hT, pad_w]
  | central _ => exact padSL_one hnk

include bmat bmem in
private theorem padded_exists (s : Generator M) : ∃ t, PaddedGenerator hnk b s t := by
  cases s with
  | upper a ha =>
    exact ⟨.upper (padSL hnk a) (pad_upper _ hnk ha), .upper rfl⟩
  | diagonal d hd =>
    obtain ⟨w, hw⟩ := hd
    let d' : N.specialSubgroup := ⟨b d.val,bmem d.prop⟩
    have hd' : ∃ w : Fin k → Fˣ, N.matrixOf d'.val = (Monomial.diagonal w).matrix := by
      refine ⟨Diagonal.padTuple w, ?_⟩
      change N.matrixOf (b d.val) = _
      rw [bmat, hw, pad_diagonal]
    exact ⟨.diagonal d' hd', .diagonal rfl⟩
  | reflection α => exact ⟨_, .reflection α⟩
  | central z => exact ⟨_, .central z⟩

include bw bmat bmem in
private theorem block_compatible (A : Actions M) (B : Actions N)
    (binj : Function.Injective b) (bz : ∀ z, b (M.Z z) = N.Z z) :
    BlockCompatible A B hnk b := by
  let inc := padPoint hnk b bmat bmem
  have ig (x : Pullback M) : (inc x).val.1 = padSL hnk x.val.1 := rfl
  have im (x : Pullback M) : (inc x).val.2.val = b x.val.2.val := rfl
  refine ⟨inc, ?_, fun x => ⟨rfl,rfl⟩, padded_exists hnk b bmat bmem, ?_⟩
  · intro x y e
    apply point_ext M
    · apply Subtype.ext
      ext i j
      have ev := congrArg (fun x : Pullback N => (x.val.1 : Mat F k)
        (i.castLE hnk) (j.castLE hnk)) e
      change padMatrix (x.val.1 : Mat F n) hnk _ _ =
        padMatrix (y.val.1 : Mat F n) hnk _ _ at ev
      simpa only [pad_entry] using ev
    · exact binj (congrArg (fun x : Pullback N => x.val.2.val) e)
  intro s t hp x
  have hl : (inc (A.left s x)).val.1 = (B.left t (inc x)).val.1 := by
    rw [ig, A.left_matrix, B.left_matrix, padSL_mul, ig,
      padded_matrix hnk b bmat hp _ _ 1 A.leftSwap_matrix B.leftSwap_matrix]
  have hr : (inc (A.right s x)).val.1 = (B.right t (inc x)).val.1 := by
    rw [ig, A.right_matrix, B.right_matrix, padSL_mul, ig,
      padded_matrix hnk b bmat hp _ _ (-1) A.rightSwap_matrix B.rightSwap_matrix]
  refine ⟨point_ext N hl ?_, point_ext N hr ?_⟩
  · rw [im]
    cases hp with
    | upper eq => rw [A.left_upper, B.left_upper, im]
    | diagonal eq =>
        rw [A.left_diagonal, B.left_diagonal]
        change b (_ * _) = _ * (inc x).val.2.val
        rw [map_mul, eq, im]
    | central z => rw [A.left_central, B.left_central, map_mul, bz, im]
    | reflection α =>
      let m := (p x.val.1).val
      let u := leftCoordinate α x.val.1
      have hm : M.matrixOf x.val.2.val = m.matrix := point_matrix M x (p_cell x.val.1)
      have hm' : N.matrixOf (inc x).val.2.val = (padMonomial hnk m).matrix := by
        rw [im, bmat, hm, pad_monomial_matrix]
      rw [A.left_reflection α x m u.val hm u.prop,
        B.left_reflection _ _ _ _ hm' (pad_leftCoordinate hnk u.prop),
        map_mul, pad_leftFactor hnk b bw, im]
  · rw [im]
    cases hp with
    | upper eq => rw [A.right_upper, B.right_upper, im]
    | diagonal eq =>
        rw [A.right_diagonal, B.right_diagonal]
        change b (_ * _) = (inc x).val.2.val * _
        rw [map_mul, eq, im]
    | central z => rw [A.right_central, B.right_central, map_mul, bz, im]
    | reflection β =>
      let m := (p x.val.1).val
      let v := rightCoordinate β x.val.1
      have hm : M.matrixOf x.val.2.val = m.matrix := point_matrix M x (p_cell x.val.1)
      have hm' : N.matrixOf (inc x).val.2.val = (padMonomial hnk m).matrix := by
        rw [im, bmat, hm, pad_monomial_matrix]
      rw [A.right_reflection β x m v.val hm v.prop,
        B.right_reflection _ _ _ _ hm' (pad_rightCoordinate hnk v.prop),
        map_mul, pad_rightFactor hnk b bw, im]

end Compatibility

theorem compatibleActions : CompatibleActions := by
  intro F _ M b h roots central
  refine ⟨fun n => actions (M n) (roots n) (central n), ?_⟩
  intro n k hnk
  have bw (α : SimpleRoot n.val) (t : Fˣ) :
      b n k hnk (w (M n) α t) = w (M k) (padRoot hnk α) t :=
    h.2.2.2.2.1 n k hnk α.row α.col (rootNe α) t
  have bmat (x : (M n).E) :
      (M k).matrixOf (b n k hnk x) = padMatrix ((M n).matrixOf x) hnk := by
    change ((M k).p (b n k hnk x)).1.val = _
    rw [h.2.2.2.2.2.2 n k hnk x]
    ext i j
    exact ALG02GroupTheory.Extensions.StableSteinberg.blockGL_apply hnk _ i j
  exact block_compatible hnk (b n k hnk) bw bmat (h.2.2.2.2.2.1 n k hnk _)
    _ _ (h.2.2.1 n k hnk) (h.2.2.2.1 n k hnk)

theorem construction : Construction := by
  intro F _
  obtain ⟨M,p,b,h,hM⟩ := KTheoryFoundations.Milnor.MonomialExtension.construction F
  exact ⟨M,p,b,h,hM,compatibleActions M b h (fun n => (hM n).2.2.2.2.1)
    (fun n => (hM n).2.2.1)⟩

end KTheoryFoundations.BruhatActions
