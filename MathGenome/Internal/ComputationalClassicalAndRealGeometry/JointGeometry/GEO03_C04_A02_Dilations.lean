import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Overlap
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Onto
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Dilations
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.ProjectivePlane

universe u v

variable {P : ProjectivePlane.{u, v}} {H : P.Line} {J : P.Point}

local notation "D" => P.deleteLine H
local notation "A" => P.deleteLineAffine H
local notation "L" => P.PencilLine H J
local notation "On" => P.pencilPoint H J
local notation "Image" => OverlapSpec.IsImage P H J
local notation "ParJoins" => OverlapSpec.ParallelJoins P H

open private affine_join_side affine_line_eq parallel_line_eq pencil_point_ne pencil_point_off
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Overlap

private theorem exists_point_on_other_pencil_line (l : L) : ∃ (m : L) (X : (D).Point),
    l ≠ m ∧ On m X := by
  obtain ⟨x, hxl, hxH⟩ := P.exists_point_outside_two_lines l.val.val H
  let X : (D).Point := ⟨x, hxH⟩
  have hxJ : X.val ≠ J := fun h => hxl (h.symm ▸ l.property)
  obtain ⟨m, hm, _⟩ := P.existsUnique_pencilLine H J X hxJ
  exact ⟨m, X, fun e => hxl (e.symm ▸ hm.1), hm⟩

private theorem exists_glued_pencil_map (hD : P.Desarguesian)
    (h3 : PencilDilationSpec.ThreePointsPerLine P H)
    {l : L} {U U' : (D).Point} (hU : On l U) (hU' : On l U') (hUU' : U ≠ U') :
    ∃ f : (D).Point → (D).Point,
      f U = U' ∧
      (∀ X : (D).Point, X.val = J → f X = X) ∧
      (∀ (m : L) (X : (D).Point), On m X → X ≠ f X ∧ On m (f X)) ∧
      (∀ (m n : L) (B X : (D).Point), l ≠ m → m ≠ n → On m B → On n X →
        Image n B (f B) X (f X)) := by
  classical
  obtain ⟨m₀, B₀, hlm₀, hB₀⟩ := exists_point_on_other_pencil_line l
  obtain ⟨B₀', hB₀B₀', _⟩ :=
    (P.pencil_image_existsUnique H J l m₀ U U' B₀ hlm₀ hU hU' hUU' hB₀).1
  have hB₀' :=
    (P.pencil_image_existsUnique H J l m₀ U U' B₀ hlm₀ hU hU' hUU' hB₀).2 B₀' hB₀B₀'
  have hex (X : (D).Point) : ∃ Y : (D).Point,
      (X.val = J → Y = X) ∧
      (On l X → Image l B₀ B₀' X Y) ∧
      ∀ m : L, l ≠ m → On m X → Image m U U' X Y := by
    by_cases hXJ : X.val = J
    · exact ⟨X, fun _ => rfl, fun h => (h.2 hXJ).elim, fun _ _ h => (h.2 hXJ).elim⟩
    · obtain ⟨n, hn, hnuniq⟩ := P.existsUnique_pencilLine H J X hXJ
      by_cases hln : l = n
      · have hX : On l X := hln.symm ▸ hn
        obtain ⟨Y, hY, _⟩ :=
          (P.pencil_image_existsUnique H J m₀ l B₀ B₀' X hlm₀.symm
            hB₀ hB₀'.2 hB₀'.1 hX).1
        exact ⟨Y, fun h => (hXJ h).elim, fun _ => hY,
          fun m hlm hm => (hlm (hln.trans (hnuniq m hm).symm)).elim⟩
      · obtain ⟨Y, hY, _⟩ :=
          (P.pencil_image_existsUnique H J l n U U' X hln hU hU' hUU' hn).1
        exact ⟨Y, fun h => (hXJ h).elim, fun h => (hln (hnuniq l h)).elim,
          fun m _ hm => (hnuniq m hm).symm ▸ hY⟩
  let f (X : (D).Point) := Classical.choose (hex X)
  have himage (X : (D).Point) := Classical.choose_spec (hex X)
  have hbase := (P.pencil_image_rebase H J hD l m₀ U U' B₀ B₀'
    hlm₀ hU hU' hUU' hB₀ hB₀B₀').1
  obtain ⟨V, _, hV⟩ :=
    (P.pencil_image_existsUnique H J m₀ l B₀ B₀' U hlm₀.symm hB₀ hB₀'.2 hB₀'.1 hU).1
  refine ⟨f, (hV (f U) ((himage U).2.1 hU)).trans (hV U' hbase).symm,
    fun X => (himage X).1, ?_, ?_⟩
  · intro m X hX
    by_cases hlm : l = m
    · subst m
      exact (P.pencil_image_existsUnique H J m₀ l B₀ B₀' X hlm₀.symm
        hB₀ hB₀'.2 hB₀'.1 hX).2 (f X) ((himage X).2.1 hX)
    · exact (P.pencil_image_existsUnique H J l m U U' X hlm hU hU' hUU' hX).2
        (f X) ((himage X).2.2 m hlm hX)
  · intro m n B X hlm hmn hB hX
    have hBB' := (himage B).2.2 m hlm hB
    by_cases hln : l = n
    · subst n
      have hB' := (P.pencil_image_existsUnique H J l m U U' B hlm hU hU' hUU' hB).2
        (f B) hBB'
      obtain ⟨Y, hY, _⟩ :=
        (P.pencil_image_existsUnique H J m l B (f B) X hmn hB hB'.2 hB'.1 hX).1
      have heq : Y = f X := P.pencil_image_independent H J hD h3 l m m₀
        U U' B (f B) B₀ B₀' X Y (f X) hlm hlm₀ hU hU' hUU' hX hB hB₀
        hBB' hB₀B₀' hY ((himage X).2.1 hX)
      exact heq ▸ hY
    · exact (P.pencil_image_rebase H J hD l m U U' B (f B)
        hlm hU hU' hUU' hB hBB').2 n X (f X) hln hmn hX ((himage X).2.2 n hln hX)

private theorem parallelJoins_swap {X Y X' Y' : (D).Point}
    (h : ParJoins X Y X' Y') : ParJoins Y X Y' X' := by
  obtain ⟨s, t, hs, ht, hst⟩ := h
  exact ⟨s, t, ⟨hs.2, hs.1⟩, ⟨ht.2, ht.1⟩, hst⟩

private theorem parallelJoins_iff {X Y X' Y' : (D).Point}
    (hXY : X ≠ Y) (hXY' : X' ≠ Y') :
    ParJoins X Y X' Y' ↔ (D).Parallel ((A).join hXY) ((A).join hXY') := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    rwa [affine_line_eq hXY hs (affine_join_side hXY),
      affine_line_eq hXY' ht (affine_join_side hXY')] at hp
  · intro hp
    exact ⟨_, _, affine_join_side hXY, affine_join_side hXY', hp⟩

private theorem parallelJoins_of_distinct_pencil_lines
    {f : (D).Point → (D).Point} {l : L}
    (hrebase : ∀ (m n : L) (B X : (D).Point), l ≠ m → m ≠ n →
      On m B → On n X → Image n B (f B) X (f X))
    {m n : L} {X Y : (D).Point} (hmn : m ≠ n) (hX : On m X) (hY : On n Y) :
    ParJoins X Y (f X) (f Y) := by
  classical
  by_cases hlm : l = m
  · exact parallelJoins_swap (hrebase n m Y X (hlm.trans_ne hmn) hmn.symm hY hX).2
  · exact (hrebase m n X Y hlm hmn hX hY).2

private theorem image_ne_of_same_pencil_line
    {f : (D).Point → (D).Point} {m n : L} {X Y B : (D).Point}
    (hmn : m ≠ n) (hXY : X ≠ Y) (hB : On n B) (hX : On m X) (hY : On m Y)
    (hfB : On n (f B)) (hfX : On m (f X))
    (hBX : ParJoins B X (f B) (f X)) (hBY : ParJoins B Y (f B) (f Y)) :
    f X ≠ f Y := by
  intro heq
  obtain ⟨s, t, hs, ht, hst⟩ := hBX
  obtain ⟨s', t', hs', ht', hst'⟩ := hBY
  have htt' := affine_line_eq (pencil_point_ne hmn.symm hfB hfX) ht
    ⟨ht'.1, heq.symm ▸ ht'.2⟩
  have hpar := (A).parallel_equivalence
  have hss' := parallel_line_eq hs.1 hs'.1 (hpar.trans hst (hpar.symm (htt'.symm ▸ hst')))
  have hsm : s = m.val := affine_line_eq hXY ⟨hs.2, hss'.symm ▸ hs'.2⟩ ⟨hX.1, hY.1⟩
  exact pencil_point_off hmn.symm hB (hsm ▸ hs.1)

private theorem pair_from_center {f : (D).Point → (D).Point} {X Y : (D).Point}
    {m : L} (hX : X.val = J) (hfX : f X = X) (hY : On m Y) (hfY : On m (f Y)) :
    f X ≠ f Y ∧ ParJoins X Y (f X) (f Y) := by
  have hXm : (D).Incident X m.val := hX.symm ▸ m.property
  refine ⟨?_, m.val, m.val, ⟨hXm, hY.1⟩, ⟨hfX.symm ▸ hXm, hfY.1⟩, Or.inl rfl⟩
  intro heq
  exact hfY.2 ((congrArg Subtype.val (heq.symm.trans hfX)).trans hX)

private theorem glued_map_pairs {f : (D).Point → (D).Point} {l : L}
    (hfix : ∀ X : (D).Point, X.val = J → f X = X)
    (hmove : ∀ (m : L) (X : (D).Point), On m X → X ≠ f X ∧ On m (f X))
    (hrebase : ∀ (m n : L) (B X : (D).Point), l ≠ m → m ≠ n →
      On m B → On n X → Image n B (f B) X (f X))
    {X Y : (D).Point} (hXY : X ≠ Y) :
    f X ≠ f Y ∧ ParJoins X Y (f X) (f Y) := by
  classical
  by_cases hXJ : X.val = J
  · have hYJ : Y.val ≠ J := fun e => hXY (Subtype.ext (hXJ.trans e.symm))
    obtain ⟨n, hY, _⟩ := P.existsUnique_pencilLine H J Y hYJ
    exact pair_from_center hXJ (hfix X hXJ) hY (hmove n Y hY).2
  by_cases hYJ : Y.val = J
  · obtain ⟨m, hX, _⟩ := P.existsUnique_pencilLine H J X hXJ
    have h := pair_from_center hYJ (hfix Y hYJ) hX (hmove m X hX).2
    exact ⟨h.1.symm, parallelJoins_swap h.2⟩
  obtain ⟨m, hX, _⟩ := P.existsUnique_pencilLine H J X hXJ
  obtain ⟨n, hY, _⟩ := P.existsUnique_pencilLine H J Y hYJ
  have hfX := (hmove m X hX).2
  have hfY := (hmove n Y hY).2
  by_cases hmn : m = n
  · subst n
    obtain ⟨k, B, hmk, hB⟩ := exists_point_on_other_pencil_line m
    have hBX := parallelJoins_of_distinct_pencil_lines hrebase hmk.symm hB hX
    have hBY := parallelJoins_of_distinct_pencil_lines hrebase hmk.symm hB hY
    exact ⟨image_ne_of_same_pencil_line hmk hXY hB hX hY (hmove k B hB).2 hfX hBX hBY,
      m.val, m.val, ⟨hX.1, hY.1⟩, ⟨hfX.1, hfY.1⟩, Or.inl rfl⟩
  · exact ⟨pencil_point_ne hmn hfX hfY,
      parallelJoins_of_distinct_pencil_lines hrebase hmn hX hY⟩

variable (P H J) in
/-- A nontrivial prescribed move along a pencil extends to a dilation of
the entire deletion, preserving every line in the pencil. -/
theorem exists_pencil_dilation (hD : P.Desarguesian)
    (h3 : PencilDilationSpec.ThreePointsPerLine P H)
    (l : L) (U U' : (D).Point) (hU : On l U) (hU' : On l U') (hUU' : U ≠ U') :
    ∃ f : (D).Point ≃ (D).Point, (A).IsDilation f ∧ f U = U' ∧
      (∀ (m : L) (X : (D).Point), (D).Incident (f X) m.val ↔ (D).Incident X m.val) ∧
      (∀ X : (D).Point, X.val ≠ J → X ≠ f X) ∧
      (∀ X : (D).Point, X.val = J → f X = X) := by
  classical
  obtain ⟨f, hUimage, hfix, hmove, hrebase⟩ := exists_glued_pencil_map hD h3 hU hU' hUU'
  have hpairs {X Y : (D).Point} (hXY : X ≠ Y) :=
    glued_map_pairs hfix hmove hrebase hXY
  have hf : Function.Injective f := by
    intro X Y h
    exact Classical.byContradiction fun hXY => (hpairs hXY).1 h
  have hpres : (A).PreservesJoinDirections f hf := by
    intro X Y h
    exact (parallelJoins_iff h (fun e => h (hf e))).1 (hpairs h).2
  let e := Equiv.ofBijective f ⟨hf, (A).surjective_of_preservesJoinDirections f hf hpres⟩
  refine ⟨e, hpres, hUimage, ?_, ?_, hfix⟩
  · intro m X
    change (D).Incident (f X) m.val ↔ (D).Incident X m.val
    by_cases hXJ : X.val = J
    · rw [hfix X hXJ]
    · obtain ⟨n, hX, _⟩ := P.existsUnique_pencilLine H J X hXJ
      have hfX := (hmove n X hX).2
      by_cases hnm : n = m
      · subst m
        exact iff_of_true hfX.1 hX.1
      · exact iff_of_false (pencil_point_off hnm hfX) (pencil_point_off hnm hX)
  · intro X hXJ
    obtain ⟨m, hX, _⟩ := P.existsUnique_pencilLine H J X hXJ
    exact (hmove m X hX).1

/-- Incidence formulation of the pencil dilation on the raw deletion. -/
theorem exists_pencil_dilation_incidence : PencilDilationSpec.existsDilation.{u, v} := by
  intro P H hD h3 J l U U' hU hU' hUU'
  obtain ⟨f, hf, hUimage, hlines, hmove, hfix⟩ :=
    P.exists_pencil_dilation H J hD h3 l U U' hU hU' hUU'
  exact ⟨f, fun _ _ h => (parallelJoins_iff h (fun e => h (f.injective e))).2 (hf h),
    hUimage, hlines, hmove, hfix⟩

variable (P H) in
/-- The ideal center on the join of two ordinary points gives a dilation with
no fixed point carrying the first point to the second. -/
theorem exists_fixedPointFree_dilation (hD : P.Desarguesian)
    (h3 : PencilDilationSpec.ThreePointsPerLine P H)
    {U U' : (D).Point} (hUU' : U ≠ U') :
    ∃ f : (D).Point ≃ (D).Point, (A).IsDilation f ∧ f U = U' ∧
      ∀ X : (D).Point, X ≠ f X := by
  let s : (D).Line := (A).join hUU'
  let j := P.deletedLineIntersection H s
  let l : P.PencilLine H j.val :=
    ⟨s, (P.deletedLineIntersection_eq_iff H s j).1 rfl⟩
  have hOff (X : (D).Point) : X.val ≠ j.val := fun h => X.property (h.symm ▸ j.property)
  have hs := affine_join_side hUU'
  obtain ⟨f, hf, hUimage, _, hmove, _⟩ :=
    P.exists_pencil_dilation H j.val hD h3 l U U' ⟨hs.1, hOff U⟩ ⟨hs.2, hOff U'⟩ hUU'
  exact ⟨f, hf, hUimage, fun X => hmove X (hOff X)⟩

variable (P H) in
/-- A dilation fixing an ordinary center can send a point to any other
point of its radial line that differs from the center. -/
theorem exists_dilation_fixing_center (hD : P.Desarguesian)
    (h3 : PencilDilationSpec.ThreePointsPerLine P H)
    {O U U' : (D).Point} (hOU : O ≠ U) (hOU' : O ≠ U')
    (hU' : (D).Incident U' ((A).join hOU)) :
    ∃ f : (D).Point ≃ (D).Point, (A).IsDilation f ∧ f O = O ∧ f U = U' := by
  classical
  by_cases hUU' : U = U'
  · exact ⟨Equiv.refl _, fun _ _ _ => Or.inl rfl, rfl, hUU'⟩
  have hs := affine_join_side hOU
  let l : P.PencilLine H O.val := ⟨(A).join hOU, hs.1⟩
  have hUO : U.val ≠ O.val := fun h => hOU (Subtype.ext h.symm)
  have hU'O : U'.val ≠ O.val := fun h => hOU' (Subtype.ext h.symm)
  obtain ⟨f, hf, hUimage, _, _, hfix⟩ :=
    P.exists_pencil_dilation H O.val hD h3 l U U' ⟨hs.2, hUO⟩ ⟨hU', hU'O⟩ hUU'
  exact ⟨f, hf, hfix O rfl, hUimage⟩

end JointGeometry.ProjectivePlane
