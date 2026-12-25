import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Pencil
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_AffineDirections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Overlap

namespace JointGeometry.ProjectivePlane

universe u v

variable {P : ProjectivePlane.{u, v}} {H : P.Line} {J : P.Point}

local notation "D" => P.deleteLine H
local notation "A" => P.deleteLineAffine H
local notation "L" => P.PencilLine H J
local notation "On" => P.pencilPoint H J
local notation "Image" => OverlapSpec.IsImage P H J
local notation "ParJoins" => OverlapSpec.ParallelJoins P H

open PencilSpec (IsSide)

private theorem affine_join_side {X Y : (D).Point} (hne : X ≠ Y) :
    IsSide X Y ((A).join hne) :=
  ((D).join_eq_iff (A).unique_join hne _).1 rfl

private theorem affine_line_eq {X Y : (D).Point} {s t : (D).Line}
    (hne : X ≠ Y) (hs : IsSide X Y s) (ht : IsSide X Y t) : s = t :=
  (((D).join_eq_iff (A).unique_join hne s).2 hs).trans
    (((D).join_eq_iff (A).unique_join hne t).2 ht).symm

private theorem parallel_line_eq {X : (D).Point} {s t : (D).Line}
    (hs : (D).Incident X s) (ht : (D).Incident X t)
    (hpar : (D).Parallel s t) : s = t := by
  rcases hpar with h | h
  · exact h
  · exact (h ⟨X, hs, ht⟩).elim

private theorem pencil_point_off {l m : L} (hlm : l ≠ m)
    {X : (D).Point} (hX : On l X) : ¬ (D).Incident X m.val := by
  intro hm
  obtain ⟨k, _, hk⟩ := P.existsUnique_pencilLine H J X hX.2
  exact hlm ((hk l hX).trans (hk m ⟨hm, hX.2⟩).symm)

private theorem pencil_point_ne {l m : L} (hlm : l ≠ m) {X Y : (D).Point}
    (hX : On l X) (hY : On m Y) : X ≠ Y :=
  fun e => pencilPoint_val_ne_of_line_ne hlm hX hY (congrArg Subtype.val e)

variable (P H J) in
/-- The defining intersection away from the base line exists uniquely,
moves the input, and avoids the pencil center. -/
theorem pencil_image_existsUnique :
    OverlapSpec.intersectionAt P H J := by
  intro l m U U' X hlm hU hU' hUU' hX
  have hUX := pencil_point_ne hlm hU hX
  let s := (A).join hUX
  have hs : IsSide U X s := affine_join_side hUX
  obtain ⟨t, ⟨htU', hts⟩, ht⟩ := (A).existsUnique_parallel_through s U'
  have hpar := (A).parallel_equivalence
  have hmt : ¬ (D).Parallel m.val t := by
    intro h
    have hms := parallel_line_eq hX.1 hs.2 (hpar.trans h hts)
    exact pencil_point_off hlm hU (hms.symm ▸ hs.1)
  obtain ⟨W, hW, huniq⟩ := (A).existsUnique_meet_of_not_parallel hmt
  have unique_image : ∀ Y, Image m U U' X Y → Y = W := by
    rintro Y ⟨hYm, s', t', hs', ht', hst'⟩
    have hs's := affine_line_eq hUX hs' hs
    have ht't : t' = t := ht t' ⟨ht'.1, hpar.symm (hs's ▸ hst')⟩
    exact huniq Y ⟨hYm, ht't ▸ ht'.2⟩
  refine ⟨⟨W, ⟨hW.1, s, t, hs, ⟨htU', hW.2⟩, hpar.symm hts⟩, unique_image⟩, ?_⟩
  intro Y hY
  rw [unique_image Y hY]
  refine ⟨?_, hW.1, ?_⟩
  · intro hXW
    have hst := parallel_line_eq hs.2 (hXW.symm ▸ hW.2) (hpar.symm hts)
    have hsl : s = l.val := affine_line_eq hUU' ⟨hs.1, hst.symm ▸ htU'⟩ ⟨hU.1, hU'.1⟩
    exact pencil_point_off hlm.symm hX (hsl ▸ hs.2)
  · intro hWJ
    have hU'W : U' ≠ W := fun e => hU'.2 ((congrArg Subtype.val e).trans hWJ)
    have htl : t = l.val :=
      affine_line_eq hU'W ⟨htU', hW.2⟩ ⟨hU'.1, hWJ.symm ▸ l.property⟩
    have hsl := parallel_line_eq hs.1 hU.1 (hpar.symm (htl ▸ hts))
    exact pencil_point_off hlm.symm hX (hsl ▸ hs.2)

private theorem parallel_joins_third (hD : P.Desarguesian)
    {l m n : L} (hlm : l ≠ m) (hln : l ≠ n) (hmn : m ≠ n)
    {X Y Z X' Y' Z' : (D).Point}
    (hX : On l X) (hY : On m Y) (hZ : On n Z)
    (hX' : On l X') (hY' : On m Y') (hZ' : On n Z')
    (hXX' : X ≠ X') (hYY' : Y ≠ Y') (hZZ' : Z ≠ Z')
    (hXY : ParJoins X Y X' Y') (hXZ : ParJoins X Z X' Z') :
    ParJoins Y Z Y' Z' := by
  obtain ⟨xy, xy', hxy, hxy', hparXY⟩ := hXY
  obtain ⟨xz, xz', hxz, hxz', hparXZ⟩ := hXZ
  have hYZ := pencil_point_ne hmn hY hZ
  have hYZ' := pencil_point_ne hmn hY' hZ'
  have hyz := affine_join_side hYZ
  have hyz' := affine_join_side hYZ'
  exact ⟨_, _, hyz, hyz',
    P.pencil_parallel_third_side H J hD l m n hlm hln hmn X Y Z X' Y' Z'
      hX hY hZ hX' hY' hZ' hXX' hYY' hZZ' xy xz _ xy' xz' _
      hxy hxz hyz hxy' hxz' hyz' hparXY hparXZ⟩

variable (P H J) in
/-- Rebasing at a point and its image agrees wherever both constructions
apply and sends the old base point to its prescribed image. -/
theorem pencil_image_rebase :
    OverlapSpec.rebaseAt P H J := by
  intro hD l m U U' B B' hlm hU hU' hUU' hB hBB'
  refine ⟨⟨hU'.1, ?_⟩, ?_⟩
  · obtain ⟨s, t, hs, ht, hst⟩ := hBB'.2
    exact ⟨s, t, ⟨hs.2, hs.1⟩, ⟨ht.2, ht.1⟩, hst⟩
  · intro n X X' hln hmn hX hXX'
    have hB' := (P.pencil_image_existsUnique H J l m U U' B hlm hU hU' hUU' hB).2 B' hBB'
    have hX' := (P.pencil_image_existsUnique H J l n U U' X hln hU hU' hUU' hX).2 X' hXX'
    exact ⟨hXX'.1, parallel_joins_third hD hlm hln hmn hU hB hX hU' hB'.2 hX'.2
      hUU' hB'.1 hX'.1 hBB'.2 hXX'.2⟩

private theorem exists_point_on_third_pencil_line
    (h3 : ∀ s : (D).Line, ∃ a b c : (D).Point, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (D).Incident a s ∧ (D).Incident b s ∧ (D).Incident c s)
    {l m : L} (hlm : l ≠ m) {U B : (D).Point} (hU : On l U) (hB : On m B) :
    ∃ (n : L) (C : (D).Point), l ≠ n ∧ m ≠ n ∧ On n C := by
  classical
  have hUB := pencil_point_ne hlm hU hB
  let s := (A).join hUB
  have hs : IsSide U B s := affine_join_side hUB
  have hJs : ¬ P.Incident J s.val := by
    intro h
    have heq := ((P.toIncidenceStructure.join_eq_iff P.unique_join hU.2 s.val).2
      ⟨hs.1, h⟩).trans
        (((P.toIncidenceStructure.join_eq_iff P.unique_join hU.2 l.val.val).2
          ⟨hU.1, l.property⟩).symm)
    apply pencil_point_off hlm.symm hB
    change P.Incident B.val l.val.val
    exact heq ▸ hs.2
  let points := {p : (D).Point // (D).Incident p s}
  have hAway (p : points) : p.val.val ≠ J := fun e => hJs (e ▸ p.property)
  let k (p : points) : L := Classical.choose (P.existsUnique_pencilLine H J p.val (hAway p))
  have hk (p : points) : On (k p) p.val :=
    (Classical.choose_spec (P.existsUnique_pencilLine H J p.val (hAway p))).1
  have hkInjective : Function.Injective k := by
    intro p q hpq
    apply Subtype.ext
    by_contra hne
    have hsk : s = (k p).val :=
      affine_line_eq hne ⟨p.property, q.property⟩ ⟨(hk p).1, hpq.symm ▸ (hk q).1⟩
    exact hJs (hsk.symm ▸ (k p).property)
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h3 s
  let aₛ : points := ⟨a, ha⟩
  let bₛ : points := ⟨b, hb⟩
  let cₛ : points := ⟨c, hc⟩
  by_contra h
  have hor (p : points) : k p = l ∨ k p = m := by
    by_cases hpl : k p = l
    · exact Or.inl hpl
    · by_cases hpm : k p = m
      · exact Or.inr hpm
      · exact (h ⟨k p, p.val, Ne.symm hpl, Ne.symm hpm, hk p⟩).elim
  rcases hor aₛ with hal | ham <;> rcases hor bₛ with hbl | hbm
  · exact hab (congrArg Subtype.val (hkInjective (hal.trans hbl.symm)))
  · rcases hor cₛ with hcl | hcm
    · exact hac (congrArg Subtype.val (hkInjective (hal.trans hcl.symm)))
    · exact hbc (congrArg Subtype.val (hkInjective (hbm.trans hcm.symm)))
  · rcases hor cₛ with hcl | hcm
    · exact hbc (congrArg Subtype.val (hkInjective (hbl.trans hcl.symm)))
    · exact hac (congrArg Subtype.val (hkInjective (ham.trans hcm.symm)))
  · exact hab (congrArg Subtype.val (hkInjective (ham.trans hbm.symm)))

private theorem pencil_image_independent_of_distinct_lines (hD : P.Desarguesian)
    {l m n : L} {U U' B B' C C' X Y Z : (D).Point}
    (hlm : l ≠ m) (hln : l ≠ n) (hmn : m ≠ n)
    (hU : On l U) (hU' : On l U') (hUU' : U ≠ U') (hX : On l X)
    (hB : On m B) (hC : On n C)
    (hBB' : Image m U U' B B') (hCC' : Image n U U' C C')
    (hXY : Image l B B' X Y) (hXZ : Image l C C' X Z) : Y = Z := by
  have hBC := (P.pencil_image_rebase H J hD l m U U' B B' hlm hU hU' hUU' hB hBB').2
    n C C' hln hmn hC hCC'
  have hB' := (P.pencil_image_existsUnique H J l m U U' B hlm hU hU' hUU' hB).2 B' hBB'
  have hC' := (P.pencil_image_existsUnique H J l n U U' C hln hU hU' hUU' hC).2 C' hCC'
  have hY := (P.pencil_image_existsUnique H J m l B B' X hlm.symm hB hB'.2 hB'.1 hX).2 Y hXY
  have hCY : Image l C C' X Y := ⟨hXY.1,
    parallel_joins_third hD hmn hlm.symm hln.symm hB hC hX hB'.2 hC'.2 hY.2
      hB'.1 hC'.1 hY.1 hBC.2 hXY.2⟩
  obtain ⟨W, _, hW⟩ :=
    (P.pencil_image_existsUnique H J n l C C' X hln.symm hC hC'.2 hC'.1 hX).1
  exact (hW Y hCY).trans (hW Z hXZ).symm

variable (P H J) in
/-- The value obtained on the old base line is independent of the choice
of the auxiliary point away from it. -/
theorem pencil_image_independent : OverlapSpec.independentAt P H J := by
  intro hD h3 l m n U U' B B' C C' X Y Z hlm hln hU hU' hUU' hX hB hC hBB' hCC' hXY hXZ
  by_cases hmn : m = n
  · subst n
    obtain ⟨k, V, hlk, hmk, hV⟩ := exists_point_on_third_pencil_line h3 hlm hU hB
    obtain ⟨V', hVV', _⟩ :=
      (P.pencil_image_existsUnique H J l k U U' V hlk hU hU' hUU' hV).1
    have hV' := (P.pencil_image_existsUnique H J l k U U' V hlk hU hU' hUU' hV).2 V' hVV'
    obtain ⟨W, hXW, _⟩ :=
      (P.pencil_image_existsUnique H J k l V V' X hlk.symm hV hV'.2 hV'.1 hX).1
    have hYW := pencil_image_independent_of_distinct_lines hD hlm hlk hmk
      hU hU' hUU' hX hB hV hBB' hVV' hXY hXW
    have hZW := pencil_image_independent_of_distinct_lines hD hlm hlk hmk
      hU hU' hUU' hX hC hV hCC' hVV' hXZ hXW
    exact hYW.trans hZW.symm
  · exact pencil_image_independent_of_distinct_lines hD hlm hln hmn
      hU hU' hUU' hX hB hC hBB' hCC' hXY hXZ

end JointGeometry.ProjectivePlane
