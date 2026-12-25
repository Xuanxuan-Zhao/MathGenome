import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_02_RightChart
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Two
import Mathlib.SetTheory.Cardinal.NatCard

namespace JointGeometry

universe u v u' v' u'' v''

private def isoSymm {I : IncidenceStructure.{u, v}} {J : IncidenceStructure.{u', v'}}
    (e : IncidenceIso I J) : IncidenceIso J I where
  pointEquiv := e.pointEquiv.symm
  lineEquiv := e.lineEquiv.symm
  incident_iff p l := by
    simpa using (e.incident_iff (e.pointEquiv.symm p) (e.lineEquiv.symm l)).symm

private def isoTrans {I : IncidenceStructure.{u, v}} {J : IncidenceStructure.{u', v'}}
    {L : IncidenceStructure.{u'', v''}} (e : IncidenceIso I J) (f : IncidenceIso J L) :
    IncidenceIso I L where
  pointEquiv := e.pointEquiv.trans f.pointEquiv
  lineEquiv := e.lineEquiv.trans f.lineEquiv
  incident_iff p l :=
    (f.incident_iff (e.pointEquiv p) (e.lineEquiv l)).trans (e.incident_iff p l)

namespace ProjectivePlane

variable (P : ProjectivePlane.{u, v}) (H : P.Line)

private theorem line_card_split (l : (P.deleteLine H).Line)
    [Finite {p : (P.deleteLine H).Point // (P.deleteLine H).Incident p l}] :
    Nat.card {p : P.Point // P.Incident p l.val} =
      1 + Nat.card {p : (P.deleteLine H).Point // (P.deleteLine H).Incident p l} := by
  classical
  let OnLine := {p : P.Point // P.Incident p l.val}
  let Ideal := {p : OnLine // P.Incident p.val H}
  let Ordinary := {p : OnLine // ¬ P.Incident p.val H}
  obtain ⟨i, hi, huniq⟩ := P.unique_meet l.property
  let : Unique Ideal := ⟨⟨⟨⟨i, hi.1⟩, hi.2⟩⟩, fun p =>
    Subtype.ext (Subtype.ext (huniq p.val.val ⟨p.val.property, p.property⟩))⟩
  let e : Ordinary ≃ {p : (P.deleteLine H).Point // (P.deleteLine H).Incident p l} :=
    { toFun := fun p => ⟨⟨p.val.val, p.property⟩, p.val.property⟩
      invFun := fun p => ⟨⟨p.val.val, p.property⟩, p.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Finite Ordinary := Finite.of_injective e e.injective
  calc
    Nat.card OnLine = Nat.card (Ideal ⊕ Ordinary) :=
      Nat.card_congr (Equiv.sumCompl (fun p : OnLine => P.Incident p.val H)).symm
    _ = 1 + Nat.card _ := by rw [Nat.card_sum, Nat.card_unique, Nat.card_congr e]

private theorem deletion_line_cards (l : (P.deleteLine H).Line)
    (hl : Nat.card {p : (P.deleteLine H).Point // (P.deleteLine H).Incident p l} = 2) :
    (∀ m : P.Line, Nat.card {p : P.Point // P.Incident p m} = 3) ∧
    ∀ m : (P.deleteLine H).Line,
      Nat.card {p : (P.deleteLine H).Point // (P.deleteLine H).Incident p m} = 2 := by
  let : Finite {p : (P.deleteLine H).Point // (P.deleteLine H).Incident p l} :=
    Nat.finite_of_card_ne_zero (by rw [hl]; decide)
  have hThree (m : P.Line) : Nat.card {p : P.Point // P.Incident p m} = 3 := by
    obtain ⟨_, _, _, e, _⟩ := P.exists_perspectivity m l.val
    rw [Nat.card_congr e, P.line_card_split H l, hl]
  refine ⟨hThree, fun m => ?_⟩
  let : Finite {p : P.Point // P.Incident p m.val} :=
    Nat.finite_of_card_ne_zero (by rw [hThree]; decide)
  let : Finite {p : (P.deleteLine H).Point // (P.deleteLine H).Incident p m} :=
    Finite.of_injective
      (fun p => (⟨p.val.val, p.property⟩ : {p : P.Point // P.Incident p m.val}))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : {p : P.Point // P.Incident p m.val} => x.val) h)))
  have h := (P.line_card_split H m).symm.trans (hThree m.val)
  omega

end ProjectivePlane

namespace AffinePlane

variable (A : AffinePlane.{u, v})

private noncomputable def grid (d e : A.Direction) (hde : d ≠ e) :
    A.Point ≃ {l : A.Line // A.direction l = d} × {m : A.Line // A.direction m = e} := by
  let through (p : A.Point) (i : A.Direction) := A.existsUnique_direction_through i p
  let lineAt (p : A.Point) (i : A.Direction) : {l : A.Line // A.direction l = i} :=
    ⟨Classical.choose (through p i), (Classical.choose_spec (through p i)).1.2⟩
  let atPoint (p : A.Point) := (lineAt p d, lineAt p e)
  have hOn (p : A.Point) (i : A.Direction) : A.Incident p (lineAt p i).val :=
    (Classical.choose_spec (through p i)).1.1
  have meet (l : {l : A.Line // A.direction l = d})
      (m : {m : A.Line // A.direction m = e}) :
      ∃! p : A.Point, A.Incident p l.val ∧ A.Incident p m.val :=
    A.existsUnique_meet_of_not_parallel (fun hp =>
      hde (l.property.symm.trans (((A.direction_eq_iff l.val m.val).2 hp).trans m.property)))
  refine Equiv.ofBijective atPoint ⟨?_, ?_⟩
  · intro p q hpq
    obtain ⟨r, _, huniq⟩ := meet (atPoint p).1 (atPoint p).2
    exact (huniq p ⟨hOn p d, hOn p e⟩).trans
      ((huniq q (hpq.symm ▸ (show A.Incident q (atPoint q).1.val ∧
        A.Incident q (atPoint q).2.val from ⟨hOn q d, hOn q e⟩))).symm)
  · rintro ⟨l, m⟩
    obtain ⟨p, hp, _⟩ := meet l m
    exact ⟨p, Prod.ext
      (Subtype.ext (((Classical.choose_spec (through p d)).2 l.val ⟨hp.1, l.property⟩).symm))
      (Subtype.ext (((Classical.choose_spec (through p e)).2 m.val ⟨hp.2, m.property⟩).symm))⟩

private theorem point_card_four
    (h : ∀ l : A.Line, Nat.card {p : A.Point // A.Incident p l} = 2) :
    Nat.card A.Point = 4 := by
  obtain ⟨a, b, c, hab, hac, _, hn⟩ := A.exists_triangle
  let l := A.join hab
  let m := A.join hac
  have hl := (A.toIncidenceStructure.join_eq_iff A.unique_join hab l).1 rfl
  have hm := (A.toIncidenceStructure.join_eq_iff A.unique_join hac m).1 rfl
  have hne : A.direction l ≠ A.direction m := by
    intro he
    rcases (A.direction_eq_iff l m).1 he with he | he
    · exact hn ⟨m, hm.1, he ▸ hl.2, hm.2⟩
    · exact he ⟨a, hl.1, hm.1⟩
  obtain ⟨el, _⟩ := A.exists_transversal_equiv (A.direction l) m (Ne.symm hne)
  obtain ⟨em, _⟩ := A.exists_transversal_equiv (A.direction m) l hne
  rw [Nat.card_congr (A.grid _ _ hne), Nat.card_prod, ← Nat.card_congr el,
    ← Nat.card_congr em, h m, h l]

end AffinePlane


namespace BinaryPlane

open Module

private abbrev F := ZMod 2
private abbrev V := F × F

private theorem line_eq_pair (x d : V) :
    RightChartSpec.affineLine (K := F) x d = {x, x + d} := by
  ext y
  change (∃ a : F, y = x + a • d) ↔ y ∈ ({x, x + d} : Set V)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have ha : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases ha a with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private theorem pair_is_line {x y : V} (h : x ≠ y) :
    ∃ a d : V, d ≠ 0 ∧ ({x, y} : Set V) = RightChartSpec.affineLine (K := F) a d := by
  refine ⟨x, y - x, fun hd => h (sub_eq_zero.mp hd).symm, ?_⟩
  rw [line_eq_pair, add_comm x (y - x), sub_add_cancel]

private theorem points_eq_pair {I : IncidenceStructure.{u, v}} {l : I.Line}
    (h : Nat.card {p : I.Point // I.Incident p l} = 2) :
    ∃ a b : I.Point, a ≠ b ∧ {p | I.Incident p l} = ({a, b} : Set I.Point) := by
  obtain ⟨a, b, hab, hs⟩ := Nat.card_eq_two_iff.mp h
  refine ⟨a.val, b.val, fun hv => hab (Subtype.ext hv), ?_⟩
  ext p
  constructor
  · intro hp
    have hp' : (⟨p, hp⟩ : {p : I.Point // I.Incident p l}) ∈ ({a, b} : Set _) :=
      hs.symm ▸ Set.mem_univ _
    rcases (show _ = a ∨ _ = b by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp')
      with he | he
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr (congrArg Subtype.val he)
  · change (p = a.val ∨ p = b.val) → I.Incident p l
    rintro (rfl | rfl)
    · exact a.property
    · exact b.property

private noncomputable def affineIso (A : AffinePlane.{u, v})
    (h : ∀ l : A.Line, Nat.card {p : A.Point // A.Incident p l} = 2)
    (f : A.Point ≃ V) : IncidenceIso A.toIncidenceStructure BinaryPlaneSpec.affine := by
  let points (l : A.Line) : Set V := {x | A.Incident (f.symm x) l}
  have pair (l : A.Line) : ∃ x y : V, x ≠ y ∧ points l = ({x, y} : Set V) := by
    obtain ⟨a, b, hab, hl⟩ := points_eq_pair (h l)
    refine ⟨f a, f b, fun he => hab (f.injective he), ?_⟩
    change f.symm ⁻¹' {p | A.Incident p l} = _
    rw [hl]
    ext x
    simp [← f.symm_apply_eq]
  let g (l : A.Line) : BinaryPlaneSpec.affine.Line :=
    ⟨points l, by
      obtain ⟨x, y, hxy, he⟩ := pair l
      rw [he]
      exact pair_is_line hxy⟩
  have hg : Function.Bijective g := by
    constructor
    · intro l m he
      obtain ⟨a, b, hab, ha, hb⟩ := A.exists_two_points_on_line l
      have hsets : points l = points m :=
        congrArg (fun n : BinaryPlaneSpec.affine.Line => n.val) he
      have transport (p : A.Point) (hp : A.Incident p l) : A.Incident p m := by
        have hx : f p ∈ points l := by simpa [points] using hp
        rw [hsets] at hx
        simpa [points] using hx
      let j := A.toIncidenceStructure.join_eq_iff A.unique_join hab
      exact ((j l).2 ⟨ha, hb⟩).trans ((j m).2 ⟨transport a ha, transport b hb⟩).symm
    · rintro ⟨s, x, d, hd, hs⟩
      have hxy : x ≠ x + d := fun he => hd (by simpa using (add_left_cancel (a := x)
        (show x + 0 = x + d by simpa using he)).symm)
      have hab : f.symm x ≠ f.symm (x + d) := fun he => hxy (f.symm.injective he)
      let l := A.join hab
      have hl := (A.toIncidenceStructure.join_eq_iff A.unique_join hab l).1 rfl
      refine ⟨l, Subtype.ext ?_⟩
      change points l = s
      rw [hs, line_eq_pair]
      obtain ⟨a, b, _, hl'⟩ := pair l
      have hx : x ∈ points l := hl.1
      have hy : x + d ∈ points l := hl.2
      rw [hl'] at hx hy ⊢
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      ext q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      grind
  refine ⟨f, Equiv.ofBijective g hg, fun p l => ?_⟩
  change A.Incident (f.symm (f p)) l ↔ _
  rw [f.symm_apply_apply]

private theorem split_rank : finrank F (F × V) = 3 := by
  simp [V, Module.finrank_prod]

private noncomputable def splitPlane := CoordinatePlane.plane split_rank

private def splitInfinity : splitPlane.Line :=
  ⟨RightChart.infinity, by
    have h := Submodule.finrank_quotient_add_finrank
      (RightChart.infinity : Submodule F (F × V))
    have hi := RightChart.infinity_isHyperplane F V
    change finrank F ((F × V) ⧸ RightChart.infinity) = 1 at hi
    rw [hi, split_rank] at h
    omega⟩

private noncomputable def chartIso :
    IncidenceIso (splitPlane.deleteLine splitInfinity) BinaryPlaneSpec.affine := by
  classical
  have hchart := RightChart.finite_chart F V
  have hoff (x : V) : ¬ splitPlane.Incident (RightChart.finitePoint x) splitInfinity := by
    have hx : RightChart.finitePoint (K := F) x ∈ Set.range (RightChart.finitePoint (K := F)) :=
      ⟨x, rfl⟩
    rw [hchart.2] at hx
    exact hx
  let point (x : V) : (splitPlane.deleteLine splitInfinity).Point :=
    ⟨RightChart.finitePoint x, hoff x⟩
  have hp : Function.Bijective point := by
    refine ⟨fun x y h => hchart.1 (congrArg (fun p => p.val) h), ?_⟩
    intro p
    have hh : p.val ∈ (Projective.pointSet (RightChart.infinity (K := F) (T := V)))ᶜ :=
      p.property
    rw [← hchart.2] at hh
    obtain ⟨x, hx⟩ := hh
    exact ⟨x, Subtype.ext hx⟩
  have not_le (l : (splitPlane.deleteLine splitInfinity).Line) :
      l.val.val ≤ RightChart.infinity → False := by
    intro h
    apply l.property
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_le h
      (le_of_eq (splitInfinity.property.trans l.val.property.symm)))
  have closure (l : (splitPlane.deleteLine splitInfinity).Line) :
      ∃ x d : V, d ≠ 0 ∧ l.val.val = RightChart.lineClosure x d :=
    (RightChart.line_meeting_chart l.val.val l.val.property).1 (not_le l)
  let line (l : (splitPlane.deleteLine splitInfinity).Line) : BinaryPlaneSpec.affine.Line :=
    ⟨RightChart.trace l.val.val, by
      obtain ⟨x, d, hd, hl⟩ := closure l
      exact ⟨x, d, hd, hl.symm ▸ RightChart.trace_lineClosure x d⟩⟩
  have hl : Function.Bijective line := by
    constructor
    · intro l m he
      obtain ⟨x, d, hd, hl⟩ := closure l
      have he' : RightChart.trace l.val.val = RightChart.trace m.val.val :=
        congrArg (fun l : BinaryPlaneSpec.affine.Line => l.val) he
      have ht := RightChart.trace_lineClosure (K := F) x d
      obtain ⟨L, _, hu⟩ := RightChart.closure_unique (K := F) x d hd
      exact Subtype.ext (Subtype.ext
        ((hu l.val.val ⟨l.val.property, hl.symm ▸ ht⟩).trans
          (hu m.val.val ⟨m.val.property, he' ▸ (hl.symm ▸ ht)⟩).symm))
    · rintro ⟨s, x, d, hd, hs⟩
      let L : splitPlane.Line :=
        ⟨RightChart.lineClosure x d, RightChart.lineClosure_isLine x d hd⟩
      have hL : L ≠ splitInfinity := by
        intro he
        have hn := (RightChart.line_meeting_chart L.val L.property).2 ⟨x, d, hd, rfl⟩
        exact hn (le_of_eq (congrArg (fun l : splitPlane.Line => l.val) he))
      exact ⟨⟨L, hL⟩, Subtype.ext ((RightChart.trace_lineClosure x d).trans hs.symm)⟩
  let e := Equiv.ofBijective point hp
  refine ⟨e.symm, Equiv.ofBijective line hl, fun p l => ?_⟩
  change RightChart.finitePoint (K := F) (e.symm p) ∈ Projective.pointSet l.val.val ↔
    p.val ∈ Projective.pointSet l.val.val
  rw [show RightChart.finitePoint (K := F) (e.symm p) = p.val from
    congrArg (fun p : (splitPlane.deleteLine splitInfinity).Point => p.val)
      (e.apply_symm_apply p)]
  rfl

end BinaryPlane

private def completionIso {A : AffinePlane.{u, v}} {B : AffinePlane.{u', v'}}
    (e : IncidenceIso A.toIncidenceStructure B.toIncidenceStructure) :
    IncidenceIso A.completion.toIncidenceStructure B.completion.toIncidenceStructure := by
  have hparallel (l m : A.Line) :
      A.toIncidenceStructure.Parallel l m ↔
        B.toIncidenceStructure.Parallel (e.lineEquiv l) (e.lineEquiv m) := by
    unfold IncidenceStructure.Parallel
    refine or_congr e.lineEquiv.injective.eq_iff.symm (not_congr ⟨?_, ?_⟩)
    · rintro ⟨p, hpl, hpm⟩
      exact ⟨e.pointEquiv p, (e.incident_iff p l).2 hpl, (e.incident_iff p m).2 hpm⟩
    · rintro ⟨p, hpl, hpm⟩
      let q := e.pointEquiv.symm p
      have heq : e.pointEquiv q = p := e.pointEquiv.apply_symm_apply p
      exact ⟨q, (e.incident_iff q l).1 (heq.symm ▸ hpl),
        (e.incident_iff q m).1 (heq.symm ▸ hpm)⟩
  let d : A.Direction ≃ B.Direction := Quot.congr e.lineEquiv hparallel
  refine ⟨e.pointEquiv.sumCongr d, e.lineEquiv.optionCongr, ?_⟩
  rintro (p | i) (_ | l)
  · exact Iff.rfl
  · exact e.incident_iff p l
  · exact Iff.rfl
  · change d (A.direction l) = d i ↔ A.direction l = i
    exact d.injective.eq_iff

namespace ProjectivePlane

open BinaryPlane

/-- A two-point line in a projective deletion gives the affine and projective
coordinate models over the two-element field. -/
theorem twoPointDeletion : BinaryPlaneSpec.twoPointDeletion.{u, v} := by
  intro P H l hl
  obtain ⟨hProjective, hAffine⟩ := P.deletion_line_cards H l hl
  let A := P.deleteLineAffine H
  have hFour : Nat.card A.Point = 4 := A.point_card_four hAffine
  have hDirections : Nat.card (P.DeletedParallelClasses H) = 3 :=
    (Nat.card_congr (P.deletedParallelClassesEquiv H)).trans (hProjective H)
  have hCoord : Nat.card V = 4 := by
    change Nat.card (ZMod 2 × ZMod 2) = 4
    rw [Nat.card_prod, Nat.card_zmod]
  let : Finite A.Point := Nat.finite_of_card_ne_zero (by rw [hFour]; decide)
  let : Finite V := Nat.finite_of_card_ne_zero (by rw [hCoord]; decide)
  let f : A.Point ≃ V :=
    (Finite.equivFinOfCardEq hFour).trans (Finite.equivFinOfCardEq hCoord).symm
  let ea := affineIso A hAffine f
  let ed := isoTrans ea (isoSymm chartIso)
  let ec := completionIso (A := A) (B := splitPlane.deleteLineAffine splitInfinity) ed
  let ep := isoTrans (isoSymm (P.deletionCompletionIso H))
    (isoTrans ec (splitPlane.deletionCompletionIso splitInfinity))
  let e : (F × V) ≃ₗ[F] (Fin 3 → F) :=
    ((LinearEquiv.refl F F).prodCongr (LinearEquiv.finTwoArrow F F).symm).trans
      (Fin.consLinearEquiv F (fun _ : Fin 3 => F))
  let ef := CoordinatePlane.mapIso e
  exact ⟨hAffine, hFour, hDirections, ⟨ea⟩,
    ⟨isoTrans ep (isoTrans ef (CoordinatePlane.fieldIso (ZMod 2)))⟩⟩

end ProjectivePlane

end JointGeometry
