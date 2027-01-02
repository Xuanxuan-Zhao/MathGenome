import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomPlaneQuotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMCellComparison
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs JointTopology.Bundles
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.OrientedThomPlaneQuotient
open ThomHomologySpec ThomLevels Cohomology
open private dropSquare dropCont dropMid cover finitePt J' from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomologySuspension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem doubleCW : OrientedThomPlaneQuotientSpec.doubleCW :=
  fun X => EMCellComparison.susp_object ⟨_,EMCellComparison.susp_object X⟩

theorem predecessor : OrientedThomPlaneQuotientSpec.predecessor := by
  intro A R c t e g h
  have hp : (e.symm ∞).space = RankOneSpec.infinity := by
    have he : LineSpaces.incl ℂ (e.symm ∞) = c.p := by
      apply c.h.injective
      rw [h.2.2.1, e.apply_symm_apply, c.point]
      exact (R.η 1).point_eq
    exact (congrArg Grass.Plane.space he).trans c.base
  have eq (p : Projective.Lines ℂ 0) :
      Projective.inclusion (Nat.le_succ 0) p = e.symm ∞ := by
    apply RankOne.plane_ext
    change p.space = _
    rw [hp]
    obtain ⟨v,rfl⟩ := Projective.line_quotient.surjective p
    have hv : v.val 0 ≠ 0 := by
      intro hz
      apply v.property
      funext i
      rw [Subsingleton.elim (α := Fin 1) i 0]
      exact hz
    have pad : Projective.pad (n := 1) ![(1 : ℂ),0] =
        Projective.pad (n := 0) (fun _ => (1 : ℂ)) := by
      funext i
      match i with
      | 0 | 1 | .succ (.succ _) => rfl
    rw [Projective.line_span,RankOneSpec.infinity,pad,Projective.pad_span_eq]
    refine ⟨Units.mk0 _ hv,?_⟩
    funext i
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact mul_one _
  ext p
  constructor
  · rintro rfl
    exact ⟨_,eq (Projective.line ⟨fun _ => 1,by intro h0; simpa using congrFun h0 0⟩)⟩
  · rintro ⟨x,rfl⟩
    exact eq x

theorem chartExists : OrientedThomPlaneQuotientSpec.chartExists := by
  intro e X
  let q : C(LineSpaces.CP × X, suspension (suspension X)) :=
    ⟨fun z => dropSquare X (e z.1,z.2),
      (dropCont X).comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have ev (s : Sphere) (x : X) : q (e.symm s,x) = dropSquare X (s,x) :=
    congrArg (fun w => dropSquare X (w,x)) (e.apply_symm_apply s)
  refine ⟨q,fun x => ev ∞ x,?_,?_⟩
  · intro p
    change dropSquare X (e p,X.point) = _
    rcases cover (e p) with h | ⟨t,u,h⟩
    · rw [h]; rfl
    rw [h,dropMid]
    exact suspMk_eq_point (.inr (.inr (suspMk_eq_point (.inr (.inr rfl)))))
  · intro t u ht ht' hu hu' x
    rw [ev]
    exact dropMid X ⟨t,lt_of_le_of_ne bot_le ht.symm,lt_of_le_of_ne le_top ht'⟩
      ⟨u,lt_of_le_of_ne bot_le hu.symm,lt_of_le_of_ne le_top hu'⟩ x

private lemma interior (e : LineSpaces.CP ≃ₜ Sphere) (p : LineSpaces.CP)
    (hp : p ≠ e.symm ∞) : ∃ t u : J', p = e.symm (finitePt t u) := by
  rcases cover (e p) with h | ⟨t,u,h⟩
  · exact (hp (e.eq_symm_apply.mpr h)).elim
  exact ⟨t,u,e.eq_symm_apply.mpr h⟩

private lemma value {e : LineSpaces.CP ≃ₜ Sphere} {X : BasedSpace.{0}} {q}
    (h : quotientChart e X q) (t u : J') (x : X) :
    q (e.symm (finitePt t u),x) = suspMk _ t.val (suspMk X u.val x) :=
  h.2.2 _ _ t.property.1.ne' t.property.2.ne u.property.1.ne' u.property.2.ne x

theorem natural : OrientedThomPlaneQuotientSpec.natural := by
  intro e X Y q r h k a p x
  by_cases hp : p = e.symm ∞
  · rw [hp,h.1,k.1,BasedMap.point_eq]
  obtain ⟨t,u,rfl⟩ := interior e p hp
  rw [value h,value k]
  rfl

private lemma uniqueMk {X : BasedSpace.{0}} (t : J') {x : X} (hx : x ≠ X.point)
    {u : I} {y : X} (h : suspMk X t.val x = suspMk X u y) :
    t.val = u ∧ x = y := by
  let bd := fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point
  have off : ¬ bd (t.val,x) :=
    fun h => h.elim t.property.1.ne' (fun h => h.elim t.property.2.ne hx)
  let test : suspension X → Prop := Quot.lift (r := collapseRel bd)
    (fun p => (t.val,x) = p) (by
      intro a b hab
      apply propext
      constructor
      · rintro rfl
        exact (off hab.1).elim
      · rintro rfl
        exact (off hab.2).elim)
  have he : (t.val,x) = (u,y) := (congrArg test h).mp rfl
  exact Prod.mk.inj he

private lemma nonbase {X : BasedSpace.{0}} (t : J') {x : X} (hx : x ≠ X.point) :
    suspMk X t.val x ≠ (suspension X).point :=
  fun h => hx (uniqueMk t hx (u := 0) (y := X.point) h).2

theorem fibers : OrientedThomPlaneQuotientSpec.fibers := by
  intro e X q h
  refine ⟨?_,?_,?_⟩
  · rintro ⟨t,⟨u,x⟩⟩
    change ∃ z, q z = suspMk _ t (suspMk X u x)
    by_cases ht : t = 0 ∨ t = 1
    · exact ⟨(e.symm ∞,x),(h.1 x).trans
        (suspMk_eq_point (ht.imp_right Or.inl)).symm⟩
    by_cases hu : u = 0 ∨ u = 1
    · exact ⟨(e.symm ∞,x),(h.1 x).trans (suspMk_eq_point
        (.inr (.inr (suspMk_eq_point (hu.imp_right Or.inl))))).symm⟩
    push Not at ht hu
    exact ⟨_,value h ⟨t,lt_of_le_of_ne bot_le ht.1.symm,lt_of_le_of_ne le_top ht.2⟩
      ⟨u,lt_of_le_of_ne bot_le hu.1.symm,lt_of_le_of_ne le_top hu.2⟩ x⟩
  · intro p x
    constructor
    · intro he
      by_contra! hn
      obtain ⟨t,u,rfl⟩ := interior e p hn.1
      rw [value h] at he
      exact nonbase t (nonbase u hn.2) he
    · rintro (rfl | rfl)
      · exact h.1 _
      · exact h.2.1 _
  · rintro ⟨p,x⟩ ⟨hp,hx⟩ ⟨r,y⟩ ⟨hr,_⟩ he
    obtain ⟨t,u,rfl⟩ := interior e p hp
    obtain ⟨v,w,rfl⟩ := interior e r hr
    rw [value h,value h] at he
    obtain ⟨ht,hi⟩ := uniqueMk t (nonbase u hx) he
    obtain ⟨hu,rfl⟩ := uniqueMk u hx hi
    rw [show t = v from Subtype.ext ht,show u = w from Subtype.ext hu]

end IndexGeometry.TOP05.OrientedThomPlaneQuotient
