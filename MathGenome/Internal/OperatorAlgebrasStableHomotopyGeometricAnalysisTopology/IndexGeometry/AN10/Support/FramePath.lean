import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FramePath
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.NoncommRing
namespace IndexGeometry.AN10.FramePath
open Spec
open scoped Ring
universe u v z
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing
variable {A : Type u} [CStarAlgebra A]

private lemma diff {p : A} (hp : IsStarProjection p) (q : A) :
    1 - aux p q = (p-q)*(p+p-1) := by
  unfold aux
  rw [sub_mul p q, mul_sub p, mul_add, hp.isIdempotentElem.eq]
  noncomm_ring

private lemma invert {p q : A} (hp : IsStarProjection p) (h : ‖p-q‖ < 1) :
    IsUnit (aux p q) := by
  have hu : p+p-1 ∈ unitary A := by
    have e : (p+p-1)*(p+p-1) = 1 := by
      rw [sub_mul, add_mul, mul_sub, mul_add, hp.isIdempotentElem.eq]
      noncomm_ring
    rw [Unitary.mem_iff, star_sub, star_add, star_one, hp.isSelfAdjoint]
    exact ⟨e,e⟩
  have hn : ‖1 - aux p q‖ < 1 := by
    rw [diff hp, CStarRing.norm_mul_mem_unitary _ hu]
    exact h
  simpa using isUnit_one_sub_of_norm_lt_one hn

private lemma absUnit {a : A} (ha : IsUnit a) : IsUnit (CFC.abs a) :=
  (CFC.isUnit_sqrt_iff (star a * a)).2 (ha.star.mul ha)

private lemma factor {p q : A} (ha : IsUnit (aux p q)) :
    frame p q * CFC.abs (aux p q) = aux p q :=
  Ring.inverse_mul_cancel_right _ _ (absUnit ha)

private lemma diagonal {p : A} (hp : IsStarProjection p) : frame p p = 1 := by
  have e := diff hp p
  rw [sub_self, zero_mul, sub_eq_zero] at e
  change aux p p * (CFC.abs (aux p p))⁻¹ʳ = 1
  simp [← e]

private lemma natural {p q : A} (ha : IsUnit (aux p q))
    {B : Type v} [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) :
    φ (frame p q) = frame (φ p) (φ q) := by
  have e : φ (aux p q) = aux (φ p) (φ q) := by simp [aux]
  have h : IsUnit (aux (φ p) (φ q)) := e ▸ ha.map φ
  have m : φ (CFC.abs (aux p q)) = CFC.abs (aux (φ p) (φ q)) := by
    rw [← e]
    symm
    apply CFC.sqrt_unique
    · rw [← map_mul, CFC.abs_mul_abs, map_mul, map_star]
    · have hn := CFC.abs_nonneg (aux p q)
      rw [← CFC.sqrt_mul_sqrt_self _ hn, map_mul]
      exact (IsSelfAdjoint.map φ (CFC.sqrt_nonneg _).isSelfAdjoint).mul_self_nonneg
  apply (absUnit h).mul_right_cancel
  rw [factor h, ← m, ← map_mul, factor ha, e]

private lemma polar {p q : A} (ha : IsUnit (aux p q)) : frame p q ∈ unitary A := by
  let b := CFC.abs (aux p q)
  have hb : IsUnit b := absUnit ha
  have hs : star b = b := (CFC.abs_nonneg _).isSelfAdjoint
  have hw : IsUnit (frame p q) := ha.mul hb.ringInverse
  have e : star (frame p q) * frame p q = 1 := by
    apply hb.mul_left_cancel
    apply hb.mul_right_cancel
    rw [mul_one, ← mul_assoc, mul_assoc _ (frame p q), factor ha,
        show b * star (frame p q) = star (aux p q) by
          rw [← hs, ← star_mul, factor ha]]
    exact (CFC.abs_mul_abs _).symm
  refine ⟨e, hw.mul_right_cancel ?_⟩
  rw [mul_assoc, e, mul_one, one_mul]

private lemma intertwine {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (ha : IsUnit (aux p q)) : frame p q * p * star (frame p q) = q := by
  have e : aux p q * p = q * aux p q := by
    unfold aux
    rw [add_mul, mul_assoc, hp.isIdempotentElem.eq, mul_assoc, sub_mul 1 p, one_mul,
      hp.isIdempotentElem.eq, sub_self, mul_zero, add_zero, mul_add, ← mul_assoc,
      hq.isIdempotentElem.eq, ← mul_assoc, mul_sub q 1 q, mul_one, hq.isIdempotentElem.eq,
      sub_self, zero_mul, add_zero]
  have es := congrArg star e
  rw [star_mul, star_mul, hp.isSelfAdjoint, hq.isSelfAdjoint] at es
  have c : Commute (star (aux p q) * aux p q) p := by
    show _ * p = p * _
    rw [mul_assoc, e, ← mul_assoc, ← es, mul_assoc]
  have d : Commute (CFC.abs (aux p q)) p := by
    unfold CFC.abs
    rw [CFC.sqrt_eq_real_sqrt (star (aux p q) * aux p q)]
    exact c.cfcₙ (by simpa using c) _
  have he : frame p q * p = q * frame p q := by
    apply (absUnit ha).mul_right_cancel
    rw [mul_assoc, ← d.eq, ← mul_assoc, factor ha, mul_assoc, factor ha, e]
  rw [he, mul_assoc, (polar ha).2, mul_one]

theorem localFrame : LocalFrame.{u,v} := by
  intro A _
  constructor
  · intro x hx
    have h : Continuous (fun y : A × A => aux y.1 y.2) := by unfold aux; fun_prop
    have hu := absUnit (invert hx.1 hx.2.2)
    have hi : ContinuousAt Ring.inverse (CFC.abs (aux x.1 x.2)) :=
      NormedRing.inverse_continuousAt hu.unit
    exact (h.continuousAt.mul ((hi.comp CFC.continuous_abs.continuousAt).comp (f := fun y : A × A => aux y.1 y.2) h.continuousAt)).continuousWithinAt
  · intro p q hp hq h
    have ha := invert hp h
    exact ⟨ha, polar ha, intertwine hp hq ha, fun e => e ▸ diagonal hp, fun _ _ φ => natural ha φ⟩

open Set
open scoped unitInterval
variable {X : Type z} [TopologicalSpace X] [CompactSpace X]

private lemma subdivide {p : I × X → A} (hc : Continuous p) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, t n = 1) ∧
      ∀ n s x, ‖p (min s (t n), x) - p (min s (t (n+1)), x)‖ < 1 := by
  have around (r : I) : ∃ U : Set I, IsOpen U ∧ r ∈ U ∧
      ∀ s ∈ U, ∀ x, ‖p (s,x) - p (r,x)‖ < 1/2 := by
    let V := {y : I × X | ‖p y - p (r,y.2)‖ < 1/2}
    have ho : IsOpen V := isOpen_lt (by fun_prop) continuous_const
    have hs : ({r} : Set I) ×ˢ (univ : Set X) ⊆ V := by
      rintro ⟨s,x⟩ ⟨(e : s = r),_⟩
      simp [V,e]
    obtain ⟨U,W,hU,_,hr,hw,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
    exact ⟨U,hU,hr rfl,fun s h x => he (show (s,x) ∈ U ×ˢ W from ⟨h, hw (mem_univ x)⟩)⟩
  choose U ho hr hn using around
  obtain ⟨t,h0,hm,⟨N,hN⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho
    (fun r _ => mem_iUnion.mpr ⟨r,hr r⟩)
  refine ⟨t,h0,hm,⟨N,hN N le_rfl⟩,?_⟩
  intro n s x
  have h := hm (Nat.le_succ n)
  rcases le_total s (t n) with hs|hs
  · simp [min_eq_left hs,min_eq_left (hs.trans h)]
  rw [min_eq_right hs]
  obtain ⟨r,hr'⟩ := hsub n
  have h₁ := hn r _ (hr' (left_mem_Icc.mpr h)) x
  have h₂ := hn r _ (hr' ⟨le_min hs h,min_le_right _ _⟩) x
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (p (r,x)) _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (by norm_num))

private def Lifts (p : I × X → A) (r : I) : Prop :=
  ∃ w : I × X → A, Continuous w ∧ ∀ x,
    w (0,x) = 1 ∧ (∀ t, w (t,x) ∈ unitary A ∧ w (t,x) * p (0,x) * star (w (t,x)) =
      p (min t r,x)) ∧
    ∀ (B : Type v) [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B),
      (∀ t, φ (p (t,x)) = φ (p (0,x))) → ∀ t, φ (w (t,x)) = 1

private lemma step {p : I × X → A} (hc : Continuous p) (hp : ∀ y, IsStarProjection (p y))
    {r s : I} (hn : ∀ t x, ‖p (min t r,x) - p (min t s,x)‖ < 1)
    (hr : Lifts.{u,v,z} p r) : Lifts.{u,v,z} p s := by
  obtain ⟨w,hw,hw'⟩ := hr
  let f := fun y : I × X => frame (p (min y.1 r,y.2)) (p (min y.1 s,y.2))
  have hf : Continuous f := by
    let g := fun y : I × X => (p (min y.1 r,y.2), p (min y.1 s,y.2))
    have hg : Continuous g := by unfold g; fun_prop
    exact (localFrame.{u,v} A).1.comp_continuous hg
      (fun y => ⟨hp _,hp _,hn y.1 y.2⟩)
  refine ⟨fun y => f y * w y, hf.mul hw, ?_⟩
  intro x
  obtain ⟨h0,hU,hφ⟩ := hw' x
  refine ⟨?_,?_,?_⟩
  · simp [f,h0,diagonal (hp _)]
  · intro t
    have ha := invert (hp _) (hn t x)
    refine ⟨(unitary A).mul_mem (polar ha) (hU t).1, ?_⟩
    rw [star_mul, mul_assoc (f _) (w _), ← mul_assoc _ (star (w _)),
      mul_assoc (f _), (hU t).2]
    exact intertwine (hp _) (hp _) ha
  · intro B _ φ h t
    rw [map_mul,hφ B φ h t,mul_one]
    change φ (frame _ _) = 1
    rw [natural (invert (hp _) (hn t x)) φ,h (min t r),h (min t s)]
    exact diagonal ((hp _).map φ)

theorem family : Family.{u,v,z} := by
  intro A _ X _ _ p hc hp
  obtain ⟨t,h0,_,⟨N,hN⟩,hn⟩ := subdivide hc
  have lift (n : ℕ) : Lifts.{u,v,z} p (t n) := by
    induction n with
    | zero =>
      rw [h0]
      refine ⟨fun _ => 1,continuous_const,fun x => ⟨rfl,fun s => ⟨(unitary A).one_mem,?_⟩,
        fun _ _ φ _ _ => map_one φ⟩⟩
      simp
    | succ n ih => exact step hc hp (hn n) ih
  have H := lift N
  rw [hN] at H
  have hm (s : I) : min s 1 = s := min_eq_left s.2.2
  simpa only [Lifts,hm] using H

theorem single : Single.{u,v} := by
  intro A _ p hc hp
  obtain ⟨w,hw,h⟩ := family.{u,v,0} A Unit (fun y => p y.1)
    (hc.comp continuous_fst) (fun y => hp _)
  exact ⟨fun t => w (t,()), hw.comp (continuous_id.prodMk continuous_const), h ()⟩

end IndexGeometry.AN10.FramePath
