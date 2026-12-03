import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RealizationPushoutComparison
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

/-! The pushout comparison via double mapping cylinders. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology
open P202Specs.Topology P202.Topology
open scoped unitInterval

universe u
namespace KTheoryFoundations.Topology

open RealizationPushoutSpec

private theorem inverse_of_comp_left
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (hf : HasHomotopyInverse f)
    (h : HasHomotopyInverse (g.comp f)) : HasHomotopyInverse g := by
  obtain ⟨r, hr, hfr⟩ := hf
  have hh := homotopyInverse_comp r (g.comp f) ⟨f, hfr, hr⟩ h
  exact homotopyInverse_of_homotopic
    ((ContinuousMap.Homotopic.refl g).comp hfr).symm hh

private theorem inverse_of_comp_right
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (hg : HasHomotopyInverse g)
    (h : HasHomotopyInverse (g.comp f)) : HasHomotopyInverse f := by
  obtain ⟨r, hr, hgr⟩ := hg
  have hh := homotopyInverse_comp (g.comp f) r h ⟨g, hgr, hr⟩
  exact homotopyInverse_of_homotopic
    (hr.comp (ContinuousMap.Homotopic.refl f)).symm hh

private def intervalMul (s t : I) : I :=
  ⟨(s : ℝ) * t, mul_nonneg s.2.1 t.2.1, (mul_le_mul_of_nonneg_right s.2.2 t.2.1).trans (by simpa using t.2.2)⟩

@[fun_prop] private theorem continuous_intervalMul :
    Continuous (fun p : I × I => intervalMul p.1 p.2) :=
  (continuous_subtype_val.comp continuous_fst |>.mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] private theorem intervalMul_zero (s : I) : intervalMul s 0 = 0 :=
  Subtype.ext (mul_zero _)
@[simp] private theorem intervalMul_one (s : I) : intervalMul s 1 = s :=
  Subtype.ext (mul_one _)
@[simp] private theorem zero_intervalMul (s : I) : intervalMul 0 s = 0 :=
  Subtype.ext (zero_mul _)
@[simp] private theorem one_intervalMul (s : I) : intervalMul 1 s = s :=
  Subtype.ext (one_mul _)

namespace DoubleMappingCylinder

variable {A B D A' B' D' Z : Type u}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
  [TopologicalSpace A'] [TopologicalSpace B'] [TopologicalSpace D']
  [TopologicalSpace Z]

/-- The two edge identifications defining the double mapping cylinder. -/
private inductive Relation (f : C(A, D)) (i : C(A, B)) :
    (D ⊕ B ⊕ (I × A)) → (D ⊕ B ⊕ (I × A)) → Prop
  | left (a : A) : Relation f i (.inr (.inr (0, a))) (.inl (f a))
  | right (a : A) : Relation f i (.inr (.inr (1, a))) (.inr (.inl (i a)))

private def Space (f : C(A, D)) (i : C(A, B)) := Quot (Relation f i)

private instance (f : C(A, D)) (i : C(A, B)) : TopologicalSpace (Space f i) :=
  inferInstanceAs (TopologicalSpace (Quot (Relation f i)))

variable (f : C(A, D)) (i : C(A, B))

private def left : C(D, Space f i) :=
  ⟨fun d => Quot.mk _ (.inl d), continuous_quot_mk.comp continuous_inl⟩

private def right : C(B, Space f i) :=
  ⟨fun b => Quot.mk _ (.inr (.inl b)),
    (continuous_quot_mk.comp continuous_inr).comp continuous_inl⟩

private def middle : C(I × A, Space f i) :=
  ⟨fun p => Quot.mk _ (.inr (.inr p)),
    (continuous_quot_mk.comp continuous_inr).comp continuous_inr⟩

@[simp] private theorem middle_zero (a : A) : middle f i (0, a) = left f i (f a) :=
  Quot.sound (Relation.left a)

@[simp] private theorem middle_one (a : A) : middle f i (1, a) = right f i (i a) :=
  Quot.sound (Relation.right a)

/-- Descent from both wings and the common cylinder. -/
private def desc (l : C(D, Z)) (r : C(B, Z)) (m : C(I × A, Z))
    (hl : ∀ a, m (0, a) = l (f a)) (hr : ∀ a, m (1, a) = r (i a)) :
    C(Space f i, Z) where
  toFun := Quot.lift (Sum.elim l (Sum.elim r m)) (by
    intro p q h
    cases h with
    | left a => exact hl a
    | right a => exact hr a)
  continuous_toFun := continuous_quot_lift _ (l.continuous.sumElim (r.continuous.sumElim m.continuous))

@[simp] private theorem desc_left (l : C(D, Z)) (r : C(B, Z)) (m : C(I × A, Z)) (hl hr) (x : D) :
    desc f i l r m hl hr (left f i x) = l x := rfl
@[simp] private theorem desc_right (l : C(D, Z)) (r : C(B, Z)) (m : C(I × A, Z)) (hl hr) (x : B) :
    desc f i l r m hl hr (right f i x) = r x := rfl
@[simp] private theorem desc_middle (l : C(D, Z)) (r : C(B, Z)) (m : C(I × A, Z)) (hl hr) (x : I × A) :
    desc f i l r m hl hr (middle f i x) = m x := rfl

omit [TopologicalSpace Z] in
private theorem points {p q : Space f i → Z}
    (hl : ∀ d, p (left f i d) = q (left f i d))
    (hr : ∀ b, p (right f i b) = q (right f i b))
    (hm : ∀ x, p (middle f i x) = q (middle f i x)) : p = q := by
  funext z
  induction z using Quot.ind with
  | _ x =>
    rcases x with d | b | x
    · exact hl d
    · exact hr b
    · exact hm x

private def atTime {X : Type u} [TopologicalSpace X] (F : C(I × X, Z)) (t : I) : C(X, Z) :=
  F.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩

@[simp] private theorem atTime_apply {X : Type u} [TopologicalSpace X]
    (F : C(I × X, Z)) (t : I) (x : X) : atTime F t x = F (t, x) := rfl

/-- Descent also holds for homotopy families, with the ordinary product topology. -/
private def family (l : C(I × D, Z)) (r : C(I × B, Z)) (m : C(I × (I × A), Z))
    (hl : ∀ s a, m (s, 0, a) = l (s, f a))
    (hr : ∀ s a, m (s, 1, a) = r (s, i a)) : C(I × Space f i, Z) where
  toFun p := desc f i (atTime l p.1) (atTime r p.1) (atTime m p.1) (hl p.1) (hr p.1) p.2
  continuous_toFun := by
    apply (isQuotientMap_quot_mk (r := Relation f i)).continuous_lift_prod_right
    let e₁ := (Homeomorph.prodSumDistrib : I × (D ⊕ B ⊕ (I × A)) ≃ₜ
      (I × D) ⊕ (I × (B ⊕ (I × A))))
    let e₂ := (Homeomorph.prodSumDistrib : I × (B ⊕ (I × A)) ≃ₜ
      (I × B) ⊕ (I × (I × A)))
    have h := (l.continuous.sumElim
      ((r.continuous.sumElim m.continuous).comp e₂.continuous)).comp e₁.continuous
    convert h using 1
    funext p
    rcases p with ⟨s, d | b | x⟩ <;> rfl

@[simp] private theorem family_left (l : C(I × D, Z)) (r : C(I × B, Z))
    (m : C(I × (I × A), Z)) (hl hr) (s : I) (d : D) :
    family f i l r m hl hr (s, left f i d) = l (s, d) := rfl
@[simp] private theorem family_right (l : C(I × D, Z)) (r : C(I × B, Z))
    (m : C(I × (I × A), Z)) (hl hr) (s : I) (b : B) :
    family f i l r m hl hr (s, right f i b) = r (s, b) := rfl
@[simp] private theorem family_middle (l : C(I × D, Z)) (r : C(I × B, Z))
    (m : C(I × (I × A), Z)) (hl hr) (s : I) (x : I × A) :
    family f i l r m hl hr (s, middle f i x) = m (s, x) := rfl

private def map (f' : C(A', D')) (i' : C(A', B')) (a : C(A, A'))
    (b : C(B, B')) (d : C(D, D'))
    (hd : ∀ x, d (f x) = f' (a x)) (hb : ∀ x, b (i x) = i' (a x)) :
    C(Space f i, Space f' i') :=
  desc f i ((left f' i').comp d) ((right f' i').comp b)
    ((middle f' i').comp ((ContinuousMap.id I).prodMap a))
    (fun x => by simpa using congrArg (left f' i') (hd x).symm)
    (fun x => by simpa using congrArg (right f' i') (hb x).symm)

@[simp] private theorem map_left (f' : C(A', D')) (i' : C(A', B'))
    (a : C(A, A')) (b : C(B, B')) (d : C(D, D')) (hd hb) (x : D) :
    map f i f' i' a b d hd hb (left f i x) = left f' i' (d x) := rfl
@[simp] private theorem map_right (f' : C(A', D')) (i' : C(A', B'))
    (a : C(A, A')) (b : C(B, B')) (d : C(D, D')) (hd hb) (x : B) :
    map f i f' i' a b d hd hb (right f i x) = right f' i' (b x) := rfl
@[simp] private theorem map_middle (f' : C(A', D')) (i' : C(A', B'))
    (a : C(A, A')) (b : C(B, B')) (d : C(D, D')) (hd hb) (t : I) (x : A) :
    map f i f' i' a b d hd hb (middle f i (t, x)) = middle f' i' (t, a x) := rfl

/-- The collapsing map to the ordinary pushout. -/
private def collapse {A B D : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B) :
    C(Space f.hom i.hom, pushout (C := TopCat.{u}) f i) :=
  desc f.hom i.hom (pushout.inl f i).hom (pushout.inr f i).hom
    (((pushout.inl f i).hom.comp f.hom).comp ⟨Prod.snd, continuous_snd⟩)
    (by intro a; simp) (fun a => by
      change pushout.inl f i (f a) = pushout.inr f i (i a)
      exact congrArg (fun k : A ⟶ pushout (C := TopCat.{u}) f i => k a) pushout.condition)

@[simp] private theorem collapse_left {A B D : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B) (d : D) :
    collapse f i (left f.hom i.hom d) = pushout.inl f i d := rfl
@[simp] private theorem collapse_right {A B D : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B) (b : B) :
    collapse f i (right f.hom i.hom b) = pushout.inr f i b := rfl
@[simp] private theorem collapse_middle {A B D : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B) (x : I × A) :
    collapse f i (middle f.hom i.hom x) = pushout.inl f i (f x.2) := rfl

/-- Families descend through the ordinary pushout by currying in the interval. -/
private def pushoutFamily {A B D Z : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B)
    (l : C(I × D, Z)) (r : C(I × B, Z)) (h : ∀ s a, l (s, f a) = r (s, i a)) :
    C(I × pushout (C := TopCat.{u}) f i, Z) :=
  let L := (l.comp ⟨Prod.swap, continuous_swap⟩).curry
  let R := (r.comp ⟨Prod.swap, continuous_swap⟩).curry
  let F := pushout.desc (TopCat.ofHom L) (TopCat.ofHom R)
    (by ext a : 1; apply ContinuousMap.ext; intro s; exact h s a)
  F.hom.uncurry.comp ⟨Prod.swap, continuous_swap⟩

@[simp] private theorem pushoutFamily_inl {A B D Z : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B)
    (l : C(I × D, Z)) (r : C(I × B, Z)) (h) (s : I) (d : D) :
    pushoutFamily f i l r h (s, pushout.inl f i d) = l (s, d) := by
  unfold pushoutFamily
  dsimp
  exact congrArg (fun k : D ⟶ TopCat.of C(I, Z) => k d s) (pushout.inl_desc _ _ _)

@[simp] private theorem pushoutFamily_inr {A B D Z : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B)
    (l : C(I × D, Z)) (r : C(I × B, Z)) (h) (s : I) (b : B) :
    pushoutFamily f i l r h (s, pushout.inr f i b) = r (s, b) := by
  unfold pushoutFamily
  dsimp
  exact congrArg (fun k : B ⟶ TopCat.of C(I, Z) => k b s) (pushout.inr_desc _ _ _)

private theorem pushout_ext {A B D Z : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B)
    {p q : C(pushout (C := TopCat.{u}) f i, Z)}
    (hl : ∀ d, p (pushout.inl f i d) = q (pushout.inl f i d))
    (hr : ∀ b, p (pushout.inr f i b) = q (pushout.inr f i b)) : p = q := by
  have he : TopCat.ofHom p = TopCat.ofHom q :=
    pushout.hom_ext (TopCat.ext hl) (TopCat.ext hr)
  exact congrArg TopCat.Hom.hom he

private def sndMap (X : Type u) [TopologicalSpace X] : C(I × X, X) :=
  ⟨Prod.snd, continuous_snd⟩

@[simp] private theorem sndMap_apply {X : Type u} [TopologicalSpace X] (s : I) (x : X) :
    sndMap X (s, x) = x := rfl

/-- Homotopy extension on the attaching leg absorbs the added cylinder. -/
private theorem collapse_inverse {A B D : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B)
    (hi : HasHomotopyExtension i) : HasHomotopyInverse (collapse f i) := by
  let l := left f.hom i.hom
  let r := right f.hom i.hom
  let m := middle f.hom i.hom
  let h : ContinuousMap.Homotopy (r.comp i.hom) (l.comp f.hom) :=
    { toContinuousMap := m.comp ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩
      map_zero_left := fun a => by simp [m, r]
      map_one_left := fun a => by simp [m, l] }
  obtain ⟨R, K, hK⟩ := hi (TopCat.of (Space f.hom i.hom)) r (l.comp f.hom) h
  have track (s : I) (a : A) : K (s, i a) = m (unitInterval.symm s, a) := hK s a
  have endTrack (a : A) : R (i a) = l (f a) := by
    rw [← K.apply_one, track]
    simp [m, l]
  let S : pushout (C := TopCat.{u}) f i ⟶ TopCat.of (Space f.hom i.hom) :=
    pushout.desc (TopCat.ofHom l) (TopCat.ofHom R) (TopCat.ext (fun a => (endTrack a).symm))
  have s_left (d : D) : S (pushout.inl f i d) = l d :=
    congrArg (fun k : D ⟶ TopCat.of (Space f.hom i.hom) => k d) (pushout.inl_desc _ _ _)
  have s_right (b : B) : S (pushout.inr f i b) = R b :=
    congrArg (fun k : B ⟶ TopCat.of (Space f.hom i.hom) => k b) (pushout.inr_desc _ _ _)
  refine ⟨S.hom, ?_, ?_⟩
  · let M : C(I × (I × A), Space f.hom i.hom) :=
      m.comp ⟨fun p => (intervalMul (unitInterval.symm p.1) p.2.1, p.2.2), by fun_prop⟩
    have h₀ (s : I) (a : A) : M (s, 0, a) = l (f a) := by
      change m (intervalMul (unitInterval.symm s) 0, a) = l (f a)
      simp [m, l]
    have h₁ (s : I) (a : A) : M (s, 1, a) = K (s, i a) := by
      change m (intervalMul (unitInterval.symm s) 1, a) = K (s, i a)
      simp only [intervalMul_one, track]
    apply ContinuousMap.Homotopic.symm
    refine ⟨{ toContinuousMap := family f.hom i.hom (l.comp (sndMap D)) K.toContinuousMap M h₀ h₁
              map_zero_left := ?_, map_one_left := ?_ }⟩
    · apply congrFun
      apply points f.hom i.hom
      · intro d; rfl
      · intro b; exact K.apply_zero b
      · rintro ⟨t, a⟩
        change m (intervalMul (unitInterval.symm 0) t, a) = m (t, a)
        simp
    · apply congrFun
      apply points f.hom i.hom
      · intro d
        exact (s_left d).symm
      · intro b
        change K (1, b) = S (pushout.inr f i b)
        rw [K.apply_one, s_right]
      · rintro ⟨t, a⟩
        change m (intervalMul (unitInterval.symm 1) t, a) = S (pushout.inl f i (f a))
        rw [unitInterval.symm_one, zero_intervalMul, s_left]
        exact middle_zero _ _ _
  · let L : C(I × D, pushout (C := TopCat.{u}) f i) := (pushout.inl f i).hom.comp (sndMap D)
    let V : C(I × B, pushout (C := TopCat.{u}) f i) := (collapse f i).comp K.toContinuousMap
    have hv (s : I) (a : A) : L (s, f a) = V (s, i a) := by
      change pushout.inl f i (f a) = collapse f i (K (s, i a))
      rw [track]
      rfl
    let F := pushoutFamily (Z := pushout (C := TopCat.{u}) f i) f i L V hv
    apply ContinuousMap.Homotopic.symm
    refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_ }⟩
    · change ∀ x, atTime F 0 x = ContinuousMap.id _ x
      exact ContinuousMap.congr_fun (pushout_ext f i (by
        intro d; simp [F, L]) (by
        intro b
        simp only [atTime_apply, F, pushoutFamily_inr, V, ContinuousMap.comp_apply]
        change collapse f i (K (0, b)) = _
        rw [K.apply_zero]
        rfl))
    · change ∀ x, atTime F 1 x = ((collapse f i).comp S.hom) x
      exact ContinuousMap.congr_fun (pushout_ext f i (by
        intro d
        simp [F, L, s_left, l]) (by
        intro b
        simp [F, V, s_right]))

end DoubleMappingCylinder

private def clamp (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

@[fun_prop] private theorem continuous_clamp : Continuous clamp :=
  continuous_projIcc (h := zero_le_one)

private theorem clamp_of_mem (x : I) : clamp x = x := by
  exact Set.projIcc_val zero_le_one x

@[simp] private theorem clamp_zero : clamp 0 = 0 := clamp_of_mem 0
@[simp] private theorem clamp_one : clamp 1 = 1 := clamp_of_mem 1

private theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 0
  exact max_eq_left (le_trans (min_le_right _ _) h)

private theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]

/-- The mapping cylinder bottom has ordinary homotopy extension.
In the square of homotopy time and cylinder height, fold across
(s(1-t)=t) onto the two coordinate edges, fixing the top edge at time zero. -/
private theorem mappingCylinder_bottom_extension {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    HasHomotopyExtension
      (TopCat.ofHom (X := TopCat.of X) (Y := TopCat.of (MappingCylinder.Space f))
        (MappingCylinder.bottom f)) := by
  intro Z v w H
  let δ : I × (X × I) → ℝ := fun p => (p.1 : ℝ) * (1 - (p.2.2 : ℝ)) - p.2.2
  let base : C(I × (X × I), Z) :=
    v.comp ((MappingCylinder.cylinder f).comp
      ⟨fun p => (p.2.1, clamp (-δ p)), by dsimp [δ]; fun_prop⟩)
  let track : C(I × (X × I), Z) :=
    H.toContinuousMap.comp ⟨fun p => (clamp (δ p), p.2.1), by dsimp [δ]; fun_prop⟩
  let F : C(I × (X × I), Z) :=
    ⟨fun p => if δ p ≤ 0 then base p else track p,
      Continuous.if_le (f := δ) (g := fun _ => (0 : ℝ))
        base.continuous track.continuous (by dsimp [δ]; fun_prop) continuous_const (by
          intro p hp
          change v (MappingCylinder.cylinder f (p.2.1, clamp (-δ p))) =
            H (clamp (δ p), p.2.1)
          rw [hp, neg_zero, clamp_zero, H.apply_zero]
          rfl)⟩
  have topTrack (s : I) (x : X) : F (s, x, 1) = v (MappingCylinder.top f (f x)) := by
    have hd : δ (s, x, 1) = -1 := by simp [δ]
    change (if δ (s, x, 1) ≤ 0 then base (s, x, 1) else track (s, x, 1)) = _
    rw [hd, ite_eq_left (by norm_num)]
    change v (MappingCylinder.cylinder f (x, clamp (-δ (s, x, 1)))) = _
    rw [hd, neg_neg, clamp_one, MappingCylinder.cylinder_one]
  let G : C(I × MappingCylinder.Space f, Z) :=
    { toFun := fun p => MappingCylinder.descend f (DoubleMappingCylinder.atTime F p.1)
        (v.comp (MappingCylinder.top f)) (topTrack p.1) p.2
      continuous_toFun := by
        apply (MappingCylinder.projection_quotient f).continuous_lift_prod_right
        have h := (F.continuous.sumElim
          ((v.continuous.comp (MappingCylinder.top f).continuous).comp continuous_snd)).comp
          (Homeomorph.prodSumDistrib : I × ((X × I) ⊕ Y) ≃ₜ
            (I × (X × I)) ⊕ (I × Y)).continuous
        convert h using 1
        funext p
        rcases p with ⟨s, x | y⟩ <;> rfl }
  refine ⟨DoubleMappingCylinder.atTime G 1,
    { toContinuousMap := G
      map_zero_left := ?_
      map_one_left := fun _ => rfl }, ?_⟩
  · intro z
    induction z using Quot.ind with
    | _ w =>
      rcases w with x | y
      · rcases x with ⟨x, t⟩
        have hd : δ (0, x, t) = -(t : ℝ) := by simp [δ]
        change (if δ (0, x, t) ≤ 0 then base (0, x, t) else track (0, x, t)) = _
        rw [hd, ite_eq_left (neg_nonpos.mpr t.2.1)]
        change v (MappingCylinder.cylinder f (x, clamp (-δ (0, x, t)))) =
          v (MappingCylinder.cylinder f (x, t))
        rw [hd, neg_neg, clamp_of_mem]
      · rfl
  · intro s x
    have hd : δ (s, x, 0) = s := by simp [δ]
    change (if δ (s, x, 0) ≤ 0 then base (s, x, 0) else track (s, x, 0)) = H (s, x)
    by_cases hs : (s : ℝ) ≤ 0
    · have hs' : s = 0 := Subtype.ext (le_antisymm hs s.2.1)
      subst s
      rw [hd, ite_eq_left (by simp)]
      change v (MappingCylinder.cylinder f (x, clamp (-δ (0, x, 0)))) = H (0, x)
      have hzero : δ (0, x, 0) = 0 := hd
      rw [hzero, neg_zero, clamp_zero, H.apply_zero]
      rfl
    · rw [hd, ite_eq_right hs]
      change H (clamp (δ (s, x, 0)), x) = _
      rw [hd, clamp_of_mem]

private def tent (t : I) : I := clamp (min (2 * (t : ℝ)) (2 * (1 - (t : ℝ))))

@[fun_prop] private theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

@[simp] private theorem tent_zero : tent 0 = 0 := by norm_num [tent]
@[simp] private theorem tent_one : tent 1 = 0 := by norm_num [tent]

private theorem tent_left (t : I) (h : (t : ℝ) ≤ 1 / 2) :
    tent t = ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ := by
  unfold tent
  rw [min_eq_left (by linarith)]
  exact clamp_of_mem (⟨_, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ : I)

private theorem tent_right (t : I) (h : ¬ (t : ℝ) ≤ 1 / 2) :
    tent t = unitInterval.symm
      ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩ := by
  unfold tent
  rw [min_eq_right (by linarith [not_le.1 h])]
  convert clamp_of_mem (unitInterval.symm
      ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩) using 2
  simp only [unitInterval.coe_symm_eq]
  ring

private theorem trans_fixed {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f g k : C(X, Y)} (F : f.Homotopy g) (G : g.Homotopy k) {x : X} {y : Y}
    (hF : ∀ t, F (t, x) = y) (hG : ∀ t, G (t, x) = y) (t : I) :
    (F.trans G) (t, x) = y := by
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

/-- A homotopy equivalence with HEP admits a retraction and a deformation
stationary on the whole image of the inclusion. -/
private theorem deformation_of_extension {X Y : TopCat.{u}} (j : X ⟶ Y)
    (hj : HasHomotopyExtension j) (he : HasHomotopyInverse j.hom) :
    ∃ r : C(Y, X), ∃ H : (ContinuousMap.id Y).Homotopy (j.hom.comp r),
      (∀ x, r (j x) = x) ∧ ∀ s x, H (s, j x) = j x := by
  obtain ⟨v, ⟨V⟩, ⟨W⟩⟩ := he
  obtain ⟨r, R, hR⟩ := hj X v (ContinuousMap.id X) V
  have rj (x : X) : r (j x) = x := by
    rw [← R.apply_one, hR, V.apply_one]
    rfl
  let K : (ContinuousMap.id Y).Homotopy (j.hom.comp r) :=
    W.symm.trans ((ContinuousMap.Homotopy.refl j.hom).comp R)
  let e := j.hom.comp r
  have fix (x : X) : e (j x) = j x := congrArg j (rj x)
  have ee : e.comp e = e := by
    ext y
    exact fix (r y)
  let M : e.Homotopy e := (K.compContinuousMap e).cast rfl ee
  let L : (ContinuousMap.id Y).Homotopy e := K.trans M.symm
  have restrict (t : I) (x : X) : L (t, j x) = K (tent t, j x) := by
    change (K.trans M.symm) (t, j x) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with ht
    · rw [tent_left t ht]
    · rw [tent_right t ht]
      change K (_, e (j x)) = K (_, j x)
      rw [fix]
  let path : C(Y, C(I, Y)) := (L.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
  let constant : C(X, C(I, Y)) :=
    (j.hom.comp ⟨(Prod.fst : X × I → X), continuous_fst⟩).curry
  let erase : C(I × X, C(I, Y)) :=
    (K.toContinuousMap.comp
      ⟨fun p : (I × X) × I => (intervalMul (unitInterval.symm p.1.1) (tent p.2), j p.1.2),
        by fun_prop⟩).curry
  have erase_apply (s : I) (x : X) (t : I) :
      erase (s, x) t = K (intervalMul (unitInterval.symm s) (tent t), j x) := rfl
  let E : (path.comp j.hom).Homotopy constant :=
    { toContinuousMap := erase
      map_zero_left := by
        intro x
        ext t
        change erase (0, x) t = L (t, j x)
        rw [erase_apply, unitInterval.symm_zero, one_intervalMul]
        exact (restrict t x).symm
      map_one_left := by
        intro x
        ext t
        change erase (1, x) t = j x
        rw [erase_apply, unitInterval.symm_one, zero_intervalMul, K.apply_zero]
        rfl }
  obtain ⟨paths, P, hP⟩ := hj (TopCat.of C(I, Y)) path constant E
  let evaluate (t : I) : C(C(I, Y), Y) := ⟨fun q => q t, continuous_eval_const t⟩
  let start : C(Y, Y) := (evaluate 0).comp paths
  let finish : C(Y, Y) := (evaluate 1).comp paths
  let endpoint (t : I) : C(I × Y, Y) :=
    (evaluate t).comp P.toContinuousMap
  let A : (ContinuousMap.id Y).Homotopy start :=
    { toContinuousMap := endpoint 0
      map_zero_left := fun y => by
        change P (0, y) 0 = y
        rw [P.apply_zero]
        exact L.apply_zero y
      map_one_left := fun y => congrFun (congrArg DFunLike.coe (P.apply_one y)) 0 }
  let B : e.Homotopy finish :=
    { toContinuousMap := endpoint 1
      map_zero_left := fun y => by
        change P (0, y) 1 = e y
        rw [P.apply_zero]
        exact L.apply_one y
      map_one_left := fun y => congrFun (congrArg DFunLike.coe (P.apply_one y)) 1 }
  let C : start.Homotopy finish :=
    { toContinuousMap := paths.uncurry.comp ⟨Prod.swap, continuous_swap⟩
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  have hA (s : I) (x : X) : A (s, j x) = j x := by
    change P (s, j x) 0 = _
    rw [hP]
    change erase (s, x) 0 = _
    rw [erase_apply, tent_zero, intervalMul_zero, K.apply_zero]
    rfl
  have hB (s : I) (x : X) : B (s, j x) = j x := by
    change P (s, j x) 1 = _
    rw [hP]
    change erase (s, x) 1 = _
    rw [erase_apply, tent_one, intervalMul_zero, K.apply_zero]
    rfl
  have hC (s : I) (x : X) : C (s, j x) = j x := by
    change paths (j x) s = _
    rw [← P.apply_one, hP]
    change erase (1, x) s = _
    rw [erase_apply, unitInterval.symm_one, zero_intervalMul, K.apply_zero]
    rfl
  exact ⟨r, A.trans (C.trans B.symm), rj,
    fun s x => trans_fixed A (C.trans B.symm) (fun t => hA t x)
      (fun t => trans_fixed C B.symm (fun t => hC t x)
        (fun q => hB (unitInterval.symm q) x) t) s⟩


private def squeezeTime (t : I) : I := clamp (2 * (t : ℝ) - 1 / 2)

@[fun_prop] private theorem continuous_squeezeTime : Continuous squeezeTime := by
  unfold squeezeTime
  fun_prop

private theorem squeezeTime_left (t : I) (h : (t : ℝ) ≤ 1 / 4) :
    squeezeTime t = 0 := clamp_of_nonpos (by linarith)

private theorem squeezeTime_right (t : I) (h : 3 / 4 ≤ (t : ℝ)) :
    squeezeTime t = 1 := clamp_of_one_le (by linarith)

@[simp] private theorem squeezeTime_zero : squeezeTime 0 = 0 := squeezeTime_left _ (by norm_num)
@[simp] private theorem squeezeTime_one : squeezeTime 1 = 1 := squeezeTime_right _ (by norm_num)

/-- The middle path with a quarter of the interval reserved for each attaching track.
The right track is parametrized in reverse, with its time zero at the right end. -/
private def collar {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (L M R : C(I × X, Z)) (hL : ∀ x, L (1, x) = M (0, x))
    (hR : ∀ x, M (1, x) = R (1, x)) : C(I × X, Z) where
  toFun p :=
    if (p.1 : ℝ) ≤ 1 / 4 then L (clamp (4 * (p.1 : ℝ)), p.2)
    else if (p.1 : ℝ) ≤ 3 / 4 then M (squeezeTime p.1, p.2)
    else R (clamp (4 * (1 - (p.1 : ℝ))), p.2)
  continuous_toFun := by
    have h₀ : Continuous (fun p : I × X => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have l : Continuous (fun p : I × X => L (clamp (4 * (p.1 : ℝ)), p.2)) :=
      L.continuous.comp (by fun_prop)
    have m : Continuous (fun p : I × X => M (squeezeTime p.1, p.2)) :=
      M.continuous.comp (by fun_prop)
    have r : Continuous (fun p : I × X => R (clamp (4 * (1 - (p.1 : ℝ))), p.2)) :=
      R.continuous.comp (by fun_prop)
    apply l.if_le (m.if_le r h₀ continuous_const ?_) h₀ continuous_const
    · intro p hp
      rw [ite_eq_left (by linarith : (p.1 : ℝ) ≤ 3 / 4),
        squeezeTime_left _ hp.le, hp]
      norm_num
      exact hL p.2
    · intro p hp
      rw [squeezeTime_right _ hp.ge, hp]
      norm_num
      exact hR p.2

private theorem collar_apply {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (L M R : C(I × X, Z)) (hL hR) (t : I) (x : X) :
    collar L M R hL hR (t, x) =
      if (t : ℝ) ≤ 1 / 4 then L (clamp (4 * (t : ℝ)), x)
      else if (t : ℝ) ≤ 3 / 4 then M (squeezeTime t, x)
      else R (clamp (4 * (1 - (t : ℝ))), x) := rfl

@[simp] private theorem collar_zero {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (L M R : C(I × X, Z)) (hL hR) (x : X) : collar L M R hL hR (0, x) = L (0, x) := by
  rw [collar_apply]
  norm_num

@[simp] private theorem collar_one {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (L M R : C(I × X, Z)) (hL hR) (x : X) : collar L M R hL hR (1, x) = R (0, x) := by
  rw [collar_apply]
  norm_num

private def interpolate (s t t' : I) : I :=
  clamp ((1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (t' : ℝ))

@[fun_prop] private theorem continuous_interpolate :
    Continuous (fun p : I × I × I => interpolate p.1 p.2.1 p.2.2) := by
  unfold interpolate
  fun_prop

@[simp] private theorem interpolate_zero (t t' : I) : interpolate 0 t t' = t := by
  simpa [interpolate] using clamp_of_mem t
@[simp] private theorem interpolate_one (t t' : I) : interpolate 1 t t' = t' := by
  simpa [interpolate] using clamp_of_mem t'
@[simp] private theorem interpolate_zero_zero (s : I) : interpolate s 0 0 = 0 := by
  simp [interpolate]
@[simp] private theorem interpolate_one_one (s : I) : interpolate s 1 1 = 1 := by
  simp [interpolate]

namespace DoubleMappingCylinder

variable {A B D A' B' D' : Type u}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
  [TopologicalSpace A'] [TopologicalSpace B'] [TopologicalSpace D']

private def squeeze (f : C(A, D)) (i : C(A, B)) : C(Space f i, Space f i) :=
  desc f i (left f i) (right f i)
    ((middle f i).comp ⟨fun p => (squeezeTime p.1, p.2), by fun_prop⟩)
    (by intro a; simp) (by intro a; simp)

@[simp] private theorem squeeze_left (f : C(A, D)) (i : C(A, B)) (d : D) :
    squeeze f i (left f i d) = left f i d := rfl
@[simp] private theorem squeeze_right (f : C(A, D)) (i : C(A, B)) (b : B) :
    squeeze f i (right f i b) = right f i b := rfl
@[simp] private theorem squeeze_middle (f : C(A, D)) (i : C(A, B)) (t : I) (a : A) :
    squeeze f i (middle f i (t, a)) = middle f i (squeezeTime t, a) := rfl

private theorem squeeze_homotopic (f : C(A, D)) (i : C(A, B)) :
    (squeeze f i).Homotopic (ContinuousMap.id (Space f i)) := by
  let M : C(I × (I × A), Space f i) :=
    (middle f i).comp
      ⟨fun p => (interpolate p.1 (squeezeTime p.2.1) p.2.1, p.2.2), by fun_prop⟩
  let F := family f i ((left f i).comp (sndMap D)) ((right f i).comp (sndMap B)) M
    (fun s a => by change middle f i (interpolate s (squeezeTime 0) 0, a) = _; simp)
    (fun s a => by change middle f i (interpolate s (squeezeTime 1) 1, a) = _; simp)
  refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_ }⟩
  · apply congrFun
    apply points f i
    · intro; rfl
    · intro; rfl
    · rintro ⟨t, a⟩
      change middle f i (interpolate 0 (squeezeTime t) t, a) = middle f i (squeezeTime t, a)
      simp
  · apply congrFun
    apply points f i
    · intro; rfl
    · intro; rfl
    · rintro ⟨t, a⟩
      change middle f i (interpolate 1 (squeezeTime t) t, a) = middle f i (t, a)
      simp

/-- A stationary deformation on each wing descends to the double cylinder
when the cylinder's domain is held fixed. -/
private theorem wings_inverse (f : C(A, D)) (i : C(A, B))
    (d : C(D, D')) (b : C(B, B')) (v : C(D', D)) (w : C(B', B))
    (hd : ∀ x, v (d x) = x) (hb : ∀ x, w (b x) = x)
    (Hd : (ContinuousMap.id D').Homotopy (d.comp v))
    (Hb : (ContinuousMap.id B').Homotopy (b.comp w))
    (sd : ∀ t x, Hd (t, d x) = d x) (sb : ∀ t x, Hb (t, b x) = b x) :
    HasHomotopyInverse
      (map f i (d.comp f) (b.comp i) (ContinuousMap.id A) b d (fun _ => rfl) (fun _ => rfl)) := by
  let f' := d.comp f
  let i' := b.comp i
  let F := map f i f' i' (ContinuousMap.id A) b d (fun _ => rfl) (fun _ => rfl)
  let G := map f' i' f i (ContinuousMap.id A) w v (fun a => hd (f a)) (fun a => hb (i a))
  have e : G.comp F = ContinuousMap.id (Space f i) := by
    apply ContinuousMap.coe_injective
    apply points f i
    · intro x; change left f i (v (d x)) = left f i x; rw [hd]
    · intro x; change right f i (w (b x)) = right f i x; rw [hb]
    · intro; rfl
  let T := family f' i' ((left f' i').comp Hd.toContinuousMap)
    ((right f' i').comp Hb.toContinuousMap) ((middle f' i').comp (sndMap _))
    (fun s a => by change middle f' i' (0, a) = left f' i' (Hd (s, d (f a))); rw [sd]; simp [f'])
    (fun s a => by change middle f' i' (1, a) = right f' i' (Hb (s, b (i a))); rw [sb]; simp [i'])
  refine ⟨G, e ▸ .refl _, .symm ⟨{ toContinuousMap := T, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · apply congrFun
    apply points f' i'
    · intro x; change left f' i' (Hd (0, x)) = left f' i' x; rw [Hd.apply_zero]; rfl
    · intro x; change right f' i' (Hb (0, x)) = right f' i' x; rw [Hb.apply_zero]; rfl
    · intro; rfl
  · apply congrFun
    apply points f' i'
    · intro x; change left f' i' (Hd (1, x)) = left f' i' (d (v x)); rw [Hd.apply_one]; rfl
    · intro x; change right f' i' (Hb (1, x)) = right f' i' (b (w x)); rw [Hb.apply_one]; rfl
    · intro; rfl


/-- Replacing the domain of the span by a stationary deformation equivalence.
The two short end segments of the inverse carry the tracks of the attaching maps. -/
private theorem domain_inverse (f' : C(A', D)) (i' : C(A', B))
    (j : C(A, A')) (v : C(A', A))
    (h : ∀ a, v (j a) = a)
    (H : (ContinuousMap.id A').Homotopy (j.comp v))
    (stationary : ∀ s a, H (s, j a) = j a) :
    HasHomotopyInverse
      (map (f'.comp j) (i'.comp j) f' i' j (ContinuousMap.id B) (ContinuousMap.id D)
        (fun _ => rfl) (fun _ => rfl)) := by
  let f := f'.comp j
  let i := i'.comp j
  let F := map f i f' i' j (ContinuousMap.id B) (ContinuousMap.id D)
    (fun _ => rfl) (fun _ => rfl)
  let L := ((left f i).comp f').comp H.toContinuousMap
  let R := ((right f i).comp i').comp H.toContinuousMap
  let M := (middle f i).comp ((ContinuousMap.id I).prodMap v)
  have hL (x : A') : L (1, x) = M (0, x) := by
    change left f i (f' (H (1, x))) = middle f i (0, v x)
    rw [H.apply_one, middle_zero]
    rfl
  have hR (x : A') : M (1, x) = R (1, x) := by
    change middle f i (1, v x) = right f i (i' (H (1, x)))
    rw [H.apply_one, middle_one]
    rfl
  let G := desc f' i' (left f i) (right f i) (collar L M R hL hR)
    (fun x => by rw [collar_zero]; change left f i (f' (H (0, x))) = _; rw [H.apply_zero]; rfl)
    (fun x => by rw [collar_one]; change right f i (i' (H (0, x))) = _; rw [H.apply_zero]; rfl)
  refine ⟨G, ?_, ?_⟩
  · have he : G.comp F = squeeze f i := by
      apply ContinuousMap.coe_injective
      apply points f i
      · intro; rfl
      · intro; rfl
      · rintro ⟨t, a⟩
        change collar L M R hL hR (t, j a) = middle f i (squeezeTime t, a)
        rw [collar_apply]
        split_ifs with ht ht'
        · change left f i (f' (H (clamp (4 * (t : ℝ)), j a))) = _
          rw [stationary, squeezeTime_left _ ht, middle_zero]
          rfl
        · change middle f i (squeezeTime t, v (j a)) = _
          rw [h]
        · change right f i (i' (H (clamp (4 * (1 - (t : ℝ))), j a))) = _
          rw [stationary, squeezeTime_right _ (le_of_lt (not_le.1 ht')), middle_one]
          rfl
    rw [he]
    exact squeeze_homotopic f i
  · let L' : C(I × (I × A'), Space f' i') := ((left f' i').comp f').comp
      (H.toContinuousMap.comp ⟨fun p => (intervalMul p.2.1 p.1, p.2.2), by fun_prop⟩)
    let R' : C(I × (I × A'), Space f' i') := ((right f' i').comp i').comp
      (H.toContinuousMap.comp ⟨fun p => (intervalMul p.2.1 p.1, p.2.2), by fun_prop⟩)
    let M' : C(I × (I × A'), Space f' i') := (middle f' i').comp
      ⟨fun p => (p.1, H p.2), by exact continuous_fst.prodMk (H.continuous.comp continuous_snd)⟩
    have hL' (p : I × A') : L' (1, p) = M' (0, p) := by
      change left f' i' (f' (H (intervalMul p.1 1, p.2))) = middle f' i' (0, H p)
      rcases p with ⟨s, x⟩
      simp
    have hR' (p : I × A') : M' (1, p) = R' (1, p) := by
      change middle f' i' (1, H p) = right f' i' (i' (H (intervalMul p.1 1, p.2)))
      rcases p with ⟨s, x⟩
      simp
    let N : C(I × (I × A'), Space f' i') :=
      (collar L' M' R' hL' hR').comp
        ⟨fun p => (p.2.1, p.1, p.2.2), by fun_prop⟩
    have h₀ (s : I) (x : A') : N (s, 0, x) = left f' i' (f' x) := by
      change collar L' M' R' hL' hR' (0, (s, x)) = _
      rw [collar_zero]
      change left f' i' (f' (H (intervalMul s 0, x))) = _
      rw [intervalMul_zero, H.apply_zero]
      rfl
    have h₁ (s : I) (x : A') : N (s, 1, x) = right f' i' (i' x) := by
      change collar L' M' R' hL' hR' (1, (s, x)) = _
      rw [collar_one]
      change right f' i' (i' (H (intervalMul s 0, x))) = _
      rw [intervalMul_zero, H.apply_zero]
      rfl
    let T := family f' i' ((left f' i').comp (sndMap D)) ((right f' i').comp (sndMap B)) N h₀ h₁
    have he : (squeeze f' i').Homotopic (F.comp G) := by
      refine ⟨{ toContinuousMap := T, map_zero_left := ?_, map_one_left := ?_ }⟩
      · apply congrFun
        apply points f' i'
        · intro; rfl
        · intro; rfl
        · rintro ⟨t, x⟩
          change collar L' M' R' hL' hR' (t, (0, x)) = middle f' i' (squeezeTime t, x)
          rw [collar_apply]
          split_ifs with ht ht'
          · change left f' i' (f' (H (intervalMul 0 _, x))) = _
            rw [zero_intervalMul, H.apply_zero, squeezeTime_left _ ht, middle_zero]
            rfl
          · change middle f' i' (squeezeTime t, H (0, x)) = _
            rw [H.apply_zero]
            rfl
          · change right f' i' (i' (H (intervalMul 0 _, x))) = _
            rw [zero_intervalMul, H.apply_zero,
              squeezeTime_right _ (le_of_lt (not_le.1 ht')), middle_one]
            rfl
      · apply congrFun
        apply points f' i'
        · intro; rfl
        · intro; rfl
        · rintro ⟨t, x⟩
          change collar L' M' R' hL' hR' (t, (1, x)) = F (collar L M R hL hR (t, x))
          rw [collar_apply, collar_apply]
          split_ifs
          · change left f' i' (f' (H (intervalMul 1 _, x))) = left f' i' (f' (H (_, x)))
            rw [one_intervalMul]
          · change middle f' i' (squeezeTime t, H (1, x)) = middle f' i' (squeezeTime t, j (v x))
            rw [H.apply_one]
            rfl
          · change right f' i' (i' (H (intervalMul 1 _, x))) = right f' i' (i' (H (_, x)))
            rw [one_intervalMul]
    exact he.symm.trans (squeeze_homotopic f' i')


/-- A map of spans induces a map on their ordinary mapping cylinders. -/
private def cylinderMap {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (a : C(X, Y)) (a' : C(X', Y')) (f : C(X, X')) (g : C(Y, Y'))
    (h : ∀ x, a' (f x) = g (a x)) :
    C(MappingCylinder.Space a, MappingCylinder.Space a') :=
  MappingCylinder.descend a
    ((MappingCylinder.cylinder a').comp (f.prodMap (ContinuousMap.id I)))
    ((MappingCylinder.top a').comp g)
    (fun x => by
      change MappingCylinder.cylinder a' (f x, 1) = MappingCylinder.top a' (g (a x))
      rw [MappingCylinder.cylinder_one, h])

private theorem cylinderMap_bottom {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (a : C(X, Y)) (a' : C(X', Y')) (f : C(X, X')) (g : C(Y, Y'))
    (h : ∀ x, a' (f x) = g (a x)) (x : X) :
    cylinderMap a a' f g h (MappingCylinder.bottom a x) = MappingCylinder.bottom a' (f x) := rfl

private theorem cylinderMap_retract {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (a : C(X, Y)) (a' : C(X', Y')) (f : C(X, X')) (g : C(Y, Y'))
    (h : ∀ x, a' (f x) = g (a x)) (x : MappingCylinder.Space a) :
    MappingCylinder.retract a' (cylinderMap a a' f g h x) = g (MappingCylinder.retract a x) := by
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨x, t⟩ | y
    · exact h x
    · rfl

private theorem cylinderMap_slide {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (a : C(X, Y)) (a' : C(X', Y')) (f : C(X, X')) (g : C(Y, Y'))
    (h : ∀ x, a' (f x) = g (a x)) (s : I) (x : MappingCylinder.Space a) :
    MappingCylinder.slide a' (s, cylinderMap a a' f g h x) =
      cylinderMap a a' f g h (MappingCylinder.slide a (s, x)) := by
  induction x using Quot.ind with
  | _ p => rcases p with ⟨x, t⟩ | y <;> rfl

private theorem cylinderBottom_deformation {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (hf : HasHomotopyInverse f) :
    ∃ r : C(MappingCylinder.Space f, X),
      ∃ H : (ContinuousMap.id (MappingCylinder.Space f)).Homotopy ((MappingCylinder.bottom f).comp r),
      (∀ x, r (MappingCylinder.bottom f x) = x) ∧
      ∀ s x, H (s, MappingCylinder.bottom f x) = MappingCylinder.bottom f x := by
  have hr : HasHomotopyInverse (MappingCylinder.retract f) :=
    ⟨MappingCylinder.top f, (MappingCylinder.retractEquivalence f).left_inv,
      (MappingCylinder.retractEquivalence f).right_inv⟩
  apply deformation_of_extension (TopCat.ofHom (MappingCylinder.bottom f))
    (mappingCylinder_bottom_extension f)
  exact inverse_of_comp_right (f := MappingCylinder.bottom f) hr hf

/-- The natural retractions from the three ordinary mapping cylinders onto
the target span induce a homotopy equivalence of double mapping cylinders. -/
private theorem cylinderRetraction_inverse
    (f : C(A, D)) (i : C(A, B)) (f' : C(A', D')) (i' : C(A', B'))
    (a : C(A, A')) (b : C(B, B')) (d : C(D, D'))
    (hd : ∀ x, d (f x) = f' (a x)) (hb : ∀ x, b (i x) = i' (a x)) :
    HasHomotopyInverse
      (map (cylinderMap a d f f' hd) (cylinderMap a b i i' hb) f' i'
        (MappingCylinder.retract a) (MappingCylinder.retract b) (MappingCylinder.retract d)
        (cylinderMap_retract a d f f' hd) (cylinderMap_retract a b i i' hb)) := by
  let fc := cylinderMap a d f f' hd
  let ic := cylinderMap a b i i' hb
  let F := map fc ic f' i' (MappingCylinder.retract a) (MappingCylinder.retract b)
    (MappingCylinder.retract d) (cylinderMap_retract a d f f' hd) (cylinderMap_retract a b i i' hb)
  let G := map f' i' fc ic (MappingCylinder.top a) (MappingCylinder.top b)
    (MappingCylinder.top d) (fun _ => rfl) (fun _ => rfl)
  have e : F.comp G = ContinuousMap.id (Space f' i') := by
    apply ContinuousMap.coe_injective
    apply points f' i' <;> intros <;> rfl
  let L := (left fc ic).comp (MappingCylinder.slide d).toContinuousMap
  let R := (right fc ic).comp (MappingCylinder.slide b).toContinuousMap
  let M : C(I × (I × MappingCylinder.Space a), Space fc ic) := (middle fc ic).comp
    ⟨fun p => (p.2.1, MappingCylinder.slide a (p.1, p.2.2)),
      continuous_fst.comp continuous_snd |>.prodMk
        ((MappingCylinder.slide a).continuous.comp (by fun_prop))⟩
  have h₀ (s : I) (x : MappingCylinder.Space a) : M (s, 0, x) = L (s, fc x) := by
    change middle fc ic (0, MappingCylinder.slide a (s, x)) =
      left fc ic (MappingCylinder.slide d (s, fc x))
    rw [middle_zero, cylinderMap_slide a d f f' hd]
  have h₁ (s : I) (x : MappingCylinder.Space a) : M (s, 1, x) = R (s, ic x) := by
    change middle fc ic (1, MappingCylinder.slide a (s, x)) =
      right fc ic (MappingCylinder.slide b (s, ic x))
    rw [middle_one, cylinderMap_slide a b i i' hb]
  refine ⟨G, ?_, e ▸ .refl _⟩
  apply ContinuousMap.Homotopic.symm
  refine ⟨{
    toContinuousMap := family fc ic L R M h₀ h₁
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · apply congrFun
    apply points fc ic
    · intro x
      change left fc ic (MappingCylinder.slide d (0, x)) = left fc ic x
      rw [(MappingCylinder.slide d).apply_zero]
      rfl
    · intro x
      change right fc ic (MappingCylinder.slide b (0, x)) = right fc ic x
      rw [(MappingCylinder.slide b).apply_zero]
      rfl
    · rintro ⟨t, x⟩
      change middle fc ic (t, MappingCylinder.slide a (0, x)) = middle fc ic (t, x)
      rw [(MappingCylinder.slide a).apply_zero]
      rfl
  · apply congrFun
    apply points fc ic
    · intro x
      change left fc ic (MappingCylinder.slide d (1, x)) =
        left fc ic (MappingCylinder.top d (MappingCylinder.retract d x))
      rw [(MappingCylinder.slide d).apply_one]
      rfl
    · intro x
      change right fc ic (MappingCylinder.slide b (1, x)) =
        right fc ic (MappingCylinder.top b (MappingCylinder.retract b x))
      rw [(MappingCylinder.slide b).apply_one]
      rfl
    · rintro ⟨t, x⟩
      change middle fc ic (t, MappingCylinder.slide a (1, x)) =
        middle fc ic (t, MappingCylinder.top a (MappingCylinder.retract a x))
      rw [(MappingCylinder.slide a).apply_one]
      rfl

/-- Homotopy invariance of the double mapping cylinder for a strict map of spans. -/
private theorem comparison_inverse
    (f : C(A, D)) (i : C(A, B)) (f' : C(A', D')) (i' : C(A', B'))
    (a : C(A, A')) (b : C(B, B')) (d : C(D, D'))
    (hd : ∀ x, d (f x) = f' (a x)) (hb : ∀ x, b (i x) = i' (a x))
    (ha : HasHomotopyInverse a) (hb' : HasHomotopyInverse b) (hd' : HasHomotopyInverse d) :
    HasHomotopyInverse (map f i f' i' a b d hd hb) := by
  let fc := cylinderMap a d f f' hd
  let ic := cylinderMap a b i i' hb
  let ja := MappingCylinder.bottom a
  let jb := MappingCylinder.bottom b
  let jd := MappingCylinder.bottom d
  have hf (x : A) : jd (f x) = fc (ja x) := (cylinderMap_bottom a d f f' hd x).symm
  have hi (x : A) : jb (i x) = ic (ja x) := (cylinderMap_bottom a b i i' hb x).symm
  let J := map f i fc ic ja jb jd hf hi
  let P := map fc ic f' i' (MappingCylinder.retract a) (MappingCylinder.retract b)
    (MappingCylinder.retract d) (cylinderMap_retract a d f f' hd) (cylinderMap_retract a b i i' hb)
  have e : P.comp J = map f i f' i' a b d hd hb := by
    apply ContinuousMap.coe_injective
    apply points f i <;> intros <;> rfl
  suffices jEquiv : HasHomotopyInverse J by
    rw [← e]
    exact homotopyInverse_comp J P jEquiv (cylinderRetraction_inverse f i f' i' a b d hd hb)
  obtain ⟨ra, Ha, ea, sa⟩ := cylinderBottom_deformation a ha
  obtain ⟨rb, Hb, eb, sb⟩ := cylinderBottom_deformation b hb'
  obtain ⟨rd, Hd, ed, sd⟩ := cylinderBottom_deformation d hd'
  let J₁ := map f i (jd.comp f) (jb.comp i) (ContinuousMap.id A) jb jd
    (fun _ => rfl) (fun _ => rfl)
  let J₂ := map (jd.comp f) (jb.comp i) fc ic ja (ContinuousMap.id _) (ContinuousMap.id _) hf hi
  have ee : J₂.comp J₁ = J := by
    apply ContinuousMap.coe_injective
    apply points f i <;> intros <;> rfl
  rw [← ee]
  apply homotopyInverse_comp
  · exact wings_inverse f i jd jb rd rb ed eb Hd Hb sd sb
  · have hAux {g : C(A, MappingCylinder.Space d)} {k : C(A, MappingCylinder.Space b)}
        (hg : ∀ x, g x = fc (ja x)) (hk : ∀ x, k x = ic (ja x)) :
        HasHomotopyInverse (map g k fc ic ja (ContinuousMap.id _) (ContinuousMap.id _) hg hk) := by
      have eg : g = fc.comp ja := ContinuousMap.ext hg
      have ek : k = ic.comp ja := ContinuousMap.ext hk
      subst g
      subst k
      exact domain_inverse fc ic ja ra ea Ha sa
    exact hAux hf hi

private theorem collapse_natural {A B D A' B' D' : TopCat.{u}}
    (f : A ⟶ D) (i : A ⟶ B) (f' : A' ⟶ D') (i' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D')
    (hd : f ≫ d = a ≫ f') (hb : i ≫ b = a ≫ i') :
    let hd' (x : A) : d (f x) = f' (a x) := congrArg (fun k : A ⟶ D' => k x) hd
    let hb' (x : A) : b (i x) = i' (a x) := congrArg (fun k : A ⟶ B' => k x) hb
    ((pushout.map f i f' i' d b a hd hb).hom).comp (collapse f i) =
      (collapse f' i').comp (map f.hom i.hom f'.hom i'.hom a.hom b.hom d.hom hd' hb') := by
  dsimp only
  apply ContinuousMap.coe_injective
  apply points f.hom i.hom
  · intro x
    change ((pushout.inl f i ≫ pushout.map f i f' i' d b a hd hb) x) =
      ((d ≫ pushout.inl f' i') x)
    simp
  · intro x
    change ((pushout.inr f i ≫ pushout.map f i f' i' d b a hd hb) x) =
      ((b ≫ pushout.inr f' i') x)
    simp
  · rintro ⟨t, x⟩
    change ((pushout.inl f i ≫ pushout.map f i f' i' d b a hd hb) (f x)) =
      pushout.inl f' i' (f' (a x))
    rw [show pushout.inl f i ≫ pushout.map f i f' i' d b a hd hb = d ≫ pushout.inl f' i' by simp]
    change pushout.inl f' i' (d (f x)) = _
    rw [show d (f x) = f' (a x) from congrArg (fun k : A ⟶ D' => k x) hd]

end DoubleMappingCylinder

/-- Gluing comparison for the actual pushout map. Homotopy extension on the
attaching leg in each span supplies the equivalence with the double cylinder. -/
theorem realizationPushoutComparison : RealizationPushoutSpec.realizationPushoutComparison.{u} := by
  intro A B D A' B' D' f i f' i' a b d hd hb hi hi' ha heB heD
  dsimp only
  refine ⟨by simp, by simp, ?_⟩
  apply inverse_of_comp_left (DoubleMappingCylinder.collapse_inverse f i hi.2)
  rw [DoubleMappingCylinder.collapse_natural f i f' i' a b d hd hb]
  apply homotopyInverse_comp
  · exact DoubleMappingCylinder.comparison_inverse f.hom i.hom f'.hom i'.hom
      a.hom b.hom d.hom _ _ ha heB heD
  · exact DoubleMappingCylinder.collapse_inverse f' i' hi'.2


/-- The same comparison for any specified pushout squares, such as the
realizations of skeletal attachment squares. -/
theorem realizationPushoutComparison_of_isPushout
    {A B D A' B' D' P P' : TopCat.{u}}
    {f : A ⟶ D} {i : A ⟶ B} {f' : A' ⟶ D'} {i' : A' ⟶ B'}
    {l : D ⟶ P} {r : B ⟶ P} {l' : D' ⟶ P'} {r' : B' ⟶ P'}
    (hp : IsPushout f i l r) (hp' : IsPushout f' i' l' r')
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {q : P ⟶ P'}
    (hd : f ≫ d = a ≫ f') (hb : i ≫ b = a ≫ i')
    (hl : l ≫ q = d ≫ l') (hr : r ≫ q = b ≫ r')
    (hi : ClosedCofibration i) (hi' : ClosedCofibration i')
    (ha : HasHomotopyInverse a.hom) (hB : HasHomotopyInverse b.hom)
    (hD : HasHomotopyInverse d.hom) : HasHomotopyInverse q.hom := by
  let e := hp.isoPushout
  let e' := hp'.isoPushout
  let m := pushout.map f i f' i' d b a hd hb
  obtain ⟨hm₀, hm₁, hm⟩ :=
    realizationPushoutComparison f i f' i' a b d hd hb hi hi' ha hB hD
  have he : q = e.hom ≫ m ≫ e'.inv := by
    apply hp.hom_ext
    · rw [hl, ← Category.assoc l, hp.inl_isoPushout_hom, ← Category.assoc, hm₀,
        Category.assoc, hp'.inl_isoPushout_inv]
    · rw [hr, ← Category.assoc r, hp.inr_isoPushout_hom, ← Category.assoc, hm₁,
        Category.assoc, hp'.inr_isoPushout_inv]
  rw [he]
  change HasHomotopyInverse ((e'.inv.hom.comp m.hom).comp e.hom.hom)
  have he₁ : HasHomotopyInverse e.hom.hom := homeomorph_hasHomotopyInverse (TopCat.homeoOfIso e)
  have he₂ : HasHomotopyInverse e'.inv.hom := homeomorph_hasHomotopyInverse (TopCat.homeoOfIso e'.symm)
  exact homotopyInverse_comp e.hom.hom (e'.inv.hom.comp m.hom) he₁
    (homotopyInverse_comp m.hom e'.inv.hom hm he₂)

end KTheoryFoundations.Topology
