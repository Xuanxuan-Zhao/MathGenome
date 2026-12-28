import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPrism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

noncomputable section
open scoped unitInterval
universe u v
namespace JointTopology.Homotopy.HPrism
open Spec HCG

/- Straighten the square to the trapezoid t ≤ v ≤ 4-t. Reflection in
each vertical segment exchanges the base with the other three edges. -/
private def enc (x t : ℝ) := min (max (4*x) (2*x+t)) (2*x+2-t)
private def dec (v t : ℝ) := max (min (v/4) ((v-t)/2)) ((v-2+t)/2)
private def roof (v : ℝ) := min 1 (min v (4-v))

private theorem left (x t : ℝ) (ht : t ≤ 1) : dec (enc x t) t = x := by
  unfold dec enc
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem right (v t : ℝ) (ht : t ≤ 1) : enc (dec v t) t = v := by
  unfold dec enc
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem bounds (x t : I) : (t : ℝ) ≤ roof (enc x t) := by
  have := x.property.1
  have := x.property.2
  have := t.property.2
  unfold roof enc
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem decBounds (v : ℝ) (t : I) (h : (t : ℝ) ≤ roof v) : dec v t ∈ I := by
  simp only [roof, le_min_iff] at h
  unfold dec
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith [t.property.1]

private theorem edge (x t : I) :
    roof (enc x t) = (t : ℝ) ↔ t = 1 ∨ x = 0 ∨ x = 1 := by
  rw [← Subtype.val_inj (a := t) (b := 1), ← Subtype.val_inj (a := x) (b := 0),
    ← Subtype.val_inj (a := x) (b := 1)]
  change _ ↔ (t : ℝ) = 1 ∨ (x : ℝ) = 0 ∨ (x : ℝ) = 1
  have ht := t.property.2
  have hx := x.property.1
  have hy := x.property.2
  unfold roof enc
  simp only [min_def, max_def]
  split_ifs <;> grind

private def height (z : I × I) : I :=
  ⟨roof (enc z.1 z.2) - z.2, sub_nonneg.mpr (bounds _ _),
    (sub_le_self _ z.2.property.1).trans (min_le_left _ _)⟩

private def reflectSq (z : I × I) : I × I :=
  (⟨dec (enc z.1 z.2) (height z), decBounds _ _ (sub_le_self _ z.2.property.1)⟩,
   height z)

private theorem invariant (z : I × I) :
    enc (reflectSq z).1 (reflectSq z).2 = enc z.1 z.2 :=
  right _ _ (height z).property.2

private theorem invol : Function.Involutive reflectSq := by
  intro z
  have hh : height (reflectSq z) = z.2 := by
    apply Subtype.ext
    change roof (enc (reflectSq z).1 (reflectSq z).2) - (height z : ℝ) = (z.2 : ℝ)
    rw [invariant]
    exact sub_sub_cancel _ _
  refine Prod.ext (Subtype.ext ?_) hh
  change dec (enc (reflectSq z).1 (reflectSq z).2) (height (reflectSq z)) = (z.1 : ℝ)
  rw [invariant, hh, left _ _ z.2.property.2]

private theorem contSq : Continuous reflectSq := by
  unfold reflectSq height dec roof enc
  fun_prop

private def square : I × I ≃ₜ I × I where
  toFun z := ((reflectSq z).1, σ (reflectSq z).2)
  invFun z := reflectSq (z.1, σ z.2)
  left_inv z := by simp [invol z]
  right_inv z := by simp [invol (_,_)]
  continuous_toFun := contSq.fst.prodMk (unitInterval.continuous_symm.comp contSq.snd)
  continuous_invFun := contSq.comp (continuous_fst.prodMk
    (unitInterval.continuous_symm.comp continuous_snd))

private theorem square_faces (z : I × I) :
    ((square z).2 = 0 ∨ (square z).1 = 0 ∨ (square z).1 = 1) ↔ z.2 = 0 := by
  change (σ (reflectSq z).2 = 0 ∨ (reflectSq z).1 = 0 ∨ (reflectSq z).1 = 1) ↔ _
  rw [unitInterval.symm_eq_zero, ← edge, invariant]
  change roof (enc z.1 z.2) = roof (enc z.1 z.2) - z.2 ↔ _
  rw [← Subtype.val_inj (a := z.2) (b := 0)]
  change _ ↔ (z.2 : ℝ) = 0
  constructor <;> intro h <;> linarith

variable {m : ℕ}

private def step (i : Fin m) (e : I × I ≃ₜ I × I) (z : Prism m) : Prism m :=
  (Function.update z.1 i (e (z.1 i, z.2)).1, (e (z.1 i, z.2)).2)

private theorem step_inv (i : Fin m) (e : I × I ≃ₜ I × I) :
    Function.LeftInverse (step i e.symm) (step i e) := by
  intro z
  simp [step]

private theorem contStep (i : Fin m) (e : I × I ≃ₜ I × I) : Continuous (step i e) := by
  have h : Continuous fun z : Prism m => e (z.1 i, z.2) := by fun_prop
  exact (continuous_fst.update i h.fst).prodMk h.snd

private def turn (i : Fin m) : Prism m ≃ₜ Prism m where
  toFun := step i square
  invFun := step i square.symm
  left_inv := step_inv i square
  right_inv := step_inv i square.symm
  continuous_toFun := contStep _ _
  continuous_invFun := contStep _ _

private def partialFaces (s : Finset (Fin m)) (z : Prism m) : Prop :=
  z.2 = 0 ∨ ∃ j ∈ s, z.1 j = 0 ∨ z.1 j = 1

private theorem addSide (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) (z : Prism m) :
    partialFaces (insert i s) (turn i z) ↔ partialFaces s z := by
  have kept (j : Fin m) (hj : j ∈ s) : (turn i z).1 j = z.1 j :=
    Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  have added : ((turn i z).2 = 0 ∨ (turn i z).1 i = 0 ∨ (turn i z).1 i = 1) ↔
      z.2 = 0 := by
    change ((square (z.1 i,z.2)).2 = 0 ∨
      Function.update z.1 i (square (z.1 i,z.2)).1 i = 0 ∨
      Function.update z.1 i (square (z.1 i,z.2)).1 i = 1) ↔ _
    rw [Function.update_self]
    exact square_faces (z.1 i,z.2)
  unfold partialFaces
  rw [Finset.exists_mem_insert, ← or_assoc, added]
  apply or_congr_right
  constructor <;> rintro ⟨j,hj,h⟩ <;> exact ⟨j,hj,by simpa only [kept j hj] using h⟩

private theorem build (s : Finset (Fin m)) :
    ∃ e : Prism m ≃ₜ Prism m, ∀ z, partialFaces s (e z) ↔ z.2 = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl _, fun z => by simp [partialFaces]⟩
  | @insert i s hi ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨e.trans (turn i), fun z => (addSide s i hi (e z)).trans (he z)⟩

theorem prismHomeomorph : Spec.prismHomeomorphType := by
  intro m
  obtain ⟨e, he⟩ := build (Finset.univ : Finset (Fin m))
  exact ⟨e, fun z => by simpa [faces, partialFaces] using he z⟩

private theorem onBottom (e : Prism m ≃ₜ Prism m)
    (he : ∀ z, e z ∈ faces m ↔ z.2 = 0) (z : faces m) :
    e ((e.symm z.val).1, 0) = z.val := by
  have h : (e.symm z.val).2 = 0 := (he _).mp (by simp)
  rw [← h, Prod.mk.eta, e.apply_symm_apply]

theorem prismRetraction : Spec.prismRetractionType := by
  intro m
  obtain ⟨e, he⟩ := prismHomeomorph m
  refine ⟨⟨fun z => ⟨e ((e.symm z).1, 0), (he _).mpr rfl⟩, ?_⟩,
    fun z => Subtype.ext (onBottom e he z)⟩
  exact (e.continuous.comp (e.symm.continuous.fst.prodMk continuous_const)).subtype_mk _

theorem relativeDiskLift : Spec.relativeDiskLiftType.{u,v} := by
  intro E B _ _ _ _ p hp m h g hg
  obtain ⟨e, he⟩ := prismHomeomorph m
  let a : C(Cube m, ↥(faces m)) :=
    ⟨fun x => ⟨e (x,0), (he _).mpr rfl⟩,
      (e.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let b : C(kProd (Cube m) I,B) :=
    ⟨fun z => h (e (forgetK z)),
      h.continuous.comp (e.continuous.comp HCGMaps.forgetContinuous)⟩
  obtain ⟨L, hL, hproj⟩ := hp m b (g.comp a) (fun x => hg (a x))
  refine ⟨⟨fun z => L (forgetK.symm (e.symm z)),
    L.continuous.comp ((HCGMaps.product (Cube m) I).comp e.symm.continuous)⟩, ?_, ?_⟩
  · intro z
    have ha : a (e.symm z.val).1 = z := Subtype.ext (onBottom e he z)
    have h0 : (e.symm z.val).2 = 0 := (he _).mp (by simp)
    change L (forgetK.symm (e.symm z.val)) = g z
    calc
      _ = L (forgetK.symm ((e.symm z.val).1, 0)) := by rw [← h0, Prod.mk.eta]
      _ = g (a (e.symm z.val).1) := hL _
      _ = g z := congrArg g ha
  · intro z
    have h' (w : Prism m) : p (L (forgetK.symm w)) = h (e w) := hproj w.1 w.2
    exact (h' (e.symm z)).trans (congrArg h (e.apply_symm_apply z))

end JointTopology.Homotopy.HPrism
