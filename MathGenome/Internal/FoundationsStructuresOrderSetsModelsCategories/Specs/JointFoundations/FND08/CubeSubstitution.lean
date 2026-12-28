import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cubes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SpaceOperads
import Mathlib.Tactic.Ring

noncomputable section
namespace Specs.JointFoundations.FND08
open _root_.JointFoundations.FND08
universe w
variable {n : ℕ} {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]

def cubeUnit (n : ℕ) : LittleCubes n PUnit.{w+1} :=
  ⟨fun _ _ => (0, 1), fun _ _ => ⟨le_rfl, zero_lt_one, le_rfl⟩,
    fun i k h => (h (Subsingleton.elim i k)).elim⟩

def intervalComp (p q : ℝ × ℝ) : ℝ × ℝ := (affineCoord p q.1, affineCoord p q.2)

private theorem nested {p q : ℝ × ℝ} (hp : p.1 < p.2)
    (hq : 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1) :
    p.1 ≤ (intervalComp p q).1 ∧ (intervalComp p q).1 < (intervalComp p q).2 ∧
    (intervalComp p q).2 ≤ p.2 := by
  have hd := sub_pos.mpr hp
  exact ⟨le_add_of_nonneg_right (mul_nonneg hd.le hq.1),
    add_lt_add_right (mul_lt_mul_of_pos_left hq.2.1 hd) _,
    by
      have h := mul_le_mul_of_nonneg_left hq.2.2 hd.le
      dsimp [intervalComp, affineCoord]
      linarith⟩

private theorem pullInterior {p q : Fin n → ℝ × ℝ} {x : Fin n → ℝ}
    (hp : ∀ k, (p k).1 < (p k).2)
    (hx : x ∈ boxInterior (fun k => intervalComp (p k) (q k))) :
    (fun k => (x k - (p k).1) / ((p k).2 - (p k).1)) ∈ boxInterior q := by
  intro k
  have hd := sub_pos.mpr (hp k)
  obtain ⟨h₁, h₂⟩ := hx k
  dsimp [intervalComp, affineCoord] at h₁ h₂
  exact ⟨(lt_div_iff₀ hd).2 (by linarith), (div_lt_iff₀ hd).2 (by linarith)⟩

def cubeSubst (g : LittleCubes n J) (f : ∀ j, LittleCubes n (I j)) :
    LittleCubes n (Sigma I) := by
  let b := fun (p : Sigma I) k => intervalComp (g.val p.1 k) ((f p.1).val p.2 k)
  have nest (p : Sigma I) (k : Fin n) :
      (g.val p.1 k).1 ≤ (b p k).1 ∧ (b p k).1 < (b p k).2 ∧
      (b p k).2 ≤ (g.val p.1 k).2 :=
    nested (g.property.1 p.1 k).2.1 ((f p.1).property.1 p.2 k)
  have inside (p : Sigma I) (x) (hx : x ∈ boxInterior (b p)) :
      x ∈ boxInterior (g.val p.1) := fun k =>
    ⟨lt_of_le_of_lt (nest p k).1 (hx k).1, lt_of_lt_of_le (hx k).2 (nest p k).2.2⟩
  refine ⟨b, fun p k => ⟨(g.property.1 p.1 k).1.trans (nest p k).1,
    (nest p k).2.1, (nest p k).2.2.trans (g.property.1 p.1 k).2.2⟩, ?_⟩
  rintro ⟨j,i⟩ ⟨l,a⟩ h x hx hy
  by_cases e : j = l
  · subst l
    have hp := fun k => (g.property.1 j k).2.1
    exact (f j).property.2 i a (fun eq => h (congrArg (Sigma.mk j) eq)) _
      (pullInterior hp hx) (pullInterior hp hy)
  · exact g.property.2 j l e x (inside ⟨j,i⟩ x hx) (inside ⟨l,a⟩ x hy)

theorem affineCoord_comp (p q : ℝ × ℝ) (t : ℝ) :
    affineCoord (intervalComp p q) t = affineCoord p (affineCoord q t) := by
  dsimp [affineCoord, intervalComp]
  ring

private theorem intervalComp_assoc (p q r : ℝ × ℝ) :
    intervalComp (intervalComp p q) r = intervalComp p (intervalComp q r) :=
  Prod.ext (affineCoord_comp p q r.1) (affineCoord_comp p q r.2)

private theorem continuousCubeSubst :
    Continuous (fun p : LittleCubes n J × (∀ j, LittleCubes n (I j)) =>
      cubeSubst p.1 p.2) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun a => continuous_pi fun k => ?_
  let X := LittleCubes n J × (∀ j, LittleCubes n (I j))
  have g : Continuous (fun p : X => p.1.val a.1 k) :=
    (continuous_apply k).comp ((continuous_apply a.1).comp
      (continuous_subtype_val.comp continuous_fst))
  have f : Continuous (fun p : X => (p.2 a.1).val a.2 k) :=
    (continuous_apply k).comp ((continuous_apply a.2).comp
      (continuous_subtype_val.comp ((continuous_apply a.1).comp continuous_snd)))
  exact (g.fst.add ((g.snd.sub g.fst).mul f.fst)).prodMk
    (g.fst.add ((g.snd.sub g.fst).mul f.snd))

/-- FND08-D04-05. No nonemptiness of the label sets or blocks is needed.
The formulas also work in dimension zero. -/
abbrev littleCubesOperad (n : ℕ) : TopologicalOperad.{0,w,w} where
  Color := Unit
  Op {A} _ _ _ := LittleCubes n A
  reindex e _ _ b := cubeReindex e b
  unit _ := cubeUnit n
  subst g f := cubeSubst g f
  reindex_refl := by intros; rfl
  reindex_trans := by intros; rfl
  reindex_subst := by intros; rfl
  unit_subst := by
    intros A _ x z f
    apply Subtype.ext
    funext a k
    change intervalComp (0,1) (f.val a.2 k) = f.val a.2 k
    simp [intervalComp, affineCoord]
  subst_unit := by
    intros A _ y z g
    apply Subtype.ext
    funext a k
    change intervalComp (g.val a.1 k) (0,1) = g.val a.1 k
    simp [intervalComp, affineCoord]
  subst_assoc := by
    intros A _ B _ K _ z y x a g f h
    apply Subtype.ext
    funext p k
    exact intervalComp_assoc (g.val p.1.1 k) ((f p.1.1).val p.1.2 k)
      ((h p.1.1 p.1.2).val p.2 k)
  topology := inferInstance
  continuous_reindex := by
    intros A B _ _ e x z
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (e j)).comp continuous_subtype_val
  continuous_subst := by intros; exact continuousCubeSubst

def littleCubesOperadType := ℕ → TopologicalOperad.{0,w,w}

def cubeMapSubstType : Prop :=
  ∀ {n : ℕ} {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    (g : LittleCubes n J) (f : ∀ j, LittleCubes n (I j)) (j : J) (i : I j),
    cubeMap (cubeSubst g f) ⟨j,i⟩ = cubeMap g j ∘ cubeMap (f j) i

def cubeMapUnitType : Prop :=
  ∀ (n : ℕ) (a : PUnit.{w+1}), cubeMap (cubeUnit n) a = id

end Specs.JointFoundations.FND08
