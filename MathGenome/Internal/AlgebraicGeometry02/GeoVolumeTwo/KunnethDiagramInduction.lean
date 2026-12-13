import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.KunnethDiagramInduction
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Order.Preorder.Finite

open CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace GeoVolumeTwo.KunnethDiagramInduction
noncomputable section

variable {D k : Type u} [CompleteLattice D] [Field k]

abbrev sk (L : D) (R : ModuleCat.{u} k) :=
  Specs.GeoVolumeTwo.KunnethDiagramInduction.sk L R

/-- Remove the type lift used for the pointwise module instances. -/
def skSections (L W : D) (R : ModuleCat.{u} k) :
    (sk L R).obj (op W) ≃ (L ≤ W → R) where
  toFun x h := x ⟨h⟩
  invFun x h := x h.down
  left_inv _ := rfl
  right_inv _ := rfl

lemma skSections_map (L : D) {W V : D} (R : ModuleCat.{u} k) (f : V ≤ W)
    (x : (sk L R).obj (op W)) (h : L ≤ V) :
    skSections L V R ((sk L R).map (homOfLE f).op x) h =
      skSections L W R x (h.trans f) := rfl

private def ev (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (L : D) : P ⟶ sk L (P.obj (op L)) where
  app W := ModuleCat.ofHom
    { toFun := fun x h => P.map (homOfLE h.down).op x
      map_add' := by intros; funext; simp
      map_smul' := by intros; funext; simp }
  naturality W V f := by
    ext x
    funext h
    change P.map (homOfLE h.down).op (P.map f x) = P.map (homOfLE (h.down.trans (leOfHom f.unop))).op x
    rw [← ModuleCat.comp_apply, ← P.map_comp]
    rfl

private lemma ev_iso (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (L : D) :
    IsIso ((ev P L).app (op L)) := by
  let g : (sk L (P.obj (op L))).obj (op L) ⟶ P.obj (op L) :=
    ModuleCat.ofHom { toFun := fun x => x ⟨le_rfl⟩
                      map_add' := by intros; rfl
                      map_smul' := by intros; rfl }
  refine ⟨g, ?_, ?_⟩
  · ext x
    change P.map (𝟙 (op L)) x = x
    rw [P.map_id]; rfl
  · ext x
    funext h
    change P.map (𝟙 (op L)) (x h) = x h
    rw [P.map_id]; rfl

private lemma vanish {A B I : Dᵒᵖ ⥤ ModuleCat.{u} k} (e : A ⟶ I) (m : I ⟶ B)
    (W : Dᵒᵖ) (h : IsIso ((e ≫ m).app W)) :
    IsZero ((kernel e).obj W) ∧ IsZero ((cokernel m).obj W) := by
  change IsIso (e.app W ≫ m.app W) at h
  have he : Mono (e.app W) := mono_of_mono (e.app W) (m.app W)
  have hm : Epi (m.app W) := epi_of_epi (e.app W) (m.app W)
  have a : (kernel.ι e).app W = 0 :=
    zero_of_comp_mono (e.app W) (NatTrans.congr_app (kernel.condition e) W)
  have b : (cokernel.π m).app W = 0 :=
    zero_of_epi_comp (m.app W) (NatTrans.congr_app (cokernel.condition m) W)
  constructor
  · apply (IsZero.iff_id_eq_zero _).2
    apply zero_of_comp_mono ((kernel.ι e).app W)
    rw [Category.id_comp, a]
  · apply (IsZero.iff_id_eq_zero _).2
    apply zero_of_epi_comp ((cokernel.π m).app W)
    rw [Category.comp_id, b]

/-- Induct on an upward closed subset of the finite test set supporting the diagram.
Removing a minimal member preserves upward closure. -/
theorem finiteSupportInduction :
  ∀ {D k : Type u} [CompleteLattice D] [Field k] (S : Finset D)
    (Q : (Dᵒᵖ ⥤ ModuleCat.{u} k) → Prop),
    (∀ P : Dᵒᵖ ⥤ ModuleCat.{u} k, (∀ W ∈ S, IsZero (P.obj (op W))) → Q P) →
    (∀ L ∈ S, ∀ R : ModuleCat.{u} k, Q (sk L R)) →
    (∀ T : ShortComplex (Dᵒᵖ ⥤ ModuleCat.{u} k), T.ShortExact →
      (Q T.X₁ → Q T.X₂ → Q T.X₃) ∧ (Q T.X₁ → Q T.X₃ → Q T.X₂) ∧
      (Q T.X₂ → Q T.X₃ → Q T.X₁)) →
    ∀ P, Q P := by
  classical
  intro D k _ _ S Q hz hs hex
  suffices aux : ∀ U : Finset D, U ⊆ S →
      (∀ {a b}, a ∈ U → b ∈ S → a ≤ b → b ∈ U) →
      ∀ P : Dᵒᵖ ⥤ ModuleCat.{u} k, (∀ W ∈ S, W ∉ U → IsZero (P.obj (op W))) → Q P from
    fun P => aux S (by exact fun _ h => h) (fun _ hb _ => hb) P (fun _ h hn => (hn h).elim)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro sub up P hp
    by_cases hU : U.Nonempty
    · obtain ⟨L, hL, hmin⟩ := Finset.exists_minimal hU
      have up' : ∀ {a b}, a ∈ U.erase L → b ∈ S → a ≤ b → b ∈ U.erase L := by
        intro a b ha hb hab
        obtain ⟨hne, haU⟩ := Finset.mem_erase.mp ha
        refine Finset.mem_erase.mpr ⟨?_, up haU hb hab⟩
        rintro rfl
        exact hne (le_antisymm hab (hmin haU hab))
      have step := ih _ (Finset.erase_ssubset hL) (Finset.Subset.trans (Finset.erase_subset _ _) sub) up'
      let f := ev P L
      let e := Abelian.factorThruImage f
      let m := Abelian.image.ι f
      have hv : ∀ W ∈ S, W ∉ U.erase L →
          IsZero ((kernel e).obj (op W)) ∧ IsZero ((cokernel m).obj (op W)) := by
        intro W hw hn
        apply vanish
        have fac : e ≫ m = f := Abelian.image.fac f
        rw [fac]
        by_cases eq : W = L
        · subst W
          exact ev_iso P L
        have out : W ∉ U := fun h => hn (Finset.mem_erase.mpr ⟨eq, h⟩)
        apply (hp W hw out).isIso
        apply ModuleCat.isZero_iff_subsingleton.mpr
        constructor
        intro x y
        funext h
        exact (out (up hL hw h.down)).elim
      have hk := step (kernel e) (fun W hw hn => (hv W hw hn).1)
      have hc := step (cokernel m) (fun W hw hn => (hv W hw hn).2)
      have se : (ShortComplex.kernelSequence e).ShortExact := by
        have : Epi e := by unfold e; infer_instance
        exact { exact := ShortComplex.kernelSequence_exact e, epi_g := this }
      have sm : (ShortComplex.cokernelSequence m).ShortExact := by
        have : Mono m := by unfold m; infer_instance
        exact { exact := ShortComplex.cokernelSequence_exact m, mono_f := this }
      exact (hex _ se).2.1 hk ((hex _ sm).2.2 (hs L (sub hL) _) hc)
    · exact hz P (fun W hw => hp W hw (fun h => hU ⟨W, h⟩))

end
end GeoVolumeTwo.KunnethDiagramInduction
