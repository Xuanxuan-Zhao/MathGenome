import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldModels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Models
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Ordinary manifold models and the comparison of Euclidean and half-space charts. -/

namespace Geo06.ManifoldModels

open SmoothManifolds
open Function Set Topology

universe u

abbrev Euclidean := @ModelData.Euclidean
abbrev halfSpaceSet := @ModelData.halfSpaceSet
abbrev HalfSpace := @ModelData.HalfSpace
abbrev halfSpaceFace := @ModelData.halfSpaceFace
abbrev modelSet := @ModelData.modelSet
abbrev ModelSpace := @ModelData.ModelSpace
abbrev ModelChart := @ModelData.ModelChart
abbrev TopologicalManifold := @ModelData.TopologicalManifold
abbrev HasLocalContDiffExtensionAt := @ModelData.HasLocalContDiffExtensionAt
abbrev ModelMapContDiffOn := @ModelData.ModelMapContDiffOn

/-- A chart equipped with the kind of its coordinate model. -/
abbrev MixedModelChart (n : ℕ) (M : Type u) [TopologicalSpace M] :=
  Σ kind : ModelKind, ModelChart n kind M

theorem nonempty_topologicalManifold_iff (n : ℕ) (kind : ModelKind) (M : Type u)
    [TopologicalSpace M] :
    Nonempty (TopologicalManifold n kind M) ↔
      T2Space M ∧ SecondCountableTopology M ∧
        ∃ atlas : Set (ModelChart n kind M), ∀ p : M, ∃ c ∈ atlas, p ∈ c.source :=
  SmoothManifolds.nonempty_topologicalManifold_iff n kind M

abbrev emptyManifold := SmoothManifolds.emptyManifold

/-- In either convention the zero-dimensional model is homeomorphic to a point. -/
theorem modelSpace_zero (kind : ModelKind) : Nonempty (ModelSpace 0 kind ≃ₜ PUnit.{1}) := by
  have h : modelSet 0 kind = univ := by cases kind <;> rfl
  let zero : ModelSpace 0 kind := ⟨0, by
    change (0 : Euclidean 0) ∈ modelSet 0 kind
    rw [h]
    exact mem_univ _⟩
  exact ⟨{
    toFun := fun _ => PUnit.unit
    invFun := fun _ => zero
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩

/-- The Euclidean model's inclusion into the ambient coordinate space. -/
def euclideanModelHomeomorph (n : ℕ) : ModelSpace n .euclidean ≃ₜ Euclidean n :=
  Homeomorph.Set.univ (Euclidean n)

private theorem contDiffOn_updateLast {n : ℕ} {r : ℕ∞} {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : ContDiffOn ℝ r φ s) :
    ContDiffOn ℝ r (fun x : Euclidean (n + 1) =>
        update x (Fin.last n) (φ (x (Fin.last n))))
      ((fun x : Euclidean (n + 1) => x (Fin.last n)) ⁻¹' s) := by
  rw [contDiffOn_pi]
  intro i
  by_cases hi : i = Fin.last n
  · subst i
    simp only [update_self]
    exact hφ.comp
      (contDiffOn_apply ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.last n) _) (fun _ hx => hx)
  · simpa only [update_of_ne hi] using contDiffOn_apply ℝ (fun _ : Fin (n + 1) => ℝ) i
      ((fun x : Euclidean (n + 1) => x (Fin.last n)) ⁻¹' s)

/-- Exponentiating the last coordinate maps the full Euclidean model to the open
positive half-space, where taking its logarithm gives the inverse. -/
theorem exists_euclideanHalfSpaceChart_succ (n : ℕ) :
    ∃ e : OpenPartialHomeomorph (ModelSpace (n + 1) .euclidean) (ModelSpace (n + 1) .halfSpace),
      e.source = univ ∧ e.target = {y | 0 < y.val (Fin.last n)} ∧
      (∀ x, (e x).val = update x.val (Fin.last n) (Real.exp (x.val (Fin.last n)))) ∧
      (∀ y ∈ e.target,
        (e.symm y).val = update y.val (Fin.last n) (Real.log (y.val (Fin.last n)))) ∧
      ∀ r : ℕ∞,
        ModelMapContDiffOn r e.source (fun x => e x.val) ∧
        ModelMapContDiffOn r e.target (fun y => e.symm y.val) := by
  let F : Euclidean (n + 1) → Euclidean (n + 1) :=
    fun x => update x (Fin.last n) (Real.exp (x (Fin.last n)))
  let G : Euclidean (n + 1) → Euclidean (n + 1) :=
    fun x => update x (Fin.last n) (Real.log (x (Fin.last n)))
  let U : Set (Euclidean (n + 1)) := {x | 0 < x (Fin.last n)}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply (Fin.last n))
  have hF (r : ℕ∞) : ContDiffOn ℝ r F univ := by
    simpa only [preimage_univ] using
      contDiffOn_updateLast (n := n) (Real.contDiff_exp (n := r).contDiffOn (s := univ))
  have hG (r : ℕ∞) : ContDiffOn ℝ r G U :=
    contDiffOn_updateLast (Real.contDiffOn_log.mono (fun _ hx => ne_of_gt hx))
  have hpos (x : Euclidean (n + 1)) : F x ∈ U := by
    change 0 < (F x) (Fin.last n)
    simpa only [F, update_self] using Real.exp_pos (x (Fin.last n))
  let f (x : ModelSpace (n + 1) .euclidean) : ModelSpace (n + 1) .halfSpace :=
    ⟨F x.val, by
      change 0 ≤ (F x.val) (Fin.last n)
      exact le_of_lt (hpos x.val)⟩
  let g (y : ModelSpace (n + 1) .halfSpace) : ModelSpace (n + 1) .euclidean :=
    ⟨G y.val, mem_univ _⟩
  let e : OpenPartialHomeomorph (ModelSpace (n + 1) .euclidean) (ModelSpace (n + 1) .halfSpace) := {
    toFun := f
    invFun := g
    source := univ
    target := Subtype.val ⁻¹' U
    map_source' := fun x _ => hpos x.val
    map_target' := fun _ _ => mem_univ _
    left_inv' := by
      intro x _
      apply Subtype.ext
      change G (F x.val) = x.val
      simp only [F, G, update_self, Real.log_exp, update_idem, update_eq_self]
    right_inv' := by
      intro y hy
      have hy' : 0 < y.val (Fin.last n) := hy
      apply Subtype.ext
      change F (G y.val) = y.val
      simp only [F, G, update_self, Real.exp_log hy', update_idem, update_eq_self]
    open_source := isOpen_univ
    open_target := hU.preimage continuous_subtype_val
    continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.mpr <|
      (hF 0).continuousOn.comp continuous_subtype_val.continuousOn (fun _ _ => mem_univ _)
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.mpr <|
      (hG 0).continuousOn.comp continuous_subtype_val.continuousOn (fun _ hy => hy) }
  refine ⟨e, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun r => ⟨?_, ?_⟩⟩
  · intro x
    exact ⟨univ, isOpen_univ, mem_univ _, F, hF r, fun _ _ => rfl⟩
  · intro y
    exact ⟨U, hU, y.property, G, hG r, fun _ _ => rfl⟩

/-- The full Euclidean model and the interior of the half-space model are
equivalent by coordinate maps of every allowed regularity. -/
theorem exists_euclideanHalfSpaceChart (n : ℕ) :
    ∃ e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace),
      e.source = univ ∧ e.target = Subtype.val ⁻¹' interior (halfSpaceSet n) ∧
      ∀ r : ℕ∞,
        ModelMapContDiffOn r e.source (fun x => e x.val) ∧
        ModelMapContDiffOn r e.target (fun y => e.symm y.val) := by
  cases n with
  | zero =>
    let e : OpenPartialHomeomorph (ModelSpace 0 .euclidean) (ModelSpace 0 .halfSpace) :=
      OpenPartialHomeomorph.refl (ModelSpace 0 .euclidean)
    refine ⟨e, rfl, ?_, fun r => ⟨?_, ?_⟩⟩
    · change univ = Subtype.val ⁻¹' interior (univ : Set (Euclidean 0))
      rw [interior_univ, preimage_univ]
    · intro x
      exact ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, fun _ _ => rfl⟩
    · intro y
      exact ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, fun _ _ => rfl⟩
  | succ n =>
    obtain ⟨e, hs, ht, _, _, hdiff⟩ := exists_euclideanHalfSpaceChart_succ n
    refine ⟨e, hs, ?_, hdiff⟩
    rw [ht]
    change {y | 0 < y.val (Fin.last n)} =
      Subtype.val ⁻¹' interior ((fun x : Euclidean (n + 1) => x (Fin.last n)) ⁻¹' Ici 0)
    rw [← (isOpenMap_eval (Fin.last n)).preimage_interior_eq_interior_preimage
      (continuous_apply (Fin.last n)), interior_Ici]
    rfl

/-- The original chart is recovered by the inverse coordinate map at every point
of its source. -/
theorem postcompose_euclideanChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    (c : ModelChart n .euclidean M)
    (e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace))
    (he : e.source = univ) :
    (c.trans e).source = c.source ∧ (c.trans e).target = e '' c.target ∧
      ∀ p ∈ c.source, e.symm ((c.trans e) p) = c p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, he, preimage_univ, inter_univ]
  · rw [OpenPartialHomeomorph.trans_target'', he, univ_inter]
  · intro p _
    change e.symm (e (c p)) = c p
    exact e.left_inv (by rw [he]; exact mem_univ (c p))

/-- A mixed chart cover and a uniform half-space chart cover define the same
class of topological manifolds on the given topology. -/
theorem nonempty_topologicalManifold_iff_mixed (n : ℕ) (M : Type u) [TopologicalSpace M] :
    Nonempty (TopologicalManifold n .halfSpace M) ↔
      T2Space M ∧ SecondCountableTopology M ∧
        ∃ atlas : Set (MixedModelChart n M), ∀ p : M, ∃ c ∈ atlas, p ∈ c.2.source := by
  constructor
  · rintro ⟨A⟩
    let f (c : ModelChart n .halfSpace M) : MixedModelChart n M := ⟨.halfSpace, c⟩
    refine ⟨A.hausdorff, A.secondCountable, f '' A.atlas, fun p => ?_⟩
    obtain ⟨c, hc, hp⟩ := A.covers p
    exact ⟨f c, mem_image_of_mem f hc, hp⟩
  · rintro ⟨hT, hC, atlas, hcover⟩
    obtain ⟨e, he, _⟩ := exists_euclideanHalfSpaceChart n
    let f : MixedModelChart n M → ModelChart n .halfSpace M
      | ⟨.halfSpace, c⟩ => c
      | ⟨.euclidean, c⟩ => c.trans e
    have hsource (c : MixedModelChart n M) : (f c).source = c.2.source := by
      rcases c with ⟨kind, c⟩
      cases kind with
      | halfSpace => rfl
      | euclidean => exact (postcompose_euclideanChart c e he).1
    refine ⟨⟨hT, hC, f '' atlas, fun p => ?_⟩⟩
    obtain ⟨c, hc, hp⟩ := hcover p
    exact ⟨f c, mem_image_of_mem f hc, (hsource c).symm ▸ hp⟩

end Geo06.ManifoldModels
