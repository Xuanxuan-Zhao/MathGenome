import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealRotation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealClutch

noncomputable section
namespace IndexGeometry.TOP05.RealRotation
open RealSpec RealGluingSpec RealGluing RealPencilSpec FamilyLoops
open BottSpec (disk)
open scoped TensorProduct ComplexConjugate OnePoint
set_option maxHeartbeats 800000

open Classical in
private def c (x : S) : ℂ :=
  if x ∈ disk false then conj (coord x) else (coord x)⁻¹

private def a (x : S) := 1 - coord x * c x
private def d (x : S) := c x * (1 + a x)

private lemma outer (x : S) (hx : x ∈ disk true) :
    a x = 0 ∧ d x = (coord x)⁻¹ := by
  have hn : coord x ≠ 0 := nonzero ∞ x (FamilyLoops.Clutch.diskDomain true x hx)
  have hc : c x = (coord x)⁻¹ := by
    unfold c
    split
    · rename_i h
      obtain ⟨w,rfl⟩ := onSeam x h hx
      change conj (w : ℂ) = (w : ℂ)⁻¹
      rw [← Circle.coe_inv_eq_conj]
      simp
    · rfl
  simp [d,a,hc,mul_inv_cancel₀ hn]

private lemma compat (x : S) :
    c (balancedSphere.action.act x) = conj (c x) := by
  have hi : balancedSphere.action.act x ∈ disk false ↔ x ∈ disk false := by
    constructor
    · intro h
      have k := ((diskAction false).act ⟨_,h⟩).property
      change balancedSphere.action.act (balancedSphere.action.act x) ∈ disk false at k
      rwa [balancedSphere.action.square x] at k
    · exact fun h => ((diskAction false).act ⟨x,h⟩).property
  have hw : coord (balancedSphere.action.act x) = conj (coord x) :=
    (weight_conj ∞ x).symm
  unfold c
  classical
  rw [hw]
  split <;> rename_i h
  · rw [ite_eq_left (hi.mp h)]
  · rw [ite_eq_right (mt hi.mpr h),map_inv₀]

/-- A determinant-one filling of diag(z,conj z) on the unit disk.
On the other disk the matrix is diagonal in the affine coordinates. -/
private def rot (x : S) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun v := (coord x * v.1 - a x * v.2, a x * v.1 + d x * v.2)
  invFun v := (d x * v.1 + a x * v.2, coord x * v.2 - a x * v.1)
  left_inv v := by ext <;> simp only [d,a] <;> ring
  right_inv v := by ext <;> simp only [d,a] <;> ring
  map_add' u v := by ext <;> simp <;> ring
  map_smul' k v := by ext <;> simp <;> ring

private def lineEq (D : Box H H) (x : S) : ℂ ≃ₗ[ℂ] D.bundle.F (x,x) :=
  (TensorProduct.lid ℂ ℂ).symm.trans (D.e x x)

private lemma line_put (D : Box H H) (i x : S) :
    lineEq D x (weight i x * weight i x) =
      D.e x x (H.put i x (1 : ℂ) ⊗ₜ[ℂ] H.put i x (1 : ℂ)) := by
  apply (D.e x x).injective.eq_iff.mpr
  apply (TensorProduct.lid ℂ ℂ).injective
  refine ((TensorProduct.lid ℂ ℂ).apply_symm_apply _).trans ?_
  change _ = (weight i x * 1) * (weight i x * 1)
  simp

private def matrix (D : Box H H) (x : S) :=
  (rot x).trans ((lineEq D x).prodCongr (LinearEquiv.refl ℂ ℂ))

private lemma equiv (D : Box H H) (x : S) (v : ℂ × ℂ) :
    matrix D (balancedSphere.action.act x) (conj v.1,conj v.2) =
      (D.bundle.lift (x,x) (matrix D x v).1,conj (matrix D x v).2) := by
  have hw : coord (balancedSphere.action.act x) = conj (coord x) :=
    (weight_conj ∞ x).symm
  have hl (u : ℂ) :
      D.bundle.lift (x,x) (lineEq D x u) =
      lineEq D (balancedSphere.action.act x) (conj u) := by
    refine (D.real x x (1 : ℂ) u).trans ?_
    exact congrArg (fun z : ℂ => D.e (balancedSphere.action.act x) (balancedSphere.action.act x)
      (z ⊗ₜ[ℂ] (conj u : ℂ))) (map_one (starRingEnd ℂ))
  apply Prod.ext
  · change lineEq D _ _ = D.bundle.lift (x,x) (lineEq D x (coord x * v.1 - a x * v.2))
    rw [hl]
    congr 1
    simp [a,compat,hw]
  · change a _ * conj v.1 + d _ * conj v.2 = conj (a x * v.1 + d x * v.2)
    simp [d,a,compat,hw]

private lemma patch {Y : Type} [TopologicalSpace Y] {s : Set S} {f : S → Y}
    (h : ∀ i, ContinuousOn f (s ∩ disk i)) : ContinuousOn f s := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (byDisks (fun p : s => p.val) continuous_subtype_val _).mpr
  intro i
  exact (h i).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
    (fun p => ⟨p.val.property,p.property⟩)

private lemma columns (i : S) (v : ℂ × ℂ) (k : Bool) :
    ∃ j : S, disk k ⊆ domain j ∧
      ∃ f g : S → ℂ, ContinuousOn f (domain i ∩ disk k) ∧
        ContinuousOn g (domain i ∩ disk k) ∧
        ∀ x ∈ disk k, rot x (weight i x * v.1, weight i x * v.2) =
          (f x * (weight j x * weight j x), g x) := by
  cases k
  · let j : S := ↑(0 : ℂ)
    have hj : disk false ⊆ domain j := fun _ h => h.1
    have hw : ContinuousOn (weight i) (domain i ∩ disk false) := by
      apply ((RealSpec.transition i j).mono (fun x h => ⟨h.1,hj h.2⟩)).congr
      intro x _
      change weight i x = (1 : ℂ)⁻¹ * weight i x
      simp
    have hz : ContinuousOn coord (domain i ∩ disk false) := by
      intro x hx
      apply ContinuousAt.continuousWithinAt
      cases x using OnePoint.rec with
      | infty => exact (hx.2.1 rfl).elim
      | coe z => exact OnePoint.continuousAt_coe.mpr continuousAt_id
    have hc : ContinuousOn c (domain i ∩ disk false) := by
      apply hz.star.congr
      intro x hx
      exact ite_eq_left hx.2
    have ha := (continuousOn_const (c := (1 : ℂ))).sub (hz.mul hc)
    have hd := hc.mul ((continuousOn_const (c := (1 : ℂ))).add ha)
    have h₁ := hw.mul (continuousOn_const (c := v.1))
    have h₂ := hw.mul (continuousOn_const (c := v.2))
    refine ⟨j,hj,_,_,(hz.mul h₁).sub (ha.mul h₂),(ha.mul h₁).add (hd.mul h₂),?_⟩
    intro x _
    apply Prod.ext
    · have hjx : weight j x = 1 := rfl
      simp only [hjx,mul_one]
      rfl
    · rfl
  · have hj : disk true ⊆ domain ∞ := fun x h => FamilyLoops.Clutch.diskDomain true x h
    have h := (RealSpec.transition i ∞).mono
      (show domain i ∩ disk true ⊆ domain i ∩ domain ∞ from fun _ h => ⟨h.1,hj h.2⟩)
    refine ⟨∞,hj,_,_,h.mul (continuousOn_const (c := v.1)),
      h.mul (continuousOn_const (c := v.2)),?_⟩
    intro x hx
    have hn : coord x ≠ 0 := nonzero ∞ x (hj hx)
    obtain ⟨ha,hd⟩ := outer x hx
    change (coord x * (weight i x * v.1) - a x * (weight i x * v.2),
        a x * (weight i x * v.1) + d x * (weight i x * v.2)) =
      ((coord x)⁻¹ * weight i x * v.1 * (coord x * coord x),
        (coord x)⁻¹ * weight i x * v.2)
    rw [ha,hd]
    ext <;> field_simp <;> ring

private abbrev source := directSum H H
private abbrev target (D : Box H H) := directSum (pull D.bundle diag) (one _)

private def comparison (D : Box H H) : Morph source (target D) where
  m x := (matrix D x).toLinearMap
  real x v := equiv D x v
  cont i l v := by
    apply patch
    intro k
    obtain ⟨j,hj,f,g,hf,hg,he⟩ := columns i v k
    let s := (source.U i ∩ (target D).U l) ∩ disk k
    have hs : s ⊆ domain i ∩ disk k := fun _ h => ⟨h.1.1.1,h.2⟩
    have hD := (D.cont j j (l,l) (1 : ℂ) (1 : ℂ)).comp
      (show ContinuousOn (fun x : S => (x,x)) s from
        (continuous_id.prodMk continuous_id).continuousOn)
      (fun x h => ⟨⟨hj h.2,hj h.2⟩,h.1.2.1⟩)
    apply (((hf.mono hs).smul hD).prodMk (hg.mono hs)).congr
    intro x hx
    change ℂ × ℂ at v
    let w := rot x (weight i x * v.1, weight i x * v.2)
    change (D.bundle.get (l,l) (x,x) (lineEq D x w.1),w.2) = _
    have hw : w = _ := he x hx.2
    rw [hw]
    apply Prod.ext
    · let L := D.bundle.get (l,l) (x,x)
      refine (congrArg L (map_smul (lineEq D x) (f x) (weight j x * weight j x))).trans ?_
      refine (map_smul L (f x) (lineEq D x (weight j x * weight j x))).trans ?_
      exact congrArg (fun u => f x • L u) (line_put D j x)
    · rfl

theorem square : RealPencilSpec.squareType := by
  refine ⟨⟨Products.box H H⟩,?_⟩
  intro D
  have h := of_iso (isoOfBijective (comparison D) (fun x => (matrix D x).bijective))
  change ofBundle _ (directSum H H) =
    ofBundle _ (directSum (pull D.bundle diag) (one _)) at h
  rw [of_sum,of_sum] at h
  change ofBundle _ (pull D.bundle diag) - ofBundle _ H -
    (ofBundle _ H - ofBundle _ (one _)) = 0
  rw [eq_sub_iff_add_eq.mpr h.symm]
  abel

end IndexGeometry.TOP05.RealRotation
