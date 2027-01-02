import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CartesianDiagramFibers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Connectivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesMayGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesMayStrata
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesMayCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesLoopModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesStableInvariance

/-!
# The stable double-loop approximation

The inclusion of the constant map splits off the zeroth power. Its cone has
the stable type of the based mapping space. We compare the full configuration
quotient to that mapping space by the following steps.

* Pass from centers to squares, and from squares to rectangles.
* Apply the filtered quasifibration criterion to the two cone-labelled
  projections of May, The Geometry of Iterated Loop Spaces, §§6–7.
* Sweep the total spaces to obtain pointed contractions. Compare the two
  successive strict fibers to path spaces and then to the kified mapping space.
* Use basepoint neighborhood deformations to stabilize the weak equivalence.

The auxiliary explicit scan gives a separate reduction via stable stems.
The theorem `result` uses the comparison constructed from the contractions.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs Topology
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.JamesApproximation
open TriangleSpec JamesSplittingSpec JamesApproximationSpec IndexGeometry.TOP05.Sequential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev loops (r : ℕ) := Spaces.mappingSpace (Spaces.sphere 2) (Spaces.sphere (r+1+1))

/-- The empty configuration goes to the constant loop, distinct from the added point. -/
def includeZero (r : ℕ) : BasedMap (power 0 r) (loopsPlus (r+1)) := by
  let f : Raw 0 (Spaces.sphere r) → loopsPlus (r+1) :=
    Sum.elim (fun _ => Sum.inl (loops r).point) (fun _ => Sum.inr PUnit.unit)
  have hf : Continuous f := continuous_const.sumElim continuous_const
  have h : ∀ x y, Identify 0 (Spaces.sphere r) x y → f x = f y := by
    intro x y e
    cases e with
    | perm => rfl
    | collapse _ _ i => exact Fin.elim0 i
  exact ⟨⟨Quot.lift f h, continuous_quot_lift _ hf⟩, rfl⟩

def augmentation (r : ℕ) : BasedMap (loopsPlus (r+1)) (power 0 r) := by
  let z : Tuple r 0 := ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,Fin.elim0⟩
  let x : power 0 r := Quot.mk (Identify 0 (Spaces.sphere r)) (.inl z)
  exact ⟨⟨Sum.elim (fun _ => x) (fun _ => (power 0 r).point),
    continuous_const.sumElim continuous_const⟩,rfl⟩

lemma retract_zero (r : ℕ) (x : power 0 r) : augmentation r (includeZero r x) = x := by
  induction x using Quot.ind with
  | mk x =>
    rcases x with ⟨t,y⟩|u
    · have ht : t = ⟨Fin.elim0,fun i => Fin.elim0 i⟩ := Subtype.ext (funext fun i => Fin.elim0 i)
      have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [ht,hy]
      rfl
    · rfl

-- Connectedness of the labels and of every presentation.
lemma labelsConnected {r : ℕ} (hr : 1 ≤ r) : PathConnectedSpace (Spaces.sphere r) := by
  change PathConnectedSpace (P202.Cellular.Sphere (r+1))
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < r+1 by omega)

lemma support_empty (r : ℕ) : support (JamesApproximationSpec.empty r) = ∅ := by
  ext t
  exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun h => h.elim⟩

lemma configConnected {r : ℕ} (hr : 1 ≤ r) {C : BasedSpace.{0}} (q : (Σ n, Tuple r n) → C)
    (hq : IsQuotientMap q) (he : q (JamesApproximationSpec.empty r) = C.point)
    (hf : ∀ u v, q u = q v ↔ support u = support v) : PathConnectedSpace C := by
  let := labelsConnected hr
  have reach (c : C) : Joined c C.point := by
    obtain ⟨⟨n,z,x⟩,rfl⟩ := hq.surjective c
    let f := fun y : Fin n → Spaces.sphere r => q ⟨n,z,y⟩
    have hc : Continuous f := hq.continuous.comp (continuous_sigmaMk.comp
      (continuous_const.prodMk continuous_id))
    have eq : f (fun _ => (Spaces.sphere r).point) = C.point := by
      rw [← he]
      apply (hf _ _).mpr
      rw [support_empty]
      ext t
      simp [support]
    have path := (PathConnectedSpace.joined x (fun _ => (Spaces.sphere r).point)).map hc
    rw [eq] at path
    exact path
  exact ⟨⟨C.point⟩,fun x y => (reach x).trans (reach y).symm⟩
section
variable [a : Preadditive CatSp]

/-- A split triangle gives a coproduct in the localized category. -/
lemma cofiber_split {X Y : Spc} (f : X ⟶ Y)
    (b : L.obj Y ⟶ L.obj X) (hb : L.map f ≫ b = 𝟙 _) :
    let i := L.map (convenientCofiberInclusion f)
    ∃ s, s ≫ i = 𝟙 _ ∧ s ≫ b = 0 ∧ b ≫ L.map f + i ≫ s = 𝟙 _ := by
  let i := L.map (convenientCofiberInclusion f)
  let d := L.map (convenientBoundary f)
  obtain ⟨h,k,l⟩ := Triangles.exactness a f
  obtain ⟨T,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{0}
  have hd : d = 0 := by
    have hz : d ≫ L.map (convenientSuspendedMap f) = 0 :=
      ((l _).1 _).mpr ⟨𝟙 _,Category.comp_id _⟩
    apply (cancel_mono (α.hom.app X)).mp
    have e := congrArg (fun g => d ≫ g) (α.hom.naturality f)
    change d ≫ L.map (convenientSuspendedMap f) ≫ α.hom.app Y =
      d ≫ α.hom.app X ≫ T.functor.map (L.map f) at e
    rw [← Category.assoc,hz,zero_comp,← Category.assoc] at e
    have E := congrArg (fun g => g ≫ T.functor.map b) e.symm
    erw [Category.assoc,← T.functor.map_comp,hb,T.functor.map_id,
      Category.comp_id,zero_comp] at E
    erw [E,zero_comp]
  have cancel {Z : CatSp} (u : L.obj (convenientMappingCofiber f) ⟶ Z)
      (hu : i ≫ u = 0) : u = 0 := by
    obtain ⟨v,hv⟩ := ((k Z).1 u).mp hu
    change d ≫ v = u at hv
    rw [hd,zero_comp] at hv
    exact hv.symm
  have hf : L.map f ≫ i = 0 := ((h _).1 i).mpr ⟨𝟙 _,Category.comp_id _⟩
  obtain ⟨s,hs⟩ := ((h _).1 (𝟙 _ - b ≫ L.map f)).mp (by
    change L.map f ≫ (𝟙 _ - b ≫ L.map f) = 0
    rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,hb,Category.id_comp,sub_self])
  change i ≫ s = 𝟙 _ - b ≫ L.map f at hs
  refine ⟨s,sub_eq_zero.mp (cancel _ ?_),cancel _ ?_,?_⟩
  · rw [Preadditive.comp_sub,← Category.assoc,hs,Preadditive.sub_comp,Category.assoc,
      hf,comp_zero,sub_zero,Category.id_comp,Category.comp_id,sub_self]
  · rw [← Category.assoc,hs,Preadditive.sub_comp,Category.assoc,hb,
      Category.id_comp,Category.comp_id,sub_self]
  · rw [hs,add_sub_cancel]

lemma splitWith {X Y : Spc} {Z : CatSp} (f : X ⟶ Y)
    (b : L.obj Y ⟶ L.obj X) (hb : L.map f ≫ b = 𝟙 _)
    (e : Z ≅ L.obj (convenientMappingCofiber f)) :
    ∃ j : Z ⟶ L.obj Y, Nonempty (IsColimit (BinaryCofan.mk (L.map f) j)) := by
  obtain ⟨s,hs,hsb,he⟩ := cofiber_split f b hb
  let i := L.map (convenientCofiberInclusion f)
  have hf : L.map f ≫ i = 0 := (((Triangles.exactness a f).1 _).1 i).mpr ⟨𝟙 _,Category.comp_id _⟩
  change s ≫ i = 𝟙 _ at hs
  change b ≫ L.map f + i ≫ s = 𝟙 _ at he
  refine ⟨e.hom ≫ s,⟨BinaryCofan.IsColimit.mk _
    (fun u v => b ≫ u + i ≫ e.inv ≫ v) ?_ ?_ ?_⟩⟩
  · intro T u v
    change L.map f ≫ _ = u
    rw [Preadditive.comp_add,← Category.assoc,hb,Category.id_comp,← Category.assoc,hf,zero_comp,add_zero]
  · intro T u v
    change (e.hom ≫ s) ≫ _ = v
    rw [Category.assoc,Preadditive.comp_add,← Category.assoc,hsb,zero_comp,zero_add,
      ← Category.assoc s,hs,Category.id_comp,e.hom_inv_id_assoc]
  · intro T u v m h k
    change L.map f ≫ m = u at h
    change (e.hom ≫ s) ≫ m = v at k
    rw [← h,← k,Category.assoc e.hom,e.inv_hom_id_assoc,← Category.assoc,
      ← Category.assoc i,← Preadditive.add_comp,he,Category.id_comp]

theorem disjointSummand (r : ℕ) (hl : IsCGWH (loopsPlus (r+1))) (hp : IsCGWH (power 0 r)) :
    ∃ h : IsCGWH (mappingCone (includeZero r)),
    ∀ (Z : CatSp), (Z ≅ specObj (mappingCone (includeZero r)) h) →
    ∃ (i : specObj (power 0 r) hp ⟶ specObj (loopsPlus (r+1)) hl)
      (j : Z ⟶ specObj (loopsPlus (r+1)) hl),
      Nonempty (IsColimit (BinaryCofan.mk i j)) := by
  let X : Spaces.Objects := ⟨power 0 r,hp⟩
  let Y : Spaces.Objects := ⟨loopsPlus (r+1),hl⟩
  let f := freeMap (X := X) (Y := Y) (includeZero r)
  let g := freeMap (X := Y) (Y := X) (augmentation r)
  have hfg : f ≫ g = 𝟙 _ :=
    ObjectProperty.hom_ext _ (Triangles.free_ext (X := X.val) (retract_zero r))
  obtain ⟨h,_,_,_,c,_⟩ := Triangles.freeCofiber (X := X) (Y := Y) (includeZero r)
  refine ⟨h,fun Z e => ⟨L.map f,?_⟩⟩
  exact splitWith f (L.map g) (by rw [← L.map_comp,hfg,L.map_id]) (e ≪≫ L.mapIso c)


end

namespace Squares
variable {r n : ℕ}

/-- The plane carries the maximum metric. These open squares have disjoint interiors. -/
def Fits (u : Tuple r n) (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ i j, i ≠ j → w i + w j ≤ dist (u.1.val i) (u.1.val j)

abbrev Ordered (r n : ℕ) := {p : Tuple r n × (Fin n → ℝ) // Fits p.1 p.2}

abbrev Pairs (n : ℕ) := Option {ij : Fin n × Fin n // ij.1 ≠ ij.2}

def clearance (u : Tuple r n) : Pairs n → ℝ
  | none => 1
  | some p => dist (u.1.val p.val.1) (u.1.val p.val.2) / 2

def width (u : Tuple r n) := Finset.univ.inf' Finset.univ_nonempty (clearance u)

lemma width_cont : Continuous (width (r := r) (n := n)) := by
  have h (i : Pairs n) : Continuous (fun u : Tuple r n => clearance u i) := by
    cases i with
    | none => exact continuous_const
    | some p =>
      have k (j : Fin n) : Continuous (fun u : Tuple r n => u.1.val j) :=
        (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
      exact ((k _).dist (k _)).div_const _
  have hc := Continuous.finset_inf' (Finset.univ_nonempty (α := Pairs n))
    (f := fun i (u : Tuple r n) => clearance u i) (fun i _ => h i)
  rw [show width (r := r) (n := n) = Finset.univ.inf' Finset.univ_nonempty
    (fun i (u : Tuple r n) => clearance u i) from
      funext fun u => (Finset.inf'_apply Finset.univ_nonempty
        (fun i (v : Tuple r n) => clearance v i) u).symm]
  exact hc

lemma fits_width (u : Tuple r n) : Fits u (fun _ => width u) := by
  constructor
  · intro _
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (clearance u)
    change 0 < width u
    unfold width
    rw [hk]
    cases k with
    | none => exact zero_lt_one
    | some p => exact div_pos (dist_pos.mpr (u.1.property.ne p.property)) (by norm_num)
  · intro i j hij
    have h : width u ≤ dist (u.1.val i) (u.1.val j) / 2 :=
      Finset.inf'_le (clearance u) (Finset.mem_univ (some ⟨(i,j),hij⟩ : Pairs n))
    exact (add_le_add h h).trans (add_halves _).le

def expand (u : Tuple r n) : Ordered r n := ⟨(u,fun _ => width u),fits_width u⟩

lemma expand_cont : Continuous (expand (r := r) (n := n)) :=
  (continuous_id.prodMk (continuous_pi fun _ => width_cont)).subtype_mk _

def centers (u : Σ n, Ordered r n) : Σ n, Tuple r n := ⟨u.1,u.2.val.1⟩

lemma centers_quot : IsQuotientMap (centers (r := r)) := by
  let s : (Σ n, Tuple r n) → Σ n, Ordered r n := fun u => ⟨u.1, expand u.2⟩
  have hs : Continuous s := continuous_sigma_iff.mpr fun n =>
    (continuous_sigmaMk (i := n)).comp expand_cont
  have hc : Continuous (centers (r := r)) := continuous_sigma_iff.mpr fun n =>
    (continuous_sigmaMk (i := n)).comp (continuous_fst.comp continuous_subtype_val)
  exact IsQuotientMap.of_inverse hs hc (fun _ => rfl)

/-- Remember the radius only for surviving labels. -/
def dataSet (u : Σ n, Ordered r n) : Set (((ℝ × ℝ) × Spaces.sphere r) × ℝ) :=
  {t | ∃ i, u.2.val.1.2 i ≠ (Spaces.sphere r).point ∧
    ((u.2.val.1.1.val i,u.2.val.1.2 i),u.2.val.2 i) = t}

lemma forget (u : Σ n, Ordered r n) : support (centers u) = Prod.fst '' dataSet u := by
  ext t
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
    exact ⟨i,h,rfl⟩

def space (r : ℕ) : BasedSpace.{0} :=
  based (Quotient (Setoid.ker (dataSet (r := r))))
    (Quotient.mk _ ⟨0,expand (JamesApproximationSpec.empty r).2⟩)

theorem centerMap {C : BasedSpace.{0}} (q : (Σ n, Tuple r n) → C)
    (hq : IsQuotientMap q) (he : q (JamesApproximationSpec.empty r) = C.point)
    (hf : ∀ u v, q u = q v ↔ support u = support v) :
    ∃ f : BasedMap (space r) C, IsQuotientMap f ∧
      ∀ u, f (Quotient.mk (Setoid.ker dataSet) u) = q (centers u) := by
  have h : ∀ u v, (Setoid.ker (dataSet (r := r))).r u v → q (centers u) = q (centers v) := by
    intro u v e
    apply (hf _ _).mpr
    rw [forget,forget,show dataSet u = dataSet v from e]
  let f : BasedMap (space r) C :=
    ⟨⟨Quotient.lift (q ∘ centers) h,continuous_quot_lift _ (hq.comp centers_quot).continuous⟩,he⟩
  refine ⟨f,?_,fun _ => rfl⟩
  exact IsQuotientMap.of_comp (f := Quotient.mk (Setoid.ker (dataSet (r := r))))
    continuous_quotient_mk' f.hom.continuous (hq.comp centers_quot)


open scoped unitInterval

def perm (u : Tuple r n) (ρ : Equiv.Perm (Fin n)) : Tuple r n :=
  (⟨u.1.val ∘ ρ,u.1.property.comp ρ.injective⟩,u.2 ∘ ρ)

lemma width_perm (u : Tuple r n) (ρ : Equiv.Perm (Fin n)) : width (perm u ρ) = width u := by
  have h (v : Tuple r n) (τ : Equiv.Perm (Fin n)) : width v ≤ width (perm v τ) := by
    apply Finset.le_inf'
    rintro (_|p) _
    · exact Finset.inf'_le (clearance v) (Finset.mem_univ none)
    · exact Finset.inf'_le (clearance v) (Finset.mem_univ
        (some ⟨(τ p.val.1,τ p.val.2),τ.injective.ne p.property⟩ : Pairs n))
  have e : perm (perm u ρ) ρ.symm = u := by
    apply Prod.ext
    · exact Subtype.ext (funext fun i => by simp [perm])
    · exact funext fun i => by simp [perm]
  have k := h (perm u ρ) ρ.symm
  rw [e] at k
  exact le_antisymm k (h u ρ)

def reorder (v : Ordered r n) (ρ : Equiv.Perm (Fin n)) : Ordered r n :=
  ⟨(perm v.val.1 ρ,v.val.2 ∘ ρ),fun i => v.property.1 (ρ i),
    fun _ _ hij => v.property.2 _ _ (ρ.injective.ne hij)⟩

lemma expand_perm (u : Tuple r n) (ρ : Equiv.Perm (Fin n)) :
    expand (perm u ρ) = reorder (expand u) ρ := by
  apply Subtype.ext
  exact Prod.ext rfl (funext fun _ => width_perm u ρ)

def interpolate (t : I) (v : Ordered r n) : Ordered r n := by
  let a := 1 - (t : ℝ)
  let b := (t : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr t.property.2
  have hb : 0 ≤ b := t.property.1
  have hab : a + b = 1 := sub_add_cancel _ _
  let w := width v.val.1
  have hw := fits_width v.val.1
  refine ⟨(v.val.1,fun i => a * v.val.2 i + b * w),?_,?_⟩
  · intro i
    rcases hb.eq_or_lt with e|e
    · have ea : a = 1 := by rw [← e,add_zero] at hab; exact hab
      change 0 < a * v.val.2 i + b * w
      rw [← e,ea,zero_mul,add_zero,one_mul]
      exact v.property.1 i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (v.property.1 i).le) (mul_pos e (hw.1 i))
  · intro i j hij
    let d := dist (v.val.1.1.val i) (v.val.1.1.val j)
    change a * v.val.2 i + b * w + (a * v.val.2 j + b * w) ≤ d
    rw [add_add_add_comm,← mul_add,← mul_add]
    exact (add_le_add (mul_le_mul_of_nonneg_left (v.property.2 i j hij) ha)
      (mul_le_mul_of_nonneg_left (hw.2 i j hij) hb)).trans
      (show a * d + b * d ≤ d by rw [← add_mul,hab,one_mul])

lemma interpolate_cont :
    Continuous (fun p : I × Ordered r n => interpolate p.1 p.2) := by
  have ht : Continuous (fun p : I × Ordered r n => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun p : I × Ordered r n => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  apply Continuous.subtype_mk
  exact hv.fst.prodMk (continuous_pi fun i =>
    ((continuous_const.sub ht).mul ((continuous_apply i).comp hv.snd)).add
      (ht.mul (width_cont.comp hv.fst)))

lemma interpolate_perm (t : I) (v : Ordered r n) (ρ : Equiv.Perm (Fin n)) :
    interpolate t (reorder v ρ) = reorder (interpolate t v) ρ := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  simp [interpolate,reorder,width_perm]

lemma interpolate_fixed (t : I) (u : Tuple r n) :
    interpolate t (expand u) = expand u := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  change (1 - (t : ℝ)) * width u + t.val * width u = width u
  rw [← add_mul,sub_add_cancel,one_mul]

def deformation (r n : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (Ordered r n))
    ⟨fun v => expand v.val.1,expand_cont.comp (continuous_fst.comp continuous_subtype_val)⟩ where
  toFun p := interpolate p.1 p.2
  continuous_toFun := interpolate_cont
  map_zero_left v := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    simp [interpolate]
  map_one_left v := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    simp [interpolate,expand]

end Squares
namespace Squares
open scoped unitInterval
variable {n r : ℕ}

/-- The model for the arity layer with radii. On this quotient it is legitimate
to choose sizes using the entire tuple, since deletion collapses the whole class. -/
inductive Rel (n r : ℕ) : (Ordered r n ⊕ Unit) → (Ordered r n ⊕ Unit) → Prop
  | reorderBy (v : Ordered r n) (ρ : Equiv.Perm (Fin n)) :
      Rel n r (.inl v) (.inl (reorder v ρ))
  | collapse (v : Ordered r n) (i : Fin n) (h : v.val.1.2 i = (Spaces.sphere r).point) :
      Rel n r (.inl v) (.inr ())

def layer (n r : ℕ) := based (Quot (Rel n r)) (Quot.mk _ (.inr ()))

def toPoints (n r : ℕ) : BasedMap (layer n r) (power n r) := by
  let f : (Ordered r n ⊕ Unit) → power n r :=
    fun a => Quot.mk (Identify n (Spaces.sphere r)) (a.map (fun v => v.val.1) id)
  have h : ∀ a b, Rel n r a b → f a = f b := by
    intro a b e
    cases e with
    | reorderBy v ρ => exact Quot.sound (Identify.perm v.val.1.1 v.val.1.2 ρ)
    | collapse v i h => exact Quot.sound (Identify.collapse v.val.1.1 v.val.1.2 i h)
  have hc : Continuous f := continuous_quot_mk.comp
    ((continuous_fst.comp continuous_subtype_val).sumMap continuous_id)
  exact ⟨⟨Quot.lift f h,continuous_quot_lift _ hc⟩,rfl⟩

def fromPoints (n r : ℕ) : BasedMap (power n r) (layer n r) := by
  let f : Raw n (Spaces.sphere r) → layer n r :=
    fun a => Quot.mk (Rel n r) (a.map expand id)
  have h : ∀ a b, Identify n (Spaces.sphere r) a b → f a = f b := by
    intro a b e
    cases e with
    | perm z x ρ =>
      change Quot.mk (Rel n r) (.inl (expand (z,x))) =
        Quot.mk (Rel n r) (.inl (expand (perm (z,x) ρ)))
      rw [expand_perm]
      exact Quot.sound (.reorderBy _ _)
    | collapse z x i h => exact Quot.sound (Rel.collapse (expand (z,x)) i h)
  have hc : Continuous f := continuous_quot_mk.comp (expand_cont.sumMap continuous_id)
  exact ⟨⟨Quot.lift f h,continuous_quot_lift _ hc⟩,rfl⟩

lemma layer_left (x : power n r) : toPoints n r (fromPoints n r x) = x := by
  induction x using Quot.ind with
  | mk a => cases a <;> rfl

lemma layer_right (n r : ℕ) :
    (BasedMap.id (layer n r)).hom.HomotopicRel
      ((fromPoints n r).comp (toPoints n r)).hom {(layer n r).point} := by
  let G : C(I × Ordered r n,layer n r) :=
    ⟨fun p => Quot.mk (Rel n r) (.inl (interpolate p.1 p.2)),
      continuous_quot_mk.comp (continuous_inl.comp interpolate_cont)⟩
  let F : C(I × (Ordered r n ⊕ Unit),layer n r) :=
    ⟨fun p => p.2.elim (fun x => G (p.1,x)) (fun _ => (layer n r).point),
      ((continuous_sumElim.mpr ⟨G.continuous,continuous_const⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,x|x⟩ <;> rfl)⟩
  have h : ∀ t a b, Rel n r a b → F (t,a) = F (t,b) := by
    intro t a b e
    cases e with
    | reorderBy v ρ =>
      change Quot.mk (Rel n r) (.inl (interpolate t v)) =
        Quot.mk (Rel n r) (.inl (interpolate t (reorder v ρ)))
      rw [interpolate_perm]
      exact Quot.sound (.reorderBy _ _)
    | collapse v i e => exact Quot.sound (Rel.collapse (interpolate t v) i e)
  refine ⟨⟨⟨liftInterval F h,?_,?_⟩,?_⟩⟩
  · intro z
    refine Quot.inductionOn z ?_
    rintro (v|u)
    · exact congrArg (fun x => Quot.mk (Rel n r) (.inl x)) ((deformation r n).map_zero_left v)
    · rfl
  · intro z
    refine Quot.inductionOn z ?_
    rintro (v|u)
    · exact congrArg (fun x => Quot.mk (Rel n r) (.inl x)) ((deformation r n).map_one_left v)
    · rfl
  · rintro t z (hz : z = _)
    subst z
    rfl

end Squares

namespace Whisker
open Set Filter
open scoped unitInterval
open private continuous_from_kification_id compactlyGenerated_kification compactlyGenerated_interval_prod from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private intoK mappingCG from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

variable {r : ℕ}
def radius (x : Sph r) := ‖(pole r).val - x.val‖

lemma radius_cont : Continuous (radius (r := r)) :=
  (continuous_const.sub continuous_subtype_val).norm

lemma radius_zero (x : Sph r) : radius x = 0 ↔ x = pole r := by
  rw [radius,norm_eq_zero,sub_eq_zero,Subtype.ext_iff,eq_comm]

def move (s : ℝ) (x : Sph r) : Coord (r+1) :=
  (min (min |s| (1/4)) (radius x) / radius x) • ((pole r).val - x.val)

lemma move_norm (s : ℝ) (x : Sph r) :
    ‖move s x‖ = min (min |s| (1/4)) (radius x) := by
  have hr : 0 ≤ radius x := norm_nonneg _
  rw [move,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change _ * radius x = _
  rcases hr.eq_or_lt with e|e
  · rw [←e,mul_zero,min_eq_right (by positivity)]
  exact div_mul_cancel₀ _ e.ne'

lemma move_cont : Continuous (fun p : ℝ × Sph r => move p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases e : radius p.2 = 0
  · have hz : move p.1 p.2 = 0 := by simp [move,e]
    rw [ContinuousAt,hz,tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun q => (move_norm q.1 q.2).le.trans (min_le_right _ _))
      (e ▸ (radius_cont.comp continuous_snd).continuousAt (x := p))
  unfold move
  exact (((continuous_fst.abs.min continuous_const).min
    (radius_cont.comp continuous_snd)).continuousAt.div
    (radius_cont.comp continuous_snd).continuousAt e).smul
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousAt

def moved (s : ℝ) (x : Sph r) := x.val + move s x

lemma moved_ne (s : ℝ) (x : Sph r) : moved s x ≠ 0 := by
  intro h
  have he : move s x = -x.val := eq_neg_of_add_eq_zero_right h
  have hle := (move_norm s x).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  rw [he,norm_neg,norm_eq_of_mem_sphere] at hle
  norm_num at hle

def shrink (s : ℝ) (x : Sph r) : Sph r :=
  ⟨NormedSpace.normalize (moved s x),by
    rw [Metric.mem_sphere,dist_zero_right]
    exact NormedSpace.norm_normalize (moved_ne s x)⟩

lemma shrink_cont : Continuous (fun p : ℝ × Sph r => shrink p.1 p.2) := by
  have h : Continuous (fun p : ℝ × Sph r => moved p.1 p.2) :=
    (continuous_subtype_val.comp continuous_snd).add move_cont
  apply Continuous.subtype_mk
  exact (h.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (moved_ne _ _))).smul h

lemma shrink_zero (x : Sph r) : shrink 0 x = x := by
  have hr : 0 ≤ radius x := norm_nonneg _
  apply Subtype.ext
  simp [shrink,NormedSpace.normalize,moved,move,min_eq_left hr,norm_eq_of_mem_sphere]

lemma shrink_pole (s : ℝ) : shrink s (pole r) = pole r := by
  apply Subtype.ext
  simp [shrink,NormedSpace.normalize,moved,move,norm_eq_of_mem_sphere]

lemma shrink_radius (x : Sph r) (h : radius x ≤ 1/4) :
    shrink (radius x) x = pole r := by
  have hr : 0 ≤ radius x := norm_nonneg _
  rcases hr.eq_or_lt with e|e
  · rw [(radius_zero x).mp e.symm,shrink_pole]
  have he : moved (radius x) x = (pole r).val := by
    rw [moved,move,abs_of_pos e,min_eq_left h,min_self,div_self e.ne',one_smul,add_sub_cancel]
  apply Subtype.ext
  simp [shrink,NormedSpace.normalize,he,norm_eq_of_mem_sphere]

abbrev Maps (r : ℕ) := BasedMap (Spaces.sphere 2) (Spaces.sphere (r+1+1))

theorem loopsCG (r : ℕ) : IsCGWH (loops r) :=
  mappingCG (X := Spaces.sphere 2) (Y := Spaces.sphere (r+1+1))
    ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} (Sph (r+1+1))),
      weakHausdorff_of_t2 (A := Sph (r+1+1))⟩

def forget (x : loops r) : C(Sph 2,Sph (r+1+1)) := (show Maps r from x).hom

lemma forget_cont : Continuous (forget (r := r)) := by
  let t := TopologicalSpace.induced (@BasedMap.hom (Spaces.sphere 2) (Spaces.sphere (r+1+1)))
    (inferInstance : TopologicalSpace C(Sph 2,Sph (r+1+1)))
  exact (@continuous_induced_dom (Maps r) C(Sph 2,Sph (r+1+1)) BasedMap.hom _).comp
    (@continuous_from_kification_id.{0} _ t)

def depth (x : loops r) : ℝ := dist (forget (loops r).point) (forget x)

lemma depth_cont : Continuous (depth (r := r)) := continuous_const.dist forget_cont

lemma depth_zero (x : loops r) : depth x = 0 ↔ x = (loops r).point := by
  rw [depth,dist_eq_zero]
  exact ⟨fun h => BasedMap.ext fun y => DFunLike.congr_fun h.symm y,
    fun h => congrArg forget h.symm⟩

set_option maxHeartbeats 180000
lemma shrink_comp {A : Type} [TopologicalSpace A] {f : A → ℝ} {g : A → Sph r}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => shrink (f a) (g a)) := by
  have hc := (shrink_cont (r := r)).comp (hf.prodMk hg)
  exact hc

def slideMap (s : ℝ) (x : Maps r) : Maps r := by
  let g : C(Sph 2,Sph (r+1+1)) := x.hom
  let h : C(Sph 2,Sph (r+1+1)) :=
    ⟨fun y => shrink (r := r+1+1) s (g y),
     shrink_comp (r := r+1+1) (f := fun _ => s) (g := g) continuous_const g.continuous⟩
  have e : h (pole 2) = pole (r+1+1) :=
    (congrArg (shrink (r := r+1+1) s) x.point_eq).trans (shrink_pole s)
  exact ⟨h,e⟩

def slide (p : I × loops r) : loops r := slideMap (r := r) (p.1.val / 4) p.2

lemma slide_cont : Continuous (slide (r := r)) := by
  let : UCompactlyGeneratedSpace.{0} (loops r) := (loopsCG r).1
  let : UCompactlyGeneratedSpace.{0} (I × loops r) := compactlyGenerated_interval_prod
  let t := TopologicalSpace.induced (@BasedMap.hom (Spaces.sphere 2) (Spaces.sphere (r+1+1)))
    (inferInstance : TopologicalSpace C(Sph 2,Sph (r+1+1)))
  apply @intoK.{0} (I × loops r) (Maps r) _ t _ slide
  apply continuous_induced_rng.mpr
  let a := fun p : (I × loops r) × Sph 2 => p.1.1.val / 4
  let b := fun p : (I × loops r) × Sph 2 => forget p.1.2 p.2
  have ha : Continuous a := (continuous_subtype_val.comp continuous_fst.fst).div_const _
  have hb : Continuous b := ((forget_cont (r := r)).comp continuous_fst.snd).eval continuous_snd
  let F : C((I × loops r) × Sph 2,Sph (r+1+1)) :=
    ⟨_,shrink_comp (r := r+1+1) ha hb⟩
  exact F.curry.continuous

lemma slide_zero (x : loops r) : slide (0,x) = x := by
  apply BasedMap.ext
  intro y
  change shrink ((0 : ℝ)/4) (forget x y) = forget x y
  rw [zero_div,shrink_zero]

lemma slide_end (p : I × loops r) (h : 4 * depth p.2 ≤ p.1.val) :
    slide p = (loops r).point := by
  apply BasedMap.ext
  intro y
  let x := forget p.2 y
  have hr : radius x ≤ depth p.2 := by
    have k := ContinuousMap.dist_apply_le_dist (f := forget (loops r).point) (g := forget p.2) y
    change dist (pole (r+1+1)).val x.val ≤ depth p.2 at k
    rwa [dist_eq_norm] at k
  have hn : 0 ≤ radius x := norm_nonneg _
  have hs : radius x ≤ p.1.val / 4 := by linarith
  have ht : p.1.val / 4 ≤ 1/4 := by linarith [p.1.property.2]
  change shrink (p.1.val / 4) x = pole _
  have e : move (p.1.val / 4) x = move (radius x) x := by
    rw [move,move,abs_of_nonneg (hn.trans hs),abs_of_nonneg hn,min_eq_left ht,
      min_eq_right hs,min_eq_left (hs.trans ht),min_self]
  apply Subtype.ext
  change NormedSpace.normalize (x.val + move _ x) = _
  rw [e]
  exact congrArg Subtype.val (shrink_radius x (hs.trans ht))

abbrev W (r : ℕ) := mappingCone (includeZero r)

def base (r : ℕ) : power 0 r := augmentation r (Sum.inl (loops r).point)

def start (r : ℕ) : C(loops r,W r) :=
  ⟨fun x => coneInclusion (includeZero r) (Sum.inl x),
    (coneInclusion (includeZero r)).hom.continuous.comp continuous_inl⟩

def delay (p : I × loops r) : I :=
  ⟨max 0 (p.1.val - 4 * depth p.2),le_max_left _ _,max_le zero_le_one
    ((sub_le_self _ (mul_nonneg (by norm_num) dist_nonneg)).trans p.1.property.2)⟩

lemma delay_cont : Continuous (delay (r := r)) :=
  (continuous_const.max ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_const.mul (depth_cont.comp continuous_snd)))).subtype_mk _

theorem extend (r : ℕ) :
    ∃ H : C(I × loops r,W r), (∀ x, H (0,x) = start r x) ∧
      ∀ t, H (t,(loops r).point) = coneCylinder (includeZero r) (t,base r) := by
  let U := {p : I × loops r | p.1.val ≤ 4 * depth p.2}
  let V := {p : I × loops r | 4 * depth p.2 ≤ p.1.val}
  have cU : IsClosed U := isClosed_le (continuous_subtype_val.comp continuous_fst)
    (continuous_const.mul (depth_cont.comp continuous_snd))
  have cV : IsClosed V := isClosed_le (continuous_const.mul (depth_cont.comp continuous_snd))
    (continuous_subtype_val.comp continuous_fst)
  have cover : U ∪ V = univ := eq_univ_of_forall fun p => le_total p.1.val (4 * depth p.2)
  classical
  let H (p : I × loops r) := if p ∈ U then start r (slide p)
    else coneCylinder (includeZero r) (delay p,base r)
  have hu (p) (hp : p ∈ U) : H p = start r (slide p) := ite_eq_left hp
  have hv (p) (hp : p ∈ V) : H p = coneCylinder (includeZero r) (delay p,base r) := by
    by_cases hy : p ∈ U
    · have hz : delay p = 0 := Subtype.ext (max_eq_left (sub_nonpos.mpr hy))
      rw [hu p hy,hz,slide_end p hp,coneCylinder_zero]
      rfl
    exact ite_eq_right hy
  have hc : Continuous H := by
    rw [← continuousOn_univ,← cover,continuousOn_union_iff_of_isClosed cU cV]
    exact ⟨((start r).continuous.comp slide_cont).continuousOn.congr hu,
      ((coneCylinder (includeZero r)).continuous.comp
        (delay_cont.prodMk continuous_const)).continuousOn.congr hv⟩
  refine ⟨⟨H,hc⟩,fun x => ?_,fun t => ?_⟩
  · change H (0,x) = _
    rw [hu _ (show (0,x) ∈ U from mul_nonneg (by norm_num) dist_nonneg),slide_zero]
  · have hz : depth (loops r).point = 0 := (depth_zero _).mpr rfl
    have h : (t,(loops r).point) ∈ V := by
      change 4 * depth (loops r).point ≤ t.val
      rw [hz,mul_zero]
      exact t.property.1
    have e : delay (t,(loops r).point) = t := by
      apply Subtype.ext
      change max 0 (t.val - 4 * depth (loops r).point) = t.val
      rw [hz,mul_zero,sub_zero,max_eq_right t.property.1]
    exact (hv _ h).trans (by rw [e])

def dropPoint (r : ℕ) : C(loopsPlus (r+1),loops r) :=
  ⟨Sum.elim id (fun _ => (loops r).point), continuous_id.sumElim continuous_const⟩

lemma zeroCases (x : power 0 r) : x = base r ∨ x = (power 0 r).point := by
  induction x using Quot.ind with
  | mk x =>
    rcases x with ⟨t,y⟩|u
    · have ht : t = ⟨Fin.elim0,fun i => Fin.elim0 i⟩ := Subtype.ext (funext fun i => Fin.elim0 i)
      have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [ht,hy]
      exact Or.inl rfl
    · exact Or.inr rfl

def project (r : ℕ) : BasedMap (W r) (loops r) := by
  let f : loopsPlus (r+1) ⊕ (I × power 0 r) → loops r :=
    Sum.elim (dropPoint r) (fun _ => (loops r).point)
  have h : ∀ a b, coneRel (includeZero r) a b → f a = f b := by
    intro a b e
    cases e with
    | bottom x => rcases zeroCases x with rfl|rfl <;> rfl
    | top x => rfl
    | base t => rfl
  exact ⟨⟨Quot.lift f h,continuous_quot_lift _ ((dropPoint r).continuous.sumElim continuous_const)⟩,rfl⟩

theorem extendPlus (r : ℕ) :
    ∃ H : C(I × loopsPlus (r+1),W r),
      (∀ x, H (0,x) = coneInclusion (includeZero r) x) ∧
      ∀ t x, H (t,includeZero r x) = coneCylinder (includeZero r) (t,x) := by
  obtain ⟨h,h₀,h₁⟩ := extend r
  let H : C(I × loopsPlus (r+1),W r) :=
    ⟨fun p => Sum.elim (fun x => h (p.1,x)) (fun _ => (W r).point) p.2,
      ((continuous_sumElim.mpr ⟨h.continuous,continuous_const⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,x|x⟩ <;> rfl)⟩
  refine ⟨H,?_,?_⟩
  · rintro (x|x)
    · exact h₀ x
    · rfl
  · intro t x
    rcases zeroCases x with rfl|rfl
    · exact h₁ t
    · exact (coneCylinder_point _ _).symm

lemma cone_motion (H : C(I × loopsPlus (r+1),W r))
    (h₁ : ∀ t x, H (t,includeZero r x) = coneCylinder (includeZero r) (t,x)) :
    ∃ K : C(I × W r,W r),
      (∀ t x, K (t,coneInclusion (includeZero r) x) = H (t,x)) ∧
      ∀ t s x, K (t,coneCylinder (includeZero r) (s,x)) =
        coneCylinder (includeZero r) (max t s,x) := by
  let f := includeZero r
  let G : C(I × (I × power 0 r),W r) :=
    ⟨fun p => coneCylinder f (max p.1 p.2.1,p.2.2),
      (coneCylinder f).continuous.comp
        ((continuous_fst.max (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))⟩
  let F : C(I × (loopsPlus (r+1) ⊕ (I × power 0 r)),W r) :=
    ⟨fun p => p.2.elim (fun x => H (p.1,x)) (fun q => G (p.1,q)),
      ((continuous_sumElim.mpr ⟨H.continuous,G.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,x|x⟩ <;> rfl)⟩
  have he : ∀ t a b, coneRel f a b → F (t,a) = F (t,b) := by
    intro t a b h
    cases h with
    | bottom x =>
      change coneCylinder (includeZero r) (max t 0,x) = H (t,includeZero r x)
      rw [max_eq_left (show (0 : I) ≤ t from t.property.1),h₁]
    | top x =>
      change coneCylinder (includeZero r) (max t 1,x) = H (t,includeZero r (power 0 r).point)
      rw [max_eq_right (show t ≤ (1 : I) from t.property.2),h₁,coneCylinder_one,coneCylinder_point]
    | base s =>
      change coneCylinder (includeZero r) (max t s,(power 0 r).point) =
        H (t,includeZero r (power 0 r).point)
      rw [h₁,coneCylinder_point,coneCylinder_point]
  exact ⟨liftInterval F he,fun _ _ => rfl,fun _ _ _ => rfl⟩

lemma equivalence (r : ℕ) :
    ∃ g : BasedMap (loops r) (W r),
      (BasedMap.id (W r)).hom.HomotopicRel (g.comp (project r)).hom {(W r).point} ∧
      (BasedMap.id (loops r)).hom.HomotopicRel ((project r).comp g).hom {(loops r).point} := by
  obtain ⟨H,h₀,h₁⟩ := extendPlus r
  obtain ⟨K,hk,hc⟩ := cone_motion H h₁
  have hp (t : I) : H (t,(loopsPlus (r+1)).point) = (W r).point :=
    (h₁ t (power 0 r).point).trans (coneCylinder_point _ t)
  let G : C(I × loops r,W r) := ⟨fun p => H (p.1,Sum.inl p.2),
    H.continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩
  let g : BasedMap (loops r) (W r) :=
    ⟨⟨fun x => G (1,x),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
     (h₁ 1 (base r)).trans (coneCylinder_one _ _)⟩
  have hg (x) : H (1,x) = g (dropPoint r x) := by
    rcases x with x|x
    · rfl
    · exact (hp 1).trans g.point_eq.symm
  refine ⟨g,⟨⟨⟨K,?_,?_⟩,?_⟩⟩,⟨⟨⟨(project r).hom.comp G,?_,?_⟩,?_⟩⟩⟩
  · intro z
    refine Quot.inductionOn z ?_
    rintro (x|⟨s,x⟩)
    · exact (hk 0 x).trans (h₀ x)
    · exact (hc 0 s x).trans (by rw [max_eq_right (show (0 : I) ≤ s from s.property.1)]; rfl)
  · intro z
    refine Quot.inductionOn z ?_
    rintro (x|⟨s,x⟩)
    · exact (hk 1 x).trans (hg x)
    · refine (hc 1 s x).trans ?_
      change _ = g (loops r).point
      rw [max_eq_left (show s ≤ (1 : I) from s.property.2),coneCylinder_one,g.point_eq]
  · rintro t z (hz : z = _)
    subst z
    exact (hk t (loopsPlus (r+1)).point).trans (hp t)
  · intro z
    exact congrArg (project r) (h₀ (Sum.inl z))
  · intro z
    rfl
  · rintro t z (hz : z = _)
    subst z
    exact congrArg (project r) (h₁ t (base r))

open JointGeometry.StableModels (suspensionSpectrum_homotopy_iff localized_maps_eq_of_homotopy)

lemma free_eq {X Y : Spaces.Objects.{0}} (f g : suspensionSpectrumOf X ⟶ suspensionSpectrumOf Y)
    (h : (f.hom.level 0).hom.HomotopicRel (g.hom.level 0).hom {X.val.point}) :
    L.map f = L.map g := by
  obtain ⟨H⟩ := (suspensionSpectrum_homotopy_iff (X := X.val)
    (E := suspensionSpectrum Y.val) (f := f.hom) (g := g.hom)).mpr h
  exact localized_maps_eq_of_homotopy H

def stable (r : ℕ) (hw : IsCGWH (W r)) :
    specObj (loops r) (loopsCG r) ≅ specObj (W r) hw := by
  let X : Spaces.Objects := ⟨W r,hw⟩
  let Y : Spaces.Objects := ⟨loops r,loopsCG r⟩
  let f := freeMap (X := X) (Y := Y) (project r)
  let g := freeMap (X := Y) (Y := X) (equivalence r).choose
  refine ⟨L.map g,L.map f,?_,?_⟩
  · rw [← L.map_comp,← L.map_id]
    exact free_eq (X := Y) (Y := Y) _ _ (equivalence r).choose_spec.2.symm
  · rw [← L.map_comp,← L.map_id]
    exact free_eq (X := X) (Y := X) _ _ (equivalence r).choose_spec.1.symm

end Whisker

/-- The disjoint summand splits off the actual based function space. -/
theorem loopsSplit [Preadditive CatSp] (r : ℕ) (hl : IsCGWH (loopsPlus (r+1)))
    (hp : IsCGWH (power 0 r)) :
    ∃ (i : specObj (power 0 r) hp ⟶ specObj (loopsPlus (r+1)) hl)
      (j : specObj (loops r) (Whisker.loopsCG r) ⟶ specObj (loopsPlus (r+1)) hl),
      Nonempty (IsColimit (BinaryCofan.mk i j)) := by
  obtain ⟨hw,h⟩ := disjointSummand r hl hp
  exact h _ (Whisker.stable r hw)

namespace Squares
open Whisker Set Filter
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {r n m : ℕ}

def fade (t : I) (x : Sph r) := shrink (min (t.val / 4) (radius x)) x

lemma fade_cont {A : Type} [TopologicalSpace A] {t : A → I} {x : A → Sph r}
    (ht : Continuous t) (hx : Continuous x) :
    Continuous fun a => fade (t a) (x a) :=
  shrink_comp (((continuous_subtype_val.comp ht).div_const 4).min (radius_cont.comp hx)) hx

@[simp] lemma fade_zero (x : Sph r) : fade 0 x = x := by
  have h : 0 ≤ radius x := norm_nonneg _
  simp [fade,min_eq_left h,shrink_zero]

@[simp] lemma fade_pole (t : I) : fade t (pole r) = pole r := shrink_pole _

lemma fade_small {x : Sph r} (h : radius x ≤ 1/4) : fade 1 x = pole r := by
  change shrink (min (1 / 4) (radius x)) x = _
  rw [min_eq_right h,shrink_radius x h]

def penalty (x : Sph r) := max 0 (1 - 8 * radius x)

lemma pen_cont : Continuous (penalty (r := r)) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul radius_cont))

lemma pen_zero : penalty (pole r) = 1 := by
  simp [penalty,(radius_zero _).mpr (rfl : pole r = pole r)]

def cost (u : Tuple r n) : Pairs n → ℝ
  | none => 1
  | some p => max (clearance u (some p))
      (max (penalty (u.2 p.val.1)) (penalty (u.2 p.val.2)))

def size (u : Tuple r n) := Finset.univ.inf' Finset.univ_nonempty (cost u)

lemma radiusAt (i : Fin n) : Continuous fun u : Tuple r n => radius (u.2 i) :=
  radius_cont.comp ((continuous_apply i).comp continuous_snd)

lemma size_cont : Continuous (size (r := r) (n := n)) := by
  have h (i : Pairs n) : Continuous (fun u : Tuple r n => cost u i) := by
    cases i with
    | none => exact continuous_const
    | some p =>
      have k (j : Fin n) : Continuous (fun u : Tuple r n => u.1.val j) :=
        (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
      have l (j : Fin n) : Continuous (fun u : Tuple r n => penalty (u.2 j)) :=
        pen_cont.comp ((continuous_apply j).comp continuous_snd)
      exact (((k _).dist (k _)).div_const _).max ((l _).max (l _))
  have hc := Continuous.finset_inf' (Finset.univ_nonempty (α := Pairs n))
    (f := fun i (u : Tuple r n) => cost u i) (fun i _ => h i)
  rw [show size (r := r) (n := n) = Finset.univ.inf' Finset.univ_nonempty
    (fun i (u : Tuple r n) => cost u i) from
      funext fun u => (Finset.inf'_apply Finset.univ_nonempty
        (fun i (v : Tuple r n) => cost v i) u).symm]
  exact hc

lemma size_pos (u : Tuple r n) : 0 < size u := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cost u)
  unfold size
  rw [hk]
  cases k with
  | none => exact zero_lt_one
  | some p => exact lt_of_lt_of_le (div_pos (dist_pos.mpr (u.1.property.ne p.property))
      (by norm_num : (0 : ℝ) < 2)) (le_max_left _ _)

lemma size_cap (u : Tuple r n) : size u ≤ 1 :=
  Finset.inf'_le (cost u) (Finset.mem_univ none)

lemma size_bound (u : Tuple r n) {i j : Fin n} (h : i ≠ j)
    (hi : 1/8 ≤ radius (u.2 i)) (hj : 1/8 ≤ radius (u.2 j)) :
    size u + size u ≤ dist (u.1.val i) (u.1.val j) := by
  have a := Finset.inf'_le (cost u) (Finset.mem_univ (some ⟨(i,j),h⟩ : Pairs n))
  change size u ≤ max (dist (u.1.val i) (u.1.val j) / 2)
    (max (penalty (u.2 i)) (penalty (u.2 j))) at a
  have pi : penalty (u.2 i) = 0 := max_eq_left (by linarith)
  have pj : penalty (u.2 j) = 0 := max_eq_left (by linarith)
  rw [pi,pj,max_self,max_eq_left (by positivity)] at a
  linarith

lemma size_le {u : Tuple r n} {v : Tuple r m}
    (e : support ⟨m,v⟩ ⊆ support ⟨n,u⟩) : size u ≤ size v := by
  have matchAt (i : Fin m) (hi : v.2 i ≠ pole r) :
      ∃ j, u.1.val j = v.1.val i ∧ u.2 j = v.2 i := by
    obtain ⟨j,_,h⟩ := e (show (v.1.val i,v.2 i) ∈ support ⟨m,v⟩ from ⟨i,hi,rfl⟩)
    exact ⟨j,Prod.mk.inj h⟩
  apply Finset.le_inf'
  rintro (_|⟨⟨i,j⟩,hij⟩) _
  · exact size_cap u
  change size u ≤ max (dist (v.1.val i) (v.1.val j) / 2)
    (max (penalty (v.2 i)) (penalty (v.2 j)))
  by_cases hi : v.2 i = pole r
  · rw [hi,pen_zero]
    exact (size_cap u).trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases hj : v.2 j = pole r
  · rw [hj,pen_zero]
    exact (size_cap u).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨k,hk,ak⟩ := matchAt i hi
  obtain ⟨l,hl,al⟩ := matchAt j hj
  have hkl : k ≠ l := by
    rintro rfl
    exact hij (v.1.property (hk.symm.trans hl))
  rw [← hk,← hl,← ak,← al]
  exact Finset.inf'_le (cost u) (Finset.mem_univ (some ⟨(k,l),hkl⟩ : Pairs n))

lemma size_eq {u : Tuple r n} {v : Tuple r m}
    (e : support ⟨n,u⟩ = support ⟨m,v⟩) : size u = size v :=
  le_antisymm (size_le e.ge) (size_le e.le)

abbrev Graph (r : ℕ) := Set (((ℝ × ℝ) × Spaces.sphere r) × ℝ)
abbrev RawSquares (r : ℕ) := Σ n, Ordered r n
abbrev RawPoints (r : ℕ) := Σ n, Tuple r n

def pack (u : RawSquares r) : space r := Quotient.mk (Setoid.ker dataSet) u

lemma pack_quot : IsQuotientMap (pack (r := r)) := isQuotientMap_quotient_mk'

def read : space r → Graph r := Quotient.lift dataSet (fun _ _ h => h)

lemma read_inj : Function.Injective (read (r := r)) := by
  intro a b
  obtain ⟨x,rfl⟩ := pack_quot.surjective a
  obtain ⟨y,rfl⟩ := pack_quot.surjective b
  exact fun h => Quotient.sound h

def draw (s : Graph r) : space r :=
  Function.extend read id (fun _ => (space r).point) s

lemma draw_read (x : space r) : draw (read x) = x :=
  read_inj.extend_apply _ _ _

lemma draw_pack (x : RawSquares r) : draw (dataSet x) = pack x := draw_read (pack x)

lemma empty_read (r : ℕ) : read (space r).point = ∅ := by
  ext t
  exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun h => h.elim⟩

lemma draw_empty (r : ℕ) : draw (∅ : Graph r) = (space r).point := by
  rw [← empty_read,draw_read]

def restyle (u : Tuple r n) (w : Fin n → ℝ) : Graph r :=
  {t | ∃ i, fade 1 (u.2 i) ≠ pole r ∧ ((u.1.val i,fade 1 (u.2 i)),w i) = t}

def Valid (s : Set (Fin n)) (u : Tuple r n) (w : Fin n → ℝ) : Prop :=
  (∀ i, i ∉ s → radius (u.2 i) ≤ 1/4) ∧
  (∀ i ∈ s, 0 < w i) ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i + w j ≤ dist (u.1.val i) (u.1.val j)

def faded (u : Tuple r n) (t : I) : Tuple r n :=
  (u.1,fun i => fade t (u.2 i))

/-- Local representatives with a fixed list of potentially visible indices. -/
lemma chart {A : Type} [TopologicalSpace A] (s : Set (Fin n))
    {u : A → Tuple r n} {w : A → Fin n → ℝ} (hu : Continuous u) (hw : Continuous w)
    (h : ∀ a, Valid s (u a) (w a)) :
    ∃ v : A → RawSquares r, Continuous v ∧ ∀ a, dataSet (v a) = restyle (u a) (w a) := by
  classical
  let k := Fintype.card s
  let e : Fin k ≃ s := (Fintype.equivFin s).symm
  let f : Fin k → Fin n := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let b : A → Tuple r k := fun a =>
    (⟨(u a).1.val ∘ f,(u a).1.property.comp hf⟩, fun i => fade 1 ((u a).2 (f i)))
  let d : A → Fin k → ℝ := fun a => w a ∘ f
  have hb : Continuous b := by
    apply Continuous.prodMk
    · exact (continuous_pi fun i =>
        (continuous_apply (f i)).comp (continuous_subtype_val.comp hu.fst)).subtype_mk _
    · exact continuous_pi fun i =>
        fade_cont continuous_const ((continuous_apply (f i)).comp hu.snd)
  have hd : Continuous d := continuous_pi fun i => (continuous_apply (f i)).comp hw
  have fit (a : A) : Fits (b a) (d a) :=
    ⟨fun i => (h a).2.1 _ (e i).property,fun i j hij =>
      (h a).2.2 _ (e i).property _ (e j).property (hf.ne hij)⟩
  refine ⟨fun a => ⟨k,⟨(b a,d a),fit a⟩⟩,continuous_sigmaMk.comp
    ((hb.prodMk hd).subtype_mk _),?_⟩
  intro a
  ext t
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨f i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have hm : i ∈ s := by
      by_contra hn
      exact hi (fade_small ((h a).1 i hn))
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hm⟩
    have he : f j = i := congrArg Subtype.val hj
    subst i
    exact ⟨j,hi,rfl⟩

def Separated (u : Tuple r n) (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ i j, i ≠ j → 1/8 ≤ radius (u.2 i) → 1/8 ≤ radius (u.2 j) →
    w i + w j ≤ dist (u.1.val i) (u.1.val j)

lemma restyle_cont {A : Type} [TopologicalSpace A] {u : A → Tuple r n}
    {w : A → Fin n → ℝ} (hu : Continuous u) (hw : Continuous w)
    (h : ∀ a, Separated (u a) (w a)) :
    Continuous fun a => draw (restyle (u a) (w a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let s : Set (Fin n) := {i | 3/16 ≤ radius ((u a).2 i)}
  let U := {b | Valid s (u b) (w b)}
  have hn : U ∈ 𝓝 a := by
    have he : ∀ᶠ b in 𝓝 a, ∀ i : Fin n,
        (i ∈ s → 1/8 ≤ radius ((u b).2 i)) ∧
        (i ∉ s → radius ((u b).2 i) ≤ 1/4) := by
      apply eventually_all.mpr
      intro i
      have hc := ((radiusAt i).comp hu).continuousAt (x := a)
      by_cases hi : i ∈ s
      · have hk : 3/16 ≤ radius ((u a).2 i) := hi
        filter_upwards [hc.eventually (lt_mem_nhds (show (1:ℝ)/8 < ((fun v : Tuple r n =>
          radius (v.2 i)) ∘ u) a by simp only [Function.comp_apply]; linarith))] with b hb
        exact ⟨fun _ => le_of_lt hb,fun e => (e hi).elim⟩
      · have hk : radius ((u a).2 i) < 3/16 := lt_of_not_ge hi
        filter_upwards [hc.eventually (gt_mem_nhds (show ((fun v : Tuple r n =>
          radius (v.2 i)) ∘ u) a < (1:ℝ)/4 by simp only [Function.comp_apply]; linarith))] with b hb
        exact ⟨fun e => (hi e).elim,fun _ => le_of_lt hb⟩
    filter_upwards [he] with b hb
    exact ⟨fun i => (hb i).2,fun i _ => (h b).1 i,fun i hi j hj hij =>
      (h b).2 i j hij ((hb i).1 hi) ((hb j).1 hj)⟩
  obtain ⟨v,hv,eq⟩ := chart s (hu.comp (continuous_subtype_val (p := U)))
    (hw.comp continuous_subtype_val) (fun b => b.property)
  apply ContinuousOn.continuousAt _ hn
  rw [continuousOn_iff_continuous_domRestrict]
  exact (pack_quot.continuous.comp hv).congr fun b =>
    ((congrArg draw (eq b).symm).trans (draw_pack _)).symm

lemma read_restyle {u : Tuple r n} {w : Fin n → ℝ} (h : Separated u w) :
    read (draw (restyle u w)) = restyle u w := by
  let s : Set (Fin n) := {i | 1/8 ≤ radius (u.2 i)}
  have hv : Valid s u w := by
    refine ⟨fun i hi => ?_, fun i _ => h.1 i,fun i hi j hj hij => h.2 i j hij hi hj⟩
    have e : radius (u.2 i) < 1/8 := lt_of_not_ge hi
    linarith
  obtain ⟨v,_,e⟩ := chart s (u := fun _ : Unit => u) (w := fun _ => w)
    continuous_const continuous_const (fun _ => hv)
  rw [← e (),draw_pack]
  rfl

lemma faded_cont {A : Type} [TopologicalSpace A] {u : A → Tuple r n} {t : A → I}
    (hu : Continuous u) (ht : Continuous t) : Continuous fun a => faded (u a) (t a) :=
  hu.fst.prodMk (continuous_pi fun i => fade_cont ht ((continuous_apply i).comp hu.snd))

def trim (t : I) (x : RawPoints r) : RawPoints r := ⟨x.1,faded x.2 t⟩

lemma trim_set (t : I) (x : RawPoints r) : support (trim t x) =
    {p | ∃ y ∈ support x, fade t y.2 ≠ pole r ∧ (y.1,fade t y.2) = p} := by
  ext p
  constructor
  · rintro ⟨i,hi,rfl⟩
    have h : x.2.2 i ≠ pole r := fun e => hi ((congrArg (fade t) e).trans (fade_pole t))
    exact ⟨_,⟨i,h,rfl⟩,hi,rfl⟩
  · rintro ⟨_,⟨i,_,rfl⟩,hi,rfl⟩
    exact ⟨i,hi,rfl⟩

lemma restyle_fst (u : Tuple r n) (w : Fin n → ℝ) :
    Prod.fst '' restyle u w = support (trim 1 ⟨n,u⟩) := by
  ext p
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,rfl⟩

def inflate (x : RawPoints r) : space r :=
  draw (restyle x.2 (fun _ => size x.2))

lemma uniform_sep (u : Tuple r n) : Separated u (fun _ => size u) :=
  ⟨fun _ => size_pos u,fun _ _ h => size_bound u h⟩

lemma inflate_cont : Continuous (inflate (r := r)) :=
  continuous_sigma_iff.mpr fun n =>
    restyle_cont (u := @id (Tuple r n)) (w := fun u _ => size u) continuous_id (continuous_pi fun _ => size_cont) uniform_sep

lemma inflate_set (x : RawPoints r) : read (inflate x) =
    (fun p => (p,size x.2)) '' support (trim 1 x) := by
  unfold inflate
  rw [read_restyle (uniform_sep _)]
  ext p
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩

lemma inflate_eq {x y : RawPoints r} (h : support x = support y) : inflate x = inflate y := by
  have hs : size x.2 = size y.2 := size_eq h
  apply read_inj
  rw [inflate_set,inflate_set,trim_set,trim_set,h,hs]

lemma inflate_empty (r : ℕ) :
    inflate (JamesApproximationSpec.empty r) = (space r).point := by
  apply read_inj
  rw [inflate_set,trim_set,support_empty,empty_read]
  simp

lemma prodSigma_cont {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
    {Y : Type} [TopologicalSpace Y] {f : I × (Σ n, X n) → Y}
    (h : ∀ n, Continuous fun p : I × X n => f (p.1,⟨n,p.2⟩)) : Continuous f := by
  let g := fun p : Σ n, X n × I => f (p.2.2,⟨p.1,p.2.1⟩)
  have hg : Continuous g := continuous_sigma_iff.mpr fun n => (h n).comp continuous_swap
  exact hg.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

lemma trim_cont : Continuous fun p : I × RawPoints r => trim p.1 p.2 :=
  prodSigma_cont fun _ => continuous_sigmaMk.comp (faded_cont continuous_snd continuous_fst)

/-- Parameterized descent along a quotient, with the computation rule. -/
lemma descend {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    {q : A → B} (hq : IsQuotientMap q) (f : I → A → D)
    (hf : Continuous fun p : I × A => f p.1 p.2)
    (he : ∀ t, Function.FactorsThrough (f t) q) :
    ∃ H : C(I × B,D), ∀ t x, H (t,q x) = f t x := by
  let H := fun p : I × B => f p.1 (Function.surjInv hq.surjective p.2)
  have e (t : I) (x : A) : H (t,q x) = f t x :=
    he t (Function.surjInv_eq hq.surjective _)
  exact ⟨⟨H,hq.continuous_lift_prod_right (hf.congr fun p => (e p.1 p.2).symm)⟩,e⟩

def fadeSq (t : I) (v : Ordered r n) : Ordered r n :=
  ⟨(faded v.val.1 t,v.val.2),v.property⟩

def reduce (t : I) (v : RawSquares r) : RawSquares r := ⟨v.1,fadeSq t v.2⟩

lemma reduce_cont : Continuous fun p : I × RawSquares r => pack (reduce p.1 p.2) := by
  apply prodSigma_cont
  intro n
  have hv : Continuous (fun p : I × Ordered r n => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have h : Continuous fun p : I × Ordered r n => fadeSq p.1 p.2 :=
    ((faded_cont hv.fst continuous_fst).prodMk hv.snd).subtype_mk _
  exact pack_quot.continuous.comp (continuous_sigmaMk.comp h)

lemma reduce_set (t : I) (x : RawSquares r) : dataSet (reduce t x) =
    {p | ∃ y ∈ dataSet x, fade t y.1.2 ≠ pole r ∧ ((y.1.1,fade t y.1.2),y.2) = p} := by
  ext p
  constructor
  · rintro ⟨i,hi,rfl⟩
    have h : x.2.val.1.2 i ≠ pole r := fun e => hi ((congrArg (fade t) e).trans (fade_pole t))
    exact ⟨_,⟨i,h,rfl⟩,hi,rfl⟩
  · rintro ⟨_,⟨i,_,rfl⟩,hi,rfl⟩
    exact ⟨i,hi,rfl⟩

lemma reduce_respects (t : I) :
    Function.FactorsThrough (fun v : RawSquares r => pack (reduce t v)) pack := by
  intro x y h
  have e : dataSet x = dataSet y := congrArg read h
  apply read_inj
  change dataSet (reduce t x) = dataSet (reduce t y)
  rw [reduce_set,reduce_set,e]

def mix (t : I) (d w : ℝ) := (1 - t.val) * w + t.val * d

def widths (t : I) (v : Ordered r n) : Fin n → ℝ :=
  fun i => mix t (size v.val.1) (v.val.2 i)

lemma widths_sep (t : I) (v : Ordered r n) : Separated v.val.1 (widths t v) := by
  have ha : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
  constructor
  · intro i
    unfold widths mix
    rcases t.property.1.eq_or_lt with e|e
    · rw [← e,sub_zero,one_mul,zero_mul,add_zero]
      exact v.property.1 i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (v.property.1 i).le)
        (mul_pos e (size_pos _))
  · intro i j hij hi hj
    let d := dist (v.val.1.1.val i) (v.val.1.1.val j)
    unfold widths mix
    rw [add_add_add_comm,← mul_add,← mul_add]
    exact (add_le_add (mul_le_mul_of_nonneg_left (v.property.2 i j hij) ha)
      (mul_le_mul_of_nonneg_left (size_bound _ hij hi hj) t.property.1)).trans
      (show (1 - t.val) * d + t.val * d ≤ d by rw [← add_mul,sub_add_cancel,one_mul])

def resize (t : I) (v : RawSquares r) : space r :=
  draw (restyle v.2.val.1 (widths t v.2))

lemma resize_cont : Continuous fun p : I × RawSquares r => resize p.1 p.2 := by
  apply prodSigma_cont
  intro n
  have ht : Continuous (fun p : I × Ordered r n => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun p : I × Ordered r n => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hw : Continuous (fun p : I × Ordered r n => widths p.1 p.2) :=
    continuous_pi fun i =>
      ((continuous_const.sub ht).mul ((continuous_apply i).comp hv.snd)).add
        (ht.mul (size_cont.comp hv.fst))
  exact restyle_cont hv.fst hw fun p => widths_sep p.1 p.2

lemma resize_set (t : I) (v : RawSquares r) : read (resize t v) =
    (fun x => (x.1,mix t (size v.2.val.1) x.2)) '' dataSet (reduce 1 v) := by
  unfold resize
  rw [read_restyle (widths_sep _ _)]
  ext p
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩

lemma resize_respects (t : I) : Function.FactorsThrough (resize (r := r) t) pack := by
  intro x y h
  have e : dataSet x = dataSet y := congrArg read h
  have k : support (centers x) = support (centers y) := by rw [forget,forget,e]
  have hs : size x.2.val.1 = size y.2.val.1 := size_eq k
  apply read_inj
  rw [resize_set,resize_set,reduce_set,reduce_set,hs,e]

lemma resize_zero (v : RawSquares r) : resize 0 v = pack (reduce 1 v) := by
  have e : widths 0 v.2 = v.2.val.2 := by funext i; simp [widths,mix]
  unfold resize
  rw [e]
  exact draw_pack (reduce 1 v)

lemma resize_one (v : RawSquares r) : resize 1 v = inflate (centers v) := by
  have e : widths 1 v.2 = fun _ => size v.2.val.1 := by funext i; simp [widths,mix]
  unfold resize
  rw [e]
  rfl

def nilSq (r : ℕ) : RawSquares r := ⟨0,expand (JamesApproximationSpec.empty r).2⟩

lemma reduce_zero (x : RawSquares r) : reduce 0 x = x := by
  have e {n : ℕ} (v : Ordered r n) : fadeSq 0 v = v := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl
    exact fade_zero _
  unfold reduce
  rw [e]

lemma reduce_nil (t : I) : pack (reduce t (nilSq r)) = (space r).point := by
  apply read_inj
  rw [empty_read]
  ext p
  exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun h => h.elim⟩

lemma resize_nil (t : I) : resize t (nilSq r) = (space r).point := by
  have h : dataSet (reduce 1 (nilSq r)) = ∅ :=
    (congrArg read (reduce_nil 1)).trans (empty_read _)
  apply read_inj
  rw [resize_set,h,image_empty,empty_read]

lemma square_motion {g : BasedMap (space r) (space r)}
    (e : ∀ x, g (pack x) = inflate (centers x)) :
    (BasedMap.id (space r)).hom.HomotopicRel g.hom {(space r).point} := by
  obtain ⟨H,h⟩ := descend (pack_quot (r := r)) (fun t x => pack (reduce t x))
    reduce_cont reduce_respects
  obtain ⟨K,k⟩ := descend (pack_quot (r := r)) resize resize_cont resize_respects
  let mid : C(space r,space r) := ⟨fun x => H (1,x),H.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  have hm (x) : mid (pack x) = pack (reduce 1 x) := h 1 x
  refine ContinuousMap.HomotopicRel.trans (g := mid)
    ⟨⟨⟨H,?_,fun _ => rfl⟩,?_⟩⟩ ⟨⟨⟨K,?_,?_⟩,?_⟩⟩
  · intro z
    obtain ⟨x,rfl⟩ := pack_quot.surjective z
    exact (h 0 x).trans (congrArg pack (reduce_zero x))
  · rintro t z (hz : z = _)
    subst z
    exact (h t (nilSq r)).trans (reduce_nil t)
  · intro z
    obtain ⟨x,rfl⟩ := pack_quot.surjective z
    exact (k 0 x).trans ((resize_zero x).trans (hm x).symm)
  · intro z
    obtain ⟨x,rfl⟩ := pack_quot.surjective z
    exact (k 1 x).trans ((resize_one x).trans (e x).symm)
  · rintro t z (hz : z = _)
    subst z
    exact (k t (nilSq r)).trans ((resize_nil t).trans
      ((reduce_nil 1).symm.trans (hm (nilSq r)).symm))

lemma trim_zero (x : RawPoints r) : trim 0 x = x := by
  have e : faded x.2 0 = x.2 := Prod.ext rfl (funext fun _ => fade_zero _)
  unfold trim
  rw [e]

lemma point_motion {C : BasedSpace.{0}} (q : RawPoints r → C)
    (hq : IsQuotientMap q) (he : q (JamesApproximationSpec.empty r) = C.point)
    (hf : ∀ u v, q u = q v ↔ support u = support v)
    {g : BasedMap C C} (e : ∀ x, g (q x) = q (trim 1 x)) :
    (BasedMap.id C).hom.HomotopicRel g.hom {C.point} := by
  have ht (t : I) : Function.FactorsThrough (fun x => q (trim t x)) q := by
    intro x y h
    apply (hf _ _).mpr
    rw [trim_set,trim_set,(hf x y).mp h]
  obtain ⟨H,h⟩ := descend hq (fun t x => q (trim t x)) (hq.continuous.comp trim_cont) ht
  refine ⟨⟨⟨H,?_,?_⟩,?_⟩⟩
  · intro z
    obtain ⟨x,rfl⟩ := hq.surjective z
    exact (h 0 x).trans (congrArg q (trim_zero x))
  · intro z
    obtain ⟨x,rfl⟩ := hq.surjective z
    exact (h 1 x).trans (e x).symm
  · rintro t z (hz : z = _)
    subst z
    change H (t,C.point) = C.point
    rw [← he,h]
    apply (hf _ _).mpr
    rw [trim_set,support_empty]
    simp

/-- All arities and deletion of individual labels, without passage to a telescope. -/
theorem center_equivalence {C : BasedSpace.{0}} (q : RawPoints r → C)
    (hq : IsQuotientMap q) (he : q (JamesApproximationSpec.empty r) = C.point)
    (hf : ∀ u v, q u = q v ↔ support u = support v) :
    ∃ (f : BasedMap (space r) C) (g : BasedMap C (space r)),
      (∀ x, f (pack x) = q (centers x)) ∧
      (BasedMap.id (space r)).hom.HomotopicRel (g.comp f).hom {(space r).point} ∧
      (BasedMap.id C).hom.HomotopicRel (f.comp g).hom {C.point} := by
  obtain ⟨f,_,ef⟩ := centerMap q hq he hf
  have h : Function.FactorsThrough inflate q := fun {x y} e =>
    inflate_eq ((hf x y).mp e)
  let g := Function.extend q inflate (fun _ => (space r).point)
  have eg (x) : g (q x) = inflate x := h.extend_apply _ x
  have cg : Continuous g := hq.continuous_iff.mpr
    (inflate_cont.congr (fun x => (eg x).symm))
  have bg : g C.point = (space r).point := by rw [← he,eg,inflate_empty]
  let G : BasedMap C (space r) := ⟨⟨g,cg⟩,bg⟩
  refine ⟨f,G,ef,square_motion ?_,point_motion q hq he hf ?_⟩
  · intro x
    exact (congrArg g (ef x)).trans (eg _)
  · intro x
    change f (g (q x)) = _
    rw [eg]
    obtain ⟨v,hv⟩ := pack_quot.surjective (inflate x)
    have hd : dataSet v = restyle x.2 (fun _ => size x.2) :=
      (congrArg read hv).trans (read_restyle (uniform_sep x.2))
    exact (congrArg f hv.symm).trans ((ef v).trans ((hf _ _).mpr (by
      rw [forget,hd,restyle_fst])))

abbrev Entry (r : ℕ) := ((ℝ × ℝ) × Sph r) × ℝ

def hit (s : Set (Entry r)) : Set (space r) :=
  {x | ∃ t ∈ read x, t ∈ s}

def entry (i : Fin n) (v : Ordered r n) : Entry r :=
  ((v.val.1.1.val i,v.val.1.2 i),v.val.2 i)

lemma hit_pre {s : Set (Entry r)} (h : ∀ t ∈ s, t.1.2 ≠ pole r) (n : ℕ) :
    Sigma.mk n ⁻¹' (pack ⁻¹' hit s) = ⋃ i : Fin n, entry i ⁻¹' s := by
  ext u
  constructor
  · rintro ⟨t,⟨i,_,rfl⟩,hi⟩
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact ⟨_,⟨i,h _ hi,rfl⟩,hi⟩

lemma entry_cont (i : Fin n) : Continuous (entry (r := r) i) := by
  have hc : Continuous (fun v : Ordered r n => v.val) := continuous_subtype_val
  exact (((continuous_apply i).comp (continuous_subtype_val.comp hc.fst.fst)).prodMk
    ((continuous_apply i).comp hc.fst.snd)).prodMk ((continuous_apply i).comp hc.snd)

lemma separate {x y : space r} (hne : ¬ read x ⊆ read y) :
    ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
  let : MetricSpace (Spaces.sphere r) := inferInstanceAs (MetricSpace (Sph r))
  obtain ⟨t,ht,hy⟩ := Set.not_subset.mp hne
  have ht' : t.1.2 ≠ pole r := by
    obtain ⟨u,rfl⟩ := pack_quot.surjective x
    obtain ⟨i,h,rfl⟩ := ht
    exact h
  have fy : (read y : Set (Entry r)).Finite := by
    obtain ⟨⟨n,u⟩,rfl⟩ := pack_quot.surjective y
    apply (finite_range (fun i => entry i u)).subset
    rintro _ ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩
  obtain ⟨s,hs,hc,hsub⟩ := exists_mem_nhds_isClosed_subset
    ((fy.isClosed.isOpen_compl.inter
      (isClosed_singleton.isOpen_compl.preimage continuous_fst.snd)).mem_nhds
        (show t ∈ (read y : Set (Entry r))ᶜ ∩ (fun p => p.1.2) ⁻¹' ({pole r}ᶜ) from ⟨hy,ht'⟩))
  refine ⟨hit (interior s),(hit s)ᶜ,?_,?_,⟨t,ht,mem_interior_iff_mem_nhds.mpr hs⟩,
    ?_,?_⟩
  · rw [← pack_quot.isOpen_preimage,isOpen_sigma_iff]
    intro n
    rw [hit_pre (fun _ h => (hsub (interior_subset h)).2)]
    exact isOpen_iUnion fun i => isOpen_interior.preimage (entry_cont i)
  · rw [isOpen_compl_iff]
    rw [(isQuotientMap_iff_isClosed.mp pack_quot).2,isClosed_sigma_iff]
    intro n
    rw [hit_pre (fun _ h => (hsub h).2)]
    exact isClosed_iUnion_of_finite fun i => hc.preimage (entry_cont i)
  · rintro ⟨z,hz,hzs⟩
    exact (hsub hzs).1 hz
  · apply Set.disjoint_left.mpr
    rintro z ⟨a,ha,has⟩ hz
    exact hz ⟨a,ha,interior_subset has⟩

lemma hausdorff (r : ℕ) : T2Space (space r) := by
  constructor
  intro x y h
  by_cases hx : read x ⊆ read y
  · obtain ⟨v,u,hv,hu,hy,hx',hd⟩ :=
      separate (show ¬ read y ⊆ read x from fun hy => h (read_inj (hx.antisymm hy)))
    exact ⟨u,v,hu,hv,hx',hy,hd.symm⟩
  exact separate hx

theorem spaceCG (r : ℕ) : IsCGWH (space r) := by
  let : MetricSpace (Spaces.sphere r) := inferInstanceAs (MetricSpace (Sph r))
  let : T2Space (space r) := hausdorff r
  exact ⟨uCompactlyGeneratedSpace_of_coinduced
    (pack_quot (r := r)).continuous rfl,weakHausdorff_of_t2 (A := space r)⟩

def centersIso {C : BasedSpace.{0}} (hc : IsCGWH C) (q : RawPoints r → C)
    (hq : IsQuotientMap q) (he : q (JamesApproximationSpec.empty r) = C.point)
    (hf : ∀ u v, q u = q v ↔ support u = support v) :
    specObj C hc ≅ specObj (space r) (spaceCG r) := by
  let X : Spaces.Objects := ⟨space r,spaceCG r⟩
  let Y : Spaces.Objects := ⟨C,hc⟩
  let E := center_equivalence q hq he hf
  let f := freeMap (X := X) (Y := Y) E.choose
  let g := freeMap (X := Y) (Y := X) E.choose_spec.choose
  refine ⟨L.map g,L.map f,?_,?_⟩
  · rw [← L.map_comp,← L.map_id]
    exact Whisker.free_eq (X := Y) (Y := Y) _ _ E.choose_spec.choose_spec.2.2.symm
  · rw [← L.map_comp,← L.map_id]
    exact Whisker.free_eq (X := X) (Y := X) _ _ E.choose_spec.choose_spec.2.1.symm

end Squares

section
open Squares
open JointGeometry.CellularSpectrum.Suspension
open Whisker
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {r n : ℕ}

def basepointData {X : BasedSpace.{0}} (d : X → ℝ) (hd : Continuous d)
    (hn : ∀ x, 0 ≤ d x) (hz : ∀ x, d x = 0 ↔ x = X.point)
    (H : C(I × X,X)) (start : ∀ x, H (0,x) = x) (fix : ∀ t, H (t,X.point) = X.point)
    (finish : ∀ x, d x ≤ 1/4 → H (1,x) = X.point) : BasepointNDR X where
  height := ⟨fun x => ⟨min 1 (4 * d x),le_min zero_le_one
    (mul_nonneg (by norm_num) (hn x)),min_le_left _ _⟩,
    (continuous_const.min (continuous_const.mul hd)).subtype_mk _⟩
  deform := H
  start := start
  fixed := fix
  height_zero x := by
    rw [← hz,Subtype.ext_iff]
    change min 1 (4 * d x) = 0 ↔ _
    constructor
    · intro e
      rcases min_choice (1 : ℝ) (4 * d x) with h|h <;> linarith
    · intro e
      simp [e]
  finish x h := by
    change min 1 (4 * d x) < 1 at h
    apply finish
    rcases min_lt_iff.mp h with h|h <;> linarith

def sphereNDR (r : ℕ) : BasepointNDR (Spaces.sphere r) :=
  basepointData (X := Spaces.sphere r) radius radius_cont (fun _ => norm_nonneg _)
    radius_zero ⟨fun p => fade p.1 p.2,fade_cont continuous_fst continuous_snd⟩
    fade_zero fade_pole (fun _ => fade_small)

def loopsNDR (r : ℕ) : BasepointNDR (loops r) := by
  refine basepointData (X := loops r) depth depth_cont (fun _ => dist_nonneg) depth_zero
    ⟨slide,slide_cont⟩ slide_zero ?_ ?_
  · intro t
    exact slide_end (t,(loops r).point) (by
      change 4 * depth (loops r).point ≤ t.val
      rw [(depth_zero _).mpr rfl,mul_zero]
      exact t.property.1)
  · intro x hx
    exact slide_end (1,x) (show 4 * depth x ≤ (1:ℝ) by linarith)

namespace Squares

def level (u : Tuple r n) : Option (Fin n) → ℝ
  | none => 0
  | some i => radius (u.2 i)

def height (u : RawPoints r) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (level u.2)

lemma height_cont : Continuous (height (r := r)) := by
  apply continuous_sigma_iff.mpr
  intro n
  have h (i : Option (Fin n)) : Continuous (fun u : Tuple r n => level u i) := by
    cases i with
    | none => exact continuous_const
    | some i => exact radiusAt i
  have hc := Continuous.finset_sup' (Finset.univ_nonempty (α := Option (Fin n)))
    (f := fun i (u : Tuple r n) => level u i) (fun i _ => h i)
  exact hc.congr (fun u => Finset.sup'_apply Finset.univ_nonempty
    (fun i (v : Tuple r n) => level v i) u)

lemma height_nn (u : RawPoints r) : 0 ≤ height u :=
  Finset.le_sup' (level u.2) (Finset.mem_univ none)

lemma height_ge (u : RawPoints r) (i : Fin u.1) : radius (u.2.2 i) ≤ height u :=
  Finset.le_sup' (level u.2) (Finset.mem_univ (some i))

lemma height_le {u v : RawPoints r} (h : support u ⊆ support v) : height u ≤ height v := by
  apply Finset.sup'_le
  rintro (_|i) _
  · exact height_nn _
  change radius (u.2.2 i) ≤ height v
  by_cases hi : u.2.2 i = pole r
  · rw [(radius_zero _).mpr hi]
    exact height_nn _
  obtain ⟨j,_,e⟩ := h (show (u.2.1.val i,u.2.2 i) ∈ support u from ⟨i,hi,rfl⟩)
  rw [← (Prod.mk.inj e).2]
  exact height_ge _ _

lemma height_eq {u v : RawPoints r} (h : support u = support v) : height u = height v :=
  le_antisymm (height_le h.le) (height_le h.ge)

lemma height_nil (r : ℕ) : height (centers (nilSq r)) = 0 := by
  apply le_antisymm _ (height_nn _)
  apply Finset.sup'_le
  rintro (_|i) _
  · exact le_rfl
  · exact Fin.elim0 i

def magnitude (r : ℕ) : C(space r,ℝ) := by
  have h : ∀ x y, (Setoid.ker (dataSet (r := r))).r x y →
      height (centers x) = height (centers y) := by
    intro x y e
    apply height_eq
    rw [Squares.forget,Squares.forget,show dataSet x = dataSet y from e]
  exact ⟨Quotient.lift (height ∘ centers) h,continuous_quot_lift _
    (height_cont.comp centers_quot.continuous)⟩

lemma magnitude_zero (v : space r) : magnitude r v = 0 ↔ v = (space r).point := by
  refine ⟨?_,fun e => by rw [e]; exact height_nil r⟩
  obtain ⟨x,rfl⟩ := pack_quot.surjective v
  intro h
  apply read_inj
  rw [empty_read]
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨i,hi,rfl⟩
  apply hi
  exact (radius_zero _).mp (le_antisymm ((height_ge (centers x) i).trans
    (show height (centers x) ≤ 0 from h.le)) (norm_nonneg _))

def squareNDR (r : ℕ) : BasepointNDR (space r) := by
  let existence := descend (pack_quot (r := r)) (fun t x => pack (reduce t x))
    reduce_cont reduce_respects
  let H := existence.choose
  have e (t : I) (x : RawSquares r) : H (t,pack x) = pack (reduce t x) :=
    existence.choose_spec t x
  refine basepointData (X := space r) (magnitude r) (magnitude r).continuous ?_
    magnitude_zero H ?_ ?_ ?_
  · intro v
    obtain ⟨x,rfl⟩ := pack_quot.surjective v
    exact height_nn (centers x)
  · intro v
    obtain ⟨x,rfl⟩ := pack_quot.surjective v
    rw [e,reduce_zero]
  · intro t
    exact (e t (nilSq r)).trans (reduce_nil t)
  · intro v
    obtain ⟨x,rfl⟩ := pack_quot.surjective v
    intro h
    rw [e]
    apply read_inj
    rw [empty_read]
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨i,hi,rfl⟩
    exact hi (fade_small ((height_ge (centers x) i).trans h))

end Squares
end

namespace Scan
open Whisker Squares Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {r n : ℕ}

abbrev Plane := ℝ × ℝ
abbrev Box := Plane × Set.Ioi (0 : ℝ)

def axes : Plane ≃ₜ Coord 2 :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane) (F := Coord 2)
    (by simp [Plane,Coord,Module.finrank_prod])).toHomeomorph

set_option synthInstance.maxHeartbeats 80000 in
def join (r : ℕ) : Plane × Coord r ≃ₜ Coord (r+2) :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane × Coord r) (F := Coord (r+2))
    (by simp [Plane,Coord,Module.finrank_prod,Nat.add_comm])).toHomeomorph

def affine : Box × Plane ≃ₜ Box × Plane where
  toFun p := (p.1,p.1.1 + p.1.2.val • p.2)
  invFun p := (p.1,p.1.2.val⁻¹ • (p.2 - p.1.1))
  left_inv p := Prod.ext rfl (by
    change p.1.2.val⁻¹ • (p.1.1 + p.1.2.val • p.2 - p.1.1) = p.2
    rw [add_sub_cancel_left,inv_smul_smul₀ p.1.2.property.ne'])
  right_inv p := Prod.ext rfl (by
    change p.1.1 + p.1.2.val • p.1.2.val⁻¹ • (p.2 - p.1.1) = p.2
    rw [smul_inv_smul₀ p.1.2.property.ne',add_sub_cancel])
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : Continuous fun p : Box × Plane => p.1.2.val :=
      continuous_subtype_val.comp continuous_fst.snd
    exact continuous_fst.prodMk ((h.inv₀ fun p => p.1.2.property.ne').smul
      (continuous_snd.sub continuous_fst.fst))

def disk (x : Plane) : Plane := (Homeomorph.unitBall x).val
def pos (b : Box) (x : Plane) := b.1 + b.2.val • disk x
def embed (r : ℕ) (p : Box × (Plane × Coord r)) : Box × (Sph 2 × Sph r) :=
  (p.1,finite 2 (axes (pos p.1 p.2.1)),finite r p.2.2)

lemma embed_open (r : ℕ) : IsOpenEmbedding (embed r) := by
  have hd : IsOpenEmbedding disk :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  have h : IsOpenEmbedding (fun p : Box × Plane => (p.1,finite 2 (axes (pos p.1 p.2)))) :=
    (IsOpenEmbedding.id.prodMap ((finite_open 2).comp axes.isOpenEmbedding)).comp
      (affine.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hd))
  exact (Homeomorph.prodAssoc Box (Sph 2) (Sph r)).isOpenEmbedding.comp
    ((h.prodMap (finite_open r)).comp (Homeomorph.prodAssoc Box Plane (Coord r)).symm.isOpenEmbedding)

def paint (r : ℕ) : Box × (Sph 2 × Sph r) → Sph (r+2) :=
  collapse (embed r) (finite (r+2) ∘ join r) (pole (r+2))


lemma paint_inside (b : Box) (x : Plane) (y : Coord r) :
    paint r (b,finite 2 (axes (pos b x)),finite r y) = finite (r+2) (join r (x,y)) :=
  collapse_in (k := finite (r+2) ∘ join r) (embed_open r) (b,x,y)

lemma pos_close (b : Box) (z : Plane) : dist (pos b z) b.1 < b.2.val := by
  have hd : ‖disk z‖ < 1 := mem_ball_zero_iff.mp (Homeomorph.unitBall z).property
  rw [dist_eq_norm,pos,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos b.2.property]
  exact mul_lt_of_lt_one_right b.2.property hd

lemma paint_live {b : Box} {x : Sph 2} {y : Sph r}
    (h : paint r (b,x,y) ≠ pole (r+2)) :
    y ≠ pole r ∧ x ≠ pole 2 ∧ ∃ z : Plane, finite 2 (axes z) = x ∧ dist z b.1 < b.2.val := by
  have he : (b,x,y) ∈ range (embed r) := by
    by_contra hn
    exact h (collapse_out hn)
  obtain ⟨⟨a,z,w⟩,e⟩ := he
  obtain ⟨rfl,eq⟩ := Prod.mk.inj e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨(finite_range _ _).mpr ⟨_,rfl⟩,(finite_range _ _).mpr ⟨_,rfl⟩,
    pos a z,rfl,?_⟩
  exact pos_close a z

lemma paint_cont (r : ℕ) : Continuous (paint r) :=
  collapse_cont (j := embed r) (k := finite (r+2) ∘ join r) (b := pole (r+2))
    (embed_open r) (fun _ _ => rfl)
    ((finite_open (r+2)).comp (join r).isOpenEmbedding) (compose_chart (join r))

def box (v : Ordered r n) (i : Fin n) : Box :=
  (v.val.1.1.val i,⟨v.val.2 i,v.property.1 i⟩)

def spot (i : Fin n) (p : Ordered r n × Sph 2) : Sph (r+2) :=
  paint r (box p.1 i,p.2,p.1.val.1.2 i)

lemma spot_cont (i : Fin n) : Continuous (spot (r := r) i) := by
  have hv : Continuous (fun p : Ordered r n × Sph 2 => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hb : Continuous (fun p : Ordered r n × Sph 2 => box p.1 i) :=
    ((continuous_apply i).comp (continuous_subtype_val.comp hv.fst.fst)).prodMk
      (((continuous_apply i).comp hv.snd).subtype_mk _)
  exact (paint_cont r).comp (hb.prodMk
    (continuous_snd.prodMk ((continuous_apply i).comp hv.fst.snd)))

lemma spot_unique (p : Ordered r n × Sph 2) (i j : Fin n)
    (hi : spot i p ≠ pole (r+2)) (hj : spot j p ≠ pole (r+2)) : i = j := by
  obtain ⟨_,_,x,hx,dx⟩ := paint_live hi
  obtain ⟨_,_,y,hy,dy⟩ := paint_live hj
  have e := axes.injective ((finite_open 2).injective (hx.trans hy.symm))
  subst y
  by_contra hn
  have hd := dist_triangle_left (box p.1 i).1 (box p.1 j).1 x
  exact (not_lt.mpr (p.1.property.2 i j hn)) (hd.trans_lt (add_lt_add dx dy))

def scene (r n : ℕ) : C(Ordered r n × Sph 2,Sph (r+2)) :=
  ⟨overlay (pole (r+2)) spot,overlay_cont spot_cont spot_unique⟩

lemma scene_from {x : Sph 2} {v : Ordered r n} (h : scene r n (v,x) ≠ pole (r+2)) :
    ∃ i, spot i (v,x) ≠ pole (r+2) ∧ scene r n (v,x) = spot i (v,x) :=
  overlay_from (b := pole (r+2)) (f := spot) (a := (v,x)) h

lemma scene_pole (v : Ordered r n) : scene r n (v,pole 2) = pole (r+2) := by
  by_contra h
  obtain ⟨i,hi,_⟩ := scene_from h
  exact (paint_live hi).2.1 rfl

lemma scene_other {m : ℕ} {v : Ordered r n} {w : Ordered r m}
    (e : dataSet ⟨n,v⟩ ⊆ dataSet ⟨m,w⟩) (x : Sph 2)
    (h : scene r n (v,x) ≠ pole (r+2)) :
    scene r n (v,x) = scene r m (w,x) := by
  obtain ⟨i,hi,ei⟩ := scene_from h
  have hv : entry i v ∈ dataSet ⟨n,v⟩ := ⟨i,(paint_live hi).1,rfl⟩
  obtain ⟨j,_,ej⟩ := e hv
  change entry j w = entry i v at ej
  obtain ⟨a,b⟩ := Prod.mk.inj ej
  obtain ⟨c,d⟩ := Prod.mk.inj a
  have eb : box w j = box v i := Prod.ext c (Subtype.ext b)
  have es : spot j (w,x) = spot i (v,x) :=
    congrArg (paint r) (Prod.ext eb (Prod.ext rfl d))
  have hj : spot j (w,x) ≠ pole (r+2) := es ▸ hi
  exact ei.trans (es.symm.trans (overlay_eq spot_unique hj).symm)

def raw (v : RawSquares r) : loops r :=
  show Whisker.Maps r from ⟨(scene r v.1).curry v.2,scene_pole _⟩

lemma raw_eq {u v : RawSquares r} (e : dataSet u = dataSet v) : raw u = raw v := by
  apply BasedMap.ext
  intro x
  change scene r u.1 (u.2,x) = scene r v.1 (v.2,x)
  by_cases h : scene r u.1 (u.2,x) = pole (r+2)
  · by_cases k : scene r v.1 (v.2,x) = pole (r+2)
    · exact h.trans k.symm
    exact (scene_other e.ge x k).symm
  exact scene_other e.le x h

open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

lemma raw_cont : Continuous (raw (r := r)) := by
  let : MetricSpace (Spaces.sphere r) := inferInstanceAs (MetricSpace (Sph r))
  let t := TopologicalSpace.induced (@BasedMap.hom (Spaces.sphere 2) (Spaces.sphere (r+2)))
    (inferInstance : TopologicalSpace C(Sph 2,Sph (r+2)))
  apply @intoK.{0} (RawSquares r) (Whisker.Maps r) _ t _ raw
  apply continuous_induced_rng.mpr
  exact continuous_sigma_iff.mpr fun n => (scene r n).curry.continuous

def scan (r : ℕ) : BasedMap (space r) (loops r) := by
  have h : ∀ a b, (Setoid.ker (dataSet (r := r))).r a b → raw a = raw b :=
    fun _ _ e => raw_eq e
  refine ⟨⟨Quotient.lift raw h,continuous_quot_lift _ raw_cont⟩,?_⟩
  apply BasedMap.ext
  intro x
  change scene r 0 ((nilSq r).2,x) = pole (r+2)
  by_contra e
  obtain ⟨i,_⟩ := scene_from e
  exact Fin.elim0 i

lemma scan_inside (v : Ordered r n) (i : Fin n) (y : Coord r)
    (hy : v.val.1.2 i = finite r y) (z : Plane) :
    Whisker.forget (scan r (pack ⟨n,v⟩)) (finite 2 (axes (pos (box v i) z))) =
      finite (r+2) (join r (z,y)) := by
  let p := (v,finite 2 (axes (pos (box v i) z)))
  have h : spot i p = finite (r+2) (join r (z,y)) := by
    change paint r (box v i,p.2,v.val.1.2 i) = _
    rw [hy]
    exact paint_inside _ _ _
  have hn : spot i p ≠ pole (r+2) := (finite_range _ _).mpr ⟨_,h.symm⟩
  exact (overlay_eq spot_unique hn).trans h

lemma scan_outside (v : Ordered r n) (x : Plane)
    (h : ∀ i, v.val.1.2 i ≠ pole r → (box v i).2.val ≤ dist x (box v i).1) :
    Whisker.forget (scan r (pack ⟨n,v⟩)) (finite 2 (axes x)) = pole (r+2) := by
  change scene r n (v,finite 2 (axes x)) = _
  by_contra hn
  obtain ⟨i,hi,_⟩ := scene_from hn
  obtain ⟨hy,_,z,hz,d⟩ := paint_live hi
  have e : z = x := axes.injective ((finite_open 2).injective hz)
  subst z
  exact not_lt.mpr (h i hy) d

def source (r : ℕ) : Plane × Coord r → Sph 2 × Sph r :=
  Prod.map (finite 2 ∘ axes) (finite r)

lemma source_open (r : ℕ) : IsOpenEmbedding (source r) :=
  ((finite_open 2).comp axes.isOpenEmbedding).prodMap (finite_open r)

def tensor (r : ℕ) (p : Sph 2 × Sph r) : Sph (r+2) :=
  collapse (Prod.map (@id Unit) (source r)) (finite (r+2) ∘ join r) (pole (r+2)) ((),p)

lemma tensor_cont (r : ℕ) : Continuous (tensor r) := by
  have h := collapse_cont (j := Prod.map (@id Unit) (source r))
    (k := finite (r+2) ∘ join r) (b := pole (r+2))
    (IsOpenEmbedding.id.prodMap (source_open r)) (fun _ _ => rfl)
    ((finite_open (r+2)).comp (join r).isOpenEmbedding) (compose_chart (join r))
  exact h.comp (continuous_const.prodMk continuous_id)

lemma tensor_source (v : Plane × Coord r) :
    tensor r (source r v) = finite (r+2) (join r v) :=
  collapse_in (j := Prod.map (@id Unit) (source r))
    (k := finite (r+2) ∘ join r) (b := pole (r+2))
    (IsOpenEmbedding.id.prodMap (source_open r)) ((),v)

def axesSet (p : Sph 2 × Sph r) := p.1 = pole 2 ∨ p.2 = pole r

lemma source_iff (p : Sph 2 × Sph r) : p ∈ range (source r) ↔ ¬ axesSet p := by
  constructor
  · rintro ⟨v,rfl⟩ h
    exact h.elim ((finite_range _ _).mpr ⟨_,rfl⟩) ((finite_range _ _).mpr ⟨_,rfl⟩)
  intro h
  obtain ⟨x,ex⟩ := (finite_range _ p.1).mp (fun e => h (Or.inl e))
  obtain ⟨y,ey⟩ := (finite_range _ p.2).mp (fun e => h (Or.inr e))
  exact ⟨(axes.symm x,y),Prod.ext ((congrArg (finite 2) (axes.apply_symm_apply x)).trans ex) ey⟩

lemma tensor_pole (p : Sph 2 × Sph r) : tensor r p = pole (r+2) ↔ axesSet p := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨v,rfl⟩ := (source_iff _).mpr hn
    rw [tensor_source] at h
    exact (finite_range _ _).mpr ⟨_,rfl⟩ h
  · intro h
    unfold tensor
    apply collapse_out
    rintro ⟨v,e⟩
    exact (source_iff _).mp ⟨v.2,congrArg Prod.snd e⟩ h

abbrev productSphere (r : ℕ) := smash (Spaces.sphere 2) (Spaces.sphere r)
def smashPair (p : Sph 2 × Sph r) : productSphere r := Quot.mk (collapseRel axesSet) p

lemma smashPair_quot (r : ℕ) : IsQuotientMap (smashPair (r := r)) := by
  let t : TopologicalSpace (Sph 2 × Sph r) := inferInstance
  have h : IsQuotientMap (X := Sph 2 × Sph r) (Y := Spaces.product (Spaces.sphere 2)
      (Spaces.sphere r)) id := by
    change @IsQuotientMap (Sph 2 × Sph r) _ t
      (@TopologicalSpace.compactlyGenerated.{0} _ t) id
    rw [← eq_compactlyGenerated]
    exact .id
  exact (show IsQuotientMap (X := Spaces.product (Spaces.sphere 2) (Spaces.sphere r))
    (Y := productSphere r) (Quot.mk (collapseRel (axesSet (r := r)))) from
      isQuotientMap_quot_mk).comp h

def sphereMap (r : ℕ) : productSphere r → Sph (r+2) :=
  Quot.lift (tensor r) (fun p q h => ((tensor_pole p).mpr h.1).trans
    ((tensor_pole q).mpr h.2).symm)

lemma sphereMap_bij (r : ℕ) : Function.Bijective (sphereMap r) := by
  constructor
  · intro a b
    obtain ⟨p,rfl⟩ := (smashPair_quot r).surjective a
    obtain ⟨q,rfl⟩ := (smashPair_quot r).surjective b
    intro h
    change tensor r p = tensor r q at h
    by_cases hp : axesSet p
    · exact Quot.sound ⟨hp,(tensor_pole q).mp (h.symm.trans ((tensor_pole p).mpr hp))⟩
    have hq : ¬ axesSet q := fun e => hp ((tensor_pole p).mp (h.trans ((tensor_pole q).mpr e)))
    obtain ⟨u,rfl⟩ := (source_iff p).mpr hp
    obtain ⟨v,rfl⟩ := (source_iff q).mpr hq
    rw [tensor_source,tensor_source] at h
    exact congrArg (smashPair ∘ source r) ((join r).injective ((finite_open _).injective h))
  · intro y
    by_cases hy : y = pole (r+2)
    · exact ⟨smashPair (pole 2,pole r),((tensor_pole _).mpr (Or.inl rfl)).trans hy.symm⟩
    obtain ⟨v,h⟩ := compose_chart (join r) y hy
    exact ⟨smashPair (source r v),(tensor_source v).trans h⟩

def sphereHomeo (r : ℕ) : productSphere r ≃ₜ Sph (r+2) := by
  let : CompactSpace (productSphere r) :=
    (smashPair_quot r).surjective.compactSpace (smashPair_quot r).continuous
  have hc : Continuous (sphereMap r) := (smashPair_quot r).continuous_iff.mpr (tensor_cont r)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (sphereMap_bij r)) hc

lemma sphereHomeo_point (r : ℕ) :
    sphereHomeo r (productSphere r).point = pole (r+2) :=
  (tensor_pole (pole 2,pole r)).mpr (Or.inl rfl)

/-- Evaluation inside any chosen square is the unit of the sphere smash
construction in its own coordinates, also for a deleted label. -/
theorem scan_square (v : Ordered r n) (i : Fin n) (z : Plane) :
    Whisker.forget (scan r (pack ⟨n,v⟩)) (finite 2 (axes (pos (box v i) z))) =
      sphereHomeo r (smashPair (finite 2 (axes z),v.val.1.2 i)) := by
  by_cases h : v.val.1.2 i = pole r
  · have out : ∀ j, v.val.1.2 j ≠ pole r →
        (box v j).2.val ≤ dist (pos (box v i) z) (box v j).1 := by
      intro j hj
      have hn : i ≠ j := by rintro rfl; exact hj h
      have hd := dist_triangle_left (box v i).1 (box v j).1 (pos (box v i) z)
      have le : (box v i).2.val + (box v j).2.val ≤ dist (box v i).1 (box v j).1 :=
        v.property.2 i j hn
      linarith [pos_close (box v i) z]
    rw [scan_outside v _ out]
    exact ((tensor_pole (finite 2 (axes z),v.val.1.2 i)).mpr (Or.inr h)).symm
  obtain ⟨w,hw⟩ := (finite_range r _).mp h
  rw [scan_inside v i w hw.symm,← hw]
  exact (tensor_source (z,w)).symm

def comparison (r : ℕ) :=
  L.map (freeMap (X := ⟨space r,spaceCG r⟩) (Y := ⟨loops r,Whisker.loopsCG r⟩) (scan r))

end Scan

/-- Reduction to the action of the explicit scan on stable stems. -/
theorem assemble (h : ∀ r : ℕ, 1 ≤ r → Connectivity.Tests (Scan.comparison r)) :
    JamesApproximationSpec.result := by
  intro a r hr C hc q hq he hf hl hp
  have : IsIso (Scan.comparison r) := Connectivity.detect _ (h r hr)
  obtain ⟨hw,k⟩ := disjointSummand r hl hp
  exact k _ (Squares.centersIso hc q hq he hf ≪≫ asIso (Scan.comparison r) ≪≫ Whisker.stable r hw)

end IndexGeometry.TOP05.JamesApproximation

noncomputable section
open CategoryTheory Topology Set
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesApproximation.May
open KTheoryFoundations.Topology
open KTheoryFoundations.QuasifibrationExcisionSpec
open private homotopyEquivalence_isWeakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open private homeomorph_isWeakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CartesianDiagramFibers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {E B D A : Type} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace D] [TopologicalSpace A]

lemma transfer {p : C(E,B)} {q : C(D,A)} (f : C(E,D)) (g : C(B,A))
    (h : ∀ x, q (f x) = g (p x)) (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g)
    (ht : ∀ y, IsWeakEquivalence (fiberAction f g h y)) (hq : IsQuasifibration q) :
    IsQuasifibration p := by
  let s : CommSq (TopCat.ofHom f) (TopCat.ofHom p) (TopCat.ofHom q) (TopCat.ofHom g) :=
    ⟨by ext x : 1; exact h x⟩
  exact isQuasifibration_of_weakEquivalenceSquare s hf hg ht hq

lemma fiber_comparison {p : C(E,B)} {q : C(D,A)} (f : C(E,D)) (g : C(B,A))
    (h : ∀ x, q (f x) = g (p x)) (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g)
    (hp : IsQuasifibration p) (hq : IsQuasifibration q) (y : B) :
    IsWeakEquivalence (fiberAction f g h y) := by
  let s : CommSq (TopCat.ofHom f) (TopCat.ofHom p) (TopCat.ofHom q) (TopCat.ofHom g) :=
    ⟨by ext x : 1; exact h x⟩
  exact (squareFiberMap_weakEquivalence_iff s y hp hq).mp
    (KTheoryFoundations.CoherentDiagramRestriction.isHomotopyCartesian_of_weakEquivalences s hf hg y)

lemma constantBase (p : C(E,B)) [Subsingleton B] : IsQuasifibration p := by
  apply isQuasifibration_of_hasHomotopyLifting
  intro T _ b H _
  exact ⟨b.comp ContinuousMap.snd,fun _ => rfl,fun _ _ => Subsingleton.elim _ _⟩

lemma product (B F : Type) [TopologicalSpace B] [TopologicalSpace F] :
    IsQuasifibration (ContinuousMap.fst : C(B × F,B)) := by
  apply isQuasifibration_of_hasHomotopyLifting
  intro T _ b H h
  exact ⟨H.prodMk ((ContinuousMap.snd.comp b).comp ContinuousMap.snd),fun x => Prod.ext (h x).symm rfl,
    fun _ _ => rfl⟩

def OverHomotopy.restrict {p : C(E,B)} {f : C(E,E)} (h : OverHomotopy p f)
    (y : B) {k : C(StrictFiber p y,StrictFiber p y)} (hk : ∀ x, (k x).val = f x.val) :
    k.Homotopy (ContinuousMap.id _) where
  toFun z := ⟨h.H (z.1,z.2.val),(h.vertical _ _).trans z.2.property⟩
  continuous_toFun := (h.H.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left _ := Subtype.ext ((h.H.apply_zero _).trans (hk _).symm)
  map_one_left _ := Subtype.ext (h.H.apply_one _)

theorem Trivialization.quasi {p : C(E,B)} (t : Trivialization p A) : IsQuasifibration p := by
  let q : C(B × A,B) := ContinuousMap.fst
  let f := p.prodMk t.coord
  let e : ContinuousMap.HomotopyEquiv E (B × A) :=
    ⟨f,t.back,⟨t.left.H⟩,⟨t.right.H⟩⟩
  have h : ∀ x, q (f x) = ContinuousMap.id B (p x) := fun _ => rfl
  apply transfer f (ContinuousMap.id B) h (homotopyEquivalence_isWeakEquivalence e)
    (homeomorph_isWeakEquivalence (Homeomorph.refl B)) _ (product B A)
  intro y
  let a := fiberAction f (ContinuousMap.id B) h y
  let b := fiberAction (p := q) (q := p) t.back (ContinuousMap.id B) t.vertical y
  let d : ContinuousMap.HomotopyEquiv (StrictFiber p y) (StrictFiber q y) :=
    ⟨a,b,⟨t.left.restrict y (k := b.comp a) (fun _ => rfl)⟩,
      ⟨t.right.restrict y (k := a.comp b) (fun _ => rfl)⟩⟩
  exact homotopyEquivalence_isWeakEquivalence d

lemma Retraction.weak (h : Retraction E D) : IsWeakEquivalence h.retract :=
  homotopyEquivalence_isWeakEquivalence
    (⟨h.retract,h.incl,h.deform,h.old⟩ : ContinuousMap.HomotopyEquiv E D)

lemma Collar.quasi {p : C(E,B)} {q : C(D,A)} (c : Collar p q)
    (h : IsQuasifibration q) : IsQuasifibration p :=
  transfer _ _ c.covers c.total.weak c.base.weak c.fiber h

structure Step (p : C(E,B)) (q : C(D,A)) where
  U : Set B
  V : Set B
  openU : IsOpen U
  openV : IsOpen V
  cover : U ∪ V = univ
  collar : Collar (restrictProjection p U) q
  fresh : ∀ W : Set B, IsOpen W → W ⊆ V → IsQuasifibration (restrictProjection p W)

lemma Step.quasi {p : C(E,B)} {q : C(D,A)} (s : Step p q)
    (h : IsQuasifibration q) : IsQuasifibration p :=
  KTheoryFoundations.Homotopy.isQuasifibration_of_openCover p s.U s.V s.openU s.openV
    s.cover (s.collar.quasi h) (s.fresh s.V s.openV (Subset.refl _))
      (s.fresh _ (s.openU.inter s.openV) inter_subset_right)

theorem filtered (p : C(E,B)) (F : ℕ → Set B)
    (compact : ∀ K : Set B, IsCompact K → ∃ n, K ⊆ F n)
    (zero : Subsingleton (F 0))
    (step : ∀ n, Step (restrictProjection p (F (n+1))) (restrictProjection p (F n))) :
    IsQuasifibration p := by
  apply isQuasifibration_of_compactSupport p F compact
  intro n
  induction n with
  | zero => exact constantBase _
  | succ n ih => exact (step n).quasi ih

theorem bounded [T1Space B] {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
    {q : (Σ n, X n) → B} (hq : IsQuotientMap q) {F : ℕ → Set B}
    (mono : Monotone F) (stage : ∀ n x, q ⟨n,x⟩ ∈ F n)
    (K : Set B) (hk : IsCompact K) : ∃ n, K ⊆ F n := by
  by_contra! bad
  choose x hx hbad using fun n => not_subset.mp (bad n)
  let T (i : ℕ) := x '' Ici i
  have closed (i : ℕ) : IsClosed (T i) := by
    rw [(isQuotientMap_iff_isClosed.mp hq).2,isClosed_sigma_iff]
    intro m
    have eq : Sigma.mk m ⁻¹' (q ⁻¹' T i) = (q ∘ Sigma.mk m) ⁻¹' (x '' Ico i m) := by
      ext a
      constructor
      · rintro ⟨j,hj,e⟩
        exact ⟨j,⟨hj,lt_of_not_ge fun h => hbad j (e.symm ▸ mono h (stage m a))⟩,e⟩
      · rintro ⟨j,hj,e⟩
        exact ⟨j,hj.1,e⟩
    rw [eq]
    exact ((finite_Ico i m).image x).isClosed.preimage
      (hq.continuous.comp continuous_sigmaMk)
  have dis : Disjoint K (⋂ i, T i) := by
    apply disjoint_left.mpr
    intro y _ hy
    obtain ⟨⟨m,a⟩,rfl⟩ := hq.surjective y
    obtain ⟨j,hj,e⟩ := mem_iInter.mp hy m
    exact hbad j (e.symm ▸ mono hj (stage m a))
  obtain ⟨i,hi⟩ := hk.elim_directed_family_closed T closed dis
    (fun i j => ⟨max i j,image_mono (Ici_subset_Ici.mpr (le_max_left _ _)),
      image_mono (Ici_subset_Ici.mpr (le_max_right _ _))⟩)
  exact disjoint_left.mp hi (hx i) ⟨i,mem_Ici.mpr le_rfl,rfl⟩

open KTheoryFoundations.Homotopy hiding IsQuasifibration StrictFiber
open private concatenatePathFamilies pathConcatenationValue_zero pathConcatenationValue_one
  pathConcatenationValue_stationary from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationExcision

abbrev Paths (y : B) := {γ : C(I,B) // γ 0 = y}

def endpoint (y : B) : C(Paths y,B) :=
  ⟨fun γ => γ.val 1,by fun_prop⟩

theorem endpoint_quasi (y : B) : IsQuasifibration (endpoint y) := by
  apply isQuasifibration_of_hasHomotopyLifting
  intro T _ b H h
  let γ : C(I × T,C(I,B)) := ⟨fun z => (b z.2).val,by fun_prop⟩
  let η : C(I × T,C(I,B)) :=
    (⟨fun z => H (z.1.1*z.2,z.1.2),by fun_prop⟩ : C((I × T) × I,B)).curry
  have start (z : I × T) : γ z 1 = η z 0 := by
    change endpoint y (b z.2) = H (z.1*0,z.2)
    rw [mul_zero,h]
  have stat (z : I × T) (hz : z.1 = 0) (t : I) : η z t = η z 0 := by
    change H (z.1*t,z.2) = H (z.1*0,z.2)
    rw [hz,zero_mul,zero_mul]
  let L := concatenatePathFamilies γ η ContinuousMap.fst start stat
  have init (z : I × T) : L z 0 = y :=
    (pathConcatenationValue_zero (γ z) (η z) z.1).trans (b z.2).property
  refine ⟨⟨fun z => ⟨L z,init z⟩,L.continuous.subtype_mk _⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    ext t
    exact pathConcatenationValue_stationary (γ (0,x)) (η (0,x)) t
  · intro t x
    refine (pathConcatenationValue_one (γ (t,x)) (η (t,x)) t
      (fun ht => (stat (t,x) ht 1).trans (start _).symm)).trans ?_
    change H (t*1,x) = H (t,x)
    rw [mul_one]

def endFiber (y : B) : StrictFiber (endpoint y) y ≃ₜ Path y y where
  toFun u := ⟨u.val.val,u.val.property,u.property⟩
  invFun γ := ⟨⟨γ.toContinuousMap,γ.source⟩,γ.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr
    (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := (continuous_induced_dom.subtype_mk _).subtype_mk _

def basePath (y : B) : Paths y := ⟨ContinuousMap.const _ y,rfl⟩

def shorten (y : B) : C(I × Paths y,C(I,B)) :=
  (⟨fun z => z.1.2.val (z.1.1*z.2),by fun_prop⟩ : C((I × Paths y) × I,B)).curry

lemma shorten_zero (y : B) (z : I × Paths y) : shorten y z 0 = y := by
  change z.2.val (z.1*0) = y
  rw [mul_zero,z.2.property]

def contractPaths (y : B) :
    (ContinuousMap.const _ (basePath y)).Homotopy (ContinuousMap.id (Paths y)) where
  toFun z := ⟨(shorten y) z,shorten_zero y z⟩
  continuous_toFun := (shorten y).continuous.subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    ext t
    change x.val (0*t) = y
    rw [zero_mul,x.property]
  map_one_left x := by
    apply Subtype.ext
    ext t
    change x.val (1*t) = x.val t
    rw [one_mul]

open KTheoryFoundations.CoherentDiagramRestriction
open private isWeakEquivalence_comp from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentDiagramRestriction

/-- A quasifibration with a pointed contraction of its total space. -/
structure Resolution (p : C(E,B)) (b : B) where
  quasi : IsQuasifibration p
  e : StrictFiber p b
  H : (ContinuousMap.const E e.val).Homotopy (ContinuousMap.id E)
  fixed : ∀ t, H (t,e.val) = e.val

namespace Resolution
variable {p : C(E,B)} {b : B} (R : Resolution p b) (g : C(B,A))
def track : C(E,C(I,A)) :=
  (⟨fun z => g (p (R.H (z.2,z.1))),by fun_prop⟩ : C(E × I,A)).curry

lemma track_zero (x : E) : R.track g x 0 = g b := by
  change g (p (R.H (0,x))) = g b
  rw [R.H.apply_zero,ContinuousMap.const_apply,R.e.property]

def lift : C(E,Paths (g b)) where
  toFun x := ⟨R.track g x,R.track_zero g x⟩
  continuous_toFun := (R.track g).continuous.subtype_mk _

lemma lift_base : R.lift g R.e.val = basePath (g b) := by
  apply Subtype.ext
  ext t
  change g (p (R.H (t,R.e.val))) = g b
  rw [R.fixed,R.e.property]

lemma coversMap (x : E) : endpoint (g b) (R.lift g x) = g (p x) := by
  change g (p (R.H (1,x))) = g (p x)
  rw [R.H.apply_one]
  rfl

lemma lift_weak : IsWeakEquivalence (R.lift g) := by
  let k : ContinuousMap.HomotopyEquiv E (Paths (g b)) :=
    ⟨R.lift g,ContinuousMap.const _ R.e.val,⟨R.H⟩,by
      change (ContinuousMap.const _ (R.lift g R.e.val)).Homotopic _
      rw [R.lift_base]
      exact ⟨contractPaths _⟩⟩
  exact homotopyEquivalence_isWeakEquivalence k

def compare : C(StrictFiber p b,Path (g b) (g b)) :=
  (⟨endFiber (g b),(endFiber _).continuous⟩ : C(_,Path (g b) (g b))).comp (fiberAction (p := p) (R.lift g) g (R.coversMap g) b)

lemma compare_base : R.compare g R.e = Path.refl (g b) := by
  ext t
  change g (p (R.H (t,R.e.val))) = g b
  rw [R.fixed,R.e.property]

theorem compare_weak (hg : IsWeakEquivalence g) : IsWeakEquivalence (R.compare g) :=
  isWeakEquivalence_comp _ _ (fiber_comparison (p := p) (R.lift g) g (R.coversMap g)
    (R.lift_weak g) hg R.quasi (endpoint_quasi _) b) (homeomorph_isWeakEquivalence (endFiber _))

end Resolution

abbrev DoubleLoop (a : A) := Path (Path.refl a) (Path.refl a)

/-- Iterate the comparison with a change of model between the two stages. -/
theorem twice {p : C(E,B)} {q : C(D,A)} {b : B} {a : A}
    (R : Resolution p b) (S : Resolution q a)
    (k : C(B,StrictFiber q a)) (hk : IsWeakEquivalence k) (hb : k b = S.e) :
    ∃ f : C(StrictFiber p b,DoubleLoop a), IsWeakEquivalence f ∧
      f R.e = Path.refl (Path.refl a) := by
  let g : C(B,Path a a) := (S.compare (ContinuousMap.id A)).comp k
  have hg : IsWeakEquivalence g := isWeakEquivalence_comp _ _ hk
    (S.compare_weak _ (homeomorph_isWeakEquivalence (Homeomorph.refl A)))
  have h : g b = Path.refl a := by
    change S.compare _ (k b) = _
    rw [hb,S.compare_base]
    rfl
  unfold DoubleLoop
  rw [← h]
  exact ⟨R.compare g,R.compare_weak g hg,R.compare_base g⟩

end IndexGeometry.TOP05.JamesApproximation.May

namespace IndexGeometry.TOP05.JamesApproximation.Squares

def stage (r n : ℕ) : Set (space r) := pack '' {u : RawSquares r | u.1 ≤ n}

lemma compact_stage {r : ℕ} (K : Set (space r)) (hk : IsCompact K) :
    ∃ n, K ⊆ stage r n := by
  let := hausdorff r
  exact May.bounded pack_quot (F := stage r)
    (fun _ _ h => image_mono (fun _ hu => le_trans hu h))
    (fun n x => ⟨⟨n,x⟩,Nat.le_refl n,rfl⟩) K hk

lemma stage_zero (r : ℕ) : stage r 0 = {(space r).point} := by
  ext x
  constructor
  · rintro ⟨⟨m,u⟩,hm,rfl⟩
    obtain rfl := Nat.eq_zero_of_le_zero (show m ≤ 0 from hm)
    apply read_inj
    rw [empty_read]
    ext t
    exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun h => h.elim⟩
  · rintro rfl
    exact ⟨⟨0,expand (JamesApproximationSpec.empty r).2⟩,Nat.le_refl 0,rfl⟩

end IndexGeometry.TOP05.JamesApproximation.Squares

namespace IndexGeometry.TOP05.JamesApproximation.Rectangles
open JointGeometry.Spectra.Specs JamesApproximationSpec
variable {r n : ℕ}

def duplicate (v : Squares.Ordered r n) : Ordered r n :=
  ⟨(v.val.1,fun i => (v.val.2 i,v.val.2 i)),fun i => ⟨v.property.1 i,v.property.1 i⟩,
    fun i j hij => le_max_iff.mp (v.property.2 i j hij)⟩

def radius (w : ℝ × ℝ) := min w.1 w.2

def shrink (v : Ordered r n) : Squares.Ordered r n :=
  ⟨(v.val.1,radius ∘ v.val.2),fun i => lt_min (v.property.1 i).1 (v.property.1 i).2,by
    intro i j hij
    rcases v.property.2 i j hij with h|h
    · exact le_max_of_le_left ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans h)
    · exact le_max_of_le_right ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans h)⟩

def inc (u : Squares.RawSquares r) : Raw r := ⟨u.1,duplicate u.2⟩
def cut (u : Raw r) : Squares.RawSquares r := ⟨u.1,shrink u.2⟩

lemma inc_graph (u : Squares.RawSquares r) :
    graph (inc u) = (fun z => (z.1,(z.2,z.2))) '' Squares.dataSet u := by
  ext x
  exact ⟨fun ⟨i,h,e⟩ => ⟨_,⟨i,h,rfl⟩,e⟩,fun ⟨_,⟨i,h,rfl⟩,e⟩ => ⟨i,h,e⟩⟩

lemma cut_graph (u : Raw r) :
    Squares.dataSet (cut u) = (fun z => (z.1,radius z.2)) '' graph u := by
  ext x
  exact ⟨fun ⟨i,h,e⟩ => ⟨_,⟨i,h,rfl⟩,e⟩,fun ⟨_,⟨i,h,rfl⟩,e⟩ => ⟨i,h,e⟩⟩

def includeSquares : C(Squares.space r, Space r) where
  toFun := Quotient.lift (pack ∘ inc) (fun u v h => Quotient.sound
    (show graph (inc u) = graph (inc v) by rw [inc_graph,inc_graph,show Squares.dataSet u = _ from h]))
  continuous_toFun := by
    apply Squares.pack_quot.continuous_iff.mpr
    apply pack_quot.continuous.comp (f := inc)
    apply continuous_sigma_iff.mpr
    intro n
    apply continuous_sigmaMk.comp (f := duplicate)
    unfold duplicate
    fun_prop

def project : C(Space r,Squares.space r) where
  toFun := Quotient.lift (Squares.pack ∘ cut) (fun u v h => Quotient.sound
    (show Squares.dataSet (cut u) = Squares.dataSet (cut v) by
      rw [cut_graph,cut_graph,show graph u = graph v from h]))
  continuous_toFun := by
    apply pack_quot.continuous_iff.mpr
    apply Squares.pack_quot.continuous.comp (f := cut)
    apply continuous_sigma_iff.mpr
    intro n
    apply continuous_sigmaMk.comp (f := shrink)
    unfold shrink radius
    simp only [Function.comp_def]
    fun_prop

lemma left : (project (r := r)).comp includeSquares = ContinuousMap.id _ := by
  ext x : 1
  obtain ⟨⟨n,u⟩,rfl⟩ := Squares.pack_quot.surjective x
  change Squares.pack ⟨n,shrink (duplicate u)⟩ = Squares.pack ⟨n,u⟩
  have h : shrink (duplicate u) = u := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    exact min_self _
  rw [h]

def mix (t : I) (w : ℝ × ℝ) : ℝ × ℝ :=
  (radius w + t.val * (w.1 - radius w),radius w + t.val * (w.2 - radius w))

lemma mix_bounds (t : I) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 < a + t.val * (b-a) ∧ a + t.val * (b-a) ≤ b := by
  constructor
  · exact add_pos_of_pos_of_nonneg ha (mul_nonneg t.property.1 (sub_nonneg.mpr hab))
  · linarith [mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr hab)]

lemma mix_fits (t : I) (v : Ordered r n) : Fits v.val.1 (mix t ∘ v.val.2) := by
  have pos (i : Fin n) : 0 < radius (v.val.2 i) :=
    lt_min (v.property.1 i).1 (v.property.1 i).2
  have horiz (i : Fin n) := mix_bounds t (pos i) (min_le_left _ _)
  have vert (i : Fin n) := mix_bounds t (pos i) (min_le_right _ _)
  refine ⟨fun i => ⟨(horiz i).1,(vert i).1⟩,?_⟩
  intro i j hij
  exact (v.property.2 i j hij).imp ((add_le_add (horiz i).2 (horiz j).2).trans)
    ((add_le_add (vert i).2 (vert j).2).trans)

def reshape (t : I) (v : Ordered r n) : Ordered r n :=
  ⟨(v.val.1,mix t ∘ v.val.2),mix_fits t v⟩

def deform (t : I) (u : Raw r) : Raw r := ⟨u.1,reshape t u.2⟩

lemma deform_graph (t : I) (u : Raw r) :
    graph (deform t u) = (fun z => (z.1,mix t z.2)) '' graph u := by
  ext x
  exact ⟨fun ⟨i,h,e⟩ => ⟨_,⟨i,h,rfl⟩,e⟩,fun ⟨_,⟨i,h,rfl⟩,e⟩ => ⟨i,h,e⟩⟩

lemma deform_cont : Continuous fun z : I × Raw r => pack (deform z.1 z.2) := by
  apply Squares.prodSigma_cont
  intro n
  apply pack_quot.continuous.comp (f := fun z : I × Ordered r n => ⟨n,reshape z.1 z.2⟩)
  apply continuous_sigmaMk.comp (f := fun z : I × Ordered r n => reshape z.1 z.2)
  unfold reshape mix radius
  simp only [Function.comp_def]
  fun_prop

def emptyRect (r : ℕ) : Space r := includeSquares (Squares.space r).point

lemma strong :
    ∃ H : (includeSquares.comp project).Homotopy (ContinuousMap.id (Space r)),
      ∀ t x, H (t,includeSquares x) = includeSquares x := by
  obtain ⟨H,h⟩ := Squares.descend (pack_quot (r := r)) (fun t u => pack (deform t u))
    deform_cont (by
      intro t u v e
      have he : graph u = graph v := Quotient.exact e
      apply Quotient.sound
      change graph (deform t u) = graph (deform t v)
      rw [deform_graph,deform_graph,he])
  refine ⟨⟨H,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨⟨n,u⟩,rfl⟩ := pack_quot.surjective x
    refine (h 0 ⟨n,u⟩).trans ?_
    have hz : reshape 0 u = duplicate (shrink u) := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      simp [reshape,duplicate,shrink,mix]
    exact congrArg (fun v => pack ⟨n,v⟩) hz
  · intro x
    obtain ⟨⟨n,u⟩,rfl⟩ := pack_quot.surjective x
    refine (h 1 ⟨n,u⟩).trans ?_
    have ho : reshape 1 u = u := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      simp [reshape,mix]
    exact congrArg (fun v => pack ⟨n,v⟩) ho
  · intro t x
    obtain ⟨⟨n,u⟩,rfl⟩ := Squares.pack_quot.surjective x
    change H (t,pack ⟨n,duplicate u⟩) = pack ⟨n,duplicate u⟩
    rw [h]
    have he : reshape t (duplicate u) = duplicate u := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      simp [reshape,duplicate,mix,radius]
    exact congrArg (fun v => pack ⟨n,v⟩) he

theorem equivalence (r : ℕ) : Nonempty (ContinuousMap.HomotopyEquiv (Squares.space r) (Space r)) := by
  obtain ⟨H,_⟩ := strong (r := r)
  exact ⟨⟨includeSquares,project,by rw [left],⟨H⟩⟩⟩

end IndexGeometry.TOP05.JamesApproximation.Rectangles

namespace IndexGeometry.TOP05.JamesApproximation.May
open JointGeometry.Spectra.Specs Rectangles KTheoryFoundations.Topology
open KTheoryFoundations.QuasifibrationExcisionSpec
open private homotopyEquivalence_isWeakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open private isWeakEquivalence_comp from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentDiagramRestriction

lemma inclusion_weak (r : ℕ) : IsWeakEquivalence (includeSquares (r := r)) := by
  obtain ⟨H,_⟩ := strong (r := r)
  let e : ContinuousMap.HomotopyEquiv (Squares.space r) (Space r) :=
    ⟨includeSquares,project,by rw [Rectangles.left],⟨H⟩⟩
  exact homotopyEquivalence_isWeakEquivalence e

variable {E B D A : Type} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace D] [TopologicalSpace A]

theorem squaresToDoubleLoops {r : ℕ} {p : C(E,B)} {q : C(D,A)} {b : B} {a : A}
    (R : Resolution p b) (S : Resolution q a)
    (k : C(B,StrictFiber q a)) (hk : IsWeakEquivalence k) (hb : k b = S.e)
    (j : C(Space r,StrictFiber p b)) (hj : IsWeakEquivalence j) (he : j (Rectangles.emptyRect r) = R.e) :
    ∃ f : C(Squares.space r,DoubleLoop a), IsWeakEquivalence f ∧
      f (Squares.space r).point = Path.refl (Path.refl a) := by
  obtain ⟨f,hf,h⟩ := twice R S k hk hb
  refine ⟨(f.comp j).comp includeSquares,isWeakEquivalence_comp _ _ (inclusion_weak r)
    (isWeakEquivalence_comp _ _ hj hf),?_⟩
  change f (j (Rectangles.emptyRect r)) = _
  rw [he,h]

end IndexGeometry.TOP05.JamesApproximation.May

open Topology Set
open scoped unitInterval
noncomputable section
namespace IndexGeometry.TOP05.JamesApproximation.May

namespace Layout
variable {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]
  (L : Layout Z) (o : X) {n : ℕ}

def fraction (t : I) (z : Z) : I :=
  projIcc 0 1 zero_le_one ((t.val - (L.lo z).val) / ((L.hi z).val - (L.lo z).val))

lemma fraction_cont : Continuous fun p : I × Z => L.fraction p.1 p.2 := by
  apply continuous_projIcc.comp
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun p => sub_ne_zero.mpr (ne_of_gt (show (L.lo p.2).val < (L.hi p.2).val from L.width _)))

lemma before {t : I} {z : Z} (h : t ≤ L.lo z) : L.fraction t z = 0 :=
  projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (sub_nonneg.mpr (L.width z).le))

lemma after {t : I} {z : Z} (h : L.hi z ≤ t) : L.fraction t z = 1 :=
  projIcc_of_right_le zero_le_one ((one_le_div (sub_pos.mpr (show (L.lo z).val < (L.hi z).val from L.width z))).mpr
    (sub_le_sub (show (L.hi z).val ≤ t.val from h) (le_refl _)))
  
def sweep (t : I) (u : Particle Z X) : Particle Z X :=
  (u.1,u.2.1,u.2.2 * L.fraction t u.1)

omit [TopologicalSpace X] in
lemma sweep_live {t : I} {u : Particle Z X} (h : live o (L.sweep t u)) :
    live o u ∧ L.lo u.1 < t := by
  have hn : u.2.2 * L.fraction t u.1 ≠ 0 := h.2
  refine ⟨⟨h.1,fun he => hn (by rw [he,zero_mul])⟩,lt_of_not_ge fun he => ?_⟩
  exact hn (by rw [L.before he,mul_zero])

omit [TopologicalSpace X] in
lemma sweep_valid (t : I) (u : L.Ordered o n) : L.valid o (L.sweep t ∘ u.val) := by
  intro i j hij hi hj
  obtain ⟨ai,bi⟩ := L.sweep_live o hi
  obtain ⟨aj,bj⟩ := L.sweep_live o hj
  rcases u.property i j hij ai aj with h|⟨h,e⟩|⟨h,e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h,show (u.val i).2.2 * L.fraction t (u.val i).1 = 1 by
      rw [e,L.after (h.trans bj.le),one_mul]⟩)
  · exact Or.inr (Or.inr ⟨h,show (u.val j).2.2 * L.fraction t (u.val j).1 = 1 by
      rw [e,L.after (h.trans bi.le),one_mul]⟩)

def move (t : I) (u : L.Raw o) : L.Raw o :=
  ⟨u.1,L.sweep t ∘ u.2.val,L.sweep_valid o t u.2⟩

omit [TopologicalSpace X] in
lemma move_graph (t : I) (u : L.Raw o) :
    L.graph o (L.move o t u) = {x | live o x} ∩ L.sweep t '' L.graph o u := by
  ext x
  constructor
  · rintro ⟨h,i,rfl⟩
    exact ⟨h,_,⟨(L.sweep_live o h).1,i,rfl⟩,rfl⟩
  · rintro ⟨h,_,⟨_,i,rfl⟩,rfl⟩
    exact ⟨h,i,rfl⟩

lemma move_cont : Continuous fun z : I × L.Raw o => L.pack o (L.move o z.1 z.2) := by
  apply Squares.prodSigma_cont
  intro m
  let f : I × L.Ordered o m → L.Ordered o m :=
    fun z => ⟨L.sweep z.1 ∘ z.2.val,L.sweep_valid o _ _⟩
  apply (L.pack_quot o).continuous.comp (f := Sigma.mk m ∘ f)
  apply continuous_sigmaMk.comp
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hv : Continuous fun z : I × L.Ordered o m => z.2.val i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact hv.fst.prodMk (hv.snd.fst.prodMk (hv.snd.snd.mul
    (L.fraction_cont.comp (continuous_fst.prodMk hv.fst))))

omit [TopologicalSpace X] in
lemma move_zero (u : L.Raw o) :
    L.pack o (L.move o 0 u) = L.pack o (L.nil o) := by
  apply Quotient.sound
  change L.graph o _ = L.graph o _
  rw [L.graph_nil]
  ext x
  constructor
  · rintro ⟨h,i,rfl⟩
    exact ((L.sweep_live o h).2.not_ge (L.lo _).property.1).elim
  · exact fun h => h.elim

omit [TopologicalSpace X] in
lemma move_one (u : L.Raw o) : L.move o 1 u = u := by
  rcases u with ⟨m,v⟩
  apply congrArg (Sigma.mk m)
  apply Subtype.ext
  funext i
  change L.sweep 1 (v.val i) = v.val i
  unfold sweep
  rw [L.after (show L.hi (v.val i).1 ≤ 1 from (L.hi _).property.2),mul_one]

/-- A sweep changes heights at the moving line. When two particles have
overlapping projections, the left one has reached full height before the
right one appears. The formula respects erasure of labels at height zero and of
basepoint labels at every height. -/
theorem contraction :
    ∃ H : (ContinuousMap.const _ (L.pack o (L.nil o))).Homotopy (ContinuousMap.id (L.Total o)),
      ∀ t, H (t,L.pack o (L.nil o)) = L.pack o (L.nil o) := by
  obtain ⟨H,h⟩ := Squares.descend (L.pack_quot o) (fun t u => L.pack o (L.move o t u))
    (L.move_cont o) (by
      intro t u v e
      have he : L.graph o u = L.graph o v := Quotient.exact e
      apply Quotient.sound
      change L.graph o (L.move o t u) = L.graph o (L.move o t v)
      rw [L.move_graph,L.move_graph,he])
  refine ⟨⟨H,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨u,rfl⟩ := (L.pack_quot o).surjective x
    exact (h 0 u).trans (L.move_zero o u)
  · intro x
    obtain ⟨u,rfl⟩ := (L.pack_quot o).surjective x
    exact (h 1 u).trans (congrArg _ (L.move_one o u))
  · intro t
    refine (h t (L.nil o)).trans ?_
    apply Quotient.sound
    change L.graph o (L.move o t (L.nil o)) = L.graph o (L.nil o)
    rw [L.move_graph,L.graph_nil,image_empty,inter_empty]

open KTheoryFoundations.QuasifibrationExcisionSpec
variable {B : Type} [TopologicalSpace B]

theorem resolve (p : C(L.Total o,B)) (b : B) (hb : p (L.pack o (L.nil o)) = b)
    (hp : IsQuasifibration p) :
    ∃ R : Resolution p b, R.e.val = L.pack o (L.nil o) := by
  obtain ⟨H,hH⟩ := L.contraction o
  exact ⟨⟨hp,⟨_,hb⟩,H,hH⟩,rfl⟩

theorem resolve_filtered [T1Space B] (p : C(L.Total o,B)) (b : B)
    (hb : p (L.pack o (L.nil o)) = b)
    {Y : ℕ → Type} [∀ m, TopologicalSpace (Y m)]
    {q : (Σ m, Y m) → B} (hq : IsQuotientMap q)
    (F : ℕ → Set B) (mono : Monotone F) (stage : ∀ m x, q ⟨m,x⟩ ∈ F m)
    (zero : Subsingleton (F 0))
    (step : ∀ m, Step (restrictProjection p (F (m+1))) (restrictProjection p (F m))) :
    ∃ R : Resolution p b, R.e.val = L.pack o (L.nil o) :=
  L.resolve o p b hb (filtered p F (bounded hq mono stage) zero step)

end Layout
end IndexGeometry.TOP05.JamesApproximation.May

noncomputable section
open CategoryTheory Topology Set JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.JamesApproximation
open JamesApproximationSpec JamesSplittingSpec TriangleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace May
open Whisker KTheoryFoundations.Topology KTheoryFoundations.QuasifibrationExcisionSpec
open private homeomorph_isWeakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CartesianDiagramFibers
open private isWeakEquivalence_comp from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentDiagramRestriction

/-- The complement of the previous closed stage and its collar cover each stage.
The fiberwise trivialization is used over both the complement and the overlap. -/
theorem quasi_of_stages {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    {r : ℕ} {D : Layout Z} {p : C(D.Total (pole r), B)} {b : B} {F : ℕ → Set B}
    (base : GeometrySpec.filteredBase b F)
    (fresh : StrataSpec.strata p b F)
    (collar : CollarSpec.steps p F) : IsQuasifibration p := by
  obtain ⟨_,closed,zero,compact⟩ := base
  apply filtered p F compact
  · rw [zero]
    infer_instance
  · intro n
    apply Classical.choice
    obtain ⟨U,hU,cover,⟨c⟩⟩ := collar n
    have hv : IsOpen {z : F (n+1) | z.val ∉ F n} :=
      (closed n).isOpen_compl.preimage continuous_subtype_val
    refine ⟨⟨U,_,hU,hv,cover,c,?_⟩⟩
    intro W hW sub
    obtain ⟨t,_⟩ := fresh n W hW (fun _ h => sub h)
    exact t.quasi

theorem first_quasi (r : ℕ) (hr : 1 ≤ r) : IsQuasifibration (first (r+1)) :=
  quasi_of_stages (stages (r+1)).1 (firstStrata r hr) (firstCollar r hr)

theorem second_quasi (r : ℕ) (hr : 1 ≤ r) : IsQuasifibration (second r) :=
  quasi_of_stages (stages r).2 (secondStrata r hr) (secondCollar r hr)

lemma empty_insert (r : ℕ) : Rectangles.emptyRect r = Rectangles.pack (emptyRect r) := by
  apply Quotient.sound
  change Rectangles.graph (Rectangles.inc (Squares.nilSq r)) = Rectangles.graph (emptyRect r)
  ext x
  exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun ⟨i,_⟩ => Fin.elim0 i⟩

/-- The two resolutions use the *same* intermediate space of labelled intervals. -/
theorem doubleComparison (r : ℕ) (hr : 1 ≤ r) :
    ∃ f : C(Squares.space r,DoubleLoop (pole (r+1+1))), IsWeakEquivalence f ∧
      f (Squares.space r).point = Path.refl (Path.refl (pole (r+1+1))) := by
  obtain ⟨j,_,hj⟩ := identification r
  obtain ⟨S,hS⟩ := horizontal.resolve (pole (r+1)) (first (r+1)) (pole (r+1+1))
    (origin (r+1)).property (first_quasi r hr)
  have empty : second r (plane.pack _ (plane.nil (pole r))) = origin (r+1) := by
    rw [← hj]
    exact (j _).property
  obtain ⟨R,hR⟩ := plane.resolve (pole r) (second r) (origin (r+1)) empty (second_quasi r hr)
  refine squaresToDoubleLoops R S (ContinuousMap.id (Intervals (r+1)))
    (homeomorph_isWeakEquivalence (Homeomorph.refl _)) (Subtype.ext hS.symm)
    ⟨j,j.continuous⟩ (homeomorph_isWeakEquivalence j) ?_
  apply Subtype.ext
  change (j (Rectangles.emptyRect r)).val = R.e.val
  rw [empty_insert,hj,hR]

/-- The comparison takes values in the specified compactly generated mapping space. -/
theorem approximation (r : ℕ) (hr : 1 ≤ r) :
    ∃ f : BasedMap (Squares.space r) (loops r), IsWeakEquivalence f.hom := by
  obtain ⟨f,hf,h0⟩ := doubleComparison r hr
  obtain ⟨g,g0,hg⟩ := JamesLoopModel.result r hr
  refine ⟨⟨g.comp f,?_⟩,isWeakEquivalence_comp f g hf hg⟩
  exact (congrArg g h0).trans g0

end May

lemma loops_hausdorff (r : ℕ) : T2Space (loops r) := by
  apply T2Space.of_injective_continuous _ (Whisker.forget_cont (r := r))
  intro x y h
  exact BasedMap.ext fun z => DFunLike.congr_fun h z

/-- Stabilize the based comparison using the two basepoint deformations. -/
theorem stable_approximation (r : ℕ) (hr : 1 ≤ r) :
    Nonempty (specObj (Squares.space r) (Squares.spaceCG r) ≅
      specObj (loops r) (Whisker.loopsCG r)) := by
  obtain ⟨f,hf⟩ := May.approximation r hr
  let : T2Space (Squares.space r) := Squares.hausdorff r
  let : T2Space (loops r) := loops_hausdorff r
  let g := L.map (freeMap (X := ⟨Squares.space r,Squares.spaceCG r⟩)
    (Y := ⟨loops r,Whisker.loopsCG r⟩) f)
  have : IsIso g := JamesStableInvariance.result _ _ (Squares.spaceCG r) (Whisker.loopsCG r)
    (Squares.squareNDR r) (loopsNDR r) f hf
  exact ⟨asIso g⟩

/-- The zero-particle summand and the reduced configuration space give the
suspension spectrum of the double loop space with a disjoint basepoint. -/
theorem result : JamesApproximationSpec.result := by
  intro a r hr C hc q hq he hf hl hp
  obtain ⟨e⟩ := stable_approximation r hr
  obtain ⟨hw,k⟩ := disjointSummand r hl hp
  exact k _ (Squares.centersIso hc q hq he hf ≪≫ e ≪≫ Whisker.stable r hw)

end IndexGeometry.TOP05.JamesApproximation
