import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MarkedLocalDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MarkedLinearDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
namespace IndexGeometry.TOP08.Marking.Local
open GEO12 Set Topology Filter
open scoped Manifold ContDiff
variable {M : Manifold} {n : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def interiorChart (x : M) :
    OpenPartialHomeomorph M (SmoothManifolds.ModelData.Euclidean M.dim) :=
  let c := extChartAt M.model x
  { toFun := c
    invFun := c.symm
    source := c.source ∩ c ⁻¹' interior c.target
    target := interior c.target
    map_source' := fun _ h => h.2
    map_target' := fun _ h => ⟨c.map_target (interior_subset h),
      by change c (c.symm _) ∈ interior c.target; rw [c.right_inv (interior_subset h)]; exact h⟩
    left_inv' := fun _ h => c.left_inv h.1
    right_inv' := fun _ h => c.right_inv (interior_subset h)
    open_source := (continuousOn_extChartAt (I := M.model) x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_interior
    open_target := isOpen_interior
    continuousOn_toFun := (continuousOn_extChartAt (I := M.model) x).mono inter_subset_left
    continuousOn_invFun := (continuousOn_extChartAt_symm (I := M.model) x).mono interior_subset }

lemma inverse_chart {x : M} (hx : M.model.IsInteriorPoint x)
    (f : M → Fin n → ℝ) (hf : ContMDiff M.model 𝓘(ℝ, Fin n → ℝ) ∞ f)
    (hb : Function.Bijective (mfderiv M.model 𝓘(ℝ, Fin n → ℝ) f x)) :
    ∃ e : OpenPartialHomeomorph M (Fin n → ℝ), x ∈ e.source ∧
      ∀ y ∈ e.source, e y = f y := by
  let c := extChartAt M.model x
  let g := f ∘ c.symm
  have hh : range M.model ∈ 𝓝 (c x) := mem_interior_iff_mem_nhds.mp hx
  have hg : ContDiffAt ℝ ∞ g (c x) := by
    have h := (contMDiffAt_iff.mp (hf x)).2
    rw [extChartAt_model_space_eq_id] at h
    exact h.contDiffAt hh
  have hbg : Function.Bijective (fderiv ℝ g (c x)) := by
    unfold mfderiv at hb
    rw [ite_eq_left (hf.mdifferentiable (by simp) x), fderivWithin_of_mem_nhds hh] at hb
    unfold writtenInExtChartAt at hb
    rw [extChartAt_model_space_eq_id] at hb
    exact hb
  let L := (LinearEquiv.ofBijective (fderiv ℝ g (c x)).toLinearMap hbg).toContinuousLinearEquiv
  have hd : HasFDerivAt g L.toContinuousLinearMap (c x) :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  let a := hg.toOpenPartialHomeomorph g hd (by simp)
  refine ⟨(interiorChart x).trans a,⟨⟨mem_extChartAt_source x,
    M.model.isInteriorPoint_iff.mp hx⟩,hg.mem_toOpenPartialHomeomorph_source hd (by simp)⟩,?_⟩
  intro y hy
  change f (c.symm (c y)) = f y
  rw [c.left_inv hy.1.1]

lemma shifted_chart {x : M} (hx : M.model.IsInteriorPoint x)
    (f : M → Fin n → ℝ) (hf : ContMDiff M.model 𝓘(ℝ, Fin n → ℝ) ∞ f)
    (hb : Function.Bijective (mfderiv M.model 𝓘(ℝ, Fin n → ℝ) f x)) :
    ∃ e : OpenPartialHomeomorph M (Fin n → ℝ), x ∈ e.source ∧ e x = 0 ∧
      ∀ y ∈ e.source, e y = f y - f x := by
  obtain ⟨a,ha,h⟩ := inverse_chart hx f hf hb
  refine ⟨a.trans (Homeomorph.addRight (-(f x))).toOpenPartialHomeomorph,⟨ha,trivial⟩,?_,?_⟩
  · change a x + -f x = 0
    rw [h x ha,add_neg_cancel]
  · intro y hy
    change a y + -f x = _
    rw [h y hy.1,sub_eq_add_neg]

lemma frame_projection {x : M} {d : ℕ} (hn : M.dim = n) (b : Frame M x)
    (L : Tangent M x →ₗ[ℝ] (Fin d → ℝ)) (hi : Function.Injective L) :
    ∃ P : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ), Function.Bijective (P ∘ L) ∧
      ∀ i, P (L (b i)) = Pi.single (Fin.cast hn i) 1 := by
  subst n
  obtain ⟨Q,hQ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have H (v) : Q (L v) = v := LinearMap.congr_fun hQ v
  refine ⟨b.equivFun.toLinearMap.comp Q,?_,?_⟩
  · convert b.equivFun.bijective using 1
    funext v
    exact congrArg b.equivFun (H v)
  · intro i
    change b.equivFun (Q (L (b i))) = _
    ext j
    simp [H,Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
end IndexGeometry.TOP08.Marking.Local

namespace IndexGeometry.TOP08.Marking.Local
open GEO12 TOP05.BordismSpec NormalSpec NormalMapSpec Set Topology Filter
open scoped Manifold ContDiff
open P202Specs.SpheresDisks P202Specs.SingularChains DualCells
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {M : Manifold} {n d : ℕ}

private def LocalOrientation (S : Marking.Base n) : Prop :=
  ∃ (o : GEO12.Orientation S.m) (d : ℕ) (u : S.m → V d)
    (z : PDSpec.H (X := space S.m) (NormalMapSpec.bd S.m) n),
    Embedded S.m u ∧ HEq z S.z ∧ Fundamental S.m o u S.dim z

lemma projected_simplex (hn : M.dim = n) (u : M → V d) (hu : Embedded M u)
    {x : M} (hx : M.model.IsInteriorPoint x) (b : Frame M x) :
    ∃ (P : V d →ₗ[ℝ] V n) (r : ℝ) (q : C(simplex n,M)),
      (∀ i, P (derivative M u x (b i)) = Pi.single (Fin.cast hn i) 1) ∧
      0 < r ∧ Function.Injective q ∧ q (center n) = x ∧ range q ∈ 𝓝 x ∧
      ∀ t, P (u (q t) - u x) = coords r t := by
  obtain ⟨P,hP,hb⟩ := frame_projection hn b (derivative M u x) (hu.2.2 x)
  let L := P.toContinuousLinearMap
  have hf : ContMDiff M.model 𝓘(ℝ,V n) ∞ (L ∘ u) := L.contMDiff.comp hu.1
  have hbij : Function.Bijective (mfderiv M.model 𝓘(ℝ,V n) (L ∘ u) x) := by
    have he : (fun a : Tangent M x => (mfderiv M.model 𝓘(ℝ,V n) (L ∘ u) x a : V n)) =
        P ∘ derivative M u x := funext (NormalBundles.post hu.1 L x)
    exact (congrArg Function.Bijective he).mpr hP
  obtain ⟨e,he,h0,heq⟩ := shifted_chart hx _ hf hbij
  obtain ⟨r,hr,q,hq,hc,ho,h⟩ := chart_simplex e he h0
  refine ⟨P,r,q,hb,hr,hq,hc,ho,fun t => ?_⟩
  rw [map_sub]
  exact (heq (q t) (h t).1).symm.trans (h t).2

lemma center_interior : InteriorPoint (center n) := by
  intro i
  rw [center_weights]
  positivity

def Signed (hn : M.dim = n) (u : M → V d) (c : ZChain M n)
    (x : M) (b : Frame M x) (k : ℤˣ) : Prop :=
  ∃ (P : V d →ₗ[ℝ] V n) (r : ℝ) (q : C(simplex n,M)),
    (∀ i, P (derivative M u x (b i)) = Pi.single (Fin.cast hn i) 1) ∧
    0 < r ∧ q (center n) = x ∧ (∀ t, P (u (q t) - u x) = coords r t) ∧
    ∃ a e : PDSpec.cycles (X := space M) ({x}ᶜ) n,
      a.val = c ∧ e.val = Finsupp.single (ordered q) k.val ∧ PDSpec.cls a = PDSpec.cls e

theorem signed_exists (hn : M.dim = n) (u : M → V d) (hu : Embedded M u)
    {c : ZChain M n} (hc : fundamental ∅ c)
    {x : M} (hx : M.model.IsInteriorPoint x) (b : Frame M x) :
    ∃ k, Signed hn u c x b k := by
  obtain ⟨P,r,q,hb,hr,hi,hx',ho,h⟩ := projected_simplex hn u hu hx b
  obtain ⟨U,W,hU,hW,hp,e,he⟩ := local_restriction q hi (center n) (by rw [hx']; exact ho)
  obtain ⟨k,hk⟩ := chart_coefficient center_interior q (fun _ hz => hi hz) hU hW hp e he hc
  refine ⟨k,P,r,q,hb,hr,hx',h,?_⟩
  rw [hx'] at hk
  exact hk

/-- Compatibility to establish for the local coefficients. -/
def FrameLaws (hn : M.dim = n) (u : M → V d) (c : ZChain M n) : Prop :=
  (∀ x b b' k k', Signed hn u c x b k → Signed hn u c x b' k' →
    (k'.val : ℝ) = (if 0 < (b.toMatrix b').det then 1 else -1) * (k.val : ℝ)) ∧
  (∀ U, IsOpen U → ∀ b, FrameOn M U b → ∀ x ∈ U, ∀ k, Signed hn u c x (b x) k →
    ∀ᶠ y in 𝓝 x, ∀ l, Signed hn u c y (b y) l → l = k)

lemma fundamental_of_signs {hn : M.dim = n} {u : M → V d}
    (o : GEO12.Orientation M) (c : PDSpec.cycles (X := space M) (NormalMapSpec.bd M) n)
    (h : ∀ x, ∃ b k, Signed hn u c.val x b k ∧ (k.val : ℝ) = o.sign x b) :
    Fundamental M o u hn (PDSpec.cls c) := by
  intro x _
  obtain ⟨b,k,⟨P,r,q,hb,hr,hq,he,hc⟩,hk⟩ := h x
  refine ⟨b,P,r,ordered q,c,k.val,hr,hk,hb,?_,?_,rfl,hc⟩
  · refine ⟨center n,?_⟩
    unfold ordered
    rw [Equiv.apply_symm_apply]
    exact hq
  · intro t i
    unfold ordered
    rw [Equiv.apply_symm_apply]
    exact congrFun (he t) i

theorem local_of_laws (S : Marking.Base n) (u : S.m → V d) (hu : Embedded S.m u)
    (c : PDSpec.cycles (X := space S.m) ∅ n) (hz : PDSpec.cls c = S.z)
    (hc : fundamental ∅ c.val) (hl : FrameLaws S.dim u c.val) :
    LocalOrientation S := by
  have hi (x : S.m) : S.m.model.IsInteriorPoint x :=
    (S.m.model.isInteriorPoint_or_isBoundaryPoint x).resolve_right (by
      change x ∉ S.m.model.boundary S.m
      simp [S.closed.2])
  choose k hk using fun (x : S.m) (b : Frame S.m x) => signed_exists S.dim u hu hc (hi x) b
  let o : GEO12.Orientation S.m := {
    sign := fun x b => (k x b).val
    unit := by
      intro x b
      rcases Int.units_eq_one_or (k x b) with h | h <;> simp [h]
    change := fun x b b' => hl.1 x b b' _ _ (hk x b) (hk x b')
    continuous := by
      intro U hU b hb x hx
      have he := hl.2 U hU b hb x hx _ (hk x (b x))
      apply ContinuousAt.continuousWithinAt
      exact continuousAt_const.congr (show (fun _ : S.m => ((k x (b x)).val : ℝ)) =ᶠ[𝓝 x]
        (fun y => ((k y (b y)).val : ℝ)) from he.mono fun y hy => by
          dsimp
          rw [hy _ (hk y (b y))]) }
  have hbd : NormalMapSpec.bd S.m = ∅ := S.closed.2
  obtain ⟨a,ha⟩ : ∃ a : PDSpec.cycles (X := space S.m) (NormalMapSpec.bd S.m) n,
      a.val = c.val := by rw [hbd]; exact ⟨c,rfl⟩
  refine ⟨o,d,u,PDSpec.cls a,hu,?_,fundamental_of_signs o a ?_⟩
  · generalize NormalMapSpec.bd S.m = A at hbd a
    subst A
    have he : a = c := Subtype.ext ha
    rw [he,hz]
  · intro x
    obtain ⟨_,b,_⟩ := NormalBundles.smoothFrame x
    exact ⟨b x,k x (b x),by rw [ha]; exact hk x (b x),rfl⟩

theorem local_of_frameLaws (S : Marking.Base n)
    (hl : ∀ {d} (u : S.m → V d), Embedded S.m u →
      ∀ c : PDSpec.cycles (X := space S.m) ∅ n, PDSpec.cls c = S.z →
        fundamental ∅ c.val → FrameLaws S.dim u c.val) : LocalOrientation S := by
  have : CompactSpace S.m := S.closed.1
  obtain ⟨_,u,hu⟩ := NormalBundles.embedding S.m
  obtain ⟨c,hz,hc⟩ := S.generator
  exact local_of_laws S u hu c hz hc (hl u hu c hz hc)

end IndexGeometry.TOP08.Marking.Local
namespace IndexGeometry.TOP08.Marking.Local
open GEO12 TOP05.BordismSpec NormalSpec NormalMapSpec Set Topology Filter
open scoped Manifold ContDiff
open P202Specs.SpheresDisks P202Specs.SingularChains DualCells
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {M : Manifold} {n d : ℕ}

def projectedMatrix (hn : M.dim = n) (u : M → V d) (P : V d →ₗ[ℝ] V n)
    (y : M) (b : Frame M y) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  fun i j => P (derivative M u y (b j)) (Fin.cast hn i)

lemma projectedMatrix_eq {hn : M.dim = n} {u : M → V d} {P : V d →ₗ[ℝ] V n}
    {y : M} {b : Frame M y}
    (h : ∀ i, P (derivative M u y (b i)) = Pi.single (Fin.cast hn i) 1)
    (b' : Frame M y) : projectedMatrix hn u P y b' = b.toMatrix b' := by
  subst n
  have he : P.comp (derivative M u y) = b.equivFun.toLinearMap := by
    apply b.ext
    intro i
    change P (derivative M u y (b i)) = b.equivFun (b i)
    rw [h]
    ext j
    simp [Pi.single_apply,Module.Basis.equivFun_self,eq_comm]
  ext i j
  exact congrFun (LinearMap.congr_fun he (b' j)) i

lemma projectedMatrix_pos {hn : M.dim = n} {u : M → V d} (hu : Embedded M u)
    {P : V d →ₗ[ℝ] V n} {x : M} {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    {b : ∀ y, Frame M y} (hb : FrameOn M U b)
    (h : ∀ i, P (derivative M u x (b x i)) = Pi.single (Fin.cast hn i) 1) :
    ∀ᶠ y in 𝓝 x, 0 < (projectedMatrix hn u P y (b y)).det := by
  let A := fun y : U => projectedMatrix hn u P y.val (b y.val)
  have ha : Continuous A := by
    apply continuous_matrix
    intro i j
    have hc := NormalBundles.derivCont hu (fun y => y) U (fun y => b y j) (hb j).continuousOn
    exact (continuous_apply (Fin.cast hn i)).comp
      (P.continuous_of_finiteDimensional.comp (hc.comp_continuous continuous_subtype_val
        (fun y => y.property)))
  have hdet : ContinuousOn (fun y => (projectedMatrix hn u P y (b y)).det) U :=
    continuousOn_iff_continuous_domRestrict.mpr ha.matrix_det
  apply (hdet.continuousAt (ho.mem_nhds hx)).eventually (lt_mem_nhds _)
  change 0 < (projectedMatrix hn u P x (b x)).det
  rw [projectedMatrix_eq h]
  simp

/-- Local degree comparison for a fixed affine projection, evaluated
at any point with nonsingular projected derivative. -/
def DegreeComparison (hn : M.dim = n) (u : M → V d) (c : ZChain M n) : Prop :=
  ∀ (x : M) (P : V d →ₗ[ℝ] V n) (r : ℝ) (q : C(simplex n,M)),
    0 < r → (∀ t, P (u (q t) - u x) = coords r t) →
    ∀ y (b : Frame M y) (k l : ℤˣ),
      relZero {y}ᶜ (c - Finsupp.single (ordered q) k.val) →
      Signed hn u c y b l → (projectedMatrix hn u P y b).det ≠ 0 →
      (l.val : ℝ) = (if 0 < (projectedMatrix hn u P y b).det then 1 else -1) * (k.val : ℝ)

lemma signed_relZero {x : M} {q : C(simplex n,M)} {c : ZChain M n} {k : ℤˣ}
    (h : ∃ a e : PDSpec.cycles (X := space M) ({x}ᶜ) n,
      a.val = c ∧ e.val = Finsupp.single (ordered q) k.val ∧ PDSpec.cls a = PDSpec.cls e) :
    relZero {x}ᶜ (c - Finsupp.single (ordered q) k.val) := by
  obtain ⟨a,e,ha,he,hc⟩ := h
  rw [← ha,← he]
  exact SmoothBoundaryOrientation.representative_difference a e hc

theorem frameLaws_of_degree {hn : M.dim = n} {u : M → V d} (hu : Embedded M u)
    {c : ZChain M n} (h : DegreeComparison hn u c) : FrameLaws hn u c := by
  constructor
  · rintro x b b' k l ⟨P,r,q,hb,hr,_,he,hc⟩ hl
    have H := h x P r q hr he x b' k l (signed_relZero hc) hl
    rw [projectedMatrix_eq hb] at H
    exact H (b.isUnit_det b').ne_zero
  · rintro U ho b hb x hx k ⟨P,r,q,hb',hr,_,he,hc⟩
    filter_upwards [projectedMatrix_pos hu ho hx hb hb',
      relZero_near (signed_relZero hc)] with y hy hz l hl
    have H := h x P r q hr he y (b y) k l hz hl hy.ne'
    rw [ite_eq_left hy,one_mul] at H
    exact Units.ext (Int.cast_injective (α := ℝ) H)

open FlagComparison

lemma coefficient_range {X : Type} [TopologicalSpace X] [T2Space X] {y : X}
    {c : ZChain X n} (hc : fundamental ∅ c) (q : C(simplex n,X)) (k : ℤ)
    (h : relZero {y}ᶜ (c - Finsupp.single (ordered q) k)) : range q ∈ 𝓝 y := by
  filter_upwards [relZero_near h] with z hz
  by_contra hn
  have hs : supported {z}ᶜ (Finsupp.single (ordered q) k) := by
    apply sup_single
    intro t ht
    have he : DualCells.eval (ordered q) = q := (simplexEquiv (TopCat.of X) n).apply_symm_apply q
    exact hn ⟨t,by rw [← he]; exact ht⟩
  have hzero := relZero_sub hz (relZero_mul (relZero_of_sup hs) (-1))
  rw [neg_one_smul,sub_neg_eq_add,sub_add_cancel] at hzero
  have he : (0 : ℤ) = 1 :=
    (hc.2 z (by simp) c (SmoothBoundaryOrientation.cycle_mono (empty_subset _) hc.1)).unique
      (by rw [zero_smul,sub_zero]; exact hzero)
      (by rw [one_smul,sub_self]; exact relZero_of_sup sup_zero)
  contradiction

lemma local_of_degree (S : Marking.Base n)
    (hl : ∀ {d} (u : S.m → V d), Embedded S.m u →
      ∀ c : PDSpec.cycles (X := space S.m) ∅ n, PDSpec.cls c = S.z →
        fundamental ∅ c.val → DegreeComparison S.dim u c.val) : LocalOrientation S :=
  local_of_frameLaws S fun u hu c hz hc => frameLaws_of_degree hu (hl u hu c hz hc)

end IndexGeometry.TOP08.Marking.Local

namespace IndexGeometry.TOP08.Marking.Local
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.LocalOrientation CategoryTheory unitInterval Set Topology Filter
open P202.LocalOrientation P202Specs.PrismHomotopy MarkedLinearDegree
open SmoothBoundaryOrientation DualCells FlagComparison Structures
open HomologicalComplex P202.LefschetzAbsoluteCohomology
open P202Specs.Topology P202Specs.CellularChains
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {n : ℕ} {p : simplex n}

lemma weights_line {x : simplex n} {s : ℝ}
    (h : ∀ i : Fin n, x.weights i.succ =
      (1-s) * (center n).weights i.succ + s * p.weights i.succ) (i : Fin (n+1)) :
    x.weights i = (1-s) * (center n).weights i + s * p.weights i := by
  cases i using Fin.cases with
  | succ i => exact h i
  | zero =>
    have e : ∑ i, x.weights i =
        ∑ i, ((1-s) * (center n).weights i + s * p.weights i) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        x.total_of_fintype,p.total_of_fintype,(center n).total_of_fintype]
      ring
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at e
    simp only [h] at e
    exact add_right_cancel e

/-- Extend the ray from the barycentre slightly beyond p. Every weight at p
is then a strict convex combination with a positive barycentric weight. -/
lemma interior_of_range {r : ℝ} (hr : 0 < r)
    (h : range (coords r) ∈ 𝓝 (coords r p)) : InteriorPoint p := by
  have hc : Continuous (fun s : ℝ => s • coords r p) := continuous_id.smul continuous_const
  have he : ∀ᶠ s in 𝓝[>] (1 : ℝ), s • coords r p ∈ range (coords r) :=
    (hc.continuousWithinAt (x := 1)).eventually (by simp only [one_smul]; exact h)
  obtain ⟨s,⟨x,hx⟩,hs⟩ := (he.and self_mem_nhdsWithin).exists
  change 1 < s at hs
  have hw : ∀ i : Fin n, x.weights i.succ =
      (1-s) * (center n).weights i.succ + s * p.weights i.succ := by
    intro i
    rw [center_weights]
    have a := congrFun hx i
    change r * (_ - _) = s * (r * (_ - _)) at a
    apply mul_left_cancel₀ hr.ne'
    linarith
  intro i
  have hi := x.weights_nonneg i
  rw [weights_line hw] at hi
  by_contra! hn
  nlinarith [center_interior (n := n) i]

def moving (r : ℝ) (p : simplex n) (s : I) (x : simplex n) (i : Fin n) : ℝ :=
  (1-s.val + s.val*r) * (x.weights i.succ -
    ((1-s.val) * (center n).weights i.succ + s.val * p.weights i.succ))

lemma moving_avoids {r : ℝ} (hr : 0 < r) (hp : InteriorPoint p) (s : I)
    (x : (simplexPair n).sub) : moving r p s x.val ≠ 0 := by
  intro he
  have ha : 0 < 1-s.val + s.val*r := by
    rcases s.property.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos h hr)
  have hw (i : Fin n) := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (1-s.val + s.val*r) * ((x.val : simplex n).weights i.succ -
      ((1-s.val) * (center n).weights i.succ + s.val * p.weights i.succ)) = 0
        from congrFun he i)).resolve_left ha.ne')
  obtain ⟨i,hi⟩ := x.property
  have hh := weights_line hw i
  rw [hi] at hh
  rcases s.property.1.eq_or_lt with h|h
  · rw [← h] at hh
    linarith [center_interior (n := n) i]
  exact (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr s.property.2) (center_interior (n := n) i).le)
    (mul_pos h (hp i))).ne hh

/-- Move the puncture to the barycentre and normalize the positive scale. -/
lemma normalize {r : ℝ} (hr : 0 < r) (hp : InteriorPoint p)
    (g : simplexPair n ⟶ origin n)
    (hg : ∀ t : simplex n, g.map t = coords r t - coords r p) :
    (homologyZ n).map g = (homologyZ n).map (coordPair n) := by
  let H : PairHomotopy (coordPair n) g := {
    homotopy := {
      toFun := fun z => moving r p z.1 z.2
      continuous_toFun := by
        apply continuous_pi
        intro i
        unfold moving
        have h := (Convexity.StdSimplex.continuous_weights_apply ℝ i.succ)
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
          ((h.comp continuous_snd).sub
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
      map_zero_left := by
        intro x
        change moving r p 0 x = coords 1 x
        ext i
        simp [moving,coords,center_weights]
      map_one_left := by
        intro x
        change moving r p 1 x = g.map x
        rw [hg]
        ext i
        simp [moving,coords]
        ring }
    preserves := fun s x => moving_avoids hr hp s x }
  exact (P202.PrismHomotopy.relativeHomology ℤ ℤ H (n : ℤ)).1.symm

variable {X : Type} [TopologicalSpace X] {y : X} {U : Set X}
abbrev patch (U : Set X) (y : X) := supportedPair U (Subtype.val ⁻¹' {y})
def restricted (f : C(X,Fin n → ℝ)) (h : ∀ z ∈ U, f z = f y → z = y) :
    patch U y ⟶ origin n :=
  ⟨TopCat.ofHom ⟨fun z => f z.val - f y,
    (f.continuous.comp continuous_subtype_val).sub continuous_const⟩,
    fun z hz e => hz (h z.val z.property (sub_eq_zero.mp e))⟩

/-- Excision on the preimage of U lets us compute the projected class even
when the full simplex is too large to lie in the chart. -/
lemma eval_chart (hU : IsOpen U) (hy : y ∈ U)
    (f : C(X,Fin n → ℝ)) (hf : ∀ z ∈ U, f z = f y → z = y)
    (J : (homologyZ n).obj (localPair X y) ⟶ (homologyZ n).obj (origin n))
    (hJ : (homologyZ n).map (openSupportInclusion U {y}) ≫ J =
      (homologyZ n).map (restricted f hf))
    (q : C(simplex n,X)) (hp : InteriorPoint p) (hq : q p = y)
    {r : ℝ} (hr : 0 < r) (he : ∀ t, f (q t) - f y = coords r t - coords r p) :
    ∃ g : simplexPair n ⟶ localPair X y, g.map.hom = q ∧
      (homologyZ n).map g ≫ J = (homologyZ n).map (coordPair n) := by
  let F := homologyZ n
  have hi (t) (h : f (q t) = f y) : t = p :=
    coords_injective hr (sub_eq_zero.mp ((he t).symm.trans (sub_eq_zero.mpr h)))
  let a : localPair (simplex n) p ⟶ localPair X y :=
    ⟨TopCat.ofHom q,fun t ht e => ht (hi t (congrArg f e))⟩
  let b : localPair (simplex n) p ⟶ origin n :=
    ⟨TopCat.ofHom ⟨fun t => f (q t) - f y,
      (f.continuous.comp q.continuous).sub continuous_const⟩,
      fun t ht e => ht (hi t (sub_eq_zero.mp e))⟩
  let W := q ⁻¹' U
  let j := openSupportInclusion W {p}
  let d : patch W p ⟶ patch U y :=
    ⟨TopCat.ofHom ⟨fun t => ⟨q t.val,t.property⟩,
      (q.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun t ht e => ht (hi t.val (congrArg f e))⟩
  let : T2Space (simplex n) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
  have hj : IsIso (F.map j) := openSupportInclusion_isIso ℤ W
    (hU.preimage q.continuous) _ isClosed_singleton
    (singleton_subset_iff.mpr (show q p ∈ U by rw [hq]; exact hy)) n
  have e : F.map a ≫ J = F.map b := by
    apply (cancel_epi (F.map j)).mp
    rw [← Category.assoc,← F.map_comp,show j ≫ a = d ≫ openSupportInclusion U {y} from rfl,
      F.map_comp,Category.assoc,hJ,← F.map_comp,← F.map_comp]
    rfl
  refine ⟨puncture hp ≫ a,rfl,?_⟩
  rw [Functor.map_comp,Category.assoc,e,← Functor.map_comp]
  exact normalize hr hp _ he

lemma chart_class (c : ZChain X n) (hc : relCycle {y}ᶜ c)
    (q : C(simplex n,X)) (k : ℤ)
    (hk : relZero {y}ᶜ (c - Finsupp.single (ordered q) k))
    (g : simplexPair n ⟶ localPair X y) (hg : g.map.hom = q)
    (hz : relCycle (X := simplex n) (simplexPair n).subspace (affineChain ℤ n 1)) :
    cls _ c hc = k • (homologyZ n).map g (cls _ _ hz) := by
  obtain ⟨hr,er⟩ := image_affine ({y}ᶜ : Set X) g hz
  erw [er]
  apply (cls_multiple _ _ _ hc hr k).mp
  have he : pushL g.map.hom n (affineChain ℤ n 1) = Finsupp.single (ordered q) 1 := by
    rw [hg]
    exact P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom q) _ (affineSimplex _) _
  erw [he,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact hk

lemma coefficients (c : ZChain X n) (hc : relCycle {y}ᶜ c)
    (q q' : C(simplex n,X)) (k l : ℤ)
    (hk : relZero {y}ᶜ (c - Finsupp.single (ordered q) k))
    (hl : relZero {y}ᶜ (c - Finsupp.single (ordered q') l))
    (A : Square n) (ha : A.det ≠ 0)
    (J : (homologyZ n).obj (localPair X y) ⟶ (homologyZ n).obj (origin n))
    (h : ∃ g : simplexPair n ⟶ localPair X y, g.map.hom = q ∧
      (homologyZ n).map g ≫ J = (homologyZ n).map (coordPair n))
    (h' : ∃ g : simplexPair n ⟶ localPair X y, g.map.hom = q' ∧
      (homologyZ n).map g ≫ J = (homologyZ n).map (coordPair n) ≫ act A ha) :
    (l : ℝ) = (if 0 < A.det then 1 else -1) * (k : ℝ) := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨g',hg',e'⟩ := h'
  let S := (simplexPair n).subspace
  let z := affineChain ℤ n 1
  obtain ⟨hz,i,hi⟩ := P202.SpheresDisks.simplexGenerator ℤ ℤ n
  have ht : relCycle (X := simplex n) S z := cycle_of_quotient S z (hz 1)
  have hgen : IsGenerator ℤ (cls S z ht) := by
    apply (generator_map_iff ℤ i _).mp
    rw [show i (cls S z ht) = 1 from hi 1]
    exact generator_one ℤ
  have H := congrArg J.hom ((chart_class c hc q k hk g hg ht).symm.trans
    (chart_class c hc q' l hl g' hg' ht))
  rw [map_zsmul,map_zsmul] at H
  change k • ((homologyZ n).map g ≫ J) (cls S z ht) =
    l • ((homologyZ n).map g' ≫ J) (cls S z ht) at H
  rw [e,e',linear_degree] at H
  have := coord_iso n
  have hin := (generator_zsmul _).mp
    ((generator_map_iff ℤ (asIso ((homologyZ n).map (coordPair n))).toLinearEquiv _).mpr hgen)
  split at H
  · rename_i hh
    rw [Category.comp_id] at H
    rw [ite_eq_left hh,one_mul,hin.1 H]
  · rename_i hh
    rw [Preadditive.comp_neg,Category.comp_id] at H
    change k • (homologyZ n).map (coordPair n) (cls S z ht) =
      l • (-(homologyZ n).map (coordPair n) (cls S z ht)) at H
    have aux {G : Type} [AddCommGroup G] (v : G) : l • (-v) = (-l) • v := by simp
    have eh : k = -l := hin.1 (H.trans (aux _))
    simp [hh,eh]
end IndexGeometry.TOP08.Marking.Local
namespace IndexGeometry.TOP08.Marking.Local
open Set Topology Filter
open Asymptotics GEO12 TOP05.BordismSpec unitInterval
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {n : ℕ} {M : Manifold}

/-- Increments of both maps are asymptotic to the same invertible linear map.
The resulting relative error bound works uniformly along the straight segment. -/
lemma close_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → V n} {L : E →L[ℝ] V n} {x : E}
    (hf : HasFDerivAt f L x) (hg : HasFDerivAt g L x) (hb : Function.Bijective L) :
    ∀ᶠ z in 𝓝 x, ∀ s : I,
      (f z - f x) + s.val • ((g z - g x) - (f z - f x)) = 0 → z = x := by
  let e := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have A : (fun z => z - x) =O[𝓝 x] fun z => L (z - x) := by
    apply isBigO_iff.mpr
    refine ⟨‖e.symm.toContinuousLinearMap‖,Eventually.of_forall fun z => ?_⟩
    change ‖z - x‖ ≤ _ * ‖e (z-x)‖
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using e.symm.toContinuousLinearMap.le_opNorm (e (z-x))
  have B : (fun z => f z - f x) ~[𝓝 x] fun z => L (z - x) := hf.isLittleO.trans_isBigO A
  have C : (fun z => g z - g x) ~[𝓝 x] fun z => L (z - x) := hg.isLittleO.trans_isBigO A
  filter_upwards [(C.trans B.symm).isLittleO.bound (show (0:ℝ) < 1/2 by norm_num),
    (A.trans B.isBigO_symm).eq_zero_imp] with z hz he s hs
  change ‖(g z - g x) - (f z - f x)‖ ≤ 1/2 * ‖f z - f x‖ at hz
  have hh := congrArg norm (eq_neg_of_add_eq_zero_left hs)
  rw [norm_neg,norm_smul,Real.norm_of_nonneg s.property.1] at hh
  apply sub_eq_zero.mp
  apply he
  apply norm_eq_zero.mp
  nlinarith [mul_le_of_le_one_left (norm_nonneg ((g z - g x) - (f z - f x))) s.property.2,
    norm_nonneg (f z - f x)]

abbrev diffAt (f : M → V n) (x : M) : Tangent M x →L[ℝ] V n :=
  mfderiv M.model 𝓘(ℝ,V n) f x

lemma chart_deriv {x : M} (hx : M.model.IsInteriorPoint x)
    {f : M → V n} (hf : ContMDiff M.model 𝓘(ℝ,V n) ∞ f) :
    HasFDerivAt (f ∘ (extChartAt M.model x).symm)
      (show SmoothManifolds.ModelData.Euclidean M.dim →L[ℝ] V n from diffAt f x)
      (extChartAt M.model x x) := by
  let c := extChartAt M.model x
  have hh : range M.model ∈ 𝓝 (c x) := mem_interior_iff_mem_nhds.mp hx
  have hg : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := by
    have h := (contMDiffAt_iff.mp (hf x)).2
    rw [extChartAt_model_space_eq_id] at h
    exact h.contDiffAt hh
  unfold diffAt mfderiv
  rw [ite_eq_left (hf.mdifferentiable (by simp) x), fderivWithin_of_mem_nhds hh]
  unfold writtenInExtChartAt
  rw [extChartAt_model_space_eq_id]
  exact (hg.differentiableAt (by simp)).hasFDerivAt

lemma close_smooth {x : M} (hx : M.model.IsInteriorPoint x)
    {f g : M → V n} (hf : ContMDiff M.model 𝓘(ℝ,V n) ∞ f)
    (hg : ContMDiff M.model 𝓘(ℝ,V n) ∞ g)
    (hd : diffAt f x = diffAt g x) (hb : Function.Bijective (diffAt f x)) :
    ∀ᶠ z in 𝓝 x, ∀ s : I,
      (f z - f x) + s.val • ((g z - g x) - (f z - f x)) = 0 → z = x := by
  have h := chart_deriv hx hg
  rw [← hd] at h
  let c := extChartAt M.model x
  have hc : ContinuousAt c x := continuousAt_extChartAt x
  filter_upwards [hc.eventually (close_linear (chart_deriv hx hf) h hb),
    isOpen_extChartAt_source («I» := M.model) x |>.mem_nhds (mem_extChartAt_source x)]
      with z hz hzs s hs
  apply c.injOn hzs (mem_extChartAt_source x)
  apply hz s
  simp only [Function.comp_apply]
  rw [c.left_inv hzs,c.left_inv (mem_extChartAt_source x)]
  exact hs


lemma basis_bijective {x : M} (hn : M.dim = n) (b : Frame M x)
    (L : Tangent M x →L[ℝ] V n) (hb : ∀ i, L (b i) = Pi.single (Fin.cast hn i) 1) :
    Function.Bijective L := by
  subst n
  have he : L.toLinearMap = b.equivFun.toLinearMap := by
    apply b.ext
    intro i
    change L (b i) = b.equivFun (b i)
    rw [hb]
    ext j
    simp [Pi.single_apply,Module.Basis.equivFun_self,eq_comm]
  exact (show Function.Bijective L.toLinearMap from he.symm ▸ b.equivFun.bijective)

open Matrix
lemma compare_matrix {x : M} (hn : M.dim = n) (b : Frame M x)
    (L R : Tangent M x →L[ℝ] V n) (hb : ∀ i, R (b i) = Pi.single (Fin.cast hn i) 1)
    (A : Matrix (Fin M.dim) (Fin M.dim) ℝ) (ha : A.det ≠ 0)
    (he : ∀ i j, A i j = L (b j) (Fin.cast hn i)) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det = A.det ∧
      L = B.toLin'.toContinuousLinearMap.comp R ∧ Function.Bijective L := by
  subst n
  have e : L = A.toLin'.toContinuousLinearMap.comp R := by
    suffices h : L.toLinearMap = (A.toLin'.toContinuousLinearMap.comp R).toLinearMap from
      ContinuousLinearMap.ext (fun v => LinearMap.congr_fun h v)
    apply b.ext
    intro j
    change L (b j) = A.toLin' (R (b j))
    rw [hb,toLin'_apply,mulVec_single_one]
    exact funext fun i => (he i j).symm
  have hi : Function.Injective A.toLin' := mulVec_injective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha))
  refine ⟨A,rfl,e,?_⟩
  rw [e]
  change Function.Bijective (A.toLin' ∘ R)
  exact Function.Bijective.comp (show Function.Bijective A.toLin' from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩) (basis_bijective rfl b R hb)


lemma all_frames {N : Manifold} {x : N} {y : M}
    (o : GEO12.Orientation M) (o' : GEO12.Orientation N)
    (hd : N.dim = M.dim) (L : Tangent N x ≃ₗ[ℝ] Tangent M y)
    (b : Frame N x)
    (h : o.sign y ((b.map L).reindex (finCongr hd)) = o'.sign x b)
    (c : Frame N x) : ∃ a : Frame M y, (∀ i, a (Fin.cast hd i) = L (c i)) ∧
      o.sign y a = o'.sign x c := by
  let e := finCongr hd
  refine ⟨(c.map L).reindex e,?_,?_⟩
  · intro i
    change (c.map L).reindex e (e i) = _
    simp
  · rw [o.change y ((b.map L).reindex e),h,o'.change x b c]
    have H : ((b.map L).reindex e).toMatrix ((c.map L).reindex e) =
        reindex e e (b.toMatrix c) := by
      ext i j
      simp [Module.Basis.toMatrix_apply,Module.Basis.repr_reindex]
    rw [H,det_reindex_self]

lemma inverse_diff {N : Manifold} (D : N ≃ₜ M) (hd : Smooth N M D)
    (hi : Smooth M N D.symm) {g : N → V n} (hg : ContMDiff N.model 𝓘(ℝ,V n) ∞ g)
    (x : N) (v : Tangent N x) :
    diffAt (g ∘ D.symm) (D x) (mfderiv N.model M.model D x v) = diffAt g x v := by
  have h : (g ∘ D.symm) ∘ D = g := funext fun z => congrArg g (D.symm_apply_apply z)
  have e := mfderiv_comp x ((hg.comp hi).mdifferentiable (by simp) (D x))
    ((show ContMDiff N.model M.model ∞ D from hd).mdifferentiable (by simp) x)
  rw [h] at e
  exact (congrArg (fun L => L v) e).symm
open DualCells FlagComparison P202Specs.SpheresDisks P202Specs.SingularChains
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma push_zero (f : C(X,Y)) (hi : Function.Injective f) (x : X)
    {z : ZChain X n} (h : relZero {x}ᶜ z) : relZero {f x}ᶜ (pushZ f n z) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨pushZ f (n+1) w,?_⟩
  have hd : boundary ℤ ℤ (TopCat.of Y) n (pushZ f (n+1) w) =
      pushZ f n (boundary ℤ ℤ (TopCat.of X) n w) :=
    congrArg (fun m => ModuleCat.Hom.hom m w)
      ((chainMap ℤ ℤ (TopCat.ofHom f)).comm (n+1) n)
  rw [hd,← map_sub]
  intro s hs
  obtain ⟨t,ht,hs'⟩ := map_support _ _ hs
  change s ∈ (pushZ f n (unitChain t)).support at hs'
  rw [pushZ_unit] at hs'
  have he := Finsupp.support_single_subset hs'
  rw [Finset.mem_singleton] at he
  subst s
  intro a
  change (simplexEquiv (TopCat.of Y) n ((simplexEquiv (TopCat.of Y) n).symm (f.comp (eval t)))) a ≠ f x
  rw [Equiv.apply_symm_apply]
  exact fun e => hw t ht a (hi e)

lemma push_single (f : C(X,Y)) (q : C(simplex n,X)) (k : ℤ) :
    pushZ f n (Finsupp.single ((simplexEquiv (TopCat.of X) n).symm q) k) =
      Finsupp.single ((simplexEquiv (TopCat.of Y) n).symm (f.comp q)) k := by
  have h (Z : Type) [TopologicalSpace Z] (s : Simplex (TopCat.of Z) n) :
      Finsupp.single s k = k • unitChain s := by
    simp [unitChain,Finsupp.smul_single]
  rw [h X,h Y,map_zsmul,pushZ_unit]
  unfold eval
  rw [Equiv.apply_symm_apply]

open P202Specs.RelativeSingularChains P202Specs.LocalOrientation CategoryTheory
open P202.LocalOrientation P202Specs.PrismHomotopy MarkedLinearDegree
open P202Specs.SingularChains
set_option backward.defeqAttrib.useBackward true

/-- Use the same excision isomorphism for both projections. The homotopy
identifies the first projection with the second followed by the matrix A. -/
lemma local_maps [T2Space X] (y : X) (f g : C(X,V n)) (A : Square n) (ha : A.det ≠ 0)
    (h : ∀ᶠ z in 𝓝 y, ∀ s : I, (f z - f y) + s.val •
      ((A.mulVec (g z) - A.mulVec (g y)) - (f z - f y)) = 0 → z = y) :
    ∃ U : Set X, IsOpen U ∧ y ∈ U ∧
    ∃ (hf : ∀ z ∈ U, f z = f y → z = y) (hg : ∀ z ∈ U, g z = g y → z = y)
      (J K : (homologyZ n).obj (localPair X y) ⟶ (homologyZ n).obj (origin n)),
      (homologyZ n).map (openSupportInclusion U {y}) ≫ J =
        (homologyZ n).map (restricted f hf) ∧
      (homologyZ n).map (openSupportInclusion U {y}) ≫ K =
        (homologyZ n).map (restricted g hg) ∧ J = K ≫ act A ha := by
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp h
  have hf (z) (hz : z ∈ U) (e : f z = f y) : z = y := hU hz 0 (by simp [e])
  have hg (z) (hz : z ∈ U) (e : g z = g y) : z = y := hU hz 1 (by simp [e])
  let H : PairHomotopy (restricted f hf) (restricted g hg ≫ linearPair A ha) := {
    homotopy := {
      toFun := fun z => (f z.2.val - f y) + z.1.val •
        ((A.mulVec (g z.2.val) - A.mulVec (g y)) - (f z.2.val - f y))
      continuous_toFun := by
        have c : Continuous (fun z : I × U => z.2.val) := continuous_subtype_val.comp continuous_snd
        have d := (f.continuous.comp c).sub (continuous_const (y := f y))
        exact d.add ((continuous_subtype_val.comp continuous_fst).smul
          (((continuous_const.matrix_mulVec (g.continuous.comp c)).sub continuous_const).sub d))
      map_zero_left := by
        intro z
        change _ = f z.val - f y
        simp
      map_one_left := by
        intro z
        change _ = A.mulVec (g z.val - g y)
        simp [Matrix.mulVec_sub] }
    preserves := fun s z e => z.property (hU z.val.property s e) }
  let F := homologyZ n
  let a := F.map (openSupportInclusion U {y})
  have hi : IsIso a := openSupportInclusion_isIso ℤ U ho _ isClosed_singleton
    (singleton_subset_iff.mpr hy) n
  refine ⟨U,ho,hy,hf,hg,inv a ≫ F.map (restricted f hf),inv a ≫ F.map (restricted g hg),
    IsIso.hom_inv_id_assoc a _,IsIso.hom_inv_id_assoc a _,?_⟩
  have e : F.map (restricted f hf) = F.map (restricted g hg ≫ linearPair A ha) :=
    (P202.PrismHomotopy.relativeHomology ℤ ℤ H (n : ℤ)).1
  rw [e,Functor.map_comp,Category.assoc]

lemma interior_projected {y : M} (hy : M.model.IsInteriorPoint y)
    (f : M → V n) (hf : ContMDiff M.model 𝓘(ℝ,V n) ∞ f)
    (hb : Function.Bijective (diffAt f y))
    (q : C(simplex n,M)) (h : range q ∈ 𝓝 y) {r : ℝ} (hr : 0 < r)
    (a : V n) (he : ∀ t, f (q t) - a = coords r t) :
    ∃ p, InteriorPoint p ∧ q p = y := by
  obtain ⟨p,hp⟩ := mem_of_mem_nhds h
  obtain ⟨e,ho,heq⟩ := inverse_chart hy f hf hb
  refine ⟨p,interior_of_range hr ?_,hp⟩
  rw [← he p,hp,← heq _ ho]
  have ht : Tendsto (fun v => v + a) (𝓝 (e y - a)) (𝓝 (e y)) := by
    simpa only [sub_add_cancel] using
      (show Tendsto (fun v : V n => v + a) (𝓝 (e y - a)) (𝓝 (e y - a + a)) from
        tendsto_id.add tendsto_const_nhds)
  have hs := e.symm.continuousAt (e.map_source ho)
  unfold ContinuousAt at hs
  rw [e.left_inv ho] at hs
  filter_upwards [ht.eventually (e.open_target.eventually_mem (e.map_source ho)),
    ht.eventually (hs.eventually (show ∀ᶠ z in 𝓝 y, z ∈ range q from h))] with v hv hq
  obtain ⟨t,ht'⟩ := hq
  refine ⟨t,?_⟩
  rw [← he,ht',← heq _ (e.map_target hv),e.right_inv hv,add_sub_cancel_right]

/-- Compare the two integral coefficients at y. Only the second projection
is required to be centered at y and normalized on the given frame. -/
theorem compare_charts {y : M} (hy : M.model.IsInteriorPoint y)
    (hn : M.dim = n) (b : Frame M y)
    (f g : M → V n) (hf : ContMDiff M.model 𝓘(ℝ,V n) ∞ f)
    (hg : ContMDiff M.model 𝓘(ℝ,V n) ∞ g)
    (hb : ∀ i, diffAt g y (b i) = Pi.single (Fin.cast hn i) 1)
    (A : Square M.dim) (ha : A.det ≠ 0)
    (he : ∀ i j, A i j = diffAt f y (b j) (Fin.cast hn i))
    {c : ZChain M n} (hc : fundamental ∅ c)
    {q q' : C(simplex n,M)} {k l : ℤ}
    (hk : relZero {y}ᶜ (c - Finsupp.single (ordered q) k))
    (hl : relZero {y}ᶜ (c - Finsupp.single (ordered q') l))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (a : V n)
    (eq : ∀ t, f (q t) - a = coords r t)
    (eq' : ∀ t, g (q' t) - g y = coords s t) :
    (l : ℝ) = (if 0 < A.det then 1 else -1) * (k : ℝ) := by
  obtain ⟨B,hB,hd,hbij⟩ := compare_matrix hn b _ _ hb A ha he
  have hne : B.det ≠ 0 := hB.symm ▸ ha
  let L := B.toLin'.toContinuousLinearMap
  have hD : diffAt f y = diffAt (L ∘ g) y := by
    rw [hd]
    exact ContinuousLinearMap.ext fun v => (NormalBundles.post hg L y v).symm
  have h := close_smooth hy hf (L.contMDiff.comp hg) hD hbij
  obtain ⟨U,ho,hu,hf',hg',J,K,hJ,hK,e⟩ :=
    local_maps y ⟨f,hf.continuous⟩ ⟨g,hg.continuous⟩ B hne h
  obtain ⟨p,hp,ep⟩ := interior_projected hy f hf hbij q (coefficient_range hc q k hk) hr a eq
  obtain ⟨p',hp',ep'⟩ := interior_projected hy g hg (basis_bijective hn b _ hb)
    q' (coefficient_range hc q' l hl) hs (g y) eq'
  rw [← hB]
  refine coefficients c (SmoothBoundaryOrientation.cycle_mono (empty_subset _) hc.1) q q' k l hk hl B hne J
    (eval_chart ho hu _ _ J hJ q hp ep hr ?_) ?_
  · intro t
    change f (q t) - f y = _
    rw [← eq,← eq,ep,sub_sub_sub_cancel_right]
  · obtain ⟨w,hw,ew⟩ := eval_chart ho hu _ _ K hK q' hp' ep' hs (fun t => by
      change g (q' t) - g y = _
      rw [← eq',← eq',ep',sub_self,sub_zero])
    exact ⟨w,hw,by rw [e,← Category.assoc,ew]⟩

open NormalSpec NormalMapSpec
lemma closed_interior (h : GEO12.Closed M) (x : M) : M.model.IsInteriorPoint x :=
  (M.model.isInteriorPoint_or_isBoundaryPoint x).resolve_right (by
    change x ∉ M.model.boundary M
    simp [h.2])

theorem degree_comparison {d : ℕ} (hn : M.dim = n) (hM : GEO12.Closed M)
    {u : M → V d} (hu : Embedded M u) {c : ZChain M n} (hc : fundamental ∅ c) :
    DegreeComparison hn u c := by
  rintro x P r q hr he y b k l hk ⟨Q,s,q',hb,hs,_,he',h⟩ ha
  let f := P.toContinuousLinearMap
  let g := Q.toContinuousLinearMap
  refine compare_charts (closed_interior hM y) hn b (f ∘ u) (g ∘ u)
    (f.contMDiff.comp hu.1) (g.contMDiff.comp hu.1) ?_ _ ha ?_ hc hk
    (signed_relZero h) hr hs (P (u x)) ?_ ?_
  · exact fun i => (NormalBundles.post hu.1 g y (b i)).trans (hb i)
  · exact fun i j => congrFun (NormalBundles.post hu.1 f y (b j)).symm _
  · intro t
    rw [← he,map_sub]
    rfl
  · intro t
    rw [← he',map_sub]
    rfl

end IndexGeometry.TOP08.Marking.Local
namespace IndexGeometry.TOP08.MarkedLocalDegree
open Marking.Local
theorem orient : MarkedLocalDegreeSpec.orient := by
  intro n S
  exact local_of_degree S fun _ hu _ _ hc => degree_comparison S.dim S.closed hu hc
end IndexGeometry.TOP08.MarkedLocalDegree

namespace IndexGeometry.TOP08.Marking.Local
open GEO12 TOP05.BordismSpec NormalSpec NormalMapSpec PDSpec
open DualCells FlagComparison P202Specs.SpheresDisks P202Specs.SingularChains Set
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {n : ℕ} {X : TopCat.{0}} {A B : Oriented X}

lemma change_cycle {Y : Type} [TopologicalSpace Y] {T : Set Y} {x : Y}
    (h : x ∉ T) (a b : cycles (X := TopCat.of Y) T n)
    (e : cls a = cls b) {z : ZChain Y n} (hz : relZero {x}ᶜ (b.val - z)) :
    relZero {x}ᶜ (a.val - z) := by
  have hs : T ⊆ {x}ᶜ := fun _ hu he => h ((show _ = x from he) ▸ hu)
  have hh := relZero_sub hz (relZero_mono hs
    (SmoothBoundaryOrientation.representative_difference b a e.symm))
  rw [sub_sub_sub_cancel_left] at hh
  exact hh

lemma chart_witness (R : Representative n A) (hR : GEO12.Closed R.M)
    (c : cycles (X := space R.M) (NormalMapSpec.bd R.M) n) (hc : cls c = R.z) (x : R.M) :
    ∃ (b : Frame R.M x) (f : R.M → V n) (q : C(simplex n,R.M)) (r : ℝ) (k : ℤ),
      ContMDiff R.M.model 𝓘(ℝ,V n) ∞ f ∧ 0 < r ∧ (k : ℝ) = R.o.sign x b ∧
      (∀ i, diffAt f x (b i) = Pi.single (Fin.cast R.dim i) 1) ∧
      (∀ t, f (q t) - f x = coords r t) ∧
      relZero {x}ᶜ (c.val - Finsupp.single (ordered q) k) := by
  have hx : x ∉ NormalMapSpec.bd R.M := by rw [show NormalMapSpec.bd R.M = ∅ from hR.2]; simp
  obtain ⟨b,P,r,s,d,k,hr,hk,hb,_,he,hd,a,w,ha,hw,haw⟩ := R.fundamental x hx
  let L := P.toContinuousLinearMap
  let q := simplexEquiv (space R.M) n s
  refine ⟨b,L ∘ R.b.emb,q,r,k,L.contMDiff.comp R.b.regular.1,hr,hk,?_,?_,?_⟩
  · exact fun i => (NormalBundles.post R.b.regular.1 L x (b i)).trans (hb i)
  · intro t
    change P _ - P _ = _
    rw [← map_sub]
    exact funext (he t)
  · apply change_cycle hx c d (hc.trans hd.symm)
    have H := SmoothBoundaryOrientation.representative_difference a w haw
    rw [ha,hw] at H
    unfold ordered q
    rw [Equiv.symm_apply_apply]
    exact H

lemma transported_chart (R : Representative n A) (Q : Representative n B)
    (D : Q.M ≃ₜ R.M) (hd : Smooth Q.M R.M D) (hi : Smooth R.M Q.M D.symm)
    (y : Q.M) (b : Frame Q.M y)
    (g : Q.M → V n) (hg : ContMDiff Q.M.model 𝓘(ℝ,V n) ∞ g)
    (hb : ∀ i, diffAt g y (b i) = Pi.single (Fin.cast Q.dim i) 1)
    (L : Tangent Q.M y ≃ₗ[ℝ] Tangent R.M (D y))
    (hL : ∀ v, L v = mfderiv Q.M.model R.M.model D y v)
    (j : Fin R.M.dim) :
    diffAt (g ∘ D.symm) (D y)
      (((b.map L).reindex (finCongr (Q.dim.trans R.dim.symm))) j) =
        Pi.single (Fin.cast R.dim j) 1 := by
  let e := finCongr (Q.dim.trans R.dim.symm)
  obtain ⟨i,rfl⟩ := e.surjective j
  change diffAt _ _ (((b.map L).reindex e) (e i)) = _
  rw [Module.Basis.reindex_apply,e.symm_apply_apply,Module.Basis.map_apply,hL,
    inverse_diff D hd hi hg,hb]
  congr 2
end IndexGeometry.TOP08.Marking.Local

namespace IndexGeometry.TOP08.MarkedLocalDegree
open Marking.Local GEO12 TOP05.BordismSpec NormalSpec NormalMapSpec PDSpec
open DualCells FlagComparison P202Specs.SpheresDisks P202Specs.SingularChains Set
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

/-- Push the second witnessing simplex forward by D and pull its projection
back by the inverse. Compare the witnessing frames first, then use the
orientation change law for arbitrary frames. -/
theorem naturality : MarkedLocalDegreeSpec.naturality := by
  intro n X A B R Q hR _ hQ _ D hd hi hdeg hgen _ y b
  obtain ⟨c,hc,hfund⟩ := hgen
  obtain ⟨_,d,w,hdz,hwz,he⟩ := hdeg
  obtain ⟨a,f,q,r,k,hf,hr,hk,hfa,eq,hq⟩ := chart_witness R hR c hc (D y)
  obtain ⟨b₀,g,q',s,l,hg,hs,hl,hgb,eq',hq'⟩ := chart_witness Q hQ d hdz y
  let F : C(Q.M,R.M) := ⟨D,D.continuous⟩
  have hp : relZero {D y}ᶜ (c.val - Finsupp.single (ordered (F.comp q')) l) := by
    have hx : D y ∉ NormalMapSpec.bd R.M := by
      rw [show NormalMapSpec.bd R.M = ∅ from hR.2]
      simp
    apply change_cycle hx c w (hc.trans hwz.symm)
    have H := push_zero F D.injective y hq'
    change pushZ F n d.val = w.val at he
    unfold Marking.Local.ordered at H
    rw [map_sub,he,push_single] at H
    exact H
  let Φ : Q.M ≃ₘ⟮Q.M.model,R.M.model⟯ R.M := ⟨D.toEquiv,hd,hi⟩
  let L : Tangent Q.M y ≃ₗ[ℝ] Tangent R.M (D y) :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv
  let e := Q.dim.trans R.dim.symm
  let a' := (b₀.map L).reindex (finCongr e)
  apply all_frames R.o Q.o e L b₀ _ b
  have hb := transported_chart R Q D hd hi y b₀ g hg hgb L (fun _ => rfl)
  have ha : ∀ i j, a.toMatrix a' i j = diffAt f (D y) (a' j) (Fin.cast R.dim i) := by
    have H := projectedMatrix_eq (M := R.M) (y := D y) (hn := R.dim)
      (u := f) (P := LinearMap.id) (b := a) hfa a'
    exact fun i j => congrArg (fun m => m i j) H.symm
  have hg' : ContMDiff R.M.model 𝓘(ℝ,V n) ∞ (g ∘ D.symm) := hg.comp hi
  have eq'' (t) : (g ∘ D.symm) (F.comp q' t) - (g ∘ D.symm) (D y) = coords s t := by
    change g (D.symm (D (q' t))) - g (D.symm (D y)) = _
    rw [D.symm_apply_apply,D.symm_apply_apply,eq']
  have hfund' : fundamental ∅ c.val := by
    rw [← show NormalMapSpec.bd R.M = ∅ from hR.2]
    exact hfund
  have h := compare_charts (closed_interior hR (D y)) R.dim a' f _ hf hg' hb
    (a.toMatrix a') (a.isUnit_det a').ne_zero ha hfund' hq hp hr hs (f (D y)) eq eq''
  change R.o.sign (D y) a' = _
  rw [R.o.change (D y) a a',← hk,← hl,h]
end IndexGeometry.TOP08.MarkedLocalDegree
