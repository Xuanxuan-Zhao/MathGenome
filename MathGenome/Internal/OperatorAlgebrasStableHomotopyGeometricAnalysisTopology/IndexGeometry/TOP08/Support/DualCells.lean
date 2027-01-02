import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagCap

/-! Cap duality for compact triangulated PL manifold pairs.

The flag comparison and dual block calculation use the same singular simplices,
first-vertex fibres and transported front cap as the statement here. We construct
the oriented flag representative, compare caps on homologous representatives,
and choose one boundary collar for all relative cochains. -/

noncomputable section
open Classical P202Specs.SingularChains CategoryTheory
open IndexGeometry.TOP08.FlagComparison

namespace IndexGeometry.TOP08.DualCells
open LocalSpec Structures
open FlagCap (cap_relative cap_boundary cap_zero capLinear flag_separation cap_support)
universe v
variable {X : Type} [TopologicalSpace X] {n p q : ℕ}
variable (L : System.{0,v} X)
set_option backward.isDefEq.respectTransparency false

theorem cap_homologous {A B T : Set X} (h : T ⊆ A ∨ T ⊆ B)
    (e : p+q=n) (a : Co L p) (ha : cocycle L A a)
    (w z : ZChain X n) (hz : relZero T (w-z)) :
    bounds L B (cap L e a w - cap L e a z) := by
  subst n
  obtain ⟨c,hc⟩ := hz
  have H := cap_relative L h (q := q) rfl a ha.1 (w-z-integralD X (p+q) c) hc
  have E : cap L (q := q) rfl a (integralD X (p+q) c) =
      (-1 : ℤ)^p • d L q (cap L (q := q+1) (by omega) a c) := by
    rw [← cap_boundary L, ha.2, cap_zero, zero_add]
  refine ⟨(-1 : ℤ)^p • cap L (q := q+1) (by omega) a c, ?_⟩
  rw [map_zsmul, ← E]
  change onSet L B (capLinear L (q := q) rfl a (w-z-integralD X (p+q) c)) at H
  rw [map_sub, map_sub] at H
  exact H

variable {V : Type} {K : Structures.Complex V}

theorem flag_neighborhood [T2Space X] {h : Triangulation K X} {B : Set X}
    (hb : faceClosed h B) (w : ZChain X n) (hw : oriented h w) :
    ∃ U : Set X, IsOpen U ∧ B ⊆ U ∧ ∀ L : System.{0,v} X,
      ∀ p q (e : p+q=n) (a : Co L p), vanishes L B a → onSet L Uᶜ (cap L e a w) := by
  let region (p q : ℕ) (e : p+q=n) (s : S X n) : Set X :=
    if inside B (front e s) then Set.univ else (Set.range (eval (back e s)))ᶜ
  let U := ⋂ p ∈ Finset.range (n+1), ⋂ q ∈ Finset.range (n+1),
    ⋂ e : p+q=n, ⋂ s ∈ w.support, region p q e s
  refine ⟨U, ?_, ?_, ?_⟩
  · refine isOpen_biInter_finset fun p _ => isOpen_biInter_finset fun q _ =>
      isOpen_iInter_of_finite fun e => isOpen_biInter_finset fun s _ => ?_
    unfold region
    split
    · exact isOpen_univ
    · exact (isCompact_range (eval (back e s)).continuous).isClosed.isOpen_compl
  · intro x hx
    simp only [U, Set.mem_iInter]
    intro p _ q _ e s hs
    unfold region
    split
    · exact Set.mem_univ _
    · rename_i hn
      have Ho := (flag_separation hb e s ((hw.1 s).mp hs)).resolve_left hn
      rintro ⟨t,rfl⟩
      exact Ho t hx
  · intro L p q e a ha
    apply cap_support L e a ha
    intro s hs
    by_cases H : inside B (front e s)
    · exact Or.inl H
    right
    intro t ht
    simp only [U, Set.mem_iInter] at ht
    have hm := ht p (Finset.mem_range.mpr (by omega)) q (Finset.mem_range.mpr (by omega)) e s hs
    unfold region at hm
    rw [ite_eq_right H] at hm
    exact hm ⟨t,rfl⟩

end IndexGeometry.TOP08.DualCells

namespace IndexGeometry.TOP08.DualCells
open LocalSpec P202Specs.Topology SubgroupCover JointTopology.Homotopy HCover.Spec
open P202.Topology.SubgroupCoverConstruction
open private simply from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagComparison
open scoped Topology
variable {X : Type} [TopologicalSpace X] {b : X} {n : ℕ}
set_option backward.isDefEq.respectTransparency false

open Convexity in
private theorem simplex_local (n : ℕ) : LocallyPathConnectedSpace (D n) := by
  let e : D n ≃ₜ (stdSimplex ℝ (Fin (n+1))) :=
    ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).toHomeomorph).trans
      (Homeomorph.setCongr (by
        rw [StdSimplex.range_toFun_comp_weights]
        ext a
        simp [stdSimplex]))
  letI : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n+1))) :=
    (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  exact e.symm.isQuotientMap.locallyPathConnectedSpace

abbrev Label (b : X) (n : ℕ) := Σ s : S X n, PathClass b (pt s)

def pathAt (s : S X n) (a : PathClass b (pt s)) (x : D n) : PathClass b (eval s x) :=
  a.trans ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (base n) x)).map (eval s))

lemma pathAt_base (s : S X n) (a : PathClass b (pt s)) : pathAt s a (base n) = a := by
  letI := simply n
  unfold pathAt
  rw [show Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (base n) (base n)) =
    Path.Homotopic.Quotient.refl _ from Subsingleton.elim _ _]
  exact Path.Homotopic.Quotient.trans_refl a

lemma pathAt_step (s : S X n) (a : PathClass b (pt s)) {x y : D n} (r : Path x y) :
    (pathAt s a x).trans (Path.Homotopic.Quotient.mk (r.map (eval s).continuous)) =
      pathAt s a y := by
  letI := simply n
  let u := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (base n) x)
  let v := Path.Homotopic.Quotient.mk r
  have H : (u.trans v).map (eval s) = (u.map (eval s)).trans (v.map (eval s)) :=
    (FundamentalGroupoid.map (eval s)).map_comp u v
  change (a.trans (u.map (eval s))).trans (v.map (eval s)) = _
  rw [Path.Homotopic.Quotient.trans_assoc, ← H]
  exact congrArg (fun w : PathClass (base n) y => a.trans (w.map (eval s)))
    (Subsingleton.elim _ _)

def liftMap (s : S X n) (a : PathClass b (pt s)) : C(D n, Total b) where
  toFun x := mkClass ⊥ (pathAt s a x)
  continuous_toFun := by
    letI := simplex_local n
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨z,c,U,hU,_,rfl⟩
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change mkClass ⊥ (pathAt s a x) ∈ sheet ⊥ c U at hx
    obtain ⟨W, ⟨ho,hw,hpc⟩, hsub⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
      ((hU.1.preimage (eval s).continuous).mem_nhds (sheet_endpoint_mem ⊥ c hx))
    apply Filter.mem_of_superset (ho.mem_nhds hw)
    intro y hy
    obtain ⟨r,hr⟩ := hpc.joinedIn x hw y hy
    change mkClass ⊥ (pathAt s a y) ∈ sheet ⊥ c U
    rw [← sheet_recenter ⊥ c (pathAt s a x) hx]
    exact ⟨r.map (eval s).continuous, fun t => hsub (hr t),
      congrArg (mkClass ⊥) (pathAt_step s a r)⟩

def liftSimplex (u : Label b n) : S (Total b) n :=
  (simplexEquiv (TopCat.of (Total b)) n).symm (liftMap u.1 u.2)

lemma lift_eval (u : Label b n) (x : D n) :
    eval (liftSimplex u) x = mkClass ⊥ (pathAt u.1 u.2 x) := rfl

lemma lift_base (u : Label b n) : pt (liftSimplex u) = mkClass ⊥ u.2 :=
  congrArg (mkClass ⊥) (pathAt_base u.1 u.2)

lemma lift_face (s : S X (n+1)) (a : PathClass b (pt s)) (i : Fin (n+2)) :
    face i (liftSimplex (b := b) (n := n+1) ⟨s,a⟩) =
      liftSimplex (b := b) (n := n) ⟨face i s, pathAt s a (faceInclusion i (base n))⟩ := by
  apply (simplexEquiv _ _).injective
  ext x : 1
  have H := pathAt_step s a ((PathConnectedSpace.somePath (base n) x).map
    (faceInclusion i).continuous)
  exact congrArg (mkClass ⊥) H.symm

lemma lift_injective : Function.Injective (liftSimplex (b := b) (n := n)) := by
  rintro ⟨s,a⟩ ⟨t,c⟩ h
  have E : s = t := by
    apply (simplexEquiv _ _).injective
    ext x : 1
    exact congrArg (fun u : S (Total b) n => endpoint ⊥ (eval u x)) h
  subst t
  have H := congrArg (@pt (Total b) _ n) h
  rw [lift_base, lift_base] at H
  exact congrArg (Sigma.mk s) (HCover.class_injective H)

variable [LocallyPathConnectedSpace X] (hs : SemilocallySimplyConnected X)
include hs in
lemma same_lift (f g : C(D n, Total b)) (h : ∀ x, endpoint ⊥ (f x) = endpoint ⊥ (g x))
    (h0 : f (base n) = g (base n)) : f = g := by
  have H (x : D n) : ∀ᶠ y in 𝓝 x, f y = g y ↔ f x = g x := by
    obtain ⟨U,hx,_,hu⟩ := neighborhoodBasis X hs (f x).1 Set.univ isOpen_univ trivial
    have hy : (g x).1 ∈ U := (show (f x).1 = (g x).1 from h x) ▸ hx
    let a := (f x).2.out
    let c := (g x).2.out
    have hf : f x ∈ sheet ⊥ a U := by
      have he : mkClass ⊥ a = f x := congrArg (Sigma.mk _) (Quotient.out_eq _)
      exact Eq.mp (congrArg (fun q => q ∈ sheet ⊥ a U) he) (center_mem_sheet ⊥ a hx)
    have hg : g x ∈ sheet ⊥ c U := by
      have he : mkClass ⊥ c = g x := congrArg (Sigma.mk _) (Quotient.out_eq _)
      exact Eq.mp (congrArg (fun q => q ∈ sheet ⊥ c U) he) (center_mem_sheet ⊥ c hy)
    filter_upwards [((sheet_isOpen ⊥ a hu hx).preimage f.continuous).mem_nhds hf,
      ((sheet_isOpen ⊥ c hu hy).preimage g.continuous).mem_nhds hg] with y fy gy
    rcases sheets_disjoint_or_eq ⊥ a c U with hd | he
    · exact ⟨fun e => (Set.disjoint_left.mp hd fy (e.symm ▸ (show g y ∈ sheet ⊥ c U from gy))).elim,
        fun e => (Set.disjoint_left.mp hd hf (e.symm ▸ hg)).elim⟩
    · have hi := (sheet_bijOn ⊥ a hu hx).injOn
      exact ⟨fun _ => hi hf (he.symm ▸ hg) (h x),
        fun _ => hi fy (he.symm ▸ (show g y ∈ sheet ⊥ c U from gy)) (h y)⟩
  have cl : IsClopen {x | f x = g x} := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun x hx => (H x).mono fun y hy => mt hy.mp hx
    · exact isOpen_iff_mem_nhds.mpr fun x hx => (H x).mono fun y hy => hy.mpr hx
  ext x : 1
  exact (show x ∈ {x | f x = g x} by rw [cl.eq_univ ⟨_,h0⟩]; trivial)

include hs in
lemma lift_surjective : Function.Surjective (liftSimplex (b := b) (n := n)) := by
  intro t
  let P : C(Total b,X) := ⟨endpoint ⊥, endpoint_continuous ⊥ hs⟩
  let s : S X n := (simplexEquiv (TopCat.of X) n).symm (ContinuousMap.comp (β := Total b) P (@eval (Total b) _ n t))
  let a : PathClass b (pt s) := (pt t).2.out
  refine ⟨⟨s,a⟩, (simplexEquiv _ _).injective ?_⟩
  apply same_lift hs
  · intro x; rfl
  · change pt (liftSimplex (n := n) (b := b) ⟨s,a⟩) = pt t
    rw [lift_base]
    exact congrArg (Sigma.mk (pt t).1) (Quotient.out_eq (pt t).2)

def liftEquiv (b : X) (n : ℕ) (h : SemilocallySimplyConnected X) :
    Label b n ≃ S (Total b) n :=
  Equiv.ofBijective liftSimplex ⟨lift_injective, lift_surjective h⟩

def flatten (b : X) (n : ℕ) : Cn (regular b) n ≃+ (Label b n →₀ ℤ) :=
  (sigmaFinsuppAddEquivDFinsupp (η := fun s : S X n => PathClass b (pt s))).symm

def liftChains (b : X) (n : ℕ) (h : SemilocallySimplyConnected X) :
    Cn (regular b) n ≃+ ZChain (Total b) n :=
  (flatten b n).trans (Finsupp.domCongr (liftEquiv b n h))

lemma lift_single (s : S X n) (a : PathClass b (pt s)) (m : ℤ) :
    liftChains b n hs (incl (regular b) s (Finsupp.single a m)) =
      Finsupp.single (liftSimplex (b := b) (n := n) ⟨s,a⟩) m := by
  have H : flatten b n (incl (regular b) s (Finsupp.single a m)) =
      Finsupp.single ⟨s,a⟩ m := by
    apply (flatten b n).symm.injective
    rw [AddEquiv.symm_apply_apply]
    exact (sigmaFinsuppEquivDFinsupp_single (⟨s,a⟩ : Label b n) m).symm
  unfold liftChains
  rw [AddEquiv.trans_apply, H]
  exact Finsupp.equivMapDomain_single (liftEquiv b n hs) _ _

lemma lift_coeff (z : Cn (regular b) n) (u : Label b n) :
    liftChains b n hs z (liftSimplex u) = z u.1 u.2 := by
  change Finsupp.equivMapDomain (liftEquiv b n hs) (flatten b n z) (liftEquiv b n hs u) = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  rfl

lemma lift_support (B : Set X) (z : Cn (regular b) n) :
    onSet (regular b) B z ↔ supported (endpoint ⊥ ⁻¹' B) (liftChains b n hs z) := by
  constructor
  · intro hz t ht
    obtain ⟨u,rfl⟩ := lift_surjective hs t
    change inside B u.1
    by_contra hn
    apply Finsupp.mem_support_iff.mp ht
    rw [lift_coeff, hz _ hn]
    rfl
  · intro hz s hn
    apply Finsupp.ext
    intro a
    have h := lift_coeff hs z (⟨s,a⟩ : Label b n)
    exact h.symm.trans (not_ne_iff.mp fun hne =>
      hn (hz _ (Finsupp.mem_support_iff.mpr hne)))

lemma edge_regular (s : S X (n+1)) (a : PathClass b (pt s)) (m : ℤ) (i : Fin (n+2)) :
    edge (regular b) s i (Finsupp.single a m) =
      Finsupp.single (pathAt s a (faceInclusion i (base n))) m :=
  Finsupp.equivMapDomain_single (appendPath b
    ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (base (n+1))
      (faceInclusion i (base n)))).map (eval s))) a m

lemma lift_d (z : Cn (regular b) (n+1)) :
    liftChains b n hs (d (regular b) n z) =
      integralD (Total b) n (liftChains b (n+1) hs z) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | of s x =>
    change PathClass b (pt s) →₀ ℤ at x
    change liftChains b n hs (d (regular b) n (incl (regular b) s x)) =
      integralD (Total b) n (liftChains b (n+1) hs (incl (regular b) s x))
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single a m =>
      rw [lift_single, d_incl, map_sum]
      have H (t : S (Total b) (n+1)) :
          integralD (Total b) n (Finsupp.single t m) =
          ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Finsupp.single (face i t) m :=
        P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
      rw [H]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, edge_regular, lift_single, lift_face]

include hs in
theorem lifted_of_local (b : X) (B : Set X) : lifted b B := by
  refine ⟨fun n => liftChains b n hs, fun _ => lift_d hs, fun _ => lift_support hs B, ?_⟩
  intro k s a
  exact ⟨liftSimplex (⟨s,a⟩ : Label b k), fun _ => rfl, lift_base _, lift_single hs s a 1⟩

open SmoothManifolds.ModelData Structures

theorem model_semilocal (M : PLManifold) : SemilocallySimplyConnected M := by
  intro x
  obtain ⟨c,_,hx⟩ := M.data.covers x
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp c.open_target (c x) (c.map_source hx)
  let V := Metric.ball (c x) r
  have hv : V ⊆ c.symm.source := hsub
  have hsc : IsSimplyConnected V := by
    rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image]
    have E : Subtype.val '' V = Metric.ball (c x).val r ∩ modelSet M.dim M.kind := by
      change Subtype.val '' (Subtype.val ⁻¹' Metric.ball (c x).val r :
        Set (ModelSpace M.dim M.kind)) = _
      rw [Set.image_preimage_eq_inter_range, Subtype.range_val]
    rw [E]
    have := ((convex_ball (c x).val r).inter (SmoothManifolds.convex_modelSet M.dim M.kind)).contractibleSpace
      ⟨(c x).val, Metric.mem_ball_self hr, (c x).property⟩
    exact inferInstanceAs (SimplyConnectedSpace _)
  letI := hsc.simplyConnectedSpace
  have he := c.symm.homeomorphOfImageSubsetSource hv (rfl : c.symm '' V = c.symm '' V)
  have hu : IsSimplyConnected (c.symm '' V) := he.symm.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨_, c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hv,
    ⟨c x, Metric.mem_ball_self hr, c.left_inv hx⟩, ?_⟩
  intro a ha
  obtain ⟨F,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hu).2 x a ha
  exact congrArg ofClass (Path.Homotopic.Quotient.eq.mpr ⟨F⟩)

theorem lifted_boundary (M : PLManifold) (b : M) : lifted b (bd M) := by
  letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace M.data
  exact lifted_of_local (model_semilocal M) b (bd M)

end IndexGeometry.TOP08.DualCells

namespace IndexGeometry.TOP08.DualCells
open Structures SmoothManifolds.ModelData Set
variable {V : Type} {K : Structures.Complex V}

theorem uniform_boundary_avoidance (M : PLManifold) (h : Triangulation K M)
    (w : ZChain M M.dim) (hw : oriented h w) :
    ∃ U : Set M, IsOpen U ∧ bd M ⊆ U ∧ ∀ L : LocalSpec.System.{0,v} M,
      ∀ p q (e : p+q=M.dim) (a : Co L p), vanishes L (bd M) a → onSet L Uᶜ (cap L e a w) := by
  letI := M.data.hausdorff
  exact flag_neighborhood (boundary_subcomplex M h) w hw

end IndexGeometry.TOP08.DualCells

namespace IndexGeometry.TOP08.DualCells
open Set
variable {X : Type} [TopologicalSpace X] {B O : Set X}

/-- A variable thickness extension of X along B, stationary outside O.
The boundary itself maps to the top, whose height is allowed to vanish. -/
structure Layer (B O : Set X) where
  F : C(X, X × ℝ)
  inj : Function.Injective F
  fixed : ∀ x ∉ O, F x = (x,0)
  top : ∀ x ∈ B, (F x).1 = x
  nonneg : ∀ x, 0 ≤ (F x).2
  over : ∀ x, 0 < (F x).2 → (F x).1 ∈ B
  bound : ∀ x, (F x).1 ∈ B → (F x).2 ≤ (F (F x).1).2
  floor : ∀ x, ∃ y, F y = (x,0)
  fill : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → t ≤ (F x).2 → ∃ y, F y = (x,t)

namespace Layer

def trivialLayer (B O : Set X) : Layer B O where
  F := ⟨fun x => (x,0),by fun_prop⟩
  inj := fun _ _ e => congrArg Prod.fst e
  fixed _ _ := rfl
  top _ _ := rfl
  nonneg _ := le_rfl
  over _ h := (lt_irrefl _ h).elim
  bound _ _ := le_rfl
  floor x := ⟨x,rfl⟩
  fill x _ t ht ht' := ⟨x,Prod.ext rfl (le_antisymm ht ht')⟩

variable (a b : Layer B O)

def stacked (x : X) : X × ℝ := ((b.F (a.F x).1).1,(b.F (a.F x).1).2 + (a.F x).2)

lemma stacked_top (x : X) (hx : x ∈ B) :
    a.stacked b x = (x,(b.F x).2 + (a.F x).2) := by
  simp only [stacked,a.top x hx,b.top x hx]

lemma recover (x : X) : (a.F x).2 =
    max 0 ((a.stacked b x).2 - (b.F (a.stacked b x).1).2) := by
  unfold stacked
  dsimp
  by_cases h : (a.F x).1 ∈ B
  · rw [b.top _ h, add_sub_cancel_left,max_eq_right (a.nonneg x)]
  have E : (a.F x).2 = 0 := le_antisymm (le_of_not_gt (fun t => h (a.over x t))) (a.nonneg x)
  rw [E,add_zero,max_eq_left]
  exact sub_nonpos.mpr (by
    by_cases k : (b.F (a.F x).1).1 ∈ B
    · exact b.bound _ k
    · exact (le_of_not_gt (fun t => k (b.over _ t))).trans (b.nonneg _))

def stack : Layer B O where
  F := ⟨a.stacked b, by unfold stacked; fun_prop⟩
  inj := by
    intro x y e
    change a.stacked b x = a.stacked b y at e
    have H : (a.F x).2 = (a.F y).2 := by rw [a.recover b x,e,← a.recover b y]
    apply a.inj
    apply Prod.ext _ H
    apply b.inj
    refine Prod.ext ?_ ?_
    · have h := congrArg Prod.fst e
      exact h
    have G := congrArg Prod.snd e
    unfold stacked at G
    dsimp at G
    rw [H] at G
    exact add_right_cancel G
  fixed := by
    intro x h
    change a.stacked b x = _
    simp [stacked,a.fixed x h,b.fixed x h]
  top x h := congrArg Prod.fst (a.stacked_top b x h)
  nonneg x := add_nonneg (b.nonneg _) (a.nonneg _)
  over := by
    intro x h
    change 0 < (b.F (a.F x).1).2 + (a.F x).2 at h
    change (b.F (a.F x).1).1 ∈ B
    by_cases k : 0 < (a.F x).2
    · rw [b.top _ (a.over x k)]
      exact a.over x k
    · exact b.over _ (by linarith)
  bound := by
    intro x h
    change (a.stacked b x).1 ∈ B at h
    change (a.stacked b x).2 ≤ (a.stacked b (a.stacked b x).1).2
    rw [a.stacked_top b _ h]
    refine add_le_add (b.bound _ h) ?_
    by_cases k : (a.F x).1 ∈ B
    · unfold stacked
      dsimp
      rw [b.top _ k]
      exact a.bound x k
    · exact (le_of_not_gt fun t => k (a.over x t)).trans (a.nonneg _)
  floor := by
    intro x
    obtain ⟨z,hz⟩ := b.floor x
    obtain ⟨y,hy⟩ := a.floor z
    exact ⟨y,show a.stacked b y = _ by simp [stacked,hy,hz]⟩
  fill := by
    intro x hx t ht h
    change t ≤ (a.stacked b x).2 at h
    rw [a.stacked_top b x hx] at h
    dsimp at h
    by_cases k : t ≤ (b.F x).2
    · obtain ⟨z,hz⟩ := b.fill x hx t ht k
      obtain ⟨y,hy⟩ := a.floor z
      exact ⟨y,show a.stacked b y = _ by simp [stacked,hy,hz]⟩
    · obtain ⟨y,hy⟩ := a.fill x hx (t - (b.F x).2) (by linarith) (by linarith)
      exact ⟨y,show a.stacked b y = _ by simp [stacked,hy,b.top x hx]⟩

def region := {x | 0 < (a.F x).2}

lemma region_open : IsOpen a.region := isOpen_lt continuous_const a.F.continuous.snd

lemma assemble (hc : IsCompact B) (h : ∀ x ∈ B, ∃ g : Layer B O, x ∈ g.region) :
    ∃ g : Layer B O, B ⊆ g.region := by
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun g : Layer B O => g.region)
    (fun g => g.region_open) (fun x hx => mem_iUnion.mpr (h x hx))
  suffices ∀ s : Finset (Layer B O), ∃ g : Layer B O,
      ∀ f ∈ s, ∀ x ∈ B, x ∈ f.region → x ∈ g.region by
    obtain ⟨g,hg⟩ := this t
    refine ⟨g,fun x hx => ?_⟩
    obtain ⟨f,hf,he⟩ := mem_iUnion₂.mp (ht hx)
    exact hg f hf x hx he
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨trivialLayer B O,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨u.stack v,?_⟩
    intro f hf x hx he
    change 0 < (u.stacked v x).2
    rw [u.stacked_top v _ hx]
    rcases Finset.mem_insert.mp hf with rfl | k
    · exact add_pos_of_nonneg_of_pos (v.nonneg _) he
    · exact add_pos_of_pos_of_nonneg (hv f k x hx he) (u.nonneg _)

abbrev Time := ↥(Ico (0:ℝ) 1)

theorem collar [T2Space X] [CompactSpace X] (ha : B ⊆ a.region) :
    ∃ c : (↥B × Time) ≃ₜ ↥a.region,
      ∀ x, (c (x, ⟨0, le_rfl, zero_lt_one⟩)).val = x.val := by
  let w (x : B) := (a.F x.val).2
  have hw (x : B) : 0 < w x := ha x.property
  let G (p : B × Time) : X × ℝ := (p.1.val,(1-p.2.val) * w p.1)
  have hg (p : B × Time) : 0 < (G p).2 :=
    mul_pos (sub_pos.mpr p.2.property.2) (hw _)
  have H (p : B × Time) : ∃ y, a.F y = G p :=
    a.fill _ p.1.property _ (hg p).le (by
      change (1-p.2.val) * w p.1 ≤ w p.1
      exact mul_le_of_le_one_left (hw _).le (sub_le_self _ p.2.property.1))
  choose g eg using H
  have cg : Continuous g := by
    apply (a.F.continuous.isClosedEmbedding a.inj).isEmbedding.continuous_iff.mpr
    rw [show a.F ∘ g = G from funext eg]
    unfold G w
    fun_prop
  let j : B × Time → a.region := fun p => ⟨g p,by
    change 0 < (a.F (g p)).2
    rw [eg]
    exact hg p⟩
  let r (y : a.region) : B := ⟨(a.F y.val).1,a.over _ y.property⟩
  let k (y : a.region) : B × Time := (r y,⟨1 - (a.F y.val).2 / w (r y), by
    constructor
    · exact sub_nonneg.mpr ((div_le_one (hw _)).mpr (a.bound _ (r y).property))
    · exact sub_lt_self _ (div_pos y.property (hw _))⟩)
  have cr : Continuous r := (a.F.continuous.comp continuous_subtype_val).fst.subtype_mk _
  have cw : Continuous w := (a.F.continuous.comp continuous_subtype_val).snd
  have ck : Continuous k :=
    cr.prodMk ((continuous_const.sub ((a.F.continuous.comp continuous_subtype_val).snd.div
      (cw.comp cr) (fun y => (hw (r y)).ne'))).subtype_mk _)
  have kj (p : B × Time) : k (j p) = p := by
    have E : r (j p) = p.1 := Subtype.ext (congrArg Prod.fst (eg p))
    refine Prod.ext E (Subtype.ext ?_)
    change 1 - (a.F (g p)).2 / w (r (j p)) = p.2.val
    rw [E,eg]
    change 1 - (1-p.2.val) * w p.1 / w p.1 = p.2.val
    rw [mul_div_cancel_right₀ _ (hw _).ne',sub_sub_cancel]
  have jk (y : a.region) : j (k y) = y := by
    apply Subtype.ext
    apply a.inj
    change a.F (g (k y)) = _
    rw [eg]
    refine Prod.ext rfl ?_
    change (1 - (1 - (a.F y.val).2 / w (r y))) * w (r y) = _
    rw [sub_sub_cancel,div_mul_cancel₀ _ (hw _).ne']
  refine ⟨⟨⟨j,k,kj,jk⟩,cg.subtype_mk _,ck⟩,?_⟩
  intro x
  apply a.inj
  change a.F (g (x,⟨0,le_rfl,zero_lt_one⟩)) = _
  rw [eg]
  exact Prod.ext (a.top _ x.property).symm (by simp [G,w])

end Layer
open scoped unitInterval

/-- A closed coordinate box with a height function vanishing at its sides. -/
structure Box (B O : Set X) (Y : Type) [TopologicalSpace Y] where
  j : C(Y × I, X)
  emb : Topology.IsClosedEmbedding j
  sub : ∀ p, j p ∈ O
  face : ∀ p, j p ∈ B ↔ p.2 = 0
  w : C(Y,ℝ)
  nn : ∀ y, 0 ≤ w y
  inner : ∀ p, 0 < w p.1 → p.2.val < 1 → j p ∈ interior (range j)

namespace Box
variable {Y : Type} [TopologicalSpace Y] (d : Box B O Y)

def shift (p : Y × I) := (1 + d.w p.1) * p.2.val - d.w p.1

lemma shift_le (p : Y × I) : d.shift p ≤ 1 := by
  have := mul_le_of_le_one_right (show 0 ≤ 1 + d.w p.1 by linarith [d.nn p.1]) p.2.property.2
  unfold shift
  linarith

def push (p : Y × I) : Y × I :=
  (p.1,⟨max 0 (d.shift p),le_max_left _ _,max_le zero_le_one (d.shift_le p)⟩)

def movePoint (p : Y × I) : X × ℝ := (d.j (d.push p),max 0 (-d.shift p))

lemma move_cont : Continuous d.movePoint := by
  have hc : Continuous d.shift := by unfold shift; fun_prop
  have hp : Continuous d.push :=
    continuous_fst.prodMk ((continuous_const.max hc).subtype_mk _)
  exact (d.j.continuous.comp hp).prodMk (continuous_const.max hc.neg)

lemma move_inj : Function.Injective d.movePoint := by
  intro p q h
  have e : d.push p = d.push q := d.emb.injective (congrArg Prod.fst h)
  have hy : p.1 = q.1 := by have E := congrArg Prod.fst e; exact E
  have h1 : max 0 (d.shift p) = max 0 (d.shift q) :=
    congrArg (fun r : Y × I => r.2.val) e
  have h2 : max 0 (-d.shift p) = max 0 (-d.shift q) := congrArg Prod.snd h
  have H : d.shift p = d.shift q := by
    simp only [max_def] at h1 h2
    split_ifs at h1 h2 <;> linarith
  unfold shift at H
  rw [hy] at H
  exact Prod.ext hy (Subtype.ext (mul_left_cancel₀
    (show 1 + d.w q.1 ≠ 0 by linarith [d.nn q.1]) (sub_left_inj.mp H)))

lemma move_fixed (p : Y × I) (h : d.j p ∉ interior (range d.j)) :
    d.movePoint p = (d.j p,0) := by
  have H : d.shift p = p.2.val := by
    unfold shift
    by_cases e : 0 < d.w p.1
    · have ht := le_antisymm p.2.property.2 (le_of_not_gt (fun a => h (d.inner p e a)))
      rw [ht]; ring
    · rw [le_antisymm (le_of_not_gt e) (d.nn _)]
      ring
  have E : d.push p = p := Prod.ext rfl (Subtype.ext ((congrArg (max 0) H).trans (max_eq_right p.2.property.1)))
  unfold movePoint
  rw [E,H,max_eq_left (neg_nonpos.mpr p.2.property.1)]

def extend (x : X) : X × ℝ :=
  if hx : x ∈ range d.j then d.movePoint (d.emb.isEmbedding.toHomeomorph.symm ⟨x,hx⟩)
  else (x,0)

lemma on_box (p : Y × I) : d.extend (d.j p) = d.movePoint p := by
  unfold extend
  rw [dif_pos (mem_range_self _),Topology.IsEmbedding.toHomeomorph_symm_apply]

lemma outside {x : X} (h : x ∉ range d.j) : d.extend x = (x,0) := dif_neg h

lemma extend_cont : Continuous d.extend := by
  rw [← continuousOn_univ]
  have hu : range d.j ∪ (interior (range d.j))ᶜ = univ :=
    eq_univ_of_forall fun x => or_iff_not_imp_right.mpr fun h => interior_subset (not_not.mp h)
  rw [← hu, continuousOn_union_iff_of_isClosed
    d.emb.isClosed_range isOpen_interior.isClosed_compl]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    have H : (range d.j).domRestrict d.extend =
        d.movePoint ∘ d.emb.isEmbedding.toHomeomorph.symm := by
      funext x
      exact dif_pos x.property
    rw [H]
    exact d.move_cont.comp d.emb.isEmbedding.toHomeomorph.symm.continuous
  · apply (show Continuous (fun x : X => (x,(0:ℝ))) by fun_prop).continuousOn.congr
    intro x hx
    by_cases e : x ∈ range d.j
    · obtain ⟨p,rfl⟩ := e
      exact (d.on_box p).trans (d.move_fixed p hx)
    · exact d.outside e

lemma extend_inj : Function.Injective d.extend := by
  intro x y h
  by_cases hx : x ∈ range d.j
  · obtain ⟨p,rfl⟩ := hx
    rw [d.on_box] at h
    by_cases hy : y ∈ range d.j
    · obtain ⟨q,rfl⟩ := hy
      rw [d.on_box] at h
      exact congrArg d.j (d.move_inj h)
    · rw [d.outside hy] at h
      exact (hy ⟨d.push p,congrArg Prod.fst h⟩).elim
  · rw [d.outside hx] at h
    by_cases hy : y ∈ range d.j
    · obtain ⟨q,rfl⟩ := hy
      rw [d.on_box] at h
      exact (hx ⟨d.push q,congrArg Prod.fst h.symm⟩).elim
    · rw [d.outside hy] at h
      exact congrArg Prod.fst h

lemma shift_range (y : Y) (s : ℝ) (lo : -d.w y ≤ s) (hi : s ≤ 1) :
    ∃ t : I, d.shift (y,t) = s := by
  have H : 0 < 1 + d.w y := by linarith [d.nn y]
  refine ⟨⟨(s+d.w y)/(1+d.w y),div_nonneg (by linarith) H.le,
    (div_le_one H).mpr (by linarith)⟩,?_⟩
  change (1+d.w y) * ((s+d.w y)/(1+d.w y)) - d.w y = s
  rw [mul_div_cancel₀ _ H.ne',add_sub_cancel_right]

lemma at_zero (y : Y) : d.extend (d.j (y,0)) = (d.j (y,0),d.w y) := by
  rw [d.on_box]
  have H : d.shift (y,0) = -d.w y := by simp [shift]
  have E : d.push (y,0) = (y,0) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change max 0 (d.shift (y,0)) = 0
    rw [H,max_eq_left (neg_nonpos.mpr (d.nn y))]
  simp only [movePoint,E,H,neg_neg,max_eq_right (d.nn y)]

lemma extend_floor (x : X) : ∃ y, d.extend y = (x,0) := by
  by_cases h : x ∈ range d.j
  · obtain ⟨⟨y,u⟩,rfl⟩ := h
    obtain ⟨t,ht⟩ := d.shift_range y u.val ((neg_nonpos.mpr (d.nn y)).trans u.property.1) u.property.2
    have E : d.push (y,t) = (y,u) :=
      Prod.ext rfl (Subtype.ext ((congrArg (max 0) ht).trans (max_eq_right u.property.1)))
    refine ⟨d.j (y,t),?_⟩
    rw [d.on_box,movePoint,E,ht,max_eq_left (neg_nonpos.mpr u.property.1)]
  · exact ⟨x,d.outside h⟩

def layer : Layer B O where
  F := ⟨d.extend,d.extend_cont⟩
  inj := d.extend_inj
  fixed x h := d.outside (by rintro ⟨p,rfl⟩; exact h (d.sub p))
  top := by
    intro x h
    change (d.extend x).1 = x
    by_cases e : x ∈ range d.j
    · obtain ⟨⟨y,t⟩,rfl⟩ := e
      have ht : t = 0 := (d.face _).mp h
      rw [ht,d.at_zero]
    · rw [d.outside e]
  nonneg := by
    intro x
    change 0 ≤ (d.extend x).2
    by_cases e : x ∈ range d.j
    · obtain ⟨p,rfl⟩ := e
      rw [d.on_box]; exact le_max_left _ _
    · rw [d.outside e]
  over := by
    intro x h
    change 0 < (d.extend x).2 at h
    change (d.extend x).1 ∈ B
    by_cases e : x ∈ range d.j
    · obtain ⟨p,rfl⟩ := e
      rw [d.on_box] at h ⊢
      apply (d.face (d.push p)).mpr
      apply Subtype.ext
      change 0 < max 0 (-d.shift p) at h
      exact max_eq_left (by linarith [(lt_max_iff.mp h).resolve_left (lt_irrefl _)])
    · rw [d.outside e] at h; exact (lt_irrefl _ h).elim
  bound := by
    intro x h
    change (d.extend x).1 ∈ B at h
    change (d.extend x).2 ≤ (d.extend (d.extend x).1).2
    by_cases e : x ∈ range d.j
    · obtain ⟨p,rfl⟩ := e
      rw [d.on_box] at h ⊢
      have E : d.push p = (p.1,0) := Prod.ext rfl ((d.face _).mp h)
      change max 0 (-d.shift p) ≤ (d.extend (d.j (d.push p))).2
      rw [E,d.at_zero]
      exact max_le (d.nn _) (by
        dsimp [shift]
        linarith [mul_nonneg (show 0 ≤ 1 + d.w p.1 by linarith [d.nn p.1]) p.2.property.1])
    · simp [d.outside e]
  floor := d.extend_floor
  fill := by
    intro x h t ht ht'
    change t ≤ (d.extend x).2 at ht'
    change ∃ y, d.extend y = _
    by_cases e : x ∈ range d.j
    · obtain ⟨⟨y,u⟩,rfl⟩ := e
      have hu : u = 0 := (d.face _).mp h
      subst u
      rw [d.at_zero] at ht'
      obtain ⟨v,hv⟩ := d.shift_range y (-t) (neg_le_neg ht') (by linarith)
      have E : d.push (y,v) = (y,0) :=
        Prod.ext rfl (Subtype.ext ((congrArg (max 0) hv).trans (max_eq_left (neg_nonpos.mpr ht))))
      refine ⟨d.j (y,v),?_⟩
      rw [d.on_box,movePoint,E,hv,neg_neg,max_eq_right ht]
    · rw [d.outside e] at ht'
      exact ⟨x,(d.outside e).trans (Prod.ext rfl (le_antisymm ht ht'))⟩

end Box

open SmoothManifolds.ModelData Structures

lemma model_direction (n : ℕ) (k : SmoothManifolds.ModelKind) (p : ModelSpace n k)
    (h : p.val ∉ interior (modelSet n k)) :
    ∃ i : Fin n, modelSet n k = {v | 0 ≤ v i} := by
  cases k with
  | euclidean => simp [modelSet] at h
  | halfSpace =>
    cases n with
    | zero => simp [modelSet,halfSpaceSet] at h
    | succ m => exact ⟨Fin.last m,rfl⟩

lemma model_side {n : ℕ} {k : SmoothManifolds.ModelKind} (i : Fin n)
    (e : modelSet n k = {v | 0 ≤ v i}) (p : ModelSpace n k) :
    p.val ∉ interior (modelSet n k) ↔ p.val i = 0 := by
  have h : interior (modelSet n k) = {v | 0 < v i} := by
    rw [e]
    change interior ((fun v : Euclidean n => v i) ⁻¹' Ici 0) = _
    rw [← (isOpenMap_eval i).preimage_interior_eq_interior_preimage
      (continuous_apply i),interior_Ici]
    rfl
  have hp : 0 ≤ p.val i := (show p.val ∈ {v : Euclidean n | 0 ≤ v i} from
    (show modelSet n k ⊆ _ from e.le) p.property)
  rw [h]
  exact ⟨fun hn => le_antisymm (le_of_not_gt hn) hp,fun he => (not_lt.mpr he.le)⟩

lemma chart_boundary (M : PLManifold) (c : ModelChart M.dim M.kind M) (hc : c ∈ M.data.atlas)
    (x : M) (hx : x ∈ c.source) :
    x ∈ bd M ↔ (c x).val ∉ interior (modelSet M.dim M.kind) := by
  refine ⟨fun H h => ?_,fun hn => ⟨c,hc,hx,hn⟩⟩
  exact interior_image M isOpen_univ Subtype.val continuous_subtype_val Subtype.val_injective
    ⟨x,mem_univ _⟩ c hx h H

namespace Slab
variable {n : ℕ} {k : SmoothManifolds.ModelKind} (i : Fin n)
    (e : modelSet n k = {v | 0 ≤ v i}) (p : ModelSpace n k) (r : ℝ)

abbrev Disk := {u : Euclidean n // u ∈ Metric.closedBall p.val r ∧ u i = 0}

theorem disk_compact : CompactSpace (Disk i p r) := by
  apply isCompact_iff_compactSpace.mp
  exact (isCompact_closedBall p.val r).inter_right (isClosed_eq (continuous_apply i) continuous_const)

def param (e : modelSet n k = {v | 0 ≤ v i}) (hr : 0 < r) (a : Disk i p r × I) : ModelSpace n k :=
  ⟨Function.update a.1.val i (a.2.val*r),by
    apply (show {v : Euclidean n | 0 ≤ v i} ⊆ modelSet n k from e.ge)
    simp only [mem_setOf_eq, Function.update_self]
    exact mul_nonneg a.2.property.1 hr.le⟩

variable (hr : 0 < r) (hp : p.val i = 0)

theorem param_cont : Continuous (param i p r e hr) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).update i
    ((continuous_subtype_val.comp continuous_snd).mul continuous_const)

theorem normal (a : Disk i p r × I) : (param i p r e hr a).val i = a.2.val * r :=
  Function.update_self _ _ _

theorem param_inj : Function.Injective (param i p r e hr) := by
  intro a b h
  have H := congrArg (fun x : ModelSpace n k => x.val i) h
  simp only [normal] at H
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (mul_right_cancel₀ hr.ne' H))
  funext j
  by_cases hj : j = i
  · subst j; exact a.1.property.2.trans b.1.property.2.symm
  · have he := congrArg (fun x : ModelSpace n k => x.val j) h
    simpa only [param,Function.update_of_ne hj] using he

include hp in
theorem param_le (a : Disk i p r × I) : dist (param i p r e hr a) p ≤ r := by
  change dist (param i p r e hr a).val p.val ≤ r
  apply (dist_pi_le_iff hr.le).mpr
  intro j
  by_cases hj : j = i
  · subst j
    rw [normal,hp,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg a.2.property.1 hr.le)]
    exact mul_le_of_le_one_left hr.le a.2.property.2
  · simp only [param,Function.update_of_ne hj]
    exact (dist_pi_le_iff hr.le).mp (Metric.mem_closedBall.mp a.1.property.1) j

include hp in
theorem param_lt (a : Disk i p r × I) (ha : dist a.1.val p.val < r) (ht : a.2.val < 1) :
    dist (param i p r e hr a) p < r := by
  change dist (param i p r e hr a).val p.val < r
  apply (dist_pi_lt_iff hr).mpr
  intro j
  by_cases hj : j = i
  · subst j
    rw [normal,hp,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg a.2.property.1 hr.le)]
    exact mul_lt_of_lt_one_left hr ht
  · simp only [param,Function.update_of_ne hj]
    exact (dist_pi_lt_iff hr).mp ha j

include hp in
theorem param_onto (z : ModelSpace n k) (hz : dist z p ≤ r) :
    ∃ a, param i p r e hr a = z := by
  have hn : 0 ≤ z.val i := (show modelSet n k ⊆ {v | 0 ≤ v i} from e.le) z.property
  have H := (dist_pi_le_iff (f := z.val) (g := p.val) hr.le).mp hz
  have hi := H i
  rw [hp,Real.dist_eq,sub_zero,abs_of_nonneg hn] at hi
  have hl : Function.update z.val i 0 ∈ Metric.closedBall p.val r := by
    apply (dist_pi_le_iff hr.le).mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa [hp] using hr.le
    · rw [Function.update_of_ne hj]
      exact H j
  refine ⟨(⟨_,hl,Function.update_self _ _ _⟩,⟨z.val i/r,div_nonneg hn hr.le,
    (div_le_one hr).mpr hi⟩),Subtype.ext ?_⟩
  simp [param,div_mul_cancel₀ _ hr.ne']

end Slab

open Slab in
theorem chart_layer (M : PLManifold) {U : Set M} (ho : IsOpen U) (x : M)
    (hx : x ∈ bd M) (hu : x ∈ U) : ∃ a : Layer (bd M) U, x ∈ a.region := by
  letI := M.data.hausdorff
  obtain ⟨c,hc,hxc,hb⟩ := hx
  let p := c x
  obtain ⟨i,e⟩ := model_direction M.dim M.kind p hb
  have hp := (model_side i e p).mp hb
  have hm : p ∈ c.target ∩ c.symm ⁻¹' U :=
    ⟨c.map_source hxc,show c.symm (c x) ∈ U by rwa [c.left_inv hxc]⟩
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((c.isOpen_inter_preimage_symm ho).mem_nhds hm)
  letI := disk_compact i p r
  let P := param i p r e hr
  have hP (u : Disk i p r × I) : P u ∈ c.target ∩ c.symm ⁻¹' U :=
    hs (param_le i e p r hr hp u)
  let j : C(Disk i p r × I,M) :=
    ⟨c.symm ∘ P,c.symm.continuousOn.comp_continuous (param_cont i e p r hr) (fun u => (hP u).1)⟩
  have ij : Function.Injective j := by
    intro a b h
    exact param_inj i e p r hr (c.symm.injOn (hP a).1 (hP b).1 h)
  let w : C(Disk i p r,ℝ) := ⟨fun y => r - dist y.val p.val,by fun_prop⟩
  have hf (u : Disk i p r × I) : j u ∈ bd M ↔ u.2 = 0 := by
    change c.symm (P u) ∈ bd M ↔ u.2 = 0
    rw [chart_boundary M c hc _ (c.map_target (hP u).1)]
    change (c (c.symm (P u))).val ∉ _ ↔ _
    rw [c.right_inv (hP u).1,model_side i e,show (P u).val i = u.2.val * r from normal i e p r hr u]
    exact ⟨fun h => Subtype.ext ((mul_eq_zero.mp h).resolve_right hr.ne'),
      fun h => by rw [h]; simp⟩
  have hi (u : Disk i p r × I) (hw : 0 < w u.1) (ht : u.2.val < 1) :
      j u ∈ interior (range j) := by
    have sub : Metric.ball p r ⊆ c.symm.source :=
      fun y hy => (hs (Metric.ball_subset_closedBall hy)).1
    apply interior_maximal _ (c.symm.isOpen_image_of_subset_source Metric.isOpen_ball sub)
      (show j u ∈ c.symm '' Metric.ball p r from
        ⟨P u,param_lt i e p r hr hp u (sub_pos.mp hw) ht,rfl⟩)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨a,rfl⟩ := param_onto i e p r hr hp z (Metric.mem_ball.mp hz).le
    exact ⟨a,rfl⟩
  let D : Box (bd M) U (Disk i p r) :=
    ⟨j,j.continuous.isClosedEmbedding ij,fun u => (hP u).2,hf,w,
      fun y => sub_nonneg.mpr (Metric.mem_closedBall.mp y.property.1),hi⟩
  let y : Disk i p r := ⟨p.val,Metric.mem_closedBall_self hr.le,hp⟩
  have E : P (y,0) = p := by
    apply Subtype.ext
    change Function.update p.val i ((0:ℝ)*r) = p.val
    rw [zero_mul, ← hp,Function.update_eq_self]
  have H : D.j (y,0) = x := (congrArg c.symm E).trans (c.left_inv hxc)
  refine ⟨D.layer,?_⟩
  change 0 < (D.extend x).2
  rw [← H,D.at_zero]
  change 0 < r - dist p.val p.val
  simpa using hr

theorem boundary_collar (M : PLManifold) [CompactSpace M] {U : Set M}
    (ho : IsOpen U) (hu : bd M ⊆ U) :
    ∃ W : Set M, IsOpen W ∧ bd M ⊆ W ∧ W ⊆ U ∧
      ∃ c : (↥(bd M) × Layer.Time) ≃ₜ ↥W,
        ∀ x, (c (x, ⟨0, le_rfl, zero_lt_one⟩)).val = x.val := by
  letI := M.data.hausdorff
  obtain ⟨a,ha⟩ := Layer.assemble (boundary_closed M).isCompact
    (fun x hx => chart_layer M ho x hx (hu hx))
  refine ⟨a.region,a.region_open,ha,?_,a.collar ha⟩
  intro x hx
  by_contra hn
  change 0 < (a.F x).2 at hx
  rw [a.fixed x hn] at hx
  exact lt_irrefl _ hx

end IndexGeometry.TOP08.DualCells

namespace IndexGeometry.TOP08.DualCells
open LocalSpec Structures
universe v

theorem flag_collar (M : PLManifold) [CompactSpace M] {V : Type}
    {K : Structures.Complex V} (h : Triangulation K M)
    (w : ZChain M M.dim) (hw : oriented h w) :
    ∃ U : Set M, IsOpen U ∧ bd M ⊆ U ∧
      (∃ c : (↥(bd M) × Layer.Time) ≃ₜ ↥U,
        ∀ x, (c (x, ⟨0, le_rfl, zero_lt_one⟩)).val = x.val) ∧
      ∀ L : System.{0,v} M, ∀ p q (e : p+q=M.dim) (a : Co L p), vanishes L (bd M) a →
        onSet L Uᶜ (cap L e a w) := by
  obtain ⟨V,hV,hsub,hs⟩ := uniform_boundary_avoidance.{v} M h w hw
  obtain ⟨U,ho,hb,hUV,hc⟩ := boundary_collar M hV hsub
  refine ⟨U,ho,hb,hc,?_⟩
  intro L p q e a ha s hn
  exact hs L p q e a ha s (fun h => hn (fun x hx => h x (hUV hx)))

end IndexGeometry.TOP08.DualCells

namespace IndexGeometry.TOP08.DualCells
open LocalSpec
open FlagCap (cap_cycle cap_exact)
universe v
variable {X : Type} [TopologicalSpace X] {L : System.{0,v} X} {A B T : Set X} {n p q : ℕ}

lemma bounds_add {x y : Cn L q} (hx : bounds L B x) (hy : bounds L B y) :
    bounds L B (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b,?_⟩
  rw [map_add,add_sub_add_comm]
  intro s hs
  change (x - d L q a) s + (y - d L q b) s = 0
  rw [ha s hs,hb s hs,add_zero]

lemma cap_sub (L : System.{0,v} X) (e : p+q=n) (a b : Co L p) (z : ZChain X n) :
    cap L e (a-b) z = cap L e a z - cap L e b z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← FlagCap.cap_add,sub_add_cancel]

lemma cap_congr (h : T ⊆ A ∨ T ⊆ B) (e : p+q=n)
    (z : ZChain X n) (hz : relCycle T z) {a b : Co L p} (hab : exactCo L A (a-b)) :
    bounds L B (cap L e a z - cap L e b z) := by
  rw [← cap_sub]
  exact cap_exact L h e _ hab z hz

/-- The kernel criterion in `duality` detects equality of any two
cohomology classes by equality of their singular cap classes. -/
theorem cap_classes_iff {z : ZChain X n} (hd : duality L A B z) (e : p+q=n)
    {a b : Co L p} (ha : cocycle L A a) (hb : cocycle L A b) :
    bounds L B (cap L e a z - cap L e b z) ↔ exactCo L A (a-b) := by
  have hc : cocycle L A (a-b) := by
    constructor
    · intro s hs
      rw [Pi.sub_apply,ha.1 s hs,hb.1 s hs,sub_self]
    · rw [delta_sub,ha.2,hb.2,sub_self]
  rw [← cap_sub]
  exact ((hd.1 p q e).1 _ hc).2

/-- Transfer both sides of cap duality from the flag representative to
any homologous relative fundamental cycle. -/
theorem transfer_duality (h : T ⊆ A ∨ T ⊆ B) {w z : ZChain X n}
    (hz : relCycle T z) (hwz : relZero T (w-z)) (hw : duality L A B w) :
    duality L A B z := by
  refine ⟨?_,hw.2⟩
  intro p q e
  constructor
  · intro a ha
    refine ⟨cap_cycle L h e a ha z hz,?_,fun he => cap_exact L h e a he z hz⟩
    intro hb
    apply (hw.1 p q e |>.1 a ha).2.mp
    simpa only [sub_add_cancel] using
      bounds_add (cap_homologous L h e a ha w z hwz) hb
  · intro y hy
    obtain ⟨a,ha,he⟩ := (hw.1 p q e).2 y hy
    refine ⟨a,ha,?_⟩
    simpa only [sub_add_sub_cancel] using
      bounds_add he (cap_homologous L h e a ha w z hwz)

end IndexGeometry.TOP08.DualCells

namespace IndexGeometry.TOP08.DualCells
open SmoothManifolds.ModelData Structures Set
open scoped Topology
variable {V : Type} {K : Structures.Complex V} {X : Type} [TopologicalSpace X] {n : ℕ}

/- The barycenter of a maximal flag belongs to no other maximal flag and
lies off every proper face. It detects the coefficient of that flag in
local integral homology. -/
abbrev center (n : ℕ) : D n := Convexity.StdSimplex.barycenter

lemma center_pos (i : Fin (n+1)) : 0 < (center n).weights i := by
  unfold center
  rw [Convexity.StdSimplex.weights_barycenter_apply]
  simp only [Fintype.card_fin]
  positivity

lemma blend_order {f : Fin (n+1) → Finset V} (hf : Monotone f)
    (u : D n) {i : Fin (n+1)} {v w : V} (hv : v ∈ f i) (hw : w ∉ f i) :
    blend f u w ≤ blend f u v ∧
      (0 < u.weights i → blend f u w < blend f u v) := by
  have H (j : Fin (n+1)) (_ : j ∈ Finset.univ) :
      u.weights j * bary (f j) w ≤ u.weights j * bary (f j) v := by
    apply mul_le_mul_of_nonneg_left _ (u.nonneg j)
    by_cases h : w ∈ f j
    · have hvj := hf (show i ≤ j from le_of_not_ge (fun k => hw (hf k h))) hv
      simp [bary,h,hvj]
    · rw [bary,ite_eq_right h]
      exact bary_nonneg _ _
  refine ⟨Finset.sum_le_sum H, fun hi => Finset.sum_lt_sum H ⟨i,Finset.mem_univ _,?_⟩⟩
  rw [bary,ite_eq_right hw,mul_zero]
  exact mul_pos hi (bary_pos hv)

lemma blend_center_unique {f g : Fin (n+1) → Finset V} (hf : Monotone f) (hg : Monotone g)
    (hc : ∀ i, (f i).card = (g i).card) (u : D n) (h : blend f (center n) = blend g u) :
    f = g := by
  funext i
  by_contra ne
  have h1 : ¬f i ⊆ g i := fun sub => ne (Finset.eq_of_subset_of_card_le sub (hc i).ge)
  have h2 : ¬g i ⊆ f i := fun sub => ne (Finset.eq_of_subset_of_card_le sub (hc i).le).symm
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp h1
  obtain ⟨w,hw,hw'⟩ := Finset.not_subset.mp h2
  have H := (blend_order hf _ hv hw').2 (center_pos i)
  rw [h] at H
  exact H.not_ge (blend_order hg u hw hv').1

lemma new_vertex {f : Fin (n+1) → Finset V} (hf : StrictMono f)
    (h0 : (f 0).Nonempty) (i : Fin (n+1)) :
    ∃ v ∈ f i, ∀ j < i, v ∉ f j := by
  cases i using Fin.cases with
  | zero =>
    obtain ⟨v,hv⟩ := h0
    exact ⟨v,hv,fun j hj => (not_lt_of_ge (Fin.zero_le j) hj).elim⟩
  | succ i =>
    obtain ⟨v,hv,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_lt_card (hf (Fin.castSucc_lt_succ (i := i))))
    exact ⟨v,hv,fun j hj hjv => hn (hf.monotone
      (show j ≤ i.castSucc from Fin.le_iff_val_le_val.mpr (by change j.val < i.val+1 at hj; change j.val ≤ i.val; omega)) hjv)⟩

lemma blend_injective {f : Fin (n+1) → Finset V} (hf : StrictMono f) (h0 : (f 0).Nonempty) :
    Function.Injective (blend f) := by
  intro u w he
  apply Convexity.StdSimplex.weights_inj.mp
  by_contra hn
  let t := Finset.univ.filter fun i => u.weights i ≠ w.weights i
  have ht : t.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (⇑u.weights) ≠ (⇑w.weights) from
      fun h => hn (DFunLike.coe_injective h))
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := t.max' ht
  obtain ⟨v,hv,hprev⟩ := new_vertex hf h0 i
  have H (j : Fin (n+1)) (hne : j ≠ i) :
      u.weights j * bary (f j) v = w.weights j * bary (f j) v := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [bary,hprev j h]
    · have E : u.weights j = w.weights j := Classical.byContradiction fun e =>
        h.not_ge (Finset.le_max' t j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
      rw [E]
  have E := congrFun he v
  unfold blend at E
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => w.weights j * bary (f j) v) (Finset.mem_univ i),
    Finset.sum_congr (s₁ := Finset.univ.erase i) rfl
      (fun j hj => H j (Finset.mem_erase.mp hj).1)] at E
  exact (Finset.mem_filter.mp (t.max'_mem ht)).2
    (mul_right_cancel₀ (bary_pos hv).ne' (add_right_cancel E))

lemma flag_point_unique (h : Triangulation K X) {s t : S X n} (hs : flag h s) (ht : flag h t)
    (u : D n) (he : eval s (center n) = eval t u) : s = t ∧ center n = u := by
  obtain ⟨f,hf,cf,ef⟩ := hs
  obtain ⟨g,hg,cg,eg⟩ := ht
  have H : blend f (center n) = blend g u := by
    funext v
    exact (ef _ v).symm.trans (by rw [he]; exact eg _ _)
  have E := blend_center_unique hf.monotone hg.monotone
    (fun i => (cf i).2.trans (cg i).2.symm) u H
  subst g
  refine ⟨?_,blend_injective hf (Finset.card_pos.mp (by rw [(cf 0).2]; simp)) H⟩
  apply (simplexEquiv _ _).injective
  ext x : 1
  apply h.symm.injective
  apply Subtype.ext
  funext v
  exact (ef x v).trans (eg x v).symm

lemma flag_point_interior (M : PLManifold) (h : Triangulation K M)
    {s : S M M.dim} (hs : flag h s) : eval s (center M.dim) ∉ bd M := by
  obtain ⟨f,hf,cf,ef⟩ := hs
  let i := Fin.last M.dim
  let x := h.symm (eval s (center M.dim))
  have E : x.val = blend f (center M.dim) := funext (ef _)
  have hx : x.val ∈ faceSet (f i) := by
    apply carrier_face
    intro v hv
    rw [E]
    apply Finset.sum_eq_zero
    intro j _
    simp [bary,show v ∉ f j from fun a => hv (hf.monotone (Fin.le_last j) a)]
  have hp (v) (hv : v ∈ f i) : 0 < x.val v := by
    rw [E]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (center_pos j).le (bary_nonneg _ _))
      ⟨i,Finset.mem_univ _,mul_pos (center_pos i) (bary_pos hv)⟩
  exact (top_face_open M h (cf i).1 (cf i).2 _ hx hp).2

section Supports
variable {A : Set X}

lemma sup_add {z y : ZChain X n} (a : supported A z) (b : supported A y) :
    supported A (z+y) := by
  rw [sup_iff] at *
  intro s h; simp [a s h,b s h]

lemma sup_sum {I : Type} {t : Finset I} {f : I → ZChain X n}
    (h : ∀ i ∈ t, supported A (f i)) : supported A (∑ i ∈ t, f i) := by
  rw [sup_iff]
  intro s hn
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => (sup_iff _).mp (h i hi) s hn

lemma sup_mul {z : ZChain X n} (a : supported A z) (m : ℤ) : supported A (m • z) :=
  fun _ h => a _ (Finsupp.support_smul h)

lemma sup_mono {B : Set X} (h : A ⊆ B) {z : ZChain X n} (hz : supported A z) :
    supported B z := fun s hs u => h (hz s hs u)

lemma relZero_of_sup {z : ZChain X n} (hz : supported A z) : relZero A z := by
  refine ⟨0,?_⟩
  change supported A (z-integralD X n 0)
  rwa [map_zero,sub_zero]

lemma relZero_sub {x y : ZChain X n} (hx : relZero A x) (hy : relZero A y) :
    relZero A (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a-b,?_⟩
  change supported A (x-y-integralD X n (a-b))
  erw [(integralD X n).map_sub,sub_sub_sub_comm]
  exact sup_sub ha hb

lemma relZero_mul {x : ZChain X n} (hx : relZero A x) (m : ℤ) :
    relZero A (m • x) := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨m • a,?_⟩
  change supported A (m • x-integralD X n (m • a))
  erw [(integralD X n).map_smul, ← smul_sub]
  exact sup_mul ha m

lemma relZero_mono {B : Set X} (h : A ⊆ B) {z : ZChain X n} (hz : relZero A z) :
    relZero B z := by
  obtain ⟨a,ha⟩ := hz
  exact ⟨a,sup_mono h ha⟩

lemma local_unit {z w y : ZChain X n} (hz : fundamental A z) (hw : relZero A (w-z))
    (x : X) (hx : x ∉ A) (hy : relCycle {x}ᶜ y) (k : ℤ)
    (hk : supported {x}ᶜ (w-k • y)) : k = 1 ∨ k = -1 := by
  have sub : A ⊆ {x}ᶜ := fun u hu e => hx ((show u = x from e) ▸ hu)
  obtain ⟨m,hm,_⟩ := hz.2 x hx y hy
  have H := relZero_sub (relZero_mul hm k) (relZero_sub (relZero_mono sub hw) (relZero_of_sup hk))
  rw [smul_sub,smul_smul,show w-z-(w-k • y) = k • y-z by abel,
    show k • y-(k*m) • z-(k • y-z) = z-(k*m) • z by abel] at H
  have E : k*m = 1 := (hz.2 x hx z (FlagCap.relCycle_le sub hz.1)).unique H
    (by rw [one_smul,sub_self]; exact relZero_of_sup sup_zero)
  exact Int.isUnit_iff.mp ⟨⟨k,m,E,(mul_comm _ _).trans E⟩,rfl⟩
end Supports

lemma flag_local_cycle (h : Triangulation K X) {s : S X n} (hs : flag h s) :
    relCycle {eval s (center n)}ᶜ (Finsupp.single s 1) := by
  cases n with
  | zero => trivial
  | succ n =>
    change supported _ (integralD X n (Finsupp.single s 1))
    rw [integralD_one]
    apply sup_sum
    intro i _
    apply sup_mul
    apply sup_single
    intro t he
    have H := (flag_point_unique h hs hs (faceInclusion i t)
      (show eval s (faceInclusion i t) = eval s (center (n+1)) from he).symm).2
    have hi := center_pos i
    rw [H] at hi
    erw [P202.SingularChains.faceInclusion_weights i t,
      Finsupp.mapDomain_of_notMem_range _ i (by rintro ⟨a,ha⟩; exact i.succAbove_ne a ha)] at hi
    exact (lt_irrefl _ hi)

theorem oriented_of_flag_support (M : PLManifold) (h : Triangulation K M)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hw : relZero (bd M) (w-z))
    (hf : ∀ s ∈ w.support, flag h s) : oriented h w := by
  have sign (s : S M M.dim) (hs : flag h s) : w s = 1 ∨ w s = -1 := by
    apply local_unit hz hw _ (flag_point_interior M h hs) (flag_local_cycle h hs)
    intro t ht u he
    have E : eval s (center M.dim) = eval t u := (show eval t u = _ from he).symm
    apply Finsupp.mem_support_iff.mp ht
    by_cases eq : s = t
    · subst t; simp
    · have hn : w t = 0 := not_ne_iff.mp fun hne => eq
        (flag_point_unique h hs (hf _ (Finsupp.mem_support_iff.mpr hne)) u E).1
      simp [hn,eq]
  refine ⟨fun s => ⟨hf s, fun hs => Finsupp.mem_support_iff.mpr ?_⟩,fun s hs => sign s (hf s hs)⟩
  rcases sign s hs with e | e <;> rw [e] <;> norm_num

section Subdivide
open P202.SmallChainHomology P202.SingularSubdivision P202Specs.SingularSubdivision
open P202Specs.SmallChainHomology
set_option backward.isDefEq.respectTransparency false
variable {A : Set X}

theorem iter_supported (m : ℕ) {z : ZChain X n} (hz : supported A z) :
    supported A (iterateSubdivision ℤ (TopCat.of X) n m z) ∧
    supported A (iterateHomotopy ℤ (TopCat.of X) n m z) := by
  induction m with
  | zero => simpa using And.intro hz (sup_zero (A := A) (n := n+1))
  | succ m ih =>
    rw [iterateSubdivision_succ,iterateHomotopy_succ]
    constructor
    · intro q hq t
      obtain ⟨s,hs,H⟩ := subdivision_carrier ℤ _ _ _ _ hq
      obtain ⟨u,hu⟩ := H (mem_range_self t)
      exact hu ▸ ih.1 s hs u
    · apply sup_add ih.2
      intro q hq t
      obtain ⟨s,hs,H⟩ := homotopy_carrier ℤ _ _ _ _ hq
      obtain ⟨u,hu⟩ := H (mem_range_self t)
      exact hu ▸ ih.1 s hs u

theorem subdivide_rel (m : ℕ) {z : ZChain X n} (hz : relCycle A z) :
    let w := iterateSubdivision ℤ (TopCat.of X) n m z
    relCycle A w ∧ relZero A (w-z) := by
  cases n with
  | zero =>
    refine ⟨trivial,iterateHomotopy ℤ (TopCat.of X) 0 m z,?_⟩
    change supported A (_ - chainDifferential ℤ (TopCat.of X) 0 _)
    rw [iterateHomotopy_identity_zero,sub_self]
    exact sup_zero
  | succ n =>
    change supported A (chainDifferential ℤ (TopCat.of X) n z) at hz
    obtain ⟨hc,hh⟩ := iter_supported m hz
    refine ⟨?_,iterateHomotopy ℤ (TopCat.of X) (n+1) m z,?_⟩
    · change supported A (chainDifferential ℤ (TopCat.of X) n _)
      rwa [iterateSubdivision_boundary]
    · change supported A (_ - chainDifferential ℤ (TopCat.of X) (n+1) _)
      rw [← iterateHomotopy_identity,add_sub_cancel_left]
      exact hh

theorem small_relative_cycle (h : Triangulation K X) {z : ZChain X n} (hz : relCycle A z) :
    ∃ w : ZChain X n, relCycle A w ∧ relZero A (w-z) ∧
      ∀ s ∈ w.support, (common h s).Nonempty := by
  let U := stars h
  obtain ⟨m,hm⟩ := eventualSmall_of_generators ℤ (TopCat.of X) U n
    (P202.Topology.smallChainEventualSubdivision ℤ (TopCat.of X) V U.sets U.isOpen U.covers n) z
  exact ⟨_,(subdivide_rel m hz).1,(subdivide_rel m hz).2,fun s hs => by
    obtain ⟨v,hv⟩ := hm s hs
    exact ⟨v,(mem_common h s v).mpr fun t => hv (mem_range_self t)⟩⟩
end Subdivide

theorem project_flag (M : PLManifold) (h : Triangulation K M)
    {z : ZChain M M.dim} (hz : small h z) (r) (hr : r ∈ (projectFlags h M.dim z).support) :
    flag h r := by
  obtain ⟨s,hs,hr⟩ := map_support _ _ hr
  have hsimplex := project_simplex (hz s hs) hr
  exact FlagCap.flag_of_rank hsimplex (FlagCap.lastFace_bounds M h hsimplex).2

lemma project_supported (h : Triangulation K X) {A : Set X} (ha : faceClosed h A)
    {z : ZChain X n} (hz : small h z) (hz' : supported A z) :
    supported A (projectFlags h n z) := by
  intro r hr
  obtain ⟨s,hs,hr⟩ := map_support _ _ hr
  exact sup_mono (hull_subset h ha (hz' s hs)) (project_hull h (hz s hs)) r hr

lemma project_relCycle (h : Triangulation K X) {A : Set X} (ha : faceClosed h A)
    {z : ZChain X n} (hz : small h z) (hz' : relCycle A z) :
    relCycle A (projectFlags h n z) := by
  cases n with
  | zero => trivial
  | succ n =>
    change supported A (integralD X n _)
    rw [project_boundary h hz]
    exact project_supported h ha (small_boundary h hz) hz'

/-- On a relative cycle the carrier homotopy applied to its boundary is
supported in the subcomplex. In degree zero there is no boundary term. -/
theorem project_relZero (h : Triangulation K X) {A : Set X} (ha : faceClosed h A)
    {z : ZChain X n} (hz : small h z) (hc : relCycle A z) :
    relZero A (z - projectFlags h n z) := by
  refine ⟨carrierH h n z,?_⟩
  change supported A (z - projectFlags h n z - integralD X n (carrierH h n z))
  cases n with
  | zero =>
    have he : integralD X 0 (carrierH h 0 z) = z - projectFlags h 0 z :=
      agree_support ((integralD X 0).comp (carrierH h 0))
        (LinearMap.id - projectFlags h 0) z (fun s hs => carrierH_zero h (hz s hs))
    rw [he,sub_self]
    exact sup_zero
  | succ n =>
    rw [carrierH_identity h hz,sub_sub_cancel]
    apply FlagCap.supported_map
    intro s hs
    exact sup_mono (hull_subset h ha (hc s hs)) (carrierH_support h s)

/-- Subdivide, straighten to barycentric flags, and test the resulting
coefficients against the given local generators at the flag centers. -/
theorem oriented_representative (M : PLManifold) (h : Triangulation K M)
    {z : ZChain M M.dim} (hz : fundamental (bd M) z) :
    ∃ w : ZChain M M.dim, oriented h w ∧ relCycle (bd M) w ∧ relZero (bd M) (w-z) := by
  have ha := boundary_subcomplex M h
  obtain ⟨y,hy,hyz,hs⟩ := small_relative_cycle h hz.1
  let w := projectFlags h M.dim y
  have hr : relZero (bd M) (w-z) := by
    rw [show w-z = y-z-(y-w) by abel]
    exact relZero_sub hyz (project_relZero h ha hs hy)
  exact ⟨w,oriented_of_flag_support M h hz hr (project_flag M h hs),
    project_relCycle h ha hs hy,hr⟩

open LocalSpec
universe v

lemma bounds_of_flagBounds {h : Triangulation K X} {L : System.{0,v} X}
    {A : Set X} {y : Cn L n} (hy : flagBounds h L A y) : bounds L A y := by
  obtain ⟨w,_,hw⟩ := hy
  exact ⟨w,hw⟩

/-- The front and back of each summand of the oriented representative are
flag simplices. Thus restriction of cochains and inclusion of chains compare
the two cap maps directly, before passing to homology. -/
theorem singular_duality (M : PLManifold) [CompactSpace M] (K : Structures.Complex V)
    (hf : K.faces.Finite) (h : Triangulation K M)
    (hp : PLTriangulation (patches M.data.atlas) K h)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hw : oriented h w)
    (hc : relCycle (bd M) w) (hr : relZero (bd M) (w-z))
    (L : System.{0,v} M) (A B : Set M)
    (hAB : A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) :
    duality L A B w := by
  have hA : A = ∅ ∨ A = bd M := by tauto
  have hB : B = ∅ ∨ B = bd M := by tauto
  have ca := comparison M K hf h hp L A hA
  have cb := comparison M K hf h hp L B hB
  have hd := FlagCap.duality M K hf h hp z hz w hw hc hr L A B hAB
  refine ⟨?_,fun p => (ca p).2.2.2.2.2,fun q => (cb q).2.2.2.2.1⟩
  intro p q e
  obtain ⟨_,_,reflectExact,liftCocycle,_,_⟩ := ca p
  obtain ⟨representCycle,reflectBounds,_,_,_,_⟩ := cb q
  obtain ⟨hinj,hsurj⟩ := hd p q e
  constructor
  · intro a ha
    obtain ⟨hs,hy,he⟩ := hinj a (restrict_cocycle h ha)
    exact ⟨hy,fun hb => reflectExact a ha (he.mp (reflectBounds _ hs hy hb)),
      fun hex => bounds_of_flagBounds (he.mpr (restrict_exact h hex))⟩
  · intro y hy
    obtain ⟨t,ht,htc,hyt⟩ := representCycle y hy
    obtain ⟨a,ha,hta⟩ := hsurj t ht htc
    obtain ⟨b,hb,he⟩ := liftCocycle a ha
    refine ⟨b,hb,?_⟩
    rw [FlagCap.cap_agree L e hw he]
    simpa only [sub_add_sub_cancel] using bounds_add hyt (bounds_of_flagBounds hta)

/-- Both Poincaré–Lefschetz isomorphisms for the original relative
fundamental cycle, with a single oriented flag chain and open collar
working for every local system. -/
theorem capDualities : statement.{v} := by
  intro M _ V K hf h hp
  refine ⟨lifted_boundary M,?_⟩
  intro z hz
  obtain ⟨w,hw,hc,hr⟩ := oriented_representative M h hz
  obtain ⟨U,ho,hu,hcollar,hoff⟩ := flag_collar.{v} M h w hw
  refine ⟨w,hw,hc,hr,U,ho,hu,hcollar,?_⟩
  intro L
  have hd := singular_duality M K hf h hp hz hw hc hr L
  refine ⟨d_squared L,fun _ => δ_squared L,
    transfer_duality (.inl Subset.rfl) hz.1 hr (hd (bd M) ∅ (.inl ⟨rfl,rfl⟩)),
    transfer_duality (.inr Subset.rfl) hz.1 hr (hd ∅ (bd M) (.inr ⟨rfl,rfl⟩)),
    hoff L,?_⟩
  intro A B hAB
  have hT : bd M ⊆ A ∨ bd M ⊆ B := by
    rcases hAB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl Subset.rfl
    · exact .inr Subset.rfl
  exact ⟨fun _ _ e a ha => cap_homologous L hT e a ha w z hr,
    fun _ _ e a ha => FlagCap.flag_incidence L hT e a (fun s _ => ha s) hw hc⟩

end IndexGeometry.TOP08.DualCells
