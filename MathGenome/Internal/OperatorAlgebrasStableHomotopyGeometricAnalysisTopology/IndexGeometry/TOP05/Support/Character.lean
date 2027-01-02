import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Chern
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Character
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_6
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_7
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.TorusRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SurfaceHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Products
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CharacterOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CharacterBott
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CharacterStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CharacterProducts

/-!
# The Chern character on finite CW pairs

The Newton identities express each power sum as an integral polynomial in
the Chern classes. After changing coefficients to ℚ and dividing by the
factorial, we glue across the clopen rank strata and pass to virtual bundles.

For a based quotient, use the chart with zero suspensions in even degree
and desuspend once in odd degree. In total degree q the ordinary component
of degree n records the coefficient of t^((n-q)/2). The two-step transition
is therefore invisible in the ordinary direct sum. The ordered Bott square
identifies the suspension and connecting maps with these conventions.
-/

open IndexGeometry.TOP05.CharacterOrientation (arc arc_zero arc_one arc_surj arc_cont loopRank loopAbove)
open private CharacterOrientation.descend from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CharacterOrientation

noncomputable section
namespace IndexGeometry.TOP05.Character
open CharacterSpec BundleKSpec
open Products (Binary TensorRing)
open Finset
set_option maxHeartbeats 1200000

section Newton
variable {R S : Type*} [Ring R] [Ring S]

/-- Evaluate the integral Newton polynomial before dividing by the factorial.
Use a depth parameter so the recursion works in the whole graded ring. -/
def newton (r : ℕ) (c : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 0
  | d+1, k =>
    if k = 0 then r else
    (-1)^(k+1) * (k : R) * c k -
    ∑ a ∈ (antidiagonal k).filter (fun a => a.1 ∈ Set.Ioo 0 k),
      (-1)^a.1 * c a.1 * newton r c d a.2

theorem newton_map (r : ℕ) (c : ℕ → R) (f : R →+* S) (d k : ℕ) :
    f (newton r c d k) = newton r (f ∘ c) d k := by
  induction d generalizing k with
  | zero => simp [newton]
  | succ d ih =>
    by_cases hk : k = 0 <;> simp [newton,hk,map_sum,ih]

variable {ι : Type*} [Fintype ι]
open MvPolynomial in
theorem newton_polynomial (d k : ℕ) (hk : k < d) :
    newton (Fintype.card ι) (esymm ι ℤ) d k = psum ι ℤ k := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    rw [newton]
    split
    · subst k
      simp [psum]
    · rw [psum_eq_mul_esymm_sub_sum ι ℤ k (by omega)]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨hs,ht⟩ := mem_filter.mp ha
      have hh := mem_antidiagonal.mp hs
      have hp := ht.1
      rw [ih a.2 (by omega)]

/-- Symmetric descent along any evaluation of the commuting roots. -/
theorem newton_roots (f : MvPolynomial ι ℤ →+* R) (k : ℕ) :
    newton (Fintype.card ι) (f ∘ MvPolynomial.esymm ι ℤ) (k+1) k =
      ∑ i, (f (MvPolynomial.X i))^k := by
  rw [← newton_map, newton_polynomial _ _ (by omega)]
  simp [MvPolynomial.psum,map_sum]

end Newton

open P202Specs.CupProduct JointTopology.ProjectiveFormula
open ChernSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Descent
variable {Y : TopCat.{0}} {n : ℕ} (D : CohomologyRing ℚ Y)
open MvPolynomial

theorem rootEvaluation (v : Fin n → H ℚ Y 2) :
    letI := D.gradedRing
    ∃ f : MvPolynomial (Fin n) ℤ →+* HStar ℚ Y,
      ∀ i, f (X i) = DirectSum.of _ 2 (v i) := by
  let := D.gradedRing
  let x : Fin n → Subring.center (HStar ℚ Y) := fun i =>
    ⟨DirectSum.of _ 2 (v i), Subring.mem_center_iff.mpr
      (fun b => (central_class D (v i) (by norm_num) b).eq)⟩
  refine ⟨(Subring.center _).subtype.comp (eval₂Hom (Int.castRingHom _) x), fun i => ?_⟩
  rw [RingHom.comp_apply,eval₂Hom_X']
  rfl

private lemma oneAddHom {A R : Type} [Ring A] [Ring R] (f : A →+* R) (x : A) (y : R) (h : f x = y) :
    1 + y = f (1 + x) := by rw [map_add,map_one,h]

set_option backward.isDefEq.respectTransparency true in
set_option backward.defeqAttrib.useBackward false in
theorem splitNewton (c : HStar ℚ Y) (v : Fin n → H ℚ Y 2) :
    letI := D.gradedRing
    c = ((List.finRange n).map fun i => 1 + DirectSum.of (H ℚ Y) 2 (v i)).prod →
    ∀ k, newton n (fun j => part ℚ Y (2*j) c) (k+1) k =
      ∑ i, (DirectSum.of (H ℚ Y) 2 (v i))^k := by
  classical
  let := D.gradedRing
  intro h k
  obtain ⟨f,hf⟩ := rootEvaluation D v
  have hp (t : Finset (Fin n)) : ∃ b : H ℚ Y (2*t.card),
      f (∏ i ∈ t, X i) = DirectSum.of _ _ b := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [prod_empty, map_one, card_empty, Nat.mul_zero]
      exact ⟨_,DirectSum.one_def _⟩
    | @insert i t hi ih =>
      obtain ⟨b,hb⟩ := ih
      rw [prod_insert hi,map_mul,hf,hb,DirectSum.of_mul_of,card_insert_of_notMem hi,
        Nat.mul_succ,Nat.add_comm]
      exact ⟨_,rfl⟩
  have hc : c = f (∏ i, (1 + X i)) := by
    rw [h,Fin.prod_univ_def,map_list_prod,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    change 1 + _ = f (1 + X i)
    exact oneAddHom f (X i) _ (hf i)
  have he : (fun j => part ℚ Y (2*j) c) = f ∘ esymm (Fin n) ℤ := by
    funext j
    rw [hc,prod_one_add,map_sum,map_sum,Function.comp_apply,esymm,powersetCard_eq_filter,
      sum_filter,map_sum]
    refine sum_congr rfl fun t _ => ?_
    obtain ⟨b,hb⟩ := hp t
    split
    · rename_i e
      subst j
      rw [hb,part_self]
    · rw [map_zero,hb,part_other _ (by omega)]
  rw [he]
  simpa only [Fintype.card_fin,hf] using newton_roots f k

end Descent

section Completion
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
  [T2Space X] [CompactSpace Y] [T2Space Y]

theorem descend {R : Type*} [Ring R] (t : Binary.{0}) (ht : TensorRing t)
    (a : PlaneBundle ℂ X → R)
    (iso : ∀ {E F}, PlaneBundle.Iso E F → a E = a F)
    (add : ∀ E F, a (E.sum F) = a E + a F)
    (mul : ∀ E F, a (E.tensor F) = a E * a F) :
    ∃ g : K0 X →+ R, (∀ E, g (ofBundle E) = a E) ∧
      ∀ x y, g (t X x y) = g x * g y := by
  obtain ⟨g,hg,_⟩ := BundleGroup.completion.2.2.2 a iso add
  refine ⟨g,hg,fun x y => ?_⟩
  obtain ⟨E,r,rfl⟩ := BundleGroup.normal x
  obtain ⟨F,s,rfl⟩ := BundleGroup.normal y
  simp only [map_sub,AddMonoidHom.sub_apply,ht.tensor,hg,mul,sub_mul,mul_sub]

theorem descend_natural {R S : Type*} [AddCommGroup R] [AddCommGroup S]
    (g : K0 X →+ R) (h : K0 Y →+ S) (b : S →+ R)
    (f : C(X,Y)) (r : K0 Y →+ K0 X) (hr : BundleGroup.Pulls f r)
    (nat : ∀ E : PlaneBundle ℂ Y, g (ofBundle (E.pullback f)) = b (h (ofBundle E)))
    (z : K0 Y) : g (r z) = b (h z) := by
  obtain ⟨E,n,rfl⟩ := BundleGroup.normal z
  simp only [map_sub,hr _,nat]

end Completion

open JointTopology Characteristic
section Components
variable (μ : ZRing) (ν : QRing) {X : Type} [TopologicalSpace X]

def rationalize (X : Type) [TopologicalSpace X] :
    letI := (μ.ring (TopCat.of X)).gradedRing
    letI := (ν.ring (TopCat.of X)).gradedRing
    HStar ℤ (TopCat.of X) →+* Q X := (Chern.rational μ ν X).choose

lemma rationalize_of (d : ℕ) (a : H ℤ (TopCat.of X) d) :
    ∃ b : H ℚ (TopCat.of X) d,
      rationalize μ ν X (DirectSum.of _ d a) = DirectSum.of _ d b ∧
      ∀ f, Rep a f → Rep b (fun s => (f s : ℚ)) :=
  (Chern.rational μ ν X).choose_spec.1 d a

lemma rationalize_change (a : HStar ℤ (TopCat.of X)) :
    Change ν a (rationalize μ ν X a) := by
  let := (μ.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of X)).gradedRing
  intro n f hf
  have hp : part ℚ (TopCat.of X) n (rationalize μ ν X a) =
      rationalize μ ν X (part ℤ (TopCat.of X) n a) := by
    clear hf
    induction a using DirectSum.induction_on with
    | zero => simp
    | add _ _ ih jh => rw [map_add,map_add,ih,jh,map_add,map_add]
    | of i x =>
      obtain ⟨b,hb,_⟩ := rationalize_of μ ν i x
      by_cases e : n = i
      · subst i
        rw [part_self,hb,part_self]
      · rw [hb,part_other _ e,part_other _ e,map_zero]
  obtain ⟨b,hb,hr⟩ := rationalize_of μ ν n (a n)
  have eq := DirectSum.of_injective (β := H ℚ (TopCat.of X)) n (hp.trans hb)
  change (rationalize μ ν X a) n = b at eq
  rw [eq]
  exact hr f hf

def component (V : VBundle ℂ X) (k : ℕ) : Q X :=
  letI := (ν.ring (TopCat.of X)).gradedRing
  letI := (ν.ring (TopCat.of X)).algebra
  (k.factorial : ℚ)⁻¹ • newton V.rank
    (fun j => part ℚ (TopCat.of X) (2*j) (rationalize μ ν X (allC μ V))) (k+1) k

theorem component_split (V : VBundle ℂ X) (L) (h : LineSplitting V L) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    letI := (ν.ring (TopCat.of X)).algebra
    ∃ x : Fin V.rank → Q X, (∀ i, Change ν (root μ (L i)) (x i)) ∧
      ∀ k : ℕ, component μ ν V k = (k.factorial : ℚ)⁻¹ • ∑ i, (x i)^k := by
  let := (μ.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of X)).algebra
  choose v hv _ using fun i => rationalize_of μ ν 2 (chern μ (L i) 1)
  refine ⟨fun i => rationalize μ ν X (root μ (L i)),fun _ => rationalize_change μ ν _,fun k => ?_⟩
  have hs : rationalize μ ν X (allC μ V) =
      ((List.finRange V.rank).map fun i => 1 + rationalize μ ν X (root μ (L i))).prod :=
    (Chern.rational μ ν X).choose_spec.2.2.1 V L h
  have hx (i) : rationalize μ ν X (root μ (L i)) = DirectSum.of _ 2 (v i) := hv i
  simp only [hx] at hs ⊢
  unfold component
  rw [splitNewton (ν.ring _) _ v hs k]

variable {Y : Type} [TopologicalSpace Y] (p : C(Y,X))

theorem rationalize_pull (a : HStar ℤ (TopCat.of X)) :
    pb ν p (rationalize μ ν X a) =
      rationalize μ ν Y (μ.pullback (TopCat.ofHom p) a) := by
  let := (μ.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (μ.ring (TopCat.of Y)).gradedRing
  let := (ν.ring (TopCat.of Y)).gradedRing
  let := (μ.ring (TopCat.of X)).algebra
  let := (ν.ring (TopCat.of X)).algebra
  let := (μ.ring (TopCat.of Y)).algebra
  let := (ν.ring (TopCat.of Y)).algebra
  unfold pb
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add _ _ ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]
  | of i x =>
    obtain ⟨b,hb,hr⟩ := rationalize_of μ ν i x
    obtain ⟨d,hd,hs⟩ := rationalize_of μ ν i (hPullback ℤ (TopCat.ofHom p) i x)
    obtain ⟨f,hf⟩ := rep_exists x
    rw [hb,ν.pullback_homogeneous,μ.pullback_homogeneous,hd]
    exact congrArg (DirectSum.of _ i)
      (rep_unique (rep_pullback _ (hr f hf)) (hs _ (rep_pullback _ hf)))

theorem part_pull (a : Q X) (j : ℕ) :
    pb ν p (part ℚ (TopCat.of X) j a) = part ℚ (TopCat.of Y) j (pb ν p a) := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of Y)).gradedRing
  let := (ν.ring (TopCat.of X)).algebra
  let := (ν.ring (TopCat.of Y)).algebra
  unfold pb
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add _ _ ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]
  | of i x =>
    by_cases h : j = i
    · subst j
      rw [part_self,ν.pullback_homogeneous,part_self]
    · rw [part_other _ h,map_zero,ν.pullback_homogeneous,part_other _ h]

theorem component_pull (V : VBundle ℂ X) (k : ℕ) :
    pb ν p (component μ ν V k) = component μ ν (V.pullback p) k := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of Y)).gradedRing
  let := (ν.ring (TopCat.of X)).algebra
  let := (ν.ring (TopCat.of Y)).algebra
  have e : pb ν p (rationalize μ ν X (allC μ V)) =
      rationalize μ ν Y (allC μ (V.pullback p)) := by
    rw [rationalize_pull]
    exact congrArg (rationalize μ ν Y)
      (total_pull μ _ V p (Characteristic.complex μ V) (Characteristic.complex μ _))
  have eq : (ν.pullback (TopCat.ofHom p)).toRingHom ∘
      (fun j => part ℚ (TopCat.of X) (2*j) (rationalize μ ν X (allC μ V))) =
      (fun j => part ℚ (TopCat.of Y) (2*j) (rationalize μ ν Y (allC μ (V.pullback p)))) := by
    funext j
    exact (part_pull ν p _ _).trans (congrArg _ e)
  unfold component pb
  rw [map_smul]
  exact congrArg ((k.factorial : ℚ)⁻¹ • ·)
    ((newton_map V.rank _ (ν.pullback (TopCat.ofHom p)).toRingHom (k+1) k).trans
      (congrArg (fun c => newton V.rank c (k+1) k) eq))

theorem homogeneous (V : VBundle ℂ X) (k : ℕ) :
    part ℚ (TopCat.of X) (2*k) (component μ ν V k) = component μ ν V k := by
  obtain ⟨Z,t,g,hg,⟨L,⟨h⟩⟩,_⟩ := Chern.common ℚ V V
  apply pull_injective ν g hg
  change pb ν g _ = pb ν g _
  rw [part_pull,component_pull]
  let := (ν.ring (TopCat.of Z)).gradedRing
  let := (ν.ring (TopCat.of Z)).algebra
  obtain ⟨x,hx,he⟩ := component_split μ ν _ _ h
  rw [he,Finset.smul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : x i = rationalize μ ν Z (root μ (L i)) := by
    ext n
    obtain ⟨f,hf⟩ := rep_exists (root μ (L i) n)
    exact rep_unique (hx i n f hf) (rationalize_change μ ν _ n f hf)
  obtain ⟨v,hv,_⟩ := rationalize_of μ ν 2 (chern μ (L i) 1)
  obtain ⟨b,hb⟩ := power_degree (ν.ring (TopCat.of Z)) v k
  change rationalize μ ν Z (root μ (L i)) = DirectSum.of _ 2 v at hv
  rw [hi,hv,hb,← DirectSum.of_smul,part_self]

def stratum (E : PlaneBundle ℂ X) (k : ℕ) : H ℚ (TopCat.of X) (2*k) :=
  (Equiv.ofBijective _ (Chern.strata E.rank ℚ (2*k))).symm
    (fun i => component μ ν (E.part i) k (2*k))

theorem stratum_pull (E : PlaneBundle ℂ X) (k i : ℕ) :
    pb ν (inclusion E.rank i) (DirectSum.of _ (2*k) (stratum μ ν E k)) =
      component μ ν (E.part i) k := by
  have he : hPullback ℚ (TopCat.ofHom (inclusion E.rank i)) (2*k) (stratum μ ν E k) =
      component μ ν (E.part i) k (2*k) :=
    congrFun ((Equiv.ofBijective _ (Chern.strata E.rank ℚ (2*k))).apply_symm_apply
      (fun j => component μ ν (E.part j) k (2*k))) i
  unfold pb
  rw [ν.pullback_homogeneous,he]
  exact homogeneous μ ν _ k

open CategoryTheory in
theorem roots_of_components (a : Absolute)
    (ha : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] h
      (E : PlaneBundle ℂ T) k, a T h (ofBundle E) (2*k) = stratum μ ν E k) :
    Roots μ ν a := by
  intro T _ _ _ h E i U _ g L hs
  obtain ⟨x,hx,he⟩ := component_split μ ν _ _ hs
  refine ⟨x,hx,fun k => ?_⟩
  change part ℚ (TopCat.of U) (2*k) (pb ν _ _) = _
  rw [← part_pull]
  change pb ν _ (DirectSum.of _ (2*k) (a T h (ofBundle E) (2*k))) = _
  rw [ha,← he,← component_pull,← stratum_pull μ ν E k i]
  unfold pb
  rw [ν.pullback_homogeneous,ν.pullback_homogeneous,ν.pullback_homogeneous]
  change DirectSum.of _ _ (hPullback ℚ (CategoryStruct.comp
    (TopCat.ofHom g) (TopCat.ofHom (inclusion E.rank i))) (2*k) (stratum μ ν E k)) = _
  simp only [hPullback,CategoryTheory.op_comp,CategoryTheory.Functor.map_comp]
  rfl

theorem splitData (V : VBundle ℂ X) (L) (h : LineSplitting V L) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    ∃ v : Fin V.rank → H ℚ (TopCat.of X) 2,
      (∀ i, rationalize μ ν X (root μ (L i)) = DirectSum.of _ 2 (v i)) ∧
      rationalize μ ν X (allC μ V) =
        ((List.finRange V.rank).map fun i => 1 + DirectSum.of _ 2 (v i)).prod := by
  let := (ν.ring (TopCat.of X)).gradedRing
  choose v hv _ using fun i => rationalize_of μ ν 2 (chern μ (L i) 1)
  have hx (i) : rationalize μ ν X (root μ (L i)) = DirectSum.of _ 2 (v i) := hv i
  refine ⟨v,hx,?_⟩
  simp only [← hx]
  exact (Chern.rational μ ν X).choose_spec.2.2.1 V L h

theorem component_add (V W : VBundle ℂ X) (k : ℕ) :
    component μ ν (V.sum W) k = component μ ν V k + component μ ν W k := by
  obtain ⟨Z,t,g,hg,⟨L,⟨h⟩⟩,⟨M,⟨l⟩⟩⟩ := Chern.common ℚ V W
  apply pull_injective ν g hg
  rw [map_add]
  change pb ν g _ = pb ν g _ + pb ν g _
  rw [component_pull,component_pull,component_pull]
  let := (ν.ring (TopCat.of Z)).gradedRing
  let := (ν.ring (TopCat.of Z)).algebra
  obtain ⟨v,_,hv⟩ := splitData μ ν _ _ h
  obtain ⟨w,_,hw⟩ := splitData μ ν _ _ l
  let u : Fin (V.rank + W.rank) → H ℚ (TopCat.of Z) 2 :=
    Sum.elim v w ∘ finSumFinEquiv.symm
  have hu : rationalize μ ν Z (allC μ ((V.sum W).pullback g)) =
      ((List.finRange (V.rank + W.rank)).map fun i => 1 + DirectSum.of _ 2 (u i)).prod := by
    have natural (A : VBundle ℂ X) :
        rationalize μ ν Z (allC μ (A.pullback g)) = pb ν g (rationalize μ ν X (allC μ A)) := by
      rw [rationalize_pull]
      exact congrArg (rationalize μ ν Z)
        (total_pull μ _ A g (Characteristic.complex μ A) (Characteristic.complex μ _)).symm
    have mul : rationalize μ ν X (allC μ (V.sum W)) =
        times ν (rationalize μ ν X (allC μ V)) (rationalize μ ν X (allC μ W)) :=
      (Chern.rational μ ν X).choose_spec.2.1 V W
    rw [natural,mul]
    let := (ν.ring (TopCat.of X)).gradedRing
    let := (ν.ring (TopCat.of X)).algebra
    have mp (a b : Q X) : pb ν g (times ν a b) = pb ν g a * pb ν g b :=
      map_mul (ν.pullback (TopCat.ofHom g)) a b
    rw [mp,← natural,← natural,hv,hw]
    simp only [List.finRange,List.map_ofFn,Function.comp_def]
    rw [List.ofFn_add,List.prod_append]
    congr 3
    · funext i
      change _ = 1 + DirectSum.of (H ℚ (TopCat.of Z)) 2
        (Sum.elim v w (finSumFinEquiv.symm (Fin.castAdd (W.pullback g).rank i)))
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    · funext i
      simp only [u,Function.comp_def,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr]
  have rank : ((V.sum W).pullback g).rank = V.rank + W.rank := Module.finrank_prod
  unfold component
  rw [rank,splitNewton (ν.ring _) _ u hu k,splitNewton (ν.ring _) _ v hv k,
    splitNewton (ν.ring _) _ w hw k,Fin.sum_univ_add,smul_add]
  simp only [u,Function.comp_def,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,Sum.elim_inl,Sum.elim_inr]
  rfl
end Components

section Exponential
variable {R : Type*} [Ring R] [Algebra ℚ R]

theorem exp_product (x y : R) (h : Commute x y) (k : ℕ) :
    (k.factorial : ℚ)⁻¹ • (x+y)^k =
    ∑ a ∈ antidiagonal k, ((a.1.factorial : ℚ)⁻¹ • x^a.1) *
      ((a.2.factorial : ℚ)⁻¹ • y^a.2) := by
  rw [h.add_pow',Finset.smul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hk := mem_antidiagonal.mp ha
  subst k
  have eq : (((a.1+a.2).factorial : ℚ)⁻¹ * (Nat.choose (a.1+a.2) a.1 : ℚ)) =
      (a.1.factorial : ℚ)⁻¹ * (a.2.factorial : ℚ)⁻¹ := by
    have hh := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_choose_mul_factorial_mul_factorial a.2 a.1)
    push_cast at hh
    rw [Nat.add_comm] at hh
    field_simp
    rw [mul_right_comm]; exact hh
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,eq,mul_smul,smul_mul_assoc,mul_smul_comm]

theorem tensor_exp {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
    (x : ι → R) (y : κ → R) (e : σ ≃ ι × κ)
    (h : ∀ i j, Commute (x i) (y j)) (k : ℕ) :
    (k.factorial : ℚ)⁻¹ • ∑ s, (x (e s).1 + y (e s).2)^k =
    ∑ a ∈ antidiagonal k, ((a.1.factorial : ℚ)⁻¹ • ∑ i, (x i)^a.1) *
      ((a.2.factorial : ℚ)⁻¹ • ∑ j, (y j)^a.2) := by
  rw [← show (∑ z : ι × κ, (x z.1 + y z.2)^k) = ∑ s, (x (e s).1 + y (e s).2)^k from
    (Equiv.sum_comp e (fun z => (x z.1 + y z.2)^k)).symm,Finset.smul_sum]
  simp_rw [fun z : ι × κ => exp_product (x z.1) (y z.2) (h _ _) k]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,Finset.smul_sum,Finset.smul_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum]

end Exponential

theorem component_tensor (μ : ZRing) (ν : QRing) {X : Type} [TopologicalSpace X]
    (V W : VBundle ℂ X) (k : ℕ) :
    component μ ν (V.tensor W) k = ∑ a ∈ antidiagonal k,
      times ν (component μ ν V a.1) (component μ ν W a.2) := by
  obtain ⟨Z,t,g,hg,⟨L,⟨h⟩⟩,⟨M,⟨l⟩⟩⟩ := Chern.common ℚ V W
  let := (ν.ring (TopCat.of Z)).gradedRing
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of Z)).algebra
  let := (ν.ring (TopCat.of X)).algebra
  let := (μ.ring (TopCat.of Z)).gradedRing
  let := (μ.ring (TopCat.of X)).gradedRing
  apply pull_injective ν g hg
  have mp (a b : Q X) : pb ν g (times ν a b) = pb ν g a * pb ν g b :=
    map_mul (ν.pullback (TopCat.ofHom g)) a b
  rw [map_sum]
  change pb ν g _ = ∑ a ∈ antidiagonal k,
    pb ν g (times ν (component μ ν V a.1) (component μ ν W a.2))
  simp only [mp,component_pull]
  obtain ⟨v,hv',hv⟩ := splitData μ ν _ _ h
  obtain ⟨w,hw',hw⟩ := splitData μ ν _ _ l
  obtain ⟨e,he⟩ := Chern.tensorPull μ V W g L M h l
  let u : Fin (V.tensor W).rank → H ℚ (TopCat.of Z) 2 :=
    fun i => v (e i).1 + w (e i).2
  have hu : rationalize μ ν Z (allC μ ((V.tensor W).pullback g)) =
      ((List.finRange (V.tensor W).rank).map fun i => 1 + DirectSum.of _ 2 (u i)).prod := by
    have ht : μ.pullback (TopCat.ofHom g) (allC μ (V.tensor W)) =
        allC μ ((V.tensor W).pullback g) :=
      total_pull μ _ _ g (Characteristic.complex μ _) (Characteristic.complex μ _)
    rw [← ht,he,map_list_prod,List.map_map]
    simp only [Function.comp_def,map_add,map_one,hv',hw',u]
  unfold component
  rw [show ((V.tensor W).pullback g).rank = (V.tensor W).rank from rfl,splitNewton (ν.ring _) _ u hu k]
  simp only [splitNewton (ν.ring _) _ v hv,splitNewton (ν.ring _) _ w hw,u,map_add]
  exact tensor_exp (fun i => DirectSum.of _ 2 (v i)) (fun j => DirectSum.of _ 2 (w j))
    e (fun i j => central_class (ν.ring _) (w j) (by norm_num) _) k

open P202.Cellular P202Specs.SingularChains

theorem bounded (X : Type) [TopologicalSpace X] [CompactSpace X] (h : Nonempty (CWStructure X)) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Subsingleton (H ℚ (TopCat.of X) j) := by
  obtain ⟨C⟩ := h
  have hf := CharacterProducts.finiteIndex X
  obtain ⟨N,hN⟩ := (P202.Homology.EulerPoincare.finiteCWFiniteType X hf ℚ).2
  refine ⟨N,fun j hj => ?_⟩
  have : Subsingleton (homology ℚ ℚ (TopCat.of X) (j : ℤ)) :=
    ModuleCat.isZero_iff_subsingleton.mp (hN j hj)
  exact (P202.UniversalCoefficients.evaluation_bijective ℚ
    (ordinaryComplex ℚ ℚ (TopCat.of X)) (j : ℤ)).injective.subsingleton

section Assembly
variable (μ : ZRing) (ν : QRing) {X : Type} [TopologicalSpace X] [CompactSpace X]
  (h : Nonempty (CWStructure X)) (E : PlaneBundle ℂ X)

def bundleCharacter : Q X :=
  ∑ k ∈ range (bounded X h).choose, DirectSum.of _ (2*k) (stratum μ ν E k)

theorem bundleCharacter_even (k : ℕ) :
    bundleCharacter μ ν h E (2*k) = stratum μ ν E k := by
  by_cases hk : k < (bounded X h).choose
  · unfold bundleCharacter
    rw [DirectSum.sum_apply,Finset.sum_eq_single_of_mem k (mem_range.mpr hk),DirectSum.of_eq_same]
    intro i _ hi
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  · have := (bounded X h).choose_spec (2*k) (by omega)
    exact Subsingleton.elim _ _

theorem bundleCharacter_odd (j : ℕ) (hj : ¬Even j) :
    bundleCharacter μ ν h E j = 0 := by
  unfold bundleCharacter
  rw [DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun i _ => DirectSum.of_eq_of_ne _ _ _ ?_
  rintro rfl
  exact hj (even_two_mul _)

open CategoryTheory in
omit [CompactSpace X] in
theorem stratum_natural {Y : Type} [TopologicalSpace Y] (p : C(Y,X)) (k : ℕ) :
    hPullback ℚ (TopCat.ofHom p) _ (stratum μ ν E k) = stratum μ ν (E.pullback p) k := by
  apply (Chern.strata (E.pullback p).rank ℚ (2*k)).injective
  funext i
  let f : C(Level (E.pullback p).rank i,Level E.rank i) :=
    ⟨fun x => ⟨p x.val,x.property⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have eq := congrArg (pb ν f) (stratum_pull μ ν E k i)
  rw [component_pull] at eq
  have he := eq.trans (stratum_pull μ ν (E.pullback p) k i).symm
  unfold pb at he
  rw [ν.pullback_homogeneous,ν.pullback_homogeneous,ν.pullback_homogeneous] at he
  refine Eq.trans ?_ (DirectSum.of_injective _ he)
  let a := TopCat.ofHom (inclusion (E.pullback p).rank i)
  let b := TopCat.ofHom (inclusion E.rank i)
  have comp : a ≫ TopCat.ofHom p = TopCat.ofHom f ≫ b := rfl
  have e := congrArg (fun z => (P202Specs.CohomologyPairs.ordinaryCohomologyFunctor ℚ ℚ
    ((2*k : ℕ) : ℤ)).map (Quiver.Hom.op z)) comp
  simp only [op_comp,Functor.map_comp] at e
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) _

theorem bundleCharacter_pull {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (l : Nonempty (CWStructure Y)) (p : C(Y,X)) :
    pb ν p (bundleCharacter μ ν h E) = bundleCharacter μ ν l (E.pullback p) := by
  ext n
  apply DirectSum.of_injective (β := H ℚ (TopCat.of Y)) n
  change part ℚ (TopCat.of Y) n (pb ν p _) = _
  rw [← part_pull]
  change pb ν p (DirectSum.of _ n (bundleCharacter μ ν h E n)) = _
  by_cases hn : Even n
  · obtain ⟨k,hk⟩ := hn
    rw [← two_mul] at hk
    subst n
    rw [bundleCharacter_even,bundleCharacter_even,pb,ν.pullback_homogeneous,stratum_natural]
  · rw [bundleCharacter_odd μ ν _ _ n hn,bundleCharacter_odd μ ν _ _ n hn,
      pb,ν.pullback_homogeneous,map_zero]

end Assembly

section Pieces
open PlaneBundle
variable (μ : ZRing) (ν : QRing) {X : Type} [TopologicalSpace X]

theorem component_iso {V W : VBundle ℂ X} (e : V.Iso W) (r : V.rank = W.rank) (k : ℕ) :
    component μ ν V k = component μ ν W k := by
  let := (μ.ring (TopCat.of X)).gradedRing
  have form (A : VBundle ℂ X) : allC μ A = 1 + ∑ j : Fin A.rank,
      DirectSum.of _ _ (chern μ A (A.rank-j.val)) := by
    unfold allC total
    refine congrArg (1 + ·) (sum_congr rfl fun j _ => ?_)
    exact congrArg (DirectSum.of _ _) ((Characteristic.complex μ A).2.2.1 j).symm
  have he (j) := ProjectiveIso.classes_eq e r μ (by decide : 0 < 2)
    complex_scalarSign (Characteristic.complex μ V) (Characteristic.complex μ W) j
  have eq : allC μ V = allC μ W := by
    rw [form,form]
    simp only [chern,he]
    rw [r]
  unfold component
  rw [eq,r]

def piece (E : PlaneBundle ℂ X) (k : ℕ) : Q X :=
  DirectSum.of _ (2*k) (stratum μ ν E k)

open CategoryTheory in
theorem piece_pull (E : PlaneBundle ℂ X) (k i : ℕ)
    {Y : Type} [TopologicalSpace Y] (g : C(Y,Level E.rank i)) :
    pb ν ((inclusion E.rank i).comp g) (piece μ ν E k) =
      component μ ν ((E.part i).pullback g) k := by
  rw [← component_pull,← stratum_pull μ ν E k i]
  unfold piece pb
  rw [ν.pullback_homogeneous,ν.pullback_homogeneous,ν.pullback_homogeneous]
  change DirectSum.of _ _ (hPullback ℚ (TopCat.ofHom g ≫ TopCat.ofHom (inclusion E.rank i))
    (2*k) (stratum μ ν E k)) = _
  simp only [hPullback,op_comp,Functor.map_comp]
  rfl

theorem piece_assembly {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (f : C(X,I)) (D : ∀ i, VBundle ℂ (Level f i)) (k : ℕ) (i : I) :
    pb ν (pieceInclusion f i) (piece μ ν (Assembly.assemble f D) k) =
      component μ ν (D i) k := by
  obtain ⟨e⟩ := Chern.assemblyIso f D i
  exact (piece_pull μ ν _ k _ (pieceMap f D i)).trans
    (component_iso μ ν e ((Assembly.assemble f D).dimension (D i).rank).symm k).symm

theorem piece_joint (E F : PlaneBundle ℂ X) (k : ℕ) (i : ℕ × ℕ) :
    let p := pieceInclusion (E.rank.prodMk F.rank) i
    pb ν p (piece μ ν E k) = component μ ν (jointLeft E F i) k ∧
    pb ν p (piece μ ν F k) = component μ ν (jointRight E F i) k := by
  let r := E.rank.prodMk F.rank
  let l : C(Level r i,Level E.rank i.1) :=
    ⟨fun x => ⟨x.val,congrArg Prod.fst x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let b : C(Level r i,Level F.rank i.2) :=
    ⟨fun x => ⟨x.val,congrArg Prod.snd x.property⟩,continuous_subtype_val.subtype_mk _⟩
  exact ⟨piece_pull μ ν E k _ l,piece_pull μ ν F k _ b⟩

open CategoryTheory in
theorem detect_joint (E F : PlaneBundle ℂ X) (a b : Q X)
    (eq : ∀ i, pb ν (pieceInclusion (E.rank.prodMk F.rank) i) a =
      pb ν (pieceInclusion (E.rank.prodMk F.rank) i) b) : a = b := by
  ext n
  let r := E.rank.prodMk F.rank
  let t : C(X,ℕ) := (⟨Nat.pairEquiv,continuous_of_discreteTopology⟩ : C(ℕ × ℕ,ℕ)).comp r
  apply (Chern.strata t ℚ n).injective
  funext j
  let i := Nat.pairEquiv.symm j
  let g : C(Level t j,Level r i) :=
    ⟨fun x => ⟨x.val,Nat.pairEquiv.injective (x.property.trans
      (Nat.pairEquiv.apply_symm_apply j).symm)⟩,continuous_subtype_val.subtype_mk _⟩
  have h := congrArg (part ℚ _ n) (eq i)
  rw [← part_pull,← part_pull] at h
  let f := pieceInclusion (E.rank.prodMk F.rank) i
  change pb ν f (DirectSum.of _ n (a n)) = pb ν f (DirectSum.of _ n (b n)) at h
  unfold pb at h
  rw [ν.pullback_homogeneous,ν.pullback_homogeneous] at h
  have e := congrArg (hPullback ℚ (TopCat.ofHom g) n) (DirectSum.of_injective _ h)
  change hPullback ℚ (TopCat.ofHom g ≫ TopCat.ofHom f) n (a n) =
    hPullback ℚ (TopCat.ofHom g ≫ TopCat.ofHom f) n (b n)
  simp only [hPullback,op_comp,Functor.map_comp]
  exact e

theorem piece_add (E F : PlaneBundle ℂ X) (k : ℕ) :
    piece μ ν (E.sum F) k = piece μ ν E k + piece μ ν F k := by
  apply detect_joint ν E F
  intro i
  let r := E.rank.prodMk F.rank
  let p := pieceInclusion r i
  have add (x y : Q X) : pb ν p (x+y) = pb ν p x + pb ν p y :=
    map_add (ν.pullback (TopCat.ofHom p)) x y
  have eq : pb ν p (piece μ ν (E.sum F) k) =
      component μ ν ((jointLeft E F i).sum (jointRight E F i)) k :=
    piece_assembly μ ν r (fun j => (jointLeft E F j).sum (jointRight E F j)) k i
  rw [eq,component_add,add,(piece_joint μ ν E F k i).1,(piece_joint μ ν E F k i).2]

theorem piece_tensor (E F : PlaneBundle ℂ X) (k : ℕ) :
    piece μ ν (E.tensor F) k = ∑ a ∈ antidiagonal k,
      times ν (piece μ ν E a.1) (piece μ ν F a.2) := by
  apply detect_joint ν E F
  intro i
  let r := E.rank.prodMk F.rank
  let p := pieceInclusion r i
  have eq : pb ν p (piece μ ν (E.tensor F) k) =
      component μ ν ((jointLeft E F i).tensor (jointRight E F i)) k :=
    piece_assembly μ ν r (fun j => (jointLeft E F j).tensor (jointRight E F j)) k i
  have mul (x y : Q X) : pb ν p (times ν x y) = times ν (pb ν p x) (pb ν p y) := by
    let := (ν.ring (TopCat.of X)).gradedRing
    let := (ν.ring (TopCat.of (Level r i))).gradedRing
    exact map_mul (ν.pullback (TopCat.ofHom p)) x y
  rw [eq,component_tensor]
  conv_rhs => unfold pb; rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  exact ((mul _ _).trans (congrArg₂ (times ν) (piece_joint μ ν E F a.1 i).1
    (piece_joint μ ν E F a.2 i).2)).symm

theorem bundleCharacter_add [CompactSpace X] (h : Nonempty (CWStructure X))
    (E F : PlaneBundle ℂ X) : bundleCharacter μ ν h (E.sum F) =
      bundleCharacter μ ν h E + bundleCharacter μ ν h F := by
  unfold bundleCharacter
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl fun k _ => piece_add μ ν E F k

theorem bundleCharacter_tensor [CompactSpace X] (h : Nonempty (CWStructure X))
    (E F : PlaneBundle ℂ X) :
    bundleCharacter μ ν h (E.tensor F) =
      times ν (bundleCharacter μ ν h E) (bundleCharacter μ ν h F) := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let N := (bounded X h).choose
  have vanish (A : PlaneBundle ℂ X) (j : ℕ) (hj : N ≤ j) : piece μ ν A j = 0 := by
    have : Subsingleton (H ℚ (TopCat.of X) (2*j)) :=
      (bounded X h).choose_spec _ (hj.trans (by omega))
    exact (congrArg (DirectSum.of _ (2*j)) (Subsingleton.elim (stratum μ ν A j) 0)).trans
      (map_zero _)
  change (∑ j ∈ range N, piece μ ν (E.tensor F) j) =
    (∑ i ∈ range N, piece μ ν E i) * ∑ j ∈ range N, piece μ ν F j
  let S := (range N) ×ˢ (range N)
  let d (a : ℕ × ℕ) := a.1 + a.2
  let u (a : ℕ × ℕ) := piece μ ν E a.1 * piece μ ν F a.2
  have hd : ∀ a ∈ S, d a ∈ range (N+N) := by
    intro a ha
    simp only [S,mem_product,mem_range] at ha
    exact mem_range.mpr (Nat.add_lt_add ha.1 ha.2)
  have hh : ∑ a ∈ S, u a = (∑ i ∈ range N, piece μ ν E i) *
      ∑ j ∈ range N, piece μ ν F j := by
    rw [sum_product,Finset.sum_mul]
    simp only [u,Finset.mul_sum]
  rw [← hh,← sum_fiberwise_of_maps_to hd]
  refine (sum_subset (show range N ⊆ range (N+N) from range_mono (by omega))
    (fun j _ hj => vanish (E.tensor F) j (Nat.le_of_not_gt (mt mem_range.mpr hj)))).trans ?_
  refine sum_congr rfl fun k _ => ?_
  rw [piece_tensor]
  symm
  refine sum_subset (fun a ha => mem_antidiagonal.mpr (mem_filter.mp ha).2) ?_
  intro a ha hn
  have h' : a ∉ S := fun hS => hn (mem_filter.mpr ⟨hS,mem_antidiagonal.mp ha⟩)
  simp only [S,mem_product,mem_range] at h'
  change piece μ ν E a.1 * piece μ ν F a.2 = 0
  by_cases e : a.1 < N
  · rw [vanish F _ (by omega),mul_zero]
  · rw [vanish E _ (by omega),zero_mul]

private theorem iso_parts {r : C(X,ℕ)} {A B : ∀ n, VBundle ℂ (Level r n)}
    {a : ∀ n, (A n).rank = n} {b : ∀ n, (B n).rank = n}
    (e : PlaneBundle.Iso (⟨r,A,a⟩ : PlaneBundle ℂ X) ⟨r,B,b⟩)
    (n : ℕ) : Nonempty ((A n).Iso (B n)) := by
  let V : PlaneBundle ℂ X := ⟨r,A,a⟩
  let W : PlaneBundle ℂ X := ⟨r,B,b⟩
  let u (x : Level r n) : (A n).E x ≃ₗ[ℂ] (B n).E x :=
    ((Transport.atLevel V n x).symm.trans (Transport.fiberIso e x.val)).trans
      (Transport.atLevel W n x)
  refine ⟨u,?_,?_⟩
  · apply (Topology.IsEmbedding.sigmaMk («σ» := fun j => (B j).Total)
      (i := n)).isInducing.continuous_iff.mpr
    refine (e.hom.continuous.comp (continuous_sigmaMk (i := n))).congr ?_
    rintro ⟨⟨x,h⟩,v⟩
    subst n
    rfl
  · apply (Topology.IsEmbedding.sigmaMk («σ» := fun j => (A j).Total)
      (i := n)).isInducing.continuous_iff.mpr
    refine (e.inv.continuous.comp (continuous_sigmaMk (i := n))).congr ?_
    rintro ⟨⟨x,h⟩,v⟩
    subst n
    rfl

theorem bundleCharacter_iso [CompactSpace X] (h : Nonempty (CWStructure X))
    {E F : PlaneBundle ℂ X} (e : E.Iso F) :
    bundleCharacter μ ν h E = bundleCharacter μ ν h F := by
  have hr : E.rank = F.rank := ContinuousMap.ext (rank_iso e)
  obtain ⟨r,A,a⟩ := E
  obtain ⟨s,B,b⟩ := F
  change r = s at hr
  subst s
  unfold bundleCharacter
  refine sum_congr rfl fun k _ => congrArg (DirectSum.of _ _) ?_
  apply (Chern.strata r ℚ (2*k)).injective
  funext i
  obtain ⟨l⟩ := iso_parts e i
  have eq := (stratum_pull μ ν ⟨r,A,a⟩ k i).trans
    ((component_iso μ ν l ((a i).trans (b i).symm) k).trans
      (stratum_pull μ ν ⟨r,B,b⟩ k i).symm)
  unfold pb at eq
  rw [ν.pullback_homogeneous,ν.pullback_homogeneous] at eq
  exact DirectSum.of_injective _ eq

def absolute : Absolute := fun _X _ _ _ h =>
  (BundleGroup.completion.2.2.2 (bundleCharacter μ ν h)
    (fun e => bundleCharacter_iso μ ν h e) (bundleCharacter_add μ ν h)).choose

theorem absolute_bundle [CompactSpace X] [T2Space X] (h : Nonempty (CWStructure X))
    (E : PlaneBundle ℂ X) : absolute μ ν X h (ofBundle E) = bundleCharacter μ ν h E :=
  (BundleGroup.completion.2.2.2 (bundleCharacter μ ν h)
    (fun e => bundleCharacter_iso μ ν h e) (bundleCharacter_add μ ν h)).choose_spec.1 E

theorem absolute_roots : Roots μ ν (absolute μ ν) := by
  apply roots_of_components
  intro T _ _ _ h E k
  rw [absolute_bundle,bundleCharacter_even]

theorem absolute_mul [CompactSpace X] [T2Space X] (h : Nonempty (CWStructure X))
    (t : Binary.{0}) (ht : TensorRing t) (x y : K0 X) :
    absolute μ ν X h (t X x y) = times ν (absolute μ ν X h x) (absolute μ ν X h y) := by
  let := (ν.ring (TopCat.of X)).gradedRing
  obtain ⟨g,hg,hm⟩ := descend t ht (bundleCharacter μ ν h)
    (fun e => bundleCharacter_iso μ ν h e) (bundleCharacter_add μ ν h)
    (bundleCharacter_tensor μ ν h)
  have eq := (BundleGroup.completion.2.2.2 (bundleCharacter μ ν h)
    (fun e => bundleCharacter_iso μ ν h e) (bundleCharacter_add μ ν h)).unique
    (absolute_bundle μ ν h) hg
  rw [eq]
  exact hm x y

theorem absolute_natural [CompactSpace X] [T2Space X]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h : Nonempty (CWStructure X)) (l : Nonempty (CWStructure Y))
    (f : C(X,Y)) r (hr : BundleGroup.Pulls f r) (z : K0 Y) :
    absolute μ ν X h (r z) = pb ν f (absolute μ ν Y l z) := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of Y)).gradedRing
  let := (ν.ring (TopCat.of X)).algebra
  let := (ν.ring (TopCat.of Y)).algebra
  refine descend_natural _ _ (ν.pullback (TopCat.ofHom f)).toAddMonoidHom f r hr ?_ z
  intro E
  rw [absolute_bundle,absolute_bundle]
  exact (bundleCharacter_pull μ ν l E h f).symm

theorem absolute_odd [CompactSpace X] [T2Space X] (h : Nonempty (CWStructure X))
    (z : K0 X) (n : ℕ) (hn : ¬Even n) : absolute μ ν X h z n = 0 := by
  obtain ⟨E,r,rfl⟩ := BundleGroup.normal z
  rw [map_sub,absolute_bundle,absolute_bundle]
  change bundleCharacter μ ν h E n - bundleCharacter μ ν h _ n = 0
  rw [bundleCharacter_odd μ ν _ _ n hn,bundleCharacter_odd μ ν _ _ n hn,sub_zero]

theorem piece_zero (V : VBundle ℂ X) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    component μ ν V 0 = (V.rank : Q X) := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of X)).algebra
  simp [component,newton]

open CategoryTheory in
theorem piece_line :
    letI := (ν.ring (TopCat.of X)).gradedRing
    piece μ ν (PlaneBundle.trivial ℂ X 1) 0 = 1 := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let E := PlaneBundle.trivial ℂ X 1
  let s : C(X,Level E.rank 1) := ⟨fun x => ⟨x,rfl⟩,continuous_id.subtype_mk _⟩
  have he := piece_pull μ ν E 0 1 s
  rw [piece_zero,show ((E.part 1).pullback s).rank = 1 from E.dimension 1,Nat.cast_one] at he
  unfold piece pb at he
  rw [ν.pullback_homogeneous] at he
  change DirectSum.of _ _ (hPullback ℚ (𝟙 (TopCat.of X)) _ (stratum μ ν E 0)) = _ at he
  simp only [hPullback,op_id] at he
  rw [(P202Specs.CohomologyPairs.ordinaryCohomologyFunctor ℚ ℚ ((2*0 : ℕ) : ℤ)).map_id] at he
  exact he

lemma idempotent_components {R : Type} [Ring R] (c : ℕ → R)
    (h : c 0 = 1) (e : ∀ k, c k = ∑ a ∈ antidiagonal k, c a.1 * c a.2)
    (k : ℕ) (hk : 0 < k) : c k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have eq := e k
    have hm : (0,k) ∈ antidiagonal k := mem_antidiagonal.mpr (zero_add k)
    rw [← add_sum_erase _ _ hm,sum_eq_single_of_mem (k,0)
      (mem_erase.mpr ⟨by simp [hk.ne'],mem_antidiagonal.mpr (add_zero k)⟩)] at eq
    · simp only [h,one_mul,mul_one] at eq
      exact add_left_cancel ((add_zero (c k)).trans eq).symm
    · rintro ⟨i,j⟩ hij hne
      simp only [mem_erase,Finset.HasAntidiagonal.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hij hne
      rw [ih i (by omega) (by omega),zero_mul]

theorem absolute_unit [CompactSpace X] [T2Space X] (h : Nonempty (CWStructure X))
    (t : Binary.{0}) (ht : TensorRing t) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    absolute μ ν X h (Products.line X) = 1 := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let E := PlaneBundle.trivial ℂ X 1
  have eq (k : ℕ) : piece μ ν E k = ∑ a ∈ antidiagonal k,
      piece μ ν E a.1 * piece μ ν E a.2 := by
    have he : ofBundle E = ofBundle (E.tensor E) :=
      (ht.unit (ofBundle E)).symm.trans (ht.tensor E E)
    have hz := congrArg (fun z => DirectSum.of _ (2*k) (absolute μ ν X h z (2*k))) he
    simp only [absolute_bundle,bundleCharacter_even] at hz
    exact hz.trans (piece_tensor μ ν E E k)
  have hp := idempotent_components (piece μ ν E) (piece_line μ ν) eq
  change absolute μ ν X h (ofBundle E) = _
  rw [absolute_bundle]
  ext n
  apply DirectSum.of_injective (β := H ℚ (TopCat.of X)) n
  by_cases hn : Even n
  · obtain ⟨k,hk⟩ := hn
    rw [← two_mul] at hk
    subst n
    rw [bundleCharacter_even]
    by_cases hk : k = 0
    · subst k
      change piece μ ν E 0 = part ℚ (TopCat.of X) 0 1
      rw [piece_line,DirectSum.one_def,part_self]
    · rw [DirectSum.one_def,DirectSum.of_eq_of_ne _ _ _ (by omega),map_zero]
      exact hp k (by omega)
  · have hn' : n ≠ 0 := fun e => hn (e ▸ Even.zero)
    rw [bundleCharacter_odd μ ν _ _ _ hn,DirectSum.one_def,DirectSum.of_eq_of_ne _ _ _ hn']

theorem component_point (V : VBundle ℂ Unit) (k : ℕ) (hk : k ≠ 0) :
    component μ ν V k = 0 := by
  let := (μ.ring (TopCat.of Unit)).gradedRing
  let := (ν.ring (TopCat.of Unit)).gradedRing
  let := (ν.ring (TopCat.of Unit)).algebra
  have he : allC μ V = 1 := by
    unfold allC total
    rw [Finset.sum_eq_zero,add_zero]
    intro i _
    unfold liftCoeff
    rw [← (Characteristic.complex μ V).2.2.1 i]
    have hv := point_even (2*(V.rank-i.val)) (by omega) (even_two_mul _) (chern μ V (V.rank-i.val))
    unfold chern at hv
    rw [hv,map_zero]
  have hz (j : ℕ) (hj : 0 < j) :
      part ℚ (TopCat.of Unit) (2*j) (rationalize μ ν Unit (allC μ V)) = 0 := by
    rw [he,map_one,DirectSum.one_def,part_other _ (by omega)]
  unfold component
  rw [newton,ite_eq_right hk,hz k (by omega),mul_zero,Finset.sum_eq_zero,sub_zero,smul_zero]
  intro i hi
  rw [hz i.1 (mem_filter.mp hi).2.1,mul_zero,zero_mul]

theorem bundle_at [CompactSpace X] (h : Nonempty (CWStructure X)) (E : PlaneBundle ℂ X) (x : X) :
    letI := (ν.ring (TopCat.of Unit)).gradedRing
    pb ν (ContinuousMap.const Unit x) (bundleCharacter μ ν h E) = (E.rank x : Q Unit) := by
  let := (ν.ring (TopCat.of Unit)).gradedRing
  let s : C(Unit,Level E.rank (E.rank x)) := ContinuousMap.const Unit ⟨x,rfl⟩
  let p := ContinuousMap.const Unit x
  have read (k) : pb ν p (piece μ ν E k) = component μ ν ((E.part (E.rank x)).pullback s) k :=
    piece_pull μ ν E k _ s
  ext n
  apply DirectSum.of_injective (β := H ℚ (TopCat.of Unit)) n
  change part ℚ (TopCat.of Unit) n (pb ν p (bundleCharacter μ ν h E)) = part ℚ (TopCat.of Unit) n (E.rank x : Q Unit)
  rw [← part_pull]
  change pb ν p (DirectSum.of _ n (bundleCharacter μ ν h E n)) = _
  have hp : part ℚ (TopCat.of Unit) n (E.rank x : Q Unit) =
      E.rank x • part ℚ (TopCat.of Unit) n 1 := by
    rw [← map_nsmul,nsmul_eq_mul,mul_one]
  rw [hp]
  by_cases hn : Even n
  · obtain ⟨k,hk⟩ := hn
    rw [← two_mul] at hk
    subst n
    rw [bundleCharacter_even]
    change pb ν p (piece μ ν E k) = _
    rw [read]
    by_cases hk : k = 0
    · subst k
      rw [piece_zero,show ((E.part (E.rank x)).pullback s).rank = E.rank x from E.dimension _,
        Nat.mul_zero,nsmul_eq_mul,DirectSum.one_def,part_self,← DirectSum.one_def,mul_one]
    · rw [component_point μ ν _ _ hk,DirectSum.one_def,part_other _ (by omega),smul_zero]
  · have hn' : n ≠ 0 := fun e => hn (e ▸ Even.zero)
    rw [bundleCharacter_odd μ ν _ _ _ hn,map_zero,DirectSum.one_def,part_other _ hn',smul_zero]
    exact map_zero (ν.pullback (TopCat.ofHom p))

/-- The restriction of a virtual bundle to any point has character its virtual rank. -/
theorem absolute_at [CompactSpace X] [T2Space X] (h : Nonempty (CWStructure X))
    (x : X) (z : K0 X) :
    letI := (ν.ring (TopCat.of Unit)).gradedRing
    pb ν (ContinuousMap.const Unit x) (absolute μ ν X h z) = (rankAt ℂ x z : Q Unit) := by
  let := (ν.ring (TopCat.of Unit)).gradedRing
  let := (ν.ring (TopCat.of X)).gradedRing
  obtain ⟨E,r,rfl⟩ := BundleGroup.normal z
  have hp (a b : Q X) : pb ν (ContinuousMap.const Unit x) (a-b) =
      pb ν (ContinuousMap.const Unit x) a - pb ν (ContinuousMap.const Unit x) b :=
    map_sub (ν.pullback _) _ _
  rw [map_sub,map_sub,absolute_bundle,absolute_bundle,hp,bundle_at,bundle_at]
  change (E.rank x : Q Unit) - (r : Q Unit) =
    (((E.rank x : ℤ) - 0 - ((r : ℤ) - 0) : ℤ) : Q Unit)
  rw [sub_zero,sub_zero,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem reduced_range [CompactSpace X] [T2Space X] (h : Nonempty (CWStructure X))
    (x : X) (z : K0 X) (hz : evaluation ℂ x z = 0) :
    pb ν (ContinuousMap.const Unit x) (absolute μ ν X h z) = 0 := by
  let := (ν.ring (TopCat.of Unit)).gradedRing
  rw [absolute_at,(BundleK.evaluation_zero_iff x z).mp hz,Int.cast_zero]
end Pieces

section Reduced
open JointGeometry.Spectra.Specs PeriodicTheory PeriodicSpec
variable (μ : ZRing) (ν : QRing)

/-- On the based quotient this gives the degree-zero relative character. -/
def reducedZero (X : B) (h : Nice X) (k : FiniteBased X) : G 0 X →+ Q X :=
  letI := h.1
  letI := h.2
  (absolute μ ν X (k.2.map Subtype.val)).comp (evaluation ℂ X.point).ker.subtype

theorem reducedZero_range (X : B) (h : Nice X) (k : FiniteBased X) (z : G 0 X) :
    Range ν X 0 (reducedZero μ ν X h k z) := by
  let := h.1
  let := h.2
  refine ⟨reduced_range μ ν (k.2.map Subtype.val) X.point z.val z.property,fun n hn => ?_⟩
  apply absolute_odd μ ν (k.2.map Subtype.val) z.val
  rintro ⟨m,rfl⟩
  apply hn
  unfold Valid
  omega

theorem reducedZero_natural {X Y : B} (h : Nice X) (k : Nice Y)
    (l : FiniteBased X) (m : FiniteBased Y) (f : BasedMap X Y) r
    (hr : RelativeSequence.Induced f r) (z : G 0 Y) :
    reducedZero μ ν X h l (r z) = pb ν f.hom (reducedZero μ ν Y k m z) := by
  let := h.1
  let := h.2
  let := k.1
  let := k.2
  obtain ⟨P,hP,he⟩ := hr
  change absolute μ ν X (l.2.map Subtype.val) (r z).val =
    pb ν f.hom (absolute μ ν Y (m.2.map Subtype.val) z.val)
  rw [he]
  exact absolute_natural μ ν _ _ f.hom P hP _

theorem reducedZero_mul (X : B) (h : Nice X) (k : FiniteBased X)
    (t : Binary.{0}) (ht : TensorRing t) (x y z : G 0 X)
    (hz : letI := h.1; letI := h.2; z.val = t X x.val y.val) :
    reducedZero μ ν X h k z =
      times ν (reducedZero μ ν X h k x) (reducedZero μ ν X h k y) := by
  let := h.1
  let := h.2
  exact (congrArg (absolute μ ν X (k.2.map Subtype.val)) hz).trans
    (absolute_mul μ ν _ t ht _ _)

end Reduced
end IndexGeometry.TOP05.Character
end

noncomputable section
namespace IndexGeometry.TOP05.Character
open CharacterSpec BundleKSpec
open Products (Binary TensorRing)
open ChernSpec
open P202Specs.CupProduct JointTopology.ProjectiveFormula JointTopology Characteristic
open P202.Cellular P202Specs.SingularChains
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Hopf
open BottSpec (S2 beta)
variable (μ : ZRing) (ν : QRing)

theorem sphereTwo :
    Nonempty (CWStructure S2) ∧
    ∀ n : ℕ, n ≠ 0 → n ≠ 2 → Subsingleton (H ℚ (TopCat.of S2) n) := by
  obtain ⟨C,_,s⟩ := JointTopology.Homotopy.C4_7.sphereCells (X := S2) (r := 1)
    (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex]))
  refine ⟨⟨C⟩,fun n h k => ?_⟩
  have : IsEmpty (Cell S2 n) := s.1 n h k
  have : Subsingleton (homology ℚ ℚ (TopCat.of S2) (n : ℤ)) :=
    ModuleCat.isZero_iff_subsingleton.mp (P202.Homology.EulerPoincare.singularZero S2 ℚ n)
  exact (P202.UniversalCoefficients.evaluation_bijective ℚ
    (ordinaryComplex ℚ ℚ (TopCat.of S2)) (n : ℤ)).injective.subsingleton

theorem dualHopf_piece (k : ℕ) :
    piece μ ν BottSpec.H.dual k = component μ ν BottSpec.line.dual k := by
  let p := inclusion BottSpec.H.rank 1
  let s : C(S2,Level BottSpec.H.rank 1) := ⟨fun x => ⟨x,rfl⟩,continuous_id.subtype_mk _⟩
  have h : pb ν p (piece μ ν BottSpec.H.dual k) =
      component μ ν (BottSpec.H.part 1).dual k :=
    piece_assembly μ ν BottSpec.H.rank (fun i => (BottSpec.H.part i).dual) k 1
  have w : BottSpec.H.part 1 = BottSpec.line.pullback p := by
    rfl
  obtain ⟨e,_⟩ := (Bundles.Operations.vector BottSpec.line BottSpec.line p).2.2.2.2.1
  rw [w,← component_iso μ ν e rfl,← component_pull] at h
  have he := congrArg (pb ν s) h
  rw [CharacterProducts.composite,CharacterProducts.composite,
    show p.comp s = ContinuousMap.id S2 from rfl,CharacterProducts.ident,CharacterProducts.ident] at he
  exact he

theorem first_component {X : Type} [TopologicalSpace X] (V : VBundle ℂ X) (r : V.rank = 1) :
    component μ ν V 1 = rationalize μ ν X (root μ V) := by
  let := (μ.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of X)).algebra
  have form : allC μ V = 1 + ∑ j : Fin V.rank,
      DirectSum.of _ _ (chern μ V (V.rank-j.val)) := by
    unfold allC total
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (DirectSum.of _ _) ((Characteristic.complex μ V).2.2.1 j).symm
  have h : allC μ V = 1 + root μ V := by
    rw [form,r,Fin.sum_univ_one]
    rfl
  have empty : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)).filter (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 1) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp ha
    omega
  obtain ⟨b,hb,_⟩ := rationalize_of μ ν 2 (chern μ V 1)
  change rationalize μ ν X (root μ V) = DirectSum.of _ 2 b at hb
  unfold component
  rw [newton,ite_eq_right (by decide : (1 : ℕ) ≠ 0),empty,Finset.sum_empty,sub_zero,h,
    map_add,map_one,hb,map_add]
  simp only [Nat.mul_one,part_self]
  rw [DirectSum.one_def (H ℚ (TopCat.of X)),part_other _ (by decide : 2 ≠ 0)]
  rw [← DirectSum.one_def (H ℚ (TopCat.of X))]
  norm_num

theorem beta_character (t : Binary.{0}) (ht : TensorRing t) (h : Nonempty (CWStructure S2)) :
    absolute μ ν S2 h beta = rationalize μ ν S2 (root μ BottSpec.line.dual) := by
  let := (ν.ring (TopCat.of S2)).gradedRing
  let := (μ.ring (TopCat.of S2)).gradedRing
  change absolute μ ν S2 h (ofBundle BottSpec.H.dual - Products.line S2) = _
  rw [map_sub,absolute_unit μ ν h t ht,absolute_bundle,sub_eq_iff_eq_add]
  obtain ⟨b,hb,_⟩ := rationalize_of μ ν 2 (chern μ BottSpec.line.dual 1)
  change rationalize μ ν S2 (root μ BottSpec.line.dual) = DirectSum.of _ 2 b at hb
  have hr := Bundles.LineEuler.dualRank BottSpec.line (Module.finrank_self ℂ)
  ext n
  by_cases n0 : n = 0
  · subst n
    apply DirectSum.of_injective (β := H ℚ (TopCat.of S2)) 0
    change part ℚ (TopCat.of S2) 0 (bundleCharacter μ ν h BottSpec.H.dual) =
      part ℚ (TopCat.of S2) 0 (rationalize μ ν S2 (root μ BottSpec.line.dual) + 1)
    rw [map_add,hb,part_other _ (by decide : 0 ≠ 2),zero_add]
    have hz := dualHopf_piece μ ν 0
    rw [piece_zero,hr,Nat.cast_one] at hz
    change DirectSum.of _ (2*0) (bundleCharacter μ ν h BottSpec.H.dual (2*0)) = _
    rw [bundleCharacter_even]
    refine hz.trans ?_
    rw [DirectSum.one_def,part_self]
  by_cases n2 : n = 2
  · subst n
    apply DirectSum.of_injective (β := H ℚ (TopCat.of S2)) 2
    change DirectSum.of _ (2*1) (bundleCharacter μ ν h BottSpec.H.dual (2*1)) =
      part ℚ (TopCat.of S2) 2 (rationalize μ ν S2 (root μ BottSpec.line.dual) + 1)
    rw [bundleCharacter_even,map_add,hb,part_self,DirectSum.one_def,part_other _ (by decide : 2 ≠ 0),
      add_zero,← hb]
    exact (dualHopf_piece μ ν 1).trans (first_component μ ν _ hr)
  have := sphereTwo.2 n n0 n2
  exact Subsingleton.elim _ _

theorem absolute_laws (t : Binary.{0}) (ht : TensorRing t) :
    AbsoluteLaws μ ν t (absolute μ ν) := by
  refine ⟨absolute_roots μ ν,?_,?_,sphereTwo.1,?_⟩
  · intro X _ _ _ h
    exact ⟨absolute_unit μ ν h t ht,absolute_odd μ ν h,absolute_mul μ ν h t ht⟩
  · intro X Y _ _ _ _ _ _ h k f r hr
    exact absolute_natural μ ν h k f r hr
  · rw [beta_character μ ν t ht]
    exact rationalize_change μ ν _

end Hopf
end IndexGeometry.TOP05.Character
end

noncomputable section
namespace IndexGeometry.TOP05.Character
open CharacterSpec ChernSpec P202Specs.CupProduct JointTopology.ProjectiveFormula
open P202Specs.SingularChains P202Specs.CohomologyPairs JointGeometry.Spectra.Specs
open P202.Homology.SurfaceHomology P202.Homology.SurfaceHomology.CircleChains
open P202.Homology.SurfaceHomology.CircleGenerator
open P202.Cohomology.TorusRing
open PeriodicTheory (B S0)
open scoped unitInterval Simplicial
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem integral_orientation :
    ∃ v : H ℤ (TopCat.of Circle) 1, ∃ f, Rep v f ∧ f (loopSimplex canonicalLoop) = 1 := by
  obtain ⟨e,he⟩ := canonicalLoop_generator
  obtain ⟨v,hv⟩ := (circleEvaluation 1).surjective e.toLinearMap
  obtain ⟨f,hf⟩ := rep_exists v
  refine ⟨v,f,hf,?_⟩
  obtain ⟨a,rfl,ha⟩ := hf
  let K := ordinaryComplex ℤ ℤ (TopCat.of Circle)
  let z := K.cyclesMk (i := (1 : ℤ)) (ordinaryLoopChain canonicalLoop) 0
    ((ComplexShape.down ℤ).next_eq' (by norm_num))
    (ordinaryLoopChain_cycle canonicalLoop canonicalLoop_zero canonicalLoop_one)
  have hz : K.iCycles 1 z = ordinaryLoopChain canonicalLoop := K.i_cyclesMk _ _ _ _
  have b := evaluate_homologyπ (TopCat.of Circle) 1 a z
  rw [hv] at b
  change e canonicalLoopClass = _ at b
  rw [he] at b
  rw [← ha]
  refine Eq.trans ?_ b.symm
  change _ = (show K.X 1 →ₗ[ℤ] ℤ from (ordinaryCochains ℤ ℤ (TopCat.of Circle)).iCycles 1 a)
    (K.iCycles 1 z)
  rw [hz]
  rfl

theorem oriented (μ : ZRing) (ν : QRing) : ∃ u, Positive u := by
  obtain ⟨g,hg⟩ := CharacterOrientation.descend canonicalLoop (canonicalLoop_zero.trans canonicalLoop_one.symm)
  obtain ⟨v,f,hv,he⟩ := integral_orientation
  obtain ⟨b,_,hb⟩ := rationalize_of μ ν (X := Circle) 1 v
  let s := (simplexEquiv (TopCat.of Loop) 1).symm
    ⟨arc ∘ Convexity.StdSimplex.homeomorphI, arc_cont.comp
      Convexity.StdSimplex.homeomorphI.continuous⟩
  refine ⟨_,_,_,s,rfl,rep_pullback (TopCat.ofHom g) (hb f hv),?_,?_⟩
  · intro t
    simp only [s,Equiv.apply_symm_apply,ContinuousMap.coe_mk,Function.comp_apply,
      Homeomorph.apply_symm_apply]
    rfl
  · have eq : (TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op ⦋1⦌) s =
        loopSimplex canonicalLoop := by
      apply (simplexEquiv _ 1).injective
      rw [P202.SingularChains.simplexEquiv_postcomp]
      simp only [s,loopSimplex,Equiv.apply_symm_apply]
      exact ContinuousMap.ext fun x => hg _
    simp only [eq,he,Int.cast_one]
end IndexGeometry.TOP05.Character
end

noncomputable section
namespace IndexGeometry.TOP05.Character
open CharacterSpec ChernSpec P202Specs.CupProduct JointTopology.ProjectiveFormula
open P202Specs.SingularChains P202Specs.CohomologyPairs JointGeometry.Spectra.Specs
open P202.Homology.SurfaceHomology P202.Homology.SurfaceHomology.CircleChains
open P202.Homology.SurfaceHomology.CircleGenerator
open P202.Cohomology.TorusRing
open PeriodicTheory (B S0)
open scoped unitInterval Simplicial
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem positive_component {u : Q Loop} (h : Positive u) :
    ∃ v : H ℚ (TopCat.of Loop) 1, v ≠ 0 ∧ u = DirectSum.of _ 1 v := by
  obtain ⟨v,f,s,rfl,⟨a,ha,hf⟩,hs,he⟩ := h
  refine ⟨v,?_,rfl⟩
  intro hv
  obtain ⟨c,hc⟩ := (P202.CupProduct.homologyπ_eq_zero_iff_positive ℚ
    (TopCat.of Loop) 0 a).mp (ha.trans hv)
  have ht (x) : simplexEquiv (TopCat.of Loop) 1 s x = arc (intervalParameter x) := by
    simpa only [Homeomorph.symm_apply_apply] using! hs (Convexity.StdSimplex.homeomorphI x)
  have eq : face 0 s = face 1 s := by
    apply (simplexEquiv _ 0).injective
    rw [P202.SingularChains.simplexEquiv_face, P202.SingularChains.simplexEquiv_face]
    apply ContinuousMap.ext
    intro x
    simp only [ContinuousMap.comp_apply,ht,intervalParameter_face0,intervalParameter_face1,
      arc_one,arc_zero]
  have hb : boundary ℚ ℚ (TopCat.of Loop) 0 (Finsupp.single s (1:ℚ)) = 0 := by
    rw [P202.SingularChains.boundary_single]
    change (∑ i : Fin 2, (-1:ℚ)^i.val • Finsupp.single (face i s) (1:ℚ)) = _
    simp [Fin.sum_univ_two,eq]
  have hh := (hf s).trans he
  rw [← hc] at hh
  change c (boundary ℚ ℚ (TopCat.of Loop) 0 (Finsupp.single s 1)) = 1 at hh
  rw [hb,map_zero] at hh
  exact zero_ne_one hh

theorem exists_smash (X : B) [CompactSpace X] [T2Space X] :
    ∃ g : C(Loop × X,suspension X), (∀ t z, g (arc t,z) = suspMk X t z) ∧
      (∀ z, g (Loop.point,z) = (suspension X).point) ∧
      ∀ t, g (t,X.point) = (suspension X).point := by
  let f : C(I × X,suspension X) := ⟨_,continuous_suspMk X⟩
  have h : f.curry 0 = f.curry 1 := ContinuousMap.ext fun x =>
    (suspMk_eq_point (X := X) (t := 0) (x := x) (.inl rfl)).trans
      (suspMk_eq_point (.inr (.inl rfl))).symm
  obtain ⟨g,hg⟩ := CharacterOrientation.descend f.curry h
  refine ⟨g.uncurry,fun t z => DFunLike.congr_fun (hg t) z,?_,?_⟩
  · intro z
    rw [← arc_zero]
    exact (DFunLike.congr_fun (hg 0) z).trans (suspMk_eq_point (.inl rfl))
  · intro t
    obtain ⟨r,rfl⟩ := arc_surj t
    exact (DFunLike.congr_fun (hg r) X.point).trans (suspMk_eq_point (.inr (.inr rfl)))
end IndexGeometry.TOP05.Character
end

noncomputable section
namespace IndexGeometry.TOP05.Character
open CharacterSpec ChernSpec P202Specs.CupProduct JointTopology.ProjectiveFormula
open P202.Cellular Top03Specs.AbsoluteProductAlgebra
open scoped TensorProduct
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev rationalCup : QRing := cupRing ℚ

theorem finiteDegrees (X : Type) [TopologicalSpace X] [CompactSpace X]
    (h : Nonempty (CWStructure X)) : JointTopology.ProductsSpec.FiniteDegrees ℚ (TopCat.of X) := by
  obtain ⟨C⟩ := h
  have hf := CharacterProducts.finiteIndex X
  exact fun n => Or.inl ((P202.Homology.EulerPoincare.finiteCWFiniteType X hf ℚ).1 n)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
theorem box_part (ν : QRing) (p n : ℕ) (a : H ℚ (TopCat.of X) p) (b : Q Y) :
    part ℚ (TopCat.of (X × Y)) (p+n) (box ν (DirectSum.of _ p a) b) =
      box ν (DirectSum.of _ p a) (part ℚ (TopCat.of Y) n b) := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of Y)).gradedRing
  let := (ν.ring (TopCat.of (X × Y))).gradedRing
  unfold box times pb
  induction b using DirectSum.induction_on with
  | zero => simp only [map_zero,mul_zero]
  | add _ _ ih jh => simp only [map_add,mul_add,ih,jh]
  | of i x =>
    by_cases h : n = i
    · subst i
      rw [part_self,ν.pullback_homogeneous,ν.pullback_homogeneous,
        DirectSum.of_mul_of,part_self]
    · rw [part_other _ h,map_zero,mul_zero,ν.pullback_homogeneous,
        ν.pullback_homogeneous,DirectSum.of_mul_of,part_other _ (by omega)]

theorem box_of (p n : ℕ) (a : H ℚ (TopCat.of X) p) (b : H ℚ (TopCat.of Y) n) :
    box rationalCup (DirectSum.of _ p a) (DirectSum.of _ n b) =
      DirectSum.of _ (p+n) (cross ℚ (TopCat.of X) (TopCat.of Y) p n (a ⊗ₜ[ℚ] b)) := by
  let := (rationalCup.ring (TopCat.of X)).gradedRing
  let := (rationalCup.ring (TopCat.of Y)).gradedRing
  let := (rationalCup.ring (TopCat.of (X × Y))).gradedRing
  unfold box times pb
  dsimp only
  rw [rationalCup.pullback_homogeneous,rationalCup.pullback_homogeneous,
    DirectSum.of_mul_of,(rationalCup.ring _).product_eq,JointTopology.Products.crossCup]
  rfl

theorem cross_injective (h : JointTopology.ProductsSpec.FiniteDegrees ℚ (TopCat.of X) ∨
    JointTopology.ProductsSpec.FiniteDegrees ℚ (TopCat.of Y)) (p n : ℕ) :
    Function.Injective (cross ℚ (TopCat.of X) (TopCat.of Y) p n) := by
  let i : P202Specs.AlexanderWhitney.Diagonal (p+n) := ⟨(p,n),rfl⟩
  let F := fun j : P202Specs.AlexanderWhitney.Diagonal (p+n) =>
    Bidegree ℚ (TopCat.of X) (TopCat.of Y) j.val
  intro a b hab
  have eq : DirectSum.lof ℚ _ F i a = DirectSum.lof ℚ _ F i b := by
    apply ((JointTopology.Products.fieldCohomology ℚ _ _ h).1 (p+n)).injective
    rw [crossGrade,DirectSum.toModule_lof,DirectSum.toModule_lof]
    exact hab
  rw [DirectSum.lof_eq_of,DirectSum.lof_eq_of] at eq
  exact DirectSum.of_injective (β := F) i eq

theorem box_injective {u : Q Loop} (hu : Positive u)
    (h : JointTopology.ProductsSpec.FiniteDegrees ℚ (TopCat.of Loop) ∨
    JointTopology.ProductsSpec.FiniteDegrees ℚ (TopCat.of Y)) :
    Function.Injective (box rationalCup u (Y := Y)) := by
  obtain ⟨a,ha,rfl⟩ := positive_component hu
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ ha
  intro b c e
  ext n
  have eq := congrArg (part ℚ (TopCat.of (Loop × Y)) (1+n)) e
  rw [box_part,box_part] at eq
  change box rationalCup (DirectSum.of _ 1 a) (DirectSum.of _ n (b n)) =
    box rationalCup (DirectSum.of _ 1 a) (DirectSum.of _ n (c n)) at eq
  rw [box_of,box_of] at eq
  have he := cross_injective h 1 n (DirectSum.of_injective _ eq)
  let g := (TensorProduct.lid ℚ (H ℚ (TopCat.of Y) n)).toLinearMap.comp
    (TensorProduct.map f (LinearMap.id (R := ℚ) (M := H ℚ (TopCat.of Y) n)))
  simpa only [g,LinearMap.comp_apply,TensorProduct.map_tmul,LinearEquiv.coe_coe,
    TensorProduct.lid_tmul,hf,one_smul,LinearMap.id_apply] using congrArg g he

open JointGeometry.Spectra.Specs
open PeriodicTheory (B)
theorem smash_map_unique {Z : B} {f g : C(Loop × Z,suspension Z)}
    (hf : ∀ t z, f (arc t,z) = suspMk Z t z)
    (hg : ∀ t z, g (arc t,z) = suspMk Z t z) : f = g := by
  ext ⟨x,z⟩
  obtain ⟨t,rfl⟩ := arc_surj x
  exact (hf t z).trans (hg t z).symm

theorem desuspension_unique {u : Q Loop} (hu : Positive u)
    {Z : B} [CompactSpace Z] (h : Nonempty (CWStructure Z))
    {a b : Q Z} {y : Q (suspension Z)}
    (ha : Suspends rationalCup u Z a y) (hb : Suspends rationalCup u Z b y) : a = b := by
  obtain ⟨f,hf,_,e⟩ := ha
  obtain ⟨g,hg,_,d⟩ := hb
  cases smash_map_unique hf hg
  exact box_injective hu (.inr (finiteDegrees Z h)) (e.symm.trans d)

theorem suspends_add (ν : QRing) {u : Q Loop} {Z : B}
    {a b : Q Z} {y z : Q (suspension Z)}
    (ha : Suspends ν u Z a y) (hb : Suspends ν u Z b z) : Suspends ν u Z (a+b) (y+z) := by
  obtain ⟨f,hf,ht,e⟩ := ha
  obtain ⟨g,hg,_,d⟩ := hb
  cases smash_map_unique hf hg
  refine ⟨f,hf,ht,?_⟩
  let := (ν.ring (TopCat.of (Loop × Z))).gradedRing
  let := (ν.ring (TopCat.of Z)).gradedRing
  let := (ν.ring (TopCat.of (suspension Z))).gradedRing
  unfold pb at e d ⊢
  rw [map_add,e,d]
  unfold box times pb
  rw [map_add,mul_add]

end IndexGeometry.TOP05.Character
end

noncomputable section
namespace IndexGeometry.TOP05.Character
open CharacterSpec ChernSpec P202Specs.CupProduct JointTopology.ProjectiveFormula
open P202.Cellular JointGeometry.Spectra.Specs
open PeriodicTheory (B Valid)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem box_right (ν : QRing) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (u : Q Z) (a : Q Y) :
    pb ν ((ContinuousMap.id Z).prodMap f) (box ν u a) = box ν u (pb ν f a) := by
  rw [CharacterProducts.pullBox,box,CharacterProducts.composite]
  rfl

variable {X Y : B}
theorem suspends_natural (ν : QRing) {u : Q Loop} [CompactSpace X] [T2Space X]
    (f : BasedMap X Y) {a : Q Y} {y : Q (suspension Y)} (ha : Suspends ν u Y a y) :
    Suspends ν u X (pb ν f.hom a) (pb ν (suspMap f).hom y) := by
  obtain ⟨g,hg,_,e⟩ := ha
  obtain ⟨d,hd,ht,_⟩ := exists_smash X
  refine ⟨d,hd,ht,?_⟩
  rw [← box_right,← e,CharacterProducts.composite,CharacterProducts.composite]
  congr 1
  apply ContinuousMap.ext
  rintro ⟨t,x⟩
  obtain ⟨r,rfl⟩ := arc_surj t
  change suspMap f (d (arc r,x)) = g (arc r,f x)
  rw [hd,suspMap_mk,arc,hg]

theorem desuspension_range {u : Q Loop} (hu : Positive u) [CompactSpace X]
    (h : Nonempty (CWStructure X)) {a : Q X} {y : Q (suspension X)} {q : ℤ}
    (ha : Suspends rationalCup u X a y) (hy : Range rationalCup (suspension X) (q+1) y) :
    Range rationalCup X q a := by
  let ν := rationalCup
  let := (ν.ring (TopCat.of (Loop × X))).gradedRing
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of Unit)).gradedRing
  obtain ⟨f,hf,_,e⟩ := ha
  have inj := box_injective hu (.inr (finiteDegrees X h))
  have z : box ν u (0 : Q X) = 0 := by
    unfold box times pb
    rw [map_zero,mul_zero]
  constructor
  · let c : C(X,X) := .const X X.point
    have eq : f.comp ((ContinuousMap.id Loop).prodMap c) =
        (ContinuousMap.const Unit (suspension X).point).comp
          (ContinuousMap.const (Loop × X) ()) := by
      apply ContinuousMap.ext
      rintro ⟨t,x⟩
      obtain ⟨r,rfl⟩ := arc_surj t
      exact (hf r X.point).trans (suspMk_eq_point (.inr (.inr rfl)))
    have hc : pb rationalCup c a = 0 := by
      apply inj
      rw [← box_right,← e,CharacterProducts.composite,eq,← CharacterProducts.composite,hy.1,z]
      exact map_zero (ν.pullback _)
    have hh := congrArg (pb rationalCup (ContinuousMap.const Unit X.point)) hc
    rw [CharacterProducts.composite] at hh
    exact hh.trans (map_zero (ν.pullback _))
  · intro n hn
    have hn' : ¬ Valid (q+1) (1+n) := by unfold Valid at *; omega
    have hp : part ℚ (TopCat.of (suspension X)) (1+n) y = 0 := by
      change DirectSum.of _ (1+n) (y (1+n)) = _
      rw [hy.2 _ hn',map_zero]
    have eq : part ℚ (TopCat.of X) n a = 0 := by
      apply inj
      obtain ⟨v,_,rfl⟩ := positive_component hu
      rw [← box_part,← e,← part_pull,hp,z]
      exact map_zero (ν.pullback _)
    apply DirectSum.of_injective (β := H ℚ (TopCat.of X)) n
    rw [map_zero]
    exact eq

theorem desuspend_hom {u : Q Loop} (hu : Positive u) [CompactSpace X]
    (h : Nonempty (CWStructure X)) {A : Type*} [AddCommGroup A]
    (g : A →+ Q (suspension X)) (hg : ∀ a, ∃ x, Suspends rationalCup u X x (g a)) :
    ∃! d : A →+ Q X, ∀ a, Suspends rationalCup u X (d a) (g a) := by
  choose f hf using hg
  have add (a b : A) : f (a+b) = f a + f b := by
    apply desuspension_unique hu h (hf _)
    rw [map_add]
    exact suspends_add rationalCup (hf _) (hf _)
  have zero : f 0 = 0 := by
    have hz := add 0 0
    rw [zero_add] at hz
    exact (add_left_cancel (hz.symm.trans (add_zero _).symm))
  refine ⟨⟨⟨f,zero⟩,add⟩,hf,?_⟩
  intro d hd
  exact AddMonoidHom.ext fun a => desuspension_unique hu h (hd a) (hf a)

end IndexGeometry.TOP05.Character
end

noncomputable section
namespace IndexGeometry.TOP05.Character
open CharacterSpec ChernSpec P202Specs.CupProduct P202Specs.SingularChains
open P202.Cellular Top03Specs.AbsoluteProductAlgebra
open scoped TensorProduct
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem box_induction (h : JointTopology.ProductsSpec.FiniteDegrees ℚ (TopCat.of X) ∨
    JointTopology.ProductsSpec.FiniteDegrees ℚ (TopCat.of Y))
    (P : Q (X × Y) → Prop) (hz : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (hp : ∀ i j (a : H ℚ (TopCat.of X) i) (b : H ℚ (TopCat.of Y) j),
      P (box rationalCup (DirectSum.of _ i a) (DirectSum.of _ j b))) (z : Q (X × Y)) : P z := by
  induction z using DirectSum.induction_on with
  | zero => exact hz
  | add a b h k => exact ha a b h k
  | of n v =>
    obtain ⟨w,rfl⟩ := ((JointTopology.Products.fieldCohomology ℚ _ _ h).1 n).surjective v
    induction w using DirectSum.induction_on with
    | zero => simpa only [map_zero] using hz
    | add a b p q =>
      rw [map_add,map_add]
      exact ha _ _ p q
    | of k t =>
      rcases k with ⟨⟨i,j⟩,hk⟩
      change i+j = n at hk
      subst n
      let F := fun l : P202Specs.AlexanderWhitney.Diagonal (i+j) =>
        Bidegree ℚ (TopCat.of X) (TopCat.of Y) l.val
      let k : P202Specs.AlexanderWhitney.Diagonal (i+j) := ⟨(i,j),rfl⟩
      change H ℚ (TopCat.of X) i ⊗[ℚ] H ℚ (TopCat.of Y) j at t
      change P (DirectSum.of (H ℚ (TopCat.of (X × Y))) (i+j) (crossGrade ℚ (TopCat.of X) (TopCat.of Y) (i+j)
        (DirectSum.lof ℚ _ F k t)))
      rw [crossGrade,DirectSum.toModule_lof]
      change P (DirectSum.of _ (i+j) (cross ℚ (TopCat.of X) (TopCat.of Y) i j t))
      induction t using TensorProduct.inductionOn with
      | add a b p q =>
        rw [map_add,map_add]
        exact ha _ _ p q
      | tmul a b => exact (congrArg P (box_of i j a b)).mp (hp i j a b)

theorem loop_decomp {u : Q Loop} (hu : Positive u)
    (h : JointTopology.ProductsSpec.FiniteDegrees ℚ (TopCat.of X))
    (z : Q (Loop × X)) : ∃ b a : Q X, z = pb rationalCup ContinuousMap.snd b +
      box rationalCup u a := by
  let := (rationalCup.ring (TopCat.of X)).gradedRing
  let := (rationalCup.ring (TopCat.of Loop)).gradedRing
  let := (rationalCup.ring (TopCat.of (Loop × X))).gradedRing
  obtain ⟨v,hv,rfl⟩ := positive_component hu
  let u : Q Loop := DirectSum.of _ 1 v
  have zero : box rationalCup u (0 : Q X) = 0 := by
    unfold box times pb
    rw [map_zero,mul_zero]
  have one : (GradedMonoid.GOne.one : H ℚ (TopCat.of Loop) 0) ≠ 0 := by
    intro he
    have e : (1 : Q Loop) = 0 := by rw [DirectSum.one_def,he,map_zero]
    apply hv
    apply DirectSum.of_injective (β := H ℚ (TopCat.of Loop)) 1
    rw [map_zero,← one_mul (DirectSum.of _ 1 v),e,zero_mul]
  refine box_induction (.inr h) (fun z => ∃ b a : Q X, z =
    pb rationalCup ContinuousMap.snd b + box rationalCup u a) ?_ ?_ ?_ z
  · refine ⟨0,0,?_⟩
    rw [zero,add_zero]
    exact (map_zero (rationalCup.pullback _)).symm
  · rintro _ _ ⟨b,a,rfl⟩ ⟨d,c,rfl⟩
    refine ⟨b+d,a+c,?_⟩
    unfold box times pb
    simp only [map_add,mul_add]
    abel
  · intro i j x y
    match i with
    | 0 =>
      obtain ⟨r,rfl⟩ := exists_smul_eq_of_finrank_eq_one (loopRank 0 (by decide)) one x
      refine ⟨DirectSum.of _ j (r • y),0,?_⟩
      rw [zero,add_zero,box_of,TensorProduct.smul_tmul,← box_of,← DirectSum.one_def]
      unfold box times pb
      rw [map_one,one_mul]
    | 1 =>
      obtain ⟨r,rfl⟩ := exists_smul_eq_of_finrank_eq_one (loopRank 1 (by decide)) hv x
      refine ⟨0,DirectSum.of _ j (r • y),?_⟩
      unfold u
      rw [box_of,TensorProduct.smul_tmul,← box_of]
      unfold pb
      rw [map_zero,zero_add]
    | n+2 =>
      refine ⟨0,0,?_⟩
      have := loopAbove (n+2) (by omega)
      rw [zero,Subsingleton.elim x 0,map_zero]
      unfold box times pb
      rw [map_zero,map_zero,zero_mul,add_zero]

end IndexGeometry.TOP05.Character
end

noncomputable section
namespace IndexGeometry.TOP05.Character
open CharacterSpec ChernSpec P202Specs.CupProduct P202Specs.SingularChains
open P202.Cellular JointGeometry.Spectra.Specs
open PeriodicTheory (B)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem positive_at_point {u : Q Loop} (hu : Positive u) {Y : Type} [TopologicalSpace Y]
    (x : Loop) : pb rationalCup (ContinuousMap.const Y x) u = 0 := by
  obtain ⟨v,_,rfl⟩ := positive_component hu
  let := (rationalCup.ring (TopCat.of Unit)).gradedRing
  let := (rationalCup.ring (TopCat.of Y)).gradedRing
  have hz : Subsingleton (homology ℚ ℚ (TopCat.of Unit) 1) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (P202.SingularDegreeZero.totallyDisconnectedHomology ℚ ℚ (TopCat.of Unit) 1 one_ne_zero)
  have hs : Subsingleton (H ℚ (TopCat.of Unit) 1) :=
    (P202.UniversalCoefficients.evaluation_bijective ℚ
      (ordinaryComplex ℚ ℚ (TopCat.of Unit)) 1).injective.subsingleton
  have e : pb rationalCup (ContinuousMap.const Unit x) (DirectSum.of _ 1 v) = 0 := by
    unfold pb
    rw [rationalCup.pullback_homogeneous,Subsingleton.elim (hPullback _ _ _ _) 0,map_zero]
  change pb rationalCup ((ContinuousMap.const Unit x).comp (ContinuousMap.const Y ())) _ = _
  rw [← CharacterProducts.composite,e]
  exact map_zero (rationalCup.pullback _)

theorem desuspension_exists {u : Q Loop} (hu : Positive u) {X : B}
    [CompactSpace X] [T2Space X] (h : Nonempty (CWStructure X))
    {y : Q (suspension X)}
    (hy : pb rationalCup (ContinuousMap.const Unit (suspension X).point) y = 0) :
    ∃ x, Suspends rationalCup u X x y := by
  let := (rationalCup.ring (TopCat.of Unit)).gradedRing
  let := (rationalCup.ring (TopCat.of X)).gradedRing
  let := (rationalCup.ring (TopCat.of (Loop × X))).gradedRing
  obtain ⟨f,hf,ht,_⟩ := exists_smash X
  obtain ⟨b,a,he⟩ := loop_decomp hu (finiteDegrees X h) (pb rationalCup f y)
  refine ⟨a,f,hf,ht,?_⟩
  let i := (ContinuousMap.const X Loop.point).prodMk (ContinuousMap.id X)
  have eq : f.comp i = (ContinuousMap.const Unit (suspension X).point).comp
      (ContinuousMap.const X ()) := ContinuousMap.ext ht
  have e := congrArg (pb rationalCup i) he
  have had (a b : Q (Loop × X)) : pb rationalCup i (a+b) =
      pb rationalCup i a + pb rationalCup i b := map_add (rationalCup.pullback _) _ _
  rw [CharacterProducts.composite,eq,← CharacterProducts.composite,hy,had,
    CharacterProducts.composite,CharacterProducts.pullBox,
    show ContinuousMap.snd.comp i = ContinuousMap.id X from rfl,
    show ContinuousMap.fst.comp i = ContinuousMap.const X Loop.point from rfl,
    CharacterProducts.ident,CharacterProducts.ident,positive_at_point hu] at e
  have hz : b = 0 := by
    unfold times at e
    rw [zero_mul,add_zero] at e
    exact e.symm.trans (map_zero (rationalCup.pullback _))
  rw [he,hz]
  have hh : pb rationalCup (ContinuousMap.snd : C(Loop × X,X)) 0 = 0 :=
    map_zero (rationalCup.pullback _)
  rw [hh,zero_add]

end IndexGeometry.TOP05.Character
end

noncomputable section
namespace IndexGeometry.TOP05.Character
open JointGeometry.Spectra.Specs P202.Cellular
open CharacterSpec ChernSpec PeriodicTheory
open PeriodicSpec (FiniteBased)
open Products (Binary TensorRing space)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The circle factor itself supplies the finiteness hypothesis in Künneth.
This allows cancellation even when the other factor is a product of spaces. -/
theorem cancel_loop {u : Q Loop} (hu : Positive u) : CharacterProducts.Cancel rationalCup u := by
  obtain ⟨f⟩ := CharacterOrientation.loopSphere
  let := f.symm.t2Space
  let : CompactSpace Loop := CharacterOrientation.arc_surj.compactSpace CharacterOrientation.arc_cont
  obtain ⟨C,_,_⟩ := JointTopology.Homotopy.C4_7.sphereCells (r := 0) f
  intro Y _
  exact box_injective hu (.inl (finiteDegrees Loop ⟨C⟩))

/-- The two smallest suspension indices determine the character.
At index one use the unique desuspension of the reduced degree-zero class. -/
structure ChartValues (μ : ZRing) (u : Q Loop) (c : Chart) (ch : Family) : Prop where
  even : ∀ q X h k (v : Valid q 0) z,
    ch q X h k (c X h q 0 v z) = reducedZero μ rationalCup X h k z
  odd : ∀ q X h k (v : Valid q 1) z,
    Suspends rationalCup u X (ch q X h k (c X h q 1 v z))
      (reducedZero μ rationalCup (suspension X) (niceSusp X h) (GradedComparison.fs k) z)

theorem chart_values (μ : ZRing) {u : Q Loop} (hu : Positive u) (c : Chart) :
    ∃ ch, ChartValues μ u c ch := by
  classical
  have des (X : B) (h : Nice X) (k : FiniteBased X) :
      ∃ d : G 1 X →+ Q X, ∀ z, Suspends rationalCup u X (d z)
        (reducedZero μ rationalCup (suspension X) (niceSusp X h) (GradedComparison.fs k) z) := by
    let := h.1
    let := h.2
    let l := k.2.map Subtype.val
    exact (desuspend_hom hu l
      (reducedZero μ rationalCup (suspension X) (niceSusp X h) (GradedComparison.fs k))
      (fun z => desuspension_exists hu l (reducedZero_range μ rationalCup
        (suspension X) (niceSusp X h) (GradedComparison.fs k) z).1)).exists
  choose d hd using des
  let ch : Family := fun q X h k =>
    if v : Valid q 0 then
      (reducedZero μ rationalCup X h k).comp (c X h q 0 v).symm.toAddMonoidHom
    else
      (d X h k).comp (c X h q 1 (by unfold Valid at *; omega)).symm.toAddMonoidHom
  refine ⟨ch,?_,?_⟩
  · intro q X h k v z
    dsimp only [ch]
    rw [dite_eq_left v]
    exact congrArg (reducedZero μ rationalCup X h k) (AddEquiv.symm_apply_apply _ z)
  · intro q X h k v z
    have w : ¬ Valid q 0 := by unfold Valid at *; omega
    dsimp only [ch]
    rw [dite_eq_right w]
    change Suspends _ _ X (d X h k ((c X h q 1 v).symm (c X h q 1 v z))) _
    rw [AddEquiv.symm_apply_apply]
    exact hd X h k z

section
variable {μ : ZRing} {u : Q Loop} {ch : Family} {t : Binary.{0}}
  {b : Raise} {c : Chart} {p : Pulls} {s : Shift}

lemma even_range (μ : ZRing) {q : ℤ} (v : Valid q 0) (X : B) (h : Nice X)
    (k : FiniteBased X) (z : G 0 X) :
    Range rationalCup X q (reducedZero μ rationalCup X h k z) := by
  have a := reducedZero_range μ rationalCup X h k z
  exact ⟨a.1,fun n hn => a.2 n (by unfold Valid at *; omega)⟩

lemma ChartValues.range (hv : ChartValues μ u c ch) (hu : Positive u)
    (q : ℤ) (X : B) (h : Nice X) (k : FiniteBased X) (z : H q X) :
    Range rationalCup X q (ch q X h k z) := by
  by_cases v : Valid q 0
  · obtain ⟨x,rfl⟩ := (c X h q 0 v).surjective z
    rw [hv.even]
    exact even_range μ v X h k x
  have w : Valid q 1 := by unfold Valid at *; omega
  obtain ⟨x,rfl⟩ := (c X h q 1 w).surjective z
  let := h.1
  exact desuspension_range hu (k.2.map Subtype.val) (hv.odd q X h k w x)
    (even_range μ (by unfold Valid at *; omega) _ _ _ _)

lemma ChartValues.natural (hv : ChartValues μ u c ch) (hu : Positive u)
    (ex : Extension t b c p s) (q : ℤ) {X Y : B}
    (h : Nice X) (k : Nice Y) (l : FiniteBased X) (m : FiniteBased Y)
    (f : BasedMap X Y) (z : H q Y) :
    ch q X h l (p q h k f z) = pb rationalCup f.hom (ch q Y k m z) := by
  by_cases v : Valid q 0
  · obtain ⟨x,rfl⟩ := (c Y k q 0 v).surjective z
    obtain ⟨r,hr,e⟩ := ex.pull q h k f 0 v
    rw [e,hv.even,hv.even]
    exact reducedZero_natural μ rationalCup h k l m f r hr x
  have w : Valid q 1 := by unfold Valid at *; omega
  obtain ⟨x,rfl⟩ := (c Y k q 1 w).surjective z
  obtain ⟨r,hr,e⟩ := ex.pull q h k f 1 w
  rw [e]
  let := h.1
  let := h.2
  apply desuspension_unique hu (l.2.map Subtype.val) (hv.odd q X h l w (r x))
  erw [reducedZero_natural μ rationalCup (niceSusp X h) (niceSusp Y k)
    (GradedComparison.fs l) (GradedComparison.fs m) (suspMap f) r hr x]
  exact suspends_natural rationalCup f (hv.odd q Y k m w x)

/-- The transition law preserves chart values under Bott multiplication.
Induction by two thus reduces the period formula to the two defining indices. -/
lemma ChartValues.period (hv : ChartValues μ u c ch) (hu : Positive u)
    (ex : Extension t b c p s) (q : ℤ) (X : B) (h : Nice X) (k : FiniteBased X)
    (n : ℕ) (v : Valid q n) (w : Valid (q-2) n) (z : G n X) :
    ch (q-2) X h k (c X h (q-2) n w z) = ch q X h k (c X h q n v z) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [hv.even,hv.even]
  | one =>
    let := h.1
    exact desuspension_unique hu (k.2.map Subtype.val)
      (hv.odd (q-2) X h k w z) (hv.odd q X h k v z)
  | more n ih _ =>
    have v' : Valid q n := by unfold Valid at *; omega
    have w' : Valid (q-2) n := by unfold Valid at *; omega
    obtain ⟨y,rfl⟩ := (b X h n).surjective z
    rw [ex.transition X h _ n w' w, ex.transition X h _ n v' v]
    exact ih v' w' y
end

/-- A discrete based space is a CW space with one vertex at each point. -/
theorem discrete_cells (X : B) [DiscreteTopology X] :
    Nonempty (Spaces.basedCells X) := by
  classical
  let C : CellStructure X := {
    Cell := fun n => X × PLift (n = 0)
    characteristic := fun _ p => ContinuousMap.const _ p.1 }
  let v (x : X) : Cell X 0 := (x,⟨rfl⟩)
  have hv (x : X) : x ∈ openCell X 0 (v x) := ⟨⟨0,by simp⟩,rfl⟩
  refine ⟨⟨P202.Topology.cwStructureOfWeak (X := X) ?_ ?_ ?_ ?_ ?_ ?_,v X.point,hv _⟩⟩
  · rintro _ ⟨_,⟨rfl⟩⟩
    exact Topology.IsEmbedding.of_subsingleton _
  · rintro ⟨_,x,⟨rfl⟩⟩ _ ⟨_,y,⟨rfl⟩⟩ _ ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,rfl⟩ ⟨_,he⟩
    change y = x at he
    subst y
    exact ne rfl
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.mpr ⟨0,v x,hv x⟩
  · rintro _ ⟨_,⟨rfl⟩⟩ z _
    have hz := z.property
    rw [Metric.mem_sphere,Subsingleton.elim z.val 0,dist_self] at hz
    exact (zero_ne_one hz).elim
  · rintro _ ⟨x,⟨rfl⟩⟩
    refine ⟨{⟨0,v x⟩},?_⟩
    rintro _ ⟨_,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨⟨0,v x⟩,by simp,hv x⟩
  · exact fun A => ⟨fun h n c => h.preimage (characteristic _ n c).continuous,
      fun _ => isClosed_discrete A⟩

lemma point_finite : FiniteBased (space (Products.absolute Unit)) := by
  have eq : space (Products.absolute Unit) = S0 := by
    change BundleKSpec.pairSpace (∅ : Set Unit) isClosed_empty = _
    simp [BundleKSpec.pairSpace,S0,RelativeSequence.pointed]
  rw [eq]
  let : DiscreteTopology S0 := inferInstanceAs (DiscreteTopology (Unit ⊕ PUnit))
  exact ⟨niceZero.1,discrete_cells S0⟩

lemma ChartValues.coefficient {μ : ZRing} {u : Q Loop} {c : Chart} {ch : Family}
    (hv : ChartValues μ u c ch) {X : B} (h : Nice X) (k : FiniteBased X)
    (f : C(Unit,X)) (z : G 0 X) (hz : BundleKSpec.rankAt ℂ (f ()) z.val = 1) :
    letI := (rationalCup.ring (TopCat.of Unit)).gradedRing
    pb rationalCup f (ch (-2) X h k (c X h (-2) 0 (by unfold Valid; decide) z)) = 1 := by
  let := (rationalCup.ring (TopCat.of Unit)).gradedRing
  let := h.1
  let := h.2
  have ef : f = ContinuousMap.const Unit (f ()) := ContinuousMap.ext fun _ => rfl
  rw [hv.even,ef]
  change pb rationalCup _ (absolute μ rationalCup X (k.2.map Subtype.val) z.val) = _
  rw [absolute_at,hz,Int.cast_one]

/-- In odd degree the defining formula already gives the suspension identity.
In even degree first raise the representative by the positive Bott class,
then use the ordered square formula to cancel the outer suspension factor. -/
theorem stable_character {u : Q Loop} (hu : Positive u)
    {t : Binary.{0}} {b : Raise} {c : Chart} {p : Pulls} {s : Shift}
    (ht : TensorRing t) (ex : Extension t b c p s) :
    ∃ μ ch, Stable rationalCup (absolute μ rationalCup) u c p s ch := by
  obtain ⟨μ,double⟩ := CharacterBott.double_suspension u hu
  obtain ⟨ch,hv⟩ := chart_values μ hu c
  refine ⟨μ,ch,hu,hv.range hu,?_,hv.natural hu ex,hv.period hu ex,?_,?_⟩
  · intro X h k l z
    have e : c X h 0 0 (by unfold Valid; decide) = AddEquiv.refl _ := ex.norm X h 0 _
    have a := hv.even 0 X h k (by unfold Valid; decide) z
    rw [e] at a
    exact a
  · intro q X h k z
    let l := ex.susp X h
    let m := GradedComparison.fs k
    refine ⟨l,m,?_,fun _ i j f => hv.natural hu ex (q+1) i l j m f _⟩
    by_cases v : Valid q 1
    · have w : Valid (q+1) 0 := by unfold Valid at *; omega
      obtain ⟨x,rfl⟩ := (c X h q 1 v).surjective z
      rw [ex.shift q X h l 0 v w,hv.even]
      exact hv.odd q X h k v x
    have v₀ : Valid q 0 := by unfold Valid at *; omega
    have w : Valid (q+1) 1 := by unfold Valid at *; omega
    obtain ⟨x,rfl⟩ := (c X h q 0 v₀).surjective z
    rw [hv.even,← ex.transition X h q 0 v₀ (plusTwo v₀),
      ex.shift q X h l 1 (plusTwo v₀) w]
    obtain ⟨g,hg,hg₀,eg⟩ := hv.odd (q+1) (suspension X) l m w (b X h 0 x)
    let := h.1
    let := h.2
    let := (ex.susp _ l).1
    let := (ex.susp _ l).2
    obtain ⟨f,hf,hf₀,_⟩ := exists_smash X
    refine ⟨f,hf,hf₀,?_⟩
    apply cancel_loop hu (Loop × X)
    dsimp only
    rw [← box_right,← eg,CharacterProducts.composite]
    exact double t (absolute μ rationalCup) ht (absolute_laws μ rationalCup t ht)
      X k (b X h 0) (ex.bott X) x (k.2.map Subtype.val)
      ((GradedComparison.fs m).2.map Subtype.val) f g hf hf₀ hg hg₀
  · exact ⟨nicePair _,point_finite,fun z hz =>
      hv.coefficient (nicePair _) point_finite (GluingSpec.collapse _ _) z hz⟩

/-- The natural graded Chern character with the positive dual Hopf normalization,
on the same periodic extension and products as the finite-pair theory. -/
theorem character : CharacterSpec.result := by
  obtain ⟨fin,t,b,c,p,s,ht,ex,pairs,spheres,real,per,h,e,r,m,d,w,laws,gr,maps,coeff,stage,
    out,inside⟩ := CharacterStages.stages
  obtain ⟨u,hu⟩ := oriented (Top03Specs.AbsoluteProductAlgebra.cupRing ℤ) rationalCup
  obtain ⟨μ,ch,st⟩ := stable_character hu ht ex
  have ab := absolute_laws μ rationalCup t ht
  exact ⟨μ,rationalCup,t,b,c,p,s,absolute μ rationalCup,u,ch,ht,ex,pairs,spheres,real,per,
    ab,st,h,e,r,m,d,w,laws,gr,maps,coeff,
    CharacterProducts.multiplicative t b c p s h e r m d w ex maps stage fin out inside
      μ rationalCup _ u ch ab st (cancel_loop hu),out,inside⟩

end IndexGeometry.TOP05.Character
end
