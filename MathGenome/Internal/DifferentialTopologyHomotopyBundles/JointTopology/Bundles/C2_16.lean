import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.OrderedEulerSquare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.OrderedPontryaginTop
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_15
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.OrderedEulerSquare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.OrderedPontryaginTop
/-!
# Pontryagin classes and the integral top square (TOP06, 2.16)

The two positive-rank comparisons use a common coefficient map on the
ordered sum. Their hypotheses, and the pending comparison laws of 2.15,
are explicit arguments of the helpers that use them.
-/

noncomputable section
open P202Specs.CupProduct
namespace JointTopology.Characteristic
open Bundles.Operations
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
universe w

noncomputable def pontryagin_conditional : pontryaginType.{w} := @pontryaginValue.{w}

theorem pontryaginZero_conditional : pontryaginZeroType.{w} := by
  intro μ B _ E A
  unfold pontryaginValue
  rw [pow_zero, one_smul]
  unfold chern classes
  rw [dite_eq_left rfl]

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  {V : VBundle ℝ X} (A D : Complexification V)

/-- The identification preserving both real coordinates is complex linear. -/
def Complexification.linearIso : A.W.Iso D.W where
  equiv x := {
    toAddEquiv := ((A.parts.equiv x).trans (D.parts.equiv x).symm).toAddEquiv
    map_smul' := by
      intro c v
      apply (D.parts.equiv x).injective
      change D.parts.equiv x ((D.parts.equiv x).symm (A.parts.equiv x (c • v))) =
        D.parts.equiv x (c • (show D.W.E x from (D.parts.equiv x).symm (A.parts.equiv x v)))
      rw [LinearEquiv.apply_symm_apply,A.action,D.action,LinearEquiv.apply_symm_apply] }
  continuous := D.parts.continuous_inv.comp A.parts.continuous
  continuous_inv := A.parts.continuous_inv.comp D.parts.continuous

lemma Complexification.conj_star (x : X) (c : ℂ) (v : A.W.E x) :
    A.conj.equiv x (c • v) = (fun u : A.W.E x => star c • u) (A.conj.equiv x v) := by
  apply (A.parts.equiv x).injective
  rw [A.coords,A.action,A.action,A.coords]
  simp [sub_eq_add_neg, add_comm]

theorem pontryaginOdd_conditional (hc : comparisonConjugateType.{w}) :
    pontryaginOddType.{w} := by
  intro μ B _ E T i
  have h := hc μ T.W T.W ⟨T.conj,T.conj_star⟩ (2*i+1)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_zsmul] at h
  rw [show (2 : ℤ) = 1+1 by decide, add_zsmul, one_zsmul]
  exact eq_neg_iff_add_eq_zero.mp h

open ProjectiveFormula

/-- The coefficient indexed by exponent `rank - i` contributes in degree
`d * i`. This includes the unit and the zero terms above the rank. -/
lemma total_component {K R : Type} [RCLike K] [CommRing R] {d : ℕ}
    (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K)
    (E : VBundle K X) (hd : 0 < d) (i : ℕ) :
    total μ std E (d*i) = classes μ std E i := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  have unit : (1 : HStar R (TopCat.of X)) =
      DirectSum.of _ 0 (GradedMonoid.GOne.one : H R (TopCat.of X) 0) := rfl
  unfold total classes
  rw [unit, DFinsupp.add_apply, DFinsupp.finsetSum_apply]
  by_cases hi : i = 0
  · subst i
    rw [dite_eq_left rfl,DirectSum.of_apply,dite_eq_left (show 0 = d*0 by simp), Finset.sum_eq_zero,add_zero]
    intro j _
    exact DirectSum.of_eq_of_ne _ _ _ (by
      have := Nat.mul_pos hd (show 0 < E.rank - j.val by omega)
      simp only [Nat.mul_zero]; omega)
  rw [dite_eq_right hi, DirectSum.of_eq_of_ne _ _ _ (Nat.mul_pos hd (by omega)).ne', zero_add]
  by_cases h : i ≤ E.rank
  · rw [dite_eq_left h]
    let j : Fin E.rank := ⟨E.rank-i,by omega⟩
    rw [Finset.sum_eq_single j]
    · unfold liftCoeff
      rw [DirectSum.of_apply,dite_eq_left (show d * (E.rank-j.val) = d*i by
        simp [j,Nat.sub_sub_self h])]
    · intro k _ hk
      apply DirectSum.of_eq_of_ne
      intro he
      apply hk
      apply Fin.ext
      have := Nat.eq_of_mul_eq_mul_left hd he
      dsimp [j]
      omega
    · simp
  rw [dite_eq_right h]
  apply Finset.sum_eq_zero
  intro j _
  apply DirectSum.of_eq_of_ne
  intro he
  have := Nat.eq_of_mul_eq_mul_left hd he
  omega

/-! An isomorphism of bundles identifies the projective relations.
We use this both to compare complexifications and to compute the
Stiefel–Whitney classes of their underlying real bundles. -/
namespace ProjectiveIso
open Bundles.Frames Bundle CategoryTheory
variable {K : Type} [RCLike K] {V W : VBundle K X} (e : V.Iso W)

def image (p : Projective V) : Projective W :=
  ⟨p.base,mapLine (e.equiv p.base) p.line⟩

private lemma act {n m : ℕ} (r : n = m) {Y : Type w} [TopologicalSpace Y]
    (g : Y → Std K n ≃ₗ[K] Std K m)
    (h : ∀ v, Continuous fun y => g y v) (L : Y → Line K (Std K n)) (hl : Continuous L) :
    Continuous fun y => mapLine (g y) (L y) := by
  subst m
  exact (actions K n).1.1.comp ((gl_cont h).prodMk hl)

lemma image_cont (r : V.rank = W.rank) : Continuous (image e) := by
  apply chart_in W Projective.base (lineCoordinates W)
  · exact chartBase V Projective.base (lineCoordinates V)
  intro d hd
  let Y := {p : Projective V // p.base ∈ d.baseSet}
  let q : Y → X := fun p => p.val.base
  have cq : Continuous q := (chartBase V Projective.base (lineCoordinates V)).comp continuous_subtype_val
  let U (x : X) := q ⁻¹' (tr V x).baseSet
  have op (x) : IsOpen (U x) := (tr V x).open_baseSet.preimage cq
  apply continuous_iff_continuousAt.mpr
  intro p
  let x := q p
  have mem : p ∈ U x := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ContinuousOn.continuousAt (s := U x) _ ((op _).mem_nhds mem)
  rw [continuousOn_iff_continuous_domRestrict]
  let a := tr V x
  let u (z : U x) := coordinates V a (q z.val) z.property
  let t (z : U x) := coordinates W d (q z.val) z.val.property
  let g (z : U x) := (u z).symm.trans ((e.equiv (q z.val)).trans (t z))
  have hg (v) : Continuous fun z => g z v :=
    to_std W d (fun z : U x => z.val.property)
      (e.continuous.comp (from_std V a (cq.comp continuous_subtype_val)
        (fun z : U x => z.property) (continuous_const (y := v))))
  have hl := (chart_out V Projective.base (lineCoordinates V) a).snd.comp
    (show Continuous (fun z : U x => (⟨z.val.val,z.property⟩ :
        {p : Projective V // p.base ∈ a.baseSet})) from
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  refine (act r g hg _ hl).congr ?_
  intro z
  change mapLine (g z) (mapLine (u z) z.val.val.line) =
    mapLine (t z) (mapLine (e.equiv (q z.val)) z.val.val.line)
  rw [line_comp,line_comp]
  congr 1
  ext v
  simp [g]

def projMap (r : V.rank = W.rank) : C(Projective V,Projective W) :=
  ⟨image e,image_cont e r⟩

def lineMap (r : V.rank = W.rank) (p : Projective V) :
    p.line.val ≃ₗ[K] (projMap e r p).line.val :=
  (e.equiv p.base).submoduleMap p.line.val

lemma line_pull (r : V.rank = W.rank) (s : Set (Projective W))
    (v : ∀ p : Projective W, p.line.val)
    (h : ContinuousOn (fun p => (⟨p,v p⟩ : Tautological W)) s) :
    ContinuousOn (fun p => (⟨p,(lineMap e r p).symm (v (projMap e r p))⟩ : Tautological V))
      (projMap e r ⁻¹' s) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_induced_rng.mpr
  refine continuous_subtype_val.prodMk ?_
  have hv := h.comp_continuous ((projMap e r).continuous.comp continuous_subtype_val)
    (fun p : projMap e r ⁻¹' s => p.property)
  have hu : Continuous (fun p : Tautological W =>
      (⟨p.base.base,p.vector.val⟩ : W.Total)) :=
    (show Continuous (fun p : Tautological W =>
      (p.base,(⟨p.base.base,p.vector.val⟩ : W.Total))) from continuous_induced_dom).snd
  exact e.continuous_inv.comp (hu.comp hv)

variable {R : Type} [CommRing R] {d : ℕ}

def reindex (r : V.rank = W.rank) (a : Coeff W R d) : Coeff V R d :=
  fun j => (show d*(W.rank - (Fin.cast r j).val) = d*(V.rank-j.val) by simp [r]) ▸
    a (Fin.cast r j)

lemma reindex_lift (r : V.rank = W.rank) (a : Coeff W R d) (j : Fin V.rank) :
    liftCoeff V (reindex r a) j = liftCoeff W a (Fin.cast r j) := by
  have aux (n m : ℕ) (h : n = m) (x : H R (TopCat.of X) n) :
      DirectSum.of (H R (TopCat.of X)) m (h ▸ x) = DirectSum.of _ n x := by
    subst m; rfl
  exact aux _ _ _ _

lemma equation (r : V.rank = W.rank) (μ : NaturalCohomologyRing.{0,w} R)
    (pr : P W ⟶ TopCat.of X) (v : H R (P W) d) (a : Coeff W R d)
    (ha : Equation W pr μ v a) :
    let F := TopCat.ofHom (projMap e r)
    Equation V (F ≫ pr) μ (hPullback R F d v) (reindex r a) := by
  let F := TopCat.ofHom (projMap e r)
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P V)).gradedRing
  letI := (μ.ring (P V)).algebra
  letI := (μ.ring (P W)).gradedRing
  letI := (μ.ring (P W)).algebra
  have comm (n : ℕ) (c : H R (TopCat.of X) n) :
      hPullback R F n (hPullback R pr n c) = hPullback R (F ≫ pr) n c := by
    simp only [hPullback,op_comp,Functor.map_comp]
    rfl
  have h := congrArg (μ.pullback F) ha
  change Equation V (F ≫ pr) μ (hPullback R F d v) (reindex r a)
  unfold Equation at h ⊢
  simp only [expand] at h ⊢
  rw [← Equiv.sum_comp (finCongr r)] at h
  simp only [reindex_lift]
  simp only [liftCoeff,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_add,map_pow,map_sum,map_mul,map_zero,μ.pullback_homogeneous,comm] at h ⊢
  rw [show ∀ x : HStar R (P V), x ^ V.rank = x ^ W.rank from fun x => congrArg (x ^ ·) r]
  exact h

variable {std : DiskSpec.E d → K}

lemma euler_pull (r : V.rank = W.rank) (hs : ScalarSign R std) {v : H R (P W) d}
    (hv : Euler W std v) (h : Nonempty (DualData V R std)) :
    Euler V std (hPullback R (TopCat.ofHom (projMap e r)) d v) := by
  obtain ⟨D⟩ := hv.1
  refine ⟨h,fun C => ?_⟩
  exact image_transport W V D C (projMap e r) (lineMap e r)
    hs (line_pull e r) (hv.2 D)

include e in
lemma classes_eq (r : V.rank = W.rank) (μ : NaturalCohomologyRing.{0,w} R)
    (hd : 0 < d) (hs : ScalarSign R std) (hV : Laws μ std V) (hW : Laws μ std W) (n : ℕ) :
    classes μ std V n = classes μ std W n := by
  obtain ⟨pr,hpr,v,hv,ha⟩ := hW.1
  obtain ⟨_,_,_,hu,_⟩ := hV.1
  have eq := hV.2.1 (reindex r (coeff μ std W))
    ⟨_,fun p => hpr (projMap e r p),_,euler_pull e r hs hv hu.1,equation e r μ pr v _ ha⟩
  have t : total μ std V = total μ std W := by
    unfold total
    rw [← eq,← Equiv.sum_comp (finCongr r) (liftCoeff W (coeff μ std W))]
    simp only [reindex_lift]
    rfl
  rw [← total_component _ _ _ hd, ← total_component _ _ _ hd,t]

end ProjectiveIso

lemma pontryaginIndependent (μ : NaturalCohomologyRing.{0,w} ℤ) (i : ℕ) :
    pontryaginValue μ A i = pontryaginValue μ D i := by
  have h : chern μ A.W (2*i) = chern μ D.W (2*i) :=
    ProjectiveIso.classes_eq (A.linearIso D) (A.rank.trans D.rank.symm) μ
      (by decide : 0 < 2) complex_scalarSign (Characteristic.complex μ A.W)
      (Characteristic.complex μ D.W) (2*i)
  unfold pontryaginValue
  rw [h]

def Complexification.pull (f : C(Y,X)) : Complexification (V.pullback f) where
  W := A.W.pullback f
  rank := A.rank
  parts := {
    equiv := fun y => A.parts.equiv (f y)
    continuous := by
      have h : Continuous (fun p : ((V.sum V).pullback f).Total =>
          (⟨p.1,p.2⟩ : ((V.pullback f).sum (V.pullback f)).Total)) :=
        viaCharts _ _ _ (fun _ => rfl) id continuous_id (by intros; rfl)
      exact h.comp (into (V.sum V) f (t := fun p : (A.W.pullback f).Total =>
        ⟨p.1,A.parts.equiv (f p.1) p.2⟩) (base_cont A.W f)
          (A.parts.continuous.comp (lift_cont A.W f)))
    continuous_inv := by
      have h : Continuous (fun p : ((V.pullback f).sum (V.pullback f)).Total =>
          (⟨p.1,p.2⟩ : ((V.sum V).pullback f).Total)) :=
        viaCharts _ _ _ (fun _ => rfl) id continuous_id (by intros; rfl)
      exact (into A.W f (t := fun p : ((V.sum V).pullback f).Total =>
        ⟨p.1,(A.parts.equiv (f p.1)).symm p.2⟩) (base_cont (V.sum V) f)
          (A.parts.continuous_inv.comp (lift_cont (V.sum V) f))).comp h }
  action y := A.action (f y)
  conj := {
    equiv := fun y => A.conj.equiv (f y)
    continuous := into A.W f (t := fun p : (A.W.pullback f).Total =>
        ⟨p.1,A.conj.equiv (f p.1) p.2⟩) (base_cont A.W f)
        (A.conj.continuous.comp (lift_cont A.W f))
    continuous_inv := into A.W f (t := fun p : (A.W.pullback f).Total =>
        ⟨p.1,(A.conj.equiv (f p.1)).symm p.2⟩) (base_cont A.W f)
        (A.conj.continuous_inv.comp (lift_cont A.W f)) }
  coords y := A.coords (f y)

theorem pontryaginNatural_conditional : pontryaginNaturalType.{w} := by
  intro μ B Y _ _ E T U i
  refine ⟨pontryaginIndependent T U μ i, ?_⟩
  intro f S
  rw [pontryaginIndependent S (T.pull f) μ i]
  have h : chern μ (T.pull f).W (2*i) =
      hPullback ℤ (TopCat.ofHom f) _ (chern μ T.W (2*i)) :=
    (JointTopology.Characteristic.complex μ T.W).2.2.2.2.2 f (2*i)
  unfold pontryaginValue
  rw [h, map_zsmul]
  congr 1
  have transport (n m : ℕ) (e : n = m) (a : H ℤ (TopCat.of B) n) :
      (e ▸ hPullback ℤ (TopCat.ofHom f) n a : H ℤ (TopCat.of Y) m) =
        hPullback ℤ (TopCat.ofHom f) m (e ▸ a) := by subst m; rfl
  exact transport _ _ (by omega) _

lemma pontryaginModTwo (he : comparisonEvenType.{w})
    (μ : NaturalCohomologyRing.{0,w} ℤ) (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
    (i : ℕ) (f) (hf : Rep (pontryaginValue μ A i) f) :
    Rep (n := 4*i) ((show 1*(2*(2*i)) = 4*i by omega) ▸
      sw ν A.W.underlyingReal (2*(2*i))) (fun s => (f s : ZMod 2)) := by
  have aux (n m : ℕ) (h : n = m) (a : H ℤ (TopCat.of X) n)
      (b : H (ZMod 2) (TopCat.of X) n)
      (hab : ∀ g, Rep a g → Rep b (fun s => (g s : ZMod 2)))
      (g) (hg : Rep (n := m) ((-1 : ℤ)^i • (h ▸ a : H ℤ (TopCat.of X) m)) g) :
      Rep (n := m) (h ▸ b) (fun s => (g s : ZMod 2)) := by
    subst m
    obtain ⟨z,hz,hg⟩ := hg
    have sq : (-1 : ℤ)^i * (-1 : ℤ)^i = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have rep : Rep a (fun s => (-1 : ℤ)^i * g s) := by
      refine ⟨(-1 : ℤ)^i • z,?_,?_⟩
      · rw [map_zsmul,hz,← mul_smul,sq,one_smul]
      intro s
      unfold cocycleValue
      rw [map_zsmul, map_zsmul, LinearMap.smul_apply]
      change (-1 : ℤ)^i • cocycleValue ℤ (TopCat.of X) n z (Finsupp.single s 1) = _
      rw [hg, zsmul_eq_mul, Int.cast_id]
    have r := hab _ rep
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul] using r
  have transCast (n m l : ℕ) (h : n = m) (k : m = l)
      (b : H (ZMod 2) (TopCat.of X) n) :
      (h.trans k ▸ b : H (ZMod 2) (TopCat.of X) l) =
        (k ▸ (h ▸ b : H (ZMod 2) (TopCat.of X) m)) := by subst m l; rfl
  rw [transCast _ _ _ (Nat.one_mul _) (by omega)]
  exact aux _ _ (by omega) _ _ (he μ ν A.W (2*i)) f hf

section ModTwo
local notation "F₂" => ZMod 2
variable (ν : NaturalCohomologyRing.{0,w} F₂) (B : TopCat.{w})

lemma square_add_mod_two :
    letI := (ν.ring B).gradedRing
    ∀ x y : HStar F₂ B, (x+y)*(x+y) = x*x + y*y := by
  letI := (ν.ring B).gradedRing
  have twice {n} (a : H F₂ B n) : a + a = 0 := by
    rw [← two_smul F₂, show (2 : F₂) = 0 by decide, zero_smul]
  have neg {n} (a : H F₂ B n) : -a = a := (neg_eq_iff_add_eq_zero.mpr (twice a))
  have sign {n} (a : H F₂ B n) (k : ℕ) : (-1 : ℤ)^k • a = a := by
    induction k with
    | zero => rw [pow_zero, one_zsmul]
    | succ k ih => rw [pow_succ,mul_smul,neg_one_zsmul,neg,ih]
  have commute (x y : HStar F₂ B) : x*y = y*x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x z hx hz => rw [add_mul,mul_add,hx,hz]
    | of i a =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add y z hy hz => rw [add_mul,mul_add,hy,hz]
      | of j b =>
        rw [DirectSum.of_mul_of,DirectSum.of_mul_of,
            (ν.ring B).product_eq,(ν.ring B).product_eq]
        apply DirectSum.of_eq_of_gradedMonoid_eq
        exact ((ν.ring B).graded_commutative i j a b).trans
          (congrArg (GradedMonoid.mk _) (sign _ _))
  intro x y
  have h (z : HStar F₂ B) : z+z = 0 := by
    ext n
    exact twice (z n)
  rw [add_mul,mul_add,mul_add,commute y x,add_assoc,← add_assoc (x*y),h,zero_add]

/-- In characteristic two the degree-`2n` component of a square
comes entirely from the component of degree `n`. -/
lemma square_component (n : ℕ) :
    letI := (ν.ring B).gradedRing
    ∀ x : HStar F₂ B, (x*x) (n+n) = (ν.ring B).product n n (x n) (x n) := by
  letI := (ν.ring B).gradedRing
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    rw [DirectSum.of_mul_of]
    by_cases e : n = i
    · subst i
      rw [DirectSum.of_eq_same,DirectSum.of_eq_same,(ν.ring B).product_eq]
    rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ e, map_zero]
  | add x y hx hy =>
    have aux (a : H F₂ B n) :
        (DirectSum.of (H F₂ B) n a * DirectSum.of (H F₂ B) n a) (n+n) =
          (ν.ring B).product n n a a := by
      rw [DirectSum.of_mul_of, DirectSum.of_eq_same, (ν.ring B).product_eq]
    rw [square_add_mod_two ν, DFinsupp.add_apply, hx, hy, DFinsupp.add_apply,
      ← aux, ← aux, ← aux, map_add, square_add_mod_two ν, DFinsupp.add_apply]
end ModTwo

lemma sw_double
    (ν : NaturalCohomologyRing.{0,w} (ZMod 2)) (E : VBundle ℝ X) (n : ℕ) :
    sw ν (E.sum E) (n+n) = ((show 1*n+1*n = 1*(n+n) by omega) ▸
      (ν.ring (TopCat.of X)).product _ _ (sw ν E n) (sw ν E n)) := by
  letI := (ν.ring (TopCat.of X)).gradedRing
  unfold sw
  rw [← total_component _ _ _ (by decide), ← total_component _ _ _ (by decide)]
  have h := whitneyReal ν E E
  unfold Whitney at h
  rw [h]
  have aux (a b : ℕ) (e : a = b) (z : HStar (ZMod 2) (TopCat.of X)) :
      z b = (e ▸ z a) := by subst b; rfl
  rw [aux _ _ (show 1*n+1*n = 1*(n+n) by omega), square_component ν]

section Convolution
variable (B : TopCat.{w}) (μ : NaturalCohomologyRing.{0,w} ℤ)
def homogeneous (n : ℕ) : HStar ℤ B →+ HStar ℤ B where
  toFun x := DirectSum.of _ n (x n)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

lemma homogeneous_of (n i : ℕ) (a : H ℤ B i) :
    homogeneous B n (DirectSum.of _ i a) = if n = i then DirectSum.of _ i a else 0 := by
  change DirectSum.of _ n ((DirectSum.of _ i a) n) = _
  split
  · subst i; rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ (by assumption), map_zero]

lemma homogeneous_mul (n : ℕ) :
    letI := (μ.ring B).gradedRing
    ∀ x y : HStar ℤ B, homogeneous B n (x*y) =
      ∑ j ∈ Finset.range (n+1), homogeneous B j x * homogeneous B (n-j) y := by
  letI := (μ.ring B).gradedRing
  intro x y
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x z hx hz =>
    simp only [add_mul, map_add, Finset.sum_add_distrib, hx,hz]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz =>
      simp only [mul_add, map_add, Finset.sum_add_distrib, hy,hz]
    | of j b =>
      rw [DirectSum.of_mul_of,homogeneous_of]
      by_cases h : n = i+j
      · rw [ite_eq_left h, Finset.sum_eq_single i]
        · rw [homogeneous_of,homogeneous_of,ite_eq_left rfl,ite_eq_left (by omega),DirectSum.of_mul_of]
        · intro l _ hl
          rw [homogeneous_of,ite_eq_right hl,zero_mul]
        · simp [h]
      rw [ite_eq_right h,eq_comm]
      apply Finset.sum_eq_zero
      intro l hl
      simp only [Finset.mem_range] at hl
      rw [homogeneous_of, homogeneous_of]
      split
      · rw [ite_eq_right (by omega),mul_zero]
      · rw [zero_mul]
end Convolution

section Torsion
variable (μ : NaturalCohomologyRing.{0,w} ℤ)
abbrev totalC (W : VBundle ℂ X) :=
  total μ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) W

lemma of_transport {a b : ℕ} (e : a = b) (x : H ℤ (TopCat.of X) a) :
    DirectSum.of (H ℤ (TopCat.of X)) b (e ▸ x) = DirectSum.of _ a x := by
  subst b
  rfl

lemma of_pontryagin (i : ℕ) :
    DirectSum.of _ (4*i) (pontryaginValue μ A i) =
      (-1 : ℤ)^i • homogeneous (TopCat.of X) (4*i) (totalC μ A.W) := by
  unfold pontryaginValue
  rw [map_zsmul, of_transport]
  congr 1
  rw [show 4*i = 2*(2*i) by omega]
  change _ = DirectSum.of _ _ (totalC μ A.W (2*(2*i)))
  unfold totalC chern
  rw [total_component _ _ _ (by decide)]

/-- The odd cohomological degrees vanish. At degree `4j + 2` conjugation
negates the odd-index Chern class of the complexification. -/
lemma away_from_four (hc : comparisonConjugateType.{w}) (n : ℕ) (hn : ¬ 4 ∣ n) :
    (2 : ℤ) • homogeneous (TopCat.of X) n (totalC μ A.W) = 0 := by
  by_cases h : 2 ∣ n
  · obtain ⟨i,rfl⟩ := h
    have e : i = 2*(i/2)+1 := by omega
    generalize i/2 = k at e
    subst i
    change (2 : ℤ) • DirectSum.of _ _ (totalC μ A.W _) = 0
    unfold totalC
    rw [total_component _ _ _ (by decide), ← map_zsmul,
      pontryaginOdd_conditional hc μ A k, map_zero]
  have hz : totalC μ A.W n = 0 := by
    letI := (μ.ring (TopCat.of X)).gradedRing
    have unit : (1 : HStar ℤ (TopCat.of X)) =
        DirectSum.of _ 0 (GradedMonoid.GOne.one : H ℤ (TopCat.of X) 0) := rfl
    unfold totalC total
    rw [unit, DFinsupp.add_apply, DFinsupp.finsetSum_apply,
      DirectSum.of_eq_of_ne _ _ _ (by omega),zero_add]
    apply Finset.sum_eq_zero
    intro j _
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  change (2 : ℤ) • DirectSum.of _ n (totalC μ A.W n) = 0
  rw [hz,map_zero,smul_zero]

lemma defect_of_total {F : VBundle ℝ X} (D : Complexification F)
    (S : Complexification (V.sum F)) (hc : comparisonConjugateType.{w}) (k : ℕ)
    (hs : letI := (μ.ring (TopCat.of X)).gradedRing
          totalC μ S.W = totalC μ A.W * totalC μ D.W) :
    (2 : ℤ) • defect μ A D S k = 0 := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  apply DirectSum.of_injective (β := H ℤ (TopCat.of X)) (4*k)
  unfold defect
  rw [map_zsmul,map_sub,map_zero,smul_sub,sub_eq_zero,map_sum,of_pontryagin,hs,
    homogeneous_mul _ μ,Finset.smul_sum,Finset.smul_sum,Finset.smul_sum,eq_comm]
  -- Match the even–even Chern terms. Each unmatched nonzero term
  -- has two odd indices and is killed by doubling its first factor.
  apply Finset.sum_of_injOn (fun i : Fin (k+1) => 4*i.val)
  · intro i _ j _ e
    exact Fin.ext (by dsimp at e; omega)
  · intro i _
    change 4*i.val ∈ Finset.range (4*k+1)
    rw [Finset.mem_range]
    omega
  · intro j hj hne
    rw [Finset.mem_range] at hj
    have hn : ¬ 4 ∣ j := by
      rintro ⟨l,rfl⟩
      exact hne ⟨⟨l,by omega⟩,Finset.mem_univ _,rfl⟩
    rw [smul_comm, ← smul_mul_assoc, away_from_four A μ hc _ hn,zero_mul,smul_zero]
  intro i _
  rw [of_transport, ← (μ.ring (TopCat.of X)).product_eq, ← DirectSum.of_mul_of,
    of_pontryagin, of_pontryagin, smul_mul_assoc, mul_smul_comm, ← mul_smul ((-1 : ℤ)^i.val),
    ← pow_add, Nat.add_sub_of_le (show i.val ≤ k by omega),
    show 4*(k-i.val) = 4*k-4*i.val by omega]
end Torsion

section Sum
variable {F G J : VBundle ℝ X}

private def productIso (e : V.Iso F) (f : G.Iso J) :
    (V.sum G).Iso (F.sum J) where
  equiv x := (e.equiv x).prodCongr (f.equiv x)
  continuous := by
    have h := (FiberBundle.Prod.isInducing_diag V.F V.E G.F G.E).continuous
    exact (FiberBundle.Prod.isInducing_diag F.F F.E J.F J.E).continuous_iff.mpr
      ((e.continuous.comp h.fst).prodMk (f.continuous.comp h.snd))
  continuous_inv := by
    have h := (FiberBundle.Prod.isInducing_diag F.F F.E J.F J.E).continuous
    exact (FiberBundle.Prod.isInducing_diag V.F V.E G.F G.E).continuous_iff.mpr
      ((e.continuous_inv.comp h.fst).prodMk (f.continuous_inv.comp h.snd))

private lemma shuffleContinuous (E F G J : VBundle ℝ X) :
    Continuous (fun p : ((E.sum F).sum (G.sum J)).Total =>
      (⟨p.1, (p.2.1.1,p.2.2.1),(p.2.1.2,p.2.2.2)⟩ : ((E.sum G).sum (F.sum J)).Total)) :=
  viaCharts _ _ _ (fun _ => rfl)
    (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))) (by fun_prop) (by intros; rfl)

private def sumParts (T : Complexification F) :
    (A.W.sum T.W).underlyingReal.Iso ((V.sum F).sum (V.sum F)) where
  equiv x := ((productIso A.parts T.parts).equiv x).trans
    (LinearEquiv.prodProdProdComm ℝ _ _ _ _)
  continuous := (shuffleContinuous V V F F).comp (productIso A.parts T.parts).continuous
  continuous_inv := (productIso A.parts T.parts).continuous_inv.comp (shuffleContinuous V F V F)

def Complexification.sum (T : Complexification F) : Complexification (V.sum F) where
  W := A.W.sum T.W
  rank := by
    have r (K : Type) [RCLike K] (U W : VBundle K X) :
        (U.sum W).rank = U.rank + W.rank := Module.finrank_prod
    rw [r, r, A.rank,T.rank]
  parts := sumParts A T
  action := by
    intro x c v
    have h := A.action x c v.1
    have k := T.action x c v.2
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    have d := congrArg Prod.fst k
    have e := congrArg Prod.snd k
    exact Prod.ext (Prod.ext a d) (Prod.ext b e)
  conj := productIso A.conj T.conj
  coords := by
    intro x v
    have h := A.coords x v.1
    have k := T.coords x v.2
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    have d := congrArg Prod.fst k
    have e := congrArg Prod.snd k
    exact Prod.ext (Prod.ext a d) (Prod.ext b e)

lemma pontryaginTorsion (hc : comparisonConjugateType.{w})
    (μ : NaturalCohomologyRing.{0,w} ℤ) (T : Complexification F)
    (S : Complexification (V.sum F)) (k : ℕ) :
    (2 : ℤ) • defect μ A T S k = 0 := by
  unfold defect
  rw [pontryaginIndependent S (A.sum T) μ k]
  exact defect_of_total A μ T (A.sum T) hc k (whitneyComplex μ A.W T.W)

end Sum

section Localization
open P202.CupProduct
local notation "L₂" => Localization.Away (2 : ℤ)

/-- Divide an integral primitive of twice the class by two. -/
lemma torsion_localizes {B : TopCat.{w}} {n : ℕ} {a : H ℤ B n}
    (ha : (2 : ℤ) • a = 0) (f) (hf : Rep a f) :
    Rep (0 : H L₂ B n) (fun s => (f s : L₂)) := by
  obtain ⟨z,rfl,hf⟩ := hf
  rw [← map_zsmul] at ha
  cases n with
  | zero =>
    have hz := (homologyπ_eq_zero_iff_zero ℤ B _).mp ha
    refine ⟨0,map_zero _,fun s => ?_⟩
    have h := congrArg (fun b => cocycleValue ℤ B 0 b (Finsupp.single s 1)) hz
    simp only [cocycleValue_zsmul, LinearMap.smul_apply, hf, cocycleValue_zero,
      LinearMap.zero_apply, zsmul_eq_mul, Int.cast_id] at h
    change _ = (f s : L₂)
    rw [show f s = 0 by omega,Int.cast_zero,cocycleValue_zero,LinearMap.zero_apply]
  | succ n =>
    obtain ⟨c,hc⟩ := (homologyπ_eq_zero_iff_positive ℤ B n _).mp ha
    let b : Cochain L₂ B n := Finsupp.llift L₂ L₂ L₂ _
      (fun s => (c (Finsupp.single s 1) : L₂))
    have hb (s) : b (Finsupp.single s 1) = (c (Finsupp.single s 1) : L₂) := by
      simp [b,Finsupp.llift_apply,Finsupp.lift_apply]
    let t : L₂ := IsLocalization.Away.invSelf (2 : ℤ)
    have ht : t * 2 = 1 := by
      rw [mul_comm]
      simpa using (IsLocalization.Away.mul_invSelf (S := L₂) (2 : ℤ))
    let d := delta L₂ B n (t • b)
    have hd : delta L₂ B (n+1) d = 0 :=
      LinearMap.congr_fun (delta_squared L₂ B n) (t • b)
    refine ⟨cycleOfCochain L₂ B (n+1) d hd,
      (homologyπ_eq_zero_iff_positive L₂ B n _).mpr
        ⟨t • b,(cocycleValue_cycleOfCochain L₂ B _ d hd).symm⟩, fun s => ?_⟩
    have eval : delta L₂ B n b (Finsupp.single s 1) =
        (delta ℤ B n c (Finsupp.single s 1) : L₂) := by
      change b (P202Specs.SingularChains.boundary L₂ L₂ B n (Finsupp.single s 1)) =
        (c (P202Specs.SingularChains.boundary ℤ ℤ B n (Finsupp.single s 1)) : L₂)
      rw [P202.SingularChains.boundary_single,P202.SingularChains.boundary_single]
      simp only [map_sum,map_zsmul,hb,Int.cast_sum,zsmul_eq_mul,Int.cast_mul,Int.cast_id]
    rw [cocycleValue_cycleOfCochain]
    unfold d
    rw [map_smul,LinearMap.smul_apply,eval,hc,cocycleValue_zsmul,LinearMap.smul_apply,
      hf,zsmul_eq_mul,Int.cast_id,Int.cast_mul,Int.cast_ofNat,smul_eq_mul,← mul_assoc,ht,one_mul]

theorem pontryaginProduct_conditional (hc : comparisonConjugateType.{w}) :
    pontryaginProductType.{w} := by
  intro μ B _ E F T D S k
  have h := pontryaginTorsion T hc μ D S k
  exact ⟨h,torsion_localizes h⟩
end Localization

section Stability
open P202.CupProduct P202Specs.SingularChains

/-- On a point the unique simplex in positive even degree has
alternating face sum equal to the unique simplex one degree lower. -/
lemma point_even (n : ℕ) (hn : 0 < n) (he : Even n) (a : H ℤ (TopCat.of PUnit.{w+1}) n) : a = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let B := TopCat.of PUnit.{w+1}
    obtain ⟨z,rfl⟩ := classMap_surjective ℤ B (n+1) a
    let p : Simplex B (n+1) := (simplexEquiv B _).symm (ContinuousMap.const _ PUnit.unit)
    let r := cocycleValue ℤ B (n+1) z (Finsupp.single p 1)
    let b : Cochain ℤ B n := Finsupp.llift ℤ ℤ ℤ _ (fun _ => r)
    apply (homologyπ_eq_zero_iff_positive ℤ B n _).mpr
    refine ⟨b,?_⟩
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ B (n+1))).ext
    intro s
    have h : s = p := by
      apply (simplexEquiv B _).injective
      exact ContinuousMap.ext fun _ => Subsingleton.elim _ _
    subst s
    change b (P202Specs.SingularChains.boundary ℤ ℤ B n (Finsupp.single p 1)) = r
    have hb (t) : b (Finsupp.single t 1) = r := by
      simp [b,Finsupp.llift_apply,Finsupp.lift_apply]
    rw [P202.SingularChains.boundary_single]
    simp only [map_sum,map_zsmul,hb,← Finset.sum_smul,Fin.sum_neg_one_pow,
      Nat.even_add_one,not_true,he,ite_false,one_zsmul]

def complexPartsEquiv (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) where
  toFun z := (fun i => (z i).re, fun i => (z i).im)
  invFun v i := ⟨v.1 i, v.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' t v := by ext <;> simp

variable (X) (n : ℕ)
abbrev constW := (VBundle.trivial ℂ PUnit.{w+1} n).pullback (ContinuousMap.const X PUnit.unit)
private lemma constFiber :
    Continuous (fun p : (constW X n).Total => (p.2 : Fin n → ℂ)) :=
  ((Bundle.Trivial.homeomorphProd PUnit.{w+1} (Fin n → ℂ)).continuous.comp
    (lift_cont (VBundle.trivial ℂ PUnit.{w+1} n) (ContinuousMap.const X PUnit.unit))).snd

private lemma intoConst {Z : Type w} [TopologicalSpace Z] (t : Z → (constW X n).Total)
    (h : Continuous (fun z => (t z).1)) (g : Continuous (fun z => ((t z).2 : Fin n → ℂ))) :
    Continuous t :=
  into (VBundle.trivial ℂ PUnit.{w+1} n) (ContinuousMap.const X PUnit.unit) h
    ((Bundle.Trivial.homeomorphProd PUnit.{w+1} (Fin n → ℂ)).symm.continuous.comp
      (continuous_const.prodMk g))

def trivialExtension : Complexification (VBundle.trivial ℝ X n) where
  W := constW X n
  rank := by
    change Module.finrank ℂ (Fin n → ℂ) = Module.finrank ℝ (Fin n → ℝ)
    simp
  parts := {
    equiv := fun _ => complexPartsEquiv n
    continuous := by
      let h := Bundle.Trivial.homeomorphProd X (Fin n → ℝ)
      have hp := base_cont (VBundle.trivial ℂ PUnit.{w+1} n) (ContinuousMap.const X PUnit.unit)
      have hz := (complexPartsEquiv n).toContinuousLinearEquiv.continuous.comp (constFiber X n)
      exact continuous_induced_rng.mpr
        ((h.symm.continuous.comp (hp.prodMk hz.fst)).prodMk
          (h.symm.continuous.comp (hp.prodMk hz.snd)))
    continuous_inv := by
      let V := VBundle.trivial ℝ X n
      have hd := (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous
      let h := Bundle.Trivial.homeomorphProd X (Fin n → ℝ)
      have ha := h.continuous.comp hd.fst
      have hb := h.continuous.comp hd.snd
      apply intoConst X n _ ha.fst
      exact (complexPartsEquiv n).toContinuousLinearEquiv.symm.continuous.comp
        (ha.snd.prodMk hb.snd) }
  action := by
    intro x c v
    exact Prod.ext (funext fun j => Complex.mul_re c (v j))
      (funext fun j => (Complex.mul_im c (v j)).trans (add_comm _ _))
  conj := {
    equiv := fun _ => LinearEquiv.piCongrRight (fun _ => Complex.conjCLE.toLinearEquiv)
    continuous := by
      refine intoConst X n _ ?_ ?_
      · exact base_cont (VBundle.trivial ℂ PUnit.{w+1} n) (ContinuousMap.const X PUnit.unit)
      exact continuous_pi fun i => Complex.conjCLE.continuous.comp
        ((continuous_apply i).comp (constFiber X n))
    continuous_inv := by
      refine intoConst X n _ ?_ ?_
      · exact base_cont (VBundle.trivial ℂ PUnit.{w+1} n) (ContinuousMap.const X PUnit.unit)
      exact continuous_pi fun i => Complex.conjCLE.symm.continuous.comp
        ((continuous_apply i).comp (constFiber X n)) }
  coords := by intros; rfl

lemma total_trivial (μ : NaturalCohomologyRing.{0,w} ℤ) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    totalC μ (constW X n) = 1 := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  let W := VBundle.trivial ℂ PUnit.{w+1} n
  let f := ContinuousMap.const X (PUnit.unit : PUnit.{w+1})
  have law := JointTopology.Characteristic.complex μ (constW X n)
  unfold totalC total
  rw [Finset.sum_eq_zero,add_zero]
  intro j _
  unfold liftCoeff
  rw [← law.2.2.1 j]
  have nat := (JointTopology.Characteristic.complex μ W).2.2.2.2.2 f ((constW X n).rank-j.val)
  have hz := point_even _ (Nat.mul_pos (by decide) (by omega)) (even_two_mul _) (chern μ W ((constW X n).rank-j.val))
  unfold chern at hz
  rw [nat,hz,map_zero,map_zero]

theorem pontryaginStable_conditional : pontryaginStableType.{w} := by
  intro μ B _ E T m S i
  let D := trivialExtension B m
  letI := (μ.ring (TopCat.of B)).gradedRing
  have h : totalC μ (T.sum D).W = totalC μ T.W * totalC μ (constW B m) :=
    whitneyComplex μ T.W D.W
  rw [total_trivial,mul_one] at h
  rw [pontryaginIndependent S (T.sum D) μ i]
  apply DirectSum.of_injective (β := H ℤ (TopCat.of B)) (4*i)
  rw [of_pontryagin,of_pontryagin,h]
end Stability

/-! Glue complex coordinates by the real transition maps applied to
both real and imaginary parts. The charts also give the topological
isomorphism between the underlying real bundle and the ordered sum. -/
namespace ScalarExtension
open Bundles.Frames Bundle FiberBundle
open scoped Classical
variable (E : VBundle ℝ X)

abbrev Z := Fin E.rank → ℂ

def frameAt (i x : X) : E.E x ≃ₗ[ℝ] Std ℝ E.rank :=
  if h : x ∈ (tr E i).baseSet then coordinates E (tr E i) x h
  else coordinates E (tr E x) x (mem_baseSet_trivializationAt _ _ _)

def partsAt (i x : X) : Z E ≃ₗ[ℝ] (E.sum E).E x :=
  (complexPartsEquiv E.rank).trans ((frameAt E i x).symm.prodCongr (frameAt E i x).symm)

lemma action (i x : X) (c : ℂ) (v : Z E) :
    let z := partsAt E i x v
    partsAt E i x (c • v) =
      (c.re • z.1 - c.im • z.2, c.im • z.1 + c.re • z.2) := by
  let a := (frameAt E i x).symm
  have h : (fun j => (c * v j).re) =
      c.re • (fun j => (v j).re) - c.im • (fun j => (v j).im) := rfl
  have k : (fun j => (c * v j).im) =
      c.im • (fun j => (v j).re) + c.re • (fun j => (v j).im) :=
    funext fun j => (Complex.mul_im _ _).trans (add_comm _ _)
  change (a (fun j => (c * v j).re),a (fun j => (c * v j).im)) =
    (c.re • a (fun j => (v j).re) - c.im • a (fun j => (v j).im),
     c.im • a (fun j => (v j).re) + c.re • a (fun j => (v j).im))
  rw [h,k,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]

def changeFrame (i j x : X) : Z E →ₗ[ℂ] Z E where
  toFun v := (partsAt E j x).symm (partsAt E i x v)
  map_add' v w := by rw [map_add,map_add]
  map_smul' c v := by
    apply (partsAt E j x).injective
    rw [LinearEquiv.apply_symm_apply,action,action,LinearEquiv.apply_symm_apply]
    rfl

def core : VectorBundleCore ℂ X (Z E) X where
  baseSet i := (tr E i).baseSet
  isOpen_baseSet i := (tr E i).open_baseSet
  indexAt := id
  mem_baseSet_at i := mem_baseSet_trivializationAt _ _ _
  coordChange i j x := (changeFrame E i j x).toContinuousLinearMap
  coordChange_self i x _ v := (partsAt E i x).symm_apply_apply v
  coordChange_comp i j k x _ v := by
    change (partsAt E k x).symm ((partsAt E j x) ((partsAt E j x).symm (partsAt E i x v))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  continuousOn_coordChange i j := by
    rw [continuousOn_iff_continuous_domRestrict,continuous_clm_apply]
    intro v
    let U := (tr E i).baseSet ∩ (tr E j).baseSet
    have h (u : Std ℝ E.rank) : Continuous fun x : U =>
        frameAt E j x.val ((frameAt E i x.val).symm u) := by
      have h₁ (x : U) : x.val ∈ (tr E i).baseSet := x.property.1
      have h₂ (x : U) : x.val ∈ (tr E j).baseSet := x.property.2
      simp only [frameAt,dite_eq_left (h₁ _),dite_eq_left (h₂ _)]
      exact to_std E _ h₂ (from_std E _ continuous_subtype_val h₁ (continuous_const (y := u)))
    exact (complexPartsEquiv E.rank).toContinuousLinearEquiv.symm.continuous.comp
      ((h (fun l => (v l).re)).prodMk (h (fun l => (v l).im)))

def bundle : VBundle ℂ X where
  F := Z E
  E := (core E).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Z E))
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ (Z E))

def model : Z E ≃ₗ[ℝ] (E.F × E.F) :=
  (complexPartsEquiv E.rank).trans (E.standard.symm.toLinearEquiv.prodCongr
    E.standard.symm.toLinearEquiv)

lemma model_apply (i x : X) (h : x ∈ (tr E i).baseSet) (v : (E.sum E).E x) :
    model E ((partsAt E i x).symm v) = (tr (E.sum E) i ⟨x,v⟩).2 := by
  unfold model partsAt
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]
  have eq (z : E.E x) : E.standard.symm (frameAt E i x z) = (tr E i ⟨x,z⟩).2 := by
    rw [frameAt,dite_eq_left h]
    exact E.standard.symm_apply_apply _
  exact Prod.ext (eq v.1) (eq v.2)

def partsIso : (bundle E).underlyingReal.Iso (E.sum E) where
  equiv x := partsAt E x x
  continuous := by
    refine viaCharts (bundle E).underlyingReal (E.sum E) _ (fun _ => rfl) (model E) (model E).toContinuousLinearEquiv.continuous ?_
    intro i p h _
    exact (model_apply E i p.1 h (partsAt E p.1 p.1 p.2)).symm
  continuous_inv := by
    refine viaCharts (E.sum E) (bundle E).underlyingReal _ (fun _ => rfl) (model E).symm
      (model E).toContinuousLinearEquiv.symm.continuous ?_
    intro i p _ h
    apply (model E).injective
    rw [LinearEquiv.apply_symm_apply]
    change model E ((partsAt E i p.1).symm
      (partsAt E p.1 p.1 ((partsAt E p.1 p.1).symm p.2))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact model_apply E i p.1 h p.2

private def flip : (E.sum E).Iso (E.sum E) :=
  let e : E.Iso E := ⟨fun _ => LinearEquiv.refl _ _,continuous_id,continuous_id⟩
  have h : Continuous (fun p : E.Total => (⟨p.1,-p.2⟩ : E.Total)) := by
    refine viaCharts E E _ (fun _ => rfl) Neg.neg continuous_neg ?_
    intro i p hp _
    exact map_neg ((tr E i).linearEquivAt ℝ p.1 hp) p.2
  productIso e ⟨fun _ => LinearEquiv.neg ℝ,h,h⟩

def extension : Complexification E where
  W := bundle E
  rank := by
    change Module.finrank ℂ (Fin E.rank → ℂ) = E.rank
    simp
  parts := partsIso E
  action x := action E x x
  conj := {
    equiv := fun x => (((partsIso E).equiv x).trans ((flip E).equiv x)).trans
      ((partsIso E).equiv x).symm
    continuous := (partsIso E).continuous_inv.comp
      ((flip E).continuous.comp (partsIso E).continuous)
    continuous_inv := (partsIso E).continuous_inv.comp
      ((flip E).continuous_inv.comp (partsIso E).continuous) }
  coords x v := ((partsIso E).equiv x).apply_symm_apply _

end ScalarExtension

theorem complexificationExists_conditional : complexificationExistsType.{w} :=
  fun E => ⟨ScalarExtension.extension E⟩

theorem pontryaginReduction_conditional (he : comparisonEvenType.{w}) :
    pontryaginReductionType.{w} := by
  intro μ ν B _ E T i f hf
  have r : T.W.underlyingReal.rank = 2 * T.W.rank := finrank_real_of_complex T.W.F
  have h : T.W.underlyingReal.rank = (E.sum E).rank := by
    rw [r,T.rank, ← ThomSumSpec.rankEq,two_mul]
  have z := pontryaginModTwo T he μ ν i f hf
  have idx (a b : ℕ) (p : a = b) (q : 1*a = 4*i) :
      (q ▸ sw ν (E.sum E) a : H (ZMod 2) (TopCat.of B) (4*i)) =
        ((show 1*b = 4*i by omega) ▸ sw ν (E.sum E) b) := by subst b; rfl
  have iso : sw ν T.W.underlyingReal (2*(2*i)) = sw ν (E.sum E) (2*(2*i)) :=
    ProjectiveIso.classes_eq T.parts h ν one_pos real_scalarSign
      (Characteristic.real ν _) (Characteristic.real ν _) _
  rw [iso,idx _ _ (two_mul (2*i)),sw_double] at z
  have castTrans (a b c : ℕ) (p : a = b) (q : b = c) (x : H (ZMod 2) (TopCat.of B) a) :
      (q ▸ (p ▸ x : H (ZMod 2) (TopCat.of B) b) : H (ZMod 2) (TopCat.of B) c) =
        (p.trans q ▸ x) := by subst b c; rfl
  rw [castTrans] at z
  exact z

section EulerZero
open CategoryTheory BundleOrientationSpec EulerSpec ThomSpec
open P202.CupProduct P202Specs.CohomologyPairs
attribute [-instance] AddCommGroup.toIntModule

lemma square_sign_cocycle (μ : NaturalCohomologyRing.{0,w} ℤ)
    {a : H ℤ (TopCat.of X) 0} {f} (ha : Rep a f) (hs : ∀ s, f s * f s = 1) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    (μ.ring (TopCat.of X)).product _ _ a a = (GradedMonoid.GOne.one : H ℤ (TopCat.of X) 0) := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  obtain ⟨z,rfl,hz⟩ := ha
  obtain ⟨c,hc,hp⟩ := (μ.ring (TopCat.of X)).represents 0 0 z z
  obtain ⟨b,hb,hu⟩ := (μ.ring (TopCat.of X)).unit_represents
  rw [hp,hu]
  apply congrArg _
  apply cocycleValue_injective ℤ (TopCat.of X) 0
  apply (Finsupp.basisSingleOne :
    Module.Basis _ ℤ (P202Specs.SingularChains.Chains ℤ (TopCat.of X) 0)).ext
  intro s
  change cocycleValue ℤ (TopCat.of X) (0+0) c (Finsupp.single s 1) =
    cocycleValue ℤ (TopCat.of X) 0 b (Finsupp.single s 1)
  rw [hc,hb,cup_single,one_mul,hz,hs,oneCochain,P202.SingularChains.augmentationLinear_single]

lemma signed_square_point (t : constLine ℤ X ≅ constLine ℤ X) (x : FundamentalGroupoid X) :
    (show ℤ from t.hom.app x (1 : ℤ)) * (show ℤ from t.hom.app x (1 : ℤ)) = (1 : ℤ) := by
  let e : ℤ ≃ₗ[ℤ] ℤ := (t.app x).toLinearEquiv
  have h : e 1 * e.symm 1 = 1 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  change e 1 * e 1 = 1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with g|g <;> rw [g] <;> simp

lemma zero_square (μ : NaturalCohomologyRing.{0,w} ℤ)
    (hz : V.rank = 0) (t : constLine ℤ X ≅ constLine ℤ X) :
    EulerSquare μ A (signedEuler V ℤ hz t) 0 rfl := by
  obtain ⟨a,ha,hs⟩ := ((JointTopology.Euler.zero V hz ℤ).2 t).2
  have hr : ∃ b : H ℤ (TopCat.of X) 0, Rep b a.val.val := by
    let φ := 𝟙 (constLine ℤ X)
    refine ⟨_,imageCycle φ 0 a,rfl,fun s => ?_⟩
    rw [imageCycle,cocycleValue_cycleOfCochain,image_single]
    rfl
  obtain ⟨b,hb⟩ := hr
  refine ⟨a,ha,b,hb,?_⟩
  have h := square_sign_cocycle μ hb (fun s => by
    rw [hs]
    exact signed_square_point t _)
  exact (pontryaginZero_conditional μ A).trans h.symm
end EulerZero

section TopSquare
open CategoryTheory BundleOrientationSpec EulerSpec
attribute [-instance] AddCommGroup.toIntModule

/-- Compare two ordinary classes obtained by applying the same coefficient
map to the same integral Euler class, allowing different degree expressions. -/
private lemma readsTop_eq {W : VBundle ℝ X} {S : BOrientationSpec.Orientation W}
    {hs : 0 < W.rank} {χ : S.system ⟶ constLine ℤ X}
    {p q : ℕ} {hp : W.rank = p} {hq : W.rank = q}
    {a : H ℤ (TopCat.of X) p} {b : H ℤ (TopCat.of X) q}
    (ha : ReadsTop W hp hs S χ a) (hb : ReadsTop W hq hs S χ b) :
    a = ((hq.symm.trans hp) ▸ b) := by
  subst p q
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ (integralEuler W S hs)
  exact ProjectiveFormula.rep_unique (ha z hz) (hb z hz)

theorem pontryaginTop_conditional (square : orderedEulerSquareType.{w})
    (top : orderedPontryaginTopType.{w}) : pontryaginTopType.{w} := by
  intro μ B _ E T m h
  constructor
  · intro hp O t
    obtain ⟨S⟩ := BOrientation.assembly (E.sum E)
    have hs : 0 < (E.sum E).rank := by rw [← ThomSumSpec.rankEq]; omega
    obtain ⟨χ,hχ,a,ha,v,hv,hsquare⟩ := square μ E hp S hs O t
    have htop := top μ E hp S hs T m h χ hχ
    exact ⟨a,ha,v,hv,readsTop_eq htop hsquare⟩
  · intro hz t
    have hm : m = 0 := by omega
    subst m
    exact zero_square T μ hz t

end TopSquare
end JointTopology.Characteristic

universe v8_closure_9766e5d40794600e_u0
theorem _root_.«JointTopology».«Characteristic».«complexificationExists» : _root_.«JointTopology».«Characteristic».«complexificationExistsType».{v8_closure_9766e5d40794600e_u0} :=
  @_root_.«JointTopology».«Characteristic».«complexificationExists_conditional».{v8_closure_9766e5d40794600e_u0}
noncomputable def _root_.«JointTopology».«Characteristic».«pontryagin» : _root_.«JointTopology».«Characteristic».«pontryaginType».{v8_closure_9766e5d40794600e_u0} :=
  @_root_.«JointTopology».«Characteristic».«pontryagin_conditional».{v8_closure_9766e5d40794600e_u0}
theorem _root_.«JointTopology».«Characteristic».«pontryaginNatural» : _root_.«JointTopology».«Characteristic».«pontryaginNaturalType».{v8_closure_9766e5d40794600e_u0} :=
  @_root_.«JointTopology».«Characteristic».«pontryaginNatural_conditional».{v8_closure_9766e5d40794600e_u0}
theorem _root_.«JointTopology».«Characteristic».«pontryaginOdd» : _root_.«JointTopology».«Characteristic».«pontryaginOddType».{v8_closure_9766e5d40794600e_u0} :=
  @_root_.«JointTopology».«Characteristic».«pontryaginOdd_conditional».{v8_closure_9766e5d40794600e_u0} (@_root_.«JointTopology».«Characteristic».«comparisonConjugate».{v8_closure_9766e5d40794600e_u0})
theorem _root_.«JointTopology».«Characteristic».«pontryaginProduct» : _root_.«JointTopology».«Characteristic».«pontryaginProductType».{v8_closure_9766e5d40794600e_u0} :=
  @_root_.«JointTopology».«Characteristic».«pontryaginProduct_conditional».{v8_closure_9766e5d40794600e_u0} (@_root_.«JointTopology».«Characteristic».«comparisonConjugate».{v8_closure_9766e5d40794600e_u0})
theorem _root_.«JointTopology».«Characteristic».«pontryaginReduction» : _root_.«JointTopology».«Characteristic».«pontryaginReductionType».{v8_closure_9766e5d40794600e_u0} :=
  @_root_.«JointTopology».«Characteristic».«pontryaginReduction_conditional».{v8_closure_9766e5d40794600e_u0} (@_root_.«JointTopology».«Characteristic».«comparisonEven».{v8_closure_9766e5d40794600e_u0})
theorem _root_.«JointTopology».«Characteristic».«pontryaginStable» : _root_.«JointTopology».«Characteristic».«pontryaginStableType».{v8_closure_9766e5d40794600e_u0} :=
  @_root_.«JointTopology».«Characteristic».«pontryaginStable_conditional».{v8_closure_9766e5d40794600e_u0}
theorem _root_.«JointTopology».«Characteristic».«pontryaginTop» : _root_.«JointTopology».«Characteristic».«pontryaginTopType».{v8_closure_9766e5d40794600e_u0} :=
  @_root_.«JointTopology».«Characteristic».«pontryaginTop_conditional».{v8_closure_9766e5d40794600e_u0} (@_root_.«JointTopology».«Characteristic».«orderedEulerSquare».{v8_closure_9766e5d40794600e_u0}) (@_root_.«JointTopology».«Characteristic».«orderedPontryaginTop».{v8_closure_9766e5d40794600e_u0})
theorem _root_.«JointTopology».«Characteristic».«pontryaginZero» : _root_.«JointTopology».«Characteristic».«pontryaginZeroType».{v8_closure_9766e5d40794600e_u0} :=
  @_root_.«JointTopology».«Characteristic».«pontryaginZero_conditional».{v8_closure_9766e5d40794600e_u0}
