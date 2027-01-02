import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SquarePrismConvergence
noncomputable section
namespace IndexGeometry.TOP05.UniversalSquareStep
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Filtered
attribute [local instance] Complex.add
namespace Complex
variable (A : Complex)
theorem convergence (h : A.Acyclic) (p q : ℤ) (hne : p ≠ 0 ∨ q ≠ 0) :
    ∃ b : ℕ, ∀ r ≥ b, Subsingleton (A.pages.E r p q) := by
  refine ⟨p.toNat + q.toNat,fun r hr => ?_⟩
  by_cases hn : p < 0 ∨ q < 0
  · exact A.pages.outside _ _ _ hn
  have eq (x : A.term ((r : ℤ)+2) (p+q) p) : x = 0 := by
    obtain ⟨a,ha,rfl⟩ := A.reps x
    have hd := A.bounded (by omega : p+q+1 < p+((r : ℤ)+2)) _ (A.memZ.mp ha).2
    obtain ⟨b,hb,e⟩ := h (p+q) (by omega) a (A.anti (by omega : 0 ≤ p) ha.1) hd
    rw [A.mk_zero,← e]
    apply A.exact
    refine ⟨A.anti (by omega : p-((r : ℤ)+2)+1 ≤ 0) hb,?_⟩
    change A.D b ∈ A.F p (p+q-1+1)
    rw [e,sub_add_cancel]
    exact ha.1
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

lemma move_cls {t p k u i : ℤ} (ht : t = u) (hp : p = i) {x : A.C}
    (hx : x ∈ A.Z t p (p+k+1)) :
    A.move k ht hp (A.cls k x hx) =
      A.cls k x (show x ∈ A.Z u i (i+k+1) by subst u i; exact hx) := by
  subst u i; rfl

lemma diff_at {r : ℕ} {p q i j : ℤ} (a : i = p+(r : ℤ)+2) (b : j = q-(r : ℤ)-1)
    {x : A.C} (hx : x ∈ A.Z (p+q) p (p+((r : ℤ)+2))) :
    A.pages.inc r i j (A.pages.diff r p q i j a b (A.cls (r+2) x hx)) =
      A.cls (r+2) (A.D x) (show A.D x ∈ A.Z (i+j) i (i+((r : ℤ)+2)) by
        rw [show i+j = p+q+1 by omega,show i = p+((r : ℤ)+2) by omega]
        exact A.d_cycle hx) := by
  change A.inc _ _ _ (A.move _ _ _ (A.differential _ _ _ (A.cls _ _ hx))) = _
  rw [A.diff_cls,A.move_cls,A.inc_cls]

end Complex
end Filtered

namespace Filtered.Complex
attribute [local instance] Filtered.Complex.add
variable (A : Filtered.Complex)

/-- A contracting computation in the other filtration needs only its E₂ page. -/
theorem acyclic_of_second
    (h : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q → 0 < p+q → Subsingleton (A.pages.E 0 p q)) :
    A.Acyclic := by
  intro t ht
  suffices ∀ p : ℕ, p ≤ t.toNat+1 → ∀ x ∈ A.F p t, A.D x = 0 →
      ∃ b ∈ A.F 0 (t-1), A.D b = x by
    simpa using this 0 (by omega)
  intro p hp
  induction hp using Nat.decreasingInduction with
  | self =>
    intro x hx _
    exact ⟨0,AddSubgroup.zero_mem _,(map_zero A.D).trans (A.bounded (by omega) x hx).symm⟩
  | of_succ p hp ih =>
    intro x hx hz
    have hc : x ∈ A.Z t p (p+(2 : ℤ)) := ⟨hx,show A.D x ∈ A.F _ _ from
      hz.symm ▸ (A.F _ _).zero_mem⟩
    have hs : Subsingleton (A.term 2 t p) := by
      have he : Subsingleton (A.term 2 (p+(t-p)) p) := h p (t-p) (by omega) (by omega) (by omega)
      rwa [show (p : ℤ)+(t-p)=t by omega] at he
    obtain ⟨a,ha,b,hb,rfl⟩ := A.memN.mp (A.mk_zero.mp (hs.elim (A.cls 2 x hc) 0))
    rw [map_add,A.square,add_zero] at hz
    obtain ⟨c,hc',e⟩ := ih a (by simpa using ha.1) hz
    have hb' : b ∈ A.F 0 (t-1) := by
      by_cases hh : (p : ℤ)-2+1 ≤ 0
      · rw [← A.full hh]; exact hb.1
      · exact A.anti (le_of_not_ge hh) hb.1
    exact ⟨c+b,AddSubgroup.add_mem _ hc' hb',by rw [map_add,e]⟩

end Filtered.Complex
namespace Prisms
open CategoryTheory
open scoped unitInterval
variable {B : Type} [TopologicalSpace B] {b : B}
lemma full_same (b : B) (t : ℤ) : pieces b false 0 t = pieces b true 0 t := by
  apply le_antisymm <;> intro x hx a c u e <;> exact ⟨(hx a c u e).1,by simp⟩

theorem converges (b : B)
    (h : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q → 0 < p+q → Subsingleton ((total b true).pages.E 0 p q))
    (p q : ℤ) (hne : p ≠ 0 ∨ q ≠ 0) :
    ∃ k : ℕ, ∀ r ≥ k, Subsingleton ((total b false).pages.E r p q) := by
  apply (total b false).convergence _ p q hne
  intro t ht
  change ∀ x ∈ pieces b false 0 t, D b x = 0 → ∃ y ∈ pieces b false 0 (t-1), D b y = x
  rw [full_same,full_same]
  exact (total b true).acyclic_of_second h t ht

end Prisms

namespace Prisms
open CategoryTheory
open scoped unitInterval
variable {B : Type} [TopologicalSpace B] {b : B}

@[simp] lemma at_same (p q : ℕ) (x : Cell b p q → ZMod 2) :
    atCell p q x p q = x := by simp [atCell]

lemma at_else {p q i j : ℕ} (x : Cell b p q → ZMod 2) (h : i ≠ p ∨ j ≠ q) :
    atCell p q x i j = 0 := by
  by_cases he : i = p
  · subst i; simp [atCell,h.resolve_left (not_not.mpr rfl)]
  · simp [atCell,he]

lemma at_mem {p q : ℕ} (x : Cell b p q → ZMod 2) {i t : ℤ} (hi : i ≤ q) (ht : t = (p : ℤ)+q) :
    atCell p q x ∈ pieces b true i t := by
  intro m n u hn
  by_cases h : m ≠ p ∨ n ≠ q
  · exact (hn (congrFun (at_else x h) u)).elim
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨ht.symm,hi⟩

lemma below {i t : ℤ} {x : Co b} (hx : x ∈ pieces b true i t)
    {m n : ℕ} (hn : (n : ℤ) < i) (u : Cell b m n) : x m n u = 0 := by
  by_contra h
  exact hn.not_ge (hx m n u h).2

lemma dv_zero {i t : ℤ} {x : Co b} (hx : x ∈ pieces b true i t)
    {m n : ℕ} (hn : (n : ℤ) ≤ i) (u : Cell b m n) : dv x m n u = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact Finset.sum_eq_zero fun _ _ => below hx (by omega) _

lemma row_closed {p q : ℕ} {x : Co b}
    (hx : x ∈ (total b true).Z (p+q) p (p+(2 : ℤ))) (u : Cell b (q+1) p) :
    ∑ i, x q p (hface i u) = 0 := by
  have lo : x ∈ pieces b true p (p+q) := hx.1
  have hi : D b x ∈ pieces b true (p+2) (p+q+1) := hx.2
  have e := below hi (n := p) (by omega) u
  change dh x (q+1) p u + dv x (q+1) p u = 0 at e
  rw [dv_zero lo le_rfl] at e
  exact (add_zero _).symm.trans e

lemma row_boundary {p q : ℕ} {x y : Co b}
    (hx : x ∈ (total b true).Z (p+q) p (p+(2 : ℤ)))
    (hy : y ∈ pieces b true ((p : ℤ)-1) (p+q-1))
    (hd : D b y ∈ pieces b true p (p+q))
    (e : ∀ u, D b y q p u = x q p u) :
    x ∈ (total b true).N (p+q) p 2 := by
  let A := total b true
  have hy' : y ∈ A.Z (p+q-1) (p-2+1) p := by
    rw [A.memZ,sub_add_cancel,show (p : ℤ)-2+1=p-1 by omega]
    exact ⟨hy,hd⟩
  apply A.memN.mpr
  refine ⟨x-D b y,?_,y,hy',sub_add_cancel x (D b y)⟩
  rw [A.memZ]
  constructor
  · have ht : x-D b y ∈ pieces b true p (p+q) := AddSubgroup.sub_mem _ hx.1 hd
    intro m n u hn
    obtain ⟨eq,hp⟩ := ht m n u hn
    change (p : ℤ) ≤ n at hp
    refine ⟨eq,?_⟩
    change (p : ℤ)+1 ≤ n
    by_contra hn'
    have he : n = p := by omega
    have hm : m = q := by omega
    subst n m
    exact hn (sub_eq_zero.mpr (e u).symm)
  · change D b (x-D b y) ∈ pieces b true (p+2) (p+q+1)
    rw [map_sub,square,sub_zero]
    exact hx.2

lemma positive_row {p q : ℕ} {x : Co b}
    (hx : x ∈ (total b true).Z (p+(q+1 : ℕ)) p (p+(2 : ℤ)))
    (y : Cell b q p → ZMod 2) (e : ∀ u, ∑ i, y (hface i u) = x (q+1) p u) :
    x ∈ (total b true).N (p+(q+1 : ℕ)) p 2 := by
  have h : atCell q p y ∈ pieces b true p ((p : ℤ)+(q+1 : ℕ)-1) :=
    at_mem y le_rfl (by omega)
  apply row_boundary hx (y := atCell q p y) (at_mem y (by omega) (by omega))
  · simpa only [sub_add_cancel] using preserved true _ _ _ h
  · intro u
    change dh _ _ _ _ + dv _ _ _ _ = _
    rw [dv_zero h le_rfl,add_zero,dh]
    simpa only [at_same] using e u

def baseCell (b : B) (p q : ℕ) : Cell b p q :=
  ⟨ContinuousMap.const _ b,fun _ _ => rfl,fun _ _ _ => rfl⟩

lemma bottom_row {p : ℕ} {x : Co b}
    (hx : x ∈ (total b true).Z (p+(0 : ℕ)) p (p+(2 : ℤ)))
    (a : ZMod 2) (e : ∀ u, x 0 p u = a) (hp : 0 < p) :
    x ∈ (total b true).N (p+(0 : ℕ)) p 2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let y : Cell b 0 n → ZMod 2 := fun _ => a
  let z := atCell 0 n y
  have h : z ∈ pieces b true ((↑(n+1 : ℕ) : ℤ)-1) ((↑(n+1 : ℕ) : ℤ)+↑(0 : ℕ)-1) :=
    at_mem y (by omega) (by omega)
  have hi : D b x ∈ pieces b true ((↑(n+1 : ℕ) : ℤ)+2) ((↑(n+1 : ℕ) : ℤ)+↑(0 : ℕ)+1) := hx.2
  have hz := below hi (n := n+2) (by omega) (baseCell b 0 _)
  change 0 + (∑ i, x 0 (n+1) (vface i (baseCell b 0 (n+2)))) = 0 at hz
  simp only [e,zero_add] at hz
  rw [Fin.sum_univ_succ] at hz
  have hv : (∑ _ : Fin (n+2), a) = a := by
    exact add_left_cancel (hz.trans (cancel a).symm)
  apply row_boundary hx h
  · have hh := preserved true _ _ _ h
    rw [sub_add_cancel] at hh
    intro i j u hn
    obtain ⟨ht,hj⟩ := hh i j u hn
    refine ⟨ht,?_⟩
    change (↑(n+1 : ℕ) : ℤ)-1 ≤ j at hj
    change (↑(n+1 : ℕ) : ℤ) ≤ j
    by_contra hj'
    have he : j = n := by omega
    have he' : i = 1 := by omega
    subst i j
    apply hn
    change dh z 1 n u + dv z 1 n u = 0
    rw [dv_zero h (by omega),add_zero,dh,Fin.sum_univ_two]
    simp only [z,at_same,y,cancel]
  · intro u
    change dh z 0 (n+1) u + dv z 0 (n+1) u = _
    simp only [dh,dv,z,at_same,y,e,zero_add,hv]
end Prisms

namespace Prisms
open CategoryTheory
open scoped unitInterval
variable {B : Type} [TopologicalSpace B] {b : B} {q : ℕ}
local instance rowT2 (m : ℕ) : T2Space (Δ m) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m+1))).t2Space


abbrev Rows (b : B) (q : ℕ) :=
  {f : C(Δ q × I,B) // (∀ y, f (y,0) = b) ∧ ∀ y z, f (y,1) = f (z,1)}

open Convexity in
def stretch (q : ℕ) : C(I × Δ q, Δ q) where
  toFun z := convexCombPair (R := ℝ) (unitInterval.symm z.1) z.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (.single 0) z.2
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    unfold Function.comp
    refine continuous_pi fun i => ?_
    simp only [unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

def rowPoint (b : B) (q : ℕ) : Rows b q :=
  ⟨ContinuousMap.const _ b,fun _ => rfl,fun _ _ => rfl⟩

def retract (b : B) (q : ℕ) : C(Rows b q, Rows b q) :=
  let g : C(Rows b q × (Δ q × I), B) :=
    ⟨fun z => z.1.val (.single 0,z.2.2),by apply Continuous.eval <;> fun_prop⟩
  ⟨fun f => ⟨g.curry f,fun _ => f.property.1 _,fun _ _ => rfl⟩,
    g.curry.continuous.subtype_mk _⟩

def contraction (b : B) (q : ℕ) :
    (ContinuousMap.const _ (rowPoint b q)).Homotopy (ContinuousMap.id (Rows b q)) := by
  refine ContinuousMap.Homotopy.trans (f₁ := retract b q) ?_ ?_
  · let g : C((I × Rows b q) × (Δ q × I), B) :=
      ⟨fun z => z.1.2.val (.single 0,z.1.1*z.2.2),by
        apply Continuous.eval
        · fun_prop
        · apply continuous_const.prodMk
          apply Continuous.subtype_mk
          change Continuous fun z : (I × Rows b q) × (Δ q × I) => (z.1.1 : ℝ) * (z.2.2 : ℝ)
          fun_prop⟩
    refine ⟨⟨fun z => ⟨g.curry z,?_,fun _ _ => rfl⟩,
      g.curry.continuous.subtype_mk _⟩,?_,?_⟩
    · intro y
      change z.2.val (_,z.1*0) = b
      rw [mul_zero]; exact z.2.property.1 _
    · intro f
      apply Subtype.ext; apply ContinuousMap.ext; intro y
      change f.val (_, (0 : I)*y.2) = b
      rw [zero_mul]; exact f.property.1 _
    · intro f
      apply Subtype.ext; apply ContinuousMap.ext; intro y
      change f.val (_, (1 : I)*y.2) = f.val (.single 0,y.2)
      rw [one_mul]
  · let g : C((I × Rows b q) × (Δ q × I), B) :=
      ⟨fun z => z.1.2.val (stretch q (z.1.1,z.2.1),z.2.2),by apply Continuous.eval <;> fun_prop⟩
    refine ⟨⟨fun z => ⟨g.curry z,fun _ => z.2.property.1 _,fun _ _ => z.2.property.2 _ _⟩,
      g.curry.continuous.subtype_mk _⟩,?_,?_⟩
    · intro f
      apply Subtype.ext; apply ContinuousMap.ext; intro y
      change f.val (stretch q (0,y.1),y.2) = f.val (.single 0,y.2)
      simp [stretch]
    · intro f
      apply Subtype.ext; apply ContinuousMap.ext; intro y
      change f.val (stretch q (1,y.1),y.2) = f.val y
      simp [stretch]

open P202Specs.SingularChains (Simplex simplexEquiv)

def ofRow {p : ℕ} (s : Simplex (TopCat.of (Rows b q)) p) : Cell b p q where
  eval := (ContinuousMap.comp (⟨Subtype.val,continuous_subtype_val⟩ :
    C(Rows b q, C(Δ q × I,B))) (simplexEquiv _ _ s)).uncurry
  start x y := (simplexEquiv _ _ s x).property.1 y
  finish x y z := (simplexEquiv _ _ s x).property.2 y z

def toRow {p : ℕ} (u : Cell b p q) : Simplex (TopCat.of (Rows b q)) p :=
  (simplexEquiv _ _).symm ⟨fun x => ⟨u.eval.curry x,u.start x,u.finish x⟩,
    u.eval.curry.continuous.subtype_mk _⟩

lemma of_to {p : ℕ} (u : Cell b p q) : ofRow (toRow u) = u := by
  apply Cell.ext
  intro x y t
  change (simplexEquiv _ _ (toRow u) x).val (y,t) = _
  rw [toRow,Equiv.apply_symm_apply]
  rfl

lemma to_of {p : ℕ} (s : Simplex (TopCat.of (Rows b q)) p) : toRow (ofRow s) = s := by
  apply (simplexEquiv _ _).injective
  rw [toRow,Equiv.apply_symm_apply]
  rfl

lemma of_face {p : ℕ} (s : Simplex (TopCat.of (Rows b q)) (p+1)) (i : Fin (p+2)) :
    ofRow (P202Specs.SingularChains.face i s) = hface i (ofRow s) := by
  apply Cell.ext
  intro x y t
  change (simplexEquiv _ _ (P202Specs.SingularChains.face i s) x).val (y,t) = _
  rw [P202.SingularChains.simplexEquiv_face]
  rfl
end Prisms

namespace Prisms
open CategoryTheory P202Specs.SingularChains
variable {B : Type} [TopologicalSpace B] {b : B}

lemma swapped_zero (b : B)
    (hz : ∀ (p : ℕ) (a : Simplex (TopCat.of (Rows b p)) 0 → ZMod 2),
      (∀ s : Simplex (TopCat.of (Rows b p)) 1, ∑ i, a (P202Specs.SingularChains.face i s) = 0) →
      ∃ c, ∀ s, a s = c)
    (hs : ∀ (p q : ℕ) (a : Simplex (TopCat.of (Rows b p)) (q+1) → ZMod 2),
      (∀ s : Simplex (TopCat.of (Rows b p)) (q+2), ∑ i, a (P202Specs.SingularChains.face i s) = 0) →
      ∃ f : Simplex (TopCat.of (Rows b p)) q → ZMod 2,
        ∀ s, ∑ i, f (P202Specs.SingularChains.face i s) = a s)
    (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < p+q) :
    Subsingleton ((total b true).pages.E 0 p q) := by
  lift p to ℕ using hp
  lift q to ℕ using hq
  let A := total b true
  change Subsingleton (A.term 2 (p+q) p)
  have he (x : A.term 2 (p+q) p) : x = 0 := by
    obtain ⟨a,ha,rfl⟩ := A.reps x
    rw [A.mk_zero]
    change a ∈ (total b true).Z (p+q) p (p+(2 : ℤ)) at ha
    let y := fun s : Simplex (TopCat.of (Rows b p)) q => (show Co b from a) q p (ofRow s)
    have h : ∀ s : Simplex (TopCat.of (Rows b p)) (q+1),
        ∑ i, y (P202Specs.SingularChains.face i s) = 0 := by
      intro s
      simp only [y,of_face]
      exact row_closed ha (ofRow s)
    cases q with
    | zero =>
      obtain ⟨c,hc⟩ := hz p y h
      apply bottom_row ha c _ (by omega)
      intro u
      simpa only [y,of_to] using hc (toRow u)
    | succ q =>
      obtain ⟨f,hf⟩ := hs p q y h
      apply positive_row ha (fun u => f (toRow u))
      intro u
      have hface' (i : Fin (q+2)) : toRow (hface i u) = P202Specs.SingularChains.face i (toRow u) := by
        simpa only [of_face,of_to] using to_of (P202Specs.SingularChains.face i (toRow u))
      simp only [hface',hf,y,of_to]
  exact ⟨fun x y => (he x).trans (he y).symm⟩

end Prisms
end IndexGeometry.TOP05.UniversalSquareStep

namespace IndexGeometry.TOP05.UniversalSquareStep
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Prisms.RowHomotopy
open CategoryTheory P202Specs.SingularChains P202.SingularChains
abbrev F := ZMod 2
variable {X : TopCat.{0}} {n : ℕ}

lemma sign (i : ℕ) (a : F) : ((-1:ℤ)^i) • a = a := by
  rw [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,show (-1:F) = 1 by decide,
    one_pow,one_mul]

lemma boundary_value (f : Chains F X n →ₗ[F] F) (s : Simplex X (n+1)) :
    f (boundary F F X n (Finsupp.single s 1)) =
      ∑ i, f (Finsupp.single (P202Specs.SingularChains.face i s) 1) := by
  rw [boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,sign]

lemma closed_value (a : Simplex X n → F)
    (ha : ∀ s : Simplex X (n+1), ∑ i, a (P202Specs.SingularChains.face i s) = 0)
    (z : Chains F X (n+1)) :
    Finsupp.lift F F _ a (boundary F F X n z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | single s r =>
    rcases (show ∀ v : F, v = 0 ∨ v = 1 by decide) r with rfl|rfl
    · simp
    · rw [boundary_value]
      simpa using ha s

def constMap (x : X) : X ⟶ X := TopCat.ofHom (ContinuousMap.const X x)
def constSimplex (x : X) (n : ℕ) := (simplexEquiv X n).symm (ContinuousMap.const _ x)

lemma const_face (x : X) (i : Fin (n+2)) :
    P202Specs.SingularChains.face i (constSimplex x (n+1)) = constSimplex x n := by
  apply (simplexEquiv X n).injective
  rw [simplexEquiv_face,constSimplex,constSimplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

lemma const_value (x : X) (s : Simplex X n) :
    ((chainMap F F (constMap x)).f n).hom (Finsupp.single s 1) =
      Finsupp.single (constSimplex x n) 1 := by
  rw [chainMap_single]
  apply congrArg (fun t : Simplex X n => Finsupp.single t (1:F))
  apply (simplexEquiv X n).injective
  rw [simplexEquiv_postcomp,constSimplex,Equiv.apply_symm_apply]
  rfl

variable {x : X} (H : TopCat.Homotopy (constMap x) (𝟙 X))
include H in
lemma hom_value (a : Simplex X n → F)
    (ha : ∀ s : Simplex X (n+1), ∑ i, a (P202Specs.SingularChains.face i s) = 0)
    (s : Simplex X n) :
    a s = Finsupp.lift F F _ a ((dNext n (P202.PrismHomotopy.chainPrism F F H).hom).hom
      (Finsupp.single s 1)) + a (constSimplex x n) := by
  let T := P202.PrismHomotopy.chainPrism F F H
  have eq := T.comm n
  conv at eq => lhs; rw [chainMap_id]
  rw [prevD_eq _ (j' := n+1) (by rfl)] at eq
  have e := congrArg (fun f => (Finsupp.lift F F _ a) (ModuleCat.Hom.hom f (Finsupp.single s 1))) eq
  let z := Finsupp.single s (1:F)
  let L := Finsupp.lift F F _ a
  change L z = L (((dNext n T.hom).hom z +
    boundary F F X n ((T.hom n (n+1)).hom z)) +
    ((chainMap F F (constMap x)).f n).hom z) at e
  unfold z L at e
  rw [map_add,map_add,closed_value a ha,add_zero,const_value] at e
  simpa using e

include H in
lemma zero_value (a : Simplex X 0 → F)
    (ha : ∀ s : Simplex X 1, ∑ i, a (P202Specs.SingularChains.face i s) = 0) :
    ∃ c, ∀ s, a s = c := by
  refine ⟨a (constSimplex x 0),fun s => ?_⟩
  have h := hom_value H a ha s
  rw [dNext_eq_zero _ 0 (by simp)] at h
  simpa using h

include H in
lemma positive_value (a : Simplex X (n+1) → F)
    (ha : ∀ s : Simplex X (n+2), ∑ i, a (P202Specs.SingularChains.face i s) = 0) :
    ∃ f : Simplex X n → F, ∀ s, ∑ i, f (P202Specs.SingularChains.face i s) = a s := by
  let T := P202.PrismHomotopy.chainPrism F F H
  let L : Chains F X n →ₗ[F] F :=
    (Finsupp.lift F F _ a).comp (T.hom n (n+1)).hom
  let c := a (constSimplex x (n+1))
  have hc : (∑ _ : Fin (n+2), c) = c := by
    have h := ha (constSimplex x (n+2))
    simp only [const_face] at h
    rw [Fin.sum_univ_succ] at h
    exact add_left_cancel (h.trans (Prisms.cancel c).symm)
  refine ⟨fun s => L (Finsupp.single s 1) + c,fun s => ?_⟩
  rw [Finset.sum_add_distrib,hc,← boundary_value]
  have h := hom_value H a ha s
  rw [dNext_eq _ (i' := n) (by rfl)] at h
  exact h.symm
end Prisms.RowHomotopy

namespace Prisms
open CategoryTheory
variable {B : Type} [TopologicalSpace B]

theorem acyclic (b : B) : (total b false).Acyclic := by
  have H (p : ℕ) : TopCat.Homotopy
      (RowHomotopy.constMap (X := TopCat.of (Rows b p)) (rowPoint b p)) (𝟙 _) :=
    contraction b p
  have h := (total b true).acyclic_of_second (swapped_zero b
    (fun p => RowHomotopy.zero_value (H p))
    (fun p q => RowHomotopy.positive_value (n := q) (H p)))
  intro t ht
  change ∀ x ∈ pieces b false 0 t, D b x = 0 → ∃ y ∈ pieces b false 0 (t-1), D b y = x
  rw [full_same,full_same]
  exact h t ht

theorem convergence (b : B) (p q : ℤ) (hne : p ≠ 0 ∨ q ≠ 0) :
    ∃ k : ℕ, ∀ r ≥ k, Subsingleton ((total b false).pages.E r p q) :=
  (total b false).convergence (acyclic b) p q hne

end Prisms
end IndexGeometry.TOP05.UniversalSquareStep

namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms
open CategoryTheory SimplexCategory
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {B : Type} [TopologicalSpace B] {b : B} {p q n m : ℕ}

theorem cup_add_left (x y z : Co b) : cup (x+y) z = cup x z + cup y z := by
  funext p q u
  simp only [cup, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem cup_add_right (x y z : Co b) : cup x (y+z) = cup x y + cup x z := by
  funext p q u
  simp only [cup, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cup_smul_left (c : ZMod 2) (x y : Co b) : cup (c • x) y = c • cup x y := by
  funext p q u
  simp only [cup, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem cup_smul_right (c : ZMod 2) (x y : Co b) : cup x (c • y) = c • cup x y := by
  funext p q u
  simp only [cup, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cup_mem {i j t s : ℤ} {x y : Co b} (hx : x ∈ pieces b false i t)
    (hy : y ∈ pieces b false j s) : cup x y ∈ pieces b false (i+j) (t+s) := by
  intro p q u h
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have h₁ := hx _ _ _ (left_ne_zero_of_mul hc)
  have h₂ := hy _ _ _ (right_ne_zero_of_mul hc)
  simp only [Bool.false_eq_true, ite_false] at *
  constructor <;> omega

lemma realize_id (x : Δ n) : realize (𝟙 ⦋n⦌) x = x := by
  unfold realize
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma realize_comp (f : SMap m n) (g : SMap n p) (x : Δ m) :
    realize (f ≫ g) x = realize g (realize f x) := by
  unfold realize
  rw [Functor.map_comp]
  rfl

lemma rect_id (u : Cell b p q) : rect u (𝟙 _) (𝟙 _) = u := by
  apply Cell.ext
  intro x y t
  change u.eval (realize (𝟙 _) x, realize (𝟙 _) y,t) = _
  rw [realize_id,realize_id]

lemma rect_comp {a c : ℕ} (u : Cell b p q) (f : SMap m p) (g : SMap n q)
    (r : SMap a m) (s : SMap c n) :
    rect (rect u f g) r s = rect u (r ≫ f) (s ≫ g) := by
  apply Cell.ext
  intro x y t
  change _ = u.eval (realize (r ≫ f) x,realize (s ≫ g) y,t)
  rw [realize_comp,realize_comp]
  rfl

lemma back_zero : back (0 : Fin (p+1)) = 𝟙 ⦋p⦌ := by
  ext i
  simp [back,seg]

lemma front_last : front (Fin.last p) = 𝟙 ⦋p⦌ := by
  ext i
  simp [front,seg]

lemma one_zero (u : Cell b p q) (h : p ≠ 0 ∨ q ≠ 0) : one b p q u = 0 := by
  cases p <;> cases q <;> simp [one,atCell] at *

theorem one_cup (x : Co b) : cup (one b) x = x := by
  funext p q u
  unfold cup
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · rw [back_zero,back_zero,rect_id]
      exact one_mul _
    · intro j _ hj
      rw [one_zero _ (Or.inr (by exact fun e => hj (Fin.ext e))),zero_mul]
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by rw [one_zero _ (Or.inl (by exact fun e => hi (Fin.ext e))),zero_mul]

theorem cup_one (x : Co b) : cup x (one b) = x := by
  funext p q u
  unfold cup
  rw [Finset.sum_eq_single_of_mem (Fin.last p) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (Fin.last q) (Finset.mem_univ _)]
    · rw [front_last,front_last,rect_id]
      have e {i j : ℕ} (v : Cell b i j) (hi : i = 0) (hj : j = 0) : one b i j v = 1 := by
        subst i j
        rfl
      rw [e _ (by simp) (by simp),mul_one]
      rfl
    · intro j _ hj
      rw [one_zero _ (Or.inr (by exact fun e => hj (Fin.ext (show j.val = q by omega)))),mul_zero]
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by rw [one_zero _ (Or.inl (by exact fun e => hi (Fin.ext (show i.val = p by omega)))),mul_zero]

lemma eval_eq (x : Co b) (u : Cell b p q) {i j k l : ℕ}
    (f : SMap i p) (g : SMap j q) (r : SMap k p) (s : SMap l q)
    (hi : i = k) (hj : j = l)
    (hf : ∀ a c, a.val = c.val → (f.toOrderHom a).val = (r.toOrderHom c).val)
    (hg : ∀ a c, a.val = c.val → (g.toOrderHom a).val = (s.toOrderHom c).val) :
    x _ _ (rect u f g) = x _ _ (rect u r s) := by
  subst k l
  have e : f = r := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => Fin.ext (hf a a rfl)))
  have d : g = s := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => Fin.ext (hg a a rfl)))
  rw [e,d]

abbrev LCut (n : ℕ) := Σ i : Fin (n+1), Fin (i.val+1)
abbrev RCut (n : ℕ) := Σ i : Fin (n+1), Fin (n-i.val+1)
/-- Change from cutting the front segment again to cutting the back segment. -/
def cuts (n : ℕ) : LCut n ≃ RCut n where
  toFun := fun ⟨i,j⟩ => ⟨⟨j.val,by omega⟩,⟨i.val-j.val,by dsimp; omega⟩⟩
  invFun := fun ⟨i,j⟩ => ⟨⟨i.val+j.val,by omega⟩,⟨i.val,by dsimp; omega⟩⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    change j < i+1 at hj
    simp [Nat.add_sub_of_le (show j ≤ i by omega)]
    exact (show ∀ {n m : ℕ} (e : n = m) {a : j < n} {b : j < m}, HEq (Fin.mk j a) (Fin.mk j b) from by rintro _ _ rfl _ _; rfl) (by simp [Nat.add_sub_of_le (show j ≤ i by omega)])
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    simp


lemma regroup {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → Type} {C : κ → Type}
    [∀ i, Fintype (A i)] [∀ j, Fintype (C j)]
    (f : ∀ i j, A i → C j → ZMod 2) :
    (∑ i, ∑ j, ∑ a, ∑ c, f i j a c) =
    ∑ a : Sigma A, ∑ c : Sigma C, f a.1 c.1 a.2 c.2 := by
  simp only [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem cup_assoc (x y z : Co b) : cup (cup x y) z = cup x (cup y z) := by
  funext p q u
  simp only [cup,Finset.sum_mul,Finset.mul_sum,rect_comp,mul_assoc]
  rw [regroup,regroup]
  apply Fintype.sum_equiv (cuts p)
  rintro ⟨i,a⟩
  apply Fintype.sum_equiv (cuts q)
  rintro ⟨j,c⟩
  dsimp only [cuts,Equiv.coe_fn_mk]
  congr 1
  · apply eval_eq <;> first | omega | (intro l r e; simp [front,seg]; omega)
  congr 1
  · apply eval_eq <;> first | omega | (intro l r e; simp [front,back,seg]; omega)
  apply eval_eq <;> first | omega | (intro l r e; simp [back,seg]; omega)

/-- Evaluate in one simplex direction, holding the other rectangle edge fixed. -/
abbrev Values (p : ℕ) := ∀ i, SMap i p → ZMod 2

def cob (x : Values p) (i : ℕ) (g : SMap i p) : ZMod 2 := match i,g with
  | 0, _ => 0
  | m+1, f => ∑ j, x m (δ j ≫ f)

lemma seg_len (x : Values p) (a i j : ℕ) (hi : a+i ≤ p) (e : i = j) :
    x i (seg a i p hi) = x j (seg a j p (by omega)) := by subst j; rfl

lemma split_faces (f : Fin (n+2) → ZMod 2) (a c : ℕ) (h : a+c = n)
    (g : Fin (a+1) → ZMod 2) (k : Fin (c+1) → ZMod 2)
    (hg : ∀ i j, i.val = j.val → f i = g j)
    (hk : ∀ i j, i.val = a+1+j.val → f i = k j) :
    ∑ i, f i = (∑ j, g j) + ∑ j, k j := by
  let e := finCongr (by omega : (a+1)+(c+1) = n+2)
  rw [← Equiv.sum_comp e f,Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => hg _ j rfl)
    (Finset.sum_congr rfl fun j _ => hk _ j rfl)

/-- For a fixed split, the last front face and the first back face coincide.
They cancel over ZMod 2. The other faces partition the full boundary. -/
lemma cut_faces (x y : Values (n+1)) (i : Fin (n+1)) :
    (∑ d : Fin (n+2), x _ (front i ≫ δ d) * y _ (back i ≫ δ d)) =
    cob x _ (front i.succ) * y _ (back i.succ) +
    x _ (front i.castSucc) * cob y _ (back i.castSucc) := by
  have e : n+1-i.val = n-i.val+1 := by omega
  simp only [front,back,Fin.val_succ,Fin.val_castSucc]
  rw [seg_len y (i.val+1) _ (n-i.val) _ (by omega)]
  rw [seg_len (cob y) i.val _ _ _ e]
  rw [cob,cob,Fin.sum_univ_castSucc (fun j : Fin (i.val+2) => x _ (δ j ≫ seg 0 (i.val+1) (n+1) (by omega))),Fin.sum_univ_succ (fun j : Fin (n-i.val+2) =>
    y _ (δ j ≫ seg i.val (n-i.val+1) (n+1) (by omega)))]
  have he : δ (Fin.last (i.val+1)) ≫ seg 0 (i.val+1) (n+1) (by omega) =
      seg 0 i.val (n+1) (by omega) := by
    ext t
    simp [δ,seg]
  have hf : δ (0 : Fin (n-i.val+2)) ≫ seg i.val (n-i.val+1) (n+1) (by omega) =
      seg (i.val+1) (n-i.val) (n+1) (by omega) := by
    ext t
    simp [δ,seg]
    omega
  have combine (a b c : ZMod 2) : a+b+(b+c) = a+c := by rw [add_assoc,← add_assoc b,cancel,zero_add]
  rw [he,hf,add_mul,mul_add,combine,
    Finset.sum_mul,Finset.mul_sum]
  apply split_faces _ i.val (n-i.val) (by omega)
  · intro d j h
    congr 2 <;> ext t <;> simp [δ,seg,Fin.succAbove] <;> split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  · intro d j h
    congr 2 <;> ext t <;> simp [δ,seg,Fin.succAbove] <;> split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

lemma all_faces (x y : Values (n+1)) :
    (∑ d : Fin (n+2), ∑ i : Fin (n+1), x _ (front i ≫ δ d) * y _ (back i ≫ δ d)) =
    (∑ i : Fin (n+2), cob x _ (front i) * y _ (back i)) +
    ∑ i : Fin (n+2), x _ (front i) * cob y _ (back i) := by
  rw [Finset.sum_comm,Fin.sum_univ_succ (fun i : Fin (n+2) => cob x _ (front i) * y _ (back i)),
    Fin.sum_univ_castSucc (fun i : Fin (n+2) => x _ (front i) * cob y _ (back i))]
  have e : cob y _ (back (Fin.last (n+1))) = 0 := by
    simp only [back,Fin.val_last]
    rw [seg_len (cob y) _ _ 0 _ (by omega)]
    rfl
  rw [e,mul_zero,add_zero,show cob x _ (front (0 : Fin (n+2))) = 0 from rfl,
    zero_mul,zero_add,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => cut_faces x y i

lemma hface_rect (u : Cell b (p+1) q) (d : Fin (p+2)) :
    hface d u = rect u (δ d) (𝟙 _) := by
  apply Cell.ext
  intro x y t
  change _ = u.eval (_,realize (𝟙 _) y,t)
  rw [realize_id]
  rfl

lemma vface_rect (u : Cell b p (q+1)) (d : Fin (q+2)) :
    vface d u = rect u (𝟙 _) (δ d) := by
  apply Cell.ext
  intro x y t
  change _ = u.eval (realize (𝟙 _) x,_,t)
  rw [realize_id]
  rfl

def hval (x : Co b) (u : Cell b p q) (g : SMap m q) : Values p :=
  fun _ f => x _ _ (rect u f g)

def vval (x : Co b) (u : Cell b p q) (f : SMap m p) : Values q :=
  fun _ g => x _ _ (rect u f g)

lemma cob_hval (x : Co b) (u : Cell b p q) (g : SMap m q) :
    cob (hval x u g) = hval (dh x) u g := by
  funext n f
  cases n with
  | zero => rfl
  | succ n => simp only [cob,hval,dh,hface_rect,rect_comp,Category.id_comp]

lemma cob_vval (x : Co b) (u : Cell b p q) (f : SMap m p) :
    cob (vval x u f) = vval (dv x) u f := by
  funext n g
  cases n with
  | zero => rfl
  | succ n => simp only [cob,vval,dv,vface_rect,rect_comp,Category.id_comp]

lemma cup_rev (x y : Co b) (u : Cell b p q) :
    cup x y p q u = ∑ j : Fin (q+1), ∑ i : Fin (p+1),
      x _ _ (rect u (front i) (front j)) * y _ _ (rect u (back i) (back j)) :=
  Finset.sum_comm

lemma dh_cup (x y : Co b) : dh (cup x y) = cup (dh x) y + cup x (dh y) := by
  funext p q u
  cases p with
  | zero => simp [cup,dh]
  | succ p =>
    rw [dh]
    simp only [Pi.add_apply,cup_rev,hface_rect,rect_comp,Category.comp_id]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := all_faces (hval x u (front j)) (hval y u (back j))
    rw [cob_hval,cob_hval] at h
    exact h

lemma dv_cup (x y : Co b) : dv (cup x y) = cup (dv x) y + cup x (dv y) := by
  funext p q u
  cases q with
  | zero => simp [cup,dv]
  | succ q =>
    rw [dv]
    simp only [Pi.add_apply,cup,vface_rect,rect_comp,Category.comp_id]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := all_faces (vval x u (front i)) (vval y u (back i))
    rw [cob_vval,cob_vval] at h
    exact h

theorem D_cup (x y : Co b) : D b (cup x y) = cup (D b x) y + cup x (D b y) := by
  change dh (cup x y) + dv (cup x y) = cup (dh x + dv x) y + cup x (dh y + dv y)
  rw [dh_cup,dv_cup,cup_add_left,cup_add_right,add_add_add_comm]

end IndexGeometry.TOP05.UniversalSquareStep.Prisms
