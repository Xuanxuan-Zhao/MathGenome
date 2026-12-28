import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGridRows
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Classical
open P202Specs.SingularChains (Simplex)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.CoverComplex.Spec (Tuple intersection delete supported sorted range_sorted)
open private alternating alternating_face_sum alternating_increasing from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

namespace JointTopology.Bundles.Cover
open JointTopology.LocalSystems (System Fiber inside)
open JointTopology.BCoverGrid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u v w z
variable {ι : Type z} [LinearOrder ι] {p q : ℕ}

section
variable {M : Type v} [AddCommGroup M]
open TrivSqZeroExt (inrHom sndHom)
local instance : Module ℤᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite ℤ).symm.toRingHom
local instance : IsCentralScalar ℤ M := ⟨fun _ _ => rfl⟩

/-- Use the additive summand M of ℤ ⋉ M to apply the permutation identity
for commutative rings without requiring a multiplication on the fiber. -/
private def alt (c : Tuple ι p → M) (b : Fin (p+1) → ι) : M :=
  sndHom ℤ M (alternating (fun t => inrHom ℤ M (c t)) b)

private lemma increasing (c : Tuple ι p → M) (t : Tuple ι p) : alt c t = c t := by
  rw [alt, alternating_increasing]
  rfl

private lemma alt_zero (c : Tuple ι p → M) (b : Fin (p+1) → ι)
    (h : ∀ hb : Function.Injective b, c (sorted b hb) = 0) : alt c b = 0 := by
  unfold alt alternating
  split
  · simp only [h, map_zero, smul_zero, map_zero]
  · rw [map_zero]

private lemma faces (c : Tuple ι p → M) (b : Fin (p+2) → ι) :
    (∑ i : Fin (p+2), (-1 : ℤ)^i.val • alt c (b ∘ i.succAbove)) =
      alt (fun t => ∑ i : Fin (p+2), (-1 : ℤ)^i.val • c (delete t i)) b := by
  have h := congrArg (sndHom ℤ M)
    (alternating_face_sum (fun t => inrHom ℤ M (c t)) b)
  simp only [alt, map_sum, map_zsmul] at h ⊢
  exact h
end

variable {R : Type u} [CommRing R] {P : Pair.{w}} {L : System.{u,v} R P.space}
  {U : OpenCover P.space ι}

private def pick (s : Coord (smallFamily U) q) :
    {i // supported (U.sets i) s.val} :=
  let S := {i | supported (U.sets i) s.val}
  if h : ∃ i, IsLeast S i then ⟨h.choose, h.choose_spec.1⟩
  else ⟨Classical.choose s.property, Classical.choose_spec s.property⟩

private def small (t : Tuple ι p) (s : Coord (patch P (intersection U t)) q) :
    Coord (smallFamily U) q :=
  ⟨s.val, t 0, fun _ hx => Set.mem_iInter.mp (s.property hx) 0⟩

private def valAt (a : C L U p q) (s : Simplex P.space q) (t : Tuple ι p) : Fiber L s :=
  if h : supported (intersection U t) s then (a t).val ⟨s,h⟩ else 0

private lemma valAt_eq (a : C L U p q) (t : Tuple ι p) (s : Coord (patch P (intersection U t)) q) :
    valAt a s.val t = (a t).val s := dite_eq_left s.property

private lemma eval_horizontal (a : C L U p q) (t : Tuple ι (p+1))
    (s : Coord (patch P (intersection U t)) q) :
    (horizontal L U p q a t).val s =
      ∑ j : Fin (p+2), (-1 : ℤ)^j.val • (a (delete t j)).val
        ⟨s.val, fun _ hx => Set.mem_iInter.mpr fun k => Set.mem_iInter.mp (s.property hx)
          (j.succAbove k)⟩ := by
  simp only [horizontal, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, Submodule.coe_sum]
  rfl

private lemma cone (a : C L U p q) (ha : horizontal L U p q a = 0)
    (t : Tuple ι p) (s : Coord (patch P (intersection U t)) q)
    (i : ι) (hi : supported (U.sets i) s.val) :
    (∑ j : Fin (p+1), (-1 : ℤ)^j.val •
      alt (valAt a s.val) (Fin.cons i (t ∘ j.succAbove))) = (a t).val s := by
  let b : Fin (p+2) → ι := Fin.cons i t
  have hb : ∀ j, supported (U.sets (b j)) s.val := by
    refine Fin.cases ?_ (fun j => ?_)
    · simpa [b] using hi
    · simp only [b, Fin.cons_succ]
      exact fun _ hx => Set.mem_iInter.mp (s.property hx) j
  have h := faces (valAt a s.val) b
  rw [alt_zero _ b (by
    intro hinj
    let d := sorted b hinj
    have hd : supported (intersection U d) s.val := by
      intro x hx
      apply Set.mem_iInter.mpr
      intro j
      obtain ⟨k,hk⟩ := (range_sorted b hinj).le (Set.mem_range_self j)
      exact (show supported (U.sets (d j)) s.val by rw [← hk]; exact hb k) hx
    have he := eval_horizontal a d ⟨s.val, hd⟩
    rw [ha] at he
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) he.symm
    congr 1
    exact dite_eq_left (show supported (intersection U (delete d j)) s.val from
      fun _ hx => Set.mem_iInter.mpr fun k => Set.mem_iInter.mp (hd hx) (j.succAbove k))), Fin.sum_univ_succ] at h
  have h0 : b ∘ (0 : Fin (p+2)).succAbove = t := by funext j; simp [b]
  have hj (j : Fin (p+1)) : b ∘ j.succ.succAbove = Fin.cons i (t ∘ j.succAbove) := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k <;> simp [b, Function.comp_def]
  simp only [h0, increasing, valAt_eq, hj, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, Finset.sum_neg_distrib,
    ← sub_eq_add_neg] at h
  exact (sub_eq_zero.mp h).symm

private def pointTuple (i : ι) : Tuple ι 0 :=
  OrderEmbedding.ofStrictMono (fun _ => i)
    (fun x y h => (h.ne (Subsingleton.elim (α := Fin 1) x y)).elim)

private def atPoint (a : C L U 0 q) : relative L (smallFamily U) q :=
  ⟨fun s => (a (pointTuple (pick s).val)).val
    ⟨s.val, fun _ hx => Set.mem_iInter.mpr fun _ => (pick s).property hx⟩,
    fun _ hs => (a _).property _ hs⟩

private def insertPoint (a : C L U (p+1) q) : C L U p q :=
  fun t => ⟨fun s => alt (valAt a s.val) (Fin.cons (pick (small t s)).val t), by
    intro s hs
    apply alt_zero
    intro h
    unfold valAt
    split
    · exact (a _).property _ hs
    · rfl⟩

private lemma atPoint_spec (a : C L U 0 q) (ha : horizontal L U 0 q a = 0) :
    augmentation L U q (atPoint a) = a := by
  funext t
  apply Subtype.ext
  funext s
  let i := pick (small t s)
  have h := cone a ha t s i.val i.property
  have e : Fin.cons i.val (t ∘ (0 : Fin 1).succAbove) = (pointTuple i.val : Fin 1 → ι) := by
    funext j
    rw [Subsingleton.elim (α := Fin 1) j 0, Fin.cons_zero]
    rfl
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, e, increasing] at h
  exact (valAt_eq a (pointTuple i.val) ⟨s.val, fun _ hx =>
    Set.mem_iInter.mpr fun _ => i.property hx⟩).symm.trans h

private lemma insertPoint_spec (a : C L U (p+1) q) (ha : horizontal L U (p+1) q a = 0) :
    horizontal L U p q (insertPoint a) = a := by
  funext t
  apply Subtype.ext
  funext s
  rw [eval_horizontal]
  exact cone a ha t s _ (pick (small t s)).property

theorem exactRows : BGridRows.exactRowsType.{u,v,w,z} := by
  intro R _ P ι _ L U q
  have hd (p : ℕ) : ((grid L U).d p (p+1)).f q =
      ModuleCat.ofHom (horizontal L U p q) := by
    simp [grid, columnMap]
  refine ⟨?_, ?_, fun p => ?_⟩
  · intro a b h
    apply ULift.down_injective
    exact congrArg (atPoint (L := L) (U := U) (q := q)) h
  · intro a
    constructor
    · rw [hd]
      intro ha
      exact ⟨ULift.up (atPoint a), atPoint_spec a ha⟩
    · rintro ⟨b, rfl⟩
      exact congrArg (fun f : (smallComplex L U).X q ⟶ ((grid L U).X 1).X q => f b)
        (augment_zero L U q)
  · rw [hd, hd]
    intro a
    constructor
    · intro ha
      exact ⟨insertPoint a, insertPoint_spec a ha⟩
    · rintro ⟨b, rfl⟩
      exact DFunLike.congr_fun (horizontalSquare L U p q) b

theorem smallToTotalQuasiIso : BGridRows.augmentationType.{u,v,w,z} := by
  intro R _ P ι _ L U
  exact ⟨fun _ => rfl, Geo0702.TotalComparison.rowAugmentation (K := grid L U)
    (augment L U) (smallToTotal L U) (fun _ => rfl) (exactRows L U)⟩

end JointTopology.Bundles.Cover
