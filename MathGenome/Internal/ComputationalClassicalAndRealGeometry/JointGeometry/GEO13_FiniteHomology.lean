import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FiniteHomology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Collars
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RetractFinite
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EuclideanRetraction
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Pi.Interval
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.OrdinaryHomologyAxioms
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace JointGeometry.FiniteHomology

open Set Metric CategoryTheory CategoryTheory.Limits
open scoped BigOperators
open JointGeometry.Smooth JointGeometry.RetractFinite.Specs
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean)
open Specs.JointGeometry.GEO13_FiniteHomology

universe u v

noncomputable section

private def gridCube {d : ℕ} {e : ℝ} (he : 0 < e) (k : Fin d → ℤ) : Cube d where
  lower i := e * (k i : ℝ)
  upper i := e * ((k i : ℝ) + 1)
  lower_le_upper i := mul_le_mul_of_nonneg_left (by linarith) he.le

private theorem gridCube_commonFace {d : ℕ} {e : ℝ} (he : 0 < e) (k l : Fin d → ℤ) :
    Disjoint (gridCube he k).carrier (gridCube he l).carrier ∨
      ∃ C : Cube d, C.IsFace (gridCube he k) ∧ C.IsFace (gridCube he l) ∧
        C.carrier = (gridCube he k).carrier ∩ (gridCube he l).carrier := by
  classical
  rw [or_iff_not_imp_left]
  intro h
  obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp h
  let A := gridCube he k
  let B := gridCube he l
  let C : Cube d :=
    ⟨fun i => max (A.lower i) (B.lower i), fun i => min (A.upper i) (B.upper i),
      fun i => le_trans (max_le (hx.1 i) (hy.1 i)) (le_min (hx.2 i) (hy.2 i))⟩
  have face (a b : Fin d → ℤ)
      (ha : x ∈ (gridCube he a).carrier) (hb : x ∈ (gridCube he b).carrier) (i : Fin d) :
      let lo := max ((gridCube he a).lower i) ((gridCube he b).lower i)
      let hi := min ((gridCube he a).upper i) ((gridCube he b).upper i)
      (lo = (gridCube he a).lower i ∧ hi = (gridCube he a).upper i) ∨
        (lo = (gridCube he a).lower i ∧ hi = (gridCube he a).lower i) ∨
        (lo = (gridCube he a).upper i ∧ hi = (gridCube he a).upper i) := by
    have hab : (gridCube he a).lower i ≤ (gridCube he b).upper i :=
      (ha.1 i).trans (hb.2 i)
    have hba : (gridCube he b).lower i ≤ (gridCube he a).upper i :=
      (hb.1 i).trans (ha.2 i)
    change e * (a i : ℝ) ≤ e * ((b i : ℝ) + 1) at hab
    change e * (b i : ℝ) ≤ e * ((a i : ℝ) + 1) at hba
    have h₁ : a i ≤ b i + 1 := by
      exact_mod_cast (le_of_mul_le_mul_left hab he)
    have h₂ : b i ≤ a i + 1 := by
      exact_mod_cast (le_of_mul_le_mul_left hba he)
    have hcases : a i = b i ∨ a i = b i + 1 ∨ b i = a i + 1 := by omega
    simp only [gridCube]
    rcases hcases with h | h | h
    · rw [h, max_self, min_self]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [h, Int.cast_add, Int.cast_one]
      have h₃ : e * (b i : ℝ) ≤ e * ((b i : ℝ) + 1) := by gcongr; linarith
      have h₄ : e * ((b i : ℝ) + 1) ≤ e * ((b i : ℝ) + 1 + 1) := by gcongr; linarith
      rw [max_eq_left h₃, min_eq_right h₄]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [h, Int.cast_add, Int.cast_one]
      have h₃ : e * (a i : ℝ) ≤ e * ((a i : ℝ) + 1) := by gcongr; linarith
      have h₄ : e * ((a i : ℝ) + 1) ≤ e * ((a i : ℝ) + 1 + 1) := by gcongr; linarith
      rw [max_eq_right h₃, min_eq_left h₄]
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨C, fun i => face k l hx hy i, fun i => ?_, ?_⟩
  · simpa only [C, A, B, max_comm, min_comm] using face l k hy hx i
  · ext y
    constructor
    · intro hy
      exact ⟨⟨fun i => (le_max_left _ _).trans (hy.1 i),
          fun i => (hy.2 i).trans (min_le_left _ _)⟩,
        ⟨fun i => (le_max_right _ _).trans (hy.1 i),
          fun i => (hy.2 i).trans (min_le_right _ _)⟩⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun i => max_le (ha.1 i) (hb.1 i), fun i => le_min (ha.2 i) (hb.2 i)⟩

private theorem gridCube_dist {d : ℕ} {e : ℝ} (he : 0 < e) {k : Fin d → ℤ}
    {x y : Euclidean d} (hx : x ∈ (gridCube he k).carrier)
    (hy : y ∈ (gridCube he k).carrier) : dist x y ≤ e := by
  apply (dist_pi_le_iff he.le).mpr
  intro i
  rw [Real.dist_eq, abs_le]
  have hxl := hx.1 i
  have hxu := hx.2 i
  have hyl := hy.1 i
  have hyu := hy.2 i
  dsimp [gridCube] at hxl hxu hyl hyu
  constructor <;> linarith

private theorem cubicalNeighborhood {d : ℕ} {Q U : Set (Euclidean d)}
    (hQ : IsCompact Q) (hU : IsOpen U) (hQU : Q ⊆ U) :
    ∃ K : CubicalComplex d, Q ⊆ K.carrier ∧ K.carrier ⊆ U := by
  classical
  obtain ⟨δ, hδ, hδU⟩ := hQ.exists_thickening_subset_open hU hQU
  let e := δ / 2
  have he : 0 < e := half_pos hδ
  obtain ⟨R, hR, hQR⟩ := hQ.isBounded.subset_ball_lt 0 (0 : Euclidean d)
  obtain ⟨N, hN⟩ := exists_nat_gt (R / e + 1)
  have hRNe : R + e < (N : ℝ) * e := by
    have hn : R / e < (N : ℝ) - 1 := by linarith
    have hn' := (div_lt_iff₀ he).mp hn
    linarith
  let I : Finset (Fin d → ℤ) := Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))
  let J := I.filter (fun k => ((gridCube he k).carrier ∩ Q).Nonempty)
  let K : CubicalComplex d :=
    ⟨J.image (gridCube he), by
      intro A hA B hB
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      exact gridCube_commonFace he a b⟩
  refine ⟨K, ?_, ?_⟩
  · intro x hx
    let k : Fin d → ℤ := fun i => ⌊x i / e⌋
    have hxk : x ∈ (gridCube he k).carrier := by
      constructor
      · intro i
        exact (mul_comm _ _).trans_le ((le_div_iff₀ he).mp (Int.floor_le _))
      · intro i
        exact ((div_lt_iff₀ he).mp (Int.lt_floor_add_one _)).le.trans_eq (mul_comm _ _)
    have hkI : k ∈ I := by
      refine Finset.mem_Icc.mpr ⟨fun i => ?_, fun i => ?_⟩
      all_goals
        have hxi := (dist_pi_lt_iff hR).mp (hQR hx) i
        change dist (x i) 0 < R at hxi
        rw [Real.dist_eq, sub_zero, abs_lt] at hxi
        have hlo := hxk.1 i
        have hhi := hxk.2 i
        dsimp [gridCube] at hlo hhi
      · have hbound : e * (-(N : ℝ)) ≤ e * (k i : ℝ) := by linarith
        exact_mod_cast (le_of_mul_le_mul_left hbound he)
      · have hbound : e * (k i : ℝ) ≤ e * (N : ℝ) := by linarith
        exact_mod_cast (le_of_mul_le_mul_left hbound he)
    exact ⟨gridCube he k, Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨hkI, x, hxk, hx⟩, rfl⟩, hxk⟩
  · rintro x ⟨_, hC, hx⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨y, hy, hyQ⟩ := (Finset.mem_filter.mp hk).2
    exact hδU (mem_thickening_iff.mpr
      ⟨y, hyQ, (gridCube_dist he hx hy).trans_lt (half_lt_self hδ)⟩)

private theorem compactManifoldCubicalRetract {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] [CompactSpace M] (S : Manifold n a M) :
    ∃ (d : ℕ) (K : CubicalComplex d) (s : C(M, K.carrier)) (r : C(K.carrier, M)),
      Function.LeftInverse r s := by
  obtain ⟨_, _, T, hT, _, hCopy, _, _, _⟩ := JointGeometry.Collars.smoothDoubleExists S
  obtain ⟨p, hp, hpCopy⟩ := JointGeometry.Collars.doubleRetraction S
  obtain ⟨_, j, _, hj, _, _, _, H, _, _, _, _, _, U, hU, hQU, R, hR, hFix, _⟩ :=
    Geo06.EuclideanRetraction.exists_euclidean_retraction.{u,0,0} T hT.2
  obtain ⟨K, hQK, hKU⟩ := cubicalNeighborhood (isCompact_range
    (continuous_iff_continuousAt.mpr fun x => (hj.2 x).1)) hU hQU
  let s : C(M, K.carrier) :=
    ⟨fun x => ⟨(H (Specs.Geo06.CollarDouble.copy S true x)).val,
      hQK (H (Specs.Geo06.CollarDouble.copy S true x)).property⟩,
      (continuous_subtype_val.comp (H.continuous.comp (hCopy true).continuous)).subtype_mk _⟩
  let r : C(K.carrier, M) :=
    ⟨fun x => p (H.symm (R ⟨x.val, hKU x.property⟩)),
      hp.comp (H.symm.continuous.comp ((continuous_iff_continuousAt.mpr
        fun x => (hR x).1).comp (continuous_subtype_val.subtype_mk _)))⟩
  refine ⟨_, K, s, r, fun x => ?_⟩
  change p (H.symm (R ⟨(H (Specs.Geo06.CollarDouble.copy S true x)).val, _⟩)) = x
  rw [hFix, H.symm_apply_apply]
  exact hpCopy true x

theorem manifoldFiniteHomology : manifoldFiniteHomologyType.{u,v} := by
  intro F _ n a M _ _ S
  obtain ⟨_, K, s, r, h⟩ := compactManifoldCubicalRetract S
  exact JointGeometry.RetractFinite.fieldFinite F K (TopCat.of M) s r h

theorem manifoldEulerEq : manifoldEulerEqType.{u} := by
  intro n a M _ _ S
  obtain ⟨_, K, s, r, h⟩ := compactManifoldCubicalRetract S
  exact JointGeometry.RetractFinite.euler_eq K (TopCat.of M) s r h

private abbrev pieceSpace (A : FiniteManifold.{u}) (i : ULift.{u} (Fin A.count)) :
    TopCat.{u} := TopCat.of (A.Piece i.down)

private def finiteManifoldHomologyIso (F : Type v) [Field F] (A : FiniteManifold.{u})
    (n : ℤ) :
    ModuleCat.of F (DirectSum (ULift.{u} (Fin A.count))
      (fun i => Homology.H F (pieceSpace A i) n)) ≅ Homology.H F (TopCat.of A.Carrier) n := by
  classical
  let e : (Σ i : ULift.{u} (Fin A.count), A.Piece i.down) ≃ₜ A.Carrier :=
    { toFun := fun x => ⟨x.1.down, x.2⟩
      invFun := fun x => ⟨ULift.up x.1, x.2⟩
      left_inv := fun ⟨⟨_⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      continuous_toFun := continuous_sigma fun _ => continuous_sigmaMk
      continuous_invFun := continuous_sigma fun i =>
        continuous_sigmaMk (σ := fun j : ULift.{u} (Fin A.count) => A.Piece j.down)
          (i := ULift.up i) }
  exact P202.OrdinaryHomologyAxioms.homologyDirectSumIso (pieceSpace A) F F n ≪≫
    (Homology.homologyFunctor F n).mapIso (TopCat.isoOfHomeo e)

private theorem finiteManifoldEulerSum (F : Type v) [Field F] (A : FiniteManifold.{u})
    (h : ∀ i : ULift.{u} (Fin A.count), FieldFinite F (pieceSpace A i)) :
    ∃ hA : FieldFinite F (TopCat.of A.Carrier),
      Homology.ordinaryEuler F (TopCat.of A.Carrier) hA =
        ∑ i, Homology.ordinaryEuler F (pieceSpace A i) (h i) := by
  classical
  choose N hN using fun i => (h i).2
  let cutoff := Finset.univ.sup N
  have hPieceZero (i : ULift.{u} (Fin A.count)) (n : ℕ) (hn : cutoff ≤ n) :
      IsZero (Homology.H F (pieceSpace A i) (n : ℤ)) :=
    hN i n ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn)
  have hAZero (n : ℕ) (hn : cutoff ≤ n) :
      IsZero (Homology.H F (TopCat.of A.Carrier) (n : ℤ)) := by
    let inst (i : ULift.{u} (Fin A.count)) :=
      ModuleCat.subsingleton_of_isZero (hPieceZero i n hn)
    exact (ModuleCat.isZero_of_subsingleton _).of_iso
      (finiteManifoldHomologyIso F A n).symm
  let hA : FieldFinite F (TopCat.of A.Carrier) :=
    ⟨fun n => by
      let inst (i : ULift.{u} (Fin A.count)) := (h i).1 n
      exact Module.Finite.equiv (finiteManifoldHomologyIso F A n).toLinearEquiv,
      cutoff, hAZero⟩
  refine ⟨hA, ?_⟩
  have hRank (n : ℕ) :
      Module.finrank F (Homology.H F (TopCat.of A.Carrier) (n : ℤ)) =
        ∑ i, Module.finrank F (Homology.H F (pieceSpace A i) (n : ℤ)) := by
    let inst (i : ULift.{u} (Fin A.count)) := (h i).1 n
    exact (finiteManifoldHomologyIso F A n).toLinearEquiv.finrank_eq.symm.trans
      (Module.finrank_directSum F (fun i => Homology.H F (pieceSpace A i) (n : ℤ)))
  calc
    _ = ∑ n ∈ Finset.range cutoff, (-1 : ℤ)^n *
        (Module.finrank F (Homology.H F (TopCat.of A.Carrier) (n : ℤ)) : ℤ) :=
      Homology.eulerNumber_eq_sum F _ hA cutoff hAZero
    _ = ∑ n ∈ Finset.range cutoff, ∑ i : ULift.{u} (Fin A.count), (-1 : ℤ)^n *
        (Module.finrank F (Homology.H F (pieceSpace A i) (n : ℤ)) : ℤ) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [hRank, Nat.cast_sum, Finset.mul_sum]
    _ = ∑ i : ULift.{u} (Fin A.count), ∑ n ∈ Finset.range cutoff, (-1 : ℤ)^n *
        (Module.finrank F (Homology.H F (pieceSpace A i) (n : ℤ)) : ℤ) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ =>
      (Homology.eulerNumber_eq_sum F _ (h i) cutoff (hPieceZero i)).symm

theorem finiteManifoldFiniteHomology : finiteManifoldFiniteHomologyType.{u,v} := by
  intro F _ A hA
  let inst (i : Fin A.count) := (finiteManifoldCompact A).mp hA i
  exact (finiteManifoldEulerSum F A (fun i => manifoldFiniteHomology F (A.atlas i.down))).choose

theorem finiteManifoldEulerEq : finiteManifoldEulerEqType.{u} := by
  intro A hA
  let inst (i : Fin A.count) := (finiteManifoldCompact A).mp hA i
  have h (i : ULift.{u} (Fin A.count)) := manifoldEulerEq (A.atlas i.down)
  choose hQ h₂ heq using h
  obtain ⟨hQA, hQsum⟩ := finiteManifoldEulerSum ℚ A hQ
  obtain ⟨h₂A, h₂sum⟩ := finiteManifoldEulerSum (ZMod 2) A h₂
  exact ⟨hQA, h₂A, hQsum.trans ((Finset.sum_congr rfl fun i _ => heq i).trans h₂sum.symm)⟩

end

end JointGeometry.FiniteHomology
