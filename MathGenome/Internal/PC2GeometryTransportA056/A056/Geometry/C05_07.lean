import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C05_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCellEdges
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolygonArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C05_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeIndex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.LinearCombination

open MeasureTheory Real Module
open scoped RealInnerProductSpace ENNReal
namespace A056.Geometry.C05_07
open GLattice GPolygonArea GCellTiling GCellRadii

private lemma gram (x y z : E 2) :
    (‖x‖^2 * ‖y‖^2 - ⟪x,y⟫^2) * ‖z‖^2 =
    ‖y‖^2 * ⟪x,z⟫^2 - 2 * ⟪x,y⟫ * ⟪x,z⟫ * ⟪y,z⟫ + ‖x‖^2 * ⟪y,z⟫^2 := by
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma project (x y z : E 2) {a : ℝ} (ha : 0 < a)
    (hx : ‖x‖ = a) (hy : ‖y‖ = a) (h : ⟪x,y⟫ = a^2/2) :
    3 * a^2 * ‖z‖^2 = 4 * (⟪x,z⟫^2 - ⟪x,z⟫ * ⟪y,z⟫ + ⟪y,z⟫^2) := by
  have e := gram x y z
  rw [hx,hy,h] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
  linear_combination 4 * e

private lemma covpos (B : E 2 ≃ₗ[ℝ] E 2) : 0 < (covolume B).toReal := by
  rw [covolume_eq_det, ENNReal.toReal_ofReal (abs_nonneg _),
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  exact abs_pos.mpr (B.isUnit_det _ _).ne_zero

private lemma covtri (B : E 2 ≃ₗ[ℝ] E 2) {a : ℝ}
    (hn : ∀ i, ‖columns B i‖ = a) (h : ⟪columns B 0, columns B 1⟫ = a^2/2) :
    (covolume B).toReal = √3 / 2 * a^2 := by
  have g : (covolume B).toReal ^ 2 =
      ‖columns B 0‖^2 * ‖columns B 1‖^2 - ⟪columns B 0, columns B 1⟫^2 := by
    rw [covolume_eq_det, ENNReal.toReal_ofReal (abs_nonneg _), sq_abs,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    change (columns B 0 0 * columns B 1 1 - columns B 1 0 * columns B 0 1)^2 = _
    simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [hn,hn,h] at g
  apply (sq_eq_sq₀ (covpos B).le (by positivity)).mp
  rw [g, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private lemma makeBasis (u v : E 2) {a : ℝ} (ha : 0 < a)
    (hu : ‖u‖ = a) (hv : ‖v‖ = a) (h : ⟪u,v⟫ = a^2/2) :
    ∃ C : E 2 ≃ₗ[ℝ] E 2, columns C 0 = u ∧ columns C 1 = v := by
  have li : LinearIndependent ℝ ![u,v] := by
    rw [Fintype.linearIndependent_iff]
    intro g e i
    rw [Fin.sum_univ_two] at e
    change g 0 • u + g 1 • v = 0 at e
    have p := congrArg (inner ℝ u) e
    have q := congrArg (inner ℝ v) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, hu,hv,real_inner_comm u v,h] at p q
    apply mul_right_cancel₀ (pow_ne_zero 2 ha.ne')
    fin_cases i
    · change g 0 * a^2 = 0 * a^2
      linear_combination 4/3 * p - 2/3 * q
    · change g 1 * a^2 = 0 * a^2
      linear_combination 4/3 * q - 2/3 * p
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [E])
  let d := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine ⟨d.equiv b (Equiv.refl _), ?_, ?_⟩
  · change d.equiv b _ (d 0) = u
    rw [Basis.equiv_apply]
    simp [b]
  · change d.equiv b _ (d 1) = v
    rw [Basis.equiv_apply]
    simp [b]

private lemma edgeSum (B : E 2 ≃ₗ[ℝ] E 2) {x y : E 2} {r : ℝ} (hr : 0 < r)
    (hx : ‖x‖ = r) (hy : ‖y‖ = r) (h : ⟪x,y⟫ = r^2/2)
    (he : IsEdge (voronoiCell (lattice B)) (segment ℝ x y)) :
    x + y ∈ lattice B := by
  obtain ⟨w,hw,hw0,e,_⟩ := GCellEdges.edge_vector B _ he
  have ex := left_mem_segment ℝ x y
  have ey := right_mem_segment ℝ x y
  rw [e] at ex ey
  have p : ⟪x,w⟫ = ‖w‖^2/2 := (real_inner_comm x w).symm.trans ex.2
  have q : ⟪y,w⟫ = ‖w‖^2/2 := (real_inner_comm y w).symm.trans ey.2
  have k := project x y w hr hx hy h
  rw [p,q] at k
  have n : ‖w‖^2 = 3*r^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0))
    linear_combination -k
  have eq : x+y = w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, p,q,n,hx,hy,h]
    ring
  exact eq.symm ▸ hw

private lemma hexVectors (B : E 2 ≃ₗ[ℝ] E 2) {r : ℝ} (hr : 0 < r)
    (hh : RegularHexagon (voronoiCell (lattice B)) r) :
    ∃ u ∈ lattice B, ∃ v ∈ lattice B, ‖u‖ = √3*r ∧ ‖v‖ = √3*r ∧
      ⟪u,v⟫ = (√3*r)^2/2 := by
  obtain ⟨f,c,hf⟩ := hh
  have dots (i : Fin 6) : ⟪f i, f (finRotate 6 i)⟫ = r^2/2 := by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, ← gap, (hf i).2,
      cos_pi_div_three, (hf i).1, (hf _).1]
    ring
  have mem (i : Fin 6) := edgeSum B hr (hf i).1 (hf (finRotate 6 i)).1 (dots i)
    (c.edges.1 (Set.mem_univ i))
  have len (i : Fin 6) : ‖f i + f (finRotate 6 i)‖ = √3*r := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_add_sq_real, dots, (hf i).1, (hf _).1, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have rot : finRotate 6 1 = 2 := by decide
  have d : ⟪f 0, f 1⟫ = r^2/2 := by simpa using dots 0
  have e : ⟪f 1, f 2⟫ = r^2/2 := by simpa [rot] using dots 1
  have k := project (f 0) (f 1) (f 2) hr (hf 0).1 (hf 1).1 d
  rw [(hf 2).1,e] at k
  have ne : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 6) ≠ 2)
    (c.vertices.2.1 (Set.mem_univ _) (Set.mem_univ _) h)
  have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  rw [norm_sub_sq_real, (hf 0).1, (hf 2).1] at hn
  have t : ⟪f 0,f 2⟫ = -(r^2)/2 := by
    apply mul_left_cancel₀ hn.ne'
    linear_combination k / 2
  refine ⟨f 0 + f 1, by simpa using mem 0, f 1 + f 2, by simpa [rot] using mem 1,
    by simpa using len 0, by simpa [rot] using len 1, ?_⟩
  rw [inner_add_left, inner_add_right, inner_add_right, d,t,e,real_inner_self_eq_norm_sq,
    (hf 1).1,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private lemma hexTri (B : E 2 ≃ₗ[ℝ] E 2) {r : ℝ} (hr : 0 < r)
    (hh : RegularHexagon (voronoiCell (lattice B)) r)
    (ha : (covolume B).toReal = 3 * √3 / 2 * r^2) :
    isTriangular (lattice B) (√3*r) := by
  obtain ⟨u,hu,v,hv,nu,nv,d⟩ := hexVectors B hr hh
  have hp : 0 < √3*r := by positivity
  obtain ⟨C,h0,h1⟩ := makeBasis u v hp nu nv d
  have hn : ∀ i, ‖columns C i‖ = √3*r := by
    intro i
    fin_cases i
    · exact h0.symm ▸ nu
    · exact h1.symm ▸ nv
  have hd : ⟪columns C 0,columns C 1⟫ = (√3*r)^2/2 := by rw [h0,h1,d]
  refine ⟨hp,C,?_,hn,hd⟩
  have sub : lattice C ≤ lattice B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact h0.symm ▸ hu
    · exact h1.symm ▸ hv
  have same : (covolume C).toReal = (covolume B).toReal := by
    rw [covtri C hn hd, ha, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have hi := (covolume_index B C sub).2
  rw [hi, ENNReal.toReal_mul, ENNReal.toReal_natCast] at same
  have one : (index (lattice B) (lattice C) : ℝ) = 1 :=
    mul_right_cancel₀ (covpos B).ne' (same.trans (one_mul _).symm)
  have hi1 : index (lattice B) (lattice C) = 1 := by exact_mod_cast one
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp hi1) sub

private lemma strip {p q b : ℝ} (hp : |p| ≤ b) (hq : |q| ≤ b) (hd : |p-q| ≤ b) :
    p^2 - p*q + q^2 ≤ b^2 := by
  have sq {x : ℝ} (h : |x| ≤ b) : x^2 ≤ b^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  by_cases h : p*q ≤ 0
  · linarith [sq hd]
  by_cases k : q*(p-q) ≥ 0
  · linarith [sq hp]
  have m : 0 ≤ p*(q-p) := by
    have e : 0 ≤ p*q * (q*(q-p)) := mul_nonneg (by linarith) (by linarith)
    have hq0 : q ≠ 0 := by intro he; simp [he] at h
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hq0)
    linarith
  linarith [sq hq]

private lemma triCover (B : E 2 ≃ₗ[ℝ] E 2) {a : ℝ} (ht : isTriangular (lattice B) a) :
    ballCovering (lattice B) (a / √3) := by
  obtain ⟨ha,C,hC,hn,hd⟩ := ht
  apply (covering_iff B _ (by positivity)).mpr
  obtain ⟨x,hx,e⟩ := (radius_eq B).1.1
  rw [← e]
  rw [hC] at hx
  have bound (w : E 2) (hw : w ∈ lattice C) (nw : ‖w‖^2 = a^2) :
      |⟪w,x⟫| ≤ a^2/2 := by
    have p := (comparison x w).mp (hx w hw)
    have q := (comparison x (-w)).mp (hx _ ((lattice C).neg_mem hw))
    rw [inner_neg_left, norm_neg, nw] at q
    rw [nw] at p
    exact abs_le.mpr ⟨by linarith, p⟩
  have mem (i : Fin 2) : columns C i ∈ lattice C :=
    Submodule.subset_span (Set.mem_range_self i)
  have b (i : Fin 2) := bound _ (mem i) (by rw [hn])
  have d := bound _ ((lattice C).sub_mem (mem 0) (mem 1)) (by
    rw [norm_sub_sq_real,hn,hn,hd]
    ring)
  rw [inner_sub_left] at d
  have s := strip (b 0) (b 1) d
  have k := project _ _ x ha (hn 0) (hn 1) hd
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  linarith only [s,k]

private lemma meanReal (B : E 2 ≃ₗ[ℝ] E 2) {r : ℝ} (hr : 0 ≤ r) :
    spatialMean B r = ENNReal.ofReal (π * r^2 / (covolume B).toReal) := by
  rw [C05_05.mean B r hr, ENNReal.ofReal_div_of_pos (covpos B),
    ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr,
    ENNReal.ofReal_toReal (by rw [covolume_eq_det]; exact ENNReal.ofReal_ne_top)]
  have w : ω 2 = ENNReal.ofReal π := by
    unfold ω euclideanVolume
    rw [EuclideanSpace.volume_ball_fin_two]
    simp
  rw [w]

private lemma densityEq (B : E 2 ≃ₗ[ℝ] E 2) {r : ℝ} (hr : 0 ≤ r) :
    spatialMean B r = ENNReal.ofReal (2 * π / (3 * √3)) ↔
    (covolume B).toReal = 3 * √3 / 2 * r^2 := by
  have h := covpos B
  rw [meanReal B hr, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity),
    div_eq_div_iff h.ne' (by positivity)]
  constructor
  · intro e
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linear_combination -e / 2
  · intro e
    rw [e]
    ring

theorem attain (B : E 2 ≃ₗ[ℝ] E 2) (a : ℝ) (ht : isTriangular (lattice B) a) :
    ballCovering (lattice B) (a / √3) ∧
    spatialMean B (a / √3) = ENNReal.ofReal (2 * π / (3 * √3)) := by
  refine ⟨triCover B ht, ?_⟩
  obtain ⟨ha,C,hC,hn,hd⟩ := ht
  apply (densityEq B (by positivity)).mpr
  rw [covolume_congr B C hC, covtri C hn hd,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem optimal (B : E 2 ≃ₗ[ℝ] E 2) (r : ℝ) (hr : 0 ≤ r)
    (hc : ballCovering (lattice B) r) :
    ENNReal.ofReal (2 * π / (3 * √3)) ≤ spatialMean B r ∧
    (spatialMean B r = ENNReal.ofReal (2 * π / (3 * √3)) ↔
      ∃ a : ℝ, isTriangular (lattice B) a ∧ r = a / √3) := by
  have rad := (covering_iff B r hr).mp hc
  obtain ⟨hp,_,_,hi⟩ := shape B
  have ar := GPolygonArea.area _ r hp hi (GCellEdges.six_edges B).2
    (fun x hx => ((radius_eq B).1.2 ⟨x,hx,rfl⟩).trans rad)
  have vol : volume.real (voronoiCell (lattice B)) = (covolume B).toReal :=
    congrArg ENNReal.toReal (volume_eq B)
  rw [vol] at ar
  have h := covpos B
  constructor
  · rw [meanReal B hr]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ (by positivity) h]
    linarith only [mul_le_mul_of_nonneg_left ar.1 Real.pi_pos.le]
  constructor
  · intro eq
    have he := (densityEq B hr).mp eq
    have pos : 0 < r := hr.lt_of_ne (by
      intro z
      rw [← z] at he
      simp at he
      exact h.ne' he)
    refine ⟨√3*r,hexTri B pos (ar.2.mp he) he,?_⟩
    field_simp
  · rintro ⟨a,ht,rfl⟩
    exact (attain B a ht).2

end A056.Geometry.C05_07
