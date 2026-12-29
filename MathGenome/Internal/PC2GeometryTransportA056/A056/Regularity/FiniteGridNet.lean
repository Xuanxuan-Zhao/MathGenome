import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralOperations
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FiniteGridNet
import Mathlib.Analysis.Convex.Combination
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace A056.FiniteGridNet
variable {N k : ℕ} {δ : ℝ}

def cube (k : ℕ) (δ : ℝ) : Set (E k) := {x | ∀ i, x i ∈ Icc 0 δ}

lemma subcube : gridShifts k δ ⊆ cube k δ :=
  fun _ h i => ⟨(h i).1.le,(h i).2.le⟩

lemma full (hd : 0 < δ) : FullPolytope (cube k δ) := by
  constructor
  · let f := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap
    let S := Set.pi univ fun _ : Fin k => ({0,δ} : Set ℝ)
    have hs : S.Finite := Set.Finite.pi (fun _ => (finite_singleton δ).insert 0)
    refine ⟨_, hs.image f, ?_⟩
    rw [← f.image_convexHull]
    unfold S
    rw [convexHull_pi]
    simp only [convexHull_pair, segment_eq_Icc hd.le]
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x,fun i _ => hx i,rfl⟩
    · rintro ⟨y,hy,rfl⟩ i
      exact hy i (mem_univ _)
  · have ho : IsOpen (gridShifts k δ) := by
      unfold gridShifts
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    exact ⟨WithLp.toLp 2 (fun _ => δ/2), interior_maximal subcube ho
      (fun i => show δ/2 ∈ Ioo 0 δ from ⟨by linarith,by linarith⟩)⟩

def chart (δ : ℝ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) : E k →ᵃⁱ[ℝ] E N :=
  (AffineIsometryEquiv.vaddConst ℝ (gridVertex δ z)).toAffineIsometry.comp
    (LinearIsometry.piLpExtendByZero 2 ℝ ℝ a).toAffineIsometry

variable (z : Fin N → ℤ) (a : Fin k ↪ Fin N)

lemma free (x : E k) (j : Fin k) :
    chart δ z a x (a j) = x j + gridVertex δ z (a j) := by
  change LinearIsometry.piLpExtendByZero 2 ℝ ℝ a x (a j) + _ = _
  simp [a.injective.extend_apply]

lemma fixed (x : E k) {i : Fin N} (hi : i ∉ range a) :
    chart δ z a x i = gridVertex δ z i := by
  change LinearIsometry.piLpExtendByZero 2 ℝ ℝ a x i + _ = _
  rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hi,zero_add]
  rfl

lemma face : chart δ z a '' cube k δ = gridFace δ z a := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    split
    · rename_i h
      obtain ⟨j,rfl⟩ := h
      rw [free]
      exact ⟨le_add_of_nonneg_left (hy j).1,by linarith [(hy j).2]⟩
    · exact fixed z a _ ‹_›
  · intro hx
    refine ⟨WithLp.toLp 2 (fun j => x (a j) - gridVertex δ z (a j)),?_,?_⟩
    · intro j
      have h := hx (a j)
      rw [ite_eq_left (mem_range_self j)] at h
      exact ⟨sub_nonneg.mpr h.1,sub_le_iff_le_add'.mpr h.2⟩
    · ext i
      by_cases hi : i ∈ range a
      · obtain ⟨j,rfl⟩ := hi
        rw [free]
        exact sub_add_cancel _ _
      · rw [fixed z a _ hi]
        simpa [hi] using (show x i = gridVertex δ z i from by simpa [hi] using hx i).symm

lemma cube_volume (k : ℕ) (δ : ℝ) :
    euclideanVolume k (cube k δ) = ENNReal.ofReal δ ^ k := by
  have he : cube k δ = (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm ⁻¹'
      Icc (fun _ => 0) (fun _ => δ) := by
    ext x
    change (∀ i, 0 ≤ x i ∧ x i ≤ δ) ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ δ)
    exact forall_and
  rw [he, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).measure_preimage_equiv,
    Real.volume_Icc_pi]
  simp

lemma area : H k (gridFace δ z a) = ENNReal.ofReal δ ^ k := by
  rw [← face, H_affineIsometry_image, lebesgueVolume_apply, cube_volume]

lemma tile (hd : 0 < δ) {n m : ℤ} {x : ℝ} (h : x ∈ Ioo (n * δ) (n * δ + δ))
    (g : x ∈ Icc (m * δ) (m * δ + δ)) : n = m := by
  rcases lt_trichotomy n m with lt|eq|gt
  · have H : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt lt
    linarith [mul_le_mul_of_nonneg_right H hd.le,h.2,g.1]
  · exact eq
  · have H : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt gt
    linarith [mul_le_mul_of_nonneg_right H hd.le,h.1,g.2]

lemma unique (hd : 0 < δ) {w : Fin N → ℤ} {b : Fin k ↪ Fin N}
    {y : E k} (hy : y ∈ gridShifts k δ) (hx : chart δ z a y ∈ gridFace δ w b) :
    gridFace δ z a = gridFace δ w b := by
  have step (i : Fin N) (hi : i ∈ range a) : z i = w i ∧ i ∈ range b := by
    obtain ⟨j,rfl⟩ := hi
    have h := hx (a j)
    rw [free] at h
    have t : y j + gridVertex δ z (a j) ∈
        Ioo (gridVertex δ z (a j)) (gridVertex δ z (a j) + δ) :=
      ⟨lt_add_of_pos_left _ (hy j).1, by linarith [(hy j).2]⟩
    split at h
    · exact ⟨tile hd t h,‹_›⟩
    · have e : z (a j) = w (a j) := tile hd t
        (show _ ∈ Icc (gridVertex δ w (a j)) (gridVertex δ w (a j) + δ) from
          ⟨h.ge, h.le.trans (le_add_of_nonneg_right hd.le)⟩)
      change y j + z (a j) * δ = w (a j) * δ at h
      rw [e] at h
      linarith [(hy j).1]
  have r : range a = range b := eq_of_subset_of_ncard_le (fun i hi => (step i hi).2)
    (by rw [ncard_range_of_injective a.injective,ncard_range_of_injective b.injective])
  have e : z = w := by
    funext i
    by_cases hi : i ∈ range a
    · exact (step i hi).1
    have h := hx i
    rw [ite_eq_right (show i ∉ range b by rwa [← r]),fixed z a y hi] at h
    exact_mod_cast (mul_right_cancel₀ hd.ne' (show (z i : ℝ)*δ = w i*δ from h))
  simp only [gridFace,e,r]

lemma overlap (hd : 0 < δ) {w : Fin N → ℤ} {b : Fin k ↪ Fin N}
    (hne : gridFace δ z a ≠ gridFace δ w b) :
    H k (gridFace δ z a ∩ gridFace δ w b) = 0 := by
  have hs : gridFace δ z a ∩ gridFace δ w b ⊆ chart δ z a '' (cube k δ \ gridShifts k δ) := by
    rintro x ⟨h,h'⟩
    rw [← face] at h
    obtain ⟨y,hy,rfl⟩ := h
    exact ⟨y,⟨hy,fun t => hne (unique z a hd t h')⟩,rfl⟩
  have ho : IsOpen (gridShifts k δ) := by
    unfold gridShifts
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  apply measure_mono_null hs
  rw [H_affineIsometry_image, lebesgueVolume_apply, measure_sdiff subcube ho.measurableSet.nullMeasurableSet
    (by rw [gridShifts_volume]; finiteness),cube_volume, gridShifts_volume, tsub_self]

open PolyhedralOperations

def piece (hd : 0 < δ) : Piece N k := ⟨chart δ z a, cube k δ, full hd⟩

lemma cell (hd : 0 < δ) : (piece z a hd).cell = gridFace δ z a := face z a

lemma act (hd : 0 < δ) : (piece z a hd).act = gridFaceCurrent δ z k a := by
  cases k with
  | zero =>
    apply point_eq
    rw [cell]
    ext x
    simp [gridFace, PiLp.ext_iff]
  | succ k =>
    change constantCurrent (m := ((k+1 : ℕ) : ℤ)) ((H _).restrict (piece z a hd).cell)
      (frameVector (piece z a hd).frame) = _
    rw [cell, gridFaceCurrent]
    have he : (piece z a hd).frame =
        (fun j => EuclideanSpace.basisFun (Fin N) ℝ (a j)) := by
      funext j
      change LinearIsometry.piLpExtendByZero 2 ℝ ℝ a (EuclideanSpace.basisFun _ ℝ j) = _
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single,
        LinearIsometry.piLpExtendByZero_apply_single]
    rw [he]

def Cells (N k : ℕ) (δ : ℝ) : Set (Set (E N)) :=
  {S | ∃ (z : Fin N → ℤ) (a : Fin k ↪ Fin N), S = gridFace δ z a}

lemma bounded_cells {K : Set (E N)} (hK : IsChainBox K) (hd : 0 < δ) :
    {S ∈ Cells N k δ | S ⊆ K}.Finite := by
  obtain ⟨l,u,_,rfl⟩ := hK
  let D := {z : Fin N → ℤ | ∀ i, z i ∈ Icc ⌈l i / δ⌉ ⌊u i / δ⌋}
  have hf : D.Finite := Set.Finite.pi' fun i => finite_Icc _ _
  apply ((hf.prod (finite_univ (α := Fin k ↪ Fin N))).image
    (fun p => gridFace δ p.1 p.2)).subset
  rintro S ⟨⟨z,a,rfl⟩,hs⟩
  have hz : gridVertex δ z ∈ gridFace δ z a := by
    intro i
    split
    · exact ⟨le_rfl,le_add_of_nonneg_right hd.le⟩
    · rfl
  exact ⟨(z,a),⟨fun i => ⟨Int.ceil_le.mpr ((div_le_iff₀ hd).mpr (hs hz i).1),
    Int.le_floor.mpr ((le_div_iff₀ hd).mpr (hs hz i).2)⟩,mem_univ _⟩,rfl⟩

lemma span_finite (hd : 0 < δ) {T : Chain N k} (hT : T ∈ cubicalGroup N δ k) :
    ∃ C : Set (Set (E N)), C.Finite ∧ C ⊆ Cells N k δ ∧
      ∀ G : AddSubgroup (Chain N k), (∀ p : Piece N k, p.cell ∈ C → p.act ∈ G) → T ∈ G := by
  unfold cubicalGroup at hT
  induction hT using AddSubgroup.closure_induction with
  | mem T h =>
    obtain ⟨z,a,rfl⟩ := h
    refine ⟨{gridFace δ z a}, finite_singleton _, singleton_subset_iff.mpr ⟨z,a,rfl⟩,?_⟩
    intro G hg
    rw [← act z a hd]
    exact hg _ (cell z a hd)
  | zero => exact ⟨∅,finite_empty,empty_subset _,fun G _ => G.zero_mem⟩
  | neg _ _ ih =>
    obtain ⟨C,hc,hs,hm⟩ := ih
    exact ⟨C,hc,hs,fun G hg => G.neg_mem (hm G hg)⟩
  | add _ _ _ _ ia ib =>
    obtain ⟨C,hc,hs,hm⟩ := ia
    obtain ⟨D,hf,hu,hn⟩ := ib
    exact ⟨C ∪ D,hc.union hf,union_subset hs hu,fun G hg =>
      G.add_mem (hm G fun p hp => hg p (.inl hp)) (hn G fun p hp => hg p (.inr hp))⟩

lemma family (hd : 0 < δ) {C : Set (Set (E N))} (hc : C ⊆ Cells N k δ) :
    ∃ p : C → Piece N k, (∀ i, (p i).cell = i.val) ∧
      (∀ i, H k (p i).cell = ENNReal.ofReal δ ^ k) ∧
      ∀ i j, i ≠ j → H k ((p i).cell ∩ (p j).cell) = 0 := by
  have ex (i : C) : ∃ p : Piece N k, p.cell = i.val := by
    obtain ⟨z,a,h⟩ := hc i.property
    exact ⟨piece z a hd,(cell z a hd).trans h.symm⟩
  choose p hp using ex
  refine ⟨p,hp,?_,?_⟩
  · intro i
    obtain ⟨z,a,h⟩ := hc i.property
    rw [hp,h,area]
  · intro i j ne
    obtain ⟨z,a,h⟩ := hc i.property
    obtain ⟨w,b,g⟩ := hc j.property
    rw [hp,hp,h,g]
    exact overlap z a hd fun e => ne (Subtype.ext (h.trans (e.trans g.symm)))

lemma in_sums {C : Set (Set (E N))} [Fintype C] {p : C → Piece N k}
    (hp : ∀ i, (p i).cell = i.val) (q : Piece N k) (hq : q.cell ∈ C) : q.act ∈ sums p := by
  let i : C := ⟨q.cell,hq⟩
  rcases orientation q (p i) (hp i).symm with e|e
  · rw [e]; exact sums_mem p i
  · rw [e]; exact neg_mem (sums_mem p i)

lemma supported (hd : 0 < δ) {K : Set (E N)} {T : Chain N k}
    (hT : T ∈ cubicalGroup N δ k) (hs : currentSupport T ⊆ K)
    (G : AddSubgroup (Chain N k))
    (hg : ∀ q : Piece N k, q.cell ∈ Cells N k δ → q.cell ⊆ K → q.act ∈ G) :
    T ∈ G := by
  obtain ⟨C,hf,hc,ht⟩ := span_finite hd hT
  let := hf.fintype
  obtain ⟨p,hp,_,ho⟩ := family hd hc
  obtain ⟨n,he⟩ := ht (sums p) (in_sums hp)
  rw [he,support_sum p n ho] at hs
  rw [he]
  apply G.sum_mem
  intro i _
  by_cases hi : n i = 0
  · rw [hi,zero_smul]; exact G.zero_mem
  apply G.zsmul_mem
  exact hg _ (by rw [hp]; exact hc i.property) (fun x hx =>
    hs (mem_iUnion₂.mpr ⟨i,hi,hx⟩))

lemma one_term {ι : Type} [Fintype ι] {p : ι → Piece N k}
    (ha : ∀ i, H k (p i).cell = ENNReal.ofReal δ ^ k)
    (ho : ∀ i j, i ≠ j → H k ((p i).cell ∩ (p j).cell) = 0)
    (n : ι → ℤ) (i : ι) :
    (n i).natAbs * ENNReal.ofReal δ ^ k ≤ currentMass (∑ j, n j • (p j).act) := by
  rw [mass p n ho, ← ha i]
  exact Finset.single_le_sum (f := fun j => ((n j).natAbs : ℝ≥0∞) * H k (p j).cell)
    (fun _ _ => bot_le) (Finset.mem_univ i)

theorem lower : Spec.lower := by
  intro N m δ hd A hA hn
  cases m with
  | negSucc j =>
    have : Subsingleton (Current (⊤ : TopologicalSpace.Opens (E N)) (Int.negSucc j)) :=
      current_outside (Or.inl (by omega))
    exact (hn (Subtype.ext (Subsingleton.elim _ _))).elim
  | ofNat k =>
    obtain ⟨C,hf,hc,ht⟩ := span_finite (k := k) hd hA
    let := hf.fintype
    obtain ⟨p,hp,ha,ho⟩ := family hd hc
    obtain ⟨n,he⟩ := ht (sums p) (in_sums hp)
    have ex : ∃ i, n i ≠ 0 := by
      by_contra! h
      apply hn
      apply Subtype.ext
      rw [he]
      simp [h]
    obtain ⟨i,hi⟩ := ex
    unfold polyhedralMass
    rw [he]
    apply le_trans _ (one_term ha ho n i)
    exact le_mul_of_one_le_left (bot_le) (by exact_mod_cast Int.natAbs_pos.mpr hi)

lemma coefficient_bound {b : ℝ} (hd : 0 < δ) (hb : 0 ≤ b) {n : ℤ}
    (h : (n.natAbs : ℝ≥0∞) * ENNReal.ofReal δ ^ k ≤ ENNReal.ofReal b) :
    |(n : ℝ)| ≤ b / δ ^ k := by
  rw [← ENNReal.ofReal_pow hd.le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff hb] at h
  apply (le_div_iff₀ (pow_pos hd k)).mpr
  simpa only [Nat.cast_natAbs, ← Int.cast_abs] using h

theorem finite : Spec.finite := by
  intro N m K hK δ b hd hb
  cases m with
  | negSucc j =>
    have : Subsingleton (Current (⊤ : TopologicalSpace.Opens (E N)) (Int.negSucc j)) :=
      current_outside (Or.inl (by omega))
    exact (finite_singleton 0).subset fun A _ => Subsingleton.elim A 0
  | ofNat k =>
    let C := {S ∈ Cells N k δ | S ⊆ K}
    have hf : C.Finite := bounded_cells hK hd
    let := hf.fintype
    obtain ⟨p,hp,ha,ho⟩ := family hd (show C ⊆ Cells N k δ from fun _ h => h.1)
    let r := b / δ ^ k
    let D := {n : C → ℤ | ∀ i, n i ∈ Icc ⌈-r⌉ ⌊r⌋}
    have hD : D.Finite := Set.Finite.pi' fun i => finite_Icc _ _
    let f (n : C → ℤ) := ∑ i, n i • (p i).act
    refine (hD.image f).of_injOn (f := fun A : PolyhedralChain N (Int.ofNat k) => A.val)
      ?_ Subtype.val_injective.injOn
    rintro A ⟨hc,hs,hm⟩
    obtain ⟨n,he⟩ := supported (k := k) hd hc hs (sums p)
      (fun q hq hk => in_sums hp q ⟨hq,hk⟩)
    refine ⟨n,?_,he.symm⟩
    unfold polyhedralMass at hm
    rw [he] at hm
    intro i
    have hi := abs_le.mp (coefficient_bound hd hb ((one_term ha ho n i).trans hm))
    exact ⟨Int.ceil_le.mpr hi.1,Int.le_floor.mpr hi.2⟩

end A056.FiniteGridNet
