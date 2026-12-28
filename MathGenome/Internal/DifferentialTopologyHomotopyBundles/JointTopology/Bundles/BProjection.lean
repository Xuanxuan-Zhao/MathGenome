import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjection

noncomputable section
open Bundle Matrix Module
open scoped Topology Filter
namespace JointTopology.Bundles.Projection
open Frames
universe u
variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

private theorem localFrames (V : VBundle 𝕜 X) (D : ∀ x, Submodule 𝕜 (V.E x))
    (Q : ∀ x, Module.End 𝕜 (V.E x))
    (mem : ∀ x v, Q x v ∈ D x) (fix : ∀ x v, v ∈ D x → Q x v = v)
    (rank : ∀ x, ∀ᶠ y in 𝓝 x, finrank 𝕜 (D y) = finrank 𝕜 (D x))
    (hc : ∀ (e : Chart V) [MemTrivializationAtlas e] (v : V.F),
      ContinuousOn (fun y => e.linearMapAt 𝕜 y (Q y (e.symm y v))) e.baseSet) :
    Subbundle V D := by
  intro x
  let e := trivializationAt V.F V.E x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let b := finBasis 𝕜 (D x)
  let v := fun i => e.linearMapAt 𝕜 x (b i : V.E x)
  let s := fun i y => Q y (e.symm y (v i))
  let f := fun y i => e.linearMapAt 𝕜 y (s i y)
  have hcont (i) : ContinuousOn (fun y => f y i) e.baseSet := hc e (v i)
  have hli : LinearIndependent 𝕜 (f x) := by
    have he : f x = (e.linearEquivAt 𝕜 x hx).toLinearMap ∘ (D x).subtype ∘ b := by
      funext i
      unfold f s v
      rw [e.symm_linearMapAt hx, fix x _ (b i).property, e.linearMapAt_def_of_mem hx]
      rfl
    rw [he]
    exact (b.linearIndependent.map' _ (Submodule.ker_subtype _)).map' _
      (LinearEquiv.ker _)
  have ht : ContinuousAt f x := continuousAt_pi.mpr fun i =>
    (hcont i).continuousAt (e.open_baseSet.mem_nhds hx)
  have hi : ∀ᶠ y in 𝓝 x, LinearIndependent 𝕜 (f y) :=
    ht.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet := e.open_baseSet.mem_nhds hx
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp (Filter.Eventually.and hev (hi.and (rank x)))
  refine ⟨U, _, s, ho, hu, ?_, ?_⟩
  · intro i
    have c := e.continuousOn_symm.comp (continuousOn_id.prodMk (hcont i))
      (fun y hy => ⟨hy, Set.mem_univ _⟩)
    refine (c.mono (fun y hy => (hU hy).1)).congr ?_
    intro y hy
    exact congrArg (TotalSpace.mk' V.F y) (e.symm_linearMapAt (R := 𝕜) (hU hy).1 _).symm
  · intro y hy
    have li : LinearIndependent 𝕜 (fun i => s i y) :=
      LinearIndependent.of_comp (e.linearMapAt 𝕜 y) (hU hy).2.1
    refine ⟨li, Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact mem _ _
    · rw [finrank_span_eq_card li, Fintype.card_fin, (hU hy).2.2]

theorem projection : Expected.projection.{u} := by
  intro 𝕜 _ X _ V P h idem rank
  have hp (x) : LinearMap.IsProj (LinearMap.range (P x)) (P x) := by
    refine ⟨fun v => ⟨v, rfl⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact idem x v
  have c (e : Chart V) [MemTrivializationAtlas e] (v : V.F) :
      ContinuousOn (fun y => e.linearMapAt 𝕜 y (P y (e.symm y v))) e.baseSet := by
    have a : ContinuousOn (fun y => (⟨y, e.symm y v⟩ : V.Total)) e.baseSet :=
      e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy => ⟨hy, Set.mem_univ _⟩)
    refine (e.continuousOn.comp (h.comp_continuousOn a)
      (fun y hy => e.mem_source.mpr hy)).snd.congr ?_
    intro y hy
    exact congrFun (e.coe_linearMapAt_of_mem (R := 𝕜) hy) _
  refine ⟨localFrames V _ P (fun _ v => ⟨v, rfl⟩) (fun x => (hp x).map_id) rank c,
    localFrames V _ (fun x => LinearMap.id - P x) ?_ ?_ ?_ ?_, fun x => (hp x).isCompl⟩
  · intro x v
    change P x (v - P x v) = 0
    rw [map_sub, idem, sub_self]
  · intro x v hv
    change v - P x v = v
    rw [LinearMap.mem_ker.mp hv, sub_zero]
  · intro x
    filter_upwards [rank x] with y hy
    have dim (z) := (VectorBundle.continuousLinearEquivAt 𝕜 V.F V.E z).toLinearEquiv.finrank_eq
    apply Nat.add_left_cancel (n := finrank 𝕜 (LinearMap.range (P y)))
    rw [LinearMap.finrank_range_add_finrank_ker, hy, LinearMap.finrank_range_add_finrank_ker,
      dim y, dim x]
  · intro e he v
    refine (continuousOn_const (c := v) |>.sub (c e v)).congr ?_
    intro y hy
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, e.linearMapAt_symm hy, Pi.sub_apply]

open scoped ComplexOrder
variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) 𝕜}

private theorem gram (h : Function.Injective A.mulVec) : IsUnit (Aᴴ * A).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (Aᴴ * A).mulVecLin
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_conjTranspose_mul_self]
  exact LinearMap.ker_eq_bot.mpr h

private theorem projMat (h : Function.Injective A.mulVec) :
    LinearMap.IsProj (LinearMap.range A.mulVecLin) (ortho A).mulVecLin := by
  constructor
  · intro v
    refine ⟨(Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v), ?_⟩
    simp only [mulVecLin_apply, ortho, mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨v, rfl⟩
    have e : ortho A * A = A := by
      rw [ortho, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (gram h),
        Matrix.mul_one]
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, e]

private theorem rangeMat (h : Function.Injective A.mulVec) :
    LinearMap.range (ortho A).mulVecLin = LinearMap.range A.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact (projMat h).map_mem v
  · exact fun v hv => ⟨v, (projMat h).map_id v hv⟩

private theorem kerMat (h : Function.Injective A.mulVec) (v : Std 𝕜 m) :
    v ∈ LinearMap.ker (ortho A).mulVecLin ↔
      ∀ w ∈ LinearMap.range A.mulVecLin, pairing w v = 0 := by
  have pair (u : Std 𝕜 n) : pairing (A.mulVecLin u) v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
    change star (A *ᵥ u) ⬝ᵥ v = _
    rw [star_mulVec, dotProduct_mulVec]
  constructor
  · intro hv
    have e : Aᴴ * ortho A = Aᴴ := by
      rw [ortho, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (gram h),
        Matrix.one_mul]
    have hz : Aᴴ *ᵥ v = 0 := by
      conv => lhs; rw [← e, ← mulVec_mulVec]
      rw [show ortho A *ᵥ v = 0 from hv, mulVec_zero]
    rintro _ ⟨u, rfl⟩
    rw [pair, hz, dotProduct_zero]
  · intro hv
    have hz : Aᴴ *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp
      ((pair _).symm.trans (hv _ ⟨_, rfl⟩))
    rw [LinearMap.mem_ker, mulVecLin_apply, ortho, ← mulVec_mulVec, hz, mulVec_zero]

theorem independent : Expected.independent := by
  intro 𝕜 _ m n A B ha hb he
  apply Matrix.ext_of_mulVec_single
  intro i
  let v : Fin m → 𝕜 := Pi.single i (1 : 𝕜)
  let p := (ortho A).mulVecLin
  let q := (ortho B).mulVecLin
  have hv : v - p v ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker, map_sub, show p (p v) = p v from
      (projMat ha).map_id _ ((projMat ha).map_mem _), sub_self]
  have hq : v - p v ∈ LinearMap.ker q := by
    rw [kerMat hb, ← he]
    exact (kerMat ha _).mp hv
  have hf : q (p v) = p v := (projMat hb).map_id _ (he ▸ (projMat ha).map_mem v)
  rw [LinearMap.mem_ker, map_sub, hf, sub_eq_zero] at hq
  exact hq.symm

theorem orthogonal : Expected.orthogonal.{u} := by
  intro 𝕜 _ X _ m n A c h
  have ci : Continuous (fun x => ((A x)ᴴ * A x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine (continuousAt_matrix_inv ((A x)ᴴ * A x) ?_).comp (f := fun z => (A z)ᴴ * A z)
      (c.matrix_conjTranspose.matrix_mul c).continuousAt
    simp only [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (gram (h x)).ne_zero
  have cp : Continuous (fun x => ortho (A x)) :=
    (c.matrix_mul ci).matrix_mul c.matrix_conjTranspose
  have idem (x) (v : Std 𝕜 m) :
      (ortho (A x)).mulVecLin ((ortho (A x)).mulVecLin v) = (ortho (A x)).mulVecLin v :=
    (projMat (h x)).map_id _ ((projMat (h x)).map_mem _)
  refine ⟨cp, ?_, fun x => ⟨idem x, rangeMat (h x), kerMat (h x)⟩⟩
  apply projection
  · let e := Trivial.homeomorphProd X (Std 𝕜 m)
    exact e.symm.continuous.comp (e.continuous.fst.prodMk
      ((cp.comp e.continuous.fst).matrix_mulVec e.continuous.snd))
  · exact idem
  · intro x
    apply Filter.Eventually.of_forall
    intro y
    change finrank 𝕜 (LinearMap.range (ortho (A y)).mulVecLin) =
      finrank 𝕜 (LinearMap.range (ortho (A x)).mulVecLin)
    have inj (z) : Function.Injective (A z).mulVecLin := h z
    rw [rangeMat (h y), rangeMat (h x), LinearMap.finrank_range_of_inj (inj y),
      LinearMap.finrank_range_of_inj (inj x)]

end JointTopology.Bundles.Projection
